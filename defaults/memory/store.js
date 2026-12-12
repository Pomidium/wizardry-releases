// Alabaster v1 (alabaster.py 0.2.0, SCHEMA + FTS). Kept inline so memory works
// offline with Node's own SQLite, without Python or a separate Alabaster install.
import { createHash } from 'node:crypto'
import { existsSync, mkdirSync } from 'node:fs'
import { basename, dirname, join } from 'node:path'

const ALABASTER = `
CREATE TABLE items(
  id INTEGER PRIMARY KEY, path TEXT UNIQUE, name TEXT, stem TEXT, kind TEXT,
  size INTEGER, sha TEXT, mtime REAL, added REAL,
  summary TEXT, body TEXT, tags TEXT DEFAULT '', described INTEGER DEFAULT 0);
CREATE INDEX items_stem ON items(stem);
CREATE TABLE tags(item INTEGER REFERENCES items(id) ON DELETE CASCADE, tag TEXT,
  PRIMARY KEY(item, tag)) WITHOUT ROWID;
CREATE INDEX tags_tag ON tags(tag);
CREATE TABLE links(src INTEGER REFERENCES items(id) ON DELETE CASCADE,
  dst INTEGER REFERENCES items(id) ON DELETE CASCADE, rel TEXT DEFAULT '',
  PRIMARY KEY(src, dst, rel)) WITHOUT ROWID;
CREATE INDEX links_dst ON links(dst);
CREATE TABLE refs(src INTEGER REFERENCES items(id) ON DELETE CASCADE, target TEXT,
  PRIMARY KEY(src, target)) WITHOUT ROWID;
CREATE INDEX refs_target ON refs(target);
CREATE TABLE blobs(item INTEGER PRIMARY KEY REFERENCES items(id) ON DELETE CASCADE, data BLOB);
CREATE TABLE log(at REAL, action TEXT, item TEXT, detail TEXT);
CREATE VIEW doc AS SELECT id,
  name || char(10) || tags || char(10) || summary || char(10) || body AS text FROM items;
CREATE VIRTUAL TABLE fts USING fts5(text, content='doc', content_rowid='id',
  tokenize='trigram', detail=none);
CREATE TRIGGER items_ai AFTER INSERT ON items BEGIN
  INSERT INTO fts(rowid, text) SELECT id, text FROM doc WHERE id = new.id; END;
CREATE TRIGGER items_bd BEFORE DELETE ON items BEGIN
  INSERT INTO fts(fts, rowid, text) SELECT 'delete', id, text FROM doc WHERE id = old.id; END;
CREATE TRIGGER items_bu BEFORE UPDATE OF name, summary, body, tags ON items BEGIN
  INSERT INTO fts(fts, rowid, text) SELECT 'delete', id, text FROM doc WHERE id = old.id; END;
CREATE TRIGGER items_au AFTER UPDATE OF name, summary, body, tags ON items BEGIN
  INSERT INTO fts(rowid, text) SELECT id, text FROM doc WHERE id = new.id; END;
PRAGMA user_version=1;
`

// The item is the document. Only Wizardry-specific fields live alongside it.
// Keep the original Porter index for ranked recall as well as Alabaster's trigram search.
const SCHEMA = `
CREATE TABLE IF NOT EXISTS memory_info (
  id INTEGER PRIMARY KEY REFERENCES items(id) ON DELETE CASCADE,
  kind TEXT NOT NULL, project TEXT NOT NULL, session TEXT NOT NULL,
  time TEXT NOT NULL, epoch INTEGER NOT NULL, type TEXT NOT NULL,
  tokens INTEGER NOT NULL, source TEXT NOT NULL, folded INTEGER NOT NULL,
  hash TEXT NOT NULL, titled INTEGER NOT NULL, legacy_id INTEGER UNIQUE,
  UNIQUE(kind, project, session, hash)
);
CREATE INDEX IF NOT EXISTS memories_recent ON memory_info(project, kind, epoch DESC, id DESC);
CREATE VIEW IF NOT EXISTS memories AS SELECT m.*,
  CASE WHEN m.titled THEN i.name ELSE '' END AS title, i.summary, i.body AS text
  FROM memory_info m JOIN items i ON i.id=m.id;
CREATE VIRTUAL TABLE IF NOT EXISTS memories_fts USING fts5(
  title, summary, text, content='memories', content_rowid='id', tokenize='porter unicode61'
);
CREATE TRIGGER IF NOT EXISTS memories_ai AFTER INSERT ON memory_info BEGIN
  INSERT INTO memories_fts(rowid,title,summary,text) SELECT id,title,summary,text FROM memories WHERE id=new.id;
END;
CREATE TRIGGER IF NOT EXISTS memories_bd BEFORE DELETE ON items BEGIN
  INSERT INTO memories_fts(memories_fts,rowid,title,summary,text)
    SELECT 'delete',id,title,summary,text FROM memories WHERE id=old.id;
END;
CREATE TRIGGER IF NOT EXISTS memories_bu BEFORE UPDATE OF name,summary,body ON items BEGIN
  INSERT INTO memories_fts(memories_fts,rowid,title,summary,text)
    SELECT 'delete',id,title,summary,text FROM memories WHERE id=old.id;
END;
CREATE TRIGGER IF NOT EXISTS memories_au AFTER UPDATE OF name,summary,body ON items BEGIN
  INSERT INTO memories_fts(rowid,title,summary,text) SELECT id,title,summary,text FROM memories WHERE id=new.id;
END;
CREATE TRIGGER IF NOT EXISTS memories_title BEFORE UPDATE OF titled ON memory_info WHEN old.titled<>new.titled BEGIN
  INSERT INTO memories_fts(memories_fts,rowid,title,summary,text)
    SELECT 'delete',id,title,summary,text FROM memories WHERE id=old.id;
  INSERT INTO memories_fts(rowid,title,summary,text)
    SELECT id,CASE WHEN new.titled THEN name ELSE '' END,summary,body FROM items WHERE id=new.id;
END;
CREATE TABLE IF NOT EXISTS meta (key TEXT PRIMARY KEY, value TEXT NOT NULL);
`
const COLUMNS = 'id, kind, project, session, time, epoch, type, title, summary, text, tokens, source, folded'
const sha256 = (text) => createHash('sha256').update(text).digest('hex')

/** node:sqlite, without the "experimental" warning older Node versions print over the terminal. */
async function sqlite() {
  const emit = process.emitWarning
  process.emitWarning = function (warning, ...rest) {
    if (String(warning?.message ?? warning).includes('SQLite')) return
    return emit.call(this, warning, ...rest)
  }
  try {
    return await import('node:sqlite')
  } finally {
    process.emitWarning = emit
  }
}

/** "2026-11-19 14:05" in local time. */
export function minute(at) {
  const d = new Date(at)
  const two = (n) => String(n).padStart(2, '0')
  return `${d.getFullYear()}-${two(d.getMonth() + 1)}-${two(d.getDate())} ${two(d.getHours())}:${two(d.getMinutes())}`
}

const epochOf = (time) => {
  const at = new Date(time.replace(' ', 'T')).getTime()
  return Number.isFinite(at) ? at : Date.now()
}

/** Open (creating if need be) the store at `file`. Throws when this Node has no SQLite. */
export async function openStore(file) {
  const { DatabaseSync } = await sqlite()
  // Older callers may still pass the pre-upgrade filename. Never write to it.
  if (basename(file) === 'memory.db') file = join(dirname(file), 'alabaster.db')
  if (file !== ':memory:') mkdirSync(dirname(file), { recursive: true })
  const db = new DatabaseSync(file)
  try {
    db.exec('PRAGMA busy_timeout=15000; PRAGMA foreign_keys=ON; PRAGMA journal_mode=WAL; PRAGMA synchronous=NORMAL')
    return connect(db, file, DatabaseSync)
  } catch (error) {
    db.close()
    throw error
  }
}

function connect(db, file, DatabaseSync) {
  function transaction(work) {
    db.exec('BEGIN IMMEDIATE')
    try {
      const result = work()
      db.exec('COMMIT')
      return result
    } catch (error) {
      db.exec('ROLLBACK')
      throw error
    }
  }

  transaction(() => {
    const { user_version } = db.prepare('PRAGMA user_version').get()
    if (user_version === 0) db.exec(ALABASTER)
    else if (user_version !== 1) throw new Error(`Unsupported Alabaster version ${user_version}`)
    db.exec(SCHEMA)
  })

  const getMeta = db.prepare('SELECT value FROM meta WHERE key = ?')
  const setMeta = db.prepare('INSERT INTO meta (key, value) VALUES (?, ?) ON CONFLICT(key) DO UPDATE SET value = excluded.value')
  const find = db.prepare('SELECT id FROM memory_info WHERE kind=? AND project=? AND session=? AND hash=?')
  const insert = db.prepare(`INSERT INTO items(id,path,name,stem,kind,size,sha,mtime,added,summary,body,tags,described)
    VALUES (?,?,?,?,'text',?,?,?,?,?,?,?,1)`)
  const tag = db.prepare('INSERT INTO tags(item,tag) VALUES (?,?)')
  const details = db.prepare(`INSERT INTO memory_info
    (id,kind,project,session,time,epoch,type,tokens,source,folded,hash,titled,legacy_id) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?)`)
  const next = db.prepare('SELECT max(?,coalesce(max(id),0))+1 AS id FROM items')
  const taken = db.prepare('SELECT 1 FROM items WHERE id=?')
  const fold = db.prepare('UPDATE memory_info SET folded=1 WHERE id=? AND folded=0')

  // A still-running old session assigns small autoincrement ids and stores them
  // in its transcript. Leave that range free when upgrading an existing store.
  const legacy = basename(file) === 'alabaster.db' ? join(dirname(file), 'memory.db') : null
  const upgrading = legacy && existsSync(legacy)
  const floor = upgrading ? 1_000_000_000 : 0

  /** Within the caller's write transaction, deduplicate or replace a mutable document. */
  function save(row, replace = false, legacyId = null) {
    const { kind, project, session = '', time, epoch = epochOf(time), title = '', summary = '', text } = row
    const sha = sha256(text)
    const hash = row.hash ?? sha.slice(0, 32)
    const existing = find.get(kind, project, session ?? '', hash)
    if (existing && !replace) return existing.id
    const id = existing?.id ?? (legacyId && !taken.get(legacyId) ? legacyId : next.get(floor).id)
    const name = title || `${kind}-${id}.txt`
    const stem = name.replace(/\.[^.]+$/, '').toLowerCase()
    const size = Buffer.byteLength(text)
    if (existing) {
      db.prepare('UPDATE items SET name=?, stem=?, size=?, sha=?, mtime=?, summary=?, body=? WHERE id=?')
        .run(name, stem, size, sha, epoch / 1000, summary, text, id)
      db.prepare('UPDATE memory_info SET tokens=?, time=?, epoch=?, titled=? WHERE id=?')
        .run(row.tokens, time, epoch, Number(Boolean(title)), id)
    } else {
      const tags = [...new Set(['wizardry', kind, project, row.type].filter(Boolean)
        .map((s) => s.trim().replace(/^#+/, '').toLowerCase().replace(/\s+/g, '-')).filter(Boolean))].sort()
      insert.run(id, `wizardry:memory/${id}`, name, stem, size, sha, epoch / 1000, Date.now() / 1000, summary, text, tags.join(' '))
      for (const value of tags) tag.run(id, value)
      details.run(id, kind, project, session ?? '', time, epoch, row.type ?? '', row.tokens ?? 0,
        row.source ?? 'wizardry', row.folded ?? 0, hash, Number(Boolean(title)), legacyId)
    }
    return id
  }

  // Read one WAL-consistent snapshot. Commit the cursor with the import, never
  // before it. Older sessions may also fold observations or rewrite topics.
  if (upgrading) {
    const old = new DatabaseSync(legacy, { readOnly: true })
    try {
      transaction(() => {
        old.exec('PRAGMA busy_timeout=5000; BEGIN')
        if (!old.prepare("SELECT 1 FROM sqlite_master WHERE type='table' AND name='memories'").get()) return
        const cursor = Number(getMeta.get('legacy:last-id')?.value ?? 0)
        let last = cursor
        for (const row of old.prepare('SELECT * FROM memories WHERE id>? ORDER BY id').iterate(cursor)) {
          const id = save(row, false, row.id)
          if (id !== row.id) db.prepare('UPDATE memory_info SET legacy_id=? WHERE id=?').run(row.id, id)
          if (row.folded) fold.run(id)
          last = row.id
        }
        if (last !== cursor) setMeta.run('legacy:last-id', String(last))
        const mapped = db.prepare('SELECT epoch FROM memory_info WHERE legacy_id=?')
        for (const row of old.prepare("SELECT * FROM memories WHERE kind IN ('topic','journey')").iterate()) {
          const current = mapped.get(row.id)
          if (current && row.epoch > current.epoch) save(row, true)
        }
        const wasFolded = old.prepare('SELECT 1 FROM memories WHERE id=? AND folded=1')
        const pending = db.prepare(`SELECT id,legacy_id FROM memory_info
          WHERE kind='observation' AND folded=0 AND legacy_id<=?`).all(cursor)
        for (const row of pending) if (wasFolded.get(row.legacy_id)) fold.run(row.id)
        const copy = db.prepare('INSERT OR IGNORE INTO meta(key,value) VALUES (?,?)')
        // Folding leases belong to the old process, not to this database.
        for (const { key, value } of old.prepare("SELECT key,value FROM meta WHERE key NOT LIKE 'folding:%'").iterate()) copy.run(key, value)
      })
    } finally {
      old.close()
    }
  }

  // If both generations recorded the same text, old transcripts may refer
  // to its legacy id. Never shadow an already-issued canonical memory id.
  const alias = db.prepare(`SELECT id FROM memory_info WHERE legacy_id=? AND id<>legacy_id
    AND NOT EXISTS (SELECT 1 FROM memory_info WHERE id=?)`)
  const resolve = (id) => alias.get(Number(id), Number(id))?.id ?? Number(id)
  const marks = (items) => items.map(() => '?').join(', ')

  return {
    file,
    add: (row) => transaction(() => save(row)),
    addAll: (rows) => transaction(() => rows.map((row) => save(row))),

    /** The memories with these ids, in the order asked for. */
    byIds(ids) {
      ids = ids.map(resolve)
      if (!ids.length) return []
      const rows = db.prepare(`SELECT ${COLUMNS} FROM memories WHERE id IN (${marks(ids)})`).all(...ids)
      const byId = new Map(rows.map((row) => [Number(row.id), row]))
      return ids.map((id) => byId.get(Number(id))).filter(Boolean)
    },

    /** A project's observations not yet folded into topics, newest first. */
    pool(project) {
      return db.prepare(`SELECT ${COLUMNS} FROM memories WHERE kind = 'observation' AND project = ? AND folded = 0
        ORDER BY epoch DESC, id DESC`).all(project)
    },

    fold(ids) {
      if (ids.length) db.prepare(`UPDATE memory_info SET folded = 1 WHERE id IN (${marks(ids)})`).run(...ids.map(resolve))
    },

    /** A project's topics, the most recently written first. */
    topics(project) {
      return db.prepare(`SELECT ${COLUMNS} FROM memories WHERE kind = 'topic' AND project = ? ORDER BY epoch DESC, id DESC`).all(project)
    },

    /** Write a topic, replacing the one filed under the same name. */
    putTopic(project, topic, at = Date.now()) {
      return transaction(() => save({ kind: 'topic', project, time: minute(at), epoch: at, type: topic.slug, title: topic.title,
        summary: topic.summary, text: topic.body, tokens: topic.tokens, hash: topic.slug }, true))
    },

    journey(project) {
      return db.prepare(`SELECT ${COLUMNS} FROM memories WHERE kind = 'journey' AND project = ?`).get(project)
    },

    putJourney(project, text, tokens, at = Date.now()) {
      return transaction(() => save({ kind: 'journey', project, time: minute(at), epoch: at, title: 'Journey', text, tokens, hash: 'journey' }, true))
    },

    /** Memories matching `match` (an FTS query, best first), or the most recent when there is none. */
    search({ match, project, kind, limit = 10 }) {
      const where = []
      const args = []
      if (project) { where.push('m.project = ?'); args.push(project) }
      if (kind) { where.push('m.kind = ?'); args.push(kind) }
      const columns = COLUMNS.split(', ').map((column) => `m.${column}`).join(', ')
      if (match) {
        return db.prepare(`SELECT ${columns} FROM memories_fts f JOIN memories m ON m.id = f.rowid
          WHERE memories_fts MATCH ? ${where.map((clause) => `AND ${clause}`).join(' ')}
          ORDER BY bm25(memories_fts, 4.0, 2.0, 1.0), m.epoch DESC LIMIT ?`).all(match, ...args, limit)
      }
      return db.prepare(`SELECT ${columns} FROM memories m ${where.length ? `WHERE ${where.join(' AND ')}` : ''}
        ORDER BY m.epoch DESC, m.id DESC LIMIT ?`).all(...args, limit)
    },

    /** What a project's memory held just before and just after one memory, oldest first, the memory included. */
    around(id, before, after) {
      id = resolve(id)
      const anchor = db.prepare(`SELECT ${COLUMNS} FROM memories WHERE id = ?`).get(id)
      if (!anchor) return undefined
      const timed = `kind IN ('observation', 'prompt') AND project = ?`
      const earlier = db.prepare(`SELECT ${COLUMNS} FROM memories WHERE ${timed} AND (epoch < ? OR (epoch = ? AND id < ?))
        ORDER BY epoch DESC, id DESC LIMIT ?`).all(anchor.project, anchor.epoch, anchor.epoch, anchor.id, before).reverse()
      const later = db.prepare(`SELECT ${COLUMNS} FROM memories WHERE ${timed} AND (epoch > ? OR (epoch = ? AND id > ?))
        ORDER BY epoch ASC, id ASC LIMIT ?`).all(anchor.project, anchor.epoch, anchor.epoch, anchor.id, after)
      return { anchor, rows: [...earlier, anchor, ...later] }
    },

    /** Every memory, by project and then in the order it was made. */
    all() {
      return db.prepare(`SELECT ${COLUMNS} FROM memories ORDER BY project, epoch, id`).all()
    },

    /** Write the whole store to `to` as a database of its own, complete as of now. */
    snapshot(to) {
      db.prepare('VACUUM INTO ?').run(to)
    },

    counts(project) {
      const rows = db.prepare(`SELECT kind, COUNT(*) AS n FROM memories ${project ? 'WHERE project = ?' : ''} GROUP BY kind`)
        .all(...(project ? [project] : []))
      return Object.fromEntries(rows.map((row) => [row.kind, Number(row.n)]))
    },

    meta: (key) => getMeta.get(key)?.value,
    setMeta: (key, value) => { setMeta.run(key, String(value)) },

    /** Take a job only one process may do at a time. A holder silent for `staleMs` has died. */
    claim(key, staleMs = 10 * 60_000) {
      return transaction(() => {
        const held = Number(getMeta.get(key)?.value ?? 0)
        if (held && Date.now() - held < staleMs) return false
        setMeta.run(key, String(Date.now()))
        return true
      })
    },
    release: (key) => { db.prepare('DELETE FROM meta WHERE key = ?').run(key) },

    /**
     * Bring over what claude-mem (https://github.com/thedotmack/claude-mem) remembered, once:
     * its observations, session summaries and prompts stay searchable here. Its file is only read.
     */
    async importClaudeMem(path, size) {
      if (getMeta.get('imported:claude-mem') || !existsSync(path)) return 0
      const old = new DatabaseSync(path, { readOnly: true })
      const rows = []
      const all = (sql) => {
        try { return old.prepare(sql).all() } catch { return [] }
      }
      const lines = (json) => {
        try {
          const parsed = JSON.parse(json)
          return Array.isArray(parsed) ? parsed.join('\n') : ''
        } catch {
          return ''
        }
      }
      try {
        for (const o of all('SELECT * FROM observations')) {
          const text = [o.subtitle, o.narrative, lines(o.facts), o.text].filter(Boolean).join('\n')
          if (!text.trim() && !o.title) continue
          rows.push({ kind: 'observation', project: o.project, session: o.memory_session_id, time: minute(o.created_at_epoch),
            epoch: o.created_at_epoch, type: o.type || 'discovery', title: o.title || '', text: text || o.title, folded: 1 })
        }
        for (const s of all('SELECT * FROM session_summaries')) {
          const text = [['Request', s.request], ['Investigated', s.investigated], ['Learned', s.learned], ['Completed', s.completed],
            ['Next steps', s.next_steps], ['Notes', s.notes]].filter(([, value]) => value).map(([label, value]) => `${label}: ${value}`).join('\n')
          if (!text) continue
          rows.push({ kind: 'observation', project: s.project, session: s.memory_session_id, time: minute(s.created_at_epoch),
            epoch: s.created_at_epoch, type: 'discovery', title: s.request || 'Session summary', text, folded: 1 })
        }
        const prompts = all(`SELECT p.*, s.project AS project FROM user_prompts p LEFT JOIN sdk_sessions s ON s.id = p.session_db_id`)
        for (const p of prompts) {
          if (!String(p.prompt_text ?? '').trim()) continue
          rows.push({ kind: 'prompt', project: p.project || 'unknown', session: p.content_session_id, time: minute(p.created_at_epoch),
            epoch: p.created_at_epoch, text: p.prompt_text })
        }
      } finally {
        old.close()
      }
      transaction(() => {
        for (const row of rows) {
          const id = save({ ...row, tokens: size(row.text), source: 'claude-mem' })
          // What came from claude-mem is history: it does not join the pool waiting to be folded.
          if (row.folded) fold.run(id)
        }
        setMeta.run('imported:claude-mem', String(Date.now()))
      })
      return rows.length
    },

    close() {
      try { db.close() } catch {}
    },
  }
}
