import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { mkdtempSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { DatabaseSync } from 'node:sqlite'
import test from 'node:test'
import { openStore } from '../defaults/memory/store.js'

test('Alabaster upgrades a live legacy WAL and stands alone after export', async (t) => {
  const dir = mkdtempSync(join(tmpdir(), 'wizardry-upgrade-'))
  const file = join(dir, 'alabaster.db')
  const source = join(dir, 'memory.db')
  const old = new DatabaseSync(source)
  let store
  t.after(() => {
    store?.close()
    old.close()
    rmSync(dir, { recursive: true, force: true })
  })
  old.exec(`PRAGMA journal_mode=WAL;
    CREATE TABLE memories(id INTEGER PRIMARY KEY AUTOINCREMENT,kind,project,session,time,epoch,type,title,summary,text,tokens,source,folded,hash);
    CREATE TABLE meta(key TEXT PRIMARY KEY,value TEXT);
    INSERT INTO meta VALUES('imported:claude-mem','yes');
    INSERT INTO memories VALUES
      (2,'prompt','work','s','2026-10-01 09:00',1000,'','','','What colour?',4,'wizardry',0,'a'),
      (7,'observation','work','s','2026-10-01 09:01',2000,'decision','','','Painting café blue',5,'wizardry',0,'b'),
      (9,'topic','work','','2026-10-01 09:02',3000,'paint','Walls','Colour','Original',3,'wizardry',0,'paint');`)
  store = await openStore(source)
  assert.equal(store.file, file)
  assert.deepEqual(store.all(), old.prepare('SELECT id,kind,project,session,time,epoch,type,title,summary,text,tokens,source,folded FROM memories ORDER BY id').all())
  assert.equal(store.meta('imported:claude-mem'), 'yes')
  const row = { kind: 'observation', project: 'work', session: 's', time: '2026-10-01 09:03', epoch: 5000, text: 'Another thought' }
  const id = store.add(row)
  assert.equal(store.add(row), id)
  assert.throws(() => store.addAll([{ ...row, text: 'rollback' }, { ...row, text: null }]))
  assert.equal(store.search({ match: 'rollback' }).length, 0)
  old.exec(`INSERT INTO memories VALUES (10,'observation','work','s','2026-10-01 09:03',4000,'','','','Late',1,'wizardry',0,'c');
    UPDATE memories SET folded=1 WHERE id=7;
    UPDATE memories SET text='Changed',epoch=4500 WHERE id=9;`)
  store.close()
  store = await openStore(file)
  assert.equal(store.topics('work')[0].text, 'Changed')
  assert.deepEqual(store.pool('work').map(r => r.id), [id, 10])
  assert.deepEqual(store.around(7, 2, 2).rows.map(r => r.id), [2, 7, 10, id])
  assert.equal(store.search({ match: 'paint', kind: 'observation' })[0].id, 7)
  assert.equal(store.putTopic('work', { slug: 'paint', title: 'Shade', summary: '', body: 'Newest', tokens: 1 }, 6000), 9)
  const journey = store.putJourney('work', 'Since then', 2)
  assert.equal(store.putJourney('work', 'Since yesterday', 2), journey)
  store.close()
  store = await openStore(file)
  assert.equal(store.topics('work')[0].text, 'Newest')
  assert.equal(store.all().length, 6)
  assert.equal(old.prepare('SELECT count(*) AS n FROM memories').get().n, 4)

  if (process.env.ALABASTER_CLI) {
    const cli = (...args) => JSON.parse(execFileSync('python3', [process.env.ALABASTER_CLI, '--db', file, '--json', ...args]))
    assert.equal(cli('search', 'café')[0].id, 7)
    assert.equal(cli('show', '7', '--body').body, 'Painting café blue')
    cli('describe', '7', 'ultramarine')
    assert.equal(store.search({ match: 'ultramarine' })[0].id, 7)
  }
  const db = new DatabaseSync(file)
  try {
    assert.equal(db.prepare('PRAGMA user_version').get().user_version, 1)
    assert.equal(db.prepare("SELECT type FROM sqlite_master WHERE name='memories'").get().type, 'view')
    db.exec("UPDATE items SET body='Ochre' WHERE id=10")
    assert.equal(store.search({ match: 'ochre' })[0].id, 10)
    assert.equal(store.search({ match: 'late' }).length, 0)
    db.exec("INSERT INTO fts(fts,rank) VALUES('integrity-check',1); INSERT INTO memories_fts(memories_fts,rank) VALUES('integrity-check',1)")
    assert.deepEqual(db.prepare('PRAGMA foreign_key_check').all(), [])
  } finally { db.close() }
  const snapshot = join(dir, 'snapshot.db')
  const expected = store.all()
  store.snapshot(snapshot)
  store.close()
  store = await openStore(snapshot)
  assert.deepEqual(store.all(), expected)
})
