// The crossing to a part written in Truss: fields in, an answer out, no decisions.
//
// What is asked of a part's program is fields, each its length in bytes, a newline, and the
// bytes; the first names what is asked. A text comes back as it is, a list as fields
// (truss/wire/wire.truss is the other side). In front of the fields go their size and a mark of
// sixteen random bytes, and the answer ends with one byte saying how it went and the mark again.
//
// A run costs about 1.5 ms, however many things it is asked: a program answers one after
// another until its input ends, and what it writes reaches the host when it does (Truss keeps
// what `write_byte` wrote until the program exits, so a program cannot be kept running and
// answered from: that was tried). So what is known to be asked next is asked `ahead`, in one run.
// A run costs about 1.5 ms: ask once per event, never per character or per frame. What is asked
// again and again with the same fields (the core, while the screen is drawn) is asked through
// `kept`: a program answers the same question the same way, so the answer is kept.
//
// JavaScript and not Truss: it starts a process and hands bytes over.

import { spawnSync } from 'node:child_process'
import { randomBytes } from 'node:crypto'
import { chmodSync, copyFileSync, existsSync, mkdtempSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'

/** The machines Truss builds for. */
export const TARGETS = { 'darwin-arm64': 'aarch64-apple-darwin', 'linux-arm64': 'aarch64-unknown-linux-gnu', 'linux-x64': 'x86_64-unknown-linux-gnu' }

const field = (value) => { const bytes = Buffer.from(String(value), 'utf8'); return [Buffer.from(`${bytes.length}\n`), bytes] }

/**
 * A copy of a program that is this process's own, made when the process starts.
 *
 * An update replaces the programs on disk while sessions are open. The code a session has loaded
 * and the programs it asks must be of one version: a session that asked a newer program in an
 * older way could not make a single tool call until it was started again (that happened). So a
 * process asks only its own copies, and moves to the new ones when it restarts onto the new code.
 */
let own
function held(file, name) {
  try {
    if (!own) {
      own = mkdtempSync(join(tmpdir(), 'wizardry-truss-'))
      process.on('exit', () => { try { rmSync(own, { recursive: true, force: true }) } catch {} })
    }
    const copy = join(own, `${name}-${Math.random().toString(36).slice(2)}`)
    copyFileSync(file, copy)
    chmodSync(copy, 0o755)
    return copy
  } catch { return file }
}

/** A list as it is sent: how many, then each. */
export const many = (items) => [items.length, items]

/**
 * The program of the part `name` whose folder holds the module at `url` (pass `import.meta.url`):
 * `said` asks for a text, `listed` and `parted` for a list, and `runs` is whether the program is there and
 * answers on this machine. Where it does not, a default stays out of the way. With `kept`,
 * an answer is remembered for the fields it was given, and `ahead` asks many things in one run
 * so that their answers are there when each is asked.
 */
export function program(url, name, { kept = false } = {}) {
  const shipped = fileURLToPath(new URL(`./bin/${TARGETS[`${process.platform}-${process.arch}`]}/${name}`, url))
  const file = existsSync(shipped) ? held(shipped, name) : shipped
  const answers = new Map()
  /** What is asked, as it is sent, and the mark its answer ends with. */
  const framed = (fields) => {
    const asked = Buffer.concat(fields.flat(Infinity).flatMap(field))
    const mark = randomBytes(16)
    return { mark, frame: Buffer.concat([Buffer.from(`${asked.length}\n`), mark, asked]) }
  }
  /** The answers to what was asked in one run, in order; one that was not answered is undefined. */
  const runAll = (questions) => {
    const sent = questions.map(framed)
    const ran = spawnSync(file, [], { input: Buffer.concat(sent.map(({ frame }) => frame)), maxBuffer: 1 << 28 })
    const out = ran.stdout ?? Buffer.alloc(0)
    let at = 0
    return sent.map(({ mark }) => {
      // The answer, one byte that is 0 when it was answered, and the mark.
      const end = out.indexOf(mark, at)
      if (end < at + 1) return undefined
      const answer = out[end - 1] === 0 ? out.subarray(at, end - 1) : undefined
      at = end + mark.length
      return answer
    })
  }
  const run = (fields) => {
    const [answer] = runAll([fields])
    if (answer === undefined) throw new Error(`${name}: ${fields[0]} was not answered`)
    return answer
  }
  const ask = (...fields) => {
    if (!kept) return run(fields)
    const key = JSON.stringify(fields)
    let answer = answers.get(key)
    if (answer === undefined) {
      // Room for what a long session asks; past it, start again rather than grow without end.
      if (answers.size >= 20000) answers.clear()
      answers.set(key, answer = run(fields))
    }
    return answer
  }
  const said = (...fields) => ask(...fields).toString('utf8')
  const listed = (...fields) => {
    const bytes = ask(...fields)
    const out = []
    for (let at = 0; at < bytes.length;) {
      const line = bytes.indexOf(10, at)
      const stop = line + 1 + Number(bytes.subarray(at, line))
      out.push(bytes.subarray(line + 1, stop).toString('utf8'))
      at = stop
    }
    return out
  }
  /** A list whose items are each ended by a zero byte: what the program says when it cannot count an item before saying it. */
  const parted = (...fields) => said(...fields).split('\0').slice(0, -1)
  /** Ask these in one run and keep the answers: for what is about to be asked one by one. */
  const ahead = (questions) => {
    if (!kept) return
    const fresh = [...new Map(questions.map((fields) => [JSON.stringify(fields), fields])).entries()].filter(([key]) => !answers.has(key))
    if (!fresh.length) return
    runAll(fresh.map(([, fields]) => fields)).forEach((answer, i) => { if (answer !== undefined) answers.set(fresh[i][0], answer) })
  }
  let runs = false
  try { runs = existsSync(file) && said('ready') === name } catch {}
  return { runs, said, listed, parted, ahead }
}
