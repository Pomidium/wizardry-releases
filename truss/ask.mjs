// The crossing to a part written in Truss: fields in, an answer out, no decisions.
//
// A part's program is asked one thing per run. What is asked goes to its standard input as
// fields, each its length in bytes, a newline, and the bytes; the first names what is asked. A
// text comes back as it is, a list as fields (truss/wire/wire.truss is the other side).
// A run costs about 1.5 ms: ask once per event, never per character or per frame. What is asked
// again and again with the same fields (the core, while the screen is drawn) is asked through
// `kept`: a program answers the same question the same way, so the answer is kept.
//
// JavaScript and not Truss: it starts a process and hands bytes over.

import { spawnSync } from 'node:child_process'
import { existsSync } from 'node:fs'
import { fileURLToPath } from 'node:url'

/** The machines Truss builds for. */
export const TARGETS = { 'darwin-arm64': 'aarch64-apple-darwin', 'linux-arm64': 'aarch64-unknown-linux-gnu', 'linux-x64': 'x86_64-unknown-linux-gnu' }

const field = (value) => { const bytes = Buffer.from(String(value), 'utf8'); return [Buffer.from(`${bytes.length}\n`), bytes] }

/** A list as it is sent: how many, then each. */
export const many = (items) => [items.length, items]

/**
 * The program of the part `name` whose folder holds the module at `url` (pass `import.meta.url`):
 * `said` asks for a text, `listed` and `parted` for a list, and `runs` is whether the program is there and
 * answers on this machine. Where it does not, a default stays out of the way. With `kept`,
 * an answer is remembered for the fields it was given.
 */
export function program(url, name, { kept = false } = {}) {
  const file = fileURLToPath(new URL(`./bin/${TARGETS[`${process.platform}-${process.arch}`]}/${name}`, url))
  const answers = new Map()
  const run = (fields) => {
    const ran = spawnSync(file, [], { input: Buffer.concat(fields.flat(Infinity).flatMap(field)), maxBuffer: 1 << 24 })
    if (ran.status !== 0) throw new Error(`${name}: ${fields[0]} was not answered (${ran.error?.message ?? `status ${ran.status}`})`)
    return ran.stdout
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
  let runs = false
  try { runs = existsSync(file) && said('ready') === name } catch {}
  return { runs, said, listed, parted }
}
