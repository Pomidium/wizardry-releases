// The when default: if-then rules that cost nothing until they fire.
//
// What must hold for every input is checked by Truss as it builds (the `ensures` and `terminates`
// in defaults/when/truss). These tests cover what that does not say: that the program in the repo
// is the one the source builds to, that cues read as documented, and that what fires reaches the
// agent in the right place, once, and otherwise not at all.

import assert from 'node:assert/strict'
import { cpSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import { boot as bootWizardry } from '../dist/index.js'
import { core, runs } from '../defaults/when/index.js'
import { checkPart, needsTruss } from './truss.mjs'

const WHEN = fileURLToPath(new URL('../defaults/when', import.meta.url))
const here = !runs && 'Truss builds no program for this machine'

test('when: Truss accepts the source, and the programs in the repo are what it builds to', needsTruss, () => {
  // The laws: each is a clause Truss proved, and stays one.
  checkPart('defaults/when', ['ensures if cue.len == 0 { result == false }', 'ensures if rule_n == 0 { result == 0 }', 'ensures if fired { result == false }', 'ensures if n == 0 { result == false }'])
})

test('when: a cue is whole words, phrases joined by +, and a final * for any ending', { skip: here }, () => {
  const cases = [
    ['ui', 'make a UI please', true], ['ui', 'build a quick guide', false],
    ['landing page', 'a Landing-Page, now', true], ['landing page', 'a page for landing', false],
    ['write + html', 'write /x/index.html', true], ['write + html', 'read /x/index.html', false], ['html + write', 'write /x/index.html', true],
    ['component*', 'two new Components', true], ['component*', 'compose', false],
    ['', 'anything', false], ['+', 'anything', false], ['*', 'anything', false], ['ui', '', false],
    // `~`: close to each other, in any order; begun within 8 words in a row.
    ['ui ~ build', 'I will build the UI now', true], ['ui ~ build', 'the UI is what I build', true],
    ['ui ~ build', 'build one two three four five six ui', true], ['ui ~ build', 'build one two three four five six seven ui', false],
    ['ui ~ build', 'the ui is fine', false], ['ui ~ build', 'a quick guide to build', false],
    ['build* ~ landing page', 'Building a small landing page', true], ['build* ~ landing page', 'building a page for landing', false],
    ['ui ~ build + css', 'build the ui, then the css much later on in this long sentence', true], ['ui ~ build + css', 'build the ui', false],
    ['ui ~ build ~ blue', 'a blue ui to build', true], ['ui ~ build ~ blue', 'build the ui', false],
    ['~', 'anything', false], ['~ ~', 'anything', false], ['ui ~', 'a ui', true], ['* ~ ui', 'a ui', false],
  ]
  for (const [cue, text, hits] of cases) assert.equal(core.hits(cue, text), hits, `${JSON.stringify(cue)} on ${JSON.stringify(text)}`)
  assert.equal(core.hits('needle', `${'hay '.repeat(12000)}needle`), true, 'a long text costs no stack')
  assert.equal(core.hits('needle ~ pin', `${'hay '.repeat(12000)}needle and pin`), true, 'nor does looking for words close together')
  const rules = [{ name: 'a', when: { asked: ['ui'] } }, { name: 'b', when: { asked: 'ui', doing: ['write'] } }, { name: 'c', when: {} }]
  assert.deepEqual(core.due(rules, 'asked', [], 'a ui'), ['a', 'b'])
  assert.deepEqual(core.due(rules, 'asked', ['a'], 'a ui'), ['b'])
  assert.deepEqual(core.due(rules, 'thinking', [], 'a ui'), [])
  assert.equal(core.told([]), '', 'nothing fired, nothing said')
  assert.deepEqual(core.due([], 'asked', [], 'a ui'), [], 'no rules, none fires')
  assert.deepEqual(core.due([{ name: 'a', when: { asked: ['ui'] } }, { name: 'a b\nc', when: { asked: ['ui'] } }], 'asked', ['a'], 'a ui'), ['a b\nc'], 'a name is kept as it is')
  assert.equal(core.hits('école ~ naïve', 'une École très naïve'), false, 'only ASCII letters are folded')
  assert.equal(core.hits('École ~ naïve', 'une École très naïve'), true)
  assert.equal(core.note('n', ' then\n', ` ${'é'.repeat(2001)} `), `[when: n] then\n${'é'.repeat(1999)}…`, 'what a command printed is cut by characters')
  assert.equal(core.doing('write', ['/a/b.css', 'body {}\n/* html */']), 'write /a/b.css body {}', 'past its first line, a file\'s content is not read for cues')
})

/** A wizardry with only `when`, and a stand-in for Pi that keeps the handlers it is given. */
async function session(rules) {
  const dir = mkdtempSync(join(tmpdir(), 'wizardry-when-'))
  const home = join(dir, 'home')
  mkdirSync(join(home, 'when'), { recursive: true })
  const file = join(home, 'when', 'rules.json')
  if (rules) writeFileSync(file, JSON.stringify(rules))
  const { root, plugins } = await bootWizardry({ home, cwd: dir, shipped: join(tmpdir(), 'wizardry-no-shipped-defaults'), defaults: [] })
  await plugins.load(WHEN)
  const on = {}
  const entries = []
  root.emit('pi/ready', { on: (event, handler) => { on[event] = handler; return () => delete on[event] }, appendEntry: (type, data) => entries.push({ type: 'custom', customType: type, data }) })
  const piCtx = { cwd: dir, sessionManager: { getBranch: () => entries } }
  return { on, piCtx, file, entries, plugins, call: (event, fields) => on[event]({ type: event, ...fields }, piCtx) }
}

const BLUE = { name: 'blue-ui', when: { asked: ['ui', 'landing page'], doing: ['write + html', 'write + css'], thinking: ['stylesheet'], seen: ['tailwind'] }, then: 'Make the UI blue.' }

test('when: with nothing to say, nothing reaches the agent', { skip: here }, async () => {
  const { call } = await session([BLUE])
  assert.equal(await call('before_agent_start', { prompt: 'fix the parser bug in src/parse.rs' }), undefined)
  assert.equal(await call('message_end', { message: { role: 'assistant', content: [{ type: 'thinking', thinking: 'the lexer is off by one' }] } }), undefined)
  assert.equal(await call('tool_call', { toolName: 'write', input: { path: 'src/parse.rs', content: 'fn main() {\n// html css ui\n}' } }), undefined)
  assert.equal(await call('tool_result', { content: [{ type: 'text', text: 'ok' }] }), undefined)
  const empty = await session()
  assert.equal(await empty.call('before_agent_start', { prompt: 'make a ui' }), undefined)
})

test('when: a rule is said where the agent is, once', { skip: here }, async () => {
  const asked = await session([BLUE])
  const first = await asked.call('before_agent_start', { prompt: 'build me a landing page' })
  assert.deepEqual(first, { message: { customType: 'when', content: '[when: blue-ui] Make the UI blue.', display: true } })
  assert.equal(await asked.call('before_agent_start', { prompt: 'now another ui' }), undefined)
  assert.equal(await asked.call('tool_call', { toolName: 'write', input: { path: 'index.html', content: '' } }), undefined)
  assert.deepEqual(asked.entries.map((entry) => entry.data), [{ name: 'blue-ui' }])
  // A resumed session knows what was said; after a compaction it is said again.
  asked.call('session_start', {})
  assert.equal(await asked.call('before_agent_start', { prompt: 'a ui' }), undefined)
  asked.call('session_compact', {})
  assert.ok(await asked.call('before_agent_start', { prompt: 'a ui' }))

  const doing = await session([BLUE])
  await doing.call('message_end', { message: { role: 'assistant', content: [] } })
  const held = await doing.call('tool_call', { toolName: 'write', input: { path: '/site/index.html', content: '<html>' } })
  assert.equal(held.block, true)
  assert.match(held.reason, /^Not run yet: .*\n\[when: blue-ui\] Make the UI blue\.\nMake the call again/)
  assert.match((await doing.call('tool_call', { toolName: 'write', input: { path: '/site/style.css', content: '' } })).reason, /held with another call of this step/)
  await doing.call('message_end', { message: { role: 'assistant', content: [] } })
  assert.equal(await doing.call('tool_call', { toolName: 'write', input: { path: '/site/index.html', content: '<html>' } }), undefined)

  const thinking = await session([BLUE])
  await thinking.call('message_end', { message: { role: 'assistant', content: [{ type: 'thinking', thinking: 'I need a stylesheet first' }] } })
  assert.equal(await thinking.call('tool_call', { toolName: 'ls', input: {} }), undefined)
  assert.deepEqual(await thinking.call('tool_result', { content: [{ type: 'text', text: 'a b' }] }), { content: [{ type: 'text', text: 'a b' }, { type: 'text', text: '[when: blue-ui] Make the UI blue.' }] })

  // The owner's example: thinking of building a UI is the moment, wherever "ui" and "build" stand close.
  const close = await session([{ name: 'blue-ui', when: { thinking: ['ui ~ build*'] }, then: 'Make the UI blue.' }])
  const thought = (thinking) => close.call('message_end', { message: { role: 'assistant', content: [{ type: 'thinking', thinking }] } })
  await thought('The build failed in CI. I should read the log first, then look at why the lockfile changed, and only after that see whether the ui tests ran.')
  assert.equal(await close.call('tool_result', { content: [{ type: 'text', text: 'log' }] }), undefined, 'the two words far apart say nothing')
  await thought('The user wants a dashboard, so I am building the UI as one page.')
  assert.equal((await close.call('tool_result', { content: [{ type: 'text', text: 'ok' }] })).content[1].text, '[when: blue-ui] Make the UI blue.')
  await thought('Next I build the UI for settings.')
  assert.equal(await close.call('tool_result', { content: [{ type: 'text', text: 'ok' }] }), undefined, 'once')

  const seen = await session([BLUE])
  assert.equal((await seen.call('tool_result', { content: [{ type: 'text', text: 'deps: tailwind 4' }] })).content[1].text, '[when: blue-ui] Make the UI blue.')
})

test('when: a rule can run a command, is read again when the file changes, and how to write one is itself a rule', { skip: here }, async () => {
  const { call, file, plugins, on } = await session([{ name: 'branch', when: { asked: ['commit'] }, then: 'Branch:', run: 'echo main' }])
  assert.equal((await call('before_agent_start', { prompt: 'commit this' })).message.content, '[when: branch] Branch:\nmain')
  writeFileSync(file, JSON.stringify([{ name: 'tabs', when: { asked: ['python'] }, then: 'Use tabs.' }, { then: 'no name' }, 7]))
  assert.equal((await call('before_agent_start', { prompt: 'a python script' })).message.content, '[when: tabs] Use tabs.')
  writeFileSync(file, '{ not json')
  assert.equal(await call('before_agent_start', { prompt: 'a python script' }), undefined)
  const taught = (await call('before_agent_start', { prompt: 'whenever you write tests, use vitest' })).message.content
  assert.match(taught, /^\[when: when\] If the user is stating a standing preference/)
  assert.ok(taught.includes(file))
  assert.equal(await call('before_agent_start', { prompt: 'and always use pnpm' }), undefined)
  assert.deepEqual(plugins.list().find((plugin) => plugin.name === 'when').actions, [], 'it puts nothing in the tool list')
  await plugins.unload('when')
  assert.deepEqual(Object.keys(on), [])
})

test('when: a program replaced on disk under a running session is not the one it asks, and a rule that cannot be asked stops no call', { skip: here }, async () => {
  // What an update does: the programs in the checkout are replaced while a session is open.
  const { program } = await import('../truss/ask.mjs')
  const dir = mkdtempSync(join(tmpdir(), 'wizardry-when-update-'))
  cpSync(join(WHEN, 'bin'), join(dir, 'bin'), { recursive: true })
  const mine = program(new URL(`file://${dir}/index.js`), 'when')
  assert.equal(mine.runs, true)
  const { TARGETS } = await import('../truss/ask.mjs')
  // As git does it: the old file is taken away and a new one put in its place.
  const there = join(dir, 'bin', TARGETS[`${process.platform}-${process.arch}`], 'when')
  rmSync(there)
  writeFileSync(there, '#!/bin/sh\nexit 65\n', { mode: 0o755 })
  assert.equal(mine.said('teach_name'), 'when', 'it still asks the program it started with')
  // And should asking fail all the same, the hooks every call passes through say nothing rather than throw.
  const { on, piCtx } = await session([BLUE])
  piCtx.sessionManager = { getBranch: () => { throw new Error('gone') } }
  assert.equal(await on.session_start({ type: 'session_start' }, piCtx), undefined)
  assert.equal(await on.tool_call({ type: 'tool_call', toolName: 'bash', input: { get command() { throw new Error('unreadable') } } }, piCtx), undefined)
})
