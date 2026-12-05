// The queue default: tasks that wait, each started when the agent is done with the one before.
//
// When a task starts and when the queue holds is checked by Truss as it builds (the `ensures` in
// defaults/queue/truss/turns.truss). These tests cover what that does not say: that the programs
// in the repo are what the source builds to, the order of tasks (first in, first out, which Truss
// could not be made to state), that `/queue ...` reads as documented, and that the next task
// reaches Pi at the right moment, once, and otherwise not.

import assert from 'node:assert/strict'
import { mkdtempSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import { boot as bootWizardry } from '../dist/index.js'
import { core, runs } from '../defaults/queue/index.js'
import { checkPart, needsTruss } from './truss.mjs'

const QUEUE = fileURLToPath(new URL('../defaults/queue', import.meta.url))
const here = !runs && 'Truss builds no program for this machine'

test('queue: Truss accepts the source, and the programs in the repo are what it builds to', needsTruss, () => {
  // The laws: each is a clause Truss proved, and stays one.
  checkPart('defaults/queue', [
    '(if waiting == 0 { result == false } else { true })', // empty_never_starts
    '(if busy { result == false } else { true })', // busy_never_starts
    '(if paused { result == false } else { true })', // held_never_starts
    '(if aborted { result == false } else { true })', // stopped_does_not_run_on
    '(if failed { result == false } else { true })', // failed_does_not_run_on
    '(if paused == false and aborted == false and failed == false and waiting > 0 { result == true } else { true })', // done_runs_on
  ])
})

test('queue: what was a law of the order of tasks and is now tested', { skip: here }, () => {
  let seed = 3
  const rnd = (n) => (seed = (seed * 1103515245 + 12345) & 0x7fffffff) % n
  const text = () => ['a', 'fix the tests', ' b ', 'x\ny', 'é', '7'][rnd(6)] + (rnd(2) ? '' : String(rnd(9)))
  const some = (most) => Array.from({ length: rnd(most) }, text)
  for (let i = 0; i < 60; i++) {
    const items = [text(), ...some(4)]
    const tasks = [...some(4), ...['', ' ', '\n'].slice(rnd(4))]
    assert.equal(core.next(core.add(items, tasks)), items[0], 'first_stays_first')
    assert.deepEqual(core.add(items, []), items, 'nothing_added_nothing_changes')
    assert.deepEqual([core.next(items), ...core.rest(items)], items, 'taking_loses_nothing')
  }
  assert.deepEqual(core.add([], ['', '  ', '\n\t ']), [], 'blank_is_no_task')
  assert.equal(core.next([]), '')
  assert.deepEqual(core.rest([]), [])
})

test('queue: tasks go first in first out, blanks are no tasks, and /queue reads a few words and takes the rest as a task', { skip: here }, () => {
  assert.deepEqual(core.add(['a'], [' b ', '', ' \n', 'c\n']), ['a', 'b', 'c'])
  assert.equal(core.next(['a', 'b']), 'a')
  assert.deepEqual(core.rest(['a', 'b']), ['b'])
  assert.deepEqual(core.drop(['a', 'b', 'c'], 2), ['a', 'c'])
  assert.deepEqual(core.drop(['a'], 5), ['a'])
  assert.deepEqual(core.drop(['a'], 0), ['a'])
  const cases = [
    ['', { $: 'Show' }], ['list', { $: 'Show' }], ['drop', { $: 'Show' }], [' clear ', { $: 'Clear' }], ['pause', { $: 'Pause' }],
    ['go', { $: 'Go' }], ['resume', { $: 'Go' }], ['drop 2', { $: 'Drop', n: 2 }],
    ['drop the old table', { $: 'Add', task: 'drop the old table' }], ['go through the logs', { $: 'Add', task: 'go through the logs' }],
    [' fix the tests ', { $: 'Add', task: 'fix the tests' }],
  ]
  for (const [args, command] of cases) assert.deepEqual(core.command(args), command, JSON.stringify(args))
  const long = 'word '.repeat(40000)
  assert.equal(core.add([], [long])[0].length, long.length - 1, 'a long task costs no stack')
  assert.match(core.listed(['fix the tests\nall of them', 'write the changelog'], false), /^Queued, next first:\n1\. fix the tests all of them\n2\. write the changelog\nEach starts/)
  assert.match(core.listed([], false), /^Nothing is queued\./)
})

/** A wizardry with Pi and `queue`, and a stand-in for Pi's API that keeps what it is given. */
async function session(entries = []) {
  const dir = mkdtempSync(join(tmpdir(), 'wizardry-queue-'))
  const { root, plugins } = await bootWizardry({ home: join(dir, 'home'), cwd: dir, shipped: join(tmpdir(), 'wizardry-no-shipped-defaults'), defaults: ['pi'] })
  await plugins.load(QUEUE)
  const actions = root.get('actions')
  const on = {}
  const commands = {}
  const sent = []
  const said = []
  const state = { idle: true }
  root.get('pi').attach({
    registerTool() {}, getAllTools: () => [], getActiveTools: () => [], setActiveTools() {}, getThinkingLevel: () => 'high',
    registerCommand: (name, command) => { commands[name] = command },
    on: (event, handler) => { (on[event] ??= []).push(handler); return () => { on[event] = on[event].filter((other) => other !== handler) } },
    appendEntry: (type, data) => entries.push({ type: 'custom', customType: type, data }),
    sendUserMessage: (text) => { sent.push(text); state.idle = false },
  })
  const piCtx = { cwd: dir, mode: 'print', isIdle: () => state.idle, ui: { notify: (text) => said.push(text) }, sessionManager: { getBranch: () => entries } }
  const call = async (event, fields) => { for (const handler of on[event] ?? []) await handler({ type: event, ...fields }, piCtx) }
  /** The agent is done with what it was on. */
  const done = async (fields) => { state.idle = true; await call('agent_settled', { aborted: false, ...fields }) }
  const queue = (args) => commands.queue.handler(args, piCtx)
  const waits = () => entries.filter((entry) => entry.customType === 'queue:state').at(-1)?.data
  await call('session_start', {})
  return { on, call, done, queue, sent, said, state, entries, waits, plugins, actions, root, piCtx }
}

test('queue: each task starts when the agent is done with the one before, in order, and never before', { skip: here }, async () => {
  const { done, queue, sent, said, state, waits, actions } = await session()
  await done()
  assert.deepEqual(sent, [], 'with nothing queued, nothing is ever sent')

  state.idle = false // the agent is on a task of the user's
  await queue('fix the tests')
  await queue('write the changelog')
  assert.match(await actions.invoke('queue', { add: ['tag the release', '  '] }), /^Queued, next first:\n1\. fix the tests\n2\. write the changelog\n3\. tag the release\nDo not start these now\./)
  assert.deepEqual(sent, [], 'nothing starts while the agent works')
  assert.deepEqual(waits(), { items: ['fix the tests', 'write the changelog', 'tag the release'], paused: false })

  await done()
  assert.deepEqual(sent, ['fix the tests'])
  assert.match(said.at(-1), /^Queue: on to fix the tests \(2 waiting after it\)\.$/)
  await done()
  await done()
  assert.deepEqual(sent, ['fix the tests', 'write the changelog', 'tag the release'])
  assert.deepEqual(waits(), { items: [], paused: false })
  await done()
  assert.equal(sent.length, 3, 'each is handed over once')

  // With the agent on nothing, a queued task is one it can start at once.
  await queue('one more')
  assert.deepEqual(sent.at(-1), 'one more')
  assert.equal(await actions.invoke('queue', {}), 'Nothing is queued.')
})

test('queue: a task that was stopped or failed holds the queue until /queue go', { skip: here }, async () => {
  const { done, queue, call, sent, said, state, waits } = await session()
  state.idle = false
  await queue('second')
  await queue('third')
  await done({ aborted: true })
  assert.deepEqual(sent, [], 'Escape does not lead into the next task')
  assert.match(said.at(-1), /^Queue held with 2 waiting: the last task was stopped\. \/queue go carries on/)
  assert.deepEqual(waits(), { items: ['second', 'third'], paused: true })
  await done()
  assert.deepEqual(sent, [], 'and it stays held through the tasks the user gives meanwhile')
  await queue('go')
  assert.deepEqual(sent, ['second'])

  await call('message_end', { message: { role: 'assistant', stopReason: 'error', content: [] } })
  await done()
  assert.deepEqual(sent, ['second'], 'an error does not lead into the next task either')
  assert.match(said.at(-1), /the last task ended in an error/)
  state.idle = false
  await queue('go')
  assert.deepEqual(sent, ['second'], 'go while the agent works waits for it to be done')
  assert.match(said.at(-1), /^Queue carries on/)
  await call('message_end', { message: { role: 'assistant', stopReason: 'stop', content: [] } })
  await done()
  assert.deepEqual(sent, ['second', 'third'])

  // pause, drop and clear.
  state.idle = false
  await queue('a')
  await queue('b')
  await queue('c')
  await queue('pause')
  await queue('drop 2')
  assert.deepEqual(waits(), { items: ['a', 'c'], paused: true })
  await done()
  assert.equal(sent.length, 2)
  await queue('clear')
  assert.deepEqual(waits(), { items: [], paused: false })
  await done()
  assert.equal(sent.length, 2)
})

test('queue: it belongs to the conversation, comes back held, and goes with the plugin', { skip: here }, async () => {
  const first = await session()
  first.state.idle = false
  await first.queue('later')
  // The same conversation, opened again by another process.
  const again = await session(first.entries.map((entry) => ({ ...entry })))
  assert.match(again.said.at(-1), /^Queue held with 1 waiting: this session was opened again\./)
  await again.done()
  assert.deepEqual(again.sent, [], 'a queue from before does not start by itself')
  await again.queue('go')
  assert.deepEqual(again.sent, ['later'])
  // A conversation with no queue in it starts with none.
  const fresh = await session()
  assert.equal(fresh.waits(), undefined)
  assert.equal(fresh.said.length, 0)

  assert.deepEqual(again.plugins.list().find((plugin) => plugin.name === 'queue').actions, ['queue'])
  await again.plugins.unload('queue')
  assert.equal(again.actions.get('queue'), undefined)
  assert.equal(again.on.agent_settled?.length ?? 0, 0, 'its hooks into Pi go with it')
  await again.root.fiber.dispose()
})

test('queue: an agent deployed on a part of a task has no queue', { skip: here }, async () => {
  process.env.WIZARDRY_DIVISION = '{}'
  try {
    const { actions, on } = await session()
    assert.equal(actions.get('queue'), undefined)
    assert.equal(on.agent_settled, undefined)
  } finally { delete process.env.WIZARDRY_DIVISION }
})
