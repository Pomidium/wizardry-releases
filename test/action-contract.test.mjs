import assert from 'node:assert/strict'
import { mkdtempSync, mkdirSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import test from 'node:test'
import { boot } from '../dist/index.js'

function scratch() {
  const dir = mkdtempSync(join(tmpdir(), 'wizardry-action-contract-'))
  const home = join(dir, 'home')
  const cwd = join(dir, 'work')
  mkdirSync(home)
  mkdirSync(cwd)
  return { home, cwd }
}

function fakePiApi() {
  const tools = new Map()
  const active = new Set()
  const handlers = {}
  return {
    handlers,
    tool: (name) => tools.get(name),
    front: () => [...active].sort(),
    api: {
      registerTool(tool) {
        const known = tools.has(tool.name)
        tools.set(tool.name, tool)
        if (!known) active.add(tool.name)
      },
      registerCommand() {},
      on(event, handler) {
        handlers[event] = handler
      },
      getAllTools: () => [...tools.values()],
      getActiveTools: () => [...active],
      setActiveTools(names) {
        active.clear()
        for (const name of names) active.add(name)
      },
    },
  }
}

async function mount(root, plugin) {
  const fiber = root.plugin({ inject: ['actions'], ...plugin })
  await fiber.await()
  return fiber
}

async function bootWithPi() {
  const { home, cwd } = scratch()
  const booted = await boot({ home, cwd, shipped: join(home, 'no-defaults'), defaults: ['pi'] })
  const fake = fakePiApi()
  booted.root.get('pi').attach(fake.api)
  const session = { cwd, mode: 'json', sessionManager: { getBranch: () => [] } }
  fake.handlers.session_start({}, session)
  return { ...booted, home, cwd, session, ...fake }
}

test('actions.invoke and Pi tool.execute share event order and wraps but retain the caller’s result shape for custom and native actions', async () => {
  const { root, cwd, session, tool } = await bootWithPi()
  const actions = root.get('actions')
  const trace = []

  await mount(root, {
    name: 'subjects',
    apply(ctx) {
      ctx.actions.register({
        name: 'custom_op',
        description: 'Custom action.',
        parameters: { type: 'object', properties: { value: { type: 'string' } } },
        execute(params) {
          trace.push(['exec:custom', params])
          return { text: `got:${params.value}`, details: { len: params.value.length } }
        },
      })
      ctx.actions.register({
        name: 'native_op',
        description: 'Native action.',
        native: {
          name: 'native_op',
          label: 'Native op',
          description: 'Native action.',
          parameters: { type: 'object', properties: { value: { type: 'string' } } },
          async execute(_id, params) {
            trace.push(['exec:native', params])
            return {
              content: [{ type: 'text', text: `native:${params.value}` }],
              details: { from: 'native' },
            }
          },
        },
      })
    },
  })

  for (const target of ['custom_op', 'native_op']) {
    await mount(root, {
      name: `wrap_inner_${target}`,
      apply(ctx) {
        ctx.actions.wrap(target, {
          note: 'Inner wrap.',
          properties: { tag: { type: 'string' } },
          async around({ tag, ...params }, _env, next) {
            trace.push(['inner:in', { tag, ...params }])
            const out = await next({ ...params, value: `${params.value}+inner` })
            trace.push(['inner:out'])
            return out
          },
        })
      },
    })
    await mount(root, {
      name: `wrap_outer_${target}`,
      apply(ctx) {
        ctx.actions.wrap(target, {
          note: 'Outer wrap.',
          async around(params, _env, next) {
            trace.push(['outer:in', params])
            const out = await next({ ...params, value: `${params.value}+outer` })
            trace.push(['outer:out'])
            return out
          },
        })
      },
    })
  }

  const afterOutcomes = []
  root.on('action/before', (action, params) => {
    trace.push(['before', action.name, params])
  })
  root.on('action/after', (action, params, outcome) => {
    trace.push(['after', action.name, params])
    afterOutcomes.push(outcome)
  })

  // Custom action: invoke vs Pi tool.execute
  const customInvoke = await actions.invoke('custom_op', { value: 'a', tag: 't' }, { cwd })
  const traceCustomInvoke = trace.splice(0)
  const customPi = await tool('custom_op').execute('call-1', { value: 'a', tag: 't' }, undefined, undefined, session)
  const traceCustomPi = trace.splice(0)

  assert.deepEqual(traceCustomInvoke, traceCustomPi)
  assert.deepEqual(traceCustomInvoke.map((step) => step[0]), [
    'before', 'outer:in', 'inner:in', 'exec:custom', 'inner:out', 'outer:out', 'after',
  ])
  assert.deepEqual(afterOutcomes[0], afterOutcomes[1], 'action/after outcome matches across both paths')
  assert.deepEqual(customInvoke, { text: 'got:a+outer+inner', details: { len: 13 } })
  assert.deepEqual(customPi, { content: [{ type: 'text', text: 'got:a+outer+inner' }], details: { len: 13 } })

  // Native action: invoke vs Pi tool.execute
  afterOutcomes.length = 0
  const nativeInvoke = await actions.invoke('native_op', { value: 'b', tag: 't' }, { cwd })
  const traceNativeInvoke = trace.splice(0)
  const nativePi = await tool('native_op').execute('call-2', { value: 'b', tag: 't' }, undefined, undefined, session)
  const traceNativePi = trace.splice(0)

  assert.deepEqual(traceNativeInvoke, traceNativePi)
  assert.deepEqual(traceNativeInvoke.map((step) => step[0]), [
    'before', 'outer:in', 'inner:in', 'exec:native', 'inner:out', 'outer:out', 'after',
  ])
  assert.deepEqual(afterOutcomes, [{ result: nativeInvoke }, { result: nativePi }])
  assert.deepEqual(nativeInvoke, { text: 'native:b+outer+inner', details: { from: 'native' } })
  assert.deepEqual(nativePi, {
    content: [{ type: 'text', text: 'native:b+outer+inner' }],
    details: { from: 'native' },
  })

  await root.fiber.dispose()
})

test('action/before refusal behaves identically on actions.invoke and Pi tool.execute without running wraps or action/after', async () => {
  const { root, cwd, session, tool } = await bootWithPi()
  const actions = root.get('actions')
  let wrapCalls = 0
  let execCalls = 0
  let afterCalls = 0

  await mount(root, {
    name: 'guarded',
    apply(ctx) {
      ctx.actions.register({
        name: 'guarded',
        description: 'Guarded.',
        execute: () => {
          execCalls++
          return 'ok'
        },
      })
      ctx.actions.wrap('guarded', {
        around: (params, _env, next) => {
          wrapCalls++
          return next(params)
        },
      })
    },
  })

  root.on('action/before', (action) => (action.name === 'guarded' ? 'blocked by policy' : undefined))
  root.on('action/after', () => { afterCalls++ })

  await assert.rejects(actions.invoke('guarded', { x: 1 }, { cwd }), /^Error: blocked by policy$/)
  await assert.rejects(tool('guarded').execute('call-1', { x: 1 }, undefined, undefined, session), /^Error: blocked by policy$/)
  assert.equal(wrapCalls, 0)
  assert.equal(execCalls, 0)
  assert.equal(afterCalls, 0)

  await root.fiber.dispose()
})

test('failures share the repeated-failure wall and action/after error reporting across actions.invoke and Pi tool.execute', async () => {
  const { root, cwd, session, tool } = await bootWithPi()
  const actions = root.get('actions')
  let shouldFail = true
  const seenErrors = []

  await mount(root, {
    name: 'flaky',
    apply(ctx) {
      ctx.actions.register({
        name: 'flaky',
        description: 'Flaky.',
        execute: () => {
          if (shouldFail) throw new Error('disk full')
          return 'recovered'
        },
      })
    },
  })

  root.on('action/after', (_action, _params, outcome) => {
    if (outcome.error) seenErrors.push(outcome.error.message)
  })

  // First failure via invoke: plain error.
  await assert.rejects(actions.invoke('flaky', { id: 1 }, { cwd }), (err) => {
    assert.equal(err.message, 'disk full')
    return true
  })

  // Second identical failure via Pi tool: shares the counter and adds the wall warning with cause.
  await assert.rejects(tool('flaky').execute('call-2', { id: 1 }, undefined, undefined, session), (err) => {
    assert.match(err.message, /^disk full\n\nThis same call has now failed 2 times\./)
    assert.equal(err.cause?.message, 'disk full')
    return true
  })

  assert.deepEqual(seenErrors, ['disk full', 'disk full'])

  // Success on Pi resets the counter for invoke too.
  shouldFail = false
  assert.deepEqual(await tool('flaky').execute('call-3', { id: 1 }, undefined, undefined, session), {
    content: [{ type: 'text', text: 'recovered' }],
    details: undefined,
  })
  shouldFail = true
  await assert.rejects(actions.invoke('flaky', { id: 1 }, { cwd }), (err) => {
    assert.equal(err.message, 'disk full')
    return true
  })

  await root.fiber.dispose()
})

test('cancellation (AbortSignal) and streaming updates propagate identically through both paths', async () => {
  const { root, cwd, session, tool } = await bootWithPi()
  const actions = root.get('actions')
  const signals = []
  const afterEvents = []

  root.on('action/before', (_action, _params, env) => signals.push(['before', env.signal]))
  root.on('action/after', (action, _params, outcome) => afterEvents.push([action.name, Boolean(outcome.error)]))

  await mount(root, {
    name: 'streaming',
    apply(ctx) {
      ctx.actions.register({
        name: 'cancel_custom',
        description: 'Supports cancellation and updates.',
        async execute(_params, env) {
          signals.push(['exec', env.signal])
          env.update?.('part-1')
          if (env.signal?.aborted) throw new Error('aborted')
          return 'done'
        },
      })
      ctx.actions.register({
        name: 'cancel_native',
        description: 'Native cancellation and updates.',
        native: {
          name: 'cancel_native',
          label: 'Cancel native',
          description: 'Native cancellation and updates.',
          parameters: { type: 'object', properties: {} },
          async execute(_id, _params, signal, onUpdate) {
            signals.push(['native', signal])
            onUpdate?.({ content: [{ type: 'text', text: 'native-part-1' }], details: undefined })
            if (signal?.aborted) throw new Error('native-aborted')
            return {
              content: [{ type: 'image', data: 'abc', mimeType: 'image/png' }, { type: 'text', text: 'ok' }],
              details: { kept: true },
            }
          },
        },
      })
    },
  })

  // Streaming updates on custom + native via invoke and Pi
  const invokeUpdates = []
  await actions.invoke('cancel_custom', {}, { cwd, update: (t) => invokeUpdates.push(t) })
  const invokeNativeUpdates = []
  const nativeInvokeRes = await actions.invoke('cancel_native', {}, { cwd, update: (t) => invokeNativeUpdates.push(t) })
  assert.deepEqual(invokeUpdates, ['part-1'])
  assert.deepEqual(invokeNativeUpdates, ['native-part-1'])
  assert.deepEqual(nativeInvokeRes, { text: '[image]\nok', details: { kept: true } })

  const piCustomUpdates = []
  await tool('cancel_custom').execute('c1', {}, undefined, (u) => piCustomUpdates.push(u.content[0].text), session)
  const piNativeUpdates = []
  const nativePiRes = await tool('cancel_native').execute('c2', {}, undefined, (u) => piNativeUpdates.push(u.content[0].text), session)
  assert.deepEqual(piCustomUpdates, ['part-1'])
  assert.deepEqual(piNativeUpdates, ['native-part-1'])
  assert.equal(nativePiRes.content[0].type, 'image', 'Pi leaf preserves non-text native content blocks')

  // Cancellation via AbortSignal on both paths
  signals.length = 0
  afterEvents.length = 0
  const ac1 = new AbortController()
  ac1.abort()
  await assert.rejects(actions.invoke('cancel_custom', {}, { cwd, signal: ac1.signal }), /aborted/)
  assert.equal(signals[0][1], ac1.signal)
  assert.equal(signals[1][1], ac1.signal)

  signals.length = 0
  const ac2 = new AbortController()
  ac2.abort()
  await assert.rejects(tool('cancel_custom').execute('c3', {}, ac2.signal, undefined, session), /aborted/)
  assert.equal(signals[0][1], ac2.signal)
  assert.equal(signals[1][1], ac2.signal)

  assert.deepEqual(afterEvents, [['cancel_custom', true], ['cancel_custom', true]])

  await root.fiber.dispose()
})

test('missing-action messages, waiting tool reveal, and session_shutdown handler are preserved', async () => {
  const { root, cwd, session, tool, front, handlers } = await bootWithPi()
  const actions = root.get('actions')

  const fork = await mount(root, {
    name: 'ephemeral',
    apply(ctx) {
      ctx.actions.register({ name: 'lead', description: 'Lead.', execute: () => 'lead' })
      ctx.actions.register({ name: 'follow', after: 'lead', description: 'Follow.', execute: () => 'follow' })
    },
  })

  // Waiting action is hidden until lead is called (via invoke or Pi).
  handlers.session_start({}, session)
  assert.ok(front().includes('lead') && !front().includes('follow'))
  await actions.invoke('lead', {}, { cwd })
  assert.ok(front().includes('follow'), 'actions.invoke emits action/after and opens waiting Pi tools')

  // Unregistering leaves invoke reporting noAction and stale Pi tool handle reporting actionGone.
  const stalePiTool = tool('lead')
  await fork.dispose()
  await assert.rejects(actions.invoke('lead', {}, { cwd }), /no action named "lead"/)
  await assert.rejects(stalePiTool.execute('c1', {}, undefined, undefined, session), /action "lead" is gone: its plugin was unloaded/)

  // session_shutdown handler is registered by Pi.attach and executes cleanly.
  assert.equal(typeof handlers.session_shutdown, 'function')
  handlers.session_shutdown()

  await root.fiber.dispose()
})
