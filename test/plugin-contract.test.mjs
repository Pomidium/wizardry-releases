import assert from 'node:assert/strict'
import { existsSync, mkdirSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { test } from 'node:test'
import { boot as bootWizardry } from '../dist/index.js'

const boot = (options) => bootWizardry({ shipped: join(tmpdir(), 'wizardry-no-shipped-defaults'), ...options })

function scratch() {
  const dir = mkdtempSync(join(tmpdir(), 'wizardry-plugin-contract-'))
  const home = join(dir, 'home')
  const cwd = join(dir, 'work')
  mkdirSync(home)
  mkdirSync(cwd)
  return { home, cwd }
}

test('failed async load cleans up actions, listeners, effects and leaves plugins.json untouched', async () => {
  const { home, cwd } = scratch()
  const { root, plugins } = await boot({ home, cwd, defaults: ['cordis'] })
  const actions = root.get('actions')
  const marker = join(cwd, 'events.log')
  const broken = join(cwd, 'flaky.ts')

  writeFileSync(broken, `
    import { appendFileSync } from 'node:fs'
    export const name = 'flaky'
    export async function apply(ctx) {
      ctx.actions.register({ name: 'flaky_act', description: 'temp', execute: () => 'bad' })
      ctx.effect(() => {
        appendFileSync(${JSON.stringify(marker)}, 'setup\\n')
        return () => appendFileSync(${JSON.stringify(marker)}, 'disposed\\n')
      })
      ctx.on('probe/ping', () => appendFileSync(${JSON.stringify(marker)}, 'heard\\n'))
      await Promise.resolve()
      throw new Error('async init boom')
    }
  `)

  const lifecycle = []
  root.on('action/registered', (action) => lifecycle.push(`+${action.name}`))
  root.on('action/unregistered', (action) => lifecycle.push(`-${action.name}`))

  await assert.rejects(plugins.load(broken, undefined, { cwd, persist: true }), /async init boom/)

  assert.equal(actions.get('flaky_act'), undefined, 'partially registered action is removed')
  assert.deepEqual(lifecycle, ['+flaky_act', '-flaky_act'])
  assert.ok(!plugins.list().some((plugin) => plugin.name === 'flaky'), 'failed plugin is not tracked')
  assert.ok(!existsSync(join(home, 'plugins.json')), 'failed persisted load does not write plugins.json')

  root.emit('probe/ping')
  assert.equal(readFileSync(marker, 'utf8'), 'setup\ndisposed\n', 'effect disposed and listener detached')

  // Fixing the file allows loading under the same name cleanly.
  writeFileSync(broken, `
    export const name = 'flaky'
    export const actions = [{ name: 'flaky_act', description: 'ok', execute: () => 'ok' }]
  `)
  const loaded = await plugins.load(broken, undefined, { cwd, persist: true })
  assert.equal(loaded.name, 'flaky')
  assert.equal(await actions.invoke('flaky_act', {}), 'ok')
  assert.deepEqual(JSON.parse(readFileSync(join(home, 'plugins.json'), 'utf8')), {
    load: [{ source: broken }],
    disabled: [],
  })

  await root.fiber.dispose()
})

test('reload preserves config and persistence across edits, failures, and reboot', async () => {
  const { home, cwd } = scratch()
  const file = join(cwd, 'greet.ts')
  const writePlugin = (version) => writeFileSync(file, `
    export const name = 'greet'
    export function apply(ctx, config) {
      ctx.actions.register({
        name: 'greet',
        description: 'greet',
        execute: ({ who }) => (config?.prefix ?? '') + '${version}:' + who,
      })
    }
  `)

  writePlugin('v1')
  const first = await boot({ home, cwd, defaults: ['cordis'] })
  const actions = first.root.get('actions')

  await first.plugins.load(file, { prefix: 'hi-' }, { cwd, persist: true })
  assert.equal(await actions.invoke('greet', { who: 'pomid' }), 'hi-v1:pomid')

  // Edit on disk and reload: new code runs with the original config and plugins.json stays intact.
  writePlugin('v2')
  const reloaded = await first.plugins.reload('greet')
  assert.equal(reloaded.name, 'greet')
  assert.equal(await actions.invoke('greet', { who: 'pomid' }), 'hi-v2:pomid')
  assert.deepEqual(JSON.parse(readFileSync(join(home, 'plugins.json'), 'utf8')), {
    load: [{ source: file, config: { prefix: 'hi-' } }],
    disabled: [],
  })

  // A broken edit on reload cleans up the old instance without erasing persisted settings.
  writeFileSync(file, `export const name = 'greet'; export function apply() { throw new Error('broken edit') }`)
  await assert.rejects(first.plugins.reload('greet'), /broken edit/)
  assert.equal(actions.get('greet'), undefined)
  assert.ok(!first.plugins.list().some((plugin) => plugin.name === 'greet'))
  assert.deepEqual(JSON.parse(readFileSync(join(home, 'plugins.json'), 'utf8')), {
    load: [{ source: file, config: { prefix: 'hi-' } }],
    disabled: [],
  })
  await first.root.fiber.dispose()

  // Fix the file and reboot: the persisted entry restores with the preserved config and new code.
  writePlugin('v3')
  const second = await boot({ home, cwd, defaults: ['cordis'] })
  assert.deepEqual(second.failures, [])
  assert.equal(await second.root.get('actions').invoke('greet', { who: 'pomid' }), 'hi-v3:pomid')
  await second.root.fiber.dispose()
})

test('directory package.json main resolution and restore partial-failure isolation', async () => {
  const { home, cwd } = scratch()
  const pkgPlugin = join(cwd, 'pkg-plugin')
  mkdirSync(pkgPlugin)
  writeFileSync(join(pkgPlugin, 'package.json'), JSON.stringify({ main: 'entry.mjs' }))
  writeFileSync(join(pkgPlugin, 'entry.mjs'), `
    export const name = 'pkg'
    export const actions = [{ name: 'pkg_act', description: 'pkg', execute: () => 'from-main' }]
  `)

  const { root, plugins } = await boot({ home, cwd, defaults: ['cordis', 'shell'] })
  const loaded = await plugins.load(pkgPlugin, undefined, { cwd })
  assert.equal(loaded.source, join(pkgPlugin, 'entry.mjs'))
  assert.equal(await root.get('actions').invoke('pkg_act', {}), 'from-main')
  await root.fiber.dispose()

  // Restore onto a fresh boot: core (`cordis`) stays, `shell` unloads, `pkg` loads, missing entry is reported.
  const second = await boot({ home, cwd, defaults: ['cordis', 'shell'] })
  const failures = await second.plugins.restore([
    { name: 'missing', source: join(cwd, 'does-not-exist.mjs') },
    { name: 'pkg', source: pkgPlugin },
  ], cwd)

  assert.equal(failures.length, 1)
  assert.match(failures[0], /does-not-exist\.mjs/)
  assert.deepEqual(second.plugins.list().map((plugin) => plugin.name).sort(), ['cordis', 'pkg'])
  assert.equal(await second.root.get('actions').invoke('pkg_act', {}), 'from-main')
  await second.root.fiber.dispose()
})
