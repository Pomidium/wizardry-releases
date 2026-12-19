// Architectural closure: an independent default adds an owner, not a new host mechanism.
import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { globSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { dirname, join, posix } from 'node:path'
import test from 'node:test'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import { pluginFiles } from '../dist/plugin/discovery.js'
import { boot } from '../dist/index.js'

const root = fileURLToPath(new URL('..', import.meta.url))
const owner = file => file.split('/')[1]

// A top-level file is itself a plugin. A directory may have private helpers.
function violations(file, text) {
  const bad = []
  for (const { fileName: spec } of ts.preProcessFile(text, true, true).importedFiles) {
    if (spec.startsWith('.')) {
      const target = posix.join(dirname(file), spec)
      if (target === 'truss/ask.mjs') continue
      if (target.startsWith('defaults/') && owner(target) === owner(file)) continue
    } else if (!/^(wizardry\/|file:|\/)/.test(spec)) continue
    bad.push(`${file} → ${spec}`)
  }
  return bad
}

test('defaults use their own files, the shared Truss wire or public APIs', () => {
  const bad = []
  for (const file of globSync('defaults/**/*.{js,mjs,ts,mts,cjs,cts}', { cwd: root, exclude: ['**/node_modules/**'] })) {
    bad.push(...violations(file, readFileSync(join(root, file), 'utf8')))
  }
  assert.deepEqual(bad, [], 'Private imports detected. Use a public API or Cordis event instead.')
})

test('a helper is local; a sibling plugin or private host import is not', () => {
  const file = 'defaults/example/index.js'
  assert.deepEqual(violations(file, `import './helper.js'; import 'wizardry'`), [])
  for (const source of [`import '../other/index.js'`, `export * from '../../src/pi.js'`,
    `require('../../dist/plugins.js')`, `import('wizardry/src/actions.js')`]) {
    assert.equal(violations(file, source).length, 1, source)
  }
})

const plugin = name => `export const name = '${name}'
export const actions = [{ name, description: name, execute: () => name }]`

for (const count of [0, 100]) test(`same extension with ${count} unrelated plugins: add, call, remove`, async t => {
  const dir = mkdtempSync(join(tmpdir(), 'wizardry-closure-'))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  const shipped = join(dir, 'defaults')
  mkdirSync(shipped)
  for (let i = 0; i < count; i++) writeFileSync(join(shipped, `peer${i}.js`), plugin(`peer${i}`))
  writeFileSync(join(shipped, 'example.js'), plugin('example'))
  const { root, plugins, failures } = await boot({ home: dir, cwd: dir, shipped, defaults: [] })
  t.after(() => root.fiber.dispose())
  assert.deepEqual(failures, [])
  const actions = root.get('actions')
  const peers = actions.list().filter(a => a.owner !== 'example')
  assert.equal(peers.length, count)
  assert.equal(await actions.invoke('example', {}), 'example')
  await plugins.unload('example')
  assert.deepEqual(actions.list(), peers)
  assert.equal(plugins.snapshot().length, count)
  for (const peer of peers) assert.equal(await actions.invoke(peer.name, {}), peer.name)
})

// Optional diff gate: only for a change claiming to add ONE independent default.
function checkAddition(paths, existing, discovered) {
  const runtime = paths.filter(p => /^(src|core|truss|defaults)\//.test(p))
  const additions = runtime.filter(p => p.startsWith('defaults/') && !existing.has(owner(p)))
  assert.ok(additions.length, 'No new default found; check the base revision and untracked files.')
  const prefix = `defaults/${owner(additions[0])}`
  const outside = runtime.filter(p => p !== prefix && !p.startsWith(`${prefix}/`))
  assert.deepEqual(outside, [], `Outside ${prefix}: ${outside.join(', ')}. Separate host changes from the extension.`)
  if (discovered) assert.ok(discovered.has(prefix), `${prefix}: no discoverable plugin entry`)
  return `${prefix}: ${runtime.length} runtime file(s); 0 host edits; 0 peer edits`
}

test('an empty change, existing owner, second plugin or host edit cannot pass as one addition', () => {
  const existing = new Set(['old'])
  const added = 'defaults/new/index.js'
  assert.match(checkAddition([added, 'defaults/new/helper.js', 'README.md'], existing), /0 host edits/)
  for (const paths of [[], ['defaults/old/index.js'], [added, 'defaults/old/index.js'], [added, 'defaults/two.js'], [added, 'src/boot.ts']]) {
    assert.throws(() => checkAddition(paths, existing), assert.AssertionError)
  }
})

if (process.env.CLOSURE_BASE !== undefined) test('independent plugin change footprint', t => {
  const git = (...args) => execFileSync('git', args, { cwd: root, encoding: 'utf8' }).split('\0').filter(Boolean)
  const [revision] = git('rev-parse', '--verify', '--end-of-options', `${process.env.CLOSURE_BASE}^{commit}`)
  const base = revision.trim()
  const existing = new Set(git('ls-tree', '-z', '--name-only', `${base}:defaults`))
  const paths = [...git('diff', '--no-renames', '--name-only', '-z', base, '--'), ...git('ls-files', '-z', '--others', '--exclude-standard')]
  const discovered = new Set(pluginFiles(join(root, 'defaults')).map(entry => posix.relative(root, entry.path)))
  t.diagnostic(checkAddition(paths, existing, discovered))
})

test('handwritten host and plugin modules stay within the 1,000-line budget', () => {
  const generated = new Set(['defaults/memory/core.mjs', 'defaults/defintire/core.mjs'])
  for (const file of globSync('{src,defaults}/**/*.{js,mjs,ts,mts,cjs,cts}', { cwd: root, exclude: ['**/node_modules/**'] })) {
    if (generated.has(file)) continue
    const lines = readFileSync(join(root, file), 'utf8').trimEnd().split('\n').length
    assert.ok(lines <= 1000, file + ': ' + lines + ' lines; split by responsibility')
  }
})
