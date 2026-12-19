// Check static runtime edges, after TypeScript erases type-only imports. Ignore stale dist files.
import assert from 'node:assert/strict'
import { globSync, readFileSync } from 'node:fs'
import { dirname, join, posix } from 'node:path'
import test from 'node:test'
import { fileURLToPath } from 'node:url'
import ts from 'typescript'

const root = fileURLToPath(new URL('..', import.meta.url))
const graph = new Map()
for (const source of globSync('src/**/*.ts', { cwd: root })) {
  const file = source.slice(4, -3) + '.js'
  const js = readFileSync(join(root, 'dist', file), 'utf8')
  const edges = ts.preProcessFile(js, true, true).importedFiles
    .map(({ fileName }) => fileName).filter(path => path.startsWith('.'))
    .map(path => posix.join(dirname(file), path))
  graph.set(file, edges)
}

test('runtime imports have no cycles', () => {
  const done = new Set()
  function visit(file, path) {
    if (done.has(file)) return
    assert.ok(!path.includes(file), [...path, file].join(' → '))
    for (const next of graph.get(file) ?? []) visit(next, [...path, file])
    done.add(file)
  }
  for (const file of graph.keys()) visit(file, [])
})

test('only boot assembles builtins; plugins and adapters never import their hosts', () => {
  for (const [from, edges] of graph) for (const to of edges) {
    const edge = `${from} → ${to}`
    if (to.startsWith('plugins/')) assert.equal(from, 'boot.js', edge)
    if (to.startsWith('../defaults/')) assert.fail(edge)
    if (to === 'core.js') assert.equal(from, 'bin.js', edge)
    if (to === '../truss/ask.mjs') assert.equal(from, 'bridge/wire.js', edge)
    if (from.startsWith('plugin/')) assert.match(to, /^(plugin|bridge)\//, edge)
    if (from.startsWith('action/')) assert.match(to, /^(action\/|bridge\/|look\.js$)/, edge)
  }
})
