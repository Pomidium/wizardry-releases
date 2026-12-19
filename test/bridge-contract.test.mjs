import assert from 'node:assert/strict'
import childProcess, { spawnSync } from 'node:child_process'
import { existsSync, readFileSync } from 'node:fs'
import { syncBuiltinESMExports } from 'node:module'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import { argsBridge } from '../dist/bridge/args.js'
import { briefAhead, coreBridge } from '../dist/bridge/core.js'
import { keepBridge } from '../dist/bridge/keep.js'
import { lookBridge, resultViewsAhead } from '../dist/bridge/look.js'
import {
  CORE_PARTS,
  INSTALLER_PATH,
  assertSupportedPlatform,
  coreProgram,
  unsupportedPlatformMessage,
} from '../dist/bridge/wire.js'
import { core } from '../dist/core.js'

const ROOT = fileURLToPath(new URL('..', import.meta.url))

function countSpawns(fn) {
  const real = childProcess.spawnSync
  let runs = 0
  childProcess.spawnSync = (...args) => {
    runs++
    return real(...args)
  }
  syncBuiltinESMExports()
  try {
    fn()
    return runs
  } finally {
    childProcess.spawnSync = real
    syncBuiltinESMExports()
  }
}

test('bridge modules own disjoint methods and core facade preserves exact identity for every export', () => {
  const bridges = [
    ['core', coreBridge],
    ['args', argsBridge],
    ['keep', keepBridge],
    ['look', lookBridge],
  ]

  const seen = new Map()
  for (const [part, bridge] of bridges) {
    for (const key of Object.keys(bridge)) {
      assert.equal(seen.has(key), false, `duplicate key "${key}" in ${part} and ${seen.get(key)}`)
      seen.set(key, part)
      assert.equal(core[key], bridge[key], `core.${key} must forward exact reference from ${part}Bridge`)
    }
  }

  assert.deepEqual(
    Object.keys(core).sort(),
    [...seen.keys(), 'remember', 'drawAhead'].sort(),
    'core facade adds only cross-program remember and drawAhead',
  )
  assert.equal(core.said, coreBridge.said)
  assert.equal(Object.keys(core.said).length, 20)
})

test('coreProgram returns one cached program instance per Truss part and all four resolve relative to dist', () => {
  assert.equal(INSTALLER_PATH, join(ROOT, 'install.sh'))
  assert.equal(existsSync(INSTALLER_PATH), true, 'installer path resolves to repo install.sh')

  const instances = CORE_PARTS.map((part) => coreProgram(part))
  assert.equal(new Set(instances).size, 4, 'four distinct program instances')

  for (const part of CORE_PARTS) {
    const instance = coreProgram(part)
    assert.equal(coreProgram(part), instance, `coreProgram('${part}') preserves singleton identity`)
    assert.equal(instance.runs, true, `core/${part} program is reachable and answers ready`)
  }
})

test('narrow bridges and core facade share kept answer caches without spawning twice', () => {
  const token = `bridge-cache-${process.pid}-${Date.now()}`

  // Prime each program through its narrow bridge, then ask via the core facade.
  const narrowCore = coreBridge.brief(token)
  const narrowArgs = argsBridge.piOnlyText(token, [token])
  const narrowKeep = keepBridge.sessionsDir(`/tmp/${token}`)
  const narrowLook = lookBridge.words(`${token}_item`)

  const facadeRuns = countSpawns(() => {
    assert.equal(core.brief(token), narrowCore)
    assert.equal(core.piOnlyText(token, [token]), narrowArgs)
    assert.equal(core.sessionsDir(`/tmp/${token}`), narrowKeep)
    assert.equal(core.words(`${token}_item`), narrowLook)
  })
  assert.equal(facadeRuns, 0, 'core facade reuses answers cached by narrow bridges')

  // Narrow ahead helpers warm the exact cache read by core.*
  const aheadValue = `ahead-val-${token}`
  const aheadOutput = Array.from({ length: 12 }, (_, i) => `${token}-line-${i}`).join('\n')
  const aheadRuns = countSpawns(() => {
    briefAhead([aheadValue])
    resultViewsAhead([aheadOutput])
  })
  assert.equal(aheadRuns, 3, 'one run for brief, one for result_view, one for more_hint')

  const afterAheadRuns = countSpawns(() => {
    const view = core.resultView(aheadOutput, false)
    assert.ok(view.more > 0)
    assert.ok(core.moreHint(view.more).length > 0)
    assert.equal(core.brief(aheadValue), coreBridge.brief(aheadValue))
  })
  assert.equal(afterAheadRuns, 0, 'no spawns after narrow ahead helpers warmed the cache')
})

test('unsupported platform guard reports fallback instructions and exits before program setup', () => {
  // Supported targets do not write or exit.
  for (const [platform, arch] of [['darwin', 'arm64'], ['linux', 'arm64'], ['linux', 'x64']]) {
    let wrote = ''
    let exited = false
    assertSupportedPlatform(platform, arch, (text) => { wrote += text }, () => { exited = true; throw new Error('unexpected exit') })
    assert.equal(wrote, '')
    assert.equal(exited, false)
  }

  // Unsupported target writes the exact message and exits with 1.
  let stderr = ''
  let code = -1
  assert.throws(() => {
    assertSupportedPlatform(
      'win32',
      'x64',
      (text) => { stderr += text },
      (status) => { code = status; throw new Error('exited') },
    )
  }, /exited/)
  assert.equal(code, 1)
  assert.equal(stderr, unsupportedPlatformMessage('win32', 'x64'))
  assert.match(stderr, /win32 x64/)
  assert.match(stderr, /WIZARDRY_REF=everywhere/)
  assert.ok(stderr.includes(INSTALLER_PATH))

  // Real subprocess check: importing a narrow bridge on an unsupported platform exits before program setup.
  const probe = [
    `Object.defineProperty(process, 'platform', { value: 'win32' })`,
    `Object.defineProperty(process, 'arch', { value: 'x64' })`,
    `await import('./dist/bridge/args.js')`,
  ].join('; ')
  const ran = spawnSync(process.execPath, ['--input-type=module', '-e', probe], { cwd: ROOT, encoding: 'utf8' })
  assert.equal(ran.status, 1)
  assert.equal(ran.stdout, '')
  assert.match(ran.stderr, /this one is win32 x64\./)
  assert.match(ran.stderr, /WIZARDRY_REF=everywhere/)
})

test('bridge import graph is a strict acyclic DAG with no cross-program imports', () => {
  const importsOf = (rel) => {
    const text = readFileSync(join(ROOT, rel), 'utf8')
    return [...text.matchAll(/^\s*import\s+(?:[\s\S]*?\s+from\s+)?['"]([^'"]+)['"]/gm)].map((m) => m[1])
  }

  assert.deepEqual(importsOf('dist/bridge/wire.js').sort(), ['../../truss/ask.mjs', 'node:url'])
  for (const part of CORE_PARTS) {
    assert.deepEqual(
      importsOf(`dist/bridge/${part}.js`),
      ['./wire.js'],
      `dist/bridge/${part}.js must depend only on ./wire.js`,
    )
  }
  assert.deepEqual(
    importsOf('dist/core.js').sort(),
    ['./bridge/args.js', './bridge/core.js', './bridge/keep.js', './bridge/look.js'],
  )
})
