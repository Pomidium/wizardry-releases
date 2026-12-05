// What every part written in Truss is tested for: that Truss accepts its source, that the laws
// named are still clauses of it, that its copy of the shared helpers is the shared helpers, and
// that the programs in the repo are what the source builds to.

import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { existsSync, mkdtempSync, readdirSync, readFileSync } from 'node:fs'
import { homedir, tmpdir } from 'node:os'
import { basename, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { TARGETS } from '../truss/ask.mjs'

const ROOT = fileURLToPath(new URL('..', import.meta.url))
export const TRUSS = [...(process.env.PATH ?? '').split(':'), join(homedir(), '.truss', 'bin')].map((dir) => join(dir, 'truss')).find((file) => existsSync(file))
/** Pass as a test's options: it is skipped where Truss is not installed. */
export const needsTruss = { skip: !TRUSS && 'truss is not installed' }

const sources = (dir) => readdirSync(dir).filter((file) => file.endsWith('.truss') && file !== 'package.truss').sort().map((file) => [file, readFileSync(join(dir, file), 'utf8')])

/** `part` is a folder of the repo holding `truss/` and `bin/`; `laws` are clauses its source must still hold. */
export function checkPart(part, laws) {
  const dir = join(ROOT, part)
  const name = basename(part)
  assert.deepEqual(sources(join(dir, 'truss', 'wire')), sources(join(ROOT, 'truss', 'wire')), `${part}/truss/wire is not truss/wire: run \`npm run truss\``)
  const checked = spawnSync(TRUSS, ['check', 'truss', '--locked'], { cwd: dir, encoding: 'utf8' })
  assert.equal(checked.status, 0, checked.stdout + checked.stderr)
  const source = sources(join(dir, 'truss')).map(([, text]) => text).join('\n')
  for (const law of laws) assert.ok(source.includes(law), `the law "${law}" is gone from ${part}`)
  const out = mkdtempSync(join(tmpdir(), `wizardry-truss-${name}-`))
  for (const target of Object.values(TARGETS)) {
    const built = spawnSync(TRUSS, ['build', 'truss', '--target', target, '--offline', '--locked', '-o', join(out, target)], { cwd: dir, encoding: 'utf8' })
    assert.equal(built.status, 0, built.stdout + built.stderr)
    assert.ok(readFileSync(join(dir, 'bin', target, name)).equals(readFileSync(join(out, target))), `${part}/bin/${target}/${name} is stale: run \`npm run truss\``)
  }
}
