import { existsSync, readdirSync, readFileSync, statSync } from 'node:fs'
import { homedir } from 'node:os'
import { isAbsolute, join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { coreBridge as core } from '../bridge/core.js'

export interface PluginEntry {
  name: string
  path: string
}

export type ResolvedSource =
  | { kind: 'builtin'; name: string; source: string }
  | { kind: 'file'; path: string; source: string }

export const BUILTIN_PREFIX = 'builtin:'

const MODULE_FILES = ['.ts', '.mts', '.js', '.mjs']

export function isBuiltinSource(source: string): boolean {
  return source.startsWith(BUILTIN_PREFIX)
}

export function builtinSource(name: string): string {
  return `${BUILTIN_PREFIX}${name}`
}

/** Default folder of shipped plugins: `defaults/` next to `dist/`. */
export function defaultShippedDir(): string {
  return fileURLToPath(new URL('../../defaults', import.meta.url))
}

/** The loadable entry file of a plugin directory, or undefined if none exists. */
export function entryFile(dir: string): string | undefined {
  try {
    const main = JSON.parse(readFileSync(join(dir, 'package.json'), 'utf8')).main
    if (typeof main === 'string' && existsSync(join(dir, main))) return join(dir, main)
  } catch {}
  for (const ext of MODULE_FILES) {
    if (existsSync(join(dir, `index${ext}`))) return join(dir, `index${ext}`)
  }
  return undefined
}

/** The loadable plugins in a directory, by file name without extension. */
export function pluginFiles(dir: string): PluginEntry[] {
  if (!existsSync(dir)) return []
  return readdirSync(dir).sort().flatMap((entry) => {
    const path = join(dir, entry)
    const folder = statSync(path).isDirectory()
    return core.usable(entry, folder, folder && !!entryFile(path)) ? [{ name: core.stem(entry), path }] : []
  })
}

/** Discover shipped defaults and plugins in the home and project plugin directories. */
export function discoverPlugins(options: { home: string; cwd: string; shipped?: string }) {
  const shipped = pluginFiles(options.shipped ?? defaultShippedDir())
  // Both directories are the same one when wizardry runs from its own home's parent (e.g. ~).
  const found = core
    .pluginDirs(join(options.home, 'plugins'), join(options.cwd, '.wizardry', 'plugins'))
    .flatMap((dir) => pluginFiles(dir))
  return { shipped, found }
}

/** Resolve a plugin source (builtin name, `builtin:<name>`, or file/directory path). */
export function resolveSource(
  source: string,
  options: { cwd: string; builtins: Record<string, unknown> },
): ResolvedSource {
  const prefixed = isBuiltinSource(source)
  const bare = prefixed ? source.slice(BUILTIN_PREFIX.length) : source
  if (core.isBuiltinSource(prefixed, bare in options.builtins, existsSync(resolve(options.cwd, source)))) {
    return { kind: 'builtin', name: bare, source: builtinSource(bare) }
  }
  if (prefixed) throw new Error(core.said.noBuiltin(bare, Object.keys(options.builtins)))
  const inHome = core.underHome(source)
  const expanded = inHome === undefined ? source : join(homedir(), inHome)
  const path = isAbsolute(expanded) ? expanded : resolve(options.cwd, expanded)
  if (!existsSync(path)) throw new Error(core.said.noPluginAt(path))
  if (statSync(path).isDirectory()) {
    const file = entryFile(path)
    if (!file) throw new Error(core.said.noEntry(path))
    return { kind: 'file', path: file, source: file }
  }
  return { kind: 'file', path, source: path }
}
