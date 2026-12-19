import { mkdirSync, readFileSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { coreBridge as core } from '../bridge/core.js'

export interface PersistedPlugin {
  source: string
  config?: unknown
}

export interface SavedPlugins {
  load: PersistedPlugin[]
  disabled: string[]
}

export function settingsFile(home: string): string {
  return join(home, 'plugins.json')
}

export function readSaved(home: string): SavedPlugins {
  try {
    const data = JSON.parse(readFileSync(settingsFile(home), 'utf8'))
    // Names only: what is switched off is decided in Truss, which takes text.
    const disabled = Array.isArray(data.disabled) ? data.disabled.filter((name: unknown) => typeof name === 'string') : []
    return { load: Array.isArray(data.load) ? data.load : [], disabled }
  } catch {
    return { load: [], disabled: [] }
  }
}

function updateSaved(home: string, change: (saved: SavedPlugins) => void): void {
  const saved = readSaved(home)
  change(saved)
  mkdirSync(home, { recursive: true })
  writeFileSync(settingsFile(home), `${JSON.stringify(saved, null, 2)}\n`)
}

/** Record a loaded plugin in `plugins.json`, using Truss rules for what is remembered and enabled. */
export function persistLoad(
  home: string,
  entry: { name: string; source: string; config?: unknown; isBuiltin: boolean; isDefault: boolean },
): void {
  // What is written down is decided in Truss, where it is checked or tested that a plugin switched off
  // stays off at the next boot, one switched back on comes back, and no other is touched.
  updateSaved(home, (saved) => {
    saved.disabled = core.switchedOn(saved.disabled, entry.name)
    if (core.remembered(entry.isBuiltin, entry.isDefault)) {
      saved.load = saved.load.filter((item) => item.source !== entry.source)
      saved.load.push({ source: entry.source, config: entry.config })
    }
  })
}

/** Record an unloaded plugin as disabled in `plugins.json` and remove any persisted load entry. */
export function persistUnload(home: string, entry: { name: string; source: string }): void {
  updateSaved(home, (saved) => {
    saved.load = saved.load.filter((item) => item.source !== entry.source)
    saved.disabled = core.switchedOff(saved.disabled, entry.name)
  })
}

/** Persist the exact loaded set so future boots start with it. */
export function persistKeep(
  home: string,
  state: {
    wouldLoad: string[]
    loaded: { name: string; source: string; config: unknown; isBuiltin: boolean; isDefault: boolean }[]
  },
): void {
  const names = state.loaded.map((entry) => entry.name)
  updateSaved(home, (saved) => {
    // What is switched off is decided in Truss, where it is checked or tested that nothing loaded now is.
    saved.disabled = core.keptOff(state.wouldLoad, names)
    saved.load = state.loaded
      .filter((entry) => core.remembered(entry.isBuiltin, entry.isDefault))
      .map(({ source, config }) => ({ source, config }))
  })
}
