import { Context, Service, type Fiber } from '@deepseek-ai/cordis'
import { coreBridge as core } from './bridge/core.js'
import { builtinSource, discoverPlugins, isBuiltinSource, resolveSource } from './plugin/discovery.js'
import { createModuleLoader, loadPlugin, normalise } from './plugin/module.js'
import { persistKeep, persistLoad, persistUnload, readSaved } from './plugin/settings.js'

declare module '@deepseek-ai/cordis' {
  interface Context {
    plugins: Plugins
  }
}

export interface PluginRecord {
  name: string
  /** `builtin:<name>` or an absolute path. */
  source: string
  config: unknown
  fiber: Fiber
}

export interface PluginsConfig {
  /** wizardry's own directory, normally ~/.wizardry. */
  home: string
  builtins: Record<string, unknown>
  /** The folder of default plugins shipped with wizardry. Default: `defaults/` next to `dist/`. */
  shipped?: string
}

export { normalise }

/**
 * Owns the plugin lifecycle on the Cordis root: discovery -> boot -> load/unload/reload -> keep/restore.
 * Every plugin runs on the root context; discovery, module loading and persistence live in `./plugin/`.
 */
export class Plugins extends Service {
  private records = new Map<string, PluginRecord>()
  private defaults: string[] = []
  private cwd = process.cwd()
  private importFile = createModuleLoader()

  constructor(ctx: Context, private config: PluginsConfig) {
    super(ctx, 'plugins')
  }

  /** wizardry's own directory, normally ~/.wizardry. */
  get home() {
    return this.config.home
  }

  list() {
    const actions = this.ctx.root.get('actions')!.list()
    return [...this.records.values()].map((record) => this.describe(record, actions))
  }

  builtins() {
    return Object.keys(this.config.builtins)
  }

  /** What is loaded and from where, enough to bring another process to the same set with `restore`. */
  snapshot() {
    return [...this.records.values()].map(({ name, source, config }) => ({ name, source, config }))
  }

  /** Bring up the defaults, the plugin directories, and whatever was persisted. */
  async boot(defaults: string[], cwd: string) {
    this.defaults = defaults
    this.cwd = cwd
    const saved = readSaved(this.config.home)
    const failures: string[] = []

    for (const name of core.builtinsAtBoot(defaults, saved.disabled)) {
      await this.tryLoad(builtinSource(name), undefined, cwd, failures)
    }

    const { shipped, found } = this.discover()
    // Which of them load is decided in Truss, where it is checked or tested that a shipped default
    // steps aside for a file of the same name in a plugin directory, which is how a user changes
    // one without touching wizardry, and that nothing switched off is loaded.
    for (const entry of core.plan(shipped, found, saved.disabled)) {
      await this.tryLoad(entry.path, undefined, cwd, failures)
    }

    for (const entry of saved.load) {
      if (!core.among(this.loadedSources(), entry.source)) {
        await this.tryLoad(entry.source, entry.config, cwd, failures)
      }
    }
    return failures
  }

  /** Load a plugin from a builtin name or a file/directory path. */
  async load(source: string, config?: unknown, options: { persist?: boolean; cwd?: string } = {}) {
    const resolved = resolveSource(source, {
      cwd: options.cwd ?? process.cwd(),
      builtins: this.config.builtins,
    })
    const plugin = await loadPlugin(resolved, {
      builtins: this.config.builtins,
      importFile: this.importFile,
    })
    if (this.records.has(plugin.name)) throw new Error(core.said.alreadyLoaded(plugin.name))

    const fiber = this.ctx.root.plugin(plugin, config)
    const record: PluginRecord = { name: plugin.name, source: resolved.source, config, fiber }
    this.records.set(plugin.name, record)
    try {
      await fiber.await()
    } catch (error) {
      this.records.delete(plugin.name)
      await fiber.dispose().catch(() => {})
      throw error
    }

    if (options.persist) {
      persistLoad(this.config.home, {
        name: plugin.name,
        source: resolved.source,
        config,
        isBuiltin: resolved.kind === 'builtin',
        isDefault: this.isDefault(plugin.name),
      })
    }
    return this.describe(record)
  }

  async unload(name: string, options: { persist?: boolean } = {}) {
    const record = this.requireRemovable(name, 'unloaded')
    this.records.delete(name)
    await record.fiber.dispose()
    if (options.persist) {
      persistUnload(this.config.home, { name, source: record.source })
    }
  }

  /** Unload and load again from source, picking up edits to the file. */
  async reload(name: string) {
    const record = this.requireRemovable(name, 'reloaded')
    await this.unload(name)
    return this.load(record.source, record.config, { cwd: this.cwd })
  }

  /**
   * Make what is loaded now what loads at every start: a plugin loaded for this session is
   * loaded from now on, and one that would load but is not loaded now is switched off.
   */
  keep() {
    const loaded = [...this.records.values()]
    const { shipped, found } = this.discover()
    const wouldLoad = [...this.defaults, ...shipped.map((entry) => entry.name), ...found.map((entry) => entry.name)]
    persistKeep(this.config.home, {
      wouldLoad,
      loaded: loaded.map((record) => ({
        name: record.name,
        source: record.source,
        config: record.config,
        isBuiltin: isBuiltinSource(record.source),
        isDefault: this.isDefault(record.name),
      })),
    })
    return loaded.map((record) => record.name)
  }

  /** Make the loaded set match a snapshot: unload what it lacks, load what it has. Returns failures. */
  async restore(snapshot: { name: string; source: string; config?: unknown }[], cwd: string) {
    const failures: string[] = []
    // Which go is decided in Truss, where it is checked or tested that what the session runs on stays.
    for (const name of core.restoreUnloads([...this.records.keys()], snapshot.map((entry) => entry.name))) {
      await this.unload(name)
    }
    for (const entry of snapshot) {
      if (this.records.has(entry.name)) continue
      await this.tryLoad(entry.source, entry.config, cwd, failures)
    }
    return failures
  }

  private discover() {
    return discoverPlugins({ home: this.config.home, cwd: this.cwd, shipped: this.config.shipped })
  }

  private isDefault(name: string) {
    return this.defaults.includes(name)
  }

  private loadedSources() {
    return [...this.records.values()].map((record) => record.source)
  }

  private requireRemovable(name: string, verb: string): PluginRecord {
    const record = this.records.get(name)
    if (!record) throw new Error(core.said.notLoaded(name))
    if (core.isCore(name)) throw new Error(core.said.runsOnIt(name, verb))
    return record
  }

  private async tryLoad(source: string, config: unknown, cwd: string, failures: string[]) {
    try {
      await this.load(source, config, { cwd })
    } catch (error: any) {
      failures.push(core.said.loadFailed(source, String(error?.message ?? error)))
    }
  }

  private describe(record: PluginRecord, actions = this.ctx.root.get('actions')!.list()) {
    return {
      name: record.name,
      source: record.source,
      state: core.stateName(record.fiber.state),
      actions: actions.filter((action) => action.owner === record.name).map((action) => action.name),
    }
  }
}
