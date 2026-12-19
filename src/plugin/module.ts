import { basename } from 'node:path'
import { fileURLToPath } from 'node:url'
import { Context, Inject, Service } from '@deepseek-ai/cordis'
import { createJiti } from 'jiti'
import type { Action } from '../actions.js'
import { coreBridge as core } from '../bridge/core.js'
import type { ResolvedSource } from './discovery.js'

/** Create an uncached jiti file importer with `wizardry` and `cordis` aliases. */
export function createModuleLoader(): (path: string) => Promise<unknown> {
  const jiti = createJiti(import.meta.url, {
    moduleCache: false,
    fsCache: false,
    alias: {
      wizardry: fileURLToPath(new URL('../index.js', import.meta.url)),
      cordis: fileURLToPath(import.meta.resolve('@deepseek-ai/cordis')),
    },
  })
  return (path: string) => jiti.import(path)
}

/** Load a resolved builtin or file source and normalise it into a Cordis plugin object. */
export async function loadPlugin(
  resolved: ResolvedSource,
  options: { builtins: Record<string, unknown>; importFile: (path: string) => Promise<unknown> },
) {
  const module = resolved.kind === 'builtin'
    ? options.builtins[resolved.name]
    : await options.importFile(resolved.path)
  const fallback = resolved.kind === 'builtin' ? resolved.name : core.stem(basename(resolved.path))
  const forced = resolved.kind === 'builtin' ? resolved.name : undefined
  return normalise(module, fallback, forced)
}

/**
 * Accept the shapes a plugin module can take and return one Cordis object plugin.
 *
 * A module is a function `(ctx, config)`, a class, an object with `apply`, or a bare
 * `actions` array; the first three may sit on the default export or be the module itself.
 * `actions` is always injected, so a plugin can call `ctx.actions.register` without declaring it.
 */
export function normalise(module: any, fallbackName: string, forcedName?: string) {
  const exported = module?.default ?? module
  const body = typeof exported === 'function' || typeof exported?.apply === 'function'
    ? exported
    : typeof module?.apply === 'function' ? module : undefined
  const declared: Action[] | undefined = exported?.actions ?? module?.actions
  if (!body && !Array.isArray(declared)) {
    throw new TypeError('a plugin exports a function (ctx, config), a class, an object with apply(), or an `actions` array')
  }

  const pick = (key: string) => exported?.[key] ?? module?.[key]
  const ownName = typeof body === 'function' ? body.name : undefined
  const exportedName = typeof exported === 'function' ? undefined : exported?.name
  const name = core.pickName([forcedName, exportedName, module?.name, ownName, fallbackName])
  const isClass = typeof body === 'function' && /^class[\s{]/.test(Function.prototype.toString.call(body))

  return {
    name,
    inject: { actions: null, ...Inject.resolve(pick('inject')) },
    Config: pick('Config'),
    apply(ctx: Context, config: unknown) {
      for (const action of declared ?? []) ctx.actions.register(action)
      if (!body) return
      if (isClass) return new body(ctx, config)?.[Service.init]?.()
      return typeof body === 'function' ? body(ctx, config) : body.apply(ctx, config)
    },
  }
}
