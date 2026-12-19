import { Context, Service } from '@deepseek-ai/cordis'
import { toActionResult } from './action/convert.js'
import { ActionExecutor, dispatchAction } from './action/execute.js'
import type { Action, ActionEnv, ActionResult, ActionWrap, PiCall, RegisteredAction } from './action/types.js'
import { coreBridge as core } from './bridge/core.js'

export type { Action, ActionEnv, ActionResult, ActionWrap, PiCall, RegisteredAction } from './action/types.js'

declare module '@deepseek-ai/cordis' {
  interface Context {
    actions: Actions
  }
  interface Events {
    /** An action became available. */
    'action/registered'(action: RegisteredAction): void
    /** An action's description or parameters changed because a wrap was added or removed. */
    'action/changed'(action: RegisteredAction): void
    /** An action went away, normally because its plugin was unloaded. */
    'action/unregistered'(action: RegisteredAction): void
    /** Serial. Return a string to refuse the call; the string is the reason given to the agent. */
    'action/before'(action: RegisteredAction, params: unknown, env: ActionEnv): string | void | Promise<string | void>
    /** An action finished or threw. */
    'action/after'(action: RegisteredAction, params: unknown, outcome: { result?: unknown; error?: unknown }): void
  }
}

/** The registry of actions. Registration is owned by the calling plugin's fiber. */
export class Actions extends Service {
  private store = new Map<string, RegisteredAction>()
  private wraps = new Map<string, ActionWrap[]>()
  private executor: ActionExecutor

  constructor(ctx: Context) {
    super(ctx, 'actions')
    this.executor = new ActionExecutor(ctx.root, (name) => this.wraps.get(name) ?? [])
  }

  /** Register an action for as long as the calling plugin stays loaded. */
  register(action: Action) {
    const ctx = this.ctx
    const name = action.name ?? action.native?.name
    if (!name) throw new TypeError('an action needs a name')
    if (!action.native && typeof action.execute !== 'function') {
      throw new TypeError(core.said.needsExecute(name))
    }
    if (this.store.has(name)) {
      throw new Error(core.said.alreadyRegistered(name, this.store.get(name)!.owner))
    }
    const entry: RegisteredAction = {
      ...action,
      name,
      description: action.description ?? action.native?.description ?? '',
      owner: ctx.fiber.name,
    }
    return ctx.effect(() => {
      this.store.set(name, entry)
      ctx.root.emit('action/registered', entry)
      return () => {
        if (this.store.get(name) !== entry) return
        this.store.delete(name)
        ctx.root.emit('action/unregistered', entry)
      }
    }, `actions.register("${name}")`)
  }

  /** Put a layer around the named action for as long as the calling plugin stays loaded. */
  wrap(name: string, wrap: ActionWrap) {
    const ctx = this.ctx
    const changed = () => {
      const action = this.store.get(name)
      if (action) ctx.root.emit('action/changed', action)
    }
    return ctx.effect(() => {
      this.wraps.set(name, [...(this.wraps.get(name) ?? []), wrap])
      changed()
      return () => {
        const rest = (this.wraps.get(name) ?? []).filter((entry) => entry !== wrap)
        if (rest.length) this.wraps.set(name, rest)
        else this.wraps.delete(name)
        changed()
      }
    }, `actions.wrap("${name}")`)
  }

  /** The description and parameter schema the agent is shown, with every wrap applied. */
  describe(action: RegisteredAction) {
    const wraps = this.wraps.get(action.name) ?? []
    const base: any = action.native?.parameters ?? action.parameters ?? { type: 'object', properties: {} }
    const extra = Object.assign({}, ...wraps.map((wrap) => wrap.properties ?? {}))
    const notes = wraps.map((wrap) => wrap.note ?? '')
    return {
      description: core.described(action.description, notes),
      parameters: Object.keys(extra).length ? { ...base, properties: { ...base.properties, ...extra } } : base,
    }
  }

  get(name: string) {
    return this.store.get(name)
  }

  list() {
    return [...this.store.values()]
  }

  /**
   * Look up and execute a registered action through the single shared pipeline
   * (events, wraps, cancellation, failure walling). Preserves the calling surface’s result shape.
   */
  async execute(
    name: string,
    params: unknown,
    env: ActionEnv = { cwd: process.cwd() },
    pi?: PiCall,
  ): Promise<unknown> {
    const action = this.store.get(name)
    if (!action) {
      throw new Error(pi ? core.said.actionGone(name) : core.said.noAction(name))
    }
    return this.run(action, params, env, (nextParams) => dispatchAction(action, nextParams, env, pi))
  }

  /** Run an action outside a Pi tool call, for example from another plugin. */
  async invoke(name: string, params: unknown, env: ActionEnv = { cwd: process.cwd() }): Promise<ActionResult> {
    return toActionResult(await this.execute(name, params, env))
  }

  /** Run one execution through the before/after events and the action's wraps. */
  async run<T>(action: RegisteredAction, params: unknown, env: ActionEnv, body: (params: any) => Promise<T> | T): Promise<T> {
    return this.executor.run(action, params, env, body)
  }
}
