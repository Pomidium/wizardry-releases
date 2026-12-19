import type { Context } from '@deepseek-ai/cordis'
import { coreBridge as core } from '../bridge/core.js'
import { nativeUpdateBridge, toActionResult } from './convert.js'
import type { ActionEnv, ActionWrap, PiCall, RegisteredAction } from './types.js'

function callKey(action: RegisteredAction, params: unknown): string {
  let key = action.name
  try {
    key += JSON.stringify(params)
  } catch {}
  return key
}

/** Dispatch one registered action (custom `execute` or Pi `native`) using the shared `ActionEnv`. */
export async function dispatchAction(
  action: RegisteredAction,
  params: any,
  env: ActionEnv,
  pi?: PiCall,
): Promise<unknown> {
  if (action.execute && !(pi && action.native)) return action.execute(params, env)
  const update = pi ? pi.onUpdate : env.update && nativeUpdateBridge(env.update)
  const result = await action.native!.execute(pi?.toolCallId ?? 'invoke', params, env.signal, update, env.pi as any)
  // Convert inside the wraps: plugin callers historically see text even in action/after.
  return pi ? result : toActionResult(result)
}

/**
 * Single execution pipeline shared by `actions.invoke` and Pi tool execution.
 *
 * Owns `action/before` refusals, `around` wrap composition, `action/after` outcomes,
 * and repeated-failure tracking/walling.
 */
export class ActionExecutor {
  /** How many times in a row each call (an action with its arguments) has failed. */
  private fails = new Map<string, number>()

  constructor(
    private readonly root: Context,
    private readonly wrapsOf: (name: string) => readonly ActionWrap[],
  ) {}

  async run<T>(
    action: RegisteredAction,
    params: unknown,
    env: ActionEnv,
    body: (params: any) => Promise<T> | T,
  ): Promise<T> {
    const refusal = await this.root.serial('action/before', action, params, env)
    if (typeof refusal === 'string') throw new Error(refusal)

    const layers = this.wrapsOf(action.name).filter((wrap) => wrap.around)
    const call = layers.reduce<(params: any) => Promise<T>>(
      (next, wrap) => (nextParams) => wrap.around!(nextParams, env, next),
      async (nextParams) => body(nextParams),
    )

    const key = callKey(action, params)
    try {
      const result = await call(params)
      this.fails.delete(key)
      this.root.emit('action/after', action, params, { result })
      return result
    } catch (error: any) {
      this.root.emit('action/after', action, params, { error })
      // What a repeated failure says is decided in Truss: nothing more the first time (a_first_failure_says_nothing).
      const fails = core.failsAfter(true, this.fails.get(key) ?? 0)
      if (this.fails.size > 500) this.fails.clear()
      this.fails.set(key, fails)
      const said = String(error?.message ?? error)
      const walled = core.walled(fails, said)
      throw walled === said ? error : new Error(walled, { cause: error })
    }
  }
}
