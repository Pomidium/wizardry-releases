import type { ExtensionContext, ToolDefinition } from '@earendil-works/pi-coding-agent'

/** What an action hands back: plain text, or text plus structured details. */
export type ActionResult = string | { text: string; details?: unknown }

/** What an action is told about the call it is serving. */
export interface ActionEnv {
  cwd: string
  signal?: AbortSignal
  /** Stream partial output while the action runs. */
  update?: (text: string) => void
  /** The Pi extension context of the calling session, when Pi made the call. */
  pi?: ExtensionContext
}

/**
 * An action: one thing the agent may choose to do.
 *
 * `parameters` is a JSON Schema object (TypeBox schemas are JSON Schema).
 * `native` carries a ready-made Pi tool definition instead of `parameters`/`execute`.
 */
export interface Action<P = any> {
  name: string
  description: string
  /**
   * What the user sees a call to this action named as. Default: the plugin's name, then the
   * action's, as words ("subagent create"). The agent always calls it by `name`.
   */
  title?: string
  /**
   * The name of an action this one waits behind: it is not in the agent's tool list until that
   * one has been called in the session. For a skill's working actions, behind the one that
   * explains it. Waiting behind an action nobody registered is not waiting.
   */
  after?: string
  parameters?: Record<string, unknown>
  execute?: (params: P, env: ActionEnv) => ActionResult | Promise<ActionResult>
  native?: ToolDefinition<any, any>
}

/**
 * A layer one plugin puts around another plugin's action. It can add parameters and a note to
 * the description, and run code around the call. It lasts as long as the plugin that added it.
 */
export interface ActionWrap {
  /** Appended to the action's description, so the agent can see what the layer does. */
  note?: string
  /** Extra JSON Schema properties the layer accepts on the action's parameters. */
  properties?: Record<string, unknown>
  /** Run around the call. Pass (possibly changed) params to `next`; the layer's own properties must be removed. */
  around?: (params: any, env: ActionEnv, next: (params: any) => Promise<any>) => Promise<any>
}

export interface RegisteredAction extends Action {
  /** Name of the plugin whose fiber owns the action. */
  owner: string
}

/** Present only for a Pi tool call. Plugin calls receive text; Pi keeps native content blocks. */
export interface PiCall {
  toolCallId: string
  onUpdate?: (partial: any) => void
}
