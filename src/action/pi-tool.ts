import type { ExtensionContext, ToolDefinition } from '@earendil-works/pi-coding-agent'
import { Text } from '@earendil-works/pi-tui'
import type { Actions } from '../actions.js'
import { actionTitle, callText, outputOf, resultText } from '../look.js'
import { piUpdateBridge, toToolResult } from './convert.js'
import type { ActionEnv, RegisteredAction } from './types.js'

function piEnv(
  signal: AbortSignal | undefined,
  onUpdate: ((partial: any) => void) | undefined,
  piCtx: ExtensionContext,
): ActionEnv {
  return {
    cwd: piCtx?.cwd ?? process.cwd(),
    signal,
    pi: piCtx,
    update: piUpdateBridge(onUpdate),
  }
}

/**
 * Adapt a registered Cordis action to a Pi `ToolDefinition`.
 *
 * Execution delegates to `actions.execute` (the same pipeline `actions.invoke` uses);
 * this leaf owns only Pi-specific env/result adaptation and TUI rendering.
 */
export function toPiTool(actions: Actions, action: RegisteredAction): ToolDefinition<any, any> {
  const { name } = action
  const shown = actions.describe(action)

  const execute: ToolDefinition<any, any>['execute'] = async (id, params, signal, onUpdate, piCtx) => {
    const result = await actions.execute(name, params, piEnv(signal, onUpdate, piCtx), {
      toolCallId: id,
      onUpdate,
    })
    return toToolResult(result)
  }

  if (action.native) {
    return {
      ...action.native,
      description: shown.description,
      parameters: shown.parameters,
      execute,
    }
  }

  return {
    name,
    label: actionTitle(action),
    description: shown.description,
    parameters: shown.parameters,
    // How the call reads to the user. Pi's own tools (the `native` branch above) bring their own.
    renderCall: (args, theme, context) => {
      const text = context.lastComponent instanceof Text ? context.lastComponent : new Text('', 0, 0)
      text.setText(callText(action, args, theme, context.expanded))
      return text
    },
    renderResult: (result, { expanded }, theme, context) => {
      const text = context.lastComponent instanceof Text ? context.lastComponent : new Text('', 0, 0)
      const output = outputOf(result.content)
      text.setText(resultText(output, theme, expanded))
      return text
    },
    execute,
  }
}
