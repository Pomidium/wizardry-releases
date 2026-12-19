import type { ActionResult } from './types.js'

/** Flatten Pi tool result content blocks to plain text. */
export function contentToText(content: readonly any[] | undefined): string {
  if (!Array.isArray(content)) return ''
  return content.map((part: any) => (part?.type === 'text' ? String(part.text ?? '') : `[${part?.type ?? 'unknown'}]`)).join('\n')
}

/** Normalize an execution return value (custom `ActionResult` or native Pi tool result) to `ActionResult`. */
export function toActionResult(value: unknown): ActionResult {
  if (typeof value === 'string') return value
  if (value && typeof value === 'object' && Array.isArray((value as any).content)) {
    const native = value as { content: readonly any[]; details?: unknown }
    return { text: contentToText(native.content), details: native.details }
  }
  return value as ActionResult
}

/** Normalize an execution return value (custom `ActionResult` or native Pi tool result) to Pi's tool result shape. */
export function toToolResult(value: unknown) {
  if (value && typeof value === 'object' && Array.isArray((value as any).content)) {
    return value as { content: any[]; details: any }
  }
  if (typeof value === 'string') {
    return { content: [{ type: 'text' as const, text: value }], details: undefined }
  }
  const result = value as { text?: string; details?: unknown } | undefined
  return { content: [{ type: 'text' as const, text: result?.text ?? '' }], details: result?.details }
}

/** Forward Pi native streaming updates to an `ActionEnv.update` text callback. */
export function nativeUpdateBridge(update: (text: string) => void) {
  return (partial: { content?: readonly any[] }) => {
    update(contentToText(partial?.content))
  }
}

/** Forward `ActionEnv.update` text chunks to a Pi `onUpdate` callback. */
export function piUpdateBridge(onUpdate: ((partial: any) => void) | undefined) {
  return (text: string) => onUpdate?.({ content: [{ type: 'text', text }], details: undefined })
}
