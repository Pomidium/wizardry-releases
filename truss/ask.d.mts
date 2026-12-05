/** The machines Truss builds for, by Node's platform and architecture. */
export const TARGETS: Record<string, string>
/** What may be sent: a text, a number, or lists of them. */
export type Sent = string | number | readonly Sent[]
/** A list as it is sent: how many, then each. */
export function many(items: readonly Sent[]): Sent
/** The program of a part: `said` asks for a text, `listed` and `parted` for a list. */
export function program(url: string | URL, name: string, options?: { kept?: boolean }): {
  runs: boolean
  said: (...fields: Sent[]) => string
  listed: (...fields: Sent[]) => string[]
  parted: (...fields: Sent[]) => string[]
  /** Ask these in one run and keep the answers (a `kept` program only). */
  ahead: (questions: readonly (readonly Sent[])[]) => void
  /** Keep the answers in this folder from one start to the next (a `kept` program only). */
  remember: (dir: string) => void
}
