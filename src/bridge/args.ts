import { bit, coreProgram, many } from './wire.js'

const args = coreProgram('args')

export type Command = 'Help' | 'Version' | 'PiOnly' | 'Auth' | 'Update' | 'Export' | 'Delete' | 'Run'

/** Keep `core/args` answers in this folder from one start to the next. */
export const rememberArgs = (dir: string): void => {
  args.remember(dir)
}

/**
 * Crossing to `core/args/`: command-line parsing, Pi argument assembly, usage text,
 * plugin listing and update switch messages.
 */
export const argsBridge = {
  /** The usage text. */
  help: (): string => args.said('help'),
  /** What is said of a Pi command wizardry does not take. */
  piOnlyText: (first: string, argv: readonly string[]): string => args.said('pi_only_text', first, many(argv)),
  /** Whether the arguments ask for the list of plugins. */
  listsPlugins: (rest: readonly string[]): boolean => args.said('lists_plugins', many(rest)) === '1',
  /** A plugin as `wizardry plugins` lists it. */
  listing: (name: string, state: string, source: string, actions: readonly string[]): string =>
    args.said('listing', name, state, source, many(actions)),
  /** What the switch for automatic updates says it is now. */
  switchSaid: (on: boolean): string => args.said('switch_said', bit(on)),
  /** What was already said to a session that restarts: its messages, and its files as `@file`. */
  saidOf: (messages: readonly string[], files: readonly string[]): string[] =>
    args.listed('said_of', many(messages), many(files)),

  /** What the first command-line argument asks for. */
  commandOf: (first: string | undefined): Command => args.said('command_of', first ?? '') as Command,
  /** wizardry's own options apart from Pi's; undefined when a --plugin has no value. */
  splitArgs(argv: readonly string[]): { extra: string[]; rest: string[] } | undefined {
    const [complete, extras, ...items] = args.listed('split_args', many(argv))
    return complete === '1' ? { extra: items.slice(0, Number(extras)), rest: items.slice(Number(extras)) } : undefined
  },
  /** Pi arguments that put wizardry's colors on, unless the user asked for a theme of their own. */
  themeArgs: (rest: readonly string[], themes: string, pair: string): string[] =>
    args.listed('theme_args', many(rest), themes, pair),
  /** The arguments Pi starts with. */
  piArgs: (rest: readonly string[], sessions: string, themes: string, pair: string): string[] =>
    args.listed('pi_args', many(rest), sessions, themes, pair),
}
