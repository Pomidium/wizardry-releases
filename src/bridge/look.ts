import { bit, coreProgram, many } from './wire.js'

const look = coreProgram('look')

/** A loaded plugin, as the header and the listings speak of it. */
export interface Loaded {
  name: string
  state: string
  source: string
}

/** Where the header's text goes, and how wide it may be. */
export type Layout = { where: 'Beside' | 'Under'; room: number }

const loaded = (items: readonly Loaded[]) => [items.length, items.map(({ name, state, source }) => [name, state, source])]

/** Keep `core/look` answers in this folder from one start to the next. */
export const rememberLook = (dir: string): void => {
  look.remember(dir)
}

/**
 * Ask `core/look` for the collapsed views of these outputs and their hidden-line hints
 * ahead of drawing them, in two batched runs.
 */
export const resultViewsAhead = (outputs: readonly string[]): void => {
  look.ahead(outputs.map((output) => ['result_view', output, bit(false)]))
  // And what is said of the lines each leaves hidden, now that it is known how many.
  look.ahead(outputs.map((output) => ['more_hint', lookBridge.resultView(output, false).more]))
}

/**
 * Crossing to `core/look/`: header layout, cap frames/colors, call titles and result views.
 */
export const lookBridge = {
  /** Items of these widths on as few lines as `width` allows: how many go on each line. */
  pack: (widths: readonly number[], sep: number, width: number): number[] =>
    look.listed('pack', many(widths), sep, Math.max(0, width)).map(Number),
  /** Where the header's text goes at this width. */
  layout(width: number, hatWidth: number): Layout {
    const [where, room] = look.listed('layout', Math.max(0, width), hatWidth)
    return { where: where as Layout['where'], room: Number(room) }
  },
  /** The header's rows with its text beside the cap. */
  headerBeside: (hat: readonly string[], lines: readonly string[], hatWidth: number): string[] =>
    look.listed('header_beside', many(hat), many(lines), hatWidth),
  /** The header's rows with its text under the cap. */
  headerUnder: (hat: readonly string[], lines: readonly string[]): string[] =>
    look.listed('header_under', many(hat), many(lines)),
  /** Whether the cap moves on this tick. */
  capMoves: (viewport: boolean, atTop: boolean): boolean => look.said('cap_moves', bit(viewport), bit(atTop)) === '1',
  nextFrame: (frame: number): number => Number(look.said('next_frame', frame)),
  /** Whether a result has nothing to show. */
  blankView: (shown: readonly string[], more: number): boolean => look.said('blank_view', many(shown), more) === '1',
  moreHint: (more: number): string => look.said('more_hint', more),
  /** The plugins, one to a row with where each comes from. */
  pluginRows: (plugins: readonly Loaded[]): string[] => look.listed('plugin_rows', loaded(plugins)),
  /** The plugins on one line, to be wrapped to the width. */
  pluginLine: (plugins: readonly Loaded[]): string => look.said('plugin_line', loaded(plugins)),
  indented: (rows: readonly string[]): string[] => look.listed('indented', many(rows)),

  /** A name as words: "plugin_load" is "plugin load". */
  words: (text: string): string => look.said('words', text),
  /** Whether a title already starts with the plugin's name. */
  mine: (title: string, owner: string): boolean => look.said('mine', title, owner) === '1',
  /** What the user sees a call named as. */
  actionTitle: (title: string | undefined, native: boolean, name: string, owner: string): string =>
    look.said('action_title', title ?? '', bit(native), name, owner),
  /** Text as the terminal shows it, with `pad` after each newline. */
  expand: (text: string, pad: string): string => look.said('expand', text, pad),
  /** The lines of a result the user is shown, how many more there are, and whether there is nothing to show. */
  resultView(output: string, expanded: boolean): { shown: string[]; more: number; blank: boolean } {
    const [more, blank, ...shown] = look.listed('result_view', output, bit(expanded))
    return { shown, more: Number(more), blank: blank === '1' }
  },

  /** The logo: a wizard's cap, row by row. */
  hat: (): string[] => look.listed('hat'),
  /** The cap's rows on one frame of its twinkle. */
  hatFrame: (frame: number): string[] => look.listed('hat_frame', frame),
  /** The frames of the small cap that stands where Pi's spinner did. */
  smallHat: (): string[] => look.listed('small_hat'),
  /** The theme color a piece of a cap is drawn in, by its first character. */
  ink: (part: string): string => look.said('ink', part),
}
