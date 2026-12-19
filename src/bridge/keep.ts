import { bit, coreProgram, many } from './wire.js'

const keep = coreProgram('keep')

/** A setup that keeps conversations, and where it keeps them. */
export interface Origin {
  name: string
  dir: string
}

/** How many conversations an export took from one setup. */
export interface Tally {
  name: string
  from: string
  count: number
}

/** A command that is a link, and what it points to. */
export interface Link {
  path: string
  target: string
}

/** A path that would be deleted, and how much is in it. */
export interface Row {
  path: string
  bytes: number
}

/** What `wizardry delete` was asked. */
export interface Removal {
  what: string
  yes: boolean
  waived: boolean
  to: string
  clear: boolean
}

/** How the export that comes before a deletion ended. */
export type Exported = 'Kept' | 'Failed' | 'Waived'

/** What goes, as it is sent: how many paths and of each how much is in it, then the links. */
const gone = (rows: readonly Row[], links: readonly string[]) => [
  rows.length,
  rows.map(({ path, bytes }) => [path, bytes]),
  many(links),
]

/** Keep `core/keep` answers in this folder from one start to the next. */
export const rememberKeep = (dir: string): void => {
  keep.remember(dir)
}

/**
 * Crossing to `core/keep/`: export and delete paths, transcripts, previews and summaries.
 */
export const keepBridge = {
  /** Where conversations are kept. */
  sessionsDir: (home: string): string => keep.said('sessions_dir', home),
  /** Where an export goes: where the user said, else a folder named for the day. */
  exportDir: (chosen: string, userhome: string, day: string, again: number): string =>
    keep.said('export_dir', chosen, userhome, day, again),
  /** The setups whose conversations an export copies. */
  origins(home: string, old: string): Origin[] {
    const [own, ownDir, pi, piDir] = keep.listed('origins', home, old)
    return [{ name: own, dir: ownDir }, { name: pi, dir: piDir }]
  },
  /** Whether an export may be written to `dir`. */
  exportFits: (dir: string, home: string, old: string): boolean => keep.said('export_fits', dir, home, old) === '1',
  isConversation: (name: string): boolean => keep.said('is_conversation', name) === '1',
  /** Where a conversation goes in an export. */
  conversationTo: (dir: string, origin: string, rel: string): string =>
    keep.said('conversation_to', dir, origin, rel),
  /** The file beside a conversation that holds it as text to read. */
  readable: (path: string): string => keep.said('readable', path),
  transcriptHead: (file: string, cwd: string, started: string): string =>
    keep.said('transcript_head', file, cwd, started),
  /** One piece of a conversation as text to read; empty for what is not written down. */
  piece: (kind: string, name: string, at: string, text: string): string => keep.said('piece', kind, name, at, text),
  /** The folders of wizardry's directory that are copied as they are when no plugin exported them. */
  leftOver: (folders: readonly string[], written: readonly string[]): string[] =>
    keep.listed('left_over', many(folders), many(written)),
  leftOverLine: (name: string): string => keep.said('left_over_line', name),
  /** What an export holds, line by line. */
  exportLines: (tallies: readonly Tally[], wrote: readonly string[]): string[] =>
    keep.parted('export_lines', tallies.length, tallies.map(({ name, from, count }) => [name, from, count]), many(wrote)),
  exportReadme: (day: string, lines: readonly string[]): string => keep.said('export_readme', day, many(lines)),
  exportSaid: (dir: string, lines: readonly string[]): string => keep.said('export_said', dir, many(lines)),
  exportInside: (dir: string): string => keep.said('export_inside', dir),
  exportTaken: (dir: string): string => keep.said('export_taken', dir),
  exportBroke: (why: string): string => keep.said('export_broke', why),
  exportUsage: (): string => keep.said('export_usage'),
  /** `wizardry export [folder]`: the folder asked for (empty for none); undefined when unclear. */
  exportAsked: (argv: readonly string[]): string | undefined => keep.listed('export_asked', many(argv))[0],

  /** What `wizardry delete` was asked. */
  deleteAsked(argv: readonly string[]): Removal {
    const [what, yes, waived, to, clear] = keep.listed('delete_asked', many(argv))
    return { what, yes: yes === '1', waived: waived === '1', to, clear: clear === '1' }
  },
  /** What `wizardry delete <what>` removes; nothing when it may not. */
  doomed: (what: string, home: string, old: string, userhome: string, to: string): string[] =>
    keep.listed('doomed', what, home, old, userhome, to),
  /** Why it removes nothing, or empty when it would remove something. */
  whyNot: (what: string, home: string, old: string, userhome: string, to: string): string =>
    keep.said('why_not', what, home, old, userhome, to),
  /** Of what would be removed, what is, given --yes and how the export ended. */
  goes: (paths: readonly string[], yes: boolean, exported: Exported): string[] =>
    keep.listed('goes', many(paths), bit(yes), exported),
  /** The folders left empty by a deletion, removed only if they are. */
  emptied: (what: string, doomed: readonly string[], userhome: string): string[] =>
    keep.listed('emptied', what, many(doomed), userhome),
  /** The links that would point at nothing once `doomed` is deleted. */
  dangling: (links: readonly Link[], doomed: readonly string[]): string[] =>
    keep.listed('dangling', many(doomed), links.length, links.map(({ path, target }) => [path, target])),
  /** Where commands that are links are looked for. */
  linkDirs: (invoked: string, named: string, userhome: string): string[] =>
    keep.listed('link_dirs', invoked, named, userhome),
  oldHomeLink: (userhome: string): string => keep.said('old_home_link', userhome),
  deleteUsage: (): string => keep.said('delete_usage'),
  deletePreview: (word: string, rows: readonly Row[], links: readonly string[], to: string, waived: boolean): string =>
    keep.said('delete_preview', word, gone(rows, links), to, bit(waived)),
  deletedSaid: (rows: readonly Row[], links: readonly string[], to: string, waived: boolean): string =>
    keep.said('deleted_said', gone(rows, links), to, bit(waived)),
  nothingThere: (what: string): string => keep.said('nothing_there', what),
  exportFirstFailed: (why: string): string => keep.said('export_first_failed', why),
}
