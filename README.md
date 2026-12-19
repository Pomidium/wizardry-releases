# wizardry

A CLI agent: **Pi on Cordis**. Cordis is the bottom layer, Pi is a plugin loaded onto it, and
everything the agent can do is a tool call it chooses to make.

[How the parts fit together](AGENTS.md#how-the-parts-fit-together) · [Source map](AGENTS.md#source-map)

## Install

```
curl -fsSL https://raw.githubusercontent.com/Pomidium/wizardry-releases/main/install.sh | sh
```

Or with everything the default plugins can use, which is about 700 MB more:

```
curl -fsSL https://raw.githubusercontent.com/Pomidium/wizardry-releases/main/install-full.sh | sh
```

That is the same installer with `WIZARDRY_FULL=1`: it adds [Bend](https://bend-lang.com) for the
`bend` plugin (in `~/.bend`), and [jacobian](https://github.com/morluto/jacobian) and
[hillclimb](https://github.com/rebase-energy/hillclimb) for `defintire`, both inside
`~/.wizardry/tools` with a Python of their own (installed by [uv](https://docs.astral.sh/uv/),
which it adds to `~/.local/bin` if missing). Run it over a plain install to add them later.

This repo is private; anyone can still install. Every push to `main` is copied (the tree, not its
history) to the public [Pomidium/wizardry-releases](https://github.com/Pomidium/wizardry-releases)
by `.github/workflows/mirror.yml`, and the installer and the updater fetch from there. The
workflow pushes with a deploy key held in this repo's `RELEASES_DEPLOY_KEY` secret.

wizardry runs on Apple-silicon Macs and on Linux (ARM64 and x86-64). On any other machine the
installer installs the last version that ran everywhere, and that install stays on it.

It needs git. A machine with no Node.js gets one (22.x, from nodejs.org, checked against its
checksum) inside `~/.wizardry/node`; one with a Node older than 22.19 is told to update it. It
clones into `~/.wizardry/app`, builds, links `wizardry` into `~/.local/bin`, adds that folder to
your PATH in your shell's profile if it is not there (`WIZARDRY_NO_PROFILE=1` to be told the line
and add it yourself), and installs [rtk](https://github.com/rtk-ai/rtk) if it is missing
(`WIZARDRY_SKIP_RTK=1` to skip). Run it again to update. `WIZARDRY_HOME`, `WIZARDRY_BIN_DIR`,
`WIZARDRY_REPO` and `WIZARDRY_REF` change where things go and what is installed.

## Updates

wizardry keeps itself current whenever it can. On every start, every time the agent finishes a task,
and every fifteen minutes while a session sits open, it checks the repo in the background and builds
a new version there. An open session then moves onto it as soon as the agent is idle: it starts
again in place with the same conversation, loaded plugins and half-typed prompt, and says what it
updated to (`wizardry: updated to 9493566 (...)`). A version that fails to build is rolled back and
not tried again; `~/.wizardry/update.log` has the last run.

In a session:

```
/update        check and update now
/update off    stop automatic updates
/update on     bring them back
```

The same three exist outside one as `wizardry update`, `wizardry update off` and `wizardry update on`,
and `WIZARDRY_NO_UPDATE=1` skips updates for one run. The switch is the `update` plugin, so the
agent can also turn it off with `plugin_unload update` and `persist: true`.

The copy the installer made (`~/.wizardry/app`) follows the ref it was installed from. A clone you
work in and run through `npm link` is updated too, with your work carried along: commits you have
not pushed are rebased onto the new version, and uncommitted changes are set aside and put back on
top. If any of it does not apply cleanly the clone is returned to exactly how it was, and it is not
touched during a merge or rebase or within two minutes of an edit. `/update` says why when it
holds back.

## Use

```
wizardry                      # interactive session
wizardry -p "outcome"         # run once and print
wizardry plugins              # what is loaded, and the actions each plugin provides
wizardry update [on|off]      # update now, or switch automatic updates
wizardry export [folder]      # copy every conversation and memory to a folder you keep
wizardry delete <what>        # say what would be deleted; add --yes to export, then delete
wizardry --gate               # opt out of YOLO: ask before bash, write, edit, plugin changes
wizardry --plugin ./x.ts      # load a plugin for this run
```

Every other option goes to Pi unchanged (`--model`, `--thinking`, `-c`, `-r`, `--mode json`, ...).
`wizardry auth login` signs in: it is Pi's `auth` command, run on wizardry's own logins.

In a session, `/default` makes its setup the one new sessions start with: its model and thinking
level, and the plugins loaded now (one loaded for this session loads from then on, one unloaded
stays off). `/default-agent` does the same for the agents it deploys (see `division` below).

wizardry starts with its own header, an ASCII wizard's cap, and its own blue themes: `wizardry` on a
dark terminal and `wizardry-light` on a light one (`themes/`, logo and header in `src/look.ts`).
`--use-theme <name>` picks another theme for a run, for example `--use-theme system`.

## Kept apart

wizardry is one directory, `~/.wizardry` (`WIZARDRY_HOME` moves all of it), and nothing outside it
is read or written:

| In `~/.wizardry` | What |
|---|---|
| `app/` | the program, as the installer cloned it |
| `pi/` | logins, settings and model lists of the Pi that wizardry runs |
| `sessions/` | every conversation |
| `memory/` | everything remembered |
| `plugins/`, `plugins.json` | your plugins, and which are switched on or off |
| `tools/`, `bin/` | programs installed for plugins when you ask for them (jacobian, hillclimb); not exported, since they can be installed again |

**Apart from Pi's own setup.** wizardry ships the Pi it runs and points it at `~/.wizardry/pi`,
whatever `PI_CODING_AGENT_DIR` says. A Pi installed on the same machine (`~/.pi/agent`) is another
program with another setup: its extensions, packages, skills, prompt templates, themes, MCP
servers and settings never reach a wizardry session, and neither does a project's `.pi` folder.
Pi's own update notice is off too, since updating that Pi does not change the one wizardry runs.
The first time, the logins (`auth.json`, `models.json`) and the settings that say which model is
talked to and how it is reached are copied over, once, and wizardry says so; nothing else comes
along and Pi's directory is only read. From then on the two sign in separately: a login made
in one is not made in the other, and where a provider replaces a login each time it is renewed, the
copy the other holds stops working and that one signs in again. A command the agent runs sees the
environment wizardry was started in, so `pi` run from a session is still your Pi.

**Export.** `wizardry export` copies every conversation and memory into
`~/wizardry-export-<day>` (or the folder you name, which must be new or empty: nothing is
overwritten). Conversations come from wizardry and from Pi's own setup, each twice: the `.jsonl`
exactly as it was kept, which `wizardry --session <file>` carries on, and a `.md` beside it to
read. Memories come as the store itself (`alabaster.db`), as data and as text. A plugin that keeps
data exports its own folder when the `export` event reaches it; a folder nobody exported is
copied as it is. Logins are not exported.

**Delete.** `wizardry delete <what>` says what would go and how big it is, and deletes nothing.
With `--yes` it exports first (`--to <folder>` says where, `--no-export` skips it) and deletes
only once the export is kept:

| `<what>` | Removes |
|---|---|
| `conversations` | `~/.wizardry/sessions` |
| `memories` | `~/.wizardry/memory` |
| `old` | Pi's own setup: `~/.pi/agent` with its logins, settings, conversations, extensions and the `pi` program, the `pi` command that points into it, and `~/.pi` if that leaves it empty. wizardry keeps working: it has its own logins |
| `all` | all of `~/.wizardry`, and the `wizardry` command when it points into it |

It is proven that nothing is deleted without `--yes` or after an export that failed, that what is
deleted never includes your home directory or the export, and that deleting the old setup never
touches wizardry.

## The idea

- **Cordis is the lowest level.** `boot()` creates a Cordis root context. The action registry, the
  plugin loader, the file and shell tools, and Pi itself are all plugins on it.
- **Every plugin is a tool call.** A plugin's only route to the agent is `ctx.actions.register(...)`.
  Plugins add nothing to the system prompt and get no hooks into the agent's turn (with one
  exception, `defintire`, which keeps a few lines there: see below), so the
  agent is not steered by them. It sees a list of actions and picks.
- **An action is something the agent does, not something it is.** Actions that change the agent
  (`become`, `focus`, `think`) exist, and are never applied for it.
- **You state the outcome.** The system prompt is seven lines (`basePrompt` in `src/pi.ts`): who it
  is, that tools are options, the working directory and the date. Pi's own tools, extensions,
  skills, prompt templates, themes, MCP servers and `AGENTS.md` loading are switched off, and it
  reads nothing from `~/.pi` or a project's `.pi` (see Kept apart).
- **YOLO by default.** Nothing asks for approval. `gate` is a plugin like any other.

## Builtin plugins

| Plugin | Actions |
|---|---|
| `pi` | none. Hosts Pi and declares every registered action to the model as a tool |
| `fs` | `read`, `write`, `edit` (Pi's implementations). Searching and listing are `bash`'s: one way to do a thing |
| `shell` | `bash` |
| `cordis` | `cordis_inspect`, and behind it `plugin_load`, `plugin_unload`, `plugin_reload`, `cordis_map` |
| `self` | `become` (rewrite its own standing instructions), `focus` (choose which actions are in view), `think` (reasoning level) |
| `rtk` | none. Wraps `bash` so commands [rtk](https://github.com/rtk-ai/rtk) knows run through it and return condensed output |
| `update` | none. Keeps wizardry current in the background when a task finishes (see Updates) |
| `gate` | none, not loaded by default. Asks the user before selected actions run |

`rtk` is the one plugin that changes another plugin's action, and it does so in the open: the
`bash` description says its output is condensed, and `bash` gains a `raw` parameter the agent sets
to get a command run exactly as written. All rewrite rules are rtk's own (`rtk rewrite`). If rtk is
not installed the plugin fails to load with a one-line notice and `bash` is unchanged;
`plugin_unload rtk` with `persist: true` turns it off for good.

The agent can write a plugin file, `plugin_load` it, and use the new action in the same session.

**What the agent carries every turn is kept small.** An action can wait behind another
(`after: 'cordis_inspect'`): it is out of the tool list until that one has been called in the
session, so a skill costs one short action until it is used. It is proven that nothing waits
behind an action that is not there. And a call made again unchanged that fails again comes back
with a word to change the approach; the first failure is told as it is.

## Writing a plugin

The smallest plugin needs no imports:

```js
export const name = 'dice'
export const actions = [{
  name: 'dice',
  description: 'Roll an N-sided die.',
  parameters: { type: 'object', properties: { sides: { type: 'number' } }, required: ['sides'] },
  execute: ({ sides }, env) => `d${sides}: ${1 + Math.floor(Math.random() * sides)}`,
}]
```

For lifecycle and services, export `apply(ctx, config)` (or a default function or class) and use the
Cordis context. `actions` is always injected.

```ts
import type { Context } from 'wizardry'

export const name = 'audit'
export function apply(ctx: Context) {
  ctx.on('action/after', (action, params, outcome) => { /* log it */ })
  ctx.actions.register({ name: 'audit_tail', description: '...', execute: () => '...' })
}
```

Everything a plugin registers is owned by its Cordis fiber and removed when the plugin is unloaded.
One Cordis rule bites: `ctx.effect(setup)` runs `setup` immediately and keeps its *return value* as
the cleanup on unload, so pass a function that does the setup and returns the disposer — passing the
disposer itself undoes the setup at once.

In the terminal a call is named after its plugin, then the action: `plugin_load` from `cordis` reads
**cordis plugin load**, `subagent_create` from a `subagent` plugin reads **subagent create**, with its
arguments as `key: value` beside it and the first lines of the result below (ctrl+o shows both in
full). Pi's own tools keep their names (`read`, `write`, `edit`, `$` for bash). To name a call after
a workflow instead, give the action a `title`, for example `title: 'code review'`. The title is only
what the user sees; the agent always calls the action by `name`.

Give a skill one short action that says what it is, and put `after: '<that action>'` on the ones
with long schemas: they reach the agent when the skill is called, and cost nothing before.

A plugin that injects `pi` can also give the user a slash command with
`ctx.pi.command('name', { description, words, run(args, piCtx) })`. Commands are the user's: the
agent does not see them.

Events: `action/registered`, `action/unregistered`, `action/before` (return a string to refuse the
call), `action/changed`, `action/after`, `task/end` (the agent finished and is waiting for the
user), `pi/ready` (Pi's extension API is live), `pi/session-start` (a session began, a resumed
one counts) and `export` (`(dir, wrote)`: the user asked for a copy of everything; a plugin that
keeps data in `~/.wizardry/<name>/` writes it to `<dir>/<name>/` and calls `wrote` with one line
saying what is there). `ctx.actions.wrap(name, { note, properties, around })` puts a layer around another
plugin's action, as `rtk` does. Services: `ctx.actions`, `ctx.plugins`, `ctx.pi`. They come through
a tracing proxy: calling their methods is all you should do with them — don't patch, subclass or
store them.

Per-session choices a plugin makes for the user belong on `pi/session-start`. A plugin that sets
wizardry's default model, leaving Pi's own settings alone:

```js
export const name = 'default-model'
export const inject = ['pi']
export function apply(ctx) {
  ctx.on('pi/session-start', async (api, piCtx) => {
    const model = piCtx.modelRegistry.find('radius', 'claude-fable-5-2')
    if (model) await api.setModel(model)
    api.setThinkingLevel('medium')
  })
}
```

Plugins load from `~/.wizardry/plugins/`, `./.wizardry/plugins/`, and the list in
`~/.wizardry/plugins.json`, which `plugin_load` / `plugin_unload` write when called with
`persist: true`.

A few default plugins ship in [`defaults/`](defaults) and are on for everyone:

- `agent-desktop`, [Vercel Labs’ desktop CLI](https://github.com/vercel-labs/agent-desktop),
  gives Wizardry the `agent_desktop` action for native apps. Try asking “Check desktop
  permissions” or “List the buttons in Calculator.” It runs only on demand and uses
  accessibility by default, not physical input. On macOS, allow Accessibility for the
  launching app; screen capture separately requires Screen Recording. Snapshots and tool
  arguments can contain private information and appear in session history. Temporary refs
  are isolated per plugin instance and removed on unload or normal exit. Installations
  without optional npm dependencies can omit this plugin.

- `truss`, the [Truss](https://github.com/finiteloop/truss) skill, and the agent's default
  language: it writes in Truss whatever Truss can express, and keeps another language for calls
  into libraries outside Truss, for a codebase already in one, or when you ask for one. Its rules
  are in the `truss` action's description, and calling it returns where the manual is and how to
  install Truss.
- `bend`, the [Bend 2](https://bend-lang.com) skill, for a codebase already in Bend and for what
  Truss cannot express (numbers with a fraction, the GPU): its rules are in the `bend` action's
  description, and calling it returns the language guide (install Bend with
  `curl -fsSL https://bend-lang.com/install.sh | sh`). Bend was the default language until
  December 2026.
- `memory`, what the agent remembers. A small model turns the session into short timestamped
  observations as it goes; when the context is compacted they take the place of the messages they
  were made from, and the oldest are folded into topics kept per project. Everything is in one
  SQLite file, `~/.wizardry/memory/alabaster.db`, and the agent recalls it with `mem_search`,
  `mem_timeline` and `mem_get_observations`. `/memory` shows what it holds, `/memory off` stops it
  for a session, and `<private>...</private>` in a message is never remembered. Settings go in
  `~/.wizardry/memory/config.json` (for example `{"model": "radius/claude-haiku-5-5"}`). It joins
  [pi-observational-memory](https://github.com/amosblomqvist/pi-observational-memory) and
  [claude-mem](https://github.com/thedotmack/claude-mem), with its decisions written and proven in
  Bend.

  The file is an Alabaster v1 store. Each memory is one `items` row; `memory_info` adds
  session and project details. Wizardry needs no CLI or network to store or search memory.
  With the Alabaster CLI you can also run
  `alabaster --db ~/.wizardry/memory/alabaster.db search -t observation`.
  CLI edits affect the same documents Wizardry reads, so use `wizardry export` for a
  consistent backup before editing. To restore, stop Wizardry and put the exported
  `alabaster.db` into a clean memory directory.

  On every open, Wizardry reads the old `memory.db` beside it, if present, without writing
  to it. Existing IDs stay the same. New IDs start above one billion on upgraded stores to
  leave room for older sessions still writing small IDs. Reopen after those sessions finish
  to collect late entries, folds and newer topic/journey revisions. Reopening does not
  duplicate entries. The old file is not a backup of subsequent writes.

- `when`, if-then rules: "whenever you make a UI, make it blue." Say a preference and the agent
  keeps it as a rule in `~/.wizardry/when/rules.json`, with cues for the states it can be in:
  `asked` (your message), `thinking` (its own reasoning), `doing` (an action and its arguments,
  before it runs) and `seen` (a result). A cue is a phrase of whole words; `+` joins phrases that
  must all occur, `~` joins phrases that must stand within 8 words of each other, a final `*`
  matches any ending (`"landing page"`, `"write + css"`, `"build* ~ ui"`, `"component*"`). When a cue hits, the rule's `then`, and the output of its shell command `run`
  if it has one, is put in front of the agent at that moment, once per session. Until then a rule
  costs nothing: it is not in the prompt, there is no action for it in the tool list, and no
  model is asked whether it applies. Even how to write a rule reaches the agent only when you
  sound like you are stating one. `/when` lists the rules; edit the file to change them. Its
  decisions are written in [Truss](https://github.com/finiteloop/truss)
  ([`defaults/when/truss`](defaults/when/truss)), which checks as it builds that an empty cue
  hits nothing, that with no rules none fires, that a rule fires once, and that every search of
  a text ends. Truss builds for Apple-silicon Macs and for Linux on ARM64 and x86-64; on another
  machine `when` stays out of the way.

- `queue`, tasks that wait their turn: when the agent is completely done with a task, the first
  one waiting is handed to it as the next message, at once, and so on until nothing waits.
  `/queue <task>` puts one on the list while the agent works (or say "after this, do X" and the
  agent queues it with the `queue` action); `/queue` shows the list, `/queue drop <n>` removes
  one, `/queue clear` empties it, `/queue pause` holds it and `/queue go` carries on. A task you
  stopped with Escape, or one that ended in an error, does not lead into the next: the queue is
  held with what waits in it until `/queue go`, and so is a queue found in a session you open
  again. The queue is kept in the conversation, so it survives a restart and is exported with it.
  Its decisions are written in Truss ([`defaults/queue/truss`](defaults/queue/truss)), which
  checks as it builds that nothing starts while the agent works, while the queue is held or when
  it is empty, and that a stopped or failed task never leads into the next. That tasks go first
  in, first out is tested. Like `when`, it stays out of the way on a machine Truss does not build for.

- `division`, a way for the agent to deploy agents: it cuts a task into parts, as many as the
  task has, and hands each to its own agent; all work at the same time in the same directory,
  and a part may cut again. Each part owns its own files, and what crosses between parts is said
  beforehand, best as Bend laws that one part proves and the others count on before the proof
  exists; a part with no law is held by the check alone, and a part with no file only reads and
  reports. It is a way of working, not a set of limits: how many parts, how large, and whether to
  cut at all are the agent's to judge. A cut is refused only when it would let agents undo each
  other. Its decisions are written in Truss ([`defaults/division/truss`](defaults/division/truss)),
  which checks as it builds that a cut is made only when no file is handed to two parts, no
  part is handed what is not the cutter's, every law and name is given once and the tree is not
  too deep, and that nothing else is asked of a cut. That no path then has two agents that may
  write it is tested on generated cuts.
  `/default-agent` makes this session's model and thinking level what those agents run on
  (`/default-agent provider/id` names a model, `/default-agent same` follows each session again);
  `/division` shows the choice and sets either alone. Other settings go in
  `~/.wizardry/division.json` (`depth`, `timeoutMinutes`, `agent`); every cut is logged in
  `~/.wizardry/division/runs.jsonl`, with how long each part took.

- `defintire`, which turns anything, mathematical or not, into an explicit definition and then into
  something that can be improved. `defintire_define` keeps a definition: the question it answers,
  its objects and their types, what is left undefined, its axioms in notation (those that are
  choices rather than findings are marked stipulated), examples and non-examples, and the same
  in Bend where Bend can say it. Criteria tie numbers to it, each one **exact** (a command
  computes the quantity), **proxy** (a command computes a stand-in) or **judged** (a model reads
  the candidate against a rubric), and may be a **gate**, standing for an axiom: the score is
  never higher than where the candidate stands on a gate. `defintire_measure` scores a candidate out of 100 by those
  criteria and nothing else, and says whether the score is verified (every criterion exact),
  estimated or partial. `defintire_rank` compares candidates two at a time and keeps an Elo
  rating for each, for what has no absolute number worth trusting. `defintire_climb` sends
  agents (on your `/default-agent` model) to improve a file: every attempt is measured, only one
  that scores strictly higher is kept, and the file changes only for something better. Its
  decisions are written in Truss ([`defaults/defintire/truss`](defaults/defintire/truss)), which
  checks as it builds that a score resting on a proxy or a judgment is never called verified,
  that a comparison only moves points between the two compared, and that a climb never goes
  downhill. Reading the number a command printed needs numbers with a fraction, which Truss does
  not have, so that one part stays in Bend, where it is proven
  ([`defaults/defintire/LAWS.bend`](defaults/defintire/LAWS.bend)) that no reading scores past
  the best.
  It draws on [hillclimb](https://github.com/rebase-energy/hillclimb) (a verifier scores, the
  best is kept), [Creative-Intelligence](https://github.com/DeepMathLLM/Creative-Intelligence)
  (a concept is formed from the problem it answers, by counterexample and verification) and
  [jacobian](https://github.com/morluto/jacobian) (exact, typed mathematical operations), and
  includes no code of any; when hillclimb or jacobian is installed, the method says how to hand
  a long search to the one and exact quantities to the other. They are about 650 MB together with
  the Python they need, so they are not in the plain install: the full install (see Install) adds
  them, inside `~/.wizardry/tools`, and the method gives the same command for later. Definitions are kept in
  `~/.wizardry/defintire/`, so export and delete take them along. It is the one plugin let into
  the agent's head: while loaded it keeps a few lines in the standing prompt (at most 1200
  characters), a habit of saying what a thing is before working on it and the definitions kept.
  wizardry admits it by name, and it is proven that no other plugin can add anything there;
  `plugin_unload defintire` takes the lines out.

Switch a default off with `plugin_unload` and `persist: true`; change one by putting a file or
folder of the same name in `~/.wizardry/plugins/`.
 Sessions are stored in `~/.wizardry/sessions/`. Set `WIZARDRY_HOME` to move all of it.

## The core, in Truss

wizardry's own decisions, computations and texts are written in
[Truss](https://github.com/finiteloop/truss), a language made for software that agents write,
in four parts: [`core/core`](core/core/truss) (which plugins load at start and what switching one
off or on writes down, what a restart carries over, what `focus` leaves in front of the agent,
the standing prompt, where Pi is pointed and what comes over from its own setup),
[`core/args`](core/args/truss) (how the command line is split between wizardry and Pi),
[`core/look`](core/look/truss) (how calls and results are shown, and the wizard's cap, frame by
frame) and [`core/keep`](core/keep/truss) (where an export goes and how a conversation reads in
it, what `delete` may remove and when). The default plugins built here are in Truss too. The
host around them stays TypeScript, because Pi, Cordis and plugins are JavaScript. (Until
December 2026 all of this was written in Bend.)

Each part is built to a small program for every machine Truss builds for: Apple-silicon Macs,
and Linux on ARM64 and x86-64. Those are the machines wizardry runs on. The host asks a program
a question and keeps the answer, so nothing is asked twice.

Truss checks what a function promises as it builds, and refuses to build when a promise does
not hold. What it checks here, each on the function that decides:

- **Plugins.** A plugin switched off is not loaded; a shipped default steps aside for a file of
  its name; what the session runs on is never unloaded; a file whose name starts with `.` or
  `_` is never a plugin.
- **Calls.** A title an action sets wins and Pi's own tools keep their names; a collapsed
  result accounts for every line.
- **The command line.** A theme you ask for is not overridden; a restart carries no resume and
  no other session along.
- **Kept apart.** Logins are never brought over onto a directory that is there; an old install
  is never moved over a directory that is there; a directory you named is the one used.
- **Export and delete.** Nothing is deleted without `--yes`, nor after an export that did not
  finish; what is deleted never includes your home directory or the export; and deleting the
  old setup removes nothing that is wizardry's directory, holds it, or is inside it.
- **The agent's tools.** `focus` can never be put away; an action that waits behind one nobody
  registered is not put away; a first failure is told as it is.
- **The caps.** Every piece is drawn in one of four theme colors; the cap rests once it has
  scrolled away.

Truss states what a function answers, not what it writes out, and not what holds of every item
of a list it reads. So the rest of what used to be proven (that everything not switched off
does load, that arguments reach Pi in order, that an argument on the title line never passes
72 characters, that every frame of the cap is the same size) is tested on generated inputs
instead, and every part was compared with the Bend it replaced on thousands of inputs before
that was deleted. Neither reaches Pi, Cordis, the file system or the updater's shell script:
those are covered by the tests, which boot a real Cordis root and pin what wizardry counts on
each library to do.

The programs are committed, so building and running wizardry does not need Truss. Changing a
`.truss` file does: `npm run truss` checks every part and builds its programs. One piece is
still [Bend](https://bend-lang.com): reading the number a `defintire` command printed, which
needs numbers with a fraction and Truss has whole numbers only.

## Develop

```
npm install --ignore-scripts
npm test          # builds, then runs test/*.test.mjs
npm run truss     # after editing a .truss file (needs truss)
npm run core      # after editing the one .bend file (needs bend), then the same
npm link          # puts `wizardry` on PATH
```

Requires Node 22.19 or newer. [AGENTS.md](AGENTS.md) maps the framework for agents working on it:
which copy of the repo runs, what each file owns, and the Cordis rules that bite.
