# AGENTS.md

A map of wizardry for agents working on it. Read this before touching the code; it exists because
every fact in it was once learned the expensive way.

Note: wizardry runs Pi with `--no-context-files`, so sessions never see this file on their own —
inside a session, retrieve it with the `cordis_map` action, which reads the AGENTS.md shipped next
to the running install. The short manual for writing plugins in-session is the `shape` text in
`core/core/truss/prompt.truss`, shown by `cordis_inspect`. When the plugin API changes, update all three.

## Architectural closure — start here for a new capability

An independent default should add one owner, not change how Wizardry works. First read
this section and [the action contract](src/action/types.ts). For a plain action, add
`defaults/<name>.js` exporting a name and an actions array. For private helpers, use
`defaults/<name>/index.js` and colocate them. Registration is automatic. Use Cordis
services and events rather than importing another plugin. Add a focused test showing
the new behavior and what happens on unload. No catalog edit is required.

**Acceptance budget:** 1 discoverable new owner, 0 host edits, 0 peer edits, 0 private
imports, 0 runtime import cycles in the host. For this budget the runtime is `src/`,
`core/`, `truss/` and `defaults/`. Tests, docs and package metadata are outside that count;
review new dependencies separately. Handwritten JS/TS in src and defaults stays at or
below 1,000 lines per module. A file split alone does not establish independence.

- `npm run closure` builds and checks the boundaries, then exercises the same example
  with 0 and 100 peers. These checks also run in `npm test`.
- **For each independent addition**, run `CLOSURE_BASE=HEAD npm run closure` before
  committing, or substitute the commit before the feature. This also checks the actual
  tracked and nonignored untracked diff. Report its footprint and the focused test.
  Missing bases, empty changes and undiscoverable entries fail, not pass.
- If the public contract is insufficient, name the missing primitive and give a failing
  example. Review that host change separately; do not label it an independent extension.

See [the checks](test/closure.test.mjs). Static literal imports and changed files are
proxies for context needed, not a count of what an agent read. Computed imports, shared
state, semantic duplication and dependency cost still require review. The fixture
checks composability, not constant execution time or correctness of a new plugin.

## What this is

**Pi on Cordis.** `boot()` builds a Cordis root context; the action registry, the plugin loader,
the fs/shell tools and Pi itself are plugins on it. A plugin's only route to the agent is
`ctx.actions.register(...)`: plugins add nothing to the system prompt (one exception, by name:
see "The defintire default") and get no hooks into the
agent's turn (three exceptions, by name: memory at compaction, `when`, whose rules are said to
the agent at the moment one applies, and `queue`, which hands the agent the next task when it is
done with one; see "The when default" and "The queue default"). Actions that change the agent (`become`, `focus`, `think`) exist but are never
applied for it. Nothing asks for approval; `gate` is an optional plugin.

## Which copy runs

The same repo exists in up to three places, and confusing them wastes real time:

- **Your working clone** (this one). You edit, test and commit here.
- **The install on PATH.** `install.sh` clones into `~/.wizardry/app` and links `~/.local/bin`, but a
  clone run through `npm link` (or a global npm install) takes precedence. `which wizardry` and
  `readlink` on it tell you which copy a session actually runs; that copy is a git clone and is
  rebuilt in place by the updater.
- **`~/.wizardry` (`$WIZARDRY_HOME`)** is data, not code: `plugins/`, `plugins.json`, `sessions/`,
  `memory/`, `pi/` (the logins and settings of the Pi wizardry runs), `update.log` — plus the
  installer's `app/` clone, and `node/` on a machine that had no Node.js (linked from
  `~/.local/bin` as `node`, `npm` and `npx`; `delete all` takes the links along).

**Pushing to `origin/main` is deploying.** The `update` plugin checks on every start, on every
`task/end`, and periodically while open; it rebuilds the installed copy and an open session
restarts itself onto the new code as soon as the agent is idle (`restartWhenIdle` in `src/pi.ts`,
the re-exec in `src/bin.ts`). Working clones are updated too, with unpushed commits rebased on top
and uncommitted changes carried along. `wizardry update off` stops all of it.

## Kept apart, export and delete

wizardry reads and writes nothing outside `$WIZARDRY_HOME`. The owner asked for exactly that: a
setup that is distinctly its own, that nothing installed for another tool can add to.

- **Pi's directory is `$WIZARDRY_HOME/pi`.** `keepApart` (`src/apart.ts`) sets `PI_CODING_AGENT_DIR`
  there before anything of Pi runs, for `wizardry auth` too, and Pi reads the variable each time
  it asks (`test/libraries.test.mjs` pins that). `~/.pi/agent`, or wherever the variable pointed
  before, is "the old setup": read once to bring over `auth.json`, `models.json` and the settings
  in `brought_settings`, and never written. Do not add a setting to that list that loads anything.
- **What Pi must not read is switched off in `pi_args`**, not left to an empty directory:
  `--no-themes`, `--no-mcp`, `--no-approve` beside the five that were there. A new kind of thing
  Pi learns to discover gets its flag there (`pi_args` in `core/args/truss/args.truss`), and a line in the test that every such flag is among what Pi starts with.
- **`bash` gets the environment as it was** (`outside` in `src/apart.ts`, through the bash tool's
  `spawnHook`), so what wizardry sets for its Pi does not leak into commands. Anything else that
  starts a process from a plugin inherits wizardry's environment; a nested wizardry is fine with
  that, since the directory it is pointed at is already its own. A command the user types with
  `!` is run by Pi itself and still sees wizardry's: giving it other operations through
  `user_bash` would lose the shell the user chose in settings.
- **Export is an event.** `wizardry export` copies the conversations itself and then emits `export`
  with the folder; a plugin that keeps data in `<home>/<name>/` writes `<folder>/<name>/` and
  reports one line. Folders of the home nobody exported are copied as they are (`left_over`), so
  a plugin that is switched off loses nothing. `src/` still knows no default: memory's export is
  in memory's repository.
- **Delete is decided in Truss, whole** (`core/keep/truss/delete.truss`). `doomed` answers the paths, `goes` whether they go now.
  The host only asks the disk what is there, runs the export, and removes what `goes` returned.
  Never add a path to a deletion in TypeScript, and never widen `wanted` without a clause that says
  what it may not reach: the `ensures` of `doomed` (never the user's home, never the export)
  and of `old_counts` (the old setup never takes wizardry along). Paths are compared as text, so the host hands over real paths
  (`real` in `src/keep.ts` follows links first).
- The tests for all of this run wizardry as a command against a made-up home directory
  (`machine()` in `test/wizardry.test.mjs`). Never try `delete` against the real one.

## /default

`/default` (`defaultCommand` in `src/plugins/cordis.ts`) writes the session's model and thinking
level to `$WIZARDRY_HOME/pi/settings.json` and calls `Plugins.keep()`, which makes the loaded set
the one that boots. Pi's extension API cannot persist a model, so the file is written directly:
that is safe because Pi rewrites only the settings it changed itself. `/default-agent` is the
division default's, since what deployed agents run on is its setting.

## The old name

wizardry was called izardry until November 2026. `adoptOldName` in `src/boot.ts` carries an old
install over on its first start (`~/.izardry` becomes `~/.wizardry` with a link left behind, and a
`wizardry` command appears beside `izardry`), and `IZARDRY_HOME`, `IZARDRY_NO_UPDATE`,
`IZARDRY_HANDOFF` and the `izardry.ref` git setting are still read. Nothing else should say
izardry; a working clone may still sit in a directory of that name.

## How the parts fit together

Start with **who owns the state**. Boot assembles the services and builtins. A plugin
owns a Cordis fiber, not the registry it writes to. Pi presents what the registry holds.
Only Truss decides policy. Arrows here mean “calls”, not “owns”:

    bin → boot → Actions, Plugins, Pi and the builtin definitions
    Plugins → discovery → module loading → Cordis fiber → registrations
    Pi tool ────────┐
                    ├→ Actions.execute → before → wraps → body → after
    plugin invoke ──┘
    each host → bridge/<part> → wire → core/<part>/bin

Follow a change by its invariant, then run the named test in `test/`:

| Invariant | Where to follow it | Test |
|---|---|---|
| An action belongs to its registering fiber. A failed load leaves neither actions nor saved choices. | [load](src/plugins.ts) → [normalise](src/plugin/module.ts) → [register](src/actions.ts); disposal unwinds effects | [plugin-contract](test/plugin-contract.test.mjs) |
| Boot and keep see the same candidates. Only explicit persistence changes the next boot. | [discovery](src/plugin/discovery.ts) → [lifecycle](src/plugins.ts) → [settings](src/plugin/settings.ts) | [wizardry](test/wizardry.test.mjs) |
| A refused call never enters a wrap. An admitted call shares its failure history across both entry points. | [Pi adapter](src/action/pi-tool.ts) or [invoke](src/actions.ts) → [executor](src/action/execute.ts) | [action-contract](test/action-contract.test.mjs) |
| Pi keeps native content blocks. Plugin calls get text, including inside wraps. | [dispatch](src/action/execute.ts) → [conversion](src/action/convert.ts) | [action-contract](test/action-contract.test.mjs) |
| Each question belongs to one program. The combined API and narrow imports reuse the same answers. | [facade](src/core.ts) → [bridges](src/bridge/) → [wire](src/bridge/wire.ts) | [bridge-contract](test/bridge-contract.test.mjs) |
| No static runtime import cycles. Only boot imports builtin definitions. | [boot](src/boot.ts); shared update operations live [outside the plugin](src/update.ts) so manual update works when automatic update is off | [architecture](test/architecture.test.mjs) |

These are executable checks, not a formal proof of the host. They cover static imports
and selected lifecycle traces; runtime Cordis lookups and arbitrary third-party plugins
are not part of the import graph.

## Source map

Read in this order:

| File | Owns |
|---|---|
| `core/look/` | What the user sees, in Truss: `truss/` (`calls.truss` how calls and results read, `header.truss` the header's layout and rows, `caps.truss` the cap's frames and colors, `main.truss` what the host may ask, `wire/` the copy of the shared helpers) and the programs in `bin/<target>/look` |
| `core/args/` | The command line, in Truss: `truss/` (`args.truss` how it splits between wizardry and Pi, `said.truss` what is said of it, `main.truss` what the host may ask, `wire/` the copy of the shared helpers) and the programs in `bin/<target>/args` |
| `core/keep/` | Export and delete, in Truss: `truss/` (`paths.truss` what lies inside what, `export.truss` what an export holds and how a conversation reads in it, `delete.truss` what `delete` may remove and when, `asked.truss` their command line, `said.truss` what they say, `main.truss` what the host may ask, `wire/` the copy of the shared helpers) and the programs in `bin/<target>/keep` |
| `core/core/` | What wizardry decides, computes or says, in Truss: `truss/` (`plugins.truss` which plugins load at boot, what switching one off or on writes down and which files are plugins; `tools.truss` what a restart carries over, `focus`, rtk and what the updater said; `session.truss` when a session restarts, which actions wait, `become`, `think`, gate; `prompt.truss` the standing prompt, what a plugin may add to it, walls and the manual `cordis_inspect` ends with; `home.truss` where wizardry's directory is, the old name, where Pi is pointed and what comes over from its own setup, /default; `said.truss` and `messages.truss` the words; `main.truss` what the host may ask; `wire/` the copy of the shared helpers) and the programs in `bin/<target>/core` |
| `src/core.ts` | Combined API for the CLI and compatibility; import individual adapters from `src/bridge/{core,args,keep,look}.ts` elsewhere |
| `src/*.ts` below | The host: calls into Pi, Cordis and Node, acting on what Truss answered. Nothing here decides or computes |
| `src/boot.ts` | Building the Cordis root: `Actions`, `Plugins`, the builtin set, plugin directories |
| `src/actions.ts` | Registry, wraps and `action/*` events. `src/action/` holds types, execution, conversions and the Pi tool adapter |
| `src/pi.ts` | The `Pi` service: hosts Pi as an extension, declares actions as tools, slash commands, restart handoff, the `pi/*` and `task/end` events |
| `src/plugins.ts` | Fiber lifecycle. `src/plugin/` holds discovery, module loading (jiti), and settings (`plugins.json`) |
| `src/bin.ts` | CLI: arg split between wizardry and Pi, session dir, restart-on-exit |
| `src/apart.ts` | Pointing Pi at wizardry's own directory, bringing logins over once, and the environment a command the agent runs sees |
| `src/keep.ts` | `wizardry export` and `wizardry delete`, and the `export` event plugins answer |
| `src/look.ts` | Header, themes, how calls and results render |
| `defaults/*.js` | The shipped default plugins: `truss.js`, the skill that makes Truss the agent's default language, and `bend.js`, the Bend skill, which no longer claims that. Either is the example of a skill as an action |
| `defaults/division/` | The division default, in Truss: `truss/` (`owns.truss` who may write what and which changed files are strays, `cut.truss` whether a cut is made, `laws.truss` the laws a Bend file declares and a path as the cut takes it, `agents.truss` what the agents run on, `said.truss` what is said of a cut and of how the parts ended, `method.truss` the method and what a part is told, `main.truss` what the host may ask, `wire/` the copy of the shared helpers), the programs in `bin/<target>/division`, and `index.js`, which starts the agents |
| `defaults/defintire/` | The defintire default, in Truss: `truss/` (`define.truss` what counts as a definition, `measure.truss` how what was measured becomes a score and when a score is verified, `ratings.truss` how ratings move and which attempt a climb keeps, `written.truss` a definition written out, `said.truss` the method and what the judge and the climbing agents are told, `main.truss` what the host may ask, `wire/` the copy of the shared helpers), the programs in `bin/<target>/defintire`; `reading.bend` (the two decisions that need a fraction: the number a verifier printed and where it stands), its `LAWS.bend`, `PROOF.bend` and compiled `core.mjs`; and `index.js`, which runs the commands, asks the judge and starts the agents |
| `defaults/when/` | The when default, in Truss: `truss/` (`words.truss` a text as its words, `cues.truss` what a cue hits, `rules.truss` which rules fire, `said.truss` what is said and how a rule is written, `main.truss` what the host may ask, `wire/` the copy of the shared helpers), the programs built from it in `bin/<target>/when`, and `index.js`, which listens to Pi, reads the rules, asks the program and runs the rules' commands |
| `truss/` | What every part written in Truss shares: `wire/wire.truss` (the fields the host sends and the answer) and `wire/text.truss` (trimming, cutting by characters), `ask.mjs` (the host's side: `program`, `many`), `build.sh` (`npm run truss`) and `parts` (the folders it builds). `test/truss.mjs` is what each part's test calls |
| `defaults/queue/` | The queue default, in Truss: `truss/` (`turns.truss` whether the next task starts now and when the queue is held, `tasks.truss` what a task is, their order and how `/queue` reads, `said.truss` what is said, `main.truss` what the host may ask, `wire/` the copy of the shared helpers), the programs in `bin/<target>/queue`, and `index.js`, which listens to Pi, keeps the list in the session and hands the next task over |
| `defaults/memory/` | The memory plugin, copied in whole from its own repository (see below). Never edit it here |
| `src/plugins/*.ts` | The builtins; `rtk.ts` is the example of wrapping another plugin's action, `update.ts` of `task/end` and slash commands |

Types for embedding are exported from `src/index.ts`.

## The core

**What wizardry decides, computes or says is written in Truss** (https://github.com/finiteloop/truss),
in `core/<part>/truss`: every decision; every computation on text, lists and numbers (parsing,
formatting, layout, filtering, choosing); every text wizardry composes for the user or the agent,
the help and the error messages included. That is the owner's standing rule, as "write it in
Bend" was before December 2026. Before adding a line of TypeScript or JavaScript, ask whether it
decides or computes; if it does, it goes in a `.truss` file with a one-line crossing in
`src/bridge/<part>.ts`. How a part is written, built and asked is the next section.

What stays TypeScript or JavaScript, and why, so that nobody has to work it out again:

- **Calls into Pi, Cordis, pi-tui, jiti and Node**, and the objects those take (tool schemas,
  action descriptions handed to `register`, event listeners, timers, child processes, files).
  A Truss program reads what it is asked and writes its answer; it calls nothing.
- **Reading JavaScript values there is no field for**: `typeof`, optional fields, JSON of
  unknown shape, a function's source, an `Error`. The host turns them into texts, numbers and
  lists; Truss takes it from there.
- **A guard on asking a library something** (`piCtx?.isIdle()` only when it could matter). What
  is done with the answer is Truss's.
- **Keeping an answer** (`kept`, `remember` in `truss/ask.mjs`): a program answers the same
  question the same way, so remembering what it said decides nothing.
- **`defaults/agent-desktop.js`**: the Cordis action schema and Node child-process bridge to the optional agent-desktop CLI. The CLI owns desktop behavior; test the bridge with `node --test test/agent-desktop.test.mjs` after building.
- **`defaults/truss.js` and `defaults/bend.js`**: each one file a user copies and edits, whose
  whole work is finding a binary and reading or running what is beside it.
- **`defaults/memory/`**: built in its own repository, where its decisions are still Bend.
- **The updater's shell script (`SCRIPT` in `src/update.ts`) and `install.sh`**: they are
  git, npm and the file system from end to end, and they are how every install repairs itself, so
  they stay in the one language every machine runs without a build.
- **The tests**: `node:test` drives them, and they check the programs against what they replaced.

If you find TypeScript that decides or computes and is not on this list, it is a leftover: move it.

One piece is still Bend: `defaults/defintire/reading.bend`, which needs numbers with a fraction.
`npm run core` checks its proof and compiles it, then runs `npm run truss`.

- **wizardry runs where Truss builds**: Apple-silicon Macs, Linux on ARM64 and on x86-64. The
  owner chose that when the core moved. The core cannot stay out of the way as a default does.
  On any other machine `src/bridge/wire.ts` says so and ends before anything is asked (the one text
  of wizardry's that is not in Truss: no program can run there to say it), and names the way
  back: `WIZARDRY_REF=everywhere sh install.sh`. `everywhere` is a branch of the public mirror
  that stays at the last version whose core was Bend (`Pomidium/wizardry@e7a2bbb`); the
  updater follows the ref an install was made from, so such an install stays there. `install.sh`
  picks that ref by itself on such a machine. An install that was already there when the core
  moved runs the updater it has, which brings it here once; then it is told the line above.
  Do not move `everywhere`, and do not delete it.
- No file here is to pass 1000 lines: when one would, give the concern a file of its own in
  the part, or a part of its own.
- `test/core.test.mjs` runs each def against the TypeScript it first replaced, on generated
  inputs, and holds the tests that laws became. `test/libraries.test.mjs` pins what wizardry
  counts on Cordis, Pi, pi-tui and jiti to do: when one fails after an upgrade, the library
  changed.

## Truss

The owner's decision of December 2026: what was written in Bend is written in Truss
(https://github.com/finiteloop/truss); Pi, Cordis and the host stay JavaScript.
The four defaults built here (`when`, `queue`, `division`, `defintire`) and the four parts of the
core (`core/core`, `core/args`, `core/look`, `core/keep`) are done; `defaults/when/` is the
smallest and reads as the pattern.

- **A part is a Truss package** in `<part>/truss/` (its `package.truss` names it and the one
  library it needs, `Files`; `package.lock` pins that for the three targets; `packages/` beside
  them is Truss's own copy of the library, not kept in git), built to one program per target in
  `<part>/bin/<target>/<name>`, committed like `core.mjs` was: an install has no Truss. `npm run
  truss` (`truss/build.sh`) checks and builds every folder listed in `truss/parts` for the three
  targets Truss has (`aarch64-apple-darwin`, `aarch64-unknown-linux-gnu`,
  `x86_64-unknown-linux-gnu`); builds are reproducible, and `npm test` fails when a committed
  program is stale (`checkPart` in `test/truss.mjs`). On any other machine there is no program:
  a default stays out of the way (`runs`).
- **The host asks the program by a run** (`program` in `truss/ask.mjs`, `serve` in
  `truss/wire/wire.truss`). What is asked is fields, each its length in bytes, a newline, the
  bytes; the first names what is asked. In front go the size of the fields and a mark of sixteen
  random bytes; after the answer come one byte that is 0 when it was answered and the mark again,
  which is how the host tells one answer from the next. A text is answered as it is, a list as
  fields. Every program answers `ready` with its name, which is how `runs` knows it works here.
- **A run costs about 1.5 ms, however many things it is asked** (2,000 questions: 50 ms). So
  never ask per character or per frame, and where the host knows what it will ask next, ask it
  `ahead`: `program(...).ahead(questions)` puts them all in one run and keeps the answers
  (`briefAhead` in `src/look.ts` does it for the values of one call).
- **A process asks the programs through links of its own** (`held` in `truss/ask.mjs`): each
  is hard-linked into a folder of the process's own when it starts, and gone when it ends. A
  link, not a copy: macOS checks a file it has not run before, a tenth of a second for each. An update replaces
  the programs in the checkout under open sessions, and a session whose loaded code asked a
  newer program in an older way could not make one tool call until it was started again. That
  happened when the way of asking changed. Besides, the hooks every call passes through
  (`when`, `queue`) say nothing when their program cannot be asked, and never throw.
- **A program cannot be kept running and answered from.** That was built and taken out again:
  Truss holds what `write_byte` wrote until the program exits, so no answer arrives while it
  waits for the next question (`Files.write_all_output` does write at once, but everything a
  part says goes through `write_byte`).
- **The core asks through `kept`.** `program(url, name, { kept: true })` in `src/bridge/wire.ts`
  remembers an answer for the fields it was given: the core is asked the same things over and
  over while the screen is drawn, and a program answers the same question the same way. Never
  use it for a part whose answer depends on anything but what it is sent (the time, a file).
- **Of the command line's seven laws** one is a clause Truss proves (`own_theme` in
  `args.truss`); six are tests on generated arguments: they say which arguments come out, in
  which order, and Truss cannot state what a def writes.
- **Starting costs what it did, within a tenth of a second** (`wizardry --version` 0.52 s, was
  0.50; `wizardry plugins`, which boots everything, 0.70 s, was 0.63). A start asks about a
  hundred things; they are read back from `<home>/answers/` (`core.remember` in `src/bin.ts`),
  where the answers of the last start are kept under each program's digest, so about thirty
  runs are left. `export` and `delete` do not use it: they leave the directory as they say.
  The folder is in `own_folder` (`core/keep`), so an export does not copy it.
- **Of the 20 root laws about the second half of the core** (the prompt, the directories,
  what comes over from Pi, actions that wait, walls), ten are clauses Truss proves
  (`restarts_now`, `rtk_takes`, `home_kind`, `adopts_home`, `brings`, `thinks`, `waits`,
  `in_front`, `tells`); ten are tests (what a prompt starts with, which settings come over,
  what /default writes): they are about a text or a whole list.
- **Of the 24 root laws about the first half of the core**, 13 are in seven clauses Truss
  proves, each on the def that decides for one plugin, argument or action (`loads`, `unloads`,
  `usable`, `carried`, `dropped`, `rtk_skips`, `settles`). The laws were stated of whole lists
  (no switched-off name in the plan, `focus` in what is active); all 24 are tested that way on
  generated lists in `test/core.test.mjs`, and eleven only so (what a switch leaves untouched,
  that a taken action is active, that a clipped value fits).
- **Of look's thirteen laws** eight are clauses Truss proves (`view` for what a collapsed and
  an expanded result show, `title_kind`, `ink`, `pack`, `cap_moves`); five are tests, three of
  them over every frame there is (the cap keeps its shape, starts plain, the small cap is seven
  wide) and two about a title as it reads.
- **What a redraw costs** (300 calls and results and the header, `kept` answers): 2.4 ms, where
  the compiled Bend took 38 ms, since nothing is asked twice. The first time a call is drawn
  costs two runs, about 3.5 ms: one for its values, one for its result (`result_view` also
  says whether there is nothing to show; keep it one question).
- **A conversation that is opened again is asked for ahead** (`drawAhead` in `src/look.ts`,
  called at `session_start` in `src/pi.ts`): the brief form of every value, the view of every
  result and the hint under it, in three runs however long the conversation. Drawing 300
  calls for the first time takes 0.10 s with it (1.3 s without; the Bend took 0.06 s), 3,000
  calls 0.43 s (10 s without). The questions are built by the helpers `callText` and
  `resultText` use (`givenOf`, `told`, `outputOf`): when what they ask changes, change it there,
  or the answers asked ahead are not the ones drawn. A test counts the runs.
- **Of export and delete's six laws** five are in three clauses Truss proves: `goes` (nothing
  without --yes, nothing when the export failed), `doomed` (never the user's home, never the
  export) and `old_counts` (the old setup never takes wizardry along). Each is stated on the
  def that decides, over the answers of `inside`; that `inside` reads paths rightly is tested on
  a grid of them (`test/core.test.mjs`). One is a test (an export stays in its folder).
- **The shared helpers are copied, by the build.** `truss/wire/` is the one place they are
  written; `truss/build.sh` copies it into each part as `truss/wire/`, and the test fails when a
  copy differs. Never edit a copy. Truss's own way to share code, a contract with a provider
  and its `package.proof`, was tried and does not hold them yet: a provider is refused when it
  writes to standard output or recurses, and no proof is found for one that fills a `Storage`
  in a loop. A package follows no symbolic link either, but does read its own subfolders.
- **A law is an `ensures` on the def it is about, and `terminates`** where a loop could run on.
  Truss proves them at every build; there is no separate proof file. What Truss cannot state
  (that nothing is written to standard output when nothing fired) is a test.
  A test names the clauses that are laws, so one cannot be dropped quietly.
- **Whole numbers only.** Truss has no floating point. A decision that needs a fraction stays
  in Bend and says so (`defaults/defintire/reading.bend`); do not approximate one.
- **A list whose items cannot be counted before they are said** (a message put together piece
  by piece) is answered with a zero byte after each item: `parted` in `truss/ask.mjs`.
- **Text is bytes.** A character is counted as one whatever its length (a byte below 128 or from
  192 begins one); only ASCII letters are folded. Words of a text are kept lower-cased with a
  zero byte after each (`words.truss`), which is what makes matching a walk with no allocation.
- **What bit in a proof clause:** one `ensures` per def (join several with `and`, each in
  parentheses); no `else if` (nest the `if`); no `result == (a and b)` (say it as an `if`). A
  law about two defs together is stated on a def that calls both (`runs_on`), since a clause
  sees a callee only through the callee's own `ensures`: give those the whole answer.
- **More that bit in a proof clause:** an enum is not compared (`result == V.A` is refused):
  say it with `match result { A => true, B => false }`.
- **What bit:** a def takes at most eight parameters (put the rest in a record); a record
  of about six records is refused ("invalid or recursive aggregate layout": keep numbers and
  flags in it instead); a def with many branches in a row runs the checker out of budget (cut
  it into defs); a caller of a def with `requires` must have established it;
  `from` and `to` are keywords; a def that answers nothing is declared `-> ()`;
  `read_byte` does not build for Linux x86-64, so input is read with `Files.read_input`; an
  owner (`Storage`) must be released on every path, early returns included; `truss lock
  --offline --target <t>` once per target before the first build.
- Truss on this machine: `tools/install-truss.sh <dir>` from a checkout of its repository
  (needs Rust; about ten minutes), then `<dir>/bin` on PATH. The tests look on PATH and in
  `~/.truss/bin`.

- **What the agent writes in by default is Truss too** (the owner's word, December 2026):
  `defaults/truss.js` says it in the `truss` action's description, as `bend.js` said it of Bend
  before. Only one default may say "is your default language"; a test holds that.

## Intrinsic and default plugins

Two classes, and which one a plugin belongs to decides where it lives:

- **Intrinsic**: part of the wizardry system. The builtins in `src/plugins/*.ts`, shipped and
  updated with this repo.
- **Default**: not intrinsic. A choice that comes switched on and can be changed or removed without
  touching wizardry. Defaults live in two places:
  - `defaults/` in this repo: shipped to every install (`agent-desktop`, the `truss` and `bend` skills, `memory`, `division`, `defintire`, `when`, `queue`). Loaded at boot by
    `Plugins.boot`; a file of the same name in a plugin directory is loaded instead, and
    `plugin_unload <name>` with `persist: true` switches one off.
  - `$WIZARDRY_HOME/plugins/`: this machine only (a default model). Edit the
    file to change it, delete it to remove it. `$WIZARDRY_HOME/plugins/README.md` lists them.

  wizardry must work the same without any default, and nothing in `src/` may depend on one. If what
  a default relies on is missing (a binary, a worker), it stays out of the way.

When asked to add something "as a default", it goes in `defaults/` if every install should get it
and in `$WIZARDRY_HOME/plugins/` if it is for this machine. Never into `src/`.

### The division default

`defaults/division/` cuts a task into parts and runs each as its own headless wizardry, in the
same directory, at the same time. Unlike memory it is built here, in Truss (see "Truss"): edit
`truss/*.truss`, run `npm run truss`, commit `bin/` with it.

- **It is a loose framework, by the owner's word.** No number is a rule: not how many parts, not
  how large a part is, not whether it has laws or files. `judge` refuses only what would let
  agents undo each other (a shared file, a file outside the cutter's, a law or a name given
  twice) or never end (`depth`, a backstop in the config that the method does not preach).
  The `ensures` of `verdict` in `cut.truss` is the law that keeps it so (with none of the six
  things wrong, a cut is made): do not add a refusal without changing that clause, and do not put
  thresholds in the method's text.
- Of the sixteen laws it had in Bend, eleven are in four clauses Truss proves (`verdict`,
  `chosen`, `fits`, `stray`). Five are tests on generated cuts (`no_trample`, `stays_inside`,
  `one_writer`, and the words of `/division` and `/default-agent`): the first three are about
  every entry of lists read from the input, which Truss's clauses do not reach.
- What it hands the agents is still about Bend: parts are told to say what crosses between them
  as Bend laws, and `laws_in` reads `law name:` lines of `.bend` files. That is the method, not
  the language division is written in.
- A part learns its place from `WIZARDRY_DIVISION` (root, depth, name, owned files, laws, check).
  In a part, an `action/before` listener refuses `write` and `edit` outside the owned files. `bash`
  is not fenced: the ownership is a rule the agent is told and the write tools enforce, not a sandbox.
- **Strays are named, not prevented.** When the parts are back, `changedSince` walks the folder
  (not hidden folders, not `node_modules`, at most 50,000 entries) and `strays` in Truss picks the
  files changed since the cut that no part owns; `joined` says them, or says that the folder was
  too large to look through. Do not turn this into a refusal: a command may write build output.
- A part unloads `memory`: what it is told is not something the user said.
- `division_split` blocks until every part exits, then runs the check if there is one, with
  `~/.bend/bin` added to its PATH: Bend's installer does not put `bend` on PATH. Parts are
  started with `-p --no-session`, on the model and thinking level the user chose with
  `/default-agent` or `/division` (kept in `$WIZARDRY_HOME/division.json`), and otherwise on the
  calling session's.
- The trial in `test/division.test.mjs` uses a fake agent (`config.agent`); a real one needs a model.

### The defintire default

`defaults/defintire/` is written in Truss (see "Truss"): edit `truss/*.truss`, run `npm run
truss`, commit `bin/` with it. Two decisions stay in Bend, `reading` and `position` in
`reading.bend`: a verifier prints numbers with a fraction and Truss has whole numbers only, so
they were left rather than approximated (`npm run core` compiles them to `core.mjs`).

- Of the twelve laws it had in Bend: `position_in_range` is still proven in Bend; eight are
  clauses Truss proves (`verified`, `under`, `moved` and `rated`, `favored`, `kept`, `keeps`,
  `problems`); three are tests (`one_soft_criterion_spoils`, `kinds_by_word`,
  `a_complication_needs_an_outcome`), being about what stands in a list read from the input.
  `a_gate_caps_the_score` is proven for one gate (`under`) and tested for many.

- **It is in the agent's head, a little, by the owner's exception.** `ctx.pi.mind(() => text)`
  (`src/pi.ts`) puts a plugin's text after the base prompt and before what the agent wrote with
  `become`, read again every turn and gone on unload. Who may use it is `minds()` in
  `core/core/truss/prompt.truss`, which names defintire alone; from any other plugin the call adds nothing
  (the `ensures` of `thinks`), and the text is cut to 1200 characters. What defintire says is
  `mind` in `truss/said.truss`. Adding a name to `minds()` is the owner's decision, never an
  agent's: do not do it to make a plugin work.
- **A definition must leave the paper**: `complications` (a case reality brings, and what happens
  then) is required, and one without an outcome is refused (`problems` in
  `truss/define.truss`). A definition kept before that reads as having none.
- A definition is a folder, `$WIZARDRY_HOME/defintire/<slug>/`: `definition.json` (what the
  actions read), `definition.md` (the same, written out), `scores.jsonl`, `ratings.json`,
  `climbs/`. Being a folder of the home, it is exported as it is and deleted with `all`.
- A criterion's command runs through the shell in the directory the definition was made in, with
  the candidate's path appended and in `$DEFINTIRE_CANDIDATE`; the reading is the last line.
  Scores are thousandths inside and shown out of 100.
- "Verified" is a word with a law behind it (`soft_is_never_verified`,
  `unmeasured_is_never_verified`): never let a message call a score verified by another route.
- The judge is the session's model through its registry, or `config.complete` in tests. Without
  one, judged criteria are left unmeasured and said to be.
- `defintire_climb` starts agents as division does, on the model in `division.json`
  (`/default-agent`), each in a directory of its own under `climbs/`, fenced to the one file by
  `WIZARDRY_DIVISION` when division is loaded.
- hillclimb and jacobian are never required and not installed by default: the owner's rule is
  "built in if small", and they are about 650 MB. There are two installers for that reason:
  `install.sh`, and `install-full.sh`, which runs it with `WIZARDRY_FULL=1` and so adds Bend and
  these two. Something a new default can use that is large goes behind `WIZARDRY_FULL`; something
  small goes in `install.sh` itself. `WIZARDRY_FULL=1` (or `WIZARDRY_WITH_TOOLS=1`) puts them in
  `$WIZARDRY_HOME/tools` with links in `$WIZARDRY_HOME/bin` (uv, with its Python kept there too).
  The plugin looks there first, puts that `bin` on the PATH of criterion commands and climbing
  agents, and names the full path in the method. `tools` and `bin` are in `own_folders`, so an
  export does not copy them. hillclimb keeps a cache of its own in `~/.cache/hillclimb`.

### The when default

`defaults/when/` is the first part written in Truss (see "Truss" below): edit `truss/*.truss`,
run `npm run truss`, commit `bin/` with it.

- **It reaches the agent other than through an action, by the owner's request**: it listens to
  Pi's `before_agent_start`, `message_end`, `tool_call` and `tool_result` (hooked as memory hooks
  compaction, undone on unload). It adds nothing to the system prompt and registers no action,
  and that is the point of it: a rule costs no tokens until it fires. Do not give it an action, a
  `mind`, or anything else that is there when no rule applies (`nothing_fired_nothing_said`).
- A rule is `{name, when: {asked, thinking, doing, seen}, then, run?}` in
  `$WIZARDRY_HOME/when/rules.json`, read again when the file changes. Whether one fires is word
  matching in Truss (`cue_hits`); the model's part is writing good cues, once. In a cue `+` asks
  for every phrase anywhere and `~` for phrases close together (`near`, 8 words): that is what
  makes a `thinking` cue usable, since a lone common word fires on any thought.
- Where it is said: `asked` as a message beside the user's, `doing` by blocking that call once
  with the rule as the reason (and the other calls of the same step, so none runs ahead of it),
  `thinking` and `seen` as text added to a tool result.
- A rule that fired writes a `when:fired` entry to the session; a resumed session or a branch
  reads them back, and a compaction clears them, since what was said is gone.
- How rules are written is the rule `teach` in `truss/said.truss`, fired by words like "whenever" and
  "from now on". An agent deployed on a part (`WIZARDRY_DIVISION`) is not taught.
- Texts are cut to 50000 characters before they are read for cues, and of an action's arguments
  only the first line of each is read (`doing`).

### The queue default

`defaults/queue/` is written in Truss (see "Truss"): edit `truss/*.truss`, run `npm run truss`,
commit `bin/` with it.

- **It sends the agent a user message, by the owner's request**: when a task is done, the first
  one waiting is sent with `api.sendUserMessage`. It listens to Pi's `agent_settled` (not
  `agent_end`, and not `task/end`): that event comes after retries, compaction and the messages
  the user typed meanwhile, and says whether the run was aborted. A message sent from that
  handler is run by Pi as soon as the handler returns, in `-p` mode too.
- **A task that was not done does not run on.** Aborted (`agent_settled.aborted`), ended in an
  error (the last assistant message's `stopReason`), or found in a session opened again: the
  queue is held until `/queue go`. The laws are the `ensures` of `runs_on` in `turns.truss`,
  which is `starts` after `pauses` as the host calls them; do not make a held queue start by
  another route.
- Of the ten laws it had in Bend, six are clauses Truss proves (`starts`, `runs_on`). Four are
  tests now (first in first out, adding nothing, a blank is no task, taking loses none): they
  are about which bytes are answered, and Truss has no way to state what a def writes.
- The queue is `queue:state` entries in the session (`{items, paused}`, the last one on the
  branch counts), so there is no folder of the home and nothing to export. `session_start` and
  `session_tree` read it back.
- A task is handed over as it was written, with nothing added, and is removed from the queue
  before it is sent; if sending throws it goes back to the front and the queue is held.
- An agent deployed on a part (`WIZARDRY_DIVISION`) has no queue: no action, no hooks.
- Because a running queue keeps the agent busy, an update restarts the session only once the
  queue is empty or held (the `ensures` of `restarts_now`).

### The memory default

`defaults/memory/` is built in its own repository, https://github.com/Pomidium/wizardry-memory
(private): `memory.bend` holds its decisions, `LAWS.bend` and `PROOF.bend` what is proven of them,
`plugin/` what ships. To change it, change it there, run `npm run core && npm test`, then
`npm run ship -- <this checkout>`, which replaces `defaults/memory/` with `plugin/` (`index.js`,
`store.js`, and the compiled Bend, `core.mjs`). Commit both repositories.

- It answers the `export` event with `memory/` in the export: the store itself, and every memory
  as data and as text.
- Its store is `$WIZARDRY_HOME/memory/alabaster.db` (SQLite through `node:sqlite`, no worker), and its
  settings `$WIZARDRY_HOME/memory/config.json`: a shipped default cannot be given a config through
  `plugins.json`, because the persisted entry is skipped once the default has loaded the same file.
- It is the one plugin that reaches the agent other than through an action: it answers Pi's
  `session_before_compact` with a summary made of its observations (`api.on(...)` on the API that
  `pi/ready` and `pi/session-start` hand out, undone on unload). That was a decision, not a
  precedent: memory still adds nothing to the system prompt.
- It writes `memory:start`, `memory:observed` and `memory:switch` custom entries to the session,
  which is how what was observed follows a branch through `/tree`.
- Never point `--session` at the file of a session that is open: a second process appends to it.
  When a test needs a real session, copy the file first.

## Cordis rules that bite

These are the failure modes that cost an agent an hour; all are now covered by tests or events:

- **`ctx.effect(setup)` runs `setup` immediately** and keeps its *return value* as the disposer for
  unload. Passing `() => cleanup` runs the cleanup at once and undoes your setup — the single most
  expensive mistake made here. `Actions.register` shows the right shape.
- **Services come through a tracing proxy.** Reading a method from `ctx.pi` gives a bound copy;
  property writes can land on an ephemeral shadow; identity comparisons lie. Call methods and read
  properties — never patch, subclass, store or compare services. If you think you need to
  monkey-patch a service, what you actually need is an event: add it (see how `pi/ready` and
  `pi/session-start` are declared and emitted in `src/pi.ts`).
- **Events** are typed in `declare module '@deepseek-ai/cordis' { interface Events }` blocks
  (`src/actions.ts`, `src/pi.ts`). Emit on `ctx.root`, listen with `ctx.on` from any plugin context.
- **`inject` is declarative.** A plugin whose injected service nothing provides sits `[pending]`
  rather than failing; it starts when the service appears. `self` injecting `pi` is the example.
- **The plugin's fiber owns everything it registers.** Unload removes actions, commands, listeners
  and effect disposers. Leaks across unload are a bug.

## The Pi surface

- `ctx.pi.api` is Pi's `ExtensionAPI` once `pi/ready` has fired: `setModel`, `setThinkingLevel`,
  `getActiveTools`/`setActiveTools`, `registerCommand`, `on(...)`, `appendEntry`.
- In an action, `env.pi` is the session's `ExtensionContext`: `modelRegistry`, `ui`, `cwd`, `mode`,
  `sessionManager`, `isIdle()`.
- Both are typed in `node_modules/@earendil-works/pi-coding-agent/dist/core/extensions/types.d.ts`.
  Read the types before assuming a method or event exists; Pi's own docs are not load-bearing here.
- **An action can wait behind another** (`after: 'defintire'` on `defintire_define`): it is out
  of the tool list until that one has been called in the session, so a skill's long schemas cost
  nothing where the skill is not used. Which wait is `waiting` in `core/core/truss/session.truss`; one that waits
  behind an action nobody registered is in front (the `ensures` of `waits`). `Pi` puts them away at
  `session_start` and brings them on `action/after`. Before giving an action a long schema, ask
  whether it can wait: what the agent carries every turn is the cost that counts most here.
- **Pi activates a tool only the first time it sees it.** One registered again (a plugin loaded
  again) stays where it was, so `expose` in `src/pi.ts` sets it: `in_front` in Truss decides, and
  its `ensures` is what keeps `plugin_load`'s word.
- wizardry switches off Pi's builtin tools, extensions, skills, prompt templates, context files,
  theme discovery, MCP servers and project-local files (`pi_args` in `core/args/truss/args.truss`); what the
  agent can do comes only from Cordis plugins.

## Developing and debugging

```
npm test                          # builds dist/, then runs test/*.test.mjs
npm run truss                     # after editing a .truss file: check every part, build its programs
npm run core                      # after editing the one .bend file (defintire's readings), then the same
node dist/bin.js -p "hi"          # run from source
WIZARDRY_HOME=$(mktemp -d) node dist/bin.js   # isolated from your real plugins and sessions
```

- The tests boot a real Cordis root *without* Pi (a model is the only thing they can't have) and
  drive it through `actions.invoke`; `Pi.attach` is tested with a fake `ExtensionAPI`. New plugin
  behavior should get a test in that style.
- Smoke-test a real session headlessly: `wizardry -p "Reply with exactly: ok"`, then read the newest
  `~/.wizardry/sessions/*.jsonl` — `model_change` and `thinking_level_change` entries tell you what
  the session actually ran on.
- A plugin that fails to load is reported on stderr (`wizardry: plugin failed to load: ...`) and
  nothing it registered is left behind. From inside a plugin, log to a file; remember the restart
  path re-execs the process, so log pids if a process count is in doubt.
- `dist/` and `node_modules/` are gitignored. Never edit `dist/`; `npm run build` regenerates it.

## Commit style

Short, imperative, lowercase subjects that state the user-visible behavior
("Say what a session restarted onto"). One behavior per commit; the updater quotes these messages
to the user.

**Push every finished change.** Once a change is tested and committed, push it to `origin/main`
without asking: the owner wants every update deployed as it is done, not left in the clone.
