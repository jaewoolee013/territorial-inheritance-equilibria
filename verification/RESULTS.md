# Results of the checks that were run

This file records the original five checks. The comparison section also reports a subsequent review. How to repeat it is described in `../reproduction/README.md`.
The five original checks were run by the AI system that also prepared the package and that knew the earlier versions of the proofs. They are neither a blind
check nor an outside review.

The five checks used the sources in `lean-sha256.txt` and the scripts in `SHA256SUMS.txt`. The sources were hashed before step 1 and after
step 5 and had not changed. Of the scripts only `mutation/mutate.py` changed on the way (see "Error injection"); step 5 was run again with the final version.
Subsequent edits affected documentation and the reporting of the optional comparison utility, which is outside the five checks. The original utility has SHA-256 `ae749d318f7f54b6da378cb392cdeccb6af6bff05a973794f08592bd46fb6fc0`. The original logs are preserved. If a file under `lean/`
is changed, all five steps have to be run again; a change of the documents alone does not touch them.

## Environment

| Item | Value |
|---|---|
| Lean | 4.37.0, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`, release archive for Linux x86-64 |
| Lake | 5.0.0-src+8ace68f |
| Mathlib | v4.37.0, commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`; the 2,834 library modules that are needed were compiled from source beforehand (29 minutes), no compiled cache was used |
| other dependencies | the eight commits of `lean/lake-manifest.json` |
| machine | 4 cores, 15 GB memory, Linux |

## Checks

| Step | Start and duration | Result |
|---|---|---|
| 1 clean build | 2026-12-31 08:19:06 UTC, 29 min 1 s | source hashes: exit code 0; compiled package modules before the build: 0; `lake build`: exit code 0; compiled after it: 162 of 162; 58 linter warnings, 0 errors |
| 2 axioms | 2026-12-31 08:48:07 UTC, 4 min 22 s | source scan of 162 files, 29,518 lines: 0 words that bypass the kernel or add an axiom, exit code 0; `decide +kernel` 0 times; printed statements: exit code 0, 0 lines with a metavariable; 91 axiom lines, all `[propext, Classical.choice, Quot.sound]`; graph: 40,944 constants, 1,394,286 edges, 0 axioms in the package, exit code 0; search exit code 0 |
| 3 kernel replay | 2026-12-31 08:52:30 UTC, 1 min 26 s | modules 162, replayed 162, distinct 162, exit code 0: 162, with output: 0 |
| 4 other checkers | 2026-12-31 08:53:56 UTC, 1 min 7 s | export 468,385,140 bytes; 91 names asked for, all found: exit code 0; `nanoda` 40,844 declarations, no typechecker error, exit code 0; `con-leche` 38,998 declarations accepted, exit code 0 |
| 5 error injection | 2026-12-31 09:01:37 UTC, 4 min 38 s | negations proved: exit code 0; 66 cases (31 F, 35 H), 26 controls, 2 changes of form, 1 change that is not understood, problems 0; exit code 0; audit test: exit code 0 |

All steps ran with `JOBS=4`; no other program was compiling during steps 2 to 5. A first attempt at step 1 was stopped by hand after six minutes in order to
correct theorem numbers in comments; the run in the table started again from an empty build folder. Logs are in `logs/`, copied without a change.
The export of step 4 (468 MB) and the graph files of step 2 are not included; the scripts make them again.

After packing, the archive was unpacked into an empty folder. All hashes matched. The twelve added modules were compiled there from source, with the compiled files of
the other modules taken from step 1; Lake found those up to date for the unpacked sources. Step 2 then gave the same result again. The full build was not repeated,
because the sources are the same. Afterwards only this paragraph and documents outside the package were edited.

Remarks on the output:

* The warnings in the build log come from linters (unused variables and similar) and do not concern the proofs.
* `nanoda` ends with exit code 0 and reports no typechecker error. Its message `Unable to print axioms` concerns only its own printing. That the
  export contains no axioms except the three standard ones was checked by `exported.py`, and `nanoda` was set to stop at any other axiom.
* `partial 18` in the graph audit counts helper functions that Lean itself generates for the execution of recursive definitions (`_unsafe_rec`). The kernel does
  not check such functions, and the replay of step 3 leaves them out: it covers 3,390 of the 3,408 constants of the package. (The module files contain 3,412 entries, because four lemmas that Lean generates on
  demand stand in two modules each.) No constant below a main or an added
  theorem is partial or unsafe; the audit would have reported it as a problem.

## Theorems by name

`main-theorems.tsv` lists 23 theorems (C07 2, C08 3, C09 7, C10 4, C11 4, C17 3) with 23 restatements in `SP01Statements`. `added-theorems.tsv` lists
45 theorems of the added modules. All 91 names are distinct, occur in the compiled package as theorems, and depend on `propext`, `Classical.choice` and
`Quot.sound` only, according to `#print axioms` and according to the separate dependency graph.

`SIGNATURES.tsv` compares the 23 pairs with the package before the twelve modules were added: 46 of 46 printed signatures and axiom lists are the same, and the
lists of names agree in both directions. A restatement and its source have the same printed signature in 22 of 23 cases; in `C07_deterministic` two
implicit arguments stand in the other order. `SIGNATURES-ADDED.tsv` has the hashes and axioms of the added theorems. The full signatures are in `logs/statements.log`.

`MODULES.tsv` shows for every module how many of its constants are used, and for which theorems.

## Comparison with the package before the addition

* Sources: 151 of the 153 files under `lean/` are the same byte for byte. `SP01.lean` and `lakefile.toml` name the new modules; twelve files are new.
* The 147 modules contain 2,917 entries. In each direction the original comparison checked 2,064 non-auxiliary roots after normalization and found no differences (`logs/compare-previous.txt`).
  The old log counts 853 auxiliary entries skipped as roots. It labels that count as if all had been compared by content.
  In a separate review, Codex ran the comparison with separate counters and reached 505 auxiliary names on each side during normalization. The other 348 were outside that comparison.
  A separate check of all declarations shared by the two package versions found no differences. This last check does not cover the larger reference build.
* The compiled files of `SP01Statements` and `SP01Sanity` are the same byte for byte. Of the 149 compiled files whose
  sources did not change, 132 are the same; the other 17 differ although their constants do not.
* Export: the 46 earlier names were exported again from the new build. The file has 461,917,199 bytes and SHA-256
  `5dc2406efe0069fb6942af10b6e9f1f5ca2b58341e8322343f176a00a5aa0ae3`, the same as before.
* The export of step 4 is a different file, because it also contains the added theorems. Its hash is in `logs/4-independent.log`. The hash of an export also depends on how the
  library was compiled: numbers in names of bound variables may differ without any difference in content.

## Error injection

A separate run reproduced the first error location and the first 400 characters of the diagnostic in all 66 cases. Five first errors have a particularly narrow interpretation. In `M-2` and `M-4`, the proof for the empty history no longer has the expected type. In `C11-2`, `M-5` and `M-6`, a nonnegativity or positivity proof refers to a different expression. These are compilation failures. Taken alone, they do not establish a change in equilibrium behaviour. The reviewer separately tested five smaller examples targeting optimality after an event, the defender's resource gain, win probabilities and inheritance probabilities. Each unmodified example passed and each corresponding change failed at the intended point. These checks are additional to the 66 historical cases. Evidence about whether a changed statement is false is described separately below.

* 66 changed statements or definitions were tried one at a time, all other files unchanged; the changed module was compiled and, if it
  passed, the modules that use it. All 66 were rejected. 26 controls, the same modules without a change and compiled in the same way, were all accepted.
* A rejection counts only if the first error lies outside the changed text. An error inside it would mean that Lean did not understand the change. In an earlier version
  of this package case `C07-4` was written without types and was rejected for that reason only. It now has explicit types, and Lean rejects it in a proof
  that needs the dropped condition (`SR06F`, line 75). Two controls make the same change of form without a change of content (`C07-4 typed`, `N-6 typed`) and are accepted;
  the old version of `C07-4` is kept as a test that the script notices such an error.
* Step 5 was run twice. The first run rejected the same 66 cases. Then three cases (`N-1`, `N-15`, `N-16`) were rewritten so that the changed text keeps
  its form, the test for the place of the error was added, and the messages were printed in full.
* 31 of the 66 are of kind `F`: the changed statement is false. For 28 of them the negation, or a special case that contradicts it, is proved in
  `mutation/Witness.lean` (`W1` to `W23`), one (`C11-3`) contradicts the main theorem `C17_two_rules`. For two (`C08-7`, `M-1`) the reason is
  given in words only and was not formalized.
* 35 are of kind `H`: a hypothesis is dropped, or a definition is changed. The rejection shows that the proof uses it, not that the theorem without it is false.
* The audits were tested with four small modules on top of the package:

  | module | compiler | graph audit | kernel replay | nanoda |  |
  |---|---|---|---|---|---|
  | SP01Ctl | accepts | accepts | accepts | accepts | as expected |
  | SP01Ghost | accepts | rejects | accepts | rejects | as expected |
  | SP01Gap | accepts | rejects | accepts | rejects | as expected |
  | SP01Skip | accepts | accepts | rejects | rejects | as expected |

  The compiler alone accepts all four. The graph audit does not notice a declaration that skipped the kernel, and the kernel replay does not
  object to an axiom; that is why both are run.

**Independent audit of the test modules.** On the modified `SP01Skip` input, `leanchecker` and `con-leche` reported a type mismatch. The separate run of `nanoda` stopped at an assertion failure. The table above gives the original harness classification based on the exit status. An abnormal exit does not count as a successful diagnostic in the independent review. All three checks succeeded on their intended, unmodified targets.

## What was not checked

* Whether the formal definitions describe the game of the paper correctly. They have to be read; `THEOREMS.md` lists them.
* Results that are not in `main-theorems.tsv` or `added-theorems.tsv`. The package proves nothing about them. `THEOREMS.md` says in its last section which
  steps between the paper and the formal theorems are arguments by hand.
* The route with the public Mathlib cache (`lake exe cache get`) and any system other than Linux x86-64.
* The Lean toolchain itself. `nanoda` and `con-leche` do not use Lean's kernel, but they were taken from the same toolchain archive, and the
  export they read is written by a Lean program.
* The kernel replay of step 3 covers the modules of the package, not those of Mathlib. Step 4 covers the part of Mathlib that the main and the added theorems use.
* No person has confirmed the proofs or repeated the runs so far. Nothing is said about novelty.
