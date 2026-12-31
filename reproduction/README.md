# How to reproduce

This folder says how the Lean part can be checked again. What was in fact run for this version, with exit codes and logs, is in
`../verification/RESULTS.md`; the two are kept apart on purpose.

## What is needed

| Item | Version |
|---|---|
| Lean | 4.37.0, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d` (`lean/lean-toolchain`) |
| Lake | 5.0.0, shipped with Lean |
| Mathlib | v4.37.0, commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` (`lean/lake-manifest.json`, with the commits of its eight dependencies) |
| other | `bash`, `git`, `python3` (standard library only) |
| memory, disk | 8 GB or more; about 10 GB for the libraries and 2 GB for the export of step 4 |

`leanchecker`, `leanexport`, `nanoda_bin` and `con-leche` belong to the Lean toolchain named above. Nothing else has to be installed.

## Preparation

```
cd lean
lake exe cache get          # optional: compiled library modules from the public Mathlib cache
cd ..
sed -i 's/\r$//' reproduction/*.sh   # only if the line ends were changed on the way
```

The scripts call `lean`, `lake` and the other tools by name, so the `bin` folder of the toolchain has to be on the search path. If Lean was installed
with `elan`:

```
export PATH="$(cd lean && lean --print-prefix)/bin:$PATH"
```

Without `lake exe cache get` Lake compiles the needed part of Mathlib from source (2,834 library modules; about half an hour on the four cores used here).
In that case the check does not depend on the cache.

## The steps

Run the scripts from the folder that contains `lean/`, `reproduction/` and `verification/`. Each writes a log to `logs/` (another place:
`LOG=/path`), `JOBS` sets the number of parallel processes (default 4).

| Step | Command | What it does | Passed if |
|---|---|---|---|
| 1 | `bash reproduction/1-build.sh` | compares the source hashes, compiles every module of the package | both exit codes 0, all modules compiled |
| 2 | `bash reproduction/2-axioms.sh` | source scan; `#print axioms` for the main theorems and the added theorems (`../verification/added-theorems.tsv`); dependency graph of all constants, searched forwards and backwards for axioms; names and number of the main theorems; metavariables in the printed statements | all exit codes 0, `problems 0`, only `propext`, `Classical.choice`, `Quot.sound` |
| 3 | `bash reproduction/3-replay.sh` | sends the declarations of every module of the package to the kernel again (`leanchecker`), except helper functions that Lean generates for execution and that the kernel does not check either | exit code 0 for every module |
| 4 | `bash reproduction/4-independent.sh` | exports the main and the added theorems with all they use, library included, looks up their names in the export (`exported.py`; a checker accepts an export without them, too), and checks the export with `nanoda` and `con-leche` | all exit codes 0, all names found |
| 5 | `bash reproduction/5-mutation.sh` | error injection with unchanged controls and with changes of form only (both must be accepted); a rejection counts only if the error lies outside the changed text; proofs that the changed statements are false; test of the audits themselves | `problems 0`, all exit codes 0, `as expected` in every line |

`Compare.lean` belongs to none of the steps. It compares non-auxiliary roots in the SR0 modules of two compiled folders after normalization and was used to compare the package
with the larger development it was cut out of (`../verification/SOURCE.md`).

A clean run starts from a copy without `lean/.lake/build`. Step 1 prints the number of compiled package modules it finds before it starts; it must be 0.

The original comparison logs report all skipped auxiliary entries as compared. The revised tool prints the skipped count and the two counts of names reached during normalization separately. The comparison algorithm is unchanged.

## What the steps do not show

* Step 3 uses the kernel of Lean itself. It finds declarations that were put into a compiled file without a check, not an error of that kernel.
  Step 4 uses other implementations of the type theory for the main theorems.
* Steps 1 to 5 check the proofs of the formal statements. Whether the formal statements express the game of the paper has to be read; the
  definitions to read are listed in `../verification/THEOREMS.md`.
* The dependency graph of step 2 is made by a Lean program that reads the compiled files. It is independent of the function behind
  `#print axioms`, but not of the loader.
* A rejection in step 5 of a case of kind `H` shows that the proof uses the original hypothesis. It does not show that the hypothesis is necessary.
