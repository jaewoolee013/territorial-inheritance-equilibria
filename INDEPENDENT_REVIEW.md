# Independent verification of the Lean results

**Territorial Inheritance and Equilibrium Existence in Multi-Front Wars**  
Version 1.0.0 · Review completed 1 January 2027 (KST)

**Finding.** The reviewer found no counterexample or formal proof failure in the six main results (C07, C08, C09, C10, C11 and C17). The review did find errors in the description of inheritance at a boundary, a missing hypothesis in a table and an incorrect comparison count. The release corrects these points. The game definitions and Lean proofs are unchanged.

Claude developed the proofs. OpenAI Codex Cloud checked the assembled project in separate build directories and had access to earlier drafts and reviews. This was a non-blind cross-check by a second AI system. No human expert review or journal peer review is claimed. See the [contribution statement](AI_USAGE.md).

## What was checked

The question is whether a pure, history-dependent subgame perfect equilibrium exists for **every** connected map and positive resource vector under a given inheritance rule. Failure of that guarantee means that some instance lacks an equilibrium. The [theorem guide](verification/THEOREMS.md) gives the hypotheses for each rule, including the restrictions on exponents and the dimensions of the open sets.

| Check | Result | Scope |
| --- | --- | --- |
| Build from source | 162 of 162 project modules compiled twice, once in dependency order and once with Lake. | Lean 4.37.0 with pinned dependencies and cached Mathlib. Each build gave 58 warnings in 20 modules. |
| Kernel replay | All 162 modules passed both instrumented replay and a separate run of `leanchecker`. | Both use Lean's kernel. The check excludes 18 partial execution helpers. No safe project declaration depended on them. |
| Statements and axioms | The reviewer checked 23 original statements and their 23 restatements, plus 45 additional results. All 91 depended only on `propext`, `Classical.choice` and `Quot.sound`. | The dependency audit found no unfinished proof or additional axiom. The reviewer also inspected the differences in implicit arguments between paired statements. |
| Separate checkers | `nanoda` and `con-leche` accepted an expanded export covering all 3,390 distinct project declarations in scope, including 727 beyond the initial export. | Both checked the same exported representation. Their agreement does not independently validate the exporter. |

### What the error tests show

The reviewer reproduced the rejection of all **66** deliberate changes in the [published tests](reproduction/mutation/). The first error location and the first 400 characters of each diagnostic matched the recorded results. All 26 unchanged controls and both syntax-only controls passed.

Of those 66 changes, 31 produced false statements. For the other 35, rejection shows where an existing proof uses an assumption or definition. A different proof might still work. Five ambiguous diagnostics prompted smaller tests. Each original passed and its modified counterpart failed. These five pairs are follow-ups to the original cases.

The reviewer also tried 18 new changes. Lean rejected all 18. Fifteen exposed specific mismatches in hypotheses or conclusions, while three disrupted the structure of a proof. Seven corresponding unchanged modules compiled.

In isolated tests, kernel replay accepted a new axiom and a proof gap as assumptions. The dependency audit flagged both. In a separate test with an invalid proof term, the graph audit alone missed the error. Kernel replay and `con-leche` rejected it. The reviewer recorded an assertion failure in `nanoda` as a crash and excluded it from the count of normal rejections.

## Corrections and limits

* **A vanishing front.** Consider stakes (½ − ε, ½, ε) as ε decreases to zero. Under R4 the second defender initially has the largest stake. At the limit, the first can win the tie. Under R9, inheritance probabilities can change from (¾, ¼, 0) to (¼, ¾, 0) even though the disappearing front has zero probability throughout. Table 3 and the text now account for all surviving fronts.
* **Scope of the formal statements.** Table 6 now states that `R6_boundary` requires the heir to belong to every nonempty target set, including on inputs outside play. For Theorem 4(iii), `score_open_labels` supplies a common open set across the specified choices of heir. In `score_open_offers` the heir function is fixed first.
* **Comparison of versions.** The original utility skipped 853 auxiliary names as comparison roots. Normalization reached 505 of them. A separate check covered the remaining 348 and found no discrepancy in shared declarations. The corrected utility distinguishes these counts. A four-byte difference between two exports of the same 46 names came from generated names of bound variables in Mathlib. The reviewer reproduced the difference by changing a build setting. The expressions agreed up to renaming bound variables.
* **Informal arguments.** The reviewer examined the [proof appendix](appendix/standalone.pdf) and the use of Theorem 1 of Chen et al. in Proposition 5, including waiting, truncation of plans and histories of probability zero. That application remains informal. The review did not reprove the external theorem. C11 has its own Lean proof. The paper also clarifies the different space assumptions in Chen et al.'s Theorem 2. The historical example attributed to Harris et al. is cited through a secondary source.

The final wording and typesetting followed the review. The review did not include a fresh external reading of the final PDF. The paper studies an explicit extension of the conquest model and leaves the original simultaneous-attack conjecture open. See [limitations](LIMITATIONS.md).

## Reproducing the published checks

The [reproduction guide](reproduction/README.md) covers the five original procedures. The [results and logs](verification/RESULTS.md) document the authoring system's runs. This report summarizes the separate review. The additional review experiments are described here without their raw working files.

The [Lean manifest](verification/lean-sha256.txt) covers the 162 modules and three configuration files checked in the review. Its SHA-256 digest is `18372371eeaa2122cdc9be7da73db65c1d6d968c8ace6e6b1f1ae09725c092e9`. To check file integrity from the repository root on Linux, run the following commands.

```sh
sha256sum -c SHA256SUMS
sha256sum -c verification/lean-sha256.txt
```

On macOS use `shasum -a 256 -c` with the same filenames. A matching digest verifies file identity. To recheck the proofs, follow the build and replay instructions in the guide.
