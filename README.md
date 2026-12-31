# Territorial Inheritance and Equilibrium Existence in Multi-Front Wars

[Paper](paper/main.pdf) · [Proof appendix](appendix/standalone.pdf) · [Lean statements](lean/SP01Statements.lean) · [Independent verification](INDEPENDENT_REVIEW.md) · [Reproduction guide](reproduction/README.md)

**Jaewoo Lee** · Working paper · 31 December 2026 · 1.0.0

This research uses AI-assisted proofs and computation. The [contribution statement](AI_USAGE.md) and [scope restrictions](LIMITATIONS.md) explain who ran each check and which arguments remain informal.

This PDF incorporates the wording corrections of 1 January 2027. The draft date on the title page is 31 December 2026. The paper was typeset with Tectonic 0.17.0. PDF pagination may differ between TeX engines.

## The question

In the model of Dziubiński, Goyal and Minarsch ([The Strategy of Conquest](https://doi.org/10.1016/j.jet.2020.105161), Journal of Economic Theory 191, 2021, 105161), rulers on a connected map fight one opponent at a time, always with the whole army.
We study an extension in which a ruler may divide the army and attack several neighbours at once.
The extension needs one rule that the original model does not need: when an attacker loses on every front, who gets the land?

We always give all of that land to one of the attacked rulers, the *heir*, and ask how the choice of the heir affects the existence of a pure subgame perfect equilibrium.
The answer depends on the rule. With at most four rulers an equilibrium exists under every rule that we consider. With five or more rulers it exists under some rules, and under others it fails on some maps.

![Baseline and extension](figures/fig01.svg)

## The model in brief

- The map is a finite connected graph. Each ruler starts with one node and a positive army.
- In each round the rulers are asked in random order. A ruler waits, or announces a plan, which is a finite list of attacks. After a plan has ended a new round starts. The game ends in peace when all rulers in a round have waited.
- Each attack divides the whole army of the attacker over one or more neighbours. The fronts are independent.
- A stake `x` beats an army `y` with probability `x^γ / (x^γ + y^γ)`, where `0 < γ < 1` is fixed.
- An attacker who wins somewhere keeps the land and takes over the rulers who were beaten. The stakes of lost fronts go to the rulers who won there. The plan goes on only if every front was won.
- An attacker who loses everywhere is eliminated, and one of the attacked rulers inherits all the land.
- Strategies may depend on the whole history. The payoff of a ruler is the expected army at the end of the game.

The drawings [fig06](figures/fig06.pdf) and [fig02](figures/fig02.pdf) show the order of moves and the inheritance. File numbers are not the figure numbers of the paper; [figures/README.md](figures/README.md) lists both.

## The rules for the heir

A rule picks one of the attacked rulers for every total defeat. It may use the current map, the armies, the stakes, a label that the attacker announces with the plan, and a draw of nature. It may not use the earlier history.

| Rule | The heir is |
|---|---|
| R0 | the attacked ruler with the smallest name (or any other fixed order of names) |
| R1 | a fixed function of the loser and of the set of attacked rulers |
| R2, R3 | the richest or the poorest attacked ruler, ties by name |
| R4, R5 | the attacked ruler who faced the largest or the smallest stake, ties by name |
| R6 | the attacked ruler with the best score, where the score rises with the army and falls with the stake, or the other way round, ties by name |
| R7 | the ruler who faced the largest stake; the attacker chooses among ties |
| R8 | drawn by nature, with probabilities proportional to the stakes |
| R9 | drawn by nature, with probabilities that depend only on the loser and on the set of attacked rulers, for example equal ones |
| R10 | the ruler with the best score as in R6; nature draws among ties |
| R11 | the ruler with the lowest army or stake; the attacker chooses among ties |

The families overlap: R0 is a case of R1, and R2 to R5 are cases of R6.
Where the attacker chooses among ties, the choice is the announced label, so it is made before the battle.

## Results

A rule *guarantees* an equilibrium for `n` rulers if a pure subgame perfect equilibrium exists on every connected map with `n` rulers and for all positive armies. The labels are those of the theorems in the paper (`thm:C07` and so on). All statements in the table are for fixed `0 < γ < 1`.

| Label | Statement | Main Lean declarations (namespace `SR06`) |
|---|---|---|
| C07 | For `n ≤ 4` every such rule guarantees an equilibrium. | `exists_spe_le_four` |
| C08 | R0 and R1 guarantee an equilibrium if and only if `n ≤ 4`. | `gameS_exists_spe_iff`, `gameS_open`, `gameS_open_all` |
| C09 | R2 to R6 and R10 guarantee an equilibrium if and only if `n ≤ 4`. For R6 the ranking by score must not change when all armies and stakes are multiplied by the same factor. | `gameL_exists_spe_iff`, `gameB_exists_spe_iff`, `score_open`, `gameC_exists_spe_iff`, `gameC_open` |
| C10 | R9 guarantees an equilibrium if and only if `n ≤ 4`. | `lotS_exists_spe_iff`, `unif_exists_spe_iff`, `lotS_open`, `lotS_open_all` |
| C11 | R7 and R8 guarantee an equilibrium for every `n`. So does every rule that satisfies a closedness condition. | `exists_spe`, `max_exists`, `prop_exists`, `certain_jumps` |
| C17 | R11 guarantees an equilibrium if and only if `n ≤ 4`. | `gameA_exists_spe_iff`, `gameA_open` |

The declarations in the table are the main theorems. Those for R0 to R6 are about games without labels in which every attack has one certain heir. Added theorems in the namespace `SP01` carry the results over to the rules as they are described above, with any labels that have no effect. [verification/THEOREMS.md](verification/THEOREMS.md) lists both kinds with their hypotheses.

When a guarantee fails, some map and some armies have no such equilibrium. It does not fail on every map.
The drawing [fig04](figures/fig04.pdf) says for which rules and exponents the failure is known on an open set of army vectors, and in which sense "open" is meant. The drawing [fig07](figures/fig07.pdf) shows the two ways in which a small change of a stake can change the heir.

We do not present C11 as a new existence principle. The paper compares it with a general existence theorem of Chen, He, Sun and Xu ([arXiv:2611.06620](https://arxiv.org/abs/2611.06620v2)) and argues that C11 also follows from that theorem once the game is written in a different form. This comparison is an informal argument. It is not part of the Lean project, and it uses a theorem of a preprint whose proof we have not checked. The discussion of their Theorem 2 distinguishes the compact space of initial choices from the Polish state space. No human expert review is claimed.

## What we do not claim

Please read [LIMITATIONS.md](LIMITATIONS.md) before you cite a result. In particular, this work neither proves nor refutes the conjecture that the original authors state for simultaneous attacks. That conjecture concerns the outcome of the game, and it does not say who inherits after a total defeat. We make no claim of priority.

## Contents

| Path | Content |
|---|---|
| `paper/` | the paper (`main.tex`, `references.bib`, `main.pdf`) |
| `appendix/` | detailed proofs in ordinary mathematical language, written separately from the Lean files (`proofs.tex`; printed as part of the paper, and alone as `standalone.pdf`) |
| `figures/` | figures as PDF and SVG, with their TikZ sources and [a table of sources and limits](figures/README.md) |
| `lean/` | the Lean 4 project |
| `reproduction/` | how to build and check the Lean project, see [its README](reproduction/README.md) |
| `verification/` | records of the checks that were run on the Lean files: [results](verification/RESULTS.md), [names, hypotheses and scope of the main and the added theorems](verification/THEOREMS.md), [origin of the files](verification/SOURCE.md) |
| [`INDEPENDENT_REVIEW.md`](INDEPENDENT_REVIEW.md) | independent AI review, corrections and limits of the checks |
| [`LIMITATIONS.md`](LIMITATIONS.md) | scope, assumptions and open questions |
| [`AI_USAGE.md`](AI_USAGE.md) | what a person decided and what AI systems did |

## Scope of the formal results

Table 6 lists selected additional results. The [full inventory](verification/added-theorems.tsv) gives all 45 names. The [theorem guide](verification/THEOREMS.md) distinguishes the stronger heir condition in `R6_boundary` from the hypotheses used for the full-dimensional result in Theorem 4(iii).

## Checking the results

[Independent verification](INDEPENDENT_REVIEW.md) summarizes a second AI system’s review of the six main results. It rebuilt all 162 project modules twice, checked the axiom dependencies of 91 named results and reproduced all 66 error tests. The review identified corrections to the manuscript and the counts in a comparison utility. The Lean definitions and proofs were unchanged.

The versions of Lean and Mathlib are pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`. Follow the instructions in [reproduction/README.md](reproduction/README.md). What was in fact run, with exit codes and logs, is in [verification/RESULTS.md](verification/RESULTS.md). The authoring AI system ran the five checks. The comparison section also describes a later check by a second AI system, which had access to earlier work. The original logs are unchanged.

A formal proof supports exactly the Lean statement that was checked. Two things are left to the reader: whether the definitions in `lean/` say what the paper says, and whether the records in `verification/` belong to the files at hand. If the records are missing, or their hashes do not match the files, treat the statements as unchecked for that copy.

## Citation and licence

Jaewoo Lee (2026). *Territorial Inheritance and Equilibrium Existence in Multi-Front Wars*. Working paper, version 1.0.0. [Citation file](CITATION.cff).

No additional licence is granted here for the text, figures, data or code. Third-party materials and dependencies retain their own terms.
