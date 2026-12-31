# Limitations

## Scope of the model

- The exponent is fixed with `0 < γ < 1`. The results on guarantees up to four rulers and on failure from five rulers on are stated for this range only, so `γ ≥ 1` is not covered. The existence results of C11 do not use `γ < 1`; they hold for every `γ > 0`.
- Maps are finite and connected, and all armies are positive.
- Every attack uses the whole army. Reserves are not allowed.
- A plan is fixed before its first battle. A game in which the attacker may revise the plan between two attacks, or chooses each further attack only after a victory, is a different game. We do not study it.
- Fronts are independent. Lost stakes go to the defenders who won.
- After a total defeat all the land goes to one of the attacked rulers. Dividing the land, leaving it empty or giving it to a third ruler is not covered.
- An equilibrium is a pure subgame perfect equilibrium in which strategies may depend on the history. A lottery for the heir is a move of nature, not a mixed strategy of a player. The table in the README says nothing about mixed equilibria. For R0 to R6 the open sets of failures also exclude Markov perfect equilibria, pure and mixed: there is no profile of Markov strategies in which no ruler gains by exchanging his plan once for one other plan. About mixed Markov equilibria for R7 to R11, and about mixed strategies that depend on the history, nothing is stated.
- Failure means that there is no exact equilibrium. We say nothing about approximate equilibria.
- Existence says nothing about uniqueness, about peace or war, or about how an equilibrium is found.
- The model is theoretical. No data were used, and the numbers and shapes in the figures are illustrations or exact plots of the rules, not evidence about real conflicts.

## Relation to the original paper

- The baseline is the model of Dziubiński, Goyal and Minarsch (2021), in which a ruler attacks one opponent at a time. The rules for several fronts and for the heir are our additions.
- The original authors state a conjecture about simultaneous attacks. It concerns the outcome of the game, and it does not specify who gets the land after a total defeat. We do not prove it and we do not refute it.
- The original paper works mainly with Markov perfect equilibrium. Our existence results are about strategies that may depend on the history. The two should not be mixed up.
- We make no claim of priority. The search of the literature was limited.

## Limits of the individual results

- **C07 (at most four rulers).** The statement needs a contest function under which the poorer side gains from fighting, as is the case for `0 < γ < 1`. The heir must be one of the attacked rulers, and the rule must give a lawful heir (or lawful odds) for every attack.
- **C08, C10, C17 (failure for five or more rulers).** Failure holds for every `0 < γ < 1`. Failure on an *open set* of armies is proved for `γ ≥ 1/2`, and for every `γ` if there are at least six rulers. For exactly five rulers and `γ < 1/2` we do not claim an open set. There the proofs need two rulers with equal armies.
- **C09.** The army and the stake must act in opposite directions on the score: it rises with the army and falls with the stake, or it falls with the army and rises with the stake. A score that rises with both is not covered. For R6 the result in the table also needs that the heir is certain and does not change when all armies and stakes are multiplied by the same factor, and that ties between exactly two rulers are decided by a fixed symmetric choice; with ties by the smallest name it is enough that the ranking of the scores does not change. The open sets of failures for R2 to R6, and what is said there about Markov equilibria, are proved for such rules only: one certain heir, and labels without effect. If nature decides ties, the odds may depend only on the loser and on the set of tied rulers.
- **C11.** The existence results need a contest function that is continuous, positive for positive armies and zero at zero, as `x^γ` is for every `γ > 0`. Closedness has two parts: allowed labels and heir probabilities behave continuously along convergent attacks on fixed targets, and an allowed label stays allowed when the army and the stakes change in proportion. Closedness is sufficient for existence. It is not necessary: a short informal argument gives a rule that is not closed and still guarantees an equilibrium. The result that a rule without a lottery is not closed (`certain_jumps`) has its own assumptions: some active ruler has two different neighbours, one and the same label is allowed on every valid attack of this ruler, and under this label the heir is certain. R7 does not meet the second assumption.
- **C11 and general existence theorems.** The paper argues that C11 also follows from Theorem 1 of Chen, He, Sun and Xu (arXiv:2611.06620, version 2) after the game has been rewritten so that stakes of zero are allowed. This comparison is an informal argument. It is not part of the Lean project, and it uses a theorem of a preprint whose proof we have not checked. An AI system checked an earlier draft of it. The present text has not been reviewed independently, and no expert has reviewed it. C11 should therefore not be cited as a new existence principle.
- **R7, R11.** The attacker's choice among ties is announced with the plan, before the battle. That a choice after the battle leads to the same conclusion rests on a short informal argument, in which heirs of probability zero count as possible outcomes in both versions. It is not formalized.
- **Two meanings of "open".** For R0 to R6 the open sets are open in the space of all army vectors. For R9, R10 and R11 the Lean theorems give sets that are open relative to the set of vectors with total 1. If the rule does not depend on the unit of measurement, the paper passes from them to open sets of all army vectors; this step is an informal argument.

## Open questions

- The richest attacked ruler inherits and the attacker chooses among ties: for five or more rulers it is open whether an equilibrium is guaranteed.
- A condition on the rule that is both necessary and sufficient is not known to us.
- For five or more rulers we do not classify the maps on which a guarantee fails.
- Open sets of failures for five rulers and `γ < 1/2` under R0, R1, R9 and R11.

## Limits of the checks

- A formal proof covers the Lean statement and its assumptions. It does not show that the model is a good description of anything, and it does not cover explanations, figures or informal remarks.
- The proofs in `appendix/` are in ordinary mathematical language and were written separately from the Lean files. The [review history](AI_USAGE.md) distinguishes the source and manuscript versions examined by each AI system. No line-by-line certification of the entire manuscript is claimed. Where the appendix or the paper says more than the Lean statement, the additional part rests on the informal proof alone.
- The proofs and all checks of them so far were produced by AI systems. The checking systems had seen earlier material of the project, so their checks were not blind. We do not claim that a human expert has reviewed the work.
- The build, the axiom check, the replay in the kernel and the runs of two further proof checkers that `verification/RESULTS.md` records were made by the AI system that also prepared the package. The separate review is described in [AI_USAGE.md](AI_USAGE.md).
- Records in `verification/` refer to the exact files that they list. They do not carry over to changed files or to other versions.
