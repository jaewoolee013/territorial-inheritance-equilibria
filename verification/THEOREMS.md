# Main theorems: names, hypotheses, scope

Every row is one Lean theorem. The column *source* gives the theorem that carries the proof, the column *restatement* the theorem of
`lean/SP01Statements.lean` that repeats its complete statement and is proved by the source theorem alone. The same list, readable by
programs, is `main-theorems.tsv` (23 rows). The labels C07 to C11 and C17 are those of the paper (`thm:C07` and so on).

Eight of the 23 theorems (`C07_deterministic`, the three on C08, and `C09_largest_stake`, `C09_score`, `C09_score_open`, `C09_four_rules`) are
about `Model`: every attack has one certain heir and there are no labels. The section "The games of the paper" below lists the theorems that carry
them over to `LModel`, the game with labels; `added-theorems.tsv` has their names.

## The game

| Notion | Lean | File |
|---|---|---|
| state: owner of every vertex, army of every ruler | `SR01.Config`, `SR01.start` | `SR01Defs` |
| attack: a nonempty set of neighbours, positive stakes that use the whole army | `SR01.Attack`, `SR01.Attack.Valid` | `SR01Defs` |
| win probability `f x / (f x + f y)`, independent fronts | `SR01.win`, `SR01.prob` | `SR01Defs` |
| contest function `x ^ γ` | `SR01.tullock` | `SR01Claims` |
| game with one heir for every attack | `SR01.Model` | `SR01Defs` |
| game with a label on every attack and a lottery for the heir | `SR06.LModel` | `SR06A` |
| histories, feasible profiles, expected payoffs | `SR03.Legal`, `SR03.FeasH`, `SR03.EH`; `SR06.Legal`, `SR06.FeasH`, `SR06.EH` | `SR03V`; `SR06A` |
| pure subgame perfect equilibrium with memory | `SR03.IsSPE`; `SR06.IsSPE` | `SR03V`; `SR06A` |
| Markov perfect equilibrium, pure and mixed | `SR01.IsMPE`; `SR03.Mix.IsMixMPE` | `SR01Defs`; `SR03MA` |

A ruler who is asked answers with peace or with a finite plan. The next attack of a plan is carried out only after a complete victory. A lost
stake goes to the defender. An attacker who loses every front is eliminated, and one of the attacked rulers, the heir, receives all his land.
A round ends when every active ruler has chosen peace. In `IsSPE` a profile prescribes a plan after every legal history, also after histories
that the profile itself never reaches, and no ruler gains by changing his own plans at any number of histories.

`PoorRewarding f` (`SR01Defs`): `f` is positive and strictly increasing on `(0,∞)`, and for `0 < x < y` the weaker side gains in expectation,
`x < (x + y) · f x / (f x + f y)`. `x ^ γ` with `0 < γ < 1` has this property.

`IsSPE` allows memory and is pure. The existence statements say nothing about Markov perfect equilibria, and the statements on nonexistence of
mixed equilibria concern Markov perfect equilibria (`IsMixMPE`), not mixed profiles with memory.

## C07: at most four rulers

| Source | Module | Restatement | Hypotheses | Conclusion |
|---|---|---|---|---|
| `SR06.exists_spe_le_four` | `SR06F` | `SP01.C07_lottery` | `Rule L` (heir probabilities on the attacked rulers are nonnegative and add up to 1; some label is allowed on every valid attack), `Reg L.f` (positive on positive numbers, `f 0 = 0`, continuous on `[0,∞)`), `PoorRewarding L.f`, connected map, `Good c₀` (active rulers have positive armies, the others none), at most 4 active rulers | an equilibrium exists |
| `SR06.exists_spe_le_four'` | `SR06F` | `SP01.C07_deterministic` | `Nice M` (the heir is an attacked ruler, connected map, `PoorRewarding`, `f 0 = 0`, every division allowed), `f` continuous on `[0,∞)`, `Good c₀`, at most 4 active rulers | an equilibrium exists |

The order in which rulers are asked (uniform among those who have not yet chosen peace) and the form of a plan are part of the model.

## C08: the heir depends on the loser and on the set of attacked rulers

`Choice χ`: `χ i T ∈ T` for every nonempty `T`. Always `0 < γ < 1`.

| Source | Module | Restatement | Further hypotheses | Conclusion |
|---|---|---|---|---|
| `SR06.gameS_exists_spe_iff` | `SR06YK` | `SP01.C08_boundary` | | an equilibrium exists on every connected map with `n` rulers and for all positive armies if and only if `n ≤ 4` |
| `SR06.gameS_open` | `SR06YK` | `SP01.C08_open_half` | `1/2 ≤ γ`, `5 ≤ n` | some connected map and some nonempty open subset of `ℝⁿ` of positive armies without a pure equilibrium with memory, without a mixed and without a pure Markov perfect equilibrium |
| `SR06.gameS_open_all` | `SR06YN` | `SP01.C08_open_six` | `6 ≤ n` | the same |

The failure for `n = 5` and `γ < 1/2` is a failure at some vector of armies; an open set is not claimed in that case.

## C09: the highest score inherits

`Up φ`: the score `φ army stake` rises with the army and falls with the stake (weakly in each, strictly if both change strictly).
`Down φ`: the reverse. `Unit φ`: the order of the scores does not depend on the unit of measurement. `Dist χ`: probabilities on every nonempty set.

| Source | Module | Restatement | Further hypotheses | Conclusion |
|---|---|---|---|---|
| `SR06.gameL_exists_spe_iff` | `SR06X` | `SP01.C09_largest_stake` | largest stake, ties by the smallest number | boundary `n ≤ 4` |
| `SR06.gameB_exists_spe_iff` | `SR06RX` | `SP01.C09_score` | `Up φ` or `Down φ`, `Unit φ`, ties by the smallest number | boundary `n ≤ 4` |
| `SR06.score_open` | `SR06RX` | `SP01.C09_score_open` | `Up φ` or `Down φ` on all of `ℝ × ℝ`, `5 ≤ n`, a symmetric choice `τ`; games `M` with `Nice M`, `HeirSp M` (for all states and attacks, also impossible ones, the heir does not change when armies and stakes are multiplied by the same positive number) and `Score φ τ M` (for all states and all attacks with a target, also impossible ones, the heir is a target with the highest score, and `τ` names him if there are exactly two targets with equal scores) | one map and one nonempty open subset of `ℝⁿ`, chosen after `γ, n, φ, τ` and before `M`, on which all these games fail as in C08 |
| `SR06.four_rules` | `SR06RX` | `SP01.C09_four_rules` | richest, poorest, largest stake, smallest stake | boundary `n ≤ 4` |
| `SR06.gameC_exists_spe_iff` | `SR06ZQ` | `SP01.C09_draw` | `Up φ` or `Down φ`; ties decided by a lottery `χ` with `Dist χ` that depends on the loser and on the set of tied rulers | boundary `n ≤ 4` |
| `SR06.gameC_open` | `SR06ZQ` | `SP01.C09_draw_open` | the same, `5 ≤ n` | failure on a nonempty relatively open set of armies with total 1 |
| `SR06.four_draws` | `SR06ZQ` | `SP01.C09_four_draws` | richest, poorest, largest stake, smallest stake, fair draw at ties | boundary `n ≤ 4` |

A tie rule outside these two kinds is not covered. In particular a lottery at ties that depends on the stakes is not covered.

## C10: lotteries that do not depend on the stakes

| Source | Module | Restatement | Hypotheses | Conclusion |
|---|---|---|---|---|
| `SR06.lotS_exists_spe_iff` | `SR06ZJ` | `SP01.C10_boundary` | `0 < γ < 1`, `Dist χ`; the probabilities depend on the loser and on the set of attacked rulers only | boundary `n ≤ 4` |
| `SR06.unif_exists_spe_iff` | `SR06ZJ` | `SP01.C10_uniform` | equal probabilities | boundary `n ≤ 4` |
| `SR06.lotS_open` | `SR06ZJ` | `SP01.C10_open_half` | `1/2 ≤ γ < 1`, `5 ≤ n` | failure on a nonempty relatively open set of armies with total 1 |
| `SR06.lotS_open_all` | `SR06ZK` | `SP01.C10_open_six` | `0 < γ < 1`, `6 ≤ n` | the same |

## C11: rules without jumps

`Closed L`: along a convergent sequence of attacks with fixed targets an allowed label stays allowed in the limit and the heir probabilities
converge, those of rulers whose stake vanishes to 0; and an allowed label stays allowed when the army of the attacker changes size and the
stakes change in proportion.

| Source | Module | Restatement | Hypotheses | Conclusion |
|---|---|---|---|---|
| `SR06.exists_spe` | `SR06C` | `SP01.C11_closed` | `Lott L`, `Reg L.f`, `Closed L`, `Good c₀` | an equilibrium exists, for every number of rulers and every map |
| `SR06.prop_exists` | `SR06D` | `SP01.C11_proportional` | lottery in proportion to the stakes, `Reg f`, positive armies | an equilibrium exists |
| `SR06.max_exists` | `SR06D` | `SP01.C11_largest_named` | largest stake, the attacker names the heir among the largest, `Reg f`, positive armies | an equilibrium exists |
| `SR06.certain_jumps` | `SR06ZL` | `SP01.C11_certain_jumps` | `Lott L`, `Good c`, an active ruler with two different neighbours, one label allowed on all his valid attacks, and under this label every heir probability is 0 or 1 | `L` is not `Closed` |

`Closed` is a sufficient condition. It is not claimed to be necessary, and `certain_jumps` does not say that a rule with a certain heir
has no equilibrium.

## C17: the attacker decides ties

`Low φ`: the score falls strictly when army and stake both rise. The attacker writes the heir on his plan and may name any attacked ruler
with the highest score.

| Source | Module | Restatement | Hypotheses | Conclusion |
|---|---|---|---|---|
| `SR06.gameA_exists_spe_iff` | `SR06ZS` | `SP01.C17_boundary` | `0 < γ < 1`, `Low φ` | boundary `n ≤ 4` |
| `SR06.gameA_open` | `SR06ZS` | `SP01.C17_open` | `Low φ`, `5 ≤ n`, and `1/2 ≤ γ` or `6 ≤ n` | failure on a nonempty relatively open set of armies with total 1 |
| `SR06.two_choices` | `SR06ZS` | `SP01.C17_two_rules` | poorest attacked ruler, smallest stake | boundary `n ≤ 4` |

The rule "the richest attacked ruler inherits, ties decided by the attacker" does not satisfy `Low` and is not covered.

## Three kinds of failure

* *failure of the boundary*: for the given `n` and `γ` there is at least one connected map with at least one vector of positive armies without
  equilibrium. It does not mean that every map fails.
* *open in `ℝⁿ`* (C08, `C09_score_open`): the armies without equilibrium contain a nonempty open subset of `ℝⁿ`.
* *relatively open* (`C09_draw_open`, C10, C17): there is an open `O ⊆ ℝⁿ` that contains a positive vector with total 1, and the failure holds
  for the positive vectors of `O` with total 1.

The results concern the game defined above. They are not a statement about other rules for simultaneous attacks.

## The games of the paper: the added theorems

In the paper an attack is a pair `(T, x)` with `x` a vector on `T`, every attack has a label, and scores are given for positive armies and stakes.
The modules `SP01Vectors` to `SP01Checks` prove the results in this form. No theorem above is changed.

| Notion | Lean | File |
|---|---|---|
| the labels offer the attacker exactly the distributions in `Q c i a`, at states with positive armies and for possible attacks | `SP01.Offers Q L` | `SP01Offer` |
| the distributions of the rules: one certain heir `h` (R1 to R6), R9, R8, R10, R7 and R11 | `SP01.sureQ h`, `lotQ`, `propQ`, `tieQ`, `pickQ` | `SP01Offer` |
| the game in which nothing is written down for rulers who are not attacked | `SP01.onT L` | `SP01Twin` |
| up, down, unit-free, low, for positive armies and stakes only | `SP01.UpP`, `DownP`, `UnitP`, `LowP` | `SP01Rules` |
| the hypotheses of C09 (iii) for positive armies and possible attacks only | `SP01.TopScore` | `SP01Rules` |
| the rule guarantees an equilibrium for `n` rulers, for all games that offer `Q` | `SP01.Guarantee` | `SP01Paper` |
| failure on an open subset of `ℝⁿ`; on a relatively open set of armies with total 1 | `SP01.FailsOpen`; `SP01.FailsSimplex` | `SP01Paper` |
| Markov perfect equilibrium with labels, pure and mixed | `SP01.IsMPEA`; `SP01.IsMixMPEA` | `SP01Markov` |
| a Markov profile, mixed or pure, in which no ruler gains by one other plan at one state | `SP01.NoBetterPlan` | `SP01OneL` |
| none of these, and no pure subgame perfect equilibrium with memory | `SP01.NoEquilibrium` | `SP01OneL` |

| Theorem (namespace `SP01`) | Module | Hypotheses | Conclusion |
|---|---|---|---|
| `spe_twin` | `SP01Twin` | `Into` in both directions, `Lott` for each game, a contest function positive at positive stakes, and a good initial state | at the given state and waiting set, one game has a pure SPE with memory if and only if the other does |
| `spe_tags`, `spe_onT` | `SP01Twin` | the same game with other labels that have no effect; with or without entries for rulers who are not attacked | one has an equilibrium with memory if and only if the other has |
| `offers_spe` | `SP01Offer` | two games on one map that offer the same distributions | the same |
| `spe_sure` | `SP01Sure` | the rule of `L` gives the land for certain to the heir named by `M`, whatever the label | an equilibrium of `L` gives one of `M`, so failure carries over from `M` to `L` |
| `spe_sure_iff`, `spe_five` | `SP01Back`, `SP01Rules` | in addition every state with fewer active rulers has an equilibrium; for at most five active rulers in the current state this follows under the assumptions of C07 | the converse |
| `mix_sure`, `mpe_sure` | `SP01Markov` | as for `spe_sure` | leaving out the labels of a mixed or pure Markov perfect equilibrium of `L` gives one of `M` |
| `oneM_iff` | `SP01OneM` | one certain heir | a mixed Markov profile is an equilibrium if and only if no ruler gains by one other plan, chosen for certain, at one state |
| `one_sure`, `one_pure`, `no_equilibrium` | `SP01OneL` | see individual statements | a local comparison descends to the unlabelled game, the pure case reduces to a plan comparison, and absence of SPE and both MPEs in `M` implies all four failures in `L` |
| `C07_paper`, `le_four` | `SP01Rules`, `SP01Paper` | C07 for attacks without entries outside the targets; for `x ^ γ` | an equilibrium exists |
| `R1_boundary`, `R1_open` | `SP01Paper` | C08, any labels | boundary `n ≤ 4`; `FailsOpen` |
| `score_open_labels` | `SP01Rules` | C09 (iii), `5 ≤ n`, `UpP φ` or `DownP φ`, a symmetric choice `τ` on pairs | one connected map and one nonempty open set of positive resources for all models with `Names h L` and `TopScore φ τ G h` on that map. There is `NoEquilibrium` throughout the set |
| `score_open_offers` | `SP01Paper` | as above with a fixed heir function `h`, `TopScore` on every connected map, target membership on valid attacks in good states and invariance under `Same` there | `FailsOpen` for `sureQ h` |
| `R6_boundary` | `SP01Paper` | the conditions of `score_open_offers` for arbitrary `n`, with stronger target membership. For **every** state, loser and attack with a nonempty target set, including infeasible inputs, `h` must choose a member of that set | boundary `n ≤ 4` |
| `R2_R6_boundary`, `R2_R6_open`, `R2_R5` | `SP01Paper` | `UpP φ` or `DownP φ`, `UnitP φ`, ties by the smallest number; the four rules R2 to R5 | boundary `n ≤ 4`; `FailsOpen` |
| `R10_boundary`, `R10_open` | `SP01Paper` | `UpP φ` or `DownP φ`, ties by a lottery | boundary `n ≤ 4`; `FailsSimplex` |
| `R9_boundary`, `R9_open` | `SP01Paper` | C10, any labels | boundary `n ≤ 4`; `FailsSimplex` |
| `R11_boundary`, `R11_open` | `SP01Paper` | `LowP φ` | boundary `n ≤ 4`; `FailsSimplex` |
| `R7_exists`, `R8_exists` | `SP01Paper` | C11, any labels, `Reg f` | an equilibrium exists for every `n` and every map |

### Other entries in [the full inventory](added-theorems.tsv)

All names below are in the namespace `SP01`.

| Module | Theorem names | Role |
|---|---|---|
| `SP01Offer` | `extend_up`, `extend_down`, `extend_low` | Extend a score from positive inputs while preserving its ordering there. |
| `SP01Offer` | `topH_score` | Check the rule for a highest score with ties settled by the smallest name. |
| `SP01Paper` | `guarantee_iff` | Relate a guarantee across models to its test on representatives. |
| `SP01Checks` | `paper_R1`, `paper_R2_R6`, `paper_R7`, `paper_R8`, `paper_R9`, `paper_R10`, `paper_R11` | Check which distributions the model with stakes recorded on the target set offers. |
| `SP01Checks` | `partial_score`, `markov_ok` | Check examples for the score and Markov assumptions. |

### Which deviations count

* In `IsMPE` and `IsMPEA` a ruler may change his pure Markov strategy at any number of states; in `IsMixMPE` and `IsMixMPEA` his mixed Markov
  strategy. A mixed strategy is a probability on plans for each state, each set of rulers who have waited and each ruler asked, on a σ-algebra
  of its own for which "waiting" is an event; almost every plan is possible. All expected payoffs of the profile exist. A deviation without
  an expected payoff counts with the value zero that Lean gives to such an integral. Payoffs are never negative, so this changes nothing (`oneM_iff`).
* `NoBetterPlan` compares only with one other possible plan, chosen for certain, once. It is the weakest of these notions, so the statement that no such
  profile exists is the strongest. It holds for every notion of equilibrium in Markov strategies that admits at least these deviations.
* Subgame perfect equilibria with memory are pure, and a deviation may change the plans of one ruler after any number of histories.

### What stays outside the formal development

* The converse in `spe_sure_iff` assumes existence for smaller states. From six active rulers on, the four-ruler theorem no longer supplies this automatically. Even an heir with probability zero can require a continuation. We make no claim about the converse without the hypothesis. No main theorem needs this direction.
* Labels are written before the battle. That a choice after the defeat leads to the same conclusion is not formalized.
* Nothing is stated about equilibria in mixed strategies that depend on the history, nor about mixed Markov equilibria for R7 to R11.

## Scope of the heir condition

The stronger membership condition belongs to `R6_boundary` in `SP01Paper.lean`. The score comparisons themselves apply to feasible attacks in good states. The condition `Same` identifies two encodings with the same targets and the same stakes on those targets. The full-dimensional failure result in Theorem 4(iii) uses `score_open_labels` in `SP01Rules.lean`, which does not impose the stronger membership condition. The source statements control the quantifiers in each case.
