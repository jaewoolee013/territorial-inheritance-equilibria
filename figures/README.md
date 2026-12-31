# Figures

Each figure is available as PDF (for the paper) and SVG (for web pages). The TikZ sources are in [`src/`](src/). LaTeX captions are in [`captions.tex`](captions.tex).

The numbers in the table are those of the file names. The column *Paper* gives the number of the same figure in the paper. fig04 and fig05 are not used in the paper. The remaining figure of the paper, Figure 5, is `paper/fig-fork.tex`.

All figures are our own drawings. None shows data or the outcome of a simulation. Numbers and sizes in the drawings have no meaning unless the table says so.

| File | Paper | What it shows | Source | Limits |
|---|---|---|---|---|
| Fig. 1: [PDF](fig01.pdf), [SVG](fig01.svg), [source](src/fig01.tex) | 1 | Baseline (one opponent, whole army) and extension (army divided over several neighbours), with the possible results for three rulers on a line | Baseline: Dziubiński, Goyal and Minarsch (2021), description of the game. Extension: definitions `aft`, `outs` and `pro` in the Lean project | One attack only. The baseline is redrawn from the text of the authors' manuscript of November 2020. |
| Fig. 2: [PDF](fig02.pdf), [SVG](fig02.svg), [source](src/fig02.tex) | 2 | Total defeat of an attacker on three fronts, and the three maps that can follow | Definitions `aft` and `outs` | A star with four rulers, as an illustration. Which map follows is decided by the rule for the heir. |
| Fig. 3: [PDF](fig03.pdf), [SVG](fig03.svg), [source](src/fig03.tex) | 4 | Probability that one of two attacked rulers inherits, as a function of the share of the army sent against him, for R8, R9, R4, R10 and R7 | Exact plots of the definitions of the rules. Guarantees: C09, C10, C11 | Two targets. R9 is drawn for equal probabilities, R4 for the case in which ruler 1 has the smaller name, and R10 for the score "largest stake" with equal probabilities at a tie. The jump alone does not prove that an equilibrium is missing. |
| Fig. 4: [PDF](fig04.pdf), [SVG](fig04.svg), [source](src/fig04.tex) | – | For which rules and numbers of rulers an equilibrium is guaranteed, and where failure on an open set of armies is proved | C07 to C11 and C17; declarations in the table of the main README | "Fails" means that some map and some armies have no equilibrium, not that no map has one. For `n = 5` and `γ < 1/2` no open set is claimed for R0, R1, R9 and R11. For R6 the ranking by score must not change when all armies and stakes are multiplied by the same factor. |
| Fig. 5: [PDF](fig05.pdf), [SVG](fig05.svg), [source](src/fig05.tex) | – | The map with five rulers that the proofs of failure use, and the two ways in which the last ruler to be asked loses a best plan. The symbols `U`, `S`, `J'`, `z` and `δ` are those of the paper | C08, C10, C17 (switch 1) and C09 (switch 2); declarations `Fork5`, `forkT`, `fork_none`, `star_sw`, `star_rich`, `star_poor`, `star_lot` | A sketch of the proof, not the proof. The curves in (e) are schematic and were not computed. They are drawn for the case in which larger `z` is the good side. For scores that fall with the army and rise with the stake (R3 and R4, for example) the good side is the left one. With six or more rulers there are further leaves at `s`. |
| Fig. 6: [PDF](fig06.pdf), [SVG](fig06.svg), [source](src/fig06.tex) | 3 | The order of events in the extended game: whose turn it is, the plan with its labels, and what follows after victory on all fronts, on some or on none | Definitions of the game in the Lean project | The choice of the heir is one step in the box for the total defeat. Its form depends on the rule. |
| Fig. 7: [PDF](fig07.pdf), [SVG](fig07.svg), [source](src/fig07.tex) | 6 | The two ways in which the heir can change with the stake `z` of the last ruler to be asked: the set of targets changes at the threshold `J'`, or two targets with nearly equal armies change places in the score | C08, C10, C17 (a) and C09 (b); declarations `star_sw`, `star_swL`, `star_rich`, `star_poor` | A sketch of one step of the proofs. The threshold is not drawn to scale. At exact equality the tie rule decides. |

## Building the figures

The build needs a TeX distribution with TikZ, `standalone` and Latin Modern, and `pdftocairo` (Poppler) for the SVG files.

```sh
cd figures/src
sh build.sh          # all figures
sh build.sh fig03    # one figure
```

The colours are blue `#0072B2` and vermilion `#C04A00`. Every distinction that uses colour is also made by a label or a line style.
