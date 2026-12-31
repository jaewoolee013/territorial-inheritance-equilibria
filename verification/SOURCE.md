# How the package was cut out of the full development

The proofs were first written in a larger Lean development with 589 modules that also contains results which the paper does not use. This
package contains only what the main theorems of the paper need.

1. The modules reached by the imports of the main theorems were taken: 308 of 589.
2. These 308 modules were compiled unchanged (the reference build).
3. Declarations that the main theorems do not use were deleted. A declaration was kept if it occurs in the compiled type or proof of a main
   theorem, of a kept declaration, or of the error-injection witnesses and the small files listed in step 5, or if a kept declaration did not
   compile without it (one case).
   Modules without a remaining declaration were removed, and imports of them were replaced by their own imports. From three `open` lines the
   name of a namespace that no longer exists was taken out. Nothing in a kept declaration was rewritten: a script found all 1,340 kept
   declarations unchanged and in the original order in the original modules. 147 modules remain; 161 modules and 2,716 declarations were left out.
4. Comments that described deleted results were replaced. The source without comments is the same before and after this step.
5. Three modules were added at first: `SP01Statements` (the main theorems restated, each proved by its source theorem alone), `SP01Sanity` (the hypotheses
   can be met, contrasts between rules) and the root `SP01`.
6. The package was compiled again and compared with the reference build (`reproduction/Compare.lean`): of the 2,917 entries in these modules,
   2,064 non-auxiliary roots (1,427 theorems) matched after normalization. Of the 853 skipped auxiliary entries, only those reached during normalization
   contributed by content. The old log labels the skipped count as compared. In that comparison eight generated lemmas stand in another module there
   (`logs/compare-reference.txt`).
7. The exports of the main theorems with everything they use, library included, were compared line by line: 8,783,160 lines each, 1,424 of them
   differ, and only in the number inside a made-up name (`logs/compare-exports.txt`).

8. Twelve modules were added later: `SP01Vectors`, `SP01Twin`, `SP01Sure`, `SP01Back`, `SP01Push`, `SP01Markov`, `SP01OneM`, `SP01OneL`, `SP01Rules`,
   `SP01Offer`, `SP01Paper` and `SP01Checks` (section "The games of the paper" in `THEOREMS.md`). They use the 149 modules
   of steps 1 to 5 without changing them; only the root `SP01` (two more imports) and `lakefile.toml` (twelve more names) differ from the package
   of step 5. `Opt`, `EqS` and the lemmas up to `EqS_sound` in `SP01Vectors` stand in the larger development in the same words; the rest is new.
   After this step the non-auxiliary roots of the 147 modules were compared with those of the package of step 5, in both directions and with no difference
   (`logs/compare-previous.txt`), and the 46 theorems of step 5 give the same export byte for byte (`RESULTS.md`).

The reference build itself is not part of the package, so steps 6 and 7 can be repeated only with the larger development. The checks in
`RESULTS.md` do not depend on it.
