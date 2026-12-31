# Use of AI systems

This work was produced to a large extent by AI systems. A person made the decisions, and no person is recorded as having checked the mathematics.

| Who | What |
|---|---|
| Person | **Decisions.** Chose the topic, asked the questions, set the limits of time and cost, decided when to continue and when to stop, asked for the checks, passed material between the systems, and delegated the division of the follow-up work on this package to GPT. Every decision to publish is the person's. |
| GPT and Codex (OpenAI) | **Planning, literature and verification.** As delegated by the person, GPT divided the follow-up work on this package into parts and set the scope and time limit of each part. It also supplied the common brief and a summary of earlier literature. It checked selected citations against their sources and supplied wording that distinguishes the two spaces in Theorem 2 of Chen et al. Claude typeset this correction. The account of the four-stage example of Harris et al. uses He and Sun as a secondary source. Codex reviewed the definitions, proofs and Lean files of the development from which this package was made. |
| Codex (OpenAI) | **Manuscript review.** Compared the text with the Lean statements and reported errors for correction. |
| Claude (Anthropic) | **Execution.** Wrote the definitions, theorems and proofs, wrote and ran the Lean files, searched the literature, and wrote the paper, the appendix, the figures, the documents and the checking tools of this package. |

**Names of the systems.** The sessions were labelled Claude Opus 5.6 (effort "Extra") and GPT-6.3 Astra (effort "Extra High"). These labels were shown to the user. They were not verified in any other way.

**What the reviews were.** The first review rebuilt the Lean files of the larger development from which this package was made, rechecked them with the Lean kernel, inspected the definitions and ran tests in which errors were planted on purpose. The second review was made on an earlier draft of this package. It read the proofs in the paper and the appendix, compared the statements with the Lean files, and built and rechecked the Lean modules that the draft contained. It found wrong explanations and sentences that said more than was proved; the present version corrects them. Both reviews used earlier material from the project. Neither was blind or conducted by a human expert. Both preceded changes to the manuscript and the addition of Lean modules. The checks of the Lean files of the present package are recorded in `verification/`. They were run by Claude, which also prepared the package.

**Subsequent review.** Codex reviewed the assembled draft, which included the additional Lean modules. This review had access to earlier material. It found errors about the behaviour of the inheritance probabilities when a stake vanishes, and a missing hypothesis in the description of a formal result. GPT prepared revisions to the text and theorem guide. Claude typeset the first set of changes. Codex then applied the reviewer’s additional wording corrections to the paper and the theorem guide and typeset the revised paper. These clarify the limiting probability for a small opponent, label restrictions, the role of zero-probability outcomes, integrability and the hypotheses of the formal results. These were corrections to the explanations. The Lean proofs and game definitions were unchanged. The original logs are preserved.

**Reproduction.** Codex wrote the [independent verification summary](INDEPENDENT_REVIEW.md) and prepared the release files. Codex rebuilt the 162 project modules using a direct build and Lake, and checked the axiom dependencies of 91 named results. It also found that an optional comparison utility counted all skipped auxiliary names as compared. The utility now reports the skipped and visited counts separately. See the comparison section of the verification results for the scope of the historical logs. The five main test procedures were unchanged.

**Checks within one system.** Different sessions of Claude compared the parts of this package with each other. Author and checker are then the same system, so this is not an independent review.

**Corrections.** Errors in earlier versions were found in the reviews and by Claude. They led to corrected statements and to the narrower scope described in [LIMITATIONS.md](LIMITATIONS.md).

**Responsibility.** No AI system is listed as an author. The human researcher is responsible for decisions about the manuscript and its release.
