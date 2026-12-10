## Summary

- **Contribution type:** [x] Paper formalization (`formal-papers-<period>`) · [ ] `PaperLib` module / megatheorem discharge (`formal-papers`) · [ ] Tooling / docs
- **Source work:** C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211, DOI [10.4064/fm213-3-1](https://doi.org/10.4064/fm213-3-1), the published version.
- **Target package path:** `journals/martinez-ranero-wqo-aronszajn-lines-2011/`
  - 20 modules in `Papers/martinez_ranero_wqo_aronszajn_lines_2011/`, about 6.3k lines.
  - PaperLib is pinned at `b2c4f738f`, which includes the Laver/BQO library from google-deepmind/formal-papers#7.
- **Main theorems** (namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`, file `Main.lean`). Each has the binders `(hPFA : Forcing.ProperForcingAxiom.{u}) (hMin : MooreMinimality.{u}) (hUniv : MooreUniversality.{u}) (hDich : MooreDichotomy.{u})`:
  - `theorem_1_2`: `WellQuasiOrdered (fun A B : {L : LinOrd.{u} // Order.IsAronszajnLine L} ↦ Nonempty (A.1 ↪o B.1))`. This is [MR] Thm 1.2.
  - `theorem_4_8`: `Descriptive.IsBetterQuasiOrder` of the same relation. This is [MR] Thm 4.8.
  - Variants: `theorem_1_2_seq` (sequence form), and `theorem_1_2_literal` / `theorem_4_8_literal` for [MR]'s literal class from §1, which also contains countable orders.
- **Other numbered results:** `theorem_1_3`, `theorem_1_4`, `fact_3_10`, `fact_3_11`, `theorem_3_12`, `lemma_4_7`, `theorem_4_5`. The mapping to [MR] items is the README's "Formalized Results" table.
- **Proved in ZFC inside the package:** a Countryman line exists. The proof follows Todorčević: build a coherent finite-to-one sequence on `ω₁` by well-founded recursion, order the lines lexicographically, and show by a finite-signature argument that the square is a countable union of chains (`CountrymanExistence.lean`). From this, `C ×ₗ ℚ` is a dense Countryman line.

## Explicit hypotheses (please review)

Three cited results of J. T. Moore are explicit `Prop` hypotheses, in `Hypotheses.lean`. Each is a `def` whose body is exactly the cited statement, including its forcing-axiom antecedent:

| Hypothesis | Statement | Source |
| :--- | :--- | :--- |
| `MooreMinimality` | `MA(ℵ₁)` ⇒ every Countryman line embeds into each of its uncountable suborders | Moore, Michigan Math. J. 55 (2007), Thm 1.6; [MR] Fact 3.10 |
| `MooreUniversality` | `PFA` ⇒ every Aronszajn line embeds into `η_C`, for every Countryman `C` | Moore, Math. Res. Lett. 16 (2009), Thm 1.2; [MR] Thm 1.4 |
| `MooreDichotomy` | `PFA` ⇒ every Aronszajn line is bi-embeddable with `η_C` or contains a nonempty interval bi-embeddable with `C` or `C*` | Moore 2009, Prop. 6.1; [MR] Thm 3.12 |

Why they are hypotheses:
- **`MooreDichotomy`.** Moore states Prop. 6.1 in his concluding remarks with no proof, and the printed version says "C" where `η_C` is meant (`η_C` itself is a counterexample to the literal wording). It therefore must be an explicit hypothesis under the repository rules.
- **The other two** are published theorems. Under the rules they could only be `megatheorem`s, which must live in `PaperLib`. They were proposed there in google-deepmind/formal-papers#50, which was closed as out of scope with the advice to formalize the paper together with its prerequisites in a paper package. The prerequisites provable in reasonable size, namely the ZFC theory of Aronszajn and Countryman lines, `η_C`, and the existence of a Countryman line, are proved here. The two deep forcing arguments are carried as hypotheses.
- **If maintainers prefer another treatment** for these two, for example `PaperLib` megatheorems after all, I'm happy to change it.

## Licensing & Attribution

- [x] All committed Lean / docs code is contributed under **Apache-2.0** and I have signed the [Google CLA](https://cla.developers.google.com/).
- [x] Any AI tools used are **not** listed as commit authors or `Co-Authored-By:` co-authors, and the origins of submitted material are accurately represented. The Lean code was written with an AI coding assistant under my direction; this is recorded in `formalization.yaml` `automation`. It is adapted from my repository [aronszajn-lines-lean](https://github.com/FarzanAhmedHossain/aronszajn-lines-lean) (Apache-2.0).
- [x] Source license verified permissive. IMPAN's article page states "Free download under CC-BY license" without giving a version; recorded as `CC-BY-4.0`, and the README notes this.
- [x] For `CC-BY` works: attribution is in `README.md` `## Source & Attribution` and in every `.lean` header.
- [x] **No raw manuscript / paper source files committed** (`.source/` is gitignored and absent from the diff).

## Verification Checklist

- [x] `lake build` of all 20 modules is clean: zero `sorry`, zero warnings (`warningAsError = true`).
- [x] `lake exe runLinter --no-build` ("Linting passed") and `lake exe module-system` pass on all modules.
- [x] `lake exe axioms --root Papers`: `audited 694 declaration(s) in [Papers]; all within foundational axioms [propext, Classical.choice, Quot.sound] + 0 valid PaperLib megatheorem(s)`. `status.axioms` is omitted from `formalization.yaml` (stamped at release).
- [x] For work PRs:
  - `formalization_yaml.py validate` reports OK.
  - `pre_commit.py --audit-package --fast` passed (8 checks).
  - `fix_lean_lint.py --check` and `check_source_options.py` are clean.
  - These were run locally against PaperLib built from a hub checkout. This package's own standalone CI build has not been run locally.
- [x] Statement fidelity and non-vacuity, reviewed against the paper:
  - Witnesses: `nonempty_aronszajnLine`, `exists_incomparable_aronszajnLines`, `denseCountrymanLine_binders`, `isLiteralA_denseCountrymanLine`, and others.
  - PFA and the three hypotheses cannot be witnessed in ZFC.

## Formalization Notes / Caveats

The README's `## Formalization Notes` records every reading and repair. The main ones:
- **Def 4.4.** The hierarchy is repaired to `Lvl`; level 0 is "⪯ C or ⪯ C*", and sums are taken up to ⪯. The literal `OrigLvl` is also formalized, with `origLvl_lvl`.
- **Lemma 4.7(3)** is proved in its strict form. [MR] labels Lemma 4.7 `MA(ℵ₁)`; for the repaired hierarchy, MA(ℵ₁) plus `MooreMinimality` suffice. For the literal Def 4.4 at α = 0, "every Countryman line is ≡ C or C*" is consistently false under MA(ℵ₁) alone (Moore–Todorčević 2026; Polymeris 2026) and follows under PFA.
- **Thm 4.5** is proved by a single condensation instead of the transfinite one.
- **Uncountability.** Aronszajn lines are uncountable in the main statements, with literal-class versions as well.
- **bqo definition.** PaperLib's open-fibre definition is used; equivalence with [MR]'s Ellentuck-Borel definition is not formalized.
- **Fact 3.9** is not needed.
