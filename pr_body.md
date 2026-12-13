## Summary

- **Contribution type:** [x] Paper formalization (`formal-papers-<period>`) · [ ] `PaperLib` module / megatheorem discharge (`formal-papers`) · [ ] Tooling / docs
- **Source work:** C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211, DOI [10.4064/fm213-3-1](https://doi.org/10.4064/fm213-3-1), the published version.
- **Target package path:** `journals/martinez-ranero-wqo-aronszajn-lines-2011/`
  - 152 modules in `Papers/martinez_ranero_wqo_aronszajn_lines_2011/`, about 38.7k lines:
    - 22 top-level modules (the paper itself);
    - 126 modules in `Univ/` (Moore's results that the paper cites, now proved);
    - 4 modules in `CRank/` ([MR] Definition 4.2 and Theorem 4.3).
  - PaperLib is pinned at `49b5d41e2`. It was at `b2c4f738f`, which is an ancestor of the new pin; PaperLib is unchanged between `49b5d41e2` and current `main`. `Univ/` needs the newer PaperLib modules.
- **Main theorems** (namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`, file `Main.lean`). Each assumes only `(hPFA : Forcing.ProperForcingAxiom.{u})`:
  - `theorem_1_2`: `WellQuasiOrdered (fun A B : {L : LinOrd.{u} // Order.IsAronszajnLine L} ↦ Nonempty (A.1 ↪o B.1))`. This is [MR] Thm 1.2.
  - `theorem_4_8`: `Descriptive.IsBetterQuasiOrder` of the same relation. This is [MR] Thm 4.8.
  - Variants: `theorem_1_2_seq` (sequence form), and `theorem_1_2_literal` / `theorem_4_8_literal` for [MR]'s literal class from §1, which also contains countable orders.
- **Other numbered results:**
  - Under PFA: `theorem_1_3`, `theorem_1_4`, `theorem_3_12`, `theorem_4_5`.
  - Under `MA(ℵ₁)`: `fact_3_10`, `fact_3_11`, `lemma_4_7`.
  - In ZFC: the C-rank, `CRank.condRel`, `CRank.c`, `CRank.theorem_4_3`, `CRank.cRank` and `CRank.cRank_lt_omega2_of_isFragmented`.
  - The mapping to [MR] items is the README's "Formalized Results" table.

## No conditional hypotheses

Previously, three cited results of J. T. Moore were explicit `Prop` hypotheses (`hMin`, `hUniv`, `hDich`). They are now **proved in the package**, and no theorem takes any of them as a hypothesis. The only set-theoretic hypotheses left are the two forcing axioms, PFA and `MA(ℵ₁)`, which appear as antecedents where [MR] assumes them (README `## Conditional Hypotheses`).

| Statement (`MooreStatements.lean`) | Content | Source | Proved by |
| :--- | :--- | :--- | :--- |
| `MooreMinimality` | `MA(ℵ₁)` ⇒ every Countryman line embeds into each of its uncountable suborders | Moore, Michigan Math. J. 55 (2007), Thm 1.6; Todorčević, *Walks*; [MR] Fact 3.10 | `mooreMinimality` (`Facts.lean`, from `Univ/Minimality/`) |
| `MooreUniversality` | `PFA` ⇒ every Aronszajn line embeds into `η_C`, for every Countryman `C` | Moore, Math. Res. Lett. 16 (2009), Thm 1.2; [MR] Thm 1.4 | `mooreUniversality` (`Moore.lean`, from `Univ/Main.lean`) |
| `MooreDichotomy` | `PFA` ⇒ every Aronszajn line is bi-embeddable with `η_C` or contains a nonempty interval bi-embeddable with `C` or `C*` | Moore 2009, Prop. 6.1 (stated without proof); [MR] Thm 3.12 | `mooreDichotomy` (`Moore.lean`, from `Univ/Dichotomy/`) |

The three statements are kept as `def`s because their bodies are exactly the cited statements, including the forcing-axiom antecedent. They now serve as statements of proved theorems, not as hypotheses. `Hypotheses.lean` was renamed `MooreStatements.lean`, and its conditional consequences moved to `Facts.lean` (MA) and `Moore.lean` (PFA), where they no longer take a Moore binder.

What `Univ/` proves (README section "The Moore development"):
- **Minimality** of Countryman lines under `MA(ℵ₁)`, along Moore 2009 §3. This includes Moore's Fact 2.3 (every Aronszajn line has an ℵ₁-dense non-stationary suborder), which Moore states without proof.
- **Moore's basis theorem** restricted to Aronszajn lines (`Univ.BasisN.basisN`), following the proof in Moore, Ann. of Math. 163 (2006), §5. BPFA and elementary submodels are replaced by PFA and hull models over `ZFSet`.
- **Universality** (`Univ.mooreUniversality`), formalizing the proof of Moore 2009 Thm 1.2. Its inputs:
  - the property `ϕ(F)` from PFA (`Univ.phiPFA`), re-proved along König–Larson–Moore–Veličković and set mapping reflection;
  - `Univ.embedOfH`, the step towards which Moore 2009 §3 is directed, proved by a different route: one application of PFA to a single poset of finite maps with finite side conditions.
- **The dichotomy** (`Univ.mooreDichotomy`). Moore states it without proof, so this is a **new proof**; to our knowledge no proof has appeared in print, and this one has not been published or refereed as a paper proof. It is outlined in the README.
  - If every uncountable interval of `A` contains both `C` and `C*`, a fusion along `C* + 1 + C` embeds `η_C` into `A`. This step uses only `MA(ℵ₁)`, through [MR] Fact 3.11.
  - Otherwise some uncountable interval is bi-embeddable with `C` or with `C*`, by the basis theorem, `embedOfH` and an ℵ₁-dense non-stationary subset of `C`.

## Response to the review of 2026-12-11

All 20 inline threads and items 2–3 of the PR-wide comment are addressed. Each thread has a reply stating what changed. Briefly:

- **C-rank** ([MR] Def 4.2 / Thm 4.3) is formalized in `CRank/` and listed in `status.main_results` and the README table.
  - The definitions apply to every linear order, and Theorem 4.3 is proved from `#A ≤ ℵ₁`, so the countable-partition gap does not affect them.
  - [MR]'s side claim that a condensation of an A-line is an A-line is not formalized (README note 15).
  - `theorem_4_5` keeps its single-condensation proof, since its statement does not mention the C-rank.
- **Moore hypotheses:** the faithfulness threads (minimality, universality, dichotomy, the headline binders, `lemma_4_7`, `theorem_4_5`, `Setup.lean`) and the PB2 projections are resolved by the proofs above. `theorem_1_4`, `theorem_3_12` and `fact_3_10` are now genuine theorems.
- **PB4:** `IsAleph1Dense` now has ZFC witnesses in `Witnesses.lean`:
  - `MooreEta.isAleph1Dense`;
  - `exists_isCountryman_isAleph1Dense`, an ℵ₁-dense Countryman line, as [MR] fixes.
- **Documentation:**
  - a new top-level `## Conditional Hypotheses` section in the README;
  - the Laver namespace corrected in README note 20 and the `formalization.yaml` note;
  - the `C*` branch added to Note 1 and to the `MooreDichotomy` docstring.
- **Imports:**
  - proof-only public imports made private in `LevelBQO`, `Thm45`, `Theorem48`, `LvlALine` and `Hierarchy`;
  - `Mathlib.Order.Category.LinOrd` removed from `SumTools`.
- **CC-BY headers:** every `.lean` file now states "Original paper copyright (c) Instytut Matematyczny PAN, 2011" and "no endorsement by the original author or copyright holder is implied". The `Univ/` headers add that those modules prove results [MR] cites from Moore and Todorčević and are not adapted from [MR].
- **`status.axioms`** stays omitted from `formalization.yaml`, as requested in the review of 2026-12-09. The local `pre_commit.py` parity check stamps it; if maintainers want the stamped list committed after all, I can add it back.

## Licensing & Attribution

- [x] All committed Lean / docs code is contributed under **Apache-2.0** and I have signed the [Google CLA](https://cla.developers.google.com/).
- [x] AI tools are **not** listed as commit authors or `Co-Authored-By:` co-authors, and the origins of the submitted material are accurately represented.
  - The Lean code was written with an AI coding assistant under my direction; this is recorded in `formalization.yaml` `automation`.
  - The code is adapted from my repository [aronszajn-lines-lean](https://github.com/FarzanAhmedHossain/aronszajn-lines-lean) (Apache-2.0), including its `MooreUniversality` subproject for `Univ/` and `CRank/`.
- [x] Source license verified permissive. IMPAN's article page states "Free download under CC-BY license" without giving a version; this is recorded as `CC-BY-4.0`, and the README notes this.
- [x] For `CC-BY` works: attribution is in `README.md` `## Source & Attribution` and in every `.lean` header.
- [x] **No raw manuscript / paper source files committed** (`.source/` is gitignored and absent from the diff).

## Verification Checklist

These were run locally on the head commit, using the CI scripts from current `google-deepmind/formal-papers` `main`. Dependencies are the pinned revisions; PaperLib was built from a hub checkout at `49b5d41e2`.

- [x] `period_ci.py check-static` passes: `formalization_yaml.py validate`, `check_source_options.py` and `fix_lean_lint.py --check`.
- [x] `lake build`: all 152 modules build cleanly, with zero `sorry` and zero warnings (`warningAsError = true`). There is no `set_option` in the sources.
- [x] `lake exe runLinter --no-build Papers.martinez_ranero_wqo_aronszajn_lines_2011`: "Linting passed".
- [x] `lake exe module-system`: all 152 modules opt into the module system.
- [x] `lake exe axioms --root Papers`: no duplicate declarations; `audited 4282 declaration(s) in [Papers]; all within foundational axioms [propext, Classical.choice, Quot.sound] + 0 valid PaperLib megatheorem(s)`.
- [x] `pre_commit.py --audit-package`: passed, with a clean import DAG. `doctor.py check-pr`: forbidden-files and scope checks pass.
- [x] `#print axioms` of the five headline theorems, `theorem_4_5`, `lemma_4_7`, `theorem_1_3`, `theorem_1_4`, `theorem_3_12`, `fact_3_10`, `fact_3_11`, `mooreMinimality`, `mooreUniversality`, `mooreDichotomy` and the C-rank theorems gives only `propext`, `Classical.choice` and `Quot.sound`.
- [x] Statement fidelity: compared with the previous head (`7d2e847`), the statements of the numbered results and the headline theorems differ only by the removed `hMin` / `hUniv` / `hDich` binders.
  - Non-vacuity witnesses: `nonempty_aronszajnLine`, `exists_incomparable_aronszajnLines`, `denseCountrymanLine_binders`, `isLiteralA_denseCountrymanLine`, `MooreEta.isAleph1Dense`, `exists_isCountryman_isAleph1Dense`, and others.
  - PFA and `MA(ℵ₁)` cannot be witnessed in ZFC.

## Formalization Notes / Caveats

The README's `## Formalization Notes` records every reading and repair. The main ones:
- **Def 4.4.** The hierarchy is repaired to `Lvl`: level 0 is "⪯ C or ⪯ C*", and sums are taken up to ⪯. The literal `OrigLvl` is also formalized, with `origLvl_lvl`.
- **Lemma 4.7(3)** is proved in its strict form, under `MA(ℵ₁)` for the repaired hierarchy. For the literal Def 4.4 at α = 0, see the README; that remark rests on recent preprints.
- **Thm 4.5** is proved by a single condensation. The transfinite condensation of Def 4.2 / Thm 4.3 is formalized separately in `CRank/`.
- **Uncountability.** The main statements take Aronszajn lines to be uncountable; versions for the literal class are included too.
- **bqo definition.** PaperLib's open-fiber definition is used. Its equivalence with [MR]'s Ellentuck-Borel definition is not formalized.
- **Fact 3.9** is not needed.
- **Labels in `Univ/` docstrings** refer to the proof notes from which the formalization was planned. They are explained in the README; every Lean statement can be read on its own.
