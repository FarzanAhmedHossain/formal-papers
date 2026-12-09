## Summary

- **Contribution type:** [ ] Paper formalization (`formal-papers-<period>`) · [x] `PaperLib` module / megatheorem discharge (`formal-papers`) · [ ] Tooling / docs
- **Source works (cited only; no source text used or committed):**
  - S. Shelah, *Decomposing uncountable squares to countably many chains*, J. Combin. Theory Ser. A 21 (1976), 110–114, DOI 10.1016/0097-3165(76)90053-4.
  - S. Todorčević, *Partitioning pairs of countable ordinals*, Acta Math. 159 (1987), 261–294, DOI 10.1007/BF02392561.
  - J. T. Moore, *ω₁ and −ω₁ may be the only minimal uncountable linear orders*, Michigan Math. J. 55 (2007), 437–457, DOI 10.1307/mmj/1187647002.
  - J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131, DOI 10.4310/MRL.2009.v16.n1.a12.
- **Target package path:** six new modules `PaperLib/Order/LinearOrder/Aronszajn/{Basic,Countryman,MooreLine,CountrymanExistence,CountrymanMinimal,UniversalLine}.lean` plus an extension of `PaperLib/Order/LinearOrder/Laver/Embeddability.lean`, each with its `annotations/PaperLib/...jsonl` twin.
- **What it adds** (all in `PaperLib.Order`). This is library infrastructure for a follow-up paper formalization of C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), in `formal-papers-2011`.
  - **ZFC facts about Aronszajn lines** over the existing carrier `Order.IsAronszajnLine`:
    - closure properties;
    - cardinality `ℵ₁`;
    - a universe-polymorphic characterisation.
  - **Countryman lines** (`IsCountryman`):
    - Countryman ⇒ Aronszajn;
    - closure under reversal and uncountable suborders;
    - `C` and `C*` are far;
    - the lexicographic square and `C ×ₗ ℚ` are Countryman;
    - negative witnesses `ℚ`, `ℝ`, `ω₁`.
  - **Moore's line `η_C`** (`MooreZeta`, `MooreEta`), the eventually-zero sequences in `(C* + 1 + C)^ω` with the lexicographic order:
    - `C` and `C*` embed into it;
    - it is an Aronszajn line for Countryman `C`;
    - monotonicity in `C`;
    - `η_C ≡ η_{C*}`.
  - **Bi-embeddability** `Laver.Equi`, with sum, σ-sum and lexicographic-product lemmas, added in `Laver/Embeddability.lean`.
  - **Three canonical megatheorems**, each a deep published theorem stated atomically with its exact citation:
    - `shelah_exists_isCountryman` (ZFC): there is a Countryman line (Shelah 1976; Todorčević 1987).
    - `moore_nonempty_orderEmbedding_of_isCountryman`: `Cardinal.MartinsAxiom ℵ₁` implies every Countryman line embeds into each of its uncountable suborders (Moore 2007, Thm 1.6: "MA(ℵ₁) implies that every Countryman line is minimal").
    - `moore_nonempty_orderEmbedding_mooreEta`: `Forcing.ProperForcingAxiom` implies every Aronszajn line embeds into `η_C`, for any Countryman `C` (Moore 2009, Thm 1.2).
  - **`@[megatheorem_corollary]` consequences:**
    - `exists_isCountryman_denselyOrdered`;
    - `exists_isAronszajnLine`;
    - `IsCountryman.equi_of_uncountable`;
    - `IsCountryman.equi_lexSquare`;
    - `MooreEta.equi_of_orderEmbedding`;
    - `MooreEta.equi_of_isCountryman` (`η_C` does not depend on `C`, up to bi-embeddability, under PFA).

## Licensing & Attribution

- [x] All committed Lean / docs code is contributed under **Apache-2.0** and I have signed the [Google CLA](https://cla.developers.google.com/).
- [x] Any AI tools used are **not** listed as commit authors or `Co-Authored-By:` co-authors, and the origins of submitted material are accurately represented. The Lean code was written with an AI coding assistant under my direction. Most of the ZFC material is ported from my repository [aronszajn-lines-lean](https://github.com/FarzanAhmedHossain/aronszajn-lines-lean) (Apache-2.0) to Lean v4.36.0, the module system and PaperLib conventions.
- [ ] Source license verified permissive … — not applicable: this is a `PaperLib` module (well-known theorems plus published citations); no source text is reproduced.
- [ ] For `CC-BY` / `CC0` works: … — not applicable.
- [x] **No raw manuscript / paper source files committed.**

## Verification Checklist

- [x] `lake build` of all touched modules compiles cleanly with zero `sorry`, zero `admit`, and zero warnings (`warningAsError = true`).
- [x] `lake exe runLinter --no-build` ("Linting passed") and `lake exe module-system` pass on all touched modules.
- [x] `lake exe axioms` audited: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, plus the three new `PaperLib` `megatheorem`s, each used only by its own module's tagged corollaries:
  - Axioms / megatheorems used:
    - `duplicate-declarations: … no duplicate declarations.`
    - `axioms: audited 142 declaration(s) in [7 modules]; all within foundational axioms [propext, Classical.choice, Quot.sound] + valid PaperLib megatheorem(s).`
    - `Basic`, `Countryman`, `MooreLine` and `Embeddability` use 0 megatheorems.
- [ ] For work PRs (`formal-papers-<period>`): not applicable.
- [x] For `PaperLib/` PRs (`formal-papers`):
  - `scripts/pre_commit.py --diff-base HEAD^1 --fast` passed (7 checks, including the import DAG and layer boundaries).
  - `scripts/reverse_cone_ci.py --diff-base HEAD^1 --execute`: all downstream `Laver` modules rebuild and pass the linter and axiom audit.
  - `scripts/check_annotations.py --require-authorities`: 0 errors.
  - `fix_lean_lint.py --check` is clean.
  - `search_paper_lib.py --check-file` and `--check-l2` report 0 FQN collisions and OK (canonical_hub).
- [x] Statement fidelity:
  - Headline statements use the existing carriers `Order.IsAronszajnLine`, `Forcing.ProperForcingAxiom` and `Cardinal.MartinsAxiom`.
  - Non-vacuity: `exists_isCountryman_denselyOrdered` and `exists_isAronszajnLine` (via the existence megatheorem), plus the negative witnesses `not_isCountryman_{rat,real,omega1}`.

## Formalization Notes / Caveats

- **First forcing-axiom megatheorems.** As far as I can tell, these are the first PaperLib megatheorems with a `ProperForcingAxiom` or `MartinsAxiom` hypothesis. Each docstring states the universe convention: the forcing axiom quantifies over posets in `Type u`, and the lines also live in `Type u`.
- **Deliberately not included.** Moore 2009 also states, as Prop. 6.1 in the concluding remarks, a PFA dichotomy: every Aronszajn line is bi-embeddable with `η_C` or contains an interval bi-embeddable with `C` or `C*`.
  - That statement has no published proof, and as printed it says "C" where `η_C` is meant.
  - It is therefore not stated here. The follow-up paper formalization will carry it as an explicit `Prop` hypothesis.
- **Megatheorem vs. proof.** Existence of Countryman lines and MA(ℵ₁)-minimality have textbook proofs (Todorčević, *Walks on Ordinals and Their Characteristics*, 2007). If maintainers prefer, I am happy to replace either megatheorem with a full proof in a follow-up.
- **Universe scope of the existence megatheorem.** `shelah_exists_isCountryman` is stated in an arbitrary universe; this holds because `ULift` preserves the property.
