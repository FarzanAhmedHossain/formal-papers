## Summary

- **Contribution type:** [ ] Paper formalization (`formal-papers-<period>`) · [x] `PaperLib` module / megatheorem discharge (`formal-papers`) · [ ] Tooling / docs
- **Source work (if applicable):** R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111, DOI 10.2307/1970754 (cited as the published theorem only; no source text used or committed). Better-quasi-orders after C. St. J. A. Nash-Williams (1965).
- **Target package path:** `PaperLib/Order/WellQuasiOrder/BetterQuasiOrder/*.lean` (6 modules) and `PaperLib/Order/LinearOrder/Laver/**.lean` (18 modules), with 1-to-1 `annotations/PaperLib/...jsonl` twins.
- **Main theorems / declarations formalized** (all in `PaperLib.Order`, file `PaperLib/Order/LinearOrder/Laver/Theorem.lean`):
  - `isBetterQuasiOrder_labelled_sigmaScattered`: if `Q` is bqo (`Descriptive.IsBetterQuasiOrder (· ≤ ·)`), then `Q`-labelled σ-scattered linear orders are bqo under label-respecting embeddability (Laver 1971, Thm 1.1(a)).
  - `isBetterQuasiOrder_sigmaScattered_embedding`: σ-scattered linear orders (`PaperLib.Order.IsSigmaScattered`) are bqo under `Nonempty (A ↪o B)`.
  - `isBetterQuasiOrder_scattered_embedding`: the same for scattered orders (`PaperLib.Order.IsScattered`).
  - `fraisse_conjecture`, `wellQuasiOrdered_countable_embedding`: Fraïssé's conjecture. In every sequence of countable linear orders some `L i` embeds into a later `L j`.
  - Bridges:
    - `PaperLib.Order.BQO.isBQO_iff_isBetterBinaryRelation`, `isBQO_iff_isBetterQuasiOrder` and `betterQuasiOrderedLE_iff_isBetterQuasiOrder` connect the locally constant bqo notion to the existing `Descriptive` carriers.
    - `isBlock_iff_isFront` relates Nash-Williams blocks to the existing fronts.
    - `hs_iff_isHausdorffVD` relates the Hausdorff class used here to `IsHausdorffVD`.
  - Supporting results:
    - minimal bad arrays: `exists_minimal_bad`, without the countability assumption of `Descriptive.exists_minimal_isBadArrayOn`;
    - bqo of well-founded labelled trees: `WTree.bqo`;
    - `IsSigmaScattered.sigmaLex`.

## Licensing & Attribution

- [x] All committed Lean / docs code is contributed under **Apache-2.0** and I have signed (or will sign) the [Google CLA](https://cla.developers.google.com/).
- [x] Any AI tools used are **not** listed as commit authors or `Co-Authored-By:` co-authors, and the origins of submitted material are accurately represented. The Lean code was written with an AI coding assistant (Claude Code) under my direction. It was first developed in my repository [laver-fraisse-lean](https://github.com/FarzanAhmedHossain/laver-fraisse-lean) (Apache-2.0), then ported to Lean v4.36.0, the module system and PaperLib conventions.
- [ ] Source license verified permissive … — not applicable: this is a `PaperLib` module (two-form airgap: well-known theorem + published citation); no source text is reproduced.
- [ ] For `CC-BY` / `CC0` works: … — not applicable.
- [x] **No raw manuscript / paper source files committed** (`.source/` and `source/` are absent from `git status` and this PR diff).

## Verification Checklist

- [x] `lake build` of all 24 new modules compiles cleanly with zero `sorry`, zero `admit`, and zero warnings (`warningAsError = true`).
- [x] `lake exe runLinter --no-build` ("Linting passed") and `lake exe module-system` pass on all 24 touched modules.
- [x] `lake exe axioms` audited: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, plus any cited `PaperLib` `megatheorem`s disclosed below:
  - Axioms / megatheorems used: `duplicate-declarations: checked … no duplicate declarations.` / `axioms: audited 538 declaration(s) in [24 modules]; all within foundational axioms [propext, Classical.choice, Quot.sound] + 0 valid PaperLib megatheorem(s).`
- [ ] For work PRs (`formal-papers-<period>`): not applicable.
- [x] For `PaperLib/` PRs (`formal-papers`):
  - `scripts/pre_commit.py --lock-existing` passed (13 checks).
  - `scripts/check_annotations.py` on the 24 new JSONL files: 0 errors.
  - `scripts/fix_lean_lint.py --check` is clean.
  - `search_paper_lib.py --check-file` reports 0 FQN collisions.
- [x] Statement fidelity audited (non-vacuity witness `nonempty_sigmaScattered_linOrd`; headline theorems stated with existing PaperLib/Mathlib carriers, not internal surrogates).

## Formalization Notes / Caveats

- **Internal carriers.** Two internal carriers stay public because the proofs are written in them, and each has an iff bridge to the library carrier:
  - `PaperLib.Order.BQO.IsBQO` (locally constant maps on infinite subsets of ℕ, with the shift);
  - the labelled-order type `PaperLib.Order.Laver.QLO`.

  Their elementary API is derived from the `Descriptive` results rather than re-proved. This covers `wellQuasiOrdered`, `of_reflect`, the finite case, Higman via `IsBetterQuasiOrder.dominatedSubword`, and clopen Ramsey via Galvin–Prikry (`MeasurableSet.exists_infSubCube_subset_or_subset_compl`).
- **Theorem numbers.** The docstrings' references to Laver's theorem and corollary numbers (Thm 4.5–4.8, Cor 4.4, 4.9) follow the published paper. They have not been re-checked against the paywalled PDF in this port.
- **Reviewer guidance.** Happy to split this into smaller PRs (BQO toolkit first, then the Laver modules) if that is easier to review.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
