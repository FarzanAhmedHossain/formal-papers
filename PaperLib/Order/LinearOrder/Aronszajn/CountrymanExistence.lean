/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import PaperLib.Order.LinearOrder.Aronszajn.Countryman
import Mathlib.Order.Prod.Lex.Basic
import PaperLib.Meta.Megatheorem

/-!
# Existence of Countryman lines

Shelah proved in ZFC that Countryman lines exist, answering a question of Countryman; Todorčević
later gave a canonical construction via walks on ordinals (the lexicographically ordered
coherent finite-to-one tree `T(ρ₁)`). This module states that theorem as a canonical
`megatheorem` and derives existence of dense Countryman lines and of Aronszajn lines from it.

Universe convention: the statement is made for linear orders in `Type u`; since a Countryman
line of size `ℵ₁` exists in `Type 0` and `ULift` preserves the property, it holds in every
universe.

## Main declarations

- `PaperLib.Order.shelah_exists_isCountryman`: canonical `megatheorem`, there is a Countryman
  line.
- `PaperLib.Order.exists_isCountryman_denselyOrdered`,
  `PaperLib.Order.exists_isAronszajnLine`: `@[megatheorem_corollary]` consequences: there is a
  densely ordered Countryman line, and there is an Aronszajn line.

## References

- S. Shelah, *Decomposing uncountable squares to countably many chains*, J. Combin. Theory
  Ser. A 21 (1976), no. 1, 110–114, DOI: 10.1016/0097-3165(76)90053-4.
- S. Todorčević, *Partitioning pairs of countable ordinals*, Acta Math. 159 (1987), 261–294,
  DOI: 10.1007/BF02392561.

## Tags

Countryman line, Aronszajn line, megatheorem
-/

public section

universe u

namespace PaperLib.Order

/-- **Shelah's theorem** (ZFC): there is a Countryman line, i.e. an uncountable linear order
whose square, with the coordinatewise order, is a countable union of chains.

S. Shelah, *Decomposing uncountable squares to countably many chains*, J. Combin. Theory Ser. A
21 (1976), 110–114; a canonical construction is the lexicographically ordered tree `T(ρ₁)` of
S. Todorčević, *Partitioning pairs of countable ordinals*, Acta Math. 159 (1987), 261–294.
The statement holds in every universe (lift a Countryman line of size `ℵ₁` with `ULift`). -/
megatheorem shelah_exists_isCountryman : ∃ (C : Type u) (_ : LinearOrder C), IsCountryman C

/-- There is a **densely ordered Countryman line**: `C ×ₗ ℚ` for any Countryman line `C`. -/
@[megatheorem_corollary]
theorem exists_isCountryman_denselyOrdered :
    ∃ (C : Type u) (_ : LinearOrder C), IsCountryman C ∧ DenselyOrdered C := by
  obtain ⟨C, _, hC⟩ := shelah_exists_isCountryman.{u}
  exact ⟨C ×ₗ ℚ, inferInstance, hC.lexProd_rat, inferInstance⟩

/-- There is an **Aronszajn line**: every Countryman line is one. -/
@[megatheorem_corollary]
theorem exists_isAronszajnLine :
    ∃ (A : Type u) (_ : LinearOrder A), _root_.Order.IsAronszajnLine A := by
  obtain ⟨C, _, hC⟩ := shelah_exists_isCountryman.{u}
  exact ⟨C, inferInstance, hC.isAronszajnLine⟩

end PaperLib.Order
