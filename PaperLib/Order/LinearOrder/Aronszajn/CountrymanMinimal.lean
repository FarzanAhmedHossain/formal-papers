/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import PaperLib.Order.LinearOrder.Aronszajn.Countryman
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
import PaperLib.Meta.Megatheorem

/-!
# Minimality of Countryman lines under `MA(ℵ₁)`

An uncountable linear order is *minimal* if it embeds into each of its uncountable suborders.
Under Martin's Axiom at `ℵ₁`, every Countryman line is minimal (Moore, after Todorčević). This
module states that theorem as a canonical `megatheorem` and derives that a Countryman line is
bi-embeddable with each of its uncountable suborders and with its lexicographic square.

Universe convention: `Cardinal.MartinsAxiom (ℵ₁ : Cardinal.{u})` quantifies over ccc preorders
in `Type u`; every forcing used in the proof for a line in `Type u` of size `ℵ₁` lies in
`Type u`.

## Main declarations

- `PaperLib.Order.moore_nonempty_orderEmbedding_of_isCountryman`: canonical `megatheorem`,
  `MA(ℵ₁)` implies every Countryman line embeds into each of its uncountable suborders.
- `PaperLib.Order.IsCountryman.equi_of_uncountable`,
  `PaperLib.Order.IsCountryman.equi_lexSquare`: `@[megatheorem_corollary]` consequences.

## References

- J. T. Moore, *`ω₁` and `−ω₁` may be the only minimal uncountable linear orders*, Michigan
  Math. J. 55 (2007), no. 2, 437–457, Theorem 1.6, DOI: 10.1307/mmj/1187647002.
- S. Todorčević, *Walks on Ordinals and Their Characteristics*, Progress in Mathematics 263,
  Birkhäuser, Basel, 2007.

## Tags

Countryman line, minimal linear order, Martin's axiom, megatheorem
-/

public section

universe u

namespace PaperLib.Order

open Laver

/-- **Minimality of Countryman lines under `MA(ℵ₁)`**: assuming Martin's Axiom at `ℵ₁`, every
Countryman line `D` embeds into each of its uncountable suborders `S`.

J. T. Moore, *`ω₁` and `−ω₁` may be the only minimal uncountable linear orders*, Michigan Math.
J. 55 (2007), 437–457, Theorem 1.6 ("`MA(ℵ₁)` implies that every Countryman line is minimal");
see also S. Todorčević, *Walks on Ordinals and Their Characteristics* (2007). Here `MA(ℵ₁)` is
`Cardinal.MartinsAxiom` for ccc preorders in `Type u` and `D : Type u`. -/
megatheorem moore_nonempty_orderEmbedding_of_isCountryman
    (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    {D : Type u} [LinearOrder D] (hD : IsCountryman D) (S : Set D) (hS : Uncountable S) :
    Nonempty (D ↪o S)

namespace IsCountryman

variable {C : Type u} [LinearOrder C]

/-- Under `MA(ℵ₁)`, a Countryman line is bi-embeddable with each of its uncountable
suborders. -/
@[megatheorem_corollary]
theorem equi_of_uncountable (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (hC : IsCountryman C) (S : Set C) (hS : Uncountable S) : Equi C S :=
  ⟨moore_nonempty_orderEmbedding_of_isCountryman hma hC S hS, ⟨OrderEmbedding.subtype _⟩⟩

/-- Under `MA(ℵ₁)`, a Countryman line `C` is bi-embeddable with its lexicographic square
`C ×ₗ C`. -/
@[megatheorem_corollary]
theorem equi_lexSquare (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (hC : IsCountryman C) : Equi (C ×ₗ C) C := by
  have : Uncountable C := hC.uncountable
  obtain ⟨f⟩ : Emb C (C ×ₗ C) := emb_lex_left
  have hS : Uncountable (Set.range f) := f.orderIso.toEquiv.uncountable_iff.mp inferInstance
  obtain ⟨g⟩ := moore_nonempty_orderEmbedding_of_isCountryman hma hC.lexSquare _ hS
  exact ⟨⟨g.trans f.orderIso.symm.toOrderEmbedding⟩, ⟨f⟩⟩

end IsCountryman

end PaperLib.Order
