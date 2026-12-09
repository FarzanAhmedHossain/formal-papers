/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import PaperLib.Order.LinearOrder.Aronszajn.MooreLine
public import PaperLib.SetTheory.IteratedProperForcing.ProperForcingAxiom
import PaperLib.Meta.Megatheorem

/-!
# Moore's universal Aronszajn line under PFA

For a Countryman line `C`, Moore's line `η_C` (`PaperLib.Order.MooreEta C`) is the set of
eventually-zero sequences in `(C* + 1 + C)^ω`, ordered lexicographically; it is an Aronszajn line
in ZFC (`PaperLib.Order.IsCountryman.isAronszajnLine_mooreEta`). Moore proved that under the
Proper Forcing Axiom every Aronszajn line embeds into `η_C`. This module states that theorem as a
canonical `megatheorem` and derives that `η_C` is the greatest Aronszajn line up to
bi-embeddability, independently of the choice of `C`.

Universe convention: `Forcing.ProperForcingAxiom.{u}` quantifies over proper posets in `Type u`;
every forcing used in the proof for lines in `Type u` of size `ℵ₁` lies in `Type u`.

## Main declarations

- `PaperLib.Order.moore_nonempty_orderEmbedding_mooreEta`: canonical `megatheorem`, under PFA
  every Aronszajn line embeds into `η_C`.
- `PaperLib.Order.MooreEta.equi_of_orderEmbedding`,
  `PaperLib.Order.MooreEta.equi_of_isCountryman`: `@[megatheorem_corollary]` consequences:
  under PFA an Aronszajn line containing a copy of `η_C` is bi-embeddable with `η_C`, and
  `η_C ≡ η_{C'}` for any two Countryman lines `C`, `C'`.

## References

- J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), no. 1, 121–131,
  Theorem 1.2, DOI: 10.4310/MRL.2009.v16.n1.a12.

## Tags

Aronszajn line, Countryman line, universal linear order, proper forcing axiom, megatheorem
-/

public section

universe u

namespace PaperLib.Order

open Laver

/-- **Moore's universality theorem** (PFA): for every Countryman line `C`, every Aronszajn line
embeds into `η_C`.

J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131, Theorem 1.2
("(PFA) Every Aronszajn line is isomorphic to a suborder of `η_C`", for a fixed Countryman line
`C`). Here PFA is `Forcing.ProperForcingAxiom.{u}` and `C`, `A : Type u`. -/
megatheorem moore_nonempty_orderEmbedding_mooreEta (hpfa : Forcing.ProperForcingAxiom.{u})
    {C : Type u} [LinearOrder C] (hC : IsCountryman C)
    {A : Type u} [LinearOrder A] (hA : _root_.Order.IsAronszajnLine A) :
    Nonempty (A ↪o MooreEta C)

namespace MooreEta

variable {C : Type u} [LinearOrder C]

/-- Under PFA, an Aronszajn line into which `η_C` embeds is bi-embeddable with `η_C`. -/
@[megatheorem_corollary]
theorem equi_of_orderEmbedding (hpfa : Forcing.ProperForcingAxiom.{u}) (hC : IsCountryman C)
    {A : Type u} [LinearOrder A] (hA : _root_.Order.IsAronszajnLine A)
    (h : Nonempty (MooreEta C ↪o A)) : Equi A (MooreEta C) :=
  ⟨moore_nonempty_orderEmbedding_mooreEta hpfa hC hA, h⟩

/-- Under PFA, `η_C` does not depend on the Countryman line `C` up to bi-embeddability. -/
@[megatheorem_corollary]
theorem equi_of_isCountryman (hpfa : Forcing.ProperForcingAxiom.{u}) (hC : IsCountryman C)
    {C' : Type u} [LinearOrder C'] (hC' : IsCountryman C') : Equi (MooreEta C) (MooreEta C') :=
  ⟨moore_nonempty_orderEmbedding_mooreEta hpfa hC' hC.isAronszajnLine_mooreEta,
    moore_nonempty_orderEmbedding_mooreEta hpfa hC hC'.isAronszajnLine_mooreEta⟩

end MooreEta

end PaperLib.Order
