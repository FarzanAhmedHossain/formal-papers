/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.Basic
public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.Target

import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.PisotNativeBridge
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.GeneralConjecture
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.FullConjecture

/-!
# Pure Discrete Spectrum for Irreducible Pisot Substitutions

Proves the Pisot Substitution Conjecture
(`SymbolicDynamics.Substitution.PisotSubstitutionConjecture`) for every finite discrete alphabet
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with the real
suspension flow theorem for every positive left Perron tile length vector (following Chunqing Liu
and Chuyu Liu, *Pure discrete spectrum for irreducible Pisot substitutions*, 2026).

## Main declarations

* `PaperLib.SymbolicDynamics.Substitution.pisotSubstitutionConjecture`:
  every finite irreducible Pisot substitution has pure discrete spectrum.
* `PaperLib.SymbolicDynamics.Substitution.pisotSubstitutionConjectureFor`:
  universe-polymorphic version over any finite discrete alphabet `α`.
* `PaperLib.SymbolicDynamics.Substitution.hasPureDiscreteSpectrum_of_isIrreduciblePisot`:
  direct application to an irreducible Pisot substitution `φ : α → List α`.
* `PaperLib.SymbolicDynamics.Substitution.pisotSubstitution_shift_and_suspension`:
  nonemptiness, symbolic pure discrete spectrum, and real suspension flow pure discrete spectrum
  for every positive left Perron tile length vector.
-/

public section

open _root_.SymbolicDynamics.Substitution
open PaperLib.Pisot.Native
open PaperLib.Pisot.Bridge

namespace PaperLib.SymbolicDynamics.Substitution

/-- **Pisot Substitution Conjecture**: every finite irreducible Pisot substitution has pure
discrete spectrum (unique shift-invariant probability measure with dense complex `L²` Koopman
eigenfunctions). -/
theorem pisotSubstitutionConjecture :
    _root_.SymbolicDynamics.Substitution.PisotSubstitutionConjecture :=
  paperlib_of_native_nontrivial native_irreducible_pisot_nontrivial

/-- **Pisot Substitution Conjecture on any finite discrete alphabet**: every irreducible Pisot
substitution on a finite discrete alphabet `α` in any universe has pure discrete spectrum. -/
theorem pisotSubstitutionConjectureFor
    {α : Type*} [Fintype α] [DecidableEq α] [TopologicalSpace α] [DiscreteTopology α] :
    PisotSubstitutionConjectureFor α :=
  pisotSubstitutionConjecture_iff_forall_fintype.mp pisotSubstitutionConjecture α

/-- Direct form of the Pisot Substitution Conjecture: any irreducible Pisot substitution
`φ : α → List α` over a finite discrete alphabet has pure discrete spectrum. -/
theorem hasPureDiscreteSpectrum_of_isIrreduciblePisot
    {α : Type*} [Fintype α] [DecidableEq α] [TopologicalSpace α] [DiscreteTopology α]
    {φ : α → List α} (hφ : _root_.SymbolicDynamics.Substitution.IsIrreduciblePisot φ) :
    HasPureDiscreteSpectrum φ :=
  pisotSubstitutionConjectureFor φ hφ

/-- **Two-sided shift and real suspension flow for irreducible Pisot substitutions**: for every
irreducible Pisot substitution on a finite nonempty alphabet, the two-sided subshift is nonempty
and has pure discrete spectrum, and at the Pisot eigenvalue `β` every positive left Perron tile
length vector yields a real suspension flow with pure discrete spectrum. -/
theorem pisotSubstitution_shift_and_suspension {n : ℕ} (hn : 0 < n) (s : Fin n → List (Fin n))
    (hs : _root_.SymbolicDynamics.Substitution.IsIrreduciblePisot s) :
    let _ : AlphabetSize n := ⟨hn⟩
    Nonempty (Subshift s) ∧ HasPureDiscreteSpectrum s ∧
      ∃ β : ℝ,
        PaperLib.Pisot.Native.IsIrreduciblePisot s β ∧
        (∃ ℓ, IsPerronLength s β ℓ) ∧
        ∀ ℓ, IsPerronLength s β ℓ → TilingPurePoint s ℓ := by
  let _ : AlphabetSize n := ⟨hn⟩
  obtain ⟨β, hβ⟩ := native_pisot_data hs
  have hprim := native_primitive hs
  obtain ⟨hshift, hlength, hflow⟩ := native_irreducible_pisot s β hprim hβ
  refine ⟨?_, paperlib_of_native_symbolic s hshift, β, hβ, hlength, hflow⟩
  obtain ⟨μ, hμ, _⟩ := hshift
  exact @MeasureTheory.nonempty_of_isProbabilityMeasure _ _ μ hμ.1

end PaperLib.SymbolicDynamics.Substitution
