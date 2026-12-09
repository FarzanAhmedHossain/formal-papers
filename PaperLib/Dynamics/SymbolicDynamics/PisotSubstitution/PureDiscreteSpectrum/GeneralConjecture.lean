/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.Target

import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.Conjecture
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativePerronExistence
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeIndependent
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeFiniteComparison

public section

/-! The irreducible Pisot theorem for every finite alphabet of size at least two.
All geometric, spectral and higher-rank algebraic hypotheses are discharged.
The unary endpoint is handled separately before forming the full target. -/

noncomputable section
namespace PaperLib.Pisot.Native

theorem native_irreducible_pisot_nontrivial : NativeNontrivialPisotConjecture := by
  apply native_nontrivial_pisot_of_cycle_comparison
  intro alphabetCard hAlphabet hTwo σ β hp hP
  obtain ⟨ℓ,hℓ⟩ := exists_native_perron_length σ β hp hP
  intro C D hne hC hD
  have hsize : Fintype.card Letter - 1 + 1 = Fintype.card Letter := by
    have hcard : 0 < Fintype.card Letter := Fintype.card_pos
    omega
  exact native_cycle_comparison_from_finite_independence σ β ℓ hP hℓ
    (Fintype.card Letter - 1) hsize C D hC hD
    (native_initial_iterates_fraction_independent σ β ℓ hP hℓ C hne)


end PaperLib.Pisot.Native
