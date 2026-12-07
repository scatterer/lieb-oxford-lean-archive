import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Statement of the Three-Dimensional Lieb–Oxford Inequality

Defines three-dimensional Euclidean space `R3`, the direct (Hartree) Coulomb energy,
admissible `N`-body probability distributions with one-body density `ρ`, the indirect
(exchange-correlation) Coulomb energy, and the Lieb–Oxford upper bound predicate.
-/

open MeasureTheory

namespace LiebOxford

/-- Three-dimensional Euclidean space `ℝ³` equipped with the standard inner product and norm. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Direct (Hartree) Coulomb self-energy `(1/2) ∬ ρ(x) ρ(y) |x - y|⁻¹ dx dy` of a charge density
`ρ : ℝ³ → ℝ`. -/
noncomputable def DirectCoulomb (ρ : R3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x : R3, ∫ y : R3, ρ x * ρ y * ‖x - y‖⁻¹

/-- An admissible `N`-particle probability distribution `P` on `(ℝ³)^N` with one-body density
`ρ ∈ L¹(ℝ³) ∩ L^{4/3}(ℝ³)`: `ρ ≥ 0`, particles are `P`-a.s. pairwise distinct with integrable
pairwise Coulomb repulsion, and `P` has marginal sum `ρ`. -/
structure NBodyState (N : ℕ) (P : Measure (Fin N → R3)) (ρ : R3 → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  rho_nonneg : ∀ x, 0 ≤ ρ x
  rho_integrable : Integrable ρ volume
  rho_l43_integrable : Integrable (fun x => ρ x ^ (4 / 3 : ℝ)) volume
  pair_ne_ae : ∀ i j : Fin N, i ≠ j → ∀ᵐ X ∂P, X i ≠ X j
  coulomb_integrable :
    Integrable (fun X : Fin N → R3 => ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) P
  marginal_sum : ∀ f : R3 → ℝ, Integrable (fun x => ρ x * f x) volume →
    (∫ X, (∑ i : Fin N, f (X i)) ∂P) = ∫ x, ρ x * f x

/-- Indirect (exchange-correlation) Coulomb energy of an `N`-body state `(P, ρ)`, defined as the
expected pairwise Coulomb repulsion minus the direct Coulomb energy `DirectCoulomb ρ`. -/
noncomputable def IndirectCoulomb {N : ℕ} (P : Measure (Fin N → R3)) (ρ : R3 → ℝ) : ℝ :=
  (∫ X : Fin N → R3, (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) ∂P) - DirectCoulomb ρ

/-- Upper bound `C` on the three-dimensional Lieb–Oxford constant: for every `N`-body state `(P, ρ)`,
`-C ∫ ρ(x)^{4/3} dx ≤ IndirectCoulomb P ρ`. -/
def LiebOxfordUpperBound (C : ℝ) : Prop :=
  ∀ (N : ℕ) (ρ : R3 → ℝ) (P : Measure (Fin N → R3)),
    NBodyState N P ρ → -C * (∫ x : R3, ρ x ^ (4 / 3 : ℝ)) ≤ IndirectCoulomb P ρ

end LiebOxford
