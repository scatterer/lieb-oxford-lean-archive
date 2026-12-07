import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Semicontinuity.Basic

/- Chair, 26 Nov 2026: this module imports the union of the Mathlib modules used by the solution tree
   (LO1486_*, LO_C0_*, VerificationAudit_C0), so that the statements below elaborate in the same Mathlib
   environment as their proofs. A smaller import set makes Lean choose different (definitionally equal)
   instance paths, e.g. the norm on ℂ via NormedField instead of CommCStarAlgebra, and con-leche
   --compare checks types syntactically. Only Mathlib is imported; no project module. -/

/-!
# Standalone Stock-Mathlib Challenge Specification (`C₀` and Two-Sided Bound)

This module imports only upstream `Mathlib` and introduces zero custom definitions or structures.
Every hypothesis and conclusion is stated directly over stock `Mathlib` primitives
(`EuclideanSpace ℝ (Fin 3)`, `ℂ`, `AEStronglyMeasurable`, `Integrable`, Lebesgue `volume`,
`Fin.insertNth`, `Finset.Ioi`, `‖·‖`, `edist`, `Measure.map`, and `Measure.withDensity`),
for both Theorem 1 (`C₀ = 9 / (10 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))`) and the two-sided
corollary (`4513 / (5000 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))`).
-/

open MeasureTheory Set

namespace LiebOxfordChallengeC0

/-- **1a. Pure-`ℝ` Spinor-Wavefunction Lieb–Oxford Inequality (`C_LO ≤ C₀`)**
for arbitrary `N = n + 1 ≥ 1` particles and arbitrary finite spin type `σ`. -/
theorem liebOxford_stock_mathlib_C0
    {n : ℕ} {σ : Type*} [Fintype σ]
    (Ψ : (Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) → (Fin (n + 1) → σ) → ℂ)
    (h_meas : ∀ s : Fin (n + 1) → σ, AEStronglyMeasurable (fun X => Ψ X s) volume)
    (h_L2 : ∀ s : Fin (n + 1) → σ, Integrable (fun X => ‖Ψ X s‖ ^ 2) volume)
    (h_norm : (∫ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) = 1)
    (h_rho43 : Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
      (∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ (i.insertNth x Y) s‖ ^ 2) ^ (4 / 3 : ℝ)) volume)
    (h_vee : Integrable (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3) =>
      (∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) *
        ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) volume) :
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
      ∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ (i.insertNth x Y) s‖ ^ 2
    (1 / 2 : ℝ) * (∫ x : EuclideanSpace ℝ (Fin 3),
        ∫ y : EuclideanSpace ℝ (Fin 3), ρ x * ρ y * ‖x - y‖⁻¹) -
      (∫ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        (∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) *
          ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) ≤
      (9 / (10 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) * ∫ x : EuclideanSpace ℝ (Fin 3), ρ x ^ (4 / 3 : ℝ) := by
  sorry

/-- **2a. Clamp-Free Additive `ℝ≥0∞` Spinor-Wavefunction Lieb–Oxford Inequality (`C_LO ≤ C₀`)**
for normalized finite-spin wavefunctions with `ρ ∈ L^{4/3}(ℝ³)` (no finite-Coulomb-energy
hypothesis and no subtraction inside `ENNReal.ofReal`). -/
theorem liebOxford_ennreal_additive_stock_mathlib_C0
    {n : ℕ} {σ : Type*} [Fintype σ]
    (Ψ : (Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) → (Fin (n + 1) → σ) → ℂ)
    (h_meas : ∀ s : Fin (n + 1) → σ, AEStronglyMeasurable (fun X => Ψ X s) volume)
    (h_L2 : ∀ s : Fin (n + 1) → σ, Integrable (fun X => ‖Ψ X s‖ ^ 2) volume)
    (h_norm : (∫ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) = 1)
    (h_rho43 : Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
      (∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ (i.insertNth x Y) s‖ ^ 2) ^ (4 / 3 : ℝ)) volume) :
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
      ∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ (i.insertNth x Y) s‖ ^ 2
    ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 3),
        ∫ y : EuclideanSpace ℝ (Fin 3), ρ x * ρ y * ‖x - y‖⁻¹) ≤
      (∫⁻ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) *
          ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹) +
        ENNReal.ofReal ((9 / (10 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) *
          ∫ x : EuclideanSpace ℝ (Fin 3), ρ x ^ (4 / 3 : ℝ)) := by
  sorry

/-- **3a. Unconditional Clamp-Free Additive `ℝ≥0∞` Bound for Every Normalized Spinor Wavefunction (`C_LO ≤ C₀`)**
requiring only `L²` normalization (no `L^{4/3}` density hypothesis and no finite-Coulomb-energy
hypothesis). -/
theorem liebOxford_wavefunction_unconditional_stock_mathlib_C0
    {n : ℕ} {σ : Type*} [Fintype σ]
    (Ψ : (Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) → (Fin (n + 1) → σ) → ℂ)
    (h_meas : ∀ s : Fin (n + 1) → σ, AEStronglyMeasurable (fun X => Ψ X s) volume)
    (h_L2 : ∀ s : Fin (n + 1) → σ, Integrable (fun X => ‖Ψ X s‖ ^ 2) volume)
    (h_norm : (∫ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) = 1) :
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
      ∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ (i.insertNth x Y) s‖ ^ 2
    (1 / 2 : ENNReal) * (∫⁻ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (ρ p.1) * ENNReal.ofReal (ρ p.2) * (edist p.1 p.2)⁻¹
        ∂(volume.prod volume)) ≤
      (∫⁻ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) *
          ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹) +
        ENNReal.ofReal (9 / (10 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) *
          ∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (ρ x ^ (4 / 3 : ℝ)) := by
  sorry

/-- **4a. Classical Continuum `ℝ≥0∞` Lieb–Oxford Bound (`C_LO ≤ C₀`)**
for arbitrary `N`-particle probability measures satisfying the one-body marginal identity
`∑_i P.map (X ↦ X i) = volume.withDensity (ofReal ∘ ρ)`. -/
theorem liebOxford_classical_stock_mathlib_C0
    {N : ℕ}
    (P : Measure (Fin N → EuclideanSpace ℝ (Fin 3))) [IsProbabilityMeasure P]
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (h_nonneg : ∀ x : EuclideanSpace ℝ (Fin 3), 0 ≤ ρ x)
    (h_L1 : Integrable ρ volume)
    (h_marginal : (∑ i : Fin N, P.map (fun X => X i)) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ x))) :
    (1 / 2 : ENNReal) * (∫⁻ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (ρ p.1) * ENNReal.ofReal (ρ p.2) * (edist p.1 p.2)⁻¹
        ∂(volume.prod volume)) ≤
      (∫⁻ X : Fin N → EuclideanSpace ℝ (Fin 3),
        ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹ ∂P) +
        ENNReal.ofReal (9 / (10 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) *
          ∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (ρ x ^ (4 / 3 : ℝ)) := by
  sorry

/-- **1b. Pure-`ℝ` Spinor-Wavefunction Lieb–Oxford Inequality (Two-Sided Bound)**
for arbitrary `N = n + 1 ≥ 1` particles and arbitrary finite spin type `σ`. -/
theorem liebOxford_stock_mathlib_two_sided
    {n : ℕ} {σ : Type*} [Fintype σ]
    (Ψ : (Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) → (Fin (n + 1) → σ) → ℂ)
    (h_meas : ∀ s : Fin (n + 1) → σ, AEStronglyMeasurable (fun X => Ψ X s) volume)
    (h_L2 : ∀ s : Fin (n + 1) → σ, Integrable (fun X => ‖Ψ X s‖ ^ 2) volume)
    (h_norm : (∫ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) = 1)
    (h_rho43 : Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
      (∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ (i.insertNth x Y) s‖ ^ 2) ^ (4 / 3 : ℝ)) volume)
    (h_vee : Integrable (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3) =>
      (∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) *
        ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) volume) :
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
      ∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ (i.insertNth x Y) s‖ ^ 2
    (1 / 2 : ℝ) * (∫ x : EuclideanSpace ℝ (Fin 3),
        ∫ y : EuclideanSpace ℝ (Fin 3), ρ x * ρ y * ‖x - y‖⁻¹) -
      (∫ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        (∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) *
          ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) ≤
      (4513 / (5000 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) * ∫ x : EuclideanSpace ℝ (Fin 3), ρ x ^ (4 / 3 : ℝ) := by
  sorry

/-- **2b. Clamp-Free Additive `ℝ≥0∞` Spinor-Wavefunction Lieb–Oxford Inequality (Two-Sided Bound)**
for normalized finite-spin wavefunctions with `ρ ∈ L^{4/3}(ℝ³)` (no finite-Coulomb-energy
hypothesis and no subtraction inside `ENNReal.ofReal`). -/
theorem liebOxford_ennreal_additive_stock_mathlib_two_sided
    {n : ℕ} {σ : Type*} [Fintype σ]
    (Ψ : (Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) → (Fin (n + 1) → σ) → ℂ)
    (h_meas : ∀ s : Fin (n + 1) → σ, AEStronglyMeasurable (fun X => Ψ X s) volume)
    (h_L2 : ∀ s : Fin (n + 1) → σ, Integrable (fun X => ‖Ψ X s‖ ^ 2) volume)
    (h_norm : (∫ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) = 1)
    (h_rho43 : Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
      (∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ (i.insertNth x Y) s‖ ^ 2) ^ (4 / 3 : ℝ)) volume) :
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
      ∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ (i.insertNth x Y) s‖ ^ 2
    ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 3),
        ∫ y : EuclideanSpace ℝ (Fin 3), ρ x * ρ y * ‖x - y‖⁻¹) ≤
      (∫⁻ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) *
          ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹) +
        ENNReal.ofReal ((4513 / (5000 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) *
          ∫ x : EuclideanSpace ℝ (Fin 3), ρ x ^ (4 / 3 : ℝ)) := by
  sorry

/-- **3b. Unconditional Clamp-Free Additive `ℝ≥0∞` Bound for Every Normalized Spinor Wavefunction (Two-Sided Bound)**
requiring only `L²` normalization (no `L^{4/3}` density hypothesis and no finite-Coulomb-energy
hypothesis). -/
theorem liebOxford_wavefunction_unconditional_stock_mathlib_two_sided
    {n : ℕ} {σ : Type*} [Fintype σ]
    (Ψ : (Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) → (Fin (n + 1) → σ) → ℂ)
    (h_meas : ∀ s : Fin (n + 1) → σ, AEStronglyMeasurable (fun X => Ψ X s) volume)
    (h_L2 : ∀ s : Fin (n + 1) → σ, Integrable (fun X => ‖Ψ X s‖ ^ 2) volume)
    (h_norm : (∫ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) = 1) :
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
      ∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → σ, ‖Ψ (i.insertNth x Y) s‖ ^ 2
    (1 / 2 : ENNReal) * (∫⁻ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (ρ p.1) * ENNReal.ofReal (ρ p.2) * (edist p.1 p.2)⁻¹
        ∂(volume.prod volume)) ≤
      (∫⁻ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (∑ s : Fin (n + 1) → σ, ‖Ψ X s‖ ^ 2) *
          ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹) +
        ENNReal.ofReal (4513 / (5000 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) *
          ∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (ρ x ^ (4 / 3 : ℝ)) := by
  sorry

/-- **4b. Classical Continuum `ℝ≥0∞` Lieb–Oxford Bound (Two-Sided Bound)**
for arbitrary `N`-particle probability measures satisfying the one-body marginal identity
`∑_i P.map (X ↦ X i) = volume.withDensity (ofReal ∘ ρ)`. -/
theorem liebOxford_classical_stock_mathlib_two_sided
    {N : ℕ}
    (P : Measure (Fin N → EuclideanSpace ℝ (Fin 3))) [IsProbabilityMeasure P]
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (h_nonneg : ∀ x : EuclideanSpace ℝ (Fin 3), 0 ≤ ρ x)
    (h_L1 : Integrable ρ volume)
    (h_marginal : (∑ i : Fin N, P.map (fun X => X i)) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ x))) :
    (1 / 2 : ENNReal) * (∫⁻ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (ρ p.1) * ENNReal.ofReal (ρ p.2) * (edist p.1 p.2)⁻¹
        ∂(volume.prod volume)) ≤
      (∫⁻ X : Fin N → EuclideanSpace ℝ (Fin 3),
        ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹ ∂P) +
        ENNReal.ofReal (4513 / (5000 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)))) *
          ∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (ρ x ^ (4 / 3 : ℝ)) := by
  sorry

/-- **5. Pauli-Antisymmetric Fermionic Non-Vacuity Witness and Converse Bound**
establishing that all hypotheses of `liebOxford_stock_mathlib_C0` and
`liebOxford_stock_mathlib_two_sided` hold simultaneously for a Pauli-antisymmetric 2-electron
spin-1/2 wavefunction with indirect reduction `≥ 7 / 10`, and that replacing the constant by
`967 / 1000` is false. -/
theorem pauli_fermion_nonvacuity_and_converse_stock_mathlib :
    (∃ Ψ : (Fin 2 → EuclideanSpace ℝ (Fin 3)) → (Fin 2 → Fin 2) → ℂ,
      (∀ X s, Ψ (fun i => X (Fin.rev i)) (fun i => s (Fin.rev i)) = -Ψ X s) ∧
      (∀ s : Fin 2 → Fin 2, AEStronglyMeasurable (fun X => Ψ X s) volume) ∧
      (∀ s : Fin 2 → Fin 2, Integrable (fun X => ‖Ψ X s‖ ^ 2) volume) ∧
      (∫ X : Fin 2 → EuclideanSpace ℝ (Fin 3), ∑ s : Fin 2 → Fin 2, ‖Ψ X s‖ ^ 2) = 1 ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
        (∑ i : Fin 2, ∫ Y : Fin 1 → EuclideanSpace ℝ (Fin 3),
          ∑ s : Fin 2 → Fin 2, ‖Ψ (i.insertNth x Y) s‖ ^ 2) ^ (4 / 3 : ℝ)) volume ∧
      Integrable (fun X : Fin 2 → EuclideanSpace ℝ (Fin 3) =>
        (∑ s : Fin 2 → Fin 2, ‖Ψ X s‖ ^ 2) *
          ∑ i : Fin 2, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) volume ∧
      (7 / 10 : ℝ) ≤
        (let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
          ∑ i : Fin 2, ∫ Y : Fin 1 → EuclideanSpace ℝ (Fin 3),
            ∑ s : Fin 2 → Fin 2, ‖Ψ (i.insertNth x Y) s‖ ^ 2
        (1 / 2 : ℝ) * (∫ x : EuclideanSpace ℝ (Fin 3),
            ∫ y : EuclideanSpace ℝ (Fin 3), ρ x * ρ y * ‖x - y‖⁻¹) -
          (∫ X : Fin 2 → EuclideanSpace ℝ (Fin 3),
            (∑ s : Fin 2 → Fin 2, ‖Ψ X s‖ ^ 2) *
              ∑ i : Fin 2, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹))) ∧
    ¬ (∀ (n : ℕ) (Ψ : (Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) → (Fin (n + 1) → Fin 2) → ℂ),
      (∀ s : Fin (n + 1) → Fin 2, AEStronglyMeasurable (fun X => Ψ X s) volume) →
      (∀ s : Fin (n + 1) → Fin 2, Integrable (fun X => ‖Ψ X s‖ ^ 2) volume) →
      (∫ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
        ∑ s : Fin (n + 1) → Fin 2, ‖Ψ X s‖ ^ 2) = 1 →
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
        (∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
          ∑ s : Fin (n + 1) → Fin 2, ‖Ψ (i.insertNth x Y) s‖ ^ 2) ^ (4 / 3 : ℝ)) volume →
      Integrable (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3) =>
        (∑ s : Fin (n + 1) → Fin 2, ‖Ψ X s‖ ^ 2) *
          ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) volume →
      let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
        ∑ i : Fin (n + 1), ∫ Y : Fin n → EuclideanSpace ℝ (Fin 3),
          ∑ s : Fin (n + 1) → Fin 2, ‖Ψ (i.insertNth x Y) s‖ ^ 2
      (1 / 2 : ℝ) * (∫ x : EuclideanSpace ℝ (Fin 3),
          ∫ y : EuclideanSpace ℝ (Fin 3), ρ x * ρ y * ‖x - y‖⁻¹) -
        (∫ X : Fin (n + 1) → EuclideanSpace ℝ (Fin 3),
          (∑ s : Fin (n + 1) → Fin 2, ‖Ψ X s‖ ^ 2) *
            ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) ≤
        (967 / 1000 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 3), ρ x ^ (4 / 3 : ℝ)) := by
  sorry

end LiebOxfordChallengeC0
