import LO1486_CoulombPot
import LO1486_BallMass
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Definitions and Component Statements for the One-Sided Reverse-Stopping Proof

Defines the sphere flux `flux`, sphere dipole `dipole`, defect `defect`, smooth compactly
supported densities `SmoothDensity`, cutoff charge laws `CutoffLaw`, the charge primitives
`primF`, `primG`, `tailD`, `primA`, the compact bulk law `bulkLaw`, the site trial potential
`sitePot`, the smooth core bound right-hand side `coreRHS`, the scalar-dual constant
`scalarConst`, and the component proposition interfaces bundled in `OpenLemmas`.
-/

open MeasureTheory
open scoped BigOperators Gradient
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.BlueprintVerify.StoppingRadiusReduction (ballMass)

namespace LiebOxford.Blueprint.OneSided

noncomputable section

/-! ### Definitions -/

/-- Sphere flux `P(y,t) = ∂_t M(y,t) = 4π t² ⨍_{S²} h(y + tω)`. -/
def flux (h : R3 → ℝ) (y : R3) (t : ℝ) : ℝ :=
  4 * Real.pi * t ^ 2 *
    ∫ ω : Metric.sphere (0 : R3) 1, h (y + t • (ω : R3)) ∂unitSphereMeasure

/-- Sphere dipole `V(y,t) = ∇_y M(y,t) = 4π t² ⨍_{S²} ω h(y + tω)`. -/
def dipole (h : R3 → ℝ) (y : R3) (t : ℝ) : R3 :=
  (4 * Real.pi * t ^ 2) •
    ∫ ω : Metric.sphere (0 : R3) 1, h (y + t • (ω : R3)) • (ω : R3) ∂unitSphereMeasure

/-- `L = P² - |V|²` (nonnegative for `h ≥ 0`). -/
def defect (h : R3 → ℝ) (y : R3) (t : ℝ) : ℝ :=
  flux h y t ^ 2 - ‖dipole h y t‖ ^ 2

/-- Smooth, compactly supported, nonnegative densities. -/
structure SmoothDensity (h : R3 → ℝ) : Prop where
  smooth : ContDiff ℝ 4 h
  compact : HasCompactSupport h
  nonneg : ∀ y, 0 ≤ h y

/-- A cut-off charge law: smooth, nonnegative, supported in `[δ, 1-δ]`, total charge `≤ 1`. -/
structure CutoffLaw where
  f : ℝ → ℝ
  smooth : ContDiff ℝ 3 f
  δ : ℝ
  δ_pos : 0 < δ
  δ_lt : δ < 1 / 2
  support_sub : Function.support f ⊆ Set.Icc δ (1 - δ)
  nonneg : ∀ u, 0 ≤ f u
  mass_le_one : ∫ u in (0 : ℝ)..1, f u ≤ 1

/-- `F(u) = ∫_0^u f`. -/
def primF (f : ℝ → ℝ) (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, f s

/-- The compact bulk law `f₀(u) = (u^{-2/3} - 1)/2` on `(0, 1)`, zero elsewhere. -/
def bulkLaw (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then (u ^ (-(2 / 3 : ℝ)) - 1) / 2 else 0

/-- Site trial potential `w_x(y) = F(M(y, |x-y|)) / |x-y|` (with `a / 0 = 0` at `y = x`). -/
def sitePot (h : R3 → ℝ) (f : ℝ → ℝ) (x y : R3) : ℝ :=
  primF f (ballMass h y ‖x - y‖) / ‖x - y‖

/-! ### Ball-Mass Calculus and Regularity Statements -/

/-- Gauss divergence theorem on open balls: `∫_{B(0,t)} ∂_v φ = 4π t² ⨍_{S²} φ(tω) ⟪ω, v⟫`. -/
def GaussBallStatement : Prop :=
  ∀ {φ : R3 → ℝ}, ContDiff ℝ 1 φ → ∀ {t : ℝ}, 0 < t → ∀ v : R3,
    ∫ z in Metric.ball (0 : R3) t, fderiv ℝ φ z v =
      4 * Real.pi * t ^ 2 *
        ∫ ω : Metric.sphere (0 : R3) 1, φ (t • (ω : R3)) * inner ℝ (ω : R3) v ∂unitSphereMeasure

/-- Ball-mass differential identities: `∂_t M = P`, `∇_y M = V`, `‖V‖ ≤ P`, `∂_t V = ∇_y P`,
and Euler–Poisson–Darboux `∂_t P = 2P/t + div_y V` at every `t > 0`. -/
def BallMassCalculusStatement : Prop :=
  ∀ {h : R3 → ℝ}, SmoothDensity h → ∀ (y : R3) {t : ℝ}, 0 < t →
    HasDerivAt (fun s => ballMass h y s) (flux h y t) t ∧
    HasFDerivAt (fun z => ballMass h z t) (innerSL ℝ (dipole h y t)) y ∧
    ‖dipole h y t‖ ≤ flux h y t ∧
    HasDerivAt (fun s => dipole h y s) (∇ (fun z => flux h z t) y) t ∧
    HasDerivAt (fun s => flux h y s)
      (2 * flux h y t / t +
        ∑ i : Fin 3, inner ℝ (fderiv ℝ (fun z => dipole h z t) y (EuclideanSpace.single i (1 : ℝ)))
          (EuclideanSpace.single i (1 : ℝ))) t

/-- Joint `C⁴` regularity of `M, P, V` and uniform spatial support over each finite radius slab. -/
def BallMassRegularityStatement : Prop :=
  ∀ {h : R3 → ℝ}, SmoothDensity h →
    ContDiffOn ℝ 4 (fun p : R3 × ℝ => ballMass h p.1 p.2) {p | 0 < p.2} ∧
    ContDiff ℝ 4 (fun p : R3 × ℝ => flux h p.1 p.2) ∧
    ContDiff ℝ 4 (fun p : R3 × ℝ => dipole h p.1 p.2) ∧
    ∀ T : ℝ, 0 ≤ T → ∃ R : ℝ, 0 < R ∧
      ∀ (y : R3) (t : ℝ), t ∈ Set.Icc 0 T → R ≤ ‖y‖ →
        ballMass h y t = 0 ∧ flux h y t = 0 ∧ dipole h y t = 0

end

end LiebOxford.Blueprint.OneSided
