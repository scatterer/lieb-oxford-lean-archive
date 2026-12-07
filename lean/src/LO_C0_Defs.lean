import LO1486_Defs

/-!
# Stopped fields and charge curves for the spherical Lieb–Oxford bound

`Units.phys` uses ordinary distances, densities per Lebesgue volume and the verified
Coulomb objects. `Units.raw` uses the paper's radius and density per `c³ dx`.
On the same coordinate space `dxDensity` is a change of density with respect to a
measure. The *spatial dilation* between the two descriptions is `dilate` (L19).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology Gradient
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.BlueprintVerify.StoppingRadiusReduction (ballMass)
open LiebOxford.Blueprint.OneSided

namespace LiebOxford.Blueprint.C0
noncomputable section

/-- Physical radius of a Euclidean ball of unit volume. -/
def c : ℝ := (3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)

/-- The physical coefficient in Theorem 1. -/
def c0Const : ℝ := 9 / (10 * c)

/-- The physical chart has measure `dx`. In the paper's raw chart a ball of radius `t` has mass `t³` under the reference measure. -/
inductive Units where
  | phys
  | raw
  deriving DecidableEq

/-- Coordinate measure used for all spatial integrals and Hilbert norms in this chart. -/
def Units.space : Units → Measure R3
  | .phys => volume
  | .raw => ENNReal.ofReal (c ^ 3) • volume

/-- Lebesgue density on the same coordinate space, for the verified ball and Coulomb definitions. -/
def Units.dxDensity (k : Units) (h : R3 → ℝ) : R3 → ℝ :=
  match k with
  | .phys => h
  | .raw => fun y => c ^ 3 * h y

/-- Dirichlet normalization in `B₁,B₂`. It is `3/(4π)` in physical coordinates and one in raw coordinates. -/
def Units.fieldFactor : Units → ℝ
  | .phys => c ^ 3
  | .raw => 1

/-- Physical density associated with a raw density, evaluated at the physical site `x`. -/
def dilate (h : R3 → ℝ) (x : R3) : ℝ := h (c⁻¹ • x)

/-- The paper's strictly positive `C⁴` class. Order zero controls the density itself. -/
structure PositiveDensity (h : R3 → ℝ) (cap decay : ℝ) : Prop where
  cap_pos : 0 < cap
  decay_pos : 0 < decay
  smooth : ContDiff ℝ 4 h
  pos : ∀ y, 0 < h y
  bounded : ∀ y, h y ≤ cap
  decay_bound : ∀ j : ℕ, j ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ j h y‖ ≤ decay / (1 + ‖y‖) ^ 8

/-- Total charge with the coordinate measure. -/
def Units.mass (k : Units) (h : R3 → ℝ) : ℝ := ∫ y, h y ∂k.space

/-- The `4/3` density functional in the specified chart. -/
def Units.power (k : Units) (h : R3 → ℝ) : ℝ := ∫ y, h y ^ (4 / 3 : ℝ) ∂k.space

/-- Ball mass `M(y,t)` using the verified open-ball definition. -/
def Units.M (k : Units) (h : R3 → ℝ) := ballMass (k.dxDensity h)

/-- Probability sphere mean `b(y,t)`, defined also at zero and at negative radii. -/
def sphereMean (h : R3 → ℝ) (y : R3) (t : ℝ) : ℝ :=
  ∫ ω : Metric.sphere (0 : R3) 1, h (y + t • (ω : R3)) ∂unitSphereMeasure

/-- Vector sphere mean `a(y,t)` with the probability sphere measure. -/
def sphereMoment (h : R3 → ℝ) (y : R3) (t : ℝ) : R3 :=
  ∫ ω : Metric.sphere (0 : R3) 1, h (y + t • (ω : R3)) • (ω : R3) ∂unitSphereMeasure

/-- Radius derivative `P` with the chart's surface factor. -/
def Units.P (k : Units) (h : R3 → ℝ) := flux (k.dxDensity h)

/-- Spatial mass gradient `V` with the same surface factor as `P`. -/
def Units.V (k : Units) (h : R3 → ℝ) := dipole (k.dxDensity h)

/-- Inverse of the strictly increasing positive-radius mass profile on `0 < u < m`.
L4 supplies a unique root and both infimum guards. The unused exterior radius is zero. -/
def Units.r (k : Units) (h : R3 → ℝ) (u : ℝ) (y : R3) : ℝ :=
  if u ∈ Ioo 0 (k.mass h) then sInf {t : ℝ | 0 < t ∧ k.M h y t = u} else 0

/-- Reciprocal stopped radius, extended by zero at zero and on exhausted charges. -/
def Units.q (k : Units) (h : R3 → ℝ) (u : ℝ) (y : R3) : ℝ :=
  if u ∈ Ioo 0 (k.mass h) then (k.r h u y)⁻¹ else 0

/-- `1 − |∇r|²` on an interior charge. Occurrences with an inverse radius require L4. -/
def Units.sigma (k : Units) (h : R3 → ℝ) (u : ℝ) (y : R3) : ℝ :=
  1 - ‖∇ (k.r h u) y‖ ^ 2

/-- Stopped source `S`. Its zero-charge trace is `h`, and it vanishes at and above positive total mass. -/
def Units.S (k : Units) (h : R3 → ℝ) (u : ℝ) (y : R3) : ℝ :=
  if u = 0 then h y else if u ∈ Ioo 0 (k.mass h) then
    sphereMean h y (k.r h u y) * k.sigma h u y else 0

/-- The stopped Newton potential `U`, integrated over strictly positive radii and zero on nonpositive
charge (referee fix A: no reliance on the Bochner junk value at `u < 0`). -/
def Units.U (k : Units) (h : R3 → ℝ) (u : ℝ) (y : R3) : ℝ :=
  if 0 < u then ∫ t in Ioi (0 : ℝ), min (k.M h y t) u / t ^ 2 else 0

/-- The field potential `ψ = (2/3)U` for nonnegative charge. -/
def Units.psi (k : Units) (h : R3 → ℝ) (u : ℝ) (y : R3) : ℝ := (2 / 3) * k.U h u y

/-- Probability mixture of the stopped sources using the compact bulk law. -/
def Units.pool (k : Units) (h : R3 → ℝ) (y : R3) : ℝ :=
  ∫ u in Ioo (0 : ℝ) 1, bulkLaw u * k.S h u y

/-- The vector-field Hilbert space in the indicated chart. -/
abbrev Units.Field (k : Units) := Lp R3 2 k.space

/-- The `L²` class of a field. L7 and L15 supply `MemLp` and a.e. identification
where this map is used, making the totalization immaterial. -/
def Units.field (k : Units) (g : R3 → R3) : k.Field := by
  classical
  exact if hg : MemLp g 2 k.space then hg.toLp g else 0

/-- Strong Hilbert-space curve represented by the spatial gradient of the stopped potential. -/
def Units.Z (k : Units) (h : R3 → ℝ) (u : ℝ) : k.Field := k.field (∇ (k.psi h u))

/-- Strong charge derivative, assigned the prescribed zero representative at charge zero. -/
def Units.GZ (k : Units) (h : R3 → ℝ) (u : ℝ) : k.Field :=
  if 0 < u then deriv (k.Z h) u else 0

/-- First scalar curve, from the stopped field and its Dirichlet energy. -/
def Units.B1 (k : Units) (h : R3 → ℝ) (u : ℝ) : ℝ :=
  (∫ y, h y * k.psi h u y ∂k.space) - k.fieldFactor / 4 * ‖k.Z h u‖ ^ 2

/-- Spatial measure times Lebesgue measure on positive radii, in `(y,t)` order. -/
def Units.cylinder (k : Units) := k.space.prod (volume.restrict (Ioi (0 : ℝ)))

/-- Charge-truncated integrand for the second scalar formula, before its constant prefactor. -/
def Units.bKernel (k : Units) (h : R3 → ℝ) (u : ℝ) (p : R3 × ℝ) : ℝ :=
  let m := k.M h p.1 p.2
  (m ^ 2 - max (m - u) 0 ^ 2) / p.2 ^ 5

/-- The common scalar curve `B`, defined by the paper's second formula on positive charge and zero on
nonpositive charge (referee fix A). L9 identifies it with `B₁`. -/
def Units.B (k : Units) (h : R3 → ℝ) (u : ℝ) : ℝ :=
  if 0 < u then (4 / 9) * k.fieldFactor * ∫ p, k.bKernel h u p ∂k.cylinder else 0

/-- Spatial integrand of the Darboux bound in the interior of the charge interval. -/
def Units.hKernel (k : Units) (h : R3 → ℝ) (u : ℝ) (y : R3) : ℝ :=
  let t := k.r h u y
  t ^ 2 * sphereMean h y t ^ 2 * k.sigma h u y

/-- Wave quantity `H`, zero at zero and from the total mass onwards. -/
def Units.H (k : Units) (h : R3 → ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo 0 (k.mass h) then (∫ y, k.hKernel h u y ∂k.space) / k.fieldFactor else 0

/-- Second scalar derivative on an open interval of twice differentiability. -/
def d2 (b : ℝ → ℝ) := deriv (deriv b)

/-- Third scalar derivative on an open interval of `C³` regularity. -/
def d3 (b : ℝ → ℝ) := deriv (d2 b)

/-- Concave curve `φ = B^(3/2)` on nonnegative charge. -/
def Units.phi (k : Units) (h : R3 → ℝ) (u : ℝ) := (k.B h u) ^ (3 / 2 : ℝ)

/-- Uncut curvature on positive charges, where L9 gives `B > 0`. -/
def Units.vStar (k : Units) (h : R3 → ℝ) (u : ℝ) : ℝ :=
  -2 * d2 (k.B h) u - (deriv (k.B h) u) ^ 2 / k.B h u

/-- Curvature weight on `(0,1]`, extended by zero on both sides. -/
def Units.v (k : Units) (h : R3 → ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioc 0 1 then k.vStar h u else 0

/-- The Euler credit polynomial in the cube root of charge on `[0,1]`, including its zero trace. -/
def W (t : ℝ) : ℝ :=
  let z := t ^ (1 / 3 : ℝ)
  (6 / 5) * z - (9 / 4) * z ^ 2 + (3 / 2) * z ^ 4 - (9 / 20) * z ^ 6

/-- The piecewise `C¹` comparison coordinate, with the two pieces joined at `1/64`. -/
def T (u : ℝ) : ℝ := if u ≤ 1 / 64 then u / 12 else 1 / 3072 + u ^ (4 / 3 : ℝ) / 4

/-- Probability charge measure `f₀(u) du`. The verified bulk law vanishes off `(0,1)`. -/
def chargeMeasure : Measure ℝ := volume.withDensity (fun u => ENNReal.ofReal (bulkLaw u))

/-- The coordinate mean under the bulk law. -/
def coordMean (τ : ℝ → ℝ) : ℝ := ∫ u, τ u ∂chargeMeasure

/-- Centered variance kernel for a coordinate with strictly positive *interior* derivative.
The null endpoints and the exterior have value zero. -/
def K (τ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ∈ Ioo 0 1 then (∫ s in Ioo 0 t, (coordMean τ - τ s) * bulkLaw s) / deriv τ t else 0

/-- Variance of a Hilbert-space curve under the bulk charge law. -/
def variance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (z : ℝ → E) : ℝ :=
  (∫ u, ‖z u‖ ^ 2 ∂chargeMeasure) - ‖∫ u, z u ∂chargeMeasure‖ ^ 2

/-- Coulomb potential per unit coordinate distance for a charge expressed in this chart. -/
def Units.pot (k : Units) (h : R3 → ℝ) := coulombPot (k.dxDensity h)

/-- Direct Coulomb energy with the chart's charge measure and coordinate distance. -/
def Units.energy (k : Units) (h : R3 → ℝ) := DirectCoulomb (k.dxDensity h)

/-- The averaged bulk residual potential, with the verified convention on the diagonal. -/
def Units.Q (k : Units) (h : R3 → ℝ) (y : R3) : ℝ :=
  ∫ x, h x * (‖x - y‖⁻¹ - sitePot (k.dxDensity h) bulkLaw x y) ∂k.space

end
end LiebOxford.Blueprint.C0
