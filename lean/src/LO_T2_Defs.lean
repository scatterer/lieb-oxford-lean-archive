import LO_C0_Statement

/-!
# Many-Body Overlap, Closure, and Stability Definitions in the Raw Chart

Spatial measure is `Units.raw.space`. Configuration densities and the Gaussian
noise used for approximation are expressed with respect to product Lebesgue measure.
The physical dilation is a separate operation (`undilateDensity`, `undilateLaw`).
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Gradient
open LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)

namespace LiebOxford.Blueprint.T2

noncomputable section

local notation "ν" => Units.raw.space
local notation "du" => (volume.restrict (Ioo (0 : ℝ) 1))

/-- Configuration space with labeled sites. -/
abbrev Config (N : ℕ) := Fin N → R3

/-- The raw many-body state, using the Lebesgue-density interface on the same coordinates. -/
abbrev RawState {N : ℕ} (P : Measure (Config N)) (h : R3 → ℝ) :=
  NBodyState N P (raw.dxDensity h)

/-- The bulk class at mass at least one, with genuine raw mass and power integrals. -/
structure TrialDensity (h : R3 → ℝ) (cap decay : ℝ) : Prop where
  positive : PositiveDensity h cap decay
  mass_integrable : Integrable h ν
  power_integrable : Integrable (fun x => h x ^ (4 / 3 : ℝ)) ν
  mass_ge_one : 1 ≤ raw.mass h

/-- A nonnegative smooth density of the configuration law for product Lebesgue measure. -/
def SmoothLaw {N : ℕ} (P : Measure (Config N)) : Prop :=
  ∃ p : Config N → ℝ, ContDiff ℝ ⊤ p ∧ (∀ X, 0 ≤ p X) ∧
    Integrable p (Measure.pi (fun _ : Fin N => (volume : Measure R3))) ∧
    P = (Measure.pi (fun _ : Fin N => (volume : Measure R3))).withDensity
      (fun X => ENNReal.ofReal (p X))

/-- Strict positivity and rapid decay of all Fréchet derivatives of the jittered density. -/
def PositiveSchwartz (h : R3 → ℝ) : Prop :=
  ContDiff ℝ ⊤ h ∧ (∀ x, 0 < h x) ∧
    ∀ j k : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ x,
      ‖iteratedFDeriv ℝ j h x‖ ≤ A / (1 + ‖x‖) ^ k

/-- Smooth-state premise of the physical closure, with the standard sign of the indirect energy. -/
def SmoothRawNBodyBound (a : ℝ) : Prop :=
  ∀ (N : ℕ) (h : R3 → ℝ) (P : Measure (Config N)),
    0 < N → SmoothLaw P → (∃ cap decay, PositiveDensity h cap decay) →
    RawState P h → -(a * raw.power h) ≤ IndirectCoulomb P (raw.dxDensity h)

/-- The raw Coulomb kernel. The reciprocal of zero gives the prescribed diagonal value. -/
def coulombKernel (x y : R3) : ℝ := ‖x - y‖⁻¹

/-- Off-pole gradient in the second variable, with assigned zero at the pole. -/
def coulombGradient (x y : R3) : R3 :=
  if y = x then 0 else (-(‖y - x‖ ^ 3)⁻¹) • (y - x)

/-- The unordered pair energy on a single configuration, in index order. -/
def pairSum {N : ℕ} (X : Config N) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, coulombKernel (X i) (X j)

/-- Expected pair energy. The state field supplies integrability of the pair sum. -/
def pairEnergy {N : ℕ} (P : Measure (Config N)) : ℝ := ∫ X, pairSum X ∂P

/-- The sum of coordinate pushforwards as a measure identity for the raw density. -/
def RawMarginal {N : ℕ} (P : Measure (Config N)) (h : R3 → ℝ) : Prop :=
  (∑ i : Fin N, Measure.map (fun X : Config N => X i) P) =
    Measure.withDensity ν (fun x => ENNReal.ofReal (h x))

/-- Raw density obtained from a physical density by rescaling `x ↦ c • x`. -/
def undilateDensity (g : R3 → ℝ) (x : R3) : ℝ := g (c • x)

/-- Raw configuration law obtained from a physical law by rescaling each coordinate by `c⁻¹`. -/
def undilateLaw {N : ℕ} (P : Measure (Config N)) : Measure (Config N) :=
  Measure.map (fun X : Config N => fun i => c⁻¹ • X i) P

/-- The raw product integrand for the direct Coulomb energy of two charges. -/
def hartreeKernel (f g : R3 → ℝ) (p : R3 × R3) : ℝ :=
  f p.1 * g p.2 * coulombKernel p.1 p.2

/-- The radius and density sublevel cutoff at the positive integer `n+1`. -/
def conditioningSites (h : R3 → ℝ) (n : ℕ) : Set R3 :=
  Metric.ball 0 ((n : ℝ) + 1) ∩ {x | h x ≤ (n : ℝ) + 1}

/-- The joint event that all sites satisfy the same one-body cutoff. -/
def conditioningEvent (N : ℕ) (h : R3 → ℝ) (n : ℕ) : Set (Config N) :=
  {X | ∀ i, X i ∈ conditioningSites h n}

/-- The kept probability for joint conditioning. -/
def conditioningProb {N : ℕ} (P : Measure (Config N)) (h : R3 → ℝ) (n : ℕ) : ℝ≥0∞ :=
  P (conditioningEvent N h n)

/-- Restricted and normalized configuration law. Probability zero gives the zero measure. -/
def conditionedLaw {N : ℕ} (P : Measure (Config N)) (h : R3 → ℝ) (n : ℕ) :
    Measure (Config N) :=
  let p := conditioningProb P h n
  if p = 0 ∨ p = ⊤ then 0 else p⁻¹ • P.restrict (conditioningEvent N h n)

/-- Marginal of a normalized restriction, from its unnormalized Radon–Nikodym density. -/
def conditionedDensity (p : ℝ≥0∞) (f : R3 → ℝ) : R3 → ℝ :=
  if p = 0 ∨ p = ⊤ then 0 else fun x => f x / p.toReal

/-- The closed configuration ball, with the same radius on every coordinate. -/
def configBall (N : ℕ) (R : ℝ) : Set (Config N) :=
  {X | ∀ i, X i ∈ Metric.closedBall (0 : R3) R}

/-- Mass-one Lebesgue Gaussian of variance `ε²` in each coordinate, for ε positive. -/
def jitterGaussian (ε : ℝ) (z : R3) : ℝ :=
  if 0 < ε then (2 * Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ)) *
    Real.exp (-‖z‖ ^ 2 / (2 * ε ^ 2)) else 0

/-- The law of independent mass-one Gaussian increments on all coordinates. -/
def jitterNoise (N : ℕ) (ε : ℝ) : Measure (Config N) :=
  Measure.pi (fun _ : Fin N =>
    (volume : Measure R3).withDensity (fun z => ENNReal.ofReal (jitterGaussian ε z)))

/-- The convolution of the configuration law with independent increments. -/
def jitterLaw {N : ℕ} (P : Measure (Config N)) (ε : ℝ) : Measure (Config N) :=
  Measure.map (fun p : Config N × Config N => fun i => p.1 i + p.2 i)
    (P.prod (jitterNoise N ε))

/-- The raw marginal after jitter, using the Lebesgue-normalized convolution kernel. -/
def jitterDensity (h : R3 → ℝ) (ε : ℝ) (y : R3) : ℝ :=
  ∫ x, h x * jitterGaussian ε (y - x)

/-- The joint configuration density obtained by integrating the product of jitter kernels. -/
def jitterJointDensity {N : ℕ} (P : Measure (Config N)) (ε : ℝ) (Y : Config N) : ℝ :=
  ∫ X, ∏ i : Fin N, jitterGaussian ε (Y i - X i) ∂P

/-- Auxiliary Gaussian-polynomial bound constant `d_0 = 1`, `d_j = 2^j (1 + (2j)^j)` for `j ≥ 1`. -/
def jitterMomentBound : ℕ → ℝ
  | 0 => 1
  | j + 1 => (2 : ℝ) ^ (j + 1) * (1 + (2 * ((j : ℝ) + 1)) ^ (j + 1))

/-- Explicit fourth-order decay constant for the Gaussian-jittered density in Lemma 0d. -/
def jitterDecay (N : ℕ) (R ε : ℝ) : ℝ :=
  let a := (2 * Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ))
  let m := Finset.sup' (Finset.range 5) ⟨0, by simp⟩
    (fun j => (3 : ℝ) ^ j * (ε ^ j)⁻¹ * (j.factorial : ℝ) * jitterMomentBound j)
  ((N : ℝ) / c ^ 3) * a * (1 + R) ^ 8 * (1 + ε) ^ 8 * jitterMomentBound 8 * m

/-- The bulk site trial with its continuous value filled in at its pole. -/
def siteTrial (h : R3 → ℝ) (x y : R3) : ℝ :=
  if y = x then (3 / 2) * h x ^ (1 / 3 : ℝ) else sitePot (raw.dxDensity h) bulkLaw x y

/-- The nonnegative off-pole residual, assigned zero at its own pole. -/
def siteResidual (h : R3 → ℝ) (x y : R3) : ℝ :=
  if y = x then 0 else coulombKernel x y - siteTrial h x y

/-- Gradient of the residual off its pole, assigned zero at the pole for measure integrals. -/
def siteResidualGradient (h : R3 → ℝ) (x y : R3) : R3 :=
  if y = x then 0 else coulombGradient x y - ∇ (siteTrial h x) y

/-- The site-averaged square of the continuously extended trial gradients. -/
def bulkSelfEnergy (h : R3 → ℝ) : ℝ :=
  (1 / 6) * ∫ p : R3 × R3, h p.1 * ‖∇ (siteTrial h p.1) p.2‖ ^ 2 ∂(Measure.prod ν ν)

/-- The two-sided bulk trial energy including the direct defect and pooled-background residual. -/
def twoSidedCost (h : R3 → ℝ) : ℝ :=
  raw.energy (h - raw.pool h) + bulkSelfEnergy h +
    ∫ y, raw.pool h y * raw.Q h y ∂ν

/-- The retained fraction `α = 199 / 200` of the Euler deficit controlling the variance. -/
def t2Alpha : ℝ := 199 / 200

/-- The Euler fraction `λ₁ = 1 / 20000` retained for the first stability term `𝒟₁`. -/
def t2LambdaOne : ℝ := 1 / 20000

/-- The Euler fraction `λ₂ = 99 / 20000` retained for the second (gradient) stability term `𝒟₂`. -/
def t2LambdaTwo : ℝ := 99 / 20000

/-- The scalar deficit between the homogeneous Jensen value and the stopping curve. -/
def eulerDeficit (h : R3 → ℝ) (u : ℝ) : ℝ :=
  raw.power h * u ^ (2 / 3 : ℝ) - raw.B h u

/-- The strengthened Abel prefix in cube-root charge coordinates at `α = 199 / 200`. -/
def strengthenedPrefix (a : ℝ) : ℝ :=
  ∫ t in Ioo 0 (a ^ 3), (t2Alpha * W t - K T t) * t ^ (2 / 3 : ℝ)

/-- The first stability term `𝒟₁`, proportional to the averaged scalar Euler deficit. -/
def reserveOne (h : R3 → ℝ) : ℝ :=
  (3 / 2) * t2LambdaOne * ∫ u, (bulkLaw u + bulkLaw u ^ 2) * eulerDeficit h u ∂du

/-- The joint derivative-square density used in the second stability term `𝒟₂`. -/
def derivativeReserveKernel (h : R3 → ℝ) (p : ℝ × R3) : ℝ :=
  W p.1 * ‖∇ (raw.q h p.1) p.2‖ ^ 2

/-- The second stability term `𝒟₂`, a weighted charge average of `‖∇ q_u‖²`. -/
def reserveTwo (h : R3 → ℝ) : ℝ :=
  (t2LambdaTwo / 6) * ∫ p, derivativeReserveKernel h p ∂(Measure.prod du ν)

/-- A coordinate unit vector for the line-gradient interface. -/
def coordVector (j : Fin 3) : R3 :=
  WithLp.toLp 2 (fun i : Fin 3 => if i = j then (1 : ℝ) else 0)

/-- Local Lipschitz continuity on an open spatial region, using open neighborhoods within it. -/
def LocalLipschitzOn (g : R3 → ℝ) (Ω : Set R3) : Prop :=
  ∀ y ∈ Ω, ∃ (U : Set R3) (K : ℝ≥0), IsOpen U ∧ y ∈ U ∧ U ⊆ Ω ∧ LipschitzOnWith K g U

/-- The weak derivative tested componentwise against compact `C¹` functions in the open region. -/
def WeakGradientOn (g : R3 → ℝ) (G : R3 → R3) (Ω : Set R3) : Prop :=
  AEStronglyMeasurable G (Measure.restrict ν Ω) ∧
    ∀ f : R3 → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ Ω → ∀ j : Fin 3,
      Integrable (fun y => g y * (∇ f y).ofLp j) (Measure.restrict ν Ω) ∧
      Integrates (Measure.restrict ν Ω) (fun y => (G y).ofLp j * f y)
        (-(∫ y in Ω, g y * (∇ f y).ofLp j ∂ν))

/-- Equality of a vector field with all coordinate-line derivatives almost everywhere in an open region. -/
def LineGradientOn (g : R3 → ℝ) (G : R3 → R3) (Ω : Set R3) : Prop :=
  ∀ᵐ y ∂(Measure.restrict ν Ω), ∀ j : Fin 3,
    HasDerivAt (fun t : ℝ => g (y + t • coordVector j)) ((G y).ofLp j) 0

/-- A locally Lipschitz decaying test with its genuine square-integrable weak gradient. -/
def DecayingTest (g : R3 → ℝ) (G : R3 → R3) : Prop :=
  Continuous g ∧ LocalLipschitzOn g univ ∧ WeakGradientOn g G univ ∧
    MemLp G 2 ν ∧ Integrable (fun y => ‖G y‖ ^ 2) ν ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |g y| ≤ C / (1 + ‖y‖)

/-- Finite signed source represented by a difference of two finite positive measures. -/
structure FiniteSource where
  pos : Measure R3
  neg : Measure R3
  pos_finite : IsFiniteMeasure pos
  neg_finite : IsFiniteMeasure neg

/-- Pairing with a finite signed source in raw Poisson normalization, with all integrals guarded. -/
def SourcePair (μ : FiniteSource) (G : R3 → R3) (f : R3 → ℝ) (F : R3 → R3) : Prop :=
  Integrable f μ.pos ∧ Integrable f μ.neg ∧
    Integrates ν (fun y => inner ℝ (G y) (F y))
      (3 * ((∫ y, f y ∂μ.pos) - ∫ y, f y ∂μ.neg))

/-- The shell probability measure centered at `x` with positive radius `ε`. -/
def shellMeasure (x : R3) (ε : ℝ) : Measure R3 :=
  Measure.map (fun ω : Metric.sphere (0 : R3) 1 => x + ε • (ω : R3)) unitSphereMeasure

/-- The radial Newton potential of a probability shell, for positive radius. -/
def shellPotential (x : R3) (ε : ℝ) (y : R3) : ℝ := (max ε ‖y - x‖)⁻¹

/-- The shell gradient is zero inside and on the shell, and the Coulomb gradient outside. -/
def shellGradient (x : R3) (ε : ℝ) (y : R3) : R3 :=
  if ε < ‖y - x‖ then coulombGradient x y else 0

/-- Maximum-winning cell, using the least index on ties and assigning each pole to its own branch. -/
def winnerCell {N : ℕ} (h : R3 → ℝ) (X : Config N) (i : Fin N) : Set R3 :=
  {y | y = X i ∨ ((∀ j, y ≠ X j) ∧
    (∀ j, siteResidual h (X j) y ≤ siteResidual h (X i) y) ∧
    (∀ j, j < i → siteResidual h (X j) y < siteResidual h (X i) y))}

/-- The losing gradient paired with the pooled residual on a single site. -/
def losingDensity {N : ℕ} (h : R3 → ℝ) (X : Config N) (i : Fin N) (y : R3) : ℝ :=
  raw.pool h y * siteResidual h (X i) y + (1 / 6) * ‖siteResidualGradient h (X i) y‖ ^ 2

/-- The residual field on a cell after subtracting its winning branch; the winning own pole is absent. -/
def remainderField {N : ℕ} (h : R3 → ℝ) (X : Config N) (y : R3) : R3 :=
  ∑ i : Fin N, (winnerCell h X i).indicator (fun z =>
    (∑ j ∈ Finset.univ.erase i, coulombGradient (X j) z) +
      ∇ (siteTrial h (X i)) z - ∇ (raw.pot (raw.pool h)) z) y

/-- Nonnegative overlap term `L(X)` on a distinct configuration, extended by zero at collisions. -/
def overlapLoss {N : ℕ} (h : R3 → ℝ) (X : Config N) : ℝ :=
  if Function.Injective X then
    ∑ i : Fin N, ∫ y in (winnerCell h X i)ᶜ, losingDensity h X i y ∂ν else 0

/-- Nonnegative field-square remainder on a distinct configuration, extended by zero at collisions. -/
def overlapRemainder {N : ℕ} (h : R3 → ℝ) (X : Config N) : ℝ :=
  if Function.Injective X then (1 / 6) * ∫ y, ‖remainderField h X y‖ ^ 2 ∂ν else 0

/-- Expected nonnegative overlap term `⟨L⟩`. -/
def meanOverlap {N : ℕ} (h : R3 → ℝ) (P : Measure (Config N)) : ℝ :=
  ∫ X, overlapLoss h X ∂P

/-- Point-pair energy after subtracting attraction to the pool and adding its direct energy. -/
def fieldEnergy {N : ℕ} (h : R3 → ℝ) (X : Config N) : ℝ :=
  pairSum X - (∑ i : Fin N, raw.pot (raw.pool h) (X i)) + raw.energy (raw.pool h)

/-- A single site's trial energy against the pooled background. -/
def siteCost (h : R3 → ℝ) (x : R3) : ℝ :=
  (1 / 6) * (∫ y, ‖∇ (siteTrial h x) y‖ ^ 2 ∂ν) +
    ∫ y, raw.pool h y * siteResidual h x y ∂ν

/-- The finite-shell residual of one branch. -/
def regularBranch (h : R3 → ℝ) (x : R3) (ε : ℝ) (y : R3) : ℝ :=
  shellPotential x ε y - siteTrial h x y

/-- Smallest maximizing index for the regularized branches, with ordinary finite tie comparisons. -/
def regularWinner {N : ℕ} (h : R3 → ℝ) (X : Config N) (ε : ℝ) (i : Fin N) : Set R3 :=
  {y | (∀ j, regularBranch h (X j) ε y ≤ regularBranch h (X i) ε y) ∧
    (∀ j, j < i → regularBranch h (X j) ε y < regularBranch h (X i) ε y)}

/-- Finite shell maximum. Its empty-family value is zero; the statement uses only `N > 0`. -/
def regularMax {N : ℕ} (h : R3 → ℝ) (X : Config N) (ε : ℝ) (y : R3) : ℝ :=
  if hs : (Finset.univ : Finset (Fin N)).Nonempty then
    Finset.univ.sup' hs (fun i => regularBranch h (X i) ε y)
  else 0

/-- Regularized Coulomb potential of the shell charges against the fixed background. -/
def regularField {N : ℕ} (h : R3 → ℝ) (X : Config N) (ε : ℝ) (y : R3) : ℝ :=
  (∑ i : Fin N, shellPotential (X i) ε y) - raw.pot (raw.pool h) y

/-- Weak gradient candidate for the regularized total field. -/
def regularFieldGradient {N : ℕ} (h : R3 → ℝ) (X : Config N) (ε : ℝ) (y : R3) : R3 :=
  (∑ i : Fin N, shellGradient (X i) ε y) - ∇ (raw.pot (raw.pool h)) y

/-- Candidate maximum gradient assembled from the stable winner cells. -/
def regularMaxGradient {N : ℕ} (h : R3 → ℝ) (X : Config N) (ε : ℝ) (y : R3) : R3 :=
  ∑ i : Fin N, (winnerCell h X i).indicator
    (fun z => shellGradient (X i) ε z - ∇ (siteTrial h (X i)) z) y

/-- Explicit radius conditions for non-overlapping shells around distinct sites. -/
def SmallShells {N : ℕ} (cap : ℝ) (X : Config N) (ε : ℝ) : Prop :=
  let M := (3 / 2) * cap ^ (1 / 3 : ℝ)
  0 < ε ∧ (N = 1 → ε < (4 * M + 1)⁻¹) ∧
    ∀ i j : Fin N, i ≠ j →
      ε < ‖X i - X j‖ / 3 ∧ ε < (4 * M + 4 / ‖X i - X j‖)⁻¹

/-- Compact quadratic Blichfeldt weight. Its support radius is positive in every use. -/
def blichfeldtWeight (R : ℝ) (v : R3) : ℝ :=
  if 0 < R then max (1 - ‖v‖ ^ 2 / R ^ 2) 0 else 0

/-- Greedy separation in increasing index order, retaining distances at least twice the radius. -/
def greedyKeep {N : ℕ} (X : Config N) (S : Finset (Fin N)) (r : ℝ) : Finset (Fin N) := by
  classical
  exact (List.ofFn (fun i : Fin N => i)).foldl
    (fun kept i =>
      if i ∈ S ∧ (∀ j ∈ kept, 2 * r ≤ ‖X i - X j‖) then insert i kept else kept)
    (∅ : Finset (Fin N))

/-- Finite alternating partial sum of the Gregory series for `arctan`, used in Machin's enclosure. -/
def arctanPartial (x : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / (2 * j + 1)

end

end LiebOxford.Blueprint.T2
