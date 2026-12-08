import LO_C0_Defs
import LO_C0_BaseHelpers
import LO1486_S_Green

/-!
# Stopped-Field Statements for the Unified Two-Sided Proof

All statements use the raw chart `Units.raw` unless parameterized by `Units`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal Gradient
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.BlueprintVerify.StoppingRadiusReduction (ballMass)
open LiebOxford.Blueprint.OneSided

namespace LiebOxford.Blueprint.C0
noncomputable section
open _root_.LiebOxford.Blueprint.C0.Units (raw phys)
local notation "ν" => Units.raw.space
local notation "du" => (volume.restrict (Ioo (0 : ℝ) 1))

/-- A Bochner identity together with absolute integrability of its left-hand integrand. -/
def Integrates {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure X) (f : X → E) (value : E) : Prop := Integrable f μ ∧ (∫ x, f x ∂μ) = value

/-- The actual `L¹` norm when `f` is integrable. -/
def oneNorm (μ : Measure R3) (f : R3 → ℝ) : ℝ := ∫ x, |f x| ∂μ

/-- Every potential slice and the product Coulomb integrand used by the direct energy are genuine. -/
def CoulombFinite (k : Units) (g : R3 → ℝ) : Prop :=
  let dx := k.dxDensity g
  CoulombIntegrable dx ∧
  (∀ x, Integrable (fun y => dx x * dx y * ‖x-y‖⁻¹) volume) ∧
  Integrable (fun x => ∫ y, dx x * dx y * ‖x-y‖⁻¹) volume ∧
  (∀ x, Integrable (fun y => g y * ‖x - y‖⁻¹) k.space) ∧
  Integrable (fun p : R3 × R3 => g p.1 * g p.2 * ‖p.1 - p.2‖⁻¹) (k.space.prod k.space)

/-- Density-class hand-off. Positive mass and power guard the interior charges. -/
def DensityIntegrabilityStatement : Prop :=
  -- PositiveDensity supplies pointwise positivity. Both total mass and power have genuine integrals.
  ∀ {h : R3 → ℝ} {C A : ℝ}, PositiveDensity h C A →
    Integrable h ν ∧ Integrable (fun y => h y ^ (4 / 3 : ℝ)) ν ∧
    0 < raw.mass h ∧ 0 < raw.power h ∧ raw.power h ≤ C ^ (1 / 3 : ℝ) * raw.mass h

/-- L2. Capped Coulomb bounds in both measures and two-charge energy continuity. -/
def L2Statement : Prop :=
  ∀ k : Units,
    let near : ℝ := match k with | .phys => 2 * Real.pi | .raw => 3 / 2
    (∀ {g : R3 → ℝ} {B : ℝ}, Integrable g k.space → 0 ≤ B → (∀ᵐ y ∂k.space, |g y| ≤ B) →
      let L := oneNorm k.space g
      CoulombFinite k g ∧ CoulombFinite k (fun y => |g y|) ∧
      -- The split uses r > 0. Both optimized powers admit zero cap or zero mass.
      (∀ x r, 0 < r → k.pot (fun y => |g y|) x ≤ near * B * r ^ 2 + L / r) ∧
      (∀ x, k.pot (fun y => |g y|) x ≤ (near + 1) * B ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ)) ∧
      |k.energy g| ≤ (near + 1) / 2 * B ^ (1 / 3 : ℝ) * L ^ (5 / 3 : ℝ)) ∧
    (∀ {g j : R3 → ℝ} {B : ℝ}, Integrable g k.space → Integrable j k.space →
      (∃ D : ℝ, ∀ᵐ y ∂k.space, |g y| ≤ D) → (∃ D : ℝ, ∀ᵐ y ∂k.space, |j y| ≤ D) →
      0 ≤ B → (∀ᵐ y ∂k.space, |g y + j y| ≤ B) →
      |k.energy g - k.energy j| ≤ (1 / 2) * oneNorm k.space (g - j) * (near * B + oneNorm k.space (g + j)))

/-- Coordinate derivative in `y`, after `l` differentiations in radius. -/
def mixedNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : R3 → ℝ → E) (j l : ℕ) (y : R3) (t : ℝ) : ℝ :=
  ‖iteratedFDeriv ℝ j (fun z => iteratedDeriv l (f z) t) y‖

/-- Integrability of the ball restriction and the scalar and vector sphere averages, including radius zero. -/
def BallSlices (h : R3 → ℝ) (y : R3) (t : ℝ) : Prop :=
  IntegrableOn (raw.dxDensity h) (Metric.ball y t) ∧
  Integrable (fun ω : Metric.sphere (0 : R3) 1 => h (y + t • (ω : R3))) unitSphereMeasure ∧
  Integrable (fun ω : Metric.sphere (0 : R3) 1 => h (y + t • (ω : R3)) • (ω : R3)) unitSphereMeasure

/-- L3. Joint ball calculus, strict positive flux and sharp bounded-slab decay through order four. -/
def L3Statement : Prop :=
  -- BallSlices covers the three defining integrals. The term 2P/t is restricted to t > 0.
  ∀ {h : R3 → ℝ} {C A : ℝ}, PositiveDensity h C A →
    ContDiff ℝ 4 (fun p : R3 × ℝ => sphereMean h p.1 p.2) ∧
    ContDiff ℝ 4 (fun p : R3 × ℝ => sphereMoment h p.1 p.2) ∧
    ContDiffOn ℝ 4 (fun p : R3 × ℝ => raw.M h p.1 p.2) {p | 0 < p.2} ∧
    (∀ y t, BallSlices h y t) ∧
    (∀ y, sphereMean h y 0 = h y ∧ sphereMoment h y 0 = 0 ∧ raw.M h y 0 = 0) ∧
    (∀ y t, 0 < t →
      HasDerivAt (raw.M h y) (raw.P h y t) t ∧
      HasGradientAt (fun z => raw.M h z t) (raw.V h y t) y ∧
      raw.P h y t = 3 * t ^ 2 * sphereMean h y t ∧ raw.V h y t = (3 * t ^ 2) • sphereMoment h y t ∧
      ‖raw.V h y t‖ < raw.P h y t ∧
      HasDerivAt (raw.V h y) (∇ (fun z => raw.P h z t) y) t ∧
      HasDerivAt (sphereMean h y) (OneSided.A.spaceDiv (fun z => sphereMoment h z t) y) t ∧
      HasDerivAt (raw.P h y) (OneSided.A.spaceDiv (fun z => raw.V h z t) y + 2 * raw.P h y t / t) t) ∧
    (∀ t : ℝ, 0 ≤ t → Integrates ν (fun y => raw.M h y t) (raw.mass h * t ^ 3) ∧
      Integrates ν (fun y => sphereMean h y t) (raw.mass h) ∧
      ∀ y, raw.M h y t ∈ Icc 0 (min (C * t ^ 3) (raw.mass h))) ∧
    (∀ y t b, 0 < t → t ≤ b →
      let Λ := A * (1 + b) ^ 8 / (1 + ‖y‖) ^ 8
      raw.M h y t ≤ t ^ 3 * Λ ∧ raw.P h y t ≤ 3 * t ^ 2 * Λ ∧ ‖raw.V h y t‖ ≤ 3 * t ^ 2 * Λ ∧
      ∀ j l : ℕ, j + l ≤ 4 → mixedNorm (sphereMean h) j l y t ≤ Λ ∧ mixedNorm (sphereMoment h) j l y t ≤ Λ)

/-- L3b. Chord-distance pushforward for arbitrary nonnegative measurable data, and both cap areas. -/
def L3bStatement : Prop :=
  ∀ r : ℝ, 0 < r → ∀ e : Metric.sphere (0 : R3) 1,
    let chord := fun ω : Metric.sphere (0 : R3) 1 => r * ‖(ω : R3) - (e : R3)‖
    -- The ratio is finite since r > 0. Both integrals may be infinite.
    (∀ Θ : ℝ → ℝ≥0∞, Measurable ((Icc 0 (2*r)).indicator Θ) →
      (∫⁻ ω, Θ (chord ω) ∂unitSphereMeasure) =
        ENNReal.ofReal (1 / (2 * r ^ 2)) * ∫⁻ s in Ioo 0 (2*r), Θ s * ENNReal.ofReal s) ∧
    (∀ l ∈ Icc 0 (2*r),
      unitSphereMeasure {ω | chord ω < l} = ENNReal.ofReal (l ^ 2 / (4 * r ^ 2)) ∧
      ENNReal.ofReal (4 * Real.pi * r ^ 2) * unitSphereMeasure {ω | chord ω < l} = ENNReal.ofReal (Real.pi * l ^ 2))

/-- Explicit reciprocal-radius tail constant when `R` contains the required core mass. -/
def qBound (C a R : ℝ) : ℝ := max 4 ((1 + 2*R) * (C / a) ^ (1 / 3 : ℝ))

/-- L4. The inverse, strict slope, endpoint conventions and charge-uniform spatial estimates. -/
def L4Statement : Prop :=
  ∀ {h : R3 → ℝ} {C A : ℝ}, PositiveDensity h C A →
    let m := raw.mass h
    (∀ y, StrictMonoOn (raw.M h y) (Ioi 0) ∧ BijOn (raw.M h y) (Ioi 0) (Ioo 0 m) ∧
      Tendsto (raw.r h · y) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧ Tendsto (raw.r h · y) (𝓝[<] m) atTop) ∧
    ContDiffOn ℝ 4 (fun p : ℝ × R3 => raw.r h p.1 p.2) {p | p.1 ∈ Ioo 0 m} ∧
    (∀ u ∈ Ioo 0 m, ∀ y,
      let r := raw.r h u y
      let roots := {t : ℝ | 0 < t ∧ raw.M h y t = u}
      -- On interior charges the root set for sInf is a nonempty, bounded-below singleton.
      roots = {r} ∧ roots.Nonempty ∧ BddBelow roots ∧ 0 < r ∧ raw.M h y r = u ∧ 0 < raw.P h y r ∧
      HasDerivAt (fun s => raw.r h s y) (raw.P h y r)⁻¹ u ∧
      HasGradientAt (raw.r h u) (-(raw.P h y r)⁻¹ • raw.V h y r) y ∧
      (u / C) ^ (1 / 3 : ℝ) ≤ r ∧ ‖∇ (raw.r h u) y‖ < 1 ∧ raw.sigma h u y ∈ Ioc 0 1) ∧
    (∀ u ∈ Ioo 0 m, ContDiff ℝ 4 (raw.q h u)) ∧
    (∀ y, raw.q h 0 y = 0 ∧ raw.S h 0 y = h y) ∧
    (∀ s, m ≤ s → ∀ y, raw.q h s y = 0 ∧ raw.S h s y = 0) ∧
    Measurable (fun p : ℝ × R3 => raw.q h p.1 p.2) ∧ Measurable (fun p : ℝ × R3 => raw.S h p.1 p.2) ∧
    (∀ u y, raw.S h u y ∈ Icc 0 C) ∧
    (∀ a ∈ Ioo 0 m, ∀ R : ℝ, 1 ≤ R → 3*A/(5*R^5) < a → ∀ s, a ≤ s → ∀ y,
      raw.q h s y ≤ qBound C a R / (1 + ‖y‖) ∧ ‖∇ (raw.q h s) y‖ ≤ raw.q h s y ^ 2) ∧
    (∀ a b R : ℝ, 0 < a → a ≤ b → b < m → 1 ≤ R → 3*A/(5*R^5) < min a (m-b) →
      ∀ s ∈ Icc a b, ∀ y, |raw.r h s y - ‖y‖| ≤ R)

/-- L4 (4.1). Fiberwise and joint change of variables, with extended nonnegative and signed versions. -/
def L4SubstitutionStatement : Prop :=
  ∀ {h : R3 → ℝ} {C A : ℝ}, PositiveDensity h C A →
    let m := raw.mass h
    let pos := Ioi (0 : ℝ)
    let charges := Ioo 0 m
    let dst := (volume.restrict charges).prod ν
    (∀ θ : R3 × ℝ → ℝ≥0∞, Measurable ((univ ×ˢ pos).indicator θ) →
      let pull := fun p : ℝ × R3 => θ (p.2, raw.r h p.1 p.2)
      let src := fun p : R3 × ℝ => θ p * ENNReal.ofReal (raw.P h p.1 p.2)
      Measurable ((charges ×ˢ univ).indicator pull) ∧
      (∀ y, (∫⁻ t in pos, src (y,t)) = ∫⁻ s in charges, pull (s,y)) ∧
      (∫⁻ p, src p ∂raw.cylinder) = ∫⁻ p, pull p ∂dst) ∧
    (∀ θ : R3 × ℝ → ℝ, Measurable ((univ ×ˢ pos).indicator θ) →
      let pull := fun p : ℝ × R3 => θ (p.2, raw.r h p.1 p.2)
      let src := fun p : R3 × ℝ => θ p * raw.P h p.1 p.2
      -- Joint integrability gives the signed fiber equality only almost everywhere.
      (∀ y, (IntegrableOn (fun t => src (y,t)) pos ↔ IntegrableOn (fun s => pull (s,y)) charges) ∧
        (IntegrableOn (fun t => src (y,t)) pos →
          (∫ t in pos, src (y,t)) = ∫ s in charges, pull (s,y))) ∧
      (Integrable src raw.cylinder ↔ Integrable pull dst) ∧
      (Integrable src raw.cylinder → (∫ p, src p ∂raw.cylinder) = (∫ p, pull p ∂dst) ∧
        ∀ᵐ y ∂ν, Integrates (volume.restrict pos) (fun t => src (y,t)) (∫ s in charges, pull (s,y)) ∧
          IntegrableOn (fun s => pull (s,y)) charges))

/-- The two uniform spatial bounds used in both parts of whole-space Green. -/
def FieldDecay (U : R3 → ℝ) (a b : ℝ) : Prop :=
  ∀ y, |U y| ≤ a / (1 + ‖y‖) ∧ ‖∇ U y‖ ≤ b / (1 + ‖y‖) ^ 2

/-- One genuine weak Poisson pairing in the raw normalization. -/
def WeakPair (U k w : R3 → ℝ) : Prop :=
  Integrable (k * w) ν ∧ Integrates ν (fun y => inner ℝ (∇ U y) (∇ w y)) (3 * ∫ y, k y * w y ∂ν)

/-- L5. Decaying classical representation and the separate compact-to-decaying weak test extension. -/
def L5Statement : Prop :=
  ∀ {U : R3 → ℝ} {a b : ℝ}, ContDiff ℝ 1 U → FieldDecay U a b →
    (∀ {k : R3 → ℝ}, ContDiff ℝ 2 U → (∀ y, k y = -OneSided.S.testLaplacian U y / 3) →
      Integrable k ν → (∃ B : ℝ, ∀ᵐ y ∂ν, |k y| ≤ B) →
      CoulombFinite raw k ∧ U = raw.pot k ∧ ∀ w, ContDiff ℝ 1 w → HasCompactSupport w → WeakPair U k w) ∧
    (∀ {k : R3 → ℝ}, Integrable k ν → (∀ w, ContDiff ℝ 1 w → HasCompactSupport w → WeakPair U k w) →
      (∀ w d₀ d₁, ContDiff ℝ 1 w → FieldDecay w d₀ d₁ → WeakPair U k w) ∧
      -- The weak C¹ identity uses an independently supplied integrable source.
      ((∃ B : ℝ, ∀ᵐ y ∂ν, |k y| ≤ B) → U = raw.pot k → CoulombFinite raw k ∧
        MemLp (∇ U) 2 ν ∧ Integrable (fun y => ‖∇ U y‖ ^ 2) ν ∧
        raw.energy k = (1 / 6) * ∫ y, ‖∇ U y‖ ^ 2 ∂ν))

/-- The two constants `C*j` in the uniform potential and gradient decay, used only at `j=1,2`. -/
def greenBound (m A : ℝ) (j : ℕ) : ℝ := 3 ^ j * (m + 3*A/(3-(j:ℝ)))

/-- L6. Stopped Poisson equation, source mass, charge representation and uniform spatial bounds. -/
def L6Statement : Prop :=
  -- The potential uses u ≥ 0 and positive radii. Each charge and radial integral has a finiteness clause.
  ∀ {h : R3 → ℝ} {C A : ℝ}, PositiveDensity h C A →
    let m := raw.mass h
    Measurable (fun p : ℝ × R3 => raw.psi h p.1 p.2) ∧
    Measurable (fun p : ℝ × R3 => ∇ (raw.psi h p.1) p.2) ∧
    ∀ u : ℝ, 0 ≤ u → ContDiff ℝ 2 (raw.U h u) ∧
      Integrates ν (raw.S h u) (max (m-u) 0) ∧
      CoulombFinite raw (h - raw.S h u) ∧ raw.U h u = raw.pot (h - raw.S h u) ∧
      FieldDecay (raw.U h u) (greenBound m A 1) (greenBound m A 2) ∧
      ∀ y, IntegrableOn (fun t => min (raw.M h y t) u / t ^ 2) (Ioi 0) ∧
        -OneSided.S.testLaplacian (raw.psi h u) y = 2 * (h y - raw.S h u y) ∧
        IntegrableOn (fun s => raw.q h s y) (Ioo 0 (min u m)) ∧
        raw.psi h u y = (2 / 3) * (∫ s in Ioo 0 (min u m), raw.q h s y) ∧
        raw.psi h u y ∈ Icc 0 (C ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ)) ∧
        (u ∈ Ioo 0 m → HasDerivAt (fun s => raw.psi h s y) ((2/3) * raw.q h u y) u ∧
          IntegrableOn (sphereMoment h y) (Ioo 0 (raw.r h u y)) ∧
          ∇ (raw.psi h u) y = (2 : ℝ) • ∫ t in Ioo 0 (raw.r h u y), sphereMoment h y t) ∧
        -- At and above the mass, integrate over all positive radii.
        (m ≤ u → raw.psi h u y = (2/3) * raw.pot h y ∧ IntegrableOn (sphereMoment h y) (Ioi 0) ∧
          ∇ (raw.psi h u) y = (2 : ℝ) • ∫ t in Ioi (0 : ℝ), sphereMoment h y t)

/-- A chosen `L²` vector has the specified genuine representative. This excludes the fallback of `Units.field`. -/
def Represents (k : Units) (z : k.Field) (g : R3 → R3) : Prop :=
  MemLp g 2 k.space ∧ (fun y => z y) =ᵐ[k.space] g

/-- Positive-radius density in the superlevel mass identity (9.1). -/
def superMass (h : R3 → ℝ) (u : ℝ) (p : R3 × ℝ) : ℝ := max (raw.M h p.1 p.2 - u) 0 / p.2 ^ 5

/-- L7. Strong derivative through `m`, both scalar formulas, endpoint rates and the Jensen bound. -/
def L7Statement : Prop :=
  -- Represents certifies both L² fields. The scalar and product integrability clauses guard (7.1).
  ∀ {h : R3 → ℝ} {C A : ℝ}, PositiveDensity h C A →
    let m := raw.mass h
    let z := raw.Z h
    let b₁ := raw.B1 h
    let b₂ := raw.B h
    ContinuousOn z (Ici 0) ∧ ContDiffOn ℝ 1 z (Ioi 0) ∧ z 0 = 0 ∧
    ContinuousOn b₁ (Ici 0) ∧ ContinuousOn b₂ (Ici 0) ∧ b₁ 0 = 0 ∧ b₂ 0 = 0 ∧
    ContDiffOn ℝ 1 b₁ (Ioi 0) ∧ ContDiffOn ℝ 2 b₂ (Ioi 0) ∧
    (∀ u, m ≤ u → z u = z m ∧ b₁ u = b₁ m ∧ b₂ u = b₂ m) ∧
    (∀ u, 0 ≤ u → Represents raw (z u) (∇ (raw.psi h u)) ∧
      Integrable (fun y => h y * raw.psi h u y) ν ∧ Integrable (raw.bKernel h u) raw.cylinder ∧
      ‖z u‖ ^ 2 ≤ 2 * m * C ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ)) ∧
    (∀ u ∈ Icc 0 m, ‖z m - z u‖ ^ 2 ≤ (10/3) * C ^ (1 / 3 : ℝ) * (m-u) ^ (5 / 3 : ℝ)) ∧
    (∀ u, 0 < u →
      Represents raw (raw.field (∇ (raw.q h u))) (∇ (raw.q h u)) ∧
      HasDerivAt z ((2/3 : ℝ) • raw.field (∇ (raw.q h u))) u ∧
      Integrable (fun y => raw.q h u y * raw.S h u y) ν ∧ Integrable (superMass h u) raw.cylinder ∧
      Integrable (fun y => raw.q h u y ^ 4) ν ∧
      HasDerivAt b₁ ((2/3) * ∫ y, raw.q h u y * raw.S h u y ∂ν) u ∧
      HasDerivAt b₂ ((8/9) * ∫ p, superMass h u p ∂raw.cylinder) u ∧
      HasDerivAt (deriv b₂) ((-2/9) * ∫ y, raw.q h u y ^ 4 ∂ν) u ∧
      0 < b₂ u ∧ b₂ u ≤ raw.power h * u ^ (2 / 3 : ℝ))

/-- L9. Identification of the scalar curves `B₁ = B₂` and derivative bounds on `B`. -/
def L9Statement : Prop :=
  ∀ {h : R3 → ℝ} {C A : ℝ}, PositiveDensity h C A →
    let b := raw.B h
    EqOn (raw.B1 h) b (Ici 0) ∧ ContDiffOn ℝ 2 b (Ioi 0) ∧
    (∀ u, 0 < u → Integrable (superMass h u) raw.cylinder ∧ Integrable (raw.q h u * raw.S h u) ν ∧
      4 * (∫ p, superMass h u p ∂raw.cylinder) = 3 * (∫ y, raw.q h u y * raw.S h u y ∂ν) ∧
      b u ∈ Ioc 0 (raw.power h * u ^ (2 / 3 : ℝ)) ∧ deriv b u ∈ Icc 0 (raw.power h * u ^ (-(1/3) : ℝ)) ∧ d2 b u ≤ 0)

/-- L10. Darboux wave inequality `0 ≤ H ≤ B` and spatial integrability of `hKernel`. -/
def L10Statement : Prop :=
  ∀ {h : R3 → ℝ} {C A : ℝ}, PositiveDensity h C A →
    Measurable (raw.H h) ∧ (∀ u, 0 ≤ u → raw.H h u ∈ Icc 0 (raw.B h u)) ∧
    ∀ u ∈ Ioo 0 (raw.mass h), Integrable (raw.hKernel h u) ν

/-- L11. Curvature and the precise concavity, differentiability and normalization of `B^(3/2)`. -/
def L11Statement : Prop :=
  -- The curvature denominators B and φ are strictly positive at every charge where they occur.
  ∀ {h : R3 → ℝ} {C A : ℝ}, PositiveDensity h C A →
    let b := raw.B h
    let φ := raw.phi h
    ContinuousOn φ (Ici 0) ∧ ContDiffOn ℝ 2 φ (Ioi 0) ∧ MonotoneOn φ (Ici 0) ∧ ConcaveOn ℝ (Ici 0) φ ∧ φ 0 = 0 ∧
    (∀ u, 0 < u → 0 < b u ∧ 0 < φ u ∧ φ u ≤ raw.power h ^ (3 / 2 : ℝ) * u ∧
      ‖deriv (raw.Z h) u‖ ^ 2 + (deriv b u) ^ 2 / b u ≤ -2 * d2 b u ∧
      ‖deriv (raw.Z h) u‖ ^ 2 ≤ (4/3) * (-d2 φ u) / φ u ^ (1 / 3 : ℝ)) ∧
    (∀ u ∈ Ioo 0 (raw.mass h),
      let g := fun y => raw.q h u y ^ 4 * raw.sigma h u y
      Integrable g ν ∧ -2 * d2 b u - ‖deriv (raw.Z h) u‖ ^ 2 = (4/9) * ∫ y, g y ∂ν)

/-- Interior integrand for the third derivative of `B` in (11a.1). -/
def thirdKernel (h : R3 → ℝ) (u : ℝ) (y : R3) : ℝ := raw.q h u y ^ 7 / sphereMean h y (raw.r h u y)

/-- L11a. The third derivative and both local-in-charge, spatially integrable majorants in (11a.2). -/
def L11aStatement : Prop :=
  -- Interior sphere means are positive. The tail branch has ‖y‖ > 2R+2 and positive cap minimum.
  ∀ {h : R3 → ℝ} {C A : ℝ}, PositiveDensity h C A →
    let m := raw.mass h
    let b := raw.B h
    ContDiffOn ℝ 3 b (Ioo 0 m) ∧
    (∀ u ∈ Ioo 0 m, (∀ y, 0 < sphereMean h y (raw.r h u y)) ∧ Integrable (thirdKernel h u) ν ∧
      HasDerivAt (d2 b) ((8/27) * ∫ y, thirdKernel h u y ∂ν) u ∧ 0 < d3 b u) ∧
    ∀ a e R : ℝ, 0 < a → a ≤ e → e < m → 1 ≤ R → 3*A/(5*R^5) < min (a/2) ((m-e)/2) →
      let R₁ := 2*R + 2
      -- IsLeast supplies actual attained, positive minima without an unguarded sInf.
      ∃ i j : ℝ, IsLeast (h '' Metric.closedBall 0 (2*R₁+R)) i ∧ IsLeast (h '' Metric.closedBall 0 (R+1)) j ∧
        0 < i ∧ 0 < j ∧
        let g₂ := fun y : R3 => qBound C a R ^ 4 / (1+‖y‖)^4
        let g₃ := fun y : R3 => if ‖y‖ ≤ R₁ then (C/a) ^ (7/3 : ℝ) / i else 4/(j*(‖y‖-R)^5)
        Integrable g₂ ν ∧ Integrable g₃ ν ∧
        ∀ u ∈ Icc a e, ∀ y, raw.q h u y ^ 4 ≤ g₂ y ∧ thirdKernel h u y ≤ g₃ y

/-- L11b. Both consecutive-moment inequalities, with genuine first four weighted moments. -/
def L11bStatement : Prop :=
  -- The interior sphere mean is positive, and the weighted powers through degree three are integrable.
  ∀ {h : R3 → ℝ} {C A : ℝ}, PositiveDensity h C A → ∀ u ∈ Ioo 0 (raw.mass h),
    let b := raw.B h
    let X := fun y => raw.q h u y ^ 3 / sphereMean h y (raw.r h u y)
    (∀ y, 0 < sphereMean h y (raw.r h u y)) ∧ (∀ j : ℕ, j ≤ 3 → Integrable (fun y => X y ^ j * raw.hKernel h u y) ν) ∧
    0 < deriv b u ∧ (-2 * d2 b u - ‖deriv (raw.Z h) u‖ ^ 2) ^ 2 ≤ deriv b u * d3 b u ∧
    deriv b u ^ 3 ≤ b u ^ 2 * d3 b u

/-- L11c. Curvature majorization and monotonicity through the mass, up to the included endpoint one. -/
def L11cStatement : Prop :=
  -- The ratio uses 0 < u ≤ 1. L7 and L9 supply two derivatives at m. The third derivative is taken on the open interior.
  ∀ {h : R3 → ℝ} {C A : ℝ}, PositiveDensity h C A →
    let b := raw.B h
    let φ := raw.phi h
    let ratio := fun u => raw.v h u / u ^ (2 / 3 : ℝ)
    ContinuousOn (raw.vStar h) (Ioi 0) ∧ (∀ u, 0 < u → 0 < b u ∧ 0 ≤ raw.vStar h u) ∧
    (∀ u, raw.mass h ≤ u → raw.vStar h u = 0) ∧
    (∀ u ∈ Ioc (0 : ℝ) 1, ‖deriv (raw.Z h) u‖ ^ 2 ≤ raw.v h u ∧ 0 ≤ ratio u) ∧
    ContinuousOn ratio (Ioc 0 1) ∧ AntitoneOn ratio (Ioc 0 1) ∧ ContDiffOn ℝ 3 φ (Ioo 0 (raw.mass h)) ∧
    ∀ u ∈ Ioo 0 (raw.mass h), φ u * d3 φ u - deriv φ u * d2 φ u = (3/2) * (b u ^ 2 * d3 b u - deriv b u ^ 3) ∧
      0 ≤ φ u * d3 φ u - deriv φ u * d2 φ u

/-- The continuous representative and true Bochner FTC on every subinterval of `[0,1]`, including zero. -/
def IntervalPrimitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (z g : ℝ → E) : Prop :=
  ContinuousOn z (Icc 0 1) ∧ Integrable g du ∧
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → Integrates (volume.restrict (Ioo s t)) g (z t - z s)

/-- L12. Weighted derivative budget, unweighted `L¹` budget, and the Bochner FTC used in L17. -/
def L12Statement : Prop :=
  -- IntervalPrimitive gives Bochner integrability on subintervals beginning at zero, and both budgets are finite.
  ∀ {h : R3 → ℝ} {C A : ℝ}, PositiveDensity h C A →
    let g := raw.GZ h
    let e := fun u : ℝ => u ^ (2 / 3 : ℝ) * ‖g u‖ ^ 2
    IntervalPrimitive (raw.Z h) g ∧ Integrable e du ∧ (∫ u, e u ∂du) ≤ (4/3) * raw.power h ∧
    Integrable (fun u => ‖g u‖) du ∧ (∫ u, ‖g u‖ ∂du) ≤ 2 * Real.sqrt (raw.power h) ∧
    g 0 = 0 ∧ ∀ u, raw.mass h ≤ u → g u = 0

/-- L13's common probability law and smooth cutoffs, before choosing a spatial density. -/
def L13LawStatement : Prop :=
  -- The actual L¹ bulk and cutoff laws guard every interval primitive, including the trace at u ≤ 0 (referee fix B).
  Integrates volume bulkLaw 1 ∧ IsProbabilityMeasure chargeMeasure ∧ chargeMeasure (Ioo 0 1) = 1 ∧
  (∀ u, 0 ≤ bulkLaw u) ∧ ContDiffOn ℝ 1 (primF bulkLaw) (Ioi 0) ∧
  (∀ u ∈ Icc (0 : ℝ) 1, primF bulkLaw u = (3/2) * u ^ (1 / 3 : ℝ) - u/2) ∧
  (∀ u, 1 ≤ u → primF bulkLaw u = 1) ∧ (∀ u, 0 ≤ u → primF bulkLaw u ∈ Icc 0 (min 1 ((3/2) * u ^ (1 / 3 : ℝ)))) ∧
  (∀ j, Integrable (OneSided.S.bulkCutoffLaw j).f volume ∧
    ContDiff ℝ 3 (OneSided.S.bulkCutoffLaw j).f ∧
    (OneSided.S.bulkCutoffLaw j).δ = ((j : ℝ) + 4)⁻¹ ∧
    ∀ u, (OneSided.S.bulkCutoffLaw j).f u ∈ Icc 0 (bulkLaw u)) ∧
  (∀ u, Monotone (fun j => (OneSided.S.bulkCutoffLaw j).f u) ∧
    Tendsto (fun j => (OneSided.S.bulkCutoffLaw j).f u) atTop (𝓝 (bulkLaw u)) ∧
    Monotone (fun j => primF (OneSided.S.bulkCutoffLaw j).f u) ∧
    Tendsto (fun j => primF (OneSided.S.bulkCutoffLaw j).f u) atTop (𝓝 (primF bulkLaw u)))

/-- Off-diagonal site gradient in the orientation `ω=(x−y)/|x−y|`, as in (13.1). -/
def SiteGradient (h : R3 → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x y : R3, x ≠ y →
    let d := ‖x-y‖
    let ω := d⁻¹ • (x-y)
    let m := raw.M h y d
    HasGradientAt (sitePot (raw.dxDensity h) f x)
      ((primF f m / d ^ 2) • ω + (3*d*f m) • (sphereMoment h y d - sphereMean h y d • ω)) y

/-- L13. Pooled admissibility, legitimate cutoff trials including their tails, and all four expressions for `Q`. -/
def L13Statement : Prop :=
  ∀ {h : R3 → ℝ} {C A : ℝ}, PositiveDensity h C A →
    let m := raw.mass h
    let b := raw.pool h
    let w := sitePot (raw.dxDensity h)
    Measurable b ∧ AdmissibleBg (raw.dxDensity b) ∧ (∀ y, b y ∈ Icc 0 C) ∧
    (∀ y, Integrable (fun u => bulkLaw u * raw.S h u y) du) ∧
    Integrable (fun p : ℝ × R3 => bulkLaw p.1 * raw.S h p.1 p.2) (Measure.prod du ν) ∧
    Integrable (fun u => bulkLaw u * max (m-u) 0) du ∧
    Integrates ν (fun y => |b y|) (∫ u, bulkLaw u * max (m-u) 0 ∂du) ∧ oneNorm ν b ≤ m ∧
    SiteGradient h bulkLaw ∧
    (∀ x, w bulkLaw x x = 0 ∧ Tendsto (w bulkLaw x) (𝓝[≠] x) (𝓝 ((3/2) * h x ^ (1/3 : ℝ)))) ∧
    (∀ j : ℕ,
      let f := (OneSided.S.bulkCutoffLaw j).f
      ContDiff ℝ 2 (fun p : R3 × R3 => w f p.1 p.2) ∧ SiteGradient h f ∧
      (∀ x y, w f x y ∈ Icc 0 ‖x-y‖⁻¹ ∧ (‖x-y‖ < (1 / (((j:ℝ)+4)*C)) ^ (1/3 : ℝ) → w f x y = 0)) ∧
      (∀ x, MemLp (∇ (w f x)) 2 ν ∧ Integrable (fun y => ‖∇ (w f x) y‖ ^ 2) ν ∧
        ∃ κ : ℝ, IsLeast (h '' Metric.closedBall x 2) κ ∧ 0 < κ ∧ ∀ y, 2 ≤ ‖x-y‖ →
          κ ≤ raw.M h y ‖x-y‖ ∧ ‖∇ (w f x) y‖ ≤ (1 + A*(1+‖x‖)^8 * κ ^ (-(2/3) : ℝ) / 140) / ‖x-y‖^2)) ∧
    (∀ y,
      -- Q uses the bulk trial only in a residual. Its diagonal value is zero and (13.1) uses x ≠ y.
      Integrable (fun x => h x * (‖x-y‖⁻¹ - w bulkLaw x y)) ν ∧
      IntegrableOn (fun s => (1-primF bulkLaw s) * raw.q h s y) (Ioo 0 m) ∧
      Integrable (fun u => bulkLaw u * raw.psi h u y) du ∧
      Integrable (fun x => (h x - b x) * ‖y-x‖⁻¹) ν ∧
      raw.Q h y = (∫ s in Ioo 0 m, (1-primF bulkLaw s) * raw.q h s y) ∧
      raw.Q h y = (3/2) * (∫ u, bulkLaw u * raw.psi h u y ∂du) ∧ raw.Q h y = raw.pot (h-b) y)

/-- Site-gradient energy density on the spatial product. -/
def siteSquare (h : R3 → ℝ) (f : ℝ → ℝ) (p : R3 × R3) : ℝ :=
  h p.1 * ‖∇ (sitePot (raw.dxDensity h) f p.1) p.2‖ ^ 2

/-- The integrability of all three signed charge terms before angular cancellation. -/
def AngularIntegrable (h : R3 → ℝ) (f : ℝ → ℝ) : Prop :=
  let μ := (volume.restrict (Ioo 0 (raw.mass h))).prod ν
  Integrable (fun p : ℝ × R3 => primF f p.1 ^ 2 * raw.q h p.1 p.2 ^ 4) μ ∧
  Integrable (fun p : ℝ × R3 => primF f p.1 * f p.1 * raw.q h p.1 p.2 * raw.S h p.1 p.2) μ ∧
  Integrable (fun p : ℝ × R3 => f p.1 ^ 2 * raw.hKernel h p.1 p.2) μ

/-- L14. Exact cutoff square and uniform bulk bound. The charge boundary is `m`, also when `m>1`. -/
def L14Statement : Prop :=
  -- AngularIntegrable precedes cancellation. Only weighted bulk squares are integrated at charge zero.
  ∀ {h : R3 → ℝ} {C A : ℝ}, PositiveDensity h C A →
    let H := raw.H h
    let B := raw.B h
    Integrable (fun u => bulkLaw u ^ 2 * H u) du ∧ Integrable (fun u => bulkLaw u ^ 2 * B u) du ∧
    (∀ j : ℕ,
      let f := (OneSided.S.bulkCutoffLaw j).f
      AngularIntegrable h f ∧ Integrable (siteSquare h f) (Measure.prod ν ν) ∧ Integrable (fun u => f u ^ 2 * H u) du ∧
      (1/6) * (∫ p, siteSquare h f p ∂(Measure.prod ν ν)) = (3/2) * (∫ u, f u ^ 2 * H u ∂du) ∧
      (3/2) * (∫ u, f u ^ 2 * H u ∂du) ≤ (3/2) * (∫ u, bulkLaw u ^ 2 * H u ∂du)) ∧
    (3/2) * (∫ u, bulkLaw u ^ 2 * H u ∂du) ≤ (3/2) * (∫ u, bulkLaw u ^ 2 * B u ∂du)

/-- Bulk-law site-gradient energy identity and cutoff convergence. -/
def L14BulkStatement : Prop :=
  ∀ {h : R3 → ℝ} {C A : ℝ}, PositiveDensity h C A →
    let μ := Measure.prod ν ν
    let energy := fun f : ℝ → ℝ => (1/6 : ℝ) * ∫ p, siteSquare h f p ∂μ
    let seq := fun j => energy (OneSided.S.bulkCutoffLaw j).f
    μ {p : R3 × R3 | p.1 = p.2} = 0 ∧ AngularIntegrable h bulkLaw ∧
    Integrable (siteSquare h bulkLaw) μ ∧ (∀ j, Integrable (siteSquare h (OneSided.S.bulkCutoffLaw j).f) μ) ∧
    Integrable (fun u => bulkLaw u ^ 2 * raw.H h u) du ∧
    energy bulkLaw = (3/2) * (∫ u, bulkLaw u ^ 2 * raw.H h u ∂du) ∧
    Monotone seq ∧ Tendsto seq atTop (𝓝 (energy bulkLaw))

/-- Scalar integrand shared literally by L15 and L16. Its bulk singularity is multiplied by `B`. -/
def bulkTerm (h : R3 → ℝ) (u : ℝ) : ℝ := (bulkLaw u + bulkLaw u ^ 2) * raw.B h u

/-- L15. Analytic properties of the pooled residual potential `Q`, its weak Poisson equation,
Dirichlet energy, and `L²` mean representation. -/
def L15Statement : Prop :=
  ∀ {h : R3 → ℝ} {C A : ℝ}, PositiveDensity h C A →
    let b := raw.pool h
    let Q := raw.Q h
    let z := raw.Z h
    AdmissibleBg (raw.dxDensity b) ∧ Integrable (bulkTerm h) du ∧
    Integrable z chargeMeasure ∧ Integrable (fun u => ‖z u‖ ^ 2) chargeMeasure ∧
    ContDiff ℝ 1 Q ∧ FieldDecay Q (greenBound (raw.mass h) A 1) (greenBound (raw.mass h) A 2) ∧
    Represents raw ((3/2 : ℝ) • ∫ u, z u ∂chargeMeasure) (∇ Q) ∧
    (∀ w, ContDiff ℝ 1 w → HasCompactSupport w → WeakPair Q (h-b) w) ∧
    Integrable (fun y => ‖∇ Q y‖ ^ 2) ν ∧ raw.energy (h-b) = (1/6) * (∫ y, ‖∇ Q y‖ ^ 2 ∂ν) ∧
    Integrable (h*Q) ν ∧ Integrable (b*Q) ν

/-- L16. Euler deficit on all positive charges, weighted budget and the exact polynomial credit. -/
def L16Statement : Prop :=
  -- The Euler charge is positive. The integral formula for W uses u ≥ t > 0. Both sides of (16.1) are finite.
  ∀ {h : R3 → ℝ} {C A : ℝ}, PositiveDensity h C A →
    let I := raw.power h
    let v := raw.v h
    (3/2) * (∫ u, bulkTerm h u ∂du) ≤ (9/10) * I - (3/8) * (∫ t, W t * v t ∂du) ∧
    Integrable (bulkTerm h) du ∧ Integrable (fun t => W t * v t) du ∧
    (∀ u : ℝ, 0 < u →
      let e := fun t : ℝ => t ^ (1 / 3 : ℝ) * (1-t/u) * v t
      IntegrableOn e (Ioo 0 u) ∧ u ^ (2 / 3 : ℝ) / 2 * (∫ t in Ioo 0 u, e t) ≤ I*u ^ (2 / 3 : ℝ) - raw.B h u) ∧
    Integrable (fun t => t ^ (1 / 3 : ℝ) * v t) du ∧ (∫ t, t ^ (1 / 3 : ℝ) * v t ∂du) ≤ 4*I ∧
    ContinuousOn W (Icc 0 1) ∧ W 0 = 0 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, W t ∈ Icc 0 ((6/5)*t ^ (1 / 3 : ℝ))) ∧
    (∀ t ∈ Ioc (0 : ℝ) 1,
      let e := fun u : ℝ => (bulkLaw u + bulkLaw u ^ 2) * u ^ (2 / 3 : ℝ) * (1-t/u)
      IntegrableOn e (Ioo t 1) ∧ W t = 2*t ^ (1 / 3 : ℝ) * (∫ u in Ioo t 1, e u))

/-- L17. General Hilbert-space variance estimate (1-anchor Hardy–Poincaré). -/
def L17Statement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (z g : ℝ → E), IntervalPrimitive z g → ∀ τ : ℝ → ℝ, ContDiffOn ℝ 1 τ (Icc 0 1) →
    (∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv τ t) →
    let μ := chargeMeasure
    let e := fun t => K τ t * ‖g t‖ ^ 2
    Integrable z μ ∧ Integrable (fun u => ‖z u‖ ^ 2) μ ∧
    (Integrable e du → variance z ≤ ∫ t, e t ∂du)

/-- Coordinate `T` and centered variance kernel `K T` regularity and bounds (Lemma S7 and Proposition S8 of the Supplemental Material). -/
def CoordinateStatement : Prop :=
  ContDiffOn ℝ 1 T (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, 1 / 12 ≤ deriv T t) ∧
  T (1 / 64) = 1 / 768 ∧ deriv T (1 / 64) = 1 / 12 ∧ Integrates chargeMeasure T (149197 / 6881280) ∧
  ContinuousOn (K T) (Icc 0 1) ∧ K T 0 = 0 ∧ K T 1 = 0 ∧
  (∀ t ∈ Icc (0 : ℝ) 1, K T t ∈ Icc 0 (12 * coordMean T * primF bulkLaw t) ∧
    12 * coordMean T * primF bulkLaw t ≤ 18 * coordMean T * t ^ (1 / 3 : ℝ))

/-- The physical unit length is strictly positive. -/
theorem c_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _

/-- Exact Lebesgue-density conversion used in the sphere flux and Poisson normalization. -/
theorem c_cubed : c ^ 3 = 3 / (4 * Real.pi) := by
  unfold c
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity : 0 ≤ 3 / (4 * Real.pi))]
  norm_num

end
end LiebOxford.Blueprint.C0
