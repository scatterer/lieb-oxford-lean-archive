import LO_C0_Final
import LO_T2_A_Arith

/-!
# Theorem 2 by the Observation-Centred Overlap Count: Statements and Reduction

Builds directly on the unified Theorem 1 foundations (`LO_C0_Final`, `LO_T2_A_Arith`) using the
unified stability split `α = 199 / 200`, `λ₁ = 1 / 20000`, `λ₂ = 99 / 20000`:
- defines the stability sets `𝒢`, `ℋ`, occupancy count `K`, and packing mass `M`;
- states the geometric lemmas (`T2OPackingStatement`, `T2OWeightStatement`,
  `T2OVariationStatement`) and analytic/many-body lemmas (`T2OOccupancyStatement`,
  `T2OGlobalTestStatement`, `T2OPerChargeStatement`, `T2OGainStatement`);
- proves the reduction `liebOxford_T2O_of : T2OGainStatement → LiebOxfordUpperBound
  (9 / (10 c) - 4835975862049408 / 10 ^ 38)`.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Gradient
open LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2

namespace LiebOxford.Blueprint.T2O

noncomputable section

local notation "ν" => Units.raw.space
local notation "du" => (volume.restrict (Ioo (0 : ℝ) 1))

/-! ## Constants -/

/-- The certified physical decrement, `3·10⁻²³ / c₊` rounded down to 16 digits. -/
def oDelta : ℝ := 4835975862049408 / 10 ^ 38

/-- The raw decrement delivered by the gain lemma. -/
def oRawDelta : ℝ := 3 / 10 ^ 23

/-- Euler fraction kept as the first stability term `𝒟₁` (`λ₁ = 1 / 20000`). -/
def oLambdaOne : ℝ := t2LambdaOne

/-- Euler fraction kept as the second stability term `𝒟₂` (`λ₂ = 99 / 20000`). -/
def oLambdaTwo : ℝ := t2LambdaTwo

/-- Tolerance of the radius-stability set `𝒢`. -/
def oEps : ℝ := 1 / 500

/-- Separation scale of the Blichfeldt weight, in units of the stopping radius. -/
def oA : ℝ := 199 / 200

/-- Tolerance of the packing set `ℋ`, equal to `2ε/(1-ε)`. -/
def oBeta : ℝ := 2 / 499

/-- Radius of the midpoint balls, in units of the stopping radius. -/
def oEll : ℝ := 9 / 10000

/-- Threshold of the global test on the Euler deficit. -/
def oTau : ℝ := 1 / 10 ^ 12

/-- Cube roots of the ends of the charge window. -/
def oZm : ℝ := 39 / 40
def oZp : ℝ := 993 / 1000

/-- The charge window `ℐ = [(39/40)³, (993/1000)³]`. -/
def oWindow : Set ℝ := Icc (oZm ^ 3) (oZp ^ 3)

/-- Constant of the radius-variation lemma, `25 · 100 / ε³`. -/
def oVarConst : ℝ := 312500000000

/-- Constant of the packing interchange (greedy family). -/
def oPackConst : ℝ := (3 / 2) ^ 3 * (1 + oBeta) ^ 7 / (oEll ^ 3 * (1 - oBeta) ^ 3)

/-- The residual floor `g(u) = 1 - F(u)` of a counted site. -/
def oGap (u : ℝ) : ℝ := 1 - primF bulkLaw u

/-- Overlap coefficient of the per-charge inequality. -/
def oCL (u : ℝ) : ℝ := 6 * oPackConst / oGap u ^ 2

/-! ## Unified stability terms -/

/-- The full Euler deficit `J = (9/10) I - (3/2) ∫ bulkTerm`. -/
def oEulerDeficit (h : R3 → ℝ) : ℝ := (9 / 10) * raw.power h - (3 / 2) * ∫ u, bulkTerm h u ∂du

/-- First stability term `𝒟₁ = λ₁ J`. -/
def oReserveOne (h : R3 → ℝ) : ℝ := oLambdaOne * oEulerDeficit h

/-- Second stability term `𝒟₂ = (λ₂/6) ∫∫ W(u) ‖∇q_u‖² dν du`. -/
def oReserveTwo (h : R3 → ℝ) : ℝ :=
  (oLambdaTwo / 6) * ∫ p, derivativeReserveKernel h p ∂(Measure.prod du ν)

/-! ## Abstract geometry of a radius function -/

/-- Points whose radius varies by at most `tol` (relatively) within distance `rad · r y`. -/
def stableSet (r : R3 → ℝ) (tol rad : ℝ) : Set R3 :=
  {y | ∀ z : R3, ‖z - y‖ ≤ rad * r y → |r z / r y - 1| ≤ tol}

/-- `𝒢`: tolerance `ε` within four radii. -/
def goodSet (r : R3 → ℝ) : Set R3 := stableSet r oEps 4

/-- `ℋ`: tolerance `β` within three half radii. -/
def packSet (r : R3 → ℝ) : Set R3 := stableSet r oBeta (3 / 2)

/-- Occupancy `K(z)`: number of sites strictly inside the sphere of radius `r z` about `z`. -/
def occCount {N : ℕ} (r : R3 → ℝ) (X : Config N) (z : R3) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun i : Fin N => ‖X i - z‖ < r z)).card : ℝ)

/-- Blichfeldt weight of a site `x` seen from `y`, support radius `√2 · a · r y`. -/
def packWeight (r : R3 → ℝ) (y x : R3) : ℝ :=
  blichfeldtWeight (Real.sqrt 2 * oA * r y) (y - x)

/-- Packing mass `M(y) = Σᵢ w_y(xᵢ)`. -/
def packMass {N : ℕ} (r : R3 → ℝ) (X : Config N) (y : R3) : ℝ :=
  ∑ i : Fin N, packWeight r y (X i)

/-! ## Open lemmas, cluster GEO -/

/-- Greedy packing at each point of `ℋ`, integrated against `r⁻⁴`. -/
def T2OPackingStatement : Prop :=
  ∀ (r : R3 → ℝ), Continuous r → (∀ y, 0 < r y) → ∀ {N : ℕ} (X : Config N),
    (∫⁻ y in packSet r, ENNReal.ofReal ((r y)⁻¹ ^ 4 * packMass r X y) ∂ν) ≤
      (∫⁻ y in packSet r, ENNReal.ofReal ((r y)⁻¹ ^ 4) ∂ν) +
        ENNReal.ofReal oPackConst *
          ∫⁻ z, ENNReal.ofReal ((r z)⁻¹ ^ 4 * max (occCount r X z - 1) 0) ∂ν

/-- The expected packing weight beats the occupancy on `𝒢` by the factor `27/25`. -/
def T2OWeightStatement : Prop :=
  ∀ (r : R3 → ℝ), Continuous r → (∀ y, 0 < r y) → ∀ x : R3,
    ENNReal.ofReal (27 / 25) *
        (∫⁻ y in goodSet r, ENNReal.ofReal ((r y)⁻¹ ^ 4 * (Metric.ball y (r y)).indicator 1 x) ∂ν) ≤
      ∫⁻ y in packSet r, ENNReal.ofReal ((r y)⁻¹ ^ 4 * packWeight r y x) ∂ν

/-- The radius-unstable set `𝒢ᶜ` is controlled by the gradient energy of `1 / r`. -/
def T2OVariationStatement : Prop :=
  ∀ (r : R3 → ℝ), ContDiff ℝ 1 r → (∀ y, 0 < r y) → (∀ y, ‖∇ r y‖ ≤ 1) →
    (∫⁻ y in (goodSet r)ᶜ, ENNReal.ofReal ((r y)⁻¹ ^ 4) ∂ν) ≤
      ENNReal.ofReal oVarConst * ∫⁻ y, ENNReal.ofReal (‖∇ (fun z => (r z)⁻¹) y‖ ^ 2) ∂ν

/-! ## Open lemmas, cluster LO -/

/-- Each counted non-winning site has residual gradient at least `g(u) q²`. -/
def T2OOccupancyStatement : Prop :=
  ∀ {h : R3 → ℝ} {cap decay : ℝ}, TrialDensity h cap decay →
    ∀ u ∈ oWindow, ∀ {N : ℕ}, 0 < N → ∀ X : Config N, Function.Injective X →
      ENNReal.ofReal (oGap u ^ 2 / 6) *
          (∫⁻ z, ENNReal.ofReal ((raw.r h u z)⁻¹ ^ 4 *
            max (occCount (raw.r h u) X z - 1) 0) ∂ν) ≤
        ENNReal.ofReal (overlapLoss h X)

/-- A small Euler deficit forces `∫ q_u⁴ ≥ (99/100) I` on the whole window. -/
def T2OGlobalTestStatement : Prop :=
  ∀ {h : R3 → ℝ} {cap decay : ℝ}, TrialDensity h cap decay →
    oEulerDeficit h < oTau * raw.power h →
    ∀ u ∈ oWindow, (99 / 100) * raw.power h ≤ ∫ y, raw.q h u y ^ 4 ∂ν

/-- Per-charge packing-overlap inequality. -/
def T2OPerChargeStatement : Prop :=
  ∀ {N : ℕ} {h : R3 → ℝ} {P : Measure (Config N)} {cap decay : ℝ},
    0 < N → PositiveDensity h cap decay → RawState P h →
    ∀ u ∈ oWindow,
      (1 - 25 / (27 * u)) * (∫ y, raw.q h u y ^ 4 ∂ν) ≤
        oVarConst * (∫ y, ‖∇ (raw.q h u) y‖ ^ 2 ∂ν) + oCL u * meanOverlap h P

/-- Uniform gain with the unified stability terms. -/
def T2OGainStatement : Prop :=
  ∀ {N : ℕ} {h : R3 → ℝ} {P : Measure (Config N)} {cap decay : ℝ},
    0 < N → PositiveDensity h cap decay → RawState P h →
    oRawDelta * raw.power h ≤ oReserveOne h + oReserveTwo h + meanOverlap h P

/-! ## Reduction -/

/-- `c < c₊` from the certified Machin enclosure (`LO_T2_A_Arith`). -/
theorem c_lt_cplus : c < 620350490899400017 / 10 ^ 18 := T2.A.c_lt_cplus

/-- The certified physical decrement is below `oRawDelta / c`. -/
theorem oDelta_lt : oDelta < oRawDelta / c := by
  rw [lt_div_iff₀ c_pos]
  have hc := c_lt_cplus
  have hpos : (0 : ℝ) < oDelta := by unfold oDelta; norm_num
  have hcert : oDelta * (620350490899400017 / 10 ^ 18) < oRawDelta := by
    unfold oDelta oRawDelta; norm_num
  nlinarith [mul_lt_mul_of_pos_left hc hpos]

/-- Trial energy bound with both stability terms `𝒟₁` and `𝒟₂`. -/
theorem oTwoSidedCost_le {h : R3 → ℝ} {cap decay : ℝ} (ht : TrialDensity h cap decay) :
    twoSidedCost h ≤ (9 / 10) * raw.power h - oReserveOne h - oReserveTwo h := by
  have htrial := (T2.A.trial ht).1
  have heuler := (C0.Z.l16_of C0.l9 C0.l11c ht.positive).1
  have hres := T2.A.reserves ht
  have hvar : variance (raw.Z h) ≤ t2Alpha * ∫ t, W t * raw.v h t ∂du := hres.2.1
  have hr2 : reserveTwo h ≤ (3 / 8) * t2LambdaTwo * ∫ t, W t * raw.v h t ∂du := hres.2.2.1
  have halpha : t2Alpha = 199 / 200 := rfl
  have hl1 : t2LambdaOne = 1 / 20000 := rfl
  have hl2 : t2LambdaTwo = 99 / 20000 := rfl
  rw [halpha] at hvar
  unfold reserveTwo at hr2
  rw [hl2] at hr2
  unfold oReserveOne oReserveTwo oEulerDeficit oLambdaOne oLambdaTwo
  rw [hl1, hl2]
  set X := ∫ u, bulkTerm h u ∂du
  set V := ∫ t, W t * raw.v h t ∂du
  set G := ∫ p, derivativeReserveKernel h p ∂(Measure.prod du ν)
  linarith only [htrial, heuler, hvar, hr2]

/-- Law-level bound with the unified stability terms and the overlap term. -/
theorem oLaw_bound {N : ℕ} {h : R3 → ℝ} {P : Measure (Config N)} {cap decay : ℝ}
    (hN : 0 < N) (hh : PositiveDensity h cap decay) (hState : RawState P h) :
    raw.energy h - pairEnergy P ≤
      (9 / 10) * raw.power h - oReserveOne h - oReserveTwo h - meanOverlap h P := by
  have ht := trialDensity_of_rawState hN hh hState
  have hcost := oTwoSidedCost_le ht
  have hov := T2.B.overlap_of T2.A.trial hN hh hState
  linarith only [hcost, hov.1, hov.2.1]

/-- Smooth raw `N`-body bound with the raw decrement `3·10⁻²³`, given the gain. -/
theorem smooth_T2O_raw_of (hgain : T2OGainStatement) :
    SmoothRawNBodyBound (9 / 10 - oRawDelta) := by
  intro N h P hN _hSmooth ⟨cap, decay, hh⟩ hState
  have hlaw := oLaw_bound hN hh hState
  have hg := hgain hN hh hState
  have hind : IndirectCoulomb P (raw.dxDensity h) = pairEnergy P - raw.energy h := rfl
  linarith only [hlaw, hg, hind]

/-- Smooth raw bound at the certified rational physical decrement. -/
theorem smooth_T2O_of (hgain : T2OGainStatement) :
    SmoothRawNBodyBound (9 / 10 - c * oDelta) := by
  intro N h P hN hSmooth ⟨cap, decay, hh⟩ hState
  have hraw := smooth_T2O_raw_of hgain N h P hN hSmooth ⟨cap, decay, hh⟩ hState
  have hcd : c * oDelta ≤ oRawDelta := by
    have hlt := (lt_div_iff₀ c_pos).mp oDelta_lt
    linarith only [hlt]
  have hpow_nn : 0 ≤ raw.power h :=
    integral_nonneg fun y => Real.rpow_nonneg (hh.pos y).le _
  have hcoeff : -((9 / 10 - c * oDelta) * raw.power h) ≤
      -((9 / 10 - oRawDelta) * raw.power h) := by
    nlinarith only [hcd, hpow_nn]
  exact hcoeff.trans hraw

/-- Conditional Theorem 2 by the observation-centred count:
`C_LO ≤ 9 / (10 c) - 4835975862049408 / 10 ^ 38`, given the gain lemma. -/
theorem liebOxford_T2O_of (hgain : T2OGainStatement) :
    LiebOxford.LiebOxfordUpperBound
      (9 / (10 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ))) - 4835975862049408 / 10 ^ 38) := by
  have hbound := T2.A.closure (smooth_T2O_of hgain)
  have heq : (9 / 10 - c * oDelta) / c =
      9 / (10 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ))) - 4835975862049408 / 10 ^ 38 := by
    have hc : c ≠ 0 := c_pos.ne'
    change (9 / 10 - c * oDelta) / c = 9 / (10 * c) - oDelta
    field_simp [hc]
  rwa [heq] at hbound

end

end LiebOxford.Blueprint.T2O
