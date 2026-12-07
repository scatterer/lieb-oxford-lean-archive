import LO_C0_Statement
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Shared Analytic Helpers for Cluster Y (L7–L12, L17)

Raw-measure conversions, radial integrability in `ℝ³`, `PositiveDensity` integrability,
`C¹` calculus for `step` / `lowerFace` / `upperFace`, nullity of ball-mass level sets,
`Represents` Hilbert-space lemmas, and the near/far Coulomb energy bound for L7.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal Gradient BigOperators
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.BlueprintVerify.StoppingRadiusReduction (ballMass ballMass_nonneg ballMass_measurable_prod)
open LiebOxford.Blueprint.OneSided

namespace LiebOxford.Blueprint.C0.Y
noncomputable section

open _root_.LiebOxford.Blueprint.C0.Units (raw)
local notation "ν" => Units.raw.space

/-! ### Raw measure conversions -/

lemma c_cubed_pos : (0 : ℝ) < c ^ 3 := pow_pos c_pos 3

lemma ofReal_c_cubed_ne_zero : ENNReal.ofReal (c ^ 3) ≠ 0 :=
  (ENNReal.ofReal_pos.mpr c_cubed_pos).ne'

lemma ofReal_c_cubed_ne_top : ENNReal.ofReal (c ^ 3) ≠ ⊤ :=
  ENNReal.ofReal_ne_top

lemma raw_space_eq : ν = ENNReal.ofReal (c ^ 3) • (volume : Measure R3) := rfl

lemma raw_fieldFactor_eq : raw.fieldFactor = 1 := rfl

lemma c_cubed_mul_four_pi : c ^ 3 * (4 * Real.pi) = 3 := by
  rw [c_cubed]
  field_simp [Real.pi_ne_zero]

lemma integral_raw_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : R3 → E) :
    (∫ y, f y ∂ν) = c ^ 3 • ∫ y, f y := by
  rw [raw_space_eq, integral_smul_measure, ENNReal.toReal_ofReal c_cubed_pos.le]

lemma integral_raw_eq_real (f : R3 → ℝ) :
    (∫ y, f y ∂ν) = c ^ 3 * ∫ y, f y := by
  simpa [smul_eq_mul] using integral_raw_eq f

lemma integrable_raw_iff {E : Type*} [NormedAddCommGroup E] {f : R3 → E} :
    Integrable f ν ↔ Integrable f volume := by
  rw [raw_space_eq, integrable_smul_measure ofReal_c_cubed_ne_zero ofReal_c_cubed_ne_top]

lemma ae_raw_iff {p : R3 → Prop} : (∀ᵐ y ∂ν, p y) ↔ ∀ᵐ y ∂volume, p y := by
  rw [raw_space_eq, ae_iff, ae_iff, smul_apply, smul_eq_mul, mul_eq_zero]
  simp [c_cubed_pos.not_ge]

instance instSigmaFiniteRawSpace : SigmaFinite (ENNReal.ofReal (c ^ 3) • (volume : Measure R3)) :=
  ⟨⟨{ set := fun n : ℕ => Metric.ball (0 : R3) n
      set_mem := fun _ => mem_univ _
      finite := fun n => by
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
      spanning := Metric.iUnion_ball_nat (0 : R3) }⟩⟩

instance instSigmaFiniteUnitsRawSpace : SigmaFinite Units.raw.space := instSigmaFiniteRawSpace

lemma ae_cylinder_pos : ∀ᵐ p : R3 × ℝ ∂raw.cylinder, 0 < p.2 := by
  unfold Units.cylinder
  exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)

/-! ### Radial integrability in `ℝ³` and `PositiveDensity` consequences -/

lemma integrable_one_add_norm_rpow {p : ℝ} (hp : 3 < p) :
    Integrable (fun y : R3 => (1 + ‖y‖) ^ (-p)) ν := by
  rw [integrable_raw_iff]
  let f : ℝ → ℝ := fun r => (1 + r) ^ (-p)
  change Integrable (fun y : R3 => f ‖y‖) volume
  rw [MeasureTheory.integrable_fun_norm_addHaar]
  have hdim : Module.finrank ℝ R3 - 1 = 2 := by simp
  rw [hdim]
  have hshift : IntegrableOn (fun r : ℝ => (1 + r) ^ (2 - p)) (Ioi (0 : ℝ)) volume := by
    have h1 : Integrable ((Ioi (1 : ℝ)).indicator fun u : ℝ => u ^ (2 - p)) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr
        (integrableOn_Ioi_rpow_of_lt (by linarith : 2 - p < -1) zero_lt_one)
    have h2 : Integrable ((Ioi (0 : ℝ)).indicator fun r : ℝ => (1 + r) ^ (2 - p)) volume := by
      refine (h1.comp_add_left (1 : ℝ)).congr (ae_of_all _ fun r => ?_)
      dsimp only
      by_cases hr : 0 < r
      · have h1r : 1 + r ∈ Ioi (1 : ℝ) := by rw [mem_Ioi]; linarith
        have h0r : r ∈ Ioi (0 : ℝ) := hr
        rw [indicator_of_mem h1r, indicator_of_mem h0r]
      · have h1r : 1 + r ∉ Ioi (1 : ℝ) := by rw [mem_Ioi]; linarith
        have h0r : r ∉ Ioi (0 : ℝ) := hr
        rw [indicator_of_notMem h1r, indicator_of_notMem h0r]
    exact (integrable_indicator_iff measurableSet_Ioi).mp h2
  have hmeas : Measurable (fun r : ℝ => r ^ 2 • f r) :=
    (measurable_id.pow_const 2).smul (((measurable_const (a := (1 : ℝ))).add measurable_id).pow_const (-p))
  refine hshift.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 < r := hr
  have h1r : 0 < 1 + r := by linarith
  dsimp only [f]
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (sq_nonneg r) (Real.rpow_nonneg h1r.le _))]
  calc
    r ^ 2 * (1 + r) ^ (-p) ≤ (1 + r) ^ 2 * (1 + r) ^ (-p) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0.le (by linarith) 2)
        (Real.rpow_nonneg h1r.le _)
    _ = (1 + r) ^ (2 - p) := by
      rw [← Real.rpow_natCast (1 + r) 2, ← Real.rpow_add h1r, sub_eq_add_neg, Nat.cast_ofNat]

lemma integrable_inv_one_add_norm_pow {n : ℕ} (hn : 4 ≤ n) :
    Integrable (fun y : R3 => ((1 + ‖y‖) ^ n)⁻¹) ν := by
  have hp : (3 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 3 < n)
  refine (integrable_one_add_norm_rpow hp).congr (ae_of_all _ fun y => ?_)
  dsimp only
  have h1y : 0 ≤ 1 + ‖y‖ := by positivity
  rw [Real.rpow_neg h1y, Real.rpow_natCast]

lemma integrable_const_div_one_add_norm_pow (K : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    Integrable (fun y : R3 => K / (1 + ‖y‖) ^ n) ν := by
  simpa only [div_eq_mul_inv] using (integrable_inv_one_add_norm_pow hn).const_mul K

lemma positiveDensity_integrable {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) :
    Integrable h ν := by
  refine (integrable_const_div_one_add_norm_pow A (n := 8) (by norm_num)).mono'
    hh.smooth.continuous.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have h0 := hh.decay_bound 0 (by norm_num) y
  rwa [norm_iteratedFDeriv_zero] at h0

lemma positiveDensity_mass_pos {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) :
    0 < raw.mass h := by
  unfold Units.mass
  rw [integral_pos_iff_support_of_nonneg (fun y => (hh.pos y).le) (positiveDensity_integrable hh)]
  have hsupp : Function.support h = univ := by
    ext y; simp [(hh.pos y).ne']
  rw [hsupp, raw_space_eq, smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos ofReal_c_cubed_ne_zero
    (lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : R3) zero_lt_one)
      (measure_mono (subset_univ _))).ne'

lemma positiveDensity_power_integrable {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) :
    Integrable (fun y => h y ^ (4 / 3 : ℝ)) ν := by
  have hm : Continuous (fun y => h y ^ (4 / 3 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4 / 3)).comp hh.smooth.continuous
  refine ((positiveDensity_integrable hh).const_mul (C ^ (1 / 3 : ℝ))).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have hy : 0 < h y := hh.pos y
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)]
  have hsplit : h y ^ (4 / 3 : ℝ) = h y ^ (1 / 3 : ℝ) * h y := by
    rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add hy, Real.rpow_one]
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hy.le (hh.bounded y) (by norm_num)) hy.le

lemma positiveDensity_power_pos {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) :
    0 < raw.power h := by
  unfold Units.power
  rw [integral_pos_iff_support_of_nonneg (fun y => Real.rpow_nonneg (hh.pos y).le _)
    (positiveDensity_power_integrable hh)]
  have hsupp : Function.support (fun y => h y ^ (4 / 3 : ℝ)) = univ := by
    ext y; simp [(Real.rpow_pos_of_pos (hh.pos y) _).ne']
  rw [hsupp, raw_space_eq, smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos ofReal_c_cubed_ne_zero
    (lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : R3) zero_lt_one)
      (measure_mono (subset_univ _))).ne'

/-! ### Nullity of fixed ball-mass level sets -/

lemma cylinder_level_measure_zero (h4 : L4Statement) {h : R3 → ℝ} {C A : ℝ}
    (hh : PositiveDensity h C A) (u : ℝ) :
    raw.cylinder {p : R3 × ℝ | raw.M h p.1 p.2 = u} = 0 := by
  have hmeas_dx : Measurable (raw.dxDensity h) :=
    hh.smooth.continuous.measurable.const_mul (c ^ 3)
  have hM_meas : Measurable (fun p : R3 × ℝ => raw.M h p.1 p.2) :=
    ballMass_measurable_prod hmeas_dx
  have hset_meas : MeasurableSet {p : R3 × ℝ | raw.M h p.1 p.2 = u} :=
    measurableSet_eq_fun hM_meas measurable_const
  unfold Units.cylinder
  rw [Measure.prod_apply hset_meas]
  have hfib : ∀ y : R3, (volume.restrict (Ioi (0 : ℝ))) {t : ℝ | raw.M h y t = u} = 0 := by
    intro y
    have hdx_int : Integrable (raw.dxDensity h) volume :=
      (integrable_raw_iff.mp (positiveDensity_integrable hh)).const_mul (c ^ 3)
    have hMy : Measurable (fun t : ℝ => raw.M h y t) :=
      (LiebOxford.BlueprintVerify.StoppingRadiusReduction.ballMass_continuous hdx_int y).measurable
    rw [Measure.restrict_apply (measurableSet_eq_fun hMy measurable_const)]
    have hsub : ({t : ℝ | raw.M h y t = u} ∩ Ioi (0 : ℝ)).Subsingleton := by
      intro t₁ ht₁ t₂ ht₂
      have hstrict := (h4 hh).1 y |>.1
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exact absurd (ht₁.1.trans ht₂.1.symm) (ne_of_lt (hstrict ht₁.2 ht₂.2 hlt))
      · rfl
      · exact absurd (ht₂.1.trans ht₁.1.symm) (ne_of_lt (hstrict ht₂.2 ht₁.2 hgt))
    exact hsub.measure_zero volume
  have hpre : (fun y : R3 => (volume.restrict (Ioi (0 : ℝ)))
      (Prod.mk y ⁻¹' {p : R3 × ℝ | raw.M h p.1 p.2 = u})) = fun _ => 0 :=
    funext fun y => hfib y
  rw [hpre, lintegral_zero]

/-- Indicator of a function continuous on a closed set is Borel measurable. -/
lemma measurable_indicator_of_continuousOn_isClosed {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {s : Set X} (hs : IsClosed s) {f : X → ℝ}
    (hf : ContinuousOn f s) : Measurable (s.indicator f) := by
  classical
  refine measurable_of_isOpen fun U hU => ?_
  have hpre : s.indicator f ⁻¹' U = (s ∩ f ⁻¹' U) ∪ if (0 : ℝ) ∈ U then sᶜ else ∅ := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hpre]
  have hsub : IsOpen ((Subtype.val : s → X) ⁻¹' (f ⁻¹' U)) :=
    hU.preimage (continuousOn_iff_continuous_domRestrict.mp hf)
  rw [isOpen_induced_iff] at hsub
  rcases hsub with ⟨V, hV, hVeq⟩
  have hinter : s ∩ f ⁻¹' U = s ∩ V := by
    ext x
    constructor
    · rintro ⟨hxs, hxf⟩
      have : (⟨x, hxs⟩ : s) ∈ (Subtype.val : s → X) ⁻¹' V := by
        rw [hVeq]; exact hxf
      exact ⟨hxs, this⟩
    · rintro ⟨hxs, hxV⟩
      have : (⟨x, hxs⟩ : s) ∈ (Subtype.val : s → X) ⁻¹' (f ⁻¹' U) := by
        rw [← hVeq]; exact hxV
      exact ⟨hxs, this⟩
  rw [hinter]
  refine (hs.measurableSet.inter hV.measurableSet).union ?_
  split_ifs
  · exact hs.measurableSet.compl
  · exact MeasurableSet.empty

/-! ### `Represents` Hilbert-space helpers -/

lemma represents_field {g : R3 → R3} (hg : MemLp g 2 ν) :
    Represents raw (raw.field g) g := by
  refine ⟨hg, ?_⟩
  unfold Units.field
  rw [dite_eq_left hg]
  exact hg.coeFn_toLp

lemma represents_inner_eq {z₁ z₂ : raw.Field} {g₁ g₂ : R3 → R3}
    (h₁ : Represents raw z₁ g₁) (h₂ : Represents raw z₂ g₂) :
    inner ℝ z₁ z₂ = ∫ y, inner ℝ (g₁ y) (g₂ y) ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h₁.2, h₂.2] with y hy1 hy2
  rw [hy1, hy2]

lemma represents_norm_sq_eq {z : raw.Field} {g : R3 → R3} (hz : Represents raw z g) :
    ‖z‖ ^ 2 = ∫ y, ‖g y‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, represents_inner_eq hz hz]
  exact integral_congr_ae (ae_of_all _ fun y => real_inner_self_eq_norm_sq (g y))

lemma represents_sub {z₁ z₂ : raw.Field} {g₁ g₂ : R3 → R3}
    (h₁ : Represents raw z₁ g₁) (h₂ : Represents raw z₂ g₂) :
    Represents raw (z₁ - z₂) (fun y => g₁ y - g₂ y) := by
  refine ⟨h₁.1.sub h₂.1, ?_⟩
  filter_upwards [Lp.coeFn_sub z₁ z₂, h₁.2, h₂.2] with y hsub hy1 hy2
  rw [hsub, Pi.sub_apply, hy1, hy2]

lemma represents_smul (a : ℝ) {z : raw.Field} {g : R3 → R3} (hz : Represents raw z g) :
    Represents raw (a • z) (fun y => a • g y) := by
  refine ⟨hz.1.const_smul a, ?_⟩
  filter_upwards [Lp.coeFn_smul a z, hz.2] with y hsmul hy
  rw [hsmul, Pi.smul_apply, hy]

/-! ### Near/far Coulomb potential bound for nonnegative capped `L¹` densities (used in L7) -/

lemma raw_pot_le_near_far {g : R3 → ℝ} {B : ℝ} (hgnn : ∀ y, 0 ≤ g y) (hgB : ∀ y, g y ≤ B)
    (hgi : Integrable g ν) (x : R3) {r : ℝ} (hr : 0 < r) :
    raw.pot g x ≤ (3 / 2 : ℝ) * B * r ^ 2 + raw.mass g / r := by
  have hdx_adm : AdmissibleBg (raw.dxDensity g) :=
    ⟨fun y => mul_nonneg c_cubed_pos.le (hgnn y),
      (integrable_raw_iff.mp hgi).const_mul (c ^ 3),
      c ^ 3 * B, fun y => mul_le_mul_of_nonneg_left (hgB y) c_cubed_pos.le⟩
  have hint := integrable_inv_norm_mul_of_admissibleBg hdx_adm x
  unfold Units.pot coulombPot
  rw [← integral_add_compl (measurableSet_ball (x := x) (ε := r)) hint]
  have hnear : (∫ y in Metric.ball x r, raw.dxDensity g y * ‖x - y‖⁻¹) ≤ (3 / 2 : ℝ) * B * r ^ 2 := by
    have h1 := setIntegral_mono_on hint.integrableOn
      ((integrableOn_ball_inv_norm_sub x x r).const_mul (c ^ 3 * B)) measurableSet_ball
      fun y _ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hgB y) c_cubed_pos.le) (inv_nonneg.mpr (norm_nonneg _))
    rw [integral_const_mul, integral_ball_inv_norm_sub_eq x hr.le] at h1
    refine h1.trans_eq ?_
    calc
      c ^ 3 * B * (2 * Real.pi * r ^ 2) = (c ^ 3 * (4 * Real.pi)) / 2 * B * r ^ 2 := by ring
      _ = (3 / 2 : ℝ) * B * r ^ 2 := by rw [c_cubed_mul_four_pi]
  have hfar : (∫ y in (Metric.ball x r)ᶜ, raw.dxDensity g y * ‖x - y‖⁻¹) ≤ raw.mass g / r := by
    have h1 : (∫ y in (Metric.ball x r)ᶜ, raw.dxDensity g y * ‖x - y‖⁻¹) ≤
        ∫ y in (Metric.ball x r)ᶜ, r⁻¹ * raw.dxDensity g y := by
      refine setIntegral_mono_on hint.integrableOn
        (hdx_adm.integrable.const_mul r⁻¹).integrableOn measurableSet_ball.compl fun y hy => ?_
      have hge : r ≤ ‖x - y‖ := by
        simpa [Set.mem_compl_iff, Metric.mem_ball, dist_comm, dist_eq_norm, not_lt] using hy
      have hinv : ‖x - y‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr hge
      calc
        raw.dxDensity g y * ‖x - y‖⁻¹ ≤ raw.dxDensity g y * r⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (hdx_adm.nonneg y)
        _ = r⁻¹ * raw.dxDensity g y := mul_comm _ _
    have h2 : (∫ y in (Metric.ball x r)ᶜ, r⁻¹ * raw.dxDensity g y) ≤
        ∫ y, r⁻¹ * raw.dxDensity g y :=
      setIntegral_le_integral (hdx_adm.integrable.const_mul r⁻¹)
        (ae_of_all _ fun y => mul_nonneg (inv_nonneg.mpr hr.le) (hdx_adm.nonneg y))
    refine (h1.trans h2).trans_eq ?_
    rw [integral_const_mul]
    unfold Units.mass Units.dxDensity
    rw [integral_raw_eq_real, integral_const_mul, div_eq_inv_mul]
  linarith

lemma raw_pot_le_five_halves {g : R3 → ℝ} {B : ℝ} (hgnn : ∀ y, 0 ≤ g y) (hgB : ∀ y, g y ≤ B)
    (hgi : Integrable g ν) (x : R3) :
    raw.pot g x ≤ (5 / 2 : ℝ) * B ^ (1 / 3 : ℝ) * raw.mass g ^ (2 / 3 : ℝ) := by
  have hB0 : 0 ≤ B := (hgnn 0).trans (hgB 0)
  have hm0 : 0 ≤ raw.mass g := integral_nonneg hgnn
  rcases eq_or_lt_of_le hm0 with hm_zero | hm_pos
  · have hae : g =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg hgnn hgi).mp hm_zero.symm
    have hae_vol : g =ᵐ[volume] 0 := ae_raw_iff.mp hae
    have hpot0 : raw.pot g x = 0 := by
      unfold Units.pot coulombPot Units.dxDensity
      have hae0 : (fun y : R3 => c ^ 3 * g y * ‖x - y‖⁻¹) =ᵐ[volume] fun _ => (0 : ℝ) :=
        hae_vol.mono fun y hy => by
          have hgy : g y = 0 := hy
          simp [hgy]
      rw [integral_congr_ae hae0, integral_zero]
    rw [hpot0, ← hm_zero]
    positivity
  · have hB_pos : 0 < B := by
      by_contra hle
      have hB_eq : B = 0 := le_antisymm (le_of_not_gt hle) hB0
      have hg0 : ∀ y, g y = 0 := fun y => le_antisymm (hB_eq ▸ hgB y) (hgnn y)
      have hm_eq : raw.mass g = 0 := by unfold Units.mass; simp [hg0]
      linarith
    set r : ℝ := (raw.mass g / B) ^ (1 / 3 : ℝ)
    have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hm_pos hB_pos) _
    have hsplit := raw_pot_le_near_far hgnn hgB hgi x hr
    have hr2 : B * r ^ 2 = B ^ (1 / 3 : ℝ) * raw.mass g ^ (2 / 3 : ℝ) := by
      dsimp [r]
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (div_pos hm_pos hB_pos).le,
        Real.div_rpow hm_pos.le hB_pos.le]
      have h1 : B = B ^ (1 : ℝ) := (Real.rpow_one B).symm
      have hsub : B ^ (1 : ℝ) / B ^ (2 / 3 : ℝ) = B ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_sub hB_pos]; norm_num
      calc
        B * (raw.mass g ^ ((1 / 3 : ℝ) * 2) / B ^ ((1 / 3 : ℝ) * 2))
            = (B ^ (1 : ℝ) / B ^ (2 / 3 : ℝ)) * raw.mass g ^ (2 / 3 : ℝ) := by
              rw [show (1 / 3 : ℝ) * 2 = 2 / 3 by norm_num, ← h1]; ring
        _ = B ^ (1 / 3 : ℝ) * raw.mass g ^ (2 / 3 : ℝ) := by rw [hsub]
    have hmr : raw.mass g / r = B ^ (1 / 3 : ℝ) * raw.mass g ^ (2 / 3 : ℝ) := by
      dsimp [r]
      rw [Real.div_rpow hm_pos.le hB_pos.le, div_div_eq_mul_div]
      have h1 : raw.mass g = raw.mass g ^ (1 : ℝ) := (Real.rpow_one _).symm
      have hsub : raw.mass g ^ (1 : ℝ) / raw.mass g ^ (1 / 3 : ℝ) = raw.mass g ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_sub hm_pos]; norm_num
      calc
        raw.mass g * B ^ (1 / 3 : ℝ) / raw.mass g ^ (1 / 3 : ℝ)
            = B ^ (1 / 3 : ℝ) * (raw.mass g ^ (1 : ℝ) / raw.mass g ^ (1 / 3 : ℝ)) := by
              rw [← h1]; ring
        _ = B ^ (1 / 3 : ℝ) * raw.mass g ^ (2 / 3 : ℝ) := by rw [hsub]
    calc
      raw.pot g x ≤ (3 / 2 : ℝ) * (B * r ^ 2) + raw.mass g / r := by linarith
      _ = (5 / 2 : ℝ) * B ^ (1 / 3 : ℝ) * raw.mass g ^ (2 / 3 : ℝ) := by
        rw [hr2, hmr]; ring

end
end LiebOxford.Blueprint.C0.Y
