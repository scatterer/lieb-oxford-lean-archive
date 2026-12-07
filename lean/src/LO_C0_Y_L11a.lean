import LO_C0_Y_WaveSlab
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# L11a: Interior Third Derivative of `B` and Local Majorants

Proves `L11aStatement` from `L3Statement`, `L3bStatement`, `L4Statement`,
`L4SubstitutionStatement`, `L5Statement`, and `L6Statement`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal Gradient BigOperators
open LiebOxford.Blueprint.OneSided

namespace LiebOxford.Blueprint.C0.Y
noncomputable section

open _root_.LiebOxford.Blueprint.C0.Units (raw)
local notation "ν" => Units.raw.space

private lemma exists_tail_radius_11a (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧ 3 * A / (5 * R ^ 5) < δ := by
  refine ⟨max 1 (3 * A / (5 * δ) + 1), le_max_left _ _, ?_⟩
  set R := max 1 (3 * A / (5 * δ) + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hRgt : 3 * A / (5 * δ) < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hRpow : R ≤ R ^ 5 := le_self_pow₀ hR1 (by norm_num)
  rw [div_lt_iff₀ (by positivity)]
  have h1 : 3 * A < 5 * δ * R := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 5 * δ)).mp hRgt
    linarith
  nlinarith

/-- Proof of `L11aStatement` from cluster-X hypotheses `L3`–`L6`. -/
theorem l11a_of (h3 : L3Statement) (h3b : L3bStatement) (h4 : L4Statement)
    (h4s : L4SubstitutionStatement) (h5 : L5Statement) (h6 : L6Statement) : L11aStatement := by
  intro h C A hh
  have h7 := l7_of h3 h4 h5 h6 hh
  have h9 := l9_of h3 h4 h4s h5 h6 hh
  let m := raw.mass h
  let b := raw.B h
  -- 0. Positivity of sphereMean at every interior charge and point
  have hb_sphere_pos : ∀ u ∈ Ioo 0 m, ∀ y : R3, 0 < sphereMean h y (raw.r h u y) := by
    intro u hu y
    have h4u := (h4 hh).2.2.1 u hu y
    have hr : 0 < raw.r h u y := h4u.2.2.2.1
    have hPpos : 0 < raw.P h y (raw.r h u y) := h4u.2.2.2.2.2.1
    have hPeq : raw.P h y (raw.r h u y) = 3 * raw.r h u y ^ 2 * sphereMean h y (raw.r h u y) :=
      ((h3 hh).2.2.2.2.2.1 y _ hr).2.2.1
    rw [hPeq] at hPpos
    nlinarith [pow_pos hr 2]
  -- 1. Local majorants g₂ and g₃ on any compact interior interval [a, e] ⊂ (0, m)
  have hmaj : ∀ a e R : ℝ, 0 < a → a ≤ e → e < m → 1 ≤ R → 3 * A / (5 * R ^ 5) < min (a / 2) ((m - e) / 2) →
      let R₁ := 2 * R + 2
      ∃ i j : ℝ, IsLeast (h '' Metric.closedBall 0 (2 * R₁ + R)) i ∧
        IsLeast (h '' Metric.closedBall 0 (R + 1)) j ∧
        0 < i ∧ 0 < j ∧
        let g₂ := fun y : R3 => qBound C a R ^ 4 / (1 + ‖y‖) ^ 4
        let g₃ := fun y : R3 => if ‖y‖ ≤ R₁ then (C / a) ^ (7 / 3 : ℝ) / i else 4 / (j * (‖y‖ - R) ^ 5)
        Integrable g₂ ν ∧ Integrable g₃ ν ∧
        ∀ u ∈ Icc a e, ∀ y, raw.q h u y ^ 4 ≤ g₂ y ∧ thirdKernel h u y ≤ g₃ y := by
    intro a e R ha hae hem hR1 hRtail
    set R₁ : ℝ := 2 * R + 2
    have hR1_pos : 0 < R₁ := by dsimp [R₁]; linarith
    have hball1_ne : (Metric.closedBall (0 : R3) (2 * R₁ + R)).Nonempty :=
      ⟨0, by simp [Metric.mem_closedBall]; dsimp [R₁]; linarith⟩
    have hball2_ne : (Metric.closedBall (0 : R3) (R + 1)).Nonempty :=
      ⟨0, by simp [Metric.mem_closedBall]; linarith⟩
    obtain ⟨x₁, hx₁_mem, hx₁_min⟩ :=
      (isCompact_closedBall (0 : R3) (2 * R₁ + R)).exists_isMinOn hball1_ne hh.smooth.continuous.continuousOn
    obtain ⟨x₂, hx₂_mem, hx₂_min⟩ :=
      (isCompact_closedBall (0 : R3) (R + 1)).exists_isMinOn hball2_ne hh.smooth.continuous.continuousOn
    set i : ℝ := h x₁
    set j : ℝ := h x₂
    have hi_pos : 0 < i := hh.pos x₁
    have hj_pos : 0 < j := hh.pos x₂
    have hi_least : IsLeast (h '' Metric.closedBall 0 (2 * R₁ + R)) i :=
      ⟨⟨x₁, hx₁_mem, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hx₁_min hz⟩
    have hj_least : IsLeast (h '' Metric.closedBall 0 (R + 1)) j :=
      ⟨⟨x₂, hx₂_mem, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hx₂_min hz⟩
    have htail_a : 3 * A / (5 * R ^ 5) < a :=
      hRtail.trans_le ((min_le_left _ _).trans (by linarith))
    have htail_min : 3 * A / (5 * R ^ 5) < min a (m - e) :=
      hRtail.trans (lt_min ((min_le_left _ _).trans_lt (by linarith))
        ((min_le_right _ _).trans_lt (by linarith)))
    have hr_close : ∀ u ∈ Icc a e, ∀ y, |raw.r h u y - ‖y‖| ≤ R :=
      (h4 hh).2.2.2.2.2.2.2.2.2.2 a e R ha hae hem hR1 htail_min
    have hq_unif : ∀ u, a ≤ u → ∀ y, raw.q h u y ≤ qBound C a R / (1 + ‖y‖) :=
      fun u hu y => ((h4 hh).2.2.2.2.2.2.2.2.2.1 a ⟨ha, hae.trans_lt hem⟩ R hR1 htail_a u hu y).1
    set g₂ : R3 → ℝ := fun y => qBound C a R ^ 4 / (1 + ‖y‖) ^ 4
    set g₃ : R3 → ℝ := fun y => if ‖y‖ ≤ R₁ then (C / a) ^ (7 / 3 : ℝ) / i else 4 / (j * (‖y‖ - R) ^ 5)
    have hg₂_int : Integrable g₂ ν :=
      integrable_const_div_one_add_norm_pow (qBound C a R ^ 4) (n := 4) le_rfl
    have hg₃_int : Integrable g₃ ν := by
      have hg₃_meas : Measurable g₃ :=
        Measurable.ite (measurableSet_le continuous_norm.measurable (measurable_const (a := R₁)))
          measurable_const
          ((measurable_const (a := (4 : ℝ))).div
            (((continuous_norm.measurable.sub (measurable_const (a := R))).pow_const 5).const_mul j))
      set K₁ : ℝ := (C / a) ^ (7 / 3 : ℝ) / i * (1 + R₁) ^ 5
      set K₂ : ℝ := 4096 / j
      refine (integrable_const_div_one_add_norm_pow (max K₁ K₂) (n := 5) (by norm_num)).mono'
        hg₃_meas.aestronglyMeasurable (ae_of_all _ fun y => ?_)
      dsimp only [g₃]
      by_cases hy : ‖y‖ ≤ R₁
      · rw [ite_eq_left hy, Real.norm_of_nonneg (by have := hh.cap_pos; positivity)]
        have h1y : (1 + ‖y‖) ^ 5 ≤ (1 + R₁) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
        have hle : (C / a) ^ (7 / 3 : ℝ) / i ≤ K₁ / (1 + ‖y‖) ^ 5 := by
          rw [le_div_iff₀ (by positivity)]
          dsimp [K₁]
          have hnn : 0 ≤ (C / a) ^ (7 / 3 : ℝ) / i := by have := hh.cap_pos; positivity
          exact mul_le_mul_of_nonneg_left h1y hnn
        exact hle.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
      · rw [ite_eq_right hy]
        push Not at hy
        have hyR : 0 < ‖y‖ - R := by dsimp [R₁] at hy; linarith
        rw [Real.norm_of_nonneg (by positivity)]
        have hlin : 1 + ‖y‖ ≤ 4 * (‖y‖ - R) := by dsimp [R₁] at hy; linarith
        have hpow : (1 + ‖y‖) ^ 5 ≤ 1024 * (‖y‖ - R) ^ 5 := by
          calc
            (1 + ‖y‖) ^ 5 ≤ (4 * (‖y‖ - R)) ^ 5 := pow_le_pow_left₀ (by positivity) hlin 5
            _ = 1024 * (‖y‖ - R) ^ 5 := by ring
        have hle : 4 / (j * (‖y‖ - R) ^ 5) ≤ K₂ / (1 + ‖y‖) ^ 5 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          dsimp [K₂]
          have h1 : 4 * (1 + ‖y‖) ^ 5 ≤ 4 * (1024 * (‖y‖ - R) ^ 5) :=
            mul_le_mul_of_nonneg_left hpow (by norm_num)
          refine h1.trans_eq ?_
          field_simp [hj_pos.ne']
          ring
        exact hle.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    refine ⟨i, j, hi_least, hj_least, hi_pos, hj_pos, hg₂_int, hg₃_int, fun u hu y => ?_⟩
    have hu_ioo : u ∈ Ioo 0 m := ⟨lt_of_lt_of_le ha hu.1, lt_of_le_of_lt hu.2 hem⟩
    have h4u := (h4 hh).2.2.1 u hu_ioo y
    set r := raw.r h u y
    have hr_pos : 0 < r := h4u.2.2.2.1
    have hq_eq : raw.q h u y = r⁻¹ := by unfold Units.q; rw [ite_eq_left hu_ioo]
    have hq_nn : 0 ≤ raw.q h u y := hq_eq ▸ inv_nonneg.mpr hr_pos.le
    -- q^4 ≤ g₂
    have hq4_le : raw.q h u y ^ 4 ≤ g₂ y := by
      have h1 := pow_le_pow_left₀ hq_nn (hq_unif u hu.1 y) 4
      simpa [g₂, div_pow] using h1
    -- thirdKernel ≤ g₃
    have htk_le : thirdKernel h u y ≤ g₃ y := by
      unfold thirdKernel
      dsimp only [g₃]
      by_cases hy : ‖y‖ ≤ R₁
      · rw [ite_eq_left hy]
        have hr_le : r ≤ R₁ + R := by
          have := (abs_le.mp (hr_close u hu y)).2; linarith
        have hb_ge : i ≤ sphereMean h y r := by
          unfold sphereMean
          have hint := ((h3 hh).2.2.2.1 y r).2.1
          calc
            i = ∫ _ : Metric.sphere (0 : R3) 1, i ∂unitSphereMeasure := by simp
            _ ≤ ∫ ω : Metric.sphere (0 : R3) 1, h (y + r • (ω : R3)) ∂unitSphereMeasure := by
              refine integral_mono (integrable_const i) hint fun ω => ?_
              have hω : ‖(ω : R3)‖ = 1 := by simp
              have hmem : y + r • (ω : R3) ∈ Metric.closedBall (0 : R3) (2 * R₁ + R) := by
                rw [Metric.mem_closedBall, dist_zero_right]
                calc
                  ‖y + r • (ω : R3)‖ ≤ ‖y‖ + ‖r • (ω : R3)‖ := norm_add_le _ _
                  _ = ‖y‖ + r := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hω, mul_one]
                  _ ≤ 2 * R₁ + R := by linarith
              exact hx₁_min hmem
        have hr_lo : (a / C) ^ (1 / 3 : ℝ) ≤ r := by
          have h1 : (u / C) ^ (1 / 3 : ℝ) ≤ r := h4u.2.2.2.2.2.2.2.2.1
          have h2 : (a / C) ^ (1 / 3 : ℝ) ≤ (u / C) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (by have := hh.cap_pos; positivity)
              (div_le_div_of_nonneg_right hu.1 hh.cap_pos.le) (by norm_num)
          exact h2.trans h1
        have hq_hi : raw.q h u y ≤ (C / a) ^ (1 / 3 : ℝ) := by
          rw [hq_eq]
          have hinv : r⁻¹ ≤ ((a / C) ^ (1 / 3 : ℝ))⁻¹ :=
            inv_anti₀ (Real.rpow_pos_of_pos (div_pos ha hh.cap_pos) _) hr_lo
          refine hinv.trans_eq ?_
          rw [← Real.inv_rpow (div_pos ha hh.cap_pos).le, inv_div]
        have hq7_hi : raw.q h u y ^ 7 ≤ (C / a) ^ (7 / 3 : ℝ) := by
          have h1 := pow_le_pow_left₀ hq_nn hq_hi 7
          refine h1.trans_eq ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hh.cap_pos ha).le]
          norm_num
        exact div_le_div₀ (by have := hh.cap_pos; positivity) hq7_hi hi_pos hb_ge
      · rw [ite_eq_right hy]
        push Not at hy
        have hclose : |r - ‖y‖| ≤ R := hr_close u hu y
        have hyR_pos : 0 < ‖y‖ - R := by dsimp [R₁] at hy; linarith
        have hr_ge_yR : ‖y‖ - R ≤ r := by have := (abs_le.mp hclose).1; linarith
        have hr_gt1 : 1 < r := by dsimp [R₁] at hy; linarith
        have hy_pos : 0 < ‖y‖ := by dsimp [R₁] at hy; linarith
        let eVec : R3 := -(‖y‖⁻¹ • y)
        have he_norm : ‖eVec‖ = 1 := by
          simp [eVec, norm_smul, inv_mul_cancel₀ hy_pos.ne']
        let e : Metric.sphere (0 : R3) 1 := ⟨eVec, by simpa [Metric.mem_sphere] using he_norm⟩
        let p : R3 := y + r • eVec
        have hp_norm : ‖p‖ ≤ R := by
          have hpeq : p = (1 - r / ‖y‖) • y := by
            simp only [p, eVec, smul_neg, smul_smul, sub_smul, one_smul, div_eq_mul_inv]
            abel
          rw [hpeq, norm_smul, Real.norm_eq_abs]
          have habs : |1 - r / ‖y‖| * ‖y‖ = |r - ‖y‖| := by
            calc |1 - r / ‖y‖| * ‖y‖ = |1 - r / ‖y‖| * |‖y‖| := by rw [abs_of_pos hy_pos]
              _ = |(1 - r / ‖y‖) * ‖y‖| := (abs_mul _ _).symm
              _ = |‖y‖ - r| := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hy_pos.ne']
              _ = |r - ‖y‖| := abs_sub_comm _ _
          rw [habs]; exact hclose
        let cap : Set (Metric.sphere (0 : R3) 1) := {ω | r * ‖(ω : R3) - (e : R3)‖ < 1}
        have hcap_meas : MeasurableSet cap :=
          measurableSet_lt (((continuous_subtype_val.sub (continuous_const (y := (e : R3)))).norm.measurable).const_mul r)
            (measurable_const (a := (1 : ℝ)))
        have hcap_vol : unitSphereMeasure cap = ENNReal.ofReal (1 / (4 * r ^ 2)) := by
          have h := (h3b r hr_pos e).2 1 ⟨zero_le_one, by linarith⟩
          simpa [cap] using h.1
        have hb_ge : j / (4 * r ^ 2) ≤ sphereMean h y r := by
          have hint := ((h3 hh).2.2.2.1 y r).2.1
          unfold sphereMean
          calc
            j / (4 * r ^ 2) = j * (unitSphereMeasure cap).toReal := by
              rw [hcap_vol, ENNReal.toReal_ofReal (by positivity)]; ring
            _ = ∫ _ in cap, j ∂unitSphereMeasure := by
              rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
            _ ≤ ∫ ω in cap, h (y + r • (ω : R3)) ∂unitSphereMeasure := by
              refine setIntegral_mono_on (integrableOn_const (measure_lt_top unitSphereMeasure cap).ne)
                hint.integrableOn hcap_meas fun ω hω => ?_
              have hmem : y + r • (ω : R3) ∈ Metric.closedBall (0 : R3) (R + 1) := by
                rw [Metric.mem_closedBall, dist_zero_right]
                have hzp : (y + r • (ω : R3)) - p = r • ((ω : R3) - (e : R3)) := by
                  simp [p, e, smul_sub]
                have hdist : ‖(y + r • (ω : R3)) - p‖ < 1 := by
                  rw [hzp, norm_smul, Real.norm_of_nonneg hr_pos.le]; exact hω
                have htri : ‖y + r • (ω : R3)‖ ≤ ‖(y + r • (ω : R3)) - p‖ + ‖p‖ := by
                  simpa using norm_add_le ((y + r • (ω : R3)) - p) p
                linarith
              exact hx₂_min hmem
            _ ≤ ∫ ω, h (y + r • (ω : R3)) ∂unitSphereMeasure :=
              setIntegral_le_integral hint (ae_of_all _ fun ω => (hh.pos _).le)
        have h1 : raw.q h u y ^ 7 / sphereMean h y r ≤ raw.q h u y ^ 7 / (j / (4 * r ^ 2)) :=
          div_le_div_of_nonneg_left (pow_nonneg hq_nn 7) (by positivity) hb_ge
        have h2 : raw.q h u y ^ 7 / (j / (4 * r ^ 2)) = 4 / (j * r ^ 5) := by
          rw [hq_eq, inv_pow]; field_simp [hr_pos.ne', hj_pos.ne']
        have h3 : 4 / (j * r ^ 5) ≤ 4 / (j * (‖y‖ - R) ^ 5) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hyR_pos.le hr_ge_yR 5) hj_pos.le)
        exact (h1.trans_eq h2).trans h3
    exact ⟨hq4_le, htk_le⟩
  -- 2. Joint continuity of thirdKernel on {p | p.1 ∈ Ioo 0 m}
  have htk_cont_joint : ContinuousOn (fun p : ℝ × R3 => thirdKernel h p.1 p.2) {p | p.1 ∈ Ioo 0 m} := by
    have hr_cont : ContinuousOn (fun p : ℝ × R3 => raw.r h p.1 p.2) {p | p.1 ∈ Ioo 0 m} :=
      (h4 hh).2.1.continuousOn
    have hq_cont : ContinuousOn (fun p : ℝ × R3 => raw.q h p.1 p.2) {p | p.1 ∈ Ioo 0 m} := by
      refine (hr_cont.inv₀ fun p hp => ((h4 hh).2.2.1 p.1 hp p.2).2.2.2.1.ne').congr fun p hp => ?_
      unfold Units.q; rw [ite_eq_left (show p.1 ∈ Ioo 0 (raw.mass h) from hp)]; rfl
    have hb_cont : ContinuousOn (fun p : ℝ × R3 => sphereMean h p.2 (raw.r h p.1 p.2))
        {p | p.1 ∈ Ioo 0 m} :=
      ((h3 hh).1.continuous.comp_continuousOn (continuousOn_snd.prodMk hr_cont)).congr
        fun p _ => by simp only [Function.comp_apply]
    exact (hq_cont.pow 7).div hb_cont fun p hp => (hb_sphere_pos p.1 hp p.2).ne'
  -- 3. Interior HasDerivAt (d2 b), integrability, positivity, and continuity of d3 b
  have hderiv_and_cont : ∀ u₀ ∈ Ioo 0 m,
      Integrable (thirdKernel h u₀) ν ∧
      HasDerivAt (d2 b) ((8 / 27 : ℝ) * ∫ y, thirdKernel h u₀ y ∂ν) u₀ ∧
      0 < d3 b u₀ ∧
      ContinuousAt (d3 b) u₀ := by
    intro u₀ hu₀
    set a : ℝ := u₀ / 2
    set e : ℝ := (u₀ + m) / 2
    have ha : 0 < a := half_pos hu₀.1
    have hau₀ : a < u₀ := half_lt_self hu₀.1
    have hu₀e : u₀ < e := by dsimp [e]; linarith [hu₀.2]
    have hem : e < m := by dsimp [e]; linarith [hu₀.2]
    obtain ⟨R, hR1, hRtail⟩ := exists_tail_radius_11a A
      (lt_min (half_pos ha) (half_pos (sub_pos.mpr hem)))
    obtain ⟨i, j, _, _, _, _, _, hg₃_int, hdom_pt⟩ :=
      hmaj a e R ha (hau₀.le.trans hu₀e.le) hem hR1 hRtail
    set g₃ : R3 → ℝ := fun y =>
      if ‖y‖ ≤ 2 * R + 2 then (C / a) ^ (7 / 3 : ℝ) / i else 4 / (j * (‖y‖ - R) ^ 5)
    have htk_int_on : ∀ u ∈ Icc a e, Integrable (thirdKernel h u) ν := by
      intro u hu
      have huI : u ∈ Ioo 0 m := ⟨lt_of_lt_of_le ha hu.1, lt_of_le_of_lt hu.2 hem⟩
      have hcu : Continuous (thirdKernel h u) := by
        rw [continuous_iff_continuousAt]
        intro y
        have hopen : IsOpen {p : ℝ × R3 | p.1 ∈ Ioo 0 m} := isOpen_Ioo.preimage continuous_fst
        exact (htk_cont_joint.continuousAt
          (hopen.mem_nhds (show (u, y) ∈ {p : ℝ × R3 | p.1 ∈ Ioo 0 m} from huI))).comp
          (f := fun z : R3 => (u, z)) ((continuousAt_const (y := u)).prodMk continuousAt_id)
      refine hg₃_int.mono' hcu.aestronglyMeasurable (ae_of_all _ fun y => ?_)
      have htk_nn : 0 ≤ thirdKernel h u y := by
        unfold thirdKernel
        have hr_pos := ((h4 hh).2.2.1 u huI y).2.2.2.1
        have hq_nn : 0 ≤ raw.q h u y := by unfold Units.q; rw [ite_eq_left huI]; positivity
        exact div_nonneg (pow_nonneg hq_nn 7) (hb_sphere_pos u huI y).le
      rw [Real.norm_of_nonneg htk_nn]
      exact (hdom_pt u hu y).2
    have htk_int_u₀ : Integrable (thirdKernel h u₀) ν := htk_int_on u₀ ⟨hau₀.le, hu₀e.le⟩
    -- Pointwise derivative of s ↦ raw.q h s y ^ 4 on Ioo a e
    have hpt_deriv : ∀ y : R3, ∀ u ∈ Ioo a e,
        HasDerivAt (fun s => raw.q h s y ^ 4) (-(4 / 3 : ℝ) * thirdKernel h u y) u := by
      intro y u hu
      have huI : u ∈ Ioo 0 m := ⟨ha.trans hu.1, hu.2.trans hem⟩
      have h4u := (h4 hh).2.2.1 u huI y
      set r := raw.r h u y
      have hr_pos : 0 < r := h4u.2.2.2.1
      have hP_pos : 0 < raw.P h y r := h4u.2.2.2.2.2.1
      have hP_eq : raw.P h y r = 3 * r ^ 2 * sphereMean h y r :=
        ((h3 hh).2.2.2.2.2.1 y r hr_pos).2.2.1
      have hr_d : HasDerivAt (fun s => raw.r h s y) (raw.P h y r)⁻¹ u := h4u.2.2.2.2.2.2.1
      have hq_d : HasDerivAt (fun s => raw.q h s y) (-(r ^ 2)⁻¹ * (raw.P h y r)⁻¹) u := by
        have hev : (fun s => raw.q h s y) =ᶠ[𝓝 u] fun s => (raw.r h s y)⁻¹ := by
          filter_upwards [isOpen_Ioo.mem_nhds huI] with s hs
          unfold Units.q; rw [ite_eq_left hs]
        have hinv := (hasDerivAt_inv hr_pos.ne').comp u hr_d
        exact (hinv.congr_of_eventuallyEq hev).congr_deriv (by ring)
      have hq4_d := hq_d.pow 4
      refine hq4_d.congr_deriv ?_
      have hq_eq : raw.q h u y = r⁻¹ := by unfold Units.q; rw [ite_eq_left huI]
      unfold thirdKernel
      rw [hq_eq, hP_eq]
      have hb_pos : 0 < sphereMean h y r := hb_sphere_pos u huI y
      change (4 : ℝ) * (r⁻¹) ^ (4 - 1) * (-(r ^ 2)⁻¹ * (3 * r ^ 2 * sphereMean h y r)⁻¹) =
        -(4 / 3 : ℝ) * ((r⁻¹) ^ 7 / sphereMean h y r)
      have hsub : (4 : ℕ) - 1 = 3 := rfl
      rw [hsub, inv_pow, inv_pow]
      field_simp [hr_pos.ne', hb_pos.ne']
    -- Differentiate ∫ q_s^4 dν under the integral at u₀
    have hdiff_q4 : HasDerivAt (fun s => ∫ y, raw.q h s y ^ 4 ∂ν)
        (∫ y, (-(4 / 3 : ℝ) * thirdKernel h u₀ y) ∂ν) u₀ := by
      have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun s y => raw.q h s y ^ 4)
        (F' := fun s y => -(4 / 3 : ℝ) * thirdKernel h s y)
        (bound := fun y => (4 / 3 : ℝ) * g₃ y)
        (Ioo_mem_nhds hau₀ hu₀e)
        (by
          filter_upwards [Ioo_mem_nhds hau₀ hu₀e] with s hs
          exact (h7.2.2.2.2.2.2.2.2.2.2.2.2 s (ha.trans hs.1)).2.2.2.2.1.aestronglyMeasurable)
        (h7.2.2.2.2.2.2.2.2.2.2.2.2 u₀ hu₀.1).2.2.2.2.1
        (htk_int_u₀.const_mul (-(4 / 3 : ℝ))).aestronglyMeasurable
        (by
          filter_upwards with y
          intro s hs
          have hsI : s ∈ Ioo 0 m := ⟨ha.trans hs.1, hs.2.trans hem⟩
          have htk_nn : 0 ≤ thirdKernel h s y := by
            unfold thirdKernel
            have hr_pos := ((h4 hh).2.2.1 s hsI y).2.2.2.1
            have hq_nn : 0 ≤ raw.q h s y := by unfold Units.q; rw [ite_eq_left hsI]; positivity
            exact div_nonneg (pow_nonneg hq_nn 7) (hb_sphere_pos s hsI y).le
          rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3),
            abs_of_nonneg htk_nn]
          exact mul_le_mul_of_nonneg_left (hdom_pt s (Ioo_subset_Icc_self hs) y).2 (by norm_num))
        (hg₃_int.const_mul (4 / 3 : ℝ))
        (ae_of_all _ fun y s hs => hpt_deriv y s hs)
      exact h.2
    have hd2_hd : HasDerivAt (d2 b) ((8 / 27 : ℝ) * ∫ y, thirdKernel h u₀ y ∂ν) u₀ := by
      have hev : d2 b =ᶠ[𝓝 u₀] fun s => (-2 / 9 : ℝ) * ∫ y, raw.q h s y ^ 4 ∂ν := by
        filter_upwards [Ioi_mem_nhds hu₀.1] with s hs
        exact (h7.2.2.2.2.2.2.2.2.2.2.2.2 s hs).2.2.2.2.2.2.2.1.deriv
      have h1 := (hdiff_q4.const_mul (-2 / 9 : ℝ)).congr_of_eventuallyEq hev
      rw [integral_const_mul] at h1
      exact h1.congr_deriv (by ring)
    -- Strict positivity of d3 b u₀
    have hd3_pos : 0 < d3 b u₀ := by
      change 0 < deriv (d2 b) u₀
      rw [hd2_hd.deriv]
      refine mul_pos (by norm_num) ?_
      have hnn : ∀ y, 0 ≤ thirdKernel h u₀ y := fun y => by
        unfold thirdKernel
        have hr_pos := ((h4 hh).2.2.1 u₀ hu₀ y).2.2.2.1
        have hq_nn : 0 ≤ raw.q h u₀ y := by unfold Units.q; rw [ite_eq_left hu₀]; positivity
        exact div_nonneg (pow_nonneg hq_nn 7) (hb_sphere_pos u₀ hu₀ y).le
      rw [integral_pos_iff_support_of_nonneg hnn htk_int_u₀]
      have hsupp : Function.support (thirdKernel h u₀) = univ := by
        ext y
        simp only [Function.mem_support, mem_univ, iff_true]
        unfold thirdKernel
        have hr_pos := ((h4 hh).2.2.1 u₀ hu₀ y).2.2.2.1
        have hq_pos : 0 < raw.q h u₀ y := by unfold Units.q; rw [ite_eq_left hu₀]; positivity
        exact (div_pos (pow_pos hq_pos 7) (hb_sphere_pos u₀ hu₀ y)).ne'
      rw [hsupp, raw_space_eq, smul_apply, smul_eq_mul]
      exact ENNReal.mul_pos ofReal_c_cubed_ne_zero
        (lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : R3) zero_lt_one)
          (measure_mono (subset_univ _))).ne'
    -- Continuity of s ↦ (8/27) ∫ thirdKernel h s at u₀ by dominated convergence
    have hcont_int : ContinuousAt (fun s => (8 / 27 : ℝ) * ∫ y, thirdKernel h s y ∂ν) u₀ := by
      refine ContinuousAt.const_mul ?_ (8 / 27 : ℝ)
      refine continuousAt_of_dominated (bound := g₃) ?_ ?_ hg₃_int ?_
      · filter_upwards [Ioo_mem_nhds hau₀ hu₀e] with s hs
        exact (htk_int_on s (Ioo_subset_Icc_self hs)).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhds hau₀ hu₀e] with s hs
        refine ae_of_all _ fun y => ?_
        have hsI : s ∈ Ioo 0 m := ⟨ha.trans hs.1, hs.2.trans hem⟩
        have htk_nn : 0 ≤ thirdKernel h s y := by
          unfold thirdKernel
          have hr_pos := ((h4 hh).2.2.1 s hsI y).2.2.2.1
          have hq_nn : 0 ≤ raw.q h s y := by unfold Units.q; rw [ite_eq_left hsI]; positivity
          exact div_nonneg (pow_nonneg hq_nn 7) (hb_sphere_pos s hsI y).le
        rw [Real.norm_of_nonneg htk_nn]
        exact (hdom_pt s (Ioo_subset_Icc_self hs) y).2
      · refine ae_of_all _ fun y => ?_
        have hopen : IsOpen {p : ℝ × R3 | p.1 ∈ Ioo 0 m} := isOpen_Ioo.preimage continuous_fst
        exact ContinuousAt.comp (f := fun s : ℝ => (s, y))
          (htk_cont_joint.continuousAt
            (hopen.mem_nhds (show (u₀, y) ∈ {p : ℝ × R3 | p.1 ∈ Ioo 0 m} from hu₀)))
          (continuousAt_id.prodMk (continuousAt_const (y := y)))
    -- Local equality d3 b = (8/27) * ∫ thirdKernel on Ioo a e
    have hd3_eq_near : d3 b =ᶠ[𝓝 u₀] fun s => (8 / 27 : ℝ) * ∫ y, thirdKernel h s y ∂ν := by
      filter_upwards [Ioo_mem_nhds hau₀ hu₀e] with s hs
      have hsI : s ∈ Ioo 0 m := ⟨ha.trans hs.1, hs.2.trans hem⟩
      have hdiff_s : HasDerivAt (fun t => ∫ y, raw.q h t y ^ 4 ∂ν)
          (∫ y, (-(4 / 3 : ℝ) * thirdKernel h s y) ∂ν) s := by
        have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F := fun t y => raw.q h t y ^ 4)
          (F' := fun t y => -(4 / 3 : ℝ) * thirdKernel h t y)
          (bound := fun y => (4 / 3 : ℝ) * g₃ y)
          (Ioo_mem_nhds hs.1 hs.2)
          (by
            filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
            exact (h7.2.2.2.2.2.2.2.2.2.2.2.2 t (ha.trans ht.1)).2.2.2.2.1.aestronglyMeasurable)
          (h7.2.2.2.2.2.2.2.2.2.2.2.2 s hsI.1).2.2.2.2.1
          ((htk_int_on s (Ioo_subset_Icc_self hs)).const_mul (-(4 / 3 : ℝ))).aestronglyMeasurable
          (by
            filter_upwards with y
            intro t ht
            have htI : t ∈ Ioo 0 m := ⟨ha.trans ht.1, ht.2.trans hem⟩
            have htk_nn : 0 ≤ thirdKernel h t y := by
              unfold thirdKernel
              have hr_pos := ((h4 hh).2.2.1 t htI y).2.2.2.1
              have hq_nn : 0 ≤ raw.q h t y := by unfold Units.q; rw [ite_eq_left htI]; positivity
              exact div_nonneg (pow_nonneg hq_nn 7) (hb_sphere_pos t htI y).le
            rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3),
              abs_of_nonneg htk_nn]
            exact mul_le_mul_of_nonneg_left (hdom_pt t (Ioo_subset_Icc_self ht) y).2 (by norm_num))
          (hg₃_int.const_mul (4 / 3 : ℝ))
          (ae_of_all _ fun y t ht => hpt_deriv y t ht)
        exact h.2
      have hev_s : d2 b =ᶠ[𝓝 s] fun t => (-2 / 9 : ℝ) * ∫ y, raw.q h t y ^ 4 ∂ν := by
        filter_upwards [Ioi_mem_nhds hsI.1] with t ht
        exact (h7.2.2.2.2.2.2.2.2.2.2.2.2 t ht).2.2.2.2.2.2.2.1.deriv
      have h1 := (hdiff_s.const_mul (-2 / 9 : ℝ)).congr_of_eventuallyEq hev_s
      rw [integral_const_mul] at h1
      exact (h1.congr_deriv (by ring)).deriv
    exact ⟨htk_int_u₀, hd2_hd, hd3_pos, hcont_int.congr hd3_eq_near.symm⟩
  -- 4. ContDiffOn ℝ 3 b (Ioo 0 m)
  have hb_cd3 : ContDiffOn ℝ 3 b (Ioo 0 m) := by
    have hd3_cont : ContinuousOn (d3 b) (Ioo 0 m) :=
      fun u hu => (hderiv_and_cont u hu).2.2.2.continuousWithinAt
    have hd2_cd1 : ContDiffOn ℝ 1 (d2 b) (Ioo 0 m) :=
      contDiffOn_succ_of_hasDerivAt_open isOpen_Ioo
        (fun u hu => (hderiv_and_cont u hu).2.1.congr_deriv (hderiv_and_cont u hu).2.1.deriv.symm)
        (contDiffOn_zero.mpr hd3_cont)
    have hd1_cd2 : ContDiffOn ℝ 2 (deriv b) (Ioo 0 m) :=
      contDiffOn_succ_of_hasDerivAt_open isOpen_Ioo
        (fun u hu => (h7.2.2.2.2.2.2.2.2.2.2.2.2 u hu.1).2.2.2.2.2.2.2.1.congr_deriv
          (h7.2.2.2.2.2.2.2.2.2.2.2.2 u hu.1).2.2.2.2.2.2.2.1.deriv.symm)
        hd2_cd1
    exact contDiffOn_succ_of_hasDerivAt_open isOpen_Ioo
      (fun u hu => ((h9.2.1 u hu.1).differentiableWithinAt (by norm_num) |>.differentiableAt
        (Ioi_mem_nhds hu.1)).hasDerivAt)
      hd1_cd2
  exact ⟨hb_cd3, fun u hu => ⟨hb_sphere_pos u hu, (hderiv_and_cont u hu).1,
    (hderiv_and_cont u hu).2.1, (hderiv_and_cont u hu).2.2.1⟩, hmaj⟩

end
end LiebOxford.Blueprint.C0.Y
