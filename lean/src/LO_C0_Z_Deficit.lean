import LO_C0_Z_Setup
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory Set Filter
open scoped Topology
open LiebOxford.Blueprint.OneSided

namespace LiebOxford.Blueprint.C0.Z

noncomputable section

open _root_.LiebOxford.Blueprint.C0.Units (raw)
local notation "du" => volume.restrict (Ioo (0 : ℝ) 1)

theorem v_measurable {h : R3 → ℝ} (hv : ContinuousOn (raw.vStar h) (Ioi 0)) :
    Measurable (raw.v h) :=
  (hv.mono Ioc_subset_Ioi_self).measurable_piecewise continuousOn_const measurableSet_Ioc

theorem v_nonneg {h : R3 → ℝ} (hv : ∀ t, 0 < t → 0 ≤ raw.vStar h t) (t : ℝ) :
    0 ≤ raw.v h t := by
  unfold Units.v
  split_ifs with ht
  · exact hv t ht.1
  · exact le_rfl

private theorem rpow_div_self {t : ℝ} (ht : 0 < t) (p : ℝ) :
    t^p / t = t^(p-1) := (Real.rpow_sub_one ht.ne' p).symm

private theorem rpow_div_sq {t : ℝ} (ht : 0 < t) (p : ℝ) :
    t^p / t^2 = t^(p-2) := by
  simpa only [Real.rpow_two] using (Real.rpow_sub ht p 2).symm

/-- The integrated Euler inequality, including the singular endpoint. -/
private theorem euler_deficit {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (h9 : L9Statement) (h11c : L11cStatement) (u : ℝ) (hu : 0 < u) :
    let I := raw.power h
    let e := fun t : ℝ => t^(1/3 : ℝ) * (1-t/u) * raw.v h t
    IntegrableOn e (Ioo 0 u) ∧
      u^(2/3 : ℝ)/2 * (∫ t in Ioo 0 u, e t) ≤ I*u^(2/3 : ℝ)-raw.B h u := by
  dsimp only
  let I := raw.power h
  let B := raw.B h
  let v := raw.v h
  let e := fun t : ℝ => t^(1/3 : ℝ) * (1-t/u) * v t
  obtain ⟨_, hb, hbBounds⟩ := h9 hh
  obtain ⟨hvCont, hvBounds, _⟩ := h11c hh
  have hv0 := fun t ht => (hvBounds t ht).2
  have hI : 0 ≤ I := by
    have h := (hbBounds 1 zero_lt_one).2.2.2.1
    simpa only [Real.one_rpow, mul_one] using h.1.le.trans h.2
  have hb1 : ContDiffOn ℝ 1 (deriv B) (Ioi 0) :=
    hb.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hdB {t : ℝ} (ht : 0 < t) : HasDerivAt B (deriv B t) t :=
    ((hb.differentiableOn (by norm_num) t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have hdB1 {t : ℝ} (ht : 0 < t) : HasDerivAt (deriv B) (d2 B t) t :=
    ((hb1.differentiableOn (by norm_num) t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  let M := fun t : ℝ => (2/3)*t^(1/3 : ℝ)*B t-t^(4/3 : ℝ)*deriv B t
  let M' := fun t : ℝ => (2/9)*t^(-2/3 : ℝ)*B t-(2/3)*t^(1/3 : ℝ)*deriv B t-t^(4/3 : ℝ)*d2 B t
  have hM {t : ℝ} (ht : 0 < t) : HasDerivAt M (M' t) t := by
    have h := (((Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := (1/3 : ℝ))).const_mul
      (2/3 : ℝ)).mul (hdB ht)).sub
      ((Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := (4/3 : ℝ))).mul (hdB1 ht))
    exact (h.congr_of_eventuallyEq (.of_forall fun _ => rfl)).congr_deriv (by
      dsimp [M']
      rw [show (1/3 : ℝ)-1 = -2/3 by norm_num, show (4/3 : ℝ)-1 = 1/3 by norm_num]
      ring)
  have hM' {t : ℝ} (ht : 0 < t) : t^(4/3 : ℝ)/2 * v t ≤ M' t := by
    have hB := (hvBounds t ht).1
    have he₁ : t^(4/3 : ℝ) / t = t^(1/3 : ℝ) := by
      rw [rpow_div_self ht]
      norm_num
    have he₂ : t^(4/3 : ℝ) / t^2 = t^(-2/3 : ℝ) := by
      rw [rpow_div_sq ht]
      norm_num
    have he : M' t = t^(4/3 : ℝ)/2 * raw.vStar h t +
        t^(4/3 : ℝ)/(2*B t) * (deriv B t-2*B t/(3*t))^2 := by
      dsimp only [M', Units.vStar, B]
      rw [← he₁, ← he₂]
      field_simp [hB.ne', ht.ne']
      ring
    have hvle : v t ≤ raw.vStar h t := by
      unfold v Units.v
      split_ifs
      · rfl
      · exact hv0 t ht
    rw [he]
    exact (mul_le_mul_of_nonneg_left hvle (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  have hMmono : MonotoneOn M (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ))
    · exact fun t ht => (hM ht).continuousAt.continuousWithinAt
    · rw [isOpen_Ioi.interior_eq]
      exact fun t ht => (hM ht).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioi.interior_eq]
      intro t ht
      rw [(hM ht).deriv]
      exact (mul_nonneg (div_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (by norm_num))
      (v_nonneg hv0 t)).trans (hM' ht)
  have M_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ M s := by
    have hlim : Tendsto (fun t : ℝ => -I*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => -I*t) := by fun_prop
      simpa only [mul_zero] using
        (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ))
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)] with t ht ht'
    have ht0 : 0 < t := ht
    have hpow : t^(4/3 : ℝ)*t^(-(1/3) : ℝ) = t := by
      rw [← Real.rpow_add ht0]
      norm_num
    have hBt := (hbBounds t ht0).2.2.2
    calc
      -I*t = -(t^(4/3 : ℝ)*(I*t^(-(1/3) : ℝ))) := by rw [mul_left_comm, hpow]; ring
      _ ≤ M t := by
        change _ ≤ (2/3)*t^(1/3 : ℝ)*B t-t^(4/3 : ℝ)*deriv B t
        have hb0 : 0 ≤ B t := hBt.1.1.le
        have hnon : 0 ≤ (2/3)*t^(1/3 : ℝ)*B t := by positivity
        linarith [mul_le_mul_of_nonneg_left hBt.2.1.2 (Real.rpow_nonneg ht0.le (4/3 : ℝ))]
      _ ≤ M s := hMmono ht hs ht'.le
  let J := fun t : ℝ => I - t^(-2/3 : ℝ)*B t
  have hJ {t : ℝ} (ht : 0 < t) : HasDerivAt J (M t/t^2) t := by
    have h := (hasDerivAt_const t I).sub
      ((Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := (-2/3 : ℝ))).mul (hdB ht))
    exact (h.congr_of_eventuallyEq (.of_forall fun _ => rfl)).congr_deriv (by
      simp only [M, zero_sub, show (-2/3 : ℝ)-1 = -5/3 by norm_num]
      rw [show ((2/3)*t^(1/3 : ℝ)*B t-t^(4/3 : ℝ)*deriv B t)/t^2 =
        (2/3)*(t^(1/3 : ℝ)/t^2)*B t-(t^(4/3 : ℝ)/t^2)*deriv B t by ring,
        rpow_div_sq ht, rpow_div_sq ht]
      ring_nf)
  have hJbounds {t : ℝ} (ht : 0 < t) : J t ∈ Icc 0 I := by
    have hBt := (hbBounds t ht).2.2.2.1
    have hpow : t^(-2/3 : ℝ)*t^(2/3 : ℝ) = 1 := by rw [← Real.rpow_add ht]; norm_num
    have hh := mul_le_mul_of_nonneg_left hBt.2 (Real.rpow_nonneg ht.le (-2/3 : ℝ))
    rw [mul_left_comm, hpow, mul_one] at hh
    exact ⟨sub_nonneg.mpr hh, sub_le_self _ (mul_nonneg (Real.rpow_nonneg ht.le _) hBt.1.le)⟩
  let P := fun t : ℝ => 2*(J t+(t⁻¹-u⁻¹)*M t)
  let P' := fun t : ℝ => 2*(t⁻¹-u⁻¹)*M' t
  have hP {t : ℝ} (ht : 0 < t) : HasDerivAt P (P' t) t := by
    have h := ((hJ ht).add
      ((((hasDerivAt_inv ht.ne').sub_const u⁻¹)).mul (hM ht))).const_mul (2 : ℝ)
    exact (h.congr_of_eventuallyEq (.of_forall fun _ => rfl)).congr_deriv (by
      dsimp only [P']
      ring)
  have hP' {t : ℝ} (ht : 0 < t) (htu : t ≤ u) : e t ≤ P' t := by
    have hfac : 0 ≤ t⁻¹-u⁻¹ := sub_nonneg.mpr (inv_le_inv₀ hu ht |>.mpr htu)
    calc
      e t = (2*(t⁻¹-u⁻¹))*(t^(4/3 : ℝ)/2*v t) := by
        dsimp [e]
        have h : t^(4/3 : ℝ)/t = t^(1/3 : ℝ) := by rw [rpow_div_self ht]; norm_num
        rw [← h]
        field_simp [ht.ne', hu.ne']
      _ ≤ P' t := mul_le_mul_of_nonneg_left (hM' ht) (by positivity)
  have hPpos {t : ℝ} (ht : 0 < t) (htu : t ≤ u) : 0 ≤ P t := by
    have hfac : 0 ≤ t⁻¹-u⁻¹ := sub_nonneg.mpr (inv_le_inv₀ hu ht |>.mpr htu)
    exact mul_nonneg (by norm_num) (add_nonneg (hJbounds ht).1 (mul_nonneg hfac (M_nonneg ht)))
  have heMeas : Measurable e := by
    exact ((by fun_prop : Measurable (fun t : ℝ => t^(1/3 : ℝ) * (1-t/u))).mul (v_measurable hvCont))
  have he0 {t : ℝ} (ht : 0 < t) (htu : t ≤ u) : 0 ≤ e t :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (sub_nonneg.mpr ((div_le_one hu).mpr htu)))
      (v_nonneg hv0 t)
  have hlocal {s : ℝ} (hs : 0 < s) (hsu : s ≤ u) :
      IntegrableOn e (Ioc s u) ∧ (∫ t in Ioc s u, e t) ≤ 2*J u := by
    have himajor : IntegrableOn (fun t : ℝ => t^(1/3 : ℝ)*(1-t/u)*raw.vStar h t) (Ioc s u) := by
      have hc : ContinuousOn (fun t : ℝ => t^(1/3 : ℝ)*(1-t/u)*raw.vStar h t) (Icc s u) :=
        (by fun_prop (disch := norm_num) : Continuous (fun t : ℝ => t^(1/3 : ℝ)*(1-t/u))).continuousOn.mul
          (hvCont.mono fun _ (ht : _ ∈ Icc s u) => hs.trans_le ht.1)
      exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hei : IntegrableOn e (Ioc s u) := by
      refine himajor.mono' heMeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 := hs.trans ht.1
      rw [Real.norm_of_nonneg (he0 ht0 ht.2)]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.rpow_nonneg ht0.le _)
        (sub_nonneg.mpr ((div_le_one hu).mpr ht.2)))
      unfold v Units.v
      split_ifs
      · rfl
      · exact hv0 t ht0
    have hpc : ContinuousOn P' (Icc s u) := by
      have hIoi : Icc s u ⊆ Ioi (0:ℝ) := fun _ ht => hs.trans_le ht.1
      have hM'cont : ContinuousOn M' (Icc s u) := by
        have hB0 : ContinuousOn B (Icc s u) := hb.continuousOn.mono hIoi
        have hB1 : ContinuousOn (deriv B) (Icc s u) := hb1.continuousOn.mono hIoi
        have hB2 : ContinuousOn (d2 B) (Icc s u) :=
          (hb1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hIoi
        have hr : ContinuousOn (fun t : ℝ => t^(-2/3 : ℝ)) (Icc s u) :=
          continuousOn_id.rpow_const fun _ ht => Or.inl (hs.trans_le ht.1).ne'
        have hr1 : ContinuousOn (fun t : ℝ => t^(1/3 : ℝ)) (Icc s u) :=
          (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).continuousOn
        have hr4 : ContinuousOn (fun t : ℝ => t^(4/3 : ℝ)) (Icc s u) :=
          (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 4/3)).continuousOn
        have h1 : ContinuousOn (fun t : ℝ => (2/9 : ℝ) * t^(-2/3 : ℝ) * B t) (Icc s u) :=
          ((continuousOn_const : ContinuousOn (fun _ : ℝ => (2/9 : ℝ)) (Icc s u)).mul hr).mul hB0
        have h2 : ContinuousOn (fun t : ℝ => (2/3 : ℝ) * t^(1/3 : ℝ) * deriv B t) (Icc s u) :=
          ((continuousOn_const : ContinuousOn (fun _ : ℝ => (2/3 : ℝ)) (Icc s u)).mul hr1).mul hB1
        have h3 : ContinuousOn (fun t : ℝ => t^(4/3 : ℝ) * d2 B t) (Icc s u) :=
          hr4.mul hB2
        exact (h1.sub h2).sub h3
      have hinv : ContinuousOn (fun t : ℝ => t⁻¹) (Icc s u) :=
        continuousOn_id.inv₀ fun _ ht => (hs.trans_le ht.1).ne'
      have hfac : ContinuousOn (fun t : ℝ => 2 * (t⁻¹ - u⁻¹)) (Icc s u) :=
        (continuousOn_const : ContinuousOn (fun _ : ℝ => (2 : ℝ)) (Icc s u)).mul
          (hinv.sub (continuousOn_const : ContinuousOn (fun _ : ℝ => u⁻¹) (Icc s u)))
      exact hfac.mul hM'cont
    refine ⟨hei, ?_⟩
    have hfti := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := s) (b := u) (fun t ht => by
        rw [uIcc_of_le hsu] at ht
        exact hP (hs.trans_le ht.1))
      (hpc.intervalIntegrable_of_Icc hsu)
    have hc := intervalIntegral.integral_mono_on hsu
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsu).mpr hei)
      (hpc.intervalIntegrable_of_Icc hsu) (fun t ht => hP' (hs.trans_le ht.1) ht.2)
    rw [intervalIntegral.integral_of_le hsu] at hc
    rw [hfti] at hc
    have hPu : P u = 2*J u := by simp [P]
    rw [hPu] at hc
    exact hc.trans (sub_le_self _ (hPpos hs hsu))
  let δ := fun n : ℕ => u * (((n:ℝ)+1)⁻¹)
  have hδ0 (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδu (n : ℕ) : δ n ≤ u :=
    mul_le_of_le_one_right hu.le ((inv_le_one₀ (by positivity : 0 < (n:ℝ)+1)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [δ, Function.comp_def, mul_zero] using (tendsto_inv_atTop_zero.comp hn).const_mul u
  have hei : IntegrableOn e (Ioc 0 u) := by
    apply integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := 2*J u)
      (fun n => (hlocal (hδ0 n) (hδu n)).1) hδ
    exact Eventually.of_forall fun n => by
      have heq : (∫ t in Ioc (δ n) u, ‖e t‖) = ∫ t in Ioc (δ n) u, e t :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht =>
          Real.norm_of_nonneg (he0 ((hδ0 n).trans ht.1) ht.2)
      rw [heq]
      exact (hlocal (hδ0 n) (hδu n)).2
  let g := (Ioc 0 u).indicator e
  have hgi : Integrable g volume := (integrable_indicator_iff measurableSet_Ioc).mpr hei
  have hglim : Tendsto (fun n => ∫ t in δ n..u, g t) atTop (𝓝 (∫ t in (0:ℝ)..u, g t)) := by
    have hc : Continuous (fun s : ℝ => -(∫ t in u..s, g t)) :=
      (intervalIntegral.continuous_primitive (fun _ _ => hgi.intervalIntegrable) u).neg
    have hl := hc.continuousAt.tendsto.comp hδ
    simpa only [Function.comp_def, intervalIntegral.integral_symm (a := u)] using hl
  have heI {s : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
      (∫ t in s..u, g t) = ∫ t in Ioc s u, e t := by
    rw [intervalIntegral.integral_of_le hsu]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
      indicator_of_mem (show t ∈ Ioc (0:ℝ) u from ⟨hs.trans_lt ht.1, ht.2⟩) _
  rw [heI le_rfl hu.le] at hglim
  have hbound := le_of_tendsto hglim (Eventually.of_forall fun n => by
    rw [heI (hδ0 n).le (hδu n)]
    exact (hlocal (hδ0 n) (hδu n)).2)
  rw [integral_Ioc_eq_integral_Ioo] at hbound
  refine ⟨(integrableOn_Ioc_iff_integrableOn_Ioo (f := e)).mp hei, ?_⟩
  calc
    _ ≤ u^(2/3 : ℝ)/2 * (2*J u) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = I*u^(2/3 : ℝ)-B u := by
      dsimp [J]
      have he : u^(2/3 : ℝ)*u^(-2/3 : ℝ) = 1 := by rw [← Real.rpow_add hu]; norm_num
      linear_combination -B u*he


theorem l16_of (h9 : L9Statement) (h11c : L11cStatement) : L16Statement := by
  intro h C A hh
  dsimp only
  let I := raw.power h
  let g := fun t : ℝ => t^(1/3 : ℝ)*raw.v h t
  let e := fun u t : ℝ => t^(1/3 : ℝ)*(1-t/u)*raw.v h t
  have hdef := euler_deficit hh h9 h11c
  obtain ⟨hvCont, hvBounds, _⟩ := h11c hh
  obtain ⟨_, hb, hbBounds⟩ := h9 hh
  have hvm := v_measurable hvCont
  have hgm : Measurable g := (measurable_id.pow_const _).mul hvm
  have hg0 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ g t :=
    mul_nonneg (Real.rpow_nonneg ht _) (v_nonneg (fun s hs => (hvBounds s hs).2) t)
  have hhalf {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : g t / 2 ≤ e 2 t := by
    have hb : (1/2:ℝ) ≤ 1-t/2 := by linarith [ht.2]
    have he := mul_le_mul_of_nonneg_left hb (hg0 ht.1.le)
    dsimp [e, g] at *
    linarith only [he]
  obtain ⟨hi₂, h₂⟩ := hdef 2 (by norm_num)
  have hpos : 0 < (2:ℝ)^(2/3 : ℝ) := by positivity
  have hB₂ := (hbBounds 2 (by norm_num)).2.2.2.1.1.le
  have h₂' : (∫ t in Ioo (0:ℝ) 2, e 2 t) ≤ 2*I := by
    change (2:ℝ)^(2/3 : ℝ)/2 * (∫ t in Ioo (0:ℝ) 2, e 2 t) ≤ _ at h₂
    apply (mul_le_mul_iff_of_pos_left hpos).mp
    nlinarith only [h₂, hB₂]
  have hsubset : Ioo (0:ℝ) 1 ⊆ Ioo 0 2 := fun _ ht => ⟨ht.1, ht.2.trans (by norm_num)⟩
  have hi₂' : Integrable (e 2) du := hi₂.mono_set hsubset
  have hgi : Integrable g du := by
    refine (hi₂'.const_mul 2).mono' hgm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (hg0 ht.1.le)]
    linarith only [hhalf ht]
  have hgbudget : (∫ t, g t ∂du) ≤ 4*I := by
    have h₁ : (∫ t, g t ∂du) ≤ ∫ t, 2*e 2 t ∂du := by
      apply integral_mono_ae hgi (hi₂'.const_mul 2)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      linarith only [hhalf ht]
    have h₂small : (∫ t, e 2 t ∂du) ≤ ∫ t in Ioo (0:ℝ) 2, e 2 t := by
      rw [← Measure.restrict_restrict_of_subset hsubset]
      apply setIntegral_le_integral hi₂
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht0 : 0 < t := ht.1
      have htn : t ≤ 2 := ht.2.le
      have h : 0 ≤ raw.v h t := v_nonneg (fun s hs => (hvBounds s hs).2) t
      dsimp [e]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _)
        (sub_nonneg.mpr ((div_le_one (by norm_num : (0:ℝ) < 2)).mpr htn))) h
    rw [integral_const_mul] at h₁
    linarith only [h₁, h₂small, h₂']
  have hwi : Integrable (fun t => W t*raw.v h t) du := by
    refine (hgi.const_mul (6/5)).mono'
      (W_continuous.measurable.mul hvm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hw := W_bounds (Ioo_subset_Icc_self ht)
    have hv := v_nonneg (fun s hs => (hvBounds s hs).2) t
    rw [Real.norm_of_nonneg (mul_nonneg hw.1 hv)]
    exact (mul_le_mul_of_nonneg_right hw.2 hv).trans_eq (mul_assoc _ _ _)
  have hbulkMeas : AEStronglyMeasurable (bulkTerm h) du := by
    have hbm : AEMeasurable (raw.B h) du :=
      (hb.continuousOn.mono Ioo_subset_Ioi_self).aemeasurable measurableSet_Ioo
    exact ((S.bulkLaw_measurable.add (S.bulkLaw_measurable.pow_const 2)).aemeasurable.mul
      hbm).aestronglyMeasurable
  have hbulk : Integrable (bulkTerm h) du := by
    refine (eulerWeight_integrates.1.const_mul I).mono' hbulkMeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hB := (hbBounds u hu.1).2.2.2.1
    have hf := add_nonneg (S.bulkLaw_nonneg u) (sq_nonneg (bulkLaw u))
    rw [bulkTerm, Real.norm_of_nonneg (mul_nonneg hf hB.1.le)]
    exact (mul_le_mul_of_nonneg_left hB.2 hf).trans_eq (by unfold eulerWeight; ring)
  let F := fun p : ℝ × ℝ => if p.2 < p.1 then eulerWeight p.1 * e p.1 p.2 else 0
  have hewm : Measurable eulerWeight :=
    (S.bulkLaw_measurable.add (S.bulkLaw_measurable.pow_const 2)).mul (measurable_id.pow_const _)
  have hFm : Measurable F := by
    refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
    exact (hewm.comp measurable_fst).mul
      (((measurable_snd.pow_const (1/3:ℝ)).mul
        ((measurable_const (a := (1 : ℝ))).sub (measurable_snd.div measurable_fst))).mul (hvm.comp measurable_snd))
  have hFi : Integrable F ((du).prod du) := by
    refine (eulerWeight_integrates.1.mul_prod hgi).mono' hFm.aestronglyMeasurable ?_
    have hmem : ∀ᵐ p : ℝ × ℝ ∂((du).prod du), p ∈ (Ioo 0 1 ×ˢ Ioo 0 1) := by
      apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact ⟨hu, ht⟩
    filter_upwards [hmem] with p hp
    rcases p with ⟨u,t⟩
    obtain ⟨hu, ht⟩ := hp
    change u ∈ Ioo (0:ℝ) 1 at hu
    change t ∈ Ioo (0:ℝ) 1 at ht
    have h := hg0 ht.1.le
    dsimp only [F]
    split_ifs with ht'
    · have h0 : 0 ≤ 1-t/u := sub_nonneg.mpr ((div_le_one hu.1).mpr ht'.le)
      have h1 : 1-t/u ≤ 1 := sub_le_self _ (div_nonneg ht.1.le hu.1.le)
      have he : e u t = g t * (1-t/u) := by dsimp [e, g]; ring
      rw [he, Real.norm_of_nonneg (mul_nonneg (eulerWeight_nonneg u) (mul_nonneg h h0))]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h h1) (eulerWeight_nonneg u)
    · simpa using mul_nonneg (eulerWeight_nonneg u) h
  have hleft {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
      (∫ t, F (u,t) ∂du) = eulerWeight u * ∫ t in Ioo 0 u, e u t := by
    have hs : (Iio u) ∩ Ioo (0:ℝ) 1 = Ioo 0 u := by
      ext t
      exact ⟨fun ht => ⟨ht.2.1, ht.1⟩, fun ht => ⟨ht.2, ht.1, ht.2.trans hu.2⟩⟩
    change (∫ t, (Iio u).indicator (fun t => eulerWeight u * e u t) t ∂du) = _
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hs,
      integral_const_mul]
  have hright {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
      (∫ u, F (u,t) ∂du) = (1/2)*(W t*raw.v h t) := by
    have hs : (Ioi t) ∩ Ioo (0:ℝ) 1 = Ioo t 1 := by
      ext u
      exact ⟨fun hu => ⟨hu.1, hu.2.2⟩, fun hu => ⟨hu.1, ht.1.trans hu.1, hu.2⟩⟩
    change (∫ u, (Ioi t).indicator (fun u => eulerWeight u * e u t) u ∂du) = _
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hs]
    have heq : (∫ u in Ioo t 1, eulerWeight u * e u t) =
        g t * ∫ u in Ioo t 1, eulerWeight u * (1-t/u) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u _
      dsimp [e, g]
      ring
    rw [heq, (W_as_integral ⟨ht.1, ht.2.le⟩).2]
    dsimp [g]
    ring
  have hFval : (∫ p, F p ∂((du).prod du)) =
      (1/2) * ∫ t, W t * raw.v h t ∂du := by
    rw [integral_prod_symm _ hFi, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hright ht
  have hcost : (1/2)*(∫ p, F p ∂((du).prod du)) ≤ (3/5)*I - ∫ u, bulkTerm h u ∂du := by
    rw [integral_prod _ hFi, ← integral_const_mul, mul_comm (3/5 : ℝ) I, ← eulerWeight_integrates.2,
      ← integral_const_mul, ← integral_sub (eulerWeight_integrates.1.const_mul I) hbulk]
    apply integral_mono_ae (hFi.integral_prod_left.const_mul (1/2))
      ((eulerWeight_integrates.1.const_mul I).sub hbulk)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [hleft hu]
    have hdeficit := (hdef u hu.1).2
    have hn := add_nonneg (S.bulkLaw_nonneg u) (sq_nonneg (bulkLaw u))
    have hmul := mul_le_mul_of_nonneg_left hdeficit hn
    change (1/2:ℝ) * _ ≤ I * eulerWeight u - bulkTerm h u
    unfold eulerWeight bulkTerm
    convert hmul using 1 <;> ring
  rw [hFval] at hcost
  exact ⟨by linarith only [hcost], hbulk, hwi, hdef, hgi, hgbudget,
    W_continuous.continuousOn, W_zero, fun _ => W_bounds, fun _ => W_as_integral⟩

end

end LiebOxford.Blueprint.C0.Z
