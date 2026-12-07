import LO_C0_Z_Coordinate
import LO_C0_Z_Setup
import LO1486_S_Site
import Mathlib.Analysis.Calculus.ParametricIntegral

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Gradient ENNReal
open LiebOxford.Blueprint.OneSided

namespace LiebOxford.Blueprint.C0.Z

noncomputable section

open _root_.LiebOxford.Blueprint.C0.Units (raw)
local notation "ν" => Units.raw.space
local notation "du" => volume.restrict (Ioo (0 : ℝ) 1)

theorem charge_ae_interior : ∀ᵐ u ∂chargeMeasure, u ∈ Ioo (0:ℝ) 1 := by
  have : IsProbabilityMeasure chargeMeasure := l13Law.2.1
  apply (ae_mem_iff_measure_eq measurableSet_Ioo.nullMeasurableSet).mpr
  rw [l13Law.2.2.1, measure_univ]

theorem gradient_const_mul_real {U : R3 → ℝ} {y : R3} (hU : DifferentiableAt ℝ U y) (α : ℝ) :
    ∇ (fun z => α*U z) y = α • ∇ U y := by
  unfold gradient
  rw [fderiv_const_mul hU, map_smul]

theorem psi_gradient {h : R3 → ℝ} {u : ℝ} (hU : ContDiff ℝ 2 (raw.U h u)) (y : R3) :
    ∇ (raw.psi h u) y = (2/3 : ℝ) • ∇ (raw.U h u) y :=
  gradient_const_mul_real (hU.differentiable (by norm_num) y) _

/-- The integrand in the average of stopped gradients. -/
def stoppedGradient (h : R3 → ℝ) (u : ℝ) (y : R3) : R3 := (3/2 : ℝ) • ∇ (raw.psi h u) y

theorem stoppedGradient_eq {h : R3 → ℝ} {u : ℝ} (hU : ContDiff ℝ 2 (raw.U h u)) (y : R3) :
    stoppedGradient h u y = ∇ (raw.U h u) y := by
  rw [stoppedGradient, psi_gradient hU, smul_smul]
  norm_num

theorem inverseSquare_memLp (D : ℝ) :
    MemLp (fun y : R3 => D/(1+‖y‖)^2) 2 ν := by
  have hc : Continuous (fun y : R3 => D/(1+‖y‖)^2) := by
    fun_prop (disch := intro _; positivity)
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ?_
  refine ((integrable_raw_iff.mpr S.integrable_siteGradient_bound).const_mul (D^2)).congr
    (ae_of_all _ fun y => ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs, div_pow]
  ring

theorem Q_average {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (hden : DensityIntegrabilityStatement) (h6 : L6Statement)
    (hQ : ∀ y, raw.Q h y = (3/2)*(∫ u, bulkLaw u * raw.psi h u y ∂du)) :
    ContDiff ℝ 1 (raw.Q h) ∧ FieldDecay (raw.Q h) (greenBound (raw.mass h) A 1) (greenBound (raw.mass h) A 2) ∧
      (∀ y, Integrates chargeMeasure (fun u => (3/2)*raw.psi h u y) (raw.Q h y)) ∧
      (∀ y, Integrates chargeMeasure (fun u => stoppedGradient h u y) (∇ (raw.Q h) y)) ∧
      MemLp (∇ (raw.Q h)) 2 ν := by
  have : IsProbabilityMeasure chargeMeasure := l13Law.2.1
  let Q := raw.Q h
  let F := fun y u => (3/2 : ℝ)*raw.psi h u y
  let G := stoppedGradient h
  let D₀ := greenBound (raw.mass h) A 1
  let D₁ := greenBound (raw.mass h) A 2
  have hD₀ : 0 ≤ D₀ := by
    have hm := (hden hh).2.2.1
    have ha := hh.decay_pos
    dsimp [D₀, greenBound]
    norm_num
    positivity
  have hD₁ : 0 ≤ D₁ := by
    have hm := (hden hh).2.2.1
    have ha := hh.decay_pos
    dsimp [D₁, greenBound]
    norm_num
    positivity
  have hFm (y : R3) : Measurable (F y) :=
    ((h6 hh).1.comp (measurable_id.prodMk measurable_const)).const_mul (3/2 : ℝ)
  have hGm (y : R3) : Measurable (fun u => G u y) :=
    ((h6 hh).2.1.comp (measurable_id.prodMk measurable_const)).const_smul (3/2 : ℝ)
  have hF_eq (u : ℝ) : (fun y => F y u) = raw.U h u := by
    funext y
    dsimp [F, Units.psi]
    ring
  have hF_bound {u : ℝ} (hu : 0 ≤ u) (y : R3) : ‖F y u‖ ≤ D₀/(1+‖y‖) := by
    change |F y u| ≤ _
    have he := congr_fun (hF_eq u) y
    rw [he]
    exact ((h6 hh).2.2 u hu).2.2.2.2.1 y |>.1
  have hG_bound {u : ℝ} (hu : 0 ≤ u) (y : R3) : ‖G u y‖ ≤ D₁/(1+‖y‖)^2 := by
    change ‖stoppedGradient h u y‖ ≤ _
    rw [stoppedGradient_eq ((h6 hh).2.2 u hu).1]
    exact ((h6 hh).2.2 u hu).2.2.2.2.1 y |>.2
  have hFun (y : R3) : Integrable (F y) chargeMeasure := by
    refine (integrable_const D₀).mono' (hFm y).aestronglyMeasurable ?_
    filter_upwards [charge_ae_interior] with u hu
    exact (hF_bound hu.1.le y).trans (div_le_self hD₀ (by linarith [norm_nonneg y]))
  have hFint (y : R3) : (∫ u, F y u ∂chargeMeasure) = Q y := by
    dsimp only [Q]
    rw [charge_integral, hQ y, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun u => by dsimp [F, smul_eq_mul]; ring
  have hGun (y : R3) : Integrable (fun u => G u y) chargeMeasure := by
    refine (integrable_const D₁).mono' (hGm y).aestronglyMeasurable ?_
    filter_upwards [charge_ae_interior] with u hu
    refine (hG_bound hu.1.le y).trans (div_le_self hD₁ ?_)
    nlinarith [norm_nonneg y, sq_nonneg ‖y‖]
  let L := (InnerProductSpace.toDual ℝ R3).toContinuousLinearEquiv
  have hFd (y : R3) : HasGradientAt Q (∫ u, G u y ∂chargeMeasure) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hJ := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := F) (F' := fun y u => L (G u y)) (s := univ) (x₀ := y)
      (bound := fun _ => D₁) univ_mem
      (Eventually.of_forall fun y => (hFm y).aestronglyMeasurable) (hFun y)
      (L.continuous.measurable.comp (hGm y)).aestronglyMeasurable
      (by
        filter_upwards [charge_ae_interior] with u hu
        intro z _
        have hi : ‖L (G u z)‖ = ‖G u z‖ := (InnerProductSpace.toDual ℝ R3).norm_map _
        rw [hi]
        refine (hG_bound hu.1.le z).trans (div_le_self hD₁ ?_)
        nlinarith [norm_nonneg z, sq_nonneg ‖z‖])
      (integrable_const D₁)
      (by
        filter_upwards [charge_ae_interior] with u hu
        intro z _
        rw [hF_eq u]
        change HasFDerivAt (raw.U h u) ((InnerProductSpace.toDual ℝ R3) (stoppedGradient h u z)) z
        rw [stoppedGradient_eq ((h6 hh).2.2 u hu.1.le).1]
        exact hasGradientAt_iff_hasFDerivAt.mp
          ((((h6 hh).2.2 u hu.1.le).1.differentiable (by norm_num) z).hasGradientAt))
    have he : (fun x => ∫ u, F x u ∂chargeMeasure) = Q := funext hFint
    let Lr : R3 →L[ℝ] StrongDual ℝ R3 :=
      { toFun := fun v => L v
        map_add' := fun x y => map_add L x y
        map_smul' := fun r x => by simp
        cont := L.continuous }
    have hcomm : (∫ a, L (G a y) ∂chargeMeasure) =
        (InnerProductSpace.toDual ℝ R3) (∫ u, G u y ∂chargeMeasure) :=
      Lr.integral_comp_comm (hGun y)
    rw [he, hcomm] at hJ
    exact hJ
  have hGint (y : R3) : (∫ u, G u y ∂chargeMeasure) = ∇ Q y := (hFd y).gradient.symm
  have hGradCont : Continuous (∇ Q) := by
    rw [show ∇ Q = (fun y => ∫ u, G u y ∂chargeMeasure) from (funext hGint).symm]
    apply continuous_iff_continuousAt.mpr
    intro y
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => D₁)
      (Eventually.of_forall fun z => (hGm z).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun z => charge_ae_interior.mono fun u hu =>
        (hG_bound hu.1.le z).trans (div_le_self hD₁ (by nlinarith [norm_nonneg z, sq_nonneg ‖z‖]))
    · filter_upwards [charge_ae_interior] with u hu
      have hc : ContDiff ℝ 2 (raw.U h u) := ((h6 hh).2.2 u hu.1.le).1
      have hEq : G u = ∇ (raw.U h u) := funext (stoppedGradient_eq hc)
      rw [hEq]
      exact (L.symm.continuous.comp (hc.continuous_fderiv (by norm_num))).continuousAt
  have hQc : ContDiff ℝ 1 Q := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun y => (hasGradientAt_iff_hasFDerivAt.mp (hFd y)).differentiableAt, ?_⟩
    have he : fderiv ℝ Q = L ∘ (∇ Q) := by
      funext y
      change _ = L (∇ Q y)
      rw [← hGint y]
      exact (hasGradientAt_iff_hasFDerivAt.mp (hFd y)).fderiv
    rw [he]
    exact L.continuous.comp hGradCont
  have hdec : FieldDecay Q D₀ D₁ := by
    intro y
    constructor
    · rw [← hFint y, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have h := integral_mono_ae (hFun y).norm (integrable_const (D₀/(1+‖y‖)))
        (charge_ae_interior.mono fun u hu => hF_bound hu.1.le y)
      simpa only [integral_const, probReal_univ, one_smul] using h
    · rw [← hGint y]
      refine (norm_integral_le_integral_norm _).trans ?_
      have h := integral_mono_ae (hGun y).norm (integrable_const (D₁/(1+‖y‖)^2))
        (charge_ae_interior.mono fun u hu => hG_bound hu.1.le y)
      simpa only [integral_const, probReal_univ, one_smul] using h
  exact ⟨hQc, hdec, fun y => ⟨hFun y, hFint y⟩, fun y => ⟨hGun y, hGint y⟩,
    (inverseSquare_memLp D₁).mono hGradCont.aestronglyMeasurable
      (ae_of_all _ fun y => ((hdec y).2).trans (le_abs_self _))⟩

end

end LiebOxford.Blueprint.C0.Z
