module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacGrazeMeas
public import Kinetic.KacTimesLandau
public import Kinetic.GrazeRate

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.Kac
open Weak

variable {γ : ℝ} {u : Density}

/-- A density with a Gaussian factor. -/
def shade (a : ℝ) (u : Density) (v : Vel) : ℝ := Real.exp (-a * ‖v‖^2) * u v

/-- The factor of a pair. It does not change under a collision. -/
def veil (a : ℝ) (p : Pair) : ℝ := Real.exp (-a * (2*‖p.1‖^2 + ‖p.2‖^2/2))

theorem veil_pos (a : ℝ) (p : Pair) : 0 < veil a p := Real.exp_pos _

theorem veil_smooth (a : ℝ) : ContDiff ℝ ∞ (veil a) := by
  have h₁ : ContDiff ℝ ∞ fun p : Pair => ‖p.1‖^2 := contDiff_fst.norm_sq ℝ
  have h₂ : ContDiff ℝ ∞ fun p : Pair => ‖p.2‖^2 := contDiff_snd.norm_sq ℝ
  exact (contDiff_const.mul ((contDiff_const.mul h₁).add (h₂.div_const 2))).exp

theorem veil_radial (a : ℝ) (c k l : Vel) (h : ‖l‖ = ‖k‖) : veil a (c,l) = veil a (c,k) := by
  simp only [veil,h]

theorem shade_pair (a : ℝ) (u : Density) (p : Pair) : binaryDensity (shade a u) p = veil a p * binaryDensity u p := by
  have h : ‖p.1 + (1/2:ℝ) • p.2‖^2 + ‖p.1 - (1/2:ℝ) • p.2‖^2 = 2*‖p.1‖^2 + ‖p.2‖^2/2 := by
    have := parallelogram_law_with_norm ℝ p.1 ((1/2:ℝ) • p.2)
    have hn : ‖(1/2:ℝ) • p.2‖ = ‖p.2‖/2 := by
      rw [norm_smul]
      norm_num
      ring
    rw [hn] at this
    nlinarith
  change shade a u (p.1 + (1/2:ℝ) • p.2) * shade a u (p.1 - (1/2:ℝ) • p.2) =
    veil a p * (u (p.1 + (1/2:ℝ) • p.2) * u (p.1 - (1/2:ℝ) • p.2))
  rw [shade,shade,veil,← h,mul_add,Real.exp_add]
  ring

theorem shade_back (a : ℝ) (u : Density) : shade (-a) (shade a u) = u := by
  funext v
  rw [shade,shade,← mul_assoc,← Real.exp_add]
  simp

/-- The factor passes through the angular derivative. -/
theorem shade_gradient (a : ℝ) {G : VectorField} (h : AngularGradient u G) :
    AngularGradient (shade a u) (fun p => veil a p • G p) := by
  have hopen : IsOpen offAxis := isOpen_ne_fun continuous_snd continuous_const
  refine ⟨h.1.continuousOn_smul hopen.isLocallyClosed (veil_smooth a).continuous.continuousOn,?_,?_⟩
  · filter_upwards [h.2.1] with p hp h0
    have h₁ : veil a p * pairValue u p.1 p.2 = 0 := (shade_pair a u p).symm.trans h0
    rw [hp ((mul_eq_zero.mp h₁).resolve_left (veil_pos a p).ne'),smul_zero]
  · intro φ h₁ h₂ h₃ i
    have hs := (veil_smooth a).mul h₁
    have := h.2.2 (fun p => veil a p * φ p) hs h₂.mul_left ((tsupport_mul_subset_right).trans h₃) i
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) (this.trans ?_)
    · change (veil a p • G p) i * φ p = G p i * (veil a p * φ p)
      rw [PiLp.smul_apply,smul_eq_mul]
      ring
    · congr 1
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only
      rw [Graze.rotationD_radial (h₁.differentiable (by simp)) (hs.differentiable (by simp)) (veil_radial a) p i]
      have h₄ : pairValue (shade a u) p.1 p.2 = veil a p * pairValue u p.1 p.2 := shade_pair a u p
      rw [h₄]
      ring

theorem quadratic_scale {c x y : ℝ} (hc : 0 < c) : quadratic (c*x) (c*y) = ENNReal.ofReal c * quadratic x y := by
  unfold quadratic
  by_cases hx : x = 0
  · simp [hx]
  have h₁ : c*x ≠ 0 := mul_ne_zero hc.ne' hx
  rw [if_neg hx,if_neg h₁]
  by_cases hy : y = 0
  · rw [if_pos hy,if_pos (by rw [hy,mul_zero]),ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
  · rw [if_neg hy,if_neg (mul_ne_zero hc.ne' hy),← ENNReal.ofReal_mul hc.le]
    congr 1
    field_simp

theorem shade_production (a : ℝ) {G : VectorField} (h : AngularGradient u G) : productionL γ (shade a u) =
    2 * ∫⁻ p : Pair, ENNReal.ofReal (veil a p) * (ENNReal.ofReal (‖p.2‖ ^ γ) *
      quadratic ‖G p‖ (pairValue u p.1 p.2)) := by
  rw [production_eq_of_gradient (shade_gradient a h),productionWith]
  congr 1
  refine lintegral_congr fun p => ?_
  have h₁ : pairValue (shade a u) p.1 p.2 = veil a p * pairValue u p.1 p.2 := shade_pair a u p
  rw [h₁,norm_smul,Real.norm_of_nonneg (veil_pos a p).le,quadratic_scale (veil_pos a p)]
  ring

/-- The production is the supremum over the damped densities. -/
theorem shade_sup (hu : Measurable u) : productionL γ u = ⨆ j : ℕ, productionL γ (shade (1/((j:ℝ)+1)) u) := by
  by_cases hG : ∃ G, AngularGradient u G
  · obtain ⟨G₀,hG₀⟩ := hG
    have h := gradient_congr hG₀ (selected_ae hG₀).symm
    let I (p : Pair) : ℝ≥0∞ := ENNReal.ofReal (‖p.2‖ ^ γ) * quadratic ‖selected u p‖ (pairValue u p.1 p.2)
    have hIm : Measurable I := by
      have h₁ : Measurable (fun p : Pair => ENNReal.ofReal (‖p.2‖^γ)) := by fun_prop
      have h₂ : Measurable fun p : Pair => ‖selected u p‖ := (Weak.selected_meas hu).norm
      have h₃ : Measurable fun p : Pair => pairValue u p.1 p.2 := binary_measurable hu
      refine h₁.mul ?_
      unfold quadratic
      exact Measurable.ite (measurableSet_eq_fun h₂ measurable_const) measurable_const
        (Measurable.ite (measurableSet_eq_fun h₃ measurable_const) measurable_const
          ((h₂.pow_const 2).div h₃).ennreal_ofReal)
    have hvm (a : ℝ) : Measurable fun p => ENNReal.ofReal (veil a p) :=
      (veil_smooth a).continuous.measurable.ennreal_ofReal
    have he : productionL γ u = 2 * ∫⁻ p, I p := production_eq_of_gradient h
    simp only [shade_production _ h]
    apply le_antisymm
    · rw [he]
      have hlim (p : Pair) : Tendsto (fun j : ℕ => ENNReal.ofReal (veil (1/((j:ℝ)+1)) p) * I p) atTop (𝓝 (I p)) := by
        have h₁ : Tendsto (fun j : ℕ => veil (1/((j:ℝ)+1)) p) atTop (𝓝 1) := by
          have h₂ : Tendsto (fun j : ℕ => Real.exp (-(1/((j:ℝ)+1)) * (2*‖p.1‖^2 + ‖p.2‖^2/2))) atTop (𝓝 (Real.exp 0)) := by
            refine (Real.continuous_exp.tendsto _).comp ?_
            simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg).mul_const (2*‖p.1‖^2 + ‖p.2‖^2/2)
          rwa [Real.exp_zero] at h₂
        have h₃ := (ENNReal.continuous_ofReal.tendsto 1).comp h₁
        rw [ENNReal.ofReal_one] at h₃
        have h₄ := ENNReal.Tendsto.mul_const (b := I p) h₃ (Or.inl one_ne_zero)
        rwa [one_mul] at h₄
      have hf : (∫⁻ p, I p) ≤ liminf (fun j : ℕ => ∫⁻ p, ENNReal.ofReal (veil (1/((j:ℝ)+1)) p) * I p) atTop := by
        refine le_trans (le_of_eq (lintegral_congr fun p => (hlim p).liminf_eq.symm)) ?_
        exact lintegral_liminf_le fun j => (hvm _).mul hIm
      calc 2 * ∫⁻ p, I p ≤ 2 * liminf (fun j : ℕ => ∫⁻ p, ENNReal.ofReal (veil (1/((j:ℝ)+1)) p) * I p) atTop :=
            mul_le_mul_of_nonneg_left hf (by norm_num)
        _ = liminf (fun j : ℕ => 2 * ∫⁻ p, ENNReal.ofReal (veil (1/((j:ℝ)+1)) p) * I p) atTop :=
            (ENNReal.liminf_const_mul_of_ne_top (by norm_num)).symm
        _ ≤ _ := liminf_le_of_frequently_le' (Eventually.of_forall fun j =>
            le_iSup (fun j : ℕ => 2 * ∫⁻ p, ENNReal.ofReal (veil (1/((j:ℝ)+1)) p) * I p) j).frequently
    · refine iSup_le fun j => ?_
      rw [he]
      refine mul_le_mul_of_nonneg_left (lintegral_mono fun p => ?_) (by norm_num)
      refine mul_le_of_le_one_left (by positivity) ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr ?_)
      have h₁ : 0 ≤ 1/((j:ℝ)+1) := by positivity
      have h₂ : 0 ≤ 2*‖p.1‖^2 + ‖p.2‖^2/2 := by positivity
      nlinarith
  · have h (a : ℝ) : productionL γ (shade a u) = ⊤ := by
      unfold productionL
      rw [dif_neg]
      rintro ⟨G,hG'⟩
      exact hG ⟨_,by simpa only [shade_back] using shade_gradient (-a) hG'⟩
    have h₀ : productionL γ u = ⊤ := by
      unfold productionL
      rw [dif_neg hG]
    rw [h₀]
    simp only [h]
    exact (iSup_const (ι := ℕ)).symm

theorem shade_admissible {a : ℝ} (ha : 0 < a) (hm : Measurable u) (h0 : ∀ v, 0 ≤ u v) (hi : Integrable u) :
    Admissible (shade a u) := by
  have hem : Measurable fun v : Vel => Real.exp (-a * ‖v‖^2) := by fun_prop
  have he (v : Vel) : Real.exp (-a * ‖v‖^2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖v‖])
  refine ⟨hem.mul hm,fun v => mul_nonneg (Real.exp_pos _).le (h0 v),?_,?_⟩
  · exact hi.bdd_mul (c := 1) hem.aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact he v)
  · have : (fun v => ‖v‖^2 * shade a u v) = fun v => (‖v‖^2 * Real.exp (-a * ‖v‖^2)) * u v := by
      funext v
      rw [shade]
      ring
    rw [this]
    refine hi.bdd_mul (c := 1/a) (by fun_prop) (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h₁ := Real.add_one_le_exp (a * ‖v‖^2)
    have h₂ : Real.exp (-a * ‖v‖^2) * Real.exp (a * ‖v‖^2) = 1 := by
      rw [← Real.exp_add]
      simp
    have h₃ : a * (‖v‖^2 * Real.exp (-a * ‖v‖^2)) ≤ 1 := by
      calc a * (‖v‖^2 * Real.exp (-a * ‖v‖^2)) = (a*‖v‖^2) * Real.exp (-a * ‖v‖^2) := by ring
        _ ≤ Real.exp (a * ‖v‖^2) * Real.exp (-a * ‖v‖^2) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = 1 := by rw [mul_comm]; exact h₂
    rw [le_div_iff₀ ha]
    linarith

/-- The chosen density of any cloud is integrable. -/
theorem dens_integrable (μ : Cloud) : Integrable (dens μ) := by
  refine ⟨(dens_one μ).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (dens_nn μ))]
  haveI := densityLaw_prob still_state.1 still_state.2.1
  let r (v : Vel) := Kernel.rnDeriv selfKernel (Kernel.const Cloud (densityLaw still)) μ v
  have hrm : Measurable r := Kernel.measurable_rnDeriv_right _ _ μ
  have hle : (∫⁻ v, ENNReal.ofReal (dens μ v)) ≤ ∫⁻ v, r v ∂densityLaw still := by
    rw [densityLaw,lintegral_withDensity_eq_lintegral_mul _ still_state.1.1.ennreal_ofReal hrm]
    refine lintegral_mono fun v => ?_
    change ENNReal.ofReal ((r v).toReal * still v) ≤ ENNReal.ofReal (still v) * r v
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,mul_comm]
    exact mul_le_mul_of_nonneg_left ENNReal.ofReal_toReal_le (by positivity)
  have he : (∫⁻ v, r v ∂densityLaw still) = ∫⁻ v, (μ : Measure Vel).rnDeriv (densityLaw still) v ∂densityLaw still :=
    lintegral_congr_ae (Kernel.rnDeriv_eq_rnDeriv_measure (κ := selfKernel)
      (η := Kernel.const Cloud (densityLaw still)) (a := μ))
  refine (hle.trans (he.le.trans Measure.lintegral_rnDeriv_le)).trans_lt ?_
  exact measure_lt_top _ _

/-- The Landau production is a measurable function of the cloud. -/
theorem landau_production_cloud (hg : γ < 0) : Measurable (fun μ : Cloud => productionL γ (dens μ)) := by
  have he (μ : Cloud) : productionL γ (dens μ) = ⨆ j : ℕ, dualProduction γ (shade (1/((j:ℝ)+1)) (dens μ)) := by
    rw [shade_sup (dens_one μ)]
    refine iSup_congr fun j => ?_
    exact production_dual hg (shade_admissible (by positivity) (dens_one μ) (dens_nn μ) (dens_integrable μ))
  simp only [he]
  refine Measurable.iSup fun j => dual_meas (w := fun μ : Cloud => shade (1/((j:ℝ)+1)) (dens μ)) hg ?_
  have h₁ : Measurable fun x : Cloud × Vel => Real.exp (-(1/((j:ℝ)+1)) * ‖x.2‖^2) := by fun_prop
  exact h₁.mul dens_meas

end Kinetic.Kac
end
