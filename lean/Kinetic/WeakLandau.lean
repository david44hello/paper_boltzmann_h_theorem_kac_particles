module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.WeakLandauDual
public import Kinetic.WeakTail
public import Kinetic.WeakPassage
public import Kinetic.GradientTime
public import Kinetic.RadialTestCut
public import Kinetic.AngularTest
public import Kinetic.VelocityBounds

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Weak

variable {M H T γ : ℝ} {κ : ℕ → ℝ} {φ u : Density}

/-- The real density of the Landau production. -/
def landauDensity (γ : ℝ) (u : Density) (z : Pair) : ℝ :=
  ‖z.2‖ ^ γ * (‖selected u z‖^2 / binaryDensity u z)

theorem selected_meas (hu : Measurable u) : Measurable (selected u) :=
  slice_measurable (g := selectedPath (fun _ => u)) (selected_measurable (hu.comp measurable_snd)) 0

theorem gradient_of_finite (hD : productionL γ u < ⊤) : AngularGradient u (selected u) := by
  have he : ∃ G, AngularGradient u G := by
    by_contra hn
    unfold productionL at hD
    rw [dif_neg hn] at hD
    exact lt_irrefl _ hD
  obtain ⟨G,hG⟩ := he
  exact gradient_congr hG (selected_ae hG).symm

theorem landauDensity_nn (hu : Admissible u) (z : Pair) : 0 ≤ landauDensity γ u z :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (div_nonneg (sq_nonneg _) (binary_nn hu z))

theorem landauDensity_meas (hu : Admissible u) : Measurable (landauDensity γ u) :=
  (show Measurable (fun z : Pair => ‖z.2‖ ^ γ) by fun_prop).mul
    (((selected_meas hu.1).norm.pow_const 2).div (binary_measurable hu.1))

theorem landau_real (hu : Admissible u) (hD : productionL γ u < ⊤) :
    Integrable (landauDensity γ u) ∧ (productionL γ u).toReal = 2 * ∫ z, landauDensity γ u z := by
  have hG := gradient_of_finite hD
  have he : productionL γ u = 2 * ∫⁻ z : Pair, ENNReal.ofReal (landauDensity γ u z) := by
    rw [production_eq_of_gradient hG,productionWith]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hG.2.1] with z hz
    have hk : 0 ≤ ‖z.2‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
    rw [landauDensity,ENNReal.ofReal_mul hk]
    congr 1
    rcases (binary_nn hu z).eq_or_lt with h0|h0
    · rw [hz h0.symm]
      simp [quadratic]
    · exact quadratic_pos_formula h0
  have hfin : (∫⁻ z : Pair, ENNReal.ofReal (landauDensity γ u z)) < ⊤ := by
    rw [he] at hD
    by_contra hn
    rw [not_lt,top_le_iff] at hn
    rw [hn] at hD
    simp at hD
  have hi : Integrable (landauDensity γ u) := by
    refine ⟨(landauDensity_meas hu).aestronglyMeasurable,?_⟩
    rwa [hasFiniteIntegral_iff_ofReal (ae_of_all _ (landauDensity_nn hu))]
  refine ⟨hi,?_⟩
  rw [he,← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (landauDensity_nn hu)),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (integral_nonneg (landauDensity_nn hu))]
  norm_num

/-- Cauchy and Schwarz for the flux at one point. -/
theorem landau_point (hu : Admissible u) {z : Pair} (hz : 0 < ‖z.2‖)
    (h : binaryDensity u z = 0 → selected u z = 0) (y : ℝ) (hy : 0 ≤ y) :
    ‖selected u z‖ * y = Real.sqrt (landauDensity γ u z) *
      Real.sqrt (‖z.2‖ ^ (-γ) * binaryDensity u z * y^2) := by
  have hk : 0 < ‖z.2‖ ^ γ := Real.rpow_pos_of_pos hz _
  have hF := binary_nn hu z
  rw [← Real.sqrt_mul (landauDensity_nn hu z)]
  rcases hF.eq_or_lt with h0|h0
  · rw [h h0.symm,← h0]
    simp
  · rw [← Real.sqrt_sq (show 0 ≤ ‖selected u z‖ * y by positivity)]
    congr 1
    unfold landauDensity
    rw [Real.rpow_neg hz.le]
    field_simp

theorem landau_tests (hg : γ < 0) (hu : Admissible u) (hD : productionL γ u < ⊤)
    {Ψ : Fin 3 → Pair → ℝ} (h : OffTest Ψ) :
    4 * ell u Ψ - 2 * quad γ u Ψ ≤ (productionL γ u).toReal := by
  obtain ⟨hi,he⟩ := landau_real hu hD
  have hG := gradient_of_finite hD
  have hq := quad_int hg hu h
  have hm := selected_meas hu.1
  have hpt (i : Fin 3) : ∀ᵐ z : Pair, |selected u z i * Ψ i z| ≤
      landauDensity γ u z + (‖z.2‖ ^ (-γ) * ∑ i, Ψ i z ^ 2) * binaryDensity u z := by
    filter_upwards [pair_norm_pos,hG.2.1] with z hz h0
    have h₁ := landau_point (γ := γ) hu hz h0 |Ψ i z| (abs_nonneg _)
    have h₂ : |selected u z i| ≤ ‖selected u z‖ := by
      have := PiLp.norm_apply_le (selected u z) i
      rwa [Real.norm_eq_abs] at this
    have h₃ : |Ψ i z|^2 ≤ ∑ i, Ψ i z ^ 2 := by
      rw [sq_abs]
      exact Finset.single_le_sum (f := fun i => Ψ i z ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h₄ : 0 ≤ ‖z.2‖ ^ (-γ) * binaryDensity u z :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (binary_nn hu z)
    set a := landauDensity γ u z
    set b := ‖z.2‖ ^ (-γ) * binaryDensity u z * |Ψ i z|^2
    have ha : 0 ≤ a := landauDensity_nn hu z
    have hb : 0 ≤ b := by positivity
    have h₅ : Real.sqrt a * Real.sqrt b ≤ a + b := by
      nlinarith [Real.sq_sqrt ha,Real.sq_sqrt hb,sq_nonneg (Real.sqrt a - Real.sqrt b)]
    have h₆ : b ≤ ‖z.2‖ ^ (-γ) * binaryDensity u z * ∑ i, Ψ i z ^ 2 := mul_le_mul_of_nonneg_left h₃ h₄
    calc |selected u z i * Ψ i z| = |selected u z i| * |Ψ i z| := abs_mul _ _
      _ ≤ ‖selected u z‖ * |Ψ i z| := mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)
      _ ≤ a + b := by rw [h₁]; exact h₅
      _ ≤ a + ‖z.2‖ ^ (-γ) * binaryDensity u z * ∑ i, Ψ i z ^ 2 := by linarith
      _ = _ := by ring
  have hci (i : Fin 3) : Integrable (fun z => selected u z i * Ψ i z) :=
    (hi.add hq).mono' ((component_measurable hm i).mul
      (h.smooth i).continuous.measurable).aestronglyMeasurable (hpt i)
  have hell : ell u Ψ = ∫ z : Pair, ∑ i, selected u z i * Ψ i z := by
    rw [integral_finsetSum _ fun i _ => hci i]
    have h₁ (i : Fin 3) := hG.2.2 (Ψ i) (h.smooth i) (h.compact i) (h.off i) i
    simp only [h₁]
    rw [Finset.sum_neg_distrib,ell,← integral_finsetSum]
    · congr 1
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [divX,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · intro i _
      obtain ⟨C,hC⟩ := cc_bound (rotationD_cont (h.smooth i) i) (rotationD_compact (h.compact i) i)
      refine (pair_bounded_int (binary_integrable hu.2.2.1)
        (rotationD_cont (h.smooth i) i).measurable hC).congr (ae_of_all _ fun z => ?_)
      exact mul_comm _ _
  rw [hell,he,quad,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_sub ((integrable_finsetSum _ fun i _ => hci i).const_mul 4) (hq.const_mul 2)]
  refine integral_mono_ae (((integrable_finsetSum _ fun i _ => hci i).const_mul 4).sub (hq.const_mul 2))
    (hi.const_mul 2) ?_
  filter_upwards [pair_norm_pos,hG.2.1] with z hz h0
  have hk : 0 < ‖z.2‖ ^ γ := Real.rpow_pos_of_pos hz _
  rcases (binary_nn hu z).eq_or_lt with hF|hF
  · rw [h0 hF.symm,← hF]
    simp only [PiLp.zero_apply,zero_mul,Finset.sum_const_zero,mul_zero,sub_zero]
    exact mul_nonneg (by norm_num) (landauDensity_nn hu z)
  · have hn : ‖selected u z‖^2 = ∑ i, selected u z i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp
    simp only [landauDensity,hn,Real.rpow_neg hz.le,Fin.sum_univ_three]
    set F := binaryDensity u z
    set r := ‖z.2‖ ^ γ
    have key (a b : ℝ) : 4 * (a*b) - 2 * (r⁻¹ * b^2 * F) ≤ 2 * (r * (a^2/F)) := by
      have : 2 * (r * (a^2/F)) - (4 * (a*b) - 2 * (r⁻¹ * b^2 * F)) = 2 * (r*a - F*b)^2/(r*F) := by
        field_simp
        ring
      have h' : 0 ≤ 2 * (r*a - F*b)^2/(r*F) := by positivity
      linarith
    have k₀ := key (selected u z 0) (Ψ 0 z)
    have k₁ := key (selected u z 1) (Ψ 1 z)
    have k₂ := key (selected u z 2) (Ψ 2 z)
    calc _ = (4 * (selected u z 0*Ψ 0 z) - 2 * (r⁻¹ * Ψ 0 z^2 * F)) +
          (4 * (selected u z 1*Ψ 1 z) - 2 * (r⁻¹ * Ψ 1 z^2 * F)) +
          (4 * (selected u z 2*Ψ 2 z) - 2 * (r⁻¹ * Ψ 2 z^2 * F)) := by ring
      _ ≤ 2 * (r * (selected u z 0^2/F)) + 2 * (r * (selected u z 1^2/F)) +
          2 * (r * (selected u z 2^2/F)) := add_le_add (add_le_add k₀ k₁) k₂
      _ = _ := by ring

/-- Weak limits of the two parts of the dual form. -/
theorem dual_limit (hg : γ < 0) (hκ : Tendsto κ atTop (𝓝 0)) {g : ℕ → Density} {h : Density}
    (hgt : ∀ n, Tame M κ (g n)) (hh : Tame M κ h) (hw : WeakL1 g h) {Ψ : Fin 3 → Pair → ℝ}
    (hΨ : OffTest Ψ) :
    Tendsto (fun n => ell (g n) Ψ) atTop (𝓝 (ell h Ψ)) ∧
    Tendsto (fun n => quad γ (g n) Ψ) atTop (𝓝 (quad γ h Ψ)) := by
  obtain ⟨C,hC⟩ := divX_bound hΨ
  obtain ⟨B,hB⟩ := weight_bound hg hΨ
  exact ⟨(binary_limit hκ hgt hh hw (divX_cont hΨ).measurable hC).neg,
    binary_limit hκ hgt hh hw (weight_cont hg hΨ).measurable hB⟩

/-- Lower semicontinuity of the Landau production under weak convergence. -/
theorem productionL_lower (hg : γ < 0) (hκ : Tendsto κ atTop (𝓝 0)) {g : ℕ → Density} {h : Density}
    (hgt : ∀ n, Tame M κ (g n)) (hh : Tame M κ h) (hw : WeakL1 g h) {C : ℝ≥0∞}
    (hC : ∀ n, productionL γ (g n) ≤ C) : productionL γ h ≤ C := by
  by_cases hC' : C = ⊤
  · rw [hC']
    exact le_top
  rw [← ENNReal.ofReal_toReal hC']
  refine landau_dual hg hh.adm ENNReal.toReal_nonneg fun Ψ hΨ => ?_
  obtain ⟨h₁,h₂⟩ := dual_limit hg hκ hgt hh hw hΨ
  refine le_of_tendsto' ((h₁.const_mul 4).sub (h₂.const_mul 2)) fun n => ?_
  exact (landau_tests hg (hgt n).adm ((hC n).trans_lt (lt_top_iff_ne_top.mpr hC')) hΨ).trans
    (ENNReal.toReal_mono hC' (hC n))

/-- The right side of the weak Landau equation at one time. -/
def pairingL (γ : ℝ) (φ u : Density) : ℝ :=
  2 * ∫ z : Pair, inner ℝ ((-(‖z.2‖ ^ γ)) • selected u z) (testL φ z)

/-- The weight of a part of the flux. -/
def testWeight (γ : ℝ) (φ : Density) (θ : Pair → ℝ) (z : Pair) : ℝ :=
  θ z ^ 2 * (‖z.2‖ ^ γ * ‖testL φ z‖^2)

theorem testL_meas (hφ : ContDiff ℝ ∞ φ) : Measurable (testL φ) := by
  have h : Continuous (fun z => (WithLp.toLp 2 (fun i => testL φ z i) : Vel)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (smooth_testL hφ i).continuous)
  exact h.measurable

theorem testL_growth (hl : -4 ≤ γ) (hg : γ < 0) (hφ : IsTest φ) :
    ∀ δ > 0, ∃ K, 0 ≤ K ∧ ∀ z : Pair, ‖z.2‖ ^ γ * ‖testL φ z‖^2 ≤ K + δ * ‖z.2‖^2 := by
  obtain ⟨B,hB,hd,hb⟩ := compact_test_bound hφ
  have hn (z : Pair) : ‖testL φ z‖^2 ≤ 3 * (B*(‖z.2‖ * min ‖z.2‖ 1))^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,Fin.sum_univ_three]
    have h (i) := pow_le_pow_left₀ (abs_nonneg _) (testL_component_bound hφ.1 hB hd hb z i) 2
    linarith [h 0,h 1,h 2]
  intro δ hδ
  have hp : Tendsto (fun t : ℝ => t ^ γ) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hg)
  have hlim : Tendsto (fun t : ℝ => t ^ γ * (3*B^2)) atTop (𝓝 0) := by
    simpa using hp.mul_const (3*B^2)
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨3*B^2*(1+R^2),by positivity,fun z => ?_⟩
  set r := ‖z.2‖
  have hr : 0 ≤ r := norm_nonneg _
  have hγ : 0 ≤ r ^ γ := Real.rpow_nonneg hr _
  have h₁ : r ^ γ * ‖testL φ z‖^2 ≤ r ^ γ * (3 * (B*(r * min r 1))^2) :=
    mul_le_mul_of_nonneg_left (hn z) hγ
  refine h₁.trans ?_
  rcases le_total r 1 with h|h
  · rw [min_eq_left h]
    rcases hr.eq_or_lt with h0|h0
    · rw [← h0]
      have : (0:ℝ) ≤ 3*B^2*(1+R^2) := by positivity
      simpa using this
    · have := small_power_bound h0 h hl
      have e : r ^ γ * (3 * (B*(r*r))^2) = 3*B^2*(r^γ*(r^2)^2) := by ring
      rw [e]
      have h₂ : 3*B^2*(r^γ*(r^2)^2) ≤ 3*B^2*1 := by gcongr
      have h₃ : 0 ≤ 3*B^2*R^2 := by positivity
      have h₄ : 0 ≤ δ * r^2 := by positivity
      linarith
  · rw [min_eq_right h,mul_one]
    have e : r ^ γ * (3 * (B*r)^2) = r^γ*(3*B^2)*r^2 := by ring
    rw [e]
    rcases le_total r R with h'|h'
    · have h₂ : r ^ γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h hg.le
      have h₃ : r^2 ≤ R^2 := pow_le_pow_left₀ hr h' 2
      calc r^γ*(3*B^2)*r^2 ≤ 1*(3*B^2)*R^2 := by gcongr
        _ ≤ 3*B^2*(1+R^2) + δ*r^2 := by nlinarith [mul_nonneg hδ.le (sq_nonneg r),sq_nonneg B]
    · have h₂ := mul_le_mul_of_nonneg_right (hR r h').le (sq_nonneg r)
      have h₃ : 0 ≤ 3*B^2*(1+R^2) := by positivity
      linarith

/-- The flux with a bounded factor is controlled by the production and its weight. -/
theorem landau_flux (hl : -4 ≤ γ) (hg : γ < 0) (hφ : IsTest φ) (hu : Admissible u)
    (hD : productionL γ u < ⊤) {θ : Pair → ℝ} (hθ : Measurable θ) (h0 : ∀ z, 0 ≤ θ z)
    (h1 : ∀ z, θ z ≤ 1) :
    Integrable (fun z => θ z * inner ℝ ((-(‖z.2‖ ^ γ)) • selected u z) (testL φ z)) ∧
    (∫ z, |θ z * inner ℝ ((-(‖z.2‖ ^ γ)) • selected u z) (testL φ z)|) ≤
      Real.sqrt ((productionL γ u).toReal / 2) *
        Real.sqrt (∫ z, testWeight γ φ θ z * binaryDensity u z) := by
  obtain ⟨hi,he⟩ := landau_real hu hD
  have hG := gradient_of_finite hD
  have hm := selected_meas hu.1
  have htm := testL_meas hφ.1
  have hpm : Measurable (fun z : Pair => ‖z.2‖ ^ γ) := by fun_prop
  have hWm : Measurable (fun z => testWeight γ φ θ z * binaryDensity u z) :=
    ((hθ.pow_const 2).mul (hpm.mul (htm.norm.pow_const 2))).mul (binary_measurable hu.1)
  have hW0 (z) : 0 ≤ testWeight γ φ θ z * binaryDensity u z :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (sq_nonneg _))) (binary_nn hu z)
  obtain ⟨K,hK,hgr⟩ := testL_growth hl hg hφ 1 zero_lt_one
  have hWi : Integrable (fun z => testWeight γ φ θ z * binaryDensity u z) := by
    refine (((binary_integrable hu.2.2.1).const_mul K).add (binary_moment hu).1).mono'
      hWm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (hW0 z)]
    have hsq : θ z ^ 2 ≤ 1 := pow_le_one₀ (h0 z) (h1 z)
    have h₁ : testWeight γ φ θ z ≤ K + 1 * ‖z.2‖^2 := by
      refine le_trans ?_ (hgr z)
      exact mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)) hsq
    refine (mul_le_mul_of_nonneg_right h₁ (binary_nn hu z)).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    ring
  let f (z : Pair) := Real.sqrt (landauDensity γ u z)
  let g (z : Pair) := Real.sqrt (testWeight γ φ θ z * binaryDensity u z)
  have hf : MemLp f 2 volume := by
    rw [memLp_two_iff_integrable_sq (landauDensity_meas hu).sqrt.aestronglyMeasurable]
    simp only [f,Real.sq_sqrt (landauDensity_nn hu _)]
    exact hi
  have hgL : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq hWm.sqrt.aestronglyMeasurable]
    simp only [g,Real.sq_sqrt (hW0 _)]
    exact hWi
  have hle : ∀ᵐ z : Pair, |θ z * inner ℝ ((-(‖z.2‖ ^ γ)) • selected u z) (testL φ z)| ≤ f z * g z := by
    filter_upwards [pair_norm_pos,hG.2.1] with z hz h0'
    have hk : 0 < ‖z.2‖ ^ γ := Real.rpow_pos_of_pos hz _
    have h₁ : |inner ℝ ((-(‖z.2‖ ^ γ)) • selected u z) (testL φ z)| ≤
        ‖selected u z‖ * (‖z.2‖ ^ γ * ‖testL φ z‖) := by
      refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
      rw [norm_smul,norm_neg,Real.norm_of_nonneg hk.le]
      ring
    rw [abs_mul,abs_of_nonneg (h0 z)]
    refine (mul_le_mul_of_nonneg_left h₁ (h0 z)).trans (le_of_eq ?_)
    have h₂ := landau_point (γ := γ) hu hz h0' (θ z * (‖z.2‖ ^ γ * ‖testL φ z‖))
      (mul_nonneg (h0 z) (by positivity))
    calc θ z * (‖selected u z‖ * (‖z.2‖ ^ γ * ‖testL φ z‖))
        = ‖selected u z‖ * (θ z * (‖z.2‖ ^ γ * ‖testL φ z‖)) := by ring
      _ = _ := h₂
      _ = f z * g z := by
        simp only [f,g,testWeight]
        congr 2
        rw [Real.rpow_neg hz.le]
        field_simp
  have hin : Measurable (fun z => θ z * inner ℝ ((-(‖z.2‖ ^ γ)) • selected u z) (testL φ z)) :=
    hθ.mul ((hpm.neg.smul hm).inner htm)
  have hfg : Integrable (fun z => f z * g z) := hf.integrable_mul hgL
  have hint := hfg.mono' hin.aestronglyMeasurable hle
  refine ⟨hint,(integral_mono_ae hint.abs hfg hle).trans ((Transport.size_product hf hgL).trans
    (le_of_eq ?_))⟩
  have e₁ : Transport.size volume f = Real.sqrt ((productionL γ u).toReal / 2) := by
    unfold Transport.size
    simp only [f,Real.sq_sqrt (landauDensity_nn hu _)]
    rw [he]
    congr 1
    ring
  have e₂ : Transport.size volume g = Real.sqrt (∫ z, testWeight γ φ θ z * binaryDensity u z) := by
    unfold Transport.size
    simp only [g,Real.sq_sqrt (hW0 _)]
  rw [e₁,e₂]

theorem mass_square {u : Density} (h : Tame M κ u) : (∫ z : Pair, binaryDensity u z) ≤ M^2 := by
  have := binary_velocity (fun _ => 1) u
  simp only [one_mul] at this
  rw [this]
  have e := integral_prod_mul (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel)) u u
  refine (le_of_eq e).trans ?_
  have := mul_le_mul h.mass_le h.mass_le (mass_nn h.adm) h.nn
  calc (∫ x, u x) * ∫ y, u y ≤ M * M := this
    _ = M^2 := by ring

theorem pairingL_dominated (hl : -4 ≤ γ) (hg : γ < 0) :
    Dominated M H (fun _ => productionL γ) (fun _ => pairingL γ) := by
  intro φ hφ
  obtain ⟨K,hK,hgr⟩ := testL_growth hl hg hφ 1 zero_lt_one
  let w := K * M^2 + 5*M^2
  refine ⟨2 * Real.sqrt w,by positivity,fun _ u ht hD => ?_⟩
  have h := (landau_flux hl hg hφ ht.adm hD (θ := fun _ => 1) measurable_const (fun _ => zero_le_one)
    fun _ => le_rfl).2
  simp only [one_mul] at h
  have hw : (∫ z, testWeight γ φ (fun _ => 1) z * binaryDensity u z) ≤ w := by
    have hi₁ := (binary_integrable ht.adm.2.2.1).const_mul K
    have hi₂ := (binary_moment ht.adm).1
    have hle : (∫ z, testWeight γ φ (fun _ => 1) z * binaryDensity u z) ≤
        ∫ z : Pair, (K * binaryDensity u z + ‖z.2‖^2 * binaryDensity u z) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (mul_nonneg (sq_nonneg _)
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))) (binary_nn ht.adm z))
        (hi₁.add hi₂) (ae_of_all _ fun z => ?_)
      have := mul_le_mul_of_nonneg_right (hgr z) (binary_nn ht.adm z)
      simp only [testWeight,one_pow,one_mul] at this ⊢
      linarith
    refine hle.trans ?_
    rw [integral_add hi₁ hi₂,integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (mass_square ht) hK) (moment_le ht)
  change |2 * ∫ z : Pair, inner ℝ ((-(‖z.2‖ ^ γ)) • selected u z) (testL φ z)| ≤
    2 * Real.sqrt w * Real.sqrt (productionL γ u).toReal
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₂ : Real.sqrt ((productionL γ u).toReal/2) ≤ Real.sqrt (productionL γ u).toReal :=
    Real.sqrt_le_sqrt (by linarith [ENNReal.toReal_nonneg (a := productionL γ u)])
  calc 2 * |∫ z : Pair, inner ℝ ((-(‖z.2‖ ^ γ)) • selected u z) (testL φ z)|
      ≤ 2 * (Real.sqrt ((productionL γ u).toReal/2) * Real.sqrt
        (∫ z, testWeight γ φ (fun _ => 1) z * binaryDensity u z)) :=
        mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans h) (by norm_num)
    _ ≤ 2 * (Real.sqrt (productionL γ u).toReal * Real.sqrt w) := by
        gcongr
    _ = _ := by ring

/-- The cut test fields. -/
def cutField (γ : ℝ) (φ : Density) (χ : Pair → ℝ) (i : Fin 3) (z : Pair) : ℝ :=
  χ z * (‖z.2‖ ^ γ * testL φ z i)

theorem cutField_test (hφ : ContDiff ℝ ∞ φ) {χ : Pair → ℝ} (h₁ : ContDiff ℝ ∞ χ)
    (h₂ : HasCompactSupport χ) (h₃ : tsupport χ ⊆ offAxis) : OffTest (cutField γ φ χ) := by
  refine ⟨fun i => ?_,fun i => h₂.mul_right,fun i => (tsupport_mul_subset_left).trans h₃⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport χ
  · have hz' : z.2 ≠ 0 := h₃ hz
    have hn : ContDiffAt ℝ ∞ (fun z : Pair => ‖z.2‖) z :=
      (contDiffAt_norm ℝ hz').comp z contDiffAt_snd
    exact h₁.contDiffAt.mul ((hn.rpow_const_of_ne (norm_ne_zero_iff.mpr hz')).mul
      (smooth_testL hφ i).contDiffAt)
  · have he : cutField γ φ χ i =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with y hy
      rw [cutField,image_eq_zero_of_notMem_tsupport hy,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem ell_bound {Ψ : Fin 3 → Pair → ℝ} (hΨ : OffTest Ψ) (M : ℝ) (κ : ℕ → ℝ) :
    ∃ C, ∀ u, Tame M κ u → |ell u Ψ| ≤ C := by
  obtain ⟨C,hC⟩ := divX_bound hΨ
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ⟨C * M^2,fun u h => ?_⟩
  rw [ell,abs_neg]
  refine abs_integral_le_integral_abs.trans ((integral_mono (divX_int h.adm hΨ).abs
    ((binary_integrable h.adm.2.2.1).const_mul C) fun z => ?_).trans ?_)
  · rw [abs_mul,abs_of_nonneg (binary_nn h.adm z)]
    exact mul_le_mul_of_nonneg_right (hC z) (binary_nn h.adm z)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mass_square h) hC0

theorem ell_time {Ψ : Fin 3 → Pair → ℝ} (hΨ : OffTest Ψ) {w : Path}
    (hw : Measurable (Function.uncurry w)) : Measurable fun t => ell (w t) Ψ := by
  have : Measurable (fun p : ℝ × Pair => divX Ψ p.2 * binaryDensity (w p.1) p.2) :=
    ((divX_cont hΨ).measurable.comp measurable_snd).mul (binary_family hw)
  exact (this.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.neg

/-- The cut flux is minus twice the dual form, by the definition of the weak derivative. -/
theorem cut_pairing (hl : -4 ≤ γ) (hg : γ < 0) (hφ : ContDiff ℝ ∞ φ) (hu : Admissible u)
    (hD : productionL γ u < ⊤) {χ : Pair → ℝ} (h₁ : ContDiff ℝ ∞ χ) (h₂ : HasCompactSupport χ)
    (h₃ : tsupport χ ⊆ offAxis) (h₄ : ∀ z, χ z ∈ Icc (0:ℝ) 1) :
    2 * (∫ z, χ z * inner ℝ ((-(‖z.2‖ ^ γ)) • selected u z) (testL φ z)) =
      -2 * ell u (cutField γ φ χ) := by
  have hG := gradient_of_finite hD
  have hΨ : OffTest (cutField γ φ χ) := cutField_test hφ h₁ h₂ h₃
  obtain ⟨hi,_⟩ := landau_real hu hD
  have hq := quad_int hg hu hΨ
  have hm := selected_meas hu.1
  have hci (i : Fin 3) : Integrable (fun z => selected u z i * cutField γ φ χ i z) := by
    refine (hi.add hq).mono' ((component_measurable hm i).mul
      (hΨ.smooth i).continuous.measurable).aestronglyMeasurable ?_
    filter_upwards [pair_norm_pos,hG.2.1] with z hz h0
    have e₁ := landau_point (γ := γ) hu hz h0 |cutField γ φ χ i z| (abs_nonneg _)
    have e₂ : |selected u z i| ≤ ‖selected u z‖ := by
      have := PiLp.norm_apply_le (selected u z) i
      rwa [Real.norm_eq_abs] at this
    have e₃ : |cutField γ φ χ i z|^2 ≤ ∑ i, cutField γ φ χ i z ^ 2 := by
      rw [sq_abs]
      exact Finset.single_le_sum (f := fun i => cutField γ φ χ i z ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have e₄ : 0 ≤ ‖z.2‖ ^ (-γ) * binaryDensity u z :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (binary_nn hu z)
    set a := landauDensity γ u z
    set b := ‖z.2‖ ^ (-γ) * binaryDensity u z * |cutField γ φ χ i z|^2
    have ha : 0 ≤ a := landauDensity_nn hu z
    have hb : 0 ≤ b := by positivity
    have e₅ : Real.sqrt a * Real.sqrt b ≤ a + b := by
      nlinarith [Real.sq_sqrt ha,Real.sq_sqrt hb,sq_nonneg (Real.sqrt a - Real.sqrt b)]
    have e₆ : b ≤ ‖z.2‖ ^ (-γ) * binaryDensity u z * ∑ i, cutField γ φ χ i z ^ 2 :=
      mul_le_mul_of_nonneg_left e₃ e₄
    rw [Real.norm_eq_abs]
    calc |selected u z i * cutField γ φ χ i z| = |selected u z i| * |cutField γ φ χ i z| := abs_mul _ _
      _ ≤ ‖selected u z‖ * |cutField γ φ χ i z| := mul_le_mul_of_nonneg_right e₂ (abs_nonneg _)
      _ ≤ a + b := by rw [e₁]; exact e₅
      _ ≤ a + ‖z.2‖ ^ (-γ) * binaryDensity u z * ∑ i, cutField γ φ χ i z ^ 2 := by linarith
      _ = _ := by simp only [Pi.add_apply]; ring
  have hsum : (∫ z, χ z * inner ℝ ((-(‖z.2‖ ^ γ)) • selected u z) (testL φ z)) =
      -∫ z, ∑ i, selected u z i * cutField γ φ χ i z := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [vel_inner,cutField,PiLp.smul_apply,smul_eq_mul,Fin.sum_univ_three]
    ring
  have hell : ell u (cutField γ φ χ) = ∫ z, ∑ i, selected u z i * cutField γ φ χ i z := by
    rw [integral_finsetSum _ fun i _ => hci i]
    have h₁ (i : Fin 3) := hG.2.2 _ (hΨ.smooth i) (hΨ.compact i) (hΨ.off i) i
    simp only [h₁]
    rw [Finset.sum_neg_distrib,ell,← integral_finsetSum]
    · congr 1
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [divX,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · intro i _
      obtain ⟨C,hC⟩ := cc_bound (rotationD_cont (hΨ.smooth i) i) (rotationD_compact (hΨ.compact i) i)
      refine (pair_bounded_int (binary_integrable hu.2.2.1)
        (rotationD_cont (hΨ.smooth i) i).measurable hC).congr (ae_of_all _ fun z => ?_)
      exact mul_comm _ _
  rw [hsum,hell]
  ring

/-- Late cuts of a family make the remaining flux small, uniformly in the class of densities. -/
theorem landau_cut_family (hκ : Tendsto κ atTop (𝓝 0)) (M : ℝ) (hl : -4 ≤ γ) (hg : γ < 0) (hφ : IsTest φ)
    {χ : ℕ → Pair → ℝ} (h₁ : ∀ n, ContDiff ℝ ∞ (χ n)) (h₂ : ∀ n, HasCompactSupport (χ n))
    (h₃ : ∀ n, tsupport (χ n) ⊆ offAxis) (h₄ : ∀ n z, χ n z ∈ Icc (0:ℝ) 1)
    (h₅ : ∀ z ∈ offAxis, Tendsto (fun n => χ n z) atTop (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u, Tame M κ u → productionL γ u < ⊤ →
      |pairingL γ φ u - -2 * ell u (cutField γ φ (χ n))| ≤
        2 * Real.sqrt ε * Real.sqrt (productionL γ u).toReal := by
  have hθm (n) : Measurable (fun z => 1 - χ n z) := measurable_const.sub (h₁ n).continuous.measurable
  have hθ0 (n z) : 0 ≤ 1 - χ n z := by linarith [(h₄ n z).2]
  have hθ1 (n z) : 1 - χ n z ≤ 1 := by linarith [(h₄ n z).1]
  have hpm : Measurable (fun z : Pair => ‖z.2‖ ^ γ) := by fun_prop
  have hT0 (z : Pair) : 0 ≤ ‖z.2‖ ^ γ * ‖testL φ z‖^2 :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  have hev := growing_uniform hκ M (Ψ := fun n => testWeight γ φ (fun z => 1 - χ n z))
    (fun n => ((hθm n).pow_const 2).mul (hpm.mul ((testL_meas hφ.1).norm.pow_const 2)))
    (fun n z => mul_nonneg (sq_nonneg _) (hT0 z)) (fun δ hδ => by
      obtain ⟨K,hK,h⟩ := testL_growth hl hg hφ δ hδ
      exact ⟨K,hK,fun n z => (mul_le_of_le_one_left (hT0 z)
        (pow_le_one₀ (hθ0 n z) (hθ1 n z))).trans (h z)⟩)
    (pair_norm_pos.mono fun z hz => by
      have := ((h₅ z (norm_pos_iff.mp hz)).const_sub 1).pow 2
      simpa [testWeight] using this.mul_const (‖z.2‖ ^ γ * ‖testL φ z‖^2)) hε
  filter_upwards [hev] with n hn u ht hD
  rw [← cut_pairing hl hg hφ.1 ht.adm hD (h₁ n) (h₂ n) (h₃ n) (h₄ n)]
  have i₁ := (landau_flux hl hg hφ ht.adm hD (θ := fun _ => 1) measurable_const
    (fun _ => zero_le_one) fun _ => le_rfl).1
  have i₂ := (landau_flux hl hg hφ ht.adm hD (θ := χ n) (h₁ n).continuous.measurable
    (fun z => (h₄ n z).1) fun z => (h₄ n z).2).1
  obtain ⟨i₃,h⟩ := landau_flux hl hg hφ ht.adm hD (θ := fun z => 1 - χ n z) (hθm n) (hθ0 n) (hθ1 n)
  simp only [one_mul] at i₁
  have e : pairingL γ φ u - 2 * (∫ z, χ n z * inner ℝ ((-(‖z.2‖ ^ γ)) • selected u z) (testL φ z)) =
      2 * ∫ z, (1 - χ n z) * inner ℝ ((-(‖z.2‖ ^ γ)) • selected u z) (testL φ z) := by
    rw [pairingL,← mul_sub,← integral_sub i₁ i₂]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    ring
  rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₇ : Real.sqrt ((productionL γ u).toReal/2) ≤ Real.sqrt (productionL γ u).toReal :=
    Real.sqrt_le_sqrt (by linarith [ENNReal.toReal_nonneg (a := productionL γ u)])
  calc 2 * |∫ z, (1 - χ n z) * inner ℝ ((-(‖z.2‖ ^ γ)) • selected u z) (testL φ z)|
      ≤ 2 * (Real.sqrt ((productionL γ u).toReal/2) *
        Real.sqrt (∫ z, testWeight γ φ (fun z => 1 - χ n z) z * binaryDensity u z)) :=
        mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans h) (by norm_num)
    _ ≤ 2 * (Real.sqrt (productionL γ u).toReal * Real.sqrt ε) := by
        have := Real.sqrt_le_sqrt (hn u ht).le
        gcongr
    _ = _ := by ring

/-- One smooth cut makes the remaining flux small, uniformly in the class of densities. -/
theorem landau_cut (hκ : Tendsto κ atTop (𝓝 0)) (M : ℝ) (hl : -4 ≤ γ) (hg : γ < 0) (hφ : IsTest φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ, OffTest Ψ ∧ ∀ u, Tame M κ u → productionL γ u < ⊤ →
      |pairingL γ φ u - -2 * ell u Ψ| ≤ 2 * Real.sqrt ε * Real.sqrt (productionL γ u).toReal := by
  obtain ⟨χ,h₁,h₂,h₃,h₄,h₅,_⟩ := radial_test_cut
  obtain ⟨n,hn⟩ := (landau_cut_family hκ M hl hg hφ h₁ h₂ h₃ h₄ h₅ hε).exists
  exact ⟨cutField γ φ (χ n),cutField_test hφ.1 (h₁ n) (h₂ n) (h₃ n),hn⟩

theorem pairingL_time (hφ : IsTest φ) {w : Path} (hw : Measurable (Function.uncurry w)) :
    Measurable fun t => pairingL γ φ (w t) := by
  have hs := selected_measurable hw
  have hpm : Measurable (fun p : ℝ × Pair => -(‖p.2.2‖ ^ γ)) := by fun_prop
  have hm : Measurable (fun p : ℝ × Pair => inner ℝ ((-(‖p.2.2‖ ^ γ)) • selected (w p.1) p.2)
      (testL φ p.2)) := (hpm.smul hs).inner ((testL_meas hφ.1).comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.const_mul 2

theorem pairingL_approximable (hl : -4 ≤ γ) (hg : γ < 0) :
    Approximable M H (fun _ => productionL γ) (productionL γ) (fun _ => pairingL γ) (pairingL γ) := by
  intro φ hφ ε hε
  have hκ := entropyLevel_limit M H
  obtain ⟨Ψ,hΨ,hc⟩ := landau_cut hκ M hl hg hφ (show 0 < (ε/2)^2 by positivity)
  obtain ⟨C,hC⟩ := ell_bound hΨ M (entropyLevel M H)
  have hclose : ∀ w, Tame M (entropyLevel M H) w → productionL γ w < ⊤ →
      |pairingL γ φ w - -2 * ell w Ψ| ≤ ε * Real.sqrt (productionL γ w).toReal := by
    intro w ht hD
    refine (hc w ht hD).trans (le_of_eq ?_)
    rw [Real.sqrt_sq (by positivity)]
    ring
  have hb : ∀ w, Tame M (entropyLevel M H) w → |-2 * ell w Ψ| ≤ 2*C := by
    intro w ht
    rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (hC w ht) (by norm_num)
  exact ⟨2*C,fun _ w => -2 * ell w Ψ,fun w => -2 * ell w Ψ,fun _ => hb,hb,
    Eventually.of_forall fun _ => hclose,hclose,
    fun _ _ g h hgt hh hw => (dual_limit hg hκ hgt hh hw hΨ).1.const_mul (-2),
    fun _ w hw => (ell_time hΨ hw).const_mul (-2),fun w hw => (ell_time hΨ hw).const_mul (-2)⟩

theorem evolves_of_landau {f : Path} (h : HSolL γ f T) : Evolves (pairingL γ) f T := by
  obtain ⟨G,hG,he⟩ := h.2.2.2
  intro φ hφ s t hs hst ht
  obtain ⟨h₁,h₂⟩ := he s t hs hst ht φ hφ
  have hae : ∀ᵐ r ∂volume.restrict (Ioc s t),
      2 * (∫ z : Pair, inner ℝ (naturalL γ G r z) (testL φ z)) = pairingL γ φ (f r) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht) hG] with r hr
    rw [pairingL]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [selected_ae hr] with z hz
    simp only [naturalL,hz]
  refine ⟨((h₁.integral_prod_left).const_mul 2).congr hae,?_⟩
  rw [h₂,← integral_const_mul]
  exact integral_congr_ae hae

theorem productionL_meas {f : Path} (hf : Measurable (Function.uncurry f))
    (hG : ∀ᵐ t ∂volume.restrict (Ioc 0 T), AngularGradient (f t) (selected (f t))) :
    AEMeasurable (productionL γ ∘ f) (volume.restrict (Ioc 0 T)) :=
  (measurable_curveCostL hf (selected_measurable hf) (-γ)).aemeasurable.congr
    (selected_production (G := selectedPath f) hG γ).symm

theorem landau_of_evolves (hl : -4 ≤ γ) (hg : γ < 0) {f : Path} (hE : EnergyBound f T)
    (hf : ∀ t ∈ Icc 0 T, Tame M κ (f t)) (h0 : EntropyFinite (f 0))
    (hdm : AEMeasurable (productionL γ ∘ f) (volume.restrict (Ioc 0 T)))
    (hfin : total (productionL γ ∘ f) 0 T < ⊤) (h : Evolves (pairingL γ) f T) : HSolL γ f T := by
  have hae : ∀ᵐ t ∂volume.restrict (Ioc 0 T), productionL γ (f t) < ⊤ := ae_lt_top' hdm hfin.ne
  refine ⟨hE,h0,hfin,selectedPath f,hae.mono fun t ht => gradient_of_finite ht,?_⟩
  intro s t hs hst ht φ hφ
  obtain ⟨_,he⟩ := h φ hφ s t hs hst ht
  have hsub : Ioc s t ⊆ Ioc 0 T := Ioc_subset_Ioc hs ht
  have hsm := selected_measurable hE.2.1
  have hpm : Measurable (fun p : ℝ × Pair => -(‖p.2.2‖ ^ γ)) := by fun_prop
  have hm : Measurable (fun p : ℝ × Pair => inner ℝ (naturalL γ (selectedPath f) p.1 p.2)
      (testL φ p.2)) := (hpm.smul hsm).inner ((testL_meas hφ.1).comp measurable_snd)
  obtain ⟨K,hK,hgr⟩ := testL_growth hl hg hφ 1 zero_lt_one
  let w := K * M^2 + 5*M^2
  have hD₀ : IntegrableOn (fun r => (productionL γ (f r)).toReal) (Ioc 0 T) :=
    integrable_toReal_of_lintegral_ne_top hdm hfin.ne
  have hslice : ∀ᵐ r ∂volume.restrict (Ioc s t),
      Integrable (fun z => inner ℝ (naturalL γ (selectedPath f) r z) (testL φ z)) ∧
      (∫ z, |inner ℝ (naturalL γ (selectedPath f) r z) (testL φ z)|) ≤
        Real.sqrt w * Real.sqrt (productionL γ (f r)).toReal := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae,
      ae_restrict_mem measurableSet_Ioc] with r h₁ h₂
    have ht := hf r (Ioc_subset_Icc_self (hsub h₂))
    have hh := landau_flux hl hg hφ ht.adm h₁ (θ := fun _ => 1) measurable_const
      (fun _ => zero_le_one) fun _ => le_rfl
    simp only [one_mul] at hh
    refine ⟨hh.1,hh.2.trans ?_⟩
    have hi₁ := (binary_integrable ht.adm.2.2.1).const_mul K
    have hi₂ := (binary_moment ht.adm).1
    have hw : (∫ z, testWeight γ φ (fun _ => 1) z * binaryDensity (f r) z) ≤ w := by
      have hle : (∫ z, testWeight γ φ (fun _ => 1) z * binaryDensity (f r) z) ≤
          ∫ z : Pair, (K * binaryDensity (f r) z + ‖z.2‖^2 * binaryDensity (f r) z) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (mul_nonneg (sq_nonneg _)
          (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))) (binary_nn ht.adm z))
          (hi₁.add hi₂) (ae_of_all _ fun z => ?_)
        have := mul_le_mul_of_nonneg_right (hgr z) (binary_nn ht.adm z)
        simp only [testWeight,one_pow,one_mul] at this ⊢
        linarith
      refine hle.trans ?_
      rw [integral_add hi₁ hi₂,integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (mass_square ht) hK) (moment_le ht)
    have h₃ : Real.sqrt ((productionL γ (f r)).toReal/2) ≤ Real.sqrt (productionL γ (f r)).toReal :=
      Real.sqrt_le_sqrt (by linarith [ENNReal.toReal_nonneg (a := productionL γ (f r))])
    rw [mul_comm (Real.sqrt w)]
    exact mul_le_mul h₃ (Real.sqrt_le_sqrt hw) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨?_,?_⟩
  · rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨hslice.mono fun r h => h.1,?_⟩
    refine ((root_int (hD₀.mono_set hsub)).const_mul (Real.sqrt w)).mono'
      (hm.norm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
      (hslice.mono fun r h => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact h.2
  · rw [he,← integral_const_mul]
    rfl

end Weak

end Kinetic
end
