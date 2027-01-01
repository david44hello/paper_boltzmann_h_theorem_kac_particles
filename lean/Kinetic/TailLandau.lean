module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailSample
public import Kinetic.TailStep
public import Kinetic.GrazePassage

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Tail

open Weak Graze

variable {γ M : ℝ} {u φ : Density}

/-- The part of the Landau production at large energies. -/
def partL (γ : ℝ) (r : ℝ) (u : Density) : ℝ≥0∞ :=
  2 * ∫⁻ p : Pair, ENNReal.ofReal (highPart r p * landauDensity γ u p)

theorem landau_total (hu : Admissible u) (hD : productionL γ u < ⊤) :
    productionL γ u = 2 * ∫⁻ p : Pair, ENNReal.ofReal (landauDensity γ u p) := by
  obtain ⟨hi,he⟩ := landau_real hu hD
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (landauDensity_nn hu)),
    ← ENNReal.ofReal_toReal hD.ne,he,ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem partL_le (hu : Admissible u) (hD : productionL γ u < ⊤) (r : ℝ) :
    partL γ r u ≤ productionL γ u := by
  rw [landau_total hu hD,partL]
  gcongr with p
  exact mul_le_of_le_one_left (landauDensity_nn hu p) (high_le r p)

/-- The Landau flux with any factor, controlled by a weighted production. -/
theorem landau_weighted (hu : Admissible u) (hD : productionL γ u < ⊤) {y : Pair → ℝ}
    (hy : Measurable y) (hy0 : ∀ p, 0 ≤ y p) {W : Pair → ℝ} (hWm : Measurable W) (hW0 : ∀ p, 0 ≤ W p)
    (hW1 : ∀ p, W p ≤ 1) {q : Pair → ℝ} (hq : Measurable q) (hq0 : ∀ p, 0 ≤ q p)
    (hle : ∀ p : Pair, 0 < ‖p.2‖ → ‖p.2‖ ^ γ * y p^2 ≤ W p * q p)
    (hqi : Integrable fun p => q p * binaryDensity u p) :
    Integrable (fun p => ‖p.2‖ ^ γ * ‖selected u p‖ * y p) ∧
    (∫ p, ‖p.2‖ ^ γ * ‖selected u p‖ * y p) ≤
      Real.sqrt (∫ p, W p * landauDensity γ u p) * Real.sqrt (∫ p, q p * binaryDensity u p) := by
  obtain ⟨hi,_⟩ := landau_real hu hD
  have hG := gradient_of_finite hD
  have hm := selected_meas hu.1
  have hLm := landauDensity_meas (γ := γ) hu
  have hL0 := landauDensity_nn (γ := γ) hu
  have hpm : Measurable (fun z : Pair => ‖z.2‖ ^ γ) := by fun_prop
  have hWL (p) : 0 ≤ W p * landauDensity γ u p := mul_nonneg (hW0 p) (hL0 p)
  have hqF (p) : 0 ≤ q p * binaryDensity u p := mul_nonneg (hq0 p) (binary_nn hu p)
  have hWi : Integrable (fun p => W p * landauDensity γ u p) :=
    hi.mono' (hWm.mul hLm).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (hWL p)]
      exact mul_le_of_le_one_left (hL0 p) (hW1 p))
  let f (p : Pair) := Real.sqrt (W p * landauDensity γ u p)
  let g (p : Pair) := Real.sqrt (q p * binaryDensity u p)
  have hf : MemLp f 2 volume := by
    have hfm : AEStronglyMeasurable f volume := (hWm.mul hLm).sqrt.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hfm]
    simp only [f,Real.sq_sqrt (hWL _)]
    exact hWi
  have hgL : MemLp g 2 volume := by
    have hgm : AEStronglyMeasurable g volume := (hq.mul (binary_measurable hu.1)).sqrt.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hgm]
    simp only [g,Real.sq_sqrt (hqF _)]
    exact hqi
  have h0 (p : Pair) : 0 ≤ ‖p.2‖ ^ γ * ‖selected u p‖ * y p :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)) (hy0 p)
  have hpt : ∀ᵐ p : Pair, ‖p.2‖ ^ γ * ‖selected u p‖ * y p ≤ f p * g p := by
    filter_upwards [pair_norm_pos,hG.2.1] with p hp h0
    have hk : 0 < ‖p.2‖ ^ γ := Real.rpow_pos_of_pos hp _
    have h₂ := landau_point (γ := γ) hu hp h0 (‖p.2‖ ^ γ * y p) (mul_nonneg hk.le (hy0 p))
    have h₃ : ‖p.2‖ ^ (-γ) * binaryDensity u p * (‖p.2‖ ^ γ * y p)^2 ≤
        W p * (q p * binaryDensity u p) := by
      have h₄ := mul_le_mul_of_nonneg_right (hle p hp) (binary_nn hu p)
      have e : ‖p.2‖ ^ (-γ) * binaryDensity u p * (‖p.2‖ ^ γ * y p)^2 =
          (‖p.2‖ ^ γ * y p^2) * binaryDensity u p := by
        rw [Real.rpow_neg hp.le]
        field_simp
      rw [e]
      linarith
    calc ‖p.2‖ ^ γ * ‖selected u p‖ * y p = ‖selected u p‖ * (‖p.2‖ ^ γ * y p) := by ring
      _ = _ := h₂
      _ ≤ Real.sqrt (landauDensity γ u p) * Real.sqrt (W p * (q p * binaryDensity u p)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₃) (Real.sqrt_nonneg _)
      _ = f p * g p := by
          simp only [f,g]
          rw [Real.sqrt_mul (hW0 p),Real.sqrt_mul (hW0 p)]
          ring
  have hin : Measurable (fun p => ‖p.2‖ ^ γ * ‖selected u p‖ * y p) := (hpm.mul hm.norm).mul hy
  have hfg : Integrable (fun p => f p * g p) := hf.integrable_mul hgL
  have hint := hfg.mono' hin.aestronglyMeasurable (hpt.mono fun p hp => by
    rwa [Real.norm_of_nonneg (h0 p)])
  refine ⟨hint,(integral_mono_ae hint hfg hpt).trans ((Transport.size_product hf hgL).trans
    (le_of_eq ?_))⟩
  unfold Transport.size
  simp only [f,g,Real.sq_sqrt (hWL _),Real.sq_sqrt (hqF _)]

theorem inner_bound (γ : ℝ) (u φ : Density) (p : Pair) :
    |inner ℝ ((-(‖p.2‖ ^ γ)) • selected u p) (testL φ p)| ≤
      ‖p.2‖ ^ γ * ‖selected u p‖ * ‖testL φ p‖ := by
  have hk : 0 ≤ ‖p.2‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
  refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [norm_smul,norm_neg,Real.norm_of_nonneg hk]

/-- The Landau flux with a factor. -/
theorem landau_mild (hu : Admissible u) (hD : productionL γ u < ⊤) (hφ : ContDiff ℝ ∞ φ) {ϑ : Pair → ℝ}
    (hϑ : Measurable ϑ) {W : Pair → ℝ} (hWm : Measurable W) (hW0 : ∀ p, 0 ≤ W p) (hW1 : ∀ p, W p ≤ 1)
    {q : Pair → ℝ} (hq : Measurable q) (hq0 : ∀ p, 0 ≤ q p)
    (hle : ∀ p : Pair, 0 < ‖p.2‖ → ϑ p^2 * (‖p.2‖ ^ γ * ‖testL φ p‖^2) ≤ W p * q p)
    (hqi : Integrable fun p => q p * binaryDensity u p) :
    Integrable (fun p => ϑ p * inner ℝ ((-(‖p.2‖ ^ γ)) • selected u p) (testL φ p)) ∧
    (∫ p, |ϑ p * inner ℝ ((-(‖p.2‖ ^ γ)) • selected u p) (testL φ p)|) ≤
      Real.sqrt (∫ p, W p * landauDensity γ u p) * Real.sqrt (∫ p, q p * binaryDensity u p) := by
  have htm := Weak.testL_meas hφ
  have hm := selected_meas hu.1
  have hpm : Measurable (fun z : Pair => ‖z.2‖ ^ γ) := by fun_prop
  obtain ⟨h₁,h₂⟩ := landau_weighted hu hD (y := fun p => |ϑ p| * ‖testL φ p‖) (hϑ.abs.mul htm.norm)
    (fun p => by positivity) hWm hW0 hW1 hq hq0 (fun p hp => by
      refine le_trans (le_of_eq ?_) (hle p hp)
      rw [mul_pow,sq_abs]
      ring) hqi
  have hpt (p : Pair) : |ϑ p * inner ℝ ((-(‖p.2‖ ^ γ)) • selected u p) (testL φ p)| ≤
      ‖p.2‖ ^ γ * ‖selected u p‖ * (|ϑ p| * ‖testL φ p‖) := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (inner_bound γ u φ p) (abs_nonneg _)).trans (le_of_eq (by ring))
  have hin : Measurable (fun p => ϑ p * inner ℝ ((-(‖p.2‖ ^ γ)) • selected u p) (testL φ p)) :=
    hϑ.mul ((hpm.neg.smul hm).inner htm)
  have hint := h₁.mono' hin.aestronglyMeasurable (ae_of_all _ hpt)
  exact ⟨hint,(integral_mono hint.abs h₁ hpt).trans h₂⟩

/-- The angular gradient of the test function for close velocities. -/
theorem near_gradient {K R : ℝ} (hK : 1 ≤ K) (hKR : 4*K ≤ R) (p : Pair) (hk : p.2 ≠ 0) (hp : ‖p.2‖ ≤ 2*K) :
    ‖testL (below R) p‖^2 ≤ 24*nearConst^2 * (highPart R p * bend (pairEnergy p/R^2)) * ‖p.2‖^4 := by
  have hR : 1 ≤ R := by linarith
  have hs := below_mild hR
  let H := highPart R p * bend (pairEnergy p/R^2)
  have hH : 0 ≤ H := mul_nonneg (high_nn _ _) (bend_nn (div_nonneg (energy_nn' p) (sq_nonneg R)))
  have hi (i : Fin 3) : testL (below R) p i ^ 2 ≤ 8*nearConst^2*H*‖p.2‖^4 := by
    obtain ⟨T,hT,hd,hm⟩ := tangent_rotations i
    have hF := rotation_derivative ((pairTest_smooth hs.smooth).differentiable (by simp)) i T hT hd p
    have hsl := (hF.tendsto_slope_zero_right).pow 2
    refine le_of_tendsto hsl ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have hn : ‖T t p.2‖ = ‖p.2‖ := (T t).norm_map _
    let σ := unitDir (T t p.2)
    have hσ : ‖p.2‖ • σ.val = T t p.2 := by rw [← hn]; exact restore_direction _
    have hj : jump (below R) (p,σ) = pairTest (below R) p.1 (T t p.2) - pairTest (below R) p.1 p.2 := by
      simp only [jump,hσ]
    have hb := near_square hK hKR p hk hp σ
    have hmin : ‖p.2‖^2 * mini p.2 σ ≤ t^2*‖p.2‖^2/4 := by
      have h₁ := step_half hk σ
      have h₂ : ‖step p.2 σ‖ ≤ t * ‖p.2‖ := by
        have := hm t p.2
        rw [abs_of_pos ht',norm_sub_rev] at this
        rw [step,hσ]
        exact this
      have h₃ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
      rw [h₁] at h₃
      have h₄ : mini p.2 σ ≤ half p.2 σ := min_le_left _ _
      nlinarith [mul_le_mul_of_nonneg_left h₄ (sq_nonneg ‖p.2‖)]
    have hb₂ : jump (below R) (p,σ)^2 ≤ t^2*(8*nearConst^2*H*‖p.2‖^4) := by
      refine hb.trans ?_
      have := mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ 32*nearConst^2*H*‖p.2‖^2)
      calc 32*nearConst^2 * (highPart R p * bend (pairEnergy p/R^2)) * (‖p.2‖^4 * mini p.2 σ) =
            32*nearConst^2*H*‖p.2‖^2*(‖p.2‖^2 * mini p.2 σ) := by simp only [H]; ring
        _ ≤ _ := this
        _ = _ := by ring
    have e : (t⁻¹ • (Function.uncurry (pairTest (below R)) (p.1,T (0+t) p.2) -
        Function.uncurry (pairTest (below R)) (p.1,T 0 p.2)))^2 = jump (below R) (p,σ)^2/t^2 := by
      rw [zero_add,hT,hj,smul_eq_mul,mul_pow,inv_pow,inv_mul_eq_div]
      rfl
    rw [e,div_le_iff₀ (by positivity)]
    linarith
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs,Fin.sum_univ_three]
  have := hi 0
  have := hi 1
  have := hi 2
  change _ ≤ 24*nearConst^2*H*‖p.2‖^4
  linarith

theorem gradient_mild {B : ℝ} (h : Mild φ B) (p : Pair) : ‖testL φ p‖^2 ≤ 3*B^2*‖p.2‖^2 := by
  have hi (i : Fin 3) : |testL φ p i|^2 ≤ (B*‖p.2‖)^2 := by
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    refine (testL_component_bound h.smooth h.nn h.der h.lip p i).trans ?_
    have : ‖p.2‖ * min ‖p.2‖ 1 ≤ ‖p.2‖ := mul_le_of_le_one_right (norm_nonneg _) (min_le_right _ _)
    exact mul_le_mul_of_nonneg_left this h.nn
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,Fin.sum_univ_three]
  have := hi 0
  have := hi 1
  have := hi 2
  nlinarith

theorem slowLoss_bound {R : ℝ} (hR : 1 ≤ R) (p : Pair) : |slowLoss R p| ≤ 300*R*‖p.2‖^2 := by
  have hs := below_mild hR
  have h (i : Fin 3) := angular_second_bound hs.smooth hs.nn hs.lip p i
  unfold slowLoss divX
  rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₁ : |∑ i, rotationD (fun z => testL (below R) z i) p i| ≤ 3*(50*R*‖p.2‖^2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_))
    simp
  linarith

theorem slowLoss_meas {R : ℝ} (hR : 1 ≤ R) : Measurable (slowLoss R) := by
  have hs := below_mild hR
  have : Continuous (fun p : Pair => ∑ i, rotationD (fun z => testL (below R) z i) p i) :=
    continuous_finsetSum _ fun i _ => rotationD_cont (smooth_testL hs.smooth i) i
  exact (this.const_mul (-2)).measurable

/-- The part of the Landau flux at large relative velocities, after integration by parts. -/
theorem far_landau (hl : -4 ≤ γ) (hg : γ < 0) {K R : ℝ} (hK : 1 ≤ K) (hR : 1 ≤ R) {ζ : Pair → ℝ}
    (hζ : Split K ζ) (hζs : ContDiff ℝ ∞ ζ) (hζr : ∀ c k l : Vel, ‖l‖ = ‖k‖ → ζ (c,l) = ζ (c,k))
    (hu : Admissible u) (hD : productionL γ u < ⊤) :
    Integrable (fun p => ζ p * inner ℝ ((-(‖p.2‖ ^ γ)) • selected u p) (testL (below R) p)) ∧
    Integrable (fun p : Pair => farPart γ ζ (slowLoss R) p * binaryDensity u p) ∧
    -(2 * ∫ p, ζ p * inner ℝ ((-(‖p.2‖ ^ γ)) • selected u p) (testL (below R) p)) =
      ∫ p : Pair, farPart γ ζ (slowLoss R) p * binaryDensity u p := by
  have hs := below_mild hR
  have hmo := (binary_moment hu).1
  have hζγ (p : Pair) : 0 ≤ ζ p * ‖p.2‖ ^ γ ∧ ζ p * ‖p.2‖ ^ γ ≤ 1 := by
    have h₄ : 0 ≤ ‖p.2‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
    refine ⟨mul_nonneg (hζ.nn _) h₄,?_⟩
    rcases le_total ‖p.2‖ K with h|h
    · rw [hζ.small p h,zero_mul]
      exact zero_le_one
    · have h₁ : ‖p.2‖ ^ γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hK.trans h) hg.le
      exact mul_le_one₀ (hζ.one _) h₄ h₁
  obtain ⟨i₁,_⟩ := landau_mild hu hD hs.smooth hζs.continuous.measurable (W := fun _ => 1) measurable_const
    (fun _ => zero_le_one) (fun _ => le_rfl) (q := fun p => 3*(50*R)^2*‖p.2‖^2) (by fun_prop)
    (fun p => by positivity) (fun p hp => by
      have h₁ := gradient_mild hs p
      have h₂ := (hζγ p).2
      have h₃ := (hζγ p).1
      have h₅ := mul_le_mul_of_nonneg_left h₁ (hζ.nn p)
      calc ζ p^2 * (‖p.2‖ ^ γ * ‖testL (below R) p‖^2) =
            (ζ p * ‖p.2‖ ^ γ) * (ζ p * ‖testL (below R) p‖^2) := by ring
        _ ≤ 1 * (1 * (3*(50*R)^2*‖p.2‖^2)) := by
            have := hζ.one p
            have := hζ.nn p
            gcongr
        _ = _ := by ring) (by
      refine (hmo.const_mul (3*(50*R)^2)).congr (ae_of_all _ fun p => ?_)
      simp only
      ring)
  have hfm : Measurable (fun p : Pair => farPart γ ζ (slowLoss R) p * binaryDensity u p) := by
    have hpm : Measurable (fun z : Pair => ‖z.2‖ ^ γ) := by fun_prop
    exact (hζs.continuous.measurable.mul (hpm.mul (slowLoss_meas hR))).mul (binary_measurable hu.1)
  have hfb (p : Pair) : |farPart γ ζ (slowLoss R) p * binaryDensity u p| ≤
      300*R*(‖p.2‖^2 * binaryDensity u p) := by
    have h₁ : |farPart γ ζ (slowLoss R) p| ≤ 300*R*‖p.2‖^2 := by
      have e : farPart γ ζ (slowLoss R) p = (ζ p * ‖p.2‖ ^ γ) * slowLoss R p := by
        unfold farPart
        ring
      rw [e,abs_mul,abs_of_nonneg (hζγ p).1]
      calc _ ≤ 1 * (300*R*‖p.2‖^2) := mul_le_mul (hζγ p).2 (slowLoss_bound hR p) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    rw [abs_mul,abs_of_nonneg (binary_nn hu p)]
    exact (mul_le_mul_of_nonneg_right h₁ (binary_nn hu p)).trans (le_of_eq (by ring))
  have hfi : Integrable (fun p : Pair => farPart γ ζ (slowLoss R) p * binaryDensity u p) :=
    (hmo.const_mul (300*R)).mono' hfm.aestronglyMeasurable (ae_of_all _ hfb)
  refine ⟨i₁,hfi,?_⟩
  obtain ⟨χ,x₁,x₂,x₃,x₄,x₅,x₆⟩ := radial_test_family
  have hcut (n : ℕ) : -(2 * ∫ p, χ n p * (ζ p * inner ℝ ((-(‖p.2‖ ^ γ)) • selected u p)
      (testL (below R) p))) = ∫ p : Pair, χ n p * (farPart γ ζ (slowLoss R) p * binaryDensity u p) := by
    let X (p : Pair) := ζ p * χ n p
    have y₁ : ContDiff ℝ ∞ X := hζs.mul (x₁ n)
    have y₂ : HasCompactSupport X := (x₂ n).mul_left
    have y₃ : tsupport X ⊆ offAxis := (tsupport_mul_subset_right (f := ζ) (g := χ n)).trans (x₃ n)
    have y₄ (p) : X p ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg (hζ.nn p) (x₄ n p).1,
      mul_le_one₀ (hζ.one p) (x₄ n p).1 (x₄ n p).2⟩
    have y₅ (c k l : Vel) (h : ‖l‖ = ‖k‖) : X (c,l) = X (c,k) := by simp only [X,hζr c k l h,x₆ n c k l h]
    have h := cut_pairing hl hg hs.smooth hu hD y₁ y₂ y₃ y₄
    have e₁ : (∫ p, χ n p * (ζ p * inner ℝ ((-(‖p.2‖ ^ γ)) • selected u p) (testL (below R) p))) =
        ∫ p, X p * inner ℝ ((-(‖p.2‖ ^ γ)) • selected u p) (testL (below R) p) := by
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [X]
      ring
    rw [e₁,h,ell,← integral_neg,← integral_const_mul,← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [divX_cut hs.smooth y₁ y₂ y₃ y₅ p,farPart,slowLoss,X]
    ring
  have hlim {f : Pair → ℝ} (hf : Integrable f) : Tendsto (fun n => ∫ p, χ n p * f p) atTop (𝓝 (∫ p, f p)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => |f p|)
      (fun n => (x₁ n).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable) hf.abs
      (fun n => ae_of_all _ fun p => ?_) (pair_norm_pos.mono fun p hp => ?_)
    · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (x₄ n p).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (x₄ n p).2
    · simpa using (x₅ p (norm_pos_iff.mp hp)).mul_const (f p)
  refine tendsto_nhds_unique (((hlim i₁).const_mul 2).neg) ?_
  simp_rw [hcut]
  exact hlim hfi

/-- The estimate at one time for the Landau equation. -/
theorem descent_landau (hl : -4 ≤ γ) (hg : γ < 0) {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    ∃ A c C : ℝ, 1 ≤ A ∧ 0 < c ∧ 0 ≤ C ∧ ∀ R, A ≤ R → ∀ u, Admissible u → m ≤ mass u →
      mass u + energy u ≤ M → productionL γ u < ⊤ →
      -pairingL γ (below R) u ≤ -c * tailSize γ A R u + C * ((partL γ R u).toReal + fade γ R) := by
  let N := 2*Real.sqrt (24*nearConst^2)
  obtain ⟨K,ρ,A,c,C,hK,hρ0,hρ,hA,hAρ,hc,hC,hall⟩ := combine γ (L := 2^34*17) (g := 1/512) (m := m) (M := M)
    (N := N) (by norm_num) (by norm_num) hm hM (by positivity)
  obtain ⟨ζ,hζ,hζs,hζr⟩ := split_exists hK
  refine ⟨A,c,C,by linarith,hc,hC,fun R hR u hu hmu hMu hD => ?_⟩
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hKR : 4*K ≤ R := hA.trans hR
  have hζm := hζs.continuous.measurable
  have hs := below_mild hR1
  obtain ⟨hci,htot⟩ := total_int (γ := γ) hl hg hK hR0 hu
  obtain ⟨n₁,n₂⟩ := landau_mild hu hD hs.smooth (ϑ := fun p => 1 - ζ p) (measurable_const.sub hζm)
    (high_meas R) (high_nn R) (high_le R) (q := fun p => 24*nearConst^2*closeTotal γ K R p)
    ((total_meas γ K R).const_mul _) (fun p => mul_nonneg (by positivity) (total_nn _ _ _ _)) (fun p hp => by
      have hkγ : 0 ≤ ‖p.2‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
      have h0 := high_nn R p
      have hct := total_nn γ K R p
      rcases le_total ‖p.2‖ (2*K) with h|h
      · have h₁ := near_gradient hK hKR p (norm_pos_iff.mp hp) h
        have h₂ : (1 - ζ p)^2 ≤ 1 := pow_le_one₀ (by linarith [hζ.one p]) (by linarith [hζ.nn p])
        have e : closeTotal γ K R p = ‖p.2‖ ^ γ * ‖p.2‖^4 * bend (pairEnergy p/R^2) := if_pos h
        rw [e]
        calc (1 - ζ p)^2 * (‖p.2‖ ^ γ * ‖testL (below R) p‖^2) ≤ 1 * (‖p.2‖ ^ γ *
              (24*nearConst^2 * (highPart R p * bend (pairEnergy p/R^2)) * ‖p.2‖^4)) := by gcongr
          _ = _ := by ring
      · rw [hζ.large p h,sub_self]
        have : 0 ≤ highPart R p * (24*nearConst^2*closeTotal γ K R p) := by positivity
        simpa using this) (by
      refine (hci.const_mul (24*nearConst^2)).congr (ae_of_all _ fun p => ?_)
      simp only
      ring)
  obtain ⟨f₁,f₂,f₃⟩ := far_landau hl hg hK hR1 hζ hζs hζr hu hD
  have hfar := far_estimate hl hg hK hA hR (by norm_num) (by norm_num) hm hρ0 hAρ hρ hu hmu hMu
    (slow_loss hR1) hζ f₂
  have hnear := near_estimate (A := A) hl hg hK hA hR hu hm hmu hMu
  have hP0 : 0 ≤ (partL γ R u).toReal := ENNReal.toReal_nonneg
  have hY0 : 0 ≤ tailSize γ A R u := tail_nn hu
  have hI0 : 0 ≤ ∫ p : Pair, closeTotal γ K R p * binaryDensity u p :=
    integral_nonneg fun p => mul_nonneg (total_nn γ K R p) (binary_nn hu p)
  have hW : (∫ p, highPart R p * landauDensity γ u p) ≤ (partL γ R u).toReal := by
    have h0 (p) : 0 ≤ highPart R p * landauDensity γ u p := mul_nonneg (high_nn _ _) (landauDensity_nn hu p)
    have hmm := ((high_meas R).mul (landauDensity_meas (γ := γ) hu)).aestronglyMeasurable (μ := volume)
    have e : (partL γ R u).toReal = 2 * ∫ p, highPart R p * landauDensity γ u p := by
      rw [partL,ENNReal.toReal_mul,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hmm]
      norm_num
    have : 0 ≤ ∫ p, highPart R p * landauDensity γ u p := integral_nonneg fun p => h0 p
    linarith
  have a₁ : -(2 * ∫ p, (1 - ζ p) * inner ℝ ((-(‖p.2‖ ^ γ)) • selected u p) (testL (below R) p)) ≤
      N * (Real.sqrt (partL γ R u).toReal *
        Real.sqrt (∫ p : Pair, closeTotal γ K R p * binaryDensity u p)) := by
    have h₁ := (neg_le_abs _).trans (abs_integral_le_integral_abs.trans n₂)
    have e : (∫ p, 24*nearConst^2*closeTotal γ K R p * binaryDensity u p) =
        24*nearConst^2 * ∫ p : Pair, closeTotal γ K R p * binaryDensity u p := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only
      ring
    rw [e,Real.sqrt_mul (by positivity)] at h₁
    have h₂ := Real.sqrt_le_sqrt hW
    have h₃ : 0 ≤ Real.sqrt (24*nearConst^2) * Real.sqrt (∫ p : Pair, closeTotal γ K R p * binaryDensity u p) := by
      positivity
    have h₄ := mul_le_mul_of_nonneg_right h₂ h₃
    simp only [N]
    linarith
  have hX := hall R hR (-(2 * ∫ p, (1 - ζ p) * inner ℝ ((-(‖p.2‖ ^ γ)) • selected u p) (testL (below R) p)) +
    ∫ p : Pair, farPart γ ζ (slowLoss R) p * binaryDensity u p) _ _ _ hP0 hY0 hI0
    (htot.trans (mul_le_mul_of_nonneg_left hnear (by norm_num))) (add_le_add a₁ hfar)
  rw [← f₃] at hX
  have hdec : pairingL γ (below R) u =
      2 * (∫ p, (1 - ζ p) * inner ℝ ((-(‖p.2‖ ^ γ)) • selected u p) (testL (below R) p)) +
      2 * ∫ p, ζ p * inner ℝ ((-(‖p.2‖ ^ γ)) • selected u p) (testL (below R) p) := by
    rw [pairingL,← mul_add,← integral_add n₁ f₁]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    ring
  rw [hdec]
  linarith

end Tail

end Kinetic
end
