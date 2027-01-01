module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.UniqueChain
public import Kinetic.UniqueLandauGain

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Unique

open Weak Graze Tail

variable {γ R : ℝ} {φ M u : Density}

/-- Bounded factors that converge almost everywhere against convergence in the mean. -/
theorem limit_mix {X : ℕ → Pair → ℝ} {X₀ : Pair → ℝ} {Y : ℕ → Pair → ℝ} {Y₀ : Pair → ℝ} {C : ℝ}
    (hX : ∀ n, Integrable (X n)) (hX₀ : Integrable X₀)
    (h : Tendsto (fun n => ∫ z, |X n z - X₀ z|) atTop (𝓝 0)) (hY : ∀ n, Measurable (Y n))
    (hC : ∀ n z, |Y n z| ≤ C) (hl : ∀ᵐ z, Tendsto (fun n => Y n z) atTop (𝓝 (Y₀ z))) :
    Tendsto (fun n => ∫ z, Y n z * X n z) atTop (𝓝 (∫ z, Y₀ z * X₀ z)) := by
  have h₁ : Tendsto (fun n => ∫ z, Y n z * X₀ z) atTop (𝓝 (∫ z, Y₀ z * X₀ z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => C * |X₀ z|)
      (fun n => (hY n).aestronglyMeasurable.mul hX₀.aestronglyMeasurable) (hX₀.abs.const_mul C)
      (fun n => ae_of_all _ fun z => ?_) (hl.mono fun z hz => hz.mul_const _)
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC n z) (abs_nonneg _)
  have h₂ : Tendsto (fun n => ∫ z, Y n z * (X n z - X₀ z)) atTop (𝓝 0) := by
    have h₃ := h.const_mul C
    rw [mul_zero] at h₃
    refine squeeze_zero_norm (fun n => ?_) h₃
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (((hX n).sub hX₀).abs.const_mul C) (ae_of_all _ fun z => ?_)
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC n z) (abs_nonneg _)
  have h₃ := h₂.add h₁
  rw [zero_add] at h₃
  refine h₃.congr fun n => ?_
  have i₁ : Integrable (fun z => Y n z * (X n z - X₀ z)) := pair_bounded_int ((hX n).sub hX₀) (hY n) (hC n)
  have i₂ : Integrable (fun z => Y n z * X₀ z) := pair_bounded_int hX₀ (hY n) (hC n)
  rw [← integral_add i₁ i₂]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  ring

theorem tilt_smooth (hM : ExactMaxwellian M) (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (binaryDensity (tilt M φ)) := by
  obtain ⟨m,_,e,θ,_,rfl⟩ := hM
  have hm : ContDiff ℝ ∞ (maxwellian m e θ) := by
    unfold maxwellian
    exact contDiff_const.mul (Real.contDiff_exp.comp
      ((((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).neg).div_const _))
  have ht : ContDiff ℝ ∞ (tilt (maxwellian m e θ) φ) := hm.mul (Real.contDiff_exp.comp hφ)
  unfold binaryDensity pairValue
  exact (ht.comp (by fun_prop)).mul (ht.comp (by fun_prop))

/-- The comparison state along the rotations. -/
theorem tilt_rotation (hM : ExactMaxwellian M) (hφ : ContDiff ℝ ∞ φ) (z : Pair) (i : Fin 3) :
    rotationD (binaryDensity (tilt M φ)) z i = binaryDensity (tilt M φ) z * testL φ z i := by
  have hs := tilt_smooth hM hφ
  obtain ⟨m,_,e,θ,_,rfl⟩ := hM
  obtain ⟨S,hS,hSd,_⟩ := tangent_rotations i
  have h₁ := rotation_derivative (hs.differentiable (by simp)) i S hS hSd z
  have h₂ := rotation_derivative ((pairTest_smooth hφ).differentiable (by simp)) i S hS hSd z
  have h₃ := (h₂.exp).const_mul (pairValue (maxwellian m e θ) z.1 z.2)
  have he : (fun t => binaryDensity (tilt (maxwellian m e θ) φ) (z.1,S t z.2)) = fun t =>
      pairValue (maxwellian m e θ) z.1 z.2 * Real.exp (Function.uncurry (pairTest φ) (z.1,S t z.2)) := by
    funext t
    change pairValue _ z.1 (S t z.2) = _
    rw [tilt_pair,maxwell_pair m θ e z.1 z.2 _ ((S t).norm_map _)]
    rfl
  rw [he] at h₁
  rw [h₁.unique h₃,hS]
  change _ = pairValue _ z.1 z.2 * testL φ z i
  rw [tilt_pair]
  change pairValue _ z.1 z.2 * (Real.exp (pairTest φ z.1 z.2) * testL φ z i) = _
  ring

/-- The chain rule for the quotient of the state and the comparison state, in weak form. -/
theorem chain_weak {h : ℝ → ℝ} {L : ℝ} (hh : ContDiff ℝ ∞ h) (hL : 0 ≤ L) (hd : ∀ p, |deriv h p| ≤ L)
    (hlip : ∀ p q, |h p - h q| ≤ L*|p-q|) (h0 : h 0 = 0) (hM : ExactMaxwellian M) (hφ : ContDiff ℝ ∞ φ)
    (hu : Admissible u) (hD : productionL γ u < ⊤) {J : Fin 3 → Pair → ℝ} (hJ : OffTest J) :
    Integrable (fun z => ∑ i, (deriv h (binaryDensity u z/binaryDensity (tilt M φ) z) *
        (selected u z i - binaryDensity u z * testL φ z i) + binaryDensity (tilt M φ) z *
        h (binaryDensity u z/binaryDensity (tilt M φ) z) * testL φ z i) * J i z) ∧
    (∫ z, ∑ i, (deriv h (binaryDensity u z/binaryDensity (tilt M φ) z) *
        (selected u z i - binaryDensity u z * testL φ z i) + binaryDensity (tilt M φ) z *
        h (binaryDensity u z/binaryDensity (tilt M φ) z) * testL φ z i) * J i z) =
      -∫ z, binaryDensity (tilt M φ) z * h (binaryDensity u z/binaryDensity (tilt M φ) z) * divX J z := by
  have hG := gradient_of_finite hD
  have hGs := tilt_smooth hM hφ
  have hrot := tilt_rotation hM hφ
  have hGp : ∀ z, 0 < binaryDensity (tilt M φ) z := by
    obtain ⟨m,hm,e,θ,hθ,rfl⟩ := hM
    exact binary_pos fun v => mul_pos (maxwell_pos e hm hθ v) (Real.exp_pos _)
  set G := binaryDensity (tilt M φ)
  set F := binaryDensity u
  have hF : Integrable F := binary_integrable hu.2.2.1
  have hFm : Measurable F := binary_measurable hu.1
  have ham := selected_meas hu.1
  let T (i : Fin 3) (z : Pair) := testL φ z i
  have hTc (i) : Continuous (T i) := (testL_i_smooth hφ i).continuous
  -- a compact set around the supports
  let K₀ : Set Pair := ⋃ i, tsupport (J i)
  have hK₀ : IsCompact K₀ := isCompact_iUnion hJ.compact
  have ho : IsOpen offAxis :=
    (isClosed_singleton : IsClosed ({0} : Set Vel)).isOpen_compl.preimage continuous_snd
  obtain ⟨δ,hδ,hδK⟩ := hK₀.exists_cthickening_subset_open ho (iUnion_subset hJ.off)
  let K₁ := Metric.cthickening δ K₀
  have hK₁ : IsCompact K₁ := hK₀.cthickening
  let H (i : Fin 3) : Pair → ℝ := K₁.indicator fun z => selected u z i
  have hai (i : Fin 3) : Measurable fun z => selected u z i := component_measurable ham i
  have hHm (i) : Measurable (H i) := (hai i).indicator hK₁.measurableSet
  have hHi (i) : Integrable (H i) := by
    refine (integrable_indicator_iff hK₁.measurableSet).mpr ?_
    have h₁ := (hG.1.mono_set hδK).integrableOn_isCompact hK₁
    exact (EuclideanSpace.proj i : Vel →L[ℝ] ℝ).integrable_comp h₁
  -- a subsequence with convergence almost everywhere
  obtain ⟨s,hs,hsl⟩ := l1_ae_subseq (fun n => pairMol_int n hF) hF (pairMol_L1 hF hFm)
  let Fn (n : ℕ) := pairMol (s n) F
  let Hn (i : Fin 3) (n : ℕ) := pairMol (s n) (H i)
  have hFns (n) : ContDiff ℝ ∞ (Fn n) := pairMol_smooth _ hF.locallyIntegrable
  have hrad : ∀ᶠ n in atTop, radius (s n) ≤ δ :=
    (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hs.tendsto_atTop).eventually (ge_mem_nhds hδ))
  have hcomm : ∀ᶠ n in atTop, ∀ z ∈ K₀, ∀ i, rotationD (Fn n) z i = Hn i n z := by
    filter_upwards [hrad] with n hn z hz i
    have hb : Metric.closedBall z (radius (s n)) ⊆ K₁ :=
      (Metric.closedBall_subset_closedBall hn).trans (Metric.closedBall_subset_cthickening hz δ)
    change rotationD (pairMol (s n) F) z i = pairMol (s n) (H i) z
    rw [pairMol_rotation hF hG (s n) z (hb.trans hδK) i,pairMol_apply]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    by_cases hx : x ∈ K₁
    · rw [show H i x = selected u x i from indicator_of_mem hx _]
    · have : pairKernel (s n) (z-x) = 0 := by
        refine pairKernel_zero ?_
        by_contra hc
        refine hx (hb ?_)
        rw [Metric.mem_closedBall,dist_eq_norm']
        exact (not_le.mp hc).le
      rw [this,zero_mul,zero_mul]
  let V (n : ℕ) (z : Pair) := G z * h (Fn n z/G z)
  have hVs (n) : ContDiff ℝ ∞ (V n) := hGs.mul (hh.comp ((hFns n).div hGs fun z => (hGp z).ne'))
  have hVd (n : ℕ) (z : Pair) (i : Fin 3) : rotationD (V n) z i =
      deriv h (Fn n z/G z) * (rotationD (Fn n) z i - Fn n z * T i z) + G z * h (Fn n z/G z) * T i z := by
    obtain ⟨S,hS,hSd,_⟩ := tangent_rotations i
    have a₁ := rotation_derivative ((hVs n).differentiable (by simp)) i S hS hSd z
    have a₂ := rotation_derivative (hGs.differentiable (by simp)) i S hS hSd z
    have a₃ := rotation_derivative ((hFns n).differentiable (by simp)) i S hS hSd z
    have hz0 : (z.1,S 0 z.2) = z := by rw [hS]
    have hg0 : G (z.1,S 0 z.2) ≠ 0 := (hGp _).ne'
    have a₄ := a₃.div a₂ hg0
    have a₅ := ((hh.differentiable (by simp)) (Fn n (z.1,S 0 z.2)/G (z.1,S 0 z.2))).hasDerivAt.comp 0 a₄
    have a₆ := a₂.mul a₅
    rw [a₁.unique a₆,hrot]
    simp only [Function.comp_apply,Pi.div_apply]
    rw [hz0]
    have := (hGp z).ne'
    change G z * T i z * h (Fn n z/G z) + G z * (deriv h (Fn n z/G z) * ((rotationD (Fn n) z i * G z -
      Fn n z * (G z * T i z))/G z^2)) = _
    field_simp
    ring
  have hout (i : Fin 3) {z : Pair} (hz : z ∉ K₀) : J i z = 0 := by
    by_contra hn
    exact hz (mem_iUnion.mpr ⟨i,subset_tsupport _ hn⟩)
  -- the identity for the smooth functions
  have hsm : ∀ᶠ n in atTop, (∫ z, ∑ i, (deriv h (Fn n z/G z) * (Hn i n z - Fn n z * T i z) +
      G z * h (Fn n z/G z) * T i z) * J i z) = -∫ z, G z * h (Fn n z/G z) * divX J z := by
    filter_upwards [hcomm] with n hn
    rw [← rotation_parts (hVs n) hJ]
    refine integral_congr_ae (ae_of_all _ fun z => Finset.sum_congr rfl fun i _ => ?_)
    simp only
    by_cases hz : z ∈ K₀
    · rw [hVd,hn z hz i]
    · rw [hout i hz,mul_zero,mul_zero]
  -- bounds
  have hhd : Measurable (deriv h) := (hh.continuous_deriv (by simp)).measurable
  have hq (n) : Measurable fun z => Fn n z/G z := (hFns n).continuous.measurable.div hGs.continuous.measurable
  have hq₀ : Measurable fun z => F z/G z := hFm.div hGs.continuous.measurable
  have bJ (i) := cc_bound (hJ.smooth i).continuous (hJ.compact i)
  have bTJ (i) := cc_bound ((hTc i).mul (hJ.smooth i).continuous) (hJ.compact i).mul_left
  choose B₁ hB₁ using bJ
  choose B₂ hB₂ using bTJ
  obtain ⟨B₃,hB₃⟩ := divX_bound hJ
  have hdl : ∀ᵐ z, Tendsto (fun n => deriv h (Fn n z/G z)) atTop (𝓝 (deriv h (F z/G z))) :=
    hsl.mono fun z hz => ((hh.continuous_deriv (by simp)).tendsto _).comp (hz.div_const _)
  -- convergence in the mean
  have cF : Tendsto (fun n => ∫ z, |Fn n z - F z|) atTop (𝓝 0) := (pairMol_L1 hF hFm).comp hs.tendsto_atTop
  have cH (i) : Tendsto (fun n => ∫ z, |Hn i n z - H i z|) atTop (𝓝 0) :=
    (pairMol_L1 (hHi i) (hHm i)).comp hs.tendsto_atTop
  have iFn (n) : Integrable (Fn n) := pairMol_int _ hF
  have iHn (i n) : Integrable (Hn i n) := pairMol_int _ (hHi i)
  have vle {f g : Pair → ℝ} (z) : |G z * h (f z/G z) - G z * h (g z/G z)| ≤ L*|f z - g z| := by
    have hg := hGp z
    rw [← mul_sub,abs_mul,abs_of_pos hg]
    refine (mul_le_mul_of_nonneg_left (hlip _ _) hg.le).trans (le_of_eq ?_)
    rw [← sub_div,abs_div,abs_of_pos hg]
    field_simp
  have vint {f : Pair → ℝ} (hf : Integrable f) (hfm : Measurable f) : Integrable (fun z => G z * h (f z/G z)) := by
    refine (hf.abs.const_mul L).mono' (hGs.continuous.measurable.mul (hh.continuous.measurable.comp
      (hfm.div hGs.continuous.measurable))).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have := vle (f := f) (g := fun _ => 0) z
    simpa [h0] using this
  have iVn (n) := vint (iFn n) (hFns n).continuous.measurable
  have iV := vint hF hFm
  have cV : Tendsto (fun n => ∫ z, |G z * h (Fn n z/G z) - G z * h (F z/G z)|) atTop (𝓝 0) := by
    have h₁ := cF.const_mul L
    rw [mul_zero] at h₁
    refine squeeze_zero (fun n => integral_nonneg fun z => abs_nonneg _) (fun n => ?_) h₁
    rw [← integral_const_mul]
    exact integral_mono ((iVn n).sub iV).abs (((iFn n).sub hF).abs.const_mul L) fun z => vle z
  have hB₁0 (i) : 0 ≤ B₁ i := (abs_nonneg _).trans (hB₁ i (0,0))
  have hB₂0 (i) : 0 ≤ B₂ i := (abs_nonneg _).trans (hB₂ i (0,0))
  -- the limits of the parts
  have y₁m (i n) : Measurable fun z => deriv h (Fn n z/G z) * J i z :=
    (hhd.comp (hq n)).mul (hJ.smooth i).continuous.measurable
  have y₁b (i n) (z) : |deriv h (Fn n z/G z) * J i z| ≤ L*B₁ i := by
    rw [abs_mul]; exact mul_le_mul (hd _) (hB₁ i z) (abs_nonneg _) hL
  have y₂m (i n) : Measurable fun z => deriv h (Fn n z/G z) * (T i z * J i z) :=
    (hhd.comp (hq n)).mul ((hTc i).mul (hJ.smooth i).continuous).measurable
  have y₂b (i n) (z) : |deriv h (Fn n z/G z) * (T i z * J i z)| ≤ L*B₂ i := by
    rw [abs_mul]; exact mul_le_mul (hd _) (hB₂ i z) (abs_nonneg _) hL
  have y₃m (i) : Measurable fun z => T i z * J i z := ((hTc i).mul (hJ.smooth i).continuous).measurable
  have l₁ (i) := limit_mix (iHn i) (hHi i) (cH i) (y₁m i) (y₁b i) (hdl.mono fun z hz => hz.mul_const (J i z))
  have l₂ (i) := limit_mix iFn hF cF (y₂m i) (y₂b i) (hdl.mono fun z hz => hz.mul_const (T i z * J i z))
  have l₃ (i) := limit_mix iVn iV cV (Y := fun _ z => T i z * J i z) (Y₀ := fun z => T i z * J i z)
    (fun _ => y₃m i) (fun _ => hB₂ i) (ae_of_all _ fun z => tendsto_const_nhds)
  have l₄ := limit_mix iVn iV cV (Y := fun _ z => divX J z) (Y₀ := fun z => divX J z)
    (fun _ => (divX_cont hJ).measurable) (fun _ => hB₃) (ae_of_all _ fun z => tendsto_const_nhds)
  have hsplit (i : Fin 3) {f a : Pair → ℝ} (hf : Integrable f) (hfm : Measurable f) (ha : Integrable a) :
      Integrable (fun z => (deriv h (f z/G z) * (a z - f z * T i z) + G z * h (f z/G z) * T i z) * J i z) ∧
      (∫ z, (deriv h (f z/G z) * (a z - f z * T i z) + G z * h (f z/G z) * T i z) * J i z) =
      (∫ z, (deriv h (f z/G z) * J i z) * a z) - (∫ z, (deriv h (f z/G z) * (T i z * J i z)) * f z) +
        ∫ z, (T i z * J i z) * (G z * h (f z/G z)) := by
    have hqf : Measurable fun z => f z/G z := hfm.div hGs.continuous.measurable
    have j₁ : Integrable fun z => (deriv h (f z/G z) * J i z) * a z := pair_bounded_int ha
      ((hhd.comp hqf).mul (hJ.smooth i).continuous.measurable) (C := L*B₁ i) fun z => by
        rw [abs_mul]; exact mul_le_mul (hd _) (hB₁ i z) (abs_nonneg _) hL
    have j₂ : Integrable fun z => (deriv h (f z/G z) * (T i z * J i z)) * f z := pair_bounded_int hf
      ((hhd.comp hqf).mul (y₃m i)) (C := L*B₂ i) fun z => by
        rw [abs_mul]; exact mul_le_mul (hd _) (hB₂ i z) (abs_nonneg _) hL
    have j₃ : Integrable fun z => (T i z * J i z) * (G z * h (f z/G z)) := pair_bounded_int (vint hf hfm) (y₃m i) (hB₂ i)
    have j₄ : Integrable fun z => (deriv h (f z/G z) * J i z) * a z - (deriv h (f z/G z) * (T i z * J i z)) * f z := j₁.sub j₂
    have e : (fun z => (deriv h (f z/G z) * (a z - f z * T i z) + G z * h (f z/G z) * T i z) * J i z) = fun z =>
        ((deriv h (f z/G z) * J i z) * a z - (deriv h (f z/G z) * (T i z * J i z)) * f z) +
          (T i z * J i z) * (G z * h (f z/G z)) := by
      ext z
      ring
    rw [e]
    exact ⟨j₄.add j₃,by rw [integral_add j₄ j₃,integral_sub j₁ j₂]⟩
  -- the selected gradient and its restriction agree on the support
  have hrestr (i : Fin 3) (z : Pair) : (deriv h (F z/G z) * (H i z - F z * T i z) + G z * h (F z/G z) * T i z) * J i z =
      (deriv h (F z/G z) * (selected u z i - F z * T i z) + G z * h (F z/G z) * T i z) * J i z := by
    by_cases hz : z ∈ K₀
    · rw [show H i z = selected u z i from indicator_of_mem (Metric.self_subset_cthickening _ hz) _]
    · rw [hout i hz,mul_zero,mul_zero]
  have main (i : Fin 3) := hsplit i hF hFm (hHi i)
  have hleft : Tendsto (fun n => ∫ z, ∑ i, (deriv h (Fn n z/G z) * (Hn i n z - Fn n z * T i z) +
      G z * h (Fn n z/G z) * T i z) * J i z) atTop
      (𝓝 (∫ z, ∑ i, (deriv h (F z/G z) * (H i z - F z * T i z) + G z * h (F z/G z) * T i z) * J i z)) := by
    rw [integral_finsetSum _ fun i _ => (main i).1]
    have e (n : ℕ) : (∫ z, ∑ i, (deriv h (Fn n z/G z) * (Hn i n z - Fn n z * T i z) +
        G z * h (Fn n z/G z) * T i z) * J i z) = ∑ i, ∫ z, (deriv h (Fn n z/G z) * (Hn i n z - Fn n z * T i z) +
        G z * h (Fn n z/G z) * T i z) * J i z :=
      integral_finsetSum _ fun i _ => (hsplit i (iFn n) (hFns n).continuous.measurable (iHn i n)).1
    simp only [e]
    refine tendsto_finsetSum _ fun i _ => ?_
    rw [(main i).2]
    simp only [(hsplit i (iFn _) (hFns _).continuous.measurable (iHn i _)).2]
    exact ((l₁ i).sub (l₂ i)).add (l₃ i)
  simp only [hrestr] at hleft
  constructor
  · refine integrable_finsetSum _ fun i _ => ?_
    exact (main i).1.congr (ae_of_all _ fun z => hrestr i z)
  · have hr : Tendsto (fun n => -∫ z, G z * h (Fn n z/G z) * divX J z) atTop
        (𝓝 (-∫ z, G z * h (F z/G z) * divX J z)) := by
      refine Tendsto.neg ?_
      simpa only [mul_comm (divX J _)] using l₄
    exact tendsto_nhds_unique hleft (hr.congr' (hsm.mono fun n hn => hn.symm))

end Unique

end Kinetic
end
