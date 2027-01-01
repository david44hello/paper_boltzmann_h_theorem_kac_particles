module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacCasesInput
public import Kinetic.LandauChain
public import Kinetic.UniqueChain

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.Outside
open Kinetic.Unique Weak Graze

/-! The angular derivative of `√F` and the one of `F` give the same production and the same current. -/

variable {u : Density} {G : VectorField} {γ : ℝ}

/-- The derivative of `√F` from the one of `F`, zero where `F` is zero. -/
def rootOf (u : Density) (G : VectorField) : VectorField := fun z => (2 * Real.sqrt (binaryDensity u z))⁻¹ • G z

theorem root_back (h0 : ∀ v, 0 ≤ u v) {z : Pair} (h : binaryDensity u z = 0 → G z = 0) :
    (2 * Real.sqrt (binaryDensity u z)) • rootOf u G z = G z := by
  unfold rootOf
  rcases (binary_nonneg h0 z).eq_or_lt with e|e
  · rw [h e.symm,smul_zero,smul_zero]
  · exact smul_inv_smul₀ (by have := Real.sqrt_pos.mpr e; positivity) _

theorem root_square_eq (h0 : ∀ v, 0 ≤ u v) {z : Pair} (h : binaryDensity u z = 0 → G z = 0) :
    quadratic ‖G z‖ (binaryDensity u z) = 4 * ENNReal.ofReal (‖rootOf u G z‖^2) := by
  have hb := root_back h0 h
  have hs := Real.sq_sqrt (binary_nonneg h0 z)
  have hn := Real.sqrt_nonneg (binaryDensity u z)
  have e : ‖G z‖^2 = 4 * binaryDensity u z * ‖rootOf u G z‖^2 := by
    conv_lhs => rw [← hb]
    rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,mul_pow,hs]; norm_num
  unfold quadratic
  by_cases hG : ‖G z‖ = 0
  · have hr : rootOf u G z = 0 := by unfold rootOf; rw [norm_eq_zero.mp hG,smul_zero]
    simp [hG,hr]
  · have hF : binaryDensity u z ≠ 0 := fun hF => hG (by rw [h hF,norm_zero])
    rw [if_neg hG,if_neg hF,e,show 4 * binaryDensity u z * ‖rootOf u G z‖^2 / binaryDensity u z = 4 * ‖rootOf u G z‖^2 by field_simp,
      ENNReal.ofReal_mul (by norm_num)]
    norm_num

/-- The production is the same number in both forms. -/
theorem root_production (h0 : ∀ v, 0 ≤ u v) (hG : AngularGradient u G) : rootProduction γ (rootOf u G) = productionL γ u := by
  rw [production_eq_of_gradient hG]
  unfold rootProduction productionWith
  have e : (∫⁻ z : Pair, ENNReal.ofReal (‖z.2‖ ^ γ) * quadratic ‖G z‖ (pairValue u z.1 z.2)) =
      ∫⁻ z : Pair, 4 * (ENNReal.ofReal (‖z.2‖ ^ γ) * ENNReal.ofReal (‖rootOf u G z‖^2)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hG.2.1] with z hz
    have := root_square_eq (G := G) h0 hz
    change _ * quadratic ‖G z‖ (binaryDensity u z) = _
    rw [this]; ring
  rw [e,lintegral_const_mul' _ _ (by norm_num),← mul_assoc]
  norm_num

theorem root_meas (hu : Measurable u) (hG : Measurable G) : Measurable (rootOf u G) :=
  ((binary_measurable hu).sqrt.const_mul 2).inv.smul hG

/-- A finite production makes the derivative of `√F` square integrable in each ball. -/
theorem root_local (hu : Measurable u) (hG : Measurable G) (hγ : γ < 0) (hfin : rootProduction γ (rootOf u G) < ⊤) :
    LocallyIntegrableOn (rootOf u G) offAxis := by
  have hI : (∫⁻ z : Pair, ENNReal.ofReal (‖z.2‖ ^ γ) * ENNReal.ofReal (‖rootOf u G z‖^2)) < ⊤ := by
    by_contra hn
    rw [not_lt,top_le_iff] at hn
    unfold rootProduction at hfin
    rw [hn,ENNReal.mul_top (by norm_num)] at hfin
    exact hfin.ne rfl
  intro x _
  refine ⟨Metric.closedBall x 1,mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x one_pos),
    (root_meas hu hG).aestronglyMeasurable,?_⟩
  let M := ‖x‖+1
  have hM : 0 < M := by positivity
  have hp : 0 < M ^ γ := Real.rpow_pos_of_pos hM _
  have key : ∀ᵐ z ∂(volume : Measure Pair).restrict (Metric.closedBall x 1), ‖rootOf u G z‖ₑ ≤
      1 + ENNReal.ofReal (M ^ γ)⁻¹ * (ENNReal.ofReal (‖z.2‖ ^ γ) * ENNReal.ofReal (‖rootOf u G z‖^2)) := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall,ae_restrict_of_ae offAxis_full] with z hz ho
    have h₁ : ‖z.2‖ ≤ M := by
      have h₂ : ‖z‖ ≤ ‖x‖ + 1 := by
        have := norm_le_norm_add_norm_sub x z
        rw [Metric.mem_closedBall,dist_eq_norm'] at hz
        linarith
      exact (norm_snd_le z).trans h₂
    have h₂ : M ^ γ ≤ ‖z.2‖ ^ γ := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr ho) h₁ hγ.le
    have h₃ : ‖rootOf u G z‖ ≤ 1 + (M ^ γ)⁻¹ * (‖z.2‖ ^ γ * ‖rootOf u G z‖^2) := by
      have h₄ : ‖rootOf u G z‖^2 ≤ (M ^ γ)⁻¹ * (‖z.2‖ ^ γ * ‖rootOf u G z‖^2) := by
        rw [← mul_assoc]
        refine le_mul_of_one_le_left (sq_nonneg _) ?_
        rw [inv_mul_eq_div,one_le_div hp]; exact h₂
      nlinarith [sq_nonneg (‖rootOf u G z‖-1),norm_nonneg (rootOf u G z)]
    rw [← ofReal_norm,← ENNReal.ofReal_mul (hp.le.trans h₂),← ENNReal.ofReal_mul (inv_pos.mpr hp).le,← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by have := hp.le.trans h₂; positivity)]
    exact ENNReal.ofReal_le_ofReal h₃
  refine (lintegral_mono_ae key).trans_lt ?_
  rw [lintegral_add_left measurable_const,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.add_lt_top.mpr ⟨?_,ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((setLIntegral_le_lintegral _ _).trans_lt hI)⟩
  rw [lintegral_one,Measure.restrict_apply_univ]
  exact measure_closedBall_lt_top

/-! ### The chain rule -/

theorem pairMol_nn {F : Pair → ℝ} (h : ∀ z, 0 ≤ F z) (n : ℕ) (z : Pair) : 0 ≤ pairMol n F z := by
  rw [pairMol_scale]
  exact integral_nonneg fun y => mul_nonneg (div_nonneg (domeTwo_nn y) domeMass_pos.le) (h _)

theorem sqrt_gap {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 < ε) :
    |Real.sqrt (a+ε) - Real.sqrt (b+ε)| ≤ (Real.sqrt ε)⁻¹ * |a-b| := by
  have hs := Real.sqrt_pos.mpr hε
  have h₁ := Real.sqrt_le_sqrt (show ε ≤ a+ε by linarith)
  have h₂ := Real.sqrt_le_sqrt (show ε ≤ b+ε by linarith)
  have h₃ := Real.sq_sqrt (show 0 ≤ a+ε by linarith)
  have h₄ := Real.sq_sqrt (show 0 ≤ b+ε by linarith)
  have e : (Real.sqrt (a+ε) - Real.sqrt (b+ε)) * (Real.sqrt (a+ε) + Real.sqrt (b+ε)) = a-b := by nlinarith
  rw [inv_mul_eq_div,le_div_iff₀ hs,← e,abs_mul,abs_of_pos (show 0 < Real.sqrt (a+ε) + Real.sqrt (b+ε) by linarith)]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

/-- Convergence in the mean against bounded functions. -/
theorem mean_pairing {a : ℕ → Pair → ℝ} {c : Pair → ℝ} {b : ℕ → Pair → ℝ} {C : ℝ} (hi : ∀ n, Integrable (fun z => a n z - c z))
    (hb : ∀ n z, |b n z| ≤ C) (h : Tendsto (fun n => ∫ z, |a n z - c z|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, (a n z - c z) * b n z) atTop (𝓝 0) := by
  have h₂ : Tendsto (fun n => (∫ z, |a n z - c z|) * C) atTop (𝓝 0) := by simpa using h.mul_const C
  refine squeeze_zero_norm (fun n => ?_) h₂
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hi n).abs.mul_const C) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb n z) (abs_nonneg _)

theorem bounded_pair {f b : Pair → ℝ} {C : ℝ} (hf : Integrable f) (hm : Measurable b) (hb : ∀ z, |b z| ≤ C) :
    Integrable fun z => f z * b z := by
  refine (hf.abs.mul_const C).mono' (hf.aestronglyMeasurable.mul hm.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb z) (abs_nonneg _)

theorem root_step (hu : Admissible u) (hGm : Measurable G) (hG : AngularGradient u G) {φ : Pair → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ offAxis) (i : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    (∫ z, G z i * (φ z / (2 * Real.sqrt (binaryDensity u z + ε)))) =
      -∫ z, Real.sqrt (binaryDensity u z + ε) * rotationD φ z i := by
  let F := binaryDensity u
  have hF : Integrable F := binary_integrable hu.2.2.1
  have hFm : Measurable F := binary_measurable hu.1
  have hF0 : ∀ z, 0 ≤ F z := binary_nonneg hu.2.1
  have hse := Real.sqrt_pos.mpr hε
  have hoff : IsOpen offAxis := isOpen_ne_fun continuous_snd continuous_const
  obtain ⟨δ,hδ,hK⟩ := hc.isCompact.exists_cthickening_subset_open hoff hs
  let K := Metric.cthickening δ (tsupport φ)
  have hKc : IsCompact K := hc.isCompact.cthickening
  let g : Pair → ℝ := K.indicator fun z => G z i
  have hGi : Measurable fun z => G z i := (EuclideanSpace.proj i : Vel →L[ℝ] ℝ).continuous.measurable.comp hGm
  have hgm : Measurable g := hGi.indicator hKc.isClosed.measurableSet
  have hgi : Integrable g :=
    ((local_component hG i).integrableOn_compact_subset hK hKc).integrable_indicator hKc.isClosed.measurableSet
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hφ.continuous
  have hDc := rotationD_cont hφ i
  have hDs := rotationD_compact hc i
  obtain ⟨C',hC'⟩ := hDs.exists_bound_of_continuous hDc
  let V (n : ℕ) (z : Pair) : ℝ := Real.sqrt (pairMol n F z + ε)
  have hVs (n : ℕ) (z : Pair) : Real.sqrt ε ≤ V n z := Real.sqrt_le_sqrt (by linarith [pairMol_nn hF0 n z])
  have hpos (n : ℕ) (z : Pair) : pairMol n F z + ε ≠ 0 := by have := pairMol_nn hF0 n z; positivity
  have hsm (n : ℕ) := pairMol_smooth n hF.locallyIntegrable
  have hVd (n : ℕ) : ContDiff ℝ ∞ (V n) := ((hsm n).add contDiff_const).sqrt (hpos n)
  -- integration by parts for the smooth functions
  have step (n : ℕ) (hn : radius n ≤ δ) : (∫ z, pairMol n g z * (φ z / (2 * V n z))) = -∫ z, V n z * rotationD φ z i := by
    let J : Fin 3 → Pair → ℝ := fun j => if j = i then φ else 0
    have hJ : OffTest J := by
      refine ⟨fun j => ?_,fun j => ?_,fun j => ?_⟩ <;> by_cases hj : j = i <;> simp only [J,hj,if_true,if_false]
      · exact hφ
      · exact contDiff_const
      · exact hc
      · exact HasCompactSupport.zero
      · exact hs
      · simp [tsupport]
    have h := rotation_parts (hVd n) hJ
    have e₁ (z : Pair) : (∑ j, rotationD (V n) z j * J j z) = rotationD (V n) z i * φ z := by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [J,hj]) (fun h => absurd (Finset.mem_univ i) h)]; simp [J]
    have e₂ (z : Pair) : divX J z = rotationD φ z i := by
      unfold divX
      rw [Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h)]
      · simp [J]
      · simp [J,hj,rotationD]
    simp_rw [e₁,e₂] at h
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    by_cases hz : z ∈ tsupport φ
    · have hball : Metric.closedBall z (radius n) ⊆ K :=
        (Metric.closedBall_subset_closedBall hn).trans (Metric.closedBall_subset_cthickening hz δ)
      have h₁ := pairMol_rotation hF hG n z (hball.trans hK) i
      have h₂ : (∫ x, pairKernel n (z-x) * G x i) = pairMol n g z := by
        rw [pairMol_apply]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        beta_reduce
        by_cases hx : x ∈ K
        · simp only [g,indicator_of_mem hx]
        · have : radius n ≤ ‖z-x‖ := by
            by_contra hh
            exact hx (hball (by rw [Metric.mem_closedBall,dist_eq_norm']; exact (not_le.mp hh).le))
          rw [pairKernel_zero this,zero_mul,zero_mul]
      have h₃ : rotationD (V n) z i = 1/(2*V n z) * rotationD (pairMol n F) z i := by
        have hd := (((hsm n).differentiable (by simp)) z).hasFDerivAt.add_const ε
        have hd' := hd.sqrt (hpos n z)
        change fderiv ℝ (fun y => Real.sqrt (pairMol n F y + ε)) z (0,tangent i z.2) = _
        rw [hd'.fderiv]
        rfl
      rw [h₃,h₁,h₂]; ring
    · rw [image_eq_zero_of_notMem_tsupport hz]; simp
  have hrad : ∀ᶠ n in atTop, radius n ≤ δ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hδ
  have hFl := pairMol_L1 hF hFm
  have hgl := pairMol_L1 hgi hgm
  obtain ⟨θ,hθ,hae⟩ := l1_ae_subseq (fun n => pairMol_int n hF) hF hFl
  have hθt := hθ.tendsto_atTop
  have hVm (n : ℕ) : Measurable (V n) := (hVd n).continuous.measurable
  have hq (n : ℕ) (z : Pair) : |φ z / (2 * V n z)| ≤ C * (Real.sqrt ε)⁻¹ := by
    have h₁ := hVs n z
    have hV0 : 0 < V n z := hse.trans_le h₁
    rw [abs_div,abs_of_pos (show 0 < 2 * V n z by positivity),div_eq_mul_inv]
    have hCz : |φ z| ≤ C := hC z
    refine mul_le_mul hCz (inv_anti₀ hse (by linarith)) (by positivity) ((abs_nonneg _).trans hCz)
  -- the limit of the left side
  have left : Tendsto (fun n => ∫ z, pairMol (θ n) g z * (φ z / (2 * V (θ n) z))) atTop
      (𝓝 (∫ z, g z * (φ z / (2 * Real.sqrt (F z + ε))))) := by
    have h₁ := mean_pairing (b := fun n z => φ z / (2 * V (θ n) z)) (fun n => (pairMol_int (θ n) hgi).sub hgi) (fun n z => hq (θ n) z) (hgl.comp hθt)
    have hφm : Measurable φ := hφ.continuous.measurable
    have h₂ : Tendsto (fun n => ∫ z, g z * (φ z / (2 * V (θ n) z))) atTop (𝓝 (∫ z, g z * (φ z / (2 * Real.sqrt (F z + ε))))) := by
      refine tendsto_integral_of_dominated_convergence (fun z => |g z| * (C * (Real.sqrt ε)⁻¹))
        (fun n => (hgm.mul (hφm.div ((hVm (θ n)).const_mul 2))).aestronglyMeasurable) (hgi.abs.mul_const _) (fun n => ae_of_all _ fun z => ?_) ?_
      · rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul_of_nonneg_left (hq (θ n) z) (abs_nonneg _)
      · filter_upwards [hae] with z hz
        have h₃ : Tendsto (fun n => V (θ n) z) atTop (𝓝 (Real.sqrt (F z + ε))) := (hz.add_const ε).sqrt
        have h₄ : 2 * Real.sqrt (F z + ε) ≠ 0 := by have := Real.sqrt_pos.mpr (show 0 < F z + ε by have := hF0 z; positivity); positivity
        exact (tendsto_const_nhds.div (h₃.const_mul 2) h₄).const_mul _
    have h₃ := h₁.add h₂
    rw [zero_add] at h₃
    refine h₃.congr fun n => ?_
    have hbm : Measurable fun z => φ z / (2 * V (θ n) z) := hφm.div ((hVm (θ n)).const_mul 2)
    have i₁ : Integrable fun z => (pairMol (θ n) g z - g z) * (φ z / (2 * V (θ n) z)) :=
      bounded_pair ((pairMol_int (θ n) hgi).sub hgi) hbm (hq (θ n))
    rw [← integral_add i₁ (bounded_pair hgi hbm (hq (θ n)))]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  have right : Tendsto (fun n => ∫ z, V (θ n) z * rotationD φ z i) atTop (𝓝 (∫ z, Real.sqrt (F z + ε) * rotationD φ z i)) := by
    have gap (n : ℕ) (z : Pair) : |V n z - Real.sqrt (F z + ε)| ≤ (Real.sqrt ε)⁻¹ * |pairMol n F z - F z| :=
      sqrt_gap (pairMol_nn hF0 n z) (hF0 z) hε
    have hSm : Measurable fun z => Real.sqrt (F z + ε) := (hFm.add_const ε).sqrt
    have hdi (n : ℕ) : Integrable fun z => V n z - Real.sqrt (F z + ε) :=
      (((pairMol_int n hF).sub hF).abs.const_mul (Real.sqrt ε)⁻¹).mono' ((hVm n).sub hSm).aestronglyMeasurable (ae_of_all _ (gap n))
    have hz : Tendsto (fun n => ∫ z, |V (θ n) z - Real.sqrt (F z + ε)|) atTop (𝓝 0) := by
      have h₀ : Tendsto (fun n => (Real.sqrt ε)⁻¹ * ∫ z, |pairMol (θ n) F z - F z|) atTop (𝓝 0) := by
        simpa using (hFl.comp hθt).const_mul (Real.sqrt ε)⁻¹
      refine squeeze_zero (fun n => integral_nonneg fun z => abs_nonneg _) (fun n => ?_) h₀
      rw [← integral_const_mul]
      exact integral_mono (hdi (θ n)).abs (((pairMol_int (θ n) hF).sub hF).abs.const_mul _) (gap (θ n))
    have h₁ := mean_pairing (b := fun _ z => rotationD φ z i) (fun n => hdi (θ n)) (fun _ z => hC' z) hz
    have h₂ := h₁.add_const (∫ z, Real.sqrt (F z + ε) * rotationD φ z i)
    rw [zero_add] at h₂
    refine h₂.congr fun n => ?_
    have i₁ : Integrable fun z => (V (θ n) z - Real.sqrt (F z + ε)) * rotationD φ z i := bounded_pair (hdi (θ n)) hDc.measurable hC'
    have i₂ : Integrable fun z => V (θ n) z * rotationD φ z i :=
      ((hVd (θ n)).continuous.mul hDc).integrable_of_hasCompactSupport hDs.mul_left
    have i₃ : Integrable fun z => Real.sqrt (F z + ε) * rotationD φ z i := (i₂.sub i₁).congr (ae_of_all _ fun z => by simp only [Pi.sub_apply]; ring)
    rw [← integral_add i₁ i₃]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  have e₁ : (∫ z, g z * (φ z / (2 * Real.sqrt (F z + ε)))) = ∫ z, G z i * (φ z / (2 * Real.sqrt (F z + ε))) := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    by_cases hz : z ∈ tsupport φ
    · have hzK : z ∈ K := Metric.self_subset_cthickening _ hz
      simp only [g,indicator_of_mem hzK]
    · rw [image_eq_zero_of_notMem_tsupport hz]; simp
  rw [← e₁]
  refine tendsto_nhds_unique left (right.neg.congr' ?_)
  filter_upwards [hθt.eventually hrad] with n hn
  exact (step (θ n) hn).symm

/-- The chain rule for the square root. -/
theorem root_gradient (hu : Admissible u) (hGm : Measurable G) (hG : AngularGradient u G) (hl : LocallyIntegrableOn (rootOf u G) offAxis) :
    RootGradient u (rootOf u G) := by
  refine ⟨hl,fun φ hφ hc hs i => ?_⟩
  have hF : Integrable (binaryDensity u) := binary_integrable hu.2.2.1
  have hFm : Measurable (binaryDensity u) := binary_measurable hu.1
  have hF0 : ∀ z, 0 ≤ binaryDensity u z := binary_nonneg hu.2.1
  have hDc := rotationD_cont hφ i
  have hDs := rotationD_compact hc i
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hφ.continuous
  obtain ⟨C',hC'⟩ := hDs.exists_bound_of_continuous hDc
  have hRm : Measurable fun z => rootOf u G z i := (EuclideanSpace.proj i : Vel →L[ℝ] ℝ).continuous.measurable.comp (root_meas hu.1 hGm)
  have hGi : Measurable fun z => G z i := (EuclideanSpace.proj i : Vel →L[ℝ] ℝ).continuous.measurable.comp hGm
  have hRi : Integrable fun z => (tsupport φ).indicator (fun z => rootOf u G z i) z :=
    IntegrableOn.integrable_indicator ((EuclideanSpace.proj i : Vel →L[ℝ] ℝ).integrable_comp (hl.integrableOn_compact_subset hs hc.isCompact))
      (isClosed_tsupport φ).measurableSet
  have hr : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have root (z : Pair) : Tendsto (fun n => Real.sqrt (binaryDensity u z + radius n)) atTop (𝓝 (Real.sqrt (binaryDensity u z))) := by
    simpa using (hr.const_add (binaryDensity u z)).sqrt
  have left : Tendsto (fun n => ∫ z, G z i * (φ z / (2 * Real.sqrt (binaryDensity u z + radius n)))) atTop (𝓝 (∫ z, rootOf u G z i * φ z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => |(tsupport φ).indicator (fun z => rootOf u G z i) z| * C)
      (fun n => (hGi.mul (hφ.continuous.measurable.div ((hFm.add_const _).sqrt.const_mul 2))).aestronglyMeasurable) (hRi.abs.mul_const C)
      (fun n => ?_) ?_
    · filter_upwards [hG.2.1] with z hz
      by_cases hzs : z ∈ tsupport φ
      · rw [indicator_of_mem hzs]
        rcases (hF0 z).eq_or_lt with e|e
        · rw [hz e.symm]; simp; exact mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans (hC z))
        · have h₁ := Real.sqrt_pos.mpr e
          have h₂ := Real.sqrt_le_sqrt (show binaryDensity u z ≤ binaryDensity u z + radius n by linarith [radius_pos n])
          have h₃ : rootOf u G z i = (2 * Real.sqrt (binaryDensity u z))⁻¹ * G z i := rfl
          have h₅ : |φ z| ≤ C := hC z
          rw [h₃,Real.norm_eq_abs,abs_mul (G z i),abs_div,abs_mul _ (G z i),abs_of_pos (show 0 < 2 * Real.sqrt (binaryDensity u z + radius n) by linarith),
            abs_of_pos (show 0 < (2 * Real.sqrt (binaryDensity u z))⁻¹ by positivity),div_eq_mul_inv]
          have h₄ : (2 * Real.sqrt (binaryDensity u z + radius n))⁻¹ ≤ (2 * Real.sqrt (binaryDensity u z))⁻¹ := inv_anti₀ (by positivity) (by linarith)
          calc |G z i| * (|φ z| * (2 * Real.sqrt (binaryDensity u z + radius n))⁻¹) ≤ |G z i| * (C * (2 * Real.sqrt (binaryDensity u z))⁻¹) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul h₅ h₄ ?_ ((abs_nonneg _).trans h₅)) (abs_nonneg _)
                have := h₁.trans_le h₂; positivity
            _ = _ := by ring
      · rw [image_eq_zero_of_notMem_tsupport hzs,indicator_of_notMem hzs]; simp
    · filter_upwards [hG.2.1] with z hz
      rcases (hF0 z).eq_or_lt with e|e
      · have h₃ : rootOf u G z i = 0 := by unfold rootOf; rw [hz e.symm,smul_zero]; rfl
        rw [h₃,hz e.symm]; simp
      · have h₁ := Real.sqrt_pos.mpr e
        have h₂ := (tendsto_const_nhds (x := φ z)).div ((root z).const_mul 2) (show 2 * Real.sqrt (binaryDensity u z) ≠ 0 by positivity)
        have h₃ : rootOf u G z i * φ z = G z i * (φ z / (2 * Real.sqrt (binaryDensity u z))) := by
          change (2 * Real.sqrt (binaryDensity u z))⁻¹ * G z i * φ z = _
          rw [div_eq_mul_inv]; ring
        rw [h₃]
        exact h₂.const_mul _
  have right : Tendsto (fun n => ∫ z, Real.sqrt (binaryDensity u z + radius n) * rotationD φ z i) atTop
      (𝓝 (∫ z, Real.sqrt (binaryDensity u z) * rotationD φ z i)) := by
    have hb : Integrable fun z => (2 + binaryDensity u z) * |rotationD φ z i| := by
      have h₁ : Integrable fun z => binaryDensity u z * |rotationD φ z i| := bounded_pair hF hDc.measurable.abs fun z => by rw [abs_abs]; exact hC' z
      refine (((hDc.integrable_of_hasCompactSupport hDs).abs.const_mul 2).add h₁).congr (ae_of_all _ fun z => ?_)
      simp only [Pi.add_apply]; ring
    refine tendsto_integral_of_dominated_convergence _ (fun n => ((hFm.add_const _).sqrt.mul hDc.measurable).aestronglyMeasurable) hb
      (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => (root z).mul_const _)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h₁ : radius n ≤ 1 := by
      unfold radius
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have h₂ := hF0 z
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [radius_pos n]
  exact tendsto_nhds_unique left (right.neg.congr fun n => (root_step hu hGm hG hφ hc hs i (radius_pos n)).symm)

end Kinetic.Outside
end
