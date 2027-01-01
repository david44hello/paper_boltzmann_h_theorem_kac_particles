module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacCasesParts
public import Kinetic.KacCasesXu

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.Outside
open Unique Weak Graze Tail

variable {γ B : ℝ} {u φ : Density}

theorem tangent_size (i : Fin 3) (k : Vel) : ‖tangent i k‖ ≤ ‖k‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs,Fin.sum_univ_three]
  fin_cases i <;> simp [tangent] <;> nlinarith [sq_nonneg (k 0),sq_nonneg (k 1),sq_nonneg (k 2)]

/-- The generator for moderately soft potentials is dominated by the energy. -/
theorem landauMean_size (hl : -1 < γ) (hu : γ < 0) (hB : 0 ≤ B) (h₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ B)
    (h₂ : ∀ v, ‖fderiv ℝ (fderiv ℝ φ) v‖ ≤ B) (v w : Vel) : |landauMean γ φ v w| ≤ 4*B*(1+‖v-w‖^2) := by
  by_cases h : v - w = 0
  · have : landauMean γ φ v w = 0 := by
      unfold landauMean
      rw [h,norm_zero,Real.zero_rpow (by linarith : 2+γ ≠ 0)]
      simp
    rw [this,abs_zero]
    positivity
  have hk : 0 < ‖v-w‖ := norm_pos_iff.mpr h
  let k := v-w
  have e₁ (i : Fin 3) : |fderiv ℝ (fderiv ℝ φ) v (tangent i k) (tangent i k)| ≤ B*‖k‖^2 := by
    have a₁ := (fderiv ℝ (fderiv ℝ φ) v (tangent i k)).le_opNorm (tangent i k)
    have a₂ := (fderiv ℝ (fderiv ℝ φ) v).le_opNorm (tangent i k)
    have a₃ := tangent_size i k
    have a₄ : ‖fderiv ℝ (fderiv ℝ φ) v (tangent i k)‖ ≤ B*‖k‖ := a₂.trans (mul_le_mul (h₂ v) a₃ (norm_nonneg _) hB)
    rw [Real.norm_eq_abs] at a₁
    refine a₁.trans ((mul_le_mul a₄ a₃ (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring)))
  have e₂ : |fderiv ℝ φ v k| ≤ B*‖k‖ := by
    have := (fderiv ℝ φ v).le_opNorm k
    rw [Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_right (h₁ v) (norm_nonneg _))
  have hg : 0 ≤ ‖k‖^γ := Real.rpow_nonneg (norm_nonneg _) _
  rw [landauMean_form γ φ h,abs_mul,abs_of_nonneg hg]
  have e₃ : |(1/2:ℝ) * (∑ i, fderiv ℝ (fderiv ℝ φ) v (tangent i k) (tangent i k)) - 2 * fderiv ℝ φ v k| ≤ 3/2*(B*‖k‖^2) + 2*(B*‖k‖) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2),abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have := (Finset.abs_sum_le_sum_abs (fun i => fderiv ℝ (fderiv ℝ φ) v (tangent i k) (tangent i k)) Finset.univ).trans
      (Finset.sum_le_sum fun i _ => e₁ i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at this
    push_cast at this
    linarith
  refine (mul_le_mul_of_nonneg_left e₃ hg).trans ?_
  have p₁ : ‖k‖^γ * ‖k‖^2 ≤ 1+‖k‖^2 := by
    have : ‖k‖^γ * ‖k‖^2 = ‖k‖^(2+γ) := by rw [add_comm,Real.rpow_add hk,Real.rpow_two]
    rw [this]
    rcases le_total ‖k‖ 1 with h' | h'
    · exact (Real.rpow_le_one hk.le h' (by linarith)).trans (by linarith [sq_nonneg ‖k‖])
    · refine (Real.rpow_le_rpow_of_exponent_le h' (show 2+γ ≤ 2 by linarith)).trans ?_
      norm_num
  have p₂ : ‖k‖^γ * ‖k‖ ≤ 1+‖k‖^2 := by
    have : ‖k‖^γ * ‖k‖ = ‖k‖^(1+γ) := by rw [add_comm,Real.rpow_add hk,Real.rpow_one]
    rw [this]
    exact soft_weight hl hu k
  have q₁ := mul_le_mul_of_nonneg_left p₁ hB
  have q₂ := mul_le_mul_of_nonneg_left p₂ hB
  have q₃ : 0 ≤ B*(1+‖k‖^2) := by positivity
  change ‖k‖^γ*(3/2*(B*‖k‖^2) + 2*(B*‖k‖)) ≤ 4*B*(1+‖k‖^2)
  nlinarith

theorem landauMean_meas (γ : ℝ) (h : ContDiff ℝ 2 φ) : Measurable (fun x : Vel × Vel => landauMean γ φ x.1 x.2) := by
  have hd : Continuous (fderiv ℝ φ) := h.continuous_fderiv (by simp)
  have hd2 : Continuous (fderiv ℝ (fderiv ℝ φ)) := (h.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by simp)
  unfold landauMean
  refine ((Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_).const_mul _).add
    (Finset.measurable_sum _ fun a _ => ?_)
  · have m₁ : Measurable (fun x : Vel × Vel => fderiv ℝ (fderiv ℝ φ) x.1 (axisVec a) (axisVec b)) :=
      (((hd2.comp continuous_fst).clm_apply continuous_const).clm_apply continuous_const).measurable
    have m₂ : Measurable (fun x : Vel × Vel => ‖x.1-x.2‖^(2+γ)) := by fun_prop
    have m₃ : Measurable (fun x : Vel × Vel => (x.1-x.2) a * (x.1-x.2) b / ‖x.1-x.2‖^2) := by fun_prop
    exact (m₂.mul (measurable_const.sub m₃)).mul m₁
  · have m₁ : Measurable (fun x : Vel × Vel => fderiv ℝ φ x.1 (axisVec a)) :=
      ((hd.comp continuous_fst).clm_apply continuous_const).measurable
    have m₂ : Measurable (fun x : Vel × Vel => -2*‖x.1-x.2‖^γ*(x.1-x.2) a) := by fun_prop
    exact m₂.mul m₁

/-- The product of a state with itself, with the weight of the energy. -/
theorem square_int (ha : Admissible u) : Integrable (fun x : Vel × Vel => (1+‖x.1-x.2‖^2) * (u x.1 * u x.2)) := by
  have hi := (binary_integrable ha.2.2.1).add (binary_moment ha).1
  have := coordinate_volume.symm.integrable_comp_of_integrable hi
  refine this.congr (ae_of_all _ fun x => ?_)
  have e₁ : (1/2:ℝ) • (x.1+x.2) + (1/2:ℝ) • (x.1-x.2) = x.1 := by module
  have e₂ : (1/2:ℝ) • (x.1+x.2) - (1/2:ℝ) • (x.1-x.2) = x.2 := by module
  have e₃ : binaryDensity u (velocityEquiv.symm x) = u x.1 * u x.2 := congrArg₂ (· * ·) (congrArg u e₁) (congrArg u e₂)
  change binaryDensity u (velocityEquiv.symm x) + ‖(velocityEquiv.symm x).2‖^2 * binaryDensity u (velocityEquiv.symm x) = _
  rw [e₃]
  change u x.1 * u x.2 + ‖x.1-x.2‖^2 * (u x.1 * u x.2) = _
  ring

theorem square_le {M : ℝ} (ha : Admissible u) (hM : mass u + energy u ≤ M) :
    (∫ x : Vel × Vel, (1+‖x.1-x.2‖^2) * (u x.1 * u x.2)) ≤ 6*M^2 := by
  have ht := tame_trivial ha hM
  have e := binary_velocity (fun z : Pair => 1+‖z.2‖^2) u
  have e₁ : (∫ z : Pair, (1+‖(velocityEquiv.symm z).2‖^2) * (u z.1 * u z.2)) = ∫ x : Vel × Vel, (1+‖x.1-x.2‖^2) * (u x.1 * u x.2) := rfl
  rw [← e₁,← e]
  have i₁ := binary_integrable ha.2.2.1
  have i₂ := (binary_moment ha).1
  have e₂ : (∫ z : Pair, (1+‖z.2‖^2) * binaryDensity u z) = (∫ z, binaryDensity u z) + ∫ z : Pair, ‖z.2‖^2 * binaryDensity u z := by
    rw [← integral_add i₁ i₂]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  rw [e₂]
  linarith [mass_square ht,moment_le ht]

section bounded
variable (hl : -1 < γ) (hu : γ < 0) (hB : 0 ≤ B) (h : ContDiff ℝ 2 φ) (h₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ B)
  (h₂ : ∀ v, ‖fderiv ℝ (fderiv ℝ φ) v‖ ≤ B) (ha : Admissible u)
include hl hu hB h h₁ h₂ ha

theorem generator_le (x : Vel × Vel) : ‖landauMean γ φ x.1 x.2 * (u x.1 * u x.2)‖ ≤ 4*B*((1+‖x.1-x.2‖^2) * (u x.1 * u x.2)) := by
  have h0 : 0 ≤ u x.1 * u x.2 := mul_nonneg (ha.2.1 _) (ha.2.1 _)
  rw [norm_mul,Real.norm_of_nonneg h0,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (landauMean_size hl hu hB h₁ h₂ x.1 x.2) h0).trans (le_of_eq (by ring))

theorem generator_int : Integrable (fun x : Vel × Vel => landauMean γ φ x.1 x.2 * (u x.1 * u x.2)) :=
  ((square_int ha).const_mul (4*B)).mono' ((landauMean_meas γ h).mul ((ha.1.comp measurable_fst).mul (ha.1.comp measurable_snd))).aestronglyMeasurable
    (ae_of_all _ (generator_le hl hu hB h h₁ h₂ ha))

theorem generator_mean : (∫ v, ∫ w, landauMean γ φ v w ∂densityLaw u ∂densityLaw u) =
    ∫ x : Vel × Vel, landauMean γ φ x.1 x.2 * (u x.1 * u x.2) := by
  refine Eq.trans ?_ (integral_prod _ (generator_int hl hu hB h h₁ h₂ ha)).symm
  rw [Kac.densityLaw_integral ha.1 ha.2.1]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  rw [Kac.densityLaw_integral ha.1 ha.2.1,← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun w => by ring)

theorem generator_even : Integrable (fun z : Pair => evenMean γ φ z * binaryDensity u z) ∧
    (∫ z : Pair, evenMean γ φ z * binaryDensity u z) = ∫ x : Vel × Vel, landauMean γ φ x.1 x.2 * (u x.1 * u x.2) := by
  have hi := generator_int hl hu hB h h₁ h₂ ha
  have hs : Integrable (fun x : Vel × Vel => landauMean γ φ x.2 x.1 * (u x.1 * u x.2)) := by
    refine hi.swap.congr (ae_of_all _ fun x => ?_)
    simp only [Function.comp_apply,Prod.fst_swap,Prod.snd_swap]
    ring
  have hse : (∫ x : Vel × Vel, landauMean γ φ x.2 x.1 * (u x.1 * u x.2)) = ∫ x : Vel × Vel, landauMean γ φ x.1 x.2 * (u x.1 * u x.2) := by
    refine Eq.trans ?_ (integral_prod_swap (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel))
      fun x : Vel × Vel => landauMean γ φ x.1 x.2 * (u x.1 * u x.2))
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Prod.fst_swap,Prod.snd_swap]
    ring
  let S (x : Vel × Vel) : ℝ := (landauMean γ φ x.1 x.2 + landauMean γ φ x.2 x.1)/2 * (u x.1 * u x.2)
  have hS : Integrable S := by
    refine ((hi.add hs).div_const 2).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply,S]
    ring
  have hSe (z : Pair) : S (velocityEquiv z) = evenMean γ φ z * binaryDensity u z := rfl
  constructor
  · exact (coordinate_volume.integrable_comp_of_integrable hS).congr (ae_of_all _ hSe)
  · have e₁ : (∫ z : Pair, evenMean γ φ z * binaryDensity u z) = ∫ x, S x := coordinate_volume.integral_comp' S
    rw [e₁]
    have e₂ : (∫ x, S x) = ((∫ x : Vel × Vel, landauMean γ φ x.1 x.2 * (u x.1 * u x.2)) +
        ∫ x : Vel × Vel, landauMean γ φ x.2 x.1 * (u x.1 * u x.2))/2 := by
      rw [← integral_add hi hs,← integral_div]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [S]; ring)
    rw [e₂,hse]
    ring

end bounded

/-- One more integration by parts, allowed for `γ > -1`. -/
theorem pairing_parts (hl : -1 < γ) (hu : γ < 0) (hφ : Mild φ B) (h₂ : ∀ v, ‖fderiv ℝ (fderiv ℝ φ) v‖ ≤ B) (ha : Admissible u)
    (hD : productionL γ u < ⊤) : pairing γ .landau φ u = 2 * ∫ x : Vel × Vel, landauMean γ φ x.1 x.2 * (u x.1 * u x.2) := by
  have hl4 : -4 ≤ γ := by linarith
  have hs2 : ContDiff ℝ 2 φ := by exact_mod_cast contDiff_infty.mp hφ.smooth 2
  obtain ⟨hei,hee⟩ := generator_even hl hu hφ.nn hs2 hφ.der h₂ ha
  let I (z : Pair) : ℝ := inner ℝ ((-(‖z.2‖ ^ γ)) • selected u z) (testL φ z)
  have hpm : Measurable (fun z : Pair => ‖z.2‖ ^ γ) := by fun_prop
  have hIm : AEStronglyMeasurable I volume := ((hpm.neg.smul (selected_meas ha.1)).inner (Weak.testL_meas hφ.smooth)).aestronglyMeasurable
  have hI : Integrable I := (landau_majorant hl4 hu B ha hD hφ.nn).mono' hIm (ae_of_all _ (flux_le hφ γ u))
  have h₃ : Tendsto (fun M => 2 * ∫ z, ringCut M z * I z) atTop (𝓝 (2 * ∫ z, I z)) := by
    refine Tendsto.const_mul 2 (tendsto_integral_of_dominated_convergence (fun z => |I z|)
      (fun M => (ringCut_smooth M).continuous.aestronglyMeasurable.mul hIm) hI.abs (fun M => ae_of_all _ fun z => ?_)
      (pair_norm_pos.mono fun z hz => ?_))
    · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ringCut_range M z).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (ringCut_range M z).2
    · simpa using (ringCut_limit (norm_pos_iff.mp hz)).mul_const (I z)
  have h₄ : Tendsto (fun M => 2 * ∫ z, ringCut M z * (evenMean γ φ z * binaryDensity u z)) atTop
      (𝓝 (2 * ∫ z, evenMean γ φ z * binaryDensity u z)) := by
    refine Tendsto.const_mul 2 (tendsto_integral_of_dominated_convergence (fun z => |evenMean γ φ z * binaryDensity u z|)
      (fun M => (ringCut_smooth M).continuous.aestronglyMeasurable.mul hei.aestronglyMeasurable) hei.abs
      (fun M => ae_of_all _ fun z => ?_) (pair_norm_pos.mono fun z hz => ?_))
    · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ringCut_range M z).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (ringCut_range M z).2
    · simpa using (ringCut_limit (norm_pos_iff.mp hz)).mul_const (evenMean γ φ z * binaryDensity u z)
  have h₅ (M : ℕ) : 2 * (∫ z, ringCut M z * I z) = 2 * ∫ z, ringCut M z * (evenMean γ φ z * binaryDensity u z) := by
    obtain ⟨c₁,c₂⟩ := ringCut_compact M
    refine (cut_pairing hl4 hu hφ.smooth ha hD (ringCut_smooth M) c₁ c₂ (ringCut_range M)).trans ?_
    unfold ell
    rw [neg_mul_neg]
    congr 1
    refine integral_congr_ae (pair_norm_pos.mono fun z hz => ?_)
    simp only
    rw [div_cut hφ.smooth M (norm_pos_iff.mp hz)]
    ring
  have := tendsto_nhds_unique (h₃.congr h₅) h₄
  rw [hee] at this
  exact this

/-- The third bridge: an H-solution of the Landau equation, in the unit of time of the source, is a weak solution in its sense. -/
theorem landau_bridge (hl : -1 < γ) (hu : γ < 0) {g : Density} (hg : ProbState g) {f : Path} (hf : globalL γ g f) :
    LandauMeasureSolution γ fun t => densityLaw (f (t/2)) := by
  have hl4 : -4 ≤ γ := by linarith
  have hE (T : ℝ) (hT : 0 < T) := (hf.2 T hT).1
  have ha (t : ℝ) (ht : t ≥ 0) : Admissible (f t) := (hE (t+1) (by linarith)).2.2.1 t ⟨ht,by linarith⟩
  have hsame (t : ℝ) (ht : t ≥ 0) : SameMoments (f t) (f 0) :=
    conserves_admitted hl4 hu (by linarith : 0 < t+1) (K := .landau) trivial f (hf.2 _ (by linarith)) t ⟨ht,by linarith⟩
  have hm0 : mass (f 0) = 1 := (integral_congr_ae hf.1).trans hg.2.1
  have hm (t : ℝ) (ht : t ≥ 0) : mass (f t) = 1 := (hsame t ht).1.trans hm0
  have hhalf (t : ℝ) (ht : t ≥ 0) : t/2 ≥ 0 := by have : (0:ℝ) ≤ t := ht; positivity
  refine ⟨?_,fun T => ⟨energy (f 0),fun t ht => ?_⟩,?_⟩
  · have := flow_of_path (f := fun t => f (t/2)) ((hE 1 one_pos).2.1.comp ((measurable_fst.div_const 2).prodMk measurable_snd))
      (fun t ht => ha _ (hhalf t ht)) fun t ht => hm _ (hhalf t ht)
    exact this
  · obtain ⟨a₁,a₂,-⟩ := law_square (ha _ (hhalf t ht.1))
    exact ⟨a₁,by rw [a₂]; exact (hsame _ (hhalf t ht.1)).2.2.le⟩
  rintro φ ⟨hφ,C,hC⟩ t ht
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0).1
  rcases (show 0 ≤ t from ht).eq_or_lt with rfl | ht0
  · simp
  let τ := t/2
  have hτ : 0 < τ := by simp only [τ]; positivity
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hdφ : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hlip (v w : Vel) : ‖fderiv ℝ φ v - fderiv ℝ φ w‖ ≤ C * ‖v-w‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (s := univ)
      (fun x _ => (hdφ.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt) (fun x _ => (hC x).2.2)
      convex_univ (mem_univ _) (mem_univ _)
  let ψ (n : ℕ) : Density := mol n φ
  have hψ (n) := soften_twice n hφ1 hC0 (fun v => (hC v).1) (fun v => (hC v).2.1) hlip
  have hψ' (n) : fderiv ℝ (ψ n) = soften n (fderiv ℝ φ) := funext (hψ n).2.2
  have hψ'' (n) (v : Vel) : fderiv ℝ (fderiv ℝ (ψ n)) v = soften n (fderiv ℝ (fderiv ℝ φ)) v := by
    rw [hψ']
    exact (soften_deriv n hdφ (fun v => (hC v).2.1) (fun v => (hC v).2.2) v).fderiv
  have hψb (n v) : ‖fderiv ℝ (fderiv ℝ (ψ n)) v‖ ≤ C := by
    rw [hψ'']
    exact soften_bound n (fun v => (hC v).2.2) v
  have hψs (n) : ContDiff ℝ 2 (ψ n) := by exact_mod_cast contDiff_infty.mp (hψ n).1.smooth 2
  have hcd2 : Continuous (fderiv ℝ (fderiv ℝ φ)) := hdφ.continuous_fderiv (by simp)
  have hgen (v w : Vel) : Tendsto (fun n => landauMean γ (ψ n) v w) atTop (𝓝 (landauMean γ φ v w)) := by
    have l₁ : Tendsto (fun n => fderiv ℝ (ψ n) v) atTop (𝓝 (fderiv ℝ φ v)) := by
      simp only [hψ']
      exact soften_limit hdφ.continuous (fun v => (hC v).2.1) v
    have l₂ : Tendsto (fun n => fderiv ℝ (fderiv ℝ (ψ n)) v) atTop (𝓝 (fderiv ℝ (fderiv ℝ φ) v)) := by
      simp only [hψ'']
      exact soften_limit hcd2 (fun v => (hC v).2.2) v
    unfold landauMean
    refine (Tendsto.const_mul _ (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => Tendsto.const_mul _ ?_)).add
      (tendsto_finsetSum _ fun a _ => Tendsto.const_mul _ ?_)
    · have l₃ := ((ContinuousLinearMap.apply ℝ (Vel →L[ℝ] ℝ) (axisVec a)).continuous.tendsto _).comp l₂
      exact ((ContinuousLinearMap.apply ℝ ℝ (axisVec b)).continuous.tendsto _).comp l₃
    · exact ((ContinuousLinearMap.apply ℝ ℝ (axisVec a)).continuous.tendsto _).comp l₁
  have hsol := hf.2 τ hτ
  have hcourse := course_of_sol hl4 hu hτ (K := .landau) trivial hsol
  have hrun := hcourse.run
  have heq (n) := wide_mild (wide_landau hl4 hu) hcourse (hψ n).1 (hψ n).2.1 le_rfl hτ le_rfl
  obtain ⟨M,hM⟩ := (hE τ hτ).2.2.2
  let F (χ : Density) (s : ℝ) : ℝ := ∫ x : Vel × Vel, landauMean γ χ x.1 x.2 * (f s x.1 * f s x.2)
  have hbd (n) (s : ℝ) (hs : s ∈ Icc 0 τ) : |F (ψ n) s| ≤ 4*C*(6*M^2) := by
    have hadm := ha s hs.1
    refine (norm_integral_le_of_norm_le ((square_int hadm).const_mul (4*C)) (ae_of_all _
      (generator_le hl hu hC0 (hψs n) (hψ n).1.der (hψb n) hadm))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (square_le hadm (hM s hs)) (by positivity)
  have hlimF (s : ℝ) (hs : 0 ≤ s) : Tendsto (fun n => F (ψ n) s) atTop (𝓝 (F φ s)) :=
    tendsto_integral_of_dominated_convergence _ (fun n => (generator_int hl hu hC0 (hψs n) (hψ n).1.der (hψb n) (ha s hs)).aestronglyMeasurable)
      ((square_int (ha s hs)).const_mul (4*C)) (fun n => ae_of_all _ (generator_le hl hu hC0 (hψs n) (hψ n).1.der (hψb n) (ha s hs)))
      (ae_of_all _ fun x => (hgen x.1 x.2).mul_const _)
  have hae : ∀ᵐ s ∂volume.restrict (Ioc 0 τ), productionL γ (f s) < ⊤ := ae_lt_top' hrun.dmeas hrun.fin.ne
  have hpar (n) : ∀ᵐ s ∂volume.restrict (Ioc 0 τ), pairing γ .landau (ψ n) (f s) = 2 * F (ψ n) s := by
    filter_upwards [hae,ae_restrict_mem measurableSet_Ioc] with s hs hsm
    exact pairing_parts hl hu (hψ n).1 (hψb n) (ha s hsm.1.le) hs
  have hlimT : Tendsto (fun n => ∫ s in Ioc 0 τ, 2 * F (ψ n) s) atTop (𝓝 (∫ s in Ioc 0 τ, 2 * F φ s)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 2*(4*C*(6*M^2))) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
    · exact (heq n).1.aestronglyMeasurable.congr (hpar n)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hbd n s ⟨hs.1.le,hs.2⟩) (by norm_num)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (hlimF s hs.1.le).const_mul 2
  have hψl (v) : Tendsto (fun n => ψ n v) atTop (𝓝 (φ v)) := by
    simp only [ψ,soften_mol]
    exact soften_limit (g := φ) hφ.continuous (fun v => (hC v).1) v
  have hlimS (s : ℝ) (hs : 0 ≤ s) : Tendsto (fun n => ∫ v, ψ n v * f s v) atTop (𝓝 (∫ v, φ v * f s v)) := by
    have hadm := ha s hs
    refine tendsto_integral_of_dominated_convergence (fun v => C * f s v)
      (fun n => ((hψ n).1.smooth.continuous.measurable.mul hadm.1).aestronglyMeasurable)
      (hadm.2.2.1.const_mul C) (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => (hψl v).mul_const _)
    rw [norm_mul,Real.norm_of_nonneg (hadm.2.1 v)]
    exact mul_le_mul_of_nonneg_right ((hψ n).2.1 v) (hadm.2.1 v)
  have hfin : (∫ v, φ v * f τ v) - (∫ v, φ v * f 0 v) = ∫ s in Ioc 0 τ, 2 * F φ s := by
    refine tendsto_nhds_unique ((hlimS τ hτ.le).sub (hlimS 0 le_rfl)) (hlimT.congr fun n => ?_)
    rw [(heq n).2]
    exact (integral_congr_ae (hpar n)).symm
  -- the unit of time
  have hunit : (∫ s in Ioc 0 τ, 2 * F φ s) = ∫ s in Ioc 0 t, F φ (s/2) := by
    rw [← intervalIntegral.integral_of_le hτ.le,← intervalIntegral.integral_of_le ht0.le,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (F φ) (by norm_num : (2:ℝ) ≠ 0),zero_div,smul_eq_mul]
  have hmean : (∫ s in Ioc 0 t, F φ (s/2)) = ∫ s in Ioc 0 t, ∫ v, ∫ w, landauMean γ φ v w ∂densityLaw (f (s/2)) ∂densityLaw (f (s/2)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (generator_mean hl hu hC0 hφ (fun v => (hC v).2.1) (fun v => (hC v).2.2) (ha _ (hhalf s hs.1.le))).symm
  have e0 : f (0/2) = f 0 := by rw [zero_div]
  simp only
  rw [e0,Kac.densityLaw_integral (ha τ hτ.le).1 (ha τ hτ.le).2.1,Kac.densityLaw_integral (ha 0 le_rfl).1 (ha 0 le_rfl).2.1,
    ← hmean,← hunit]
  linarith

end Kinetic.Outside
end
