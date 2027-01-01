module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauBudgetLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def signedWorkL (f : Path) (V G : CurrentL) (p : ℝ × Pair) : ℝ :=
  inner ℝ (V p.1 p.2) (G p.1 p.2) / binaryDensity (f p.1) p.2

theorem signedWorkL_sum (f : Path) (V G : CurrentL) :
    signedWorkL f V G = fun p => ∑ i, timeComponentWork f V G i p := by
  funext p
  simp only [signedWorkL,inner_sum,Finset.sum_div,timeComponentWork,componentWork,scalarWork,
    mul_div_assoc]

theorem signedWorkL_neg (f : Path) (V G : CurrentL) (p : ℝ × Pair) :
    signedWorkL f (-V) G p = -signedWorkL f V G p := by
  simp only [signedWorkL, Pi.neg_apply,inner_neg_left,neg_div]

theorem workL_as_prod {f : Path} {V G : CurrentL}
    (hf : Measurable (Function.uncurry f)) (hv : Measurable (Function.uncurry V))
    (hg : Measurable (Function.uncurry G)) (s t : ℝ) :
    workL f V G s t = 2 * ∫⁻ p, ENNReal.ofReal (signedWorkL f V G p)
      ∂(volume.restrict (Ioc s t)).prod volume := by
  have hi : Continuous (fun p : Vel × Vel => inner ℝ p.1 p.2) :=
    continuous_fst.inner continuous_snd
  have hm : Measurable (signedWorkL f V G) :=
    (hi.measurable.comp (hv.prodMk hg)).div (binary_family hf)
  rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable,
    ← lintegral_const_mul _ hm.ennreal_ofReal.lintegral_prod_right']
  rfl

theorem workL_selected {γ T s t : ℝ} {f : Path} {V G : CurrentL}
    (h : CurveL γ f V T) (hg : DerivativeOnActive γ f V G T)
    (hs : 0 ≤ s) (ht : t ≤ T) :
    workL f V G s t = workL f V (selectedPath f) s t ∧
    workL f (-V) G s t = workL f (-V) (selectedPath f) s t := by
  have he : ∀ᵐ τ ∂volume.restrict (Ioc s t), ∀ᵐ z : Pair,
      V τ z = 0 ∨ G τ z = selectedPath f τ z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht) hg] with τ hτ hgrad
    by_cases hz : actionL γ (f τ) (V τ) = 0
    · have hf := h.1.2.2.1 τ ⟨hs.trans hτ.1.le,hτ.2.trans ht⟩
      exact ((actionL_zero hf (vector_slice h.2.1 τ) γ).mp hz).mono fun _ h' => .inl h'
    exact (selected_ae (hgrad hz)).symm.mono fun _ h' => .inr h'
  constructor <;> apply lintegral_congr_ae <;> filter_upwards [he] with τ hτ <;>
    congr 1 <;> apply lintegral_congr_ae <;> filter_upwards [hτ] with z hz <;>
    rcases hz with hzero | heq <;> simp [*]

theorem workL_signed_integral {s t : ℝ} {f : Path} {V G : CurrentL}
    (hf : Measurable (Function.uncurry f)) (hv : Measurable (Function.uncurry V))
    (hg : Measurable (Function.uncurry G))
    (hi : ∀ i, Integrable (timeComponentWork f V G i)
      ((volume.restrict (Ioc s t)).prod volume)) :
    workL f V G s t < ⊤ ∧ workL f (-V) G s t < ⊤ ∧
    2 * (∑ i, ∫ p, timeComponentWork f V G i p ∂(volume.restrict (Ioc s t)).prod volume) =
      (workL f V G s t).toReal - (workL f (-V) G s t).toReal := by
  let μ := (volume.restrict (Ioc s t)).prod (volume : Measure Pair)
  have hw : Integrable (signedWorkL f V G) μ := by
    rw [signedWorkL_sum]
    exact integrable_finsetSum _ fun i _ => hi i
  have fin {g : ℝ × Pair → ℝ} (h : Integrable g μ) :
      2 * (∫⁻ p, ENNReal.ofReal (g p) ∂μ) < ⊤ := by
    refine ENNReal.mul_lt_top (by simp) (lt_of_le_of_lt (lintegral_mono ?_)
      ((hasFiniteIntegral_iff_norm _).mp h.2))
    intro p
    exact ENNReal.ofReal_le_ofReal (le_abs_self (g p) |>.trans_eq (Real.norm_eq_abs _).symm)
  rw [workL_as_prod hf hv hg,workL_as_prod (V := -V) hf hv.neg hg]
  simp_rw [signedWorkL_neg]
  refine ⟨fin hw,fin hw.neg,?_⟩
  have he := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hw
  rw [← integral_finsetSum _ (fun i _ => hi i),← signedWorkL_sum,he,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofNat,mul_sub]

end Kinetic
end
