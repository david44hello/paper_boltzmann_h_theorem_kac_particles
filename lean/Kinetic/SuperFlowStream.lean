module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SuperFlowField
public import Kinetic.SuperLimitBase

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Super.Flow

variable {T : ℝ} {ν : ℝ → ProbabilityMeasure (ℕ → ℝ)} {c : ℝ → (ℕ → ℝ) → ℕ → ℝ} {t : ℝ}

/-! ### A solution of the continuity equation as a field for all times -/

/-- The laws, constant outside of the interval. -/
def clock (T : ℝ) (ν : ℝ → ProbabilityMeasure (ℕ → ℝ)) (t : ℝ) : ProbabilityMeasure (ℕ → ℝ) := ν (max 0 (min t T))

theorem clock_cont (h : Stream T ν c) : Continuous (clock T ν) := h.cont'

def clockKernel (h : Stream T ν c) : ProbabilityTheory.Kernel ℝ (ℕ → ℝ) :=
  ⟨fun t => (clock T ν t : Measure (ℕ → ℝ)),Kac.laws_measurable (clock_cont h)⟩

theorem clockKernel_apply (h : Stream T ν c) (t : ℝ) : clockKernel h t = (ν (hold T t) : Measure (ℕ → ℝ)) := rfl

instance (h : Stream T ν c) : ProbabilityTheory.IsMarkovKernel (clockKernel h) := ⟨fun t => by rw [clockKernel_apply]; infer_instance⟩

theorem clockKernel_eq (h : Stream T ν c) {t : ℝ} (ht : t ∈ Icc 0 T) : clockKernel h t = (ν t : Measure (ℕ → ℝ)) := by
  rw [clockKernel_apply,hold_same ht]

/-- The first coordinates of the velocity, zero outside of the interval. -/
def wind (T : ℝ) (c : ℝ → (ℕ → ℝ) → ℕ → ℝ) (m : ℕ) (p : ℝ × (ℕ → ℝ)) : Fin m → ℝ :=
  open Classical in if p.1 ∈ Ioc 0 T then fun i => c p.1 p.2 i else 0

theorem wind_in {m : ℕ} {τ : ℝ} (h : τ ∈ Ioc 0 T) (x : ℕ → ℝ) : wind T c m (τ,x) = fun i : Fin m => c τ x i := if_pos h
theorem wind_out {m : ℕ} {τ : ℝ} (h : τ ∉ Ioc 0 T) (x : ℕ → ℝ) : wind T c m (τ,x) = 0 := if_neg h

theorem field_of_stream (h : Stream T ν c) (m : ℕ) : Field (clockKernel h) (first m) (wind T c m) := by
  refine ⟨inferInstance,(first_cont m).measurable,?_,?_,fun ψ hψ hb s t hs hst => ?_⟩
  · have h₁ : Measurable (fun p : ℝ × (ℕ → ℝ) => fun i : Fin m => c p.1 p.2 i) := measurable_pi_iff.mpr fun i => h.comp_meas i
    exact Measurable.ite (measurable_fst measurableSet_Ioc) h₁ measurable_const
  · have e : (fun σ => ∫⁻ x, ENNReal.ofReal ‖wind T c m (σ,x)‖ ∂clockKernel h σ) =
        (Ioc 0 T).indicator (fun σ => ∫⁻ x, ENNReal.ofReal ‖fun i : Fin m => c σ x i‖ ∂(ν σ : Measure (ℕ → ℝ))) := by
      funext σ
      by_cases hσ : σ ∈ Ioc 0 T
      · rw [indicator_of_mem hσ,clockKernel_eq h ⟨hσ.1.le,hσ.2⟩]
        simp only [wind_in hσ]
      · rw [indicator_of_notMem hσ]
        simp [wind_out hσ]
    rw [e,lintegral_indicator measurableSet_Ioc]
    have hm (i : Fin m) (σ : ℝ) : Measurable (fun x => ENNReal.ofReal |c σ x i|) :=
      ((h.comp_meas i).comp measurable_prodMk_left).abs.ennreal_ofReal
    have hle : ∀ σ ∈ Ioc 0 T, (∫⁻ x, ENNReal.ofReal ‖fun i : Fin m => c σ x i‖ ∂(ν σ : Measure (ℕ → ℝ))) ≤
        ∑ i : Fin m, ∫⁻ x, ENNReal.ofReal |c σ x i| ∂(clockKernel h σ) := by
      intro σ hσ
      rw [clockKernel_eq h ⟨hσ.1.le,hσ.2⟩,← lintegral_finsetSum _ fun i _ => hm i σ]
      refine lintegral_mono fun x => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
      refine ENNReal.ofReal_le_ofReal ((pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr fun i => ?_)
      exact Finset.single_le_sum (f := fun i : Fin m => |c σ x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    refine (setLIntegral_mono' measurableSet_Ioc hle).trans_lt ?_
    have hk (i : Fin m) : Measurable (fun σ => ∫⁻ x, ENNReal.ofReal |c σ x i| ∂(clockKernel h σ)) :=
      Measurable.lintegral_kernel_prod_right' (κ := clockKernel h) (h.comp_meas i).abs.ennreal_ofReal
    rw [lintegral_finsetSum _ fun i _ => hk i]
    refine ENNReal.sum_lt_top.mpr fun i _ => ?_
    refine lt_of_le_of_lt (le_of_eq (setLIntegral_congr_fun measurableSet_Ioc fun σ hσ => ?_)) (h.fin i)
    simp only [clockKernel_eq h ⟨hσ.1.le,hσ.2⟩]
  · have hT := h.pos
    have hs' := hold_mem hT.le s
    have ht' := hold_mem hT.le t
    have h₁ := h.eq m ψ hψ hb (hold T s) (hold T t) hs'.1 (hold_mono T hst) ht'.2
    rw [clockKernel_apply,clockKernel_apply]
    refine (show _ = _ from h₁).trans ?_
    have hsub : Ioc (hold T s) (hold T t) ⊆ Ioc s t := by
      intro τ hτ
      have a₁ : τ ≤ T := hτ.2.trans ht'.2
      have a₂ : 0 ≤ t := hs.trans hst
      have e₁ : hold T s = min s T := max_eq_right (le_min hs hT.le)
      have e₂ : hold T t = min t T := max_eq_right (le_min a₂ hT.le)
      rw [e₁,e₂] at hτ
      refine ⟨?_,hτ.2.trans (min_le_left _ _)⟩
      rcases le_total s T with hsT | hsT
      · rw [min_eq_left hsT] at hτ; exact hτ.1
      · rw [min_eq_right hsT] at hτ; exact absurd hτ.1 (not_lt.mpr a₁)
    have hzero : ∀ τ ∈ Ioc s t \ Ioc (hold T s) (hold T t), (∫ x, fderiv ℝ ψ (first m x) (wind T c m (τ,x)) ∂clockKernel h τ) = 0 := by
      rintro τ ⟨hτ,hno⟩
      have hout : τ ∉ Ioc 0 T := fun hin => hno ⟨?_,?_⟩
      · simp [wind_out hout]
      · exact (max_lt hin.1 ((min_le_left _ _).trans_lt hτ.1))
      · exact (le_min hτ.2 hin.2).trans (le_max_right _ _)
    refine Eq.trans ?_ (setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc hsub hzero).symm
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
    have hin : τ ∈ Ioc 0 T := ⟨hs'.1.trans_lt hτ.1,hτ.2.trans ht'.2⟩
    simp only [clockKernel_eq h ⟨hin.1.le,hin.2⟩,wind_in hin]
    rfl

end Kinetic.Super.Flow
end
