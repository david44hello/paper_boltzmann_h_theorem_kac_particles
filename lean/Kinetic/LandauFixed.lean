module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauTime

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


section
variable {a δ T s t : ℝ} {f : Path} {V : CurrentL}

theorem landau_eta_time (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) (hd' : δ ≤ 1)
    (h : CurveL (-a) f V T) (hs : 0 ≤ s) (ht : t ≤ T) (i : Fin 3) :
    Tendsto (fun n => ∫ τ in Ioc s t, landauEta δ (reciprocalWidth n) i
      (f τ) heavyTail (axisComponent V i τ)) atTop
      (𝓝 (∫ τ in Ioc s t, landauFixed δ i (f τ) (axisComponent V i τ))) := by
  obtain ⟨M,hM⟩ := h.1.2.2.2
  let C := actionConstant 1 * motionFactor a 1 δ (M+(mass heavyTail + energy heavyTail))
  have hC : 0 ≤ C := mul_nonneg (actionConstant_nonneg _) (motionFactor_nonneg le_rfl hd)
  have hc : (∫⁻ τ in Ioc s t, crossRoot (curveCostL (-a) f V τ) 1) < ⊤ := by
    simp only [crossRoot,mul_one]
    exact (lintegral_mono_set (Ioc_subset_Ioc hs ht)).trans_lt h.2.2.1
  refine scalar_time_limit (measurable_curveCostL h.1.2.1 h.2.1 (-a)) measurable_const hc hC
    (fun n => time_eta_measurable h.1.2.1 h.2.1 heavyTail_admissible.1 δ (reciprocalWidth n) i) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc hs ht) (finite_curveCostL h)] with τ hτ hA
  have he : τ ∈ Icc 0 T := ⟨hs.trans hτ.1.le,hτ.2.trans ht⟩
  have hf := h.1.2.2.1 τ he
  have hU : Measurable (axisComponent V i τ) := component_measurable (vector_slice h.2.1 τ) i
  have hb := component_action_le hf a (V τ) i
  have hres := landau_eta_result ha hu hd hd' hf heavyTail_admissible (hM τ he)
    (smooth_floor_pos hd) hU (hb.trans_lt hA) i reciprocalWidth_pos reciprocalWidth_le reciprocalWidth_limit
  refine ⟨fun n => ?_,hres.2⟩
  rw [ENNReal.toReal_one,mul_one]
  exact (hres.1 n).trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hA.ne hb) hC)

def LandauDual (δ : ℝ) (f : Path) (V : CurrentL) (T : ℝ) :=
  ∀ η, 0 < η → η ≤ 1 → ∀ i : Fin 3, ∀ᵐ τ ∂volume.restrict (Ioc 0 T),
    pairAdjoint δ (logProfile f δ η τ) (axisComponent V i τ) i =
      landauEta δ η i (f τ) heavyTail (axisComponent V i τ)

def LandauFixedIdentity (δ : ℝ) (f : Path) (V : CurrentL) (T : ℝ) :=
  ∀ s t, 0 ≤ s → s < t → t ≤ T →
    entropy (smooth δ (f t)) - entropy (smooth δ (f s)) =
    2 * ∑ i : Fin 3, ∫ τ in Ioc s t, landauFixed δ i (f τ) (axisComponent V i τ)

theorem landau_fixed_of_dual (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) (hd' : δ ≤ 1)
    (h : CurveL (-a) f V T) (hh : LandauDual δ f V T) : LandauFixedIdentity δ f V T := by
  intro s t hs hst ht
  have h₁ := regEntropy_tendsto hd hd' (h.1.2.2.1 t ⟨hs.trans hst.le,ht⟩) heavyTail_admissible
  have h₂ := regEntropy_tendsto hd hd' (h.1.2.2.1 s ⟨hs,hst.le.trans ht⟩) heavyTail_admissible
  have hl := tendsto_finsetSum Finset.univ (fun (i : Fin 3) _ =>
    landau_eta_time ha hu hd hd' h hs ht i)
  rw [landau_mass_fixed ha hu h hs hst ht] at h₁
  have he := h₁.sub h₂
  rw [sub_sub_sub_cancel_right] at he
  refine tendsto_nhds_unique (he.congr' ?_) (hl.const_mul 2)
  filter_upwards with n
  rw [landau_regularized_work ha hu h hs hst ht hd hd' (reciprocalWidth_pos n)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht)
    (hh _ (reciprocalWidth_pos n) (reciprocalWidth_le n) i))
end

end Kinetic
end
