module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricLocal
public import Kinetic.MetricObservable

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ E T t : ℝ} {b : ℝ → ℝ} {φ : Density} {f : Path} {m : ℝ → ℝ}

theorem short_distance {B : Kernel} (ht : t ∈ Ioo 0 T)
    (hf : ∀ t ∈ Icc 0 T, InBall E (f t)) (ha : MetricAC B E T f) :
    Tendsto (fun s => distB B E (f s) (f t)) (𝓝[≠] t) (𝓝 0) := by
  obtain ⟨m,hc⟩ := ha
  have hT := ht.1.trans ht.2
  have hp := (primitive_ac hT hc.1).continuousOn
  rw [uIcc_of_le hT.le] at hp
  have hm := hp.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have h : ContinuousAt (fun s => ENNReal.ofReal (dist (primitive m s) (primitive m t))) t :=
    ENNReal.continuous_ofReal.continuousAt.comp (hm.dist continuousAt_const)
  have h' := h.tendsto.mono_left (nhdsWithin_le_nhds (s := {t}ᶜ))
  rw [_root_.dist_self,ENNReal.ofReal_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] with s hs
  exact dist_primitive hf hc hs (Ioo_subset_Icc_self ht)

theorem observable_speed (afp : Reshetnyak) (hl : -4 ≤ γ) (hu : γ < 0)
    (hb : Angular b) (hφ : IsTest φ) (ht : t ∈ Ioo 0 T)
    (hf : ∀ t ∈ Icc 0 T, InBall E (f t)) (ha : MetricAC (power γ b) E T f)
    (hv : Tendsto (fun s => distB (power γ b) E (f s) (f t) / ENNReal.ofReal |s-t|)
      (𝓝[≠] t) (𝓝 (ENNReal.ofReal (m t))))
    {d : ℝ} (hd : HasDerivAt (fun s => obs φ (f s)) d t) :
    ENNReal.ofReal |d| ≤ ENNReal.ofReal (m t) * dualSize γ b φ (f t) := by
  have ht' := hf t (Ioo_subset_Icc_self ht)
  obtain ⟨K,_,hK,hk⟩ := bounded_dualSize hl hu hb E hφ
  have hlt := (hk _ ht').trans_lt hK
  haveI := nhdsGT_neBot_of_exists_gt ⟨_,hlt⟩
  have hq : Tendsto (fun C => ENNReal.ofReal (m t) * C)
      (𝓝[>] (dualSize γ b φ (f t))) (𝓝 (ENNReal.ofReal (m t) * dualSize γ b φ (f t))) :=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousWithinAt
  apply ge_of_tendsto hq
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)] with C hC hc
  obtain ⟨δ,hδ,h⟩ := variation_local afp hl hu hb hφ ht' hC hc
  refine le_of_tendsto_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp
    hd.tendsto_slope.abs) (ENNReal.Tendsto.mul_const hv (Or.inr (ne_of_lt hc))) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
    (short_distance ht hf ha).eventually (gt_mem_nhds hδ)] with s hs hs' hh
  have hb' := h _ hh
  rw [obs_variation hφ ht'.1 (hf s hs').1,Real.dist_eq] at hb'
  simp only [Function.comp_apply,slope_def_field,abs_div,
    ENNReal.ofReal_div_of_pos (abs_pos.mpr (sub_ne_zero.mpr (show s ≠ t from hs)))]
  refine (ENNReal.div_le_div_right hb' _).trans_eq ?_
  simp only [div_eq_mul_inv,mul_right_comm]

theorem obs_rate (afp : Reshetnyak) (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b)
    (ht : 0 < T) (hφ : IsTest φ) (hf : ∀ t ∈ Icc 0 T, InBall E (f t))
    (ha : MetricAC (power γ b) E T f) (hv : IsSpeed (power γ b) E T f (fun t => ENNReal.ofReal (m t))) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), DifferentiableAt ℝ (fun s => obs φ (f s)) t ∧
      ENNReal.ofReal |deriv (fun s => obs φ (f s)) t| ≤
        ENNReal.ofReal (m t) * dualSize γ b φ (f t) := by
  have hd := (obs_ac hl hu hb ht hφ hf ha).ae_differentiableAt
  rw [uIcc_of_le ht.le] at hd
  have ht' : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Ioo 0 T := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ht',ae_restrict_of_ae hd,hv.2] with t ht h hd'
  have hh := h (Ioo_subset_Icc_self ht)
  exact ⟨hh,observable_speed afp hl hu hb hφ ht hf ha hd' hh.hasDerivAt⟩

end Transport

end Kinetic
end
