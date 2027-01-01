module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricSpeed

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {B : Kernel} {E T : ℝ} {m : ℝ → ℝ} {f : Path}

def primitive (m : ℝ → ℝ) (t : ℝ) := ∫ v in (0:ℝ)..t, m v

theorem primitive_ac (ht : 0 < T) (hi : IntegrableOn m (Icc 0 T)) :
    AbsolutelyContinuousOnInterval (primitive m) 0 T := by
  have hm := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
    (hi.mono_set Ioc_subset_Icc_self)
  exact hm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc

theorem primitive_sub (hi : IntegrableOn m (Icc 0 T)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    primitive m t - primitive m s = ∫ v in Ioc s t, m v := by
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr
    (hi.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl (hst.trans ht))))
  have h₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
    (hi.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs ht)))
  rw [primitive,primitive,← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    add_sub_cancel_left,intervalIntegral.integral_of_le hst]

theorem dist_primitive (hf : ∀ t ∈ Icc 0 T, InBall E (f t))
    (hc : Controls T (fun s t => distB B E (f s) (f t)) m)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    distB B E (f s) (f t) ≤ ENNReal.ofReal (dist (primitive m s) (primitive m t)) := by
  have h (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ T) :
      distB B E (f u) (f v) ≤ ENNReal.ofReal (dist (primitive m u) (primitive m v)) := by
    rw [dist_comm,Real.dist_eq,primitive_sub hc.1 hu huv.le hv]
    exact (hc.2.2 u v hu huv hv).trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
  rcases lt_trichotomy s t with hst|rfl|hst
  · exact h s t hs.1 hst ht.2
  · rw [dist_self B (hf s hs)]
    exact bot_le
  · rw [dist_symm B E,dist_comm]
    exact h t s ht.1 hst hs.2

theorem dist_cont {ι : Type*} {l : Filter ι} {u : ι → ℝ} {t : ℝ}
    (hf : ∀ t ∈ Icc 0 T, InBall E (f t)) (ha : MetricAC B E T f)
    (hT : 0 < T) (ht : t ∈ Icc 0 T) (hi : ∀ i, u i ∈ Icc 0 T)
    (hu : Tendsto u l (𝓝 t)) :
    Tendsto (fun i => distB B E (f (u i)) (f t)) l (𝓝 0) := by
  obtain ⟨m,hc⟩ := ha
  have hm := (primitive_ac hT hc.1).continuousOn
  rw [uIcc_of_le hT.le] at hm
  have h := (hm t ht).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hu,Eventually.of_forall hi⟩)
  have he := (ENNReal.continuous_ofReal.tendsto _).comp (h.dist (tendsto_const_nhds (x := primitive m t)))
  rw [_root_.dist_self,ENNReal.ofReal_zero] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => bot_le) (fun i => dist_primitive hf hc (hi i) ht)

end Transport

end Kinetic
end
