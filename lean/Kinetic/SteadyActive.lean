module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.FoldCosts

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Rest

variable {b : ℝ → ℝ}

theorem positive_angle (hb : Angular b) (h : 0 < angularMoment b 2) :
    ∃ θ ∈ Ioo 0 Real.pi, 0 < b θ := by
  by_contra! hn
  apply h.ne'
  rw [angularMoment]
  refine (lintegral_congr_ae (g := fun _ => (0:ℝ≥0∞)) ?_).trans (by simp)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  simp [le_antisymm (hn θ hθ) (hb.2.1 θ hθ)]

theorem comparable_positive (hc : ComparableAngular b) {θ : ℝ}
    (ht : θ ∈ Ioo 0 Real.pi) (hp : 0 < b θ) :
    ∀ r ∈ Ioo 0 θ, 0 < b r := by
  obtain ⟨a,C,hC,hm,_,h⟩ := hc
  have hC' := zero_lt_one.trans_le hC
  have ha : 0 < a θ := pos_of_mul_pos_right (hp.trans_le (h θ ht).2.2) hC'.le
  intro r hr
  have hs : r ∈ Ioo 0 Real.pi := ⟨hr.1,hr.2.trans ht.2⟩
  exact (div_pos (ha.trans_le (hm hs ht hr.2.le)) hC').trans_le (h r hs).2.1

theorem near_positive (hb : Angular b) (h : 0 < angularMoment b 2) :
    ∃ θ > 0, ∀ r ∈ Ioo 0 θ, 0 < b r ∨ 0 < b (Real.pi-r) := by
  obtain ⟨θ,ht,hp⟩ := positive_angle hb h
  rcases hb.2.2 with hc|hc
  · exact ⟨θ,ht.1,fun _ hr => Or.inl (comparable_positive hc ht hp _ hr)⟩
  have he : ∃ s ∈ Ioo 0 Real.pi, 0 < folded b s := by
    have hk : Real.pi-θ ∈ Ioo 0 Real.pi :=
      ⟨by linarith [ht.2],by linarith [ht.1]⟩
    by_cases hu : θ ≤ Real.pi/2
    · exact ⟨θ,ht,by rw [folded,ite_eq_left hu]; exact add_pos_of_pos_of_nonneg hp (hb.2.1 _ hk)⟩
    · refine ⟨_,hk,?_⟩
      rw [folded,ite_eq_left (by linarith : Real.pi-θ ≤ Real.pi/2),sub_sub_cancel]
      exact add_pos_of_nonneg_of_pos (hb.2.1 _ hk) hp
  obtain ⟨s,hs,hf⟩ := he
  refine ⟨s,hs.1,?_⟩
  intro r hr
  have hp' := comparable_positive hc hs hf _ hr
  by_contra! hn
  apply hp'.not_ge
  unfold folded
  split
  · exact add_nonpos hn.1 hn.2
  · exact le_rfl

theorem near_drop (hb : Angular b) (h : 0 < angularMoment b 2) :
    ∃ ρ ∈ Ioo (0:ℝ) 1, ∀ k : Vel, k ≠ 0 → ∀ σ : Direction, goodAngle (angle k σ) →
      halfDrop (unitVel k) σ.val < ρ →
      0 < b (angle k σ) ∨ 0 < b (Real.pi-angle k σ) := by
  obtain ⟨θ,hθ,h⟩ := near_positive hb h
  have hc : Continuous deflectionAngle := by unfold deflectionAngle; fun_prop
  have hm : ∀ᶠ x in 𝓝[>] (0:ℝ), deflectionAngle x < θ :=
    hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa [deflectionAngle] using hθ))
  have ht : ∀ᶠ x in 𝓝[>] (0:ℝ), x < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)
  have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨ρ,hρ,hu,hl⟩ := (hp.and (ht.and hm)).exists
  refine ⟨ρ,⟨hρ,hu⟩,?_⟩
  intro k hk σ hσ hr
  refine h _ ⟨hσ.1.1,lt_of_le_of_lt ?_ hl⟩
  rw [← angle_unit hk,angle,unitVel_norm,div_one,deflectionAngle]
  unfold halfDrop at hr
  exact Real.arccos_le_arccos (by linarith)

end Rest

end Kinetic
end
