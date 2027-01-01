module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem const_space_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {g : X → ℝ} {T : ℝ} (ht : 0 < T)
    (hg : Integrable (fun z : ℝ × X => g z.2) ((volume.restrict (Ioc 0 T)).prod μ)) :
    Integrable g μ ∧ ∀ s t : ℝ,
    Integrable (fun z : ℝ × X => g z.2) ((volume.restrict (Ioc s t)).prod μ) := by
  haveI : NeZero (volume.restrict (Ioc 0 T)) := by
    refine ⟨fun hzero => ?_⟩
    have hpos : 0 < (volume.restrict (Ioc 0 T)) univ := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_pos.mpr ht
    rw [hzero] at hpos
    exact lt_irrefl (0 : ℝ≥0∞) hpos
  obtain ⟨_, hslice⟩ := hg.prod_right_ae.exists
  have hgi : Integrable g μ := hslice
  refine ⟨hgi, ?_⟩
  intro s t
  haveI : IsFiniteMeasure (volume.restrict (Ioc s t)) := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  first
  | apply hgi.comp_snd
  | have hone : Integrable (fun _ : ℝ => (1 : ℝ))
        (volume.restrict (Ioc s t)) := integrable_const _
    simpa only [one_mul] using hone.mul_prod hgi

theorem const_production {T : ℝ} {x : ℝ≥0∞} (ht : 0 < T)
    (h : total (fun _ => x) 0 T < ⊤) : ∀ S : ℝ, total (fun _ => x) 0 S < ⊤ := by
  have htotal (S : ℝ) : total (fun _ => x) 0 S = x * ENNReal.ofReal S := by
    rw [total, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  rw [htotal] at h
  have hx : x < ⊤ := by
    refine lt_top_iff_ne_top.mpr ?_
    intro htop
    rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr ht).ne'] at h
    exact lt_irrefl _ h
  intro S
  rw [htotal]
  exact ENNReal.mul_lt_top hx ENNReal.ofReal_lt_top

end Kinetic
end
