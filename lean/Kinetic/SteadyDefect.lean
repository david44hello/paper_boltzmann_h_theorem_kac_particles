module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SteadyActive
public import Kinetic.DissReal

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Rest

variable {γ : ℝ} {b : ℝ → ℝ} {f : Density}

theorem diss_zero {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : diss a x y = 0) : x = y := by
  by_contra hn
  have he : x ≠ 0 ∧ y ≠ 0 := by
    by_contra! hz
    have hz' : x = 0 ∨ y = 0 := by tauto
    simp [diss,ha.ne',hn,hz'] at hd
  have hx' := hx.lt_of_ne (Ne.symm he.1)
  have hy' := hy.lt_of_ne (Ne.symm he.2)
  have hnn := mul_nonneg ha.le (j_nonneg hx hy)
  have h₀ := le_antisymm (ENNReal.ofReal_eq_zero.mp
    (le_antisymm ((diss_dominates a x y).trans_eq hd) bot_le)) hnn
  have hl := (mul_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left ha.ne')).resolve_left
    (sub_ne_zero.mpr hn)
  rw [Real.log_div he.1 he.2,sub_eq_zero] at hl
  exact hn (Real.strictMonoOn_log.injOn hx' hy' hl)

theorem active_jump (hb : Angular b) (hf : Admissible f) (hd : productionB (power γ b) f = 0) :
    ∀ᵐ z ∂collisionLaw, (0 < b (impact z) ∨ 0 < b (Real.pi - impact z)) →
      incoming f z = outgoing f z := by
  let F := heat (power γ b) (fun _ => f) 0
  have hm : Measurable F :=
    input_slice (measurable_heat hb (show Measurable (Function.uncurry (fun _ : ℝ => f)) from
      hf.1.comp measurable_snd)) 0
  have h0 : (∫⁻ z, F z ∂collisionLaw) = 0 := by
    change (∫⁻ z, F z ∂collisionLaw) / 4 = 0 at hd
    rw [div_eq_mul_inv,mul_eq_zero] at hd
    exact hd.resolve_right (by norm_num)
  have hn : ∀ᵐ z ∂collisionLaw, 0 < b (impact z) → incoming f z = outgoing f z := by
    let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
    have hpos : ∀ᵐ z ∂collisionLaw, 0 < ‖z.1.2‖ := Measure.quasiMeasurePreserving_fst.ae pair_norm_pos
    filter_upwards [(lintegral_eq_zero_iff hm).mp h0,hpos] with z hz hk
    intro h
    have hp : 0 < rateAt (power γ b) z := mul_pos (Real.rpow_pos_of_pos hk _)
      (h.trans_le (le_max_right ..))
    exact diss_zero hp (mul_nonneg (hf.2.1 _) (hf.2.1 _)) (mul_nonneg (hf.2.1 _) (hf.2.1 _)) hz
  filter_upwards [hn,reverseOut_preserving.quasiMeasurePreserving.ae hn] with z h h'
  rw [impact_reverse,outgoing_reverse] at h'
  exact fun he => he.elim h h'

end Rest

end Kinetic
end
