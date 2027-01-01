module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricDual

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

theorem unitVel_cont {k : Vel} (hk : k ≠ 0) : ContinuousAt unitVel k := by
  have he : unitVel =ᶠ[𝓝 k] fun u => ‖u‖⁻¹ • u := by
    filter_upwards [eventually_ne_nhds hk] with u hu
    rw [unitVel,ite_eq_right hu]
  exact ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hk)).smul
    continuousAt_id).congr he.symm

theorem reverse_cont {z : Collision} (hz : z.1.2 ≠ 0) :
    ContinuousAt reverseCollision z := by
  refine ContinuousAt.prodMk (by fun_prop) ?_
  apply tendsto_subtype_rng.mpr
  exact ((unitVel_cont hz).comp (f := fun z : Collision => z.1.2) (continuous_snd.comp continuous_fst).continuousAt)

def align (k l : Vel) := axialTurn (unitVel k + unitVel l)

theorem align_axis (k l : Vel) : align k l (unitVel k) = unitVel l := by
  have he := Submodule.reflection_sub (v := unitVel k) (w := -unitVel l)
    (by rw [norm_neg,unitVel_norm,unitVel_norm])
  rw [sub_neg_eq_add,Submodule.reflection_orthogonal_apply,neg_inj] at he
  exact he

theorem align_angle {k l : Vel} (hk : k ≠ 0) (hl : l ≠ 0) (σ : Direction) :
    angle l (dirMap (align k l) σ) = angle k σ := by
  rw [← angle_unit hk σ,← angle_unit hl,angle,angle,unitVel_norm,unitVel_norm,
    ← align_axis k l]
  exact congrArg (fun a : ℝ => Real.arccos (a/1)) ((align k l).inner_map_map _ σ.val)

theorem axial_cont {k : Vel} (hk : k ≠ 0) (x : Vel) :
    ContinuousAt (fun u => axialTurn u x) k := by
  simp only [axialTurn,Submodule.reflection_singleton_apply,RCLike.ofReal_real_eq_id,id_eq,
    two_smul ℕ]
  have hh : ContinuousAt (fun u : Vel => inner ℝ u x / ‖u‖^2) k :=
    (continuous_id.inner continuous_const).continuousAt.div
      (continuous_id.norm.pow 2).continuousAt (pow_ne_zero _ (norm_ne_zero_iff.mpr hk))
  exact ((hh.smul continuousAt_id).add (hh.smul continuousAt_id)).sub continuousAt_const

theorem align_cont {k : Vel} (hk : k ≠ 0) (σ : Direction) :
    ContinuousAt (fun l => dirMap (align k l) σ) k := by
  have he : unitVel k + unitVel k ≠ 0 := by
    rw [← two_smul ℝ]
    exact smul_ne_zero two_ne_zero (norm_ne_zero_iff.mp ((unitVel_norm k).trans_ne one_ne_zero))
  apply tendsto_subtype_rng.mpr
  exact ((axial_cont he σ.val).comp (f := fun l => unitVel k + unitVel l) (continuousAt_const.add (unitVel_cont hk)))

theorem jump_cont {φ : Density} (hφ : IsTest φ) : Continuous (jump φ) := by
  have hc := hφ.1.continuous
  unfold jump pairTest
  exact ((hc.comp (by fun_prop)).add (hc.comp (by fun_prop))).sub
    ((hc.comp (by fun_prop)).add (hc.comp (by fun_prop)))

end Transport

end Kinetic
end
