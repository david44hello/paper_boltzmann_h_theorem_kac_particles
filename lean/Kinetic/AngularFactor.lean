module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.DirectionMap
public import Kinetic.DissEnvelope

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


/-- Factor on the full angle interval, with a positive bounded multiplier everywhere. -/
structure AngleFactor (b : ℝ → ℝ) where
  base : ℝ → ℝ
  bound : ℝ
  factor : ℝ → ℝ
  good : BaseAngular base
  meas : Measurable factor
  one_le : 1 ≤ bound
  lower : ∀ θ, 1 ≤ bound * factor θ
  upper : ∀ θ, factor θ ≤ bound
  eqn : ∀ θ ∈ Ioo 0 Real.pi, base θ * factor θ = max 0 (b θ)

set_option maxHeartbeats 800000

theorem angle_factor {b : ℝ → ℝ} (hm : Measurable b) (hb : ComparableAngular b) :
    Nonempty (AngleFactor b) := by
  obtain ⟨β,B,hβ,hB,h⟩ := choose_base hb
  have hp := zero_lt_one.trans_le hB
  let P := {θ | θ ∈ Ioo (0:ℝ) Real.pi ∧ 0 < β θ}
  have hP : MeasurableSet P := measurableSet_Ioo.inter (measurableSet_lt measurable_const hβ.meas)
  let H (θ : ℝ) := if θ ∈ P then b θ / β θ else 1
  have hh : Measurable H := Measurable.ite hP (hm.div hβ.meas) measurable_const
  refine ⟨β,B,H,hβ,hh,hB,?_,?_,?_⟩
  · intro θ
    by_cases hθ : θ ∈ P
    · have hl := (div_le_iff₀ hp).mp (h _ hθ.1).1
      simp only [H,ite_eq_left hθ]
      rw [← mul_div_assoc,le_div_iff₀ hθ.2]
      linarith
    · simp [H,hθ,hB]
  · intro θ
    by_cases hθ : θ ∈ P
    · simp only [H,ite_eq_left hθ]
      exact (div_le_iff₀ hθ.2).mpr (h _ hθ.1).2
    · simp [H,hθ,hB]
  · intro θ hθ
    obtain ⟨hl,hu⟩ := h θ hθ
    have hn := (div_nonneg (hβ.nonneg θ) hp.le).trans hl
    rw [max_eq_right hn]
    rcases (hβ.nonneg θ).eq_or_lt with hz | hz
    · rw [← hz,mul_zero] at hu
      rw [← hz,zero_mul]
      exact le_antisymm hn hu
    · have hθ' : θ ∈ P := ⟨hθ,hz⟩
      simp only [H,ite_eq_left hθ']
      exact mul_div_cancel₀ _ hz.ne'

namespace AngleFactor
variable {b : ℝ → ℝ} (A : AngleFactor b)

def density := baseRate A.base

def adjusted (a : ℝ) (z : Collision) := ‖z.1.2‖^(-a) * A.factor (impact z)

def weight (a : ℝ) (r : Spin) (k : Vel) := A.adjusted a (spinCollision (r,(0,k)))

theorem density_meas : Measurable A.density := A.good.meas.comp impact_meas

theorem density_nonneg (z : Collision) : 0 ≤ A.density z := A.good.nonneg _

theorem adjusted_meas (a : ℝ) : Measurable (A.adjusted a) := by
  have hm : Measurable (fun z : Collision => ‖z.1.2‖^(-a)) := by fun_prop
  exact hm.mul (A.meas.comp impact_meas)

theorem weight_meas (a : ℝ) : Measurable (Function.uncurry (A.weight a)) := by
  have hm : Measurable (fun z : Spin × Vel => (z.1,((0:Vel),z.2))) := by fun_prop
  exact (A.adjusted_meas a).comp (spinCollision_meas.comp hm)

private theorem curried_meas {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {g : α → β → ℝ} (hg : Measurable (Function.uncurry g)) (x : α) :
    Measurable (g x) := hg.comp (measurable_const.prodMk measurable_id)

theorem weight_bounds (a : ℝ) (r : Spin) : PowerWeight a A.bound (A.weight a r) := by
  have hm : Measurable (A.weight a r) :=
    curried_meas (A.weight_meas a) r
  refine ⟨hm,A.one_le,?_,?_⟩
  · intro k hk
    let θ := impact (spinCollision (r,((0:Vel),k)))
    change ‖k‖ ^ (-a) ≤ A.bound * (‖k‖ ^ (-a) * A.factor θ)
    rw [mul_left_comm]
    exact le_mul_of_one_le_right (by positivity) (A.lower _)
  · intro k hk
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (A.upper _) (by positivity)

theorem product (a : ℝ) {z : Collision} (hz : impact z ∈ Ioo 0 Real.pi) :
    A.density z * A.adjusted a z = rateAt (power (-a) b) z := by
  change A.base (impact z) * (‖z.1.2‖^(-a) * A.factor (impact z)) = _
  rw [mul_left_comm,A.eqn _ hz]
  rfl

end AngleFactor

end Kinetic
end
