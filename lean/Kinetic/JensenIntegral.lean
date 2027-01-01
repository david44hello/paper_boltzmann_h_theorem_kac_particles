module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TangentJ

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private lemma tangent_j_eq {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    (X - Y) * Real.log (X / Y) =
      (Real.log (X / Y) + 1 - Y / X) * X +
      (Real.log (Y / X) + 1 - X / Y) * Y := by
  rw [Real.log_div hX.ne' hY.ne', Real.log_div hY.ne' hX.ne']
  field_simp <;> ring

theorem jensen_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : α → ℝ} (hf : Integrable F μ) (hg : Integrable G μ)
    (hF : 0 < ∫ z, F z ∂μ) (hG : 0 < ∫ z, G z ∂μ)
    (hfg : ∀ᵐ z ∂μ, (0 < F z ∧ 0 < G z) ∨ (F z = 0 ∧ G z = 0))
    {d : α → ℝ} (hd : Integrable d μ)
    (he : ∀ᵐ z ∂μ, (F z - G z) * Real.log (F z / G z) ≤ d z) :
    ((∫ z, F z ∂μ) - ∫ z, G z ∂μ) * Real.log ((∫ z, F z ∂μ)/(∫ z, G z ∂μ)) ≤
      ∫ z, d z ∂μ := by
  let X := ∫ z, F z ∂μ
  let Y := ∫ z, G z ∂μ
  let A := Real.log (X / Y) + 1 - Y / X
  let B := Real.log (Y / X) + 1 - X / Y
  have hlin : Integrable (fun z => A * F z + B * G z) μ :=
    (hf.const_mul A).add (hg.const_mul B)
  calc
    _ = A * (∫ z, F z ∂μ) + B * (∫ z, G z ∂μ) :=
      tangent_j_eq hF hG
    _ = ∫ z, (A * F z + B * G z) ∂μ := by
      rw [integral_add (hf.const_mul A) (hg.const_mul B),
        integral_const_mul, integral_const_mul]
    _ ≤ ∫ z, d z ∂μ := by
      apply integral_mono_ae hlin hd
      filter_upwards [hfg, he] with z hz hdz
      refine le_trans ?_ hdz
      rcases hz with ⟨hfz, hgz⟩ | ⟨hfz, hgz⟩
      · exact tangent_j hF hG hfz hgz
      · simp [hfz, hgz]

end Kinetic
end
