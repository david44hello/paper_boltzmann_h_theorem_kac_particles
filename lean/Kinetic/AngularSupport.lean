module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

open scoped ContDiff
set_option maxHeartbeats 800000 in
theorem rotationD_cont {φ : Pair → ℝ} (hd : ContDiff ℝ ∞ φ) (i : Fin 3) :
    Continuous (fun z => rotationD φ z i) := by
  have ht : Continuous (tangent i) := by
    let L : Vel →ₗ[ℝ] Vel :=
      { toFun := tangent i
        map_add' := by
          intro x y
          ext j
          fin_cases i <;> fin_cases j <;> simp [tangent] <;> ring
        map_smul' := by
          intro c x
          ext j
          fin_cases i <;> fin_cases j <;> simp [tangent] <;> ring }
    exact L.continuous_of_finiteDimensional
  exact (hd.continuous_fderiv (by simp)).clm_apply (continuous_const.prodMk (ht.comp continuous_snd))

theorem rotationD_support {φ : Pair → ℝ} {z : Pair} (hz : z ∉ tsupport φ) (i : Fin 3) :
    rotationD φ z i = 0 := by
  have h0 : φ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    refine Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hz) ?_
    intro y hy
    by_contra hne
    exact hy (subset_tsupport φ hne)
  have hf0 : fderiv ℝ φ z = 0 := by
    rw [h0.fderiv_eq]
    simp
  change fderiv ℝ φ z (0, tangent i z.2) = 0
  rw [hf0]
  simp

end Kinetic
end
