module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau
public import Kinetic.Moll

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

open scoped ContDiff

set_option maxHeartbeats 800000 in
private lemma continuous_tangent (i : Fin 3) : Continuous (tangent i) := by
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

theorem rotation_joint_continuous (n : ℕ) (i : Fin 3) :
    Continuous (fun p : Pair × Pair => rotationD (moll n p.1) p.2 i) := by
  let g : Pair → ℝ := (bumpAt n).normed volume
  have hg : ContDiff ℝ ∞ g := by
    unfold g
    apply ContDiffBump.contDiff_normed
  have hf (z x : Pair) :
      fderiv ℝ (moll n z) x =
        (fderiv ℝ g (z - x)).comp (-ContinuousLinearMap.id ℝ Pair) := by
    have hid : HasFDerivAt (fun y : Pair => y)
        (ContinuousLinearMap.id ℝ Pair) x :=
      hasFDerivAt_id x
    have hsub : HasFDerivAt (fun y : Pair => z - y)
        (-ContinuousLinearMap.id ℝ Pair) x :=
      hid.const_sub z
    have houter : HasFDerivAt g (fderiv ℝ g (z - x)) (z - x) :=
      (hg.differentiable (by simp) (z - x)).hasFDerivAt
    exact (houter.comp x hsub).fderiv
  have hd : Continuous (fun p : Pair × Pair => p.1 - p.2) :=
    continuous_fst.sub continuous_snd
  have hD : Continuous (fun p : Pair × Pair => fderiv ℝ g (p.1 - p.2)) :=
    (hg.continuous_fderiv (by simp)).comp hd
  have hv : Continuous (fun p : Pair × Pair => ((0 : Vel), tangent i p.2.2)) :=
    continuous_const.prodMk ((continuous_tangent i).comp continuous_snd.snd)
  change Continuous (fun p : Pair × Pair =>
    fderiv ℝ (moll n p.1) p.2 (0, tangent i p.2.2))
  simp only [hf, ContinuousLinearMap.comp_apply]
  exact hD.clm_apply ((-ContinuousLinearMap.id ℝ Pair).continuous.comp hv)

end Kinetic
end
