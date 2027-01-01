module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem rotationD_pair (l : Vel →L[ℝ] ℝ) (z : Pair) : testL l z = 0 := by
  let L := l.comp (ContinuousLinearMap.fst ℝ Vel Vel)
  have heq : Function.uncurry (pairTest l) = ⇑(L + L) := by
    funext p
    change l (p.1 + (1 / 2 : ℝ) • p.2) + l (p.1 - (1 / 2 : ℝ) • p.2) =
      l p.1 + l p.1
    rw [map_add, map_sub]
    ring
  unfold testL rotationD
  rw [heq, (L + L).hasFDerivAt.fderiv]
  ext i
  simp [L]

private lemma inner_tangent_zero (i : Fin 3) (k : Vel) :
    inner ℝ k (tangent i k) = 0 := by
  fin_cases i <;>
    simp [tangent, PiLp.inner_apply, Fin.sum_univ_succ, Real.inner_apply] <;>
    ring

private lemma energy_pair_eq (c k : Vel) :
    pairTest (fun v => ‖v‖^2) c k =
      (‖c‖^2 + ‖c‖^2) +
      (‖(1 / 2 : ℝ) • k‖^2 + ‖(1 / 2 : ℝ) • k‖^2) := by
  unfold pairTest
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right]
  ring

theorem rotationD_energy (z : Pair) : testL (fun v => ‖v‖^2) z = 0 := by
  let P := ContinuousLinearMap.fst ℝ Vel Vel
  let Q := (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ Vel Vel
  have heq : Function.uncurry (pairTest (fun v => ‖v‖^2)) =
      ((fun p : Pair => ‖P p‖^2) + (fun p : Pair => ‖P p‖^2)) +
      ((fun p : Pair => ‖Q p‖^2) + (fun p : Pair => ‖Q p‖^2)) := by
    funext p
    exact energy_pair_eq p.1 p.2
  have hp := (P.hasFDerivAt (x := z)).norm_sq
  have hq := (Q.hasFDerivAt (x := z)).norm_sq
  have hd := (hp.add hp).add (hq.add hq)
  unfold testL rotationD
  rw [heq, hd.fderiv]
  ext i
  have ht : inner ℝ (tangent i z.2) z.2 = 0 := by
    rw [real_inner_comm, inner_tangent_zero]
  simp [P, Q, real_inner_smul_left, real_inner_smul_right,
    inner_tangent_zero, ht]

end Kinetic
end
