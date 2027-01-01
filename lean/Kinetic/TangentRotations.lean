module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma vel_ext {u v : Vel} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  apply PiLp.ext
  exact fin3_cases h0 h1 h2

private lemma vec3_zero (a b c : ℝ) : (!₂[a, b, c] : Vel) 0 = a := rfl
private lemma vec3_one (a b c : ℝ) : (!₂[a, b, c] : Vel) 1 = b := rfl
private lemma vec3_two (a b c : ℝ) : (!₂[a, b, c] : Vel) 2 = c := rfl

private def axisProj (i : Fin 3) (v : Vel) : Vel :=
  if i = 0 then !₂[v 0, 0, 0]
  else if i = 1 then !₂[0, v 1, 0] else !₂[0, 0, v 2]

private def perpProj (i : Fin 3) (v : Vel) : Vel :=
  if i = 0 then !₂[0, v 1, v 2]
  else if i = 1 then !₂[v 0, 0, v 2] else !₂[v 0, v 1, 0]

private def rotFun (i : Fin 3) (t : ℝ) (v : Vel) : Vel :=
  Real.cos t • perpProj i v + Real.sin t • tangent i v + axisProj i v

private lemma axisProj_zero (v : Vel) : axisProj 0 v = !₂[v 0, 0, 0] := by
  unfold axisProj; rw [if_pos rfl]

private lemma axisProj_one (v : Vel) : axisProj 1 v = !₂[0, v 1, 0] := by
  unfold axisProj; rw [if_neg (by decide), if_pos rfl]

private lemma axisProj_two (v : Vel) : axisProj 2 v = !₂[0, 0, v 2] := by
  unfold axisProj; rw [if_neg (by decide), if_neg (by decide)]

private lemma perpProj_zero (v : Vel) : perpProj 0 v = !₂[0, v 1, v 2] := by
  unfold perpProj; rw [if_pos rfl]

private lemma perpProj_one (v : Vel) : perpProj 1 v = !₂[v 0, 0, v 2] := by
  unfold perpProj; rw [if_neg (by decide), if_pos rfl]

private lemma perpProj_two (v : Vel) : perpProj 2 v = !₂[v 0, v 1, 0] := by
  unfold perpProj; rw [if_neg (by decide), if_neg (by decide)]

private lemma tangent_zero (v : Vel) : tangent 0 v = !₂[0, -v 2, v 1] := by
  unfold tangent; rw [if_pos rfl]

private lemma tangent_one (v : Vel) : tangent 1 v = !₂[v 2, 0, -v 0] := by
  unfold tangent; rw [if_neg (by decide), if_pos rfl]

private lemma tangent_two (v : Vel) : tangent 2 v = !₂[-v 1, v 0, 0] := by
  unfold tangent; rw [if_neg (by decide), if_neg (by decide)]

private lemma perpProj_add_axisProj (i : Fin 3) (v : Vel) :
    perpProj i v + axisProj i v = v := by
  revert i
  refine fin3_cases ?_ ?_ ?_
  · apply vel_ext <;>
      simp [perpProj_zero, axisProj_zero, vec3_zero, vec3_one, vec3_two]
  · apply vel_ext <;>
      simp [perpProj_one, axisProj_one, vec3_zero, vec3_one, vec3_two]
  · apply vel_ext <;>
      simp [perpProj_two, axisProj_two, vec3_zero, vec3_one, vec3_two]

private lemma rotFun_zero (i : Fin 3) (v : Vel) : rotFun i 0 v = v := by
  simp [rotFun, perpProj_add_axisProj]

private lemma rotFun_add (i : Fin 3) (t : ℝ) (u v : Vel) :
    rotFun i t (u + v) = rotFun i t u + rotFun i t v := by
  revert i
  refine fin3_cases ?_ ?_ ?_
  · apply vel_ext <;>
      simp [rotFun, perpProj_zero, axisProj_zero, tangent_zero, vec3_zero, vec3_one, vec3_two] <;>
      ring
  · apply vel_ext <;>
      simp [rotFun, perpProj_one, axisProj_one, tangent_one, vec3_zero, vec3_one, vec3_two] <;>
      ring
  · apply vel_ext <;>
      simp [rotFun, perpProj_two, axisProj_two, tangent_two, vec3_zero, vec3_one, vec3_two] <;>
      ring

private lemma rotFun_smul (i : Fin 3) (t c : ℝ) (v : Vel) :
    rotFun i t (c • v) = c • rotFun i t v := by
  revert i
  refine fin3_cases ?_ ?_ ?_
  · apply vel_ext <;>
      simp [rotFun, perpProj_zero, axisProj_zero, tangent_zero, vec3_zero, vec3_one, vec3_two] <;>
      ring
  · apply vel_ext <;>
      simp [rotFun, perpProj_one, axisProj_one, tangent_one, vec3_zero, vec3_one, vec3_two] <;>
      ring
  · apply vel_ext <;>
      simp [rotFun, perpProj_two, axisProj_two, tangent_two, vec3_zero, vec3_one, vec3_two] <;>
      ring

private lemma vel_norm_sq (v : Vel) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp [real_inner_self_eq_norm_sq, Real.norm_eq_abs]

private lemma rotFun_norm_sq (i : Fin 3) (t : ℝ) (v : Vel) :
    ‖rotFun i t v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [vel_norm_sq, vel_norm_sq]
  have hcs : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := @Real.sin_sq_add_cos_sq t
  revert i
  refine fin3_cases ?_ ?_ ?_
  · simp [rotFun, perpProj_zero, axisProj_zero, tangent_zero, vec3_zero, vec3_one, vec3_two]
    linear_combination (v 1 ^ 2 + v 2 ^ 2) * hcs
  · simp [rotFun, perpProj_one, axisProj_one, tangent_one, vec3_zero, vec3_one, vec3_two]
    linear_combination (v 0 ^ 2 + v 2 ^ 2) * hcs
  · simp [rotFun, perpProj_two, axisProj_two, tangent_two, vec3_zero, vec3_one, vec3_two]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * hcs

private lemma rotFun_norm (i : Fin 3) (t : ℝ) (v : Vel) : ‖rotFun i t v‖ = ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (rotFun i t v)), ← Real.sqrt_sq (norm_nonneg v),
    rotFun_norm_sq]

private lemma rotFun_neg_left (i : Fin 3) (t : ℝ) (v : Vel) :
    rotFun i (-t) (rotFun i t v) = v := by
  have hcs : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := @Real.sin_sq_add_cos_sq t
  revert i
  refine fin3_cases ?_ ?_ ?_
  · apply vel_ext
    · simp [rotFun, perpProj_zero, axisProj_zero, tangent_zero, vec3_zero, vec3_one, vec3_two]
    · simp [rotFun, Real.cos_neg, Real.sin_neg,
        perpProj_zero, axisProj_zero, tangent_zero, vec3_zero, vec3_one, vec3_two]
      linear_combination v 1 * hcs
    · simp [rotFun, Real.cos_neg, Real.sin_neg,
        perpProj_zero, axisProj_zero, tangent_zero, vec3_zero, vec3_one, vec3_two]
      linear_combination v 2 * hcs
  · apply vel_ext
    · simp [rotFun, Real.cos_neg, Real.sin_neg,
        perpProj_one, axisProj_one, tangent_one, vec3_zero, vec3_one, vec3_two]
      linear_combination v 0 * hcs
    · simp [rotFun, perpProj_one, axisProj_one, tangent_one, vec3_zero, vec3_one, vec3_two]
    · simp [rotFun, Real.cos_neg, Real.sin_neg,
        perpProj_one, axisProj_one, tangent_one, vec3_zero, vec3_one, vec3_two]
      linear_combination v 2 * hcs
  · apply vel_ext
    · simp [rotFun, Real.cos_neg, Real.sin_neg,
        perpProj_two, axisProj_two, tangent_two, vec3_zero, vec3_one, vec3_two]
      linear_combination v 0 * hcs
    · simp [rotFun, Real.cos_neg, Real.sin_neg,
        perpProj_two, axisProj_two, tangent_two, vec3_zero, vec3_one, vec3_two]
      linear_combination v 1 * hcs
    · simp [rotFun, perpProj_two, axisProj_two, tangent_two, vec3_zero, vec3_one, vec3_two]

private def rotEquiv (i : Fin 3) (t : ℝ) : Vel ≃ₗᵢ[ℝ] Vel where
  toFun := rotFun i t
  map_add' := rotFun_add i t
  map_smul' := rotFun_smul i t
  invFun := rotFun i (-t)
  left_inv := rotFun_neg_left i t
  right_inv v := by simpa using rotFun_neg_left i (-t) v
  norm_map' := rotFun_norm i t

private lemma tangent_rotFun (i : Fin 3) (t : ℝ) (v : Vel) :
    (-Real.sin t) • perpProj i v + Real.cos t • tangent i v + 0 = tangent i (rotFun i t v) := by
  revert i
  refine fin3_cases ?_ ?_ ?_
  · apply vel_ext <;>
      simp [rotFun, perpProj_zero, axisProj_zero, tangent_zero, vec3_zero, vec3_one, vec3_two] <;>
      ring
  · apply vel_ext <;>
      simp [rotFun, perpProj_one, axisProj_one, tangent_one, vec3_zero, vec3_one, vec3_two] <;>
      ring
  · apply vel_ext <;>
      simp [rotFun, perpProj_two, axisProj_two, tangent_two, vec3_zero, vec3_one, vec3_two] <;>
      ring

private lemma rotFun_hasDerivAt (i : Fin 3) (v : Vel) (t : ℝ) :
    HasDerivAt (fun u => rotFun i u v) (tangent i (rotFun i t v)) t := by
  have h1 : HasDerivAt (fun u => Real.cos u • perpProj i v) ((-Real.sin t) • perpProj i v) t :=
    (@Real.hasDerivAt_cos t).smul_const (perpProj i v)
  have h2 : HasDerivAt (fun u => Real.sin u • tangent i v) (Real.cos t • tangent i v) t :=
    (@Real.hasDerivAt_sin t).smul_const (tangent i v)
  have h3 : HasDerivAt (fun _ : ℝ => axisProj i v) 0 t :=
    hasDerivAt_const t (axisProj i v)
  have h : HasDerivAt (fun u => rotFun i u v)
      ((-Real.sin t) • perpProj i v + Real.cos t • tangent i v + 0) t :=
    (h1.add h2).add h3
  rw [tangent_rotFun] at h
  exact h

private lemma sub_rotFun_norm_sq_le (i : Fin 3) (t : ℝ) (v : Vel) :
    ‖v - rotFun i t v‖ ^ 2 ≤ 2 * (1 - Real.cos t) * ‖v‖ ^ 2 := by
  rw [vel_norm_sq, vel_norm_sq]
  have hcs : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := @Real.sin_sq_add_cos_sq t
  have hcos : 0 ≤ 1 - Real.cos t := sub_nonneg.mpr (@Real.cos_le_one t)
  revert i
  refine fin3_cases ?_ ?_ ?_
  · have heq :
        (v - rotFun 0 t v) 0 ^ 2 + (v - rotFun 0 t v) 1 ^ 2 + (v - rotFun 0 t v) 2 ^ 2 =
          2 * (1 - Real.cos t) * (v 1 ^ 2 + v 2 ^ 2) := by
      simp [rotFun, perpProj_zero, axisProj_zero, tangent_zero, vec3_zero, vec3_one, vec3_two]
      linear_combination (v 1 ^ 2 + v 2 ^ 2) * hcs
    rw [heq]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (v 0)]) (by linarith)
  · have heq :
        (v - rotFun 1 t v) 0 ^ 2 + (v - rotFun 1 t v) 1 ^ 2 + (v - rotFun 1 t v) 2 ^ 2 =
          2 * (1 - Real.cos t) * (v 0 ^ 2 + v 2 ^ 2) := by
      simp [rotFun, perpProj_one, axisProj_one, tangent_one, vec3_zero, vec3_one, vec3_two]
      linear_combination (v 0 ^ 2 + v 2 ^ 2) * hcs
    rw [heq]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (v 1)]) (by linarith)
  · have heq :
        (v - rotFun 2 t v) 0 ^ 2 + (v - rotFun 2 t v) 1 ^ 2 + (v - rotFun 2 t v) 2 ^ 2 =
          2 * (1 - Real.cos t) * (v 0 ^ 2 + v 1 ^ 2) := by
      simp [rotFun, perpProj_two, axisProj_two, tangent_two, vec3_zero, vec3_one, vec3_two]
      linear_combination (v 0 ^ 2 + v 1 ^ 2) * hcs
    rw [heq]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (v 2)]) (by linarith)

private lemma sub_rotFun_norm_le (i : Fin 3) (t : ℝ) (v : Vel) :
    ‖v - rotFun i t v‖ ≤ |t| * ‖v‖ := by
  have h1 : ‖v - rotFun i t v‖ ^ 2 ≤ 2 * (1 - Real.cos t) * ‖v‖ ^ 2 :=
    sub_rotFun_norm_sq_le i t v
  have h2 : 1 - t ^ 2 / 2 ≤ Real.cos t := @Real.one_sub_sq_div_two_le_cos t
  have h3 : 2 * (1 - Real.cos t) ≤ t ^ 2 := by linarith
  have h4 : ‖v - rotFun i t v‖ ^ 2 ≤ (|t| * ‖v‖) ^ 2 := by
    have h5 : 2 * (1 - Real.cos t) * ‖v‖ ^ 2 ≤ t ^ 2 * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    have h6 : (|t| * ‖v‖) ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
      rw [mul_pow, sq_abs]
    linarith
  rw [← Real.sqrt_sq (norm_nonneg (v - rotFun i t v)),
    ← Real.sqrt_sq (mul_nonneg (abs_nonneg t) (norm_nonneg v))]
  exact Real.sqrt_le_sqrt h4

theorem tangent_rotations (i : Fin 3) :
    ∃ R : ℝ → Vel ≃ₗᵢ[ℝ] Vel, (∀ v, R 0 v = v) ∧
      (∀ v t, HasDerivAt (fun u => R u v) (tangent i (R t v)) t) ∧
      (∀ t v, ‖v - R t v‖ ≤ |t| * ‖v‖) := by
  refine ⟨rotEquiv i, ?_, ?_, ?_⟩
  · intro v
    exact rotFun_zero i v
  · intro v t
    exact rotFun_hasDerivAt i v t
  · intro t v
    exact sub_rotFun_norm_le i t v

end Kinetic
end
