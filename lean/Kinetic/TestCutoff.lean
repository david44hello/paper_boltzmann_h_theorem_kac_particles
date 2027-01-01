module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

private lemma cutoff_derivative_bound (φ : Density)
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Vel, ‖fderiv ℝ φ v‖ ≤ C := by
  have hd : HasCompactSupport (fderiv ℝ φ) := by
    apply HasCompactSupport.fderiv
    exact hs
  have hc : Continuous (fderiv ℝ φ) :=
    hφ.continuous_fderiv (by simp)
  have hk : IsCompact (tsupport (fderiv ℝ φ)) := hd
  obtain ⟨C, hC⟩ := (hk.image hc.norm).bddAbove
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro v
  by_cases hv : fderiv ℝ φ v = 0
  · rw [hv, norm_zero]
    exact le_max_right _ _
  · refine le_trans ?_ (le_max_left C 0)
    apply hC
    refine ⟨v, ?_, rfl⟩
    exact subset_closure (show v ∈ Function.support (fderiv ℝ φ) from hv)

private lemma cutoff_compact_support (φ : Density)
    (hs : HasCompactSupport φ) (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (fun v : Vel => φ (r⁻¹ • v)) := by
  have hk : IsCompact (tsupport φ) := hs
  have hc : Continuous (fun v : Vel => r • v) :=
    (r • ContinuousLinearMap.id ℝ Vel).continuous
  have hi := hk.image hc
  refine hi.of_isClosed_subset (isClosed_tsupport _) ?_
  refine closure_minimal ?_ hi.isClosed
  intro v hv
  refine ⟨r⁻¹ • v, ?_, ?_⟩
  · exact subset_closure (show r⁻¹ • v ∈ Function.support φ from hv)
  · change r • r⁻¹ • v = v
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

theorem smooth_cutoff :
    ∃ χ : ℕ → Density, (∀ n, IsTest (χ n)) ∧ (∀ n v, χ n v ∈ Icc (0:ℝ) 1) ∧
    (∀ v, ∀ᶠ n in atTop, χ n v = 1) ∧
    (∃ C : ℝ, ∀ n, ∀ v : Vel, ‖fderiv ℝ (χ n) v‖ ≤ C / (n+1 : ℝ)) := by
  let b : ContDiffBump (0 : Vel) := ⟨1, 2, by norm_num, by norm_num⟩
  let φ : Density := b
  have hφ : ContDiff ℝ ∞ φ := b.contDiff
  have hs : HasCompactSupport φ := b.hasCompactSupport
  let D : ℕ → Vel →L[ℝ] Vel :=
    fun n => ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ Vel
  have hpos (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨fun n => φ ∘ (D n), ?_, ?_, ?_, ?_⟩
  · intro n
    constructor
    · exact hφ.comp (D n).contDiff
    · exact cutoff_compact_support φ hs ((n : ℝ) + 1) (hpos n)
  · intro n v
    change b (D n v) ∈ Icc (0 : ℝ) 1
    constructor
    · apply ContDiffBump.nonneg
    · apply ContDiffBump.le_one
  · intro v
    obtain ⟨N, hN⟩ := exists_nat_gt ‖v‖
    filter_upwards [eventually_ge_atTop N] with n hn
    change b (((n : ℝ) + 1)⁻¹ • v) = 1
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hpos n))]
    change ((n : ℝ) + 1)⁻¹ * ‖v‖ ≤ 1
    rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ (hpos n)]
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  · obtain ⟨C, hC, hbound⟩ := cutoff_derivative_bound φ hφ hs
    refine ⟨C, ?_⟩
    intro n v
    have hD : ‖D n‖ ≤ ((n : ℝ) + 1)⁻¹ := by
      refine (D n).opNorm_le_bound (inv_nonneg.mpr (hpos n).le) ?_
      intro x
      change ‖((n : ℝ) + 1)⁻¹ • x‖ ≤ ((n : ℝ) + 1)⁻¹ * ‖x‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos n))]
    have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
    have hchain :
        HasFDerivAt (φ ∘ (D n))
          ((fderiv ℝ φ (D n v)).comp (D n)) v :=
      (hdiff (D n v)).hasFDerivAt.comp v (D n).hasFDerivAt
    rw [hchain.fderiv]
    calc
      ‖(fderiv ℝ φ (D n v)).comp (D n)‖
          ≤ ‖fderiv ℝ φ (D n v)‖ * ‖D n‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * ((n : ℝ) + 1)⁻¹ :=
        mul_le_mul (hbound (D n v)) hD (norm_nonneg _) hC
      _ = C / ((n : ℝ) + 1) := (div_eq_mul_inv _ _).symm

end Kinetic
end
