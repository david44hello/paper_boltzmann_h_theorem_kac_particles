module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MildTest
public import Kinetic.MomentCutoff

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

private def cutBump : ContDiffBump (0 : Vel) := ⟨1, 2, by norm_num, by norm_num⟩

/-- Bounded test functions without decay are limits of tests with common bounds. -/
theorem mild_approx {φ : Density} {B C : ℝ} (h : Mild φ B) (hC : ∀ v, |φ v| ≤ C) :
    ∃ (ψ : ℕ → Density) (A : ℝ), (∀ n, IsTest (ψ n)) ∧ (∀ n, Mild (ψ n) A) ∧ Mild φ A ∧
      (∀ n v, |ψ n v| ≤ C) ∧ ∀ v, ∀ᶠ n in atTop, ψ n =ᶠ[𝓝 v] φ := by
  let χ := cutBump
  have hχ : IsTest χ := ⟨χ.contDiff,χ.hasCompactSupport⟩
  obtain ⟨D,hD⟩ := Mild.of_test hχ
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hB := h.nn
  have hD0 := hD.nn
  let r (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
  have hr (n) : 0 < r n := by unfold r; positivity
  have hr1 (n) : r n ≤ 1 := by
    unfold r
    exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  let η (n : ℕ) (v : Vel) := χ (r n • v)
  let ψ (n : ℕ) (v : Vel) := φ v * η n v
  have hηs (n) : ContDiff ℝ ∞ (η n) := χ.contDiff.comp (contDiff_const_smul (r n))
  have hηd (n) (v : Vel) : fderiv ℝ (η n) v = r n • fderiv ℝ χ (r n • v) := by
    have h₁ : HasFDerivAt (fun v : Vel => r n • v) (r n • ContinuousLinearMap.id ℝ Vel) v :=
      (hasFDerivAt_id v).const_smul (r n)
    have h₂ := ((hD.smooth.differentiable (by simp) (r n • v)).hasFDerivAt.comp v h₁).fderiv
    change fderiv ℝ (η n) v = _ at h₂
    rw [h₂]
    ext x
    simp
  have hη0 (n v) : |η n v| ≤ 1 := by
    rw [abs_of_nonneg χ.nonneg]
    exact χ.le_one
  have hη1 (n v) : ‖fderiv ℝ (η n) v‖ ≤ D := by
    rw [hηd,norm_smul,Real.norm_of_nonneg (hr n).le]
    calc r n * ‖fderiv ℝ χ (r n • v)‖ ≤ 1 * D := mul_le_mul (hr1 n) (hD.der _) (norm_nonneg _) zero_le_one
      _ = D := one_mul D
  have hη2 (n) (v w : Vel) : ‖fderiv ℝ (η n) v - fderiv ℝ (η n) w‖ ≤ D * ‖v-w‖ := by
    rw [hηd,hηd,← smul_sub,norm_smul,Real.norm_of_nonneg (hr n).le]
    have h₁ := hD.lip (r n • v) (r n • w)
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (hr n).le] at h₁
    have h₂ : D * (r n * ‖v-w‖) ≤ D * ‖v-w‖ :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hr1 n)) hD0
    calc r n * ‖fderiv ℝ χ (r n • v) - fderiv ℝ χ (r n • w)‖ ≤ 1 * (D * ‖v-w‖) :=
          mul_le_mul (hr1 n) (h₁.trans h₂) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hd (n) (v : Vel) : fderiv ℝ (ψ n) v = φ v • fderiv ℝ (η n) v + η n v • fderiv ℝ φ v := by
    have := ((h.smooth.differentiable (by simp) v).hasFDerivAt.mul
      ((hηs n).differentiable (by simp) v).hasFDerivAt).fderiv
    exact this
  -- Lipschitz bounds from the derivative
  have lip {g : Density} (hg : ContDiff ℝ ∞ g) {L : ℝ} (hL : ∀ v, ‖fderiv ℝ g v‖ ≤ L) (v w : Vel) :
      |g v - g w| ≤ L * ‖v-w‖ := by
    rw [← Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (s := univ)
      (fun x _ => (hg.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt) (fun x _ => hL x)
      convex_univ (mem_univ _) (mem_univ _)
  let A := B + 2*(B*D) + C*D
  have hA : B ≤ A := by
    have : 0 ≤ 2*(B*D) + C*D := by positivity
    simp only [A]
    linarith
  refine ⟨ψ,A,fun n => ?_,fun n => ⟨h.smooth.mul (hηs n),by positivity,fun v => ?_,fun v w => ?_⟩,
    h.mono hA,fun n v => ?_,fun v => ?_⟩
  · have hs : HasCompactSupport (η n) := HasCompactSupport.comp_smul χ.hasCompactSupport (hr n).ne'
    exact ⟨h.smooth.mul (hηs n),hs.mul_left⟩
  · rw [hd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    have h₁ := mul_le_mul (hC v) (hη1 n v) (norm_nonneg _) hC0
    have h₂ := mul_le_mul (hη0 n v) (h.der v) (norm_nonneg _) zero_le_one
    have : 0 ≤ 2*(B*D) := by positivity
    simp only [A]
    linarith
  · rw [hd,hd]
    have e : φ v • fderiv ℝ (η n) v + η n v • fderiv ℝ φ v - (φ w • fderiv ℝ (η n) w + η n w • fderiv ℝ φ w) =
        (φ v - φ w) • fderiv ℝ (η n) v + φ w • (fderiv ℝ (η n) v - fderiv ℝ (η n) w) +
        ((η n v - η n w) • fderiv ℝ φ v + η n w • (fderiv ℝ φ v - fderiv ℝ φ w)) := by module
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    simp only [norm_smul,Real.norm_eq_abs]
    have k₁ := mul_le_mul (lip h.smooth h.der v w) (hη1 n v) (norm_nonneg _) (by positivity)
    have k₂ := mul_le_mul (hC w) (hη2 n v w) (norm_nonneg _) hC0
    have k₃ := mul_le_mul (lip (hηs n) (hη1 n) v w) (h.der v) (norm_nonneg _) (by positivity)
    have k₄ := mul_le_mul (hη0 n w) (h.lip v w) (norm_nonneg _) zero_le_one
    simp only [A]
    linarith
  · change |φ v * η n v| ≤ C
    rw [abs_mul]
    calc |φ v| * |η n v| ≤ C * 1 := mul_le_mul (hC v) (hη0 n v) (abs_nonneg _) hC0
      _ = C := mul_one C
  · obtain ⟨N,hN⟩ := exists_nat_gt ‖v‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hν : ‖v‖ < (n:ℝ)+1 := by
      have : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      linarith
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hν)] with w hw
    have he : r n • w ∈ Metric.closedBall (0 : Vel) χ.rIn := by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (hr n).le]
      change ((n:ℝ)+1)⁻¹ * ‖w‖ ≤ 1
      rw [inv_mul_le_one₀ (by positivity)]
      exact hw.le
    change φ w * χ (r n • w) = φ w
    rw [χ.one_of_mem_closedBall he,mul_one]

/-- The jumps and the angular gradients converge at each point. -/
theorem mild_jump_limit {φ : Density} {ψ : ℕ → Density} (h : ∀ v, ∀ᶠ n in atTop, ψ n =ᶠ[𝓝 v] φ)
    (z : Collision) : ∀ᶠ n in atTop, jump (ψ n) z = jump φ z := by
  have he (v) := (h v).mono fun _ hx => hx.eq_of_nhds
  let c := z.1.1
  let k := z.1.2
  let l := ‖k‖ • z.2.val
  filter_upwards [he (c + (1/2:ℝ) • l), he (c - (1/2:ℝ) • l),
    he (c + (1/2:ℝ) • k), he (c - (1/2:ℝ) • k)] with n a b d e
  change ψ n (c + (1/2:ℝ) • l) + ψ n (c - (1/2:ℝ) • l) -
    (ψ n (c + (1/2:ℝ) • k) + ψ n (c - (1/2:ℝ) • k)) = _
  rw [a,b,d,e]
  rfl

theorem mild_gradient_limit {φ : Density} {ψ : ℕ → Density} (hs : ∀ n, ContDiff ℝ ∞ (ψ n))
    (hφ : ContDiff ℝ ∞ φ) (h : ∀ v, ∀ᶠ n in atTop, ψ n =ᶠ[𝓝 v] φ) (p : Pair) :
    ∀ᶠ n in atTop, testL (ψ n) p = testL φ p := by
  filter_upwards [h (p.1 + (1/2:ℝ) • p.2),h (p.1 - (1/2:ℝ) • p.2)] with n a b
  ext i
  rw [testL_component (hs n),testL_component hφ,a.fderiv_eq,b.fderiv_eq]

end Kinetic
end
