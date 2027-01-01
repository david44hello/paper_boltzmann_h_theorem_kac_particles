module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.VelocityBounds
public import Kinetic.LandauApprox
public import Kinetic.RotationTest
public import Kinetic.MomentumTest
public import Kinetic.Consequences

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


open scoped ContDiff

def GradientBound (φ : Density) (M : ℝ) :=
  ∀ x y, ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ M * ‖x-y‖

def MomentTests (g : Density) (φ : ℕ → Density) (M : ℝ) :=
  ContDiff ℝ ∞ g ∧ (∀ z, jump g z = 0) ∧ (∀ z, testL g z = 0) ∧
  (∀ n, IsTest (φ n)) ∧ (∀ v, ∀ᶠ n in atTop, φ n =ᶠ[𝓝 v] g) ∧
  (∀ n v, |φ n v| ≤ |g v|) ∧ 0 ≤ M ∧ ∀ n, GradientBound (φ n) M

theorem dilation_bound {φ : Density} {M r s : ℝ} (h : IsTest φ)
    (hM : 0 ≤ M) (hl : GradientBound φ M)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hscale : s*r^2 ≤ 1) :
    GradientBound (fun v => s * φ (r • v)) M := by
  let D := r • ContinuousLinearMap.id ℝ Vel
  have hd : ‖D‖ ≤ r := D.opNorm_le_bound hr fun v => by
    change ‖r • v‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg hr]
  have hf (x : Vel) : fderiv ℝ (fun v => s * φ (r • v)) x =
      s • (fderiv ℝ φ (D x)).comp D := by
    have h₁ := ((h.1.differentiable (by simp)) (D x)).hasFDerivAt.comp x D.hasFDerivAt
    exact (h₁.const_smul s).fderiv
  intro x y
  rw [hf,hf,← smul_sub,← ContinuousLinearMap.sub_comp,norm_smul,Real.norm_of_nonneg hs]
  have hb := hl (D x) (D y)
  rw [← map_sub] at hb
  have hc := hb.trans (mul_le_mul_of_nonneg_left
    ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) hM)
  refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hc hd (norm_nonneg _) (by positivity))) hs).trans ?_
  calc
    _ = (s*r^2) * (M*‖x-y‖) := by ring
    _ ≤ M*‖x-y‖ := mul_le_of_le_one_left (by positivity) hscale

theorem moment_tests {g : Density} (hg : ContDiff ℝ ∞ g) (hj : ∀ z, jump g z = 0)
    (hl : ∀ z, testL g z = 0) (hs : ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ s : ℝ, 0 ≤ s ∧ s*r^2 ≤ 1 ∧ ∀ v, s * g (r • v) = g v) :
    ∃ φ M, MomentTests g φ M := by
  let χ : ContDiffBump (0 : Vel) := ⟨1, 2, by norm_num, by norm_num⟩
  let u := fun v => χ v * g v
  have h : IsTest u := ⟨χ.contDiff.mul hg,χ.hasCompactSupport.mul_right⟩
  obtain ⟨M,hM,_,hb⟩ := compact_test_bound h
  let r (n : ℕ) := ((n:ℝ)+1)⁻¹
  have hp (n) : 0 < r n := by unfold r; positivity
  let φ (n : ℕ) (v : Vel) := χ (r n • v) * g v
  refine ⟨φ,M,hg,hj,hl,?_,?_,?_,hM,?_⟩
  · intro n
    have hχ : ContDiff ℝ ∞ (fun v : Vel => χ (r n • v)) :=
      χ.contDiff.comp ((r n) • ContinuousLinearMap.id ℝ Vel).contDiff
    have hχ' : HasCompactSupport (fun v : Vel => χ (r n • v)) :=
      HasCompactSupport.comp_smul χ.hasCompactSupport (hp n).ne'
    exact ⟨hχ.mul hg,hχ'.mul_right⟩
  · intro v
    obtain ⟨N,hN⟩ := exists_nat_gt ‖v‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hν : ‖v‖ < (n:ℝ)+1 := by
      have : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      linarith
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hν)] with w hw
    have he : r n • w ∈ Metric.closedBall (0 : Vel) χ.rIn := by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (hp n).le]
      change ((n:ℝ)+1)⁻¹ * ‖w‖ ≤ 1
      rw [← div_eq_inv_mul,div_le_one (by positivity)]
      exact le_of_lt hw
    simp only [φ,χ.one_of_mem_closedBall he,one_mul]
  · intro n v
    unfold φ
    rw [abs_mul,abs_of_nonneg χ.nonneg]
    exact mul_le_of_le_one_left (abs_nonneg _) χ.le_one
  · intro n
    obtain ⟨s,hs₀,hs₁,hg'⟩ := hs (r n) (hp n)
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity)))
    have he : φ n = fun v => s * u (r n • v) := by
      funext v
      unfold φ u
      rw [mul_left_comm s,hg']
    rw [he]
    exact dilation_bound h hM hb (hp n).le hs₀ hs₁

end Kinetic
end
