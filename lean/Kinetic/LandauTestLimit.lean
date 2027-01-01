module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauTestMajorant
public import Kinetic.TurnDual

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem testAgainst_measurable {H : Density} (hh : Measurable H)
    {U : Pair → ℝ} (hu : Measurable U) (δ : ℝ) (R : Vel ≃ₗᵢ[ℝ] Vel) :
    Measurable (testAgainst δ H R U) := by
  have h : Measurable (fun p : Pair × Vel =>
      testDifference R (gaussianTest δ p.2) p.1) := by
    clear hh H hu U
    have hr := R.continuous.measurable
    unfold testDifference gaussianTest pairTest gVel
    fun_prop
  exact ((hh.comp measurable_snd).mul ((hu.comp measurable_fst).mul h)).stronglyMeasurable.integral_prod_right'.measurable

theorem testAgainst_bound {δ C K t : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    {H : Density} (hb : ∀ v, |H v| ≤ C * velocityLog v)
    (U : Pair → ℝ) (R : Vel ≃ₗᵢ[ℝ] Vel) (z : Pair)
    (hi : Integrable (testWeight δ R z)) (h : (∫ v, testWeight δ R z v) ≤ K * (t * arcWeight z)) :
    ‖testAgainst δ H R U z / t‖ ≤ (C*K) * ‖U z * arcWeight z‖ := by
  have h1 : ‖∫ v, H v * testDifference R (gaussianTest δ v) z‖ ≤
      C * (K * (t * arcWeight z)) := by
    refine (norm_integral_le_of_norm_le (hi.const_mul C) ?_).trans ?_
    · filter_upwards with v
      rw [Real.norm_eq_abs,abs_mul,testWeight,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb v) (abs_nonneg _)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h hC
  rw [against_eq,norm_div,Real.norm_of_nonneg ht.le,norm_mul,norm_mul,
    Real.norm_of_nonneg (arcWeight_nonneg _),div_le_iff₀ ht]
  exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg (U z))).trans_eq (by ring)

theorem testAgainst_limit {δ C : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (hC : 0 ≤ C)
    {H : Density} (hH : Measurable H) (hb : ∀ v, |H v| ≤ C * velocityLog v)
    (i : Fin 3) (R : ℝ → Vel ≃ₗᵢ[ℝ] Vel) (hR : ∀ v, R 0 v = v)
    (hr : ∀ v t, HasDerivAt (fun u => R u v) (tangent i (R t v)) t)
    (hm : ∀ t v, ‖v - R t v‖ ≤ |t| * ‖v‖)
    {U : Pair → ℝ} (hu : Measurable U) (hi : Integrable (fun z => U z * arcWeight z)) :
    (∀ n, Integrable (testAgainst δ H (R (reciprocalWidth n)) U)) ∧
    Integrable (fun z => U z * angularAdjoint δ H i z) ∧
    Tendsto (fun n => (∫ z, testAgainst δ H (R (reciprocalWidth n)) U z) /
      reciprocalWidth n) atTop (𝓝 (pairAdjoint δ H U i)) := by
  obtain ⟨K,hK,h⟩ := gaussian_weighted_test hd hd'
  let F (n : ℕ) (z : Pair) := testAgainst δ H (R (reciprocalWidth n)) U z / reciprocalWidth n
  have hm' (n) : Measurable (F n) := (testAgainst_measurable hH hu δ _).div_const _
  have hb' (n) (z) : ‖F n z‖ ≤ C*K * ‖U z * arcWeight z‖ := by
    have ht := reciprocalWidth_pos n
    have hmv := hm (reciprocalWidth n) z.2
    rw [abs_of_pos ht] at hmv
    obtain ⟨hj,hk⟩ := h _ ht.le _ z hmv
    exact testAgainst_bound ht hC hb U _ z hj hk
  have ht (z) : Tendsto (fun n => F n z) atTop (𝓝 (U z * angularAdjoint δ H i z)) := by
    simp only [F,against_eq,mul_div_assoc]
    exact (angularAdjoint_limit hd hC hH hb i R hR hr hm z).const_mul _
  have hg := hi.norm.const_mul (C*K)
  refine ⟨?_,?_,?_⟩
  · intro n
    have hfin := hg.mono' (hm' n).aestronglyMeasurable (ae_of_all _ (hb' n))
    apply (hfin.mul_const (reciprocalWidth n)).congr
    filter_upwards with z
    exact div_mul_cancel₀ _ (reciprocalWidth_pos n).ne'
  · exact hg.mono' (measurable_of_tendsto_metrizable hm'
      (tendsto_pi_nhds.mpr ht)).aestronglyMeasurable
      (ae_of_all _ fun z => le_of_tendsto' (ht z).norm (fun n => hb' n z))
  · simp_rw [← integral_div]
    exact tendsto_integral_of_dominated_convergence _ (fun n => (hm' n).aestronglyMeasurable)
      hg (fun n => ae_of_all _ (hb' n)) (ae_of_all _ ht)

end Kinetic
end
