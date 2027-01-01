module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutHeyWeak

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Unique Kinetic.Weak Kinetic.Graze Kinetic.Outside
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.NoCut

variable {γ : ℝ} {b : ℝ → ℝ} {φ f₀ : Density} {f : Path}

theorem hey_push_le (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hq : Mildly fun θ => max 0 (b θ)) {u : Density} (ha : Admissible u) {L M : ℝ} (hL0 : 0 ≤ L)
    (hM : mass u + energy u ≤ M) (hm : Measurable φ) (hL : ∀ v w, |φ v - φ w| ≤ L * ‖v-w‖) :
    |push γ b φ u| ≤ 2*L * rateMass (fun θ => max 0 (b θ) * |θ|) * (M^2 + 5*M^2) := by
  have hJm : Measurable (fun z : Collision => 2*L * (impact z * ‖z.1.2‖)) := measurable_const.mul (impact_meas.mul (by fun_prop))
  have hJ0 (z : Collision) : 0 ≤ 2*L * (impact z * ‖z.1.2‖) := mul_nonneg (by positivity) (mul_nonneg (impact_nn z) (norm_nonneg _))
  have i₁ := (hey_direct hq h0 h1 ha (hey_jump_meas hm) (by positivity) (hey_jump hL hL0)).1
  have i₂ := (hey_direct hq h0 h1 ha hJm (by positivity) fun z => (abs_of_nonneg (hJ0 z)).le).1
  refine (abs_integral_le_integral_abs.trans (integral_mono i₁.abs i₂ fun z => ?_)).trans (hey_bound h0 h1 hq ha hM (by positivity))
  have h₁ : 0 ≤ ‖z.1.2‖ ^ γ * max 0 (b (impact z)) := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_max_left _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg (incoming_nn ha z)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hey_jump hL hL0 z) h₁) (incoming_nn ha z)

theorem hey_push_limit (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hq : Mildly fun θ => max 0 (b θ)) {u : Density} (ha : Admissible u) {L : ℝ} (hL0 : 0 ≤ L)
    {ψ : ℕ → Density} (hm : ∀ n, Measurable (ψ n)) (hL : ∀ n v w, |ψ n v - ψ n w| ≤ L * ‖v-w‖)
    (hl : ∀ v, Tendsto (fun n => ψ n v) atTop (𝓝 (φ v))) : Tendsto (fun n => push γ b (ψ n) u) atTop (𝓝 (push γ b φ u)) := by
  have hJm : Measurable (fun z : Collision => 2*L * (impact z * ‖z.1.2‖)) := measurable_const.mul (impact_meas.mul (by fun_prop))
  have hJ0 (z : Collision) : 0 ≤ 2*L * (impact z * ‖z.1.2‖) := mul_nonneg (by positivity) (mul_nonneg (impact_nn z) (norm_nonneg _))
  have i₂ := (hey_direct hq h0 h1 ha hJm (by positivity) fun z => (abs_of_nonneg (hJ0 z)).le).1
  refine tendsto_integral_of_dominated_convergence _ (fun n => (hey_direct hq h0 h1 ha (hey_jump_meas (hm n)) (by positivity)
    (hey_jump (hL n) hL0)).1.aestronglyMeasurable) i₂ (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · have h₁ : 0 ≤ ‖z.1.2‖ ^ γ * max 0 (b (impact z)) := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_max_left _ _)
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg (incoming_nn ha z)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hey_jump (hL n) hL0 z) h₁) (incoming_nn ha z)
  · have hj : Tendsto (fun n => jump (ψ n) z) atTop (𝓝 (jump φ z)) := ((hl _).add (hl _)).sub ((hl _).add (hl _))
    exact (hj.const_mul _).mul_const _

/-- The weak form for Lipschitz functions with compact support, without the exchange. -/
theorem hey_equation (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hq : Mildly fun θ => max 0 (b θ)) (hf : conservativeWeak (power γ b) f₀ f)
    {L : ℝ≥0} (hφ : LipschitzWith L φ) (hc : HasCompactSupport φ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ v, φ v * f t v) - (∫ v, φ v * f 0 v) = ∫ r in Ioc 0 t, push γ b φ (f r) / 2 := by
  obtain ⟨-,-,hs,-,he⟩ := hf
  have hφc := hφ.continuous
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hφc
  have hL (v w : Vel) : |φ v - φ w| ≤ (L:ℝ) * ‖v-w‖ := by
    have := hφ.dist_le_mul v w
    rwa [Real.dist_eq,dist_eq_norm] at this
  rcases ht.eq_or_lt with rfl | ht0
  · simp
  have ha (r : ℝ) (hr : 0 ≤ r) : Admissible (f r) := (hs r hr).1
  let M := 1 + energy f₀
  have hM (r : ℝ) (hr : 0 ≤ r) : mass (f r) + energy (f r) ≤ M := by rw [(hs r hr).2.1,(hs r hr).2.2.2]
  let ψ (n : ℕ) : Density := mol n φ
  have hψ (n) : ψ n = soften n φ := soften_mol n φ
  have hψs (n) : ContDiff ℝ ∞ (ψ n) := mol_smooth n hφc.locallyIntegrable
  have hψt (n) : IsTest (ψ n) := ⟨hψs n,(peak_compact n).convolution _ hc⟩
  have hψb (n v) : |ψ n v| ≤ C := by rw [hψ]; exact soften_bound n (g := φ) hC v
  have hψL (n) (v w : Vel) : |ψ n v - ψ n w| ≤ (L:ℝ) * ‖v-w‖ := by rw [hψ]; exact soften_sub n hφc hC hL v w
  have hψl (v) : Tendsto (fun n => ψ n v) atTop (𝓝 (φ v)) := by
    simp only [hψ]
    exact soften_limit hφc hC v
  have hψm (n) : Measurable (ψ n) := (hψs n).continuous.measurable
  -- the equation for the mollified tests
  have heq (n : ℕ) : (∫ v, ψ n v * f t v) - (∫ v, ψ n v * f 0 v) = ∫ r in Ioc 0 t, push γ b (ψ n) (f r) / 2 := by
    have h₁ := (he t ht0 0 t le_rfl ht0 le_rfl (ψ n) (hψt n)).2
    have i (r : ℝ) (hr : 0 ≤ r) : Integrable fun v => ψ n v * f r v :=
      (ha r hr).2.2.1.bdd_mul (c := C) (hψm n).aestronglyMeasurable (ae_of_all _ (hψb n))
    have e : (∫ v, ψ n v * (f t v - f 0 v)) = (∫ v, ψ n v * f t v) - ∫ v, ψ n v * f 0 v := by
      rw [← integral_sub (i t ht) (i 0 le_rfl)]
      exact integral_congr_ae (ae_of_all _ fun v => mul_sub _ _ _)
    rw [← e,h₁,← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    exact hey_exchange h0 h1 hq (ha r hr.1.le) (hψm n) (hψL n) L.coe_nonneg
  have hmt (n : ℕ) : AEStronglyMeasurable (fun r => push γ b (ψ n) (f r) / 2) (volume.restrict (Ioc 0 t)) := by
    have := collision_sigma_finite
    have h₁ := ((he t ht0 0 t le_rfl ht0 le_rfl (ψ n) (hψt n)).1.integral_prod_left).div_const 4
    refine h₁.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hey_exchange h0 h1 hq (ha r hr.1.le) (hψm n) (hψL n) L.coe_nonneg
  let D := 2*(L:ℝ) * rateMass (fun θ => max 0 (b θ) * |θ|) * (M^2 + 5*M^2)
  have hlimT : Tendsto (fun n => ∫ r in Ioc 0 t, push γ b (ψ n) (f r) / 2) atTop (𝓝 (∫ r in Ioc 0 t, push γ b φ (f r) / 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => D/2) hmt (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact div_le_div_of_nonneg_right (hey_push_le h0 h1 hq (ha r hr.1.le) L.coe_nonneg (hM r hr.1.le) (hψm n) (hψL n)) (by norm_num)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (hey_push_limit h0 h1 hq (ha r hr.1.le) L.coe_nonneg hψm hψL hψl).div_const 2
  have hlimS (r : ℝ) (hr : 0 ≤ r) : Tendsto (fun n => ∫ v, ψ n v * f r v) atTop (𝓝 (∫ v, φ v * f r v)) := by
    have hadm := ha r hr
    refine tendsto_integral_of_dominated_convergence (fun v => C * f r v) (fun n => ((hψm n).mul hadm.1).aestronglyMeasurable)
      (hadm.2.2.1.const_mul C) (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => (hψl v).mul_const _)
    rw [norm_mul,Real.norm_of_nonneg (hadm.2.1 v)]
    exact mul_le_mul_of_nonneg_right (hψb n v) (hadm.2.1 v)
  exact tendsto_nhds_unique ((hlimS t ht).sub (hlimS 0 le_rfl)) (hlimT.congr fun n => (heq n).symm)

end Kinetic.NoCut
end
