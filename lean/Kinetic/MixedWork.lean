module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.AbsoluteWork

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def crossRoot (a d : ℝ≥0∞) := (a*d) ^ (1/2:ℝ)

theorem root_toReal (a d : ℝ≥0∞) :
    (crossRoot a d).toReal = Real.sqrt (a.toReal * d.toReal) := by
  rw [crossRoot, ← ENNReal.toReal_rpow, ENNReal.toReal_mul, Real.sqrt_eq_rpow]

theorem work_sqrt_control {x C : ℝ} {a d : ℝ≥0∞} (hc : 0 ≤ C)
    (h : |x|^2 ≤ C * a.toReal * d.toReal) :
    ‖x‖ ≤ Real.sqrt C * (crossRoot a d).toReal := by
  rw [root_toReal, ← Real.sqrt_mul hc, Real.norm_eq_abs]
  rw [mul_assoc] at h
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt h))

section
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {A D : α × β → ℝ≥0∞}

theorem mixed_root_finite (ha : Measurable A) (hd : Measurable D)
    (hc : (∫⁻ t, crossRoot (∫⁻ r, A (t,r) ∂ν) (∫⁻ r, D (t,r) ∂ν) ∂μ) < ⊤) :
    (∫⁻ z, crossRoot (A z) (D z) ∂μ.prod ν) < ⊤ := by
  have hm : Measurable (fun z => crossRoot (A z) (D z)) := (ha.mul hd).pow_const _
  rw [lintegral_prod _ hm.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono ?_) hc
  intro t
  exact root_product_lintegral (ha.comp measurable_prodMk_left) (hd.comp measurable_prodMk_left)

theorem mixed_root_cases (ha : Measurable A) (hd : Measurable D)
    (hA : ∀ᵐ t ∂μ, (∫⁻ r, A (t,r) ∂ν) < ⊤)
    (hc : (∫⁻ t, crossRoot (∫⁻ r, A (t,r) ∂ν) (∫⁻ r, D (t,r) ∂ν) ∂μ) < ⊤) :
    ∀ᵐ z ∂μ.prod ν, A z < ⊤ ∧ (A z = 0 ∨ D z < ⊤) := by
  have hm : Measurable (fun z => crossRoot (A z) (D z)) := (ha.mul hd).pow_const _
  have hfin := ae_lt_top hm (mixed_root_finite ha hd hc).ne
  have ha' : ∀ᵐ z ∂μ.prod ν, A z < ⊤ := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt ha measurable_const)]
    filter_upwards [hA] with t ht
    exact ae_lt_top (ha.comp measurable_prodMk_left) ht.ne
  filter_upwards [ha', hfin] with z h₁ h₂
  refine ⟨h₁, or_iff_not_imp_left.mpr ?_⟩
  intro hn
  by_contra! hinf
  have eq := top_unique hinf
  change crossRoot (A z) (D z) < ⊤ at h₂
  rw [crossRoot, eq, ENNReal.mul_top hn, ENNReal.top_rpow_of_pos (by norm_num)] at h₂
  exact lt_irrefl _ h₂

/-- One joint majorant handles the angular measure of infinite mass and the time integral.
No assumption of time integrability of the action itself is needed. -/
theorem mixed_work_limit (ha : Measurable A) (hd : Measurable D)
    (hA : ∀ᵐ t ∂μ, (∫⁻ r, A (t,r) ∂ν) < ⊤)
    (hc : (∫⁻ t, crossRoot (∫⁻ r, A (t,r) ∂ν) (∫⁻ r, D (t,r) ∂ν) ∂μ) < ⊤)
    {J : ℕ → α × β → ℝ} {j : α × β → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ n, Measurable (J n))
    (hp : ∀ᵐ z ∂μ.prod ν, A z < ⊤ → (A z = 0 ∨ D z < ⊤) →
      (∀ n, |J n z|^2 ≤ C * (A z).toReal * (D z).toReal) ∧
        Tendsto (fun n => J n z) atTop (𝓝 (j z))) :
    (∀ n, Integrable (J n) (μ.prod ν)) ∧ Integrable j (μ.prod ν) ∧
    Tendsto (fun n => ∫ t, ∫ r, J n (t,r) ∂ν ∂μ) atTop (𝓝 (∫ t, ∫ r, j (t,r) ∂ν ∂μ)) := by
  have hh : Measurable (fun z => crossRoot (A z) (D z)) := (ha.mul hd).pow_const _
  let g := fun z => Real.sqrt C * (crossRoot (A z) (D z)).toReal
  have hi : Integrable g (μ.prod ν) :=
    (integrable_toReal_of_lintegral_ne_top hh.aemeasurable
      (mixed_root_finite ha hd hc).ne).const_mul _
  have h : ∀ᵐ z ∂μ.prod ν, (∀ n, ‖J n z‖ ≤ g z) ∧
      Tendsto (fun n => J n z) atTop (𝓝 (j z)) := by
    filter_upwards [hp, mixed_root_cases ha hd hA hc] with z hz he
    obtain ⟨hb,ht⟩ := hz he.1 he.2
    exact ⟨fun n => work_sqrt_control hC (hb n), ht⟩
  have hb (n) := h.mono fun _ hz => hz.1 n
  have ht := h.mono fun _ hz => hz.2
  have hJ (n) := hi.mono' (hm n).aestronglyMeasurable (hb n)
  have hj : Integrable j (μ.prod ν) := by
    refine hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hm n).aestronglyMeasurable) ht) ?_
    filter_upwards [h] with z hz
    exact le_of_tendsto' hz.2.norm hz.1
  refine ⟨hJ,hj,?_⟩
  have he := tendsto_integral_of_dominated_convergence g
    (fun n => (hm n).aestronglyMeasurable) hi hb ht
  simp_rw [integral_prod _ (hJ _), integral_prod _ hj] at he
  exact he

end

end Kinetic
end
