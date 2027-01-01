module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.EntropyFatou

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem smooth_measurable {f : Density} (hm : Measurable f) (δ : ℝ) :
    Measurable (smooth δ f) := by
  have h : Measurable (fun z : Pair => gVel δ (z.1-z.2) * f z.2) := by
    unfold gVel
    exact Measurable.mul (by fun_prop) (hm.comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem smooth_admissible {f : Density} (hf : Admissible f)
    {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) : Admissible (smooth δ f) := by
  refine ⟨smooth_measurable hf.1 δ, ?_, (smooth_mass hd hf.2.2.1).1,
    (energy_smooth hf hd hu).1⟩
  exact fun v => integral_nonneg fun w =>
    mul_nonneg (by unfold gVel; positivity) (hf.2.1 w)

theorem smooth_upper {f : Density} (hf : Admissible f) {δ : ℝ} (hd : 0 < δ) (v : Vel) :
    smooth δ f v ≤ (2*Real.pi*δ^2)^(-3/2:ℝ) * mass f := by
  by_cases h : f =ᵐ[volume] 0
  · have h0 : smooth δ f v = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [h] with w hw
      simp [hw]
    rw [h0, mass, integral_congr_ae h]
    simp
  exact (smooth_positive hd hf.2.2.1 hf.2.1 h v).2

theorem smooth_point_integrable {f : Density} (hi : Integrable f) {δ : ℝ}
    (hd : 0 < δ) (v : Vel) : Integrable (fun w => gVel δ (v-w)*f w) := by
  have hm : Measurable (fun w => gVel δ (v-w)) := by unfold gVel; fun_prop
  refine hi.bdd_mul (c := (2*Real.pi*δ^2)^(-3/2:ℝ)) hm.aestronglyMeasurable ?_
  filter_upwards with w
  change ‖gVel δ (v-w)‖ ≤ _
  unfold gVel
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

theorem entropy_limit_criterion {f : Density} {g : ℕ → Density}
    (hf : Admissible f) (hg : ∀ n, Admissible (g n)) (hi : ∀ n, EntropyFinite (g n))
    (he : Tendsto (fun n => energy (g n)) atTop (𝓝 (energy f)))
    (hs : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧
      ∀ᵐ v, Tendsto (fun n => g (φ (ψ n)) v) atTop (𝓝 (f v)))
    (hu : EntropyFinite f → ∀ n, entropy (g n) ≤ entropy f) :
    (EntropyFinite f → Tendsto (fun n => entropy (g n)) atTop (𝓝 (entropy f))) ∧
    (¬ EntropyFinite f → Tendsto (fun n => entropy (g n)) atTop atTop) := by
  have hl (C : ℝ) (hc : ∃ᶠ n in atTop, entropy (g n) ≤ C) :
      EntropyFinite f ∧ entropy f ≤ C := by
    obtain ⟨φ,hφ,hc'⟩ := frequently_iff_seq_forall.mp hc
    obtain ⟨ψ,hψ,h⟩ := hs φ hφ
    exact entropy_ae_lower hf (g := fun n => g (φ (ψ n))) (fun n => hg _)
      (fun n => hi _) h ((he.comp hφ).comp hψ) (fun n => hc' _)
  constructor
  · intro hh
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro C hC
      by_contra hc
      have h : ∃ᶠ n in atTop, entropy (g n) ≤ C := by
        simpa only [Filter.Frequently, not_le] using hc
      exact hC.not_ge (hl C h).2
    · exact fun C hC => Eventually.of_forall fun n => (hu hh n).trans_lt hC
  · intro hh
    refine tendsto_atTop.2 fun C => ?_
    have hn : ¬ ∃ᶠ n in atTop, entropy (g n) ≤ C := fun h => hh (hl C h).1
    exact (not_frequently.mp hn).mono fun n h => (lt_of_not_ge h).le

end Kinetic
end
