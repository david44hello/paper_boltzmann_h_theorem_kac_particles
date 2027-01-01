module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.FloorHardStart

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Floor
open Weak Kac.Hard Kac.Free

variable {γ A β : ℝ} {b : ℝ → ℝ} {f₀ : Density} {f : Path}

/-- After a short time a solution is bounded below in a ball, with bounds that do not depend on the time. -/
theorem base (h : Cap γ b A) (hβ : 0 < β) (hb : ∀ θ ∈ Icc 0 Real.pi, β ≤ b θ) (h0 : ProbState f₀)
    (hf : conservative (power γ b) f₀ f)
    (hl : ∃ g : Density, Admissible g ∧ Tendsto (fun t => ∫ v, |f t v - g v|) atTop (𝓝 0)) {T : ℝ} (hT : 0 < T) :
    ∃ r > (0:ℝ), ∃ η > (0:ℝ), ∃ U : ℝ, 0 ≤ U ∧ ∀ s ≥ 0, ∃ u : Vel, ‖u‖ ≤ U ∧
      ∀ t ∈ Icc (s+T/4) (s+T), ∀ᵐ v, ‖v-u‖ ≤ r → η ≤ f t v := by
  obtain ⟨m,hm,hall⟩ := dense_states h0 hf hl
  obtain ⟨η₀,hη₀,htwo⟩ := two_balls h hβ hb hm
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  let ρ := 2*m+1
  have hρ : 0 ≤ ρ := by positivity
  let K := lossRate A f₀ ρ
  have hK : 0 ≤ K := lossRate_nn h h0 hρ
  let α := Real.exp (-K*T)
  have hα : 0 < α := Real.exp_pos _
  let η₁ := η₀*(α*(1/m))^2
  have hη₁ : 0 < η₁ := by positivity
  refine ⟨1/(8*m),by positivity,α*(T/4*η₁),by positivity,2*m,by positivity,fun s hs => ?_⟩
  obtain ⟨p,q,δ,hp,hq,hδ,hd,hsp,hsq⟩ := hall s hs
  have hpq : ‖p-q‖ ≤ 2*m := (norm_sub_le _ _).trans (by linarith)
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  obtain ⟨u,hu,hgain⟩ := htwo p q δ hpq hδ hd
  have hu' : ‖u‖ ≤ 2*m := by
    have h₁ : ‖(1/2:ℝ) • (p+q)‖ ≤ m := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
      linarith [norm_add_le p q]
    have h₂ := norm_add_le (u - (1/2:ℝ) • (p+q)) ((1/2:ℝ) • (p+q))
    rw [sub_add_cancel] at h₂
    linarith
  refine ⟨u,hu',fun t ht => ?_⟩
  have hexp {τ : ℝ} (h₁ : s ≤ τ) (h₂ : τ ≤ s+T) : α ≤ Real.exp (-K*(τ-s)) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  -- what remains of the state at the time s
  have hkeep (τ : ℝ) (hτ : τ ∈ Ioc s t) : ∀ᵐ v, ‖v‖ ≤ ρ → α*f s v ≤ f τ v := by
    have h₁ := duhamel h h0 hf hρ hs hτ.1.le (q := fun _ => 0) measurable_const (fun _ => le_rfl) integrableOn_zero
      (fun _ _ => ae_of_all _ fun v _ => by rw [ENNReal.ofReal_zero]; exact bot_le)
    filter_upwards [h₁] with v hv hvρ
    have h₂ := hv hvρ
    rw [mul_zero,add_zero] at h₂
    exact (mul_le_mul_of_nonneg_right (hexp hτ.1.le (hτ.2.trans ht.2)) ((sol_state h0 hf hs).1.2.1 v)).trans h₂
  have hsparse {x : Vel} (hx : ‖x‖ ≤ m) (τ : ℝ) (hτ : τ ∈ Ioc s t) : sparse (f τ) (α*(1/m)) x δ ≤ sparse (f s) (1/m) x δ := by
    refine measure_mono_ae ?_
    filter_upwards [hkeep τ hτ] with v hv hvx
    refine ⟨hvx.1,fun hbig => hvx.2 ?_⟩
    have hvρ : ‖v‖ ≤ ρ := by
      have h₁ := mem_closedBall_iff_norm.mp hvx.1
      have h₂ := norm_add_le (v-x) x
      rw [sub_add_cancel] at h₂
      simp only [ρ]
      linarith
    exact (mul_le_mul_of_nonneg_left hbig hα.le).trans (hv hvρ)
  let q₀ : Density := (Metric.closedBall u (1/(8*m))).indicator fun _ => η₁
  have hq₀ (v) : 0 ≤ q₀ v := indicator_nonneg (fun _ _ => hη₁.le) v
  have hst : s ≤ t := by linarith [ht.1]
  have hfinite : IsFiniteMeasure (volume.restrict (Metric.closedBall (0:Vel) ρ)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top⟩
  have h₁ := duhamel h h0 hf hρ hs hst (q := q₀) (measurable_const.indicator measurableSet_closedBall) hq₀
    ((integrable_const η₁).indicator measurableSet_closedBall) (fun τ hτ => ae_of_all _ fun v _ => by
      have hg := (sol_state h0 hf (hs.trans hτ.1.le)).1
      by_cases hv : v ∈ Metric.closedBall u (1/(8*m))
      · simp only [q₀,indicator_of_mem hv]
        exact hgain (f τ) hg.1 hg.2.1 (α*(1/m)) (by positivity) ((hsparse hp τ hτ).trans hsp) ((hsparse hq τ hτ).trans hsq) v
          (mem_closedBall_iff_norm.mp hv)
      · simp only [q₀,indicator_of_notMem hv,ENNReal.ofReal_zero]
        exact bot_le)
  filter_upwards [h₁] with v hv hvu
  have hvρ : ‖v‖ ≤ ρ := by
    have h₂ := norm_add_le (v-u) u
    rw [sub_add_cancel] at h₂
    have h₃ : 1/(8*m) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    simp only [ρ]
    linarith
  have h₂ := hv hvρ
  have h₃ : q₀ v = η₁ := indicator_of_mem (mem_closedBall_iff_norm.mpr hvu) _
  rw [h₃] at h₂
  refine le_trans ?_ h₂
  have h₄ := (sol_state h0 hf hs).1.2.1 v
  have h₅ : T/4*η₁ ≤ f s v + (t-s)*η₁ := by
    have := mul_le_mul_of_nonneg_right (show T/4 ≤ t-s by linarith [ht.1]) hη₁.le
    linarith
  exact mul_le_mul (hexp hst ht.2) h₅ (by positivity) (Real.exp_pos _).le

end Kinetic.Kac.Floor
end
