module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutTailStatic

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut
open Weak Kinetic.Kac Kinetic.Kac.Hard Kinetic.Tail

variable {γ : ℝ} {b : ℝ → ℝ} {f₀ : Density} {f : Path}

/-! ### The entropy of each curve tends to its minimum -/

/-- For Maxwell molecules no energy escapes to large velocities, uniformly in the time. -/
def WarmTails (b : ℝ → ℝ) : Prop :=
  ∀ f₀, ProbState f₀ → ∀ f, conservativeWeak (power 0 b) f₀ f → (∫⁻ t in Ioi (0:ℝ), productionB (power 0 b) (f t)) < ⊤ →
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ t ≥ 0, ∀ n : ℕ, farHeat n (f t) ≤ ENNReal.ofReal (η n)

/-- The integrals over the unit intervals of an integrable function tend to zero. -/
theorem unit_vanish {D : ℝ → ℝ≥0∞} (h : (∫⁻ t in Ioi (0:ℝ), D t) < ⊤) :
    Tendsto (fun i : ℕ => ∫⁻ t in Ioc (i:ℝ) (i+1), D t) atTop (𝓝 0) := by
  have hd : Pairwise (Function.onFun Disjoint fun i : ℕ => Ioc (i:ℝ) (i+1)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    rcases Nat.lt_or_gt_of_ne hij with h|h
    · have : (i:ℝ)+1 ≤ j := by exact_mod_cast h
      linarith [hx.2,hy.1]
    · have : (j:ℝ)+1 ≤ i := by exact_mod_cast h
      linarith [hx.1,hy.2]
  have hs : (∑' i : ℕ, ∫⁻ t in Ioc (i:ℝ) (i+1), D t) ≤ ∫⁻ t in Ioi (0:ℝ), D t := by
    rw [← lintegral_iUnion (fun i => measurableSet_Ioc) hd]
    exact lintegral_mono_set (iUnion_subset fun i t ht => lt_of_le_of_lt (Nat.cast_nonneg i) ht.1)
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top (ne_top_of_le_ne_top h.ne hs)

/-- On a unit interval some value is at most the integral. -/
theorem unit_value {D : ℝ → ℝ≥0∞} (hD : Measurable D) (a : ℝ) : ∃ t ∈ Ioc a (a+1), D t ≤ ∫⁻ t in Ioc a (a+1), D t := by
  have hp : IsProbabilityMeasure (volume.restrict (Ioc a (a+1))) := by
    constructor
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    simp
  have hn : (volume.restrict (Ioc a (a+1))) (Ioc a (a+1))ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Ioc.compl]
    simp
  obtain ⟨t,ht,h⟩ := exists_notMem_null_le_lintegral hD.aemeasurable hn
  exact ⟨t,not_not.mp ht,h⟩

theorem same_associated {g h : Density} (h₁ : mass g = mass h) (h₂ : momentum g = momentum h) (h₃ : energy g = energy h) :
    associated g = associated h := by
  unfold associated
  rw [h₁,h₂,h₃]

theorem Candidate.state (h : Candidate γ b f₀ f) {t : ℝ} (ht : 0 ≤ t) : ProbState (f t) :=
  ⟨(h.weak.2.2.1 t ht).1,(h.weak.2.2.1 t ht).2.1,h.fin t ht⟩

theorem Candidate.target (h : Candidate γ b f₀ f) (h0 : ProbState f₀) {t : ℝ} (ht : 0 ≤ t) : associated (f t) = associated f₀ := by
  obtain ⟨_,h₁,h₂,h₃⟩ := h.weak.2.2.1 t ht
  exact same_associated (h₁.trans h0.2.1.symm) h₂ h₃

/-- The entropy is never below its minimum. -/
theorem least_entropy {g : Density} (hg : ProbState g) : entropy (associated g) ≤ entropy g := by
  obtain ⟨u,hθ,he,hs,_⟩ := maxwell_of hg
  rw [he]
  linarith [(relative_one hθ hg.1 hg.2.2 hs).2]

theorem Candidate.decrease (h : Candidate γ b f₀ f) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : entropy (f t) ≤ entropy (f s) := by
  have := h.chain s t hs hst
  have h₂ := ENNReal.toReal_nonneg (a := total (productionB (power γ b) ∘ f) s t)
  linarith

/-- One late time with nearly the least entropy is enough. -/
theorem settle_of_late (h : Candidate γ b f₀ f) (h0 : ProbState f₀)
    (hl : ∀ ε > 0, ∃ s > 0, entropy (f s) ≤ entropy (associated f₀) + ε) :
    Tendsto (fun t => entropy (f t)) atTop (𝓝 (entropy (associated f₀))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s,hs,he⟩ := hl (ε/2) (half_pos hε)
  refine ⟨s,fun t ht => ?_⟩
  have h₁ := h.decrease hs ht
  have h₂ := least_entropy (h.state (hs.le.trans ht))
  rw [h.target h0 (hs.le.trans ht)] at h₂
  rw [Real.dist_eq,abs_of_nonneg (by linarith)]
  linarith

theorem Candidate.data (h : Candidate γ b f₀ f) {t : ℝ} (ht : 1 ≤ t) : BoundedData (energy f₀) (entropy (f 1)) (f t) :=
  ⟨h.state (zero_le_one.trans ht),(h.weak.2.2.1 t (zero_le_one.trans ht)).2.2.2.le,h.decrease one_pos ht⟩

theorem Candidate.production_meas (hb : Measurable b) (h : Candidate γ b f₀ f) : Measurable fun t => productionB (power γ b) (f t) :=
  productionB_meas hb h.weak.2.1

/-- Hard potentials: the third moment is bounded at some late times. -/
theorem settles_hot (hC : Compacts γ b) (hs : Steep γ b) (hγ : 0 < γ) : Settles γ b := by
  intro f₀ h0 f h
  refine settle_of_late h h0 fun ε hε => ?_
  obtain ⟨A,hA⟩ := h.often hγ
  let A' := max A 0 + 1
  have hA' : 0 < A' := by positivity
  obtain ⟨δ,hδ,hh⟩ := static_of hC hs ε hε (energy f₀) (entropy (f 1)) (2*A')
  let m₃ (t : ℝ) := ∫⁻ v, ENNReal.ofReal (‖v‖^3 * f t v)
  have hm₃ : Measurable m₃ := by
    have : Measurable fun p : ℝ × Vel => ENNReal.ofReal (‖p.2‖^3 * f p.1 p.2) :=
      ((measurable_snd.norm.pow_const 3).mul h.weak.2.1).ennreal_ofReal
    exact this.lintegral_prod_right'
  have hD := h.production_meas hs.ang.1
  have hδ2 : 0 < ENNReal.ofReal (δ/2) := ENNReal.ofReal_pos.mpr (half_pos hδ)
  obtain ⟨i,hi₁,hi₂,hi₃⟩ := (hA.and_eventually (((ENNReal.tendsto_nhds_zero.mp (unit_vanish h.prod)) _ hδ2).and (eventually_ge_atTop 1))).exists
  have hi1 : (1:ℝ) ≤ i := by exact_mod_cast hi₃
  let a := ENNReal.ofReal A'
  let d := ENNReal.ofReal (δ/2)
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr hA').ne'
  obtain ⟨t,ht,hv⟩ := unit_value ((hm₃.div_const a).add (hD.div_const d)) (i:ℝ)
  have hint : (∫⁻ t in Ioc (i:ℝ) (i+1), (m₃ t / a + productionB (power γ b) (f t) / d)) ≤ 2 := by
    rw [lintegral_add_left (hm₃.div_const a)]
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ hm₃,lintegral_mul_const _ hD,← div_eq_mul_inv,← div_eq_mul_inv,show (2:ℝ≥0∞) = 1+1 by norm_num]
    refine add_le_add ?_ ?_
    · have hAA : A ≤ A' := by
        have := le_max_left A 0
        simp only [A']
        linarith
      exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hi₁.trans (ENNReal.ofReal_le_ofReal hAA))
    · exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hi₂)
  have hv' : m₃ t / a + productionB (power γ b) (f t) / d ≤ 2 := hv.trans hint
  have e₁ : m₃ t ≤ ENNReal.ofReal (2*A') := by
    have := (ENNReal.div_le_iff ha0 ENNReal.ofReal_ne_top).mp (le_self_add.trans hv')
    rwa [two_ofReal] at this
  have e₂ : productionB (power γ b) (f t) ≤ ENNReal.ofReal δ := by
    have := (ENNReal.div_le_iff hδ2.ne' ENNReal.ofReal_ne_top).mp (le_add_self.trans hv')
    rwa [two_ofReal,mul_div_cancel₀ _ (two_ne_zero' ℝ)] at this
  have ht1 : 1 ≤ t := hi1.trans ht.1.le
  refine ⟨t,by linarith,?_⟩
  have := hh (f t) (h.data ht1) e₁ e₂
  rwa [h.target h0 (by linarith)] at this

/-- Maxwell molecules: the tails of the energy are uniformly small. -/
theorem settles_warm (hC : Compacts 0 b) (hs : Steep 0 b) (hW : WarmTails b) : Settles 0 b := by
  intro f₀ h0 f h
  refine settle_of_late h h0 fun ε hε => ?_
  obtain ⟨η,hη,ht⟩ := hW f₀ h0 f h.weak h.prod
  obtain ⟨δ,hδ,hh⟩ := static_core hC le_rfl hs.ang hs.act hε (energy f₀) (entropy (f 1)) hη
  obtain ⟨i,hi₁,hi₂⟩ := (((ENNReal.tendsto_nhds_zero.mp (unit_vanish h.prod)) _ (ENNReal.ofReal_pos.mpr hδ)).and
    (eventually_ge_atTop 1)).exists
  have hi1 : (1:ℝ) ≤ i := by exact_mod_cast hi₂
  obtain ⟨t,ht',hv⟩ := unit_value (h.production_meas hs.ang.1) (i:ℝ)
  have ht1 : 1 ≤ t := hi1.trans ht'.1.le
  refine ⟨t,by linarith,?_⟩
  have := hh (f t) (h.data ht1) (ht t (by linarith)) (hv.trans hi₁)
  rwa [h.target h0 (by linarith)] at this

theorem settles_of (hC : Compacts γ b) (hs : Steep γ b) (hW : γ = 0 → WarmTails b) : Settles γ b := by
  rcases hs.lo.eq_or_lt with h|h
  · subst h
    exact settles_warm hC hs (hW rfl)
  · exact settles_hot hC hs h

end Kinetic.NoCut
end
