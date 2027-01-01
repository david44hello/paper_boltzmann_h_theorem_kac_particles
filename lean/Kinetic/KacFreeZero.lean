module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFreeStrong

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Free
open Weak
open Hard (hard_meas)

variable {γ A : ℝ} {b : ℝ → ℝ} {f₀ g : Density} {f : Path}

/-- A linear lower bound for the derivative gives an exponential lower bound. -/
theorem decay_floor {q : ℝ → ℝ} {a L t : ℝ} (ht : 0 ≤ t) (hq : IntegrableOn q (Ioc 0 t)) (hL : 0 ≤ L)
    (h : ∀ᵐ s ∂volume.restrict (Ioc 0 t), -L * (a + ∫ r in Ioc 0 s, q r) ≤ q s) :
    a * Real.exp (-L*t) ≤ a + ∫ r in Ioc 0 t, q r := by
  let F (s : ℝ) := a + ∫ r in (0:ℝ)..s, q r
  let D (s : ℝ) := a * Real.exp (-L*s) - F s
  have hqi : IntervalIntegrable q volume 0 t := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hq
  have hsub {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ t) : IntervalIntegrable q volume x y :=
    hqi.mono_set (by rw [uIcc_of_le ht,uIcc_of_le hxy]; exact Icc_subset_Icc hx hy)
  have hFc : ContinuousOn F (Icc 0 t) := by
    have := intervalIntegral.continuousOn_primitive_interval' hqi left_mem_uIcc
    rw [uIcc_of_le ht] at this
    exact continuousOn_const.add this
  have hDc : ContinuousOn D (Icc 0 t) := ContinuousOn.sub (by fun_prop) hFc
  have hFe (s : ℝ) (hs : 0 ≤ s) : F s = a + ∫ r in Ioc 0 s, q r := by
    simp only [F]
    rw [intervalIntegral.integral_of_le hs]
  have hstep {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ t) : D y - D x ≤ ∫ s in x..y, -L * D s := by
    have hex : a * Real.exp (-L*y) - a * Real.exp (-L*x) = ∫ s in x..y, a * (Real.exp (-L*s) * (-L)) := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => a * Real.exp (-L*s)) (fun s _ => ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
      have h₁ : HasDerivAt (fun s : ℝ => -L*s) (-L) s := by simpa using (hasDerivAt_id s).const_mul (-L)
      exact h₁.exp.const_mul a
    have hF : F y - F x = ∫ s in x..y, q s := by
      have := intervalIntegral.integral_add_adjacent_intervals (hsub le_rfl hx (hxy.trans hy)) (hsub hx hxy hy)
      simp only [F]
      linarith
    have i₁ : IntervalIntegrable (fun s => a * (Real.exp (-L*s) * (-L))) volume x y :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i₂ : IntervalIntegrable (fun s => -L * D s) volume x y := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.mul continuousOn_const (hDc.mono ?_))
      rw [uIcc_of_le hxy]
      exact Icc_subset_Icc hx hy
    have e : D y - D x = ∫ s in x..y, (a * (Real.exp (-L*s) * (-L)) - q s) := by
      rw [intervalIntegral.integral_sub i₁ (hsub hx hxy hy),← hex,← hF]
      simp only [D]
      ring
    rw [e]
    refine intervalIntegral.integral_mono_ae_restrict hxy (i₁.sub (hsub hx hxy hy)) i₂ ?_
    have h₁ : ∀ᵐ s ∂volume.restrict (Icc x y), -L * (a + ∫ r in Ioc 0 s, q r) ≤ q s ∧ s ∈ Ioc x y := by
      rw [← restrict_Ioc_eq_restrict_Icc]
      exact (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hx hy) h).and (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h₁] with s hs
    have h₂ := hs.1
    rw [← hFe s (hx.trans hs.2.1.le)] at h₂
    simp only [D]
    nlinarith
  have hD0 : D 0 = 0 := by simp [D,F]
  by_contra! hcon
  have hDt : 0 < D t := by
    have := hFe t ht
    simp only [D]
    linarith
  have hS : IsCompact {s ∈ Icc 0 t | D s ≤ 0} := by
    have : IsClosed (Icc 0 t ∩ D ⁻¹' Iic 0) := hDc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have h₂ : IsCompact (Icc 0 t ∩ D ⁻¹' Iic 0) := (isCompact_Icc (a := (0:ℝ)) (b := t)).of_isClosed_subset this inter_subset_left
    exact h₂
  obtain ⟨x,hx⟩ := hS.exists_isGreatest ⟨0,⟨le_rfl,ht⟩,hD0.le⟩
  have hxt : x ≤ t := hx.1.1.2
  have hpos (s : ℝ) (hs : s ∈ Icc x t) : 0 ≤ D s ∨ s = x := by
    rcases hs.1.eq_or_lt with hh|hh
    · exact Or.inr hh.symm
    · refine Or.inl (not_lt.mp fun hn => ?_)
      have := hx.2 ⟨⟨hx.1.1.1.trans hs.1,hs.2⟩,hn.le⟩
      linarith
  have h₁ := hstep hx.1.1.1 hxt le_rfl
  have h₂ : (∫ s in x..t, -L * D s) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hxt]
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rcases hpos s ⟨hs.1.le,hs.2⟩ with hh|hh
    · simp only [Pi.zero_apply]
      nlinarith
    · exact absurd hh hs.1.ne'
  have h₃ := hx.1.2
  linarith

/-- The loss term is at most the density times a linear function of the speed. -/
theorem loss_floor (h : Ample γ b A) (hg : Admissible g) (h1 : mass g = 1) {E : ℝ} (hE : energy g ≤ E) {v : Vel}
    (hi : Integrable (hardIntegrand (power γ b) g v) ((volume : Measure Vel).prod sphereLaw)) :
    -(A * (2+‖v‖+E)) * g v ≤ hardQ (power γ b) g v := by
  let := sphere_prob
  let K (p : Vel × Direction) : ℝ := power γ b (v-p.1) p.2 * g p.1
  have hK0 (p) : 0 ≤ K p := mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_max_left _ _)) (hg.2.1 _)
  have hbm : Measurable (Function.uncurry (power γ b)) := by
    have h₁ : Measurable (fun x : Vel × Direction => ‖x.1‖ ^ γ) := measurable_fst.norm.pow_const γ
    have h₂ : Measurable (fun x : Vel × Direction => angle x.1 x.2) := by unfold angle; fun_prop
    exact h₁.mul (measurable_const.max (h.meas.comp h₂))
  have hKm : Measurable K := by
    have h₁ : Measurable (fun p : Vel × Direction => (v-p.1,p.2)) := by fun_prop
    exact (hbm.comp h₁).mul (hg.1.comp measurable_fst)
  let w (x : Vel) : ℝ := (1+‖v‖+‖x‖) * g x
  have hw0 (x) : 0 ≤ w x := mul_nonneg (by positivity) (hg.2.1 x)
  have i₀ := hg.2.2.1
  have i₁ : Integrable fun x => ‖x‖ * g x := Weak.first_int hg
  have hwi : Integrable w := by
    refine ((i₀.const_mul (1+‖v‖)).add i₁).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply,w]
    ring
  have hwt : (∫ x, w x) ≤ 2+‖v‖+E := by
    have e : (∫ x, w x) = (1+‖v‖) * mass g + ∫ x, ‖x‖ * g x := by
      rw [mass,← integral_const_mul,← integral_add (i₀.const_mul _) i₁]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [w]
      ring
    have h₂ : (∫ x, ‖x‖ * g x) ≤ mass g + energy g := by
      rw [mass,energy,← integral_add i₀ hg.2.2.2]
      refine integral_mono i₁ (i₀.add hg.2.2.2) fun x => ?_
      have := hg.2.1 x
      change ‖x‖ * g x ≤ g x + ‖x‖^2 * g x
      nlinarith [sq_nonneg (‖x‖-1),norm_nonneg x,mul_nonneg (sq_nonneg (‖x‖-1)) this,mul_nonneg (norm_nonneg x) this]
    rw [e,h1]
    rw [h1] at h₂
    linarith
  have hle : (∫⁻ p, ENNReal.ofReal (K p) ∂(volume : Measure Vel).prod sphereLaw) ≤ ENNReal.ofReal (A * (2+‖v‖+E)) := by
    rw [lintegral_prod _ hKm.ennreal_ofReal.aemeasurable]
    have h₁ : ∀ᵐ x : Vel, (∫⁻ σ, ENNReal.ofReal (K (x,σ)) ∂sphereLaw) ≤ ENNReal.ofReal (A * w x) := by
      have hne : ∀ᵐ x : Vel, x ≠ v := by simp [ae_iff]
      filter_upwards [hne] with x hx
      have hr : 0 ≤ ‖v-x‖^γ := Real.rpow_nonneg (norm_nonneg _) _
      have hc : 0 ≤ ‖v-x‖^γ * g x := mul_nonneg hr (hg.2.1 x)
      have e (σ : Direction) : ENNReal.ofReal (K (x,σ)) = ENNReal.ofReal (‖v-x‖^γ * g x) * ENNReal.ofReal (max 0 (b (angle (v-x) σ))) := by
        rw [← ENNReal.ofReal_mul hc]
        congr 1
        change ‖v-x‖^γ * max 0 (b (angle (v-x) σ)) * g x = _
        ring
      simp only [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (h.total _ (sub_ne_zero.mpr hx.symm)) _).trans ?_
      rw [← ENNReal.ofReal_mul hc]
      refine ENNReal.ofReal_le_ofReal ?_
      have hp : ‖v-x‖^γ ≤ 1+‖v‖+‖x‖ := by
        have h₂ := norm_sub_le v x
        rcases le_total ‖v-x‖ 1 with h'|h'
        · linarith [Real.rpow_le_one (norm_nonneg (v-x)) h' h.lo,norm_nonneg v,norm_nonneg x]
        · have := Real.rpow_le_rpow_of_exponent_le h' h.hi
          rw [Real.rpow_one] at this
          linarith
      calc _ = A * (‖v-x‖^γ * g x) := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (hg.2.1 x)) h.nn
    refine (lintegral_mono_ae h₁).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hwi.const_mul A) (ae_of_all _ fun x => mul_nonneg h.nn (hw0 x)),integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hwt h.nn)
  have hE0 : 0 ≤ A * (2+‖v‖+E) := by
    have := (energy_nn hg).trans hE
    have := h.nn
    positivity
  have hKi : Integrable K ((volume : Measure Vel).prod sphereLaw) := by
    refine ⟨hKm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hK0)]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have hKt : (∫ p, K p ∂(volume : Measure Vel).prod sphereLaw) ≤ A * (2+‖v‖+E) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hK0) hKm.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans (ENNReal.toReal_ofReal hE0).le
  have h₂ : (∫ p, -(g v) * K p ∂(volume : Measure Vel).prod sphereLaw) ≤ hardQ (power γ b) g v := by
    refine integral_mono (hKi.const_mul _) hi fun p => ?_
    have h₃ : 0 ≤ power γ b (v-p.1) p.2 := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_max_left _ _)
    have h₄ : 0 ≤ pairValue g ((1/2:ℝ) • (v+p.1)) (‖v-p.1‖ • p.2.val) := mul_nonneg (hg.2.1 _) (hg.2.1 _)
    change -(g v) * (power γ b (v-p.1) p.2 * g p.1) ≤
      power γ b (v-p.1) p.2 * (pairValue g ((1/2:ℝ) • (v+p.1)) (‖v-p.1‖ • p.2.val) - g v * g p.1)
    nlinarith [mul_nonneg h₃ h₄]
  rw [integral_const_mul] at h₂
  nlinarith [mul_le_mul_of_nonneg_left hKt (hg.2.1 v)]

/-- In a time `t` the density decreases at most by an exponential factor. -/
theorem path_floor (h : Ample γ b A) (h0 : ProbState f₀) (hf : conservative (power γ b) f₀ f) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ v, f₀ v * Real.exp (-(A * (2+‖v‖+energy f₀)) * t) ≤ f t v := by
  obtain ⟨hd,hfm,hst,heq⟩ := hf
  have hE0 := energy_nn h0.1
  let q (s : ℝ) (v : Vel) := hardQ (power γ b) (f s) v
  have hqm : Measurable (fun p : ℝ × Vel => q p.1 p.2) := hard_meas h.meas hfm
  let L (v : Vel) : ℝ := A * (2+‖v‖+energy f₀)
  have hLm : Measurable L := by unfold L; fun_prop
  let I (s : ℝ) (v : Vel) : ℝ := ∫ r in Ioc 0 s, q r v
  have hIm : Measurable (fun p : ℝ × Vel => I p.1 p.2) := by
    have h₁ : Measurable (fun x : (ℝ × Vel) × ℝ => (Ioc 0 x.1.1).indicator (fun r => q r x.1.2) x.2) := by
      have hs : MeasurableSet {x : (ℝ × Vel) × ℝ | 0 < x.2 ∧ x.2 ≤ x.1.1} :=
        (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
      have h₂ : Measurable (fun x : (ℝ × Vel) × ℝ => q x.2 x.1.2) := hqm.comp (by fun_prop : Measurable fun x : (ℝ × Vel) × ℝ => (x.2,x.1.2))
      convert h₂.indicator hs using 1
      funext x
      by_cases hx : 0 < x.2 ∧ x.2 ≤ x.1.1
      · rw [indicator_of_mem (show x ∈ {x : (ℝ × Vel) × ℝ | 0 < x.2 ∧ x.2 ≤ x.1.1} from hx),indicator_of_mem (show x.2 ∈ Ioc 0 x.1.1 from hx)]
      · rw [indicator_of_notMem (show x ∉ {x : (ℝ × Vel) × ℝ | 0 < x.2 ∧ x.2 ≤ x.1.1} from hx),indicator_of_notMem (show x.2 ∉ Ioc 0 x.1.1 from hx)]
    have h₃ := (h₁.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
    convert h₃ using 1
    funext p
    exact (integral_indicator measurableSet_Ioc).symm
  have hae : ∀ᵐ v : Vel, ∀ᵐ s ∂volume.restrict (Ioc 0 t), -(L v) * (f 0 v + I s v) ≤ q s v := by
    have hms : MeasurableSet {x : ℝ × Vel | -(L x.2) * (f 0 x.2 + I x.1 x.2) ≤ q x.1 x.2} := by
      have hf0 : Measurable (fun x : ℝ × Vel => f 0 x.2) := (hst 0 le_rfl).1.1.comp measurable_snd
      exact measurableSet_le ((hLm.comp measurable_snd).neg.mul (hf0.add hIm)) hqm
    refine (Measure.ae_ae_comm hms).mp ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    obtain ⟨a₁,a₂,a₃,a₄,_⟩ := hst s hs.1.le
    filter_upwards [a₄,heq s hs.1.le] with v v₁ v₂
    have h₁ := loss_floor h a₁ a₂ a₃ v₁
    have h₂ : f 0 v + I s v = f s v := by
      simp only [I,q]
      linarith [v₂.2]
    rw [h₂]
    exact h₁
  filter_upwards [hae,heq t ht,hd] with v v₁ v₂ v₃
  have hL0 : 0 ≤ L v := by have := h.nn; positivity
  have := decay_floor (a := f 0 v) ht v₂.1 hL0 v₁
  rw [← v₃]
  refine this.trans (le_of_eq ?_)
  linarith [v₂.2]

/-- The Gaussian lower bound from the time zero on, if it holds for positive times and for the initial state. -/
theorem floor_zero (h : Ample γ b A) (h0 : ProbState f₀) (hf : conservative (power γ b) f₀ f) (hg : HasGaussianFloor f₀)
    (hl : Floored f 1) : Floored f 0 := by
  obtain ⟨c₀,hc₀,C₀,hC₀,h₀⟩ := hg
  obtain ⟨c₁,hc₁,C₁,hC₁,h₁⟩ := hl
  have hA := h.nn
  have hE0 := energy_nn h0.1
  let c₂ := c₀ * Real.exp (-(A*(3+energy f₀)))
  have hc₂ : 0 < c₂ := by positivity
  refine ⟨min c₁ c₂,lt_min hc₁ hc₂,max C₁ (C₀+A),lt_max_of_lt_left hC₁,fun t ht => ?_⟩
  have hexp {C : ℝ} (hC : C ≤ max C₁ (C₀+A)) (v : Vel) : Real.exp (-(max C₁ (C₀+A))*‖v‖^2) ≤ Real.exp (-C*‖v‖^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hC) (sq_nonneg _))
  rcases le_total 1 t with h1|h1
  · filter_upwards [h₁ t h1] with v hv
    exact (mul_le_mul (min_le_left _ _) (hexp (le_max_left _ _) v) (Real.exp_pos _).le hc₁.le).trans hv
  · filter_upwards [path_floor h h0 hf ht,h₀] with v v₁ v₂
    refine (mul_le_mul (min_le_right _ _) (hexp (le_max_right _ _) v) (Real.exp_pos _).le hc₂.le).trans (le_trans ?_ v₁)
    have h₃ : c₀ * Real.exp (-C₀*‖v‖^2) * Real.exp (-(A * (2+‖v‖+energy f₀)) * t) ≤ f₀ v * Real.exp (-(A * (2+‖v‖+energy f₀)) * t) :=
      mul_le_mul_of_nonneg_right v₂ (Real.exp_pos _).le
    refine le_trans ?_ h₃
    simp only [c₂]
    rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc₀.le
    have h₄ : ‖v‖ ≤ 1+‖v‖^2 := by nlinarith [sq_nonneg (‖v‖-1),norm_nonneg v]
    have h₅ : 0 ≤ A * (2+‖v‖+energy f₀) := by positivity
    have h₆ : A * (2+‖v‖+energy f₀) * t ≤ A * (2+‖v‖+energy f₀) := mul_le_of_le_one_right h₅ h1
    have h₇ : A * ‖v‖ ≤ A * (1+‖v‖^2) := mul_le_mul_of_nonneg_left h₄ hA
    nlinarith

end Kinetic.Kac.Free
end
