module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Claims
public import Kinetic.Polar
public import Kinetic.WorkMeas
public import Kinetic.MobilityMeas
public import Kinetic.PairMeas
public import Kinetic.IntegrateTime
public import Kinetic.IntegratePolar
public import Kinetic.FluxZero
public import Kinetic.SqrtScaled

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def residual (B : Kernel) (f : Path) (U : Flux) : Flux := U - naturalFlux B f

def mobility (B : Kernel) (f : Path) (t : ℝ) (z : Collision) : ℝ :=
  rateAt B z * logMean (incoming (f t) z) (outgoing (f t) z)

def cost (B : Kernel) (f : Path) (U : Flux) : ℝ → Collision → ℝ≥0∞ :=
  fun t z => quadratic (U t z) (mobility B f t z)

def heat (B : Kernel) (f : Path) : ℝ → Collision → ℝ≥0∞ :=
  fun t z => diss (rateAt B z) (incoming (f t) z) (outgoing (f t) z)

def work (f : Path) (U : Flux) : ℝ → Collision → ℝ≥0∞ :=
  fun t z => logWork (U t z) (incoming (f t) z) (outgoing (f t) z)

def avg (g : ℝ → Collision → ℝ≥0∞) (t : ℝ) :=
  (∫⁻ z, g t z ∂collisionLaw) / 4

theorem measurable_avg {g : ℝ → Collision → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) : Measurable (avg g) := by
  letI := collision_sigma_finite
  exact (Measurable.lintegral_prod_right (ν := collisionLaw) hg).div_const (4 : ℝ≥0∞)

theorem input_slice {α : Type} [MeasurableSpace α] {v : ℝ → Collision → α}
    (h : Measurable (Function.uncurry v)) (t : ℝ) : Measurable (v t) :=
  h.comp (measurable_const.prodMk measurable_id)

section
variable {γ : ℝ} {b : ℝ → ℝ} {f : Path} {U : Flux} {T : ℝ}

theorem measurable_cost (hb : Angular b) (hf : Measurable (Function.uncurry f))
    (hu : Measurable (Function.uncurry U)) :
    Measurable (Function.uncurry (cost (power γ b) f U)) := by
  obtain ⟨hr, hx, hy⟩ := joint_inputs (γ := γ) hb.1 hf
  exact measurable_action_density hu (measurable_mobility hr hx hy)

theorem measurable_heat (hb : Angular b) (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (heat (power γ b) f)) := by
  obtain ⟨hr, hx, hy⟩ := joint_inputs (γ := γ) hb.1 hf
  exact measurable_diss hr hx hy

theorem measurable_power_work (hb : Angular b) (hf : Measurable (Function.uncurry f))
    (hu : Measurable (Function.uncurry U)) :
    Measurable (Function.uncurry (work f U)) := by
  obtain ⟨_, hx, hy⟩ := joint_inputs (γ := (0:ℝ)) hb.1 hf
  exact measurable_work hu hx hy

theorem residual_zero_iff (hb : Angular b) (h : CurveB (power γ b) f U T) :
    total (actionPath (power γ b) f (residual (power γ b) f U)) 0 T = 0 ↔
      CanonicalB (power γ b) f U T := by
  have hf := h.1.2.1
  have hu := h.2.1
  have hm : Measurable (Function.uncurry (residual (power γ b) f U)) :=
    hu.sub (natural_measurable hb.1 hf)
  obtain ⟨hr, hx, hy⟩ := joint_inputs (γ := γ) hb.1 hf
  have hw : Measurable (Function.uncurry (mobility (power γ b) f)) :=
    measurable_mobility hr hx hy
  have hm' : Measurable (actionPath (power γ b) f (residual (power γ b) f U)) :=
    measurable_avg (measurable_cost hb hf hm)
  unfold total
  rw [lintegral_eq_zero_iff hm']
  unfold CanonicalB
  apply eventually_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have nn := (h.1.2.2.1 t (Ioc_subset_Icc_self ht)).2.1
  have pos (z : Collision) : 0 ≤ mobility (power γ b) f t z :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_max_left _ _))
      (mean_nonneg (mul_nonneg (nn _) (nn _)) (mul_nonneg (nn _) (nn _)))
  change ((∫⁻ z, quadratic (residual (power γ b) f U t z) (mobility (power γ b) f t z)
    ∂collisionLaw) / 4 = 0) ↔ _
  rw [div_eq_mul_inv, mul_eq_zero, integrated_zero (input_slice hm t) (input_slice hw t) pos]
  simp [residual, Filter.EventuallyEq, sub_eq_zero]

end

theorem integrated_collision_gap {γ T : ℝ} {b : ℝ → ℝ} {f : Path} {U : Flux}
    (hb : Angular b) (h : CurveB (power γ b) f U T) :
    2 * workB f U 0 T + total (actionPath (power γ b) f (residual (power γ b) f U)) 0 T =
      total (actionPath (power γ b) f U) 0 T + total (productionB (power γ b) ∘ f) 0 T +
        2 * workB f (-U) 0 T := by
  have hf := h.1.2.1
  have hu := h.2.1
  have hv : Measurable (Function.uncurry (-U)) := hu.neg
  have hw : Measurable (Function.uncurry (residual (power γ b) f U)) :=
    hu.sub (natural_measurable hb.1 hf)
  have ma := measurable_cost (γ := γ) hb hf hu
  have md := measurable_heat (γ := γ) hb hf
  have mr := measurable_cost (γ := γ) hb hf hw
  have mp := measurable_power_work hb hf hu
  have mn := measurable_power_work hb hf hv
  refine integrated_time (μ := volume.restrict (Ioc 0 T))
    (measurable_avg mp) (measurable_avg mn) (measurable_avg ma)
      (measurable_avg md) (measurable_avg mr) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  refine integrated_polar (μ := collisionLaw) (input_slice mp t) (input_slice mn t)
    (input_slice ma t) (input_slice md t) (input_slice mr t) ?_
  have nn := (h.1.2.2.1 t (Ioc_subset_Icc_self ht)).2.1
  filter_upwards with z
  exact polar_drop (u := U t z) (b := rateAt (power γ b) z)
    (x := incoming (f t) z) (y := outgoing (f t) z)
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_max_left _ _))
    (mul_nonneg (nn _) (nn _)) (mul_nonneg (nn _) (nn _))

theorem slope_of_chain {γ T : ℝ} {b : ℝ → ℝ}
    (ht : 0 < T) (hb : Angular b) (chain : ChainRuleB (power γ b) T) :
    SharpB (power γ b) T := by
  intro f U h h0
  let B := power γ b
  let D := productionB B ∘ f
  let A := actionPath B f U
  have hmA : Measurable A := measurable_avg (measurable_cost hb h.1.2.1 h.2.1)
  have hmD : Measurable D := measurable_avg (measurable_heat hb h.1.2.1)
  have finite_case (hd : total D 0 T < ⊤) (ha : total A 0 T < ⊤) :
      EntropyFinite (f T) ∧
      let gap := entropy (f T) - entropy (f 0) +
        ((total D 0 T).toReal + (total A 0 T).toReal) / 2
      0 ≤ gap ∧ (gap = 0 ↔ CanonicalB B f U T) := by
    have hx : CrossFinite B f U T := sqrt_time_product hmA hmD ha hd
    have c := chain f U h hx ⟨0, ⟨le_rfl, ht.le⟩, h0⟩
    obtain ⟨hp, hn, he⟩ := c.2 0 T le_rfl ht le_rfl
    have gp := gap_of_polar ha hd hp hn (integrated_collision_gap hb h)
    refine ⟨c.1 T ⟨ht.le, le_rfl⟩, ?_⟩
    dsimp only
    rw [he]
    exact ⟨gp.1, gp.2.trans (residual_zero_iff hb h)⟩
  refine ⟨fun good => (finite_case good.2.1 good.2.2).2.1, ?_⟩
  constructor
  · rintro ⟨⟨_, hd, ha⟩, he⟩
    exact ⟨hd, (finite_case hd ha).2.2.mp he⟩
  · rintro ⟨hd, hc⟩
    have eq : total A 0 T = total D 0 T := by
      apply lintegral_congr_ae
      filter_upwards [hc, ae_restrict_mem measurableSet_Ioc] with t he ht'
      change actionB B (f t) (U t) = productionB B (f t)
      rw [← action_naturalFlux B f t (h.1.2.2.1 t (Ioc_subset_Icc_self ht')).2.1]
      unfold actionB
      congr 1
      apply lintegral_congr_ae
      filter_upwards [he] with z hz
      rw [hz]
    have ha : total A 0 T < ⊤ := eq.trans_lt hd
    have hf := finite_case hd ha
    exact ⟨⟨hf.1, hd, ha⟩, hf.2.2.mpr hc⟩

theorem thmSlope_of_thmChain (hc : thmChain) : thmSlope := by
  intro γ hlo hhi b hb T ht
  exact slope_of_chain ht hb (hc γ hlo hhi b hb T ht)
end Kinetic
end
