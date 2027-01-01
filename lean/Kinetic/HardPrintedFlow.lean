module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.HardPrintedGain
public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed.Build
open Kac Kac.Flow

/-! A solution of Kac's master equation for each symmetric initial state: the collisions happen at the times of
a Poisson process whose rate depends only on the energy. -/

variable {n : ℕ} {B : Kernel} {A : ℝ}

theorem tsum_meas {X : Type*} [MeasurableSpace X] {f : ℕ → X → ℝ≥0∞} (h : ∀ k, Measurable (f k)) : Measurable fun x => ∑' k, f k x := by
  simp_rw [ENNReal.tsum_eq_iSup_nat]
  exact Measurable.iSup fun N => Finset.measurable_sum _ fun k _ => h k

/-- The probability of `k` events up to the time `t` at the rate `l`. -/
def pois (k : ℕ) (l t : ℝ) : ℝ := Real.exp (-(l*t)) * (l*t)^k / k.factorial

theorem pois_nn (k : ℕ) {l t : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t) : 0 ≤ pois k l t := by unfold pois; positivity

theorem pois_sum {l t : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t) : (∑' k, ENNReal.ofReal (pois k l t)) = 1 := by
  have h : HasSum (fun k => pois k l t) 1 := ProbabilityTheory.hasSum_one_poissonMeasure ⟨l*t,mul_nonneg hl ht⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => pois_nn k hl ht) h.summable,h.tsum_eq,ENNReal.ofReal_one]

theorem pois_cont (k : ℕ) (l : ℝ) : Continuous (pois k l) := by unfold pois; fun_prop

theorem pois_zero_deriv (l t : ℝ) : HasDerivAt (pois 0 l) (-l * pois 0 l t) t := by
  have h : HasDerivAt (fun t => Real.exp (-(l*t))) (Real.exp (-(l*t)) * -(l*1)) t := (((hasDerivAt_id t).const_mul l).neg).exp
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_ <;> simp only [pois] <;> simp; ring

theorem pois_succ_deriv (k : ℕ) (l t : ℝ) : HasDerivAt (pois (k+1) l) (l * pois k l t - l * pois (k+1) l t) t := by
  have h₁ : HasDerivAt (fun t => Real.exp (-(l*t))) (Real.exp (-(l*t)) * -(l*1)) t := (((hasDerivAt_id t).const_mul l).neg).exp
  have h₂ : HasDerivAt (fun t => (l*t)^(k+1)) (((k+1 : ℕ) : ℝ) * (l*t)^k * (l*1)) t := by
    have h₃ : HasDerivAt (fun t => l*t) (l*1) t := (hasDerivAt_id t).const_mul l
    exact h₃.fun_pow (k+1)
  refine ((h₁.mul h₂).div_const ((k+1).factorial : ℝ)).congr_deriv ?_
  have hf : ((k+1).factorial : ℝ) = ((k+1 : ℕ) : ℝ) * (k.factorial : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
  have h₀ : (k.factorial : ℝ) ≠ 0 := by positivity
  have h₃ : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [pois]
  rw [hf]
  field_simp
  ring

/-- The time that is spent with `k` events. -/
def stay (k : ℕ) (l t : ℝ) : ℝ≥0∞ := ∫⁻ s in Ioc 0 t, ENNReal.ofReal (pois k l s)

theorem stay_eq (k : ℕ) {l t : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t) : stay k l t = ENNReal.ofReal (∫ s in (0:ℝ)..t, pois k l s) := by
  rw [stay,intervalIntegral.integral_of_le ht,ofReal_integral_eq_lintegral_ofReal]
  · exact ((pois_cont k l).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact pois_nn k hl hs.1.le

theorem stay_nn (k : ℕ) {l t : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t) : 0 ≤ ∫ s in (0:ℝ)..t, pois k l s :=
  intervalIntegral.integral_nonneg ht fun s hs => pois_nn k hl hs.1

theorem stay_zero {l t : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t) : ENNReal.ofReal (pois 0 l t) + ENNReal.ofReal l * stay 0 l t = 1 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => pois_zero_deriv l s)
    ((continuous_const.mul (pois_cont 0 l)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  have h0 : pois 0 l 0 = 1 := by simp [pois]
  rw [stay_eq 0 hl ht,← ENNReal.ofReal_mul hl,← ENNReal.ofReal_add (pois_nn 0 hl ht) (mul_nonneg hl (stay_nn 0 hl ht)),
    ← ENNReal.ofReal_one]
  congr 1
  linarith

theorem stay_succ (k : ℕ) {l t : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t) :
    ENNReal.ofReal (pois (k+1) l t) + ENNReal.ofReal l * stay (k+1) l t = ENNReal.ofReal l * stay k l t := by
  have c₁ : IntervalIntegrable (fun s => l * pois k l s) volume 0 t := (continuous_const.mul (pois_cont k l)).intervalIntegrable _ _
  have c₂ : IntervalIntegrable (fun s => l * pois (k+1) l s) volume 0 t := (continuous_const.mul (pois_cont (k+1) l)).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => pois_succ_deriv k l s) (c₁.sub c₂)
  rw [intervalIntegral.integral_sub c₁ c₂,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  have h0 : pois (k+1) l 0 = 0 := by simp [pois]
  rw [stay_eq _ hl ht,stay_eq _ hl ht,← ENNReal.ofReal_mul hl,← ENNReal.ofReal_mul hl,
    ← ENNReal.ofReal_add (pois_nn _ hl ht) (mul_nonneg hl (stay_nn _ hl ht))]
  congr 1
  linarith

/-- The rate of the Poisson process as a function of the energy. -/
def speed (n : ℕ) (A x : ℝ) : ℝ := (2*A*((n:ℝ)+2)^2+1) * (1 + max x 0)

theorem speed_pos (hA : 0 ≤ A) (x : ℝ) : 0 < speed n A x := by
  unfold speed
  have := le_max_right x 0
  positivity

theorem speed_meas : Measurable (speed n A) := by unfold speed; fun_prop

/-- The part of the events that are not collisions. -/
def idle (B : Kernel) (A : ℝ) (V : State (n+2)) : ℝ≥0∞ := ENNReal.ofReal (speed n A (heat V)) - gainE B (fun _ => 1) V

theorem rate_le (hB : Rate B A) (V : State (n+2)) : gainE B (fun _ => 1) V ≤ ENNReal.ofReal (speed n A (heat V)) := by
  have := total_bound hB V
  rwa [← max_eq_left (heat_nn V)] at this

theorem rate_idle (hB : Rate B A) (V : State (n+2)) :
    gainE B (fun _ => 1) V + idle B A V = ENNReal.ofReal (speed n A (heat V)) := add_tsub_cancel_of_le (rate_le hB V)

theorem idle_meas (hB : Rate B A) : Measurable (idle B A : State (n+2) → ℝ≥0∞) :=
  ((speed_meas.comp heat_meas).ennreal_ofReal).sub (gainE_meas hB measurable_const)

/-- The state after `k` events. -/
def steps (B : Kernel) (A : ℝ) (q : State (n+2) → ℝ≥0∞) : ℕ → State (n+2) → ℝ≥0∞
  | 0 => q
  | k+1 => fun V => (gainE B (steps B A q k) V + idle B A V * steps B A q k V) * (ENNReal.ofReal (speed n A (heat V)))⁻¹

theorem steps_meas (hB : Rate B A) {q : State (n+2) → ℝ≥0∞} (hq : Measurable q) (k : ℕ) : Measurable (steps B A q k) := by
  induction k with
  | zero => exact hq
  | succ k ih =>
    exact ((gainE_meas hB ih).add ((idle_meas hB).mul ih)).mul ((speed_meas.comp heat_meas).ennreal_ofReal).inv

theorem steps_perm (hB : Rate B A) {q : State (n+2) → ℝ≥0∞} (hs : ∀ (π : Equiv.Perm (Fin (n+2))) V, q (V ∘ π) = q V) (k : ℕ)
    (π : Equiv.Perm (Fin (n+2))) (V : State (n+2)) : steps B A q k (V ∘ π) = steps B A q k V := by
  induction k generalizing π V with
  | zero => exact hs π V
  | succ k ih =>
    have h₁ : idle B A (V ∘ π) = idle B A V := by
      unfold idle
      rw [heat_perm,gainE_perm fun _ _ => rfl]
    simp only [steps]
    rw [gainE_perm ih,h₁,ih,heat_perm]

theorem step_mul (hB : Rate B A) (q : State (n+2) → ℝ≥0∞) (k : ℕ) (V : State (n+2)) :
    ENNReal.ofReal (speed n A (heat V)) * steps B A q (k+1) V = gainE B (steps B A q k) V + idle B A V * steps B A q k V := by
  have h0 : ENNReal.ofReal (speed n A (heat V)) ≠ 0 := (ENNReal.ofReal_pos.mpr (speed_pos hB.pos _)).ne'
  simp only [steps]
  rw [mul_comm,mul_assoc,ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top,mul_one]

/-- The integral against a function of the energy does not change. -/
theorem steps_total (hB : Rate B A) {q : State (n+2) → ℝ≥0∞} (hq : Measurable q) (k : ℕ) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    (∫⁻ V, h (heat V) * steps B A q k V) = ∫⁻ V, h (heat V) * q V := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    let g := steps B A q k
    have hg : Measurable g := steps_meas hB hq k
    let h' (x : ℝ) : ℝ≥0∞ := h x * (ENNReal.ofReal (speed n A x))⁻¹
    have hh' : Measurable h' := hh.mul speed_meas.ennreal_ofReal.inv
    have hhm : Measurable fun V : State (n+2) => h' (heat V) := hh'.comp heat_meas
    have hone : Measurable (gainE B (fun _ => 1) : State (n+2) → ℝ≥0∞) := gainE_meas hB measurable_const
    calc (∫⁻ V, h (heat V) * steps B A q (k+1) V) = ∫⁻ V, (h' (heat V) * gainE B g V + h' (heat V) * (idle B A V * g V)) := by
          refine lintegral_congr fun V => ?_
          simp only [steps,h',g]
          ring
      _ = (∫⁻ V, h' (heat V) * (gainE B (fun _ => 1) V * g V)) + ∫⁻ V, h' (heat V) * (idle B A V * g V) := by
          have m₁ : Measurable fun V => h' (heat V) * gainE B g V := hhm.mul (gainE_meas hB hg)
          rw [lintegral_add_left m₁,exchange_all hB hh' hg]
      _ = ∫⁻ V, h (heat V) * g V := by
          have m₁ : Measurable fun V => h' (heat V) * (gainE B (fun _ => 1) V * g V) := hhm.mul (hone.mul hg)
          rw [← lintegral_add_left m₁]
          refine lintegral_congr fun V => ?_
          have h0 : ENNReal.ofReal (speed n A (heat V)) ≠ 0 := (ENNReal.ofReal_pos.mpr (speed_pos hB.pos _)).ne'
          rw [← mul_add,← add_mul,rate_idle hB]
          simp only [h']
          rw [show h (heat V) * (ENNReal.ofReal (speed n A (heat V)))⁻¹ * (ENNReal.ofReal (speed n A (heat V)) * g V) =
            h (heat V) * ((ENNReal.ofReal (speed n A (heat V)))⁻¹ * ENNReal.ofReal (speed n A (heat V))) * g V by ring,
            ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top,mul_one]
      _ = _ := ih hh

/-- The law at the time `t`. -/
def law (B : Kernel) (A : ℝ) (q : State (n+2) → ℝ≥0∞) (t : ℝ) (V : State (n+2)) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (pois k (speed n A (heat V)) t) * steps B A q k V

theorem pois_joint (k : ℕ) : Measurable fun x : ℝ × State (n+2) => ENNReal.ofReal (pois k (speed n A (heat x.2)) x.1) := by
  have h₁ : Measurable fun x : ℝ × State (n+2) => speed n A (heat x.2) := speed_meas.comp (heat_meas.comp measurable_snd)
  have h₂ : Measurable fun x : ℝ × State (n+2) => speed n A (heat x.2) * x.1 := h₁.mul measurable_fst
  unfold pois
  exact (((h₂.neg.exp).mul (h₂.pow_const k)).div_const _).ennreal_ofReal

theorem pois_state (k : ℕ) (t : ℝ) : Measurable fun V : State (n+2) => ENNReal.ofReal (pois k (speed n A (heat V)) t) := by
  have h₁ : Measurable fun V : State (n+2) => speed n A (heat V) * t := (speed_meas.comp heat_meas).mul_const t
  unfold pois
  exact (((h₁.neg.exp).mul (h₁.pow_const k)).div_const _).ennreal_ofReal

theorem law_meas (hB : Rate B A) {q : State (n+2) → ℝ≥0∞} (hq : Measurable q) : Measurable fun x : ℝ × State (n+2) => law B A q x.1 x.2 :=
  tsum_meas fun k => (pois_joint k).mul ((steps_meas hB hq k).comp measurable_snd)

theorem law_zero (B : Kernel) (A : ℝ) (q : State (n+2) → ℝ≥0∞) (V : State (n+2)) : law B A q 0 V = q V := by
  unfold law
  rw [tsum_eq_single 0 fun k hk => by simp [pois,hk]]
  simp [pois,steps]

theorem law_total (hB : Rate B A) {q : State (n+2) → ℝ≥0∞} (hq : Measurable q) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ V, law B A q t V) = ∫⁻ V, q V := by
  have hm (k) : Measurable fun V : State (n+2) => ENNReal.ofReal (pois k (speed n A (heat V)) t) := pois_state k t
  have hp (k) : Measurable fun x : ℝ => ENNReal.ofReal (pois k (speed n A x) t) := by
    have h₂ : Measurable fun x : ℝ => speed n A x * t := speed_meas.mul_const t
    unfold pois
    exact (((h₂.neg.exp).mul (h₂.pow_const k)).div_const _).ennreal_ofReal
  unfold law
  have m₁ (k) : Measurable fun V => ENNReal.ofReal (pois k (speed n A (heat V)) t) * steps B A q k V := (hm k).mul (steps_meas hB hq k)
  have m₂ (k) : Measurable fun V => ENNReal.ofReal (pois k (speed n A (heat V)) t) * q V := (hm k).mul hq
  rw [lintegral_tsum fun k => (m₁ k).aemeasurable]
  have h₁ (k) : (∫⁻ V, ENNReal.ofReal (pois k (speed n A (heat V)) t) * steps B A q k V) =
      ∫⁻ V, ENNReal.ofReal (pois k (speed n A (heat V)) t) * q V := steps_total hB hq k (hp k)
  simp_rw [h₁]
  rw [← lintegral_tsum fun k => (m₂ k).aemeasurable]
  refine lintegral_congr fun V => ?_
  rw [ENNReal.tsum_mul_right,pois_sum (speed_pos hB.pos _).le ht,one_mul]

theorem law_perm (hB : Rate B A) {q : State (n+2) → ℝ≥0∞} (hs : ∀ (π : Equiv.Perm (Fin (n+2))) V, q (V ∘ π) = q V) (t : ℝ)
    (π : Equiv.Perm (Fin (n+2))) (V : State (n+2)) : law B A q t (V ∘ π) = law B A q t V := by
  unfold law
  simp_rw [heat_perm,steps_perm hB hs]

theorem law_gain (hB : Rate B A) {q : State (n+2) → ℝ≥0∞} (hq : Measurable q) (t : ℝ) (V : State (n+2)) :
    gainE B (law B A q t) V = ∑' k, ENNReal.ofReal (pois k (speed n A (heat V)) t) * gainE B (steps B A q k) V := by
  have hm (k) : Measurable fun V : State (n+2) => ENNReal.ofReal (pois k (speed n A (heat V)) t) := pois_state k t
  have h₁ := gainE_tsum hB (fun k => (hm k).mul (steps_meas hB hq k)) V
  refine h₁.trans (tsum_congr fun k => ?_)
  exact gainE_pull (h := fun x => ENNReal.ofReal (pois k (speed n A x) t)) (fun _ => ENNReal.ofReal_ne_top) _ V

theorem gain_joint (hB : Rate B A) {q : State (n+2) → ℝ≥0∞} (hq : Measurable q) :
    Measurable fun x : ℝ × State (n+2) => gainE B (law B A q x.1) x.2 := by
  simp_rw [law_gain hB hq]
  exact tsum_meas fun k => (pois_joint k).mul ((gainE_meas hB (steps_meas hB hq k)).comp measurable_snd)

/-- The equation at every state, without subtractions. -/
theorem law_equation (hB : Rate B A) {q : State (n+2) → ℝ≥0∞} (hq : Measurable q) {t : ℝ} (ht : 0 ≤ t) (V : State (n+2)) :
    law B A q t V + ENNReal.ofReal (speed n A (heat V)) * (∫⁻ s in Ioc 0 t, law B A q s V) =
      q V + ((∫⁻ s in Ioc 0 t, gainE B (law B A q s) V) + idle B A V * ∫⁻ s in Ioc 0 t, law B A q s V) := by
  let l := speed n A (heat V)
  have hl : 0 ≤ l := (speed_pos hB.pos _).le
  let g (k : ℕ) := steps B A q k V
  have hp (k) : Measurable fun s : ℝ => ENNReal.ofReal (pois k l s) := (pois_cont k l).measurable.ennreal_ofReal
  have e₁ : (∫⁻ s in Ioc 0 t, law B A q s V) = ∑' k, stay k l t * g k := by
    unfold law
    rw [lintegral_tsum fun k => ((hp k).mul_const _).aemeasurable]
    exact tsum_congr fun k => lintegral_mul_const _ (hp k)
  have e₂ : (∫⁻ s in Ioc 0 t, gainE B (law B A q s) V) = ∑' k, stay k l t * gainE B (steps B A q k) V := by
    simp_rw [law_gain hB hq]
    rw [lintegral_tsum fun k => ((hp k).mul_const _).aemeasurable]
    exact tsum_congr fun k => lintegral_mul_const _ (hp k)
  have e₃ : (∑' k, stay k l t * gainE B (steps B A q k) V) + idle B A V * ∑' k, stay k l t * g k =
      ∑' k, ENNReal.ofReal l * stay k l t * g (k+1) := by
    rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_add]
    refine tsum_congr fun k => ?_
    have := step_mul hB q k V
    calc _ = stay k l t * (gainE B (steps B A q k) V + idle B A V * steps B A q k V) := by simp only [g]; ring
      _ = _ := by rw [← this]; simp only [g,l]; ring
  rw [e₁,e₂,e₃]
  have e₄ : law B A q t V + ENNReal.ofReal l * (∑' k, stay k l t * g k) =
      ∑' k, (ENNReal.ofReal (pois k l t) + ENNReal.ofReal l * stay k l t) * g k := by
    unfold law
    rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_add]
    exact tsum_congr fun k => by simp only [g,l]; ring
  rw [e₄,tsum_eq_zero_add' ENNReal.summable,stay_zero hl ht,one_mul]
  congr 1
  exact tsum_congr fun k => by rw [stay_succ k hl ht]

end Kinetic.Printed.Build
end
