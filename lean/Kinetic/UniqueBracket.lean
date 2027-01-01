module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.UniqueRate

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Unique

open Weak Graze Tail

variable {γ A a m Q : ℝ} {u g : Density}

/-- One particle from the solution and one from the comparison state. -/
def cross (u g : Density) (z : Pair) : ℝ := u (z.1 + (1/2:ℝ) • z.2) * g (z.1 - (1/2:ℝ) • z.2)

theorem cross_meas (hu : Measurable u) (hg : Measurable g) : Measurable (cross u g) := by
  have h₁ : Measurable (fun z : Pair => z.1 + (1/2:ℝ) • z.2) := by fun_prop
  have h₂ : Measurable (fun z : Pair => z.1 - (1/2:ℝ) • z.2) := by fun_prop
  exact (hu.comp h₁).mul (hg.comp h₂)

/-- Integrals of functions of both velocities in the coordinates of the pair. -/
theorem pair_product (F : Pair → ℝ) : (∫ z : Pair, F (z.1 + (1/2:ℝ) • z.2,z.1 - (1/2:ℝ) • z.2)) = ∫ z, F z :=
  coordinate_volume.integral_comp' F

theorem pair_product_int {F : Pair → ℝ} (h : Integrable F) :
    Integrable (fun z : Pair => F (z.1 + (1/2:ℝ) • z.2,z.1 - (1/2:ℝ) • z.2)) :=
  coordinate_volume.integrable_comp_of_integrable h

/-- The change of the sign of the relative velocity. -/
theorem flip_pair (F : Pair → ℝ) : (∫ z : Pair, F (z.1,-z.2)) = ∫ z, F z := by
  have h : MeasurePreserving (fun z : Pair => (z.1,-z.2)) (volume : Measure Pair) volume :=
    (MeasurePreserving.id (volume : Measure Vel)).prod (Measure.measurePreserving_neg (volume : Measure Vel))
  exact h.integral_comp ((MeasurableEquiv.refl Vel).prodCongr (MeasurableEquiv.neg Vel)).measurableEmbedding F

theorem flip_int {F : Pair → ℝ} (hi : Integrable F) : Integrable (fun z : Pair => F (z.1,-z.2)) := by
  have h : MeasurePreserving (fun z : Pair => (z.1,-z.2)) (volume : Measure Pair) volume :=
    (MeasurePreserving.id (volume : Measure Vel)).prod (Measure.measurePreserving_neg (volume : Measure Vel))
  exact h.integrable_comp_of_integrable hi

/-- A singular weight in the relative velocity against a function of one velocity. -/
theorem weight_one (hl : -4 ≤ γ) {f : Vel → ℝ} (hf : Integrable f) :
    Integrable (fun z : Pair => (Metric.ball (0:Vel) 1).indicator (fun k => ‖k‖^(γ+2)) z.2 * f (z.1 + (1/2:ℝ) • z.2)) ∧
    (∫ z : Pair, (Metric.ball (0:Vel) 1).indicator (fun k => ‖k‖^(γ+2)) z.2 * f (z.1 + (1/2:ℝ) • z.2)) =
      (∫ k, (Metric.ball (0:Vel) 1).indicator (fun k => ‖k‖^(γ+2)) k) * ∫ v, f v := by
  let μ := (Metric.ball (0:Vel) 1).indicator (fun k => ‖k‖^(γ+2))
  have hμ : Integrable μ := (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (power_ball (by linarith))
  let S : Pair ≃ᵐ Pair :=
    { toFun := fun z => (z.1 + (1/2:ℝ) • z.2,z.2)
      invFun := fun z => (z.1 - (1/2:ℝ) • z.2,z.2)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      measurable_toFun := by dsimp; fun_prop
      measurable_invFun := by dsimp; fun_prop }
  have hS : MeasurePreserving S (volume : Measure Pair) volume := by
    have h₁ : MeasurePreserving (fun z : Vel × Vel => (z.1,z.2 + (1/2:ℝ) • z.1))
        ((volume : Measure Vel).prod volume) ((volume : Measure Vel).prod volume) :=
      (MeasurePreserving.id (volume : Measure Vel)).skew_product (g := fun k c => c + (1/2:ℝ) • k) (by fun_prop)
        (ae_of_all _ fun k => (measurePreserving_add_right (volume : Measure Vel) ((1/2:ℝ) • k)).map_eq)
    exact (Measure.measurePreserving_swap.comp h₁).comp Measure.measurePreserving_swap
  have hp : Integrable (fun z : Pair => f z.1 * μ z.2) := hf.mul_prod hμ
  have e : (fun z : Pair => μ z.2 * f (z.1 + (1/2:ℝ) • z.2)) = fun z => (fun z : Pair => f z.1 * μ z.2) (S z) := by
    ext z
    exact mul_comm _ _
  change Integrable (fun z : Pair => μ z.2 * f (z.1 + (1/2:ℝ) • z.2)) ∧
    (∫ z : Pair, μ z.2 * f (z.1 + (1/2:ℝ) • z.2)) = _
  rw [e]
  refine ⟨hS.integrable_comp_of_integrable hp,?_⟩
  rw [hS.integral_comp' (fun z : Pair => f z.1 * μ z.2)]
  have := integral_prod_mul (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel)) f μ
  rw [show (∫ z : Pair, f z.1 * μ z.2) = _ from this,mul_comm]

theorem near_scalar {A x y s t k : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < s) (ht : 0 < t) (hsA : s ≤ A)
    (htA : t ≤ A) (hk : 0 ≤ k) (hk' : k ≤ 32*(s*t)) (he : x ≤ 2*s → y ≤ 2*t → k = x*y) :
    |k - x*t - y*s + s*t| ≤ ((if 2*s < x then 0 else |x-s|)^2 + (if 2*t < y then 0 else |y-t|)^2)/2 +
      20*(A*(if 2*s < x then x else 0) + A*(if 2*t < y then y else 0)) := by
  have a₁ : x*t ≤ A*x := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right htA hx
  have a₂ : y*s ≤ A*y := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hsA hy
  have a₃ : 0 ≤ x*t := by positivity
  have a₄ : 0 ≤ y*s := by positivity
  have a₅ : 0 < s*t := by positivity
  have s₁ := sq_nonneg |x-s|
  have s₂ := sq_nonneg |y-t|
  by_cases cV : 2*s < x <;> by_cases cW : 2*t < y
  · simp only [if_pos cV,if_pos cW]
    have b₁ : 2*(s*t) ≤ x*t := by have := mul_le_mul_of_nonneg_right cV.le ht.le; linarith
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · simp only [if_pos cV,if_neg cW]
    have b₁ : 2*(s*t) ≤ x*t := by have := mul_le_mul_of_nonneg_right cV.le ht.le; linarith
    have b₂ : y*s ≤ 2*(s*t) := by have := mul_le_mul_of_nonneg_right (not_lt.mp cW) hs.le; linarith
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · simp only [if_neg cV,if_pos cW]
    have b₁ : 2*(s*t) ≤ y*s := by have := mul_le_mul_of_nonneg_right cW.le hs.le; linarith
    have b₂ : x*t ≤ 2*(s*t) := by have := mul_le_mul_of_nonneg_right (not_lt.mp cV) ht.le; linarith
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · simp only [if_neg cV,if_neg cW]
    rw [he (not_lt.mp cV) (not_lt.mp cW),show x*y - x*t - y*s + s*t = (x-s)*(y-t) by ring,abs_mul]
    nlinarith [sq_nonneg (|x-s| - |y-t|)]

set_option maxHeartbeats 2000000 in
/-- The integral that remains after all cancellations is controlled by the relative entropy. -/
theorem bracket (hA : 0 < A) (ha : 0 < a) (hl : -4 ≤ γ) (hg : γ < 0) (m Q C : ℝ) (hQ : 0 ≤ Q) (hC : 0 ≤ C) :
    ∃ C', 0 ≤ C' ∧ ∀ u g, Below A a g → Admissible u → mass u ≤ m →
      Integrable (fun v => g v * InformationTheory.klFun (u v/g v)) → ∀ q : Pair → ℝ, Measurable q →
      (∀ᵐ z : Pair, |q z| ≤ Q * ‖z.2‖^(γ+2)) → (∀ᵐ z : Pair, q (z.1,-z.2) = q z) →
      (∫ z, binaryDensity g z * q z) = 0 →
      (∫ z, kept u g z * q z)/2 + C * (∫ z, dense u g z) - (∫ z, cross u g z * q z) ≤ C' * gap u g := by
  obtain ⟨C₁,hC₁,hmom⟩ := gap_moment hA ha m
  let ν := ∫ k : Vel, (Metric.ball (0:Vel) 1).indicator (fun k => ‖k‖^(γ+2)) k
  have hν : 0 ≤ ν := integral_nonneg fun k => indicator_nonneg (fun k _ => Real.rpow_nonneg (norm_nonneg _) _) k
  refine ⟨2*Q*C₁ + Q/2*(ν*(6*A) + 80*(A*(ν*12))) + C*(2*(12*|m|)),by positivity,
    fun u g hb hu hm hi q hqm hq hqe hq0 => ?_⟩
  have hga := hb.admissible hA ha
  have hgp := hb.pos
  have hw := pair_weight (γ := γ) hA ha hl hg hb
  have hk := kept_int hg hu hb.meas hgp hw
  obtain ⟨hL₁,hL₂⟩ := gap_large hb hu hi
  obtain ⟨hs₁,hs₂⟩ := gap_small hA ha hb hu hi
  have hgap : 0 ≤ gap u g := integral_nonneg (gap_point hb hu)
  have hum : Measurable u := hu.1
  have hgm := hb.meas
  have hgA : ∀ᵐ v, g v ≤ A := hb.le.mono fun v hv => hv.trans (mul_le_of_le_one_right hA.le
      (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha.le (sq_nonneg ‖v‖)])))
  let μ (z : Pair) := (Metric.ball (0:Vel) 1).indicator (fun k => ‖k‖^(γ+2)) z.2
  have hμ0 (z : Pair) : 0 ≤ μ z := indicator_nonneg (fun k _ => Real.rpow_nonneg (norm_nonneg _) _) _
  have hμm : Measurable μ := ((by fun_prop : Measurable fun k : Vel => ‖k‖^(γ+2)).indicator
    Metric.isOpen_ball.measurableSet).comp measurable_snd
  let V (z : Pair) := z.1 + (1/2:ℝ) • z.2
  let W (z : Pair) := z.1 - (1/2:ℝ) • z.2
  have hVm : Measurable V := by simp only [V]; fun_prop
  have hWm : Measurable W := by simp only [W]; fun_prop
  -- integrability of the crossed terms
  have hci : Integrable (fun z => ‖z.2‖^(γ+2) * cross u g z) := by
    have h₁ := (weight_one hl hu.2.2.1).1.const_mul A
    have h₂ : Integrable (fun z : Pair => (1+‖V z‖^2)*u (V z) * ((1+‖W z‖^2)*g (W z))) :=
      pair_product_int ((moment_int hu).mul_prod (moment_int hga))
    refine (h₁.add (h₂.const_mul 4)).mono' ((by fun_prop : Measurable fun z : Pair => ‖z.2‖^(γ+2)).mul
      (cross_meas hum hgm)).aestronglyMeasurable ?_
    filter_upwards [pair_ae hgA] with z hz
    have hp : 0 ≤ ‖z.2‖^(γ+2) := Real.rpow_nonneg (norm_nonneg _) _
    have hc : 0 ≤ cross u g z := mul_nonneg (hu.2.1 _) (hgp _).le
    rw [Real.norm_of_nonneg (mul_nonneg hp hc)]
    simp only [Pi.add_apply]
    have n₁ : 0 ≤ (1+‖V z‖^2)*u (V z) * ((1+‖W z‖^2)*g (W z)) :=
      mul_nonneg (mul_nonneg (by positivity) (hu.2.1 _)) (mul_nonneg (by positivity) (hgp _).le)
    by_cases hk1 : ‖z.2‖ < 1
    · rw [indicator_of_mem (by simpa using hk1)]
      have : ‖z.2‖^(γ+2) * cross u g z ≤ ‖z.2‖^(γ+2) * (u (V z) * A) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz.2 (hu.2.1 _)) hp
      simp only [V] at this
      linarith
    · have h₃ : ‖z.2‖^(γ+2) ≤ ‖z.2‖^2 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (not_lt.mp hk1) (by push_cast; linarith)
      have h₄ : ‖z.2‖^2 ≤ 4*((1+‖V z‖^2)*(1+‖W z‖^2)) := by
        have h₅ : z.2 = V z - W z := by simp only [V,W]; module
        have h₆ := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (V z) (W z)) 2
        rw [← h₅] at h₆
        nlinarith [sq_nonneg (‖V z‖-‖W z‖),mul_nonneg (sq_nonneg ‖V z‖) (sq_nonneg ‖W z‖)]
      rw [indicator_of_notMem (by simpa using hk1)]
      have := mul_le_mul_of_nonneg_right (h₃.trans h₄) hc
      calc ‖z.2‖^(γ+2) * cross u g z ≤ 4*((1+‖V z‖^2)*(1+‖W z‖^2)) * cross u g z := this
        _ = 4*((1+‖V z‖^2)*u (V z) * ((1+‖W z‖^2)*g (W z))) := by simp only [cross,V,W]; ring
        _ ≤ _ := by simp
  have hqi {F : Pair → ℝ} (hFm : Measurable F) (hF : Integrable (fun z => ‖z.2‖^(γ+2) * F z)) :
      Integrable (fun z => F z * q z) := by
    refine (hF.abs.const_mul Q).mono' (hFm.mul hqm).aestronglyMeasurable (hq.mono fun z hz => ?_)
    have hp : 0 ≤ ‖z.2‖^(γ+2) := Real.rpow_nonneg (norm_nonneg _) _
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left hz (abs_nonneg _)).trans (le_of_eq (by ring))
  have i₁ := hqi (kept_meas hum hgm) hk
  have i₂ := hqi (cross_meas hum hgm) hci
  have i₃ := hqi (binary_measurable hgm) hw
  -- the exchange of the two particles
  have hflip (z : Pair) : cross u g (z.1,-z.2) = u (W z) * g (V z) := by simp [cross,V,W,sub_eq_add_neg]
  have i₂' : Integrable (fun z => u (W z) * g (V z) * q z) := by
    refine (flip_int i₂).congr (hqe.mono fun z hz => ?_)
    simp only [hz,hflip]
  have e₂ : (∫ z, u (W z) * g (V z) * q z) = ∫ z, cross u g z * q z := by
    rw [← flip_pair (fun z => cross u g z * q z)]
    refine integral_congr_ae (hqe.mono fun z hz => ?_)
    simp only [hz,hflip]
  let E (z : Pair) := kept u g z - cross u g z - u (W z) * g (V z) + binaryDensity g z
  have iE : Integrable (fun z => E z * q z) := by
    refine (((i₁.sub i₂).sub i₂').add i₃).congr (ae_of_all _ fun z => ?_)
    simp only [E,Pi.add_apply,Pi.sub_apply]
    ring
  have hE : (∫ z, E z * q z) = (∫ z, kept u g z * q z) - 2*(∫ z, cross u g z * q z) := by
    have h₁ : (∫ z, E z * q z) = ∫ z, (((kept u g z * q z - cross u g z * q z) - u (W z) * g (V z) * q z) +
        binaryDensity g z * q z) := integral_congr_ae (ae_of_all _ fun z => by simp only [E]; ring)
    have j₁ : Integrable (fun z => kept u g z * q z - cross u g z * q z) := i₁.sub i₂
    have j₂ : Integrable (fun z => (kept u g z * q z - cross u g z * q z) - u (W z) * g (V z) * q z) := j₁.sub i₂'
    rw [h₁,integral_add j₂ i₃,integral_sub j₁ i₂',integral_sub i₁ i₂,e₂,hq0]
    ring
  -- the pointwise estimate
  let d (v : Vel) := |u v - g v|
  let far (z : Pair) := (1+‖V z‖^2)*d (V z)*d (W z) + d (V z)*((1+‖W z‖^2)*d (W z))
  let near (z : Pair) := μ z*small u g (V z)^2 + μ z*small u g (W z)^2 +
    40*(A*(μ z*large u g (V z)) + A*(μ z*large u g (W z)))
  have hpt : ∀ᵐ z : Pair, E z * q z ≤ 2*Q*far z + Q/2*near z := by
    filter_upwards [hq,pair_ae hgA] with z hz ⟨hzV,hzW⟩
    have hp : 0 ≤ ‖z.2‖^(γ+2) := Real.rpow_nonneg (norm_nonneg _) _
    have hdV : 0 ≤ d (V z) := abs_nonneg _
    have hdW : 0 ≤ d (W z) := abs_nonneg _
    have uV := hu.2.1 (V z)
    have uW := hu.2.1 (W z)
    have gV := hgp (V z)
    have gW := hgp (W z)
    have hfar : 0 ≤ far z := by simp only [far]; positivity
    have lV := large_nn (g := g) hu.2.1 (V z)
    have lW := large_nn (g := g) hu.2.1 (W z)
    have hm0 := hμ0 z
    have hnear : 0 ≤ near z := by simp only [near]; positivity
    have h₁ : E z * q z ≤ |E z| * (Q * ‖z.2‖^(γ+2)) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
    refine h₁.trans ?_
    by_cases hk1 : ‖z.2‖ < 1
    · have hμe : μ z = ‖z.2‖^(γ+2) := indicator_of_mem (by simpa using hk1) _
      have hsW := small_nn (u := u) (g := g) (W z)
      have hsV := small_nn (u := u) (g := g) (V z)
      have h₂ : |E z| ≤ (small u g (V z)^2 + small u g (W z)^2)/2 +
          20*(A*large u g (V z) + A*large u g (W z)) := by
        have kb := kept_bounds hu hgp z
        have hF : binaryDensity u z = u (V z) * u (W z) := rfl
        have hG : binaryDensity g z = g (V z) * g (W z) := rfl
        have k3 := kb.2.2 hk1
        rw [hG] at k3
        have hke (cV : u (V z) ≤ 2*g (V z)) (cW : u (W z) ≤ 2*g (W z)) : kept u g z = u (V z) * u (W z) := by
          have hp4 : binaryDensity u z/binaryDensity g z ≤ 16 := by
            rw [div_le_iff₀ (binary_pos hgp z),hF,hG]
            have := mul_le_mul cV cW uW (by positivity)
            nlinarith [mul_pos gV gW]
          unfold kept
          rw [if_pos hk1,cap_eq hp4,← hF]
          have := (binary_pos hgp z).ne'
          field_simp
        exact near_scalar uV uW gV gW hzV hzW kb.1 k3 hke
      have h₃ : |E z| * (Q * ‖z.2‖^(γ+2)) ≤ Q/2*near z := by
        rw [← hμe]
        have := mul_le_mul_of_nonneg_right h₂ (mul_nonneg hQ hm0)
        refine this.trans (le_of_eq ?_)
        simp only [near]
        ring
      have : 0 ≤ 2*Q*far z := by positivity
      linarith
    · have he : E z = (u (V z) - g (V z))*(u (W z) - g (W z)) := by
        have hke : kept u g z = u (V z) * u (W z) := if_neg hk1
        simp only [E]
        rw [hke,show binaryDensity g z = g (V z) * g (W z) from rfl,show cross u g z = u (V z) * g (W z) from rfl]
        ring
      have h₃ : ‖z.2‖^(γ+2) ≤ ‖z.2‖^2 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (not_lt.mp hk1) (by push_cast; linarith)
      have h₄ : ‖z.2‖^2 ≤ 2*((1+‖V z‖^2)+(1+‖W z‖^2)) := by
        have h₅ : z.2 = V z - W z := by simp only [V,W]; module
        have h₆ := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (V z) (W z)) 2
        rw [← h₅] at h₆
        nlinarith [sq_nonneg (‖V z‖-‖W z‖)]
      have h₅ : |E z| = d (V z) * d (W z) := by rw [he,abs_mul]
      have h₆ := mul_le_mul_of_nonneg_left (h₃.trans h₄) (mul_nonneg hQ (mul_nonneg hdV hdW))
      have : 0 ≤ Q/2*near z := by positivity
      rw [h₅]
      calc d (V z) * d (W z) * (Q * ‖z.2‖^(γ+2)) = Q*(d (V z) * d (W z)) * ‖z.2‖^(γ+2) := by ring
        _ ≤ Q*(d (V z) * d (W z)) * (2*((1+‖V z‖^2)+(1+‖W z‖^2))) := h₆
        _ = 2*Q*far z := by simp only [far]; ring
        _ ≤ _ := by linarith
  -- the integrals of the majorants
  have hd : Integrable d := (hu.2.2.1.sub hga.2.2.1).abs
  have hdw : Integrable (fun v => (1+‖v‖^2) * d v) := by
    refine ((moment_int hu).sub (moment_int hga)).abs.congr (ae_of_all _ fun v => ?_)
    simp only [Pi.sub_apply,d]
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity)]
  have f₁ := hdw.mul_prod hd
  have f₂ := hd.mul_prod hdw
  have hfi : Integrable far := (pair_product_int f₁).add (pair_product_int f₂)
  have hfe : (∫ z, far z) = 2*((∫ v, d v) * ∫ v, (1+‖v‖^2) * d v) := by
    have h₁ : (∫ z, far z) = _ := integral_add (pair_product_int f₁) (pair_product_int f₂)
    rw [h₁,pair_product (fun z : Pair => (1+‖z.1‖^2) * d z.1 * d z.2),pair_product (fun z : Pair => d z.1 * ((1+‖z.2‖^2) * d z.2))]
    have h₂ := integral_prod_mul (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel)) (fun v => (1+‖v‖^2) * d v) d
    have h₃ := integral_prod_mul (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel)) d (fun v => (1+‖v‖^2) * d v)
    rw [show (∫ z : Pair, (1+‖z.1‖^2) * d z.1 * d z.2) = _ from h₂,
      show (∫ z : Pair, d z.1 * ((1+‖z.2‖^2) * d z.2)) = _ from h₃]
    ring
  have second {f : Vel → ℝ} (hf : Integrable f) : Integrable (fun z => μ z * f (W z)) ∧
      (∫ z, μ z * f (W z)) = ν * ∫ v, f v := by
    obtain ⟨h₁,h₂⟩ := weight_one hl hf
    have he (z : Pair) : μ z * f (W z) = (fun z : Pair => (Metric.ball (0:Vel) 1).indicator (fun k => ‖k‖^(γ+2)) z.2 *
        f (z.1 + (1/2:ℝ) • z.2)) (z.1,-z.2) := by
      simp [μ,W,sub_eq_add_neg,indicator]
    simp_rw [he]
    exact ⟨flip_int h₁,(flip_pair _).trans h₂⟩
  obtain ⟨n₁,n₁'⟩ := weight_one hl hs₁
  obtain ⟨n₂,n₂'⟩ := second hs₁
  obtain ⟨n₃,n₃'⟩ := weight_one hl hL₁
  obtain ⟨n₄,n₄'⟩ := second hL₁
  have n₅ : Integrable (fun z => A*(μ z*large u g (V z)) + A*(μ z*large u g (W z))) :=
    (n₃.const_mul A).add (n₄.const_mul A)
  have n₆ : Integrable (fun z => μ z*small u g (V z)^2 + μ z*small u g (W z)^2) := n₁.add n₂
  have hni : Integrable near := n₆.add (n₅.const_mul 40)
  have hne : (∫ z, near z) = 2*(ν*∫ v, small u g v^2) + 80*(A*(ν*∫ v, large u g v)) := by
    have h₁ : (∫ z, near z) = _ := integral_add n₆ (n₅.const_mul 40)
    have h₂ : (∫ z, (μ z*small u g (V z)^2 + μ z*small u g (W z)^2)) = _ := integral_add n₁ n₂
    have h₃ : (∫ z, (A*(μ z*large u g (V z)) + A*(μ z*large u g (W z)))) = _ :=
      integral_add (n₃.const_mul A) (n₄.const_mul A)
    rw [h₁,integral_const_mul,h₂,h₃,integral_const_mul,integral_const_mul,n₁',n₂',n₄']
    rw [show (∫ z, μ z*large u g (V z)) = _ from n₃']
    ring
  -- the dense pairs
  have hdense : (∫ z, dense u g z) ≤ 2*(|m| * (12*gap u g)) := by
    have h₁ := hL₁.mul_prod hu.2.2.1
    have h₂ := hu.2.2.1.mul_prod hL₁
    have hle (z : Pair) : dense u g z ≤ large u g (V z) * u (W z) + u (V z) * large u g (W z) := by
      have uV := hu.2.1 (V z)
      have uW := hu.2.1 (W z)
      have gV := hgp (V z)
      have gW := hgp (W z)
      have lV := large_nn (g := g) hu.2.1 (V z)
      have lW := large_nn (g := g) hu.2.1 (W z)
      have h0 : 0 ≤ large u g (V z) * u (W z) + u (V z) * large u g (W z) := by positivity
      unfold dense
      split_ifs
      · refine max_le ?_ h0
        change u (V z) * u (W z) - 8*(g (V z) * g (W z)) ≤ _
        by_cases cV : 2*g (V z) < u (V z)
        · have : large u g (V z) = u (V z) := if_pos cV
          rw [this]
          have : 0 ≤ u (V z) * large u g (W z) := by positivity
          have : 0 < g (V z) * g (W z) := by positivity
          linarith
        · by_cases cW : 2*g (W z) < u (W z)
          · have : large u g (W z) = u (W z) := if_pos cW
            rw [this]
            have : 0 ≤ large u g (V z) * u (W z) := by positivity
            have : 0 < g (V z) * g (W z) := by positivity
            linarith
          · push Not at cV cW
            have := mul_le_mul cV cW uW (by positivity)
            have : 0 < g (V z) * g (W z) := by positivity
            nlinarith
      · exact h0
    have h₃ := integral_mono (dense_int hu hgm hgp) ((pair_product_int h₁).add (pair_product_int h₂)) hle
    have h₄ : (∫ z : Pair, (large u g (V z) * u (W z) + u (V z) * large u g (W z))) = 2*(mass u * ∫ v, large u g v) := by
      have h₅ : (∫ z : Pair, (large u g (V z) * u (W z) + u (V z) * large u g (W z))) = _ :=
        integral_add (pair_product_int h₁) (pair_product_int h₂)
      rw [h₅,pair_product (fun z : Pair => large u g z.1 * u z.2),pair_product (fun z : Pair => u z.1 * large u g z.2)]
      have h₂ := integral_prod_mul (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel)) (large u g) u
      have h₃ := integral_prod_mul (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel)) u (large u g)
      rw [show (∫ z : Pair, large u g z.1 * u z.2) = _ from h₂,show (∫ z : Pair, u z.1 * large u g z.2) = _ from h₃]
      unfold mass
      ring
    have h₅ : 0 ≤ ∫ v, large u g v := integral_nonneg (large_nn hu.2.1)
    have h₆ : mass u * (∫ v, large u g v) ≤ |m| * (12*gap u g) :=
      mul_le_mul (hm.trans (le_abs_self m)) hL₂ h₅ (abs_nonneg _)
    refine h₃.trans (h₄.le.trans ?_)
    linarith
  have hfinal := integral_mono_ae iE ((hfi.const_mul (2*Q)).add (hni.const_mul (Q/2))) hpt
  have hsum : (∫ z, (2*Q*far z + Q/2*near z)) = 2*Q*(∫ z, far z) + Q/2*∫ z, near z := by
    rw [integral_add (hfi.const_mul (2*Q)) (hni.const_mul (Q/2)),integral_const_mul,integral_const_mul]
  have hfinal' := hfinal.trans_eq hsum
  rw [hE,hfe,hne] at hfinal'
  have hm₁ := hmom u g hb hu hm hi
  have b₁ := mul_le_mul_of_nonneg_left hm₁ (by positivity : 0 ≤ 4*Q)
  have b₂ := mul_le_mul_of_nonneg_left hs₂ (by positivity : 0 ≤ Q*ν)
  have b₃ := mul_le_mul_of_nonneg_left hL₂ (by positivity : 0 ≤ Q*40*A*ν)
  have b₄ := mul_le_mul_of_nonneg_left hdense hC
  have b₅ : 0 ≤ Q*ν*A*gap u g := by positivity
  simp only [d] at hfinal'
  linarith

end Unique

end Kinetic
end
