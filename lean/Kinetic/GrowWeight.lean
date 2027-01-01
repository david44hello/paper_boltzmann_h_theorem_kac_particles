module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GrowCut
public import Kinetic.UniqueBracket

@[expose] public section
noncomputable section
open MeasureTheory Filter Set InformationTheory
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Grow

open Unique Weak Graze Tail

variable {γ : ℝ} {q : ℕ}

/-- The weight of one velocity. -/
def lift (v : Vel) : ℝ := 1+‖v‖

theorem lift_one (v : Vel) : 1 ≤ lift v := by unfold lift; linarith [norm_nonneg v]
theorem lift_pos (v : Vel) : 0 < lift v := zero_lt_one.trans_le (lift_one v)
theorem lift_meas : Measurable lift := by unfold lift; fun_prop
theorem lift_cont : Continuous lift := by unfold lift; fun_prop

/-- Two particles are close if this number is less than one. -/
def room (q : ℕ) (z : Pair) : ℝ := (1+‖z.1‖^2)^(4*q)*‖z.2‖^2

theorem room_meas (q : ℕ) : Measurable (room q) := by unfold room; fun_prop

/-- The singular weight of the close pairs. -/
def sing (k : Vel) : ℝ := (Metric.ball (0:Vel) 1).indicator (fun k => ‖k‖^(-5/2:ℝ)) k

theorem sing_nn (k : Vel) : 0 ≤ sing k := indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) k
theorem sing_meas : Measurable sing :=
  (by fun_prop : Measurable fun k : Vel => ‖k‖^(-5/2:ℝ)).indicator Metric.isOpen_ball.measurableSet
theorem sing_int : Integrable sing :=
  (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (power_ball (by norm_num))
theorem sing_in {k : Vel} (h : ‖k‖ < 1) : sing k = ‖k‖^(-5/2:ℝ) := indicator_of_mem (by simpa using h) _
theorem sing_neg (k : Vel) : sing (-k) = sing k := by simp [sing,indicator]

/-- The two velocities of a pair. -/
def left (z : Pair) : Vel := z.1 + (1/2:ℝ) • z.2
def right (z : Pair) : Vel := z.1 - (1/2:ℝ) • z.2

theorem left_meas : Measurable left := by unfold left; fun_prop
theorem right_meas : Measurable right := by unfold right; fun_prop

theorem size_le (z : Pair) : size z ≤ 2*lift (left z)*lift (right z) := by
  have h₁ : z.1 = (1/2:ℝ) • (left z + right z) := by simp only [left,right]; module
  have h₂ : z.2 = left z - right z := by simp only [left,right]; module
  have h₃ : ‖z.1‖ ≤ (‖left z‖+‖right z‖)/2 := by
    conv_lhs => rw [h₁]
    rw [half_norm]
    linarith [norm_add_le (left z) (right z)]
  have h₄ : ‖z.2‖ ≤ ‖left z‖+‖right z‖ := by
    conv_lhs => rw [h₂]
    exact norm_sub_le _ _
  unfold size lift
  nlinarith [mul_nonneg (norm_nonneg (left z)) (norm_nonneg (right z)),norm_nonneg (left z),norm_nonneg (right z)]

theorem size_power (z : Pair) (n : ℕ) : size z^n ≤ 2^n*(lift (left z)^n*lift (right z)^n) := by
  have h₁ := pow_le_pow_left₀ (by linarith [size_one z]) (size_le z) n
  rw [mul_pow,mul_pow] at h₁
  linarith

theorem room_small {z : Pair} (h : room q z < 1) : ‖z.2‖ < 1 := by
  by_contra hn
  have h₁ := one_le_pow₀ (not_lt.mp hn) (n := 2)
  have h₂ : 1 ≤ (1+‖z.1‖^2)^(4*q) := one_le_pow₀ (by linarith [sq_nonneg ‖z.1‖])
  have := one_le_mul_of_one_le_of_one_le h₂ h₁
  unfold room at h
  linarith

/-- The weights at a close pair. -/
theorem close_weight (hl : -4 ≤ γ) {z : Pair} (h : room q z < 1) (hz : 0 < ‖z.2‖) :
    size z^q*‖z.2‖^(γ+2) ≤ 3^q*sing z.2 ∧ size z^q ≤ 3^q*sing z.2 := by
  have h1 := room_small h
  rw [sing_in h1]
  set t := ‖z.2‖
  set X := (1+‖z.1‖^2)^q
  have hX : 1 ≤ X := one_le_pow₀ (by linarith [sq_nonneg ‖z.1‖])
  have h₁ : X^4*t^2 < 1 := by
    have : room q z = X^4*t^2 := by unfold room; rw [mul_comm 4 q,pow_mul]
    rwa [this] at h
  have h₂ : X^2*t ≤ 1 := by
    by_contra hn
    push Not at hn
    have := one_lt_pow₀ hn (n := 2) (by norm_num)
    have e : (X^2*t)^2 = X^4*t^2 := by ring
    linarith
  have hp : 0 < t^(-1/2:ℝ) := Real.rpow_pos_of_pos hz _
  have h₃ : (t^(-1/2:ℝ))^2 = t⁻¹ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hz.le]
    norm_num
    exact Real.rpow_neg_one t
  have h₄ : X ≤ t^(-1/2:ℝ) := by
    refine le_of_sq_le_sq ?_ hp.le
    rw [h₃,← one_div,le_div_iff₀ hz]
    exact h₂
  have h₅ : size z^q ≤ 3^q*X := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by linarith [size_one z]) ?_ q
    unfold size
    change 1+‖z.1‖+t ≤ _
    nlinarith [sq_nonneg (‖z.1‖-1)]
  have h₆ : size z^q ≤ 3^q*t^(-1/2:ℝ) := h₅.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
  constructor
  · have h₇ := mul_le_mul_of_nonneg_right h₆ (Real.rpow_nonneg hz.le (γ+2))
    refine h₇.trans ?_
    rw [mul_assoc,← Real.rpow_add hz]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hz h1.le (by linarith)) (by positivity)
  · exact h₆.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hz h1.le (by norm_num)) (by positivity))

/-- The weights at the other pairs. -/
theorem open_weight (hl : -4 ≤ γ) (hg : γ < 0) (hq : 1 ≤ q) {z : Pair} (h : ¬ room q z < 1) (hz : 0 < ‖z.2‖) :
    size z^q*‖z.2‖^(γ+2) ≤ 2*2^(9*q)*(lift (left z)^(9*q)*lift (right z)^(9*q)) := by
  have hs := size_one z
  have hs0 : 0 < size z := by linarith
  have hc : 1+‖z.1‖^2 ≤ size z^2 := by
    unfold size
    nlinarith [norm_nonneg z.1,norm_nonneg z.2,mul_nonneg (norm_nonneg z.1) (norm_nonneg z.2)]
  have h₁ : (1+‖z.1‖^2)^(4*q) ≤ size z^(8*q) := by
    refine (pow_le_pow_left₀ (by positivity) hc (4*q)).trans (le_of_eq ?_)
    rw [← pow_mul]
    congr 1
    ring
  have h₂ : ‖z.2‖^2 ≤ size z^(8*q) := by
    have : ‖z.2‖ ≤ size z := by unfold size; linarith [norm_nonneg z.1]
    exact (pow_le_pow_left₀ (norm_nonneg _) this 2).trans (pow_le_pow_right₀ hs (by omega))
  have h₃ : ‖z.2‖^(γ+2) ≤ 2*size z^(8*q) := by
    have hp : 0 ≤ size z^(8*q) := by positivity
    rcases le_or_gt 1 ‖z.2‖ with h1|h1
    · have : ‖z.2‖^(γ+2) ≤ ‖z.2‖^2 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith)
      linarith
    · have h₄ : ‖z.2‖^(γ+2) ≤ ‖z.2‖^(-2:ℝ) := Real.rpow_le_rpow_of_exponent_ge hz h1.le (by linarith)
      have h₅ : ‖z.2‖^(-2:ℝ) = (‖z.2‖^2)⁻¹ := by
        rw [Real.rpow_neg hz.le]
        norm_num
      have h₆ : (‖z.2‖^2)⁻¹ ≤ (1+‖z.1‖^2)^(4*q) := by
        rw [← one_div,div_le_iff₀ (by positivity)]
        exact not_lt.mp h
      rw [h₅] at h₄
      linarith
  have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ size z^q)
  have h₅ : size z^q*(2*size z^(8*q)) = 2*size z^(9*q) := by
    have : size z^(9*q) = size z^q*size z^(8*q) := by rw [← pow_add]; congr 1; ring
    rw [this]
    ring
  rw [h₅] at h₄
  exact h₄.trans ((mul_le_mul_of_nonneg_left (size_power z (9*q)) (by norm_num)).trans (le_of_eq (by ring)))

/-- The inequality of Cauchy and Schwarz in the form that is used here. -/
theorem cs_int {α : Type*} [MeasurableSpace α] {μ : Measure α} {X Y Z : α → ℝ} (hX : Integrable X μ) (hY : Integrable Y μ)
    (hZ : Integrable Z μ) (y0 : ∀ᵐ a ∂μ, 0 ≤ Y a) (z0 : ∀ᵐ a ∂μ, 0 ≤ Z a) (h : ∀ᵐ a ∂μ, X a^2 ≤ Y a*Z a) :
    (∫ a, X a ∂μ)^2 ≤ (∫ a, Y a ∂μ)*(∫ a, Z a ∂μ) := by
  have key (s : ℝ) : 0 ≤ (∫ a, Y a ∂μ)*(s*s) + (-2*∫ a, X a ∂μ)*s + ∫ a, Z a ∂μ := by
    have i₁ : Integrable (fun a => Y a*(s*s) + (-2*X a)*s) μ := (hY.mul_const _).add ((hX.const_mul (-2)).mul_const s)
    have h₁ : (∫ a, Y a ∂μ)*(s*s) + (-2*∫ a, X a ∂μ)*s + ∫ a, Z a ∂μ = ∫ a, (Y a*(s*s) + (-2*X a)*s + Z a) ∂μ := by
      rw [integral_add i₁ hZ,integral_add (hY.mul_const _) ((hX.const_mul (-2)).mul_const s),integral_mul_const,
        integral_mul_const,integral_const_mul]
    rw [h₁]
    refine integral_nonneg_of_ae ?_
    filter_upwards [y0,z0,h] with a a₁ a₂ a₃
    change 0 ≤ Y a*(s*s) + (-2*X a)*s + Z a
    rcases a₁.eq_or_lt with e|e
    · rw [← e,zero_mul] at a₃
      have : X a = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm a₃ (sq_nonneg _))
      rw [← e,this]
      simpa using a₂
    · have : 0 ≤ Y a*(Y a*(s*s) + (-2*X a)*s + Z a) := by nlinarith [sq_nonneg (s*Y a - X a)]
      exact nonneg_of_mul_nonneg_right this e
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

/-- States with a bounded moment. -/
structure Load (m : ℝ) (n : ℕ) (u : Density) : Prop where
  meas : Measurable u
  nn : ∀ v, 0 ≤ u v
  int : Integrable (fun v => lift v^n * u v)
  mom : (∫ v, lift v^n * u v) ≤ m

/-- Positive bounded states with a bounded moment. -/
structure Held (A m : ℝ) (n : ℕ) (g : Density) : Prop where
  meas : Measurable g
  pos : ∀ v, 0 < g v
  le : ∀ᵐ v, g v ≤ A
  int : Integrable (fun v => lift v^n * g v)
  mom : (∫ v, lift v^n * g v) ≤ m

variable {A m : ℝ} {n : ℕ} {u g : Density}

theorem Held.load (h : Held A m n g) : Load m n g := ⟨h.meas,fun v => (h.pos v).le,h.int,h.mom⟩

theorem Load.low (h : Load m n u) {j : ℕ} (hj : j ≤ n) : Load m j u := by
  have hp (v : Vel) : lift v^j * u v ≤ lift v^n * u v :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (lift_one v) hj) (h.nn v)
  have hi : Integrable (fun v => lift v^j * u v) := h.int.mono' ((lift_meas.pow_const j).mul h.meas).aestronglyMeasurable
    (ae_of_all _ fun v => by
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (lift_pos v).le _) (h.nn v))]
      exact hp v)
  exact ⟨h.meas,h.nn,hi,(integral_mono hi h.int hp).trans h.mom⟩

theorem Load.zero (h : Load m n u) : Integrable u ∧ (∫ v, u v) ≤ m := by
  have := h.low (Nat.zero_le n)
  have h₁ := this.int
  have h₂ := this.mom
  simp only [pow_zero,one_mul] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem Load.nonneg (h : Load m n u) : 0 ≤ m :=
  (integral_nonneg fun v => mul_nonneg (pow_nonneg (lift_pos v).le _) (h.nn v)).trans h.mom

theorem Load.admissible (h : Load m n u) (hn : 2 ≤ n) : Admissible u := by
  refine ⟨h.meas,h.nn,h.zero.1,(h.low hn).int.mono' ((by fun_prop : Measurable fun v : Vel => ‖v‖^2).mul h.meas).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)⟩
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (h.nn v))]
  refine mul_le_mul_of_nonneg_right ?_ (h.nn v)
  exact pow_le_pow_left₀ (norm_nonneg v) (by unfold lift; linarith) 2

theorem kl_moment {x : ℝ} (hx : 0 ≤ x) : (x-1)^2 ≤ 12*(1+x)*klFun x := by
  have h0 := klFun_nonneg hx
  rcases le_total x 2 with h|h
  · have := kl_square hx h
    nlinarith [mul_nonneg hx h0]
  · have h₁ := mul_le_mul_of_nonneg_left (kl_large h) hx
    nlinarith

theorem point_nn (hg : ∀ v, 0 < g v) (hu : ∀ v, 0 ≤ u v) (v : Vel) : 0 ≤ g v * klFun (u v/g v) :=
  mul_nonneg (hg v).le (klFun_nonneg (div_nonneg (hu v) (hg v).le))

theorem gap_nn (hg : ∀ v, 0 < g v) (hu : ∀ v, 0 ≤ u v) : 0 ≤ gap u g := integral_nonneg (point_nn hg hu)

/-- The relative entropy controls the square of a weighted distance. -/
theorem gap_weight (p : ℕ) (hg : Held A m (2*p) g) (hu : Load m (2*p) u)
    (hi : Integrable (fun v => g v * klFun (u v/g v))) :
    Integrable (fun v => lift v^p * |u v - g v|) ∧ (∫ v, lift v^p * |u v - g v|)^2 ≤ 24*m*gap u g := by
  have hgl := hg.load
  have hsub : Integrable (fun v => lift v^p * |u v - g v|) := by
    have h₁ := ((hu.low (by omega : p ≤ 2*p)).int.sub (hgl.low (by omega : p ≤ 2*p)).int).abs
    refine h₁.congr (ae_of_all _ fun v => ?_)
    simp only [Pi.sub_apply]
    rw [← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg (lift_pos v).le _)]
  refine ⟨hsub,?_⟩
  have hY : Integrable (fun v => 12*(lift v^(2*p)*u v + lift v^(2*p)*g v)) := (hu.int.add hg.int).const_mul 12
  have hL (v : Vel) : 0 ≤ lift v^(2*p) := pow_nonneg (lift_pos v).le _
  have h₁ := cs_int hsub hY hi (ae_of_all _ fun v => by have := hL v; have := hu.nn v; have := (hg.pos v).le; positivity)
    (ae_of_all _ (point_nn hg.pos hu.nn)) (ae_of_all _ fun v => by
      have hgv := hg.pos v
      have h₂ := kl_moment (div_nonneg (hu.nn v) hgv.le)
      have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg (hL v) (sq_nonneg (g v)))
      have e₁ : (lift v^p * |u v - g v|)^2 = lift v^(2*p)*g v^2*(u v/g v-1)^2 := by
        rw [mul_pow,sq_abs,← pow_mul,mul_comm p 2]
        field_simp
      have e₂ : 12*(lift v^(2*p)*u v + lift v^(2*p)*g v)*(g v * klFun (u v/g v)) =
          lift v^(2*p)*g v^2*(12*(1+u v/g v)*klFun (u v/g v)) := by
        field_simp
        ring
      rw [e₁,e₂]
      exact h₃)
  have h₂ : (∫ v, 12*(lift v^(2*p)*u v + lift v^(2*p)*g v)) ≤ 24*m := by
    rw [integral_const_mul,integral_add hu.int hg.int]
    linarith [hu.mom,hg.mom]
  exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (gap_nn hg.pos hu.nn))

theorem large_gap (hg : Held A m n g) (hu : Load m n u) (hi : Integrable (fun v => g v * klFun (u v/g v))) :
    Integrable (large u g) ∧ (∫ v, large u g v) ≤ 12 * gap u g := by
  have hpt (v : Vel) : large u g v ≤ 12 * (g v * klFun (u v/g v)) := by
    unfold large
    split_ifs with h
    · have h₁ : 2 ≤ u v/g v := by rw [le_div_iff₀ (hg.pos v)]; exact h.le
      have h₂ := mul_le_mul_of_nonneg_left (kl_large h₁) (hg.pos v).le
      have h₃ : g v * (u v/g v) = u v := by have := (hg.pos v).ne'; field_simp
      linarith
    · have := point_nn hg.pos hu.nn v
      linarith
  have h₁ : Integrable (large u g) := (hi.const_mul 12).mono' (large_meas hu.meas hg.meas).aestronglyMeasurable
    (ae_of_all _ fun v => by rw [Real.norm_of_nonneg (large_nn hu.nn v)]; exact hpt v)
  exact ⟨h₁,(integral_mono h₁ (hi.const_mul 12) hpt).trans (le_of_eq (integral_const_mul _ _))⟩

theorem small_gap (hg : Held A m n g) (hu : Load m n u) (hi : Integrable (fun v => g v * klFun (u v/g v))) :
    Integrable (fun v => small u g v ^ 2) ∧ (∫ v, small u g v ^ 2) ≤ 6*A * gap u g := by
  have hpt : ∀ᵐ v, small u g v ^ 2 ≤ 6*A * (g v * klFun (u v/g v)) := by
    filter_upwards [hg.le] with v hgA
    have hgv := hg.pos v
    have hA : 0 < A := hgv.trans_le hgA
    have h0 := point_nn hg.pos hu.nn v
    unfold small
    split_ifs with h
    · rw [zero_pow two_ne_zero]
      positivity
    · push Not at h
      have h₁ : u v/g v ≤ 2 := by rwa [div_le_iff₀ hgv]
      have h₂ := kl_square (div_nonneg (hu.nn v) hgv.le) h₁
      have h₃ : |u v - g v|^2 = g v*(g v*(u v/g v - 1)^2) := by rw [sq_abs]; field_simp
      have h₄ := mul_le_mul_of_nonneg_left h₂ hgv.le
      have h₅ := mul_le_mul_of_nonneg_left h₄ hgv.le
      have h₆ := mul_le_mul_of_nonneg_right hgA h0
      rw [h₃]
      linarith
  have h₁ : Integrable (fun v => small u g v ^ 2) := (hi.const_mul (6*A)).mono'
    ((small_meas hu.meas hg.meas).pow_const 2).aestronglyMeasurable (hpt.mono fun v hv => by
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
  exact ⟨h₁,(integral_mono_ae h₁ (hi.const_mul (6*A)) hpt).trans (le_of_eq (integral_const_mul _ _))⟩

/-- The weighted mass of the dense part. -/
theorem large_weight (p : ℕ) (hg : Held A m (2*p) g) (hu : Load m (2*p) u)
    (hi : Integrable (fun v => g v * klFun (u v/g v))) :
    Integrable (fun v => lift v^p * large u g v) ∧ (∫ v, lift v^p * large u g v)^2 ≤ 12*m*gap u g := by
  obtain ⟨h₁,h₂⟩ := large_gap hg hu hi
  have hle (v : Vel) : large u g v ≤ u v := by
    unfold large
    split_ifs
    · exact le_rfl
    · exact hu.nn v
  have hL (v : Vel) (j : ℕ) : 0 ≤ lift v^j := pow_nonneg (lift_pos v).le _
  have i₁ : Integrable (fun v => lift v^p * large u g v) := (hu.low (by omega : p ≤ 2*p)).int.mono'
    ((lift_meas.pow_const p).mul (large_meas hu.meas hg.meas)).aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_of_nonneg (mul_nonneg (hL v p) (large_nn hu.nn v))]
      exact mul_le_mul_of_nonneg_left (hle v) (hL v p))
  refine ⟨i₁,?_⟩
  have h₃ := cs_int i₁ hu.int h₁ (ae_of_all _ fun v => mul_nonneg (hL v _) (hu.nn v)) (ae_of_all _ (large_nn hu.nn))
    (ae_of_all _ fun v => by
      have := mul_le_mul_of_nonneg_left (hle v) (mul_nonneg (hL v (2*p)) (large_nn (g := g) hu.nn v))
      calc (lift v^p * large u g v)^2 = lift v^(2*p)*large u g v*large u g v := by rw [mul_pow,← pow_mul,mul_comm p 2]; ring
        _ ≤ lift v^(2*p)*large u g v*u v := this
        _ = _ := by ring)
  have h₄ := mul_le_mul hu.mom h₂ (integral_nonneg (large_nn hu.nn)) hu.nonneg
  exact h₃.trans (h₄.trans (le_of_eq (by ring)))

end Grow

end Kinetic
end
