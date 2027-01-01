module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailIntegral

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Tail

open Weak

section Scalar

variable {γ x y r K A R L g ρ ζ l : ℝ}

theorem power_comparison (hl : -4 ≤ γ) (hK : 1 ≤ K) (hr : K ≤ r) (hrx : r ≤ x) :
    r ^ γ * r^2 ≤ x ^ γ * (x^4/K^2 + x^2) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hr0 : 0 < r := hK0.trans_le hr
  have hx0 : 0 < x := hr0.trans_le hrx
  have e (t : ℝ) (ht : 0 < t) (n : ℕ) : t ^ γ * t^n = t ^ (γ+n) := by
    rw [Real.rpow_add ht,Real.rpow_natCast]
  rcases le_total 0 (γ+2) with h|h
  · have h₁ : r ^ γ * r^2 ≤ x ^ γ * x^2 := by
      rw [e r hr0,e x hx0]
      exact Real.rpow_le_rpow hr0.le hrx (by exact_mod_cast h)
    have : 0 ≤ x ^ γ * (x^4/K^2) := by positivity
    linarith
  · have h₁ : r ^ γ * r^2 ≤ K ^ γ * K^2 := by
      rw [e r hr0,e K hK0]
      exact Real.rpow_le_rpow_of_nonpos hK0 hr (by exact_mod_cast h)
    have h₂ : K ^ γ * K^4 ≤ x ^ γ * x^4 := by
      rw [e K hK0,e x hx0]
      exact Real.rpow_le_rpow hK0.le (hr.trans hrx) (by push_cast; linarith)
    have h₃ : K ^ γ * K^2 ≤ x ^ γ * (x^4/K^2) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      calc K ^ γ * K^2 * K^2 = K ^ γ * K^4 := by ring
        _ ≤ _ := h₂
    have : 0 ≤ x ^ γ * x^2 := by positivity
    linarith

theorem power_half (hl : -4 ≤ γ) (hg : γ < 0) (hx : 0 < x) (h : x/2 ≤ r) : r ^ γ ≤ 16 * x ^ γ := by
  have h₁ : r ^ γ ≤ (x/2) ^ γ := Real.rpow_le_rpow_of_nonpos (by positivity) h hg.le
  have h₂ : (x/2) ^ γ = x ^ γ * (2:ℝ) ^ (-γ) := by
    rw [Real.div_rpow hx.le (by norm_num),Real.rpow_neg (by norm_num)]
    rfl
  have h₃ : (2:ℝ) ^ (-γ) ≤ 16 := by
    calc (2:ℝ) ^ (-γ) ≤ (2:ℝ) ^ (4:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 16 := by norm_num
  have : 0 ≤ x ^ γ := Real.rpow_nonneg hx.le _
  rw [h₂] at h₁
  nlinarith

theorem power_twice (hl : -4 ≤ γ) (hg : γ < 0) (hx : 0 < x) (hr : 0 < r) (h : r ≤ 2*x) :
    x ^ γ/16 ≤ r ^ γ := by
  have := power_half hl hg hr (r := x) (by linarith)
  linarith

/-- The level function at the speed x. -/
def flat (R x : ℝ) : ℝ := R^2 * sat ((x/R)^2)^4

theorem flat_nn (R x : ℝ) : 0 ≤ flat R x := mul_nonneg (sq_nonneg _) (pow_nonneg (sat_nn (sq_nonneg _)) 4)

theorem flat_le (R x : ℝ) : flat R x ≤ R^2 :=
  mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (sat_nn (sq_nonneg _)) (sat_le_one (sq_nonneg _)))

theorem flat_cube (hR : 0 < R) (x : ℝ) : x^2 * sat ((x/R)^2)^3 = flat R x * (1+(x/R)^2) := by
  have h : 0 ≤ (x/R)^2 := sq_nonneg _
  have e : sat ((x/R)^2) * (1+(x/R)^2) = (x/R)^2 := by unfold sat; field_simp
  unfold flat
  calc x^2 * sat ((x/R)^2)^3 = R^2 * (x/R)^2 * sat ((x/R)^2)^3 := by field_simp
    _ = R^2 * (sat ((x/R)^2) * (1+(x/R)^2)) * sat ((x/R)^2)^3 := by rw [e]
    _ = _ := by ring

theorem flat_bend (hR : 0 < R) (x : ℝ) : x^2 * bend ((x/R)^2) ≤ flat R x := by
  have h := bend_sat (sq_nonneg (x/R))
  unfold flat
  calc x^2 * bend ((x/R)^2) = R^2 * ((x/R)^2 * bend ((x/R)^2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg R)

/-- The coefficients of the two errors. -/
def slack (L K A : ℝ) : ℝ := 2^34*L/A + 8*L/K^2
def rest (γ L A R : ℝ) : ℝ := L*A^8/R^6 + 2^32*L*(R ^ ((3/2)*γ)/R^2)

theorem slack_nn (hL : 0 ≤ L) (hA : 0 < A) : 0 ≤ slack L K A := by unfold slack; positivity
theorem rest_nn (hL : 0 ≤ L) (hR : 0 < R) : 0 ≤ rest γ L A R := by unfold rest; positivity

set_option maxHeartbeats 1000000 in
/-- The bound for one pair, with the faster particle first. -/
theorem far_scalar (hl : -4 ≤ γ) (hg : γ < 0) (hK : 1 ≤ K) (hA : 4*K ≤ A) (hR : A ≤ R) (hL : 0 ≤ L)
    (hgn : 0 ≤ g) (hρ0 : 0 < ρ) (hρ : 2^14*ρ ≤ A) (hy : 0 ≤ y) (hyx : y ≤ x) (h₁ : x-y ≤ r) (h₂ : r ≤ x+y)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hζ : r ≤ K → ζ = 0) (hζ' : 2*K ≤ r → ζ = 1)
    (hall : l ≤ L*(x^2 * sat ((x/R)^2)^3))
    (hslow : y ≤ 1/2^14*x → y ≤ 1/2^14*R → l ≤ -g*(R^2 * sat ((x/R)^2)^4))
    (hnear : r ≤ x/2 → l ≤ L*(bend ((x/R)^2) * r^2)) :
    ζ * (r ^ γ * l) ≤ (1+y^2) * (slack L K A * (if A ≤ x then x ^ γ * flat R x else 0) +
      rest γ L A R * (1+x^2)) - g/16 * ((if A ≤ x then x ^ γ * flat R x else 0) * (if y ≤ ρ then 1 else 0)) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hA0 : 0 < A := by linarith
  have hR0 : 0 < R := by linarith
  have hx0 : 0 ≤ x := hy.trans hyx
  have hδ := slack_nn (K := K) hL hA0
  have hε := rest_nn (γ := γ) (A := A) hL hR0
  have hF := flat_nn R x
  have hr0 : 0 ≤ r := by linarith
  have hrγ : 0 ≤ r ^ γ := Real.rpow_nonneg hr0 _
  have hxγ : 0 ≤ x ^ γ := Real.rpow_nonneg hx0 _
  have hE : 0 ≤ (x/R)^2 := sq_nonneg _
  have hρA : ρ ≤ A/4 := by
    norm_num at hρ
    linarith
  rcases le_or_gt r K with hrK|hrK
  · rw [hζ hrK,zero_mul]
    have hno : ¬ (A ≤ x ∧ y ≤ ρ) := fun ⟨a,b⟩ => by linarith
    split_ifs with a b
    · exact absurd ⟨a,b⟩ hno
    · have : 0 ≤ x ^ γ * flat R x := mul_nonneg hxγ hF
      rw [mul_zero,mul_zero,sub_zero]
      positivity
    · rw [mul_zero,zero_mul,mul_zero,sub_zero]
      positivity
    · rw [mul_zero,zero_mul,mul_zero,sub_zero]
      positivity
  have hrp : 0 < r := hK0.trans hrK
  have hrone : r ^ γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hK.trans hrK.le) hg.le
  -- an upper bound for the left side by a nonnegative bound of l
  have up {b : ℝ} (hb : l ≤ b) (hb0 : 0 ≤ b) : ζ * (r ^ γ * l) ≤ r ^ γ * b := by
    calc ζ * (r ^ γ * l) ≤ ζ * (r ^ γ * b) := by gcongr
      _ ≤ 1 * (r ^ γ * b) := by gcongr
      _ = _ := one_mul _
  rcases lt_or_ge x A with hxA|hxA
  · rw [if_neg (not_le.mpr hxA),mul_zero,zero_mul,mul_zero,sub_zero,zero_add]
    have hs : sat ((x/R)^2)^3 ≤ ((A/R)^2)^3 := by
      refine pow_le_pow_left₀ (sat_nn hE) ((sat_le_self hE).trans ?_) 3
      gcongr
    have b₁ : L*(x^2 * sat ((x/R)^2)^3) ≤ L*A^8/R^6 := by
      have hS3 := pow_nonneg (sat_nn hE) 3
      calc L*(x^2 * sat ((x/R)^2)^3) ≤ L*(A^2 * ((A/R)^2)^3) := by gcongr
        _ = _ := by field_simp
    have b₂ : 0 ≤ L*A^8/R^6 := by positivity
    have b₃ := up (hall.trans b₁) b₂
    have b₄ : L*A^8/R^6 ≤ rest γ L A R := by
      unfold rest
      have : 0 ≤ 2^32*L*(R ^ ((3/2)*γ)/R^2) := by positivity
      linarith
    have b₅ : r ^ γ * (L*A^8/R^6) ≤ 1 * rest γ L A R := mul_le_mul hrone b₄ b₂ zero_le_one
    have b₆ : rest γ L A R ≤ (1+y^2) * (rest γ L A R * (1+x^2)) := by
      nlinarith [mul_nonneg hε (sq_nonneg x),mul_nonneg hε (sq_nonneg y),mul_nonneg (mul_nonneg hε (sq_nonneg x)) (sq_nonneg y)]
    linarith
  have hx1 : 0 < x := hA0.trans_le hxA
  rw [if_pos hxA]
  set Q := x ^ γ * flat R x with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg hxγ hF
  have hbase : 0 ≤ (1+y^2) * (slack L K A * Q + rest γ L A R * (1+x^2)) := by positivity
  by_cases hs : y ≤ 1/2^14*x ∧ y ≤ 1/2^14*R
  · have hneg := hslow hs.1 hs.2
    have hflat : g*(R^2 * sat ((x/R)^2)^4) = g * flat R x := rfl
    rw [neg_mul,hflat] at hneg
    have hgF : 0 ≤ g * flat R x := mul_nonneg hgn hF
    split_ifs with hyρ
    · have h1 : ζ = 1 := hζ' (by linarith)
      rw [h1,one_mul,mul_one]
      have hp := power_twice hl hg hx1 hrp (by linarith)
      have : r ^ γ * l ≤ -(x ^ γ/16 * (g * flat R x)) := by
        have k₁ := mul_le_mul_of_nonneg_left hneg hrγ
        have k₂ := mul_le_mul_of_nonneg_right hp hgF
        linarith
      have e : x ^ γ/16 * (g * flat R x) = g/16 * Q := by rw [hQ]; ring
      linarith
    · rw [mul_zero,mul_zero,sub_zero]
      have : ζ * (r ^ γ * l) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hζ0 (mul_nonpos_of_nonneg_of_nonpos hrγ (by linarith))
      linarith
  have hyρ : ¬ y ≤ ρ := by
    intro h
    refine hs ⟨?_,?_⟩
    · norm_num at hρ ⊢
      linarith
    · norm_num at hρ ⊢
      linarith
  rw [if_neg hyρ,mul_zero,mul_zero,sub_zero]
  have hyp : 0 < y := hρ0.trans (not_le.mp hyρ)
  rcases le_total (x/2) r with hrx|hrx
  · -- the relative speed is large
    have hall' : l ≤ L*(flat R x * (1+(x/R)^2)) := by rw [← flat_cube hR0]; exact hall
    have b₀ : 0 ≤ L*(flat R x * (1+(x/R)^2)) := by positivity
    have b₁ := (up hall' b₀).trans (mul_le_mul_of_nonneg_right (power_half hl hg hx1 hrx) b₀)
    have hfew : 1 ≤ 2^28*y^2*(1/x^2+1/R^2) := by
      by_contra hn
      push Not at hn
      apply hs
      have k₁ : 2^28*y^2*(1/x^2) < 1 := by
        have : 0 ≤ 2^28*y^2*(1/R^2) := by positivity
        linarith
      have k₂ : 2^28*y^2*(1/R^2) < 1 := by
        have : 0 ≤ 2^28*y^2*(1/x^2) := by positivity
        linarith
      rw [mul_one_div,div_lt_one (by positivity)] at k₁ k₂
      constructor
      · refine le_of_sq_le_sq ?_ (by positivity)
        norm_num at k₁ ⊢
        nlinarith
      · refine le_of_sq_le_sq ?_ (by positivity)
        norm_num at k₂ ⊢
        nlinarith
    have b₂ : 16*x ^ γ*(L*(flat R x * (1+(x/R)^2))) ≤
        2^32*L*y^2*(Q*((1+(x/R)^2)*(1/x^2+1/R^2))) := by
      have k₀ : 0 ≤ 16*x ^ γ*(L*(flat R x * (1+(x/R)^2))) := by positivity
      calc _ ≤ 16*x ^ γ*(L*(flat R x * (1+(x/R)^2)))*(2^28*y^2*(1/x^2+1/R^2)) :=
            le_mul_of_one_le_right k₀ hfew
        _ = _ := by rw [hQ]; ring
    have b₃ : (1+(x/R)^2)*(1/x^2+1/R^2) = 1/x^2 + 2/R^2 + x^2/R^4 := by field_simp; ring
    have hA1 : 1 ≤ A := by linarith
    have c₁ : 1/x^2 ≤ 1/A := by
      rw [div_le_div_iff₀ (by positivity) hA0]
      nlinarith
    have c₂ : 2/R^2 ≤ 2/A := by
      rw [div_le_div_iff₀ (by positivity) hA0]
      nlinarith
    have b₄ : Q*(x^2/R^4) ≤ Q*(1/A) + R ^ ((3/2)*γ)/R^2*x^2 := by
      rcases le_total (x^2) (R^3) with hx3|hx3
      · have : x^2/R^4 ≤ 1/A := by
          rw [div_le_div_iff₀ (by positivity) hA0]
          calc x^2*A ≤ R^3*R := by gcongr
            _ = 1*R^4 := by ring
        have k₁ := mul_le_mul_of_nonneg_left this hQ0
        have k₂ : 0 ≤ R ^ ((3/2)*γ)/R^2*x^2 := by positivity
        linarith
      · have k₁ : x ^ γ ≤ R ^ ((3/2)*γ) := by
          have e₁ : x ^ γ = (x^2) ^ (γ/2) := by
            rw [← Real.rpow_natCast,← Real.rpow_mul hx0]
            congr 1
            push_cast
            ring
          have e₂ : R ^ ((3/2)*γ) = (R^3) ^ (γ/2) := by
            rw [← Real.rpow_natCast,← Real.rpow_mul hR0.le]
            congr 1
            push_cast
            ring
          rw [e₁,e₂]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hx3 (by linarith)
        have k₂ : Q ≤ R ^ ((3/2)*γ) * R^2 := mul_le_mul k₁ (flat_le R x) hF (by positivity)
        have k₃ : 0 ≤ Q*(1/A) := by positivity
        have k₄ := mul_le_mul_of_nonneg_right k₂ (by positivity : 0 ≤ x^2/R^4)
        have e : R ^ ((3/2)*γ) * R^2 * (x^2/R^4) = R ^ ((3/2)*γ)/R^2*x^2 := by field_simp
        linarith
    have b₅ : Q*((1+(x/R)^2)*(1/x^2+1/R^2)) ≤ Q*(4/A) + R ^ ((3/2)*γ)/R^2*x^2 := by
      rw [b₃]
      have k₁ := mul_le_mul_of_nonneg_left c₁ hQ0
      have k₂ := mul_le_mul_of_nonneg_left c₂ hQ0
      have e : Q*(4/A) = Q*(1/A)+Q*(2/A)+Q*(1/A) := by ring
      rw [e]
      linarith
    have b₆ := mul_le_mul_of_nonneg_left b₅ (by positivity : 0 ≤ 2^32*L*y^2)
    refine (b₁.trans (b₂.trans b₆)).trans ?_
    have d₁ : 2^34*L/A*Q ≤ slack L K A * Q := by
      refine mul_le_mul_of_nonneg_right ?_ hQ0
      unfold slack
      have : 0 ≤ 8*L/K^2 := by positivity
      linarith
    have d₂ : 2^32*L*(R ^ ((3/2)*γ)/R^2)*x^2 ≤ rest γ L A R * (1+x^2) := by
      have : 2^32*L*(R ^ ((3/2)*γ)/R^2) ≤ rest γ L A R := by
        unfold rest
        have : 0 ≤ L*A^8/R^6 := by positivity
        linarith
      have k := mul_le_mul_of_nonneg_right this (sq_nonneg x)
      linarith
    calc 2^32*L*y^2*(Q*(4/A) + R ^ ((3/2)*γ)/R^2*x^2) =
          y^2*(2^34*L/A*Q + 2^32*L*(R ^ ((3/2)*γ)/R^2)*x^2) := by ring
      _ ≤ y^2*(slack L K A * Q + rest γ L A R * (1+x^2)) :=
          mul_le_mul_of_nonneg_left (add_le_add d₁ d₂) (sq_nonneg y)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · -- the two velocities are close
    have hb := bend_nn hE
    have b₁ := up (hnear hrx) (by positivity)
    have hyx' : x/2 ≤ y := by linarith
    have hfew : 1 ≤ 4*y^2/x^2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hbd : bend ((x/R)^2) ≤ flat R x/x^2 := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact flat_bend hR0 x
    have hp := power_comparison hl hK hrK.le (by linarith : r ≤ x)
    have hKx : K ≤ x := by linarith
    have hp' : x ^ γ * (x^4/K^2+x^2) ≤ x ^ γ * (2*x^4/K^2) := by
      refine mul_le_mul_of_nonneg_left ?_ hxγ
      have : x^2 ≤ x^4/K^2 := by
        rw [le_div_iff₀ (by positivity)]
        have := pow_le_pow_left₀ hK0.le hKx 2
        nlinarith [sq_nonneg x]
      rw [mul_div_assoc]
      linarith
    refine b₁.trans ?_
    calc r ^ γ * (L*(bend ((x/R)^2) * r^2)) = L * bend ((x/R)^2) * (r ^ γ * r^2) := by ring
      _ ≤ L * (flat R x/x^2) * (x ^ γ * (2*x^4/K^2)) := by
          have := hp.trans hp'
          gcongr
      _ = 2*L/K^2*Q*x^2 := by rw [hQ]; field_simp
      _ ≤ 2*L/K^2*Q*x^2*(4*y^2/x^2) := le_mul_of_one_le_right (by positivity) hfew
      _ = y^2*(8*L/K^2*Q) := by field_simp; ring
      _ ≤ y^2*(slack L K A * Q + rest γ L A R * (1+x^2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg y)
          have : 8*L/K^2*Q ≤ slack L K A * Q := by
            refine mul_le_mul_of_nonneg_right ?_ hQ0
            unfold slack
            have : 0 ≤ 2^34*L/A := by positivity
            linarith
          have : 0 ≤ rest γ L A R * (1+x^2) := by positivity
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The weight of pairs of close velocities. -/
theorem near_scalar (hl : -4 ≤ γ) (hg : γ < 0) (hK : 1 ≤ K) (hA : 4*K ≤ A) (hR : A ≤ R) (hy : 0 ≤ y) (hyx : y ≤ x)
    (h₁ : x-y ≤ r) (hr0 : 0 < r) (hr : r ≤ 2*K) :
    r ^ γ * r^4 * bend ((x/R)^2) ≤ (1+y^2) * (4*(2*K)^4 * (if A ≤ x then x ^ γ * flat R x else 0) +
      (2*K)^4*A^6/R^6 * (1+x^2)) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hA0 : 0 < A := by linarith
  have hR0 : 0 < R := by linarith
  have hx0 : 0 ≤ x := hy.trans hyx
  have hF := flat_nn R x
  have hE : 0 ≤ (x/R)^2 := sq_nonneg _
  have hB := bend_nn hE
  have hxγ : 0 ≤ x ^ γ := Real.rpow_nonneg hx0 _
  have e (t : ℝ) (ht : 0 < t) (n : ℕ) : t ^ γ * t^n = t ^ (γ+n) := by
    rw [Real.rpow_add ht,Real.rpow_natCast]
  have hp : r ^ γ * r^4 ≤ (2*K)^4 := by
    rw [e r hr0]
    calc r ^ (γ+(4:ℕ)) ≤ (2*K) ^ (γ+(4:ℕ)) := Real.rpow_le_rpow hr0.le hr (by push_cast; linarith)
      _ ≤ (2*K) ^ ((4:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = _ := Real.rpow_natCast _ _
  have hp2 := mul_le_mul_of_nonneg_right hp hB
  refine hp2.trans ?_
  rcases lt_or_ge x A with hxA|hxA
  · rw [if_neg (not_le.mpr hxA),mul_zero,zero_add]
    have hs : bend ((x/R)^2) ≤ ((A/R)^2)^3 := by
      have k₁ : bend ((x/R)^2) ≤ ((x/R)^2)^3 := by
        unfold bend
        exact div_le_self (by positivity) (one_le_pow₀ (by linarith))
      refine k₁.trans ?_
      gcongr
    have b₁ : (2*K)^4 * bend ((x/R)^2) ≤ (2*K)^4*A^6/R^6 := by
      calc (2*K)^4 * bend ((x/R)^2) ≤ (2*K)^4 * ((A/R)^2)^3 := by gcongr
        _ = _ := by field_simp
    refine b₁.trans ?_
    have hε : 0 ≤ (2*K)^4*A^6/R^6 := by positivity
    nlinarith [mul_nonneg hε (sq_nonneg x),mul_nonneg hε (sq_nonneg y),mul_nonneg (mul_nonneg hε (sq_nonneg x)) (sq_nonneg y)]
  · have hx1 : 0 < x := hA0.trans_le hxA
    rw [if_pos hxA]
    have hyx' : x/2 ≤ y := by linarith
    have hfew : 1 ≤ 4*y^2/x^2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hbd : bend ((x/R)^2) ≤ flat R x/x^2 := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact flat_bend hR0 x
    have hx4 : 1/x^4 ≤ x ^ γ := by
      have : x ^ (-(4:ℕ):ℝ) ≤ x ^ γ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
      rwa [Real.rpow_neg hx0,Real.rpow_natCast,← one_div] at this
    have k₁ : (2*K)^4 * bend ((x/R)^2) ≤ y^2*(4*(2*K)^4*(x ^ γ * flat R x)) := by
      calc (2*K)^4 * bend ((x/R)^2) ≤ (2*K)^4 * (flat R x/x^2) := by gcongr
        _ ≤ (2*K)^4 * (flat R x/x^2) * (4*y^2/x^2) := le_mul_of_one_le_right (by positivity) hfew
        _ = 4*(2*K)^4*y^2*flat R x*(1/x^4) := by field_simp
        _ ≤ 4*(2*K)^4*y^2*flat R x*x ^ γ := mul_le_mul_of_nonneg_left hx4 (by positivity)
        _ = _ := by ring
    refine k₁.trans ?_
    have hQ : 0 ≤ 4*(2*K)^4*(x ^ γ * flat R x) := by positivity
    have hε : 0 ≤ (2*K)^4*A^6/R^6 * (1+x^2) := by positivity
    nlinarith [mul_nonneg (sq_nonneg y) hε]

end Scalar

end Tail

end Kinetic
end
