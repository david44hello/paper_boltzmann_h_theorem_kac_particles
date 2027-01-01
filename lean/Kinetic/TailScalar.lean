module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace Kinetic

namespace Tail

/-- A convex function of the energy that is very small for small energies and linear at infinity,
with its first two derivatives. -/
def lev (x : ℝ) : ℝ := x^4 / (1+x)^3
def slope (x : ℝ) : ℝ := x^3 * (x+4) / (1+x)^4
def curv (x : ℝ) : ℝ := 12 * x^2 / (1+x)^5
def sat (x : ℝ) : ℝ := x / (1+x)
def bend (x : ℝ) : ℝ := x^3 / (1+x)^5
/-- The energy that a pair loses if the energy is shared. -/
def gap (a z : ℝ) : ℝ := lev (a+z) - lev a - lev z

variable {x y a z : ℝ}

theorem lev_deriv (hx : 0 ≤ x) : HasDerivAt lev (slope x) x := by
  have h₁ : HasDerivAt (fun y : ℝ => y^4) (4*x^3) x := by simpa using hasDerivAt_pow 4 x
  have h₂ : HasDerivAt (fun y : ℝ => (1+y)^3) (3*(1+x)^2) x :=
    (((hasDerivAt_id x).const_add 1).pow 3).congr_deriv (by simp)
  have h₃ : (1+x)^3 ≠ 0 := by positivity
  refine (h₁.div h₂ h₃).congr_deriv ?_
  unfold slope
  field_simp
  ring

theorem slope_deriv (hx : 0 ≤ x) : HasDerivAt slope (curv x) x := by
  have h₁ : HasDerivAt (fun y : ℝ => y^3 * (y+4)) (3*x^2*(x+4) + x^3*1) x := by
    have h : HasDerivAt (fun y : ℝ => y^3) (3*x^2) x := by simpa using hasDerivAt_pow 3 x
    exact h.mul ((hasDerivAt_id x).add_const 4)
  have h₂ : HasDerivAt (fun y : ℝ => (1+y)^4) (4*(1+x)^3) x :=
    (((hasDerivAt_id x).const_add 1).pow 4).congr_deriv (by simp)
  have h₃ : (1+x)^4 ≠ 0 := by positivity
  refine (h₁.div h₂ h₃).congr_deriv ?_
  unfold curv
  field_simp
  ring

theorem lev_nn (hx : 0 ≤ x) : 0 ≤ lev x := by unfold lev; positivity
theorem slope_nn (hx : 0 ≤ x) : 0 ≤ slope x := by unfold slope; positivity
theorem curv_nn (hx : 0 ≤ x) : 0 ≤ curv x := by unfold curv; positivity
theorem sat_nn (hx : 0 ≤ x) : 0 ≤ sat x := by unfold sat; positivity
theorem bend_nn (hx : 0 ≤ x) : 0 ≤ bend x := by unfold bend; positivity

theorem sat_le_one (hx : 0 ≤ x) : sat x ≤ 1 := by
  unfold sat
  rw [div_le_one (by positivity)]
  linarith

theorem sat_le_self (hx : 0 ≤ x) : sat x ≤ x := div_le_self hx (by linarith)

theorem sat_mono (hx : 0 ≤ x) (h : x ≤ y) : sat x ≤ sat y := by
  unfold sat
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem sat_scale (hx : 0 ≤ x) (h0 : 0 ≤ y) (h1 : y ≤ 1) : y * sat x ≤ sat (y*x) := by
  unfold sat
  rw [← mul_div_assoc]
  have : 0 ≤ y*x := mul_nonneg h0 hx
  refine div_le_div_of_nonneg_left this (by linarith) ?_
  nlinarith

theorem sat_double (hx : 0 ≤ x) (h : y ≤ 2*x) (h0 : 0 ≤ y) : sat y ≤ 2 * sat x := by
  refine (sat_mono h0 h).trans ?_
  unfold sat
  rw [← mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- The saturated function is the minimum with one, up to a factor. -/
theorem min_le_sat (hx : 0 ≤ x) : min x 1 ≤ 2 * sat x := by
  unfold sat
  rw [← mul_div_assoc,le_div_iff₀ (by linarith)]
  rcases le_total x 1 with h|h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    linarith

theorem gap_lower (ha : 0 ≤ a) (hz : 0 ≤ z) : sat (a+z)^2 * sat a * sat z ≤ gap a z := by
  rw [← sub_nonneg]
  have h₁ : (1+a) ≠ 0 := by positivity
  have h₂ : (1+z) ≠ 0 := by positivity
  have h₃ : (1+(a+z)) ≠ 0 := by positivity
  have e : gap a z - sat (a+z)^2 * sat a * sat z = (2*a^6*z^3 + a^6*z^2 + 6*a^5*z^4 + 18*a^5*z^3 +
      12*a^5*z^2 + 3*a^5*z + 6*a^4*z^5 + 34*a^4*z^4 + 53*a^4*z^3 + 28*a^4*z^2 + 6*a^4*z + 2*a^3*z^6 +
      18*a^3*z^5 + 53*a^3*z^4 + 56*a^3*z^3 + 21*a^3*z^2 + 3*a^3*z + a^2*z^6 + 12*a^2*z^5 + 28*a^2*z^4 +
      21*a^2*z^3 + 4*a^2*z^2 + 3*a*z^5 + 6*a*z^4 + 3*a*z^3) / ((1+a)^3*(1+z)^3*(1+(a+z))^3) := by
    unfold gap lev sat
    field_simp
    ring
  rw [e]
  positivity

theorem gap_upper (ha : 0 ≤ a) (hz : 0 ≤ z) : gap a z ≤ 4 * (sat (a+z)^2 * sat a * sat z) := by
  rw [← sub_nonneg]
  have h₁ : (1+a) ≠ 0 := by positivity
  have h₂ : (1+z) ≠ 0 := by positivity
  have h₃ : (1+(a+z)) ≠ 0 := by positivity
  have e : 4 * (sat (a+z)^2 * sat a * sat z) - gap a z = (a^6*z^3 + 5*a^6*z^2 + 3*a^6*z + 3*a^5*z^4 +
      9*a^5*z^3 + 15*a^5*z^2 + 6*a^5*z + 3*a^4*z^5 + 8*a^4*z^4 + 13*a^4*z^3 + 14*a^4*z^2 + 3*a^4*z +
      a^3*z^6 + 9*a^3*z^5 + 13*a^3*z^4 + 10*a^3*z^3 + 6*a^3*z^2 + 5*a^2*z^6 + 15*a^2*z^5 + 14*a^2*z^4 +
      6*a^2*z^3 + 2*a^2*z^2 + 3*a*z^6 + 6*a*z^5 + 3*a*z^4) / ((1+a)^3*(1+z)^3*(1+(a+z))^3) := by
    unfold gap lev sat
    field_simp
    ring
  rw [e]
  positivity

/-- The difference of two levels, compared to the saturated function. -/
theorem level_step (hx : 0 ≤ x) : 0 ≤ lev x - 4 * lev (x/4) ∧ lev x - 4 * lev (x/4) ≤ 9 * sat x^4 := by
  have h₁ : (1+x) ≠ 0 := by positivity
  have h₂ : (4+x) ≠ 0 := by positivity
  have h₃ : 1 + x/4 ≠ 0 := by positivity
  constructor
  · have e : lev x - 4 * lev (x/4) = (9*x^6 + 45*x^5 + 63*x^4)/((1+x)^3*(4+x)^3) := by
      unfold lev
      field_simp
      ring
    rw [e]
    positivity
  · rw [← sub_nonneg]
    have e : 9 * sat x^4 - (lev x - 4 * lev (x/4)) =
        (54*x^6 + 324*x^5 + 513*x^4)/((1+x)^4*(4+x)^3) := by
      unfold lev sat
      field_simp
      ring
    rw [e]
    positivity

theorem slope_eq (hx : 0 ≤ x) : slope x = 4 * sat x^3 - 3 * sat x^4 := by
  have h₁ : (1+x) ≠ 0 := by positivity
  unfold slope sat
  field_simp
  ring

theorem slope_lower (hx : 0 ≤ x) : sat x^3 ≤ slope x := by
  rw [slope_eq hx]
  have := pow_nonneg (sat_nn hx) 3
  nlinarith [sat_le_one hx]

theorem slope_upper (hx : 0 ≤ x) : slope x ≤ 4 * sat x^3 := by
  rw [slope_eq hx]
  have := pow_nonneg (sat_nn hx) 4
  linarith

theorem slope_mono (hx : 0 ≤ x) (h : x ≤ y) : slope x ≤ slope y := by
  rw [slope_eq hx,slope_eq (hx.trans h)]
  have h₁ := sat_mono hx h
  have h₂ := sat_nn hx
  have h₃ := sat_le_one (hx.trans h)
  set p := sat x
  set q := sat y
  have hq : 0 ≤ q := h₂.trans h₁
  have hp : p ≤ 1 := h₁.trans h₃
  have k₁ : p^3 ≤ p^2 := pow_le_pow_of_le_one h₂ hp (by norm_num)
  have k₂ : q^3 ≤ q^2 := pow_le_pow_of_le_one hq h₃ (by norm_num)
  have k₃ : p^2*q ≤ p*q := by nlinarith [mul_nonneg h₂ hq]
  have k₄ : p*q^2 ≤ p*q := by nlinarith [mul_nonneg h₂ hq]
  have k₅ : 0 ≤ 4*(p^2+p*q+q^2) - 3*(p^3+p^2*q+p*q^2+q^3) := by nlinarith [sq_nonneg (p-q)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) k₅]

theorem curv_le_sq (hx : 0 ≤ x) : curv x ≤ 12 * x^2 := by
  unfold curv
  exact div_le_self (by positivity) (one_le_pow₀ (by linarith))

theorem curv_le (hx : 0 ≤ x) : curv x ≤ 12 := by
  unfold curv
  rw [div_le_iff₀ (by positivity)]
  have h₁ : x^2 ≤ (1+x)^2 := pow_le_pow_left₀ hx (by linarith) 2
  have h₂ : (1+x)^2 ≤ (1+x)^5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

variable {lo hi N : ℝ}

theorem slope_lip (h0 : 0 ≤ lo) (hN : ∀ x ∈ Icc lo hi, curv x ≤ N) (ha : a ∈ Icc lo hi)
    (hb : z ∈ Icc lo hi) : |slope z - slope a| ≤ N * |z-a| := by
  have k₁ (x : ℝ) (hx : x ∈ Icc lo hi) : HasDerivWithinAt slope (curv x) (Icc lo hi) x :=
    (slope_deriv (h0.trans hx.1)).hasDerivWithinAt
  have k₂ (x : ℝ) (hx : x ∈ Icc lo hi) : ‖curv x‖ ≤ N := by
    rw [Real.norm_of_nonneg (curv_nn (h0.trans hx.1))]
    exact hN x hx
  have := (convex_Icc lo hi).norm_image_sub_le_of_norm_hasDerivWithin_le k₁ k₂ ha hb
  simpa only [Real.norm_eq_abs] using this

theorem lev_taylor (h0 : 0 ≤ lo) (hN : ∀ x ∈ Icc lo hi, curv x ≤ N) (ha : a ∈ Icc lo hi)
    (hb : z ∈ Icc lo hi) : |lev z - lev a - slope a * (z-a)| ≤ N * (z-a)^2 := by
  have hN0 : 0 ≤ N := (curv_nn (h0.trans ha.1)).trans (hN a ha)
  have hsub : uIcc a z ⊆ Icc lo hi := uIcc_subset_Icc ha hb
  have := (convex_uIcc a z).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => lev x - slope a * x) (f' := fun x => slope x - slope a) (C := N * |z-a|)
    (fun x hx => by
      have h₁ := lev_deriv (h0.trans (hsub hx).1)
      have h₂ : HasDerivAt (fun x : ℝ => slope a * x) (slope a) x := by
        simpa using (hasDerivAt_id x).const_mul (slope a)
      exact (h₁.sub h₂).hasDerivWithinAt) (fun x hx => by
      rw [Real.norm_eq_abs]
      refine (slope_lip h0 hN ha (hsub hx)).trans (mul_le_mul_of_nonneg_left ?_ hN0)
      exact abs_sub_left_of_mem_uIcc hx) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at this
  have e : lev z - lev a - slope a * (z-a) = lev z - slope a * z - (lev a - slope a * a) := by ring
  rw [e]
  refine this.trans (le_of_eq ?_)
  rw [mul_assoc,← sq,sq_abs]

/-- The change of the sum of two levels under a transfer of the energy d. -/
def shift (a s d : ℝ) : ℝ := lev (a-d) + lev (s+d) - lev a - lev s

theorem shift_gap (a s d : ℝ) : shift a s d = gap a s - gap (a-d) (s+d) := by
  unfold shift gap
  rw [show a - d + (s+d) = a+s by ring]
  ring

theorem shift_taylor {s d : ℝ} (h0 : 0 ≤ lo) (hN : ∀ x ∈ Icc lo hi, curv x ≤ N) (ha : a ∈ Icc lo hi)
    (hs : s ∈ Icc lo hi) (ha' : a-d ∈ Icc lo hi) (hs' : s+d ∈ Icc lo hi) :
    |shift a s d + (slope a - slope s) * d| ≤ 2 * N * d^2 := by
  have h₁ := lev_taylor h0 hN ha ha'
  have h₂ := lev_taylor h0 hN hs hs'
  have e : shift a s d + (slope a - slope s) * d =
      (lev (a-d) - lev a - slope a * (a-d-a)) + (lev (s+d) - lev s - slope s * (s+d-s)) := by
    unfold shift
    ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq ?_))
  ring

/-- The first regime of the loss: the slow particle receives much energy. -/
theorem shift_loss {s d Y : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hsa : s ≤ a) (hY : 0 ≤ Y)
    (h₁ : a/16 ≤ a-d) (h₂ : Y/8 ≤ s+d) (h₃ : sat s ≤ sat Y/2^12) :
    shift a s d ≤ -(sat a^3 * sat Y)/256 := by
  have hd : 0 ≤ a-d := by linarith
  have hz : 0 ≤ s+d := by linarith
  have k₁ := gap_lower hd hz
  have k₂ := gap_upper ha hs
  rw [show a - d + (s+d) = a+s by ring] at k₁
  rw [shift_gap]
  have hA := sat_nn ha
  have hYs := sat_nn hY
  have e₁ : sat a ≤ sat (a+s) := sat_mono ha (by linarith)
  have e₂ : sat (a+s) ≤ 2 * sat a := sat_double ha (by linarith) (by linarith)
  have e₃ : sat a/16 ≤ sat (a-d) := by
    have := sat_scale ha (y := 1/16) (by norm_num) (by norm_num)
    have h := sat_mono (by positivity : 0 ≤ 1/16*a) (by linarith : 1/16*a ≤ a-d)
    linarith
  have e₄ : sat Y/8 ≤ sat (s+d) := by
    have := sat_scale hY (y := 1/8) (by norm_num) (by norm_num)
    have h := sat_mono (by positivity : 0 ≤ 1/8*Y) (by linarith : 1/8*Y ≤ s+d)
    linarith
  have g₁ : sat a^3 * sat Y/128 ≤ gap (a-d) (s+d) := by
    refine le_trans ?_ k₁
    calc sat a^3 * sat Y/128 = sat a^2 * (sat a/16) * (sat Y/8) := by ring
      _ ≤ sat (a+s)^2 * sat (a-d) * sat (s+d) := by
          have := sat_nn hd
          gcongr
  have g₂ : gap a s ≤ sat a^3 * sat Y/256 := by
    refine k₂.trans ?_
    calc 4 * (sat (a+s)^2 * sat a * sat s) ≤ 4 * ((2*sat a)^2 * sat a * (sat Y/2^12)) := by
          have := sat_nn (by linarith : 0 ≤ a+s)
          have := sat_nn hs
          gcongr
      _ = sat a^3 * sat Y/256 := by ring
  linarith

theorem curv_double {e : ℝ} (he : 0 ≤ e) : ∀ x ∈ Icc 0 (2*e), curv x ≤ 48 * (min e 1)^2 := by
  intro x hx
  rcases le_total e 1 with h|h
  · rw [min_eq_left h]
    refine (curv_le_sq hx.1).trans ?_
    have := pow_le_pow_left₀ hx.1 hx.2 2
    nlinarith
  · rw [min_eq_right h]
    linarith [curv_le hx.1]

set_option maxHeartbeats 1000000 in
/-- The second regime of the loss in real numbers. -/
theorem slow_scalar {v w h t r d d' : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hh0 : 0 ≤ h) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hku : r ≤ v + w) (hsq : h^2 = 4 * t * r^2) (h₁ : w ≤ 1/2^14 * v) (h₂ : w ≤ 1/2^14)
    (hp : d + d' = 2 * t * (v^2 - w^2)) (g₁ : |d| ≤ h/2 * (130*w)) (g₂ : |d'| ≤ h/2 * (130*w))
    (i₁ : v^2 - d ∈ Icc 0 (2*v^2)) (i₂ : w^2 + d ∈ Icc 0 (2*v^2))
    (i₃ : v^2 - d' ∈ Icc 0 (2*v^2)) (i₄ : w^2 + d' ∈ Icc 0 (2*v^2)) :
    shift (v^2) (w^2) d + shift (v^2) (w^2) d' ≤ -(sat (v^2)^3 * sat (t * v^2))/128 := by
  have he : 0 ≤ v^2 := sq_nonneg v
  have hN := curv_double he
  let m := min (v^2) 1
  have hm0 : 0 ≤ m := le_min he zero_le_one
  have ms := min_le_sat he
  have hS := sat_nn he
  have w₁ : w^2 ≤ 1/2^28 * m := by
    rcases le_total (v^2) 1 with hy|hy
    · have := pow_le_pow_left₀ hw h₁ 2
      simp only [m,min_eq_left hy]
      norm_num at this ⊢
      nlinarith
    · have := pow_le_pow_left₀ hw h₂ 2
      simp only [m,min_eq_right hy]
      norm_num at this ⊢
      linarith
  have w₂ : w^2 ≤ v^2/2 := by
    have : m ≤ v^2 := min_le_left _ _
    norm_num at w₁
    linarith
  have m₁ : v^2 ∈ Icc 0 (2*v^2) := ⟨he,by linarith⟩
  have m₂ : w^2 ∈ Icc 0 (2*v^2) := ⟨sq_nonneg w,by linarith⟩
  have T₁ := (abs_le.mp (shift_taylor le_rfl hN m₁ m₂ i₁ i₂)).2
  have T₂ := (abs_le.mp (shift_taylor le_rfl hN m₁ m₂ i₃ i₄)).2
  have hsl : sat (v^2)^3/2 ≤ slope (v^2) - slope (w^2) := by
    have l₁ := slope_lower he
    have l₂ := slope_upper (sq_nonneg w)
    have l₃ : sat (w^2) ≤ sat (v^2)/4 := by
      refine (sat_le_self (sq_nonneg w)).trans ?_
      norm_num at w₁
      linarith
    have l₄ := pow_le_pow_left₀ (sat_nn (sq_nonneg w)) l₃ 3
    have l₅ := pow_nonneg hS 3
    nlinarith
  have hr2 : r^2 ≤ 2*v^2 := by
    have : r ≤ 11/10*v := by
      norm_num at h₁
      linarith
    have := pow_le_pow_left₀ hr this 2
    nlinarith
  have hh2 : (h/2)^2 ≤ 2*(t*v^2) := by
    have := mul_le_mul_of_nonneg_left hr2 ht
    nlinarith
  have hd2 (x : ℝ) (hx : |x| ≤ h/2 * (130*w)) : x^2 ≤ 33800 * (t*v^2) * w^2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at this
    refine this.trans ?_
    calc (h/2*(130*w))^2 = 16900 * (h/2)^2 * w^2 := by ring
      _ ≤ 16900 * (2*(t*v^2)) * w^2 := by gcongr
      _ = _ := by ring
  have D₁ := hd2 d g₁
  have D₂ := hd2 d' g₂
  have hY : 0 ≤ t*v^2 := mul_nonneg ht he
  have hNw : 48*m^2 * w^2 ≤ 384/2^28 * sat (v^2)^3 := by
    have : m^3 ≤ (2*sat (v^2))^3 := pow_le_pow_left₀ hm0 ms 3
    calc 48*m^2*w^2 ≤ 48*m^2*(1/2^28*m) := by gcongr
      _ = 48/2^28 * m^3 := by ring
      _ ≤ 48/2^28 * (2*sat (v^2))^3 := by gcongr
      _ = _ := by ring
  have hquad : 2*(48*m^2)*d^2 + 2*(48*m^2)*d'^2 ≤ 1/4 * (sat (v^2)^3 * (t*v^2)) := by
    have hNn : 0 ≤ 2*(48*m^2) := by positivity
    have a₁ := mul_le_mul_of_nonneg_left (add_le_add D₁ D₂) hNn
    have a₂ := mul_le_mul_of_nonneg_left hNw (show 0 ≤ 135200*(t*v^2) by positivity)
    have a₃ : 0 ≤ sat (v^2)^3 * (t*v^2) := by positivity
    norm_num at a₂
    nlinarith
  have hsum : t*v^2 ≤ d + d' := by
    rw [hp]
    nlinarith [mul_le_mul_of_nonneg_left w₂ ht]
  have hmain : sat (v^2)^3/2 * (t*v^2) ≤ (slope (v^2) - slope (w^2)) * (d+d') :=
    mul_le_mul hsl hsum hY ((by positivity : 0 ≤ sat (v^2)^3/2).trans hsl)
  have hlast : sat (v^2)^3 * sat (t*v^2) ≤ sat (v^2)^3 * (t*v^2) :=
    mul_le_mul_of_nonneg_left (sat_le_self hY) (by positivity)
  have hpos : 0 ≤ sat (v^2)^3 * sat (t*v^2) := mul_nonneg (by positivity) (sat_nn hY)
  change shift (v^2) (w^2) d + (slope (v^2) - slope (w^2)) * d ≤ 2 * (48*m^2) * d^2 at T₁
  change shift (v^2) (w^2) d' + (slope (v^2) - slope (w^2)) * d' ≤ 2 * (48*m^2) * d'^2 at T₂
  linarith

end Tail

end Kinetic
end
