module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailCollision

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut

/-! ### Powers of the energies in one collision -/

theorem lift_one (m : ℕ) {A ρ : ℝ} (h : |ρ| ≤ A) :
    (A+ρ)^(m+2) ≤ A^(m+2) + (m+2)*ρ*A^(m+1) + 4^m*ρ^2*A^m := by
  have hA : 0 ≤ A := (abs_nonneg _).trans h
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  induction m with
  | zero => simp only [zero_add,pow_zero,pow_one,Nat.cast_zero]; nlinarith
  | succ m ih =>
    have h₃ : 0 ≤ A+ρ := by linarith
    have h₄ := mul_le_mul_of_nonneg_left ih h₃
    have hm : ((m:ℝ)+2) ≤ 2*4^m := by
      have : m + 2 ≤ 2*4^m := by
        clear ih h₄
        induction m with
        | zero => norm_num
        | succ k ih => rw [pow_succ]; omega
      exact_mod_cast this
    have h₅ : 0 ≤ ρ^2*A^(m+1) := by positivity
    have h₆ : 4^m*ρ^2*A^m*(A+ρ) ≤ 4^m*ρ^2*A^m*(2*A) := by
      refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h₇ := mul_le_mul_of_nonneg_right hm h₅
    push_cast
    calc (A+ρ)^(m+1+2) = (A+ρ)*(A+ρ)^(m+2) := by ring
      _ ≤ (A+ρ)*(A^(m+2) + (m+2)*ρ*A^(m+1) + 4^m*ρ^2*A^m) := h₄
      _ = A^(m+3) + (m+3)*ρ*A^(m+2) + (m+2)*(ρ^2*A^(m+1)) + 4^m*ρ^2*A^m*(A+ρ) := by ring
      _ ≤ A^(m+3) + (m+3)*ρ*A^(m+2) + 2*4^m*(ρ^2*A^(m+1)) + 4^m*ρ^2*A^m*(2*A) := by linarith
      _ = _ := by ring

theorem lift_two (m : ℕ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (a+c)^(m+2) ≤ a^(m+2) + c^(m+2) + 4^(m+1)*(a^(m+1)*c + a*c^(m+1)) := by
  induction m with
  | zero => simp only [zero_add,pow_one]; nlinarith [mul_nonneg ha hc]
  | succ m ih =>
    have h₄ := mul_le_mul_of_nonneg_left ih (add_nonneg ha hc)
    have h₅ : a*c^m + a^m*c ≤ a^(m+1) + c^(m+1) := by
      have h₆ : 0 ≤ (a-c)*(a^m-c^m) := by
        rcases le_total a c with h|h
        · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [pow_le_pow_left₀ ha h m])
        · exact mul_nonneg (by linarith) (by linarith [pow_le_pow_left₀ hc h m])
      have : (a-c)*(a^m-c^m) = a^(m+1) + c^(m+1) - (a*c^m + a^m*c) := by ring
      linarith
    have h₆ := mul_le_mul_of_nonneg_left h₅ (mul_nonneg ha hc)
    have h₇ : 0 ≤ a^(m+2)*c + a*c^(m+2) := by positivity
    have h₈ : (1:ℝ) ≤ 4^(m+1) := one_le_pow₀ (by norm_num)
    have h₉ := mul_le_mul_of_nonneg_left h₆ (show (0:ℝ) ≤ 4^(m+1) by positivity)
    have h₁₀ := mul_le_mul_of_nonneg_right h₈ h₇
    calc (a+c)^(m+1+2) = (a+c)*(a+c)^(m+2) := by ring
      _ ≤ _ := h₄
      _ = a^(m+3) + c^(m+3) + (a^(m+2)*c + a*c^(m+2)) + 4^(m+1)*(a^(m+2)*c + a*c^(m+2)) +
            4^(m+1)*(a*c*(a*c^m + a^m*c)) := by ring
      _ ≤ a^(m+3) + c^(m+3) + 4^(m+1)*(a^(m+2)*c + a*c^(m+2)) + 4^(m+1)*(a^(m+2)*c + a*c^(m+2)) +
            4^(m+1)*(a*c*(a^(m+1) + c^(m+1))) := by linarith
      _ ≤ a^(m+3) + c^(m+3) + 4*4^(m+1)*(a^(m+2)*c + a*c^(m+2)) := by
          have e : a*c*(a^(m+1) + c^(m+1)) = a^(m+2)*c + a*c^(m+2) := by ring
          rw [e]
          have : 0 ≤ 4^(m+1)*(a^(m+2)*c + a*c^(m+2)) := by positivity
          linarith
      _ = _ := by ring

/-- The mixed powers of the energies. -/
def mixed (m : ℕ) (x y : ℝ) : ℝ := x^(m+1)*y + x*y^(m+1)

/-- The constant of the mixed powers. -/
def mixConst (m : ℕ) : ℝ := 4^(m+1) + 4*(4^m*2^m)

theorem mix_part (m : ℕ) {x y l : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    ((1-l)*x + l*y)^(m+2) ≤ (1-l)^2*x^(m+2) + l^2*y^(m+2) + 4^(m+1)*(l*(1-l)*mixed m x y) := by
  have h2 : 0 ≤ 1-l := by linarith
  have h := lift_two m (mul_nonneg h2 hx) (mul_nonneg h0 hy)
  have p (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) : r^(m+2) ≤ r^2 ∧ r^(m+1) ≤ r :=
    ⟨pow_le_pow_of_le_one hr hr' (by omega),by simpa using pow_le_pow_of_le_one hr hr' (show 1 ≤ m+1 by omega)⟩
  have q₁ := p _ h2 (by linarith)
  have q₂ := p l h0 h1
  have a₁ : ((1-l)*x)^(m+2) ≤ (1-l)^2*x^(m+2) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right q₁.1 (by positivity)
  have a₂ : (l*y)^(m+2) ≤ l^2*y^(m+2) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right q₂.1 (by positivity)
  have a₃ : ((1-l)*x)^(m+1)*(l*y) ≤ l*(1-l)*(x^(m+1)*y) := by
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_right q₁.2 (show 0 ≤ l*(x^(m+1)*y) by positivity)
    calc _ = (1-l)^(m+1)*(l*(x^(m+1)*y)) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have a₄ : ((1-l)*x)*(l*y)^(m+1) ≤ l*(1-l)*(x*y^(m+1)) := by
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_right q₂.2 (show 0 ≤ (1-l)*(x*y^(m+1)) by positivity)
    calc _ = l^(m+1)*((1-l)*(x*y^(m+1))) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have a₅ := mul_le_mul_of_nonneg_left (add_le_add a₃ a₄) (show (0:ℝ) ≤ 4^(m+1) by positivity)
  refine h.trans ((add_le_add (add_le_add a₁ a₂) a₅).trans (le_of_eq ?_))
  unfold mixed
  ring

/-- The powers of the energies after a collision, with its mirror image. -/
theorem mix_powers (m : ℕ) {x y l ρ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h0 : 0 ≤ l) (h1 : l ≤ 1)
    (hρ : ρ^2 ≤ 4*l*(1-l)*(x*y)) :
    (((1-l)*x+l*y+ρ)^(m+2) + (l*x+(1-l)*y-ρ)^(m+2)) + (((1-l)*x+l*y-ρ)^(m+2) + (l*x+(1-l)*y+ρ)^(m+2)) -
      2*(x^(m+2)+y^(m+2)) ≤ 4*l*(1-l)*(-(x^(m+2)+y^(m+2)) + mixConst m * mixed m x y) := by
  have h2 : 0 ≤ 1-l := by linarith
  set A := (1-l)*x+l*y with hA
  set B := l*x+(1-l)*y with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hρA : |ρ| ≤ A := by
    refine abs_le_of_sq_le_sq (hρ.trans ?_) hA0
    rw [hA]; nlinarith [sq_nonneg ((1-l)*x-l*y)]
  have hρB : |ρ| ≤ B := by
    refine abs_le_of_sq_le_sq (hρ.trans ?_) hB0
    rw [hB]; nlinarith [sq_nonneg (l*x-(1-l)*y)]
  have i₁ := lift_one m hρA
  have i₂ := lift_one m (A := A) (ρ := -ρ) (by rwa [abs_neg])
  have i₃ := lift_one m hρB
  have i₄ := lift_one m (A := B) (ρ := -ρ) (by rwa [abs_neg])
  rw [neg_sq] at i₂ i₄
  have j₁ := mix_part m hx hy h0 h1
  have j₂ := mix_part m hx hy h2 (by linarith : 1-l ≤ 1)
  rw [← hA] at j₁
  have e₁ : (1-(1-l))*x + (1-l)*y = B := by rw [hB]; ring
  rw [e₁] at j₂
  have hxy : 0 ≤ x*y := mul_nonneg hx hy
  have hsum : 0 ≤ x+y := add_nonneg hx hy
  have hpow : (x+y)^m ≤ 2^m*(x^m+y^m) := by
    have hm : (x+y)^m ≤ (2*max x y)^m := pow_le_pow_left₀ hsum (by linarith [le_max_left x y,le_max_right x y]) m
    refine hm.trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total x y with h|h
    · rw [max_eq_right h]; linarith [pow_nonneg hx m]
    · rw [max_eq_left h]; linarith [pow_nonneg hy m]
  have hAm : A^m ≤ (x+y)^m := pow_le_pow_left₀ hA0 (by rw [hA]; nlinarith) m
  have hBm : B^m ≤ (x+y)^m := pow_le_pow_left₀ hB0 (by rw [hB]; nlinarith) m
  have hAB : A^m + B^m ≤ 2*(2^m*(x^m+y^m)) := by linarith
  have k₁ : ρ^2*(A^m+B^m) ≤ 4*l*(1-l)*(x*y)*(2*(2^m*(x^m+y^m))) :=
    mul_le_mul hρ hAB (by positivity) (by positivity)
  have k₂ := mul_le_mul_of_nonneg_left k₁ (show (0:ℝ) ≤ 2*4^m by positivity)
  have hmix : x*y*(x^m+y^m) = mixed m x y := by unfold mixed; ring
  have k₃ : 2*4^m*(4*l*(1-l)*(x*y)*(2*(2^m*(x^m+y^m)))) = 4*l*(1-l)*(4*(4^m*2^m)*mixed m x y) := by
    rw [← hmix]; ring
  rw [k₃] at k₂
  have f₁ : (A-ρ)^(m+2) = (A+-ρ)^(m+2) := by ring
  have f₂ : (B-ρ)^(m+2) = (B+-ρ)^(m+2) := by ring
  rw [f₁,f₂]
  have g₁ : (A+ρ)^(m+2) + (A+-ρ)^(m+2) + ((B+ρ)^(m+2) + (B+-ρ)^(m+2)) ≤
      2*A^(m+2) + 2*B^(m+2) + 2*4^m*(ρ^2*(A^m+B^m)) := by nlinarith
  unfold mixConst
  nlinarith

/-- The mean-free part of the energy exchange is small if one velocity is small. -/
theorem exchange_rest {c k : Vel} (hk : k ≠ 0) (σ : Direction) :
    (Tail.half k σ * (‖c + (1/2:ℝ) • k‖^2 - ‖c - (1/2:ℝ) • k‖^2) - Tail.gain c k σ)^2 ≤
      4*Tail.half k σ*(1-Tail.half k σ)*(‖c + (1/2:ℝ) • k‖^2 * ‖c - (1/2:ℝ) • k‖^2) := by
  have hn : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  have hn2 : (0:ℝ) < ‖k‖^2 := by positivity
  let u : Vel := ‖k‖ • σ.val
  have hu : ‖u‖ = ‖k‖ := norm_direction_scaled k σ
  have hcos : inner ℝ k u = Real.cos (angle k σ) * ‖k‖^2 := by
    have h₁ : Real.cos (angle k σ) = inner ℝ k σ.val / ‖k‖ := by
      have hb := abs_le.mp (abs_real_inner_le_norm k σ.val)
      have hσ : ‖σ.val‖ = 1 := by simpa using σ.2
      rw [hσ,mul_one] at hb
      have hp : 0 < ‖k‖ := norm_pos_iff.mpr hk
      rw [angle,Real.cos_arccos]
      · rw [le_div_iff₀ hp]; linarith
      · rw [div_le_iff₀ hp]; linarith
    change inner ℝ k (‖k‖ • σ.val) = _
    rw [real_inner_smul_right,h₁]
    field_simp
  set z := Real.cos (angle k σ) with hz
  have hhalf : Tail.half k σ = (1-z)/2 := rfl
  have hgain : Tail.gain c k σ = inner ℝ c k - inner ℝ c u := by
    have : Tail.gain c k σ = -inner ℝ c (u - k) := rfl
    rw [this,inner_sub_right]; ring
  have hcs := abs_real_inner_le_norm (‖k‖^2 • c - (inner ℝ c k) • k) (u - z • k)
  have hi : inner ℝ (‖k‖^2 • c - (inner ℝ c k) • k) (u - z • k) = ‖k‖^2 * (inner ℝ c u - z * inner ℝ c k) := by
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hcos,real_inner_self_eq_norm_sq]
    ring
  have h₁ : ‖‖k‖^2 • c - (inner ℝ c k) • k‖^2 = ‖k‖^2 * (‖k‖^2*‖c‖^2 - (inner ℝ c k)^2) := by
    rw [norm_sub_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right]
    simp only [Real.norm_eq_abs,abs_of_pos hn2,mul_pow,sq_abs]
    ring
  have h₂ : ‖u - z • k‖^2 = ‖k‖^2*(1-z^2) := by
    rw [norm_sub_sq_real,norm_smul z k,real_inner_smul_right,real_inner_comm,hcos,hu,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  have h₃ : (‖k‖^2 * (inner ℝ c u - z * inner ℝ c k))^2 ≤ ‖k‖^2*(‖k‖^2*‖c‖^2 - (inner ℝ c k)^2)*(‖k‖^2*(1-z^2)) := by
    rw [← h₁,← h₂,← mul_pow,← hi,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  have h₄ : (inner ℝ c u - z * inner ℝ c k)^2 ≤ (‖k‖^2*‖c‖^2 - (inner ℝ c k)^2)*(1-z^2) := by
    have e₁ : (‖k‖^2 * (inner ℝ c u - z * inner ℝ c k))^2 = (‖k‖^2)^2*(inner ℝ c u - z * inner ℝ c k)^2 := by ring
    have e₂ : ‖k‖^2*(‖k‖^2*‖c‖^2 - (inner ℝ c k)^2)*(‖k‖^2*(1-z^2)) =
      (‖k‖^2)^2*((‖k‖^2*‖c‖^2 - (inner ℝ c k)^2)*(1-z^2)) := by ring
    rw [e₁,e₂] at h₃
    exact le_of_mul_le_mul_left h₃ (by positivity)
  have hz2 : 0 ≤ 1-z^2 := by
    have a := Real.neg_one_le_cos (angle k σ)
    have b := Real.cos_le_one (angle k σ)
    rw [← hz] at a b
    nlinarith
  have hx : ‖c + (1/2:ℝ) • k‖^2 = ‖c‖^2 + inner ℝ c k + ‖k‖^2/4 := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow]; norm_num; ring
  have hy : ‖c - (1/2:ℝ) • k‖^2 = ‖c‖^2 - inner ℝ c k + ‖k‖^2/4 := by
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow]; norm_num; ring
  have hxy : ‖k‖^2*‖c‖^2 - (inner ℝ c k)^2 ≤ ‖c + (1/2:ℝ) • k‖^2 * ‖c - (1/2:ℝ) • k‖^2 := by
    rw [hx,hy]; nlinarith [sq_nonneg (‖c‖^2 - ‖k‖^2/4)]
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_right hxy hz2)
  have e₁ : Tail.half k σ * (‖c + (1/2:ℝ) • k‖^2 - ‖c - (1/2:ℝ) • k‖^2) - Tail.gain c k σ =
      inner ℝ c u - z * inner ℝ c k := by
    rw [Tail.energy_gap,hhalf,hgain]; ring
  rw [e₁,hhalf]
  refine h₅.trans (le_of_eq ?_)
  ring

/-- The change of the powers of the energies in a collision. -/
def leapPow (m : ℕ) (c k : Vel) (σ : Direction) : ℝ :=
  (‖c + (1/2:ℝ) • (‖k‖ • σ.val)‖^2)^(m+2) + (‖c - (1/2:ℝ) • (‖k‖ • σ.val)‖^2)^(m+2) -
    ((‖c + (1/2:ℝ) • k‖^2)^(m+2) + (‖c - (1/2:ℝ) • k‖^2)^(m+2))

/-- The weight of the exchanged energy. -/
def turnover (k : Vel) (σ : Direction) : ℝ := 4*Tail.half k σ*(1-Tail.half k σ)

/-- One collision and its mirror image. The large energies lose, up to mixed powers. -/
theorem leap_pair (m : ℕ) (c : Vel) {k : Vel} (hk : k ≠ 0) (σ : Direction) :
    leapPow m c k σ + leapPow m c k (dirMap (axialTurn k) σ) ≤ turnover k σ *
      (-((‖c + (1/2:ℝ) • k‖^2)^(m+2) + (‖c - (1/2:ℝ) • k‖^2)^(m+2)) +
        mixConst m * mixed m (‖c + (1/2:ℝ) • k‖^2) (‖c - (1/2:ℝ) • k‖^2)) := by
  have hp := Tail.gain_pair hk c σ
  have hr := exchange_rest (c := c) hk σ
  unfold leapPow turnover
  rw [Tail.post_first,Tail.post_second,Tail.post_first,Tail.post_second]
  set x := ‖c + (1/2:ℝ) • k‖^2
  set y := ‖c - (1/2:ℝ) • k‖^2
  set l := Tail.half k σ
  set g := Tail.gain c k σ
  have hg : Tail.gain c k (dirMap (axialTurn k) σ) = 2*l*(x-y) - g := by linarith
  rw [hg]
  have h := mix_powers m (x := x) (y := y) (l := l) (ρ := l*(x-y)-g) (sq_nonneg _) (sq_nonneg _) (Tail.half_nn k σ)
    (Tail.half_le k σ) hr
  have e₁ : (1-l)*x+l*y+(l*(x-y)-g) = x - g := by ring
  have e₂ : l*x+(1-l)*y-(l*(x-y)-g) = y + g := by ring
  have e₃ : (1-l)*x+l*y-(l*(x-y)-g) = x - (2*l*(x-y)-g) := by ring
  have e₄ : l*x+(1-l)*y+(l*(x-y)-g) = y + (2*l*(x-y)-g) := by ring
  rw [e₁,e₂,e₃,e₄] at h
  linarith

/-! ### Powers of one velocity -/

/-- The loss at large velocities beats the other terms, at each level. -/
theorem level_bound {γ c₀ a d : ℝ} (hγ : 0 < γ) (h1 : γ ≤ 1) (hc : 0 < c₀) (ha : 0 ≤ a) (hd : 0 ≤ d) (m : ℕ) :
    ∃ H, 0 ≤ H ∧ ∀ M s : ℝ, 1 ≤ M → 0 ≤ s →
      -(c₀*(s^γ*(s^2)^(m+2))) + a*(s^2)^(m+2) + d*(s^γ*(s^2)^(m+1)) ≤
        -(c₀/2*M^γ)*(s^2)^(m+2) + H*(M^γ*(M^2)^(m+1))*s^2 := by
  let q := (a+d+c₀/2)/c₀
  have hq : 0 < q := by positivity
  let L := max 1 (q^(1/γ))
  have hL : 1 ≤ L := le_max_left _ _
  have hL0 : 0 < L := by linarith
  have hLq : a+d+c₀/2 ≤ c₀*L^γ := by
    have h₁ : q ≤ L^γ := by
      calc q = (q^(1/γ))^γ := by rw [← Real.rpow_mul hq.le,one_div,inv_mul_cancel₀ hγ.ne',Real.rpow_one]
        _ ≤ L^γ := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hγ.le
    have h₂ := mul_le_mul_of_nonneg_left h₁ hc.le
    simp only [q] at h₂
    rwa [mul_div_cancel₀ _ hc.ne'] at h₂
  have hLg : 0 ≤ L^γ := by positivity
  refine ⟨(a+d*L^γ+c₀/2)*(L^2)^(m+1),by positivity,fun M s hM hs => ?_⟩
  have hM0 : 0 < M := by linarith
  have hMg : 1 ≤ M^γ := Real.one_le_rpow hM hγ.le
  have hsg : 0 ≤ s^γ := Real.rpow_nonneg hs _
  rcases le_total (L*M) s with h|h
  · have hs1 : 1 ≤ s := (one_le_mul_of_one_le_of_one_le hL hM).trans h
    have h₁ : L^γ*M^γ ≤ s^γ := by rw [← Real.mul_rpow hL0.le hM0.le]; exact Real.rpow_le_rpow (by positivity) h hγ.le
    have h₂ : s^γ ≤ s^2 := by
      calc s^γ ≤ s^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
        _ = s^2 := Real.rpow_two s
    have h₃ : s^γ*(s^2)^(m+1) ≤ (s^2)^(m+2) := by
      calc _ ≤ s^2*(s^2)^(m+1) := mul_le_mul_of_nonneg_right h₂ (by positivity)
        _ = _ := by ring
    have h₄ : a+d+c₀/2*M^γ ≤ c₀*s^γ := by
      have h₅ := mul_le_mul_of_nonneg_left h₁ hc.le
      have h₆ := mul_le_mul_of_nonneg_right hLq (by linarith : 0 ≤ M^γ)
      nlinarith
    have h₅ := mul_le_mul_of_nonneg_right h₄ (show 0 ≤ (s^2)^(m+2) by positivity)
    have h₆ := mul_le_mul_of_nonneg_left h₃ hd
    have h₇ : 0 ≤ (a+d*L^γ+c₀/2)*(L^2)^(m+1)*(M^γ*(M^2)^(m+1))*s^2 := by positivity
    nlinarith
  · have hZ : s^2 ≤ L^2*M^2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hs h 2
    have hZ1 : 1 ≤ L^2*M^2 := by rw [← mul_pow]; exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le hL hM)
    have hg : s^γ ≤ L^γ*M^γ := by rw [← Real.mul_rpow hL0.le hM0.le]; exact Real.rpow_le_rpow hs h hγ.le
    have e₀ : (L^2*M^2)^(m+1) = (L^2)^(m+1)*(M^2)^(m+1) := mul_pow _ _ _
    set Z := (L^2)^(m+1)*(M^2)^(m+1)
    have hZ0 : 0 ≤ Z := by positivity
    have h₁ : (s^2)^(m+2) ≤ Z*s^2 := by
      calc (s^2)^(m+2) = (s^2)^(m+1)*s^2 := by ring
        _ ≤ (L^2*M^2)^(m+1)*s^2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hZ _) (by positivity)
        _ = _ := by rw [e₀]
    have h₂ : (s^2)^(m+1) ≤ Z*s^2 := by
      calc (s^2)^(m+1) = (s^2)^m*s^2 := by ring
        _ ≤ (L^2*M^2)^m*s^2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hZ _) (by positivity)
        _ ≤ (L^2*M^2)^(m+1)*s^2 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hZ1 (by omega)) (by positivity)
        _ = _ := by rw [e₀]
    have h₃ : s^γ*(s^2)^(m+1) ≤ (L^γ*M^γ)*(Z*s^2) := mul_le_mul hg h₂ (by positivity) (by positivity)
    have h₄ : a*(s^2)^(m+2) ≤ a*(M^γ*(Z*s^2)) := by
      refine mul_le_mul_of_nonneg_left (h₁.trans ?_) ha
      exact le_mul_of_one_le_left (by positivity) hMg
    have h₅ := mul_le_mul_of_nonneg_left h₃ hd
    have h₆ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ c₀/2*M^γ by positivity)
    have h₇ : 0 ≤ c₀*(s^γ*(s^2)^(m+2)) := by positivity
    have e : (a+d*L^γ+c₀/2)*(L^2)^(m+1)*(M^γ*(M^2)^(m+1))*s^2 =
        a*(M^γ*(Z*s^2)) + d*((L^γ*M^γ)*(Z*s^2)) + c₀/2*M^γ*(Z*s^2) := by simp only [Z]; ring
    rw [e]
    linarith

/-- The mixed powers times the rate. -/
theorem mixed_rate {γ : ℝ} (hγ : 0 ≤ γ) (h1 : γ ≤ 1) (m : ℕ) (v w : Vel) :
    ‖v-w‖^γ * mixed m (‖v‖^2) (‖w‖^2) ≤ 3*(‖v‖^γ*(‖v‖^2)^(m+1)*‖w‖^2 + ‖w‖^γ*(‖w‖^2)^(m+1)*‖v‖^2) := by
  have hs : ‖v-w‖^γ ≤ ‖v‖^γ + ‖w‖^γ := by
    refine (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le v w) hγ).trans ?_
    exact Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hγ h1
  have key (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
      s^γ*((r^2)^(m+1)*s^2) ≤ r^γ*(r^2)^(m+1)*s^2 + s^γ*(s^2)^(m+1)*r^2 := by
    have p₁ := Real.rpow_nonneg hr γ
    have p₂ := Real.rpow_nonneg hs γ
    rcases le_total s r with h|h
    · have h₁ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs h hγ) (show 0 ≤ (r^2)^(m+1)*s^2 by positivity)
      have h₂ : 0 ≤ s^γ*(s^2)^(m+1)*r^2 := by positivity
      linarith
    · have h₁ : (r^2)^m ≤ (s^2)^m := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hr h 2) m
      have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ s^γ*(r^2*s^2) by positivity)
      have h₃ : 0 ≤ r^γ*(r^2)^(m+1)*s^2 := by positivity
      have e₁ : s^γ*((r^2)^(m+1)*s^2) = s^γ*(r^2*s^2)*(r^2)^m := by ring
      have e₂ : s^γ*(s^2)^(m+1)*r^2 = s^γ*(r^2*s^2)*(s^2)^m := by ring
      rw [e₁,e₂]
      linarith
  have k₁ := key ‖v‖ ‖w‖ (norm_nonneg _) (norm_nonneg _)
  have k₂ := key ‖w‖ ‖v‖ (norm_nonneg _) (norm_nonneg _)
  have h₀ : 0 ≤ mixed m (‖v‖^2) (‖w‖^2) := by unfold mixed; positivity
  have h₁ := mul_le_mul_of_nonneg_right hs h₀
  refine h₁.trans ?_
  have e : (‖v‖^γ + ‖w‖^γ) * mixed m (‖v‖^2) (‖w‖^2) = ‖v‖^γ*(‖v‖^2)^(m+1)*‖w‖^2 + ‖w‖^γ*(‖w‖^2)^(m+1)*‖v‖^2 +
      ‖w‖^γ*((‖v‖^2)^(m+1)*‖w‖^2) + ‖v‖^γ*((‖w‖^2)^(m+1)*‖v‖^2) := by unfold mixed; ring
  rw [e]
  linarith

/-! ### The differential inequality -/

theorem ac_smooth {f : ℝ → ℝ} {a b : ℝ} (hf : ContDiff ℝ 1 f) : AbsolutelyContinuousOnInterval f a b := by
  have h : ContDiffOn ℝ 1 f (uIcc a b) := hf.contDiffOn
  apply h.absolutelyContinuousOnInterval <;> norm_num

/-- A quantity that loses at each level gains a bound that does not depend on its initial value. -/
theorem gain_ode {κ H g : ℝ} (hκ : 0 < κ) (hH : 0 ≤ H) (hg : 0 ≤ g) :
    ∃ C, 0 ≤ C ∧ ∀ (y Y : ℝ → ℝ) (t : ℝ), 0 < t → IntegrableOn Y (Ioc 0 t) →
      (∀ s ∈ Icc 0 t, y s - y 0 = ∫ τ in Ioc 0 s, Y τ) →
      (∀ᵐ τ ∂volume.restrict (Ioc 0 t), ∀ z : ℝ, 1 ≤ z → Y τ ≤ -(κ*z)*y τ + H*z^(1+g)) →
      y t ≤ C*(1+t^(-g)) := by
  obtain ⟨a,ha⟩ := exists_nat_ge (max (g+1) κ)
  have ha1 : g+1 ≤ a := (le_max_left _ _).trans ha
  have ha2 : κ ≤ a := (le_max_right _ _).trans ha
  have ha0 : 0 < (a:ℝ) := by linarith
  have han : a ≠ 0 := by rintro rfl; simp at ha0
  let L : ℝ := a/κ
  have hL : 1 ≤ L := (one_le_div hκ).mpr ha2
  have hL0 : 0 < L := by linarith
  refine ⟨H*L^(1+g),by positivity,fun y Y t ht hY hy hode => ?_⟩
  let h := min t 1
  have hh : 0 < h := lt_min ht one_pos
  have hh1 : h ≤ 1 := min_le_right _ _
  let s₀ := t-h
  have hs₀ : 0 ≤ s₀ := by simp only [s₀,h]; linarith [min_le_left t 1]
  have hst : s₀ ≤ t := by simp only [s₀]; linarith
  have hYi : IntervalIntegrable Y volume 0 t := by rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  have hsub : uIcc s₀ t ⊆ uIcc 0 t := by
    rw [uIcc_of_le hst,uIcc_of_le ht.le]
    exact Icc_subset_Icc hs₀ le_rfl
  have hac0 : AbsolutelyContinuousOnInterval y 0 t := by
    have h₁ := hYi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
    have h₂ : AbsolutelyContinuousOnInterval (fun s => (∫ τ in (0:ℝ)..s, Y τ) + y 0) 0 t :=
      h₁.add (ac_smooth contDiff_const)
    refine h₂.congr ?_
    intro s hs
    rw [uIcc_of_le ht.le] at hs
    have := hy s hs
    simp only
    rw [intervalIntegral.integral_of_le hs.1]
    linarith
  have hac := hac0.mono hsub
  have hdy : ∀ᵐ τ, τ ∈ Ioc 0 t → HasDerivAt y (Y τ) τ := by
    have hne : ∀ᵐ τ : ℝ, τ ≠ t := by simp [ae_iff]
    filter_upwards [hYi.ae_hasDerivAt_integral,hne] with τ h₁ h₂ hτ
    have hτ' : τ ∈ uIcc 0 t := by rw [uIcc_of_le ht.le]; exact ⟨hτ.1.le,hτ.2⟩
    have h₃ := (h₁ hτ' 0 (by simp)).add_const (y 0)
    refine h₃.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hτ.1 (lt_of_le_of_ne hτ.2 h₂)] with s hs
    have := hy s ⟨hs.1.le,hs.2.le⟩
    rw [intervalIntegral.integral_of_le hs.1.le]
    linarith
  let F (τ : ℝ) : ℝ := (τ-s₀)^a * y τ
  have hpac : AbsolutelyContinuousOnInterval (fun τ : ℝ => (τ-s₀)^a) s₀ t :=
    ac_smooth (by fun_prop)
  have hFac : AbsolutelyContinuousOnInterval F s₀ t := hpac.mul hac
  have hF := hFac.integral_deriv_eq_sub
  have hF0 : F s₀ = 0 := by simp [F,han]
  have hFt : F t = h^a * y t := by simp only [F,s₀]; congr 2; ring
  rw [hF0,sub_zero,hFt] at hF
  let D : ℝ := H*L^(1+g)*h^((a:ℝ)-1-g)
  have hbound : (∫ τ in s₀..t, deriv F τ) ≤ D*h := by
    have h₁ : (∫ τ in s₀..t, deriv F τ) ≤ ∫ _ in s₀..t, D := by
      refine intervalIntegral.integral_mono_ae_restrict hst hFac.intervalIntegrable_deriv intervalIntegrable_const ?_
      rw [Filter.EventuallyLE,ae_restrict_iff' measurableSet_Icc]
      have hode' : ∀ᵐ τ : ℝ, τ ∈ Ioc 0 t → ∀ z : ℝ, 1 ≤ z → Y τ ≤ -(κ*z)*y τ + H*z^(1+g) :=
        (ae_restrict_iff' measurableSet_Ioc).mp hode
      have hne : ∀ᵐ τ : ℝ, τ ≠ s₀ := by simp [ae_iff]
      filter_upwards [hdy,hode',hne] with τ h₂ h₃ h₄ hτ
      have hτ1 : s₀ < τ := lt_of_le_of_ne hτ.1 (Ne.symm h₄)
      have hτ0 : τ ∈ Ioc 0 t := ⟨hs₀.trans_lt hτ1,hτ.2⟩
      set r := τ-s₀ with hr
      have hr0 : 0 < r := by linarith
      have hrh : r ≤ h := by have := hτ.2; simp only [hr,s₀]; linarith
      have h₅ : HasDerivAt F (a*r^(a-1)*1*y τ + r^a*Y τ) τ :=
        (((hasDerivAt_id' τ).sub_const s₀).pow a).mul (h₂ hτ0)
      rw [h₅.deriv,mul_one]
      have hz : 1 ≤ L/r := (one_le_div hr0).mpr (by linarith)
      have h₆ := mul_le_mul_of_nonneg_left (h₃ hτ0 _ hz) (show 0 ≤ r^a by positivity)
      have hra : r^a = r^(a-1)*r := by rw [← pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr han)]
      have h₇ : r^a*(-(κ*(L/r))*y τ) = -(a*r^(a-1)*y τ) := by
        have : κ*L = a := by simp only [L]; field_simp
        rw [hra]
        calc _ = -((κ*L)*(r/r)*r^(a-1)*y τ) := by ring
          _ = _ := by rw [this,div_self hr0.ne',mul_one]
      have h₈ : r^a*(H*(L/r)^(1+g)) = H*L^(1+g)*r^((a:ℝ)-1-g) := by
        rw [Real.div_rpow hL0.le hr0.le,← Real.rpow_natCast r a]
        have : r^((a:ℝ)-1-g) = r^(a:ℝ)/r^(1+g) := by rw [← Real.rpow_sub hr0]; congr 1; ring
        rw [this]; ring
      have h₉ : r^((a:ℝ)-1-g) ≤ h^((a:ℝ)-1-g) := Real.rpow_le_rpow hr0.le hrh (by linarith)
      have h₁₀ := mul_le_mul_of_nonneg_left h₉ (show 0 ≤ H*L^(1+g) by positivity)
      rw [mul_add,h₇,h₈] at h₆
      simp only [D]
      linarith
    refine h₁.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const,smul_eq_mul]
    simp only [s₀]; ring
  rw [hF] at hbound
  have e₁ : D*h = H*L^(1+g)*(h^a*h^(-g)) := by
    simp only [D]
    have : h^((a:ℝ)-1-g)*h = h^a*h^(-g) := by
      rw [← Real.rpow_natCast h a,← Real.rpow_add hh]
      nth_rw 2 [← Real.rpow_one h]
      rw [← Real.rpow_add hh]
      congr 1; ring
    rw [mul_assoc,this]
  have hha : 0 < h^a := by positivity
  have h₁ : y t ≤ H*L^(1+g)*h^(-g) := by
    refine le_of_mul_le_mul_left ?_ hha
    rw [e₁] at hbound
    linarith
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have htg : 0 ≤ t^(-g) := by positivity
  rcases le_total t 1 with h₂|h₂
  · simp only [h,min_eq_left h₂]; linarith
  · simp only [h,min_eq_right h₂,Real.one_rpow]; linarith

/-- Moments between the second and a higher one. -/
theorem power_between {q p s M : ℝ} (hq : 2 ≤ q) (hp : q ≤ p) (hs : 0 ≤ s) (hM : 0 < M) :
    s^q ≤ M^(q-2)*s^2 + M^(q-p)*s^p := by
  rcases hs.eq_or_lt with rfl|hs0
  · rw [Real.zero_rpow (by linarith)]
    positivity
  have e₁ : s^q = s^(q-2)*s^2 := by rw [← Real.rpow_two,← Real.rpow_add hs0]; congr 1; ring
  have e₂ : s^q = s^(q-p)*s^p := by rw [← Real.rpow_add hs0]; congr 1; ring
  rcases le_total s M with h|h
  · rw [e₁]
    have h₁ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs h (by linarith : 0 ≤ q-2)) (sq_nonneg s)
    have h₂ : 0 ≤ M^(q-p)*s^p := by positivity
    linarith
  · rw [e₂]
    have h₁ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hM h (by linarith : q-p ≤ 0)) (Real.rpow_nonneg hs p)
    have h₂ : 0 ≤ M^(q-2)*s^2 := by positivity
    linarith

end Kinetic.NoCut
end
