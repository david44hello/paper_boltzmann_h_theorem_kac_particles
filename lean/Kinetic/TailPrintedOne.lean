module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailPrintedPair
public import Kinetic.TailCollision

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed

/-! The test function of Section 6 and Lemma 6.3. -/

/-- The test function φ_R. -/
def phiR (R : ℝ) : Density := fun v => R^2 * rise (‖v‖^2/R^2)
/-- The weight κ_R, the energy times the second derivative of Ω_R. -/
def kappaR (R : ℝ) (v : Vel) : ℝ := ‖v‖^2 * (rise2 (‖v‖^2/R^2)/R^2)
/-- The function L_R. -/
def lossR (R : ℝ) (v : Vel) (θ : ℝ) : ℝ := min (θ^2 * ‖v‖^2 * rise1 (‖v‖^2/R^2)) (θ * R * ‖v‖)

/-- Two orthogonal unit vectors that are orthogonal to `k`. -/
structure Frame (k e₁ e₂ : Vel) : Prop where
  one : ‖e₁‖ = 1
  two : ‖e₂‖ = 1
  cross : inner ℝ e₁ e₂ = 0
  axis₁ : inner ℝ k e₁ = 0
  axis₂ : inner ℝ k e₂ = 0

/-- The relative velocity after a collision with the angle `θ`. The angle `α` runs over the circle. -/
def turned (k e₁ e₂ : Vel) (θ α : ℝ) : Vel :=
  Real.cos θ • k + (‖k‖ * Real.sin θ) • (Real.cos α • e₁ + Real.sin α • e₂)

/-- The change of the test function in a collision of `v` and `w` with the relative velocity `y` after it. -/
def change (R : ℝ) (v w y : Vel) : ℝ :=
  phiR R ((1/2:ℝ) • (v+w) + (1/2:ℝ) • y) + phiR R ((1/2:ℝ) • (v+w) - (1/2:ℝ) • y) - phiR R v - phiR R w

/-- Lemma 6.3. One collision. -/
def lemOne : Prop :=
  ∃ c₀ > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ R ≥ (1:ℝ), ∀ v w : Vel, ‖w‖ ≤ ‖v‖ → ∀ θ, 0 < θ → θ ≤ Real.pi/2 →
    ∀ e₁ e₂, Frame (v-w) e₁ e₂ →
      (‖w‖ ≤ c₀ * min ‖v‖ R → circleMean (fun α => change R v w (turned (v-w) e₁ e₂ θ α)) ≤ -c * lossR R v θ) ∧
      circleMean (fun α => change R v w (turned (v-w) e₁ e₂ θ α)) ≤ C * lossR R v θ ∧
      (‖v-w‖ ≤ ‖v‖/2 →
        (∀ α, |change R v w (turned (v-w) e₁ e₂ θ α)| ≤ C * θ * ‖v-w‖^2 * kappaR R v) ∧
        |circleMean (fun α => change R v w (turned (v-w) e₁ e₂ θ α))| ≤ C * θ^2 * ‖v-w‖^2 * kappaR R v)

/-! ### The energies after the collision -/

variable {c k m y : Vel} {R θ : ℝ}

/-- The change, if the energy `g` passes from the first to the second particle. -/
theorem change_shift (hR : 0 < R) {v w y : Vel} {g : ℝ} (h₁ : ‖(1/2:ℝ) • (v+w) + (1/2:ℝ) • y‖^2 = ‖v‖^2 - g)
    (h₂ : ‖(1/2:ℝ) • (v+w) - (1/2:ℝ) • y‖^2 = ‖w‖^2 + g) :
    change R v w y = R^2 * shiftBy (‖v‖^2/R^2) (‖w‖^2/R^2) (g/R^2) := by
  unfold change phiR shiftBy
  rw [h₁,h₂,sub_div,add_div]
  ring

theorem center_energy (v w : Vel) {y : Vel} (hy : ‖y‖ = ‖v-w‖) :
    ‖(1/2:ℝ) • (v+w) + (1/2:ℝ) • y‖^2 = ‖v‖^2 - inner ℝ ((1/2:ℝ) • (v+w)) ((v-w)-y) ∧
    ‖(1/2:ℝ) • (v+w) - (1/2:ℝ) • y‖^2 = ‖w‖^2 + inner ℝ ((1/2:ℝ) • (v+w)) ((v-w)-y) ∧
    inner ℝ ((1/2:ℝ) • (v+w)) (v-w) = (‖v‖^2-‖w‖^2)/2 := by
  have h₁ : inner ℝ ((1/2:ℝ) • (v+w)) (v-w) = (‖v‖^2-‖w‖^2)/2 := by
    simp only [real_inner_smul_left,inner_add_left,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm w v]; ring
  have h₂ : ‖(1/2:ℝ) • (v+w)‖^2 + ‖v-w‖^2/4 = (‖v‖^2+‖w‖^2)/2 := by
    rw [norm_smul,mul_pow,norm_add_sq_real,norm_sub_sq_real]; norm_num; ring
  refine ⟨?_,?_,h₁⟩
  · rw [norm_add_sq_real,norm_smul (1/2:ℝ) y,mul_pow,hy,real_inner_smul_right,inner_sub_right,h₁,show ‖(1/2:ℝ)‖^2 = 1/4 by norm_num]
    linarith
  · rw [norm_sub_sq_real,norm_smul (1/2:ℝ) y,mul_pow,hy,real_inner_smul_right,inner_sub_right,h₁,show ‖(1/2:ℝ)‖^2 = 1/4 by norm_num]
    linarith

/-- The part of the center that is orthogonal to the relative velocity. -/
theorem center_bessel (v w : Vel) {m : Vel} (hm : ‖m‖ = ‖v-w‖) (hkm : inner ℝ (v-w) m = 0) :
    (inner ℝ ((1/2:ℝ) • (v+w)) m)^2 ≤ ‖v‖^2 * ‖w‖^2 := by
  set c := (1/2:ℝ) • (v+w) with hc
  set k := v-w with hk
  have h₁ : inner ℝ c k = (‖v‖^2-‖w‖^2)/2 := (center_energy v w (y := k) rfl).2.2
  have h₂ : ‖c‖^2 + ‖k‖^2/4 = (‖v‖^2+‖w‖^2)/2 := by
    rw [hc,hk,norm_smul,mul_pow,norm_add_sq_real,norm_sub_sq_real]; norm_num; ring
  have h₃ : (inner ℝ c m)^2 + (inner ℝ c k)^2 ≤ ‖c‖^2*‖k‖^2 := by
    by_cases h0 : k = 0
    · have : m = 0 := norm_eq_zero.mp (by rw [hm,h0,norm_zero])
      simp [h0,this]
    have hk0 : 0 < ‖k‖^2 := by have := norm_pos_iff.mpr h0; positivity
    have hp := sq_nonneg ‖‖k‖^2 • c - (inner ℝ c k) • k - (inner ℝ c m) • m‖
    have hmk : inner ℝ m k = 0 := by rw [real_inner_comm]; exact hkm
    have e : ‖‖k‖^2 • c - (inner ℝ c k) • k - (inner ℝ c m) • m‖^2 = ‖k‖^2*(‖c‖^2*‖k‖^2 - ((inner ℝ c m)^2 + (inner ℝ c k)^2)) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hkm,hmk,real_inner_self_eq_norm_sq,
        real_inner_comm c k,real_inner_comm c m,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hm]
      ring
    rw [e] at hp
    have := (mul_nonneg_iff_of_pos_left hk0).mp hp
    linarith
  have h₄ : ‖c‖^2*‖k‖^2 ≤ ((‖v‖^2+‖w‖^2)/2)^2 := by nlinarith [sq_nonneg (‖c‖^2-‖k‖^2/4)]
  rw [h₁] at h₃
  nlinarith

theorem angle_share (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi/2) : 0 ≤ (1-Real.cos θ)/2 ∧ (1-Real.cos θ)/2 ≤ 1/2 ∧
    θ^2 ≤ 10*((1-Real.cos θ)/2) ∧ (1-Real.cos θ)/2 ≤ θ^2/4 ∧ Real.sin θ^2 ≤ 4*((1-Real.cos θ)/2) := by
  have h₁ := Real.cos_le_one θ
  have h₂ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) h1
  have h₃ := Real.cos_le_one_sub_mul_cos_sq (x := θ) (by rw [abs_of_nonneg h0]; linarith [Real.pi_pos])
  have h₄ := Real.one_sub_sq_div_two_le_cos (x := θ)
  have h₅ := Real.sin_sq_add_cos_sq θ
  refine ⟨by linarith,by linarith,?_,by linarith,by nlinarith⟩
  have h₆ : 2/10*θ^2 ≤ 2/Real.pi^2*θ^2 := by
    gcongr
    nlinarith [Real.pi_lt_d2,Real.pi_pos]
  linarith

/-- The two collisions of a pair of opposite directions. -/
structure Turn (v w m : Vel) (R θ h : ℝ) : Prop where
  plus : change R v w (Real.cos θ • (v-w) + Real.sin θ • m) =
    R^2 * shiftBy (‖v‖^2/R^2) (‖w‖^2/R^2) ((1-Real.cos θ)/2*(‖v‖^2/R^2-‖w‖^2/R^2)+h)
  minus : change R v w (Real.cos θ • (v-w) - Real.sin θ • m) =
    R^2 * shiftBy (‖v‖^2/R^2) (‖w‖^2/R^2) ((1-Real.cos θ)/2*(‖v‖^2/R^2-‖w‖^2/R^2)-h)
  small : h^2 ≤ 4*((1-Real.cos θ)/2*(‖v‖^2/R^2))*(‖w‖^2/R^2)
  in₁ : (1-Real.cos θ)/2*(‖v‖^2/R^2-‖w‖^2/R^2)+h ∈ Icc (-(‖w‖^2/R^2)) (‖v‖^2/R^2)
  in₂ : (1-Real.cos θ)/2*(‖v‖^2/R^2-‖w‖^2/R^2)-h ∈ Icc (-(‖w‖^2/R^2)) (‖v‖^2/R^2)

theorem turned_norm {k m : Vel} (hm : ‖m‖ = ‖k‖) (hkm : inner ℝ k m = 0) (τ : ℝ) :
    ‖Real.cos τ • k + Real.sin τ • m‖ = ‖k‖ ∧ ‖Real.cos τ • k - Real.sin τ • m‖ = ‖k‖ := by
  have hm2 : ‖m‖^2 = ‖k‖^2 := by rw [hm]
  have key (a b : ℝ) (h : a^2+b^2 = 1) : ‖a • k + b • m‖ = ‖k‖ := by
    have : ‖a • k + b • m‖^2 = ‖k‖^2 := by
      rw [norm_add_sq_real,norm_smul,norm_smul,mul_pow,mul_pow,real_inner_smul_left,real_inner_smul_right,hkm,hm2,
        Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
      linear_combination ‖k‖^2 * h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
  refine ⟨key _ _ (Real.cos_sq_add_sin_sq τ),?_⟩
  have := key (Real.cos τ) (-Real.sin τ) (by rw [neg_sq]; exact Real.cos_sq_add_sin_sq τ)
  rwa [neg_smul,← sub_eq_add_neg] at this

theorem turn_exists (v w : Vel) {m : Vel} (hm : ‖m‖ = ‖v-w‖) (hkm : inner ℝ (v-w) m = 0) (hR : 0 < R) (h0 : 0 ≤ θ)
    (h1 : θ ≤ Real.pi/2) : Turn v w m R θ (-(Real.sin θ * inner ℝ ((1/2:ℝ) • (v+w)) m)/R^2) := by
  obtain ⟨n₁,n₂⟩ := turned_norm hm hkm θ
  obtain ⟨a₁,a₂,a₃⟩ := center_energy v w n₁
  obtain ⟨b₁,b₂,-⟩ := center_energy v w n₂
  have hR2 : 0 < R^2 := by positivity
  have hb := center_bessel v w hm hkm
  obtain ⟨t₁,-,-,-,t₅⟩ := angle_share h0 h1
  set H := inner ℝ ((1/2:ℝ) • (v+w)) m with hH
  have g₁ : inner ℝ ((1/2:ℝ) • (v+w)) ((v-w) - (Real.cos θ • (v-w) + Real.sin θ • m)) =
      (1-Real.cos θ)/2*(‖v‖^2-‖w‖^2) - Real.sin θ*H := by
    rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,a₃]; ring
  have g₂ : inner ℝ ((1/2:ℝ) • (v+w)) ((v-w) - (Real.cos θ • (v-w) - Real.sin θ • m)) =
      (1-Real.cos θ)/2*(‖v‖^2-‖w‖^2) + Real.sin θ*H := by
    rw [inner_sub_right _ (v-w),inner_sub_right _ (Real.cos θ • (v-w)),real_inner_smul_right,real_inner_smul_right,a₃]; ring
  rw [g₁] at a₁ a₂
  rw [g₂] at b₁ b₂
  have q₁ : ((1-Real.cos θ)/2*(‖v‖^2-‖w‖^2) - Real.sin θ*H)/R^2 = (1-Real.cos θ)/2*(‖v‖^2/R^2-‖w‖^2/R^2) + -(Real.sin θ*H)/R^2 := by ring
  have q₂ : ((1-Real.cos θ)/2*(‖v‖^2-‖w‖^2) + Real.sin θ*H)/R^2 = (1-Real.cos θ)/2*(‖v‖^2/R^2-‖w‖^2/R^2) - -(Real.sin θ*H)/R^2 := by ring
  have i₁ {g : ℝ} {x y : Vel} (h₁ : ‖x‖^2 = ‖v‖^2 - g) (h₂ : ‖y‖^2 = ‖w‖^2 + g) : g/R^2 ∈ Icc (-(‖w‖^2/R^2)) (‖v‖^2/R^2) := by
    rw [← neg_div]
    exact ⟨div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖y‖]) hR2.le,div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖x‖]) hR2.le⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [change_shift hR a₁ a₂,q₁]
  · rw [change_shift hR b₁ b₂,q₂]
  · have : (-(Real.sin θ*H)/R^2)^2 = Real.sin θ^2*H^2/(R^2*R^2) := by field_simp
    rw [this]
    calc Real.sin θ^2*H^2/(R^2*R^2) ≤ (4*((1-Real.cos θ)/2))*(‖v‖^2*‖w‖^2)/(R^2*R^2) := by
          have : 0 ≤ 4*((1-Real.cos θ)/2) := by linarith
          gcongr
      _ = _ := by field_simp
  · rw [← q₁]; exact i₁ a₁ a₂
  · rw [← q₂]; exact i₁ b₁ b₂

/-! ### The bounds for a pair of opposite directions -/

theorem loss_scaled (hR : 0 < R) (v : Vel) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi/2) :
    lossR R v θ ≤ R^2 * (10*lossUnit (‖v‖^2/R^2) ((1-Real.cos θ)/2*(‖v‖^2/R^2))) := by
  obtain ⟨t₁,t₂,t₃,t₄,-⟩ := angle_share h0 h1
  set t := (1-Real.cos θ)/2
  set a := ‖v‖^2/R^2 with ha'
  have ha : 0 ≤ a := by positivity
  have hw := rise1_nn ha
  have ev : ‖v‖^2 = R^2*a := by rw [ha']; field_simp
  have es' : Real.sqrt a = ‖v‖/R := by rw [ha',← div_pow,Real.sqrt_sq (by positivity)]
  have es : ‖v‖ = R*Real.sqrt a := by rw [es']; field_simp
  unfold lossR lossUnit
  rw [mul_min_of_nonneg _ _ (by norm_num),mul_min_of_nonneg _ _ (by positivity)]
  refine min_le_min ?_ ?_
  · change θ^2*‖v‖^2*rise1 a ≤ _
    calc θ^2*‖v‖^2*rise1 a = θ^2*(R^2*a)*rise1 a := by rw [← ev]
      _ ≤ (10*t)*(R^2*a)*rise1 a := by gcongr
      _ = _ := by ring
  · rw [es,Real.sqrt_mul t₁]
    have h₁ : θ ≤ 4*Real.sqrt t := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow,Real.sq_sqrt t₁]; linarith
    have h₂ := Real.sqrt_nonneg a
    have h₃ := Real.sqrt_nonneg t
    calc θ*R*(R*Real.sqrt a) ≤ (4*Real.sqrt t)*R*(R*Real.sqrt a) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg h₃ h₂) (sq_nonneg R)]

theorem lossR_nn (hR : 0 < R) (v : Vel) (h0 : 0 ≤ θ) : 0 ≤ lossR R v θ :=
  le_min (mul_nonneg (by positivity) (rise1_nn (by positivity))) (by positivity)

theorem pair_slow {v w m : Vel} {h : ℝ} (hT : Turn v w m R θ h) (hR : 0 < R) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi/2)
    (hw : ‖w‖ ≤ 1/2^33 * min ‖v‖ R) :
    change R v w (Real.cos θ • (v-w) + Real.sin θ • m) + change R v w (Real.cos θ • (v-w) - Real.sin θ • m) ≤ -(lossR R v θ/2^27) := by
  obtain ⟨t₁,t₂,-⟩ := angle_share h0 h1
  have hR2 : 0 < R^2 := by positivity
  have hs : ‖w‖^2/R^2 ≤ 1/2^66 * min (‖v‖^2/R^2) 1 := by
    have hm0 : 0 ≤ min ‖v‖ R := le_min (norm_nonneg _) hR.le
    have h₁ : ‖w‖^2 ≤ (1/2^33 * min ‖v‖ R)^2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
    have h₂ : (min ‖v‖ R)^2 ≤ ‖v‖^2 := pow_le_pow_left₀ hm0 (min_le_left _ _) 2
    have h₃ : (min ‖v‖ R)^2 ≤ R^2 := pow_le_pow_left₀ hm0 (min_le_right _ _) 2
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    refine le_min ?_ ?_
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (h₁.trans (by rw [mul_pow]; norm_num; linarith)) hR2.le
    · rw [div_le_iff₀ hR2]
      exact h₁.trans (by rw [mul_pow]; norm_num; linarith)
  have h₁ := slow_pair (h := h) (by positivity : 0 ≤ ‖v‖^2/R^2) (by positivity) hs t₁ t₂ hT.small (by linarith [hT.in₁.1]) (by linarith [hT.in₂.1])
  have h₂ := loss_scaled hR v h0 h1
  have h₃ := mul_le_mul_of_nonneg_left h₁ hR2.le
  have h₄ := lossR_nn hR v h0
  rw [hT.plus,hT.minus,← mul_add]
  refine h₃.trans ?_
  norm_num at h₂ ⊢
  linarith

end Kinetic.Printed
end
