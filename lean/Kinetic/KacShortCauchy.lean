module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacShortBase

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ComplexConjugate
namespace Kinetic.Short

/-! ### Increments of holomorphic functions of one variable -/

section
variable {φ : ℂ → ℂ} {R B : ℝ}

theorem holo_deriv (hR : 0 < R) (hd : DifferentiableOn ℂ φ (Metric.ball 0 R)) (hB : ∀ s ∈ Metric.ball (0:ℂ) R, ‖φ s‖ ≤ B)
    {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : ‖s‖ + a < R) : ‖deriv φ s‖ ≤ B/a := by
  have hsub : Metric.closedBall s a ⊆ Metric.ball 0 R := fun z hz => by
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' z s
    rw [Metric.mem_closedBall,dist_eq_norm] at hz
    linarith
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le ha ?_ fun z hz => hB z (hsub (Metric.sphere_subset_closedBall hz))
  exact (hd.mono hsub).diffContOnCl_ball subset_rfl

theorem holo_first (hR : 0 < R) (hd : DifferentiableOn ℂ φ (Metric.ball 0 R)) (hB : ∀ s ∈ Metric.ball (0:ℂ) R, ‖φ s‖ ≤ B)
    {s : ℂ} (hs : ‖s‖ ≤ R/2) : ‖φ s - φ 0‖ ≤ 4*B/R * ‖s‖ := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := φ) (s := Metric.closedBall 0 (R/2)) (C := 4*B/R)
    (fun z hz => (hd.differentiableAt (Metric.isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hz; linarith))))
    (fun z hz => by
      rw [mem_closedBall_zero_iff] at hz
      refine (holo_deriv hR hd hB (a := R/4) (by positivity) (by linarith)).trans (le_of_eq ?_)
      field_simp)
    (convex_closedBall _ _) (Metric.mem_closedBall_self (by positivity)) (mem_closedBall_zero_iff.mpr hs)
  simpa using h

theorem holo_second (hR : 0 < R) (hd : DifferentiableOn ℂ φ (Metric.ball 0 R)) (hB : ∀ s ∈ Metric.ball (0:ℂ) R, ‖φ s‖ ≤ B)
    {s : ℂ} (hs : ‖s‖ ≤ R/2) : ‖φ s + φ (-s) - 2 * φ 0‖ ≤ 128*B/R^2 * ‖s‖^2 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Metric.mem_ball_self hR))
  have hR' : 0 < 3*R/4 := by positivity
  have hopen : Metric.ball (0:ℂ) (3*R/4) ⊆ Metric.ball 0 R := Metric.ball_subset_ball (by linarith)
  have hd' : DifferentiableOn ℂ (deriv φ) (Metric.ball 0 (3*R/4)) := (hd.deriv Metric.isOpen_ball).mono hopen
  have hB' : ∀ s ∈ Metric.ball (0:ℂ) (3*R/4), ‖deriv φ s‖ ≤ 8*B/R := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    refine (holo_deriv hR hd hB (a := R/8) (by positivity) (by linarith)).trans (le_of_eq ?_)
    field_simp
  have h2 : ∀ z ∈ Metric.closedBall (0:ℂ) (R/2), ‖deriv (deriv φ) z‖ ≤ 64*B/R^2 := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    refine (holo_deriv hR' hd' hB' (a := R/8) (by positivity) (by linarith)).trans (le_of_eq ?_)
    field_simp
    ring
  have hat {z : ℂ} (hz : z ∈ Metric.closedBall (0:ℂ) (R/2)) : DifferentiableAt ℂ φ z ∧ DifferentiableAt ℂ (deriv φ) z := by
    rw [mem_closedBall_zero_iff] at hz
    exact ⟨hd.differentiableAt (Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith)),
      hd'.differentiableAt (Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith))⟩
  have hneg {z : ℂ} (hz : z ∈ Metric.closedBall (0:ℂ) (R/2)) : -z ∈ Metric.closedBall (0:ℂ) (R/2) := by
    rw [mem_closedBall_zero_iff,norm_neg] at *; exact hz
  have hsub : Metric.closedBall (0:ℂ) ‖s‖ ⊆ Metric.closedBall 0 (R/2) := Metric.closedBall_subset_closedBall hs
  have hg {z : ℂ} (hz : z ∈ Metric.closedBall (0:ℂ) (R/2)) : HasDerivAt (fun z => φ z + φ (-z) - 2 * φ 0) (deriv φ z - deriv φ (-z)) z := by
    have h₁ := (hat hz).1.hasDerivAt
    have h₂ := HasDerivAt.scomp z (hat (hneg hz)).1.hasDerivAt (hasDerivAt_neg z)
    refine ((h₁.add h₂).sub_const (2 * φ 0)).congr_deriv ?_
    simp; ring
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := fun z => φ z + φ (-z) - 2 * φ 0) (s := Metric.closedBall 0 ‖s‖)
    (C := 64*B/R^2 * (2*‖s‖)) (fun z hz => (hg (hsub hz)).differentiableAt) (fun z hz => by
      rw [(hg (hsub hz)).deriv]
      have h₃ := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := deriv φ) (s := Metric.closedBall 0 (R/2)) (C := 64*B/R^2)
        (fun w hw => (hat hw).2) h2 (convex_closedBall _ _) (hneg (hsub hz)) (hsub hz)
      refine h₃.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [mem_closedBall_zero_iff] at hz
      have := norm_sub_le z (-z)
      rw [norm_neg] at this
      linarith) (convex_closedBall _ _) (Metric.mem_closedBall_self (norm_nonneg s)) (mem_closedBall_zero_iff.mpr le_rfl)
  simp only [neg_zero,sub_zero] at h
  have e : φ 0 + φ 0 - 2 * φ 0 = 0 := by ring
  rw [e,sub_zero] at h
  refine h.trans (le_of_eq ?_)
  ring

end

/-! ### Three values and their increments -/

/-- Bounds for the values at x, x+h, x-h and for the increments. -/
structure Trip (P P₁ P₂ : ℝ) (p a b : ℂ) : Prop where
  s₀ : ‖p‖ ≤ P
  sa : ‖a‖ ≤ P
  sb : ‖b‖ ≤ P
  da : ‖a - p‖ ≤ P₁
  db : ‖b - p‖ ≤ P₁
  dd : ‖a + b - 2*p‖ ≤ P₂

variable {P P₁ P₂ R R₁ R₂ : ℝ} {p a b q c d : ℂ}

theorem Trip.nn (h : Trip P P₁ P₂ p a b) : 0 ≤ P ∧ 0 ≤ P₁ ∧ 0 ≤ P₂ :=
  ⟨(norm_nonneg _).trans h.s₀,(norm_nonneg _).trans h.da,(norm_nonneg _).trans h.dd⟩

theorem Trip.mono (h : Trip P P₁ P₂ p a b) (h₀ : P ≤ R) (h₁ : P₁ ≤ R₁) (h₂ : P₂ ≤ R₂) : Trip R R₁ R₂ p a b :=
  ⟨h.s₀.trans h₀,h.sa.trans h₀,h.sb.trans h₀,h.da.trans h₁,h.db.trans h₁,h.dd.trans h₂⟩

theorem Trip.add (h : Trip P P₁ P₂ p a b) (k : Trip R R₁ R₂ q c d) : Trip (P+R) (P₁+R₁) (P₂+R₂) (p+q) (a+c) (b+d) where
  s₀ := (norm_add_le _ _).trans (add_le_add h.s₀ k.s₀)
  sa := (norm_add_le _ _).trans (add_le_add h.sa k.sa)
  sb := (norm_add_le _ _).trans (add_le_add h.sb k.sb)
  da := by rw [show a+c-(p+q) = (a-p)+(c-q) by ring]; exact (norm_add_le _ _).trans (add_le_add h.da k.da)
  db := by rw [show b+d-(p+q) = (b-p)+(d-q) by ring]; exact (norm_add_le _ _).trans (add_le_add h.db k.db)
  dd := by rw [show a+c+(b+d)-2*(p+q) = (a+b-2*p)+(c+d-2*q) by ring]; exact (norm_add_le _ _).trans (add_le_add h.dd k.dd)

theorem Trip.neg (h : Trip P P₁ P₂ p a b) : Trip P P₁ P₂ (-p) (-a) (-b) where
  s₀ := by rw [norm_neg]; exact h.s₀
  sa := by rw [norm_neg]; exact h.sa
  sb := by rw [norm_neg]; exact h.sb
  da := by rw [show -a - -p = -(a-p) by ring,norm_neg]; exact h.da
  db := by rw [show -b - -p = -(b-p) by ring,norm_neg]; exact h.db
  dd := by rw [show -a + -b - 2 * -p = -(a+b-2*p) by ring,norm_neg]; exact h.dd

theorem Trip.sub (h : Trip P P₁ P₂ p a b) (k : Trip R R₁ R₂ q c d) : Trip (P+R) (P₁+R₁) (P₂+R₂) (p-q) (a-c) (b-d) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem Trip.mul (h : Trip P P₁ P₂ p a b) (k : Trip R R₁ R₂ q c d) :
    Trip (P*R) (P₁*R+P*R₁) (P₂*R+P*R₂+2*(P₁*R₁)) (p*q) (a*c) (b*d) := by
  obtain ⟨n₀,n₁,n₂⟩ := h.nn
  have m {x y : ℂ} {X Y : ℝ} (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ Y) : ‖x*y‖ ≤ X*Y := by
    rw [norm_mul]; exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  refine ⟨m h.s₀ k.s₀,m h.sa k.sa,m h.sb k.sb,?_,?_,?_⟩
  · rw [show a*c-p*q = (a-p)*c+p*(c-q) by ring]
    exact (norm_add_le _ _).trans (add_le_add (m h.da k.sa) (m h.s₀ k.da))
  · rw [show b*d-p*q = (b-p)*d+p*(d-q) by ring]
    exact (norm_add_le _ _).trans (add_le_add (m h.db k.sb) (m h.s₀ k.db))
  · rw [show a*c+b*d-2*(p*q) = (a+b-2*p)*q+p*(c+d-2*q)+((a-p)*(c-q)+(b-p)*(d-q)) by ring]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (m h.dd k.s₀) (m h.s₀ k.dd))) ?_)
    refine (norm_add_le _ _).trans ((add_le_add (m h.da k.da) (m h.db k.db)).trans (le_of_eq (by ring)))

theorem exp_two (x : ℂ) {R : ℝ} (hR : ‖x‖ ≤ R) : ‖Complex.exp x - 1 - x‖ ≤ ‖x‖^2 * Real.exp R := by
  have := Complex.norm_exp_sub_sum_le_norm_mul_exp x 2
  have e : (∑ m ∈ Finset.range 2, x^m / (m.factorial : ℂ)) = 1 + x := by simp [Finset.sum_range_succ]
  rw [e,← sub_sub] at this
  exact this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hR) (by positivity))

theorem Trip.exp (h : Trip P P₁ P₂ p a b) :
    Trip (Real.exp P) (Real.exp (3*P)*P₁) (Real.exp (3*P)*(P₂+2*P₁^2)) (Complex.exp p) (Complex.exp a) (Complex.exp b) := by
  obtain ⟨n₀,n₁,n₂⟩ := h.nn
  have ha2 : ‖a-p‖ ≤ 2*P := (norm_sub_le _ _).trans (by linarith [h.sa,h.s₀])
  have hb2 : ‖b-p‖ ≤ 2*P := (norm_sub_le _ _).trans (by linarith [h.sb,h.s₀])
  have e3 : Real.exp (P+2*P) = Real.exp (3*P) := by congr 1; ring
  refine ⟨exp_size h.s₀,exp_size h.sa,exp_size h.sb,?_,?_,?_⟩
  · refine (exp_diff h.s₀ ha2).trans ?_
    rw [e3,mul_comm]
    exact mul_le_mul_of_nonneg_left h.da (Real.exp_pos _).le
  · refine (exp_diff h.s₀ hb2).trans ?_
    rw [e3,mul_comm]
    exact mul_le_mul_of_nonneg_left h.db (Real.exp_pos _).le
  · have e : Complex.exp a + Complex.exp b - 2 * Complex.exp p = Complex.exp p * ((Complex.exp (a-p) - 1 - (a-p)) +
        (Complex.exp (b-p) - 1 - (b-p)) + (a+b-2*p)) := by
      have e₁ : Complex.exp a = Complex.exp p * Complex.exp (a-p) := by rw [← Complex.exp_add]; congr 1; ring
      have e₂ : Complex.exp b = Complex.exp p * Complex.exp (b-p) := by rw [← Complex.exp_add]; congr 1; ring
      rw [e₁,e₂]; ring
    rw [e,norm_mul]
    have h₁ : ‖Complex.exp (a-p) - 1 - (a-p)‖ ≤ P₁^2 * Real.exp (2*P) :=
      (exp_two _ ha2).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h.da 2) (Real.exp_pos _).le)
    have h₂ : ‖Complex.exp (b-p) - 1 - (b-p)‖ ≤ P₁^2 * Real.exp (2*P) :=
      (exp_two _ hb2).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h.db 2) (Real.exp_pos _).le)
    have h₃ : ‖(Complex.exp (a-p) - 1 - (a-p)) + (Complex.exp (b-p) - 1 - (b-p)) + (a+b-2*p)‖ ≤ Real.exp (2*P) * (P₂+2*P₁^2) := by
      have h₄ : P₂ ≤ Real.exp (2*P) * P₂ := le_mul_of_one_le_left n₂ (Real.one_le_exp (by positivity))
      refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h.dd).trans ?_)
      linarith
    refine (mul_le_mul (exp_size h.s₀) h₃ (norm_nonneg _) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← mul_assoc,← Real.exp_add,e3]

end Kinetic.Short
end
