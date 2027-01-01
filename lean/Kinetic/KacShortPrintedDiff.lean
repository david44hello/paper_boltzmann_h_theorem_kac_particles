module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacShortSmooth

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ComplexConjugate
namespace Kinetic.Short

/-! ### Triples with one constant -/

/-- Values, first and second increments with one constant and the step `n`. -/
def Even (A n : ℝ) (p a b : ℂ) : Prop := Trip A (A*n) (A*n^2) p a b

variable {A B n S η : ℝ} {p a b q c d : ℂ}

theorem Even.nn (h : Even A n p a b) : 0 ≤ A := Trip.nn h |>.1

theorem Even.mono (h : Even A n p a b) (hn : 0 ≤ n) (hAB : A ≤ B) : Even B n p a b :=
  Trip.mono h hAB (mul_le_mul_of_nonneg_right hAB hn) (mul_le_mul_of_nonneg_right hAB (sq_nonneg n))

theorem Even.add (h : Even A n p a b) (k : Even B n q c d) : Even (A+B) n (p+q) (a+c) (b+d) :=
  Trip.mono (Trip.add h k) le_rfl (le_of_eq (by ring)) (le_of_eq (by ring))

theorem Even.sub (h : Even A n p a b) (k : Even B n q c d) : Even (A+B) n (p-q) (a-c) (b-d) :=
  Trip.mono (Trip.sub h k) le_rfl (le_of_eq (by ring)) (le_of_eq (by ring))

theorem Even.mul (hn : 0 ≤ n) (h : Even A n p a b) (k : Even B n q c d) : Even (4*(A*B)) n (p*q) (a*c) (b*d) := by
  have hAB : 0 ≤ A*B := mul_nonneg h.nn k.nn
  refine Trip.mono (Trip.mul h k) (by linarith) ?_ ?_
  · have := mul_nonneg hAB hn
    nlinarith
  · have := mul_nonneg hAB (sq_nonneg n)
    nlinarith

def expBound (A : ℝ) : ℝ := Real.exp (3*A)*(1+A+2*A^2)
def smallBound (S : ℝ) : ℝ := Real.exp (3*S)*(1+2*S)

theorem Even.exp (hn : 0 ≤ n) (h : Even A n p a b) : Even (expBound A) n (Complex.exp p) (Complex.exp a) (Complex.exp b) := by
  have hA := h.nn
  have he := Real.exp_pos (3*A)
  refine Trip.mono (Trip.exp h) ?_ ?_ ?_
  · have h₁ : Real.exp A ≤ Real.exp (3*A) := Real.exp_le_exp.mpr (by linarith)
    unfold expBound
    have : 0 ≤ Real.exp (3*A)*(A+2*A^2) := by positivity
    linarith
  · unfold expBound
    have : 0 ≤ Real.exp (3*A)*(1+2*A^2)*n := by positivity
    linarith
  · unfold expBound
    have : 0 ≤ Real.exp (3*A)*1*n^2 := by positivity
    linarith

/-- The exponential minus one of a small triple. -/
theorem Even.expm1 (hn : 0 ≤ n) (h : Even η n p a b) (hS : η ≤ S) :
    Even (η*smallBound S) n (Complex.exp p - 1) (Complex.exp a - 1) (Complex.exp b - 1) := by
  have hη := h.nn
  have hS0 : 0 ≤ S := hη.trans hS
  have h3 : Real.exp (3*η) ≤ Real.exp (3*S) := Real.exp_le_exp.mpr (by linarith)
  have hle : η*(Real.exp (3*η)*(1+2*η)) ≤ η*smallBound S := by
    unfold smallBound
    exact mul_le_mul_of_nonneg_left (mul_le_mul h3 (by linarith) (by positivity) (Real.exp_pos _).le) hη
  have hone : Real.exp η ≤ Real.exp (3*η)*(1+2*η) := by
    have : Real.exp η ≤ Real.exp (3*η) := Real.exp_le_exp.mpr (by linarith)
    have h₂ : 0 ≤ Real.exp (3*η)*(2*η) := by positivity
    linarith
  have t := Trip.exp h
  have v {x : ℂ} (hx : ‖x‖ ≤ η) : ‖Complex.exp x - 1‖ ≤ η*smallBound S :=
    (exp_step x hx).trans ((mul_le_mul hx hone (Real.exp_pos _).le hη).trans hle)
  have hm := mul_le_mul_of_nonneg_right hle hn
  have hm2 := mul_le_mul_of_nonneg_right hle (sq_nonneg n)
  refine ⟨v h.s₀,v h.sa,v h.sb,?_,?_,?_⟩
  · rw [sub_sub_sub_cancel_right]
    refine t.da.trans (le_trans ?_ hm)
    have : 0 ≤ Real.exp (3*η)*(2*η)*(η*n) := by positivity
    linarith
  · rw [sub_sub_sub_cancel_right]
    refine t.db.trans (le_trans ?_ hm)
    have : 0 ≤ Real.exp (3*η)*(2*η)*(η*n) := by positivity
    linarith
  · rw [show Complex.exp a - 1 + (Complex.exp b - 1) - 2*(Complex.exp p - 1) = Complex.exp a + Complex.exp b - 2*Complex.exp p by ring]
    exact t.dd.trans (le_trans (le_of_eq (by ring)) hm2)

/-! ### Differences of the collision operator -/

/-- Bounds on the real velocities for a function and its increments. -/
structure Flat (K : ℝ) (f : ComplexVel → ℂ) : Prop where
  bdd : ∀ x : Vel, ‖f (up x)‖ ≤ K
  tame : Tame K K f

variable {K W : ℝ} {f h : ComplexVel → ℂ}

theorem Flat.nn (hf : Flat K f) : 0 ≤ K := (norm_nonneg _).trans (hf.bdd 0)

theorem Flat.even (hf : Flat K f) (x k y : Vel) : Even K ‖k‖ (f (up x + up y)) (f (up (x+k) + up y)) (f (up (x-k) + up y)) :=
  hf.tame.trip hf.bdd x k y

def netBound (K : ℝ) : ℝ := 4*(expBound (K+K+K)*(3*smallBound (6*K))) + 4*(expBound K*smallBound (2*K))

theorem netBound_nn (hK : 0 ≤ K) : 0 ≤ netBound K := by unfold netBound expBound smallBound; positivity

theorem net_diff_even (hf : Flat K f) (hh : Flat K h) (hd : Flat η fun z => f z - h z) (hη : η ≤ 2*K) (x k : Vel) (q : Vel × Direction) :
    Even (netBound K*η) ‖k‖ (net f (up x) q - net h (up x) q) (net f (up (x+k)) q - net h (up (x+k)) q)
      (net f (up (x-k)) q - net h (up (x-k)) q) := by
  have hn := norm_nonneg k
  have hη0 := hd.nn
  have e (z : ComplexVel) : net f z q - net h z q =
      Complex.exp (h (z + up (one q)) + h (z + up (two q)) - h (z + up 0)) *
        (Complex.exp ((f (z + up (one q)) - h (z + up (one q))) + (f (z + up (two q)) - h (z + up (two q))) - (f (z + up 0) - h (z + up 0))) - 1) -
      Complex.exp (h (z + up (-q.1))) * (Complex.exp (f (z + up (-q.1)) - h (z + up (-q.1))) - 1) := by
    rw [net_eq,net_eq,up_zero,add_zero,mul_sub,mul_sub,← Complex.exp_add,← Complex.exp_add,mul_one,mul_one]
    have e₁ : h (z + up (one q)) + h (z + up (two q)) - h z + (f (z + up (one q)) - h (z + up (one q)) + (f (z + up (two q)) - h (z + up (two q))) -
        (f z - h z)) = f (z + up (one q)) + f (z + up (two q)) - f z := by ring
    have e₂ : h (z + up (-q.1)) + (f (z + up (-q.1)) - h (z + up (-q.1))) = f (z + up (-q.1)) := by ring
    rw [e₁,e₂]; ring
  rw [e,e,e]
  have a₁ := (((hh.even x k (one q)).add (hh.even x k (two q))).sub (hh.even x k 0)).exp hn
  have a₂ := (((hd.even x k (one q)).add (hd.even x k (two q))).sub (hd.even x k 0)).expm1 hn (S := 6*K) (by linarith)
  have a₃ := (hh.even x k (-q.1)).exp hn
  have a₄ := (hd.even x k (-q.1)).expm1 hn hη
  refine ((a₁.mul hn a₂).sub (a₃.mul hn a₄)).mono hn (le_of_eq ?_)
  unfold netBound
  ring

/-- The collision operator is Lipschitz continuous for the norm with two derivatives. -/
theorem N_flat (G : Gas) {W W' : ℝ} (hl : Load G W (tilt 0 0)) (hl' : Load G.warm W' (tilt 0 0)) (hK : 0 ≤ K) : ∃ C, 0 ≤ C ∧
    (∀ f, Measurable f → Flat K f → Flat C (G.N f)) ∧
    ∀ f h, Measurable f → Measurable h → Flat K f → Flat K h → ∀ η, η ≤ 2*K → Flat η (fun z => f z - h z) →
      Flat (C*η) fun z => G.N f z - G.N h z := by
  have hl1 (q : Vel × Direction) : 1 ≤ tilt 0 0 q := by unfold tilt; simp
  have hW' := hl'.w0
  have hW := hl.w0
  obtain ⟨A,hA,hM⟩ := bulk_trip G
  obtain ⟨C₁,hC₁,hN⟩ := N_tame G (K := K) hl' hl1 hK hK
  have hint (f : ComplexVel → ℂ) (hfm : Measurable f) (hf : Flat K f) (x : Vel) := N_int hl hfm (E := 1) (z := up x) (K := K) (by rw [im_up]; simp)
    (fun v => by rw [← up_add]; exact hf.bdd _) zero_le_one
    (ae_of_all _ fun q => gap_tilt_zero hK q (gap_size (fun v => by rw [← up_add]; exact hf.bdd _) q))
  let D := netBound K
  have hD : 0 ≤ D := netBound_nn hK
  let C₂ := 16*(A*D)*W'
  have hC₂ : 0 ≤ C₂ := by positivity
  let C₃ := 1*(Real.exp (5*K)*K*1)*W
  have hC₃ : 0 ≤ C₃ := by positivity
  refine ⟨C₁+C₂+C₃,by positivity,fun f hfm hf => ⟨fun x => (hint f hfm hf x).2.trans (by linarith),?_⟩,fun f h hfm hhm hf hh η hη hd => ?_⟩
  · have := hN f hfm hf.bdd hf.tame
    exact ⟨fun x k => (this.first x k).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),
      fun x k => (this.second x k).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩
  have hη0 := hd.nn
  let F (x : Vel) (q : Vel × Direction) : ℂ := (G.rate q : ℂ) * (G.bulk (up x + up (-q.1)) * (net f (up x) q - net h (up x) q))
  let w (x : Vel) (q : Vel × Direction) : ℝ := G.warm.rate q * G.warm.M (x + -q.1) * tilt 0 0 q
  have hw (x q) : w x q = G.rate q * G.warm.M (x + -q.1) * tilt 0 0 q := by simp only [w,G.warm_rate]
  have key (x k : Vel) (hk : ‖k‖ ≤ 1) (q : Vel × Direction) :
      Even (4*(A*G.warm.M (x + -q.1)*(D*η))) ‖k‖ (G.bulk (up x + up (-q.1)) * (net f (up x) q - net h (up x) q))
        (G.bulk (up (x+k) + up (-q.1)) * (net f (up (x+k)) q - net h (up (x+k)) q))
        (G.bulk (up (x-k) + up (-q.1)) * (net f (up (x-k)) q - net h (up (x-k)) q)) := by
    have m := hM (x + -q.1) k hk
    rw [show x + -q.1 + k = (x+k) + -q.1 by abel,show x + -q.1 - k = (x-k) + -q.1 by abel,up_add x,up_add (x+k),up_add (x-k)] at m
    exact Even.mul (norm_nonneg k) m (net_diff_even hf hh hd hη x k q)
  have hM0 (x : Vel) (q : Vel × Direction) : 0 ≤ 4*(A*G.warm.M (x + -q.1)*(D*η)) := by have := (G.warm.M_pos (x + -q.1)).le; positivity
  have b₀ (x q) : ‖F x q‖ ≤ 4*(A*D*η) * w x q := by
    have := rate_scale (G.rate_nn q) (hM0 x q) (key x 0 (by simp) q).s₀ (hl1 q) rfl
    rw [hw]
    linarith
  have b₁ (x k : Vel) (hk : ‖k‖ ≤ 1) (q) : ‖F (x+k) q - F x q‖ ≤ 4*(A*D*η)*‖k‖ * w x q := by
    have := rate_scale (G.rate_nn q) (mul_nonneg (hM0 x q) (norm_nonneg k)) (key x k hk q).da (hl1 q) rfl
    rw [mul_sub] at this
    rw [hw]
    exact this.trans (le_of_eq (by ring))
  have b₂ (x k : Vel) (hk : ‖k‖ ≤ 1) (q) : ‖F (x+k) q + F (x-k) q - 2 * F x q‖ ≤ 4*(A*D*η)*‖k‖^2 * w x q := by
    have := rate_scale (G.rate_nn q) (mul_nonneg (hM0 x q) (sq_nonneg ‖k‖)) (key x k hk q).dd (hl1 q) rfl
    rw [mul_sub,mul_add,mul_left_comm (G.rate q : ℂ) 2] at this
    rw [hw]
    exact this.trans (le_of_eq (by ring))
  have hFe (x : Vel) (q : Vel × Direction) : F x q = (G.rate q : ℂ) * G.bulk (up x + up (-q.1)) * net f (up x) q -
      (G.rate q : ℂ) * G.bulk (up x + up (-q.1)) * net h (up x) q := by simp only [F]; ring
  have iF (x : Vel) : Integrable (F x) ((volume : Measure Vel).prod sphereLaw) :=
    ((hint f hfm hf x).1.sub (hint h hhm hh x).1).congr (ae_of_all _ fun q => (hFe x q).symm)
  have e (x : Vel) : G.N f (up x) - G.N h (up x) = ∫ q, F x q ∂((volume : Measure Vel).prod sphereLaw) := by
    unfold Gas.N
    rw [← integral_sub (hint f hfm hf x).1 (hint h hhm hh x).1]
    exact integral_congr_ae (ae_of_all _ fun q => (hFe x q).symm)
  have t := integral_tame (μ := (volume : Measure Vel).prod sphereLaw) (F := F) (w := w) (C := 4*(A*D*η)) (W := W') (by positivity) hW'
    (fun x => (iF x).aestronglyMeasurable) hl'.int hl'.le b₀ b₁ b₂
  have hC : 4*(4*(A*D*η))*W' ≤ (C₁+C₂+C₃)*η := by
    have : 4*(4*(A*D*η))*W' = C₂*η := by simp only [C₂]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) hη0
  refine ⟨fun x => ?_,fun x k => ?_,fun x k => ?_⟩
  · rw [e]
    refine (norm_integral_le_of_norm_le ((hl'.int x).const_mul _) (ae_of_all _ (b₀ x))).trans ?_
    rw [integral_const_mul]
    have h₁ := mul_le_mul_of_nonneg_left (hl'.le x) (show 0 ≤ 4*(A*D*η) by positivity)
    have h₂ : 0 ≤ 4*(A*D*η)*W' := by positivity
    linarith
  · simp only [e]
    exact (t x k).1.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  · simp only [e]
    exact (t x k).2.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))

end Kinetic.Short
end
