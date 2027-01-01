module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Cases
public import Kinetic.GibbsState
public import Kinetic.PrePost
public import Kinetic.PairMeas

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ComplexConjugate
namespace Kinetic.Short

/-! ### Complex velocities -/

def up (v : Vel) : ComplexVel := WithLp.toLp 2 fun i => (v i : ℂ)
def im (z : ComplexVel) : Vel := WithLp.toLp 2 fun i => (z i).im
def re (z : ComplexVel) : Vel := WithLp.toLp 2 fun i => (z i).re
def bar (z : ComplexVel) : ComplexVel := WithLp.toLp 2 fun i => conj (z i)

theorem up_add (v w : Vel) : up (v+w) = up v + up w := by ext i; simp [up]
theorem up_neg (v : Vel) : up (-v) = -up v := by ext i; simp [up]
theorem up_sub (v w : Vel) : up (v-w) = up v - up w := by ext i; simp [up]
theorem up_zero : up 0 = 0 := by ext i; simp [up]
theorem up_smul (a : ℝ) (v : Vel) : up (a • v) = (a : ℂ) • up v := by ext i; simp [up]
theorem im_shift (z : ComplexVel) (v : Vel) : im (z + up v) = im z := by ext i; simp [im,up]
theorem re_shift (z : ComplexVel) (v : Vel) : re (z + up v) = re z + v := by ext i; simp [re,up]
theorem im_up (v : Vel) : im (up v) = 0 := by ext i; simp [im,up]
theorem re_up (v : Vel) : re (up v) = v := by ext i; simp [re,up]
theorem bar_shift (z : ComplexVel) (v : Vel) : bar (z + up v) = bar z + up v := by ext i; simp [bar,up]
theorem bar_up (v : Vel) : bar (up v) = up v := by ext i; simp [bar,up]
theorem im_bar (z : ComplexVel) : im (bar z) = -im z := by ext i; simp [im,bar]
theorem im_slice (z : ComplexVel) (s : ℂ) (e : Vel) : im (z + s • up e) = im z + s.im • e := by
  ext i; simp [im,up,Complex.mul_im]
theorem re_im_eq (z : ComplexVel) (h : im z = 0) : z = up (re z) := by
  ext i
  have : (z i).im = 0 := congrArg (fun v : Vel => v i) h
  simp only [up,re]
  exact Complex.ext rfl (by simpa using this)

theorem up_cont : Continuous up := by unfold up; fun_prop
theorem im_cont : Continuous im := by unfold im; fun_prop
theorem re_cont : Continuous re := by unfold re; fun_prop
theorem bar_cont : Continuous bar := by unfold bar; fun_prop

/-! ### The gas -/

/-- A Maxwellian, a power and an angular function. -/
structure Gas where
  m : ℝ
  u : Vel
  θ : ℝ
  γ : ℝ
  b : ℝ → ℝ
  hm : 0 < m
  hθ : 0 < θ
  hb : Measurable b

namespace Gas
variable (G : Gas)

def M : Density := maxwellian G.m G.u G.θ

/-- The Maxwellian for complex velocities. -/
def bulk (z : ComplexVel) : ℂ :=
  ((G.m * (2*Real.pi*G.θ) ^ (-3/2:ℝ) : ℝ) : ℂ) * Complex.exp (-(∑ i, (z i - (G.u i : ℂ))^2) / (2*G.θ : ℝ))

theorem M_pos (v : Vel) : 0 < G.M v := Tail.maxwell_pos G.u G.hm G.hθ v

theorem M_cont : Continuous G.M := by unfold M maxwellian; fun_prop

theorem bulk_cont : Continuous G.bulk := by unfold bulk; fun_prop

theorem bulk_up (v : Vel) : G.bulk (up v) = (G.M v : ℂ) := by
  unfold bulk M maxwellian
  have e : -(∑ i, (up v i - (G.u i : ℂ))^2) / ((2*G.θ : ℝ) : ℂ) = ((-‖v-G.u‖^2/(2*G.θ) : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [up]
  rw [e,← Complex.ofReal_exp,← Complex.ofReal_mul]

theorem bulk_norm (z : ComplexVel) : ‖G.bulk z‖ = Real.exp (‖im z‖^2/(2*G.θ)) * G.M (re z) := by
  have hc : 0 ≤ G.m * (2*Real.pi*G.θ) ^ (-3/2:ℝ) := by have := G.hm; have := G.hθ; positivity
  unfold bulk M maxwellian
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc,Complex.norm_exp,mul_left_comm,← Real.exp_add]
  congr 2
  have e : (-(∑ i, (z i - (G.u i : ℂ))^2) / ((2*G.θ : ℝ) : ℂ)).re = (-(∑ i, (z i - (G.u i : ℂ))^2)).re / (2*G.θ) :=
    Complex.div_ofReal_re _ _
  rw [e,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,← add_div]
  congr 1
  rw [Complex.neg_re,Complex.re_sum,← sub_eq_add_neg,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [im,re,sq,Complex.mul_re]

theorem bulk_bar (z : ComplexVel) : G.bulk (bar z) = conj (G.bulk z) := by
  unfold bulk
  rw [map_mul,Complex.conj_ofReal,← Complex.exp_conj]
  congr 2
  simp [bar,map_ofNat]

/-- The rate as a function of the relative velocity and the direction. -/
def rate (q : Vel × Direction) : ℝ := power G.γ G.b q.1 q.2

theorem rate_nn (q : Vel × Direction) : 0 ≤ G.rate q :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_max_left _ _)

theorem angle_joint : Measurable (fun q : Vel × Direction => angle q.1 q.2) := by
  unfold angle
  exact Real.measurable_arccos.comp ((measurable_fst.inner (measurable_subtype_coe.comp measurable_snd)).div measurable_fst.norm)

theorem rate_meas : Measurable G.rate := by
  have h₁ : Measurable (fun q : Vel × Direction => ‖q.1‖ ^ G.γ) := measurable_fst.norm.pow_const _
  exact h₁.mul (measurable_const.max (G.hb.comp angle_joint))

end Gas

/-! ### Collisions as translations -/

def one (q : Vel × Direction) : Vel := -((1/2:ℝ) • q.1) + (1/2:ℝ) • (‖q.1‖ • q.2.val)
def two (q : Vel × Direction) : Vel := -((1/2:ℝ) • q.1) - (1/2:ℝ) • (‖q.1‖ • q.2.val)

theorem one_cont : Continuous one := by unfold one; fun_prop
theorem two_cont : Continuous two := by unfold two; fun_prop

variable (f h : ComplexVel → ℂ)

/-- The change of the logarithm in a collision. -/
def gap (z : ComplexVel) (q : Vel × Direction) : ℂ :=
  f (z + up (one q)) + f (z + up (two q)) - f z - f (z + up (-q.1))

/-- Gain minus loss without the rate and the Maxwellian. -/
def net (z : ComplexVel) (q : Vel × Direction) : ℂ :=
  Complex.exp (f (z + up (-q.1))) * (Complex.exp (gap f z q) - 1)

/-- The collision operator for the logarithm. -/
def Gas.N (G : Gas) (z : ComplexVel) : ℂ :=
  ∫ q : Vel × Direction, (G.rate q : ℂ) * G.bulk (z + up (-q.1)) * net f z q ∂(volume.prod sphereLaw)

variable {f h}

theorem gap_meas (hf : Measurable f) : Measurable (Function.uncurry (gap f)) := by
  have hs (y : Vel × Direction → Vel) (hy : Continuous y) : Measurable (fun p : ComplexVel × (Vel × Direction) => f (p.1 + up (y p.2))) :=
    hf.comp (continuous_fst.add (up_cont.comp (hy.comp continuous_snd))).measurable
  exact (((hs _ one_cont).add (hs _ two_cont)).sub (hf.comp measurable_fst)).sub (hs _ (continuous_fst.neg))

theorem net_meas (hf : Measurable f) : Measurable (Function.uncurry (net f)) := by
  have hs : Measurable (fun p : ComplexVel × (Vel × Direction) => f (p.1 + up (-p.2.1))) :=
    hf.comp (continuous_fst.add (up_cont.comp (continuous_fst.neg.comp continuous_snd))).measurable
  exact hs.cexp.mul ((gap_meas hf).cexp.sub_const 1)

theorem integrand_meas (G : Gas) (hf : Measurable f) :
    Measurable (fun p : ComplexVel × (Vel × Direction) => (G.rate p.2 : ℂ) * G.bulk (p.1 + up (-p.2.1)) * net f p.1 p.2) := by
  have h₁ : Measurable (fun p : ComplexVel × (Vel × Direction) => (G.rate p.2 : ℂ)) :=
    Complex.measurable_ofReal.comp (G.rate_meas.comp measurable_snd)
  have h₂ : Measurable (fun p : ComplexVel × (Vel × Direction) => G.bulk (p.1 + up (-p.2.1))) :=
    (G.bulk_cont.comp (continuous_fst.add (up_cont.comp (continuous_fst.neg.comp continuous_snd)))).measurable
  exact (h₁.mul h₂).mul (net_meas hf)

/-! ### Pointwise bounds -/

theorem exp_step (x : ℂ) {R : ℝ} (hR : ‖x‖ ≤ R) : ‖Complex.exp x - 1‖ ≤ ‖x‖ * Real.exp R := by
  have := Complex.norm_exp_sub_sum_le_norm_mul_exp x 1
  simp only [Finset.range_one,Finset.sum_singleton,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,pow_one] at this
  exact this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hR) (norm_nonneg _))

theorem exp_size {x : ℂ} {R : ℝ} (hR : ‖x‖ ≤ R) : ‖Complex.exp x‖ ≤ Real.exp R := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm x).trans hR)

theorem exp_diff {x y : ℂ} {R S : ℝ} (hy : ‖y‖ ≤ R) (h : ‖x-y‖ ≤ S) :
    ‖Complex.exp x - Complex.exp y‖ ≤ ‖x-y‖ * Real.exp (R+S) := by
  have e : Complex.exp x - Complex.exp y = Complex.exp y * (Complex.exp (x-y) - 1) := by
    rw [mul_sub,← Complex.exp_add]
    ring_nf
  rw [e,norm_mul,Real.exp_add]
  have := mul_le_mul (exp_size hy) (exp_step _ h) (norm_nonneg _) (Real.exp_pos _).le
  linarith

/-- The size of the logarithm at all real translates of a point. -/
def Near (K : ℝ) (f : ComplexVel → ℂ) (z : ComplexVel) : Prop := ∀ v : Vel, ‖f (z + up v)‖ ≤ K

theorem Near.self {K : ℝ} {z : ComplexVel} (hf : Near K f z) : ‖f z‖ ≤ K := by simpa [up_zero] using hf 0

theorem gap_size {K : ℝ} {z : ComplexVel} (hf : Near K f z) (q : Vel × Direction) : ‖gap f z q‖ ≤ 4*K := by
  unfold gap
  have := norm_sub_le (f (z + up (one q)) + f (z + up (two q)) - f z) (f (z + up (-q.1)))
  have := norm_sub_le (f (z + up (one q)) + f (z + up (two q))) (f z)
  have := norm_add_le (f (z + up (one q))) (f (z + up (two q)))
  linarith [hf (one q),hf (two q),hf (-q.1),hf.self]

theorem gap_sub (z : ComplexVel) (q : Vel × Direction) : gap f z q - gap h z q = gap (fun z => f z - h z) z q := by
  unfold gap; ring

theorem net_size {K l : ℝ} {z : ComplexVel} (hf : Near K f z) (q : Vel × Direction) (hl : ‖gap f z q‖ ≤ l) :
    ‖net f z q‖ ≤ Real.exp (5*K) * l := by
  unfold net
  rw [norm_mul]
  have h₁ := exp_step _ (gap_size hf q)
  have h₂ := mul_le_mul (exp_size (hf (-q.1))) h₁ (norm_nonneg _) (Real.exp_pos _).le
  refine h₂.trans ?_
  calc Real.exp K * (‖gap f z q‖ * Real.exp (4*K)) = Real.exp (5*K) * ‖gap f z q‖ := by
        rw [show 5*K = K+4*K by ring,Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le

theorem net_diff {K δ l : ℝ} {z : ComplexVel} (hf : Near K f z) (hh : Near K h z) (hδ : Near δ (fun z => f z - h z) z)
    (q : Vel × Direction) (hl : ‖gap f z q‖ ≤ K*l) (hl' : ‖gap (fun z => f z - h z) z q‖ ≤ δ*l) (h0 : 0 ≤ l) :
    ‖net f z q - net h z q‖ ≤ Real.exp (13*K) * (K+1) * (δ*l) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hf.self
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ.self
  have e : net f z q - net h z q = (Complex.exp (f (z + up (-q.1))) - Complex.exp (h (z + up (-q.1)))) * (Complex.exp (gap f z q) - 1) +
      Complex.exp (h (z + up (-q.1))) * (Complex.exp (gap f z q) - Complex.exp (gap h z q)) := by unfold net; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have a₁ : ‖Complex.exp (f (z + up (-q.1))) - Complex.exp (h (z + up (-q.1)))‖ ≤ δ * Real.exp (K+2*K) := by
    refine (exp_diff (hh _) (S := 2*K) ((norm_sub_le _ _).trans (by linarith [hf (-q.1),hh (-q.1)]))).trans ?_
    exact mul_le_mul_of_nonneg_right (hδ _) (Real.exp_pos _).le
  have a₂ := (exp_step _ (gap_size hf q)).trans (mul_le_mul_of_nonneg_right hl (Real.exp_pos (4*K)).le)
  have a₃ : ‖Complex.exp (gap f z q) - Complex.exp (gap h z q)‖ ≤ δ*l * Real.exp (4*K+8*K) := by
    refine (exp_diff (gap_size hh q) (S := 8*K) ((norm_sub_le _ _).trans (by linarith [gap_size hf q,gap_size hh q]))).trans ?_
    rw [gap_sub]
    exact mul_le_mul_of_nonneg_right hl' (Real.exp_pos _).le
  have b₁ := mul_le_mul a₁ a₂ (norm_nonneg _) (by positivity)
  have b₂ := mul_le_mul (exp_size (hh (-q.1))) a₃ (norm_nonneg _) (Real.exp_pos _).le
  have c₁ : Real.exp (K+2*K) * Real.exp (4*K) ≤ Real.exp (13*K) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have c₂ : Real.exp K * Real.exp (4*K+8*K) ≤ Real.exp (13*K) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have d₁ := mul_le_mul_of_nonneg_left c₁ (show 0 ≤ δ*(K*l) by positivity)
  have d₂ := mul_le_mul_of_nonneg_left c₂ (show 0 ≤ δ*l by positivity)
  calc _ ≤ δ * Real.exp (K+2*K) * (K*l*Real.exp (4*K)) + Real.exp K * (δ*l*Real.exp (4*K+8*K)) := add_le_add b₁ b₂
    _ ≤ _ := by linarith

/-! ### The operator with a load -/

/-- A weight for which the mean collision rate against the Maxwellian is bounded. -/
structure Load (G : Gas) (W : ℝ) (l : Vel × Direction → ℝ) : Prop where
  meas : Measurable l
  nn : ∀ q, 0 ≤ l q
  int : ∀ v : Vel, Integrable (fun q : Vel × Direction => G.rate q * G.M (v + -q.1) * l q) (volume.prod sphereLaw)
  le : ∀ v : Vel, (∫ q : Vel × Direction, G.rate q * G.M (v + -q.1) * l q ∂(volume.prod sphereLaw)) ≤ W

variable {G : Gas} {W K δ c E : ℝ} {l : Vel × Direction → ℝ} {z : ComplexVel}

theorem Load.w0 (hl : Load G W l) : 0 ≤ W :=
  (integral_nonneg fun q => mul_nonneg (mul_nonneg (G.rate_nn q) (G.M_pos _).le) (hl.nn q)).trans (hl.le 0)

theorem load_apply (hl : Load G W l) {F : Vel × Direction → ℂ} (hF : Measurable F) (hE : Real.exp (‖im z‖^2/(2*G.θ)) ≤ E)
    (hc : 0 ≤ c) (hb : ∀ᵐ q ∂((volume : Measure Vel).prod sphereLaw), ‖F q‖ ≤ c * l q) :
    Integrable (fun q : Vel × Direction => (G.rate q : ℂ) * G.bulk (z + up (-q.1)) * F q) (volume.prod sphereLaw) ∧
    ‖∫ q : Vel × Direction, (G.rate q : ℂ) * G.bulk (z + up (-q.1)) * F q ∂(volume.prod sphereLaw)‖ ≤ E*c*W := by
  have hE0 : 0 ≤ E := (Real.exp_pos _).le.trans hE
  have hpt : ∀ᵐ q ∂((volume : Measure Vel).prod sphereLaw), ‖(G.rate q : ℂ) * G.bulk (z + up (-q.1)) * F q‖ ≤
      E*c * (G.rate q * G.M (re z + -q.1) * l q) := by
    filter_upwards [hb] with q hq
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (G.rate_nn q),G.bulk_norm,im_shift,re_shift]
    have hM := (G.M_pos (re z + -q.1)).le
    have h₁ := mul_le_mul_of_nonneg_right hE hM
    have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left h₁ (G.rate_nn q)) hq (norm_nonneg _)
      (mul_nonneg (G.rate_nn q) (mul_nonneg hE0 hM))
    refine h₂.trans (le_of_eq ?_)
    ring
  have hm : Measurable (fun q : Vel × Direction => (G.rate q : ℂ) * G.bulk (z + up (-q.1)) * F q) :=
    ((Complex.measurable_ofReal.comp G.rate_meas).mul
      (G.bulk_cont.comp (continuous_const.add (up_cont.comp continuous_fst.neg))).measurable).mul hF
  have hi := (hl.int (re z)).const_mul (E*c)
  refine ⟨hi.mono' hm.aestronglyMeasurable hpt,(norm_integral_le_of_norm_le hi hpt).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hl.le _) (mul_nonneg hE0 hc)

theorem net_at (hf : Measurable f) (z : ComplexVel) : Measurable (net f z) := (net_meas hf).comp measurable_prodMk_left

theorem N_int (hl : Load G W l) (hf : Measurable f) (hE : Real.exp (‖im z‖^2/(2*G.θ)) ≤ E) (hK : Near K f z) (hc : 0 ≤ c)
    (hg : ∀ᵐ q ∂((volume : Measure Vel).prod sphereLaw), ‖gap f z q‖ ≤ K*(c*l q)) :
    Integrable (fun q : Vel × Direction => (G.rate q : ℂ) * G.bulk (z + up (-q.1)) * net f z q) (volume.prod sphereLaw) ∧
    ‖G.N f z‖ ≤ E*(Real.exp (5*K)*K*c)*W := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK.self
  refine load_apply hl (net_at hf z) hE (by positivity) (hg.mono fun q hq => (net_size hK q hq).trans (le_of_eq (by ring)))

theorem N_diff (hl : Load G W l) (hf : Measurable f) (hh : Measurable h) (hE : Real.exp (‖im z‖^2/(2*G.θ)) ≤ E)
    (hK : Near K f z) (hK' : Near K h z) (hδ : Near δ (fun z => f z - h z) z) (hc : 0 ≤ c)
    (hg : ∀ᵐ q ∂((volume : Measure Vel).prod sphereLaw), ‖gap f z q‖ ≤ K*(c*l q))
    (hg₁ : ∀ᵐ q ∂((volume : Measure Vel).prod sphereLaw), ‖gap h z q‖ ≤ K*(c*l q))
    (hg₂ : ∀ᵐ q ∂((volume : Measure Vel).prod sphereLaw), ‖gap (fun z => f z - h z) z q‖ ≤ δ*(c*l q)) :
    ‖G.N f z - G.N h z‖ ≤ E*(Real.exp (13*K)*(K+1)*δ*c)*W := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK.self
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ.self
  have i₁ := (N_int hl hf hE hK hc hg).1
  have i₂ := (N_int hl hh hE hK' hc hg₁).1
  have h₁ := (load_apply (z := z) (F := fun q => net f z q - net h z q) (c := Real.exp (13*K)*(K+1)*δ*c) hl
    ((net_at hf z).sub (net_at hh z)) hE (by positivity) (by
      filter_upwards [hg,hg₂] with q a b
      exact (net_diff hK hK' hδ q a b (mul_nonneg hc (hl.nn q))).trans (le_of_eq (by ring)))).2
  refine le_trans (le_of_eq ?_) h₁
  unfold Gas.N
  rw [← integral_sub i₁ i₂]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun q => by ring)

/-- Real values on the real velocities. -/
theorem N_bar (G : Gas) {z : ComplexVel} (hf : ∀ v : Vel, f (bar z + up v) = conj (f (z + up v))) :
    G.N f (bar z) = conj (G.N f z) := by
  unfold Gas.N
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have h0 : f (bar z) = conj (f z) := by simpa [up_zero] using hf 0
  simp only [net,gap,map_mul,map_sub,map_add,map_one,← Complex.exp_conj,Complex.conj_ofReal,hf,h0,← G.bulk_bar,bar_shift]

end Kinetic.Short
end
