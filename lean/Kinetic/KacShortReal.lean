module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacShortCore
public import Kinetic.KacShortCauchy
public import Kinetic.KacShortLoad
public import Kinetic.KacShortJet

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ComplexConjugate
namespace Kinetic.Short

/-! ### The Maxwellian and its increments -/

/-- The same gas with twice the temperature. -/
def Gas.warm (G : Gas) : Gas := ⟨G.m,G.u,2*G.θ,G.γ,G.b,G.hm,by have := G.hθ; positivity,G.hb⟩

theorem Gas.warm_rate (G : Gas) (q : Vel × Direction) : G.warm.rate q = G.rate q := rfl

theorem bulk_near (G : Gas) (x : Vel) {z : ComplexVel} (hz : ‖re z - x‖ ≤ 3) (hi : ‖im z‖ ≤ 3) :
    ‖G.bulk z‖ ≤ 2^(3/2:ℝ) * Real.exp (14/G.θ) * G.warm.M x := by
  have hθ := G.hθ
  have hm := G.hm
  rw [G.bulk_norm]
  have hM : G.M (re z) ≤ 2^(3/2:ℝ) * Real.exp (9/(2*G.θ)) * G.warm.M x := by
    have e : (2*Real.pi*(2*G.θ)) ^ (-3/2:ℝ) = 2^(-3/2:ℝ) * (2*Real.pi*G.θ)^(-3/2:ℝ) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
    have e2 : (2:ℝ)^(3/2:ℝ) * 2^(-3/2:ℝ) = 1 := by rw [← Real.rpow_add (by norm_num)]; norm_num
    unfold Gas.M maxwellian Gas.warm
    simp only
    rw [e]
    have hex : Real.exp (-‖re z - G.u‖^2/(2*G.θ)) ≤ Real.exp (9/(2*G.θ)) * Real.exp (-‖x - G.u‖^2/(2*(2*G.θ))) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h₁ : ‖x-G.u‖^2 ≤ 2*‖re z - G.u‖^2 + 2*9 := by
        have h₂ : ‖x-G.u‖ ≤ ‖re z - G.u‖ + 3 := by
          have := norm_sub_le (re z - G.u) (re z - x)
          rw [show re z - G.u - (re z - x) = x - G.u by abel] at this
          linarith
        have h₃ := norm_nonneg (x-G.u)
        have h₄ := norm_nonneg (re z - G.u)
        nlinarith [sq_nonneg (‖re z - G.u‖ - 3)]
      rw [show 9/(2*G.θ) + -‖x - G.u‖^2/(2*(2*G.θ)) = (18 - ‖x-G.u‖^2)/(2*(2*G.θ)) by field_simp; ring,
        show -‖re z - G.u‖^2/(2*G.θ) = (-(2*‖re z - G.u‖^2))/(2*(2*G.θ)) by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hc : 0 ≤ G.m * (2*Real.pi*G.θ)^(-3/2:ℝ) := by positivity
    calc _ ≤ G.m * (2*Real.pi*G.θ)^(-3/2:ℝ) * (Real.exp (9/(2*G.θ)) * Real.exp (-‖x - G.u‖^2/(2*(2*G.θ)))) :=
          mul_le_mul_of_nonneg_left hex hc
      _ = (2^(3/2:ℝ) * 2^(-3/2:ℝ)) * (G.m * (2*Real.pi*G.θ)^(-3/2:ℝ) * (Real.exp (9/(2*G.θ)) * Real.exp (-‖x - G.u‖^2/(2*(2*G.θ))))) := by
          rw [e2,one_mul]
      _ = _ := by ring
  have hI : Real.exp (‖im z‖^2/(2*G.θ)) ≤ Real.exp (9/(2*G.θ)) := by
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))
    nlinarith [norm_nonneg (im z)]
  have hW := (G.warm.M_pos x).le
  refine (mul_le_mul hI hM (G.M_pos _).le (Real.exp_pos _).le).trans ?_
  have h₅ : Real.exp (9/(2*G.θ)) * Real.exp (9/(2*G.θ)) ≤ Real.exp (14/G.θ) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [show 9/(2*G.θ) + 9/(2*G.θ) = 9/G.θ by field_simp; ring]
    exact div_le_div_of_nonneg_right (by norm_num) hθ.le
  have h₆ := mul_le_mul_of_nonneg_right h₅ (show 0 ≤ (2:ℝ)^(3/2:ℝ) * G.warm.M x by positivity)
  linarith

theorem bulk_slice (G : Gas) (z : ComplexVel) (e : Vel) : Differentiable ℂ fun s : ℂ => G.bulk (z + s • up e) := by
  unfold Gas.bulk
  have h (i : Fin 3) : Differentiable ℂ (fun s : ℂ => (z + s • up e) i) := by
    have : (fun s : ℂ => (z + s • up e) i) = fun s => z i + s * (e i : ℂ) := by funext s; simp [up]
    rw [this]; fun_prop
  have h₂ : Differentiable ℂ fun s : ℂ => ∑ i, ((z + s • up e) i - (G.u i : ℂ))^2 :=
    Differentiable.fun_sum fun i _ => ((h i).sub_const _).pow 2
  exact ((h₂.neg.div_const _).cexp).const_mul _

/-- Increments of the Maxwellian for small steps. -/
theorem bulk_trip (G : Gas) : ∃ C, 0 ≤ C ∧ ∀ x h : Vel, ‖h‖ ≤ 1 →
    Trip (C*G.warm.M x) (C*G.warm.M x*‖h‖) (C*G.warm.M x*‖h‖^2) (G.bulk (up x)) (G.bulk (up (x+h))) (G.bulk (up (x-h))) := by
  let A := 2^(3/2:ℝ) * Real.exp (14/G.θ)
  have hA : 0 ≤ A := by positivity
  refine ⟨128*A,by positivity,fun x h hh => ?_⟩
  have hM := (G.warm.M_pos x).le
  have hB (y : Vel) (hy : ‖y‖ ≤ 3) : ‖G.bulk (up (x+y))‖ ≤ A*G.warm.M x :=
    bulk_near G x (by rw [re_up,add_sub_cancel_left]; exact hy) (by rw [im_up,norm_zero]; norm_num)
  have h0 := hB 0 (by simp)
  have ha := hB h (by linarith)
  have hb := hB (-h) (by rw [norm_neg]; linarith)
  rw [add_zero] at h0
  rw [← sub_eq_add_neg] at hb
  have hAM : 0 ≤ A*G.warm.M x := by positivity
  rcases eq_or_ne h 0 with rfl | hne
  · refine ⟨h0.trans (by linarith),ha.trans (by linarith),hb.trans (by linarith),?_,?_,?_⟩
    · simp
    · simp
    · simp only [add_zero,sub_zero,norm_zero]
      rw [← two_mul,sub_self]
      simp
  have hn : 0 < ‖h‖ := norm_pos_iff.mpr hne
  let e : Vel := (‖h‖⁻¹) • h
  have he : ‖e‖ = 1 := by simp only [e]; rw [norm_smul,norm_inv,norm_norm]; field_simp
  have hhe : h = ‖h‖ • e := by simp only [e]; rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  let φ (s : ℂ) : ℂ := G.bulk (up x + s • up e)
  have hφ : DifferentiableOn ℂ φ (Metric.ball 0 2) := (bulk_slice G (up x) e).differentiableOn
  have hφB : ∀ s ∈ Metric.ball (0:ℂ) 2, ‖φ s‖ ≤ A*G.warm.M x := fun s hs => by
    rw [mem_ball_zero_iff] at hs
    refine bulk_near G x ?_ ?_
    · have : re (up x + s • up e) - x = s.re • e := by ext i; simp [re,up]
      rw [this,norm_smul,he,mul_one]
      exact (Complex.abs_re_le_norm s).trans (by linarith)
    · rw [im_slice,im_up,zero_add,norm_smul,he,mul_one]
      exact (Complex.abs_im_le_norm s).trans (by linarith)
  have hs : ‖((‖h‖ : ℝ) : ℂ)‖ = ‖h‖ := by rw [Complex.norm_real,norm_norm]
  have p₁ : φ ((‖h‖ : ℝ) : ℂ) = G.bulk (up (x+h)) := by
    simp only [φ]; rw [← up_smul,← hhe,← up_add]
  have p₂ : φ (-((‖h‖ : ℝ) : ℂ)) = G.bulk (up (x-h)) := by
    simp only [φ]; rw [neg_smul,← up_smul,← hhe,sub_eq_add_neg,up_add,up_neg]
  have p₀ : φ 0 = G.bulk (up x) := by simp [φ]
  have f₁ := holo_first (by norm_num) hφ hφB (s := ((‖h‖ : ℝ) : ℂ)) (by rw [hs]; linarith)
  have f₂ := holo_first (by norm_num) hφ hφB (s := -((‖h‖ : ℝ) : ℂ)) (by rw [norm_neg,hs]; linarith)
  have f₃ := holo_second (by norm_num) hφ hφB (s := ((‖h‖ : ℝ) : ℂ)) (by rw [hs]; linarith)
  rw [p₁,p₀,hs] at f₁
  rw [p₂,p₀,norm_neg,hs] at f₂
  rw [p₁,p₂,p₀,hs] at f₃
  have q₁ : 0 ≤ A*G.warm.M x*‖h‖ := by positivity
  have q₂ : 0 ≤ A*G.warm.M x*‖h‖^2 := by positivity
  exact ⟨h0.trans (by linarith),ha.trans (by linarith),hb.trans (by linarith),f₁.trans (by linarith),f₂.trans (by linarith),
    f₃.trans (by linarith)⟩

/-! ### The class of functions with bounded increments -/

/-- Increments along the real velocities. -/
structure Tame (K₁ K₂ : ℝ) (f : ComplexVel → ℂ) : Prop where
  first : ∀ x h : Vel, ‖f (up (x+h)) - f (up x)‖ ≤ K₁*‖h‖
  second : ∀ x h : Vel, ‖f (up (x+h)) + f (up (x-h)) - 2 * f (up x)‖ ≤ K₂*‖h‖^2

variable {K K₁ K₂ : ℝ} {f : ComplexVel → ℂ}

theorem Tame.trip (hf : Tame K₁ K₂ f) (hb : ∀ x : Vel, ‖f (up x)‖ ≤ K) (x h y : Vel) :
    Trip K (K₁*‖h‖) (K₂*‖h‖^2) (f (up x + up y)) (f (up (x+h) + up y)) (f (up (x-h) + up y)) := by
  have e₀ : up x + up y = up (x+y) := (up_add _ _).symm
  have e₁ : up (x+h) + up y = up (x+y+h) := by rw [← up_add]; congr 1; abel
  have e₂ : up (x-h) + up y = up (x+y-h) := by rw [← up_add]; congr 1; abel
  rw [e₀,e₁,e₂]
  refine ⟨hb _,hb _,hb _,hf.first _ _,?_,hf.second _ _⟩
  have := hf.first (x+y) (-h)
  rwa [norm_neg,← sub_eq_add_neg] at this

/-- Bounded increments pass through an integral with a load. -/
theorem integral_tame {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : Vel → X → ℂ} {w : Vel → X → ℝ} {C W : ℝ} (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hF : ∀ x, AEStronglyMeasurable (F x) μ) (hw : ∀ x, Integrable (w x) μ) (hwW : ∀ x, (∫ q, w x q ∂μ) ≤ W)
    (h₀ : ∀ x q, ‖F x q‖ ≤ C * w x q) (h₁ : ∀ x h, ‖h‖ ≤ 1 → ∀ q, ‖F (x+h) q - F x q‖ ≤ C*‖h‖ * w x q)
    (h₂ : ∀ x h, ‖h‖ ≤ 1 → ∀ q, ‖F (x+h) q + F (x-h) q - 2 * F x q‖ ≤ C*‖h‖^2 * w x q) (x h : Vel) :
    ‖(∫ q, F (x+h) q ∂μ) - ∫ q, F x q ∂μ‖ ≤ 4*C*W*‖h‖ ∧
    ‖(∫ q, F (x+h) q ∂μ) + (∫ q, F (x-h) q ∂μ) - 2 * ∫ q, F x q ∂μ‖ ≤ 4*C*W*‖h‖^2 := by
  have hFi (x : Vel) : Integrable (F x) μ := ((hw x).const_mul C).mono' (hF x) (ae_of_all _ (h₀ x))
  have bound {c : ℝ} (hc : 0 ≤ c) (x : Vel) {E : X → ℂ} (hE : ∀ q, ‖E q‖ ≤ c * w x q) : ‖∫ q, E q ∂μ‖ ≤ c*W := by
    refine (norm_integral_le_of_norm_le ((hw x).const_mul c) (ae_of_all _ hE)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hwW x) hc
  have size (x : Vel) : ‖∫ q, F x q ∂μ‖ ≤ C*W := bound hC x (h₀ x)
  have hCW : 0 ≤ C*W := mul_nonneg hC hW
  have hn := norm_nonneg h
  constructor
  · rcases le_total ‖h‖ 1 with hh | hh
    · rw [← integral_sub (hFi _) (hFi _)]
      refine (bound (mul_nonneg hC hn) x (h₁ x h hh)).trans ?_
      nlinarith [mul_nonneg hCW hn]
    · have a₁ := norm_sub_le (∫ q, F (x+h) q ∂μ) (∫ q, F x q ∂μ)
      have a₂ := mul_le_mul_of_nonneg_left hh hCW
      linarith [size x,size (x+h)]
  · rcases le_total ‖h‖ 1 with hh | hh
    · have i₁ : Integrable (fun q => F (x+h) q + F (x-h) q) μ := (hFi _).add (hFi _)
      have e : (∫ q, F (x+h) q ∂μ) + (∫ q, F (x-h) q ∂μ) - 2 * ∫ q, F x q ∂μ = ∫ q, (F (x+h) q + F (x-h) q - 2 * F x q) ∂μ := by
        rw [integral_sub i₁ ((hFi x).const_mul 2),integral_add (hFi _) (hFi _),integral_const_mul]
      rw [e]
      refine (bound (mul_nonneg hC (sq_nonneg _)) x (h₂ x h hh)).trans ?_
      nlinarith [mul_nonneg hCW (sq_nonneg ‖h‖)]
    · have a₁ := norm_sub_le ((∫ q, F (x+h) q ∂μ) + ∫ q, F (x-h) q ∂μ) (2 * ∫ q, F x q ∂μ)
      have a₂ := norm_add_le (∫ q, F (x+h) q ∂μ) (∫ q, F (x-h) q ∂μ)
      have a₃ : ‖2 * ∫ q, F x q ∂μ‖ = 2*‖∫ q, F x q ∂μ‖ := by rw [norm_mul]; norm_num
      have a₄ : 1 ≤ ‖h‖^2 := one_le_pow₀ hh
      have a₅ := mul_le_mul_of_nonneg_left a₄ hCW
      linarith [size x,size (x+h),size (x-h)]

theorem net_eq (f : ComplexVel → ℂ) (z : ComplexVel) (q : Vel × Direction) : net f z q =
    Complex.exp (f (z + up (one q)) + f (z + up (two q)) - f z) - Complex.exp (f (z + up (-q.1))) := by
  unfold net gap
  rw [mul_sub,mul_one,← Complex.exp_add]
  congr 2; ring

def D₀ (K : ℝ) : ℝ := Real.exp (K+K+K) + Real.exp K
def D₁ (K K₁ : ℝ) : ℝ := Real.exp (3*(K+K+K))*(K₁+K₁+K₁) + Real.exp (3*K)*K₁
def D₂ (K K₁ K₂ : ℝ) : ℝ := Real.exp (3*(K+K+K))*(K₂+K₂+K₂+2*(K₁+K₁+K₁)^2) + Real.exp (3*K)*(K₂+2*K₁^2)

theorem Tame.net_trip (hf : Tame K₁ K₂ f) (hb : ∀ x : Vel, ‖f (up x)‖ ≤ K) (x h : Vel) (q : Vel × Direction) :
    Trip (D₀ K) (D₁ K K₁*‖h‖) (D₂ K K₁ K₂*‖h‖^2) (net f (up x) q) (net f (up (x+h)) q) (net f (up (x-h)) q) := by
  have t₁ := hf.trip hb x h (one q)
  have t₂ := hf.trip hb x h (two q)
  have t₃ := hf.trip hb x h 0
  have t₄ := hf.trip hb x h (-q.1)
  simp only [up_zero,add_zero] at t₃
  have t := (((t₁.add t₂).sub t₃).exp).sub t₄.exp
  rw [net_eq,net_eq,net_eq]
  refine t.mono le_rfl (le_of_eq ?_) (le_of_eq ?_)
  · unfold D₁; ring
  · unfold D₂; ring

/-- A product of two triples, with plain constants. -/
theorem prod_trip {A E₀ E₁ E₂ n : ℝ} {p a b q c d : ℂ} (hA : 0 ≤ A) (h₀ : 0 ≤ E₀) (h₁ : 0 ≤ E₁) (h₂ : 0 ≤ E₂) (hn : 0 ≤ n)
    (t : Trip A (A*n) (A*n^2) p a b) (t' : Trip E₀ (E₁*n) (E₂*n^2) q c d) :
    Trip (A*(E₀+3*E₁+E₂)) (A*(E₀+3*E₁+E₂)*n) (A*(E₀+3*E₁+E₂)*n^2) (p*q) (a*c) (b*d) := by
  refine (t.mul t').mono (mul_le_mul_of_nonneg_left (by linarith) hA) ?_ ?_
  · have := mul_le_mul_of_nonneg_left (show E₀+E₁ ≤ E₀+3*E₁+E₂ by linarith) (mul_nonneg hA hn)
    linarith
  · have := mul_le_mul_of_nonneg_left (show E₀+2*E₁+E₂ ≤ E₀+3*E₁+E₂ by linarith) (mul_nonneg hA (sq_nonneg n))
    linarith

theorem rate_scale {ρ B c l : ℝ} {w : ℂ} (hρ : 0 ≤ ρ) (hB : 0 ≤ B) (hw : ‖w‖ ≤ B) (hl : 1 ≤ l) (hc : B = c) :
    ‖(ρ : ℂ)*w‖ ≤ ρ*c*l := by
  subst hc
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hρ]
  exact (mul_le_mul_of_nonneg_left hw hρ).trans (le_mul_of_one_le_right (mul_nonneg hρ hB) hl)

theorem integrand_at (G : Gas) (hf : Measurable f) (z : ComplexVel) :
    Measurable (fun q : Vel × Direction => (G.rate q : ℂ) * (G.bulk (z + up (-q.1)) * net f z q)) := by
  have h₁ : Measurable (fun q : Vel × Direction => (G.rate q : ℂ)) := Complex.measurable_ofReal.comp G.rate_meas
  have h₂ : Measurable (fun q : Vel × Direction => G.bulk (z + up (-q.1))) :=
    (G.bulk_cont.comp (continuous_const.add (up_cont.comp continuous_fst.neg))).measurable
  exact h₁.mul (h₂.mul (net_at hf z))

/-- The collision operator keeps bounded increments. -/
theorem N_tame (G : Gas) {W : ℝ} {l : Vel × Direction → ℝ} (hl : Load G.warm W l) (hl1 : ∀ q, 1 ≤ l q)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) : ∃ C, 0 ≤ C ∧ ∀ f, Measurable f → (∀ x : Vel, ‖f (up x)‖ ≤ K) → Tame K₁ K₂ f → Tame C C (G.N f) := by
  obtain ⟨A,hA,hM⟩ := bulk_trip G
  have hW := hl.w0
  obtain ⟨E₀,hE₀⟩ : ∃ E, E = D₀ K := ⟨_,rfl⟩
  obtain ⟨E₁,hE₁⟩ : ∃ E, E = D₁ K K₁ := ⟨_,rfl⟩
  obtain ⟨E₂,hE₂⟩ : ∃ E, E = D₂ K K₁ K₂ := ⟨_,rfl⟩
  have n₀ : 0 ≤ E₀ := by rw [hE₀]; unfold D₀; positivity
  have n₁ : 0 ≤ E₁ := by rw [hE₁]; unfold D₁; positivity
  have n₂ : 0 ≤ E₂ := by rw [hE₂]; unfold D₂; positivity
  obtain ⟨E,hE⟩ : ∃ E, E = E₀+3*E₁+E₂ := ⟨_,rfl⟩
  have nE : 0 ≤ E := by rw [hE]; positivity
  refine ⟨4*(A*E)*W,by positivity,fun f hf hb ht => ?_⟩
  have key (x h : Vel) (hh : ‖h‖ ≤ 1) (q : Vel × Direction) :
      Trip (A*G.warm.M (x + -q.1)*E) (A*G.warm.M (x + -q.1)*E*‖h‖) (A*G.warm.M (x + -q.1)*E*‖h‖^2)
        (G.bulk (up x + up (-q.1)) * net f (up x) q) (G.bulk (up (x+h) + up (-q.1)) * net f (up (x+h)) q)
        (G.bulk (up (x-h) + up (-q.1)) * net f (up (x-h)) q) := by
    have m := hM (x + -q.1) h hh
    rw [show x + -q.1 + h = (x+h) + -q.1 by abel,show x + -q.1 - h = (x-h) + -q.1 by abel,up_add x,up_add (x+h),up_add (x-h)] at m
    have t := ht.net_trip hb x h q
    rw [← hE₀,← hE₁,← hE₂] at t
    rw [hE]
    exact prod_trip (mul_nonneg hA (G.warm.M_pos _).le) n₀ n₁ n₂ (norm_nonneg h) m t
  have hM0 (x : Vel) (q : Vel × Direction) : 0 ≤ A*G.warm.M (x + -q.1)*E := mul_nonneg (mul_nonneg hA (G.warm.M_pos _).le) nE
  let F (x : Vel) (q : Vel × Direction) : ℂ := (G.rate q : ℂ) * (G.bulk (up x + up (-q.1)) * net f (up x) q)
  let w (x : Vel) (q : Vel × Direction) : ℝ := G.warm.rate q * G.warm.M (x + -q.1) * l q
  have hw (x q) : w x q = G.rate q * G.warm.M (x + -q.1) * l q := by simp only [w,G.warm_rate]
  have b₀ (x q) : ‖F x q‖ ≤ A*E * w x q := by
    have := rate_scale (G.rate_nn q) (hM0 x q) (key x 0 (by simp) q).s₀ (hl1 q) rfl
    rw [hw]
    linarith
  have b₁ (x h : Vel) (hh : ‖h‖ ≤ 1) (q) : ‖F (x+h) q - F x q‖ ≤ A*E*‖h‖ * w x q := by
    have := rate_scale (G.rate_nn q) (mul_nonneg (hM0 x q) (norm_nonneg h)) (key x h hh q).da (hl1 q) rfl
    rw [mul_sub] at this
    rw [hw]
    exact this.trans (le_of_eq (by ring))
  have b₂ (x h : Vel) (hh : ‖h‖ ≤ 1) (q) : ‖F (x+h) q + F (x-h) q - 2 * F x q‖ ≤ A*E*‖h‖^2 * w x q := by
    have := rate_scale (G.rate_nn q) (mul_nonneg (hM0 x q) (sq_nonneg ‖h‖)) (key x h hh q).dd (hl1 q) rfl
    rw [mul_sub,mul_add,mul_left_comm (G.rate q : ℂ) 2] at this
    rw [hw]
    exact this.trans (le_of_eq (by ring))
  have hmF (x) : AEStronglyMeasurable (F x) ((volume : Measure Vel).prod sphereLaw) := by
    exact (integrand_at G hf (up x)).aestronglyMeasurable
  have h := integral_tame (μ := (volume : Measure Vel).prod sphereLaw) (F := F) (w := w) (C := A*E) (W := W) (mul_nonneg hA nE) hW
    hmF hl.int hl.le b₀ b₁ b₂
  have e (x : Vel) : G.N f (up x) = ∫ q, F x q ∂((volume : Measure Vel).prod sphereLaw) := by
    unfold Gas.N
    exact integral_congr_ae (ae_of_all _ fun q => mul_assoc _ _ _)
  constructor
  · intro x k
    rw [e,e]
    exact (h x k).1
  · intro x k
    rw [e,e,e]
    exact (h x k).2

end Kinetic.Short
end
