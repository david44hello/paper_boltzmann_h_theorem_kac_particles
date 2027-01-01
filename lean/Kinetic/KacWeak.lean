module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacMean
public import Kinetic.WeakBoltzmann

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
open Weak

variable {n m : ℕ} {γ : ℝ} {b : ℝ → ℝ} {φ : Fin m → Density} {ψ : (Fin m → ℝ) → ℝ}

/-- The averages of finitely many functions. -/
def means (φ : Fin m → Density) (μ : Cloud) : Fin m → ℝ := fun i => avg (φ i) μ

/-- A function of finitely many averages. -/
def cyl (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density) (μ : Cloud) : ℝ := ψ (fun i => avg (φ i) μ)

/-- The jumps of finitely many functions in one collision. -/
def leaps (φ : Fin m → Density) (z : Collision) : Fin m → ℝ := fun i => jump (φ i) z

theorem tests_bound (hφ : ∀ i, IsTest (φ i)) : ∃ M, 0 ≤ M ∧ ∀ i v, |φ i v| ≤ M := by
  choose C hC using fun i => test_bound (hφ i)
  refine ⟨∑ i, |C i|,Finset.sum_nonneg fun i _ => abs_nonneg _,fun i v => ?_⟩
  exact ((hC i v).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))

theorem avg_abs {f : Density} {M : ℝ} (h : ∀ v, |f v| ≤ M) (μ : Cloud) : |avg f μ| ≤ M := by
  have := norm_integral_le_of_norm_le_const (μ := (μ : Measure Vel)) (f := f) (C := M)
    (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact h v)
  rw [Real.norm_eq_abs] at this
  simpa [avg] using this

theorem means_ball {M : ℝ} (hM : 0 ≤ M) (h : ∀ i v, |φ i v| ≤ M) (μ : Cloud) :
    means φ μ ∈ Metric.closedBall (0 : Fin m → ℝ) M := by
  rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg hM]
  exact fun i => avg_abs (h i) μ

theorem means_cont (hφ : ∀ i, IsTest (φ i)) : Continuous (means φ) := by
  obtain ⟨M,_,h⟩ := tests_bound hφ
  exact continuous_pi fun i => avg_continuous (hφ i).1.continuous (h i)

theorem cyl_cont (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) : Continuous (cyl ψ φ) :=
  hψ.continuous.comp (means_cont hφ)

theorem ball_bound {E : Type*} [NormedAddCommGroup E] {f : (Fin m → ℝ) → E} (hf : Continuous f) (M : ℝ) :
    ∃ A, 0 ≤ A ∧ ∀ y ∈ Metric.closedBall (0 : Fin m → ℝ) M, ‖f y‖ ≤ A := by
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0 : Fin m → ℝ) M).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max A 0,le_max_right _ _,fun y hy => (hA y hy).trans (le_max_left _ _)⟩

theorem cyl_bdd (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) : ∃ c, ∀ μ, |cyl ψ φ μ| ≤ c := by
  obtain ⟨M,hM,h⟩ := tests_bound hφ
  obtain ⟨A,_,hA⟩ := ball_bound hψ.continuous M
  exact ⟨A,fun μ => hA _ (means_ball hM h μ)⟩

/-- The first order expansion, uniformly on a ball. -/
theorem fine_step (hψ : ContDiff ℝ 1 ψ) (M : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0,
    ∀ y ∈ Metric.closedBall (0 : Fin m → ℝ) M, ∀ z ∈ Metric.closedBall (0 : Fin m → ℝ) M,
      ‖z - y‖ < δ → |ψ z - ψ y - fderiv ℝ ψ y (z - y)| ≤ ε * ‖z - y‖ := by
  have hc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  have hu := (isCompact_closedBall (0 : Fin m → ℝ) M).uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨δ,hδ,fun y hy z hz hyz => ?_⟩
  let s := Metric.closedBall (0 : Fin m → ℝ) M ∩ Metric.ball y δ
  have hs : Convex ℝ s := (convex_closedBall _ _).inter (convex_ball _ _)
  have := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := ψ) (f' := fderiv ℝ ψ)
    (φ := fderiv ℝ ψ y) (C := ε) (x := y) (y := z)
    (fun x _ => (hψ.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
    (fun x hx => by
      have := (h x hx.1 y hy hx.2).le
      rwa [dist_eq_norm] at this)
    ⟨hy,Metric.mem_ball_self hδ⟩ ⟨hz,by rwa [Metric.mem_ball,dist_eq_norm]⟩
  exact this

theorem coarse_step (hψ : ContDiff ℝ 1 ψ) (M : ℝ) : ∃ A, 0 ≤ A ∧
    (∀ y ∈ Metric.closedBall (0 : Fin m → ℝ) M, ‖fderiv ℝ ψ y‖ ≤ A) ∧
    ∀ y ∈ Metric.closedBall (0 : Fin m → ℝ) M, ∀ z ∈ Metric.closedBall (0 : Fin m → ℝ) M,
      |ψ z - ψ y| ≤ A * ‖z - y‖ := by
  obtain ⟨A,hA,h⟩ := ball_bound (hψ.continuous_fderiv one_ne_zero) M
  refine ⟨A,hA,h,fun y hy z hz => ?_⟩
  exact (convex_closedBall (0 : Fin m → ℝ) M).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (hψ.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt) h hy hz

/-- One collision changes an average by the jump over the number of the particles. -/
theorem avg_step (f : Density) (q : Collision × State n) :
    avg f (cloud (join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2)) - avg f (cloud (join q.1.1 q.2)) =
      jump f q.1 / ((n+2 : ℕ) : ℝ) := by
  rw [avg_cloud,avg_cloud,← sub_div]
  congr 1
  simp only [Fin.sum_univ_succ,join,Matrix.cons_val_zero,Matrix.cons_val_succ,jump,pairTest]
  ring

theorem means_step (q : Collision × State n) :
    means φ (cloud (join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2)) - means φ (cloud (join q.1.1 q.2)) =
      (((n+2 : ℕ) : ℝ))⁻¹ • leaps φ q.1 := by
  funext i
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul]
  exact avg_step (φ i) q

theorem leaps_meas (hφ : ∀ i, IsTest (φ i)) : Measurable (leaps φ) :=
  measurable_pi_iff.mpr fun i => Transport.jump_meas (hφ i)

theorem leaps_bound {M : ℝ} (hM : 0 ≤ M) (h : ∀ i v, |φ i v| ≤ M) (z : Collision) : ‖leaps φ z‖ ≤ 4*M := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have k (x y c d : Vel) : |φ i x + φ i y - (φ i c + φ i d)| ≤ 4*M := by
    have h₁ := abs_le.mp (h i x)
    have h₂ := abs_le.mp (h i y)
    have h₃ := abs_le.mp (h i c)
    have h₄ := abs_le.mp (h i d)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact k _ _ _ _

theorem leaps_square (z : Collision) : ‖leaps φ z‖^2 ≤ ∑ i, (jump (φ i) z)^2 := by
  have h0 : 0 ≤ ∑ i, (jump (φ i) z)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have : ‖leaps φ z‖ ≤ Real.sqrt (∑ i, (jump (φ i) z)^2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => (jump (φ i) z)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i))
  calc ‖leaps φ z‖^2 ≤ (Real.sqrt (∑ i, (jump (φ i) z)^2))^2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = _ := Real.sq_sqrt h0

/-- The scaled change of a function of the averages in one collision. -/
def shift (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density) (q : Collision × State n) : ℝ :=
  ((n+2 : ℕ) : ℝ) * (after (fun V => cyl ψ φ (cloud V)) q - before (fun V => cyl ψ φ (cloud V)) q)

theorem number_pos (n : ℕ) : (0:ℝ) < ((n+2 : ℕ) : ℝ) := by positivity

/-- The scaled change is bounded by the jumps. -/
theorem shift_bound {M A : ℝ} (hM : 0 ≤ M) (h : ∀ i v, |φ i v| ≤ M)
    (hA : ∀ y ∈ Metric.closedBall (0 : Fin m → ℝ) M, ∀ z ∈ Metric.closedBall (0 : Fin m → ℝ) M,
      |ψ z - ψ y| ≤ A * ‖z - y‖) (q : Collision × State n) : |shift ψ φ q| ≤ A * ‖leaps φ q.1‖ := by
  have hN := number_pos n
  have h₁ := hA _ (means_ball hM h (cloud (join q.1.1 q.2))) _
    (means_ball hM h (cloud (join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2)))
  rw [means_step,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hN.le)] at h₁
  rw [shift,abs_mul,abs_of_pos hN]
  refine (mul_le_mul_of_nonneg_left h₁ hN.le).trans (le_of_eq ?_)
  field_simp

theorem coord_meas : Measurable (fun q : Collision × State n => join q.1.1 q.2) :=
  join_meas.comp (show Measurable (fun q : Collision × State n => (q.1.1,q.2)) by fun_prop)

theorem coord_after : Measurable (fun q : Collision × State n =>
    join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2) :=
  join_meas.comp (show Measurable (fun q : Collision × State n =>
    (((q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) : Pair),q.2)) by fun_prop)

theorem observable_meas (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) :
    Measurable (fun V : State (n+2) => cyl ψ φ (cloud V)) :=
  (cyl_cont hψ hφ).measurable.comp cloud_meas

theorem shift_meas (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) :
    Measurable (shift (n := n) ψ φ) := by
  have h := observable_meas (n := n) hψ hφ
  exact ((h.comp coord_after).sub (h.comp coord_meas)).const_mul _

/-- The order of the angle and the other velocities does not matter. -/
def shuffle (x : (Pair × State n) × Direction) : Collision × State n := ((x.1.1,x.2),x.1.2)

theorem shuffle_preserving : MeasurePreserving (shuffle (n := n))
    (((volume : Measure Pair).prod volume).prod sphereLaw) (fullLaw n) := by
  haveI := sphere_prob
  haveI hs : SigmaFinite sphereLaw := inferInstance
  haveI : SFinite ((volume : Measure (State n)).prod sphereLaw) :=
    @Measure.prod.instSFinite _ _ _ _ _ inferInstance _ inferInstance
  have h₁ := measurePreserving_prodAssoc (volume : Measure Pair) (volume : Measure (State n)) sphereLaw
  have h₂ : MeasurePreserving (Prod.map id Prod.swap) ((volume : Measure Pair).prod
      ((volume : Measure (State n)).prod sphereLaw)) ((volume : Measure Pair).prod (sphereLaw.prod volume)) :=
    (MeasurePreserving.id _).prod Measure.measurePreserving_swap
  have h₃ := (measurePreserving_prodAssoc (volume : Measure Pair) sphereLaw (volume : Measure (State n))).symm
  exact h₃.comp (h₂.comp h₁)

/-- First the mean over the angles, then the integral over the states. -/
theorem angle_first {f : Collision → ℝ≥0∞} (hf : Measurable f) {h : Pair × State n → ℝ≥0∞} (hh : Measurable h) :
    (∫⁻ q, f q.1 * h (q.1.1,q.2) ∂fullLaw n) =
      ∫⁻ x, (∫⁻ σ, f (x.1,σ) ∂sphereLaw) * h x ∂(volume : Measure Pair).prod volume := by
  let := sphere_prob
  have hm : Measurable (fun q : Collision × State n => f q.1 * h (q.1.1,q.2)) :=
    (hf.comp measurable_fst).mul (hh.comp (by fun_prop))
  rw [← shuffle_preserving.lintegral_comp hm]
  refine (lintegral_prod _ (hm.comp shuffle_preserving.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun x => ?_
  exact lintegral_mul_const (h x) (f := fun σ => f (x.1,σ)) (hf.comp measurable_prodMk_left)

/-- The angular weight of a set of collisions for all tests together. -/
def load (γ : ℝ) (b : ℝ → ℝ) (φ : Fin m → Density) (S : Set Collision) (p : Pair) : ℝ :=
  ∑ i, Transport.angularTest γ b (φ i) (S.indicator fun _ => 1) p

theorem ind_nn (S : Set Collision) (z : Collision) : 0 ≤ S.indicator (fun _ => (1:ℝ)) z :=
  indicator_nonneg (fun _ _ => zero_le_one) z

theorem load_nn (S : Set Collision) (p : Pair) : 0 ≤ load γ b φ S p :=
  Finset.sum_nonneg fun i _ => integral_nonneg fun σ => mul_nonneg (ind_nn S _) (Transport.scaled_nn _ _ _ _)

theorem load_meas (hb : Measurable b) (hφ : ∀ i, IsTest (φ i)) {S : Set Collision} (hS : MeasurableSet S) :
    Measurable (load γ b φ S) := by
  let := sphere_prob
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (((measurable_const.indicator hS).mul (Transport.scaled_meas hb (hφ i) γ)).stronglyMeasurable
    |>.integral_prod_right' (ν := sphereLaw)).measurable

theorem load_growth (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : ∀ i, IsTest (φ i)) :
    ∀ δ > 0, ∃ K, 0 ≤ K ∧ ∀ S p, load γ b φ S p ≤ K + δ * ‖p.2‖^2 := by
  intro δ hδ
  have hδ' : 0 < δ / (m+1) := by positivity
  choose K hK h using fun i => uniform_subgrowth hl hu hb (hφ i) (δ/(m+1)) hδ'
  refine ⟨∑ i, K i,Finset.sum_nonneg fun i _ => hK i,fun S p => ?_⟩
  refine (Finset.sum_le_sum fun i _ => (le_abs_self _).trans (h i _ (ind_bound S) p)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [mul_div_assoc',div_le_iff₀ (by positivity)]
  nlinarith

theorem load_lintegral (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : ∀ i, IsTest (φ i))
    {S : Set Collision} (hS : MeasurableSet S) (p : Pair) :
    (∫⁻ σ, ENNReal.ofReal (S.indicator (fun _ => 1) (p,σ) * ∑ i, Transport.scaledJump γ b (φ i) (p,σ)) ∂sphereLaw)
      = ENNReal.ofReal (load γ b φ S p) := by
  have hi (i) : Integrable (fun σ => S.indicator (fun _ => (1:ℝ)) (p,σ) *
      Transport.scaledJump γ b (φ i) (p,σ)) sphereLaw :=
    (scaled_slice hl hu hb (hφ i) p).bdd_mul (c := 1)
      ((measurable_const.indicator hS).comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun σ => ind_bound _ _)
  have he : load γ b φ S p = ∫ σ, S.indicator (fun _ => 1) (p,σ) *
      ∑ i, Transport.scaledJump γ b (φ i) (p,σ) ∂sphereLaw := by
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => hi i]
    rfl
  rw [he,ofReal_integral_eq_lintegral_ofReal]
  · simp only [Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ => hi i
  · exact ae_of_all _ fun σ => mul_nonneg (ind_nn S _)
      (Finset.sum_nonneg fun i _ => Transport.scaled_nn _ _ _ _)

end Kinetic.Kac
end
