module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacGrazeFlux

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.Kac
open Weak

variable {n m : ℕ} {γ θ C N : ℝ} {b : ℝ → ℝ} {u : Vel} {φ : Fin m → Density} {ψ : (Fin m → ℝ) → ℝ}
  {β : ℕ → ℝ → ℝ} {X : Pair → ℝ}

/-- The averages without the first pair. A collision of this pair does not change them. -/
def restMeans (φ : Fin m → Density) (W : State n) : Fin m → ℝ := fun i => (∑ j, φ i (W j)) / ((n+2 : ℕ) : ℝ)

theorem rest_ball {M : ℝ} (hM : 0 ≤ M) (h : ∀ i v, |φ i v| ≤ M) (W : State n) :
    restMeans φ W ∈ Metric.closedBall (0 : Fin m → ℝ) M := by
  rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg hM]
  intro i
  have hN := number_pos n
  rw [restMeans,Real.norm_eq_abs,abs_div,abs_of_pos hN,div_le_iff₀ hN]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => h i (W j)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  nlinarith

theorem rest_near {M : ℝ} (hM : 0 ≤ M) (h : ∀ i v, |φ i v| ≤ M) (x : Pair × State n) :
    ‖means φ (cloud (join x.1 x.2)) - restMeans φ x.2‖ ≤ (((n+2 : ℕ) : ℝ))⁻¹ * (2*M) := by
  have hN := number_pos n
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have he : (means φ (cloud (join x.1 x.2)) - restMeans φ x.2) i = (((n+2 : ℕ) : ℝ))⁻¹ *
      (φ i (x.1.1 + (1/2:ℝ) • x.1.2) + φ i (x.1.1 - (1/2:ℝ) • x.1.2)) := by
    rw [Pi.sub_apply,means,avg_cloud,restMeans,← sub_div]
    simp only [Fin.sum_univ_succ,join,Matrix.cons_val_zero,Matrix.cons_val_succ]
    rw [div_eq_inv_mul]
    ring
  rw [he,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hN)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (inv_pos.mpr hN).le
  linarith [h i (x.1.1 + (1/2:ℝ) • x.1.2),h i (x.1.1 - (1/2:ℝ) • x.1.2)]

/-- The partial derivatives at the averages without the first pair. -/
def restSlope (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density) (i : Fin m) (W : State n) : ℝ :=
  fderiv ℝ ψ (restMeans φ W) (fun j => if i = j then 1 else 0)

theorem restSlope_sum (W : State n) (v : Fin m → ℝ) :
    fderiv ℝ ψ (restMeans φ W) v = ∑ i, v i * restSlope ψ φ i W :=
  LinearMap.pi_apply_eq_sum_univ (fderiv ℝ ψ (restMeans φ W)).toLinearMap v

theorem unit_norm (i : Fin m) : ‖(fun j => if i = j then (1:ℝ) else 0)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  split_ifs <;> simp

theorem restSlope_meas (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) (i : Fin m) :
    Measurable (restSlope (n := n) ψ φ i) := by
  have h₁ : Continuous (restMeans (n := n) φ) := continuous_pi fun i =>
    (continuous_finsetSum _ fun j _ => (hφ i).1.continuous.comp (continuous_apply j)).div_const _
  exact (((hψ.continuous_fderiv one_ne_zero).comp h₁).clm_apply continuous_const).measurable

theorem restSlope_bdd (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) :
    ∃ c, 0 ≤ c ∧ ∀ (n : ℕ) (i : Fin m) (W : State n), |restSlope ψ φ i W| ≤ c := by
  obtain ⟨M,hM,h⟩ := tests_bound hφ
  obtain ⟨A,hA,hA',_⟩ := coarse_step hψ M
  refine ⟨A,hA,fun n i W => ?_⟩
  refine ((fderiv ℝ ψ (restMeans φ W)).le_opNorm _).trans ?_
  calc _ ≤ A * 1 := mul_le_mul (hA' _ (rest_ball hM h W)) (unit_norm i) (norm_nonneg _) hA
    _ = A := mul_one A

/-- For many particles the change is linear in the jumps, with slopes that the collision does not change. -/
theorem shift_rest (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, (∀ q : Collision × State n,
      |shift ψ φ q - ∑ i, jump (φ i) q.1 * restSlope ψ φ i q.2| ≤ e * ‖leaps φ q.1‖) ∧
      ∀ (x : Pair × State n) (i : Fin m), |slope ψ φ i (cloud (join x.1 x.2)) - restSlope ψ φ i x.2| ≤ e := by
  obtain ⟨M,hM,h⟩ := tests_bound hφ
  obtain ⟨δ,hδ,hf⟩ := fine_step hψ M (show 0 < e/2 by positivity)
  have hc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  obtain ⟨δ',hδ',hu⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_closedBall
    (0 : Fin m → ℝ) M).uniformContinuousOn_of_continuous hc.continuousOn) (e/2) (by positivity)
  have hlim : Tendsto (fun n : ℕ => (((n+2 : ℕ) : ℝ))⁻¹ * (4*M)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n : ℕ => (((n+2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 2)
    simpa using h₁.mul_const (4*M)
  filter_upwards [hlim.eventually (gt_mem_nhds hδ),hlim.eventually (gt_mem_nhds hδ')] with n hn hn'
  have hN := number_pos n
  have hclose (x : Pair × State n) :
      ‖fderiv ℝ ψ (means φ (cloud (join x.1 x.2))) - fderiv ℝ ψ (restMeans φ x.2)‖ ≤ e/2 := by
    have h₁ := hu _ (means_ball hM h (cloud (join x.1 x.2))) _ (rest_ball hM h x.2) (by
      rw [dist_eq_norm]
      refine (rest_near hM h x).trans_lt (lt_of_le_of_lt ?_ hn')
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hN).le)
    rw [dist_eq_norm] at h₁
    exact h₁.le
  refine ⟨fun q => ?_,fun x i => ?_⟩
  · have hstep := means_step (φ := φ) q
    have hnorm : ‖means φ (cloud (join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2)) - means φ (cloud (join q.1.1 q.2))‖ =
        (((n+2 : ℕ) : ℝ))⁻¹ * ‖leaps φ q.1‖ := by
      rw [hstep,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hN.le)]
    have h₁ := hf _ (means_ball hM h (cloud (join q.1.1 q.2))) _
      (means_ball hM h (cloud (join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2))) (by
        rw [hnorm]
        exact (mul_le_mul_of_nonneg_left (leaps_bound hM h _) (inv_nonneg.mpr hN.le)).trans_lt hn)
    rw [hnorm,hstep,map_smul] at h₁
    have h₂ : |shift ψ φ q - fderiv ℝ ψ (means φ (cloud (join q.1.1 q.2))) (leaps φ q.1)| ≤ e/2 * ‖leaps φ q.1‖ := by
      have hx : shift ψ φ q - fderiv ℝ ψ (means φ (cloud (join q.1.1 q.2))) (leaps φ q.1) =
          ((n+2 : ℕ) : ℝ) * (ψ (means φ (cloud (join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2))) -
            ψ (means φ (cloud (join q.1.1 q.2))) - (((n+2 : ℕ) : ℝ))⁻¹ •
              fderiv ℝ ψ (means φ (cloud (join q.1.1 q.2))) (leaps φ q.1)) := by
        rw [mul_sub,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hN.ne',one_mul]
        rfl
      rw [hx,abs_mul,abs_of_pos hN]
      refine (mul_le_mul_of_nonneg_left h₁ hN.le).trans (le_of_eq ?_)
      field_simp
    have h₃ : |fderiv ℝ ψ (means φ (cloud (join q.1.1 q.2))) (leaps φ q.1) -
        fderiv ℝ ψ (restMeans φ q.2) (leaps φ q.1)| ≤ e/2 * ‖leaps φ q.1‖ := by
      exact (ContinuousLinearMap.le_opNorm (fderiv ℝ ψ (means φ (cloud (join q.1.1 q.2))) -
        fderiv ℝ ψ (restMeans φ q.2)) (leaps φ q.1)).trans
        (mul_le_mul_of_nonneg_right (hclose (q.1.1,q.2)) (norm_nonneg _))
    have h₄ : (∑ i, jump (φ i) q.1 * restSlope ψ φ i q.2) = fderiv ℝ ψ (restMeans φ q.2) (leaps φ q.1) :=
      (restSlope_sum q.2 (leaps φ q.1)).symm
    rw [h₄]
    have h₅ := abs_add_le (shift ψ φ q - fderiv ℝ ψ (means φ (cloud (join q.1.1 q.2))) (leaps φ q.1))
      (fderiv ℝ ψ (means φ (cloud (join q.1.1 q.2))) (leaps φ q.1) -
        fderiv ℝ ψ (restMeans φ q.2) (leaps φ q.1))
    rw [sub_add_sub_cancel] at h₅
    linarith
  · refine (ContinuousLinearMap.le_opNorm (fderiv ℝ ψ (means φ (cloud (join x.1 x.2))) -
      fderiv ℝ ψ (restMeans φ x.2)) (fun j => if i = j then 1 else 0)).trans ?_
    have := mul_le_mul (hclose x) (unit_norm i) (norm_nonneg _) (by positivity : (0:ℝ) ≤ e/2)
    linarith

/-- The part of the kernel with one cut test. -/
def wave (γ : ℝ) (b : ℝ → ℝ) (X : Pair → ℝ) (f : Density) (z : Collision) : ℝ :=
  b (impact z) * (‖z.1.2‖ ^ γ * X z.1 * jump f z)

theorem wave_facts {f : Density} (hf : IsTest f) (γ : ℝ) (hb : Measurable b) (h0 : ∀ θ, 0 ≤ b θ)
    (hc : ∃ C, ∀ θ, b θ ≤ C) (h₁ : ContDiff ℝ ∞ X) (h₂ : HasCompactSupport X) (h₃ : tsupport X ⊆ offAxis)
    (h₄ : ∀ c k l : Vel, ‖l‖ = ‖k‖ → X (c,l) = X (c,k)) :
    Measurable (wave γ b X f) ∧ (∃ A, 0 ≤ A ∧ ∀ z, |wave γ b X f z| ≤ A) ∧
      ∀ z, wave γ b X f (reverseCollision z) = -wave γ b X f z := by
  obtain ⟨C,hC⟩ := hc
  have hs := Graze.off_smooth h₁ h₃ γ
  obtain ⟨E,hE⟩ := cc_bound hs.continuous h₂.mul_left
  obtain ⟨A,hA⟩ := test_bound hf
  have hC0 : 0 ≤ C := (h0 0).trans (hC 0)
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE 0)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  refine ⟨(hb.comp impact_meas).mul ((hs.continuous.measurable.comp measurable_fst).mul
    (Transport.jump_meas hf)),⟨C*(E*(4*A)),by positivity,fun z => ?_⟩,fun z => ?_⟩
  · rw [wave,abs_mul,abs_of_nonneg (h0 _),abs_mul]
    exact mul_le_mul (hC _) (mul_le_mul (hE z.1) (jump_bound hA z) (abs_nonneg _) hE0)
      (by positivity) hC0
  · have e₁ : ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ := norm_direction_scaled _ _
    have e₂ : X (reverseCollision z).1 = X z.1 := h₄ z.1.1 z.1.2 _ (norm_direction_scaled _ _)
    rw [wave,wave,e₁,e₂,reverse_angle,reverse_jump]
    ring

/-- The cut part, with the exchange undone. -/
theorem wave_exchange (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) {T : Collision → ℝ} (hT : Measurable T)
    {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ z, |T z| ≤ A) (hr : ∀ z, T (reverseCollision z) = -T z) (i : Fin m)
    {Q : Law (n+2)} (hQ : SymmetricProb Q) :
    Integrable (fun q : Collision × State n => T q.1 * restSlope ψ φ i q.2 * (before Q q - after Q q)) (fullLaw n) ∧
    (∫ q, T q.1 * restSlope ψ φ i q.2 * (before Q q - after Q q) ∂fullLaw n) =
      2 * ∫ x : Pair × State n, restSlope ψ φ i x.2 * (∫ σ, T (x.1,σ) ∂sphereLaw) * Q (join x.1 x.2)
        ∂(volume : Measure Pair).prod volume := by
  obtain ⟨c,hc0,hc⟩ := restSlope_bdd hψ hφ
  have hs := restSlope_meas (n := n) hψ hφ i
  have hfm : Measurable (fun q : Collision × State n => T q.1 * restSlope ψ φ i q.2) :=
    (hT.comp measurable_fst).mul (hs.comp measurable_snd)
  have hfb (q : Collision × State n) : ‖T q.1 * restSlope ψ φ i q.2‖ ≤ A*c := by
    rw [norm_mul]
    exact mul_le_mul (hA _) (hc _ _ _) (abs_nonneg _) hA0
  have i₁ : Integrable (fun q : Collision × State n => T q.1 * restSlope ψ φ i q.2 * before Q q) (fullLaw n) :=
    (before_int hQ).1.bdd_mul (c := A*c) hfm.aestronglyMeasurable (ae_of_all _ hfb)
  have i₂ : Integrable (fun q : Collision × State n => T q.1 * restSlope ψ φ i q.2 * after Q q) (fullLaw n) :=
    (after_int hQ).bdd_mul (c := A*c) hfm.aestronglyMeasurable (ae_of_all _ hfb)
  have e₂ : (∫ q : Collision × State n, T q.1 * restSlope ψ φ i q.2 * after Q q ∂fullLaw n) =
      -∫ q : Collision × State n, T q.1 * restSlope ψ φ i q.2 * before Q q ∂fullLaw n := by
    have := integral_map (μ := fullLaw n) exchange_preserving.measurable.aemeasurable
      (f := fun q : Collision × State n => T q.1 * restSlope ψ φ i q.2 * after Q q)
      (hfm.mul (hQ.1.comp coord_after)).aestronglyMeasurable
    rw [exchange_preserving.map_eq] at this
    rw [this,← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [after_reverse Q] with q h₁
    rw [hr,h₁]
    ring
  have e₁ : (∫ q : Collision × State n, T q.1 * restSlope ψ φ i q.2 * before Q q ∂fullLaw n) =
      ∫ x : Pair × State n, restSlope ψ φ i x.2 * (∫ σ, T (x.1,σ) ∂sphereLaw) * Q (join x.1 x.2)
        ∂(volume : Measure Pair).prod volume := by
    have hi : Integrable (fun x : Pair × State n => restSlope ψ φ i x.2 * Q (join x.1 x.2))
        ((volume : Measure Pair).prod volume) :=
      (join_int hQ).bdd_mul (c := c) (hs.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun x => hc _ _ _)
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun q => ?_)) ((spread_real hT hA hi).trans
      (integral_congr_ae (ae_of_all _ fun x => ?_)))
    · simp only [before]
      ring
    · dsimp only
      ring
  refine ⟨(i₁.sub i₂).congr (ae_of_all _ fun q => ?_),?_⟩
  · simp only [Pi.sub_apply]
    ring
  · have := integral_sub i₁ i₂
    rw [e₂,e₁] at this
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun q => ?_)) (this.trans (by ring))
    dsimp only
    ring

/-- The first order term of the current in the grazing limit. -/
def grazeLead (γ : ℝ) (β : ℕ → ℝ → ℝ) (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density) (X : Pair → ℝ) (k : ℕ)
    (Q : Law (n+2)) : ℝ :=
  (∑ i, ∫ x : Pair × State n, slope ψ φ i (cloud (join x.1 x.2)) * Graze.cutMean γ β (φ i) X k x.1 *
    Q (join x.1 x.2) ∂(volume : Measure Pair).prod volume)/2

theorem wave_mean (γ : ℝ) (β : ℕ → ℝ → ℝ) (X : Pair → ℝ) (f : Density) (k : ℕ) (p : Pair) :
    (∫ σ, wave γ (β k) X f (p,σ) ∂sphereLaw) = Graze.cutMean γ β f X k p := by
  rw [Graze.cutMean,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [wave]
  change β k (angle p.2 σ) * _ = _
  ring

/-- The slopes at the averages and at the averages without the first pair give almost the same. -/
theorem lead_rest (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) {G : Fin m → Pair → ℝ}
    (hG : ∀ i, Measurable (G i)) {A : ℝ} (hA : ∀ i p, |G i p| ≤ A) {Q : Law (n+2)} (hQ : SymmetricProb Q) {e : ℝ}
    (he : ∀ (x : Pair × State n) (i : Fin m), |slope ψ φ i (cloud (join x.1 x.2)) - restSlope ψ φ i x.2| ≤ e) :
    |(∑ i, ∫ x : Pair × State n, restSlope ψ φ i x.2 * G i x.1 * Q (join x.1 x.2)
        ∂(volume : Measure Pair).prod volume) -
      ∑ i, ∫ x : Pair × State n, slope ψ φ i (cloud (join x.1 x.2)) * G i x.1 * Q (join x.1 x.2)
        ∂(volume : Measure Pair).prod volume| ≤ m * (e*A) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have key (i : Fin m) : |(∫ x : Pair × State n, restSlope ψ φ i x.2 * G i x.1 * Q (join x.1 x.2)
        ∂(volume : Measure Pair).prod volume) -
      ∫ x : Pair × State n, slope ψ φ i (cloud (join x.1 x.2)) * G i x.1 * Q (join x.1 x.2)
        ∂(volume : Measure Pair).prod volume| ≤ e*A := by
    obtain ⟨c,_,hc⟩ := restSlope_bdd hψ hφ
    obtain ⟨c',hc'⟩ := slope_bdd hψ hφ i
    have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA i 0)
    have hj := join_int hQ
    have hs : Measurable (fun x : Pair × State n => slope ψ φ i (cloud (join x.1 x.2))) :=
      ((slope_cont hψ hφ i).measurable.comp cloud_meas).comp join_meas
    have i₁ : Integrable (fun x : Pair × State n => restSlope ψ φ i x.2 * G i x.1 * Q (join x.1 x.2))
        ((volume : Measure Pair).prod volume) :=
      hj.bdd_mul (c := c*A) (((restSlope_meas hψ hφ i).comp measurable_snd).mul
        ((hG i).comp measurable_fst)).aestronglyMeasurable (ae_of_all _ fun x => by
          rw [norm_mul]
          exact mul_le_mul (hc _ _ _) (hA _ _) (abs_nonneg _) ((abs_nonneg _).trans (hc _ i x.2)))
    have i₂ : Integrable (fun x : Pair × State n => slope ψ φ i (cloud (join x.1 x.2)) * G i x.1 * Q (join x.1 x.2))
        ((volume : Measure Pair).prod volume) :=
      hj.bdd_mul (c := c'*A) (hs.mul ((hG i).comp measurable_fst)).aestronglyMeasurable (ae_of_all _ fun x => by
          rw [norm_mul]
          exact mul_le_mul (hc' _) (hA _ _) (abs_nonneg _) ((abs_nonneg _).trans (hc' (cloud (join x.1 x.2)))))
    rw [← integral_sub i₁ i₂]
    have := norm_integral_le_of_norm_le (f := fun x : Pair × State n => restSlope ψ φ i x.2 * G i x.1 *
      Q (join x.1 x.2) - slope ψ φ i (cloud (join x.1 x.2)) * G i x.1 * Q (join x.1 x.2))
      (hj.const_mul (e*A)) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_eq_abs,integral_const_mul] at this
      have h₁ : (∫ x : Pair × State n, Q (join x.1 x.2) ∂(volume : Measure Pair).prod volume) = 1 := by
        have h₂ := integral_map (μ := (volume : Measure Pair).prod (volume : Measure (State n)))
          join_preserving.measurable.aemeasurable (f := Q) hQ.1.aestronglyMeasurable
        rw [join_preserving.map_eq] at h₂
        exact h₂.symm.trans hQ.2.2.2.1
      rwa [h₁,mul_one] at this
    · have h0 : 0 ≤ Q (join x.1 x.2) := hQ.2.1 _
      have hx : restSlope ψ φ i x.2 * G i x.1 * Q (join x.1 x.2) - slope ψ φ i (cloud (join x.1 x.2)) *
          G i x.1 * Q (join x.1 x.2) = (restSlope ψ φ i x.2 - slope ψ φ i (cloud (join x.1 x.2))) *
          G i x.1 * Q (join x.1 x.2) := by ring
      rw [hx,Real.norm_eq_abs,abs_mul,abs_of_nonneg h0,abs_mul,abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (he x i) (hA _ _) (abs_nonneg _)
        ((abs_nonneg _).trans (he x i))) h0
  refine (Finset.sum_le_sum fun i _ => key i).trans (le_of_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end Kinetic.Kac
end
