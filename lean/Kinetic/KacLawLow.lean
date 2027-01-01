module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacLawCut

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
open Weak

variable {n m : ℕ} {γ θ C : ℝ} {b : ℝ → ℝ} {u : Vel} {φ : Fin m → Density} {ψ : (Fin m → ℝ) → ℝ} {r : ℝ≥0∞}

/-- The partial derivatives at the averages. -/
def slope (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density) (i : Fin m) (μ : Cloud) : ℝ :=
  fderiv ℝ ψ (means φ μ) (fun j => if i = j then 1 else 0)

theorem slope_sum (μ : Cloud) (v : Fin m → ℝ) :
    fderiv ℝ ψ (means φ μ) v = ∑ i, v i * slope ψ φ i μ := by
  have := LinearMap.pi_apply_eq_sum_univ (fderiv ℝ ψ (means φ μ)).toLinearMap v
  exact this

theorem slope_cont (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) (i : Fin m) : Continuous (slope ψ φ i) :=
  ((hψ.continuous_fderiv one_ne_zero).comp (means_cont hφ)).clm_apply continuous_const

theorem slope_bdd (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) (i : Fin m) :
    ∃ c, ∀ μ, |slope ψ φ i μ| ≤ c := by
  obtain ⟨M,hM,h⟩ := tests_bound hφ
  obtain ⟨A,_,hA,_⟩ := coarse_step hψ M
  refine ⟨A * ‖(fun j => if i = j then (1:ℝ) else 0)‖,fun μ => ?_⟩
  exact ((fderiv ℝ ψ (means φ μ)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hA _ (means_ball hM h μ)) (norm_nonneg _))

theorem before_int {Q : Law (n+2)} (hQ : SymmetricProb Q) :
    Integrable (before Q) (fullLaw n) ∧ (∫ q, before Q q ∂fullLaw n) = 1 := by
  have hm : Measurable (before Q) := hQ.1.comp coord_meas
  have h0 : ∀ q, 0 ≤ before Q q := fun q => hQ.2.1 _
  have h : (∫⁻ q, ENNReal.ofReal (before Q q) ∂fullLaw n) = 1 := by
    refine (before_lintegral (F := fun V => ENNReal.ofReal (Q V)) hQ.1.ennreal_ofReal).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hQ.2.2.1 (ae_of_all _ hQ.2.1),hQ.2.2.2.1,ENNReal.ofReal_one]
  constructor
  · refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0),h]
    exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm.aestronglyMeasurable,h,ENNReal.toReal_one]

theorem after_int {Q : Law (n+2)} (hQ : SymmetricProb Q) : Integrable (after Q) (fullLaw n) := by
  have h := exchange_preserving.integrable_comp_of_integrable (before_int hQ).1
  exact h.congr (ae_of_all _ fun q => before_reverse Q q)

/-- The rate of the calm collisions. -/
def soft (γ : ℝ) (b : ℝ → ℝ) (M : ℕ) (z : Collision) : ℝ :=
  (lull γ b M).indicator (fun _ => 1) z * rateAt (power γ b) z

theorem soft_meas (γ : ℝ) (hb : Measurable b) (M : ℕ) : Measurable (soft γ b M) :=
  (measurable_const.indicator (lull_meas hb M)).mul (rate_meas hb)

theorem soft_reverse (M : ℕ) (z : Collision) : soft γ b M (reverseCollision z) = soft γ b M z := by
  have h₁ : (lull γ b M).indicator (fun _ => (1:ℝ)) (reverseCollision z) =
      (lull γ b M).indicator (fun _ => (1:ℝ)) z := by
    by_cases hz : z ∈ lull γ b M
    · rw [indicator_of_mem hz,indicator_of_mem ((calm_reverse M z).mpr hz)]
    · rw [indicator_of_notMem hz,indicator_of_notMem (fun h' => hz ((calm_reverse M z).mp h'))]
  have er (p) : rateAt (power γ b) p = ‖p.1.2‖^γ * max 0 (b (impact p)) := rfl
  have hn : ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ := norm_direction_scaled _ _
  rw [soft,soft,h₁,er,er,hn,reverse_angle]

theorem shift_all (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) :
    ∃ A, 0 ≤ A ∧ ∀ (n : ℕ) (q : Collision × State n), |shift ψ φ q| ≤ A := by
  obtain ⟨M,hM,h⟩ := tests_bound hφ
  obtain ⟨A,hA,_,hA'⟩ := coarse_step hψ M
  exact ⟨A*(4*M),by positivity,fun n q => (shift_bound hM h hA' q).trans
    (mul_le_mul_of_nonneg_left (leaps_bound hM h _) hA)⟩

theorem product_int (γ : ℝ) (hb : Measurable b) (M : ℕ) {J F : Collision × State n → ℝ} (hJ : Measurable J)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ q, |J q| ≤ A) (hF : Integrable F (fullLaw n)) :
    Integrable (fun q => soft γ b M q.1 * J q * F q) (fullLaw n) := by
  refine hF.bdd_mul (c := (M:ℝ)^2 * A) (((soft_meas γ hb M).comp measurable_fst).mul hJ).aestronglyMeasurable
    (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  have := calm_rate (γ := γ) (b := b) M q.1
  exact mul_le_mul (by rw [soft,abs_of_nonneg this.1]; exact this.2) (h q) (abs_nonneg _) (by positivity)

/-- For the calm collisions the exchange can be undone. -/
theorem current_calm (γ : ℝ) (hb : Measurable b) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) (hr : r ≠ ⊤)
    {M : ℕ} (hM : (M:ℝ) ≤ r.toReal) {Q : Law (n+2)} (hQ : SymmetricProb Q) :
    current (cutoff γ b r) ψ φ (lull γ b M) Q =
      (∫ q, soft γ b M q.1 * shift ψ φ q * before Q q ∂fullLaw n)/2 := by
  obtain ⟨A,hA,h⟩ := shift_all hψ hφ
  have hs := shift_meas (n := n) hψ hφ
  have h₁ := product_int γ hb M hs hA (h n) (before_int hQ).1
  have h₂ := product_int γ hb M hs hA (h n) (after_int hQ)
  have e₁ : (∫ q, (lull γ b M).indicator (fun _ => 1) q.1 *
      (rateAt (cutoff γ b r) q.1 * (before Q q - after Q q) * shift ψ φ q) ∂fullLaw n) =
      (∫ q, soft γ b M q.1 * shift ψ φ q * before Q q ∂fullLaw n) -
        ∫ q, soft γ b M q.1 * shift ψ φ q * after Q q ∂fullLaw n := by
    rw [← integral_sub h₁ h₂]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    dsimp only
    by_cases hz : q.1 ∈ lull γ b M
    · rw [cut_calm hr hM hz,soft]
      ring
    · rw [soft,indicator_of_notMem hz]
      ring
  have e₂ : (∫ q, soft γ b M q.1 * shift ψ φ q * after Q q ∂fullLaw n) =
      -∫ q, soft γ b M q.1 * shift ψ φ q * before Q q ∂fullLaw n := by
    have hm : Measurable (fun q : Collision × State n => soft γ b M q.1 * shift ψ φ q * after Q q) :=
      (((soft_meas γ hb M).comp measurable_fst).mul hs).mul (hQ.1.comp coord_after)
    have := integral_map (μ := fullLaw n) exchange_preserving.measurable.aemeasurable
      (f := fun q => soft γ b M q.1 * shift ψ φ q * after Q q) hm.aestronglyMeasurable
    rw [exchange_preserving.map_eq] at this
    rw [this,← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [after_reverse Q,after_reverse (fun V => cyl ψ φ (cloud V))] with q h₁ h₂
    rw [soft_reverse,h₁,shift,h₂,before_reverse,shift]
    ring
  rw [current,e₁,e₂]
  ring

theorem current_calm_bound (γ : ℝ) (hb : Measurable b) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) (M : ℕ) :
    ∃ A, ∀ (n : ℕ) (r : ℝ≥0∞) (Q : Law (n+2)), r ≠ ⊤ → (M:ℝ) ≤ r.toReal → SymmetricProb Q →
      |current (cutoff γ b r) ψ φ (lull γ b M) Q| ≤ A := by
  obtain ⟨A,hA,h⟩ := shift_all hψ hφ
  refine ⟨(M:ℝ)^2*A/2,fun n r Q hr hM hQ => ?_⟩
  rw [current_calm γ hb hψ hφ hr hM hQ,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have hi := (before_int hQ).1.const_mul ((M:ℝ)^2*A)
  have := norm_integral_le_of_norm_le (f := fun q => soft γ b M q.1 * shift ψ φ q * before Q q) hi
    (ae_of_all _ fun q => ?_)
  · rw [Real.norm_eq_abs,integral_const_mul,(before_int hQ).2,mul_one] at this
    exact this
  · have h0 : 0 ≤ before Q q := hQ.2.1 _
    have h₁ := calm_rate (γ := γ) (b := b) M q.1
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg h0,abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by rw [soft,abs_of_nonneg h₁.1]; exact h₁.2)
      (h n q) (abs_nonneg _) (by positivity)) h0

/-- First the mean over the angles, for a bounded factor. -/
theorem spread_real {f : Collision → ℝ} (hf : Measurable f) {A : ℝ} (hA : ∀ z, |f z| ≤ A)
    {h : Pair × State n → ℝ} (hh : Integrable h ((volume : Measure Pair).prod volume)) :
    (∫ q, f q.1 * h (q.1.1,q.2) ∂fullLaw n) =
      ∫ x, (∫ σ, f (x.1,σ) ∂sphereLaw) * h x ∂(volume : Measure Pair).prod volume := by
  haveI := sphere_prob
  have hm : AEStronglyMeasurable (fun q : Collision × State n => f q.1 * h (q.1.1,q.2)) (fullLaw n) := by
    have h₁ : AEStronglyMeasurable (fun x : (Pair × State n) × Direction => f (x.1.1,x.2) * h x.1)
        (((volume : Measure Pair).prod volume).prod sphereLaw) :=
      (hf.comp (by fun_prop)).aestronglyMeasurable.mul (hh.comp_fst sphereLaw).aestronglyMeasurable
    let e : Collision × State n → (Pair × State n) × Direction := fun q => ((q.1.1,q.2),q.1.2)
    have he : MeasurePreserving e (fullLaw n) (((volume : Measure Pair).prod volume).prod sphereLaw) := by
      refine ⟨by fun_prop,?_⟩
      rw [← shuffle_preserving.map_eq,Measure.map_map (by fun_prop) shuffle_preserving.measurable]
      exact Measure.map_id
    exact h₁.comp_measurePreserving he
  have h₁ := integral_map (μ := ((volume : Measure Pair).prod (volume : Measure (State n))).prod sphereLaw)
    shuffle_preserving.measurable.aemeasurable (f := fun q : Collision × State n => f q.1 * h (q.1.1,q.2))
    (by rw [shuffle_preserving.map_eq]; exact hm)
  rw [shuffle_preserving.map_eq] at h₁
  rw [h₁]
  have hi : Integrable (fun x : (Pair × State n) × Direction => f (x.1.1,x.2) * h x.1)
      (((volume : Measure Pair).prod volume).prod sphereLaw) :=
    (hh.comp_fst sphereLaw).bdd_mul (c := A) (hf.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun x => hA _)
  refine (integral_prod _ hi).trans ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact integral_mul_const (h x) fun σ => f (x.1,σ)

theorem join_int {Q : Law (n+2)} (hQ : SymmetricProb Q) :
    Integrable (fun x : Pair × State n => Q (join x.1 x.2)) ((volume : Measure Pair).prod volume) :=
  join_preserving.integrable_comp_of_integrable hQ.2.2.1

/-- The first order term of the current. -/
def lead (γ : ℝ) (b : ℝ → ℝ) (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density) (M : ℕ) (Q : Law (n+2)) : ℝ :=
  (∑ i, ∫ x : Pair × State n, slope ψ φ i (cloud (join x.1 x.2)) * tone γ b M (φ i) x.1 * Q (join x.1 x.2)
    ∂(volume : Measure Pair).prod volume)/2

theorem lead_error (γ : ℝ) (hb : Measurable b) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) (hr : r ≠ ⊤)
    {M : ℕ} (hM : (M:ℝ) ≤ r.toReal) {Q : Law (n+2)} (hQ : SymmetricProb Q) {e : ℝ}
    (he : ∀ q : Collision × State n, |shift ψ φ q - ∑ i, jump (φ i) q.1 * slope ψ φ i (cloud (join q.1.1 q.2))| ≤ e) :
    |current (cutoff γ b r) ψ φ (lull γ b M) Q - lead γ b ψ φ M Q| ≤ (M:ℝ)^2 * e := by
  obtain ⟨A,hA,h⟩ := shift_all hψ hφ
  have hs := shift_meas (n := n) hψ hφ
  have he0 : 0 ≤ e := (abs_nonneg _).trans (he ((((0:Vel),(0:Vel)),unitDir 0),0))
  have hsl (i) : Measurable (fun q : Collision × State n => slope ψ φ i (cloud (join q.1.1 q.2))) :=
    ((slope_cont hψ hφ i).measurable.comp cloud_meas).comp coord_meas
  have hterm (i) : (∫ x : Pair × State n, slope ψ φ i (cloud (join x.1 x.2)) * tone γ b M (φ i) x.1 *
      Q (join x.1 x.2) ∂(volume : Measure Pair).prod volume) =
      ∫ q, quiet γ b M (φ i) q.1 * (slope ψ φ i (cloud (join q.1.1 q.2)) * before Q q) ∂fullLaw n := by
    obtain ⟨a,ha⟩ := test_bound (hφ i)
    obtain ⟨c,hc⟩ := slope_bdd hψ hφ i
    have hi : Integrable (fun x : Pair × State n => slope ψ φ i (cloud (join x.1 x.2)) * Q (join x.1 x.2))
        ((volume : Measure Pair).prod volume) :=
      (join_int hQ).bdd_mul (c := c)
        (((slope_cont hψ hφ i).measurable.comp cloud_meas).comp join_meas).aestronglyMeasurable
        (ae_of_all _ fun x => hc _)
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
      (spread_real (quiet_meas γ hb (hφ i) M) (quiet_bound γ b M ha) hi).symm
    dsimp only [tone]
    ring
  have hint (i) : Integrable (fun q => quiet γ b M (φ i) q.1 *
      (slope ψ φ i (cloud (join q.1.1 q.2)) * before Q q)) (fullLaw n) := by
    obtain ⟨a,ha⟩ := test_bound (hφ i)
    obtain ⟨c,hc⟩ := slope_bdd hψ hφ i
    exact ((before_int hQ).1.bdd_mul (c := c) (hsl i).aestronglyMeasurable (ae_of_all _ fun x => hc _)).bdd_mul
      (c := (M:ℝ)^2 * (4*a)) ((quiet_meas γ hb (hφ i) M).comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun q => quiet_bound γ b M ha _)
  have h₁ := product_int γ hb M hs hA (h n) (before_int hQ).1
  rw [current_calm γ hb hψ hφ hr hM hQ,lead]
  simp_rw [hterm]
  rw [← integral_finsetSum _ fun i _ => hint i,← sub_div,← integral_sub h₁ (integrable_finsetSum _ fun i _ => hint i),
    abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
  have hi := (before_int hQ).1.const_mul ((M:ℝ)^2*e)
  have := norm_integral_le_of_norm_le (f := fun q => soft γ b M q.1 * shift ψ φ q * before Q q -
    ∑ i, quiet γ b M (φ i) q.1 * (slope ψ φ i (cloud (join q.1.1 q.2)) * before Q q)) hi
    (ae_of_all _ fun q => ?_)
  · rw [Real.norm_eq_abs,integral_const_mul,(before_int hQ).2,mul_one] at this
    refine this.trans ?_
    have : 0 ≤ (M:ℝ)^2 * e := by positivity
    linarith
  · have h0 : 0 ≤ before Q q := hQ.2.1 _
    have h₂ := calm_rate (γ := γ) (b := b) M q.1
    have hx : soft γ b M q.1 * shift ψ φ q * before Q q -
        ∑ i, quiet γ b M (φ i) q.1 * (slope ψ φ i (cloud (join q.1.1 q.2)) * before Q q) =
        soft γ b M q.1 * (shift ψ φ q - ∑ i, jump (φ i) q.1 * slope ψ φ i (cloud (join q.1.1 q.2))) * before Q q := by
      rw [mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [quiet,soft]
      ring
    rw [hx,Real.norm_eq_abs,abs_mul,abs_of_nonneg h0,abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by rw [soft,abs_of_nonneg h₂.1]; exact h₂.2)
      (he q) (abs_nonneg _) (by positivity)) h0

/-- For many particles the scaled change is given by the first derivatives. -/
theorem shift_first (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ q : Collision × State n,
      |shift ψ φ q - ∑ i, jump (φ i) q.1 * slope ψ φ i (cloud (join q.1.1 q.2))| ≤ e := by
  obtain ⟨M,hM,h⟩ := tests_bound hφ
  obtain ⟨δ,hδ,hf⟩ := fine_step hψ M (show 0 < e/(4*M+1) by positivity)
  have hlim : Tendsto (fun n : ℕ => (((n+2 : ℕ) : ℝ))⁻¹ * (4*M)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n : ℕ => (((n+2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 2)
    simpa using h₁.mul_const (4*M)
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn q
  have hN := number_pos n
  have hstep := means_step (φ := φ) q
  have hnorm : ‖means φ (cloud (join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2)) - means φ (cloud (join q.1.1 q.2))‖ =
      (((n+2 : ℕ) : ℝ))⁻¹ * ‖leaps φ q.1‖ := by
    rw [hstep,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hN.le)]
  have hsmall : (((n+2 : ℕ) : ℝ))⁻¹ * ‖leaps φ q.1‖ ≤ (((n+2 : ℕ) : ℝ))⁻¹ * (4*M) :=
    mul_le_mul_of_nonneg_left (leaps_bound hM h _) (inv_nonneg.mpr hN.le)
  have h₁ := hf _ (means_ball hM h (cloud (join q.1.1 q.2))) _
    (means_ball hM h (cloud (join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2))) (by rw [hnorm]; exact hsmall.trans_lt hn)
  rw [hnorm,hstep,map_smul,slope_sum] at h₁
  have hx : shift ψ φ q - ∑ i, jump (φ i) q.1 * slope ψ φ i (cloud (join q.1.1 q.2)) =
      ((n+2 : ℕ) : ℝ) * (ψ (means φ (cloud (join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2))) -
        ψ (means φ (cloud (join q.1.1 q.2))) - (((n+2 : ℕ) : ℝ))⁻¹ • ∑ i, leaps φ q.1 i *
          slope ψ φ i (cloud (join q.1.1 q.2))) := by
    rw [mul_sub,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hN.ne',one_mul]
    rfl
  rw [hx,abs_mul,abs_of_pos hN]
  refine (mul_le_mul_of_nonneg_left h₁ hN.le).trans ?_
  have h₂ : ((n+2 : ℕ) : ℝ) * (e/(4*M+1) * ((((n+2 : ℕ) : ℝ))⁻¹ * ‖leaps φ q.1‖)) = e/(4*M+1) * ‖leaps φ q.1‖ := by
    field_simp
  rw [h₂,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have := leaps_bound hM h q.1
  nlinarith

theorem pairMean_bound {G : Pair → ℝ} {A : ℝ} (hG : ∀ p, |G p| ≤ A) (μ : Cloud) : |pairMean G μ| ≤ A := by
  have := norm_integral_le_of_norm_le_const (μ := (μ : Measure Vel).prod (μ : Measure Vel))
    (f := fun x : Vel × Vel => G ((1/2:ℝ) • (x.1 + x.2), x.1 - x.2)) (C := A)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hG _)
  rw [Real.norm_eq_abs] at this
  simpa [pairMean] using this

/-- The limit of the current through the calm collisions. -/
theorem calm_limit (hb : Measurable b) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) (hθ : 0 < θ)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {r : ℕ → ℝ≥0∞} (hr : ∀ k, r k ≠ ⊤) {M : ℕ}
    (hM : ∀ᶠ k in atTop, (M:ℝ) ≤ (r k).toReal) {Q : ∀ k, Law (n k + 2)} (hs : ∀ k, SymmetricProb (Q k))
    (hrel : ∀ k, relativeN (Q k) (maxwellian 1 u θ) ≤ ENNReal.ofReal C) {R : ProbabilityMeasure Cloud}
    (h : Tendsto (fun k => cloudLaw (Q k)) atTop (𝓝 R)) :
    Tendsto (fun k => current (cutoff γ b (r k)) ψ φ (lull γ b M) (Q k)) atTop
      (𝓝 (∫ μ, fderiv ℝ ψ (means φ μ) (fun i => slow γ b M (φ i) μ) ∂(R : Measure Cloud))) := by
  have hlead : Tendsto (fun k => lead γ b ψ φ M (Q k)) atTop
      (𝓝 (∫ μ, fderiv ℝ ψ (means φ μ) (fun i => slow γ b M (φ i) μ) ∂(R : Measure Cloud))) := by
    have he : (∫ μ, fderiv ℝ ψ (means φ μ) (fun i => slow γ b M (φ i) μ) ∂(R : Measure Cloud)) =
        (∑ i, ∫ μ, slope ψ φ i μ * pairMean (tone γ b M (φ i)) μ ∂(R : Measure Cloud))/2 := by
      simp_rw [slope_sum]
      rw [integral_finsetSum _ fun i _ => ?_,Finset.sum_div]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← integral_div]
        refine integral_congr_ae (ae_of_all _ fun μ => ?_)
        dsimp only [slow]
        ring
      · obtain ⟨a,ha⟩ := test_bound (hφ i)
        obtain ⟨c,hc⟩ := slope_bdd hψ hφ i
        refine Integrable.of_bound (((slow_meas γ hb (hφ i) M).mul
          (slope_cont hψ hφ i).measurable).aestronglyMeasurable) (((M:ℝ)^2*(4*a))/2 * c) (ae_of_all _ fun μ => ?_)
        rw [Real.norm_eq_abs,abs_mul,slow,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
        have h₁ := pairMean_bound (tone_bound γ b M ha) μ
        exact mul_le_mul (div_le_div_of_nonneg_right h₁ (by norm_num)) (hc μ) (abs_nonneg _)
          (div_nonneg ((abs_nonneg _).trans h₁) (by norm_num))
    rw [he]
    refine Tendsto.div_const (tendsto_finsetSum _ fun i _ => ?_) 2
    obtain ⟨a,ha⟩ := test_bound (hφ i)
    exact pair_limit hθ hn hs hrel h (slope_cont hψ hφ i) (slope_bdd hψ hφ i) (tone_meas γ hb (hφ i) M)
      ⟨_,tone_bound γ b M ha⟩
  have hdiff : Tendsto (fun k => current (cutoff γ b (r k)) ψ φ (lull γ b M) (Q k) - lead γ b ψ φ M (Q k))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have he : 0 < ε/((M:ℝ)^2+1) := by positivity
    filter_upwards [hM,hn.eventually (shift_first hψ hφ he)] with k h₁ h₂
    rw [Real.dist_eq,sub_zero]
    refine (lead_error γ hb hψ hφ (hr k) h₁ (hs k) h₂).trans_lt ?_
    rw [mul_div_assoc',div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg (M:ℝ)]
  have := hdiff.add hlead
  simpa using this

end Kinetic.Kac
end
