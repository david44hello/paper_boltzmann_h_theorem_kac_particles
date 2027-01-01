module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutLawsSway
public import Kinetic.NoCutLawsSide
public import Kinetic.KacChaosAlong

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Kac Kinetic.Weak
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut

variable {γ E : ℝ} {n : ℕ → ℕ} {f₀ : Density} {R : ProbabilityMeasure Cloud}

theorem spill_law {n : ℕ} {Q : Law (n+2)} (hQ : SymmetricProb Q) (E : ℝ) :
    lawOf Q (calmSet n E)ᶜ = ENNReal.ofReal (spill E Q) := by
  rw [spill,ofReal_integral_eq_lintegral_ofReal (spill_int hQ E)
    (ae_of_all _ fun V => mul_nonneg (hQ.2.1 V) (sub_nonneg.mpr (gate_le E V))),lawOf,
    withDensity_apply _ (calm_meas n E).compl,← lintegral_indicator (calm_meas n E).compl]
  refine lintegral_congr fun V => ?_
  unfold gate
  by_cases h : V ∈ calmSet n E
  · rw [indicator_of_notMem (show V ∉ (calmSet n E)ᶜ from fun h' => h' h),indicator_of_mem h]
    simp
  · rw [indicator_of_mem (show V ∈ (calmSet n E)ᶜ from h),indicator_of_notMem h]
    simp

theorem cloud_lintegral {n : ℕ} (F : Vel → ℝ≥0∞) (V : State (n+2)) :
    (∫⁻ v, F v ∂((cloud V : Cloud) : Measure Vel)) = ((n+2 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i, F (V i) := by
  change ∫⁻ v, F v ∂empirical V = _
  unfold empirical
  rw [lintegral_smul_measure,lintegral_finsetSum_measure]
  simp only [lintegral_dirac,smul_eq_mul]

/-- The mean over the particles and one particle. -/
theorem calm_cloud {n : ℕ} {Q : Law (n+2)} (hQ : SymmetricProb Q) (E : ℝ) {F : Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ V in calmSet n E, (∫⁻ v, F v ∂((cloud V : Cloud) : Measure Vel)) ∂lawOf Q) =
      ∫⁻ V in calmSet n E, F (V 0) ∂lawOf Q := by
  have hN : ((n+2 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  simp_rw [cloud_lintegral]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hN),lintegral_finsetSum (f := fun i (V : State (n+2)) => F (V i)) _
    fun i _ => hF.comp (measurable_pi_apply i),Finset.sum_congr rfl fun i _ => laws_calm_one hQ E i hF]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,ENNReal.inv_mul_cancel hN (ENNReal.natCast_ne_top _),one_mul]

theorem avg_lintegral {h : Density} (hc : Continuous h) (h0 : ∀ v, 0 ≤ h v) {a : ℝ} (ha : ∀ v, |h v| ≤ a) (μ : Cloud) :
    ENNReal.ofReal (Kac.avg h μ) = ∫⁻ v, ENNReal.ofReal (h v) ∂(μ : Measure Vel) :=
  ofReal_integral_eq_lintegral_ofReal (test_int hc ha μ) (ae_of_all _ h0)

/-- The mean value of a bounded test and its value on the restricted set. -/
theorem mean_split {n : ℕ} {Q : Law (n+2)} (hQ : SymmetricProb Q) (E : ℝ) {h : Density} (hc : Continuous h) (h0 : ∀ v, 0 ≤ h v)
    {a : ℝ} (ha : ∀ v, |h v| ≤ a) :
    (∫⁻ V in calmSet n E, ENNReal.ofReal (h (V 0)) ∂lawOf Q) ≤ ENNReal.ofReal (∫ V, Q V * Kac.avg h (cloud V)) ∧
    ENNReal.ofReal (∫ V, Q V * Kac.avg h (cloud V)) ≤
      (∫⁻ V in calmSet n E, ENNReal.ofReal (h (V 0)) ∂lawOf Q) + ENNReal.ofReal a * ENNReal.ofReal (spill E Q) := by
  haveI := lawOf_prob hQ
  have hm : Measurable (fun V : State (n+2) => Kac.avg h (cloud V)) := (avg_continuous hc ha).measurable.comp cloud_meas
  have hp (V : State (n+2)) : 0 ≤ Kac.avg h (cloud V) := integral_nonneg h0
  have hb (V : State (n+2)) : |Kac.avg h (cloud V)| ≤ a := avg_abs ha _
  have h₁ : ENNReal.ofReal (∫ V, Q V * Kac.avg h (cloud V)) = ∫⁻ V, ENNReal.ofReal (Kac.avg h (cloud V)) ∂lawOf Q := by
    rw [← lawOf_integral hQ.1 hQ.2.1,ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_bound hm.aestronglyMeasurable a (ae_of_all _ hb)) (ae_of_all _ hp)]
  have h₂ : (∫⁻ V in calmSet n E, ENNReal.ofReal (Kac.avg h (cloud V)) ∂lawOf Q) = ∫⁻ V in calmSet n E, ENNReal.ofReal (h (V 0)) ∂lawOf Q := by
    rw [← calm_cloud hQ E hc.measurable.ennreal_ofReal]
    exact lintegral_congr fun V => avg_lintegral hc h0 ha _
  rw [h₁,← h₂]
  refine ⟨setLIntegral_le_lintegral _ _,?_⟩
  rw [← lintegral_add_compl _ (calm_meas n E)]
  refine add_le_add le_rfl ?_
  rw [← spill_law hQ E,← setLIntegral_const]
  exact lintegral_mono fun V => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hb V))

/-! ### The moments of the limit laws -/

/-- A power of the velocity, cut at a level. -/
def laws_cap (p : ℝ) (N : ℕ) (v : Vel) : ℝ := min (‖v‖^p) N

theorem laws_cap_cont {p : ℝ} (hp : 0 ≤ p) (N : ℕ) : Continuous (laws_cap p N) :=
  (continuous_norm.rpow_const fun _ => Or.inr hp).min continuous_const
theorem laws_cap_nn (p : ℝ) (N : ℕ) (v : Vel) : 0 ≤ laws_cap p N v := le_min (Real.rpow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg N)
theorem laws_cap_bdd (p : ℝ) (N : ℕ) (v : Vel) : |laws_cap p N v| ≤ N := by
  rw [abs_of_nonneg (laws_cap_nn p N v)]
  exact min_le_right _ _

theorem gauge_sup {p : ℝ} (hp : 0 ≤ p) (μ : Cloud) : gauge p μ = ⨆ N : ℕ, ENNReal.ofReal (Kac.avg (laws_cap p N) μ) := by
  simp_rw [avg_lintegral (laws_cap_cont hp _) (laws_cap_nn p _) (laws_cap_bdd p _)]
  rw [← lintegral_iSup (fun N => (laws_cap_cont hp N).measurable.ennreal_ofReal)
    (fun N M hNM v => ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hNM)))]
  refine lintegral_congr fun v => le_antisymm ?_ (iSup_le fun N => ENNReal.ofReal_le_ofReal (min_le_left _ _))
  obtain ⟨N,hN⟩ := exists_nat_ge (‖v‖^p)
  exact le_iSup_of_le N (by rw [laws_cap,min_eq_left hN])

variable {Q : ∀ k, Law (n k + 2)}

theorem gain_limit {p : ℝ} (hp : 0 ≤ p) (hs : ∀ k, SymmetricProb (Q k)) (hR : Tendsto (fun k => cloudLaw (Q k)) atTop (𝓝 R))
    (hsp : Tendsto (fun k => spill E (Q k)) atTop (𝓝 0)) {B : ℝ≥0∞}
    (hB : ∀ᶠ k in atTop, (∫⁻ V in calmSet (n k) E, ENNReal.ofReal (‖V 0‖^p) ∂lawOf (Q k)) ≤ B) :
    (∫⁻ μ, gauge p μ ∂(R : Measure Cloud)) ≤ B := by
  have hc (N : ℕ) := avg_continuous (laws_cap_cont hp N) (laws_cap_bdd p N)
  simp_rw [gauge_sup hp]
  rw [lintegral_iSup (fun N => (hc N).measurable.ennreal_ofReal) (fun N M hNM μ => by
    refine ENNReal.ofReal_le_ofReal (integral_mono (test_int (laws_cap_cont hp N) (laws_cap_bdd p N) μ) (test_int (laws_cap_cont hp M) (laws_cap_bdd p M) μ) fun v => ?_)
    exact min_le_min_left _ (by exact_mod_cast hNM))]
  refine iSup_le fun N => ?_
  have hb (μ : Cloud) : |Kac.avg (laws_cap p N) μ| ≤ N := avg_abs (laws_cap_bdd p N) μ
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound (hc N).measurable.aestronglyMeasurable N (ae_of_all _ hb))
    (ae_of_all _ fun μ => integral_nonneg (laws_cap_nn p N))]
  have h₁ := (ENNReal.continuous_ofReal.tendsto _).comp (average_limit hs hR (hc N) ⟨N,hb⟩)
  have h₂ : Tendsto (fun k => B + ENNReal.ofReal N * ENNReal.ofReal (spill E (Q k))) atTop (𝓝 (B + ENNReal.ofReal N * 0)) := by
    refine tendsto_const_nhds.add (ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top))
    have := (ENNReal.continuous_ofReal.tendsto _).comp hsp
    rwa [ENNReal.ofReal_zero] at this
  rw [mul_zero,add_zero] at h₂
  refine le_of_tendsto_of_tendsto h₁ h₂ ?_
  filter_upwards [hB] with k hk
  refine (mean_split (hs k) E (laws_cap_cont hp N) (laws_cap_nn p N) (laws_cap_bdd p N)).2.trans (add_le_add ?_ le_rfl)
  exact (lintegral_mono fun V => ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hk

/-! ### The energy of the limit laws -/

theorem starts_comp {A : ∀ k, Law (n k + 2)} (h : Starts f₀ A) {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) :
    Starts f₀ (fun k => A (p k)) :=
  ⟨h.state,fun k => h.sym _,fun k => h.fin _,fun Φ hΦ => (h.law Φ hΦ).comp hp,h.heat.comp hp,h.ent.comp hp⟩

/-- The mass outside of the restricted set tends to zero. -/
theorem spill_limit {A : ∀ k, Law (n k + 2)} (h : Starts f₀ A) (hE : energy f₀ + 1 ≤ E) :
    Tendsto (fun k => spill E (A k)) atTop (𝓝 0) := by
  have h₁ := h.cool (ε := 1) one_pos
  have h₂ : Tendsto (fun k => ENNReal.ofReal (spill E (A k))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ => bot_le) fun k => ?_
    rw [← spill_law (h.sym k) E]
    refine measure_mono fun V hV => ?_
    have hN := number_pos (n k)
    have h₃ : ((n k + 2 : ℕ) : ℝ) * E < ∑ i, ‖V i‖^2 := not_le.mp hV
    change energy f₀ + 1 < (∑ i, ‖V i‖^2) / ((n k + 2 : ℕ) : ℝ)
    rw [lt_div_iff₀ hN]
    nlinarith
  have h₃ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₂
  rw [ENNReal.toReal_zero] at h₃
  exact h₃.congr fun k => ENNReal.toReal_ofReal (spill_nn (h.sym k) E)

theorem calm_total {n : ℕ} {Q : Law (n+2)} (hQ : SymmetricProb Q) (E : ℝ) :
    (∫⁻ V in calmSet n E, ENNReal.ofReal (∑ i, ‖V i‖^2) ∂lawOf Q) =
      ((n+2 : ℕ) : ℝ≥0∞) * ∫⁻ V in calmSet n E, ENNReal.ofReal (‖V 0‖^2) ∂lawOf Q := by
  have hv : Measurable (fun v : Vel => ENNReal.ofReal (‖v‖^2)) := by fun_prop
  have hs (V : State (n+2)) : ENNReal.ofReal (∑ i, ‖V i‖^2) = ∑ i, ENNReal.ofReal (‖V i‖^2) :=
    ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity
  simp_rw [hs]
  rw [lintegral_finsetSum (f := fun i (V : State (n+2)) => ENNReal.ofReal (‖V i‖^2)) _
    fun i _ => hv.comp (measurable_pi_apply i),Finset.sum_congr rfl fun i _ => laws_calm_one hQ E i hv]
  simp

/-- The energy on the restricted set does not depend on the time. -/
theorem calm_same {n : ℕ} {B : Kernel} {g : Density} {P : ℝ → Law (n+2)} (h : Herd B g P) (E : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ V in calmSet n E, ENNReal.ofReal (‖V 0‖^2) ∂lawOf (P t)) = ∫⁻ V in calmSet n E, ENNReal.ofReal (‖V 0‖^2) ∂lawOf (P 0) := by
  have hN : ((n+2 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have hm : MeasurableSet {x : Vel × ℝ | x.2 ≤ ((n+2 : ℕ) : ℝ) * E} := measurableSet_le measurable_snd measurable_const
  have h₁ := h.same ({x : Vel × ℝ | x.2 ≤ ((n+2 : ℕ) : ℝ) * E}.indicator fun x => ENNReal.ofReal x.2)
    (measurable_snd.ennreal_ofReal.indicator hm) t ht
  have e (Q : Law (n+2)) : (∫⁻ V, {x : Vel × ℝ | x.2 ≤ ((n+2 : ℕ) : ℝ) * E}.indicator (fun x => ENNReal.ofReal x.2)
      (∑ i, V i,∑ i, ‖V i‖^2) ∂lawOf Q) = ∫⁻ V in calmSet n E, ENNReal.ofReal (∑ i, ‖V i‖^2) ∂lawOf Q := by
    rw [← lintegral_indicator (calm_meas n E)]
    rfl
  rw [e,e,calm_total (h.sym t ht),calm_total (h.sym 0 le_rfl)] at h₁
  exact (ENNReal.mul_right_inj hN (ENNReal.natCast_ne_top _)).mp h₁

theorem square_cut (j : ℕ) (v : Vel) : ‖v‖^2 ≤ coolAt (j+1) v + 1/Real.sqrt ((j:ℝ)+1) * ‖v‖^(3:ℝ) := by
  have hx := norm_nonneg v
  have hj : (0:ℝ) < (j:ℝ)+1 := by positivity
  have hq := Real.sqrt_pos.mpr hj
  have h3 : ‖v‖^(3:ℝ) = ‖v‖^3 := by exact_mod_cast Real.rpow_natCast ‖v‖ 3
  have hr : 0 ≤ 1/Real.sqrt ((j:ℝ)+1) * ‖v‖^(3:ℝ) := by positivity
  rcases le_total (‖v‖^2) ((j:ℝ)+1) with h | h
  · have : coolAt (j+1) v = ‖v‖^2 := min_eq_left (by push_cast; exact h)
    linarith
  · have h₁ : Real.sqrt ((j:ℝ)+1) ≤ ‖v‖ := by
      rw [← Real.sqrt_sq hx]
      exact Real.sqrt_le_sqrt h
    have h₂ : ‖v‖^2 ≤ 1/Real.sqrt ((j:ℝ)+1) * ‖v‖^(3:ℝ) := by
      rw [h3,one_div_mul_eq_div,le_div_iff₀ hq]
      nlinarith [sq_nonneg ‖v‖]
    linarith [coolAt_nn (j+1) v]

/-- With a third moment no energy is lost in the limit. -/
theorem warm_limit {P : ∀ k, ℝ → Law (n k + 2)} {B : ℕ → Kernel} {g : Density} (h0 : Starts f₀ (fun k => P k 0))
    (hH : ∀ k, Herd (B k) g (P k)) (hE : energy f₀ + 1 ≤ E) {t : ℝ} (ht : 0 ≤ t)
    (hR : Tendsto (fun k => cloudLaw (P k t)) atTop (𝓝 R)) {Z : ℝ≥0∞} (hZ : Z ≠ ⊤)
    (h3 : ∀ᶠ k in atTop, (∫⁻ V in calmSet (n k) E, ENNReal.ofReal (‖V 0‖^(3:ℝ)) ∂lawOf (P k t)) ≤ Z)
    (hw : ∀ᵐ μ : Cloud ∂(R : Measure Cloud), warmth μ ≤ ENNReal.ofReal (energy f₀)) :
    ∀ᵐ μ : Cloud ∂(R : Measure Cloud), warmth μ = ENNReal.ofReal (energy f₀) := by
  let μ₀ := seed f₀ h0.state
  have hsp := spill_limit h0 hE
  have hs (k) := (hH k).sym t ht
  have hc (N : ℕ) := avg_continuous (coolAt_cont N) (coolAt_bdd N)
  have hb (N : ℕ) (μ : Cloud) : |Kac.avg (coolAt N) μ| ≤ N := avg_abs (coolAt_bdd N) μ
  have key (M j : ℕ) : ENNReal.ofReal (Kac.avg (coolAt M) μ₀) ≤
      (∫⁻ μ, warmth μ ∂(R : Measure Cloud)) + ENNReal.ofReal (1/Real.sqrt ((j:ℝ)+1)) * Z := by
    have h₁ : Tendsto (fun k => ENNReal.ofReal (∫ V, P k 0 V * Kac.avg (coolAt M) (cloud V))) atTop
        (𝓝 (ENNReal.ofReal (Kac.avg (coolAt M) μ₀))) := by
      have := (ENNReal.continuous_ofReal.tendsto _).comp (average_limit h0.sym h0.point (hc M) ⟨M,hb M⟩)
      have e : (∫ μ, Kac.avg (coolAt M) μ ∂(pointLaw μ₀ : Measure Cloud)) = Kac.avg (coolAt M) μ₀ := integral_dirac _ _
      rw [e] at this
      exact this
    have h₂ := (ENNReal.continuous_ofReal.tendsto _).comp (average_limit hs hR (hc (j+1)) ⟨_,hb (j+1)⟩)
    have h₃ : Tendsto (fun k => ENNReal.ofReal M * ENNReal.ofReal (spill E (P k 0))) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) ((ENNReal.continuous_ofReal.tendsto _).comp hsp) (Or.inr ENNReal.ofReal_ne_top)
      rwa [ENNReal.ofReal_zero,mul_zero] at this
    have h₄ := (h₂.add_const (ENNReal.ofReal (1/Real.sqrt ((j:ℝ)+1)) * Z)).add h₃
    rw [add_zero] at h₄
    refine (le_of_tendsto_of_tendsto h₁ h₄ ?_).trans (add_le_add ?_ le_rfl)
    · filter_upwards [h3] with k hk
      refine (mean_split (h0.sym k) E (coolAt_cont M) (coolAt_nn M) (coolAt_bdd M)).2.trans (add_le_add ?_ le_rfl)
      have a₁ : (∫⁻ V in calmSet (n k) E, ENNReal.ofReal (coolAt M (V 0)) ∂lawOf (P k 0)) ≤
          ∫⁻ V in calmSet (n k) E, ENNReal.ofReal (‖V 0‖^2) ∂lawOf (P k t) := by
        rw [calm_same (hH k) E ht]
        exact lintegral_mono fun V => ENNReal.ofReal_le_ofReal (min_le_left _ _)
      have hm : Measurable (fun V : State (n k + 2) => ENNReal.ofReal (coolAt (j+1) (V 0))) :=
        (coolAt_cont (j+1)).measurable.ennreal_ofReal.comp (measurable_pi_apply 0)
      have a₂ : (∫⁻ V in calmSet (n k) E, ENNReal.ofReal (‖V 0‖^2) ∂lawOf (P k t)) ≤
          (∫⁻ V in calmSet (n k) E, ENNReal.ofReal (coolAt (j+1) (V 0)) ∂lawOf (P k t)) +
            ENNReal.ofReal (1/Real.sqrt ((j:ℝ)+1)) * ∫⁻ V in calmSet (n k) E, ENNReal.ofReal (‖V 0‖^(3:ℝ)) ∂lawOf (P k t) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left hm]
        refine lintegral_mono fun V => ?_
        dsimp only
        rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (coolAt_nn _ _) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (square_cut j _)
      refine a₁.trans (a₂.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hk (by positivity))))
      exact (mean_split (hs k) E (coolAt_cont _) (coolAt_nn _) (coolAt_bdd _)).1
    · rw [ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound (hc (j+1)).measurable.aestronglyMeasurable _ (ae_of_all _ (hb (j+1))))
        (ae_of_all _ fun μ => integral_nonneg (coolAt_nn (j+1)))]
      refine lintegral_mono fun μ => ?_
      rw [warmth_sup]
      exact le_iSup (fun N : ℕ => ENNReal.ofReal (Kac.avg (coolAt N) μ)) (j+1)
  have hlow : ENNReal.ofReal (energy f₀) ≤ ∫⁻ μ, warmth μ ∂(R : Measure Cloud) := by
    have hw0 : warmth μ₀ = ENNReal.ofReal (energy f₀) := warmth_density h0.state.1 (densityLaw_prob h0.state.1 h0.state.2.1)
    rw [← hw0,warmth_sup]
    refine iSup_le fun M => ?_
    have h₁ : Tendsto (fun j : ℕ => 1/Real.sqrt ((j:ℝ)+1)) atTop (𝓝 0) := by
      have : Tendsto (fun j : ℕ => Real.sqrt ((j:ℝ)+1)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      exact this.inv_tendsto_atTop.congr fun j => (one_div _).symm
    have h₂ := ENNReal.Tendsto.mul_const (b := Z) ((ENNReal.continuous_ofReal.tendsto _).comp h₁) (Or.inr hZ)
    rw [ENNReal.ofReal_zero,zero_mul] at h₂
    have h₃ := h₂.const_add (∫⁻ μ, warmth μ ∂(R : Measure Cloud))
    rw [add_zero] at h₃
    exact ge_of_tendsto' h₃ fun j => key M j
  have hc' : (∫⁻ _ : Cloud, ENNReal.ofReal (energy f₀) ∂(R : Measure Cloud)) = ENNReal.ofReal (energy f₀) := by simp
  refine ae_eq_of_ae_le_of_lintegral_le hw ?_ aemeasurable_const (by rw [hc']; exact hlow)
  exact ((lintegral_mono_ae hw).trans_lt (by rw [hc']; exact ENNReal.ofReal_lt_top)).ne

end Kinetic.NoCut
end
