module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacLawLow
public import Kinetic.KacLawMeas

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
open Weak

variable {m : ℕ} {γ θ C E : ℝ} {b : ℝ → ℝ} {u : Vel} {φ : Fin m → Density} {ψ : (Fin m → ℝ) → ℝ}
  {n : ℕ → ℕ} {r : ℕ → ℝ≥0∞} {P : ∀ k, ℝ → Law (n k + 2)} {Q : ℝ → ProbabilityMeasure Cloud}

/-- The averages of a bounded continuous function converge. -/
theorem average_limit {p : ∀ k, Law (n k + 2)} (hs : ∀ k, SymmetricProb (p k)) {R : ProbabilityMeasure Cloud}
    (h : Tendsto (fun k => cloudLaw (p k)) atTop (𝓝 R)) {χ : Cloud → ℝ} (hχ : Continuous χ)
    (hb : ∃ c, ∀ μ, |χ μ| ≤ c) :
    Tendsto (fun k => ∫ V, p k V * χ (cloud V)) atTop (𝓝 (∫ μ, χ μ ∂(R : Measure Cloud))) := by
  obtain ⟨c,hc⟩ := hb
  have h₁ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
    (BoundedContinuousFunction.ofNormedAddCommGroup χ hχ c hc)
  exact h₁.congr fun k => cloudLaw_integral (hs k) hχ.measurable

/-- The part of the current through the collisions with a high rate is small in the mean over the time,
uniformly in the number of the particles. -/
theorem fast_small (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hψ : ContDiff ℝ 1 ψ)
    (hφ : ∀ i, IsTest (φ i)) (u : Vel) (hθ : 0 < θ) (C : ℝ) {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop, ∀ (n : ℕ) (r : ℝ≥0∞) (P : ℝ → Law (n+2)), r ≠ ⊤ →
      Herd (cutoff γ b r) (maxwellian 1 u θ) P → Level (maxwellian 1 u θ) C (P 0) →
      |(∫ τ in Ioc s t, current (cutoff γ b r) ψ φ univ (P τ)) -
        ∫ τ in Ioc s t, current (cutoff γ b r) ψ φ (lull γ b M) (P τ)| ≤ ε := by
  obtain ⟨A,hA,h⟩ := current_bound hl hu hb hψ hφ
  obtain ⟨w,hw,hW⟩ := weight_whole hl hu hb hφ C
  let c := A * Real.sqrt |C| * Real.sqrt (t-s)
  have hc : 0 ≤ c := by positivity
  let e := (ε/(c+1))^2
  have he : 0 < e := by positivity
  filter_upwards [weight_small hl hu hb hφ u hθ C he] with M hM n r P hr hH hL
  have hB := cut_meas γ hb.1 hr
  have hS := lull_meas (γ := γ) hb.1 M
  have hsob (τ : ℝ) (hτ : 0 ≤ τ) := herd_sober hH hL hτ
  have k₁ (τ : ℝ) (hτ : 0 ≤ τ) (hD : productionN (cutoff γ b r) (P τ) < ⊤) :=
    h n r (P τ) hr (hH.sym τ hτ) hD univ MeasurableSet.univ (fun z => by simp) w hw (hW n _ _ (hsob τ hτ) univ)
  have k₂ (τ : ℝ) (hτ : 0 ≤ τ) (hD : productionN (cutoff γ b r) (P τ) < ⊤) :=
    h n r (P τ) hr (hH.sym τ hτ) hD _ hS (calm_reverse M) w hw (hW n _ _ (hsob τ hτ) _)
  have k₃ (τ : ℝ) (hτ : 0 ≤ τ) (hD : productionN (cutoff γ b r) (P τ) < ⊤) :=
    h n r (P τ) hr (hH.sym τ hτ) hD _ hS.compl (compl_reverse (calm_reverse M)) e he.le (hM n _ (hsob τ hτ))
  obtain ⟨i₁,_⟩ := current_time hB hH hL (current_meas hB hH.meas hψ hφ MeasurableSet.univ) (by positivity)
    (fun τ hτ hD => (k₁ τ hτ hD).2) h0 hst
  obtain ⟨i₂,_⟩ := current_time hB hH hL (current_meas hB hH.meas hψ hφ hS) (by positivity)
    (fun τ hτ hD => (k₂ τ hτ hD).2) h0 hst
  obtain ⟨_,b₃⟩ := current_time hB hH hL (current_meas hB hH.meas hψ hφ hS.compl) (by positivity)
    (fun τ hτ hD => (k₃ τ hτ hD).2) h0 hst
  have heq : (∫ τ in Ioc s t, current (cutoff γ b r) ψ φ univ (P τ)) -
      (∫ τ in Ioc s t, current (cutoff γ b r) ψ φ (lull γ b M) (P τ)) =
      ∫ τ in Ioc s t, current (cutoff γ b r) ψ φ (lull γ b M)ᶜ (P τ) := by
    rw [← integral_sub i₁ i₂]
    have hfin : (∫⁻ τ in Ioc s t, productionN (cutoff γ b r) (P τ)) ≠ ⊤ :=
      ((spent hH hL h0 hst).trans_lt ENNReal.ofReal_lt_top).ne
    refine integral_congr_ae ?_
    filter_upwards [ae_lt_top (productionN_meas hB hH.meas) hfin,ae_restrict_mem measurableSet_Ioc] with τ h₁ h₂
    have hτ : 0 ≤ τ := h0.trans h₂.1.le
    dsimp only [current]
    rw [← sub_div,← integral_sub (k₁ τ hτ h₁).1 (k₂ τ hτ h₁).1]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    dsimp only
    by_cases hz : q.1 ∈ lull γ b M
    · simp [hz]
    · simp [hz]
  rw [heq]
  refine b₃.trans ?_
  have hse : Real.sqrt e = ε/(c+1) := Real.sqrt_sq (by positivity)
  rw [hse]
  calc A * (ε/(c+1)) * Real.sqrt |C| * Real.sqrt (t-s) = c * ε/(c+1) := by simp only [c]; ring
    _ ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith

/-- One bound for the right sides at a cloud with finite production. -/
theorem side_bound (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hψ : ContDiff ℝ 1 ψ)
    (hφ : ∀ i, IsTest (φ i)) (E : ℝ) : ∃ A, 0 ≤ A ∧ ∀ μ : Cloud, (μ : Measure Vel) ≪ volume →
      warmth μ ≤ ENNReal.ofReal E → productionB (power γ b) (dens μ) < ⊤ →
      (∀ M, |fderiv ℝ ψ (means φ μ) (fun i => slow γ b M (φ i) μ)| ≤
        A * (1 + (productionB (power γ b) (dens μ)).toReal)) ∧
      |fderiv ℝ ψ (means φ μ) (fun i => pairingB γ b (φ i) (dens μ))| ≤
        A * (1 + (productionB (power γ b) (dens μ)).toReal) ∧
      Tendsto (fun M => fderiv ℝ ψ (means φ μ) (fun i => slow γ b M (φ i) μ)) atTop
        (𝓝 (fderiv ℝ ψ (means φ μ) (fun i => pairingB γ b (φ i) (dens μ)))) := by
  obtain ⟨N,hN,hfb⟩ := tests_bound hφ
  obtain ⟨D,hD,hder,_⟩ := coarse_step hψ N
  choose A hA h using fun i => slow_bound hl hu hb (hφ i) E
  have hsum : 0 ≤ ∑ i, A i := Finset.sum_nonneg fun i _ => hA i
  refine ⟨D * ∑ i, A i,by positivity,fun μ hμ hE hp => ?_⟩
  let d := (productionB (power γ b) (dens μ)).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have key (v : Fin m → ℝ) (hv : ∀ i, |v i| ≤ A i * Real.sqrt d) :
      |fderiv ℝ ψ (means φ μ) v| ≤ (D * ∑ i, A i) * (1 + d) := by
    have h₁ : ‖v‖ ≤ (∑ i, A i) * (1 + d) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have h₂ : Real.sqrt d ≤ 1 + d := (root_le d).trans (by rw [abs_of_nonneg hd])
      calc |v i| ≤ A i * Real.sqrt d := hv i
        _ ≤ A i * (1+d) := mul_le_mul_of_nonneg_left h₂ (hA i)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := A) (fun i _ => hA i) (Finset.mem_univ i)) (by positivity)
    calc |fderiv ℝ ψ (means φ μ) v| ≤ ‖fderiv ℝ ψ (means φ μ)‖ * ‖v‖ := (fderiv ℝ ψ (means φ μ)).le_opNorm v
      _ ≤ D * ((∑ i, A i) * (1+d)) := mul_le_mul (hder _ (means_ball hN hfb μ)) h₁ (norm_nonneg _) hD
      _ = _ := by ring
  refine ⟨fun M => key _ fun i => (h i μ hμ hE hp).2.1 M,key _ fun i => (h i μ hμ hE hp).1,?_⟩
  exact ((fderiv ℝ ψ (means φ μ)).continuous.tendsto _).comp
    (tendsto_pi_nhds.mpr fun i => (h i μ hμ hE hp).2.2)

theorem side_meas (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) {v : Fin m → Cloud → ℝ}
    (hv : ∀ i, Measurable (v i)) : Measurable (fun μ => fderiv ℝ ψ (means φ μ) (fun i => v i μ)) := by
  simp_rw [slope_sum]
  exact Finset.measurable_sum _ fun i _ => (hv i).mul (slope_cont hψ hφ i).measurable

/-- The right sides are integrable over every bounded interval. -/
theorem pairing_total (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) {f : Density} (hf : IsTest f)
    (hac : ∀ t, 0 ≤ t → ∀ᵐ μ : Cloud ∂(Q t : Measure Cloud), (μ : Measure Vel) ≪ volume ∧ warmth μ ≤ ENNReal.ofReal E)
    (hD : ∀ T > 0, (∫⁻ t in Ioc 0 T, ∫⁻ μ, productionB (power γ b) (dens μ) ∂(Q t : Measure Cloud)) < ⊤) :
    ∀ T > 0, (∫⁻ t in Ioc 0 T, ∫⁻ μ, ENNReal.ofReal |pairingB γ b f (dens μ)| ∂(Q t : Measure Cloud)) < ⊤ := by
  intro T hT
  obtain ⟨A₀,hA₀,h⟩ := slow_bound hl hu hb hf E
  obtain ⟨A,hA',hA₁⟩ : ∃ A : ℝ, 0 < A ∧ A₀ ≤ A := ⟨A₀+1,by linarith,by linarith⟩
  have hA := hA'.le
  have key : ∀ t, 0 ≤ t → (∫⁻ μ, ENNReal.ofReal |pairingB γ b f (dens μ)| ∂(Q t : Measure Cloud)) ≤
      ENNReal.ofReal A + ENNReal.ofReal A * ∫⁻ μ, productionB (power γ b) (dens μ) ∂(Q t : Measure Cloud) := by
    intro t ht
    by_cases hfin : (∫⁻ μ, productionB (power γ b) (dens μ) ∂(Q t : Measure Cloud)) = ⊤
    · rw [hfin,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hA').ne',add_top]
      exact le_top
    rw [← lintegral_const_mul _ (production_cloud γ hb.1)]
    have hc : ENNReal.ofReal A = ∫⁻ _ : Cloud, ENNReal.ofReal A ∂(Q t : Measure Cloud) := by simp
    nth_rewrite 1 [hc]
    rw [← lintegral_add_left measurable_const]
    refine lintegral_mono_ae ?_
    filter_upwards [hac t ht,ae_lt_top (production_cloud γ hb.1) hfin] with μ h₁ h₂
    refine (ENNReal.ofReal_le_ofReal ((h μ h₁.1 h₁.2 h₂).1.trans
      (mul_le_mul_of_nonneg_right hA₁ (Real.sqrt_nonneg _)))).trans ?_
    have h₃ : A * Real.sqrt (productionB (power γ b) (dens μ)).toReal ≤
        A + A * (productionB (power γ b) (dens μ)).toReal := by
      have := (root_le (productionB (power γ b) (dens μ)).toReal).trans
        (by rw [abs_of_nonneg ENNReal.toReal_nonneg])
      nlinarith
    refine (ENNReal.ofReal_le_ofReal h₃).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add hA (by positivity),ENNReal.ofReal_mul hA,ENNReal.ofReal_toReal h₂.ne]
  have h₁ : (∫⁻ t in Ioc 0 T, ∫⁻ μ, ENNReal.ofReal |pairingB γ b f (dens μ)| ∂(Q t : Measure Cloud)) ≤
      ∫⁻ t in Ioc 0 T, (ENNReal.ofReal A +
        ENNReal.ofReal A * ∫⁻ μ, productionB (power γ b) (dens μ) ∂(Q t : Measure Cloud)) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact key t ht.1.le
  refine h₁.trans_lt ?_
  rw [lintegral_add_left measurable_const,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.add_lt_top.mpr ⟨?_,ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hD T hT)⟩
  simp [ENNReal.mul_lt_top]

/-- Proposition 11.1. The limit laws satisfy the continuity equation, tested with functions of
finitely many averages. -/
theorem cyl_limit (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hθ : 0 < θ) (hn : Tendsto n atTop atTop)
    (hr : ∀ k, r k < ⊤) (hr' : Tendsto r atTop (𝓝 ⊤))
    (hH : ∀ k, Herd (cutoff γ b (r k)) (maxwellian 1 u θ) (P k))
    (hW : ∀ k, WeakMaster (cutoff γ b (r k)) (P k)) (hL : ∀ k, Level (maxwellian 1 u θ) C (P k 0))
    (hQ : ∀ t, 0 ≤ t → Tendsto (fun k => cloudLaw (P k t)) atTop (𝓝 (Q t)))
    (hac : ∀ t, 0 ≤ t → ∀ᵐ μ : Cloud ∂(Q t : Measure Cloud), (μ : Measure Vel) ≪ volume ∧ warmth μ ≤ ENNReal.ofReal E)
    (hD : ∀ T > 0, (∫⁻ t in Ioc 0 T, ∫⁻ μ, productionB (power γ b) (dens μ) ∂(Q t : Measure Cloud)) < ⊤)
    (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) :
    (∫ μ, cyl ψ φ μ ∂(Q t : Measure Cloud)) - (∫ μ, cyl ψ φ μ ∂(Q s : Measure Cloud)) =
      ∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (fun i => avg (φ i) μ) (fun i => pairingB γ b (φ i) (dens μ))
        ∂(Q τ : Measure Cloud) := by
  have hs (k τ) (hτ : 0 ≤ τ) := (hH k).sym τ hτ
  have hm := law_meas (fun k => (hH k).meas) (fun k τ hτ => hs k τ hτ) hQ
  let κ := lawKernel Q hm
  have hκ (τ : ℝ) (hτ : 0 ≤ τ) : κ τ = (Q τ : Measure Cloud) := lawKernel_at hm hτ
  let S (M : ℕ) (μ : Cloud) : ℝ := fderiv ℝ ψ (means φ μ) (fun i => slow γ b M (φ i) μ)
  let T (μ : Cloud) : ℝ := fderiv ℝ ψ (means φ μ) (fun i => pairingB γ b (φ i) (dens μ))
  let a := (∫ μ, cyl ψ φ μ ∂(Q t : Measure Cloud)) - ∫ μ, cyl ψ φ μ ∂(Q s : Measure Cloud)
  let Λ (M : ℕ) := ∫ τ in Ioc s t, ∫ μ, S M μ ∂(Q τ : Measure Cloud)
  have hSm (M) : Measurable (S M) := side_meas hψ hφ fun i => slow_meas γ hb.1 (hφ i) M
  have hTm : Measurable T := side_meas hψ hφ fun i => pairing_cloud γ hb.1 (hφ i)
  have hrev (M : ℕ) : ∀ᶠ k in atTop, (M:ℝ) ≤ (r k).toReal := by
    filter_upwards [hr'.eventually (lt_mem_nhds (ENNReal.natCast_lt_top M))] with k hk
    have := ENNReal.toReal_mono (hr k).ne hk.le
    simpa using this
  -- the average of one functional
  have ha : Tendsto (fun k => ∫ τ in Ioc s t, current (cutoff γ b (r k)) ψ φ univ (P k τ)) atTop (𝓝 a) := by
    have h₁ := (average_limit (fun k => hs k t (h0.trans hst)) (hQ t (h0.trans hst)) (cyl_cont hψ hφ)
      (cyl_bdd hψ hφ)).sub (average_limit (fun k => hs k s h0) (hQ s h0) (cyl_cont hψ hφ) (cyl_bdd hψ hφ))
    exact h₁.congr fun k => cyl_balance (hs k) (hW k) hψ hφ h0 hst
  -- the calm part for one bound of the rate
  have hcalm (M : ℕ) : Tendsto (fun k => ∫ τ in Ioc s t, current (cutoff γ b (r k)) ψ φ (lull γ b M) (P k τ))
      atTop (𝓝 (Λ M)) := by
    obtain ⟨A,hA⟩ := current_calm_bound γ hb.1 hψ hφ M
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => A)
      (Eventually.of_forall fun k => (current_meas (cut_meas γ hb.1 (hr k).ne) (hH k).meas hψ hφ
        (lull_meas hb.1 M)).aestronglyMeasurable) ?_ (integrable_const A) ?_
    · filter_upwards [hrev M] with k hk
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      exact hA _ _ _ (hr k).ne hk (hs k τ (h0.trans hτ.1.le))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτ0 : 0 ≤ τ := h0.trans hτ.1.le
      exact calm_limit hb.1 hψ hφ hθ hn (fun k => (hr k).ne) (hrev M) (fun k => hs k τ hτ0)
        (fun k => (herd_sober (hH k) (hL k) hτ0).level.1) (hQ τ hτ0)
  have hnear {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in atTop, |a - Λ M| ≤ ε := by
    filter_upwards [fast_small hl hu hb hψ hφ u hθ C h0 hst hε] with M hM
    exact le_of_tendsto (ha.sub (hcalm M)).abs
      (Eventually.of_forall fun k => hM _ _ _ (hr k).ne (hH k) (hL k))
  -- the limit of the bounded rates
  have hlim : Tendsto Λ atTop (𝓝 (∫ τ in Ioc s t, ∫ μ, T μ ∂(Q τ : Measure Cloud))) := by
    obtain ⟨A,hA,h⟩ := side_bound hl hu hb hψ hφ E
    let d (τ : ℝ) : ℝ≥0∞ := ∫⁻ μ, productionB (power γ b) (dens μ) ∂κ τ
    have hdm : Measurable d := (production_cloud γ hb.1).lintegral_kernel
    have hdf : (∫⁻ τ in Ioc s t, d τ) < ⊤ := by
      refine lt_of_le_of_lt ?_ (hD (t+1) (by linarith [h0.trans hst]))
      refine le_trans (le_of_eq ?_) (lintegral_mono_set (Ioc_subset_Ioc h0 (by linarith : t ≤ t+1)))
      refine setLIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
      dsimp only [d]
      rw [hκ τ (h0.trans hτ.1.le)]
    have hgood : ∀ᵐ τ ∂volume.restrict (Ioc s t), 0 ≤ τ ∧ d τ < ⊤ := by
      filter_upwards [ae_lt_top hdm hdf.ne,ae_restrict_mem measurableSet_Ioc] with τ h₁ h₂
      exact ⟨h0.trans h₂.1.le,h₁⟩
    have hinner (τ : ℝ) (hτ : 0 ≤ τ) (hf : d τ < ⊤) :
        Integrable (fun μ => A * (1 + (productionB (power γ b) (dens μ)).toReal)) (Q τ : Measure Cloud) ∧
        (∫ μ, A * (1 + (productionB (power γ b) (dens μ)).toReal) ∂(Q τ : Measure Cloud)) = A * (1 + (d τ).toReal) ∧
        ∀ᵐ μ ∂(Q τ : Measure Cloud), (∀ M, |S M μ| ≤ A * (1 + (productionB (power γ b) (dens μ)).toReal)) ∧
          Tendsto (fun M => S M μ) atTop (𝓝 (T μ)) := by
      have hf' : (∫⁻ μ, productionB (power γ b) (dens μ) ∂(Q τ : Measure Cloud)) ≠ ⊤ := by
        rw [← hκ τ hτ]
        exact hf.ne
      have hi := integrable_toReal_of_lintegral_ne_top (production_cloud γ hb.1).aemeasurable hf'
      refine ⟨((integrable_const (1:ℝ)).add hi).const_mul A,?_,?_⟩
      · rw [integral_const_mul,integral_add (integrable_const _) hi,
          integral_toReal (production_cloud γ hb.1).aemeasurable (ae_lt_top (production_cloud γ hb.1) hf')]
        simp only [d,hκ τ hτ]
        simp
      · filter_upwards [hac τ hτ,ae_lt_top (production_cloud γ hb.1) hf'] with μ h₁ h₂
        have := h μ h₁.1 h₁.2 h₂
        exact ⟨this.1,this.2.2⟩
    refine tendsto_integral_of_dominated_convergence (fun τ => A * (1 + (d τ).toReal)) (fun M => ?_)
      (((integrable_const (1:ℝ)).add (integrable_toReal_of_lintegral_ne_top hdm.aemeasurable hdf.ne)).const_mul A)
      (fun M => ?_) ?_
    · have h₁ : StronglyMeasurable (fun τ => ∫ μ, S M μ ∂κ τ) :=
        ((hSm M).comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
          (f := fun x : ℝ × Cloud => S M x.2)
      refine h₁.aestronglyMeasurable.congr ?_
      filter_upwards [hgood] with τ hτ
      rw [hκ τ hτ.1]
    · filter_upwards [hgood] with τ hτ
      obtain ⟨h₁,h₂,h₃⟩ := hinner τ hτ.1 hτ.2
      have := norm_integral_le_of_norm_le h₁ (h₃.mono fun μ hμ => by
        rw [Real.norm_eq_abs]
        exact hμ.1 M)
      rwa [h₂] at this
    · filter_upwards [hgood] with τ hτ
      obtain ⟨h₁,_,h₃⟩ := hinner τ hτ.1 hτ.2
      exact tendsto_integral_of_dominated_convergence _ (fun M => (hSm M).aestronglyMeasurable) h₁
        (fun M => h₃.mono fun μ hμ => by
          rw [Real.norm_eq_abs]
          exact hμ.1 M) (h₃.mono fun μ hμ => hμ.2)
  have hzero : |a - ∫ τ in Ioc s t, ∫ μ, T μ ∂(Q τ : Measure Cloud)| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    exact le_of_tendsto (tendsto_const_nhds.sub hlim).abs (hnear hε)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

end Kinetic.Kac
end
