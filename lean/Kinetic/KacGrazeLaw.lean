module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacGrazeSide

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.Kac
open Weak

variable {m : ℕ} {γ θ C E : ℝ} {b : ℕ → ℝ → ℝ} {u : Vel} {φ : Fin m → Density} {ψ : (Fin m → ℝ) → ℝ}
  {n : ℕ → ℕ} {N : ℕ → ℝ} {P : ∀ k, ℝ → Law (n k + 2)} {Q : ℝ → ProbabilityMeasure Cloud}

/-- A function that the root of the production and a constant control has a small integral. -/
theorem current_time_add {n : ℕ} {B : Kernel} {g : Density} {P : ℝ → Law (n+2)} (hB : Measurable (Function.uncurry B))
    (hH : Herd B g P) (hL : Level g C (P 0)) {f : ℝ → ℝ} (hf : Measurable f) {a e : ℝ} (ha : 0 ≤ a)
    (h : ∀ τ, 0 ≤ τ → productionN B (P τ) < ⊤ → |f τ| ≤ a * Real.sqrt (productionN B (P τ)).toReal + e)
    {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) :
    IntegrableOn f (Ioc s t) ∧ |∫ τ in Ioc s t, f τ| ≤ a * Real.sqrt |C| * Real.sqrt (t-s) + e * (t-s) := by
  have hm := productionN_meas hB hH.meas
  have hfin : (∫⁻ τ in Ioc s t, productionN B (P τ)) ≠ ⊤ :=
    ((spent hH hL h0 hst).trans_lt ENNReal.ofReal_lt_top).ne
  have hD : IntegrableOn (fun τ => (productionN B (P τ)).toReal) (Ioc s t) :=
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  have hle : ∀ᵐ τ ∂volume.restrict (Ioc s t), ‖f τ‖ ≤ a * Real.sqrt (productionN B (P τ)).toReal + e := by
    filter_upwards [ae_lt_top hm hfin,ae_restrict_mem measurableSet_Ioc] with τ h₁ h₂
    exact h τ (h0.trans h₂.1.le) h₁
  have hr := (root_int hD).const_mul a
  have hg : Integrable (fun τ => a * Real.sqrt (productionN B (P τ)).toReal + e) (volume.restrict (Ioc s t)) :=
    hr.add (integrable_const e)
  refine ⟨hg.mono' hf.aestronglyMeasurable hle,?_⟩
  have h₁ := norm_integral_le_of_norm_le hg hle
  rw [Real.norm_eq_abs,integral_add hr (integrable_const e),integral_const_mul] at h₁
  refine h₁.trans (add_le_add ?_ (le_of_eq ?_))
  · have h₂ := root_integral hst hD fun _ => ENNReal.toReal_nonneg
    have h₃ : (∫ τ in Ioc s t, (productionN B (P τ)).toReal) ≤ |C| := by
      rw [integral_toReal hm.aemeasurable (ae_lt_top hm hfin)]
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (spent hH hL h0 hst)).trans ?_
      rw [ENNReal.toReal_ofReal']
      exact max_le (le_abs_self C) (abs_nonneg C)
    calc a * ∫ τ in Ioc s t, Real.sqrt (productionN B (P τ)).toReal
        ≤ a * (Real.sqrt (t-s) * Real.sqrt |C|) := mul_le_mul_of_nonneg_left
          (h₂.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₃) (Real.sqrt_nonneg _))) ha
      _ = _ := by ring
  · rw [integral_const,smul_eq_mul,mul_comm]
    congr 1
    simp [hst]

/-- The passage from right sides with a cut to the whole right side, in the mean over the limit laws. -/
theorem side_limit {κ : ProbabilityTheory.Kernel ℝ Cloud} [IsMarkovKernel κ]
    (hκ : ∀ τ, 0 ≤ τ → κ τ = (Q τ : Measure Cloud)) {d : Cloud → ℝ≥0∞} (hd : Measurable d)
    {S : ℕ → Cloud → ℝ} {T : Cloud → ℝ} (hS : ∀ M, Measurable (S M)) {A : ℝ} {s t : ℝ} (h0 : 0 ≤ s)
    (hdf : (∫⁻ τ in Ioc s t, ∫⁻ μ, d μ ∂κ τ) < ⊤)
    (h : ∀ τ, 0 ≤ τ → ∀ᵐ μ : Cloud ∂(Q τ : Measure Cloud), d μ < ⊤ →
      (∀ M, |S M μ| ≤ A * (1 + (d μ).toReal)) ∧ Tendsto (fun M => S M μ) atTop (𝓝 (T μ))) :
    Tendsto (fun M => ∫ τ in Ioc s t, ∫ μ, S M μ ∂(Q τ : Measure Cloud)) atTop
      (𝓝 (∫ τ in Ioc s t, ∫ μ, T μ ∂(Q τ : Measure Cloud))) := by
  let D (τ : ℝ) : ℝ≥0∞ := ∫⁻ μ, d μ ∂κ τ
  have hdm : Measurable D := hd.lintegral_kernel
  have hgood : ∀ᵐ τ ∂volume.restrict (Ioc s t), 0 ≤ τ ∧ D τ < ⊤ := by
    filter_upwards [ae_lt_top hdm hdf.ne,ae_restrict_mem measurableSet_Ioc] with τ h₁ h₂
    exact ⟨h0.trans h₂.1.le,h₁⟩
  have hinner (τ : ℝ) (hτ : 0 ≤ τ) (hf : D τ < ⊤) :
      Integrable (fun μ => A * (1 + (d μ).toReal)) (Q τ : Measure Cloud) ∧
      (∫ μ, A * (1 + (d μ).toReal) ∂(Q τ : Measure Cloud)) = A * (1 + (D τ).toReal) ∧
      ∀ᵐ μ ∂(Q τ : Measure Cloud), (∀ M, |S M μ| ≤ A * (1 + (d μ).toReal)) ∧
        Tendsto (fun M => S M μ) atTop (𝓝 (T μ)) := by
    have hf' : (∫⁻ μ, d μ ∂(Q τ : Measure Cloud)) ≠ ⊤ := by
      rw [← hκ τ hτ]
      exact hf.ne
    have hi := integrable_toReal_of_lintegral_ne_top hd.aemeasurable hf'
    refine ⟨((integrable_const (1:ℝ)).add hi).const_mul A,?_,?_⟩
    · rw [integral_const_mul,integral_add (integrable_const _) hi,
        integral_toReal hd.aemeasurable (ae_lt_top hd hf')]
      simp only [D,hκ τ hτ]
      simp
    · filter_upwards [h τ hτ,ae_lt_top hd hf'] with μ h₁ h₂
      exact h₁ h₂
  refine tendsto_integral_of_dominated_convergence (fun τ => A * (1 + (D τ).toReal)) (fun M => ?_)
    (((integrable_const (1:ℝ)).add (integrable_toReal_of_lintegral_ne_top hdm.aemeasurable hdf.ne)).const_mul A)
    (fun M => ?_) ?_
  · have h₁ : StronglyMeasurable (fun τ => ∫ μ, S M μ ∂κ τ) :=
      ((hS M).comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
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
    exact tendsto_integral_of_dominated_convergence _ (fun M => (hS M).aestronglyMeasurable) h₁
      (fun M => h₃.mono fun μ hμ => by
        rw [Real.norm_eq_abs]
        exact hμ.1 M) (h₃.mono fun μ hμ => hμ.2)

/-- One bound for functions of the right sides at a cloud with a finite production. -/
theorem landau_side_all (hl : -4 ≤ γ) (hu : γ < 0) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i))
    {χ : ℕ → Pair → ℝ} (x₁ : ∀ M, ContDiff ℝ ∞ (χ M)) (x₂ : ∀ M, HasCompactSupport (χ M))
    (x₃ : ∀ M, tsupport (χ M) ⊆ offAxis) (x₄ : ∀ M z, χ M z ∈ Icc (0:ℝ) 1)
    (x₅ : ∀ z ∈ offAxis, Tendsto (fun M => χ M z) atTop (𝓝 1)) (E : ℝ) :
    ∃ A, 0 ≤ A ∧ ∀ μ : Cloud, (μ : Measure Vel) ≪ volume → warmth μ ≤ ENNReal.ofReal E →
      productionL γ (dens μ) < ⊤ →
      (∀ M, |fderiv ℝ ψ (means φ μ) (fun i => glide γ (φ i) (χ M) μ)| ≤
        A * (1 + (productionL γ (dens μ)).toReal)) ∧
      Tendsto (fun M => fderiv ℝ ψ (means φ μ) (fun i => glide γ (φ i) (χ M) μ)) atTop
        (𝓝 (fderiv ℝ ψ (means φ μ) (fun i => pairing γ .landau (φ i) (dens μ)))) := by
  obtain ⟨M₀,hM₀,hfb⟩ := tests_bound hφ
  obtain ⟨D,hD,hder,_⟩ := coarse_step hψ M₀
  choose A hA h using fun i => landau_side hl hu (hφ i) x₁ x₂ x₃ x₄ x₅ E
  have hsum : 0 ≤ ∑ i, A i := Finset.sum_nonneg fun i _ => hA i
  refine ⟨D * ∑ i, A i,by positivity,fun μ hμ hE hp => ?_⟩
  let d := (productionL γ (dens μ)).toReal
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
      _ ≤ D * ((∑ i, A i) * (1+d)) := mul_le_mul (hder _ (means_ball hM₀ hfb μ)) h₁ (norm_nonneg _) hD
      _ = _ := by ring
  refine ⟨fun M => key _ fun i => (h i μ hμ hE hp).2.1 M,?_⟩
  exact ((fderiv ℝ ψ (means φ μ)).continuous.tendsto _).comp
    (tendsto_pi_nhds.mpr fun i => (h i μ hμ hE hp).2.2)

/-- The mean production of a limit law, through the measurable dual form. -/
theorem landau_mean (hg : γ < 0) {R : ProbabilityMeasure Cloud}
    (h : ∀ᵐ μ : Cloud ∂(R : Measure Cloud), (μ : Measure Vel) ≪ volume ∧ warmth μ ≤ ENNReal.ofReal E) :
    (∫⁻ μ, productionL γ (dens μ) ∂(R : Measure Cloud)) = ∫⁻ μ, landauC γ μ ∂(R : Measure Cloud) := by
  refine lintegral_congr_ae ?_
  filter_upwards [h] with μ hμ
  exact (landauC_eq hg hμ.1 (hμ.2.trans_lt ENNReal.ofReal_lt_top)).symm

/-- The right sides of the Landau equation are integrable over every bounded interval. -/
theorem landau_total (hl : -4 ≤ γ) (hu : γ < 0) {f : Density} (hf : IsTest f)
    (hac : ∀ t, 0 ≤ t → ∀ᵐ μ : Cloud ∂(Q t : Measure Cloud), (μ : Measure Vel) ≪ volume ∧ warmth μ ≤ ENNReal.ofReal E)
    (hD : ∀ T > 0, (∫⁻ t in Ioc 0 T, ∫⁻ μ, productionL γ (dens μ) ∂(Q t : Measure Cloud)) < ⊤) :
    ∀ T > 0, (∫⁻ t in Ioc 0 T, ∫⁻ μ, ENNReal.ofReal |pairing γ .landau f (dens μ)| ∂(Q t : Measure Cloud)) < ⊤ := by
  intro T hT
  obtain ⟨χ,x₁,x₂,x₃,x₄,x₅,_⟩ := radial_test_family
  obtain ⟨A₀,hA₀,h⟩ := landau_side hl hu hf x₁ x₂ x₃ x₄ x₅ E
  obtain ⟨A,hA',hA₁⟩ : ∃ A : ℝ, 0 < A ∧ A₀ ≤ A := ⟨A₀+1,by linarith,by linarith⟩
  have hA := hA'.le
  have hmeas := landauC_meas (γ := γ) hu
  have key : ∀ t, 0 ≤ t → (∫⁻ μ, ENNReal.ofReal |pairing γ .landau f (dens μ)| ∂(Q t : Measure Cloud)) ≤
      ENNReal.ofReal A + ENNReal.ofReal A * ∫⁻ μ, productionL γ (dens μ) ∂(Q t : Measure Cloud) := by
    intro t ht
    rw [landau_mean hu (hac t ht)]
    by_cases hfin : (∫⁻ μ, landauC γ μ ∂(Q t : Measure Cloud)) = ⊤
    · rw [hfin,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hA').ne',add_top]
      exact le_top
    rw [← lintegral_const_mul _ hmeas]
    have hc : ENNReal.ofReal A = ∫⁻ _ : Cloud, ENNReal.ofReal A ∂(Q t : Measure Cloud) := by simp
    nth_rewrite 1 [hc]
    rw [← lintegral_add_left measurable_const]
    refine lintegral_mono_ae ?_
    filter_upwards [hac t ht,ae_lt_top hmeas hfin] with μ h₁ h₂
    rw [landauC_eq hu h₁.1 (h₁.2.trans_lt ENNReal.ofReal_lt_top)] at h₂ ⊢
    refine (ENNReal.ofReal_le_ofReal ((h μ h₁.1 h₁.2 h₂).1.trans
      (mul_le_mul_of_nonneg_right hA₁ (Real.sqrt_nonneg _)))).trans ?_
    have h₃ : A * Real.sqrt (productionL γ (dens μ)).toReal ≤ A + A * (productionL γ (dens μ)).toReal := by
      have := (root_le (productionL γ (dens μ)).toReal).trans (by rw [abs_of_nonneg ENNReal.toReal_nonneg])
      nlinarith
    refine (ENNReal.ofReal_le_ofReal h₃).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add hA (by positivity),ENNReal.ofReal_mul hA,ENNReal.ofReal_toReal h₂.ne]
  have h₁ : (∫⁻ t in Ioc 0 T, ∫⁻ μ, ENNReal.ofReal |pairing γ .landau f (dens μ)| ∂(Q t : Measure Cloud)) ≤
      ∫⁻ t in Ioc 0 T, (ENNReal.ofReal A +
        ENNReal.ofReal A * ∫⁻ μ, productionL γ (dens μ) ∂(Q t : Measure Cloud)) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact key t ht.1.le
  refine h₁.trans_lt ?_
  rw [lintegral_add_left measurable_const,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.add_lt_top.mpr ⟨?_,ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hD T hT)⟩
  simp [ENNReal.mul_lt_top]

private theorem graze_limit_small (hl : -4 ≤ γ) (hu : γ < 0) (hθ : 0 < θ) (hb : grazes b)
    (hc : ∀ k, ∃ C, ∀ θ, b k θ ≤ C) (h17 : ∀ k, angularMoment (b k) 2 ≤ 17) (hN0 : ∀ k, 0 ≤ N k)
    (hN : Tendsto N atTop atTop) (hn : Tendsto n atTop atTop)
    (hH : ∀ k, Herd (grazeKernel γ (N k) (b k)) (maxwellian 1 u θ) (P k))
    (hW : ∀ k, WeakMaster (grazeKernel γ (N k) (b k)) (P k)) (hL : ∀ k, Level (maxwellian 1 u θ) C (P k 0))
    (hQ : ∀ t, 0 ≤ t → Tendsto (fun k => cloudLaw (P k t)) atTop (𝓝 (Q t)))
    (hac : ∀ t, 0 ≤ t → ∀ᵐ μ : Cloud ∂(Q t : Measure Cloud), (μ : Measure Vel) ≪ volume ∧ warmth μ ≤ ENNReal.ofReal E)
    (hD : ∀ T > 0, (∫⁻ t in Ioc 0 T, ∫⁻ μ, productionL γ (dens μ) ∂(Q t : Measure Cloud)) < ⊤)
    (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) :
    (∫ μ, cyl ψ φ μ ∂(Q t : Measure Cloud)) - (∫ μ, cyl ψ φ μ ∂(Q s : Measure Cloud)) =
      ∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (means φ μ) (fun i => pairing γ .landau (φ i) (dens μ))
        ∂(Q τ : Measure Cloud) := by
  obtain ⟨η,_,hη,hs'⟩ := Graze.cut_angles hb h17
  obtain ⟨χ,x₁,x₂,x₃,x₄,x₅,x₆⟩ := radial_test_family
  have hs (k τ) (hτ : 0 ≤ τ) := (hH k).sym τ hτ
  have hm := law_meas (fun k => (hH k).meas) (fun k τ hτ => hs k τ hτ) hQ
  let κ := lawKernel Q hm
  have hκ (τ : ℝ) (hτ : 0 ≤ τ) : κ τ = (Q τ : Measure Cloud) := lawKernel_at hm hτ
  let β (k : ℕ) := (Ioi (η k)).indicator (b k)
  let S (M : ℕ) (μ : Cloud) : ℝ := fderiv ℝ ψ (means φ μ) (fun i => glide γ (φ i) (χ M) μ)
  let T (μ : Cloud) : ℝ := fderiv ℝ ψ (means φ μ) (fun i => pairing γ .landau (φ i) (dens μ))
  let a := (∫ μ, cyl ψ φ μ ∂(Q t : Measure Cloud)) - ∫ μ, cyl ψ φ μ ∂(Q s : Measure Cloud)
  let Λ (M : ℕ) := ∫ τ in Ioc s t, ∫ μ, S M μ ∂(Q τ : Measure Cloud)
  have hSm (M) : Measurable (S M) := side_meas hψ hφ fun i =>
    (pairMean_meas (swirl_facts (hφ i) (x₁ M) (x₂ M) (x₃ M) γ).1).div_const 2
  have hBm (k) := graze_mild γ (hN0 k) (hb.1 k).1 (hb.1 k).2 (hc k)
  have ha : Tendsto (fun k => ∫ τ in Ioc s t, current (grazeKernel γ (N k) (b k)) ψ φ univ (P k τ)) atTop (𝓝 a) := by
    have h₁ := (average_limit (fun k => hs k t (h0.trans hst)) (hQ t (h0.trans hst)) (cyl_cont hψ hφ)
      (cyl_bdd hψ hφ)).sub (average_limit (fun k => hs k s h0) (hQ s h0) (cyl_cont hψ hφ) (cyl_bdd hψ hφ))
    exact h₁.congr fun k => cyl_balance (hs k) (hW k) hψ hφ h0 hst
  have hsob (k τ) (hτ : 0 ≤ τ) := herd_sober (hH k) (hL k) hτ
  have hlead (M : ℕ) : Tendsto (fun k => ∫ τ in Ioc s t, grazeLead γ β ψ φ (χ M) k (P k τ)) atTop (𝓝 (Λ M)) := by
    obtain ⟨A,hA⟩ := lead_bound hψ hφ hη (x₁ M) (x₂ M) (x₃ M) γ
    refine tendsto_integral_of_dominated_convergence (fun _ => A)
      (fun k => (lead_meas hψ hφ hη (x₁ M) γ k (hH k).meas).aestronglyMeasurable) (integrable_const A)
      (fun k => ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      exact hA k _ _ (hs k τ (h0.trans hτ.1.le))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτ0 : 0 ≤ τ := h0.trans hτ.1.le
      exact lead_limit hψ hφ hθ hη (x₁ M) (x₂ M) (x₃ M) (x₆ M) hn (fun k => hsob k τ hτ0) (hQ τ hτ0)
  have hnear {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in atTop, |a - Λ M| ≤ ε := by
    let c := Real.sqrt |C| * Real.sqrt (t-s) + (t-s)
    have hts : 0 ≤ t-s := sub_nonneg.mpr hst
    have hc0 : 0 ≤ c := by positivity
    have he : 0 < ε/(c+1) := by positivity
    filter_upwards [graze_error hl hu hψ hφ u hθ C hb hc h17 hη hs' x₁ x₂ x₃ x₄ x₅ x₆ he] with M hM
    obtain ⟨n₀,N₀,hev⟩ := hM
    refine le_of_tendsto (ha.sub (hlead M)).abs ?_
    filter_upwards [hev,hN.eventually (eventually_ge_atTop N₀),hn.eventually (eventually_ge_atTop n₀)]
      with k h₁ h₂ h₃
    have hB := (hBm k).meas
    have hle (τ : ℝ) (hτ : 0 ≤ τ) (hp : productionN (grazeKernel γ (N k) (b k)) (P k τ) < ⊤) :=
      h₁ (N k) (n k) (hN0 k) h₂ h₃ (P k τ) (hsob k τ hτ) hp
    obtain ⟨_,hbd⟩ := current_time_add hB (hH k) (hL k)
      ((current_meas hB (hH k).meas hψ hφ MeasurableSet.univ).sub (lead_meas hψ hφ hη (x₁ M) γ k (hH k).meas))
      he.le hle h0 hst
    obtain ⟨A,hA,hcur⟩ := graze_current hl hu hψ hφ C (a := 17) (by norm_num)
    obtain ⟨i₁,_⟩ := current_time hB (hH k) (hL k) (current_meas hB (hH k).meas hψ hφ MeasurableSet.univ) hA
      (fun τ hτ hp => (hcur (N k) (b k) (hN0 k) (hb.1 k).1 (hb.1 k).2 (hc k)
        ((h17 k).trans_eq (by norm_num)) (n k) _ (P k τ) (hsob k τ hτ) hp).2) h0 hst
    obtain ⟨A',hA'⟩ := lead_bound hψ hφ hη (x₁ M) (x₂ M) (x₃ M) γ
    have i₂ : IntegrableOn (fun τ => grazeLead γ β ψ φ (χ M) k (P k τ)) (Ioc s t) :=
      (integrable_const A').mono' (lead_meas hψ hφ hη (x₁ M) γ k (hH k).meas).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        exact hA' k _ _ (hs k τ (h0.trans hτ.1.le)))
    rw [← integral_sub i₁ i₂]
    refine hbd.trans ?_
    calc ε/(c+1) * Real.sqrt |C| * Real.sqrt (t-s) + ε/(c+1) * (t-s) = c*ε/(c+1) := by simp only [c]; ring
      _ ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
  have hlim : Tendsto Λ atTop (𝓝 (∫ τ in Ioc s t, ∫ μ, T μ ∂(Q τ : Measure Cloud))) := by
    obtain ⟨A,hA,h⟩ := landau_side_all hl hu hψ hφ x₁ x₂ x₃ x₄ x₅ E
    refine side_limit (κ := κ) hκ (landauC_meas (γ := γ) hu) hSm (A := A) h0 ?_ fun τ hτ => ?_
    · refine lt_of_le_of_lt ?_ (hD (t+1) (by linarith [h0.trans hst]))
      refine le_trans (le_of_eq ?_) (lintegral_mono_set (Ioc_subset_Ioc h0 (by linarith : t ≤ t+1)))
      refine setLIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
      have hτ0 : 0 ≤ τ := h0.trans hτ.1.le
      rw [hκ τ hτ0,landau_mean hu (hac τ hτ0)]
    · filter_upwards [hac τ hτ] with μ hμ hd
      rw [landauC_eq hu hμ.1 (hμ.2.trans_lt ENNReal.ofReal_lt_top)] at hd ⊢
      exact h μ hμ.1 hμ.2 hd
  have hzero : |a - ∫ τ in Ioc s t, ∫ μ, T μ ∂(Q τ : Measure Cloud)| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    exact le_of_tendsto (tendsto_const_nhds.sub hlim).abs (hnear hε)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

/-- The limit laws of grazing particle systems satisfy the continuity equation of the Landau equation. -/
theorem graze_limit (hl : -4 ≤ γ) (hu : γ < 0) (hθ : 0 < θ) (hb : grazes b)
    (hc : ∀ k, ∃ C, ∀ θ, b k θ ≤ C) (hN0 : ∀ k, 0 ≤ N k)
    (hN : Tendsto N atTop atTop) (hn : Tendsto n atTop atTop)
    (hH : ∀ k, Herd (grazeKernel γ (N k) (b k)) (maxwellian 1 u θ) (P k))
    (hW : ∀ k, WeakMaster (grazeKernel γ (N k) (b k)) (P k)) (hL : ∀ k, Level (maxwellian 1 u θ) C (P k 0))
    (hQ : ∀ t, 0 ≤ t → Tendsto (fun k => cloudLaw (P k t)) atTop (𝓝 (Q t)))
    (hac : ∀ t, 0 ≤ t → ∀ᵐ μ : Cloud ∂(Q t : Measure Cloud), (μ : Measure Vel) ≪ volume ∧ warmth μ ≤ ENNReal.ofReal E)
    (hD : ∀ T > 0, (∫⁻ t in Ioc 0 T, ∫⁻ μ, productionL γ (dens μ) ∂(Q t : Measure Cloud)) < ⊤)
    (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) :
    (∫ μ, cyl ψ φ μ ∂(Q t : Measure Cloud)) - (∫ μ, cyl ψ φ μ ∂(Q s : Measure Cloud)) =
      ∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (fun i => avg (φ i) μ) (fun i => pairing γ .landau (φ i) (dens μ))
        ∂(Q τ : Measure Cloud) := by
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.1 (hb.2.1.eventually (ge_mem_nhds (show (16:ℝ≥0∞) < 17 by norm_num)))
  have ht := tendsto_add_atTop_nat m₀
  exact graze_limit_small (n := fun k => n (k+m₀)) (N := fun k => N (k+m₀)) (b := fun k => b (k+m₀))
    (P := fun k => P (k+m₀)) hl hu hθ (Graze.grazes_shift hb m₀) (fun k => hc _)
    (fun k => hm₀ _ (Nat.le_add_left m₀ k)) (fun k => hN0 _) (hN.comp ht) (hn.comp ht) (fun k => hH _)
    (fun k => hW _) (fun k => hL _) (fun t h => (hQ t h).comp ht) hac hD hψ hφ h0 hst

end Kinetic.Kac
end
