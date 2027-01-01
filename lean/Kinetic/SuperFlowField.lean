module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SuperFlowSoft

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology NNReal
namespace Kinetic.Super.Flow

/-! ### The drift of one step -/

/-- The comparison of two windows in the time. -/
theorem window_shift {N k P r b : ℝ → ℝ} {A Δ h a : ℝ} (hA : 0 ≤ A) (hΔ : 0 ≤ Δ) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (hN : ∀ s t, IntervalIntegrable N volume s t) (hk : Integrable k) (hP : IntervalIntegrable P volume a (a+h))
    (hr : Integrable r) (hb : Integrable b) (hb0 : ∀ σ, 0 ≤ b σ)
    (hNk : ∀ s t, 0 ≤ s → s ≤ t → N t - N s = ∫ τ in s..t, k τ) (hkb : ∀ᵐ σ, |k σ| ≤ A * b σ)
    (hPr : ∀ᵐ σ, P σ ≤ N σ + Δ * k σ + r σ) :
    (∫ σ in a..(a+h), P σ) ≤ (∫ σ in (a+Δ)..(a+Δ+h), N σ) + (∫ σ in a..(a+h), r σ) +
      Δ * A * ((∫ σ in a..(a+Δ), b σ) + ∫ σ in (a+h)..(a+h+Δ), b σ) := by
  have ik (s t) : IntervalIntegrable k volume s t := hk.intervalIntegrable
  have ir (s t) : IntervalIntegrable r volume s t := hr.intervalIntegrable
  have ib (s t) : IntervalIntegrable b volume s t := hb.intervalIntegrable
  have h₁ : (∫ σ in a..(a+h), P σ) ≤ (∫ σ in a..(a+h), N σ) + Δ * (N (a+h) - N a) + ∫ σ in a..(a+h), r σ := by
    rw [hNk a (a+h) ha (by linarith),← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add (hN _ _) ((ik _ _).const_mul Δ),
      ← intervalIntegral.integral_add ((hN _ _).add ((ik _ _).const_mul Δ)) (ir _ _)]
    exact intervalIntegral.integral_mono_ae (by linarith) hP (((hN _ _).add ((ik _ _).const_mul Δ)).add (ir _ _)) hPr
  have near {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ s+Δ) : |N t - N s| ≤ A * ∫ σ in s..(s+Δ), b σ := by
    rw [hNk s t hs hst]
    have e₁ : |∫ τ in s..t, k τ| ≤ ∫ τ in s..t, A * b τ :=
      intervalIntegral.norm_integral_le_of_norm_le (f := k) (g := fun τ => A * b τ) hst (by filter_upwards [hkb] with σ hσ _ using hσ) ((ib _ _).const_mul A)
    refine e₁.trans ?_
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hA
    exact intervalIntegral.integral_mono_interval le_rfl hst ht (ae_of_all _ hb0) (ib _ _)
  have h₂ : Δ * N (a+h) - Δ * (A * ∫ σ in (a+h)..(a+h+Δ), b σ) ≤ ∫ σ in (a+h)..(a+h+Δ), N σ := by
    have : (∫ _ in (a+h)..(a+h+Δ), (N (a+h) - A * ∫ σ in (a+h)..(a+h+Δ), b σ)) ≤ ∫ σ in (a+h)..(a+h+Δ), N σ := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hN _ _) fun t ht => ?_
      have := abs_le.mp (near (by linarith : 0 ≤ a+h) ht.1 ht.2)
      linarith
    rw [intervalIntegral.integral_const,smul_eq_mul] at this
    linarith
  have h₃ : (∫ σ in a..(a+Δ), N σ) ≤ Δ * N a + Δ * (A * ∫ σ in a..(a+Δ), b σ) := by
    have : (∫ σ in a..(a+Δ), N σ) ≤ ∫ _ in a..(a+Δ), (N a + A * ∫ σ in a..(a+Δ), b σ) := by
      refine intervalIntegral.integral_mono_on (by linarith) (hN _ _) intervalIntegrable_const fun t ht => ?_
      have := abs_le.mp (near ha ht.1 ht.2)
      linarith
    rw [intervalIntegral.integral_const,smul_eq_mul] at this
    linarith
  have h₄ : (∫ σ in (a+Δ)..(a+Δ+h), N σ) = (∫ σ in a..(a+h), N σ) + (∫ σ in (a+h)..(a+h+Δ), N σ) - ∫ σ in a..(a+Δ), N σ := by
    have e₁ := intervalIntegral.integral_add_adjacent_intervals (hN a (a+Δ)) (hN (a+Δ) (a+Δ+h))
    have e₂ := intervalIntegral.integral_add_adjacent_intervals (hN a (a+h)) (hN (a+h) (a+h+Δ))
    have e₃ : a+h+Δ = a+Δ+h := by ring
    rw [e₃] at e₂ ⊢
    linarith
  rw [h₄]
  linarith

variable {m : ℕ} {X : Type*} [MeasurableSpace X]

/-- A flow of probability measures with a velocity, for all times. -/
structure Field (κ : ProbabilityTheory.Kernel ℝ X) (π : X → Fin m → ℝ) (u : ℝ × X → Fin m → ℝ) : Prop where
  markov : IsMarkovKernel κ
  pmeas : Measurable π
  umeas : Measurable u
  fin : (∫⁻ σ, ∫⁻ x, ENNReal.ofReal ‖u (σ,x)‖ ∂κ σ) < ⊤
  eq : ∀ ψ : (Fin m → ℝ) → ℝ, ContDiff ℝ 1 ψ → (∃ C, ∀ y, |ψ y| ≤ C ∧ ‖fderiv ℝ ψ y‖ ≤ C) → ∀ s t, 0 ≤ s → s ≤ t →
    (∫ x, ψ (π x) ∂κ t) - (∫ x, ψ (π x) ∂κ s) = ∫ τ in Ioc s t, ∫ x, fderiv ℝ ψ (π x) (u (τ,x)) ∂κ τ

/-- The mean speed. -/
def rush (κ : ProbabilityTheory.Kernel ℝ X) (u : ℝ × X → Fin m → ℝ) (σ : ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal ‖u (σ,x)‖ ∂κ σ

/-- The mean error of the first order in one step, divided by the length of the step. -/
def rest (κ : ProbabilityTheory.Kernel ℝ X) (u : ℝ × X → Fin m → ℝ) (A M Δ σ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (min (2*A*‖u (σ,x)‖) (M*Δ*‖u (σ,x)‖^2)) ∂κ σ

/-- A uniform time in a window. -/
def window (a h : ℝ) : Measure ℝ := ENNReal.ofReal h⁻¹ • volume.restrict (Ioc a (a+h))

theorem window_prob {a h : ℝ} (hh : 0 < h) : IsProbabilityMeasure (window a h) := ⟨by
  simp only [window,Measure.smul_apply,Measure.restrict_apply_univ,Real.volume_Ioc,smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by positivity),add_sub_cancel_left,inv_mul_cancel₀ hh.ne',ENNReal.ofReal_one]⟩

/-- The law of a shifted position and of the velocity at a random time of a window. -/
def lot (κ : ProbabilityTheory.Kernel ℝ X) (π : X → Fin m → ℝ) (u : ℝ × X → Fin m → ℝ) (G : Measure (Fin m → ℝ)) (h a : ℝ) :
    Measure ((Fin m → ℝ) × (Fin m → ℝ)) :=
  ((window a h ⊗ₘ κ).prod G).map fun p => (π p.1.2 + p.2,u p.1)

section lot
variable {κ : ProbabilityTheory.Kernel ℝ X} {π : X → Fin m → ℝ} {u : ℝ × X → Fin m → ℝ} {G : Measure (Fin m → ℝ)} {A M ε Δ h a : ℝ}

theorem lot_map_meas (F : Field κ π u) : Measurable fun p : (ℝ × X) × (Fin m → ℝ) => (π p.1.2 + p.2,u p.1) :=
  ((F.pmeas.comp (measurable_snd.comp measurable_fst)).add measurable_snd).prodMk (F.umeas.comp measurable_fst)

theorem lot_prob (F : Field κ π u) (Sh : Shifts ε A M G) (hh : 0 < h) : IsProbabilityMeasure (lot κ π u G h a) := by
  have := F.markov
  have := Sh.prob
  have := window_prob (a := a) hh
  unfold lot
  exact inferInstance

theorem lot_lintegral (F : Field κ π u) (Sh : Shifts ε A M G) {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ≥0∞} (hH : Measurable H) (hh : 0 < h) :
    (∫⁻ p, H p ∂(lot κ π u G h a)) =
      ENNReal.ofReal h⁻¹ * ∫⁻ σ in Ioc a (a+h), ∫⁻ x, ∫⁻ z, H (π x + z,u (σ,x)) ∂G ∂κ σ := by
  have := F.markov
  have := Sh.prob
  have := window_prob (a := a) hh
  have h₁ : Measurable fun p : (ℝ × X) × (Fin m → ℝ) => H (π p.1.2 + p.2,u p.1) := hH.comp (lot_map_meas F)
  unfold lot
  rw [lintegral_map hH (lot_map_meas F),lintegral_prod _ h₁.aemeasurable,
    Measure.lintegral_compProd (f := fun p : ℝ × X => ∫⁻ z, H (π p.2 + z,u p) ∂G) h₁.lintegral_prod_right']
  unfold window
  rw [lintegral_smul_measure,smul_eq_mul]

theorem soft_mass (Sh : Shifts ε A M G) {S : Set (Fin m → ℝ)} (hS : MeasurableSet S) (y : Fin m → ℝ) :
    (∫⁻ z, S.indicator 1 (y+z) ∂G) = ENNReal.ofReal (soften G (S.indicator 1) y) := by
  have := Sh.prob
  have hm : Measurable fun z => S.indicator (1 : (Fin m → ℝ) → ℝ) (y+z) := (measurable_one.indicator hS).comp (measurable_const_add y)
  have hi : Integrable (fun z => S.indicator (1 : (Fin m → ℝ) → ℝ) (y+z)) G :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => by
      by_cases hz : y+z ∈ S
      · rw [indicator_of_mem hz]; simp
      · rw [indicator_of_notMem hz]; simp)
  unfold soften
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => indicator_nonneg (fun _ _ => zero_le_one) _)]
  refine lintegral_congr fun z => ?_
  by_cases hz : y+z ∈ S
  · rw [indicator_of_mem hz,indicator_of_mem hz]; simp
  · rw [indicator_of_notMem hz,indicator_of_notMem hz]; simp

theorem rush_meas (F : Field κ π u) : Measurable (rush κ u) := by
  have := F.markov
  exact (F.umeas.norm.ennreal_ofReal).lintegral_kernel_prod_right'

theorem rest_meas (F : Field κ π u) : Measurable (rest κ u A M Δ) := by
  have := F.markov
  exact (((F.umeas.norm.const_mul (2*A)).min ((F.umeas.norm.pow_const 2).const_mul (M*Δ))).ennreal_ofReal).lintegral_kernel_prod_right'

theorem rest_le (Sh : Shifts ε A M G) (σ : ℝ) : rest κ u A M Δ σ ≤ ENNReal.ofReal (2*A) * rush κ u σ := by
  unfold rest rush
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_mul (by linarith [Sh.a0])]
  exact ENNReal.ofReal_le_ofReal (min_le_left _ _)

/-- The loss of one step. -/
def toll (κ : ProbabilityTheory.Kernel ℝ X) (u : ℝ × X → Fin m → ℝ) (A M Δ h a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Δ/h) * (∫⁻ σ in Ioc a (a+h), rest κ u A M Δ σ) +
    ENNReal.ofReal (A*(Δ/h)) * ((∫⁻ σ in Ioc a (a+Δ), rush κ u σ) + ∫⁻ σ in Ioc (a+h) (a+h+Δ), rush κ u σ)

theorem ofReal_mean (F : Field κ π u) {f : ℝ × X → ℝ} (hf : Measurable f) (h0 : ∀ p, 0 ≤ f p) (h1 : ∀ p, f p ≤ 1) (hh : 0 < h) :
    ENNReal.ofReal h⁻¹ * (∫⁻ σ in Ioc a (a+h), ∫⁻ x, ENNReal.ofReal (f (σ,x)) ∂κ σ) =
      ENNReal.ofReal (h⁻¹ * ∫ σ in a..(a+h), ∫ x, f (σ,x) ∂κ σ) := by
  have := F.markov
  have hb (p) : ‖f p‖ ≤ 1 := by rw [Real.norm_of_nonneg (h0 p)]; exact h1 p
  have e₁ (σ) : (∫⁻ x, ENNReal.ofReal (f (σ,x)) ∂κ σ) = ENNReal.ofReal (∫ x, f (σ,x) ∂κ σ) :=
    (ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound (hf.comp measurable_prodMk_left).aestronglyMeasurable 1
      (ae_of_all _ fun x => hb _)) (ae_of_all _ fun x => h0 _)).symm
  have hm : Measurable fun σ => ∫ x, f (σ,x) ∂κ σ := (hf.stronglyMeasurable.integral_kernel_prod_right').measurable
  have hb' (σ) : ‖∫ x, f (σ,x) ∂κ σ‖ ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := κ σ) (f := fun x => f (σ,x)) (ae_of_all _ fun x => hb (σ,x))
    rwa [probReal_univ,mul_one] at this
  simp_rw [e₁]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ hb'))
    (ae_of_all _ fun σ => integral_nonneg fun x => h0 _),← ENNReal.ofReal_mul (by positivity),
    intervalIntegral.integral_of_le (by linarith)]

/-- After one step the law exceeds the next one nowhere by more than the toll. -/
theorem drift (F : Field κ π u) (Sh : Shifts ε A M G) (hh : 0 < h) (hΔ : 0 < Δ) (ha : 0 ≤ a) {S : Set (Fin m → ℝ)} (hS : MeasurableSet S) :
    (lot κ π u G h a).map (fun p => p.1 + Δ • p.2) S ≤ (lot κ π u G h (a+Δ)).fst S + toll κ u A M Δ h a := by
  have := F.markov
  let φ : (Fin m → ℝ) → ℝ := S.indicator 1
  have hφ : Measurable φ := measurable_one.indicator hS
  have hφb (y) : |φ y| ≤ 1 := by
    by_cases hy : y ∈ S
    · simp [φ,indicator_of_mem hy]
    · simp [φ,indicator_of_notMem hy]
  obtain ⟨hf,hf1,hfA,hfM⟩ := Sh.smooth φ hφ hφb
  let f := soften G φ
  have hf0 (y) : 0 ≤ f y := integral_nonneg fun z => indicator_nonneg (fun _ _ => zero_le_one) _
  have hf1' (y) : f y ≤ 1 := (le_abs_self _).trans (hf1 y)
  have hfm : Measurable f := hf.continuous.measurable
  have hA := Sh.a0
  have hM := Sh.m0
  -- the two probabilities as real integrals
  have hg : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) => p.1 + Δ • p.2 := measurable_fst.add (measurable_snd.const_smul Δ)
  have hPm : Measurable fun p : ℝ × X => f (π p.2 + Δ • u p) := hfm.comp ((F.pmeas.comp measurable_snd).add (F.umeas.const_smul Δ))
  have hNm : Measurable fun p : ℝ × X => f (π p.2) := hfm.comp (F.pmeas.comp measurable_snd)
  have e₁ : (lot κ π u G h a).map (fun p => p.1 + Δ • p.2) S =
      ENNReal.ofReal (h⁻¹ * ∫ σ in a..(a+h), ∫ x, f (π x + Δ • u (σ,x)) ∂κ σ) := by
    rw [← ofReal_mean F hPm (fun _ => hf0 _) (fun _ => hf1' _) hh,← lintegral_indicator_one hS,lintegral_map (measurable_one.indicator hS) hg,
      lot_lintegral F Sh (H := fun p => S.indicator 1 (p.1 + Δ • p.2)) ((measurable_one.indicator hS).comp hg) hh]
    congr 1
    refine lintegral_congr fun σ => lintegral_congr fun x => ?_
    rw [← soft_mass Sh hS]
    refine lintegral_congr fun z => ?_
    exact congrArg _ (add_right_comm _ _ _)
  have e₂ : (lot κ π u G h (a+Δ)).fst S = ENNReal.ofReal (h⁻¹ * ∫ σ in (a+Δ)..(a+Δ+h), ∫ x, f (π x) ∂κ σ) := by
    rw [← ofReal_mean F hNm (fun _ => hf0 _) (fun _ => hf1' _) hh,← lintegral_indicator_one hS]
    unfold Measure.fst
    rw [lintegral_map (measurable_one.indicator hS) measurable_fst,
      lot_lintegral F Sh (H := fun p => S.indicator 1 p.1) ((measurable_one.indicator hS).comp measurable_fst) hh]
    congr 1
    refine lintegral_congr fun σ => lintegral_congr fun x => ?_
    exact soft_mass Sh hS (π x)
  -- the speed
  let b (σ : ℝ) := (rush κ u σ).toReal
  let R (σ : ℝ) := (rest κ u A M Δ σ).toReal
  let k (σ : ℝ) := ∫ x, fderiv ℝ f (π x) (u (σ,x)) ∂κ σ
  have hbfin : ∀ᵐ σ, rush κ u σ < ⊤ := ae_lt_top (rush_meas F) F.fin.ne
  have hrfin : (∫⁻ σ, rest κ u A M Δ σ) < ⊤ := by
    refine (lintegral_mono fun σ => rest_le Sh σ).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top F.fin
  have hbi : Integrable b := integrable_toReal_of_lintegral_ne_top (rush_meas F).aemeasurable F.fin.ne
  have hRi : Integrable R := integrable_toReal_of_lintegral_ne_top (rest_meas F).aemeasurable hrfin.ne
  have hui {σ} (hσ : rush κ u σ < ⊤) : Integrable (fun x => ‖u (σ,x)‖) (κ σ) := by
    refine ⟨(F.umeas.comp measurable_prodMk_left).norm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => norm_nonneg _)]
    exact hσ
  have hbv {σ} (hσ : rush κ u σ < ⊤) : b σ = ∫ x, ‖u (σ,x)‖ ∂κ σ := by
    simp only [b,rush]
    rw [← ofReal_integral_eq_lintegral_ofReal (hui hσ) (ae_of_all _ fun _ => norm_nonneg _),ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
  have hdm : Measurable fun p : ℝ × X => fderiv ℝ f (π p.2) (u p) := by
    have h₁ : Continuous fun q : (Fin m → ℝ) × (Fin m → ℝ) => fderiv ℝ f q.1 q.2 :=
      ((hf.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd
    exact h₁.measurable.comp ((F.pmeas.comp measurable_snd).prodMk F.umeas)
  have hdb (σ x) : ‖fderiv ℝ f (π x) (u (σ,x))‖ ≤ A * ‖u (σ,x)‖ := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hfA _) (norm_nonneg _))
  have hdi {σ} (hσ : rush κ u σ < ⊤) : Integrable (fun x => fderiv ℝ f (π x) (u (σ,x))) (κ σ) :=
    ((hui hσ).const_mul A).mono' (hdm.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun x => hdb σ x)
  have hkb : ∀ᵐ σ, |k σ| ≤ A * b σ := by
    filter_upwards [hbfin] with σ hσ
    rw [hbv hσ,← integral_const_mul]
    exact norm_integral_le_of_norm_le ((hui hσ).const_mul A) (ae_of_all _ fun x => hdb σ x)
  have hkm : Measurable k := (hdm.stronglyMeasurable.integral_kernel_prod_right').measurable
  have hki : Integrable k := (hbi.const_mul A).mono' hkm.aestronglyMeasurable hkb
  have bounded {g : ℝ × X → ℝ} (hg : Measurable g) (h0 : ∀ p, 0 ≤ g p) (h1 : ∀ p, g p ≤ 1) (s t : ℝ) :
      IntervalIntegrable (fun σ => ∫ x, g (σ,x) ∂κ σ) volume s t := by
    refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun (hg.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable
      (ae_of_all _ fun σ => ?_)
    have := norm_integral_le_of_norm_le_const (μ := κ σ) (f := fun x => g (σ,x)) (C := 1)
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (h0 _)]; exact h1 _)
    rw [probReal_univ,mul_one] at this
    simpa using this
  have hcore := window_shift (N := fun σ => ∫ x, f (π x) ∂κ σ) (k := k) (P := fun σ => ∫ x, f (π x + Δ • u (σ,x)) ∂κ σ)
    (r := fun σ => Δ * R σ) (b := b) (a := a) (h := h) hA hΔ.le hh.le ha (bounded hNm (fun _ => hf0 _) fun _ => hf1' _) hki
    (bounded hPm (fun _ => hf0 _) (fun _ => hf1' _) _ _) (hRi.const_mul Δ) hbi (fun _ => ENNReal.toReal_nonneg)
    (fun s t hs hst => by
      rw [intervalIntegral.integral_of_le hst]
      exact F.eq f hf ⟨max 1 A,fun y => ⟨(hf1 y).trans (le_max_left _ _),(hfA y).trans (le_max_right _ _)⟩⟩ s t hs hst) hkb ?_
  · rw [e₁,e₂]
    have hRr : ENNReal.ofReal (∫ σ in a..(a+h), R σ) = ∫⁻ σ in Ioc a (a+h), rest κ u A M Δ σ := by
      rw [intervalIntegral.integral_of_le (by linarith),ofReal_integral_eq_lintegral_ofReal hRi.restrict (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [ae_lt_top (rest_meas F) hrfin.ne] with σ hσ
      exact ENNReal.ofReal_toReal hσ.ne
    have hbr (s : ℝ) : ENNReal.ofReal (∫ σ in s..(s+Δ), b σ) = ∫⁻ σ in Ioc s (s+Δ), rush κ u σ := by
      rw [intervalIntegral.integral_of_le (by linarith),ofReal_integral_eq_lintegral_ofReal hbi.restrict (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hbfin] with σ hσ
      exact ENNReal.ofReal_toReal hσ.ne
    have nR : 0 ≤ ∫ σ in a..(a+h), R σ := intervalIntegral.integral_nonneg (by linarith) fun _ _ => ENNReal.toReal_nonneg
    have nb (s : ℝ) : 0 ≤ ∫ σ in s..(s+Δ), b σ := intervalIntegral.integral_nonneg (by linarith) fun _ _ => ENNReal.toReal_nonneg
    have nN : 0 ≤ ∫ σ in (a+Δ)..(a+Δ+h), ∫ x, f (π x) ∂κ σ :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => integral_nonneg fun _ => hf0 _
    unfold toll
    rw [← hRr,← hbr a,← hbr (a+h),← ENNReal.ofReal_add (nb _) (nb _),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (add_nonneg (nb _) (nb _))),
      ← ENNReal.ofReal_add (by positivity) (add_nonneg (by positivity) (mul_nonneg (by positivity) (add_nonneg (nb _) (nb _))))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hh' : 0 ≤ h⁻¹ := by positivity
    refine (mul_le_mul_of_nonneg_left hcore hh').trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul]
    ring
  · filter_upwards [hbfin,ae_lt_top (rest_meas F) hrfin.ne] with σ hσ hσ'
    let q (x : X) := min (2*A*‖u (σ,x)‖) (M*Δ*‖u (σ,x)‖^2)
    have hq0 (x) : 0 ≤ q x := le_min (by positivity) (by positivity)
    have hqm : Measurable q := ((F.umeas.comp measurable_prodMk_left).norm.const_mul (2*A)).min
      (((F.umeas.comp measurable_prodMk_left).norm.pow_const 2).const_mul (M*Δ))
    have hqi : Integrable q (κ σ) := ((hui hσ).const_mul (2*A)).mono' hqm.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hq0 x)]; exact min_le_left _ _)
    have hR : R σ = ∫ x, q x ∂κ σ := by
      simp only [R,rest]
      rw [← ofReal_integral_eq_lintegral_ofReal hqi (ae_of_all _ hq0),ENNReal.toReal_ofReal (integral_nonneg hq0)]
    have iN : Integrable (fun x => f (π x)) (κ σ) := Integrable.of_bound (hfm.comp F.pmeas).aestronglyMeasurable 1 (ae_of_all _ fun x => hf1 _)
    have iP : Integrable (fun x => f (π x + Δ • u (σ,x))) (κ σ) :=
      Integrable.of_bound (hPm.comp measurable_prodMk_left).aestronglyMeasurable 1 (ae_of_all _ fun x => hf1 _)
    have iS : Integrable (fun x => f (π x) + Δ * fderiv ℝ f (π x) (u (σ,x))) (κ σ) := iN.add ((hdi hσ).const_mul Δ)
    calc (∫ x, f (π x + Δ • u (σ,x)) ∂κ σ) ≤ ∫ x, (f (π x) + Δ * fderiv ℝ f (π x) (u (σ,x)) + Δ * q x) ∂κ σ := by
          refine integral_mono iP (iS.add (hqi.const_mul Δ)) fun x => ?_
          have h₁ := (le_abs_self _).trans (hfM (π x) (Δ • u (σ,x)))
          rw [map_smul,smul_eq_mul,norm_smul,Real.norm_of_nonneg hΔ.le] at h₁
          have h₂ : min (2*A*(Δ*‖u (σ,x)‖)) (M*(Δ*‖u (σ,x)‖)^2) = Δ * q x := by
            simp only [q]; rw [mul_min_of_nonneg _ _ hΔ.le]; congr 1 <;> ring
          rw [h₂] at h₁
          change f (π x + Δ • u (σ,x)) ≤ _
          change f (π x + Δ • u (σ,x)) - f (π x) - _ ≤ _ at h₁
          linarith
      _ = (∫ x, f (π x) ∂κ σ) + Δ * k σ + Δ * R σ := by
          rw [integral_add iS (hqi.const_mul Δ),integral_add iN ((hdi hσ).const_mul Δ),integral_const_mul,integral_const_mul,hR]

end lot

end Kinetic.Super.Flow
end
