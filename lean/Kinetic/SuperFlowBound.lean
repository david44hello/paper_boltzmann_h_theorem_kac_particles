module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SuperFlowPath
public import Kinetic.SuperFlowSums

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology NNReal
namespace Kinetic.Super.Flow

variable {m : ℕ} {Ω : Type} {X : Type*} [MeasurableSpace X] {κ : ProbabilityTheory.Kernel ℝ X} {π : X → Fin m → ℝ}
  {u : ℝ × X → Fin m → ℝ} {G : Measure (Fin m → ℝ)} {A M ε Δ : ℝ} {K N : ℕ} {e : ℕ → ℝ≥0∞} [MeasurableSpace Ω] {ρ : Measure Ω}
  {Y v : ℕ → Ω → Fin m → ℝ} {B : ℕ → Set Ω}

theorem slots (hΔ : 0 ≤ Δ) {p q : ℕ} (hpq : p ≤ q) (f : ℝ → ℝ≥0∞) :
    (∫⁻ σ in Ioc ((p:ℝ)*Δ) ((q:ℝ)*Δ), f σ) ≤ ∑ i ∈ Finset.Ico p q, ∫⁻ σ in slot Δ i, f σ := (cells f hΔ hpq).ge

/-- The speed of one component. -/
theorem speed_final (F : Field κ π u) (Sh : Shifts ε A M G) (hΔ : 0 < Δ) (hK : 0 < K)
    (C : Chain (fun i => lot κ π u G (K*Δ) (i*Δ)) Δ e N ρ Y v B) {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ N) {s t : ℝ}
    (hs : (p:ℝ)*Δ ≤ s) (ht : t ≤ (q:ℝ)*Δ) (i : Fin m) :
    (∫⁻ ω, (∫⁻ τ in Ioc s t, ENNReal.ofReal |velo Δ N v ω τ i|) ∂ρ) ≤
      ∫⁻ σ in Ioc ((p:ℝ)*Δ) (((q+K : ℕ):ℝ)*Δ), ∫⁻ x, ENNReal.ofReal |u (σ,x) i| ∂κ σ := by
  have := Sh.prob
  have hm : Measurable fun y : Fin m → ℝ => ENNReal.ofReal |y i| := ((measurable_pi_apply i).abs).ennreal_ofReal
  refine (velo_mean hΔ C hq hs ht (H := fun y => ENNReal.ofReal |y i|) hm (by simp) (slots hΔ.le hpq)).trans ?_
  exact gather F Sh hΔ hK C hpq hq (H := fun _ p => ENNReal.ofReal |p.2 i|) (fun _ => hm.comp measurable_snd)
    (fun _ σ _ => by simp) (windows _ hΔ.le K p q hpq)

/-- The norm of the velocity, step by step. -/
theorem norm_steps (F : Field κ π u) (Sh : Shifts ε A M G) (hΔ : 0 < Δ) (hK : 0 < K)
    (C : Chain (fun i => lot κ π u G (K*Δ) (i*Δ)) Δ e N ρ Y v B) {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ N) :
    (∑ l ∈ Finset.Ico p q, ENNReal.ofReal Δ * ∫⁻ ω, ENNReal.ofReal ‖v l ω‖ ∂ρ) ≤
      ∫⁻ σ in Ioc ((p:ℝ)*Δ) (((q+K : ℕ):ℝ)*Δ), rush κ u σ := by
  have := Sh.prob
  have hm : Measurable fun y : Fin m → ℝ => ENNReal.ofReal ‖y‖ := measurable_norm.ennreal_ofReal
  rw [Finset.sum_congr rfl fun l hl => by
    rw [good_part C ((Finset.mem_Ico.mp hl).2.trans_le hq) (H := fun y => ENNReal.ofReal ‖y‖) (by simp)]]
  exact gather F Sh hΔ hK C hpq hq (H := fun _ p => ENNReal.ofReal ‖p.2‖) (fun _ => hm.comp measurable_snd)
    (fun _ σ _ => by simp [rush]) (windows _ hΔ.le K p q hpq)

/-- The sum of the tolls. -/
theorem toll_sum (hA : 0 ≤ A) (hΔ : 0 < Δ) (hK : 0 < K) (N : ℕ) :
    (∑ i ∈ Finset.range N, toll κ u A M Δ (K*Δ) (i*Δ)) ≤ (∫⁻ σ, rest κ u A M Δ σ) + ENNReal.ofReal (2*A/K) * ∫⁻ σ, rush κ u σ := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have e₁ : Δ/((K:ℝ)*Δ) = (K:ℝ)⁻¹ := by field_simp
  have hc : ENNReal.ofReal (K:ℝ)⁻¹ * K = 1 := by
    rw [← ENNReal.ofReal_natCast K,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hK'.ne',ENNReal.ofReal_one]
  unfold toll
  rw [e₁,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,Finset.range_eq_Ico]
  have full (f : ℝ → ℝ≥0∞) (s : Set ℝ) : (∫⁻ σ in s, f σ) ≤ ∫⁻ σ, f σ := setLIntegral_le_lintegral s f
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_right (windows _ hΔ.le K 0 N (Nat.zero_le N)) _).trans ?_
    rw [← mul_assoc,hc,one_mul]
    exact full _ _
  · have h₁ : (∑ i ∈ Finset.Ico 0 N, ∫⁻ σ in Ioc ((i:ℝ)*Δ) ((i:ℝ)*Δ+Δ), rush κ u σ) ≤ ∫⁻ σ, rush κ u σ := by
      have : ∀ i ∈ Finset.Ico 0 N, (∫⁻ σ in Ioc ((i:ℝ)*Δ) ((i:ℝ)*Δ+Δ), rush κ u σ) = ∫⁻ σ in Ioc ((i:ℝ)*Δ) (((i+1 : ℕ):ℝ)*Δ), rush κ u σ :=
        fun i _ => by rw [show ((i+1 : ℕ):ℝ)*Δ = (i:ℝ)*Δ+Δ by push_cast; ring]
      rw [Finset.sum_congr rfl this,cells _ hΔ.le (Nat.zero_le N)]
      exact full _ _
    have h₂ : (∑ i ∈ Finset.Ico 0 N, ∫⁻ σ in Ioc ((i:ℝ)*Δ+K*Δ) ((i:ℝ)*Δ+K*Δ+Δ), rush κ u σ) ≤ ∫⁻ σ, rush κ u σ := by
      have : ∀ i ∈ Finset.Ico 0 N, (∫⁻ σ in Ioc ((i:ℝ)*Δ+K*Δ) ((i:ℝ)*Δ+K*Δ+Δ), rush κ u σ) =
          ∫⁻ σ in Ioc (((i+K : ℕ):ℝ)*Δ) (((i+K+1 : ℕ):ℝ)*Δ), rush κ u σ :=
        fun i _ => by rw [show ((i+K : ℕ):ℝ)*Δ = (i:ℝ)*Δ+K*Δ by push_cast; ring,show ((i+K+1 : ℕ):ℝ)*Δ = (i:ℝ)*Δ+K*Δ+Δ by push_cast; ring]
      rw [Finset.sum_congr rfl this,Finset.sum_Ico_add' (fun j : ℕ => ∫⁻ σ in Ioc ((j:ℝ)*Δ) (((j+1 : ℕ):ℝ)*Δ), rush κ u σ) 0 N K,
        cells _ hΔ.le (by omega)]
      exact full _ _
    refine (mul_le_mul_right (add_le_add h₁ h₂) _).trans (le_of_eq ?_)
    rw [← two_mul,← mul_assoc]
    congr 1
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring

/-- The velocity against a function that is nearly Lipschitz continuous. -/
theorem near_final (F : Field κ π u) (Sh : Shifts ε A M G) (hΔ : 0 < Δ) (hK : 0 < K)
    (C : Chain (fun i => lot κ π u G (K*Δ) (i*Δ)) Δ e N ρ Y v B) {g : ℝ × (Fin m → ℝ) → ℝ} (hg : Measurable g) {D η₁ L : ℝ}
    (hD : ∀ z, |g z| ≤ D) (hL0 : 0 ≤ L) (hη₁ : 0 ≤ η₁) (hL : ∀ a b, |g a - g b| ≤ η₁ + L * dist a b) {E : ℝ≥0∞}
    (hE : ∀ l < N, ρ (B l)ᶜ ≤ E) (i : Fin m) (hε : 0 ≤ ε) :
    (∫⁻ ω, (∫⁻ τ in Ioc 0 ((N:ℝ)*Δ), ENNReal.ofReal |velo Δ N v ω τ i - g (τ,curve Δ N Y v ω τ)|) ∂ρ) ≤
      (∫⁻ σ in Ioc 0 (((N+K : ℕ):ℝ)*Δ), ((∫⁻ x, ENNReal.ofReal |u (σ,x) i - g (σ,π x)| ∂κ σ) + ENNReal.ofReal (η₁ + L*(K*Δ+ε)))) +
        (N * (ENNReal.ofReal Δ * ENNReal.ofReal (η₁+L*Δ)) + ENNReal.ofReal (L*Δ) * (∫⁻ σ, rush κ u σ) +
          N * (ENNReal.ofReal Δ * (ENNReal.ofReal D * E))) := by
  have := Sh.prob
  have := F.markov
  have := C.prob
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD (0,0))
  let H (l : ℕ) (p : (Fin m → ℝ) × (Fin m → ℝ)) : ℝ≥0∞ := ENNReal.ofReal |p.2 i - g ((l:ℝ)*Δ,p.1)|
  have hH (l) : Measurable (H l) := ((((measurable_pi_apply i).comp measurable_snd).sub (hg.comp (measurable_const.prodMk measurable_fst))).abs).ennreal_ofReal
  have hHω (l) : Measurable fun ω => H l (Y l ω,v l ω) := (hH l).comp ((C.ymeas l).prodMk (C.vmeas l))
  let c₁ := ENNReal.ofReal (η₁+L*Δ)
  let c₂ := ENNReal.ofReal (L*Δ)
  let bound (l : ℕ) (ω : Ω) : ℝ≥0∞ := (B l).indicator (fun ω => H l (Y l ω,v l ω)) ω + (c₁ + c₂ * ENNReal.ofReal ‖v l ω‖ +
    (B l)ᶜ.indicator (fun _ => ENNReal.ofReal D) ω)
  have hnv (l) : Measurable fun ω => ENNReal.ofReal ‖v l ω‖ := (C.vmeas l).norm.ennreal_ofReal
  have hpoint {l : ℕ} (hl : l < N) (ω : Ω) {τ : ℝ} (hτ : τ ∈ slot Δ l) :
      ENNReal.ofReal |velo Δ N v ω τ i - g (τ,curve Δ N Y v ω τ)| ≤ bound l ω := by
    rw [velo_slot hΔ hl ω hτ]
    have hτ' : (l:ℝ)*Δ < τ ∧ τ ≤ ((l+1 : ℕ):ℝ)*Δ := hτ
    have hstep : τ - (l:ℝ)*Δ ≤ Δ := by have := hτ'.2; push_cast at this; linarith
    by_cases hb : ω ∈ B l
    · simp only [bound]
      rw [indicator_of_mem hb,indicator_of_notMem (show ω ∉ (B l)ᶜ from fun h => h hb),add_zero]
      have hd : dist (τ,curve Δ N Y v ω τ) ((l:ℝ)*Δ,Y l ω) ≤ Δ + Δ*‖v l ω‖ := by
        rw [Prod.dist_eq,curve_slot hΔ C.move hl ω hτ'.1.le hτ'.2]
        refine max_le ?_ ?_
        · rw [Real.dist_eq,abs_of_pos (by linarith)]
          have := mul_nonneg hΔ.le (norm_nonneg (v l ω)); linarith
        · rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by linarith)]
          have := mul_le_mul_of_nonneg_right hstep (norm_nonneg (v l ω)); linarith
      have h₁ : |v l ω i - g (τ,curve Δ N Y v ω τ)| ≤ |v l ω i - g ((l:ℝ)*Δ,Y l ω)| + ((η₁+L*Δ) + L*Δ*‖v l ω‖) := by
        have a₁ := hL ((l:ℝ)*Δ,Y l ω) (τ,curve Δ N Y v ω τ)
        rw [dist_comm] at a₁
        have a₂ := mul_le_mul_of_nonneg_left hd hL0
        have a₃ := abs_sub_le (v l ω i) (g ((l:ℝ)*Δ,Y l ω)) (g (τ,curve Δ N Y v ω τ))
        linarith
      refine (ENNReal.ofReal_le_ofReal h₁).trans ?_
      rw [ENNReal.ofReal_add (abs_nonneg _) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity)]
    · simp only [bound]
      rw [indicator_of_notMem hb,indicator_of_mem (show ω ∈ (B l)ᶜ from hb),C.rest l hl ω hb,Pi.zero_apply,zero_sub,abs_neg]
      exact (ENNReal.ofReal_le_ofReal (hD _)).trans (le_add_self.trans le_add_self)
  have hbm (l) : Measurable (bound l) := ((hHω l).indicator (C.bmeas l)).add ((measurable_const.add ((hnv l).const_mul c₂)).add
    (measurable_const.indicator (C.bmeas l).compl))
  have h0 : (((0:ℕ):ℝ))*Δ = 0 := by simp
  calc _ ≤ ∫⁻ ω, ∑ l ∈ Finset.Ico 0 N, ENNReal.ofReal Δ * bound l ω ∂ρ := by
        refine lintegral_mono fun ω => ?_
        have h₁ := slots (Δ := Δ) hΔ.le (Nat.zero_le N) fun τ => ENNReal.ofReal |velo Δ N v ω τ i - g (τ,curve Δ N Y v ω τ)|
        rw [h0] at h₁
        refine h₁.trans (Finset.sum_le_sum fun l hl => ?_)
        refine (setLIntegral_mono' measurableSet_Ioc fun τ hτ => hpoint (Finset.mem_Ico.mp hl).2 ω hτ).trans ?_
        have e₂ : (∫⁻ _ in slot Δ l, bound l ω) = ENNReal.ofReal Δ * bound l ω := by rw [setLIntegral_const,slot_len,mul_comm]
        exact e₂.le
    _ = ∑ l ∈ Finset.Ico 0 N, ENNReal.ofReal Δ * ∫⁻ ω, bound l ω ∂ρ := by
        rw [lintegral_finsetSum (f := fun l ω => ENNReal.ofReal Δ * bound l ω) _ fun l _ => (hbm l).const_mul _]
        exact Finset.sum_congr rfl fun l _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ∑ l ∈ Finset.Ico 0 N, (ENNReal.ofReal Δ * (∫⁻ ω in B l, H l (Y l ω,v l ω) ∂ρ) + (ENNReal.ofReal Δ * c₁ +
          c₂ * (ENNReal.ofReal Δ * ∫⁻ ω, ENNReal.ofReal ‖v l ω‖ ∂ρ) + ENNReal.ofReal Δ * (ENNReal.ofReal D * ρ (B l)ᶜ))) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [bound]
        rw [lintegral_add_left ((hHω l).indicator (C.bmeas l)),lintegral_indicator (C.bmeas l),
          lintegral_add_left (f := fun ω => c₁ + c₂ * ENNReal.ofReal ‖v l ω‖) (measurable_const.add ((hnv l).const_mul c₂)),
          lintegral_add_left (f := fun _ => c₁) measurable_const,
          lintegral_const,measure_univ,mul_one,lintegral_const_mul _ (hnv l),lintegral_indicator_const (C.bmeas l).compl]
        ring
    _ = (∑ l ∈ Finset.Ico 0 N, ENNReal.ofReal Δ * (∫⁻ ω in B l, H l (Y l ω,v l ω) ∂ρ)) + (N * (ENNReal.ofReal Δ * c₁) +
          c₂ * (∑ l ∈ Finset.Ico 0 N, ENNReal.ofReal Δ * ∫⁻ ω, ENNReal.ofReal ‖v l ω‖ ∂ρ) +
          ∑ l ∈ Finset.Ico 0 N, ENNReal.ofReal Δ * (ENNReal.ofReal D * ρ (B l)ᶜ)) := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_const,Nat.card_Ico,
          Nat.sub_zero,nsmul_eq_mul]
    _ ≤ _ := by
        refine add_le_add ?_ (add_le_add (add_le_add le_rfl (mul_le_mul_right ?_ _)) ?_)
        · have h₁ := gather F Sh hΔ hK C (Nat.zero_le N) le_rfl (H := H) hH
            (f := fun σ => (∫⁻ x, ENNReal.ofReal |u (σ,x) i - g (σ,π x)| ∂κ σ) + ENNReal.ofReal (η₁ + L*(K*Δ+ε))) ?_
            (windows _ hΔ.le K 0 N (Nat.zero_le N))
          · rw [h0] at h₁; exact h₁
          intro l σ hσ
          have hc0 : 0 ≤ η₁ + L*(K*Δ+ε) := by positivity
          calc _ ≤ ∫⁻ x, (ENNReal.ofReal |u (σ,x) i - g (σ,π x)| + ENNReal.ofReal (η₁ + L*(K*Δ+ε))) ∂κ σ := by
                refine lintegral_mono fun x => ?_
                have : (∫⁻ z, H l (π x + z,u (σ,x)) ∂G) ≤ ∫⁻ _, (ENNReal.ofReal |u (σ,x) i - g (σ,π x)| + ENNReal.ofReal (η₁ + L*(K*Δ+ε))) ∂G := by
                  refine lintegral_mono_ae ?_
                  filter_upwards [Sh.small] with z hz
                  rw [← ENNReal.ofReal_add (abs_nonneg _) hc0]
                  refine ENNReal.ofReal_le_ofReal ?_
                  have a₁ := hL (σ,π x) ((l:ℝ)*Δ,π x + z)
                  have a₂ : dist (σ,π x) ((l:ℝ)*Δ,π x + z) ≤ K*Δ+ε := by
                    rw [Prod.dist_eq]
                    refine max_le ?_ ?_
                    · rw [Real.dist_eq,abs_of_pos (by linarith [hσ.1])]; linarith [hσ.2]
                    · rw [dist_self_add_right]; linarith [mul_nonneg (Nat.cast_nonneg K) hΔ.le]
                  have a₃ := mul_le_mul_of_nonneg_left a₂ hL0
                  have a₄ := abs_sub_le (u (σ,x) i) (g (σ,π x)) (g ((l:ℝ)*Δ,π x + z))
                  change |u (σ,x) i - g ((l:ℝ)*Δ,π x + z)| ≤ _
                  linarith
                rwa [lintegral_const,measure_univ,mul_one] at this
            _ = _ := by rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
        · exact (norm_steps F Sh hΔ hK C (Nat.zero_le N) le_rfl).trans (setLIntegral_le_lintegral _ _)
        · calc _ ≤ ∑ _ ∈ Finset.Ico 0 N, ENNReal.ofReal Δ * (ENNReal.ofReal D * E) :=
                Finset.sum_le_sum fun l hl => mul_le_mul_right (mul_le_mul_right (hE l (Finset.mem_Ico.mp hl).2) _) _
            _ = _ := by rw [Finset.sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul]

/-- The mean of a smooth function changes little in a short time. -/
theorem mean_slow (F : Field κ π u) {ψ : (Fin m → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ) (h1 : ∀ y, |ψ y| ≤ 1) (hA : ∀ y, ‖fderiv ℝ ψ y‖ ≤ A)
    (hA0 : 0 ≤ A) {lo hi W : ℝ} (hlo : 0 ≤ lo) (hW : (∫⁻ σ in Ioc lo hi, rush κ u σ) ≤ ENNReal.ofReal W) (hW0 : 0 ≤ W) {s t : ℝ}
    (hs : lo ≤ s) (hst : s ≤ t) (ht : t ≤ hi) : |(∫ x, ψ (π x) ∂κ t) - ∫ x, ψ (π x) ∂κ s| ≤ A * W := by
  rw [F.eq ψ hψ ⟨max 1 A,fun y => ⟨(h1 y).trans (le_max_left _ _),(hA y).trans (le_max_right _ _)⟩⟩ s t (hlo.trans hs) hst]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  calc _ ≤ ∫⁻ τ in Ioc s t, ENNReal.ofReal A * rush κ u τ := by
        refine lintegral_mono fun τ => ?_
        refine (ENNReal.ofReal_le_ofReal (norm_integral_le_lintegral_norm _)).trans (ENNReal.ofReal_toReal_le.trans ?_)
        unfold rush
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul hA0]
        exact ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _)))
    _ = ENNReal.ofReal A * ∫⁻ τ in Ioc s t, rush κ u τ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal W := mul_le_mul_right ((lintegral_mono_set (Ioc_subset_Ioc hs ht)).trans hW) _
    _ = _ := (ENNReal.ofReal_mul hA0).symm

/-- The law of the curve at any time. -/
theorem law_final (F : Field κ π u) (Sh : Shifts ε A M G) (hΔ : 0 < Δ) (hK : 0 < K)
    (C : Chain (fun i => lot κ π u G (K*Δ) (i*Δ)) Δ e N ρ Y v B) {l : ℕ} (hl : l < N) {t : ℝ} (h₁ : (l:ℝ)*Δ ≤ t)
    (h₂ : t ≤ ((l+1 : ℕ):ℝ)*Δ) {φ : (Fin m → ℝ) → ℝ} (hb : ∀ y, |φ y| ≤ 1) (hφ : LipschitzWith 1 φ) {W E : ℝ} (hW0 : 0 ≤ W)
    (hW : (∫⁻ σ in Ioc ((l:ℝ)*Δ) (((l+1+K : ℕ):ℝ)*Δ), rush κ u σ) ≤ ENNReal.ofReal W) (hE : (ρ (B l)ᶜ).toReal ≤ E) :
    |(∫ ω, φ (curve Δ N Y v ω t) ∂ρ) - ∫ x, φ (π x) ∂κ t| ≤ W + (A*W + ε) + 2*E := by
  have := Sh.prob
  have := F.markov
  have := C.prob
  have hφm : Measurable φ := hφ.continuous.measurable
  have hlip (a b) : |φ a - φ b| ≤ ‖a-b‖ := by
    have := hφ.dist_le_mul a b
    rwa [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm] at this
  have hcm : Measurable fun ω => curve Δ N Y v ω t := (curve_meas C.ymeas C.vmeas).comp measurable_prodMk_right
  have i₁ : Integrable (fun ω => φ (curve Δ N Y v ω t)) ρ := Integrable.of_bound (hφm.comp hcm).aestronglyMeasurable 1 (ae_of_all _ fun _ => hb _)
  have i₂ : Integrable (fun ω => φ (Y l ω)) ρ := Integrable.of_bound (hφm.comp (C.ymeas l)).aestronglyMeasurable 1 (ae_of_all _ fun _ => hb _)
  have hstep : t - (l:ℝ)*Δ ≤ Δ := by push_cast at h₂; linarith
  have b₁ : |(∫ ω, φ (curve Δ N Y v ω t) ∂ρ) - ∫ ω, φ (Y l ω) ∂ρ| ≤ W := by
    rw [← integral_sub i₁ i₂,← Real.norm_eq_abs]
    refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal hW0 (le_trans ?_ hW))
    have h₃ := norm_steps F Sh hΔ hK C (Nat.le_succ l) hl
    rw [Nat.Ico_succ_singleton,Finset.sum_singleton,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h₃
    refine le_trans (lintegral_mono fun ω => ?_) h₃
    rw [← ENNReal.ofReal_mul hΔ.le]
    refine ENNReal.ofReal_le_ofReal ((hlip _ _).trans ?_)
    rw [curve_slot hΔ C.move hl ω h₁ h₂,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
  obtain ⟨hs,hs1,hsA,-⟩ := Sh.smooth φ hφm hb
  have hsm : Measurable (soften G φ) := hs.continuous.measurable
  have b₂ : |(∫ x, soften G φ (π x) ∂κ t) - ∫ x, φ (π x) ∂κ t| ≤ ε := by
    have j₁ : Integrable (fun x => soften G φ (π x)) (κ t) := Integrable.of_bound (hsm.comp F.pmeas).aestronglyMeasurable 1 (ae_of_all _ fun _ => hs1 _)
    have j₂ : Integrable (fun x => φ (π x)) (κ t) := Integrable.of_bound (hφm.comp F.pmeas).aestronglyMeasurable 1 (ae_of_all _ fun _ => hb _)
    rw [← integral_sub j₁ j₂]
    have h₃ (y : Fin m → ℝ) : |soften G φ y - φ y| ≤ ε := by
      have k₁ : Integrable (fun z => φ (y+z)) G := Integrable.of_bound (hφm.comp (measurable_const_add y)).aestronglyMeasurable 1 (ae_of_all _ fun _ => hb _)
      have e₁ : soften G φ y - φ y = ∫ z, (φ (y+z) - φ y) ∂G := by
        rw [integral_sub k₁ (integrable_const _)]; simp [soften]
      rw [e₁]
      have := norm_integral_le_of_norm_le_const (μ := G) (f := fun z => φ (y+z) - φ y) (C := ε) (Sh.small.mono fun z hz => by
        have := hlip (y+z) y
        rw [add_sub_cancel_left] at this
        exact this.trans hz)
      rwa [probReal_univ,mul_one] at this
    have := norm_integral_le_of_norm_le_const (μ := κ t) (f := fun x => soften G φ (π x) - φ (π x)) (C := ε) (ae_of_all _ fun x => h₃ _)
    rwa [probReal_univ,mul_one] at this
  have hl0 : 0 ≤ (l:ℝ)*Δ := by positivity
  have hKΔ : 0 ≤ (K:ℝ)*Δ := by positivity
  have e₀ : ((l+1+K : ℕ):ℝ)*Δ = (l:ℝ)*Δ + Δ + K*Δ := by push_cast; ring
  have b₃ := place_near F Sh hΔ hK C hl.le hφm hb (c := ∫ x, φ (π x) ∂κ t) (d := A*W+ε) fun σ hσ => by
    have h₃ : |(∫ x, soften G φ (π x) ∂κ σ) - ∫ x, soften G φ (π x) ∂κ t| ≤ A*W := by
      rcases le_total σ t with h | h
      · rw [abs_sub_comm]
        exact mean_slow F hs hs1 hsA Sh.a0 hl0 hW hW0 hσ.1.le h (by rw [e₀]; linarith)
      · exact mean_slow F hs hs1 hsA Sh.a0 hl0 hW hW0 h₁ h (by rw [e₀]; linarith [hσ.2])
    have := abs_sub_le (∫ x, soften G φ (π x) ∂κ σ) (∫ x, soften G φ (π x) ∂κ t) (∫ x, φ (π x) ∂κ t)
    linarith
  have := abs_sub_le (∫ ω, φ (curve Δ N Y v ω t) ∂ρ) (∫ ω, φ (Y l ω) ∂ρ) (∫ x, φ (π x) ∂κ t)
  linarith

end Kinetic.Super.Flow
end
