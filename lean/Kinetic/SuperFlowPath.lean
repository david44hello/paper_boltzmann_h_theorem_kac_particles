module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SuperFlowField
public import Kinetic.SuperFlowChain

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology NNReal
namespace Kinetic.Super.Flow

/-! ### Curves from a chain -/

/-- The time that is spent in the interval from `a` to `b` before `t`. -/
def ramp (a b t : ℝ) : ℝ := max 0 (min t b - a)

theorem ramp_cont (a b : ℝ) : Continuous (ramp a b) := continuous_const.max ((continuous_id.min continuous_const).sub continuous_const)

theorem ramp_integral {a b s t : ℝ} (hab : a ≤ b) (hst : s ≤ t) (x : ℝ) :
    (∫ τ in Ioc s t, (Ioc a b).indicator (fun _ => x) τ) = (ramp a b t - ramp a b s) * x := by
  rw [setIntegral_indicator measurableSet_Ioc,setIntegral_const,Ioc_inter_Ioc,Real.volume_real_Ioc,smul_eq_mul]
  congr 1
  simp only [ramp]
  simp only [max_def,min_def]
  split_ifs <;> linarith

variable {m : ℕ} {Ω : Type}

/-- The cell with the number `l`. -/
def slot (Δ : ℝ) (l : ℕ) : Set ℝ := Ioc ((l:ℝ)*Δ) (((l+1 : ℕ):ℝ)*Δ)

theorem slot_len (Δ : ℝ) (l : ℕ) : volume (slot Δ l) = ENNReal.ofReal Δ := by
  rw [slot,Real.volume_Ioc]; congr 1; push_cast; ring

/-- The velocity is constant in each cell. -/
def velo (Δ : ℝ) (N : ℕ) (v : ℕ → Ω → Fin m → ℝ) (ω : Ω) (τ : ℝ) : Fin m → ℝ :=
  ∑ l ∈ Finset.range N, (slot Δ l).indicator (fun _ => v l ω) τ

/-- The curve with this velocity. -/
def curve (Δ : ℝ) (N : ℕ) (Y v : ℕ → Ω → Fin m → ℝ) (ω : Ω) (t : ℝ) : Fin m → ℝ :=
  Y 0 ω + ∑ l ∈ Finset.range N, ramp ((l:ℝ)*Δ) (((l+1 : ℕ):ℝ)*Δ) t • v l ω

section basic
variable {Δ : ℝ} {N : ℕ} {Y v : ℕ → Ω → Fin m → ℝ}

theorem velo_slot (hΔ : 0 < Δ) {l : ℕ} (hl : l < N) (ω : Ω) {τ : ℝ} (hτ : τ ∈ slot Δ l) : velo Δ N v ω τ = v l ω := by
  unfold velo
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_range.mpr hl) fun j _ hj => ?_,indicator_of_mem hτ]
  refine indicator_of_notMem (fun h => hj ?_) _
  simp only [slot,mem_Ioc] at hτ h
  have h₁ : (l:ℝ) < ((j+1 : ℕ):ℝ) := lt_of_mul_lt_mul_right (hτ.1.trans_le h.2) hΔ.le
  have h₂ : (j:ℝ) < ((l+1 : ℕ):ℝ) := lt_of_mul_lt_mul_right (h.1.trans_le hτ.2) hΔ.le
  have h₃ : l < j+1 := by exact_mod_cast h₁
  have h₄ : j < l+1 := by exact_mod_cast h₂
  omega

theorem velo_integral (hΔ : 0 < Δ) (ω : Ω) (i : Fin m) {s t : ℝ} (hst : s ≤ t) :
    IntegrableOn (fun τ => velo Δ N v ω τ i) (Ioc s t) ∧
      curve Δ N Y v ω t i - curve Δ N Y v ω s i = ∫ τ in Ioc s t, velo Δ N v ω τ i := by
  have e (τ) : velo Δ N v ω τ i = ∑ l ∈ Finset.range N, (slot Δ l).indicator (fun _ => v l ω i) τ := by
    unfold velo
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : τ ∈ slot Δ l
    · rw [indicator_of_mem h,indicator_of_mem h]
    · rw [indicator_of_notMem h,indicator_of_notMem h]; rfl
  have hi (l : ℕ) : IntegrableOn ((slot Δ l).indicator fun _ => v l ω i) (Ioc s t) :=
    (integrableOn_const (by simp)).indicator measurableSet_Ioc
  simp_rw [e]
  refine ⟨integrable_finsetSum _ fun l _ => hi l,?_⟩
  rw [integral_finsetSum _ fun l _ => hi l]
  simp only [curve,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,add_sub_add_left_eq_sub]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [slot,ramp_integral (mul_le_mul_of_nonneg_right (by push_cast; linarith) hΔ.le) hst]
  ring

theorem curve_slot (hΔ : 0 < Δ) (hmove : ∀ i < N, ∀ ω, Y (i+1) ω = Y i ω + Δ • v i ω) {l : ℕ} (hl : l < N) (ω : Ω) {t : ℝ}
    (h₁ : (l:ℝ)*Δ ≤ t) (h₂ : t ≤ ((l+1 : ℕ):ℝ)*Δ) : curve Δ N Y v ω t = Y l ω + (t - (l:ℝ)*Δ) • v l ω := by
  have hY : ∀ i ≤ N, Y i ω = Y 0 ω + ∑ j ∈ Finset.range i, Δ • v j ω := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih => intro hi; rw [hmove i (by omega) ω,ih (by omega),Finset.sum_range_succ,add_assoc]
  rw [hY l hl.le,curve,add_assoc]
  congr 1
  have hsplit : Finset.range N = Finset.range (l+1) ∪ Finset.Ico (l+1) N := by
    ext j; simp only [Finset.mem_union,Finset.mem_range,Finset.mem_Ico]; omega
  have hdis : Disjoint (Finset.range (l+1)) (Finset.Ico (l+1) N) := by
    rw [Finset.disjoint_left]; intro j; simp only [Finset.mem_range,Finset.mem_Ico]; omega
  rw [hsplit,Finset.sum_union hdis,Finset.sum_range_succ]
  have z : ∑ j ∈ Finset.Ico (l+1) N, ramp ((j:ℝ)*Δ) (((j+1 : ℕ):ℝ)*Δ) t • v j ω = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : ((l+1 : ℕ):ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    have := mul_le_mul_of_nonneg_right hj' hΔ.le
    have e : ramp ((j:ℝ)*Δ) (((j+1 : ℕ):ℝ)*Δ) t = 0 := max_eq_left (by linarith [min_le_left t (((j+1 : ℕ):ℝ)*Δ)])
    rw [e,zero_smul]
  have c : ramp ((l:ℝ)*Δ) (((l+1 : ℕ):ℝ)*Δ) t = t - (l:ℝ)*Δ := by
    unfold ramp; rw [min_eq_left h₂,max_eq_right (by linarith)]
  rw [z,add_zero,c]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : ((j+1 : ℕ):ℝ) ≤ l := by exact_mod_cast Finset.mem_range.mp hj
  have := mul_le_mul_of_nonneg_right hj' hΔ.le
  have e : ramp ((j:ℝ)*Δ) (((j+1 : ℕ):ℝ)*Δ) t = Δ := by
    unfold ramp
    rw [min_eq_right (by linarith)]
    have : ((j+1 : ℕ):ℝ)*Δ - (j:ℝ)*Δ = Δ := by push_cast; ring
    rw [this,max_eq_right hΔ.le]
  rw [e]

theorem curve_meas [MeasurableSpace Ω] (hY : ∀ i, Measurable (Y i)) (hv : ∀ i, Measurable (v i)) : Measurable (Function.uncurry (curve Δ N Y v)) := by
  have : Function.uncurry (curve Δ N Y v) = fun p : Ω × ℝ => Y 0 p.1 + ∑ l ∈ Finset.range N, ramp ((l:ℝ)*Δ) (((l+1 : ℕ):ℝ)*Δ) p.2 • v l p.1 := rfl
  rw [this]
  exact ((hY 0).comp measurable_fst).add (Finset.measurable_fun_sum _ fun l _ =>
    ((ramp_cont _ _).measurable.comp measurable_snd).smul ((hv l).comp measurable_fst))

theorem velo_meas [MeasurableSpace Ω] (hv : ∀ i, Measurable (v i)) : Measurable (Function.uncurry (velo Δ N v)) := by
  have : Function.uncurry (velo Δ N v) = fun p : Ω × ℝ => ∑ l ∈ Finset.range N, (Prod.snd ⁻¹' slot Δ l).indicator (fun p : Ω × ℝ => v l p.1) p := by
    funext p; rfl
  rw [this]
  exact Finset.measurable_fun_sum _ fun l _ => ((hv l).comp measurable_fst).indicator (measurable_snd measurableSet_Ioc)

end basic

/-! ### The laws of a chain along a field -/

section bounds
variable {X : Type*} [MeasurableSpace X] {κ : ProbabilityTheory.Kernel ℝ X} {π : X → Fin m → ℝ} {u : ℝ × X → Fin m → ℝ}
  {G : Measure (Fin m → ℝ)} {A M ε Δ : ℝ} {K N : ℕ} {e : ℕ → ℝ≥0∞} [MeasurableSpace Ω] {ρ : Measure Ω} {Y v : ℕ → Ω → Fin m → ℝ}
  {B : ℕ → Set Ω}

theorem low_lintegral (C : Chain (fun i => lot κ π u G (K*Δ) (i*Δ)) Δ e N ρ Y v B) {l : ℕ} (hl : l < N)
    {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ ω in B l, H (Y l ω,v l ω) ∂ρ) ≤ ∫⁻ p, H p ∂(lot κ π u G (K*Δ) (l*Δ)) := by
  rw [← lintegral_map (f := H) hH ((C.ymeas l).prodMk (C.vmeas l))]
  exact lintegral_mono' (C.low l hl) le_rfl

/-- All steps together see each time of the windows at most once in the mean. -/
theorem gather (F : Field κ π u) (Sh : Shifts ε A M G) (hΔ : 0 < Δ) (hK : 0 < K)
    (C : Chain (fun i => lot κ π u G (K*Δ) (i*Δ)) Δ e N ρ Y v B) {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ N)
    {H : ℕ → (Fin m → ℝ) × (Fin m → ℝ) → ℝ≥0∞} (hH : ∀ l, Measurable (H l)) {f : ℝ → ℝ≥0∞}
    (hf : ∀ (l : ℕ), ∀ σ ∈ Ioc ((l:ℝ)*Δ) ((l:ℝ)*Δ + K*Δ), (∫⁻ x, ∫⁻ z, H l (π x + z,u (σ,x)) ∂G ∂κ σ) ≤ f σ)
    (hw : (∑ i ∈ Finset.Ico p q, ∫⁻ σ in Ioc ((i:ℝ)*Δ) ((i:ℝ)*Δ + K*Δ), f σ) ≤ K * ∫⁻ σ in Ioc ((p:ℝ)*Δ) (((q+K : ℕ):ℝ)*Δ), f σ) :
    (∑ l ∈ Finset.Ico p q, ENNReal.ofReal Δ * ∫⁻ ω in B l, H l (Y l ω,v l ω) ∂ρ) ≤
      ∫⁻ σ in Ioc ((p:ℝ)*Δ) (((q+K : ℕ):ℝ)*Δ), f σ := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hh : 0 < (K:ℝ)*Δ := by positivity
  have hc : ENNReal.ofReal Δ * ENNReal.ofReal ((K:ℝ)*Δ)⁻¹ * K = 1 := by
    have : (K:ℝ≥0∞) = ENNReal.ofReal K := (ENNReal.ofReal_natCast K).symm
    rw [this,← ENNReal.ofReal_mul hΔ.le,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one]
    congr 1; field_simp
  calc _ ≤ ∑ l ∈ Finset.Ico p q, ENNReal.ofReal Δ * (ENNReal.ofReal ((K:ℝ)*Δ)⁻¹ * ∫⁻ σ in Ioc ((l:ℝ)*Δ) ((l:ℝ)*Δ + K*Δ), f σ) := by
        refine Finset.sum_le_sum fun l hl => mul_le_mul_right ?_ _
        refine (low_lintegral C ((Finset.mem_Ico.mp hl).2.trans_le hq) (hH l)).trans ?_
        rw [lot_lintegral F Sh (hH l) hh]
        exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun σ hσ => hf l σ hσ) _
    _ = ENNReal.ofReal Δ * ENNReal.ofReal ((K:ℝ)*Δ)⁻¹ * ∑ l ∈ Finset.Ico p q, ∫⁻ σ in Ioc ((l:ℝ)*Δ) ((l:ℝ)*Δ + K*Δ), f σ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => (mul_assoc _ _ _).symm
    _ ≤ ENNReal.ofReal Δ * ENNReal.ofReal ((K:ℝ)*Δ)⁻¹ * (K * ∫⁻ σ in Ioc ((p:ℝ)*Δ) (((q+K : ℕ):ℝ)*Δ), f σ) := mul_le_mul_right hw _
    _ = _ := by rw [← mul_assoc,hc,one_mul]

/-- The velocity vanishes outside of the good set. -/
theorem good_part (C : Chain (fun i => lot κ π u G (K*Δ) (i*Δ)) Δ e N ρ Y v B) {l : ℕ} (hl : l < N) {H : (Fin m → ℝ) → ℝ≥0∞}
    (h0 : H 0 = 0) : (∫⁻ ω, H (v l ω) ∂ρ) = ∫⁻ ω in B l, H (v l ω) ∂ρ := by
  rw [← lintegral_indicator (C.bmeas l)]
  refine lintegral_congr fun ω => ?_
  by_cases h : ω ∈ B l
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h,C.rest l hl ω h,h0]

/-- The mean of a function of the velocity over a part of the time. -/
theorem velo_mean (hΔ : 0 < Δ) (C : Chain (fun i => lot κ π u G (K*Δ) (i*Δ)) Δ e N ρ Y v B) {p q : ℕ} (hq : q ≤ N) {s t : ℝ}
    (hs : (p:ℝ)*Δ ≤ s) (ht : t ≤ (q:ℝ)*Δ) {H : (Fin m → ℝ) → ℝ≥0∞} (hH : Measurable H) (h0 : H 0 = 0)
    (hcell : ∀ f : ℝ → ℝ≥0∞, (∫⁻ σ in Ioc ((p:ℝ)*Δ) ((q:ℝ)*Δ), f σ) ≤ ∑ i ∈ Finset.Ico p q, ∫⁻ σ in slot Δ i, f σ) :
    (∫⁻ ω, (∫⁻ τ in Ioc s t, H (velo Δ N v ω τ)) ∂ρ) ≤ ∑ l ∈ Finset.Ico p q, ENNReal.ofReal Δ * ∫⁻ ω in B l, H (v l ω) ∂ρ := by
  calc _ ≤ ∫⁻ ω, ∑ l ∈ Finset.Ico p q, ENNReal.ofReal Δ * H (v l ω) ∂ρ := by
        refine lintegral_mono fun ω => ?_
        refine (lintegral_mono_set (Ioc_subset_Ioc hs ht)).trans ((hcell _).trans (Finset.sum_le_sum fun l hl => ?_))
        rw [setLIntegral_congr_fun (s := slot Δ l) (g := fun _ => H (v l ω)) measurableSet_Ioc
            (fun τ hτ => by simp only [velo_slot hΔ ((Finset.mem_Ico.mp hl).2.trans_le hq) ω hτ]),
          setLIntegral_const,slot_len,mul_comm]
    _ = ∑ l ∈ Finset.Ico p q, ENNReal.ofReal Δ * ∫⁻ ω, H (v l ω) ∂ρ := by
        rw [lintegral_finsetSum (f := fun l ω => ENNReal.ofReal Δ * H (v l ω)) _ fun l _ => (hH.comp (C.vmeas l)).const_mul _]
        exact Finset.sum_congr rfl fun l _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := Finset.sum_congr rfl fun l hl => by rw [good_part C ((Finset.mem_Ico.mp hl).2.trans_le hq) h0]

/-- The law of the position at the beginning of a step. -/
theorem place_near (F : Field κ π u) (Sh : Shifts ε A M G) (hΔ : 0 < Δ) (hK : 0 < K)
    (C : Chain (fun i => lot κ π u G (K*Δ) (i*Δ)) Δ e N ρ Y v B) {l : ℕ} (hl : l ≤ N) {φ : (Fin m → ℝ) → ℝ} (hφ : Measurable φ)
    (hb : ∀ y, |φ y| ≤ 1) {c d : ℝ} (hc : ∀ σ ∈ Ioc ((l:ℝ)*Δ) ((l:ℝ)*Δ + K*Δ), |(∫ x, soften G φ (π x) ∂κ σ) - c| ≤ d) :
    |(∫ ω, φ (Y l ω) ∂ρ) - c| ≤ d + 2 * (ρ (B l)ᶜ).toReal := by
  have := F.markov
  have := Sh.prob
  have := C.prob
  have hh : 0 < (K:ℝ)*Δ := mul_pos (by exact_mod_cast hK) hΔ
  have := window_prob (a := (l:ℝ)*Δ) hh
  let J := lot κ π u G (K*Δ) (l*Δ)
  have : IsProbabilityMeasure J := lot_prob F Sh hh
  let μ := (ρ.restrict (B l)).map (Y l)
  have hμ : μ ≤ J.fst := C.place l hl
  have iφ (q : Measure (Fin m → ℝ)) [IsFiniteMeasure q] : Integrable φ q := Integrable.of_bound hφ.aestronglyMeasurable 1 (ae_of_all _ hb)
  -- the integral with respect to the given law
  have h₁ : (∫ y, φ y ∂J.fst) = ∫ σ, (∫ x, soften G φ (π x) ∂κ σ) ∂(window ((l:ℝ)*Δ) (K*Δ)) := by
    have hm : Measurable fun p : (ℝ × X) × (Fin m → ℝ) => φ (π p.1.2 + p.2) :=
      hφ.comp ((F.pmeas.comp (measurable_snd.comp measurable_fst)).add measurable_snd)
    have hi : Integrable (fun p : (ℝ × X) × (Fin m → ℝ) => φ (π p.1.2 + p.2)) ((window ((l:ℝ)*Δ) (K*Δ) ⊗ₘ κ).prod G) :=
      Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun _ => hb _)
    have e : J.fst = ((window ((l:ℝ)*Δ) (K*Δ) ⊗ₘ κ).prod G).map fun p => π p.1.2 + p.2 := by
      simp only [J,Measure.fst,lot]
      rw [Measure.map_map measurable_fst (lot_map_meas F)]
      rfl
    have hq : Measurable fun p : (ℝ × X) × (Fin m → ℝ) => π p.1.2 + p.2 :=
      (F.pmeas.comp (measurable_snd.comp measurable_fst)).add measurable_snd
    rw [e,integral_map hq.aemeasurable hφ.aestronglyMeasurable,
      integral_prod _ hi,Measure.integral_compProd hi.integral_prod_left]
    rfl
  have h₂ : |(∫ y, φ y ∂J.fst) - c| ≤ d := by
    rw [h₁]
    have hi : Integrable (fun σ => ∫ x, soften G φ (π x) ∂κ σ) (window ((l:ℝ)*Δ) (K*Δ)) := by
      have hs := (Sh.smooth φ hφ hb).1.continuous.measurable
      refine Integrable.of_bound ((hs.comp (F.pmeas.comp measurable_snd)).stronglyMeasurable.integral_kernel_prod_right'
        (κ := κ) (f := fun p : ℝ × X => soften G φ (π p.2))).aestronglyMeasurable 1 (ae_of_all _ fun σ => ?_)
      have := norm_integral_le_of_norm_le_const (μ := κ σ) (f := fun x => soften G φ (π x)) (C := 1) (ae_of_all _ fun x => (Sh.smooth φ hφ hb).2.1 _)
      rwa [probReal_univ,mul_one] at this
    have e : (∫ σ, (∫ x, soften G φ (π x) ∂κ σ) ∂(window ((l:ℝ)*Δ) (K*Δ))) - c =
        ∫ σ, ((∫ x, soften G φ (π x) ∂κ σ) - c) ∂(window ((l:ℝ)*Δ) (K*Δ)) := by
      rw [integral_sub hi (integrable_const c)]; simp
    rw [e]
    have hae : ∀ᵐ σ ∂(window ((l:ℝ)*Δ) (K*Δ)), σ ∈ Ioc ((l:ℝ)*Δ) ((l:ℝ)*Δ + K*Δ) :=
      (Measure.smul_absolutelyContinuous).ae_le (ae_restrict_mem measurableSet_Ioc)
    have := norm_integral_le_of_norm_le_const (μ := window ((l:ℝ)*Δ) (K*Δ)) (f := fun σ => (∫ x, soften G φ (π x) ∂κ σ) - c) (C := d)
      (hae.mono fun σ hσ => hc σ hσ)
    rwa [probReal_univ,mul_one] at this
  -- the good part lies below the given law
  let β := (ρ (B l)ᶜ).toReal
  have hρ : (ρ (B l)).toReal = 1 - β := by
    have := prob_compl_eq_one_sub (μ := ρ) (C.bmeas l)
    have h₃ : (ρ (B l)ᶜ).toReal = 1 - (ρ (B l)).toReal := by
      rw [this,ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,ENNReal.toReal_one]
    simp only [β]; linarith
  have hμ1 : μ.real univ = 1 - β := by
    rw [← hρ,Measure.real,Measure.map_apply (C.ymeas l) MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  have h₄ (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) : (1-β) + τ * (∫ y, φ y ∂μ) ≤ 1 + τ * ∫ y, φ y ∂J.fst := by
    have h₅ : (∫ y, (1 + τ * φ y) ∂μ) ≤ ∫ y, (1 + τ * φ y) ∂J.fst := by
      refine integral_mono_measure hμ (ae_of_all _ fun y => ?_) ((integrable_const _).add ((iφ _).const_mul τ))
      have := abs_le.mp (hb y)
      change 0 ≤ 1 + τ * φ y
      rcases hτ with rfl | rfl <;> linarith
    rw [integral_add (integrable_const _) ((iφ _).const_mul τ),integral_add (integrable_const _) ((iφ _).const_mul τ),
      integral_const_mul,integral_const_mul,integral_const,integral_const,hμ1,probReal_univ] at h₅
    simpa using h₅
  have h₆ : (∫ ω, φ (Y l ω) ∂ρ) = (∫ y, φ y ∂μ) + ∫ ω in (B l)ᶜ, φ (Y l ω) ∂ρ := by
    have hi : Integrable (fun ω => φ (Y l ω)) ρ := Integrable.of_bound (hφ.comp (C.ymeas l)).aestronglyMeasurable 1 (ae_of_all _ fun _ => hb _)
    rw [← integral_add_compl (C.bmeas l) hi]
    congr 1
    exact (integral_map (C.ymeas l).aemeasurable hφ.aestronglyMeasurable).symm
  have h₇ : |∫ ω in (B l)ᶜ, φ (Y l ω) ∂ρ| ≤ β := by
    have := norm_setIntegral_le_of_norm_le_const (μ := ρ) (s := (B l)ᶜ) (f := fun ω => φ (Y l ω)) (C := 1) (measure_lt_top _ _) (fun ω _ => hb _)
    rwa [one_mul] at this
  have a₁ := h₄ 1 (Or.inl rfl)
  have a₂ := h₄ (-1) (Or.inr rfl)
  have a₃ := abs_le.mp h₂
  have a₄ := abs_le.mp h₇
  rw [h₆]
  change _ ≤ d + 2*β
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end bounds

end Kinetic.Super.Flow
end
