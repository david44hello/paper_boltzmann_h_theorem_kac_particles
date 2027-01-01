module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacShortValue

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ComplexConjugate
namespace Kinetic.Short

/-- A primitive is absolutely continuous and has the derivative at almost every time. -/
theorem time_deriv {g φ : ℝ → ℝ} {T K φ₀ : ℝ} (hT : 0 < T) (hg : Measurable g) (hb : ∀ τ, |g τ| ≤ K)
    (he : ∀ t ∈ Icc 0 T, φ t = φ₀ + ∫ τ in (0:ℝ)..t, g τ) : AbsolutelyContinuousOnInterval φ 0 T ∧
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Ioo 0 T ∧ HasDerivAt φ (g t) t := by
  have hi : IntervalIntegrable g volume 0 T := by
    refine (intervalIntegrable_const (c := K)).mono_fun hg.aestronglyMeasurable (ae_of_all _ fun τ => ?_)
    exact (hb τ).trans (le_abs_self _)
  constructor
  · have h₁ := hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
    have h₂ : AbsolutelyContinuousOnInterval (fun _ : ℝ => φ₀) 0 T :=
      (LipschitzWith.const φ₀).lipschitzOnWith.absolutelyContinuousOnInterval
    refine (h₂.add h₁).congr fun t ht => ?_
    rw [uIcc_of_le hT.le] at ht
    exact (he t ht).symm
  · have h₁ := hi.ae_hasDerivAt_integral
    have h₂ : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ T := by simp [ae_iff]
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h₁,h₂] with t h h' ht
    have hto : t ∈ Ioo 0 T := ⟨ht.1,lt_of_le_of_ne ht.2 h'⟩
    refine ⟨hto,?_⟩
    have h₃ := h (by rw [uIcc_of_le hT.le]; exact ⟨ht.1.le,ht.2⟩) 0 left_mem_uIcc
    refine (h₃.const_add φ₀).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hto] with s hs
    exact he s ⟨hs.1.le,hs.2.le⟩

/-- The real logarithm, for all times, with its time derivative. -/
theorem solved_field {G : Gas} {T K : ℝ} {r₀ : ComplexVel → ℂ} {r : ℝ × ComplexVel → ℂ} (h : Solved G T K r₀ r) :
    ∃ (ρ : Path) (g : Vel → ℝ → ℝ), Continuous (Function.uncurry ρ) ∧ (∀ t, Round K (ρ t)) ∧ (∀ x, Measurable (g x)) ∧ (∀ x τ, |g x τ| ≤ K) ∧
      (∀ x, ∀ t ∈ Icc 0 T, ρ t x = (r₀ (up x)).re + ∫ τ in (0:ℝ)..t, g x τ) ∧ (∀ t ∈ Icc 0 T, ∀ x, r (t,up x) = (ρ t x : ℂ)) ∧
      ∀ t ∈ Ioo 0 T, ∀ x, g x t = (G.N (fun z => r (t,z)) (up x)).re := by
  have hT := h.pos
  have hK : 0 ≤ K := (norm_nonneg _).trans (h.bdd 0 ⟨le_rfl,hT.le⟩ 0)
  let cl (t : ℝ) : ℝ := max 0 (min t T)
  have hcl (t) : cl t ∈ Icc 0 T := ⟨le_max_left _ _,max_le hT.le (min_le_right _ _)⟩
  have hcl' {t : ℝ} (ht : t ∈ Icc 0 T) : cl t = t := by simp only [cl]; rw [min_eq_left ht.2,max_eq_right ht.1]
  have hclc : Continuous cl := by simp only [cl]; fun_prop
  let ρ (t : ℝ) (x : Vel) : ℝ := (r (cl t,up x)).re
  have hreal (t x) : r (cl t,up x) = (ρ t x : ℂ) := (Complex.conj_eq_iff_re.mp (h.real _ (hcl t) x)).symm
  have hRd (t) : Round K (ρ t) := by
    have ht := h.tame _ (hcl t)
    refine ⟨fun x => ?_,fun x k => ?_,fun x k => ?_⟩
    · have := h.bdd _ (hcl t) x
      rwa [hreal,Complex.norm_real] at this
    · have := ht.first x k
      simp only [hreal] at this
      rwa [← Complex.ofReal_sub,Complex.norm_real] at this
    · have := ht.second x k
      simp only [hreal] at this
      have e : ((ρ t (x+k) : ℝ) : ℂ) + (ρ t (x-k) : ℝ) - 2 * (ρ t x : ℝ) = ((ρ t (x+k) + ρ t (x-k) - 2 * ρ t x : ℝ) : ℂ) := by push_cast; ring
      rwa [e,Complex.norm_real] at this
  -- the right side as a bounded function of the time
  let g (x : Vel) : ℝ → ℝ := (Ioo 0 T).indicator fun τ => (G.N (fun z => r (τ,z)) (up x)).re
  have hgm (x) : Measurable (g x) := (Complex.measurable_re.comp (N_time G h.meas (up x))).indicator measurableSet_Ioo
  have hgb (x τ) : |g x τ| ≤ K := by
    by_cases hτ : τ ∈ Ioo 0 T
    · rw [show g x τ = _ from indicator_of_mem hτ _]
      exact (Complex.abs_re_le_norm _).trans (h.rate τ hτ x)
    · rw [show g x τ = 0 from indicator_of_notMem hτ _,abs_zero]; exact hK
  have heq (x : Vel) (t) (ht : t ∈ Icc 0 T) : ρ t x = (r₀ (up x)).re + ∫ τ in (0:ℝ)..t, g x τ := by
    have h₁ := h.eq t ht x
    have hi : IntegrableOn (fun τ => G.N (fun z => r (τ,z)) (up x)) (Ioc 0 t) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      refine Measure.integrableOn_of_bounded (M := K) (by simp) (N_time G h.meas (up x)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ => h.rate τ ⟨hτ.1,hτ.2.trans_le ht.2⟩ x)
    have h₂ : (∫ τ in Ioc 0 t, G.N (fun z => r (τ,z)) (up x)).re = ∫ τ in Ioc 0 t, (G.N (fun z => r (τ,z)) (up x)).re :=
      (integral_re hi).symm
    simp only [ρ]
    rw [hcl' ht,h₁,Complex.add_re,h₂,intervalIntegral.integral_of_le ht.1,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ => ?_
    have hin : τ ∈ Ioo 0 T := ⟨hτ.1,hτ.2.trans_le ht.2⟩
    simp only [g]
    rw [indicator_of_mem hin]
  have hgi (x a b) : IntervalIntegrable (g x) volume a b := by
    refine (intervalIntegrable_const (c := K)).mono_fun (hgm x).aestronglyMeasurable (ae_of_all _ fun τ => ?_)
    exact (hgb x τ).trans (le_abs_self _)
  have hcont : Continuous (Function.uncurry ρ) := by
    have hx (t) (x y : Vel) : |ρ t x - ρ t y| ≤ K*‖x-y‖ := by
      have := (hRd t).lip y (x-y)
      rwa [add_sub_cancel] at this
    have ht (x : Vel) (s t : ℝ) : |ρ t x - ρ s x| ≤ K*|cl t - cl s| := by
      have e (t) : ρ t x = ρ (cl t) x := by simp only [ρ]; rw [hcl' (hcl t)]
      rw [e t,e s,heq x _ (hcl t),heq x _ (hcl s),add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left (hgi x _ _) (hgi x _ _)]
      exact intervalIntegral.norm_integral_le_of_norm_le_const (f := g x) (C := K) fun τ _ => hgb x τ
    rw [continuous_iff_continuousAt]
    rintro ⟨s,y⟩
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun z : ℝ × Vel => K*‖z.2-y‖ + K*|cl z.1 - cl s|) (𝓝 (s,y)) (𝓝 0) := by
      have hc : Continuous (fun z : ℝ × Vel => K*‖z.2-y‖ + K*|cl z.1 - cl s|) := by fun_prop
      have := hc.tendsto (s,y)
      simpa using this
    refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) hlim
    rw [Real.dist_eq]
    change |ρ z.1 z.2 - ρ s y| ≤ _
    have a := hx z.1 z.2 y
    have b := ht y s z.1
    calc |ρ z.1 z.2 - ρ s y| = |(ρ z.1 z.2 - ρ z.1 y) + (ρ z.1 y - ρ s y)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add a b)
  refine ⟨ρ,g,hcont,hRd,hgm,hgb,heq,fun t ht x => ?_,fun t ht x => indicator_of_mem ht _⟩
  have := hreal t x
  rwa [hcl' ht] at this

/-- The equation at one velocity. -/
theorem solved_at {G : Gas} (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ G.b θ) {κ κ₁ W T K : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ κ₁) (h2 : κ₁ ≤ 1) (hT : 0 < T)
    (hl : Load G W (tilt κ₁ κ)) {r : ℝ × ComplexVel → ℂ} (hm : ∀ t, Measurable fun z => r (t,z)) {ρ : Path} (hR : ∀ t, Round K (ρ t))
    (hreal : ∀ t ∈ Icc 0 T, ∀ x, r (t,up x) = (ρ t x : ℂ)) {g : ℝ → ℝ} {v : Vel}
    (hgN : ∀ t ∈ Ioo 0 T, g t = (G.N (fun z => r (t,z)) (up v)).re)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Ioo 0 T ∧ HasDerivAt (fun s => ρ s v) (g t) t)
    (p : ℝ → Vel → Covector) (A : ℝ → Vel → Hessian) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∃ q : Vel → ℝ, (∀ᵐ w, CollisionValue G.γ (.boltzmann G.b) (ρ t) (p t) (A t) v w (q w)) ∧
      Integrable (fun w => q w * (G.M w * Real.exp (ρ t w))) ∧
      HasDerivAt (fun s => ρ s v) (∫ w, q w * (G.M w * Real.exp (ρ t w))) t := by
  refine hd.mono fun t ⟨hto,hd⟩ => ?_
  have htc : t ∈ Icc 0 T := ⟨hto.1.le,hto.2.le⟩
  have c := value (G := G) (f := fun z => r (t,z)) hp hl h0 h1 h2 (hR t) (hm t) (fun x => hreal t htc x) (p t) (A t) v
  refine ⟨turnMean G (ρ t) v,c.1,c.2.1,?_⟩
  rw [c.2.2,← hgN t hto]
  exact hd

theorem gas_exact (G : Gas) : ExactMaxwellian G.M := ⟨G.m,G.hm,G.u,G.θ,G.hθ,rfl⟩

theorem slice_vel {r : ℝ × ComplexVel → ℂ} (h : Measurable r) (t : ℝ) : Measurable fun z => r (t,z) :=
  h.comp (measurable_const.prodMk measurable_id)

/-- A solution of the integrated equation gives a smooth solution in the sense of Section 7. -/
theorem smooth_of_solved {G : Gas} (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ G.b θ) {κ κ₁ W T K : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ κ₁) (h2 : κ₁ ≤ 1)
    (hl : Load G W (tilt κ₁ κ)) {r₀ : ComplexVel → ℂ} {r : ℝ × ComplexVel → ℂ} (h : Solved G T K r₀ r) :
    ∃ (u : Path) (R : ℝ), Smooth G.γ (.boltzmann G.b) T u G.M R ∧ ∀ v, u 0 v = G.M v * Real.exp ((r₀ (up v)).re) := by
  have hT := h.pos
  obtain ⟨ρ,g,hcont,hRd,hgm,hgb,heq,hreal,hgN⟩ := solved_field h
  obtain ⟨p,A,hpm,hAm,hj⟩ := jet_family hcont hRd
  have hum : Measurable (Function.uncurry fun (t : ℝ) (v : Vel) => G.M v * Real.exp (ρ t v)) :=
    (G.M_cont.measurable.comp measurable_snd).mul hcont.measurable.exp
  have hslice (t : ℝ) : Measurable fun v => G.M v * Real.exp (ρ t v) := by
    have : Continuous (ρ t) := hcont.comp (continuous_const.prodMk continuous_id)
    exact G.M_cont.measurable.mul this.measurable.exp
  have htime (v) := time_deriv hT (hgm v) (hgb v) (heq v)
  have hstrong : StrongEq G.γ (.boltzmann G.b) T (fun t v => G.M v * Real.exp (ρ t v)) ρ p A :=
    ⟨hcont.measurable,hpm,hAm,hum,fun t _ => (hj t).1,fun v => ⟨(htime v).1,
      solved_at hp h0 h1 h2 hT hl (slice_vel h.meas) hRd hreal (fun t ht => hgN t ht v) (htime v).2 p A⟩⟩
  have hprof : Profile (fun t v => G.M v * Real.exp (ρ t v)) ρ G.M T :=
    ⟨fun t _ => ⟨hslice t,fun v => mul_pos (G.M_pos v) (Real.exp_pos _)⟩,fun t _ v => rfl⟩
  refine ⟨_,20*K,⟨gas_exact G,ρ,p,A,hprof,hstrong,fun t _ => ae_of_all _ fun v => ?_⟩,fun v => ?_⟩
  · have a := (hRd t).bdd v
    have b := (hj t).2 v
    linarith [b.1,b.2]
  · change G.M v * Real.exp (ρ 0 v) = _
    rw [heq v 0 ⟨le_rfl,hT.le⟩]
    simp

end Kinetic.Short
end
