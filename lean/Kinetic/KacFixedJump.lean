module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFixedForm

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal InnerProductSpace ComplexOrder
namespace Kinetic.Kac.Fixed

/-! Symmetric jump processes: the form, the operator, and the limit of increasing rates. -/

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {κ : Measure (X × X)} {Λ : ℝ≥0}

theorem Swap.snd (h : Swap ν κ Λ) : κ.map Prod.snd ≤ (Λ : ℝ≥0∞) • ν := by
  have : κ.map Prod.snd = κ.map Prod.fst := by
    nth_rewrite 2 [← h.sym]
    rw [Measure.map_map measurable_fst measurable_swap]; rfl
  rw [this]; exact h.fst

theorem pull_mem {g : X × X → X} (hg : Measurable g) (h : κ.map g ≤ (Λ : ℝ≥0∞) • ν) {p : ℝ≥0∞} {f : X → ℂ} (hf : MemLp f p ν) :
    MemLp (f ∘ g) p κ :=
  (hf.of_measure_le_smul ENNReal.coe_ne_top h).comp_of_map hg.aemeasurable

theorem pull_ae {g : X × X → X} (hg : Measurable g) (h : κ.map g ≤ (Λ : ℝ≥0∞) • ν) {E : Type*} {f f' : X → E} (hf : f =ᵐ[ν] f') :
    f ∘ g =ᵐ[κ] f' ∘ g :=
  ae_eq_comp hg.aemeasurable ((Measure.absolutelyContinuous_of_le_smul h).ae_le hf)

/-- The values before or after the jump. -/
def pull (g : X × X → X) (hg : Measurable g) (h : κ.map g ≤ (Λ : ℝ≥0∞) • ν) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 κ :=
  LinearMap.mkContinuous
    { toFun := fun f => (pull_mem hg h (Lp.memLp f)).toLp
      map_add' := fun f f' => by
        ext1
        filter_upwards [MemLp.coeFn_toLp (pull_mem hg h (Lp.memLp (f+f'))),Lp.coeFn_add ((pull_mem hg h (Lp.memLp f)).toLp) ((pull_mem hg h (Lp.memLp f')).toLp),
          MemLp.coeFn_toLp (pull_mem hg h (Lp.memLp f)),MemLp.coeFn_toLp (pull_mem hg h (Lp.memLp f')),pull_ae hg h (Lp.coeFn_add f f')] with z a b c d e
        rw [a,b,Pi.add_apply,c,d,e]; rfl
      map_smul' := fun c f => by
        ext1
        filter_upwards [MemLp.coeFn_toLp (pull_mem hg h (Lp.memLp (c•f))),Lp.coeFn_smul c ((pull_mem hg h (Lp.memLp f)).toLp),
          MemLp.coeFn_toLp (pull_mem hg h (Lp.memLp f)),pull_ae hg h (Lp.coeFn_smul c f)] with z a b c d
        rw [a,RingHom.id_apply,b,Pi.smul_apply,c,d]; rfl } ((Λ : ℝ≥0∞) ^ (1/2:ℝ)).toReal fun f => by
    change ‖(pull_mem hg h (Lp.memLp f)).toLp‖ ≤ _
    rw [Lp.norm_toLp,Lp.norm_def,← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top) (Lp.eLpNorm_ne_top f)) ?_
    have h₁ : eLpNorm (f ∘ g) 2 κ = eLpNorm f 2 (κ.map g) :=
      (eLpNorm_map_measure (((Lp.aestronglyMeasurable f).mono_ac (Measure.absolutelyContinuous_of_le_smul h))) hg.aemeasurable).symm
    rw [h₁]
    refine (eLpNorm_mono_measure _ h).trans (le_of_eq ?_)
    rw [eLpNorm_smul_measure_of_ne_top (by norm_num),smul_eq_mul]
    · norm_num
    · exact Lp.aestronglyMeasurable f

theorem pull_coe {g : X × X → X} (hg : Measurable g) (h : κ.map g ≤ (Λ : ℝ≥0∞) • ν) (f : Lp ℂ 2 ν) : pull g hg h f =ᵐ[κ] f ∘ g :=
  MemLp.coeFn_toLp (pull_mem hg h (Lp.memLp f))

/-- The change in a jump. -/
def slope (h : Swap ν κ Λ) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 κ := pull Prod.snd measurable_snd h.snd - pull Prod.fst measurable_fst h.fst

theorem slope_coe (h : Swap ν κ Λ) (f : Lp ℂ 2 ν) : slope h f =ᵐ[κ] fun z => f z.2 - f z.1 := by
  filter_upwards [pull_coe measurable_snd h.snd f,pull_coe measurable_fst h.fst f,
    Lp.coeFn_sub (pull Prod.snd measurable_snd h.snd f) (pull Prod.fst measurable_fst h.fst f)] with z a b c
  change (pull Prod.snd measurable_snd h.snd f - pull Prod.fst measurable_fst h.fst f : Lp ℂ 2 κ) z = _
  rw [c,Pi.sub_apply,a,b]; rfl

/-- The operator of the form. -/
def motor (h : Swap ν κ Λ) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := (1/2:ℂ) • ((slope h).adjoint ∘L slope h)

theorem motor_inner (h : Swap ν κ Λ) (f g : Lp ℂ 2 ν) : ⟪f,motor h g⟫_ℂ = (1/2:ℂ) * ⟪slope h f,slope h g⟫_ℂ := by
  have e : motor h g = (1/2:ℂ) • (slope h).adjoint (slope h g) := rfl
  rw [e,inner_smul_right,ContinuousLinearMap.adjoint_inner_right]

theorem motor_sa (h : Swap ν κ Λ) : IsSelfAdjoint (motor h) :=
  ((ContinuousLinearMap.isPositive_adjoint_comp_self (slope h)).smul_of_nonneg (by
    have : (1/2:ℂ) = ((1/2:ℝ):ℂ) := by push_cast; rfl
    rw [this]; exact Complex.zero_le_real.mpr (by norm_num))).isSelfAdjoint

theorem motor_form (h : Swap ν κ Λ) (f : Lp ℂ 2 ν) : (⟪f,motor h f⟫_ℂ).re = 1/2 * ‖slope h f‖^2 := by
  rw [motor_inner]
  have := inner_self_eq_norm_sq (𝕜 := ℂ) (slope h f)
  have e : (1/2:ℂ) = ((1/2:ℝ):ℂ) := by push_cast; rfl
  rw [e,Complex.re_ofReal_mul]
  congr 1

theorem slope_norm (h : Swap ν κ Λ) (f : Lp ℂ 2 ν) : ‖slope h f‖ = (eLpNorm (fun z : X × X => f z.2 - f z.1) 2 κ).toReal := by
  rw [Lp.norm_def,eLpNorm_congr_ae (slope_coe h f)]

theorem slope_mem (h : Swap ν κ Λ) (f : Lp ℂ 2 ν) : MemLp (fun z : X × X => f z.2 - f z.1) 2 κ :=
  (memLp_congr_ae (slope_coe h f)).mp (Lp.memLp _)

theorem motor_nn (h : Swap ν κ Λ) : 0 ≤ motor h := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive,ContinuousLinearMap.isPositive_def']
  refine ⟨motor_sa h,fun f => ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply,inner_re_symm]
  change 0 ≤ (⟪f,motor h f⟫_ℂ).re
  rw [motor_form]; positivity

theorem motor_mono {κ' : Measure (X × X)} {Λ' : ℝ≥0} (h : Swap ν κ Λ) (h' : Swap ν κ' Λ') (hle : κ ≤ κ') : motor h ≤ motor h' := by
  rw [ContinuousLinearMap.le_def,ContinuousLinearMap.isPositive_def']
  refine ⟨(motor_sa h').sub (motor_sa h),fun f => ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply,inner_re_symm,clm_sub,inner_sub_right,map_sub]
  change 0 ≤ (⟪f,motor h' f⟫_ℂ).re - (⟪f,motor h f⟫_ℂ).re
  rw [motor_form,motor_form]
  have : ‖slope h f‖ ≤ ‖slope h' f‖ := by
    rw [slope_norm,slope_norm]
    exact ENNReal.toReal_mono (slope_mem h' f).eLpNorm_ne_top (eLpNorm_mono_measure _ hle)
  have := pow_le_pow_left₀ (norm_nonneg _) this 2
  linarith

/-! ### The weight -/

structure Heavy (ν : Measure X) (ω : X → ℝ) : Prop where
  meas : Measurable ω
  pos : ∀ x, 0 < ω x
  mem : MemLp (fun x => (ω x : ℂ)) 2 ν

variable {ω : X → ℝ}

/-- The product with the weight. -/
def lift (hω : Heavy ν ω) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 1 ν := (ContinuousLinearMap.mul ℂ ℂ).holderL ν 2 2 1 hω.mem.toLp

theorem lift_coe (hω : Heavy ν ω) (f : Lp ℂ 2 ν) : lift hω f =ᵐ[ν] fun x => (ω x : ℂ) * f x := by
  have h₁ := ContinuousLinearMap.coeFn_holder (r := 1) (ContinuousLinearMap.mul ℂ ℂ) hω.mem.toLp f
  filter_upwards [h₁,hω.mem.coeFn_toLp] with x a b
  change (ContinuousLinearMap.mul ℂ ℂ).holder 1 hω.mem.toLp f x = _
  rw [a,b]; rfl

/-- The operator on `L¹` belongs to the jumps `κ`. -/
def Runs (ν : Measure X) (κ : Measure (X × X)) (L : Lp ℂ 1 ν →L[ℂ] Lp ℂ 1 ν) : Prop :=
  ∀ (F : Lp ℂ 1 ν) (S : Set X), MeasurableSet S → ∫ x in S, L F x ∂ν = ∫ z, S.indicator (fun _ => (1:ℂ)) z.1 * (F z.2 - F z.1) ∂κ

theorem swap_integral (h : Swap ν κ Λ) {G : X × X → ℂ} (hG : AEStronglyMeasurable G κ) : (∫ z, G z.swap ∂κ) = ∫ z, G z ∂κ := by
  have := integral_map (μ := κ) measurable_swap.aemeasurable (f := G) (by rw [h.sym]; exact hG)
  rw [h.sym] at this
  exact this.symm

theorem lift_motor [SigmaFinite ν] (h : Swap ν κ Λ) (hω : Heavy ν ω) (hinv : ∀ᵐ z ∂κ, ω z.2 = ω z.1) {L : Lp ℂ 1 ν →L[ℂ] Lp ℂ 1 ν}
    (hL : Runs ν κ L) (f : Lp ℂ 2 ν) : lift hω (motor h f) = -L (lift hω f) := by
  ext1
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (L1.integrable_coeFn _) (L1.integrable_coeFn _) fun S hS _ => ?_
  let ℓ : X → ℂ := S.indicator fun _ => (1:ℂ)
  have hℓm : Measurable ℓ := measurable_const.indicator hS
  have hmem : MemLp (fun x => ℓ x * (ω x : ℂ)) 2 ν := by
    have : (fun x => ℓ x * (ω x : ℂ)) = S.indicator fun x => (ω x : ℂ) := by
      funext x; by_cases hx : x ∈ S <;> simp [ℓ,hx]
    rw [this]; exact hω.mem.indicator hS.nullMeasurableSet
  let g : Lp ℂ 2 ν := hmem.toLp
  have hg : g =ᵐ[ν] fun x => ℓ x * (ω x : ℂ) := hmem.coeFn_toLp
  have hreal (x) : (starRingEnd ℂ) (ℓ x * (ω x : ℂ)) = ℓ x * (ω x : ℂ) := by
    by_cases hx : x ∈ S <;> simp [ℓ,hx]
  have e₁ : ∫ x in S, lift hω (motor h f) x ∂ν = ⟪g,motor h f⟫_ℂ := by
    rw [L2.inner_def,← integral_indicator hS]
    refine integral_congr_ae ?_
    filter_upwards [hg,lift_coe hω (motor h f)] with x a b
    rw [RCLike.inner_apply,a,hreal]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx,b]; simp only [ℓ,indicator_of_mem hx]; ring
    · rw [indicator_of_notMem hx]; simp only [ℓ,indicator_of_notMem hx]; ring
  let d (z : X × X) : ℂ := f z.2 - f z.1
  have hd : MemLp d 2 κ := slope_mem h f
  have m₁ : MemLp (fun z : X × X => ℓ z.1 * (ω z.1 : ℂ)) 2 κ := pull_mem measurable_fst h.fst hmem
  have m₂ : MemLp (fun z : X × X => ℓ z.2 * (ω z.2 : ℂ)) 2 κ := pull_mem measurable_snd h.snd hmem
  have i₁ : Integrable (fun z => ℓ z.1 * (ω z.1 : ℂ) * d z) κ := m₁.integrable_mul hd
  have i₂ : Integrable (fun z => ℓ z.2 * (ω z.2 : ℂ) * d z) κ := m₂.integrable_mul hd
  have e₂ : ⟪slope h g,slope h f⟫_ℂ = (∫ z, ℓ z.2 * (ω z.2 : ℂ) * d z ∂κ) - ∫ z, ℓ z.1 * (ω z.1 : ℂ) * d z ∂κ := by
    rw [← integral_sub i₂ i₁,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [slope_coe h g,slope_coe h f,pull_ae measurable_fst h.fst hg,pull_ae measurable_snd h.snd hg] with z a b c e
    simp only [Function.comp_apply] at c e
    rw [RCLike.inner_apply,a,b,c,e,map_sub,hreal,hreal]
    ring
  have e₃ : (∫ z, ℓ z.2 * (ω z.2 : ℂ) * d z ∂κ) = -∫ z, ℓ z.1 * (ω z.1 : ℂ) * d z ∂κ := by
    rw [← swap_integral h i₂.aestronglyMeasurable,← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Prod.fst_swap,Prod.snd_swap,d]; ring
  have e₄ : ∫ x in S, (L (lift hω f)) x ∂ν = ∫ z, ℓ z.1 * (ω z.1 : ℂ) * d z ∂κ := by
    rw [hL _ S hS]
    refine integral_congr_ae ?_
    filter_upwards [hinv,pull_ae measurable_fst h.fst (lift_coe hω f),pull_ae measurable_snd h.snd (lift_coe hω f)] with z a b c
    simp only [Function.comp_apply] at b c
    rw [b,c,a]; simp only [d,ℓ]; ring
  have e₅ : ∫ x in S, (-L (lift hω f) : Lp ℂ 1 ν) x ∂ν = -∫ x in S, (L (lift hω f)) x ∂ν := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [Lp.coeFn_neg (L (lift hω f))] with x hx
    rw [hx]; rfl
  rw [e₁,motor_inner,e₂,e₃,e₅,e₄]
  ring

/-- The exponentials of two operators that a map connects. -/
theorem exp_link {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (J : E →L[ℂ] F) {P : E →L[ℂ] E} {Q : F →L[ℂ] F} (h : ∀ u, J (P u) = Q (J u)) (u : E) :
    J (NormedSpace.exp P u) = NormedSpace.exp Q (J u) := by
  have hk (k : ℕ) : ∀ u, J ((P^k) u) = (Q^k) (J u) := by
    induction k with
    | zero => intro u; rfl
    | succ k ih => intro u; rw [pow_succ,pow_succ]; change J ((P^k) (P u)) = (Q^k) (Q (J u)); rw [ih,h]
  have h₁ := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) P).mapL (ContinuousLinearMap.apply ℂ E u)).mapL J
  have h₂ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) Q).mapL (ContinuousLinearMap.apply ℂ F (J u))
  refine h₁.unique (h₂.congr_fun fun k => ?_)
  change J (((k.factorial:ℂ)⁻¹) • (P^k) u) = ((k.factorial:ℂ)⁻¹) • (Q^k) (J u)
  rw [map_smul,hk]

/-- The products with the weight are dense. -/
theorem lift_dense (hω : Heavy ν ω) (F : Lp ℂ 1 ν) {ε : ℝ} (hε : 0 < ε) : ∃ u : Lp ℂ 2 ν, ‖F - lift hω u‖ ≤ ε := by
  obtain ⟨F₀,hFm,hF₀⟩ := (Lp.aestronglyMeasurable F)
  have hFi : Integrable F₀ ν := (L1.integrable_coeFn F).congr hF₀
  let S (k : ℕ) : Set X := {x | ‖F₀ x‖ ≤ k * ω x^2}
  have hS (k) : MeasurableSet (S k) := measurableSet_le hFm.norm.measurable ((hω.meas.pow_const 2).const_mul _)
  let g (k : ℕ) : X → ℂ := (S k).indicator fun x => F₀ x / (ω x : ℂ)
  have hg (k) : MemLp (g k) 2 ν := by
    refine (hω.mem.const_mul (k:ℂ)).of_le ?_ (ae_of_all _ fun x => ?_)
    · exact ((hFm.measurable.div (Complex.measurable_ofReal.comp hω.meas)).indicator (hS k)).aestronglyMeasurable
    · by_cases hx : x ∈ S k
      · simp only [g,indicator_of_mem hx]
        have hp := hω.pos x
        rw [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le,div_le_iff₀ hp,Complex.norm_natCast]
        have : ‖F₀ x‖ ≤ k * ω x^2 := hx
        calc _ ≤ _ := this
          _ = _ := by ring
      · simp only [g,indicator_of_notMem hx,norm_zero]; exact norm_nonneg _
  have hl : Tendsto (fun k : ℕ => ∫ x, ‖F₀ x - (S k).indicator F₀ x‖ ∂ν) atTop (𝓝 (∫ _x, (0:ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖F₀ x‖) (fun k => ((hFm.sub (hFm.indicator (hS k))).norm).aestronglyMeasurable)
      hFi.norm (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · by_cases hx : x ∈ S k
      · simp [indicator_of_mem hx]
      · simp [indicator_of_notMem hx]
    · obtain ⟨K,hK⟩ := exists_nat_ge (‖F₀ x‖ / ω x^2)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop K] with k hk
      have hp : 0 < ω x^2 := pow_pos (hω.pos x) 2
      have : x ∈ S k := by
        change ‖F₀ x‖ ≤ k * ω x^2
        rw [← div_le_iff₀ hp]
        exact hK.trans (by exact_mod_cast hk)
      rw [indicator_of_mem this,sub_self,norm_zero]
  rw [integral_zero] at hl
  obtain ⟨k,hk⟩ := (hl.eventually (gt_mem_nhds hε)).exists
  refine ⟨(hg k).toLp,le_trans (le_of_eq ?_) hk.le⟩
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [hF₀,Lp.coeFn_sub F (lift hω (hg k).toLp),lift_coe hω (hg k).toLp,(hg k).coeFn_toLp] with x a b c e
  rw [b,Pi.sub_apply,a,c,e]
  congr 2
  by_cases hx : x ∈ S k
  · simp only [g,indicator_of_mem hx]
    have : (ω x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hω.pos x).ne'
    field_simp
  · simp only [g,indicator_of_notMem hx,mul_zero]

/-- The semigroups of increasing bounded symmetric rates converge on `L¹`. -/
theorem jump_limit [SigmaFinite ν] {κ : ℝ → Measure (X × X)} {Λ : ℝ → ℝ≥0} (hκ : ∀ r, Swap ν (κ r) (Λ r)) (hm : Monotone κ) (hω : Heavy ν ω)
    (hinv : ∀ r, ∀ᵐ z ∂κ r, ω z.2 = ω z.1) {L : ℝ → Lp ℂ 1 ν →L[ℂ] Lp ℂ 1 ν} (hL : ∀ r, Runs ν (κ r) (L r))
    {t : ℝ} (ht : 0 ≤ t) (hc : ∀ r, ‖NormedSpace.exp (t • L r)‖ ≤ 1) (F : Lp ℂ 1 ν) :
    ∃ w, Tendsto (fun r => NormedSpace.exp (t • L r) F) atTop (𝓝 w) := by
  rcases ht.eq_or_lt with h | h
  · subst h
    refine ⟨F,tendsto_const_nhds.congr fun r => ?_⟩
    have e : (0:ℝ) • L r = 0 := ContinuousLinearMap.ext fun v => zero_smul ℝ (L r v)
    rw [e,NormedSpace.exp_zero]; rfl
  have hu (u : Lp ℂ 2 ν) : ∃ w, Tendsto (fun r => NormedSpace.exp (t • L r) (lift hω u)) atTop (𝓝 w) := by
    obtain ⟨w,hw⟩ := flow_strong (fun r => motor_nn (hκ r)) (fun r s hrs => motor_mono (hκ r) (hκ s) (hm hrs)) h u
    refine ⟨lift hω w,(((lift hω).continuous.tendsto w).comp hw).congr fun r => ?_⟩
    refine exp_link (lift hω) (fun v => ?_) u
    change lift hω ((-t) • motor (hκ r) v) = t • L r (lift hω v)
    have e₁ : (-t) • motor (hκ r) v = ((-t:ℝ):ℂ) • motor (hκ r) v := (Complex.coe_smul _ _).symm
    have e₂ : t • L r (lift hω v) = (t:ℂ) • L r (lift hω v) := (Complex.coe_smul _ _).symm
    rw [e₁,e₂,map_smul,lift_motor (hκ r) hω (hinv r) (hL r) v,smul_neg,Complex.ofReal_neg,neg_smul,neg_neg]
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
  obtain ⟨u,hu'⟩ := lift_dense hω F (show 0 < ε/3 by positivity)
  obtain ⟨w,hw⟩ := hu u
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hw.cauchySeq (ε/3) (by positivity)
  have hclose (r) : dist (NormedSpace.exp (t • L r) F) (NormedSpace.exp (t • L r) (lift hω u)) ≤ ε/3 := by
    rw [dist_eq_norm,← map_sub]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hc r))).trans hu'
  refine ⟨N,fun r hr s hs => ?_⟩
  have h₁ := hclose r
  have h₂ := hclose s
  have h₃ := hN r hr s hs
  have h₄ := dist_triangle4 (NormedSpace.exp (t • L r) F) (NormedSpace.exp (t • L r) (lift hω u)) (NormedSpace.exp (t • L s) (lift hω u)) (NormedSpace.exp (t • L s) F)
  rw [dist_comm (NormedSpace.exp (t • L s) (lift hω u))] at h₄
  linarith

end Kinetic.Kac.Fixed
end
