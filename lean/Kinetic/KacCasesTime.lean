module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacCasesInput
public import Kinetic.KacCasesMol
public import Kinetic.StabilityResult

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.Outside
open Unique Weak Graze Tail

variable {γ B : ℝ} {φ : Density}

/-- The angular derivative of a differentiable test function. -/
theorem testL_once (h : Differentiable ℝ φ) (z : Pair) (i : Fin 3) :
    testL φ z i = ((fderiv ℝ φ (z.1 + (1/2:ℝ) • z.2) - fderiv ℝ φ (z.1 - (1/2:ℝ) • z.2)) (tangent i z.2)) / 2 := by
  let P := ContinuousLinearMap.fst ℝ Vel Vel
  let Q := (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ Vel Vel
  have ep := (h ((P+Q) z)).hasFDerivAt.comp z (P+Q).hasFDerivAt
  have em := (h ((P-Q) z)).hasFDerivAt.comp z (P-Q).hasFDerivAt
  change fderiv ℝ ((φ ∘ (P+Q)) + (φ ∘ (P-Q))) z (0, tangent i z.2) = _
  rw [(ep.add em).fderiv]
  simp [P,Q]
  ring

/-- Bounded functions with a bounded Lipschitz derivative keep their bounds after mollification. -/
theorem soften_twice (n : ℕ) (h : ContDiff ℝ 1 φ) (hB : 0 ≤ B) (h₀ : ∀ v, |φ v| ≤ B) (h₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ B)
    (h₂ : ∀ v w, ‖fderiv ℝ φ v - fderiv ℝ φ w‖ ≤ B * ‖v-w‖) :
    Mild (mol n φ) B ∧ (∀ v, |mol n φ v| ≤ B) ∧ ∀ v, fderiv ℝ (mol n φ) v = soften n (fderiv ℝ φ) v := by
  have hd (v : Vel) : fderiv ℝ (mol n φ) v = soften n (fderiv ℝ φ) v := by
    rw [soften_mol]
    exact (soften_deriv n h h₀ h₁ v).fderiv
  have hc := h.continuous_fderiv (by simp)
  refine ⟨⟨mol_smooth n h.continuous.locallyIntegrable,hB,fun v => ?_,fun v w => ?_⟩,fun v => ?_,hd⟩
  · rw [hd]; exact soften_bound n h₁ v
  · rw [hd,hd]; exact soften_sub n hc h₁ h₂ v w
  · rw [soften_mol]; exact soften_bound n (g := φ) (fun v => h₀ v) v

/-- The angular derivatives of the mollified functions converge. -/
theorem testL_soften (h : ContDiff ℝ 1 φ) (hB : 0 ≤ B) (h₀ : ∀ v, |φ v| ≤ B) (h₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ B)
    (h₂ : ∀ v w, ‖fderiv ℝ φ v - fderiv ℝ φ w‖ ≤ B * ‖v-w‖) (z : Pair) (i : Fin 3) :
    Tendsto (fun n => testL (mol n φ) z i) atTop (𝓝 (testL φ z i)) := by
  have hc := h.continuous_fderiv (by simp)
  have hl (v) := soften_limit hc h₁ v
  rw [testL_once (h.differentiable (by simp))]
  have e (n) : testL (mol n φ) z i = ((soften n (fderiv ℝ φ) (z.1 + (1/2:ℝ) • z.2) - soften n (fderiv ℝ φ) (z.1 - (1/2:ℝ) • z.2))
      (tangent i z.2)) / 2 := by
    obtain ⟨m₁,-,m₃⟩ := soften_twice n h hB h₀ h₁ h₂
    rw [testL_once (m₁.smooth.differentiable (by simp)),m₃,m₃]
  simp_rw [e]
  have h₃ := ((ContinuousLinearMap.apply ℝ ℝ (tangent i z.2)).continuous.tendsto _).comp
    ((hl (z.1 + (1/2:ℝ) • z.2)).sub (hl (z.1 - (1/2:ℝ) • z.2)))
  exact h₃.div_const 2

/-- The right side of the Landau equation for functions with a Lipschitz derivative. -/
theorem pairing_soften (hl : -4 ≤ γ) (hu : γ < 0) (h : ContDiff ℝ 1 φ) (hB : 0 ≤ B) (h₀ : ∀ v, |φ v| ≤ B)
    (h₁ : ∀ v, ‖fderiv ℝ φ v‖ ≤ B) (h₂ : ∀ v w, ‖fderiv ℝ φ v - fderiv ℝ φ w‖ ≤ B * ‖v-w‖) {u : Density} (ha : Admissible u)
    (hD : productionL γ u < ⊤) :
    Tendsto (fun n => pairing γ .landau (mol n φ) u) atTop
      (𝓝 (2 * ∫ z : Pair, inner ℝ ((-(‖z.2‖ ^ γ)) • selected u z) (testL φ z))) := by
  have hpm : Measurable (fun z : Pair => ‖z.2‖ ^ γ) := by fun_prop
  have hm (n) := (soften_twice n h hB h₀ h₁ h₂).1
  refine Tendsto.const_mul 2 (tendsto_integral_of_dominated_convergence _ (fun n => ?_)
    (landau_majorant hl hu B ha hD hB) (fun n => ae_of_all _ (flux_le (hm n) γ u)) (ae_of_all _ fun p => ?_))
  · exact ((hpm.neg.smul (selected_meas ha.1)).inner (Weak.testL_meas (hm n).smooth)).aestronglyMeasurable
  · simp only [vel_inner]
    have hi := testL_soften h hB h₀ h₁ h₂ p
    exact (((hi 0).const_mul _).add ((hi 1).const_mul _)).add ((hi 2).const_mul _)

/-! ### Tests that depend on the time -/

variable {Φ : ℝ × Vel → ℝ}

/-- Bounds for a twice differentiable function with a compact support. -/
theorem slices (h : ContDiff ℝ 2 Φ) (hc : HasCompactSupport Φ) : ∃ B, 0 ≤ B ∧ (∀ p, |Φ p| ≤ B) ∧
    (∀ p, |fderiv ℝ Φ p (1,0)| ≤ B) ∧ (∀ s, ContDiff ℝ 1 fun v => Φ (s,v)) ∧
    (∀ s v, ‖fderiv ℝ (fun v => Φ (s,v)) v‖ ≤ B) ∧
    ∀ s v w, ‖fderiv ℝ (fun v => Φ (s,v)) v - fderiv ℝ (fun v => Φ (s,v)) w‖ ≤ B * ‖v-w‖ := by
  have hd : ContDiff ℝ 1 (fderiv ℝ Φ) := h.fderiv_right (by norm_num)
  obtain ⟨B₀,hB₀⟩ := hc.exists_bound_of_continuous h.continuous
  obtain ⟨B₁,hB₁⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hd.continuous
  obtain ⟨L,hL⟩ := hd.lipschitzWith_of_hasCompactSupport (hc.fderiv ℝ) (by simp)
  let I := ContinuousLinearMap.inr ℝ ℝ Vel
  have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ ℝ Vel
  have hsl (s : ℝ) (v : Vel) : fderiv ℝ (fun v => Φ (s,v)) v = (fderiv ℝ Φ (s,v)).comp I :=
    (((h.differentiable (by simp)) (s,v)).hasFDerivAt.comp v (hasFDerivAt_prodMk_right s v)).fderiv
  let B := max 0 B₀ + max 0 B₁ + L
  have b₀ : 0 ≤ max 0 B₀ := le_max_left _ _
  have b₁ : 0 ≤ max 0 B₁ := le_max_left _ _
  have b₂ : (0:ℝ) ≤ L := L.coe_nonneg
  have c₀ : B₀ ≤ B := by have := le_max_right 0 B₀; simp only [B]; linarith
  have c₁ : B₁ ≤ B := by have := le_max_right 0 B₁; simp only [B]; linarith
  have c₂ : (L:ℝ) ≤ B := by simp only [B]; linarith
  have hcomp (A : ℝ × Vel →L[ℝ] ℝ) : ‖A.comp I‖ ≤ ‖A‖ :=
    (A.opNorm_comp_le I).trans (mul_le_of_le_one_right (norm_nonneg _) hI)
  refine ⟨B,by positivity,fun p => (hB₀ p).trans c₀,fun p => ?_,fun s => ?_,fun s v => ?_,fun s v w => ?_⟩
  · have h₁ := (fderiv ℝ Φ p).le_opNorm (1,0)
    have h₂ : ‖((1:ℝ),(0:Vel))‖ = 1 := by simp [Prod.norm_def]
    rw [h₂,mul_one] at h₁
    exact h₁.trans ((hB₁ p).trans c₁)
  · exact (h.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  · rw [hsl]
    exact (hcomp _).trans ((hB₁ _).trans c₁)
  · rw [hsl,hsl,← ContinuousLinearMap.sub_comp]
    refine (hcomp _).trans ?_
    have h₁ := hL.dist_le_mul (s,v) (s,w)
    rw [dist_eq_norm,dist_eq_norm] at h₁
    have h₂ : ‖(s,v) - (s,w)‖ = ‖v-w‖ := by simp [Prod.norm_def]
    rw [h₂] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right c₂ (norm_nonneg _))

/-- After mollification in the velocity such a function is a moving test. -/
theorem moving_soften (h : ContDiff ℝ 2 Φ) (hc : HasCompactSupport Φ) {B : ℝ} (hB : 0 ≤ B) (h₀ : ∀ p, |Φ p| ≤ B)
    (h₁ : ∀ p, |fderiv ℝ Φ p (1,0)| ≤ B) (h₂ : ∀ s, ContDiff ℝ 1 fun v => Φ (s,v))
    (h₃ : ∀ s v, ‖fderiv ℝ (fun v => Φ (s,v)) v‖ ≤ B)
    (h₄ : ∀ s v w, ‖fderiv ℝ (fun v => Φ (s,v)) v - fderiv ℝ (fun v => Φ (s,v)) w‖ ≤ B * ‖v-w‖) (n : ℕ) (T : ℝ) :
    Moving (fun s => mol n fun v => Φ (s,v)) (fun s => mol n fun v => fderiv ℝ Φ (s,v) (1,0)) T B B := by
  let Ψ (p : ℝ × Vel) : ℝ := fderiv ℝ Φ p (1,0)
  have hΨ : Continuous Ψ := (h.continuous_fderiv (by simp)).clm_apply continuous_const
  have hm (s) := soften_twice n (h₂ s) hB (fun v => h₀ (s,v)) (h₃ s) (h₄ s)
  refine ⟨fun s _ => (hm s).1,fun s _ => (hm s).2.1,?_,fun s v => ?_,fun v s t hs hst ht => ?_⟩
  · have hm : Measurable (fun x : (ℝ × Vel) × Vel => peak n (x.1.2 - x.2) * Ψ (x.1.1,x.2)) :=
      ((peak_cont n).measurable.comp (by fun_prop)).mul (hΨ.measurable.comp (by fun_prop))
    have := hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Vel))
    have e : Function.uncurry (fun s => mol n fun v => fderiv ℝ Φ (s,v) (1,0)) =
        fun x : ℝ × Vel => ∫ y, peak n (x.2 - y) * Ψ (x.1,y) := funext fun x => mol_apply n _ _
    rw [e]
    exact this.measurable
  · have h₅ : |mol n (fun v => Ψ (s,v)) v| ≤ B := by
      rw [soften_mol]
      exact soften_bound n (g := fun v => Ψ (s,v)) (fun v => h₁ (s,v)) v
    refine h₅.trans (le_mul_of_one_le_right hB ?_)
    linarith [sq_nonneg ‖v‖]
  · have hfund (x : Vel) : Φ (t,x) - Φ (s,x) = ∫ τ in Ioc s t, Ψ (τ,x) := by
      have hder (τ : ℝ) : HasDerivAt (fun τ => Φ (τ,x)) (Ψ (τ,x)) τ := by
        have h₅ : HasDerivAt (fun τ : ℝ => (τ,x)) ((1:ℝ),(0:Vel)) τ := (hasDerivAt_id τ).prodMk (hasDerivAt_const τ x)
        exact ((h.differentiable (by simp)) (τ,x)).hasFDerivAt.comp_hasDerivAt τ h₅
      have hci : IntervalIntegrable (fun τ => Ψ (τ,x)) volume s t :=
        (hΨ.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_of_le hst]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hder τ) hci).symm
    simp only [soften_mol]
    have i₁ (r : ℝ) : Integrable fun y => peak n y • Φ (r,v-y) :=
      soften_int n (g := fun v => Φ (r,v)) (h₂ r).continuous (fun v => h₀ (r,v)) v
    have e₁ : soften n (fun v => Φ (t,v)) v - soften n (fun v => Φ (s,v)) v =
        ∫ y, ∫ τ in Ioc s t, peak n y * Ψ (τ,v-y) := by
      unfold soften
      rw [← integral_sub (i₁ t) (i₁ s)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only
      rw [← smul_sub,hfund,smul_eq_mul,integral_const_mul]
    rw [e₁]
    have hi : Integrable (Function.uncurry fun (y : Vel) (τ : ℝ) => peak n y * Ψ (τ,v-y))
        ((volume : Measure Vel).prod (volume.restrict (Ioc s t))) := by
      have h₅ : Integrable (fun p : Vel × ℝ => peak n p.1 * (1:ℝ)) ((volume : Measure Vel).prod (volume.restrict (Ioc s t))) :=
        (peak_int n).mul_prod (integrable_const (1:ℝ))
      refine (h₅.norm.mul_const B).mono' ?_ (ae_of_all _ fun p => ?_)
      · exact (((peak_cont n).comp continuous_fst).mul (hΨ.comp (by fun_prop))).aestronglyMeasurable
      · change ‖peak n p.1 * Ψ (p.2,v-p.1)‖ ≤ ‖peak n p.1 * 1‖*B
        rw [norm_mul,mul_one]
        exact mul_le_mul_of_nonneg_left (h₁ _) (norm_nonneg _)
    rw [integral_integral_swap hi]
    rfl

/-- The weak form of the Landau equation for twice differentiable tests that depend on the time. -/
theorem landau_moving (hl : -4 ≤ γ) (hu : γ < 0) {f : Path} {T : ℝ} (hf : HSolL γ f T) (h : ContDiff ℝ 2 Φ) (hc : HasCompactSupport Φ)
    {t : ℝ} (ht : t ∈ Ioc 0 T) : (∫ v, Φ (t,v) * f t v) - (∫ v, Φ (0,v) * f 0 v) =
      (∫ s in Ioc 0 t, ∫ v, fderiv ℝ Φ (s,v) (1,0) * f s v) +
      2 * ∫ s in Ioc 0 t, ∫ z : Pair, inner ℝ (naturalL γ (selectedPath f) s z) (testL (fun v => Φ (s,v)) z) := by
  obtain ⟨B,hB,h₀,h₁,h₂,h₃,h₄⟩ := slices h hc
  obtain ⟨hE,he0,hfin,-⟩ := id hf
  have hT : 0 < T := hE.1
  have hadm (s : ℝ) (hs : s ∈ Icc 0 T) := hE.2.2.1 s hs
  have hsub : Ioc 0 t ⊆ Icc 0 T := fun s hs => ⟨hs.1.le,hs.2.trans ht.2⟩
  have hsub' : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hw := wide_landau hl hu
  let ψ (n : ℕ) (s : ℝ) : Density := mol n fun v => Φ (s,v)
  let ψ' (n : ℕ) (s : ℝ) : Density := mol n fun v => fderiv ℝ Φ (s,v) (1,0)
  have hmov (n) := moving_soften h hc hB h₀ h₁ h₂ h₃ h₄ n T
  have heq (n) := (hmov n).weak hl hu hw (K := .landau) trivial hf ht.1 ht.2
  have hcourse := course_of_sol hl hu hT (K := .landau) trivial hf
  have hrun := hcourse.run
  have hΨ : Continuous fun p : ℝ × Vel => fderiv ℝ Φ p (1,0) := (h.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M,hM⟩ := hE.2.2.2
  have hM0 : 0 ≤ M := (add_nonneg (mass_nn (hadm 0 ⟨le_rfl,hT.le⟩)) (energy_nn (hadm 0 ⟨le_rfl,hT.le⟩))).trans (hM 0 ⟨le_rfl,hT.le⟩)
  have hmass (s) (hs : s ∈ Icc 0 T) : mass (f s) ≤ M := by
    have := hM s hs
    have := energy_nn (hadm s hs)
    linarith
  -- averages at one time
  have havg {g : ℕ → Density} {g₀ : Density} (hg : ∀ n, Measurable (g n)) (hgb : ∀ n v, |g n v| ≤ B)
      (hgl : ∀ v, Tendsto (fun n => g n v) atTop (𝓝 (g₀ v))) (s : ℝ) (hs : s ∈ Icc 0 T) :
      Tendsto (fun n => ∫ v, g n v * f s v) atTop (𝓝 (∫ v, g₀ v * f s v)) ∧ ∀ n, |∫ v, g n v * f s v| ≤ B*M := by
    have ha := hadm s hs
    have hle (n v) : ‖g n v * f s v‖ ≤ B * f s v := by
      rw [norm_mul,Real.norm_of_nonneg (ha.2.1 v)]
      exact mul_le_mul_of_nonneg_right (hgb n v) (ha.2.1 v)
    refine ⟨tendsto_integral_of_dominated_convergence (fun v => B * f s v) (fun n => ((hg n).mul ha.1).aestronglyMeasurable)
      (ha.2.2.1.const_mul B) (fun n => ae_of_all _ (hle n)) (ae_of_all _ fun v => (hgl v).mul_const _),fun n => ?_⟩
    have := norm_integral_le_of_norm_le (ha.2.2.1.const_mul B) (ae_of_all _ (hle n))
    rw [integral_const_mul,Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hmass s hs) hB)
  have hψs (n s) : Measurable (ψ n s) := (mol_smooth n (h₂ s).continuous.locallyIntegrable).continuous.measurable
  have hψ'c (s) : Continuous fun v => fderiv ℝ Φ (s,v) (1,0) := hΨ.comp (continuous_const.prodMk continuous_id)
  have hψ's (n s) : Measurable (ψ' n s) := (mol_smooth n (hψ'c s).locallyIntegrable).continuous.measurable
  have hψb (n s v) : |ψ n s v| ≤ B := by
    simp only [ψ,soften_mol]
    exact soften_bound n (g := fun v => Φ (s,v)) (fun v => h₀ (s,v)) v
  have hψ'b (n s v) : |ψ' n s v| ≤ B := by
    simp only [ψ',soften_mol]
    exact soften_bound n (g := fun v => fderiv ℝ Φ (s,v) (1,0)) (fun v => h₁ (s,v)) v
  have hψl (s v) : Tendsto (fun n => ψ n s v) atTop (𝓝 (Φ (s,v))) := by
    simp only [ψ,soften_mol]
    exact soften_limit (g := fun v => Φ (s,v)) (h₂ s).continuous (fun v => h₀ (s,v)) v
  have hψ'l (s v) : Tendsto (fun n => ψ' n s v) atTop (𝓝 (fderiv ℝ Φ (s,v) (1,0))) := by
    simp only [ψ',soften_mol]
    exact soften_limit (g := fun v => fderiv ℝ Φ (s,v) (1,0)) (hψ'c s) (fun v => h₁ (s,v)) v
  have hleft := (havg (fun n => hψs n t) (fun n => hψb n t) (hψl t) t ⟨ht.1.le,ht.2⟩).1.sub
    (havg (fun n => hψs n 0) (fun n => hψb n 0) (hψl 0) 0 ⟨le_rfl,hT.le⟩).1
  -- the two parts of the right side
  have hae : ∀ᵐ s ∂volume.restrict (Ioc 0 t), productionL γ (f s) < ⊤ :=
    ae_restrict_of_ae_restrict_of_subset hsub' (ae_lt_top' hrun.dmeas hrun.fin.ne)
  have jm : Measurable (Function.uncurry f) := hE.2.1
  have hkin (n) : Integrable (fun s => ∫ v, ψ' n s v * f s v) (volume.restrict (Ioc 0 t)) := by
    have hm : Measurable (fun x : ℝ × Vel => ψ' n x.1 x.2 * f x.1 x.2) := (hmov n).meas.mul jm
    refine Integrable.mono' (integrable_const (B*M)) hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (havg (fun n => hψ's n s) (fun n => hψ'b n s) (hψ'l s) s (hsub hs)).2 n
  have hflow (n) : Integrable (fun s => pairing γ .landau (ψ n s) (f s)) (volume.restrict (Ioc 0 t)) := by
    have := (heq n).1.sub (hkin n)
    refine this.congr (ae_of_all _ fun s => ?_)
    simp only [Pi.sub_apply,add_sub_cancel_right,ψ,ψ']
  have hright (n) : (∫ r in Ioc 0 t, (pairing γ .landau (ψ n r) (f r) + ∫ v, ψ' n r v * f r v)) =
      (∫ r in Ioc 0 t, pairing γ .landau (ψ n r) (f r)) + ∫ r in Ioc 0 t, ∫ v, ψ' n r v * f r v :=
    integral_add (hflow n) (hkin n)
  have hL₁ : Tendsto (fun n => ∫ s in Ioc 0 t, ∫ v, ψ' n s v * f s v) atTop
      (𝓝 (∫ s in Ioc 0 t, ∫ v, fderiv ℝ Φ (s,v) (1,0) * f s v)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B*M) (fun n => (hkin n).aestronglyMeasurable) (integrable_const _)
      (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (havg (fun n => hψ's n s) (fun n => hψ'b n s) (hψ'l s) s (hsub hs)).2 n
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (havg (fun n => hψ's n s) (fun n => hψ'b n s) (hψ'l s) s (hsub hs)).1
  obtain ⟨A,hA,hAb⟩ := hw.bound B M
  have hroot : Integrable (fun s => A * Real.sqrt (productionL γ (f s)).toReal) (volume.restrict (Ioc 0 t)) := by
    have h₅ := integrable_toReal_of_lintegral_ne_top hrun.dmeas hrun.fin.ne
    exact ((root_int h₅).mono_measure (Measure.restrict_mono hsub' le_rfl)).const_mul A
  have hL₂ : Tendsto (fun n => ∫ s in Ioc 0 t, pairing γ .landau (ψ n s) (f s)) atTop
      (𝓝 (∫ s in Ioc 0 t, 2 * ∫ z : Pair, inner ℝ (naturalL γ (selectedPath f) s z) (testL (fun v => Φ (s,v)) z))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => (hflow n).aestronglyMeasurable) hroot (fun n => ?_) ?_
    · filter_upwards [hae,ae_restrict_mem measurableSet_Ioc] with s hs hm
      exact hAb _ (soften_twice n (h₂ s) hB (fun v => h₀ (s,v)) (h₃ s) (h₄ s)).1 _ (hadm s (hsub hm)) (hM s (hsub hm)) hs
    · filter_upwards [hae,ae_restrict_mem measurableSet_Ioc] with s hs hm
      exact pairing_soften hl hu (h₂ s) hB (fun v => h₀ (s,v)) (h₃ s) (h₄ s) (hadm s (hsub hm)) hs
  rw [integral_const_mul] at hL₂
  refine (tendsto_nhds_unique (hleft.congr fun n => ?_) (hL₂.add hL₁)).trans (add_comm _ _)
  exact ((heq n).2.trans (hright n))

end Kinetic.Outside
end
