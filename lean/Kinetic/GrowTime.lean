module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GrowSeq
public import Kinetic.UniqueClosing

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Grow

open Unique Weak Graze Tail

variable {γ R B C C₂ T S₀ : ℝ} {κ : ℕ} {K : Dynamics} {r ρ : ℝ → Density} {p : ℝ → Vel → Covector} {A : ℝ → Vel → Hessian}

/-- A speed with a bound at every point. -/
def clip (C : ℝ) (κ : ℕ) (r : ℝ → Density) (t : ℝ) (y : Vel) : ℝ := if |r t y| ≤ C*lift y^κ then r t y else 0

theorem clip_meas (hr : Measurable (Function.uncurry r)) : Measurable (Function.uncurry (clip C κ r)) :=
  Measurable.ite (measurableSet_le hr.abs (by unfold lift; fun_prop)) hr measurable_const

theorem clip_le (hC : 0 ≤ C) (r : ℝ → Density) (t : ℝ) (y : Vel) : |clip C κ r t y| ≤ C*lift y^κ := by
  unfold clip
  split_ifs with h
  · exact h
  · rw [abs_zero]
    exact mul_nonneg hC (pow_nonneg (lift_pos y).le _)

theorem clip_loc (hC : 0 ≤ C) (hr : Measurable (Function.uncurry r)) (t : ℝ) : LocallyIntegrable (clip C κ r t) := by
  have hc : Continuous fun v : Vel => C*lift v^κ := continuous_const.mul (lift_cont.pow κ)
  refine hc.locallyIntegrable.mono ((clip_meas (C := C) (κ := κ) hr).comp (measurable_prodMk_left (x := t))).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (mul_nonneg hC (pow_nonneg (lift_pos v).le _))]
  exact clip_le hC r t v

theorem mol_joint (n : ℕ) (hr : Measurable (Function.uncurry r)) : Measurable (Function.uncurry fun t => mol n (r t)) := by
  have q₁ : Measurable fun y : (ℝ × Vel) × Vel => y.1.2-y.2 := by fun_prop
  have q₂ : Measurable fun y : (ℝ × Vel) × Vel => (y.1.1,y.2) := by fun_prop
  have hkm : Measurable fun y : (ℝ × Vel) × Vel => peak n (y.1.2-y.2) * r y.1.1 y.2 :=
    ((peak_smooth n).continuous.measurable.comp q₁).mul (hr.comp q₂)
  have h₁ := hkm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Vel))
  have he : Function.uncurry (fun t => mol n (r t)) = fun y : ℝ × Vel => ∫ z, peak n (y.2-z) * r y.1 z := by
    ext y
    exact mol_apply n _ _
  rw [he]
  exact h₁.measurable

/-- The mollified exponents along the time. -/
theorem mol_change (hC : 0 ≤ C) (hρ : ∀ t ∈ Icc 0 T, LocallyIntegrable (ρ t)) (hr : Measurable (Function.uncurry r))
    (hrb : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ v, |r t v| ≤ C*lift v^κ)
    (hch : ∀ v s t, 0 ≤ s → s ≤ t → t ≤ T → ρ t v - ρ s v = ∫ τ in Ioc s t, r τ v) (n : ℕ) (v : Vel) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    IntegrableOn (fun τ => mol n (clip C κ r τ) v) (Ioc s t) ∧
    mol n (ρ t) v - mol n (ρ s) v = ∫ τ in Ioc s t, mol n (clip C κ r τ) v := by
  have hrm := clip_meas (C := C) (κ := κ) hr
  have hsm : s ∈ Icc 0 T := ⟨hs,hst.trans ht⟩
  have htm : t ∈ Icc 0 T := ⟨hs.trans hst,ht⟩
  obtain ⟨k₁,k₂⟩ := peak_shift n v
  have hsub : Ioc s t ⊆ Ioc 0 T := Ioc_subset_Ioc hs ht
  have hae : ∀ᵐ y : Vel, ∀ᵐ τ ∂volume.restrict (Ioc s t), clip C κ r τ y = r τ y := by
    have h₁ : ∀ᵐ τ ∂volume.restrict (Ioc s t), ∀ᵐ y : Vel, clip C κ r τ y = r τ y := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hrb] with τ hτ
      filter_upwards [hτ] with y hy using if_pos hy
    exact (Measure.ae_ae_comm (p := fun τ y => clip C κ r τ y = r τ y) (measurableSet_eq_fun hrm hr)).mp h₁
  have q₄ : Measurable fun x : ℝ × Vel => peak n (v-x.2) :=
    (peak_smooth n).continuous.measurable.comp (measurable_const.sub measurable_snd)
  have hi : Integrable (fun x : ℝ × Vel => peak n (v-x.2) * clip C κ r x.1 x.2) ((volume.restrict (Ioc s t)).prod volume) := by
    have hb : Integrable (fun x : ℝ × Vel => (1:ℝ) * (peak n (v-x.2) * (C*(2^κ*lift v^κ))))
        ((volume.restrict (Ioc s t)).prod volume) := (integrable_const (1:ℝ)).mul_prod (k₁.mul_const _)
    refine hb.mono' (q₄.mul hrm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_mul,Real.norm_of_nonneg (peak_nn n _),Real.norm_eq_abs,one_mul]
    by_cases hx : peak n (v-x.2) = 0
    · rw [hx,zero_mul,zero_mul]
    · refine mul_le_mul_of_nonneg_left ((clip_le hC r x.1 x.2).trans (mul_le_mul_of_nonneg_left ?_ hC)) (peak_nn n _)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (lift_pos _).le (lift_near (peak_near hx)).1 κ
  have hiv : IntegrableOn (fun τ => mol n (clip C κ r τ) v) (Ioc s t) := by
    have e : (fun τ => mol n (clip C κ r τ) v) = fun τ => ∫ y, peak n (v-y) * clip C κ r τ y := funext fun τ => mol_apply n _ v
    rw [e]
    exact hi.integral_prod_left
  refine ⟨hiv,?_⟩
  simp only [mol_apply]
  rw [integral_integral_swap hi,← integral_sub (peak_mul_int n v (hρ t htm)) (peak_mul_int n v (hρ s hsm))]
  refine integral_congr_ae (hae.mono fun y hy => ?_)
  simp only
  rw [integral_const_mul,integral_congr_ae hy,← hch y s t hs hst ht]
  ring

theorem cutAt_double {φ : Density} (hC : 0 ≤ C) (h : ∀ v, |φ v| ≤ C*lift v^κ) (r : ℝ) (v : Vel) :
    |cutAt r φ v| ≤ 3*C*lift v^κ := by
  have h₀ := h 0
  have e : lift (0:Vel) = 1 := by simp [lift]
  rw [e,one_pow,mul_one] at h₀
  have h₁ := h v
  have h₂ : C ≤ C*lift v^κ := le_mul_of_one_le_right hC (one_le_pow₀ (lift_one v))
  have h₃ : |plateau (r⁻¹ • v) * (φ v - φ 0)| ≤ |φ v - φ 0| := by
    rw [abs_mul,abs_of_nonneg plateau.nonneg]
    exact mul_le_of_le_one_left (abs_nonneg _) plateau.le_one
  have h₄ := abs_sub (φ v) (φ 0)
  unfold cutAt
  refine (abs_add_le _ _).trans ?_
  linarith

/-- The test exponents are admitted test functions that depend on the time. -/
theorem moving_seq (hκ : 1 ≤ κ) (hC₂ : 0 ≤ C₂) (hJ : ∀ t ∈ Icc 0 T, Steep (ρ t) (p t) (A t) C κ)
    (hr : Measurable (Function.uncurry r)) (hrb : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ v, |r t v| ≤ C₂*lift v^κ)
    (hch : ∀ v s t, 0 ≤ s → s ≤ t → t ≤ T → ρ t v - ρ s v = ∫ τ in Ioc s t, r τ v) (n : ℕ)
    (hS : ∀ t ∈ Icc 0 T, |mol n (ρ t) 0| ≤ S₀) : ∃ B' C',
    Moving (fun t => seq K n (ρ t)) (fun t => cutAt ((n:ℝ)+1) (mol n (clip C₂ κ r t))) T B' C' := by
  obtain ⟨D,hD,hcut⟩ := rise_cut
  let ν := (n:ℝ)+1
  have hν : 1 ≤ ν := by simp only [ν]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let B₀ := 2^κ*C+1
  let K₁ := B₀*(1+2*ν)^κ*(2*ν)
  let K₂ := 3*(2^κ*C₂)*(1+2*ν)^κ
  have hK₂ : 0 ≤ K₂ := by positivity
  have hrise (t : ℝ) (ht : t ∈ Icc 0 T) : Rise (smoothed K n (ρ t)) B₀ κ := smoothed_rise hκ (hJ t ht) n
  have hz (t : ℝ) : smoothed K n (ρ t) 0 = mol n (ρ t) 0 := by unfold smoothed; rw [refL_zero,sub_zero]
  have hmj : Measurable (Function.uncurry fun t => mol n (clip C₂ κ r t)) := mol_joint n (clip_meas hr)
  have hmb (t : ℝ) (v : Vel) : |mol n (clip C₂ κ r t) v| ≤ 2^κ*C₂*lift v^κ := mol_power n hC₂ (ae_of_all _ (clip_le hC₂ r t)) v
  refine ⟨D*B₀*(1+2*ν)^κ,|S₀|+|K₁|+K₂,fun t ht => (hcut _ _ _ (hrise t ht) ν hν).2,fun t ht v => ?_,?_,fun t v => ?_,
    fun v s t hs hst ht => ?_⟩
  · have := cutAt_bound (hrise t ht) (by linarith : 0 < ν) v
    rw [hz] at this
    have h₁ := (hS t ht).trans (le_abs_self S₀)
    have h₂ : B₀*(1+2*ν)^κ*(2*ν) ≤ |K₁| := le_abs_self _
    exact this.trans (by linarith)
  · have h₁ : Measurable fun x : ℝ × Vel => mol n (clip C₂ κ r x.1) 0 :=
      hmj.comp (by fun_prop : Measurable fun x : ℝ × Vel => (x.1,(0:Vel)))
    have h₂ : Measurable fun x : ℝ × Vel => plateau (((n:ℝ)+1)⁻¹ • x.2) :=
      (plateau.continuous.measurable.comp (measurable_const_smul (((n:ℝ)+1)⁻¹))).comp measurable_snd
    exact h₁.add (h₂.mul (hmj.sub h₁))
  · have hb : |cutAt ν (mol n (clip C₂ κ r t)) v| ≤ K₂ := by
      rcases le_total (2*ν) ‖v‖ with hv|hv
      · rw [cutAt_out (by linarith) hv]
        have h₀ := hmb t 0
        have e : lift (0:Vel) = 1 := by simp [lift]
        rw [e,one_pow,mul_one] at h₀
        have h₁ : (1:ℝ) ≤ (1+2*ν)^κ := one_le_pow₀ (by linarith)
        have h₂ : 0 ≤ 2^κ*C₂ := by positivity
        have h₃ := le_mul_of_one_le_right h₂ h₁
        simp only [K₂]
        linarith
      · refine (cutAt_double (by positivity : 0 ≤ 2^κ*C₂) (hmb t) ν v).trans ?_
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lift_pos v).le ?_ κ) (by positivity)
        unfold lift
        linarith
    refine hb.trans ?_
    have h₁ : K₂ ≤ |S₀|+|K₁|+K₂ := by linarith [abs_nonneg S₀,abs_nonneg K₁]
    exact h₁.trans (le_mul_of_one_le_right (hK₂.trans h₁) (by linarith [sq_nonneg ‖v‖]))
  · have hloc (t : ℝ) (ht : t ∈ Icc 0 T) := (hJ t ht).jet.1.1
    obtain ⟨i₁,e₁⟩ := mol_change hC₂ hloc hr hrb hch n v hs hst ht
    obtain ⟨i₀,e₀⟩ := mol_change hC₂ hloc hr hrb hch n 0 hs hst ht
    have i₂ : IntegrableOn (fun τ => mol n (clip C₂ κ r τ) v - mol n (clip C₂ κ r τ) 0) (Ioc s t) := i₁.sub i₀
    unfold seq cutAt smoothed
    rw [integral_add i₀ (i₂.const_mul _),integral_const_mul,integral_sub i₁ i₀,← e₁,← e₀]
    ring

/-- The mass of the comparison state does not change. -/
theorem mass_lift {M : Density} {m : ℝ} {j : ℕ} (hκj : κ ≤ j) (hC : 0 ≤ C) {g : Path}
    (hg : ∀ t ∈ Icc 0 T, g t = tilt M (ρ t)) (hgm : Measurable (Function.uncurry g)) (hgL : ∀ t ∈ Icc 0 T, Load m j (g t))
    (hr : Measurable (Function.uncurry r)) (hrb : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ v, |r t v| ≤ C*lift v^κ)
    (hac : ∀ v, AbsolutelyContinuousOnInterval (fun s => ρ s v) 0 T)
    (hd : ∀ v, ∀ᵐ t ∂volume.restrict (Ioc 0 T), HasDerivAt (fun s => ρ s v) (r t v) t)
    (hz : ∀ᵐ t ∂volume.restrict (Ioc 0 T), (∫ v, g t v * r t v) = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    mass (g t) = mass (g 0) := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.trans ht.2⟩
  have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hpt (v : Vel) : g t v - g 0 v = ∫ τ in Ioc 0 t, g τ v * r τ v := by
    have hac' : AbsolutelyContinuousOnInterval (fun s => ρ s v) 0 t := (hac v).mono (by
      rw [uIcc_of_le ht.1,uIcc_of_le h0.2]; exact Icc_subset_Icc_right ht.2)
    obtain ⟨B',hB'⟩ := hac'.exists_bound
    have hlip : ∃ L, LipschitzOnWith L Real.exp (Icc (-B') B') := by
      have := (Real.contDiff_exp (n := 1)).contDiffOn (s := Icc (-B') B')
      exact this.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
    obtain ⟨L,hL⟩ := hlip
    have he : AbsolutelyContinuousOnInterval (Real.exp ∘ fun s => ρ s v) 0 t :=
      hL.comp_absolutelyContinuousOnInterval (fun s hs => abs_le.mp (hB' s hs)) hac'
    have h₁ := he.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le ht.1] at h₁
    have h₂ : ∀ᵐ τ ∂volume.restrict (Ioc 0 t), M v * deriv (Real.exp ∘ fun s => ρ s v) τ = g τ v * r τ v := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hd v),ae_restrict_mem measurableSet_Ioc] with τ hτ hm
      have h₃ : HasDerivAt (Real.exp ∘ fun s => ρ s v) (Real.exp (ρ τ v) * r τ v) τ := hτ.exp
      rw [h₃.deriv,hg τ (Ioc_subset_Icc_self (hsub hm))]
      unfold tilt
      ring
    rw [← integral_congr_ae h₂,integral_const_mul,h₁,hg t ht,hg 0 h0]
    unfold tilt
    simp only [Function.comp_apply]
    ring
  have hjm : Measurable (fun x : ℝ × Vel => g x.1 x.2 * r x.1 x.2) := hgm.mul hr
  have hji : Integrable (fun x : ℝ × Vel => g x.1 x.2 * r x.1 x.2) ((volume.restrict (Ioc 0 t)).prod volume) := by
    have hrb' := ae_restrict_of_ae_restrict_of_subset hsub hrb
    have hle {τ : ℝ} (hτ : ∀ᵐ v, |r τ v| ≤ C*lift v^κ) (hm : τ ∈ Icc 0 T) :
        ∀ᵐ v, ‖g τ v * r τ v‖ ≤ C*(lift v^κ * g τ v) := by
      filter_upwards [hτ] with v hv
      have hp := (hgL τ hm).nn v
      rw [norm_mul,Real.norm_of_nonneg hp,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hv hp).trans (le_of_eq (by ring))
    rw [integrable_prod_iff hjm.aestronglyMeasurable]
    constructor
    · filter_upwards [hrb',ae_restrict_mem measurableSet_Ioc] with τ hτ hm
      have hmT := Ioc_subset_Icc_self (hsub hm)
      exact (((hgL τ hmT).low hκj).int.const_mul C).mono' (hjm.comp measurable_prodMk_left).aestronglyMeasurable (hle hτ hmT)
    · refine (integrable_const (C*m)).mono' hjm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [hrb',ae_restrict_mem measurableSet_Ioc] with τ hτ hm
      have hmT := Ioc_subset_Icc_self (hsub hm)
      rw [Real.norm_of_nonneg (integral_nonneg fun v => norm_nonneg _)]
      have h₁ := integral_mono_of_nonneg (ae_of_all _ fun v => norm_nonneg (g τ v * r τ v))
        (((hgL τ hmT).low hκj).int.const_mul C) (hle hτ hmT)
      rw [integral_const_mul] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_left ((hgL τ hmT).low hκj).mom hC)
  have h₁ : mass (g t) - mass (g 0) = ∫ v, ∫ τ in Ioc 0 t, g τ v * r τ v := by
    unfold mass
    rw [← integral_sub (hgL t ht).zero.1 (hgL 0 h0).zero.1]
    exact integral_congr_ae (ae_of_all _ hpt)
  have h₂ := integral_integral_swap (f := fun τ v => g τ v * r τ v) hji
  rw [← h₂,integral_eq_zero_of_ae (ae_restrict_of_ae_restrict_of_subset hsub hz)] at h₁
  linarith

/-- The facts along the time for a solution that satisfies the entropy inequality. The kernel need not have a comparison function. -/
theorem course_plain (hl : -4 ≤ γ) (hg : γ < 0) (hT : 0 < T) (hK : Plain K) {f : Path} (hf : Sol γ K f T)
    (hi : InequalityH f (prodD γ K) T) : Course γ K T (mass (f 0) + energy (f 0)) (entropy (f 0)) f := by
  have hE := sol_energy hf
  have hcons : ∀ t ∈ Icc 0 T, SameMoments (f t) (f 0) := by
    cases K with
    | landau => exact landau_conserves hl hg hT f hf
    | boltzmann b =>
      obtain ⟨h₁,h₂,h₃⟩ : Measurable b ∧ (∀ θ, 0 ≤ b θ) ∧ angularMoment b 2 < ⊤ := hK
      exact boltzmann_conserves hl hg h₁ (fun θ _ => h₂ θ) h₃ hT f hf
  have hdm : AEMeasurable (prodD γ K ∘ f) (volume.restrict (Ioc 0 T)) := by
    cases K with
    | boltzmann b => exact (productionB_meas (γ := γ) (show Measurable b from hK.1) hf.1.2.1).aemeasurable
    | landau => exact sol_measurable (K := .landau) trivial hf
  refine ⟨⟨hT,hE.2.1,hE.2.2.1,fun t ht => ?_,fun t ht => (hi t ht).1,le_rfl,hdm,(sol_data hf).2,fun t ht => (hi t ht).2.2⟩,
    evolves_of_sol hf,hcons⟩
  obtain ⟨h₁,_,h₂⟩ := hcons t ht
  rw [h₁,h₂]

end Grow

end Kinetic
end
