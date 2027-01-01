module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.UniqueValue
public import Kinetic.UniqueTime
public import Kinetic.Claims

@[expose] public section
noncomputable section
open MeasureTheory Filter Set InformationTheory
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Unique

open Weak Graze Tail

variable {γ R T : ℝ} {K : Dynamics}

/-- The relative entropy in terms of the entropy and of linear functionals. -/
theorem gap_formula {m θ : ℝ} (e : Vel) (hm : 0 < m) (hθ : 0 < θ) {ρ u : Density} (hρ : Measurable ρ)
    (hR : ∀ᵐ v, |ρ v| ≤ R) (hu : Admissible u) (hi : EntropyFinite u) :
    Integrable (fun v => tilt (maxwellian m e θ) ρ v * klFun (u v/tilt (maxwellian m e θ) ρ v)) ∧
    Integrable (fun v => ρ v * u v) ∧
    gap u (tilt (maxwellian m e θ) ρ) = entropy u -
      (Real.log (m * (2 * Real.pi * θ) ^ (-3/2 : ℝ)) * mass u - around e u/(2*θ)) - (∫ v, ρ v * u v) - mass u +
        mass (tilt (maxwellian m e θ) ρ) := by
  set M := maxwellian m e θ
  have hM : ExactMaxwellian M := ⟨m,hm,e,θ,hθ,rfl⟩
  obtain ⟨A₀,a,hA₀,ha,hMm,hMp,hMl⟩ := exact_below hM
  have B₀ : Below (A₀*Real.exp R) a (tilt M ρ) := tilt_below hA₀ hMm hMp hMl hρ hR
  have hg := B₀.admissible (mul_pos hA₀ (Real.exp_pos R)) ha
  let c := Real.log (m * (2 * Real.pi * θ) ^ (-3/2 : ℝ))
  have i₁ := hu.2.2.1.const_mul c
  have i₂ := (around_int e hu).1.div_const (2*θ)
  have i₃ : Integrable (fun v => ρ v * u v) := by
    refine (hu.2.2.1.const_mul R).mono' (hρ.mul hu.1).aestronglyMeasurable (hR.mono fun v hv => ?_)
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (hu.2.1 v)]
    exact mul_le_mul_of_nonneg_right hv (hu.2.1 v)
  have i₄ : Integrable (fun v => c * u v - ‖v-e‖^2 * u v/(2*θ)) := i₁.sub i₂
  have hpt (v : Vel) : tilt M ρ v * klFun (u v/tilt M ρ v) =
      (((u v * Real.log (u v) - (c * u v - ‖v-e‖^2 * u v/(2*θ))) - ρ v * u v) - u v) + tilt M ρ v := by
    rw [scaled_kl (B₀.pos v) (hu.2.1 v)]
    have : Real.log (tilt M ρ v) = c - ‖v-e‖^2/(2*θ) + ρ v := by
      unfold tilt
      rw [Real.log_mul (hMp v).ne' (Real.exp_pos _).ne',Real.log_exp,maxwell_log e hm hθ v]
    rw [this]
    ring
  have j₁ : Integrable (fun v => u v * Real.log (u v) - (c * u v - ‖v-e‖^2 * u v/(2*θ))) := hi.sub i₄
  have j₂ : Integrable (fun v => (u v * Real.log (u v) - (c * u v - ‖v-e‖^2 * u v/(2*θ))) - ρ v * u v) := j₁.sub i₃
  have j₃ : Integrable (fun v => ((u v * Real.log (u v) - (c * u v - ‖v-e‖^2 * u v/(2*θ))) - ρ v * u v) - u v) :=
    j₂.sub hu.2.2.1
  refine ⟨?_,i₃,?_⟩
  · simp_rw [hpt]
    exact j₃.add hg.2.2.1
  · unfold gap
    simp_rw [hpt]
    rw [integral_add j₃ hg.2.2.1,integral_sub j₂ hu.2.2.1,integral_sub j₁ i₃,integral_sub hi i₄,integral_sub i₁ i₂,
      integral_const_mul,integral_div]
    rfl

theorem rel_gap {u g : Density} (hu : Admissible u) (hg : ∀ v, 0 < g v)
    (hi : Integrable (fun v => g v * klFun (u v/g v))) : rel u g = ENNReal.ofReal (gap u g) := by
  unfold rel gap
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun v =>
    mul_nonneg (hg v).le (klFun_nonneg (div_nonneg (hu.2.1 v) (hg v).le)))]
  refine lintegral_congr fun v => ?_
  rw [relativePoint,if_neg (hg v).ne']

/-- A mollified speed with a bound at every point. -/
def tame (C : ℝ) (r : ℝ → Density) (t : ℝ) (y : Vel) : ℝ := if |r t y| ≤ C*(1+‖y‖^2) then r t y else 0

theorem tame_meas {C : ℝ} {r : ℝ → Density} (hr : Measurable (Function.uncurry r)) :
    Measurable (Function.uncurry (tame C r)) :=
  Measurable.ite (measurableSet_le hr.abs (by fun_prop)) hr measurable_const

theorem tame_le {C : ℝ} (hC : 0 ≤ C) (r : ℝ → Density) (t : ℝ) (y : Vel) : |tame C r t y| ≤ C*(1+‖y‖^2) := by
  unfold tame
  split_ifs with h
  · exact h
  · rw [abs_zero]
    positivity

theorem mol_growth (n : ℕ) {C : ℝ} (hC : 0 ≤ C) {r : Density} (hr : ∀ y, |r y| ≤ C*(1+‖y‖^2)) (v : Vel) :
    |mol n r v| ≤ 3*C*(1+‖v‖^2) := by
  obtain ⟨h₁,h₂⟩ := peak_shift n v
  rw [mol_apply]
  have := norm_integral_le_of_norm_le (f := fun t => peak n (v-t) * r t) (h₁.mul_const (3*C*(1+‖v‖^2)))
    (ae_of_all _ fun t => by
      rw [norm_mul,Real.norm_of_nonneg (peak_nn n _),Real.norm_eq_abs]
      by_cases ht : v - t ∈ Metric.ball (0:Vel) (bump n).rOut
      · refine mul_le_mul_of_nonneg_left ((hr t).trans ?_) (peak_nn n _)
        rw [Metric.mem_ball,dist_zero_right] at ht
        have hle : (bump n).rOut ≤ 1 := by
          change 1/((n:ℝ)+1) ≤ 1
          rw [div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        have h₃ : ‖t‖ ≤ ‖v‖+1 := by
          have := norm_sub_norm_le t v
          rw [norm_sub_rev] at this
          linarith
        have h₄ := pow_le_pow_left₀ (norm_nonneg t) h₃ 2
        have h₅ : 1+‖t‖^2 ≤ 3*(1+‖v‖^2) := by nlinarith [sq_nonneg (‖v‖-1)]
        have := mul_le_mul_of_nonneg_left h₅ hC
        linarith
      · have : peak n (v-t) = 0 := by
          by_contra hn
          exact ht (by rw [← (bump n).support_normed_eq (μ := volume)]; exact hn)
        rw [this,zero_mul,zero_mul])
  rwa [integral_mul_const,h₂,one_mul,Real.norm_eq_abs] at this

/-- The mollified exponent is an admitted test function that depends on the time. -/
theorem moving_exponent {ρ r : ℝ → Density} {p : ℝ → Vel → Covector} {A : ℝ → Vel → Hessian} {C : ℝ} (hC : 0 ≤ C)
    (hJ : ∀ t ∈ Icc 0 T, Jet (ρ t) (p t) (A t) R) (hr : Measurable (Function.uncurry r))
    (hrb : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ v, |r t v| ≤ C*(1+‖v‖^2))
    (hch : ∀ v s t, 0 ≤ s → s ≤ t → t ≤ T → ρ t v - ρ s v = ∫ τ in Ioc s t, r τ v) (n : ℕ) :
    Moving (fun t => mol n (ρ t)) (fun t => mol n (tame C r t)) T R (|R| + 3*C) := by
  have hrm := tame_meas (C := C) hr
  have q₁ : Measurable fun y : (ℝ × Vel) × Vel => y.1.2-y.2 := by fun_prop
  have q₂ : Measurable fun y : (ℝ × Vel) × Vel => (y.1.1,y.2) := by fun_prop
  have hkm : Measurable fun y : (ℝ × Vel) × Vel => peak n (y.1.2-y.2) * tame C r y.1.1 y.2 :=
    ((peak_smooth n).continuous.measurable.comp q₁).mul (hrm.comp q₂)
  have q₃ (v : Vel) : Measurable fun y : Vel => peak n (v-y) :=
    (peak_smooth n).continuous.measurable.comp (measurable_const.sub measurable_id)
  have q₄ (v : Vel) : Measurable fun x : ℝ × Vel => peak n (v-x.2) := (q₃ v).comp measurable_snd
  refine ⟨fun t ht => (hJ t ht).mild n,fun t ht v => ?_,?_,fun t v => ?_,fun v s t hs hst ht => ?_⟩
  · have := mol_bound n (hJ t ht).zero v
    linarith [le_abs_self R]
  · have h₁ := hkm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Vel))
    have he : Function.uncurry (fun t => mol n (tame C r t)) =
        fun y : ℝ × Vel => ∫ z, peak n (y.2-z) * tame C r y.1 z := by
      ext y
      exact mol_apply n _ _
    rw [he]
    exact h₁.measurable
  · refine (mol_growth n hC (tame_le hC r t) v).trans ?_
    have : 0 ≤ |R| * (1+‖v‖^2) := by positivity
    linarith
  · have hsm : s ∈ Icc 0 T := ⟨hs,hst.trans ht⟩
    have htm : t ∈ Icc 0 T := ⟨hs.trans hst,ht⟩
    obtain ⟨k₁,k₂⟩ := peak_shift n v
    have pint {u : Density} (hu : Measurable u) (hub : ∀ᵐ v, |u v| ≤ R) : Integrable fun y => peak n (v-y) * u y := by
      refine (k₁.mul_const R).mono' ((q₃ v).mul hu).aestronglyMeasurable
        (hub.mono fun y hy => ?_)
      rw [norm_mul,Real.norm_of_nonneg (peak_nn n _),Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hy (peak_nn n _)
    have hsub : Ioc s t ⊆ Ioc 0 T := Ioc_subset_Ioc hs ht
    -- almost everywhere the cut of the speed does nothing
    have hae : ∀ᵐ y : Vel, ∀ᵐ τ ∂volume.restrict (Ioc s t), tame C r τ y = r τ y := by
      have h₁ : ∀ᵐ τ ∂volume.restrict (Ioc s t), ∀ᵐ y : Vel, tame C r τ y = r τ y := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hrb] with τ hτ
        filter_upwards [hτ] with y hy using if_pos hy
      exact (Measure.ae_ae_comm (p := fun τ y => tame C r τ y = r τ y) (measurableSet_eq_fun hrm hr)).mp h₁
    have hi : Integrable (fun x : ℝ × Vel => peak n (v-x.2) * tame C r x.1 x.2)
        ((volume.restrict (Ioc s t)).prod volume) := by
      have hb : Integrable (fun x : ℝ × Vel => (1:ℝ) * (peak n (v-x.2) * (C*(1+(‖v‖+1)^2))))
          ((volume.restrict (Ioc s t)).prod volume) := (integrable_const (1:ℝ)).mul_prod (k₁.mul_const _)
      refine hb.mono' ((q₄ v).mul hrm).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [norm_mul,Real.norm_of_nonneg (peak_nn n _),Real.norm_eq_abs,one_mul]
      by_cases hx : v - x.2 ∈ Metric.ball (0:Vel) (bump n).rOut
      · refine mul_le_mul_of_nonneg_left ((tame_le hC r x.1 x.2).trans (mul_le_mul_of_nonneg_left ?_ hC)) (peak_nn n _)
        rw [Metric.mem_ball,dist_zero_right] at hx
        have hle : (bump n).rOut ≤ 1 := by
          change 1/((n:ℝ)+1) ≤ 1
          rw [div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        have h₃ : ‖x.2‖ ≤ ‖v‖+1 := by
          have := norm_sub_norm_le x.2 v
          rw [norm_sub_rev] at this
          linarith
        have h₄ := pow_le_pow_left₀ (norm_nonneg x.2) h₃ 2
        linarith
      · have : peak n (v-x.2) = 0 := by
          by_contra hn
          exact hx (by rw [← (bump n).support_normed_eq (μ := volume)]; exact hn)
        rw [this,zero_mul,zero_mul]
    simp only [mol_apply]
    rw [integral_integral_swap hi,← integral_sub (pint (hJ t htm).meas (hJ t htm).zero) (pint (hJ s hsm).meas (hJ s hsm).zero)]
    refine integral_congr_ae (hae.mono fun y hy => ?_)
    simp only
    rw [integral_const_mul,integral_congr_ae hy,← hch y s t hs hst ht]
    ring

/-- The mass of the comparison state does not change. -/
theorem mass_constant {M : Density} {ρ r : ℝ → Density} {C B : ℝ} (hC : 0 ≤ C) (hMm : Measurable M) (hMp : ∀ v, 0 < M v)
    {g : Path} (hg : ∀ t ∈ Icc 0 T, g t = tilt M (ρ t)) (hgm : Measurable (Function.uncurry g))
    (hgi : ∀ t ∈ Icc 0 T, Integrable (fun v => (1+‖v‖^2) * g t v) ∧ (∫ v, (1+‖v‖^2) * g t v) ≤ B)
    (hgI : ∀ t ∈ Icc 0 T, Integrable (g t))
    (hr : Measurable (Function.uncurry r)) (hrb : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ v, |r t v| ≤ C*(1+‖v‖^2))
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
    have hle {τ : ℝ} (hτ : ∀ᵐ v, |r τ v| ≤ C*(1+‖v‖^2)) (hm : τ ∈ Icc 0 T) :
        ∀ᵐ v, ‖g τ v * r τ v‖ ≤ C*((1+‖v‖^2) * g τ v) := by
      filter_upwards [hτ] with v hv
      have hp : 0 ≤ g τ v := by rw [hg τ hm]; exact (mul_pos (hMp v) (Real.exp_pos _)).le
      rw [norm_mul,Real.norm_of_nonneg hp,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hv hp).trans (le_of_eq (by ring))
    rw [integrable_prod_iff hjm.aestronglyMeasurable]
    constructor
    · filter_upwards [hrb',ae_restrict_mem measurableSet_Ioc] with τ hτ hm
      have hmT := Ioc_subset_Icc_self (hsub hm)
      exact ((hgi τ hmT).1.const_mul C).mono' (hjm.comp measurable_prodMk_left).aestronglyMeasurable (hle hτ hmT)
    · refine (integrable_const (C*B)).mono' hjm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [hrb',ae_restrict_mem measurableSet_Ioc] with τ hτ hm
      have hmT := Ioc_subset_Icc_self (hsub hm)
      rw [Real.norm_of_nonneg (integral_nonneg fun v => norm_nonneg _)]
      have h₁ := integral_mono_of_nonneg (ae_of_all _ fun v => norm_nonneg (g τ v * r τ v))
        ((hgi τ hmT).1.const_mul C) (hle hτ hmT)
      rw [integral_const_mul] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_left (hgi τ hmT).2 hC)
  have h₁ : mass (g t) - mass (g 0) = ∫ v, ∫ τ in Ioc 0 t, g τ v * r τ v := by
    unfold mass
    rw [← integral_sub (hgI t ht) (hgI 0 h0)]
    exact integral_congr_ae (ae_of_all _ hpt)
  have h₂ := integral_integral_swap (f := fun τ v => g τ v * r τ v) hji
  rw [← h₂,integral_eq_zero_of_ae (ae_restrict_of_ae_restrict_of_subset hsub hz)] at h₁
  linarith

/-- A family of functions of the time that is almost below its limit. -/
theorem reverse_fatou {B : ℕ → ℝ → ℝ} {h : ℝ → ℝ} {U t : ℝ} (hB : ∀ n, IntegrableOn (B n) (Ioc 0 t))
    (hh : IntegrableOn h (Ioc 0 t)) (h0 : ∀ᵐ r ∂volume.restrict (Ioc 0 t), 0 ≤ h r)
    (hU : ∀ n, ∀ᵐ r ∂volume.restrict (Ioc 0 t), B n r ≤ U)
    (hl : ∀ᵐ r ∂volume.restrict (Ioc 0 t), ∀ ε > 0, ∀ᶠ n in atTop, B n r ≤ h r + ε) {x : ℝ}
    (hx : Tendsto (fun n => ∫ r in Ioc 0 t, B n r) atTop (𝓝 x)) : x ≤ ∫ r in Ioc 0 t, h r := by
  let δ (n : ℕ) (r : ℝ) := max (B n r - h r) 0
  have hδi (n) : IntegrableOn (δ n) (Ioc 0 t) := ((hB n).sub hh).pos_part
  have hδl : Tendsto (fun n => ∫ r in Ioc 0 t, δ n r) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (F := δ) (f := fun _ => 0) (μ := volume.restrict (Ioc 0 t))
      (fun _ => |U|) (fun n => (hδi n).aestronglyMeasurable) (integrable_const _) (fun n => by
        filter_upwards [hU n,h0] with r a b
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [le_abs_self U]) (abs_nonneg _)) (by
        filter_upwards [hl] with r hr
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [hr (ε/2) (half_pos hε)] with n hn
        rw [Real.dist_eq,sub_zero,abs_of_nonneg (le_max_right _ _)]
        exact (max_le (by linarith) (by linarith : (0:ℝ) ≤ ε/2)).trans_lt (by linarith))
    simpa using this
  have h₁ := hδl.add_const (∫ r in Ioc 0 t, h r)
  rw [zero_add] at h₁
  refine le_of_tendsto_of_tendsto' hx h₁ fun n => ?_
  have h₂ : (∫ r in Ioc 0 t, (δ n r + h r)) = (∫ r in Ioc 0 t, δ n r) + ∫ r in Ioc 0 t, h r := integral_add (hδi n) hh
  rw [← h₂]
  exact integral_mono (hB n) ((hδi n).add hh) fun r => by
    simp only [Pi.add_apply]
    linarith [le_max_left (B n r - h r) 0]

end Unique

end Kinetic
end
