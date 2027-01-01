module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.UniqueResult

@[expose] public section
noncomputable section
open MeasureTheory Filter Set InformationTheory
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Unique

open Weak Graze Tail

variable {γ R T : ℝ} {K : Dynamics}

/-- The mollified speeds converge against a state with finite energy. -/
theorem tame_limit {C : ℝ} (hC : 0 ≤ C) {r : ℝ → Density} (hr : Measurable (Function.uncurry r)) (s : ℝ)
    (hb : ∀ᵐ v, |r s v| ≤ C*(1+‖v‖^2)) {u : Density} (hu : Admissible u) :
    Tendsto (fun n => ∫ v, mol n (tame C r s) v * u v) atTop (𝓝 (∫ v, u v * r s v)) := by
  have hm₁ : Measurable (tame C r s) := (tame_meas (C := C) hr).comp (measurable_prodMk_left (x := s))
  have hc : Continuous fun v : Vel => C*(1+‖v‖^2) := by fun_prop
  have hloc : LocallyIntegrable (tame C r s) := by
    refine hc.locallyIntegrable.mono hm₁.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
    exact tame_le hC r s v
  refine tendsto_integral_of_dominated_convergence (fun v => 3*C*((1+‖v‖^2) * u v))
    (fun n => ((mol_smooth n hloc).continuous.measurable.mul hu.1).aestronglyMeasurable)
    ((moment_int hu).const_mul _) (fun n => ae_of_all _ fun v => ?_) ?_
  · rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (hu.2.1 v)]
    exact (mul_le_mul_of_nonneg_right (mol_growth n hC (tame_le hC r s) v) (hu.2.1 v)).trans (le_of_eq (by ring))
  · filter_upwards [mol_limit hloc,hb] with v hv hb
    have : tame C r s v = r s v := if_pos hb
    rw [this] at hv
    rw [mul_comm (u v)]
    exact hv.mul_const _

set_option maxHeartbeats 500000 in
/-- The integral inequality for the relative entropy along the time. -/
theorem gap_growth (hl : -4 ≤ γ) (hg0 : γ < 0) (hK : Admits K) {M : Density} (hM : ExactMaxwellian M)
    (hR : 0 ≤ R) (m : ℝ) : ∃ C', 0 ≤ C' ∧ ∀ T > 0, ∀ (f g : Path), Sol γ K f T → mass (f 0) = m →
      ∀ (ρ : ℝ → Density) (p : ℝ → Vel → Covector) (A : ℝ → Vel → Hessian), Profile g ρ M T → StrongEq γ K T g ρ p A →
      (∀ t ∈ Icc 0 T, Jet (ρ t) (p t) (A t) R) →
      (∀ t ∈ Icc 0 T, Integrable (fun v => g t v * klFun (f t v/g t v))) ∧
      IntegrableOn (fun t => gap (f t) (g t)) (Ioc 0 T) ∧
      ∀ t ∈ Icc 0 T, gap (f t) (g t) ≤ gap (f 0) (g 0) + C' * ∫ s in Ioc 0 t, gap (f s) (g s) := by
  obtain ⟨P,Q,C,e,hF⟩ := family_exists (R := R) hl hg0 hK hR
  obtain ⟨C',hC',hfix⟩ := hF.fixed hl hg0 hM m
  obtain ⟨C₂,hC₂,hsp⟩ := hF.speed_bound hl hg0 hM
  have hw := wide_admits hl hg0 hK
  refine ⟨C',hC',fun T hT f g hf hm ρ p A hprof hstr hJ => ?_⟩
  have hsf := strong_facts (readable_of_admits hK) hstr
  obtain ⟨hρ,hp,hA,hgm,_,hv⟩ := hstr
  have hvm := value_meas (γ := γ) (readable_of_admits hK) hρ hp hA
  obtain ⟨hS,hder⟩ := hsf
  have hrun := run_of_sol hl hg0 hT hK hf le_rfl le_rfl
  have hcons := conserves_admitted hl hg0 hT hK f hf
  have hbal := balance_of_sol hl hg0 hT hK hf
  have hfm := hrun.meas
  have hgt (t : ℝ) (ht : t ∈ Icc 0 T) : g t = tilt M (ρ t) := funext fun v => hprof.2 t ht v
  obtain ⟨mM,hmM,eM,θ,hθ,hMe⟩ := hM
  have hM' : ExactMaxwellian M := ⟨mM,hmM,eM,θ,hθ,hMe⟩
  obtain ⟨A₀,a,hA₀,ha,hMm,hMp,hMl⟩ := exact_below hM'
  have hApos : 0 < A₀*Real.exp R := mul_pos hA₀ (Real.exp_pos R)
  have Bt (t : ℝ) (ht : t ∈ Icc 0 T) : Below (A₀*Real.exp R) a (tilt M (ρ t)) :=
    tilt_below hA₀ hMm hMp hMl (hJ t ht).meas (hJ t ht).zero
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  let r := speed γ K ρ p A g
  have hrm : Measurable (Function.uncurry r) := speed_meas (readable_of_admits hK) hρ hp hA hgm
  have hmemT : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  have facts : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Ioc 0 T ∧ (∀ᵐ v, |r t v| ≤ C₂*(1+‖v‖^2)) ∧
      (∀ u, Admissible u → (∫ v, u v * r t v) = ∫ z : Pair, u z.1 * tilt M (ρ t) z.2 * valueK γ K ρ p A (t,z)) ∧
      (∫ v, g t v * r t v) = 0 := by
    filter_upwards [hS,hmemT] with t hS' ht
    have ht' := Ioc_subset_Icc_self ht
    exact ⟨ht,hsp ρ p A g t (hJ t ht') (hgt t ht') hvm hS'⟩
  have hrb : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ v, |r t v| ≤ C₂*(1+‖v‖^2) := facts.mono fun t h => h.2.1
  have hac (v : Vel) := (hv v).1
  have hch (v : Vel) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
      ρ t v - ρ s v = ∫ τ in Ioc s t, r τ v := by
    have h₁ : AbsolutelyContinuousOnInterval (fun s => ρ s v) s t := (hac v).mono (by
      rw [uIcc_of_le hst,uIcc_of_le hT.le]; exact Icc_subset_Icc hs ht)
    have h₂ := h₁.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le hst] at h₂
    rw [← h₂]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht) (hder v)] with τ hτ using hτ.deriv
  -- the mass of the comparison state
  let N := A₀ * Real.exp R * Real.exp (a/2) * ∫ v : Vel, (1+‖v‖^2)^2 * Real.exp (-(a/2)*‖v‖^2)
  have hgi (t : ℝ) (ht : t ∈ Icc 0 T) : Integrable (fun v => (1+‖v‖^2) * g t v) ∧ (∫ v, (1+‖v‖^2) * g t v) ≤ N := by
    rw [hgt t ht]
    have hga := (Bt t ht).admissible hApos ha
    obtain ⟨w₁,w₂⟩ := (Bt t ht).weight hApos ha
    refine ⟨moment_int hga,(integral_mono (moment_int hga) w₁ fun w => ?_).trans w₂⟩
    have h₁ : 1 ≤ Real.exp (a/2*(1+‖w‖^2)) := Real.one_le_exp (by positivity)
    have h₂ : 1+‖w‖^2 ≤ (1+‖w‖^2)^2 := by nlinarith [sq_nonneg ‖w‖]
    exact mul_le_mul_of_nonneg_right (h₂.trans (le_mul_of_one_le_right (by positivity) h₁)) ((Bt t ht).pos w).le
  have hmass (t : ℝ) (ht : t ∈ Icc 0 T) : mass (tilt M (ρ t)) = mass (tilt M (ρ 0)) := by
    rw [← hgt t ht,← hgt 0 h0]
    exact mass_constant hC₂ hMm hMp hgt hgm hgi (fun t ht => by
      rw [hgt t ht]; exact ((Bt t ht).admissible hApos ha).2.2.1) hrm hrb hac hder (facts.mono fun t h => h.2.2.2) ht
  -- the formula for the relative entropy
  have form (t : ℝ) (ht : t ∈ Icc 0 T) := by
    have := gap_formula (R := R) eM hmM hθ (hJ t ht).meas (hJ t ht).zero (hrun.adm t ht) (hbal.1 t ht)
    rw [← hMe] at this
    exact this
  let c := Real.log (mM * (2 * Real.pi * θ) ^ (-3/2 : ℝ))
  let L₀ := c * mass (f 0) - around eM (f 0)/(2*θ)
  have gapf (t : ℝ) (ht : t ∈ Icc 0 T) : gap (f t) (g t) = entropy (f t) - (∫ v, ρ t v * f t v) +
      (mass (tilt M (ρ 0)) - L₀ - mass (f 0)) := by
    have h₁ := (form t ht).2.2
    rw [hmass t ht,(hcons t ht).1,around_same eM (hrun.adm t ht) (hrun.adm 0 h0) (hcons t ht)] at h₁
    rw [hgt t ht,h₁]
    simp only [L₀,c]
    ring
  have hkl (t : ℝ) (ht : t ∈ Icc 0 T) : Integrable (fun v => g t v * klFun (f t v/g t v)) := by
    rw [hgt t ht]
    exact (form t ht).1
  have gap0 (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ gap (f t) (g t) := by
    rw [hgt t ht]
    exact integral_nonneg (gap_point (Bt t ht) (hrun.adm t ht))
  have hρf (t : ℝ) (ht : t ∈ Icc 0 T) : |∫ v, ρ t v * f t v| ≤ R * mass (f 0) := by
    have hu := hrun.adm t ht
    have h₁ := norm_integral_le_of_norm_le (f := fun v => ρ t v * f t v) (hu.2.2.1.const_mul R)
      ((hJ t ht).zero.mono fun v hv => by
        rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (hu.2.1 v)]
        exact mul_le_mul_of_nonneg_right hv (hu.2.1 v))
    rw [integral_const_mul,Real.norm_eq_abs] at h₁
    rw [← (hcons t ht).1]
    exact h₁
  have hgapm : Measurable fun t => gap (f t) (g t) := by
    have h₁ : Measurable fun x : ℝ × Vel => g x.1 x.2 * klFun (f x.1 x.2/g x.1 x.2) :=
      hgm.mul (continuous_klFun.measurable.comp (hfm.div hgm))
    exact h₁.stronglyMeasurable.integral_prod_right'.measurable
  let U₀ := entropy (f 0) + R*mass (f 0) + (mass (tilt M (ρ 0)) - L₀ - mass (f 0))
  have gapU (t : ℝ) (ht : t ∈ Icc 0 T) : gap (f t) (g t) ≤ U₀ := by
    rw [gapf t ht]
    have h₁ := (hbal.2 0 t le_rfl ht.1 ht.2).2
    have h₂ := ENNReal.toReal_nonneg (a := total (prodD γ K ∘ f) 0 t)
    have h₃ := (abs_le.mp (hρf t ht)).1
    simp only [U₀]
    linarith
  have hgapi : IntegrableOn (fun t => gap (f t) (g t)) (Ioc 0 T) := by
    refine (integrable_const U₀).mono' hgapm.aestronglyMeasurable (hmemT.mono fun t ht => ?_)
    have ht' := Ioc_subset_Icc_self ht
    rw [Real.norm_of_nonneg (gap0 t ht')]
    exact gapU t ht'
  refine ⟨hkl,hgapi,fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with h00|ht0
  · rw [← h00]
    simp
  have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hmov := moving_exponent (R := R) hC₂ hJ hrm hrb hch
  let ψ (n : ℕ) (s : ℝ) := mol n (ρ s)
  let ψ' (n : ℕ) (s : ℝ) := mol n (tame C₂ r s)
  have hweak (n : ℕ) := (hmov n).weak hl hg0 hw hK hf ht0 ht.2
  let D (s : ℝ) := (prodD γ K (f s)).toReal
  have hDi : IntegrableOn D (Ioc 0 t) :=
    IntegrableOn.mono_set (integrable_toReal_of_lintegral_ne_top hrun.dmeas hrun.fin.ne) hsub
  have hDf : ∀ᵐ s ∂volume.restrict (Ioc 0 t), prodD γ K (f s) < ⊤ :=
    ae_restrict_of_ae_restrict_of_subset hsub (ae_lt_top' hrun.dmeas hrun.fin.ne)
  have hDe : (∫ s in Ioc 0 t, D s) = (total (prodD γ K ∘ f) 0 t).toReal :=
    integral_toReal (hrun.dmeas.mono_measure (Measure.restrict_mono hsub le_rfl)) hDf
  let Bn (n : ℕ) (s : ℝ) := -D s - (pairing γ K (ψ n s) (f s) + ∫ v, ψ' n s v * f s v)
  have hBi (n) : IntegrableOn (Bn n) (Ioc 0 t) := hDi.neg.sub (hweak n).1
  have hBe (n) : (∫ s in Ioc 0 t, Bn n s) = (entropy (f t) - entropy (f 0)) -
      ((∫ v, ψ n t v * f t v) - ∫ v, ψ n 0 v * f 0 v) := by
    have h₁ : (∫ s in Ioc 0 t, Bn n s) = (∫ s in Ioc 0 t, -D s) - _ := integral_sub hDi.neg (hweak n).1
    rw [h₁,integral_neg,hDe,← (hweak n).2]
    have := (hbal.2 0 t le_rfl ht.1 ht.2).2
    linarith
  have hEl (s : ℝ) (hs : s ∈ Icc 0 T) : Tendsto (fun n => ∫ v, ψ n s v * f s v) atTop (𝓝 (∫ v, ρ s v * f s v)) := by
    have hu := hrun.adm s hs
    refine tendsto_integral_of_dominated_convergence (fun v => R * f s v)
      (fun n => (((hJ s hs).mild n).smooth.continuous.measurable.mul hu.1).aestronglyMeasurable) (hu.2.2.1.const_mul R)
      (fun n => ae_of_all _ fun v => ?_) ((hJ s hs).limit.mono fun v hv => hv.mul_const _)
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (hu.2.1 v)]
    exact mul_le_mul_of_nonneg_right (mol_bound n (hJ s hs).zero v) (hu.2.1 v)
  obtain ⟨A₁,hA₁,hAb⟩ := hw.bound R (mass (f 0) + energy (f 0))
  have hlim : Tendsto (fun n => ∫ s in Ioc 0 t, Bn n s) atTop (𝓝 (gap (f t) (g t) - gap (f 0) (g 0))) := by
    simp only [hBe]
    have := ((hEl t ht).sub (hEl 0 h0)).const_sub (entropy (f t) - entropy (f 0))
    refine this.trans (le_of_eq ?_)
    congr 1
    rw [gapf t ht,gapf 0 h0]
    ring
  have facts' := ae_restrict_of_ae_restrict_of_subset hsub facts
  have hS' := ae_restrict_of_ae_restrict_of_subset hsub hS
  have key := reverse_fatou (h := fun s => C' * gap (f s) (g s)) (U := A₁^2/4 + 3*C₂*(mass (f 0) + energy (f 0))) hBi
    ((hgapi.mono_set hsub).const_mul C') (facts'.mono fun s hs => mul_nonneg hC' (gap0 s (Ioc_subset_Icc_self hs.1)))
    (fun n => ?_) ?_ hlim
  · rw [integral_const_mul] at key
    linarith
  · -- the bound from above
    filter_upwards [facts',hDf] with s hs hD
    have hsT := Ioc_subset_Icc_self hs.1
    have hu := hrun.adm s hsT
    have h₁ := hAb _ ((hJ s hsT).mild n) _ hu (hrun.bound s hsT) hD
    have h₂ : |∫ v, ψ' n s v * f s v| ≤ 3*C₂*(mass (f 0) + energy (f 0)) := by
      have h₃ := norm_integral_le_of_norm_le (f := fun v => ψ' n s v * f s v) ((moment_int hu).const_mul (3*C₂))
        (ae_of_all _ fun v => by
          rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (hu.2.1 v)]
          exact (mul_le_mul_of_nonneg_right (mol_growth n hC₂ (tame_le hC₂ r s) v) (hu.2.1 v)).trans (le_of_eq (by ring)))
      rw [integral_const_mul,Real.norm_eq_abs] at h₃
      have e : (∫ v, (1+‖v‖^2) * f s v) = mass (f s) + energy (f s) := by
        have e : (fun v => (1+‖v‖^2) * f s v) = fun v => f s v + ‖v‖^2 * f s v := by ext v; ring
        rw [e,integral_add hu.2.2.1 hu.2.2.2]
        rfl
      rw [e] at h₃
      exact h₃.trans (mul_le_mul_of_nonneg_left (hrun.bound s hsT) (by positivity))
    have h₄ := (abs_le.mp h₁).1
    have h₅ := (abs_le.mp h₂).1
    have h₆ : 0 ≤ D s := ENNReal.toReal_nonneg
    have h₇ := Real.sq_sqrt h₆
    have h₈ : A₁*Real.sqrt (D s) ≤ D s + A₁^2/4 := by nlinarith [sq_nonneg (Real.sqrt (D s) - A₁/2)]
    change -D s - (pairing γ K (mol n (ρ s)) (f s) + ∫ v, ψ' n s v * f s v) ≤ _
    change -(A₁*Real.sqrt (D s)) ≤ pairing γ K (mol n (ρ s)) (f s) at h₄
    linarith
  · -- the limit at one time
    filter_upwards [facts',hDf,hS'] with s hs hD hSs ε hε
    have hsT := Ioc_subset_Icc_self hs.1
    have hu := hrun.adm s hsT
    have hkl' := hkl s hsT
    rw [hgt s hsT] at hkl'
    have h₁ := hfix (ρ s) (p s) (A s) (hJ s hsT) (f s) hu (by rw [(hcons s hsT).1,hm]) hD hkl'
      (fun z => valueK γ K ρ p A (s,z)) (hvm.comp measurable_prodMk_left) hSs (ε/2) (half_pos hε)
    have h₂ : Tendsto (fun n => ∫ v, ψ' n s v * f s v) atTop (𝓝 (∫ v, f s v * r s v)) :=
      tame_limit hC₂ hrm s hs.2.1 hu
    rw [hs.2.2.1 _ hu] at h₂
    filter_upwards [h₁,h₂.eventually (lt_mem_nhds (show (∫ z : Pair, f s z.1 * tilt M (ρ s) z.2 *
      valueK γ K ρ p A (s,z)) - ε/2 < _ by linarith))] with n a b
    rw [hgt s hsT]
    change -D s - (pairing γ K (mol n (ρ s)) (f s) + ∫ v, ψ' n s v * f s v) ≤ _
    change -D s - pairing γ K (mol n (ρ s)) (f s) - _ ≤ _ at a
    linarith

end Unique

/-- Theorem 7.1. -/
theorem unique_result : thmUnique := by
  intro γ hl hg K hK M R m
  by_cases hM : ExactMaxwellian M
  swap
  · exact ⟨0,le_rfl,fun T _ f g _ _ h => absurd h.1 hM⟩
  by_cases hR : 0 ≤ R
  swap
  · refine ⟨0,le_rfl,fun T hT f g _ _ h => ?_⟩
    obtain ⟨_,ρ,p,A,_,_,hb⟩ := h
    obtain ⟨v,hv⟩ := (hb 0 ⟨le_rfl,hT.le⟩).exists
    exact absurd ((by positivity : 0 ≤ |ρ 0 v| + ‖p 0 v‖ + ‖A 0 v‖).trans hv) hR
  obtain ⟨C',hC',h⟩ := Unique.gap_growth hl hg hK hM hR m
  refine ⟨C',hC',fun T hT f g hf hm hs => ?_⟩
  obtain ⟨_,ρ,p,A,hprof,hstr,hb⟩ := hs
  have hJ (t : ℝ) (ht : t ∈ Icc 0 T) : Unique.Jet (ρ t) (p t) (A t) R :=
    ⟨hstr.1.comp measurable_prodMk_left,hstr.2.2.2.2.1 t ht,hb t ht⟩
  obtain ⟨h₁,h₂,h₃⟩ := h T hT f g hf hm ρ p A hprof hstr hJ
  have hadm := (sol_energy hf).2.2.1
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hgp (t : ℝ) (ht : t ∈ Icc 0 T) : ∀ v, 0 < g t v := (hprof.1 t ht).2
  have hrel (t : ℝ) (ht : t ∈ Icc 0 T) := Unique.rel_gap (hadm t ht) (hgp t ht) (h₁ t ht)
  have hgn (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ Unique.gap (f t) (g t) := integral_nonneg fun v =>
    mul_nonneg (hgp t ht v).le (InformationTheory.klFun_nonneg (div_nonneg ((hadm t ht).2.1 v) (hgp t ht v).le))
  have hr (t : ℝ) (ht : t ∈ Icc 0 T) : (rel (f t) (g t)).toReal = Unique.gap (f t) (g t) := by
    rw [hrel t ht,ENNReal.toReal_ofReal (hgn t ht)]
  refine comparison_from_integral hT hC' hf hprof.1 (fun t ht => by rw [hrel t ht]; exact ENNReal.ofReal_lt_top) ?_ ?_
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact h₂.congr_fun (fun t ht => (hr t (Ioc_subset_Icc_self ht)).symm) measurableSet_Ioc
  · intro t ht
    rw [hr t ht,hr 0 h0,intervalIntegral.integral_of_le ht.1]
    have : (∫ s in Ioc 0 t, (rel (f s) (g s)).toReal) = ∫ s in Ioc 0 t, Unique.gap (f s) (g s) :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs => hr s ⟨hs.1.le,hs.2.trans ht.2⟩
    rw [this]
    exact h₃ t ht

end Kinetic
end
