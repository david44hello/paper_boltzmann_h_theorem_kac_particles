module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Equilibrium

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Tail

open Weak

variable {γ M : ℝ} {f : Path} {K : Dynamics}

/-- For functions with a common bound the entropy is upper semicontinuous under pointwise
convergence without loss of mass. -/
theorem entropy_upper {g : ℕ → Density} {u : Density} {C : ℝ} (hg : ∀ n, Admissible (g n))
    (hu : Admissible u) (hgi : ∀ n, EntropyFinite (g n)) (hui : EntropyFinite u)
    (hgb : ∀ n v, g n v ≤ C) (hub : ∀ v, u v ≤ C) (hm : ∀ n, mass (g n) = mass u)
    (hl : ∀ v, Tendsto (fun n => g n v) atTop (𝓝 (u v))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, entropy (g n) ≤ entropy u + ε := by
  let L := Real.log (max C 1)
  let q (w : Density) (v : Vel) := L * w v - w v * Real.log (w v)
  have hq0 {w : Density} (hw : Admissible w) (hb : ∀ v, w v ≤ C) (v : Vel) : 0 ≤ q w v := by
    rcases (hw.2.1 v).eq_or_lt with h|h
    · simp [q,← h]
    · have h₁ : Real.log (w v) ≤ L := Real.log_le_log h ((hb v).trans (le_max_left _ _))
      have := mul_le_mul_of_nonneg_left h₁ h.le
      simp only [q]
      linarith
  have hqi {w : Density} (hw : Admissible w) (hi : EntropyFinite w) : Integrable (q w) ∧
      (∫ v, q w v) = L * mass w - entropy w := by
    have h₁ := hw.2.2.1.const_mul L
    refine ⟨h₁.sub hi,?_⟩
    have := integral_sub h₁ hi
    rw [integral_const_mul] at this
    exact this
  have hqm {w : Density} (hw : Admissible w) : Measurable (q w) :=
    (hw.1.const_mul L).sub (hw.1.mul hw.1.log)
  have hle {w : Density} (hw : Admissible w) (hi : EntropyFinite w) (hb : ∀ v, w v ≤ C) :
      (∫⁻ v, ENNReal.ofReal (q w v)) = ENNReal.ofReal (L * mass w - entropy w) := by
    obtain ⟨h₁,h₂⟩ := hqi hw hi
    rw [← ofReal_integral_eq_lintegral_ofReal h₁ (ae_of_all _ (hq0 hw hb)),h₂]
  have hnn {w : Density} (hw : Admissible w) (hi : EntropyFinite w) (hb : ∀ v, w v ≤ C) :
      0 ≤ L * mass w - entropy w := by
    rw [← (hqi hw hi).2]
    exact integral_nonneg (hq0 hw hb)
  have hfatou : ENNReal.ofReal (L * mass u - entropy u) ≤
      liminf (fun n => ENNReal.ofReal (L * mass (g n) - entropy (g n))) atTop := by
    rw [← hle hu hui hub]
    have hs (v : Vel) : liminf (fun n => ENNReal.ofReal (q (g n) v)) atTop = ENNReal.ofReal (q u v) := by
      have h₁ := ((hl v).const_mul L).sub (Real.continuous_mul_log.continuousAt.tendsto.comp (hl v))
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h₁).liminf_eq
    calc (∫⁻ v, ENNReal.ofReal (q u v)) = ∫⁻ v, liminf (fun n => ENNReal.ofReal (q (g n) v)) atTop := by
          simp only [hs]
      _ ≤ liminf (fun n => ∫⁻ v, ENNReal.ofReal (q (g n) v)) atTop :=
          lintegral_liminf_le fun n => (hqm (hg n)).ennreal_ofReal
      _ = _ := by simp only [hle (hg _) (hgi _) (hgb _)]
  rcases (hnn hu hui hub).eq_or_lt with h0|h0
  · refine Eventually.of_forall fun n => ?_
    have := hnn (hg n) (hgi n) (hgb n)
    rw [hm n] at this
    linarith
  · have hlt : ENNReal.ofReal (L * mass u - entropy u - ε) < ENNReal.ofReal (L * mass u - entropy u) :=
      (ENNReal.ofReal_lt_ofReal_iff h0).mpr (by linarith)
    filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le hfatou)] with n hn
    have := (ENNReal.ofReal_lt_ofReal_iff'.mp hn).1
    rw [hm n] at this
    linarith

/-- One subsequence of late times on which everything converges. -/
theorem Settled.converges (h : Settled γ K f M) {t : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n) (hl : Tendsto t atTop atTop) :
    ∃ p : ℕ → ℕ, StrictMono p ∧
      Tendsto (fun n => entropy (f (t (p n)))) atTop (𝓝 (entropy (associated (f 0)))) ∧
      Tendsto (fun n => L1error (f (t (p n))) (associated (f 0)) true) atTop (𝓝 0) := by
  have hκ := entropyLevel_limit M (entropy (f 0))
  obtain ⟨p,hp,g,_,hg⟩ := curve_compact (T := 0) hκ le_rfl (u := fun n _ => f (t n))
    (fun n _ _ => h.tame (ht n)) fun φ _ => ⟨0,le_rfl,fun n s _ r _ => by simp⟩
  obtain ⟨hu,hw⟩ := hg 0 ⟨le_rfl,le_rfl⟩
  set u := g 0
  have hpt : Tendsto (fun n => t (p n)) atTop atTop := hl.comp hp.tendsto_atTop
  have hae := h.limit_state (fun n => ht (p n)) hpt hu hw
  have hs := h.same_limit (fun n => ht (p n)) hu.adm hw
  have hfi (n) : EntropyFinite (f (t (p n))) := (h.entropy_facts (ht (p n)) le_rfl).1
  have hdecr (n) : entropy (f (t (p n))) ≤ entropy (f 0) := by
    have := (h.entropy_facts le_rfl (ht (p n))).2
    have h₂ : 0 ≤ (∫⁻ τ in Ioc 0 (t (p n)), prodD γ K (f τ)).toReal := ENNReal.toReal_nonneg
    linarith
  have hui : EntropyFinite u := (entropy_lower hκ (fun n => h.tame (ht (p n))) hu hw hfi hdecr).1
  have hupper : ∀ ε > 0, ∀ᶠ n in atTop, entropy (f (t (p n))) ≤ entropy u + ε := by
    intro ε hε
    obtain ⟨δ,hδ,hδ1,hsc⟩ := h.scales (half_pos hε)
    let C := (2*Real.pi*δ^2)^(-3/2:ℝ) * mass (f 0)
    have hsm {w : Density} (hw : Admissible w) := smooth_admissible hw hδ hδ1
    have hmass {w : Density} (hw : Admissible w) : mass (smooth δ w) = mass w := (smooth_mass hδ hw.2.2.1).2
    have hev := entropy_upper (g := fun n => smooth δ (f (t (p n)))) (u := smooth δ u) (C := C)
      (fun n => hsm (h.adm (ht (p n)))) (hsm hu.adm)
      (fun n => smooth_entropy_finite (h.adm (ht (p n))) hδ hδ1) (smooth_entropy_finite hu.adm hδ hδ1)
      (fun n v => (smooth_upper (h.adm (ht (p n))) hδ v).trans (le_of_eq (by
        simp only [C]; rw [(h.same (ht (p n))).1])))
      (fun v => (smooth_upper hu.adm hδ v).trans (le_of_eq (by simp only [C]; rw [hs.1])))
      (fun n => by rw [hmass (h.adm (ht (p n))),hmass hu.adm,(h.same (ht (p n))).1,hs.1])
      (fun v => smooth_limit hw hδ v) (half_pos hε)
    filter_upwards [hev] with n hn
    have h₁ := hsc δ hδ le_rfl _ (ht (p n))
    have h₂ := smooth_entropy_le hu.adm hδ hδ1 hui
    linarith
  have heq : entropy u = entropy (associated (f 0)) :=
    integral_congr_ae (hae.mono fun v hv => by simp only [hv])
  have hstrong := strong_of_entropy hκ (fun n => h.tame (ht (p n))) hu hw hfi hui hupper
  refine ⟨p,hp,?_,?_⟩
  · rw [← heq,Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hupper (ε/2) (half_pos hε),entropy_eventually hκ (fun n => h.tame (ht (p n))) hu hw hfi
      (half_pos hε)] with n h₁ h₂
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  · have e (n) : L1error (f (t (p n))) (associated (f 0)) true =
        ∫ v, (1+‖v‖^2) * |f (t (p n)) v - u v| := by
      refine integral_congr_ae (hae.mono fun v hv => ?_)
      simp only [hv,if_true]
    simp only [e]
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨ρ₁,_,hρ₁⟩ := h.tight (show 0 < ε/4 by positivity)
    obtain ⟨N,hN⟩ := (((outer_vanish hu.adm).eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).and
      (eventually_ge_atTop ⌈ρ₁⌉₊)).exists
    let ρ : ℝ := N
    have hρ : ρ₁ ≤ ρ := (Nat.le_ceil ρ₁).trans (Nat.cast_le.mpr hN.2)
    have hsl := hstrong.const_mul (1+ρ^2)
    rw [mul_zero] at hsl
    filter_upwards [hsl.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))] with n hn
    have hfn := h.adm (ht (p n))
    have i₀ : Integrable (fun v => |f (t (p n)) v - u v|) := (hfn.2.2.1.sub hu.adm.2.2.1).abs
    have i₁ := outer_int hfn ρ
    have i₂ := outer_int hu.adm ρ
    have hpt (v : Vel) : (1+‖v‖^2) * |f (t (p n)) v - u v| ≤ (1+ρ^2) * |f (t (p n)) v - u v| +
        (outer ρ v * f (t (p n)) v + outer ρ v * u v) := by
      have a := hfn.2.1 v
      have b := hu.adm.2.1 v
      have c₀ := abs_nonneg (f (t (p n)) v - u v)
      unfold outer
      split_ifs with hv
      · have c₁ : |f (t (p n)) v - u v| ≤ f (t (p n)) v + u v := abs_le.mpr ⟨by linarith,by linarith⟩
        have c₂ := mul_le_mul_of_nonneg_left c₁ (by positivity : 0 ≤ 1+‖v‖^2)
        have : 0 ≤ (1+ρ^2) * |f (t (p n)) v - u v| := by positivity
        linarith
      · have := pow_le_pow_left₀ (norm_nonneg v) (not_le.mp hv).le 2
        have := mul_le_mul_of_nonneg_right (by linarith : 1+‖v‖^2 ≤ 1+ρ^2) c₀
        linarith
    have hm : Measurable (fun v => (1+‖v‖^2) * |f (t (p n)) v - u v|) := by
      have := (hfn.1.sub hu.adm.1).abs
      exact (by fun_prop : Measurable fun v : Vel => 1+‖v‖^2).mul this
    have h0 : 0 ≤ ∫ v, (1+‖v‖^2) * |f (t (p n)) v - u v| := integral_nonneg fun v => by positivity
    have hle := integral_mono_of_nonneg (ae_of_all _ fun v => by positivity)
      ((i₀.const_mul (1+ρ^2)).add (i₁.add i₂)) (ae_of_all _ hpt)
    have e₁ : (∫ v, ((1+ρ^2) * |f (t (p n)) v - u v| +
        (outer ρ v * f (t (p n)) v + outer ρ v * u v))) = (1+ρ^2) * (∫ v, |f (t (p n)) v - u v|) +
        ((∫ v, outer ρ v * f (t (p n)) v) + ∫ v, outer ρ v * u v) := by
      have i₃ : Integrable (fun v => outer ρ v * f (t (p n)) v + outer ρ v * u v) := i₁.add i₂
      rw [integral_add (i₀.const_mul (1+ρ^2)) i₃,integral_const_mul,integral_add i₁ i₂]
    have hle' := hle.trans_eq e₁
    have k₁ : (∫ v, outer ρ v * f (t (p n)) v) ≤ ε/4 := by
      refine (integral_mono i₁ (outer_int hfn ρ₁) fun v =>
        mul_le_mul_of_nonneg_right (outer_mono hρ v) (hfn.2.1 v)).trans ?_
      exact hρ₁ _ (ht (p n))
    rw [Real.dist_eq,sub_zero,abs_of_nonneg h0]
    have k₂ : (∫ v, outer ρ v * u v) < ε/4 := hN.1
    linarith

/-- The entropy does not increase, and it tends to the entropy of the Maxwellian together with the
solution. -/
theorem Settled.equilibrates (h : Settled γ K f M) :
    AntitoneOn (fun t => entropy (f t)) (Ici 0) ∧
    Tendsto (fun t => entropy (f t)) atTop (𝓝 (entropy (associated (f 0)))) ∧
    Tendsto (fun t => L1error (f t) (associated (f 0)) true) atTop (𝓝 0) := by
  refine ⟨fun s hs t _ hst => ?_,?_,?_⟩
  · have := (h.entropy_facts hs hst).2
    have h₂ : 0 ≤ (∫⁻ τ in Ioc s t, prodD γ K (f τ)).toReal := ENNReal.toReal_nonneg
    simp only
    linarith
  all_goals
    refine tendsto_of_seq_tendsto fun t ht => tendsto_of_subseq_tendsto fun r hr => ?_
    have h₁ : Tendsto (fun n => max 0 (t (r n))) atTop atTop :=
      tendsto_atTop_mono (fun n => le_max_right _ _) (ht.comp hr)
    obtain ⟨p,hp,h₂,h₃⟩ := h.converges (fun n => le_max_left _ _) h₁
    refine ⟨p,?_⟩
    have hev : ∀ᶠ n in atTop, max 0 (t (r (p n))) = t (r (p n)) :=
      ((ht.comp hr).comp hp.tendsto_atTop).eventually_ge_atTop 0 |>.mono fun n hn => max_eq_right hn
    first
      | exact h₂.congr' (hev.mono fun n hn => by simp only [hn,Function.comp_apply])
      | exact h₃.congr' (hev.mono fun n hn => by simp only [hn,Function.comp_apply])

end Tail

/-- Theorem 6.1. -/
theorem equilibrium_result : thmEqui := by
  intro γ hl hg K hK f hf hm
  have h : Tail.Settled γ K f (mass (f 0) + energy (f 0)) := ⟨hl,hg,hK,hf,hm,le_rfl⟩
  exact h.equilibrates

end Kinetic
end
