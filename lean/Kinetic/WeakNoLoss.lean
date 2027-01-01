module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.WeakStrong
public import Kinetic.WeakCurve
public import Kinetic.GlobalBudget
public import Kinetic.Defect
public import Kinetic.Consequences

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Weak

/-- Common bounds for a curve with an entropy inequality from the initial time. -/
structure Run (M H T : ℝ) (D : Dissipation) (u : Path) : Prop where
  pos : 0 < T
  meas : Measurable (Function.uncurry u)
  adm : ∀ t ∈ Icc 0 T, Admissible (u t)
  bound : ∀ t ∈ Icc 0 T, mass (u t) + energy (u t) ≤ M
  ent : ∀ t ∈ Icc 0 T, EntropyFinite (u t)
  start : entropy (u 0) ≤ H
  dmeas : AEMeasurable (D ∘ u) (volume.restrict (Ioc 0 T))
  fin : total (D ∘ u) 0 T < ⊤
  ineq : ∀ t ∈ Icc 0 T, entropy (u t) + (total (D ∘ u) 0 t).toReal ≤ entropy (u 0)

variable {M H T : ℝ} {D : Dissipation} {v : Path}

theorem Run.tame (h : Run M H T D v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tame M (entropyLevel M H) (v t) := by
  refine tame_of_entropy (h.adm t ht) (h.bound t ht) (h.ent t ht) ?_
  linarith [h.ineq t ht,h.start,ENNReal.toReal_nonneg (a := total (D ∘ v) 0 t)]

/-- A statement about moving times gives a uniform statement. -/
theorem uniform_of_moving {F : ℕ → ℝ → ℝ} (h : ∀ p : ℕ → ℕ, StrictMono p → ∀ t : ℕ → ℝ,
    (∀ n, t n ∈ Icc 0 T) → ∀ s ∈ Icc 0 T, Tendsto t atTop (𝓝 s) →
      Tendsto (fun n => F (p n) (t n)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, F n t < ε := by
  by_contra hn
  rw [not_eventually] at hn
  obtain ⟨p,hp,hb⟩ := extraction_of_frequently_atTop hn
  push Not at hb
  choose t ht hF using hb
  obtain ⟨s,hs,q,hq,hl⟩ := isCompact_Icc.tendsto_subseq ht
  have := h (p ∘ q) (hp.comp hq) (t ∘ q) (fun n => ht _) s hs hl
  obtain ⟨n,hn⟩ := (this.eventually (gt_mem_nhds hε)).exists
  exact absurd hn (not_lt.mpr (hF (q n)))

theorem le_liminf_of_closed {x : ℕ → ℝ≥0∞} {y : ℝ≥0∞}
    (h : ∀ p : ℕ → ℕ, StrictMono p → ∀ C, (∀ n, x (p n) ≤ C) → y ≤ C) : y ≤ liminf x atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun C hC => ?_
  obtain ⟨p,hp,hl⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hC)
  exact h p hp C fun n => (hl n).le

theorem moving_weak {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0)) {u : ℕ → Path} {f : Path}
    (hu : ∀ n, ∀ t ∈ Icc 0 T, Tame M κ (u n t)) (hmod : TimeModulus u T)
    (hf : ∀ t ∈ Icc 0 T, Tame M κ (f t) ∧ WeakL1 (fun n => u n t) (f t))
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc 0 T) {s : ℝ} (hs : s ∈ Icc 0 T)
    (hl : Tendsto t atTop (𝓝 s)) :
    WeakL1 (fun n => u n (t n)) (f s) := by
  refine weak_of_tests hκ (fun n => hu n _ (ht n)) (hf s hs).1.adm.2.2.1 fun φ hφ => ?_
  obtain ⟨C,hC,hm⟩ := hmod φ hφ
  have h₁ := (hf s hs).2 φ (test_measurable hφ) (test_bound hφ)
  have h₂ : Tendsto (fun n => C * Real.sqrt |t n - s|) atTop (𝓝 0) := by
    have hc : Continuous (fun x => C * Real.sqrt |x - s|) := by fun_prop
    have := (hc.tendsto s).comp hl
    simp only [sub_self,abs_zero,Real.sqrt_zero,mul_zero] at this
    exact this
  have h₃ : Tendsto (fun n => (∫ v, φ v * u n (t n) v) - ∫ v, φ v * u n s v) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => hm n s hs _ (ht n)) h₂
  have := h₃.add h₁
  simpa using this

theorem limit_modulus {u : ℕ → Path} {f : Path} (hmod : TimeModulus u T)
    (hf : ∀ t ∈ Icc 0 T, WeakL1 (fun n => u n t) (f t)) : TimeModulus (fun _ => f) T := by
  intro φ hφ
  obtain ⟨C,hC,hm⟩ := hmod φ hφ
  refine ⟨C,hC,fun _ s hs t ht => ?_⟩
  exact le_of_tendsto' (((hf t ht) φ (test_measurable hφ) (test_bound hφ)).sub
    ((hf s hs) φ (test_measurable hφ) (test_bound hφ))).abs fun n => hm n s hs t ht

theorem total_real {d : ℝ → ℝ≥0∞} (hm : AEMeasurable d (volume.restrict (Ioc 0 T)))
    (hf : total d 0 T < ⊤) {t : ℝ} (ht : t ≤ T) :
    (total d 0 t).toReal = ∫ r in Ioc 0 t, (d r).toReal ∂volume.restrict (Ioc 0 T) := by
  have hs : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht
  rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr hs,total,integral_toReal
    (hm.mono_set hs)]
  exact ae_restrict_of_ae_restrict_of_subset hs (ae_lt_top' hm hf.ne)

/-- The argument that no entropy is lost, for an abstract sequence of productions. -/
theorem no_loss {u : ℕ → Path} {Dₙ : ℕ → Dissipation} {d : Dissipation} {f : Path}
    (hu : ∀ n, Run M H T (Dₙ n) (u n)) (hmod : TimeModulus u T)
    (hf : ∀ t ∈ Icc 0 T, Tame M (entropyLevel M H) (f t) ∧ WeakL1 (fun n => u n t) (f t))
    (h0 : Tendsto (fun n => entropy (u n 0)) atTop (𝓝 (entropy (f 0))))
    (hlow : ∀ᵐ t ∂volume.restrict (Ioc 0 T), d (f t) ≤ liminf (fun n => Dₙ n (u n t)) atTop)
    (hdm : AEMeasurable (d ∘ f) (volume.restrict (Ioc 0 T))) (hbal : Balance f (d ∘ f) T) :
    StrongLimit u f Dₙ d (Icc 0 T) false := by
  have hT : 0 < T := (hu 0).pos
  have hκ := entropyLevel_limit M H
  let μ := volume.restrict (Ioc 0 T)
  let P (n : ℕ) (r : ℝ) := (Dₙ n (u n r)).toReal
  let q (r : ℝ) := (d (f r)).toReal
  have hfin : total (d ∘ f) 0 T < ⊤ := (hbal.2 0 T le_rfl hT.le le_rfl).1
  have hPi (n) : Integrable (P n) μ := integrable_toReal_of_lintegral_ne_top (hu n).dmeas (hu n).fin.ne
  have hqi : Integrable q μ := integrable_toReal_of_lintegral_ne_top hdm hfin.ne
  have hP0 (n) : ∀ᵐ r ∂μ, 0 ≤ P n r := ae_of_all _ fun _ => ENNReal.toReal_nonneg
  have hq0 : ∀ᵐ r ∂μ, 0 ≤ q r := ae_of_all _ fun _ => ENNReal.toReal_nonneg
  have hPt (n) {t : ℝ} (ht : t ∈ Icc 0 T) :
      (total (Dₙ n ∘ u n) 0 t).toReal = ∫ r in Ioc 0 t, P n r ∂μ :=
    total_real (hu n).dmeas (hu n).fin ht.2
  have hqt {t : ℝ} (ht : t ∈ Icc 0 T) : (total (d ∘ f) 0 t).toReal = ∫ r in Ioc 0 t, q r ∂μ :=
    total_real hdm hfin ht.2
  have hall (g : ℝ → ℝ) : (∫ r in Ioc 0 T, g r ∂μ) = ∫ r, g r ∂μ := by
    simp only [μ,Measure.restrict_restrict measurableSet_Ioc,inter_self]
  have hTm : T ∈ Icc 0 T := ⟨hT.le,le_rfl⟩
  have h0m : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hlower : ∀ᵐ r ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, q r - ε ≤ P n r := by
    have hae : ∀ᵐ r ∂μ, ∀ n, Dₙ n (u n r) < ⊤ :=
      ae_all_iff.mpr fun n => ae_lt_top' (hu n).dmeas (hu n).fin.ne
    filter_upwards [hlow,hae,ae_lt_top' hdm hfin.ne] with r h₁ h₂ h₃ ε hε
    by_cases hz : q r - ε < 0
    · exact Eventually.of_forall fun n => hz.le.trans ENNReal.toReal_nonneg
    push Not at hz
    have h₃' : d (f r) ≠ ⊤ := h₃.ne
    have hlt : ENNReal.ofReal (q r - ε) < d (f r) := by
      rw [ENNReal.ofReal_lt_iff_lt_toReal hz h₃']
      change q r - ε < q r
      linarith
    filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le h₁)] with n hn
    exact ((ENNReal.ofReal_lt_iff_lt_toReal hz (h₂ n).ne).mp hn).le
  have hweak {t : ℝ} (ht : t ∈ Icc 0 T) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ n in atTop, entropy (f t) - ε ≤ entropy (u n t) :=
    entropy_eventually hκ (fun n => (hu n).tame ht) (hf t ht).1 (hf t ht).2
      (fun n => (hu n).ent t ht) hε
  have hbalT {t : ℝ} (ht : t ∈ Icc 0 T) : entropy (f t) + ∫ r in Ioc 0 t, q r ∂μ = entropy (f 0) := by
    rw [← hqt ht]
    exact (hbal.2 0 t le_rfl ht.1 ht.2).2
  have hmass : Tendsto (fun n => ∫ r, P n r ∂μ) atTop (𝓝 (∫ r, q r ∂μ)) := by
    refine (split_budget (H := fun n => entropy (u n T)) (I := fun n => entropy (u n 0))
      (h := entropy (f T)) ?_ (fun ε hε => hweak hTm hε)
      (mass_lower hPi hqi hP0 hq0 hlower) fun n => ?_).2
    · rw [← hall q,hbalT hTm]
      exact h0
    · have := (hu n).ineq T hTm
      rwa [hPt n hTm,hall] at this
  have hL := production_L1 hPi hqi hP0 hq0 hlower hmass
  have hcont : ContinuousOn (fun t => entropy (f t)) (Icc 0 T) := by
    have hc : ContinuousOn (fun t => ∫ r in Ioc 0 t, q r) (Icc 0 T) := by
      apply intervalIntegral.continuousOn_primitive
      exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr hqi
    refine (continuousOn_const.sub hc).congr (f := fun t => entropy (f 0) - ∫ r in Ioc 0 t, q r)
      fun t ht => ?_
    have := hbalT ht
    simp only [μ,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_right ht.2)] at this
    simp only
    linarith
  have hupper (n) {t : ℝ} (ht : t ∈ Icc 0 T) : entropy (u n t) ≤ entropy (f t) +
      ((entropy (u n 0) - entropy (f 0)) + ∫ r, |P n r - q r| ∂μ) := by
    have h₁ := (hu n).ineq t ht
    rw [hPt n ht] at h₁
    have h₂ := abs_le.mp (integral_error (hPi n) hqi (Ioc 0 t))
    linarith [hbalT ht]
  have herr : Tendsto (fun n => (entropy (u n 0) - entropy (f 0)) + ∫ r, |P n r - q r| ∂μ)
      atTop (𝓝 0) := by simpa using (h0.sub_const (entropy (f 0))).add hL
  have hfmod := limit_modulus hmod fun t ht => (hf t ht).2
  have hfe (t) (ht : t ∈ Icc 0 T) : EntropyFinite (f t) := hbal.1 t ht
  have hmove : ∀ p : ℕ → ℕ, StrictMono p → ∀ t : ℕ → ℝ, (∀ n, t n ∈ Icc 0 T) → ∀ s ∈ Icc 0 T,
      Tendsto t atTop (𝓝 s) → Tendsto (fun n => (∫ v, |u (p n) (t n) v - f (t n) v|) +
        |entropy (u (p n) (t n)) - entropy (f (t n))|) atTop (𝓝 0) := by
    intro p hp t ht s hs hl
    have hts : Tendsto (fun n => entropy (f (t n))) atTop (𝓝 (entropy (f s))) :=
      (hcont s hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall ht⟩)
    have hw₁ : WeakL1 (fun n => u (p n) (t n)) (f s) :=
      moving_weak hκ (u := fun n => u (p n)) (fun n t ht => (hu (p n)).tame ht)
        (fun φ hφ => by
          obtain ⟨C,hC,hm⟩ := hmod φ hφ
          exact ⟨C,hC,fun n => hm (p n)⟩)
        (fun t ht => ⟨(hf t ht).1,(hf t ht).2.comp hp⟩) ht hs hl
    have hw₂ : WeakL1 (fun n => f (t n)) (f s) :=
      moving_weak hκ (u := fun _ => f) (fun n t ht => (hf t ht).1) hfmod
        (fun t ht => ⟨(hf t ht).1,fun φ _ _ => tendsto_const_nhds⟩) ht hs hl
    have herr' := herr.comp hp.tendsto_atTop
    have hu₁ : ∀ ε > 0, ∀ᶠ n in atTop, entropy (u (p n) (t n)) ≤ entropy (f s) + ε := by
      intro ε hε
      filter_upwards [hts.eventually (gt_mem_nhds (by linarith : entropy (f s) < entropy (f s) + ε/2)),
        herr'.eventually (gt_mem_nhds (half_pos hε))] with n h₁ h₂
      have := hupper (p n) (ht n)
      simp only [Function.comp_apply] at h₂
      linarith
    have hs₁ := strong_of_entropy hκ (fun n => (hu (p n)).tame (ht n)) (hf s hs).1 hw₁
      (fun n => (hu (p n)).ent _ (ht n)) (hfe s hs) hu₁
    have hs₂ := strong_of_entropy hκ (fun n => (hf _ (ht n)).1) (hf s hs).1 hw₂
      (fun n => hfe _ (ht n)) (hfe s hs) (fun ε hε => by
        filter_upwards [hts.eventually (gt_mem_nhds (by linarith : entropy (f s) < entropy (f s) + ε))]
          with n hn using hn.le)
    have hs₃ : Tendsto (fun n => entropy (u (p n) (t n))) atTop (𝓝 (entropy (f s))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hu₁ (ε/2) (half_pos hε),entropy_eventually hκ
        (fun n => (hu (p n)).tame (ht n)) (hf s hs).1 hw₁ (fun n => (hu (p n)).ent _ (ht n))
        (half_pos hε)] with n h₁ h₂
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith
    have he : Tendsto (fun n => |entropy (u (p n) (t n)) - entropy (f (t n))|) atTop (𝓝 0) := by
      simpa using (hs₃.sub hts).abs
    have hl₁ : Tendsto (fun n => ∫ v, |u (p n) (t n) v - f (t n) v|) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_)
        (by simpa using hs₁.add hs₂)
      have i₁ := ((hu (p n)).adm _ (ht n)).2.2.1.sub (hf s hs).1.adm.2.2.1
      have i₂ := (hf _ (ht n)).1.adm.2.2.1.sub (hf s hs).1.adm.2.2.1
      have i₃ := ((hu (p n)).adm _ (ht n)).2.2.1.sub (hf _ (ht n)).1.adm.2.2.1
      have := integral_mono i₃.abs (i₁.abs.add i₂.abs) fun v => by
        simp only [Pi.add_apply,Pi.sub_apply]
        calc |u (p n) (t n) v - f (t n) v| =
            |(u (p n) (t n) v - f s v) - (f (t n) v - f s v)| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      refine this.trans (le_of_eq ?_)
      exact integral_add i₁.abs i₂.abs
    simpa using hl₁.add he
  have hIcc (D : ℝ → ℝ≥0∞) : (∫⁻ t in Icc 0 T, D t) = ∫⁻ t in Ioc 0 T, D t :=
    setLIntegral_congr Ioc_ae_eq_Icc.symm
  refine ⟨?_,by rw [hIcc]; exact hfin,fun n => by rw [hIcc]; exact (hu n).fin,?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [uniform_of_moving (F := fun n t => (∫ v, |u n t v - f t v|) +
      |entropy (u n t) - entropy (f t)|) hmove hε] with n hn t ht
    have hnn : 0 ≤ (∫ v, |u n t v - f t v|) + |entropy (u n t) - entropy (f t)| :=
      add_nonneg (integral_nonneg fun _ => abs_nonneg _) (abs_nonneg _)
    have he : L1error (u n t) (f t) false = ∫ v, |u n t v - f t v| := by simp [L1error]
    rw [he,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg hnn]
    exact hn t ht
  · have ht := (ENNReal.continuous_ofReal.tendsto 0).comp hL
    rw [ENNReal.ofReal_zero] at ht
    refine ht.congr fun n => ?_
    rw [hIcc,Function.comp_apply]
    exact ofReal_integral_eq_lintegral_ofReal ((hPi n).sub hqi).abs (ae_of_all _ fun _ => abs_nonneg _)

end Weak

end Kinetic
end
