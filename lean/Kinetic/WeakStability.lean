module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.WeakPassage

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Weak

variable {M H T : ℝ}

/-- Everything that the limit needs from a sequence of productions and weak equations. -/
structure Passage (M H : ℝ) (Dₙ : ℕ → Dissipation) (d : Dissipation)
    (Q : ℕ → Density → Density → ℝ) (q : Density → Density → ℝ) : Prop where
  dom : Dominated M H Dₙ Q
  dom' : Dominated M H (fun _ => d) (fun _ => q)
  app : Approximable M H Dₙ d Q q
  low : ∀ p : ℕ → ℕ, StrictMono p → ∀ (g : ℕ → Density) h,
    (∀ n, Tame M (entropyLevel M H) (g n)) → Tame M (entropyLevel M H) h → WeakL1 g h →
    ∀ C, (∀ n, Dₙ (p n) (g n) ≤ C) → d h ≤ C
  low' : ∀ (g : ℕ → Density) h, (∀ n, Tame M (entropyLevel M H) (g n)) →
    Tame M (entropyLevel M H) h → WeakL1 g h → ∀ C, (∀ n, d (g n) ≤ C) → d h ≤ C
  qmeas : ∀ φ, IsTest φ → ∀ w : Path, Measurable (Function.uncurry w) → Measurable fun t => q φ (w t)

variable {Dₙ : ℕ → Dissipation} {d : Dissipation}
    {Q : ℕ → Density → Density → ℝ} {q : Density → Density → ℝ}

theorem Passage.comp (h : Passage M H Dₙ d Q q) {p : ℕ → ℕ} (hp : StrictMono p) :
    Passage M H (fun n => Dₙ (p n)) d (fun n => Q (p n)) q := by
  refine ⟨fun φ hφ => ?_,h.dom',fun φ hφ ε hε => ?_,fun r hr => h.low (p ∘ r) (hp.comp hr),
    h.low',h.qmeas⟩
  · obtain ⟨A,hA,hb⟩ := h.dom φ hφ
    exact ⟨A,hA,fun n => hb (p n)⟩
  · obtain ⟨C,R,r,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h.app φ hφ ε hε
    exact ⟨C,fun n => R (p n),r,fun n => h₁ (p n),h₂,hp.tendsto_atTop.eventually h₃,h₄,
      fun s hs => h₅ (p ∘ s) (hp.comp hs),fun n => h₆ (p n),h₇⟩

/-- Along a weakly continuous curve the production of the limit is measurable. -/
theorem Passage.measurable_production (h : Passage M H Dₙ d Q q) (hT : 0 ≤ T) {f : Path}
    (hf : ∀ t ∈ Icc 0 T, Tame M (entropyLevel M H) (f t)) (hm : TimeModulus (fun _ => f) T) :
    AEMeasurable (d ∘ f) (volume.restrict (Ioc 0 T)) := by
  let c := fun t : ℝ => max 0 (min t T)
  have hcm (t : ℝ) : c t ∈ Icc 0 T := ⟨le_max_left ..,max_le hT (min_le_right ..)⟩
  have hcc : Continuous c := by unfold c; fun_prop
  have hls : LowerSemicontinuous (fun t => d (f (c t))) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro C
    refine IsSeqClosed.isClosed fun x t hx hl => ?_
    refine h.low' (fun n => f (c (x n))) _ (fun n => hf _ (hcm _)) (hf _ (hcm _)) ?_ C hx
    exact moving_weak (entropyLevel_limit M H) (u := fun _ => f) (fun _ => hf) hm
      (fun t ht => ⟨hf t ht,fun φ _ _ => tendsto_const_nhds⟩) (fun n => hcm _) (hcm t)
      ((hcc.tendsto t).comp hl)
  refine ⟨_,hls.measurable,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have : c t = t := by simp only [c,min_eq_left ht.2,max_eq_right ht.1.le]
  rw [this,Function.comp_apply]

theorem narrow_weak {g : ℕ → Density} {h : Density} (hg : ∀ n, Tame M (entropyLevel M H) (g n))
    (hh : Admissible h) (hw : WeakLimit g h) : WeakL1 g h := by
  have he {u : Density} (hu : Admissible u) (φ : Density) :
      (∫ v, φ v ∂densityLaw u) = ∫ v, φ v * u v := by
    rw [densityLaw,integral_withDensity_eq_integral_toReal_smul hu.1.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [ENNReal.toReal_ofReal (hu.2.1 v),smul_eq_mul,mul_comm]
  refine weak_of_tests (entropyLevel_limit M H) hg hh.2.2.1 fun φ hφ => ?_
  have := hw φ hφ.1.continuous (test_bound hφ)
  simpa only [he (hg _).adm,he hh] using this

/-- Common bounds for solutions with converging initial data. -/
theorem initial_bounds {u : ℕ → Path} {g : Density} (h : InitialLimit u g)
    (ha : ∀ n, Admissible (u n 0)) :
    ∃ M H, (∀ n, mass (u n 0) + energy (u n 0) ≤ M) ∧ ∀ n, entropy (u n 0) ≤ H := by
  obtain ⟨hg,_,hw,⟨E,hE⟩,he⟩ := h
  have he' {w : Density} (hw' : Admissible w) : (∫ _, (1:ℝ) ∂densityLaw w) = mass w := by
    rw [densityLaw,integral_withDensity_eq_integral_toReal_smul hw'.1.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [ENNReal.toReal_ofReal (hw'.2.1 v),smul_eq_mul,mul_one]
  have hm := hw (fun _ => 1) continuous_const ⟨1,fun v => by simp⟩
  simp only [he' (ha _),he' hg] at hm
  obtain ⟨A,hA⟩ := hm.bddAbove_range
  obtain ⟨B,hB⟩ := he.bddAbove_range
  exact ⟨A+E,B,fun n => add_le_add (hA (mem_range_self n)) (hE (mem_range_self n)),
    fun n => hB (mem_range_self n)⟩

/-- The abstract stability theorem along a subsequence. -/
theorem Passage.subsequence (h : Passage M H Dₙ d Q q) {u : ℕ → Path} {g : Density}
    (hu : ∀ n, Run M H T (Dₙ n) (u n)) (he : ∀ n, Evolves (Q n) (u n) T)
    (hg : InitialLimit u g) {S : Path → Prop}
    (hS : ∀ f, EnergyBound f T → (∀ t ∈ Icc 0 T, Tame M (entropyLevel M H) (f t)) →
      EntropyFinite (f 0) → AEMeasurable (d ∘ f) (volume.restrict (Ioc 0 T)) →
      total (d ∘ f) 0 T < ⊤ → Evolves q f T → S f ∧ Balance f (d ∘ f) T) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ f, S f ∧ EnergyBound f T ∧
      (∀ t ∈ Icc 0 T, Tame M (entropyLevel M H) (f t)) ∧ fromData g f ∧
      StrongLimit (u ∘ p) f (fun n => Dₙ (p n)) d (Icc 0 T) false := by
  have hT : 0 < T := (hu 0).pos
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hmod := modulus_of_dominated hu he h.dom
  obtain ⟨p,hp,f,hfm,hf⟩ := curve_compact (entropyLevel_limit M H) hT.le
    (fun n t ht => (hu n).tame ht) hmod
  have hw₀ := narrow_weak (M := M) (H := H) (fun n => (hu n).tame h0) hg.1 hg.2.2.1
  have hf₀ : f 0 =ᵐ[volume] g := (hf 0 h0).2.unique (hw₀.comp hp) (hf 0 h0).1.adm.2.2.1 hg.1.2.2.1
  have hent : entropy (f 0) = entropy g := integral_congr_ae (hf₀.mono fun v hv => by simp only [hv])
  have hfin₀ : EntropyFinite (f 0) :=
    hg.2.1.congr (hf₀.mono fun v hv => by simp only [hv])
  have hmod' : TimeModulus (fun n => u (p n)) T := fun φ hφ => by
    obtain ⟨C,hC,hb⟩ := hmod φ hφ
    exact ⟨C,hC,fun n => hb (p n)⟩
  have hdm := h.measurable_production hT.le (fun t ht => (hf t ht).1)
    (limit_modulus hmod' fun t ht => (hf t ht).2)
  have hlow : ∀ t ∈ Icc 0 T, d (f t) ≤ liminf (fun n => Dₙ (p n) (u (p n) t)) atTop := by
    intro t ht
    refine le_liminf_of_closed fun r hr C hC => ?_
    exact h.low (p ∘ r) (hp.comp hr) (fun n => u (p (r n)) t) (f t)
      (fun n => (hu _).tame ht) (hf t ht).1 ((hf t ht).2.comp hr) C hC
  have hlow' : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      d (f t) ≤ liminf (fun n => Dₙ (p n) (u (p n) t)) atTop :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hlow t (Ioc_subset_Icc_self ht)
  have htot := total_lower (fun n => hu (p n)) hlow'
  have hfin : total (d ∘ f) 0 T < ⊤ := htot.trans_lt ENNReal.ofReal_lt_top
  have hB : 0 ≤ runBudget M H := ENNReal.toReal_nonneg.trans (hu 0).budget
  have hfB : (total (d ∘ f) 0 T).toReal ≤ runBudget M H := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
    rwa [ENNReal.toReal_ofReal hB] at this
  have hev : Evolves q f T := evolves_limit (fun n => hu (p n)) (fun n => he (p n)) h.dom'
    (h.comp hp).app hf hfm hdm hfin hfB fun φ hφ => (h.qmeas φ hφ f hfm).aestronglyMeasurable
  have hE : EnergyBound f T := ⟨hT,hfm,fun t ht => (hf t ht).1.adm,M,fun t ht => (hf t ht).1.bound⟩
  obtain ⟨hs,hbal⟩ := hS f hE (fun t ht => (hf t ht).1) hfin₀ hdm hfin hev
  refine ⟨p,hp,f,hs,hE,fun t ht => (hf t ht).1,hf₀,?_⟩
  refine no_loss (fun n => hu (p n)) hmod' hf ?_ hlow' hdm hbal
  rw [hent]
  exact hg.2.2.2.2.comp hp.tendsto_atTop

theorem production_congr (h : Passage M H Dₙ d Q q) {f g : Density}
    (hf : Tame M (entropyLevel M H) f) (hg : Tame M (entropyLevel M H) g) (he : f =ᵐ[volume] g) :
    d f = d g := by
  have key {f g : Density} (hf : Tame M (entropyLevel M H) f) (hg : Tame M (entropyLevel M H) g)
      (he : f =ᵐ[volume] g) : d g ≤ d f :=
    h.low' (fun _ => f) g (fun _ => hf) hg
      (WeakL1.congr (fun φ _ _ => tendsto_const_nhds) he) _ fun _ => le_rfl
  exact le_antisymm (key hg hf he.symm) (key hf hg he)

theorem strong_tests {u : ℕ → Path} {f : Path} {D : ℕ → Dissipation} {I : Set ℝ}
    (h : StrongLimit u f D d I false) {t : ℝ} (ht : t ∈ I) (hu : ∀ n, Integrable (u n t))
    (hf : Integrable (f t)) : WeakL1 (fun n => u n t) (f t) := by
  refine weak_of_L1 hu hf ?_
  have h₁ := Metric.tendstoUniformlyOn_iff.mp h.1
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h₁ ε hε] with n hn
  have h₂ := hn t ht
  have he : L1error (u n t) (f t) false = ∫ v, |u n t v - f t v| := by simp [L1error]
  have hp : 0 ≤ ∫ v, |u n t v - f t v| := integral_nonneg fun _ => abs_nonneg _
  rw [he,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (add_nonneg hp (abs_nonneg _))] at h₂
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hp]
  linarith [abs_nonneg (entropy (u n t) - entropy (f t))]

/-- If the weak limits exist at each time, the whole sequence converges. -/
theorem Passage.whole (h : Passage M H Dₙ d Q q) {u : ℕ → Path} {g : Density}
    (hu : ∀ n, Run M H T (Dₙ n) (u n)) (he : ∀ n, Evolves (Q n) (u n) T)
    (hg : InitialLimit u g) {S : Path → Prop}
    (hS : ∀ f, EnergyBound f T → (∀ t ∈ Icc 0 T, Tame M (entropyLevel M H) (f t)) →
      EntropyFinite (f 0) → AEMeasurable (d ∘ f) (volume.restrict (Ioc 0 T)) →
      total (d ∘ f) 0 T < ⊤ → Evolves q f T → S f ∧ Balance f (d ∘ f) T)
    (hν : ∀ t ∈ Icc 0 T, ∃ ν, Narrow (fun n => densityLaw (u n t)) ν)
    {f : Path} (hf : ∀ t ∈ Icc 0 T, Tame M (entropyLevel M H) (f t)) {p : ℕ → ℕ} (hp : StrictMono p)
    (hfl : StrongLimit (u ∘ p) f (fun n => Dₙ (p n)) d (Icc 0 T) false) :
    StrongLimit u f Dₙ d (Icc 0 T) false := by
  have hκ := entropyLevel_limit M H
  have hlaw {w : Density} (hw : Admissible w) (φ : Density) :
      (∫ v, φ v ∂densityLaw w) = ∫ v, φ v * w v := by
    rw [densityLaw,integral_withDensity_eq_integral_toReal_smul hw.1.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [ENNReal.toReal_ofReal (hw.2.1 v),smul_eq_mul,mul_comm]
  have sub : ∀ r : ℕ → ℕ, StrictMono r → ∃ s : ℕ → ℕ, StrictMono s ∧
      StrongLimit (fun n => u (r (s n))) f (fun n => Dₙ (r (s n))) d (Icc 0 T) false := by
    intro r hr
    have hgr : InitialLimit (fun n => u (r n)) g :=
      ⟨hg.1,hg.2.1,fun φ hφ hb => (hg.2.2.1 φ hφ hb).comp hr.tendsto_atTop,
        hg.2.2.2.1.mono (by rintro _ ⟨n,rfl⟩; exact ⟨r n,rfl⟩),hg.2.2.2.2.comp hr.tendsto_atTop⟩
    obtain ⟨s,hs,f',_,_,hf',_,hl⟩ := (h.comp hr).subsequence (fun n => hu (r n)) (fun n => he (r n)) hgr hS
    have heq : ∀ t ∈ Icc 0 T, f' t =ᵐ[volume] f t := by
      intro t ht
      obtain ⟨ν,hν⟩ := hν t ht
      have w₁ := strong_tests hl ht (fun n => ((hu _).adm t ht).2.2.1) (hf' t ht).adm.2.2.1
      have w₂ := strong_tests hfl ht (fun n => ((hu _).adm t ht).2.2.1) (hf t ht).adm.2.2.1
      have e : ∀ φ, IsTest φ → (∫ v, φ v * f' t v) = ∫ v, φ v * f t v := by
        intro φ hφ
        have hn := hν φ hφ.1.continuous (test_bound hφ)
        simp only [hlaw ((hu _).adm t ht)] at hn
        exact (tendsto_nhds_unique (w₁ φ (test_measurable hφ) (test_bound hφ))
          (hn.comp (hr.comp hs).tendsto_atTop)).trans
          (tendsto_nhds_unique (hn.comp hp.tendsto_atTop) (w₂ φ (test_measurable hφ) (test_bound hφ)))
      have w₃ : WeakL1 (fun _ => f' t) (f t) := weak_of_tests hκ (fun _ => hf' t ht)
        (hf t ht).adm.2.2.1 fun φ hφ => by rw [e φ hφ]; exact tendsto_const_nhds
      exact WeakL1.unique (g := fun _ => f' t) (fun φ _ _ => tendsto_const_nhds) w₃
        (hf' t ht).adm.2.2.1 (hf t ht).adm.2.2.1
    have hd : ∀ t ∈ Icc 0 T, d (f' t) = d (f t) := fun t ht =>
      production_congr h (hf' t ht) (hf t ht) (heq t ht)
    refine ⟨s,hs,?_,?_,hl.2.2.1,?_⟩
    · refine (hl.1.congr (Eventually.of_forall fun n t ht => ?_))
      have e₁ : L1error (u (r (s n)) t) (f' t) false = L1error (u (r (s n)) t) (f t) false :=
        integral_congr_ae ((heq t ht).mono fun v hv => by simp only [hv])
      have e₂ : entropy (f' t) = entropy (f t) :=
        integral_congr_ae ((heq t ht).mono fun v hv => by simp only [hv])
      simp only [Function.comp_apply,e₁,e₂]
    · rw [← setLIntegral_congr_fun measurableSet_Icc hd]
      exact hl.2.1
    · refine hl.2.2.2.congr fun n => setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      simp only [Function.comp_apply,hd t ht]
  refine ⟨?_,hfl.2.1,fun n => ?_,?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    by_contra hn
    rw [not_eventually] at hn
    obtain ⟨r,hr,hb⟩ := extraction_of_frequently_atTop hn
    obtain ⟨s,hs,hl⟩ := sub r hr
    obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hl.1 ε hε).exists
    exact hb (s n) hn
  · rw [setLIntegral_congr Ioc_ae_eq_Icc.symm]
    exact (hu n).fin
  · refine tendsto_of_subseq_tendsto fun r hr => ?_
    obtain ⟨r',hr'⟩ := strictMono_subseq_of_tendsto_atTop hr
    obtain ⟨s,hs,hl⟩ := sub (r ∘ r') hr'.2
    exact ⟨r' ∘ s,hl.2.2.2⟩

end Weak

end Kinetic
end
