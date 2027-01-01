module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
open Weak

variable {γ θ C E : ℝ} {b : ℝ → ℝ} {u : Vel}
  {n : ℕ → ℕ} {r : ℕ → ℝ≥0∞} {P : ∀ k, ℝ → Law (n k + 2)} {Q : ℝ → ProbabilityMeasure Cloud}

/-- The first tests of the countable family. -/
def firsts (m : ℕ) (i : Fin m) : Density := tests i

theorem firsts_test (m : ℕ) (i : Fin m) : IsTest (firsts m i) := tests_test i

theorem cyl_firsts {m : ℕ} (ψ : (Fin m → ℝ) → ℝ) (μ : Cloud) :
    cyl ψ (firsts m) μ = ψ (fun i => coords μ i) := rfl

/-- More tests do not change the class of the functions. -/
theorem widen {m m' : ℕ} (h : m ≤ m') {ψ : (Fin m → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∃ ψ' : (Fin m' → ℝ) → ℝ, ContDiff ℝ 1 ψ' ∧ ∀ μ, cyl ψ' (firsts m') μ = cyl ψ (firsts m) μ := by
  refine ⟨fun y => ψ (fun i => y (Fin.castLE h i)),hψ.comp (contDiff_pi.mpr fun i => ?_),fun μ => rfl⟩
  exact contDiff_apply ℝ (fun _ : Fin m' => ℝ) _

/-- The algebra of the smooth functions of finitely many averages. -/
def smooths : Subalgebra ℝ C(Cloud, ℝ) where
  carrier := {f | ∃ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ), ContDiff ℝ 1 ψ ∧ ∀ μ, f μ = cyl ψ (firsts m) μ}
  mul_mem' := by
    rintro f g ⟨m,ψ,hψ,hf⟩ ⟨m',ψ',hψ',hg⟩
    obtain ⟨a,ha,hae⟩ := widen (le_max_left m m') hψ
    obtain ⟨c,hc,hce⟩ := widen (le_max_right m m') hψ'
    refine ⟨max m m',fun y => a y * c y,ha.mul hc,fun μ => ?_⟩
    rw [ContinuousMap.mul_apply,hf,hg,← hae,← hce]
    rfl
  add_mem' := by
    rintro f g ⟨m,ψ,hψ,hf⟩ ⟨m',ψ',hψ',hg⟩
    obtain ⟨a,ha,hae⟩ := widen (le_max_left m m') hψ
    obtain ⟨c,hc,hce⟩ := widen (le_max_right m m') hψ'
    refine ⟨max m m',fun y => a y + c y,ha.add hc,fun μ => ?_⟩
    rw [ContinuousMap.add_apply,hf,hg,← hae,← hce]
    rfl
  algebraMap_mem' := fun x => ⟨0,fun _ => x,contDiff_const,fun μ => rfl⟩

theorem smooths_separate : smooths.SeparatesPoints := by
  intro μ ν hne
  have h : coords μ ≠ coords ν := fun h => hne (coords_embedding.injective h)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  refine ⟨fun μ => coords μ j,⟨⟨fun μ => coords μ j,(continuous_apply j).comp coords_continuous⟩,?_,rfl⟩,hj⟩
  exact ⟨j+1,fun y => y (Fin.last j),contDiff_apply ℝ (fun _ : Fin (j+1) => ℝ) _,fun μ => rfl⟩

/-- On the clouds with bounded energy every continuous function is close to a smooth function
of finitely many averages. -/
theorem cyl_dense (E : ℝ) {χ : Cloud → ℝ} (hχ : Continuous χ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ), ContDiff ℝ 1 ψ ∧
      ∀ μ, warmth μ ≤ ENNReal.ofReal E → |χ μ - cyl ψ (firsts m) μ| ≤ ε := by
  obtain ⟨g,⟨m,ψ,hψ,hg⟩,h⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    smooths_separate ⟨χ,hχ⟩ (warm_compact E) hε
  refine ⟨m,ψ,hψ,fun μ hμ => ?_⟩
  rw [← hg μ,abs_sub_comm]
  exact (h μ hμ).le

/-- The averages of a continuous function are close to those of a smooth function of averages. -/
theorem average_close {R : ProbabilityMeasure Cloud} (hR : ∀ᵐ μ : Cloud ∂(R : Measure Cloud), warmth μ ≤ ENNReal.ofReal E)
    {χ : Cloud → ℝ} (hχ : Continuous χ) (hb : ∃ c, ∀ μ, |χ μ| ≤ c) {m : ℕ} {ψ : (Fin m → ℝ) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) {ε : ℝ} (h : ∀ μ, warmth μ ≤ ENNReal.ofReal E → |χ μ - cyl ψ (firsts m) μ| ≤ ε) :
    |(∫ μ, χ μ ∂(R : Measure Cloud)) - ∫ μ, cyl ψ (firsts m) μ ∂(R : Measure Cloud)| ≤ ε := by
  obtain ⟨c,hc⟩ := hb
  obtain ⟨c',hc'⟩ := cyl_bdd hψ (firsts_test m)
  have h₁ : Integrable χ (R : Measure Cloud) :=
    Integrable.of_bound hχ.measurable.aestronglyMeasurable c (ae_of_all _ hc)
  have h₂ : Integrable (cyl ψ (firsts m)) (R : Measure Cloud) :=
    Integrable.of_bound (cyl_cont hψ (firsts_test m)).measurable.aestronglyMeasurable c' (ae_of_all _ hc')
  rw [← integral_sub h₁ h₂]
  have := norm_integral_le_of_norm_le_const (μ := (R : Measure Cloud))
    (f := fun μ => χ μ - cyl ψ (firsts m) μ) (C := ε) (hR.mono fun μ hμ => h μ hμ)
  rw [Real.norm_eq_abs] at this
  simpa using this

/-- Two laws of clouds with bounded energy agree if the smooth functions of averages have the same means. -/
theorem law_unique {R R' : ProbabilityMeasure Cloud}
    (hR : ∀ᵐ μ : Cloud ∂(R : Measure Cloud), warmth μ ≤ ENNReal.ofReal E)
    (hR' : ∀ᵐ μ : Cloud ∂(R' : Measure Cloud), warmth μ ≤ ENNReal.ofReal E)
    (h : ∀ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ), ContDiff ℝ 1 ψ →
      (∫ μ, cyl ψ (firsts m) μ ∂(R : Measure Cloud)) = ∫ μ, cyl ψ (firsts m) μ ∂(R' : Measure Cloud)) : R = R' := by
  apply Subtype.ext
  haveI : IsFiniteMeasure (R : Measure Cloud) := inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure (μ := (R : Measure Cloud)) (ν := (R' : Measure Cloud))
    fun χ => ?_
  have hb : ∃ c, ∀ μ, |χ μ| ≤ c := ⟨‖χ‖,fun μ => χ.norm_coe_le_norm μ⟩
  have key : ∀ ε > 0, |(∫ μ, χ μ ∂(R : Measure Cloud)) - ∫ μ, χ μ ∂(R' : Measure Cloud)| ≤ 0 + ε := by
    intro ε hε
    obtain ⟨m,ψ,hψ,hc⟩ := cyl_dense E χ.continuous (show 0 < ε/2 by positivity)
    have h₁ := abs_le.mp (average_close hR χ.continuous hb hψ hc)
    have h₂ := abs_le.mp (average_close hR' χ.continuous hb hψ hc)
    have h₃ := h m ψ hψ
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add key))

/-- The limit laws depend continuously on the time. -/
theorem law_continuous (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hr : ∀ k, r k < ⊤)
    (hH : ∀ k, Herd (cutoff γ b (r k)) (maxwellian 1 u θ) (P k))
    (hW : ∀ k, WeakMaster (cutoff γ b (r k)) (P k)) (hL : ∀ k, Level (maxwellian 1 u θ) C (P k 0))
    (hQ : ∀ t, 0 ≤ t → Tendsto (fun k => cloudLaw (P k t)) atTop (𝓝 (Q t)))
    (hE : ∀ t, 0 ≤ t → ∀ᵐ μ : Cloud ∂(Q t : Measure Cloud), warmth μ ≤ ENNReal.ofReal E) :
    ContinuousOn Q (Ici 0) := by
  have hmod {m : ℕ} {ψ : (Fin m → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ) : ∃ L, 0 ≤ L ∧ ∀ s t, 0 ≤ s → 0 ≤ t →
      |(∫ μ, cyl ψ (firsts m) μ ∂(Q t : Measure Cloud)) - ∫ μ, cyl ψ (firsts m) μ ∂(Q s : Measure Cloud)| ≤
        L * Real.sqrt |t-s| := by
    obtain ⟨L,hL0,h⟩ := cyl_modulus hl hu hb u θ C hψ (firsts_test m)
    have key : ∀ s t, 0 ≤ s → s ≤ t →
        |(∫ μ, cyl ψ (firsts m) μ ∂(Q t : Measure Cloud)) - ∫ μ, cyl ψ (firsts m) μ ∂(Q s : Measure Cloud)| ≤
          L * Real.sqrt (t-s) := by
      intro s t hs hst
      have hcc := cyl_cont hψ (firsts_test m)
      have hcb := cyl_bdd hψ (firsts_test m)
      have hl' := (average_limit (fun k => (hH k).sym t (hs.trans hst)) (hQ t (hs.trans hst)) hcc hcb).sub
        (average_limit (fun k => (hH k).sym s hs) (hQ s hs) hcc hcb)
      exact le_of_tendsto hl'.abs (Eventually.of_forall fun k => h _ _ _ (hr k) (hH k) (hW k) (hL k) s t hs hst)
    refine ⟨L,hL0,fun s t hs ht => ?_⟩
    rcases le_total s t with hst|hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      exact key s t hs hst
    · rw [abs_sub_comm,abs_sub_comm t s,abs_of_nonneg (sub_nonneg.mpr hst)]
      exact key t s ht hst
  intro s hs
  have hs0 : 0 ≤ s := hs
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun χ => ?_
  have hb' : ∃ c, ∀ μ, |χ μ| ≤ c := ⟨‖χ‖,fun μ => χ.norm_coe_le_norm μ⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,ψ,hψ,hc⟩ := cyl_dense E χ.continuous (show 0 < ε/4 by positivity)
  obtain ⟨L,hL0,hLip⟩ := hmod hψ
  have hz : Tendsto (fun t => L * Real.sqrt |t-s|) (𝓝[Ici 0] s) (𝓝 0) := by
    have : Continuous fun t => L * Real.sqrt |t-s| := by fun_prop
    have h₁ := this.tendsto s
    simp only [sub_self,abs_zero,Real.sqrt_zero,mul_zero] at h₁
    exact h₁.mono_left nhdsWithin_le_nhds
  filter_upwards [hz.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)),self_mem_nhdsWithin] with t h₁ h₂
  have ht0 : 0 ≤ t := h₂
  have k₁ := abs_le.mp (average_close (hE t ht0) χ.continuous hb' hψ hc)
  have k₂ := abs_le.mp (average_close (hE s hs0) χ.continuous hb' hψ hc)
  have k₃ := abs_le.mp (hLip s t hs0 ht0)
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end Kinetic.Kac
end
