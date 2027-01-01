module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

theorem cutoff {G K : Set Vel} (hG : IsOpen G) (hK : IsCompact K) (hk : K ⊆ G) :
    ∃ φ, IsTest φ ∧ ∀ μ : ProbabilityMeasure Vel,
      (μ : Measure Vel) K ≤ ENNReal.ofReal (∫ v, φ v ∂(μ : Measure Vel)) ∧
      ENNReal.ofReal (∫ v, φ v ∂(μ : Measure Vel)) ≤ (μ : Measure Vel) G := by
  obtain ⟨V,hV,hkv,hc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨φ,hd,hp,hs,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) (hV.inter hG)
    hK.isClosed (subset_inter hkv hk)
  have hφ : HasCompactSupport φ := by
    rw [HasCompactSupport,tsupport,hs]
    exact hc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  have h0 (v : Vel) := hp (mem_range_self v)
  refine ⟨φ,⟨hd,hφ⟩,fun μ => ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal (hd.continuous.integrable_of_hasCompactSupport hφ)
    (ae_of_all _ fun v => (h0 v).1),← lintegral_indicator_one hK.measurableSet,
    ← lintegral_indicator_one hG.measurableSet]
  constructor
  · apply lintegral_mono
    intro v
    by_cases hv : v ∈ K
    · simp [hv,(h1 v).mp hv]
    · simp [hv]
  · apply lintegral_mono
    intro v
    by_cases hv : v ∈ G
    · simpa [hv] using ENNReal.ofReal_le_ofReal (h0 v).2
    · have he : φ v = 0 := Function.notMem_support.mp (by rw [hs]; simp [hv])
      simp [he]

theorem narrow_of_obs {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μ : ι → ProbabilityMeasure Vel} {ν : ProbabilityMeasure Vel}
    (h : ∀ φ, IsTest φ → Tendsto (fun i => ∫ v, φ v ∂(μ i : Measure Vel)) l
      (𝓝 (∫ v, φ v ∂(ν : Measure Vel)))) : Tendsto μ l (𝓝 ν) := by
  refine tendsto_of_forall_isOpen_le_liminf' (μs := μ) fun G hG => ?_
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  obtain ⟨K,hk,hK,hlt⟩ := hG.exists_lt_isCompact hr
  obtain ⟨φ,hφ,hc⟩ := cutoff hG hK hk
  refine le_liminf_of_le (by isBoundedDefault) ?_
  have ht := (ENNReal.continuous_ofReal.tendsto _).comp (h φ hφ)
  filter_upwards [ht.eventually (lt_mem_nhds (hlt.trans_le (hc ν).1))] with i hi
  exact le_trans (le_of_lt hi) (hc (μ i)).2

theorem law_tendsto {γ E : ℝ} {b : ℝ → ℝ} {x : Density} {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {u : ι → Density}
    (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b)
    (hx : InBall E x) (hi : ∀ i, InBall E (u i))
    (hd : Tendsto (fun i => distB (power γ b) E (u i) x) l (𝓝 0)) :
    Tendsto (fun i => law (hi i)) l (𝓝 (law hx)) := by
  apply narrow_of_obs
  intro φ hφ
  simp only [obs_law]
  exact obs_tendsto hl hu hb hφ hx hi hd

end Transport

end Kinetic
end
