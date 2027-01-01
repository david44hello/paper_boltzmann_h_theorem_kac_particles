module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau
public import Kinetic.Moll

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

open scoped Convolution

private def mollSet (m : ℕ) : Set Pair :=
  Metric.closedBall (0 : Pair) (m : ℝ) ∩
    {x : Pair | 1 / ((m : ℝ) + 1) ≤ ‖x.2‖}

private lemma mollSet_compact (m : ℕ) : IsCompact (mollSet m) := by
  unfold mollSet
  exact (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_snd.norm)

private lemma mollSet_subset (m : ℕ) : mollSet m ⊆ offAxis := by
  intro x hx
  change x.2 ≠ 0
  apply norm_pos_iff.mp
  exact lt_of_lt_of_le (by positivity : 0 < 1 / ((m : ℝ) + 1)) hx.2

private lemma moll_radius_tendsto (a : ℝ) :
    Tendsto (fun n : ℕ => a / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro n
    exact le_add_of_nonneg_right zero_le_one
  exact tendsto_const_nhds.div_atTop ht

private lemma mollSet_nhds {z : Pair} (hz : z ∈ offAxis) :
    ∃ m : ℕ, mollSet m ∈ 𝓝 z := by
  have hz' : 0 < ‖z.2‖ := norm_pos_iff.mpr hz
  have ha : ∀ᶠ m : ℕ in atTop, ‖z‖ < (m : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖z‖)
  have hb : ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ) + 1) < ‖z.2‖ :=
    (moll_radius_tendsto 1).eventually (gt_mem_nhds hz')
  obtain ⟨m, hm, hk⟩ := (ha.and hb).exists
  have hball : Metric.ball (0 : Pair) (m : ℝ) ∈ 𝓝 z :=
    Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball] using hm)
  have ho : IsOpen {x : Pair | 1 / ((m : ℝ) + 1) < ‖x.2‖} :=
    isOpen_lt continuous_const continuous_snd.norm
  have hk' : {x : Pair | 1 / ((m : ℝ) + 1) < ‖x.2‖} ∈ 𝓝 z :=
    ho.mem_nhds hk
  refine ⟨m, ?_⟩
  filter_upwards [hball, hk'] with x hx hx'
  exact ⟨Metric.ball_subset_closedBall hx, le_of_lt hx'⟩

private lemma mollSet_integrable {g : Pair → ℝ}
    (hg : LocallyIntegrableOn g offAxis) (m : ℕ) :
    Integrable ((mollSet m).indicator g) := by
  apply (integrable_indicator_iff (mollSet_compact m).measurableSet).mpr
  apply hg.integrableOn_compact_subset
  all_goals
    first
    | exact mollSet_compact m
    | exact mollSet_subset m

private lemma moll_pair_negInvariant :
    (volume : Measure Pair).IsNegInvariant := by
  change ((volume : Measure Vel).prod (volume : Measure Vel)).IsNegInvariant
  first
  | infer_instance
  | have hv : MeasurePreserving (fun x : Vel => -x)
        (volume : Measure Vel) (volume : Measure Vel) := by
      first
      | exact measurePreserving_neg _
      | let e : Vel ≃ₗᵢ[ℝ] Vel :=
          { toFun := fun x => -x
            invFun := fun x => -x
            left_inv := fun x => neg_neg x
            right_inv := fun x => neg_neg x
            map_add' := by
              intro x y
              simp [add_comm]
            map_smul' := by
              intro c x
              simp
            norm_map' := fun x => norm_neg x }
        exact e.measurePreserving
    constructor
    change Measure.map
        (Prod.map (fun x : Vel => -x) (fun x : Vel => -x))
        ((volume : Measure Vel).prod (volume : Measure Vel)) =
      (volume : Measure Vel).prod (volume : Measure Vel)
    first
    | exact (hv.prod hv).map_eq
    | rw [← Measure.map_prod_map _ _ hv.measurable hv.measurable, hv.map_eq]

private lemma moll_tendsto_integrable {g : Pair → ℝ} (hg : Integrable g) :
    ∀ᵐ z : Pair,
      Tendsto (fun n => ∫ x : Pair, g x * moll n z x) atTop (𝓝 (g z)) := by
  haveI : (volume : Measure Pair).IsAddHaarMeasure := by
    first
    | constructor <;> infer_instance
    | change ((volume : Measure Vel).prod (volume : Measure Vel)).IsAddHaarMeasure
      first
      | infer_instance
      | constructor <;> infer_instance
  haveI : (volume : Measure Pair).IsNegInvariant := moll_pair_negInvariant
  have hout : Tendsto (fun n : ℕ => (bumpAt n).rOut) atTop (𝓝 0) :=
    moll_radius_tendsto 2
  have hratio : ∀ n : ℕ, (bumpAt n).rOut ≤ 2 * (bumpAt n).rIn := by
    intro n
    apply le_of_eq
    change 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1))
    rw [← mul_div_assoc, mul_one]
  have hc : ∀ᵐ z : Pair,
      Tendsto
        (fun n : ℕ =>
          ((bumpAt n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) z)
        atTop (𝓝 (g z)) := by
    exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (K := 2) (φ := bumpAt) hout (Eventually.of_forall hratio)
      hg.locallyIntegrable
  filter_upwards [hc] with z hz
  refine hz.congr' (Eventually.of_forall fun n => ?_)
  change ((bumpAt n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) z =
    ∫ x : Pair, g x * moll n z x
  rw [convolution_eq_swap]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, moll, mul_comm]

private lemma moll_eventually_eq {z : Pair} {s : Set Pair}
    (hs : s ∈ 𝓝 z) (g : Pair → ℝ) :
    (fun n => ∫ x : Pair, s.indicator g x * moll n z x) =ᶠ[atTop]
      (fun n => ∫ x : Pair, g x * moll n z x) := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hs
  have ht : Tendsto (fun n : ℕ => (bumpAt n).rOut) atTop (𝓝 0) :=
    moll_radius_tendsto 2
  have hsmall : ∀ᶠ n : ℕ in atTop, (bumpAt n).rOut < ε :=
    ht.eventually (gt_mem_nhds hε)
  filter_upwards [hsmall] with n hn
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ s
  · simp [hx]
  · have hzero : moll n z x = 0 := by
      by_contra h
      have hmem : z - x ∈ Function.support ((bumpAt n).normed volume) := h
      rw [ContDiffBump.support_normed_eq] at hmem
      rw [Metric.mem_ball, dist_zero_right] at hmem
      apply hx
      apply hsub
      rw [Metric.mem_ball, dist_comm, dist_eq_norm]
      exact lt_trans hmem hn
    simp [hzero]

theorem moll_tendsto_local {g : Pair → ℝ} (hg : LocallyIntegrableOn g offAxis) :
    ∀ᵐ z : Pair, z ∈ offAxis →
      Tendsto (fun n => ∫ x : Pair, g x * moll n z x) atTop (𝓝 (g z)) := by
  have hall : ∀ᵐ z : Pair, ∀ m : ℕ,
      Tendsto (fun n => ∫ x : Pair, (mollSet m).indicator g x * moll n z x)
        atTop (𝓝 ((mollSet m).indicator g z)) := by
    rw [ae_all_iff]
    intro m
    exact moll_tendsto_integrable (mollSet_integrable hg m)
  filter_upwards [hall] with z hz
  intro hza
  obtain ⟨m, hm⟩ := mollSet_nhds hza
  have hlim := hz m
  rw [Set.indicator_of_mem (mem_of_mem_nhds hm) g] at hlim
  exact hlim.congr' (moll_eventually_eq hm g)

end Kinetic
end
