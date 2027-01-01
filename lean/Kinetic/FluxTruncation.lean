module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RotationWork
public import Kinetic.Truncate

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def innerFlux (r : ℝ) (U : Pair → ℝ) (z : Pair) : ℝ := U z - outerFlux r U z

theorem outerFlux_measurable {U : Pair → ℝ} (hu : Measurable U) (r : ℝ) :
    Measurable (outerFlux r U) :=
  Measurable.ite (measurableSet_le measurable_const measurable_snd.norm) hu measurable_const

theorem innerFlux_measurable {U : Pair → ℝ} (hu : Measurable U) (r : ℝ) :
    Measurable (innerFlux r U) := hu.sub (outerFlux_measurable hu r)

theorem cut_costs (r : ℝ) (U F : Pair → ℝ) (w : Vel → ℝ) (R : Vel ≃ₗᵢ[ℝ] Vel) (z : Pair) :
    actionDensity R w F (innerFlux r U) z ≤ actionDensity R w F U z ∧
    actionDensity R w F (outerFlux r U) z ≤ actionDensity R w F U z := by
  by_cases hh : r ≤ ‖z.2‖ <;> simp [actionDensity, innerFlux, outerFlux, hh, quadratic]

theorem cut_action (r : ℝ) (U F : Pair → ℝ) (w : Vel → ℝ) (R : Vel ≃ₗᵢ[ℝ] Vel) :
    rotA R w F (innerFlux r U) ≤ rotA R w F U ∧
    rotA R w F (outerFlux r U) ≤ rotA R w F U :=
  ⟨lintegral_mono fun z => (cut_costs r U F w R z).1,
    lintegral_mono fun z => (cut_costs r U F w R z).2⟩

theorem innerFlux_action_limit {U F : Pair → ℝ} {w : Vel → ℝ} (hm : Measurable F)
    (hu : Measurable U) (hw : Measurable w) {R : Vel ≃ₗᵢ[ℝ] Vel}
    (ha : rotA R w F U < ⊤) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => rotA R w F (innerFlux (r n) U)) atTop (𝓝 0) := by
  have h := tendsto_lintegral_of_dominated_convergence (μ := (volume : Measure Pair))
    (f := fun _ => 0) (actionDensity R w F U)
    (fun n => measurable_actionDensity hm (innerFlux_measurable hu (r n)) hw R)
    (fun n => ae_of_all _ fun z => (cut_costs (r n) U F w R z).1) ha.ne
  rw [lintegral_zero] at h
  apply h
  filter_upwards [pair_norm_pos] with z hz
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hr.eventually (gt_mem_nhds hz)] with n hn
  simp [actionDensity, innerFlux, outerFlux, hn.le, quadratic]

theorem truncation_on_sphere {r : ℝ} {z : Pair} (hz : ‖z.2‖ < r)
    (U : Pair → ℝ) (σ : Direction) : outerFlux r U (z.1, ‖z.2‖ • σ.val) = 0 := by
  have hs : ‖σ.val‖ = 1 := by simpa [Metric.mem_sphere] using σ.property
  simp [outerFlux, norm_smul, hs, not_le.mpr hz]

theorem cut_centered {r δ : ℝ} (hr : δ ≤ r) (U : Pair → ℝ) :
    centeredSmall δ (innerFlux r U) = centeredSmall δ U ∧
    centeredSmall δ (outerFlux r U) = 0 := by
  constructor <;> funext z
  · by_cases h : ‖z.2‖ < δ
    · have h₀ : outerFlux r U z = 0 := if_neg (not_le.mpr (h.trans_le hr))
      simp only [centeredSmall, if_pos h, innerFlux, radialMean, h₀,
        truncation_on_sphere (h.trans_le hr) U, sub_zero]
    · simp [centeredSmall, h]
  · by_cases h : ‖z.2‖ < δ
    · have h₀ : outerFlux r U z = 0 := if_neg (not_le.mpr (h.trans_le hr))
      simp only [centeredSmall, if_pos h, radialMean, h₀,
        truncation_on_sphere (h.trans_le hr) U, integral_zero, sub_zero, Pi.zero_apply]
    · simp [centeredSmall, h]

theorem cut_nested {r δ : ℝ} (hr : δ ≤ r) (U : Pair → ℝ) :
    outerFlux δ (outerFlux r U) = outerFlux r U ∧
    outerFlux δ (innerFlux r U) = outerFlux δ U - outerFlux r U := by
  constructor <;> funext z <;> by_cases hz : δ ≤ ‖z.2‖
  · simp [outerFlux, hz]
  · simp [outerFlux, hz, mt (hr.trans ·) hz]
  · simp [outerFlux, innerFlux, hz]
  · simp [outerFlux, innerFlux, hz, mt (hr.trans ·) hz]

theorem cut_smoothing {r δ : ℝ} (hr : δ ≤ r) (hd : 0 < δ) {U : Pair → ℝ}
    (ho : Integrable (outerFlux δ U)) (ho' : Integrable (outerFlux r U)) (c k : Vel) :
    smoothFlux δ (outerFlux r U) c k = smoothPair δ (outerFlux r U) c k ∧
    smoothFlux δ (innerFlux r U) c k = smoothFlux δ U c k - smoothFlux δ (outerFlux r U) c k := by
  have hs (V : Pair → ℝ) : smoothFlux δ V c k =
      smoothPair δ (outerFlux δ V) c k + gRel δ k * ∫ z, damping δ c z *
        (Real.cosh (crossArg δ k z.2) - 1) * centeredSmall δ V z := rfl
  obtain ⟨ho₁, hi₁⟩ := cut_nested hr U
  obtain ⟨hi₂, ho₂⟩ := cut_centered hr U
  have hx : smoothFlux δ (outerFlux r U) c k = smoothPair δ (outerFlux r U) c k := by
    simp [hs, ho₁, ho₂]
  refine ⟨hx, ?_⟩
  rw [hx, hs, hs, hi₁, hi₂]
  have h : smoothPair δ (outerFlux δ U - outerFlux r U) c k =
      smoothPair δ (outerFlux δ U) c k - smoothPair δ (outerFlux r U) c k := by
    simp only [smoothPair, Pi.sub_apply, mul_sub]
    exact integral_sub (pair_integrable ho hd c k false) (pair_integrable ho' hd c k false)
  rw [h]
  ring

end Kinetic
end
