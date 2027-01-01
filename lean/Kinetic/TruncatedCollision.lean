module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LargeVelocity

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


theorem integral_largeSet_limit {μ : Measure ℝ} [SFinite μ] {F : ℝ × Collision → ℝ}
    (hi : Integrable ((largeSet 0).indicator F) (μ.prod collisionLaw)) :
    Tendsto (fun n => ∫ p, (largeSet (reciprocalWidth n)).indicator F p ∂μ.prod collisionLaw)
      atTop (𝓝 (∫ p, (largeSet 0).indicator F p ∂μ.prod collisionLaw)) := by
  let := collision_sigma_finite
  let V := (largeSet 0).indicator F
  have he (n) : (largeSet (reciprocalWidth n)).indicator F =
      (largeSet (reciprocalWidth n)).indicator V := by
    funext p
    by_cases h : p ∈ largeSet (reciprocalWidth n)
    · have hh : p ∈ largeSet 0 := ⟨h.1,(reciprocalWidth_pos n).le.trans h.2⟩
      simp only [indicator_of_mem h,V,indicator_of_mem hh]
    rw [indicator_of_notMem h,indicator_of_notMem h]
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun p => ‖V p‖)
    (fun n => (hi.indicator (measurable_largeSet _)).aestronglyMeasurable)
    hi.norm (fun n => ae_of_all _ (fun p => ?_)) ?_
  · by_cases h : p ∈ largeSet (reciprocalWidth n) <;> simp [indicator,h]
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae impact_regular] with p hp
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [reciprocalWidth_limit.eventually (gt_mem_nhds hp.1.1)] with n hn
    by_cases hk : 1 < ‖p.2.1.2‖
    · exact (indicator_of_mem (show p ∈ largeSet (reciprocalWidth n) from ⟨hk,hn.le⟩) V).symm
    simp [indicator,largeSet,hk]

theorem axialTerm_measurable {b : ℝ → ℝ} (hb : Measurable b)
    {f : Path} (hf : Measurable (Function.uncurry f)) (γ : ℝ) {φ : Density} (h : IsTest φ) :
    Measurable ((largeSet 0).indicator (axialTerm γ b f φ)) := by
  let J := (largeSet 0).indicator (incomingTerm γ b f φ)
  have hJ : Measurable J := (incomingTerm_measurable hb hf γ h).indicator (measurable_largeSet _)
  have e : (largeSet 0).indicator (axialTerm γ b f φ) = fun p => J p + J (p.1,axialFlip p.2) :=
    funext fun p => (incomingTerm_pair γ b f φ 0 p).2
  rw [e]
  exact hJ.add (hJ.comp (measurable_fst.prodMk (axialFlip_preserving.measurable.comp measurable_snd)))

theorem truncated_exchange {γ : ℝ} (hγ : γ ≤ 0) {b : ℝ → ℝ} (hb : Measurable b)
    {f : Path} (hf : Measurable (Function.uncurry f))
    {μ : Measure ℝ} [SFinite μ] (hgood : ∀ᵐ p ∂μ.prod collisionLaw, Admissible (f p.1))
    (hi : Integrable (collisionBudget b f) (μ.prod collisionLaw))
    {φ : Density} {M : ℝ} (h : IsTest φ) (hM : 0 ≤ M) (hl : GradientBound φ M)
    {r : ℝ} (hr : 0 < r) :
    (∫ p, (largeSet r).indicator (directTermB γ b f φ) p ∂μ.prod collisionLaw) =
      ∫ p, (largeSet r).indicator (axialTerm γ b f φ) p ∂μ.prod collisionLaw := by
  let J := (largeSet r).indicator (incomingTerm γ b f φ)
  have hm : Measurable J := (incomingTerm_measurable hb hf γ h).indicator (measurable_largeSet _)
  have hj : Integrable J (μ.prod collisionLaw) :=
    (hi.const_mul (M/r)).mono' hm.aestronglyMeasurable
      (hgood.mono fun p hp => largeTerm_incoming_bound hγ b f p hp hr h hM hl)
  obtain ⟨hu,eu⟩ := timed_symmetry reverse_preserving hm hj
  obtain ⟨hv,ev⟩ := timed_symmetry axialFlip_preserving hm hj
  have e₁ : (largeSet r).indicator (directTermB γ b f φ) = fun p => J p + J (p.1,reverseCollision p.2) :=
    funext fun p => (incomingTerm_pair γ b f φ r p).1
  have e₂ : (largeSet r).indicator (axialTerm γ b f φ) = fun p => J p + J (p.1,axialFlip p.2) :=
    funext fun p => (incomingTerm_pair γ b f φ r p).2
  rw [e₁,e₂,integral_add hj hu,integral_add hj hv,eu,ev]

end Kinetic
end
