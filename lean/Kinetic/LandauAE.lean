module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

private theorem continuous_vel_iff {X : Type*} [TopologicalSpace X]
    {g : X → Vel} :
    Continuous g ↔ ∀ i : Fin 3, Continuous (fun x => g x i) := by
  let e : Vel ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v i => v i
      invFun := fun v => WithLp.toLp 2 v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  constructor
  · intro h
    have hc : Continuous (fun x i => g x i) :=
      e.toLinearMap.continuous_of_finiteDimensional.comp h
    exact continuous_pi_iff.mp hc
  · intro h
    have hc : Continuous (fun x i => g x i) := continuous_pi h
    exact e.symm.toLinearMap.continuous_of_finiteDimensional.comp hc

private theorem tangent_continuous (i : Fin 3) : Continuous (tangent i) := by
  have hc : ∀ j : Fin 3, Continuous (fun k : Vel => k j) :=
    continuous_vel_iff.mp (continuous_id : Continuous (id : Vel → Vel))
  have hz : Continuous (fun _ : Vel => (0 : ℝ)) := continuous_const
  apply continuous_vel_iff.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact hz
  · exact (hc 2).neg
  · exact hc 1
  · exact hc 2
  · exact hz
  · exact (hc 0).neg
  · exact (hc 1).neg
  · exact hc 0
  · exact hz

theorem testL_meas {φ : Density} (hφ : IsTest φ) : Measurable (testL φ) := by
  have hp : ContDiff ℝ ∞ (fun z : Pair => z.1 + (1 / 2 : ℝ) • z.2) := by
    fun_prop
  have hm : ContDiff ℝ ∞ (fun z : Pair => z.1 - (1 / 2 : ℝ) • z.2) := by
    fun_prop
  have hpair : ContDiff ℝ ∞ (Function.uncurry (pairTest φ)) :=
    (hφ.1.comp hp).add (hφ.1.comp hm)
  have hd : Continuous (fderiv ℝ (Function.uncurry (pairTest φ))) :=
    hpair.continuous_fderiv (by simp)
  apply Continuous.measurable
  apply continuous_vel_iff.mpr
  intro i
  have ht : Continuous (fun z : Pair => ((0 : Vel), tangent i z.2)) :=
    continuous_const.prodMk ((tangent_continuous i).comp continuous_snd)
  exact hd.clm_apply ht

private theorem integrable_sections_congr {μ : Measure ℝ} [SigmaFinite μ]
    {g k : ℝ × Pair → ℝ}
    (hg : Integrable g (μ.prod volume))
    (hk : Measurable k)
    (he : ∀ᵐ τ ∂μ, ∀ᵐ z : Pair, g (τ, z) = k (τ, z)) :
    Integrable k (μ.prod volume) := by
  have hg' := (integrable_prod_iff hg.aestronglyMeasurable).mp hg
  have hk' : AEStronglyMeasurable k (μ.prod volume) :=
    hk.aestronglyMeasurable
  apply (integrable_prod_iff hk').mpr
  constructor
  · filter_upwards [hg'.1, he] with τ hτ heτ
    exact hτ.congr heτ
  · apply hg'.2.congr
    filter_upwards [he] with τ heτ
    apply integral_congr_ae
    filter_upwards [heτ] with z hz
    exact congrArg (fun r : ℝ => ‖r‖) hz

theorem continuityL_congr {T : ℝ} {f : Path} {V W : CurrentL}
    (h : ContinuityL f V T) (hw : Measurable (Function.uncurry W))
    (he : ∀ᵐ t ∂volume.restrict (Ioc 0 T), V t =ᵐ[volume] W t) :
    ContinuityL f W T := by
  intro s t hs hst ht φ hφ
  obtain ⟨hint, heq⟩ := h s t hs hst ht φ hφ
  have he' : ∀ᵐ τ ∂volume.restrict (Ioc s t), V τ =ᵐ[volume] W τ :=
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht) he
  have hsec : ∀ᵐ τ ∂volume.restrict (Ioc s t), ∀ᵐ z : Pair,
      inner ℝ (V τ z) (testL φ z) = inner ℝ (W τ z) (testL φ z) := by
    filter_upwards [he'] with τ hτ
    filter_upwards [hτ] with z hz
    rw [hz]
  constructor
  · have hi : Continuous (fun q : Vel × Vel => inner ℝ q.1 q.2) :=
      continuous_fst.inner continuous_snd
    have hm : Measurable
        (fun p : ℝ × Pair => inner ℝ (W p.1 p.2) (testL φ p.2)) :=
      hi.measurable.comp (hw.prodMk ((testL_meas hφ).comp measurable_snd))
    exact integrable_sections_congr hint hm hsec
  · refine heq.trans ?_
    apply congrArg (fun r : ℝ => 2 * r)
    apply integral_congr_ae
    filter_upwards [hsec] with τ hτ
    exact integral_congr_ae hτ

end Kinetic
end
