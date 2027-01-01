module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFreeSphere

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Free
open Weak

/-- One velocity after a collision. -/
def hit (v w : Vel) (σ : Direction) : Vel := (1/2:ℝ) • (v+w) + (1/2:ℝ) • (‖v-w‖ • σ.val)

theorem hit_thales (v w : Vel) (σ : Direction) : hit v w σ = w + thales (v-w) σ := by
  simp only [hit,thales]
  module

/-- Two directions. -/
def twoLaw : Measure (Direction × Direction) := sphereLaw.prod sphereLaw

instance : IsProbabilityMeasure twoLaw := by
  haveI := sphere_prob
  exact inferInstanceAs (IsProbabilityMeasure (sphereLaw.prod sphereLaw))

/-- A velocity after two collisions: first with `x.2.2`, then with `x.2.1`. -/
def twice (x : Vel × Vel × Vel) (s : Direction × Direction) : Vel := hit (hit x.1 x.2.2 s.1) x.2.1 s.2

theorem twice_meas : Measurable (Function.uncurry twice) := by
  unfold twice hit
  fun_prop

theorem twice_slice (x : Vel × Vel × Vel) : Measurable (twice x) := by
  unfold twice hit
  fun_prop

/-- The relative velocity after the first collision. -/
def lever (a : Vel) (r : ℝ) (τ : Direction) : Vel := a + r • τ.val

theorem lever_meas (a : Vel) (r : ℝ) : Measurable (lever a r) := by unfold lever; fun_prop

theorem lever_nonzero (a : Vel) {r : ℝ} (hr : 0 < r) : ∀ᵐ τ ∂sphereLaw, lever a r τ ≠ 0 := by
  by_cases hex : ∃ τ₀ : Direction, lever a r τ₀ = 0
  · obtain ⟨τ₀,h₀⟩ := hex
    refine measure_mono_null (fun τ hτ => ?_) (point_null τ₀ 1)
    have h₁ : lever a r τ = 0 := not_not.mp hτ
    have h₂ : r • τ.val = r • τ₀.val := by
      have : a + r • τ.val = a + r • τ₀.val := h₁.trans h₀.symm
      exact add_left_cancel this
    have h₃ : τ.val = τ₀.val := smul_right_injective _ hr.ne' h₂
    change inner ℝ τ₀.val τ.val = 1
    rw [h₃,real_inner_self_eq_norm_sq,unit_len]
    norm_num
  · push Not at hex
    exact ae_of_all _ hex

/-- The chords of the two spheres avoid a null set. -/
theorem chord_null (a : Vel) {r : ℝ} (hr : 0 < r) {N : Set Vel} (hN : MeasurableSet N) (h : volume N = 0) :
    ∀ᵐ τ ∂sphereLaw, sphereLaw {e | 0 < inner ℝ e.val (lever a r τ) ∧
      (inner ℝ e.val (lever a r τ) : ℝ) • e.val ∈ N} = 0 := by
  haveI := sphere_prob
  let F : Set (Direction × Direction) :=
    {s | 0 < inner ℝ s.2.val (lever a r s.1) ∧ (inner ℝ s.2.val (lever a r s.1) : ℝ) • s.2.val ∈ N}
  have h₁ : Measurable fun s : Direction × Direction => (inner ℝ s.2.val (lever a r s.1) : ℝ) :=
    (measurable_subtype_coe.comp measurable_snd).inner ((lever_meas a r).comp measurable_fst)
  have hFm : MeasurableSet F :=
    (measurableSet_lt measurable_const h₁).inter ((h₁.smul (measurable_subtype_coe.comp measurable_snd)) hN)
  have hF : (sphereLaw.prod sphereLaw) F = 0 := by
    have hsw := (Measure.measurePreserving_swap (μ := sphereLaw) (ν := sphereLaw)).measure_preimage hFm.nullMeasurableSet
    rw [← hsw]
    refine (Measure.measure_prod_null (measurable_swap hFm)).mpr ?_
    filter_upwards [ray_null hN h] with e hZ
    let Z : Set ℝ := {ρ | 0 < ρ ∧ ρ • e.val ∈ N}
    have hZm : MeasurableSet Z := by
      have : Measurable fun ρ : ℝ => ρ • e.val := by fun_prop
      exact measurableSet_Ioi.inter (this hN)
    let Z' : Set ℝ := (fun t => inner ℝ e.val a + r*t) ⁻¹' Z
    have hZ'm : MeasurableSet Z' := (by fun_prop : Measurable fun t : ℝ => inner ℝ e.val a + r*t) hZm
    have hZ' : volume Z' = 0 := by
      have h₁ : Z' = (fun t => r*t) ⁻¹' ((fun t => inner ℝ e.val a + t) ⁻¹' Z) := rfl
      have h₂ : volume Z = 0 := hZ
      rw [h₁,Real.volume_preimage_mul_left hr.ne',measure_preimage_add,h₂,mul_zero]
    refine measure_mono_null (fun τ hτ => ?_) (height_null e hZ'm hZ')
    have h₂ : inner ℝ e.val (lever a r τ) = inner ℝ e.val a + r * inner ℝ e.val τ.val := by
      simp only [lever,inner_add_right,inner_smul_right]
    change inner ℝ e.val a + r * inner ℝ e.val τ.val ∈ Z
    rw [← h₂]
    exact hτ
  exact (Measure.measure_prod_null hFm).mp hF

theorem twice_thales (v w z : Vel) (s : Direction × Direction) : twice (v,w,z) s =
    w + thales (lever ((1/2:ℝ) • (v+z) - w) (‖v-z‖/2) s.1) s.2 := by
  have : hit v z s.1 - w = lever ((1/2:ℝ) • (v+z) - w) (‖v-z‖/2) s.1 := by
    simp only [hit,lever]
    module
  change hit (hit v z s.1) w s.2 = _
  rw [hit_thales,this]

/-- After two collisions the velocity avoids every null set almost surely. -/
theorem twice_null {x : Vel × Vel × Vel} (hx : x.1 ≠ x.2.2) {N : Set Vel} (hN : MeasurableSet N)
    (h : volume N = 0) : twoLaw {s | twice x s ∈ N} = 0 := by
  haveI := sphere_prob
  obtain ⟨v,w,z⟩ := x
  have hvz : v ≠ z := hx
  have hN'm : MeasurableSet ((fun y => w + y) ⁻¹' N) := (measurable_const_add w) hN
  have hN' : volume ((fun y => w + y) ⁻¹' N) = 0 := by rw [measure_preimage_add]; exact h
  have hr : 0 < ‖v-z‖/2 := by
    have := norm_pos_iff.mpr (sub_ne_zero.mpr hvz)
    positivity
  refine (Measure.measure_prod_null ((twice_slice (v,w,z)) hN)).mpr ?_
  filter_upwards [chord_null ((1/2:ℝ) • (v+z) - w) hr hN'm hN',lever_nonzero ((1/2:ℝ) • (v+z) - w) hr] with τ h₁ h₂
  refine measure_mono_null (fun σ hσ => ?_) (thales_null h₂ hN'm h₁)
  change w + thales (lever ((1/2:ℝ) • (v+z) - w) (‖v-z‖/2) τ) σ ∈ N
  rw [← twice_thales v w z (τ,σ)]
  exact hσ

/-- The law of the velocity after two collisions, as a kernel. -/
def landing : ProbabilityTheory.Kernel (Vel × Vel × Vel) Vel where
  toFun x := twoLaw.map (twice x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h (x : Vel × Vel × Vel) : (twoLaw.map (twice x)) s = twoLaw (Prod.mk x ⁻¹' (Function.uncurry twice ⁻¹' s)) := by
      rw [Measure.map_apply (twice_slice x) hs]
      rfl
    simp only [h]
    exact measurable_measure_prodMk_left (twice_meas hs)

theorem landing_apply (x : Vel × Vel × Vel) : landing x = twoLaw.map (twice x) := rfl

instance : IsMarkovKernel landing := ⟨fun x => ⟨by
  rw [landing_apply,Measure.map_apply (twice_slice x) MeasurableSet.univ,preimage_univ,measure_univ]⟩⟩

theorem landing_ac {x : Vel × Vel × Vel} (hx : x.1 ≠ x.2.2) : landing x ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h => ?_
  change (twoLaw.map (twice x)) s = 0
  rw [Measure.map_apply (twice_slice x) hs]
  exact twice_null hx hs h

/-- A density of this law, measurable in all variables. -/
def spray (x : Vel × Vel × Vel) (y : Vel) : ℝ :=
  (Kernel.rnDeriv landing (Kernel.const _ (densityLaw still)) x y).toReal * still y

theorem spray_meas : Measurable (Function.uncurry spray) :=
  (Kernel.measurable_rnDeriv _ _).ennreal_toReal.mul (still_state.1.1.comp measurable_snd)

theorem spray_nn (x : Vel × Vel × Vel) (y : Vel) : 0 ≤ spray x y :=
  mul_nonneg ENNReal.toReal_nonneg (still_state.2.2 y).le

theorem spray_spec {x : Vel × Vel × Vel} (hx : x.1 ≠ x.2.2) :
    landing x = volume.withDensity fun y => ENNReal.ofReal (spray x y) := by
  let η := densityLaw still
  haveI : IsProbabilityMeasure η := inferInstanceAs (IsProbabilityMeasure (densityLaw still))
  have hs : Measurable (fun v => ENNReal.ofReal (still v)) := still_state.1.1.ennreal_ofReal
  have hv : (volume : Measure Vel) ≪ η := withDensity_absolutelyContinuous' hs.aemeasurable
    (ae_of_all _ fun v => by simpa using still_state.2.2 v)
  have hk : Kernel.rnDeriv landing (Kernel.const _ η) x =ᵐ[η] (landing x).rnDeriv η :=
    Kernel.rnDeriv_eq_rnDeriv_measure (κ := landing) (η := Kernel.const _ η) (a := x)
  haveI : Measure.HaveLebesgueDecomposition (landing x) η := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  have h₁ : landing x = η.withDensity ((landing x).rnDeriv η) :=
    (Measure.withDensity_rnDeriv_eq _ _ ((landing_ac hx).trans hv)).symm
  have hm : Measurable (Kernel.rnDeriv landing (Kernel.const _ η) x) := Kernel.measurable_rnDeriv_right _ _ _
  rw [← withDensity_congr_ae hk] at h₁
  have hfin : ∀ᵐ v ∂(volume : Measure Vel), Kernel.rnDeriv landing (Kernel.const _ η) x v < ⊤ := by
    refine hv.ae_le ?_
    refine ae_lt_top hm ?_
    have h₂ : (∫⁻ v, Kernel.rnDeriv landing (Kernel.const _ η) x v ∂η) = landing x univ := by
      conv_rhs => rw [h₁]
      rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    rw [h₂]
    exact measure_ne_top _ _
  rw [h₁]
  change (volume.withDensity fun v => ENNReal.ofReal (still v)).withDensity _ = _
  rw [← withDensity_mul _ hs hm]
  refine withDensity_congr_ae ?_
  filter_upwards [hfin] with v hv'
  change ENNReal.ofReal (still v) * Kernel.rnDeriv landing (Kernel.const _ η) x v = ENNReal.ofReal (spray x v)
  rw [spray,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hv'.ne,mul_comm]

end Kinetic.Kac.Free
end
