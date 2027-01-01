module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Companion
public import Kinetic.PrePost
public import Kinetic.CoordinateVolume
public import Kinetic.SpinCosts
public import Kinetic.PairMeas

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

abbrev Raw := Vel × Vel × Direction
def partners : Measure (Vel × Direction) := (volume : Measure Vel).prod sphereLaw
def rawLaw : Measure Raw := (volume : Measure Vel).prod partners
def raw : Collision ≃ᵐ Raw :=
  (velocityEquiv.prodCongr (MeasurableEquiv.refl Direction)).trans MeasurableEquiv.prodAssoc

theorem raw_preserving : MeasurePreserving raw collisionLaw rawLaw := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  exact (measurePreserving_prodAssoc volume volume sphereLaw).comp
    (coordinate_volume.prod (MeasurePreserving.id sphereLaw))

theorem raw_incoming (f : Density) (v w : Vel) (σ : Direction) :
    incoming f (raw.symm (v,w,σ)) = f v * f w := by
  change f (velocities (centerRelative (v,w))).1 * f (velocities (centerRelative (v,w))).2 = _
  rw [velocities_inverse]

theorem raw_outgoing (f : Density) (v w : Vel) (σ : Direction) :
    outgoing f (raw.symm (v,w,σ)) = f (Matter.left v w σ) * f (Matter.right v w σ) := by
  change f ((1/2:ℝ) • (v+w) + (1/2:ℝ) • (‖v-w‖ • σ.val)) *
    f ((1/2:ℝ) • (v+w) - (1/2:ℝ) • (‖v-w‖ • σ.val)) = _
  simp only [Matter.left,Matter.right,one_div,smul_add,smul_sub]

theorem raw_lintegral {F : Collision → ℝ≥0∞} (h : Measurable F) :
    (∫⁻ z, F z ∂collisionLaw) =
    ∫⁻ v : Vel, ∫⁻ w : Vel, ∫⁻ σ, F (raw.symm (v,w,σ)) ∂sphereLaw := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  let : SFinite partners := by unfold partners; infer_instance
  have hm : Measurable (fun a : Raw => F (raw.symm a)) := h.comp raw.symm.measurable
  rw [← raw_preserving.symm.map_eq,lintegral_map h raw.symm.measurable,
    rawLaw,lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro v
  have hm' : Measurable (fun a : Vel × Direction => F (raw.symm (v,a))) :=
    hm.comp (measurable_const.prodMk measurable_id)
  exact lintegral_prod _ hm'.aemeasurable

theorem collision_congr {f g : Density} (h : f =ᵐ[volume] g) :
    ∀ᵐ z ∂collisionLaw, incoming f z = incoming g z ∧ outgoing f z = outgoing g z := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have hi : ∀ᵐ z ∂collisionLaw, incoming f z = incoming g z := by
    have hp : ∀ᵐ v : Pair, f v.1 * f v.2 = g v.1 * g v.2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
        Measure.quasiMeasurePreserving_snd.ae h] with v hv hw
      rw [hv,hw]
    exact Measure.quasiMeasurePreserving_fst.ae (coordinate_volume.quasiMeasurePreserving.ae hp)
  exact hi.and (reverse_preserving.quasiMeasurePreserving.ae hi)

theorem raw_congr {f g : Density} (h : f =ᵐ[volume] g) :
    ∀ᵐ v : Vel, ∀ᵐ w : Vel, ∀ᵐ σ ∂sphereLaw, f v * f w = g v * g w ∧
      f (Matter.left v w σ) * f (Matter.right v w σ) =
      g (Matter.left v w σ) * g (Matter.right v w σ) := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  let : SFinite partners := by unfold partners; infer_instance
  have hh := raw_preserving.symm.quasiMeasurePreserving.ae (collision_congr h)
  unfold rawLaw at hh
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with v hv
  unfold partners at hv
  filter_upwards [Measure.ae_ae_of_ae_prod hv] with w hw
  filter_upwards [hw] with σ hσ
  simpa only [raw_incoming,raw_outgoing] using hσ

end Radial

end Kinetic
end
