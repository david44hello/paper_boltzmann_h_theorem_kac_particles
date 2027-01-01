module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


open TopologicalSpace

abbrev Frame : Type := ↥(unitary (Vel →L[ℝ] Vel))

local instance frameStar : ContinuousStar (Vel →L[ℝ] Vel) :=
  ⟨(ContinuousLinearMap.adjoint : (Vel →L[ℝ] Vel) ≃ₗᵢ⋆[ℝ] (Vel →L[ℝ] Vel)).continuous⟩

theorem frame_topological : IsTopologicalGroup Frame := by infer_instance
attribute [local instance] frame_topological

def frameAction (g : Frame) : Vel ≃ₗᵢ[ℝ] Vel := Unitary.linearIsometryEquiv g

theorem frame_mul (g h : Frame) (v : Vel) :
    frameAction (g*h) v = frameAction g (frameAction h v) := rfl

theorem frame_one (v : Vel) : frameAction 1 v = v := rfl

theorem frame_inv (g : Frame) (v : Vel) :
    frameAction g⁻¹ (frameAction g v) = v := by
  rw [← frame_mul, inv_mul_cancel, frame_one]

theorem frame_surj (R : Vel ≃ₗᵢ[ℝ] Vel) : ∃ g : Frame, frameAction g = R :=
  Unitary.linearIsometryEquiv.surjective R

theorem continuous_frame : Continuous (fun z : Frame × Vel => frameAction z.1 z.2) :=
  (continuous_subtype_val.comp continuous_fst).clm_apply continuous_snd

def normalizedHaar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] : Measure G :=
  Measure.haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩ : PositiveCompacts G)

instance normalizedHaar_prob (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] : IsProbabilityMeasure (normalizedHaar G) :=
  ⟨Measure.haarMeasure_self⟩

theorem normalizedHaar_mul (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (f : G → ℝ≥0∞) (g : G) :
    (∫⁻ h, f (g*h) ∂normalizedHaar G) = ∫⁻ h, f h ∂normalizedHaar G := by
  unfold normalizedHaar
  exact lintegral_mul_left_eq_self f g

def fixing (e : Vel) : Subgroup Frame where
  carrier := {g | frameAction g e = e}
  one_mem' := frame_one e
  mul_mem' := by
    intro g h hg hh
    change frameAction (g*h) e = e
    rw [frame_mul,show frameAction h e = e from hh]
    exact hg
  inv_mem' := by
    intro g hg
    exact (congrArg (frameAction g⁻¹) (show frameAction g e = e from hg).symm).trans
      (frame_inv g e)

instance fixing_compact (e : Vel) : CompactSpace (fixing e) := by
  have hc : Continuous (fun g : Frame => frameAction g e) :=
    continuous_frame.comp (continuous_id.prodMk continuous_const)
  exact isCompact_iff_compactSpace.mp (isClosed_eq hc continuous_const).isCompact

theorem fixing_apply {e : Vel} (g : fixing e) : frameAction g.val e = e := g.property

end Kinetic
end
