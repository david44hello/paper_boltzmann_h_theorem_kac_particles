module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Frame
public import Kinetic.SphereIsometry
public import Kinetic.SphereNormalized
public import Kinetic.SpinOrbit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


attribute [local instance] frame_topological

theorem continuous_inverse_frame : Continuous (fun z : Frame × Vel => frameAction z.1⁻¹ z.2) :=
  continuous_frame.comp (continuous_fst.inv.prodMk continuous_snd)

theorem frame_change (a g : Frame) (x : Vel) :
    frameAction (a*g)⁻¹ (frameAction a x) = frameAction g⁻¹ x := by
  rw [mul_inv_rev,frame_mul,frame_inv]

theorem inverse_frame_avg {x y : Vel} (hxy : ‖x‖ = ‖y‖) (G : Vel → ℝ≥0∞) :
    (∫⁻ g : Frame, G (frameAction g⁻¹ x) ∂normalizedHaar Frame) =
      ∫⁻ g : Frame, G (frameAction g⁻¹ y) ∂normalizedHaar Frame := by
  obtain ⟨S,hS⟩ := unit_transitive hxy
  obtain ⟨a,rfl⟩ := frame_surj S
  rw [← hS,← normalizedHaar_mul Frame (fun g => G (frameAction g⁻¹ (frameAction a x))) a]
  exact lintegral_congr (fun g => by rw [frame_change])

theorem inverse_frame_sphere {e : Vel} (he : ‖e‖ = 1) {G : Vel → ℝ≥0∞}
    (hG : Measurable G) :
    (∫⁻ g : Frame, G (frameAction g⁻¹ e) ∂normalizedHaar Frame) =
      ∫⁻ σ : Direction, G σ.val ∂sphereLaw := by
  letI : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have hj : Measurable (fun z : Direction × Frame => G (frameAction z.2⁻¹ z.1.val)) :=
    hG.comp (continuous_inverse_frame.comp
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))).measurable
  calc
    _ = ∫⁻ σ : Direction, ∫⁻ g : Frame, G (frameAction g⁻¹ σ.val)
          ∂normalizedHaar Frame ∂sphereLaw := by
      refine Eq.trans ?_ (lintegral_congr (fun σ : Direction => inverse_frame_avg
        (he.trans (mem_sphere_zero_iff_norm.mp σ.property).symm) G))
      simp
    _ = ∫⁻ g : Frame, ∫⁻ σ : Direction, G (frameAction g⁻¹ σ.val)
          ∂sphereLaw ∂normalizedHaar Frame := lintegral_lintegral_swap hj.aemeasurable
    _ = _ := by simp_rw [sphere_isometry _ hG]; simp

def fixingAvg (e : Vel) (G : Vel → ℝ≥0∞) (x : Vel) :=
  ∫⁻ g : fixing e, G (frameAction g.val⁻¹ x) ∂normalizedHaar (fixing e)

theorem fixingAvg_measurable (e : Vel) {G : Vel → ℝ≥0∞} (hG : Measurable G) :
    Measurable (fixingAvg e G) := by
  have h : Measurable (fun z : Vel × fixing e => G (frameAction z.2.val⁻¹ z.1)) :=
    hG.comp (continuous_inverse_frame.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)).measurable
  exact h.lintegral_prod_right'

theorem fixingAvg_eq {e x y : Vel} (hn : ‖x‖ = ‖y‖) (hi : inner ℝ e x = inner ℝ e y)
    (G : Vel → ℝ≥0∞) : fixingAvg e G x = fixingAvg e G y := by
  obtain ⟨S,hS,hx⟩ := same_projection_isometry hn hi
  obtain ⟨a,rfl⟩ := frame_surj S
  let b : fixing e := ⟨a,hS⟩
  unfold fixingAvg
  rw [← hx, ← normalizedHaar_mul (fixing e)
    (fun g => G (frameAction g.val⁻¹ (frameAction a x))) b]
  exact lintegral_congr (fun g => congrArg G (frame_change a g.val x).symm)

end Kinetic
end
