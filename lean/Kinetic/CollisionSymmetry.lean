module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.AxialCancellation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def axialFlip (z : Collision) : Collision := (z.1, dirMap (axialTurn z.1.2) z.2)

theorem axialFlip_preserving : MeasurePreserving axialFlip collisionLaw collisionLaw := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have hm : Measurable (fun z : Collision => dirMap (axialTurn z.1.2) z.2) := by
    have h : Measurable (fun z : Collision => axialTurn z.1.2 z.2.val) := by
      simp only [axialTurn,Submodule.reflection_singleton_apply,RCLike.ofReal_real_eq_id,
        id_eq,two_smul ℕ]
      fun_prop
    exact h.subtype_mk
  exact (MeasurePreserving.id (volume : Measure Pair)).skew_product
    (g := fun p σ => dirMap (axialTurn p.2) σ) hm
    (ae_of_all _ fun p => (direction_preserving (axialTurn p.2)).map_eq)

def directTermB (γ : ℝ) (b : ℝ → ℝ) (f : Path) (φ : Density) (p : ℝ × Collision) :=
  naturalFlux (power γ b) f p.1 p.2 * jump φ p.2

def incomingTerm (γ : ℝ) (b : ℝ → ℝ) (f : Path) (φ : Density) (p : ℝ × Collision) :=
  rateAt (power γ b) p.2 * incoming (f p.1) p.2 * jump φ p.2

def axialTerm (γ : ℝ) (b : ℝ → ℝ) (f : Path) (φ : Density) (p : ℝ × Collision) :=
  rateAt (power γ b) p.2 * incoming (f p.1) p.2 * axialJump φ p.2

def largeSet (r : ℝ) := {p : ℝ × Collision | 1 < ‖p.2.1.2‖ ∧ r ≤ impact p.2}

theorem measurable_largeSet (r : ℝ) : MeasurableSet (largeSet r) :=
  (measurableSet_lt measurable_const (measurable_snd.comp
    (measurable_fst.comp measurable_snd)).norm).inter
    (measurableSet_le measurable_const (impact_meas.comp measurable_snd))

theorem incomingTerm_measurable {b : ℝ → ℝ} (hb : Measurable b)
    {f : Path} (hf : Measurable (Function.uncurry f))
    (γ : ℝ) {φ : Density} (h : IsTest φ) : Measurable (incomingTerm γ b f φ) := by
  obtain ⟨hr,hx,_⟩ := joint_inputs (γ := γ) hb hf
  have hj : Measurable (jump φ) := by
    unfold Density at φ
    have hm := h.1.continuous.measurable
    unfold jump pairTest
    exact ((hm.comp (by fun_prop)).add (hm.comp (by fun_prop))).sub
      ((hm.comp (by fun_prop)).add (hm.comp (by fun_prop)))
  exact (hr.mul hx).mul (hj.comp measurable_snd)

theorem incomingTerm_pair (γ : ℝ) (b : ℝ → ℝ) (f : Path) (φ : Density) (r : ℝ)
    (p : ℝ × Collision) :
    let J := (largeSet r).indicator (incomingTerm γ b f φ)
    (largeSet r).indicator (directTermB γ b f φ) p = J p + J (p.1,reverseCollision p.2) ∧
    (largeSet r).indicator (axialTerm γ b f φ) p = J p + J (p.1,axialFlip p.2) := by
  have er (z : Collision) : rateAt (power γ b) z = ‖z.1.2‖^γ * max 0 (b (impact z)) := rfl
  have e₁ (z) : ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ := norm_direction_scaled _ _
  have e₂ (z) : impact (axialFlip z) = impact z := axialTurn_angle _ _
  have e₃ (z) : ‖(axialFlip z).1.2‖ = ‖z.1.2‖ := rfl
  have e₄ (z) : incoming (f p.1) (reverseCollision z) = outgoing (f p.1) z := rfl
  have e₅ (z) : incoming (f p.1) (axialFlip z) = incoming (f p.1) z := rfl
  have e₆ (z) : axialJump φ z = jump φ z + jump φ (axialFlip z) := rfl
  simp only [incomingTerm,directTermB,naturalFlux,axialTerm,er,e₆,largeSet,indicator,
    mem_ofPred_eq,e₁,e₂,e₃,e₄,e₅,reverse_angle,reverse_jump]
  split_ifs <;> constructor <;> ring

theorem timed_symmetry {μ : Measure ℝ} [SFinite μ] {S : Collision → Collision}
    (hs : MeasurePreserving S collisionLaw collisionLaw) {F : ℝ × Collision → ℝ}
    (hm : Measurable F) (hi : Integrable F (μ.prod collisionLaw)) :
    Integrable (fun p => F (p.1,S p.2)) (μ.prod collisionLaw) ∧
    (∫ p, F (p.1,S p.2) ∂μ.prod collisionLaw) = ∫ p, F p ∂μ.prod collisionLaw := by
  let := collision_sigma_finite
  have hp := (MeasurePreserving.id μ).prod hs
  refine ⟨hp.integrable_comp_of_integrable hi,?_⟩
  exact (integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
    (by rw [hp.map_eq])

end Kinetic
end
