module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.ImpactCost
public import Kinetic.DissipationBarrier
public import Kinetic.Sharp

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def pairedBudget (b : ℝ → ℝ) (f : Path) (p : ℝ × Collision) :=
  collisionBudget b f p + collisionBudget b f (p.1,reverseCollision p.2)

theorem pairedBudget_integrable {b : ℝ → ℝ} (hb : Measurable b)
    (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) (hfin : angularMoment b 2 < ⊤)
    {T s t : ℝ} {f : Path} (hf : EnergyBound f T) (hs : 0 ≤ s) (ht : t ≤ T) :
    Integrable (pairedBudget b f) ((volume.restrict (Ioc s t)).prod collisionLaw) := by
  let := collision_sigma_finite
  have hi := collisionBudget_integrable hb hp hfin hf hs ht
  have hm := (MeasurePreserving.id (volume.restrict (Ioc s t))).prod reverse_preserving
  exact hi.add (hm.integrable_comp_of_integrable hi)

theorem pairedBudget_eq (b : ℝ → ℝ) (f : Path) (p : ℝ × Collision) :
    pairedBudget b f p = impactCost b p.2 * ((1 + ‖p.2.1.2‖^2) *
      (incoming (f p.1) p.2 + outgoing (f p.1) p.2)) := by
  have he : impactCost b (reverseCollision p.2) = impactCost b p.2 := by
    simp only [impactCost,reverse_angle]
  simp only [pairedBudget,collisionBudget,he]
  simp only [pairBudget,reverseCollision,
    norm_direction_scaled,binaryDensity,incoming,outgoing,mul_add]

theorem timed_heat_finite {γ T s t : ℝ} {b : ℝ → ℝ} {f : Path}
    (hb : Measurable b) (hf : HSolB (power γ b) f T) (hs : 0 ≤ s) (ht : t ≤ T) :
    (∫⁻ p, heat (power γ b) f p.1 p.2 ∂(volume.restrict (Ioc s t)).prod collisionLaw) < ⊤ := by
  let := collision_sigma_finite
  obtain ⟨hr,hx,hy⟩ := joint_inputs (γ := γ) hb hf.1.2.1
  have hm : Measurable (fun p : ℝ × Collision => heat (power γ b) f p.1 p.2) :=
    measurable_diss hr hx hy
  have hD : total (productionB (power γ b) ∘ f) s t < ⊤ :=
    (lintegral_mono_set (Ioc_subset_Ioc hs ht)).trans_lt hf.2.2.1
  rw [lintegral_prod _ hm.aemeasurable]
  refine lt_of_eq_of_lt ?_ (ENNReal.mul_lt_top hD (by norm_num : (4:ℝ≥0∞) < ⊤))
  rw [total,← lintegral_mul_const' _ _ (by norm_num : (4:ℝ≥0∞) ≠ ⊤)]
  exact lintegral_congr fun τ => (ENNReal.div_mul_cancel (by norm_num : (4:ℝ≥0∞) ≠ 0)
    (by norm_num : (4:ℝ≥0∞) ≠ ⊤)).symm

theorem small_power_bound {x γ : ℝ} (hx : 0 < x) (h : x ≤ 1) (hg : -4 ≤ γ) :
    x^γ * (x^2)^2 ≤ 1 := by
  rw [← pow_mul,← Real.rpow_natCast,← Real.rpow_add hx]
  exact Real.rpow_le_one hx.le h (by norm_num; linarith)

end Kinetic
end
