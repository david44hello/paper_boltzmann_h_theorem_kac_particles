module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.CollisionBudget

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def smallCollision (γ : ℝ) (b : ℝ → ℝ) (f : Path) (p : ℝ × Collision) :=
  if ‖p.2.1.2‖ ≤ 1 then
    naturalFlux (power γ b) f p.1 p.2 * (impact p.2 * ‖p.2.1.2‖^2) else 0

theorem smallCollision_bound {γ : ℝ} (hγ : -4 ≤ γ) {b : ℝ → ℝ} {f : Path}
    (p : ℝ × Collision) (hp : Admissible (f p.1)) (hk : 0 < ‖p.2.1.2‖)
    (h : heat (power γ b) f p.1 p.2 < ⊤) :
    smallCollision γ b f p ^ 2 ≤ pairedBudget b f p * (heat (power γ b) f p.1 p.2).toReal := by
  have hx : 0 ≤ incoming (f p.1) p.2 := mul_nonneg (hp.2.1 _) (hp.2.1 _)
  have hy : 0 ≤ outgoing (f p.1) p.2 := mul_nonneg (hp.2.1 _) (hp.2.1 _)
  have hb : 0 ≤ rateAt (power γ b) p.2 :=
    mul_nonneg (Real.rpow_nonneg hk.le _) (le_max_left _ _)
  have hd := flux_sq_control hb hx hy h
  rw [pairedBudget_eq,smallCollision]
  split_ifs with hz
  · have hn := small_power_bound hk hz hγ
    have h₁ : (naturalFlux (power γ b) f p.1 p.2)^2 ≤ rateAt (power γ b) p.2 *
        (incoming (f p.1) p.2 + outgoing (f p.1) p.2) *
        (heat (power γ b) f p.1 p.2).toReal :=
      le_trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 2)) hd
    rw [mul_pow,mul_pow]
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
    have h₂ := hn.trans (le_add_of_nonneg_right (sq_nonneg ‖p.2.1.2‖))
    have hh := mul_le_mul_of_nonneg_right h₂ (mul_nonneg (impactCost_nonneg b p.2)
      (mul_nonneg (add_nonneg hx hy) (show 0 ≤ (heat (power γ b) f p.1 p.2).toReal from ENNReal.toReal_nonneg)))
    simp only [rateAt,power,impactCost,impact] at hh ⊢
    convert hh using 1 <;> ring
  · rw [zero_pow two_ne_zero]
    exact mul_nonneg (mul_nonneg (impactCost_nonneg _ _)
      (mul_nonneg (by positivity) (add_nonneg hx hy))) ENNReal.toReal_nonneg

theorem smallCollision_integrable {γ T s t : ℝ} {b : ℝ → ℝ} {f : Path}
    (hγ : -4 ≤ γ) (hb : Measurable b) (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ)
    (hfin : angularMoment b 2 < ⊤) (hf : HSolB (power γ b) f T) (hs : 0 ≤ s) (ht : t ≤ T) :
    Integrable (smallCollision γ b f) ((volume.restrict (Ioc s t)).prod collisionLaw) := by
  let := collision_sigma_finite
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  let μ := (volume.restrict (Ioc s t)).prod collisionLaw
  obtain ⟨hr,hx,hy⟩ := joint_inputs (γ := γ) hb hf.1.2.1
  have hm : Measurable (fun p : ℝ × Collision => heat (power γ b) f p.1 p.2) :=
    measurable_diss hr hx hy
  have hD := timed_heat_finite hb hf hs ht
  have hi := integrable_toReal_of_lintegral_ne_top (μ := μ) hm.aemeasurable hD.ne
  have hc : Measurable (smallCollision γ b f) := by
    have hk : Measurable (fun p : ℝ × Collision => ‖p.2.1.2‖) := by fun_prop
    exact Measurable.ite (measurableSet_le hk measurable_const)
      ((natural_measurable hb hf.1.2.1).mul
        ((impact_meas.comp measurable_snd).mul (hk.pow_const (2:ℕ)))) measurable_const
  have ha : ∀ᵐ p ∂μ, Admissible (f p.1) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with p h
    exact hf.1.2.2.1 _ ⟨hs.trans h.1.le,h.2.trans ht⟩
  have hk : ∀ᵐ z ∂collisionLaw, 0 < ‖z.1.2‖ :=
    Measure.quasiMeasurePreserving_fst.ae pair_norm_pos
  refine (weak_change_integrable (pairedBudget_integrable hb hp hfin hf.1 hs ht) hi ?_
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg) hc.aestronglyMeasurable ?_).1
  · filter_upwards [ha] with p h
    rw [pairedBudget_eq]
    exact mul_nonneg (impactCost_nonneg _ _)
      (mul_nonneg (by positivity) (add_nonneg (mul_nonneg (h.2.1 _) (h.2.1 _))
        (mul_nonneg (h.2.1 _) (h.2.1 _))))
  · filter_upwards [ha,Measure.quasiMeasurePreserving_snd.ae hk,ae_lt_top hm hD.ne] with p h h' hd
    exact smallCollision_bound hγ p h h' hd

end Kinetic
end
