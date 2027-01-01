module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauKernel
public import Kinetic.ActionApproximation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def quadraticWeight (z : Pair) := 1 + ‖z.2‖^2

def dampedGradient (G : Pair → ℝ) (z : Pair) := G z / quadraticWeight z

theorem weighted_gradient_integrable {a : ℝ} (ha : 0 < a) (hu : a ≤ 4)
    {F G : Pair → ℝ} (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z)
    (hg : Measurable G) (hfin : scalarAction (-a) F G < ⊤) :
    Integrable (dampedGradient G) := by
  obtain ⟨hi,he⟩ := scalar_energy_real hm hp hg hfin
  have hh : Measurable (dampedGradient G) := hg.div
    (show Measurable quadraticWeight by unfold quadraticWeight; fun_prop)
  refine (weak_change_integrable hf hi (ae_of_all _ hp)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg) hh.aestronglyMeasurable ?_).1
  filter_upwards [he,pair_norm_pos] with z hz hk
  have hq : ‖z.2‖ ^ a ≤ (quadraticWeight z)^2 := by
    rcases le_total ‖z.2‖ 1 with h|h
    · refine (Real.rpow_le_one hk.le h ha.le).trans ?_
      unfold quadraticWeight
      nlinarith [sq_nonneg ‖z.2‖,sq_nonneg (‖z.2‖^2)]
    · refine (Real.rpow_le_rpow_of_exponent_le h hu).trans ?_
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      unfold quadraticWeight
      nlinarith [sq_nonneg ‖z.2‖]
  rw [dampedGradient,div_pow,← hz,radialPower,Real.rpow_neg hk.le,mul_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (Real.rpow_pos_of_pos hk a) hq

theorem radial_moment_small {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (x : Vel) :
    gRel δ x * (‖x‖ + ‖x‖^2) ≤ 128 * δ * gRel (2*δ) x := by
  let u := ‖x‖ / δ
  have h : ‖x‖ = δ*u := (mul_div_cancel₀ ‖x‖ hd.ne').symm
  have hb : ‖x‖ + ‖x‖^2 ≤ 16 * δ * Real.exp ((3:ℝ)/16*u^2) := by
    have hq : u + δ*u^2 ≤ 16*((3:ℝ)/16*u^2+1) := by
      nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg u),sq_nonneg (u-1)]
    rw [h]
    calc
      _ = δ * (u + δ*u^2) := by ring
      _ ≤ δ * (16*((3:ℝ)/16*u^2+1)) := mul_le_mul_of_nonneg_left hq hd.le
      _ ≤ _ := by rw [← mul_assoc,mul_comm δ]; gcongr; exact Real.add_one_le_exp _
  refine (mul_le_mul_of_nonneg_left hb (rel_bound hd x).1.le).trans_eq ?_
  rw [relative_doubling hd,neg_div,neg_mul,Real.exp_neg]
  change 8 * (Real.exp ((3:ℝ) / 16 * u ^ 2))⁻¹ * _ * _ = _
  field_simp
  ring

theorem weight_difference {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (x z : Pair) :
    smoothWeight δ x.1 x.2 z * |quadraticWeight z - quadraticWeight x| ≤
      (128 * (1 + 2*‖x.2‖)) * δ * scaledPair δ 2 (x-z) := by
  have he : |quadraticWeight z - quadraticWeight x| ≤
      (‖x.2-z.2‖ + ‖x.2-z.2‖^2) * (1 + 2*‖x.2‖) := by
    rw [quadraticWeight,quadraticWeight,add_sub_add_left_eq_sub,sq_sub_sq,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖z.2‖+‖x.2‖),mul_comm]
    have hb := abs_norm_sub_norm_le z.2 x.2
    rw [norm_sub_rev] at hb
    refine (mul_le_mul hb (add_le_add (norm_le_norm_add_norm_sub x.2 z.2) (le_refl ‖x.2‖))
      (by positivity) (norm_nonneg _)).trans ?_
    nlinarith [mul_nonneg (sq_nonneg ‖x.2-z.2‖) (norm_nonneg x.2),norm_nonneg (x.2-z.2)]
  refine (mul_le_mul_of_nonneg_left he (smoothWeight_pos hd _ _ _).le).trans ?_
  have hv := mul_le_mul_of_nonneg_left (radial_moment_small hd hu (x.2-z.2))
    (mul_nonneg (center_bound hd (x.1-z.1)).1.le (by positivity : 0 ≤ 1+2*‖x.2‖))
  simp only [smoothWeight,scaledPair,Prod.fst_sub,Prod.snd_sub]
  convert hv using 1 <;> ring

end Kinetic
end
