module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailCombine
public import Kinetic.GrazeRate
public import Kinetic.GrazeCut
public import Kinetic.MetricAngularBound
public import Kinetic.WeakBoltzmann

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Tail

open Weak Graze

/-- The distance of an angle to the two ends. -/
def bow (θ : ℝ) : ℝ := min θ (Real.pi - θ)

/-- The second moment for collisions in which the particles are not distinguished. -/
def bowMoment (b : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (b θ * bow θ ^ 2 * Real.sin θ / 2)

/-- Nonnegative angular weights with a finite moment, not zero. -/
structure Good (b : ℝ → ℝ) : Prop where
  meas : Measurable b
  nn : ∀ θ, 0 ≤ b θ
  fin : bowMoment b < ⊤
  pos : 0 < angularMoment b 2

theorem bow_meas : Measurable bow := measurable_id.min (measurable_const.sub measurable_id)

theorem effective_eq {b : ℝ → ℝ} (h0 : ∀ θ, 0 ≤ b θ) (z : Collision) :
    Transport.effective b z = b (impact z) * bow (impact z) ^ 2 := by
  rw [Transport.effective,max_eq_right (h0 _)]
  rfl

theorem effective_sphere {b : ℝ → ℝ} (hb : Measurable b) (h0 : ∀ θ, 0 ≤ b θ) {k : Vel} (hk : k ≠ 0) :
    (∫⁻ σ, ENNReal.ofReal (b (angle k σ) * bow (angle k σ) ^ 2) ∂sphereLaw) = bowMoment b :=
  sphere_angle (g := fun θ => b θ * bow θ ^ 2) (hb.mul (bow_meas.pow_const 2))
    (fun θ => mul_nonneg (h0 θ) (sq_nonneg _)) hk

/-- Admitted kernels are good after the negative part is removed. -/
theorem good_of_angular {b : ℝ → ℝ} (hb : Angular b) (hp : 0 < angularMoment b 2) :
    Good (fun θ => max 0 (b θ)) := by
  have hm : Measurable (fun θ => max 0 (b θ)) := measurable_const.max hb.1
  have h0 (θ : ℝ) : 0 ≤ max 0 (b θ) := le_max_left _ _
  refine ⟨hm,h0,?_,?_⟩
  · obtain ⟨C,_,hc⟩ := Transport.effective_integrals hb
    obtain ⟨k,hk⟩ := exists_ne (0:Vel)
    rw [← effective_sphere hm h0 hk]
    have := (hc ((0:Vel),k)).1.2
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun σ => Transport.effective_nn _ _)] at this
    exact this
  · refine hp.trans_le ?_
    unfold angularMoment
    refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ Real.sin θ := (Real.sin_pos_of_mem_Ioo hθ).le
    have h₂ : 0 ≤ θ ^ (2:ℝ) := Real.rpow_nonneg hθ.1.le _
    have := le_max_right 0 (b θ)
    gcongr

theorem power_max (γ : ℝ) (b : ℝ → ℝ) : power γ (fun θ => max 0 (b θ)) = power γ b := by
  funext k σ
  simp [power]

variable {b : ℝ → ℝ} {γ : ℝ} {u : Density}

/-- Cut away the angles near the two ends. -/
def trim (η : ℝ) (b : ℝ → ℝ) (θ : ℝ) : ℝ := if η < bow θ then b θ else 0
def ends (η : ℝ) (b : ℝ → ℝ) (θ : ℝ) : ℝ := if η < bow θ then 0 else b θ

theorem trim_meas (hb : Measurable b) (η : ℝ) : Measurable (trim η b) :=
  Measurable.ite (measurableSet_lt measurable_const bow_meas) hb measurable_const
theorem ends_meas (hb : Measurable b) (η : ℝ) : Measurable (ends η b) :=
  Measurable.ite (measurableSet_lt measurable_const bow_meas) measurable_const hb
theorem trim_nn (h0 : ∀ θ, 0 ≤ b θ) (η θ : ℝ) : 0 ≤ trim η b θ := by
  unfold trim; split_ifs <;> simp [h0]
theorem ends_nn (h0 : ∀ θ, 0 ≤ b θ) (η θ : ℝ) : 0 ≤ ends η b θ := by
  unfold ends; split_ifs <;> simp [h0]
theorem trim_le (h0 : ∀ θ, 0 ≤ b θ) (η θ : ℝ) : trim η b θ ≤ b θ := by
  unfold trim; split_ifs <;> simp [h0]

theorem trim_rate (h : Good b) {η : ℝ} (hη : 0 < η) : Rate (trim η b) := by
  refine ⟨trim_meas h.meas η,trim_nn h.nn η,?_⟩
  have hc : ∀ θ ∈ Ioo (0:ℝ) Real.pi, ENNReal.ofReal (trim η b θ * Real.sin θ / 2) ≤
      ENNReal.ofReal ((η^2)⁻¹) * ENNReal.ofReal (b θ * bow θ ^ 2 * Real.sin θ / 2) := by
    intro θ hθ
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsin : 0 ≤ Real.sin θ := (Real.sin_pos_of_mem_Ioo hθ).le
    have hb := h.nn θ
    unfold trim
    split_ifs with hh
    · have : η^2 ≤ bow θ ^ 2 := pow_le_pow_left₀ hη.le hh.le 2
      rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
      calc b θ * Real.sin θ / 2 * η^2 ≤ b θ * Real.sin θ / 2 * bow θ ^ 2 :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    · have : 0 ≤ (η^2)⁻¹ * (b θ * bow θ ^ 2 * Real.sin θ / 2) := by positivity
      simpa using this
  refine (setLIntegral_mono' measurableSet_Ioo hc).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.fin

theorem ends_small (h : Good b) : Tendsto (fun n : ℕ => bowMoment (ends (1/((n:ℝ)+1)) b)) atTop (𝓝 0) := by
  unfold bowMoment
  have hbm : Measurable (fun θ => ENNReal.ofReal (b θ * bow θ ^ 2 * Real.sin θ / 2)) :=
    (((h.meas.mul (bow_meas.pow_const 2)).mul Real.measurable_sin).div_const 2).ennreal_ofReal
  have := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (Ioo (0:ℝ) Real.pi))
    (F := fun (n : ℕ) θ => ENNReal.ofReal (ends (1/((n:ℝ)+1)) b θ * bow θ ^ 2 * Real.sin θ / 2))
    (f := fun _ => 0) (fun θ => ENNReal.ofReal (b θ * bow θ ^ 2 * Real.sin θ / 2))
    (fun n => ((((ends_meas h.meas _).mul (bow_meas.pow_const 2)).mul
      Real.measurable_sin).div_const 2).ennreal_ofReal)
    (fun n => by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      refine ENNReal.ofReal_le_ofReal ?_
      have hsin : 0 ≤ Real.sin θ := (Real.sin_pos_of_mem_Ioo hθ).le
      have : ends (1/((n:ℝ)+1)) b θ ≤ b θ := by unfold ends; split_ifs <;> simp [h.nn]
      gcongr) h.fin.ne (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      refine tendsto_const_nhds.congr' ?_
      have hpos : 0 < bow θ := lt_min hθ.1 (sub_pos.mpr hθ.2)
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hpos)] with n hn
      have e : ends (1/((n:ℝ)+1)) b θ = 0 := if_pos hn
      rw [e]
      simp)
  simpa using this

/-- The exchanged part as a function of the angle. -/
def part (θ : ℝ) : ℝ := min ((1 - Real.cos θ)/2) (1 - (1 - Real.cos θ)/2)

theorem part_meas : Measurable part := by unfold part; fun_prop

theorem part_nn (θ : ℝ) : 0 ≤ part θ := by
  refine le_min ?_ ?_ <;> linarith [Real.cos_le_one θ,Real.neg_one_le_cos θ]

theorem part_le (θ : ℝ) : part θ ≤ bow θ ^ 2 := by
  unfold bow part
  rcases le_total θ (Real.pi - θ) with h|h
  · rw [min_eq_left h]
    refine (min_le_left _ _).trans ?_
    linarith [drop_sq θ,sq_nonneg θ]
  · rw [min_eq_right h]
    refine (min_le_right _ _).trans ?_
    have := drop_sq (Real.pi - θ)
    rw [Real.cos_pi_sub] at this
    linarith [sq_nonneg (Real.pi - θ)]

theorem part_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < part θ := by
  have h₁ : Real.cos θ < 1 := by
    have := Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ (Ioo_subset_Icc_self hθ) hθ.1
    rwa [Real.cos_zero] at this
  have h₂ : -1 < Real.cos θ := by
    have := Real.strictAntiOn_cos (Ioo_subset_Icc_self hθ) ⟨Real.pi_pos.le,le_rfl⟩ hθ.2
    rwa [Real.cos_pi] at this
  refine lt_min ?_ ?_ <;> linarith

theorem mini_part (k : Vel) (σ : Direction) : mini k σ = part (angle k σ) := rfl

/-- The rate of the exchange of energy. -/
def exchange (b : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (b θ * part θ * Real.sin θ / 2)

theorem exchange_pos (h : Good b) : 0 < exchange b := by
  by_contra hn
  have h0 : exchange b = 0 := le_antisymm (not_lt.mp hn) zero_le
  have hm : Measurable (fun θ => ENNReal.ofReal (b θ * part θ * Real.sin θ / 2)) :=
    (((h.meas.mul part_meas).mul Real.measurable_sin).div_const 2).ennreal_ofReal
  rw [exchange,lintegral_eq_zero_iff hm] at h0
  refine h.pos.ne' ?_
  unfold angularMoment
  rw [lintegral_eq_zero_iff (by
    have := h.meas
    exact (((h.meas.mul (by fun_prop)).mul Real.measurable_sin).div_const 2).ennreal_ofReal)]
  filter_upwards [h0,ae_restrict_mem measurableSet_Ioo] with θ h₁ hθ
  simp only [Pi.zero_apply,ENNReal.ofReal_eq_zero] at h₁ ⊢
  have hsin := Real.sin_pos_of_mem_Ioo hθ
  have hp := part_pos hθ
  have hb : b θ ≤ 0 := by
    by_contra hb
    have : 0 < b θ * part θ * Real.sin θ / 2 := by
      have := not_le.mp hb
      positivity
    linarith
  have : b θ = 0 := le_antisymm hb (h.nn θ)
  rw [this]
  simp

theorem exchange_le (h : Good b) : exchange b ≤ bowMoment b := by
  refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ENNReal.ofReal_le_ofReal ?_
  have hsin : 0 ≤ Real.sin θ := (Real.sin_pos_of_mem_Ioo hθ).le
  have := h.nn θ
  have := part_le θ
  gcongr

theorem exchange_trim (h : Good b) : Tendsto (fun n : ℕ => exchange (trim (1/((n:ℝ)+1)) b)) atTop
    (𝓝 (exchange b)) := by
  unfold exchange
  refine tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (Ioo (0:ℝ) Real.pi))
    (fun θ => ENNReal.ofReal (b θ * part θ * Real.sin θ / 2))
    (fun n => ((((trim_meas h.meas _).mul part_meas).mul Real.measurable_sin).div_const 2).ennreal_ofReal)
    (fun n => ?_) ((exchange_le h).trans_lt h.fin).ne ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    refine ENNReal.ofReal_le_ofReal ?_
    have hsin : 0 ≤ Real.sin θ := (Real.sin_pos_of_mem_Ioo hθ).le
    have := trim_le h.nn (1/((n:ℝ)+1)) θ
    have := part_nn θ
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    refine tendsto_const_nhds.congr' ?_
    have hpos : 0 < bow θ := lt_min hθ.1 (sub_pos.mpr hθ.2)
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hpos)] with n hn
    have e : trim (1/((n:ℝ)+1)) b θ = b θ := if_pos hn
    rw [e]

/-- The weight of a function of the pair that does not change in a collision, with undistinguished
particles. -/
theorem bow_weight (hb : Measurable b) (h0 : ∀ θ, 0 ≤ b θ) {q : Pair → ℝ} (hq : Measurable q)
    (hq0 : ∀ z, 0 ≤ q z) (hqr : ∀ c k l : Vel, ‖l‖ = ‖k‖ → q (c,l) = q (c,k)) (hu : Admissible u)
    (hi : Integrable fun p : Pair => q p * binaryDensity u p) :
    (∫⁻ z, ENNReal.ofReal (b (impact z) * bow (impact z) ^ 2 * q z.1 * (incoming u z + outgoing u z))
      ∂collisionLaw) = 2 * (bowMoment b * ENNReal.ofReal (∫ p : Pair, q p * binaryDensity u p)) := by
  let := sphere_prob
  let g (z : Collision) := b (impact z) * bow (impact z) ^ 2 * q z.1 * incoming u z
  have hgm : Measurable g := (((hb.comp impact_meas).mul ((bow_meas.comp impact_meas).pow_const 2)).mul
    (hq.comp measurable_fst)).mul (incoming_meas hu.1)
  have hg0 (z) : 0 ≤ g z :=
    mul_nonneg (mul_nonneg (mul_nonneg (h0 _) (sq_nonneg _)) (hq0 _)) (incoming_nn hu z)
  have hrev (z) : g (reverseCollision z) =
      b (impact z) * bow (impact z) ^ 2 * q z.1 * outgoing u z := by
    have h₁ : q (reverseCollision z).1 = q z.1 := hqr z.1.1 z.1.2 _ (norm_direction_scaled _ _)
    simp only [g,h₁,reverse_angle]
    rfl
  have he (z) : ENNReal.ofReal (b (impact z) * bow (impact z) ^ 2 * q z.1 * (incoming u z + outgoing u z)) =
      ENNReal.ofReal (g z) + ENNReal.ofReal (g (reverseCollision z)) := by
    rw [← ENNReal.ofReal_add (hg0 _) (hg0 _),hrev]
    congr 1
    simp only [g]
    ring
  simp_rw [he]
  rw [lintegral_add_left hgm.ennreal_ofReal,
    reverse_lintegral (F := fun z => ENNReal.ofReal (g z)) hgm.ennreal_ofReal,← two_mul]
  have hqF (p : Pair) : 0 ≤ q p * binaryDensity u p := mul_nonneg (hq0 p) (binary_nn hu p)
  have hslice : ∀ᵐ p : Pair, (∫⁻ σ, ENNReal.ofReal (g (p,σ)) ∂sphereLaw) =
      ENNReal.ofReal (q p * binaryDensity u p) * bowMoment b := by
    filter_upwards [pair_norm_pos] with p hp
    rw [← effective_sphere hb h0 (norm_pos_iff.mp hp),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun σ => ?_
    rw [← ENNReal.ofReal_mul (hqF p)]
    congr 1
    change b (angle p.2 σ) * bow (angle p.2 σ) ^ 2 * q p * binaryDensity u p = _
    ring
  rw [collisionLaw,lintegral_prod _ hgm.ennreal_ofReal.aemeasurable,lintegral_congr_ae hslice,
    lintegral_mul_const (f := fun p : Pair => ENNReal.ofReal (q p * binaryDensity u p)) (bowMoment b)
      (hq.mul (binary_measurable hu.1)).ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hqF),mul_comm (bowMoment b)]

end Tail

end Kinetic
end
