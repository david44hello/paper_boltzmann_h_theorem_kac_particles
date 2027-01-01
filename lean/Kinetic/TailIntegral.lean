module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailScaled
public import Kinetic.WeakTail

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Tail

open Weak

/-- The level function of the energy that is removed. -/
def plateau (R : ℝ) (v : Vel) : ℝ := R^2 * sat ((‖v‖/R)^2)^4

/-- Its part at large velocities, with the collision rate. -/
def late (γ A R : ℝ) (v : Vel) : ℝ := if A ≤ ‖v‖ then ‖v‖ ^ γ * plateau R v else 0

def tailSize (γ A R : ℝ) (u : Density) : ℝ := ∫ v, late γ A R v * u v

variable {γ A R M : ℝ} {u : Density}

theorem plateau_nn (R : ℝ) (v : Vel) : 0 ≤ plateau R v :=
  mul_nonneg (sq_nonneg _) (pow_nonneg (sat_nn (sq_nonneg _)) 4)

theorem plateau_le (R : ℝ) (v : Vel) : plateau R v ≤ R^2 :=
  mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (sat_nn (sq_nonneg _)) (sat_le_one (sq_nonneg _)))

theorem plateau_meas (R : ℝ) : Measurable (plateau R) := by
  unfold plateau sat
  fun_prop

theorem late_nn (γ A R : ℝ) (v : Vel) : 0 ≤ late γ A R v := by
  unfold late
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (plateau_nn R v)
  · exact le_rfl

theorem late_le (hg : γ ≤ 0) (hA : 1 ≤ A) (R : ℝ) (v : Vel) : late γ A R v ≤ R^2 := by
  unfold late
  split_ifs with h
  · have h₁ : ‖v‖ ^ γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hA.trans h) hg
    calc ‖v‖ ^ γ * plateau R v ≤ 1 * R^2 :=
          mul_le_mul h₁ (plateau_le R v) (plateau_nn R v) zero_le_one
      _ = R^2 := one_mul _
  · positivity

theorem late_meas (γ A R : ℝ) : Measurable (late γ A R) := by
  have h : Measurable (fun v : Vel => ‖v‖ ^ γ) := by fun_prop
  exact Measurable.ite (measurableSet_le measurable_const measurable_norm) (h.mul (plateau_meas R))
    measurable_const

theorem late_int (hg : γ ≤ 0) (hA : 1 ≤ A) (R : ℝ) (hu : Admissible u) :
    Integrable (fun v => late γ A R v * u v) :=
  bounded_int hu.2.2.1 (late_meas γ A R) (C := R^2) fun v => by
    rw [abs_of_nonneg (late_nn γ A R v)]
    exact late_le hg hA R v

theorem tail_nn (hu : Admissible u) : 0 ≤ tailSize γ A R u :=
  integral_nonneg fun v => mul_nonneg (late_nn γ A R v) (hu.2.1 v)

theorem moment_int (hu : Admissible u) : Integrable (fun v => (1+‖v‖^2) * u v) := by
  refine (hu.2.2.1.add hu.2.2.2).congr (ae_of_all _ fun v => ?_)
  simp only [Pi.add_apply]
  ring

theorem moment_total (hu : Admissible u) : (∫ v, (1+‖v‖^2) * u v) = mass u + energy u := by
  rw [mass,energy,← integral_add hu.2.2.1 hu.2.2.2]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  ring

/-- The slow particles carry at least one half of the mass. -/
theorem slow_mass (hu : Admissible u) {m ρ : ℝ} (hm : 0 < m) (hmu : m ≤ mass u) (hM : mass u + energy u ≤ M)
    (hρ : 0 < ρ) (hr : 2*M ≤ m*ρ^2) : m/2 ≤ ∫ v, (if ‖v‖ ≤ ρ then 1 else 0) * u v := by
  have hs : Measurable (fun v : Vel => if ‖v‖ ≤ ρ then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_const measurable_const
  have hi : Integrable (fun v => (if ‖v‖ ≤ ρ then (1:ℝ) else 0) * u v) :=
    bounded_int hu.2.2.1 hs (C := 1) fun v => by split_ifs <;> simp
  have hle : (∫ v, u v - (1/ρ^2) * (‖v‖^2 * u v)) ≤ ∫ v, (if ‖v‖ ≤ ρ then 1 else 0) * u v := by
    refine integral_mono (hu.2.2.1.sub (hu.2.2.2.const_mul _)) hi fun v => ?_
    have h0 := hu.2.1 v
    simp only
    split_ifs with h
    · have : 0 ≤ (1/ρ^2) * (‖v‖^2 * u v) := by positivity
      linarith
    · have h₁ : ρ^2 ≤ ‖v‖^2 := pow_le_pow_left₀ hρ.le (not_le.mp h).le 2
      have h₂ : 1 ≤ (1/ρ^2) * ‖v‖^2 := by
        rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
        linarith
      have := mul_le_mul_of_nonneg_right h₂ h0
      linarith
  rw [integral_sub hu.2.2.1 (hu.2.2.2.const_mul _),integral_const_mul] at hle
  have h₁ : (1/ρ^2) * energy u ≤ m/2 := by
    rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
    have : 0 ≤ mass u := hm.le.trans hmu
    linarith
  change mass u - (1/ρ^2) * energy u ≤ _ at hle
  linarith

/-- Integration of a bound for pairs that is a sum over the two orders of the particles. -/
theorem pair_upper (hg : γ ≤ 0) (hA : 1 ≤ A) (hu : Admissible u) (hM : mass u + energy u ≤ M)
    {m ρ δ ε η : ℝ} (hm : 0 < m) (hmu : m ≤ mass u) (hρ : 0 < ρ) (hr : 2*M ≤ m*ρ^2)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hη : 0 ≤ η) {Φ : Pair → ℝ}
    (hi : Integrable fun p : Pair => Φ p * binaryDensity u p)
    (h : ∀ v w : Vel, v ≠ w → Φ ((1/2:ℝ) • (v+w),v-w) ≤
      ((1+‖w‖^2) * (δ * late γ A R v + ε * (1+‖v‖^2)) - η * (late γ A R v * (if ‖w‖ ≤ ρ then 1 else 0))) +
      ((1+‖v‖^2) * (δ * late γ A R w + ε * (1+‖w‖^2)) - η * (late γ A R w * (if ‖v‖ ≤ ρ then 1 else 0)))) :
    (∫ p : Pair, Φ p * binaryDensity u p) ≤
      (2*M*δ - η*m) * tailSize γ A R u + 2*M^2*ε := by
  let U (v w : Vel) : ℝ := (1+‖w‖^2) * (δ * late γ A R v + ε * (1+‖v‖^2)) -
    η * (late γ A R v * (if ‖w‖ ≤ ρ then 1 else 0))
  have hsm : Measurable (fun v : Vel => if ‖v‖ ≤ ρ then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_const measurable_const
  let a (v : Vel) := late γ A R v * u v
  let b (v : Vel) := (1+‖v‖^2) * u v
  let s (v : Vel) := (if ‖v‖ ≤ ρ then (1:ℝ) else 0) * u v
  have ha : Integrable a := late_int hg hA R hu
  have hb : Integrable b := moment_int hu
  have hs : Integrable s := bounded_int hu.2.2.1 hsm (C := 1) fun v => by split_ifs <;> simp
  have e₁ (z : Pair) : U z.1 z.2 * (u z.1 * u z.2) =
      δ * (a z.1 * b z.2) + ε * (b z.1 * b z.2) - η * (a z.1 * s z.2) := by
    simp only [U,a,b,s]
    ring
  have i₁ : Integrable (fun z : Vel × Vel => δ * (a z.1 * b z.2) + ε * (b z.1 * b z.2) -
      η * (a z.1 * s z.2)) ((volume : Measure Vel).prod volume) :=
    (((ha.mul_prod hb).const_mul δ).add ((hb.mul_prod hb).const_mul ε)).sub ((ha.mul_prod hs).const_mul η)
  have hY : (∫ v, a v) = tailSize γ A R u := rfl
  have hB : (∫ v, b v) ≤ M := (moment_total hu).trans_le hM
  have hB0 : 0 ≤ ∫ v, b v := integral_nonneg fun v => mul_nonneg (by positivity) (hu.2.1 v)
  have hS : m/2 ≤ ∫ v, s v := slow_mass hu hm hmu hM hρ hr
  have hY0 : 0 ≤ tailSize γ A R u := tail_nn hu
  have hI : (∫ z : Vel × Vel, δ * (a z.1 * b z.2) + ε * (b z.1 * b z.2) - η * (a z.1 * s z.2)
      ∂((volume : Measure Vel).prod volume)) ≤ (M*δ - η*m/2) * tailSize γ A R u + M^2*ε := by
    have k₁ := integral_sub (((ha.mul_prod hb).const_mul δ).add ((hb.mul_prod hb).const_mul ε))
      ((ha.mul_prod hs).const_mul η)
    have k₂ := integral_add ((ha.mul_prod hb).const_mul δ) ((hb.mul_prod hb).const_mul ε)
    simp only [Pi.add_apply] at k₁
    rw [k₁,k₂,integral_const_mul,integral_const_mul,integral_const_mul,integral_prod_mul,
      integral_prod_mul,integral_prod_mul,hY]
    have t₁ : δ * (tailSize γ A R u * ∫ v, b v) ≤ δ * (tailSize γ A R u * M) := by gcongr
    have t₂ : ε * ((∫ v, b v) * ∫ v, b v) ≤ ε * (M * M) := by gcongr; exact hB0.trans hB
    have t₃ : η * (tailSize γ A R u * (m/2)) ≤ η * (tailSize γ A R u * ∫ v, s v) := by gcongr
    linarith
  have i₂ : Integrable (fun z : Vel × Vel => U z.2 z.1 * (u z.2 * u z.1))
      ((volume : Measure Vel).prod volume) := by
    have := i₁.swap
    refine this.congr (ae_of_all _ fun z => ?_)
    exact (e₁ z.swap).symm
  have hI₂ : (∫ z : Vel × Vel, U z.2 z.1 * (u z.2 * u z.1) ∂((volume : Measure Vel).prod volume)) =
      ∫ z : Vel × Vel, δ * (a z.1 * b z.2) + ε * (b z.1 * b z.2) - η * (a z.1 * s z.2)
      ∂((volume : Measure Vel).prod volume) := by
    have := integral_prod_swap (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel))
      (fun z : Vel × Vel => U z.1 z.2 * (u z.1 * u z.2))
    simp only [e₁] at this
    rw [← this]
    exact integral_congr_ae (ae_of_all _ fun z => e₁ z.swap)
  have e₂ (z : Pair) : velocityEquiv.symm z = ((1/2:ℝ) • (z.1+z.2),z.1-z.2) := by
    refine velocityEquiv.symm_apply_eq.mpr ?_
    apply Prod.ext
    · change z.1 = (1/2:ℝ) • (z.1+z.2) + (1/2:ℝ) • (z.1-z.2)
      module
    · change z.2 = (1/2:ℝ) • (z.1+z.2) - (1/2:ℝ) • (z.1-z.2)
      module
  rw [binary_velocity]
  have hi' : Integrable (fun z : Pair => Φ (velocityEquiv.symm z) * (u z.1 * u z.2)) := by
    have h₁ := (coordinate_volume.symm velocityEquiv).integrable_comp_of_integrable hi
    refine h₁.congr (ae_of_all _ fun z => ?_)
    change Φ (velocityEquiv.symm z) * binaryDensity u (velocityEquiv.symm z) = _
    have : binaryDensity u (velocityEquiv.symm z) = u z.1 * u z.2 := by
      have h₂ : velocityEquiv (velocityEquiv.symm z) = z := velocityEquiv.apply_symm_apply z
      have h₃ : binaryDensity u (velocityEquiv.symm z) =
          u (velocityEquiv (velocityEquiv.symm z)).1 * u (velocityEquiv (velocityEquiv.symm z)).2 := rfl
      rw [h₃,h₂]
    rw [this]
  have hne : ∀ᵐ z : Pair, z.1 ≠ z.2 := by
    have h₁ : ∀ᵐ p : Pair, 0 < ‖p.2‖ := pair_norm_pos
    have h₂ := (coordinate_volume.symm velocityEquiv).quasiMeasurePreserving.ae h₁
    filter_upwards [h₂] with z hz
    rw [e₂,norm_pos_iff,sub_ne_zero] at hz
    exact hz
  have hle : (∫ z : Pair, Φ (velocityEquiv.symm z) * (u z.1 * u z.2)) ≤
      ∫ z : Vel × Vel, (δ * (a z.1 * b z.2) + ε * (b z.1 * b z.2) - η * (a z.1 * s z.2)) +
        U z.2 z.1 * (u z.2 * u z.1) ∂((volume : Measure Vel).prod volume) := by
    refine integral_mono_ae hi' (i₁.add i₂) ?_
    filter_upwards [hne] with z hz
    have h₁ := mul_le_mul_of_nonneg_right (h z.1 z.2 hz) (mul_nonneg (hu.2.1 z.1) (hu.2.1 z.2))
    rw [e₂,← e₁]
    refine h₁.trans (le_of_eq ?_)
    simp only [U]
    ring
  rw [integral_add i₁ i₂,hI₂] at hle
  linarith

end Tail

end Kinetic
end
