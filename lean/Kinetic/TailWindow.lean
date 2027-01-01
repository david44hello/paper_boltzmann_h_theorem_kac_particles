module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MildPairing

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Tail

open Weak Graze

variable {γ M : ℝ} {u : Density}

/-- The part of the production at large energies, for both equations. -/
def partK (γ : ℝ) : Dynamics → ℝ → Density → ℝ≥0∞
  | .boltzmann b => partB γ b
  | .landau => partL γ

/-- The estimate at one time, for both equations. -/
theorem descent (hl : -4 ≤ γ) (hg : γ < 0) {K : Dynamics} (hK : Active K) {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    ∃ A c C : ℝ, 1 ≤ A ∧ 0 < c ∧ 0 ≤ C ∧ ∀ R, A ≤ R → ∀ u, Admissible u → m ≤ mass u →
      mass u + energy u ≤ M → prodD γ K u < ⊤ →
      -pairing γ K (below R) u ≤ -c * tailSize γ A R u + C * ((partK γ K R u).toReal + fade γ R) := by
  cases K with
  | landau => exact descent_landau hl hg hm hM
  | boltzmann b =>
    have h := descent_boltzmann hl hg (good_of_angular hK.1 hK.2) hm hM
    simp only [pairing_max,power_max,partB] at h
    exact h

theorem part_le_total {K : Dynamics} (hu : Admissible u) (hD : prodD γ K u < ⊤) (r : ℝ) :
    partK γ K r u ≤ prodD γ K u := by
  cases K with
  | landau => exact partL_le hu hD r
  | boltzmann b => exact partB_le γ b r u

theorem part_anti {K : Dynamics} (hu : Admissible u) {r s : ℝ} (hr : 0 < r) (h : r ≤ s) :
    partK γ K s u ≤ partK γ K r u := by
  cases K with
  | landau =>
    change partL γ s u ≤ partL γ r u
    unfold partL
    refine mul_le_mul_of_nonneg_left (lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_) zero_le
    exact mul_le_mul_of_nonneg_right (high_anti hr h p) (landauDensity_nn hu p)
  | boltzmann b =>
    change (∫⁻ z, _ ∂collisionLaw)/4 ≤ (∫⁻ z, _ ∂collisionLaw)/4
    gcongr with z
    exact high_anti hr h z.1

theorem part_time {K : Dynamics} (hK : Admits K) (r : ℝ) {f : Path} (hf : Measurable (Function.uncurry f)) :
    Measurable fun t => partK γ K r (f t) := by
  cases K with
  | landau =>
    have hs := selected_measurable hf
    have hpm : Measurable (fun p : ℝ × Pair => ‖p.2.2‖ ^ γ) := by fun_prop
    have hm : Measurable (fun p : ℝ × Pair => ENNReal.ofReal (highPart r p.2 * landauDensity γ (f p.1) p.2)) :=
      (((high_meas r).comp measurable_snd).mul (hpm.mul ((hs.norm.pow_const 2).div
        (binary_family hf)))).ennreal_ofReal
    exact (Measurable.lintegral_prod_right' (ν := volume) hm).const_mul 2
  | boltzmann b =>
    let := collision_sigma_finite
    obtain ⟨hr,hx,hy⟩ := joint_inputs (γ := γ) (show Angular b from hK).1 hf
    have hm : Measurable (fun p : ℝ × Collision => ENNReal.ofReal (highPart r p.2.1) *
        diss (rateAt (power γ b) p.2) (incoming (f p.1) p.2) (outgoing (f p.1) p.2)) :=
      ((high_meas r).comp (measurable_fst.comp measurable_snd)).ennreal_ofReal.mul (measurable_diss hr hx hy)
    exact (Measurable.lintegral_prod_right' (ν := collisionLaw) hm).div_const 4

theorem high_vanish {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (p : Pair) :
    Tendsto (fun n => highPart (r n) p) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n => pairEnergy p / r n^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hr)
  refine squeeze_zero (fun n => high_nn _ _) (fun n => min_le_right _ _) h₁

theorem part_vanish {K : Dynamics} (hK : Admits K) (hu : Admissible u) (hD : prodD γ K u < ⊤) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) : Tendsto (fun n => partK γ K (r n) u) atTop (𝓝 0) := by
  cases K with
  | landau =>
    have hD' : productionL γ u < ⊤ := hD
    have hfin : (∫⁻ p : Pair, ENNReal.ofReal (landauDensity γ u p)) ≠ ⊤ := by
      intro h
      rw [landau_total hu hD',h] at hD'
      simp at hD'
    have h := tendsto_lintegral_of_dominated_convergence (μ := (volume : Measure Pair))
      (F := fun n p => ENNReal.ofReal (highPart (r n) p * landauDensity γ u p)) (f := fun _ => 0)
      (fun p => ENNReal.ofReal (landauDensity γ u p))
      (fun n => ((high_meas _).mul (landauDensity_meas hu)).ennreal_ofReal)
      (fun n => ae_of_all _ fun p => ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_left (landauDensity_nn hu p) (high_le _ p))) hfin
      (ae_of_all _ fun p => by
        have := (high_vanish hr p).mul_const (landauDensity γ u p)
        rw [zero_mul] at this
        simpa using ENNReal.tendsto_ofReal this)
    rw [lintegral_zero] at h
    have h₂ := ENNReal.Tendsto.const_mul (a := 2) h (Or.inr (by norm_num))
    rw [mul_zero] at h₂
    exact h₂
  | boltzmann b =>
    have hb := (show Angular b from hK).1
    let d (z : Collision) := diss (rateAt (power γ b) z) (incoming u z) (outgoing u z)
    have hdm : Measurable d := measurable_diss (rate_meas hb) (incoming_meas hu.1) (outgoing_meas hu.1)
    have hfin : (∫⁻ z, d z ∂collisionLaw) ≠ ⊤ := by
      have : (∫⁻ z, d z ∂collisionLaw) = 4 * productionB (power γ b) u := by
        unfold productionB
        rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      rw [this]
      exact ENNReal.mul_ne_top (by norm_num) (show productionB (power γ b) u < ⊤ from hD).ne
    have h := tendsto_lintegral_of_dominated_convergence (μ := collisionLaw)
      (F := fun n z => ENNReal.ofReal (highPart (r n) z.1) * d z) (f := fun _ => 0) d
      (fun n => ((high_meas _).comp measurable_fst).ennreal_ofReal.mul hdm)
      (fun n => ae_of_all _ fun z => mul_le_of_le_one_left zero_le (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (high_le _ _))) hfin (by
      filter_upwards [ae_lt_top hdm hfin] with z hz
      have h₁ := ENNReal.tendsto_ofReal (high_vanish hr z.1)
      rw [ENNReal.ofReal_zero] at h₁
      have := ENNReal.Tendsto.mul_const (b := d z) h₁ (Or.inr hz.ne)
      rwa [zero_mul] at this)
    rw [lintegral_zero] at h
    have h₂ := ENNReal.Tendsto.div_const h (Or.inr (by norm_num : (4:ℝ≥0∞) ≠ 0))
    rw [ENNReal.zero_div] at h₂
    exact h₂

/-- The energy at large velocities, as a function. -/
def above (R : ℝ) (v : Vel) : ℝ := ‖v‖^2 - below R v

theorem above_eq {R : ℝ} (hR : 0 < R) (v : Vel) : above R v = R^2 * lev ((‖v‖/R)^2) := by
  have h : ‖R⁻¹ • v‖ = ‖v‖/R := by
    rw [norm_smul,norm_inv,Real.norm_of_nonneg hR.le,div_eq_inv_mul]
  change ‖v‖^2 - R^2 * (‖R⁻¹ • v‖^2 - lev (‖R⁻¹ • v‖^2)) = _
  rw [h]
  have : R^2 * (‖v‖/R)^2 = ‖v‖^2 := by field_simp
  linear_combination -this

theorem above_bounds {R : ℝ} (hR : 0 < R) (v : Vel) : 0 ≤ above R v ∧ above R v ≤ ‖v‖^2 := by
  have hx := sq_nonneg (‖v‖/R)
  rw [above_eq hR]
  refine ⟨mul_nonneg (sq_nonneg _) (lev_nn hx),?_⟩
  have h : lev ((‖v‖/R)^2) ≤ (‖v‖/R)^2 := by
    set x := (‖v‖/R)^2
    unfold lev
    rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ hx (by linarith : x ≤ 1+x) 3
    nlinarith
  calc R^2 * lev ((‖v‖/R)^2) ≤ R^2 * (‖v‖/R)^2 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by field_simp

theorem above_double {R : ℝ} (hR : 0 < R) (v : Vel) :
    0 ≤ above R v - above (2*R) v ∧ above R v - above (2*R) v ≤ 9 * plateau R v := by
  obtain ⟨h₁,h₂⟩ := level_step (sq_nonneg (‖v‖/R))
  have e : (‖v‖/(2*R))^2 = (‖v‖/R)^2/4 := by field_simp; ring
  rw [above_eq hR,above_eq (by positivity),e]
  have e₂ : R^2 * lev ((‖v‖/R)^2) - (2*R)^2 * lev ((‖v‖/R)^2/4) =
      R^2 * (lev ((‖v‖/R)^2) - 4 * lev ((‖v‖/R)^2/4)) := by ring
  rw [e₂]
  refine ⟨mul_nonneg (sq_nonneg _) h₁,?_⟩
  have := mul_le_mul_of_nonneg_left h₂ (sq_nonneg R)
  unfold plateau
  linarith

theorem above_large {R : ℝ} (hR : 0 < R) (v : Vel) (h : R ≤ ‖v‖) : ‖v‖^2 ≤ 8 * above R v := by
  have hx : 1 ≤ (‖v‖/R)^2 := one_le_pow₀ ((one_le_div hR).mpr h)
  rw [above_eq hR]
  have h₁ : (‖v‖/R)^2 ≤ 8 * lev ((‖v‖/R)^2) := by
    set x := (‖v‖/R)^2
    unfold lev
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have : (1+x)^3 ≤ (2*x)^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    nlinarith
  have := mul_le_mul_of_nonneg_left h₁ (sq_nonneg R)
  have e : R^2 * (‖v‖/R)^2 = ‖v‖^2 := by field_simp
  linarith

theorem above_meas (R : ℝ) (hR : 1 ≤ R) : Measurable (above R) :=
  (measurable_norm.pow_const 2).sub (below_mild hR).smooth.continuous.measurable

/-- The rate at which the levels move. -/
def delay (γ R : ℝ) : ℝ := (R^2 * Real.sqrt R) ^ (-γ/2)

theorem delay_facts (hl : -4 ≤ γ) (hg : γ < 0) {R : ℝ} (hR : 1 ≤ R) : 1 ≤ delay γ R ∧
    Real.sqrt R * delay γ R * fade γ R ≤ 2 / Real.sqrt R := by
  have hR0 : 0 < R := by linarith
  have hs1 : 1 ≤ Real.sqrt R := Real.one_le_sqrt.mpr hR
  have hss := Real.sq_sqrt hR0.le
  have hsR : Real.sqrt R ≤ R := by nlinarith
  have hb : 1 ≤ R^2 * Real.sqrt R := by nlinarith [one_le_pow₀ hR (n := 2)]
  have h₁ : 1 ≤ delay γ R := Real.one_le_rpow hb (by linarith)
  refine ⟨h₁,?_⟩
  have h₂ : delay γ R ≤ R^5 := by
    calc delay γ R ≤ (R^2 * Real.sqrt R) ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le hb (by linarith)
      _ = R^5 := by
        rw [Real.rpow_two,mul_pow,hss]
        ring
  have h₃ : delay γ R * R ^ ((3/2)*γ) ≤ 1 := by
    have e : R ^ ((3/2)*γ) = ((R^3) ^ (-γ/2))⁻¹ := by
      rw [← Real.rpow_neg (by positivity),← Real.rpow_natCast,← Real.rpow_mul hR0.le]
      congr 1
      push_cast
      ring
    rw [e,← div_eq_mul_inv,div_le_one (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
    nlinarith [sq_nonneg R]
  have hs0 : 0 < Real.sqrt R := by linarith
  have hd0 : 0 ≤ delay γ R := by linarith
  rw [le_div_iff₀ hs0]
  have e : Real.sqrt R * delay γ R * fade γ R * Real.sqrt R =
      delay γ R/R^5 + (delay γ R * R ^ ((3/2)*γ))/R := by
    unfold fade
    have : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hR0.le
    calc _ = (Real.sqrt R * Real.sqrt R) * delay γ R * (1/R^6 + R ^ ((3/2)*γ)/R^2) := by ring
      _ = _ := by rw [this]; field_simp
  rw [e]
  have k₁ : delay γ R/R^5 ≤ 1 := (div_le_one (by positivity)).mpr h₂
  have k₂ : (delay γ R * R ^ ((3/2)*γ))/R ≤ 1 := (div_le_one hR0).mpr (h₃.trans hR)
  linarith

/-- The level function is controlled by the energy that is removed. -/
theorem plateau_control (hl : -4 ≤ γ) (hg : γ < 0) {A R : ℝ} (hA : 1 ≤ A) (hR : A ≤ R) (hu : Admissible u)
    (hM : mass u + energy u ≤ M) :
    (∫ v, plateau R v * u v) ≤ delay γ R * tailSize γ A R u + M*(1+A^8)/Real.sqrt R := by
  have hR1 : 1 ≤ R := hA.trans hR
  have hR0 : 0 < R := by linarith
  have hA0 : 0 < A := by linarith
  have hs0 : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
  have hss := Real.sq_sqrt hR0.le
  have hsR : Real.sqrt R ≤ R := by nlinarith [Real.one_le_sqrt.mpr hR1]
  have hd := (delay_facts hl hg hR1).1
  have hM0 : 0 ≤ M := by linarith [mass_nn hu,energy_nn hu]
  have hpt (v : Vel) : plateau R v ≤ delay γ R * late γ A R v + (1+A^8)/Real.sqrt R*(1+‖v‖^2) := by
    have hp := plateau_nn R v
    have hlate := late_nn γ A R v
    have hrest : 0 ≤ (1+A^8)/Real.sqrt R*(1+‖v‖^2) := by positivity
    by_cases hv : A ≤ ‖v‖
    · have hv0 : 0 < ‖v‖ := hA0.trans_le hv
      have el : late γ A R v = ‖v‖ ^ γ * plateau R v := if_pos hv
      rcases le_total (‖v‖^2) (R^2*Real.sqrt R) with h|h
      · have h₁ : 1 ≤ delay γ R * ‖v‖ ^ γ := by
          have e : ‖v‖ ^ γ = ((‖v‖^2) ^ (-γ/2))⁻¹ := by
            rw [← Real.rpow_neg (by positivity),← Real.rpow_natCast,← Real.rpow_mul hv0.le]
            congr 1
            push_cast
            ring
          rw [e,← div_eq_mul_inv,one_le_div (by positivity)]
          exact Real.rpow_le_rpow (by positivity) h (by linarith)
        have := mul_le_mul_of_nonneg_right h₁ hp
        rw [el]
        linarith
      · have h₁ := plateau_le R v
        have h₂ : R^2 ≤ 1/Real.sqrt R*‖v‖^2 := by
          rw [one_div,inv_mul_eq_div,le_div_iff₀ hs0]
          exact h
        have h₃ : 1/Real.sqrt R*‖v‖^2 ≤ (1+A^8)/Real.sqrt R*(1+‖v‖^2) := by
          have h₄ : 1/Real.sqrt R ≤ (1+A^8)/Real.sqrt R := by
            refine div_le_div_of_nonneg_right ?_ hs0.le
            have := pow_nonneg hA0.le 8
            linarith
          exact mul_le_mul h₄ (by linarith) (sq_nonneg _) (by positivity)
        have : 0 ≤ delay γ R * late γ A R v := by positivity
        linarith
    · have hv' := (not_le.mp hv).le
      have h₁ : plateau R v ≤ A^8/R^6 := by
        have hx := sq_nonneg (‖v‖/R)
        have h₂ : sat ((‖v‖/R)^2) ≤ (A/R)^2 := (sat_le_self hx).trans (by gcongr)
        calc plateau R v ≤ R^2 * ((A/R)^2)^4 := by
              unfold plateau
              have := sat_nn hx
              gcongr
          _ = _ := by field_simp
      have h₂ : A^8/R^6 ≤ (1+A^8)/Real.sqrt R := by
        have h₃ : Real.sqrt R ≤ R^6 := hsR.trans (le_self_pow₀ hR1 (by norm_num))
        exact div_le_div₀ (by positivity) (by linarith) hs0 h₃
      have h₃ : (1+A^8)/Real.sqrt R ≤ (1+A^8)/Real.sqrt R*(1+‖v‖^2) :=
        le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg ‖v‖])
      have : 0 ≤ delay γ R * late γ A R v := by positivity
      linarith
  have hi : Integrable (fun v => plateau R v * u v) :=
    bounded_int hu.2.2.1 (plateau_meas R) (C := R^2) fun v => by
      rw [abs_of_nonneg (plateau_nn R v)]
      exact plateau_le R v
  have h₁ := (late_int (A := A) hg.le hA R hu).const_mul (delay γ R)
  have h₂ := (moment_int hu).const_mul ((1+A^8)/Real.sqrt R)
  have hle := integral_mono hi (h₁.add h₂) fun v => by
    have := mul_le_mul_of_nonneg_right (hpt v) (hu.2.1 v)
    simp only [Pi.add_apply]
    linarith
  have e := integral_add h₁ h₂
  rw [integral_const_mul,integral_const_mul,moment_total hu] at e
  refine hle.trans ((le_of_eq e).trans ?_)
  have h₃ : (1+A^8)/Real.sqrt R*(mass u + energy u) ≤ (1+A^8)/Real.sqrt R*M :=
    mul_le_mul_of_nonneg_left hM (by positivity)
  have e₂ : (1+A^8)/Real.sqrt R*M = M*(1+A^8)/Real.sqrt R := by ring
  rw [e₂] at h₃
  exact add_le_add le_rfl h₃

end Tail

end Kinetic
end
