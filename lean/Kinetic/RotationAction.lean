module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.ActionNear
public import Kinetic.SphereIntegrable

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem rotation_sphere_integrable {a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) {F U : Pair → ℝ} (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (hU : Measurable U)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hfin : rotA R w F U < ⊤) :
    ∀ᵐ z : Pair, Integrable (fun σ : Direction => U (z.1, ‖z.2‖ • σ.val)) sphereLaw := by
  have h (n : ℕ) : ∀ᵐ z : Pair, nearWeight (n+1) 0 z ≠ 0 →
      Integrable (fun σ : Direction => U (z.1, ‖z.2‖ • σ.val)) sphereLaw := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    exact sphere_integrable_weight hU (nearWeight_measurable _ _) (nearWeight_nonneg hn 0)
      (nearWeight_radial _ _) (near_cs hw ha hu hn hf hm hp hU hfin 0).1
  filter_upwards [pair_norm_pos, ae_all_iff.mpr h] with z hz hh
  obtain ⟨n, hn⟩ := exists_nat_gt ‖z.2‖
  apply hh n
  have hlt : ‖z.2‖ < (n : ℝ) + 1 := by linarith
  rw [nearWeight, if_pos hlt]
  exact (mul_pos (center_bound (by positivity) _).1 (pow_pos hz 2)).ne'

theorem rotation_outer_integrable {δ a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hd : 0 < δ) {F U : Pair → ℝ} (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (hU : Measurable U)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hfin : rotA R w F U < ⊤) :
    Integrable (outerFlux δ U) := by
  let A := actionDensity R w F U
  let G : Pair → ℝ := fun z => F (turn R z)
  have hg : Integrable G := (turn_preserves R).integrable_comp_of_integrable hf
  have hu' : Measurable (outerFlux δ U) :=
    Measurable.ite (measurableSet_le measurable_const measurable_snd.norm) hU measurable_const
  have hm0 (z : Pair) : 0 ≤ (F z + G z) / 2 :=
    div_nonneg (add_nonneg (hp _) (hp _)) (by norm_num)
  obtain ⟨ht, hi⟩ := real_action hm hU hw.measurable hfin
  have hd' := integrable_outer_density hw ha hd hi
  refine (weak_change_integrable ((hf.add hg).div_const 2) hd' (ae_of_all _ hm0)
    (ae_of_all _ (nonneg_outer_density hw hd A)) hu'.aestronglyMeasurable ?_).1
  filter_upwards [ht, pair_norm_pos] with z hz hk
  by_cases hh : δ ≤ ‖z.2‖
  · have he := quadratic_finite_sq (mul_nonneg (hw.pos hk).le
      (mean_nonneg (hp z) (hp (turn R z)))) hz
    simp only [outerFlux, outerDensity, if_pos hh, he]
    rw [mul_assoc, mul_left_comm (w z.2) (logMean _ _)]
    exact mul_le_mul_of_nonneg_right (mean_upper (hp z) (hp (turn R z)))
      (mul_nonneg (hw.pos hk).le ENNReal.toReal_nonneg)
  · simp [outerFlux, outerDensity, hh]

theorem rotation_inner_integrable {δ a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) {F U : Pair → ℝ} (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (hU : Measurable U)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hfin : rotA R w F U < ⊤) (c k : Vel) :
    Integrable (smallIntegrand δ U c k) :=
  (centered_gain hd hU (centeredSmall_measurable hU δ) c k
    (near_cs hw ha hu hd hf hm hp hU hfin c).1).1

def actionConstant (B : ℝ) : ℝ := 2 * (8 * B^2 * Real.exp 24 + nearConstant B)

/-- Proposition 3.3(c). Both summands in the regularized flux are well-defined. -/
theorem rotation_action {δ a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) {F U : Pair → ℝ} (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (hU : Measurable U)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hfin : rotA R w F U < ⊤) :
    rotA R w (pairSmoothed δ F) (Function.uncurry (smoothFlux δ U)) ≤
      ENNReal.ofReal (actionConstant B) * rotA R w F U := by
  let u : Pair → ℝ := fun x => smoothPair δ (outerFlux δ U) x.1 x.2
  let v : Pair → ℝ := fun x => smallFlux δ U x.1 x.2
  let m : Pair → ℝ := fun x => w x.2 * localMean R (pairSmoothed δ F) x
  have hq := measurable_actionDensity hm hU hw.measurable R
  have hy : Measurable (fun _ : Pair => (0 : Vel)) := measurable_const
  have htwo : 0 < 2*δ := by positivity
  have hn : 0 ≤ nearConstant B := by unfold nearConstant; positivity
  rw [actionConstant, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) hn,
    ENNReal.ofReal_ofNat, mul_assoc, add_mul]
  refine sum_quadratic_integral (u := u) (v := v) (m := m)
    (cost_measurable hq (measurable_gaussianKernel measurable_snd)) ?_ ?_ ?_
    (gaussian_transfer hd htwo measurable_snd hq _) (gaussian_transfer hd htwo hy hq _)
  · filter_upwards [pair_norm_pos] with z hz
    have h := mass_floor hf hp he hd R z.1 z.2
    exact mul_nonneg (hw.pos hz).le ((mul_nonneg (rel_bound hd _).1.le h.1).trans h.2)
  · filter_upwards [pair_norm_pos] with z hz
    exact far_action hw ha hu hd hf hm hp he hU hfin z.1 z.2 hz
  · filter_upwards [pair_norm_pos] with z hz
    exact near_action hw ha hu hd hf hm hp he hU hfin z.1 z.2 hz

end Kinetic
end
