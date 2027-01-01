module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutCore
public import Kinetic.KacHardQ
public import Kinetic.MomentRecovery
public import Kinetic.CollisionSymmetry
public import Kinetic.MildTest

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut
open Weak Kac Kac.Hard

variable {γ κ A : ℝ} {b : ℝ → ℝ} {u φ : Density}

/-- The moment of the order `p` of a density. -/
def mom (p : ℝ) (u : Density) : ℝ≥0∞ := ∫⁻ v, ENNReal.ofReal (‖v‖ ^ p) * ENNReal.ofReal (u v)

theorem curve_gauge_mom {μ : Cloud} (h : (μ : Measure Vel) ≪ volume) (p : ℝ) : gauge p μ = mom p (Kac.dens μ) :=
  dens_lintegral h (by fun_prop)

theorem curve_mass_one (hu : Admissible u) (h1 : mass u = 1) : (∫⁻ v, ENNReal.ofReal (u v)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal hu.2.2.1 (ae_of_all _ hu.2.1)]
  change ENNReal.ofReal (mass u) = 1
  rw [h1,ENNReal.ofReal_one]

theorem curve_impact_nonneg (z : Collision) : 0 ≤ impact z := Real.arccos_nonneg _

/-- A difference of two velocities. -/
theorem curve_power_split {p : ℝ} (hp : 0 ≤ p) (v w : Vel) :
    ENNReal.ofReal (‖v - w‖ ^ p) ≤ ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal (‖v‖ ^ p) + ENNReal.ofReal (‖w‖ ^ p)) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₁ : ‖v - w‖ ≤ 2 * max ‖v‖ ‖w‖ := (norm_sub_le _ _).trans (by linarith [le_max_left ‖v‖ ‖w‖,le_max_right ‖v‖ ‖w‖])
  have h₂ : 0 ≤ max ‖v‖ ‖w‖ := (norm_nonneg _).trans (le_max_left _ _)
  refine (Real.rpow_le_rpow (norm_nonneg _) h₁ hp).trans ?_
  rw [Real.mul_rpow (by norm_num) h₂]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total ‖v‖ ‖w‖ with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (by positivity)

/-- The moment of the relative velocity. -/
theorem curve_pair_mom {p : ℝ} (hp : 0 ≤ p) (hu : Admissible u) (h1 : mass u = 1) :
    (∫⁻ z : Pair, ENNReal.ofReal (‖z.2‖ ^ p) * ENNReal.ofReal (binaryDensity u z)) ≤
      ENNReal.ofReal (2 ^ p) * (2 * mom p u) := by
  let a (v : Vel) := ENNReal.ofReal (‖v‖ ^ p)
  let U (v : Vel) := ENNReal.ofReal (u v)
  have ha : Measurable a := by fun_prop
  have hU : Measurable U := hu.1.ennreal_ofReal
  let H (z : Pair) : ℝ≥0∞ := ENNReal.ofReal (2 ^ p) * ((a z.1 * U z.1) * U z.2 + U z.1 * (a z.2 * U z.2))
  have hH : Measurable H := by fun_prop
  have h₁ : (∫⁻ z : Pair, ENNReal.ofReal (‖z.2‖ ^ p) * ENNReal.ofReal (binaryDensity u z)) ≤ ∫⁻ z, H (velocityEquiv z) := by
    refine lintegral_mono fun z => ?_
    have e : z.2 = (z.1 + (1/2:ℝ) • z.2) - (z.1 - (1/2:ℝ) • z.2) := by module
    have h₂ := curve_power_split hp (z.1 + (1/2:ℝ) • z.2) (z.1 - (1/2:ℝ) • z.2)
    rw [← e] at h₂
    have h₃ : ENNReal.ofReal (binaryDensity u z) = U (z.1 + (1/2:ℝ) • z.2) * U (z.1 - (1/2:ℝ) • z.2) :=
      ENNReal.ofReal_mul (hu.2.1 _)
    rw [h₃]
    refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans (le_of_eq ?_)
    change _ = ENNReal.ofReal (2 ^ p) * ((a (z.1 + (1/2:ℝ) • z.2) * U (z.1 + (1/2:ℝ) • z.2)) * U (z.1 - (1/2:ℝ) • z.2) +
      U (z.1 + (1/2:ℝ) • z.2) * (a (z.1 - (1/2:ℝ) • z.2) * U (z.1 - (1/2:ℝ) • z.2)))
    ring
  refine h₁.trans (le_of_eq ?_)
  rw [coordinate_volume.lintegral_comp hH]
  have hm := curve_mass_one hu h1
  change (∫⁻ z : Vel × Vel, H z ∂((volume : Measure Vel).prod volume)) = _
  simp only [H]
  have e₁ : (∫⁻ z : Vel × Vel, a z.1 * U z.1 * U z.2 ∂((volume : Measure Vel).prod volume)) = mom p u := by
    refine (lintegral_prod_mul (f := fun v => a v * U v) (g := U) (ha.mul hU).aemeasurable hU.aemeasurable).trans ?_
    change mom p u * (∫⁻ v, ENNReal.ofReal (u v)) = _
    rw [hm,mul_one]
  have e₂ : (∫⁻ z : Vel × Vel, U z.1 * (a z.2 * U z.2) ∂((volume : Measure Vel).prod volume)) = mom p u := by
    refine (lintegral_prod_mul (f := U) (g := fun v => a v * U v) hU.aemeasurable (ha.mul hU).aemeasurable).trans ?_
    change (∫⁻ v, ENNReal.ofReal (u v)) * mom p u = _
    rw [hm,one_mul]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left (by fun_prop),e₁,e₂,two_mul]

/-- The angular integral with a power of the angle. -/
theorem curve_angle_weight (hb : Measurable b) (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) (κ : ℝ) {k : Vel} (hk : k ≠ 0) :
    (∫⁻ σ, ENNReal.ofReal (max 0 (b (angle k σ)) * angle k σ ^ κ) ∂sphereLaw) = angularMoment b κ := by
  have h := Graze.sphere_angle (g := fun θ => max 0 (b θ) * |θ| ^ κ) ((measurable_const.max hb).mul (by fun_prop))
    (fun θ => mul_nonneg (le_max_left _ _) (by positivity)) hk
  have ha (σ : Direction) : |angle k σ| = angle k σ := abs_of_nonneg (Real.arccos_nonneg _)
  simp only [ha] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  simp only [max_eq_right (hp θ hθ),abs_of_pos hθ.1]

theorem curve_rate_eq (γ : ℝ) (b : ℝ → ℝ) (z : Collision) :
    rateAt (power γ b) z = ‖z.1.2‖ ^ γ * max 0 (b (impact z)) := rfl

/-- The collisions with a power of the displacement as a weight. -/
theorem weight_mom (hb : Measurable b) (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) (h0 : 0 ≤ γ + κ)
    (hu : Admissible u) (h1 : mass u = 1) :
    (∫⁻ z, ENNReal.ofReal (rateAt (power γ b) z * (impact z * ‖z.1.2‖) ^ κ * incoming u z) ∂collisionLaw) ≤
      angularMoment b κ * (ENNReal.ofReal (2 ^ (γ+κ)) * (2 * mom (γ+κ) u)) := by
  let := sphere_prob
  have hw : Measurable fun z : Collision => (impact z * ‖z.1.2‖) ^ κ :=
    (impact_meas.mul (by fun_prop)).pow_const _
  have hm : Measurable fun z : Collision => ENNReal.ofReal (rateAt (power γ b) z * (impact z * ‖z.1.2‖) ^ κ * incoming u z) :=
    (((rate_meas hb).mul hw).mul (incoming_meas hu.1)).ennreal_ofReal
  rw [collisionLaw,lintegral_prod _ hm.aemeasurable]
  calc _ = ∫⁻ q : Pair, angularMoment b κ * (ENNReal.ofReal (‖q.2‖ ^ (γ+κ)) * ENNReal.ofReal (binaryDensity u q)) := by
        refine lintegral_congr_ae ?_
        filter_upwards [pair_norm_pos] with q hq
        have hk : q.2 ≠ 0 := norm_pos_iff.mp hq
        rw [← curve_angle_weight hb hp κ hk,← lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
        refine lintegral_congr fun σ => ?_
        have ha : 0 ≤ max 0 (b (angle q.2 σ)) * angle q.2 σ ^ κ :=
          mul_nonneg (le_max_left _ _) (Real.rpow_nonneg (Real.arccos_nonneg _) _)
        rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul ha]
        congr 1
        change ‖q.2‖ ^ γ * max 0 (b (angle q.2 σ)) * (angle q.2 σ * ‖q.2‖) ^ κ * binaryDensity u q = _
        have ha' : 0 ≤ angle q.2 σ := Real.arccos_nonneg _
        rw [Real.mul_rpow ha' hq.le,Real.rpow_add hq]
        ring
    _ = angularMoment b κ * ∫⁻ q : Pair, ENNReal.ofReal (‖q.2‖ ^ (γ+κ)) * ENNReal.ofReal (binaryDensity u q) := by
        refine lintegral_const_mul _ ?_
        exact (by fun_prop : Measurable fun q : Pair => ENNReal.ofReal (‖q.2‖ ^ (γ+κ))).mul (binary_measurable hu.1).ennreal_ofReal
    _ ≤ _ := mul_le_mul_right (curve_pair_mom h0 hu h1) _

/-- The majorant of the change of a bounded Lipschitz function in a collision. -/
def gap (A : ℝ) (z : Collision) : ℝ := A * min 1 (impact z * ‖z.1.2‖)

theorem gap_nn (hA : 0 ≤ A) (z : Collision) : 0 ≤ gap A z :=
  mul_nonneg hA (le_min zero_le_one (mul_nonneg (curve_impact_nonneg z) (norm_nonneg _)))

theorem gap_meas (A : ℝ) : Measurable (gap A) :=
  measurable_const.mul (measurable_const.min (impact_meas.mul (by fun_prop)))

theorem gap_reverse (A : ℝ) (z : Collision) : gap A (reverseCollision z) = gap A z := by
  have hn : ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ := norm_direction_scaled _ _
  simp only [gap,reverse_angle,hn]

theorem min_power {x : ℝ} (hx : 0 ≤ x) (h0 : 0 ≤ κ) (h2 : κ ≤ 2) : (min 1 x) ^ 2 ≤ x ^ κ := by
  rcases le_total x 1 with h|h
  · rw [min_eq_right h]
    rcases hx.eq_or_lt with h'|h'
    · rw [← h']
      simpa using Real.rpow_nonneg (le_refl (0:ℝ)) κ
    · have := Real.rpow_le_rpow_of_exponent_ge h' h h2
      rwa [Real.rpow_two] at this
  · rw [min_eq_left h,one_pow]
    exact Real.one_le_rpow h h0

theorem gap_square (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (z : Collision) : gap A z ^ 2 ≤ A ^ 2 * (impact z * ‖z.1.2‖) ^ κ := by
  rw [gap,mul_pow]
  exact mul_le_mul_of_nonneg_left (min_power (mul_nonneg (curve_impact_nonneg z) (norm_nonneg _)) h0 h2) (sq_nonneg _)

theorem jump_gap {B C : ℝ} (h : _root_.Kinetic.Mild φ B) (hC : ∀ v, |φ v| ≤ C) (z : Collision) :
    |jump φ z| ≤ gap (max B (4*C)) z := by
  have hx : 0 ≤ impact z * ‖z.1.2‖ := mul_nonneg (curve_impact_nonneg z) (norm_nonneg _)
  unfold gap
  rcases le_total 1 (impact z * ‖z.1.2‖) with h'|h'
  · rw [min_eq_left h',mul_one]
    exact (jump_four hC z).trans (le_max_right _ _)
  · rw [min_eq_right h']
    exact (h.first z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)

theorem curve_root_sum (x y : ℝ≥0∞) : (x * y) ^ (1/2:ℝ) ≤ x + y := by
  have h : x * y ≤ (x + y) ^ (2:ℝ) := by
    rw [ENNReal.rpow_two,sq]
    exact mul_le_mul' le_self_add le_add_self
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_mul]
  norm_num

/-- The flux with the majorant of a test function is integrable, and its integral is at most a multiple of
the production and of one moment. -/
theorem curve_brisk (hb : Angular b) (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hκ : angularMoment b κ < ⊤) (hγ : 0 ≤ γ) (A : ℝ) :
    ∃ L : ℝ≥0∞, 1 ≤ L ∧ L < ⊤ ∧ ∀ u, Admissible u → mass u = 1 →
      (∫⁻ z, ENNReal.ofReal |rateAt (power γ b) z * (incoming u z - outgoing u z) * gap A z| ∂collisionLaw) ≤
        L * (productionB (power γ b) u + mom (γ+κ) u) := by
  let c := ENNReal.ofReal (A^2) * (angularMoment b κ * (ENNReal.ofReal (2 ^ (γ+κ)) * 2))
  have hc : c < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hκ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)))
  refine ⟨4 + 2*c,le_add_right (by norm_num),ENNReal.add_lt_top.mpr ⟨by norm_num,ENNReal.mul_lt_top (by norm_num) hc⟩,fun u hu h1 => ?_⟩
  by_cases hD : productionB (power γ b) u = ⊤
  · rw [hD,top_add,ENNReal.mul_top (by simp)]
    exact le_top
  let D := productionB (power γ b) u
  let V (z : Collision) := diss (rateAt (power γ b) z) (incoming u z) (outgoing u z)
  let W (z : Collision) := ENNReal.ofReal (rateAt (power γ b) z * gap A z ^ 2 * (incoming u z + outgoing u z))
  let W₁ (z : Collision) := ENNReal.ofReal (rateAt (power γ b) z * gap A z ^ 2 * incoming u z)
  have hVm : Measurable V := measurable_diss (rate_meas hb.1) (incoming_meas hu.1) (outgoing_meas hu.1)
  have hWm : Measurable W := (((rate_meas hb.1).mul ((gap_meas A).pow_const 2)).mul
    ((incoming_meas hu.1).add (outgoing_meas hu.1))).ennreal_ofReal
  have hW₁ : Measurable W₁ := (((rate_meas hb.1).mul ((gap_meas A).pow_const 2)).mul (incoming_meas hu.1)).ennreal_ofReal
  have hV : (∫⁻ z, V z ∂collisionLaw) = 4 * D := by
    unfold D productionB
    rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have hVf : (∫⁻ z, V z ∂collisionLaw) ≠ ⊤ := by
    rw [hV]
    exact ENNReal.mul_ne_top (by norm_num) hD
  have hr (z) : 0 ≤ rateAt (power γ b) z := rate_nonneg _ _ _
  have hWW : (∫⁻ z, W z ∂collisionLaw) = 2 * ∫⁻ z, W₁ z ∂collisionLaw := by
    have e (z) : W z = W₁ z + W₁ (reverseCollision z) := by
      have h₃ : incoming u (reverseCollision z) = outgoing u z := rfl
      simp only [W,W₁]
      rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (hr z) (sq_nonneg _)) (incoming_nn hu z))
        (mul_nonneg (mul_nonneg (hr _) (sq_nonneg _)) (incoming_nn hu _)),rate_back,gap_reverse,h₃]
      congr 1
      ring
    simp_rw [e]
    rw [lintegral_add_left hW₁,reverse_lintegral hW₁,two_mul]
  have hW₂ : (∫⁻ z, W₁ z ∂collisionLaw) ≤ c * mom (γ+κ) u := by
    calc _ ≤ ∫⁻ z, ENNReal.ofReal (A^2) * ENNReal.ofReal (rateAt (power γ b) z * (impact z * ‖z.1.2‖) ^ κ * incoming u z) ∂collisionLaw := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ ≤ rateAt (power γ b) z * (A ^ 2 * (impact z * ‖z.1.2‖) ^ κ) * incoming u z :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (gap_square h0 h2 z) (hr z)) (incoming_nn hu z)
            _ = _ := by ring
      _ ≤ ENNReal.ofReal (A^2) * (angularMoment b κ * (ENNReal.ofReal (2 ^ (γ+κ)) * (2 * mom (γ+κ) u))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (weight_mom hb.1 hb.2.1 (by linarith) hu h1) _
      _ = _ := by simp only [c]; ring
  have hle : ∀ᵐ z ∂collisionLaw, ENNReal.ofReal |rateAt (power γ b) z * (incoming u z - outgoing u z) * gap A z| ≤
      (V z * W z) ^ (1/2:ℝ) := by
    filter_upwards [ae_lt_top hVm hVf] with z hz
    exact flux_point (hr z) (incoming_nn hu z) (outgoing_nn hu z) hz
  calc _ ≤ ∫⁻ z, (V z * W z) ^ (1/2:ℝ) ∂collisionLaw := lintegral_mono_ae hle
    _ ≤ ((∫⁻ z, V z ∂collisionLaw) * ∫⁻ z, W z ∂collisionLaw) ^ (1/2:ℝ) := root_product_lintegral hVm hWm
    _ ≤ 4 * D + 2 * (c * mom (γ+κ) u) := (curve_root_sum _ _).trans (by
        rw [hV,hWW]
        gcongr)
    _ ≤ _ := by
        rw [mul_add,add_mul,add_mul]
        rw [← mul_assoc]
        exact add_le_add le_self_add le_add_self

/-- The flux of a test function whose change has the majorant. -/
theorem curve_flux_int (hb : Measurable b) {R : ℝ≥0∞} (hR : R < ⊤) (hu : Admissible u)
    (hL : (∫⁻ z, ENNReal.ofReal |rateAt (power γ b) z * (incoming u z - outgoing u z) * gap A z| ∂collisionLaw) ≤ R)
    (hA : 0 ≤ A) (hφ : Measurable φ) (hj : ∀ z, |jump φ z| ≤ gap A z) :
    Integrable (fluxDensity γ b φ u) collisionLaw ∧ ENNReal.ofReal |pairingB γ b φ u| ≤ R ∧
      (∫⁻ z, ENNReal.ofReal |fluxDensity γ b φ u z| ∂collisionLaw) ≤ R := by
  have hm : Measurable (fluxDensity γ b φ u) :=
    ((rate_meas hb).mul ((incoming_meas hu.1).sub (outgoing_meas hu.1))).mul (jump_measurable hφ)
  have h₁ : (∫⁻ z, ENNReal.ofReal |fluxDensity γ b φ u z| ∂collisionLaw) ≤ R := by
    refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_).trans hL
    simp only [fluxDensity]
    rw [abs_mul,abs_mul _ (gap A z),abs_of_nonneg (gap_nn hA z)]
    exact mul_le_mul_of_nonneg_left (hj z) (abs_nonneg _)
  have hi : Integrable (fluxDensity γ b φ u) collisionLaw := by
    refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact h₁.trans_lt hR
  refine ⟨hi,?_,h₁⟩
  have h₂ : |pairingB γ b φ u| ≤ ∫ z, |fluxDensity γ b φ u z| ∂collisionLaw := by
    rw [pairingB,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have := abs_integral_le_integral_abs (f := fluxDensity γ b φ u) (μ := collisionLaw)
    have h₃ := abs_nonneg (∫ z, fluxDensity γ b φ u z ∂collisionLaw)
    linarith
  refine (ENNReal.ofReal_le_ofReal h₂).trans (le_of_eq_of_le ?_ h₁)
  exact ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun _ => abs_nonneg _)

/-- Convergence of the right side for test functions with common bounds. -/
theorem curve_pairing_conv (hb : Measurable b) (hu : Admissible u) (hA : 0 ≤ A)
    (hL : (∫⁻ z, ENNReal.ofReal |rateAt (power γ b) z * (incoming u z - outgoing u z) * gap A z| ∂collisionLaw) < ⊤)
    {ψ : ℕ → Density} (hψ : ∀ n, Measurable (ψ n)) (hj : ∀ n z, |jump (ψ n) z| ≤ gap A z)
    (hl : ∀ v, Tendsto (fun n => ψ n v) atTop (𝓝 (φ v))) :
    Tendsto (fun n => pairingB γ b (ψ n) u) atTop (𝓝 (pairingB γ b φ u)) := by
  have hg : Measurable fun z => rateAt (power γ b) z * (incoming u z - outgoing u z) * gap A z :=
    ((rate_meas hb).mul ((incoming_meas hu.1).sub (outgoing_meas hu.1))).mul (gap_meas A)
  have hi : Integrable (fun z => |rateAt (power γ b) z * (incoming u z - outgoing u z) * gap A z|) collisionLaw := by
    refine Integrable.abs ⟨hg.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact hL
  refine Tendsto.div_const (tendsto_integral_of_dominated_convergence _ (fun n => ?_) hi
    (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)) 4
  · exact (((rate_meas hb).mul ((incoming_meas hu.1).sub (outgoing_meas hu.1))).mul (jump_measurable (hψ n))).aestronglyMeasurable
  · simp only [fluxDensity,Real.norm_eq_abs]
    rw [abs_mul,abs_mul _ (gap A z),abs_of_nonneg (gap_nn hA z)]
    exact mul_le_mul_of_nonneg_left (hj n z) (abs_nonneg _)
  · simp only [fluxDensity,jump,pairTest]
    exact (((hl _).add (hl _)).sub ((hl _).add (hl _))).const_mul _

end Kinetic.NoCut
end
