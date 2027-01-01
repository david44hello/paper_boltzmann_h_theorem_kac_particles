module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailKernel
public import Kinetic.GrazePassage

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Tail

open Weak Graze

variable {b : ℝ → ℝ} {γ B : ℝ} {u φ : Density}

/-- The part of the production at large energies. -/
def partB (γ : ℝ) (b : ℝ → ℝ) (r : ℝ) (u : Density) : ℝ≥0∞ :=
  (∫⁻ z, ENNReal.ofReal (highPart r z.1) * diss (rateAt (power γ b) z) (incoming u z) (outgoing u z)
    ∂collisionLaw) / 4

theorem partB_le (γ : ℝ) (b : ℝ → ℝ) (r : ℝ) (u : Density) : partB γ b r u ≤ productionB (power γ b) u := by
  unfold partB productionB
  gcongr with z
  refine mul_le_of_le_one_left zero_le ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (high_le r z.1)

/-- The flux with any factor, controlled by a weighted production. -/
theorem flux_weighted (hb : Measurable b) {j : Collision → ℝ} (hj : Measurable j)
    (hu : Admissible u) {P : ℝ≥0∞} (hP : P < ⊤) {W : Pair → ℝ} (hWm : Measurable W) (hW0 : ∀ p, 0 ≤ W p)
    (hD : (∫⁻ z, ENNReal.ofReal (W z.1) * diss (rateAt (power γ b) z) (incoming u z) (outgoing u z)
      ∂collisionLaw) = 4 * P) (hprod : productionB (power γ b) u < ⊤) {w : ℝ} (hw : 0 ≤ w)
    {q : Collision → ℝ} (hq : Measurable q) (hq0 : ∀ z, 0 ≤ q z)
    (hle : ∀ z, 0 < ‖z.1.2‖ → rateAt (power γ b) z * j z^2 ≤ W z.1 * q z)
    (hQ : (∫⁻ z, ENNReal.ofReal (q z * (incoming u z + outgoing u z)) ∂collisionLaw) ≤ ENNReal.ofReal w) :
    Integrable (fun z => rateAt (power γ b) z * (incoming u z - outgoing u z) * j z) collisionLaw ∧
    (∫ z, |rateAt (power γ b) z * (incoming u z - outgoing u z) * j z| ∂collisionLaw) ≤ 2 * Real.sqrt w * Real.sqrt P.toReal := by
  let := sphere_prob
  let d (z : Collision) := diss (rateAt (power γ b) z) (incoming u z) (outgoing u z)
  have hdm : Measurable d := measurable_diss (rate_meas hb) (incoming_meas hu.1) (outgoing_meas hu.1)
  let A (z : Collision) := ENNReal.ofReal (W z.1) * d z
  let V (z : Collision) := ENNReal.ofReal (q z * (incoming u z + outgoing u z))
  have hAm : Measurable A := (hWm.comp measurable_fst).ennreal_ofReal.mul hdm
  have hVm : Measurable V := (hq.mul ((incoming_meas hu.1).add (outgoing_meas hu.1))).ennreal_ofReal
  have hdf : (∫⁻ z, d z ∂collisionLaw) < ⊤ := by
    have : (∫⁻ z, d z ∂collisionLaw) = 4 * productionB (power γ b) u := by
      unfold productionB
      rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    rw [this]
    exact ENNReal.mul_lt_top (by norm_num) hprod
  have hpos : ∀ᵐ z ∂collisionLaw, 0 < ‖z.1.2‖ := Measure.quasiMeasurePreserving_fst.ae pair_norm_pos
  have hpt : ∀ᵐ z ∂collisionLaw, ENNReal.ofReal |rateAt (power γ b) z * (incoming u z - outgoing u z) * j z| ≤ (A z * V z) ^ (1/2:ℝ) := by
    filter_upwards [ae_lt_top hdm hdf.ne,hpos] with z hz hk
    have h₁ := flux_point (j := j z) (rate_nonneg _ _ _) (incoming_nn hu z) (outgoing_nn hu z) hz
    refine h₁.trans (ENNReal.rpow_le_rpow ?_ (by norm_num))
    have hs : 0 ≤ incoming u z + outgoing u z := add_nonneg (incoming_nn hu z) (outgoing_nn hu z)
    have h₂ := mul_le_mul_of_nonneg_right (hle z hk) hs
    calc d z * ENNReal.ofReal (rateAt (power γ b) z * j z^2 * (incoming u z + outgoing u z))
        ≤ d z * ENNReal.ofReal (W z.1 * (q z * (incoming u z + outgoing u z))) := by
          refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le
          rwa [← mul_assoc]
      _ = A z * V z := by
          rw [ENNReal.ofReal_mul (hW0 _)]
          simp only [A,V]
          ring
  have hbd : (∫⁻ z, ENNReal.ofReal |rateAt (power γ b) z * (incoming u z - outgoing u z) * j z| ∂collisionLaw)
      ≤ (4 * P * ENNReal.ofReal w) ^ (1/2:ℝ) := by
    refine (lintegral_mono_ae hpt).trans ((root_product_lintegral hAm hVm).trans ?_)
    rw [hD]
    exact ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left hQ (by positivity)) (by norm_num)
  have hfin : (4 * P * ENNReal.ofReal w) ^ (1/2:ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hP.ne) ENNReal.ofReal_ne_top)
  have hm : Measurable (fun z => rateAt (power γ b) z * (incoming u z - outgoing u z) * j z) :=
    ((rate_meas hb).mul ((incoming_meas hu.1).sub (outgoing_meas hu.1))).mul hj
  have hi : Integrable (fun z => rateAt (power γ b) z * (incoming u z - outgoing u z) * j z) collisionLaw := by
    refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact hbd.trans_lt hfin
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) hi.abs.aestronglyMeasurable]
  refine (ENNReal.toReal_mono hfin.ne hbd).trans (le_of_eq ?_)
  rw [← ENNReal.toReal_rpow,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hw,
    ← Real.sqrt_eq_rpow]
  have h4 : ((4:ℝ≥0∞)).toReal = 4 := by norm_num
  rw [h4,Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num),
    show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  ring

theorem jump_continuous (hj : Measurable φ) : Measurable (jump φ) := by
  unfold jump pairTest
  exact ((hj.comp (by fun_prop)).add (hj.comp (by fun_prop))).sub
    ((hj.comp (by fun_prop)).add (hj.comp (by fun_prop)))

/-- The flux with a factor, for test functions without decay. -/
theorem flux_mild (hb : Measurable b) (hj : Measurable φ) {ϑ : Collision → ℝ} (hϑ : Measurable ϑ)
    (hu : Admissible u) {P : ℝ≥0∞} (hP : P < ⊤) {W : Pair → ℝ} (hWm : Measurable W) (hW0 : ∀ p, 0 ≤ W p)
    (hD : (∫⁻ z, ENNReal.ofReal (W z.1) * diss (rateAt (power γ b) z) (incoming u z) (outgoing u z)
      ∂collisionLaw) = 4 * P) (hprod : productionB (power γ b) u < ⊤) {w : ℝ} (hw : 0 ≤ w)
    {q : Collision → ℝ} (hq : Measurable q) (hq0 : ∀ z, 0 ≤ q z)
    (hle : ∀ z, 0 < ‖z.1.2‖ → rateAt (power γ b) z * (ϑ z * jump φ z)^2 ≤ W z.1 * q z)
    (hQ : (∫⁻ z, ENNReal.ofReal (q z * (incoming u z + outgoing u z)) ∂collisionLaw) ≤ ENNReal.ofReal w) :
    Integrable (fun z => ϑ z * fluxDensity γ b φ u z) collisionLaw ∧
    (∫ z, |ϑ z * fluxDensity γ b φ u z| ∂collisionLaw) ≤ 2 * Real.sqrt w * Real.sqrt P.toReal := by
  have h := flux_weighted hb (hϑ.mul (jump_continuous hj)) hu hP hWm hW0 hD hprod hw hq hq0 hle hQ
  have e (z : Collision) : rateAt (power γ b) z * (incoming u z - outgoing u z) * (ϑ * jump φ) z =
      ϑ z * fluxDensity γ b φ u z := by
    simp only [Pi.mul_apply,fluxDensity]
    ring
  simp only [e] at h
  exact h

/-- The first bound, with undistinguished particles. -/
theorem mild_bow (h : Mild φ B) (z : Collision) : |jump φ z| ≤ B * (bow (impact z) * ‖z.1.2‖) ∧
    |jump φ z| ≤ B * (bow (impact z) * ‖z.1.2‖^2) := by
  have r₁ := h.first (reverseOut z)
  have r₂ := h.second (reverseOut z)
  rw [jump_reverse,impact_reverse] at r₁ r₂
  have s₁ := h.first z
  have s₂ := h.second z
  change |jump φ z| ≤ B * ((Real.pi - impact z) * ‖z.1.2‖) at r₁
  change |jump φ z| ≤ B * ((Real.pi - impact z) * ‖z.1.2‖^2) at r₂
  unfold bow
  rcases le_total (impact z) (Real.pi - impact z) with hh|hh
  · rw [min_eq_left hh]
    exact ⟨s₁,s₂⟩
  · rw [min_eq_right hh]
    exact ⟨r₁,r₂⟩

/-- The mean change of the test function in all collisions of one pair. -/
def meanLoss (β : ℝ → ℝ) (R : ℝ) (p : Pair) : ℝ :=
  -(∫ σ, β (angle p.2 σ) * axialJump (below R) (p,σ) ∂sphereLaw)/4

theorem below_bound {R : ℝ} (v : Vel) : |below R v| ≤ 3*R^2 := by
  obtain ⟨h₁,h₂⟩ := low_bounds (R⁻¹ • v)
  have := sq_nonneg R
  change |R^2 * lowEnergy (R⁻¹ • v)| ≤ _
  rw [abs_of_nonneg (mul_nonneg this h₁)]
  nlinarith

theorem jump_bounded {R : ℝ} (z : Collision) : |jump (below R) z| ≤ 12*R^2 := by
  have h (x y : Vel) : |pairTest (below R) x y| ≤ 6*R^2 := by
    refine (abs_add_le _ _).trans ((add_le_add (below_bound _) (below_bound _)).trans (le_of_eq ?_))
    ring
  refine (abs_sub _ _).trans ((add_le_add (h _ _) (h _ _)).trans (le_of_eq ?_))
  ring

theorem axial_meas {φ : Density} (hj : Measurable (jump φ)) (p : Pair) :
    Measurable (fun σ => axialJump φ (p,σ)) :=
  (hj.comp measurable_prodMk_left).add ((hj.comp measurable_prodMk_left).comp
    (dirMap_continuous (axialTurn p.2)).measurable)

/-- The mean loss satisfies the three bounds of the abstract estimate. -/
theorem loss_of_rate {β : ℝ → ℝ} (h : Rate β) {S g : ℝ} (hS : bowMoment β ≤ ENNReal.ofReal S) (hS0 : 0 ≤ S)
    (hg : ENNReal.ofReal g ≤ exchange β) (hg0 : 0 ≤ g) {R : ℝ} (hR : 1 ≤ R) :
    Loss R (2^34*S) (g/512) (meanLoss β R) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hjm := (below_mild hR).jump_meas
  have hab (p : Pair) (σ : Direction) : |axialJump (below R) (p,σ)| ≤ 24*R^2 :=
    (abs_add_le _ _).trans ((add_le_add (jump_bounded _) (jump_bounded _)).trans (le_of_eq (by ring)))
  have hmm (k : Vel) : Measurable (fun σ => mini k σ) := part_meas.comp (Graze.angle_meas k)
  have hmb (k : Vel) (σ : Direction) : |mini k σ| ≤ 1 := by
    rw [abs_of_nonneg (mini_nn k σ)]
    exact (min_le_left _ _).trans (half_le k σ)
  have hint {k : Vel} (hk : k ≠ 0) : 0 ≤ (∫ σ, β (angle k σ) * mini k σ ∂sphereLaw) ∧
      (∫ σ, β (angle k σ) * mini k σ ∂sphereLaw) ≤ S ∧ g ≤ ∫ σ, β (angle k σ) * mini k σ ∂sphereLaw := by
    have h0 (σ : Direction) : 0 ≤ β (angle k σ) * mini k σ := mul_nonneg (h.nn _) (mini_nn k σ)
    have hi := h.fint hk (hmm k) (hmb k)
    have e : (∫⁻ σ, ENNReal.ofReal (β (angle k σ) * mini k σ) ∂sphereLaw) = exchange β :=
      sphere_angle (g := fun θ => β θ * part θ) (h.meas.mul part_meas)
        (fun θ => mul_nonneg (h.nn θ) (part_nn θ)) hk
    have e₂ : (∫ σ, β (angle k σ) * mini k σ ∂sphereLaw) = (exchange β).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hi.aestronglyMeasurable,e]
    have hex : exchange β ≤ ENNReal.ofReal S := by
      refine le_trans ?_ hS
      refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ENNReal.ofReal_le_ofReal ?_
      have hsin : 0 ≤ Real.sin θ := (Real.sin_pos_of_mem_Ioo hθ).le
      have := h.nn θ
      have := part_le θ
      gcongr
    refine ⟨integral_nonneg h0,?_,?_⟩
    · rw [e₂]
      exact ENNReal.toReal_le_of_le_ofReal hS0 hex
    · rw [e₂]
      exact (ENNReal.ofReal_le_iff_le_toReal (hex.trans_lt ENNReal.ofReal_lt_top).ne).mp hg
  -- upper bound of the mean from a pointwise bound
  have up (c k : Vel) (hk : k ≠ 0) (a : ℝ) (ha : ∀ σ, -axialJump (below R) ((c,k),σ) ≤ mini k σ * a) :
      meanLoss β R (c,k) ≤ (∫ σ, β (angle k σ) * mini k σ ∂sphereLaw) * a/4 := by
    have h₁ := h.fint hk (axial_meas hjm (c,k)) (hab (c,k))
    have h₂ := (h.fint hk (hmm k) (hmb k)).mul_const a
    have : (∫ σ, -(β (angle k σ) * axialJump (below R) ((c,k),σ)) ∂sphereLaw) ≤
        ∫ σ, β (angle k σ) * mini k σ * a ∂sphereLaw := by
      refine integral_mono h₁.neg h₂ fun σ => ?_
      have := mul_le_mul_of_nonneg_left (ha σ) (h.nn (angle k σ))
      simp only
      linarith
    rw [integral_neg,integral_mul_const] at this
    unfold meanLoss
    linarith
  have hsa (p : Pair) := sat_nn (ratio_nn R p)
  have hbe (p : Pair) := bend_nn (ratio_nn R p)
  refine ⟨fun c k hk => ?_,fun c k hk h₁ h₂ => ?_,fun c k hk hn => ?_⟩
  · obtain ⟨i₀,i₁,_⟩ := hint hk
    refine (up c k hk (2^17*(fast (c,k)^2 * sat (ratio R (c,k))^3)) fun σ => ?_).trans ?_
    · exact ((level_bounds hR hk c σ).2.1).trans (le_of_eq (by ring))
    · have hX : 0 ≤ fast (c,k)^2 * sat (ratio R (c,k))^3 := by have := hsa (c,k); positivity
      have := mul_le_mul_of_nonneg_right i₁ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2^17) hX)
      nlinarith [mul_nonneg hS0 hX]
  · obtain ⟨i₀,_,i₂⟩ := hint hk
    refine (up c k hk (-(R^2 * sat (ratio R (c,k))^4)/128) fun σ => ?_).trans ?_
    · have := (level_bounds hR hk c σ).1 h₁ h₂
      calc _ ≤ -(mini k σ * (R^2 * sat (ratio R (c,k))^4)/128) := by linarith
        _ = _ := by ring
    · have hX : 0 ≤ R^2 * sat (ratio R (c,k))^4 := by positivity
      have := mul_le_mul_of_nonneg_right i₂ hX
      linarith
  · obtain ⟨i₀,i₁,_⟩ := hint hk
    refine (up c k hk (44*(12*16^6)*(bend (ratio R (c,k))*‖k‖^2)) fun σ => ?_).trans ?_
    · refine (neg_le_abs _).trans (((level_bounds hR hk c σ).2.2 (Or.inl hn)).2.trans (le_of_eq ?_))
      ring
    · have hX : 0 ≤ bend (ratio R (c,k))*‖k‖^2 := mul_nonneg (hbe _) (sq_nonneg _)
      have := mul_le_mul_of_nonneg_right i₁ (mul_nonneg (by norm_num : (0:ℝ) ≤ 44*(12*16^6)) hX)
      nlinarith [mul_nonneg hS0 hX]

end Tail

end Kinetic
end
