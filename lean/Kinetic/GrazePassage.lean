module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GrazeRate
public import Kinetic.GrazeLower
public import Kinetic.GrazeCut
public import Kinetic.WeakBoltzmann
public import Kinetic.WeakStability

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Graze

open Weak

variable {β : ℕ → ℝ → ℝ} {u φ : Density} {γ M H : ℝ} {b : ℝ → ℝ} {κ : ℕ → ℝ}

/-- The flux with a factor is controlled by the production and the weight of the factor. -/
theorem flux_factor (hb : Measurable b) (hφ : IsTest φ) {ϑ : Collision → ℝ} (hϑ : Measurable ϑ)
    (hu : Admissible u) (hD : productionB (power γ b) u < ⊤) {w : ℝ} (hw : 0 ≤ w)
    (hW : (∫⁻ z, ENNReal.ofReal (ϑ z ^ 2 *
      (Transport.scaledJump γ b φ z * (incoming u z + outgoing u z))) ∂collisionLaw) ≤ ENNReal.ofReal w) :
    Integrable (fun z => ϑ z * fluxDensity γ b φ u z) collisionLaw ∧
    (∫ z, |ϑ z * fluxDensity γ b φ u z| ∂collisionLaw) ≤
      2 * Real.sqrt w * Real.sqrt (productionB (power γ b) u).toReal := by
  let D := productionB (power γ b) u
  let A (z : Collision) := diss (rateAt (power γ b) z) (incoming u z) (outgoing u z)
  let W (z : Collision) := ENNReal.ofReal (ϑ z ^ 2 *
      (Transport.scaledJump γ b φ z * (incoming u z + outgoing u z)))
  have hAm : Measurable A := measurable_diss (rate_meas hb) (incoming_meas hu.1) (outgoing_meas hu.1)
  have hWm : Measurable W := ((hϑ.pow_const 2).mul ((Transport.scaled_meas hb hφ γ).mul
    ((incoming_meas hu.1).add (outgoing_meas hu.1)))).ennreal_ofReal
  have hA : (∫⁻ z, A z ∂collisionLaw) = 4 * D := by
    unfold D productionB
    rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have hAf : (∫⁻ z, A z ∂collisionLaw) < ⊤ := by
    rw [hA]
    exact ENNReal.mul_lt_top (by norm_num) hD
  have hle : ∀ᵐ z ∂collisionLaw, ENNReal.ofReal |ϑ z * fluxDensity γ b φ u z| ≤
      (A z * W z) ^ (1/2:ℝ) := by
    filter_upwards [ae_lt_top hAm hAf.ne] with z hz
    have := flux_point (j := ϑ z * jump φ z) (rate_nonneg _ _ _) (incoming_nn hu z) (outgoing_nn hu z) hz
    have e₁ : ϑ z * fluxDensity γ b φ u z = rateAt (power γ b) z * (incoming u z - outgoing u z) *
        (ϑ z * jump φ z) := by unfold fluxDensity; ring
    have e₂ : ϑ z ^ 2 * (Transport.scaledJump γ b φ z * (incoming u z + outgoing u z)) =
        rateAt (power γ b) z * (ϑ z * jump φ z)^2 * (incoming u z + outgoing u z) := by
      unfold Transport.scaledJump
      ring
    simp only [W,e₁,e₂]
    exact this
  have hbd : (∫⁻ z, ENNReal.ofReal |ϑ z * fluxDensity γ b φ u z| ∂collisionLaw)
      ≤ (4 * D * ENNReal.ofReal w) ^ (1/2:ℝ) := by
    refine (lintegral_mono_ae hle).trans ((root_product_lintegral hAm hWm).trans ?_)
    rw [hA]
    exact ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left hW (by positivity)) (by norm_num)
  have hfin : (4 * D * ENNReal.ofReal w) ^ (1/2:ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hD.ne) ENNReal.ofReal_ne_top)
  have hm := hϑ.mul (fluxDensity_meas (γ := γ) hb hφ hu.1)
  have hi : Integrable (fun z => ϑ z * fluxDensity γ b φ u z) collisionLaw := by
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

/-- The weight of the relative speed that belongs to one test function. -/
def heavy (γ B : ℝ) (p : Pair) : ℝ := ‖p.2‖ ^ γ * (B * (‖p.2‖ * min ‖p.2‖ 1))^2

theorem heavy_nn (γ B : ℝ) (p : Pair) : 0 ≤ heavy γ B p :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)

theorem heavy_meas (γ B : ℝ) : Measurable (heavy γ B) := by unfold heavy; fun_prop

theorem heavy_growth (hl : -4 ≤ γ) (hg : γ < 0) (B : ℝ) :
    ∀ δ > 0, ∃ K, 0 ≤ K ∧ ∀ z : Pair, heavy γ B z ≤ K + δ * ‖z.2‖^2 := by
  intro δ hδ
  have hp : Tendsto (fun t : ℝ => t ^ γ) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hg)
  have hlim : Tendsto (fun t : ℝ => t ^ γ * B^2) atTop (𝓝 0) := by
    simpa using hp.mul_const (B^2)
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨B^2*(1+R^2),by positivity,fun z => ?_⟩
  unfold heavy
  set r := ‖z.2‖
  have hr : 0 ≤ r := norm_nonneg _
  have hγ : 0 ≤ r ^ γ := Real.rpow_nonneg hr _
  rcases le_total r 1 with h|h
  · rw [min_eq_left h]
    rcases hr.eq_or_lt with h0|h0
    · rw [← h0]
      have : (0:ℝ) ≤ B^2*(1+R^2) := by positivity
      simpa using this
    · have := small_power_bound h0 h hl
      have e : r ^ γ * (B*(r*r))^2 = B^2*(r^γ*(r^2)^2) := by ring
      rw [e]
      have h₂ : B^2*(r^γ*(r^2)^2) ≤ B^2*1 := by gcongr
      have h₃ : 0 ≤ B^2*R^2 := by positivity
      have h₄ : 0 ≤ δ * r^2 := by positivity
      linarith
  · rw [min_eq_right h,mul_one]
    have e : r ^ γ * (B*r)^2 = r^γ*B^2*r^2 := by ring
    rw [e]
    rcases le_total r R with h'|h'
    · have h₂ : r ^ γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h hg.le
      have h₃ : r^2 ≤ R^2 := pow_le_pow_left₀ hr h' 2
      calc r^γ*B^2*r^2 ≤ 1*B^2*R^2 := by gcongr
        _ ≤ B^2*(1+R^2) + δ*r^2 := by nlinarith [mul_nonneg hδ.le (sq_nonneg r),sq_nonneg B]
    · have h₂ := mul_le_mul_of_nonneg_right (hR r h').le (sq_nonneg r)
      have h₃ : 0 ≤ B^2*(1+R^2) := by positivity
      linarith

theorem scaled_le (hφ : IsTest φ) {B : ℝ} (hB : 0 ≤ B) (hd : ∀ v, ‖fderiv ℝ φ v‖ ≤ B)
    (hg : GradientBound φ B) (γ : ℝ) (b : ℝ → ℝ) (z : Collision) :
    Transport.scaledJump γ b φ z ≤ impactCost b z * heavy γ B z.1 := by
  have hj : |jump φ z| ≤ impact z * (B * (‖z.1.2‖ * min ‖z.1.2‖ 1)) := by
    rcases le_total ‖z.1.2‖ 1 with h|h
    · rw [min_eq_left h]
      exact (impact_jump_bound hφ hB hg z).trans (le_of_eq (by ring))
    · rw [min_eq_right h]
      exact (Transport.first_jump hφ hB hd z).trans (le_of_eq (by ring))
  have hs := pow_le_pow_left₀ (abs_nonneg _) hj 2
  rw [sq_abs] at hs
  have hk : 0 ≤ ‖z.1.2‖ ^ γ * max 0 (b (impact z)) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_max_left _ _)
  calc Transport.scaledJump γ b φ z = ‖z.1.2‖ ^ γ * max 0 (b (impact z)) * (jump φ z)^2 := rfl
    _ ≤ ‖z.1.2‖ ^ γ * max 0 (b (impact z)) * (impact z * (B * (‖z.1.2‖ * min ‖z.1.2‖ 1)))^2 :=
        mul_le_mul_of_nonneg_left hs hk
    _ = _ := by unfold impactCost heavy; ring

/-- The total weight of a function of the pair that is not changed by a collision. -/
theorem weight_le (hb : Measurable b) (h0 : ∀ θ, 0 ≤ b θ) {q : Pair → ℝ} (hq : Measurable q)
    (hq0 : ∀ z, 0 ≤ q z) (hqr : ∀ c k l : Vel, ‖l‖ = ‖k‖ → q (c,l) = q (c,k)) (hu : Admissible u)
    {m w : ℝ} (hm : angularMoment b 2 ≤ ENNReal.ofReal m) (hm0 : 0 ≤ m)
    (hi : Integrable fun p : Pair => q p * binaryDensity u p)
    (hw : (∫ p : Pair, q p * binaryDensity u p) ≤ w) :
    (∫⁻ z, ENNReal.ofReal (impactCost b z * q z.1 * (incoming u z + outgoing u z)) ∂collisionLaw) ≤
      ENNReal.ofReal (2 * (m * w)) := by
  let := sphere_prob
  let g (z : Collision) := impactCost b z * q z.1 * incoming u z
  have hgm : Measurable g := ((impactCost_meas hb).mul (hq.comp measurable_fst)).mul (incoming_meas hu.1)
  have hg0 (z) : 0 ≤ g z :=
    mul_nonneg (mul_nonneg (impactCost_nonneg b z) (hq0 _)) (incoming_nn hu z)
  have hrev (z) : g (reverseCollision z) = impactCost b z * q z.1 * outgoing u z := by
    have h₁ : q (reverseCollision z).1 = q z.1 := hqr z.1.1 z.1.2 _ (norm_direction_scaled _ _)
    simp only [g,h₁,impactCost,reverse_angle]
    rfl
  have he (z) : ENNReal.ofReal (impactCost b z * q z.1 * (incoming u z + outgoing u z)) =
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
      angularMoment b 2 * ENNReal.ofReal (q p * binaryDensity u p) := by
    filter_upwards [pair_norm_pos] with p hp
    rw [← impactCost_integral hb (fun θ _ => h0 θ) hp,← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun σ => ?_
    rw [← ENNReal.ofReal_mul (impactCost_nonneg b _)]
    congr 1
    simp only [g,mul_assoc]
    rfl
  have h17 : angularMoment b 2 ≠ ⊤ := (hm.trans_lt ENNReal.ofReal_lt_top).ne
  rw [collisionLaw,lintegral_prod _ hgm.ennreal_ofReal.aemeasurable,lintegral_congr_ae hslice,
    lintegral_const_mul' _ _ h17,← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hqF),
    ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_mul hm0]
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  rw [h2]
  gcongr

theorem growth_int {q : Pair → ℝ} (hq : Measurable q) (hq0 : ∀ z, 0 ≤ q z) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ z : Pair, q z ≤ K + 1 * ‖z.2‖^2) (hu : Admissible u) :
    Integrable (fun p : Pair => q p * binaryDensity u p) ∧
    ∀ {M : ℝ} {κ : ℕ → ℝ}, Tame M κ u → (∫ p : Pair, q p * binaryDensity u p) ≤ K * M^2 + 5*M^2 := by
  have hi₁ := (binary_integrable hu.2.2.1).const_mul K
  have hi₂ := (binary_moment hu).1
  have hle (z : Pair) : q z * binaryDensity u z ≤ K * binaryDensity u z + ‖z.2‖^2 * binaryDensity u z := by
    have := mul_le_mul_of_nonneg_right (h z) (binary_nn hu z)
    linarith
  have hi : Integrable (fun p : Pair => q p * binaryDensity u p) :=
    (hi₁.add hi₂).mono' (hq.mul (binary_measurable hu.1)).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (hq0 z) (binary_nn hu z))]
      exact hle z)
  refine ⟨hi,fun {M κ} ht => (integral_mono hi (hi₁.add hi₂) hle).trans ?_⟩
  have e := integral_add hi₁ hi₂
  rw [integral_const_mul] at e
  refine (le_of_eq e).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (mass_square ht) hK) (moment_le ht)

/-- The flux of a collision is bounded by the root of the production, with one constant for all
kernels with a bounded second angular moment. -/
theorem flux_uniform (hl : -4 ≤ γ) (hg : γ < 0) (hφ : IsTest φ) (M : ℝ) (κ : ℕ → ℝ) :
    ∃ w, 0 ≤ w ∧ ∀ b : ℝ → ℝ, Measurable b → (∀ θ, 0 ≤ b θ) → angularMoment b 2 ≤ 17 →
      ∀ u, Tame M κ u → productionB (power γ b) u < ⊤ →
        Integrable (fluxDensity γ b φ u) collisionLaw ∧
        (∫ z, |fluxDensity γ b φ u z| ∂collisionLaw) ≤
          2 * Real.sqrt w * Real.sqrt (productionB (power γ b) u).toReal := by
  obtain ⟨B,hB,hd,hgb⟩ := compact_test_bound hφ
  obtain ⟨K,hK,hgr⟩ := heavy_growth hl hg B 1 zero_lt_one
  refine ⟨2 * (17 * (K * M^2 + 5*M^2)),by positivity,fun b hb h0 h17 u hu hD => ?_⟩
  obtain ⟨hi,hw⟩ := growth_int (heavy_meas γ B) (heavy_nn γ B) hK hgr hu.adm
  have hW := weight_le hb h0 (heavy_meas γ B) (heavy_nn γ B) (fun c k l h => by simp only [heavy,h])
    hu.adm (m := 17) (h17.trans_eq (by norm_num)) (by norm_num) hi (hw hu)
  have := flux_factor (γ := γ) hb hφ (ϑ := fun _ => 1) measurable_const hu.adm hD (by positivity)
    ((lintegral_mono fun z => ENNReal.ofReal_le_ofReal (by
      have h₁ : 0 ≤ incoming u z + outgoing u z := add_nonneg (incoming_nn hu.adm z) (outgoing_nn hu.adm z)
      rw [one_pow,one_mul]
      exact mul_le_mul_of_nonneg_right (scaled_le hφ hB hd hgb γ b z) h₁)).trans hW)
  simpa only [one_mul] using this

theorem graze_dominated (hl : -4 ≤ γ) (hg : γ < 0) {b : ℕ → ℝ → ℝ} (hb : ∀ n, Measurable (b n))
    (h0 : ∀ n θ, 0 ≤ b n θ) (h17 : ∀ n, angularMoment (b n) 2 ≤ 17) :
    Dominated M H (fun n => productionB (power γ (b n))) (fun n => pairingB γ (b n)) := by
  intro φ hφ
  obtain ⟨w,hw,h⟩ := flux_uniform hl hg hφ M (entropyLevel M H)
  refine ⟨Real.sqrt w,Real.sqrt_nonneg _,fun n u ht hD => ?_⟩
  have := (h (b n) (hb n) (h0 n) (h17 n) u ht hD).2
  change |(∫ z, fluxDensity γ (b n) φ u z ∂collisionLaw) / 4| ≤
    Real.sqrt w * Real.sqrt (productionB (power γ (b n)) u).toReal
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),div_le_iff₀ (by norm_num)]
  refine (abs_integral_le_integral_abs.trans this).trans ?_
  nlinarith [mul_nonneg (Real.sqrt_nonneg w) (Real.sqrt_nonneg (productionB (power γ (b n)) u).toReal)]

/-- The mean of the cut jump. -/
def cutMean (γ : ℝ) (β : ℕ → ℝ → ℝ) (φ : Density) (X : Pair → ℝ) (n : ℕ) (p : Pair) : ℝ :=
  ‖p.2‖ ^ γ * X p * ∫ σ, β n (angle p.2 σ) * jump φ (p,σ) ∂sphereLaw

theorem cutMean_meas (h : Grazing β) (hφ : IsTest φ) {X : Pair → ℝ} (hX : Measurable X) (n : ℕ) :
    Measurable (cutMean γ β φ X n) := by
  have hpm : Measurable (fun z : Pair => ‖z.2‖ ^ γ) := by fun_prop
  exact (hpm.mul hX).mul (h.mean_meas n (Transport.jump_meas hφ))

theorem cutMean_bound (h : Grazing β) (hφ : IsTest φ) {X : Pair → ℝ} (h₁ : ContDiff ℝ ∞ X)
    (h₂ : HasCompactSupport X) (h₃ : tsupport X ⊆ offAxis) :
    ∃ C, 0 ≤ C ∧ ∀ n z, |cutMean γ β φ X n z| ≤ C := by
  obtain ⟨A,hA,hb⟩ := h.jump_bound hφ
  have hs := off_smooth h₁ h₃ γ
  have hc : Continuous (fun z : Pair => ‖z.2‖ ^ γ * X z * ‖z.2‖^2) := by
    have : Continuous fun z : Pair => ‖z.2‖^2 := by fun_prop
    exact hs.continuous.mul this
  obtain ⟨E,hE⟩ := cc_bound hc ((h₂.mul_left).mul_right)
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE 0)
  refine ⟨A*E,by positivity,fun n z => ?_⟩
  rw [cutMean,abs_mul]
  refine (mul_le_mul_of_nonneg_left (hb n z) (abs_nonneg _)).trans ?_
  have := hE z
  rw [abs_mul,abs_of_nonneg (sq_nonneg ‖z.2‖)] at this
  calc |‖z.2‖ ^ γ * X z| * (A * ‖z.2‖^2) = A * (|‖z.2‖ ^ γ * X z| * ‖z.2‖^2) := by ring
    _ ≤ A * E := mul_le_mul_of_nonneg_left this hA

theorem divX_cut (hφ : ContDiff ℝ ∞ φ) {X : Pair → ℝ} (h₁ : ContDiff ℝ ∞ X) (h₂ : HasCompactSupport X)
    (h₃ : tsupport X ⊆ offAxis) (h₄ : ∀ c k l : Vel, ‖l‖ = ‖k‖ → X (c,l) = X (c,k)) (z : Pair) :
    divX (cutField γ φ X) z = ‖z.2‖ ^ γ * X z * divX (fun i z => testL φ z i) z := by
  have hΨ := cutField_test (γ := γ) hφ h₁ h₂ h₃
  rw [divX,divX,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : cutField γ φ X i = fun z => (‖z.2‖ ^ γ * X z) * testL φ z i := by
    funext z
    simp only [cutField]
    ring
  have hd := (hΨ.smooth i).differentiable (by simp)
  rw [e] at hd ⊢
  exact rotationD_radial (g := fun z => ‖z.2‖ ^ γ * X z)
    ((smooth_testL hφ i).differentiable (by simp)) hd (fun c k l h => by simp only [h,h₄ c k l h]) z i

theorem cutMean_limit (h : Grazing β) (hφ : IsTest φ) {X : Pair → ℝ} (h₁ : ContDiff ℝ ∞ X)
    (h₂ : HasCompactSupport X) (h₃ : tsupport X ⊆ offAxis)
    (h₄ : ∀ c k l : Vel, ‖l‖ = ‖k‖ → X (c,l) = X (c,k)) {z : Pair} (hz : z.2 ≠ 0) :
    Tendsto (fun n => cutMean γ β φ X n z) atTop (𝓝 (4 * divX (cutField γ φ X) z)) := by
  have := (h.jump_limit hφ hz).const_mul (‖z.2‖ ^ γ * X z)
  refine this.trans (le_of_eq ?_)
  rw [divX_cut hφ.1 h₁ h₂ h₃ h₄]
  congr 1
  ring

/-- The cut flux, after the exchange of the velocities before and after. -/
theorem cut_flux (h : Grazing β) (hφ : IsTest φ) {X : Pair → ℝ} (h₁ : ContDiff ℝ ∞ X)
    (h₂ : HasCompactSupport X) (h₃ : tsupport X ⊆ offAxis)
    (h₄ : ∀ c k l : Vel, ‖l‖ = ‖k‖ → X (c,l) = X (c,k)) (n : ℕ) (hu : Admissible u) :
    Integrable (fun z => β n (impact z) * (‖z.1.2‖ ^ γ * X z.1 * jump φ z) *
      (incoming u z - outgoing u z)) collisionLaw ∧
    (∫ z, β n (impact z) * (‖z.1.2‖ ^ γ * X z.1 * jump φ z) * (incoming u z - outgoing u z) ∂collisionLaw) =
      2 * ∫ p : Pair, cutMean γ β φ X n p * binaryDensity u p := by
  have hs := off_smooth h₁ h₃ γ
  obtain ⟨E,hE⟩ := cc_bound hs.continuous h₂.mul_left
  obtain ⟨A,hA⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  let Φ (z : Collision) := ‖z.1.2‖ ^ γ * X z.1 * jump φ z
  have hΦm : Measurable Φ := (hs.continuous.measurable.comp measurable_fst).mul (Transport.jump_meas hφ)
  have hjb (z : Collision) : |jump φ z| ≤ (A+A)+(A+A) :=
    (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hA _) (hA _)))
      ((abs_add_le _ _).trans (add_le_add (hA _) (hA _))))
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE 0)
  have hΦb (z) : |Φ z| ≤ E * ((A+A)+(A+A)) := by
    rw [abs_mul]
    exact mul_le_mul (hE z.1) (hjb z) (abs_nonneg _) hE0
  have hΦs (z) : Φ (reverseCollision z) = -1 * Φ z := by
    have e₁ : ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ := norm_direction_scaled _ _
    have e₂ : X (reverseCollision z).1 = X z.1 := h₄ z.1.1 z.1.2 _ (norm_direction_scaled _ _)
    simp only [Φ,e₁,e₂,reverse_jump]
    ring
  obtain ⟨i₁,e₁⟩ := h.rate_int n hΦm hΦb hu
  obtain ⟨i₂,e₂⟩ := h.rate_swap n hΦm hΦb hu hΦs (by norm_num)
  have he : (fun z => β n (impact z) * Φ z * (incoming u z - outgoing u z)) = fun z =>
      β n (impact z) * Φ z * incoming u z - β n (impact z) * Φ z * outgoing u z := by
    funext z
    ring
  change Integrable (fun z => β n (impact z) * Φ z * (incoming u z - outgoing u z)) collisionLaw ∧
    (∫ z, β n (impact z) * Φ z * (incoming u z - outgoing u z) ∂collisionLaw) = _
  rw [he]
  refine ⟨i₁.sub i₂,?_⟩
  rw [integral_sub i₁ i₂,e₂,e₁]
  have e₃ (p : Pair) : (∫ σ, β n (angle p.2 σ) * Φ (p,σ) ∂sphereLaw) = cutMean γ β φ X n p := by
    rw [cutMean,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [Φ]
    ring
  simp only [e₃]
  ring

end Graze

end Kinetic
end
