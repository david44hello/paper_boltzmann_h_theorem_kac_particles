module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutChainCost
public import Kinetic.UniqueRate

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut.Link

/-! The work of one rotation converges when the width tends to zero, for weights `|k|^γ` with `0 ≤ γ ≤ 1`. -/

/-! ### The kernel near small relative velocities -/

theorem rel_scale_free {s : ℝ} (hs : 0 < s) {y : Vel} (hy : 0 < ‖y‖) :
    gRel s y ≤ 2 * (Real.pi * ‖y‖^2) ^ (-3/2 : ℝ) := by
  let q := ‖y‖^2 / (4*s^2)
  have hq : 0 < q := by simp only [q]; positivity
  have hpy : 0 < Real.pi * ‖y‖^2 := by positivity
  have e : 4 * Real.pi * s^2 = (Real.pi * ‖y‖^2) * q⁻¹ := by
    simp only [q]; field_simp
  have h₁ : q ^ (3/2:ℝ) ≤ 2 * Real.exp q := by
    have h₂ := Real.quadratic_le_exp_of_nonneg hq.le
    rcases le_total q 1 with h | h
    · have := Real.rpow_le_one hq.le h (show (0:ℝ) ≤ 3/2 by norm_num)
      nlinarith [sq_nonneg q]
    · have h₃ := Real.rpow_le_rpow_of_exponent_le h (show (3/2:ℝ) ≤ 2 by norm_num)
      rw [Real.rpow_two] at h₃
      nlinarith
  have h₄ : (q⁻¹) ^ (-3/2:ℝ) = q ^ (3/2:ℝ) := by
    rw [Real.inv_rpow hq.le,← Real.rpow_neg hq.le]; norm_num
  have h₅ : gRel s y = (Real.pi * ‖y‖^2) ^ (-3/2:ℝ) * (q ^ (3/2:ℝ) * Real.exp (-q)) := by
    unfold gRel
    rw [e,Real.mul_rpow hpy.le (by positivity),h₄,mul_assoc]
    congr 3
    simp only [q]; ring
  rw [h₅]
  have h₆ : q ^ (3/2:ℝ) * Real.exp (-q) ≤ 2 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos q)]
    exact h₁
  calc _ ≤ (Real.pi * ‖y‖^2) ^ (-3/2:ℝ) * 2 := by gcongr
    _ = _ := by ring

theorem rel_moment {δ : ℝ} (hd : 0 < δ) (y : Vel) : gRel δ y * ‖y‖ ≤ 16 * δ * gRel (2*δ) y := by
  let t := ‖y‖/δ
  have ht : 0 ≤ t := by simp only [t]; positivity
  have hc : (4 * Real.pi * (2*δ)^2) ^ (-3/2:ℝ) = (4 * Real.pi * δ^2) ^ (-3/2:ℝ) / 8 := by
    rw [show 4 * Real.pi * (2*δ)^2 = (4 * Real.pi * δ^2) * 4 by ring,Real.mul_rpow (by positivity) (by norm_num)]
    have : (4:ℝ) ^ (-3/2:ℝ) = 1/8 := by
      rw [show (4:ℝ) = 2^(2:ℝ) by norm_num,← Real.rpow_mul (by norm_num)]
      norm_num
    rw [this]; ring
  have h₁ : t * Real.exp (-‖y‖^2/(4*δ^2)) ≤ 2 * Real.exp (-‖y‖^2/(4*(2*δ)^2)) := by
    have e₁ : -‖y‖^2/(4*δ^2) = -(t^2/16) - 3*t^2/16 := by simp only [t]; field_simp; ring
    have e₂ : -‖y‖^2/(4*(2*δ)^2) = -(t^2/16) := by simp only [t]; field_simp; ring
    rw [e₁,e₂,sub_eq_add_neg,Real.exp_add,mul_left_comm,mul_comm 2]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have := Real.add_one_le_exp (3*t^2/16)
    nlinarith [sq_nonneg (3*t-4)]
  have ey : ‖y‖ = δ*t := by simp only [t]; field_simp
  have hA : 0 ≤ (4 * Real.pi * δ^2) ^ (-3/2:ℝ) := by positivity
  calc gRel δ y * ‖y‖ = (4 * Real.pi * δ^2) ^ (-3/2:ℝ) * δ * (t * Real.exp (-‖y‖^2/(4*δ^2))) := by
        unfold gRel; nth_rewrite 2 [ey]; ring
    _ ≤ (4 * Real.pi * δ^2) ^ (-3/2:ℝ) * δ * (2 * Real.exp (-‖y‖^2/(4*(2*δ)^2))) := by gcongr
    _ = _ := by unfold gRel; rw [hc]; ring

/-- The mass of the kernel with the weight `1/|k|`, seen from a pair with a relative velocity at least `r`. -/
theorem kernel_column {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ, 0 < δ → ∀ z : Pair, r ≤ ‖z.2‖ →
    (∫⁻ x : Pair, ENNReal.ofReal (‖x.2‖ ^ (-1:ℝ) * scaledPair δ 2 (x-z))) ≤ ENNReal.ofReal C := by
  let c₀ := 2 * (Real.pi * (r/2)^2) ^ (-3/2 : ℝ)
  have hc₀ : 0 ≤ c₀ := by simp only [c₀]; positivity
  let P : Vel → ℝ := (Metric.ball (0:Vel) 1).indicator fun k => ‖k‖ ^ (-1:ℝ)
  have hPi : Integrable P := (integrable_indicator_iff measurableSet_ball).mpr (Unique.power_ball (by norm_num))
  have hP0 (k) : 0 ≤ P k := indicator_nonneg (fun _ _ => by positivity) k
  have hPm : Measurable P := Measurable.indicator (by fun_prop) measurableSet_ball
  refine ⟨2/r + c₀ * ∫ k, P k,add_nonneg (by positivity) (mul_nonneg hc₀ (integral_nonneg hP0)),fun δ hd z hz => ?_⟩
  have h2 : 0 < 2*δ := by positivity
  let gc (c : Vel) := gCenter δ (c - z.1)
  have hgc : Measurable gc := by simp only [gc]; unfold gCenter; fun_prop
  have hgc0 (c) : 0 ≤ gc c := (center_bound hd _).1.le
  have hgu : (∫⁻ c, ENNReal.ofReal (gc c)) = 1 := by
    have h := gaussianKernel_unit hd h2 (fun _ => 0) z
    have hs := (scaled_normalized hd (show (0:ℝ) < 2 by norm_num))
    have h₁ : (∫⁻ x : Pair, ENNReal.ofReal (scaledPair δ 2 x)) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hs.1 (ae_of_all _ fun x => wide_nonneg hd x),hs.2,ENNReal.ofReal_one]
    have h₂ : (∫⁻ x : Pair, ENNReal.ofReal (scaledPair δ 2 x)) =
        (∫⁻ c, ENNReal.ofReal (gCenter δ c)) * ∫⁻ k, ENNReal.ofReal (gRel (2*δ) k) := by
      rw [← lintegral_prod_mul (by unfold gCenter; fun_prop) (by unfold gRel; fun_prop)]
      refine lintegral_congr fun x => ?_
      rw [scaledPair,ENNReal.ofReal_mul (center_bound hd _).1.le]
    have h₃ : (∫⁻ k, ENNReal.ofReal (gRel (2*δ) k)) = 1 := by
      obtain ⟨a,b⟩ := relative_real_unit h2
      rw [← ofReal_integral_eq_lintegral_ofReal a (ae_of_all _ fun x => (rel_bound h2 x).1.le),b,ENNReal.ofReal_one]
    rw [h₁,h₃,mul_one] at h₂
    simp only [gc]
    rw [lintegral_sub_right_eq_self (fun c => ENNReal.ofReal (gCenter δ c)) z.1]
    exact h₂.symm
  have hs1 : (∫⁻ x : Pair, ENNReal.ofReal (scaledPair δ 2 (x-z))) = 1 := by
    letI := pair_haar
    have hs := (scaled_normalized hd (show (0:ℝ) < 2 by norm_num))
    rw [lintegral_sub_right_eq_self (fun x : Pair => ENNReal.ofReal (scaledPair δ 2 x)) z,
      ← ofReal_integral_eq_lintegral_ofReal hs.1 (ae_of_all _ fun x => wide_nonneg hd x),hs.2,ENNReal.ofReal_one]
  have hpt (x : Pair) : ENNReal.ofReal (‖x.2‖ ^ (-1:ℝ) * scaledPair δ 2 (x-z)) ≤
      ENNReal.ofReal (2/r) * ENNReal.ofReal (scaledPair δ 2 (x-z)) +
        ENNReal.ofReal c₀ * (ENNReal.ofReal (gc x.1) * ENNReal.ofReal (P x.2)) := by
    have hS := wide_nonneg hd (x-z)
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (hgc0 _),← ENNReal.ofReal_mul hc₀,
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg hc₀ (mul_nonneg (hgc0 _) (hP0 _)))]
    apply ENNReal.ofReal_le_ofReal
    rcases le_or_gt (r/2) ‖x.2‖ with h | h
    · have h₁ : ‖x.2‖ ^ (-1:ℝ) ≤ 2/r := by
        rw [Real.rpow_neg_one,show 2/r = (r/2)⁻¹ by field_simp]
        exact inv_anti₀ (by positivity) h
      have := mul_nonneg hc₀ (mul_nonneg (hgc0 x.1) (hP0 x.2))
      have := mul_le_mul_of_nonneg_right h₁ hS
      linarith
    · have hb : x.2 ∈ Metric.ball (0:Vel) 1 := by rw [mem_ball_zero_iff]; linarith
      have hPx : P x.2 = ‖x.2‖ ^ (-1:ℝ) := indicator_of_mem hb _
      have hy : r/2 ≤ ‖x.2 - z.2‖ := by
        have := norm_sub_norm_le z.2 x.2
        rw [norm_sub_rev] at this
        linarith
      have hy0 : 0 < ‖x.2 - z.2‖ := by linarith
      have h₁ : gRel (2*δ) (x.2-z.2) ≤ c₀ := by
        refine (rel_scale_free h2 hy0).trans ?_
        simp only [c₀]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
      have h₂ : scaledPair δ 2 (x-z) ≤ gc x.1 * c₀ := by
        change gCenter δ (x-z).1 * gRel (2*δ) (x-z).2 ≤ _
        exact mul_le_mul_of_nonneg_left h₁ (hgc0 _)
      have h₃ : 0 ≤ 2/r * scaledPair δ 2 (x-z) := by positivity
      have h₄ : 0 ≤ ‖x.2‖ ^ (-1:ℝ) := by positivity
      calc _ ≤ ‖x.2‖ ^ (-1:ℝ) * (gc x.1 * c₀) := mul_le_mul_of_nonneg_left h₂ h₄
        _ = c₀ * (gc x.1 * P x.2) := by rw [hPx]; ring
        _ ≤ _ := by linarith
  refine (lintegral_mono hpt).trans ?_
  have hsm : Measurable fun x : Pair => scaledPair δ 2 (x-z) := by unfold scaledPair gCenter gRel; fun_prop
  have hgp : Measurable fun x : Pair => ENNReal.ofReal (gc x.1) * ENNReal.ofReal (P x.2) :=
    ((hgc.comp measurable_fst).ennreal_ofReal).mul ((hPm.comp measurable_snd).ennreal_ofReal)
  rw [lintegral_add_left (hsm.ennreal_ofReal.const_mul _),lintegral_const_mul _ hsm.ennreal_ofReal,hs1,mul_one,
    lintegral_const_mul _ hgp]
  have hpr : (∫⁻ x : Pair, ENNReal.ofReal (gc x.1) * ENNReal.ofReal (P x.2)) =
      (∫⁻ c, ENNReal.ofReal (gc c)) * ∫⁻ k, ENNReal.ofReal (P k) :=
    lintegral_prod_mul hgc.ennreal_ofReal.aemeasurable hPm.ennreal_ofReal.aemeasurable
  rw [hpr,hgu,one_mul,← ofReal_integral_eq_lintegral_ofReal hPi (ae_of_all _ hP0),← ENNReal.ofReal_mul hc₀,
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg hc₀ (integral_nonneg hP0))]

/-- The part of the majorant that vanishes in the limit. -/
def extra (δ : ℝ) (A : Pair → ℝ) (x : Pair) : ℝ := 16 * δ * (‖x.2‖ ^ (-1:ℝ) * widen δ A x)

theorem widen_meas {A : Pair → ℝ} (hm : Measurable A) (δ : ℝ) : Measurable (widen δ A) := by
  have h : Measurable (fun p : Pair × Pair => scaledPair δ 2 (p.1-p.2) * A p.2) := by
    unfold scaledPair gCenter gRel
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem extra_small {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) {A : Pair → ℝ} (hA : Integrable A) (hm : Measurable A)
    (h0 : ∀ z, 0 ≤ A z) (hz : ∀ z, ‖z.2‖ < r → A z = 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ, 0 < δ →
      Integrable (extra δ A) ∧ (∫ x, |extra δ A x|) ≤ C * δ := by
  obtain ⟨C,hC,hc⟩ := kernel_column hr hr'
  have hI : 0 ≤ ∫ z, A z := integral_nonneg h0
  refine ⟨16*(C * ∫ z, A z),by positivity,fun δ hd => ?_⟩
  have hw0 (x) : 0 ≤ widen δ A x := integral_nonneg fun z => mul_nonneg (wide_nonneg hd _) (h0 z)
  have he0 (x) : 0 ≤ extra δ A x := by unfold extra; have := hw0 x; positivity
  have hem : Measurable (extra δ A) := by
    have := widen_meas hm δ
    unfold extra
    fun_prop
  have hl : (∫⁻ x, ENNReal.ofReal (extra δ A x)) ≤ ENNReal.ofReal (16*(C * ∫ z, A z) * δ) := by
    have hpt (x : Pair) : ENNReal.ofReal (extra δ A x) = ∫⁻ z, ENNReal.ofReal (16*δ) *
        (ENNReal.ofReal (‖x.2‖ ^ (-1:ℝ) * scaledPair δ 2 (x-z)) * ENNReal.ofReal (A z)) := by
      have hi := ((wide_integrable hd hA x).const_mul (‖x.2‖ ^ (-1:ℝ))).const_mul (16*δ)
      have e : extra δ A x = ∫ z, 16*δ * (‖x.2‖ ^ (-1:ℝ) * (scaledPair δ 2 (x-z) * A z)) := by
        unfold extra widen
        rw [integral_const_mul,integral_const_mul]
      rw [e,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => by
        have := wide_nonneg hd (x-z); have := h0 z; positivity)]
      refine lintegral_congr fun z => ?_
      have h₁ := wide_nonneg hd (x-z)
      rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    simp_rw [hpt]
    have hjm : Measurable fun p : Pair × Pair => ENNReal.ofReal (16*δ) *
        (ENNReal.ofReal (‖p.1.2‖ ^ (-1:ℝ) * scaledPair δ 2 (p.1-p.2)) * ENNReal.ofReal (A p.2)) := by
      unfold scaledPair gCenter gRel
      fun_prop
    rw [lintegral_lintegral_swap hjm.aemeasurable]
    have hstep (z : Pair) : (∫⁻ x : Pair, ENNReal.ofReal (16*δ) *
        (ENNReal.ofReal (‖x.2‖ ^ (-1:ℝ) * scaledPair δ 2 (x-z)) * ENNReal.ofReal (A z))) ≤
        ENNReal.ofReal (16*δ) * (ENNReal.ofReal C * ENNReal.ofReal (A z)) := by
      have hkm : Measurable fun x : Pair => ENNReal.ofReal (‖x.2‖ ^ (-1:ℝ) * scaledPair δ 2 (x-z)) := by
        unfold scaledPair gCenter gRel
        fun_prop
      rw [lintegral_const_mul _ (hkm.mul_const _),lintegral_mul_const _ hkm]
      rcases lt_or_ge ‖z.2‖ r with h | h
      · rw [hz z h]; simp
      · gcongr
        exact hc δ hd z h
    refine (lintegral_mono hstep).trans (le_of_eq ?_)
    rw [lintegral_const_mul _ (hm.ennreal_ofReal.const_mul _),lintegral_const_mul _ hm.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hA (ae_of_all _ h0),← ENNReal.ofReal_mul hC,← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hi : Integrable (extra δ A) := by
    refine ⟨hem.aestronglyMeasurable,?_⟩
    refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) (hl.trans_lt ENNReal.ofReal_lt_top)
    rw [Real.enorm_eq_ofReal (he0 x)]
  refine ⟨hi,?_⟩
  simp_rw [abs_of_nonneg (he0 _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ he0)] at hl
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hl

/-! ### The limit -/

section
variable {γ B K ρ : ℝ} {w : Vel → ℝ} {F U : Pair → ℝ} {R : Vel ≃ₗᵢ[ℝ] Vel}

theorem weight_ratio (hw : PowerWeight (-γ) B w) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {k h : Vel} (hk : 0 < ‖k‖) (hh : 0 < ‖h‖) :
    w h ≤ w k * (B^2 * (1 + ‖k‖ ^ (-1:ℝ) * ‖k-h‖)) := by
  have hB := zero_le_one.trans hw.one_le
  have h₁ := hw.upper h hh
  have h₂ := hw.lower k hk
  rw [neg_neg] at h₁ h₂
  let y := 1 + ‖k‖ ^ (-1:ℝ) * ‖k-h‖
  have hy : 1 ≤ y := le_add_of_nonneg_right (by positivity)
  have h₃ : ‖h‖ ≤ ‖k‖ * y := by
    have h₄ : ‖h‖ ≤ ‖k‖ + ‖k-h‖ := by
      have := norm_sub_norm_le h k
      rw [norm_sub_rev] at this
      linarith
    have h₅ : ‖k‖ * y = ‖k‖ + ‖k-h‖ := by
      simp only [y]
      rw [Real.rpow_neg_one,mul_add,mul_one,mul_inv_cancel_left₀ hk.ne']
    rw [h₅]; exact h₄
  have h₆ : ‖h‖^γ ≤ ‖k‖^γ * y := by
    refine (Real.rpow_le_rpow (norm_nonneg _) h₃ h0).trans ?_
    rw [Real.mul_rpow hk.le (zero_le_one.trans hy)]
    gcongr
    exact (Real.rpow_le_rpow_of_exponent_le hy h1).trans_eq (Real.rpow_one y)
  calc w h ≤ B * ‖h‖^γ := h₁
    _ ≤ B * (‖k‖^γ * y) := by gcongr
    _ ≤ B * ((B * w k) * y) := by gcongr
    _ = _ := by simp only [y]; ring

/-- The moving majorant of the action. -/
def moving (B δ : ℝ) (A : Pair → ℝ) (x : Pair) : ℝ := B^2 * (pairSmoothed δ A x + extra δ A x)

theorem moving_nn {δ : ℝ} (hd : 0 < δ) {A : Pair → ℝ} (h0 : ∀ z, 0 ≤ A z) (x : Pair) : 0 ≤ moving B δ A x := by
  have h₁ := smoothPair_nonneg h0 hd x
  have h₂ : 0 ≤ widen δ A x := integral_nonneg fun z => mul_nonneg (wide_nonneg hd _) (h0 z)
  unfold moving extra
  positivity

theorem far_square (hw : PowerWeight (-γ) B w) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {δ : ℝ} (hd : 0 < δ)
    (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (hU : Measurable U)
    (hfin : rotA R w F U < ⊤) (x : Pair) (hk : 0 < ‖x.2‖) :
    (pairSmoothed δ U x)^2 ≤ (w x.2 * localMean R (pairSmoothed δ F) x) * moving B δ (actionField R w F U) x := by
  obtain ⟨ht,hi⟩ := real_action hm hU hw.measurable hfin
  let A := actionField R w F U
  have hA0 (z) : 0 ≤ A z := ENNReal.toReal_nonneg
  have hB := zero_le_one.trans hw.one_le
  obtain ⟨hm',hj⟩ := mean_smoothing hd hf hm hp he R x.1 x.2
  have hwk := hw.pos hk
  -- the integrand that dominates
  let D (z : Pair) := w x.2 * B^2 * (smoothWeight δ x.1 x.2 z * A z + 16*δ*‖x.2‖ ^ (-1:ℝ) * (scaledPair δ 2 (x-z) * A z))
  have i₁ : Integrable fun z => smoothWeight δ x.1 x.2 z * A z := pair_integrable hi hd x.1 x.2 false
  have i₂ : Integrable fun z => scaledPair δ 2 (x-z) * A z := wide_integrable hd hi x
  have hDi : Integrable D := (i₁.add (i₂.const_mul _)).const_mul _
  have hDe : (∫ z, D z) = w x.2 * moving B δ A x := by
    simp only [D]
    rw [integral_const_mul,integral_add i₁ (i₂.const_mul _),integral_const_mul]
    unfold moving extra widen
    change w x.2 * B^2 * (pairSmoothed δ A x + _) = _
    ring
  have hle : ∀ᵐ z, smoothWeight δ x.1 x.2 z * (w z.2 * A z) ≤ D z := by
    filter_upwards [pair_norm_pos] with z hz
    have h₁ := weight_ratio hw h0 h1 hk hz
    have h₂ := (smoothWeight_pos hd x.1 x.2 z).le
    have h₃ : smoothWeight δ x.1 x.2 z * ‖x.2-z.2‖ ≤ 16*δ*scaledPair δ 2 (x-z) := by
      change gCenter δ (x.1-z.1) * gRel δ (x.2-z.2) * _ ≤ 16*δ*(gCenter δ (x.1-z.1) * gRel (2*δ) (x.2-z.2))
      have := mul_le_mul_of_nonneg_left (rel_moment hd (x.2-z.2)) (center_bound hd (x.1-z.1)).1.le
      linarith
    have hn : 0 ≤ ‖x.2‖ ^ (-1:ℝ) := by positivity
    calc _ ≤ smoothWeight δ x.1 x.2 z * ((w x.2 * (B^2 * (1 + ‖x.2‖ ^ (-1:ℝ) * ‖x.2-z.2‖))) * A z) := by
          gcongr; exact hA0 z
      _ = w x.2 * B^2 * (smoothWeight δ x.1 x.2 z * A z + ‖x.2‖ ^ (-1:ℝ) * (smoothWeight δ x.1 x.2 z * ‖x.2-z.2‖) * A z) := by ring
      _ ≤ w x.2 * B^2 * (smoothWeight δ x.1 x.2 z * A z + ‖x.2‖ ^ (-1:ℝ) * (16*δ*scaledPair δ 2 (x-z)) * A z) := by
          gcongr; exact hA0 z
      _ = D z := by simp only [D]; ring
  have hd₀ : ∀ᵐ z : Pair, 0 ≤ smoothWeight δ x.1 x.2 z * (w z.2 * A z) := by
    filter_upwards [pair_norm_pos] with z hz
    exact mul_nonneg (smoothWeight_pos hd _ _ z).le (mul_nonneg (hw.pos hz).le (hA0 z))
  have hAm : Measurable A := (measurable_actionDensity hm hU hw.measurable R).ennreal_toReal
  have hdi : Integrable fun z => smoothWeight δ x.1 x.2 z * (w z.2 * A z) := by
    refine hDi.mono' ((measurable_smoothWeight δ x.1 x.2).mul ((hw.measurable.comp measurable_snd).mul hAm)).aestronglyMeasurable ?_
    filter_upwards [hle,hd₀] with z h₁ h₂
    rwa [Real.norm_of_nonneg h₂]
  have h := weighted_cs (u := fun z => smoothWeight δ x.1 x.2 z * U z) hm' hdi
    (ae_of_all _ fun z => mul_nonneg (smoothWeight_pos hd _ _ z).le (mean_nonneg (hp _) (hp _))) hd₀
    ((measurable_smoothWeight δ x.1 x.2).mul hU).aestronglyMeasurable (by
      filter_upwards [ht,pair_norm_pos] with z hz hk'
      have := action_factor (p := smoothWeight δ x.1 x.2 z) (hw.pos hk').le (hp z) (hp (turn R z)) hz
      refine this.le.trans (le_of_eq ?_)
      simp only [A,actionField,actionDensity,localMean]
      ring) hj
  have h₁ : (∫ z, smoothWeight δ x.1 x.2 z * (w z.2 * A z)) ≤ w x.2 * moving B δ A x := by
    rw [← hDe]; exact integral_mono_ae hdi hDi hle
  have hM0 : 0 ≤ localMean R (pairSmoothed δ F) x :=
    mean_nonneg (smoothPair_nonneg hp hd x) (smoothPair_nonneg hp hd (turn R x))
  refine h.2.trans ((mul_le_mul_of_nonneg_left h₁ hM0).trans (le_of_eq ?_))
  simp only [A]
  ring

theorem smooth_bound (hw : PowerWeight (-γ) B w) {δ : ℝ} (hd : 0 < δ) (hact : Acts K δ R w F)
    (hdiss : rotD R w (pairSmoothed δ F) ≤ ENNReal.ofReal K * rotD R w F) (hK : 0 ≤ K)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (hU : Measurable U) (hfin : rotA R w F U < ⊤) (hD : rotD R w F < ⊤) :
    Integrable (smoothedPairing δ R F U) ∧
    (∫ z, |smoothedPairing δ R F U z|)^2 ≤ K * (rotA R w F U).toReal * (K * (rotD R w F).toReal) := by
  have h := rotation_work_bound (smoothPair_meas hm δ) (smoothFlux_meas hU δ)
    (smoothPair_nonneg hp hd) hw.measurable (pair_norm_pos.mono fun _ hz => (hw.pos hz).le)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD) (hact U hU hfin) hdiss
  rwa [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hK] at h

theorem far_limit (hw : PowerWeight (-γ) B w) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hK : 0 ≤ K)
    (hact : ∀ δ, 0 < δ → δ ≤ 1 → Acts K δ R w F)
    (hdiss : ∀ δ, 0 < δ → δ ≤ 1 → rotD R w (pairSmoothed δ F) ≤ ENNReal.ofReal K * rotD R w F)
    (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F)
    (hU : Measurable U) (hfin : rotA R w F U < ⊤) (hD : rotD R w F < ⊤) {r : ℝ} (hr : 0 < r)
    (ho : ∀ s, 0 < s → Integrable (outerFlux s U))
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd1 : ∀ n, d n ≤ 1) (hdr : ∀ n, d n ≤ r) (ht : Tendsto d atTop (𝓝 0))
    (h₁ : ∀ᵐ z, Tendsto (fun n => pairSmoothed (d n) F z) atTop (𝓝 (F z)))
    (h₂ : ∀ᵐ z, Tendsto (fun n => pairSmoothed (d n) (outerFlux r U) z) atTop (𝓝 (outerFlux r U z))) :
    Tendsto (fun n => smoothWork (d n) R F (outerFlux r U)) atTop (𝓝 (rotationWork R F (outerFlux r U))) := by
  let V := outerFlux r U
  have hv : Measurable V := outerFlux_measurable hU r
  have hv' : rotA R w F V < ⊤ := (cut_action r U F w R).2.trans_lt hfin
  let A := actionField R w F V
  have hA0 (z) : 0 ≤ A z := ENNReal.toReal_nonneg
  have hAi : Integrable A := (real_action hm hv hw.measurable hv').2
  have hAm : Measurable A := (measurable_actionDensity hm hv hw.measurable R).ennreal_toReal
  have hAz (z : Pair) (hz : ‖z.2‖ < min r 1) : A z = 0 := by
    have : V z = 0 := if_neg (not_le.mpr (hz.trans_le (min_le_left _ _)))
    simp [A,actionField,actionDensity,quadratic,this]
  obtain ⟨C,hC,hex⟩ := extra_small (lt_min hr zero_lt_one) (min_le_right _ _) hAi hAm hA0 hAz
  have hb := zero_lt_one.trans_le hw.one_le
  have heq (n) : smoothedPairing (d n) R F V = rotationPairing R (pairSmoothed (d n) F) (pairSmoothed (d n) V) := by
    funext x
    simp only [smoothedPairing,rotationPairing,pairSmoothed,Function.uncurry,V,
      (cut_smoothing (hdr n) (hd n) (ho _ (hd n)) (ho _ hr) x.1 x.2).1]
  have hmi (n) : Integrable (moving B (d n) A) :=
    ((smoothed_pair_mass (hd n) hAi).1.add (hex _ (hd n)).1).const_mul _
  have hdm (n) : Integrable (dissipField R w (pairSmoothed (d n) F)) ∧
      (∫ z, dissipField R w (pairSmoothed (d n) F) z) ≤ K * (rotD R w F).toReal := by
    have hh := hdiss _ (hd n) (hd1 n)
    have ht := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := K)) hD
    obtain ⟨a,b⟩ := dissipField_integrable (smoothPair_meas hm (d n)) hw.measurable (hh.trans_lt ht)
    refine ⟨a,b.le.trans ?_⟩
    have := ENNReal.toReal_mono ht.ne hh
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hK] at this
  have hsup := action_support hw hp hm hv hv'
  have hfc : 0 < farConstant B := by unfold farConstant; positivity
  have hfar := far_pointwise hw hp hm hv hv' h₁ h₂
  refine pair_limit (f := fun n => smoothedPairing (d n) R F V) (F := rotationPairing R F V)
    (d := fun n => dissipField R w (pairSmoothed (d n) F)) (g := fun n => moving B (d n) A) (G := fun z => B^2 * A z)
    (fun n => (smooth_bound hw (hd n) (hact _ (hd n) (hd1 n)) (hdiss _ (hd n) (hd1 n)) hK hm hp hv hv' hD).1)
    (rotation_work_integrable hw hm hp hv hv' hD) hmi (hAi.const_mul _) (fun n => (hdm n).1)
    (fun n => moving_nn (hd n) hA0) (fun z => mul_nonneg (sq_nonneg _) (hA0 z)) (fun n z => ENNReal.toReal_nonneg)
    (mul_nonneg hK ENNReal.toReal_nonneg) (fun n => (hdm n).2) (fun n => ?_) ?_ ?_ ?_
  · rw [heq n]
    filter_upwards [pair_norm_pos] with x hk
    have hx := smoothPair_nonneg hp (hd n) x
    have hy := smoothPair_nonneg hp (hd n) (turn R x)
    have hM := moving_nn (B := B) (hd n) hA0 x
    have hq := quadratic_of_square (mul_nonneg (hw.pos hk).le (mean_nonneg hx hy)) hM
      (far_square hw h0 h1 (hd n) hf hm hp he hv hv' x hk)
    have hs := pairing_square (u := pairSmoothed (d n) V x) (hw.pos hk).le hx hy (hq.trans_lt ENNReal.ofReal_lt_top)
    refine hs.le.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hq
    rwa [ENNReal.toReal_ofReal hM] at this
  · filter_upwards [hsup] with z hz h
    refine hz.1 ?_
    rw [show actionField R w F V z = 0 from (mul_eq_zero.mp h).resolve_left (by positivity),mul_zero]
  · filter_upwards [hfar] with z hz h
    simp_rw [heq]
    exact hz (mul_ne_zero hfc.ne' (right_ne_zero_of_mul h))
  · have hl := (smoothPair_L1 hAi hAm hd ht).add (ht.const_mul C)
    rw [mul_zero,add_zero] at hl
    have hl' := hl.const_mul (B^2)
    rw [mul_zero] at hl'
    refine squeeze_zero (fun n => integral_nonneg fun z => abs_nonneg _) (fun n => ?_) hl'
    have i₁ : Integrable fun z => |pairSmoothed (d n) A z - A z| := ((smoothed_pair_mass (hd n) hAi).1.sub hAi).abs
    have i₂ : Integrable fun z => |extra (d n) A z| := (hex _ (hd n)).1.abs
    have h₃ : (∫ z, |moving B (d n) A z - B^2 * A z|) ≤
        ∫ z, B^2 * (|pairSmoothed (d n) A z - A z| + |extra (d n) A z|) := by
      refine integral_mono ((hmi n).sub (hAi.const_mul _)).abs ((i₁.add i₂).const_mul _) fun z => ?_
      have e : moving B (d n) A z - B^2 * A z = B^2 * ((pairSmoothed (d n) A z - A z) + extra (d n) A z) := by
        unfold moving; ring
      dsimp only
      rw [e,abs_mul,abs_of_nonneg (sq_nonneg B)]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg B)
    refine h₃.trans ?_
    rw [integral_const_mul,integral_add i₁ i₂]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hex _ (hd n)).2) (sq_nonneg B)

theorem far_limit_sub (hw : PowerWeight (-γ) B w) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hK : 0 ≤ K)
    (hact : ∀ δ, 0 < δ → δ ≤ 1 → Acts K δ R w F)
    (hdiss : ∀ δ, 0 < δ → δ ≤ 1 → rotD R w (pairSmoothed δ F) ≤ ENNReal.ofReal K * rotD R w F)
    (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F)
    (hU : Measurable U) (hfin : rotA R w F U < ⊤) (hD : rotD R w F < ⊤) {r : ℝ} (hr : 0 < r)
    (ho : ∀ s, 0 < s → Integrable (outerFlux s U))
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd1 : ∀ n, d n ≤ 1) (hdr : ∀ n, d n ≤ r) (ht : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => smoothWork (d n) R F (outerFlux r U)) atTop (𝓝 (rotationWork R F (outerFlux r U))) := by
  have hv := ho r hr
  have hv' := outerFlux_measurable hU r
  refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ,hφ,h₁⟩ := l1_ae_subseq (μ := volume) (fun n => (smoothed_pair_mass (hd (ns n)) hf).1) hf
    (smoothPair_L1 hf hm (fun n => hd (ns n)) (ht.comp hns))
  have ht' := (ht.comp hns).comp hφ.tendsto_atTop
  obtain ⟨ψ,hψ,h₂⟩ := l1_ae_subseq (μ := volume) (fun n => (smoothed_pair_mass (hd (ns (φ n))) hv).1) hv
    (smoothPair_L1 hv hv' (fun n => hd (ns (φ n))) ht')
  refine ⟨φ ∘ ψ,far_limit (d := fun n => d (ns (φ (ψ n)))) hw h0 h1 hK hact hdiss hf hm hp he hU hfin hD hr ho
    (fun _ => hd _) (fun _ => hd1 _) (fun _ => hdr _) (ht'.comp hψ.tendsto_atTop) ?_ h₂⟩
  filter_upwards [h₁] with z hz
  exact hz.comp hψ.tendsto_atTop

/-- The limit of the smoothed work, with the uniform bound. -/
theorem width_result (hw : PowerWeight (-γ) B w) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hK : 0 ≤ K)
    (hact : ∀ δ, 0 < δ → δ ≤ 1 → Acts K δ R w F)
    (hdiss : ∀ δ, 0 < δ → δ ≤ 1 → rotD R w (pairSmoothed δ F) ≤ ENNReal.ofReal K * rotD R w F)
    (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F)
    (hU : Measurable U) (hfin : rotA R w F U < ⊤) (hD : rotA R w F U = 0 ∨ rotD R w F < ⊤)
    (ho : ∀ s, 0 < s → Integrable (outerFlux s U))
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd1 : ∀ n, d n ≤ 1) (ht : Tendsto d atTop (𝓝 0)) :
    (∀ n, |smoothWork (d n) R F U|^2 ≤ (K*K) * (rotA R w F U).toReal * (rotD R w F).toReal) ∧
    Tendsto (fun n => smoothWork (d n) R F U) atTop (𝓝 (rotationWork R F U)) := by
  rcases hD with hz | hD
  · have hs (n) : smoothWork (d n) R F U = 0 := by
      have hn := hact _ (hd n) (hd1 n) U hU hfin
      rw [hz,mul_zero] at hn
      exact no_work_of_zero hw (smoothPair_meas hm _) (smoothPair_nonneg hp (hd n)) (smoothFlux_meas hU _) (nonpos_iff_eq_zero.mp hn)
    refine ⟨fun n => by simp [hs n,hz],?_⟩
    simp_rw [hs,no_work_of_zero hw hm hp hU hz]
    exact tendsto_const_nhds
  refine ⟨fun n => ?_,?_⟩
  · exact (abs_integral_sq _).trans ((smooth_bound hw (hd n) (hact _ (hd n) (hd1 n)) (hdiss _ (hd n) (hd1 n)) hK hm hp hU hfin hD).2.trans_eq (by ring))
  have ha0 := innerFlux_action_limit hm hU hw.measurable hfin ht
  let err (A : ℝ≥0∞) := workError B (rotD R w F) A + Real.sqrt (K * A.toReal * (K * (rotD R w F).toReal))
  have herr : Tendsto (fun m => err (rotA R w F (innerFlux (d m) U))) atTop (𝓝 0) := by
    have h₁ := workError_zero ha0 B (rotD R w F)
    have h₂ := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp ha0
    have h₃ := ((h₂.const_mul K).mul_const (K * (rotD R w F).toReal)).sqrt
    simp only [ENNReal.toReal_zero,mul_zero,zero_mul,Real.sqrt_zero] at h₃
    simpa [err,Function.comp_def] using h₁.add h₃
  refine truncate_pairing (fun m n => smoothWork (d n) R F (outerFlux (d m) U))
    (fun m => rotationWork R F (outerFlux (d m) U)) (fun m => err (rotA R w F (innerFlux (d m) U))) herr ?_ ?_
    (fun m => (cut_work_bound hw hm hp hU hfin hD _).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  · intro m
    let e : ℕ → ℝ := fun n => min (d n) (d m)
    have heq : e =ᶠ[atTop] d := by
      filter_upwards [ht.eventually (gt_mem_nhds (hd m))] with n hn
      exact min_eq_left hn.le
    have h := far_limit_sub (d := e) hw h0 h1 hK hact hdiss hf hm hp he hU hfin hD (hd m) ho
      (fun n => lt_min (hd n) (hd m)) (fun n => (min_le_left _ _).trans (hd1 n)) (fun n => min_le_right _ _) (ht.congr' heq.symm)
    exact h.congr' (heq.mono fun n hn => by rw [hn])
  · intro m
    filter_upwards [ht.eventually (gt_mem_nhds (hd m))] with n hn
    have hbnd (V) (hv : Measurable V) (hi : rotA R w F V < ⊤) :=
      smooth_bound hw (hd n) (hact _ (hd n) (hd1 n)) (hdiss _ (hd n) (hd1 n)) hK hm hp hv hi hD
    have hc := cut_action (d m) U F w R
    have g1 := hbnd U hU hfin
    have g2 := hbnd _ (outerFlux_measurable hU (d m)) (hc.2.trans_lt hfin)
    have g3 := hbnd _ (innerFlux_measurable hU (d m)) (hc.1.trans_lt hfin)
    have eq : smoothWork (d n) R F U - smoothWork (d n) R F (outerFlux (d m) U) = smoothWork (d n) R F (innerFlux (d m) U) := by
      unfold smoothWork
      rw [← integral_sub g1.1 g2.1]
      apply integral_congr_ae
      filter_upwards with z
      simp only [smoothedPairing,rotationPairing,Function.uncurry,
        (cut_smoothing hn.le (hd n) (ho _ (hd n)) (ho _ (hd m)) z.1 z.2).2,sub_mul]
    rw [eq]
    refine (sqrt_work_bound g3.2).trans (le_add_of_nonneg_left ?_)
    unfold workError
    positivity

end

end Kinetic.NoCut.Link
end
