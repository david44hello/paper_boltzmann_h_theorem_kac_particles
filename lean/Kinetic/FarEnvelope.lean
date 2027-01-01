module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RotationCutLimit
public import Kinetic.UnitGaussian

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def actionField (R : Vel ≃ₗᵢ[ℝ] Vel) (w : Vel → ℝ) (F U : Pair → ℝ) (z : Pair) : ℝ :=
  (actionDensity R w F U z).toReal

def dissipField (R : Vel ≃ₗᵢ[ℝ] Vel) (w : Vel → ℝ) (F : Pair → ℝ) (z : Pair) : ℝ :=
  (diss (w z.2) (F z) (F (turn R z))).toReal

def widen (δ : ℝ) (A : Pair → ℝ) (x : Pair) : ℝ :=
  ∫ z, scaledPair δ 2 (x-z) * A z

def farConstant (B : ℝ) : ℝ := 8 * B^2 * Real.exp 24

theorem wide_nonneg {δ : ℝ} (hd : 0 < δ) (x : Pair) : 0 ≤ scaledPair δ 2 x :=
  mul_nonneg (center_bound hd _).1.le (rel_bound (by positivity) _).1.le

theorem wide_integrable {δ : ℝ} (hd : 0 < δ) {A : Pair → ℝ}
    (hi : Integrable A) (x : Pair) :
    Integrable (fun z => scaledPair δ 2 (x-z) * A z) := by
  have hm : Measurable (fun z => scaledPair δ 2 (x-z)) := by
    unfold scaledPair gCenter gRel
    fun_prop
  have hδ : 0 < 2*δ := by positivity
  have hb (z : Pair) : ‖scaledPair δ 2 (x-z)‖ ≤
      (Real.pi * δ^2)^(-3/2:ℝ) * (4*Real.pi*(2*δ)^2)^(-3/2:ℝ) := by
    rw [Real.norm_of_nonneg (wide_nonneg hd _)]
    exact mul_le_mul (center_bound hd _).2 (rel_bound hδ _).2
      (rel_bound hδ _).1.le (by positivity)
  exact hi.bdd_mul hm.aestronglyMeasurable (ae_of_all _ hb)

theorem widen_real {δ : ℝ} (hd : 0 < δ) {A : Pair → ℝ≥0∞}
    (ha : Integrable (fun z => (A z).toReal)) (ht : ∀ᵐ z, A z < ⊤)
    {C : ℝ} (hc : 0 ≤ C) (x : Pair) :
    (∫⁻ z, gaussianKernel δ (2*δ) Prod.snd x z * (ENNReal.ofReal C * A z)) =
    ENNReal.ofReal (C * widen δ (fun z => (A z).toReal) x) := by
  have hi := (wide_integrable hd ha x).const_mul C
  have h0 (z : Pair) : 0 ≤ C * (scaledPair δ 2 (x-z) * (A z).toReal) :=
    mul_nonneg hc (mul_nonneg (wide_nonneg hd _) ENNReal.toReal_nonneg)
  unfold widen
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)]
  apply lintegral_congr_ae
  filter_upwards [ht] with z hz
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (wide_nonneg hd _), ENNReal.ofReal_toReal hz.ne]
  simp only [scaledPair, gaussianKernel, Prod.fst_sub, Prod.snd_sub,
    ENNReal.ofReal_mul (center_bound hd _).1.le]
  ac_rfl

theorem widen_L1 {δ : ℝ} (hd : 0 < δ) {A : Pair → ℝ≥0∞} (hm : Measurable A)
    (ha : (∫⁻ z, A z) < ⊤) :
    Integrable (widen δ (fun z => (A z).toReal)) := by
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable ha.ne
  have ht := ae_lt_top hm ha.ne
  have hw : Measurable (widen δ (fun z => (A z).toReal)) := by
    have h : Measurable (fun p : Pair × Pair => scaledPair δ 2 (p.1-p.2) * (A p.2).toReal) := by
      unfold scaledPair gCenter gRel
      fun_prop
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hh := gaussian_transfer hd (s := 2*δ) (by positivity) measurable_snd hm 1
  simp only [one_mul] at hh
  refine ⟨hw.aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt ?_ (hh.trans_lt ha)
  apply lintegral_mono
  intro x
  have hn : 0 ≤ widen δ (fun z => (A z).toReal) x :=
    integral_nonneg fun z => mul_nonneg (wide_nonneg hd _) ENNReal.toReal_nonneg
  have h := widen_real hd hi ht zero_le_one x
  simp only [ENNReal.ofReal_one, one_mul] at h
  dsimp only
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hn]
  exact h.symm.le

theorem far_envelope {δ a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    (ha : 0 < a) (hu : a ≤ 4) (hd : 0 < δ) {F U : Pair → ℝ} (hf : Integrable F)
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) (hU : Measurable U)
    {R : Vel ≃ₗᵢ[ℝ] Vel} (hfin : rotA R w F U < ⊤)
    (ho : outerFlux δ U = U) (x : Pair) (hk : 0 < ‖x.2‖) :
    (rotationPairing R (pairSmoothed δ F) (pairSmoothed δ U) x)^2 ≤
      (farConstant B * widen δ (actionField R w F U) x) *
        dissipField R w (pairSmoothed δ F) x := by
  have h := far_action hw ha hu hd hf hm hp he hU hfin x.1 x.2 hk
  have hc : 0 ≤ farConstant B := by unfold farConstant; positivity
  obtain ⟨ht, hi⟩ := real_action hm hU hw.measurable hfin
  rw [ho] at h
  replace h := h.trans_eq (widen_real hd hi ht hc x)
  have hx := smoothPair_nonneg hp hd x
  have hy := smoothPair_nonneg hp hd (turn R x)
  have hA : actionDensity R w (pairSmoothed δ F) (pairSmoothed δ U) x ≤
      ENNReal.ofReal (farConstant B * widen δ (actionField R w F U) x) := h
  have h0 : 0 ≤ widen δ (actionField R w F U) x :=
    integral_nonneg fun z => mul_nonneg (wide_nonneg hd _) ENNReal.toReal_nonneg
  have hs := pairing_square (u := pairSmoothed δ U x) (hw.pos hk).le hx hy
    (hA.trans_lt ENNReal.ofReal_lt_top)
  refine hs.le.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hA
  rw [ENNReal.toReal_ofReal (mul_nonneg hc h0)] at h'
  exact h'

end Kinetic
end
