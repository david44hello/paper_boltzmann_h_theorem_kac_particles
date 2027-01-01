module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacLaw
public import Kinetic.GrazingResult

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
open Weak

variable {n m : ℕ} {γ θ C N : ℝ} {b : ℝ → ℝ} {u : Vel} {φ : Fin m → Density} {ψ : (Fin m → ℝ) → ℝ}

/-- The kernel of the particles in the grazing limit. -/
def grazeKernel (γ N : ℝ) (b : ℝ → ℝ) : Kernel := fun k σ => min (‖k‖ ^ γ) N * b (angle k σ)

theorem graze_rate (γ N : ℝ) (b : ℝ → ℝ) (z : Collision) :
    rateAt (grazeKernel γ N b) z = min (‖z.1.2‖ ^ γ) N * b (impact z) := rfl

theorem graze_mild (γ : ℝ) (hN : 0 ≤ N) (hb : Measurable b) (h0 : ∀ θ, 0 ≤ b θ) (hc : ∃ C, ∀ θ, b θ ≤ C) :
    Mild (grazeKernel γ N b) := by
  obtain ⟨C,hC⟩ := hc
  have hk (k : Vel) : 0 ≤ min (‖k‖ ^ γ) N := le_min (Real.rpow_nonneg (norm_nonneg _) _) hN
  refine ⟨?_,fun k σ => mul_nonneg (hk k) (h0 _),⟨N*C,fun k σ => ?_⟩,fun z => ?_⟩
  · have hi : Measurable (fun p : Vel × Direction => impact (((0:Vel),p.1),p.2)) :=
      impact_meas.comp (by fun_prop)
    have hn : Measurable (fun p : Vel × Direction => ‖p.1‖^γ) := by fun_prop
    exact (hn.min measurable_const).mul (hb.comp hi)
  · exact mul_le_mul (min_le_right _ _) (hC _) (h0 _) hN
  · have hn : ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ := norm_direction_scaled _ _
    rw [graze_rate,graze_rate,hn,reverse_angle]

/-- Cauchy and Schwarz for the flux of the particles with any factor. -/
theorem flux_core {B : Kernel} (hB : Mild B) {Q : Law (n+2)} (hQ : SymmetricProb Q)
    {J : Collision × State n → ℝ} (hJ : Measurable J) (hD : productionN B Q < ⊤) {w : ℝ} (hw : 0 ≤ w)
    (hW : (∫⁻ q, ENNReal.ofReal (rateAt B q.1 * (J q)^2 * (before Q q + after Q q)) ∂fullLaw n) ≤
      ENNReal.ofReal w) :
    Integrable (fun q => rateAt B q.1 * (before Q q - after Q q) * J q) (fullLaw n) ∧
    (∫ q, |rateAt B q.1 * (before Q q - after Q q) * J q| ∂fullLaw n) ≤
      2 * Real.sqrt w * Real.sqrt (productionN B Q).toReal := by
  let D := productionN B Q
  have hrm : Measurable (fun q : Collision × State n => rateAt B q.1) :=
    hB.meas.comp (show Measurable (fun q : Collision × State n => (q.1.1.2,q.1.2)) by fun_prop)
  have hbm : Measurable (before Q) := hQ.1.comp coord_meas
  have ham : Measurable (after Q) := hQ.1.comp coord_after
  have hb0 (q) : 0 ≤ before Q q := hQ.2.1 _
  have ha0 (q) : 0 ≤ after Q q := hQ.2.1 _
  let E (q : Collision × State n) := diss (rateAt B q.1) (after Q q) (before Q q)
  let W (q : Collision × State n) := ENNReal.ofReal (rateAt B q.1 * (J q)^2 * (before Q q + after Q q))
  have hEm : Measurable E := measurable_diss hrm ham hbm
  have hWm : Measurable W := ((hrm.mul (hJ.pow_const 2)).mul (hbm.add ham)).ennreal_ofReal
  have hE : (∫⁻ q, E q ∂fullLaw n) = 4 * D := by
    unfold D
    rw [production_join hB.meas hQ.1,ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have hEf : (∫⁻ q, E q ∂fullLaw n) < ⊤ := by
    rw [hE]
    exact ENNReal.mul_lt_top (by norm_num) hD
  let I (q : Collision × State n) : ℝ := rateAt B q.1 * (before Q q - after Q q) * J q
  have hle : ∀ᵐ q ∂fullLaw n, ENNReal.ofReal |I q| ≤ (E q * W q) ^ (1/2:ℝ) := by
    filter_upwards [ae_lt_top hEm hEf.ne] with q hq
    have h₁ := flux_point (j := J q) (hB.nonneg q.1.1.2 q.1.2) (ha0 q) (hb0 q) hq
    have h₂ : |I q| = |rateAt B q.1 * (after Q q - before Q q) * J q| := by
      simp only [I]
      rw [← abs_neg]
      congr 1
      ring
    rw [h₂]
    refine h₁.trans (le_of_eq ?_)
    simp only [W,add_comm (after Q q) (before Q q)]
    rfl
  have hbd : (∫⁻ q, ENNReal.ofReal |I q| ∂fullLaw n) ≤ (4 * D * ENNReal.ofReal w) ^ (1/2:ℝ) := by
    refine (lintegral_mono_ae hle).trans ((root_product_lintegral hEm hWm).trans ?_)
    rw [hE]
    exact ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left hW (by positivity)) (by norm_num)
  have hfin : (4 * D * ENNReal.ofReal w) ^ (1/2:ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hD.ne) ENNReal.ofReal_ne_top)
  have hIm : Measurable I := (hrm.mul (hbm.sub ham)).mul hJ
  have hi : Integrable I (fullLaw n) := by
    refine ⟨hIm.aestronglyMeasurable,?_⟩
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

/-- The weight of a function of the pair that is not changed by a collision. -/
theorem weight_spread (hb : Measurable b) (h0 : ∀ θ, 0 ≤ b θ) {f : Pair → ℝ} (hf : Measurable f)
    (hf0 : ∀ p, 0 ≤ f p) (hfr : ∀ c k l : Vel, ‖l‖ = ‖k‖ → f (c,l) = f (c,k)) {Q : Law (n+2)}
    (hQ : SymmetricProb Q) {a w : ℝ} (ha : angularMoment b 2 ≤ ENNReal.ofReal a) (ha0 : 0 ≤ a)
    (hw : heavy f Q ≤ ENNReal.ofReal w) :
    (∫⁻ q, ENNReal.ofReal (impactCost b q.1 * f q.1.1 * (before Q q + after Q q)) ∂fullLaw n) ≤
      ENNReal.ofReal (2 * (a * w)) := by
  have hbm : Measurable (before Q) := hQ.1.comp coord_meas
  have hb0 (q) : 0 ≤ before Q q := hQ.2.1 _
  have ha0' (q) : 0 ≤ after Q q := hQ.2.1 _
  let G (q : Collision × State n) : ℝ≥0∞ := ENNReal.ofReal (impactCost b q.1) *
    (ENNReal.ofReal (f q.1.1) * ENNReal.ofReal (before Q q))
  have hGm : Measurable G := ((impactCost_meas hb).comp measurable_fst).ennreal_ofReal.mul
    ((hf.comp (by fun_prop)).ennreal_ofReal.mul hbm.ennreal_ofReal)
  have hGr (q : Collision × State n) : G (reverseCollision q.1,q.2) = ENNReal.ofReal (impactCost b q.1) *
      (ENNReal.ofReal (f q.1.1) * ENNReal.ofReal (after Q q)) := by
    have h₁ : f (reverseCollision q.1).1 = f q.1.1 := hfr q.1.1.1 q.1.1.2 _ (norm_direction_scaled _ _)
    simp only [G,h₁,impactCost,reverse_angle,before_reverse]
  have he (q : Collision × State n) : ENNReal.ofReal (impactCost b q.1 * f q.1.1 * (before Q q + after Q q)) =
      G q + G (reverseCollision q.1,q.2) := by
    rw [hGr]
    simp only [G]
    rw [← mul_add,← mul_add,← ENNReal.ofReal_add (hb0 q) (ha0' q),← ENNReal.ofReal_mul (hf0 _),
      ← ENNReal.ofReal_mul (impactCost_nonneg b _),mul_assoc]
  have h₁ : (∫⁻ q, G q ∂fullLaw n) = angularMoment b 2 * heavy f Q := by
    refine (angle_first (f := fun z => ENNReal.ofReal (impactCost b z)) (impactCost_meas hb).ennreal_ofReal
      (h := fun x => ENNReal.ofReal (f x.1) * ENNReal.ofReal (Q (join x.1 x.2)))
      ((hf.comp measurable_fst).ennreal_ofReal.mul (density_meas hQ.1))).trans ?_
    have hne : angularMoment b 2 ≠ ⊤ := (ha.trans_lt ENNReal.ofReal_lt_top).ne
    refine Eq.trans (lintegral_congr_ae ?_) (lintegral_const_mul' _ _ hne)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae pair_norm_pos] with x hx
    rw [impactCost_integral hb (fun θ _ => h0 θ) hx]
  have h₂ : (∫⁻ q, G (reverseCollision q.1,q.2) ∂fullLaw n) = angularMoment b 2 * heavy f Q :=
    (exchange_preserving.lintegral_comp hGm).trans h₁
  simp_rw [he]
  rw [lintegral_add_left hGm,h₁,h₂,← two_mul,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_mul ha0]
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  rw [h2]
  gcongr

/-- A family of functions of the pair that vanishes in the limit has small means, uniformly in the
number of the particles. -/
theorem sober_vanish (u : Vel) (hθ : 0 < θ) (C : ℝ) {F : ℕ → Pair → ℝ} (hF : ∀ M, Measurable (F M))
    (hgr : ∀ δ > 0, ∃ K, 0 ≤ K ∧ ∀ M p, F M p ≤ K + δ * ‖p.2‖^2)
    (hlim : ∀ᵐ p : Pair, Tendsto (fun M => F M p) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in atTop, ∀ (n : ℕ) (Q : Law (n+2)), Sober (maxwellian 1 u θ) C Q →
      heavy (F M) Q ≤ ENNReal.ofReal ε := by
  let g := maxwellian 1 u θ
  have hg : Admissible g := (maxwell_state u hθ).1
  have hδ : 0 < ε / (3*(4*|C|+1)) := by positivity
  obtain ⟨K,hK,h⟩ := hgr _ hδ
  obtain ⟨η,hη,hsmall⟩ := pair_small (u := u) hθ C (show 0 < ε/(3*(K+1)) by positivity)
  let A (M : ℕ) : Set Pair := {p | ε/3 < F M p}
  have hA (M) : MeasurableSet (A M) := measurableSet_lt measurable_const (hF M)
  have hl : Tendsto (fun M => ∫⁻ p in A M, ENNReal.ofReal (binaryDensity g p)) atTop (𝓝 0) := by
    have hm : Measurable (fun p => ENNReal.ofReal (binaryDensity g p)) := (binary_measurable hg.1).ennreal_ofReal
    have hfin : (∫⁻ p, ENNReal.ofReal (binaryDensity g p)) ≠ ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (binary_integrable hg.2.2.1) (ae_of_all _ (binary_nn hg))]
      exact ENNReal.ofReal_ne_top
    have := tendsto_lintegral_of_dominated_convergence (μ := (volume : Measure Pair))
      (F := fun M => (A M).indicator fun p => ENNReal.ofReal (binaryDensity g p)) (f := fun _ => 0)
      (fun p => ENNReal.ofReal (binaryDensity g p)) (fun M => hm.indicator (hA M))
      (fun M => ae_of_all _ fun p => indicator_le_self _ _ p) hfin (hlim.mono fun p hp => ?_)
    · simp only [lintegral_indicator (hA _),lintegral_zero] at this
      exact this
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hp.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with M hM
      rw [indicator_of_notMem]
      exact fun h' => lt_asymm h' hM
  filter_upwards [hl.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))] with M hM n Q hQ
  have hq := hsmall n Q hQ.sym hQ.level.1 (A M) (hA M) hM.le
  have hpt (p) : F M p ≤ (ε/3 + K * (A M).indicator (fun _ => 1) p) + ε / (3*(4*|C|+1)) * ‖p.2‖^2 := by
    by_cases hp : p ∈ A M
    · rw [indicator_of_mem hp]
      have := h M p
      linarith [show 0 < ε/3 by positivity]
    · rw [indicator_of_notMem hp]
      have h₁ : F M p ≤ ε/3 := le_of_not_gt hp
      have : 0 ≤ ε / (3*(4*|C|+1)) * ‖p.2‖^2 := by positivity
      linarith
  have hind : Measurable ((A M).indicator fun _ => (1:ℝ)) := measurable_const.indicator (hA M)
  have hi0 (p) : 0 ≤ (A M).indicator (fun _ => (1:ℝ)) p := indicator_nonneg (fun _ _ => zero_le_one) p
  refine (heavy_mono hpt Q).trans ?_
  have e₁ := heavy_add (F := fun p => ε/3 + K * (A M).indicator (fun _ => 1) p)
    (G := fun p => ε / (3*(4*|C|+1)) * ‖p.2‖^2) (measurable_const.add (hind.const_mul K))
    (fun p => add_nonneg (by positivity) (mul_nonneg hK (hi0 p))) (fun p => by positivity) hQ.sym.1
  have e₂ := heavy_add (F := fun _ => ε/3) (G := fun p => K * (A M).indicator (fun _ => 1) p)
    measurable_const (fun p => by positivity) (fun p => mul_nonneg hK (hi0 p)) hQ.sym.1
  rw [e₁,e₂,heavy_const hQ.sym,heavy_mul K hK,heavy_mul _ hδ.le]
  have h₂ : heavy ((A M).indicator fun _ => 1) Q ≤ ENNReal.ofReal (ε/(3*(K+1))) := by
    refine le_trans (le_of_eq ?_) hq
    unfold heavy
    rw [← lintegral_indicator ((hA M).prod MeasurableSet.univ)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x.1 ∈ A M
    · rw [indicator_of_mem hx,indicator_of_mem (show x ∈ A M ×ˢ univ from ⟨hx,mem_univ _⟩)]
      simp
    · rw [indicator_of_notMem hx,indicator_of_notMem (fun h' : x ∈ A M ×ˢ univ => hx h'.1)]
      simp
  have h₃ := heavy_square hQ
  calc ENNReal.ofReal (ε/3) + ENNReal.ofReal K * heavy ((A M).indicator fun _ => 1) Q +
        ENNReal.ofReal (ε / (3*(4*|C|+1))) * heavy (fun p => ‖p.2‖^2) Q
      ≤ ENNReal.ofReal (ε/3) + ENNReal.ofReal K * ENNReal.ofReal (ε/(3*(K+1))) +
        ENNReal.ofReal (ε / (3*(4*|C|+1))) * ENNReal.ofReal (4*|C|) :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (by positivity)))
          (mul_le_mul_of_nonneg_left (h₃.trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (le_abs_self C) (by norm_num)))) (by positivity))
    _ = ENNReal.ofReal (ε/3 + K * (ε/(3*(K+1))) + ε / (3*(4*|C|+1)) * (4*|C|)) := by
        rw [← ENNReal.ofReal_mul hK,← ENNReal.ofReal_mul hδ.le,← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        have k₁ : K * (ε/(3*(K+1))) ≤ ε/3 := by
          rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        have k₂ : ε / (3*(4*|C|+1)) * (4*|C|) ≤ ε/3 := by
          rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [abs_nonneg C]
        linarith

/-- A function with this growth has a bounded mean. -/
theorem sober_whole (C : ℝ) {F : Pair → ℝ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ p, F p ≤ K + 1 * ‖p.2‖^2)
    {g : Density} {Q : Law (n+2)} (hQ : Sober g C Q) : heavy F Q ≤ ENNReal.ofReal (K + 4*|C|) := by
  refine (heavy_mono h Q).trans ?_
  simp only [one_mul]
  rw [heavy_add measurable_const (fun _ => hK) (fun p => sq_nonneg _) hQ.sym.1,heavy_const hQ.sym,
    ENNReal.ofReal_add hK (by positivity)]
  exact add_le_add le_rfl ((heavy_square hQ).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (le_abs_self C) (by norm_num))))

/-- The weight of the relative speed for all tests together. -/
def burden (γ : ℝ) (B : Fin m → ℝ) (p : Pair) : ℝ := ∑ i, Graze.heavy γ (B i) p

theorem burden_nn (γ : ℝ) (B : Fin m → ℝ) (p : Pair) : 0 ≤ burden γ B p :=
  Finset.sum_nonneg fun i _ => Graze.heavy_nn γ (B i) p

theorem burden_meas (γ : ℝ) (B : Fin m → ℝ) : Measurable (burden γ B) :=
  Finset.measurable_sum _ fun i _ => Graze.heavy_meas γ (B i)

theorem burden_radial (γ : ℝ) (B : Fin m → ℝ) (c k l : Vel) (h : ‖l‖ = ‖k‖) : burden γ B (c,l) = burden γ B (c,k) := by
  simp only [burden,Graze.heavy,h]

theorem burden_growth (hl : -4 ≤ γ) (hu : γ < 0) (B : Fin m → ℝ) :
    ∀ δ > 0, ∃ K, 0 ≤ K ∧ ∀ p : Pair, burden γ B p ≤ K + δ * ‖p.2‖^2 := by
  intro δ hδ
  have hδ' : 0 < δ / (m+1) := by positivity
  choose K hK h using fun i => Graze.heavy_growth hl hu (B i) (δ/(m+1)) hδ'
  refine ⟨∑ i, K i,Finset.sum_nonneg fun i _ => hK i,fun p => ?_⟩
  refine (Finset.sum_le_sum fun i _ => h i p).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [mul_div_assoc',div_le_iff₀ (by positivity)]
  nlinarith

/-- The jumps at the rate of the grazing kernel, with one constant for all angular weights. -/
theorem leaps_cost (hφ : ∀ i, IsTest (φ i)) (γ : ℝ) : ∃ B : Fin m → ℝ, ∀ (N : ℝ) (b : ℝ → ℝ), (∀ θ, 0 ≤ b θ) →
    ∀ z, rateAt (grazeKernel γ N b) z * ‖leaps φ z‖^2 ≤ impactCost b z * burden γ B z.1 := by
  choose B hB hd hg using fun i => compact_test_bound (hφ i)
  refine ⟨B,fun N b h0 z => ?_⟩
  have h₁ : rateAt (grazeKernel γ N b) z ≤ rateAt (power γ b) z :=
    mul_le_mul (min_le_left _ _) (le_max_right _ _) (h0 _) (Real.rpow_nonneg (norm_nonneg _) _)
  calc rateAt (grazeKernel γ N b) z * ‖leaps φ z‖^2 ≤ rateAt (power γ b) z * ∑ i, (jump (φ i) z)^2 :=
        mul_le_mul h₁ (leaps_square z) (sq_nonneg _) (rate_nonneg _ _ _)
    _ = ∑ i, Transport.scaledJump γ b (φ i) z := by rw [Finset.mul_sum]; rfl
    _ ≤ ∑ i, impactCost b z * Graze.heavy γ (B i) z.1 :=
        Finset.sum_le_sum fun i _ => Graze.scaled_le (hφ i) (hB i) (hd i) (hg i) γ b z
    _ = _ := by rw [← Finset.mul_sum]; rfl

/-- The second angular moments of a grazing sequence of bounded functions have one bound. -/
theorem moments_bounded {b : ℕ → ℝ → ℝ} (h : grazes b) (hc : ∀ k, ∃ C, ∀ θ, b k θ ≤ C) :
    ∃ a, 0 ≤ a ∧ ∀ k, angularMoment (b k) 2 ≤ ENNReal.ofReal a := by
  have hfin (k) : angularMoment (b k) 2 < ⊤ := by
    obtain ⟨C,hC⟩ := hc k
    have hC0 : 0 ≤ C := ((h.1 k).2 0).trans (hC 0)
    have hle : angularMoment (b k) 2 ≤ ∫⁻ _ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (C * Real.pi^2) := by
      refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ENNReal.ofReal_le_ofReal ?_
      have h₁ : b k θ * θ^(2:ℝ) ≤ C * Real.pi^2 := by
        rw [Real.rpow_two]
        exact mul_le_mul (hC θ) (pow_le_pow_left₀ hθ.1.le hθ.2.le 2) (sq_nonneg _) hC0
      have h₂ := Real.sin_le_one θ
      have h₃ : 0 ≤ Real.sin θ := (Real.sin_pos_of_mem_Ioo hθ).le
      have h₄ : 0 ≤ C * Real.pi^2 := by positivity
      have h₅ := mul_le_mul h₁ h₂ h₃ h₄
      linarith
    refine hle.trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 (h.2.1.eventually (ge_mem_nhds (show (16:ℝ≥0∞) < 17 by norm_num)))
  refine ⟨17 + ∑ k ∈ Finset.range k₀, (angularMoment (b k) 2).toReal,by positivity,fun k => ?_⟩
  rw [← ENNReal.ofReal_toReal (hfin k).ne]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum : 0 ≤ ∑ k ∈ Finset.range k₀, (angularMoment (b k) 2).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  rcases lt_or_ge k k₀ with hk|hk
  · have := Finset.single_le_sum (f := fun k => (angularMoment (b k) 2).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_range.mpr hk)
    linarith
  · have := ENNReal.toReal_mono (by norm_num) (hk₀ k hk)
    norm_num at this
    linarith

/-- One bound for the whole current of a grazing kernel. -/
theorem graze_current (hl : -4 ≤ γ) (hu : γ < 0) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) (C : ℝ)
    {a : ℝ} (ha : 0 ≤ a) : ∃ A, 0 ≤ A ∧ ∀ (N : ℝ) (b : ℝ → ℝ), 0 ≤ N → Measurable b → (∀ θ, 0 ≤ b θ) →
      (∃ C, ∀ θ, b θ ≤ C) → angularMoment b 2 ≤ ENNReal.ofReal a → ∀ (n : ℕ) (g : Density) (Q : Law (n+2)),
      Sober g C Q → productionN (grazeKernel γ N b) Q < ⊤ →
      Integrable (fun q => rateAt (grazeKernel γ N b) q.1 * (before Q q - after Q q) * shift ψ φ q) (fullLaw n) ∧
      |current (grazeKernel γ N b) ψ φ univ Q| ≤
        A * Real.sqrt (productionN (grazeKernel γ N b) Q).toReal := by
  obtain ⟨M,hM,h⟩ := tests_bound hφ
  obtain ⟨A,hA,_,hA'⟩ := coarse_step hψ M
  obtain ⟨B,hB⟩ := leaps_cost hφ γ
  obtain ⟨K,hK,hgr⟩ := burden_growth hl hu B 1 zero_lt_one
  let w := A^2 * (2 * (a * (K + 4*|C|)))
  have hw : 0 ≤ w := by positivity
  refine ⟨Real.sqrt w,Real.sqrt_nonneg _,fun N b hN hbm h0 hc hmom n g Q hQ hD => ?_⟩
  have hmild := graze_mild γ hN hbm h0 hc
  have hW : (∫⁻ q, ENNReal.ofReal (rateAt (grazeKernel γ N b) q.1 * (shift ψ φ q)^2 *
      (before Q q + after Q q)) ∂fullLaw n) ≤ ENNReal.ofReal w := by
    have h₁ := weight_spread hbm h0 (burden_meas γ B) (burden_nn γ B) (burden_radial γ B) hQ.sym hmom ha
      (sober_whole C hK hgr hQ)
    have h₂ : ENNReal.ofReal w = ENNReal.ofReal (A^2) * ENNReal.ofReal (2 * (a * (K + 4*|C|))) :=
      ENNReal.ofReal_mul (sq_nonneg A)
    rw [h₂]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun q => ?_
    dsimp only
    rw [← ENNReal.ofReal_mul (sq_nonneg A)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₃ : 0 ≤ before Q q + after Q q := add_nonneg (hQ.sym.2.1 _) (hQ.sym.2.1 _)
    have h₄ : (shift ψ φ q)^2 ≤ A^2 * ‖leaps φ q.1‖^2 := by
      rw [← sq_abs,← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (shift_bound hM h hA' q) 2
    have h₅ : rateAt (grazeKernel γ N b) q.1 * (shift ψ φ q)^2 ≤ A^2 * (impactCost b q.1 * burden γ B q.1.1) := by
      calc rateAt (grazeKernel γ N b) q.1 * (shift ψ φ q)^2
          ≤ rateAt (grazeKernel γ N b) q.1 * (A^2 * ‖leaps φ q.1‖^2) :=
            mul_le_mul_of_nonneg_left h₄ (hmild.nonneg _ _)
        _ = A^2 * (rateAt (grazeKernel γ N b) q.1 * ‖leaps φ q.1‖^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hB N b h0 q.1) (sq_nonneg A)
    calc _ ≤ A^2 * (impactCost b q.1 * burden γ B q.1.1) * (before Q q + after Q q) :=
          mul_le_mul_of_nonneg_right h₅ h₃
      _ = _ := by ring
  obtain ⟨hi,hle⟩ := flux_core hmild hQ.sym (shift_meas hψ hφ) hD hw hW
  refine ⟨hi,?_⟩
  rw [current,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),div_le_iff₀ (by norm_num)]
  simp only [indicator_univ,one_mul]
  refine (abs_integral_le_integral_abs.trans hle).trans ?_
  have : 0 ≤ Real.sqrt w * Real.sqrt (productionN (grazeKernel γ N b) Q).toReal := by positivity
  nlinarith

/-- The functionals of the empirical measure are equicontinuous in the time, uniformly along a
grazing sequence and in the number of the particles. -/
theorem graze_modulus (hl : -4 ≤ γ) (hu : γ < 0) {b : ℕ → ℝ → ℝ} (hb : grazes b)
    (hc : ∀ k, ∃ C, ∀ θ, b k θ ≤ C) (u : Vel) (θ C : ℝ) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) :
    ∃ L, 0 ≤ L ∧ ∀ (k n : ℕ) (N : ℝ) (P : ℝ → Law (n+2)), 0 ≤ N →
      Herd (grazeKernel γ N (b k)) (maxwellian 1 u θ) P → WeakMaster (grazeKernel γ N (b k)) P →
      Level (maxwellian 1 u θ) C (P 0) → ∀ s t, 0 ≤ s → s ≤ t →
      |(∫ V, P t V * cyl ψ φ (cloud V)) - ∫ V, P s V * cyl ψ φ (cloud V)| ≤ L * Real.sqrt (t-s) := by
  obtain ⟨a,ha,hmom⟩ := moments_bounded hb hc
  obtain ⟨A,hA,h⟩ := graze_current hl hu hψ hφ C ha
  refine ⟨A * Real.sqrt |C|,by positivity,fun k n N P hN hH hM hL s t h0 hst => ?_⟩
  have hB := (graze_mild γ hN (hb.1 k).1 (hb.1 k).2 (hc k)).meas
  rw [cyl_balance hH.sym hM hψ hφ h0 hst]
  exact (current_time hB hH hL (current_meas hB hH.meas hψ hφ MeasurableSet.univ) hA (fun τ hτ hD =>
    (h N (b k) hN (hb.1 k).1 (hb.1 k).2 (hc k) (hmom k) n _ (P τ) (herd_sober hH hL hτ) hD).2) h0 hst).2

end Kinetic.Kac
end
