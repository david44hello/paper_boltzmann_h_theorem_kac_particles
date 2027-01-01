module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GrazePassage
public import Kinetic.StabilityResult

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Graze

open Weak

variable {γ M H : ℝ}

/-- The weak right sides of the Boltzmann equations are close to continuous functionals that
converge to those of the Landau equation. -/
theorem graze_approximable (hl : -4 ≤ γ) (hg : γ < 0) {b : ℕ → ℝ → ℝ} (hb : ∀ n, Measurable (b n))
    (h0 : ∀ n θ, 0 ≤ b n θ) (h17 : ∀ n, angularMoment (b n) 2 ≤ 17) {η : ℕ → ℝ}
    (hη : Grazing (fun n => (Ioi (η n)).indicator (b n)))
    (hs : ∀ n, angularMoment ((Iic (η n)).indicator (b n)) 2 ≤ ((n:ℝ≥0∞)+1)⁻¹) :
    Approximable M H (fun n => productionB (power γ (b n))) (productionL γ)
      (fun n => pairingB γ (b n)) (pairingL γ) := by
  intro φ hφ ε hε
  have hκ := entropyLevel_limit M H
  obtain ⟨B,hB,hd,hgb⟩ := compact_test_bound hφ
  obtain ⟨K,hK,hgr⟩ := heavy_growth hl hg B 1 zero_lt_one
  let W₀ := K * M^2 + 5*M^2
  have hW₀ : 0 ≤ W₀ := by positivity
  obtain ⟨χ,x₁,x₂,x₃,x₄,x₅,x₆⟩ := radial_test_family
  have hθm (m) : Measurable (fun z => 1 - χ m z) := measurable_const.sub (x₁ m).continuous.measurable
  have hθ0 (m z) : 0 ≤ 1 - χ m z := by linarith [(x₄ m z).2]
  have hθ1 (m z) : 1 - χ m z ≤ 1 := by linarith [(x₄ m z).1]
  have hsq (m z) : (1 - χ m z)^2 ≤ 1 := pow_le_one₀ (hθ0 m z) (hθ1 m z)
  have E₁ := growing_uniform hκ M (Ψ := fun m z => (1 - χ m z)^2 * heavy γ B z)
    (fun m => ((hθm m).pow_const 2).mul (heavy_meas γ B))
    (fun m z => mul_nonneg (sq_nonneg _) (heavy_nn γ B z)) (fun δ hδ => by
      obtain ⟨K,hK,h⟩ := heavy_growth hl hg B δ hδ
      exact ⟨K,hK,fun m z => (mul_le_of_le_one_left (heavy_nn γ B z) (hsq m z)).trans (h z)⟩)
    (pair_norm_pos.mono fun z hz => by
      have := ((x₅ z (norm_pos_iff.mp hz)).const_sub 1).pow 2
      simpa using this.mul_const (heavy γ B z)) (show 0 < ε^2/136 by positivity)
  have E₂ := landau_cut_family hκ M hl hg hφ x₁ x₂ x₃ x₄ x₅ (show 0 < (ε/2)^2 by positivity)
  obtain ⟨m,hm₁,hm₂⟩ := (E₁.and E₂).exists
  let X := χ m
  have hΨ : OffTest (cutField γ φ X) := cutField_test hφ.1 (x₁ m) (x₂ m) (x₃ m)
  let β (n : ℕ) := (Ioi (η n)).indicator (b n)
  obtain ⟨A,hA,hAb⟩ := cutMean_bound (γ := γ) hη hφ (x₁ m) (x₂ m) (x₃ m)
  obtain ⟨E,hE⟩ := ell_bound hΨ M (entropyLevel M H)
  let R (n : ℕ) (w : Density) := (∫ p : Pair, cutMean γ β φ X n p * binaryDensity w p) / 2
  have hcm (n) : Measurable (cutMean γ β φ X n) := cutMean_meas hη hφ (x₁ m).continuous.measurable n
  have hRb (n) (w) (ht : Tame M (entropyLevel M H) w) : |R n w| ≤ A * M^2 + 2*|E| := by
    have hi := pair_bounded_int (binary_integrable ht.adm.2.2.1) (hcm n) (hAb n)
    have h₁ : |∫ p : Pair, cutMean γ β φ X n p * binaryDensity w p| ≤ A * M^2 := by
      refine abs_integral_le_integral_abs.trans ((integral_mono hi.abs
        ((binary_integrable ht.adm.2.2.1).const_mul A) fun z => ?_).trans ?_)
      · rw [abs_mul,abs_of_nonneg (binary_nn ht.adm z)]
        exact mul_le_mul_of_nonneg_right (hAb n z) (binary_nn ht.adm z)
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (mass_square ht) hA
    have h₂ : 0 ≤ A * M^2 := by positivity
    simp only [R]
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_nonneg E]
  have hrb (w) (ht : Tame M (entropyLevel M H) w) : |-2 * ell w (cutField γ φ X)| ≤ A * M^2 + 2*|E| := by
    rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h₂ : 0 ≤ A * M^2 := by positivity
    linarith [hE w ht,le_abs_self E]
  obtain ⟨w₁,hw₁,hfl⟩ := flux_uniform hl hg hφ M (entropyLevel M H)
  have hclose : ∀ᶠ n in atTop, ∀ w, Tame M (entropyLevel M H) w → productionB (power γ (b n)) w < ⊤ →
      |pairingB γ (b n) φ w - R n w| ≤ ε * Real.sqrt (productionB (power γ (b n)) w).toReal := by
    have hn : Tendsto (fun n : ℕ => 1/((n:ℝ)+1) * (2 * W₀)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (2 * W₀)
    filter_upwards [hn.eventually (gt_mem_nhds (show 0 < ε^2/2 by positivity))] with n hn w ht hD
    let ϑ (z : Collision) := 1 - (Ioi (η n)).indicator (fun _ => (1:ℝ)) (impact z) * X z.1
    have him : Measurable (fun z : Collision => (Ioi (η n)).indicator (fun _ => (1:ℝ)) (impact z)) :=
      (measurable_const.indicator measurableSet_Ioi).comp impact_meas
    have hϑ : Measurable ϑ :=
      measurable_const.sub (him.mul ((x₁ m).continuous.measurable.comp measurable_fst))
    let b₂ := (Iic (η n)).indicator (b n)
    have hb₂ : Measurable b₂ := (hb n).indicator measurableSet_Iic
    have h₂0 (θ) : 0 ≤ b₂ θ := indicator_nonneg (fun θ _ => h0 n θ) θ
    let q (z : Pair) := (1 - X z)^2 * heavy γ B z
    have hqm : Measurable q := ((hθm m).pow_const 2).mul (heavy_meas γ B)
    have hq0 (z) : 0 ≤ q z := mul_nonneg (sq_nonneg _) (heavy_nn γ B z)
    have hr (c k l : Vel) (h : ‖l‖ = ‖k‖) : heavy γ B (c,l) = heavy γ B (c,k) := by
      simp only [heavy,h]
    have hqr (c k l : Vel) (h : ‖l‖ = ‖k‖) : q (c,l) = q (c,k) := by
      simp only [q,hr c k l h,X,x₆ m c k l h]
    obtain ⟨i₁,j₁⟩ := growth_int (heavy_meas γ B) (heavy_nn γ B) hK hgr ht.adm
    obtain ⟨i₂,_⟩ := growth_int hqm hq0 hK
      (fun z => (mul_le_of_le_one_left (heavy_nn γ B z) (hsq m z)).trans (hgr z)) ht.adm
    have h₃ := weight_le (hb n) (h0 n) hqm hq0 hqr ht.adm (m := 17) (h17 n |>.trans_eq (by norm_num))
      (by norm_num) i₂ (hm₁ w ht).le
    have hs' : angularMoment b₂ 2 ≤ ENNReal.ofReal (1/((n:ℝ)+1)) := by
      refine (hs n).trans (le_of_eq ?_)
      rw [one_div,ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_add (by positivity) (by norm_num),
        ENNReal.ofReal_natCast,ENNReal.ofReal_one]
    have h₄ := weight_le hb₂ h₂0 (heavy_meas γ B) (heavy_nn γ B) hr ht.adm hs' (by positivity) i₁ (j₁ ht)
    have hpt (z : Collision) : ENNReal.ofReal (ϑ z ^ 2 *
        (Transport.scaledJump γ (b n) φ z * (incoming w z + outgoing w z))) ≤
        ENNReal.ofReal (impactCost (b n) z * q z.1 * (incoming w z + outgoing w z)) +
        ENNReal.ofReal (impactCost b₂ z * heavy γ B z.1 * (incoming w z + outgoing w z)) := by
      have k₁ : 0 ≤ incoming w z + outgoing w z :=
        add_nonneg (incoming_nn ht.adm z) (outgoing_nn ht.adm z)
      have k₂ := scaled_le hφ hB hd hgb γ (b n) z
      have k₃ : 0 ≤ impactCost (b n) z * q z.1 * (incoming w z + outgoing w z) :=
        mul_nonneg (mul_nonneg (impactCost_nonneg _ _) (hq0 _)) k₁
      have k₄ : 0 ≤ impactCost b₂ z * heavy γ B z.1 * (incoming w z + outgoing w z) :=
        mul_nonneg (mul_nonneg (impactCost_nonneg _ _) (heavy_nn _ _ _)) k₁
      rw [← ENNReal.ofReal_add k₃ k₄]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hz : impact z ∈ Ioi (η n)
      · have e : ϑ z = 1 - X z.1 := by simp only [ϑ,indicator_of_mem hz,one_mul]
        rw [e]
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k₂ k₁) (sq_nonneg (1 - X z.1))
        refine this.trans ((le_of_eq ?_).trans (le_add_of_nonneg_right k₄))
        simp only [q]
        ring
      · have hz' : impact z ∈ Iic (η n) := not_lt.mp hz
        have e : ϑ z = 1 := by simp only [ϑ,indicator_of_notMem hz,zero_mul,sub_zero]
        have e₂ : impactCost b₂ z = impactCost (b n) z := by
          simp only [impactCost,b₂,indicator_of_mem hz']
        rw [e,one_pow,one_mul,e₂]
        exact (mul_le_mul_of_nonneg_right k₂ k₁).trans (le_add_of_nonneg_left k₃)
    have hm3 : Measurable (fun z => ENNReal.ofReal (impactCost (b n) z * q z.1 *
        (incoming w z + outgoing w z))) :=
      (((impactCost_meas (hb n)).mul (hqm.comp measurable_fst)).mul
        ((incoming_meas ht.adm.1).add (outgoing_meas ht.adm.1))).ennreal_ofReal
    have hW : (∫⁻ z, ENNReal.ofReal (ϑ z ^ 2 *
        (Transport.scaledJump γ (b n) φ z * (incoming w z + outgoing w z))) ∂collisionLaw) ≤
        ENNReal.ofReal (ε^2) := by
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_add_left hm3]
      refine (add_le_add h₃ h₄).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : 2 * (1/((n:ℝ)+1) * W₀) = 1/((n:ℝ)+1) * (2 * W₀) := by ring
      change 2 * (17 * (ε^2/136)) + 2 * (1/((n:ℝ)+1) * W₀) ≤ ε^2
      rw [this]
      linarith [sq_nonneg ε]
    obtain ⟨i₃,j₃⟩ := flux_factor (hb n) hφ hϑ ht.adm hD (sq_nonneg ε) hW
    rw [Real.sqrt_sq hε.le] at j₃
    have i₄ := (hfl (b n) (hb n) (h0 n) (h17 n) w ht hD).1
    obtain ⟨i₅,j₅⟩ := cut_flux (γ := γ) hη hφ (x₁ m) (x₂ m) (x₃ m) (x₆ m) n ht.adm
    have he (z : Collision) : ϑ z * fluxDensity γ (b n) φ w z = fluxDensity γ (b n) φ w z -
        β n (impact z) * (‖z.1.2‖ ^ γ * χ m z.1 * jump φ z) * (incoming w z - outgoing w z) := by
      have hr : rateAt (power γ (b n)) z = ‖z.1.2‖ ^ γ * b n (impact z) := by
        change ‖z.1.2‖ ^ γ * max 0 (b n (impact z)) = _
        rw [max_eq_right (h0 n _)]
      simp only [ϑ,fluxDensity,hr,β]
      by_cases hz : impact z ∈ Ioi (η n)
      · simp only [indicator_of_mem hz,X]
        ring
      · simp only [indicator_of_notMem hz]
        ring
    have hdiff : pairingB γ (b n) φ w - R n w = (∫ z, ϑ z * fluxDensity γ (b n) φ w z ∂collisionLaw)/4 := by
      simp_rw [he]
      have := integral_sub i₄ i₅
      rw [this,j₅]
      simp only [pairingB,R]
      ring
    rw [hdiff,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),div_le_iff₀ (by norm_num)]
    refine (abs_integral_le_integral_abs.trans j₃).trans ?_
    nlinarith [mul_nonneg hε.le (Real.sqrt_nonneg (productionB (power γ (b n)) w).toReal)]
  have hdiv : ∃ C, ∀ z, |4 * divX (cutField γ φ X) z| ≤ C := by
    obtain ⟨C,hC⟩ := divX_bound hΨ
    refine ⟨4*C,fun z => ?_⟩
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact mul_le_mul_of_nonneg_left (hC z) (by norm_num)
  obtain ⟨C₄,hC₄⟩ := hdiv
  refine ⟨A * M^2 + 2*|E|,R,fun w => -2 * ell w (cutField γ φ X),hRb,hrb,hclose,fun w ht hD => ?_,
    fun p hp g h hgt hh hw => ?_,fun n w hw => ?_,fun w hw => (ell_time hΨ hw).const_mul (-2)⟩
  · refine (hm₂ w ht hD).trans (le_of_eq ?_)
    rw [Real.sqrt_sq (by positivity)]
    ring
  · have := moving_limit hκ hgt hh hw (Φ := fun n => cutMean γ β φ X (p n))
      (Φ₀ := fun z => 4 * divX (cutField γ φ X) z) (C := max A C₄) (fun n => hcm _)
      ((divX_cont hΨ).measurable.const_mul 4) (fun n z => (hAb _ z).trans (le_max_left _ _))
      (fun z => (hC₄ z).trans (le_max_right _ _)) (pair_norm_pos.mono fun z hz =>
        (cutMean_limit hη hφ (x₁ m) (x₂ m) (x₃ m) (x₆ m) (norm_pos_iff.mp hz)).comp hp.tendsto_atTop)
    refine (this.div_const 2).trans (le_of_eq ?_)
    congr 1
    simp only [ell,mul_assoc]
    rw [integral_const_mul]
    ring
  · have : Measurable (fun p : ℝ × Pair => cutMean γ β φ X n p.2 * binaryDensity (w p.1) p.2) :=
      ((hcm n).comp measurable_snd).mul (binary_family hw)
    exact (this.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.div_const 2

/-- The Boltzmann equations with grazing kernels tend to the Landau equation. -/
theorem graze_passage (hl : -4 ≤ γ) (hg : γ < 0) {b : ℕ → ℝ → ℝ} (hb : grazes b)
    (h17 : ∀ n, angularMoment (b n) 2 ≤ 17) (M H : ℝ) :
    Passage M H (fun n => productionB (power γ (b n))) (productionL γ)
      (fun n => pairingB γ (b n)) (pairingL γ) := by
  obtain ⟨η,_,hη,hs⟩ := cut_angles hb h17
  have hm (n) := (hb.1 n).1
  have h0 (n) := (hb.1 n).2
  have hκ := entropyLevel_limit M H
  refine ⟨graze_dominated hl hg hm h0 h17,pairingL_dominated hl hg,
    graze_approximable hl hg hm h0 h17 hη hs,fun p hp g h hgt hh hw C hC => ?_,
    fun g h hgt hh hw C hC => productionL_lower hg hκ hgt hh hw hC,fun φ hφ w hw => pairingL_time hφ hw⟩
  exact graze_lower hη hm (fun n θ => indicator_le_self' (fun θ _ => h0 n θ) θ) hg hκ hp hgt hh hw hC

/-- A solution with the entropy inequality is a run with the bounds of its data. -/
theorem run_of_inequality (hl : -4 ≤ γ) (hg : γ < 0) {T : ℝ} (hT : 0 < T) {b : ℝ → ℝ} (hb : Measurable b)
    (h0 : ∀ θ, 0 ≤ b θ) (h17 : angularMoment b 2 ≤ 17) {f : Path} (h : HSolB (power γ b) f T)
    (hi : InequalityH f (productionB (power γ b)) T) (hM : mass (f 0) + energy (f 0) ≤ M)
    (hH : entropy (f 0) ≤ H) : Run M H T (productionB (power γ b)) f := by
  have hc := boltzmann_conserves hl hg hb (fun θ _ => h0 θ) (h17.trans_lt (by norm_num)) hT f h
  refine ⟨hT,h.1.2.1,h.1.2.2.1,fun t ht => ?_,fun t ht => (hi t ht).1,hH,
    (productionB_meas hb h.1.2.1).aemeasurable,h.2.2.1,fun t ht => (hi t ht).2.2⟩
  obtain ⟨h₁,_,h₂⟩ := hc t ht
  rw [h₁,h₂]
  exact hM

theorem grazes_shift {b : ℕ → ℝ → ℝ} (h : grazes b) (m : ℕ) : grazes (fun n => b (n+m)) :=
  ⟨fun n => h.1 _,h.2.1.comp (tendsto_add_atTop_nat m),fun θ hθ => (h.2.2 θ hθ).comp (tendsto_add_atTop_nat m)⟩

end Graze

/-- Corollary 5.3. -/
theorem grazing_result : corGrazing := by
  intro γ hl hg T hT b hb u g hu hsol
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hb.2.1.eventually (ge_mem_nhds (show (16:ℝ≥0∞) < 17 by norm_num)))
  let b' (n : ℕ) := b (n+m)
  let u' (n : ℕ) := u (n+m)
  have hb' : grazes b' := Graze.grazes_shift hb m
  have h17 (n) : angularMoment (b' n) 2 ≤ 17 := hm _ (Nat.le_add_left m n)
  have hsm : StrictMono fun n : ℕ => n+m := fun a b h => Nat.add_lt_add_right h m
  have hu' : InitialLimit u' g :=
    ⟨hu.1,hu.2.1,fun φ hφ hbd => (hu.2.2.1 φ hφ hbd).comp hsm.tendsto_atTop,
      hu.2.2.2.1.mono (by rintro _ ⟨n,rfl⟩; exact ⟨n+m,rfl⟩),hu.2.2.2.2.comp hsm.tendsto_atTop⟩
  obtain ⟨M,H,hM,hH⟩ := Weak.initial_bounds hu' fun n => (hsol (n+m)).1.1.2.2.1 0 h0
  have hrun (n) := Graze.run_of_inequality hl hg hT (hb'.1 n).1 (hb'.1 n).2 (h17 n)
    (hsol (n+m)).1 (hsol (n+m)).2 (hM n) (hH n)
  have hev (n) : Weak.Evolves (Weak.pairingB γ (b' n)) (u' n) T :=
    Weak.evolves_of_continuity (hsol (n+m)).1.2.2.2
  have hp := Graze.graze_passage hl hg hb' h17 M H
  have hS : ∀ f, EnergyBound f T → (∀ t ∈ Icc 0 T, Weak.Tame M (Weak.entropyLevel M H) (f t)) →
      EntropyFinite (f 0) → AEMeasurable (productionL γ ∘ f) (volume.restrict (Ioc 0 T)) →
      total (productionL γ ∘ f) 0 T < ⊤ → Weak.Evolves (Weak.pairingL γ) f T →
      HSolL γ f T ∧ Balance f (productionL γ ∘ f) T := by
    intro f h₁ h₂ h₃ h₄ h₅ h₆
    have hs := Weak.landau_of_evolves hl hg h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨hs,balance_of_sol hl hg hT (K := .landau) trivial hs⟩
  obtain ⟨p,hpm,f,hf,_,_,hfg,hlim⟩ := hp.subsequence hrun hev hu' hS
  exact ⟨fun n => p n + m,hsm.comp hpm,f,hf,hfg,hlim⟩

end Kinetic
end
