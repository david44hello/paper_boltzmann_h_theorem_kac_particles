module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacGrazeCut

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.Kac
open Weak

variable {m : ℕ} {γ θ : ℝ} {b : ℕ → ℝ → ℝ} {φ : Fin m → Density} {ψ : (Fin m → ℝ) → ℝ}

/-- A power of the relative speed is bounded where a cut test does not vanish. -/
theorem speed_bound {X : Pair → ℝ} (h₂ : HasCompactSupport X) (h₃ : tsupport X ⊆ offAxis) (γ : ℝ) :
    ∃ N₀ : ℝ, 0 ≤ N₀ ∧ ∀ p : Pair, X p ≠ 0 → ‖p.2‖ ^ γ ≤ N₀ := by
  have hc : ContinuousOn (fun p : Pair => ‖p.2‖ ^ γ) (tsupport X) := by
    intro p hp
    have hp' : p.2 ≠ 0 := h₃ hp
    exact (continuous_snd.norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hp'))).continuousWithinAt
  obtain ⟨N₀,hN₀⟩ := h₂.isCompact.exists_bound_of_continuousOn hc
  refine ⟨max N₀ 0,le_max_right _ _,fun p hp => ?_⟩
  exact ((le_abs_self _).trans (hN₀ p (subset_tsupport X hp))).trans (le_max_left _ _)

theorem square_split {j s d A L e τ : ℝ} (hj : j = (1-τ)*s + τ*d) (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (hs : |s| ≤ A*L) (hd : |d| ≤ e*L) : j^2 ≤ 2*A^2*((1-τ)^2*L^2) + 2*e^2*L^2 := by
  have h₁ : s^2 ≤ (A*L)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have h₂ : d^2 ≤ (e*L)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have h₃ : j^2 ≤ 2*((1-τ)*s)^2 + 2*(τ*d)^2 := by
    rw [hj]
    nlinarith [sq_nonneg ((1-τ)*s - τ*d)]
  have h₄ : ((1-τ)*s)^2 ≤ (1-τ)^2*(A*L)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
  have h₅ : (τ*d)^2 ≤ 1*(e*L)^2 := by
    rw [mul_pow]
    exact mul_le_mul (pow_le_one₀ h0 h1) h₂ (sq_nonneg _) zero_le_one
  nlinarith

/-- The current of a grazing kernel is close to its first order term. -/
theorem graze_error (hl : -4 ≤ γ) (hu : γ < 0) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) (u : Vel)
    (hθ : 0 < θ) (C : ℝ) (hb : grazes b) (hc : ∀ k, ∃ C, ∀ θ, b k θ ≤ C) (h17 : ∀ k, angularMoment (b k) 2 ≤ 17)
    {η : ℕ → ℝ} (hη : Graze.Grazing (fun k => (Ioi (η k)).indicator (b k)))
    (hs : ∀ k, angularMoment ((Iic (η k)).indicator (b k)) 2 ≤ ((k:ℝ≥0∞)+1)⁻¹) {χ : ℕ → Pair → ℝ}
    (x₁ : ∀ M, ContDiff ℝ ∞ (χ M)) (x₂ : ∀ M, HasCompactSupport (χ M)) (x₃ : ∀ M, tsupport (χ M) ⊆ offAxis)
    (x₄ : ∀ M z, χ M z ∈ Icc (0:ℝ) 1) (x₅ : ∀ z ∈ offAxis, Tendsto (fun M => χ M z) atTop (𝓝 1))
    (x₆ : ∀ M (c k l : Vel), ‖l‖ = ‖k‖ → χ M (c,l) = χ M (c,k)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in atTop, ∃ (n₀ : ℕ) (N₀ : ℝ), ∀ᶠ k in atTop, ∀ (N : ℝ) (n : ℕ), 0 ≤ N → N₀ ≤ N → n₀ ≤ n →
      ∀ Q : Law (n+2), Sober (maxwellian 1 u θ) C Q → productionN (grazeKernel γ N (b k)) Q < ⊤ →
      |current (grazeKernel γ N (b k)) ψ φ univ Q -
        grazeLead γ (fun k => (Ioi (η k)).indicator (b k)) ψ φ (χ M) k Q| ≤
        ε * Real.sqrt (productionN (grazeKernel γ N (b k)) Q).toReal + ε := by
  obtain ⟨Mt,hMt,htb⟩ := tests_bound hφ
  obtain ⟨A,hA,_,hA'⟩ := coarse_step hψ Mt
  obtain ⟨B,hB⟩ := leaps_cost hφ γ
  obtain ⟨K,hK,hgr⟩ := burden_growth hl hu B 1 zero_lt_one
  let H := burden γ B
  have hHm : Measurable H := burden_meas γ B
  have hH0 (p) : 0 ≤ H p := burden_nn γ B p
  let w₀ := K + 4*|C|
  have hw₀ : 0 ≤ w₀ := by positivity
  let e₁ := ε/(15*(w₀+1))
  have he₁ : 0 < e₁ := by positivity
  let w₁ := ε^2/(3*(68*(A^2+1)))
  have hw₁ : 0 < w₁ := by positivity
  let β (k : ℕ) := (Ioi (η k)).indicator (b k)
  have hq0 (M z) : 0 ≤ 1 - χ M z := by linarith [(x₄ M z).2]
  have hq1 (M z) : 1 - χ M z ≤ 1 := by linarith [(x₄ M z).1]
  let F (M : ℕ) (p : Pair) := (1 - χ M p)^2 * H p
  have hFm (M) : Measurable (F M) :=
    ((measurable_const.sub (x₁ M).continuous.measurable).pow_const 2).mul hHm
  have hF0 (M p) : 0 ≤ F M p := mul_nonneg (sq_nonneg _) (hH0 p)
  have hFr (M) (c k l : Vel) (h : ‖l‖ = ‖k‖) : F M (c,l) = F M (c,k) := by
    simp only [F,H,burden_radial γ B c k l h,x₆ M c k l h]
  have hvan := sober_vanish u hθ C hFm (fun δ hδ => by
      obtain ⟨K,hK,h⟩ := burden_growth hl hu B δ hδ
      exact ⟨K,hK,fun M p => (mul_le_of_le_one_left (hH0 p)
        (pow_le_one₀ (hq0 M p) (hq1 M p))).trans (h p)⟩)
    (pair_norm_pos.mono fun p hp => by
      have := ((x₅ p (norm_pos_iff.mp hp)).const_sub 1).pow 2
      simpa using this.mul_const (H p)) hw₁
  filter_upwards [hvan] with M hM
  let X := χ M
  choose Ac hAc hAcb using fun i => Graze.cutMean_bound (γ := γ) hη (hφ i) (x₁ M) (x₂ M) (x₃ M)
  let As := ∑ i, Ac i
  have hAs : 0 ≤ As := Finset.sum_nonneg fun i _ => hAc i
  have hAsb (k i p) : |Graze.cutMean γ β (φ i) X k p| ≤ As :=
    (hAcb i k p).trans (Finset.single_le_sum (f := Ac) (fun i _ => hAc i) (Finset.mem_univ i))
  let e₂ := ε/(m*As+1)
  have he₂ : 0 < e₂ := by positivity
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 (shift_rest hψ hφ (lt_min he₁ he₂))
  obtain ⟨N₀,_,hN₀⟩ := speed_bound (x₂ M) (x₃ M) γ
  refine ⟨n₀,N₀,?_⟩
  have hk0 : Tendsto (fun k : ℕ => 1/((k:ℝ)+1) * (4*A^2*w₀)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (4*A^2*w₀)
    rwa [zero_mul] at this
  filter_upwards [hk0.eventually (gt_mem_nhds (show 0 < ε^2/3 by positivity))] with k hk N n hN hNN hn Q hQ hD
  obtain ⟨hsh,hsl⟩ := hn₀ n hn
  have hbm := (hb.1 k).1
  have h0 := (hb.1 k).2
  have hmild := graze_mild γ hN hbm h0 (hc k)
  let e := min e₁ e₂
  have he0 : 0 < e := lt_min he₁ he₂
  let ι (z : Collision) : ℝ := (Ioi (η k)).indicator (fun _ => 1) (impact z)
  have hιm : Measurable ι := (measurable_const.indicator measurableSet_Ioi).comp impact_meas
  let S (q : Collision × State n) : ℝ := ∑ i, jump (φ i) q.1 * restSlope ψ φ i q.2
  have hSm : Measurable S := Finset.measurable_sum _ fun i _ =>
    ((Transport.jump_meas (hφ i)).comp measurable_fst).mul ((restSlope_meas hψ hφ i).comp measurable_snd)
  let J (q : Collision × State n) : ℝ := shift ψ φ q - ι q.1 * X q.1.1 * S q
  have hJm : Measurable J := (shift_meas hψ hφ).sub (((hιm.comp measurable_fst).mul
    ((x₁ M).continuous.measurable.comp (by fun_prop))).mul hSm)
  let b₂ := (Iic (η k)).indicator (b k)
  have hb₂ : Measurable b₂ := hbm.indicator measurableSet_Iic
  have hb₂0 (θ) : 0 ≤ b₂ θ := indicator_nonneg (fun θ _ => h0 θ) θ
  have hS0 (q : Collision × State n) : 0 ≤ before Q q + after Q q := add_nonneg (hQ.sym.2.1 _) (hQ.sym.2.1 _)
  let T₁ (q : Collision × State n) := ENNReal.ofReal (impactCost (b k) q.1 * F M q.1.1 * (before Q q + after Q q))
  let T₂ (q : Collision × State n) := ENNReal.ofReal (impactCost b₂ q.1 * H q.1.1 * (before Q q + after Q q))
  let T₃ (q : Collision × State n) := ENNReal.ofReal (impactCost (b k) q.1 * H q.1.1 * (before Q q + after Q q))
  have hsum : Measurable (fun q : Collision × State n => before Q q + after Q q) :=
    (hQ.sym.1.comp coord_meas).add (hQ.sym.1.comp coord_after)
  have hT₁ : Measurable T₁ := ((((impactCost_meas hbm).comp measurable_fst).mul
    ((hFm M).comp (by fun_prop))).mul hsum).ennreal_ofReal
  have hT₂ : Measurable T₂ := ((((impactCost_meas hb₂).comp measurable_fst).mul
    (hHm.comp (by fun_prop))).mul hsum).ennreal_ofReal
  have hmom : angularMoment (b k) 2 ≤ ENNReal.ofReal 17 := (h17 k).trans_eq (by norm_num)
  have hmom₂ : angularMoment b₂ 2 ≤ ENNReal.ofReal (1/((k:ℝ)+1)) := by
    refine (hs k).trans (le_of_eq ?_)
    rw [one_div,ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_add (by positivity) (by norm_num),
      ENNReal.ofReal_natCast,ENNReal.ofReal_one]
  have hwhole := sober_whole C hK hgr hQ
  have j₁ := weight_spread hbm h0 (hFm M) (hF0 M) (hFr M) hQ.sym hmom (by norm_num) (hM n Q hQ)
  have j₂ := weight_spread hb₂ hb₂0 hHm hH0 (burden_radial γ B) hQ.sym hmom₂ (by positivity) hwhole
  have j₃ := weight_spread hbm h0 hHm hH0 (burden_radial γ B) hQ.sym hmom (by norm_num) hwhole
  have hpt (q : Collision × State n) : ENNReal.ofReal (rateAt (grazeKernel γ N (b k)) q.1 * (J q)^2 *
      (before Q q + after Q q)) ≤ ENNReal.ofReal (2*A^2) * (T₁ q + T₂ q) + ENNReal.ofReal (2*e^2) * T₃ q := by
    have hX := x₄ M q.1.1
    have hι : 0 ≤ ι q.1 ∧ ι q.1 ≤ 1 := by
      simp only [ι]
      by_cases hz : impact q.1 ∈ Ioi (η k)
      · rw [indicator_of_mem hz]
        norm_num
      · rw [indicator_of_notMem hz]
        norm_num
    have hτ0 : 0 ≤ ι q.1 * X q.1.1 := mul_nonneg hι.1 hX.1
    have hτ1 : ι q.1 * X q.1.1 ≤ 1 := mul_le_one₀ hι.2 hX.1 hX.2
    have h₁ := square_split (j := J q) (s := shift ψ φ q) (d := shift ψ φ q - S q) (A := A)
      (L := ‖leaps φ q.1‖) (e := e) (τ := ι q.1 * X q.1.1) (by simp only [J]; ring) hτ0 hτ1
      (shift_bound hMt htb hA' q) (hsh q)
    have hr0 := hmild.nonneg q.1.1.2 q.1.2
    have h₂ := hB N (b k) h0 q.1
    have hcc := impactCost_nonneg (b k) q.1
    have h₃ : (1 - ι q.1 * X q.1.1)^2 * (impactCost (b k) q.1 * H q.1.1) ≤
        impactCost (b k) q.1 * F M q.1.1 + impactCost b₂ q.1 * H q.1.1 := by
      by_cases hz : impact q.1 ∈ Ioi (η k)
      · have hi : ι q.1 = 1 := indicator_of_mem hz _
        have h₄ : 0 ≤ impactCost b₂ q.1 * H q.1.1 := mul_nonneg (impactCost_nonneg _ _) (hH0 _)
        rw [hi]
        simp only [F,X]
        nlinarith
      · have hi : ι q.1 = 0 := indicator_of_notMem hz _
        have hz' : impact q.1 ∈ Iic (η k) := not_lt.mp hz
        have h₄ : impactCost b₂ q.1 = impactCost (b k) q.1 := by
          simp only [impactCost,b₂,indicator_of_mem hz']
        have h₅ : 0 ≤ impactCost (b k) q.1 * F M q.1.1 := mul_nonneg hcc (hF0 M _)
        rw [hi,h₄]
        nlinarith
    have h₆ : rateAt (grazeKernel γ N (b k)) q.1 * (J q)^2 ≤
        2*A^2 * (impactCost (b k) q.1 * F M q.1.1 + impactCost b₂ q.1 * H q.1.1) +
        2*e^2 * (impactCost (b k) q.1 * H q.1.1) := by
      calc rateAt (grazeKernel γ N (b k)) q.1 * (J q)^2
          ≤ rateAt (grazeKernel γ N (b k)) q.1 * (2*A^2*((1-ι q.1 * X q.1.1)^2*‖leaps φ q.1‖^2) +
              2*e^2*‖leaps φ q.1‖^2) := mul_le_mul_of_nonneg_left h₁ hr0
        _ = 2*A^2 * ((1-ι q.1 * X q.1.1)^2 * (rateAt (grazeKernel γ N (b k)) q.1 * ‖leaps φ q.1‖^2)) +
              2*e^2 * (rateAt (grazeKernel γ N (b k)) q.1 * ‖leaps φ q.1‖^2) := by ring
        _ ≤ 2*A^2 * ((1-ι q.1 * X q.1.1)^2 * (impactCost (b k) q.1 * H q.1.1)) +
              2*e^2 * (impactCost (b k) q.1 * H q.1.1) :=
            add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)) (by positivity))
              (mul_le_mul_of_nonneg_left h₂ (by positivity))
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₃ (by positivity)) le_rfl
    have k₁ : 0 ≤ impactCost (b k) q.1 * F M q.1.1 * (before Q q + after Q q) :=
      mul_nonneg (mul_nonneg hcc (hF0 M _)) (hS0 q)
    have k₂ : 0 ≤ impactCost b₂ q.1 * H q.1.1 * (before Q q + after Q q) :=
      mul_nonneg (mul_nonneg (impactCost_nonneg _ _) (hH0 _)) (hS0 q)
    have k₃ : 0 ≤ impactCost (b k) q.1 * H q.1.1 * (before Q q + after Q q) :=
      mul_nonneg (mul_nonneg hcc (hH0 _)) (hS0 q)
    simp only [T₁,T₂,T₃]
    rw [← ENNReal.ofReal_add k₁ k₂,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) (add_nonneg k₁ k₂)) (mul_nonneg (by positivity) k₃)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right h₆ (hS0 q)).trans (le_of_eq ?_))
    ring
  have hW : (∫⁻ q, ENNReal.ofReal (rateAt (grazeKernel γ N (b k)) q.1 * (J q)^2 *
      (before Q q + after Q q)) ∂fullLaw n) ≤ ENNReal.ofReal (ε^2) := by
    refine (lintegral_mono hpt).trans ?_
    have hT₁₂ : Measurable (fun q => ENNReal.ofReal (2*A^2) * (T₁ q + T₂ q)) := (hT₁.add hT₂).const_mul _
    rw [lintegral_add_left hT₁₂,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left hT₁]
    have hbig : ENNReal.ofReal (2*A^2) * (ENNReal.ofReal (2*(17*w₁)) + ENNReal.ofReal (2*(1/((k:ℝ)+1)*w₀))) +
        ENNReal.ofReal (2*e^2) * ENNReal.ofReal (2*(17*w₀)) ≤ ENNReal.ofReal (ε^2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have r₁ : 68*A^2*w₁ ≤ ε^2/3 := by
        simp only [w₁]
        rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [sq_nonneg ε,sq_nonneg A,mul_nonneg (sq_nonneg A) (sq_nonneg ε)]
      have r₂ : 2*A^2*(2*(1/((k:ℝ)+1)*w₀)) ≤ ε^2/3 := by
        refine le_trans (le_of_eq ?_) hk.le
        ring
      have r₃ : 2*e^2*(2*(17*w₀)) ≤ ε^2/3 := by
        have r₄ : e^2 ≤ e₁^2 := pow_le_pow_left₀ he0.le (min_le_left _ _) 2
        have r₅ : e₁^2 * (68*w₀) ≤ ε^2/3 := by
          simp only [e₁]
          rw [div_pow,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
          have r₆ : 204*w₀ ≤ (15*(w₀+1))^2 := by nlinarith [sq_nonneg w₀]
          nlinarith [mul_le_mul_of_nonneg_left r₆ (sq_nonneg ε)]
        nlinarith [mul_le_mul_of_nonneg_right r₄ (show 0 ≤ 68*w₀ by positivity)]
      nlinarith
    exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add j₁ j₂) (by positivity))
      (mul_le_mul_of_nonneg_left j₃ (by positivity))).trans hbig
  obtain ⟨hJi,hJle⟩ := flux_core hmild hQ.sym hJm hD (sq_nonneg ε) hW
  rw [Real.sqrt_sq hε.le] at hJle
  -- the cut part
  have hcβ : ∃ C, ∀ θ, β k θ ≤ C := by
    obtain ⟨C,hC⟩ := hc k
    exact ⟨C,fun θ => (indicator_le_self' (fun θ _ => h0 θ) θ).trans (hC θ)⟩
  have hw (i) := wave_facts (hφ i) γ (hη.meas k) (hη.nn k) hcβ (x₁ M) (x₂ M) (x₃ M) (x₆ M)
  have hex (i) : Integrable (fun q : Collision × State n => wave γ (β k) X (φ i) q.1 * restSlope ψ φ i q.2 *
      (before Q q - after Q q)) (fullLaw n) ∧ (∫ q, wave γ (β k) X (φ i) q.1 * restSlope ψ φ i q.2 *
      (before Q q - after Q q) ∂fullLaw n) = 2 * ∫ x : Pair × State n, restSlope ψ φ i x.2 *
        Graze.cutMean γ β (φ i) X k x.1 * Q (join x.1 x.2) ∂(volume : Measure Pair).prod volume := by
    obtain ⟨a₁,⟨a,ha0,ha⟩,a₃⟩ := hw i
    have := wave_exchange hψ hφ a₁ ha0 ha a₃ i hQ.sym
    refine ⟨this.1,this.2.trans ?_⟩
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [wave_mean γ β X]
  have hsplit (q : Collision × State n) : rateAt (grazeKernel γ N (b k)) q.1 * (before Q q - after Q q) *
      shift ψ φ q = rateAt (grazeKernel γ N (b k)) q.1 * (before Q q - after Q q) * J q +
        ∑ i, wave γ (β k) X (φ i) q.1 * restSlope ψ φ i q.2 * (before Q q - after Q q) := by
    have hwz (i) : wave γ (β k) X (φ i) q.1 = rateAt (grazeKernel γ N (b k)) q.1 *
        (ι q.1 * X q.1.1 * jump (φ i) q.1) := by
      rw [wave,graze_rate]
      have hβ : β k (impact q.1) = ι q.1 * b k (impact q.1) := by
        simp only [β,ι]
        by_cases hz : impact q.1 ∈ Ioi (η k)
        · rw [indicator_of_mem hz,indicator_of_mem hz,one_mul]
        · rw [indicator_of_notMem hz,indicator_of_notMem hz,zero_mul]
      rw [hβ]
      by_cases hX : X q.1.1 = 0
      · rw [hX]
        ring
      · rw [min_eq_left ((hN₀ _ hX).trans hNN)]
        ring
    have : (∑ i, wave γ (β k) X (φ i) q.1 * restSlope ψ φ i q.2 * (before Q q - after Q q)) =
        rateAt (grazeKernel γ N (b k)) q.1 * (before Q q - after Q q) * (ι q.1 * X q.1.1 * S q) := by
      simp only [S,Finset.mul_sum,hwz]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this]
    simp only [J]
    ring
  have hcur : current (grazeKernel γ N (b k)) ψ φ univ Q =
      (∫ q, rateAt (grazeKernel γ N (b k)) q.1 * (before Q q - after Q q) * J q ∂fullLaw n)/4 +
      (∑ i, ∫ x : Pair × State n, restSlope ψ φ i x.2 * Graze.cutMean γ β (φ i) X k x.1 * Q (join x.1 x.2)
        ∂(volume : Measure Pair).prod volume)/2 := by
    rw [current]
    simp only [indicator_univ,one_mul,hsplit]
    rw [integral_add hJi (integrable_finsetSum _ fun i _ => (hex i).1),integral_finsetSum _ fun i _ => (hex i).1]
    simp only [fun i => (hex i).2]
    rw [← Finset.mul_sum]
    ring
  have hrest := lead_rest hψ hφ (fun i => Graze.cutMean_meas hη (hφ i) (x₁ M).continuous.measurable k)
    (hAsb k) hQ.sym (e := e) hsl
  have hdiff : current (grazeKernel γ N (b k)) ψ φ univ Q - grazeLead γ β ψ φ X k Q =
      (∫ q, rateAt (grazeKernel γ N (b k)) q.1 * (before Q q - after Q q) * J q ∂fullLaw n)/4 +
      ((∑ i, ∫ x : Pair × State n, restSlope ψ φ i x.2 * Graze.cutMean γ β (φ i) X k x.1 * Q (join x.1 x.2)
        ∂(volume : Measure Pair).prod volume) - ∑ i, ∫ x : Pair × State n, slope ψ φ i (cloud (join x.1 x.2)) *
          Graze.cutMean γ β (φ i) X k x.1 * Q (join x.1 x.2) ∂(volume : Measure Pair).prod volume)/2 := by
    rw [hcur,grazeLead]
    ring
  change |current (grazeKernel γ N (b k)) ψ φ univ Q - grazeLead γ β ψ φ X k Q| ≤ _
  rw [hdiff]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),div_le_iff₀ (by norm_num)]
    refine (abs_integral_le_integral_abs.trans hJle).trans ?_
    have : 0 ≤ ε * Real.sqrt (productionN (grazeKernel γ N (b k)) Q).toReal := by positivity
    linarith
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
    refine hrest.trans ?_
    have r₁ : (m:ℝ) * (e*As) ≤ m*As*e₂ := by
      have : e ≤ e₂ := min_le_right _ _
      calc (m:ℝ) * (e*As) = m*As*e := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    have r₂ : m*As*e₂ ≤ ε := by
      simp only [e₂]
      rw [mul_div_assoc',div_le_iff₀ (by positivity)]
      nlinarith
    linarith

end Kinetic.Kac
end
