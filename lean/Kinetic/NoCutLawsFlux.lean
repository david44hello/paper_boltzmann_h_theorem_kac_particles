module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutLawsBase

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Kac Kinetic.Weak
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut

variable {n m : ℕ} {γ κ E θ : ℝ} {b : ℝ → ℝ} {u : Vel} {φ : Fin m → Density} {ψ : (Fin m → ℝ) → ℝ} {r : ℝ≥0∞}

/-! ### The kernel -/

theorem hard_eq (γ : ℝ) (b : ℝ → ℝ) (hr : r ≠ ⊤) (z : Collision) : rateAt (hardCut γ b r) z =
    ‖z.1.2‖^γ * min (max 0 (b (impact z))) r.toReal := by
  simp only [rateAt,hardCut,if_neg hr]
  rfl

theorem hard_meas (γ : ℝ) (hb : Measurable b) (hr : r ≠ ⊤) :
    Measurable (Function.uncurry (hardCut γ b r)) := by
  have hi : Measurable (fun p : Vel × Direction => impact (((0:Vel),p.1),p.2)) :=
    impact_meas.comp (by fun_prop)
  have he : Function.uncurry (hardCut γ b r) = fun p : Vel × Direction =>
      ‖p.1‖^γ * min (max 0 (b (impact (((0:Vel),p.1),p.2)))) r.toReal := by
    funext p
    exact hard_eq γ b hr (((0:Vel),p.1),p.2)
  rw [he]
  have hn : Measurable (fun p : Vel × Direction => ‖p.1‖^γ) := by fun_prop
  exact hn.mul ((measurable_const.max (hb.comp hi)).min measurable_const)

theorem hard_nn (γ : ℝ) (b : ℝ → ℝ) (hr : r ≠ ⊤) (z : Collision) : 0 ≤ rateAt (hardCut γ b r) z := by
  rw [hard_eq γ b hr]
  exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_min (le_max_left _ _) ENNReal.toReal_nonneg)

theorem hard_le (γ : ℝ) (b : ℝ → ℝ) (hr : r ≠ ⊤) (z : Collision) :
    rateAt (hardCut γ b r) z ≤ rateAt (power γ b) z := by
  rw [hard_eq γ b hr]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- For the collisions with a bounded rate the two ways to cut off the kernel agree. -/
theorem hard_calm (hr : r ≠ ⊤) {M : ℕ} (hM : (M:ℝ) ≤ r.toReal) {z : Collision} (hz : z ∈ lull γ b M) :
    rateAt (hardCut γ b r) z = rateAt (cutoff γ b r) z := by
  rw [hard_eq γ b hr,cut_calm hr hM hz,min_eq_left (hz.2.trans hM)]
  rfl

theorem current_hard (hr : r ≠ ⊤) {M : ℕ} (hM : (M:ℝ) ≤ r.toReal) (Q : Law (n+2)) :
    current (hardCut γ b r) ψ φ (lull γ b M) Q = current (cutoff γ b r) ψ φ (lull γ b M) Q := by
  unfold current
  congr 1
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  dsimp only
  by_cases hz : q.1 ∈ lull γ b M
  · rw [hard_calm hr hM hz]
  · rw [indicator_of_notMem hz,zero_mul,zero_mul]

/-! ### The flux of the restricted state -/

/-- Cauchy and Schwarz for the flux of the particles through a set of collisions. -/
theorem cage_flux (hb : Measurable b) (hφ : ∀ i, IsTest (φ i)) {B : Kernel}
    (hB : Measurable (Function.uncurry B)) (hB0 : ∀ z, 0 ≤ rateAt B z)
    (hBp : ∀ z, rateAt B z ≤ rateAt (power γ b) z) {Q : Law (n+2)} (hQ : Measurable Q) (hQ0 : ∀ V, 0 ≤ Q V)
    {S : Set Collision} (hS : MeasurableSet S) (hs : ∀ z, reverseCollision z ∈ S ↔ z ∈ S)
    {J : Collision × State n → ℝ} (hJ : Measurable J) {A : ℝ} (hA : 0 ≤ A)
    (hJA : ∀ q, |J q| ≤ A * ‖leaps φ q.1‖) (hD : productionN B Q < ⊤) {w : ℝ} (hw : 0 ≤ w)
    (hW : weigh (burden γ b φ S) Q ≤ ENNReal.ofReal w) :
    Integrable (fun q => S.indicator (fun _ => 1) q.1 * (rateAt B q.1 * (before Q q - after Q q) * J q))
      (fullLaw n) ∧
    (∫ q, |S.indicator (fun _ => 1) q.1 * (rateAt B q.1 * (before Q q - after Q q) * J q)| ∂fullLaw n) ≤
      A * Real.sqrt (8*w) * Real.sqrt (productionN B Q).toReal := by
  let D := productionN B Q
  have hrm : Measurable (fun q : Collision × State n => rateAt B q.1) :=
    hB.comp (show Measurable (fun q : Collision × State n => (q.1.1.2,q.1.2)) by fun_prop)
  have hbm : Measurable (before Q) := hQ.comp coord_meas
  have ham : Measurable (after Q) := hQ.comp coord_after
  have hb0 (q) : 0 ≤ before Q q := hQ0 _
  have ha0 (q) : 0 ≤ after Q q := hQ0 _
  have hSm : Measurable (fun q : Collision × State n => S.indicator (fun _ => (1:ℝ)) q.1) :=
    (measurable_const.indicator hS).comp measurable_fst
  let E (q : Collision × State n) := diss (rateAt B q.1) (after Q q) (before Q q)
  let R (z : Collision) : ℝ := ∑ i, Transport.scaledJump γ b (φ i) z
  have hRm : Measurable R := Finset.measurable_sum _ fun i _ => Transport.scaled_meas hb (hφ i) γ
  have hR0 (z) : 0 ≤ R z := Finset.sum_nonneg fun i _ => Transport.scaled_nn _ _ _ _
  let G (q : Collision × State n) : ℝ≥0∞ :=
    ENNReal.ofReal (S.indicator (fun _ => 1) q.1 * R q.1) * ENNReal.ofReal (before Q q)
  have hGm : Measurable G := ((hSm.mul (hRm.comp measurable_fst)).ennreal_ofReal).mul hbm.ennreal_ofReal
  let W (q : Collision × State n) : ℝ≥0∞ :=
    ENNReal.ofReal (A^2) * (G q + G (reverseCollision q.1,q.2))
  have hrev : Measurable (fun q : Collision × State n => (reverseCollision q.1,q.2)) :=
    exchange_preserving.measurable
  have hWm : Measurable W := (hGm.add (hGm.comp hrev)).const_mul _
  have hEm : Measurable E := measurable_diss hrm ham hbm
  have hE : (∫⁻ q, E q ∂fullLaw n) = 4 * D := by
    unfold D
    rw [production_join hB hQ,ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have hEf : (∫⁻ q, E q ∂fullLaw n) < ⊤ := by
    rw [hE]
    exact ENNReal.mul_lt_top (by norm_num) hD
  have hGr (q) : G (reverseCollision q.1,q.2) =
      ENNReal.ofReal (S.indicator (fun _ => 1) q.1 * R q.1) * ENNReal.ofReal (after Q q) := by
    have h₁ : S.indicator (fun _ => (1:ℝ)) (reverseCollision q.1) = S.indicator (fun _ => (1:ℝ)) q.1 := by
      by_cases hz : q.1 ∈ S
      · rw [indicator_of_mem hz,indicator_of_mem ((hs _).mpr hz)]
      · rw [indicator_of_notMem hz,indicator_of_notMem (fun h' => hz ((hs _).mp h'))]
    simp only [G,R,h₁,Transport.scaled_reverse,before_reverse]
  have hWint : (∫⁻ q, W q ∂fullLaw n) ≤ ENNReal.ofReal (2*A^2*w) := by
    have h₁ : (∫⁻ q, G q ∂fullLaw n) = weigh (burden γ b φ S) Q := by
      refine (angle_first (f := fun z => ENNReal.ofReal (S.indicator (fun _ => 1) z * R z))
        ((measurable_const.indicator hS).mul hRm).ennreal_ofReal (density_meas hQ)).trans ?_
      rfl
    have h₂ : (∫⁻ q, G (reverseCollision q.1,q.2) ∂fullLaw n) = weigh (burden γ b φ S) Q :=
      (exchange_preserving.lintegral_comp hGm).trans h₁
    have h₃ : (∫⁻ q, W q ∂fullLaw n) = ENNReal.ofReal (A^2) * (2 * weigh (burden γ b φ S) Q) := by
      refine (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans ?_
      rw [lintegral_add_left hGm,h₁,h₂,two_mul]
    rw [h₃]
    calc ENNReal.ofReal (A^2) * (2 * weigh (burden γ b φ S) Q)
        ≤ ENNReal.ofReal (A^2) * (2 * ENNReal.ofReal w) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW (by norm_num)) (by positivity)
      _ = ENNReal.ofReal (2*A^2*w) := by
          rw [show 2*A^2*w = A^2*(2*w) by ring,ENNReal.ofReal_mul (sq_nonneg A),
            ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
          norm_num
  let I (q : Collision × State n) : ℝ :=
    S.indicator (fun _ => 1) q.1 * (rateAt B q.1 * (before Q q - after Q q) * J q)
  have hle : ∀ᵐ q ∂fullLaw n, ENNReal.ofReal |I q| ≤ (E q * W q) ^ (1/2:ℝ) := by
    filter_upwards [ae_lt_top hEm hEf.ne] with q hq
    by_cases hz : q.1 ∈ S
    · have h₁ := flux_point (j := J q) (hB0 q.1) (ha0 q) (hb0 q) hq
      have h₂ : |I q| = |rateAt B q.1 * (after Q q - before Q q) * J q| := by
        simp only [I,indicator_of_mem hz,one_mul]
        rw [← abs_neg]
        congr 1
        ring
      rw [h₂]
      refine h₁.trans (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num))
      have h₃ : rateAt B q.1 * (J q)^2 ≤ A^2 * R q.1 := by
        have k₁ : (J q)^2 ≤ A^2 * ∑ i, (jump (φ i) q.1)^2 := by
          rw [← sq_abs]
          refine (pow_le_pow_left₀ (abs_nonneg _) (hJA q) 2).trans ?_
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (leaps_square _) (sq_nonneg _)
        have k₂ : 0 ≤ ∑ i, (jump (φ i) q.1)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        calc rateAt B q.1 * (J q)^2 ≤ rateAt (power γ b) q.1 * (A^2 * ∑ i, (jump (φ i) q.1)^2) :=
              mul_le_mul (hBp _) k₁ (sq_nonneg _) (rate_nonneg _ _ _)
          _ = A^2 * R q.1 := by
              simp only [R,Transport.scaledJump,Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
      simp only [W,hGr]
      simp only [G,indicator_of_mem hz,one_mul]
      rw [← mul_add,← ENNReal.ofReal_add (hb0 q) (ha0 q),← ENNReal.ofReal_mul (hR0 _),
        ← ENNReal.ofReal_mul (sq_nonneg A)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc rateAt B q.1 * J q^2 * (after Q q + before Q q)
          ≤ A^2 * R q.1 * (after Q q + before Q q) :=
            mul_le_mul_of_nonneg_right h₃ (add_nonneg (ha0 q) (hb0 q))
        _ = _ := by ring
    · simp [I,indicator_of_notMem hz]
  have hbd : (∫⁻ q, ENNReal.ofReal |I q| ∂fullLaw n) ≤ (4 * D * ENNReal.ofReal (2*A^2*w)) ^ (1/2:ℝ) := by
    refine (lintegral_mono_ae hle).trans ((root_product_lintegral hEm hWm).trans ?_)
    rw [hE]
    exact ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left hWint (by positivity)) (by norm_num)
  have hfin : (4 * D * ENNReal.ofReal (2*A^2*w)) ^ (1/2:ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hD.ne) ENNReal.ofReal_ne_top)
  have hIm : Measurable I := hSm.mul ((hrm.mul (hbm.sub ham)).mul hJ)
  have hi : Integrable I (fullLaw n) := by
    refine ⟨hIm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact hbd.trans_lt hfin
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) hi.abs.aestronglyMeasurable]
  refine (ENNReal.toReal_mono hfin.ne hbd).trans (le_of_eq ?_)
  rw [← ENNReal.toReal_rpow,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ← Real.sqrt_eq_rpow]
  have h4 : ((4:ℝ≥0∞)).toReal = 4 := by norm_num
  rw [h4,show 4 * D.toReal * (2*A^2*w) = A^2 * ((8*w) * D.toReal) by ring,
    Real.sqrt_mul (sq_nonneg A),Real.sqrt_sq hA,Real.sqrt_mul (by positivity)]
  ring


theorem production_cage {B : Kernel} (hB : Measurable (Function.uncurry B)) {Q : Law (n+2)} (hQ : Measurable Q) (E : ℝ) :
    productionN B (cage E Q) ≤ productionN B Q := by
  rw [production_join hB hQ,production_join hB (cage_meas hQ E)]
  refine ENNReal.div_le_div_right (lintegral_mono fun q => ?_) 4
  dsimp only
  rw [before_cage,after_cage]
  unfold gate
  by_cases h : join q.1.1 q.2 ∈ calmSet n E
  · rw [indicator_of_mem h,one_mul,one_mul]
  · rw [indicator_of_notMem h,zero_mul,zero_mul]
    simp [diss]

/-- One bound for the current of the restricted states through any symmetric set. -/
theorem current_cage (hb : Measurable b) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) : ∃ A, 0 ≤ A ∧
    ∀ (n : ℕ) (r : ℝ≥0∞) (E : ℝ) (Q : Law (n+2)), r ≠ ⊤ → SymmetricProb Q → productionN (hardCut γ b r) Q < ⊤ →
      ∀ S, MeasurableSet S → (∀ z, reverseCollision z ∈ S ↔ z ∈ S) → ∀ w, 0 ≤ w →
      weigh (burden γ b φ S) (cage E Q) ≤ ENNReal.ofReal w →
      Integrable (fun q => S.indicator (fun _ => 1) q.1 * (rateAt (hardCut γ b r) q.1 *
        (before (cage E Q) q - after (cage E Q) q) * shift ψ φ q)) (fullLaw n) ∧
      |current (hardCut γ b r) ψ φ S (cage E Q)| ≤ A * Real.sqrt w * Real.sqrt (productionN (hardCut γ b r) Q).toReal := by
  obtain ⟨M,hM,h⟩ := tests_bound hφ
  obtain ⟨A,hA,_,hA'⟩ := coarse_step hψ M
  refine ⟨A * Real.sqrt 8,by positivity,fun n r E Q hr hQ hD S hS hs w hw hW => ?_⟩
  have hD' := production_cage (hard_meas γ hb hr) hQ.1 E
  obtain ⟨hi,hle⟩ := cage_flux hb hφ (hard_meas γ hb hr) (hard_nn γ b hr) (hard_le γ b hr) (cage_meas hQ.1 E)
    (cage_nn hQ.2.1 E) hS hs (shift_meas hψ hφ) hA (shift_bound hM h hA') (hD'.trans_lt hD) hw hW
  refine ⟨hi,?_⟩
  rw [current,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),div_le_iff₀ (by norm_num)]
  refine (abs_integral_le_integral_abs.trans hle).trans ?_
  rw [Real.sqrt_mul (by norm_num)]
  have h₁ : Real.sqrt (productionN (hardCut γ b r) (cage E Q)).toReal ≤ Real.sqrt (productionN (hardCut γ b r) Q).toReal :=
    Real.sqrt_le_sqrt (ENNReal.toReal_mono hD.ne hD')
  have h₂ : 0 ≤ A * (Real.sqrt 8 * Real.sqrt w) := by positivity
  have h₃ := mul_le_mul_of_nonneg_left h₁ h₂
  have : 0 ≤ A * (Real.sqrt 8 * Real.sqrt w) * Real.sqrt (productionN (hardCut γ b r) Q).toReal := by positivity
  nlinarith

/-- The weak equation for the restricted states. -/
theorem cage_balance {B : Kernel} {P : ℝ → Law (n+2)} (hs : ∀ t, 0 ≤ t → SymmetricProb (P t)) (hW : WeakMaster B P)
    (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) (E : ℝ) {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) :
    (∫ V, cage E (P t) V * cyl ψ φ (cloud V)) - (∫ V, cage E (P s) V * cyl ψ φ (cloud V)) =
      ∫ τ in Ioc s t, current B ψ φ univ (cage E (P τ)) := by
  obtain ⟨c,hc⟩ := cyl_bdd hψ hφ
  have hg (V : State (n+2)) : |gate E V| ≤ 1 := by rw [abs_of_nonneg (gate_nn E V)]; exact gate_le E V
  have hm : Measurable (fun V : State (n+2) => gate E V * cyl ψ φ (cloud V)) := (gate_meas E).mul (observable_meas hψ hφ)
  have hb (V : State (n+2)) : |gate E V * cyl ψ φ (cloud V)| ≤ c := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg V)).trans (hc _)
  have h := hW (fun V => gate E V * cyl ψ φ (cloud V)) hm ⟨c,hb⟩
    (fun π V => by rw [gate_perm,cloud_perm]) s t h0 hst
  have hi (τ : ℝ) (hτ : 0 ≤ τ) : Integrable (fun V => cage E (P τ) V * cyl ψ φ (cloud V)) :=
    ((hs τ hτ).2.2.1.mul_bdd (c := c) hm.aestronglyMeasurable (ae_of_all _ hb)).congr
      (ae_of_all _ fun V => by simp only [cage]; ring)
  rw [← integral_sub (hi t (h0.trans hst)) (hi s h0)]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun V => ?_)) (h.trans ?_)
  · simp only [cage]
    ring
  · rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    dsimp only [current]
    rw [← integral_const_mul,← integral_div]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    have e₁ : after (fun V : State (n+2) => gate E V * cyl ψ φ (cloud V)) q =
        gate E (join q.1.1 q.2) * after (fun V => cyl ψ φ (cloud V)) q := by
      change gate E (join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2) * after (fun V => cyl ψ φ (cloud V)) q = _
      rw [gate_after]
    have e₂ : before (fun V : State (n+2) => gate E V * cyl ψ φ (cloud V)) q =
        gate E (join q.1.1 q.2) * before (fun V => cyl ψ φ (cloud V)) q := rfl
    dsimp only
    rw [e₁,e₂,before_cage,after_cage]
    simp only [indicator_univ,one_mul,shift]
    ring

theorem cage_joint {P : ℝ → Law (n+2)} (hP : Measurable (Function.uncurry P)) (E : ℝ) :
    Measurable (Function.uncurry fun τ => cage E (P τ)) :=
  ((gate_meas E).comp measurable_snd).mul hP

/-- A current that the roots of the production and of an integrable weight control. -/
theorem time_bound {f w : ℝ → ℝ} {D : ℝ → ℝ≥0∞} {a C s t : ℝ} (hf : Measurable f) (hD : Measurable D) (hC : 0 ≤ C)
    (hDC : (∫⁻ τ in Ioc s t, D τ) ≤ ENNReal.ofReal C) (hw : IntegrableOn w (Ioc s t))
    (hw0 : ∀ τ ∈ Ioc s t, 0 ≤ w τ) (ha : 0 ≤ a)
    (h : ∀ τ ∈ Ioc s t, D τ < ⊤ → |f τ| ≤ a * Real.sqrt (w τ) * Real.sqrt (D τ).toReal) :
    IntegrableOn f (Ioc s t) ∧ ∀ η > 0, |∫ τ in Ioc s t, f τ| ≤ a/2 * (η*C + (∫ τ in Ioc s t, w τ)/η) := by
  have hfin : (∫⁻ τ in Ioc s t, D τ) ≠ ⊤ := (hDC.trans_lt ENNReal.ofReal_lt_top).ne
  have hDi : IntegrableOn (fun τ => (D τ).toReal) (Ioc s t) := integrable_toReal_of_lintegral_ne_top hD.aemeasurable hfin
  have hDv : (∫ τ in Ioc s t, (D τ).toReal) ≤ C := by
    rw [integral_toReal hD.aemeasurable (ae_lt_top hD hfin)]
    exact ENNReal.toReal_le_of_le_ofReal hC hDC
  have key (η : ℝ) (hη : 0 < η) : Integrable (fun τ => a/2 * (η * (D τ).toReal + w τ/η)) (volume.restrict (Ioc s t)) ∧
      ∀ᵐ τ ∂volume.restrict (Ioc s t), ‖f τ‖ ≤ a/2 * (η * (D τ).toReal + w τ/η) := by
    refine ⟨((hDi.const_mul η).add (hw.div_const η)).const_mul _,?_⟩
    filter_upwards [ae_lt_top hD hfin,ae_restrict_mem measurableSet_Ioc] with τ h₁ h₂
    refine (h τ h₂ h₁).trans ?_
    have hx := Real.sq_sqrt (hw0 τ h₂)
    have hy := Real.sq_sqrt (ENNReal.toReal_nonneg (a := D τ))
    set x := Real.sqrt (w τ)
    set y := Real.sqrt (D τ).toReal
    rw [← hx,← hy]
    have h₃ : x*y ≤ (η*y^2 + x^2/η)/2 := by
      have h₄ : (η*y^2 + x^2/η)/2 - x*y = (η*y-x)^2/(2*η) := by field_simp; ring
      have : 0 ≤ (η*y-x)^2/(2*η) := by positivity
      linarith
    calc a*x*y = a*(x*y) := by ring
      _ ≤ a*((η*y^2 + x^2/η)/2) := mul_le_mul_of_nonneg_left h₃ ha
      _ = _ := by ring
  refine ⟨((key 1 one_pos).1.mono' hf.aestronglyMeasurable (key 1 one_pos).2),fun η hη => ?_⟩
  obtain ⟨h₁,h₂⟩ := key η hη
  have h₃ := norm_integral_le_of_norm_le h₁ h₂
  rw [Real.norm_eq_abs,integral_const_mul,integral_add (hDi.const_mul η) (hw.div_const η),integral_const_mul,
    integral_div] at h₃
  refine h₃.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hDv hη.le) le_rfl) (by positivity))

/-! ### The collisions with a high rate -/

theorem power_split {p q : ℝ} (hp : 0 ≤ p) (hq : p < q) {δ : ℝ} (hδ : 0 < δ) : ∃ K, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x →
    x^p ≤ K + δ * x^q := by
  have h₁ := tendsto_rpow_neg_atTop (sub_pos.mpr hq)
  obtain ⟨R,hR⟩ := eventually_atTop.1 (h₁.eventually (gt_mem_nhds hδ))
  let S := max R 1
  have hS : 0 < S := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨S^p,Real.rpow_nonneg hS.le _,fun x hx => ?_⟩
  rcases le_total x S with h | h
  · exact (Real.rpow_le_rpow hx h hp).trans (le_add_of_nonneg_right (mul_nonneg hδ.le (Real.rpow_nonneg hx _)))
  · have hx0 : 0 < x := hS.trans_le h
    have h₂ : x^p = x^(-(q-p)) * x^q := by rw [← Real.rpow_add hx0]; congr 1; ring
    rw [h₂]
    refine (mul_le_mul_of_nonneg_right (hR x ((le_max_left _ _).trans h)).le (Real.rpow_nonneg hx _)).trans ?_
    exact le_add_of_nonneg_left (Real.rpow_nonneg hS.le _)

/-- The weight of the collisions with a high rate is small, uniformly in the number of the particles. -/
theorem tail_small (hb : Measurable b) (hγ : 0 ≤ γ) (hφ : ∀ i, IsTest (φ i)) (h0 : 0 ≤ κ) (h2 : κ ≤ 2)
    (hκ : angularMoment b κ < ⊤) {q : ℝ} (hq : γ+κ < q) (u : Vel) (hθ : 0 < θ) (C Γ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ (n : ℕ) (E : ℝ) (Q : Law (n+2)), SymmetricProb Q →
      relativeN Q (maxwellian 1 u θ) ≤ ENNReal.ofReal C →
      weigh (fun p => ENNReal.ofReal (‖p.2‖^q)) (cage E Q) ≤ ENNReal.ofReal Γ →
      weigh (burden γ b φ (lull γ b M)ᶜ) (cage E Q) ≤ ENNReal.ofReal ε := by
  let g := maxwellian 1 u θ
  have hg : Admissible g := (maxwell_state u hθ).1
  obtain ⟨K₀,hK₀,hbK⟩ := burden_le hb hγ hφ h0 h2 hκ
  have hδ : 0 < ε / (3*(|Γ|+1)) := by positivity
  obtain ⟨K₁,hK₁,hsplit⟩ := power_split (add_nonneg hγ h0) hq (show 0 < ε / (3*(|Γ|+1)) / (K₀+1) by positivity)
  let K := K₀*K₁
  have hK : 0 ≤ K := by positivity
  let δ := ε / (3*(|Γ|+1))
  have hgrow (S : Set Collision) (p : Pair) : burden γ b φ S p ≤ ENNReal.ofReal K + ENNReal.ofReal δ * ENNReal.ofReal (‖p.2‖^q) := by
    have hx : 0 ≤ ‖p.2‖^q := Real.rpow_nonneg (norm_nonneg _) _
    rw [← ENNReal.ofReal_mul hδ.le,← ENNReal.ofReal_add hK (by positivity)]
    refine (hbK S p).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_mul_of_nonneg_left (hsplit _ (norm_nonneg p.2)) hK₀).trans ?_
    rw [mul_add]
    refine add_le_add le_rfl ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hx
    rw [mul_div_assoc',div_le_iff₀ (by positivity)]
    have : 0 < δ := hδ
    change K₀ * δ ≤ δ * (K₀+1)
    nlinarith
  obtain ⟨η,hη,hsmall⟩ := pair_small (u := u) hθ C (show 0 < ε/(3*(K+1)) by positivity)
  let A (M : ℕ) : Set Pair := {p | ENNReal.ofReal (ε/3) < burden γ b φ (lull γ b M)ᶜ p}
  have hA (M) : MeasurableSet (A M) :=
    measurableSet_lt measurable_const (burden_meas hb hφ (lull_meas hb M).compl)
  have hlim : Tendsto (fun M => ∫⁻ p in A M, ENNReal.ofReal (binaryDensity g p)) atTop (𝓝 0) := by
    have hm : Measurable (fun p => ENNReal.ofReal (binaryDensity g p)) := (binary_measurable hg.1).ennreal_ofReal
    have hfin : (∫⁻ p, ENNReal.ofReal (binaryDensity g p)) ≠ ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (binary_integrable hg.2.2.1) (ae_of_all _ (binary_nn hg))]
      exact ENNReal.ofReal_ne_top
    have := tendsto_lintegral_of_dominated_convergence (μ := (volume : Measure Pair))
      (F := fun M => (A M).indicator fun p => ENNReal.ofReal (binaryDensity g p)) (f := fun _ => 0)
      (fun p => ENNReal.ofReal (binaryDensity g p)) (fun M => hm.indicator (hA M))
      (fun M => ae_of_all _ fun p => indicator_le_self _ _ p) hfin (ae_of_all _ fun p => ?_)
    · simp only [lintegral_indicator (hA _),lintegral_zero] at this
      exact this
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(burden_vanish hb hγ hφ h0 h2 hκ p).eventually
        (gt_mem_nhds (ENNReal.ofReal_pos.mpr (show 0 < ε/3 by positivity)))] with M hM
      rw [indicator_of_notMem]
      exact fun h' => lt_asymm h' hM
  filter_upwards [hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))] with M hM n E Q hQ hrel hΓ
  have hs := hsmall n Q hQ hrel (A M) (hA M) hM.le
  have hpt (p) : burden γ b φ (lull γ b M)ᶜ p ≤ (ENNReal.ofReal (ε/3) + ENNReal.ofReal K * (A M).indicator (fun _ => 1) p) +
      ENNReal.ofReal δ * ENNReal.ofReal (‖p.2‖^q) := by
    by_cases hp : p ∈ A M
    · rw [indicator_of_mem hp,mul_one]
      exact (hgrow _ p).trans (add_le_add le_add_self le_rfl)
    · rw [indicator_of_notMem hp,mul_zero,add_zero]
      exact (not_lt.mp hp).trans le_self_add
  have hind : Measurable ((A M).indicator fun _ => (1:ℝ≥0∞)) := measurable_const.indicator (hA M)
  have hcm := cage_meas hQ.1 E
  refine (weigh_mono hpt _).trans ?_
  rw [weigh_add (F := fun p => ENNReal.ofReal (ε/3) + ENNReal.ofReal K * (A M).indicator (fun _ => 1) p)
      (G := fun p => ENNReal.ofReal δ * ENNReal.ofReal (‖p.2‖^q)) (measurable_const.add (hind.const_mul _)) hcm,
    weigh_add (F := fun _ => ENNReal.ofReal (ε/3)) (G := fun p => ENNReal.ofReal K * (A M).indicator (fun _ => 1) p)
      measurable_const hcm,weigh_mul ENNReal.ofReal_ne_top,weigh_mul ENNReal.ofReal_ne_top]
  have h₂ : weigh ((A M).indicator fun _ => 1) (cage E Q) ≤ ENNReal.ofReal (ε/(3*(K+1))) := by
    refine le_trans ?_ hs
    unfold weigh
    rw [← lintegral_indicator ((hA M).prod MeasurableSet.univ)]
    refine lintegral_mono fun x => ?_
    dsimp only
    by_cases hx : x.1 ∈ A M
    · rw [indicator_of_mem hx,indicator_of_mem (show x ∈ A M ×ˢ univ from ⟨hx,mem_univ _⟩),one_mul]
      exact ENNReal.ofReal_le_ofReal (cage_le hQ.2.1 E _)
    · rw [indicator_of_notMem hx,zero_mul]
      exact bot_le
  have hδ0 : 0 ≤ δ := hδ.le
  calc weigh (fun _ => ENNReal.ofReal (ε/3)) (cage E Q) + ENNReal.ofReal K * weigh ((A M).indicator fun _ => 1) (cage E Q) +
        ENNReal.ofReal δ * weigh (fun p => ENNReal.ofReal (‖p.2‖^q)) (cage E Q)
      ≤ ENNReal.ofReal (ε/3) + ENNReal.ofReal K * ENNReal.ofReal (ε/(3*(K+1))) + ENNReal.ofReal δ * ENNReal.ofReal |Γ| :=
        add_le_add (add_le_add (weigh_const hQ E _) (mul_le_mul_of_nonneg_left h₂ (by positivity)))
          (mul_le_mul_of_nonneg_left (hΓ.trans (ENNReal.ofReal_le_ofReal (le_abs_self Γ))) (by positivity))
    _ = ENNReal.ofReal (ε/3 + K * (ε/(3*(K+1))) + δ * |Γ|) := by
        rw [← ENNReal.ofReal_mul hK,← ENNReal.ofReal_mul hδ0,← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        have k₁ : K * (ε/(3*(K+1))) ≤ ε/3 := by
          rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        have k₂ : δ * |Γ| ≤ ε/3 := by
          simp only [δ]
          rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [abs_nonneg Γ]
        linarith

end Kinetic.NoCut
end
