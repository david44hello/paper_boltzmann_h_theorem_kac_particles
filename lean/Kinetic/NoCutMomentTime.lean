module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutMomentB
public import Kinetic.NoCutMomentEnd

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut
open Kac Kac.Flow Kac.Hard

variable {n m : ℕ} {γ R E c₀ c₁ : ℝ} {b : ℝ → ℝ} {Q : Law (n+2)}

/-! ### Means of one particle over the states with bounded energy -/

/-- A continuous function of one particle is bounded on these states. -/
theorem calm_cont {F : Vel → ℝ} (hF : Continuous F) (R : ℝ) :
    ∃ C, ∀ V : State (n+2), cool R V ≠ 0 → ∀ i, |F (V i)| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Vel) (Real.sqrt R)).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨C,fun V hV i => hC (V i) ?_⟩
  rw [mem_closedBall_zero_iff]
  exact Real.le_sqrt_of_sq_le (calm_one hV i)

/-- All particles have the same mean. -/
theorem calm_all (hQ : SymmetricProb Q) {F : Vel → ℝ} (hF : Continuous F) :
    (∫ V, Q V * (cool R V * ∑ i, F (V i))) = ((n+2 : ℕ) : ℝ) * ∫ V, Q V * (cool R V * F (V 0)) := by
  obtain ⟨C,hC⟩ := calm_cont (n := n) hF R
  have hm (i : Fin (n+2)) : Measurable (fun V : State (n+2) => F (V i)) := hF.measurable.comp (measurable_pi_apply i)
  have h₁ (i : Fin (n+2)) : (∫ V, Q V * (cool R V * F (V i))) = ∫ V, Q V * (cool R V * F (V 0)) := by
    have hm₀ : Measurable (fun V : State (n+2) => cool R V * F (V 0)) := (cool_meas R).mul (hm 0)
    rw [← perm_mean hQ (Equiv.swap 0 i) hm₀]
    refine integral_congr_ae (ae_of_all _ fun V => ?_)
    simp only [Function.comp_apply,Equiv.swap_apply_left,cool_inv R (inv_perm (Equiv.swap 0 i) V)]
  have h₂ (V : State (n+2)) : Q V * (cool R V * ∑ i, F (V i)) = ∑ i, Q V * (cool R V * F (V i)) := by
    rw [Finset.mul_sum,Finset.mul_sum]
  simp_rw [h₂]
  rw [integral_finsetSum _ fun i _ => calm_int hQ (hm i) C fun V hV => hC V hV i]
  simp only [h₁,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- The mean energy of one particle. -/
theorem calm_mean (hE : 0 ≤ E) (hQ : SymmetricProb Q) :
    (∫ V, Q V * (cool (((n+2 : ℕ) : ℝ)*E) V * ‖V 0‖^2)) ≤ E := by
  have hN : (0:ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
  have h₁ := calm_all (R := ((n+2 : ℕ) : ℝ)*E) hQ (F := fun v => ‖v‖^2) (by fun_prop)
  have h₂ : (∫ V, Q V * (cool (((n+2 : ℕ) : ℝ)*E) V * ∑ i, ‖V i‖^2)) ≤ ∫ V, Q V * (((n+2 : ℕ) : ℝ)*E) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun V => mul_nonneg (hQ.2.1 V) (mul_nonneg (cool_nn _ V)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (hQ.2.2.1.mul_const _) (ae_of_all _ fun V => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (hQ.2.1 V)
    by_cases hV : cool (((n+2 : ℕ) : ℝ)*E) V = 0
    · rw [hV,zero_mul]; positivity
    · exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) (cool_le _ V)).trans (calm_sum hV)
  rw [h₁,integral_mul_const,hQ.2.2.2.1,one_mul] at h₂
  exact le_of_mul_le_mul_left h₂ hN

/-- The drift of the powers at each level. -/
theorem level_drift (hγ : 0 < γ) (h1 : γ ≤ 1) (hE : 0 ≤ E) (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) (m : ℕ) :
    ∃ H, 0 ≤ H ∧ ∀ (n : ℕ) (Q : Law (n+2)), SymmetricProb Q → ∀ z : ℝ, 1 ≤ z →
      (∫ V, Q V * (cool (((n+2 : ℕ) : ℝ)*E) V * driftPow γ c₀ c₁ E m (V 0))) ≤
        -(c₀*z) * (∫ V, Q V * (cool (((n+2 : ℕ) : ℝ)*E) V * (‖V 0‖^2)^(m+2))) + H*z^(1+(2*(m:ℝ)+2)/γ) := by
  have hX := mixConst_nn m
  obtain ⟨H,hH,hb⟩ := level_bound (c₀ := 2*c₀) (a := 2*c₀*(1+2*E)) (d := 12*c₁*mixConst m*E) hγ h1
    (by positivity) (by positivity) (by positivity) m
  refine ⟨H*E,by positivity,fun n Q hQ z hz => ?_⟩
  have hz0 : 0 < z := by linarith
  let M : ℝ := z^(1/γ)
  have hM : 1 ≤ M := Real.one_le_rpow hz (by positivity)
  have hMγ : M^γ = z := by
    simp only [M]
    rw [← Real.rpow_mul hz0.le,one_div,inv_mul_cancel₀ hγ.ne',Real.rpow_one]
  have hMm : (M^2)^(m+1) = z^((2*(m:ℝ)+2)/γ) := by
    simp only [M]
    rw [← pow_mul,← Real.rpow_natCast,← Real.rpow_mul hz0.le]
    congr 1
    push_cast
    ring
  have hzz : M^γ*(M^2)^(m+1) = z^(1+(2*(m:ℝ)+2)/γ) := by
    rw [hMγ,hMm,Real.rpow_add hz0,Real.rpow_one]
  have cγ : Continuous fun v : Vel => ‖v‖^γ := continuous_norm.rpow_const fun _ => Or.inr hγ.le
  have cD : Continuous fun v : Vel => driftPow γ c₀ c₁ E m v := by
    unfold driftPow
    fun_prop
  have c₁' : Continuous fun v : Vel => (‖v‖^2)^(m+2) := by fun_prop
  have c₂' : Continuous fun v : Vel => ‖v‖^2 := by fun_prop
  have cG : Continuous fun v : Vel => -(c₀*z)*(‖v‖^2)^(m+2) + H*z^(1+(2*(m:ℝ)+2)/γ)*‖v‖^2 := by fun_prop
  set R := ((n+2 : ℕ) : ℝ)*E
  obtain ⟨C₁,hC₁⟩ := calm_cont (n := n) cD R
  obtain ⟨C₂,hC₂⟩ := calm_cont (n := n) cG R
  obtain ⟨C₃,hC₃⟩ := calm_cont (n := n) c₁' R
  obtain ⟨C₄,hC₄⟩ := calm_cont (n := n) c₂' R
  have hm {F : Vel → ℝ} (hF : Continuous F) : Measurable (fun V : State (n+2) => F (V 0)) :=
    hF.measurable.comp (measurable_pi_apply 0)
  have key := calm_mono (R := R) hQ (hm cD) (hm cG) (max C₁ C₂)
    (fun V hV => ⟨(hC₁ V hV 0).trans (le_max_left _ _),(hC₂ V hV 0).trans (le_max_right _ _)⟩) fun V _ => by
      have h := hb M ‖V 0‖ hM (norm_nonneg _)
      rw [hzz,hMγ] at h
      unfold driftPow
      refine h.trans (le_of_eq ?_)
      ring
  refine key.trans ?_
  have i₁ := calm_int (R := R) hQ (hm c₁') C₃ fun V hV => hC₃ V hV 0
  have i₂ := calm_int (R := R) hQ (hm c₂') C₄ fun V hV => hC₄ V hV 0
  have e (V : State (n+2)) : Q V * (cool R V * (-(c₀*z)*(‖V 0‖^2)^(m+2) + H*z^(1+(2*(m:ℝ)+2)/γ)*‖V 0‖^2)) =
      -(c₀*z)*(Q V * (cool R V * (‖V 0‖^2)^(m+2))) + H*z^(1+(2*(m:ℝ)+2)/γ)*(Q V * (cool R V * ‖V 0‖^2)) := by ring
  simp_rw [e]
  rw [integral_add (i₁.const_mul _) (i₂.const_mul _),integral_const_mul,integral_const_mul]
  have h₁ := mul_le_mul_of_nonneg_left (calm_mean hE hQ) (show 0 ≤ H*z^(1+(2*(m:ℝ)+2)/γ) by positivity)
  linarith

/-- The moment of a law on the states with bounded energy. -/
theorem calm_moment (hQ : SymmetricProb Q) (m : ℕ) :
    (∫⁻ V in calmSet n E, ENNReal.ofReal ((‖V 0‖^2)^(m+2)) ∂lawOf Q) =
      ENNReal.ofReal (∫ V, Q V * (cool (((n+2 : ℕ) : ℝ)*E) V * (‖V 0‖^2)^(m+2))) := by
  have cF : Continuous fun v : Vel => (‖v‖^2)^(m+2) := by fun_prop
  obtain ⟨C,hC⟩ := calm_cont (n := n) cF (((n+2 : ℕ) : ℝ)*E)
  have hm : Measurable (fun V : State (n+2) => (‖V 0‖^2)^(m+2)) := by fun_prop
  have hi := calm_int hQ hm C fun V hV => hC V hV 0
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun V =>
    mul_nonneg (hQ.2.1 V) (mul_nonneg (cool_nn _ V) (by positivity))),← lintegral_indicator (calm_meas' n E)]
  unfold lawOf
  rw [lintegral_withDensity_eq_lintegral_mul _ hQ.1.ennreal_ofReal (hm.ennreal_ofReal.indicator (calm_meas' n E))]
  refine lintegral_congr fun V => ?_
  rw [Pi.mul_apply]
  by_cases hV : V ∈ calmSet n E
  · have h₁ : cool (((n+2 : ℕ) : ℝ)*E) V = 1 := if_pos hV
    rw [indicator_of_mem hV,h₁,one_mul,ENNReal.ofReal_mul (hQ.2.1 V)]
  · have h₁ : cool (((n+2 : ℕ) : ℝ)*E) V = 0 := if_neg hV
    rw [indicator_of_notMem hV,h₁,zero_mul,mul_zero,mul_zero,ENNReal.ofReal_zero]

/-! ### The time -/

/-- The powers of the energies along a system that lives where the energy is bounded. -/
theorem pile_time {K : Kernel} (hK : Kac.Mild K) {W : ℝ → Law (n+2)} (hW : MasterAt K W) (hR : 0 ≤ R) (m : ℕ) {t : ℝ} :
    let I := fun τ => ∫ q, rateAt K q.1 * (before (W τ) q - after (W τ) q) * (after (pile m R) q - before (pile m R) q) ∂fullLaw n
    IntegrableOn I (Ioc 0 t) ∧ ∀ s, 0 ≤ s →
      (∫ V, W s V * (cool R V * (‖V 0‖^2)^(m+2))) - (∫ V, W 0 V * (cool R V * (‖V 0‖^2)^(m+2))) = ∫ τ in Ioc 0 s, I τ/4 := by
  intro I
  have hN : (0:ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
  have hb := pile_bound (n := n) (m := m) hR
  refine ⟨(drive_dual hK hW (t := t) le_rfl (L := fun _ => pile m R) (pile_meas.comp measurable_snd) (fun _ => hb)
    (fun _ _ π => ae_of_all _ (pile_perm π))).2.1,fun s hs => ?_⟩
  have h := weak_of_master hK hW (pile m R) pile_meas ⟨_,hb⟩ pile_perm 0 s le_rfl hs
  have hi (r : ℝ) (hr : 0 ≤ r) : Integrable (fun V => pile m R V * W r V) :=
    (hW.2 r hr).1.2.2.1.bdd_mul pile_meas.aestronglyMeasurable (ae_of_all _ hb)
  have he (r : ℝ) (hr : 0 ≤ r) : (∫ V, pile m R V * W r V) =
      ((n+2 : ℕ) : ℝ) * ∫ V, W r V * (cool R V * (‖V 0‖^2)^(m+2)) := by
    rw [← calm_all (hW.2 r hr).1 (F := fun v => (‖v‖^2)^(m+2)) (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun V => mul_comm _ _)
  simp_rw [mul_sub] at h
  rw [integral_sub (hi s hs) (hi 0 le_rfl),he s hs,he 0 le_rfl] at h
  rw [integral_div]
  refine mul_left_cancel₀ hN.ne' ?_
  rw [mul_sub,h]
  simp only [I]
  simp_rw [mul_sub]
  ring

/-- The drift of the powers gives the gain of the moments at all positive times. -/
theorem even_of_drift (h : Steep γ b) (hγ : 0 < γ) (hd : Drifts γ b) : EvenGains γ b := by
  obtain ⟨r₀,hr₀,c₀,hc₀,c₁,hc₁,hD⟩ := hd
  intro E hE
  refine ⟨r₀,hr₀,fun m => ?_⟩
  obtain ⟨H,hH,hL⟩ := level_drift hγ h.hi hE hc₀ hc₁ m
  obtain ⟨C,hC,hG⟩ := gain_ode (κ := c₀/4) (H := H/4) (g := (2*(m:ℝ)+2)/γ) (by positivity) (by positivity) (by positivity)
  refine ⟨C,hC,fun n r P hr hP t ht => ?_⟩
  have hr0 : 0 < r := hr₀.trans_le hr
  have hcut : hardCut γ b (ENNReal.ofReal r) = power γ (cap b r) := by
    rw [hardCut_cap ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hr0.le]
  rw [hcut] at hP
  have hbm := cap_meas h.ang.1 r
  have hA (θ : ℝ) (_ : θ ∈ Icc 0 Real.pi) := cap_top (b := b) hr0.le θ
  have hS (s : ℝ) (hs : 0 ≤ s) := (hP.2 s hs).1
  rw [calm_moment (hS t ht.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  set R := ((n+2 : ℕ) : ℝ)*E with hRdef
  have hR : 0 ≤ R := by positivity
  have hB : 0 ≤ C*(1+t^(-((2*(m:ℝ)+2)/γ))) := by positivity
  have hci (s : ℝ) (hs : 0 ≤ s) : Integrable (fun V => cool R V * P s V) :=
    (hS s hs).2.2.1.bdd_mul (c := 1) (cool_meas R).aestronglyMeasurable (ae_of_all _ (cool_abs R))
  have hc0 (s : ℝ) (hs : 0 ≤ s) (V : State (n+2)) : 0 ≤ cool R V * P s V := mul_nonneg (cool_nn R V) ((hS s hs).2.1 V)
  have hmass := cool_mass h.lo h.hi hbm hA hP R ht.le
  have hcc (V : State (n+2)) : cool R V * cool R V = cool R V := by unfold cool; split_ifs <;> norm_num
  obtain ⟨M,hMe⟩ : ∃ M, M = ∫ V, cool R V * P 0 V := ⟨_,rfl⟩
  have hM0 : 0 ≤ M := by rw [hMe]; exact integral_nonneg (hc0 0 le_rfl)
  have hM1 : M ≤ 1 := by
    rw [hMe,← (hS 0 le_rfl).2.2.2.1]
    exact integral_mono (hci 0 le_rfl) (hS 0 le_rfl).2.2.1 fun V => mul_le_of_le_one_left ((hS 0 le_rfl).2.1 V) (cool_le R V)
  rcases hM0.eq_or_lt with hz | hz
  · -- no mass where the energy is bounded
    rw [← hMe,← hz] at hmass
    have h₁ := (integral_eq_zero_iff_of_nonneg (hc0 t ht.le) (hci t ht.le)).mp hmass
    have h₂ : (∫ V, P t V * (cool R V * (‖V 0‖^2)^(m+2))) = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [h₁] with V hV
      have h₃ : cool R V * P t V = 0 := hV
      calc P t V * (cool R V * (‖V 0‖^2)^(m+2)) = (cool R V * P t V) * (‖V 0‖^2)^(m+2) := by ring
        _ = 0 := by rw [h₃,zero_mul]
    rw [h₂]
    exact hB
  · obtain ⟨ρ,hρ⟩ : ∃ ρ, ρ = max (1+2*R) r := ⟨_,rfl⟩
    have hρ₁ : 1+2*R ≤ ρ := hρ ▸ le_max_left _ _
    have hρ₂ : r ≤ ρ := hρ ▸ le_max_right _ _
    obtain ⟨K,hKe⟩ : ∃ K : Kernel, K = cutoff γ (cap b r) (ENNReal.ofReal ρ) := ⟨_,rfl⟩
    have hK : Kac.Mild K := hKe ▸ mild_cutoff hbm ENNReal.ofReal_lt_top
    obtain ⟨W,hWe⟩ : ∃ W : ℝ → Law (n+2), W = fun t V => M⁻¹ * (cool R V * P t V) := ⟨_,rfl⟩
    have hW : MasterAt K W := by
      rw [hKe,hWe,hMe]
      exact cool_one h.lo h.hi hbm hA hP hρ₁ hρ₂ (by rw [← hMe]; exact hz)
    have hrate (q : Collision × State n) (hq : before (cool R) q ≠ 0) :
        rateAt K q.1 = rateAt (hardCut γ b (ENNReal.ofReal r)) q.1 := by
      have := cool_rate (b := cap b r) h.lo h.hi hA hρ₁ hρ₂ (V := join q.1.1 q.2) hq (i := 0) (j := 1) (by simp) q.1.2
      have e : join q.1.1 q.2 0 - join q.1.1 q.2 1 = q.1.1.2 := by
        change (q.1.1.1 + (1/2:ℝ) • q.1.1.2) - (q.1.1.1 - (1/2:ℝ) • q.1.1.2) = _
        module
      rw [e] at this
      rw [hcut,hKe]
      exact this
    obtain ⟨hI,hy⟩ := pile_time (t := t) hK hW hR m
    have hlast := hG (fun s => ∫ V, W s V * (cool R V * (‖V 0‖^2)^(m+2))) _ t ht (hI.div_const 4) (fun s hs => hy s hs.1) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ z hz1
      have hQ := (hW.2 τ hτ.1.le).1
      have h₁ := hD n m E r hE hr K hK (W τ) hQ (fun V hV => by
        rw [hWe]
        change M⁻¹ * (cool R V * P τ V) = 0
        rw [hV,zero_mul,mul_zero]) hrate
      have h₂ := h₁.trans (hL n (W τ) hQ z hz1)
      rw [← hRdef] at h₂
      linarith)
    have hfin : (∫ V, W t V * (cool R V * (‖V 0‖^2)^(m+2))) = M⁻¹ * ∫ V, P t V * (cool R V * (‖V 0‖^2)^(m+2)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun V => ?_)
      rw [hWe]
      calc M⁻¹ * (cool R V * P t V) * (cool R V * (‖V 0‖^2)^(m+2)) =
            M⁻¹ * (P t V * ((cool R V * cool R V) * (‖V 0‖^2)^(m+2))) := by ring
        _ = M⁻¹ * (P t V * (cool R V * (‖V 0‖^2)^(m+2))) := by rw [hcc]
    have hlast' : M⁻¹ * (∫ V, P t V * (cool R V * (‖V 0‖^2)^(m+2))) ≤ C*(1+t^(-((2*(m:ℝ)+2)/γ))) := hfin ▸ hlast
    rw [inv_mul_le_iff₀ hz] at hlast'
    exact hlast'.trans (mul_le_of_le_one_left hB hM1)

end Kinetic.NoCut
end
