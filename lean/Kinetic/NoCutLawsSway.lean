module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutLawsFed
public import Kinetic.NoCutLawsFlux

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Kac Kinetic.Weak
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut

variable {n m : ℕ} {γ κ q β E c C r₀ : ℝ} {b : ℝ → ℝ} {Γ : ℝ → ℝ} {φ : Fin m → Density} {ψ : (Fin m → ℝ) → ℝ}
  {g : Density} {B : Kernel}

/-! ### The mass outside of the restricted set -/

/-- The mass of the states with a higher energy. -/
def spill (E : ℝ) (Q : Law (n+2)) : ℝ := ∫ V, Q V * (1 - gate E V)

theorem spill_int {Q : Law (n+2)} (hQ : SymmetricProb Q) (E : ℝ) : Integrable (fun V => Q V * (1 - gate E V)) :=
  hQ.2.2.1.mul_bdd (c := 1) (measurable_const.sub (gate_meas E)).aestronglyMeasurable (ae_of_all _ fun V => by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (gate_le E V))]
    linarith [gate_nn E V])

theorem spill_nn {Q : Law (n+2)} (hQ : SymmetricProb Q) (E : ℝ) : 0 ≤ spill E Q :=
  integral_nonneg fun V => mul_nonneg (hQ.2.1 V) (sub_nonneg.mpr (gate_le E V))

theorem spill_congr {Q Q' : Law (n+2)} (h : Q =ᵐ[volume] Q') (E : ℝ) : spill E Q = spill E Q' :=
  integral_congr_ae (h.mono fun V hV => by dsimp only; rw [hV])

/-- This mass does not depend on the time. -/
theorem spill_same {P : ℝ → Law (n+2)} (h : Herd B g P) (E : ℝ) {t : ℝ} (ht : 0 ≤ t) : spill E (P t) = spill E (P 0) := by
  let F (x : Vel × ℝ) : ℝ := 1 - {x : Vel × ℝ | x.2 ≤ ((n+2 : ℕ) : ℝ) * E}.indicator (fun _ => 1) x
  have hF : Measurable F := measurable_const.sub (measurable_const.indicator (measurableSet_le measurable_snd measurable_const))
  exact herd_mean h hF ht

/-- The restriction changes a mean value by this mass. -/
theorem cage_gap {Q : Law (n+2)} (hQ : SymmetricProb Q) (E : ℝ) {χ : State (n+2) → ℝ} (hχ : Measurable χ) {a : ℝ}
    (ha : ∀ V, |χ V| ≤ a) : |(∫ V, Q V * χ V) - ∫ V, cage E Q V * χ V| ≤ a * spill E Q := by
  have i₁ : Integrable (fun V => Q V * χ V) :=
    hQ.2.2.1.mul_bdd (c := a) hχ.aestronglyMeasurable (ae_of_all _ ha)
  have hg (V : State (n+2)) : |gate E V * χ V| ≤ a := by
    rw [abs_mul,abs_of_nonneg (gate_nn E V)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (gate_le E V)).trans (ha V)
  have i₂ : Integrable (fun V => cage E Q V * χ V) :=
    (hQ.2.2.1.mul_bdd (c := a) ((gate_meas E).mul hχ).aestronglyMeasurable (ae_of_all _ hg)).congr
      (ae_of_all _ fun V => by simp only [cage,Pi.mul_apply]; ring)
  rw [← integral_sub i₁ i₂,spill,← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((spill_int hQ E).const_mul a) (ae_of_all _ fun V => ?_)
  have h₁ : Q V * χ V - cage E Q V * χ V = (Q V * (1 - gate E V)) * χ V := by simp only [cage]; ring
  have h₂ : 0 ≤ Q V * (1 - gate E V) := mul_nonneg (hQ.2.1 V) (sub_nonneg.mpr (gate_le E V))
  rw [h₁,Real.norm_eq_abs,abs_mul,abs_of_nonneg h₂,mul_comm a]
  exact mul_le_mul_of_nonneg_left (ha V) h₂

/-! ### The growth at the time zero -/

theorem growth_int (hβ : β < 1) (s t : ℝ) : IntegrableOn (fun τ : ℝ => 1 + τ^(-β)) (Ioc s t) := by
  rcases le_total s t with h | h
  · have h₁ := intervalIntegral.intervalIntegrable_rpow' (a := s) (b := t) (r := -β) (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h] at h₁
    exact (integrable_const _).add h₁
  · rw [Ioc_eq_empty (not_lt.mpr h)]
    exact integrableOn_empty

theorem growth_le (h0 : 0 ≤ β) (hβ : β < 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ τ in Ioc s t, (1 + τ^(-β))) ≤ (t-s) + (t-s)^(1-β)/(1-β) := by
  have h₁ := intervalIntegral.intervalIntegrable_rpow' (a := s) (b := t) (r := -β) (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst] at h₁
  have h₂ : (∫ τ in Ioc s t, τ^(-β)) = (t^(1-β) - s^(1-β))/(1-β) := by
    rw [← intervalIntegral.integral_of_le hst,integral_rpow (Or.inl (by linarith))]
    have : -β+1 = 1-β := by ring
    rw [this]
  rw [integral_add (integrable_const _) h₁,h₂]
  refine add_le_add (le_of_eq ?_) (div_le_div_of_nonneg_right ?_ (by linarith))
  · rw [setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioc_of_le hst]
  · have h₃ := Real.rpow_add_le_add_rpow (sub_nonneg.mpr hst) hs (show 0 ≤ 1-β by linarith) (by linarith)
    rw [sub_add_cancel] at h₃
    linarith

theorem growth_small (hβ : β < 1) : Tendsto (fun δ : ℝ => δ + δ^(1-β)/(1-β)) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun δ : ℝ => δ + δ^(1-β)/(1-β)) :=
    continuous_id.add ((Real.continuous_rpow_const (by linarith)).div_const _)
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [Real.zero_rpow (by linarith : 1-β ≠ 0),zero_div,add_zero] at h
  exact h

/-! ### Equicontinuity -/

/-- All weights of one restricted system. -/
theorem whole_burden (hm : Menu γ b κ q β) (hb : Measurable b) (hγ : 0 ≤ γ) (hφ : ∀ i, IsTest (φ i)) : ∃ K, 0 ≤ K ∧
    ∀ (n : ℕ) (E c : ℝ) (Γ : ℝ → ℝ) (P : ℝ → Law (n+2)), 0 ≤ c → Fed γ κ q β E c Γ P → ∀ S, ∀ τ > 0,
      weigh (burden γ b φ S) (cage E (P τ)) ≤ ENNReal.ofReal (K*(c*(1+τ^(-β)))) := by
  obtain ⟨K,hK,h⟩ := burden_le hb hγ hφ hm.k0 hm.k2 hm.fin
  refine ⟨K,hK,fun n E c Γ P hc hF S τ hτ => ?_⟩
  have h₁ (p : Pair) : burden γ b φ S p ≤ ENNReal.ofReal K * ENNReal.ofReal (‖p.2‖^(γ+κ)) := by
    rw [← ENNReal.ofReal_mul hK]
    exact h S p
  refine (weigh_mono h₁ _).trans ?_
  rw [weigh_mul ENNReal.ofReal_ne_top,ENNReal.ofReal_mul hK]
  exact mul_le_mul_of_nonneg_left (hF τ hτ).1 (by positivity)

theorem herd_time (hb : Measurable b) {n : ℕ} {ρ : ℝ≥0∞} (hρ : ρ ≠ ⊤) {P : ℝ → Law (n+2)}
    (hH : Herd (hardCut γ b ρ) g P) (hL : Level g C (P 0)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Measurable (fun τ => productionN (hardCut γ b ρ) (P τ)) ∧
      (∫⁻ τ in Ioc s t, productionN (hardCut γ b ρ) (P τ)) ≤ ENNReal.ofReal |C| :=
  ⟨productionN_meas (hard_meas γ hb hρ) hH.meas,(spent hH hL hs hst).trans (ENNReal.ofReal_le_ofReal (le_abs_self C))⟩

theorem near_sway (hm : Menu γ b κ q β) (hb : Measurable b) (hγ : 0 ≤ γ) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i))
    (hc : 0 ≤ c) (C E : ℝ) (Γ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∃ μ > 0, ∀ (n : ℕ) (ρ : ℝ≥0∞) (g : Density)
      (P : ℝ → Law (n+2)), ρ ≠ ⊤ → Herd (hardCut γ b ρ) g P → WeakMaster (hardCut γ b ρ) P → Level g C (P 0) →
      Fed γ κ q β E c Γ P → spill E (P 0) ≤ μ → ∀ s t, 0 ≤ s → s ≤ t → t ≤ s+δ →
        |(∫ V, P t V * cyl ψ φ (cloud V)) - ∫ V, P s V * cyl ψ φ (cloud V)| ≤ ε := by
  obtain ⟨A,hA,hcur⟩ := current_cage (γ := γ) hb hψ hφ
  obtain ⟨K,hK,hW⟩ := whole_burden hm hb hγ hφ
  obtain ⟨a,ha⟩ := cyl_bdd hψ hφ
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (ha (cloud (n := 0) 0))
  let η := ε/(2*(A*|C|+1))
  have hη : 0 < η := by positivity
  have hsm := growth_small hm.b1
  have hlim : Tendsto (fun δ : ℝ => A/2*(K*c*(δ + δ^(1-β)/(1-β))/η)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hsm.const_mul (K*c)).div_const η).const_mul (A/2)
  obtain ⟨δ,hδ,hδ0⟩ := ((hlim.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).and self_mem_nhdsWithin).exists
  refine ⟨δ,hδ0,ε/(4*(a+1)),by positivity,fun n ρ g P hρ hH hM hL hF hsp s t hs hst hts => ?_⟩
  have ht := hs.trans hst
  have hBm := hard_meas γ hb hρ
  have hobs := observable_meas (n := n) hψ hφ
  have gap (τ : ℝ) (hτ : 0 ≤ τ) : |(∫ V, P τ V * cyl ψ φ (cloud V)) - ∫ V, cage E (P τ) V * cyl ψ φ (cloud V)| ≤ ε/4 := by
    refine (cage_gap (hH.sym τ hτ) E hobs fun V => ha _).trans ?_
    rw [spill_same hH E hτ]
    refine (mul_le_mul_of_nonneg_left hsp ha0).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨hDm,hDC⟩ := herd_time hb hρ hH hL hs hst
  have hmain : |(∫ V, cage E (P t) V * cyl ψ φ (cloud V)) - ∫ V, cage E (P s) V * cyl ψ φ (cloud V)| ≤ ε/2 := by
    rw [cage_balance hH.sym hM hψ hφ E hs hst]
    have h₁ := (time_bound (w := fun τ => K*(c*(1+τ^(-β)))) (a := A) (current_meas hBm (cage_joint hH.meas E) hψ hφ MeasurableSet.univ)
      hDm (abs_nonneg C) hDC (((growth_int hm.b1 s t).const_mul c).const_mul K)
      (fun τ hτ => by have : 0 < τ := hs.trans_lt hτ.1; positivity) hA (fun τ hτ hD => ?_)).2 η hη
    · refine h₁.trans ?_
      have h₂ : (∫ τ in Ioc s t, K*(c*(1+τ^(-β)))) ≤ K*c*(δ + δ^(1-β)/(1-β)) := by
        rw [integral_const_mul,integral_const_mul,← mul_assoc]
        refine mul_le_mul_of_nonneg_left ((growth_le hm.b0 hm.b1 hs hst).trans ?_) (by positivity)
        have h₃ : t-s ≤ δ := by linarith
        have h₄ : 0 < 1-β := by linarith [hm.b1]
        exact add_le_add h₃ (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by linarith) h₃ h₄.le) h₄.le)
      have h₅ : A/2*(η*|C|) ≤ ε/4 := by
        simp only [η]
        rw [show A/2*(ε/(2*(A*|C|+1))*|C|) = ε*(A*|C|)/(4*(A*|C|+1)) by field_simp; ring,div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_nonneg hA (abs_nonneg C)]
      have h₆ : A/2*((∫ τ in Ioc s t, K*(c*(1+τ^(-β))))/η) ≤ A/2*(K*c*(δ + δ^(1-β)/(1-β))/η) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₂ hη.le) (by positivity)
      rw [mul_add]
      linarith
    · have hτ0 : 0 < τ := hs.trans_lt hτ.1
      exact (hcur n ρ E (P τ) hρ (hH.sym τ hτ0.le) hD univ MeasurableSet.univ (fun z => by simp) _
        (by positivity) (hW n E c Γ P hc hF univ τ hτ0)).2
  have h₁ := abs_le.mp (gap s hs)
  have h₂ := abs_le.mp (gap t ht)
  have h₃ := abs_le.mp hmain
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The same without a cut-off. -/
theorem version_sway (hm : Menu γ b κ q β) (hb : Measurable b) (hγ : 0 ≤ γ) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i))
    (hc : 0 ≤ c) (C E : ℝ) (hF : Feeds γ b κ q β E c Γ r₀) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∃ μ > 0,
      ∀ (n : ℕ) (r : ℝ≥0∞) (g : Density) (P P' : ℝ → Law (n+2)), 0 < r → ENNReal.ofReal r₀ ≤ r → HardVersion γ b g r P P' →
      Level g C (P' 0) → spill E (P' 0) ≤ μ → ∀ s t, 0 ≤ s → s ≤ t → t ≤ s+δ →
        |(∫ V, P' t V * cyl ψ φ (cloud V)) - ∫ V, P' s V * cyl ψ φ (cloud V)| ≤ ε := by
  obtain ⟨δ,hδ,μ,hμ,h⟩ := near_sway hm hb hγ hψ hφ hc C E Γ hε
  obtain ⟨a,ha⟩ := cyl_bdd hψ hφ
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (ha (cloud (n := 0) 0))
  have hmc := (cyl_cont hψ hφ).measurable
  refine ⟨δ,hδ,μ,hμ,fun n r g P P' hr hr₀ hP hP0 hsp s t hs hst hts => ?_⟩
  have ht := hs.trans hst
  refine le_of_forall_pos_le_add fun e he => ?_
  obtain ⟨ρ,hρ,hρr,U,h₁,h₂,hU,h₃,h₄⟩ := hP.close {s,t} (by simp [hs,ht]) (e/(2*(a+1))) (by positivity) (max r₀ 1)
  have hρ0 : 0 < ρ := lt_of_lt_of_le (lt_min hr (ENNReal.ofReal_pos.mpr (lt_max_of_lt_right one_pos))) hρr
  have hρ₀ : ENNReal.ofReal r₀ ≤ ρ := (le_min hr₀ (ENNReal.ofReal_le_ofReal (le_max_left _ _))).trans hρr
  have h₅ := h n ρ g U hρ.ne h₁ h₂ (level_congr h₃ hP0) (hF n ρ U hρ.ne hρ0 hρ₀ h₁.sym hU)
    (by rw [spill_congr h₃]; exact hsp) s t hs hst hts
  have gap (τ : ℝ) (hτ : 0 ≤ τ) (hτ' : τ ∈ ({s,t} : Finset ℝ)) :
      |(∫ V, U τ V * cyl ψ φ (cloud V)) - ∫ V, P' τ V * cyl ψ φ (cloud V)| ≤ e/2 := by
    refine (mean_gap (h₁.sym τ hτ) (hP.herd.sym τ hτ) hmc ha).trans ?_
    refine (mul_le_mul_of_nonneg_left (h₄ τ hτ') ha0).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  have h₆ := abs_le.mp (gap s hs (by simp))
  have h₇ := abs_le.mp (gap t ht (by simp))
  have h₈ := abs_le.mp h₅
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Kinetic.NoCut
end
