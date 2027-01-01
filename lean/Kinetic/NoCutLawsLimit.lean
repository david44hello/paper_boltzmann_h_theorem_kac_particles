module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutLawsSway
public import Kinetic.NoCutLawsSide

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Kac Kinetic.Weak ProbabilityTheory
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut

/-! ### The restriction does not matter for the collisions with a bounded rate -/

section gap
variable {n m : ℕ} {γ E : ℝ} {b : ℝ → ℝ} {φ : Fin m → Density} {ψ : (Fin m → ℝ) → ℝ} {r : ℝ≥0∞}

theorem flow_int {R : Law (n+2)} (hR : Measurable R) (h0 : ∀ V, 0 ≤ R V) (hi : Integrable R) :
    Integrable (before R) (fullLaw n) ∧ (∫ q, before R q ∂fullLaw n) = ∫ V, R V ∧
      Integrable (after R) (fullLaw n) ∧ (∫ q, after R q ∂fullLaw n) = ∫ V, R V := by
  have hI : 0 ≤ ∫ V, R V := integral_nonneg h0
  have key {G : Collision × State n → ℝ} (hG : Measurable G) (hG0 : ∀ q, 0 ≤ G q)
      (h : (∫⁻ q, ENNReal.ofReal (G q) ∂fullLaw n) = ENNReal.ofReal (∫ V, R V)) :
      Integrable G (fullLaw n) ∧ (∫ q, G q ∂fullLaw n) = ∫ V, R V := by
    constructor
    · refine ⟨hG.aestronglyMeasurable,?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hG0),h]
      exact ENNReal.ofReal_lt_top
    · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hG0) hG.aestronglyMeasurable,h,ENNReal.toReal_ofReal hI]
  have h₁ : (∫⁻ q, ENNReal.ofReal (before R q) ∂fullLaw n) = ENNReal.ofReal (∫ V, R V) := by
    refine (before_lintegral (F := fun V => ENNReal.ofReal (R V)) hR.ennreal_ofReal).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)]
  have h₂ : (∫⁻ q, ENNReal.ofReal (after R q) ∂fullLaw n) = ENNReal.ofReal (∫ V, R V) := by
    rw [← h₁,← exchange_preserving.lintegral_comp (f := fun q => ENNReal.ofReal (before R q))
      (hR.comp coord_meas).ennreal_ofReal]
    exact lintegral_congr fun q => by rw [before_reverse]
  obtain ⟨a₁,a₂⟩ := key (hR.comp coord_meas) (fun q => h0 _) h₁
  obtain ⟨a₃,a₄⟩ := key (hR.comp coord_after) (fun q => h0 _) h₂
  exact ⟨a₁,a₂,a₃,a₄⟩

theorem lull_rate (hr : r ≠ ⊤) (M : ℕ) (z : Collision) :
    0 ≤ (lull γ b M).indicator (fun _ => 1) z * rateAt (cutoff γ b r) z ∧
      (lull γ b M).indicator (fun _ => 1) z * rateAt (cutoff γ b r) z ≤ (M:ℝ)^2 :=
  ⟨mul_nonneg (ind_nn _ _) (cut_nn γ b hr z),
    (mul_le_mul_of_nonneg_left (cut_le γ b hr z) (ind_nn _ _)).trans (calm_rate M z).2⟩

theorem laws_calm_gap (hb : Measurable b) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) (M : ℕ) : ∃ A, 0 ≤ A ∧
    ∀ (n : ℕ) (r : ℝ≥0∞) (E : ℝ) (Q : Law (n+2)), r ≠ ⊤ → SymmetricProb Q →
      |current (cutoff γ b r) ψ φ (lull γ b M) Q - current (cutoff γ b r) ψ φ (lull γ b M) (cage E Q)| ≤ A * spill E Q := by
  obtain ⟨S,hS,h⟩ := shift_all hψ hφ
  refine ⟨(M:ℝ)^2*S/2,by positivity,fun n r E Q hr hQ => ?_⟩
  have hs := shift_meas (n := n) hψ hφ
  have hrm : Measurable (fun q : Collision × State n => rateAt (cutoff γ b r) q.1) :=
    (cut_meas γ hb hr).comp (show Measurable (fun q : Collision × State n => (q.1.1.2,q.1.2)) by fun_prop)
  have hI : Measurable (fun q : Collision × State n => (lull γ b M).indicator (fun _ => (1:ℝ)) q.1) :=
    (measurable_const.indicator (lull_meas hb M)).comp measurable_fst
  let W (H : Law (n+2)) (q : Collision × State n) : ℝ := (lull γ b M).indicator (fun _ => 1) q.1 *
    (rateAt (cutoff γ b r) q.1 * (before H q - after H q) * shift ψ φ q)
  have hWm {H : Law (n+2)} (hH : Measurable H) : Measurable (W H) :=
    hI.mul ((hrm.mul ((hH.comp coord_meas).sub (hH.comp coord_after))).mul hs)
  have hWb {H : Law (n+2)} (h0 : ∀ V, 0 ≤ H V) (q) : ‖W H q‖ ≤ (M:ℝ)^2*S*(before H q + after H q) := by
    have h₁ := lull_rate (γ := γ) (b := b) hr M q.1
    have h₂ : 0 ≤ before H q := h0 _
    have h₃ : 0 ≤ after H q := h0 _
    have e : W H q = ((lull γ b M).indicator (fun _ => 1) q.1 * rateAt (cutoff γ b r) q.1) * shift ψ φ q * (before H q - after H q) := by
      simp only [W]; ring
    rw [e,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg h₁.1]
    refine mul_le_mul (mul_le_mul h₁.2 (h n q) (abs_nonneg _) (by positivity)) ?_ (abs_nonneg _) (by positivity)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hWi {H : Law (n+2)} (hH : Measurable H) (h0 : ∀ V, 0 ≤ H V) (hi : Integrable H) : Integrable (W H) (fullLaw n) := by
    obtain ⟨a₁,_,a₃,_⟩ := flow_int hH h0 hi
    exact ((a₁.add a₃).const_mul _).mono' (hWm hH).aestronglyMeasurable (ae_of_all _ (hWb h0))
  let R : Law (n+2) := fun V => Q V * (1 - gate E V)
  have hRm : Measurable R := hQ.1.mul (measurable_const.sub (gate_meas E))
  have hR0 (V) : 0 ≤ R V := mul_nonneg (hQ.2.1 V) (sub_nonneg.mpr (gate_le E V))
  obtain ⟨a₁,a₂,a₃,a₄⟩ := flow_int hRm hR0 (spill_int hQ E)
  have hci : Integrable (cage E Q) := hQ.2.2.1.mono' (cage_meas hQ.1 E).aestronglyMeasurable (ae_of_all _ fun V => by
    rw [Real.norm_of_nonneg (cage_nn hQ.2.1 E V)]
    exact cage_le hQ.2.1 E V)
  have hd (q) : W Q q - W (cage E Q) q = W R q := by
    have e₁ : after R q = after Q q * (1 - gate E (join q.1.1 q.2)) := by
      change after Q q * (1 - gate E (join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2)) = _
      rw [gate_after]
    have e₂ : before R q = before Q q * (1 - gate E (join q.1.1 q.2)) := rfl
    simp only [W]
    rw [before_cage,after_cage,e₁,e₂]
    ring
  have hc (H : Law (n+2)) : current (cutoff γ b r) ψ φ (lull γ b M) H = (∫ q, W H q ∂fullLaw n)/4 := rfl
  rw [hc,hc,← sub_div,← integral_sub (hWi hQ.1 hQ.2.1 hQ.2.2.1) (hWi (cage_meas hQ.1 E) (cage_nn hQ.2.1 E) hci),
    abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),div_le_iff₀ (by norm_num)]
  simp_rw [hd]
  have h₁ := norm_integral_le_of_norm_le ((a₁.add a₃).const_mul ((M:ℝ)^2*S)) (ae_of_all _ (hWb hR0))
  rw [Real.norm_eq_abs,integral_const_mul] at h₁
  have h₂ : (∫ q, (before R + after R) q ∂fullLaw n) = 2 * spill E Q := by
    have : (∫ q, (before R + after R) q ∂fullLaw n) = (∫ q, before R q ∂fullLaw n) + ∫ q, after R q ∂fullLaw n := integral_add a₁ a₃
    rw [this,a₂,a₄,spill]
    ring
  rw [h₂] at h₁
  refine h₁.trans (le_of_eq ?_)
  ring

end gap

/-! ### The equation -/

variable {m : ℕ} {γ κ q β E E' c c' C θ : ℝ} {b : ℝ → ℝ} {Γ : ℝ → ℝ} {u : Vel} {φ : Fin m → Density} {ψ : (Fin m → ℝ) → ℝ}
  {n : ℕ → ℕ} {ρ : ℕ → ℝ≥0∞} {U : ∀ k, ℝ → Law (n k + 2)} {Q : ℝ → ProbabilityMeasure Cloud}

/-- The current of the restricted states through the collisions with a high rate, for times away from zero. -/
theorem tail_current (hm : Menu γ b κ q β) (hb : Measurable b) (hγ : 0 ≤ γ) (hθ : 0 < θ) (u : Vel) (hc : 0 ≤ c)
    (hΓ : ∀ x y : ℝ, 0 < x → x ≤ y → Γ y ≤ Γ x) (C E : ℝ) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop, ∀ (n : ℕ) (r : ℝ≥0∞) (P : ℝ → Law (n+2)), r ≠ ⊤ →
      Herd (hardCut γ b r) (maxwellian 1 u θ) P → Level (maxwellian 1 u θ) C (P 0) → Fed γ κ q β E c Γ P →
      |(∫ τ in Ioc s t, current (hardCut γ b r) ψ φ univ (cage E (P τ))) -
        ∫ τ in Ioc s t, current (hardCut γ b r) ψ φ (lull γ b M) (cage E (P τ))| ≤ ε := by
  obtain ⟨A,hA,hcur⟩ := current_cage (γ := γ) hb hψ hφ
  obtain ⟨K,hK,hW⟩ := whole_burden hm hb hγ hφ
  have hts : 0 ≤ t-s := sub_nonneg.mpr hst
  let η := ε/(A*|C|+1)
  have hη : 0 < η := by positivity
  let e := η*ε/(A*(t-s)+1)
  have he : 0 < e := by positivity
  filter_upwards [tail_small hb hγ hφ hm.k0 hm.k2 hm.fin hm.gap u hθ C (Γ s) he] with M hM n r P hr hH hL hF
  have hB := hard_meas γ hb hr
  have hS := lull_meas (γ := γ) hb M
  obtain ⟨hDm,hDC⟩ := herd_time hb hr hH hL hs.le hst
  have hsym (τ : ℝ) (hτ : 0 ≤ τ) := hH.sym τ hτ
  have hw : IntegrableOn (fun τ : ℝ => K*(c*(1+τ^(-β)))) (Ioc s t) := ((growth_int hm.b1 s t).const_mul c).const_mul K
  have hw0 (τ : ℝ) (hτ : τ ∈ Ioc s t) : 0 ≤ K*(c*(1+τ^(-β))) := by have : 0 < τ := hs.trans hτ.1; positivity
  have k₁ (τ : ℝ) (hτ : 0 < τ) (hD : productionN (hardCut γ b r) (P τ) < ⊤) :=
    hcur n r E (P τ) hr (hsym τ hτ.le) hD univ MeasurableSet.univ (fun z => by simp) (K*(c*(1+τ^(-β)))) (by positivity)
      (hW n E c Γ P hc hF univ τ hτ)
  have k₂ (τ : ℝ) (hτ : 0 < τ) (hD : productionN (hardCut γ b r) (P τ) < ⊤) :=
    hcur n r E (P τ) hr (hsym τ hτ.le) hD _ hS (calm_reverse M) (K*(c*(1+τ^(-β)))) (by positivity)
      (hW n E c Γ P hc hF _ τ hτ)
  have k₃ (τ : ℝ) (hτ : s < τ) (hD : productionN (hardCut γ b r) (P τ) < ⊤) :=
    hcur n r E (P τ) hr (hsym τ (hs.trans hτ).le) hD _ hS.compl (compl_reverse (calm_reverse M)) e he.le
      (hM n E (P τ) (hsym τ (hs.trans hτ).le) (herd_sober hH hL (hs.trans hτ).le).level.1
        ((hF τ (hs.trans hτ)).2.trans (ENNReal.ofReal_le_ofReal (hΓ s τ hs hτ.le))))
  have hcm (S : Set Collision) (hS : MeasurableSet S) := current_meas hB (cage_joint hH.meas E) hψ hφ hS
  obtain ⟨i₁,_⟩ := time_bound (hcm univ MeasurableSet.univ) hDm (abs_nonneg C) hDC hw hw0 hA
    (fun τ hτ hD => (k₁ τ (hs.trans hτ.1) hD).2)
  obtain ⟨i₂,_⟩ := time_bound (hcm _ hS) hDm (abs_nonneg C) hDC hw hw0 hA (fun τ hτ hD => (k₂ τ (hs.trans hτ.1) hD).2)
  obtain ⟨_,b₃⟩ := time_bound (w := fun _ => e) (hcm _ hS.compl) hDm (abs_nonneg C) hDC (integrable_const e)
    (fun _ _ => he.le) hA (fun τ hτ hD => (k₃ τ hτ.1 hD).2)
  have heq : (∫ τ in Ioc s t, current (hardCut γ b r) ψ φ univ (cage E (P τ))) -
      (∫ τ in Ioc s t, current (hardCut γ b r) ψ φ (lull γ b M) (cage E (P τ))) =
      ∫ τ in Ioc s t, current (hardCut γ b r) ψ φ (lull γ b M)ᶜ (cage E (P τ)) := by
    rw [← integral_sub i₁ i₂]
    have hfin : (∫⁻ τ in Ioc s t, productionN (hardCut γ b r) (P τ)) ≠ ⊤ := (hDC.trans_lt ENNReal.ofReal_lt_top).ne
    refine integral_congr_ae ?_
    filter_upwards [ae_lt_top hDm hfin,ae_restrict_mem measurableSet_Ioc] with τ h₁ h₂
    have hτ : 0 < τ := hs.trans h₂.1
    dsimp only [current]
    rw [← sub_div,← integral_sub (k₁ τ hτ h₁).1 (k₂ τ hτ h₁).1]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    dsimp only
    by_cases hz : q.1 ∈ lull γ b M
    · simp [hz]
    · simp [hz]
  rw [heq]
  refine (b₃ η hη).trans ?_
  have e₁ : (∫ _ in Ioc s t, e) = e*(t-s) := by
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hst,mul_comm]
  rw [e₁]
  have h₁ : A*(η*|C|) ≤ ε := by
    simp only [η]
    rw [show A*(ε/(A*|C|+1)*|C|) = ε*(A*|C|)/(A*|C|+1) by ring,div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hA (abs_nonneg C)]
  have h₂ : A*(e*(t-s)/η) ≤ ε := by
    have : A*(e*(t-s)/η) = ε*(A*(t-s))/(A*(t-s)+1) := by
      simp only [e]
      field_simp
    rw [this,div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hA hts]
  linarith

/-- The facts on the right sides under the limit laws. -/
theorem side_facts (hm : Menu γ b κ q β) (hb : Measurable b) (hγ : 0 ≤ γ) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i))
    (hQm : Measurable (fun t => (Q (max t 0) : Measure Cloud))) (hc' : 0 ≤ c')
    (hac : ∀ t, 0 ≤ t → ∀ᵐ μ : Cloud ∂(Q t : Measure Cloud), (μ : Measure Vel) ≪ volume ∧ warmth μ ≤ ENNReal.ofReal E')
    (hD : (∫⁻ t in Ioi (0:ℝ), ∫⁻ μ, productionB (power γ b) (dens μ) ∂(Q t : Measure Cloud)) < ⊤)
    (hG : ∀ t > 0, (∫⁻ μ, gauge (γ+κ) μ ∂(Q t : Measure Cloud)) ≤ ENNReal.ofReal (c'*(1+t^(-β)))) :
    (∀ t, IntegrableOn (fun τ => ∫ μ, fderiv ℝ ψ (means φ μ) (fun i => pairingB γ b (φ i) (dens μ)) ∂(Q τ : Measure Cloud)) (Ioc 0 t)) ∧
    ∀ s t, 0 ≤ s → Tendsto (fun M : ℕ => ∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (means φ μ) (fun i => slow γ b M (φ i) μ) ∂(Q τ : Measure Cloud))
      atTop (𝓝 (∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (means φ μ) (fun i => pairingB γ b (φ i) (dens μ)) ∂(Q τ : Measure Cloud))) := by
  let κQ := lawKernel Q hQm
  have hκ (τ : ℝ) (hτ : 0 ≤ τ) : κQ τ = (Q τ : Measure Cloud) := lawKernel_at hQm hτ
  let S (M : ℕ) (μ : Cloud) : ℝ := fderiv ℝ ψ (means φ μ) (fun i => slow γ b M (φ i) μ)
  let T (μ : Cloud) : ℝ := fderiv ℝ ψ (means φ μ) (fun i => pairingB γ b (φ i) (dens μ))
  have hSm (M) : Measurable (S M) := side_meas hψ hφ fun i => slow_meas γ hb (hφ i) M
  have hTm : Measurable T := side_meas hψ hφ fun i => pairing_cloud γ hb (hφ i)
  have hpm := production_cloud γ hb
  have hgm := laws_gauge_meas (γ+κ)
  obtain ⟨A,hA,h⟩ := side_all hm hb hγ hψ hφ
  let d (τ : ℝ) : ℝ≥0∞ := ∫⁻ μ, productionB (power γ b) (dens μ) ∂κQ τ
  have hdm : Measurable d := hpm.lintegral_kernel
  have hdf : (∫⁻ τ in Ioi (0:ℝ), d τ) < ⊤ := by
    refine lt_of_le_of_lt (le_of_eq ?_) hD
    refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
    dsimp only [d]
    rw [hκ τ (le_of_lt hτ)]
  have hgood : ∀ᵐ τ ∂volume.restrict (Ioi (0:ℝ)), 0 < τ ∧ d τ < ⊤ := by
    filter_upwards [ae_lt_top hdm hdf.ne,ae_restrict_mem measurableSet_Ioi] with τ h₁ h₂
    exact ⟨h₂,h₁⟩
  let F (μ : Cloud) : ℝ := A * ((gauge (γ+κ) μ).toReal + (productionB (power γ b) (dens μ)).toReal)
  have hinner (τ : ℝ) (hτ : 0 < τ) (hf : d τ < ⊤) : Integrable F (Q τ : Measure Cloud) ∧
      (∫ μ, F μ ∂(Q τ : Measure Cloud)) ≤ A * (c'*(1+τ^(-β)) + (d τ).toReal) ∧
      ∀ᵐ μ ∂(Q τ : Measure Cloud), (∀ M, |S M μ| ≤ F μ) ∧ |T μ| ≤ F μ ∧ Tendsto (fun M => S M μ) atTop (𝓝 (T μ)) := by
    have hf' : (∫⁻ μ, productionB (power γ b) (dens μ) ∂(Q τ : Measure Cloud)) ≠ ⊤ := by
      rw [← hκ τ hτ.le]
      exact hf.ne
    have hg' : (∫⁻ μ, gauge (γ+κ) μ ∂(Q τ : Measure Cloud)) ≠ ⊤ := ((hG τ hτ).trans_lt ENNReal.ofReal_lt_top).ne
    have i₁ := integrable_toReal_of_lintegral_ne_top hpm.aemeasurable hf'
    have i₂ := integrable_toReal_of_lintegral_ne_top hgm.aemeasurable hg'
    refine ⟨(i₂.add i₁).const_mul A,?_,?_⟩
    · have e : (∫ μ, F μ ∂(Q τ : Measure Cloud)) = A * ((∫ μ, (gauge (γ+κ) μ).toReal ∂(Q τ : Measure Cloud)) +
          ∫ μ, (productionB (power γ b) (dens μ)).toReal ∂(Q τ : Measure Cloud)) := by
        rw [← integral_add i₂ i₁,← integral_const_mul]
      rw [e,integral_toReal hpm.aemeasurable (ae_lt_top hpm hf'),integral_toReal hgm.aemeasurable (ae_lt_top hgm hg')]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ (le_of_eq ?_)) hA
      · exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hG τ hτ)
      · simp only [d,hκ τ hτ.le]
    · filter_upwards [hac τ hτ.le,ae_lt_top hpm hf',ae_lt_top hgm hg'] with μ h₁ h₂ h₃
      have := h μ h₁.1 (h₁.2.trans_lt ENNReal.ofReal_lt_top) h₃ h₂
      exact ⟨this.1,this.2.1,this.2.2⟩
  have hmajor (s t : ℝ) (hs : 0 ≤ s) : IntegrableOn (fun τ => A * (c'*(1+τ^(-β)) + (d τ).toReal)) (Ioc s t) :=
    (((growth_int hm.b1 s t).const_mul c').add (integrable_toReal_of_lintegral_ne_top hdm.aemeasurable
      ((lintegral_mono_set (show Ioc s t ⊆ Ioi 0 from fun x hx => lt_of_le_of_lt hs hx.1)).trans_lt hdf).ne)).const_mul A
  have hmeas {G : Cloud → ℝ} (hG : Measurable G) {s t : ℝ} (hs : 0 ≤ s) :
      AEStronglyMeasurable (fun τ => ∫ μ, G μ ∂(Q τ : Measure Cloud)) (volume.restrict (Ioc s t)) := by
    have h₁ : StronglyMeasurable (fun τ => ∫ μ, G μ ∂κQ τ) :=
      (hG.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right' (f := fun x : ℝ × Cloud => G x.2)
    refine h₁.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    rw [hκ τ (hs.trans hτ.1.le)]
  have hgood' (s t : ℝ) (hs : 0 ≤ s) : ∀ᵐ τ ∂volume.restrict (Ioc s t), 0 < τ ∧ d τ < ⊤ :=
    ae_restrict_of_ae_restrict_of_subset (fun x hx => lt_of_le_of_lt hs hx.1) hgood
  refine ⟨fun t => ?_,fun s t hs => ?_⟩
  · refine (hmajor 0 t le_rfl).mono' (hmeas hTm le_rfl) ?_
    filter_upwards [hgood' 0 t le_rfl] with τ hτ
    obtain ⟨h₁,h₂,h₃⟩ := hinner τ hτ.1 hτ.2
    exact (norm_integral_le_of_norm_le h₁ (h₃.mono fun μ hμ => hμ.2.1)).trans h₂
  · refine tendsto_integral_of_dominated_convergence (fun τ => A * (c'*(1+τ^(-β)) + (d τ).toReal)) (fun M => hmeas (hSm M) hs)
      (hmajor s t hs) (fun M => ?_) ?_
    · filter_upwards [hgood' s t hs] with τ hτ
      obtain ⟨h₁,h₂,h₃⟩ := hinner τ hτ.1 hτ.2
      exact (norm_integral_le_of_norm_le h₁ (h₃.mono fun μ hμ => hμ.1 M)).trans h₂
    · filter_upwards [hgood' s t hs] with τ hτ
      obtain ⟨h₁,_,h₃⟩ := hinner τ hτ.1 hτ.2
      exact tendsto_integral_of_dominated_convergence _ (fun M => (hSm M).aestronglyMeasurable) h₁
        (fun M => h₃.mono fun μ hμ => hμ.1 M) (h₃.mono fun μ hμ => hμ.2.2)

/-- The limit laws satisfy the continuity equation, tested with functions of finitely many averages. -/
theorem hard_equation (hm : Menu γ b κ q β) (hb : Measurable b) (hγ : 0 ≤ γ) (hθ : 0 < θ) (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (hΓ : ∀ x y : ℝ, 0 < x → x ≤ y → Γ y ≤ Γ x) (hF : ∀ᶠ k in atTop, Fed γ κ q β E c Γ (U k)) (hn : Tendsto n atTop atTop)
    (hr : ∀ k, ρ k ≠ ⊤) (hr' : Tendsto ρ atTop (𝓝 ⊤)) (hH : ∀ k, Herd (hardCut γ b (ρ k)) (maxwellian 1 u θ) (U k))
    (hW : ∀ k, WeakMaster (hardCut γ b (ρ k)) (U k)) (hL : ∀ k, Level (maxwellian 1 u θ) C (U k 0))
    (hsp : Tendsto (fun k => spill E (U k 0)) atTop (𝓝 0))
    (hQ : ∀ t, 0 ≤ t → Tendsto (fun k => cloudLaw (U k t)) atTop (𝓝 (Q t)))
    (hac : ∀ t, 0 ≤ t → ∀ᵐ μ : Cloud ∂(Q t : Measure Cloud), (μ : Measure Vel) ≪ volume ∧ warmth μ ≤ ENNReal.ofReal E')
    (hD : (∫⁻ t in Ioi (0:ℝ), ∫⁻ μ, productionB (power γ b) (dens μ) ∂(Q t : Measure Cloud)) < ⊤)
    (hG : ∀ t > 0, (∫⁻ μ, gauge (γ+κ) μ ∂(Q t : Measure Cloud)) ≤ ENNReal.ofReal (c'*(1+t^(-β))))
    (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i))
    (h00 : Tendsto (fun s => ∫ μ, cyl ψ φ μ ∂(Q s : Measure Cloud)) (𝓝[>] 0) (𝓝 (∫ μ, cyl ψ φ μ ∂(Q 0 : Measure Cloud))))
    {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) :
    (∫ μ, cyl ψ φ μ ∂(Q t : Measure Cloud)) - (∫ μ, cyl ψ φ μ ∂(Q s : Measure Cloud)) =
      ∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (fun i => Kac.avg (φ i) μ) (fun i => pairingB γ b (φ i) (dens μ)) ∂(Q τ : Measure Cloud) := by
  have hs' (k τ) (hτ : 0 ≤ τ) := (hH k).sym τ hτ
  have hQm := law_meas (fun k => (hH k).meas) (fun k τ hτ => hs' k τ hτ) hQ
  obtain ⟨hint,hlimit⟩ := side_facts hm hb hγ hψ hφ hQm hc' hac hD hG
  let T (τ : ℝ) := ∫ μ, fderiv ℝ ψ (means φ μ) (fun i => pairingB γ b (φ i) (dens μ)) ∂(Q τ : Measure Cloud)
  have main {s t : ℝ} (hs0 : 0 < s) (hst : s ≤ t) :
      (∫ μ, cyl ψ φ μ ∂(Q t : Measure Cloud)) - (∫ μ, cyl ψ φ μ ∂(Q s : Measure Cloud)) = ∫ τ in Ioc s t, T τ := by
    have h0 := hs0.le
    let a := (∫ μ, cyl ψ φ μ ∂(Q t : Measure Cloud)) - ∫ μ, cyl ψ φ μ ∂(Q s : Measure Cloud)
    let Λ (M : ℕ) := ∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (means φ μ) (fun i => slow γ b M (φ i) μ) ∂(Q τ : Measure Cloud)
    have hrev (M : ℕ) : ∀ᶠ k in atTop, (M:ℝ) ≤ (ρ k).toReal := by
      filter_upwards [hr'.eventually (lt_mem_nhds (ENNReal.natCast_lt_top M))] with k hk
      have := ENNReal.toReal_mono (hr k) hk.le
      simpa using this
    obtain ⟨y,hy⟩ := cyl_bdd hψ hφ
    have hy0 : 0 ≤ y := (abs_nonneg _).trans (hy (cloud (n := 0) 0))
    have ha : Tendsto (fun k => ∫ τ in Ioc s t, current (hardCut γ b (ρ k)) ψ φ univ (cage E (U k τ))) atTop (𝓝 a) := by
      have h₁ := (average_limit (fun k => hs' k t (h0.trans hst)) (hQ t (h0.trans hst)) (cyl_cont hψ hφ)
        ⟨y,hy⟩).sub (average_limit (fun k => hs' k s h0) (hQ s h0) (cyl_cont hψ hφ) ⟨y,hy⟩)
      have h₂ : Tendsto (fun k => 2*y*spill E (U k 0)) atTop (𝓝 0) := by simpa using hsp.const_mul (2*y)
      refine tendsto_of_tendsto_of_dist h₁ (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h₂)
      rw [← cage_balance (hs' k) (hW k) hψ hφ E h0 hst,Real.dist_eq]
      have g₁ := cage_gap (hs' k t (h0.trans hst)) E (observable_meas hψ hφ) fun V => hy (cloud V)
      have g₂ := cage_gap (hs' k s h0) E (observable_meas hψ hφ) fun V => hy (cloud V)
      rw [spill_same (hH k) E (h0.trans hst)] at g₁
      rw [spill_same (hH k) E h0] at g₂
      have g₃ := abs_le.mp g₁
      have g₄ := abs_le.mp g₂
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hcalm (M : ℕ) : Tendsto (fun k => ∫ τ in Ioc s t, current (hardCut γ b (ρ k)) ψ φ (lull γ b M) (cage E (U k τ)))
        atTop (𝓝 (Λ M)) := by
      obtain ⟨A,hA⟩ := current_calm_bound γ hb hψ hφ M
      obtain ⟨A',hA',hgap⟩ := laws_calm_gap (γ := γ) hb hψ hφ M
      have hsb : ∀ᶠ k in atTop, spill E (U k 0) ≤ 1 := hsp.eventually (Iic_mem_nhds zero_lt_one)
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => A + A')
        (Eventually.of_forall fun k => (current_meas (hard_meas γ hb (hr k)) (cage_joint (hH k).meas E) hψ hφ
          (lull_meas hb M)).aestronglyMeasurable) ?_ (integrable_const _) ?_
      · filter_upwards [hrev M,hsb] with k hk hk'
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        have hτ0 : 0 ≤ τ := h0.trans hτ.1.le
        rw [current_hard (hr k) hk]
        have g₁ := abs_le.mp (hA _ _ _ (hr k) hk (hs' k τ hτ0))
        have g₂ := hgap _ _ E _ (hr k) (hs' k τ hτ0)
        rw [spill_same (hH k) E hτ0] at g₂
        have g₃ := abs_le.mp (g₂.trans (mul_le_of_le_one_right hA' hk'))
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        have hτ0 : 0 ≤ τ := h0.trans hτ.1.le
        have h₁ := calm_limit (γ := γ) hb hψ hφ hθ hn hr (hrev M) (fun k => hs' k τ hτ0)
          (fun k => (herd_sober (hH k) (hL k) hτ0).level.1) (hQ τ hτ0)
        have h₂ : Tendsto (fun k => A'*spill E (U k 0)) atTop (𝓝 0) := by simpa using hsp.const_mul A'
        refine tendsto_of_tendsto_of_dist h₁ (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h₂)
        filter_upwards [hrev M] with k hk
        rw [current_hard (hr k) hk,Real.dist_eq]
        have g₂ := hgap _ _ E _ (hr k) (hs' k τ hτ0)
        rwa [spill_same (hH k) E hτ0] at g₂
    have hnear {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in atTop, |a - Λ M| ≤ ε := by
      filter_upwards [tail_current hm hb hγ hθ u hc hΓ C E hψ hφ hs0 hst hε] with M hM
      exact le_of_tendsto (ha.sub (hcalm M)).abs (hF.mono fun k hk => hM _ _ _ (hr k) (hH k) (hL k) hk)
    have hzero : |a - ∫ τ in Ioc s t, T τ| ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      exact le_of_tendsto (tendsto_const_nhds.sub (hlimit s t h0)).abs (hnear hε)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)
  rcases h0.eq_or_lt with h | h
  · subst h
    change _ = ∫ τ in Ioc 0 t, T τ
    rcases hst.eq_or_lt with h' | h'
    · rw [← h',Ioc_self,Measure.restrict_empty,integral_zero_measure,sub_self]
    have hTc : ContinuousOn (fun x => ∫ τ in Ioc 0 x, T τ) (Icc 0 t) :=
      intervalIntegral.continuousOn_primitive ((integrableOn_Icc_iff_integrableOn_Ioc).mpr (hint t))
    have h₁ : Tendsto (fun x => ∫ τ in Ioc 0 x, T τ) (𝓝[>] 0) (𝓝 0) := by
      have := (hTc 0 (left_mem_Icc.mpr h'.le)).tendsto.mono_left
        (nhdsWithin_le_of_mem (show Icc 0 t ∈ 𝓝[>] (0:ℝ) from mem_of_superset (Ioc_mem_nhdsGT h') Ioc_subset_Icc_self))
      simpa using this
    have h₂ : Tendsto (fun x => (∫ τ in Ioc 0 t, T τ) - ∫ τ in Ioc 0 x, T τ) (𝓝[>] 0) (𝓝 ((∫ τ in Ioc 0 t, T τ) - 0)) :=
      tendsto_const_nhds.sub h₁
    have h₃ : Tendsto (fun x => (∫ μ, cyl ψ φ μ ∂(Q t : Measure Cloud)) - ∫ μ, cyl ψ φ μ ∂(Q x : Measure Cloud)) (𝓝[>] 0)
        (𝓝 ((∫ μ, cyl ψ φ μ ∂(Q t : Measure Cloud)) - ∫ μ, cyl ψ φ μ ∂(Q 0 : Measure Cloud))) := tendsto_const_nhds.sub h00
    rw [sub_zero] at h₂
    refine tendsto_nhds_unique h₃ (h₂.congr' ?_)
    filter_upwards [Ioc_mem_nhdsGT h'] with x hx
    rw [main hx.1 hx.2,sub_eq_iff_eq_add]
    have hi := hint t
    rw [← Ioc_union_Ioc_eq_Ioc hx.1.le hx.2] at hi ⊢
    rw [setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi.left_of_union hi.right_of_union]
    ring
  · exact main h hst

end Kinetic.NoCut
end
