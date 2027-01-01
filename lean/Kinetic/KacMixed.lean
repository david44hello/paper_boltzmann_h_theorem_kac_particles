module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacStarts
public import Kinetic.KacFlow2

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
open Weak

/-! ### Convergence of laws of clouds from the smooth functions of averages -/

/-- A smooth function that is the identity on `[-(c+1), c+1]` and vanishes outside `[-(c+2), c+2]`. -/
def damp (c x : ℝ) : ℝ := x * (Real.smoothTransition (c+2-x) * Real.smoothTransition (c+2+x))

theorem damp_smooth (c : ℝ) : ContDiff ℝ 1 (damp c) := by
  have h : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  exact contDiff_id.mul ((h.comp (contDiff_const.sub contDiff_id)).mul (h.comp (contDiff_const.add contDiff_id)))

theorem damp_same {c x : ℝ} (h : |x| ≤ c+1) : damp c x = x := by
  have h' := abs_le.mp h
  unfold damp
  rw [Real.smoothTransition.one_of_one_le (by linarith),Real.smoothTransition.one_of_one_le (by linarith),mul_one,mul_one]

theorem damp_bound {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : |damp c x| ≤ c+2 := by
  unfold damp
  have h₁ := Real.smoothTransition.nonneg (c+2-x)
  have h₂ := Real.smoothTransition.nonneg (c+2+x)
  have h₃ := Real.smoothTransition.le_one (c+2-x)
  have h₄ := Real.smoothTransition.le_one (c+2+x)
  rcases le_or_gt |x| (c+2) with h | h
  · rw [abs_mul,abs_of_nonneg (mul_nonneg h₁ h₂)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀ h₃ h₂ h₄)).trans h
  · rcases lt_abs.mp h with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : c+2-x ≤ 0)]
      simp; linarith
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : c+2+x ≤ 0)]
      simp; linarith

theorem warmth_meas : Measurable warmth := warmth_lsc.measurable

/-- The part of a law far from the clouds with bounded energy. -/
theorem hot_small {R : ProbabilityMeasure Cloud} {C : ℝ} (hC : 0 ≤ C)
    (hR : (∫⁻ μ, warmth μ ∂(R : Measure Cloud)) ≤ ENNReal.ofReal C) {E : ℝ} (hE : 0 < E) :
    (R : Measure Cloud).real {μ | ¬ warmth μ ≤ ENNReal.ofReal E} ≤ C / E := by
  have h₁ := mul_meas_ge_le_lintegral (μ := (R : Measure Cloud)) warmth_meas (ENNReal.ofReal E)
  have h₂ : (R : Measure Cloud) {μ | ¬ warmth μ ≤ ENNReal.ofReal E} ≤ ENNReal.ofReal (C/E) := by
    rw [ENNReal.ofReal_div_of_pos hE,ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hE).ne') (Or.inl ENNReal.ofReal_ne_top),mul_comm]
    refine le_trans (mul_le_mul_right (measure_mono fun μ hμ => ?_) _) (h₁.trans hR)
    exact (not_le.mp hμ).le
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h₂

/-- The means of a bounded continuous function are close to those of a smooth function of averages,
for all laws with a bounded mean energy. -/
theorem mean_close {C : ℝ} (hC : 0 ≤ C) {χ : Cloud → ℝ} (hχ : Continuous χ) (hb : ∃ c, ∀ μ, |χ μ| ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ), ContDiff ℝ 1 ψ ∧ ∀ R : ProbabilityMeasure Cloud,
      (∫⁻ μ, warmth μ ∂(R : Measure Cloud)) ≤ ENNReal.ofReal C →
      |(∫ μ, χ μ ∂(R : Measure Cloud)) - ∫ μ, cyl ψ (firsts m) μ ∂(R : Measure Cloud)| ≤ ε := by
  obtain ⟨c₀,hc₀⟩ := hb
  let c := max c₀ 0
  have hc0 : 0 ≤ c := le_max_right _ _
  have hc (μ) : |χ μ| ≤ c := (hc₀ μ).trans (le_max_left _ _)
  let E := (2*c+2)*(C+1)*2/ε
  have hE : 0 < E := by positivity
  obtain ⟨m,ψ,hψ,h⟩ := cyl_dense E hχ (show 0 < min (ε/2) 1 by positivity)
  let ψ' := fun y => damp c (ψ y)
  have hψ' : ContDiff ℝ 1 ψ' := (damp_smooth c).comp hψ
  have hb' (μ) : |cyl ψ' (firsts m) μ| ≤ c+2 := damp_bound hc0 _
  refine ⟨m,ψ',hψ',fun R hR => ?_⟩
  let H := {μ : Cloud | ¬ warmth μ ≤ ENNReal.ofReal E}
  have hH : MeasurableSet H := (measurableSet_le warmth_meas measurable_const).compl
  have hpt (μ : Cloud) : |χ μ - cyl ψ' (firsts m) μ| ≤ ε/2 + H.indicator (fun _ => 2*c+2) μ := by
    by_cases hμ : warmth μ ≤ ENNReal.ofReal E
    · have h₁ := h μ hμ
      have h₂ : |cyl ψ (firsts m) μ| ≤ c+1 := by
        have h₃ := abs_le.mp (h₁.trans (min_le_right _ _))
        have h₄ := abs_le.mp (hc μ)
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      have h₅ : cyl ψ' (firsts m) μ = cyl ψ (firsts m) μ := damp_same h₂
      rw [h₅,indicator_of_notMem (fun h' : μ ∈ H => h' hμ),add_zero]
      exact h₁.trans (min_le_left _ _)
    · rw [indicator_of_mem (show μ ∈ H from hμ)]
      have h₃ := abs_le.mp (hb' μ)
      have h₄ := abs_le.mp (hc μ)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h₁ : Integrable χ (R : Measure Cloud) := Integrable.of_bound hχ.measurable.aestronglyMeasurable c (ae_of_all _ hc)
  have h₂ : Integrable (cyl ψ' (firsts m)) (R : Measure Cloud) :=
    Integrable.of_bound (cyl_cont hψ' (firsts_test m)).measurable.aestronglyMeasurable (c+2) (ae_of_all _ hb')
  have h₃ : Integrable (fun μ => ε/2 + H.indicator (fun _ => 2*c+2) μ) (R : Measure Cloud) :=
    (integrable_const _).add ((integrable_const _).indicator hH)
  rw [← integral_sub h₁ h₂]
  refine (abs_integral_le_integral_abs.trans (integral_mono (h₁.sub h₂).abs h₃ hpt)).trans ?_
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hH),integral_indicator_const _ hH]
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
  have h₄ := mul_le_mul_of_nonneg_right (hot_small hC hR hE) (show 0 ≤ 2*c+2 by positivity)
  have h₅ : C/E*(2*c+2) ≤ ε/2 := by
    simp only [E]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have : ε/2 * ((2*c+2)*(C+1)*2/ε) = (2*c+2)*(C+1) := by field_simp
    rw [this]
    nlinarith
  linarith

theorem law_tendsto {C : ℝ} (hC : 0 ≤ C) {R : ℕ → ProbabilityMeasure Cloud} {R₀ : ProbabilityMeasure Cloud}
    (hR : ∀ k, (∫⁻ μ, warmth μ ∂(R k : Measure Cloud)) ≤ ENNReal.ofReal C)
    (hR₀ : (∫⁻ μ, warmth μ ∂(R₀ : Measure Cloud)) ≤ ENNReal.ofReal C)
    (h : ∀ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ), ContDiff ℝ 1 ψ →
      Tendsto (fun k => ∫ μ, cyl ψ (firsts m) μ ∂(R k : Measure Cloud)) atTop (𝓝 (∫ μ, cyl ψ (firsts m) μ ∂(R₀ : Measure Cloud)))) :
    Tendsto R atTop (𝓝 R₀) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun χ => ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,ψ,hψ,hc⟩ := mean_close hC χ.continuous ⟨‖χ‖,fun μ => χ.norm_coe_le_norm μ⟩ (show 0 < ε/4 by positivity)
  filter_upwards [(Metric.tendsto_nhds.mp (h m ψ hψ)) (ε/4) (by positivity)] with k hk
  rw [Real.dist_eq] at hk ⊢
  have h₁ := abs_le.mp (hc _ (hR k))
  have h₂ := abs_le.mp (hc _ hR₀)
  have h₃ := abs_lt.mp hk
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- The mean energy of the clouds of a system. -/
theorem law_warmth {n : ℕ} {g : Density} {C : ℝ} {Q : Law (n+2)} (h : Sober g C Q) :
    (∫⁻ μ, warmth μ ∂(cloudLaw Q : Measure Cloud)) ≤ ENNReal.ofReal C := by
  have hN := number_pos n
  rw [cloudLaw_lintegral h.sym warmth_meas]
  have e (V : State (n+2)) : warmth (cloud V) = ENNReal.ofReal (∑ i, ‖V i‖^2) * ((n+2 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [warmth_cloud,ENNReal.ofReal_div_of_pos hN,ENNReal.ofReal_natCast,div_eq_mul_inv]
  simp_rw [e]
  rw [lintegral_mul_const _ energy_meas.ennreal_ofReal]
  refine (mul_le_mul_left h.level.2 _).trans (le_of_eq ?_)
  rw [mul_comm (((n+2 : ℕ) : ℝ≥0∞)),mul_assoc,ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _),mul_one]

/-- Close densities give close means. -/
theorem mean_gap {n : ℕ} {F G : Law (n+2)} (hF : SymmetricProb F) (hG : SymmetricProb G) {χ : Cloud → ℝ} (hχ : Measurable χ)
    {c : ℝ} (hc : ∀ μ, |χ μ| ≤ c) :
    |(∫ V, F V * χ (cloud V)) - ∫ V, G V * χ (cloud V)| ≤ c * ∫ V, |F V - G V| := by
  have hi {Q : Law (n+2)} (hQ : SymmetricProb Q) : Integrable (fun V => Q V * χ (cloud V)) :=
    (hQ.2.2.1.bdd_mul (c := c) (hχ.comp cloud_meas).aestronglyMeasurable (ae_of_all _ fun V => hc _)).congr
      (ae_of_all _ fun V => mul_comm _ _)
  have hd : Integrable (fun V => |F V - G V|) := (hF.2.2.1.sub hG.2.2.1).abs
  rw [← integral_sub (hi hF) (hi hG),← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono ((hi hF).sub (hi hG)).abs (hd.const_mul c) fun V => ?_)
  change |F V * _ - G V * _| ≤ _
  rw [← sub_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hc _) (abs_nonneg _)

theorem level_congr {n : ℕ} {g : Density} {C : ℝ} {F G : Law (n+2)} (h : F =ᵐ[volume] G) (hG : Level g C G) : Level g C F := by
  have e : relativeN F g = relativeN G g := by
    unfold relativeN
    congr 1
    exact lintegral_congr_ae (h.mono fun V hV => by simp only [hV])
  exact ⟨e.trans_le hG.1,by rw [Flow.lawOf_congr h]; exact hG.2⟩

/-! ### Sequences of systems with and without a cut-off -/

section mixed
variable {γ : ℝ} {b : ℝ → ℝ} {g : Density}

/-- A version of a system that is measurable in the time, with its approximation by systems with a cut-off. -/
structure Version (γ : ℝ) (b : ℝ → ℝ) (g : Density) (r : ℝ≥0∞) {n : ℕ} (P P' : ℝ → Law (n+2)) : Prop where
  herd : Herd (cutoff γ b r) g P'
  same : ∀ t, 0 ≤ t → P' t =ᵐ[volume] P t
  close : ∀ F : Finset ℝ, (∀ t ∈ F, 0 ≤ t) → ∀ ε > 0, ∀ K : ℝ, ∃ ρ : ℝ≥0∞, ρ < ⊤ ∧ min r (ENNReal.ofReal K) ≤ ρ ∧
    ∃ U : ℝ → Law (n+2), Herd (cutoff γ b ρ) g U ∧ WeakMaster (cutoff γ b ρ) U ∧ U 0 =ᵐ[volume] P' 0 ∧
      ∀ t ∈ F, (∫ V, |U t V - P' t V|) ≤ ε

theorem version_exists (hb : Measurable b) {n : ℕ} {r : ℝ≥0∞} {P : ℝ → Law (n+2)} (h : Moves (cutoff γ b) r P) {u : Vel} {θ : ℝ}
    (hθ : 0 < θ) : ∃ P', Version γ b (maxwellian 1 u θ) r P P' := by
  by_cases hr : r = ⊤
  · subst hr
    unfold Moves at h
    rw [if_pos rfl] at h
    obtain ⟨P',h₁,h₂,h₃⟩ := herd_of_approx (γ := γ) hb h (u := u) hθ
    have hc : cutoff γ b ⊤ = power γ b := by simp [cutoff]
    refine ⟨P',by rw [hc]; exact h₁,h₂,fun F hF ε hε K => ?_⟩
    obtain ⟨ρ,h₄,h₅,U,h₆,h₇,h₈,h₉⟩ := h₃ F hF ε hε K
    refine ⟨ENNReal.ofReal ρ,ENNReal.ofReal_lt_top,(min_le_right _ _).trans (ENNReal.ofReal_le_ofReal h₄.le),U,h₆,h₇,
      h₈.trans (h₂ 0 le_rfl).symm,fun t ht => le_trans (le_of_eq ?_) (h₉ t ht)⟩
    refine integral_congr_ae ?_
    filter_upwards [h₂ t (hF t ht)] with V hV
    rw [hV]
  · unfold Moves at h
    rw [if_neg hr] at h
    have hr' : r < ⊤ := lt_top_iff_ne_top.mpr hr
    obtain ⟨h₁,h₂⟩ := herd_of_master (mild_cutoff (γ := γ) hb hr') h (u := u) hθ
    exact ⟨P,h₁,fun _ _ => EventuallyEq.rfl,fun F hF ε hε K => ⟨r,hr',min_le_left _ _,P,h₁,h₂,EventuallyEq.rfl,
      fun t _ => by simp [hε.le]⟩⟩

variable {u : Vel} {θ C : ℝ}

/-- The modulus of continuity in the time holds without a cut-off too. -/
theorem version_modulus (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (u : Vel) (θ C : ℝ) {m : ℕ} {ψ : (Fin m → ℝ) → ℝ}
    {φ : Fin m → Density} (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) : ∃ L, 0 ≤ L ∧
    ∀ (n : ℕ) (r : ℝ≥0∞) (P P' : ℝ → Law (n+2)), Version γ b (maxwellian 1 u θ) r P P' → Level (maxwellian 1 u θ) C (P' 0) →
      ∀ s t, 0 ≤ s → s ≤ t → |(∫ V, P' t V * cyl ψ φ (cloud V)) - ∫ V, P' s V * cyl ψ φ (cloud V)| ≤ L * Real.sqrt (t-s) := by
  obtain ⟨L,hL,h⟩ := cyl_modulus hl hu hb u θ C hψ hφ
  obtain ⟨c,hc⟩ := cyl_bdd hψ hφ
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc (cloud (n := 0) 0))
  have hm := (cyl_cont hψ hφ).measurable
  refine ⟨L,hL,fun n r P P' hP hP0 s t hs hst => ?_⟩
  have ht := hs.trans hst
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨ρ,hρ,-,U,h₁,h₂,h₃,h₄⟩ := hP.close {s,t} (by simp [hs,ht]) (ε/(2*(c+1))) (by positivity) 0
  have h₅ := h n ρ U hρ h₁ h₂ (level_congr h₃ hP0) s t hs hst
  have gap (τ : ℝ) (hτ : 0 ≤ τ) (hτ' : τ ∈ ({s,t} : Finset ℝ)) :
      |(∫ V, U τ V * cyl ψ φ (cloud V)) - ∫ V, P' τ V * cyl ψ φ (cloud V)| ≤ ε/2 := by
    refine (mean_gap (h₁.sym τ hτ) (hP.herd.sym τ hτ) hm hc).trans ?_
    refine (mul_le_mul_of_nonneg_left (h₄ τ hτ') hc0).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  have h₆ := abs_le.mp (gap s hs (by simp))
  have h₇ := abs_le.mp (gap t ht (by simp))
  have h₈ := abs_le.mp h₅
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A dense sequence of times that contains zero. -/
theorem time_seq : ∃ d : ℕ → ℝ, (∀ i, 0 ≤ d i) ∧ ∀ t, 0 ≤ t → ∀ ε > 0, ∃ i, |d i - t| < ε := by
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  refine ⟨fun i => |(q i : ℝ)|,fun i => abs_nonneg _,fun t ht ε hε => ?_⟩
  obtain ⟨x,h₁,h₂⟩ := exists_rat_btwn (show t < t+ε by linarith)
  obtain ⟨i,hi⟩ := hq x
  refine ⟨i,?_⟩
  change |(|(q i : ℝ)|) - t| < ε
  rw [hi,abs_of_nonneg (ht.trans h₁.le),abs_of_nonneg (by linarith)]
  linarith

/-- The limit equation of a sequence of systems, some of them without a cut-off. -/
theorem version_equation (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hθ : 0 < θ) (hC : 0 ≤ C) {n : ℕ → ℕ} {r : ℕ → ℝ≥0∞}
    {P P' : ∀ k, ℝ → Law (n k + 2)} (hn : Tendsto n atTop atTop) (hr : Tendsto r atTop (𝓝 ⊤))
    (hP : ∀ k, Version γ b (maxwellian 1 u θ) (r k) (P k) (P' k)) (hL : ∀ k, Level (maxwellian 1 u θ) C (P' k 0))
    {Q : ℝ → ProbabilityMeasure Cloud} (hQ : ∀ t ≥ 0, Tendsto (fun k => cloudLaw (P' k t)) atTop (𝓝 (Q t))) {E : ℝ}
    (hac : ∀ t ≥ 0, ∀ᵐ μ : Cloud ∂(Q t : Measure Cloud), (μ : Measure Vel) ≪ volume ∧ warmth μ ≤ ENNReal.ofReal E)
    (hD : ∀ T > 0, (∫⁻ t in Ioc 0 T, ∫⁻ μ, productionB (power γ b) (dens μ) ∂(Q t : Measure Cloud)) < ⊤)
    {m : ℕ} {ψ : (Fin m → ℝ) → ℝ} {φ : Fin m → Density} (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ μ, cyl ψ φ μ ∂(Q t : Measure Cloud)) - (∫ μ, cyl ψ φ μ ∂(Q s : Measure Cloud)) =
      ∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (fun i => avg (φ i) μ) (fun i => pairingB γ b (φ i) (dens μ)) ∂(Q τ : Measure Cloud) := by
  classical
  obtain ⟨d,hd0,hd⟩ := time_seq
  have hex (k : ℕ) := (hP k).close ((Finset.range (k+1)).image d) (by
    intro t ht
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp ht
    exact hd0 i) (1/((k:ℝ)+1)) (by positivity) k
  choose ρ hρ hρr U hU hW hU0 hUc using hex
  have hρ' : Tendsto ρ atTop (𝓝 ⊤) := by
    have h₁ : Tendsto (fun k : ℕ => min (r k) (ENNReal.ofReal k)) atTop (𝓝 ⊤) := by
      have h₂ : Tendsto (fun k : ℕ => ENNReal.ofReal k) atTop (𝓝 ⊤) :=
        ENNReal.tendsto_ofReal_atTop.comp tendsto_natCast_atTop_atTop
      simpa using hr.min h₂
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ tendsto_const_nhds hρr fun _ => le_top
  have hUL (k) : Level (maxwellian 1 u θ) C (U k 0) := level_congr (hU0 k) (hL k)
  -- the laws have the same limits
  have hlaw (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun k => cloudLaw (U k t)) atTop (𝓝 (Q t)) := by
    have hQw : (∫⁻ μ, warmth μ ∂(Q t : Measure Cloud)) ≤ ENNReal.ofReal (max E C) := by
      refine (lintegral_mono_ae ((hac t ht).mono fun μ hμ => hμ.2)).trans ?_
      rw [lintegral_const,measure_univ,mul_one]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    refine law_tendsto (C := max E C) (hC.trans (le_max_right _ _)) (fun k => (law_warmth (herd_sober (hU k) (hUL k) ht)).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))) hQw fun m ψ hψ => ?_
    have hφ := firsts_test m
    obtain ⟨L₁,hL₁,h₁⟩ := cyl_modulus hl hu hb u θ C hψ hφ
    obtain ⟨L₂,hL₂,h₂⟩ := version_modulus hl hu hb u θ C hψ hφ
    obtain ⟨c,hc⟩ := cyl_bdd hψ hφ
    have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc (cloud (n := 0) 0))
    have hm := (cyl_cont hψ hφ).measurable
    let a (k : ℕ) (τ : ℝ) := ∫ V, U k τ V * cyl ψ (firsts m) (cloud V)
    let p (k : ℕ) (τ : ℝ) := ∫ V, P' k τ V * cyl ψ (firsts m) (cloud V)
    have ha (k) : (∫ μ, cyl ψ (firsts m) μ ∂(cloudLaw (U k t) : Measure Cloud)) = a k t :=
      cloudLaw_integral ((hU k).sym t ht) hm
    simp_rw [ha]
    have hp : Tendsto (fun k => p k t) atTop (𝓝 (∫ μ, cyl ψ (firsts m) μ ∂(Q t : Measure Cloud))) :=
      average_limit (fun k => (hP k).herd.sym t ht) (hQ t ht) (cyl_cont hψ hφ) ⟨c,hc⟩
    -- both moduli, symmetric in the times
    have m₁ (k) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : |a k x - a k y| ≤ L₁ * Real.sqrt |x-y| := by
      rcases le_total y x with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        exact h₁ _ _ _ (hρ k) (hU k) (hW k) (hUL k) y x hy h
      · rw [abs_sub_comm,abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr h)]
        exact h₁ _ _ _ (hρ k) (hU k) (hW k) (hUL k) x y hx h
    have m₂ (k) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : |p k x - p k y| ≤ L₂ * Real.sqrt |x-y| := by
      rcases le_total y x with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        exact h₂ _ _ _ _ (hP k) (hL k) y x hy h
      · rw [abs_sub_comm,abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr h)]
        exact h₂ _ _ _ _ (hP k) (hL k) x y hx h
    rw [Metric.tendsto_nhds] at hp ⊢
    intro ε hε
    let δ := (ε/(4*(L₁+L₂+1)))^2
    have hδ : 0 < δ := by positivity
    obtain ⟨i,hi⟩ := hd t ht δ hδ
    have hsq : Real.sqrt |d i - t| ≤ ε/(4*(L₁+L₂+1)) := by
      rw [← Real.sqrt_sq (show 0 ≤ ε/(4*(L₁+L₂+1)) by positivity)]
      exact Real.sqrt_le_sqrt hi.le
    have hgap : Tendsto (fun k : ℕ => c * (1/((k:ℝ)+1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c
    filter_upwards [hp (ε/4) (by positivity),hgap.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)),
      eventually_ge_atTop i] with k h₃ h₄ h₅
    have h₆ : |a k (d i) - p k (d i)| ≤ c * (1/((k:ℝ)+1)) :=
      (mean_gap ((hU k).sym _ (hd0 i)) ((hP k).herd.sym _ (hd0 i)) hm hc).trans
        (mul_le_mul_of_nonneg_left (hUc k _ (Finset.mem_image_of_mem d (Finset.mem_range.mpr (by omega)))) hc0)
    have h₇ := m₁ k (d i) t (hd0 i) ht
    have h₈ := m₂ k (d i) t (hd0 i) ht
    have h₉ : (L₁+L₂) * Real.sqrt |d i - t| ≤ ε/4 := by
      refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans ?_
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith
    rw [Real.dist_eq] at h₃ ⊢
    have k₁ := abs_le.mp h₆
    have k₂ := abs_le.mp h₇
    have k₃ := abs_le.mp h₈
    have k₄ := abs_lt.mp h₃
    rw [add_mul] at h₉
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  exact cyl_limit hl hu hb hθ hn hρ hρ' hU hW hUL hlaw hac hD hψ hφ hs hst

/-- The inputs of the limit theorem for a sequence of systems with varying cut-offs. -/
theorem mixed_inputs (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) {f₀ : Density} {n : ℕ → ℕ} {r : ℕ → ℝ≥0∞}
    {P : ∀ k, ℝ → Law (n k + 2)} (hn : Tendsto n atTop atTop) (hr : Tendsto r atTop (𝓝 ⊤))
    (h0 : Starts f₀ (fun k => P k 0)) (hM : ∀ k, Moves (cutoff γ b) (r k) (P k)) :
    ∃ P' : ∀ k, ℝ → Law (n k + 2), (∀ k t, 0 ≤ t → P' k t =ᵐ[volume] P k t) ∧
      (∃ C, 0 ≤ C ∧ ∀ k, Level (associated f₀) C (P' k 0)) ∧
      (∀ k, Herd (cutoff γ b (r k)) (associated f₀) (P' k)) ∧
      (∀ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density), ContDiff ℝ 1 ψ → (∀ i, IsTest (φ i)) →
        ∃ L, 0 ≤ L ∧ ∀ k s t, 0 ≤ s → s ≤ t →
          |(∫ V, P' k t V * cyl ψ φ (cloud V)) - ∫ V, P' k s V * cyl ψ φ (cloud V)| ≤ L * Real.sqrt (t-s)) ∧
      (∀ (p : ℕ → ℕ), StrictMono p → ∀ Q : ℝ → ProbabilityMeasure Cloud,
        (∀ t ≥ 0, Tendsto (fun k => cloudLaw (P' (p k) t)) atTop (𝓝 (Q t))) →
        (∀ E : ℝ, (∀ t ≥ 0, ∀ᵐ μ : Cloud ∂(Q t : Measure Cloud), (μ : Measure Vel) ≪ volume ∧ warmth μ ≤ ENNReal.ofReal E) →
          (∀ T > 0, (∫⁻ t in Ioc 0 T, ∫⁻ μ, productionB (power γ b) (dens μ) ∂(Q t : Measure Cloud)) < ⊤) →
          ∀ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density), ContDiff ℝ 1 ψ → (∀ i, IsTest (φ i)) →
          ∀ s t, 0 ≤ s → s ≤ t → (∫ μ, cyl ψ φ μ ∂(Q t : Measure Cloud)) - (∫ μ, cyl ψ φ μ ∂(Q s : Measure Cloud)) =
            ∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (fun i => avg (φ i) μ) (fun i => pairingB γ b (φ i) (dens μ))
              ∂(Q τ : Measure Cloud))) := by
  obtain ⟨u,θ,hθ,hg,-⟩ := associated_state h0.state
  rw [hg]
  obtain ⟨C,hC,hL⟩ := h0.level hθ hg
  choose P' hP using fun k => version_exists (γ := γ) hb.1 (hM k) (u := u) hθ
  have hL' (k) : Level (maxwellian 1 u θ) C (P' k 0) := level_congr ((hP k).same 0 le_rfl) (hL k)
  refine ⟨P',fun k => (hP k).same,⟨C,hC,hL'⟩,fun k => (hP k).herd,fun m ψ φ hψ hφ => ?_,
    fun p hp Q hQ E hac hD m ψ φ hψ hφ s t hs hst => ?_⟩
  · obtain ⟨L,hL0,h⟩ := version_modulus hl hu hb u θ C hψ hφ
    exact ⟨L,hL0,fun k => h _ _ _ _ (hP k) (hL' k)⟩
  · exact version_equation hl hu hb hθ hC (hn.comp hp.tendsto_atTop) (hr.comp hp.tendsto_atTop) (fun k => hP (p k))
      (fun k => hL' (p k)) hQ hac hD hψ hφ hs hst

end mixed

end Kinetic.Kac
end
