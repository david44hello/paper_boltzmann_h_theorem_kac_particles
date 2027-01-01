module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacWeak

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
open Weak

variable {n m : ℕ} {γ θ C : ℝ} {b : ℝ → ℝ} {u : Vel} {φ : Fin m → Density} {ψ : (Fin m → ℝ) → ℝ}

/-- The mean of a function of the first pair. -/
def heavy (F : Pair → ℝ) (Q : Law (n+2)) : ℝ≥0∞ :=
  ∫⁻ x : Pair × State n, ENNReal.ofReal (F x.1) * ENNReal.ofReal (Q (join x.1 x.2))
    ∂(volume : Measure Pair).prod volume

theorem density_meas {Q : Law (n+2)} (hQ : Measurable Q) :
    Measurable (fun x : Pair × State n => ENNReal.ofReal (Q (join x.1 x.2))) :=
  (hQ.comp join_meas).ennreal_ofReal

theorem pair_total {Q : Law (n+2)} (hQ : SymmetricProb Q) :
    (∫⁻ x : Pair × State n, ENNReal.ofReal (Q (join x.1 x.2)) ∂(volume : Measure Pair).prod volume) = 1 := by
  have h := join_preserving.lintegral_comp (f := fun V => ENNReal.ofReal (Q V)) hQ.1.ennreal_ofReal
  refine h.trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hQ.2.2.1 (ae_of_all _ hQ.2.1),hQ.2.2.2.1,ENNReal.ofReal_one]

theorem heavy_const {Q : Law (n+2)} (hQ : SymmetricProb Q) (K : ℝ) :
    heavy (fun _ => K) Q = ENNReal.ofReal K := by
  unfold heavy
  rw [lintegral_const_mul _ (density_meas hQ.1),pair_total hQ,mul_one]

theorem heavy_mono {F G : Pair → ℝ} (h : ∀ p, F p ≤ G p) (Q : Law (n+2)) : heavy F Q ≤ heavy G Q :=
  lintegral_mono fun x => mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (h x.1)) (by positivity)

theorem heavy_add {F G : Pair → ℝ} (hF : Measurable F) (h0 : ∀ p, 0 ≤ F p) (h1 : ∀ p, 0 ≤ G p)
    {Q : Law (n+2)} (hQ : Measurable Q) :
    heavy (fun p => F p + G p) Q = heavy F Q + heavy G Q := by
  have hm : Measurable (fun x : Pair × State n => ENNReal.ofReal (F x.1) * ENNReal.ofReal (Q (join x.1 x.2))) :=
    (hF.comp measurable_fst).ennreal_ofReal.mul (density_meas hQ)
  refine Eq.trans (lintegral_congr fun x => ?_) (lintegral_add_left hm fun x : Pair × State n =>
    ENNReal.ofReal (G x.1) * ENNReal.ofReal (Q (join x.1 x.2)))
  rw [ENNReal.ofReal_add (h0 _) (h1 _),add_mul]

theorem heavy_mul (c : ℝ) (hc : 0 ≤ c) (F : Pair → ℝ) (Q : Law (n+2)) :
    heavy (fun p => c * F p) Q = ENNReal.ofReal c * heavy F Q := by
  unfold heavy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  dsimp only
  rw [ENNReal.ofReal_mul hc,mul_assoc]

/-- The bounds that one system keeps for all times. -/
structure Sober (g : Density) (C : ℝ) (Q : Law (n+2)) : Prop where
  sym : SymmetricProb Q
  level : Level g C Q

theorem herd_sober {B : Kernel} {g : Density} {P : ℝ → Law (n+2)} (h : Herd B g P) (hL : Level g C (P 0))
    {t : ℝ} (ht : 0 ≤ t) : Sober g C (P t) := by
  refine ⟨h.sym t ht,?_,?_⟩
  · exact (le_self_add.trans (h.drop 0 t le_rfl ht)).trans hL.1
  · have := h.same (fun x => ENNReal.ofReal x.2) (by fun_prop) t ht
    exact this.trans_le hL.2

theorem heavy_square {g : Density} {Q : Law (n+2)} (h : Sober g C Q) :
    heavy (fun p => ‖p.2‖^2) Q ≤ ENNReal.ofReal (4*C) := pair_energy h.sym h.level.2

/-- The weight of all collisions is bounded. -/
theorem weight_whole (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : ∀ i, IsTest (φ i)) (C : ℝ) :
    ∃ w, 0 ≤ w ∧ ∀ (n : ℕ) (g : Density) (Q : Law (n+2)), Sober g C Q → ∀ S,
      heavy (load γ b φ S) Q ≤ ENNReal.ofReal w := by
  obtain ⟨K,hK,h⟩ := load_growth hl hu hb hφ 1 zero_lt_one
  refine ⟨K + 4*|C|,by positivity,fun n g Q hQ S => ?_⟩
  refine (heavy_mono (h S) Q).trans ?_
  simp only [one_mul]
  rw [heavy_add measurable_const (fun _ => hK) (fun p => sq_nonneg _) hQ.sym.1,heavy_const hQ.sym,
    ENNReal.ofReal_add hK (by positivity)]
  exact add_le_add le_rfl ((heavy_square hQ).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (le_abs_self C) (by norm_num))))

/-- Collisions for which both factors of the rate are at most `M`. -/
def lull (γ : ℝ) (b : ℝ → ℝ) (M : ℕ) : Set Collision := {z | ‖z.1.2‖^γ ≤ M ∧ max 0 (b (impact z)) ≤ M}

theorem lull_meas (hb : Measurable b) (M : ℕ) : MeasurableSet (lull γ b M) := by
  have hm : Measurable (fun z : Collision => ‖z.1.2‖^γ) := by fun_prop
  have hm' : Measurable (fun z : Collision => max 0 (b (impact z))) := measurable_const.max (hb.comp impact_meas)
  exact (measurableSet_le hm measurable_const).inter (measurableSet_le hm' measurable_const)

theorem calm_reverse (M : ℕ) (z : Collision) : reverseCollision z ∈ lull γ b M ↔ z ∈ lull γ b M := by
  have hn : ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ := norm_direction_scaled _ _
  simp only [lull,mem_setOf_eq,reverse_angle,hn]

theorem compl_reverse {S : Set Collision} (hs : ∀ z, reverseCollision z ∈ S ↔ z ∈ S) (z : Collision) :
    reverseCollision z ∈ Sᶜ ↔ z ∈ Sᶜ := not_congr (hs z)

theorem calm_eventually (γ : ℝ) (b : ℝ → ℝ) (z : Collision) : ∀ᶠ M : ℕ in atTop, z ∈ lull γ b M := by
  obtain ⟨M₀,h₀⟩ := exists_nat_ge (max (‖z.1.2‖^γ) (max 0 (b (impact z))))
  filter_upwards [eventually_ge_atTop M₀] with M hM
  have : (M₀:ℝ) ≤ M := by exact_mod_cast hM
  exact ⟨((le_max_left _ _).trans h₀).trans this,((le_max_right _ _).trans h₀).trans this⟩

theorem load_vanish (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : ∀ i, IsTest (φ i)) (p : Pair) :
    Tendsto (fun M => load γ b φ (lull γ b M)ᶜ p) atTop (𝓝 0) := by
  haveI := sphere_prob
  rw [show (0:ℝ) = ∑ i : Fin m, (0:ℝ) by simp]
  refine tendsto_finsetSum _ fun i _ => ?_
  have := tendsto_integral_of_dominated_convergence (μ := sphereLaw)
    (F := fun (M : ℕ) σ => ((lull γ b M)ᶜ).indicator (fun _ => (1:ℝ)) (p,σ) *
      Transport.scaledJump γ b (φ i) (p,σ)) (f := fun _ => 0)
    (fun σ => Transport.scaledJump γ b (φ i) (p,σ))
    (fun M => (((measurable_const.indicator (lull_meas hb.1 M).compl).mul
      (Transport.scaled_meas hb.1 (hφ i) γ)).comp measurable_prodMk_left).aestronglyMeasurable)
    (scaled_slice hl hu hb (hφ i) p) (fun M => ae_of_all _ fun σ => ?_) (ae_of_all _ fun σ => ?_)
  · rw [integral_zero] at this
    exact this
  · rw [norm_mul,Real.norm_of_nonneg (Transport.scaled_nn _ _ _ _),Real.norm_eq_abs]
    exact mul_le_of_le_one_left (Transport.scaled_nn _ _ _ _) (ind_bound _ _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [calm_eventually γ b (p,σ)] with M hM
    have hn : (p,σ) ∉ (lull γ b M)ᶜ := fun h => h hM
    rw [indicator_of_notMem hn,zero_mul]


/-- The weight of the collisions with a high rate is small, uniformly in the number of the particles. -/
theorem weight_small (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : ∀ i, IsTest (φ i)) (u : Vel)
    (hθ : 0 < θ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop, ∀ (n : ℕ) (Q : Law (n+2)),
      Sober (maxwellian 1 u θ) C Q → heavy (load γ b φ (lull γ b M)ᶜ) Q ≤ ENNReal.ofReal ε := by
  let g := maxwellian 1 u θ
  have hg : Admissible g := (maxwell_state u hθ).1
  have hδ : 0 < ε / (3*(4*|C|+1)) := by positivity
  obtain ⟨K,hK,h⟩ := load_growth hl hu hb hφ _ hδ
  obtain ⟨η,hη,hsmall⟩ := pair_small (u := u) hθ C (show 0 < ε/(3*(K+1)) by positivity)
  let A (M : ℕ) : Set Pair := {p | ε/3 < load γ b φ (lull γ b M)ᶜ p}
  have hA (M) : MeasurableSet (A M) :=
    measurableSet_lt measurable_const (load_meas hb.1 hφ (lull_meas hb.1 M).compl)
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
      filter_upwards [(load_vanish hl hu hb hφ p).eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with M hM
      rw [indicator_of_notMem]
      exact fun h' => lt_asymm h' hM
  filter_upwards [hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))] with M hM n Q hQ
  have hq := hsmall n Q hQ.sym hQ.level.1 (A M) (hA M) hM.le
  have hpt (p) : load γ b φ (lull γ b M)ᶜ p ≤ (ε/3 + K * (A M).indicator (fun _ => 1) p) +
      ε / (3*(4*|C|+1)) * ‖p.2‖^2 := by
    by_cases hp : p ∈ A M
    · rw [indicator_of_mem hp]
      have := h (lull γ b M)ᶜ p
      linarith [show 0 < ε/3 by positivity]
    · rw [indicator_of_notMem hp]
      have h₁ : load γ b φ (lull γ b M)ᶜ p ≤ ε/3 := le_of_not_gt hp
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

/-- Cauchy and Schwarz for the flux of the particles through a set of collisions. -/
theorem herd_flux (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : ∀ i, IsTest (φ i)) {B : Kernel}
    (hB : Measurable (Function.uncurry B)) (hB0 : ∀ z, 0 ≤ rateAt B z)
    (hBp : ∀ z, rateAt B z ≤ rateAt (power γ b) z) {Q : Law (n+2)} (hQ : SymmetricProb Q)
    {S : Set Collision} (hS : MeasurableSet S) (hs : ∀ z, reverseCollision z ∈ S ↔ z ∈ S)
    {J : Collision × State n → ℝ} (hJ : Measurable J) {A : ℝ} (hA : 0 ≤ A)
    (hJA : ∀ q, |J q| ≤ A * ‖leaps φ q.1‖) (hD : productionN B Q < ⊤) {w : ℝ} (hw : 0 ≤ w)
    (hW : heavy (load γ b φ S) Q ≤ ENNReal.ofReal w) :
    Integrable (fun q => S.indicator (fun _ => 1) q.1 * (rateAt B q.1 * (before Q q - after Q q) * J q))
      (fullLaw n) ∧
    (∫ q, |S.indicator (fun _ => 1) q.1 * (rateAt B q.1 * (before Q q - after Q q) * J q)| ∂fullLaw n) ≤
      A * Real.sqrt (8*w) * Real.sqrt (productionN B Q).toReal := by
  let D := productionN B Q
  have hrm : Measurable (fun q : Collision × State n => rateAt B q.1) :=
    hB.comp (show Measurable (fun q : Collision × State n => (q.1.1.2,q.1.2)) by fun_prop)
  have hbm : Measurable (before Q) := hQ.1.comp coord_meas
  have ham : Measurable (after Q) := hQ.1.comp coord_after
  have hb0 (q) : 0 ≤ before Q q := hQ.2.1 _
  have ha0 (q) : 0 ≤ after Q q := hQ.2.1 _
  have hSm : Measurable (fun q : Collision × State n => S.indicator (fun _ => (1:ℝ)) q.1) :=
    (measurable_const.indicator hS).comp measurable_fst
  let E (q : Collision × State n) := diss (rateAt B q.1) (after Q q) (before Q q)
  let R (z : Collision) : ℝ := ∑ i, Transport.scaledJump γ b (φ i) z
  have hRm : Measurable R := Finset.measurable_sum _ fun i _ => Transport.scaled_meas hb.1 (hφ i) γ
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
    rw [production_join hB hQ.1,ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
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
    have h₁ : (∫⁻ q, G q ∂fullLaw n) = heavy (load γ b φ S) Q := by
      refine (angle_first (f := fun z => ENNReal.ofReal (S.indicator (fun _ => 1) z * R z))
        ((measurable_const.indicator hS).mul hRm).ennreal_ofReal (density_meas hQ.1)).trans ?_
      refine lintegral_congr fun x => ?_
      rw [load_lintegral hl hu hb hφ hS]
    have h₂ : (∫⁻ q, G (reverseCollision q.1,q.2) ∂fullLaw n) = heavy (load γ b φ S) Q :=
      (exchange_preserving.lintegral_comp hGm).trans h₁
    have h₃ : (∫⁻ q, W q ∂fullLaw n) = ENNReal.ofReal (A^2) * (2 * heavy (load γ b φ S) Q) := by
      refine (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans ?_
      rw [lintegral_add_left hGm,h₁,h₂,two_mul]
    rw [h₃]
    calc ENNReal.ofReal (A^2) * (2 * heavy (load γ b φ S) Q)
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

end Kinetic.Kac
end
