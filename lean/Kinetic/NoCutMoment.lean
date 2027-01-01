module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutCore
public import Kinetic.KacHardFlow

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut
open Kac Kac.Flow Kac.Hard

variable {n : ℕ} {γ : ℝ} {b : ℝ → ℝ} {P : ℝ → Law (n+2)} {u : Vel} {θ : ℝ}

/-! ### Versions of the particle systems -/

/-- The angular function below a level. -/
def cap (b : ℝ → ℝ) (ρ x : ℝ) : ℝ := min (max 0 (b x)) ρ

theorem cap_meas (hb : Measurable b) (ρ : ℝ) : Measurable (cap b ρ) := (measurable_const.max hb).min measurable_const
theorem cap_nn {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℝ) : 0 ≤ cap b ρ x := le_min (le_max_left _ _) hρ
theorem cap_same {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℝ) : max 0 (cap b ρ x) = cap b ρ x := max_eq_right (cap_nn hρ x)
theorem cap_top {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℝ) : max 0 (cap b ρ x) ≤ ρ := by
  rw [cap_same hρ]
  exact min_le_right _ _

theorem hardCut_cap {r : ℝ≥0∞} (hr : r ≠ ⊤) : hardCut γ b r = power γ (cap b r.toReal) := by
  rw [hardCut,if_neg hr]
  funext k σ
  simp only [power,cap_same ENNReal.toReal_nonneg]
  rfl

theorem cutoff_cap {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cutoff γ (cap b ρ) (ENNReal.ofReal ρ) = cutoff γ b (ENNReal.ofReal ρ) := by
  rw [cutoff,cutoff,if_neg ENNReal.ofReal_ne_top,if_neg ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hρ]
  funext k σ
  rw [cap_same hρ]
  simp only [cap,min_assoc,min_self]

/-- Limits of systems with a bounded rate have the properties that the entropy needs. -/
theorem herd_of_cuts (hb : Measurable b) (hθ : 0 < θ) {U : ℕ → ℝ → Law (n+2)}
    (hU : ∀ k, MasterAt (cutoff γ b (ENNReal.ofReal (lev k))) (U k)) (hm : Measurable (Function.uncurry P))
    (hS : ∀ t, 0 ≤ t → SymmetricProb (P t))
    (hl : ∀ t, 0 ≤ t → Tendsto (fun k => ∫ V, |U k t V - P t V|) atTop (𝓝 0)) :
    Herd (power γ b) (maxwellian 1 u θ) P := by
  have hpm : Measurable (Function.uncurry (power γ b)) := by
    have := cutoff_meas (γ := γ) hb ⊤
    simpa [cutoff] using this
  refine ⟨hm,hS,fun f hf t ht => ?_,fun s t hs hst => ?_⟩
  · have hmap : (lawOf (P t)).map inv = (lawOf (P 0)).map inv := by
      ext E hE
      rw [Measure.map_apply inv_meas hE,Measure.map_apply inv_meas hE,lawOf_apply (hS t ht) (inv_meas hE),
        lawOf_apply (hS 0 le_rfl) (inv_meas hE)]
      let Φ : State (n+2) → ℝ := (inv ⁻¹' E).indicator fun _ => 1
      have hΦ : Measurable Φ := measurable_const.indicator (inv_meas hE)
      have hΦb (V) : |Φ V| ≤ 1 := by simp only [Φ,indicator]; split_ifs <;> simp
      have hlim (r : ℝ) (hr : 0 ≤ r) : Tendsto (fun k => ∫ V, Φ V * U k r V) atTop (𝓝 (∫ V, Φ V * P r V)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) (hl r hr)
        have hUi := ((hU k).2 r hr).1.2.2.1
        have j₁ : Integrable (fun V => Φ V * U k r V) := hUi.bdd_mul (c := 1) hΦ.aestronglyMeasurable (ae_of_all _ hΦb)
        have j₂ : Integrable (fun V => Φ V * P r V) :=
          (hS r hr).2.2.1.bdd_mul (c := 1) hΦ.aestronglyMeasurable (ae_of_all _ hΦb)
        rw [← integral_sub j₁ j₂]
        refine norm_integral_le_of_norm_le (hUi.sub (hS r hr).2.2.1).abs (ae_of_all _ fun V => ?_)
        rw [← mul_sub,norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hΦb V)
      have he (k) : (∫ V, Φ V * U k t V) = ∫ V, Φ V * U k 0 V := by
        have h₁ := same_of_master (mild_cutoff hb ENNReal.ofReal_lt_top) (hU k)
          (f := E.indicator fun _ => 1) (measurable_const.indicator hE) ht
        have h₂ (r : ℝ) (hr : 0 ≤ r) : (∫⁻ V, (E.indicator (fun _ => (1:ℝ≥0∞))) (inv V) ∂lawOf (U k r)) =
            ENNReal.ofReal (∫ V, Φ V * U k r V) := by
          rw [← lawOf_apply ((hU k).2 r hr).1 (inv_meas hE)]
          have : (fun V : State (n+2) => (E.indicator (fun _ => (1:ℝ≥0∞))) (inv V)) = (inv ⁻¹' E).indicator fun _ => 1 := rfl
          rw [this,lintegral_indicator (inv_meas hE)]
          simp
        rw [h₂ t ht,h₂ 0 le_rfl] at h₁
        have h₃ (r : ℝ) (hr : 0 ≤ r) : 0 ≤ ∫ V, Φ V * U k r V := integral_nonneg fun V =>
          mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) V) (((hU k).2 r hr).1.2.1 V)
        exact (ENNReal.ofReal_eq_ofReal_iff (h₃ t ht) (h₃ 0 le_rfl)).mp h₁
      congr 1
      exact tendsto_nhds_unique (hlim t ht) ((hlim 0 le_rfl).congr fun k => (he k).symm)
    change (∫⁻ V, f (inv V) ∂lawOf (P t)) = ∫⁻ V, f (inv V) ∂lawOf (P 0)
    rw [← lintegral_map hf inv_meas,hmap,lintegral_map hf inv_meas]
  · have hp0 (k σ) : 0 ≤ power γ b k σ := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_max_left _ _)
    exact drop_of_cuts hpm hp0 hθ hm (fun r hr => hS r (hs.trans hr)) hst fun m =>
      cut_passage hb hθ hU hm hS hl m hs hst

/-- Lemma 8.1 for a hard potential with a bounded angular part. -/
theorem herd_capped {A : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hb : Measurable b) (hA : ∀ θ ∈ Icc 0 Real.pi, max 0 (b θ) ≤ A)
    (h : MasterAt (power γ b) P) (hθ : 0 < θ) : Herd (power γ b) (maxwellian 1 u θ) P := by
  obtain ⟨U,a,hUm,ha,hUe⟩ := cool_systems h0 h1 hb hA h
  exact herd_of_cuts hb hθ hUm h.1 (fun s hs => (h.2 s hs).1) fun t ht => cool_close ha (h.2 t ht).1 hUe

/-! ### The weak form for unbounded rates -/

/-- The energy of all particles. -/
def stir (V : State (n+2)) : ℝ := ∑ i, ‖V i‖^2

theorem stir_meas : Measurable (stir : State (n+2) → ℝ) := by unfold stir; fun_prop
theorem stir_nn (V : State (n+2)) : 0 ≤ stir V := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem stir_eq (V : State (n+2)) : stir V = (inv V).2 := rfl
theorem stir_after (q : Collision × State n) : after stir q = before (stir : State (n+2) → ℝ) q :=
  congrArg Prod.snd (inv_after q)

theorem stir_int {Q : Law (n+2)} (hQ : SymmetricProb Q) (h : (∫⁻ V, ENNReal.ofReal (stir V) ∂lawOf Q) < ⊤) :
    Integrable (fun V => stir V * Q V) ∧ ENNReal.ofReal (∫ V, stir V * Q V) = ∫⁻ V, ENNReal.ofReal (stir V) ∂lawOf Q := by
  have e : (∫⁻ V, ENNReal.ofReal (stir V) ∂lawOf Q) = ∫⁻ V, ENNReal.ofReal (stir V * Q V) := by
    unfold lawOf
    rw [lintegral_withDensity_eq_lintegral_mul _ hQ.1.ennreal_ofReal stir_meas.ennreal_ofReal]
    refine lintegral_congr fun V => ?_
    rw [Pi.mul_apply,mul_comm,← ENNReal.ofReal_mul (stir_nn V)]
  have h0 (V) : 0 ≤ stir V * Q V := mul_nonneg (stir_nn V) (hQ.2.1 V)
  have hi : Integrable (fun V => stir V * Q V) := by
    refine ⟨(stir_meas.mul hQ.1).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0),← e]
    exact h
  exact ⟨hi,by rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0),e]⟩

/-- The rate of the first two particles is at most a multiple of one plus the energy. -/
theorem rate_stir {A : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hA0 : 0 ≤ A) (hA : ∀ θ ∈ Icc 0 Real.pi, max 0 (b θ) ≤ A)
    (q : Collision × State n) : 0 ≤ rateAt (power γ b) q.1 ∧ rateAt (power γ b) q.1 ≤ A * (1 + 2 * before stir q) := by
  have hp := Real.rpow_nonneg (norm_nonneg q.1.1.2) γ
  refine ⟨mul_nonneg hp (le_max_left _ _),?_⟩
  have h₁ : ‖q.1.1.2‖^2 ≤ 2 * before stir q := by
    have h₂ : ‖q.1.1.1 + (1/2:ℝ) • q.1.1.2‖^2 + ‖q.1.1.1 - (1/2:ℝ) • q.1.1.2‖^2 ≤ before (stir : State (n+2) → ℝ) q := by
      unfold before stir
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ,← add_assoc]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h₃ := parallelogram_law_with_norm ℝ q.1.1.1 ((1/2:ℝ) • q.1.1.2)
    have h₄ : ‖(1/2:ℝ) • q.1.1.2‖ = ‖q.1.1.2‖/2 := by rw [norm_smul]; norm_num; ring
    rw [h₄] at h₃
    nlinarith [sq_nonneg ‖q.1.1.1‖]
  change ‖q.1.1.2‖^γ * max 0 (b (angle q.1.1.2 q.1.2)) ≤ _
  rw [mul_comm]
  exact mul_le_mul (hA _ (angle_mem _ _)) ((power_square h0 h1 (norm_nonneg _)).trans (by linarith)) hp hA0

/-- The collisions of a system against a function of the states. -/
def swing (γ : ℝ) (b : ℝ → ℝ) (P : ℝ → Law (n+2)) (Φ : State (n+2) → ℝ) (x : ℝ × (Collision × State n)) : ℝ :=
  rateAt (power γ b) x.2.1 * (before (P x.1) x.2 - after (P x.1) x.2) * (after Φ x.2 - before Φ x.2)

theorem swing_meas_core {B : Kernel} (hB : Measurable (Function.uncurry B)) (hP : Measurable (Function.uncurry P))
    {Φ : State (n+2) → ℝ} (hΦ : Measurable Φ) : Measurable (fun x : ℝ × (Collision × State n) =>
      rateAt B x.2.1 * (before (P x.1) x.2 - after (P x.1) x.2) * (after Φ x.2 - before Φ x.2)) := by
  have hq : Measurable (fun q : Collision × State n => rateAt B q.1) :=
    hB.comp (by fun_prop : Measurable fun q : Collision × State n => (q.1.1.2,q.1.2))
  have hbm : Measurable (fun x : ℝ × (Collision × State n) => before (P x.1) x.2) :=
    hP.comp (measurable_fst.prodMk (before_preserving.measurable.comp measurable_snd))
  have ham : Measurable (fun x : ℝ × (Collision × State n) => after (P x.1) x.2) :=
    hP.comp (measurable_fst.prodMk (after_preserving.measurable.comp measurable_snd))
  exact ((hq.comp measurable_snd).mul (hbm.sub ham)).mul
    (((after_meas hΦ).comp measurable_snd).sub ((before_meas hΦ).comp measurable_snd))

theorem power_meas (hb : Measurable b) : Measurable (Function.uncurry (power γ b)) := by
  have := cutoff_meas (γ := γ) hb ⊤
  simpa [cutoff] using this

theorem swing_meas (hb : Measurable b) (hP : Measurable (Function.uncurry P)) {Φ : State (n+2) → ℝ} (hΦ : Measurable Φ) :
    Measurable (swing γ b P Φ) := swing_meas_core (power_meas hb) hP hΦ

/-- One plus twice the energy, times the density. -/
def loaded (P : ℝ → Law (n+2)) (τ : ℝ) : Law (n+2) := fun V => P τ V + 2 * (stir V * P τ V)

theorem swing_bound {A C : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hA0 : 0 ≤ A)
    (hA : ∀ θ ∈ Icc 0 Real.pi, max 0 (b θ) ≤ A) {Φ : State (n+2) → ℝ} (hC : ∀ V, |Φ V| ≤ C) {τ : ℝ}
    (hP : ∀ V, 0 ≤ P τ V) (q : Collision × State n) :
    ‖swing γ b P Φ (τ,q)‖ ≤ (2*C*A) * (before (loaded P τ) q + after (loaded P τ) q) := by
  have r := rate_stir h0 h1 hA0 hA q
  have p₁ : 0 ≤ before (P τ) q := hP _
  have p₂ : 0 ≤ after (P τ) q := hP _
  have f₁ := abs_le.mp (hC (join (q.1.1.1, ‖q.1.1.2‖ • q.1.2.val) q.2))
  have f₂ := abs_le.mp (hC (join q.1.1 q.2))
  have e₁ : |after Φ q - before Φ q| ≤ 2*C := abs_le.mpr ⟨by unfold after before; linarith,by unfold after before; linarith⟩
  have e₂ : |before (P τ) q - after (P τ) q| ≤ before (P τ) q + after (P τ) q := abs_le.mpr ⟨by linarith,by linarith⟩
  have e₃ : before (loaded P τ) q + after (loaded P τ) q = (1 + 2 * before stir q) * (before (P τ) q + after (P τ) q) := by
    have h₁ : after (loaded P τ) q = after (P τ) q + 2 * (after stir q * after (P τ) q) := rfl
    have h₂ : before (loaded P τ) q = before (P τ) q + 2 * (before stir q * before (P τ) q) := rfl
    rw [h₁,h₂,stir_after]
    ring
  rw [swing,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg r.1,e₃]
  have g₁ := mul_le_mul r.2 e₂ (abs_nonneg _) (r.1.trans r.2)
  have g₂ := mul_le_mul g₁ e₁ (abs_nonneg _) (mul_nonneg (r.1.trans r.2) (add_nonneg p₁ p₂))
  exact g₂.trans (le_of_eq (by ring))

theorem loaded_int {g : Density} {B : Kernel} (hH : Herd B g P) (hE : (∫⁻ V, ENNReal.ofReal (stir V) ∂lawOf (P 0)) < ⊤) :
    ∃ E, ∀ τ, 0 ≤ τ → Integrable (loaded P τ) ∧ (∫ V, loaded P τ V) = E := by
  have hen (τ : ℝ) (hτ : 0 ≤ τ) : (∫⁻ V, ENNReal.ofReal (stir V) ∂lawOf (P τ)) = ∫⁻ V, ENNReal.ofReal (stir V) ∂lawOf (P 0) :=
    hH.same (fun x => ENNReal.ofReal x.2) measurable_snd.ennreal_ofReal τ hτ
  refine ⟨1 + 2 * ∫ V, stir V * P 0 V,fun τ hτ => ?_⟩
  have hS := hH.sym τ hτ
  have h₁ := stir_int (hH.sym 0 le_rfl) hE
  have h₂ := stir_int hS (by rw [hen τ hτ]; exact hE)
  have h₃ : (∫ V, stir V * P τ V) = ∫ V, stir V * P 0 V := by
    have h₃ : ENNReal.ofReal (∫ V, stir V * P τ V) = ENNReal.ofReal (∫ V, stir V * P 0 V) := by rw [h₂.2,h₁.2,hen τ hτ]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun V => mul_nonneg (stir_nn V) (hS.2.1 V))
      (integral_nonneg fun V => mul_nonneg (stir_nn V) ((hH.sym 0 le_rfl).2.1 V))).mp h₃
  have j₂ : Integrable (fun V => 2 * (stir V * P τ V)) := h₂.1.const_mul 2
  refine ⟨hS.2.2.1.add j₂,?_⟩
  change (∫ V, (P τ V + 2 * (stir V * P τ V))) = _
  rw [integral_add hS.2.2.1 j₂,integral_const_mul,h₃,hS.2.2.2.1]

theorem swing_int {A C : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hb : Measurable b) (hA0 : 0 ≤ A)
    (hA : ∀ θ ∈ Icc 0 Real.pi, max 0 (b θ) ≤ A) {g : Density} {B : Kernel} (hH : Herd B g P)
    (hE : (∫⁻ V, ENNReal.ofReal (stir V) ∂lawOf (P 0)) < ⊤) {Φ : State (n+2) → ℝ} (hΦ : Measurable Φ) (hC : ∀ V, |Φ V| ≤ C)
    {s t : ℝ} (hs : 0 ≤ s) : Integrable (swing γ b P Φ) ((volume.restrict (Ioc s t)).prod (fullLaw n)) := by
  have hσ := full_sigma (n := n)
  have hGm := swing_meas (γ := γ) hb hH.meas hΦ
  obtain ⟨E,hL⟩ := loaded_int hH hE
  have hsl (τ : ℝ) (hτ : 0 ≤ τ) : Integrable (fun q => (2*C*A) * (before (loaded P τ) q + after (loaded P τ) q)) (fullLaw n) ∧
      (∫ q, (2*C*A) * (before (loaded P τ) q + after (loaded P τ) q) ∂fullLaw n) = (2*C*A) * (E+E) := by
    have j := hL τ hτ
    have j₁ := Flow.before_int j.1
    have j₂ := Flow.after_int j.1
    refine ⟨(j₁.add j₂).const_mul _,?_⟩
    rw [integral_const_mul,integral_add j₁ j₂,before_integral j.1,after_integral j.1,j.2]
  rw [integrable_prod_iff hGm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hτ0 := hs.trans hτ.1.le
    exact (hsl τ hτ0).1.mono' (hGm.comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ (swing_bound h0 h1 hA0 hA hC (hH.sym τ hτ0).2.1))
  · refine (integrable_const ((2*C*A) * (E+E))).mono' hGm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hτ0 := hs.trans hτ.1.le
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),← (hsl τ hτ0).2]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hsl τ hτ0).1
      (ae_of_all _ (swing_bound h0 h1 hA0 hA hC (hH.sym τ hτ0).2.1))

/-- Means of a bounded function along systems that converge in the mean. -/
theorem mean_passage {W : ℕ → Law (n+2)} {Q : Law (n+2)} (hW : ∀ k, Integrable (W k)) (hQ : Integrable Q)
    (hl : Tendsto (fun k => ∫ V, |W k V - Q V|) atTop (𝓝 0)) {Φ : State (n+2) → ℝ} (hΦ : Measurable Φ) {C : ℝ}
    (hC : ∀ V, |Φ V| ≤ C) : Tendsto (fun k => ∫ V, Φ V * W k V) atTop (𝓝 (∫ V, Φ V * Q V)) := by
  have hl' := hl.const_mul C
  rw [mul_zero] at hl'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hl'
  have hbd (f : State (n+2) → ℝ) (hf : Integrable f) : Integrable (fun V => Φ V * f V) :=
    hf.bdd_mul (c := C) hΦ.aestronglyMeasurable (ae_of_all _ hC)
  rw [← integral_sub (hbd _ (hW k)) (hbd _ hQ),← integral_const_mul]
  refine norm_integral_le_of_norm_le (((hW k).sub hQ).abs.const_mul C) (ae_of_all _ fun V => ?_)
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (hC V) (norm_nonneg _)

theorem weak_capped {A : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hb : Measurable b) (hA0 : 0 ≤ A)
    (hA : ∀ θ ∈ Icc 0 Real.pi, max 0 (b θ) ≤ A) (h : MasterAt (power γ b) P)
    (hE : (∫⁻ V, ENNReal.ofReal (∑ i, ‖V i‖^2) ∂lawOf (P 0)) < ⊤) : WeakMaster (power γ b) P := by
  have hH : Herd (power γ b) (maxwellian 1 0 1) P := herd_capped h0 h1 hb hA h one_pos
  obtain ⟨W,a,hW,ha,hWe⟩ := cool_systems h0 h1 hb hA h
  have hS (s : ℝ) (hs : 0 ≤ s) := (h.2 s hs).1
  have hσ := full_sigma (n := n)
  rintro Φ hΦ ⟨C,hC⟩ hs s t hs0 hst
  have hG := swing_int (t := t) h0 h1 hb hA0 hA hH hE hΦ hC hs0
  have hbd (f : State (n+2) → ℝ) (hf : Integrable f) : Integrable (fun V => Φ V * f V) :=
    hf.bdd_mul (c := C) hΦ.aestronglyMeasurable (ae_of_all _ hC)
  have hRl : Tendsto (fun k : ℕ => (k:ℝ)/2) atTop atTop := tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have hleft : Tendsto (fun k => ∫ V, Φ V * (W k t V - W k s V)) atTop (𝓝 (∫ V, Φ V * (P t V - P s V))) := by
    have hone (r : ℝ) (hr : 0 ≤ r) := mean_passage (fun k => ((hW k).2 r hr).1.2.2.1) (hS r hr).2.2.1
      (cool_close ha (hS r hr) hWe) hΦ hC
    have ht := hs0.trans hst
    have h₁ := (hone t ht).sub (hone s hs0)
    rw [← integral_sub (hbd _ (hS t ht).2.2.1) (hbd _ (hS s hs0).2.2.1)] at h₁
    simp only [mul_sub]
    refine h₁.congr fun k => ?_
    exact (integral_sub (hbd _ ((hW k).2 t ht).1.2.2.1) (hbd _ ((hW k).2 s hs0).1.2.2.1)).symm
  have hright : Tendsto (fun k => (((n+2 : ℕ) : ℝ)/4) * ∫ x, a k * (before (cool ((k:ℝ)/2)) x.2 * swing γ b P Φ x)
      ∂((volume.restrict (Ioc s t)).prod (fullLaw n))) atTop
      (𝓝 ((((n+2 : ℕ) : ℝ)/4) * ∫ x, swing γ b P Φ x ∂((volume.restrict (Ioc s t)).prod (fullLaw n)))) := by
    refine Tendsto.const_mul _ ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun x => 2 * ‖swing γ b P Φ x‖) (Eventually.of_forall fun k =>
      (measurable_const.mul (((before_meas (cool_meas _)).comp measurable_snd).mul (swing_meas hb h.1 hΦ))).aestronglyMeasurable) ?_
      (hG.norm.const_mul 2) (ae_of_all _ fun x => ?_)
    · filter_upwards [hWe] with k hk
      refine ae_of_all _ fun x => ?_
      rw [norm_mul,norm_mul,Real.norm_of_nonneg hk.1]
      exact mul_le_mul hk.2.1 (mul_le_of_le_one_left (norm_nonneg _) (cool_abs _ _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
    · have h₁ : Tendsto (fun k => a k * (before (cool ((k:ℝ)/2)) x.2 * swing γ b P Φ x)) atTop (𝓝 (1 * (1 * swing γ b P Φ x))) := by
        refine ha.mul ((tendsto_const_nhds.congr' ?_).mul_const _)
        filter_upwards [cool_limit (join x.2.1.1 x.2.2) hRl] with k hk using hk.symm
      rwa [one_mul,one_mul] at h₁
  have heq : ∀ᶠ k in atTop, (∫ V, Φ V * (W k t V - W k s V)) = (((n+2 : ℕ) : ℝ)/4) *
      ∫ x, a k * (before (cool ((k:ℝ)/2)) x.2 * swing γ b P Φ x) ∂((volume.restrict (Ioc s t)).prod (fullLaw n)) := by
    filter_upwards [hWe] with k hk
    obtain ⟨hk1,hk2,hkW,hkr,hkA⟩ := hk
    have hi : Integrable (fun x => a k * (before (cool ((k:ℝ)/2)) x.2 * swing γ b P Φ x)) ((volume.restrict (Ioc s t)).prod (fullLaw n)) :=
      (hG.bdd_mul (c := 1) ((before_meas (cool_meas _)).comp measurable_snd).aestronglyMeasurable
        (ae_of_all _ fun x => cool_abs _ _)).const_mul _
    rw [weak_of_master (mild_cutoff hb ENNReal.ofReal_lt_top) (hW k) Φ hΦ ⟨C,hC⟩ hs s t hs0 hst,integral_prod _ hi]
    refine congrArg (fun y => (((n+2 : ℕ) : ℝ)/4) * y) ?_
    refine integral_congr_ae (ae_of_all _ fun τ => integral_congr_ae (ae_of_all _ fun q => ?_))
    have w₁ : before (W k τ) q = a k * (before (cool ((k:ℝ)/2)) q * before (P τ) q) := hkW τ _
    have w₂ : after (W k τ) q = a k * (before (cool ((k:ℝ)/2)) q * after (P τ) q) := by
      rw [← cool_after]
      exact hkW τ _
    simp only [w₁,w₂,swing]
    by_cases hq : before (cool ((k:ℝ)/2)) q = 0
    · simp only [hq,zero_mul,mul_zero,sub_self]
    · have hr : rateAt (cutoff γ b (ENNReal.ofReal (lev k))) q.1 = rateAt (power γ b) q.1 := by
        have := cool_rate (b := b) h0 h1 hA hkr hkA (V := join q.1.1 q.2) hq (i := 0) (j := 1) (by simp) q.1.2
        have e : join q.1.1 q.2 0 - join q.1.1 q.2 1 = q.1.1.2 := by
          change (q.1.1.1 + (1/2:ℝ) • q.1.1.2) - (q.1.1.1 - (1/2:ℝ) • q.1.1.2) = _
          module
        rwa [e] at this
      rw [hr]
      ring
  have key := tendsto_nhds_unique (hleft.congr' heq) hright
  rw [key,integral_prod _ hG]
  rfl

/-! ### Systems without a cut-off -/

/-- The part of a system with bounded energy moves with a bounded rate, after a normalization. -/
theorem cool_one {A R r : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hb : Measurable b) (hA : ∀ θ ∈ Icc 0 Real.pi, max 0 (b θ) ≤ A)
    (h : MasterAt (power γ b) P) (hr : 1 + 2*R ≤ r) (hr' : A ≤ r) (hm : 0 < ∫ V, cool R V * P 0 V) :
    MasterAt (cutoff γ b (ENNReal.ofReal r)) fun t V => (∫ V, cool R V * P 0 V)⁻¹ * (cool R V * P t V) := by
  have hS (s : ℝ) (hs : 0 ≤ s) := (h.2 s hs).1
  let m := ∫ V, cool R V * P 0 V
  have hm0 : 0 < m := hm
  let F (t : ℝ) : Law (n+2) := fun V => m⁻¹ * (cool R V * P t V)
  have hgen (s : ℝ) (V : State (n+2)) : generator (cutoff γ b (ENNReal.ofReal r)) (F s) V =
      m⁻¹ * cool R V * generator (power γ b) (P s) V := cool_generator h0 h1 hA hr hr' (P s) _ V
  change MasterAt (cutoff γ b (ENNReal.ofReal r)) F
  refine ⟨measurable_const.mul (((cool_meas _).comp measurable_snd).mul h.1),fun t ht => ⟨⟨?_,fun V => ?_,?_,?_,fun π => ?_⟩,?_,?_⟩⟩
  · exact measurable_const.mul ((cool_meas _).mul (hS t ht).1)
  · exact mul_nonneg (inv_nonneg.mpr hm0.le) (mul_nonneg (cool_nn _ V) ((hS t ht).2.1 V))
  · exact ((hS t ht).2.2.1.bdd_mul (c := 1) (cool_meas _).aestronglyMeasurable (ae_of_all _ (cool_abs _))).const_mul _
  · change (∫ V, m⁻¹ * (cool R V * P t V)) = 1
    rw [integral_const_mul,cool_mass h0 h1 hb hA h R ht]
    exact inv_mul_cancel₀ hm0.ne'
  · filter_upwards [(hS t ht).2.2.2.2 π] with V hV
    simp only [F,hV,cool_inv _ (inv_perm π V)]
  · filter_upwards [(h.2 t ht).2.1] with V hV
    filter_upwards [hV] with s hs i j hij
    refine ((hs i j hij).const_mul (m⁻¹ * cool R V)).congr (ae_of_all _ fun σ => ?_)
    simp only [F]
    rw [cool_jump _ hij.ne]
    by_cases hV0 : cool R V = 0
    · simp [hV0]
    · rw [cool_rate h0 h1 hA hr hr' hV0 hij.ne]
      ring
  · filter_upwards [(h.2 t ht).2.2] with V hV
    change IntegrableOn (fun s => generator (cutoff γ b (ENNReal.ofReal r)) (F s) V) _ ∧ F t V - F 0 V =
      ∫ s in Ioc 0 t, generator (cutoff γ b (ENNReal.ofReal r)) (F s) V
    simp only [hgen]
    refine ⟨hV.1.const_mul _,?_⟩
    rw [integral_const_mul,← hV.2]
    simp only [F]
    ring

/-- The limit without a cut-off is a limit of systems with bounded rates. -/
theorem open_systems (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hb : Measurable b) (hP : ∀ t, 0 ≤ t → SymmetricProb (P t))
    {U : ℝ → ℝ → Law (n+2)} (hU : ∀ r > 0, U r 0 =ᵐ[volume] P 0 ∧ MasterAt (hardCut γ b (ENNReal.ofReal r)) (U r))
    (hl : ∀ t ≥ 0, Tendsto (fun r => ∫ V, |U r t V - P t V|) atTop (𝓝 0)) :
    ∃ W : ℕ → ℝ → Law (n+2), (∀ k, MasterAt (cutoff γ b (ENNReal.ofReal (lev k))) (W k)) ∧
      ∀ t, 0 ≤ t → Tendsto (fun k => ∫ V, |W k t V - P t V|) atTop (𝓝 0) := by
  classical
  let R (k : ℕ) : ℝ := k/2
  have hRl : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  let m (k : ℕ) := ∫ V, cool (R k) V * P 0 V
  have hUk (k : ℕ) : MasterAt (power γ (cap b (lev k))) (U (lev k)) := by
    have := (hU (lev k) (lev_pos k)).2
    rwa [hardCut_cap ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (lev_pos k).le] at this
  have hmk (k : ℕ) : (∫ V, cool (R k) V * U (lev k) 0 V) = m k := by
    refine integral_congr_ae ?_
    filter_upwards [(hU (lev k) (lev_pos k)).1] with V hV
    rw [hV]
  have hcool {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun k => ∫ V, |cool (R k) V * P t V - P t V|) atTop (𝓝 0) := by
    have h : Tendsto (fun k => ∫ V, |cool (R k) V * P t V - P t V|) atTop (𝓝 (∫ _ : State (n+2), (0:ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (P t) (fun k =>
        (((cool_meas _).mul (hP t ht).1).sub (hP t ht).1).abs.aestronglyMeasurable) (hP t ht).2.2.1
        (fun k => ae_of_all _ fun V => ?_) (ae_of_all _ fun V => ?_)
      · have h₁ := (hP t ht).2.1 V
        have h₂ := mul_nonneg (cool_nn (R k) V) h₁
        have h₃ : cool (R k) V * P t V ≤ P t V := mul_le_of_le_one_left h₁ (cool_le _ V)
        rw [Real.norm_eq_abs,abs_abs]
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [cool_limit V hRl] with k hk
        rw [hk,one_mul,sub_self,abs_zero]
    rwa [integral_zero] at h
  have hml : Tendsto m atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) (hcool le_rfl)
    have i₁ : Integrable (fun V => cool (R k) V * P 0 V) :=
      (hP 0 le_rfl).2.2.1.bdd_mul (c := 1) (cool_meas _).aestronglyMeasurable (ae_of_all _ (cool_abs _))
    have e : m k - 1 = ∫ V, (cool (R k) V * P 0 V - P 0 V) := by
      rw [integral_sub i₁ (hP 0 le_rfl).2.2.1,(hP 0 le_rfl).2.2.2.1]
    rw [e]
    exact norm_integral_le_integral_norm _
  refine ⟨fun k => if 0 < m k then fun t V => (m k)⁻¹ * (cool (R k) V * U (lev k) t V) else
    fun _ => tensor (maxwellian 1 0 1) (n+2),fun k => ?_,fun t ht => ?_⟩
  · by_cases hk : 0 < m k
    · simp only [if_pos hk]
      have := cool_one (R := R k) (r := lev k) h0 h1 (cap_meas hb _) (fun θ _ => cap_top (lev_pos k).le θ) (hUk k)
        (by simp only [R,lev]; linarith) le_rfl (by rw [hmk]; exact hk)
      rw [hmk,cutoff_cap (lev_pos k).le] at this
      exact this
    · simp only [if_neg hk]
      exact steady_master hb 0 one_pos
  · have h₁ : Tendsto (fun k => |(m k)⁻¹ - 1| + (m k)⁻¹ * ((∫ V, |U (lev k) t V - P t V|) +
        ∫ V, |cool (R k) V * P t V - P t V|)) atTop (𝓝 (|1⁻¹ - 1| + 1⁻¹ * (0 + 0))) :=
      ((hml.inv₀ one_ne_zero).sub_const 1).abs.add ((hml.inv₀ one_ne_zero).mul (((hl t ht).comp lev_limit).add (hcool ht)))
    have h₂ : |(1:ℝ)⁻¹ - 1| + (1:ℝ)⁻¹ * (0 + 0) = 0 := by norm_num
    rw [h₂] at h₁
    refine squeeze_zero' (Eventually.of_forall fun k => integral_nonneg fun _ => abs_nonneg _) ?_ h₁
    filter_upwards [hml.eventually (lt_mem_nhds one_pos)] with k hk
    simp only [if_pos hk]
    have hu := ((hUk k).2 t ht).1
    have hp := hP t ht
    have hi := inv_pos.mpr hk
    have j₁ : Integrable (fun V => |U (lev k) t V - P t V|) := (hu.2.2.1.sub hp.2.2.1).abs
    have hci : Integrable (fun V => cool (R k) V * P t V) :=
      hp.2.2.1.bdd_mul (c := 1) (cool_meas _).aestronglyMeasurable (ae_of_all _ (cool_abs _))
    have j₂ : Integrable (fun V => |cool (R k) V * P t V - P t V|) := (hci.sub hp.2.2.1).abs
    have j₃ : Integrable (fun V => |(m k)⁻¹ - 1| * P t V) := hp.2.2.1.const_mul _
    have e : |(m k)⁻¹ - 1| + (m k)⁻¹ * ((∫ V, |U (lev k) t V - P t V|) + ∫ V, |cool (R k) V * P t V - P t V|) =
        ∫ V, (|(m k)⁻¹ - 1| * P t V + (m k)⁻¹ * (|U (lev k) t V - P t V| + |cool (R k) V * P t V - P t V|)) := by
      have j₄ : Integrable (fun V => (m k)⁻¹ * (|U (lev k) t V - P t V| + |cool (R k) V * P t V - P t V|)) := (j₁.add j₂).const_mul _
      rw [integral_add j₃ j₄,integral_const_mul,integral_const_mul,integral_add j₁ j₂,hp.2.2.2.1,mul_one]
    rw [e]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (j₃.add ((j₁.add j₂).const_mul _)) (ae_of_all _ fun V => ?_)
    have e₁ : (m k)⁻¹ * (cool (R k) V * U (lev k) t V) - P t V = ((m k)⁻¹ - 1) * P t V +
        (m k)⁻¹ * (cool (R k) V * (U (lev k) t V - P t V) + (cool (R k) V * P t V - P t V)) := by ring
    change |(m k)⁻¹ * (cool (R k) V * U (lev k) t V) - P t V| ≤ _
    rw [e₁]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (hp.2.1 V)]
    · rw [abs_mul,abs_of_pos hi]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ le_rfl)) hi.le
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (cool_abs _ V)

/-- Each system has a version that is measurable in the time, with its approximation. -/
theorem versions_hard (h : Steep γ b) : Versions γ b := by
  intro n r P hr hM u θ hθ _ hE
  have hb := h.ang.1
  have facts {ρ : ℝ≥0∞} (hρ : ρ ≠ ⊤) {U : ℝ → Law (n+2)} (hU : MasterAt (hardCut γ b ρ) U)
      (hU0 : (∫⁻ V, ENNReal.ofReal (∑ i, ‖V i‖^2) ∂lawOf (U 0)) < ⊤) :
      Herd (hardCut γ b ρ) (maxwellian 1 u θ) U ∧ WeakMaster (hardCut γ b ρ) U := by
    rw [hardCut_cap hρ] at hU ⊢
    have hA (x : ℝ) (_ : x ∈ Icc 0 Real.pi) := cap_top (b := b) (ρ := ρ.toReal) ENNReal.toReal_nonneg x
    exact ⟨herd_capped h.lo h.hi (cap_meas hb _) hA hU hθ,
      weak_capped h.lo h.hi (cap_meas hb _) ENNReal.toReal_nonneg hA hU hU0⟩
  by_cases hrt : r = ⊤
  · subst hrt
    unfold Moves at hM
    rw [if_pos rfl] at hM
    obtain ⟨hP,U,hU,hl⟩ := hM
    obtain ⟨W,hW,hWl⟩ := open_systems h.lo h.hi hb hP hU hl
    obtain ⟨P',hm,h0,he⟩ := joint_version (μ := (volume : Measure (State (n+2)))) (u := W) (f := P)
      (fun k => (hW k).1) (fun k t ht => ((hW k).2 t ht).1.2.2.1) (fun t ht => (hP t ht).2.2.1)
      (fun t V ht => (hP t ht).2.1 V) hWl
    have hS (t) (ht : 0 ≤ t) : SymmetricProb (P' t) :=
      prob_congr (hP t ht) (hm.comp measurable_prodMk_left) (h0 t) (he t ht)
    have hWl' (t) (ht : 0 ≤ t) : Tendsto (fun k => ∫ V, |W k t V - P' t V|) atTop (𝓝 0) := by
      refine (hWl t ht).congr fun k => integral_congr_ae ?_
      filter_upwards [he t ht] with V hV
      rw [hV]
    have ht : hardCut γ b ⊤ = power γ b := if_pos rfl
    refine ⟨P',by rw [ht]; exact herd_of_cuts hb hθ hW hm hS hWl',he,fun F hF ε hε K => ?_⟩
    have hev : ∀ᶠ r in atTop, ∀ t ∈ F, (∫ V, |U r t V - P t V|) ≤ ε := by
      rw [Filter.eventually_all_finset]
      intro t ht
      exact ((hl t (hF t ht)).eventually (gt_mem_nhds hε)).mono fun r hr => hr.le
    obtain ⟨r,h₁,h₂,h₃⟩ := (hev.and ((eventually_ge_atTop K).and (eventually_gt_atTop 0))).exists
    obtain ⟨h₄,h₅⟩ := hU r h₃
    have h₆ : lawOf (U r 0) = lawOf (P 0) := lawOf_congr h₄
    obtain ⟨h₇,h₈⟩ := facts ENNReal.ofReal_ne_top h₅ (by rw [h₆]; exact hE)
    refine ⟨ENNReal.ofReal r,ENNReal.ofReal_lt_top,(min_le_right _ _).trans (ENNReal.ofReal_le_ofReal h₂),U r,h₇,h₈,h₅,
      h₄.trans (he 0 le_rfl).symm,fun t ht => le_trans (le_of_eq ?_) (h₁ t ht)⟩
    refine integral_congr_ae ?_
    filter_upwards [he t (hF t ht)] with V hV
    rw [hV]
  · unfold Moves at hM
    rw [if_neg hrt] at hM
    obtain ⟨h₁,h₂⟩ := facts hrt hM hE
    exact ⟨P,h₁,fun _ _ => EventuallyEq.rfl,fun F hF ε hε K => ⟨r,lt_top_iff_ne_top.mpr hrt,min_le_left _ _,P,h₁,h₂,hM,
      EventuallyEq.rfl,fun t _ => by simp [hε.le]⟩⟩

end Kinetic.NoCut
end
