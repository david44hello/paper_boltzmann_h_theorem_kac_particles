module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacPrintedA
public import Kinetic.BoltzmannMoments

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Weak Kinetic.Kac
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed

/-! ### Conservation of the moments when the energy is only integrable in the time -/

variable {γ s t : ℝ} {b : ℝ → ℝ} {f : Path}

/-- A curve of probability densities whose production and energy are integrable over an interval of times. -/
structure Loose (γ : ℝ) (b : ℝ → ℝ) (f : Path) (s t : ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  adm : ∀ τ, Admissible (f τ)
  one : ∀ τ, mass (f τ) = 1
  energy : (∫⁻ τ in Ioc s t, ENNReal.ofReal (energy (f τ))) < ⊤
  prod : (∫⁻ τ in Ioc s t, productionB (power γ b) (f τ)) < ⊤

theorem Loose.pairs (h : Loose γ b f s t) : Integrable (pairBudget f) ((volume.restrict (Ioc s t)).prod volume) := by
  have hm : Measurable (pairBudget f) :=
    (show Measurable (fun p : ℝ × Pair => 1 + ‖p.2.2‖^2) by fun_prop).mul (binary_family h.meas)
  have h0 (p : ℝ × Pair) : 0 ≤ pairBudget f p := mul_nonneg (by positivity) (binary_nonneg (h.adm _).2.1 p.2)
  refine ⟨hm.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0),lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  have h₁ : (∫⁻ τ in Ioc s t, ∫⁻ z, ENNReal.ofReal (pairBudget f (τ,z))) ≤
      ∫⁻ τ in Ioc s t, (1 + ENNReal.ofReal 4 * ENNReal.ofReal (Kinetic.energy (f τ))) := by
    refine lintegral_mono fun τ => ?_
    have h₂ := (binary_moment (h.adm τ)).2
    rw [h.one] at h₂
    refine h₂.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one
      (mul_nonneg (by norm_num) (energy_nn (h.adm τ)))]
    norm_num
  refine h₁.trans_lt ?_
  rw [lintegral_add_left measurable_const,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.add_lt_top.mpr ⟨?_,ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.energy⟩
  simp

theorem Loose.budget (h : Loose γ b f s t) (hb : Measurable b) (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) (hfin : angularMoment b 2 < ⊤) :
    Integrable (collisionBudget b f) ((volume.restrict (Ioc s t)).prod collisionLaw) := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  let := collision_sigma_finite
  have hm : Measurable (pairBudget f) :=
    (show Measurable (fun p : ℝ × Pair => 1 + ‖p.2.2‖^2) by fun_prop).mul (binary_family h.meas)
  have hn : Measurable (collisionBudget b f) :=
    ((impactCost_meas hb).comp measurable_snd).mul (hm.comp (by fun_prop))
  have hi := (hasFiniteIntegral_iff_norm _).mp h.pairs.2
  refine ⟨hn.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_eq_of_lt ?_ (ENNReal.mul_lt_top hi hfin)
  rw [lintegral_prod _ hn.norm.ennreal_ofReal.aemeasurable,
    lintegral_prod _ hm.norm.ennreal_ofReal.aemeasurable,
    ← lintegral_mul_const _ hm.norm.ennreal_ofReal.lintegral_prod_right']
  refine lintegral_congr fun τ => ?_
  have hτ : Measurable (fun z => collisionBudget b f (τ,z)) := hn.comp (measurable_const.prodMk measurable_id)
  have hτ' : Measurable (fun z => pairBudget f (τ,z)) := hm.comp (measurable_const.prodMk measurable_id)
  rw [collisionLaw,lintegral_prod _ hτ.norm.ennreal_ofReal.aemeasurable,← lintegral_mul_const _ hτ'.norm.ennreal_ofReal]
  refine lintegral_congr_ae ?_
  filter_upwards [pair_norm_pos] with z hz
  simp only [collisionBudget,norm_mul,Real.norm_of_nonneg (impactCost_nonneg b _),ENNReal.ofReal_mul (impactCost_nonneg b _)]
  have hσ : Measurable (fun σ => impactCost b (z,σ)) := (impactCost_meas hb).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_mul_const _ hσ.ennreal_ofReal,impactCost_integral hb hp hz,mul_comm]

theorem Loose.paired (h : Loose γ b f s t) (hb : Measurable b) (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ) (hfin : angularMoment b 2 < ⊤) :
    Integrable (pairedBudget b f) ((volume.restrict (Ioc s t)).prod collisionLaw) := by
  let := collision_sigma_finite
  have hi := h.budget hb hp hfin
  have hm := (MeasurePreserving.id (volume.restrict (Ioc s t))).prod reverse_preserving
  exact hi.add (hm.integrable_comp_of_integrable hi)

theorem paired_nn (h : Loose γ b f s t) (p : ℝ × Collision) : 0 ≤ pairedBudget b f p := by
  rw [pairedBudget_eq]
  exact mul_nonneg (impactCost_nonneg _ _) (mul_nonneg (by positivity)
    (add_nonneg (incoming_nn (h.adm _) _) (outgoing_nn (h.adm _) _)))

theorem Loose.heats (h : Loose γ b f s t) (hb : Measurable b) :
    Measurable (fun p : ℝ × Collision => heat (power γ b) f p.1 p.2) ∧
    (∫⁻ p, heat (power γ b) f p.1 p.2 ∂(volume.restrict (Ioc s t)).prod collisionLaw) < ⊤ := by
  let := collision_sigma_finite
  obtain ⟨hr,hx,hy⟩ := joint_inputs (γ := γ) hb h.meas
  have hm : Measurable (fun p : ℝ × Collision => heat (power γ b) f p.1 p.2) := measurable_diss hr hx hy
  refine ⟨hm,?_⟩
  rw [lintegral_prod _ hm.aemeasurable]
  refine lt_of_eq_of_lt ?_ (ENNReal.mul_lt_top h.prod (by norm_num : (4:ℝ≥0∞) < ⊤))
  rw [← lintegral_mul_const' _ _ (by norm_num : (4:ℝ≥0∞) ≠ ⊤)]
  exact lintegral_congr fun τ => (ENNReal.div_mul_cancel (by norm_num : (4:ℝ≥0∞) ≠ 0) (by norm_num : (4:ℝ≥0∞) ≠ ⊤)).symm

theorem Loose.small (h : Loose γ b f s t) (hγ : -4 ≤ γ) (hb : Measurable b) (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ)
    (hfin : angularMoment b 2 < ⊤) : Integrable (smallCollision γ b f) ((volume.restrict (Ioc s t)).prod collisionLaw) := by
  let := collision_sigma_finite
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  obtain ⟨hm,hD⟩ := h.heats hb
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hD.ne
  have hc : Measurable (smallCollision γ b f) := by
    have hk : Measurable (fun p : ℝ × Collision => ‖p.2.1.2‖) := by fun_prop
    exact Measurable.ite (measurableSet_le hk measurable_const)
      ((natural_measurable hb h.meas).mul ((impact_meas.comp measurable_snd).mul (hk.pow_const (2:ℕ)))) measurable_const
  have hk : ∀ᵐ z ∂collisionLaw, 0 < ‖z.1.2‖ := Measure.quasiMeasurePreserving_fst.ae pair_norm_pos
  refine (weak_change_integrable (h.paired hb hp hfin) hi (ae_of_all _ (paired_nn h))
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg) hc.aestronglyMeasurable ?_).1
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hk,ae_lt_top hm hD.ne] with p h' hd
  exact smallCollision_bound hγ p (h.adm _) h' hd

theorem Loose.direct (h : Loose γ b f s t) (hl : -4 ≤ γ) (hu : γ < 0) (hb : Measurable b) (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ)
    (hfin : angularMoment b 2 < ⊤) {φ : Density} (hφ : IsTest φ) :
    Integrable (directTermB γ b f φ) ((volume.restrict (Ioc s t)).prod collisionLaw) := by
  let := collision_sigma_finite
  obtain ⟨M,hM,hd,hg⟩ := compact_test_bound hφ
  obtain ⟨hm,hD⟩ := h.heats hb
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hD.ne
  have hc : Measurable (directTermB γ b f φ) :=
    (natural_measurable hb h.meas).mul ((Transport.jump_meas hφ).comp measurable_snd)
  refine (weak_change_integrable ((h.paired hb hp hfin).const_mul (M^2)) hi
    (ae_of_all _ fun p => mul_nonneg (sq_nonneg _) (paired_nn h p)) (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    hc.aestronglyMeasurable ?_).1
  filter_upwards [ae_lt_top hm hD.ne] with p hp'
  have hx := incoming_nn (h.adm p.1) p.2
  have hy := outgoing_nn (h.adm p.1) p.2
  have hB : 0 ≤ rateAt (power γ b) p.2 := rate_nonneg _ _ _
  have h₁ := flux_sq_control hB hx hy hp'
  set d := (diss (rateAt (power γ b) p.2) (incoming (f p.1) p.2) (outgoing (f p.1) p.2)).toReal with hd0
  have hdn : 0 ≤ d := ENNReal.toReal_nonneg
  have h₂ := Transport.scaled_jump_bound hφ hM hd hg hl hu b p.2
  have h₃ : Transport.effective b p.2 ≤ impactCost b p.2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Transport.deflection_nn _) (min_le_left _ _) 2) (le_max_left _ _)
  have h₄ : rateAt (power γ b) p.2 * (jump φ p.2)^2 ≤ M^2 * (1+‖p.2.1.2‖^2) * impactCost b p.2 :=
    h₂.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  have h₅ : (naturalFlux (power γ b) f p.1 p.2)^2 ≤ rateAt (power γ b) p.2 * (incoming (f p.1) p.2 + outgoing (f p.1) p.2) * d :=
    le_trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 2)) h₁
  rw [pairedBudget_eq]
  change _ ≤ _ * d
  calc (directTermB γ b f φ p)^2 = (naturalFlux (power γ b) f p.1 p.2)^2 * (jump φ p.2)^2 := by rw [directTermB,mul_pow]
    _ ≤ (rateAt (power γ b) p.2 * (incoming (f p.1) p.2 + outgoing (f p.1) p.2) * d) * (jump φ p.2)^2 :=
        mul_le_mul_of_nonneg_right h₅ (sq_nonneg _)
    _ = (rateAt (power γ b) p.2 * (jump φ p.2)^2) * ((incoming (f p.1) p.2 + outgoing (f p.1) p.2) * d) := by ring
    _ ≤ (M^2 * (1+‖p.2.1.2‖^2) * impactCost b p.2) * ((incoming (f p.1) p.2 + outgoing (f p.1) p.2) * d) :=
        mul_le_mul_of_nonneg_right h₄ (mul_nonneg (add_nonneg hx hy) hdn)
    _ = _ := by ring

/-- Mass, momentum and energy at two times agree. -/
theorem Loose.moments (h : Loose γ b f s t) (hlo : -4 ≤ γ) (hhi : γ < 0) (hb : Measurable b) (hp : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b θ)
    (hfin : angularMoment b 2 < ⊤) (heq : ∀ φ, IsTest φ → (∫ v, φ v * (f t v - f s v)) = ∫ τ in Ioc s t, pairingB γ b φ (f τ)) :
    SameMoments (f t) (f s) := by
  refine recover_moments (h.adm t) (h.adm s) ?_
  let := collision_sigma_finite
  let μ := volume.restrict (Ioc s t)
  let ν := μ.prod collisionLaw
  intro g φ M ht
  have htest := ht.2.2.2.1
  have hM := ht.2.2.2.2.2.2.1
  have hl := ht.2.2.2.2.2.2.2
  have hgood : ∀ᵐ p ∂ν, Admissible (f p.1) := ae_of_all _ fun p => h.adm _
  have hi := h.budget hb hp hfin
  have hj := h.small hlo hb hp hfin
  let D n := directTermB γ b f (φ n)
  let S n := smallTermB γ b f (φ n)
  let A n := (largeSet 0).indicator (axialTerm γ b f (φ n))
  have hd n : Integrable (D n) ν := h.direct hlo hhi hb hp hfin (htest n)
  have hs' n : Integrable (S n) ν := (hd n).indicator (measurable_largeSet _).compl
  have ha n : Measurable (A n) := axialTerm_measurable hb h.meas _ (htest n)
  have hbound n : ∀ᵐ p ∂ν, ‖A n p‖ ≤ 3*M * collisionBudget b f p :=
    hgood.mono fun p h' => largeTerm_axial_bound hhi.le b f p h' (htest n) hM (hl n)
  have hi' := hi.const_mul (3*M)
  have hint n : Integrable (A n) ν := hi'.mono' (ha n).aestronglyMeasurable (hbound n)
  have h₁ : Tendsto (fun n => ∫ p, S n p ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero (μ := ν) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence _ (fun n => (hs' n).aestronglyMeasurable)
      (hj.norm.const_mul M) (fun n => ae_of_all _ (smallTermB_bound (htest n) hM (hl n) γ b f)) ?_
    filter_upwards with p
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [jump_moment_limit ht p.2] with n hn
    simp [S,smallTermB,indicator,directTermB,hn]
  have h₂ : Tendsto (fun n => ∫ p, A n p ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero (μ := ν) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence _ (fun n => (ha n).aestronglyMeasurable) hi' hbound ?_
    filter_upwards with p
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [jump_moment_limit ht p.2,jump_moment_limit ht (axialFlip p.2)] with n hn hm
    have he : axialJump (φ n) p.2 = 0 := (congrArg₂ (· + ·) hn hm).trans (add_zero _)
    simp [A,indicator,axialTerm,he]
  have hsum := (h₂.add h₁).div_const 4
  simp only [add_zero,zero_div] at hsum
  refine hsum.congr' (Eventually.of_forall fun n => ?_)
  have hcut := (hd n).indicator (measurable_largeSet 0)
  have hex : (∫ p, (largeSet 0).indicator (D n) p ∂ν) = ∫ p, A n p ∂ν := by
    refine tendsto_nhds_unique ((integral_largeSet_limit hcut).congr' ?_) (integral_largeSet_limit (hint n))
    exact Eventually.of_forall fun m => truncated_exchange hhi.le hb h.meas hgood hi (htest n) hM (hl n) (reciprocalWidth_pos m)
  have e : (∫ v, φ n v * (f t v - f s v)) = (∫ p, D n p ∂ν) / 4 := by
    rw [heq _ (htest n),integral_prod _ (hd n),← integral_div]
    rfl
  have hel (p) : (largeSet 0).indicator (D n) p + S n p = D n p := by
    by_cases hh : p ∈ largeSet 0 <;> simp [S,D,smallTermB,indicator,hh]
  dsimp only
  rw [e,← hex,← integral_add hcut (hs' n)]
  simp_rw [hel]

end Kinetic.Printed
end
