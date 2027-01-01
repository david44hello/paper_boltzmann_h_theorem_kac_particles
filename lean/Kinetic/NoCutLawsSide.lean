module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutLawsFed

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Kac Kinetic.Weak
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut

variable {m : ℕ} {γ κ q β : ℝ} {b : ℝ → ℝ} {f : Density} {φ : Fin m → Density} {ψ : (Fin m → ℝ) → ℝ}

theorem laws_gauge_meas (p : ℝ) : Measurable (gauge p) :=
  Measurable.lintegral_kernel (κ := selfKernel) (f := fun v : Vel => ENNReal.ofReal (‖v‖^p)) (by fun_prop)

/-- The pairs of the velocities of a cloud with a density. -/
theorem binary_lintegral {μ : Cloud} (h : (μ : Measure Vel) ≪ volume) {F : Pair → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p * ENNReal.ofReal (binaryDensity (dens μ) p)) =
      ∫⁻ x, F (duo x.1 x.2) ∂(μ : Measure Vel).prod (μ : Measure Vel) := by
  have hm := (dens_one μ).ennreal_ofReal
  have hm2 : Measurable (fun z : Vel × Vel => ENNReal.ofReal (dens μ z.1) * ENNReal.ofReal (dens μ z.2)) :=
    (hm.comp measurable_fst).mul (hm.comp measurable_snd)
  have hG : Measurable (fun x : Vel × Vel => F (duo x.1 x.2)) := hF.comp duo_meas
  conv_rhs => rw [dens_spec h]
  rw [densityLaw,prod_withDensity hm hm,lintegral_withDensity_eq_lintegral_mul _ hm2 hG]
  have hc : Measurable (fun z : Vel × Vel => F (velocityEquiv.symm z) * ENNReal.ofReal (dens μ z.1 * dens μ z.2)) :=
    (hF.comp velocityEquiv.symm.measurable).mul
      ((((dens_one μ).comp measurable_fst).mul ((dens_one μ).comp measurable_snd)).ennreal_ofReal)
  have h₁ := coordinate_volume.lintegral_comp hc
  refine Eq.trans ?_ (h₁.trans (lintegral_congr fun z => ?_))
  · refine lintegral_congr fun z => ?_
    simp only [MeasurableEquiv.symm_apply_apply]
    rfl
  · simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (dens_nn μ _),mul_comm]
    rfl

/-- The critical moment of the pairs of a cloud. -/
theorem pair_gauge {μ : Cloud} (h : (μ : Measure Vel) ≪ volume) {p : ℝ} (hp : 0 ≤ p) :
    (∫⁻ x : Pair, ENNReal.ofReal (‖x.2‖^p) * ENNReal.ofReal (binaryDensity (dens μ) x)) ≤
      ENNReal.ofReal (2*2^p) * gauge p μ := by
  have hm : Measurable (fun x : Pair => ENNReal.ofReal (‖x.2‖^p)) := by fun_prop
  have hv : Measurable (fun v : Vel => ENNReal.ofReal (‖v‖^p)) := by fun_prop
  rw [binary_lintegral h hm]
  have h2 : (0:ℝ) ≤ 2^p := by positivity
  have e₁ : (∫⁻ x : Vel × Vel, ENNReal.ofReal (‖x.1‖^p) ∂(μ : Measure Vel).prod (μ : Measure Vel)) = gauge p μ := by
    have := lintegral_prod (μ := (μ : Measure Vel)) (ν := (μ : Measure Vel)) (fun x : Vel × Vel => ENNReal.ofReal (‖x.1‖^p))
      (hv.comp measurable_fst).aemeasurable
    rw [this]
    simp [gauge]
  have e₂ : (∫⁻ x : Vel × Vel, ENNReal.ofReal (‖x.2‖^p) ∂(μ : Measure Vel).prod (μ : Measure Vel)) = gauge p μ := by
    have := lintegral_prod (μ := (μ : Measure Vel)) (ν := (μ : Measure Vel)) (fun x : Vel × Vel => ENNReal.ofReal (‖x.2‖^p))
      (hv.comp measurable_snd).aemeasurable
    rw [this]
    simp [gauge]
  have hl : Measurable (fun x : Vel × Vel => ENNReal.ofReal (2^p) * ENNReal.ofReal (‖x.1‖^p)) :=
    (hv.comp measurable_fst).const_mul _
  calc (∫⁻ x : Vel × Vel, ENNReal.ofReal (‖(duo x.1 x.2).2‖^p) ∂(μ : Measure Vel).prod (μ : Measure Vel))
      ≤ ∫⁻ x : Vel × Vel, (ENNReal.ofReal (2^p) * ENNReal.ofReal (‖x.1‖^p) +
          ENNReal.ofReal (2^p) * ENNReal.ofReal (‖x.2‖^p)) ∂(μ : Measure Vel).prod (μ : Measure Vel) := by
        refine lintegral_mono fun x => ?_
        dsimp only
        rw [← mul_add,← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul h2]
        exact ENNReal.ofReal_le_ofReal (sum_power hp _ _)
    _ = ENNReal.ofReal (2^p) * gauge p μ + ENNReal.ofReal (2^p) * gauge p μ := by
        rw [lintegral_add_left hl,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,e₁,e₂]
    _ = _ := by
        rw [← two_mul,← mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        norm_num

/-- The weight of all collisions of a cloud, by exchange of the velocities before and after. -/
theorem cloud_weight (hm : Menu γ b κ q β) (hb : Measurable b) (hγ : 0 ≤ γ) (hf : IsTest f) : ∃ K, 0 ≤ K ∧
    ∀ μ : Cloud, (μ : Measure Vel) ≪ volume → warmth μ < ⊤ →
      (∫⁻ z, ENNReal.ofReal ((univ : Set Collision).indicator (fun _ => 1) z *
        (Transport.scaledJump γ b f z * (incoming (dens μ) z + outgoing (dens μ) z))) ∂collisionLaw) ≤
      ENNReal.ofReal K * gauge (γ+κ) μ := by
  haveI := sphere_prob
  obtain ⟨K,hK,h⟩ := burden_le (φ := fun _ : Fin 1 => f) hb hγ (fun _ => hf) hm.k0 hm.k2 hm.fin
  have hp : 0 ≤ γ+κ := add_nonneg hγ hm.k0
  refine ⟨2*(K*(2*2^(γ+κ))),by positivity,fun μ hμ hw => ?_⟩
  have ha := (dens_state hμ hw).1
  have hJ0 (z) : 0 ≤ Transport.scaledJump γ b f z := Transport.scaled_nn _ _ _ _
  let F (z : Collision) : ℝ≥0∞ := ENNReal.ofReal (Transport.scaledJump γ b f z * incoming (dens μ) z)
  have hFm : Measurable F := ((Transport.scaled_meas hb hf γ).mul (incoming_meas ha.1)).ennreal_ofReal
  have hsplit : (∫⁻ z, ENNReal.ofReal ((univ : Set Collision).indicator (fun _ => 1) z *
      (Transport.scaledJump γ b f z * (incoming (dens μ) z + outgoing (dens μ) z))) ∂collisionLaw) =
      2 * ∫⁻ z, F z ∂collisionLaw := by
    have he (z) : ENNReal.ofReal ((univ : Set Collision).indicator (fun _ => 1) z *
        (Transport.scaledJump γ b f z * (incoming (dens μ) z + outgoing (dens μ) z))) = F z + F (reverseCollision z) := by
      have h₁ : F (reverseCollision z) = ENNReal.ofReal (Transport.scaledJump γ b f z * outgoing (dens μ) z) := by
        simp only [F,Transport.scaled_reverse]
        rfl
      rw [h₁,← ENNReal.ofReal_add (mul_nonneg (hJ0 z) (incoming_nn ha z)) (mul_nonneg (hJ0 z) (outgoing_nn ha z)),
        indicator_univ,one_mul,mul_add]
    simp_rw [he]
    rw [lintegral_add_left hFm,reverse_lintegral (F := F) hFm,two_mul]
  have hslice : (∫⁻ z, F z ∂collisionLaw) ≤ ∫⁻ p : Pair, ENNReal.ofReal (K * ‖p.2‖^(γ+κ)) * ENNReal.ofReal (binaryDensity (dens μ) p) := by
    rw [collisionLaw,lintegral_prod _ hFm.aemeasurable]
    refine lintegral_mono fun p => ?_
    have h₁ := h univ p
    have h₂ : (∫⁻ σ, F (p,σ) ∂sphereLaw) = burden γ b (fun _ : Fin 1 => f) univ p * ENNReal.ofReal (binaryDensity (dens μ) p) := by
      unfold burden
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun σ => ?_
      simp only [indicator_univ,one_mul,Finset.univ_unique,Finset.sum_const,Finset.card_singleton,one_smul]
      exact ENNReal.ofReal_mul (hJ0 _)
    dsimp only
    rw [h₂]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left hslice (by norm_num)).trans ?_
  have e₁ : (∫⁻ p : Pair, ENNReal.ofReal (K * ‖p.2‖^(γ+κ)) * ENNReal.ofReal (binaryDensity (dens μ) p)) =
      ENNReal.ofReal K * ∫⁻ p : Pair, ENNReal.ofReal (‖p.2‖^(γ+κ)) * ENNReal.ofReal (binaryDensity (dens μ) p) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun p => ?_
    rw [ENNReal.ofReal_mul hK,mul_assoc]
  rw [e₁]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pair_gauge hμ hp) (by positivity)) (by norm_num)).trans
    (le_of_eq ?_)
  have e₂ : ENNReal.ofReal (2*(K*(2*2^(γ+κ)))) = 2 * (ENNReal.ofReal K * ENNReal.ofReal (2*2^(γ+κ))) := by
    rw [ENNReal.ofReal_mul (p := 2) (by norm_num),ENNReal.ofReal_mul (p := K) hK,ENNReal.ofReal_ofNat]
  rw [e₂]
  ring

/-- The right sides for a cloud with a finite production and a finite critical moment. -/
theorem side_one (hm : Menu γ b κ q β) (hb : Measurable b) (hγ : 0 ≤ γ) (hf : IsTest f) :
    ∃ A, 0 ≤ A ∧ ∀ μ : Cloud, (μ : Measure Vel) ≪ volume → warmth μ < ⊤ → gauge (γ+κ) μ < ⊤ →
      productionB (power γ b) (dens μ) < ⊤ →
      |pairingB γ b f (dens μ)| ≤ A * ((gauge (γ+κ) μ).toReal + (productionB (power γ b) (dens μ)).toReal) ∧
      (∀ M, |slow γ b M f μ| ≤ A * ((gauge (γ+κ) μ).toReal + (productionB (power γ b) (dens μ)).toReal)) ∧
      Tendsto (fun M => slow γ b M f μ) atTop (𝓝 (pairingB γ b f (dens μ))) := by
  obtain ⟨K,hK,h⟩ := cloud_weight hm hb hγ hf
  refine ⟨Real.sqrt K,Real.sqrt_nonneg _,fun μ hμ hwarm hG hD => ?_⟩
  obtain ⟨ha,_,_⟩ := dens_state hμ hwarm
  let G := (gauge (γ+κ) μ).toReal
  let D := (productionB (power γ b) (dens μ)).toReal
  have hG0 : 0 ≤ G := ENNReal.toReal_nonneg
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hW := h μ hμ hwarm
  have hW' : ENNReal.ofReal K * gauge (γ+κ) μ = ENNReal.ofReal (K*G) := by
    rw [ENNReal.ofReal_mul hK,ENNReal.ofReal_toReal hG.ne]
  rw [hW'] at hW
  obtain ⟨hi,hle⟩ := flux_bound hb hf MeasurableSet.univ ha hD (by positivity) hW
  simp only [indicator_univ,one_mul] at hi hle
  let R := Real.sqrt K * (G+D)
  have hR : 0 ≤ R := by positivity
  have hle' : (∫ z, |fluxDensity γ b f (dens μ) z| ∂collisionLaw) ≤ 2*R := by
    refine hle.trans ?_
    rw [Real.sqrt_mul hK]
    have h₁ : Real.sqrt G * Real.sqrt D ≤ G + D := by
      have a₁ := Real.sq_sqrt hG0
      have a₂ := Real.sq_sqrt hD0
      nlinarith [sq_nonneg (Real.sqrt G - Real.sqrt D),Real.sqrt_nonneg G,Real.sqrt_nonneg D]
    calc 2 * (Real.sqrt K * Real.sqrt G) * Real.sqrt D = 2*(Real.sqrt K * (Real.sqrt G * Real.sqrt D)) := by ring
      _ ≤ 2*(Real.sqrt K * (G+D)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _)) (by norm_num)
  refine ⟨?_,fun M => ?_,?_⟩
  · rw [pairingB,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),div_le_iff₀ (by norm_num)]
    refine (abs_integral_le_integral_abs.trans hle').trans ?_
    change 2*R ≤ R*4
    linarith
  · rw [slow_flux γ hb hf M hμ hwarm,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),div_le_iff₀ (by norm_num)]
    have h₁ : |∫ z, (lull γ b M).indicator (fun _ => 1) z * fluxDensity γ b f (dens μ) z ∂collisionLaw| ≤
        ∫ z, |fluxDensity γ b f (dens μ) z| ∂collisionLaw := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hi.abs (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Weak.ind_bound _ _)
    refine (h₁.trans hle').trans ?_
    change 2*R ≤ R*4
    linarith
  · have he : (fun M => slow γ b M f μ) = fun M => (∫ z, (lull γ b M).indicator (fun _ => 1) z *
        fluxDensity γ b f (dens μ) z ∂collisionLaw)/4 := funext fun M => slow_flux γ hb hf M hμ hwarm
    rw [he,pairingB]
    refine Tendsto.div_const ?_ 4
    refine tendsto_integral_of_dominated_convergence (fun z => |fluxDensity γ b f (dens μ) z|)
      (fun M => ((measurable_const.indicator (lull_meas hb M)).mul
        (fluxDensity_meas hb hf ha.1)).aestronglyMeasurable) hi.abs
      (fun M => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Weak.ind_bound _ _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [calm_eventually γ b z] with M hM
      rw [indicator_of_mem hM,one_mul]

/-- One bound for the right sides of a function of finitely many averages. -/
theorem side_all (hm : Menu γ b κ q β) (hb : Measurable b) (hγ : 0 ≤ γ) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) :
    ∃ A, 0 ≤ A ∧ ∀ μ : Cloud, (μ : Measure Vel) ≪ volume → warmth μ < ⊤ → gauge (γ+κ) μ < ⊤ →
      productionB (power γ b) (dens μ) < ⊤ →
      (∀ M, |fderiv ℝ ψ (means φ μ) (fun i => slow γ b M (φ i) μ)| ≤
        A * ((gauge (γ+κ) μ).toReal + (productionB (power γ b) (dens μ)).toReal)) ∧
      |fderiv ℝ ψ (means φ μ) (fun i => pairingB γ b (φ i) (dens μ))| ≤
        A * ((gauge (γ+κ) μ).toReal + (productionB (power γ b) (dens μ)).toReal) ∧
      Tendsto (fun M => fderiv ℝ ψ (means φ μ) (fun i => slow γ b M (φ i) μ)) atTop
        (𝓝 (fderiv ℝ ψ (means φ μ) (fun i => pairingB γ b (φ i) (dens μ)))) := by
  obtain ⟨N,hN,hfb⟩ := tests_bound hφ
  obtain ⟨D,hD,hder,_⟩ := coarse_step hψ N
  choose A hA h using fun i => side_one hm hb hγ (hφ i)
  have hsum : 0 ≤ ∑ i, A i := Finset.sum_nonneg fun i _ => hA i
  refine ⟨D * ∑ i, A i,by positivity,fun μ hμ hE hG hp => ?_⟩
  let d := (gauge (γ+κ) μ).toReal + (productionB (power γ b) (dens μ)).toReal
  have hd : 0 ≤ d := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have key (v : Fin m → ℝ) (hv : ∀ i, |v i| ≤ A i * d) : |fderiv ℝ ψ (means φ μ) v| ≤ (D * ∑ i, A i) * d := by
    have h₁ : ‖v‖ ≤ (∑ i, A i) * d := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      exact (hv i).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := A) (fun i _ => hA i) (Finset.mem_univ i)) hd)
    calc |fderiv ℝ ψ (means φ μ) v| ≤ ‖fderiv ℝ ψ (means φ μ)‖ * ‖v‖ := (fderiv ℝ ψ (means φ μ)).le_opNorm v
      _ ≤ D * ((∑ i, A i) * d) := mul_le_mul (hder _ (means_ball hN hfb μ)) h₁ (norm_nonneg _) hD
      _ = _ := by ring
  refine ⟨fun M => key _ fun i => (h i μ hμ hE hG hp).2.1 M,key _ fun i => (h i μ hμ hE hG hp).1,?_⟩
  exact ((fderiv ℝ ψ (means φ μ)).continuous.tendsto _).comp
    (tendsto_pi_nhds.mpr fun i => (h i μ hμ hE hG hp).2.2)

end Kinetic.NoCut
end
