module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutCurveFlux

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut
open Weak Kac Kac.Hard

variable {γ κ A M : ℝ} {b : ℝ → ℝ} {u φ : Density}

/-- The angular part with a cut-off. -/
def lid (b : ℝ → ℝ) (n : ℕ) (θ : ℝ) : ℝ := min (max 0 (b θ)) n

theorem lid_nn (b : ℝ → ℝ) (n : ℕ) (θ : ℝ) : 0 ≤ lid b n θ := le_min (le_max_left _ _) (Nat.cast_nonneg n)

theorem lid_cap (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hb : Measurable b) (n : ℕ) : Cap γ (lid b n) n :=
  ⟨h0,h1,(measurable_const.max hb).min measurable_const,Nat.cast_nonneg n,fun θ _ => by
    rw [max_eq_right (lid_nn b n θ)]
    exact min_le_right _ _⟩

theorem lid_rate (γ : ℝ) (b : ℝ → ℝ) (n : ℕ) (z : Collision) :
    rateAt (power γ (lid b n)) z = ‖z.1.2‖ ^ γ * lid b n (impact z) := by
  rw [curve_rate_eq,max_eq_right (lid_nn b n _)]

theorem lid_le (γ : ℝ) (b : ℝ → ℝ) (n : ℕ) (z : Collision) :
    rateAt (power γ (lid b n)) z ≤ rateAt (power γ b) z := by
  rw [lid_rate,curve_rate_eq]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)

theorem lid_limit (γ : ℝ) (b : ℝ → ℝ) (z : Collision) :
    ∀ᶠ n in atTop, rateAt (power γ (lid b n)) z = rateAt (power γ b) z := by
  obtain ⟨N,hN⟩ := exists_nat_ge (max 0 (b (impact z)))
  filter_upwards [eventually_ge_atTop N] with n hn
  have : (N:ℝ) ≤ n := by exact_mod_cast hn
  rw [lid_rate,curve_rate_eq,lid,min_eq_left (hN.trans this)]

/-- The right side is controlled by the collisions before the exchange, in which two symmetric directions are taken together. -/
theorem pairing_axial (hb : Angular b) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hu : Admissible u) (hφ : IsTest φ) (hA : 0 ≤ A)
    (hj : ∀ z, |jump φ z| ≤ gap A z)
    (hL : (∫⁻ z, ENNReal.ofReal |rateAt (power γ b) z * (incoming u z - outgoing u z) * gap A z| ∂collisionLaw) < ⊤) :
    ENNReal.ofReal |pairingB γ b φ u| ≤
      ∫⁻ z, ENNReal.ofReal (rateAt (power γ b) z * incoming u z * |axialJump φ z|) ∂collisionLaw := by
  obtain ⟨C,hC⟩ := test_bound hφ
  have hφm := test_measurable hφ
  have hg : Measurable fun z => rateAt (power γ b) z * (incoming u z - outgoing u z) * gap A z :=
    ((rate_meas hb.1).mul ((incoming_meas hu.1).sub (outgoing_meas hu.1))).mul (gap_meas A)
  have hi : Integrable (fun z => |rateAt (power γ b) z * (incoming u z - outgoing u z) * gap A z|) collisionLaw := by
    refine Integrable.abs ⟨hg.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact hL
  have hr (n : ℕ) (z : Collision) : 0 ≤ rateAt (power γ (lid b n)) z := rate_nonneg _ _ _
  have hlim : Tendsto (fun n => pairingB γ (lid b n) φ u) atTop (𝓝 (pairingB γ b φ u)) := by
    refine Tendsto.div_const (tendsto_integral_of_dominated_convergence _ (fun n => ?_) hi
      (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)) 4
    · exact (((rate_meas (lid_cap h0 h1 hb.1 n).meas).mul ((incoming_meas hu.1).sub (outgoing_meas hu.1))).mul
        (jump_measurable hφm)).aestronglyMeasurable
    · simp only [fluxDensity,Real.norm_eq_abs]
      rw [abs_mul,abs_mul,abs_mul _ (gap A z),abs_mul,abs_of_nonneg (gap_nn hA z),abs_of_nonneg (hr n z),
        abs_of_nonneg (rate_nonneg γ b z)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (lid_le γ b n z) (abs_nonneg _)) (hj z) (abs_nonneg _)
        (mul_nonneg (rate_nonneg γ b z) (abs_nonneg _))
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [lid_limit γ b z] with n hn
      simp only [fluxDensity,hn]
  refine le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp hlim.abs) fun n => ?_
  have hcap := lid_cap h0 h1 hb.1 n
  obtain ⟨h₁,_,h₃⟩ := pairing_half hcap hu hφm hC
  have hflip (z : Collision) : forth γ (lid b n) u (axialFlip z) = forth γ (lid b n) u z := by
    have ha : impact (axialFlip z) = impact z := axialTurn_angle _ _
    have hin : incoming u (axialFlip z) = incoming u z := rfl
    simp only [forth,lid_rate,ha,hin]
    rfl
  have h₄ : Integrable (fun z => forth γ (lid b n) u z * jump φ (axialFlip z)) collisionLaw :=
    (axialFlip_preserving.integrable_comp_of_integrable h₁).congr (ae_of_all _ fun z => by
      simp only [Function.comp_apply,hflip])
  have h₅ : (∫ z, forth γ (lid b n) u z * jump φ (axialFlip z) ∂collisionLaw) = ∫ z, forth γ (lid b n) u z * jump φ z ∂collisionLaw := by
    have := integral_map axialFlip_preserving.measurable.aemeasurable (f := fun z => forth γ (lid b n) u z * jump φ z) (μ := collisionLaw)
      (by rw [axialFlip_preserving.map_eq]; exact h₁.aestronglyMeasurable)
    rw [axialFlip_preserving.map_eq] at this
    simp only [hflip] at this
    exact this.symm
  have h₆ : Integrable (fun z => forth γ (lid b n) u z * axialJump φ z) collisionLaw :=
    (h₁.add h₄).congr (ae_of_all _ fun z => by
      simp only [Pi.add_apply]
      rw [← mul_add]
      rfl)
  have h₇ : (∫ z, forth γ (lid b n) u z * axialJump φ z ∂collisionLaw) = 2 * ∫ z, forth γ (lid b n) u z * jump φ z ∂collisionLaw := by
    rw [two_mul]
    nth_rewrite 2 [← h₅]
    rw [← integral_add h₁ h₄]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change _ * (jump φ z + jump φ (axialFlip z)) = _
    ring
  have h₈ : |pairingB γ (lid b n) φ u| ≤ ∫ z, |forth γ (lid b n) u z * axialJump φ z| ∂collisionLaw := by
    have a₁ : pairingB γ (lid b n) φ u = (∫ z, forth γ (lid b n) u z * axialJump φ z ∂collisionLaw) / 4 := by
      rw [h₃,h₇]
      ring
    rw [a₁,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have := abs_integral_le_integral_abs (f := fun z => forth γ (lid b n) u z * axialJump φ z) (μ := collisionLaw)
    have a₂ := abs_nonneg (∫ z, forth γ (lid b n) u z * axialJump φ z ∂collisionLaw)
    linarith
  refine (ENNReal.ofReal_le_ofReal h₈).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal h₆.abs (ae_of_all _ fun _ => abs_nonneg _)]
  refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
  rw [abs_mul,abs_of_nonneg (forth_nn hu z)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (lid_le γ b n z) (incoming_nn hu z)) (abs_nonneg _)

/-- The constant of the bound by the moment. -/
def axialBound (γ : ℝ) (b : ℝ → ℝ) (M : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (3*M) * (angularMoment b 2 * (ENNReal.ofReal (2 ^ (γ+2)) * 2))

theorem axialBound_fin (h : angularMoment b 2 < ⊤) (M : ℝ) : axialBound γ b M < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top h (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)))

theorem axial_point {ψ : Density} (hψ : IsTest ψ) (hM : 0 ≤ M) (hg : GradientBound ψ M) (hu : Admissible u) (z : Collision) :
    ENNReal.ofReal (rateAt (power γ b) z * incoming u z * |axialJump ψ z|) ≤
      ENNReal.ofReal (3*M) * ENNReal.ofReal (rateAt (power γ b) z * (impact z * ‖z.1.2‖) ^ (2:ℝ) * incoming u z) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₁ := axialJump_bound hψ hM hg z
  have h₂ : 0 ≤ rateAt (power γ b) z * incoming u z := mul_nonneg (rate_nonneg _ _ _) (incoming_nn hu z)
  refine (mul_le_mul_of_nonneg_left h₁ h₂).trans (le_of_eq ?_)
  rw [Real.rpow_two]
  ring

theorem axial_meas (hb : Measurable b) (hφ : Measurable φ) (hu : Measurable u) :
    Measurable fun z => ENNReal.ofReal (rateAt (power γ b) z * incoming u z * |axialJump φ z|) := by
  have hj := jump_measurable hφ
  have ha : Measurable (axialJump φ) := hj.add (hj.comp axialFlip_preserving.measurable)
  exact (((rate_meas hb).mul (incoming_meas hu)).mul ha.abs).ennreal_ofReal

theorem axial_mom (hb : Angular b) (h0 : 0 ≤ γ) {ψ : Density} (hψ : IsTest ψ) (hM : 0 ≤ M) (hg : GradientBound ψ M)
    (hu : Admissible u) (h1 : mass u = 1) :
    (∫⁻ z, ENNReal.ofReal (rateAt (power γ b) z * incoming u z * |axialJump ψ z|) ∂collisionLaw) ≤
      axialBound γ b M * mom (γ+2) u := by
  refine (lintegral_mono (axial_point hψ hM hg hu)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (weight_mom hb.1 hb.2.1 (by linarith) hu h1) _).trans (le_of_eq ?_)
  unfold axialBound
  ring

/-- For the test functions of a conserved quantity the right side tends to zero. -/
theorem axial_vanish (hb : Angular b) (h2 : angularMoment b 2 < ⊤) (h0 : 0 ≤ γ) {p : Density} {ψ : ℕ → Density}
    (ht : MomentTests p ψ M) (hu : Admissible u) (h1 : mass u = 1) (hm : mom (γ+2) u < ⊤) :
    Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (rateAt (power γ b) z * incoming u z * |axialJump (ψ n) z|) ∂collisionLaw)
      atTop (𝓝 0) := by
  have hM := ht.2.2.2.2.2.2.1
  have hφ := ht.2.2.2.1
  have hg := ht.2.2.2.2.2.2.2
  have h := tendsto_lintegral_of_dominated_convergence (μ := collisionLaw)
    (F := fun n z => ENNReal.ofReal (rateAt (power γ b) z * incoming u z * |axialJump (ψ n) z|)) (f := fun _ => 0)
    (fun z => ENNReal.ofReal (3*M) * ENNReal.ofReal (rateAt (power γ b) z * (impact z * ‖z.1.2‖) ^ (2:ℝ) * incoming u z))
    (fun n => axial_meas hb.1 (test_measurable (hφ n)) hu.1)
    (fun n => ae_of_all _ (axial_point (hφ n) hM (hg n) hu)) ?_ (ae_of_all _ fun z => ?_)
  · simpa using h
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((weight_mom hb.1 hb.2.1 (by linarith) hu h1).trans_lt ?_)).ne
    exact ENNReal.mul_lt_top h2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by norm_num) hm))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [jump_moment_limit ht z,jump_moment_limit ht (axialFlip z)] with n a₁ a₂
    have : axialJump (ψ n) z = 0 := by
      change jump (ψ n) z + jump (ψ n) (axialFlip z) = 0
      rw [a₁,a₂,add_zero]
    simp [this]

/-! ### Along a path -/

/-- The states of a path at almost all times. -/
def Sound (γ κ : ℝ) (b : ℝ → ℝ) (f : Path) (s t : ℝ) : Prop :=
  ∀ᵐ τ ∂volume.restrict (Ioc s t), Admissible (f τ) ∧ mass (f τ) = 1 ∧
    productionB (power γ b) (f τ) < ⊤ ∧ mom (γ+κ) (f τ) < ⊤

variable {f : Path} {s t : ℝ}

theorem curve_mom_meas (hf : Measurable (Function.uncurry f)) (p : ℝ) : Measurable fun τ => mom p (f τ) := by
  have h : Measurable fun q : ℝ × Vel => ENNReal.ofReal (‖q.2‖ ^ p) * ENNReal.ofReal (f q.1 q.2) :=
    (by fun_prop : Measurable fun q : ℝ × Vel => ENNReal.ofReal (‖q.2‖ ^ p)).mul hf.ennreal_ofReal
  exact h.lintegral_prod_right'

/-- A test function has the majorant for its change in a collision. -/
theorem curve_test_gap (hφ : IsTest φ) : ∃ A, 0 ≤ A ∧ ∀ z, |jump φ z| ≤ gap A z := by
  obtain ⟨B,hB⟩ := _root_.Kinetic.Mild.of_test hφ
  obtain ⟨C,hC⟩ := test_bound hφ
  exact ⟨max B (4*C),hB.nn.trans (le_max_left _ _),jump_gap hB hC⟩

/-- The flux of a tested solution is integrable in the time and the collisions. -/
theorem curve_flux_joint (hb : Angular b) (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hκ : angularMoment b κ < ⊤) (hγ : 0 ≤ γ)
    (hf : Measurable (Function.uncurry f)) (hs : Sound γ κ b f s t)
    (hfin : (∫⁻ τ in Ioc s t, (productionB (power γ b) (f τ) + mom (γ+κ) (f τ))) < ⊤) (hφ : IsTest φ) :
    Integrable (fun p : ℝ × Collision => fluxDensity γ b φ (f p.1) p.2) ((volume.restrict (Ioc s t)).prod collisionLaw) ∧
      IntegrableOn (fun τ => pairingB γ b φ (f τ)) (Ioc s t) := by
  let := collision_sigma_finite
  obtain ⟨A,hA,hj⟩ := curve_test_gap hφ
  obtain ⟨L,_,hL,hall⟩ := curve_brisk hb h0 h2 hκ hγ A
  obtain ⟨hr,hx,hy⟩ := joint_inputs (γ := γ) hb.1 hf
  have hm : Measurable (fun p : ℝ × Collision => fluxDensity γ b φ (f p.1) p.2) :=
    (hr.mul (hx.sub hy)).mul ((Transport.jump_meas hφ).comp measurable_snd)
  have hi : Integrable (fun p : ℝ × Collision => fluxDensity γ b φ (f p.1) p.2)
      ((volume.restrict (Ioc s t)).prod collisionLaw) := by
    refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm,lintegral_prod _ hm.norm.ennreal_ofReal.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun τ => L * (productionB (power γ b) (f τ) + mom (γ+κ) (f τ))) ?_) ?_
    · filter_upwards [hs] with τ h
      exact (curve_flux_int hb.1 (R := L * (productionB (power γ b) (f τ) + mom (γ+κ) (f τ)))
        (ENNReal.mul_lt_top hL (ENNReal.add_lt_top.mpr ⟨h.2.2.1,h.2.2.2⟩)) h.1 (hall _ h.1 h.2.1) hA (test_measurable hφ) hj).2.2
    · rw [lintegral_const_mul' _ _ hL.ne]
      exact ENNReal.mul_lt_top hL hfin
  exact ⟨hi,hi.integral_prod_left.div_const 4⟩

/-- Along a path the right side for the test functions of a conserved quantity tends to zero. -/
theorem pairing_vanish (hb : Angular b) (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hκ : angularMoment b κ < ⊤) (hm2 : angularMoment b 2 < ⊤)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hf : Measurable (Function.uncurry f)) (hs : Sound γ κ b f s t)
    (hfin : (∫⁻ τ in Ioc s t, mom (γ+2) (f τ)) < ⊤) {p : Density} {ψ : ℕ → Density} (ht : MomentTests p ψ M) :
    Tendsto (fun n => ∫ τ in Ioc s t, pairingB γ b (ψ n) (f τ)) atTop (𝓝 0) := by
  let := collision_sigma_finite
  have hM := ht.2.2.2.2.2.2.1
  have hφ := ht.2.2.2.1
  have hg := ht.2.2.2.2.2.2.2
  let F (n : ℕ) (τ : ℝ) := ∫⁻ z, ENNReal.ofReal (rateAt (power γ b) z * incoming (f τ) z * |axialJump (ψ n) z|) ∂collisionLaw
  obtain ⟨hr,hx,hy⟩ := joint_inputs (γ := γ) hb.1 hf
  have hFm (n : ℕ) : Measurable (F n) := by
    have hj := jump_measurable (test_measurable (hφ n))
    have ha : Measurable (axialJump (ψ n)) := hj.add (hj.comp axialFlip_preserving.measurable)
    exact ((hr.mul hx).mul (ha.comp measurable_snd).abs).ennreal_ofReal.lintegral_prod_right'
  have hmf : ∀ᵐ τ ∂volume.restrict (Ioc s t), mom (γ+2) (f τ) < ⊤ := ae_lt_top (curve_mom_meas hf _) hfin.ne
  have hF : Tendsto (fun n => ∫⁻ τ in Ioc s t, F n τ) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (Ioc s t)) (F := F) (f := fun _ => 0)
      (fun τ => axialBound γ b M * mom (γ+2) (f τ)) hFm
      (fun n => hs.mono fun τ h => axial_mom hb hγ (hφ n) hM (hg n) h.1 h.2.1) ?_ ?_
    · simpa using h
    · rw [lintegral_const_mul' _ _ (axialBound_fin hm2 M).ne]
      exact (ENNReal.mul_lt_top (axialBound_fin hm2 M) hfin).ne
    · filter_upwards [hs,hmf] with τ h h'
      exact axial_vanish hb hm2 hγ ht h.1 h.2.1 h'
  have hle (n : ℕ) : ENNReal.ofReal |∫ τ in Ioc s t, pairingB γ b (ψ n) (f τ)| ≤ ∫⁻ τ in Ioc s t, F n τ := by
    obtain ⟨A,hA,hj⟩ := curve_test_gap (hφ n)
    obtain ⟨L,_,hL,hall⟩ := curve_brisk hb h0 h2 hκ hγ A
    refine le_trans ?_ (lintegral_mono_ae (hs.mono fun τ h => pairing_axial hb hγ hγ1 h.1 (hφ n) hA hj
      ((hall _ h.1 h.2.1).trans_lt (ENNReal.mul_lt_top hL (ENNReal.add_lt_top.mpr ⟨h.2.2.1,h.2.2.2⟩)))))
    have := enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioc s t)) fun τ => pairingB γ b (ψ n) (f τ)
    simpa only [Real.enorm_eq_ofReal_abs] using this
  have h₁ : Tendsto (fun n => ENNReal.ofReal |∫ τ in Ioc s t, pairingB γ b (ψ n) (f τ)|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hF (fun _ => zero_le) hle
  have h₂ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₁
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine h₂.congr fun n => ?_
  simp only [Function.comp_apply,ENNReal.toReal_ofReal (abs_nonneg _)]

end Kinetic.NoCut
end
