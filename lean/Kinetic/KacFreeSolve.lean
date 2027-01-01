module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFreeFlow
public import Kinetic.KacHardFuel
public import Kinetic.KacHardEnergy
public import Kinetic.KacHardCited

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.Kac.Free
open Weak
open Hard hiding Cap forth_int forth_total back_int back_total pairing_half hard_joint hard_facts hard_test hard_pairing solve_hard pairing_flat random_hard hard_path energy_fixed

variable {γ A M c : ℝ} {b : ℝ → ℝ} {g φ : Density}

/-- A kernel for hard potentials with a finite total angular rate. -/
structure Ample (γ : ℝ) (b : ℝ → ℝ) (A : ℝ) : Prop where
  lo : 0 ≤ γ
  hi : γ ≤ 1
  meas : Measurable b
  nn : 0 ≤ A
  total : ∀ k : Vel, k ≠ 0 → (∫⁻ σ, ENNReal.ofReal (max 0 (b (angle k σ))) ∂sphereLaw) ≤ ENNReal.ofReal A

theorem ample_of_hard (h : Kinetic.Hard γ b) : ∃ A, Ample γ b A := by
  obtain ⟨A,hA,ht⟩ := angle_total h.2.2.1.1 h.2.2.2.2
  exact ⟨A,h.1,h.2.1,h.2.2.1.1,hA,ht⟩

/-- First the mean over the directions, for the collisions of a density with a weight of the pair. -/
theorem forth_weight (h : Ample γ b A) (hg : Admissible g) {w : Pair → ℝ} (hw : Measurable w) (h0 : ∀ p, 0 ≤ w p) :
    (∫⁻ z, ENNReal.ofReal (forth γ b g z * w z.1) ∂collisionLaw) ≤
      ∫⁻ p : Pair, ENNReal.ofReal (A * (‖p.2‖^γ * w p) * binaryDensity g p) := by
  let := sphere_prob
  have hm : Measurable (fun z : Collision => ENNReal.ofReal (forth γ b g z * w z.1)) :=
    ((forth_meas h.meas hg.1).mul (hw.comp measurable_fst)).ennreal_ofReal
  rw [collisionLaw,lintegral_prod _ hm.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [pair_norm_pos] with p hp
  have hk := norm_pos_iff.mp hp
  have hB := binary_nn hg p
  have hr : 0 ≤ ‖p.2‖^γ := Real.rpow_nonneg (norm_nonneg _) _
  have hc : 0 ≤ ‖p.2‖^γ * w p * binaryDensity g p := mul_nonneg (mul_nonneg hr (h0 p)) hB
  have e (σ : Direction) : ENNReal.ofReal (forth γ b g (p,σ) * w p) =
      ENNReal.ofReal (‖p.2‖^γ * w p * binaryDensity g p) * ENNReal.ofReal (max 0 (b (angle p.2 σ))) := by
    rw [← ENNReal.ofReal_mul hc]
    congr 1
    change ‖p.2‖^γ * max 0 (b (angle p.2 σ)) * binaryDensity g p * w p = _
    ring
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_left (h.total p.2 hk) (by positivity)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hc]
  congr 1
  ring

theorem crowd_dominates (h : Ample γ b A) (hg : Admissible g) :
    (∫⁻ z, ENNReal.ofReal (forth γ b g z) ∂collisionLaw) ≤ ENNReal.ofReal (∫ p, crowd A g p) := by
  have h₁ := forth_weight h hg (w := fun _ => 1) measurable_const (fun _ => zero_le_one)
  simp only [mul_one] at h₁
  have hcn (p : Pair) : 0 ≤ crowd A g p := mul_nonneg h.nn (mul_nonneg (by positivity) (binary_nn hg p))
  rw [ofReal_integral_eq_lintegral_ofReal (crowd_int hg A) (ae_of_all _ hcn)]
  refine h₁.trans (lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_)
  simp only [crowd]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (power_quad h.lo h.hi (norm_nonneg _)) (binary_nn hg p)) h.nn

theorem forth_int (h : Ample γ b A) (hg : Admissible g) : Integrable (forth γ b g) collisionLaw := by
  refine ⟨(forth_meas h.meas hg.1).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (forth_nn hg))]
  exact (crowd_dominates h hg).trans_lt ENNReal.ofReal_lt_top

theorem forth_total (h : Ample γ b A) (hg : Admissible g) (hM : mass g + energy g ≤ M) :
    (∫ z, forth γ b g z ∂collisionLaw) ≤ 6*A*M^2 := by
  have hcn (p : Pair) : 0 ≤ crowd A g p := mul_nonneg h.nn (mul_nonneg (by positivity) (binary_nn hg p))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (forth_nn hg)) (forth_meas h.meas hg.1).aestronglyMeasurable]
  exact (ENNReal.toReal_le_of_le_ofReal (integral_nonneg hcn) (crowd_dominates h hg)).trans (crowd_bound hg h.nn hM)

theorem back_int (h : Ample γ b A) (hg : Admissible g) : Integrable (back γ b g) collisionLaw :=
  (swap_integral (forth_int h hg)).1.congr (ae_of_all _ forth_reverse)

theorem back_total (h : Ample γ b A) (hg : Admissible g) (hM : mass g + energy g ≤ M) :
    (∫ z, back γ b g z ∂collisionLaw) ≤ 6*A*M^2 := by
  have := (swap_integral (forth_int h hg)).2
  simp only [forth_reverse] at this
  rw [this]
  exact forth_total h hg hM

/-- The weak right side before the exchange. -/
theorem pairing_half (h : Ample γ b A) (hg : Admissible g) (hφ : Measurable φ) (hc : ∀ v, |φ v| ≤ c) :
    Integrable (fun z => forth γ b g z * jump φ z) collisionLaw ∧
    Integrable (fun z => back γ b g z * jump φ z) collisionLaw ∧
    pairingB γ b φ g = (∫ z, forth γ b g z * jump φ z ∂collisionLaw) / 2 := by
  have hj := (jump_measurable hφ).aestronglyMeasurable (μ := collisionLaw)
  have h₁ : Integrable (fun z => forth γ b g z * jump φ z) collisionLaw :=
    ((forth_int h hg).bdd_mul (c := 4*c) hj (ae_of_all _ (jump_four hc))).congr (ae_of_all _ fun z => mul_comm _ _)
  have h₂ : Integrable (fun z => back γ b g z * jump φ z) collisionLaw :=
    ((back_int h hg).bdd_mul (c := 4*c) hj (ae_of_all _ (jump_four hc))).congr (ae_of_all _ fun z => mul_comm _ _)
  refine ⟨h₁,h₂,?_⟩
  have h₃ := (swap_integral h₁).2
  simp only [forth_reverse,reverse_jump,mul_neg,integral_neg] at h₃
  have h₄ : (∫ z, fluxDensity γ b φ g z ∂collisionLaw) =
      (∫ z, forth γ b g z * jump φ z ∂collisionLaw) - ∫ z, back γ b g z * jump φ z ∂collisionLaw := by
    rw [← integral_sub h₁ h₂]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [fluxDensity,forth,back]
    ring
  rw [pairingB,h₄]
  linarith

theorem hard_joint (h : Ample γ b A) (hg : Admissible g) :
    Integrable (fun x : Vel × (Vel × Direction) => hardIntegrand (power γ b) g x.1 x.2)
      ((volume : Measure Vel).prod ((volume : Measure Vel).prod sphereLaw)) := by
  have := (collision_move ((back_int h hg).sub (forth_int h hg))).1
  exact this.congr (ae_of_all _ fun x => (meet_integrand γ b g x).symm)

/-- The facts about the collision operator of one density. -/
theorem hard_facts (h : Ample γ b A) (hg : Admissible g) (hM : mass g + energy g ≤ M) :
    (∀ᵐ v, Integrable (hardIntegrand (power γ b) g v) ((volume : Measure Vel).prod sphereLaw)) ∧
    Integrable (hardQ (power γ b) g) ∧ (∫ v, |hardQ (power γ b) g v|) ≤ 12*A*M^2 := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have hj := hard_joint h hg
  refine ⟨hj.prod_right_ae,hj.integral_prod_left,?_⟩
  have h₁ : (∫ v, |hardQ (power γ b) g v|) ≤ ∫ x, |hardIntegrand (power γ b) g x.1 x.2|
      ∂((volume : Measure Vel).prod ((volume : Measure Vel).prod sphereLaw)) := by
    rw [integral_prod _ hj.abs]
    exact integral_mono hj.integral_prod_left.abs hj.abs.integral_prod_left fun v => abs_integral_le_integral_abs
  refine h₁.trans ?_
  have hd := (back_int h hg).sub (forth_int h hg)
  have h₂ := (collision_move hd.abs).2
  have h₃ : (∫ x, |hardIntegrand (power γ b) g x.1 x.2| ∂((volume : Measure Vel).prod ((volume : Measure Vel).prod sphereLaw))) =
      ∫ z, |back γ b g z - forth γ b g z| ∂collisionLaw := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) h₂
    simp only [meet_integrand]
    rfl
  rw [h₃]
  calc _ ≤ ∫ z, (back γ b g z + forth γ b g z) ∂collisionLaw := by
        refine integral_mono hd.abs ((back_int h hg).add (forth_int h hg)) fun z => ?_
        have a₁ := back_nn (γ := γ) (b := b) hg z
        have a₂ := forth_nn (γ := γ) (b := b) hg z
        change |back γ b g z - forth γ b g z| ≤ back γ b g z + forth γ b g z
        exact abs_le.mpr ⟨by linarith,by linarith⟩
    _ ≤ _ := by
        rw [integral_add (back_int h hg) (forth_int h hg)]
        have := back_total h hg hM
        have := forth_total h hg hM
        linarith

/-- The strong form, tested with a bounded function, is the weak right side. -/
theorem hard_test (h : Ample γ b A) (hg : Admissible g) (hφ : Measurable φ) (hc : ∀ v, |φ v| ≤ c) :
    Integrable (fun v => φ v * hardQ (power γ b) g v) ∧
    (∫ v, φ v * hardQ (power γ b) g v) = (∫ z, forth γ b g z * jump φ z ∂collisionLaw) / 2 := by
  let : IsProbabilityMeasure sphereLaw := ⟨sphere_univ⟩
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hM := hard_facts h hg le_rfl
  refine ⟨hM.2.1.bdd_mul (c := c) hφ.aestronglyMeasurable (ae_of_all _ hc),?_⟩
  let D (z : Collision) := back γ b g z - forth γ b g z
  have hD : Integrable D collisionLaw := (back_int h hg).sub (forth_int h hg)
  let p (z : Collision) := φ (z.1.1 + (1/2:ℝ) • z.1.2)
  let q (z : Collision) := φ (z.1.1 - (1/2:ℝ) • z.1.2)
  have hpm : Measurable p := hφ.comp (by fun_prop)
  have hqm : Measurable q := hφ.comp (by fun_prop)
  have hpD : Integrable (fun z => p z * D z) collisionLaw := hD.bdd_mul (c := c) hpm.aestronglyMeasurable (ae_of_all _ fun z => hc _)
  have hqD : Integrable (fun z => q z * D z) collisionLaw := hD.bdd_mul (c := c) hqm.aestronglyMeasurable (ae_of_all _ fun z => hc _)
  have e₁ : (∫ v, φ v * hardQ (power γ b) g v) = ∫ z, p z * D z ∂collisionLaw := by
    obtain ⟨i₁,i₂⟩ := collision_move hpD
    rw [← i₂,integral_prod _ i₁]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [hardQ]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h₁ : p (meet (v,x)) = φ v := by
      change φ ((1/2:ℝ) • (v+x.1) + (1/2:ℝ) • (v-x.1)) = _
      congr 1
      module
    simp only [h₁,D]
    rw [← meet_integrand γ b g (v,x)]
  have e₂ : (∫ z, p z * D z ∂collisionLaw) = ∫ z, q z * D z ∂collisionLaw := by
    have := integral_map rename_preserving.measurable.aemeasurable (f := fun z => p z * D z)
      (by rw [rename_preserving.map_eq]; exact hpD.aestronglyMeasurable)
    rw [rename_preserving.map_eq] at this
    rw [this]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have h₁ : p (rename z) = q z := by
      change φ (z.1.1 + (1/2:ℝ) • (-z.1.2)) = φ (z.1.1 - (1/2:ℝ) • z.1.2)
      rw [smul_neg,← sub_eq_add_neg]
    simp only [D,(rename_facts z).1,(rename_facts z).2,h₁]
  -- the sum of both, before and after
  let T (z : Collision) := pairTest φ z.1.1 z.1.2
  have hTm : Measurable T := hpm.add hqm
  have hTb (z) : |T z| ≤ 2*c := by
    have h₁ := abs_le.mp (hc (z.1.1 + (1/2:ℝ) • z.1.2))
    have h₂ := abs_le.mp (hc (z.1.1 - (1/2:ℝ) • z.1.2))
    change |φ (z.1.1 + (1/2:ℝ) • z.1.2) + φ (z.1.1 - (1/2:ℝ) • z.1.2)| ≤ _
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hTf : Integrable (fun z => T z * forth γ b g z) collisionLaw :=
    (forth_int h hg).bdd_mul (c := 2*c) hTm.aestronglyMeasurable (ae_of_all _ hTb)
  have hTk : Integrable (fun z => T z * back γ b g z) collisionLaw :=
    (back_int h hg).bdd_mul (c := 2*c) hTm.aestronglyMeasurable (ae_of_all _ hTb)
  have e₃ : 2 * (∫ z, p z * D z ∂collisionLaw) = (∫ z, T z * back γ b g z ∂collisionLaw) - ∫ z, T z * forth γ b g z ∂collisionLaw := by
    rw [two_mul]
    nth_rewrite 2 [e₂]
    rw [← integral_add hpD hqD,← integral_sub hTk hTf]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [T,pairTest,p,q,D]
    ring
  have e₄ : (∫ z, T z * back γ b g z ∂collisionLaw) = ∫ z, pairTest φ z.1.1 (‖z.1.2‖ • z.2.val) * forth γ b g z ∂collisionLaw := by
    obtain ⟨i₁,i₂⟩ := swap_integral hTk
    rw [← i₂]
    refine integral_congr_ae ?_
    have hrr : ∀ᵐ z ∂collisionLaw, reverseCollision (reverseCollision z) = z := by
      have h₁ : ∀ᵐ p : Pair, 0 < ‖p.2‖ := pair_norm_pos
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₁] with z hz
      refine Prod.ext (Prod.ext rfl ?_) (scaled_unitDir hz z.2)
      change ‖‖z.1.2‖ • z.2.val‖ • (unitDir z.1.2).val = z.1.2
      rw [norm_direction_scaled,restore_direction]
    filter_upwards [hrr] with z hz
    have h₁ : back γ b g (reverseCollision z) = forth γ b g z := by rw [← forth_reverse,hz]
    simp only [h₁,T]
    rfl
  have e₅ : (∫ z, forth γ b g z * jump φ z ∂collisionLaw) =
      (∫ z, pairTest φ z.1.1 (‖z.1.2‖ • z.2.val) * forth γ b g z ∂collisionLaw) - ∫ z, T z * forth γ b g z ∂collisionLaw := by
    have i₁ : Integrable (fun z : Collision => pairTest φ z.1.1 (‖z.1.2‖ • z.2.val) * forth γ b g z) collisionLaw := by
      refine (((pairing_half h hg hφ hc).1).add hTf).congr (ae_of_all _ fun z => ?_)
      simp only [Pi.add_apply,jump,T]
      ring
    rw [← integral_sub i₁ hTf]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [jump,T]
    ring
  rw [e₁]
  linarith

theorem hard_pairing (h : Ample γ b A) (hg : Admissible g) (hφ : Measurable φ) (hc : ∀ v, |φ v| ≤ c) :
    pairingB γ b φ g = ∫ v, φ v * hardQ (power γ b) g v :=
  (pairing_half h hg hφ hc).2.2.trans (hard_test h hg hφ hc).2.symm

variable {f₀ : Density} {X : ℝ → Cloud}

/-- A curve of clouds with the tested equation and the energy of the initial state is the density of a
conservative solution. -/
theorem solve_hard (h : Ample γ b A) (h0 : ProbState f₀) (hX : Measurable X) (h00 : (X 0 : Measure Vel) = densityLaw f₀)
    (hE : ∀ t ≥ 0, warmth (X t) ≤ ENNReal.ofReal (energy f₀))
    (hac : ∀ᵐ t ∂volume.restrict (Ici 0), (X t : Measure Vel) ≪ volume)
    (hw : ∀ φ, IsTest φ → ∀ t, 0 ≤ t → avg φ (X t) - avg φ (X 0) = ∫ τ in Ioc 0 t, pairingB γ b φ (dens (X τ))) :
    (∀ t ≥ 0, (X t : Measure Vel) ≪ volume) ∧ conservative (power γ b) f₀ (fun t => dens (X t)) := by
  have hE0 : 0 ≤ energy f₀ := energy_nn h0.1
  let M := 1 + max (energy f₀) 0
  have hstate (t : ℝ) (ht : 0 ≤ t) (ha : (X t : Measure Vel) ≪ volume) : Admissible (dens (X t)) ∧
      mass (dens (X t)) + energy (dens (X t)) ≤ M := dens_bound ha (hE t ht)
  have hdm : Measurable (Function.uncurry fun t => dens (X t)) :=
    dens_meas.comp ((hX.comp measurable_fst).prodMk measurable_snd)
  let Q (τ : ℝ) (v : Vel) := hardQ (power γ b) (dens (X τ)) v
  have hQm : Measurable fun p : ℝ × Vel => Q p.1 p.2 := hard_meas h.meas hdm
  have hgood (t : ℝ) : ∀ᵐ τ ∂volume.restrict (Ioc 0 t), 0 ≤ τ ∧ (X τ : Measure Vel) ≪ volume := by
    have hs0 : Ioc 0 t ⊆ Ici (0:ℝ) := fun τ hτ => hτ.1.le
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs0 hac,
      ae_restrict_mem measurableSet_Ioc] with τ h₁ h₂ using ⟨h₂.1.le,h₁⟩
  have hQj (t : ℝ) : Integrable (fun p : ℝ × Vel => Q p.1 p.2) ((volume.restrict (Ioc 0 t)).prod volume) := by
    rw [integrable_prod_iff hQm.aestronglyMeasurable]
    constructor
    · filter_upwards [hgood t] with τ hτ
      obtain ⟨a₁,a₂⟩ := hstate τ hτ.1 hτ.2
      exact (hard_facts h a₁ a₂).2.1
    · refine (integrable_const (12*A*M^2)).mono' hQm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [hgood t] with τ hτ
      obtain ⟨a₁,a₂⟩ := hstate τ hτ.1 hτ.2
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (hard_facts h a₁ a₂).2.2
  let H (t : ℝ) (v : Vel) := f₀ v + ∫ τ in Ioc 0 t, Q τ v
  have hHm (t) : Measurable (H t) :=
    h0.1.1.add (hQm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc 0 t))).measurable
  have hHi (t) : Integrable (H t) := h0.1.2.2.1.add (hQj t).integral_prod_right
  have hall (t : ℝ) (ht : 0 ≤ t) : (X t : Measure Vel) ≪ volume ∧ dens (X t) =ᵐ[volume] H t := by
    refine cloud_of_tests (hHi t) (hHm t) fun φ hφ => ?_
    obtain ⟨C,hC⟩ := test_bound hφ
    have hφm := test_measurable hφ
    have h₁ : avg φ (X 0) = ∫ v, φ v * f₀ v := by
      change (∫ v, φ v ∂(X 0 : Measure Vel)) = _
      rw [h00]
      exact law_mean h0.1.1 h0.1.2.1 φ
    have h₂ := hw φ hφ t ht
    have hj : Integrable (fun p : ℝ × Vel => φ p.2 * Q p.1 p.2) ((volume.restrict (Ioc 0 t)).prod volume) :=
      (hQj t).bdd_mul (c := C) (hφm.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun p => hC _)
    have h₃ : (∫ τ in Ioc 0 t, pairingB γ b φ (dens (X τ))) = ∫ v, φ v * ∫ τ in Ioc 0 t, Q τ v := by
      have h₄ : (∫ τ in Ioc 0 t, pairingB γ b φ (dens (X τ))) = ∫ τ in Ioc 0 t, ∫ v, φ v * Q τ v := by
        refine integral_congr_ae ?_
        filter_upwards [hgood t] with τ hτ
        exact hard_pairing h (hstate τ hτ.1 hτ.2).1 hφm hC
      rw [h₄,integral_integral_swap (f := fun τ v => φ v * Q τ v) hj]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only [integral_const_mul]
    have h₅ : (∫ v, φ v * H t v) = (∫ v, φ v * f₀ v) + ∫ v, φ v * ∫ τ in Ioc 0 t, Q τ v := by
      rw [← integral_add (bounded_int h0.1.2.2.1 hφm hC) (bounded_int (hQj t).integral_prod_right hφm hC)]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only [H]
      ring
    rw [h₅,← h₃,← h₁]
    linarith
  have hd0 : dens (X 0) =ᵐ[volume] f₀ := dens_of h0.1.1 h0.1.2.1 h00
  have hinc (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : (∫ v, |dens (X t) v - dens (X s) v|) ≤ 12*A*M^2 * (t-s) := by
    have hsub : Ioc s t ⊆ Ioc 0 t := Ioc_subset_Ioc hs le_rfl
    have hjs : Integrable (fun p : ℝ × Vel => Q p.1 p.2) ((volume.restrict (Ioc s t)).prod volume) :=
      (hQj t).mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
    have h₁ : ∀ᵐ v, |dens (X t) v - dens (X s) v| ≤ ∫ τ in Ioc s t, |Q τ v| := by
      filter_upwards [(hall t (hs.trans hst)).2,(hall s hs).2,(hQj t).prod_left_ae] with v a₁ a₂ a₃
      have e : dens (X t) v - dens (X s) v = ∫ τ in Ioc s t, Q τ v := by
        rw [a₁,a₂]
        simp only [H]
        rw [← Ioc_union_Ioc_eq_Ioc hs hst,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (IntegrableOn.mono_set a₃ (Ioc_subset_Ioc le_rfl hst)) (IntegrableOn.mono_set a₃ hsub)]
        ring
      rw [e]
      exact abs_integral_le_integral_abs
    have hi₁ : Integrable fun v => |dens (X t) v - dens (X s) v| :=
      ((hstate t (hs.trans hst) (hall t (hs.trans hst)).1).1.2.2.1.sub (hstate s hs (hall s hs).1).1.2.2.1).abs
    refine (integral_mono_ae hi₁ hjs.abs.integral_prod_right h₁).trans ?_
    rw [integral_integral_swap (f := fun v τ => |Q τ v|) hjs.abs.swap]
    have h₂ : (∫ τ in Ioc s t, ∫ v, |Q τ v|) ≤ ∫ _ in Ioc s t, 12*A*M^2 := by
      refine integral_mono_ae hjs.abs.integral_prod_left (integrable_const _) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hgood t)] with τ hτ
      obtain ⟨a₁,a₂⟩ := hstate τ hτ.1 hτ.2
      exact (hard_facts h a₁ a₂).2.2
    refine h₂.trans (le_of_eq ?_)
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hst,smul_eq_mul,mul_comm]
  refine ⟨fun t ht => (hall t ht).1,hd0,hdm,fun t ht => ?_,fun t ht => ?_⟩
  · obtain ⟨a₁,a₂⟩ := hstate t ht (hall t ht).1
    obtain ⟨b₁,b₂,b₃⟩ := dens_state (hall t ht).1 ((hE t ht).trans_lt ENNReal.ofReal_lt_top)
    refine ⟨a₁,b₂,?_,(hard_facts h a₁ a₂).1,?_⟩
    · rw [b₃]
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hE t ht)
      rwa [ENNReal.toReal_ofReal hE0] at this
    · have hlim : Tendsto (fun s : ℝ => 12*A*M^2 * |s-t|) (𝓝[Ici 0] t) (𝓝 0) := by
        have hc : Continuous fun s : ℝ => 12*A*M^2 * |s-t| := by fun_prop
        have := hc.tendsto t
        simp only [sub_self,abs_zero,mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun s => integral_nonneg fun _ => abs_nonneg _) ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with s hs
      rcases le_total t s with hts|hts
      · rw [abs_of_nonneg (by linarith : 0 ≤ s - t)]
        exact hinc t s ht hts
      · rw [abs_sub_comm s t,abs_of_nonneg (by linarith : 0 ≤ t - s)]
        have := hinc s t hs hts
        simp only [abs_sub_comm (dens (X s) _)]
        exact this
  · filter_upwards [(hall t ht).2,hd0,(hQj t).prod_left_ae] with v a₁ a₂ a₃
    refine ⟨a₃,?_⟩
    change dens (X t) v - dens (X 0) v = ∫ τ in Ioc 0 t, Q τ v
    rw [a₁,a₂]
    simp only [H]
    ring

theorem pairing_flat (h : Ample γ b A) {g φ : Density} {M c : ℝ} (hg : Admissible g) (hM : mass g + energy g ≤ M)
    (hφ : Measurable φ) (hc : ∀ v, |φ v| ≤ c) : |pairingB γ b φ g| ≤ c * (12*A*M^2) := by
  obtain ⟨_,h₂,h₃⟩ := hard_facts h hg hM
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  rw [hard_pairing h hg hφ hc,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h₂.abs.const_mul c) (ae_of_all _ fun v => ?_)).trans ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hc v) (abs_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h₃ hc0

/-- The laws of the limit are the laws of random conservative solutions. -/
theorem random_hard (sp : Superposition) (h : Ample γ b A) {f₀ : Density} (h0 : ProbState f₀)
    (P : ℝ → ProbabilityMeasure Cloud) (hP : ContinuousOn P (Ici 0)) (μ₀ : Cloud)
    (hμ₀ : (μ₀ : Measure Vel) = densityLaw f₀) (hP0 : (P 0 : Measure Cloud) = Measure.dirac μ₀)
    (hE : ∀ t ≥ 0, ∀ᵐ μ : Cloud ∂(P t : Measure Cloud), (μ : Measure Vel) ≪ volume ∧ warmth μ ≤ ENNReal.ofReal (energy f₀))
    (heq : ∀ (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density), ContDiff ℝ 1 ψ → (∀ i, IsTest (φ i)) →
      ∀ s t, 0 ≤ s → s ≤ t → (∫ μ, cyl ψ φ μ ∂(P t : Measure Cloud)) - (∫ μ, cyl ψ φ μ ∂(P s : Measure Cloud)) =
        ∫ τ in Ioc s t, ∫ μ, fderiv ℝ ψ (fun i => avg (φ i) μ) (fun i => pairingB γ b (φ i) (dens μ)) ∂(P τ : Measure Cloud)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (X : Ω → ℝ → Cloud), IsProbabilityMeasure ρ ∧
      Measurable (Function.uncurry X) ∧ (∀ t ≥ 0, ρ.map (fun ζ => X ζ t) = P t) ∧
      ∀ᵐ ζ ∂ρ, (∀ t ≥ 0, (X ζ t : Measure Vel) ≪ volume ∧ warmth (X ζ t) ≤ ENNReal.ofReal (energy f₀)) ∧
        conservative (power γ b) f₀ (fun t => dens (X ζ t)) := by
  obtain ⟨χ,hχ⟩ := exists_rich
  let M := 1 + max (energy f₀) 0
  have hint (l : ℕ) : (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-t)) *
      ∫⁻ μ, ENNReal.ofReal |pairingB γ b (χ l) (dens μ)| ∂(P t : Measure Cloud)) < ⊤ := by
    obtain ⟨c,hc⟩ := test_bound (hχ.test l)
    have hle : ∀ t ∈ Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-t)) *
        (∫⁻ μ, ENNReal.ofReal |pairingB γ b (χ l) (dens μ)| ∂(P t : Measure Cloud)) ≤
        ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (c * (12*A*M^2)) := by
      intro t ht
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc _ ≤ ∫⁻ _, ENNReal.ofReal (c * (12*A*M^2)) ∂(P t : Measure Cloud) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hE t (le_of_lt ht)] with μ hμ
            obtain ⟨a₁,a₂⟩ := dens_bound hμ.1 hμ.2
            exact ENNReal.ofReal_le_ofReal (pairing_flat h a₁ a₂ (test_measurable (hχ.test l)) hc)
        _ = _ := by simp
    refine (setLIntegral_mono' measurableSet_Ioi hle).trans_lt ?_
    rw [lintegral_mul_const _ exp_meas]
    exact ENNReal.mul_lt_top exp_mass ENNReal.ofReal_lt_top
  obtain ⟨Ω,mΩ,ρ,X,hρ,hXm,hXl,hcur⟩ := random_curves sp hP hP0 (fun t ht => (hE t ht).mono fun μ hμ => hμ.2)
    hχ.test hχ.near (q := fun l μ => pairingB γ b (χ l) (dens μ)) (fun l => pairing_cloud γ h.meas (hχ.test l)) hint
    (fun m ψ hψ s t hs hst => heq m ψ (fun i => χ i) hψ (fun i => hχ.test i) s t hs hst)
  refine ⟨Ω,mΩ,ρ,X,hρ,hXm,hXl,?_⟩
  have hXt (t : ℝ) : Measurable fun ζ => X ζ t := hXm.comp measurable_prodMk_right
  have hXo (ζ : Ω) : Measurable (X ζ) := hXm.comp measurable_prodMk_left
  have h₁ : ∀ᵐ ζ ∂ρ, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), (X ζ t : Measure Vel) ≪ volume := by
    rw [Measure.ae_ae_comm (hXm smooth_set)]
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have h₂ := (hE t ht).mono fun μ hμ => hμ.1
    rw [← hXl t ht] at h₂
    exact (ae_map_iff (p := fun μ : Cloud => (μ : Measure Vel) ≪ volume) (hXt t).aemeasurable smooth_set).mp h₂
  filter_upwards [h₁,hcur] with ζ a₁ a₂
  obtain ⟨b₀,b₁,b₂⟩ := a₂
  have hgood (t : ℝ) : ∀ᵐ τ ∂volume.restrict (Ioc 0 t), Admissible (dens (X ζ τ)) ∧
      mass (dens (X ζ τ)) + energy (dens (X ζ τ)) ≤ M := by
    have hs0 : Ioc 0 t ⊆ Ici (0:ℝ) := fun τ hτ => hτ.1.le
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs0 a₁,ae_restrict_mem measurableSet_Ioc] with τ h₃ h₄
    exact dens_bound h₃ (b₁ τ h₄.1.le)
  have hall : ∀ φ, IsTest φ → ∀ t, 0 ≤ t → avg φ (X ζ t) - avg φ (X ζ 0) =
      ∫ τ in Ioc 0 t, pairingB γ b φ (dens (X ζ τ)) := by
    intro φ hφ t ht
    obtain ⟨q,C,_,_,h₃,h₄⟩ := hχ.dense φ hφ
    have hqm (k) := test_measurable (hχ.test (q k))
    obtain ⟨C',hC'⟩ := test_bound hφ
    have hlim : ∀ᵐ τ ∂volume.restrict (Ioc 0 t), Tendsto (fun k => pairingB γ b (χ (q k)) (dens (X ζ τ))) atTop
        (𝓝 (pairingB γ b φ (dens (X ζ τ)))) := by
      filter_upwards [hgood t] with τ hτ
      obtain ⟨_,i₂,_⟩ := hard_facts h hτ.1 hτ.2
      rw [hard_pairing h hτ.1 (test_measurable hφ) hC']
      refine (tendsto_integral_of_dominated_convergence (fun v => C * |hardQ (power γ b) (dens (X ζ τ)) v|)
        (fun k => (hqm k).aestronglyMeasurable.mul i₂.aestronglyMeasurable) (i₂.abs.const_mul C)
        (fun k => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => (h₄ v).mul_const _)).congr
        fun k => (hard_pairing h hτ.1 (hqm k) (h₃ k)).symm
      change ‖χ (q k) v * hardQ (power γ b) (dens (X ζ τ)) v‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h₃ k v) (abs_nonneg _)
    have hR := tendsto_integral_of_dominated_convergence (fun _ => C * (12*A*M^2))
      (fun k => (b₂ (q k) 0 t le_rfl ht).1.aestronglyMeasurable) (integrable_const _) (fun k => by
        filter_upwards [hgood t] with τ hτ using pairing_flat h hτ.1 hτ.2 (hqm k) (h₃ k)) hlim
    have hL (r : ℝ) : Tendsto (fun k => avg (χ (q k)) (X ζ r)) atTop (𝓝 (avg φ (X ζ r))) :=
      tendsto_integral_of_dominated_convergence (fun _ => C) (fun k => (hqm k).aestronglyMeasurable)
        (integrable_const C) (fun k => ae_of_all _ (h₃ k)) (ae_of_all _ h₄)
    exact tendsto_nhds_unique ((hL t).sub (hL 0)) (hR.congr fun k => ((b₂ (q k) 0 t le_rfl ht).2).symm)
  obtain ⟨c₁,c₂⟩ := solve_hard h h0 (hXo ζ) (by rw [b₀,hμ₀]) b₁ a₁ hall
  exact ⟨fun t ht => ⟨c₁ t ht,b₁ t ht⟩,c₂⟩

/-- The operator along a path of densities is integrable in time and velocity. -/
theorem hard_path (h : Ample γ b A) {f : Path} {M : ℝ} (hf : Measurable (Function.uncurry f))
    (hs : ∀ t ≥ 0, Admissible (f t) ∧ mass (f t) + energy (f t) ≤ M) (t : ℝ) :
    Integrable (fun p : ℝ × Vel => hardQ (power γ b) (f p.1) p.2) ((volume.restrict (Ioc 0 t)).prod volume) := by
  have hm := hard_meas (γ := γ) h.meas hf
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    obtain ⟨a₁,a₂⟩ := hs τ hτ.1.le
    exact (hard_facts h a₁ a₂).2.1
  · refine (integrable_const (12*A*M^2)).mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    obtain ⟨a₁,a₂⟩ := hs τ hτ.1.le
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hard_facts h a₁ a₂).2.2

/-- The loss of the bounded energy in all collisions. -/
theorem soft_mean (h : Ample γ b A) (hg : Admissible g) (n : ℕ)
    (hE : Integrable (fun p : Pair => A * (‖p.2‖^γ * lack (n+1) (fast p) (fast' p)) * binaryDensity g p)) :
    -(∫ p : Pair, A * (‖p.2‖^γ * lack (n+1) (fast p) (fast' p)) * binaryDensity g p) ≤
      ∫ z, forth γ b g z * jump (Hard.soft n) z ∂collisionLaw := by
  have hR : (0:ℝ) < (n:ℝ)+1 := by positivity
  let w (p : Pair) : ℝ := lack (n+1) (fast p) (fast' p)
  have hw0 (p) : 0 ≤ w p := lack_nn hR (sq_nonneg _) (sq_nonneg _)
  have hwm : Measurable w := by
    unfold w lack tame fast fast'
    fun_prop
  have hE0 (p : Pair) : 0 ≤ A * (‖p.2‖^γ * w p) * binaryDensity g p :=
    mul_nonneg (mul_nonneg h.nn (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw0 p))) (binary_nn hg p)
  have hle : (∫⁻ z, ENNReal.ofReal (forth γ b g z * w z.1) ∂collisionLaw) ≤
      ENNReal.ofReal (∫ p : Pair, A * (‖p.2‖^γ * w p) * binaryDensity g p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hE (ae_of_all _ hE0)]
    exact forth_weight h hg hwm hw0
  have hf0 (z : Collision) : 0 ≤ forth γ b g z * w z.1 := mul_nonneg (forth_nn hg z) (hw0 _)
  have hfm : Measurable (fun z : Collision => forth γ b g z * w z.1) :=
    (forth_meas h.meas hg.1).mul (hwm.comp measurable_fst)
  have hi : Integrable (fun z : Collision => forth γ b g z * w z.1) collisionLaw := by
    refine ⟨hfm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have h₁ : (∫ z, forth γ b g z * w z.1 ∂collisionLaw) ≤ ∫ p : Pair, A * (‖p.2‖^γ * w p) * binaryDensity g p := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hfm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg hE0) hle
  have h₂ : -(∫ z, forth γ b g z * w z.1 ∂collisionLaw) ≤ ∫ z, forth γ b g z * jump (Hard.soft n) z ∂collisionLaw := by
    rw [← integral_neg]
    refine integral_mono hi.neg (pairing_half h hg (Hard.soft_meas n) (Hard.soft_bdd n)).1 fun z => ?_
    let x' := ‖z.1.1 + (1/2:ℝ) • (‖z.1.2‖ • z.2.val)‖^2
    let y' := ‖z.1.1 - (1/2:ℝ) • (‖z.1.2‖ • z.2.val)‖^2
    have hsum : x' + y' = fast z.1 + fast' z.1 := by
      have hn := norm_direction_scaled z.1.2 z.2
      simp only [x',y',fast,fast',norm_add_sq_real,norm_sub_sq_real,norm_smul (1/2:ℝ),hn]
      ring
    have h₃ : -w z.1 ≤ jump (Hard.soft n) z := by
      change -lack (n+1) (fast z.1) (fast' z.1) ≤ tame (n+1) x' + tame (n+1) y' -
        (tame (n+1) (fast z.1) + tame (n+1) (fast' z.1))
      have h₂ := lack_nn hR (sq_nonneg _ : 0 ≤ x') (sq_nonneg _ : 0 ≤ y')
      simp only [lack] at h₂ ⊢
      rw [hsum] at h₂
      linarith
    calc -(forth γ b g z * w z.1) = forth γ b g z * -w z.1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (forth_nn hg z)
  exact (neg_le_neg h₁).trans h₂

/-- The energy of a conservative solution cannot decrease, so it is constant. -/
theorem energy_fixed (h : Ample γ b A) {f₀ : Density} (h0 : ProbState f₀) {f : Path} (hf : conservative (power γ b) f₀ f) :
    ∀ t ≥ 0, energy (f t) = energy f₀ := by
  let M := 1 + energy f₀
  obtain ⟨hd,hfm,hst,heq⟩ := hf
  have hs (t : ℝ) (ht : t ≥ 0) : Admissible (f t) ∧ mass (f t) + energy (f t) ≤ M := by
    obtain ⟨a₁,a₂,a₃,_⟩ := hst t ht
    exact ⟨a₁,by rw [a₂]; linarith⟩
  have he0 : energy (f 0) = energy f₀ := integral_congr_ae (hd.mono fun v hv => by simp only [hv])
  intro t ht
  refine le_antisymm (hst t ht).2.2.1 ?_
  rw [← he0]
  let E (n : ℕ) (g : Density) (p : Pair) := A * (‖p.2‖^γ * lack (n+1) (fast p) (fast' p)) * binaryDensity g p
  have hbj : Measurable fun x : ℝ × Pair => binaryDensity (f x.1) x.2 := by
    have h₁ : Measurable fun x : ℝ × Pair => f x.1 (x.2.1 + (1/2:ℝ) • x.2.2) := hfm.comp (measurable_fst.prodMk (by fun_prop))
    have h₂ : Measurable fun x : ℝ × Pair => f x.1 (x.2.1 - (1/2:ℝ) • x.2.2) := hfm.comp (measurable_fst.prodMk (by fun_prop))
    exact h₁.mul h₂
  have hlm (n : ℕ) : Measurable fun p : Pair => A * (‖p.2‖^γ * lack (n+1) (fast p) (fast' p)) := by
    unfold lack tame fast fast'
    fun_prop
  have hEj (n : ℕ) : Measurable fun x : ℝ × Pair => E n (f x.1) x.2 := ((hlm n).comp measurable_snd).mul hbj
  have hE0 (n : ℕ) {g : Density} (hg : Admissible g) (p : Pair) : 0 ≤ E n g p :=
    mul_nonneg (mul_nonneg h.nn (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (lack_nn (by positivity) (sq_nonneg _) (sq_nonneg _)))) (binary_nn hg p)
  have hEt (n : ℕ) {g : Density} (hg : Admissible g) (p : Pair) : E n g p ≤ thick A g p := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h.nn) (binary_nn hg p)
    refine (mul_le_mul_of_nonneg_left (lack_le (by positivity) (sq_nonneg _) (sq_nonneg _))
      (Real.rpow_nonneg (norm_nonneg _) _)).trans ?_
    refine lack_weight h.lo h.hi (sq_nonneg _) (sq_nonneg _) (norm_nonneg _) ?_
    change ‖p.2‖ ≤ Real.sqrt (‖p.1 + (1/2:ℝ) • p.2‖^2) + Real.sqrt (‖p.1 - (1/2:ℝ) • p.2‖^2)
    rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
    calc ‖p.2‖ = ‖(p.1 + (1/2:ℝ) • p.2) - (p.1 - (1/2:ℝ) • p.2)‖ := by congr 1; module
      _ ≤ _ := norm_sub_le _ _
  have hEi (n : ℕ) {g : Density} (hg : Admissible g) (hgM : mass g + energy g ≤ M) : Integrable (E n g) :=
    (thick_facts hg h.nn hgM).1.mono' ((hlm n).mul (binary_measurable hg.1)).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (hE0 n hg p)]
      exact hEt n hg p)
  let δ (n : ℕ) (s : ℝ) := ∫ p, E n (f s) p
  have hδm (n) : StronglyMeasurable (δ n) := (hEj n).stronglyMeasurable.integral_prod_right'
  have hδb (n : ℕ) (s : ℝ) (hs0 : 0 ≤ s) : |δ n s| ≤ 4*A*M^2 := by
    obtain ⟨a₁,a₂⟩ := hs s hs0
    obtain ⟨t₁,t₂⟩ := thick_facts a₁ h.nn a₂
    rw [abs_of_nonneg (integral_nonneg (hE0 n a₁))]
    exact (integral_mono (hEi n a₁ a₂) t₁ (hEt n a₁)).trans t₂
  have hδl (s : ℝ) (hs0 : 0 ≤ s) : Tendsto (fun n => δ n s) atTop (𝓝 0) := by
    obtain ⟨a₁,a₂⟩ := hs s hs0
    rw [← integral_zero Pair ℝ]
    refine tendsto_integral_of_dominated_convergence (thick A (f s)) (fun n => (hEi n a₁ a₂).aestronglyMeasurable)
      (thick_facts a₁ h.nn a₂).1 (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · rw [Real.norm_of_nonneg (hE0 n a₁ p)]
      exact hEt n a₁ p
    · have := (((lack_limit (fast p) (fast' p)).const_mul (‖p.2‖^γ)).const_mul A).mul_const (binaryDensity (f s) p)
      simpa using this
  have hj := hard_path h hfm hs t
  -- the bounded energies
  have hstep (n : ℕ) : (∫ v, Hard.soft n v * f 0 v) - (∫ s in Ioc 0 t, δ n s)/2 ≤ ∫ v, Hard.soft n v * f t v := by
    have a₀ := (hs 0 le_rfl).1.2.2.1
    have a₁ := (hs t ht).1.2.2.1
    have hjs : Integrable (fun p : ℝ × Vel => Hard.soft n p.2 * hardQ (power γ b) (f p.1) p.2) ((volume.restrict (Ioc 0 t)).prod volume) :=
      hj.bdd_mul (c := (n:ℝ)+1) ((Hard.soft_meas n).comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun p => Hard.soft_bdd n _)
    have h₁ : (∫ v, Hard.soft n v * f t v) - (∫ v, Hard.soft n v * f 0 v) = ∫ s in Ioc 0 t, ∫ v, Hard.soft n v * hardQ (power γ b) (f s) v := by
      rw [← integral_sub (bounded_int a₁ (Hard.soft_meas n) (Hard.soft_bdd n)) (bounded_int a₀ (Hard.soft_meas n) (Hard.soft_bdd n)),
        integral_integral_swap (f := fun s v => Hard.soft n v * hardQ (power γ b) (f s) v) hjs]
      refine integral_congr_ae ?_
      filter_upwards [heq t ht] with v hv
      simp only [integral_const_mul]
      rw [← hv.2]
      ring
    have h₂ : -((∫ s in Ioc 0 t, δ n s)/2) ≤ ∫ s in Ioc 0 t, ∫ v, Hard.soft n v * hardQ (power γ b) (f s) v := by
      rw [← integral_div,← integral_neg]
      have hi : IntegrableOn (δ n) (Ioc 0 t) := (integrable_const (4*A*M^2)).mono' (hδm n).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs' using hδb n s hs'.1.le)
      refine integral_mono_ae (hi.div_const 2).neg hjs.integral_prod_left ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
      obtain ⟨b₁,b₂⟩ := hs s hs'.1.le
      let := sphere_prob
      change -(δ n s/2) ≤ ∫ v, Hard.soft n v * hardQ (power γ b) (f s) v
      rw [(hard_test h b₁ (Hard.soft_meas n) (Hard.soft_bdd n)).2]
      have h₃ : -δ n s ≤ ∫ z, forth γ b (f s) z * jump (Hard.soft n) z ∂collisionLaw := by
        exact soft_mean h b₁ n (hEi n b₁ b₂)
      linarith
    linarith
  have hsoft {g : Density} (hg : Admissible g) : Tendsto (fun n => ∫ v, Hard.soft n v * g v) atTop (𝓝 (energy g)) := by
    refine tendsto_integral_of_dominated_convergence (fun v => ‖v‖^2 * g v) (fun n => ((Hard.soft_meas n).mul hg.1).aestronglyMeasurable)
      hg.2.2.2 (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => (tame_limit (‖v‖^2)).mul_const _)
    have h₁ : 0 ≤ Hard.soft n v := tame_nn (by positivity) (sq_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg h₁ (hg.2.1 v))]
    exact mul_le_mul_of_nonneg_right (tame_le (by positivity) (sq_nonneg _)) (hg.2.1 v)
  have hzero : Tendsto (fun n => ∫ s in Ioc 0 t, δ n s) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 t)) (F := δ) (f := fun _ => 0) (fun _ => 4*A*M^2)
      (fun n => (hδm n).aestronglyMeasurable) (integrable_const _) (fun n => by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs' using hδb n s hs'.1.le) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs' using hδl s hs'.1.le)
    simpa using this
  have hl := (hsoft (hs 0 le_rfl).1).sub (hzero.div_const 2)
  rw [zero_div,sub_zero] at hl
  exact le_of_tendsto_of_tendsto' hl (hsoft (hs t ht).1) hstep

end Kinetic.Kac.Free
end
