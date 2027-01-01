module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFreeSolve
public import Kinetic.KacHardMomentum

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Free
open Weak
open Hard (forth back forth_meas forth_nn jump_measurable jump_four thick thick_facts fast fast' drag drag_meas drag_le drag_bdd drag_limit drag_jump momentum_component hard_meas)

variable {γ A : ℝ} {b : ℝ → ℝ}

/-- The speeds of a pair. -/
def speeds (p : Pair) : ℝ := ‖p.1 + (1/2:ℝ) • p.2‖ + ‖p.1 - (1/2:ℝ) • p.2‖

theorem speeds_nn (p : Pair) : 0 ≤ speeds p := by
  unfold speeds
  positivity

theorem speeds_meas : Measurable speeds := by
  unfold speeds
  fun_prop

theorem gap_speeds (p : Pair) : ‖p.2‖ ≤ speeds p := by
  calc ‖p.2‖ = ‖(p.1 + (1/2:ℝ) • p.2) - (p.1 - (1/2:ℝ) • p.2)‖ := by congr 1; module
    _ ≤ _ := norm_sub_le _ _

/-- The collisions with the weight of the speeds. -/
def heave (γ : ℝ) (b : ℝ → ℝ) (g : Density) (z : Collision) : ℝ := forth γ b g z * (4 * speeds z.1)

theorem heave_drag {g : Density} (hg : Admissible g) {e : Vel} (he : ‖e‖ ≤ 1) (n : ℕ) (z : Collision) :
    |forth γ b g z * jump (drag e n) z| ≤ heave γ b g z := by
  let a := ‖z.1.1 + (1/2:ℝ) • z.1.2‖
  let c := ‖z.1.1 - (1/2:ℝ) • z.1.2‖
  let s := a + c
  have ha : 0 ≤ a := norm_nonneg _
  have hc : 0 ≤ c := norm_nonneg _
  have hk : ‖z.1.2‖ ≤ s := gap_speeds z.1
  have hm : ‖z.1.1‖ ≤ s/2 := by
    have : z.1.1 = (1/2:ℝ) • ((z.1.1 + (1/2:ℝ) • z.1.2) + (z.1.1 - (1/2:ℝ) • z.1.2)) := by module
    rw [this,norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith [norm_add_le (z.1.1 + (1/2:ℝ) • z.1.2) (z.1.1 - (1/2:ℝ) • z.1.2)]
  have hn := norm_direction_scaled z.1.2 z.2
  have hh : ‖(1/2:ℝ) • (‖z.1.2‖ • z.2.val)‖ ≤ s/2 := by
    rw [norm_smul,hn,Real.norm_of_nonneg (by norm_num)]
    linarith
  have hj : |jump (drag e n) z| ≤ 4*s := by
    have h₁ := abs_le.mp ((drag_le he n (z.1.1 + (1/2:ℝ) • (‖z.1.2‖ • z.2.val))).trans ((norm_add_le _ _).trans (add_le_add hm hh)))
    have h₂ := abs_le.mp ((drag_le he n (z.1.1 - (1/2:ℝ) • (‖z.1.2‖ • z.2.val))).trans ((norm_sub_le _ _).trans (add_le_add hm hh)))
    have h₃ := abs_le.mp (drag_le he n (z.1.1 + (1/2:ℝ) • z.1.2))
    have h₄ := abs_le.mp (drag_le he n (z.1.1 - (1/2:ℝ) • z.1.2))
    change |drag e n _ + drag e n _ - (drag e n _ + drag e n _)| ≤ _
    change -a ≤ _ ∧ _ ≤ a at h₃
    change -c ≤ _ ∧ _ ≤ c at h₄
    exact abs_le.mpr ⟨by simp only [s] at *; linarith,by simp only [s] at *; linarith⟩
  rw [abs_mul,abs_of_nonneg (forth_nn hg z)]
  exact mul_le_mul_of_nonneg_left hj (forth_nn hg z)

theorem heave_facts (h : Ample γ b A) {g : Density} {M : ℝ} (hg : Admissible g) (hM : mass g + energy g ≤ M) :
    Integrable (heave γ b g) collisionLaw ∧ (∫ z, heave γ b g z ∂collisionLaw) ≤ 4 * (4*A*M^2) := by
  have hm : Measurable (heave γ b g) := (forth_meas h.meas hg.1).mul ((speeds_meas.comp measurable_fst).const_mul 4)
  have h0 (z : Collision) : 0 ≤ heave γ b g z := mul_nonneg (forth_nn hg z) (by have := speeds_nn z.1; positivity)
  obtain ⟨t₁,t₂⟩ := thick_facts hg h.nn hM
  have hw := forth_weight h hg (w := fun p => 4 * speeds p) (speeds_meas.const_mul 4)
    (fun p => by have := speeds_nn p; positivity)
  have hle : (∫⁻ z, ENNReal.ofReal (heave γ b g z) ∂collisionLaw) ≤ ENNReal.ofReal (∫ p, 4 * thick A g p) := by
    have hth (p : Pair) : 0 ≤ 4 * thick A g p := by
      have := binary_nn hg p
      have := h.nn
      unfold thick fast fast'
      positivity
    rw [ofReal_integral_eq_lintegral_ofReal (t₁.const_mul 4) (ae_of_all _ hth)]
    refine hw.trans (lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_)
    let a := ‖p.1 + (1/2:ℝ) • p.2‖
    let c := ‖p.1 - (1/2:ℝ) • p.2‖
    have ha : 0 ≤ a := norm_nonneg _
    have hc : 0 ≤ c := norm_nonneg _
    have hp : ‖p.2‖^γ ≤ 1 + (a+c) := by
      refine le_trans ?_ (add_le_add le_rfl (gap_speeds p))
      rcases le_total ‖p.2‖ 1 with h'|h'
      · linarith [Real.rpow_le_one (norm_nonneg p.2) h' h.lo,norm_nonneg p.2]
      · have := Real.rpow_le_rpow_of_exponent_le h' h.hi
        rw [Real.rpow_one] at this
        linarith
    have hs : (1+(a+c))*(a+c) ≤ 4*((1+a^2)*(1+c^2)) := by
      have h₁ : (1+a)^2 ≤ 2*(1+a^2) := by nlinarith [sq_nonneg (a-1)]
      have h₂ : (1+c)^2 ≤ 2*(1+c^2) := by nlinarith [sq_nonneg (c-1)]
      have h₃ : (1+(a+c))*(a+c) ≤ ((1+a)*(1+c))^2 := by
        nlinarith [mul_nonneg ha hc,mul_nonneg (mul_nonneg ha hc) ha,mul_nonneg (mul_nonneg ha hc) hc,sq_nonneg (a*c)]
      calc _ ≤ (1+a)^2*(1+c)^2 := h₃.trans (le_of_eq (mul_pow _ _ _))
        _ ≤ (2*(1+a^2))*(2*(1+c^2)) := mul_le_mul h₁ h₂ (by positivity) (by positivity)
        _ = _ := by ring
    have h₄ : ‖p.2‖^γ * (4*(a+c)) ≤ 4 * (4*((1+a^2)*(1+c^2))) := by
      calc _ ≤ (1+(a+c)) * (4*(a+c)) := mul_le_mul_of_nonneg_right hp (by positivity)
        _ = 4 * ((1+(a+c))*(a+c)) := by ring
        _ ≤ _ := by linarith
    have h₅ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ h.nn) (binary_nn hg p)
    refine h₅.trans (le_of_eq ?_)
    change _ = 4 * (A * (4 * ((1 + a^2) * (1 + c^2))) * binaryDensity g p)
    ring
  refine ⟨⟨hm.aestronglyMeasurable,?_⟩,?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm.aestronglyMeasurable]
    have h₁ : (∫ p, 4 * thick A g p) ≤ 4 * (4*A*M^2) := by
      rw [integral_const_mul]
      linarith
    have h₂ : 0 ≤ 4 * (4*A*M^2) := by have := h.nn; positivity
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle.trans (ENNReal.ofReal_le_ofReal h₁))).trans
      (ENNReal.toReal_ofReal h₂).le

/-- The momentum of a conservative solution is constant. -/
theorem momentum_fixed (h : Ample γ b A) {f₀ : Density} (h0 : ProbState f₀) {f : Path} (hf : conservative (power γ b) f₀ f) :
    ∀ t ≥ 0, momentum (f t) = momentum f₀ := by
  let M := 1 + energy f₀
  obtain ⟨hd,hfm,hst,heq⟩ := hf
  have hs (t : ℝ) (ht : t ≥ 0) : Admissible (f t) ∧ mass (f t) + energy (f t) ≤ M := by
    obtain ⟨a₁,a₂,a₃,_⟩ := hst t ht
    exact ⟨a₁,by rw [a₂]; linarith⟩
  have hp0 : momentum (f 0) = momentum f₀ := integral_congr_ae (hd.mono fun v hv => by simp only [hv])
  intro t ht
  rw [← hp0]
  refine ext_inner_right ℝ fun e => ?_
  by_cases he0 : e = 0
  · rw [he0,inner_zero_right,inner_zero_right]
  have hn : 0 < ‖e‖ := norm_pos_iff.mpr he0
  suffices hu : ∀ e : Vel, ‖e‖ ≤ 1 → inner ℝ (momentum (f t)) e = inner ℝ (momentum (f 0)) e by
    have h₁ := hu (‖e‖⁻¹ • e) (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hn.ne'])
    rw [real_inner_smul_right,real_inner_smul_right] at h₁
    exact mul_left_cancel₀ (inv_ne_zero hn.ne') h₁
  intro e he
  let := sphere_prob
  let δ (n : ℕ) (s : ℝ) := ∫ z, forth γ b (f s) z * jump (drag e n) z ∂collisionLaw
  have hT (s : ℝ) (hs0 : 0 ≤ s) := heave_facts h (hs s hs0).1 (hs s hs0).2
  have hδb (n : ℕ) (s : ℝ) (hs0 : 0 ≤ s) : |δ n s| ≤ 4 * (4*A*M^2) := by
    refine le_trans ?_ (hT s hs0).2
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hT s hs0).1 (ae_of_all _ (heave_drag (hs s hs0).1 he n))
  have hδl (s : ℝ) (hs0 : 0 ≤ s) : Tendsto (fun n => δ n s) atTop (𝓝 0) := by
    rw [← integral_zero Collision ℝ (μ := collisionLaw)]
    refine tendsto_integral_of_dominated_convergence _ (fun n => ((forth_meas h.meas (hs s hs0).1.1).mul
      (jump_measurable (drag_meas e n))).aestronglyMeasurable) (hT s hs0).1
      (fun n => ae_of_all _ (heave_drag (hs s hs0).1 he n)) (ae_of_all _ fun z => ?_)
    have := (drag_jump e z).const_mul (forth γ b (f s) z)
    rwa [mul_zero] at this
  have hj := hard_path h hfm hs t
  have hstep (n : ℕ) : (∫ v, drag e n v * f t v) - (∫ v, drag e n v * f 0 v) = ∫ s in Ioc 0 t, δ n s / 2 := by
    have a₀ := (hs 0 le_rfl).1.2.2.1
    have a₁ := (hs t ht).1.2.2.1
    have hjs : Integrable (fun p : ℝ × Vel => drag e n p.2 * hardQ (power γ b) (f p.1) p.2) ((volume.restrict (Ioc 0 t)).prod volume) :=
      hj.bdd_mul (c := (n:ℝ)+1) ((drag_meas e n).comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun p => drag_bdd he n _)
    have h₁ : (∫ v, drag e n v * f t v) - (∫ v, drag e n v * f 0 v) = ∫ s in Ioc 0 t, ∫ v, drag e n v * hardQ (power γ b) (f s) v := by
      rw [← integral_sub (bounded_int a₁ (drag_meas e n) (drag_bdd he n)) (bounded_int a₀ (drag_meas e n) (drag_bdd he n)),
        integral_integral_swap (f := fun s v => drag e n v * hardQ (power γ b) (f s) v) hjs]
      refine integral_congr_ae ?_
      filter_upwards [heq t ht] with v hv
      simp only [integral_const_mul]
      rw [← hv.2]
      ring
    rw [h₁]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs' => ?_
    exact (hard_test h (hs s hs'.1.le).1 (drag_meas e n) (drag_bdd he n)).2
  have hsm (n : ℕ) : AEStronglyMeasurable (fun s => δ n s / 2) (volume.restrict (Ioc 0 t)) := by
    have hm : Measurable fun x : ℝ × Vel => drag e n x.2 * hardQ (power γ b) (f x.1) x.2 :=
      ((drag_meas e n).comp measurable_snd).mul (hard_meas (γ := γ) h.meas hfm)
    refine (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
    exact (hard_test h (hs s hs'.1.le).1 (drag_meas e n) (drag_bdd he n)).2
  have hR : Tendsto (fun n => ∫ s in Ioc 0 t, δ n s / 2) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 t)) (F := fun n s => δ n s / 2) (f := fun _ => 0)
      (fun _ => 4 * (4*A*M^2)) hsm (integrable_const _) (fun n => by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
        rw [norm_div,Real.norm_eq_abs,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        exact (div_le_self (abs_nonneg _) (by norm_num)).trans (hδb n s hs'.1.le)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
        have := (hδl s hs'.1.le).div_const 2
        rwa [zero_div] at this)
    simpa using this
  have hL {g : Density} (hg : Admissible g) : Tendsto (fun n => ∫ v, drag e n v * g v) atTop (𝓝 (inner ℝ (momentum g) e)) := by
    rw [(momentum_component hg e).2]
    refine tendsto_integral_of_dominated_convergence (fun v => ‖v‖ * g v) (fun n => ((drag_meas e n).mul hg.1).aestronglyMeasurable)
      (first_int hg) (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => (drag_limit e v).mul_const _)
    change ‖drag e n v * g v‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (hg.2.1 v)]
    exact mul_le_mul_of_nonneg_right (drag_le he n v) (hg.2.1 v)
  have h₁ := tendsto_nhds_unique (((hL (hs t ht).1).sub (hL (hs 0 le_rfl).1)).congr hstep) hR
  linarith

/-- Conservative solutions have the constant energy that the published theorems suppose. -/
theorem kept_free (h : Ample γ b A) {f₀ : Density} (h0 : ProbState f₀) {f : Path} (hf : conservative (power γ b) f₀ f) :
    Kept γ b f₀ f := ⟨hf,energy_fixed h h0 hf⟩

end Kinetic.Kac.Free
end
