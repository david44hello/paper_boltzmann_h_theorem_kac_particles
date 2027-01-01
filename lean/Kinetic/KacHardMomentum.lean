module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacHardEnergy
public import Kinetic.KacHardCited

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Hard
open Weak

variable {γ A : ℝ} {b : ℝ → ℝ}

/-- One component of the velocity, cut off to a bounded function. -/
def drag (e : Vel) (n : ℕ) (v : Vel) : ℝ := inner ℝ v e / (1 + ‖v‖^2/((n:ℝ)+1))

theorem drag_meas (e : Vel) (n : ℕ) : Measurable (drag e n) := by
  unfold drag
  fun_prop

theorem drag_le {e : Vel} (he : ‖e‖ ≤ 1) (n : ℕ) (v : Vel) : |drag e n v| ≤ ‖v‖ := by
  have h₁ : (1:ℝ) ≤ 1 + ‖v‖^2/((n:ℝ)+1) := by linarith [show 0 ≤ ‖v‖^2/((n:ℝ)+1) by positivity]
  unfold drag
  rw [abs_div,abs_of_pos (by linarith : (0:ℝ) < 1 + ‖v‖^2/((n:ℝ)+1))]
  refine (div_le_self (abs_nonneg _) h₁).trans ((abs_real_inner_le_norm _ _).trans ?_)
  exact mul_le_of_le_one_right (norm_nonneg _) he

theorem drag_bdd {e : Vel} (he : ‖e‖ ≤ 1) (n : ℕ) (v : Vel) : |drag e n v| ≤ (n:ℝ)+1 := by
  have hR : (0:ℝ) < (n:ℝ)+1 := by positivity
  have h₁ : (0:ℝ) < 1 + ‖v‖^2/((n:ℝ)+1) := by positivity
  have h₂ : |inner ℝ v e| ≤ ‖v‖ := (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) he)
  unfold drag
  rw [abs_div,abs_of_pos h₁,div_le_iff₀ h₁,mul_add,mul_div_cancel₀ _ hR.ne',mul_one]
  nlinarith [sq_nonneg (‖v‖-1),(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem drag_limit (e v : Vel) : Tendsto (fun n => drag e n v) atTop (𝓝 (inner ℝ v e)) := by
  have h₁ : Tendsto (fun n : ℕ => ‖v‖^2/((n:ℝ)+1)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) _
  have h₂ := (tendsto_const_nhds (x := inner ℝ v e)).div (h₁.const_add 1) (by norm_num)
  rw [add_zero,div_one] at h₂
  exact h₂

theorem drag_jump (e : Vel) (z : Collision) : Tendsto (fun n => jump (drag e n) z) atTop (𝓝 0) := by
  have h := ((drag_limit e (z.1.1 + (1/2:ℝ) • (‖z.1.2‖ • z.2.val))).add (drag_limit e (z.1.1 - (1/2:ℝ) • (‖z.1.2‖ • z.2.val)))).sub
    ((drag_limit e (z.1.1 + (1/2:ℝ) • z.1.2)).add (drag_limit e (z.1.1 - (1/2:ℝ) • z.1.2)))
  have e₀ : inner ℝ (z.1.1 + (1/2:ℝ) • (‖z.1.2‖ • z.2.val)) e + inner ℝ (z.1.1 - (1/2:ℝ) • (‖z.1.2‖ • z.2.val)) e -
      (inner ℝ (z.1.1 + (1/2:ℝ) • z.1.2) e + inner ℝ (z.1.1 - (1/2:ℝ) • z.1.2) e) = 0 := by
    simp only [inner_add_left,inner_sub_left]
    ring
  rw [e₀] at h
  exact h

theorem drag_weight (h : Cap γ b A) {g : Density} (hg : Admissible g) {e : Vel} (he : ‖e‖ ≤ 1) (n : ℕ) (z : Collision) :
    |forth γ b g z * jump (drag e n) z| ≤ 4 * thick A g z.1 := by
  let a := ‖z.1.1 + (1/2:ℝ) • z.1.2‖
  let c := ‖z.1.1 - (1/2:ℝ) • z.1.2‖
  let s := a + c
  have ha : 0 ≤ a := norm_nonneg _
  have hc : 0 ≤ c := norm_nonneg _
  have hk : ‖z.1.2‖ ≤ s := by
    calc ‖z.1.2‖ = ‖(z.1.1 + (1/2:ℝ) • z.1.2) - (z.1.1 - (1/2:ℝ) • z.1.2)‖ := by congr 1; module
      _ ≤ _ := norm_sub_le _ _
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
  have hp : ‖z.1.2‖^γ ≤ 1 + s := by
    refine le_trans ?_ (add_le_add le_rfl hk)
    rcases le_total ‖z.1.2‖ 1 with h'|h'
    · linarith [Real.rpow_le_one (norm_nonneg z.1.2) h' h.lo,norm_nonneg z.1.2]
    · have := Real.rpow_le_rpow_of_exponent_le h' h.hi
      rw [Real.rpow_one] at this
      linarith
  have hB : 0 ≤ binaryDensity g z.1 := binary_nn hg z.1
  have hf : forth γ b g z ≤ A * (1+s) * binaryDensity g z.1 := by
    refine mul_le_mul_of_nonneg_right ?_ hB
    change ‖z.1.2‖^γ * max 0 (b (angle z.1.2 z.2)) ≤ _
    rw [mul_comm]
    exact mul_le_mul (h.top _ ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩) hp (Real.rpow_nonneg (norm_nonneg _) _) h.nn
  have hs : (1+s)*s ≤ 4*((1+a^2)*(1+c^2)) := by
    have h₁ : (1+a)^2 ≤ 2*(1+a^2) := by nlinarith [sq_nonneg (a-1)]
    have h₂ : (1+c)^2 ≤ 2*(1+c^2) := by nlinarith [sq_nonneg (c-1)]
    have h₃ : (1+s)*s ≤ ((1+a)*(1+c))^2 := by simp only [s]; nlinarith [mul_nonneg ha hc,mul_nonneg (mul_nonneg ha hc) ha,mul_nonneg (mul_nonneg ha hc) hc,sq_nonneg (a*c)]
    calc _ ≤ (1+a)^2*(1+c)^2 := h₃.trans (le_of_eq (mul_pow _ _ _))
      _ ≤ (2*(1+a^2))*(2*(1+c^2)) := mul_le_mul h₁ h₂ (by positivity) (by positivity)
      _ = _ := by ring
  rw [abs_mul,abs_of_nonneg (forth_nn hg z)]
  calc _ ≤ (A * (1+s) * binaryDensity g z.1) * (4*s) := mul_le_mul hf hj (abs_nonneg _) (by have := h.nn; positivity)
    _ = 4 * (A * ((1+s)*s) * binaryDensity g z.1) := by ring
    _ ≤ 4 * (A * (4*((1+a^2)*(1+c^2))) * binaryDensity g z.1) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs h.nn) hB) (by norm_num)
    _ = _ := rfl

theorem momentum_component {g : Density} (hg : Admissible g) (e : Vel) :
    Integrable (fun v => inner ℝ v e * g v) ∧ inner ℝ (momentum g) e = ∫ v, inner ℝ v e * g v := by
  have hi : Integrable fun v => g v • v := by
    refine (first_int hg).mono' (hg.1.smul measurable_id).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [norm_smul,Real.norm_of_nonneg (hg.2.1 v),mul_comm]
  have h₁ (v : Vel) : inner ℝ (g v • v) e = inner ℝ v e * g v := by rw [real_inner_smul_left,mul_comm]
  have h₂ := (innerSL ℝ e).integral_comp_comm hi
  have h₃ := (innerSL ℝ e).integrable_comp hi
  constructor
  · refine h₃.congr (ae_of_all _ fun v => ?_)
    change inner ℝ e (g v • v) = _
    rw [real_inner_comm]
    exact h₁ v
  · rw [real_inner_comm]
    refine h₂.symm.trans (integral_congr_ae (ae_of_all _ fun v => ?_))
    change inner ℝ e (g v • v) = _
    rw [real_inner_comm]
    exact h₁ v

/-- The momentum of a conservative solution is constant. -/
theorem momentum_fixed (h : Cap γ b A) {f₀ : Density} (h0 : ProbState f₀) {f : Path} (hf : conservative (power γ b) f₀ f) :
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
  have hT (s : ℝ) (hs0 : 0 ≤ s) : Integrable (fun z : Collision => 4 * thick A (f s) z.1) collisionLaw ∧
      (∫ z : Collision, 4 * thick A (f s) z.1 ∂collisionLaw) ≤ 4 * (4*A*M^2) := by
    obtain ⟨a₁,a₂⟩ := hs s hs0
    obtain ⟨t₁,t₂⟩ := thick_facts a₁ h.nn a₂
    refine ⟨(t₁.comp_fst sphereLaw).const_mul 4,?_⟩
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    change (∫ z : Pair × Direction, thick A (f s) z.1 ∂(volume : Measure Pair).prod sphereLaw) ≤ _
    rw [integral_fun_fst]
    simpa using t₂
  have hδb (n : ℕ) (s : ℝ) (hs0 : 0 ≤ s) : |δ n s| ≤ 4 * (4*A*M^2) := by
    refine le_trans ?_ (hT s hs0).2
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hT s hs0).1 (ae_of_all _ (drag_weight h (hs s hs0).1 he n))
  have hδl (s : ℝ) (hs0 : 0 ≤ s) : Tendsto (fun n => δ n s) atTop (𝓝 0) := by
    rw [← integral_zero Collision ℝ (μ := collisionLaw)]
    refine tendsto_integral_of_dominated_convergence _ (fun n => ((forth_meas h.meas (hs s hs0).1.1).mul
      (jump_measurable (drag_meas e n))).aestronglyMeasurable) (hT s hs0).1
      (fun n => ae_of_all _ (drag_weight h (hs s hs0).1 he n)) (ae_of_all _ fun z => ?_)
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
theorem kept_of (h : Cap γ b A) {f₀ : Density} (h0 : ProbState f₀) {f : Path} (hf : conservative (power γ b) f₀ f) :
    Kept γ b f₀ f := ⟨hf,energy_fixed h h0 hf⟩

end Kinetic.Kac.Hard
end
