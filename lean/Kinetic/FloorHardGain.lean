module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacHardEnergy
public import Kinetic.RadialCoordinates
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Floor
open Weak Kac.Hard

variable {γ A E : ℝ} {b : ℝ → ℝ} {g f₀ : Density} {f : Path}

/-- The gain of the collision operator. -/
def gain (γ : ℝ) (b : ℝ → ℝ) (u : Density) (v : Vel) : ℝ≥0∞ :=
  ∫⁻ p : Vel × Direction, ENNReal.ofReal (back γ b u (meet (v,p))) ∂((volume : Measure Vel).prod sphereLaw)

/-- The gain does not see null sets. -/
theorem gain_congr {u w : Density} (h : u =ᵐ[volume] w) : ∀ᵐ v, gain γ b u v = gain γ b w v := by
  let := sphere_prob
  have h₁ := meet_preserving.quasiMeasurePreserving.ae (Radial.collision_congr h)
  filter_upwards [Measure.ae_ae_of_ae_prod h₁] with v hv
  refine lintegral_congr_ae ?_
  filter_upwards [hv] with p hp
  simp only [back,hp.2]

theorem speed_split (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (v w : Vel) : ‖v-w‖ ^ γ ≤ (1+‖v‖)*(1+‖w‖) := by
  have h₁ : ‖v-w‖ ^ γ ≤ 1 + ‖v-w‖ := by
    rcases le_total ‖v-w‖ 1 with h|h
    · linarith [Real.rpow_le_one (norm_nonneg (v-w)) h h0,norm_nonneg (v-w)]
    · have := Real.rpow_le_rpow_of_exponent_le h h1
      rw [Real.rpow_one] at this
      linarith
  have h₂ := norm_sub_le v w
  nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg w)]

/-- The operator is at least the gain minus the largest loss. -/
theorem hard_lower (h : Cap γ b A) (hg : Admissible g) (hm : mass g = 1) (hE : energy g ≤ E) :
    ∀ᵐ v, ∀ q : ℝ, 0 ≤ q → ENNReal.ofReal q ≤ gain γ b g v → q - A*(2+E)*(1+‖v‖)*g v ≤ hardQ (power γ b) g v := by
  let := sphere_prob
  have i₁ := (collision_move (back_int h hg)).1.prod_right_ae
  have i₂ := (collision_move (forth_int h hg)).1.prod_right_ae
  filter_upwards [i₁,i₂] with v a₁ a₂ q hq hle
  have e₁ : hardQ (power γ b) g v = (∫ p, back γ b g (meet (v,p)) ∂((volume : Measure Vel).prod sphereLaw)) -
      ∫ p, forth γ b g (meet (v,p)) ∂((volume : Measure Vel).prod sphereLaw) := by
    rw [← integral_sub a₁ a₂]
    exact integral_congr_ae (ae_of_all _ fun p => meet_integrand γ b g (v,p))
  have e₂ : q ≤ ∫ p, back γ b g (meet (v,p)) ∂((volume : Measure Vel).prod sphereLaw) := by
    have h₁ := ofReal_integral_eq_lintegral_ofReal a₁ (ae_of_all _ fun p => back_nn hg _)
    have h₂ : gain γ b g v = ENNReal.ofReal (∫ p, back γ b g (meet (v,p)) ∂((volume : Measure Vel).prod sphereLaw)) := h₁.symm
    rw [h₂] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun p => back_nn hg _)).mp hle
  have hi : Integrable (fun w => (1+‖w‖)*g w) := by
    refine (hg.2.2.1.const_mul 2 |>.add hg.2.2.2).mono' ((by fun_prop : Measurable fun w : Vel => 1+‖w‖).mul hg.1).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hg.2.1 w))]
    change _ ≤ 2*g w + ‖w‖^2*g w
    nlinarith [hg.2.1 w,sq_nonneg (‖w‖-1),mul_nonneg (sq_nonneg (‖w‖-1)) (hg.2.1 w)]
  have hib : (∫ w, (1+‖w‖)*g w) ≤ 2+E := by
    calc _ ≤ ∫ w, (2*g w + ‖w‖^2*g w) := by
          refine integral_mono hi (hg.2.2.1.const_mul 2 |>.add hg.2.2.2) fun w => ?_
          change (1+‖w‖)*g w ≤ 2*g w + ‖w‖^2*g w
          nlinarith [hg.2.1 w,mul_nonneg (sq_nonneg (‖w‖-1)) (hg.2.1 w)]
      _ = 2*mass g + energy g := by
          rw [integral_add (hg.2.2.1.const_mul 2) hg.2.2.2,integral_const_mul]
          rfl
      _ ≤ _ := by rw [hm]; linarith
  have e₃ : (∫ p, forth γ b g (meet (v,p)) ∂((volume : Measure Vel).prod sphereLaw)) ≤ A*(2+E)*(1+‖v‖)*g v := by
    have h₁ (p : Vel × Direction) : forth γ b g (meet (v,p)) ≤ (A*(1+‖v‖)*g v)*((1+‖p.1‖)*g p.1) := by
      have h₂ : forth γ b g (meet (v,p)) = ‖v-p.1‖^γ * max 0 (b (angle (v-p.1) p.2)) * (g v*g p.1) := by
        have a₁ : (1/2:ℝ) • (v+p.1) + (1/2:ℝ) • (v-p.1) = v := by module
        have a₂ : (1/2:ℝ) • (v+p.1) - (1/2:ℝ) • (v-p.1) = p.1 := by module
        change _ * (g ((1/2:ℝ) • (v+p.1) + (1/2:ℝ) • (v-p.1)) * g ((1/2:ℝ) • (v+p.1) - (1/2:ℝ) • (v-p.1))) = _
        rw [a₁,a₂]
        rfl
      rw [h₂]
      calc _ ≤ ((1+‖v‖)*(1+‖p.1‖))*A*(g v*g p.1) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hg.2.1 _) (hg.2.1 _))
            exact mul_le_mul (speed_split h.lo h.hi v p.1) (h.top _ ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩) (le_max_left _ _) (by positivity)
        _ = _ := by ring
    have h₃ : Integrable (fun p : Vel × Direction => (A*(1+‖v‖)*g v)*((1+‖p.1‖)*g p.1)) ((volume : Measure Vel).prod sphereLaw) :=
      (hi.comp_fst sphereLaw).const_mul _
    refine (integral_mono a₂ h₃ h₁).trans ?_
    rw [integral_const_mul,integral_fun_fst (fun w : Vel => (1+‖w‖)*g w)]
    simp only [probReal_univ,one_smul]
    have h₄ : 0 ≤ A*(1+‖v‖)*g v := mul_nonneg (mul_nonneg h.nn (by positivity)) (hg.2.1 v)
    calc _ ≤ A*(1+‖v‖)*g v*(2+E) := mul_le_mul_of_nonneg_left hib h₄
      _ = _ := by ring
  rw [e₁]
  linarith

theorem smooth_ac {u : ℝ → ℝ} (h : ContDiff ℝ 1 u) (s t : ℝ) : AbsolutelyContinuousOnInterval u s t := by
  have h' : ContDiffOn ℝ 1 u (uIcc s t) := h.contDiffOn
  apply h'.absolutelyContinuousOnInterval <;> norm_num

/-- A linear differential inequality. -/
theorem grow {y q : ℝ → ℝ} {s t K a : ℝ} (hst : s ≤ t) (hq : IntegrableOn q (Ioc s t))
    (hy : ∀ x ∈ Icc s t, y x = y s + ∫ τ in Ioc s x, q τ) (hl : ∀ᵐ τ ∂volume.restrict (Ioc s t), a - K*y τ ≤ q τ)
    (ha : 0 ≤ a) (hK : 0 ≤ K) : Real.exp (-K*(t-s))*(y s + (t-s)*a) ≤ y t := by
  let G (x : ℝ) := ∫ τ in s..x, q τ
  have hi : IntervalIntegrable q volume s t := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr hq
  have hG : AbsolutelyContinuousOnInterval G s t := hi.absolutelyContinuousOnInterval_intervalIntegral (c := s) (by simp)
  have hyG (x : ℝ) (hx : x ∈ Icc s t) : y x = y s + G x := by
    rw [hy x hx]
    simp only [G,intervalIntegral.integral_of_le hx.1]
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => y s) s t :=
    smooth_ac contDiff_const s t
  have he : AbsolutelyContinuousOnInterval (fun x : ℝ => Real.exp (K*(x-s))) s t := by
    exact smooth_ac (by fun_prop) s t
  have hz := he.fun_mul (hc.add hG)
  have hd := hi.ae_hasDerivAt_integral
  rw [uIcc_of_le hst] at hd
  have hzd : ∀ᵐ x ∂volume.restrict (Ioc s t), a ≤ deriv (fun x => Real.exp (K*(x-s))*((fun _ : ℝ => y s) + G) x) x := by
    filter_upwards [ae_restrict_of_ae hd,hl,ae_restrict_mem measurableSet_Ioc] with x h₁ h₂ hx
    have hx' := Ioc_subset_Icc_self hx
    have d₁ : HasDerivAt G (q x) x := h₁ hx' s ⟨le_rfl,hst⟩
    have d₂ : HasDerivAt (fun x : ℝ => Real.exp (K*(x-s))) (Real.exp (K*(x-s))*K) x := by
      simpa only [mul_one] using (((hasDerivAt_id' x).sub_const s).const_mul K).exp
    have d₃ := d₂.mul (d₁.const_add (y s))
    have e : (fun x => Real.exp (K*(x-s))*((fun _ : ℝ => y s) + G) x) = (fun x : ℝ => Real.exp (K*(x-s))) * fun x => y s + G x := rfl
    rw [e,d₃.deriv,← hyG x hx']
    have h₃ : 1 ≤ Real.exp (K*(x-s)) := Real.one_le_exp (mul_nonneg hK (by linarith [hx.1]))
    have h₄ : a ≤ K*y x + q x := by linarith
    calc a ≤ Real.exp (K*(x-s))*a := le_mul_of_one_le_left ha h₃
      _ ≤ Real.exp (K*(x-s))*(K*y x + q x) := mul_le_mul_of_nonneg_left h₄ (Real.exp_pos _).le
      _ = _ := by ring
  have hzi := hz.intervalIntegrable_deriv
  have h₅ := hz.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hst] at h₅
  have h₆ : (t-s)*a ≤ ∫ x in Ioc s t, deriv (fun x => Real.exp (K*(x-s))*((fun _ : ℝ => y s) + G) x) x := by
    have h₇ : (∫ _ in Ioc s t, a) = (t-s)*a := by
      rw [setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith)]
    rw [← h₇]
    exact integral_mono_ae (integrable_const a) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hzi) hzd
  rw [h₅] at h₆
  have h₈ : ((fun _ : ℝ => y s) + G) t = y t := (hyG t ⟨hst,le_rfl⟩).symm
  have h₉ : ((fun _ : ℝ => y s) + G) s = y s := (hyG s ⟨le_rfl,hst⟩).symm
  rw [h₈,h₉,sub_self,mul_zero,Real.exp_zero,one_mul] at h₆
  have h₁₀ : Real.exp (-K*(t-s))*Real.exp (K*(t-s)) = 1 := by
    rw [← Real.exp_add]
    simp
  calc _ ≤ Real.exp (-K*(t-s))*(Real.exp (K*(t-s))*y t) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = y t := by rw [← mul_assoc,h₁₀,one_mul]

/-- The states of a solution. -/
theorem sol_state (h0 : ProbState f₀) (hf : conservative (power γ b) f₀ f) {t : ℝ} (ht : 0 ≤ t) :
    Admissible (f t) ∧ mass (f t) = 1 ∧ energy (f t) ≤ energy f₀ :=
  ⟨(hf.2.2.1 t ht).1,(hf.2.2.1 t ht).2.1,(hf.2.2.1 t ht).2.2.1⟩

/-- The constant of the loss. -/
def lossRate (A : ℝ) (f₀ : Density) (ρ : ℝ) : ℝ := A*(2+energy f₀)*(1+ρ)

theorem lossRate_nn (h : Cap γ b A) (h0 : ProbState f₀) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ lossRate A f₀ ρ :=
  mul_nonneg (mul_nonneg h.nn (by linarith [energy_nn h0.1])) (by linarith)

/-- Duhamel's formula as a lower bound: what was there decays at most exponentially, and the gain is added. -/
theorem duhamel (h : Cap γ b A) (h0 : ProbState f₀) (hf : conservative (power γ b) f₀ f) {ρ s t : ℝ} (hρ : 0 ≤ ρ)
    (hs : 0 ≤ s) (hst : s ≤ t) {q : Density} (hqm : Measurable q) (hq0 : ∀ v, 0 ≤ q v)
    (hqi : IntegrableOn q (Metric.closedBall 0 ρ))
    (hq : ∀ τ ∈ Ioc s t, ∀ᵐ v, ‖v‖ ≤ ρ → ENNReal.ofReal (q v) ≤ gain γ b (f τ) v) :
    ∀ᵐ v, ‖v‖ ≤ ρ → Real.exp (-lossRate A f₀ ρ*(t-s))*(f s v + (t-s)*q v) ≤ f t v := by
  let K := lossRate A f₀ ρ
  have hK : 0 ≤ K := lossRate_nn h h0 hρ
  let B : Set Vel := Metric.closedBall 0 ρ
  have hB : MeasurableSet B := measurableSet_closedBall
  let M := 1 + energy f₀
  have hst' (x : ℝ) (hx : x ≥ 0) : Admissible (f x) ∧ mass (f x) + energy (f x) ≤ M := by
    obtain ⟨a₁,a₂,a₃⟩ := sol_state h0 hf hx
    exact ⟨a₁,by rw [a₂]; linarith⟩
  have ht0 := hs.trans hst
  have key : ∀ S : Set Vel, MeasurableSet S → S ⊆ B →
      (∫ v in S, Real.exp (-K*(t-s))*(f s v + (t-s)*q v)) ≤ ∫ v in S, f t v := by
    intro S hS hSB
    let y (x : ℝ) := ∫ v in S, f x v
    let Q (x : ℝ) := ∫ v in S, hardQ (power γ b) (f x) v
    have hj := hard_path h hf.2.1 hst' t
    have hjS : Integrable (fun p : ℝ × Vel => hardQ (power γ b) (f p.1) p.2) ((volume.restrict (Ioc 0 t)).prod (volume.restrict S)) := by
      have := hj.mono_measure (Measure.prod_mono (le_refl (volume.restrict (Ioc 0 t))) (Measure.restrict_le_self (μ := (volume : Measure Vel)) (s := S)))
      exact this
    have hQi : IntegrableOn Q (Ioc 0 t) := hjS.integral_prod_left
    have hfi (x : ℝ) (hx : 0 ≤ x) : IntegrableOn (f x) S := (hst' x hx).1.2.2.1.integrableOn
    have hy0 (x : ℝ) (hx : x ∈ Icc 0 t) : y x - y 0 = ∫ τ in Ioc 0 x, Q τ := by
      have hjx : Integrable (fun p : ℝ × Vel => hardQ (power γ b) (f p.1) p.2) ((volume.restrict (Ioc 0 x)).prod (volume.restrict S)) :=
        hjS.mono_measure (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl hx.2) le_rfl) le_rfl)
      simp only [y,Q]
      rw [← integral_sub (hfi x hx.1) (hfi 0 le_rfl),integral_integral_swap (f := fun τ v => hardQ (power γ b) (f τ) v) hjx]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (hf.2.2.2 x hx.1)] with v hv
      exact hv.2
    have hy (x : ℝ) (hx : x ∈ Icc s t) : y x = y s + ∫ τ in Ioc s x, Q τ := by
      have h₁ := hy0 x ⟨hs.trans hx.1,hx.2⟩
      have h₂ := hy0 s ⟨hs,hst⟩
      have h₃ : (∫ τ in Ioc 0 x, Q τ) = (∫ τ in Ioc 0 s, Q τ) + ∫ τ in Ioc s x, Q τ := by
        rw [← Ioc_union_Ioc_eq_Ioc hs hx.1]
        exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hQi.mono_set (Ioc_subset_Ioc le_rfl hst))
          (hQi.mono_set (Ioc_subset_Ioc hs hx.2))
      linarith
    have hqS : IntegrableOn q S := hqi.mono_set hSB
    have hlow : ∀ᵐ τ ∂volume.restrict (Ioc s t), (∫ v in S, q v) - K*y τ ≤ Q τ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτ0 : 0 ≤ τ := hs.trans hτ.1.le
      obtain ⟨a₁,a₂,a₃⟩ := sol_state h0 hf hτ0
      have hm := hard_facts h a₁ le_rfl
      simp only [y]
      rw [← integral_const_mul,← integral_sub hqS ((hfi τ hτ0).const_mul K)]
      refine integral_mono_ae (hqS.sub ((hfi τ hτ0).const_mul K)) hm.2.1.integrableOn ?_
      filter_upwards [ae_restrict_of_ae (hard_lower h a₁ a₂ a₃),ae_restrict_of_ae (hq τ hτ),ae_restrict_mem hS] with v b₁ b₂ hv
      have hvρ : ‖v‖ ≤ ρ := mem_closedBall_zero_iff.mp (hSB hv)
      have b₃ := b₁ (q v) (hq0 v) (b₂ hvρ)
      have b₄ : A*(2+energy f₀)*(1+‖v‖)*f τ v ≤ K*f τ v := by
        refine mul_le_mul_of_nonneg_right ?_ (a₁.2.1 v)
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h.nn (by linarith [energy_nn h0.1]))
      change q v - K*f τ v ≤ _
      linarith
    have := grow hst (hQi.mono_set (Ioc_subset_Ioc hs le_rfl)) hy hlow (setIntegral_nonneg hS fun v _ => hq0 v) hK
    refine le_trans (le_of_eq ?_) this
    rw [integral_const_mul,integral_add (hfi s hs) (hqS.const_mul _),integral_const_mul]
  have h₁ : ∀ᵐ v ∂volume.restrict B, Real.exp (-K*(t-s))*(f s v + (t-s)*q v) ≤ f t v := by
    refine ae_le_of_forall_setIntegral_le ?_ (hst' t ht0).1.2.2.1.integrableOn fun S hS _ => ?_
    · exact (((hst' s hs).1.2.2.1.integrableOn).add (hqi.const_mul _)).const_mul _
    · rw [Measure.restrict_restrict hS]
      exact key _ (hS.inter hB) inter_subset_right
  rw [ae_restrict_iff' hB] at h₁
  filter_upwards [h₁] with v hv hvρ
  exact hv (mem_closedBall_zero_iff.mpr hvρ)

end Kinetic.Kac.Floor
end
