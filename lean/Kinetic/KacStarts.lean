module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacCore
public import Kinetic.KacLawSpan
public import Kinetic.KacMarg

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
open Tail
variable {n : ℕ} {u : Vel} {θ : ℝ}

/-! ### The entropy per particle and the relative entropy per particle -/

/-- The mean of the logarithm of a density per particle. -/
def tilt (g : Density) (Q : Law (n+2)) : ℝ := (∫ V, Q V * ∑ i, Real.log (g (V i))) / ((n+2 : ℕ) : ℝ)

/-- The mean velocity per particle in one direction. -/
def drift (u : Vel) (Q : Law (n+2)) : ℝ := (∫ V, Q V * inner ℝ (∑ i, V i) u) / ((n+2 : ℕ) : ℝ)

theorem log_level (hθ : 0 < θ) (V : State (n+2)) : (∑ i, Real.log (maxwellian 1 u θ (V i))) =
    ((n+2 : ℕ) : ℝ) * Real.log (1 * (2 * Real.pi * θ) ^ (-3/2 : ℝ)) -
      ((∑ i, ‖V i‖^2) - 2 * inner ℝ (∑ i, V i) u + ((n+2 : ℕ) : ℝ) * ‖u‖^2) / (2*θ) := by
  have h (i : Fin (n+2)) : Real.log (maxwellian 1 u θ (V i)) = Real.log (1 * (2 * Real.pi * θ) ^ (-3/2 : ℝ)) -
      (‖V i‖^2 - 2 * inner ℝ (V i) u + ‖u‖^2)/(2*θ) := by
    rw [maxwell_log u one_pos hθ,norm_sub_sq_real]
  simp_rw [h]
  rw [Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,sum_inner]
  simp

theorem log_tensor (hθ : 0 < θ) (V : State (n+2)) : Real.log (tensor (maxwellian 1 u θ) (n+2) V) =
    ∑ i, Real.log (maxwellian 1 u θ (V i)) := by
  unfold tensor
  exact Real.log_prod fun i _ => (maxwell_pos u one_pos hθ _).ne'

theorem drift_point (u : Vel) (V : State (n+2)) : |inner ℝ (∑ i, V i) u| ≤ (∑ i, ‖V i‖^2) + ((n+2 : ℕ) : ℝ) * ‖u‖^2 := by
  rw [sum_inner]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (i : Fin (n+2)) : |inner ℝ (V i) u| ≤ ‖V i‖^2 + ‖u‖^2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    nlinarith [sq_nonneg (‖V i‖-‖u‖),sq_nonneg (‖V i‖+‖u‖)]
  refine (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib]
  simp

theorem energy_meas : Measurable (fun V : State (n+2) => ∑ i, ‖V i‖^2) := by fun_prop
theorem drift_meas (u : Vel) : Measurable (fun V : State (n+2) => inner ℝ (∑ i, V i) u) := by fun_prop

section one
variable {Q : Law (n+2)} (hQ : SymmetricProb Q) (hE : Integrable (fun V => (∑ i, ‖V i‖^2) * Q V))
include hQ hE

theorem drift_int (u : Vel) : Integrable (fun V => Q V * inner ℝ (∑ i, V i) u) := by
  refine (hE.add (hQ.2.2.1.const_mul (((n+2 : ℕ) : ℝ) * ‖u‖^2))).mono' (hQ.1.mul (drift_meas u)).aestronglyMeasurable
    (ae_of_all _ fun V => ?_)
  rw [norm_mul,Real.norm_of_nonneg (hQ.2.1 V),Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (drift_point u V) (hQ.2.1 V)).trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  ring

/-- The mean of the logarithm in terms of the energy and the mean velocity. -/
theorem tilt_formula (hθ : 0 < θ) : Integrable (fun V => Q V * ∑ i, Real.log (maxwellian 1 u θ (V i))) ∧
    tilt (maxwellian 1 u θ) Q = Real.log (1 * (2 * Real.pi * θ) ^ (-3/2 : ℝ)) -
      (energyN Q - 2 * drift u Q + ‖u‖^2) / (2*θ) := by
  let a := Real.log (1 * (2 * Real.pi * θ) ^ (-3/2 : ℝ))
  let N : ℝ := ((n+2 : ℕ) : ℝ)
  have hN : N ≠ 0 := (number_pos n).ne'
  have hd := drift_int hQ hE u
  have e : (fun V => Q V * ∑ i, Real.log (maxwellian 1 u θ (V i))) = fun V => (N*a - N*‖u‖^2/(2*θ)) * Q V -
      ((∑ i, ‖V i‖^2) * Q V)/(2*θ) + (Q V * inner ℝ (∑ i, V i) u)*(1/θ) := by
    funext V
    rw [log_level hθ]
    simp only [a,N]
    field_simp
    ring
  have h₁ := hQ.2.2.1.const_mul (N*a - N*‖u‖^2/(2*θ))
  have h₂ := hE.div_const (2*θ)
  have h₃ := hd.mul_const (1/θ)
  refine ⟨by rw [e]; exact (h₁.sub h₂).add h₃,?_⟩
  have h₄ : (∫ V, Q V * ∑ i, Real.log (maxwellian 1 u θ (V i))) = (N*a - N*‖u‖^2/(2*θ)) -
      (∫ V, (∑ i, ‖V i‖^2) * Q V)/(2*θ) + (∫ V, Q V * inner ℝ (∑ i, V i) u)*(1/θ) := by
    rw [e]
    have h₅ : Integrable (fun V => (N*a - N*‖u‖^2/(2*θ)) * Q V - ((∑ i, ‖V i‖^2) * Q V)/(2*θ)) := h₁.sub h₂
    rw [integral_add h₅ h₃,integral_sub h₁ h₂,integral_const_mul,integral_div,integral_mul_const,hQ.2.2.2.1,mul_one]
  unfold tilt energyN drift
  rw [h₄]
  change _/N = a - ((∫ V, (∑ i, ‖V i‖^2) * Q V)/N - 2*((∫ V, Q V * inner ℝ (∑ i, V i) u)/N) + ‖u‖^2)/(2*θ)
  field_simp
  ring

end one

/-- The relative entropy per particle is the entropy minus the mean of the logarithm. -/
theorem relative_formula (hθ : 0 < θ) {Q : Law (n+2)} (hQ : SymmetricProb Q) (hF : FiniteN Q) :
    relativeN Q (maxwellian 1 u θ) = ENNReal.ofReal (entropyN Q - tilt (maxwellian 1 u θ) Q) ∧
      0 ≤ entropyN Q - tilt (maxwellian 1 u θ) Q := by
  let G := tensor (maxwellian 1 u θ) (n+2)
  have hG (V) : 0 < G V := Flow.tensor_pos hθ V
  obtain ⟨g1,g2,g3⟩ := maxwell_state u hθ
  obtain ⟨Gi,G1,-⟩ := Marg.tensor_one g1.1 (fun v => (g3 v).le) g1.2.2.1 g2 (n+2)
  obtain ⟨h₁,-⟩ := tilt_formula (u := u) hQ hF.1 hθ
  have h₂ := hF.2
  have hN := number_pos n
  have e (V) : G V * InformationTheory.klFun (Q V / G V) =
      Q V * Real.log (Q V) - Q V * (∑ i, Real.log (maxwellian 1 u θ (V i))) + (G V - Q V) := by
    rw [Weak.scaled_kl (hG V) (hQ.2.1 V),← log_tensor hθ]
    ring
  have h₃ : Integrable (fun V => Q V * Real.log (Q V) - Q V * ∑ i, Real.log (maxwellian 1 u θ (V i))) := h₂.sub h₁
  have h₄ : Integrable (fun V => G V - Q V) := Gi.sub hQ.2.2.1
  have hI : (∫ V, G V * InformationTheory.klFun (Q V / G V)) = (∫ V, Q V * Real.log (Q V)) -
      ∫ V, Q V * ∑ i, Real.log (maxwellian 1 u θ (V i)) := by
    simp_rw [e]
    rw [integral_add h₃ h₄,integral_sub h₂ h₁,integral_sub Gi hQ.2.2.1,G1,hQ.2.2.2.1]
    ring
  have h0 (V) : 0 ≤ G V * InformationTheory.klFun (Q V / G V) :=
    mul_nonneg (hG V).le (InformationTheory.klFun_nonneg (div_nonneg (hQ.2.1 V) (hG V).le))
  have hi : Integrable (fun V => G V * InformationTheory.klFun (Q V / G V)) := by
    simp_rw [e]
    exact h₃.add h₄
  have hp (V) : relativePoint (Q V) (tensor (maxwellian 1 u θ) (n+2) V) =
      ENNReal.ofReal (G V * InformationTheory.klFun (Q V / G V)) := by rw [relativePoint,if_neg (hG V).ne']
  have hx : entropyN Q - tilt (maxwellian 1 u θ) Q = (∫ V, G V * InformationTheory.klFun (Q V / G V)) / ((n+2 : ℕ) : ℝ) := by
    rw [hI,sub_div]
    rfl
  refine ⟨?_,by rw [hx]; exact div_nonneg (integral_nonneg h0) hN.le⟩
  unfold relativeN
  simp_rw [hp]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0),hx,ENNReal.ofReal_div_of_pos hN,ENNReal.ofReal_natCast]

/-! ### What one system keeps -/

section herd
variable {B : Kernel} {g : Density} {P : ℝ → Law (n+2)}

theorem herd_map (h : Herd B g P) {t : ℝ} (ht : 0 ≤ t) : (lawOf (P t)).map Flow.inv = (lawOf (P 0)).map Flow.inv := by
  ext A hA
  have := h.same (A.indicator fun _ => 1) (measurable_const.indicator hA) t ht
  have e (F : Law (n+2)) : (∫⁻ V, A.indicator (fun _ => (1:ℝ≥0∞)) (∑ i, V i,∑ i, ‖V i‖^2) ∂lawOf F) =
      (lawOf F).map Flow.inv A := by
    rw [Measure.map_apply Flow.inv_meas hA,← lintegral_indicator_one (Flow.inv_meas hA)]
    rfl
  rwa [e,e] at this

theorem herd_mean (h : Herd B g P) {F : Vel × ℝ → ℝ} (hF : Measurable F) {t : ℝ} (ht : 0 ≤ t) :
    (∫ V, P t V * F (Flow.inv V)) = ∫ V, P 0 V * F (Flow.inv V) := by
  have hs (r : ℝ) (hr : 0 ≤ r) := h.sym r hr
  rw [← lawOf_integral (hs t ht).1 (hs t ht).2.1,← lawOf_integral (hs 0 le_rfl).1 (hs 0 le_rfl).2.1,
    ← integral_map Flow.inv_meas.aemeasurable hF.aestronglyMeasurable,herd_map h ht,
    integral_map Flow.inv_meas.aemeasurable hF.aestronglyMeasurable]

theorem energy_lintegral {Q : Law (n+2)} (hQ : SymmetricProb Q) :
    (∫⁻ V, ENNReal.ofReal (∑ i, ‖V i‖^2) ∂lawOf Q) = ∫⁻ V, ENNReal.ofReal ((∑ i, ‖V i‖^2) * Q V) := by
  unfold lawOf
  rw [lintegral_withDensity_eq_lintegral_mul _ hQ.1.ennreal_ofReal energy_meas.ennreal_ofReal]
  refine lintegral_congr fun V => ?_
  rw [Pi.mul_apply,mul_comm,← ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]

theorem herd_energy (h : Herd B g P) (h0 : Integrable (fun V => (∑ i, ‖V i‖^2) * P 0 V)) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun V => (∑ i, ‖V i‖^2) * P t V) ∧ energyN (P t) = energyN (P 0) := by
  have hn {Q : Law (n+2)} (hQ : SymmetricProb Q) (V) : 0 ≤ (∑ i, ‖V i‖^2) * Q V :=
    mul_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (hQ.2.1 V)
  have hS := h.sym t ht
  constructor
  · refine ⟨(energy_meas.mul hS.1).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (hn hS)),← energy_lintegral hS]
    have := h.same (fun x => ENNReal.ofReal x.2) (by fun_prop) t ht
    rw [this,energy_lintegral (h.sym 0 le_rfl)]
    exact h0.lintegral_lt_top
  · have := herd_mean h (F := fun x => x.2) measurable_snd ht
    unfold energyN
    congr 1
    simp_rw [mul_comm (∑ i, ‖(_ : State (n+2)) i‖^2)]
    exact this

theorem herd_tilt (hθ : 0 < θ) (h : Herd B g P) {t : ℝ} (ht : 0 ≤ t) :
    tilt (maxwellian 1 u θ) (P t) = tilt (maxwellian 1 u θ) (P 0) := by
  let F (x : Vel × ℝ) : ℝ := ((n+2 : ℕ) : ℝ) * Real.log (1 * (2 * Real.pi * θ) ^ (-3/2 : ℝ)) -
      (x.2 - 2 * inner ℝ x.1 u + ((n+2 : ℕ) : ℝ) * ‖u‖^2) / (2*θ)
  have hF : Measurable F := by unfold F; fun_prop
  have := herd_mean h hF ht
  unfold tilt
  simp_rw [log_level hθ]
  exact congrArg (· / ((n+2 : ℕ) : ℝ)) this

/-- The energy and the entropy stay finite. -/
theorem herd_finite (hθ : 0 < θ) (h : Herd B (maxwellian 1 u θ) P) (h0 : FiniteN (P 0)) {t : ℝ} (ht : 0 ≤ t) : FiniteN (P t) := by
  have hS := h.sym t ht
  have hE := (herd_energy h h0.1 ht).1
  refine ⟨hE,?_⟩
  let G := tensor (maxwellian 1 u θ) (n+2)
  have hG (V) : 0 < G V := Flow.tensor_pos hθ V
  have hGm : Measurable G := Flow.tensor_meas (Flow.maxwellian_meas 1 u θ) _
  obtain ⟨g1,g2,g3⟩ := maxwell_state u hθ
  obtain ⟨Gi,-,-⟩ := Marg.tensor_one g1.1 (fun v => (g3 v).le) g1.2.2.1 g2 (n+2)
  obtain ⟨h₁,-⟩ := tilt_formula (u := u) hS hE hθ
  have hK0 (V) : 0 ≤ G V * InformationTheory.klFun (P t V / G V) :=
    mul_nonneg (hG V).le (InformationTheory.klFun_nonneg (div_nonneg (hS.2.1 V) (hG V).le))
  have hKi : Integrable (fun V => G V * InformationTheory.klFun (P t V / G V)) := by
    refine ⟨(hGm.mul (InformationTheory.continuous_klFun.measurable.comp (hS.1.div hGm))).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hK0)]
    have hle : relativeN (P t) (maxwellian 1 u θ) < ⊤ := by
      refine (le_self_add.trans (h.drop 0 t le_rfl ht)).trans_lt ?_
      rw [(relative_formula hθ (h.sym 0 le_rfl) h0).1]
      exact ENNReal.ofReal_lt_top
    unfold relativeN at hle
    have hp (V) : relativePoint (P t V) (tensor (maxwellian 1 u θ) (n+2) V) =
        ENNReal.ofReal (G V * InformationTheory.klFun (P t V / G V)) := by rw [relativePoint,if_neg (hG V).ne']
    simp_rw [hp] at hle
    by_contra hne
    rw [not_lt,top_le_iff] at hne
    rw [hne,ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)] at hle
    exact lt_irrefl _ hle
  refine ((hKi.add h₁).sub (Gi.sub hS.2.2.1)).congr (ae_of_all _ fun V => ?_)
  change G V * InformationTheory.klFun (P t V / G V) + P t V * (∑ i, Real.log (maxwellian 1 u θ (V i))) -
    (G V - P t V) = _
  rw [Weak.scaled_kl (hG V) (hS.2.1 V),← log_tensor hθ]
  ring

end herd

/-! ### The initial states -/

/-- A real number cut at `-R` and `R`. -/
def clip (R x : ℝ) : ℝ := max (-R) (min x R)

theorem clip_bound {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clip R x| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩

theorem clip_same {R x : ℝ} (h : |x| ≤ R) : clip R x = x := by
  unfold clip
  rw [min_eq_left (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

theorem clip_near {R : ℝ} (hR : 0 < R) (x : ℝ) : |x - clip R x| ≤ x^2/R := by
  rcases le_or_gt |x| R with h | h
  · rw [clip_same h,sub_self,abs_zero]
    positivity
  · have h₁ : |x - clip R x| ≤ |x| := by
      unfold clip
      rcases le_total 0 x with h0 | h0
      · rw [abs_of_nonneg h0] at h ⊢
        rw [min_eq_right h.le,max_eq_right (by linarith),abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_nonpos h0] at h ⊢
        rw [min_eq_left (by linarith),max_eq_left (by linarith),abs_of_nonpos (by linarith)]
        linarith
    refine h₁.trans ?_
    rw [le_div_iff₀ hR,← sq_abs,sq]
    exact mul_le_mul_of_nonneg_left h.le (abs_nonneg _)

theorem clip_cont (R : ℝ) : Continuous (clip R) := continuous_const.max (continuous_id.min continuous_const)

section starts
variable {f₀ : Density} {n : ℕ → ℕ} {A : ∀ k, Law (n k + 2)}

theorem Starts.drift_limit (h : Starts f₀ A) (u : Vel) :
    Tendsto (fun k => drift u (A k)) atTop (𝓝 (∫ v, inner ℝ v u * f₀ v)) := by
  have hf := h.state.1
  let φ (v : Vel) : ℝ := inner ℝ v u
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hφ2 (v) : (φ v)^2 ≤ ‖u‖^2 * ‖v‖^2 := by
    have h₁ := abs_real_inner_le_norm v u
    rw [← sq_abs,← mul_pow,mul_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  obtain ⟨K,hK⟩ := h.heat.bddAbove_range
  have hK' (k) : energyN (A k) ≤ K := hK ⟨k,rfl⟩
  have hK0 : 0 ≤ K := (div_nonneg (integral_nonneg fun V => mul_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
    ((h.sym 0).2.1 V)) (Nat.cast_nonneg _)).trans (hK' 0)
  have hE0 : 0 ≤ energy f₀ := integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hf.2.1 v)
  have hif : Integrable (fun v => φ v * f₀ v) := by
    refine ((hf.2.2.1.const_mul (‖u‖^2)).add hf.2.2.2).mono' (hφ.measurable.mul hf.1).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [norm_mul,Real.norm_of_nonneg (hf.2.1 v),Real.norm_eq_abs]
    have h₁ : |φ v| ≤ ‖u‖^2 + ‖v‖^2 := by
      refine (abs_real_inner_le_norm v u).trans ?_
      nlinarith [sq_nonneg (‖v‖-‖u‖),sq_nonneg (‖v‖+‖u‖)]
    refine (mul_le_mul_of_nonneg_right h₁ (hf.2.1 v)).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    ring
  -- the cut functions
  have cut (R : ℝ) (hR : 0 < R) : Tendsto (fun k => ∫ V, A k V * ((∑ i, clip R (φ (V i))) / ((n k + 2 : ℕ) : ℝ))) atTop
      (𝓝 (∫ v, clip R (φ v) * f₀ v)) := by
    let Φ (m : Distribution) : ℝ := clip R (∫ v, clip R (φ v) ∂m)
    have hb (m : Distribution) [IsProbabilityMeasure m] : |∫ v, clip R (φ v) ∂m| ≤ R := by
      have := norm_integral_le_of_norm_le_const (μ := m) (f := fun v => clip R (φ v)) (C := R)
        (ae_of_all _ fun v => clip_bound hR.le _)
      rwa [probReal_univ,mul_one,Real.norm_eq_abs] at this
    have hΦ : LawTest Φ := by
      refine ⟨⟨R,fun m => clip_bound hR.le _⟩,fun μ ν _ _ hn => ?_⟩
      exact ((clip_cont R).tendsto _).comp (hn _ ((clip_cont R).comp hφ) ⟨R,fun v => clip_bound hR.le _⟩)
    have h₁ := h.law Φ hΦ
    have hp : IsProbabilityMeasure (densityLaw f₀) := densityLaw_prob hf h.state.2.1
    have e₀ : Φ (densityLaw f₀) = ∫ v, clip R (φ v) * f₀ v := by
      change clip R _ = _
      rw [clip_same (hb _)]
      unfold densityLaw
      rw [integral_withDensity_eq_integral_toReal_smul hf.1.ennreal_ofReal (ae_of_all _ fun v => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only [ENNReal.toReal_ofReal (hf.2.1 v),smul_eq_mul]
      ring
    rw [e₀] at h₁
    refine h₁.congr fun k => integral_congr_ae (ae_of_all _ fun V => ?_)
    have hpe := empirical_prob V
    have : (∫ v, clip R (φ v) ∂empirical V) = (∑ i, clip R (φ (V i))) / ((n k + 2 : ℕ) : ℝ) :=
      avg_cloud (fun v => clip R (φ v)) V
    simp only [Φ]
    rw [clip_same (hb _),this]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let L := ‖u‖^2 * (K + energy f₀) + 1
  have hL : 0 < L := by positivity
  let R := 4 * L / ε
  have hR : 0 < R := by positivity
  have hLR : L / R = ε/4 := by simp only [R]; field_simp
  have hu0 : 0 ≤ ‖u‖^2 := sq_nonneg _
  -- the error of the cut for the particles
  have err (k) : |drift u (A k) - ∫ V, A k V * ((∑ i, clip R (φ (V i))) / ((n k + 2 : ℕ) : ℝ))| ≤ ε/4 := by
    have hQ := h.sym k
    have hN := number_pos (n k)
    have hi₁ := (drift_int hQ (h.fin k).1 u).div_const ((n k + 2 : ℕ) : ℝ)
    have hcm : Measurable (fun V : State (n k + 2) => (∑ i, clip R (φ (V i))) / ((n k + 2 : ℕ) : ℝ)) :=
      (Finset.measurable_sum _ fun i _ => ((clip_cont R).comp hφ).measurable.comp (measurable_pi_apply i)).div_const _
    have hi₂ : Integrable (fun V => A k V * ((∑ i, clip R (φ (V i))) / ((n k + 2 : ℕ) : ℝ))) := by
      have := hQ.2.2.1.bdd_mul (c := R) hcm.aestronglyMeasurable (ae_of_all _ fun V => by
        rw [norm_div,Real.norm_of_nonneg hN.le,div_le_iff₀ hN]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (clip_bound hR.le _ : _ ≤ R)).trans ?_)
        simp [mul_comm])
      exact this.congr (ae_of_all _ fun V => mul_comm _ _)
    have hi₃ : Integrable (fun V => ((∑ i, ‖V i‖^2) * A k V) * (‖u‖^2/R/((n k + 2 : ℕ) : ℝ))) := (h.fin k).1.mul_const _
    unfold drift
    rw [← integral_div,← integral_sub hi₁ hi₂]
    refine (abs_integral_le_integral_abs.trans (integral_mono (hi₁.sub hi₂).abs hi₃ fun V => ?_)).trans ?_
    · change |A k V * inner ℝ (∑ i, V i) u / _ - A k V * _| ≤ _
      have e : A k V * inner ℝ (∑ i, V i) u / ((n k + 2 : ℕ) : ℝ) - A k V * ((∑ i, clip R (φ (V i))) / ((n k + 2 : ℕ) : ℝ)) =
          A k V * ((∑ i, (φ (V i) - clip R (φ (V i)))) / ((n k + 2 : ℕ) : ℝ)) := by
        rw [Finset.sum_sub_distrib,sum_inner]
        ring
      rw [e,abs_mul,abs_of_nonneg (hQ.2.1 V),abs_div,abs_of_pos hN]
      have h₂ : |∑ i, (φ (V i) - clip R (φ (V i)))| ≤ (∑ i, ‖V i‖^2) * (‖u‖^2/R) := by
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (clip_near hR _).trans ?_)
        rw [← mul_div_assoc,mul_comm (‖V i‖^2)]
        exact div_le_div_of_nonneg_right (hφ2 _) hR.le
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₂ hN.le) (hQ.2.1 V)).trans (le_of_eq ?_)
      ring
    · rw [integral_mul_const]
      have h₃ : (∫ V, (∑ i, ‖V i‖^2) * A k V) * (‖u‖^2/R/((n k + 2 : ℕ) : ℝ)) = ‖u‖^2 * energyN (A k) / R := by
        unfold energyN
        ring
      rw [h₃,← hLR]
      refine div_le_div_of_nonneg_right ?_ hR.le
      have := mul_le_mul_of_nonneg_left (hK' k) hu0
      have := mul_nonneg hu0 hE0
      simp only [L]
      linarith
  have err₀ : |(∫ v, φ v * f₀ v) - ∫ v, clip R (φ v) * f₀ v| ≤ ε/4 := by
    have hi₂ : Integrable (fun v => clip R (φ v) * f₀ v) :=
      hf.2.2.1.bdd_mul (c := R) ((clip_cont R).comp hφ).measurable.aestronglyMeasurable (ae_of_all _ fun v => clip_bound hR.le _)
    rw [← integral_sub hif hi₂]
    refine (abs_integral_le_integral_abs.trans (integral_mono (hif.sub hi₂).abs (hf.2.2.2.const_mul (‖u‖^2/R)) fun v => ?_)).trans ?_
    · change |φ v * f₀ v - clip R (φ v) * f₀ v| ≤ _
      rw [← sub_mul,abs_mul,abs_of_nonneg (hf.2.1 v),← mul_assoc]
      refine mul_le_mul_of_nonneg_right ((clip_near hR _).trans ?_) (hf.2.1 v)
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hφ2 v) hR.le
    · rw [integral_const_mul]
      change ‖u‖^2/R * energy f₀ ≤ _
      rw [div_mul_eq_mul_div,← hLR]
      refine div_le_div_of_nonneg_right ?_ hR.le
      have := mul_nonneg hu0 hK0
      simp only [L]
      linarith
  filter_upwards [(Metric.tendsto_nhds.mp (cut R hR)) (ε/4) (by positivity)] with k hk
  rw [Real.dist_eq] at hk ⊢
  have h₁ := abs_le.mp (err k)
  have h₂ := abs_le.mp err₀
  have h₃ := abs_lt.mp hk
  exact abs_lt.mpr ⟨by simp only [φ] at *; linarith,by simp only [φ] at *; linarith⟩

/-- The mean of the logarithm of the associated Maxwellian converges to its entropy. -/
theorem Starts.tilt_limit (h : Starts f₀ A) (hθ : 0 < θ) (hg : associated f₀ = maxwellian 1 u θ) :
    Tendsto (fun k => tilt (maxwellian 1 u θ) (A k)) atTop (𝓝 (entropy (maxwellian 1 u θ))) := by
  have hf := h.state.1
  have hm : 0 < mass f₀ := by rw [h.state.2.1]; exact one_pos
  obtain ⟨g1,g2,g3⟩ := maxwell_state u hθ
  have hs := associated_same hf hm (by rw [hg]; exact g1)
  rw [hg] at hs
  let a := Real.log (1 * (2 * Real.pi * θ) ^ (-3/2 : ℝ))
  -- the value for a state
  have val {k : Density} (hk : Admissible k) (hk1 : mass k = 1) :
      (∫ v, k v * Real.log (maxwellian 1 u θ v)) = a - around u k/(2*θ) := by
    have i₁ := hk.2.2.1.const_mul a
    have i₂ := (around_int u hk).1.div_const (2*θ)
    have e : (fun v => k v * Real.log (maxwellian 1 u θ v)) = fun v => a * k v - ‖v-u‖^2 * k v/(2*θ) := by
      ext v
      rw [maxwell_log u one_pos hθ]
      ring
    rw [e,integral_sub i₁ i₂,integral_const_mul,integral_div]
    change a * mass k - around u k/(2*θ) = _
    rw [hk1,mul_one]
  have hent : entropy (maxwellian 1 u θ) = a - (energy f₀ - 2 * (∫ v, inner ℝ v u * f₀ v) + ‖u‖^2)/(2*θ) := by
    unfold entropy
    rw [val g1 g2,around_same u g1 hf hs,(around_int u hf).2,h.state.2.1]
    have : innerSL ℝ u (momentum f₀) = ∫ v, inner ℝ v u * f₀ v := by
      have hi : Integrable (fun v => f₀ v • v) := by
        refine (hf.2.2.1.add hf.2.2.2).mono' (hf.1.smul measurable_id).aestronglyMeasurable (ae_of_all _ fun v => ?_)
        rw [norm_smul,Real.norm_of_nonneg (hf.2.1 v)]
        have : ‖v‖ ≤ 1 + ‖v‖^2 := by nlinarith [sq_nonneg (‖v‖-1),norm_nonneg v]
        refine (mul_le_mul_of_nonneg_left this (hf.2.1 v)).trans (le_of_eq ?_)
        simp only [Pi.add_apply]
        ring
      unfold momentum
      rw [← ContinuousLinearMap.integral_comp_comm _ hi]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only [innerSL_apply_apply,inner_smul_right,real_inner_comm u v]
      ring
    rw [this]
    ring
  rw [hent]
  have h₁ := ((((h.heat.sub ((h.drift_limit u).const_mul 2)).add_const (‖u‖^2)).div_const (2*θ)).const_sub a)
  exact h₁.congr fun k => ((tilt_formula (h.sym k) (h.fin k).1 hθ).2).symm

/-- The relative entropies per particle at the time zero converge. -/
theorem Starts.relative_limit (h : Starts f₀ A) (hθ : 0 < θ) (hg : associated f₀ = maxwellian 1 u θ) :
    Tendsto (fun k => entropyN (A k) - tilt (maxwellian 1 u θ) (A k)) atTop
      (𝓝 (entropy f₀ - entropy (maxwellian 1 u θ))) := h.ent.sub (h.tilt_limit hθ hg)

/-- One bound for all systems at the time zero. -/
theorem Starts.level (h : Starts f₀ A) (hθ : 0 < θ) (hg : associated f₀ = maxwellian 1 u θ) :
    ∃ C, 0 ≤ C ∧ ∀ k, Level (maxwellian 1 u θ) C (A k) := by
  obtain ⟨a,ha⟩ := (h.relative_limit hθ hg).bddAbove_range
  obtain ⟨c,hc⟩ := h.heat.bddAbove_range
  refine ⟨max (max a c) 0,le_max_right _ _,fun k => ⟨?_,?_⟩⟩
  · rw [(relative_formula hθ (h.sym k) (h.fin k)).1]
    exact ENNReal.ofReal_le_ofReal ((ha ⟨k,rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _)))
  · have hN := number_pos (n k)
    rw [energy_lintegral (h.sym k),← ofReal_integral_eq_lintegral_ofReal (h.fin k).1 (ae_of_all _ fun V =>
      mul_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) ((h.sym k).2.1 V)),← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hN.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : energyN (A k) ≤ max (max a c) 0 := (hc ⟨k,rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
    unfold energyN at h₁
    rwa [div_le_iff₀ hN,mul_comm] at h₁

end starts

end Kinetic.Kac
end
