module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacHardHeavy
public import Kinetic.KacHardMomentum
public import Kinetic.Damped
public import Kinetic.KacMarg

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Hard
open Weak Tail

variable {γ A : ℝ} {b : ℝ → ℝ}

/-- The logarithm of a Maxwellian grows at most like the square of the velocity. -/
theorem maxwell_size {θ₀ N : ℝ} (hθ₀ : 0 < θ₀) : ∃ C, 0 ≤ C ∧ ∀ (u : Vel) (θ : ℝ), θ₀ ≤ θ → ‖u‖^2 + θ ≤ N →
    (∀ v, |Real.log (maxwellian 1 u θ v)| ≤ C * (1 + ‖v‖^2)) ∧ ∀ v, maxwellian 1 u θ v ≤ C := by
  let a := |Real.log (1 * (2*Real.pi*θ₀) ^ (-3/2 : ℝ))| + |Real.log (1 * (2*Real.pi*N) ^ (-3/2 : ℝ))|
  let C := max (a + (1+N)/θ₀) (1 * (2*Real.pi*θ₀) ^ (-3/2 : ℝ))
  refine ⟨max C 0,le_max_right _ _,fun u θ hθ hu => ?_⟩
  have hθ0 : 0 < θ := hθ₀.trans_le hθ
  have hθN : θ ≤ N := by linarith [sq_nonneg ‖u‖]
  have hu2 : ‖u‖^2 ≤ N := by linarith
  have hN : 0 < N := hθ0.trans_le hθN
  have hp := Real.pi_pos
  have h₁ : (2*Real.pi*θ) ^ (-3/2 : ℝ) ≤ (2*Real.pi*θ₀) ^ (-3/2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
  have h₂ : (2*Real.pi*N) ^ (-3/2 : ℝ) ≤ (2*Real.pi*θ) ^ (-3/2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
  have hl : |Real.log (1 * (2*Real.pi*θ) ^ (-3/2 : ℝ))| ≤ a := by
    have l₁ := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left h₁ zero_le_one)
    have l₂ := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left h₂ zero_le_one)
    have l₃ := le_abs_self (Real.log (1 * (2*Real.pi*θ₀) ^ (-3/2 : ℝ)))
    have l₄ := neg_abs_le (Real.log (1 * (2*Real.pi*N) ^ (-3/2 : ℝ)))
    have l₅ := abs_nonneg (Real.log (1 * (2*Real.pi*θ₀) ^ (-3/2 : ℝ)))
    have l₆ := abs_nonneg (Real.log (1 * (2*Real.pi*N) ^ (-3/2 : ℝ)))
    exact abs_le.mpr ⟨by simp only [a]; linarith,by simp only [a]; linarith⟩
  refine ⟨fun v => ?_,fun v => ?_⟩
  · rw [maxwell_log u one_pos hθ0]
    have h₃ : ‖v-u‖^2/(2*θ) ≤ (1+N)/θ₀ * (1+‖v‖^2) := by
      have h₄ : ‖v-u‖^2 ≤ 2*(‖v‖^2+‖u‖^2) := by
        have := norm_sub_le v u
        nlinarith [sq_nonneg (‖v‖-‖u‖),norm_nonneg (v-u)]
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hθ₀]
      have h₅ : ‖v‖^2+‖u‖^2 ≤ (1+N)*(1+‖v‖^2) := by nlinarith [sq_nonneg ‖v‖,mul_nonneg hN.le (sq_nonneg ‖v‖)]
      calc ‖v-u‖^2*θ₀ ≤ (2*(‖v‖^2+‖u‖^2))*θ := mul_le_mul h₄ hθ hθ₀.le (by positivity)
        _ ≤ (2*((1+N)*(1+‖v‖^2)))*θ := by gcongr
        _ = _ := by ring
    have h₀ : 0 ≤ ‖v-u‖^2/(2*θ) := by positivity
    have h₆ : 0 ≤ a := by simp only [a]; positivity
    calc _ ≤ |Real.log (1 * (2*Real.pi*θ) ^ (-3/2 : ℝ))| + ‖v-u‖^2/(2*θ) := by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg h₀]
      _ ≤ a*(1+‖v‖^2) + (1+N)/θ₀ * (1+‖v‖^2) := add_le_add (hl.trans (le_mul_of_one_le_right h₆ (by linarith [sq_nonneg ‖v‖]))) h₃
      _ = (a + (1+N)/θ₀) * (1+‖v‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)
  · refine le_trans ?_ ((le_max_right _ _).trans (le_max_left _ _))
    unfold maxwellian
    refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)).trans (mul_le_mul_of_nonneg_left h₁ zero_le_one)
    rw [neg_div]
    exact neg_nonpos.mpr (by positivity)

/-- The three regions of the proof of Proposition 13.5 at one velocity. -/
theorem three_point {x m K L s : ℝ} (hx : 0 ≤ x) (hm : 0 < m) (hK : 1 ≤ K) (hKm : 2*m ≤ K) (hs : 1 ≤ s) (hL : 0 ≤ L)
    (hl : |Real.log m| ≤ L*s) :
    m * InformationTheory.klFun (x/m) ≤ (1 + Real.log K + 2*L) * (s * |x-m|) + if K < x then x * Real.log x else 0 := by
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hl' := abs_le.mp hl
  have hC : 0 ≤ (1 + Real.log K + 2*L) * (s * |x-m|) := by positivity
  have e : m * InformationTheory.klFun (x/m) = x * Real.log (x/m) - x + m := by
    unfold InformationTheory.klFun
    field_simp
    ring
  rw [e]
  have h1 : |x-m| ≤ (1 + Real.log K + 2*L) * (s * |x-m|) := by
    have h₁ : |x-m| ≤ s * |x-m| := le_mul_of_one_le_left (abs_nonneg _) hs
    have h₂ : 0 ≤ s * |x-m| := by positivity
    nlinarith
  rcases le_or_gt x m with h|h
  · have hif : ¬ K < x := by linarith
    rw [if_neg hif,add_zero]
    have h₁ : x * Real.log (x/m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx
      (Real.log_nonpos (by positivity) ((div_le_one hm).mpr h))
    have h₂ : |x-m| = m-x := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    linarith
  · have hx0 : 0 < x := hm.trans h
    have hd : |x-m| = x-m := abs_of_pos (by linarith)
    have hlog : Real.log (x/m) = Real.log x - Real.log m := Real.log_div hx0.ne' hm.ne'
    by_cases hKx : K < x
    · rw [if_pos hKx,hlog]
      have h₁ : x * (-Real.log m) ≤ (2*(x-m)) * (L*s) :=
        (mul_le_mul_of_nonneg_left (by linarith : -Real.log m ≤ L*s) hx).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      have h₂ : (2*(x-m)) * (L*s) ≤ (1 + Real.log K + 2*L) * (s * |x-m|) := by
        rw [hd]
        have : 0 ≤ (1 + Real.log K) * (s*(x-m)) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
        nlinarith
      nlinarith
    · rw [if_neg hKx,add_zero]
      have h₁ : m * Real.log (x/m) ≤ x - m := by
        have := Real.log_le_sub_one_of_pos (div_pos hx0 hm)
        have h₂ := mul_le_mul_of_nonneg_left this hm.le
        rwa [mul_sub,mul_div_cancel₀ _ hm.ne',mul_one] at h₂
      have h₂ : Real.log (x/m) ≤ (1 + Real.log K + 2*L) * s := by
        rw [hlog]
        have h₃ := Real.log_le_log hx0 (not_lt.mp hKx)
        have h₄ : Real.log K ≤ Real.log K * s := le_mul_of_one_le_right hlK hs
        nlinarith [mul_nonneg hL (by linarith : (0:ℝ) ≤ s)]
      have h₃ := mul_le_mul_of_nonneg_left h₂ (by linarith : (0:ℝ) ≤ x - m)
      rw [hd]
      nlinarith

/-- The bound of the relative entropy by the distance and the large values, for any density. -/
theorem three_regions {θ₀ N K : ℝ} (hθ₀ : 0 < θ₀) (hK : 1 ≤ K) : ∃ K' ≥ K, ∃ C, 0 < C ∧ ∀ (u : Vel) (θ : ℝ), θ₀ ≤ θ →
    ‖u‖^2 + θ ≤ N → ∀ f : Density, Measurable f → (∀ v, 0 ≤ f v) →
      (∫⁻ v, relativePoint (f v) (maxwellian 1 u θ v)) ≤
        ENNReal.ofReal C * (∫⁻ v, ENNReal.ofReal ((1+‖v‖^2) * |f v - maxwellian 1 u θ v|)) +
        ∫⁻ v in {v | K' < f v}, ENNReal.ofReal (f v * Real.log (f v)) := by
  obtain ⟨L,hL,h⟩ := maxwell_size (N := N) hθ₀
  let K' := max K (2*L)
  have hK1 : 1 ≤ K' := hK.trans (le_max_left _ _)
  have hC : 0 < 1 + Real.log K' + 2*L := by linarith [Real.log_nonneg hK1]
  refine ⟨K',le_max_left _ _,_,hC,fun u θ hθ hu f hf h0 => ?_⟩
  obtain ⟨h₁,h₂⟩ := h u θ hθ hu
  have hm := maxwell_pos u one_pos (hθ₀.trans_le hθ)
  have hS : MeasurableSet {v | K' < f v} := measurableSet_lt measurable_const hf
  have hd : Measurable fun v : Vel => ENNReal.ofReal ((1+‖v‖^2) * |f v - maxwellian 1 u θ v|) :=
    (((measurable_norm.pow_const 2).const_add 1).mul (hf.sub (Flow.maxwellian_meas 1 u θ)).norm).ennreal_ofReal
  rw [← lintegral_const_mul _ hd,← lintegral_indicator hS,← lintegral_add_left (hd.const_mul _)]
  refine lintegral_mono fun v => ?_
  rw [relativePoint,if_neg (hm v).ne']
  have h₃ := three_point (h0 v) (hm v) hK1 ((mul_le_mul_of_nonneg_left (h₂ v) (by norm_num)).trans (le_max_right _ _))
    (by linarith [sq_nonneg ‖v‖] : (1:ℝ) ≤ 1+‖v‖^2) hL (h₁ v)
  refine (ENNReal.ofReal_le_ofReal h₃).trans (ENNReal.ofReal_add_le.trans (le_of_eq ?_))
  rw [ENNReal.ofReal_mul hC.le]
  congr 1
  by_cases hv : K' < f v
  · rw [if_pos hv,indicator_of_mem (show v ∈ {v | K' < f v} from hv)]
  · rw [if_neg hv,indicator_of_notMem (show v ∉ {v | K' < f v} from hv),ENNReal.ofReal_zero]

/-- The mean of the logarithm of a Maxwellian depends only on the moments. -/
theorem log_mean {u : Vel} {θ : ℝ} (hθ : 0 < θ) {f : Density} (hf : Admissible f) (hs : SameMoments f (maxwellian 1 u θ)) :
    Integrable (fun v => f v * Real.log (maxwellian 1 u θ v)) ∧
      (∫ v, f v * Real.log (maxwellian 1 u θ v)) = entropy (maxwellian 1 u θ) ∧ EntropyFinite (maxwellian 1 u θ) := by
  obtain ⟨hM,_,_⟩ := maxwell_state u hθ
  let c := Real.log (1 * (2 * Real.pi * θ) ^ (-3/2 : ℝ))
  have key {k : Density} (hk : Admissible k) : Integrable (fun v => k v * Real.log (maxwellian 1 u θ v)) ∧
      (∫ v, k v * Real.log (maxwellian 1 u θ v)) = c * mass k - around u k/(2*θ) := by
    have i₁ := hk.2.2.1.const_mul c
    have i₂ := (around_int u hk).1.div_const (2*θ)
    have e (v) : k v * Real.log (maxwellian 1 u θ v) = c * k v - ‖v-u‖^2 * k v/(2*θ) := by
      rw [maxwell_log u one_pos hθ]
      ring
    refine ⟨(i₁.sub i₂).congr (ae_of_all _ fun v => (e v).symm),?_⟩
    simp_rw [e]
    rw [integral_sub i₁ i₂,integral_const_mul,integral_div]
    rfl
  refine ⟨(key hf).1,?_,(key hM).1⟩
  rw [(key hf).2,hs.1,around_same u hf hM hs]
  exact (key hM).2.symm

/-- The relative entropy of one density. -/
theorem relative_one {u : Vel} {θ : ℝ} (hθ : 0 < θ) {f : Density} (hf : Admissible f) (hi : EntropyFinite f)
    (hs : SameMoments f (maxwellian 1 u θ)) :
    (∫⁻ v, relativePoint (f v) (maxwellian 1 u θ v)) = ENNReal.ofReal (entropy f - entropy (maxwellian 1 u θ)) ∧
      0 ≤ entropy f - entropy (maxwellian 1 u θ) := by
  obtain ⟨hM,_,hp⟩ := maxwell_state u hθ
  obtain ⟨h₁,h₂,_⟩ := log_mean hθ hf hs
  let F (v : Vel) := maxwellian 1 u θ v * InformationTheory.klFun (f v / maxwellian 1 u θ v)
  have hF0 (v) : 0 ≤ F v := mul_nonneg (hp v).le (InformationTheory.klFun_nonneg (div_nonneg (hf.2.1 v) (hp v).le))
  have e (v) : F v = f v * Real.log (f v) - f v * Real.log (maxwellian 1 u θ v) - f v + maxwellian 1 u θ v := by
    have hm := (hp v).ne'
    simp only [F,InformationTheory.klFun]
    by_cases h0 : f v = 0
    · simp [h0]
    · rw [Real.log_div h0 hm]
      field_simp
      ring
  have j₁ : Integrable (fun v => f v * Real.log (f v) - f v * Real.log (maxwellian 1 u θ v)) := Integrable.sub hi h₁
  have j₂ : Integrable (fun v => f v * Real.log (f v) - f v * Real.log (maxwellian 1 u θ v) - f v) := j₁.sub hf.2.2.1
  have hFi : Integrable F := (j₂.add hM.2.2.1).congr (ae_of_all _ fun v => (e v).symm)
  have hI : (∫ v, F v) = entropy f - entropy (maxwellian 1 u θ) := by
    simp_rw [e]
    rw [integral_add j₂ hM.2.2.1,integral_sub j₁ hf.2.2.1,integral_sub hi h₁,h₂]
    have h₃ : (∫ v, f v) = ∫ v, maxwellian 1 u θ v := hs.1
    rw [h₃]
    change entropy f - _ - _ + _ = _
    ring
  constructor
  · rw [← hI,ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ hF0)]
    refine lintegral_congr fun v => ?_
    rw [relativePoint,if_neg (hp v).ne']
  · rw [← hI]
    exact integral_nonneg hF0

theorem maxwell_entropy (u : Vel) {θ : ℝ} (hθ : 0 < θ) :
    entropy (maxwellian 1 u θ) = Real.log (1 * (2 * Real.pi * θ) ^ (-3/2 : ℝ)) - 3/2 := by
  obtain ⟨hM,h1,_⟩ := maxwell_state u hθ
  obtain ⟨m₁,m₂,m₃⟩ := maxwell_moments u hθ hM
  have h₁ : around u (maxwellian 1 u θ) = 3*θ := by
    have e₁ (v : Vel) : ‖v-u‖^2 * maxwellian 1 u θ v = ‖v‖^2 * maxwellian 1 u θ v - 2 * (inner ℝ v u * maxwellian 1 u θ v) +
        ‖u‖^2 * maxwellian 1 u θ v := by
      rw [norm_sub_sq_real]
      ring
    have i₁ := hM.2.2.2
    have i₂ := ((momentum_component hM u).1).const_mul 2
    have i₃ := hM.2.2.1.const_mul (‖u‖^2)
    have i₄ : Integrable (fun v => ‖v‖^2 * maxwellian 1 u θ v - 2 * (inner ℝ v u * maxwellian 1 u θ v)) := i₁.sub i₂
    unfold around
    simp_rw [e₁]
    rw [integral_add i₄ i₃,integral_sub i₁ i₂,integral_const_mul,integral_const_mul,← (momentum_component hM u).2]
    change energy (maxwellian 1 u θ) - 2 * inner ℝ (momentum (maxwellian 1 u θ)) u + ‖u‖^2 * mass (maxwellian 1 u θ) = _
    rw [m₁,m₂,m₃,one_smul,real_inner_self_eq_norm_sq]
    ring
  have i₁ := hM.2.2.1.const_mul (Real.log (1 * (2 * Real.pi * θ) ^ (-3/2 : ℝ)))
  have i₂ := (around_int u hM).1.div_const (2*θ)
  have e (v) : maxwellian 1 u θ v * Real.log (maxwellian 1 u θ v) =
      Real.log (1 * (2 * Real.pi * θ) ^ (-3/2 : ℝ)) * maxwellian 1 u θ v - ‖v-u‖^2 * maxwellian 1 u θ v/(2*θ) := by
    rw [maxwell_log u one_pos hθ]
    ring
  unfold entropy
  simp_rw [e]
  rw [integral_sub i₁ i₂,integral_const_mul,integral_div]
  change _ * mass (maxwellian 1 u θ) - around u (maxwellian 1 u θ)/(2*θ) = _
  rw [h1,h₁]
  field_simp

end Kinetic.Kac.Hard
end
