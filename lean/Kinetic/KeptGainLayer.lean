module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KeptGainHinge

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Hard.Gain

/-- The constant of a dyadic sum. -/
def dyadic (a d : ℝ) : ℝ := (2:ℝ)^d/(1-(2:ℝ)^(d-a))

theorem ratio_lt {a d : ℝ} (h : d < a) : (2:ℝ)^(d-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

theorem dyadic_nn {a d : ℝ} (h : d < a) : 0 ≤ dyadic a d :=
  div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith [ratio_lt h])

/-- A bound for the tails gives a bound for the moments of a lower order on the tails. -/
theorem layer {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {X : Y → ℝ} {F : Y → ℝ≥0∞} (hX : Measurable X) (hF : Measurable F)
    {a d C r₀ : ℝ} (hd : 0 ≤ d) (had : d < a) (hC : 0 ≤ C) (hr₀ : 0 < r₀)
    (h : ∀ r ≥ r₀, (∫⁻ y in {y | r ≤ X y}, F y ∂μ) ≤ ENNReal.ofReal (C * r^(-a))) {ρ : ℝ} (hρ : r₀ ≤ ρ) :
    (∫⁻ y in {y | ρ ≤ X y}, ENNReal.ofReal (X y^d) * F y ∂μ) ≤ ENNReal.ofReal (C * dyadic a d * ρ^(d-a)) := by
  have hρ0 : 0 < ρ := hr₀.trans_le hρ
  let S (i : ℕ) : Set Y := {y | (2:ℝ)^i*ρ ≤ X y}
  have hS (i) : MeasurableSet (S i) := measurableSet_le measurable_const hX
  let c (i : ℕ) : ℝ := ((2:ℝ)^(i+1)*ρ)^d
  have hc (i) : 0 ≤ c i := by positivity
  let G (i : ℕ) (y : Y) : ℝ≥0∞ := ENNReal.ofReal (c i) * (S i).indicator F y
  have hG (i) : Measurable (G i) := (hF.indicator (hS i)).const_mul _
  have hpt (y : Y) (hy : ρ ≤ X y) : ENNReal.ofReal (X y^d) * F y ≤ ∑' i, G i y := by
    have hq : 1 ≤ X y/ρ := (one_le_div hρ0).mpr hy
    obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near hq (by norm_num : (1:ℝ) < 2)
    rw [le_div_iff₀ hρ0] at h₁
    rw [div_lt_iff₀ hρ0] at h₂
    refine le_trans ?_ (ENNReal.le_tsum n)
    simp only [G]
    rw [indicator_of_mem (show y ∈ S n from h₁)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hρ0.le.trans hy) h₂.le hd)) (by positivity)
  have hterm (i : ℕ) : (∫⁻ y, G i y ∂μ) ≤ ENNReal.ofReal (C*(2:ℝ)^d*ρ^(d-a) * ((2:ℝ)^(d-a))^i) := by
    simp only [G]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_indicator (hS i)]
    have h2 : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
    have h₁ : r₀ ≤ (2:ℝ)^i*ρ := hρ.trans (le_mul_of_one_le_left hρ0.le h2)
    refine (mul_le_mul_of_nonneg_left (h _ h₁) (by positivity)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (hc i)]
    congr 1
    simp only [c]
    have e₁ : ((2:ℝ)^(i+1)*ρ)^d = (2:ℝ)^d * ((2:ℝ)^i)^d * ρ^d := by
      rw [pow_succ,Real.mul_rpow (by positivity) hρ0.le,Real.mul_rpow (by positivity) (by norm_num)]
      ring
    have e₂ : ((2:ℝ)^i*ρ)^(-a) = ((2:ℝ)^i)^(-a) * ρ^(-a) := Real.mul_rpow (by positivity) hρ0.le
    have e₃ : ((2:ℝ)^(d-a))^i = ((2:ℝ)^i)^d * ((2:ℝ)^i)^(-a) := by
      rw [← Real.rpow_add (by positivity),← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (by norm_num),← Real.rpow_mul (by norm_num)]
      ring_nf
    have e₄ : ρ^(d-a) = ρ^d * ρ^(-a) := by rw [← Real.rpow_add hρ0]; ring_nf
    rw [e₁,e₂,e₃,e₄]
    ring
  calc _ ≤ ∫⁻ y in {y | ρ ≤ X y}, ∑' i, G i y ∂μ := setLIntegral_mono' (measurableSet_le measurable_const hX) hpt
    _ ≤ ∫⁻ y, ∑' i, G i y ∂μ := setLIntegral_le_lintegral _ _
    _ = ∑' i, ∫⁻ y, G i y ∂μ := lintegral_tsum fun i => (hG i).aemeasurable
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (C*(2:ℝ)^d*ρ^(d-a) * ((2:ℝ)^(d-a))^i) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' i : ℕ, C*(2:ℝ)^d*ρ^(d-a) * ((2:ℝ)^(d-a))^i) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
          ((summable_geometric_of_lt_one (by positivity) (ratio_lt had)).mul_left _)).symm
    _ = _ := by
        rw [tsum_mul_left,tsum_geometric_of_lt_one (by positivity) (ratio_lt had)]
        congr 1
        unfold dyadic
        ring

/-- The order of the integrals over two times. -/
theorem time_swap {w : ℝ → ℝ≥0∞} (hw : Measurable w) (T : ℝ) :
    (∫⁻ s in Ioc 0 T, ∫⁻ t in Ioc s T, w t) = ∫⁻ t in Ioc 0 T, ENNReal.ofReal t * w t := by
  have hm : Measurable fun p : ℝ × ℝ => if p.1 < p.2 then w p.2 else 0 :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (hw.comp measurable_snd) measurable_const
  have h₁ : (∫⁻ s in Ioc 0 T, ∫⁻ t in Ioc s T, w t) = ∫⁻ s in Ioc 0 T, ∫⁻ t in Ioc 0 T, if s < t then w t else 0 := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun t => ?_
    simp only [indicator,mem_Ioc]
    by_cases h₂ : s < t
    · have : 0 < t := hs.1.trans h₂
      simp [h₂,this]
    · simp [h₂]
  rw [h₁,lintegral_lintegral_swap hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have h₂ : (∫⁻ s in Ioc 0 T, if s < t then w t else 0) = ∫⁻ s in Ioc 0 T, (Iio t).indicator (fun _ => w t) s := rfl
  rw [h₂,lintegral_indicator measurableSet_Iio,lintegral_const,Measure.restrict_restrict measurableSet_Iio,Measure.restrict_apply_univ]
  have h₃ : Iio t ∩ Ioc 0 T = Ioo 0 t := by
    ext s
    simp only [mem_inter_iff,mem_Iio,mem_Ioc,mem_Ioo]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans ht.2⟩⟩
  rw [h₃,Real.volume_Ioo,sub_zero,mul_comm]

end Kinetic.Kac.Hard.Gain
end
