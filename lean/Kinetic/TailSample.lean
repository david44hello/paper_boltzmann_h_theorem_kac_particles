module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailBoltzmann

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Tail

open Weak Graze

/-- The second moment of the angles below 1/(n+1). -/
def sampleMoment (n : ℕ) : ℝ≥0∞ := angularMoment ((Ioo 0 (1/((n:ℝ)+1))).indicator fun _ => 1) 2

theorem sample_meas (n : ℕ) : Measurable ((Ioo 0 (1/((n:ℝ)+1))).indicator fun _ => (1:ℝ)) :=
  measurable_const.indicator measurableSet_Ioo

theorem sample_small (n : ℕ) : 1/((n:ℝ)+1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem sample_pos (n : ℕ) : 0 < sampleMoment n := by
  by_contra hn
  have h0 : sampleMoment n = 0 := le_antisymm (not_lt.mp hn) zero_le
  have hm : Measurable (fun θ : ℝ => ENNReal.ofReal ((Ioo 0 (1/((n:ℝ)+1))).indicator (fun _ => (1:ℝ)) θ *
      θ ^ (2:ℝ) * Real.sin θ / 2)) :=
    ((((sample_meas n).mul (by fun_prop)).mul Real.measurable_sin).div_const 2).ennreal_ofReal
  rw [sampleMoment,angularMoment,lintegral_eq_zero_iff hm] at h0
  have hs : Ioo 0 (1/((n:ℝ)+1)) ⊆ Ioo 0 Real.pi := Ioo_subset_Ioo_right
    ((sample_small n).trans (by linarith [Real.pi_gt_three]))
  have h₁ : ∀ᵐ θ ∂volume.restrict (Ioo (0:ℝ) (1/((n:ℝ)+1))), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs h0,ae_restrict_mem measurableSet_Ioo] with θ h₂ hθ
    simp only [indicator_of_mem hθ,Pi.zero_apply,ENNReal.ofReal_eq_zero,one_mul] at h₂
    have hsin := Real.sin_pos_of_mem_Ioo (hs hθ)
    have : 0 < θ ^ (2:ℝ) := Real.rpow_pos_of_pos hθ.1 _
    have : 0 < θ ^ (2:ℝ) * Real.sin θ / 2 := by positivity
    linarith
  rw [ae_iff] at h₁
  simp only [not_false_eq_true,setOf_true,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,
    ENNReal.ofReal_eq_zero] at h₁
  have : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
  linarith

theorem sample_fin (n : ℕ) : sampleMoment n < ⊤ := by
  have hle : sampleMoment n ≤ ∫⁻ _ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal 1 := by
    refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ENNReal.ofReal_le_ofReal ?_
    by_cases h : θ ∈ Ioo 0 (1/((n:ℝ)+1))
    · rw [indicator_of_mem h,Real.rpow_two]
      have h₁ : θ^2 ≤ 1 := pow_le_one₀ h.1.le (h.2.le.trans (sample_small n))
      have h₂ := Real.sin_le_one θ
      have h₃ : 0 ≤ Real.sin θ := (Real.sin_pos_of_mem_Ioo hθ).le
      nlinarith [sq_nonneg θ]
    · rw [indicator_of_notMem h]
      norm_num
  refine hle.trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)

/-- An example of a grazing sequence. -/
def sample (n : ℕ) (θ : ℝ) : ℝ := 16/(sampleMoment n).toReal * (Ioo 0 (1/((n:ℝ)+1))).indicator (fun _ => 1) θ

theorem sample_nn (n : ℕ) (θ : ℝ) : 0 ≤ sample n θ :=
  mul_nonneg (div_nonneg (by norm_num) ENNReal.toReal_nonneg) (indicator_nonneg (fun _ _ => zero_le_one) θ)

theorem sample_scale (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    angularMoment (fun θ => a * (Ioo 0 (1/((n:ℝ)+1))).indicator (fun _ => 1) θ) 2 =
      ENNReal.ofReal a * sampleMoment n := by
  rw [sampleMoment,angularMoment,angularMoment,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun θ => ?_
  rw [← ENNReal.ofReal_mul ha]
  congr 1
  ring

theorem sample_moment (n : ℕ) : angularMoment (sample n) 2 = 16 := by
  have hp : 0 < (sampleMoment n).toReal := ENNReal.toReal_pos (sample_pos n).ne' (sample_fin n).ne
  have e := sample_scale n (a := 16/(sampleMoment n).toReal) (by positivity)
  change angularMoment (sample n) 2 = _ at e
  rw [e]
  have h : sampleMoment n = ENNReal.ofReal (sampleMoment n).toReal :=
    (ENNReal.ofReal_toReal (sample_fin n).ne).symm
  generalize (sampleMoment n).toReal = a at hp h ⊢
  rw [h,← ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ hp.ne']
  norm_num

theorem sample_zero (n : ℕ) {θ : ℝ} (h : θ ∉ Ioo 0 (1/((n:ℝ)+1))) : sample n θ = 0 := by
  rw [sample,indicator_of_notMem h,mul_zero]

theorem sample_grazing : Grazing sample := by
  refine ⟨fun n => (sample_meas n).const_mul _,sample_nn,fun n => ?_,fun n => ?_,?_,fun θ₀ hθ => ?_⟩
  · have hle : (∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (sample n θ * Real.sin θ / 2)) ≤
        ∫⁻ _ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (16/(sampleMoment n).toReal) := by
      refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ENNReal.ofReal_le_ofReal ?_
      have h₁ : sample n θ ≤ 16/(sampleMoment n).toReal :=
        mul_le_of_le_one_right (by positivity) (indicator_le_self' (fun _ _ => zero_le_one) θ |>.trans le_rfl)
      have h₂ := Real.sin_le_one θ
      have h₃ : 0 ≤ Real.sin θ := (Real.sin_pos_of_mem_Ioo hθ).le
      have h₄ := sample_nn n θ
      nlinarith
    refine hle.trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)
  · rw [sample_moment]
    norm_num
  · simp only [sample_moment]
    exact tendsto_const_nhds
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hθ)] with n hn
    symm
    rw [← lintegral_zero (μ := volume.restrict (Ioo θ₀ Real.pi))]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ hh => ?_
    have : θ ∉ Ioo 0 (1/((n:ℝ)+1)) := fun h => by linarith [h.2,hh.1]
    rw [sample_zero n this]
    simp

theorem sample_exchange (n : ℕ) : ENNReal.ofReal 1 ≤ exchange (sample n) := by
  have h : ENNReal.ofReal (1/16) * angularMoment (sample n) 2 ≤ exchange (sample n) := by
    rw [angularMoment,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsin : 0 ≤ Real.sin θ := (Real.sin_pos_of_mem_Ioo hθ).le
    by_cases hh : θ ∈ Ioo 0 (1/((n:ℝ)+1))
    · have h1 : θ ≤ 1 := hh.2.le.trans (sample_small n)
      have hc := Real.cos_bound (by rw [abs_of_pos hh.1]; exact h1 : |θ| ≤ 1)
      rw [abs_of_pos hh.1] at hc
      have hc₁ := (abs_le.mp hc).2
      have hc₂ := (abs_le.mp hc).1
      have h₂ : θ^2 ≤ 1 := pow_le_one₀ hh.1.le h1
      have h₄ : θ^4 ≤ θ^2 := by nlinarith [sq_nonneg θ]
      have hp : 1/16 * θ^2 ≤ part θ := by
        refine le_min ?_ ?_ <;> nlinarith [sq_nonneg θ]
      have hs := sample_nn n θ
      rw [Real.rpow_two]
      have := mul_le_mul_of_nonneg_left hp (mul_nonneg hs hsin)
      linarith
    · rw [sample_zero n hh]
      simp
  rw [sample_moment] at h
  refine le_trans (le_of_eq ?_) h
  rw [show (16:ℝ≥0∞) = ENNReal.ofReal 16 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- The mean change under infinitesimal rotations. -/
def slowLoss (R : ℝ) (p : Pair) : ℝ := -2 * divX (fun i z => testL (below R) z i) p

theorem slow_limit {R : ℝ} (hR : 1 ≤ R) {p : Pair} (hp : p.2 ≠ 0) :
    Tendsto (fun n => meanLoss (sample n) R p) atTop (𝓝 (slowLoss R p)) := by
  have hs := below_mild hR
  have hjm := hs.jump_meas
  have h := sample_grazing
  have h₁ := h.smooth_limit hs.smooth (fun v => below_bound (R := R) v) hp
  have hσ : Measurable (fun σ : Direction => jump (below R) (p,σ)) := hjm.comp measurable_prodMk_left
  have hturn : axialTurn p.2 p.2 = p.2 :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.subset_span (mem_singleton p.2))
  have e (n) : meanLoss (sample n) R p =
      -(∫ σ, sample n (angle p.2 σ) * jump (below R) (p,σ) ∂sphereLaw)/2 := by
    have h₂ := turn_integral h n (axialTurn p.2) hturn hσ
    have j₁ := h.fint hp n hσ fun σ => jump_bounded (R := R) (p,σ)
    have j₂ : Integrable (fun σ => sample n (angle p.2 σ) *
        jump (below R) (p,dirMap (axialTurn p.2) σ)) sphereLaw :=
      h.fint hp n (hσ.comp (dirMap_continuous _).measurable) fun σ => jump_bounded (R := R) _
    have : (∫ σ, sample n (angle p.2 σ) * axialJump (below R) (p,σ) ∂sphereLaw) =
        (∫ σ, sample n (angle p.2 σ) * jump (below R) (p,σ) ∂sphereLaw) +
        ∫ σ, sample n (angle p.2 σ) * jump (below R) (p,dirMap (axialTurn p.2) σ) ∂sphereLaw := by
      rw [← integral_add j₁ j₂]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      simp only [axialJump]
      ring
    rw [meanLoss,this,h₂]
    ring
  simp_rw [e]
  refine ((h₁.neg).div_const 2).trans (le_of_eq ?_)
  congr 1
  unfold slowLoss
  ring

theorem slow_loss {R : ℝ} (hR : 1 ≤ R) : Loss R (2^34*17) (1/512) (slowLoss R) := by
  have h (n) : Loss R (2^34*17) (1/512) (meanLoss (sample n) R) :=
    loss_of_rate (sample_grazing.rate n) (S := 17) (g := 1) (by
      refine le_trans ?_ ((sample_grazing.second n).trans_eq (by norm_num))
      unfold bowMoment angularMoment
      refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ENNReal.ofReal_le_ofReal ?_
      have hsin : 0 ≤ Real.sin θ := (Real.sin_pos_of_mem_Ioo hθ).le
      have h₁ : bow θ ^ 2 ≤ θ^2 :=
        pow_le_pow_left₀ (le_min hθ.1.le (sub_nonneg.mpr hθ.2.le)) (min_le_left _ _) 2
      have := sample_nn n θ
      rw [Real.rpow_two]
      gcongr) (by norm_num) (sample_exchange n) (by norm_num) hR
  exact ⟨fun c k hk => le_of_tendsto' (slow_limit hR (p := (c,k)) hk) fun n => (h n).all c k hk,
    fun c k hk h₁ h₂ => le_of_tendsto' (slow_limit hR (p := (c,k)) hk) fun n => (h n).slow c k hk h₁ h₂,
    fun c k hk h₁ => le_of_tendsto' (slow_limit hR (p := (c,k)) hk) fun n => (h n).near c k hk h₁⟩

end Tail

end Kinetic
end
