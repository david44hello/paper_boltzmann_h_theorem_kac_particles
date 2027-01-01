module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GrazeRate
public import Kinetic.MeanUpper
public import Kinetic.Current

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Graze

open Weak

variable {β : ℕ → ℝ → ℝ} {u : Density} {Ψ : Fin 3 → Pair → ℝ} {γ : ℝ}

/-- A quadratic lower bound of the production density. -/
theorem dual_le {A B x y : ℝ} (ψ : ℝ) (hA : 0 ≤ A) (hAB : A ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal (A * (2 * ψ * (y-x) - ψ^2/2 * (x+y))) ≤ diss B x y := by
  unfold diss
  split_ifs with h₁ h₂
  · refine (ENNReal.ofReal_eq_zero.mpr ?_).le
    rcases h₁ with h₁|h₁
    · have : A = 0 := le_antisymm (hAB.trans h₁.le) hA
      rw [this,zero_mul]
    · subst h₁
      refine mul_nonpos_of_nonneg_of_nonpos hA ?_
      have : 0 ≤ ψ^2/2 * (x+x) := by positivity
      linarith
  · exact le_top
  · push Not at h₁ h₂
    have hx' : 0 < x := hx.lt_of_ne h₂.1.symm
    have hy' : 0 < y := hy.lt_of_ne h₂.2.symm
    refine ENNReal.ofReal_le_ofReal ?_
    have hm := mean_upper hx hy
    have hne : ¬ (x = 0 ∨ y = 0) := not_or.mpr ⟨h₂.1,h₂.2⟩
    rw [logMean,if_neg h₁.2,if_neg hne] at hm
    have hlog : Real.log (x/y) ≠ 0 := by
      intro h0
      have := Real.eq_one_of_pos_of_log_eq_zero (by positivity : 0 < x/y) h0
      exact h₁.2 ((div_eq_one_iff_eq hy'.ne').mp this)
    have hpos : 0 < (x-y) * Real.log (x/y) := by
      rcases lt_or_gt_of_ne h₁.2 with h|h
      · have : Real.log (x/y) < 0 := Real.log_neg (by positivity) ((div_lt_one hy').mpr h)
        exact mul_pos_of_neg_of_neg (by linarith) this
      · have : 0 < Real.log (x/y) := Real.log_pos ((one_lt_div hy').mpr h)
        exact mul_pos (by linarith) this
    have h₃ : (x-y)^2 ≤ (x+y)/2 * ((x-y) * Real.log (x/y)) := by
      have := mul_le_mul_of_nonneg_right hm hpos.le
      have e : (x-y) / Real.log (x/y) * ((x-y) * Real.log (x/y)) = (x-y)^2 := by field_simp
      rwa [e] at this
    have hs : 0 < x+y := by linarith
    have h₄ : 2 * ψ * (y-x) - ψ^2/2 * (x+y) ≤ (x-y) * Real.log (x/y) := by
      have h₅ : (2 * ψ * (y-x) - ψ^2/2 * (x+y)) * ((x+y)/2) ≤ (x-y) * Real.log (x/y) * ((x+y)/2) := by
        nlinarith [sq_nonneg (ψ * (x+y)/2 - (y-x))]
      exact le_of_mul_le_mul_right h₅ (by linarith)
    exact ((mul_le_mul_of_nonneg_left h₄ hA).trans (mul_le_mul_of_nonneg_right hAB hpos.le)).trans_eq
      (by ring)

/-- The two means of the dual form. -/
def meanA (β : ℕ → ℝ → ℝ) (Ψ : Fin 3 → Pair → ℝ) (n : ℕ) (p : Pair) : ℝ :=
  ∫ σ, β n (angle p.2 σ) * spinTest (scale (-2) Ψ) p (‖p.2‖ • σ.val) ∂sphereLaw

def meanB (γ : ℝ) (β : ℕ → ℝ → ℝ) (Ψ : Fin 3 → Pair → ℝ) (n : ℕ) (p : Pair) : ℝ :=
  ∫ σ, β n (angle p.2 σ) * spinTest (scale (-(γ/2)-2) Ψ) p (‖p.2‖ • σ.val) ^ 2 ∂sphereLaw

theorem spin_production (h : Grazing β) (n : ℕ) {b : ℝ → ℝ} (hle : ∀ θ, β n θ ≤ b θ)
    (hb : Measurable b) (hu : Admissible u) (hD : productionB (power γ b) u < ⊤) (hΨ : OffTest Ψ) :
    -(∫ p : Pair, (4 * meanA β Ψ n p + meanB γ β Ψ n p) * binaryDensity u p) ≤
      4 * (productionB (power γ b) u).toReal := by
  let := sphere_prob
  have hZ := scale_test hΨ (-2)
  have hW := scale_test hΨ (-(γ/2)-2)
  obtain ⟨C,hC,_,_,hZb,_⟩ := h.spin_bound hZ.smooth hZ.compact
  obtain ⟨E,hE,_,_,hWb,_⟩ := h.spin_bound hW.smooth hW.compact
  let P (z : Collision) := spinTest (scale (-2) Ψ) z.1 (‖z.1.2‖ • z.2.val)
  let Q (z : Collision) := spinTest (scale (-(γ/2)-2) Ψ) z.1 (‖z.1.2‖ • z.2.val) ^ 2
  have hPm : Measurable P := spin_joint fun i => (hZ.smooth i).continuous
  have hQm : Measurable Q := (spin_joint fun i => (hW.smooth i).continuous).pow_const 2
  have hPb (z) : |P z| ≤ C := hZb _ _ (norm_direction_scaled _ _)
  have hQb (z) : |Q z| ≤ E^2 := by
    simp only [Q,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hWb _ _ (norm_direction_scaled _ _)) 2
  have hPs (z) : P (reverseCollision z) = -1 * P z := by
    simp only [P,spin_reverse]
    ring
  have hQs (z) : Q (reverseCollision z) = 1 * Q z := by
    simp only [Q,spin_reverse]
    ring
  obtain ⟨i₁,e₁⟩ := h.rate_int n hPm hPb hu
  obtain ⟨i₂,e₂⟩ := h.rate_int n hQm hQb hu
  obtain ⟨i₃,e₃⟩ := h.rate_swap n hPm hPb hu hPs (by norm_num)
  obtain ⟨i₄,e₄⟩ := h.rate_swap n hQm hQb hu hQs (by norm_num)
  let G (z : Collision) := 2 * (β n (impact z) * P z * outgoing u z) -
    2 * (β n (impact z) * P z * incoming u z) - (1/2) * (β n (impact z) * Q z * incoming u z) -
    (1/2) * (β n (impact z) * Q z * outgoing u z)
  have hG : Integrable G collisionLaw :=
    (((i₃.const_mul 2).sub (i₁.const_mul 2)).sub (i₂.const_mul (1/2))).sub (i₄.const_mul (1/2))
  have hGe : (∫ z, G z ∂collisionLaw) = -(4 * (∫ z, β n (impact z) * P z * incoming u z ∂collisionLaw) +
      ∫ z, β n (impact z) * Q z * incoming u z ∂collisionLaw) := by
    have s₁ := integral_sub (((i₃.const_mul 2).sub (i₁.const_mul 2)).sub (i₂.const_mul (1/2)))
      (i₄.const_mul (1/2))
    have s₂ := integral_sub ((i₃.const_mul 2).sub (i₁.const_mul 2)) (i₂.const_mul (1/2))
    have s₃ := integral_sub (i₃.const_mul 2) (i₁.const_mul 2)
    simp only [Pi.sub_apply] at s₁ s₂ s₃
    simp only [G]
    rw [s₁,s₂,s₃,integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,e₃,e₄]
    ring
  have hpt : ∀ᵐ z ∂collisionLaw, ENNReal.ofReal (G z) ≤
      diss (rateAt (power γ b) z) (incoming u z) (outgoing u z) := by
    have hae : ∀ᵐ z ∂collisionLaw, 0 < ‖z.1.2‖ := by
      exact Measure.quasiMeasurePreserving_fst.ae pair_norm_pos
    filter_upwards [hae] with z hz
    let ψ := spinTest (scale (-γ-2) Ψ) z.1 (‖z.1.2‖ • z.2.val)
    have hn : ‖‖z.1.2‖ • z.2.val‖ = ‖z.1.2‖ := norm_direction_scaled _ _
    have hP' : P z = ‖z.1.2‖ ^ γ * ψ := by
      simp only [P,ψ,spinTest_scale _ z.1 hn]
      rw [← mul_assoc,← Real.rpow_add hz]
      congr 2
      ring
    have hQ' : Q z = ‖z.1.2‖ ^ γ * ψ^2 := by
      simp only [Q,ψ,spinTest_scale _ z.1 hn,mul_pow]
      rw [← mul_assoc,← Real.rpow_mul_natCast hz.le,← Real.rpow_mul_natCast hz.le,← Real.rpow_add hz]
      congr 2
      push_cast
      ring
    have hk : 0 ≤ ‖z.1.2‖ ^ γ := Real.rpow_nonneg hz.le _
    have hx : 0 ≤ incoming u z := mul_nonneg (hu.2.1 _) (hu.2.1 _)
    have hy : 0 ≤ outgoing u z := mul_nonneg (hu.2.1 _) (hu.2.1 _)
    refine le_trans (le_of_eq ?_) (dual_le (A := ‖z.1.2‖ ^ γ * β n (impact z)) ψ
      (mul_nonneg hk (h.nn n _)) ?_ hx hy)
    · congr 1
      simp only [G,hP',hQ']
      ring
    · exact mul_le_mul_of_nonneg_left ((hle _).trans (le_max_right _ _)) hk
  have h4 : (∫⁻ z, diss (rateAt (power γ b) z) (incoming u z) (outgoing u z) ∂collisionLaw) =
      4 * productionB (power γ b) u := by
    unfold productionB
    rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have hfin : 4 * productionB (power γ b) u ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hD.ne
  have hup : (∫ z, G z ∂collisionLaw) ≤ 4 * (productionB (power γ b) u).toReal := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hG]
    refine (sub_le_self _ ENNReal.toReal_nonneg).trans ?_
    have := ENNReal.toReal_mono hfin ((lintegral_mono_ae hpt).trans h4.le)
    rw [ENNReal.toReal_mul] at this
    exact this
  refine le_trans (le_of_eq ?_) hup
  rw [hGe,e₁,e₂]
  have j₁ : Integrable (fun p : Pair => meanA β Ψ n p * binaryDensity u p) := by
    have := i₁.integral_prod_left (μ := (volume : Measure Pair)) (ν := sphereLaw)
    refine this.congr (ae_of_all _ fun p => ?_)
    exact integral_mul_const (binaryDensity u p) (fun σ => β n (angle p.2 σ) * P (p,σ))
  have j₂ : Integrable (fun p : Pair => meanB γ β Ψ n p * binaryDensity u p) := by
    have := i₂.integral_prod_left (μ := (volume : Measure Pair)) (ν := sphereLaw)
    refine this.congr (ae_of_all _ fun p => ?_)
    exact integral_mul_const (binaryDensity u p) (fun σ => β n (angle p.2 σ) * Q (p,σ))
  congr 1
  rw [← integral_const_mul]
  refine Eq.trans ?_ (integral_add (j₁.const_mul 4) j₂)
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have k₁ : (∫ σ, β n (angle p.2 σ) * P (p,σ) ∂sphereLaw) = meanA β Ψ n p := rfl
  have k₂ : (∫ σ, β n (angle p.2 σ) * Q (p,σ) ∂sphereLaw) = meanB γ β Ψ n p := rfl
  simp only [k₁,k₂]
  ring

/-- Lower semicontinuity of the production in the grazing limit. -/
theorem graze_lower (h : Grazing β) {b : ℕ → ℝ → ℝ} (hb : ∀ n, Measurable (b n))
    (hle : ∀ n θ, β n θ ≤ b n θ) (hg : γ < 0) {M : ℝ} {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0))
    {p : ℕ → ℕ} (hp : StrictMono p) {g : ℕ → Density} {f : Density} (hgt : ∀ n, Tame M κ (g n))
    (hf : Tame M κ f) (hw : WeakL1 g f) {C : ℝ≥0∞}
    (hC : ∀ n, productionB (power γ (b (p n))) (g n) ≤ C) : productionL γ f ≤ C := by
  by_cases hC' : C = ⊤
  · rw [hC']
    exact le_top
  rw [← ENNReal.ofReal_toReal hC']
  refine landau_dual hg hf.adm ENNReal.toReal_nonneg fun Ψ hΨ => ?_
  have hZ := scale_test hΨ (-2)
  have hW := scale_test hΨ (-(γ/2)-2)
  obtain ⟨A,hA,hZb,_⟩ := h.spin_bound hZ.smooth hZ.compact
  obtain ⟨E,hE,_,hWb,_⟩ := h.spin_bound hW.smooth hW.compact
  have hAm (n) : Measurable (meanA β Ψ n) := h.mean_meas n (spin_joint fun i => (hZ.smooth i).continuous)
  have hBm (n) : Measurable (meanB γ β Ψ n) :=
    h.mean_meas n ((spin_joint fun i => (hW.smooth i).continuous).pow_const 2)
  let Φ (n : ℕ) (z : Pair) := 4 * meanA β Ψ (p n) z + meanB γ β Ψ (p n) z
  let Φ₀ (z : Pair) := 4 * (4 * ‖z.2‖^2 * divX (scale (-2) Ψ) z) +
    8 * ∑ j, spinLinear (scale (-(γ/2)-2) Ψ) z (tangent j z.2) ^ 2
  have hΦb (n) (z) : |Φ n z| ≤ 4*A+E := by
    refine (abs_add_le _ _).trans (add_le_add ?_ (hWb _ z))
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact mul_le_mul_of_nonneg_left (hZb _ z) (by norm_num)
  have hlim (z : Pair) (hz : z.2 ≠ 0) : Tendsto (fun n => Φ n z) atTop (𝓝 (Φ₀ z)) :=
    (((h.spin_limit hZ.smooth hZ.compact hz).1.comp hp.tendsto_atTop).const_mul 4).add
      ((h.spin_limit hW.smooth hW.compact hz).2.comp hp.tendsto_atTop)
  have hΦ₀b (z) : |Φ₀ z| ≤ 4*A+E := by
    by_cases hz : z.2 = 0
    · have h0 (j : Fin 3) : tangent j (0:Vel) = 0 := map_zero (tangentMap j)
      have : Φ₀ z = 0 := by simp [Φ₀,hz,h0]
      rw [this,abs_zero]
      positivity
    · exact le_of_tendsto (hlim z hz).abs (Eventually.of_forall fun n => hΦb n z)
  have ht (j : Fin 3) : Continuous (fun z : Pair => tangent j z.2) :=
    (tangentMap j).continuous.comp continuous_snd
  have hΦ₀m : Measurable Φ₀ := by
    have h₁ : Continuous fun z : Pair => ‖z.2‖^2 := by fun_prop
    have h₂ (j : Fin 3) : Continuous fun z : Pair =>
        spinLinear (scale (-(γ/2)-2) Ψ) z (tangent j z.2) := by
      simp only [spinLinear_apply]
      exact continuous_finsetSum _ fun i _ => ((hW.smooth i).continuous).mul ((ht i).inner (ht j))
    have : Continuous Φ₀ := (((h₁.const_mul 4).mul (divX_cont hZ)).const_mul 4).add
      ((continuous_finsetSum _ fun j _ => (h₂ j).pow 2).const_mul 8)
    exact this.measurable
  have hl := moving_limit hκ hgt hf hw (Φ := Φ) (Φ₀ := Φ₀)
    (fun n => ((hAm _).const_mul 4).add (hBm _)) hΦ₀m hΦb hΦ₀b
    (pair_norm_pos.mono fun z hz => hlim z (norm_pos_iff.mp hz))
  have hup : -(∫ z : Pair, Φ₀ z * binaryDensity f z) ≤ 4 * C.toReal := by
    refine le_of_tendsto' hl.neg fun n => ?_
    refine (spin_production h (p n) (hle _) (hb _) (hgt n).adm
      ((hC n).trans_lt (lt_top_iff_ne_top.mpr hC')) hΨ).trans ?_
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hC' (hC n)) (by norm_num)
  have hpt : ∀ᵐ z : Pair, Φ₀ z * binaryDensity f z ≤ 16 * (divX Ψ z * binaryDensity f z) +
      8 * ((‖z.2‖ ^ (-γ) * ∑ i, Ψ i z ^ 2) * binaryDensity f z) := by
    filter_upwards [pair_norm_pos] with z hz
    have h₁ : 4 * ‖z.2‖^2 * divX (scale (-2) Ψ) z = 4 * divX Ψ z := by
      rw [divX_scale hΨ]
      have : ‖z.2‖^2 * ‖z.2‖ ^ (-2:ℝ) = 1 := by
        rw [← Real.rpow_natCast,← Real.rpow_add hz]
        norm_num
      linear_combination (4 * divX Ψ z) * this
    have h₂ : ∑ j, spinLinear (scale (-(γ/2)-2) Ψ) z (tangent j z.2) ^ 2 ≤
        ‖z.2‖ ^ (-γ) * ∑ i, Ψ i z ^ 2 := by
      refine (spin_square _ z).trans (le_of_eq ?_)
      have h₃ : ‖z.2‖^4 * (‖z.2‖ ^ (-(γ/2)-2))^2 = ‖z.2‖ ^ (-γ) := by
        rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul hz.le,← Real.rpow_add hz]
        congr 1
        push_cast
        ring
      simp only [scale,mul_pow,← Finset.mul_sum]
      rw [← mul_assoc,h₃]
    have h₄ : Φ₀ z ≤ 16 * divX Ψ z + 8 * (‖z.2‖ ^ (-γ) * ∑ i, Ψ i z ^ 2) := by
      simp only [Φ₀,h₁]
      linarith
    refine (mul_le_mul_of_nonneg_right h₄ (binary_nn hf.adm z)).trans (le_of_eq ?_)
    ring
  have i₁ := divX_int hf.adm hΨ
  have i₂ := quad_int hg hf.adm hΨ
  have hcmp := integral_mono_ae (pair_bounded_int (binary_integrable hf.adm.2.2.1) hΦ₀m hΦ₀b)
    ((i₁.const_mul 16).add (i₂.const_mul 8)) hpt
  have e := integral_add (i₁.const_mul 16) (i₂.const_mul 8)
  rw [integral_const_mul,integral_const_mul] at e
  have hcmp' : (∫ z : Pair, Φ₀ z * binaryDensity f z) ≤ 16 * (∫ z : Pair, divX Ψ z * binaryDensity f z) +
      8 * quad γ f Ψ := hcmp.trans_eq e
  rw [ell]
  linarith

end Graze

end Kinetic
end
