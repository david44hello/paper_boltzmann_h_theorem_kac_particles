module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.UniqueBoltz
public import Kinetic.UniqueMollify

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Unique

open Weak Graze Tail

variable {γ R : ℝ} {φ : Density}

/-- The gain of the comparison state for the Landau equation. -/
def gainL (γ : ℝ) (φ : Density) (z : Pair) : ℝ :=
  4 * ‖z.2‖ ^ γ * (divX (fun i z => testL φ z i) z + ‖testL φ z‖^2)

theorem testL_i_smooth (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) : ContDiff ℝ ∞ (fun z => testL φ z i) := smooth_testL hφ i

theorem divX_formula (hφ : ContDiff ℝ ∞ φ) (z : Pair) : divX (fun i z => testL φ z i) z =
    ∑ i : Fin 3, ((fderiv ℝ (fderiv ℝ φ) (z.1 + (1/2:ℝ) • z.2) (tangent i z.2) (tangent i z.2) +
      fderiv ℝ (fderiv ℝ φ) (z.1 - (1/2:ℝ) • z.2) (tangent i z.2) (tangent i z.2))/4 +
      (fderiv ℝ φ (z.1 + (1/2:ℝ) • z.2) (tangent i (tangent i z.2)) -
        fderiv ℝ φ (z.1 - (1/2:ℝ) • z.2) (tangent i (tangent i z.2)))/2) := by
  have h₂ : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hd := h₂.differentiable (by simp)
  unfold divX
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨S,hS,hSd,_⟩ := tangent_rotations i
  have h₁ := rotation_derivative ((testL_i_smooth hφ i).differentiable (by simp)) i S hS hSd z
  have hs := hSd z.2 0
  rw [hS] at hs
  have hs' : HasDerivAt (fun t => (1/2:ℝ) • S t z.2) ((1/2:ℝ) • tangent i z.2) 0 := hs.fun_const_smul (1/2:ℝ)
  have a := (hd (z.1 + (1/2:ℝ) • S 0 z.2)).hasFDerivAt.comp_hasDerivAt 0 (hs'.const_add z.1)
  have b := (hd (z.1 - (1/2:ℝ) • S 0 z.2)).hasFDerivAt.comp_hasDerivAt 0 (hs'.const_sub z.1)
  have c : HasDerivAt (fun t => tangentMap i (S t z.2)) (tangentMap i (tangent i z.2)) 0 :=
    (tangentMap i).hasFDerivAt.comp_hasDerivAt 0 hs
  have e := ((a.sub b).clm_apply c).div_const 2
  have he : (fun t => testL φ (z.1,S t z.2) i) = fun t =>
      ((fderiv ℝ φ ∘ fun t => z.1 + (1/2:ℝ) • S t z.2) - (fderiv ℝ φ ∘ fun t => z.1 - (1/2:ℝ) • S t z.2)) t
        (tangentMap i (S t z.2))/2 := by
    funext t
    exact testL_component hφ _ i
  rw [he] at h₁
  rw [h₁.unique e,hS]
  have ht (k : Vel) : tangentMap i k = tangent i k := rfl
  simp only [ht,Pi.sub_apply,Function.comp_apply,hS]
  simp
  ring

theorem gainL_term (hφ : ContDiff ℝ ∞ φ) (v w : Vel) : gainL γ φ ((1/2:ℝ) • (v+w),v-w) =
    4 * ‖v-w‖ ^ γ * landauTerm (fderiv ℝ φ) (fun v => fderiv ℝ (fderiv ℝ φ) v) v w := by
  have e₁ : (1/2:ℝ) • (v+w) + (1/2:ℝ) • (v-w) = v := by module
  have e₂ : (1/2:ℝ) • (v+w) - (1/2:ℝ) • (v-w) = w := by module
  unfold gainL landauTerm
  congr 1
  rw [divX_formula hφ,EuclideanSpace.norm_sq_eq,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [testL_component hφ,Real.norm_eq_abs,sq_abs]
  simp only [e₁,e₂,component]
  simp

theorem tangent_two (i : Fin 3) (k : Vel) : ‖tangent i (tangent i k)‖ ≤ ‖k‖ :=
  (tangent_norm i _).trans (tangent_norm i k)

theorem gainL_bound (γ : ℝ) (hφ : Mild φ R) (z : Pair) (hz : 0 < ‖z.2‖) :
    |gainL γ φ z| ≤ (12*(R+R^2)) * ‖z.2‖^(γ+2) := by
  have hR := hφ.nn
  have hS (v : Vel) : ‖fderiv ℝ (fderiv ℝ φ) v‖ ≤ R := by
    have h₁ : LipschitzWith ⟨R,hR⟩ (fderiv ℝ φ) := LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm,dist_eq_norm]
      exact hφ.lip x y
    exact norm_fderiv_le_of_lipschitz ℝ h₁
  have hd (i : Fin 3) := tangent_norm i z.2
  have ha (i : Fin 3) := tangent_two i z.2
  set k := ‖z.2‖
  have quad (v : Vel) (i : Fin 3) : |fderiv ℝ (fderiv ℝ φ) v (tangent i z.2) (tangent i z.2)| ≤ R*k^2 := by
    have h₁ := (fderiv ℝ (fderiv ℝ φ) v (tangent i z.2)).le_opNorm (tangent i z.2)
    have h₂ := (fderiv ℝ (fderiv ℝ φ) v).le_opNorm (tangent i z.2)
    rw [Real.norm_eq_abs] at h₁
    calc _ ≤ _ := h₁
      _ ≤ (R*k)*k := mul_le_mul (h₂.trans (mul_le_mul (hS v) (hd i) (norm_nonneg _) hR)) (hd i) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have lin (l : Vel) (hl : ‖l‖ ≤ k) : |fderiv ℝ φ (z.1 + (1/2:ℝ) • z.2) l - fderiv ℝ φ (z.1 - (1/2:ℝ) • z.2) l| ≤ R*k^2 := by
    have h₁ := (fderiv ℝ φ (z.1 + (1/2:ℝ) • z.2) - fderiv ℝ φ (z.1 - (1/2:ℝ) • z.2)).le_opNorm l
    have h₂ := hφ.lip (z.1 + (1/2:ℝ) • z.2) (z.1 - (1/2:ℝ) • z.2)
    have e : (z.1 + (1/2:ℝ) • z.2) - (z.1 - (1/2:ℝ) • z.2) = z.2 := by module
    rw [e] at h₂
    rw [Real.norm_eq_abs] at h₁
    change |fderiv ℝ φ (z.1 + (1/2:ℝ) • z.2) l - fderiv ℝ φ (z.1 - (1/2:ℝ) • z.2) l| ≤ _ at h₁
    calc _ ≤ _ := h₁
      _ ≤ (R*k)*k := mul_le_mul h₂ hl (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hsum : |divX (fun i z => testL φ z i) z| ≤ 3*(R*k^2) := by
    rw [divX_formula hφ.smooth]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hi (i : Fin 3) : |((fderiv ℝ (fderiv ℝ φ) (z.1 + (1/2:ℝ) • z.2) (tangent i z.2) (tangent i z.2) +
      fderiv ℝ (fderiv ℝ φ) (z.1 - (1/2:ℝ) • z.2) (tangent i z.2) (tangent i z.2))/4 +
      (fderiv ℝ φ (z.1 + (1/2:ℝ) • z.2) (tangent i (tangent i z.2)) -
        fderiv ℝ φ (z.1 - (1/2:ℝ) • z.2) (tangent i (tangent i z.2)))/2)| ≤ R*k^2 := by
      have h₁ := abs_le.mp (quad (z.1 + (1/2:ℝ) • z.2) i)
      have h₂ := abs_le.mp (quad (z.1 - (1/2:ℝ) • z.2) i)
      have h₃ := abs_le.mp (lin _ (ha i))
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    exact (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq (by simp))
  have hsq : ‖testL φ z‖^2 ≤ 3*(R^2*k^2) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hi (i : Fin 3) : ‖testL φ z i‖^2 ≤ R^2*k^2 := by
      have h₁ := testL_component_bound hφ.smooth hR hφ.der hφ.lip z i
      have h₂ : R*(k * min k 1) ≤ R*k := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hz.le (min_le_right _ _)) hR
      have h₃ := pow_le_pow_left₀ (abs_nonneg _) (h₁.trans h₂) 2
      rw [mul_pow] at h₃
      exact h₃
    exact (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq (by simp))
  unfold gainL
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*k^γ),power_two hz]
  have h₁ : |divX (fun i z => testL φ z i) z + ‖testL φ z‖^2| ≤ 3*(R+R^2)*k^2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg ‖testL φ z‖)]
    linarith
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans (le_of_eq (by ring))

theorem gainL_meas (hφ : ContDiff ℝ ∞ φ) (γ : ℝ) : Measurable (gainL γ φ) := by
  have h₁ : Continuous (fun z => divX (fun i z => testL φ z i) z) :=
    continuous_finsetSum _ fun i _ => rotationD_cont (testL_i_smooth hφ i) i
  have h₂ : Measurable (fun z : Pair => 4 * ‖z.2‖^γ) := by fun_prop
  exact h₂.mul (h₁.measurable.add ((Weak.testL_meas hφ).norm.pow_const 2))

/-- The value for weak derivatives. -/
def valueL (γ : ℝ) (p : Vel → Covector) (A : Vel → Hessian) (z : Pair) : ℝ :=
  4 * ‖z.2‖ ^ γ * landauTerm p A (z.1 + (1/2:ℝ) • z.2) (z.1 - (1/2:ℝ) • z.2)

theorem gainL_limit {ρ : Density} {p : Vel → Covector} {A : Vel → Hessian} (h : Jet ρ p A R) :
    ∀ᵐ z : Pair, Tendsto (fun n => gainL γ (mol n ρ) z) atTop (𝓝 (valueL γ p A z)) := by
  filter_upwards [pair_ae h.limit_one,pair_ae h.limit_two] with z hz₁ hz₂
  have hs (n) := mol_smooth n h.jet.1.1
  have e (n : ℕ) : gainL γ (mol n ρ) z = 4 * ‖z.2‖^γ * landauTerm (fderiv ℝ (mol n ρ))
      (fun v => fderiv ℝ (fderiv ℝ (mol n ρ)) v) (z.1 + (1/2:ℝ) • z.2) (z.1 - (1/2:ℝ) • z.2) := by
    have h₁ := gainL_term (γ := γ) (hs n) (z.1 + (1/2:ℝ) • z.2) (z.1 - (1/2:ℝ) • z.2)
    have e₁ : (1/2:ℝ) • ((z.1 + (1/2:ℝ) • z.2) + (z.1 - (1/2:ℝ) • z.2)) = z.1 := by module
    have e₂ : (z.1 + (1/2:ℝ) • z.2) - (z.1 - (1/2:ℝ) • z.2) = z.2 := by module
    rw [e₁,e₂] at h₁
    exact h₁
  simp only [e]
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => ?_)
  have two (k : Vel) : Tendsto (fun n => fderiv ℝ (fderiv ℝ (mol n ρ)) (z.1 + (1/2:ℝ) • z.2) k k) atTop
      (𝓝 (A (z.1 + (1/2:ℝ) • z.2) k k)) := by
    have := hz₂.1 k k
    simpa only [secondD_eq (hs _)] using this
  have two' (k : Vel) : Tendsto (fun n => fderiv ℝ (fderiv ℝ (mol n ρ)) (z.1 - (1/2:ℝ) • z.2) k k) atTop
      (𝓝 (A (z.1 - (1/2:ℝ) • z.2) k k)) := by
    have := hz₂.2 k k
    simpa only [secondD_eq (hs _)] using this
  exact ((((two _).add (two' _)).div_const 4).add (((hz₁.1 _).sub (hz₁.2 _)).div_const 2)).add
    ((((hz₁.1 _).sub (hz₁.2 _)).div_const 2).pow 2)

theorem gainL_even (hφ : ContDiff ℝ ∞ φ) (z : Pair) : gainL γ φ (z.1,-z.2) = gainL γ φ z := by
  have ht (i : Fin 3) (k : Vel) : tangent i (-k) = -tangent i k := map_neg (tangentMap i) k
  have h₁ : ‖testL φ (z.1,-z.2)‖^2 = ‖testL φ z‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [testL_component hφ,testL_component hφ]
    simp [ht,sub_eq_add_neg]
    congr 1
    ring
  have h₂ : divX (fun i z => testL φ z i) (z.1,-z.2) = divX (fun i z => testL φ z i) z := by
    rw [divX_formula hφ,divX_formula hφ]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ht,sub_eq_add_neg]
    ring
  unfold gainL
  rw [h₁,h₂]
  simp only [norm_neg]

end Unique

end Kinetic
end
