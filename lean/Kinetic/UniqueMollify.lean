module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Comparison
public import Kinetic.MildTest

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff Convolution
namespace Kinetic

namespace Unique

/-- The bumps in velocity. -/
def bump (n : ℕ) : ContDiffBump (0 : Vel) where
  rIn := 1/(2*((n:ℝ)+1))
  rOut := 1/((n:ℝ)+1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    apply one_div_lt_one_div_of_lt (by positivity)
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith

def peak (n : ℕ) : Vel → ℝ := (bump n).normed volume

/-- Mollification in the velocity. -/
def mol (n : ℕ) (u : Density) : Density := peak n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u

theorem mol_apply (n : ℕ) (u : Density) (x : Vel) : mol n u x = ∫ t, peak n (x-t) * u t := by
  unfold mol
  rw [convolution_eq_swap]
  rfl

theorem peak_smooth (n : ℕ) : ContDiff ℝ ∞ (peak n) := (bump n).contDiff_normed
theorem peak_compact (n : ℕ) : HasCompactSupport (peak n) := (bump n).hasCompactSupport_normed
theorem peak_nn (n : ℕ) (x : Vel) : 0 ≤ peak n x := (bump n).nonneg_normed x
theorem peak_total (n : ℕ) : (∫ x, peak n x) = 1 := (bump n).integral_normed
theorem peak_int (n : ℕ) : Integrable (peak n) := (bump n).integrable_normed

theorem peak_shift (n : ℕ) (x : Vel) : Integrable (fun t => peak n (x-t)) ∧ (∫ t, peak n (x-t)) = 1 :=
  ⟨(peak_int n).comp_sub_left x,by rw [integral_sub_left_eq_self (peak n) volume x,peak_total]⟩

theorem mol_smooth (n : ℕ) {u : Density} (hu : LocallyIntegrable u) : ContDiff ℝ ∞ (mol n u) :=
  (peak_compact n).contDiff_convolution_left _ (peak_smooth n) hu

theorem mol_bound (n : ℕ) {u : Density} {R : ℝ} (hu : ∀ᵐ v, |u v| ≤ R) (x : Vel) : |mol n u x| ≤ R := by
  obtain ⟨h₁,h₂⟩ := peak_shift n x
  rw [mol_apply]
  have := norm_integral_le_of_norm_le (f := fun t => peak n (x-t) * u t) (h₁.mul_const R)
    (hu.mono fun t ht => by
      rw [norm_mul,Real.norm_of_nonneg (peak_nn n _),Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ht (peak_nn n _))
  rwa [integral_mul_const,h₂,one_mul,Real.norm_eq_abs] at this

theorem mol_limit {u : Density} (hu : LocallyIntegrable u) :
    ∀ᵐ x, Tendsto (fun n => mol n u x) atTop (𝓝 (u x)) := by
  refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := bump) (l := atTop) (K := 2)
    tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun n => le_of_eq ?_) hu
  simp only [bump]
  field_simp

theorem mol_fderiv (n : ℕ) {u : Density} {p : Vel → Covector} (h : WeakD u p) (x k : Vel) :
    fderiv ℝ (mol n u) x k = mol n (fun v => p v k) x := by
  have hd := (peak_compact n).hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ))
    ((peak_smooth n).of_le (by simp)) h.1 x (μ := volume)
  have hf : fderiv ℝ (mol n u) x = _ := hd.fderiv
  have hdc : Continuous (fderiv ℝ (peak n)) := (peak_smooth n).continuous_fderiv (by simp)
  have hds : HasCompactSupport (fderiv ℝ (peak n)) := (peak_compact n).fderiv ℝ
  rw [hf,convolution_eq_swap]
  have hint : Integrable (fun t => ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).precompL Vel)
      (fderiv ℝ (peak n) (x-t)) (u t)) := by
    have := hds.convolutionExists_left (μ := volume)
      ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).precompL Vel) hdc h.1 x
    exact this.integrable_swap
  rw [ContinuousLinearMap.integral_apply hint]
  let ψ (t : Vel) := peak n (x-t)
  have hψ : IsTest ψ := by
    refine ⟨(peak_smooth n).comp (contDiff_const.sub contDiff_id),?_⟩
    exact (peak_compact n).comp_homeomorph (Homeomorph.subLeft x)
  have hψd (t : Vel) : fderiv ℝ ψ t k = -fderiv ℝ (peak n) (x-t) k := by
    have h₁ : HasFDerivAt (fun t : Vel => x-t) (-ContinuousLinearMap.id ℝ Vel) t :=
      (hasFDerivAt_id t).const_sub x
    have h₂ := (((peak_smooth n).differentiable (by simp)) (x-t)).hasFDerivAt.comp t h₁
    rw [show fderiv ℝ ψ t = _ from h₂.fderiv]
    simp
  have hw := h.2.2 k ψ hψ
  rw [mol_apply]
  have e₁ : (∫ t, peak n (x-t) * p t k) = ∫ t, p t k * ψ t := integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)
  rw [e₁,hw,← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [hψd]
  simp [ContinuousLinearMap.precompL_apply]
  ring

/-- Bounds almost everywhere for a function and its two weak derivatives. -/
structure Jet (ρ : Density) (p : Vel → Covector) (A : Vel → Hessian) (R : ℝ) : Prop where
  meas : Measurable ρ
  jet : WeakJet ρ p A
  le : ∀ᵐ v, |ρ v| + ‖p v‖ + ‖A v‖ ≤ R

variable {ρ : Density} {p : Vel → Covector} {A : Vel → Hessian} {R : ℝ}

theorem Jet.nn (h : Jet ρ p A R) : 0 ≤ R := by
  obtain ⟨v,hv⟩ := h.le.exists
  exact (by positivity : 0 ≤ |ρ v| + ‖p v‖ + ‖A v‖).trans hv

theorem Jet.zero (h : Jet ρ p A R) : ∀ᵐ v, |ρ v| ≤ R := h.le.mono fun v hv => by
  linarith [norm_nonneg (p v),norm_nonneg (A v)]
theorem Jet.one (h : Jet ρ p A R) (k : Vel) : ∀ᵐ v, |p v k| ≤ R*‖k‖ := h.le.mono fun v hv => by
  have := (p v).le_opNorm k
  rw [Real.norm_eq_abs] at this
  exact this.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (ρ v),norm_nonneg (A v)]) (norm_nonneg _))
theorem Jet.two (h : Jet ρ p A R) (k l : Vel) : ∀ᵐ v, |A v k l| ≤ R*‖k‖*‖l‖ := h.le.mono fun v hv => by
  have h₁ := (A v k).le_opNorm l
  have h₂ := (A v).le_opNorm k
  rw [Real.norm_eq_abs] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_right (h₂.trans ?_) (norm_nonneg _))
  exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (ρ v),norm_nonneg (p v)]) (norm_nonneg _)

theorem Jet.first (h : Jet ρ p A R) (n : ℕ) (x k : Vel) :
    fderiv ℝ (mol n ρ) x k = mol n (fun v => p v k) x := mol_fderiv n h.jet.1 x k

theorem Jet.second (h : Jet ρ p A R) (n : ℕ) (x k l : Vel) :
    fderiv ℝ (mol n fun v => p v k) x l = mol n (fun v => A v k l) x := mol_fderiv n (h.jet.2 k) x l

/-- The mollified functions are smooth with the same bounds. -/
theorem Jet.mild (h : Jet ρ p A R) (n : ℕ) : Mild (mol n ρ) R := by
  have hR := h.nn
  have hs := mol_smooth n h.jet.1.1
  refine ⟨hs,hR,fun v => ContinuousLinearMap.opNorm_le_bound _ hR fun k => ?_,fun v w =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k => ?_⟩
  · rw [h.first,Real.norm_eq_abs]
    exact mol_bound n (h.one k) v
  · change ‖fderiv ℝ (mol n ρ) v k - fderiv ℝ (mol n ρ) w k‖ ≤ _
    rw [h.first,h.first]
    have hs₂ := mol_smooth n (h.jet.2 k).1
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := mol n fun v => p v k) (s := univ)
      (C := R*‖k‖) (fun x _ => (hs₂.differentiable (by simp)).differentiableAt)
      (fun x _ => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun l => by
        rw [h.second,Real.norm_eq_abs]
        exact mol_bound n (h.two k l) x) convex_univ (mem_univ w) (mem_univ v)
    exact this.trans (le_of_eq (by ring))

theorem Jet.limit (h : Jet ρ p A R) : ∀ᵐ v, Tendsto (fun n => mol n ρ v) atTop (𝓝 (ρ v)) :=
  mol_limit h.jet.1.1

def unit3 (i : Fin 3) : Vel := EuclideanSpace.single i (1:ℝ)

theorem one_sum (L : Covector) (k : Vel) : L k = ∑ i, k i * L (unit3 i) := by
  have hk : k = ∑ i, k i • unit3 i := by
    ext j
    simp [unit3,Pi.single_apply]
  conv_lhs => rw [hk]
  simp only [map_sum,map_smul,smul_eq_mul]

theorem two_sum (L : Hessian) (k l : Vel) : L k l = ∑ i, ∑ j, k i * (l j * L (unit3 i) (unit3 j)) := by
  have h₁ := one_sum (L.flip l) k
  simp only [ContinuousLinearMap.flip_apply] at h₁
  rw [h₁]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_sum (L (unit3 i)) l,Finset.mul_sum]

theorem Jet.limit_one (h : Jet ρ p A R) :
    ∀ᵐ v, ∀ k, Tendsto (fun n => fderiv ℝ (mol n ρ) v k) atTop (𝓝 (p v k)) := by
  have h₁ : ∀ᵐ v, ∀ i : Fin 3, Tendsto (fun n => mol n (fun v => p v (unit3 i)) v) atTop
      (𝓝 (p v (unit3 i))) := ae_all_iff.mpr fun i => mol_limit (h.jet.2 _).1
  filter_upwards [h₁] with v hv k
  have e (n : ℕ) : fderiv ℝ (mol n ρ) v k = ∑ i, k i * mol n (fun v => p v (unit3 i)) v := by
    rw [one_sum (fderiv ℝ (mol n ρ) v) k]
    simp only [h.first]
  simp only [e]
  rw [one_sum (p v) k]
  exact tendsto_finsetSum _ fun i _ => (hv i).const_mul _

/-- The second derivative of a mollified function in fixed directions. -/
def secondD (φ : Density) (v k l : Vel) : ℝ := fderiv ℝ (fun x => fderiv ℝ φ x k) v l

theorem secondD_eq {φ : Density} (hφ : ContDiff ℝ ∞ φ) (v k l : Vel) :
    secondD φ v k l = fderiv ℝ (fderiv ℝ φ) v l k := by
  have h₂ : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have := ((h₂.differentiable (by simp)) v).hasFDerivAt.clm_apply (hasFDerivAt_const k v)
  unfold secondD
  rw [this.fderiv]
  simp

theorem Jet.limit_two (h : Jet ρ p A R) :
    ∀ᵐ v, ∀ k l, Tendsto (fun n => secondD (mol n ρ) v k l) atTop (𝓝 (A v k l)) := by
  have he (n : ℕ) (v k l : Vel) : secondD (mol n ρ) v k l = mol n (fun v => A v k l) v := by
    unfold secondD
    simp only [h.first]
    exact h.second n v k l
  have hloc (i j : Fin 3) : LocallyIntegrable (fun v => A v (unit3 i) (unit3 j)) := by
    have := (h.jet.2 (unit3 i)).2.1
    intro x
    obtain ⟨s,hs,hi⟩ := this x
    exact ⟨s,hs,(ContinuousLinearMap.apply ℝ ℝ (unit3 j)).integrable_comp hi⟩
  have h₁ : ∀ᵐ v, ∀ i j : Fin 3, Tendsto (fun n => mol n (fun v => A v (unit3 i) (unit3 j)) v) atTop
      (𝓝 (A v (unit3 i) (unit3 j))) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => mol_limit (hloc i j)
  filter_upwards [h₁] with v hv k l
  have hs (n : ℕ) : secondD (mol n ρ) v k l =
      ∑ i, ∑ j, k i * (l j * mol n (fun v => A v (unit3 i) (unit3 j)) v) := by
    have hC := mol_smooth n h.jet.1.1
    have h₃ := two_sum (fderiv ℝ (fderiv ℝ (mol n ρ)) v).flip k l
    simp only [ContinuousLinearMap.flip_apply,← secondD_eq hC,he] at h₃ ⊢
    exact h₃
  simp only [hs]
  rw [two_sum (A v) k l]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ((hv i j).const_mul _).const_mul _

end Unique

end Kinetic
end
