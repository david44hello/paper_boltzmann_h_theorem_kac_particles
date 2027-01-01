module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialTime
public import Kinetic.RadialSelection

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

abbrev Slab := ℝ × Vel
def slab (T : ℝ) := (volume.restrict (Icc 0 T)).prod (volume : Measure Vel)

theorem slab_eq (T : ℝ) :
    slab T = (volume : Measure Slab).restrict (Icc 0 T ×ˢ univ) := by
  change (volume.restrict (Icc 0 T)).prod (volume : Measure Vel) =
    ((volume : Measure ℝ).prod (volume : Measure Vel)).restrict _
  rw [← Measure.prod_restrict,Measure.restrict_univ]

def massApprox (n : ℕ) (x : ℝ) : ℝ :=
  ((n:ℝ)+1) * Real.arctan (x / ((n:ℝ)+1))

private theorem mass_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (massApprox n) (1 / (1 + (x/((n:ℝ)+1))^2)) x := by
  have h := ((hasDerivAt_id' x).div_const ((n:ℝ)+1)).arctan.const_mul ((n:ℝ)+1)
  unfold massApprox
  convert h using 1
  field_simp

theorem mass_approx (n : ℕ) :
    Matter.Allowed (massApprox n) ∧ massApprox n 0 = 0 ∧
    (∀ x, |massApprox n x| ≤ |x|) ∧ (∀ x, |deriv (massApprox n) x| ≤ 1) := by
  have hz : massApprox n 0 = 0 := by simp [massApprox]
  have hd (x : ℝ) : |deriv (massApprox n) x| ≤ 1 := by
    rw [(mass_deriv n x).deriv, abs_of_pos (by positivity)]
    exact div_le_self zero_le_one (le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨⟨?_, 2*((n:ℝ)+1), ?_⟩, hz, ?_, hd⟩
  · rw [contDiff_one_iff_deriv]
    refine ⟨fun r => (mass_deriv n r).differentiableAt, ?_⟩
    rw [show deriv (massApprox n) = fun r => 1 / (1 + (r/((n:ℝ)+1))^2)
      from funext fun r => (mass_deriv n r).deriv]
    exact continuous_const.div (continuous_const.add ((continuous_id.div_const _).pow 2))
      (fun r => by dsimp; positivity)
  · intro x hx
    rw [(mass_deriv n x).deriv, abs_of_pos (by positivity), ← mul_div_assoc, mul_one,
      div_le_iff₀ (by positivity)]
    let m := (n:ℝ)+1
    have hm : 1 ≤ m := by unfold m; simp
    have hx' : m*(x/m) = x := mul_div_cancel₀ x (by linarith : m ≠ 0)
    change 1 + x ≤ 2*m*(1 + (x/m)^2)
    nlinarith only [hm, hx', mul_nonneg (by linarith : 0 ≤ m) (sq_nonneg (x/m-1)),
      mul_nonneg (by linarith : 0 ≤ m) (sq_nonneg (x/m)), hx]
  · intro x
    have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun r _ => (mass_deriv n r).differentiableAt)
      (fun r _ => by rw [Real.norm_eq_abs]; exact hd r : ∀ r ∈ (univ : Set ℝ),
        ‖deriv (massApprox n) r‖ ≤ 1) (mem_univ 0) (mem_univ x)
    simpa only [hz, sub_zero, Real.norm_eq_abs, one_mul] using h

theorem mass_approx_limit (x : ℝ) :
    Tendsto (fun n => massApprox n x) atTop (𝓝 x) ∧
    Tendsto (fun n => deriv (massApprox n) x) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ => x / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  constructor
  · by_cases hx : x = 0
    · simp [hx, massApprox]
    have hne : Tendsto (fun n : ℕ => x / ((n:ℝ)+1)) atTop (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨hlim, Eventually.of_forall fun n => div_ne_zero hx (by positivity)⟩
    have h := (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_arctan 0)).comp hne
    simp only [slope_fun_def_field, Function.comp_def, Real.arctan_zero, sub_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero, div_one] at h
    have hc := h.const_mul x
    rw [mul_one] at hc
    refine hc.congr' (Eventually.of_forall fun n => ?_)
    unfold massApprox
    field_simp
  · simp_rw [fun n => (mass_deriv n x).deriv]
    have h : Tendsto (fun n : ℕ => 1 / (1 + (x/((n:ℝ)+1))^2)) atTop
        (𝓝 (1/(1+(0:ℝ)^2))) := tendsto_const_nhds.div
          (tendsto_const_nhds.add (hlim.pow 2)) (by norm_num)
    norm_num at h
    simpa using h

theorem equiv_from_slices {T : ℝ} {f g : Slab → ℝ}
    (hf : AEMeasurable f (slab T)) (hg : AEMeasurable g (slab T))
    (h : ∀ᵐ u ∂volume.restrict (Icc 0 T), ∀ᵐ p : Vel, f (u,p) = g (u,p)) :
    f =ᵐ[slab T] g := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 T)
  have hf' : f =ᵐ[μ.prod (volume : Measure Vel)] hf.mk f := hf.ae_eq_mk
  have hg' : g =ᵐ[μ.prod (volume : Measure Vel)] hg.mk g := hg.ae_eq_mk
  refine hf'.trans (EventuallyEq.trans ?_ hg'.symm)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf.measurable_mk hg.measurable_mk)).2
  filter_upwards [Measure.ae_ae_of_ae_prod hf', Measure.ae_ae_of_ae_prod hg', h] with u hu hu' hh
  filter_upwards [hu, hu', hh] with p hp hp' heq
  exact hp.symm.trans (heq.trans hp')


theorem uncut_limit {T : ℝ} (f Q a b : Slab → ℝ)
    (hf : Integrable f (slab T))
    (ha : Measurable a)
    (hfa : Integrable (fun z => f z * a z) (slab T))
    (hQb : Integrable (fun z => Q z * b z) (slab T))
    (he : ∀ n, (∫ z, massApprox n (f z) * a z +
      deriv (massApprox n) (f z) * (Q z * b z) ∂slab T) = 0) :
    (∫ z, f z * a z + Q z * b z ∂slab T) = 0 := by
  let u (n : ℕ) (z : Slab) := massApprox n (f z) * a z +
    deriv (massApprox n) (f z) * (Q z * b z)
  have hlim : Tendsto (fun n => ∫ z, u n z ∂slab T) atTop
      (𝓝 (∫ z, f z * a z + Q z * b z ∂slab T)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => |f z * a z| + |Q z * b z|) ?_ (hfa.abs.add hQb.abs) ?_ ?_
    · intro n
      have hm := (mass_approx n).1.1
      exact ((hm.continuous.comp_aestronglyMeasurable hf.1).mul ha.aestronglyMeasurable).add
        (((hm.continuous_deriv le_rfl).comp_aestronglyMeasurable hf.1).mul hQb.1)
    · intro n
      refine ae_of_all _ fun z => ?_
      unfold u
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul,abs_mul]
        exact mul_le_mul_of_nonneg_right ((mass_approx n).2.2.1 _) (abs_nonneg _)
      · rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) ((mass_approx n).2.2.2 _)
    · filter_upwards with z
      obtain ⟨h₁,h₂⟩ := mass_approx_limit (f z)
      simpa only [one_mul] using (h₁.mul_const (a z)).add (h₂.mul_const (Q z * b z))
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (Eventually.of_forall
    fun n => (he n).symm))



end Radial

end Kinetic
end
