module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem time_theta {s t : ℝ} (hst : s ≤ t) {u Z : ℝ → ℝ}
    (hp : ∀ r ∈ Icc s t, 0 < u r)
    (hi : IntegrableOn Z (Ioc s t))
    (h : ∀ r ∈ Icc s t, u r - u s = ∫ x in Ioc s r, Z x) :
    (u t * Real.log (u t) - u t) - (u s * Real.log (u s) - u s) =
      ∫ r in Ioc s t, Real.log (u r) * Z r := by
  let g (x : ℝ) := u s + ∫ y in s..x, Z y
  have hI : IntervalIntegrable Z volume s t := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 hi
  have he (x) (hx : x ∈ Icc s t) : g x = u x := by
    unfold g
    rw [intervalIntegral.integral_of_le hx.1, ← h x hx, add_sub_cancel]
  have hs : s ∈ uIcc s t := left_mem_uIcc
  have hg : AbsolutelyContinuousOnInterval g s t := by
    have hc : ContDiffOn ℝ 1 (fun _ : ℝ => u s) (uIcc s t) := contDiffOn_const
    exact hc.absolutelyContinuousOnInterval.add
      (hI.absolutelyContinuousOnInterval_intervalIntegral hs)
  have hpos (x) (hx : x ∈ uIcc s t) : 0 < g x := by
    rw [uIcc_of_le hst] at hx
    rw [he x hx]
    exact hp x hx
  obtain ⟨a,ha,hl⟩ := isCompact_uIcc.exists_isMinOn ⟨s,hs⟩ hg.continuousOn
  obtain ⟨b,hb,hu⟩ := isCompact_uIcc.exists_isMaxOn ⟨s,hs⟩ hg.continuousOn
  have hmap : MapsTo g (uIcc s t) (Icc (g a) (g b)) := fun x hx => ⟨hl hx,hu hx⟩
  have hc : ContDiffOn ℝ 1 Real.log (Icc (g a) (g b)) := by
    exact contDiffOn_id.log (fun x hx => ((hpos a ha).trans_le hx.1).ne')
  obtain ⟨K,hK⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  let G := fun x => g x * Real.log (g x) - g x
  have hG : AbsolutelyContinuousOnInterval G s t :=
    (hg.mul (hK.comp_absolutelyContinuousOnInterval hmap hg)).sub hg
  have heq : (∫ x in Ioc s t, deriv G x) = G t - G s := by
    rw [← intervalIntegral.integral_of_le hst]
    exact hG.integral_deriv_eq_sub
  have he' (x) (hx : x ∈ Icc s t) : G x = u x * Real.log (u x) - u x := by
    simp only [G, he x hx]
  rw [he' t ⟨hst,le_rfl⟩, he' s ⟨le_rfl,hst⟩] at heq
  rw [← heq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae
    hI.ae_hasDerivAt_integral] with r hr hdiff
  have hx : r ∈ uIcc s t := (uIcc_of_le hst).symm ▸ Ioc_subset_Icc_self hr
  have hg' : HasDerivAt g (Z r) r := (hdiff hx s hs).const_add _
  have hp' := hpos r hx
  have hd := (hg'.mul (hg'.log hp'.ne')).sub hg'
  change deriv G r = _
  rw [show deriv G r = _ from hd.deriv, ← he r (Ioc_subset_Icc_self hr)]
  field_simp
  <;> ring

end Kinetic
end
