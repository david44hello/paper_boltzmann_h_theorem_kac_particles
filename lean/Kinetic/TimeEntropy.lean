module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TimeTheta
public import Kinetic.FixedEntropy

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- Integration of the scalar entropy derivative against velocity.
The time primitive is needed on an entire interval for almost every fixed velocity. -/
theorem smooth_entropy_derivative {T s t δ η : ℝ} {f : Path} {m : Density}
    (hf : EnergyBound f T) (hm : Admissible m) (hd : 0 < δ) (hd' : δ ≤ 1)
    (he : 0 < η) (hp : ∀ v, 0 < smooth δ m v)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) {Z : Path}
    (hi : Integrable (Function.uncurry Z) ((volume.restrict (Ioc s t)).prod volume))
    (hl : Integrable (fun z : ℝ × Vel =>
      Real.log (perturbedDensity (f z.1) m δ η z.2) * Z z.1 z.2)
        ((volume.restrict (Ioc s t)).prod volume))
    (hZ : ∀ᵐ v, ∀ r ∈ Icc s t,
      smooth δ (f r) v - smooth δ (f s) v = ∫ τ in Ioc s r, Z τ v) :
    regEntropy (f t) m δ η - regEntropy (f s) m δ η =
      ∫ τ in Ioc s t, ∫ v, Real.log (perturbedDensity (f τ) m δ η v) * Z τ v := by
  have ha (r) (hr : r ∈ Icc s t) := hf.2.2.1 r ⟨hs.trans hr.1,hr.2.trans ht⟩
  unfold regEntropy
  rw [← integral_sub (regEntropy_integrable hd hd' he.le (ha t ⟨hst.le,le_rfl⟩) hm)
      (regEntropy_integrable hd hd' he.le (ha s ⟨le_rfl,hst.le⟩) hm)]
  refine Eq.trans ?_ ((integral_prod_symm _ hl).symm.trans (integral_prod _ hl))
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae,hZ] with v hv h
  let u := fun r => perturbedDensity (f r) m δ η v
  have hu (r) (hr : r ∈ Icc s t) : 0 < u r :=
    add_pos_of_nonneg_of_pos ((smooth_admissible (ha r hr) hd hd').2.1 v)
      (mul_pos he (hp v))
  refine time_theta (Z := fun r => Z r v) hst.le hu hv ?_
  intro r hr
  simp only [u, perturbedDensity, perturb, add_sub_add_right_eq_sub, h r hr]

end Kinetic
end
