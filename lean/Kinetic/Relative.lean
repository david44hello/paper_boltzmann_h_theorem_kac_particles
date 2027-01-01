module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau
public import Kinetic.Particles

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem relative_zero {f g : Density} (hf : Measurable f) (hg : Measurable g)
    (h0 : ∀ v, 0 ≤ f v) (h1 : ∀ v, 0 < g v) :
    (∫⁻ v, relativePoint (f v) (g v)) = 0 ↔ f =ᵐ[volume] g := by
  have he (v : Vel) : relativePoint (f v) (g v) =
      ENNReal.ofReal (g v * InformationTheory.klFun (f v / g v)) := by
    rw [relativePoint, if_neg (h1 v).ne']
  have hm : Measurable (fun v => relativePoint (f v) (g v)) := by
    simp only [he]
    exact (hg.mul (InformationTheory.continuous_klFun.measurable.comp
      (hf.div hg))).ennreal_ofReal
  have hz (v : Vel) : relativePoint (f v) (g v) = 0 ↔ f v = g v := by
    have hd : 0 ≤ f v / g v := div_nonneg (h0 v) (h1 v).le
    have hk : 0 ≤ InformationTheory.klFun (f v / g v) :=
      InformationTheory.klFun_nonneg hd
    rw [he, ENNReal.ofReal_eq_zero, ← div_eq_one_iff_eq (h1 v).ne',
      ← InformationTheory.klFun_eq_zero_iff hd]
    constructor
    · intro h
      have hp := le_antisymm h (mul_nonneg (h1 v).le hk)
      exact (mul_eq_zero.mp hp).resolve_left (h1 v).ne'
    · intro h
      simp [h]
  rw [lintegral_eq_zero_iff hm]
  constructor
  · intro h
    filter_upwards [h] with v hv
    exact (hz v).mp hv
  · intro h
    filter_upwards [h] with v hv
    exact (hz v).mpr hv

end Kinetic
end
