module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricControl

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

theorem variation_congr {x x' y y' : Density} (hx : x =ᵐ[volume] x') (hy : y =ᵐ[volume] y')
    (φ : Density) : variation φ x y = variation φ x' y' := by
  have he : (fun v => φ v * (y v - x v)) =ᵐ[volume] (fun v => φ v * (y' v - x' v)) := by
    filter_upwards [hx,hy] with v hv hw
    rw [hv,hw]
  unfold variation
  rw [integral_congr_ae he]

theorem weak_bound {γ : ℝ} {b : ℝ → ℝ} (hl : -4 ≤ γ) (hu : γ < 0)
    (hb : Angular b) (E : ℝ) {φ : Density} (hφ : IsTest φ) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧ ∀ x y, variation φ x y ≤ distB (power γ b) E x y * C := by
  obtain ⟨C,hp,hC,h⟩ := bounded_dualSize hl hu hb E hφ
  refine ⟨C,hp,hC,?_⟩
  intro x y
  rw [← ENNReal.div_le_iff hp.ne' hC.ne]
  apply le_sInf
  rintro _ ⟨g,U,hg,hb',hx,hy,rfl⟩
  rw [ENNReal.div_le_iff hp.ne' hC.ne,← variation_congr hx hy φ]
  exact variation_curve hb hg le_rfl zero_lt_one le_rfl hφ hC
    (fun τ hτ => h _ (hb' _ (Ioc_subset_Icc_self hτ)))

end Transport

end Kinetic
end
