module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Smoothing
public import Kinetic.SymmetryKernel

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem pair_norm_pos : ∀ᵐ z : Pair, 0 < ‖z.2‖ := by
  rw [ae_iff]
  have h : {z : Pair | ¬ 0 < ‖z.2‖} =
      (univ : Set Vel) ×ˢ ({0} : Set Vel) := by
    ext z
    simp only [mem_setOf_eq, norm_pos_iff, ne_eq, not_not, mem_prod,
      mem_univ, true_and, mem_singleton_iff]
  rw [h]
  change (volume.prod volume) ((univ : Set Vel) ×ˢ ({0} : Set Vel)) = 0
  rw [Measure.prod_prod, measure_singleton, mul_zero]

theorem rotD_finite_ae {R : Vel ≃ₗᵢ[ℝ] Vel} {w : Vel → ℝ} {F : Pair → ℝ}
    (hw : Measurable w) (hf : Measurable F) (hfin : rotD R w F < ⊤) :
    ∀ᵐ z : Pair, diss (w z.2) (F z) (F (turn R z)) < ⊤ := by
  have ht : Measurable (turn R) := by
    unfold turn
    exact measurable_fst.prodMk (R.continuous.measurable.comp measurable_snd)
  have hb : Measurable (fun z : Pair => w z.2) :=
    hw.comp measurable_snd
  have hy : Measurable (fun z : Pair => F (turn R z)) :=
    hf.comp ht
  have hzero {g : Pair → ℝ} (hg : Measurable g) :
      MeasurableSet {z : Pair | g z = 0} :=
    hg (measurableSet_singleton 0)
  have hm : Measurable (fun z : Pair =>
      diss (w z.2) (F z) (F (turn R z))) := by
    unfold diss
    refine Measurable.ite ?_ measurable_const ?_
    · exact (hzero hb).union (measurableSet_eq_fun hf hy)
    · refine Measurable.ite ?_ measurable_const ?_
      · exact (hzero hf).union (hzero hy)
      · exact ((hb.mul (hf.sub hy)).mul
          (Real.measurable_log.comp (hf.div hy))).ennreal_ofReal
  unfold rotD at hfin
  apply ae_lt_top
  all_goals first | exact hm.aemeasurable | exact hm | exact hfin.ne | exact hfin

end Kinetic
end
