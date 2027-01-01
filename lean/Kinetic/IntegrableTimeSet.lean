module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem measurable_section_integrable {G : CurrentL}
    (hm : Measurable (Function.uncurry G)) {K : Set Pair} (hK : IsCompact K) :
    MeasurableSet {t | IntegrableOn (G t) K} := by
  let r : ℝ → ℝ≥0∞ := fun t => ∫⁻ z in K, ‖G t z‖ₑ
  have hr : Measurable r := hm.enorm.lintegral_prod_right' (ν := volume.restrict K)
  have he : {t | IntegrableOn (G t) K} = {t | r t < ⊤} := by
    ext t
    have hmt : Measurable (G t) := hm.comp (measurable_const.prodMk measurable_id)
    exact ⟨fun hi => hi.2,fun hi => ⟨hmt.aestronglyMeasurable,hi⟩⟩
  rw [he]
  exact measurableSet_lt hr measurable_const

theorem measurable_section_zero {G : CurrentL} {F : ℝ → Pair → ℝ}
    (hm : Measurable (Function.uncurry G)) (hf : Measurable (Function.uncurry F)) :
    MeasurableSet {t | ∀ᵐ z : Pair, F t z = 0 → G t z = 0} := by
  let bad (p : ℝ × Pair) := F p.1 p.2 = 0 ∧ G p.1 p.2 ≠ 0
  let d := {p | bad p}.indicator (fun _ => (1 : ℝ≥0∞))
  have hb : MeasurableSet {p | bad p} :=
    (measurableSet_eq_fun hf measurable_const).inter (measurableSet_eq_fun hm measurable_const).compl
  have hd : Measurable d := measurable_const.indicator hb
  have he : {t | ∀ᵐ z : Pair, F t z = 0 → G t z = 0} =
      {t | (∫⁻ z : Pair, d (t,z)) = 0} := by
    ext t
    have hm' : Measurable (fun z : Pair => d (t,z)) := hd.comp measurable_prodMk_left
    simp only [mem_setOf_eq,lintegral_eq_zero_iff hm']
    apply eventually_congr
    filter_upwards with z
    simp [d,Set.indicator,bad]
  rw [he]
  exact measurableSet_eq_fun (hd.lintegral_prod_right' (ν := volume)) measurable_const

end Kinetic
end
