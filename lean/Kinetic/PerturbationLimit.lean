module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.PerturbationBound
public import Kinetic.PairLimit
public import Kinetic.ActionApproximation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem work_perturb_limit {a B : ℝ} {w : Vel → ℝ} (hw : PowerWeight a B w)
    {F U : Pair → ℝ} {G : ℕ → Pair → ℝ} {R : Vel ≃ₗᵢ[ℝ] Vel} {C : ℝ}
    (hf : Measurable F) (hg : ∀ n, Measurable (G n)) (hU : Measurable U)
    (hp : ∀ z, 0 ≤ F z) (hq : ∀ n z, 0 < G n z) (hle : ∀ n z, F z ≤ G n z)
    (ha : rotA R w F U < ⊤) (hd : rotD R w F < ⊤) (hd' : ∀ n, rotD R w (G n) < ⊤)
    (hb : ∀ n, (rotD R w (G n)).toReal ≤ C)
    (ht : ∀ᵐ z, Tendsto (fun n => G n z) atTop (𝓝 (F z))) :
    Tendsto (fun n => rotationWork R (G n) U) atTop (𝓝 (rotationWork R F U)) := by
  have hi : Integrable (actionField R w F U) := (real_action hf hU hw.measurable ha).2
  have hx (n) := work_perturb_bound hw hf (hg n) hU hp (hq n) (hle n) ha (hd' n)
  have hy (n) := dissipField_integrable (hg n) hw.measurable (hd' n)
  have hz := action_support hw hp hf hU ha
  have hc : 0 ≤ C := ENNReal.toReal_nonneg.trans (hb 0)
  refine pair_limit (f := fun n => rotationPairing R (G n) U) (F := rotationPairing R F U)
    (g := fun _ => actionField R w F U) (G := actionField R w F U)
    (d := fun n => dissipField R w (G n)) (fun n => (hx n).2.1)
    (rotation_work_integrable hw hf hp hU ha hd) (fun _ => hi) hi (fun n => (hy n).1)
    (fun _ _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (fun _ _ => ENNReal.toReal_nonneg) hc (fun n => (hy n).2.trans_le (hb n))
    (fun n => (hx n).1) ?_ ?_ ?_
  · filter_upwards [hz] with z h
    exact fun he => h.1 (by rw [he, mul_zero])
  · have hl := far_pointwise hw hp hf hU ha ht
      (u := fun _ => U) (ae_of_all _ fun _ => tendsto_const_nhds)
    filter_upwards [hl] with z h
    have hB := zero_lt_one.trans_le hw.one_le
    exact fun hn => h (mul_ne_zero (by unfold farConstant; positivity) hn)
  · simpa using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))

end Kinetic
end
