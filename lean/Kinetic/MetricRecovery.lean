module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricCurrent
public import Kinetic.MetricIncrement
public import Kinetic.MetricResult

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ E T : ℝ} {b : ℝ → ℝ} {φ ψ : Density} {f g : Path} {m : ℝ → ℝ}
variable {H : Space T}

theorem current_gen (B : Kernel) (g : Path) (m : ℝ → ℝ) (H : Space T) (φ : Density)
    (p : ℝ × Collision) :
    current B g m H p.1 p.2 * jump φ p.2 = 4 * (H p * gen B g m φ p) := by
  simp only [gen,current,Prod.mk.eta]
  ring

theorem Lift.continuity (P : Lift γ b E T f g m)
    (hH : ∀ U d, Related P U d → inner ℝ H U = ∫ r, d r ∂times T) :
    ContinuityB g (current (power γ b) g m H) T := by
  let := collision_sigma_finite
  intro s t hs hst ht φ hφ
  constructor
  · have hi : Integrable (fun p => H p * gen (power γ b) g m φ p) (slab T) :=
      (Lp.memLp H).integrable_mul (P.gen_mem hφ)
    have hj := (hi.const_mul 4).mono_measure (Measure.prod_mono
      (Measure.restrict_mono_set volume (Ioc_subset_Ioc hs ht)) le_rfl)
    exact hj.congr (ae_of_all _ fun p => (current_gen _ _ _ _ _ p).symm)
  · rw [← obs_sub hφ (P.ball s ⟨hs,hst.le.trans ht⟩).1 (P.ball t ⟨hs.trans hst.le,ht⟩).1,
      ← P.increment hφ hH hs hst ht]
    have he (r : ℝ) (z : Collision) :
        current (power γ b) g m H r z * jump φ z =
          4 * (H (r,z) * gen (power γ b) g m φ (r,z)) := current_gen _ _ _ _ _ (r,z)
    simp only [he,integral_const_mul]
    ring

theorem Lift.realize (P : Lift γ b E T f g m) (afp : Reshetnyak)
    (hd : Dominates (power γ b) E T) :
    ∃ U, CurveB (power γ b) g U T ∧
      ∀ᵐ t ∂times T, actionPath (power γ b) g U t = ENNReal.ofReal (m t) ^ 2 := by
  obtain ⟨H,hh,hH⟩ := P.representer afp
  let U := current (power γ b) g m H
  have hc : CurveB (power γ b) g U T := by
    refine ⟨P.bound,?_,P.length_finite hh,P.continuity hH⟩
    exact (measurable_const.mul (amp_meas P.angles P.bound.2.1 P.meas γ)).mul
      (Lp.stronglyMeasurable H).measurable
  obtain ⟨_,v,hv,h⟩ := hd _ _ _ P.initial P.agrees hc
  refine ⟨U,hc,?_⟩
  filter_upwards [P.action_bound hh,h,same_speed hv P.speed] with t ht hu he
  rw [he] at hu
  exact le_antisymm ht hu

theorem realizes (ags : MetricDerivative) (afp : Reshetnyak)
    (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (E : ℝ) (ht : 0 < T) :
    Realizes (power γ b) E T := by
  intro f hf ha
  obtain ⟨g,hg,he,h⟩ := select_path hl hu hb ht hf ha
  obtain ⟨m,hv,hm,hc,_⟩ := speed_exists ags ht hf ha
  have P : Lift γ b E T f g m :=
    ⟨hl,hu,hb,hf,ha,hg,he,h,hv,hm,hc.1.mono_set Ioc_subset_Icc_self,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hc.2.1⟩
  obtain ⟨U,hU,h'⟩ := P.realize afp (dominates ags γ hb E T)
  exact ⟨_,g,U,hv,he,hU,h'⟩

/-- Theorem 3.7, given the cited metric derivative and measure semicontinuity theorems. -/
theorem metric_theorem (ags : MetricDerivative) (afp : Reshetnyak) : thmMetric := by
  intro γ hl hu b hb E _ T ht
  exact metric_of_speed hl hu hb (dominates ags γ hb E T) (realizes ags afp hl hu hb E ht)

end Transport

end Kinetic
end
