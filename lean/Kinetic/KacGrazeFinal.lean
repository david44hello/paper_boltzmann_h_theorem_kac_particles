module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacTheorems
public import Kinetic.KacGrazeEnd

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Weak
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac

variable {γ : ℝ} {f₀ : Density}

theorem graze_theorem (sp : Superposition) (hl : -4 ≤ γ) (hu : γ < 0) (h0 : ProbState f₀) : GrazeTheorem γ f₀ := by
  intro N hN b hb hc n P hn hs hP
  obtain ⟨u,θ,hθ,eg,-,-,-⟩ := associated_state h0
  obtain ⟨C,hC,hL⟩ := hs.level hθ eg
  have hq : Tendsto (fun k => n k + 2) atTop atTop := tendsto_atTop_mono (fun k => Nat.le_add_right _ _) hn
  have M : Motor γ .landau (maxwellian 1 u θ) (fun k => grazeKernel γ (N (n k + 2)) (b (n k + 2))) P :=
    graze_motor_master hl hu hθ (grazes_along hb hq) (fun k => hc _) (fun k => (hN.1 _ (by omega)).le) (hN.2.comp hq) hn hP hL
  rw [← eg] at M
  exact sequence_limit M hs (fuel_landau sp hl hu h0)

/-- Theorem 1.6. -/
theorem landau_result (sp : Superposition) : thmLandau := grazing_of_core fun _ _ hl hu h0 => graze_theorem sp hl hu h0

end Kinetic.Kac
end
