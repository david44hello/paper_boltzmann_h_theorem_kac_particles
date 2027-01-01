module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacGrazeLower
public import Kinetic.KacCore
public import Kinetic.KacFlow

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Weak
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac

variable {γ θ C : ℝ} {b : ℕ → ℝ → ℝ} {u : Vel} {n : ℕ → ℕ} {N : ℕ → ℝ} {P : ∀ k, ℝ → Law (n k + 2)}

theorem grazes_along (h : grazes b) {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) : grazes fun k => b (q k) :=
  ⟨fun k => h.1 _,h.2.1.comp hq,fun θ hθ => (h.2.2 θ hθ).comp hq⟩

/-- Everything that the assembly uses, for particles with grazing kernels and the Landau equation. -/
theorem graze_motor (hl : -4 ≤ γ) (hu : γ < 0) (hθ : 0 < θ) (hb : grazes b) (hc : ∀ k, ∃ C, ∀ θ, b k θ ≤ C)
    (hN0 : ∀ k, 0 ≤ N k) (hN : Tendsto N atTop atTop) (hn : Tendsto n atTop atTop)
    (hH : ∀ k, Herd (grazeKernel γ (N k) (b k)) (maxwellian 1 u θ) (P k))
    (hW : ∀ k, WeakMaster (grazeKernel γ (N k) (b k)) (P k)) (hL : ∀ k, Level (maxwellian 1 u θ) C (P k 0)) :
    Motor γ .landau (maxwellian 1 u θ) (fun k => grazeKernel γ (N k) (b k)) P := by
  refine ⟨hn,fun k => (graze_mild γ (hN0 k) (hb.1 k).1 (hb.1 k).2 (hc k)).meas,hH,fun m ψ φ hψ hφ => ?_,fun p hp t ht R hR => ?_,fun p hp Q hQ E hac hD m ψ φ hψ hφ s t h0 hst => ?_,
    landau_production_cloud hu⟩
  · obtain ⟨L,hL0,h⟩ := graze_modulus hl hu hb hc u θ C hψ hφ
    exact ⟨L,hL0,fun k s t h0 hst => h k (n k) (N k) (P k) (hN0 k) (hH k) (hW k) (hL k) s t h0 hst⟩
  · exact graze_lower (n := fun k => n (p k)) (N := fun k => N (p k)) (b := fun k => b (p k))
      (Q := fun k => P (p k) t) hu hθ (grazes_along hb hp.tendsto_atTop) (fun k => hc _) (fun k => hN0 _)
      (hN.comp hp.tendsto_atTop) (hn.comp hp.tendsto_atTop) (fun k => herd_sober (hH _) (hL _) ht) hR
  · exact graze_limit (n := fun k => n (p k)) (N := fun k => N (p k)) (b := fun k => b (p k))
      (P := fun k => P (p k)) hl hu hθ (grazes_along hb hp.tendsto_atTop) (fun k => hc _) (fun k => hN0 _)
      (hN.comp hp.tendsto_atTop) (hn.comp hp.tendsto_atTop) (fun k => hH _) (fun k => hW _) (fun k => hL _)
      hQ hac hD hψ hφ h0 hst

/-- The same from the master equations. -/
theorem graze_motor_master (hl : -4 ≤ γ) (hu : γ < 0) (hθ : 0 < θ) (hb : grazes b) (hc : ∀ k, ∃ C, ∀ θ, b k θ ≤ C)
    (hN0 : ∀ k, 0 ≤ N k) (hN : Tendsto N atTop atTop) (hn : Tendsto n atTop atTop)
    (hP : ∀ k, MasterAt (grazeKernel γ (N k) (b k)) (P k)) (hL : ∀ k, Level (maxwellian 1 u θ) C (P k 0)) :
    Motor γ .landau (maxwellian 1 u θ) (fun k => grazeKernel γ (N k) (b k)) P := by
  have h (k) := herd_of_master (graze_mild γ (hN0 k) (hb.1 k).1 (hb.1 k).2 (hc k)) (hP k) (u := u) hθ
  exact graze_motor hl hu hθ hb hc hN0 hN hn (fun k => (h k).1) (fun k => (h k).2) hL

end Kinetic.Kac
end
