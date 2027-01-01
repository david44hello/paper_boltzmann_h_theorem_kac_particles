module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SteadyZeros
public import Kinetic.SteadyL
public import Kinetic.SubseqL1
public import Kinetic.GaussianApproximation
public import Kinetic.Stationary
public import Kinetic.LandauComplete

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Rest

variable {f : Density}

theorem flat_maxwell (hf : Admissible f) (hn : ¬ f =ᵐ[volume] 0) (h : Flat f) :
    IsMaxwellian f := by
  let d (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hd (n) : 0 < d n := by unfold d; positivity
  have ht : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ,_,hc⟩ := l1_ae_subseq (fun n => (smooth_mass (hd n) hf.2.2.1).1) hf.2.2.1
    (smooth_L1 hf.2.2.1 hf.1 hd ht)
  choose p hp using fun n => flat_exp hf hn h (hd (φ n))
  let S := {x | f x ≠ 0 ∧ Tendsto (fun n => smooth (d (φ n)) f x) atTop (𝓝 (f x))}
  have hS : volume S ≠ 0 := by
    intro hz
    apply hn
    have hs : ∀ᵐ x, x ∉ S := measure_eq_zero_iff_ae_notMem.mp hz
    filter_upwards [hs,hc] with x hx hx'
    by_contra hne
    exact hx ⟨hne,hx'⟩
  obtain ⟨q,hq⟩ := poly_limit (S := S) (p := p) (g := fun x => Real.log (f x)) hS (by
    rintro ⟨x,hx,hl⟩
    have hg := hl.log hx
    simpa only [hp,Real.log_exp] using hg)
  have he : f =ᵐ[volume] fun x => Real.exp (poly q x) := by
    filter_upwards [hc] with x hx
    refine tendsto_nhds_unique hx ?_
    simp only [hp]
    exact (Real.continuous_exp.tendsto _).comp (((poly_continuous x).tendsto q).comp hq)
  obtain ⟨m,hm,u,θ,hθ,heq⟩ := exp_poly_maxwell ((integrable_congr he).mp hf.2.2.1)
  exact ⟨m,hm,u,θ,hθ,heq ▸ he⟩

/-- A density without entropy production is zero or a Maxwellian. -/
theorem zero_production {γ : ℝ} (hl : -4 ≤ γ) (hu : γ < 0) {K : Dynamics} (hK : Active K)
    (hf : Admissible f) (hd : prodD γ K f = 0) : f =ᵐ[volume] 0 ∨ IsMaxwellian f := by
  by_cases hn : f =ᵐ[volume] 0
  · exact Or.inl hn
  refine Or.inr (flat_maxwell hf hn ?_)
  cases K with
  | boltzmann b => exact flat_boltzmann hK.1 hK.2 hf hd
  | landau => exact flat_landau hl hu hf hd

end Rest

/-- Balance of the entropy for both equations at once. -/
theorem balance_of_sol {γ T : ℝ} (hl : -4 ≤ γ) (hu : γ < 0) (hT : 0 < T) {K : Dynamics}
    (hK : Admits K) {f : Path} (h : Sol γ K f T) : Balance f (prodD γ K ∘ f) T := by
  cases K with
  | boltzmann b => exact (entropy_balance γ hl hu T hT).1 b hK f h
  | landau => exact (entropy_balance γ hl hu T hT).2 f h

theorem active_admits {K : Dynamics} (h : Active K) : Admits K := by
  cases K with
  | boltzmann b => exact h.1
  | landau => trivial

theorem sol_energy {γ T : ℝ} {K : Dynamics} {f : Path} (h : Sol γ K f T) : EnergyBound f T := by
  cases K <;> exact h.1

/-- Corollary 5.4. -/
theorem steady_solutions : corSteady := by
  intro γ hl hu K hK T hT g h
  exact Rest.zero_production hl hu hK ((sol_energy h).2.2.1 0 ⟨le_rfl,hT.le⟩)
    (stationary_production_zero hT (balance_of_sol hl hu hT (active_admits hK) h))

end Kinetic
end
