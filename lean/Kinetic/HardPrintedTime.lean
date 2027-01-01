module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.HardPrintedLarge
public import Kinetic.KacFreeTime
public import Kinetic.KacHardDecay

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed
open Kac Kac.Hard Kac.Free

/-- The relative entropy `H(g | M)` is finite and at most `x`. -/
def ExcessLe (g M : Density) (x : ℝ) : Prop :=
  Integrable (fun v => g v * Real.log (g v / M v)) ∧ (∫ v, g v * Real.log (g v / M v)) ≤ x

/-- The entropy relative to the Maxwellian with the same moments is the difference of the entropies. -/
theorem excess_formula {g f₀ : Density} (hg : ProbState g) (h : associated g = associated f₀) :
    Integrable (fun v => g v * Real.log (g v / associated f₀ v)) ∧
      (∫ v, g v * Real.log (g v / associated f₀ v)) = entropy g - entropy (associated f₀) := by
  obtain ⟨u,hθ,he,hs,_⟩ := maxwell_of hg
  rw [← h,he]
  obtain ⟨hM,_,hp⟩ := maxwell_state u hθ
  obtain ⟨h₁,h₂,_⟩ := log_mean hθ hg.1 hs
  have e (v : Vel) : g v * Real.log (g v / maxwellian 1 u (Kac.heat g) v) =
      g v * Real.log (g v) - g v * Real.log (maxwellian 1 u (Kac.heat g) v) := by
    by_cases h0 : g v = 0
    · simp [h0]
    · rw [Real.log_div h0 (hp v).ne']
      ring
  have h₃ : Integrable fun v => g v * Real.log (g v) := hg.2.2
  refine ⟨(h₃.sub h₁).congr (ae_of_all _ fun v => (e v).symm),?_⟩
  simp_rw [e]
  rw [integral_sub h₃ h₁,h₂]
  rfl

theorem excess_of {g f₀ : Density} (hg : ProbState g) (h : associated g = associated f₀) {x : ℝ}
    (hx : entropy g ≤ entropy (associated f₀) + x) : ExcessLe g (associated f₀) x := by
  obtain ⟨h₁,h₂⟩ := excess_formula hg h
  exact ⟨h₁,by rw [h₂]; linarith⟩

theorem hard_of {γ : ℝ} {b : ℝ → ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hb : InClass b) (hf : angularMoment b 0 < ⊤) : Hard γ b :=
  ⟨h0,h1,hb.1,hb.2,hf⟩

/-- Proposition 13.7, one time for all initial states. The time depends only on `ε`, on `E` and on the kernel. -/
def OneTime : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ b, InClass b → angularMoment b 0 < ⊤ → ∀ ε > (0:ℝ), ∀ E : ℝ, ∃ T ≥ (0:ℝ),
    ∀ f₀, ProbState f₀ → (∫ v, f₀ v * (1 + ‖v‖^2 + |Real.log (f₀ v)|)) ≤ E →
      ∀ f, conservative (power γ b) f₀ f → ∀ t ≥ T, ExcessLe (f t) (associated f₀) ε

/-- Given two published theorems: the entropy identity of Lu and the moments of Lu and Mouhot. -/
theorem one_time (hE : EntropyKept) (hM : MomentsKept) : OneTime := by
  intro γ hγ hγ₁ b hb hfin ε hε E
  have hh := hard_of hγ.le hγ₁ hb hfin
  obtain ⟨A,hA⟩ := ample_of_hard hh
  obtain ⟨T,hT,h⟩ := late_uniform hM hh hγ (E-1) (E-1) hε
  refine ⟨T,hT,fun f₀ h0 hs f hf t ht => ?_⟩
  rw [whole_size h0] at hs
  obtain ⟨h₁,h₂⟩ := size_bounds h0 (show size f₀ ≤ E-1 by linarith)
  have hc : Course γ b f₀ f := ⟨hf,hE γ b hh f₀ h0 f (kept_free hA h0 hf)⟩
  have ht0 : 0 ≤ t := hT.trans ht
  exact excess_of (hc.state ht0) (hc.target hA h0 ht0) (h f₀ ⟨h0,h₁,h₂⟩ f hc t ht)

/-- Proposition 13.5, exponential decay of the entropy. The constants depend only on the kernel and on bounds for
the energy and the entropy of the initial state. -/
def ExponentialDecay : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ b, TwoSided b → ∀ E H : ℝ, ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ f₀, BoundedData E H f₀ →
    ∀ f, conservative (power γ b) f₀ f → ∀ t ≥ 0, ExcessLe (f t) (associated f₀) (C * Real.exp (-c*t))

/-- Given two published theorems: the entropy identity of Lu and the rate of Lu and Mouhot. -/
theorem exponential_decay (hE : EntropyKept) (hR : RateKept) : ExponentialDecay := by
  intro γ hγ hγ₁ b hb E H
  have hh := two_sided_hard γ b hγ hγ₁ hb
  obtain ⟨A,hA⟩ := ample_of_hard hh
  obtain ⟨C,hC,c,hc,h⟩ := hard_decay hE hR hγ hγ₁ hb E H
  refine ⟨C,hC,c,hc,fun f₀ h0 f hf t ht => ?_⟩
  have hcc : Course γ b f₀ f := ⟨hf,hE γ b hh f₀ h0.1 f (kept_free hA h0.1 hf)⟩
  exact excess_of (hcc.state ht) (hcc.target hA h0.1 ht) (by linarith [h f₀ h0 f hf t ht])

end Kinetic.Printed
end
