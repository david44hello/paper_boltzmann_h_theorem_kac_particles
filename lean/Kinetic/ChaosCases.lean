module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Claims

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- Existence part of the short-time result used in Corollary 1.10(c). -/
def ShortComparisonPath : Prop :=
  ∀ γ b g, Soft γ b g → ShortInitial γ b g →
    ∃ T > 0, ∃ u M R, fromData g u ∧ Smooth γ (.boltzmann b) T u M R

theorem local_agreement (uniq : thmUnique) (ex : ShortComparisonPath)
    {γ : ℝ} {b : ℝ → ℝ} {g : Density} (h : Soft γ b g) (hs : ShortInitial γ b g) :
    ∃ T : ℝ, 0 < T ∧ UniqueThrough (globalB (power γ b) g) (ENNReal.ofReal T) := by
  obtain ⟨T, ht, u, M, R, hu, hg⟩ := ex γ b g h hs
  have agree (f : Path) (hf : globalB (power γ b) g f) (t : ℝ) (hit : t ∈ Icc 0 T) :
      f t =ᵐ[volume] u t := by
    obtain ⟨C, _, hc⟩ := uniq γ h.1 h.2.1 (.boltzmann b) h.2.2.1 M R (mass (f 0))
    exact (hc T ht f u (hf.2 T ht) rfl hg).2 (hf.1.trans hu.symm) t hit
  refine ⟨T, ht, ?_⟩
  intro f hf k hk t htime
  have hit : t ∈ Icc 0 T := ⟨htime.1, (ENNReal.ofReal_le_ofReal_iff ht.le).mp htime.2⟩
  exact (agree f hf t hit).trans (agree k hk t hit).symm

/-- The conversion of a weak collision identity to the solution class tested
by the outside uniqueness result must be supplied separately. -/
def XuBridge (weak : ℝ → (ℝ → ℝ) → Density → SolClass) : Prop :=
  ∀ γ b g, Soft γ b g → ∀ ν q, XuData γ ν q → OrderAtOrigin b ν → HighMoment q g →
    ∀ f, globalB (power γ b) g f → weak γ b g f

theorem boltzmann_cases_of_unique
    (limits : thmLimit) (propagation : thmChaos)
    (uniq : thmUnique) (ex : ShortComparisonPath)
    (weak : ℝ → (ℝ → ℝ) → Density → SolClass)
    (bridge : XuBridge weak)
    (uniqueWeak : ∀ γ b g, Soft γ b g → ∀ ν q, XuData γ ν q →
      OrderAtOrigin b ν → HighMoment q g → UniqueThrough (weak γ b g) ⊤) :
    CasesB := by
  intro γ b g hg
  constructor
  · intro ν q hr hb hm n P hn hi he
    have hweak := bridge γ b g hg ν q hr hb hm
    apply chaos_of_unique (limits γ b g hg n hn P hi he) (propagation γ b g hg n hn P hi he) (by simp)
    intro f hf k hk
    exact uniqueWeak γ b g hg ν q hr hb hm f (hweak f hf) k (hweak k hk)
  · intro hloc
    obtain ⟨T, ht, hT⟩ := local_agreement uniq ex hg hloc
    exact ⟨T, ht, fun n P hn hi he => chaos_of_unique (limits γ b g hg n hn P hi he)
      (propagation γ b g hg n hn P hi he) (ENNReal.ofReal_pos.mpr ht) hT⟩

/-- The two Landau uniqueness regimes are separate inputs, including the weak
form and moment conversions required by their respective sources. -/
theorem landau_cases_of_unique (grazing : thmLandau)
    (moderate : ∀ γ : ℝ, -1 < γ → γ < 0 → ∀ g, ProbState g →
      γ^2 / (2+γ) < 2 → UniqueThrough (globalL γ g) ⊤)
    (singular : ∀ γ : ℝ, -3 ≤ γ → γ ≤ -2 → ∀ g, ProbState g →
      (∀ v, 0 < g v) → Trapped g → LocalHolder (fun v => Real.log (g v)) →
      UniqueThrough (globalL γ g) ⊤) : CasesL := by
  intro γ hγ ht g n b P hi hn hb hc he hu
  obtain ⟨_, _, h⟩ := grazing γ hγ ht g hi.1 1 zero_lt_one
  obtain ⟨hl, hp, _⟩ := h n hn b hb hc P hi he
  apply chaos_of_unique hl hp (by simp)
  rcases hu with hm | ⟨lo,up,pg,hg,hρ⟩
  · exact moderate γ hm ht g hi.1 ((landau_energy_order hm ht).trans (by norm_num))
  · exact singular γ lo up g hi.1 pg hg hρ
end Kinetic
end
