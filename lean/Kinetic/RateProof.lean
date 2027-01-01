module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Hard
public import Kinetic.Rate
public import Kinetic.CutoffAngular
public import Kinetic.PositiveMoment
public import Kinetic.TimeScale

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

/-- The exact particle correction is time independent, and the limit is the
equilibrium entropy. This is the open moment-identification step of Section 12. -/
def ParticleOffset (P : Ensemble) (g : Density) : Prop :=
  ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (entropy (associated g))) ∧
    ∀ N ≥ 2, ∀ t ≥ 0, relativeN (P N t) (associated g) =
      ENNReal.ofReal (entropyN (P N t) - a N)

theorem entropy_of_chaos {P : Ensemble} {f : Path} (h : Chaos P f ⊤) :
    TendstoUniformlyOn (fun N t => entropyN (P N t)) (fun t => entropy (f t)) atTop (Ici 0) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.2.2.2 1 (by norm_num)) ε hε] with N hn
  intro t ht
  specialize hn t ⟨ht, le_top⟩
  rw [Real.dist_eq, zero_sub, abs_neg] at hn
  rw [Real.dist_eq, abs_sub_comm]
  have pos : 0 ≤ marginalDist 1 (P N t) (f t) :=
    integral_nonneg fun _ => abs_nonneg _
  exact lt_of_le_of_lt (le_trans (le_add_of_nonneg_right pos) (le_abs_self _)) hn

theorem two_sided_hard (γ : ℝ) (b : ℝ → ℝ) (hγ : 0 < γ) (hu : γ ≤ 1)
    (hb : TwoSided b) : Hard γ b := by
  obtain ⟨hmb, c, hc, C, hC, h⟩ := hb
  have hp : ∀ θ ∈ Ioo 0 Real.pi, 0 < b θ := fun θ ht => hc.trans_le (h θ ht).1
  refine ⟨hγ.le, hu, ⟨hmb, fun θ ht => (hp θ ht).le, Or.inl ?_⟩,
    positive_angular hmb hp, (bounded_angular hC.le (fun θ ht => (h θ ht).2)).1⟩
  refine ⟨fun _ => c, max 1 (C/c), le_max_left _ _, fun _ _ _ _ _ => le_rfl,
    (bounded_angular (b := fun _ => c) hc.le (fun _ _ => le_rfl)).2, ?_⟩
  intro θ ht
  exact ⟨hc.le, (div_le_self hc.le (le_max_left _ _)).trans (h θ ht).1,
    (h θ ht).2.trans ((div_le_iff₀ hc).mp (le_max_right _ _))⟩

/-- Transfer the continuum rate to the particle systems and give a common
logarithmic threshold, keeping the correction independent of the observation time. -/
theorem exponential_of_hard
    (chaos : HardChaos)
    (solution : ∀ γ b, Hard γ b → ∀ g, ProbState g → ∃ f, conservative (power γ b) g f)
    (offset : ∀ γ b, Hard γ b → ∀ g P, Initial g P → Master (fun _ => power γ b) P →
      ParticleOffset P g)
    (bounded : ∀ γ b, Hard γ b → ∀ g P, Initial g P → Master (fun _ => power γ b) P →
      ∀ N ≥ 2, BddAbove ((fun t => entropyN (P N t)) '' Ici 0))
    (continuum : ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ b, TwoSided b → ∀ E H,
      ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ g, BoundedData E H g → ∀ f, conservative (power γ b) g f →
        ∀ t ≥ 0, entropy (f t) - entropy (associated g) ≤ C * Real.exp (-c*t)) :
    ExponentialRelaxation := by
  intro γ hγ hγ₁ b hb E H
  have hB := two_sided_hard γ b hγ hγ₁ hb
  obtain ⟨C, hC, c, hc, hr⟩ := continuum γ hγ hγ₁ b hb E H
  obtain ⟨K, hK, ht⟩ := waiting_time hC hc
  refine ⟨C, hC, c, hc, K, hK, ?_⟩
  intro g hg
  obtain ⟨f, hf⟩ := solution γ b hB g hg.1
  have envelope (P : Ensemble) (hP : Initial g P) (hM : Master (fun _ => power γ b) P) :
      ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ (∀ N, 0 ≤ δ N) ∧ ∀ N ≥ 2, ∀ t ≥ 0,
        relativeN (P N t) (associated g) ≤ ENNReal.ofReal (C * Real.exp (-c*t) + δ N) := by
    obtain ⟨a, ha, he⟩ := offset γ b hB g P hP hM
    have hh := entropy_of_chaos ((chaos γ b hB g P hP hM).2 f hf).1
    let u := fun N t => entropyN (P (max N 2) t)
    have hu : TendstoUniformlyOn u (fun t => entropy (f t)) atTop (Ici 0) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hh ε hε, eventually_ge_atTop 2]
        with N hn hN
      unfold u
      rw [show max N 2 = N from Nat.max_eq_left hN]
      exact hn
    have hbd : ∀ N, BddAbove ((u N) '' Ici 0) :=
      fun N => bounded γ b hB g P hP hM _ (le_max_right N 2)
    obtain ⟨δ, hδ, hδ₀, hrate⟩ := rate_transfer hC.le ha hu hbd (hr g hg f hf)
    refine ⟨δ, hδ, hδ₀, ?_⟩
    intro N hN t h₀
    rw [he N hN t h₀]
    have haux := hrate N t h₀
    unfold u at haux
    rw [show max N 2 = N from Nat.max_eq_left hN] at haux
    exact ENNReal.ofReal_le_ofReal haux
  refine ⟨envelope, ?_⟩
  intro ε hε P hP hM
  obtain ⟨δ, hδ, _, hbnd⟩ := envelope P hP hM
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (ht ε hε δ hδ)
  refine ⟨max N₀ 2, ?_⟩
  intro N hN t hT
  have h₀ : 0 ≤ t := le_trans (by positivity) hT
  exact (hbnd N (le_trans (le_max_right _ _) hN) t h₀).trans
    (ENNReal.ofReal_le_ofReal (hN₀ N (le_trans (le_max_left _ _) hN) t hT))
end Kinetic
end
