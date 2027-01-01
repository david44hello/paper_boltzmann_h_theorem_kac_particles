module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFixedGroup
public import Kinetic.KacFixedOne
public import Kinetic.KacStarts

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Fixed
open Flow

/-! A fixed number of particles without cut-off. -/

/-- The sum of the velocities and the sum of their squares. -/
def sums {N : ℕ} (V : State N) : Vel × ℝ := (∑ i, V i,∑ i, ‖V i‖^2)

/-- The system of `N` particles with the cut-off `r` has the solution `U` with the initial state `P₀`. -/
def Solves {N : ℕ} (γ : ℝ) (b : ℝ → ℝ) (r : ℝ) (P₀ : Law N) (U : ℝ → Law N) : Prop :=
  U 0 =ᵐ[volume] P₀ ∧ MasterAt (cutoff γ b (ENNReal.ofReal r)) U

/-- Lemma 12.1. For a fixed number of particles the solutions with a cut-off converge in `L¹` at each time if the cut-off is removed. The limits are given by
a semigroup of contractions on `L¹`. They are symmetric probability densities, the law of the conserved sums is constant, and the entropy inequality holds. -/
def lemmaFixed : Prop := ∀ N ≥ 2, ∀ (γ : ℝ) (b : ℝ → ℝ), Measurable b →
  ∃ S : ℝ → Lp ℂ 1 (volume : Measure (State N)) →L[ℂ] Lp ℂ 1 (volume : Measure (State N)),
    (S 0 = 1 ∧ (∀ s t, 0 ≤ s → 0 ≤ t → S (s+t) = S s ∘L S t) ∧ ∀ t, 0 ≤ t → ‖S t‖ ≤ 1) ∧
    ∀ P₀ : Law N, SymmetricProb P₀ → FiniteN P₀ →
      (∀ r, ∃ U, Solves γ b r P₀ U ∧ ∀ U', Solves γ b r P₀ U' → ∀ t ≥ 0, U' t =ᵐ[volume] U t) ∧
      ∃ P : ℝ → Law N, P 0 =ᵐ[volume] P₀ ∧
        (∀ U : ℝ → ℝ → Law N, (∀ r > 0, Solves γ b r P₀ (U r)) → ∀ t ≥ 0, Tendsto (fun r => ∫ V, |U r t V - P t V|) atTop (𝓝 0)) ∧
        (∀ F : Lp ℂ 1 (volume : Measure (State N)), (F =ᵐ[volume] fun V => (P₀ V : ℂ)) → ∀ t ≥ 0, S t F =ᵐ[volume] fun V => (P t V : ℂ)) ∧
        (∀ t ≥ 0, SymmetricProb (P t) ∧ FiniteN (P t) ∧ (lawOf (P t)).map sums = (lawOf P₀).map sums) ∧
        ∀ s t, 0 ≤ s → s < t → (∫⁻ τ in Ioc s t, productionN (power γ b) (P τ)) < ⊤ ∧
          entropyN (P t) + (∫⁻ τ in Ioc s t, productionN (power γ b) (P τ)).toReal ≤ entropyN (P s)

variable {n : ℕ} {γ : ℝ} {b : ℝ → ℝ}

theorem solves_dens (hb : Measurable b) {P₀ : Law (n+2)} (h : SymmetricProb P₀) {r : ℝ} {U : ℝ → Law (n+2)} (hU : Solves γ b r P₀ U) {t : ℝ} (ht : 0 ≤ t) :
    U t =ᵐ[volume] dens (cutOrbit γ hb (atom P₀ h.2.2.1) t r) := by
  have hM := mild_cutoff (γ := γ) hb (r := ENNReal.ofReal r) ENNReal.ofReal_lt_top
  obtain ⟨Q,h₁,h₂,h₃⟩ := orbit_version hM (cutoff_fair _) (good_atom h)
  have hQ := orbit_master hM (cutoff_fair _) (good_atom h) h₁ h₂ h₃
  have hQ0 : Q 0 =ᵐ[volume] P₀ := by
    refine (h₃ 0 le_rfl).trans ?_
    rw [orbit_zero]; exact atom_dens h
  exact (master_unique hM hU.2 hQ (hU.1.trans hQ0.symm) ht).trans (h₃ t ht)

theorem solves_exists (hb : Measurable b) {P₀ : Law (n+2)} (h : SymmetricProb P₀) (r : ℝ) : ∃ U, Solves γ b r P₀ U := by
  have hM := mild_cutoff (γ := γ) hb (r := ENNReal.ofReal r) ENNReal.ofReal_lt_top
  obtain ⟨Q,h₁,h₂,h₃⟩ := orbit_version hM (cutoff_fair _) (good_atom h)
  refine ⟨Q,(h₃ 0 le_rfl).trans ?_,orbit_master hM (cutoff_fair _) (good_atom h) h₁ h₂ h₃⟩
  rw [orbit_zero]; exact atom_dens h

/-- The inequality for the entropies from the one for the relative entropies. -/
theorem herd_entropy {B : Kernel} {u : Vel} {θ : ℝ} (hθ : 0 < θ) {P : ℝ → Law (n+2)} (h : Herd B (maxwellian 1 u θ) P) (h0 : FiniteN (P 0)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫⁻ τ in Ioc s t, productionN B (P τ)) < ⊤ ∧ entropyN (P t) + (∫⁻ τ in Ioc s t, productionN B (P τ)).toReal ≤ entropyN (P s) := by
  have ht := hs.trans hst
  have hd := h.drop s t hs hst
  obtain ⟨e₁,p₁⟩ := relative_formula (u := u) hθ (h.sym t ht) (herd_finite hθ h h0 ht)
  obtain ⟨e₂,p₂⟩ := relative_formula (u := u) hθ (h.sym s hs) (herd_finite hθ h h0 hs)
  rw [e₁,e₂,herd_tilt hθ h ht,herd_tilt hθ h hs] at hd
  rw [herd_tilt hθ h ht] at p₁
  rw [herd_tilt hθ h hs] at p₂
  have hlt : (∫⁻ τ in Ioc s t, productionN B (P τ)) < ⊤ := (le_add_self.trans hd).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hlt,?_⟩
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hlt.ne,ENNReal.toReal_ofReal p₁,ENNReal.toReal_ofReal p₂] at this
  linarith

theorem fixed_printed : lemmaFixed := by
  intro N hN γ b hb
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hN
  obtain ⟨S,hS,hl⟩ := group_exists (n := n) (γ := γ) hb
  refine ⟨S,⟨hS.zero,hS.add,hS.contract⟩,fun P₀ h hfin => ⟨fun r => ?_,?_⟩⟩
  · obtain ⟨U,hU⟩ := solves_exists (γ := γ) hb h r
    exact ⟨U,hU,fun U' hU' t ht => (solves_dens hb h hU' ht).trans (solves_dens hb h hU ht).symm⟩
  obtain ⟨h₀,hG,hA⟩ := approx_of_limit (w := fun t => S t (atom P₀ h.2.2.1)) hb h fun t ht => hl t ht _
  obtain ⟨P,hH,hP,-⟩ := herd_of_approx hb hA (u := 0) one_pos
  have hP0 : P 0 =ᵐ[volume] P₀ := (hP 0 le_rfl).trans h₀
  have hfin0 : FiniteN (P 0) := by
    constructor
    · refine hfin.1.congr ?_
      filter_upwards [hP0] with V a
      rw [a]
    · refine hfin.2.congr ?_
      filter_upwards [hP0] with V a
      rw [a]
  refine ⟨P,hP0,fun U hU t ht => ?_,fun F hF t ht => ?_,fun t ht => ⟨hH.sym t ht,herd_finite one_pos hH hfin0 ht,?_⟩,
    fun s t hs hst => herd_entropy one_pos hH hfin0 hs hst.le⟩
  · refine squeeze_zero' (Eventually.of_forall fun r => integral_nonneg fun _ => abs_nonneg _) ?_ (tendsto_iff_norm_sub_tendsto_zero.mp (hl t ht (atom P₀ h.2.2.1)))
    filter_upwards [eventually_gt_atTop 0] with r hr
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (dens_gap _ _)
    filter_upwards [solves_dens hb h (hU r hr) ht,hP t ht] with V a c
    rw [a,c]
  · have e : F = atom P₀ h.2.2.1 := Lp.ext (hF.trans (atom_coe P₀ h.2.2.1).symm)
    rw [e]
    filter_upwards [(hG t ht).coe,hP t ht] with V a c
    rw [a,c]
  · rw [← lawOf_congr hP0]
    exact herd_map hH ht

end Kinetic.Kac.Fixed
end
