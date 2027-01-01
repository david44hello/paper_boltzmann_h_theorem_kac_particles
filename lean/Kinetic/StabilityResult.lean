module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.WeakStability
public import Kinetic.WeakBoltzmann
public import Kinetic.WeakLandau
public import Kinetic.SteadyResult
public import Kinetic.BoltzmannMoments
public import Kinetic.FoldCosts

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Weak

variable {M H T γ : ℝ} {b : ℝ → ℝ} {φ u : Density}

theorem mirror_flux (hb : Angular b) (γ : ℝ) (φ u : Density) {z : Collision}
    (hz : goodAngle (impact z)) :
    fluxDensity γ (folded b) φ u z = merge (fluxDensity γ b φ u) z := by
  have hr : rateAt (power γ (folded b)) z = merge (rateAt (power γ b)) z := folded_rate hb γ hz
  have hi : incoming u (reverseOut z) = incoming u z := rfl
  simp only [fluxDensity,hr,merge]
  split_ifs
  · rw [hi,outgoing_reverse,jump_reverse]
    ring
  · ring

theorem folded_angular (hb : Angular b) (h : ComparableAngular (folded b)) : Angular (folded b) :=
  ⟨folded_meas hb.1,fun _ hθ => folded_nonneg hb hθ,Or.inl h⟩

theorem folded_production (hb : Angular b) (hu : Measurable u) :
    productionB (power γ (folded b)) u = productionB (power γ b) u := by
  unfold productionB
  congr 1
  have hm : Measurable (heat (power γ b) (fun _ => u) 0) :=
    measurable_diss (rate_meas hb.1) (incoming_meas hu) (outgoing_meas hu)
  rw [show (∫⁻ z, diss (rateAt (power γ b) z) (incoming u z) (outgoing u z) ∂collisionLaw) =
    ∫⁻ z, heat (power γ b) (fun _ => u) 0 z ∂collisionLaw from rfl,← lintegral_merge hm]
  refine lintegral_congr_ae ?_
  filter_upwards [impact_regular] with z hz
  exact folded_heat hb γ (fun _ => u) 0 hz

theorem folded_pairing (hl : -4 ≤ γ) (hg : γ < 0) (hb : Angular b) (hφ : IsTest φ)
    {κ : ℕ → ℝ} (hu : Tame M κ u) (hD : productionB (power γ b) u < ⊤) :
    pairingB γ (folded b) φ u = pairingB γ b φ u := by
  obtain ⟨w,hw,hall⟩ := whole_weight hl hg hb hφ M κ
  have hi := (flux_bound hb.1 hφ MeasurableSet.univ hu.adm hD hw (hall u hu)).1
  simp only [indicator_univ,one_mul] at hi
  unfold pairingB
  rw [← (integral_merge hi).2]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [impact_regular] with z hz
  exact mirror_flux hb γ φ u hz

theorem tame_trivial {M : ℝ} (hu : Admissible u) (hM : mass u + energy u ≤ M) :
    Tame M (fun _ => M) u := by
  refine ⟨hu,hM,fun K => (integral_mono (excess_int hu (Nat.cast_nonneg K)) hu.2.2.1
    (excess_le (Nat.cast_nonneg K) hu.2.1)).trans ?_⟩
  have := energy_nn hu
  change mass u ≤ M
  linarith

theorem folded_solution (hl : -4 ≤ γ) (hg : γ < 0) (hb : Angular b)
    (hc : ComparableAngular (folded b)) {f : Path} (h : HSolB (power γ b) f T) :
    HSolB (power γ (folded b)) f T := by
  obtain ⟨hE,h0,hfin,hcont⟩ := h
  obtain ⟨hT,hm,ha,M,hM⟩ := hE
  have ht (t) (h : t ∈ Icc 0 T) := tame_trivial (ha t h) (hM t h)
  have hs (t : ℝ) : Measurable (f t) := hm.comp measurable_prodMk_left
  have hprod : productionB (power γ (folded b)) ∘ f = productionB (power γ b) ∘ f := by
    ext t
    exact folded_production hb (hs t)
  have hfin' : total (productionB (power γ (folded b)) ∘ f) 0 T < ⊤ := by rwa [hprod]
  refine ⟨⟨hT,hm,ha,M,hM⟩,h0,hfin',?_⟩
  refine continuity_of_evolves hl hg (folded_angular hb hc) hm ht hfin' ?_
  intro φ hφ s t' hs' hst ht'
  obtain ⟨h₁,h₂⟩ := evolves_of_continuity hcont φ hφ s t' hs' hst ht'
  have hsub : Ioc s t' ⊆ Ioc 0 T := Ioc_subset_Ioc hs' ht'
  have hae : ∀ᵐ r ∂volume.restrict (Ioc s t'), pairingB γ b φ (f r) = pairingB γ (folded b) φ (f r) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (ae_lt_top' (productionB_meas (γ := γ) hb.1 hm).aemeasurable hfin.ne),
      ae_restrict_mem measurableSet_Ioc] with r hr hmem
    exact (folded_pairing hl hg hb hφ (ht r (Ioc_subset_Icc_self (hsub hmem))) hr).symm
  exact ⟨h₁.congr hae,h₂.trans (integral_congr_ae hae)⟩

/-- Conservation for all admitted kernels, the folded ones included. -/
theorem conserves_admitted (hl : -4 ≤ γ) (hg : γ < 0) (hT : 0 < T) {K : Dynamics} (hK : Admits K) :
    Conserves γ K T := by
  cases K with
  | landau => exact landau_conserves hl hg hT
  | boltzmann b =>
    have hb : Angular b := hK
    rcases hb.2.2 with hc|hc
    · exact boltzmann_conserves hl hg hb.1 hb.2.1 (Transport.comparable_finite hc) hT
    · intro f hf
      have hb' := folded_angular hb hc
      exact boltzmann_conserves hl hg hb'.1 hb'.2.1 (Transport.comparable_finite hc) hT f
        (folded_solution hl hg hb hc hf)

theorem sol_measurable {K : Dynamics} (hK : Admits K) {f : Path} (h : Sol γ K f T) :
    AEMeasurable (prodD γ K ∘ f) (volume.restrict (Ioc 0 T)) := by
  cases K with
  | boltzmann b => exact (productionB_meas (γ := γ) (show Angular b from hK).1 h.1.2.1).aemeasurable
  | landau =>
    obtain ⟨G,hG,_⟩ := h.2.2.2
    exact productionL_meas h.1.2.1 (hG.mono fun t ht => gradient_congr ht (selected_ae ht).symm)

theorem sol_data {K : Dynamics} {f : Path} (h : Sol γ K f T) :
    EntropyFinite (f 0) ∧ total (prodD γ K ∘ f) 0 T < ⊤ := by
  cases K <;> exact ⟨h.2.1,h.2.2.1⟩

/-- Every solution is a run with the bounds of its initial data. -/
theorem run_of_sol (hl : -4 ≤ γ) (hg : γ < 0) (hT : 0 < T) {K : Dynamics} (hK : Admits K)
    {f : Path} (h : Sol γ K f T) (hM : mass (f 0) + energy (f 0) ≤ M) (hH : entropy (f 0) ≤ H) :
    Run M H T (prodD γ K) f := by
  have hE := sol_energy h
  have hb := balance_of_sol hl hg hT hK h
  refine ⟨hT,hE.2.1,hE.2.2.1,fun t ht => ?_,hb.1,hH,sol_measurable hK h,(sol_data h).2,fun t ht => ?_⟩
  · obtain ⟨h₁,_,h₂⟩ := conserves_admitted hl hg hT hK f h t ht
    rw [h₁,h₂]
    exact hM
  · exact (hb.2 0 t le_rfl ht.1 ht.2).2.le

/-- The weak right side of both equations. -/
def pairing (γ : ℝ) : Dynamics → Density → Density → ℝ
  | .boltzmann b => pairingB γ b
  | .landau => pairingL γ

theorem evolves_of_sol {K : Dynamics} {f : Path} (h : Sol γ K f T) : Evolves (pairing γ K) f T := by
  cases K with
  | boltzmann b => exact evolves_of_continuity h.2.2.2
  | landau => exact evolves_of_landau h

theorem production_lower (hg : γ < 0) {K : Dynamics} (hK : Admits K) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop (𝓝 0)) {g : ℕ → Density} {h : Density} (hgt : ∀ n, Tame M κ (g n))
    (hh : Tame M κ h) (hw : WeakL1 g h) {C : ℝ≥0∞} (hC : ∀ n, prodD γ K (g n) ≤ C) :
    prodD γ K h ≤ C := by
  cases K with
  | boltzmann b => exact productionB_lower hκ hgt hh hw (show Angular b from hK).1 hC
  | landau => exact productionL_lower hg hκ hgt hh hw hC

/-- One equation is stable in the sense of the abstract theorem. -/
theorem passage_fixed (hl : -4 ≤ γ) (hg : γ < 0) {K : Dynamics} (hK : Admits K) (M H : ℝ) :
    Passage M H (fun _ => prodD γ K) (prodD γ K) (fun _ => pairing γ K) (pairing γ K) := by
  have hκ := entropyLevel_limit M H
  have hlow : ∀ (g : ℕ → Density) h, (∀ n, Tame M (entropyLevel M H) (g n)) →
      Tame M (entropyLevel M H) h → WeakL1 g h → ∀ C, (∀ n, prodD γ K (g n) ≤ C) → prodD γ K h ≤ C :=
    fun g h hgt hh hw C hC => production_lower hg hK hκ hgt hh hw hC
  cases K with
  | boltzmann b =>
    have hb : Angular b := hK
    exact ⟨pairingB_dominated hl hg hb,pairingB_dominated hl hg hb,pairingB_approximable hl hg hb,
      fun _ _ => hlow,hlow,fun φ hφ w hw => by
        have := time_pairing_meas (γ := γ) hb.1 hφ MeasurableSet.univ hw
        simp only [indicator_univ,one_mul] at this
        exact this⟩
  | landau => exact ⟨pairingL_dominated hl hg,pairingL_dominated hl hg,pairingL_approximable hl hg,
      fun _ _ => hlow,hlow,fun φ hφ w hw => pairingL_time hφ hw⟩

/-- The limit of the weak equation with finite production is a solution. -/
theorem sol_of_evolves (hl : -4 ≤ γ) (hg : γ < 0) {K : Dynamics} (hK : Admits K) {f : Path}
    (hE : EnergyBound f T) {κ : ℕ → ℝ} (hf : ∀ t ∈ Icc 0 T, Tame M κ (f t)) (h0 : EntropyFinite (f 0))
    (hdm : AEMeasurable (prodD γ K ∘ f) (volume.restrict (Ioc 0 T)))
    (hfin : total (prodD γ K ∘ f) 0 T < ⊤) (h : Evolves (pairing γ K) f T) : Sol γ K f T := by
  cases K with
  | boltzmann b => exact ⟨hE,h0,hfin,continuity_of_evolves hl hg hK hE.2.1 hf hfin h⟩
  | landau => exact landau_of_evolves hl hg hE hf h0 hdm hfin h

end Weak

/-- Corollary 5.2. -/
theorem stability_result : corStability := by
  intro γ hl hg K hK T hT u g hu hsol
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  obtain ⟨M,H,hM,hH⟩ := Weak.initial_bounds hu fun n => (sol_energy (hsol n)).2.2.1 0 h0
  have hrun (n) := Weak.run_of_sol hl hg hT hK (hsol n) (hM n) (hH n)
  have hev (n) := Weak.evolves_of_sol (hsol n)
  have hp := Weak.passage_fixed hl hg hK M H
  have hS : ∀ f, EnergyBound f T → (∀ t ∈ Icc 0 T, Weak.Tame M (Weak.entropyLevel M H) (f t)) →
      EntropyFinite (f 0) → AEMeasurable (prodD γ K ∘ f) (volume.restrict (Ioc 0 T)) →
      total (prodD γ K ∘ f) 0 T < ⊤ → Weak.Evolves (Weak.pairing γ K) f T →
      Sol γ K f T ∧ Balance f (prodD γ K ∘ f) T := by
    intro f h₁ h₂ h₃ h₄ h₅ h₆
    have hs := Weak.sol_of_evolves hl hg hK h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨hs,balance_of_sol hl hg hT hK hs⟩
  obtain ⟨p,hpm,f,hf,_,hft,hfg,hlim⟩ := hp.subsequence hrun hev hu hS
  exact ⟨f,hf,hfg,⟨p,hpm,hlim⟩,fun hν => hp.whole hrun hev hu hS hν hft hpm hlim⟩

end Kinetic
end
