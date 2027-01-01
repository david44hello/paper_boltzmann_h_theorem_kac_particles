module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MildApprox
public import Kinetic.TailLandau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Tail

open Weak Graze

variable {b : ℝ → ℝ} {γ M B : ℝ} {u φ : Density}

/-- A common bound for the jumps of all mild tests. -/
def jumpBound (B : ℝ) (z : Collision) : ℝ := B * (bow (impact z) * (‖z.1.2‖ * min ‖z.1.2‖ 1))

theorem bow_nn (z : Collision) : 0 ≤ bow (impact z) :=
  le_min (Real.arccos_nonneg _) (sub_nonneg.mpr (Real.arccos_le_pi _))

theorem jump_le (h : Mild φ B) (z : Collision) : |jump φ z| ≤ jumpBound B z := by
  obtain ⟨h₁,h₂⟩ := mild_bow h z
  unfold jumpBound
  rcases le_total ‖z.1.2‖ 1 with hk|hk
  · rw [min_eq_left hk,← sq]
    exact h₂
  · rw [min_eq_right hk,mul_one]
    exact h₁

theorem jumpBound_meas (B : ℝ) : Measurable (jumpBound B) :=
  ((bow_meas.comp impact_meas).mul (by fun_prop)).const_mul B

theorem boltz_majorant (hl : -4 ≤ γ) (hg : γ < 0) (hb : Good b) (B M : ℝ) :
    ∃ A, 0 ≤ A ∧ ∀ u, Admissible u → mass u + energy u ≤ M → productionB (power γ b) u < ⊤ →
      Integrable (fun z => rateAt (power γ b) z * (incoming u z - outgoing u z) * jumpBound B z) collisionLaw ∧
      (∫ z, |rateAt (power γ b) z * (incoming u z - outgoing u z) * jumpBound B z| ∂collisionLaw) ≤
        4 * (A * Real.sqrt (productionB (power γ b) u).toReal) := by
  obtain ⟨K,hK,hgr⟩ := heavy_growth hl hg B 1 zero_lt_one
  let w := 2 * ((bowMoment b).toReal * (K * M^2 + 5*M^2))
  have hw : 0 ≤ w := by have : 0 ≤ (bowMoment b).toReal := ENNReal.toReal_nonneg
                        positivity
  refine ⟨Real.sqrt w/2,by positivity,fun u hu hM hD => ?_⟩
  obtain ⟨hi,hm⟩ := growth_int (heavy_meas γ B) (heavy_nn γ B) hK hgr hu
  have hq : Measurable (fun z : Collision => b (impact z) * bow (impact z) ^ 2 * heavy γ B z.1) :=
    ((hb.meas.comp impact_meas).mul ((bow_meas.comp impact_meas).pow_const 2)).mul
      ((heavy_meas γ B).comp measurable_fst)
  have h := flux_weighted (j := jumpBound B) hb.meas (jumpBound_meas B) hu hD (W := fun _ => 1)
    measurable_const (fun _ => zero_le_one) (by
      unfold productionB
      simp only [ENNReal.ofReal_one,one_mul]
      rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]) hD hw hq
    (fun z => mul_nonneg (mul_nonneg (hb.nn _) (sq_nonneg _)) (heavy_nn _ _ _)) (fun z _ => by
      rw [rate_power hb.nn,one_mul]
      refine le_of_eq ?_
      unfold jumpBound heavy
      ring) (by
      rw [bow_weight hb.meas hb.nn (heavy_meas γ B) (heavy_nn γ B) (fun c k l h => by simp only [heavy,h]) hu hi,
        ← ENNReal.ofReal_toReal hb.fin.ne,← ENNReal.ofReal_mul ENNReal.toReal_nonneg,two_ofReal]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_left (hm (tame_trivial hu hM)) (ENNReal.toReal_nonneg (a := bowMoment b))
      simp only [w]
      linarith)
  refine ⟨h.1,h.2.trans (le_of_eq ?_)⟩
  ring

/-- The bounds and the continuity of the weak right side for test functions without decay. -/
structure Extends (γ : ℝ) (K : Dynamics) : Prop where
  bound : ∀ B M, ∃ A, 0 ≤ A ∧ ∀ φ, Mild φ B → ∀ u, Admissible u → mass u + energy u ≤ M →
    prodD γ K u < ⊤ → |pairing γ K φ u| ≤ A * Real.sqrt (prodD γ K u).toReal
  limit : ∀ (ψ : ℕ → Density) φ B, (∀ n, Mild (ψ n) B) → Mild φ B → (∀ v, ∀ᶠ n in atTop, ψ n =ᶠ[𝓝 v] φ) →
    ∀ u, Admissible u → prodD γ K u < ⊤ →
      Tendsto (fun n => pairing γ K (ψ n) u) atTop (𝓝 (pairing γ K φ u))

theorem extends_good (hl : -4 ≤ γ) (hg : γ < 0) (hb : Good b) : Extends γ (.boltzmann b) := by
  have hpt {φ : Density} {B : ℝ} (hφ : Mild φ B) (u : Density) (z : Collision) :
      ‖fluxDensity γ b φ u z‖ ≤ |rateAt (power γ b) z * (incoming u z - outgoing u z) * jumpBound B z| := by
    have h0 : 0 ≤ jumpBound B z := (abs_nonneg _).trans (jump_le hφ z)
    rw [Real.norm_eq_abs,fluxDensity,abs_mul,abs_mul (rateAt (power γ b) z * (incoming u z - outgoing u z)),
      abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (jump_le hφ z) (abs_nonneg _)
  refine ⟨fun B M => ?_,fun ψ φ B hψ hφ hv u hu hD => ?_⟩
  · obtain ⟨A,hA,h⟩ := boltz_majorant hl hg hb B M
    refine ⟨A,hA,fun φ hφ u hu hM hD => ?_⟩
    obtain ⟨h₁,h₂⟩ := h u hu hM hD
    have h₃ := norm_integral_le_of_norm_le h₁.abs (ae_of_all _ (hpt hφ u))
    change |(∫ z, fluxDensity γ b φ u z ∂collisionLaw)/4| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),div_le_iff₀ (by norm_num)]
    rw [Real.norm_eq_abs] at h₃
    refine (h₃.trans h₂).trans (le_of_eq ?_)
    change 4 * (A * Real.sqrt (productionB (power γ b) u).toReal) =
      A * Real.sqrt (productionB (power γ b) u).toReal * 4
    ring
  · obtain ⟨A,hA,h⟩ := boltz_majorant hl hg hb B (mass u + energy u)
    obtain ⟨h₁,_⟩ := h u hu le_rfl hD
    refine Tendsto.div_const (tendsto_integral_of_dominated_convergence _ (fun n => ?_) h₁.abs
      (fun n => ae_of_all _ (hpt (hψ n) u)) (ae_of_all _ fun z => ?_)) 4
    · exact (((rate_meas hb.meas).mul ((incoming_meas hu.1).sub (outgoing_meas hu.1))).mul
        (hψ n).jump_meas).aestronglyMeasurable
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [mild_jump_limit hv z] with n hn
      simp only [fluxDensity,hn]

theorem extends_landau (hl : -4 ≤ γ) (hg : γ < 0) : Extends γ .landau := by
  have hy (B : ℝ) (hB : 0 ≤ B) (u : Density) (hu : Admissible u) (hD : productionL γ u < ⊤) :
      Integrable (fun p : Pair => ‖p.2‖ ^ γ * ‖selected u p‖ * (2*B*(‖p.2‖ * min ‖p.2‖ 1))) ∧
      ∀ K, 0 ≤ K → (∀ z : Pair, heavy γ (2*B) z ≤ K + 1 * ‖z.2‖^2) → ∀ M, mass u + energy u ≤ M →
        (∫ p : Pair, ‖p.2‖ ^ γ * ‖selected u p‖ * (2*B*(‖p.2‖ * min ‖p.2‖ 1))) ≤
          Real.sqrt (K*M^2+5*M^2) * Real.sqrt (productionL γ u).toReal := by
    obtain ⟨K₀,hK₀,hgr₀⟩ := heavy_growth hl hg (2*B) 1 zero_lt_one
    have hqi := (growth_int (heavy_meas γ (2*B)) (heavy_nn γ (2*B)) hK₀ hgr₀ hu).1
    have h := landau_weighted hu hD (y := fun p : Pair => 2*B*(‖p.2‖ * min ‖p.2‖ 1)) (by fun_prop)
      (fun p => by positivity) (W := fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ => le_rfl)
      (heavy_meas γ (2*B)) (heavy_nn γ (2*B)) (fun p _ => by rw [one_mul]; exact le_rfl) hqi
    refine ⟨h.1,fun K hK hgr M hM => h.2.trans ?_⟩
    have h₁ := (growth_int (heavy_meas γ (2*B)) (heavy_nn γ (2*B)) hK hgr hu).2 (tame_trivial hu hM)
    simp only [one_mul]
    have h₂ : (∫ p, landauDensity γ u p) ≤ (productionL γ u).toReal := by
      have := (landau_real hu hD).2
      have h0 : 0 ≤ ∫ p, landauDensity γ u p := integral_nonneg fun p => landauDensity_nn hu p
      linarith
    rw [mul_comm]
    exact mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hgrad {φ : Density} {B : ℝ} (hφ : Mild φ B) (p : Pair) :
      ‖testL φ p‖ ≤ 2*B*(‖p.2‖ * min ‖p.2‖ 1) := by
    have hB := hφ.nn
    refine le_of_sq_le_sq ?_ (by positivity)
    have hi (i : Fin 3) := pow_le_pow_left₀ (abs_nonneg _)
      (testL_component_bound hφ.smooth hφ.nn hφ.der hφ.lip p i) 2
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,Fin.sum_univ_three]
    have := hi 0
    have := hi 1
    have := hi 2
    have : 0 ≤ (B*(‖p.2‖ * min ‖p.2‖ 1))^2 := sq_nonneg _
    nlinarith
  have hpt {φ : Density} {B : ℝ} (hφ : Mild φ B) (u : Density) (p : Pair) :
      ‖inner ℝ ((-(‖p.2‖ ^ γ)) • selected u p) (testL φ p)‖ ≤
        ‖p.2‖ ^ γ * ‖selected u p‖ * (2*B*(‖p.2‖ * min ‖p.2‖ 1)) := by
    rw [Real.norm_eq_abs]
    exact (inner_bound γ u φ p).trans (mul_le_mul_of_nonneg_left (hgrad hφ p) (by positivity))
  refine ⟨fun B M => ?_,fun ψ φ B hψ hφ hv u hu hD => ?_⟩
  · obtain ⟨K,hK,hgr⟩ := heavy_growth hl hg (2*B) 1 zero_lt_one
    refine ⟨2*Real.sqrt (K*M^2+5*M^2),by positivity,fun φ hφ u hu hM hD => ?_⟩
    obtain ⟨h₁,h₂⟩ := hy B hφ.nn u hu hD
    have h₃ := norm_integral_le_of_norm_le h₁ (ae_of_all _ (hpt hφ u))
    rw [Real.norm_eq_abs] at h₃
    have h₄ := h₃.trans (h₂ K hK hgr M hM)
    change |2 * ∫ p, inner ℝ ((-(‖p.2‖ ^ γ)) • selected u p) (testL φ p)| ≤
      2*Real.sqrt (K*M^2+5*M^2) * Real.sqrt (productionL γ u).toReal
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  · obtain ⟨h₁,_⟩ := hy B hφ.nn u hu hD
    have hpm : Measurable (fun z : Pair => ‖z.2‖ ^ γ) := by fun_prop
    refine Tendsto.const_mul 2 (tendsto_integral_of_dominated_convergence _ (fun n => ?_) h₁
      (fun n => ae_of_all _ (hpt (hψ n) u)) (ae_of_all _ fun p => ?_))
    · exact ((hpm.neg.smul (selected_meas hu.1)).inner (Weak.testL_meas (hψ n).smooth)).aestronglyMeasurable
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [mild_gradient_limit (fun n => (hψ n).smooth) hφ.smooth hv p] with n hn
      rw [hn]

theorem pairing_max (γ : ℝ) (b : ℝ → ℝ) (φ u : Density) :
    pairingB γ (fun θ => max 0 (b θ)) φ u = pairingB γ b φ u := by
  simp only [pairingB,fluxDensity,power_max]

/-- All active kernels allow test functions without decay. -/
theorem extends_active (hl : -4 ≤ γ) (hg : γ < 0) {K : Dynamics} (hK : Active K) : Extends γ K := by
  cases K with
  | landau => exact extends_landau hl hg
  | boltzmann b =>
    obtain ⟨h₁,h₂⟩ := extends_good hl hg (good_of_angular hK.1 hK.2)
    simp only [pairing,pairing_max,prodD,power_max] at h₁ h₂
    exact ⟨h₁,h₂⟩

theorem admits_of_active {K : Dynamics} (hK : Active K) : Admits K := by
  cases K with
  | landau => trivial
  | boltzmann b => exact hK.1

/-- The weak equation for bounded test functions without decay. -/
theorem weak_mild (hl : -4 ≤ γ) (hg : γ < 0) {K : Dynamics} (hK : Active K) {T : ℝ} {f : Path}
    (h : Sol γ K f T) {C : ℝ} (hφ : Mild φ B) (hC : ∀ v, |φ v| ≤ C) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t ≤ T) : IntegrableOn (fun r => pairing γ K φ (f r)) (Ioc s t) ∧
      (∫ v, φ v * f t v) - (∫ v, φ v * f s v) = ∫ r in Ioc s t, pairing γ K φ (f r) := by
  obtain ⟨ψ,A,h₁,h₂,h₃,h₄,h₅⟩ := mild_approx hφ hC
  have hK' := admits_of_active hK
  have hE := sol_energy h
  obtain ⟨hT,hfm,hadm,M,hM⟩ := hE
  have hev := evolves_of_sol h
  have hext := extends_active hl hg hK
  obtain ⟨D,hD0,hD⟩ := hext.bound A M
  have hsub : Ioc s t ⊆ Ioc 0 T := Ioc_subset_Ioc hs ht
  have hdm := sol_measurable hK' h
  have hfin := (sol_data h).2
  have hdi : IntegrableOn (fun r => (prodD γ K (f r)).toReal) (Ioc s t) :=
    IntegrableOn.mono_set (integrable_toReal_of_lintegral_ne_top hdm hfin.ne) hsub
  have hgood : ∀ᵐ r ∂volume.restrict (Ioc s t), Admissible (f r) ∧ mass (f r) + energy (f r) ≤ M ∧
      prodD γ K (f r) < ⊤ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (ae_lt_top' hdm hfin.ne),
      ae_restrict_mem measurableSet_Ioc] with r hr hm
    have := Ioc_subset_Icc_self (hsub hm)
    exact ⟨hadm r this,hM r this,hr⟩
  have hlim : ∀ᵐ r ∂volume.restrict (Ioc s t), Tendsto (fun n => pairing γ K (ψ n) (f r)) atTop
      (𝓝 (pairing γ K φ (f r))) := hgood.mono fun r hr => hext.limit ψ φ A h₂ h₃ h₅ _ hr.1 hr.2.2
  have hi (n) := (hev (ψ n) (h₁ n) s t hs hst ht).1
  have hb := (root_int hdi).const_mul D
  have hdom (n) : ∀ᵐ r ∂volume.restrict (Ioc s t), ‖pairing γ K (ψ n) (f r)‖ ≤
      D * Real.sqrt (prodD γ K (f r)).toReal := hgood.mono fun r hr => hD _ (h₂ n) _ hr.1 hr.2.1 hr.2.2
  have hφm : AEStronglyMeasurable (fun r => pairing γ K φ (f r)) (volume.restrict (Ioc s t)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable) hlim
  refine ⟨hb.mono' hφm (hgood.mono fun r hr => hD _ h₃ _ hr.1 hr.2.1 hr.2.2),?_⟩
  have hR := tendsto_integral_of_dominated_convergence _ (fun n => (hi n).aestronglyMeasurable) hb hdom hlim
  have hL (r : ℝ) (hr : r ∈ Icc 0 T) : Tendsto (fun n => ∫ v, ψ n v * f r v) atTop (𝓝 (∫ v, φ v * f r v)) := by
    refine tendsto_integral_of_dominated_convergence (fun v => C * f r v)
      (fun n => ((h₂ n).smooth.continuous.measurable.mul (hadm r hr).1).aestronglyMeasurable)
      ((hadm r hr).2.2.1.const_mul C) (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => ?_)
    · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ((hadm r hr).2.1 v)]
      exact mul_le_mul_of_nonneg_right (h₄ n v) ((hadm r hr).2.1 v)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [h₅ v] with n hn
      rw [hn.eq_of_nhds]
  have hsm : s ∈ Icc 0 T := ⟨hs,hst.le.trans ht⟩
  have htm : t ∈ Icc 0 T := ⟨hs.trans hst.le,ht⟩
  refine tendsto_nhds_unique ((hL t htm).sub (hL s hsm)) (hR.congr fun n => ?_)
  rw [← (hev (ψ n) (h₁ n) s t hs hst ht).2,test_difference (h₁ n) (hadm t htm).2.2.1 (hadm s hsm).2.2.1]

end Tail

end Kinetic
end
