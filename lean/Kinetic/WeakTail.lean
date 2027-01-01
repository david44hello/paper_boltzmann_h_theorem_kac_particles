module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.WeakPair
public import Kinetic.MetricSubquadratic
public import Kinetic.MetricDual

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Weak

variable {M C : ℝ} {κ : ℕ → ℝ}

theorem binary_velocity (Φ : Pair → ℝ) (u : Density) : (∫ z : Pair, Φ z * binaryDensity u z) =
    ∫ z : Pair, Φ (velocityEquiv.symm z) * (u z.1 * u z.2) := by
  rw [← coordinate_volume.integral_comp' (fun z : Pair => Φ (velocityEquiv.symm z) * (u z.1 * u z.2))]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [MeasurableEquiv.symm_apply_apply]
  rfl

/-- Bounded functions of two velocities that tend to zero almost everywhere. -/
theorem pair_vanish (hκ : Tendsto κ atTop (𝓝 0)) {g : ℕ → Density} (hg : ∀ n, Tame M κ (g n))
    {Ψ : ℕ → Pair → ℝ} (hm : ∀ n, Measurable (Ψ n)) (hb : ∀ n z, |Ψ n z| ≤ C)
    (h : ∀ᵐ z : Pair, Tendsto (fun n => Ψ n z) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z : Pair, Ψ n z * binaryDensity (g n) z) atTop (𝓝 0) := by
  simp_rw [binary_velocity]
  let Φ (n : ℕ) (z : Pair) := Ψ n (velocityEquiv.symm z)
  have hΦm (n) : Measurable (Φ n) := (hm n).comp velocityEquiv.symm.measurable
  have hΦb (n z) : |Φ n z| ≤ C := hb _ _
  have hae : ∀ᵐ z : Pair, Tendsto (fun n => Φ n z) atTop (𝓝 0) :=
    (coordinate_volume.symm velocityEquiv).quasiMeasurePreserving.ae h
  have hae' : ∀ᵐ v : Vel, ∀ᵐ w : Vel, Tendsto (fun n => Φ n (v,w)) atTop (𝓝 0) :=
    Measure.ae_ae_of_ae_prod (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel)) hae
  let G (n : ℕ) (v : Vel) := ∫ w, Φ n (v,w) * g n w
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0 0)
  have hs (n) (v : Vel) : Measurable (fun w => Φ n (v,w)) := (hΦm n).comp measurable_prodMk_left
  have hGm (n) : Measurable (G n) := (((hΦm n).mul
    ((hg n).adm.1.comp measurable_snd)).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hGb (n) (v : Vel) : |G n v| ≤ C * M := by
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono (bounded_int (hg n).adm.2.2.1 (hs n v) fun w => hΦb _ _).abs
      ((hg n).adm.2.2.1.const_mul C) fun w => ?_).trans ?_
    · simp only [abs_mul,abs_of_nonneg ((hg n).adm.2.1 w)]
      exact mul_le_mul_of_nonneg_right (hΦb _ _) ((hg n).adm.2.1 w)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hg n).mass_le hC
  have hGl : ∀ᵐ v, Tendsto (fun n => G n v) atTop (𝓝 0) :=
    hae'.mono fun v hv => tame_vanish hκ (fun n => hs n v) (fun n w => hΦb _ _) hv hg
  refine (tame_vanish hκ hGm hGb hGl hg).congr fun n => ?_
  have hi : Integrable (fun z : Pair => Φ n z * (g n z.1 * g n z.2)) :=
    ((hg n).adm.2.2.1.mul_prod (hg n).adm.2.2.1).bdd_mul (c := C) (hΦm n).aestronglyMeasurable
      (ae_of_all _ (hΦb n))
  symm
  refine (integral_prod (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel)) _ hi).trans ?_
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [G]
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  ring

/-- The same uniformly in the controlled family. -/
theorem pair_uniform (hκ : Tendsto κ atTop (𝓝 0)) (M : ℝ) {Ψ : ℕ → Pair → ℝ}
    (hm : ∀ n, Measurable (Ψ n)) (hb : ∀ n z, |Ψ n z| ≤ C)
    (h : ∀ᵐ z : Pair, Tendsto (fun n => Ψ n z) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u, Tame M κ u → ∫ z : Pair, Ψ n z * binaryDensity u z < ε := by
  by_contra hn
  rw [not_eventually] at hn
  obtain ⟨p,hp,hf⟩ := extraction_of_frequently_atTop hn
  push Not at hf
  choose u hu hl using hf
  have := pair_vanish hκ hu (Ψ := fun n => Ψ (p n)) (fun n => hm _) (fun n => hb _)
    (h.mono fun z hz => hz.comp hp.tendsto_atTop)
  obtain ⟨n,hn⟩ := (this.eventually (gt_mem_nhds hε)).exists
  exact absurd hn (not_lt.mpr (hl n))

theorem binary_nn {u : Density} (hu : Admissible u) (z : Pair) : 0 ≤ binaryDensity u z :=
  mul_nonneg (hu.2.1 _) (hu.2.1 _)

theorem moment_le {u : Density} (hu : Tame M κ u) :
    (∫ z : Pair, ‖z.2‖^2 * binaryDensity u z) ≤ 5*M^2 := by
  have h := binary_moment_bound hu.adm hu.bound
  have hi := (binary_moment hu.adm).1
  have hle : ENNReal.ofReal (∫ z : Pair, ‖z.2‖^2 * binaryDensity u z) ≤ ENNReal.ofReal (5*M^2) := by
    refine le_trans ?_ h
    rw [ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (binary_nn hu.adm z))]
    unfold pairMoment
    refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
    have := binary_nn hu.adm z
    nlinarith
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

/-- Weights that grow less than quadratically and vanish almost everywhere are uniformly small. -/
theorem growing_uniform (hκ : Tendsto κ atTop (𝓝 0)) (M : ℝ) {Ψ : ℕ → Pair → ℝ}
    (hm : ∀ n, Measurable (Ψ n)) (h0 : ∀ n z, 0 ≤ Ψ n z)
    (hb : ∀ δ > 0, ∃ K, 0 ≤ K ∧ ∀ n z, Ψ n z ≤ K + δ * ‖z.2‖^2)
    (h : ∀ᵐ z : Pair, Tendsto (fun n => Ψ n z) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u, Tame M κ u → ∫ z : Pair, Ψ n z * binaryDensity u z < ε := by
  let δ := ε / (4*(5*M^2+1))
  have hδ : 0 < δ := by positivity
  obtain ⟨K,hK,hKb⟩ := hb δ hδ
  let R := Real.sqrt (K/δ) + 1
  have hR : 0 < R := by positivity
  have hKR : K ≤ δ * R^2 := by
    have h₁ := Real.sq_sqrt (show 0 ≤ K/δ by positivity)
    have h₂ : K/δ ≤ R^2 := by unfold R; nlinarith [Real.sqrt_nonneg (K/δ)]
    rwa [div_le_iff₀ hδ,mul_comm] at h₂
  let B : Set Pair := {z | ‖z.2‖ ≤ R}
  have hB : MeasurableSet B := measurableSet_le measurable_snd.norm measurable_const
  have hcut := pair_uniform hκ M (Ψ := fun n => B.indicator (Ψ n)) (C := K + δ*R^2)
    (fun n => (hm n).indicator hB) (fun n z => ?_) (h.mono fun z hz => ?_) (half_pos hε)
  · filter_upwards [hcut] with n hn u hu
    have hu' := hn u hu
    have hi₁ : Integrable (fun z => B.indicator (Ψ n) z * binaryDensity u z) := by
      refine (binary_integrable hu.adm.2.2.1).bdd_mul (c := K + δ*R^2)
        ((hm n).indicator hB).aestronglyMeasurable (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ B
      · rw [indicator_of_mem hz,Real.norm_of_nonneg (h0 _ _)]
        refine (hKb n z).trans ?_
        have : ‖z.2‖^2 ≤ R^2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
        gcongr
      · rw [indicator_of_notMem hz,norm_zero]
        positivity
    have hi₂ := ((binary_moment hu.adm).1).const_mul (2*δ)
    have hle : (∫ z, Ψ n z * binaryDensity u z) ≤
        ∫ z, (B.indicator (Ψ n) z * binaryDensity u z + 2*δ * (‖z.2‖^2 * binaryDensity u z)) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (h0 _ _) (binary_nn hu.adm z))
        (hi₁.add hi₂) (ae_of_all _ fun z => ?_)
      have hp := binary_nn hu.adm z
      simp only
      by_cases hz : z ∈ B
      · rw [indicator_of_mem hz]
        have : 0 ≤ 2*δ * (‖z.2‖^2 * binaryDensity u z) := by positivity
        linarith
      · rw [indicator_of_notMem hz,zero_mul,zero_add]
        have hz' : R < ‖z.2‖ := not_le.mp hz
        have h₁ : R^2 ≤ ‖z.2‖^2 := pow_le_pow_left₀ hR.le hz'.le 2
        have h₂ : Ψ n z ≤ 2*δ*‖z.2‖^2 := by
          have := hKb n z
          nlinarith
        calc Ψ n z * binaryDensity u z ≤ 2*δ*‖z.2‖^2 * binaryDensity u z :=
              mul_le_mul_of_nonneg_right h₂ hp
          _ = _ := by ring
    rw [integral_add hi₁ hi₂,integral_const_mul] at hle
    have hmo := mul_le_mul_of_nonneg_left (moment_le hu) (show 0 ≤ 2*δ by positivity)
    have hfin : 2*δ*(5*M^2) ≤ ε/2 := by
      calc 2*δ*(5*M^2) ≤ 2*δ*(5*M^2+1) := by gcongr; linarith
        _ = ε/2 := by unfold δ; field_simp; norm_num
    linarith
  · by_cases hz : z ∈ B
    · rw [indicator_of_mem hz,abs_of_nonneg (h0 _ _)]
      refine (hKb n z).trans ?_
      have : ‖z.2‖^2 ≤ R^2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
      gcongr
    · rw [indicator_of_notMem hz,abs_zero]
      positivity
  · by_cases hz' : z ∈ B
    · simpa only [indicator_of_mem hz'] using hz
    · simp only [indicator_of_notMem hz',tendsto_const_nhds_iff]

variable {γ : ℝ} {b : ℝ → ℝ} {φ : Density}

/-- One growth bound for all bounded weights. -/
theorem uniform_subgrowth (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : IsTest φ) :
    ∀ δ > 0, ∃ K, 0 ≤ K ∧ ∀ F : Collision → ℝ, (∀ z, |F z| ≤ 1) → ∀ p : Pair,
      |Transport.angularTest γ b φ F p| ≤ K + δ * ‖p.2‖^2 := by
  obtain ⟨M,hM,hd,hg⟩ := compact_test_bound hφ
  obtain ⟨C,hC,hc⟩ := Transport.effective_integrals hb
  intro δ hδ
  have hp : Tendsto (fun t : ℝ => t ^ γ) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hu)
  have hlim : Tendsto (fun t : ℝ => 1 * (t ^ γ * M^2) * C) atTop (𝓝 0) := by
    simpa using ((hp.mul_const (M^2)).const_mul 1).mul_const C
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨1 * (M^2 * (1+R^2)) * C,by positivity,fun F h q => ?_⟩
  rcases le_total ‖q.2‖ R with hr|hr
  · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hδ.le (sq_nonneg _)))
    refine (Transport.angularTest_bound zero_le_one h (hc q)
      (by positivity : 0 ≤ M^2 * (1+‖q.2‖^2))
      (fun σ => Transport.scaled_jump_bound hφ hM hd hg hl hu b (q,σ))).trans ?_
    gcongr
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    refine (Transport.angularTest_bound zero_le_one h (hc q)
      (by positivity : 0 ≤ ‖q.2‖^γ * M^2 * ‖q.2‖^2)
      (fun σ => Transport.far_jump hφ hM hd γ b (q,σ))).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_of_lt (hR _ hr)) (sq_nonneg ‖q.2‖))
    ring

theorem scaled_slice (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : IsTest φ) (p : Pair) :
    Integrable (fun σ => Transport.scaledJump γ b φ (p,σ)) sphereLaw := by
  obtain ⟨M,hM,hd,hg⟩ := compact_test_bound hφ
  obtain ⟨C,hC,hc⟩ := Transport.effective_integrals hb
  refine ((hc p).1.const_mul (M^2 * (1+‖p.2‖^2))).mono'
    ((Transport.scaled_meas hb.1 hφ γ).comp measurable_prodMk_left).aestronglyMeasurable
    (ae_of_all _ fun σ => ?_)
  rw [Real.norm_of_nonneg (Transport.scaled_nn _ _ _ _)]
  exact Transport.scaled_jump_bound hφ hM hd hg hl hu b (p,σ)

/-- Collisions with a high rate. -/
def highRate (γ : ℝ) (b : ℝ → ℝ) (N : ℕ) : Set Collision := {z | (N:ℝ) < rateAt (power γ b) z}

theorem rate_meas (hb : Measurable b) : Measurable (rateAt (power γ b)) := by
  have hm : Measurable (fun z : Collision => ‖z.1.2‖^γ) := by fun_prop
  exact hm.mul (measurable_const.max (hb.comp impact_meas))

theorem highRate_meas (hb : Measurable b) (N : ℕ) : MeasurableSet (highRate γ b N) :=
  measurableSet_lt measurable_const (rate_meas hb)

/-- The weights of collisions with a high rate are small, uniformly in the family. -/
theorem high_weight (hκ : Tendsto κ atTop (𝓝 0)) (M : ℝ) (hl : -4 ≤ γ) (hu : γ < 0)
    (hb : Angular b) (hφ : IsTest φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ u, Tame M κ u → ∫ p : Pair, Transport.angularTest γ b φ
      ((highRate γ b N).indicator fun _ => 1) p * binaryDensity u p < ε := by
  let := sphere_prob
  have hi (N : ℕ) : Measurable ((highRate γ b N).indicator fun _ => (1:ℝ)) :=
    measurable_const.indicator (highRate_meas hb.1 N)
  have h0 (N : ℕ) (z) : 0 ≤ (highRate γ b N).indicator (fun _ => (1:ℝ)) z :=
    indicator_nonneg (fun _ _ => zero_le_one) z
  have hnn (N : ℕ) (p : Pair) : 0 ≤ Transport.angularTest γ b φ
      ((highRate γ b N).indicator fun _ => 1) p :=
    integral_nonneg fun σ => mul_nonneg (h0 N _) (Transport.scaled_nn _ _ _ _)
  refine growing_uniform hκ M (fun N => ?_) hnn (fun δ hδ => ?_) (ae_of_all _ fun p => ?_) hε
  · exact (((hi N).mul (Transport.scaled_meas hb.1 hφ γ)).stronglyMeasurable.integral_prod_right'
      (ν := sphereLaw)).measurable
  · obtain ⟨K,hK,h⟩ := uniform_subgrowth hl hu hb hφ δ hδ
    exact ⟨K,hK,fun N p => (le_abs_self _).trans (h _ (ind_bound _) p)⟩
  · have := tendsto_integral_of_dominated_convergence (μ := sphereLaw)
      (F := fun (N : ℕ) σ => (highRate γ b N).indicator (fun _ => (1:ℝ)) (p,σ) *
        Transport.scaledJump γ b φ (p,σ)) (f := fun _ => 0)
      (fun σ => Transport.scaledJump γ b φ (p,σ))
      (fun N => (((hi N).mul (Transport.scaled_meas hb.1 hφ γ)).comp
        measurable_prodMk_left).aestronglyMeasurable) (scaled_slice hl hu hb hφ p)
      (fun N => ae_of_all _ fun σ => ?_) (ae_of_all _ fun σ => ?_)
    · rw [integral_zero] at this
      exact this
    · rw [norm_mul,Real.norm_of_nonneg (Transport.scaled_nn _ _ _ _),Real.norm_eq_abs]
      exact mul_le_of_le_one_left (Transport.scaled_nn _ _ _ _) (ind_bound _ _)
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₀,hN₀⟩ := exists_nat_ge (rateAt (power γ b) (p,σ))
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have : (p,σ) ∉ highRate γ b N := not_lt.mpr (hN₀.trans (by exact_mod_cast hN))
      rw [indicator_of_notMem this,zero_mul]

end Weak

end Kinetic
end
