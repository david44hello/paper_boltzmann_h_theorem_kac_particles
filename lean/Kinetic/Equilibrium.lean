module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.ScaleBound
public import Kinetic.MaxwellMoments

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Tail

open Weak

variable {γ M : ℝ} {f : Path} {K : Dynamics}

theorem Settled.tame (h : Settled γ K f M) {t : ℝ} (ht : 0 ≤ t) :
    Tame M (entropyLevel M (entropy (f 0))) (f t) :=
  (run_of_sol h.low h.neg (by linarith : 0 < t+1) (admits_of_active h.active) (h.sol _ (by linarith))
    h.bound le_rfl).tame ⟨ht,by linarith⟩

/-- The production of late times is small. -/
theorem Settled.late (h : Settled γ K f M) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → (∫⁻ τ in Ioi t, prodD γ K (f τ)) ≤ ENNReal.ofReal ε := by
  have hfin := h.production.ne
  have hanti : Antitone fun n : ℕ => Ioi (n:ℝ) := fun a b hab => Ioi_subset_Ioi (by exact_mod_cast hab)
  have hint : ⋂ n : ℕ, Ioi (n:ℝ) = ∅ := by
    ext x
    simp only [mem_iInter,mem_Ioi,mem_empty_iff_false,iff_false,not_forall,not_lt]
    exact exists_nat_ge x
  let ρ := (volume.restrict (Ioi (0:ℝ))).withDensity fun τ => prodD γ K (f τ)
  have hρ (n : ℕ) : ρ (Ioi (n:ℝ)) = ∫⁻ τ in Ioi (n:ℝ), prodD γ K (f τ) := by
    rw [withDensity_apply _ measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi (Nat.cast_nonneg n))]
  have hl := tendsto_measure_iInter_atTop (μ := ρ) (fun n => measurableSet_Ioi.nullMeasurableSet) hanti
    ⟨0,by rw [hρ]; simpa using hfin⟩
  rw [hint,measure_empty] at hl
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  refine ⟨n,Nat.cast_nonneg n,fun t ht => ?_⟩
  refine (lintegral_mono_set (Ioi_subset_Ioi ht)).trans ?_
  rw [← hρ]
  exact hn.le

/-- In each unit interval of time there is a time with a small production. -/
theorem good_time {D : ℝ → ℝ≥0∞} {t ε : ℝ} (hε : 0 < ε) (h : (∫⁻ τ in Ioi t, D τ) ≤ ENNReal.ofReal ε) :
    ∃ s, t < s ∧ s ≤ t+1 ∧ D s ≤ ENNReal.ofReal (2*ε) := by
  by_contra hn
  push Not at hn
  have h₁ : (∫⁻ _ in Ioc t (t+1), ENNReal.ofReal (2*ε)) ≤ ∫⁻ τ in Ioc t (t+1), D τ :=
    setLIntegral_mono' measurableSet_Ioc fun s hs => (hn s hs.1 hs.2).le
  rw [setLIntegral_const,Real.volume_Ioc,add_sub_cancel_left,ENNReal.ofReal_one,mul_one] at h₁
  have h₂ := h₁.trans ((lintegral_mono_set Ioc_subset_Ioi_self).trans h)
  have := (ENNReal.ofReal_le_ofReal_iff hε.le).mp h₂
  linarith

/-- Tests do not see the difference between two late times. -/
theorem Settled.drift (h : Settled γ K f M) {φ : Density} (hφ : IsTest φ) :
    ∃ A, 0 ≤ A ∧ ∀ ε > 0, ∀ t s, 0 ≤ t → t < s → s ≤ t+1 →
      (∫⁻ τ in Ioi t, prodD γ K (f τ)) ≤ ENNReal.ofReal ε →
      |(∫ v, φ v * f s v) - ∫ v, φ v * f t v| ≤ A * Real.sqrt ε := by
  obtain ⟨B,hB⟩ := Mild.of_test hφ
  obtain ⟨C,hC⟩ := test_bound hφ
  obtain ⟨A,hA,hb⟩ := (extends_active h.low h.neg h.active).bound B M
  refine ⟨A,hA,fun ε hε t s ht hts hs hD => ?_⟩
  have hs0 : 0 < s := ht.trans_lt hts
  have hsol := h.sol s hs0
  obtain ⟨w₁,w₂⟩ := weak_mild h.low h.neg h.active hsol hB hC ht hts le_rfl
  have hK := admits_of_active h.active
  have hdm := sol_measurable hK hsol
  have hfin := (sol_data hsol).2
  have hsub : Ioc t s ⊆ Ioc 0 s := Ioc_subset_Ioc_left ht
  have hdi : IntegrableOn (fun r => (prodD γ K (f r)).toReal) (Ioc t s) :=
    IntegrableOn.mono_set (integrable_toReal_of_lintegral_ne_top hdm hfin.ne) hsub
  have hae := ae_restrict_of_ae_restrict_of_subset hsub (ae_lt_top' hdm hfin.ne)
  have h₁ : ∀ᵐ r ∂volume.restrict (Ioc t s), ‖pairing γ K φ (f r)‖ ≤
      A * Real.sqrt (prodD γ K (f r)).toReal := by
    filter_upwards [hae,ae_restrict_mem measurableSet_Ioc] with r hr hm
    have hr0 : 0 ≤ r := ht.trans hm.1.le
    exact hb φ hB _ (h.adm hr0) (h.sum_le hr0) hr
  have h₂ := norm_integral_le_of_norm_le ((root_int hdi).const_mul A) h₁
  rw [← w₂,Real.norm_eq_abs,integral_const_mul] at h₂
  refine h₂.trans (mul_le_mul_of_nonneg_left ?_ hA)
  refine (root_integral hts.le hdi fun r => ENNReal.toReal_nonneg).trans ?_
  have h₃ : (∫ r in Ioc t s, (prodD γ K (f r)).toReal) ≤ ε := by
    have hdm' : AEMeasurable (fun r => prodD γ K (f r)) (volume.restrict (Ioc t s)) :=
      hdm.mono_measure (Measure.restrict_mono hsub le_rfl)
    rw [integral_toReal hdm' hae]
    exact ENNReal.toReal_le_of_le_ofReal hε.le ((lintegral_mono_set Ioc_subset_Ioi_self).trans hD)
  have h₄ : Real.sqrt (s-t) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  calc Real.sqrt (s-t) * Real.sqrt (∫ r in Ioc t s, (prodD γ K (f r)).toReal) ≤ 1 * Real.sqrt ε :=
        mul_le_mul h₄ (Real.sqrt_le_sqrt h₃) (Real.sqrt_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- The tail of an integral with the energy weight. -/
def outer (ρ : ℝ) (v : Vel) : ℝ := if ρ ≤ ‖v‖ then 1+‖v‖^2 else 0

theorem outer_nn (ρ : ℝ) (v : Vel) : 0 ≤ outer ρ v := by unfold outer; split_ifs <;> positivity

theorem outer_meas (ρ : ℝ) : Measurable (outer ρ) :=
  Measurable.ite (measurableSet_le measurable_const measurable_norm) (by fun_prop) measurable_const

theorem outer_mono {ρ σ : ℝ} (h : ρ ≤ σ) (v : Vel) : outer σ v ≤ outer ρ v := by
  unfold outer
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact absurd (h.trans h₁) h₂
  · positivity
  · exact le_rfl

theorem outer_int {u : Density} (hu : Admissible u) (ρ : ℝ) : Integrable (fun v => outer ρ v * u v) :=
  (moment_int hu).mono' ((outer_meas ρ).mul hu.1).aestronglyMeasurable (ae_of_all _ fun v => by
    rw [Real.norm_of_nonneg (mul_nonneg (outer_nn ρ v) (hu.2.1 v))]
    refine mul_le_mul_of_nonneg_right ?_ (hu.2.1 v)
    unfold outer
    split_ifs
    · exact le_rfl
    · positivity)

theorem outer_vanish {u : Density} (hu : Admissible u) :
    Tendsto (fun n : ℕ => ∫ v, outer n v * u v) atTop (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence (μ := (volume : Measure Vel))
    (F := fun (n : ℕ) v => outer n v * u v) (f := fun _ => 0) (fun v => (1+‖v‖^2) * u v)
    (fun n => ((outer_meas _).mul hu.1).aestronglyMeasurable) (moment_int hu)
    (fun n => ae_of_all _ fun v => by
      rw [Real.norm_of_nonneg (mul_nonneg (outer_nn _ v) (hu.2.1 v))]
      refine mul_le_mul_of_nonneg_right ?_ (hu.2.1 v)
      unfold outer
      split_ifs
      · exact le_rfl
      · positivity) (ae_of_all _ fun v => by
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N,hN⟩ := exists_nat_gt ‖v‖
      filter_upwards [eventually_ge_atTop N] with n hn
      have : ¬ (n:ℝ) ≤ ‖v‖ := not_le.mpr (hN.trans_le (by exact_mod_cast hn))
      simp only [outer,if_neg this,zero_mul])
  simpa using this

/-- Moments up to the energy pass to the limit if the tails are uniformly small. -/
theorem moment_passage {g : ℕ → Density} {u : Density} (hg : ∀ n, Admissible (g n)) (hu : Admissible u)
    (hw : WeakL1 g u) (ht : ∀ ε > 0, ∃ ρ, ∀ n, ∫ v, outer ρ v * g n v ≤ ε) {ψ : Density}
    (hψ : Measurable ψ) (hb : ∀ v, |ψ v| ≤ 1+‖v‖^2) :
    Tendsto (fun n => ∫ v, ψ v * g n v) atTop (𝓝 (∫ v, ψ v * u v)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ρ₁,h₁⟩ := ht (ε/4) (by positivity)
  obtain ⟨N,hN⟩ := (((outer_vanish hu).eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).and
    (eventually_ge_atTop ⌈ρ₁⌉₊)).exists
  let ρ : ℝ := N
  have hρ : ρ₁ ≤ ρ := (Nat.le_ceil ρ₁).trans (Nat.cast_le.mpr hN.2)
  let χ (v : Vel) := if ρ ≤ ‖v‖ then 0 else ψ v
  have hχm : Measurable χ := Measurable.ite (measurableSet_le measurable_const measurable_norm)
    measurable_const hψ
  have hχb (v) : |χ v| ≤ 1+ρ^2 := by
    simp only [χ]
    split_ifs with h
    · rw [abs_zero]
      positivity
    · refine (hb v).trans ?_
      have := pow_le_pow_left₀ (norm_nonneg v) (not_le.mp h).le 2
      linarith
  have hdiff {w : Density} (hw' : Admissible w) :
      |(∫ v, ψ v * w v) - ∫ v, χ v * w v| ≤ ∫ v, outer ρ v * w v := by
    have i₁ : Integrable (fun v => ψ v * w v) := (moment_int hw').mono' (hψ.mul hw'.1).aestronglyMeasurable
      (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw'.2.1 v)]
        exact mul_le_mul_of_nonneg_right (hb v) (hw'.2.1 v))
    have i₂ := bounded_int hw'.2.2.1 hχm hχb
    rw [← integral_sub i₁ i₂,← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (outer_int hw' ρ) (ae_of_all _ fun v => ?_)
    rw [← sub_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw'.2.1 v)]
    refine mul_le_mul_of_nonneg_right ?_ (hw'.2.1 v)
    simp only [χ,outer]
    split_ifs
    · rw [sub_zero]
      exact hb v
    · simp
  filter_upwards [Metric.tendsto_nhds.mp (hw χ hχm ⟨_,hχb⟩) (ε/4) (by positivity)] with n hn
  rw [Real.dist_eq] at hn ⊢
  have k₁ := (hdiff (hg n)).trans ((integral_mono (outer_int (hg n) ρ) (outer_int (hg n) ρ₁) fun v =>
    mul_le_mul_of_nonneg_right (outer_mono hρ v) ((hg n).2.1 v)).trans (h₁ n))
  have k₂ := (hdiff hu).trans hN.1.le
  have k₃ := abs_le.mp k₁
  have k₄ := abs_le.mp k₂
  have k₅ := abs_lt.mp hn
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- The moments pass to a weak limit along the solution. -/
theorem Settled.same_limit (h : Settled γ K f M) {t : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n) {u : Density}
    (hu : Admissible u) (hw : WeakL1 (fun n => f (t n)) u) : SameMoments u (f 0) := by
  have htail : ∀ ε > 0, ∃ ρ, ∀ n, ∫ v, outer ρ v * f (t n) v ≤ ε := by
    intro ε hε
    obtain ⟨ρ,_,hρ⟩ := h.tight hε
    exact ⟨ρ,fun n => hρ _ (ht n)⟩
  have key {ψ : Density} (hψ : Measurable ψ) (hb : ∀ v, |ψ v| ≤ 1+‖v‖^2) {c : ℝ}
      (hc : ∀ n, (∫ v, ψ v * f (t n) v) = c) : (∫ v, ψ v * u v) = c := by
    have := moment_passage (fun n => h.adm (ht n)) hu hw htail hψ hb
    simp only [hc] at this
    exact (tendsto_nhds_unique this tendsto_const_nhds)
  have hs (n) := h.same (ht n)
  refine ⟨?_,?_,?_⟩
  · have := key (ψ := fun _ => 1) measurable_const (fun v => by rw [abs_one]; linarith [sq_nonneg ‖v‖])
      (c := mass (f 0)) (fun n => by simp only [one_mul]; exact (hs n).1)
    simp only [one_mul] at this
    exact this
  · ext i
    let L := (EuclideanSpace.proj i : Vel →L[ℝ] ℝ)
    have e (w : Density) (hw' : Admissible w) : (∫ v, L v * w v) = momentum w i :=
      (linear_moment hw' L).2
    rw [← e u hu,← e (f 0) (h.adm le_rfl)]
    refine key L.continuous.measurable (fun v => ?_) (fun n => ?_)
    · have h₁ : |v i| ≤ ‖v‖ := by
        have := PiLp.norm_apply_le v i
        rwa [Real.norm_eq_abs] at this
      change |v i| ≤ _
      nlinarith [sq_nonneg (2*‖v‖-1),norm_nonneg v]
    · rw [e _ (h.adm (ht n)),e _ (h.adm le_rfl),(hs n).2.1]
  · exact key (ψ := fun v => ‖v‖^2) (by fun_prop) (fun v => by
      rw [abs_of_nonneg (sq_nonneg _)]; linarith) (fun n => (hs n).2.2)

/-- The associated Maxwellian is the only weak limit for late times. -/
theorem Settled.limit_state (h : Settled γ K f M) {t : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n)
    (hl : Tendsto t atTop atTop) {u : Density} (hu : Tame M (entropyLevel M (entropy (f 0))) u)
    (hw : WeakL1 (fun n => f (t n)) u) : u =ᵐ[volume] associated (f 0) := by
  have hK := admits_of_active h.active
  have hκ := entropyLevel_limit M (entropy (f 0))
  have hs := h.same_limit ht hu.adm hw
  -- a good time after each time
  let e (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have he (n) : 0 < e n := by positivity
  have hel : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsub : ∀ n : ℕ, ∀ᶠ k in atTop, (∫⁻ τ in Ioi (t k), prodD γ K (f τ)) ≤ ENNReal.ofReal (e n) := by
    intro n
    obtain ⟨T₀,_,hT⟩ := h.late (he n)
    exact (hl.eventually_ge_atTop T₀).mono fun k hk => hT _ hk
  obtain ⟨p,hp,hpe⟩ := extraction_forall_of_eventually hsub
  choose s hs₁ hs₂ hs₃ using fun n => good_time (he n) (hpe n)
  have hs0 (n) : 0 ≤ s n := (ht _).trans (hs₁ n).le
  have hws : WeakL1 (fun n => f (s n)) u := by
    refine weak_of_tests hκ (fun n => h.tame (hs0 n)) hu.adm.2.2.1 fun φ hφ => ?_
    obtain ⟨A,hA,hd⟩ := h.drift hφ
    have h₁ := (hw φ (test_measurable hφ) (test_bound hφ)).comp hp.tendsto_atTop
    have h₂ : Tendsto (fun n => A * Real.sqrt (e n)) atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto 0).comp hel).const_mul A
      rw [Real.sqrt_zero,mul_zero] at this
      exact this
    have h₃ : Tendsto (fun n => (∫ v, φ v * f (s n) v) - ∫ v, φ v * f (t (p n)) v) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => hd (e n) (he n) _ _ (ht _) (hs₁ n) (hs₂ n) (hpe n)) h₂
    have := h₃.add h₁
    rw [zero_add] at this
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]
    ring
  have hzero : prodD γ K u = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) zero_le
    by_cases hεt : ε = ⊤
    · rw [hεt]
      simp
    have hε' : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) hεt
    have h₂ : Tendsto (fun n => 2 * e n) atTop (𝓝 0) := by simpa using hel.const_mul 2
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h₂.eventually (gt_mem_nhds hε'))
    have := production_lower h.neg hK hκ (g := fun n => f (s (n+N))) (h := u) (C := ε)
      (fun n => h.tame (hs0 _)) hu (hws.comp (strictMono_id.add_const N)) fun n => by
        refine (hs₃ (n+N)).trans ?_
        rw [← ENNReal.ofReal_toReal hεt]
        exact ENNReal.ofReal_le_ofReal (hN _ (Nat.le_add_left N n)).le
    simpa using this
  rcases Rest.zero_production h.low h.neg h.active hu.adm hzero with hz|hz
  · exfalso
    have : mass u = 0 := by
      unfold mass
      rw [integral_congr_ae hz]
      simp
    linarith [h.pos,hs.1]
  · exact maxwell_unique hu.adm hz hs

end Tail

end Kinetic
end
