module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.WeakTame

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Weak

/-- Weak convergence in L¹, tested by all bounded measurable functions. -/
def WeakL1 (g : ℕ → Density) (h : Density) : Prop :=
  ∀ φ : Density, Measurable φ → (∃ C, ∀ v, |φ v| ≤ C) →
    Tendsto (fun n => ∫ v, φ v * g n v) atTop (𝓝 (∫ v, φ v * h v))

variable {M : ℝ} {κ : ℕ → ℝ} {g : ℕ → Density} {h : Density}

theorem ind_bound {X : Type*} (A : Set X) (v : X) : |A.indicator (fun _ => (1:ℝ)) v| ≤ 1 := by
  by_cases hv : v ∈ A <;> simp [hv]

theorem WeakL1.comp (hw : WeakL1 g h) {p : ℕ → ℕ} (hp : StrictMono p) :
    WeakL1 (fun n => g (p n)) h :=
  fun φ hm hb => (hw φ hm hb).comp hp.tendsto_atTop

theorem WeakL1.congr (hw : WeakL1 g h) {h' : Density} (he : h =ᵐ[volume] h') : WeakL1 g h' := by
  intro φ hm hb
  have e : (∫ v, φ v * h v) = ∫ v, φ v * h' v :=
    integral_congr_ae (he.mono fun v hv => by simp only [hv])
  rw [← e]
  exact hw φ hm hb

theorem WeakL1.unique {h' : Density} (hw : WeakL1 g h) (hw' : WeakL1 g h')
    (hi : Integrable h) (hi' : Integrable h') : h =ᵐ[volume] h' := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s hs _ => hi.integrableOn)
    (fun s hs _ => hi'.integrableOn) (fun s hs _ => ?_)
  have hb : ∃ C, ∀ v, |s.indicator (fun _ => (1:ℝ)) v| ≤ C := by
    refine ⟨1,fun v => ?_⟩
    by_cases hv : v ∈ s <;> simp [hv]
  have hm : Measurable (s.indicator fun _ => (1:ℝ)) := measurable_const.indicator hs
  have he := tendsto_nhds_unique (hw _ hm hb) (hw' _ hm hb)
  have e (u : Density) : (∫ v, s.indicator (fun _ => (1:ℝ)) v * u v) = ∫ v in s, u v := by
    rw [← integral_indicator hs]
    congr 1
    ext v
    by_cases hv : v ∈ s <;> simp [hv]
  rwa [e,e] at he

/-- For a controlled family it is enough to test with smooth functions of compact support. -/
theorem weak_of_tests (hκ : Tendsto κ atTop (𝓝 0)) (hg : ∀ n, Tame M κ (g n))
    (hh : Integrable h) (ht : ∀ φ, IsTest φ →
      Tendsto (fun n => ∫ v, φ v * g n v) atTop (𝓝 (∫ v, φ v * h v))) : WeakL1 g h := by
  rintro φ hm ⟨C,hb⟩
  obtain ⟨ψ,hψ,hψb,hψl⟩ := bounded_approx hm hb
  have hψm (k) : Measurable (ψ k) := (hψ k).1.continuous.measurable
  have hdm (k) : Measurable (fun v => φ v - ψ k v) := hm.sub (hψm k)
  have hdb (k) (v) : |φ v - ψ k v| ≤ C + (C+1) :=
    (abs_sub _ _).trans (add_le_add (hb v) (hψb k v))
  have hdl : ∀ᵐ v, Tendsto (fun k => φ v - ψ k v) atTop (𝓝 0) :=
    hψl.mono fun v hv => by simpa using hv.const_sub (φ v)
  have hlim : Tendsto (fun k => ∫ v, ψ k v * h v) atTop (𝓝 (∫ v, φ v * h v)) := by
    refine tendsto_integral_of_dominated_convergence (fun v => (C+1) * |h v|)
      (fun k => ((hψm k).aestronglyMeasurable.mul hh.aestronglyMeasurable)) (hh.abs.const_mul _)
      (fun k => ae_of_all _ fun v => ?_) (hψl.mono fun v hv => hv.mul_const _)
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hψb k v) (abs_nonneg _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hk₁,hk₂⟩ := ((tame_uniform hκ M hdm hdb hdl (by positivity : 0 < ε/3)).and
    (Metric.tendsto_nhds.mp hlim (ε/3) (by positivity))).exists
  filter_upwards [Metric.tendsto_nhds.mp (ht _ (hψ k)) (ε/3) (by positivity)] with n hn
  have h₁ := hk₁ _ (hg n)
  have h₂ : |(∫ v, φ v * g n v) - ∫ v, ψ k v * g n v| ≤ ∫ v, |φ v - ψ k v| * g n v := by
    rw [← integral_sub (bounded_int (hg n).adm.2.2.1 hm hb)
      (bounded_int (hg n).adm.2.2.1 (hψm k) (hψb k))]
    refine abs_integral_le_integral_abs.trans (le_of_eq (integral_congr_ae (ae_of_all _ fun v => ?_)))
    simp only [← sub_mul,abs_mul,abs_of_nonneg ((hg n).adm.2.1 v)]
  rw [Real.dist_eq] at hk₂ hn ⊢
  have h₃ := abs_lt.mp (h₂.trans_lt h₁)
  have h₄ := abs_lt.mp hk₂
  have h₅ := abs_lt.mp hn
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- The control passes to weak limits. -/
theorem tame_limit (hg : ∀ n, Tame M κ (g n)) (hm : Measurable h) (h0 : ∀ v, 0 ≤ h v)
    (hi : Integrable h) (hw : WeakL1 g h) : Tame M κ h := by
  have hcut (k : ℕ) : Measurable (fun v : Vel => 1 + min (‖v‖^2) k) := by fun_prop
  have hcb (k : ℕ) (v : Vel) : |1 + min (‖v‖^2) (k:ℝ)| ≤ 1 + k := by
    rw [abs_of_nonneg (by positivity)]
    exact add_le_add le_rfl (min_le_right _ _)
  have hk (k : ℕ) : ∫ v, (1 + min (‖v‖^2) (k:ℝ)) * h v ≤ M := by
    refine le_of_tendsto' (hw _ (hcut k) ⟨_,hcb k⟩) fun n => ?_
    refine le_trans ?_ (hg n).bound
    unfold mass energy
    rw [← integral_add (hg n).adm.2.2.1 (hg n).adm.2.2.2]
    refine integral_mono (bounded_int (hg n).adm.2.2.1 (hcut k) (hcb k))
      ((hg n).adm.2.2.1.add (hg n).adm.2.2.2) fun v => ?_
    have hp := (hg n).adm.2.1 v
    simp only [Pi.add_apply]
    nlinarith [min_le_left (‖v‖^2) (k:ℝ)]
  have hf : (∫⁻ v, ENNReal.ofReal ((1 + ‖v‖^2) * h v)) ≤ ENNReal.ofReal M := by
    have he (v : Vel) : ENNReal.ofReal ((1 + ‖v‖^2) * h v) =
        liminf (fun k : ℕ => ENNReal.ofReal ((1 + min (‖v‖^2) (k:ℝ)) * h v)) atTop := by
      refine (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
      obtain ⟨N,hN⟩ := exists_nat_ge (‖v‖^2)
      filter_upwards [eventually_ge_atTop N] with k hk
      rw [min_eq_left (hN.trans (by exact_mod_cast hk))]
    simp_rw [he]
    refine (lintegral_liminf_le fun k => ((hcut k).mul hm).ennreal_ofReal).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.of_forall fun k => ?_).frequently
    change (∫⁻ v, ENNReal.ofReal ((1 + min (‖v‖^2) (k:ℝ)) * h v)) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (bounded_int hi (hcut k) (hcb k))
      (ae_of_all _ fun v => mul_nonneg (by positivity) (h0 v))]
    exact ENNReal.ofReal_le_ofReal (hk k)
  have hmw : Measurable (fun v : Vel => (1 + ‖v‖^2) * h v) :=
    (show Measurable (fun v : Vel => 1 + ‖v‖^2) by fun_prop).mul hm
  have hiw : Integrable (fun v : Vel => (1 + ‖v‖^2) * h v) := by
    refine ⟨hmw.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun v => mul_nonneg (by positivity) (h0 v))]
    exact hf.trans_lt ENNReal.ofReal_lt_top
  have hie : Integrable (fun v : Vel => ‖v‖^2 * h v) := by
    refine (hiw.sub hi).congr (ae_of_all _ fun v => ?_)
    simp only [Pi.sub_apply]
    ring
  have hM : 0 ≤ M := (hg 0).nn
  refine ⟨⟨hm,h0,hi,hie⟩,?_,fun K => ?_⟩
  · have e : mass h + energy h = ∫ v, (1 + ‖v‖^2) * h v := by
      unfold mass energy
      rw [← integral_add hi hie]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only
      ring
    rw [e]
    rw [← ofReal_integral_eq_lintegral_ofReal hiw
      (ae_of_all _ fun v => mul_nonneg (by positivity) (h0 v))] at hf
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp hf
  · let A (r : ℕ) : Set Vel := {v | (K:ℝ) < h v} ∩ Metric.closedBall 0 r
    have hA (r) : MeasurableSet (A r) :=
      (measurableSet_lt measurable_const hm).inter measurableSet_closedBall
    have hAf (r) : volume (A r) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne
    have hs (r : ℕ) (u : Density) (hu : Integrable u) :
        (∫ v, (A r).indicator (fun v => u v - K) v) =
          (∫ v, (A r).indicator (fun _ => (1:ℝ)) v * u v) - K * (volume (A r)).toReal := by
      rw [integral_indicator (hA r),integral_sub hu.integrableOn (integrableOn_const (hAf r)),
        setIntegral_const,smul_eq_mul,measureReal_def,mul_comm (K:ℝ),← integral_indicator (hA r)]
      congr 2
      ext v
      by_cases hv : v ∈ A r <;> simp [hv]
    have hle (r) : (∫ v, (A r).indicator (fun v => h v - K) v) ≤ κ K := by
      rw [hs r h hi]
      have ht := (hw _ (measurable_const.indicator (hA r))
        ⟨1,ind_bound (A r)⟩).sub_const (K * (volume (A r)).toReal)
      refine le_of_tendsto' ht fun n => ?_
      rw [← hs r (g n) (hg n).adm.2.2.1]
      refine le_trans ?_ ((hg n).high K)
      refine integral_mono ?_ (excess_int (hg n).adm (Nat.cast_nonneg K)) fun v => ?_
      · rw [integrable_indicator_iff (hA r)]
        exact (hg n).adm.2.2.1.integrableOn.sub (integrableOn_const (hAf r))
      · by_cases hv : v ∈ A r
        · rw [indicator_of_mem hv]
          exact le_max_left _ _
        · rw [indicator_of_notMem hv]
          exact excess_nn _ _ _
    refine le_of_tendsto' (x := atTop) (f := fun r : ℕ => ∫ v, (A r).indicator (fun v => h v - K) v)
      ?_ hle
    refine tendsto_integral_of_dominated_convergence h (fun r =>
      ((hm.sub_const _).indicator (hA r)).aestronglyMeasurable) hi (fun r => ae_of_all _ fun v => ?_)
      (ae_of_all _ fun v => ?_)
    · by_cases hv : v ∈ A r
      · have h₁ : (K:ℝ) < h v := hv.1
        have hK : (0:ℝ) ≤ K := Nat.cast_nonneg K
        rw [indicator_of_mem hv,Real.norm_of_nonneg (by linarith)]
        linarith
      · rw [indicator_of_notMem hv,norm_zero]
        exact h0 v
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N,hN⟩ := exists_nat_ge ‖v‖
      filter_upwards [eventually_ge_atTop N] with r hr
      by_cases hv : (K:ℝ) < h v
      · have : v ∈ A r := ⟨hv,by
          rw [mem_closedBall_zero_iff]; exact hN.trans (by exact_mod_cast hr)⟩
        rw [indicator_of_mem this,excess,max_eq_left (by linarith)]
      · have : v ∉ A r := fun hh => hv hh.1
        rw [indicator_of_notMem this,excess,max_eq_right (by linarith)]

end Weak

end Kinetic
end
