module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.EntropyFatou
public import Kinetic.SubseqL1

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Weak

/-- The part of a density above a level. -/
def excess (K : ℝ) (g : Density) (v : Vel) : ℝ := max (g v - K) 0

/-- Uniform control of a family: mass with energy, and the total excess above each level. -/
structure Tame (M : ℝ) (κ : ℕ → ℝ) (g : Density) : Prop where
  adm : Admissible g
  bound : mass g + energy g ≤ M
  high : ∀ K : ℕ, ∫ v, excess K g v ≤ κ K

variable {M C : ℝ} {κ : ℕ → ℝ} {g : Density}

theorem excess_nn (K : ℝ) (g : Density) (v : Vel) : 0 ≤ excess K g v := le_max_right _ _

theorem excess_le {K : ℝ} (hK : 0 ≤ K) (hg : ∀ v, 0 ≤ g v) (v : Vel) : excess K g v ≤ g v :=
  max_le (by linarith) (hg v)

theorem le_excess (K : ℝ) (g : Density) (v : Vel) : g v ≤ K + excess K g v := by
  unfold excess
  linarith [le_max_left (g v - K) 0]

theorem excess_meas (hg : Measurable g) (K : ℝ) : Measurable (excess K g) :=
  (hg.sub_const K).max measurable_const

theorem excess_int (hg : Admissible g) {K : ℝ} (hK : 0 ≤ K) : Integrable (excess K g) :=
  hg.2.2.1.mono' (excess_meas hg.1 K).aestronglyMeasurable (ae_of_all _ fun v => by
    rw [Real.norm_of_nonneg (excess_nn K g v)]
    exact excess_le hK hg.2.1 v)

theorem mass_nn (hg : Admissible g) : 0 ≤ mass g := integral_nonneg hg.2.1
theorem energy_nn (hg : Admissible g) : 0 ≤ energy g :=
  integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hg.2.1 v)

theorem Tame.mass_le (h : Tame M κ g) : mass g ≤ M := by linarith [h.bound,energy_nn h.adm]
theorem Tame.energy_le (h : Tame M κ g) : energy g ≤ M := by linarith [h.bound,mass_nn h.adm]
theorem Tame.nn (h : Tame M κ g) : 0 ≤ M := (mass_nn h.adm).trans h.mass_le
theorem Tame.high_nn (h : Tame M κ g) (K : ℕ) : 0 ≤ κ K :=
  (integral_nonneg (excess_nn _ _)).trans (h.high K)

theorem bounded_int (hg : Integrable g) {φ : Density} (hm : Measurable φ)
    (hb : ∀ v, |φ v| ≤ C) : Integrable (fun v => φ v * g v) :=
  hg.bdd_mul (c := C) hm.aestronglyMeasurable (ae_of_all _ hb)

/-- The uniform estimate behind all limits against bounded functions. -/
theorem Tame.estimate (h : Tame M κ g) {ψ : Density} (hm : Measurable ψ) (hC : 0 ≤ C)
    (hb : ∀ v, |ψ v| ≤ C) (K : ℕ) {R : ℝ} (hR : 0 < R) :
    ∫ v, |ψ v| * g v ≤
      K * (∫ v in Metric.closedBall (0:Vel) R, |ψ v|) + C * κ K + C * M / R^2 := by
  have hs : MeasurableSet (Metric.closedBall (0:Vel) R) := measurableSet_closedBall
  have hi₁ : Integrable ((Metric.closedBall (0:Vel) R).indicator fun v => |ψ v|) := by
    rw [integrable_indicator_iff hs]
    refine Measure.integrableOn_of_bounded (M := C) measure_closedBall_lt_top.ne
      hm.abs.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs,abs_abs]
    exact hb v
  have hi₂ := (excess_int h.adm (Nat.cast_nonneg K)).const_mul C
  have hi₃ := h.adm.2.2.2.const_mul (C / R^2)
  have hle : ∀ v, |ψ v| * g v ≤ K * (Metric.closedBall (0:Vel) R).indicator (fun v => |ψ v|) v
      + C * excess K g v + C / R^2 * (‖v‖^2 * g v) := by
    intro v
    have h0 := h.adm.2.1 v
    have he := excess_nn K g v
    by_cases hv : v ∈ Metric.closedBall (0:Vel) R
    · rw [indicator_of_mem hv]
      have h₁ := mul_le_mul_of_nonneg_left (le_excess K g v) (abs_nonneg (ψ v))
      have h₂ := mul_le_mul_of_nonneg_right (hb v) he
      have h₃ : 0 ≤ C / R^2 * (‖v‖^2 * g v) := by positivity
      linarith
    · rw [indicator_of_notMem hv]
      have hn : R < ‖v‖ := by simpa using hv
      have h₁ := mul_le_mul_of_nonneg_right (hb v) h0
      have h₂ : 1 ≤ ‖v‖^2 / R^2 := by
        rw [one_le_div (by positivity)]
        exact pow_le_pow_left₀ hR.le hn.le 2
      have h₃ : C * g v ≤ C * g v * (‖v‖^2 / R^2) := le_mul_of_one_le_right (by positivity) h₂
      have h₄ : C / R^2 * (‖v‖^2 * g v) = C * g v * (‖v‖^2 / R^2) := by ring
      have h₅ : 0 ≤ C * excess K g v := mul_nonneg hC he
      rw [h₄]
      linarith
  have hf := integral_mono (bounded_int (C := C) h.adm.2.2.1 hm.abs (by simpa using hb))
    (((hi₁.const_mul (K:ℝ)).add hi₂).add hi₃) hle
  refine hf.trans ?_
  have e : (∫ v, ((K:ℝ) * (Metric.closedBall (0:Vel) R).indicator (fun v => |ψ v|) v
      + C * excess K g v) + C / R^2 * (‖v‖^2 * g v)) =
      K * (∫ v in Metric.closedBall (0:Vel) R, |ψ v|) + C * (∫ v, excess K g v) +
        C / R^2 * energy g := by
    have e₁ := integral_add ((hi₁.const_mul (K:ℝ)).add hi₂) hi₃
    have e₂ := integral_add (hi₁.const_mul (K:ℝ)) hi₂
    simp only [Pi.add_apply] at e₁ e₂
    rw [e₁,e₂,integral_const_mul,integral_const_mul,integral_const_mul,integral_indicator hs]
    rfl
  refine (le_of_eq e).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (h.high K) hC
  have h₂ := mul_le_mul_of_nonneg_left h.energy_le (show 0 ≤ C / R^2 by positivity)
  have h₃ : C / R^2 * M = C * M / R^2 := by ring
  linarith

/-- Bounded functions that tend to zero almost everywhere are small, uniformly in the family. -/
theorem tame_uniform (hκ : Tendsto κ atTop (𝓝 0)) (M : ℝ) {ψ : ℕ → Density}
    (hm : ∀ n, Measurable (ψ n)) (hb : ∀ n v, |ψ n v| ≤ C)
    (h : ∀ᵐ v, Tendsto (fun n => ψ n v) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ g, Tame M κ g → ∫ v, |ψ n v| * g v < ε := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0 0)
  have hz : Tendsto (fun K => C * κ K) atTop (𝓝 0) := by simpa using hκ.const_mul C
  obtain ⟨K,hK⟩ := (hz.eventually (gt_mem_nhds (by positivity : 0 < ε/3))).exists
  have hr : Tendsto (fun R : ℝ => C * M / R^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  obtain ⟨R,hR,hRp⟩ := ((hr.eventually (gt_mem_nhds (by positivity : 0 < ε/3))).and
    (eventually_gt_atTop 0)).exists
  have hl : Tendsto (fun n => (K:ℝ) * ∫ v in Metric.closedBall (0:Vel) R, |ψ n v|) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Metric.closedBall (0:Vel) R)) (F := fun n v => |ψ n v|)
      (f := fun _ => (0:ℝ)) (fun _ => C) (fun n => (hm n).abs.aestronglyMeasurable)
      (integrableOn_const (measure_closedBall_lt_top.ne))
      (fun n => ae_of_all _ fun v => by rw [Real.norm_eq_abs,abs_abs]; exact hb n v)
      (ae_restrict_of_ae (h.mono fun v hv => by simpa using hv.abs))
    simpa using this.const_mul (K:ℝ)
  filter_upwards [hl.eventually (gt_mem_nhds (by positivity : 0 < ε/3))] with n hn g hg
  refine (hg.estimate (hm n) hC (hb n) K hRp).trans_lt ?_
  linarith

theorem tame_vanish (hκ : Tendsto κ atTop (𝓝 0)) {ψ : ℕ → Density} {g : ℕ → Density}
    (hm : ∀ n, Measurable (ψ n)) (hb : ∀ n v, |ψ n v| ≤ C)
    (h : ∀ᵐ v, Tendsto (fun n => ψ n v) atTop (𝓝 0)) (hg : ∀ n, Tame M κ (g n)) :
    Tendsto (fun n => ∫ v, ψ n v * g n v) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [tame_uniform hκ M hm hb h hε] with n hn
  rw [Real.dist_eq,sub_zero]
  refine lt_of_le_of_lt ?_ (hn _ (hg n))
  refine abs_integral_le_integral_abs.trans (le_of_eq (integral_congr_ae (ae_of_all _ fun v => ?_)))
  simp only [abs_mul,abs_of_nonneg ((hg n).adm.2.1 v)]

/-- Bounded measurable functions are limits of bounded smooth functions with compact support. -/
theorem bounded_approx {φ : Density} (hm : Measurable φ) (hb : ∀ v, |φ v| ≤ C) :
    ∃ ψ : ℕ → Density, (∀ n, IsTest (ψ n)) ∧ (∀ n v, |ψ n v| ≤ C+1) ∧
      ∀ᵐ v, Tendsto (fun n => ψ n v) atTop (𝓝 (φ v)) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  have hD : 0 < C+1 := by positivity
  let a (v : Vel) := Real.arcsin (φ v / (C+1))
  have ha : Measurable a := Real.continuous_arcsin.measurable.comp (hm.div_const _)
  have ha' (v) : |a v| ≤ Real.pi/2 :=
    abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _,Real.arcsin_le_pi_div_two _⟩
  let c (n : ℕ) := (Metric.closedBall (0:Vel) n).indicator a
  have hc (n) : Integrable (c n) := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact Measure.integrableOn_of_bounded (M := Real.pi/2) measure_closedBall_lt_top.ne
      ha.aestronglyMeasurable (ae_of_all _ ha')
  have hs (n : ℕ) : ∃ s : Density, HasCompactSupport s ∧ ContDiff ℝ ∞ s ∧
      eLpNorm (c n - s) 1 volume ≤ ENNReal.ofReal (1/((n:ℝ)+1)) :=
    MemLp.exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl (memLp_one_iff_integrable.mpr (hc n))
      (by positivity)
  choose s hs₁ hs₂ hs₃ using hs
  have hsi (n) : Integrable (s n) := (hs₂ n).continuous.integrable_of_hasCompactSupport (hs₁ n)
  have hi (n) : Integrable (c n - s n) := (hc n).sub (hsi n)
  have hl : Tendsto (fun n => ∫ v, |(c n - s n) v - (0:Density) v|) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have he : ENNReal.ofReal (∫ v, |(c n - s n) v - (0:Density) v|) = eLpNorm (c n - s n) 1 volume := by
      rw [eLpNorm_one_eq_lintegral_eNorm]
      swap
      · exact (hi n).aestronglyMeasurable
      simp only [Pi.zero_apply,sub_zero]
      rw [ofReal_integral_eq_lintegral_ofReal (hi n).abs (ae_of_all _ fun _ => abs_nonneg _)]
      exact lintegral_congr fun v => (Real.eNorm_eq_ofReal_abs _).symm
    have := he.trans_le (hs₃ n)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp this
  obtain ⟨p,hp,hae⟩ := l1_ae_subseq hi (integrable_zero _ _ _) hl
  refine ⟨fun n v => (C+1) * Real.sin (s (p n) v),fun n => ⟨?_,?_⟩,?_,?_⟩
  · exact contDiff_const.mul (Real.contDiff_sin.comp (hs₂ _))
  · refine (hs₁ (p n)).mono fun v hv => ?_
    rw [Function.mem_support] at hv ⊢
    intro h0
    exact hv (by simp [h0])
  · intro n v
    rw [abs_mul,abs_of_pos hD]
    exact mul_le_of_le_one_right hD.le (Real.abs_sin_le_one _)
  · filter_upwards [hae] with v hv
    have hc' : Tendsto (fun n => c (p n) v) atTop (𝓝 (a v)) := by
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N,hN⟩ := exists_nat_ge ‖v‖
      filter_upwards [eventually_ge_atTop N] with n hn
      have : v ∈ Metric.closedBall (0:Vel) (p n) := by
        rw [mem_closedBall_zero_iff]
        exact hN.trans (by exact_mod_cast hn.trans (hp.id_le n))
      simp only [c,indicator_of_mem this]
    have hs' : Tendsto (fun n => s (p n) v) atTop (𝓝 (a v)) := by
      have := hc'.sub hv
      simpa using this
    have hf := ((Real.continuous_sin.tendsto (a v)).comp hs').const_mul (C+1)
    have hr : (C+1) * Real.sin (a v) = φ v := by
      have h₁ := abs_le.mp (hb v)
      rw [Real.sin_arcsin (by rw [le_div_iff₀ hD]; linarith) (by rw [div_le_iff₀ hD]; linarith)]
      field_simp
    rw [hr] at hf
    exact hf

end Weak

end Kinetic
end
