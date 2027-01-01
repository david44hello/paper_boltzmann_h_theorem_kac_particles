module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.WeakExists
public import Kinetic.EntropyRecovery
public import Kinetic.Dissipation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Weak

/-- A family with bounded mass, energy and entropy is controlled. -/
def entropyLevel (M H : ℝ) (K : ℕ) : ℝ :=
  if K ≤ 1 then M else (H + M + ∫ v, gaussianFloor v) / Real.log K

theorem entropyLevel_limit (M H : ℝ) : Tendsto (entropyLevel M H) atTop (𝓝 0) := by
  have hl : Tendsto (fun K : ℕ => Real.log K) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine (hl.const_div_atTop (H + M + ∫ v, gaussianFloor v)).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with K hK
  rw [entropyLevel,if_neg (by omega)]

theorem shifted_integral {g : Density} (hg : Admissible g) (hi : EntropyFinite g) :
    (∫ v, shiftedEntropy g v) = entropy g + energy g + ∫ v, gaussianFloor v := by
  unfold shiftedEntropy
  have hh : Integrable (fun v => g v * Real.log (g v) + ‖v‖^2 * g v) :=
    Integrable.add hi hg.2.2.2
  rw [integral_add hh floor_integrable,integral_add hi hg.2.2.2]
  rfl

theorem tame_of_entropy {M H : ℝ} {g : Density} (hg : Admissible g) (hb : mass g + energy g ≤ M)
    (hi : EntropyFinite g) (hH : entropy g ≤ H) : Tame M (entropyLevel M H) g := by
  refine ⟨hg,hb,fun K => ?_⟩
  by_cases hK : K ≤ 1
  · rw [entropyLevel,if_pos hK]
    refine le_trans (integral_mono (excess_int hg (Nat.cast_nonneg K)) hg.2.2.1
      (excess_le (Nat.cast_nonneg K) hg.2.1)) ?_
    have := energy_nn hg
    change mass g ≤ M
    linarith
  · have hK' : (1:ℝ) < K := by exact_mod_cast not_le.mp hK
    have hl : 0 < Real.log K := Real.log_pos hK'
    rw [entropyLevel,if_neg hK,le_div_iff₀ hl]
    have hp (v : Vel) : excess K g v * Real.log K ≤ shiftedEntropy g v := by
      by_cases hv : g v ≤ K
      · rw [excess,max_eq_right (by linarith),zero_mul]
        exact shiftedEntropy_nonneg hg.2.1 v
      · push Not at hv
        have h0 := hg.2.1 v
        have h1 : Real.log K ≤ Real.log (g v) := Real.log_le_log (by linarith) hv.le
        have h2 := mul_le_mul_of_nonneg_left h1 h0
        have h3 : excess K g v * Real.log K ≤ g v * Real.log K :=
          mul_le_mul_of_nonneg_right (excess_le (by linarith) hg.2.1 v) hl.le
        unfold shiftedEntropy gaussianFloor
        have h4 : 0 ≤ ‖v‖^2 * g v := by positivity
        have h5 := Real.exp_pos (-‖v‖^2)
        linarith
    rw [← integral_mul_const]
    refine (integral_mono ((excess_int hg (Nat.cast_nonneg K)).mul_const _)
      ((entropy_shift_integrable hg).mpr hi) hp).trans ?_
    rw [shifted_integral hg hi]
    have := mass_nn hg
    linarith

theorem Tame.mono {M : ℝ} {κ κ' : ℕ → ℝ} {g : Density} (h : Tame M κ g) (hk : ∀ K, κ K ≤ κ' K) :
    Tame M κ' g := ⟨h.adm,h.bound,fun K => (h.high K).trans (hk K)⟩

/-- A first moment shift, stable under weak convergence with bounded energy. -/
def rootFloor (v : Vel) : ℝ := Real.exp (-‖v‖)
def rootShift (f : Density) (v : Vel) : ℝ := f v * Real.log (f v) + ‖v‖ * f v + rootFloor v

theorem rootFloor_int : Integrable rootFloor := by
  have hd : (Module.finrank ℝ Vel : ℝ) < 4 := by
    simp
    norm_num
  refine ((integrable_one_add_norm (μ := (volume : Measure Vel)) hd).const_mul
    (Real.exp 1 * 24)).mono' (by unfold rootFloor; fun_prop) (ae_of_all _ fun v => ?_)
  rw [rootFloor,Real.norm_of_nonneg (Real.exp_pos _).le]
  have h0 : 0 ≤ 1 + ‖v‖ := by positivity
  have h1 : (1+‖v‖)^4 / 24 ≤ Real.exp (1+‖v‖) := by
    have := Real.pow_div_factorial_le_exp (1+‖v‖) h0 4
    simpa [Nat.factorial] using this
  have h2 : (1+‖v‖) ^ (-(4:ℝ)) = 1/(1+‖v‖)^4 := by
    rw [Real.rpow_neg h0,one_div]
    norm_cast
  rw [h2]
  have h3 : Real.exp (-‖v‖) = Real.exp 1 / Real.exp (1+‖v‖) := by
    rw [← Real.exp_sub]
    ring_nf
  rw [h3,div_le_iff₀ (Real.exp_pos _)]
  have h4 : 0 < (1+‖v‖)^4 := by positivity
  have h5 : Real.exp 1 * 24 * (1/(1+‖v‖)^4) * ((1+‖v‖)^4/24) = Real.exp 1 := by field_simp
  calc Real.exp 1 = Real.exp 1 * 24 * (1/(1+‖v‖)^4) * ((1+‖v‖)^4/24) := h5.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem rootShift_nn {f : Density} (hf : ∀ v, 0 ≤ f v) (v : Vel) : 0 ≤ rootShift f v := by
  unfold rootShift rootFloor
  linarith only [negative_entropy_bound (f v) (‖v‖) (hf v),
    show f v * ‖v‖ = ‖v‖ * f v by ring]

theorem first_int {f : Density} (hf : Admissible f) : Integrable (fun v => ‖v‖ * f v) := by
  refine (hf.2.2.1.add hf.2.2.2).mono' (measurable_norm.mul hf.1).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  have h0 := hf.2.1 v
  rw [Real.norm_of_nonneg (by positivity)]
  have : ‖v‖ ≤ 1 + ‖v‖^2 := by nlinarith [sq_nonneg (‖v‖-1),norm_nonneg v]
  simp only [Pi.add_apply]
  nlinarith

theorem rootShift_integral {g : Density} (hg : Admissible g) (hi : EntropyFinite g) :
    (∫ v, rootShift g v) = entropy g + (∫ v, ‖v‖ * g v) + ∫ v, rootFloor v := by
  unfold rootShift
  have hh : Integrable (fun v => g v * Real.log (g v) + ‖v‖ * g v) := Integrable.add hi (first_int hg)
  rw [integral_add hh rootFloor_int,integral_add hi (first_int hg)]
  rfl

theorem rootShift_int {f : Density} (hf : Admissible f) :
    Integrable (rootShift f) ↔ EntropyFinite f := by
  constructor
  · intro hi
    refine ((hi.sub rootFloor_int).sub (first_int hf)).congr (ae_of_all _ fun v => ?_)
    simp [rootShift]
  · exact fun hi => Integrable.add (Integrable.add hi (first_int hf)) rootFloor_int

variable {M : ℝ} {κ : ℕ → ℝ} {g : ℕ → Density} {h : Density}

/-- First moments converge, because the energies are bounded. -/
theorem first_limit (hg : ∀ n, Admissible (g n)) (hge : ∀ n, energy (g n) ≤ M)
    (hh : Admissible h) (hhe : energy h ≤ M) (hw : WeakL1 g h) :
    Tendsto (fun n => ∫ v, ‖v‖ * g n v) atTop (𝓝 (∫ v, ‖v‖ * h v)) := by
  have hM : 0 ≤ M := (energy_nn hh).trans hhe
  have htail {u : Density} (hu : Admissible u) (hue : energy u ≤ M) {R : ℝ} (hR : 0 < R) :
      |(∫ v, ‖v‖ * u v) - ∫ v, min ‖v‖ R * u v| ≤ M/R := by
    have hb (v : Vel) : |min ‖v‖ R| ≤ R := by
      rw [abs_of_nonneg (le_min (norm_nonneg v) hR.le)]
      exact min_le_right _ _
    have hm : Measurable (fun v : Vel => min ‖v‖ R) := by fun_prop
    rw [← integral_sub (first_int hu) (bounded_int hu.2.2.1 hm hb)]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono ((first_int hu).sub (bounded_int hu.2.2.1 hm hb)).abs
      (hu.2.2.2.const_mul (1/R)) fun v => ?_).trans ?_
    · have h0 := hu.2.1 v
      change |‖v‖ * u v - min ‖v‖ R * u v| ≤ 1/R * (‖v‖^2 * u v)
      have hs : 0 ≤ ‖v‖ - min ‖v‖ R := sub_nonneg.mpr (min_le_left _ _)
      rw [← sub_mul,abs_mul,abs_of_nonneg h0,abs_of_nonneg hs,← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ h0
      rcases le_total ‖v‖ R with hr|hr
      · rw [min_eq_left hr,sub_self]
        positivity
      · rw [min_eq_right hr,one_div,← div_eq_inv_mul,le_div_iff₀ hR]
        nlinarith
    · rw [integral_const_mul,one_div,← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right hue hR.le
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R,hR⟩ : ∃ R > 0, M/R < ε/3 := by
    refine ⟨3*(M+1)/ε,by positivity,?_⟩
    rw [div_div_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith
  have hm : Measurable (fun v : Vel => min ‖v‖ R) := by fun_prop
  have hl := hw _ hm ⟨R,fun v => by
    rw [abs_of_nonneg (le_min (norm_nonneg v) hR.1.le)]
    exact min_le_right _ _⟩
  filter_upwards [Metric.tendsto_nhds.mp hl (ε/3) (by positivity)] with n hn
  have h₁ := abs_le.mp (htail (hg n) (hge n) hR.1)
  have h₂ := abs_le.mp (htail hh hhe hR.1)
  rw [Real.dist_eq,abs_lt] at hn ⊢
  constructor <;> linarith [hR.2]

theorem mass_limit (hw : WeakL1 g h) : Tendsto (fun n => mass (g n)) atTop (𝓝 (mass h)) := by
  have := hw (fun _ => 1) measurable_const ⟨1,fun v => by simp⟩
  simp only [one_mul] at this
  exact this

theorem weak_of_L1 (hg : ∀ n, Integrable (g n)) (hh : Integrable h)
    (hl : Tendsto (fun n => ∫ v, |g n v - h v|) atTop (𝓝 0)) : WeakL1 g h := by
  rintro φ hm ⟨C,hb⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (by simpa using hl.const_mul C)
  rw [Real.dist_eq,← integral_sub (bounded_int (hg n) hm hb) (bounded_int hh hm hb),
    ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((bounded_int (hg n) hm hb).sub (bounded_int hh hm hb)).abs
    (((hg n).sub hh).abs.const_mul C) fun v => ?_)
  simp only [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (hb v) (abs_nonneg _)

theorem gvel_bounded {δ : ℝ} (hd : 0 < δ) : ∃ C, ∀ v, |gVel δ v| ≤ C := by
  refine ⟨(2 * Real.pi * δ^2) ^ (-3/2 : ℝ),fun v => ?_⟩
  unfold gVel
  rw [abs_of_nonneg (by positivity)]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- Mollified densities converge at every point. -/
theorem smooth_limit (hw : WeakL1 g h) {δ : ℝ} (hd : 0 < δ) (v : Vel) :
    Tendsto (fun n => smooth δ (g n) v) atTop (𝓝 (smooth δ h v)) := by
  obtain ⟨C,hC⟩ := gvel_bounded hd
  exact hw (fun w => gVel δ (v-w)) (by unfold gVel; fun_prop) ⟨C,fun w => hC _⟩

theorem smooth_weak (hg : ∀ n, Admissible (g n)) (hh : Admissible h) (hw : WeakL1 g h)
    {δ : ℝ} (hd : 0 < δ) : WeakL1 (fun n => smooth δ (g n)) (smooth δ h) := by
  have hi {f : Density} (hf : Admissible f) := smooth_mass hd hf.2.2.1
  have hp {f : Density} (hf : Admissible f) (v : Vel) : 0 ≤ smooth δ f v :=
    integral_nonneg fun w => mul_nonneg (by unfold gVel; positivity) (hf.2.1 w)
  refine weak_of_L1 (fun n => (hi (hg n)).1) (hi hh).1 ?_
  refine production_L1 (fun n => (hi (hg n)).1) (hi hh).1 (fun n => ae_of_all _ (hp (hg n)))
    (ae_of_all _ (hp hh)) (ae_of_all _ fun v ε hε => ?_) ?_
  · filter_upwards [(smooth_limit hw hd v).eventually (lt_mem_nhds (by linarith :
      smooth δ h v - ε < smooth δ h v))] with n hn
    exact hn.le
  · have e (f : Density) (hf : Admissible f) : (∫ v, smooth δ f v) = mass f := (hi hf).2
    simp only [e _ (hg _),e _ hh]
    exact mass_limit hw

theorem smooth_energy_bound {f : Density} (hf : Admissible f) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    energy (smooth δ f) ≤ 2 * (energy f + energy (gVel 1) * mass f) := by
  rw [(energy_smooth hf hd hd').2]
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => ?_) (energy_dominator hf)
    (ae_of_all _ fun z => (le_abs_self _).trans (weightedShift_bound hf hd.le hd' z))).trans
      (le_of_eq ?_)
  · exact mul_nonneg (sq_nonneg _) (mul_nonneg (gaussian_admissible.2.1 _) (hf.2.1 _))
  · have hg := gaussian_admissible
    unfold shiftMajor
    rw [integral_const_mul]
    have e₁ := integral_prod_mul (μ := volume) (ν := volume) (gVel 1) (fun v => ‖v‖^2 * f v)
    have e₂ := integral_prod_mul (μ := volume) (ν := volume) (fun v => ‖v‖^2 * gVel 1 v) f
    rw [(vel_normalized zero_lt_one).2,one_mul] at e₁
    have e : (∫ z : Pair, (gVel 1 z.1 * (‖z.2‖^2 * f z.2) + ‖z.1‖^2 * gVel 1 z.1 * f z.2)) =
        energy f + energy (gVel 1) * mass f := by
      refine (integral_add (μ := (volume : Measure Vel).prod volume)
        (hg.2.2.1.mul_prod hf.2.2.2) (hg.2.2.2.mul_prod hf.2.2.1)).trans ?_
      exact congrArg₂ (· + ·) e₁ e₂
    rw [e]

/-- Fatou for the entropy with converging first moments. -/
theorem entropy_fatou {f : Density} (hf : Admissible f) {u : ℕ → Density}
    (hu : ∀ n, Admissible (u n)) (hi : ∀ n, EntropyFinite (u n))
    (ht : ∀ᵐ v, Tendsto (fun n => u n v) atTop (𝓝 (f v)))
    (he : Tendsto (fun n => ∫ v, ‖v‖ * u n v) atTop (𝓝 (∫ v, ‖v‖ * f v)))
    {C : ℝ} (hb : ∀ n, entropy (u n) ≤ C) : EntropyFinite f ∧ entropy f ≤ C := by
  let m := ∫ v, rootFloor v
  let A (n : ℕ) := C + (∫ v, ‖v‖ * u n v) + m
  let A' := C + (∫ v, ‖v‖ * f v) + m
  have hA : Tendsto A atTop (𝓝 A') := (he.const_add C).add_const m
  have hmeas {w : Density} (hw : Measurable w) : Measurable (rootShift w) := by
    unfold rootShift rootFloor
    exact ((hw.mul hw.log).add (measurable_norm.mul hw)).add (by fun_prop)
  have hle (n) : (∫ v, rootShift (u n) v) ≤ A n := by
    rw [rootShift_integral (hu n) (hi n)]
    exact add_le_add_left (add_le_add_left (hb n) _) _
  have hA0 (n) : 0 ≤ A n := (integral_nonneg (rootShift_nn (hu n).2.1)).trans (hle n)
  have hA0' : 0 ≤ A' := ge_of_tendsto' hA hA0
  have hf' : (∫⁻ v, ENNReal.ofReal (rootShift f v)) ≤ ENNReal.ofReal A' := by
    have hs : ∀ᵐ v, liminf (fun n => ENNReal.ofReal (rootShift (u n) v)) atTop =
        ENNReal.ofReal (rootShift f v) := by
      filter_upwards [ht] with v hz
      have hl := ((Real.continuous_mul_log.continuousAt.tendsto.comp hz).add
        (hz.const_mul ‖v‖)).add_const (rootFloor v)
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl).liminf_eq
    rw [← lintegral_congr_ae hs]
    refine (lintegral_liminf_le fun n => (hmeas (hu n).1).ennreal_ofReal).trans ?_
    have hlim := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hA).liminf_eq
    refine (liminf_le_liminf (Eventually.of_forall fun n => ?_)).trans_eq hlim
    rw [← ofReal_integral_eq_lintegral_ofReal ((rootShift_int (hu n)).mpr (hi n))
      (ae_of_all _ (rootShift_nn (hu n).2.1))]
    exact ENNReal.ofReal_le_ofReal (hle n)
  have hfi : Integrable (rootShift f) := by
    refine ⟨(hmeas hf.1).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (rootShift_nn hf.2.1))]
    exact hf'.trans_lt ENNReal.ofReal_lt_top
  have hfin := (rootShift_int hf).mp hfi
  refine ⟨hfin,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ (rootShift_nn hf.2.1)),
    rootShift_integral hf hfin] at hf'
  have := (ENNReal.ofReal_le_ofReal_iff hA0').mp hf'
  simp only [A'] at this
  linarith

/-- Lower semicontinuity of the entropy under weak convergence. -/
theorem entropy_lower (hκ : Tendsto κ atTop (𝓝 0)) (hg : ∀ n, Tame M κ (g n)) (hh : Tame M κ h)
    (hw : WeakL1 g h) (hi : ∀ n, EntropyFinite (g n)) {C : ℝ} (hb : ∀ n, entropy (g n) ≤ C) :
    EntropyFinite h ∧ entropy h ≤ C := by
  let d (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hd (n) : 0 < d n := by unfold d; positivity
  have hd' (n) : d n ≤ 1 := by
    unfold d
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have ht : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs {δ : ℝ} (h₁ : 0 < δ) (h₂ : δ ≤ 1) : entropy (smooth δ h) ≤ C := by
    refine (entropy_fatou (smooth_admissible hh.adm h₁ h₂)
      (fun n => smooth_admissible (hg n).adm h₁ h₂)
      (fun n => smooth_entropy_finite (hg n).adm h₁ h₂)
      (ae_of_all _ (smooth_limit hw h₁)) ?_
      (fun n => (smooth_entropy_le (hg n).adm h₁ h₂ (hi n)).trans (hb n))).2
    have hE {f : Density} (hf : Tame M κ f) :
        energy (smooth δ f) ≤ 2 * (M + energy (gVel 1) * M) := by
      refine (smooth_energy_bound hf.adm h₁ h₂).trans ?_
      have := mul_le_mul_of_nonneg_left hf.mass_le (energy_nn gaussian_admissible)
      linarith [hf.energy_le]
    exact first_limit (fun n => smooth_admissible (hg n).adm h₁ h₂) (fun n => hE (hg n))
      (smooth_admissible hh.adm h₁ h₂) (hE hh) (smooth_weak (fun n => (hg n).adm) hh.adm hw h₁)
  by_cases hfin : EntropyFinite h
  · exact ⟨hfin,le_of_tendsto' ((recover_entropy hh.adm hd hd' ht).1 hfin) fun n => hs (hd n) (hd' n)⟩
  · have hz := (recover_entropy hh.adm hd hd' ht).2 hfin
    obtain ⟨n,hn⟩ := (hz.eventually_gt_atTop C).exists
    exact absurd (hs (hd n) (hd' n)) (not_le.mpr hn)

end Weak

end Kinetic
end
