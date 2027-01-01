module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailWindow

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Tail

open Weak Graze

variable {γ M : ℝ} {f : Path} {K : Dynamics}

/-- The energy above the level R at the time t. -/
def highEnergy (f : Path) (R t : ℝ) : ℝ := ∫ v, above R v * f t v

/-- The data that a global solution provides for all times. -/
structure Settled (γ : ℝ) (K : Dynamics) (f : Path) (M : ℝ) : Prop where
  low : -4 ≤ γ
  neg : γ < 0
  active : Active K
  sol : Global γ K f
  pos : 0 < mass (f 0)
  bound : mass (f 0) + energy (f 0) ≤ M

theorem Settled.adm (h : Settled γ K f M) {t : ℝ} (ht : 0 ≤ t) : Admissible (f t) :=
  (sol_energy (h.sol (t+1) (by linarith))).2.2.1 t ⟨ht,by linarith⟩

theorem Settled.same (h : Settled γ K f M) {t : ℝ} (ht : 0 ≤ t) : SameMoments (f t) (f 0) :=
  conserves_admitted h.low h.neg (by linarith : 0 < t+1) (admits_of_active h.active) f
    (h.sol (t+1) (by linarith)) t ⟨ht,by linarith⟩

theorem Settled.sum_le (h : Settled γ K f M) {t : ℝ} (ht : 0 ≤ t) : mass (f t) + energy (f t) ≤ M := by
  obtain ⟨h₁,_,h₂⟩ := h.same ht
  rw [h₁,h₂]
  exact h.bound

theorem Settled.nn (h : Settled γ K f M) : 0 < M := by
  linarith [h.pos,h.bound,energy_nn (h.adm le_rfl)]

/-- The production is integrable over all times. -/
theorem Settled.production (h : Settled γ K f M) : (∫⁻ t in Ioi (0:ℝ), prodD γ K (f t)) < ⊤ := by
  have hle (n : ℕ) : (∫⁻ t in Ioc (0:ℝ) n, prodD γ K (f t)) ≤
      ENNReal.ofReal (runBudget M (entropy (f 0))) := by
    rcases Nat.eq_zero_or_pos n with hn|hn
    · subst hn
      simp
    · have hn' : (0:ℝ) < n := by exact_mod_cast hn
      have hr := run_of_sol h.low h.neg hn' (admits_of_active h.active) (h.sol n hn') h.bound le_rfl
      have := hr.budget
      have hfin := hr.fin
      change (total (prodD γ K ∘ f) 0 n) ≤ _
      rw [← ENNReal.ofReal_toReal hfin.ne]
      exact ENNReal.ofReal_le_ofReal this
  have hu : Ioi (0:ℝ) = ⋃ n : ℕ, Ioc (0:ℝ) n := by
    ext t
    simp only [mem_Ioi,mem_iUnion,mem_Ioc]
    constructor
    · intro ht
      obtain ⟨n,hn⟩ := exists_nat_ge t
      exact ⟨n,ht,hn⟩
    · rintro ⟨n,ht,_⟩
      exact ht
  have hm : Monotone fun n : ℕ => Ioc (0:ℝ) n := fun a b hab =>
    Ioc_subset_Ioc_right (by exact_mod_cast hab)
  rw [hu,setLIntegral_iUnion_of_directed _ (hm.directed_le)]
  exact (iSup_le hle).trans_lt ENNReal.ofReal_lt_top

theorem Settled.parts (h : Settled γ K f M) {s t : ℝ} (hs : 0 ≤ s) (R : ℝ) :
    IntegrableOn (fun r => (partK γ K R (f r)).toReal) (Ioc s t) := by
  have hK := admits_of_active h.active
  rcases le_or_gt t s with hst|hst
  · rw [Ioc_eq_empty (not_lt.mpr hst)]
    exact integrableOn_empty
  have ht : 0 < t := hs.trans_lt hst
  have hsol := h.sol t ht
  have hfm := (sol_energy hsol).2.1
  have hsub : Ioc s t ⊆ Ioc 0 t := Ioc_subset_Ioc_left hs
  have hdm := sol_measurable hK hsol
  have hfin := (sol_data hsol).2
  have hdi : IntegrableOn (fun r => (prodD γ K (f r)).toReal) (Ioc 0 t) :=
    integrable_toReal_of_lintegral_ne_top hdm hfin.ne
  have hall : IntegrableOn (fun r => (partK γ K R (f r)).toReal) (Ioc 0 t) := by
    refine Integrable.mono' hdi (part_time hK R hfm).ennreal_toReal.aestronglyMeasurable ?_
    filter_upwards [ae_lt_top' hdm hfin.ne,ae_restrict_mem measurableSet_Ioc] with r hr hm
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hr.ne (part_le_total (h.adm hm.1.le) hr R)
  exact hall.mono_set hsub

/-- The total production at energies above the level R. -/
def rare (γ : ℝ) (K : Dynamics) (f : Path) (R : ℝ) : ℝ := (∫⁻ t in Ioi (0:ℝ), partK γ K R (f t)).toReal

theorem Settled.rare_fin (h : Settled γ K f M) (R : ℝ) : (∫⁻ t in Ioi (0:ℝ), partK γ K R (f t)) < ⊤ := by
  have hfin : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), prodD γ K (f t) < ⊤ := by
    have hu : Ioi (0:ℝ) = ⋃ n : ℕ, Ioc (0:ℝ) n := by
      ext t
      simp only [mem_Ioi,mem_iUnion,mem_Ioc]
      constructor
      · intro ht
        obtain ⟨n,hn⟩ := exists_nat_ge t
        exact ⟨n,ht,hn⟩
      · rintro ⟨n,ht,_⟩
        exact ht
    rw [hu,ae_restrict_iUnion_iff]
    intro n
    rcases Nat.eq_zero_or_pos n with hn|hn
    · subst hn
      simp
    · have hn' : (0:ℝ) < n := by exact_mod_cast hn
      have hs := h.sol n hn'
      exact ae_lt_top' (sol_measurable (admits_of_active h.active) hs) (sol_data hs).2.ne
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) h.production
  filter_upwards [hfin,ae_restrict_mem measurableSet_Ioi] with t ht hm
  exact part_le_total (h.adm (le_of_lt hm)) ht R

theorem Settled.rare_bound (h : Settled γ K f M) {s t : ℝ} (hs : 0 ≤ s) (R : ℝ) :
    (∫ r in Ioc s t, (partK γ K R (f r)).toReal) ≤ rare γ K f R := by
  have hm : 0 ≤ᵐ[volume.restrict (Ioc s t)] fun r => (partK γ K R (f r)).toReal :=
    ae_of_all _ fun _ => ENNReal.toReal_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae hm (h.parts hs R).aestronglyMeasurable]
  refine ENNReal.toReal_mono (h.rare_fin R).ne ?_
  refine (lintegral_mono fun r => ENNReal.ofReal_toReal_le).trans ?_
  exact lintegral_mono_set fun r hr => hs.trans_lt hr.1

theorem Settled.rare_vanish (h : Settled γ K f M) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (h1 : ∀ n, 1 ≤ R n) :
    Tendsto (fun n => rare γ K f (R n)) atTop (𝓝 0) := by
  have hK := admits_of_active h.active
  have hfm : Measurable (Function.uncurry f) := (sol_energy (h.sol 1 one_pos)).2.1
  have hfin : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), partK γ K 1 (f t) < ⊤ ∧ prodD γ K (f t) < ⊤ := by
    have hu : Ioi (0:ℝ) = ⋃ n : ℕ, Ioc (0:ℝ) n := by
      ext t
      simp only [mem_Ioi,mem_iUnion,mem_Ioc]
      constructor
      · intro ht
        obtain ⟨n,hn⟩ := exists_nat_ge t
        exact ⟨n,ht,hn⟩
      · rintro ⟨n,ht,_⟩
        exact ht
    rw [hu,ae_restrict_iUnion_iff]
    intro n
    rcases Nat.eq_zero_or_pos n with hn|hn
    · subst hn
      simp
    · have hn' : (0:ℝ) < n := by exact_mod_cast hn
      have hs := h.sol n hn'
      filter_upwards [ae_lt_top' (sol_measurable hK hs) (sol_data hs).2.ne,
        ae_restrict_mem measurableSet_Ioc] with t ht hm
      exact ⟨(part_le_total (h.adm hm.1.le) ht 1).trans_lt ht,ht⟩
  have hl := tendsto_lintegral_of_dominated_convergence' (μ := volume.restrict (Ioi (0:ℝ)))
    (F := fun n t => partK γ K (R n) (f t)) (f := fun _ => 0) (fun t => partK γ K 1 (f t))
    (fun n => (part_time hK (R n) hfm).aemeasurable) (fun n => by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact part_anti (h.adm (le_of_lt ht)) one_pos (h1 n)) (h.rare_fin 1).ne (by
      filter_upwards [hfin,ae_restrict_mem measurableSet_Ioi] with t ht hm
      exact part_vanish hK (h.adm (le_of_lt hm)) ht.2 hR)
  rw [lintegral_zero] at hl
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl
  rwa [ENNReal.toReal_zero] at this

theorem above_int {R : ℝ} (hR : 1 ≤ R) {u : Density} (hu : Admissible u) :
    Integrable (fun v => above R v * u v) := by
  refine hu.2.2.2.mono' ((above_meas R hR).mul hu.1).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  obtain ⟨h₁,h₂⟩ := above_bounds (by linarith : 0 < R) v
  rw [Real.norm_of_nonneg (mul_nonneg h₁ (hu.2.1 v))]
  exact mul_le_mul_of_nonneg_right h₂ (hu.2.1 v)

theorem Settled.high_bounds (h : Settled γ K f M) {R t : ℝ} (hR : 1 ≤ R) (ht : 0 ≤ t) :
    0 ≤ highEnergy f R t ∧ highEnergy f R t ≤ M := by
  have hu := h.adm ht
  have hR0 : 0 < R := by linarith
  refine ⟨integral_nonneg fun v => mul_nonneg (above_bounds hR0 v).1 (hu.2.1 v),?_⟩
  have := integral_mono (above_int hR hu) hu.2.2.2 fun v =>
    mul_le_mul_of_nonneg_right (above_bounds hR0 v).2 (hu.2.1 v)
  have h₂ := h.sum_le ht
  have h₃ := mass_nn hu
  change highEnergy f R t ≤ energy (f t) at this
  linarith

/-- The step between two levels. -/
theorem Settled.high_step (h : Settled γ K f M) {A R t : ℝ} (hA : 1 ≤ A) (hR : A ≤ R) (ht : 0 ≤ t) :
    highEnergy f (2*R) t ≤ highEnergy f R t ∧ highEnergy f R t - highEnergy f (2*R) t ≤
      9 * (delay γ R * tailSize γ A R (f t) + M*(1+A^8)/Real.sqrt R) := by
  have hu := h.adm ht
  have hR1 : 1 ≤ R := hA.trans hR
  have hR0 : 0 < R := by linarith
  have i₁ := above_int hR1 hu
  have i₂ := above_int (by linarith : 1 ≤ 2*R) hu
  have i₃ : Integrable (fun v => plateau R v * f t v) :=
    bounded_int hu.2.2.1 (plateau_meas R) (C := R^2) fun v => by
      rw [abs_of_nonneg (plateau_nn R v)]
      exact plateau_le R v
  constructor
  · refine integral_mono i₂ i₁ fun v => mul_le_mul_of_nonneg_right ?_ (hu.2.1 v)
    linarith [(above_double hR0 v).1]
  · have h₁ := integral_mono (i₁.sub i₂) (i₃.const_mul 9) fun v => by
      have := mul_le_mul_of_nonneg_right (above_double hR0 v).2 (hu.2.1 v)
      simp only [Pi.sub_apply]
      linarith
    have e := integral_sub i₁ i₂
    rw [integral_const_mul] at h₁
    change highEnergy f R t - highEnergy f (2*R) t ≤ _
    have h₂ := plateau_control h.low h.neg hA hR hu (h.sum_le ht)
    refine (le_of_eq e.symm).trans (h₁.trans ?_)
    linarith

theorem tail_time {f : Path} (hf : Measurable (Function.uncurry f)) (γ A R : ℝ) :
    Measurable fun t => tailSize γ A R (f t) := by
  have : Measurable (fun p : ℝ × Vel => late γ A R p.2 * f p.1 p.2) :=
    ((late_meas γ A R).comp measurable_snd).mul hf
  exact (this.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The change of the energy above a level between two times. -/
theorem Settled.high_change (h : Settled γ K f M) {A c C : ℝ} (hA : 1 ≤ A)
    (hd : ∀ R, A ≤ R → ∀ u, Admissible u → mass (f 0) ≤ mass u → mass u + energy u ≤ M → prodD γ K u < ⊤ →
      -pairing γ K (below R) u ≤ -c * tailSize γ A R u + C * ((partK γ K R u).toReal + fade γ R))
    {R s t : ℝ} (hR : A ≤ R) (hs : 0 ≤ s) (hst : s < t) :
    IntegrableOn (fun r => tailSize γ A R (f r)) (Ioc s t) ∧
    highEnergy f R t ≤ highEnergy f R s - c * (∫ r in Ioc s t, tailSize γ A R (f r)) +
      C * (∫ r in Ioc s t, (partK γ K R (f r)).toReal) + C * ((t-s) * fade γ R) := by
  have hR1 : 1 ≤ R := hA.trans hR
  have hK := admits_of_active h.active
  have ht : 0 < t := hs.trans_lt hst
  have hsol := h.sol t ht
  obtain ⟨w₁,w₂⟩ := weak_mild h.low h.neg h.active hsol (below_mild hR1) (fun v => below_bound (R := R) v)
    hs hst le_rfl
  have hfm := (sol_energy hsol).2.1
  have hYi : IntegrableOn (fun r => tailSize γ A R (f r)) (Ioc s t) := by
    refine Integrable.mono' (g := fun _ => R^2*M) (integrable_const _)
      (tail_time hfm γ A R).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 : 0 ≤ r := hs.trans hr.1.le
    have hu := h.adm hr0
    rw [Real.norm_of_nonneg (tail_nn hu)]
    have h₁ := integral_mono (late_int h.neg.le hA R hu) (hu.2.2.1.const_mul (R^2)) fun v =>
      mul_le_mul_of_nonneg_right (late_le h.neg.le hA R v) (hu.2.1 v)
    rw [integral_const_mul] at h₁
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg R))
    change mass (f r) ≤ M
    linarith [h.sum_le hr0,energy_nn hu]
  have hPi := h.parts (t := t) hs R
  refine ⟨hYi,?_⟩
  have hae : ∀ᵐ r ∂volume.restrict (Ioc s t), -pairing γ K (below R) (f r) ≤
      -c * tailSize γ A R (f r) + C * ((partK γ K R (f r)).toReal + fade γ R) := by
    have hsub : Ioc s t ⊆ Ioc 0 t := Ioc_subset_Ioc_left hs
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (ae_lt_top' (sol_measurable hK hsol) (sol_data hsol).2.ne),ae_restrict_mem measurableSet_Ioc] with r hr hm
    have hr0 : 0 ≤ r := hs.trans hm.1.le
    exact hd R hR _ (h.adm hr0) (h.same hr0).1.ge (h.sum_le hr0) hr
  have hci : IntegrableOn (fun _ : ℝ => fade γ R) (Ioc s t) := integrable_const _
  have hsum : IntegrableOn (fun r => (partK γ K R (f r)).toReal + fade γ R) (Ioc s t) := hPi.add hci
  have hle : (∫ r in Ioc s t, -pairing γ K (below R) (f r)) ≤ ∫ r in Ioc s t,
      (-c * tailSize γ A R (f r) + C * ((partK γ K R (f r)).toReal + fade γ R)) :=
    integral_mono_ae w₁.neg ((hYi.const_mul (-c)).add (hsum.const_mul C)) hae
  have e₁ : (∫ r in Ioc s t, (-c * tailSize γ A R (f r) + C * ((partK γ K R (f r)).toReal + fade γ R))) =
      -c * (∫ r in Ioc s t, tailSize γ A R (f r)) +
      C * ((∫ r in Ioc s t, (partK γ K R (f r)).toReal) + (t-s) * fade γ R) := by
    rw [integral_add (hYi.const_mul (-c)) (hsum.const_mul C),integral_const_mul,integral_const_mul,
      integral_add hPi hci,setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hst.le]
  rw [integral_neg,← w₂] at hle
  have hen (r : ℝ) (hr : 0 ≤ r) : highEnergy f R r = energy (f 0) - ∫ v, below R v * f r v := by
    have hu := h.adm hr
    have hb := bounded_int hu.2.2.1 (below_mild hR1).smooth.continuous.measurable (C := 3*R^2)
      fun v => below_bound (R := R) v
    rw [← (h.same hr).2.2,energy,← integral_sub hu.2.2.2 hb]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [above]
    ring
  rw [hen t ht.le,hen s hs]
  have := hle.trans_eq e₁
  linarith

end Tail

end Kinetic
end
