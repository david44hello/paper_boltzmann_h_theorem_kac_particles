module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.UniqueWide

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Unique

open Weak Graze Tail

variable {γ M B T : ℝ} {K : Dynamics} {f : Path}

/-- What the weak form along the time needs from a solution. -/
structure Course (γ : ℝ) (K : Dynamics) (T M H : ℝ) (f : Path) : Prop where
  run : Run M H T (prodD γ K) f
  ev : Evolves (pairing γ K) f T
  same : ∀ t ∈ Icc 0 T, SameMoments (f t) (f 0)

variable {H : ℝ}

/-- The weak equation for one test function without decay. -/
theorem wide_mild (hw : Wide γ K) (h : Course γ K T M H f) {φ : Density} {C : ℝ}
    (hφ : Mild φ B) (hC : ∀ v, |φ v| ≤ C) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t ≤ T) : IntegrableOn (fun r => pairing γ K φ (f r)) (Ioc s t) ∧
      (∫ v, φ v * f t v) - (∫ v, φ v * f s v) = ∫ r in Ioc s t, pairing γ K φ (f r) := by
  obtain ⟨ψ,A,h₁,h₂,h₃,h₄,h₅⟩ := mild_approx hφ hC
  obtain ⟨hT,hfm,hadm,hM,_,_,hdm,hfin,_⟩ := h.run
  have hev := h.ev
  obtain ⟨D,hD0,hD⟩ := hw.bound A M
  have hsub : Ioc s t ⊆ Ioc 0 T := Ioc_subset_Ioc hs ht
  have hdi : IntegrableOn (fun r => (prodD γ K (f r)).toReal) (Ioc s t) :=
    IntegrableOn.mono_set (integrable_toReal_of_lintegral_ne_top hdm hfin.ne) hsub
  have hgood : ∀ᵐ r ∂volume.restrict (Ioc s t), Admissible (f r) ∧ mass (f r) + energy (f r) ≤ M ∧
      prodD γ K (f r) < ⊤ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (ae_lt_top' hdm hfin.ne),
      ae_restrict_mem measurableSet_Ioc] with r hr hm
    have := Ioc_subset_Icc_self (hsub hm)
    exact ⟨hadm r this,hM r this,hr⟩
  have hv (v : Vel) : Tendsto (fun n => ψ n v) atTop (𝓝 (φ v)) :=
    tendsto_const_nhds.congr' ((h₅ v).mono fun n hn => hn.eq_of_nhds.symm)
  have hlim : ∀ᵐ r ∂volume.restrict (Ioc s t), Tendsto (fun n => pairing γ K (ψ n) (f r)) atTop
      (𝓝 (pairing γ K φ (f r))) := hgood.mono fun r hr => hw.conv ψ φ A h₂ h₃ hv _ hr.1 hr.2.2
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
      ((hadm r hr).2.2.1.const_mul C) (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => (hv v).mul_const _)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ((hadm r hr).2.1 v)]
    exact mul_le_mul_of_nonneg_right (h₄ n v) ((hadm r hr).2.1 v)
  have hsm : s ∈ Icc 0 T := ⟨hs,hst.le.trans ht⟩
  have htm : t ∈ Icc 0 T := ⟨hs.trans hst.le,ht⟩
  refine tendsto_nhds_unique ((hL t htm).sub (hL s hsm)) (hR.congr fun n => ?_)
  rw [← (hev (ψ n) (h₁ n) s t hs hst ht).2,test_difference (h₁ n) (hadm t htm).2.2.1 (hadm s hsm).2.2.1]

/-- A test function that depends on the time, with its derivative. -/
structure Moving (ψ ψ' : ℝ → Density) (T B C : ℝ) : Prop where
  mild : ∀ t ∈ Icc 0 T, Mild (ψ t) B
  le : ∀ t ∈ Icc 0 T, ∀ v, |ψ t v| ≤ C
  meas : Measurable (Function.uncurry ψ')
  growth : ∀ t v, |ψ' t v| ≤ C * (1+‖v‖^2)
  change : ∀ v s t, 0 ≤ s → s ≤ t → t ≤ T → ψ t v - ψ s v = ∫ τ in Ioc s t, ψ' τ v

variable {ψ ψ' : ℝ → Density} {C : ℝ}

theorem Moving.lip (h : Moving ψ ψ' T B C) (v : Vel) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    |ψ t v - ψ s v| ≤ C*(1+‖v‖^2)*(t-s) := by
  rw [h.change v s t hs hst ht]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc s t) (C := C*(1+‖v‖^2))
    (f := fun τ => ψ' τ v) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) fun τ _ => h.growth τ v
  rwa [Real.volume_real_Ioc_of_le hst] at this

/-- One small step in time. -/
theorem Moving.step (hw : Wide γ K) (hf : Course γ K T M H f) (h : Moving ψ ψ' T B C)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    IntegrableOn (fun r => pairing γ K (ψ s) (f r) + ∫ v, ψ' r v * f t v) (Ioc s t) ∧
    (∫ v, ψ t v * f t v) - (∫ v, ψ s v * f s v) =
      ∫ r in Ioc s t, (pairing γ K (ψ s) (f r) + ∫ v, ψ' r v * f t v) := by
  have hadm := hf.run.adm
  have hsm : s ∈ Icc 0 T := ⟨hs,hst.le.trans ht⟩
  have htm : t ∈ Icc 0 T := ⟨hs.trans hst.le,ht⟩
  obtain ⟨h₁,h₂⟩ := wide_mild hw hf (h.mild s hsm) (h.le s hsm) hs hst ht
  have hu := hadm t htm
  have hC : 0 ≤ C := (abs_nonneg _).trans (h.le s hsm 0)
  have hjm : Measurable (fun p : ℝ × Vel => ψ' p.1 p.2 * f t p.2) := h.meas.mul (hu.1.comp measurable_snd)
  have hji : Integrable (fun p : ℝ × Vel => ψ' p.1 p.2 * f t p.2) ((volume.restrict (Ioc s t)).prod volume) := by
    have hi : Integrable (fun p : ℝ × Vel => (1:ℝ) * (C * ((1+‖p.2‖^2) * f t p.2)))
        ((volume.restrict (Ioc s t)).prod volume) :=
      (integrable_const (1:ℝ)).mul_prod ((moment_int hu).const_mul C)
    refine hi.mono' hjm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hu.2.1 _)]
    have := mul_le_mul_of_nonneg_right (h.growth p.1 p.2) (hu.2.1 p.2)
    linarith
  have h₃ := hji.integral_prod_left
  refine ⟨h₁.add h₃,?_⟩
  have h₄ : (∫ r in Ioc s t, (pairing γ K (ψ s) (f r) + ∫ v, ψ' r v * f t v)) =
      (∫ r in Ioc s t, pairing γ K (ψ s) (f r)) + ∫ r in Ioc s t, ∫ v, ψ' r v * f t v := integral_add h₁ h₃
  have h₅ : (∫ r in Ioc s t, ∫ v, ψ' r v * f t v) = ∫ v, (ψ t v - ψ s v) * f t v := by
    rw [integral_integral_swap hji]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [integral_mul_const]
    rw [h.change v s t hs hst.le ht]
  have b (r : ℝ) (hr : r ∈ Icc 0 T) : Integrable (fun v => ψ r v * f t v) :=
    bounded_int hu.2.2.1 (h.mild r hr).smooth.continuous.measurable (h.le r hr)
  have h₆ : (∫ v, (ψ t v - ψ s v) * f t v) = (∫ v, ψ t v * f t v) - ∫ v, ψ s v * f t v := by
    rw [← integral_sub (b t htm) (b s hsm)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only
    ring
  rw [h₄,h₅,h₆,← h₂]
  ring

/-- The weak equation for a test function that depends on the time. -/
theorem Moving.course (hw : Wide γ K) (hf : Course γ K T M H f)
    (h : Moving ψ ψ' T B C) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ T) :
    IntegrableOn (fun r => pairing γ K (ψ r) (f r) + ∫ v, ψ' r v * f r v) (Ioc 0 t) ∧
    (∫ v, ψ t v * f t v) - (∫ v, ψ 0 v * f 0 v) =
      ∫ r in Ioc 0 t, (pairing γ K (ψ r) (f r) + ∫ v, ψ' r v * f r v) := by
  have hT : 0 < T := ht0.trans_le ht
  have hrun := hf.run
  have hcons := hf.same
  have hB : 0 ≤ C := (abs_nonneg _).trans (h.le 0 ⟨le_rfl,hT.le⟩ 0)
  have hfT (r : ℝ) (hr : r ∈ Icc 0 T) := hrun.tame hr
  obtain ⟨A,hA,hAb⟩ := hw.bound B M
  -- the grid
  let hi (n : ℕ) (r : ℝ) : ℝ := ⌈r*((n:ℝ)+1)/t⌉₊ * (t/((n:ℝ)+1))
  let lo (n : ℕ) (r : ℝ) : ℝ := hi n r - t/((n:ℝ)+1)
  have hn (n : ℕ) : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hstep (n : ℕ) : 0 < t/((n:ℝ)+1) := div_pos ht0 (hn n)
  let a (n i : ℕ) : ℝ := i*(t/((n:ℝ)+1))
  have ha0 (n) : a n 0 = 0 := by simp [a]
  have haN (n) : a n (n+1) = t := by simp only [a]; push_cast; field_simp
  have hsucc (n i) : a n (i+1) = a n i + t/((n:ℝ)+1) := by simp only [a]; push_cast; ring
  have hmono (n i) : a n i < a n (i+1) := by rw [hsucc]; linarith [hstep n]
  have hle (n i) (h : i ≤ n+1) : a n i ≤ t := by
    rw [← haN n]
    simp only [a]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (hstep n).le
  have hnn (n i) : 0 ≤ a n i := mul_nonneg (Nat.cast_nonneg i) (hstep n).le
  have hgrid (n i : ℕ) (r : ℝ) (hr : r ∈ Ioc (a n i) (a n (i+1))) : hi n r = a n (i+1) ∧ lo n r = a n i := by
    have h₁ : ⌈r*((n:ℝ)+1)/t⌉₊ = i+1 := by
      rw [Nat.ceil_eq_iff (Nat.succ_ne_zero i)]
      have e₁ := hr.1
      have e₂ := hr.2
      simp only [a] at e₁ e₂
      have e₃ : r*((n:ℝ)+1)/t = r/(t/((n:ℝ)+1)) := by field_simp
      rw [e₃]
      constructor
      · change ((i:ℕ):ℝ) < _
        rw [lt_div_iff₀ (hstep n)]
        exact e₁
      · rw [div_le_iff₀ (hstep n)]
        exact e₂
    have h₂ : hi n r = a n (i+1) := by simp only [hi,a,h₁]
    refine ⟨h₂,?_⟩
    simp only [lo]
    rw [h₂,hsucc]
    ring
  have hcover (n : ℕ) (r : ℝ) (hr : r ∈ Ioc 0 t) : r ≤ hi n r ∧ hi n r ≤ r + t/((n:ℝ)+1) ∧ hi n r ≤ t ∧ 0 ≤ lo n r := by
    have e₃ : r*((n:ℝ)+1)/t = r/(t/((n:ℝ)+1)) := by field_simp
    have hx : 0 < r*((n:ℝ)+1)/t := div_pos (mul_pos hr.1 (hn n)) ht0
    have h₁ := Nat.le_ceil (r*((n:ℝ)+1)/t)
    have h₂ := Nat.ceil_lt_add_one hx.le
    have h₃ : ⌈r*((n:ℝ)+1)/t⌉₊ ≤ n+1 := by
      rw [Nat.ceil_le,div_le_iff₀ ht0]
      push_cast
      have := mul_le_mul_of_nonneg_right hr.2 (hn n).le
      linarith
    have h₄ : 1 ≤ ⌈r*((n:ℝ)+1)/t⌉₊ := Nat.one_le_ceil_iff.mpr hx
    rw [e₃] at h₁ h₂
    rw [div_le_iff₀ (hstep n)] at h₁
    refine ⟨?_,?_,?_,?_⟩
    · simp only [hi]; rw [e₃]; exact h₁
    · have := mul_lt_mul_of_pos_right h₂ (hstep n)
      rw [add_mul,div_mul_cancel₀ _ (hstep n).ne',one_mul] at this
      simp only [hi]; rw [e₃]; exact this.le
    · have := hle n _ h₃
      simp only [a] at this
      exact this
    · have : (1:ℝ) ≤ (⌈r*((n:ℝ)+1)/t⌉₊ : ℝ) := by exact_mod_cast h₄
      have := mul_le_mul_of_nonneg_right this (hstep n).le
      simp only [lo,hi]
      linarith
  let W (n : ℕ) (r : ℝ) : ℝ := pairing γ K (ψ (lo n r)) (f r) + ∫ v, ψ' r v * f (hi n r) v
  let L (r : ℝ) : ℝ := ∫ v, ψ r v * f r v
  have hW (n : ℕ) : IntervalIntegrable (W n) volume 0 t ∧ (∫ r in (0:ℝ)..t, W n r) = L t - L 0 := by
    have piece (i : ℕ) (hi' : i < n+1) : IntervalIntegrable (W n) volume (a n i) (a n (i+1)) ∧
        (∫ r in (a n i)..(a n (i+1)), W n r) = L (a n (i+1)) - L (a n i) := by
      obtain ⟨p₁,p₂⟩ := h.step hw hf (hnn n i) (hmono n i) ((hle n (i+1) hi').trans ht)
      have hc : EqOn (fun r => pairing γ K (ψ (a n i)) (f r) + ∫ v, ψ' r v * f (a n (i+1)) v) (W n)
          (Ioc (a n i) (a n (i+1))) := fun r hr => by
        simp only [W,(hgrid n i r hr).1,(hgrid n i r hr).2]
      refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le (hmono n i).le).mpr
        (p₁.congr_fun hc measurableSet_Ioc),?_⟩
      rw [intervalIntegral.integral_of_le (hmono n i).le,← setIntegral_congr_fun measurableSet_Ioc hc]
      exact p₂.symm
    have h₁ : IntervalIntegrable (W n) volume (a n 0) (a n (n+1)) :=
      IntervalIntegrable.trans_iterate fun k hk => (piece k hk).1
    have h₂ := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := W n) (a := a n) (n := n+1)
      fun k hk => (piece k hk).1
    rw [Finset.sum_congr rfl fun k hk => (piece k (Finset.mem_range.mp hk)).2,
      Finset.sum_range_sub (fun i => L (a n i))] at h₂
    rw [ha0,haN] at h₁ h₂
    exact ⟨h₁,h₂.symm⟩
  have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht
  have hdi : IntegrableOn (fun r => (prodD γ K (f r)).toReal) (Ioc 0 t) :=
    IntegrableOn.mono_set (integrable_toReal_of_lintegral_ne_top hrun.dmeas hrun.fin.ne) hsub
  have hgood : ∀ᵐ r ∂volume.restrict (Ioc 0 t), r ∈ Ioc 0 t ∧ prodD γ K (f r) < ⊤ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (ae_lt_top' hrun.dmeas hrun.fin.ne),
      ae_restrict_mem measurableSet_Ioc] with r hr hm using ⟨hm,hr⟩
  have hmem (r : ℝ) (hr : r ∈ Ioc 0 t) (n : ℕ) : lo n r ∈ Icc 0 T ∧ hi n r ∈ Icc 0 T := by
    obtain ⟨c₁,c₂,c₃,c₄⟩ := hcover n r hr
    exact ⟨⟨c₄,by simp only [lo]; linarith [hstep n]⟩,⟨hr.1.le.trans c₁,c₃.trans ht⟩⟩
  have hJ (r s : ℝ) (hs : s ∈ Icc 0 T) : |∫ v, ψ' r v * f s v| ≤ C*M := by
    have hu := (hfT s hs).adm
    have h₁ := norm_integral_le_of_norm_le (f := fun v => ψ' r v * f s v) ((moment_int hu).const_mul C)
      (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hu.2.1 v)]
        have := mul_le_mul_of_nonneg_right (h.growth r v) (hu.2.1 v)
        linarith)
    rw [Real.norm_eq_abs,integral_const_mul] at h₁
    have e : (∫ v, (1+‖v‖^2) * f s v) = mass (f s) + energy (f s) := by
      have e : (fun v => (1+‖v‖^2) * f s v) = fun v => f s v + ‖v‖^2 * f s v := by ext v; ring
      rw [e,integral_add hu.2.2.1 hu.2.2.2]
      rfl
    rw [e] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left (hfT s hs).bound hB)
  have hdom (n : ℕ) : ∀ᵐ r ∂volume.restrict (Ioc 0 t), ‖W n r‖ ≤
      A * Real.sqrt (prodD γ K (f r)).toReal + C*M := by
    filter_upwards [hgood] with r ⟨hr,hD⟩
    obtain ⟨m₁,m₂⟩ := hmem r hr n
    have hrT : r ∈ Icc 0 T := Ioc_subset_Icc_self (hsub hr)
    exact (abs_add_le _ _).trans (add_le_add (hAb _ (h.mild _ m₁) _ (hfT r hrT).adm (hfT r hrT).bound hD)
      (hJ r _ m₂))
  have hbi : IntegrableOn (fun r => A * Real.sqrt (prodD γ K (f r)).toReal + C*M) (Ioc 0 t) :=
    ((root_int hdi).const_mul A).add (integrable_const _)
  have hdomQ : Dominated M H (fun _ => prodD γ K) (fun _ => pairing γ K) := fun φ hφ => by
    obtain ⟨B',hB'⟩ := Mild.of_test hφ
    obtain ⟨A',hA',h'⟩ := hw.bound B' M
    exact ⟨A',hA',fun _ w hw' hD => h' φ hB' w hw'.adm hw'.bound hD⟩
  have hmod : TimeModulus (fun _ => f) T := modulus_of_dominated (fun _ => hrun) (fun _ => hf.ev) hdomQ
  have hsl (r : ℝ) : Tendsto (fun n : ℕ => r + t/((n:ℝ)+1)) atTop (𝓝 r) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t
    have := this.const_add r
    rw [mul_zero,add_zero] at this
    refine this.congr fun n => ?_
    ring
  have hlim : ∀ᵐ r ∂volume.restrict (Ioc 0 t), Tendsto (fun n => W n r) atTop
      (𝓝 (pairing γ K (ψ r) (f r) + ∫ v, ψ' r v * f r v)) := by
    filter_upwards [hgood] with r ⟨hr,hD⟩
    have hrT : r ∈ Icc 0 T := Ioc_subset_Icc_self (hsub hr)
    have hhi : Tendsto (fun n => hi n r) atTop (𝓝 r) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsl r) (fun n => (hcover n r hr).1)
        (fun n => (hcover n r hr).2.1)
    refine Tendsto.add (hw.conv _ _ B (fun n => h.mild _ (hmem r hr n).1) (h.mild r hrT) (fun v => ?_) _
      (hfT r hrT).adm hD) ?_
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have h₁ := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t)).const_mul (C*(1+‖v‖^2))
      rw [mul_zero,mul_zero] at h₁
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h₁
      obtain ⟨c₁,c₂,c₃,c₄⟩ := hcover n r hr
      have hlr : lo n r ≤ r := by simp only [lo]; linarith
      have := h.lip v c₄ hlr hrT.2
      rw [Real.norm_eq_abs,abs_sub_comm]
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have : t*(1/((n:ℝ)+1)) = t/((n:ℝ)+1) := by ring
      rw [this]
      simp only [lo]
      linarith
    · have hwk : WeakL1 (fun n => f (hi n r)) (f r) := moving_weak (entropyLevel_limit M H)
        (u := fun _ => f) (fun _ t ht => hfT t ht) hmod
        (fun t ht => ⟨hfT t ht,fun φ _ _ => tendsto_const_nhds⟩) (fun n => (hmem r hr n).2) hrT hhi
      refine moment_weak (fun n => (hfT _ (hmem r hr n).2).adm) (hfT r hrT).adm hwk ?_
        (h.meas.comp measurable_prodMk_left) (h.growth r)
      simp only [(hcons _ (hmem r hr _).2).2.2,(hcons r hrT).2.2]
      exact tendsto_const_nhds
  have hWm (n : ℕ) : AEStronglyMeasurable (W n) (volume.restrict (Ioc 0 t)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le).mp (hW n).1).aestronglyMeasurable
  have hlm := aestronglyMeasurable_of_tendsto_ae atTop hWm hlim
  refine ⟨hbi.mono' hlm ?_,?_⟩
  · filter_upwards [hgood] with r ⟨hr,hD⟩
    have hrT : r ∈ Icc 0 T := Ioc_subset_Icc_self (hsub hr)
    exact (abs_add_le _ _).trans (add_le_add (hAb _ (h.mild _ hrT) _ (hfT r hrT).adm (hfT r hrT).bound hD)
      (hJ r _ hrT))
  · have h₁ := tendsto_integral_of_dominated_convergence _ hWm hbi hdom hlim
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) h₁
    rw [← (hW n).2,intervalIntegral.integral_of_le ht0.le]

theorem course_of_sol (hl : -4 ≤ γ) (hg : γ < 0) (hT : 0 < T) (hK : Admits K) (hf : Sol γ K f T) :
    Course γ K T (mass (f 0) + energy (f 0)) (entropy (f 0)) f :=
  ⟨run_of_sol hl hg hT hK hf le_rfl le_rfl,evolves_of_sol hf,conserves_admitted hl hg hT hK f hf⟩

/-- The same for the solutions of the admitted equations. -/
theorem Moving.weak (hl : -4 ≤ γ) (hg : γ < 0) (hw : Wide γ K) (hK : Admits K) (hf : Sol γ K f T)
    (h : Moving ψ ψ' T B C) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ T) :
    IntegrableOn (fun r => pairing γ K (ψ r) (f r) + ∫ v, ψ' r v * f r v) (Ioc 0 t) ∧
    (∫ v, ψ t v * f t v) - (∫ v, ψ 0 v * f 0 v) =
      ∫ r in Ioc 0 t, (pairing γ K (ψ r) (f r) + ∫ v, ψ' r v * f r v) :=
  h.course hw (course_of_sol hl hg (ht0.trans_le ht) hK hf) ht0 ht

end Unique

end Kinetic
end
