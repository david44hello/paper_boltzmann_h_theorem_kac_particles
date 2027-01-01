module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Companion

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Radial

abbrev smoothOrder : WithTop ℕ∞ := ↑(⊤ : ℕ∞)

def testTime (T : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ContDiff ℝ smoothOrder ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ Ioo 0 T

def scalarEquation (T : ℝ) (q R : ℝ → ℝ) : Prop :=
  ∀ ρ, testTime T ρ → (∫ u in Icc 0 T, q u * deriv ρ u + R u * ρ u) = 0

def ramp (a δ u : ℝ) := Real.smoothTransition ((u-a)/δ)

def timeCut (s t δ u : ℝ) := ramp (s+δ) δ u - ramp (t-2*δ) δ u

private theorem ramp_contDiff (a δ : ℝ) : ContDiff ℝ 1 (ramp a δ) := by
  have h0 : ContDiff ℝ 1 Real.smoothTransition := by
    exact Real.smoothTransition.contDiff (n := 1)
  have hl : ContDiff ℝ 1 (fun u : ℝ => (u - a) / δ) := by
    exact (contDiff_id.sub contDiff_const).div_const δ
  exact h0.comp hl

private theorem ramp_monotone {a δ : ℝ} (hd : 0 < δ) : Monotone (ramp a δ) := by
  intro x y hxy
  have h : (x - a) / δ ≤ (y - a) / δ :=
    div_le_div_of_nonneg_right (by linarith) hd.le
  exact Real.smoothTransition.monotone h

theorem ramp_eq_zero {a δ u : ℝ} (hd : 0 < δ) (hu : u ≤ a) :
    ramp a δ u = 0 := by
  have h : (u - a) / δ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  exact Real.smoothTransition.zero_of_nonpos h

theorem ramp_eq_one {a δ u : ℝ} (hd : 0 < δ) (hu : a + δ ≤ u) :
    ramp a δ u = 1 := by
  have h : 1 ≤ (u - a) / δ := (one_le_div hd).2 (by linarith)
  exact Real.smoothTransition.one_of_one_le h

private theorem ramp_deriv_eq_zero {a δ u : ℝ} (hd : 0 < δ)
    (hu : u ∉ Icc a (a + δ)) : deriv (ramp a δ) u = 0 := by
  by_cases h : u < a
  · have he : ramp a δ =ᶠ[𝓝 u] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds h] with v hv
      have hv' : v < a := hv
      exact ramp_eq_zero hd hv'.le
    rw [he.deriv_eq]
    simp
  · have h2 : a + δ < u := by
      by_contra h3
      exact hu ⟨not_lt.1 h, not_lt.1 h3⟩
    have he : ramp a δ =ᶠ[𝓝 u] (fun _ : ℝ => (1 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds h2] with v hv
      have hv' : a + δ < v := hv
      exact ramp_eq_one hd hv'.le
    rw [he.deriv_eq]
    simp

theorem ramp_derivative {a δ T : ℝ} (ha : 0 ≤ a) (hd : 0 < δ) (ht : a+δ ≤ T) :
    Continuous (deriv (ramp a δ)) ∧
    (∀ u, 0 ≤ deriv (ramp a δ) u) ∧
    (∀ u, u ∉ Icc a (a+δ) → deriv (ramp a δ) u = 0) ∧
    (∫ u in Icc 0 T, deriv (ramp a δ) u) = 1 := by
  have hC := contDiff_one_iff_deriv.1 (ramp_contDiff a δ)
  have hT : (0 : ℝ) ≤ T := by linarith
  refine ⟨hC.2, fun u => (ramp_monotone hd).deriv_nonneg,
    fun u hu => ramp_deriv_eq_zero hd hu, ?_⟩
  have hI : (∫ u in (0 : ℝ)..T, deriv (ramp a δ) u) = ramp a δ T - ramp a δ 0 :=
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hC.1 x)
      (hC.2.intervalIntegrable 0 T)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT, hI,
    ramp_eq_one hd ht, ramp_eq_zero hd ha, sub_zero]

theorem ramp_average (q : ℝ → ℝ) {a T : ℝ} (ha : a ∈ Icc 0 T)
    (hq : ContinuousOn q (Icc 0 T)) (f : ℝ → ℝ → ℝ)
    (h : ∀ᶠ δ in 𝓝[>] (0:ℝ), Continuous (f δ) ∧ (∀ u, 0 ≤ f δ u) ∧
      (∀ u, 2*δ < |u-a| → f δ u = 0) ∧ (∫ u in Icc 0 T, f δ u) = 1) :
    Tendsto (fun δ => ∫ u in Icc 0 T, q u * f δ u) (𝓝[>] 0) (𝓝 (q a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d, hd, hc⟩ := Metric.continuousWithinAt_iff.mp (hq a ha) (ε/2) (half_pos hε)
  filter_upwards [h, Ioo_mem_nhdsGT (half_pos hd)] with δ hf hδ
  obtain ⟨hcont,hp,hz,hi⟩ := hf
  have ha' : IntegrableOn (fun u => q u * f δ u) (Icc 0 T) :=
    (hq.mul hcont.continuousOn).integrableOn_Icc
  have hi' : IntegrableOn (f δ) (Icc 0 T) := hcont.continuousOn.integrableOn_Icc
  have he : q a = ∫ u in Icc 0 T, q a * f δ u := by
    rw [integral_const_mul, hi, mul_one]
  rw [Real.dist_eq, he, ← integral_sub ha' (hi'.const_mul _), ← Real.norm_eq_abs]
  apply lt_of_le_of_lt (norm_integral_le_integral_norm _) _
  calc
    _ ≤ ∫ u in Icc 0 T, ε/2 * f δ u := by
      refine integral_mono_ae (ha'.sub (hi'.const_mul _)).norm (hi'.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      change ‖q u * f δ u - q a * f δ u‖ ≤ ε/2 * f δ u
      by_cases hnear : 2*δ < |u-a|
      · simp [hz u hnear]
      have hdist : dist u a < d := by rw [Real.dist_eq]; linarith [hδ.2]
      have hq' := hc hu hdist
      rw [Real.dist_eq] at hq'
      rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp _)]
      exact mul_le_mul_of_nonneg_right hq'.le (hp _)
    _ < ε := by rw [integral_const_mul, hi, mul_one]; linarith

theorem ramp_smooth (a δ : ℝ) : ContDiff ℝ smoothOrder (ramp a δ) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_id.sub contDiff_const).div_const δ)

theorem time_cut_test {s t T δ : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) (hd : 0 < δ)
    (hδ : δ < (t-s)/4) :
    testTime T (timeCut s t δ) ∧ ∀ u, deriv (timeCut s t δ) u =
      deriv (ramp (s+δ) δ) u - deriv (ramp (t-2*δ) δ) u := by
  have h : tsupport (timeCut s t δ) ⊆ Icc (s+δ) (t-δ) := by
    apply closure_minimal _ isClosed_Icc
    intro u hu
    change timeCut s t δ u ≠ 0 at hu
    constructor
    · by_contra! h
      exact hu (by rw [timeCut, ramp_eq_zero hd h.le, ramp_eq_zero hd (by linarith), sub_zero])
    · by_contra! h
      exact hu (by rw [timeCut, ramp_eq_one hd (by linarith), ramp_eq_one hd (by linarith), sub_self])
  have hsm : ContDiff ℝ smoothOrder (timeCut s t δ) :=
    (ramp_smooth (s+δ) δ).sub (ramp_smooth (t-2*δ) δ)
  refine ⟨⟨hsm, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h, ?_⟩, ?_⟩
  · intro u hu
    obtain ⟨ha,hb⟩ := h hu
    exact ⟨by linarith, by linarith⟩
  · intro u
    exact ((ramp_smooth _ _).differentiable (by simp [smoothOrder]) u).hasDerivAt.sub
      ((ramp_smooth _ _).differentiable (by simp [smoothOrder]) u).hasDerivAt |>.deriv

theorem time_cut_limit (R : ℝ → ℝ) {s t T : ℝ} (hs : 0 ≤ s) (h : s ≤ t)
    (ht : t ≤ T) (hr : IntegrableOn R (Icc 0 T)) :
    Tendsto (fun δ => ∫ u in Icc 0 T, R u * timeCut s t δ u) (𝓝[>] 0)
      (𝓝 (∫ u in Icc s t, R u)) := by
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs ht
  have heq : (∫ u in Icc s t, R u) = ∫ u in Icc 0 T, (Ioo s t).indicator R u := by
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Icc_self.trans hsub),
      Measure.restrict_congr_set Ioo_ae_eq_Icc]
  rw [heq]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => |R u|) ?_ ?_ hr.abs ?_
  · refine Eventually.of_forall fun δ => ?_
    have hc : Continuous (timeCut s t δ) :=
      (ramp_smooth (s+δ) δ).continuous.sub (ramp_smooth (t-2*δ) δ).continuous
    exact hr.aestronglyMeasurable.mul hc.aestronglyMeasurable
  · refine Eventually.of_forall fun δ => ae_of_all _ fun u => ?_
    simp only [norm_mul, Real.norm_eq_abs]
    apply mul_le_of_le_one_right (abs_nonneg _)
    have hcut (a : ℝ) : ramp a δ u ∈ Icc (0:ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    rw [timeCut,abs_le]
    constructor <;> linarith [(hcut (s+δ)).1, (hcut (s+δ)).2,
      (hcut (t-2*δ)).1, (hcut (t-2*δ)).2]
  · have hne : ∀ᵐ u ∂volume.restrict (Icc (0:ℝ) T), u ≠ s ∧ u ≠ t := by
      apply ae_restrict_of_ae
      exact (show ∀ᵐ u : ℝ, u ≠ s by simp [ae_iff]).and (by simp [ae_iff])
    filter_upwards [hne] with u hu
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne hu.1 with h₁|h₁
    · filter_upwards [Ioo_mem_nhdsGT (show 0 < (t-u)/2 by linarith)] with δ hδ
      rw [indicator_of_notMem (show u ∉ Ioo s t from fun h => h.1.not_ge h₁.le),
        timeCut, ramp_eq_zero hδ.1 (by linarith [hδ.1]),
        ramp_eq_zero hδ.1 (by linarith [hδ.2]), sub_zero, mul_zero]
    rcases lt_or_gt_of_ne hu.2 with h₂|h₂
    · filter_upwards [Ioo_mem_nhdsGT (show 0 < (u-s)/2 by linarith),
        Ioo_mem_nhdsGT (show 0 < (t-u)/2 by linarith)] with δ hδ hδ'
      rw [indicator_of_mem (show u ∈ Ioo s t from ⟨h₁,h₂⟩),
        timeCut, ramp_eq_one hδ.1 (by linarith [hδ.2]),
        ramp_eq_zero hδ.1 (by linarith [hδ'.2]), sub_zero, mul_one]
    · filter_upwards [Ioo_mem_nhdsGT (show 0 < (u-s)/2 by linarith)] with δ hδ
      rw [indicator_of_notMem (show u ∉ Ioo s t from fun h => h.2.not_ge h₂.le),
        timeCut, ramp_eq_one hδ.1 (by linarith [hδ.2]),
        ramp_eq_one hδ.1 (by linarith [hδ.1]), sub_self, mul_zero]

private theorem average_deriv (q : ℝ → ℝ) {a T : ℝ} (ha : a ∈ Icc 0 T)
    (hq : ContinuousOn q (Icc 0 T)) (x : ℝ → ℝ)
    (h : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 ≤ x δ ∧ x δ+δ ≤ T ∧ a-2*δ ≤ x δ ∧ x δ+δ ≤ a+2*δ) :
    Tendsto (fun δ => ∫ u in Icc 0 T, q u * deriv (ramp (x δ) δ) u)
      (𝓝[>] 0) (𝓝 (q a)) := by
  apply ramp_average q ha hq (fun δ => deriv (ramp (x δ) δ))
  filter_upwards [h, self_mem_nhdsWithin] with δ hd hδ
  obtain ⟨hc,hp,hz,hi⟩ := ramp_derivative hd.1 hδ hd.2.1
  refine ⟨hc,hp,?_,hi⟩
  intro u hu
  apply hz u
  intro hmem
  exact (not_le.mpr hu) (abs_le.mpr ⟨by linarith [hmem.1,hd.2.2.1],
    by linarith [hmem.2,hd.2.2.2]⟩)

theorem scalar_balance {T s t : ℝ} {q R : ℝ → ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) (hq : ContinuousOn q (Icc 0 T)) (hr : IntegrableOn R (Icc 0 T))
    (he : scalarEquation T q R) :
    q t - q s = ∫ u in Icc s t, R u := by
  rcases hst.eq_or_lt with heq|hlt
  · subst t
    simp
  have hsm : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < (t-s)/4 :=
    Ioo_mem_nhdsGT (by linarith : 0 < (t-s)/4)
  have hl := average_deriv q (show s ∈ Icc 0 T from ⟨hs,hst.trans ht⟩) hq
    (fun δ => s+δ) (by filter_upwards [hsm] with δ h; exact ⟨by linarith [h.1], by linarith [h.2], by linarith [h.1], by linarith [h.1]⟩)
  have hu := average_deriv q (show t ∈ Icc 0 T from ⟨hs.trans hst,ht⟩) hq
    (fun δ => t-2*δ) (by filter_upwards [hsm] with δ h; exact ⟨by linarith [h.1], by linarith [h.2], by linarith [h.1], by linarith [h.1]⟩)
  have heq : ∀ᶠ δ in 𝓝[>] (0:ℝ),
      (∫ u in Icc 0 T, q u * deriv (ramp (t-2*δ) δ) u) -
      (∫ u in Icc 0 T, q u * deriv (ramp (s+δ) δ) u) =
      ∫ u in Icc 0 T, R u * timeCut s t δ u := by
    filter_upwards [hsm] with δ hδ
    obtain ⟨hpos,hds⟩ := hδ
    obtain ⟨hρ, hd⟩ := time_cut_test hs ht hpos hds
    have h := he _ hρ
    have hi (a : ℝ) (ha : 0 ≤ a) (ha' : a+δ ≤ T) :
        IntegrableOn (fun u => q u * deriv (ramp a δ) u) (Icc 0 T) :=
      (hq.mul (ramp_derivative ha hpos ha').1.continuousOn).integrableOn_Icc
    have hi₁ := hi (s+δ) (by linarith) (by linarith)
    have hi₂ := hi (t-2*δ) (by linarith) (by linarith)
    have hi₃ : IntegrableOn (fun u => R u * timeCut s t δ u) (Icc 0 T) :=
      hr.mul_continuousOn hρ.1.continuous.continuousOn isCompact_Icc
    simp_rw [hd, mul_sub] at h
    have hi₁₂ : IntegrableOn (fun u => q u * deriv (ramp (s+δ) δ) u -
        q u * deriv (ramp (t-2*δ) δ) u) (Icc 0 T) := hi₁.sub hi₂
    rw [integral_add hi₁₂ hi₃, integral_sub hi₁ hi₂] at h
    linarith only [h]
  exact tendsto_nhds_unique ((hu.sub hl).congr' heq) (time_cut_limit R hs hst ht hr)

end Radial

end Kinetic
end
