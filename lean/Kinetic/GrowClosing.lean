module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GrowResult

@[expose] public section
noncomputable section
open MeasureTheory Filter Set InformationTheory
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Grow

open Unique Weak Graze Tail

/-- A bounded moment in the form of the statement. -/
theorem load_of_moment {u : Density} {n : ℕ} {R : ℝ} (hm : Measurable u) (h0 : ∀ v, 0 ≤ u v)
    (h : (∫⁻ v, ENNReal.ofReal (u v * (1+‖v‖)^(n:ℝ))) ≤ ENNReal.ofReal R) : Load |R| n u := by
  have e (v : Vel) : u v * (1+‖v‖)^(n:ℝ) = lift v^n*u v := by rw [Real.rpow_natCast,mul_comm]; rfl
  simp only [e] at h
  have hn (v : Vel) : 0 ≤ lift v^n*u v := mul_nonneg (pow_nonneg (lift_pos v).le _) (h0 v)
  have hmm : Measurable fun v => lift v^n*u v := (lift_meas.pow_const n).mul hm
  have hi : Integrable fun v => lift v^n*u v := ⟨hmm.aestronglyMeasurable,by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)]
    exact h.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hm,h0,hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hmm.aestronglyMeasurable]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans ?_
  rw [ENNReal.toReal_ofReal']
  exact max_le (le_abs_self R) (abs_nonneg R)

theorem power_ceil {κ : ℝ} (R : ℝ) (v : Vel) : R*(1+‖v‖)^κ ≤ |R| * lift v^(⌈κ⌉₊+1) := by
  have hb : 1 ≤ 1+‖v‖ := by linarith [norm_nonneg v]
  have h₁ : (1+‖v‖)^κ ≤ lift v^(⌈κ⌉₊+1) := by
    unfold lift
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hb ?_
    push_cast
    linarith [Nat.le_ceil κ]
  have h₂ : 0 ≤ (1+‖v‖)^κ := Real.rpow_nonneg (by positivity) _
  exact (mul_le_mul_of_nonneg_right (le_abs_self R) h₂).trans (mul_le_mul_of_nonneg_left h₁ (abs_nonneg R))

end Grow

open Unique Grow in
/-- Theorem 7.2. -/
theorem growing_result : thmUniqueB := by
  intro γ hl hg0 κ₀ _
  let κ := ⌈κ₀⌉₊+1
  refine ⟨((18*(2*κ+2) : ℕ) : ℝ),Nat.cast_nonneg _,fun K M R => ?_⟩
  by_cases hKM : Plain K ∧ Based K M
  swap
  · refine ⟨0,le_rfl,fun T _ f g _ _ _ h => absurd ?_ hKM⟩
    obtain ⟨ρ,p,A,_,_,_,h⟩ := h
    cases K with
    | boltzmann b => exact ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2.1⟩
    | landau => exact ⟨trivial,trivial⟩
  obtain ⟨hK,hM⟩ := hKM
  obtain ⟨C₁,hC₁,h⟩ := grow_growth (κ := κ) hl hg0 (by simp only [κ]; omega) hK hM |R| |R| (abs_nonneg R)
  refine ⟨C₁,hC₁,fun T hT f g hf hineq hmom hs => ?_⟩
  obtain ⟨ρ,p,A,hstr,hb,hd,hshape⟩ := hs
  have hadm := (sol_energy hf).2.2.1
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hload (t : ℝ) (ht : t ∈ Icc 0 T) : Load |R| (18*(2*κ+2)) (f t) :=
    load_of_moment (hadm t ht).1 (hadm t ht).2.1 (hmom t ht)
  have hprof : ∀ t ∈ Icc 0 T, Measurable (g t) ∧ ∀ v, 0 < g t v := by
    cases K with
    | boltzmann b => exact hshape.2.2.2.2.1.1
    | landau => exact hshape.1.1
  have hF (t : ℝ) (ht : t ∈ Icc 0 T) : Grow.Frame K M |R| |R| κ (ρ t) (p t) (A t) (g t) := by
    refine ⟨⟨hstr.1.comp measurable_prodMk_left,hstr.2.2.2.2.1 t ht,abs_nonneg R,(hb t ht).mono fun v hv => hv.trans (power_ceil R v)⟩,?_⟩
    cases K with
    | boltzmann b =>
      obtain ⟨_,_,_,_,h₁,h₂⟩ := hshape
      exact ⟨h₁.2 t ht,fun v => (h₂ t ht v).trans (le_abs_self R)⟩
    | landau =>
      obtain ⟨h₁,h₂,h₃⟩ := hshape
      refine ⟨fun v => by rw [h₁.2 t ht v,one_mul],fun v => (h₃ t ht v).trans (le_abs_self R),?_⟩
      exact load_of_moment (hprof t ht).1 (fun v => ((hprof t ht).2 v).le) (h₂ t ht)
  obtain ⟨h₁,h₂,h₃⟩ := h T hT f g hf hineq hload ρ p A hstr hF
    (fun v => (hd v).mono fun t ht => ht.trans (power_ceil R v))
  have hrel (t : ℝ) (ht : t ∈ Icc 0 T) := rel_gap (hadm t ht) (hprof t ht).2 (h₁ t ht)
  have hr (t : ℝ) (ht : t ∈ Icc 0 T) : (rel (f t) (g t)).toReal = Unique.gap (f t) (g t) := by
    rw [hrel t ht,ENNReal.toReal_ofReal (gap_nn (hprof t ht).2 (hadm t ht).2.1)]
  refine (comparison_from_integral hT hC₁ hf hprof (fun t ht => by rw [hrel t ht]; exact ENNReal.ofReal_lt_top) ?_ ?_).1
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact h₂.congr_fun (fun t ht => (hr t (Ioc_subset_Icc_self ht)).symm) measurableSet_Ioc
  · intro t ht
    rw [hr t ht,hr 0 h0,intervalIntegral.integral_of_le ht.1]
    have : (∫ s in Ioc 0 t, (rel (f s) (g s)).toReal) = ∫ s in Ioc 0 t, Unique.gap (f s) (g s) :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs => hr s ⟨hs.1.le,hs.2.trans ht.2⟩
    rw [this]
    exact h₃ t ht

end Kinetic
end
