module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GrazeSphere

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Graze

theorem moment_split {b : ℝ → ℝ} (hb : Measurable b) (h0 : ∀ θ, 0 ≤ b θ) (η : ℝ) :
    angularMoment b 2 = angularMoment ((Ioi η).indicator b) 2 + angularMoment ((Iic η).indicator b) 2 := by
  unfold angularMoment
  have hm (s : Set ℝ) (hs : MeasurableSet s) : Measurable fun θ : ℝ =>
      ENNReal.ofReal (s.indicator b θ * θ ^ (2:ℝ) * Real.sin θ / 2) :=
    ((((hb.indicator hs).mul (by fun_prop)).mul Real.measurable_sin).div_const 2).ennreal_ofReal
  rw [← lintegral_add_left (hm _ measurableSet_Ioi)]
  refine lintegral_congr fun θ => ?_
  by_cases h : θ ∈ Ioi η
  · have h' : θ ∉ Iic η := not_le.mpr h
    simp [indicator_of_mem h,indicator_of_notMem h']
  · have h' : θ ∈ Iic η := not_lt.mp h
    simp [indicator_of_notMem h,indicator_of_mem h']

theorem small_angles {b : ℝ → ℝ} (hb : Measurable b) (hfin : angularMoment b 2 < ⊤) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) : ∃ η > (0:ℝ), angularMoment ((Iic η).indicator b) 2 < ε := by
  let g (θ : ℝ) := ENNReal.ofReal (b θ * θ ^ (2:ℝ) * Real.sin θ / 2)
  obtain ⟨δ,hδ,h⟩ := exists_pos_setLIntegral_lt_of_measure_lt (μ := volume.restrict (Ioo (0:ℝ) Real.pi))
    (f := g) hfin.ne hε
  obtain ⟨r,hr,hrδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hδ
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  refine ⟨r,hr',?_⟩
  have hv : volume.restrict (Ioo (0:ℝ) Real.pi) (Iic (r:ℝ)) < δ := by
    rw [Measure.restrict_apply measurableSet_Iic]
    have hsub : Iic (r:ℝ) ∩ Ioo (0:ℝ) Real.pi ⊆ Ioc (0:ℝ) r := fun θ hθ => ⟨hθ.2.1,hθ.1⟩
    refine (measure_mono hsub).trans_lt ?_
    rw [Real.volume_Ioc,sub_zero,ENNReal.ofReal_coe_nnreal]
    exact hrδ
  refine lt_of_eq_of_lt ?_ (h _ hv)
  rw [← lintegral_indicator measurableSet_Iic]
  refine lintegral_congr fun θ => ?_
  by_cases hh : θ ∈ Iic (r:ℝ)
  · simp only [indicator_of_mem hh,g]
  · simp [indicator_of_notMem hh]

/-- The smallest angles can be cut away from a grazing sequence. -/
theorem cut_angles {b : ℕ → ℝ → ℝ} (h : grazes b) (h17 : ∀ n, angularMoment (b n) 2 ≤ 17) :
    ∃ η : ℕ → ℝ, (∀ n, 0 < η n) ∧ Grazing (fun n => (Ioi (η n)).indicator (b n)) ∧
      ∀ n, angularMoment ((Iic (η n)).indicator (b n)) 2 ≤ ((n:ℝ≥0∞)+1)⁻¹ := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  have hex (n : ℕ) := small_angles (h₁ n).1 ((h17 n).trans_lt (by norm_num))
    (ε := ((n:ℝ≥0∞)+1)⁻¹) (by simp)
  choose η hη hs using hex
  have hle (n) (θ) : (Ioi (η n)).indicator (b n) θ ≤ b n θ := indicator_le_self' (fun θ _ => (h₁ n).2 θ) θ
  have h0 (n) (θ) : 0 ≤ (Ioi (η n)).indicator (b n) θ := indicator_nonneg (fun θ _ => (h₁ n).2 θ) θ
  have hsplit (n) := moment_split (h₁ n).1 (h₁ n).2 (η n)
  have hle' (n) : angularMoment ((Ioi (η n)).indicator (b n)) 2 ≤ angularMoment (b n) 2 := by
    rw [hsplit]
    exact le_self_add
  refine ⟨η,hη,⟨fun n => (h₁ n).1.indicator measurableSet_Ioi,h0,fun n => ?_,
    fun n => (hle' n).trans (h17 n),?_,fun θ₀ hθ => ?_⟩,fun n => (hs n).le⟩
  · have hc : ∀ θ ∈ Ioo (0:ℝ) Real.pi, ENNReal.ofReal ((Ioi (η n)).indicator (b n) θ * Real.sin θ / 2) ≤
        ENNReal.ofReal ((η n ^ 2)⁻¹) *
          ENNReal.ofReal ((Ioi (η n)).indicator (b n) θ * θ ^ (2:ℝ) * Real.sin θ / 2) := by
      intro θ hθ
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsin : 0 ≤ Real.sin θ := (Real.sin_pos_of_mem_Ioo hθ).le
      by_cases hh : θ ∈ Ioi (η n)
      · have hb := (h₁ n).2 θ
        rw [indicator_of_mem hh,Real.rpow_two]
        have hp : 0 < η n ^ 2 := by have := hη n; positivity
        have : η n ^ 2 ≤ θ^2 := pow_le_pow_left₀ (hη n).le (le_of_lt hh) 2
        rw [inv_mul_eq_div,le_div_iff₀ hp]
        have hbs : 0 ≤ b n θ * Real.sin θ / 2 := by positivity
        calc b n θ * Real.sin θ / 2 * η n ^ 2 ≤ b n θ * Real.sin θ / 2 * θ^2 :=
              mul_le_mul_of_nonneg_left this hbs
          _ = _ := by ring
      · simp [indicator_of_notMem hh]
    refine (setLIntegral_mono' measurableSet_Ioo hc).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (((hle' n).trans (h17 n)).trans_lt (by norm_num))
  · have hz : Tendsto (fun n : ℕ => ((n:ℝ≥0∞)+1)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_add_atTop_iff_nat 1).mpr ENNReal.tendsto_inv_nat_nhds_zero
      simpa using this
    have hl := ENNReal.Tendsto.sub h₂ hz (Or.inl (by norm_num))
    rw [tsub_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl h₂ (fun n => ?_) hle'
    rw [tsub_le_iff_right]
    simp only
    conv_lhs => rw [hsplit n]
    gcongr
    exact (hs n).le
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h₃ θ₀ hθ)
      (fun _ => zero_le) (fun n => ?_)
    refine setLIntegral_mono' measurableSet_Ioo fun θ hh => ENNReal.ofReal_le_ofReal ?_
    have hsin : 0 ≤ Real.sin θ := (Real.sin_pos_of_mem_Ioo ⟨hθ.trans hh.1,hh.2⟩).le
    have := hle n θ
    gcongr

end Graze

end Kinetic
end
