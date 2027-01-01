module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutWarm
public import Kinetic.KacHardIdentity
public import Kinetic.KacFreeMomentum

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Weak
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut

/-! The conservative solutions for kernels with a cut-off solve the weak equation too. -/

variable {γ : ℝ} {b : ℝ → ℝ} {f₀ : Density} {f : Path}

theorem weak_of_conservative (hh : Kinetic.Hard γ b) (h0 : ProbState f₀) (hf : conservative (power γ b) f₀ f) :
    conservativeWeak (power γ b) f₀ f := by
  obtain ⟨A,hA⟩ := Kac.Free.ample_of_hard hh
  have hen := Kac.Free.energy_fixed hA h0 hf
  have hmo := Kac.Free.momentum_fixed hA h0 hf
  obtain ⟨hd,hfm,hst,-⟩ := id hf
  let M := 1 + energy f₀
  have hs (t : ℝ) (ht : t ≥ 0) : Admissible (f t) ∧ mass (f t) + energy (f t) ≤ M := by
    obtain ⟨a₁,a₂,a₃,-⟩ := hst t ht
    exact ⟨a₁,by rw [a₂]; linarith⟩
  refine ⟨hd,hfm,fun t ht => ⟨(hst t ht).1,(hst t ht).2.1,hmo t ht,hen t ht⟩,fun φ hφ hφb t ht => ?_,fun T _ s t hs0 hst' _ φ hφ => ?_⟩
  · obtain ⟨C,hC⟩ := hφb
    have h₁ := (hst t ht).2.2.2.2
    rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
    have h₂ := h₁.const_mul C
    rw [mul_zero] at h₂
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h₂
    filter_upwards [self_mem_nhdsWithin] with r hr
    have i₁ := (hst r hr).1.2.2.1
    have i₂ := (hst t ht).1.2.2.1
    rw [← integral_sub (bounded_int i₁ hφ.measurable hC) (bounded_int i₂ hφ.measurable hC),← integral_const_mul]
    refine norm_integral_le_of_norm_le ((i₁.sub i₂).abs.const_mul C) (ae_of_all _ fun v => ?_)
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_right (hC v) (abs_nonneg _)
  · obtain ⟨C,hC⟩ := Weak.test_bound hφ
    have hφm : Measurable φ := hφ.1.continuous.measurable
    let := collision_sigma_finite
    obtain ⟨m₁,m₂,m₃⟩ := joint_inputs (γ := γ) hh.2.2.1.1 hfm
    have hm : Measurable fun p : ℝ × Collision => naturalFlux (power γ b) f p.1 p.2 * jump φ p.2 :=
      (m₁.mul (m₂.sub m₃)).mul ((jump_measurable hφm).comp measurable_snd)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    have e (τ : ℝ) (z : Collision) : naturalFlux (power γ b) f τ z * jump φ z =
        Kac.Hard.forth γ b (f τ) z * jump φ z - Kac.Hard.back γ b (f τ) z * jump φ z := by
      simp only [naturalFlux,Kac.Hard.forth,Kac.Hard.back]
      ring
    have hi : Integrable (fun p : ℝ × Collision => naturalFlux (power γ b) f p.1 p.2 * jump φ p.2)
        ((volume.restrict (Ioc s t)).prod collisionLaw) := by
      refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        obtain ⟨h₁,h₂,-⟩ := Kac.Free.pairing_half hA (hs τ (hs0.trans hτ.1.le)).1 hφm hC
        exact (h₁.sub h₂).congr (ae_of_all _ fun z => (e τ z).symm)
      · refine Integrable.of_bound hm.aestronglyMeasurable.norm.integral_prod_right' (4*C*(6*A*M^2 + 6*A*M^2)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        obtain ⟨a₁,a₂⟩ := hs τ (hs0.trans hτ.1.le)
        have i₁ := Kac.Free.forth_int hA a₁
        have i₂ := Kac.Free.back_int hA a₁
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ((i₁.add i₂).const_mul (4*C)) (ae_of_all _ fun z => ?_)).trans ?_
        · have h₁ := Kac.Hard.forth_nn (γ := γ) (b := b) a₁ z
          have h₂ := Kac.Hard.back_nn (γ := γ) (b := b) a₁ z
          have h₃ := Kac.jump_bound hC z
          simp only [e,Real.norm_eq_abs,Pi.add_apply]
          rw [← sub_mul,abs_mul]
          have h₄ : |Kac.Hard.forth γ b (f τ) z - Kac.Hard.back γ b (f τ) z| ≤ Kac.Hard.forth γ b (f τ) z + Kac.Hard.back γ b (f τ) z :=
            abs_le.mpr ⟨by linarith,by linarith⟩
          calc _ ≤ (Kac.Hard.forth γ b (f τ) z + Kac.Hard.back γ b (f τ) z) * (4*C) := mul_le_mul h₄ h₃ (abs_nonneg _) (by linarith)
            _ = _ := by ring
        · rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := integral_add i₁ i₂
          simp only [Pi.add_apply]
          rw [this]
          exact add_le_add (Kac.Free.forth_total hA a₁ a₂) (Kac.Free.back_total hA a₁ a₂)
    refine ⟨hi,?_⟩
    have h₁ := Kac.Hard.tested_path hA hf hs hφm hC hs0 hst'.le
    have i₁ := (hs t (hs0.trans hst'.le)).1.2.2.1
    have i₂ := (hs s hs0).1.2.2.1
    rw [← integral_sub (bounded_int i₁ hφm hC) (bounded_int i₂ hφm hC)] at h₁
    simp only [mul_sub]
    rw [h₁,← integral_div]
    rfl

/-- No energy escapes to infinity, for the conservative solutions with a cut-off. -/
theorem kept_tails (hh : Kinetic.Hard 0 b) (h0 : ProbState f₀) (hf : conservative (power 0 b) f₀ f) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ t ≥ 0, ∀ n : ℕ, (∫⁻ v in {v : Vel | (n:ℝ) ≤ ‖v‖}, ENNReal.ofReal (‖v‖^2 * f t v)) ≤ ENNReal.ofReal (η n) :=
  weak_tails (Kac.Hard.steep_of_hard hh) (weak_of_conservative hh h0 hf)

end Kinetic.NoCut
end
