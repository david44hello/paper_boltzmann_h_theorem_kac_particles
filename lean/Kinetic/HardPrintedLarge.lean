module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutTail

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed

variable {γ : ℝ} {b : ℝ → ℝ}

/-- The conditions on the function of the angle in the second part. -/
def InClass (b : ℝ → ℝ) : Prop := Angular b ∧ 0 < angularMoment b 2

/-- The energy of a density together with the integral of `f |log f|`. -/
def size (f : Density) : ℝ := energy f + ∫ v, f v * |Real.log (f v)|

theorem log_part {f : Density} (hf : ProbState f) : Integrable (fun v => f v * |Real.log (f v)|) ∧
    0 ≤ (∫ v, f v * |Real.log (f v)|) ∧ entropy f ≤ ∫ v, f v * |Real.log (f v)| := by
  have h₁ : Integrable fun v => f v * |Real.log (f v)| := by
    refine hf.2.2.abs.congr (ae_of_all _ fun v => ?_)
    simp only
    rw [abs_mul,abs_of_nonneg (hf.1.2.1 v)]
  exact ⟨h₁,integral_nonneg fun v => mul_nonneg (hf.1.2.1 v) (abs_nonneg _),
    integral_mono hf.2.2 h₁ fun v => mul_le_mul_of_nonneg_left (le_abs_self _) (hf.1.2.1 v)⟩

theorem size_bounds {f : Density} (hf : ProbState f) {E : ℝ} (h : size f ≤ E) : energy f ≤ E ∧ entropy f ≤ E := by
  obtain ⟨_,h₁,h₂⟩ := log_part hf
  have h₃ := Weak.energy_nn hf.1
  unfold size at h
  exact ⟨by linarith,by linarith⟩

/-- Lemma 13.4, large values of a density. The numbers `K` and `c` depend only on `E` and on the kernel. -/
def LargeValues : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → ∀ b, InClass b → ∀ E : ℝ, ∃ K ≥ (1:ℝ), ∃ c > (0:ℝ), ∀ f, ProbState f → size f ≤ E →
    ENNReal.ofReal c * (∫⁻ v in {v | K < f v}, ENNReal.ofReal (f v * Real.log (f v))) ≤ productionB (power γ b) f

theorem large_values : LargeValues := by
  intro γ hγ b hb E
  obtain ⟨K,hK,C,hC,h⟩ := NoCut.large_values_all hγ hb.1 hb.2 (1+E) E
  refine ⟨K,hK,C⁻¹,inv_pos.mpr hC,fun f hf hE => ?_⟩
  obtain ⟨h₁,h₂⟩ := size_bounds hf hE
  have h₃ := h f hf.1 hf.2.1 (by rw [hf.2.1]; linarith) hf.2.2 h₂
  calc _ ≤ ENNReal.ofReal C⁻¹ * (ENNReal.ofReal C * productionB (power γ b) f) := mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = _ := by rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hC.ne',ENNReal.ofReal_one,one_mul]

/-- Lemma 13.6, small entropy production. -/
def SmallProduction : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → ∀ b, InClass b → ∀ g : ℕ → Density, (∀ n, ProbState (g n)) →
    (∃ C : ℝ, ∀ n, (∫ v, g n v * (1 + ‖v‖^2 + |Real.log (g n v)|)) ≤ C) →
    Tendsto (fun n => productionB (power γ b) (g n)) atTop (𝓝 0) →
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ M, IsMaxwellian M ∧ Tendsto (fun n => ∫ v, |g (p n) v - M v|) atTop (𝓝 0)

theorem whole_size {f : Density} (hf : ProbState f) : (∫ v, f v * (1 + ‖v‖^2 + |Real.log (f v)|)) = 1 + size f := by
  have i₁ := hf.1.2.2.1
  have i₂ := hf.1.2.2.2
  have i₃ := (log_part hf).1
  have i₄ : Integrable fun v => f v + ‖v‖^2 * f v := i₁.add i₂
  have e (v : Vel) : f v * (1 + ‖v‖^2 + |Real.log (f v)|) = f v + ‖v‖^2 * f v + f v * |Real.log (f v)| := by ring
  simp_rw [e]
  rw [integral_add i₄ i₃,integral_add i₁ i₂,show (∫ v, f v) = 1 from hf.2.1]
  unfold size energy
  ring

theorem small_production : SmallProduction := by
  rintro γ hγ b hb g hg ⟨C,hC⟩ hD
  have hs (n) : size (g n) ≤ C-1 := by have := hC n; rw [whole_size (hg n)] at this; linarith
  obtain ⟨p,hp,h,_,_,hM,hl⟩ := Kac.Free.settle_compact (Weak.entropyLevel_limit C (C-1)) hγ hb.1 hb.2 (fun n =>
    Weak.tame_of_entropy (hg n).1 (by rw [(hg n).2.1]; linarith [(size_bounds (hg n) (hs n)).1]) (hg n).2.2 (size_bounds (hg n) (hs n)).2)
    (fun n => (hg n).2.1) hD
  exact ⟨p,hp,h,hM,hl⟩

end Kinetic.Printed
end
