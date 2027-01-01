module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem mix_layers {s : ℝ → ℝ} (hs : Measurable s) (h1 : ∀ r, s r ∈ Icc 0 1)
    {b : ℝ → ℝ} (hb : Measurable b)
    (hel : ∀ᵐ p ∂volume.restrict (Ioo (0:ℝ) 1), ENNReal.ofReal (b p) =
      ∫⁻ r in Ioi (0:ℝ), if p < s r then (1:ℝ≥0∞) else 0)
    (hlayer : ∀ t ∈ Icc (0:ℝ) 1, ∀ g : ℝ → ℝ≥0∞, Measurable g →
      (∫⁻ p in Ioo (0:ℝ) t, g p) = ∫⁻ q in Ioo (0:ℝ) t,
        ENNReal.ofReal (2/Real.pi * Real.sqrt (q/(t-q))) *
          ((∫⁻ u in Ioo (-1:ℝ) 1, g (q*(1-u^2))) / 2)) :
    ∃ μ : Measure ℝ, SFinite μ ∧ (∀ᵐ q ∂μ, q ∈ Ioo (0:ℝ) 1) ∧
      ∀ g : ℝ → ℝ≥0∞, Measurable g →
        (∫⁻ p in Ioo (0:ℝ) 1, ENNReal.ofReal (b p) * g p) =
        ∫⁻ q, ((∫⁻ u in Ioo (-1:ℝ) 1, g (q*(1-u^2))) / 2) ∂μ := by
  let ν : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod volume
  let W : ℝ × ℝ → ℝ≥0∞ := fun x =>
    if x.2 ∈ Ioo (0 : ℝ) (s x.1) then
      ENNReal.ofReal (2 / Real.pi * Real.sqrt (x.2 / (s x.1 - x.2)))
    else 0
  have hW_meas : Measurable W := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (hs.comp measurable_fst))
    · exact ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.mul (Real.continuous_sqrt.measurable.comp
          (measurable_snd.div ((hs.comp measurable_fst).sub measurable_snd))))
  let μ_prod : Measure (ℝ × ℝ) := ν.withDensity W
  let μ : Measure ℝ := μ_prod.map Prod.snd
  have hμ_sfin : SFinite μ := by unfold μ μ_prod ν; infer_instance
  refine ⟨μ, hμ_sfin, ?_, ?_⟩
  · rw [ae_iff]
    change μ (Ioo (0 : ℝ) 1)ᶜ = 0
    dsimp only [μ, μ_prod]
    rw [Measure.map_apply measurable_snd measurableSet_Ioo.compl,
      withDensity_apply W (measurable_snd measurableSet_Ioo.compl),
      ← lintegral_indicator (measurable_snd measurableSet_Ioo.compl) W]
    have hzero : (Prod.snd ⁻¹' (Ioo (0 : ℝ) 1)ᶜ).indicator W = 0 := by
      funext x
      by_cases hm : x ∈ Prod.snd ⁻¹' (Ioo (0 : ℝ) 1)ᶜ
      · rw [indicator_of_mem hm]
        have hn : x.2 ∉ Ioo (0:ℝ) (s x.1) :=
          fun h => hm ⟨h.1,h.2.trans_le (h1 x.1).2⟩
        exact ite_eq_right hn
      · exact indicator_of_notMem hm _
    rw [hzero]
    simp
  · intro g hg
    let G : ℝ → ℝ≥0∞ := fun q => (∫⁻ u in Ioo (-1 : ℝ) 1, g (q * (1 - u ^ 2))) / 2
    have hF : Measurable (fun p : ℝ × ℝ => g (p.1 * (1 - p.2 ^ 2))) :=
      hg.comp (measurable_fst.mul
        (measurable_const.sub ((continuous_pow 2).measurable.comp measurable_snd)))
    have hG0 : Measurable (fun q : ℝ => ∫⁻ u in Ioo (-1 : ℝ) 1, g (q * (1 - u ^ 2))) :=
      hF.lintegral_prod_right'
    have hG : Measurable G := hG0.div_const 2
    have hLHS1 : (∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal (b p) * g p) =
        ∫⁻ p in Ioo (0 : ℝ) 1,
          (∫⁻ r in Ioi (0 : ℝ), if p < s r then g p else 0) := by
      refine lintegral_congr_ae (hel.mono fun p hp => ?_)
      dsimp only
      rw [hp]
      have hind_meas : Measurable (fun r => if p < s r then (1 : ℝ≥0∞) else 0) :=
        Measurable.ite (measurableSet_lt measurable_const hs) measurable_const measurable_const
      rw [← lintegral_mul_const (g p) hind_meas]
      congr 1
      ext r
      simp only [ite_mul, one_mul, zero_mul]
    have hswap_meas : Measurable (Function.uncurry fun p r => if p < s r then g p else 0) :=
      Measurable.ite (measurableSet_lt measurable_fst (hs.comp measurable_snd))
        (hg.comp measurable_fst) measurable_const
    have hLHS2 : (∫⁻ p in Ioo (0 : ℝ) 1, ∫⁻ r in Ioi (0 : ℝ), if p < s r then g p else 0) =
        ∫⁻ r in Ioi (0 : ℝ), ∫⁻ p in Ioo (0 : ℝ) 1, if p < s r then g p else 0 :=
      lintegral_lintegral_swap hswap_meas.aemeasurable
    have hinner : ∀ r : ℝ,
        (∫⁻ p in Ioo (0 : ℝ) 1, if p < s r then g p else 0) =
          ∫⁻ q, W (r, q) * G q := by
      intro r
      have h1' : (∫⁻ p in Ioo (0 : ℝ) 1, if p < s r then g p else 0) =
          ∫⁻ p in Ioo (0 : ℝ) (s r), g p := by
        have hite : (fun p => if p < s r then g p else 0) = (Iio (s r)).indicator g := by
          ext p; simp only [Set.indicator_apply, mem_Iio]
        rw [hite, lintegral_indicator measurableSet_Iio g,
          Measure.restrict_restrict measurableSet_Iio]
        have hset : Iio (s r) ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (s r) := by
          ext p
          simp only [mem_inter_iff, mem_Iio, mem_Ioo]
          exact ⟨fun ⟨h1', h2', _⟩ => ⟨h2', h1'⟩,
            fun ⟨h1', h2'⟩ => ⟨h2', h1', lt_of_lt_of_le h2' (h1 r).2⟩⟩
        rw [hset]
      rw [h1', hlayer (s r) (h1 r) g hg, ← lintegral_indicator measurableSet_Ioo]
      congr 1
      ext q
      simp only [Set.indicator_apply, W, G, ite_mul, zero_mul]
    have hRHS : (∫⁻ q, G q ∂μ) = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ q, W (r, q) * G q := by
      dsimp only [μ, μ_prod, ν]
      rw [lintegral_map hG measurable_snd]
      have hg' : Measurable (fun x : ℝ × ℝ => G x.2) := hG.comp measurable_snd
      exact (lintegral_withDensity_eq_lintegral_mul₀ hW_meas.aemeasurable
        hg'.aemeasurable).trans (lintegral_prod _ (hW_meas.mul hg').aemeasurable)
    rw [hLHS1, hLHS2]
    calc (∫⁻ r in Ioi (0 : ℝ), ∫⁻ p in Ioo (0 : ℝ) 1, if p < s r then g p else 0)
        = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ q, W (r, q) * G q := by
            congr 1; ext r; exact hinner r
      _ = ∫⁻ q, G q ∂μ := hRHS.symm

end Kinetic
end
