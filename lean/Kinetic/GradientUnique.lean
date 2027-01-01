module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

private lemma locallyIntegrableOn_component {G : VectorField}
    (hG : LocallyIntegrableOn G offAxis) (i : Fin 3) :
    LocallyIntegrableOn (fun z => G z i) offAxis := by
  let p : Vel →L[ℝ] ℝ := EuclideanSpace.proj i
  intro x hx
  obtain ⟨s, hs, hi⟩ := hG x hx
  refine ⟨s, hs, ?_⟩
  exact p.integrable_comp hi

private lemma integrable_mul_test {u φ : Pair → ℝ}
    (hu : LocallyIntegrableOn u offAxis)
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ offAxis) :
    Integrable (fun z => u z * φ z) := by
  have hk : IsCompact (tsupport φ) := hc
  have hi : IntegrableOn u (tsupport φ) := by
    apply hu.integrableOn_compact_subset <;> assumption
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hφ.continuousOn
  have hm : IntegrableOn (fun z => u z * φ z) (tsupport φ) := by
    unfold IntegrableOn at hi ⊢
    refine (hi.norm.mul_const C).mono'
      (hi.aestronglyMeasurable.mul hφ.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
    change ‖u z * φ z‖ ≤ ‖u z‖ * C
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg _)
  have he : (tsupport φ).indicator (fun z => u z * φ z) =
      (fun z => u z * φ z) := by
    funext z
    by_cases hz : z ∈ tsupport φ
    · exact Set.indicator_of_mem hz _
    · have hzero : φ z = 0 := by
        by_contra hn
        exact hz (subset_closure (show z ∈ Function.support φ from hn))
      simp [Set.indicator, hz, hzero]
  have hint : Integrable ((tsupport φ).indicator (fun z => u z * φ z)) :=
    (integrable_indicator_iff hk.measurableSet).2 hm
  rwa [he] at hint

private lemma angularGradient_component_unique {f : Density} {G H : VectorField}
    (hg : AngularGradient f G) (hh : AngularGradient f H) (i : Fin 3) :
    ∀ᵐ z : Pair, z ∈ offAxis → G z i - H z i = 0 := by
  have hopen : IsOpen offAxis := by
    change IsOpen ((Prod.snd : Pair → Vel) ⁻¹' ({0} : Set Vel)ᶜ)
    exact isClosed_singleton.isOpen_compl.preimage continuous_snd
  have hgi := locallyIntegrableOn_component hg.1 i
  have hhi := locallyIntegrableOn_component hh.1 i
  have hdiff : LocallyIntegrableOn (fun z => G z i - H z i) offAxis :=
    hgi.sub hhi
  apply hopen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff
  intro φ hd hc hs
  have hG := integrable_mul_test hgi hd.continuous hc hs
  have hH := integrable_mul_test hhi hd.continuous hc hs
  calc
    (∫ z : Pair, φ z • (G z i - H z i)) =
        ∫ z : Pair, G z i * φ z - H z i * φ z := by
          apply integral_congr_ae
          filter_upwards with z
          rw [smul_eq_mul, mul_comm, sub_mul]
    _ = (∫ z : Pair, G z i * φ z) - (∫ z : Pair, H z i * φ z) :=
      integral_sub hG hH
    _ = 0 := by
      rw [hg.2.2 φ hd hc hs i, hh.2.2 φ hd hc hs i, sub_self]

theorem angularGradient_unique {f : Density} {G H : VectorField}
    (hg : AngularGradient f G) (hh : AngularGradient f H) :
    ∀ᵐ z : Pair, z ∈ offAxis → G z = H z := by
  have hall : ∀ᵐ z : Pair, ∀ i : Fin 3, z ∈ offAxis → G z i - H z i = 0 :=
    ae_all_iff.mpr (angularGradient_component_unique hg hh)
  filter_upwards [hall] with z hz
  intro h
  ext i
  exact sub_eq_zero.mp (hz i h)

end Kinetic
end
