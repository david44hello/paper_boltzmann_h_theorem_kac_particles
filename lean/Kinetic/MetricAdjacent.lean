module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricSegment

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {s t r : ℝ} {f g : Path} {U V : Flux}

theorem interval_split (hs : s ≤ r) (ht : r ≤ t) :
    volume.restrict (Ioc s t) = volume.restrict (Ioc s r) + volume.restrict (Ioc r t) := by
  have he : Ioc s t = Ioc s r ∪ Ioc r t := by
    ext u
    simp only [mem_Ioc,mem_union]
    grind
  rw [he,Measure.restrict_union _ measurableSet_Ioc]
  exact Set.disjoint_left.mpr fun _ h h' => h'.1.not_ge h.2

theorem evolution_transfer (h : evolution f U s t)
    (hs : g s =ᵐ[volume] f s) (ht : g t =ᵐ[volume] f t)
    (hu : ∀ τ ∈ Ioc s t, V τ = U τ) : evolution g V s t := by
  let := collision_sigma_finite
  intro φ hφ
  obtain ⟨hi,he⟩ := h φ hφ
  refine ⟨hi.congr ?_,?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hp
    rw [tested,tested,hu p.1 hp]
  · refine Eq.trans (integral_congr_ae ?_) (he.trans (congrArg (· / 4) (integral_congr_ae ?_)))
    · filter_upwards [hs,ht] with x hx hy
      rw [hx,hy]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      simp only [tested,hu τ hτ]

theorem evolution_join (hs : s ≤ r) (ht : r ≤ t) (hs' : Integrable (f s))
    (hr' : Integrable (f r)) (ht' : Integrable (f t))
    (h₁ : evolution f U s r) (h₂ : evolution f U r t) : evolution f U s t := by
  let := collision_sigma_finite
  intro φ hφ
  obtain ⟨hi,he⟩ := h₁ φ hφ
  obtain ⟨hj,hf⟩ := h₂ φ hφ
  rw [interval_split hs ht,Measure.add_prod]
  refine ⟨hi.add_measure hj,?_⟩
  rw [integral_add_measure hi.integral_prod_left hj.integral_prod_left,add_div,← he,← hf]
  obtain ⟨C,hC⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  have h₃ : Integrable (fun x => φ x * (f r x - f s x)) :=
    (hr'.sub hs').bdd_mul hφ.1.continuous.aestronglyMeasurable (ae_of_all _ hC)
  have h₄ : Integrable (fun x => φ x * (f t x - f r x)) :=
    (ht'.sub hr').bdd_mul hφ.1.continuous.aestronglyMeasurable (ae_of_all _ hC)
  rw [← integral_add h₃ h₄]
  apply integral_congr_ae
  filter_upwards with x
  ring

end Transport

end Kinetic
end
