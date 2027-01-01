module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricTestCalc

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ E T : ℝ} {b : ℝ → ℝ} {φ ψ : Density} {f g : Path} {m : ℝ → ℝ}

/-- At almost every time the derivative and the vector arise from the same
test, drawn from a finite family. This avoids a common exceptional set for
all smooth tests. -/
def Related (_P : Lift γ b E T f g m) (U : Space T) (d : ℝ → ℝ) : Prop :=
  Integrable d (times T) ∧ ∃ S : Set Density, S.Finite ∧ (∀ φ ∈ S, IsTest φ) ∧
    ∀ᵐ t ∂times T, ∃ φ ∈ S, HasDerivAt (scalar f φ) (d t) t ∧
      ∀ᵐ z ∂collisionLaw, U (t,z) = gen (power γ b) g m φ (t,z)

variable {P : Lift γ b E T f g m} {U V : Space T} {d e : ℝ → ℝ}

theorem related_zero (P : Lift γ b E T f g m) : Related P 0 0 := by
  let := collision_sigma_finite
  refine ⟨integrable_zero _ _ _,{0},finite_singleton _,fun φ h => (mem_singleton_iff.mp h).symm ▸
    zero_test,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_zero ℝ 2 (slab T))] with t ht
  refine ⟨0,mem_singleton _,zero_deriv _ _,?_⟩
  filter_upwards [ht] with z hz
  rw [hz]
  simp [gen,jump,pairTest]

theorem Related.add (h : Related P U d) (k : Related P V e) :
    Related P (U+V) (d+e) := by
  let := collision_sigma_finite
  obtain ⟨hd,S,hS,hs,h₁⟩ := h
  obtain ⟨he,R,hR,hr,h₂⟩ := k
  refine ⟨hd.add he, (fun p : Density × Density => p.1+p.2) '' (S ×ˢ R),
    (hS.prod hR).image _,?_,?_⟩
  · rintro _ ⟨⟨φ,ψ⟩,⟨hφ,hψ⟩,rfl⟩
    exact test_sum (hs _ hφ) (hr _ hψ)
  have ht : ∀ᵐ t ∂times T, t ∈ Ioo 0 T := by
    rw [times,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [h₁,h₂,ht,Measure.ae_ae_of_ae_prod (Lp.coeFn_add U V)] with t h k ht hu
  obtain ⟨φ,hφ,hd,hu'⟩ := h
  obtain ⟨ψ,hψ,he,hv'⟩ := k
  refine ⟨φ+ψ,⟨(φ,ψ),⟨hφ,hψ⟩,rfl⟩,scalar_sum P (hs _ hφ) (hr _ hψ) ht hd he,?_⟩
  filter_upwards [hu,hu',hv'] with z hz ha hb
  rw [hz,Pi.add_apply,ha,hb,gen_sum]

theorem Related.scale (h : Related P U d) (c : ℝ) :
    Related P (c • U) (c • d) := by
  let := collision_sigma_finite
  obtain ⟨hd,S,hS,hs,h₁⟩ := h
  refine ⟨hd.const_mul c,(fun φ : Density => c • φ) '' S,hS.image _,?_,?_⟩
  · rintro _ ⟨φ,hφ,rfl⟩
    exact test_scale (hs _ hφ) c
  filter_upwards [h₁,Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c U)] with t h hu
  obtain ⟨φ,hφ,hd,hu'⟩ := h
  refine ⟨c • φ,⟨φ,hφ,rfl⟩,scalar_scale c hd,?_⟩
  filter_upwards [hu,hu'] with z hz ha
  rw [hz,Pi.smul_apply,smul_eq_mul,ha,gen_scale]

end Transport

end Kinetic
end
