module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricRelation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

variable {γ E T : ℝ} {b : ℝ → ℝ} {φ ψ : Density} {f g : Path} {m : ℝ → ℝ}
variable {P : Lift γ b E T f g m} {U V : Space T} {d e : ℝ → ℝ}

theorem dualSize_congr {x y : Density} (he : x =ᵐ[volume] y)
    (γ : ℝ) (b : ℝ → ℝ) (φ : Density) :
    dualSize γ b φ x = dualSize γ b φ y := by
  unfold dualSize
  congr 2
  apply lintegral_congr_ae
  filter_upwards [Radial.collision_congr he] with z hz
  rw [dual,dual,hz.1,hz.2]

theorem Lift.test_derivative (P : Lift γ b E T f g m) (afp : Reshetnyak) (hφ : IsTest φ) :
    ∀ᵐ t ∂times T, ∀ r, HasDerivAt (scalar f φ) r t →
      |r| ≤ rootSpeed m t * size collisionLaw (fun z => gen (power γ b) g m φ (t,z)) := by
  have hh := obs_rate afp P.lo P.hi P.angles P.bound.1 hφ P.initial P.ac P.speed
  filter_upwards [P.nonneg,hh,ae_restrict_mem measurableSet_Ioc] with t hmt ht h
  intro r hr
  have hg := P.ball t (Ioc_subset_Icc_self h)
  have he := ht.2
  change ENNReal.ofReal |deriv (scalar f φ) t| ≤ _ at he
  rw [hr.deriv,dualSize_congr (P.agrees t (Ioc_subset_Icc_self h))] at he
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (dualSize_finite P.lo P.hi P.angles hφ hg).ne) he
  rw [ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_ofReal hmt] at hle
  rw [gen_size P.lo P.hi P.angles hφ hg hmt,rootSpeed,← mul_assoc,← sq,Real.sq_sqrt hmt]
  exact hle

theorem Related.bound (h : Related P U d) (afp : Reshetnyak) :
    ∀ᵐ t ∂times T, |d t| ≤ rootSpeed m t * fiber U t := by
  obtain ⟨_,S,hS,hs,hr⟩ := h
  have hD : ∀ᵐ t ∂times T, ∀ φ ∈ S, ∀ r, HasDerivAt (scalar f φ) r t →
      |r| ≤ rootSpeed m t * size collisionLaw (fun z => gen (power γ b) g m φ (t,z)) :=
    (ae_ball_iff hS.countable).mpr (fun φ hφ => P.test_derivative afp (hs φ hφ))
  filter_upwards [hr,hD] with t ht hd
  obtain ⟨φ,hφ,he,hu⟩ := ht
  rw [fiber,size_congr hu]
  exact hd φ hφ _ he

theorem Related.unique (h : Related P U d) (k : Related P U e) (afp : Reshetnyak) :
    d =ᵐ[times T] e := by
  let := collision_sigma_finite
  have hd : Related P 0 (d-e) := by
    simpa only [neg_one_smul,add_neg_cancel,sub_eq_add_neg] using h.add (k.scale (-1))
  filter_upwards [hd.bound afp,Measure.ae_ae_of_ae_prod (Lp.coeFn_zero ℝ 2 (slab T))]
    with t ht hz
  have he : fiber (0 : Space T) t = 0 := by
    rw [fiber,size_congr hz]
    simp [size]
  rw [he,mul_zero,abs_nonpos_iff,Pi.sub_apply,sub_eq_zero] at ht
  exact ht

end Transport

end Kinetic
end
