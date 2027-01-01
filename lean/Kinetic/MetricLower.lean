module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricWeightedLimit
public import Kinetic.MetricSupport

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

/-- A finite convex, lower semicontinuous, positively homogeneous integrand on the
nonnegative quadrant, written as a supremum of linear functions. -/
def LowerSupports (J : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ J x y ∧ J x y ≤ x+y ∧
    ∀ r < J x y, ∃ a b : ℝ, r < a*x+b*y ∧
      ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → a*u+b*v ≤ J u v

/-- Reshetnyak's lower semicontinuity theorem as cited from Ambrosio, Fusco and
Pallara, Theorem 2.38. Two positive finite measures on the closed collision
space, with a common dominating measure and narrow convergence. -/
def Reshetnyak : Prop :=
  ∀ J, LowerSupports J →
    ∀ (a b : ℕ → Collision → ℝ) (A B : Collision → ℝ),
      (∀ i, Weight (a i)) → (∀ i, Weight (b i)) → Weight A → Weight B →
      Converges a A → Converges b B →
      ∀ r : ℝ, r < (∫ z, J (A z) (B z) ∂collisionLaw) →
      ∀ᶠ n in atTop, r < ∫ z, J (a n z) (b n z) ∂collisionLaw

def gapMean (x y : ℝ) := x+y-logMean x y

theorem gap_support : LowerSupports gapMean := by
  intro x y hx hy
  refine ⟨sub_nonneg.mpr ((mean_upper hx hy).trans (by linarith)),
    sub_le_self _ (mean_nonneg hx hy),?_⟩
  intro r hr
  unfold gapMean at hr
  obtain ⟨a,b,h,hs⟩ := majorizer hx hy (show logMean x y < x+y-r by linarith)
  refine ⟨1-a,1-b,by linarith,?_⟩
  intro u v hu hv
  unfold gapMean
  linarith only [h u v hu hv]

variable {a b : ℕ → Collision → ℝ} {A B : Collision → ℝ}

theorem mean_integrable (hA : Weight A) (hB : Weight B) :
    Integrable (fun z => logMean (A z) (B z)) collisionLaw := by
  refine (hA.int.add hB.int).mono' (mean_measurable hA.meas hB.meas).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (mean_nonneg (hA.nn z) (hB.nn z)),Pi.add_apply]
  exact (mean_upper (hA.nn z) (hB.nn z)).trans (by linarith [hA.nn z,hB.nn z])

theorem gap_integral (hA : Weight A) (hB : Weight B) :
    (∫ z, gapMean (A z) (B z) ∂collisionLaw) =
      (∫ z, A z ∂collisionLaw) + (∫ z, B z ∂collisionLaw) -
      ∫ z, logMean (A z) (B z) ∂collisionLaw := by
  have hi : Integrable (fun z => A z + B z) collisionLaw := hA.int.add hB.int
  unfold gapMean
  rw [integral_sub hi (mean_integrable hA hB),integral_add hA.int hB.int]

theorem Converges.total (h : Converges a A) :
    Tendsto (fun n => ∫ z, a n z ∂collisionLaw) atTop (𝓝 (∫ z, A z ∂collisionLaw)) := by
  simpa using h (fun _ => 1) continuous_const ⟨1,fun _ => by simp⟩

theorem mean_upper_limit (afp : Reshetnyak) (ha : ∀ i, Weight (a i)) (hb : ∀ i, Weight (b i))
    (hA : Weight A) (hB : Weight B) (h : Converges a A) (k : Converges b B)
    {r : ℝ} (hr : (∫ z, logMean (A z) (B z) ∂collisionLaw) < r) :
    ∀ᶠ n in atTop, (∫ z, logMean (a n z) (b n z) ∂collisionLaw) < r := by
  obtain ⟨s,hs,hs'⟩ := exists_between hr
  let C := (∫ z, A z ∂collisionLaw) + (∫ z, B z ∂collisionLaw)
  have hg : C - s < ∫ z, gapMean (A z) (B z) ∂collisionLaw := by
    rw [gap_integral hA hB]
    exact sub_lt_sub_left hs C
  filter_upwards [afp _ gap_support a b A B ha hb hA hB h k _ hg,
    (h.total.add k.total).eventually (gt_mem_nhds (show C < C + (r-s) by linarith))]
    with i hi hj
  rw [gap_integral (ha i) (hb i)] at hi
  change (∫ z, a i z ∂collisionLaw) + (∫ z, b i z ∂collisionLaw) < C + (r-s) at hj
  linarith only [hi,hj]

end Transport

end Kinetic
end
