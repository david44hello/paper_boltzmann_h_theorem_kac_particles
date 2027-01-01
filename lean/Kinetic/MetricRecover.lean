module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.RadialProfile
public import Kinetic.BoltzmannChain

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

abbrev Agrees (T : ℝ) (f g : Path) := ∀ t ∈ Icc 0 T, f t =ᵐ[volume] g t

/-- The two directions needed from the speed characterization. -/
def Dominates (B : Kernel) (E T : ℝ) : Prop :=
  ∀ f g U, (∀ t ∈ Icc 0 T, InBall E (f t)) → Agrees T f g → CurveB B g U T →
    MetricAC B E T f ∧ ∃ v, IsSpeed B E T f v ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), (v t)^2 ≤ actionPath B g U t

def Realizes (B : Kernel) (E T : ℝ) : Prop :=
  ∀ f, (∀ t ∈ Icc 0 T, InBall E (f t)) → MetricAC B E T f →
    ∃ v g U, IsSpeed B E T f v ∧ Agrees T f g ∧ CurveB B g U T ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), actionPath B g U t = (v t)^2

variable {γ E T : ℝ} {b : ℝ → ℝ} {f g : Path} {U : Flux} {v w : ℝ → ℝ≥0∞}

theorem same_speed {B : Kernel} (hv : IsSpeed B E T f v) (hw : IsSpeed B E T f w) :
    v =ᵐ[volume.restrict (Ioc 0 T)] w := by
  filter_upwards [hv.2,hw.2] with t h k
  exact tendsto_nhds_unique h k

theorem same_entropy (he : Agrees T f g) {t : ℝ} (ht : t ∈ Icc 0 T) :
    entropy (f t) = entropy (g t) := by
  apply integral_congr_ae
  filter_upwards [he t ht] with x hx
  rw [hx]

theorem production_eq {B : Kernel} (he : Agrees T f g) {t : ℝ} (ht : t ∈ Icc 0 T) :
    productionB B (f t) = productionB B (g t) := by
  unfold productionB
  congr 1
  apply lintegral_congr_ae
  filter_upwards [Radial.collision_congr (he t ht)] with z hz
  rw [hz.1,hz.2]

theorem transfer_maximal (hm : Maximal f T (productionB (power γ b) ∘ f) v)
    (he : Agrees T f g) :
    Maximal g T (productionB (power γ b) ∘ g) v := by
  refine ⟨fun t ht => Radial.entropy_congr (he t ht) (hm.1 t ht),?_⟩
  intro s t hs hst ht
  have hd : total (productionB (power γ b) ∘ f) s t =
      total (productionB (power γ b) ∘ g) s t := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact production_eq he ⟨hs.trans hr.1.le,hr.2.trans ht⟩
  rw [← hd,← same_entropy he ⟨hs,hst.le.trans ht⟩,← same_entropy he ⟨hs.trans hst.le,ht⟩]
  exact hm.2 s t hs hst ht

end Transport

end Kinetic
end
