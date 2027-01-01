module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TurnChain

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

def perturbedDensity (f m : Density) (δ η : ℝ) :=
  perturb η (smooth δ f) (smooth δ m)

def regEntropy (f m : Density) (δ η : ℝ) := ∫ v, thetaDens (perturbedDensity f m δ η) v

theorem regEntropy_tendsto {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    {f m : Density} (hf : Admissible f) (hm : Admissible m) :
    Tendsto (fun n => regEntropy f m δ (reciprocalWidth n)) atTop
      (𝓝 (entropy (smooth δ f) - mass f)) := by
  have h := theta_perturb_limit (smooth_admissible hf hd hd') (smooth_admissible hm hd hd')
    (fun v => add_le_add (smooth_upper hf hd v) (smooth_upper hm hd v))
    (fun n => (reciprocalWidth_pos n).le) reciprocalWidth_le reciprocalWidth_limit
  rw [(smooth_mass hd hf.2.2.1).2] at h
  exact h

theorem regEntropy_integrable {δ η : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (he : 0 ≤ η)
    {f m : Density} (hf : Admissible f) (hm : Admissible m) :
    Integrable (thetaDens (perturbedDensity f m δ η)) := by
  unfold perturbedDensity
  rw [← smooth_perturb hf hm _ hd]
  have h := perturb_admissible hf hm he
  exact theta_integrable (smooth_admissible h hd hd') (smooth_upper h hd)

namespace TurnSystem
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {a B T δ : ℝ} (S : TurnSystem X ν a B)
    {f : Path} {U : Flux} {b : ℝ → ℝ}

def positiveIdentity (f : Path) (m : Density) (T δ : ℝ) : Prop :=
  ∀ η, 0 < η → η ≤ 1 → ∀ s t, 0 ≤ s → s < t → t ≤ T →
    regEntropy (f t) m δ η - regEntropy (f s) m δ η =
      (∫ τ in Ioc s t, ∫ r, S.P f m δ η (τ,r) ∂ν) / 4

theorem fixed_of_positive (ha : 0 < a) (hu : a ≤ 4) (hb : Angular b)
    (h : CurveB (power (-a) b) f U T) (hw : S.compares f U b T)
    (hd : 0 < δ) (hd' : δ ≤ 1) {m : Density} (hm : Admissible m)
    (hp : ∀ v, 0 < smooth δ m v)
    (hMass : ∀ s t, 0 ≤ s → s < t → t ≤ T → mass (f t) = mass (f s))
    (hη : S.positiveIdentity f m T δ) : S.fixedIdentity f T δ := by
  intro s t hs hst ht
  have hl := S.eta_limit ha hu h.1 hs ht (S.active_of_curve hb h hw hs ht)
    (S.motion_budget hb h hw hs ht) hd hd' hm hp reciprocalWidth_pos
    reciprocalWidth_le reciprocalWidth_limit
  have h₁ := regEntropy_tendsto hd hd' (h.1.2.2.1 t ⟨hs.trans hst.le,ht⟩) hm
  have h₂ := regEntropy_tendsto hd hd' (h.1.2.2.1 s ⟨hs,hst.le.trans ht⟩) hm
  have e := tendsto_nhds_unique ((h₁.sub h₂).congr' (Eventually.of_forall
    (fun n => hη _ (reciprocalWidth_pos n) (reciprocalWidth_le n) s t hs hst ht)))
    (hl.div_const 4)
  rw [hMass s t hs hst ht, sub_sub_sub_cancel_right] at e
  exact e

end TurnSystem

end Kinetic
end
