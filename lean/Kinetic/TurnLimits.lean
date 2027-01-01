module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TurnSystem

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace TurnSystem
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
  {a B T s t : ℝ} (S : TurnSystem X ν a B)
  {f : Path}

def budget (f : Path) (G : ℝ × X → ℝ≥0∞) (s t : ℝ) :=
  (∫⁻ τ in Ioc s t, crossRoot (∫⁻ r, S.A f (τ,r) ∂ν) (∫⁻ r, G (τ,r) ∂ν)) < ⊤

def active (f : Path) (s t : ℝ) :=
  ∀ᵐ τ ∂volume.restrict (Ioc s t), (∫⁻ r, S.A f (τ,r) ∂ν) < ⊤

theorem width_limit (ha : 0 < a) (hu : a ≤ 4) (hf : EnergyBound f T)
    (hs : 0 ≤ s) (ht : t ≤ T) (hA : S.active f s t) (hc : S.budget f (S.D f) s t)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hl : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => ∫ τ in Ioc s t, ∫ r, S.J f (d n) (τ,r) ∂ν) atTop
      (𝓝 (∫ τ in Ioc s t, ∫ r, S.L f (τ,r) ∂ν)) := by
  have hB : 0 ≤ preservationConstant B := by unfold preservationConstant; positivity
  obtain ⟨h₁,h₂⟩ := S.measurable_costs hf.2.1
  have hm := mixed_work_limit (μ := volume.restrict (Ioc s t)) (ν := ν)
    (J := fun n => S.J f (d n)) (j := S.L f)
    h₁ h₂ hA hc (mul_nonneg (actionConstant_nonneg B) hB)
    (fun n => S.measurable_J hf.2.1 (hd n))
  suffices h : ∀ᵐ z ∂(volume.restrict (Ioc s t)).prod ν, S.A f z < ⊤ →
      (S.A f z = 0 ∨ S.D f z < ⊤) →
      (∀ n, |S.J f (d n) z|^2 ≤ actionConstant B * preservationConstant B *
        (S.A f z).toReal * (S.D f z).toReal) ∧
      Tendsto (fun n => S.J f (d n) z) atTop (𝓝 (S.L f z)) from (hm h).2.2
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)] with z hz
  have hf' := hf.2.2.1 z.1 ⟨hs.trans hz.1.le,hz.2.trans ht⟩
  intro HA HD
  exact width_work_result (S.weight z.2) ha hu (binary_integrable hf'.2.2.1)
    (binary_measurable hf'.1) (binary_nonneg hf'.2.1) (binary_even _)
    (family_slice S.measU z) HA HD hd hl

theorem eta_limit (ha : 0 < a) (hu : a ≤ 4) (hf : EnergyBound f T)
    (hs : 0 ≤ s) (ht : t ≤ T) (hA : S.active f s t) (hc : S.budget f S.Q s t)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) {m : Density} (hm : Admissible m)
    (hp : ∀ v, 0 < smooth δ m v)
    {η : ℕ → ℝ} (he : ∀ n, 0 < η n) (he' : ∀ n, η n ≤ 1) (hl : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n => ∫ τ in Ioc s t, ∫ r, S.P f m δ (η n) (τ,r) ∂ν) atTop
      (𝓝 (∫ τ in Ioc s t, ∫ r, S.J f δ (τ,r) ∂ν)) := by
  obtain ⟨M,hM⟩ := hf.2.2.2
  let C := motionFactor a B δ (M+(mass m + energy m))
  have hC : 0 ≤ C := motionFactor_nonneg S.one_le hd
  have h := mixed_work_limit (μ := volume.restrict (Ioc s t)) (ν := ν)
    (J := fun n => S.P f m δ (η n)) (j := S.J f δ)
    (S.measurable_costs hf.2.1).1 S.measurable_Q hA hc
    (mul_nonneg (actionConstant_nonneg B) hC)
    (fun n => S.measurable_P hf.2.1 hm.1 δ (η n))
  suffices hh : ∀ᵐ z ∂(volume.restrict (Ioc s t)).prod ν, S.A f z < ⊤ →
      (S.A f z = 0 ∨ S.Q z < ⊤) →
      (∀ n, |S.P f m δ (η n) z|^2 ≤ actionConstant B * C *
        (S.A f z).toReal * (S.Q z).toReal) ∧
      Tendsto (fun n => S.P f m δ (η n) z) atTop (𝓝 (S.J f δ z)) from (h hh).2.2
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)] with z hz
  have hz' : z.1 ∈ Icc 0 T := ⟨hs.trans hz.1.le,hz.2.trans ht⟩
  intro HA _
  exact eta_work_result (S.weight z.2) ha hu hd hd' (S.nonneg z.2) (hf.2.2.1 z.1 hz')
    hm (hM _ hz') hp (S.move z.2) (family_slice S.measU z) HA he he' hl

end TurnSystem

end Kinetic
end
