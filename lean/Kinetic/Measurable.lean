module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem natural_measurable {γ : ℝ} {b : ℝ → ℝ} {f : Path} (hb : Measurable b)
    (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (naturalFlux (power γ b) f)) := by
  have ht : Continuous (fun p : ℝ × Collision => p.1) := continuous_fst
  have hz : Continuous (fun p : ℝ × Collision => p.2) := continuous_snd
  have hc : Continuous (fun p : ℝ × Collision => p.2.1.1) := hz.fst.fst
  have hk : Continuous (fun p : ℝ × Collision => p.2.1.2) := hz.fst.snd
  have hσ : Continuous (fun p : ℝ × Collision => p.2.2.val) :=
    continuous_subtype_val.comp hz.snd
  have hi : Continuous (fun p : ℝ × Collision =>
      inner ℝ p.2.1.2 p.2.2.val) := by
    apply Continuous.inner
    · exact hk
    · exact hσ
  have ha : Measurable (fun p : ℝ × Collision => angle p.2.1.2 p.2.2) :=
    Real.continuous_arccos.measurable.comp
      (hi.measurable.div hk.norm.measurable)
  have hzero : Measurable (fun _ : ℝ × Collision => (0 : ℝ)) :=
    measurable_const
  have hr : Measurable (fun p : ℝ × Collision => rateAt (power γ b) p.2) :=
    (hk.norm.measurable.pow_const γ).mul (hzero.max (hb.comp ha))
  have hp (k : ℝ × Collision → Vel) (hk' : Continuous k) :
      Measurable (fun p : ℝ × Collision =>
        pairValue (f p.1) p.2.1.1 (k p)) := by
    have hd : Continuous (fun p => (1/2 : ℝ) • k p) :=
      hk'.const_smul (1/2 : ℝ)
    exact (hf.comp (ht.prodMk (hc.add hd)).measurable).mul
      (hf.comp (ht.prodMk (hc.sub hd)).measurable)
  have hin : Measurable (fun p : ℝ × Collision => incoming (f p.1) p.2) :=
    hp _ hk
  have hout : Measurable (fun p : ℝ × Collision => outgoing (f p.1) p.2) :=
    hp _ (hk.norm.smul hσ)
  exact hr.mul (hin.sub hout)

end Kinetic
end
