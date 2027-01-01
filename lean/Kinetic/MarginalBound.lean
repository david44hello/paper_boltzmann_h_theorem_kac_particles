module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model
public import Kinetic.Landau
public import Kinetic.Particles
public import Kinetic.Pinsker

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

theorem marginal_pinsker {N j : ℕ} (hN : 2 ≤ N) (hj : j ≤ N)
    {P : Law N} {g : Density} (q : Law j)
    (hq : Measurable q) (hg : Measurable (tensor g j))
    (hq0 : ∀ V, 0 ≤ q V) (hg0 : ∀ V, 0 < tensor g j V)
    (iq : Integrable q) (ig : Integrable (tensor g j))
    (mq : (∫ V, q V) = 1) (mg : (∫ V, tensor g j V) = 1)
    (hd : ∀ᵐ V, ((marginal j P).rnDeriv volume V).toReal = q V)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hs : (∫⁻ V, relativePoint (q V) (tensor g j V)) ≤ (2 * (j : ℝ≥0∞)) * relativeN P g)
    (he : relativeN P g ≤ ENNReal.ofReal ε) :
    marginalDist j P g ≤ 2 * Real.sqrt ((j : ℝ) * ε) := by
  have hac : ∀ᵐ V : State j ∂volume, tensor g j V = 0 → q V = 0 :=
    Eventually.of_forall fun V h => ((hg0 V).ne' h).elim
  have hp := Kinetic.pinsker (μ := volume) (m := 1) hq hg hq0
    (fun V => (hg0 V).le) hac iq ig mq mg
  have hrel : ∀ V : State j, relativePoint (q V) (tensor g j V) =
      ENNReal.ofReal (tensor g j V *
        InformationTheory.klFun (q V / tensor g j V)) := by
    intro V
    simp only [relativePoint, if_neg (hg0 V).ne']
  simp only [hrel] at hs
  have hdist : marginalDist j P g =
      ∫ V : State j, |q V - tensor g j V| := by
    unfold marginalDist
    apply integral_congr_ae
    filter_upwards [hd] with V hV
    simp only [hV]
  rw [hdist]
  have hi : Integrable (fun V : State j => |q V - tensor g j V|) :=
    (iq.sub ig).abs
  have hnn : 0 ≤ ∫ V : State j, |q V - tensor g j V| :=
    integral_nonneg fun V => abs_nonneg _
  have hlin : ENNReal.ofReal (∫ V : State j, |q V - tensor g j V|) =
      ∫⁻ V : State j, ENNReal.ofReal |q V - tensor g j V| :=
    ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun V => abs_nonneg _)
  have hbudget : (2 * (j : ℝ≥0∞)) * relativeN P g ≤
      ENNReal.ofReal (2 * (j : ℝ) * ε) := by
    rw [ENNReal.ofReal_mul (show 0 ≤ 2 * (j : ℝ) by positivity),
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have hsq : ENNReal.ofReal ((∫ V : State j, |q V - tensor g j V|) ^ 2) ≤
      ENNReal.ofReal (4 * (j : ℝ) * ε) := by
    rw [show 4 * (j : ℝ) * ε = (2 * 1) * (2 * (j : ℝ) * ε) by ring,
      ENNReal.ofReal_pow hnn, hlin,
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 * 1 by norm_num)]
    exact hp.trans (mul_le_mul_of_nonneg_left (hs.trans hbudget) (by positivity))
  have hreal : (∫ V : State j, |q V - tensor g j V|) ^ 2 ≤
      4 * (j : ℝ) * ε :=
    (ENNReal.ofReal_le_ofReal_iff
      (show 0 ≤ 4 * (j : ℝ) * ε by positivity)).mp hsq
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (show 0 ≤ (j : ℝ) * ε by positivity)]
  linarith only [hreal]

end Kinetic
end
