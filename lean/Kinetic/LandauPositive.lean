module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.LandauPairing
public import Kinetic.AxisMotion

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic


def scalarIntegral (F G U : Pair → ℝ) := ∫ z, scalarWork F G U z

theorem scalar_perturb_limit {a C : ℝ} {F G U : Pair → ℝ} {H K : ℕ → Pair → ℝ}
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (hU : Measurable U)
    (hg : Measurable G) (hH : ∀ n, Measurable (H n)) (hK : ∀ n, Measurable (K n))
    (h : ∀ n z, F z ≤ H n z)
    (ha : scalarAction a F U < ⊤) (hd : scalarAction (-a) F G < ⊤)
    (hd' : ∀ n, scalarAction (-a) (H n) (K n) < ⊤)
    (hb : ∀ n, (scalarAction (-a) (H n) (K n)).toReal ≤ C)
    (hl : ∀ z, Tendsto (fun n => H n z) atTop (𝓝 (F z)))
    (hl' : ∀ z, Tendsto (fun n => K n z) atTop (𝓝 (G z))) :
    Tendsto (fun n => scalarIntegral (H n) (K n) U) atTop (𝓝 (scalarIntegral F G U)) := by
  have hi := (scalarField_integral hm hU ha).1
  have hx (n) := scalar_work_cs hm hp hU (hH n) (hK n) (h n) ha (hd' n)
  have hy (n) := scalarField_integral (hH n) (hK n) (hd' n)
  have hz := scalarField_zero hm hp hU ha
  refine pair_limit (f := fun n => scalarWork (H n) (K n) U) (F := scalarWork F G U)
    (g := fun _ => scalarField a F U) (G := scalarField a F U)
    (d := fun n => scalarField (-a) (H n) (K n)) (fun n => (hx n).1)
    (scalar_work_cs hm hp hU hm hg (fun _ => le_rfl) ha hd).1 (fun _ => hi) hi (fun n => (hy n).1)
    (fun _ => scalarField_nonneg _ _ _) (scalarField_nonneg _ _ _) (fun _ => scalarField_nonneg _ _ _)
    (ENNReal.toReal_nonneg.trans (hb 0)) (fun n => (hy n).2.trans_le (hb n)) ?_ ?_ ?_ ?_
  · intro n
    filter_upwards [pair_norm_pos,hz] with z hk hu
    rcases (hp z).eq_or_lt with he | he
    · rw [scalarWork,hu.2 he.symm,zero_mul,zero_pow two_ne_zero]
      exact mul_nonneg (scalarField_nonneg _ _ _ _) (scalarField_nonneg _ _ _ _)
    exact scalarWork_square a F _ _ U hk he (h n z)
  · filter_upwards [hz] with z h₀
    intro he
    rw [scalarWork,h₀.1 he,zero_mul]
  · filter_upwards [hz] with z h₀
    intro _
    by_cases hf : F z = 0
    · simp only [scalarWork,h₀.2 hf,zero_mul]
      exact tendsto_const_nhds
    exact ((hl' z).div (hl z) hf).const_mul (U z)
  · simpa using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))

theorem angularSmooth_eta {δ : ℝ} (hd : 0 < δ) {f m : Density}
    (hf : Admissible f) (hm : Admissible m) (i : Fin 3) (x : Pair)
    {η : ℕ → ℝ} (ht : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n => angularSmooth δ i (binaryDensity (perturb (η n) f m)) x) atTop
      (𝓝 (angularSmooth δ i (binaryDensity f) x)) := by
  let J (g : Density) := angularSmooth δ i (binaryDensity g) x
  let fm : Density := fun v => f v + m v
  have h₁ := derivative_kernel_integrable hd (binary_integrable hf.2.2.1) i x
  have h₂ := derivative_kernel_integrable hd (binary_integrable hm.2.2.1) i x
  have h₃ := derivative_kernel_integrable hd (binary_integrable (f := fm)
    (hf.2.2.1.add hm.2.2.1)) i x
  have he (r : ℝ) : J (perturb r f m) = (1-r)*J f + r*J fm + (r^2-r)*J m := by
    have hadd : Integrable (fun z => (1-r) * (kernelDerivative δ i x z * binaryDensity f z) +
        r * (kernelDerivative δ i x z * binaryDensity fm z)) := (h₁.const_mul _).add (h₃.const_mul _)
    unfold J angularSmooth
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add (h₁.const_mul _) (h₃.const_mul _),
      ← integral_add hadd (h₂.const_mul _)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [binaryDensity,pairValue,fm,perturb,Pi.add_apply]
    ring
  change Tendsto (fun n => J (perturb (η n) f m)) atTop (𝓝 (J f))
  simp_rw [he]
  simpa using (((ht.const_sub 1).mul_const (J f)).add (ht.mul_const (J fm))).add
    (((ht.pow 2).sub ht).mul_const (J m))

end Kinetic
end
