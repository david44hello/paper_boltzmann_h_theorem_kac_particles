module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.SteadyLog

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Rest

abbrev Coeff := ℝ × Vel × ℝ

def poly (p : Coeff) (x : Vel) := p.1 + inner ℝ p.2.1 x + p.2.2 * ‖x‖^2

theorem log_poly {L : Density} (hd : Differentiable ℝ L) (hp : Parallel (gradient L)) :
    ∃ p, ∀ x, L x = poly p x := by
  obtain ⟨a,ha⟩ := hp.affine
  refine ⟨(L 0,gradient L 0,a/2),?_⟩
  intro x
  let g (t : ℝ) := L (t • x) - (t * inner ℝ (gradient L 0) x + t^2 * (a/2 * ‖x‖^2))
  have h (t : ℝ) : HasDerivAt g 0 t := by
    have hx : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id' t).smul_const x
    have h₁ := (hd _).hasFDerivAt.comp_hasDerivAt t hx
    have h₂ := ((hasDerivAt_id' t).mul_const (inner ℝ (gradient L 0) x)).add
      (((hasDerivAt_id' t).pow 2).mul_const (a/2 * ‖x‖^2))
    refine (h₁.sub h₂).congr_deriv ?_
    rw [← inner_gradient_left,ha,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    norm_num
    <;> ring
  have he := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) 1 0
  simp only [g,one_smul,zero_smul,one_mul,zero_mul,one_pow,zero_pow (by decide : (2:ℕ) ≠ 0),
    add_zero,sub_zero] at he
  simp only [poly]
  linarith

theorem flat_exp {δ : ℝ} {f : Density} (hf : Admissible f) (hn : ¬ f =ᵐ[volume] 0)
    (h : Flat f) (hd : 0 < δ) : ∃ p, ∀ x, smooth δ f x = Real.exp (poly p x) := by
  have hp (v) := (smooth_positive hd hf.2.2.1 hf.2.1 hn v).1
  have hl : Differentiable ℝ (Real.log ∘ smooth δ f) :=
    (smooth_diff hd hf).log (fun v => (hp v).ne')
  obtain ⟨p,he⟩ := log_poly hl (flat_parallel hf hn h hd hl)
  exact ⟨p,fun x => by rw [← he,Function.comp_apply,Real.exp_log (hp x)]⟩

end Rest

end Kinetic
end
