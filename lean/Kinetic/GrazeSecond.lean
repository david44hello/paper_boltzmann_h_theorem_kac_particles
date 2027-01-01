module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GrazeSphere

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Graze

variable {β : ℕ → ℝ → ℝ} {k : Vel}

/-- The cross product. -/
def cross (x y : Vel) : Vel :=
  !₂[x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

theorem cross_left (x y : Vel) : inner ℝ x (cross x y) = 0 := by
  rw [vel_inner]
  simp [cross]
  ring

theorem cross_right (x y : Vel) : inner ℝ y (cross x y) = 0 := by
  rw [vel_inner]
  simp [cross]
  ring

theorem cross_norm (x y : Vel) : ‖cross x y‖^2 = ‖x‖^2 * ‖y‖^2 - inner ℝ x y ^ 2 := by
  rw [vel_sq,vel_sq,vel_sq,vel_inner]
  simp [cross]
  ring

/-- Gram's determinant for three vectors. -/
theorem gram (x y z : Vel) : inner ℝ (cross x y) z ^ 2 = ‖x‖^2 * ‖y‖^2 * ‖z‖^2 +
    2 * inner ℝ x y * inner ℝ y z * inner ℝ x z - ‖x‖^2 * inner ℝ y z ^ 2 -
    ‖y‖^2 * inner ℝ x z ^ 2 - ‖z‖^2 * inner ℝ x y ^ 2 := by
  rw [vel_sq,vel_sq,vel_sq,vel_inner,vel_inner,vel_inner,vel_inner]
  simp [cross]
  ring

theorem inner_step_meas (x k : Vel) : Measurable (fun σ => inner ℝ x (step k σ)) :=
  measurable_const.inner (step_meas k)

theorem inner_step_bound (x k : Vel) (σ : Direction) : |inner ℝ x (step k σ)| ≤ ‖x‖ * (2 * ‖k‖) :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (step_bound k σ) (norm_nonneg _))

theorem square_bound (x k : Vel) (σ : Direction) :
    |inner ℝ x (step k σ) ^ 2| ≤ (‖x‖ * (2 * ‖k‖))^2 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (inner_step_bound x k σ) 2

theorem Grazing.norm_limit (h : Grazing β) (hk : k ≠ 0) :
    Tendsto (fun n => ∫ σ, β n (angle k σ) * ‖step k σ‖^2 ∂sphereLaw) atTop (𝓝 (16 * ‖k‖^2)) := by
  have := (h.drop_limit hk).const_mul (2 * ‖k‖^2)
  rw [show 2 * ‖k‖^2 * 8 = 16 * ‖k‖^2 by ring] at this
  refine this.congr fun n => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [step_square hk]
  ring

/-- The square along the axis has no limit. -/
theorem Grazing.axis_limit (h : Grazing β) (hk : k ≠ 0) :
    Tendsto (fun n => ∫ σ, β n (angle k σ) * inner ℝ k (step k σ) ^ 2 ∂sphereLaw) atTop (𝓝 0) := by
  refine h.vanish hk ((inner_step_meas k k).pow_const 2) (square_bound k k) fun ε hε => ?_
  have hp : 0 < ‖k‖^4+1 := by positivity
  refine ⟨min 1 (ε/(‖k‖^4+1)),by positivity,fun σ hσ => ?_⟩
  have h0 := angle_nn k σ
  have h₁ := hσ.trans (min_le_left _ _)
  have h₂ := hσ.trans (min_le_right _ _)
  rw [le_div_iff₀ hp] at h₂
  have hd := drop_sq (angle k σ)
  have hd0 := drop_nn (angle k σ)
  rw [step_axis hk,abs_of_nonneg (sq_nonneg _),neg_sq,mul_pow]
  set θ := angle k σ
  have h₃ : (1 - Real.cos θ)^2 ≤ (θ^2/2)^2 := pow_le_pow_left₀ hd0 hd 2
  have h₄ : θ * ‖k‖^4 ≤ ε := by nlinarith
  have h₅ : θ^2 * ‖k‖^4 ≤ ε := by
    have : θ^2 ≤ θ := by nlinarith
    have hk4 : 0 ≤ ‖k‖^4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this hk4]
  calc (‖k‖^2)^2 * (1 - Real.cos θ)^2 ≤ (‖k‖^2)^2 * (θ^2/2)^2 := by gcongr
    _ = (θ^2 * ‖k‖^4) * θ^2 / 4 := by ring
    _ ≤ ε * θ^2 := by nlinarith [mul_le_mul_of_nonneg_right h₅ (sq_nonneg θ),mul_nonneg hε.le (sq_nonneg θ)]

/-- A square in a direction orthogonal to the axis takes one half of the total. -/
theorem Grazing.orthogonal_limit (h : Grazing β) (hk : k ≠ 0) {y : Vel} (hy : inner ℝ k y = 0) :
    Tendsto (fun n => ∫ σ, β n (angle k σ) * inner ℝ y (step k σ) ^ 2 ∂sphereLaw) atTop
      (𝓝 (8 * (‖k‖^2 * ‖y‖^2))) := by
  have hk' := norm_pos_iff.mpr hk
  let z : Vel := ‖k‖⁻¹ • cross k y
  have hz : ‖y‖ = ‖z‖ := by
    have h₁ : ‖cross k y‖ = ‖k‖ * ‖y‖ := by
      have := cross_norm k y
      rw [hy] at this
      rw [← abs_of_nonneg (norm_nonneg (cross k y)),← abs_of_nonneg (by positivity : 0 ≤ ‖k‖ * ‖y‖)]
      exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (by rw [this]; ring)
    rw [norm_smul,h₁,norm_inv,norm_norm]
    field_simp
  have hkz : inner ℝ k z = 0 := by rw [real_inner_smul_right,cross_left,mul_zero]
  let R := (Submodule.span ℝ ({y - z} : Set Vel))ᗮ.reflection
  have hRy : R y = z := Submodule.reflection_sub hz
  have hRk : R k = k := by
    refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,hy,hkz,sub_zero]
  have hRz : R z = y := by rw [← hRy]; exact Submodule.reflection_reflection _ _
  have hturn (n) : (∫ σ, β n (angle k σ) * inner ℝ z (step k σ) ^ 2 ∂sphereLaw) =
      ∫ σ, β n (angle k σ) * inner ℝ y (step k σ) ^ 2 ∂sphereLaw := by
    rw [← turn_integral h n R hRk ((inner_step_meas z k).pow_const 2)]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    have : inner ℝ z (step k (dirMap R σ)) = inner ℝ y (step k σ) := by
      have e : step k (dirMap R σ) = R (step k σ) := by
        change ‖k‖ • R σ.val - k = R (‖k‖ • σ.val - k)
        rw [map_sub,map_smul,hRk]
      rw [e,← hRy]
      exact R.inner_map_map _ _
    simp only [this]
  have hsum (n) : (∫ σ, β n (angle k σ) * inner ℝ y (step k σ) ^ 2 ∂sphereLaw) =
      (‖y‖^2 * (∫ σ, β n (angle k σ) * ‖step k σ‖^2 ∂sphereLaw) -
        ‖y‖^2 / ‖k‖^2 * ∫ σ, β n (angle k σ) * inner ℝ k (step k σ) ^ 2 ∂sphereLaw) / 2 := by
    have i₁ := h.fint hk n ((inner_step_meas y k).pow_const 2) (square_bound y k)
    have i₂ := h.fint hk n ((inner_step_meas z k).pow_const 2) (square_bound z k)
    have i₃ : Integrable (fun σ => β n (angle k σ) * ‖step k σ‖^2) sphereLaw :=
      h.fint hk n (F := fun σ => ‖step k σ‖^2) ((step_meas k).norm.pow_const 2) (C := (2*‖k‖)^2)
        fun σ => by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (step_bound k σ) 2
    have i₄ := h.fint hk n ((inner_step_meas k k).pow_const 2) (square_bound k k)
    have e : (∫ σ, β n (angle k σ) * inner ℝ y (step k σ) ^ 2 ∂sphereLaw) +
        (∫ σ, β n (angle k σ) * inner ℝ z (step k σ) ^ 2 ∂sphereLaw) =
        ‖y‖^2 * (∫ σ, β n (angle k σ) * ‖step k σ‖^2 ∂sphereLaw) -
        ‖y‖^2 / ‖k‖^2 * ∫ σ, β n (angle k σ) * inner ℝ k (step k σ) ^ 2 ∂sphereLaw := by
      rw [← integral_const_mul,← integral_const_mul,← integral_add i₁ i₂,
        ← integral_sub (i₃.const_mul _) (i₄.const_mul _)]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      have hg := gram k y (step k σ)
      rw [hy] at hg
      have hz' : inner ℝ z (step k σ) = ‖k‖⁻¹ * inner ℝ (cross k y) (step k σ) :=
        real_inner_smul_left _ _ _
      simp only [hz',mul_pow,hg]
      field_simp
      ring
    rw [hturn] at e
    linarith
  simp_rw [hsum]
  have := (((h.norm_limit hk).const_mul (‖y‖^2)).sub
    ((h.axis_limit hk).const_mul (‖y‖^2/‖k‖^2))).div_const 2
  refine this.trans (le_of_eq ?_)
  congr 1
  ring

/-- The square in any direction. -/
theorem Grazing.square_all (h : Grazing β) (hk : k ≠ 0) (x : Vel) :
    Tendsto (fun n => ∫ σ, β n (angle k σ) * inner ℝ x (step k σ) ^ 2 ∂sphereLaw) atTop
      (𝓝 (8 * (‖k‖^2 * ‖x‖^2 - inner ℝ x k ^ 2))) := by
  have hk' := norm_pos_iff.mpr hk
  let c := inner ℝ x k / ‖k‖^2
  let y := x - c • k
  have hc : c * ‖k‖^2 = inner ℝ x k := by unfold c; field_simp
  have hy : inner ℝ k y = 0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm,hc,sub_self]
  have hny : ‖k‖^2 * ‖y‖^2 = ‖k‖^2 * ‖x‖^2 - inner ℝ x k ^ 2 := by
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← hc]
    ring
  let F (σ : Direction) := 2 * c * (inner ℝ k (step k σ) * inner ℝ y (step k σ)) +
    c^2 * inner ℝ k (step k σ) ^ 2
  have hF (σ : Direction) : inner ℝ x (step k σ) ^ 2 = inner ℝ y (step k σ) ^ 2 + F σ := by
    have : inner ℝ x (step k σ) = inner ℝ y (step k σ) + c * inner ℝ k (step k σ) := by
      rw [← real_inner_smul_left,← inner_add_left,sub_add_cancel]
    rw [this]
    simp only [F]
    ring
  have hFm : Measurable F :=
    ((((inner_step_meas k k).mul (inner_step_meas y k))).const_mul _).add
      (((inner_step_meas k k).pow_const 2).const_mul _)
  have hax (σ : Direction) : |inner ℝ k (step k σ)| ≤ ‖k‖^2 * angle k σ ^ 2 := by
    rw [step_axis hk,abs_neg,abs_of_nonneg (mul_nonneg (sq_nonneg _) (drop_nn _))]
    refine mul_le_mul_of_nonneg_left ((drop_sq _).trans ?_) (sq_nonneg _)
    linarith [sq_nonneg (angle k σ)]
  have hyb (σ : Direction) : |inner ℝ y (step k σ)| ≤ ‖y‖ * ‖k‖ * angle k σ :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (step_norm k σ)
      (norm_nonneg _)).trans_eq (by ring))
  let A := 2 * |c| * (‖k‖^2 * (‖y‖ * ‖k‖)) + c^2 * (‖k‖^2)^2 * Real.pi
  have hA : 0 ≤ A := by have := Real.pi_pos; positivity
  have hcube (σ : Direction) : |F σ| ≤ A * angle k σ ^ 3 := by
    have h0 := angle_nn k σ
    have hpi : angle k σ ≤ Real.pi := Real.arccos_le_pi _
    have h₁ : |inner ℝ k (step k σ) * inner ℝ y (step k σ)| ≤
        (‖k‖^2 * angle k σ ^ 2) * (‖y‖ * ‖k‖ * angle k σ) := by
      rw [abs_mul]
      exact mul_le_mul (hax σ) (hyb σ) (abs_nonneg _) (by positivity)
    have h₂ : inner ℝ k (step k σ) ^ 2 ≤ (‖k‖^2 * angle k σ ^ 2)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hax σ) 2
    have h₃ : (‖k‖^2 * angle k σ ^ 2)^2 ≤ (‖k‖^2)^2 * Real.pi * angle k σ ^ 3 := by
      have := mul_le_mul_of_nonneg_left hpi (show 0 ≤ (‖k‖^2)^2 * angle k σ ^ 3 by positivity)
      calc _ = (‖k‖^2)^2 * angle k σ ^ 3 * angle k σ := by ring
        _ ≤ _ := this
        _ = _ := by ring
    calc |F σ| ≤ |2 * c * (inner ℝ k (step k σ) * inner ℝ y (step k σ))| +
          |c^2 * inner ℝ k (step k σ) ^ 2| := abs_add_le _ _
      _ = 2 * |c| * |inner ℝ k (step k σ) * inner ℝ y (step k σ)| + c^2 * inner ℝ k (step k σ) ^ 2 := by
          rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
            abs_of_nonneg (by positivity : 0 ≤ c^2 * inner ℝ k (step k σ) ^ 2)]
      _ ≤ 2 * |c| * ((‖k‖^2 * angle k σ ^ 2) * (‖y‖ * ‖k‖ * angle k σ)) +
          c^2 * ((‖k‖^2)^2 * Real.pi * angle k σ ^ 3) := by
          have := h₂.trans h₃
          gcongr
      _ = A * angle k σ ^ 3 := by simp only [A]; ring
  have hFC (σ : Direction) : |F σ| ≤ A * Real.pi^3 := (hcube σ).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (angle_nn k σ) (Real.arccos_le_pi _) 3) hA)
  have hv := h.vanish hk hFm hFC fun ε hε => by
    refine ⟨ε/(A+1),by positivity,fun σ hσ => (hcube σ).trans ?_⟩
    rw [le_div_iff₀ (by positivity)] at hσ
    have h0 := angle_nn k σ
    have : A * angle k σ ≤ ε := by nlinarith
    calc A * angle k σ ^ 3 = (A * angle k σ) * angle k σ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have := (h.orthogonal_limit hk hy).add hv
  rw [hny,add_zero] at this
  refine this.congr fun n => ?_
  rw [← integral_add (h.fint hk n ((inner_step_meas y k).pow_const 2) (square_bound y k))
    (h.fint hk n hFm hFC)]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [hF]
  ring

theorem Grazing.product (h : Grazing β) (hk : k ≠ 0) (x y : Vel) :
    Tendsto (fun n => ∫ σ, β n (angle k σ) * (inner ℝ x (step k σ) * inner ℝ y (step k σ)) ∂sphereLaw)
      atTop (𝓝 (8 * (‖k‖^2 * inner ℝ x y - inner ℝ x k * inner ℝ y k))) := by
  have := ((h.square_all hk (x+y)).sub (h.square_all hk (x-y))).div_const 4
  have e : (8 * (‖k‖^2 * ‖x+y‖^2 - inner ℝ (x+y) k ^ 2) - 8 * (‖k‖^2 * ‖x-y‖^2 - inner ℝ (x-y) k ^ 2))/4 =
      8 * (‖k‖^2 * inner ℝ x y - inner ℝ x k * inner ℝ y k) := by
    rw [norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_sub_left]
    ring
  rw [e] at this
  refine this.congr fun n => ?_
  rw [← integral_sub (h.fint hk n ((inner_step_meas (x+y) k).pow_const 2) (square_bound (x+y) k))
    (h.fint hk n ((inner_step_meas (x-y) k).pow_const 2) (square_bound (x-y) k)),← integral_div]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [inner_add_left,inner_sub_left]
  ring

/-- The mean of a quadratic form. -/
theorem Grazing.form (h : Grazing β) (hk : k ≠ 0) (Q : Vel →L[ℝ] Vel →L[ℝ] ℝ) :
    Tendsto (fun n => ∫ σ, β n (angle k σ) * Q (step k σ) (step k σ) ∂sphereLaw) atTop
      (𝓝 (8 * ∑ i, Q (tangent i k) (tangent i k))) := by
  let e (i : Fin 3) : Vel := EuclideanSpace.single i 1
  have he (x : Vel) : x = ∑ i, x i • e i := by
    ext j
    fin_cases j <;> simp [e,Fin.sum_univ_three]
  have hi (x : Vel) (i : Fin 3) : inner ℝ (e i) x = x i := by
    rw [vel_inner]
    fin_cases i <;> simp [e]
  have hQ (x : Vel) : Q x x = ∑ i, ∑ j, Q (e i) (e j) * (x i * x j) := by
    conv_lhs => rw [he x]
    simp [Fin.sum_univ_three]
    ring
  have hb (i j : Fin 3) (σ : Direction) : |step k σ i * step k σ j| ≤ (2*‖k‖)*(2*‖k‖) := by
    have hc (i : Fin 3) : |step k σ i| ≤ 2*‖k‖ := by
      have := PiLp.norm_apply_le (step k σ) i
      rw [Real.norm_eq_abs] at this
      exact this.trans (step_bound k σ)
    rw [abs_mul]
    exact mul_le_mul (hc i) (hc j) (abs_nonneg _) (by positivity)
  have hm (i j : Fin 3) : Measurable (fun σ => step k σ i * step k σ j) := by
    have hc (i : Fin 3) : Measurable (fun σ => step k σ i) := by
      have := inner_step_meas (e i) k
      simp only [hi] at this
      exact this
    exact (hc i).mul (hc j)
  have hl := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ =>
    tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun j _ =>
      (h.product hk (e i) (e j)).const_mul (Q (e i) (e j))
  have heq : (∑ i, ∑ j, Q (e i) (e j) * (8 * (‖k‖^2 * inner ℝ (e i) (e j) -
      inner ℝ (e i) k * inner ℝ (e j) k))) = 8 * ∑ i, Q (tangent i k) (tangent i k) := by
    simp only [hQ (tangent _ k),hi,vel_sq,Fin.sum_univ_three]
    simp [e,tangent]
    ring
  rw [heq] at hl
  refine hl.congr fun n => ?_
  simp only [hi]
  have hint (i j : Fin 3) : Integrable (fun σ => β n (angle k σ) * (step k σ i * step k σ j)) sphereLaw :=
    h.fint hk n (hm i j) (hb i j)
  simp_rw [← integral_const_mul]
  simp_rw [← integral_finsetSum _ fun j _ => (hint _ j).const_mul _]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [hQ (step k σ),Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Graze

end Kinetic
end
