module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.FloorHardGain
public import Kinetic.FloorHardTwo
public import Kinetic.KacHardLarge

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Floor
open Weak Kac.Hard Kac.Free

variable {γ A β : ℝ} {b : ℝ → ℝ} {f₀ : Density} {f : Path}

/-- A collision of a fast particle with a slow one, nearly at a right angle: both velocities after it are
smaller by a fixed factor. -/
theorem slow_partner {y z : Vel} {σ : Vel} (hσ : ‖σ‖ = 1) (hz : ‖z‖ ≤ ‖y‖/64) (hm : |inner ℝ (y-z) σ| ≤ (1/2)*‖y-z‖) :
    ‖(1/2:ℝ) • (y+z) + (1/2:ℝ) • (‖y-z‖ • σ)‖ ≤ (11/12)*‖y‖ ∧ ‖y‖/4 ≤ ‖(1/2:ℝ) • (y+z) + (1/2:ℝ) • (‖y-z‖ • σ)‖ := by
  let R := ‖y‖
  let Z := ‖z‖
  let K := ‖y-z‖
  have hR : 0 ≤ R := norm_nonneg _
  have hZ : 0 ≤ Z := norm_nonneg _
  have hK : 0 ≤ K := norm_nonneg _
  have hZR : Z ≤ R/64 := hz
  have hKR : K ≤ 65/64*R := (norm_sub_le y z).trans (by change R + Z ≤ _; linarith)
  have h₁ : ‖(1/2:ℝ) • (y+z) + (1/2:ℝ) • (K • σ)‖^2 = (R^2+Z^2)/2 + (1/2)*K*inner ℝ (y+z) σ := by
    have a₁ := norm_add_sq_real y z
    have a₂ := norm_sub_sq_real y z
    rw [norm_add_sq_real,norm_smul,norm_smul,norm_smul,hσ,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right]
    rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),Real.norm_of_nonneg hK]
    change (1/2*‖y+z‖)^2 + 2*(1/2*(1/2*(K*inner ℝ (y+z) σ))) + (1/2*(K*1))^2 = _
    have a₃ : K^2 = R^2 - 2*inner ℝ y z + Z^2 := a₂
    have a₄ : ‖y+z‖^2 = R^2 + 2*inner ℝ y z + Z^2 := a₁
    calc _ = (‖y+z‖^2 + K^2)/4 + (1/2)*K*inner ℝ (y+z) σ := by ring
      _ = _ := by rw [a₃,a₄]; ring
  have h₂ : |inner ℝ (y+z) σ| ≤ (1/2)*K + 2*Z := by
    have e : inner ℝ (y+z) σ = inner ℝ (y-z) σ + 2*inner ℝ z σ := by
      rw [inner_add_left,inner_sub_left]
      ring
    have h₃ : |inner ℝ z σ| ≤ Z := (abs_real_inner_le_norm _ _).trans (by rw [hσ,mul_one])
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have h₃ : |(1/2)*K*inner ℝ (y+z) σ| ≤ (1/2)*K*((1/2)*K+2*Z) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/2)*K)]
    exact mul_le_mul_of_nonneg_left h₂ (by positivity)
  have h₄ : (1/2)*K*((1/2)*K+2*Z) ≤ 28/100*R^2 := by
    have b₁ : K*K ≤ (65/64*R)*(65/64*R) := mul_le_mul hKR hKR hK (by positivity)
    have b₂ : K*Z ≤ (65/64*R)*(R/64) := mul_le_mul hKR hZR hZ (by positivity)
    nlinarith
  have h₅ := abs_le.mp (h₃.trans h₄)
  have h₆ : Z^2 ≤ R^2/4096 := by nlinarith
  have hX : 0 ≤ ‖(1/2:ℝ) • (y+z) + (1/2:ℝ) • (K • σ)‖ := norm_nonneg _
  refine ⟨abs_le_of_sq_le_sq' (?_ : _ ≤ _) (by positivity) |>.2,abs_le_of_sq_le_sq' (?_ : _ ≤ _) hX |>.2⟩
  · rw [h₁]
    nlinarith
  · rw [h₁]
    change (R/4)^2 ≤ _
    nlinarith [sq_nonneg Z]

theorem square_sum {y z σ : Vel} (hσ : ‖σ‖ = 1) :
    ‖(1/2:ℝ) • (y+z) + (1/2:ℝ) • (‖y-z‖ • σ)‖^2 + ‖(1/2:ℝ) • (y+z) + (1/2:ℝ) • (‖y-z‖ • (-σ))‖^2 = ‖y‖^2 + ‖z‖^2 := by
  have a₁ := norm_add_sq_real y z
  have a₂ := norm_sub_sq_real y z
  have h₁ : ‖(1/2:ℝ) • (‖y-z‖ • σ)‖ = ‖y-z‖/2 := by
    rw [norm_smul,norm_smul,hσ,norm_norm,Real.norm_of_nonneg (by norm_num)]
    ring
  have h₂ : ‖(1/2:ℝ) • (y+z)‖ = ‖y+z‖/2 := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
    ring
  rw [smul_neg,smul_neg,← sub_eq_add_neg,norm_add_sq_real,norm_sub_sq_real,h₁,h₂]
  nlinarith

/-- The gain at a fast velocity, from a lower bound in an annulus around the center `u`. -/
theorem spread_gain (h : Cap γ b A) (hβ : 0 < β) (hb : ∀ θ ∈ Icc 0 Real.pi, β ≤ b θ) {r : ℝ} (hr : 0 < r) :
    ∃ N > (0:ℝ), ∀ (u : Vel) (g : Density) (v : Vel) (c : ℝ), (∀ x, 0 ≤ g x) → r ≤ ‖v-u‖ → 0 ≤ c →
      (∀ x y : Vel, ‖v-u‖/4 ≤ ‖x-u‖ → ‖x-u‖ ≤ (11/12)*‖v-u‖ → ‖v-u‖/4 ≤ ‖y-u‖ → ‖y-u‖ ≤ (11/12)*‖v-u‖ →
        ‖x-u‖^2 + ‖y-u‖^2 ≤ ‖v-u‖^2 + (r/64)^2 → c ≤ g x * g y) →
      ENNReal.ofReal (N*c) ≤ gain γ b g v := by
  let := sphere_prob
  let V := volume (Metric.closedBall (0:Vel) (r/64))
  have hV0 : V ≠ 0 := (Metric.measure_closedBall_pos volume _ (by positivity)).ne'
  have hVt : V ≠ ⊤ := measure_closedBall_lt_top.ne
  let N₀ := V * ENNReal.ofReal (1/2)
  have hN0 : N₀ ≠ 0 := mul_ne_zero hV0 (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hNt : N₀ ≠ ⊤ := ENNReal.mul_ne_top hVt ENNReal.ofReal_ne_top
  have hN : 0 < N₀.toReal := ENNReal.toReal_pos hN0 hNt
  let k₀ := min 1 (r/2)
  have hk₀ : 0 < k₀ := lt_min one_pos (by positivity)
  refine ⟨k₀*β*N₀.toReal,by positivity,fun u g v c hg hv hc hxy => ?_⟩
  let Z : Set (Vel × Direction) := {x | x.1 ∈ Metric.closedBall u (r/64) ∧ Hard.mid (v-x.1) x.2}
  have hmid : Measurable fun x : Vel × Direction => ((v-x.1,x.2) : Vel × Direction) := by fun_prop
  have hZ : MeasurableSet Z := (measurable_fst measurableSet_closedBall).inter (hmid Hard.mid_meas)
  have hkl {w : Vel} (hw : w ∈ Metric.closedBall u (r/64)) : r/2 ≤ ‖v-w‖ := by
    have h₁ := mem_closedBall_iff_norm.mp hw
    have h₂ := norm_sub_norm_le (v-u) (w-u)
    have e : v - u - (w - u) = v - w := by abel
    rw [e] at h₂
    linarith
  have hZm : N₀ ≤ ((volume : Measure Vel).prod sphereLaw) Z := by
    rw [Measure.prod_apply hZ]
    calc N₀ = ∫⁻ _ in Metric.closedBall u (r/64), ENNReal.ofReal (1/2) := by
          rw [setLIntegral_const,mul_comm,Measure.addHaar_closedBall_center]
      _ ≤ ∫⁻ w in Metric.closedBall u (r/64), sphereLaw (Prod.mk w ⁻¹' Z) := by
          refine setLIntegral_mono' measurableSet_closedBall fun w hw => ?_
          have hk : v - w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hkl hw))
          rw [← Hard.mid_half hk]
          exact measure_mono fun σ hσ => ⟨hw,hσ⟩
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hpt (x : Vel × Direction) (hx : x ∈ Z) : ENNReal.ofReal (k₀*β*c) ≤ ENNReal.ofReal (back γ b g (meet (v,x))) := by
    obtain ⟨w,σ⟩ := x
    obtain ⟨hw,hσ⟩ := hx
    refine ENNReal.ofReal_le_ofReal ?_
    rw [back_struck]
    have hσn : ‖σ.val‖ = 1 := mem_sphere_zero_iff_norm.mp σ.property
    have hw' := mem_closedBall_iff_norm.mp hw
    let y := v - u
    let z := w - u
    have hyz : y - z = v - w := by simp only [y,z]; abel
    have hz : ‖z‖ ≤ ‖y‖/64 := by change ‖w-u‖ ≤ ‖v-u‖/64; linarith
    have e₁ : struck v σ w - u = (1/2:ℝ) • (y+z) + (1/2:ℝ) • (‖y-z‖ • σ.val) := by
      rw [hyz]
      simp only [struck,y,z]
      module
    have e₂ : struck v (flip σ) w - u = (1/2:ℝ) • (y+z) + (1/2:ℝ) • (‖y-z‖ • (-σ.val)) := by
      rw [hyz]
      simp only [struck,y,z,flip_val]
      module
    have hm₁ : |inner ℝ (y-z) σ.val| ≤ (1/2)*‖y-z‖ := by rw [hyz]; exact hσ
    obtain ⟨a₁,a₂⟩ := slow_partner hσn hz hm₁
    obtain ⟨b₁,b₂⟩ := slow_partner (σ := -σ.val) (by rw [norm_neg]; exact hσn) hz (by rw [inner_neg_right,abs_neg]; exact hm₁)
    have hsum := square_sum (y := y) (z := z) hσn
    rw [← e₁] at a₁ a₂ hsum
    rw [← e₂] at b₁ b₂ hsum
    have hc' := hxy _ _ a₂ a₁ b₂ b₁ (by
      rw [hsum]
      have : ‖z‖^2 ≤ (r/64)^2 := pow_le_pow_left₀ (norm_nonneg _) hw' 2
      change ‖v-u‖^2 + ‖z‖^2 ≤ _
      linarith)
    have h₄ : k₀ ≤ ‖v-w‖^γ := by
      have h₅ := hkl hw
      rcases le_total 1 ‖v-w‖ with h'|h'
      · exact (min_le_left _ _).trans (Real.one_le_rpow h' h.lo)
      · refine (min_le_right _ _).trans (h₅.trans ?_)
        have := Real.rpow_le_rpow_of_exponent_ge (lt_of_lt_of_le (by positivity) h₅) h' h.hi
        rwa [Real.rpow_one] at this
    have h₅ : β ≤ max 0 (b (angle (v-w) σ)) := (hb _ ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩).trans (le_max_right _ _)
    exact mul_le_mul (mul_le_mul h₄ h₅ hβ.le (hk₀.le.trans h₄)) hc' hc (by positivity)
  calc ENNReal.ofReal (k₀*β*N₀.toReal*c) = ENNReal.ofReal (k₀*β*c) * N₀ := by
        rw [show k₀*β*N₀.toReal*c = k₀*β*c*N₀.toReal by ring,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hNt]
    _ ≤ ENNReal.ofReal (k₀*β*c) * ((volume : Measure Vel).prod sphereLaw) Z := mul_le_mul_right hZm _
    _ = ∫⁻ _ in Z, ENNReal.ofReal (k₀*β*c) ∂((volume : Measure Vel).prod sphereLaw) := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in Z, ENNReal.ofReal (back γ b g (meet (v,x))) ∂((volume : Measure Vel).prod sphereLaw) := setLIntegral_mono' hZ hpt
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- The profile of the lower bound, a Gaussian with a polynomial factor. -/
def profile (Λ a r : ℝ) (u v : Vel) : ℝ :=
  Λ * Real.exp (a*(r/64)^2) * ((1+‖v-u‖^2)^4 * Real.exp (-a*‖v-u‖^2))

theorem profile_meas (Λ a r : ℝ) (u : Vel) : Measurable (profile Λ a r u) := by unfold profile; fun_prop

theorem profile_nn {Λ : ℝ} (hΛ : 0 ≤ Λ) (a r : ℝ) (u v : Vel) : 0 ≤ profile Λ a r u v := by unfold profile; positivity

/-- The product of two values of the profile after a collision. -/
theorem profile_product {Λ a r : ℝ} (hΛ : 0 ≤ Λ) (ha : 0 ≤ a) {u v x y : Vel} (hx : ‖v-u‖/4 ≤ ‖x-u‖) (hy : ‖v-u‖/4 ≤ ‖y-u‖)
    (hs : ‖x-u‖^2 + ‖y-u‖^2 ≤ ‖v-u‖^2 + (r/64)^2) :
    Λ/16^8 * (1+‖v-u‖^2)^4 * profile Λ a r u v ≤ profile Λ a r u x * profile Λ a r u y := by
  let R := ‖v-u‖^2
  let X := ‖x-u‖^2
  let Y := ‖y-u‖^2
  have hR : 0 ≤ R := sq_nonneg _
  have hX : R/16 ≤ X := by
    have := pow_le_pow_left₀ (by positivity) hx 2
    calc R/16 = (‖v-u‖/4)^2 := by simp only [R]; ring
      _ ≤ X := this
  have hY : R/16 ≤ Y := by
    have := pow_le_pow_left₀ (by positivity) hy 2
    calc R/16 = (‖v-u‖/4)^2 := by simp only [R]; ring
      _ ≤ Y := this
  have h₁ : ((1+R)/16)^4 ≤ (1+X)^4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  have h₂ : ((1+R)/16)^4 ≤ (1+Y)^4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  have h₃ : Real.exp (-a*(R+(r/64)^2)) ≤ Real.exp (-a*X)*Real.exp (-a*Y) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left hs ha
    change a*(X+Y) ≤ a*(R+(r/64)^2) at this
    linarith
  have h₄ : ((1+R)/16)^4*((1+R)/16)^4*Real.exp (-a*(R+(r/64)^2)) ≤ ((1+X)^4*(1+Y)^4)*(Real.exp (-a*X)*Real.exp (-a*Y)) :=
    mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) h₃ (Real.exp_pos _).le (by positivity)
  have h₅ : Real.exp (a*(r/64)^2)*Real.exp (-a*(R+(r/64)^2)) = Real.exp (-a*R) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hΛ2 : 0 ≤ Λ*Λ*(Real.exp (a*(r/64)^2)*Real.exp (a*(r/64)^2)) := by positivity
  calc Λ/16^8 * (1+R)^4 * (Λ * Real.exp (a*(r/64)^2) * ((1+R)^4 * Real.exp (-a*R))) =
        Λ*Λ*(Real.exp (a*(r/64)^2)*Real.exp (a*(r/64)^2))*(((1+R)/16)^4*((1+R)/16)^4*Real.exp (-a*(R+(r/64)^2))) := by
          rw [← h₅]
          ring
    _ ≤ Λ*Λ*(Real.exp (a*(r/64)^2)*Real.exp (a*(r/64)^2))*(((1+X)^4*(1+Y)^4)*(Real.exp (-a*X)*Real.exp (-a*Y))) := mul_le_mul_of_nonneg_left h₄ hΛ2
    _ = _ := by
          change _ = (Λ * Real.exp (a*(r/64)^2) * ((1+X)^4 * Real.exp (-a*X))) * (Λ * Real.exp (a*(r/64)^2) * ((1+Y)^4 * Real.exp (-a*Y)))
          ring

/-- For a large exponent the profile is small outside of a ball. -/
theorem profile_small {Λ r η : ℝ} (hΛ : 0 < Λ) (hr : 0 < r) (hη : 0 < η) : ∃ a > (0:ℝ), ∀ u v : Vel, r/4 ≤ ‖v-u‖ → profile Λ a r u v ≤ η := by
  let L := Λ*16/(r^2*η)
  have hL : 0 < L := by positivity
  refine ⟨2*(L+4),by positivity,fun u v hv => ?_⟩
  let x := ‖v-u‖^2
  have hx : r^2/16 ≤ x := by
    have := pow_le_pow_left₀ (by positivity) hv 2
    calc r^2/16 = (r/4)^2 := by ring
      _ ≤ x := this
  have hx0 : 0 ≤ x := sq_nonneg _
  have h₁ : (1+x)^4 ≤ Real.exp (4*x) := by
    have h₂ : (1+x)^4 ≤ (Real.exp x)^4 := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) 4
    refine h₂.trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    norm_num
  have h₂ : (r/64)^2 ≤ x/2 := by nlinarith [sq_nonneg r]
  have h₃ : Real.exp (2*(L+4)*(r/64)^2)*((1+x)^4*Real.exp (-(2*(L+4))*x)) ≤ Real.exp (-L*(r^2/16)) := by
    calc _ ≤ Real.exp (2*(L+4)*(x/2))*(Real.exp (4*x)*Real.exp (-(2*(L+4))*x)) := by gcongr
      _ = Real.exp (-L*x) := by
          rw [← Real.exp_add,← Real.exp_add]
          congr 1
          ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have h₄ : Real.exp (-L*(r^2/16)) ≤ η/Λ := by
    have h₅ : L*(r^2/16) = Λ/η := by simp only [L]; field_simp
    have h₆ : Λ/η ≤ Real.exp (L*(r^2/16)) := by rw [h₅]; linarith [Real.add_one_le_exp (Λ/η)]
    rw [show -L*(r^2/16) = -(L*(r^2/16)) by ring,Real.exp_neg]
    calc _ ≤ (Λ/η)⁻¹ := inv_anti₀ (by positivity) h₆
      _ = _ := inv_div _ _
  calc profile Λ (2*(L+4)) r u v = Λ*(Real.exp (2*(L+4)*(r/64)^2)*((1+x)^4*Real.exp (-(2*(L+4))*x))) := by unfold profile; ring
    _ ≤ Λ*(η/Λ) := mul_le_mul_of_nonneg_left (h₃.trans h₄) hΛ.le
    _ = η := by field_simp

end Kinetic.Kac.Floor
end
