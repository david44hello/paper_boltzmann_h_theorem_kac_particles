module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailPrintedMean
public import Kinetic.TailStep

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed
open Tail Graze Weak

variable {γ A K R M : ℝ} {u : Density}

/-- Integration of a bound for pairs that is a sum over the two orders of the particles. -/
theorem pair_weights (hu : Admissible u) (hM : mass u + energy u ≤ M)
    {m ρ δ ε η : ℝ} (hm : 0 < m) (hmu : m ≤ mass u) (hρ : 0 < ρ) (hr : 2*M ≤ m*ρ^2)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hη : 0 ≤ η) {g g' : Vel → ℝ} (hg0 : ∀ v, 0 ≤ g v) (hg0' : ∀ v, 0 ≤ g' v)
    (ha : Integrable fun v => g v * u v) (ha' : Integrable fun v => g' v * u v) {Φ : Pair → ℝ}
    (hi : Integrable fun p : Pair => Φ p * binaryDensity u p)
    (h : ∀ v w : Vel, v ≠ w → Φ ((1/2:ℝ) • (v+w),v-w) ≤
      ((1+‖w‖^2) * (δ * g v + ε * (1+‖v‖^2)) - η * (g' v * (if ‖w‖ ≤ ρ then 1 else 0))) +
      ((1+‖v‖^2) * (δ * g w + ε * (1+‖w‖^2)) - η * (g' w * (if ‖v‖ ≤ ρ then 1 else 0)))) :
    (∫ p : Pair, Φ p * binaryDensity u p) ≤
      2*M*δ * (∫ v, g v * u v) - η*m * (∫ v, g' v * u v) + 2*M^2*ε := by
  let U (v w : Vel) : ℝ := (1+‖w‖^2) * (δ * g v + ε * (1+‖v‖^2)) -
    η * (g' v * (if ‖w‖ ≤ ρ then 1 else 0))
  have hsm : Measurable (fun v : Vel => if ‖v‖ ≤ ρ then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_const measurable_const
  let a (v : Vel) := g v * u v
  let a' (v : Vel) := g' v * u v
  let b (v : Vel) := (1+‖v‖^2) * u v
  have hac : Integrable a := ha
  have hac' : Integrable a' := ha'
  let s (v : Vel) := (if ‖v‖ ≤ ρ then (1:ℝ) else 0) * u v
  have hb : Integrable b := moment_int hu
  have hs : Integrable s := bounded_int hu.2.2.1 hsm (C := 1) fun v => by split_ifs <;> simp
  have e₁ (z : Pair) : U z.1 z.2 * (u z.1 * u z.2) =
      δ * (a z.1 * b z.2) + ε * (b z.1 * b z.2) - η * (a' z.1 * s z.2) := by
    simp only [U,a,a',b,s]
    ring
  have i₁ : Integrable (fun z : Vel × Vel => δ * (a z.1 * b z.2) + ε * (b z.1 * b z.2) -
      η * (a' z.1 * s z.2)) ((volume : Measure Vel).prod volume) :=
    (((hac.mul_prod hb).const_mul δ).add ((hb.mul_prod hb).const_mul ε)).sub ((hac'.mul_prod hs).const_mul η)
  have hB : (∫ v, b v) ≤ M := (moment_total hu).trans_le hM
  have hB0 : 0 ≤ ∫ v, b v := integral_nonneg fun v => mul_nonneg (by positivity) (hu.2.1 v)
  have hS : m/2 ≤ ∫ v, s v := slow_mass hu hm hmu hM hρ hr
  have hY0 : 0 ≤ ∫ v, a v := integral_nonneg fun v => mul_nonneg (hg0 v) (hu.2.1 v)
  have hY0' : 0 ≤ ∫ v, a' v := integral_nonneg fun v => mul_nonneg (hg0' v) (hu.2.1 v)
  have hI : (∫ z : Vel × Vel, δ * (a z.1 * b z.2) + ε * (b z.1 * b z.2) - η * (a' z.1 * s z.2)
      ∂((volume : Measure Vel).prod volume)) ≤ M*δ*(∫ v, a v) - η*m/2*(∫ v, a' v) + M^2*ε := by
    have k₁ := integral_sub (((hac.mul_prod hb).const_mul δ).add ((hb.mul_prod hb).const_mul ε))
      ((hac'.mul_prod hs).const_mul η)
    have k₂ := integral_add ((hac.mul_prod hb).const_mul δ) ((hb.mul_prod hb).const_mul ε)
    simp only [Pi.add_apply] at k₁
    rw [k₁,k₂,integral_const_mul,integral_const_mul,integral_const_mul,integral_prod_mul,
      integral_prod_mul,integral_prod_mul]
    have t₁ : δ * ((∫ v, a v) * ∫ v, b v) ≤ δ * ((∫ v, a v) * M) := by gcongr
    have t₂ : ε * ((∫ v, b v) * ∫ v, b v) ≤ ε * (M * M) := by gcongr; exact hB0.trans hB
    have t₃ : η * ((∫ v, a' v) * (m/2)) ≤ η * ((∫ v, a' v) * ∫ v, s v) := by gcongr
    linarith
  have i₂ : Integrable (fun z : Vel × Vel => U z.2 z.1 * (u z.2 * u z.1))
      ((volume : Measure Vel).prod volume) := by
    have := i₁.swap
    refine this.congr (ae_of_all _ fun z => ?_)
    exact (e₁ z.swap).symm
  have hI₂ : (∫ z : Vel × Vel, U z.2 z.1 * (u z.2 * u z.1) ∂((volume : Measure Vel).prod volume)) =
      ∫ z : Vel × Vel, δ * (a z.1 * b z.2) + ε * (b z.1 * b z.2) - η * (a' z.1 * s z.2)
      ∂((volume : Measure Vel).prod volume) := by
    have := integral_prod_swap (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel))
      (fun z : Vel × Vel => U z.1 z.2 * (u z.1 * u z.2))
    simp only [e₁] at this
    rw [← this]
    exact integral_congr_ae (ae_of_all _ fun z => e₁ z.swap)
  have e₂ (z : Pair) : velocityEquiv.symm z = ((1/2:ℝ) • (z.1+z.2),z.1-z.2) := by
    refine velocityEquiv.symm_apply_eq.mpr ?_
    apply Prod.ext
    · change z.1 = (1/2:ℝ) • (z.1+z.2) + (1/2:ℝ) • (z.1-z.2)
      module
    · change z.2 = (1/2:ℝ) • (z.1+z.2) - (1/2:ℝ) • (z.1-z.2)
      module
  rw [binary_velocity]
  have hi' : Integrable (fun z : Pair => Φ (velocityEquiv.symm z) * (u z.1 * u z.2)) := by
    have h₁ := (coordinate_volume.symm velocityEquiv).integrable_comp_of_integrable hi
    refine h₁.congr (ae_of_all _ fun z => ?_)
    change Φ (velocityEquiv.symm z) * binaryDensity u (velocityEquiv.symm z) = _
    have : binaryDensity u (velocityEquiv.symm z) = u z.1 * u z.2 := by
      have h₂ : velocityEquiv (velocityEquiv.symm z) = z := velocityEquiv.apply_symm_apply z
      have h₃ : binaryDensity u (velocityEquiv.symm z) =
          u (velocityEquiv (velocityEquiv.symm z)).1 * u (velocityEquiv (velocityEquiv.symm z)).2 := rfl
      rw [h₃,h₂]
    rw [this]
  have hne : ∀ᵐ z : Pair, z.1 ≠ z.2 := by
    have h₁ : ∀ᵐ p : Pair, 0 < ‖p.2‖ := pair_norm_pos
    have h₂ := (coordinate_volume.symm velocityEquiv).quasiMeasurePreserving.ae h₁
    filter_upwards [h₂] with z hz
    rw [e₂,norm_pos_iff,sub_ne_zero] at hz
    exact hz
  have hle : (∫ z : Pair, Φ (velocityEquiv.symm z) * (u z.1 * u z.2)) ≤
      ∫ z : Vel × Vel, (δ * (a z.1 * b z.2) + ε * (b z.1 * b z.2) - η * (a' z.1 * s z.2)) +
        U z.2 z.1 * (u z.2 * u z.1) ∂((volume : Measure Vel).prod volume) := by
    refine integral_mono_ae hi' (i₁.add i₂) ?_
    filter_upwards [hne] with z hz
    have h₁ := mul_le_mul_of_nonneg_right (h z.1 z.2 hz) (mul_nonneg (hu.2.1 z.1) (hu.2.1 z.2))
    rw [e₂,← e₁]
    refine h₁.trans (le_of_eq ?_)
    simp only [U]
    ring
  rw [integral_add i₁ i₂,hI₂] at hle
  linarith


/-- The bound for one pair at large relative velocities, with the faster particle first. -/
theorem far_one_pair (hl : -4 ≤ γ) (hg : γ < 0) (hK : 1 ≤ K) (hA : 4*K ≤ A) (hR : A ≤ R) {ρ x y r ζ T Λ Λ' S S' κ N : ℝ}
    (hρ0 : 0 < ρ) (hρ : 2^33*ρ ≤ A) (hy : 0 ≤ y) (hyx : y ≤ x) (h₁ : x-y ≤ r) (h₂ : r ≤ x+y) (hr0 : 0 < r)
    (z₀ : 0 ≤ ζ) (z₁ : ζ ≤ 1) (z₂ : r ≤ K → ζ = 0) (z₃ : 2*K ≤ r → x^2 ≤ N → y ≤ ρ → ζ = 1)
    (hΛ0 : 0 ≤ Λ') (hΛ : Λ' ≤ Λ) (hS0 : 0 ≤ S') (hS : S' ≤ S) (hκ : 0 ≤ κ) (hlow : S*(x^2*κ) ≤ 320*Λ)
    (hup : Λ ≤ S*(x^2*(x^2/R^2)^5)) (a₁ : T ≤ 2^15*Λ') (a₂ : y ≤ 1/2^33*min x R → T ≤ -(Λ'/2^27))
    (a₃ : r ≤ x/2 → T ≤ 2^24*S'*(r^2*κ)) :
    ζ*(r^γ*T) ≤ (1+y^2)*((2^86/A^2+2^35/K^2)*(if A ≤ x then x^γ*Λ else 0) + 2^15*S*A^12/R^10*(1+x^2)) -
      1/2^31*((if A ≤ x ∧ x^2 ≤ N then x^γ*Λ' else 0)*(if y ≤ ρ then 1 else 0)) := by
  have hK0 : 0 < K := by linarith
  have hA0 : 0 < A := by linarith
  have hR0 : 0 < R := by linarith
  have hx0 : 0 ≤ x := hy.trans hyx
  have hS0' : 0 ≤ S := hS0.trans hS
  have hΛ0' : 0 ≤ Λ := hΛ0.trans hΛ
  have hrγ : 0 ≤ r^γ := Real.rpow_nonneg hr0.le _
  have hxγ : 0 ≤ x^γ := Real.rpow_nonneg hx0 _
  have hρA : ρ ≤ A/4 := by norm_num at hρ; linarith
  have hε : 0 ≤ 2^15*S*A^12/R^10 := by positivity
  have hδ : 0 ≤ 2^86/A^2+2^35/K^2 := by positivity
  have hrest : 0 ≤ (1+y^2)*((2^86/A^2+2^35/K^2)*(if A ≤ x then x^γ*Λ else 0) + 2^15*S*A^12/R^10*(1+x^2)) := by
    have : 0 ≤ (if A ≤ x then x^γ*Λ else 0) := by split_ifs <;> positivity
    positivity
  rcases le_or_gt r K with hrK | hrK
  · rw [z₂ hrK,zero_mul]
    have hno : (if A ≤ x ∧ x^2 ≤ N then x^γ*Λ' else 0)*(if y ≤ ρ then (1:ℝ) else 0) = 0 := by
      by_cases a : A ≤ x
      · rw [if_neg (show ¬ y ≤ ρ from fun b => by linarith),mul_zero]
      · rw [if_neg (fun h => a h.1),zero_mul]
    rw [hno,mul_zero,sub_zero]
    exact hrest
  have hrone : r^γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hK.trans hrK.le) hg.le
  have up {b : ℝ} (hb : T ≤ b) (hb0 : 0 ≤ b) : ζ*(r^γ*T) ≤ r^γ*b := by
    calc ζ*(r^γ*T) ≤ ζ*(r^γ*b) := by gcongr
      _ ≤ 1*(r^γ*b) := by gcongr
      _ = _ := one_mul _
  rcases lt_or_ge x A with hxA | hxA
  · rw [if_neg (not_le.mpr hxA),if_neg (fun h => absurd h.1 (not_le.mpr hxA)),zero_mul,mul_zero,mul_zero,sub_zero,zero_add]
    have b₁ : 2^15*Λ' ≤ 2^15*S*A^12/R^10 := by
      have : x^2*(x^2/R^2)^5 ≤ A^2*(A^2/R^2)^5 := by gcongr
      calc 2^15*Λ' ≤ 2^15*(S*(A^2*(A^2/R^2)^5)) := by
            have := hΛ.trans (hup.trans (mul_le_mul_of_nonneg_left this hS0'))
            linarith
        _ = _ := by field_simp
    have b₂ := up (a₁.trans b₁) hε
    have b₃ : r^γ*(2^15*S*A^12/R^10) ≤ 1*(2^15*S*A^12/R^10) := mul_le_mul_of_nonneg_right hrone hε
    nlinarith [mul_nonneg hε (sq_nonneg x),mul_nonneg hε (sq_nonneg y),mul_nonneg (mul_nonneg hε (sq_nonneg x)) (sq_nonneg y)]
  have hx1 : 0 < x := hA0.trans_le hxA
  rw [if_pos hxA] at hrest ⊢
  have hQ0 : 0 ≤ x^γ*Λ := mul_nonneg hxγ hΛ0'
  have hmin : A ≤ min x R := le_min hxA hR
  by_cases hyc : y ≤ 1/2^33*min x R
  · -- a slow partner
    have hT := a₂ hyc
    have hT0 : T ≤ 0 := hT.trans (by have : 0 ≤ Λ'/2^27 := by positivity
                                     linarith)
    by_cases hc : x^2 ≤ N ∧ y ≤ ρ
    · rw [if_pos ⟨hxA,hc.1⟩,if_pos hc.2,mul_one]
      have hrx : x/2 ≤ r := by linarith [hc.2]
      have hζ := z₃ (by linarith) hc.1 hc.2
      have hp := power_twice hl hg hx1 hr0 (by linarith)
      rw [hζ,one_mul]
      have b₁ : r^γ*T ≤ x^γ/16*T := mul_le_mul_of_nonpos_right hp hT0
      have b₂ : x^γ/16*T ≤ x^γ/16*(-(Λ'/2^27)) := by gcongr
      have b₃ : x^γ/16*(-(Λ'/2^27)) = -(1/2^31*(x^γ*Λ')) := by ring
      linarith
    · have hz : (if A ≤ x ∧ x^2 ≤ N then x^γ*Λ' else 0)*(if y ≤ ρ then (1:ℝ) else 0) = 0 := by
        by_cases h1 : x^2 ≤ N
        · rw [if_neg (fun h => hc ⟨h1,h⟩),mul_zero]
        · rw [if_neg (fun h => h1 h.2),zero_mul]
      rw [hz,mul_zero,sub_zero]
      exact (mul_nonpos_of_nonneg_of_nonpos z₀ (mul_nonpos_of_nonneg_of_nonpos hrγ hT0)).trans hrest
  · -- the other partners are few
    have hyA : A/2^33 ≤ y := by
      have : 1/2^33*A ≤ 1/2^33*min x R := mul_le_mul_of_nonneg_left hmin (by norm_num)
      have := not_le.mp hyc
      linarith
    have hny : ¬ y ≤ ρ := fun h => hyc (h.trans (by
      have : 1/2^33*A ≤ 1/2^33*min x R := mul_le_mul_of_nonneg_left hmin (by norm_num)
      norm_num at hρ this ⊢
      linarith))
    rw [if_neg hny,mul_zero,mul_zero,sub_zero]
    have hone : 1 ≤ 2^66/A^2*y^2 := by
      have := pow_le_pow_left₀ (by positivity) hyA 2
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      norm_num at this ⊢
      linarith
    have hfin {c : ℝ} (hc : c ≤ 2^86/A^2+2^35/K^2) (hb : ζ*(r^γ*T) ≤ c*y^2*(x^γ*Λ)) :
        ζ*(r^γ*T) ≤ (1+y^2)*((2^86/A^2+2^35/K^2)*(x^γ*Λ) + 2^15*S*A^12/R^10*(1+x^2)) := by
      have b₁ : c*y^2*(x^γ*Λ) ≤ (2^86/A^2+2^35/K^2)*y^2*(x^γ*Λ) := by gcongr
      have b₂ : 0 ≤ (2^86/A^2+2^35/K^2)*(x^γ*Λ) := by positivity
      have b₃ : 0 ≤ (1+y^2)*(2^15*S*A^12/R^10*(1+x^2)) := by positivity
      linarith
    rcases le_total (x/2) r with hr2 | hr2
    · have hp := power_half hl hg hx1 hr2
      refine hfin (c := 2^85/A^2) ?_ ?_
      · have h3 : 0 ≤ 2^35/K^2 := by positivity
        have h4 : 2^85/A^2 ≤ 2^86/A^2 := by gcongr <;> norm_num
        linarith
      · refine (up (a₁.trans (mul_le_mul_of_nonneg_left hΛ (by norm_num))) (by positivity)).trans ?_
        calc r^γ*(2^15*Λ) ≤ 16*x^γ*(2^15*Λ) := by gcongr
          _ = 2^19*(x^γ*Λ)*1 := by ring
          _ ≤ 2^19*(x^γ*Λ)*(2^66/A^2*y^2) := by gcongr
          _ = _ := by ring
    · have hT := a₃ hr2
      have hy2 : x^2 ≤ 4*y^2 := by nlinarith
      have hpc := power_comparison hl hK hrK.le (show r ≤ x by linarith)
      refine hfin (c := 2^35*(1/K^2+1/A^2)) ?_ ?_
      · have h3 : 0 ≤ 1/A^2 := by positivity
        have e : 2^86/A^2+2^35/K^2 - 2^35*(1/K^2+1/A^2) = (2^86-2^35)*(1/A^2) := by ring
        have : 0 ≤ (2^86-2^35)*(1/A^2) := mul_nonneg (by norm_num) h3
        linarith
      · refine (up hT (by positivity)).trans ?_
        have b₁ : x^4/K^2 + x^2 ≤ (1/K^2+1/A^2)*x^2*(4*y^2) := by
          have h5 : x^2 ≤ 1/A^2*x^2*x^2 := by
            have h6 : 1 ≤ 1/A^2*x^2 := by
              rw [one_div_mul_eq_div,le_div_iff₀ (by positivity),one_mul]
              exact pow_le_pow_left₀ hA0.le hxA 2
            nlinarith [sq_nonneg x]
          calc x^4/K^2 + x^2 ≤ x^4/K^2 + 1/A^2*x^2*x^2 := by linarith
            _ = (1/K^2+1/A^2)*x^2*x^2 := by ring
            _ ≤ _ := by gcongr
        calc r^γ*(2^24*S'*(r^2*κ)) = 2^24*S'*κ*(r^γ*r^2) := by ring
          _ ≤ 2^24*S*κ*(x^γ*((1/K^2+1/A^2)*x^2*(4*y^2))) := by
              have := hpc.trans (mul_le_mul_of_nonneg_left b₁ hxγ)
              gcongr
          _ = 2^26*(1/K^2+1/A^2)*y^2*x^γ*(S*(x^2*κ)) := by ring
          _ ≤ 2^26*(1/K^2+1/A^2)*y^2*x^γ*(320*Λ) := by gcongr
          _ ≤ 2^35*(1/K^2+1/A^2)*y^2*(x^γ*Λ) := by
              have : 0 ≤ (1/K^2+1/A^2)*y^2*(x^γ*Λ) := by positivity
              nlinarith

end Kinetic.Printed
end
