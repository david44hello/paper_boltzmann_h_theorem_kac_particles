module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Equilibrium

@[expose] public section
noncomputable section
open MeasureTheory Filter Set InformationTheory
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Tail

open Weak

/-- The energy with respect to a velocity. -/
def around (u : Vel) (f : Density) : ℝ := ∫ v, ‖v-u‖^2 * f v

theorem around_point (u v : Vel) : ‖v-u‖^2 = ‖v‖^2 - 2 * innerSL ℝ u v + ‖u‖^2 := by
  rw [norm_sub_sq_real,innerSL_apply_apply,real_inner_comm]

theorem around_int (u : Vel) {f : Density} (hf : Admissible f) : Integrable (fun v => ‖v-u‖^2 * f v) ∧
    around u f = energy f - 2 * innerSL ℝ u (momentum f) + ‖u‖^2 * mass f := by
  obtain ⟨h₁,h₂⟩ := linear_moment hf (innerSL ℝ u)
  have i₁ : Integrable (fun v => ‖v‖^2 * f v - 2 * (innerSL ℝ u v * f v)) := hf.2.2.2.sub (h₁.const_mul 2)
  have i₂ : Integrable (fun v => ‖u‖^2 * f v) := hf.2.2.1.const_mul _
  have e : (fun v => ‖v-u‖^2 * f v) =
      fun v => (‖v‖^2 * f v - 2 * (innerSL ℝ u v * f v)) + ‖u‖^2 * f v := by
    ext v
    rw [around_point]
    ring
  refine ⟨by rw [e]; exact i₁.add i₂,?_⟩
  unfold around
  rw [e,integral_add i₁ i₂,integral_sub hf.2.2.2 (h₁.const_mul 2),integral_const_mul,integral_const_mul,h₂]
  rfl

theorem around_same (u : Vel) {f g : Density} (hf : Admissible f) (hg : Admissible g) (h : SameMoments f g) :
    around u f = around u g := by
  rw [(around_int u hf).2,(around_int u hg).2,h.1,h.2.1,h.2.2]

theorem maxwell_pos {m θ : ℝ} (u : Vel) (hm : 0 < m) (hθ : 0 < θ) (v : Vel) : 0 < maxwellian m u θ v := by
  unfold maxwellian
  positivity

theorem maxwell_log {m θ : ℝ} (u : Vel) (hm : 0 < m) (hθ : 0 < θ) (v : Vel) :
    Real.log (maxwellian m u θ v) = Real.log (m * (2 * Real.pi * θ) ^ (-3/2 : ℝ)) - ‖v-u‖^2/(2*θ) := by
  unfold maxwellian
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp]
  ring

/-- Among the states with the same mass and at most the same energy around the mean velocity the
Maxwellian alone has the smallest entropy. -/
theorem gibbs_state {m θ : ℝ} (u : Vel) (hm : 0 < m) (hθ : 0 < θ) (hM : Admissible (maxwellian m u θ))
    {h : Density} (hh : Admissible h) (hi : EntropyFinite h) (h₁ : mass h = mass (maxwellian m u θ))
    (h₂ : around u h ≤ around u (maxwellian m u θ)) (h₃ : entropy h ≤ entropy (maxwellian m u θ)) :
    EntropyFinite (maxwellian m u θ) ∧ h =ᵐ[volume] maxwellian m u θ := by
  let w := maxwellian m u θ
  let c := Real.log (m * (2 * Real.pi * θ) ^ (-3/2 : ℝ))
  have hlog (v) : Real.log (w v) = c - ‖v-u‖^2/(2*θ) := maxwell_log u hm hθ v
  have key {k : Density} (hk : Admissible k) : Integrable (fun v => k v * Real.log (w v)) ∧
      (∫ v, k v * Real.log (w v)) = c * mass k - around u k/(2*θ) := by
    have i₁ := hk.2.2.1.const_mul c
    have i₂ := (around_int u hk).1.div_const (2*θ)
    have e : (fun v => k v * Real.log (w v)) = fun v => c * k v - ‖v-u‖^2 * k v/(2*θ) := by
      ext v
      rw [hlog]
      ring
    rw [e]
    refine ⟨i₁.sub i₂,?_⟩
    rw [integral_sub i₁ i₂,integral_const_mul,integral_div]
    rfl
  refine ⟨(key hM).1,?_⟩
  have hw (v) : 0 < w v := maxwell_pos u hm hθ v
  obtain ⟨i₁,e₁⟩ := key hh
  have e₂ : entropy w = c * mass w - around u w/(2*θ) := (key hM).2
  let G (v : Vel) := w v * klFun (h v / w v)
  have hG0 (v) : 0 ≤ G v := mul_nonneg (hw v).le (klFun_nonneg (div_nonneg (hh.2.1 v) (hw v).le))
  have hG : G = fun v => (h v * Real.log (h v) - h v * Real.log (w v)) + (w v - h v) := by
    ext v
    simp only [G]
    rw [scaled_kl (hw v) (hh.2.1 v)]
    ring
  have i₂ : Integrable (fun v => h v * Real.log (h v) - h v * Real.log (w v)) := hi.sub i₁
  have i₃ : Integrable (fun v => w v - h v) := hM.2.2.1.sub hh.2.2.1
  have hGi : Integrable G := by rw [hG]; exact i₂.add i₃
  have e₃ : (∫ v, G v) = entropy h - (c * mass h - around u h/(2*θ)) + (mass w - mass h) := by
    rw [hG,integral_add i₂ i₃,integral_sub hi i₁,e₁,integral_sub hM.2.2.1 hh.2.2.1]
    rfl
  have h₄ : around u h/(2*θ) ≤ around u w/(2*θ) := div_le_div_of_nonneg_right h₂ (by positivity)
  have h₅ : (∫ v, G v) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hG0)
    rw [e₃]
    change mass h = mass w at h₁
    change entropy h ≤ entropy w at h₃
    rw [h₁]
    linarith
  have h₆ := (integral_eq_zero_iff_of_nonneg hG0 hGi).mp h₅
  filter_upwards [h₆] with v hv
  have h₇ : klFun (h v / w v) = 0 := (mul_eq_zero.mp hv).resolve_left (hw v).ne'
  rw [klFun_eq_zero_iff (div_nonneg (hh.2.1 v) (hw v).le)] at h₇
  exact (div_eq_one_iff_eq (hw v).ne').mp h₇

/-- The associated Maxwellian has the moments of the state. -/
theorem associated_same {f : Density} (hf : Admissible f) (hm : 0 < mass f)
    (h : Admissible (associated f)) : SameMoments (associated f) f := by
  have hθ := temperature_pos hf hm
  obtain ⟨h₁,h₂,h₃⟩ := maxwell_moments ((mass f)⁻¹ • momentum f) hθ h
  refine ⟨h₁,?_,?_⟩
  · refine h₂.trans ?_
    rw [smul_smul,mul_inv_cancel₀ hm.ne',one_smul]
  · refine h₃.trans ?_
    field_simp
    ring

/-- The energy around a velocity does not increase in a weak limit. -/
theorem around_lower (u : Vel) {g : ℕ → Density} {h : Density} (hg : ∀ n, Admissible (g n))
    (hh : Admissible h) (hw : WeakL1 g h) {C : ℝ}
    (hC : ∀ ε > 0, ∀ᶠ n in atTop, around u (g n) ≤ C + ε) : around u h ≤ C := by
  let ψ (N : ℕ) (v : Vel) := min (‖v-u‖^2) N
  have hψm (N) : Measurable (ψ N) := by unfold ψ; fun_prop
  have hψ0 (N v) : 0 ≤ ψ N v := le_min (sq_nonneg _) (Nat.cast_nonneg N)
  have hψb (N v) : |ψ N v| ≤ N := by rw [abs_of_nonneg (hψ0 N v)]; exact min_le_right _ _
  have h₁ (N : ℕ) : (∫ v, ψ N v * h v) ≤ C := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine le_of_tendsto (hw (ψ N) (hψm N) ⟨N,hψb N⟩) ?_
    filter_upwards [hC ε hε] with n hn
    refine (integral_mono (bounded_int (hg n).2.2.1 (hψm N) (hψb N)) (around_int u (hg n)).1 fun v => ?_).trans hn
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) ((hg n).2.1 v)
  have h₂ : Tendsto (fun N => ∫ v, ψ N v * h v) atTop (𝓝 (around u h)) := by
    refine tendsto_integral_of_dominated_convergence (fun v => ‖v-u‖^2 * h v)
      (fun N => ((hψm N).mul hh.1).aestronglyMeasurable) (around_int u hh).1 (fun N => ae_of_all _ fun v => ?_)
      (ae_of_all _ fun v => ?_)
    · rw [Real.norm_of_nonneg (mul_nonneg (hψ0 N v) (hh.2.1 v))]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hh.2.1 v)
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨K,hK⟩ := exists_nat_ge (‖v-u‖^2)
      filter_upwards [eventually_ge_atTop K] with N hN
      simp only [ψ]
      rw [min_eq_left (hK.trans (by exact_mod_cast hN))]
  exact le_of_tendsto' h₂ h₁

end Tail

end Kinetic
end
