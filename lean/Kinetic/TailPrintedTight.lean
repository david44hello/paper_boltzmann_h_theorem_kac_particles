module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.EquilibriumResult
public import Kinetic.KacDens

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed

/-- Proposition 6.2. No energy escapes to infinity. The constants depend only on the kernel, the mass, the energy
and the production over all times. -/
def propTight : Prop :=
  ∀ γ : ℝ, -4 ≤ γ → γ < 0 → ∀ K : Dynamics, Active K → ∀ m > (0:ℝ), ∀ E : ℝ, ∃ ρ₀ > (0:ℝ), ∀ I : ℝ≥0∞, ∃ C : ℝ,
    ∀ f, Global γ K f → mass (f 0) = m → energy (f 0) = E → (∫⁻ t in Ioi (0:ℝ), prodD γ K (f t)) = I →
      ∀ ρ ≥ ρ₀, limsup (fun t => ∫⁻ v in {v : Vel | ρ ≤ ‖v‖}, ENNReal.ofReal (‖v‖^2 * f t v)) atTop ≤ ENNReal.ofReal (C/ρ)

theorem square_exp {s θ : ℝ} (hs : 0 ≤ s) (hθ : 0 < θ) :
    s^2 * Real.exp (-s/(2*θ)) ≤ 32*θ^2 * Real.exp (-s/(2*(2*θ))) := by
  let y := s/(4*θ)
  have hy : 0 ≤ y := by positivity
  have h₁ : y^2 ≤ 2*Real.exp y := by nlinarith [Real.quadratic_le_exp_of_nonneg hy]
  have e₁ : s = 4*θ*y := by simp only [y]; field_simp
  have e₂ : -s/(2*θ) = -y + -y := by rw [e₁]; field_simp; ring
  have e₃ : -s/(2*(2*θ)) = -y := by rw [e₁]; field_simp; ring
  rw [e₂,e₃,Real.exp_add,e₁]
  have h₂ := Real.exp_pos (-y)
  have h₃ : y^2 * Real.exp (-y) ≤ 2 := by
    calc y^2 * Real.exp (-y) ≤ 2*Real.exp y * Real.exp (-y) := mul_le_mul_of_nonneg_right h₁ h₂.le
      _ = 2 := by rw [mul_assoc,← Real.exp_add]; simp
  calc (4*θ*y)^2 * (Real.exp (-y) * Real.exp (-y)) = 16*θ^2*(y^2 * Real.exp (-y)) * Real.exp (-y) := by ring
    _ ≤ 16*θ^2*2 * Real.exp (-y) := by gcongr
    _ = _ := by ring

theorem gauss_wide {m θ : ℝ} (hm : 0 < m) (hθ : 0 < θ) (u v : Vel) :
    ‖v-u‖^4 * maxwellian m u θ v ≤ 96*θ^2*m * maxwellian 1 u (2*θ) v := by
  have hp : (0:ℝ) < 2*Real.pi*θ := by positivity
  have e : (2*Real.pi*(2*θ)) ^ (-3/2:ℝ) = (2:ℝ) ^ (-3/2:ℝ) * (2*Real.pi*θ) ^ (-3/2:ℝ) := by
    rw [← Real.mul_rpow (by norm_num) hp.le]; congr 1; ring
  have h2 : (1:ℝ) ≤ 3 * (2:ℝ) ^ (-3/2:ℝ) := by
    have h₁ : (2:ℝ) ^ (3/2:ℝ) ≤ 3 := by
      have h₂ : ((2:ℝ) ^ (3/2:ℝ))^2 = 8 := by
        rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]; norm_num
      nlinarith [Real.rpow_pos_of_pos (show (0:ℝ) < 2 by norm_num) (3/2:ℝ)]
    have h₃ : (2:ℝ) ^ (-3/2:ℝ) = ((2:ℝ) ^ (3/2:ℝ))⁻¹ := by rw [← Real.rpow_neg (by norm_num)]; norm_num
    have h₄ := Real.rpow_pos_of_pos (show (0:ℝ) < 2 by norm_num) (3/2:ℝ)
    rw [h₃,← div_eq_mul_inv,le_div_iff₀ h₄]
    linarith
  have h₁ := square_exp (sq_nonneg ‖v-u‖) hθ
  have hP := Real.rpow_pos_of_pos hp (-3/2:ℝ)
  unfold maxwellian
  rw [e]
  have hE := (Real.exp_pos (-‖v-u‖^2/(2*(2*θ)))).le
  calc ‖v-u‖^4 * (m * (2*Real.pi*θ) ^ (-3/2:ℝ) * Real.exp (-‖v-u‖^2/(2*θ)))
      = m * (2*Real.pi*θ) ^ (-3/2:ℝ) * ((‖v-u‖^2)^2 * Real.exp (-‖v-u‖^2/(2*θ))) := by ring
    _ ≤ m * (2*Real.pi*θ) ^ (-3/2:ℝ) * (32*θ^2 * Real.exp (-‖v-u‖^2/(2*(2*θ)))) := by gcongr
    _ = 32*θ^2*m * (1 * ((2*Real.pi*θ) ^ (-3/2:ℝ) * Real.exp (-‖v-u‖^2/(2*(2*θ))))) := by ring
    _ ≤ 32*θ^2*m * ((3 * (2:ℝ) ^ (-3/2:ℝ)) * ((2*Real.pi*θ) ^ (-3/2:ℝ) * Real.exp (-‖v-u‖^2/(2*(2*θ))))) := by gcongr
    _ = _ := by ring

theorem maxwell_state_mass (u : Vel) {m θ : ℝ} (hm : 0 < m) (hθ : 0 < θ) : Admissible (maxwellian m u θ) ∧
    mass (maxwellian m u θ) = m := by
  have h : Admissible (maxwellian m u θ) := gaussian_weighted (fun b hb => Tail.gauss_int hb) _ _ hm hθ
  exact ⟨h,(Tail.maxwell_moments u hθ h).1⟩

/-- The fourth moment of a Maxwellian. -/
theorem fourth_moment {m θ : ℝ} (hm : 0 < m) (hθ : 0 < θ) (u : Vel) :
    (∫⁻ v, ENNReal.ofReal (‖v‖^4 * maxwellian m u θ v)) ≤ ENNReal.ofReal (8*m*(96*θ^2 + ‖u‖^4)) := by
  obtain ⟨h₁,h₂⟩ := maxwell_state_mass u hm hθ
  obtain ⟨h₃,h₄,-⟩ := Kac.maxwell_state u (show 0 < 2*θ by positivity)
  have hp (v : Vel) : ‖v‖^4 * maxwellian m u θ v ≤ 768*θ^2*m * maxwellian 1 u (2*θ) v + 8*‖u‖^4 * maxwellian m u θ v := by
    have h₅ : ‖v‖^4 ≤ 8*(‖v-u‖^4+‖u‖^4) := by
      have h₆ : ‖v‖ ≤ ‖v-u‖+‖u‖ := by simpa using norm_add_le (v-u) u
      refine (pow_le_pow_left₀ (norm_nonneg v) h₆ 4).trans ((add_pow_le (norm_nonneg _) (norm_nonneg _) 4).trans (le_of_eq ?_))
      norm_num
    have h₇ := mul_le_mul_of_nonneg_right h₅ (h₁.2.1 v)
    have h₈ := gauss_wide hm hθ u v
    nlinarith
  have i₁ := (h₃.2.2.1.const_mul (768*θ^2*m)).add (h₁.2.2.1.const_mul (8*‖u‖^4))
  have n₁ (v : Vel) : 0 ≤ 768*θ^2*m * maxwellian 1 u (2*θ) v + 8*‖u‖^4 * maxwellian m u θ v :=
    add_nonneg (mul_nonneg (by positivity) (h₃.2.1 v)) (mul_nonneg (by positivity) (h₁.2.1 v))
  refine (lintegral_mono fun v => ENNReal.ofReal_le_ofReal (hp v)).trans ?_
  have := ofReal_integral_eq_lintegral_ofReal i₁ (ae_of_all _ n₁)
  simp only [Pi.add_apply] at this
  rw [← this]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have e := integral_add (h₃.2.2.1.const_mul (768*θ^2*m)) (h₁.2.2.1.const_mul (8*‖u‖^4))
  rw [e,integral_const_mul,integral_const_mul]
  change 768*θ^2*m * mass (maxwellian 1 u (2*θ)) + 8*‖u‖^4 * mass (maxwellian m u θ) = _
  rw [h₄,h₂]
  ring

theorem prop_tight : propTight := by
  intro γ hl hu K hK m hm E
  refine ⟨1,one_pos,fun I => ⟨8*m*(97*(E/m)^2),fun f hf hmass hen _ ρ hρ => ?_⟩⟩
  have hρ0 : 0 < ρ := by linarith
  have hm0 : 0 < mass (f 0) := by rw [hmass]; exact hm
  have hadm (t : ℝ) (ht : 0 ≤ t) : Admissible (f t) := (sol_energy (hf (t+1) (by linarith))).2.2.1 t ⟨ht,by linarith⟩
  obtain ⟨-,-,h₁⟩ := equilibrium_result γ hl hu K hK f hf hm0
  -- the limit and its fourth moment
  let M := associated (f 0)
  let u := (mass (f 0))⁻¹ • momentum (f 0)
  let θ := (energy (f 0)/mass (f 0) - ‖u‖^2)/3
  have hθ : 0 < θ := temperature_pos (hadm 0 le_rfl) hm0
  have eM : M = maxwellian m u θ := by simp only [M,associated,u,θ,hmass]
  obtain ⟨hMa,-⟩ := maxwell_state_mass u hm hθ
  rw [← eM] at hMa
  have hθ' : 3*θ + ‖u‖^2 = E/m := by simp only [θ,hmass,hen]; ring
  have hfour : (∫⁻ v, ENNReal.ofReal (‖v‖^4 * M v)) ≤ ENNReal.ofReal (8*m*(97*(E/m)^2)) := by
    rw [eM]
    refine (fourth_moment hm hθ u).trans (ENNReal.ofReal_le_ofReal ?_)
    have a₁ : 0 ≤ ‖u‖^2 := sq_nonneg _
    have a₂ : θ^2 ≤ (E/m)^2 := pow_le_pow_left₀ hθ.le (by linarith) 2
    have a₃ : ‖u‖^4 ≤ (E/m)^2 := by
      have := pow_le_pow_left₀ a₁ (show ‖u‖^2 ≤ E/m by linarith) 2
      calc ‖u‖^4 = (‖u‖^2)^2 := by ring
        _ ≤ _ := this
    have a₄ : 96*θ^2 + ‖u‖^4 ≤ 97*(E/m)^2 := by linarith
    exact mul_le_mul_of_nonneg_left a₄ (by positivity)
  have htail : (∫⁻ v in {v : Vel | ρ ≤ ‖v‖}, ENNReal.ofReal (‖v‖^2 * M v)) ≤ ENNReal.ofReal (8*m*(97*(E/m)^2)/ρ) := by
    have hS : MeasurableSet {v : Vel | ρ ≤ ‖v‖} := measurableSet_le measurable_const measurable_norm
    have hM0 := hMa.2.1
    calc (∫⁻ v in {v : Vel | ρ ≤ ‖v‖}, ENNReal.ofReal (‖v‖^2 * M v))
        ≤ ∫⁻ v in {v : Vel | ρ ≤ ‖v‖}, ENNReal.ofReal ρ⁻¹ * ENNReal.ofReal (‖v‖^4 * M v) := by
          refine setLIntegral_mono' hS fun v hv => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hv' : ρ ≤ ‖v‖ := hv
          have h₂ : ρ ≤ ‖v‖^2 := by nlinarith
          have h₃ : ‖v‖^2 ≤ ρ⁻¹ * ‖v‖^4 := by
            rw [← div_eq_inv_mul,le_div_iff₀ hρ0]
            nlinarith [sq_nonneg ‖v‖]
          calc ‖v‖^2 * M v ≤ ρ⁻¹ * ‖v‖^4 * M v := mul_le_mul_of_nonneg_right h₃ (hM0 v)
            _ = _ := by ring
      _ = ENNReal.ofReal ρ⁻¹ * ∫⁻ v in {v : Vel | ρ ≤ ‖v‖}, ENNReal.ofReal (‖v‖^4 * M v) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ρ⁻¹ * ENNReal.ofReal (8*m*(97*(E/m)^2)) := by
          gcongr
          exact (setLIntegral_le_lintegral _ _).trans hfour
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  -- the distance from the limit
  have hle : ∀ᶠ t in atTop, (∫⁻ v in {v : Vel | ρ ≤ ‖v‖}, ENNReal.ofReal (‖v‖^2 * f t v)) ≤
      ENNReal.ofReal (8*m*(97*(E/m)^2)/ρ) + ENNReal.ofReal (L1error (f t) M true) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have hft := hadm t ht
    have hdm : Measurable fun v => (1+‖v‖^2) * |f t v - M v| :=
      (by fun_prop : Measurable fun v : Vel => 1+‖v‖^2).mul (hft.1.sub hMa.1).abs
    have hdi : Integrable fun v => (1+‖v‖^2) * |f t v - M v| := by
      refine ((hft.2.2.1.add hft.2.2.2).add (hMa.2.2.1.add hMa.2.2.2)).mono' hdm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
      have a₁ := hft.2.1 v
      have a₂ := hMa.2.1 v
      rw [Real.norm_of_nonneg (by positivity)]
      have a₃ : |f t v - M v| ≤ f t v + M v := abs_le.mpr ⟨by linarith,by linarith⟩
      have := mul_le_mul_of_nonneg_left a₃ (show 0 ≤ 1+‖v‖^2 by positivity)
      simp only [Pi.add_apply]
      linarith
    have e : ENNReal.ofReal (L1error (f t) M true) = ∫⁻ v, ENNReal.ofReal ((1+‖v‖^2) * |f t v - M v|) := by
      have : L1error (f t) M true = ∫ v, (1+‖v‖^2) * |f t v - M v| := by simp [L1error]
      rw [this]
      exact ofReal_integral_eq_lintegral_ofReal hdi (ae_of_all _ fun v => by positivity)
    rw [e]
    refine le_trans ?_ (add_le_add htail (setLIntegral_le_lintegral {v : Vel | ρ ≤ ‖v‖} _))
    rw [← lintegral_add_right _ hdm.ennreal_ofReal]
    refine lintegral_mono fun v => ?_
    have a₂ := hMa.2.1 v
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a₃ := le_abs_self (f t v - M v)
    have a₄ := abs_nonneg (f t v - M v)
    nlinarith [sq_nonneg ‖v‖,mul_le_mul_of_nonneg_left a₃ (sq_nonneg ‖v‖)]
  have hlim : Tendsto (fun t => ENNReal.ofReal (8*m*(97*(E/m)^2)/ρ) + ENNReal.ofReal (L1error (f t) M true)) atTop
      (𝓝 (ENNReal.ofReal (8*m*(97*(E/m)^2)/ρ))) := by
    have h₂ := (ENNReal.continuous_ofReal.tendsto _).comp h₁
    rw [ENNReal.ofReal_zero] at h₂
    simpa using (tendsto_const_nhds (x := ENNReal.ofReal (8*m*(97*(E/m)^2)/ρ))).add h₂
  calc _ ≤ limsup (fun t => ENNReal.ofReal (8*m*(97*(E/m)^2)/ρ) + ENNReal.ofReal (L1error (f t) M true)) atTop :=
        limsup_le_limsup hle
    _ = _ := hlim.limsup_eq

end Kinetic.Printed
end
