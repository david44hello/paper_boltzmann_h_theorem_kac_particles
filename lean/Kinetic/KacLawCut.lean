module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacWeakTime

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
open Weak

variable {γ : ℝ} {b : ℝ → ℝ} {f : Density}

/-- The bounded kernel of the calm collisions, tested with one function. -/
def quiet (γ : ℝ) (b : ℝ → ℝ) (M : ℕ) (f : Density) (z : Collision) : ℝ :=
  (lull γ b M).indicator (fun _ => 1) z * rateAt (power γ b) z * jump f z

/-- The mean of the bounded kernel over the angles. -/
def tone (γ : ℝ) (b : ℝ → ℝ) (M : ℕ) (f : Density) (p : Pair) : ℝ := ∫ σ, quiet γ b M f (p,σ) ∂sphereLaw

/-- The right side of the weak equation for the calm collisions. -/
def slow (γ : ℝ) (b : ℝ → ℝ) (M : ℕ) (f : Density) (μ : Cloud) : ℝ := pairMean (tone γ b M f) μ / 2

theorem calm_rate (M : ℕ) (z : Collision) :
    0 ≤ (lull γ b M).indicator (fun _ => 1) z * rateAt (power γ b) z ∧
      (lull γ b M).indicator (fun _ => 1) z * rateAt (power γ b) z ≤ (M:ℝ)^2 := by
  refine ⟨mul_nonneg (ind_nn _ _) (rate_nonneg _ _ _),?_⟩
  by_cases hz : z ∈ lull γ b M
  · rw [indicator_of_mem hz,one_mul,sq]
    exact mul_le_mul hz.1 hz.2 (le_max_left _ _) (Nat.cast_nonneg M)
  · rw [indicator_of_notMem hz,zero_mul]
    positivity

theorem jump_bound {A : ℝ} (hA : ∀ v, |f v| ≤ A) (z : Collision) : |jump f z| ≤ 4*A := by
  have k (x y c d : Vel) : |f x + f y - (f c + f d)| ≤ 4*A := by
    have h₁ := abs_le.mp (hA x)
    have h₂ := abs_le.mp (hA y)
    have h₃ := abs_le.mp (hA c)
    have h₄ := abs_le.mp (hA d)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact k _ _ _ _

theorem quiet_bound (γ : ℝ) (b : ℝ → ℝ) (M : ℕ) {A : ℝ} (hA : ∀ v, |f v| ≤ A) (z : Collision) :
    |quiet γ b M f z| ≤ (M:ℝ)^2 * (4*A) := by
  rw [quiet,abs_mul,abs_of_nonneg (calm_rate M z).1]
  exact mul_le_mul (calm_rate M z).2 (jump_bound hA z) (abs_nonneg _) (by positivity)

theorem quiet_meas (γ : ℝ) (hb : Measurable b) (hf : IsTest f) (M : ℕ) : Measurable (quiet γ b M f) :=
  ((measurable_const.indicator (lull_meas hb M)).mul (rate_meas hb)).mul (Transport.jump_meas hf)

theorem quiet_reverse (M : ℕ) (z : Collision) : quiet γ b M f (reverseCollision z) = -quiet γ b M f z := by
  have h₁ : (lull γ b M).indicator (fun _ => (1:ℝ)) (reverseCollision z) =
      (lull γ b M).indicator (fun _ => (1:ℝ)) z := by
    by_cases hz : z ∈ lull γ b M
    · rw [indicator_of_mem hz,indicator_of_mem ((calm_reverse M z).mpr hz)]
    · rw [indicator_of_notMem hz,indicator_of_notMem (fun h' => hz ((calm_reverse M z).mp h'))]
  have er (p) : rateAt (power γ b) p = ‖p.1.2‖^γ * max 0 (b (impact p)) := rfl
  have hn : ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ := norm_direction_scaled _ _
  rw [quiet,quiet,h₁,er,er,hn,reverse_angle,reverse_jump]
  ring

theorem tone_meas (γ : ℝ) (hb : Measurable b) (hf : IsTest f) (M : ℕ) : Measurable (tone γ b M f) := by
  haveI := sphere_prob
  exact ((quiet_meas γ hb hf M).stronglyMeasurable.integral_prod_right' (ν := sphereLaw)).measurable

theorem tone_bound (γ : ℝ) (b : ℝ → ℝ) (M : ℕ) {A : ℝ} (hA : ∀ v, |f v| ≤ A) (p : Pair) :
    |tone γ b M f p| ≤ (M:ℝ)^2 * (4*A) := by
  haveI := sphere_prob
  have := norm_integral_le_of_norm_le_const (μ := sphereLaw) (f := fun σ => quiet γ b M f (p,σ))
    (C := (M:ℝ)^2 * (4*A)) (ae_of_all _ fun σ => by rw [Real.norm_eq_abs]; exact quiet_bound γ b M hA _)
  rw [Real.norm_eq_abs] at this
  simpa [tone] using this

/-- For a density the calm part is the flux through the calm collisions. -/
theorem slow_flux (γ : ℝ) (hb : Measurable b) (hf : IsTest f) (M : ℕ) {μ : Cloud}
    (hμ : (μ : Measure Vel) ≪ volume) (hw : warmth μ < ⊤) : slow γ b M f μ =
      (∫ z, (lull γ b M).indicator (fun _ => 1) z * fluxDensity γ b f (dens μ) z ∂collisionLaw)/4 := by
  haveI := sphere_prob
  have ha := (dens_state hμ hw).1
  obtain ⟨A,hA⟩ := test_bound hf
  have hm := quiet_meas γ hb hf M
  have hin := incoming_int ha hm (quiet_bound γ b M hA)
  have hout := outgoing_int ha hm (quiet_bound γ b M hA)
  have h₁ : (∫ z, (lull γ b M).indicator (fun _ => 1) z * fluxDensity γ b f (dens μ) z ∂collisionLaw) =
      (∫ z, quiet γ b M f z * incoming (dens μ) z ∂collisionLaw) -
        ∫ z, quiet γ b M f z * outgoing (dens μ) z ∂collisionLaw := by
    rw [← integral_sub hin hout]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [fluxDensity,quiet]
    ring
  have h₂ : (∫ z, quiet γ b M f z * outgoing (dens μ) z ∂collisionLaw) =
      -∫ z, quiet γ b M f z * incoming (dens μ) z ∂collisionLaw := by
    have hr (z : Collision) : outgoing (dens μ) (reverseCollision z) = incoming (dens μ) z := by
      simp only [outgoing,reverseCollision,norm_direction_scaled,restore_direction,incoming]
    have := integral_map (μ := collisionLaw) reverseCollision_measurable.aemeasurable
      (f := fun z => quiet γ b M f z * outgoing (dens μ) z) (hm.mul (outgoing_meas ha.1)).aestronglyMeasurable
    rw [reverse_preserving.map_eq] at this
    rw [this,← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [hr,quiet_reverse]
    ring
  have h₃ : (∫ z, quiet γ b M f z * incoming (dens μ) z ∂collisionLaw) =
      ∫ p, tone γ b M f p * binaryDensity (dens μ) p := by
    rw [collisionLaw,integral_prod _ hin]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    exact integral_mul_const (binaryDensity (dens μ) p) (fun σ => quiet γ b M f (p,σ))
  rw [slow,pairMean_dens hμ (tone_meas γ hb hf M),h₁,h₂,h₃]
  ring

/-- The right sides for densities with a finite production and a bounded energy. -/
theorem slow_bound (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hf : IsTest f) (E : ℝ) :
    ∃ A, 0 ≤ A ∧ ∀ μ : Cloud, (μ : Measure Vel) ≪ volume → warmth μ ≤ ENNReal.ofReal E →
      productionB (power γ b) (dens μ) < ⊤ →
      |pairingB γ b f (dens μ)| ≤ A * Real.sqrt (productionB (power γ b) (dens μ)).toReal ∧
      (∀ M, |slow γ b M f μ| ≤ A * Real.sqrt (productionB (power γ b) (dens μ)).toReal) ∧
      Tendsto (fun M => slow γ b M f μ) atTop (𝓝 (pairingB γ b f (dens μ))) := by
  obtain ⟨w,hw,h⟩ := whole_weight hl hu hb hf (1+|E|) (fun _ => 1+|E|)
  refine ⟨Real.sqrt w,Real.sqrt_nonneg _,fun μ hμ hE hD => ?_⟩
  have hwarm : warmth μ < ⊤ := hE.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨ha,hmass,hen⟩ := dens_state hμ hwarm
  have ht : Tame (1+|E|) (fun _ => 1+|E|) (dens μ) := by
    refine tame_trivial ha ?_
    rw [hmass,hen]
    refine add_le_add le_rfl ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hE).trans ?_)
    rw [ENNReal.toReal_ofReal']
    exact max_le (le_abs_self E) (abs_nonneg E)
  have hW := h _ ht
  obtain ⟨hi,hle⟩ := flux_bound hb.1 hf MeasurableSet.univ ha hD hw hW
  simp only [indicator_univ,one_mul] at hi hle
  let R := Real.sqrt w * Real.sqrt (productionB (power γ b) (dens μ)).toReal
  have hR : 0 ≤ R := by positivity
  have hle' : (∫ z, |fluxDensity γ b f (dens μ) z| ∂collisionLaw) ≤ 2*R := hle.trans (le_of_eq (by simp only [R]; ring))
  refine ⟨?_,fun M => ?_,?_⟩
  · rw [pairingB,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),div_le_iff₀ (by norm_num)]
    refine (abs_integral_le_integral_abs.trans hle').trans ?_
    linarith
  · rw [slow_flux γ hb.1 hf M hμ hwarm,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),div_le_iff₀ (by norm_num)]
    have h₁ : |∫ z, (lull γ b M).indicator (fun _ => 1) z * fluxDensity γ b f (dens μ) z ∂collisionLaw| ≤
        ∫ z, |fluxDensity γ b f (dens μ) z| ∂collisionLaw := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hi.abs (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (ind_bound _ _)
    refine (h₁.trans hle').trans ?_
    linarith
  · have he : (fun M => slow γ b M f μ) = fun M => (∫ z, (lull γ b M).indicator (fun _ => 1) z *
        fluxDensity γ b f (dens μ) z ∂collisionLaw)/4 := funext fun M => slow_flux γ hb.1 hf M hμ hwarm
    rw [he,pairingB]
    refine Tendsto.div_const ?_ 4
    refine tendsto_integral_of_dominated_convergence (fun z => |fluxDensity γ b f (dens μ) z|)
      (fun M => ((measurable_const.indicator (lull_meas hb.1 M)).mul
        (fluxDensity_meas hb.1 hf ha.1)).aestronglyMeasurable) hi.abs
      (fun M => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (ind_bound _ _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [calm_eventually γ b z] with M hM
      rw [indicator_of_mem hM,one_mul]

theorem dens_joint {X : Type*} [MeasurableSpace X] {ξ : X → Cloud} {v : X → Vel} (h₁ : Measurable ξ)
    (h₂ : Measurable v) : Measurable (fun x => dens (ξ x) (v x)) := dens_meas.comp (h₁.prodMk h₂)

theorem cloud_inputs : Measurable (fun x : Cloud × Collision => incoming (dens x.1) x.2) ∧
    Measurable (fun x : Cloud × Collision => outgoing (dens x.1) x.2) := by
  constructor
  · exact (dens_joint measurable_fst (by fun_prop)).mul (dens_joint measurable_fst (by fun_prop))
  · exact (dens_joint measurable_fst (by fun_prop)).mul (dens_joint measurable_fst (by fun_prop))

/-- The production is a measurable function of the cloud. -/
theorem production_cloud (γ : ℝ) (hb : Measurable b) :
    Measurable (fun μ : Cloud => productionB (power γ b) (dens μ)) := by
  let := collision_sigma_finite
  obtain ⟨hx,hy⟩ := cloud_inputs
  exact (Measurable.lintegral_prod_right' (ν := collisionLaw)
    (measurable_diss ((rate_meas hb).comp measurable_snd) hx hy)).div_const 4

/-- The right side of the equation is a measurable function of the cloud. -/
theorem pairing_cloud (γ : ℝ) (hb : Measurable b) (hf : IsTest f) :
    Measurable (fun μ : Cloud => pairingB γ b f (dens μ)) := by
  let := collision_sigma_finite
  obtain ⟨hx,hy⟩ := cloud_inputs
  have hm : Measurable (fun x : Cloud × Collision => fluxDensity γ b f (dens x.1) x.2) :=
    (((rate_meas hb).comp measurable_snd).mul (hx.sub hy)).mul ((Transport.jump_meas hf).comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := collisionLaw)).measurable.div_const 4

theorem slow_meas (γ : ℝ) (hb : Measurable b) (hf : IsTest f) (M : ℕ) : Measurable (slow γ b M f) :=
  (pairMean_meas (tone_meas γ hb hf M)).div_const 2

end Kinetic.Kac
end
