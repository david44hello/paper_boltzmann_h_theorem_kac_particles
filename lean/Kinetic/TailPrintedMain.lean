module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailPrintedConst
public import Kinetic.TailPrintedWeak

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed
open Tail Graze Weak

variable {b : ℝ → ℝ} {γ A R : ℝ}

/-- The rate Λ_R with the sum of `b` over the two angles `θ` and `π - θ`, integrated over the angles up to a right angle. -/
def energyRate (b : ℝ → ℝ) (R : ℝ) (v : Vel) : ℝ := ∫ θ in Ioo (0:ℝ) Real.pi, folded b θ * lossR R v θ * Real.sin θ / 2

/-- Lemma 6.4. The energy at large velocities. -/
def lemLevel : Prop :=
  ∀ γ : ℝ, -4 ≤ γ → γ < 0 → ∀ b, Angular b → 0 < angularMoment b 2 → ∀ E : ℝ,
    ∃ A > (0:ℝ), ∃ R₀ ≥ (1:ℝ), ∃ c₁ > (0:ℝ), ∃ C > (0:ℝ), ∀ f, Global γ (.boltzmann b) f → mass (f 0) = 1 → energy (f 0) = E →
      ∀ R ≥ R₀, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∃ d : ℝ, HasDerivAt (fun s => ∫ v, phiR R v * f s v) d t ∧
        d ≤ -c₁ * (∫ v in {v : Vel | A ≤ ‖v‖}, ‖v‖ ^ γ * energyRate b R v * f t v) +
          C * R ^ (-10:ℝ) * (1 + (productionB (power γ b) (f t)).toReal) + C * (levelPart γ b R (f t)).toReal

/-- Both forms of the rate agree. -/
theorem rate_folded (hb : Angular b) (hp : 0 < angularMoment b 2) (hR : 0 < R) (v : Vel) :
    levelRate (fun θ => max 0 (b θ)) R ‖v‖ = energyRate b R v := by
  have hg := good_of_angular hb hp
  have hi := rate_integrable (soft_good hg) hR (norm_nonneg v)
  let h (θ : ℝ) := max 0 (b θ) * lossLevel R ‖v‖ (bow θ) * Real.sin θ/2
  have hπ := Real.pi_pos
  have hii {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ Real.pi) : IntervalIntegrable h volume x y := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hxy]
    exact hi.mono_set (Ioo_subset_Ioo hx hy)
  have e₁ : levelRate (fun θ => max 0 (b θ)) R ‖v‖ = ∫ θ in (0:ℝ)..Real.pi, h θ := by
    rw [intervalIntegral.integral_of_le hπ.le,integral_Ioc_eq_integral_Ioo]; rfl
  have e₂ : (∫ θ in (0:ℝ)..(Real.pi/2), h (Real.pi - θ)) = ∫ θ in (Real.pi/2)..Real.pi, h θ := by
    rw [intervalIntegral.integral_comp_sub_left (fun θ => h θ) Real.pi]
    congr 1 <;> ring
  have hr : IntervalIntegrable (fun θ => h (Real.pi - θ)) volume 0 (Real.pi/2) := by
    have := (hii (by linarith : 0 ≤ Real.pi/2) (by linarith : Real.pi/2 ≤ Real.pi) le_rfl).comp_sub_left Real.pi
    rw [sub_self,show Real.pi - Real.pi/2 = Real.pi/2 by ring] at this
    exact this.symm
  have e₃ : (∫ θ in (0:ℝ)..Real.pi, h θ) = ∫ θ in (0:ℝ)..(Real.pi/2), (h θ + h (Real.pi - θ)) := by
    rw [intervalIntegral.integral_add (hii le_rfl (by linarith) (by linarith)) hr,e₂]
    exact (intervalIntegral.integral_add_adjacent_intervals (hii le_rfl (by linarith) (by linarith)) (hii (by linarith) (by linarith) le_rfl)).symm
  have e₄ : energyRate b R v = ∫ θ in Ioo (0:ℝ) (Real.pi/2), folded b θ * lossR R v θ * Real.sin θ/2 := by
    unfold energyRate
    rw [← integral_Ioc_eq_integral_Ioo (x := (0:ℝ)) (y := Real.pi/2)]
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioo
      (fun θ hθ => ⟨hθ.1,by linarith [hθ.2]⟩) (fun θ hθ => ?_)
    have : ¬ θ ≤ Real.pi/2 := fun hc => hθ.2 ⟨hθ.1.1,hc⟩
    simp only [folded,if_neg this,zero_mul,zero_div]
  rw [e₁,e₃,e₄,intervalIntegral.integral_of_le (by linarith),integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have b₁ : bow θ = θ := min_eq_left (by linarith [hθ.2])
  have b₂ : bow (Real.pi - θ) = θ := by unfold bow; rw [sub_sub_cancel]; exact min_eq_right (by linarith [hθ.2])
  have n₁ : 0 ≤ b θ := hb.2.1 θ ⟨hθ.1,by linarith [hθ.2]⟩
  have n₂ : 0 ≤ b (Real.pi - θ) := hb.2.1 _ ⟨by linarith [hθ.2],by linarith [hθ.1]⟩
  have hl : lossR R v θ = lossLevel R ‖v‖ θ := rfl
  simp only [h,b₁,b₂,Real.sin_pi_sub,max_eq_right n₁,max_eq_right n₂,folded,if_pos hθ.2.le,hl]
  ring

theorem speed_integral (hb : Angular b) (hp : 0 < angularMoment b 2) (hR : 0 < R) (u : Density) :
    (∫ v, speedRate γ (fun θ => max 0 (b θ)) A R v * u v) = ∫ v in {v : Vel | A ≤ ‖v‖}, ‖v‖^γ * energyRate b R v * u v := by
  rw [← integral_indicator (measurableSet_le measurable_const measurable_norm)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [indicator,mem_setOf_eq,speedRate]
  split_ifs
  · rw [rate_folded hb hp hR]
  · rw [zero_mul]

/-- The test function along a solution. -/
theorem phi_evolves (hl : -4 ≤ γ) (hg : γ < 0) (hb : Angular b) (hp : 0 < angularMoment b 2) (hR : 1 ≤ R) {f : Path} {T : ℝ} (hT : 0 < T)
    (hf : Sol γ (.boltzmann b) f T) : IntegrableOn (fun r => (∫ z, fluxDensity γ b (phiR R) (f r) z ∂collisionLaw)/4) (Ioc 0 T) ∧
    ∀ t ∈ Ioc 0 T, (∫ v, phiR R v * f t v) = (∫ v, phiR R v * f 0 v) + ∫ r in Ioc 0 t, (∫ z, fluxDensity γ b (phiR R) (f r) z ∂collisionLaw)/4 := by
  have hR0 : 0 < R := by linarith
  have hK : Active (.boltzmann b) := ⟨hb,hp⟩
  have hE := sol_energy hf
  have hq (r : ℝ) : pairing γ (.boltzmann b) (lowR R) (f r) = -((∫ z, fluxDensity γ b (phiR R) (f r) z ∂collisionLaw)/4) := by
    change pairingB γ b (lowR R) (f r) = _
    unfold pairingB
    simp only [flux_neg,integral_neg]
    ring
  have hw {t : ℝ} (ht : t ∈ Ioc 0 T) := weak_linear hl hg hK hf (low_mildR hR) (by positivity : 0 ≤ 8*R) (low_growth hR) le_rfl ht.1 ht.2
  have hφ {t : ℝ} (ht : t ∈ Icc 0 T) : (∫ v, lowR R v * f t v) = cap*energy (f t) - ∫ v, phiR R v * f t v := by
    have ha := hE.2.2.1 t ht
    have i₁ : Integrable fun v => phiR R v * f t v := by
      refine (ha.2.2.2.const_mul 2).mono' ((phi_cont R).measurable.mul ha.1).aestronglyMeasurable (ae_of_all _ fun v => ?_)
      obtain ⟨h₁,h₂⟩ := phi_bounds hR0 v
      rw [Real.norm_of_nonneg (mul_nonneg h₁ (ha.2.1 v)),← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₂ (ha.2.1 v)
    unfold energy
    rw [← integral_const_mul,← integral_sub (ha.2.2.2.const_mul _) i₁]
    exact integral_congr_ae (ae_of_all _ fun v => by simp only [lowR]; ring)
  constructor
  · have := (hw ⟨hT,le_rfl⟩).1.neg
    refine this.congr (ae_of_all _ fun r => ?_)
    simp only [Pi.neg_apply,hq,neg_neg]
  · intro t ht
    have h₁ := (hw ht).2
    rw [hφ ⟨ht.1.le,ht.2⟩,hφ ⟨le_rfl,hT.le⟩,(conserves_admitted hl hg hT (admits_of_active hK) f hf t ⟨ht.1.le,ht.2⟩).2.2] at h₁
    simp only [hq,integral_neg] at h₁
    linarith

/-- Lemma 6.4. -/
theorem lem_level : lemLevel := by
  intro γ hl hg b hb hp E
  have hgood := good_of_angular hb hp
  obtain ⟨A,c₁,C,hA,hc,hC,hd⟩ := descent_level hl hg hgood E
  refine ⟨A,by linarith,A,hA,c₁,hc,C+1,by linarith,fun f hf hm hE R hR => ?_⟩
  have hR1 : 1 ≤ R := hA.trans hR
  have hR0 : 0 < R := by linarith
  have hcover : ∀ n : ℕ, ∀ᵐ t, t ∈ Ioo (0:ℝ) (n+1) → ∃ d : ℝ, HasDerivAt (fun s => ∫ v, phiR R v * f s v) d t ∧
      d ≤ -c₁ * (∫ v in {v : Vel | A ≤ ‖v‖}, ‖v‖ ^ γ * energyRate b R v * f t v) +
        (C+1) * R ^ (-10:ℝ) * (1 + (productionB (power γ b) (f t)).toReal) + (C+1) * (levelPart γ b R (f t)).toReal := by
    intro n
    have hT : (0:ℝ) < n+1 := by positivity
    have hs := hf (n+1) hT
    obtain ⟨hi,hev⟩ := phi_evolves hl hg hb hp hR1 hT hs
    let q (r : ℝ) := (∫ z, fluxDensity γ b (phiR R) (f r) z ∂collisionLaw)/4
    have hqi : IntervalIntegrable q volume 0 (n+1) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hi
    have hfin : ∀ᵐ t, t ∈ Ioc (0:ℝ) (n+1) → productionB (power γ b) (f t) < ⊤ :=
      (ae_restrict_iff' measurableSet_Ioc).mp (ae_lt_top' (sol_measurable (admits_of_active (K := .boltzmann b) ⟨hb,hp⟩) hs) (sol_data hs).2.ne)
    filter_upwards [hqi.ae_hasDerivAt_integral,hfin] with t h₁ h₂ ht
    have ht' : t ∈ Ioc (0:ℝ) (n+1) := ⟨ht.1,ht.2.le⟩
    have h₃ := h₁ (by rw [uIcc_of_le hT.le]; exact ⟨ht.1.le,ht.2.le⟩) 0 left_mem_uIcc
    refine ⟨q t,?_,?_⟩
    · refine (h₃.const_add (∫ v, phiR R v * f 0 v)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs'
      rw [hev s ⟨hs'.1,hs'.2.le⟩,intervalIntegral.integral_of_le hs'.1.le]
    · have hadm := (sol_energy hs).2.2.1 t ⟨ht.1.le,ht.2.le⟩
      have hsame := conserves_admitted hl hg hT (admits_of_active (K := .boltzmann b) ⟨hb,hp⟩) f hs t ⟨ht.1.le,ht.2.le⟩
      have hD := h₂ ht'
      have h₄ := hd R hR (f t) hadm (hsame.1.trans hm) (hsame.2.2.trans hE) (by rw [power_max]; exact hD)
      have e₁ : (∫ z, fluxDensity γ (fun θ => max 0 (b θ)) (phiR R) (f t) z ∂collisionLaw)/4 = q t := by
        simp only [q,fluxDensity,power_max]
      have e₂ : levelPart γ (fun θ => max 0 (b θ)) R (f t) = levelPart γ b R (f t) := by unfold levelPart; rw [power_max]
      have e₃ : R ^ (-10:ℝ) = 1/R^10 := by
        rw [show (-10:ℝ) = -((10:ℕ):ℝ) by norm_num,Real.rpow_neg hR0.le,Real.rpow_natCast,one_div]
      rw [e₁,e₂,power_max,speed_integral hb hp hR0] at h₄
      rw [e₃]
      refine h₄.trans ?_
      have n₁ : 0 ≤ 1/R^10*(1 + (productionB (power γ b) (f t)).toReal) := by positivity
      have n₂ : 0 ≤ (levelPart γ b R (f t)).toReal := ENNReal.toReal_nonneg
      have e₄ : (C+1)*(1/R^10)*(1 + (productionB (power γ b) (f t)).toReal) =
          C/R^10*(1 + (productionB (power γ b) (f t)).toReal) + 1/R^10*(1 + (productionB (power γ b) (f t)).toReal) := by ring
      rw [e₄]
      linarith
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.mpr hcover] with t h ht
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact h n ⟨ht,by linarith⟩

end Kinetic.Printed
end
