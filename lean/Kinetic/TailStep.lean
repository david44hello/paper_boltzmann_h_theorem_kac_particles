module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailBoltzmann
public import Kinetic.StabilityResult

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Tail

open Weak Graze

variable {b : ℝ → ℝ} {γ M : ℝ} {u : Density}

/-- The bound of the second order of all collisions of close particles. -/
def nearConst : ℝ := 24*(12*16^6)

theorem near_square {K R : ℝ} (hK : 1 ≤ K) (hKR : 4*K ≤ R) (p : Pair) (hk : p.2 ≠ 0) (hp : ‖p.2‖ ≤ 2*K)
    (σ : Direction) : jump (below R) (p,σ)^2 ≤
      32*nearConst^2 * (highPart R p * bend (pairEnergy p/R^2)) * (‖p.2‖^4 * mini p.2 σ) := by
  have hR : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨c,k⟩ := p
  have hn : ‖k‖ ≤ fast (c,k)/2 ∨ fast (c,k) ≤ R := by
    rcases le_total (4*K) (fast (c,k)) with h|h
    · left
      change ‖k‖ ≤ 2*K at hp
      linarith
    · exact Or.inr (h.trans hKR)
  have h₁ := ((level_bounds hR hk c σ).2.2 hn).1
  obtain ⟨b₁,_,b₃⟩ := bend_compare hR0 (c,k)
  have hb := bend_nn (ratio_nn R (c,k))
  have hm := mini_nn k σ
  refine h₁.trans ?_
  have h₂ : bend (ratio R (c,k))^2 ≤ highPart R (c,k) * (32*bend (pairEnergy (c,k)/R^2)) := by
    rw [sq]
    exact mul_le_mul b₃ b₁ hb (high_nn _ _)
  calc (24*(12*16^6)*bend (ratio R (c,k)))^2 * (‖k‖^4 * mini k σ) =
        nearConst^2 * bend (ratio R (c,k))^2 * (‖k‖^4 * mini k σ) := by unfold nearConst; ring
    _ ≤ nearConst^2 * (highPart R (c,k) * (32*bend (pairEnergy (c,k)/R^2))) * (‖k‖^4 * mini k σ) := by gcongr
    _ = _ := by ring

theorem two_ofReal (x : ℝ) : 2 * ENNReal.ofReal x = ENNReal.ofReal (2*x) := by
  rw [ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem rate_power (h0 : ∀ θ, 0 ≤ b θ) (z : Collision) :
    rateAt (power γ b) z = ‖z.1.2‖ ^ γ * b (impact z) := by
  change ‖z.1.2‖ ^ γ * max 0 (b (impact z)) = _
  rw [max_eq_right (h0 _)]

/-- The part of the flux at small relative velocities. -/
theorem near_flux (hl : -4 ≤ γ) (hg : γ < 0) (hb : Good b) {K R : ℝ} (hK : 1 ≤ K) (hKR : 4*K ≤ R)
    {ζ : Pair → ℝ} (hζ : Split K ζ) (hζm : Measurable ζ) (hu : Admissible u)
    (hD : productionB (power γ b) u < ⊤) :
    Integrable (fun z => (1 - ζ z.1) * fluxDensity γ b (below R) u z) collisionLaw ∧
    (∫ z, |(1 - ζ z.1) * fluxDensity γ b (below R) u z| ∂collisionLaw) ≤
      2 * Real.sqrt (64*nearConst^2*(bowMoment b).toReal * ∫ p : Pair, closeTotal γ K R p * binaryDensity u p) *
        Real.sqrt (partB γ b R u).toReal := by
  have hR0 : 0 < R := by linarith
  obtain ⟨hi,_⟩ := total_int (γ := γ) hl hg hK hR0 hu
  have hI0 : 0 ≤ ∫ p : Pair, closeTotal γ K R p * binaryDensity u p :=
    integral_nonneg fun p => mul_nonneg (total_nn γ K R p) (binary_nn hu p)
  have hq : Measurable (fun z : Collision => 32*nearConst^2 *
      (b (impact z) * bow (impact z) ^ 2 * closeTotal γ K R z.1)) :=
    (((hb.meas.comp impact_meas).mul ((bow_meas.comp impact_meas).pow_const 2)).mul
      ((total_meas γ K R).comp measurable_fst)).const_mul _
  have hP : partB γ b R u < ⊤ := (partB_le γ b R u).trans_lt hD
  have hϑ : Measurable (fun z : Collision => 1 - ζ z.1) := measurable_const.sub (hζm.comp measurable_fst)
  refine flux_mild hb.meas (below_mild (by linarith)).smooth.continuous.measurable hϑ hu hP (high_meas R) (high_nn R) ?_ hD
    (by positivity) hq (fun z => ?_) (fun z hz => ?_) ?_
  · unfold partB
    rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  · exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (hb.nn _) (sq_nonneg _)) (total_nn _ _ _ _))
  · rw [rate_power hb.nn]
    have hbz := hb.nn (impact z)
    have h0 := high_nn R z.1
    have hkγ : 0 ≤ ‖z.1.2‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
    rcases le_total ‖z.1.2‖ (2*K) with h|h
    · have h₁ := near_square hK hKR z.1 (norm_pos_iff.mp hz) h z.2
      have h₂ : (1 - ζ z.1)^2 ≤ 1 := by
        refine pow_le_one₀ (by linarith [hζ.one z.1]) (by linarith [hζ.nn z.1])
      have h₃ : mini z.1.2 z.2 ≤ bow (impact z) ^ 2 := part_le _
      have hB : 0 ≤ bend (pairEnergy z.1/R^2) := bend_nn (div_nonneg (energy_nn' _) (sq_nonneg _))
      have e : closeTotal γ K R z.1 = ‖z.1.2‖ ^ γ * ‖z.1.2‖^4 * bend (pairEnergy z.1/R^2) := if_pos h
      rw [e]
      calc ‖z.1.2‖ ^ γ * b (impact z) * ((1 - ζ z.1) * jump (below R) z)^2 =
            ‖z.1.2‖ ^ γ * b (impact z) * ((1 - ζ z.1)^2 * jump (below R) (z.1,z.2)^2) := by ring
        _ ≤ ‖z.1.2‖ ^ γ * b (impact z) * (1 * (32*nearConst^2 * (highPart R z.1 *
            bend (pairEnergy z.1/R^2)) * (‖z.1.2‖^4 * bow (impact z) ^ 2))) := by
            have : jump (below R) (z.1,z.2)^2 ≤ 32*nearConst^2 * (highPart R z.1 *
              bend (pairEnergy z.1/R^2)) * (‖z.1.2‖^4 * bow (impact z) ^ 2) := h₁.trans (by gcongr)
            gcongr
        _ = _ := by ring
    · rw [hζ.large z.1 h,sub_self,zero_mul]
      have := total_nn γ K R z.1
      have : 0 ≤ highPart R z.1 * (32*nearConst^2 * (b (impact z) * bow (impact z) ^ 2 * closeTotal γ K R z.1)) := by
        positivity
      simpa using this
  · have h₁ := bow_weight hb.meas hb.nn (total_meas γ K R) (total_nn γ K R)
      (fun c k l h => total_radial γ K R c k l h) hu hi
    have h₂ (z : Collision) : ENNReal.ofReal (32*nearConst^2 *
        (b (impact z) * bow (impact z) ^ 2 * closeTotal γ K R z.1) * (incoming u z + outgoing u z)) =
        ENNReal.ofReal (32*nearConst^2) * ENNReal.ofReal (b (impact z) * bow (impact z) ^ 2 *
          closeTotal γ K R z.1 * (incoming u z + outgoing u z)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    simp_rw [h₂]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,h₁]
    refine le_of_eq ?_
    rw [← ENNReal.ofReal_toReal hb.fin.ne,ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,two_ofReal,← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

/-- The part of the flux at large relative velocities and extreme angles. -/
theorem rough_flux (hg : γ < 0) (hb : Good b) {K R : ℝ} (hK : 1 ≤ K) (hR : 1 ≤ R)
    {ζ : Pair → ℝ} (hζ : Split K ζ) (hζm : Measurable ζ) (hu : Admissible u)
    (hM : mass u + energy u ≤ M) (hD : productionB (power γ b) u < ⊤) (η : ℝ) :
    Integrable (fun z => (ζ z.1 * if η < bow (impact z) then 0 else 1) * fluxDensity γ b (below R) u z)
      collisionLaw ∧
    (∫ z, |(ζ z.1 * if η < bow (impact z) then 0 else 1) * fluxDensity γ b (below R) u z| ∂collisionLaw) ≤
      2 * Real.sqrt (2*(50*R)^2*(5*M^2)*(bowMoment (ends η b)).toReal) *
        Real.sqrt (productionB (power γ b) u).toReal := by
  have ht := tame_trivial hu hM
  have hmild := below_mild hR
  have hem := ends_meas hb.meas η
  have he0 := ends_nn hb.nn η
  have hq0 (p : Pair) : 0 ≤ ‖p.2‖^2 := sq_nonneg _
  have hi := (binary_moment hu).1
  have hmo := moment_le ht
  have hM5 : 0 ≤ ∫ p : Pair, ‖p.2‖^2 * binaryDensity u p :=
    integral_nonneg fun p => mul_nonneg (hq0 p) (binary_nn hu p)
  have hfin : bowMoment (ends η b) < ⊤ := by
    refine lt_of_le_of_lt ?_ hb.fin
    refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ENNReal.ofReal_le_ofReal ?_
    have hsin : 0 ≤ Real.sin θ := (Real.sin_pos_of_mem_Ioo hθ).le
    have : ends η b θ ≤ b θ := by unfold ends; split_ifs <;> simp [hb.nn]
    gcongr
  have hq : Measurable (fun z : Collision => (50*R)^2 *
      (ends η b (impact z) * bow (impact z) ^ 2 * ‖z.1.2‖^2)) :=
    (((hem.comp impact_meas).mul ((bow_meas.comp impact_meas).pow_const 2)).mul
      (by fun_prop)).const_mul _
  have hcm : Measurable (fun z : Collision => ζ z.1 * if η < bow (impact z) then (0:ℝ) else 1) :=
    (hζm.comp measurable_fst).mul (Measurable.ite (measurableSet_lt measurable_const
      (bow_meas.comp impact_meas)) measurable_const measurable_const)
  refine flux_mild hb.meas hmild.smooth.continuous.measurable hcm hu hD (W := fun _ => 1) measurable_const
    (fun _ => zero_le_one) ?_ hD (by positivity) hq (fun z => ?_) (fun z hz => ?_) ?_
  · unfold productionB
    simp only [ENNReal.ofReal_one,one_mul]
    rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  · exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (he0 _) (sq_nonneg _)) (sq_nonneg _))
  · rw [rate_power hb.nn,one_mul]
    have hbz := hb.nn (impact z)
    have hen := he0 (impact z)
    have hrhs : 0 ≤ (50*R)^2 * (ends η b (impact z) * bow (impact z) ^ 2 * ‖z.1.2‖^2) := by positivity
    by_cases hη : η < bow (impact z)
    · simp only [if_pos hη,mul_zero,zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
      exact hrhs
    · rcases le_total ‖z.1.2‖ K with h|h
      · rw [hζ.small z.1 h]
        simpa using hrhs
      · have e : ends η b (impact z) = b (impact z) := if_neg hη
        rw [if_neg hη,mul_one,e]
        have h₁ : ‖z.1.2‖ ^ γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hK.trans h) hg.le
        have h₂ : ζ z.1 ^ 2 ≤ 1 := pow_le_one₀ (hζ.nn _) (hζ.one _)
        have h₃ := pow_le_pow_left₀ (abs_nonneg _) (mild_bow hmild z).1 2
        rw [sq_abs] at h₃
        have h₄ : 0 ≤ ‖z.1.2‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
        calc ‖z.1.2‖ ^ γ * b (impact z) * (ζ z.1 * jump (below R) z)^2 =
              ‖z.1.2‖ ^ γ * b (impact z) * (ζ z.1^2 * jump (below R) z^2) := by ring
          _ ≤ 1 * b (impact z) * (1 * (50*R*(bow (impact z) * ‖z.1.2‖))^2) := by gcongr
          _ = _ := by ring
  · have h₁ := bow_weight hem he0 (q := fun p : Pair => ‖p.2‖^2) (by fun_prop) hq0
      (fun c k l h => by simp only [h]) hu hi
    have h₂ (z : Collision) : ENNReal.ofReal ((50*R)^2 *
        (ends η b (impact z) * bow (impact z) ^ 2 * ‖z.1.2‖^2) * (incoming u z + outgoing u z)) =
        ENNReal.ofReal ((50*R)^2) * ENNReal.ofReal (ends η b (impact z) * bow (impact z) ^ 2 *
          ‖z.1.2‖^2 * (incoming u z + outgoing u z)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    simp_rw [h₂]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,h₁]
    rw [← ENNReal.ofReal_toReal hfin.ne,ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,two_ofReal,← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ (bowMoment (ends η b)).toReal := ENNReal.toReal_nonneg
    calc (50*R)^2 * (2 * ((bowMoment (ends η b)).toReal * ∫ p : Pair, ‖p.2‖^2 * binaryDensity u p)) ≤
          (50*R)^2 * (2 * ((bowMoment (ends η b)).toReal * (5*M^2))) := by gcongr
      _ = _ := by ring

/-- The part of the flux at large relative velocities, after the exchange of the velocities. -/
theorem far_flux (hg : γ < 0) (hb : Good b) {K R η : ℝ} (hK : 1 ≤ K) (hR : 1 ≤ R) (hη : 0 < η)
    {ζ : Pair → ℝ} (hζ : Split K ζ) (hζm : Measurable ζ)
    (hζr : ∀ c k l : Vel, ‖l‖ = ‖k‖ → ζ (c,l) = ζ (c,k)) (hu : Admissible u) :
    Integrable (fun z => (ζ z.1 * if η < bow (impact z) then 1 else 0) * fluxDensity γ b (below R) u z)
      collisionLaw ∧
    Integrable (fun p : Pair => farPart γ ζ (meanLoss (trim η b) R) p * binaryDensity u p) ∧
    -((∫ z, (ζ z.1 * if η < bow (impact z) then 1 else 0) * fluxDensity γ b (below R) u z ∂collisionLaw)/4) =
      ∫ p : Pair, farPart γ ζ (meanLoss (trim η b) R) p * binaryDensity u p := by
  let := sphere_prob
  have hβ := trim_rate hb hη
  have hjm := (below_mild hR).jump_meas
  let Φ (z : Collision) := ζ z.1 * ‖z.1.2‖ ^ γ * jump (below R) z
  have hpm : Measurable (fun z : Collision => ‖z.1.2‖ ^ γ) := by fun_prop
  have hΦm : Measurable Φ := ((hζm.comp measurable_fst).mul hpm).mul hjm
  have hζk (p : Pair) : |ζ p * ‖p.2‖ ^ γ| ≤ 1 := by
    have h₄ : 0 ≤ ‖p.2‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
    rw [abs_of_nonneg (mul_nonneg (hζ.nn _) h₄)]
    rcases le_total ‖p.2‖ K with h|h
    · rw [hζ.small p h,zero_mul]
      exact zero_le_one
    · have h₁ : ‖p.2‖ ^ γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hK.trans h) hg.le
      exact mul_le_one₀ (hζ.one _) h₄ h₁
  have hΦb (z) : |Φ z| ≤ 1*(12*R^2) := by
    rw [abs_mul]
    exact mul_le_mul (hζk z.1) (jump_bounded z) (abs_nonneg _) zero_le_one
  have hΦs (z) : Φ (reverseCollision z) = -1 * Φ z := by
    have e₁ : ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ := norm_direction_scaled _ _
    have e₂ : ζ (reverseCollision z).1 = ζ z.1 := hζr z.1.1 z.1.2 _ (norm_direction_scaled _ _)
    simp only [Φ,e₁,e₂,reverse_jump]
    ring
  obtain ⟨i₁,e₁⟩ := hβ.int hΦm hΦb hu
  obtain ⟨i₂,e₂⟩ := hβ.swap hΦm hΦb hu hΦs (by norm_num)
  have he : (fun z => (ζ z.1 * if η < bow (impact z) then 1 else 0) * fluxDensity γ b (below R) u z) = fun z =>
      trim η b (impact z) * Φ z * incoming u z - trim η b (impact z) * Φ z * outgoing u z := by
    funext z
    simp only [fluxDensity,rate_power hb.nn,trim,Φ]
    split_ifs <;> ring
  have hmean (p : Pair) : (∫ σ, trim η b (angle p.2 σ) * Φ (p,σ) ∂sphereLaw) =
      -2 * farPart γ ζ (meanLoss (trim η b) R) p := by
    by_cases hp : p.2 = 0
    · have h₁ : ζ p = 0 := hζ.small p (by rw [hp,norm_zero]; linarith)
      simp [Φ,farPart,h₁]
    have hσ : Measurable (fun σ : Direction => jump (below R) (p,σ)) := hjm.comp measurable_prodMk_left
    have hturn : axialTurn p.2 p.2 = p.2 :=
      Submodule.reflection_mem_subspace_eq_self (Submodule.subset_span (mem_singleton p.2))
    have h₁ := turn_rate hβ.meas (axialTurn p.2) hturn hσ
    have j₁ := hβ.fint hp hσ fun σ => jump_bounded (R := R) (p,σ)
    have j₂ : Integrable (fun σ => trim η b (angle p.2 σ) *
        jump (below R) (p,dirMap (axialTurn p.2) σ)) sphereLaw :=
      hβ.fint hp (hσ.comp (dirMap_continuous _).measurable) fun σ => jump_bounded (R := R) _
    have h₂ : (∫ σ, trim η b (angle p.2 σ) * axialJump (below R) (p,σ) ∂sphereLaw) =
        2 * ∫ σ, trim η b (angle p.2 σ) * jump (below R) (p,σ) ∂sphereLaw := by
      have : (∫ σ, trim η b (angle p.2 σ) * axialJump (below R) (p,σ) ∂sphereLaw) =
          (∫ σ, trim η b (angle p.2 σ) * jump (below R) (p,σ) ∂sphereLaw) +
          ∫ σ, trim η b (angle p.2 σ) * jump (below R) (p,dirMap (axialTurn p.2) σ) ∂sphereLaw := by
        rw [← integral_add j₁ j₂]
        refine integral_congr_ae (ae_of_all _ fun σ => ?_)
        simp only [axialJump]
        ring
      rw [this,h₁]
      ring
    have h₃ : (∫ σ, trim η b (angle p.2 σ) * Φ (p,σ) ∂sphereLaw) =
        ζ p * ‖p.2‖ ^ γ * ∫ σ, trim η b (angle p.2 σ) * jump (below R) (p,σ) ∂sphereLaw := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      simp only [Φ]
      ring
    rw [h₃,farPart,meanLoss,h₂]
    ring
  have hfar : Integrable (fun p : Pair => farPart γ ζ (meanLoss (trim η b) R) p * binaryDensity u p) := by
    have := i₁.integral_prod_left (μ := (volume : Measure Pair)) (ν := sphereLaw)
    refine (this.const_mul (-1/2)).congr (ae_of_all _ fun p => ?_)
    have : (∫ σ, trim η b (impact (p,σ)) * Φ (p,σ) * incoming u (p,σ) ∂sphereLaw) =
        (∫ σ, trim η b (angle p.2 σ) * Φ (p,σ) ∂sphereLaw) * binaryDensity u p :=
      integral_mul_const (binaryDensity u p) (fun σ => trim η b (angle p.2 σ) * Φ (p,σ))
    simp only [this,hmean]
    ring
  rw [he]
  refine ⟨i₁.sub i₂,hfar,?_⟩
  rw [integral_sub i₁ i₂,e₂,e₁]
  simp only [hmean]
  have : (∫ p : Pair, -2 * farPart γ ζ (meanLoss (trim η b) R) p * binaryDensity u p) =
      -2 * ∫ p : Pair, farPart γ ζ (meanLoss (trim η b) R) p * binaryDensity u p := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    ring
  rw [this]
  ring

/-- The energy at large velocities decreases, up to small errors. This is the estimate at one time for
the Boltzmann equation. -/
theorem descent_boltzmann (hl : -4 ≤ γ) (hg : γ < 0) (hb : Good b) {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    ∃ A c C : ℝ, 1 ≤ A ∧ 0 < c ∧ 0 ≤ C ∧ ∀ R, A ≤ R → ∀ u, Admissible u → m ≤ mass u →
      mass u + energy u ≤ M → productionB (power γ b) u < ⊤ →
      -pairingB γ b (below R) u ≤ -c * tailSize γ A R u + C * ((partB γ b R u).toReal + fade γ R) := by
  let S := (bowMoment b).toReal
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  have hSb : bowMoment b = ENNReal.ofReal S := (ENNReal.ofReal_toReal hb.fin.ne).symm
  have hexf : exchange b ≠ ⊤ := ((exchange_le hb).trans_lt hb.fin).ne
  let g := (exchange b).toReal/2
  have hg0 : 0 < g := half_pos (ENNReal.toReal_pos (exchange_pos hb).ne' hexf)
  have hgl : ENNReal.ofReal g < exchange b := by
    rw [ENNReal.ofReal_lt_iff_lt_toReal hg0.le hexf]
    exact half_lt_self (ENNReal.toReal_pos (exchange_pos hb).ne' hexf)
  let N := Real.sqrt (64*nearConst^2*S)/2
  obtain ⟨K,ρ,A,c,C,hK,hρ0,hρ,hA,hAρ,hc,hC,hall⟩ := combine γ (L := 2^34*S) (g := g/512) (m := m) (M := M)
    (N := N) (by positivity) (by positivity) hm hM (by positivity)
  obtain ⟨ζ,hζ,hζs,hζr⟩ := split_exists hK
  refine ⟨A,c,C,by linarith,hc,hC,fun R hR u hu hmu hMu hD => ?_⟩
  have hR1 : 1 ≤ R := by linarith
  have hζm := hζs.continuous.measurable
  obtain ⟨n₁,n₂⟩ := near_flux hl hg hb hK (hA.trans hR) hζ hζm hu hD
  let η (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hη (n) : 0 < η n := by positivity
  let e (n : ℕ) := 2 * Real.sqrt (2*(50*R)^2*(5*M^2)*(bowMoment (ends (η n) b)).toReal) *
    Real.sqrt (productionB (power γ b) u).toReal
  have he : Tendsto e atTop (𝓝 0) := by
    have h₁ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ends_small hb)
    rw [ENNReal.toReal_zero] at h₁
    have h₂ := ((Real.continuous_sqrt.tendsto _).comp (h₁.const_mul (2*(50*R)^2*(5*M^2)))).const_mul 2
    rw [mul_zero,Real.sqrt_zero,mul_zero] at h₂
    have h₃ := h₂.mul_const (Real.sqrt (productionB (power γ b) u).toReal)
    rw [zero_mul] at h₃
    exact h₃
  have hbound : ∀ᶠ n in atTop, -pairingB γ b (below R) u ≤
      (-c * tailSize γ A R u + C * ((partB γ b R u).toReal + fade γ R)) + e n/4 := by
    filter_upwards [(exchange_trim hb).eventually (lt_mem_nhds hgl)] with n hn
    obtain ⟨f₁,f₂,f₃⟩ := far_flux (γ := γ) hg hb hK hR1 (hη n) hζ hζm hζr hu
    obtain ⟨r₁,r₂⟩ := rough_flux hg hb hK hR1 hζ hζm hu hMu hD (η n)
    have hloss := loss_of_rate (trim_rate hb (hη n)) (S := S) (g := g) (by
      rw [← hSb]
      refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ENNReal.ofReal_le_ofReal ?_
      have hsin : 0 ≤ Real.sin θ := (Real.sin_pos_of_mem_Ioo hθ).le
      have := trim_le hb.nn (η n) θ
      gcongr) hS0 hn.le hg0.le hR1
    have hfar := far_estimate hl hg hK hA hR (by positivity) (by positivity) hm hρ0 hAρ hρ hu hmu hMu
      hloss hζ f₂
    have hnear := near_estimate (A := A) hl hg hK hA hR hu hm hmu hMu
    have htot := (total_int (γ := γ) hl hg hK (by linarith : 0 < R) hu).2
    have hdec : (∫ z, fluxDensity γ b (below R) u z ∂collisionLaw) =
        (∫ z, (1 - ζ z.1) * fluxDensity γ b (below R) u z ∂collisionLaw) +
        (∫ z, (ζ z.1 * if η n < bow (impact z) then 1 else 0) * fluxDensity γ b (below R) u z ∂collisionLaw) +
        ∫ z, (ζ z.1 * if η n < bow (impact z) then 0 else 1) * fluxDensity γ b (below R) u z ∂collisionLaw := by
      have s₁ := integral_add n₁ f₁
      have s₂ := integral_add (n₁.add f₁) r₁
      simp only [Pi.add_apply] at s₂
      rw [← s₁,← s₂]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only
      split_ifs <;> ring
    have hP0 : 0 ≤ (partB γ b R u).toReal := ENNReal.toReal_nonneg
    have hY0 : 0 ≤ tailSize γ A R u := tail_nn hu
    have hI0 : 0 ≤ ∫ p : Pair, closeTotal γ K R p * binaryDensity u p :=
      integral_nonneg fun p => mul_nonneg (total_nn γ K R p) (binary_nn hu p)
    have a₁ := (abs_integral_le_integral_abs.trans n₂)
    have a₂ := (abs_integral_le_integral_abs.trans r₂)
    have a₃ : -(∫ z, (1 - ζ z.1) * fluxDensity γ b (below R) u z ∂collisionLaw)/4 ≤
        N * (Real.sqrt (partB γ b R u).toReal *
          Real.sqrt (∫ p : Pair, closeTotal γ K R p * binaryDensity u p)) := by
      have := (neg_le_abs _).trans a₁
      rw [Real.sqrt_mul (by positivity)] at this
      simp only [N]
      linarith
    have a₄ : -(∫ z, (ζ z.1 * if η n < bow (impact z) then 0 else 1) * fluxDensity γ b (below R) u z
        ∂collisionLaw)/4 ≤ e n/4 := by
      have := (neg_le_abs _).trans a₂
      simp only [e]
      linarith
    have hX := hall R hR (-(∫ z, (1 - ζ z.1) * fluxDensity γ b (below R) u z ∂collisionLaw)/4 +
      ∫ p : Pair, farPart γ ζ (meanLoss (trim (η n) b) R) p * binaryDensity u p) _ _ _ hP0 hY0 hI0
      (htot.trans (mul_le_mul_of_nonneg_left hnear (by norm_num))) (add_le_add a₃ hfar)
    rw [pairingB,hdec]
    rw [← f₃] at hX
    linarith
  have hlim : Tendsto (fun n => (-c * tailSize γ A R u + C * ((partB γ b R u).toReal + fade γ R)) + e n/4)
      atTop (𝓝 (-c * tailSize γ A R u + C * ((partB γ b R u).toReal + fade γ R))) := by
    simpa using tendsto_const_nhds.add (he.div_const 4)
  exact ge_of_tendsto hlim hbound

end Tail

end Kinetic
end
