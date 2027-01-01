module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.UniqueRate

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Unique

open Weak Graze Tail

variable {γ : ℝ} {b : ℝ → ℝ} {φ M u : Density} {R : ℝ}

/-- The production and the perturbation together never exceed a quadratic term. -/
theorem collision_square {x y Δ : ℝ} (hx : 0 < x) (hy : 0 < y) :
    -((x-y) * Real.log (x/y)) - (x-y)*Δ ≤ Δ^2*(x+y)/4 := by
  have h₁ := root_kl hx hy
  have h₂ := root_kl hy hx
  have h₃ : Real.log (y/x) = -Real.log (x/y) := by rw [← Real.log_inv,inv_div]
  rw [h₃] at h₂
  have a := Real.sq_sqrt hx.le
  have c := Real.sq_sqrt hy.le
  set s := Real.sqrt x
  set t := Real.sqrt y
  have h₄ : 2*(s-t)^2 ≤ (x-y)*Real.log (x/y) := by nlinarith
  have h₅ : -(x-y)*Δ ≤ 2*(s-t)^2 + Δ^2*(s+t)^2/8 := by
    rw [← a,← c]
    nlinarith [sq_nonneg (4*(s-t) + (s+t)*Δ)]
  have h₆ : (s+t)^2 ≤ 2*(x+y) := by rw [← a,← c]; nlinarith [sq_nonneg (s-t)]
  have h₇ := mul_le_mul_of_nonneg_left h₆ (sq_nonneg Δ)
  linarith

/-- The gain of the comparison state at one pair, without the angles near the ends. -/
def gainB (γ : ℝ) (b : ℝ → ℝ) (η : ℝ) (φ : Density) (z : Pair) : ℝ :=
  ‖z.2‖ ^ γ * ∫ σ, trim η b (angle z.2 σ) * (Real.exp (jump φ (z,σ)) - 1) ∂sphereLaw

/-- The factor of the rates that is bounded. -/
def share (φ : Density) (z : Collision) : ℝ := (Real.exp (jump φ z) - 1)/‖z.1.2‖^2

theorem jump_four (hφ : ∀ v, |φ v| ≤ R) (z : Collision) : |jump φ z| ≤ 4*R := by
  unfold jump pairTest
  have h₁ := abs_le.mp (hφ (z.1.1 + (1/2:ℝ) • ‖z.1.2‖ • z.2.val))
  have h₂ := abs_le.mp (hφ (z.1.1 - (1/2:ℝ) • ‖z.1.2‖ • z.2.val))
  have h₃ := abs_le.mp (hφ (z.1.1 + (1/2:ℝ) • z.1.2))
  have h₄ := abs_le.mp (hφ (z.1.1 - (1/2:ℝ) • z.1.2))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem bow_pi (z : Collision) : bow (impact z) ≤ 4 := by
  have : bow (impact z) ≤ impact z := min_le_left _ _
  linarith [Real.arccos_le_pi (inner ℝ z.1.2 z.2.val/‖z.1.2‖),Real.pi_lt_d2,show impact z = Real.arccos _ from rfl]

theorem share_bound (h : Mild φ R) (hφ : ∀ v, |φ v| ≤ R) (z : Collision) :
    |share φ z| ≤ Real.exp (4*R) * (4*R) := by
  have hR := h.nn
  unfold share
  rcases (norm_nonneg z.1.2).eq_or_lt with h0|h0
  · rw [← h0]
    simp
    positivity
  · rw [abs_div,abs_of_pos (by positivity : 0 < ‖z.1.2‖^2),div_le_iff₀ (by positivity)]
    have h₁ := exp_first (jump_four hφ z)
    have h₂ := (mild_bow h z).2
    have h₃ : R * (bow (impact z) * ‖z.1.2‖^2) ≤ 4*R*‖z.1.2‖^2 := by
      have := mul_le_mul_of_nonneg_right (bow_pi z) (by positivity : 0 ≤ R*‖z.1.2‖^2)
      linarith
    refine h₁.trans ((mul_le_mul_of_nonneg_left (h₂.trans h₃) (Real.exp_pos _).le).trans (le_of_eq (by ring)))

theorem share_meas (h : Mild φ R) : Measurable (share φ) :=
  (h.jump_meas.exp.sub_const 1).div (measurable_fst.snd.norm.pow_const 2)

theorem power_two {γ t : ℝ} (ht : 0 < t) : t^(γ+2) = t^γ * t^2 := by
  rw [Real.rpow_add ht,← Real.rpow_natCast]
  norm_num

/-- The real dissipation of a collision. -/
theorem diss_real {B x y : ℝ} (hB : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : diss B x y < ⊤) :
    (diss B x y).toReal = B*((x-y)*Real.log (x/y)) ∧ (0 < B → (0 < x ∧ 0 < y) ∨ (x = 0 ∧ y = 0)) := by
  unfold diss at h ⊢
  split_ifs at h ⊢ with h₁ h₂
  · refine ⟨?_,fun hB' => ?_⟩
    · rcases h₁ with h₁|h₁ <;> simp [h₁]
    · have h₃ := h₁.resolve_left hB'.ne'
      rcases hx.eq_or_lt with h₄|h₄
      · exact Or.inr ⟨h₄.symm,by rw [← h₃,← h₄]⟩
      · exact Or.inl ⟨h₄,by rw [← h₃]; exact h₄⟩
  · exact absurd h (lt_irrefl _)
  · obtain ⟨hx0,hy0⟩ := not_or.mp h₂
    have hx' := hx.lt_of_ne' hx0
    have hy' := hy.lt_of_ne' hy0
    refine ⟨?_,fun _ => Or.inl ⟨hx',hy'⟩⟩
    rw [ENNReal.toReal_ofReal,mul_assoc]
    have h₃ := (sq_nonneg _).trans (root_kl hx' hy')
    have h₄ := (sq_nonneg _).trans (root_kl hy' hx')
    have h₅ : Real.log (y/x) = -Real.log (x/y) := by rw [← Real.log_inv,inv_div]
    rw [h₅] at h₄
    rw [mul_assoc]
    exact mul_nonneg hB (by linarith)

/-- The estimate at one collision. -/
theorem collision_level (hl : -4 ≤ γ) (hg : γ < 0) (R : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ (b : ℝ → ℝ), (∀ θ, 0 ≤ b θ) → ∀ M φ u : Density, ExactMaxwellian M → Mild φ R → (∀ v, |φ v| ≤ R) →
    Admissible u → ∀ (η : ℝ) (z : Collision), 0 < ‖z.1.2‖ →
    diss (rateAt (power γ b) z) (incoming u z) (outgoing u z) < ⊤ →
    -(diss (rateAt (power γ b) z) (incoming u z) (outgoing u z)).toReal - fluxDensity γ b φ u z ≤
      (trim η b (impact z) * share φ z * (‖z.1.2‖^(γ+2) * kept u (tilt M φ) z.1) +
       trim η b (impact z) * share φ (reverseCollision z) *
        (‖(reverseCollision z).1.2‖^(γ+2) * kept u (tilt M φ) (reverseCollision z).1)) +
      C * (b (impact z) * bow (impact z)^2 * (dense u (tilt M φ) z.1 + dense u (tilt M φ) (reverseCollision z).1)) +
      C * (ends η b (impact z) * bow (impact z)^2 * ((1+‖z.1.2‖^2)*binaryDensity u z.1 +
        (1+‖(reverseCollision z).1.2‖^2)*binaryDensity u (reverseCollision z).1)) := by
  obtain ⟨C₀,hC₀,hnear⟩ := collision_near (4*R)
  refine ⟨C₀*R^2+R^2,by positivity,fun b h0 M φ u hM hφ hφb hu η z hk hD => ?_⟩
  have hR := hφ.nn
  set k := ‖z.1.2‖ with hkd
  have hk' : ‖(reverseCollision z).1.2‖ = k := norm_direction_scaled _ _
  set β := impact z
  set Δ := jump φ z
  have hΔ : |Δ| ≤ 4*R := jump_four hφb z
  have hrate : rateAt (power γ b) z = k^γ * b β := rate_power h0 z
  have hkg : 0 ≤ k^γ := Real.rpow_nonneg hk.le _
  have hB : 0 ≤ rateAt (power γ b) z := by rw [hrate]; exact mul_nonneg hkg (h0 _)
  have hx := incoming_nn hu z
  have hy := outgoing_nn hu z
  obtain ⟨e₁,hpos⟩ := diss_real hB hx hy hD
  rw [e₁]
  have ex : binaryDensity u z.1 = incoming u z := rfl
  have ey : binaryDensity u (reverseCollision z).1 = outgoing u z := rfl
  set x := incoming u z
  set y := outgoing u z
  set g := tilt M φ
  have hgp : ∀ v, 0 < g v := by
    obtain ⟨m,hm,e,θ,hθ,rfl⟩ := hM
    exact fun v => mul_pos (maxwell_pos e hm hθ v) (Real.exp_pos _)
  have hG := binary_pos hgp z.1
  have hG' := tilt_post (φ := φ) hM z
  change binaryDensity g (reverseCollision z).1 = _ at hG'
  set G := binaryDensity g z.1
  have hflux : fluxDensity γ b φ u z = k^γ * b β * ((x-y)*Δ) := by
    change rateAt (power γ b) z * (x-y) * Δ = _
    rw [hrate]
    ring
  rw [hflux,hrate]
  have hd₁ := (dense_bounds hu hgp z.1).1
  have hd₂ := (dense_bounds hu hgp (reverseCollision z).1).1
  have hbow := bow_nn z
  rw [hk',ex,ey]
  have hends0 := ends_nn h0 η β
  -- no rate
  rcases (h0 β).eq_or_lt with hz|hz
  · have t0 : trim η b β = 0 := by unfold trim; split_ifs <;> [exact hz.symm; rfl]
    have t1 : ends η b β = 0 := by unfold ends; split_ifs <;> [rfl; exact hz.symm]
    rw [t0,t1,← hz]
    simp
  have hrp := hpos (by rw [hrate]; exact mul_pos (Real.rpow_pos_of_pos hk _) hz)
  have s₁ : share φ z * k^(γ+2) = k^γ * (Real.exp Δ - 1) := by
    change (Real.exp Δ - 1)/k^2 * _ = _
    rw [power_two hk]
    field_simp
  have s₂ : share φ (reverseCollision z) * k^(γ+2) = k^γ * (Real.exp (-Δ) - 1) := by
    rw [share,reverse_jump,hk',power_two hk]
    field_simp
    rfl
  have hsum : trim η b β * share φ z * (k^(γ+2) * kept u g z.1) +
      trim η b β * share φ (reverseCollision z) * (k^(γ+2) * kept u g (reverseCollision z).1) =
      trim η b β * k^γ * (kept u g z.1 * (Real.exp Δ - 1) + kept u g (reverseCollision z).1 * (Real.exp (-Δ) - 1)) := by
    linear_combination (trim η b β * kept u g z.1) * s₁ + (trim η b β * kept u g (reverseCollision z).1) * s₂
  rw [hsum]
  have hjump := (mild_bow hφ z)
  have hsq (h1 : k ≤ 1) : k^γ * Δ^2 ≤ R^2 * bow β^2 := by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hjump.2 2
    rw [sq_abs] at h₁
    have h₂ : k^γ * k^4 ≤ 1 := by
      have : k^γ * k^4 = k^(γ+4) := by rw [Real.rpow_add hk,← Real.rpow_natCast k 4]; norm_num
      rw [this]
      exact Real.rpow_le_one hk.le h1 (by linarith)
    calc k^γ * Δ^2 ≤ k^γ * (R * (bow β * k^2))^2 := mul_le_mul_of_nonneg_left h₁ hkg
      _ = R^2 * bow β^2 * (k^γ * k^4) := by ring
      _ ≤ R^2 * bow β^2 * 1 := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := mul_one _
  have hRR : 0 ≤ C₀*R^2 := by positivity
  rcases lt_or_ge η (bow β) with hη|hη
  · -- the main angles
    have t0 : trim η b β = b β := if_pos hη
    have t1 : ends η b β = 0 := if_pos hη
    rw [t0,t1]
    simp only [zero_mul,mul_zero,add_zero]
    have hrest : 0 ≤ (C₀*R^2+R^2)*(b β * bow β^2 * (dense u g z.1 + dense u g (reverseCollision z).1)) := by positivity
    rcases hrp with ⟨hx',hy'⟩|⟨hx',hy'⟩
    · by_cases hk1 : k < 1
      · have hn := hnear x y G Δ hx' hy' hG hΔ
        rw [← hG'] at hn
        have k₁ : kept u g z.1 = G*cap (x/G) := if_pos hk1
        have k₂ : kept u g (reverseCollision z).1 =
            binaryDensity g (reverseCollision z).1*cap (y/binaryDensity g (reverseCollision z).1) := by
          unfold kept
          rw [hk',if_pos hk1]
          rfl
        have k₃ : dense u g z.1 = max (x-8*G) 0 := if_pos hk1
        have k₄ : dense u g (reverseCollision z).1 = max (y-8*binaryDensity g (reverseCollision z).1) 0 := by
          unfold dense
          rw [hk',if_pos hk1]
          rfl
        rw [← k₁,← k₂,← k₃,← k₄] at hn
        have hP : 0 ≤ k^γ*b β := mul_nonneg hkg hz.le
        have h₁ := mul_le_mul_of_nonneg_left hn hP
        have h₂ := mul_le_mul_of_nonneg_left (hsq hk1.le) (by positivity :
          0 ≤ b β*C₀*(dense u g z.1 + dense u g (reverseCollision z).1))
        have h₃ : 0 ≤ R^2*(b β * bow β^2 * (dense u g z.1 + dense u g (reverseCollision z).1)) := by positivity
        linarith
      · have hf := collision_far (G := G) (Δ := Δ) hx' hy'
        have k₁ : kept u g z.1 = x := if_neg hk1
        have k₂ : kept u g (reverseCollision z).1 = y := by
          unfold kept
          rw [hk',if_neg hk1]
          rfl
        have h₁ := mul_le_mul_of_nonneg_left hf (mul_nonneg hkg hz.le)
        rw [k₁,k₂]
        linarith
    · have k₁ : 0 = kept u g z.1 := le_antisymm (kept_bounds hu hgp _).1
        ((kept_bounds hu hgp _).2.1.trans (le_of_eq hx'))
      have k₂ : 0 = kept u g (reverseCollision z).1 := le_antisymm (kept_bounds hu hgp _).1
        ((kept_bounds hu hgp _).2.1.trans (le_of_eq hy'))
      rw [hx',hy',← k₁,← k₂]
      simp only [sub_self,zero_mul,mul_zero,neg_zero,add_zero,zero_add]
      exact hrest
  · -- the ends
    have t0 : trim η b β = 0 := if_neg (not_lt.mpr hη)
    have t1 : ends η b β = b β := if_neg (not_lt.mpr hη)
    rw [t0,t1]
    have hrest : 0 ≤ (C₀*R^2+R^2)*(b β * bow β^2 * (dense u g z.1 + dense u g (reverseCollision z).1)) := by positivity
    have hgrow : k^γ * Δ^2 ≤ R^2 * bow β^2 * (1+k^2) := by
      rcases le_total k 1 with h1|h1
      · refine (hsq h1).trans (le_mul_of_one_le_right (by positivity) (by nlinarith))
      · have h₁ := pow_le_pow_left₀ (abs_nonneg _) hjump.1 2
        rw [sq_abs] at h₁
        have h₂ : k^γ * Δ^2 ≤ 1 * (R * (bow β * k))^2 :=
          mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos h1 hg.le) h₁ (sq_nonneg _) zero_le_one
        have : 0 ≤ R^2 * bow β^2 := by positivity
        nlinarith
    have hsq4 : -((x-y)*Real.log (x/y)) - (x-y)*Δ ≤ Δ^2*(x+y)/4 := by
      rcases hrp with ⟨hx',hy'⟩|⟨hx',hy'⟩
      · exact collision_square hx' hy'
      · rw [hx',hy']
        simp
    have h₁ := mul_le_mul_of_nonneg_left hsq4 (mul_nonneg hkg hz.le)
    have h₂ := mul_le_mul_of_nonneg_left hgrow (by positivity : 0 ≤ b β*(x+y)/4)
    have h₃ : 0 ≤ b β*bow β^2*((1+k^2)*x+(1+k^2)*y) := by positivity
    have h₄ : 0 ≤ C₀*R^2*(b β*bow β^2*((1+k^2)*x+(1+k^2)*y)) := by positivity
    have h₅ : 0 ≤ R^2*(b β*bow β^2*((1+k^2)*x+(1+k^2)*y)) := by positivity
    simp only [zero_mul,zero_add]
    linarith

/-- The estimate at one time for the Boltzmann equation, with a cut of the angles near the ends. -/
theorem level_boltz (hl : -4 ≤ γ) (hg : γ < 0) (hb : Good b) (R : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ M φ u : Density, ExactMaxwellian M → Mild φ R → (∀ v, |φ v| ≤ R) → Admissible u →
    productionB (power γ b) u < ⊤ → ∀ η : ℝ, 0 < η →
    -(productionB (power γ b) u).toReal - pairingB γ b φ u ≤
      (∫ z : Pair, kept u (tilt M φ) z * gainB γ b η φ z)/2 + C * (∫ z, dense u (tilt M φ) z) +
      C * (rateMass (fun θ => ends η b θ * bow θ^2) * ∫ z : Pair, (1+‖z.2‖^2) * binaryDensity u z) := by
  obtain ⟨C,hC,hpt⟩ := collision_level hl hg R
  refine ⟨C*(rateMass (fun θ => b θ * bow θ^2)+1),mul_nonneg hC (add_nonneg ENNReal.toReal_nonneg zero_le_one),
    fun M φ u hM hφ hφb hu hD η hη => ?_⟩
  obtain ⟨A,a,hA,ha,hMm,hMp,hMl⟩ := exact_below hM
  set g := tilt M φ with hgd
  have hB : Below (A*Real.exp R) a g := tilt_below hA hMm hMp hMl hφ.smooth.continuous.measurable (ae_of_all _ hφb)
  have hw := pair_weight (γ := γ) (mul_pos hA (Real.exp_pos R)) ha hl hg hB
  have hK := kept_int hg hu hB.meas hB.pos hw
  have hpm : Measurable (fun z : Pair => ‖z.2‖^(γ+2)) := by fun_prop
  have hKm : Measurable (fun z : Pair => ‖z.2‖^(γ+2) * kept u g z) := hpm.mul (kept_meas hu.1 hB.meas)
  have hN := dense_int hu hB.meas hB.pos
  have hEm : Measurable (fun z : Pair => (1+‖z.2‖^2) * binaryDensity u z) :=
    (by fun_prop : Measurable fun z : Pair => 1+‖z.2‖^2).mul (binary_measurable hu.1)
  have hE : Integrable (fun z : Pair => (1+‖z.2‖^2) * binaryDensity u z) := by
    refine ((binary_integrable hu.2.2.1).add (binary_moment hu).1).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply]
    ring
  have ht := trim_rate hb hη
  have r₁ := bow_rate hb.meas hb.nn hb.fin
  have r₂ : Rate (fun θ => ends η b θ * bow θ^2) := by
    refine bow_rate (ends_meas hb.meas η) (ends_nn hb.nn η) (lt_of_le_of_lt (lintegral_mono_ae ?_) hb.fin)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : ends η b θ ≤ b θ := by unfold ends; split_ifs <;> [exact hb.nn θ; exact le_rfl]
    have h₂ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    gcongr
  obtain ⟨i₁,e₁⟩ := rate_int ht (share_meas hφ) (share_bound hφ hφb) hKm hK
  obtain ⟨i₂,e₂⟩ := rate_swap ht (share_meas hφ) (share_bound hφ hφb) hKm hK
  obtain ⟨i₃,e₃⟩ := const_rate r₁ (dense_meas hu.1 hB.meas) hN
  obtain ⟨i₄,e₄⟩ := const_rate r₂ hEm hE
  -- the left side
  have hdm : Measurable (fun z => diss (rateAt (power γ b) z) (incoming u z) (outgoing u z)) :=
    measurable_diss (rate_meas hb.meas) (incoming_meas hu.1) (outgoing_meas hu.1)
  have hdt : (∫⁻ z, diss (rateAt (power γ b) z) (incoming u z) (outgoing u z) ∂collisionLaw) ≠ ⊤ := by
    intro h
    unfold productionB at hD
    rw [h,ENNReal.top_div_of_ne_top (by norm_num)] at hD
    exact lt_irrefl _ hD
  have hda := ae_lt_top hdm hdt
  have i₅ := integrable_toReal_of_lintegral_ne_top hdm.aemeasurable hdt
  have e₅ : (∫ z, (diss (rateAt (power γ b) z) (incoming u z) (outgoing u z)).toReal ∂collisionLaw) =
      4*(productionB (power γ b) u).toReal := by
    rw [integral_toReal hdm.aemeasurable hda]
    unfold productionB
    rw [ENNReal.toReal_div]
    norm_num
    ring
  obtain ⟨A',_,hmaj⟩ := boltz_majorant hl hg hb R (mass u + energy u)
  have i₆ : Integrable (fluxDensity γ b φ u) collisionLaw := by
    refine (hmaj u hu le_rfl hD).1.abs.mono' (((rate_meas hb.meas).mul
      ((incoming_meas hu.1).sub (outgoing_meas hu.1))).mul hφ.jump_meas).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have h0 : 0 ≤ jumpBound R z := (abs_nonneg _).trans (jump_le hφ z)
    rw [Real.norm_eq_abs,fluxDensity,abs_mul,abs_mul (rateAt (power γ b) z * (incoming u z - outgoing u z)),
      abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (jump_le hφ z) (abs_nonneg _)
  have hpos : ∀ᵐ z ∂collisionLaw, 0 < ‖z.1.2‖ := by
    have := sphere_prob
    exact Measure.quasiMeasurePreserving_fst.ae pair_norm_pos
  have hall := integral_mono_ae (i₅.neg.sub i₆) (((i₁.add i₂).add (i₃.const_mul C)).add (i₄.const_mul C)) (by
    filter_upwards [hda,hpos] with z h₁ h₂
    exact hpt b hb.nn M φ u hM hφ hφb hu η z h₂ h₁)
  have l₁ : (∫ z, ((-fun z => (diss (rateAt (power γ b) z) (incoming u z) (outgoing u z)).toReal) -
      fluxDensity γ b φ u) z ∂collisionLaw) = 4*(-(productionB (power γ b) u).toReal - pairingB γ b φ u) := by
    have := integral_sub i₅.neg i₆
    simp only [Pi.sub_apply,Pi.neg_apply] at this ⊢
    rw [this,integral_neg,e₅]
    unfold pairingB
    ring
  rw [l₁] at hall
  have l₂ : (∫ p : Pair, (∫ σ, trim η b (angle p.2 σ) * share φ (p,σ) ∂sphereLaw) * (‖p.2‖^(γ+2) * kept u g p)) =
      ∫ z : Pair, kept u g z * gainB γ b η φ z := by
    refine integral_congr_ae (pair_norm_pos.mono fun p hp => ?_)
    simp only
    have : (∫ σ, trim η b (angle p.2 σ) * share φ (p,σ) ∂sphereLaw) =
        (∫ σ, trim η b (angle p.2 σ) * (Real.exp (jump φ (p,σ)) - 1) ∂sphereLaw)/‖p.2‖^2 := by
      rw [← integral_div]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      simp only [share]
      ring
    rw [this,power_two hp]
    unfold gainB
    field_simp
  have l₃ := integral_add ((i₁.add i₂).add (i₃.const_mul C)) (i₄.const_mul C)
  have l₄ := integral_add (i₁.add i₂) (i₃.const_mul C)
  have l₅ := integral_add i₁ i₂
  simp only [Pi.add_apply] at l₃ l₄ l₅ hall
  rw [l₃,l₄,l₅,integral_const_mul,integral_const_mul,e₂,e₁,e₃,e₄,l₂] at hall
  have n₁ : 0 ≤ ∫ z, dense u g z := integral_nonneg fun z => (dense_bounds hu hB.pos z).1
  have n₂ : 0 ≤ ∫ z : Pair, (1+‖z.2‖^2) * binaryDensity u z :=
    integral_nonneg fun z => mul_nonneg (by positivity) (binary_nn hu z)
  have n₃ : 0 ≤ rateMass (fun θ => ends η b θ * bow θ^2) := ENNReal.toReal_nonneg
  have n₄ : 0 ≤ rateMass (fun θ => b θ * bow θ^2) := ENNReal.toReal_nonneg
  have m₁ : 0 ≤ C * (rateMass (fun θ => b θ * bow θ^2) * ∫ z, dense u g z) := by positivity
  have m₂ : 0 ≤ C * ∫ z, dense u g z := by positivity
  have m₃ : 0 ≤ C * (rateMass (fun θ => ends η b θ * bow θ^2) * ∫ z : Pair, (1+‖z.2‖^2) * binaryDensity u z) := by positivity
  have m₄ : 0 ≤ (C*rateMass (fun θ => b θ * bow θ^2)) *
      (rateMass (fun θ => ends η b θ * bow θ^2) * ∫ z : Pair, (1+‖z.2‖^2) * binaryDensity u z) := by positivity
  linarith

end Unique

end Kinetic
end
