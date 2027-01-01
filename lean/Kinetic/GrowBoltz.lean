module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.GrowBracket

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Grow

open Unique Weak Graze Tail

variable {γ : ℝ} {b : ℝ → ℝ} {φ M u : Density} {R B A m : ℝ} {κ : ℕ}

theorem size_reverse (z : Collision) : size (reverseCollision z).1 = size z.1 := by
  have : ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ := norm_direction_scaled _ _
  unfold size
  rw [this]
  rfl

theorem room_reverse (q : ℕ) (z : Collision) : room q (reverseCollision z).1 = room q z.1 := by
  have : ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ := norm_direction_scaled _ _
  unfold room
  rw [this]
  rfl

theorem size_split (z : Pair) (κ : ℕ) : (size z^κ)^2 ≤ size z^(2*κ+2) ∧ (size z^κ)^2*(1+‖z.2‖^2) ≤ size z^(2*κ+2) ∧
    size z^κ ≤ size z^(2*κ+2) := by
  have hs := size_one z
  have h₁ : (size z^κ)^2 = size z^(2*κ) := by rw [← pow_mul,mul_comm]
  have h₂ : 1+‖z.2‖^2 ≤ size z^2 := by
    unfold size
    nlinarith [norm_nonneg z.1,norm_nonneg z.2,mul_nonneg (norm_nonneg z.1) (norm_nonneg z.2)]
  refine ⟨by rw [h₁]; exact pow_le_pow_right₀ hs (by omega),?_,pow_le_pow_right₀ hs (by omega)⟩
  rw [h₁,pow_add]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

/-- The estimate at one collision. -/
theorem collision_grow (hl : -4 ≤ γ) (hg : γ < 0) (R B : ℝ) (κ : ℕ) : ∃ C, 0 ≤ C ∧
    ∀ (b : ℝ → ℝ), (∀ θ, 0 ≤ b θ) → ∀ M φ u : Density, ExactMaxwellian M → Rise φ B κ → (∀ v, |φ v| ≤ R) →
    Admissible u → ∀ (η : ℝ) (z : Collision), 0 < ‖z.1.2‖ →
    diss (rateAt (power γ b) z) (incoming u z) (outgoing u z) < ⊤ →
    -(diss (rateAt (power γ b) z) (incoming u z) (outgoing u z)).toReal - fluxDensity γ b φ u z ≤
      (trim η b (impact z) * share φ z * (‖z.1.2‖^(γ+2) * keptQ (2*κ+2) u (tilt M φ) z.1) +
       trim η b (impact z) * share φ (reverseCollision z) *
        (‖(reverseCollision z).1.2‖^(γ+2) * keptQ (2*κ+2) u (tilt M φ) (reverseCollision z).1)) +
      C * (b (impact z) * bow (impact z)^2 * (size z.1^(2*κ+2)*denseQ (2*κ+2) u (tilt M φ) z.1 +
        size (reverseCollision z).1^(2*κ+2)*denseQ (2*κ+2) u (tilt M φ) (reverseCollision z).1)) +
      C * (ends η b (impact z) * bow (impact z)^2 * (size z.1^(2*κ+2)*binaryDensity u z.1 +
        size (reverseCollision z).1^(2*κ+2)*binaryDensity u (reverseCollision z).1)) := by
  obtain ⟨C₀,hC₀,hnear⟩ := collision_near (4*R)
  obtain ⟨D,hD,hrise⟩ := rise_bow κ
  refine ⟨C₀*(D*B)^2+(D*B)^2,by positivity,fun b h0 M φ u hM hφ hφb hu η z hk hDf => ?_⟩
  have hB0 := hφ.nn
  set q := 2*κ+2
  set k := ‖z.1.2‖ with hkd
  have hk' : ‖(reverseCollision z).1.2‖ = k := norm_direction_scaled _ _
  have hroom := room_reverse q z
  rw [size_reverse]
  set β := impact z
  set Δ := jump φ z
  have hΔ : |Δ| ≤ 4*R := jump_four hφb z
  have hrate : rateAt (power γ b) z = k^γ * b β := rate_power h0 z
  have hkg : 0 ≤ k^γ := Real.rpow_nonneg hk.le _
  have hB : 0 ≤ rateAt (power γ b) z := by rw [hrate]; exact mul_nonneg hkg (h0 _)
  have hx := incoming_nn hu z
  have hy := outgoing_nn hu z
  obtain ⟨e₁,hpos⟩ := diss_real hB hx hy hDf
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
  have hd₁ := (denseQ_bounds (q := q) hu.2.1 hgp z.1).1
  have hd₂ := (denseQ_bounds (q := q) hu.2.1 hgp (reverseCollision z).1).1
  have hbow := bow_nn z
  rw [hk',ex,ey]
  have hends0 := ends_nn h0 η β
  have hs := size_one z.1
  set s := size z.1
  have hsq0 : 0 ≤ s^q := by positivity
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
  have hsum : trim η b β * share φ z * (k^(γ+2) * keptQ q u g z.1) +
      trim η b β * share φ (reverseCollision z) * (k^(γ+2) * keptQ q u g (reverseCollision z).1) =
      trim η b β * k^γ * (keptQ q u g z.1 * (Real.exp Δ - 1) + keptQ q u g (reverseCollision z).1 * (Real.exp (-Δ) - 1)) := by
    linear_combination (trim η b β * keptQ q u g z.1) * s₁ + (trim η b β * keptQ q u g (reverseCollision z).1) * s₂
  rw [hsum]
  obtain ⟨j₁,j₂,_⟩ := hrise φ B hφ z
  obtain ⟨z₁,z₂,_⟩ := size_split z.1 κ
  change (s^κ)^2 ≤ s^q at z₁
  change (s^κ)^2*(1+k^2) ≤ s^q at z₂
  change |Δ| ≤ D*B*s^κ*(bow β*k) at j₁
  change |Δ| ≤ D*B*s^κ*(bow β*k^2) at j₂
  have hsq (h1 : k ≤ 1) : k^γ * Δ^2 ≤ (D*B)^2 * (s^κ)^2 * bow β^2 := by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) j₂ 2
    rw [sq_abs] at h₁
    have h₂ : k^γ * k^4 ≤ 1 := by
      have : k^γ * k^4 = k^(γ+4) := by rw [Real.rpow_add hk,← Real.rpow_natCast k 4]; norm_num
      rw [this]
      exact Real.rpow_le_one hk.le h1 (by linarith)
    calc k^γ * Δ^2 ≤ k^γ * (D*B*s^κ * (bow β * k^2))^2 := mul_le_mul_of_nonneg_left h₁ hkg
      _ = (D*B)^2 * (s^κ)^2 * bow β^2 * (k^γ * k^4) := by ring
      _ ≤ (D*B)^2 * (s^κ)^2 * bow β^2 * 1 := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := mul_one _
  have hRR : 0 ≤ C₀*(D*B)^2 := by positivity
  rcases lt_or_ge η (bow β) with hη|hη
  · -- the main angles
    have t0 : trim η b β = b β := if_pos hη
    have t1 : ends η b β = 0 := if_pos hη
    rw [t0,t1]
    simp only [zero_mul,mul_zero,add_zero]
    have hrest : 0 ≤ (C₀*(D*B)^2+(D*B)^2)*(b β * bow β^2 * (s^q*denseQ q u g z.1 + s^q*denseQ q u g (reverseCollision z).1)) := by
      positivity
    rcases hrp with ⟨hx',hy'⟩|⟨hx',hy'⟩
    · by_cases hk1 : room q z.1 < 1
      · have hn := hnear x y G Δ hx' hy' hG hΔ
        rw [← hG'] at hn
        have k₁ : keptQ q u g z.1 = G*cap (x/G) := if_pos hk1
        have k₂ : keptQ q u g (reverseCollision z).1 =
            binaryDensity g (reverseCollision z).1*cap (y/binaryDensity g (reverseCollision z).1) := by
          unfold keptQ
          rw [hroom,if_pos hk1]
          rfl
        have k₃ : denseQ q u g z.1 = max (x-8*G) 0 := if_pos hk1
        have k₄ : denseQ q u g (reverseCollision z).1 = max (y-8*binaryDensity g (reverseCollision z).1) 0 := by
          unfold denseQ
          rw [hroom,if_pos hk1]
          rfl
        rw [← k₁,← k₂,← k₃,← k₄] at hn
        have hP : 0 ≤ k^γ*b β := mul_nonneg hkg hz.le
        have h₁ := mul_le_mul_of_nonneg_left hn hP
        have h₀ : k^γ * Δ^2 ≤ (D*B)^2 * s^q * bow β^2 := (hsq (room_small hk1).le).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z₁ (sq_nonneg _)) (sq_nonneg _))
        have h₂ := mul_le_mul_of_nonneg_left h₀ (by positivity :
          0 ≤ b β*C₀*(denseQ q u g z.1 + denseQ q u g (reverseCollision z).1))
        have h₃ : 0 ≤ (D*B)^2*(b β * bow β^2 * (s^q*denseQ q u g z.1 + s^q*denseQ q u g (reverseCollision z).1)) := by positivity
        linarith
      · have hf := collision_far (G := G) (Δ := Δ) hx' hy'
        have k₁ : keptQ q u g z.1 = x := if_neg hk1
        have k₂ : keptQ q u g (reverseCollision z).1 = y := by
          unfold keptQ
          rw [hroom,if_neg hk1]
          rfl
        have h₁ := mul_le_mul_of_nonneg_left hf (mul_nonneg hkg hz.le)
        rw [k₁,k₂]
        linarith
    · have k₁ : 0 = keptQ q u g z.1 := le_antisymm (keptQ_bounds hu.2.1 hgp _).1
        ((keptQ_bounds hu.2.1 hgp _).2.1.trans (le_of_eq hx'))
      have k₂ : 0 = keptQ q u g (reverseCollision z).1 := le_antisymm (keptQ_bounds hu.2.1 hgp _).1
        ((keptQ_bounds hu.2.1 hgp _).2.1.trans (le_of_eq hy'))
      rw [hx',hy',← k₁,← k₂]
      simp only [sub_self,zero_mul,mul_zero,neg_zero,add_zero,zero_add]
      exact hrest
  · -- the ends
    have t0 : trim η b β = 0 := if_neg (not_lt.mpr hη)
    have t1 : ends η b β = b β := if_neg (not_lt.mpr hη)
    rw [t0,t1]
    have hrest : 0 ≤ (C₀*(D*B)^2+(D*B)^2)*(b β * bow β^2 * (s^q*denseQ q u g z.1 + s^q*denseQ q u g (reverseCollision z).1)) := by
      positivity
    have hgrow : k^γ * Δ^2 ≤ (D*B)^2 * s^q * bow β^2 := by
      have hstep : k^γ * Δ^2 ≤ (D*B)^2 * (s^κ)^2 * bow β^2 * (1+k^2) := by
        rcases le_total k 1 with h1|h1
        · refine (hsq h1).trans (le_mul_of_one_le_right (by positivity) (by nlinarith))
        · have h₁ := pow_le_pow_left₀ (abs_nonneg _) j₁ 2
          rw [sq_abs] at h₁
          have h₂ : k^γ * Δ^2 ≤ 1 * (D*B*s^κ * (bow β * k))^2 :=
            mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos h1 hg.le) h₁ (sq_nonneg _) zero_le_one
          have : 0 ≤ (D*B)^2 * (s^κ)^2 * bow β^2 := by positivity
          nlinarith
      have := mul_le_mul_of_nonneg_left z₂ (by positivity : 0 ≤ (D*B)^2*bow β^2)
      linarith
    have hsq4 : -((x-y)*Real.log (x/y)) - (x-y)*Δ ≤ Δ^2*(x+y)/4 := by
      rcases hrp with ⟨hx',hy'⟩|⟨hx',hy'⟩
      · exact collision_square hx' hy'
      · rw [hx',hy']
        simp
    have h₁ := mul_le_mul_of_nonneg_left hsq4 (mul_nonneg hkg hz.le)
    have h₂ := mul_le_mul_of_nonneg_left hgrow (by positivity : 0 ≤ b β*(x+y)/4)
    have h₄ : 0 ≤ C₀*(D*B)^2*(b β*bow β^2*(s^q*x+s^q*y)) := by positivity
    have h₅ : 0 ≤ (D*B)^2*(b β*bow β^2*(s^q*x+s^q*y)) := by positivity
    simp only [zero_mul,zero_add]
    linarith

theorem size_meas (q : ℕ) : Measurable (fun z : Pair => size z^q) := by unfold size; fun_prop

/-- The binary density with the weight of the pair. -/
theorem weight_int {q n : ℕ} (hq : q ≤ n) (hu : Load m n u) : Integrable (fun z : Pair => size z^q*binaryDensity u z) ∧
    (∫ z : Pair, size z^q*binaryDensity u z) ≤ 2^q*m^2 := by
  have hj := hu.low hq
  obtain ⟨i₁,e₁⟩ := two_one hj.int hj.int
  have hle (z : Pair) : size z^q*binaryDensity u z ≤ 2^q*((lift (left z)^q*u (left z))*(lift (right z)^q*u (right z))) := by
    have := mul_le_mul_of_nonneg_right (size_power z q) (pair_nn hu.nn z)
    rw [binary_split] at this ⊢
    linarith
  have hi : Integrable (fun z : Pair => size z^q*binaryDensity u z) := (i₁.const_mul _).mono'
    ((size_meas q).mul (binary_measurable hu.meas)).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith [size_one z]) _) (pair_nn hu.nn z))]
      exact hle z)
  refine ⟨hi,(integral_mono hi (i₁.const_mul _) hle).trans ?_⟩
  rw [integral_const_mul,e₁,sq]
  have h0 : 0 ≤ ∫ v, lift v^q*u v := integral_nonneg fun v => mul_nonneg (pow_nonneg (lift_pos v).le _) (hu.nn v)
  exact mul_le_mul_of_nonneg_left (mul_le_mul hj.mom hj.mom h0 hu.nonneg) (by positivity)

theorem denseQ_int {q n : ℕ} (hq : q ≤ n) (hu : Load m n u) {g : Density} (hgm : Measurable g) (hg : ∀ v, 0 < g v) :
    Integrable (fun z => size z^q*denseQ q u g z) := by
  refine (weight_int hq hu).1.mono' ((size_meas q).mul (denseQ_meas hu.meas hgm)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have hs : 0 ≤ size z^q := pow_nonneg (by linarith [size_one z]) _
  rw [Real.norm_of_nonneg (mul_nonneg hs (denseQ_bounds hu.nn hg z).1)]
  exact mul_le_mul_of_nonneg_left (denseQ_bounds hu.nn hg z).2 hs

/-- The kept pairs against the singular weight. -/
theorem keptQ_int (hl : -4 ≤ γ) (hg0 : γ < 0) {q : ℕ} (hq : 1 ≤ q) (hA : 0 < A) {g : Density} (hg : Held A m (18*q) g)
    (hu : Load m (18*q) u) :
    Integrable (fun z : Pair => size z^q*‖z.2‖^(γ+2)*keptQ q u g z) ∧ Integrable (fun z : Pair => ‖z.2‖^(γ+2)*keptQ q u g z) := by
  have h9 : 9*q ≤ 18*q := by omega
  have gn (v : Vel) : 0 ≤ g v := (hg.pos v).le
  have hi := (major_int (q := q) (hg.load.zero.1.const_mul (32*A)) (hu.low h9).int (hu.low h9).int).1
  have hpm : Measurable (fun z : Pair => ‖z.2‖^(γ+2)) := by fun_prop
  have hkm := keptQ_meas (q := q) hu.meas hg.meas
  have hb : ∀ᵐ z : Pair, size z^q*‖z.2‖^(γ+2)*keptQ q u g z ≤ major q (fun v => 32*A*g v) u u z := by
    filter_upwards [pair_ae hg.le,pair_norm_pos] with z hA' hz
    refine major_le hl hg0 hq (fun v => by have := gn v; positivity) hu.nn hu.nn hz (keptQ_bounds hu.nn hg.pos z).1
      (fun h => ?_) fun _ => (keptQ_bounds hu.nn hg.pos z).2.1
    have h₁ := (keptQ_bounds hu.nn hg.pos z).2.2 h
    rw [binary_split] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (show g (right z) ≤ A from hA'.2) (gn (left z))
    have := gn (right z)
    have : 0 ≤ 32*A*g (right z) := by positivity
    linarith
  have hn (z : Pair) : 0 ≤ ‖z.2‖^(γ+2)*keptQ q u g z :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (keptQ_bounds hu.nn hg.pos z).1
  have h1 (z : Pair) : 1 ≤ size z^q := one_le_pow₀ (size_one z)
  refine ⟨hi.mono' (((size_meas q).mul hpm).mul hkm).aestronglyMeasurable (hb.mono fun z hz => ?_),
    hi.mono' (hpm.mul hkm).aestronglyMeasurable (hb.mono fun z hz => ?_)⟩
  · rw [Real.norm_of_nonneg (by rw [mul_assoc]; exact mul_nonneg (by linarith [h1 z]) (hn z))]
    exact hz
  · rw [Real.norm_of_nonneg (hn z)]
    rw [mul_assoc] at hz
    exact (le_mul_of_one_le_left (hn z) (h1 z)).trans hz

/-- The estimate at one time for the Boltzmann equation, with a cut of the angles near the ends. -/
theorem level_grow (hl : -4 ≤ γ) (hg : γ < 0) (hb : Good b) (R B A m : ℝ) (hA : 0 < A) (κ : ℕ) : ∃ C, 0 ≤ C ∧
    ∀ M φ u : Density, ExactMaxwellian M → Rise φ B κ → (∃ B', Mild φ B') → (∀ v, |φ v| ≤ R) →
    Held A m (18*(2*κ+2)) (tilt M φ) → Load m (18*(2*κ+2)) u →
    productionB (power γ b) u < ⊤ → ∀ η : ℝ, 0 < η →
    -(productionB (power γ b) u).toReal - pairingB γ b φ u ≤
      (∫ z : Pair, keptQ (2*κ+2) u (tilt M φ) z * gainB γ b η φ z)/2 +
      C * (∫ z, size z^(2*κ+2)*denseQ (2*κ+2) u (tilt M φ) z) +
      C * (rateMass (fun θ => ends η b θ * bow θ^2) * ∫ z : Pair, size z^(2*κ+2) * binaryDensity u z) := by
  obtain ⟨C,hC,hpt⟩ := collision_grow hl hg R B κ
  refine ⟨C*(rateMass (fun θ => b θ * bow θ^2)+1),mul_nonneg hC (add_nonneg ENNReal.toReal_nonneg zero_le_one),
    fun M φ u hM hφ hmild hφb hgH hu' hD η hη => ?_⟩
  set q := 2*κ+2
  have hu : Admissible u := hu'.admissible (by omega)
  obtain ⟨B',hB'⟩ := hmild
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hφb 0)
  let R' := max B' R
  have hφ' : Mild φ R' := hB'.mono (le_max_left _ _)
  have hφb' (v : Vel) : |φ v| ≤ R' := (hφb v).trans (le_max_right _ _)
  set g := tilt M φ with hgd
  have hK := (keptQ_int hl hg (by omega) hA hgH hu').2
  have hpm : Measurable (fun z : Pair => ‖z.2‖^(γ+2)) := by fun_prop
  have hKm : Measurable (fun z : Pair => ‖z.2‖^(γ+2) * keptQ q u g z) := hpm.mul (keptQ_meas hu.1 hgH.meas)
  have hN := denseQ_int (q := q) (by omega) hu' hgH.meas hgH.pos
  have hNm : Measurable (fun z => size z^q*denseQ q u g z) := (size_meas q).mul (denseQ_meas hu.1 hgH.meas)
  have hEm : Measurable (fun z : Pair => size z^q * binaryDensity u z) := (size_meas q).mul (binary_measurable hu.1)
  have hE := (weight_int (q := q) (by omega) hu').1
  have ht := trim_rate hb hη
  have r₁ := bow_rate hb.meas hb.nn hb.fin
  have r₂ : Rate (fun θ => ends η b θ * bow θ^2) := by
    refine bow_rate (ends_meas hb.meas η) (ends_nn hb.nn η) (lt_of_le_of_lt (lintegral_mono_ae ?_) hb.fin)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : ends η b θ ≤ b θ := by unfold ends; split_ifs <;> [exact hb.nn θ; exact le_rfl]
    have h₂ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    gcongr
  obtain ⟨i₁,e₁⟩ := rate_int ht (share_meas hφ') (share_bound hφ' hφb') hKm hK
  obtain ⟨i₂,e₂⟩ := rate_swap ht (share_meas hφ') (share_bound hφ' hφb') hKm hK
  obtain ⟨i₃,e₃⟩ := const_rate r₁ hNm hN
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
  obtain ⟨A',_,hmaj⟩ := boltz_majorant hl hg hb R' (mass u + energy u)
  have i₆ : Integrable (fluxDensity γ b φ u) collisionLaw := by
    refine (hmaj u hu le_rfl hD).1.abs.mono' (((rate_meas hb.meas).mul
      ((incoming_meas hu.1).sub (outgoing_meas hu.1))).mul hφ'.jump_meas).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have h0 : 0 ≤ jumpBound R' z := (abs_nonneg _).trans (jump_le hφ' z)
    rw [Real.norm_eq_abs,fluxDensity,abs_mul,abs_mul (rateAt (power γ b) z * (incoming u z - outgoing u z)),
      abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (jump_le hφ' z) (abs_nonneg _)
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
  have l₂ : (∫ p : Pair, (∫ σ, trim η b (angle p.2 σ) * share φ (p,σ) ∂sphereLaw) * (‖p.2‖^(γ+2) * keptQ q u g p)) =
      ∫ z : Pair, keptQ q u g z * gainB γ b η φ z := by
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
  have hsn (z : Pair) : 0 ≤ size z^q := pow_nonneg (by linarith [size_one z]) _
  have n₁ : 0 ≤ ∫ z, size z^q*denseQ q u g z := integral_nonneg fun z => mul_nonneg (hsn z) (denseQ_bounds hu.2.1 hgH.pos z).1
  have n₂ : 0 ≤ ∫ z : Pair, size z^q * binaryDensity u z := integral_nonneg fun z => mul_nonneg (hsn z) (binary_nn hu z)
  have n₃ : 0 ≤ rateMass (fun θ => ends η b θ * bow θ^2) := ENNReal.toReal_nonneg
  have n₄ : 0 ≤ rateMass (fun θ => b θ * bow θ^2) := ENNReal.toReal_nonneg
  have m₁ : 0 ≤ C * (rateMass (fun θ => b θ * bow θ^2) * ∫ z, size z^q*denseQ q u g z) := by positivity
  have m₂ : 0 ≤ C * ∫ z, size z^q*denseQ q u g z := by positivity
  have m₃ : 0 ≤ C * (rateMass (fun θ => ends η b θ * bow θ^2) * ∫ z : Pair, size z^q * binaryDensity u z) := by positivity
  have m₄ : 0 ≤ (C*rateMass (fun θ => b θ * bow θ^2)) *
      (rateMass (fun θ => ends η b θ * bow θ^2) * ∫ z : Pair, size z^q * binaryDensity u z) := by positivity
  linarith

/-- The gain has only a mild singularity, with a weight that grows. -/
theorem gain_grow (hb : Good b) (γ R B : ℝ) (κ : ℕ) : ∃ Q, 0 ≤ Q ∧ ∀ φ, Rise φ B κ → (∀ v, |φ v| ≤ R) → ∀ η > 0,
    ∀ z : Pair, 0 < ‖z.2‖ → |gainB γ b η φ z| ≤ Q * (size z^(2*κ+2)*‖z.2‖^(γ+2)) := by
  obtain ⟨D,hD,hrise⟩ := rise_bow κ
  refine ⟨rateMass (fun θ => b θ * bow θ^2)*(3*(D*|B|)+2*Real.exp (4*R)*(D*|B|)^2),
    mul_nonneg ENNReal.toReal_nonneg (by positivity),fun φ h hφ η hη z hz => ?_⟩
  have := sphere_prob
  have hB0 := h.nn
  rw [abs_of_nonneg hB0]
  let S := D*B*size z^κ
  have hS : 0 ≤ S := by have := size_one z; positivity
  let C₁ := 3*S + 2*Real.exp (4*R)*S^2
  have hC₁ : 0 ≤ C₁ := by positivity
  have hk : z.2 ≠ 0 := norm_pos_iff.mp hz
  have ht := trim_rate hb hη
  have hjm : Measurable (jump φ) := jump_measurable h.smooth.continuous.measurable
  let E (σ : Direction) := Real.exp (jump φ (z,σ)) - 1
  let τ := dirMap (axialTurn z.2)
  have hEm : Measurable E := (hjm.comp measurable_prodMk_left).exp.sub_const 1
  have hτm : Measurable τ := (dirMap_continuous _).measurable
  have hEb (σ) : |E σ| ≤ Real.exp (4*R) * (4*R) := (exp_first (jump_four hφ (z,σ))).trans
    (mul_le_mul_of_nonneg_left (jump_four hφ (z,σ)) (Real.exp_pos _).le)
  have i₁ := ht.fint hk hEm hEb
  have i₂ := ht.fint hk (hEm.comp hτm) (fun σ => hEb (τ σ))
  have hax : axialTurn z.2 z.2 = z.2 :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.subset_span (mem_singleton z.2))
  have e₁ := turn_rate ht.meas (axialTurn z.2) hax hEm
  have r₁ := bow_rate hb.meas hb.nn hb.fin
  have i₃ := r₁.wint hk
  have hpt (σ : Direction) : ‖trim η b (angle z.2 σ) * E σ + trim η b (angle z.2 σ) * (E ∘ τ) σ‖ ≤
      (b (angle z.2 σ) * bow (angle z.2 σ)^2) * (C₁*‖z.2‖^2) := by
    have h₁ : |axialJump φ (z,σ)| ≤ 3*S*(bow (angle z.2 σ)^2*‖z.2‖^2) := (hrise φ B h (z,σ)).2.2
    have h₂ := exp_remainder (jump_four hφ (z,σ))
    have h₃ := exp_remainder (jump_four hφ (z,τ σ))
    have h₄ := pow_le_pow_left₀ (abs_nonneg _) (hrise φ B h (z,σ)).1 2
    have h₅ := pow_le_pow_left₀ (abs_nonneg _) (hrise φ B h (z,τ σ)).1 2
    rw [sq_abs] at h₄ h₅
    have hi : impact (z,τ σ) = impact (z,σ) := axialTurn_angle z.2 σ
    rw [hi] at h₅
    have hsum : |E σ + E (τ σ)| ≤ C₁*(bow (angle z.2 σ)^2*‖z.2‖^2) := by
      have e : E σ + E (τ σ) = axialJump φ (z,σ) + (Real.exp (jump φ (z,σ)) - 1 - jump φ (z,σ)) +
          (Real.exp (jump φ (z,τ σ)) - 1 - jump φ (z,τ σ)) := by
        simp only [E]
        change _ = (jump φ (z,σ) + jump φ (z,τ σ)) + _ + _
        ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans ?_)
      have p₁ := mul_le_mul_of_nonneg_left h₄ (Real.exp_pos (4*R)).le
      have p₂ := mul_le_mul_of_nonneg_left h₅ (Real.exp_pos (4*R)).le
      change Real.exp (4*R)*jump φ (z,σ)^2 ≤ Real.exp (4*R)*(S*(bow (angle z.2 σ)*‖z.2‖))^2 at p₁
      change Real.exp (4*R)*jump φ (z,τ σ)^2 ≤ Real.exp (4*R)*(S*(bow (angle z.2 σ)*‖z.2‖))^2 at p₂
      simp only [C₁]
      linarith
    rw [← mul_add,norm_mul,Real.norm_of_nonneg (ht.nn _),Real.norm_eq_abs]
    refine (mul_le_mul (trim_le hb.nn η _) hsum (abs_nonneg _) (hb.nn _)).trans (le_of_eq (by ring))
  have h₁ := norm_integral_le_of_norm_le (i₃.mul_const (C₁*‖z.2‖^2)) (ae_of_all _ hpt)
  rw [integral_add i₁ i₂,integral_mul_const,rate_total r₁ hk] at h₁
  simp only [Function.comp_apply] at h₁
  rw [e₁,Real.norm_eq_abs] at h₁
  have h₂ : |∫ σ, trim η b (angle z.2 σ) * E σ ∂sphereLaw| ≤
      rateMass (fun θ => b θ * bow θ^2) * (C₁*‖z.2‖^2) := by
    have e : (∫ σ, trim η b (angle z.2 σ) * E σ ∂sphereLaw) + (∫ σ, trim η b (angle z.2 σ) * E σ ∂sphereLaw) =
        2 * ∫ σ, trim η b (angle z.2 σ) * E σ ∂sphereLaw := by ring
    rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₁
    linarith [abs_nonneg (∫ σ, trim η b (angle z.2 σ) * E σ ∂sphereLaw)]
  have hr0 : 0 ≤ rateMass (fun θ => b θ * bow θ^2) := ENNReal.toReal_nonneg
  have hkg : 0 ≤ ‖z.2‖^γ := Real.rpow_nonneg (norm_nonneg _) _
  have hC₁le : C₁ ≤ (3*(D*B)+2*Real.exp (4*R)*(D*B)^2)*size z^(2*κ+2) := by
    obtain ⟨z₁,_,z₃⟩ := size_split z κ
    have a₁ := mul_le_mul_of_nonneg_left z₃ (by positivity : 0 ≤ 3*(D*B))
    have a₂ := mul_le_mul_of_nonneg_left z₁ (by positivity : 0 ≤ 2*Real.exp (4*R)*(D*B)^2)
    simp only [C₁,S]
    linarith
  unfold gainB
  rw [abs_mul,abs_of_nonneg hkg,power_two hz]
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC₁le (sq_nonneg ‖z.2‖)) hr0
  have h₄ := mul_le_mul_of_nonneg_left (h₂.trans h₃) hkg
  exact h₄.trans (le_of_eq (by ring))

end Grow

end Kinetic
end
