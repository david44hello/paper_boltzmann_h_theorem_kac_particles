module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailPrintedMild
public import Kinetic.TailStep

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed
open Tail Graze

variable {c k : Vel} {R : ℝ}

/-- The function L_R as a function of the speed. -/
def lossLevel (R x θ : ℝ) : ℝ := min (θ^2 * x^2 * rise1 (x^2/R^2)) (θ * R * x)
/-- The weight κ_R as a function of the speed. -/
def kappaLevel (R x : ℝ) : ℝ := x^2 * (rise2 (x^2/R^2)/R^2)

theorem lossLevel_nn (hR : 0 < R) {x θ : ℝ} (hx : 0 ≤ x) (h0 : 0 ≤ θ) : 0 ≤ lossLevel R x θ :=
  le_min (mul_nonneg (by positivity) (rise1_nn (by positivity))) (by positivity)

theorem kappaLevel_nn (R x : ℝ) : 0 ≤ kappaLevel R x :=
  mul_nonneg (sq_nonneg _) (div_nonneg (rise2_nn (by positivity)) (sq_nonneg _))

/-- One collision in general, with the size of the energies. -/
theorem single_any {v w y : Vel} {θ : ℝ} (hwv : ‖w‖ ≤ ‖v‖) (hR : 0 < R) (hy : ‖y‖ = ‖v-w‖) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi/2)
    (hs : ‖y-(v-w)‖ ≤ θ*‖v-w‖) : |change R v w y| ≤ 96*(‖v‖^2/R^2)^5*θ*‖v-w‖^2 := by
  have hθ2 : θ ≤ 2 := h1.trans (by linarith [Real.pi_lt_four])
  obtain ⟨a₁,a₂,-⟩ := center_energy v w hy
  have hg := (energy_step hwv y).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg v))
  set g := inner ℝ ((1/2:ℝ) • (v+w)) ((v-w)-y)
  have hR2 : 0 < R^2 := by positivity
  have hw2 : ‖w‖^2 ≤ ‖v‖^2 := pow_le_pow_left₀ (norm_nonneg _) hwv 2
  set a := ‖v‖^2/R^2 with ha'
  have ha : 0 ≤ a := by positivity
  have hN (z : ℝ) (hz : z ∈ Icc 0 (2*a)) : rise2 z ≤ (2*a)^4 := (rise2_pow hz.1).trans (pow_le_pow_left₀ hz.1 hz.2 4)
  have hin {p : Vel} (hp : ‖p‖^2 ≤ 2*‖v‖^2) : ‖p‖^2/R^2 ∈ Icc 0 (2*a) :=
    ⟨by positivity,by rw [ha',← mul_div_assoc]; gcongr⟩
  have r₀ : a ∈ Icc 0 (2*a) := ⟨ha,by linarith⟩
  have r₁ := hin (p := w) (by nlinarith [sq_nonneg ‖v‖])
  have r₂ := hin (p := (1/2:ℝ) • (v+w) + (1/2:ℝ) • y) (by nlinarith [sq_nonneg ‖(1/2:ℝ) • (v+w) - (1/2:ℝ) • y‖])
  have r₃ := hin (p := (1/2:ℝ) • (v+w) - (1/2:ℝ) • y) (by nlinarith [sq_nonneg ‖(1/2:ℝ) • (v+w) + (1/2:ℝ) • y‖])
  have t₁ := abs_le.mp (rise_taylor le_rfl hN r₀ r₂)
  have t₂ := abs_le.mp (rise_taylor le_rfl hN r₁ r₃)
  have t₃ := rise1_lip le_rfl hN r₁ r₀
  have q₁ : ‖(1/2:ℝ) • (v+w) + (1/2:ℝ) • y‖^2/R^2 - a = -(g/R^2) := by rw [a₁,ha']; ring
  have q₂ : ‖(1/2:ℝ) • (v+w) - (1/2:ℝ) • y‖^2/R^2 - ‖w‖^2/R^2 = g/R^2 := by rw [a₂]; ring
  rw [q₁] at t₁
  rw [q₂] at t₂
  have e : change R v w y = R^2*
      ((rise (‖(1/2:ℝ) • (v+w) + (1/2:ℝ) • y‖^2/R^2) - rise a - rise1 a*(-(g/R^2))) +
       (rise (‖(1/2:ℝ) • (v+w) - (1/2:ℝ) • y‖^2/R^2) - rise (‖w‖^2/R^2) - rise1 (‖w‖^2/R^2)*(g/R^2))) -
       g*(rise1 a - rise1 (‖w‖^2/R^2)) := by
    unfold change phiR
    rw [← ha']
    field_simp
    ring
  have d₁ : |a - ‖w‖^2/R^2| ≤ 2*‖v-w‖*‖v‖/R^2 := by
    rw [ha',← sub_div,abs_div,abs_of_pos hR2]
    gcongr
    have h₃ : ‖v‖^2 - ‖w‖^2 = (‖v‖-‖w‖)*(‖v‖+‖w‖) := by ring
    rw [h₃,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖v‖+‖w‖)]
    calc |‖v‖-‖w‖| * (‖v‖+‖w‖) ≤ ‖v-w‖*(2*‖v‖) := mul_le_mul (abs_norm_sub_norm_le v w) (by linarith) (by positivity) (norm_nonneg _)
      _ = _ := by ring
  have hN0 : 0 ≤ (2*a)^4 := by positivity
  have b₁ : |g*(rise1 a - rise1 (‖w‖^2/R^2))| ≤ (‖v‖*(θ*‖v-w‖))*((2*a)^4*(2*‖v-w‖*‖v‖/R^2)) := by
    rw [abs_mul]
    exact mul_le_mul hg (t₃.trans (mul_le_mul_of_nonneg_left d₁ hN0)) (abs_nonneg _) (by positivity)
  have b₂ : g^2 ≤ (‖v‖*(θ*‖v-w‖))^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hg 2
  have ev : ‖v‖^2 = R^2*a := by rw [ha']; field_simp
  have c₁ : (‖v‖*(θ*‖v-w‖))*((2*a)^4*(2*‖v-w‖*‖v‖/R^2)) = 32*a^4*(‖v‖^2/R^2)*θ*‖v-w‖^2 := by ring
  rw [c₁,← ha'] at b₁
  have b₃ : R^2*(2*((2*a)^4*(g/R^2)^2)) ≤ 64*a^5*θ*‖v-w‖^2 := by
    have e₁ : R^2*(2*((2*a)^4*(g/R^2)^2)) = 32*a^4*g^2/R^2 := by field_simp; ring
    rw [e₁]
    calc 32*a^4*g^2/R^2 ≤ 32*a^4*(‖v‖*(θ*‖v-w‖))^2/R^2 := by gcongr
      _ = 32*a^4*(‖v‖^2/R^2)*(θ*θ)*‖v-w‖^2 := by ring
      _ = 32*a^5*(θ*θ)*‖v-w‖^2 := by rw [← ha']; ring
      _ ≤ 32*a^5*(θ*2)*‖v-w‖^2 := by gcongr
      _ = _ := by ring
  have b₄ : R^2*|(rise (‖(1/2:ℝ) • (v+w) + (1/2:ℝ) • y‖^2/R^2) - rise a - rise1 a*(-(g/R^2))) +
       (rise (‖(1/2:ℝ) • (v+w) - (1/2:ℝ) • y‖^2/R^2) - rise (‖w‖^2/R^2) - rise1 (‖w‖^2/R^2)*(g/R^2))| ≤ R^2*(2*((2*a)^4*(g/R^2)^2)) := by
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) hR2.le <;> nlinarith
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos hR2]
  have e₂ : 32*a^4*a*θ*‖v-w‖^2 = 32*a^5*θ*‖v-w‖^2 := by ring
  rw [e₂] at b₁
  linarith

/-- All bounds for two opposite collisions of one pair. -/
structure Level (R : ℝ) (p : Pair) (θ j J : ℝ) : Prop where
  slow : slow p ≤ 1/2^33 * min (fast p) R → J ≤ -(lossLevel R (fast p) θ/2^27)
  upper : J ≤ 2^15 * lossLevel R (fast p) θ
  near : ‖p.2‖ ≤ fast p/2 → |j| ≤ 2^23*θ*‖p.2‖^2*kappaLevel R (fast p) ∧ |J| ≤ 2^24*θ^2*‖p.2‖^2*kappaLevel R (fast p)
  any : |j| ≤ 96*((fast p)^2/R^2)^5*θ*‖p.2‖^2

theorem part_bow (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) : (1 - Real.cos (bow θ))/2 = part θ ∧ 0 ≤ bow θ ∧ bow θ ≤ Real.pi/2 := by
  unfold bow part
  rcases le_total θ (Real.pi/2) with h | h
  · rw [min_eq_left (by linarith)]
    have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) h
    rw [min_eq_left (by linarith)]
    exact ⟨rfl,h0,h⟩
  · rw [min_eq_right (by linarith),Real.cos_pi_sub]
    have := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [Real.pi_pos])
    rw [min_eq_right (by linarith)]
    exact ⟨by ring,by linarith,by linarith⟩

theorem jump_change (R : ℝ) (c k : Vel) (σ : Direction) :
    jump (phiR R) ((c,k),σ) = change R (c + (1/2:ℝ) • k) (c - (1/2:ℝ) • k) (‖k‖ • σ.val) := by
  have e : (1/2:ℝ) • ((c + (1/2:ℝ) • k) + (c - (1/2:ℝ) • k)) = c := by module
  unfold jump pairTest change
  rw [e]
  ring

theorem change_same (R : ℝ) (v w : Vel) : change R v w (v-w) = 0 := by
  have e₁ : (1/2:ℝ) • (v+w) + (1/2:ℝ) • (v-w) = v := by module
  have e₂ : (1/2:ℝ) • (v+w) - (1/2:ℝ) • (v-w) = w := by module
  unfold change
  rw [e₁,e₂]
  ring

theorem level_standard (hR : 0 < R) (hk : k ≠ 0) (hwv : ‖c - (1/2:ℝ) • k‖ ≤ ‖c + (1/2:ℝ) • k‖) (σ : Direction)
    (hθ : angle k σ ≤ Real.pi/2) : Level R (c,k) (angle k σ) (jump (phiR R) ((c,k),σ)) (axialJump (phiR R) ((c,k),σ)) := by
  have hf : fast (c,k) = ‖c + (1/2:ℝ) • k‖ := max_eq_left hwv
  have hs : slow (c,k) = ‖c - (1/2:ℝ) • k‖ := min_eq_right hwv
  have h0 : 0 ≤ angle k σ := Real.arccos_nonneg _
  set v := c + (1/2:ℝ) • k with hv
  set w := c - (1/2:ℝ) • k with hw
  have evw : v-w = k := by rw [hv,hw]; module
  have hyn : ‖‖k‖ • σ.val‖ = ‖k‖ := norm_direction_scaled k σ
  have hflip := step_flip hk σ
  have hj := jump_change R c k σ
  have hj' := jump_change R c k (dirMap (axialTurn k) σ)
  rw [← hv,← hw] at hj hj'
  have hJ : axialJump (phiR R) ((c,k),σ) = jump (phiR R) ((c,k),σ) + jump (phiR R) ((c,k),dirMap (axialTurn k) σ) := rfl
  have hy₂ : ‖k‖ • (dirMap (axialTurn k) σ).val = (2*Real.cos (angle k σ)) • k - ‖k‖ • σ.val := by
    have : ‖k‖ • (dirMap (axialTurn k) σ).val = (step k σ + step k (dirMap (axialTurn k) σ)) + (2:ℝ) • k - ‖k‖ • σ.val := by
      unfold step; module
    rw [this,hflip]; module
  have hstep : ‖‖k‖ • σ.val - k‖ ≤ angle k σ*‖k‖ := step_norm k σ
  have hany : |jump (phiR R) ((c,k),σ)| ≤ 96*(‖v‖^2/R^2)^5*angle k σ*‖k‖^2 := by
    have := single_any (y := ‖k‖ • σ.val) hwv hR (by rw [evw,hyn]) h0 hθ (by rw [evw]; exact hstep)
    rwa [evw,← hj] at this
  have hnear : ‖k‖ ≤ ‖v‖/2 → |jump (phiR R) ((c,k),σ)| ≤ 2^23*angle k σ*‖k‖^2*kappaLevel R ‖v‖ := fun hn => by
    have := single_near (y := ‖k‖ • σ.val) hwv (by rw [evw]; exact hn) hR (by rw [evw,hyn]) h0 hθ (by rw [evw]; exact hstep)
    rwa [evw,← hj] at this
  by_cases hz : Real.sin (angle k σ) = 0
  · -- no deflection
    have hθ0 : angle k σ = 0 := by
      by_contra hne
      have hpos : 0 < angle k σ := lt_of_le_of_ne h0 (Ne.symm hne)
      exact (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])).ne' hz
    have hy : ‖k‖ • σ.val = k := by
      rw [hθ0,zero_mul] at hstep
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hstep)
    have z₁ : jump (phiR R) ((c,k),σ) = 0 := by rw [hj,hy]; have := change_same R v w; rwa [evw] at this
    have z₂ : jump (phiR R) ((c,k),dirMap (axialTurn k) σ) = 0 := by
      have : ‖k‖ • (dirMap (axialTurn k) σ).val = v-w := by rw [hy₂,hy,hθ0,Real.cos_zero,evw]; module
      rw [hj',this]; exact change_same R v w
    have zL (x : ℝ) : lossLevel R x (angle k σ) = 0 := by rw [hθ0]; simp [lossLevel]
    rw [hJ,z₁,z₂,add_zero]
    exact ⟨fun _ => by rw [zL]; simp,by rw [zL]; simp,fun _ => by rw [hθ0]; simp,by rw [hθ0]; simp⟩
  · have hsin : 0 < Real.sin (angle k σ) := lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])) (Ne.symm hz)
    let m : Vel := (Real.sin (angle k σ))⁻¹ • (‖k‖ • σ.val - Real.cos (angle k σ) • k)
    have hm₁ : ‖k‖ • σ.val = Real.cos (angle k σ) • (v-w) + Real.sin (angle k σ) • m := by
      simp only [m,smul_smul,mul_inv_cancel₀ hz,one_smul,evw]; module
    have hm₂ : ‖k‖ • (dirMap (axialTurn k) σ).val = Real.cos (angle k σ) • (v-w) - Real.sin (angle k σ) • m := by
      rw [hy₂]
      simp only [m,smul_smul,mul_inv_cancel₀ hz,one_smul,evw]; module
    have hkm : inner ℝ (v-w) m = 0 := by
      rw [evw]
      simp only [m,real_inner_smul_right k _ (_)⁻¹,inner_sub_right,cos_eq hk,real_inner_smul_right k k,real_inner_self_eq_norm_sq]
      ring
    have hmn : ‖m‖ = ‖v-w‖ := by
      rw [evw]
      have h₁ : ‖‖k‖ • σ.val - Real.cos (angle k σ) • k‖^2 = (Real.sin (angle k σ)*‖k‖)^2 := by
        rw [norm_sub_sq_real,hyn,norm_smul,mul_pow,real_inner_smul_right,real_inner_comm,cos_eq hk,Real.norm_eq_abs,sq_abs]
        linear_combination (-‖k‖^2) * Real.sin_sq_add_cos_sq (angle k σ)
      have h₂ := (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h₁
      simp only [m,norm_smul,h₂,Real.norm_of_nonneg (inv_nonneg.mpr hsin.le)]
      field_simp
    have hT := turn_exists v w hmn hkm hR h0 hθ
    have eJ : axialJump (phiR R) ((c,k),σ) = change R v w (Real.cos (angle k σ) • (v-w) + Real.sin (angle k σ) • m) +
        change R v w (Real.cos (angle k σ) • (v-w) - Real.sin (angle k σ) • m) := by rw [hJ,hj,hj',← hm₁,← hm₂]
    refine ⟨fun h => ?_,?_,fun h => ?_,?_⟩
    · rw [eJ,hf]
      rw [hf,hs] at h
      exact pair_slow hT hR h0 hθ h
    · rw [eJ,hf]
      exact pair_upper hT hmn hkm hwv hR h0 hθ
    · rw [hf] at h ⊢
      refine ⟨hnear h,?_⟩
      rw [eJ]
      have := pair_near hmn hkm hwv (by rw [evw]; exact h) hR h0 hθ
      rwa [evw] at this ⊢
    · rw [hf]; exact hany

/-- All bounds for one pair, without an order of the particles. -/
theorem level_pair (hR : 0 < R) (hk : k ≠ 0) (c : Vel) (σ : Direction) :
    Level R (c,k) (bow (angle k σ)) (jump (phiR R) ((c,k),σ)) (axialJump (phiR R) ((c,k),σ)) := by
  obtain ⟨l,τ,hl,hn,hf,hs,hh,hh',hall⟩ := standard_form hk c σ
  have hπ : angle k σ ≤ Real.pi := Real.arccos_le_pi _
  obtain ⟨p₁,p₂,p₃⟩ := part_bow (angle k σ) (Real.arccos_nonneg _) hπ
  have h0 : 0 ≤ angle l τ := Real.arccos_nonneg _
  have hπ' : angle l τ ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos (angle l τ) = Real.cos (bow (angle k σ)) := by
    have h₁ : (1 - Real.cos (angle l τ))/2 = part (angle k σ) := hh
    linarith
  have hang : angle l τ = bow (angle k σ) := Real.injOn_cos ⟨h0,hπ'⟩ ⟨p₂,by linarith [Real.pi_pos]⟩ hcos
  have hwv : ‖c - (1/2:ℝ) • l‖ ≤ ‖c + (1/2:ℝ) • l‖ := by rw [hf,hs]; exact min_le_max
  have h := level_standard hR hl hwv τ (by rw [hang]; exact p₃)
  have hf' : fast (c,l) = fast (c,k) := by rw [← hf]; exact max_eq_left hwv
  have hs' : slow (c,l) = slow (c,k) := by rw [← hs]; exact min_eq_right hwv
  rw [(hall (phiR R)).1,(hall (phiR R)).2,hang] at h
  obtain ⟨a₁,a₂,a₃,a₄⟩ := h
  simp only [hf',hs',hn] at a₁ a₂ a₃ a₄
  exact ⟨a₁,a₂,a₃,a₄⟩

end Kinetic.Printed
end
