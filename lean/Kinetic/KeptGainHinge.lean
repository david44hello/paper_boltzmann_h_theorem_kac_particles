module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFreeMomentum
public import Kinetic.UniqueRate

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Hard.Gain
open Weak Graze Unique

/-! Hard potentials with a cut-off: the energy below a level increases, because fast particles are split by slow ones.
One bounded test function for each level is enough for all moments. -/

variable {γ : ℝ} {b : ℝ → ℝ} {g : Density} {ρ s E : ℝ}

/-- The energy of a particle below the level `ρ`. -/
def hinge (ρ : ℝ) : Density := fun v => min (‖v‖^2) ρ

theorem hinge_meas (ρ : ℝ) : Measurable (hinge ρ) := by unfold hinge; fun_prop
theorem hinge_bdd (hρ : 0 ≤ ρ) (v : Vel) : |hinge ρ v| ≤ ρ := by
  change |min (‖v‖^2) ρ| ≤ ρ
  rw [abs_of_nonneg (le_min (sq_nonneg _) hρ)]
  exact min_le_right _ _

/-- The part that the level `ρ` can lose in one collision. -/
def waste (ρ x y : ℝ) : ℝ := if ρ < x+y then min x y else 0

theorem waste_nn {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ waste ρ x y := by
  unfold waste
  split_ifs
  · exact le_min hx hy
  · exact le_rfl

theorem hinge_one {x y x' y' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : 0 ≤ x') (hy' : 0 ≤ y') (h : x'+y' = x+y) (hρ : 0 ≤ ρ) :
    -waste ρ x y ≤ min x' ρ + min y' ρ - (min x ρ + min y ρ) := by
  unfold waste
  split_ifs with hc
  · have h₁ : ρ ≤ min x' ρ + min y' ρ := by
      rcases le_total x' ρ with a | a <;> rcases le_total y' ρ with c | c <;> simp only [min_eq_left,min_eq_right,a,c] <;> linarith
    rcases le_total x y with a | a
    · rw [min_eq_left a]
      linarith [min_le_left x ρ,min_le_right y ρ]
    · rw [min_eq_right a]
      linarith [min_le_right x ρ,min_le_left y ρ]
  · push Not at hc
    rw [min_eq_left (by linarith : x ≤ ρ),min_eq_left (by linarith : y ≤ ρ),min_eq_left (by linarith : x' ≤ ρ),min_eq_left (by linarith : y' ≤ ρ)]
    linarith

theorem hinge_two {x y x' y' : ℝ} (hx' : ρ ≤ x') (hy' : ρ ≤ y') (hy : y ≤ ρ/2) :
    ρ/2 ≤ min x' ρ + min y' ρ - (min x ρ + min y ρ) := by
  rw [min_eq_right hx',min_eq_right hy']
  linarith [min_le_right x ρ,min_le_left y ρ]

/-- The velocities of the two particles. -/
def fst (p : Pair) : Vel := p.1 + (1/2:ℝ) • p.2
def snd (p : Pair) : Vel := p.1 - (1/2:ℝ) • p.2

theorem fst_sub (p : Pair) : fst p - snd p = p.2 := by unfold fst snd; module

theorem energies (z : Collision) : ‖z.1.1 + (1/2:ℝ) • (‖z.1.2‖ • z.2.val)‖^2 + ‖z.1.1 - (1/2:ℝ) • (‖z.1.2‖ • z.2.val)‖^2 =
    ‖fst z.1‖^2 + ‖snd z.1‖^2 := by
  have hn := norm_direction_scaled z.1.2 z.2
  simp only [fst,snd,norm_add_sq_real,norm_sub_sq_real,norm_smul (1/2:ℝ),hn]
  ring

theorem jump_one (hρ : 0 ≤ ρ) (z : Collision) : -waste ρ (‖fst z.1‖^2) (‖snd z.1‖^2) ≤ jump (hinge ρ) z :=
  hinge_one (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (energies z) hρ

/-- A slow particle splits a fast one, if the angle is neither small nor near the turn back. -/
theorem split_fast (h0 : 0 < s) (h1 : s ≤ 1) (z : Collision) (hσ : |inner ℝ z.1.2 z.2.val| ≤ (1-2*s^2) * ‖z.1.2‖)
    (hw : 4*‖snd z.1‖ ≤ s*‖fst z.1‖) :
    s/2*‖fst z.1‖ ≤ ‖z.1.1 + (1/2:ℝ) • (‖z.1.2‖ • z.2.val)‖ ∧ s/2*‖fst z.1‖ ≤ ‖z.1.1 - (1/2:ℝ) • (‖z.1.2‖ • z.2.val)‖ := by
  let k := z.1.2
  let e := ‖k‖ • z.2.val
  have hn : ‖e‖ = ‖k‖ := norm_direction_scaled k z.2
  have hin : inner ℝ k e = ‖k‖ * inner ℝ k z.2.val := inner_smul_right _ _ _
  have hk0 := norm_nonneg k
  have hσ' := abs_le.mp hσ
  have hi : |inner ℝ k e| ≤ (1-2*s^2) * ‖k‖^2 := by
    rw [hin,abs_mul,abs_of_nonneg hk0]
    calc _ ≤ ‖k‖ * ((1-2*s^2) * ‖k‖) := mul_le_mul_of_nonneg_left hσ hk0
      _ = _ := by ring
  obtain ⟨hi₁,hi₂⟩ := abs_le.mp hi
  have hk : ‖fst z.1‖ - ‖snd z.1‖ ≤ ‖k‖ := by
    have := norm_sub_norm_le (fst z.1) (snd z.1)
    rwa [fst_sub] at this
  have key (x : Vel) (hx : ‖(2:ℝ) • x‖^2 ≥ 4*s^2*‖k‖^2) : s*‖k‖ ≤ ‖x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hx
    refine le_of_sq_le_sq ?_ (norm_nonneg x)
    nlinarith
  have hp : s*‖k‖ ≤ ‖(1/2:ℝ) • (k+e)‖ := by
    refine key _ ?_
    rw [smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul,norm_add_sq_real,hn]
    linarith
  have hm : s*‖k‖ ≤ ‖(1/2:ℝ) • (k-e)‖ := by
    refine key _ ?_
    rw [smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul,norm_sub_sq_real,hn]
    linarith
  have hs := mul_le_mul_of_nonneg_left hk h0.le
  have hsw : s*‖snd z.1‖ ≤ ‖snd z.1‖ := mul_le_of_le_one_left (norm_nonneg _) h1
  constructor
  · have e₁ : z.1.1 + (1/2:ℝ) • (‖z.1.2‖ • z.2.val) = (1/2:ℝ) • (k+e) + snd z.1 := by
      simp only [snd,k,e]
      module
    have h₂ := norm_sub_le_norm_add ((1/2:ℝ) • (k+e)) (snd z.1)
    rw [e₁]
    linarith
  · have e₁ : z.1.1 - (1/2:ℝ) • (‖z.1.2‖ • z.2.val) = (1/2:ℝ) • (k-e) + snd z.1 := by
      simp only [snd,k,e]
      module
    have h₂ := norm_sub_le_norm_add ((1/2:ℝ) • (k-e)) (snd z.1)
    rw [e₁]
    linarith

/-! ### The angles -/

/-- The angles that split a fast particle. -/
def band (b : ℝ → ℝ) (s θ : ℝ) : ℝ := if |Real.cos θ| ≤ 1-2*s^2 then max 0 (b θ) else 0

theorem full_rate (hh : Kinetic.Hard γ b) : Rate fun θ => max 0 (b θ) := by
  refine ⟨measurable_const.max hh.2.2.1.1,fun θ => le_max_left _ _,lt_of_le_of_lt ?_ hh.2.2.2.2⟩
  refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => le_of_eq ?_
  rw [max_eq_right (hh.2.2.1.2.1 θ hθ),Real.rpow_zero,mul_one]

theorem band_le (b : ℝ → ℝ) (s θ : ℝ) : band b s θ ≤ max 0 (b θ) := by
  unfold band
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

theorem band_rate (hh : Kinetic.Hard γ b) (s : ℝ) : Rate (band b s) := by
  refine ⟨Measurable.ite (measurableSet_le (Real.measurable_cos.abs) measurable_const) (full_rate hh).meas measurable_const,
    fun θ => ?_,lt_of_le_of_lt ?_ (full_rate hh).fin⟩
  · unfold band
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  · refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ENNReal.ofReal_le_ofReal ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (band_le b s θ) (Real.sin_pos_of_mem_Ioo hθ).le) (by norm_num)

theorem band_pos (hh : Kinetic.Hard γ b) : ∃ s, 0 < s ∧ s ≤ 1 ∧ 0 < rateMass (band b s) := by
  by_contra hcon
  push Not at hcon
  let r (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
  have hr (n) : 0 < r n := by unfold r; positivity
  have hr1 (n) : r n ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have hz (n : ℕ) : ∀ᵐ θ, θ ∈ Ioo 0 Real.pi → ENNReal.ofReal (band b (r n) θ * Real.sin θ/2) = 0 := by
    have hR := band_rate hh (r n)
    have h₁ : rateMass (band b (r n)) = 0 := le_antisymm (hcon _ (hr n) (hr1 n)) ENNReal.toReal_nonneg
    have h₂ := (ENNReal.toReal_eq_zero_iff _).mp h₁
    have hm : Measurable fun θ => ENNReal.ofReal (band b (r n) θ * Real.sin θ/2) :=
      ((hR.meas.mul Real.measurable_sin).div_const 2).ennreal_ofReal
    exact (setLIntegral_eq_zero_iff measurableSet_Ioo hm).mp (h₂.resolve_right hR.fin.ne)
  have h₂ : angularMoment b 2 = 0 := by
    have hm' : Measurable fun θ => ENNReal.ofReal (b θ * θ^(2:ℝ) * Real.sin θ/2) :=
      (((hh.2.2.1.1.mul (by fun_prop)).mul Real.measurable_sin).div_const 2).ennreal_ofReal
    refine (setLIntegral_eq_zero_iff measurableSet_Ioo hm').mpr ?_
    filter_upwards [ae_all_iff.mpr hz] with θ hθ hmem
    have hs := Real.sin_pos_of_mem_Ioo hmem
    have hc : |Real.cos θ| < 1 := by
      have h₁ := Real.sin_sq_add_cos_sq θ
      rw [← sq_lt_one_iff_abs_lt_one]
      nlinarith
    obtain ⟨n,hn⟩ : ∃ n : ℕ, 2*(r n)^2 < 1 - |Real.cos θ| := by
      have h₁ : Tendsto (fun n : ℕ => 2*(r n)^2) atTop (𝓝 (2*0^2)) := by
        have : Tendsto r atTop (𝓝 0) := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n => one_div _
        exact (this.pow 2).const_mul 2
      rw [zero_pow (by norm_num),mul_zero] at h₁
      exact (h₁.eventually (gt_mem_nhds (by linarith))).exists
    have h₃ := ENNReal.ofReal_eq_zero.mp (hθ n hmem)
    have hb : b θ ≤ 0 := by
      by_contra hn'
      push Not at hn'
      have : band b (r n) θ = max 0 (b θ) := by
        unfold band
        rw [if_pos (by linarith)]
      rw [this,max_eq_right hn'.le] at h₃
      have : 0 < b θ * Real.sin θ/2 := by positivity
      linarith
    have hb0 : b θ = 0 := le_antisymm hb (hh.2.2.1.2.1 θ hmem)
    simp [hb0]
  exact absurd hh.2.2.2.1 (by rw [h₂]; exact lt_irrefl _)

/-! ### The estimate for one density -/

/-- The flux of the fast particles. -/
def far (γ : ℝ) (g : Density) (r : ℝ) : ℝ := ∫ v in {v : Vel | r ≤ ‖v‖^2}, ‖v‖^γ * g v

theorem fast_set (r : ℝ) : MeasurableSet {v : Vel | r ≤ ‖v‖^2} := measurableSet_le measurable_const (by fun_prop)

theorem speed_le (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {x : ℝ} (hx : 0 ≤ x) : x^γ ≤ 1 + x^2 := by
  rcases le_total x 1 with h | h
  · linarith [Real.rpow_le_one hx h h0,sq_nonneg x]
  · have h₁ : x^γ ≤ x^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
    rw [Real.rpow_two] at h₁
    linarith

theorem speed_int (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hg : Admissible g) : Integrable fun v : Vel => ‖v‖^γ * g v := by
  refine (hg.2.2.1.add hg.2.2.2).mono' ((measurable_norm.pow_const γ).mul hg.1).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hg.2.1 v))]
  have := mul_le_mul_of_nonneg_right (speed_le h0 h1 (norm_nonneg v)) (hg.2.1 v)
  simp only [Pi.add_apply]
  linarith

theorem far_nn (hg : Admissible g) (r : ℝ) : 0 ≤ far γ g r :=
  setIntegral_nonneg (fast_set r) fun v _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hg.2.1 v)

theorem far_le (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hg : Admissible g) (r : ℝ) : far γ g r ≤ mass g + energy g := by
  refine (setIntegral_le_integral (speed_int h0 h1 hg) (ae_of_all _ fun v => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hg.2.1 v))).trans ?_
  rw [mass,energy,← integral_add hg.2.2.1 hg.2.2.2]
  refine integral_mono (speed_int h0 h1 hg) (hg.2.2.1.add hg.2.2.2) fun v => ?_
  have := mul_le_mul_of_nonneg_right (speed_le h0 h1 (norm_nonneg v)) (hg.2.1 v)
  simp only [Pi.add_apply]
  linarith

theorem far_eq (γ : ℝ) (g : Density) (r : ℝ) : far γ g r = ∫ v, (if r ≤ ‖v‖^2 then ‖v‖^γ * g v else 0) := by
  rw [far,← integral_indicator (fast_set r)]
  rfl

theorem far_int (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hg : Admissible g) (r : ℝ) :
    Integrable fun v : Vel => if r ≤ ‖v‖^2 then ‖v‖^γ * g v else 0 :=
  (speed_int h0 h1 hg).indicator (fast_set r)

theorem double_speed (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {x : ℝ} (hx : 0 ≤ x) : (2*x)^γ ≤ 2*x^γ := by
  rw [Real.mul_rpow (by norm_num) hx]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx _)
  calc (2:ℝ)^γ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ = 2 := Real.rpow_one 2

theorem half_speed (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (h : x/2 ≤ y) : x^γ/2 ≤ y^γ := by
  have h₁ := double_speed h0 h1 (by linarith : 0 ≤ x/2)
  rw [show 2*(x/2) = x by ring] at h₁
  have h₂ := Real.rpow_le_rpow (by linarith : 0 ≤ x/2) h h0
  linarith

/-- The waste with the rate of a pair. -/
theorem waste_rate (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (v w : Vel) : ‖v-w‖^γ * waste ρ (‖v‖^2) (‖w‖^2) ≤
    2*((if ρ/2 ≤ ‖v‖^2 then ‖v‖^γ else 0) * ‖w‖^2 + (if ρ/2 ≤ ‖w‖^2 then ‖w‖^γ else 0) * ‖v‖^2) := by
  have n₁ : 0 ≤ (if ρ/2 ≤ ‖v‖^2 then ‖v‖^γ else 0) * ‖w‖^2 :=
    mul_nonneg (by split_ifs; exacts [Real.rpow_nonneg (norm_nonneg _) _,le_rfl]) (sq_nonneg _)
  have n₂ : 0 ≤ (if ρ/2 ≤ ‖w‖^2 then ‖w‖^γ else 0) * ‖v‖^2 :=
    mul_nonneg (by split_ifs; exacts [Real.rpow_nonneg (norm_nonneg _) _,le_rfl]) (sq_nonneg _)
  have hn := norm_sub_le v w
  unfold waste
  by_cases hc : ρ < ‖v‖^2 + ‖w‖^2
  swap
  · rw [if_neg hc,mul_zero]
    linarith
  rw [if_pos hc]
  rcases le_total ‖v‖ ‖w‖ with h | h
  · have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    have h₂ : ρ/2 ≤ ‖w‖^2 := by linarith
    have h₃ : ‖v-w‖^γ ≤ 2*‖w‖^γ := (Real.rpow_le_rpow (norm_nonneg _) (by linarith) h0).trans (double_speed h0 h1 (norm_nonneg w))
    have h₄ := mul_le_mul_of_nonneg_right h₃ (sq_nonneg ‖v‖)
    rw [min_eq_left hs]
    rw [if_pos h₂] at n₂ ⊢
    linarith
  · have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    have h₂ : ρ/2 ≤ ‖v‖^2 := by linarith
    have h₃ : ‖v-w‖^γ ≤ 2*‖v‖^γ := (Real.rpow_le_rpow (norm_nonneg _) (by linarith) h0).trans (double_speed h0 h1 (norm_nonneg v))
    have h₄ := mul_le_mul_of_nonneg_right h₃ (sq_nonneg ‖w‖)
    rw [min_eq_right hs]
    rw [if_pos h₂] at n₁ ⊢
    linarith

/-- At least half of the particles are slow. -/
theorem slow_half (hg : Admissible g) (h1 : mass g = 1) (hE : energy g ≤ E) (hE0 : 0 ≤ E) :
    1/2 ≤ ∫ v, (if ‖v‖^2 ≤ 2*E+1 then g v else 0) := by
  have hs : MeasurableSet {v : Vel | ‖v‖^2 ≤ 2*E+1} := measurableSet_le (by fun_prop) measurable_const
  have hi : Integrable fun v : Vel => if ‖v‖^2 ≤ 2*E+1 then g v else 0 := hg.2.2.1.indicator hs
  have hle : mass g - energy g/(2*E+1) ≤ ∫ v, (if ‖v‖^2 ≤ 2*E+1 then g v else 0) := by
    rw [mass,energy,← integral_div,← integral_sub hg.2.2.1 (hg.2.2.2.div_const _)]
    refine integral_mono (hg.2.2.1.sub (hg.2.2.2.div_const _)) hi fun v => ?_
    have hv := hg.2.1 v
    change g v - ‖v‖^2 * g v/(2*E+1) ≤ if ‖v‖^2 ≤ 2*E+1 then g v else 0
    split_ifs with hc
    · have : 0 ≤ ‖v‖^2 * g v/(2*E+1) := by positivity
      linarith
    · push Not at hc
      rw [sub_nonpos,le_div_iff₀ (by positivity),mul_comm]
      exact mul_le_mul_of_nonneg_right hc.le hv
  rw [h1] at hle
  have : energy g/(2*E+1) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- The energy below the level `ρ` increases by the flux of the particles far above it, up to the flux of the
particles above `ρ/2`. -/
theorem hinge_gain (hh : Kinetic.Hard γ b) : ∃ c₀ > (0:ℝ), ∃ C₀ ≥ (0:ℝ), ∃ L ≥ (1:ℝ), ∀ E ≥ 0, ∀ g, Admissible g → mass g = 1 →
    energy g ≤ E → ∀ ρ ≥ 4*(2*E+1), c₀*ρ*far γ g (L*ρ) - C₀*E*far γ g (ρ/2) ≤ pairingB γ b (hinge ρ) g := by
  obtain ⟨h0,h1,-⟩ := id hh
  obtain ⟨A,hA⟩ := Free.ample_of_hard hh
  obtain ⟨s,hs,hs1,hB⟩ := band_pos hh
  let B := rateMass (band b s)
  let Λ := rateMass fun θ => max 0 (b θ)
  have hΛ : 0 ≤ Λ := ENNReal.toReal_nonneg
  refine ⟨B/16,by positivity,2*Λ,by positivity,4/s^2,(one_le_div (by positivity)).mpr (by nlinarith),fun E hE g hg hm hgE ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  -- the gain and the loss as functions of the pair
  let S (v w : Vel) : ℝ := if 4/s^2*ρ ≤ ‖v‖^2 ∧ ‖w‖^2 ≤ 2*E+1 then ‖v-w‖^γ else 0
  let Z (v w : Vel) : ℝ := ‖v-w‖^γ * waste ρ (‖v‖^2) (‖w‖^2)
  have hsp (v w : Vel) : 0 ≤ ‖v-w‖^γ := Real.rpow_nonneg (norm_nonneg _) _
  have hS0 (v w) : 0 ≤ S v w := by simp only [S]; split_ifs; exacts [hsp v w,le_rfl]
  have hZ0 (v w) : 0 ≤ Z v w := mul_nonneg (hsp v w) (waste_nn (sq_nonneg _) (sq_nonneg _))
  have hSm : Measurable (Function.uncurry S) := by
    have s₁ : MeasurableSet {q : Vel × Vel | 4/s^2*ρ ≤ ‖q.1‖^2} := measurableSet_le measurable_const (by fun_prop)
    have s₂ : MeasurableSet {q : Vel × Vel | ‖q.2‖^2 ≤ 2*E+1} := measurableSet_le (by fun_prop) measurable_const
    exact Measurable.ite (s₁.inter s₂) (by fun_prop : Measurable fun q : Vel × Vel => ‖q.1-q.2‖^γ) measurable_const
  have hZm : Measurable (Function.uncurry Z) := by
    have h₁ : Measurable fun q : Vel × Vel => waste ρ (‖q.1‖^2) (‖q.2‖^2) :=
      Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
    exact (by fun_prop : Measurable fun q : Vel × Vel => ‖q.1-q.2‖^γ).mul h₁
  let pr (p : Pair) : Vel × Vel := (fst p,snd p)
  have hpr : Measurable pr := by unfold pr fst snd; fun_prop
  have hbm := binary_measurable hg.1
  have hbn (p : Pair) : 0 ≤ binaryDensity g p := mul_nonneg (hg.2.1 _) (hg.2.1 _)
  -- integrability after the change of variables
  have hprod {F : Vel → Vel → ℝ} (hFm : Measurable (Function.uncurry F)) (hF : Integrable fun x : Vel × Vel => F x.1 x.2 * (g x.1 * g x.2)) :
      Integrable (fun p : Pair => F (fst p) (snd p) * binaryDensity g p) ∧
        (∫ p : Pair, F (fst p) (snd p) * binaryDensity g p) = ∫ x : Vel × Vel, F x.1 x.2 * (g x.1 * g x.2) :=
    ⟨(coordinate_volume.integrable_comp_of_integrable hF).congr (ae_of_all _ fun p => rfl),
      (integral_congr_ae (ae_of_all _ fun p => rfl)).trans (coordinate_volume.integral_comp' (fun x : Vel × Vel => F x.1 x.2 * (g x.1 * g x.2)))⟩
  let a₁ (v : Vel) := (if ρ/2 ≤ ‖v‖^2 then ‖v‖^γ * g v else 0)
  let a₂ (v : Vel) := ‖v‖^2 * g v
  have i₁ : Integrable a₁ := far_int h0 h1 hg _
  have i₂ : Integrable a₂ := hg.2.2.2
  have i₃ : Integrable fun x : Vel × Vel => a₁ x.1 * a₂ x.2 := i₁.mul_prod i₂
  have i₄ : Integrable fun x : Vel × Vel => a₂ x.1 * a₁ x.2 := i₂.mul_prod i₁
  have hZi : Integrable fun x : Vel × Vel => 2*(a₁ x.1 * a₂ x.2 + a₂ x.1 * a₁ x.2) := (i₃.add i₄).const_mul 2
  have hZle (x : Vel × Vel) : Z x.1 x.2 * (g x.1 * g x.2) ≤ 2*(a₁ x.1 * a₂ x.2 + a₂ x.1 * a₁ x.2) := by
    refine (mul_le_mul_of_nonneg_right (waste_rate h0 h1 x.1 x.2) (mul_nonneg (hg.2.1 _) (hg.2.1 _))).trans (le_of_eq ?_)
    simp only [a₁,a₂]
    split_ifs <;> ring
  have hgg : Measurable fun x : Vel × Vel => g x.1 * g x.2 := (hg.1.comp measurable_fst).mul (hg.1.comp measurable_snd)
  have hZ' : Integrable fun x : Vel × Vel => Z x.1 x.2 * (g x.1 * g x.2) :=
    hZi.mono' (hZm.mul hgg).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (hZ0 _ _) (mul_nonneg (hg.2.1 _) (hg.2.1 _)))]
      exact hZle x)
  have hZt : (∫ x : Vel × Vel, Z x.1 x.2 * (g x.1 * g x.2)) ≤ 4*E*far γ g (ρ/2) := by
    refine (integral_mono hZ' hZi hZle).trans ?_
    rw [integral_const_mul,integral_add i₃ i₄]
    have e₁ : (∫ x : Vel × Vel, a₁ x.1 * a₂ x.2) = far γ g (ρ/2) * energy g := by
      rw [far_eq]
      exact integral_prod_mul (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel)) a₁ a₂
    have e₂ : (∫ x : Vel × Vel, a₂ x.1 * a₁ x.2) = energy g * far γ g (ρ/2) := by
      rw [far_eq]
      exact integral_prod_mul (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel)) a₂ a₁
    rw [e₁,e₂]
    have := mul_le_mul_of_nonneg_left hgE (far_nn (γ := γ) hg (ρ/2))
    linarith
  -- the gain
  let c₁ (v : Vel) := (if 4/s^2*ρ ≤ ‖v‖^2 then ‖v‖^γ * g v else 0)
  let c₂ (v : Vel) := (if ‖v‖^2 ≤ 2*E+1 then g v else 0)
  have j₁ : Integrable c₁ := far_int h0 h1 hg _
  have s₃ : MeasurableSet {v : Vel | ‖v‖^2 ≤ 2*E+1} := measurableSet_le (by fun_prop) measurable_const
  have j₂ : Integrable c₂ := hg.2.2.1.indicator s₃
  have hc₁ (v) : 0 ≤ c₁ v := by simp only [c₁]; split_ifs; exacts [mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hg.2.1 v),le_rfl]
  have hslow (v w : Vel) (hv : 4/s^2*ρ ≤ ‖v‖^2) (hw : ‖w‖^2 ≤ 2*E+1) : 4*‖w‖ ≤ s*‖v‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h₁ : 4*ρ ≤ s^2*‖v‖^2 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hv
      linarith
    rw [mul_pow,mul_pow]
    linarith
  have hSle (v w : Vel) : S v w ≤ (1 + ‖v‖^2) + (1 + ‖w‖^2) := by
    simp only [S]
    split_ifs
    · have h₁ : ‖v-w‖^γ ≤ ‖v‖^γ + ‖w‖^γ := (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le v w) h0).trans
        (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) h0 h1)
      linarith [speed_le h0 h1 (norm_nonneg v),speed_le h0 h1 (norm_nonneg w)]
    · positivity
  have hSi : Integrable fun x : Vel × Vel => S x.1 x.2 * (g x.1 * g x.2) := by
    have k₁ : Integrable fun v => (1+‖v‖^2) * g v := Tail.moment_int hg
    refine ((k₁.mul_prod hg.2.2.1).add (hg.2.2.1.mul_prod k₁)).mono' (hSm.mul hgg).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hS0 _ _) (mul_nonneg (hg.2.1 _) (hg.2.1 _)))]
    refine (mul_le_mul_of_nonneg_right (hSle x.1 x.2) (mul_nonneg (hg.2.1 _) (hg.2.1 _))).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    ring
  have hSt : far γ g (4/s^2*ρ)/4 ≤ ∫ x : Vel × Vel, S x.1 x.2 * (g x.1 * g x.2) := by
    have h₁ : (∫ x : Vel × Vel, 1/2*(c₁ x.1 * c₂ x.2)) ≤ ∫ x : Vel × Vel, S x.1 x.2 * (g x.1 * g x.2) := by
      refine integral_mono ((j₁.mul_prod j₂).const_mul _) hSi fun x => ?_
      simp only [c₁,c₂,S]
      have hgx := mul_nonneg (hg.2.1 x.1) (hg.2.1 x.2)
      have hSx := mul_nonneg (hS0 x.1 x.2) hgx
      simp only [S] at hSx
      by_cases hv : 4/s^2*ρ ≤ ‖x.1‖^2
      · by_cases hw : ‖x.2‖^2 ≤ 2*E+1
        · rw [if_pos hv,if_pos hw,if_pos ⟨hv,hw⟩]
          have h₂ := hslow _ _ hv hw
          have h₃ : ‖x.1‖/2 ≤ ‖x.1-x.2‖ := by
            have := norm_sub_norm_le x.1 x.2
            have := mul_le_of_le_one_left (norm_nonneg x.1) hs1
            linarith [norm_nonneg x.1]
          have h₄ := mul_le_mul_of_nonneg_right (half_speed h0 h1 (norm_nonneg x.1) h₃) hgx
          linarith
        · rw [if_neg hw,mul_zero,mul_zero]
          exact hSx
      · rw [if_neg hv,zero_mul,mul_zero]
        exact hSx
    rw [integral_const_mul] at h₁
    have e₁ : (∫ x : Vel × Vel, c₁ x.1 * c₂ x.2) = far γ g (4/s^2*ρ) * ∫ v, c₂ v := by
      rw [far_eq]
      exact integral_prod_mul (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel)) c₁ c₂
    have h₂ := mul_le_mul_of_nonneg_left (slow_half hg hm hgE hE) (far_nn (γ := γ) hg (4/s^2*ρ))
    rw [e₁] at h₁
    linarith
  -- the collisions
  obtain ⟨k₁,k₂⟩ := hprod hSm hSi
  obtain ⟨l₁,l₂⟩ := hprod hZm hZ'
  have hSpm : Measurable fun p : Pair => S (fst p) (snd p) * binaryDensity g p := (hSm.comp hpr).mul hbm
  have hZpm : Measurable fun p : Pair => Z (fst p) (snd p) * binaryDensity g p := (hZm.comp hpr).mul hbm
  have hone {β : ℝ → ℝ} (hβ : Rate β) {H : Pair → ℝ} (hHm : Measurable H) (hH : Integrable H) :
      Integrable (fun z : Collision => β (impact z) * 1 * H z.1) collisionLaw ∧
        (∫ z : Collision, β (impact z) * 1 * H z.1 ∂collisionLaw) = rateMass β * ∫ p, H p := by
    obtain ⟨m₁,m₂⟩ := rate_int (Φ := fun _ => 1) (C := 1) hβ measurable_const (fun _ => by norm_num) hHm hH
    refine ⟨m₁,m₂.trans ?_⟩
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [pair_norm_pos] with p hp
    simp only [mul_one]
    rw [rate_total hβ (norm_pos_iff.mp hp)]
  obtain ⟨n₁,n₂⟩ := hone (band_rate hh s) hSpm k₁
  obtain ⟨o₁,o₂⟩ := hone (full_rate hh) hZpm l₁
  obtain ⟨q₁,-,q₂⟩ := Free.pairing_half hA hg (hinge_meas ρ) (hinge_bdd hρ0.le)
  have hlow : (∫ z : Collision, (ρ/2*(band b s (impact z) * 1 * (S (fst z.1) (snd z.1) * binaryDensity g z.1)) -
      max 0 (b (impact z)) * 1 * (Z (fst z.1) (snd z.1) * binaryDensity g z.1)) ∂collisionLaw) ≤
      ∫ z, forth γ b g z * jump (hinge ρ) z ∂collisionLaw := by
    refine integral_mono_ae ((n₁.const_mul _).sub o₁) q₁ ?_
    have hkk : ∀ᵐ z ∂collisionLaw, 0 < ‖z.1.2‖ := Measure.quasiMeasurePreserving_fst.ae pair_norm_pos
    filter_upwards [hkk] with z hz
    have hmax : 0 ≤ max 0 (b (impact z)) := le_max_left _ _
    have hsub : ‖fst z.1 - snd z.1‖ = ‖z.1.2‖ := by rw [fst_sub]
    have hF : forth γ b g z = ‖z.1.2‖^γ * max 0 (b (impact z)) * binaryDensity g z.1 := rfl
    have hr0 : 0 ≤ ‖z.1.2‖^γ := Real.rpow_nonneg (norm_nonneg _) _
    have hF0 : 0 ≤ forth γ b g z := forth_nn hg z
    have hZz : max 0 (b (impact z)) * 1 * (Z (fst z.1) (snd z.1) * binaryDensity g z.1) =
        forth γ b g z * waste ρ (‖fst z.1‖^2) (‖snd z.1‖^2) := by
      simp only [Z]
      rw [hsub,hF]
      ring
    have hw0 : 0 ≤ waste ρ (‖fst z.1‖^2) (‖snd z.1‖^2) := waste_nn (sq_nonneg _) (sq_nonneg _)
    have hj := mul_le_mul_of_nonneg_left (jump_one hρ0.le z) hF0
    rw [hZz]
    by_cases hgood : (4/s^2*ρ ≤ ‖fst z.1‖^2 ∧ ‖snd z.1‖^2 ≤ 2*E+1) ∧ |Real.cos (impact z)| ≤ 1-2*s^2
    · obtain ⟨⟨hv,hw⟩,hσ⟩ := hgood
      have hσ' : |inner ℝ z.1.2 z.2.val| ≤ (1-2*s^2) * ‖z.1.2‖ := by
        have hc : Real.cos (impact z) = inner ℝ z.1.2 z.2.val / ‖z.1.2‖ := by
          have h₁ : |inner ℝ z.1.2 z.2.val / ‖z.1.2‖| ≤ 1 := by
            rw [abs_div,abs_of_pos hz,div_le_one hz]
            have := abs_real_inner_le_norm z.1.2 z.2.val
            rwa [norm_eq_of_mem_sphere z.2,mul_one] at this
          exact Real.cos_arccos (abs_le.mp h₁).1 (abs_le.mp h₁).2
        rw [hc,abs_div,abs_of_pos hz,div_le_iff₀ hz] at hσ
        exact hσ
      obtain ⟨t₁,t₂⟩ := split_fast hs hs1 z hσ' (hslow _ _ hv hw)
      have hlev : ρ ≤ (s/2*‖fst z.1‖)^2 := by
        rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hv
        rw [mul_pow,div_pow]
        linarith
      have hpow {y : ℝ} (hy : s/2*‖fst z.1‖ ≤ y) : ρ ≤ y^2 := hlev.trans (pow_le_pow_left₀ (by positivity) hy 2)
      have hw' : ‖snd z.1‖^2 ≤ ρ/2 := by linarith
      have hjg : ρ/2 ≤ jump (hinge ρ) z := hinge_two (hpow t₁) (hpow t₂) hw'
      have h₁ : ρ/2*(band b s (impact z) * 1 * (S (fst z.1) (snd z.1) * binaryDensity g z.1)) = forth γ b g z * (ρ/2) := by
        simp only [S,band]
        rw [if_pos hσ,if_pos ⟨hv,hw⟩,hsub,hF]
        ring
      have h₂ := mul_le_mul_of_nonneg_left hjg hF0
      have h₃ := mul_nonneg hF0 hw0
      rw [h₁]
      linarith
    · have h₁ : band b s (impact z) * 1 * (S (fst z.1) (snd z.1) * binaryDensity g z.1) = 0 := by
        simp only [S,band]
        by_cases hσ : |Real.cos (impact z)| ≤ 1-2*s^2
        · rw [if_neg fun h => hgood ⟨h,hσ⟩]
          simp
        · rw [if_neg hσ]
          simp
      rw [h₁,mul_zero,zero_sub]
      linarith
  rw [integral_sub (n₁.const_mul _) o₁,integral_const_mul,n₂,o₂,k₂,l₂] at hlow
  rw [q₂]
  have h₁ := mul_le_mul_of_nonneg_left hSt (by positivity : 0 ≤ ρ/2*B)
  have h₂ := mul_le_mul_of_nonneg_left hZt hΛ
  have h₃ : ρ/2*(B * ∫ x : Vel × Vel, S x.1 x.2 * (g x.1 * g x.2)) = ρ/2*B*∫ x : Vel × Vel, S x.1 x.2 * (g x.1 * g x.2) := by ring
  change ρ/2*(B * _) - Λ * _ ≤ _ at hlow
  rw [h₃] at hlow
  linarith

end Kinetic.Kac.Hard.Gain
end
