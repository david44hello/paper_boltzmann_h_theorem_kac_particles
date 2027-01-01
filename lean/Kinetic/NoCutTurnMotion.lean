module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutTurnWeight

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut.Turn

/-! ### A small rotation after the convolution -/

/-- The symmetrized logarithm for a small and for a large quotient. -/
theorem gap_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x-y) * Real.log (x/y) ≤ (x+y)/2 * Real.log (x/y)^2 ∧ (x-y) * Real.log (x/y) ≤ (x+y) * |Real.log (x/y)| := by
  constructor
  · have h₁ := mul_le_mul_of_nonneg_right (mean_upper hx.le hy.le) (sq_nonneg (Real.log (x/y)))
    calc (x-y) * Real.log (x/y) = logMean x y * Real.log (x/y)^2 := by rw [← mean_times_log hx hy]; ring
      _ ≤ _ := h₁
  · calc (x-y) * Real.log (x/y) ≤ |(x-y) * Real.log (x/y)| := le_abs_self _
      _ = |x-y| * |Real.log (x/y)| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)

variable {γ B δ ψ : ℝ} {w : Vel → ℝ} {F : Pair → ℝ}

/-- The logarithm of the quotient of two Gaussians whose centers have the same norm. -/
theorem shift_log (hd : 0 < δ) (k h : Vel) (R : Vel ≃ₗᵢ[ℝ] Vel) {u : ℝ} (hu : ‖k-h‖ = u ∨ ‖k-R.symm h‖ = u) :
    |Real.log (gRel δ (k-h) / gRel δ (R k-h))| ≤ (u + ‖h-R.symm h‖/2) * ‖h-R.symm h‖ / (2*δ^2) := by
  rw [gaussian_shift_log hd k h R,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*δ^2)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let d := h-R.symm h
  have hn : ‖R.symm h‖ = ‖h‖ := R.symm.norm_map h
  have h₁ : inner ℝ h d = ‖d‖^2/2 := by
    have e := norm_sub_sq_real h (R.symm h)
    rw [hn] at e
    have e₂ : inner ℝ h d = ‖h‖^2 - inner ℝ h (R.symm h) := by simp only [d]; rw [inner_sub_right,real_inner_self_eq_norm_sq]
    change ‖d‖^2 = _ at e
    linarith
  have h₂ : inner ℝ (R.symm h) d = -(‖d‖^2/2) := by
    have e₂ : inner ℝ h d - inner ℝ (R.symm h) d = ‖d‖^2 := by rw [← inner_sub_left]; exact real_inner_self_eq_norm_sq d
    linarith
  have hdd : 0 ≤ ‖d‖ := norm_nonneg _
  change |inner ℝ k d| ≤ (u + ‖d‖/2) * ‖d‖
  rcases hu with hu | hu
  · have e : inner ℝ k d = inner ℝ (k-h) d + ‖d‖^2/2 := by rw [inner_sub_left,h₁]; ring
    have h₃ := abs_real_inner_le_norm (k-h) d
    rw [hu] at h₃
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ ‖d‖^2/2)]
    linarith
  · have e : inner ℝ k d = inner ℝ (k-R.symm h) d + -(‖d‖^2/2) := by rw [inner_sub_left,h₂]; ring
    have h₃ := abs_real_inner_le_norm (k-R.symm h) d
    rw [hu] at h₃
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ ‖d‖^2/2)]
    linarith

/-- One Gaussian absorbs the growth of the weight and of the logarithm. -/
theorem absorb (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1) {k h : Vel} :
    ‖k‖ ^ γ * (1 + ‖k-h‖)^2 * gRel δ (k-h) ≤ (1 + ‖h‖ ^ γ) * (8 * Real.exp 110) * gRel (2*δ) (k-h) := by
  let s := ‖k-h‖/δ
  have hs : 0 ≤ s := by positivity
  have hg' := (rel_bound (δ := 2*δ) (by positivity) (k-h)).1.le
  have h₁ : ‖k-h‖ ≤ s := by
    simp only [s]; rw [le_div_iff₀ hd]
    exact mul_le_of_le_one_right (norm_nonneg _) hd'
  have h₂ : 1 + ‖k-h‖ ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have h₃ : ‖k‖ ^ γ ≤ (1 + ‖h‖ ^ γ) * Real.exp s := by
    have a₁ : ‖k‖ ≤ ‖h‖ + ‖k-h‖ := by simpa using norm_add_le h (k-h)
    have a₂ : ‖k‖ ^ γ ≤ ‖h‖ ^ γ + ‖k-h‖ ^ γ :=
      (Real.rpow_le_rpow (norm_nonneg _) a₁ h0).trans (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) h0 h1)
    have a₃ : ‖k-h‖ ^ γ ≤ 1 + ‖k-h‖ := by
      rcases le_total ‖k-h‖ 1 with h' | h'
      · linarith [Real.rpow_le_one (norm_nonneg _) h' h0,norm_nonneg (k-h)]
      · have := Real.rpow_le_rpow_of_exponent_le h' h1
        rw [Real.rpow_one] at this
        linarith
    have a₄ : 0 ≤ ‖h‖ ^ γ := by positivity
    have a₅ := mul_le_mul_of_nonneg_left (Real.one_le_exp hs) a₄
    nlinarith
  have h₄ : Real.exp s * (Real.exp s)^2 * Real.exp (-(3:ℝ)/16 * s^2) ≤ Real.exp 110 := by
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by push_cast; nlinarith [sq_nonneg (s-8)])
  rw [relative_doubling hd (k-h)]
  change ‖k‖ ^ γ * (1 + ‖k-h‖)^2 * (8 * Real.exp (-(3:ℝ)/16 * s^2) * gRel (2*δ) (k-h)) ≤ _
  calc _ ≤ ((1 + ‖h‖ ^ γ) * Real.exp s) * (Real.exp s)^2 * (8 * Real.exp (-(3:ℝ)/16 * s^2) * gRel (2*δ) (k-h)) := by
        gcongr
    _ = (1 + ‖h‖ ^ γ) * 8 * gRel (2*δ) (k-h) * (Real.exp s * (Real.exp s)^2 * Real.exp (-(3:ℝ)/16 * s^2)) := by ring
    _ ≤ (1 + ‖h‖ ^ γ) * 8 * gRel (2*δ) (k-h) * Real.exp 110 := by gcongr
    _ = _ := by ring

theorem shift_point (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1) (R : Vel ≃ₗᵢ[ℝ] Vel) (k h : Vel) :
    ‖k‖ ^ γ * shiftJ δ R k h ≤ (‖h-R.symm h‖^2/δ^4) * ((1 + ‖h‖ ^ γ) * (8 * Real.exp 110)) *
      (gRel (2*δ) (k-h) + gRel (2*δ) (k-R.symm h)) := by
  let D := ‖h-R.symm h‖
  have hD : 0 ≤ D := norm_nonneg _
  let x := gRel δ (k-h)
  let y := gRel δ (R k-h)
  have hx : 0 < x := (rel_bound hd _).1
  have hy : 0 < y := (rel_bound hd _).1
  have hy' : y = gRel δ (k-R.symm h) := inverse_shift δ R k h
  let L := |Real.log (x/y)|
  have hL : 0 ≤ L := abs_nonneg _
  have hdd : δ^4 ≤ 2*δ^2 := by
    have : δ^2 ≤ 1 := pow_le_one₀ hd.le hd'
    nlinarith [sq_nonneg δ,mul_le_mul_of_nonneg_left this (sq_nonneg δ)]
  -- the production of the two Gaussians, term by term
  have key : (x-y) * Real.log (x/y) ≤ (D^2/δ^4) * (x * (1+‖k-h‖)^2 + y * (1+‖k-R.symm h‖)^2) := by
    obtain ⟨a₁,a₂⟩ := gap_bounds hx hy
    have b (u : ℝ) (hu0 : 0 ≤ u) (hu : ‖k-h‖ = u ∨ ‖k-R.symm h‖ = u) : L ≤ (u + D/2) * D / (2*δ^2) := shift_log hd k h R hu
    have b₁ := b _ (norm_nonneg _) (Or.inl rfl)
    have b₂ := b _ (norm_nonneg _) (Or.inr rfl)
    rcases le_total D 1 with hc | hc
    · have c (u : ℝ) (hu0 : 0 ≤ u) (hu : L ≤ (u + D/2) * D / (2*δ^2)) : L^2/2 ≤ (D^2/δ^4) * (1+u)^2 := by
        have e₁ : L^2 ≤ ((u + D/2) * D / (2*δ^2))^2 := pow_le_pow_left₀ hL hu 2
        have e₂ : ((u + D/2) * D / (2*δ^2))^2 = (D^2/δ^4) * ((u+D/2)^2/4) := by field_simp; ring
        have e₃ : (u+D/2)^2/4 ≤ (1+u)^2 := by nlinarith
        have e₄ := mul_le_mul_of_nonneg_left e₃ (by positivity : 0 ≤ D^2/δ^4)
        have e₅ : 0 ≤ L^2 := sq_nonneg L
        linarith
      have c₁ := mul_le_mul_of_nonneg_left (c _ (norm_nonneg _) b₁) hx.le
      have c₂ := mul_le_mul_of_nonneg_left (c _ (norm_nonneg _) b₂) hy.le
      have e : Real.log (x/y)^2 = L^2 := (sq_abs _).symm
      rw [e] at a₁
      linarith
    · have c (u : ℝ) (hu0 : 0 ≤ u) (hu : L ≤ (u + D/2) * D / (2*δ^2)) : L ≤ (D^2/δ^4) * (1+u)^2 := by
        refine hu.trans ?_
        have e₁ : (u + D/2) * D ≤ D^2 * (1+u)^2 := by
          have f₁ : u + D/2 ≤ D * (1+u) := by nlinarith
          have f₂ : 1 + u ≤ (1+u)^2 := by nlinarith
          calc (u + D/2) * D ≤ (D * (1+u)) * D := mul_le_mul_of_nonneg_right f₁ hD
            _ = D^2 * (1+u) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left f₂ (sq_nonneg D)
        calc _ ≤ (D^2 * (1+u)^2) / (2*δ^2) := div_le_div_of_nonneg_right e₁ (by positivity)
          _ ≤ (D^2 * (1+u)^2) / δ^4 := div_le_div_of_nonneg_left (by positivity) (by positivity) hdd
          _ = _ := by ring
      have c₁ := mul_le_mul_of_nonneg_left (c _ (norm_nonneg _) b₁) hx.le
      have c₂ := mul_le_mul_of_nonneg_left (c _ (norm_nonneg _) b₂) hy.le
      change _ ≤ (x+y) * L at a₂
      linarith
  have h₁ := absorb (k := k) (h := h) h0 h1 hd hd'
  have h₂ := absorb (k := k) (h := R.symm h) h0 h1 hd hd'
  rw [R.symm.norm_map] at h₂
  change ‖k‖ ^ γ * ((x-y) * Real.log (x/y)) ≤ _
  calc _ ≤ ‖k‖ ^ γ * ((D^2/δ^4) * (x * (1+‖k-h‖)^2 + y * (1+‖k-R.symm h‖)^2)) := by gcongr
    _ = (D^2/δ^4) * (‖k‖ ^ γ * (1+‖k-h‖)^2 * x + ‖k‖ ^ γ * (1+‖k-R.symm h‖)^2 * y) := by ring
    _ ≤ (D^2/δ^4) * ((1 + ‖h‖ ^ γ) * (8 * Real.exp 110) * gRel (2*δ) (k-h) +
        (1 + ‖h‖ ^ γ) * (8 * Real.exp 110) * gRel (2*δ) (k-R.symm h)) := by
        rw [hy']
        exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
    _ = _ := by ring

/-- The moment that controls the small rotations. -/
def turnMoment (γ : ℝ) (F : Pair → ℝ) (z : Pair) : ℝ≥0∞ := ENNReal.ofReal ((1 + ‖z.2‖ ^ (2+γ)) * F z)

theorem turnMoment_meas (hm : Measurable F) : Measurable (turnMoment γ F) := by
  have h₁ : Measurable fun z : Pair => 1 + ‖z.2‖ ^ (2+γ) := by fun_prop
  exact (h₁.mul hm).ennreal_ofReal

/-- One of the two Gaussian terms. -/
def moveTerm (γ B δ ψ : ℝ) (F : Pair → ℝ) (y : Pair → Vel) (x z : Pair) : ℝ≥0∞ :=
  gaussianKernel δ (2*δ) y x z * (ENNReal.ofReal (B * ψ^2) * turnMoment γ F z)

theorem moveTerm_meas (hm : Measurable F) {y : Pair → Vel} (hy : Measurable y) (x : Pair) :
    Measurable (moveTerm γ B δ ψ F y x) := by
  have h₁ : Measurable (gaussianKernel δ (2*δ) y x) := (measurable_gaussianKernel hy).of_uncurry_left
  exact h₁.mul ((turnMoment_meas hm).const_mul _)

/-- The constant of the third estimate. -/
def moveConst (B δ : ℝ) : ℝ := B * (δ^4)⁻¹ * (16 * Real.exp 110)

theorem power_join (h0 : 0 ≤ γ) {r : ℝ} (hr : 0 ≤ r) : r^2 * (1 + r ^ γ) ≤ 2 * (1 + r ^ (2+γ)) := by
  rcases hr.eq_or_lt with h | h
  · subst h
    have : (0:ℝ) ≤ 0 ^ (2+γ) := by positivity
    linarith
  have e : r ^ (2+γ) = r^2 * r ^ γ := by rw [Real.rpow_add h]; norm_num
  have h₁ : 0 ≤ r ^ γ := by positivity
  have h₂ : r^2 ≤ 1 + r ^ (2+γ) := by
    rcases le_total r 1 with h' | h'
    · have : r^2 ≤ 1 := pow_le_one₀ hr h'
      have : 0 ≤ r ^ (2+γ) := by positivity
      linarith
    · rw [e]
      have := mul_le_mul_of_nonneg_left (Real.one_le_rpow h' h0) (sq_nonneg r)
      linarith
  have : r^2 * (1 + r ^ γ) = r^2 + r ^ (2+γ) := by rw [e]; ring
  linarith

theorem move_point (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) {R : Vel ≃ₗᵢ[ℝ] Vel}
    (hR : ∀ k, ‖k - R k‖ ≤ ψ * ‖k‖) (c k : Vel) (hk : 0 < ‖k‖) :
    diss (w k) (smoothPair δ F c k) (smoothPair δ F c (R k)) ≤
      (∫⁻ z, moveTerm γ (moveConst B δ) δ ψ F Prod.snd (c,k) z) +
      ∫⁻ z, moveTerm γ (moveConst B δ) δ ψ F (fun z => R.symm z.2) (c,k) z := by
  have hB : 0 ≤ B := zero_le_one.trans hw.one_le
  by_cases hn : F =ᵐ[volume] 0
  · simp [smoothPair_zero hn,diss]
  let g : Vel → Pair → ℝ := fun l z => gCenter δ (c-z.1) * gRel δ (l-z.2) * F z
  have hg (l : Vel) : Integrable (g l) := pair_integrable hf hd c l false
  have hmg (l : Vel) : Measurable (g l) := by unfold g gCenter gRel; fun_prop
  have hg' (l : Vel) (z : Pair) : 0 ≤ g l z :=
    mul_nonneg (mul_nonneg (center_bound hd _).1.le (rel_bound hd _).1.le) (hp _)
  have hh (l : Vel) : 0 < ∫ z, g l z := positive_smoothing hf hp he hn hd c l
  rw [← lintegral_add_left (moveTerm_meas hm measurable_snd (c,k))]
  refine le_trans (diss_jensen (hg k) (hg (R k)) (hmg k) (hmg (R k)) (hg' k)
    (hg' (R k)) (hh k) (hh (R k)) ?_ (hw.pos hk)) (lintegral_mono_ae ?_)
  · filter_upwards with z
    rcases (hp z).eq_or_lt with hz | hz
    · exact Or.inr (by simp [g, ← hz])
    · exact Or.inl ⟨mul_pos (mul_pos (center_bound hd _).1 (rel_bound hd _).1) hz,
        mul_pos (mul_pos (center_bound hd _).1 (rel_bound hd _).1) hz⟩
  · filter_upwards with z
    have hc := (center_bound hd (c-z.1)).1.le
    have q₁ := (rel_bound (δ := 2*δ) (by positivity) (k-z.2)).1.le
    have q₂ := (rel_bound (δ := 2*δ) (by positivity) (k-R.symm z.2)).1.le
    have hM : 0 ≤ moveConst B δ * ψ^2 := by unfold moveConst; positivity
    have hm' : 0 ≤ (1 + ‖z.2‖ ^ (2+γ)) * F z := mul_nonneg (by positivity) (hp z)
    simp only [g,j_homogeneous_right (hp z),moveTerm,gaussianKernel,turnMoment]
    have hq : 0 ≤ shiftJ δ R k z.2 := j_nonneg (rel_bound hd _).1.le (rel_bound hd _).1.le
    rw [← ENNReal.ofReal_mul hM,← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul (mul_nonneg hc q₁),
      ← ENNReal.ofReal_mul (mul_nonneg hc q₂),← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hc q₁) (mul_nonneg hM hm'))
        (mul_nonneg (mul_nonneg hc q₂) (mul_nonneg hM hm'))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : w k * shiftJ δ R k z.2 ≤ moveConst B δ * ψ^2 * (1 + ‖z.2‖ ^ (2+γ)) *
        (gRel (2*δ) (k-z.2) + gRel (2*δ) (k-R.symm z.2)) := by
      have a₁ := shift_point h0 h1 hd hd' R k z.2
      have a₂ : ‖z.2-R.symm z.2‖^2 ≤ (ψ*‖z.2‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (inverse_move hR z.2) 2
      have a₃ := power_join h0 (norm_nonneg z.2)
      have a₄ : 0 ≤ ‖z.2‖ ^ γ := by positivity
      calc w k * shiftJ δ R k z.2 ≤ (B * ‖k‖ ^ γ) * shiftJ δ R k z.2 := mul_le_mul_of_nonneg_right (weight_high hw hk) hq
        _ = B * (‖k‖ ^ γ * shiftJ δ R k z.2) := by ring
        _ ≤ B * ((‖z.2-R.symm z.2‖^2/δ^4) * ((1 + ‖z.2‖ ^ γ) * (8 * Real.exp 110)) *
            (gRel (2*δ) (k-z.2) + gRel (2*δ) (k-R.symm z.2))) := by gcongr
        _ ≤ B * (((ψ*‖z.2‖)^2/δ^4) * ((1 + ‖z.2‖ ^ γ) * (8 * Real.exp 110)) *
            (gRel (2*δ) (k-z.2) + gRel (2*δ) (k-R.symm z.2))) := by gcongr
        _ = B * (δ^4)⁻¹ * (8 * Real.exp 110) * ψ^2 * (gRel (2*δ) (k-z.2) + gRel (2*δ) (k-R.symm z.2)) *
            (‖z.2‖^2 * (1 + ‖z.2‖ ^ γ)) := by ring
        _ ≤ B * (δ^4)⁻¹ * (8 * Real.exp 110) * ψ^2 * (gRel (2*δ) (k-z.2) + gRel (2*δ) (k-R.symm z.2)) *
            (2 * (1 + ‖z.2‖ ^ (2+γ))) := by gcongr
        _ = _ := by unfold moveConst; ring
    have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hc (hp z))
    have h₃ : w k * (F z * ((gCenter δ (c-z.1) * gRel δ (k-z.2) - gCenter δ (c-z.1) * gRel δ (R k-z.2)) *
        Real.log (gCenter δ (c-z.1) * gRel δ (k-z.2) / (gCenter δ (c-z.1) * gRel δ (R k-z.2))))) =
        gCenter δ (c-z.1) * F z * (w k * shiftJ δ R k z.2) := by
      rw [j_homogeneous hc]; unfold shiftJ; ring
    rw [h₃]
    refine h₂.trans (le_of_eq ?_)
    ring

/-- For a fixed width the production after the convolution is small for a small rotation. -/
theorem hard_motion (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hw : PowerWeight (-γ) B w) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hf : Integrable F) (hm : Measurable F) (hp : ∀ z, 0 ≤ F z) (he : evenPair F) {R : Vel ≃ₗᵢ[ℝ] Vel}
    (hR : ∀ k, ‖k - R k‖ ≤ ψ * ‖k‖) :
    rotD R w (pairSmoothed δ F) ≤ ENNReal.ofReal (2 * moveConst B δ * ψ^2) * ∫⁻ z, turnMoment γ F z := by
  have hB : 0 ≤ B := zero_le_one.trans hw.one_le
  have hM : 0 ≤ moveConst B δ * ψ^2 := by unfold moveConst; positivity
  have hq : Measurable (turnMoment γ F) := turnMoment_meas hm
  have hr : Measurable fun z : Pair => R.symm z.2 := R.symm.continuous.measurable.comp measurable_snd
  calc rotD R w (pairSmoothed δ F) ≤ ∫⁻ x : Pair, ((∫⁻ z, gaussianKernel δ (2*δ) Prod.snd x z *
          (ENNReal.ofReal (moveConst B δ * ψ^2) * turnMoment γ F z)) +
        ∫⁻ z, gaussianKernel δ (2*δ) (fun z => R.symm z.2) x z * (ENNReal.ofReal (moveConst B δ * ψ^2) * turnMoment γ F z)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [pair_norm_pos] with x hx
        exact move_point h0 h1 hw hd hd' hf hm hp he hR x.1 x.2 hx
    _ ≤ ENNReal.ofReal (moveConst B δ * ψ^2) * (∫⁻ z, turnMoment γ F z) + ENNReal.ofReal (moveConst B δ * ψ^2) * ∫⁻ z, turnMoment γ F z := by
        rw [lintegral_add_left (cost_measurable hq (measurable_gaussianKernel measurable_snd))]
        exact add_le_add (gaussian_transfer hd (by positivity) measurable_snd hq _) (gaussian_transfer hd (by positivity) hr hq _)
    _ = _ := by rw [← add_mul,← ENNReal.ofReal_add hM hM]; congr 2; ring

end Kinetic.NoCut.Turn
end
