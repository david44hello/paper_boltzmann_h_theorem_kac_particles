module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailPrintedSlow
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed

variable {x y a s h g : ℝ}

/-! ### The function near zero on both sides, and its linear part at infinity -/

theorem rise1_deriv_all (hx : -1 < x) : HasDerivAt rise1 (rise2 x) x := by
  have hi : IntervalIntegrable rise2 volume 0 x := (rise2_cont.mono fun z (hz : z ∈ uIcc 0 x) =>
    mem_Ioi.mpr ((lt_min (by norm_num) hx).trans_le hz.1)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hi rise2_meas.stronglyMeasurable.stronglyMeasurableAtFilter
    (rise2_cont.continuousAt (Ioi_mem_nhds hx))

theorem rise_deriv_all (hx : -1 < x) : HasDerivAt rise (rise1 x) x := by
  have hc : ContinuousOn rise1 (Ioi (-1)) := fun z hz => (rise1_deriv_all hz).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable rise1 volume 0 x := (hc.mono fun z (hz : z ∈ uIcc 0 x) =>
    mem_Ioi.mpr ((lt_min (by norm_num) hx).trans_le hz.1)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi x |>.filter_mono (by rw [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds hx)]))
    (rise1_deriv_all hx).continuousAt

/-- The limit of the derivative. -/
def cap : ℝ := ⨆ n : ℕ, rise1 n

theorem cap_bdd : BddAbove (range fun n : ℕ => rise1 n) := ⟨2,by rintro _ ⟨n,rfl⟩; exact rise1_two (Nat.cast_nonneg n)⟩

theorem cap_bounds (hx : 0 ≤ x) : rise1 x ≤ cap ∧ cap ≤ rise1 x + 2/Real.sqrt (1+x) := by
  constructor
  · obtain ⟨n,hn⟩ := exists_nat_ge x
    exact (rise1_mono hx hn).trans (le_ciSup cap_bdd n)
  · refine ciSup_le fun n => ?_
    rcases le_total x n with h | h
    · exact rise1_far hx h
    · exact (rise1_mono (Nat.cast_nonneg n) h).trans (le_add_of_nonneg_right (by positivity))

theorem low_lip (hx : 0 ≤ x) (hy : 0 ≤ y) : |(cap*x^2 - rise (x^2)) - (cap*y^2 - rise (y^2))| ≤ 4*|x-y| := by
  have hd (z : ℝ) : HasDerivAt (fun z => cap*z^2 - rise (z^2)) (2*z*(cap - rise1 (z^2))) z := by
    have h₁ : HasDerivAt (fun z : ℝ => z^2) (2*z) z := by simpa using hasDerivAt_pow 2 z
    have h₂ : HasDerivAt (fun z => rise (z^2)) (rise1 (z^2) * (2*z)) z :=
      HasDerivAt.comp (h := fun z : ℝ => z^2) z (rise_deriv_all (show -1 < z^2 by nlinarith [sq_nonneg z])) h₁
    exact ((h₁.const_mul cap).sub h₂).congr_deriv (by ring)
  have := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 4) (f := fun z => cap*z^2 - rise (z^2))
    (fun z _ => (hd z).hasDerivWithinAt) (fun z (hz : 0 ≤ z) => ?_) (mem_Ici.mpr hy) (mem_Ici.mpr hx)
  · simpa only [Real.norm_eq_abs] using this
  · obtain ⟨h₁,h₂⟩ := cap_bounds (sq_nonneg z)
    have hs : 0 < Real.sqrt (1+z^2) := Real.sqrt_pos.mpr (by positivity)
    have hz' : z ≤ Real.sqrt (1+z^2) := Real.le_sqrt_of_sq_le (by linarith)
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    calc 2*z*(cap - rise1 (z^2)) ≤ 2*Real.sqrt (1+z^2) * (2/Real.sqrt (1+z^2)) := by
          exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = 4 := by field_simp; norm_num

/-! ### Upper bounds for two opposite directions -/

/-- The bound for moderate energies. -/
theorem upper_small (ha : 0 ≤ a) (hs : 0 ≤ s) (hsa : s ≤ a) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hr : h^2 ≤ 4*(t*a)*s) (hn₁ : t*(a-s)+h ∈ Icc (-s) a) (hn₂ : t*(a-s)-h ∈ Icc (-s) a) :
    shiftBy a s (t*(a-s)+h) + shiftBy a s (t*(a-s)-h) ≤ 256*(t*a^6) := by
  let x := t*(a-s)
  have hx : 0 ≤ x := mul_nonneg ht (by linarith)
  have hxa : 2*x ≤ a-s := by simp only [x]; nlinarith
  have hN (z : ℝ) (hz : z ∈ Icc 0 (2*a)) : rise2 z ≤ (2*a)^4 := (rise2_pow hz.1).trans (pow_le_pow_left₀ hz.1 hz.2 4)
  have b₁ : -s ≤ x+h ∧ x+h ≤ a := hn₁
  have b₂ : -s ≤ x-h ∧ x-h ≤ a := hn₂
  have h₁ := (abs_le.mp (pair_taylor (b := a-x) (h := h) le_rfl hN ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
    ⟨by linarith,by linarith⟩)).2
  have h₂ := (abs_le.mp (pair_taylor (b := s+x) (h := h) le_rfl hN ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
    ⟨by linarith,by linarith⟩)).2
  have h₃ := base_loss hs hx hxa
  have h₄ := rise1_mono (show 0 ≤ s+x/2 by linarith) (show s+x/2 ≤ a-x/2 by linarith)
  have h₅ : 0 ≤ x/2*(rise1 (a-x/2) - rise1 (s+x/2)) := mul_nonneg (by linarith) (by linarith)
  have h₆ : 2*(2*a)^4*h^2 ≤ 128*(t*a^6) := by
    calc 2*(2*a)^4*h^2 ≤ 2*(2*a)^4*(4*(t*a)*a) := by gcongr; exact hr.trans (by gcongr)
      _ = _ := by ring
  have e : shiftBy a s (x+h) + shiftBy a s (x-h) = (rise (a-x+h) + rise (a-x-h)) + (rise (s+x+h) + rise (s+x-h)) - 2*rise a - 2*rise s := by
    unfold shiftBy
    rw [show a-(x+h) = a-x-h by ring,show a-(x-h) = a-x+h by ring,show s+(x+h) = s+x+h by ring,show s+(x-h) = s+x-h by ring]
    ring
  change shiftBy a s (x+h) + shiftBy a s (x-h) ≤ _
  rw [e]
  linarith

/-- A second difference. -/
theorem second_difference {Q Q' Q'' : ℝ → ℝ} {M θ : ℝ} (h₁ : ∀ τ, HasDerivAt Q (Q' τ) τ) (h₂ : ∀ τ, HasDerivAt Q' (Q'' τ) τ)
    (hM : ∀ τ, |Q'' τ| ≤ M) (hθ : 0 ≤ θ) : Q θ + Q (-θ) - 2*Q 0 ≤ M*θ^2 := by
  have hlip (τ : ℝ) (hτ : 0 ≤ τ) : Q' τ - Q' (-τ) ≤ 2*M*τ := by
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := M) (f := Q') (f' := Q'')
      (fun z _ => (h₂ z).hasDerivWithinAt) (fun z _ => by rw [Real.norm_eq_abs]; exact hM z) (mem_univ (-τ)) (mem_univ τ)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,show τ - -τ = 2*τ by ring,abs_of_nonneg (show 0 ≤ 2*τ by linarith)] at this
    linarith [le_abs_self (Q' τ - Q' (-τ))]
  have hneg (τ : ℝ) : HasDerivAt (fun τ => Q (-τ)) (-Q' (-τ)) τ := by
    have : HasDerivAt (fun τ => Q (-τ)) (Q' (-τ) * -1) τ := HasDerivAt.comp (h := fun τ : ℝ => -τ) τ (h₁ (-τ)) (hasDerivAt_neg τ)
    exact this.congr_deriv (by ring)
  have hd (τ : ℝ) : HasDerivAt (fun τ => Q τ + Q (-τ) - M*τ^2) (Q' τ + -Q' (-τ) - M*(2*τ)) τ := by
    have h₃ : HasDerivAt (fun z : ℝ => z^2) (2*τ) τ := by simpa using hasDerivAt_pow 2 τ
    exact ((h₁ τ).add (hneg τ)).sub (h₃.const_mul M)
  have hanti : AntitoneOn (fun τ => Q τ + Q (-τ) - M*τ^2) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).hasDerivWithinAt) fun z hz => ?_
    have hz0 : 0 ≤ z := interior_subset hz
    linarith [hlip z hz0]
  have := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hθ) hθ
  simp only [neg_zero] at this
  linarith

/-- The energies of two particles whose relative velocity turns in a plane, and the bound for two opposite turns. -/
theorem turn_second (c k m : Vel) (hm : ‖m‖ = ‖k‖) (hkm : inner ℝ k m = 0) {R θ : ℝ} (hR : 0 < R) (hθ : 0 ≤ θ) :
    let E (τ : ℝ) := rise (‖c + (1/2:ℝ) • (Real.cos τ • k + Real.sin τ • m)‖^2/R^2) +
      rise (‖c - (1/2:ℝ) • (Real.cos τ • k + Real.sin τ • m)‖^2/R^2)
    E θ + E (-θ) - 2*E 0 ≤ (2*‖k‖^2 + 2*(‖c‖*‖k‖))/R^2 * θ^2 := by
  let Y (τ : ℝ) := Real.cos τ • k + Real.sin τ • m
  let Z (τ : ℝ) := -Real.sin τ • k + Real.cos τ • m
  let A := inner ℝ c k
  let B := inner ℝ c m
  let u (τ : ℝ) := A*Real.cos τ + B*Real.sin τ
  let u' (τ : ℝ) := -A*Real.sin τ + B*Real.cos τ
  have hm2 : ‖m‖^2 = ‖k‖^2 := by rw [hm]
  have hmk : inner ℝ m k = 0 := by rw [real_inner_comm]; exact hkm
  have hYn (τ : ℝ) : ‖Y τ‖^2 = ‖k‖^2 := by
    simp only [Y]
    rw [norm_add_sq_real,norm_smul,norm_smul,mul_pow,mul_pow,real_inner_smul_left,real_inner_smul_right,hkm,hm2,
      Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
    linear_combination ‖k‖^2 * Real.sin_sq_add_cos_sq τ
  have hZn (τ : ℝ) : ‖Z τ‖^2 = ‖k‖^2 := by
    simp only [Z]
    rw [norm_add_sq_real,norm_smul,norm_smul,mul_pow,mul_pow,real_inner_smul_left,real_inner_smul_right,hkm,hm2,
      Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
    linear_combination ‖k‖^2 * Real.sin_sq_add_cos_sq τ
  have hYZ (τ : ℝ) : inner ℝ (Y τ) (Z τ) = 0 := by
    simp only [Y,Z,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,hkm,hmk,real_inner_self_eq_norm_sq,hm2]
    ring
  have hcY (τ : ℝ) : inner ℝ c (Y τ) = u τ := by
    simp only [Y,u,A,B,inner_add_right,real_inner_smul_right]; ring
  have hcZ (τ : ℝ) : inner ℝ c (Z τ) = u' τ := by
    simp only [Z,u',A,B,inner_add_right,real_inner_smul_right]; ring
  have hcY' (τ : ℝ) : |u τ| ≤ ‖c‖*‖k‖ := by
    rw [← hcY]
    refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [← abs_of_nonneg (norm_nonneg (Y τ)),← abs_of_nonneg (norm_nonneg k),(sq_eq_sq_iff_abs_eq_abs _ _).mp (hYn τ)]
  have e₁ (τ : ℝ) : ‖c + (1/2:ℝ) • Y τ‖^2 = ‖c‖^2 + ‖k‖^2/4 + u τ := by
    rw [norm_add_sq_real,norm_smul,mul_pow,hYn,real_inner_smul_right,hcY]; norm_num; ring
  have e₂ (τ : ℝ) : ‖c - (1/2:ℝ) • Y τ‖^2 = ‖c‖^2 + ‖k‖^2/4 - u τ := by
    rw [norm_sub_sq_real,norm_smul,mul_pow,hYn,real_inner_smul_right,hcY]; norm_num; ring
  have cs₁ (τ : ℝ) : u' τ ^ 2 ≤ ‖c + (1/2:ℝ) • Y τ‖^2 * ‖k‖^2 := by
    have h₁ : inner ℝ (c + (1/2:ℝ) • Y τ) (Z τ) = u' τ := by rw [inner_add_left,real_inner_smul_left,hYZ,hcZ]; ring
    have h₂ := abs_real_inner_le_norm (c + (1/2:ℝ) • Y τ) (Z τ)
    rw [h₁] at h₂
    have := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    rwa [sq_abs,mul_pow,hZn] at this
  have cs₂ (τ : ℝ) : u' τ ^ 2 ≤ ‖c - (1/2:ℝ) • Y τ‖^2 * ‖k‖^2 := by
    have h₁ : inner ℝ (c - (1/2:ℝ) • Y τ) (Z τ) = u' τ := by rw [inner_sub_left,real_inner_smul_left,hYZ,hcZ]; ring
    have h₂ := abs_real_inner_le_norm (c - (1/2:ℝ) • Y τ) (Z τ)
    rw [h₁] at h₂
    have := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    rwa [sq_abs,mul_pow,hZn] at this
  let E₁ (τ : ℝ) := (‖c‖^2 + ‖k‖^2/4 + u τ)/R^2
  let E₂ (τ : ℝ) := (‖c‖^2 + ‖k‖^2/4 - u τ)/R^2
  have p₁ (τ : ℝ) : 0 ≤ E₁ τ := by simp only [E₁]; rw [← e₁]; positivity
  have p₂ (τ : ℝ) : 0 ≤ E₂ τ := by simp only [E₂]; rw [← e₂]; positivity
  have du (τ : ℝ) : HasDerivAt u (u' τ) τ :=
    (((Real.hasDerivAt_cos τ).const_mul A).add ((Real.hasDerivAt_sin τ).const_mul B)).congr_deriv (by simp only [u']; ring)
  have du' (τ : ℝ) : HasDerivAt u' (-u τ) τ :=
    (((Real.hasDerivAt_sin τ).const_mul (-A)).add ((Real.hasDerivAt_cos τ).const_mul B)).congr_deriv (by simp only [u]; ring)
  have dE₁ (τ : ℝ) : HasDerivAt E₁ (u' τ/R^2) τ := ((du τ).const_add _).div_const _
  have dE₂ (τ : ℝ) : HasDerivAt E₂ (-u' τ/R^2) τ := ((du τ).const_sub _).div_const _
  let Q (τ : ℝ) := rise (E₁ τ) + rise (E₂ τ)
  have h₁ (τ : ℝ) : HasDerivAt Q (rise1 (E₁ τ)*(u' τ/R^2) + rise1 (E₂ τ)*(-u' τ/R^2)) τ :=
    ((rise_deriv_all (by linarith [p₁ τ])).comp τ (dE₁ τ)).add ((rise_deriv_all (by linarith [p₂ τ])).comp τ (dE₂ τ))
  have h₂ (τ : ℝ) : HasDerivAt (fun τ => rise1 (E₁ τ)*(u' τ/R^2) + rise1 (E₂ τ)*(-u' τ/R^2))
      ((rise2 (E₁ τ)*(u' τ/R^2)*(u' τ/R^2) + rise1 (E₁ τ)*(-u τ/R^2)) +
        (rise2 (E₂ τ)*(-u' τ/R^2)*(-u' τ/R^2) + rise1 (E₂ τ)*(-(-u τ)/R^2))) τ :=
    (((rise1_deriv_all (by linarith [p₁ τ])).comp τ (dE₁ τ)).mul ((du' τ).div_const _)).add
      (((rise1_deriv_all (by linarith [p₂ τ])).comp τ (dE₂ τ)).mul (((du' τ).neg).div_const _))
  have hR2 : 0 < R^2 := by positivity
  have hmain := second_difference h₁ h₂ (M := (2*‖k‖^2 + 2*(‖c‖*‖k‖))/R^2) (fun τ => ?_) hθ
  · simp only [Q,E₁,E₂,← e₁,← e₂] at hmain
    exact hmain
  · have b₁ : rise2 (E₁ τ)*(u' τ/R^2)*(u' τ/R^2) ≤ ‖k‖^2/R^2 := by
      have hq : u' τ^2 ≤ (E₁ τ*R^2)*‖k‖^2 := by
        have := cs₁ τ; rw [e₁] at this; simp only [E₁]; rwa [div_mul_cancel₀ _ hR2.ne']
      have hh := (rise2_half (p₁ τ)).2
      calc rise2 (E₁ τ)*(u' τ/R^2)*(u' τ/R^2) = rise2 (E₁ τ)*(u' τ^2)/(R^2*R^2) := by field_simp
        _ ≤ rise2 (E₁ τ)*((E₁ τ*R^2)*‖k‖^2)/(R^2*R^2) := by have := rise2_nn (p₁ τ); gcongr
        _ = (E₁ τ*rise2 (E₁ τ))*(‖k‖^2/R^2) := by field_simp
        _ ≤ 1*(‖k‖^2/R^2) := by gcongr
        _ = _ := one_mul _
    have b₂ : rise2 (E₂ τ)*(-u' τ/R^2)*(-u' τ/R^2) ≤ ‖k‖^2/R^2 := by
      have hq : u' τ^2 ≤ (E₂ τ*R^2)*‖k‖^2 := by
        have := cs₂ τ; rw [e₂] at this; simp only [E₂]; rwa [div_mul_cancel₀ _ hR2.ne']
      have hh := (rise2_half (p₂ τ)).2
      calc rise2 (E₂ τ)*(-u' τ/R^2)*(-u' τ/R^2) = rise2 (E₂ τ)*(u' τ^2)/(R^2*R^2) := by field_simp
        _ ≤ rise2 (E₂ τ)*((E₂ τ*R^2)*‖k‖^2)/(R^2*R^2) := by have := rise2_nn (p₂ τ); gcongr
        _ = (E₂ τ*rise2 (E₂ τ))*(‖k‖^2/R^2) := by field_simp
        _ ≤ 1*(‖k‖^2/R^2) := by gcongr
        _ = _ := one_mul _
    have n₁ : 0 ≤ rise2 (E₁ τ)*(u' τ/R^2)*(u' τ/R^2) := by
      rw [mul_assoc]; exact mul_nonneg (rise2_nn (p₁ τ)) (mul_self_nonneg _)
    have n₂ : 0 ≤ rise2 (E₂ τ)*(-u' τ/R^2)*(-u' τ/R^2) := by
      rw [mul_assoc]; exact mul_nonneg (rise2_nn (p₂ τ)) (mul_self_nonneg _)
    have b₃ : |rise1 (E₁ τ)*(-u τ/R^2) + rise1 (E₂ τ)*(-(-u τ)/R^2)| ≤ 2*(‖c‖*‖k‖)/R^2 := by
      have e : rise1 (E₁ τ)*(-u τ/R^2) + rise1 (E₂ τ)*(-(-u τ)/R^2) = (rise1 (E₂ τ) - rise1 (E₁ τ))*u τ/R^2 := by ring
      rw [e,abs_div,abs_mul,abs_of_pos hR2]
      have h₃ : |rise1 (E₂ τ) - rise1 (E₁ τ)| ≤ 2 := abs_le.mpr
        ⟨by linarith [rise1_two (p₁ τ),rise1_nn (p₂ τ)],by linarith [rise1_two (p₂ τ),rise1_nn (p₁ τ)]⟩
      gcongr
      exact hcY' τ
    obtain ⟨b₄,b₅⟩ := abs_le.mp b₃
    have hk0 : 0 ≤ ‖k‖^2/R^2 := by positivity
    have e : (2*‖k‖^2 + 2*(‖c‖*‖k‖))/R^2 = ‖k‖^2/R^2 + ‖k‖^2/R^2 + 2*(‖c‖*‖k‖)/R^2 := by ring
    rw [e]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end Kinetic.Printed
end
