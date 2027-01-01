module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.Model

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Flow

/-- The logarithm cut at `-m` and `m`. -/
def clog (m : ℕ) (y : ℝ) : ℝ := Real.log (max (Real.exp (-m)) (min y (Real.exp m)))

/-- The convex function whose derivative is the cut logarithm. -/
def cent (m : ℕ) (y : ℝ) : ℝ := ∫ x in (1:ℝ)..y, clog m x

theorem clog_pos_arg (m : ℕ) (y : ℝ) : 0 < max (Real.exp (-m)) (min y (Real.exp m)) :=
  (Real.exp_pos _).trans_le (le_max_left _ _)

theorem clog_cont (m : ℕ) : Continuous (clog m) :=
  (continuous_const.max (continuous_id.min continuous_const)).log fun y => (clog_pos_arg m y).ne'

theorem clog_nonpos (m : ℕ) {y : ℝ} (hy : y ≤ 0) : clog m y = -m := by
  unfold clog
  rw [max_eq_left ((min_le_left _ _).trans (hy.trans (Real.exp_pos _).le)),Real.log_exp]

theorem clog_formula (m : ℕ) {y : ℝ} (hy : 0 < y) : clog m y = max (-(m:ℝ)) (min (Real.log y) m) := by
  unfold clog
  have hm : (0:ℝ) < min y (Real.exp m) := lt_min hy (Real.exp_pos _)
  rcases le_total y (Real.exp m) with h | h
  · have hl : Real.log y ≤ m := (Real.log_le_iff_le_exp hy).mpr h
    rw [min_eq_left h,min_eq_left hl]
    rcases le_total (Real.exp (-m)) y with h' | h'
    · rw [max_eq_right h',max_eq_right ((Real.le_log_iff_exp_le hy).mpr h')]
    · rw [max_eq_left h',Real.log_exp,max_eq_left ((Real.log_le_iff_le_exp hy).mpr h')]
  · have hl : (m:ℝ) ≤ Real.log y := (Real.le_log_iff_exp_le hy).mpr h
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    rw [min_eq_right h,min_eq_right hl,max_eq_right (Real.exp_le_exp.mpr (by linarith)),Real.log_exp,
      max_eq_right (by linarith)]

theorem clog_bound (m : ℕ) (y : ℝ) : |clog m y| ≤ m := by
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  rcases le_or_gt y 0 with h | h
  · rw [clog_nonpos m h,abs_neg,abs_of_nonneg hm0]
  · rw [clog_formula m h,abs_le]
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩

theorem clog_mono (m : ℕ) : Monotone (clog m) := fun x y h =>
  Real.log_le_log (clog_pos_arg m x) (max_le_max le_rfl (min_le_min h le_rfl))

theorem clog_one (m : ℕ) : clog m 1 = 0 := by
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  rw [clog_formula m one_pos,Real.log_one,min_eq_left hm0,max_eq_right (by linarith)]

/-- A lower cut is a cut of a higher one. -/
theorem clog_comp {m k : ℕ} (h : m ≤ k) (y : ℝ) : clog m y = max (-(m:ℝ)) (min (clog k y) m) := by
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hk : (m:ℝ) ≤ k := by exact_mod_cast h
  rcases le_or_gt y 0 with hy | hy
  · rw [clog_nonpos m hy,clog_nonpos k hy,min_eq_left (by linarith),max_eq_left (by linarith)]
  · rw [clog_formula m hy,clog_formula k hy]
    simp only [max_def,min_def]
    split_ifs <;> linarith

/-- The differences increase with the level. -/
theorem clog_gap {m k : ℕ} (h : m ≤ k) {x y : ℝ} (hxy : y ≤ x) :
    clog m x - clog m y ≤ clog k x - clog k y := by
  have h' := clog_mono k hxy
  rw [clog_comp h x,clog_comp h y]
  simp only [max_def,min_def]
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  split_ifs <;> linarith

theorem clog_eventually {y : ℝ} (hy : 0 < y) : ∀ᶠ m : ℕ in atTop, clog m y = Real.log y := by
  obtain ⟨N,hN⟩ := exists_nat_ge |Real.log y|
  filter_upwards [eventually_ge_atTop N] with m hm
  have hm' : |Real.log y| ≤ m := hN.trans (by exact_mod_cast hm)
  rw [clog_formula m hy,min_eq_left (abs_le.mp hm').2,max_eq_right (abs_le.mp hm').1]

theorem clog_le_log (m : ℕ) {y : ℝ} (hy : 0 < y) : |clog m y| ≤ |Real.log y| := by
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  rw [clog_formula m hy,abs_le]
  have h₁ := neg_abs_le (Real.log y)
  have h₂ := le_abs_self (Real.log y)
  have h₃ := abs_nonneg (Real.log y)
  constructor
  · exact (le_min h₁ (by linarith)).trans (le_max_right _ _)
  · exact max_le (by linarith) ((min_le_left _ _).trans h₂)

theorem cent_deriv (m : ℕ) (y : ℝ) : HasDerivAt (cent m) (clog m y) y :=
  intervalIntegral.integral_hasDerivAt_right ((clog_cont m).intervalIntegrable _ _)
    ((clog_cont m).stronglyMeasurableAtFilter _ _) (clog_cont m).continuousAt

theorem cent_cont (m : ℕ) : Continuous (cent m) :=
  continuous_iff_continuousAt.mpr fun y => (cent_deriv m y).continuousAt

theorem cent_mono {m k : ℕ} (h : m ≤ k) (y : ℝ) : cent m y ≤ cent k y := by
  unfold cent
  rcases le_total 1 y with hy | hy
  · refine intervalIntegral.integral_mono_on hy ((clog_cont m).intervalIntegrable _ _)
      ((clog_cont k).intervalIntegrable _ _) fun x hx => ?_
    have := clog_gap h hx.1
    rw [clog_one,clog_one] at this
    linarith
  · rw [intervalIntegral.integral_symm,intervalIntegral.integral_symm (a := y)]
    refine neg_le_neg (intervalIntegral.integral_mono_on hy ((clog_cont k).intervalIntegrable _ _)
      ((clog_cont m).intervalIntegrable _ _) fun x hx => ?_)
    have := clog_gap h hx.2
    rw [clog_one,clog_one] at this
    linarith

theorem cent_nn (m : ℕ) (y : ℝ) : 0 ≤ cent m y := by
  refine le_trans (le_of_eq ?_) (cent_mono (Nat.zero_le m) y)
  have : clog 0 = fun _ => 0 := by
    funext x
    have := clog_bound 0 x
    simpa using this
  simp [cent,this]

theorem cent_bound (m : ℕ) (y : ℝ) : cent m y ≤ m * |y - 1| := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => clog_bound m x

theorem cent_limit {y : ℝ} (hy : 0 ≤ y) : Tendsto (fun m => cent m y) atTop (𝓝 (InformationTheory.klFun y)) := by
  have he : (∫ x in (1:ℝ)..y, Real.log x) = InformationTheory.klFun y := by
    rw [integral_log,InformationTheory.klFun]
    simp
    ring
  rw [← he]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun x => |Real.log x|)
    (Eventually.of_forall fun m => (clog_cont m).aestronglyMeasurable) ?_
    intervalIntegral.intervalIntegrable_log'.abs ?_
  · refine Eventually.of_forall fun m => ae_of_all _ fun x hx => ?_
    have hx0 : 0 < x := (le_min zero_le_one hy).trans_lt hx.1
    exact clog_le_log m hx0
  · refine ae_of_all _ fun x hx => ?_
    have hx0 : 0 < x := (le_min zero_le_one hy).trans_lt hx.1
    exact tendsto_const_nhds.congr' ((clog_eventually hx0).mono fun m h => h.symm)

/-- The production of the cut entropy at one collision. -/
def cutDiss (m : ℕ) (b x y w : ℝ) : ℝ := b * ((x - y) * (clog m (x/w) - clog m (y/w)))

theorem cutDiss_nn (m : ℕ) {b x y w : ℝ} (hb : 0 ≤ b) (hw : 0 < w) : 0 ≤ cutDiss m b x y w := by
  refine mul_nonneg hb ?_
  rcases le_total y x with h | h
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (clog_mono m (by gcongr)))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (clog_mono m (by gcongr)))

theorem cutDiss_mono {m k : ℕ} (h : m ≤ k) {b x y w : ℝ} (hb : 0 ≤ b) (hw : 0 < w) :
    cutDiss m b x y w ≤ cutDiss k b x y w := by
  refine mul_le_mul_of_nonneg_left ?_ hb
  rcases le_total y x with hxy | hxy
  · exact mul_le_mul_of_nonneg_left (clog_gap h (by gcongr)) (sub_nonneg.mpr hxy)
  · have := clog_gap h (show x/w ≤ y/w by gcongr)
    exact mul_le_mul_of_nonpos_left (by linarith) (sub_nonpos.mpr hxy)

theorem cutDiss_swap (m : ℕ) (b x y w : ℝ) : cutDiss m b x y w = cutDiss m b y x w := by
  unfold cutDiss
  ring

theorem cutDiss_limit {b x y w : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 < w) :
    Tendsto (fun m => ENNReal.ofReal (cutDiss m b x y w)) atTop (𝓝 (diss b x y)) := by
  unfold diss
  by_cases h0 : b = 0 ∨ x = y
  · rw [if_pos h0]
    have : ∀ m, cutDiss m b x y w = 0 := by
      intro m
      unfold cutDiss
      rcases h0 with h | h <;> simp [h]
    simp [this]
  rw [if_neg h0]
  push_neg at h0
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm h0.1)
  -- one zero
  have zero (x : ℝ) (hx : 0 < x) : Tendsto (fun m => ENNReal.ofReal (cutDiss m b x 0 w)) atTop (𝓝 ⊤) := by
    refine ENNReal.tendsto_ofReal_atTop.comp ?_
    have h₁ : Tendsto (fun m : ℕ => b * (x * (Real.log (x/w) + m))) atTop atTop :=
      ((tendsto_atTop_add_const_left _ (Real.log (x/w)) (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hx).const_mul_atTop hb'
    refine h₁.congr' ?_
    filter_upwards [clog_eventually (div_pos hx hw)] with m hm
    simp only [cutDiss,hm,zero_div,clog_nonpos m le_rfl]
    ring
  by_cases hz : x = 0 ∨ y = 0
  · rw [if_pos hz]
    rcases hz with rfl | rfl
    · simp_rw [cutDiss_swap _ b 0 y w]
      exact zero y (lt_of_le_of_ne hy h0.2)
    · exact zero x (lt_of_le_of_ne hx (Ne.symm h0.2))
  · rw [if_neg hz]
    push_neg at hz
    have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm hz.1)
    have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm hz.2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [clog_eventually (div_pos hx' hw),clog_eventually (div_pos hy' hw)] with m h₁ h₂
    congr 1
    unfold cutDiss
    rw [h₁,h₂,Real.log_div hx'.ne' hw.ne',Real.log_div hy'.ne' hw.ne',Real.log_div hx'.ne' hy'.ne']
    ring

/-- The chain rule in time for a function with a bounded continuous derivative. -/
theorem time_chain {s t : ℝ} (hst : s ≤ t) {u Z Φ ℓ : ℝ → ℝ} (hΦ : ∀ x, HasDerivAt Φ (ℓ x) x) {K : ℝ}
    (hK : ∀ x, |ℓ x| ≤ K) (hi : IntegrableOn Z (Ioc s t))
    (h : ∀ r ∈ Icc s t, u r - u s = ∫ x in Ioc s r, Z x) :
    Φ (u t) - Φ (u s) = ∫ r in Ioc s t, ℓ (u r) * Z r := by
  let g (x : ℝ) := u s + ∫ y in s..x, Z y
  have hI : IntervalIntegrable Z volume s t := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 hi
  have he (x) (hx : x ∈ Icc s t) : g x = u x := by
    unfold g
    rw [intervalIntegral.integral_of_le hx.1,← h x hx,add_sub_cancel]
  have hs : s ∈ uIcc s t := left_mem_uIcc
  have hg : AbsolutelyContinuousOnInterval g s t := by
    have hc : ContDiffOn ℝ 1 (fun _ : ℝ => u s) (uIcc s t) := contDiffOn_const
    exact hc.absolutelyContinuousOnInterval.add (hI.absolutelyContinuousOnInterval_intervalIntegral hs)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hL : LipschitzWith ⟨K,hK0⟩ Φ := lipschitzWith_of_nnnorm_deriv_le (fun x => (hΦ x).differentiableAt)
    fun x => by rw [(hΦ x).deriv]; exact hK x
  have hG : AbsolutelyContinuousOnInterval (fun x => Φ (g x)) s t :=
    (hL.lipschitzOnWith (s := univ)).comp_absolutelyContinuousOnInterval (mapsTo_univ _ _) hg
  have heq : (∫ x in Ioc s t, deriv (fun x => Φ (g x)) x) = Φ (g t) - Φ (g s) := by
    rw [← intervalIntegral.integral_of_le hst]
    exact hG.integral_deriv_eq_sub
  rw [he t ⟨hst,le_rfl⟩,he s ⟨le_rfl,hst⟩] at heq
  rw [← heq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hI.ae_hasDerivAt_integral] with r hr hdiff
  have hx : r ∈ uIcc s t := (uIcc_of_le hst).symm ▸ Ioc_subset_Icc_self hr
  have hg' : HasDerivAt g (Z r) r := (hdiff hx s hs).const_add _
  have := ((hΦ (g r)).comp r hg').deriv
  change deriv (Φ ∘ g) r = _
  rw [this,he r (Ioc_subset_Icc_self hr)]

end Kinetic.Kac.Flow
end
