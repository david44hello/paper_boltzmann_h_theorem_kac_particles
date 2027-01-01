module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.WeakPair
public import Kinetic.DissReal

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Weak

/-- Tangent planes of (x-y) log (x/y), one for each positive slope. -/
def slopeX (s : ℝ) : ℝ := 1 - s - Real.log s
def slopeY (s : ℝ) : ℝ := 1 - 1/s + Real.log s

theorem plane_le {s x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) {b : ℝ} (hb : 0 ≤ b) :
    ENNReal.ofReal (b * (slopeX s * x + slopeY s * y)) ≤ diss b x y := by
  have hls : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs
  have hls' : 1 - 1/s ≤ Real.log s := by
    have := Real.one_sub_inv_le_log_of_pos hs
    rwa [one_div]
  unfold diss
  split_ifs with h₁ h₂
  · rcases h₁ with h₁|h₁
    · simp [h₁]
    · subst h₁
      refine (ENNReal.ofReal_eq_zero.mpr ?_).le
      have h : slopeX s * x + slopeY s * x = (2 - s - 1/s) * x := by unfold slopeX slopeY; ring
      rw [h]
      have h' : 2 - s - 1/s ≤ 0 := by
        have : 2 - s - 1/s = -((s-1)^2/s) := by field_simp; ring
        rw [this]
        exact neg_nonpos.mpr (by positivity)
      exact mul_nonpos_of_nonneg_of_nonpos hb (mul_nonpos_of_nonpos_of_nonneg h' hx)
  · exact le_top
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hb
    push Not at h₂
    have hx' : 0 < x := hx.lt_of_ne h₂.1.symm
    have hy' : 0 < y := hy.lt_of_ne h₂.2.symm
    have hsx : 0 < s * x / y := by positivity
    have hsy : 0 < y / (s * x) := by positivity
    have e₁ : Real.log (s*x/y) = Real.log s + Real.log (x/y) := by
      rw [mul_div_assoc,Real.log_mul hs.ne' (by positivity)]
    have e₂ : Real.log (y/(s*x)) = -(Real.log s + Real.log (x/y)) := by
      rw [← e₁,← Real.log_inv,inv_div]
    have i₁ := Real.log_le_sub_one_of_pos hsy
    have i₂ := Real.log_le_sub_one_of_pos hsx
    rw [e₂] at i₁
    rw [e₁] at i₂
    have j₁ := mul_le_mul_of_nonneg_left i₁ hx
    have j₂ := mul_le_mul_of_nonneg_left i₂ hy
    have k₁ : x * (y/(s*x) - 1) = y/s - x := by field_simp
    have k₂ : y * (s*x/y - 1) = s*x - y := by field_simp
    rw [k₁] at j₁
    rw [k₂] at j₂
    unfold slopeX slopeY
    have k₃ : y/s = 1/s*y := by ring
    rw [k₃] at j₁
    nlinarith

/-- The slope chosen for the limit, kept between 1/m and m. -/
def bestSlope (m : ℕ) (x y : ℝ) : ℝ :=
  if x = 0 then (m:ℝ)+1 else max (1/((m:ℝ)+1)) (min ((m:ℝ)+1) (y/x))

theorem bestSlope_bounds (m : ℕ) (x y : ℝ) :
    1/((m:ℝ)+1) ≤ bestSlope m x y ∧ bestSlope m x y ≤ (m:ℝ)+1 := by
  have h : 1/((m:ℝ)+1) ≤ (m:ℝ)+1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  unfold bestSlope
  split_ifs
  · exact ⟨h,le_rfl⟩
  · exact ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

theorem bestSlope_pos (m : ℕ) (x y : ℝ) : 0 < bestSlope m x y :=
  (by positivity : (0:ℝ) < 1/((m:ℝ)+1)).trans_le (bestSlope_bounds m x y).1

theorem slope_bounds (m : ℕ) (x y : ℝ) :
    |slopeX (bestSlope m x y)| ≤ 3*((m:ℝ)+1) ∧ |slopeY (bestSlope m x y)| ≤ 3*((m:ℝ)+1) := by
  obtain ⟨h₁,h₂⟩ := bestSlope_bounds m x y
  have hp := bestSlope_pos m x y
  set s := bestSlope m x y
  have hm : (1:ℝ) ≤ (m:ℝ)+1 := by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hi : 1/s ≤ (m:ℝ)+1 := by
    rw [div_le_iff₀ hp]
    rw [div_le_iff₀ (by positivity)] at h₁
    linarith
  have hi' : 0 < 1/s := by positivity
  have l₁ := Real.log_le_sub_one_of_pos hp
  have l₂ := Real.one_sub_inv_le_log_of_pos hp
  rw [← one_div] at l₂
  constructor <;> rw [abs_le] <;> constructor <;> simp only [slopeX,slopeY] <;> linarith

theorem bestSlope_meas (m : ℕ) : Measurable (fun p : ℝ × ℝ => bestSlope m p.1 p.2) := by
  unfold bestSlope
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const ?_
  exact measurable_const.max (measurable_const.min (measurable_snd.div measurable_fst))

theorem slopeX_meas : Measurable slopeX := by
  unfold slopeX
  exact (measurable_const.sub measurable_id).sub Real.measurable_log
theorem slopeY_meas : Measurable slopeY := by
  unfold slopeY
  exact (measurable_const.sub (measurable_const.div measurable_id)).add Real.measurable_log

/-- With the best slopes the planes recover the production density. -/
theorem planes_recover {b x y : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    diss b x y ≤ liminf (fun m : ℕ => ENNReal.ofReal (if b ≤ m then
      b * (slopeX (bestSlope m x y) * x + slopeY (bestSlope m x y) * y) else 0)) atTop := by
  have hN : ∀ᶠ m : ℕ in atTop, b ≤ m := by
    obtain ⟨N,hN⟩ := exists_nat_ge b
    filter_upwards [eventually_ge_atTop N] with m hm
    exact hN.trans (by exact_mod_cast hm)
  have hcast : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun m : ℕ => Real.log ((m:ℝ)+1)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  unfold diss
  split_ifs with h₁ h₂
  · exact zero_le
  · push Not at h₁
    have hb' : 0 < b := hb.lt_of_ne h₁.1.symm
    refine le_of_eq (Tendsto.liminf_eq ?_).symm
    refine ENNReal.tendsto_ofReal_nhds_top.mpr ?_
    rcases h₂ with h₂|h₂
    · subst h₂
      have hy' : 0 < y := hy.lt_of_ne h₁.2
      have hg : Tendsto (fun m : ℕ => b*y*Real.log ((m:ℝ)+1)) atTop atTop :=
        hlog.const_mul_atTop (by positivity)
      refine tendsto_atTop_mono' _ ?_ hg
      filter_upwards [hN] with m hm
      rw [if_pos hm]
      have hbs : bestSlope m 0 y = (m:ℝ)+1 := by simp [bestSlope]
      rw [hbs]
      have : 0 ≤ 1 - 1/((m:ℝ)+1) := by
        rw [sub_nonneg,div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
      unfold slopeY
      have h' : 0 ≤ b * y * (1 - 1/((m:ℝ)+1)) := by positivity
      calc b*y*Real.log ((m:ℝ)+1) ≤ b*y*Real.log ((m:ℝ)+1) + b * y * (1 - 1/((m:ℝ)+1)) := by linarith
        _ = _ := by ring
    · subst h₂
      have hx' : 0 < x := hx.lt_of_ne h₁.2.symm
      have hg : Tendsto (fun m : ℕ => b*x*Real.log ((m:ℝ)+1)) atTop atTop :=
        hlog.const_mul_atTop (by positivity)
      refine tendsto_atTop_mono' _ ?_ hg
      filter_upwards [hN] with m hm
      rw [if_pos hm]
      have hbs : bestSlope m x 0 = 1/((m:ℝ)+1) := by
        have : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
        rw [bestSlope,if_neg hx'.ne',zero_div,min_eq_right (by positivity),max_eq_left this.le]
      rw [hbs]
      have : 0 ≤ 1 - 1/((m:ℝ)+1) := by
        rw [sub_nonneg,div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
      have hl : Real.log (1/((m:ℝ)+1)) = -Real.log ((m:ℝ)+1) := by rw [one_div,Real.log_inv]
      unfold slopeX
      rw [hl]
      have h' : 0 ≤ b * x * (1 - 1/((m:ℝ)+1)) := by positivity
      calc b*x*Real.log ((m:ℝ)+1) ≤ b*x*Real.log ((m:ℝ)+1) + b * x * (1 - 1/((m:ℝ)+1)) := by linarith
        _ = _ := by ring
  · push Not at h₂
    have hx' : 0 < x := hx.lt_of_ne h₂.1.symm
    have hy' : 0 < y := hy.lt_of_ne h₂.2.symm
    refine le_of_eq (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
    have hr : 0 < y/x := by positivity
    filter_upwards [hN,hcast.eventually_ge_atTop (y/x),hcast.eventually_ge_atTop (x/y)] with m hm h₃ h₄
    have hbs : bestSlope m x y = y/x := by
      rw [bestSlope,if_neg hx'.ne',min_eq_right h₃,max_eq_right]
      rw [div_le_div_iff₀ (by positivity) hx']
      rw [div_le_iff₀ hy'] at h₄
      linarith
    rw [if_pos hm,hbs]
    congr 1
    have hl : Real.log (y/x) = -Real.log (x/y) := by rw [← Real.log_inv,inv_div]
    unfold slopeX slopeY
    rw [hl]
    field_simp
    ring

/-- Lower semicontinuity of the entropy production for a fixed kernel, under weak convergence. -/
theorem productionB_lower {M : ℝ} {κ : ℕ → ℝ} {g : ℕ → Density} {h : Density}
    (hκ : Tendsto κ atTop (𝓝 0)) (hg : ∀ n, Tame M κ (g n)) (hh : Tame M κ h) (hw : WeakL1 g h)
    {γ : ℝ} {b : ℝ → ℝ} (hb : Measurable b) {C : ℝ≥0∞}
    (hC : ∀ n, productionB (power γ b) (g n) ≤ C) : productionB (power γ b) h ≤ C := by
  by_cases hC' : C = ⊤
  · rw [hC']
    exact le_top
  let r (z : Collision) := rateAt (power γ b) z
  have hr0 (z) : 0 ≤ r z := rate_nonneg _ _ _
  have hrm : Measurable r := by
    have hm : Measurable (fun z : Collision => ‖z.1.2‖^γ) := by fun_prop
    exact hm.mul (measurable_const.max (hb.comp impact_meas))
  have hx := incoming_meas hh.adm.1
  have hy := outgoing_meas hh.adm.1
  let s (m : ℕ) (z : Collision) := bestSlope m (incoming h z) (outgoing h z)
  have hs (m) : Measurable (s m) := (bestSlope_meas m).comp (hx.prodMk hy)
  let pl (m : ℕ) (z : Collision) := slopeX (s m z) * incoming h z + slopeY (s m z) * outgoing h z
  have hpl (m) : Measurable (pl m) :=
    ((slopeX_meas.comp (hs m)).mul hx).add ((slopeY_meas.comp (hs m)).mul hy)
  let P (m : ℕ) (z : Collision) := (if r z ≤ m ∧ 0 ≤ pl m z then r z else 0) * slopeX (s m z)
  let Q (m : ℕ) (z : Collision) := (if r z ≤ m ∧ 0 ≤ pl m z then r z else 0) * slopeY (s m z)
  have hcut (m : ℕ) : Measurable (fun z => if r z ≤ m ∧ 0 ≤ pl m z then r z else 0) :=
    Measurable.ite ((measurableSet_le hrm measurable_const).inter
      (measurableSet_le measurable_const (hpl m))) hrm measurable_const
  have hPm (m) : Measurable (P m) := (hcut m).mul (slopeX_meas.comp (hs m))
  have hQm (m) : Measurable (Q m) := (hcut m).mul (slopeY_meas.comp (hs m))
  have hc (m : ℕ) (z : Collision) : |if r z ≤ m ∧ 0 ≤ pl m z then r z else 0| ≤ m := by
    split_ifs with hz
    · rw [abs_of_nonneg (hr0 z)]
      exact hz.1
    · simp
  have hPb (m) (z) : |P m z| ≤ m * (3*((m:ℝ)+1)) := by
    rw [abs_mul]
    exact mul_le_mul (hc m z) (slope_bounds _ _ _).1 (abs_nonneg _) (Nat.cast_nonneg m)
  have hQb (m) (z) : |Q m z| ≤ m * (3*((m:ℝ)+1)) := by
    rw [abs_mul]
    exact mul_le_mul (hc m z) (slope_bounds _ _ _).2 (abs_nonneg _) (Nat.cast_nonneg m)
  have hin (u : Density) (hu : Admissible u) (z) : 0 ≤ incoming u z := mul_nonneg (hu.2.1 _) (hu.2.1 _)
  have hon (u : Density) (hu : Admissible u) (z) : 0 ≤ outgoing u z := mul_nonneg (hu.2.1 _) (hu.2.1 _)
  have hle (m) (u : Density) (hu : Admissible u) (z : Collision) :
      ENNReal.ofReal (P m z * incoming u z + Q m z * outgoing u z) ≤
        diss (r z) (incoming u z) (outgoing u z) := by
    by_cases hz : r z ≤ m ∧ 0 ≤ pl m z
    · refine le_trans (le_of_eq ?_) (plane_le (bestSlope_pos m (incoming h z) (outgoing h z))
        (hin u hu z) (hon u hu z) (hr0 z))
      simp only [P,Q,if_pos hz,s]
      congr 1
      ring
    · simp [P,Q,if_neg hz]
  have h4 : (4:ℝ≥0∞) * C ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hC'
  have hstep (m) (u : Density) (hu : Admissible u) :
      Integrable (fun z => P m z * incoming u z + Q m z * outgoing u z) collisionLaw :=
    (incoming_int hu (hPm m) (hPb m)).add (outgoing_int hu (hQm m) (hQb m))
  have hup (n m) : (∫ z, P m z * incoming (g n) z + Q m z * outgoing (g n) z ∂collisionLaw) ≤
      (4 * C).toReal := by
    have hC4 : (∫⁻ z, diss (r z) (incoming (g n) z) (outgoing (g n) z) ∂collisionLaw) ≤ 4 * C := by
      have := hC n
      unfold productionB at this
      rwa [ENNReal.div_le_iff (by norm_num) (by norm_num),mul_comm] at this
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hstep m _ (hg n).adm)]
    refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono h4 ?_)
    exact (lintegral_mono fun z => hle m _ (hg n).adm z).trans hC4
  have hlim (m) : (∫ z, P m z * incoming h z + Q m z * outgoing h z ∂collisionLaw) ≤
      (4 * C).toReal := by
    have ht := (incoming_limit hκ hg hh hw (hPm m) (hPb m)).add
      (outgoing_limit hκ hg hh hw (hQm m) (hQb m))
    rw [← integral_add (incoming_int hh.adm (hPm m) (hPb m)) (outgoing_int hh.adm (hQm m) (hQb m))] at ht
    refine le_of_tendsto' ht fun n => ?_
    rw [← integral_add (incoming_int (hg n).adm (hPm m) (hPb m))
      (outgoing_int (hg n).adm (hQm m) (hQb m))]
    exact hup n m
  have he (m) (z) : P m z * incoming h z + Q m z * outgoing h z =
      if r z ≤ m ∧ 0 ≤ pl m z then r z * pl m z else 0 := by
    by_cases hz : r z ≤ m ∧ 0 ≤ pl m z
    · simp only [P,Q,if_pos hz,pl]
      ring
    · simp [P,Q,if_neg hz]
  have hnn (m) (z) : 0 ≤ P m z * incoming h z + Q m z * outgoing h z := by
    rw [he]
    split_ifs with hz
    · exact mul_nonneg (hr0 z) hz.2
    · exact le_rfl
  have hl (m) : (∫⁻ z, ENNReal.ofReal (P m z * incoming h z + Q m z * outgoing h z) ∂collisionLaw)
      ≤ 4 * C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hstep m h hh.adm) (ae_of_all _ (hnn m))]
    exact (ENNReal.ofReal_le_ofReal (hlim m)).trans_eq (ENNReal.ofReal_toReal h4)
  have hrec (z : Collision) : diss (r z) (incoming h z) (outgoing h z) ≤
      liminf (fun m : ℕ => ENNReal.ofReal (P m z * incoming h z + Q m z * outgoing h z)) atTop := by
    refine (planes_recover (hr0 z) (hin h hh.adm z) (hon h hh.adm z)).trans
      (liminf_le_liminf (Eventually.of_forall fun m => ?_))
    rw [he]
    by_cases hz : r z ≤ m
    · by_cases hz' : 0 ≤ pl m z
      · rw [if_pos hz,if_pos ⟨hz,hz'⟩]
      · rw [if_pos hz,if_neg (fun hh' => hz' hh'.2)]
        exact ENNReal.ofReal_le_ofReal (mul_nonpos_of_nonneg_of_nonpos (hr0 z) (not_le.mp hz').le)
    · rw [if_neg hz]
      simp
  unfold productionB
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num),mul_comm]
  refine (lintegral_mono hrec).trans ((lintegral_liminf_le fun m =>
    (((hPm m).mul hx).add ((hQm m).mul hy)).ennreal_ofReal).trans ?_)
  exact liminf_le_of_frequently_le' (Eventually.of_forall hl).frequently

end Weak

end Kinetic
end
