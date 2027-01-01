module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.FloorHardTwo
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Floor
open Weak Kac.Hard Kac.Free

variable {γ A β : ℝ} {b : ℝ → ℝ} {f₀ : Density} {f : Path}

/-- Almost every point of a set is a point of density. -/
theorem dense_point {S : Set Vel} (hS : MeasurableSet S) : ∀ᵐ x ∂volume.restrict S, ∀ ε : ℝ≥0∞, 0 < ε →
    ∀ᶠ r in 𝓝[>] (0:ℝ), volume (Metric.closedBall x r \ S) ≤ ε * volume (Metric.closedBall x r) := by
  have h := ae_restrict_of_ae (s := S) (Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet (volume : Measure Vel) hS.compl)
  filter_upwards [h,ae_restrict_mem hS] with x hx hxS ε hε
  have h₁ : Sᶜ.indicator (1 : Vel → ℝ≥0∞) x = 0 := indicator_of_notMem (show x ∉ Sᶜ from fun h' => h' hxS) _
  rw [h₁] at hx
  filter_upwards [hx.eventually (gt_mem_nhds hε),self_mem_nhdsWithin] with r hr hr0
  have h₂ : Metric.closedBall x r \ S = Sᶜ ∩ Metric.closedBall x r := by rw [diff_eq,inter_comm]
  rw [h₂]
  exact (ENNReal.div_le_iff (Metric.measure_closedBall_pos volume x hr0).ne' measure_closedBall_lt_top.ne).mp hr.le

theorem ball_scale (x : Vel) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = 512 * volume (Metric.closedBall (0:Vel) (r/8)) := by
  rw [Measure.addHaar_closedBall _ _ hr,Measure.addHaar_closedBall _ _ (by positivity : 0 ≤ r/8),← mul_assoc]
  congr 1
  rw [show (512:ℝ≥0∞) = ENNReal.ofReal 512 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  simp only [finrank_euclideanSpace,Fintype.card_fin]
  ring

/-- Two balls in which a given density is mostly large. -/
theorem dense_pair {h : Density} (hm : Measurable h) (h0 : ∀ v, 0 ≤ h v) (h1 : mass h = 1) : ∃ (p q : Vel) (δ κ : ℝ), 0 < δ ∧ 0 < κ ∧
    100*δ ≤ ‖p-q‖ ∧ sparse h κ p δ ≤ volume (Metric.closedBall (0:Vel) (δ/8)) / 128 ∧
    sparse h κ q δ ≤ volume (Metric.closedBall (0:Vel) (δ/8)) / 128 := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, volume {x | 1/((n:ℝ)+1) ≤ h x} ≠ 0 := by
    by_contra hc
    push Not at hc
    have h₁ : h =ᵐ[volume] 0 := by
      have h₂ : ∀ᵐ x, ∀ n : ℕ, h x < 1/((n:ℝ)+1) := by
        rw [ae_all_iff]
        intro n
        rw [ae_iff]
        simpa only [not_lt] using hc n
      filter_upwards [h₂] with x hx
      exact le_antisymm (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n => (hx n).le) (h0 x)
    have h₂ : mass h = 0 := by rw [mass,integral_congr_ae h₁]; simp
    rw [h₂] at h1
    exact zero_ne_one h1
  let κ := 1/((n:ℝ)+1)
  have hκ : 0 < κ := by positivity
  let S : Set Vel := {x | κ ≤ h x}
  have hS : MeasurableSet S := measurableSet_le measurable_const hm
  have hne : NeZero (volume.restrict S) := ⟨fun h' => hn (Measure.restrict_eq_zero.mp h')⟩
  obtain ⟨p,hp⟩ := (dense_point hS).exists
  have hpq : ∀ᵐ x ∂volume.restrict S, x ≠ p := ae_restrict_of_ae (by simp [ae_iff])
  obtain ⟨q,hq,hqp⟩ := ((dense_point hS).and hpq).exists
  have hd : 0 < ‖p-q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqp.symm)
  let ε : ℝ≥0∞ := (512*128)⁻¹
  have hε : 0 < ε := ENNReal.inv_pos.mpr (by norm_num)
  have hsmall : ∀ᶠ r in 𝓝[>] (0:ℝ), r < ‖p-q‖/100 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  obtain ⟨δ,⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := (((hp ε hε).and (hq ε hε)).and hsmall |>.and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := h₄
  have e : ε * (512 * volume (Metric.closedBall (0:Vel) (δ/8))) = volume (Metric.closedBall (0:Vel) (δ/8)) / 128 := by
    simp only [ε]
    rw [ENNReal.mul_inv (by norm_num) (by norm_num),← mul_assoc,ENNReal.div_eq_inv_mul]
    congr 1
    rw [mul_comm (512:ℝ≥0∞)⁻¹,mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),mul_one]
  rw [ball_scale p hδ.le,e] at h₁
  rw [ball_scale q hδ.le,e] at h₂
  exact ⟨p,q,δ,κ,hδ,hκ,by linarith,h₁,h₂⟩

/-- The sparse part changes little under a small change in the mean. -/
theorem sparse_close {g h : Density} (hg : Measurable g) (hh : Measurable h) {κ : ℝ} (hκ : 0 < κ) (p : Vel) (δ : ℝ) :
    sparse g (κ/2) p δ ≤ sparse h κ p δ + (∫⁻ v, ENNReal.ofReal |g v - h v|) / ENNReal.ofReal (κ/2) := by
  have h₁ : Metric.closedBall p δ \ {x | κ/2 ≤ g x} ⊆ (Metric.closedBall p δ \ {x | κ ≤ h x}) ∪
      {x | ENNReal.ofReal (κ/2) ≤ ENNReal.ofReal |g x - h x|} := by
    rintro x ⟨hx,hx'⟩
    have h₂ : g x < κ/2 := not_le.mp hx'
    by_cases h₃ : κ ≤ h x
    · refine Or.inr (ENNReal.ofReal_le_ofReal ?_)
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · exact Or.inl ⟨hx,h₃⟩
  refine (measure_mono h₁).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  exact meas_ge_le_lintegral_div (hg.sub hh).abs.ennreal_ofReal.aemeasurable (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top

/-- Each sequence of states of a solution has a limit point in the mean. -/
theorem compact_states (h0 : ProbState f₀) (hf : conservative (power γ b) f₀ f)
    (hl : ∃ g : Density, Admissible g ∧ Tendsto (fun t => ∫ v, |f t v - g v|) atTop (𝓝 0)) {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) :
    ∃ h : Density, Admissible h ∧ mass h = 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => ∫ v, |f (s (φ n)) v - h v|) atTop (𝓝 0) := by
  by_cases hc : ∃ R : ℝ, ∃ᶠ n in atTop, s n ≤ R
  · obtain ⟨R,hR⟩ := hc
    have hfr : ∃ᶠ n in atTop, s n ∈ Icc 0 R := hR.mono fun n hn => ⟨hs n,hn⟩
    obtain ⟨t,_,φ,hφ,hl'⟩ := isCompact_Icc.tendsto_subseq' hfr
    have ht : 0 ≤ t := ge_of_tendsto' hl' fun n => hs _
    obtain ⟨a₁,a₂,_⟩ := sol_state h0 hf ht
    refine ⟨f t,a₁,a₂,φ,hφ,?_⟩
    exact ((hf.2.2.1 t ht).2.2.2.2).comp (tendsto_nhdsWithin_iff.mpr ⟨hl',Eventually.of_forall fun n => hs _⟩)
  · push Not at hc
    have hst : Tendsto s atTop atTop := tendsto_atTop.mpr fun R => by
      exact (hc R).mono fun n hn => hn.le
    obtain ⟨g,hg,hgl⟩ := hl
    have hlim := hgl.comp hst
    refine ⟨g,hg,?_,id,strictMono_id,hlim⟩
    have h₁ (n : ℕ) : |1 - mass g| ≤ ∫ v, |f (s n) v - g v| := by
      obtain ⟨a₁,a₂,_⟩ := sol_state h0 hf (hs n)
      have : 1 - mass g = ∫ v, (f (s n) v - g v) := by
        rw [integral_sub a₁.2.2.1 hg.2.2.1]
        change _ = mass (f (s n)) - mass g
        rw [a₂]
      rw [this]
      exact abs_integral_le_integral_abs
    have h₂ : |1 - mass g| ≤ 0 := ge_of_tendsto' hlim h₁
    have h₃ := abs_eq_zero.mp (le_antisymm h₂ (abs_nonneg _))
    linarith

/-- All states of a solution are mostly large in two balls, with common bounds. -/
theorem dense_states (h0 : ProbState f₀) (hf : conservative (power γ b) f₀ f)
    (hl : ∃ g : Density, Admissible g ∧ Tendsto (fun t => ∫ v, |f t v - g v|) atTop (𝓝 0)) :
    ∃ m : ℝ, 1 ≤ m ∧ ∀ s ≥ 0, ∃ (p q : Vel) (δ : ℝ), ‖p‖ ≤ m ∧ ‖q‖ ≤ m ∧ 1/m ≤ δ ∧ 100*δ ≤ ‖p-q‖ ∧
      sparse (f s) (1/m) p δ ≤ volume (Metric.closedBall (0:Vel) (δ/8)) / 64 ∧
      sparse (f s) (1/m) q δ ≤ volume (Metric.closedBall (0:Vel) (δ/8)) / 64 := by
  by_contra hc
  push Not at hc
  have hc' (n : ℕ) := hc ((n:ℝ)+1) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  choose s hs hbad using hc'
  obtain ⟨h,hh,hh1,φ,hφ,hlim⟩ := compact_states h0 hf hl hs
  obtain ⟨p,q,δ,κ,hδ,hκ,hd,hp,hq⟩ := dense_pair hh.1 hh.2.1 hh1
  let V := volume (Metric.closedBall (0:Vel) (δ/8))
  have hV : 0 < V := Metric.measure_closedBall_pos volume _ (by positivity)
  have hVt : V ≠ ⊤ := measure_closedBall_lt_top.ne
  have hlim' : Tendsto (fun n => (∫⁻ v, ENNReal.ofReal |f (s (φ n)) v - h v|) / ENNReal.ofReal (κ/2)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n => ENNReal.ofReal (∫ v, |f (s (φ n)) v - h v|)) atTop (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).comp hlim
      rwa [ENNReal.ofReal_zero] at this
    have h₂ := ENNReal.Tendsto.div_const h₁ (b := ENNReal.ofReal (κ/2)) (Or.inr (ENNReal.ofReal_pos.mpr (by positivity)).ne')
    rw [ENNReal.zero_div] at h₂
    refine h₂.congr fun n => ?_
    congr 1
    exact ofReal_integral_eq_lintegral_ofReal (((sol_state h0 hf (hs (φ n))).1.2.2.1.sub hh.2.2.1).abs) (ae_of_all _ fun _ => abs_nonneg _)
  have hV' : 0 < V/128 := ENNReal.div_pos hV.ne' (by norm_num)
  have hn : Tendsto (fun n => ((φ n : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  obtain ⟨n,⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := ((((hlim'.eventually (gt_mem_nhds hV')).and (hn.eventually_ge_atTop ‖p‖)).and (hn.eventually_ge_atTop ‖q‖)).and
    (hn.eventually_ge_atTop (1/δ))).and (hn.eventually_ge_atTop (2/κ)) |>.exists
  let N : ℝ := ((φ n : ℕ) : ℝ)
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hδN : 1/(N+1) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ N*δ := (div_le_iff₀ hδ).mp h₄
    nlinarith
  have hκN : 1/(N+1) ≤ κ/2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 2 ≤ N*κ := (div_le_iff₀ hκ).mp h₅
    nlinarith
  have hsum : V/128 + V/128 = V/64 := by
    rw [← two_mul,ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul,← mul_assoc]
    congr 1
    rw [show (128:ℝ≥0∞) = 2*64 by norm_num,ENNReal.mul_inv (by norm_num) (by norm_num),← mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
  have hup (x : Vel) (hx : sparse h κ x δ ≤ V/128) : sparse (f (s (φ n))) (1/(N+1)) x δ ≤ V/64 := by
    have a₁ : sparse (f (s (φ n))) (1/(N+1)) x δ ≤ sparse (f (s (φ n))) (κ/2) x δ :=
      measure_mono (diff_subset_diff_right fun y hy => hκN.trans hy)
    refine a₁.trans ((sparse_close (sol_state h0 hf (hs _)).1.1 hh.1 hκ x δ).trans ?_)
    rw [← hsum]
    exact add_le_add hx h₁.le
  exact absurd (hup q hq) (not_le.mpr (hbad (φ n) p q δ (by linarith) (by linarith) hδN hd (hup p hp)))

end Kinetic.Kac.Floor
end
