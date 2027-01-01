module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFlow
public import Kinetic.WeakNoLoss
public import Kinetic.SubseqL1

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Flow
variable {n : ℕ}

theorem gap_int {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b : X → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) :
    Integrable (fun x => |a x - b x|) μ := (ha.sub hb).abs

/-- Lower semicontinuity of an integral along two sequences that converge in the mean. -/
theorem lsc_pair {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b : ℕ → X → ℝ} {a₀ b₀ : X → ℝ}
    (ha : ∀ k, Integrable (a k) μ) (ha₀ : Integrable a₀ μ) (hb : ∀ k, Integrable (b k) μ) (hb₀ : Integrable b₀ μ)
    (hal : Tendsto (fun k => ∫ x, |a k x - a₀ x| ∂μ) atTop (𝓝 0))
    (hbl : Tendsto (fun k => ∫ x, |b k x - b₀ x| ∂μ) atTop (𝓝 0))
    {G : ℕ → X → ℝ → ℝ → ℝ≥0∞} {G₀ : X → ℝ → ℝ → ℝ≥0∞} (hm : ∀ k, AEMeasurable (fun x => G k x (a k x) (b k x)) μ)
    (hG : ∀ᵐ x ∂μ, ∀ p : ℕ → ℕ, Tendsto p atTop atTop → Tendsto (fun k => a (p k) x) atTop (𝓝 (a₀ x)) →
      Tendsto (fun k => b (p k) x) atTop (𝓝 (b₀ x)) →
      Tendsto (fun k => G (p k) x (a (p k) x) (b (p k) x)) atTop (𝓝 (G₀ x (a₀ x) (b₀ x)))) :
    (∫⁻ x, G₀ x (a₀ x) (b₀ x) ∂μ) ≤ liminf (fun k => ∫⁻ x, G k x (a k x) (b k x) ∂μ) atTop := by
  refine Weak.le_liminf_of_closed fun p hp C hC => ?_
  obtain ⟨q,hq,h₁⟩ := l1_ae_subseq (fun k => ha (p k)) ha₀ (hal.comp hp.tendsto_atTop)
  obtain ⟨r,hr,h₂⟩ := l1_ae_subseq (fun k => hb (p (q k))) hb₀ (hbl.comp (hp.comp hq).tendsto_atTop)
  have hpq := (hp.comp hq).comp hr
  calc (∫⁻ x, G₀ x (a₀ x) (b₀ x) ∂μ) = ∫⁻ x, liminf (fun k => G (p (q (r k))) x (a (p (q (r k))) x) (b (p (q (r k))) x)) atTop ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hG,h₁,h₂] with x hx h₃ h₄
        exact (hx _ hpq.tendsto_atTop (h₃.comp hr.tendsto_atTop) h₄).liminf_eq.symm
    _ ≤ liminf (fun k => ∫⁻ x, G (p (q (r k))) x (a (p (q (r k))) x) (b (p (q (r k))) x) ∂μ) atTop :=
        lintegral_liminf_le' fun k => hm _
    _ ≤ C := liminf_le_of_frequently_le' (Frequently.of_forall fun k => hC _)

/-- A jointly measurable version of a limit in the mean at each time. -/
theorem joint_version {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {u : ℕ → ℝ → X → ℝ} {f : ℝ → X → ℝ}
    (hm : ∀ k, Measurable (Function.uncurry (u k))) (hu : ∀ k t, 0 ≤ t → Integrable (u k t) μ)
    (hf : ∀ t, 0 ≤ t → Integrable (f t) μ) (h0 : ∀ t x, 0 ≤ t → 0 ≤ f t x)
    (hl : ∀ t, 0 ≤ t → Tendsto (fun k => ∫ x, |u k t x - f t x| ∂μ) atTop (𝓝 0)) :
    ∃ f' : ℝ → X → ℝ, Measurable (Function.uncurry f') ∧ (∀ t x, 0 ≤ f' t x) ∧ ∀ t, 0 ≤ t → f' t =ᵐ[μ] f t := by
  classical
  let v (k : ℕ) (t : ℝ) := u k (max t 0)
  have hv (k) : Measurable (Function.uncurry (v k)) :=
    (hm k).comp ((measurable_fst.max measurable_const).prodMk measurable_snd)
  let e (k l : ℕ) (t : ℝ) := ∫ x, |v k t x - v l t x| ∂μ
  have he (k l) : Measurable (e k l) :=
    ((hv k).sub (hv l)).abs.stronglyMeasurable.integral_prod_right'.measurable
  have hvi (k t) : Integrable (v k t) μ := hu k _ (le_max_right _ _)
  have hfi (t) : Integrable (f (max t 0)) μ := hf _ (le_max_right _ _)
  have hel (k l t) : e k l t ≤ (∫ x, |v k t x - f (max t 0) x| ∂μ) + ∫ x, |v l t x - f (max t 0) x| ∂μ := by
    rw [← integral_add (gap_int (hvi k t) (hfi t)) (gap_int (hvi l t) (hfi t))]
    refine integral_mono (gap_int (hvi k t) (hvi l t)) ((gap_int (hvi k t) (hfi t)).add (gap_int (hvi l t) (hfi t))) fun x => ?_
    have := abs_sub_le (v k t x) (f (max t 0) x) (v l t x)
    rwa [abs_sub_comm (f (max t 0) x)] at this
  let P (j : ℕ) (t : ℝ) (K : ℕ) : Prop := ∀ l, K ≤ l → e K l t ≤ (1/2:ℝ)^j
  have hP (j t) : ∃ K, P j t K := by
    have hpos : (0:ℝ) < (1/2)^j / 2 := by positivity
    obtain ⟨K,hK⟩ := eventually_atTop.mp ((hl (max t 0) (le_max_right _ _)).eventually (gt_mem_nhds hpos))
    refine ⟨K,fun l hKl => (hel K l t).trans ?_⟩
    have h₁ := hK K le_rfl
    have h₂ := hK l hKl
    simp only [v]
    linarith
  have hPm (j K) : MeasurableSet {t | P j t K} := by
    have : {t | P j t K} = ⋂ l, {t | K ≤ l → e K l t ≤ (1/2:ℝ)^j} := by
      ext t
      simp only [mem_setOf_eq,mem_iInter,P]
    rw [this]
    refine MeasurableSet.iInter fun l => ?_
    by_cases h : K ≤ l
    · simp only [h,true_imp_iff]
      exact measurableSet_le (he K l) measurable_const
    · simp [h]
  let K (j : ℕ) (t : ℝ) : ℕ := Nat.find (hP j t)
  have hKm (j) : Measurable (K j) := measurable_find (hP j) (hPm j)
  let w (j : ℕ) (y : ℝ × X) : ℝ := v (K j y.1) y.1 y.2
  have hw (j) : Measurable (w j) := by
    have h₁ : Measurable (fun z : ℕ × (ℝ × X) => v z.1 z.2.1 z.2.2) :=
      measurable_from_prod_countable_right fun k => hv k
    exact h₁.comp (((hKm j).comp measurable_fst).prodMk measurable_id)
  have hwl (j) (t : ℝ) (ht : 0 ≤ t) : (∫ x, |w j (t,x) - f t x| ∂μ) ≤ (1/2:ℝ)^j := by
    have hmt : max t 0 = t := max_eq_left ht
    have hspec : P j t (K j t) := Nat.find_spec (hP j t)
    have hlim : Tendsto (fun l => (1/2:ℝ)^j + ∫ x, |v l t x - f t x| ∂μ) atTop (𝓝 ((1/2:ℝ)^j + 0)) := by
      refine tendsto_const_nhds.add ?_
      simp only [v,hmt]
      exact hl t ht
    rw [add_zero] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (K j t)] with l hKl
    refine le_trans ?_ (add_le_add_left (hspec l hKl) _)
    have hft := hf t ht
    have hwi : Integrable (fun x => w j (t,x)) μ := hvi (K j t) t
    have e : e (K j t) l t + (∫ x, |v l t x - f t x| ∂μ) = ∫ x, |v (K j t) t x - v l t x| + |v l t x - f t x| ∂μ :=
      (integral_add (gap_int (hvi (K j t) t) (hvi l t)) (gap_int (hvi l t) hft)).symm
    rw [e]
    exact integral_mono (gap_int hwi hft) ((gap_int (hvi (K j t) t) (hvi l t)).add (gap_int (hvi l t) hft))
      fun x => abs_sub_le _ _ _
  refine ⟨fun t x => max 0 (limsup (fun j => w j (t,x)) atTop),measurable_const.max (Measurable.limsup hw),
    fun t x => le_max_left _ _,fun t ht => ?_⟩
  -- the errors are summable
  have hsum : ∀ᵐ x ∂μ, Summable fun j => |w j (t,x) - f t x| := by
    have hwi (j) : Integrable (fun x => |w j (t,x) - f t x|) μ := gap_int (hvi (K j t) t) (hf t ht)
    have h₁ : (∫⁻ x, ∑' j, ENNReal.ofReal |w j (t,x) - f t x| ∂μ) < ⊤ := by
      rw [lintegral_tsum fun j => (hwi j).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
      have h₂ (j) : (∫⁻ x, ENNReal.ofReal |w j (t,x) - f t x| ∂μ) ≤ ENNReal.ofReal ((1/2:ℝ)^j) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hwi j) (ae_of_all _ fun x => abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hwl j t ht)
      refine (ENNReal.tsum_le_tsum h₂).trans_lt ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) summable_geometric_two]
      exact ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun j => (hwi j).aestronglyMeasurable.aemeasurable.ennreal_ofReal) h₁.ne] with x hx
    have := ENNReal.summable_toReal hx.ne
    exact this.congr fun j => ENNReal.toReal_ofReal (abs_nonneg _)
  filter_upwards [hsum] with x hx
  have h₁ : Tendsto (fun j => w j (t,x)) atTop (𝓝 (f t x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact hx.tendsto_atTop_zero
  change max 0 (limsup (fun j => w j (t,x)) atTop) = _
  rw [h₁.limsup_eq,max_eq_right (h0 t x ht)]

end Kinetic.Kac.Flow
end
