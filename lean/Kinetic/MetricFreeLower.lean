module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MetricLower
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic

namespace Transport

/-- The coefficients of the linear functions below the integrand. -/
def belowSet (J : ℝ → ℝ → ℝ) : Set (ℝ × ℝ) := {c | ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → c.1*u+c.2*v ≤ J u v}

variable {J : ℝ → ℝ → ℝ}

theorem below_zero (h : LowerSupports J) : ((0,0) : ℝ × ℝ) ∈ belowSet J := fun u v hu hv => by
  simpa using (h u v hu hv).1

theorem below_mix {c e : ℝ × ℝ} (hc : c ∈ belowSet J) (he : e ∈ belowSet J) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ((θ*c.1+(1-θ)*e.1,θ*c.2+(1-θ)*e.2) : ℝ × ℝ) ∈ belowSet J := fun u v hu hv => by
  have h₁ := mul_le_mul_of_nonneg_left (hc u v hu hv) h0
  have h₂ := mul_le_mul_of_nonneg_left (he u v hu hv) (sub_nonneg.mpr h1)
  calc (θ*c.1+(1-θ)*e.1)*u+(θ*c.2+(1-θ)*e.2)*v = θ*(c.1*u+c.2*v)+(1-θ)*(e.1*u+e.2*v) := by ring
    _ ≤ θ*J u v+(1-θ)*J u v := add_le_add h₁ h₂
    _ = J u v := by ring

/-- Countably many linear functions are enough. -/
theorem below_seq (h : LowerSupports J) : ∃ c : ℕ → ℝ × ℝ, (∀ i, c i ∈ belowSet J) ∧
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ∀ r < J x y, ∃ i, r < (c i).1*x+(c i).2*y := by
  have hne : Nonempty (belowSet J) := ⟨⟨_,below_zero h⟩⟩
  obtain ⟨e,he⟩ := TopologicalSpace.exists_dense_seq (belowSet J)
  refine ⟨fun i => e i,fun i => (e i).2,fun x y hx hy r hr => ?_⟩
  obtain ⟨a,b,h₁,h₂⟩ := (h x y hx hy).2.2 r hr
  have ho : IsOpen {c : belowSet J | r < (c : ℝ × ℝ).1*x+(c : ℝ × ℝ).2*y} := isOpen_lt continuous_const (by fun_prop)
  exact he.exists_mem_open ho ⟨⟨(a,b),h₂⟩,h₁⟩

variable {a b A B : Collision → ℝ}

theorem below_meas (h : LowerSupports J) (ha : Weight a) (hb : Weight b) : Measurable fun z => J (a z) (b z) := by
  obtain ⟨c,hc,hs⟩ := below_seq h
  refine measurable_of_Ioi fun r => ?_
  have e : (fun z => J (a z) (b z)) ⁻¹' Ioi r = ⋃ i, {z | r < (c i).1*a z+(c i).2*b z} := by
    ext z
    simp only [mem_preimage,mem_Ioi,mem_iUnion,mem_setOf_eq]
    exact ⟨hs _ _ (ha.nn z) (hb.nn z) r,fun ⟨i,hi⟩ => hi.trans_le (hc i _ _ (ha.nn z) (hb.nn z))⟩
  rw [e]
  exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const ((ha.meas.const_mul _).add (hb.meas.const_mul _))

theorem below_int (h : LowerSupports J) (ha : Weight a) (hb : Weight b) : Integrable (fun z => J (a z) (b z)) collisionLaw := by
  refine (ha.int.add hb.int).mono' (below_meas h ha hb).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  obtain ⟨h₁,h₂,_⟩ := h _ _ (ha.nn z) (hb.nn z)
  rw [Real.norm_of_nonneg h₁]
  exact h₂

/-- A continuous function close to the indicator of a set, in the mean with a weight. -/
theorem soft_indicator {W : Collision → ℝ} (hW : Weight W) {S : Set Collision} (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : Collision → ℝ, Continuous θ ∧ (∀ z, 0 ≤ θ z ∧ θ z ≤ 1) ∧
      (∫ z, |θ z - S.indicator (fun _ => 1) z| * W z ∂collisionLaw) ≤ ε := by
  let μ := collisionLaw.withDensity fun z => ENNReal.ofReal (W z)
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hW.int.2
  have hWm : Measurable fun z => ENNReal.ofReal (W z) := hW.meas.ennreal_ofReal
  have hf : Integrable (S.indicator fun _ => (1:ℝ)) μ := (integrable_const 1).indicator hS
  obtain ⟨g,hg,hgi⟩ := hf.exists_boundedContinuous_integral_sub_le hε
  refine ⟨fun z => max 0 (min (g z) 1),by fun_prop,fun z => ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩,?_⟩
  have e (F : Collision → ℝ) : (∫ z, F z ∂μ) = ∫ z, F z * W z ∂collisionLaw := by
    rw [integral_withDensity_eq_integral_toReal_smul hWm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [ENNReal.toReal_ofReal (hW.nn z),smul_eq_mul]
    ring
  rw [← e fun z => |max 0 (min (g z) 1) - S.indicator (fun _ => 1) z|]
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hf.sub hgi).norm (ae_of_all _ fun z => ?_)) hg
  simp only [Pi.sub_apply,Real.norm_eq_abs]
  by_cases hz : z ∈ S
  · simp only [indicator_of_mem hz]
    rcases le_total (g z) 1 with h₁|h₁
    · rw [min_eq_left h₁,abs_sub_comm,abs_of_nonneg (by linarith : 0 ≤ 1 - g z)]
      rcases le_total 0 (g z) with h₂|h₂
      · rw [max_eq_right h₂,abs_of_nonneg (by linarith)]
      · rw [max_eq_left h₂,sub_zero,abs_one]
        linarith
    · rw [min_eq_right h₁,max_eq_right zero_le_one,sub_self,abs_zero]
      exact abs_nonneg _
  · simp only [indicator_of_notMem hz,sub_zero,zero_sub,abs_neg]
    rcases le_total (g z) 0 with h₂|h₂
    · rw [max_eq_left (min_le_of_left_le h₂),abs_zero]
      exact abs_nonneg _
    · rw [max_eq_right (le_min h₂ zero_le_one),abs_of_nonneg (le_min h₂ zero_le_one),abs_of_nonneg h₂]
      exact min_le_left _ _

/-- The largest of the first linear functions and zero. -/
def stair (c : ℕ → ℝ × ℝ) (A B : Collision → ℝ) : ℕ → Collision → ℝ
  | 0 => fun _ => 0
  | k+1 => fun z => max (stair c A B k z) ((c k).1*A z+(c k).2*B z)

variable {c : ℕ → ℝ × ℝ}

theorem stair_meas (hA : Measurable A) (hB : Measurable B) (k : ℕ) : Measurable (stair c A B k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact ih.max ((hA.const_mul _).add (hB.const_mul _))

theorem stair_mono (z : Collision) : Monotone fun k => stair c A B k z :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

theorem stair_bound (h : LowerSupports J) (hc : ∀ i, c i ∈ belowSet J) (hA : Weight A) (hB : Weight B) (k : ℕ) (z : Collision) :
    0 ≤ stair c A B k z ∧ stair c A B k z ≤ J (A z) (B z) := by
  refine ⟨stair_mono z (Nat.zero_le k),?_⟩
  induction k with
  | zero => exact (h _ _ (hA.nn z) (hB.nn z)).1
  | succ k ih => exact max_le ih (hc k _ _ (hA.nn z) (hB.nn z))

theorem stair_limit (h : LowerSupports J) (hc : ∀ i, c i ∈ belowSet J)
    (hs : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ∀ r < J x y, ∃ i, r < (c i).1*x+(c i).2*y) (hA : Weight A) (hB : Weight B) (z : Collision) :
    Tendsto (fun k => stair c A B k z) atTop (𝓝 (J (A z) (B z))) := by
  refine tendsto_order.mpr ⟨fun r hr => ?_,fun r hr => ?_⟩
  · obtain ⟨i,hi⟩ := hs _ _ (hA.nn z) (hB.nn z) r hr
    filter_upwards [eventually_ge_atTop (i+1)] with k hk
    exact (hi.trans_le (le_max_right _ _)).trans_le (stair_mono z hk)
  · exact Eventually.of_forall fun k => ((stair_bound h hc hA hB k z).2).trans_lt hr

/-- Continuous coefficients that are nearly optimal. -/
theorem smooth_coefficients (h : LowerSupports J) (hc : ∀ i, c i ∈ belowSet J) (hA : Weight A) (hB : Weight B) (k : ℕ) :
    ∀ ε > 0, ∃ p q : Collision → ℝ, Continuous p ∧ Continuous q ∧ (∃ C : ℝ, ∀ z, |p z| ≤ C ∧ |q z| ≤ C) ∧
      (∀ z, ((p z,q z) : ℝ × ℝ) ∈ belowSet J) ∧
      (∫ z, |p z*A z+q z*B z - stair c A B k z| ∂collisionLaw) ≤ ε := by
  induction k with
  | zero =>
    intro ε hε
    exact ⟨fun _ => 0,fun _ => 0,continuous_const,continuous_const,⟨0,fun z => by simp⟩,fun _ => below_zero h,by simp [stair,hε.le]⟩
  | succ k ih =>
    intro ε hε
    obtain ⟨p,q,hp,hq,⟨C,hC⟩,hpq,hi⟩ := ih (ε/2) (by positivity)
    let M := |C| + |(c k).1| + |(c k).2| + 1
    have hM : 0 < M := by positivity
    have hW : Weight fun z => A z + B z := ⟨hA.meas.add hB.meas,fun z => add_nonneg (hA.nn z) (hB.nn z),hA.int.add hB.int⟩
    let u (z : Collision) := p z*A z+q z*B z
    let v (z : Collision) := (c k).1*A z+(c k).2*B z
    have hum : Measurable u := (hp.measurable.mul hA.meas).add (hq.measurable.mul hB.meas)
    have hvm : Measurable v := (hA.meas.const_mul _).add (hB.meas.const_mul _)
    have hS : MeasurableSet {z | v z ≤ u z} := measurableSet_le hvm hum
    obtain ⟨θ,hθ,hθ1,hθi⟩ := soft_indicator hW hS (show 0 < ε/(2*M) by positivity)
    have huv (z) : |u z - v z| ≤ M*(A z+B z) := by
      have a₁ := hA.nn z
      have a₂ := hB.nn z
      have h₁ : |p z - (c k).1| ≤ M := (abs_sub _ _).trans (by
        have := (hC z).1.trans (le_abs_self C)
        have := abs_nonneg (c k).2
        simp only [M]; linarith)
      have h₂ : |q z - (c k).2| ≤ M := (abs_sub _ _).trans (by
        have := (hC z).2.trans (le_abs_self C)
        have := abs_nonneg (c k).1
        simp only [M]; linarith)
      calc |u z - v z| = |(p z-(c k).1)*A z+(q z-(c k).2)*B z| := by congr 1; simp only [u,v]; ring
        _ ≤ |p z-(c k).1| * A z+|q z-(c k).2| * B z := (abs_add_le _ _).trans (by rw [abs_mul,abs_mul,abs_of_nonneg a₁,abs_of_nonneg a₂])
        _ ≤ M*A z+M*B z := add_le_add (mul_le_mul_of_nonneg_right h₁ a₁) (mul_le_mul_of_nonneg_right h₂ a₂)
        _ = _ := by ring
    have hstm := stair_meas (c := c) hA.meas hB.meas k
    have hst := stair_bound h hc hA hB k
    have hCi : Integrable (fun z => |u z - stair c A B k z|) collisionLaw := by
      refine Integrable.abs (Integrable.sub ?_ ?_)
      · exact (hA.int.bdd_mul (c := C) hp.measurable.aestronglyMeasurable (ae_of_all _ fun z => (hC z).1)).add
          (hB.int.bdd_mul (c := C) hq.measurable.aestronglyMeasurable (ae_of_all _ fun z => (hC z).2))
      · refine (below_int h hA hB).mono' hstm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
        rw [Real.norm_of_nonneg (hst z).1]
        exact (hst z).2
    have hθm : Measurable fun z => |θ z - {z | v z ≤ u z}.indicator (fun _ => 1) z| :=
      (hθ.measurable.sub (measurable_const.indicator hS)).abs
    have hind (z) : |θ z - {z | v z ≤ u z}.indicator (fun _ => 1) z| ≤ 1 := by
      obtain ⟨b₁,b₂⟩ := hθ1 z
      by_cases hz : z ∈ {z | v z ≤ u z}
      · rw [indicator_of_mem hz,abs_le]; constructor <;> linarith
      · rw [indicator_of_notMem hz,abs_le]; constructor <;> linarith
    have hDi : Integrable (fun z => M*(|θ z - {z | v z ≤ u z}.indicator (fun _ => 1) z| * (A z+B z))) collisionLaw :=
      (hW.int.bdd_mul (c := 1) hθm.aestronglyMeasurable (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hind z)).const_mul M
    refine ⟨fun z => θ z*p z+(1-θ z)*(c k).1,fun z => θ z*q z+(1-θ z)*(c k).2,by fun_prop,by fun_prop,⟨M,fun z => ?_⟩,
      fun z => below_mix (hpq z) (hc k) (hθ1 z).1 (hθ1 z).2,?_⟩
    · obtain ⟨b₁,b₂⟩ := hθ1 z
      have key {x y D : ℝ} (hx : |x| ≤ D) (hy : |y| ≤ D) : |θ z*x+(1-θ z)*y| ≤ D := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_mul,abs_of_nonneg b₁,abs_of_nonneg (by linarith : 0 ≤ 1-θ z)]
        nlinarith [mul_le_mul_of_nonneg_left hx b₁,mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ 1-θ z)]
      have h₁ := (hC z).1.trans (le_abs_self C)
      have h₂ := (hC z).2.trans (le_abs_self C)
      have h₃ := abs_nonneg (c k).1
      have h₄ := abs_nonneg (c k).2
      exact ⟨key (by simp only [M]; linarith) (by simp only [M]; linarith [abs_nonneg C]),
        key (by simp only [M]; linarith) (by simp only [M]; linarith [abs_nonneg C])⟩
    · have hle (z) : |(θ z*p z+(1-θ z)*(c k).1)*A z+(θ z*q z+(1-θ z)*(c k).2)*B z - stair c A B (k+1) z| ≤
          M*(|θ z - {z | v z ≤ u z}.indicator (fun _ => 1) z| * (A z+B z)) + |u z - stair c A B k z| := by
        have e₁ : (θ z*p z+(1-θ z)*(c k).1)*A z+(θ z*q z+(1-θ z)*(c k).2)*B z = θ z*u z+(1-θ z)*v z := by simp only [u,v]; ring
        have e₂ : max (u z) (v z) = {z | v z ≤ u z}.indicator (fun _ => (1:ℝ)) z*(u z-v z)+v z := by
          by_cases hz : v z ≤ u z
          · rw [indicator_of_mem (show z ∈ {z | v z ≤ u z} from hz),max_eq_left hz]; ring
          · rw [indicator_of_notMem (show z ∉ {z | v z ≤ u z} from hz),max_eq_right (not_le.mp hz).le]; ring
        have e₃ : stair c A B (k+1) z = max (stair c A B k z) (v z) := rfl
        have h₁ : |θ z*u z+(1-θ z)*v z - max (u z) (v z)| ≤ M*(|θ z - {z | v z ≤ u z}.indicator (fun _ => 1) z| * (A z+B z)) := by
          rw [e₂]
          calc _ = |(θ z - {z | v z ≤ u z}.indicator (fun _ => 1) z)*(u z-v z)| := by congr 1; ring
            _ ≤ |θ z - {z | v z ≤ u z}.indicator (fun _ => 1) z| * (M*(A z+B z)) := by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left (huv z) (abs_nonneg _)
            _ = _ := by ring
        have h₂ : |max (u z) (v z) - max (stair c A B k z) (v z)| ≤ |u z - stair c A B k z| := abs_max_sub_max_le_abs _ _ _
        rw [e₁,e₃]
        calc _ = |(θ z*u z+(1-θ z)*v z - max (u z) (v z))+(max (u z) (v z) - max (stair c A B k z) (v z))| := by congr 1; ring
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add h₁ h₂)
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hDi.add hCi) (ae_of_all _ hle)).trans ?_
      simp only [Pi.add_apply]
      rw [integral_add hDi hCi,integral_const_mul]
      have h₁ := mul_le_mul_of_nonneg_left hθi hM.le
      have h₂ : M*(ε/(2*M)) = ε/2 := by field_simp
      rw [h₂] at h₁
      change _ + (∫ z, |p z*A z+q z*B z - stair c A B k z| ∂collisionLaw) ≤ ε
      linarith

/-- The lower semicontinuity theorem of Reshetnyak for a positively homogeneous integrand of two weights. -/
theorem reshetnyak : Reshetnyak := by
  intro J h a b A B ha hb hA hB hca hcb r hr
  obtain ⟨c,hc,hs⟩ := below_seq h
  have hlim : Tendsto (fun k => ∫ z, stair c A B k z ∂collisionLaw) atTop (𝓝 (∫ z, J (A z) (B z) ∂collisionLaw)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun k => (stair_meas hA.meas hB.meas k).aestronglyMeasurable) (below_int h hA hB)
      (fun k => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => stair_limit h hc hs hA hB z)
    obtain ⟨h₁,h₂⟩ := stair_bound h hc hA hB k z
    rw [Real.norm_of_nonneg h₁]
    exact h₂
  obtain ⟨k,hk⟩ := (hlim.eventually (lt_mem_nhds hr)).exists
  obtain ⟨p,q,hp,hq,⟨C,hC⟩,hpq,hi⟩ := smooth_coefficients h hc hA hB k (((∫ z, stair c A B k z ∂collisionLaw) - r)/2) (by linarith)
  have hint {x y : Collision → ℝ} (hx : Weight x) (hy : Weight y) : Integrable (fun z => p z*x z) collisionLaw ∧
      Integrable (fun z => q z*y z) collisionLaw :=
    ⟨hx.int.bdd_mul (c := C) hp.measurable.aestronglyMeasurable (ae_of_all _ fun z => (hC z).1),
      hy.int.bdd_mul (c := C) hq.measurable.aestronglyMeasurable (ae_of_all _ fun z => (hC z).2)⟩
  have hsi : Integrable (stair c A B k) collisionLaw := by
    refine (below_int h hA hB).mono' (stair_meas hA.meas hB.meas k).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    obtain ⟨h₁,h₂⟩ := stair_bound h hc hA hB k z
    rw [Real.norm_of_nonneg h₁]
    exact h₂
  have hbig : r < (∫ z, p z*A z ∂collisionLaw) + ∫ z, q z*B z ∂collisionLaw := by
    obtain ⟨i₁,i₂⟩ := hint hA hB
    have h₁ : (∫ z, (p z*A z+q z*B z - stair c A B k z) ∂collisionLaw) = (∫ z, p z*A z ∂collisionLaw) + (∫ z, q z*B z ∂collisionLaw) - ∫ z, stair c A B k z ∂collisionLaw := by
      have i₃ : Integrable (fun z => p z*A z+q z*B z) collisionLaw := i₁.add i₂
      rw [integral_sub i₃ hsi,integral_add i₁ i₂]
    have h₂ := neg_le_of_abs_le ((abs_integral_le_integral_abs (μ := collisionLaw) (f := fun z => p z*A z+q z*B z - stair c A B k z)).trans hi)
    rw [h₁] at h₂
    linarith
  have ht := (hca p hp ⟨C,fun z => (hC z).1⟩).add (hcb q hq ⟨C,fun z => (hC z).2⟩)
  filter_upwards [ht.eventually (lt_mem_nhds hbig)] with n hn
  obtain ⟨i₁,i₂⟩ := hint (ha n) (hb n)
  refine hn.trans_le ?_
  rw [← integral_add i₁ i₂]
  exact integral_mono (i₁.add i₂) (below_int h (ha n) (hb n)) fun z => hpq z _ _ ((ha n).nn z) ((hb n).nn z)

end Transport

end Kinetic
end
