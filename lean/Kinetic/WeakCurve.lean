module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.WeakExists

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Weak

variable {M T : ℝ} {κ : ℕ → ℝ}

/-- One subsequence for countably many bounded real sequences. -/
theorem common_subseq {ι : Type*} [Countable ι] {a : ℕ → ι → ℝ}
    (h : ∀ i, ∃ C, ∀ n, |a n i| ≤ C) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ i, ∃ l, Tendsto (fun n => a (p n) i) atTop (𝓝 l) := by
  choose C hC using h
  have hK : IsCompact (univ.pi fun i => Icc (-C i) (C i)) :=
    isCompact_univ_pi fun i => isCompact_Icc
  obtain ⟨l,_,p,hp,hl⟩ := hK.tendsto_subseq (x := a) fun n i _ => abs_le.mp (hC i n)
  exact ⟨p,hp,fun i => ⟨l i,(tendsto_pi_nhds.mp hl) i⟩⟩

/-- Countably many tests approximate every test, boundedly and pointwise. -/
theorem countable_tests : ∃ χ : ℕ → Density, (∀ j, IsTest (χ j)) ∧ ∀ φ, IsTest φ →
    ∃ q : ℕ → ℕ, (∃ C, ∀ k v, |χ (q k) v| ≤ C) ∧
      ∀ v, Tendsto (fun k => χ (q k) v) atTop (𝓝 (φ v)) := by
  let S (N : ℕ) : Set C(Vel, ℝ) := {f | IsTest f ∧ ∀ v, |f v| ≤ N}
  have h0 (N) : (S N).Nonempty := ⟨0,⟨contDiff_const,HasCompactSupport.zero⟩,fun v => by simp⟩
  have hd (N) : ∃ u : ℕ → S N, DenseRange u := by
    have := (h0 N).to_subtype
    exact TopologicalSpace.exists_dense_seq (S N)
  choose u hu using hd
  refine ⟨fun j => (u j.unpair.1 j.unpair.2 : C(Vel, ℝ)),fun j => (u _ _).2.1,fun φ hφ => ?_⟩
  obtain ⟨C,hC⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  obtain ⟨N,hN⟩ := exists_nat_ge C
  let f : S N := ⟨⟨φ,hφ.1.continuous⟩,hφ,fun v => (hC v).trans hN⟩
  obtain ⟨w,hw,hl⟩ := mem_closure_iff_seq_limit.mp (hu N f)
  choose r hr using hw
  refine ⟨fun k => Nat.pair N (r k),⟨N,fun k v => ?_⟩,fun v => ?_⟩
  · have hk : ((u (Nat.pair N (r k)).unpair.1 (Nat.pair N (r k)).unpair.2 : C(Vel, ℝ)) v) =
        (u N (r k) : C(Vel, ℝ)) v := by rw [Nat.unpair_pair]
    change |((u (Nat.pair N (r k)).unpair.1 (Nat.pair N (r k)).unpair.2 : C(Vel, ℝ)) v)| ≤ N
    rw [hk]
    exact (u N (r k)).2.2 v
  · have hk (k : ℕ) : ((u (Nat.pair N (r k)).unpair.1 (Nat.pair N (r k)).unpair.2 : C(Vel, ℝ)) v) =
        (w k : C(Vel, ℝ)) v := by
      rw [Nat.unpair_pair,← hr k]
    simp only [hk]
    have hc : Tendsto (fun k => ((w k : S N) : C(Vel, ℝ))) atTop (𝓝 (f : C(Vel, ℝ))) :=
      (continuous_subtype_val.tendsto f).comp hl
    exact ((continuous_eval_const (F := C(Vel, ℝ)) v).tendsto _).comp hc

/-- A uniform modulus of continuity in time for all test averages. -/
def TimeModulus (u : ℕ → Path) (T : ℝ) : Prop :=
  ∀ φ, IsTest φ → ∃ C, 0 ≤ C ∧ ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
    |(∫ v, φ v * u n t v) - ∫ v, φ v * u n s v| ≤ C * Real.sqrt |t-s|

theorem test_measurable {φ : Density} (h : IsTest φ) : Measurable φ := h.1.continuous.measurable

theorem test_bound {φ : Density} (h : IsTest φ) : ∃ C, ∀ v, |φ v| ≤ C :=
  h.2.exists_bound_of_continuous h.1.continuous

/-- One subsequence for which all test averages converge at all times. -/
theorem curve_tests (hκ : Tendsto κ atTop (𝓝 0)) (hT : 0 ≤ T) {u : ℕ → Path}
    (hu : ∀ n, ∀ t ∈ Icc 0 T, Tame M κ (u n t)) (ht : TimeModulus u T) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ t ∈ Icc 0 T, ∀ φ, IsTest φ →
      ∃ l, Tendsto (fun n => ∫ v, φ v * u (p n) t v) atTop (𝓝 l) := by
  obtain ⟨χ,hχ,hd⟩ := countable_tests
  let c (r : ℚ) : ℝ := max 0 (min r T)
  have hc (r) : c r ∈ Icc 0 T := ⟨le_max_left _ _,max_le hT (min_le_right _ _)⟩
  obtain ⟨p,hp,hl⟩ := common_subseq (ι := ℕ × ℚ)
    (a := fun n i => ∫ v, χ i.1 v * u n (c i.2) v) (by
      rintro ⟨j,r⟩
      obtain ⟨C,hC⟩ := test_bound (hχ j)
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
      refine ⟨C*M,fun n => ?_⟩
      have hg := hu n _ (hc r)
      refine abs_integral_le_integral_abs.trans ((integral_mono
        (bounded_int hg.adm.2.2.1 (test_measurable (hχ j)) hC).abs
        (hg.adm.2.2.1.const_mul C) fun v => ?_).trans ?_)
      · simp only [abs_mul,abs_of_nonneg (hg.adm.2.1 v)]
        exact mul_le_mul_of_nonneg_right (hC v) (hg.adm.2.1 v)
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hg.mass_le hC0)
  refine ⟨p,hp,fun t ht' φ hφ => ?_⟩
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨q,⟨C,hC⟩,hq⟩ := hd φ hφ
  obtain ⟨C',hC'⟩ := test_bound hφ
  obtain ⟨k,hk⟩ := (tame_uniform hκ M (ψ := fun k v => φ v - χ (q k) v)
    (fun k => (test_measurable hφ).sub (test_measurable (hχ _))) (C := C'+C)
    (fun k v => (abs_sub _ _).trans (add_le_add (hC' v) (hC k v)))
    (ae_of_all _ fun v => by simpa using (hq v).const_sub (φ v)) (by positivity : 0 < ε/8)).exists
  obtain ⟨A,hA,hmod⟩ := ht _ (hχ (q k))
  have hr : ∃ r : ℚ, A * Real.sqrt |t - c r| < ε/8 := by
    have hcont : ContinuousAt (fun x : ℝ => A * Real.sqrt |t - max 0 (min x T)|) t := by fun_prop
    have h0 : A * Real.sqrt |t - max 0 (min t T)| < ε/8 := by
      rw [min_eq_left ht'.2,max_eq_right ht'.1]
      simp only [sub_self,abs_zero,Real.sqrt_zero,mul_zero]
      positivity
    have hev := hcont.eventually (gt_mem_nhds h0)
    obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp hev
    obtain ⟨r,h₁,h₂⟩ := exists_rat_btwn (show t < t+δ by linarith)
    refine ⟨r,hb ?_⟩
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  obtain ⟨r,hr⟩ := hr
  obtain ⟨l,hl⟩ := hl (q k,r)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp hl.cauchySeq (ε/2) (by positivity)
  have hdist (n) : |(∫ v, φ v * u n t v) - ∫ v, χ (q k) v * u n (c r) v| ≤ ε/4 := by
    have h₁ : |(∫ v, φ v * u n t v) - ∫ v, χ (q k) v * u n t v| ≤ ε/8 := by
      have hg := hu n t ht'
      rw [← integral_sub (bounded_int hg.adm.2.2.1 (test_measurable hφ) hC')
        (bounded_int hg.adm.2.2.1 (test_measurable (hχ _)) (hC k))]
      refine le_trans (abs_integral_le_integral_abs.trans (le_of_eq
        (integral_congr_ae (ae_of_all _ fun v => ?_)))) (hk _ hg).le
      simp only [← sub_mul,abs_mul,abs_of_nonneg (hg.adm.2.1 v)]
    have h₂ := hmod n _ (hc r) t ht'
    have h₃ := abs_le.mp h₁
    have h₄ := abs_le.mp h₂
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨N,fun n hn => ?_⟩
  have h₁ := abs_le.mp (hdist (p n))
  have h₂ := abs_le.mp (hdist (p N))
  have h₃ := hN n hn
  rw [Real.dist_eq,abs_lt] at h₃ ⊢
  constructor <;> linarith

private theorem average_meas {g : Density} (hg : Integrable g) (hm : Measurable g) (r : ℝ) :
    Measurable (fun v => ⨍ w in closedBall v r, g w) := by
  have h : Measurable (fun p : Vel × Vel => (closedBall p.1 r).indicator g p.2) := by
    exact (hm.comp measurable_snd).indicator
      (show MeasurableSet {p : Vel × Vel | dist p.2 p.1 ≤ r} from
        measurableSet_le (measurable_snd.dist measurable_fst) measurable_const)
  have he (v : Vel) : (⨍ w in closedBall v r, g w) =
      (volume.real (closedBall (0:Vel) r))⁻¹ * ∫ w, (closedBall v r).indicator g w := by
    rw [setAverage_eq,Measure.addHaar_real_closedBall_center,smul_eq_mul,
      integral_indicator measurableSet_closedBall]
  simp_rw [he]
  exact measurable_const.mul (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- A weakly continuous controlled curve has a jointly measurable representative. -/
theorem joint_representative (hκ : Tendsto κ atTop (𝓝 0)) (hT : 0 ≤ T) {f : Path}
    (hf : ∀ t ∈ Icc 0 T, Tame M κ (f t))
    (hc : ∀ φ, IsTest φ → ContinuousOn (fun t => ∫ v, φ v * f t v) (Icc 0 T)) :
    ∃ g : Path, Measurable (Function.uncurry g) ∧ (∀ t v, 0 ≤ g t v) ∧
      ∀ t ∈ Icc 0 T, f t =ᵐ[volume] g t := by
  let c := fun t : ℝ => max 0 (min t T)
  have hcm (t : ℝ) : c t ∈ Icc 0 T := ⟨le_max_left ..,max_le hT (min_le_right ..)⟩
  have hcc : Continuous c := by unfold c; fun_prop
  let r := fun n : ℕ => 1/((n:ℝ)+1)
  let a (n : ℕ) (t : ℝ) (v : Vel) := ⨍ w in closedBall v (r n), f (c t) w
  have hball (v : Vel) (ρ : ℝ) : Continuous (fun t => ∫ w in closedBall v ρ, f (c t) w) := by
    rw [continuous_iff_seqContinuous]
    intro x t hx
    have hct : Tendsto (fun n => c (x n)) atTop (𝓝[Icc 0 T] (c t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(hcc.tendsto t).comp hx,Eventually.of_forall fun n => hcm _⟩
    have hw : WeakL1 (fun n => f (c (x n))) (f (c t)) :=
      weak_of_tests hκ (fun n => hf _ (hcm _)) (hf _ (hcm t)).adm.2.2.1 fun φ hφ =>
        (hc φ hφ (c t) (hcm t)).tendsto.comp hct
    have hs : MeasurableSet (closedBall v ρ) := measurableSet_closedBall
    have := hw _ (measurable_const.indicator hs) ⟨1,ind_bound (closedBall v ρ)⟩
    have he (g : Density) : (∫ w, (closedBall v ρ).indicator (fun _ => (1:ℝ)) w * g w) =
        ∫ w in closedBall v ρ, g w := by
      rw [← integral_indicator hs]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      by_cases hw' : w ∈ closedBall v ρ <;> simp only [indicator,hw',if_true,if_false,one_mul,zero_mul]
    simp only [he] at this
    exact this
  have hmeas (n : ℕ) : Measurable (Function.uncurry (a n)) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro v
      simp only [a,setAverage_eq,smul_eq_mul]
      exact continuous_const.mul (hball v (r n))
    · exact fun t => average_meas (hf _ (hcm t)).adm.2.2.1 (hf _ (hcm t)).adm.1 _
  refine ⟨fun t v => (liminf (fun n => ENNReal.ofReal (a n t v)) atTop).toReal,
    (Measurable.liminf (fun n => (hmeas n).ennreal_ofReal)).ennreal_toReal,
    fun _ _ => ENNReal.toReal_nonneg,?_⟩
  intro t ht'
  have hct : c t = t := by simp only [c,min_eq_left ht'.2,max_eq_right ht'.1]
  have hr : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => show 0 < 1/((n:ℝ)+1) by positivity⟩
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume
    (hf t ht').adm.2.2.1.locallyIntegrable 1] with v hv
  have he : Tendsto (fun n => a n t v) atTop (𝓝 (f t v)) := by
    simp only [a,hct]
    exact hv (fun _ => v) r hr (Eventually.of_forall fun n =>
      mem_closedBall_self (by unfold r; positivity))
  have hlim : Tendsto (fun n => ENNReal.ofReal (a n t v)) atTop (𝓝 (ENNReal.ofReal (f t v))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp he
  rw [hlim.liminf_eq,ENNReal.toReal_ofReal ((hf t ht').adm.2.1 v)]

theorem Tame.congr {g h : Density} (hg : Tame M κ g) (hm : Measurable h) (h0 : ∀ v, 0 ≤ h v)
    (he : g =ᵐ[volume] h) : Tame M κ h := by
  have e₁ : mass g = mass h := integral_congr_ae he
  have e₂ : energy g = energy h := integral_congr_ae (he.mono fun v hv => by simp only [hv])
  refine ⟨⟨hm,h0,hg.adm.2.2.1.congr he,hg.adm.2.2.2.congr (he.mono fun v hv => by simp only [hv])⟩,
    by rw [← e₁,← e₂]; exact hg.bound,fun K => ?_⟩
  rw [← integral_congr_ae (he.mono fun v hv => show excess K g v = excess K h v by
    simp only [excess,hv])]
  exact hg.high K

/-- Compactness for controlled curves with a common modulus of continuity. -/
theorem curve_compact (hκ : Tendsto κ atTop (𝓝 0)) (hT : 0 ≤ T) {u : ℕ → Path}
    (hu : ∀ n, ∀ t ∈ Icc 0 T, Tame M κ (u n t)) (ht : TimeModulus u T) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ f : Path, Measurable (Function.uncurry f) ∧
      ∀ t ∈ Icc 0 T, Tame M κ (f t) ∧ WeakL1 (fun n => u (p n) t) (f t) := by
  obtain ⟨p,hp,hl⟩ := curve_tests hκ hT hu ht
  have hex (t : ℝ) : ∃ h, t ∈ Icc 0 T → Tame M κ h ∧ WeakL1 (fun n => u (p n) t) h := by
    by_cases h : t ∈ Icc 0 T
    · obtain ⟨g,hg⟩ := weak_exists hκ (fun n => hu (p n) t h) (hl t h)
      exact ⟨g,fun _ => hg⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose f₀ hf₀ using hex
  have hc : ∀ φ, IsTest φ → ContinuousOn (fun t => ∫ v, φ v * f₀ t v) (Icc 0 T) := by
    intro φ hφ
    obtain ⟨A,hA,hmod⟩ := ht φ hφ
    have hle : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        |(∫ v, φ v * f₀ t v) - ∫ v, φ v * f₀ s v| ≤ A * Real.sqrt |t-s| := by
      intro s hs t ht'
      have h₁ := (hf₀ t ht').2 φ (test_measurable hφ) (test_bound hφ)
      have h₂ := (hf₀ s hs).2 φ (test_measurable hφ) (test_bound hφ)
      exact le_of_tendsto' (h₁.sub h₂).abs fun n => hmod (p n) s hs t ht'
    intro s hs
    rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
    have hz : Tendsto (fun t => A * Real.sqrt |t-s|) (𝓝[Icc 0 T] s) (𝓝 0) := by
      have : Continuous (fun t => A * Real.sqrt |t-s|) := by fun_prop
      have h := this.tendsto s
      simp only [sub_self,abs_zero,Real.sqrt_zero,mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz
    filter_upwards [self_mem_nhdsWithin] with t ht'
    rw [Real.dist_eq]
    exact hle s hs t ht'
  obtain ⟨f,hm,h0,he⟩ := joint_representative hκ hT (fun t h => (hf₀ t h).1) hc
  refine ⟨p,hp,f,hm,fun t h => ⟨(hf₀ t h).1.congr (hm.comp measurable_prodMk_left) (h0 t) (he t h),
    (hf₀ t h).2.congr (he t h)⟩⟩

end Weak

end Kinetic
end
