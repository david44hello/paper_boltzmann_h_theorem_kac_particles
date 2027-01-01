module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFreeMix

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Free
open Weak Rest

variable {M γ : ℝ} {κ : ℕ → ℝ} {b : ℝ → ℝ} {μ : ℕ → Measure Vel} {ν : Measure Vel} {φ : Vel → ℝ}

/-- Convergence of probability measures against all bounded measurable functions. -/
structure Near (μ : ℕ → Measure Vel) (ν : Measure Vel) : Prop where
  prob : ∀ n, IsProbabilityMeasure (μ n)
  lim : IsProbabilityMeasure ν
  weak : ∀ φ : Vel → ℝ, Measurable φ → (∃ C, ∀ v, |φ v| ≤ C) →
    Tendsto (fun n => ∫ v, φ v ∂μ n) atTop (𝓝 (∫ v, φ v ∂ν))
  vanish : ∀ ψ : ℕ → Vel → ℝ, (∀ n, Measurable (ψ n)) → (∃ C, ∀ n v, |ψ n v| ≤ C) →
    (∀ v, Tendsto (fun n => ψ n v) atTop (𝓝 0)) → Tendsto (fun n => ∫ v, ψ n v ∂μ n) atTop (𝓝 0)

theorem near_prod (h : Near μ ν) {β : Type*} [MeasurableSpace β] {l : ℕ → Measure β} {l₀ : Measure β}
    [∀ n, IsProbabilityMeasure (l n)] [IsProbabilityMeasure l₀]
    (hl : ∀ Φ : β → ℝ, Measurable Φ → (∃ C, ∀ x, |Φ x| ≤ C) → Tendsto (fun n => ∫ x, Φ x ∂l n) atTop (𝓝 (∫ x, Φ x ∂l₀)))
    {Φ : Vel × β → ℝ} (hΦ : Measurable Φ) {C : ℝ} (hC : ∀ x, |Φ x| ≤ C) :
    Tendsto (fun n => ∫ x, Φ x ∂(μ n).prod (l n)) atTop (𝓝 (∫ x, Φ x ∂ν.prod l₀)) := by
  haveI := h.prob
  haveI := h.lim
  let A (n : ℕ) (v : Vel) := ∫ x, Φ (v,x) ∂l n
  let A₀ (v : Vel) := ∫ x, Φ (v,x) ∂l₀
  have hA (n) : Measurable (A n) := (hΦ.stronglyMeasurable.integral_prod_right' (ν := l n)).measurable
  have hA₀ : Measurable A₀ := (hΦ.stronglyMeasurable.integral_prod_right' (ν := l₀)).measurable
  have bA (n v) : |A n v| ≤ C := flat_bound fun x => hC _
  have bA₀ (v) : |A₀ v| ≤ C := flat_bound fun x => hC _
  have h₁ := h.vanish (fun n v => A n v - A₀ v) (fun n => (hA n).sub hA₀)
    ⟨C+C,fun n v => (abs_sub _ _).trans (add_le_add (bA n v) (bA₀ v))⟩ (fun v => by
      have := (hl (fun x => Φ (v,x)) (hΦ.comp measurable_prodMk_left) ⟨C,fun x => hC _⟩).sub_const (A₀ v)
      rwa [show (∫ x, Φ (v,x) ∂l₀) - A₀ v = 0 from sub_self _] at this)
  have h₂ := h₁.add (h.weak A₀ hA₀ ⟨C,bA₀⟩)
  rw [zero_add] at h₂
  rw [integral_prod _ (flat_int hΦ hC)]
  refine h₂.congr fun n => ?_
  rw [integral_prod _ (flat_int hΦ hC)]
  have h₃ := integral_sub (μ := μ n) (flat_int (hA n) (bA n)) (flat_int hA₀ bA₀)
  change (∫ v, (A n v - A₀ v) ∂μ n) + (∫ v, A₀ v ∂μ n) = ∫ v, A n v ∂μ n
  rw [h₃,sub_add_cancel]

theorem near_three (h : Near μ ν) {Φ : Vel × Vel × Vel → ℝ} (hΦ : Measurable Φ) {C : ℝ} (hC : ∀ x, |Φ x| ≤ C) :
    Tendsto (fun n => ∫ x, Φ x ∂three (μ n)) atTop (𝓝 (∫ x, Φ x ∂three ν)) := by
  haveI := h.prob
  haveI := h.lim
  unfold three
  refine near_prod h (fun Ψ hΨ ⟨C',hC'⟩ => ?_) hΦ hC
  exact near_prod h h.weak hΨ hC'

/-- The density after two collisions, cut at a level. -/
def mist (j : ℕ) (x : Vel × Vel × Vel) (y : Vel) : ℝ :=
  {y : Vel | ‖y‖ ≤ j}.indicator (fun y => min (spray x y) j) y

theorem mist_meas (j : ℕ) : Measurable (Function.uncurry (mist j)) := by
  have h : MeasurableSet {p : (Vel × Vel × Vel) × Vel | ‖p.2‖ ≤ (j:ℝ)} :=
    measurableSet_le measurable_snd.norm measurable_const
  exact (spray_meas.min measurable_const).indicator h

theorem mist_nn (j : ℕ) (x y) : 0 ≤ mist j x y :=
  indicator_nonneg (fun _ _ => le_min (spray_nn _ _) (Nat.cast_nonneg j)) _

theorem mist_le (j : ℕ) (x y) : mist j x y ≤ spray x y := by
  by_cases h : y ∈ {y : Vel | ‖y‖ ≤ j}
  · rw [mist,indicator_of_mem h]
    exact min_le_left _ _
  · rw [mist,indicator_of_notMem h]
    exact spray_nn _ _

/-- The envelope of the cut densities. -/
def lid (j : ℕ) : Vel → ℝ := {y : Vel | ‖y‖ ≤ j}.indicator (fun _ => (j:ℝ))

theorem mist_lid (j : ℕ) (x y) : mist j x y ≤ lid j y :=
  indicator_le_indicator (min_le_right _ _)

theorem lid_int (j : ℕ) : Integrable (lid j) := by
  have hs : MeasurableSet {y : Vel | ‖y‖ ≤ j} := measurableSet_le measurable_norm measurable_const
  refine (integrable_indicator_iff hs).mpr (integrableOn_const ?_)
  have : {y : Vel | ‖y‖ ≤ j} = Metric.closedBall 0 j := by ext y; simp
  rw [this]
  exact measure_closedBall_lt_top.ne

theorem mist_slice (j : ℕ) (x) : Measurable (mist j x) := (mist_meas j).of_uncurry_left
theorem mist_side (j : ℕ) (y : Vel) : Measurable (fun x => mist j x y) := (mist_meas j).of_uncurry_right

theorem mist_int (j : ℕ) (x) : Integrable (mist j x) :=
  (lid_int j).mono' (mist_slice j x).aestronglyMeasurable (ae_of_all _ fun y => by
    rw [Real.norm_of_nonneg (mist_nn j x y)]
    exact mist_lid j x y)

/-- The mass lost by the cut. -/
def leftover (j : ℕ) (x : Vel × Vel × Vel) : ℝ := max 0 (1 - ∫ y, mist j x y)

theorem leftover_meas (j : ℕ) : Measurable (leftover j) :=
  measurable_const.max (measurable_const.sub (mist_meas j).stronglyMeasurable.integral_prod_right'.measurable)

theorem leftover_abs (j : ℕ) (x) : |leftover j x| ≤ 1 := by
  rw [leftover,abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (by linarith [integral_nonneg (μ := volume) (f := mist j x) (fun y => mist_nn j x y)])

theorem spray_total {x : Vel × Vel × Vel} (hx : x.1 ≠ x.2.2) : Integrable (spray x) ∧ ∫ y, spray x y = 1 := by
  have hm : Measurable (spray x) := spray_meas.comp measurable_prodMk_left
  have h₁ : (∫⁻ y, ENNReal.ofReal (spray x y)) = 1 := by
    have h := measure_univ (μ := landing x)
    rwa [spray_spec hx,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  have hi : Integrable (spray x) := by
    refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (spray_nn x)),h₁]
    exact ENNReal.one_lt_top
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (spray_nn x)) hm.aestronglyMeasurable,h₁,ENNReal.toReal_one]

theorem leftover_eq {x : Vel × Vel × Vel} (hx : x.1 ≠ x.2.2) (j : ℕ) :
    leftover j x = ∫ y, (spray x y - mist j x y) := by
  rw [integral_sub (spray_total hx).1 (mist_int j x),(spray_total hx).2,leftover,max_eq_right]
  have := integral_mono (mist_int j x) (spray_total hx).1 (mist_le j x)
  rw [(spray_total hx).2] at this
  linarith

theorem leftover_vanish {x : Vel × Vel × Vel} (hx : x.1 ≠ x.2.2) :
    Tendsto (fun j => leftover j x) atTop (𝓝 0) := by
  simp only [leftover_eq hx]
  have h := tendsto_integral_of_dominated_convergence (μ := volume) (F := fun j y => spray x y - mist j x y)
    (f := fun _ => 0) (spray x)
    (fun j => ((spray_meas.comp measurable_prodMk_left).sub (mist_slice j x)).aestronglyMeasurable)
    (spray_total hx).1 (fun j => ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (by linarith [mist_le j x y])]
      linarith [mist_nn j x y]) (ae_of_all _ fun y => ?_)
  · simpa using h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (max ⌈‖y‖⌉₊ ⌈spray x y⌉₊)] with j hj
  have h₁ : ‖y‖ ≤ j := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hj))
  have h₂ : spray x y ≤ j := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hj))
  rw [mist,indicator_of_mem (show y ∈ {y : Vel | ‖y‖ ≤ j} from h₁),min_eq_left h₂,sub_self]

/-- Three velocities of a gas with a density are different. -/
theorem three_apart (ν : Measure Vel) [IsProbabilityMeasure ν] (h : ν ≪ volume) : ∀ᵐ x ∂three ν, x.1 ≠ x.2.2 := by
  have hm : MeasurableSet {x : Vel × Vel × Vel | x.1 ≠ x.2.2} :=
    (measurableSet_eq_fun measurable_fst (measurable_snd.comp measurable_snd)).compl
  rw [three,Measure.ae_prod_iff_ae_ae hm]
  refine ae_of_all _ fun v => ?_
  have : ∀ᵐ z ∂ν, v ≠ z := by
    refine h.ae_le ?_
    have : ∀ᵐ z : Vel, z ≠ v := by simp [ae_iff]
    exact this.mono fun _ h => h.symm
  exact Measure.quasiMeasurePreserving_snd.ae this

/-- The mean of the cut densities. -/
def fog (ν : Measure Vel) (j : ℕ) (y : Vel) : ℝ := ∫ x, mist j x y ∂three ν

theorem three_prob (ν : Measure Vel) [IsProbabilityMeasure ν] : IsProbabilityMeasure (three ν) := by
  unfold three
  infer_instance

theorem fog_meas (ν : Measure Vel) [IsProbabilityMeasure ν] (j : ℕ) : Measurable (fog ν j) := by
  haveI := three_prob ν
  exact ((mist_meas j).stronglyMeasurable.integral_prod_left' (μ := three ν)).measurable

theorem fog_abs (ν : Measure Vel) [IsProbabilityMeasure ν] (j : ℕ) (y) : |fog ν j y| ≤ lid j y := by
  haveI := three_prob ν
  refine flat_bound fun x => ?_
  rw [abs_of_nonneg (mist_nn j x y)]
  exact mist_lid j x y

theorem fog_int (ν : Measure Vel) [IsProbabilityMeasure ν] (j : ℕ) : Integrable (fog ν j) :=
  (lid_int j).mono' (fog_meas ν j).aestronglyMeasurable (ae_of_all _ (fog_abs ν j))

theorem fog_near (h : Near μ ν) (j : ℕ) :
    Tendsto (fun n => ∫ y, |fog (μ n) j y - fog ν j y|) atTop (𝓝 0) := by
  haveI := h.prob
  haveI := h.lim
  have hd := tendsto_integral_of_dominated_convergence (μ := volume) (F := fun n y => |fog (μ n) j y - fog ν j y|)
    (f := fun _ => 0) (fun y => lid j y + lid j y)
    (fun n => ((fog_meas (μ n) j).sub (fog_meas ν j)).abs.aestronglyMeasurable)
    ((lid_int j).add (lid_int j)) (fun n => ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact (abs_sub _ _).trans (add_le_add (fog_abs _ j y) (fog_abs _ j y))) (ae_of_all _ fun y => ?_)
  · simpa using hd
  have hl := (near_three h (mist_side j y) (C := j) fun x => by
    rw [abs_of_nonneg (mist_nn j x y)]
    exact (mist_lid j x y).trans (indicator_le_self' (fun _ _ => Nat.cast_nonneg j) _)).sub_const (fog ν j y)
  rw [show (∫ x, mist j x y ∂three ν) - fog ν j y = 0 from sub_self _] at hl
  have hl' := hl.abs
  rw [abs_zero] at hl'
  exact hl'

/-- The averages of a gas are those of the mean of the cut densities, up to two small errors. -/
theorem mix_fog {g : Density} (hg : Admissible g) (hm : mass g = 1) (hφ : Measurable φ) (h1 : ∀ v, |φ v| ≤ 1) (j : ℕ) :
    |(∫ v, φ v ∂gasLaw g) - ∫ y, fog (gasLaw g) j y * φ y| ≤
      2 * (jolt g).toReal + ∫ x, leftover j x ∂three (gasLaw g) := by
  haveI := gas_prob hg hm
  haveI := three_prob (gasLaw g)
  haveI := sphere_prob
  haveI : IsProbabilityMeasure twoLaw := by unfold twoLaw; infer_instance
  have h₁ := mix_twice hg hm hφ h1
  have h₂ : ∫ y, fog (gasLaw g) j y * φ y = ∫ x, (∫ y, mist j x y * φ y) ∂three (gasLaw g) := by
    have hJ : Measurable (fun p : (Vel × Vel × Vel) × Vel => mist j p.1 p.2 * φ p.2) :=
      (mist_meas j).mul (hφ.comp measurable_snd)
    have hi : Integrable (fun p : (Vel × Vel × Vel) × Vel => mist j p.1 p.2 * φ p.2) ((three (gasLaw g)).prod volume) := by
      refine ((lid_int j).comp_snd (three (gasLaw g))).mono' hJ.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [norm_mul,Real.norm_of_nonneg (mist_nn _ _ _)]
      exact (mul_le_of_le_one_right (mist_nn _ _ _) (h1 _)).trans (mist_lid _ _ _)
    rw [integral_integral_swap (f := fun x y => mist j x y * φ y) hi]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [integral_mul_const]
    rfl
  have hT : Measurable (fun x => ∫ s, φ (twice x s) ∂twoLaw) :=
    ((hφ.comp twice_meas).stronglyMeasurable.integral_prod_right' (ν := twoLaw)).measurable
  have hmi : Measurable (fun x => ∫ y, mist j x y * φ y) :=
    (((mist_meas j).mul (hφ.comp measurable_snd)).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hmb (x) : |∫ y, mist j x y * φ y| ≤ ∫ y, lid j y := by
    refine norm_integral_le_of_norm_le (f := fun y => mist j x y * φ y) (lid_int j) (ae_of_all _ fun y => ?_)
    rw [norm_mul,Real.norm_of_nonneg (mist_nn _ _ _)]
    exact (mul_le_of_le_one_right (mist_nn _ _ _) (h1 _)).trans (mist_lid _ _ _)
  have h₃ : |(∫ x, ∫ s, φ (twice x s) ∂twoLaw ∂three (gasLaw g)) - ∫ x, (∫ y, mist j x y * φ y) ∂three (gasLaw g)| ≤
      ∫ x, leftover j x ∂three (gasLaw g) := by
    rw [← integral_sub (flat_int hT fun x => flat_bound fun s => h1 _) (flat_int hmi hmb)]
    refine norm_integral_le_of_norm_le (f := fun x => (∫ s, φ (twice x s) ∂twoLaw) - ∫ y, mist j x y * φ y)
      (flat_int (leftover_meas j) (leftover_abs j)) ?_
    filter_upwards [three_apart (gasLaw g) (gas_ac g)] with x hx
    have hs : ∫ s, φ (twice x s) ∂twoLaw = ∫ y, spray x y * φ y := by
      have h₄ : ∫ y, φ y ∂landing x = ∫ s, φ (twice x s) ∂twoLaw := by
        rw [landing_apply]
        exact integral_map (twice_slice x).aemeasurable hφ.aestronglyMeasurable
      have hsm : Measurable (fun y => ENNReal.ofReal (spray x y)) := spray_meas.of_uncurry_left.ennreal_ofReal
      rw [← h₄,spray_spec hx,integral_withDensity_eq_integral_toReal_smul hsm
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (spray_nn x _),smul_eq_mul]
    have i₁ : Integrable (fun y => spray x y * φ y) :=
      (spray_total hx).1.mul_bdd (c := 1) hφ.aestronglyMeasurable (ae_of_all _ h1)
    have i₂ : Integrable (fun y => mist j x y * φ y) :=
      (mist_int j x).mul_bdd (c := 1) hφ.aestronglyMeasurable (ae_of_all _ h1)
    rw [hs,← integral_sub i₁ i₂,leftover_eq hx]
    refine norm_integral_le_of_norm_le (f := fun y => spray x y * φ y - mist j x y * φ y)
      ((spray_total hx).1.sub (mist_int j x)) (ae_of_all _ fun y => ?_)
    have h₅ : 0 ≤ spray x y - mist j x y := by linarith [mist_le j x y]
    rw [← sub_mul,norm_mul,Real.norm_of_nonneg h₅]
    exact mul_le_of_le_one_right h₅ (h1 _)
  rw [h₂]
  calc _ ≤ _ := abs_sub_le _ (∫ x, ∫ s, φ (twice x s) ∂twoLaw ∂three (gasLaw g)) _
    _ ≤ _ := add_le_add h₁ h₃

theorem leftover_lim (ν : Measure Vel) [IsProbabilityMeasure ν] (h : ν ≪ volume) :
    Tendsto (fun j => ∫ x, leftover j x ∂three ν) atTop (𝓝 0) := by
  haveI := three_prob ν
  have hd := tendsto_integral_of_dominated_convergence (μ := three ν) (F := leftover)
    (f := fun _ => 0) (fun _ => 1) (fun j => (leftover_meas j).aestronglyMeasurable) (integrable_const _)
    (fun j => ae_of_all _ (leftover_abs j)) ((three_apart ν h).mono fun x hx => leftover_vanish hx)
  simpa using hd

/-- A vanishing change of the product gives strong convergence. -/
theorem strong_of_still {g : ℕ → Density} {h : Density} (hg : ∀ n, Admissible (g n)) (hh : Admissible h)
    (hm : ∀ n, mass (g n) = 1) (hm' : mass h = 1) (hn : Near (fun n => gasLaw (g n)) (gasLaw h))
    (hE : Tendsto (fun n => (jolt (g n)).toReal) atTop (𝓝 0)) (hE' : jolt h = 0) :
    Tendsto (fun n => ∫ v, |g n v - h v|) atTop (𝓝 0) := by
  haveI := hn.prob
  haveI := hn.lim
  have key (n j : ℕ) : ∫ v, |g n v - h v| ≤ 2 * (jolt (g n)).toReal + (∫ x, leftover j x ∂three (gasLaw (g n))) +
      (∫ x, leftover j x ∂three (gasLaw h)) + ∫ y, |fog (gasLaw (g n)) j y - fog (gasLaw h) j y| := by
    let φ (v : Vel) : ℝ := if h v ≤ g n v then 1 else -1
    have hφ : Measurable φ := Measurable.ite (measurableSet_le hh.1 (hg n).1) measurable_const measurable_const
    have h1 (v) : |φ v| ≤ 1 := by unfold φ; split_ifs <;> simp
    have a₁ := mix_fog (hg n) (hm n) hφ h1 j
    have a₂ := mix_fog hh hm' hφ h1 j
    rw [hE',ENNReal.toReal_zero,mul_zero,zero_add] at a₂
    have i₁ : Integrable (fun v => φ v * g n v) := (hg n).2.2.1.bdd_mul (c := 1) hφ.aestronglyMeasurable (ae_of_all _ h1)
    have i₂ : Integrable (fun v => φ v * h v) := hh.2.2.1.bdd_mul (c := 1) hφ.aestronglyMeasurable (ae_of_all _ h1)
    have a₃ : ∫ v, |g n v - h v| = (∫ v, φ v ∂gasLaw (g n)) - ∫ v, φ v ∂gasLaw h := by
      rw [gas_int (hg n).1 (hg n).2.1,gas_int hh.1 hh.2.1,← integral_sub i₁ i₂]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only [φ]
      split_ifs with hc
      · rw [abs_of_nonneg (by linarith)]
        ring
      · rw [abs_of_neg (by linarith)]
        ring
    have j₁ : Integrable (fun y => fog (gasLaw (g n)) j y * φ y) :=
      (fog_int _ j).mul_bdd (c := 1) hφ.aestronglyMeasurable (ae_of_all _ h1)
    have j₂ : Integrable (fun y => fog (gasLaw h) j y * φ y) :=
      (fog_int _ j).mul_bdd (c := 1) hφ.aestronglyMeasurable (ae_of_all _ h1)
    have a₄ : |(∫ y, fog (gasLaw (g n)) j y * φ y) - ∫ y, fog (gasLaw h) j y * φ y| ≤
        ∫ y, |fog (gasLaw (g n)) j y - fog (gasLaw h) j y| := by
      rw [← integral_sub j₁ j₂]
      refine norm_integral_le_of_norm_le (f := fun y => fog (gasLaw (g n)) j y * φ y - fog (gasLaw h) j y * φ y)
        ((fog_int _ j).sub (fog_int _ j)).abs (ae_of_all _ fun y => ?_)
      rw [← sub_mul,norm_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (h1 _)
    rw [a₃]
    have b₁ := (abs_le.mp a₁).2
    have b₂ := (abs_le.mp a₂).1
    have b₃ := (abs_le.mp a₄).2
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨j,hj⟩ := ((leftover_lim (gasLaw h) (gas_ac h)).eventually_lt_const (show 0 < ε/8 by positivity)).exists
  have e₁ := (hE.const_mul 2).eventually_lt_const (show 2*0 < ε/8 by linarith)
  have e₂ := (near_three hn (leftover_meas j) (leftover_abs j)).eventually_lt_const hj
  have e₃ := (fog_near hn j).eventually_lt_const (show 0 < ε/8 by positivity)
  filter_upwards [e₁,e₂,e₃] with n h₁ h₂ h₃
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  linarith [key n j]

theorem near_of_weak (hκ : Tendsto κ atTop (𝓝 0)) {g : ℕ → Density} {h : Density} (hg : ∀ n, Tame M κ (g n))
    (hh : Tame M κ h) (hw : WeakL1 g h) (hm : ∀ n, mass (g n) = 1) (hm' : mass h = 1) :
    Near (fun n => gasLaw (g n)) (gasLaw h) where
  prob n := gas_prob (hg n).adm (hm n)
  lim := gas_prob hh.adm hm'
  weak φ hφ hb := by
    simp only [gas_int (hg _).adm.1 (hg _).adm.2.1,gas_int hh.adm.1 hh.adm.2.1]
    exact hw φ hφ hb
  vanish ψ hψ := by
    rintro ⟨C,hC⟩ h0
    simp only [gas_int (hg _).adm.1 (hg _).adm.2.1]
    exact tame_vanish hκ hψ hC (ae_of_all _ h0) hg

/-- Every sequence of tame densities has a weakly convergent part. -/
theorem tame_subseq (hκ : Tendsto κ atTop (𝓝 0)) {g : ℕ → Density} (hg : ∀ n, Tame M κ (g n)) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ h, Tame M κ h ∧ WeakL1 (g ∘ p) h := by
  obtain ⟨p,hp,hl⟩ := curve_tests hκ zero_le_one (u := fun n _ => g n) (fun n _ _ => hg n)
    (fun φ hφ => ⟨0,le_rfl,fun n s _ t _ => by simp⟩)
  obtain ⟨h,hh,hw⟩ := weak_exists hκ (g := g ∘ p) (fun n => hg _) (hl 0 ⟨le_rfl,zero_le_one⟩)
  exact ⟨p,hp,h,hh,hw⟩

/-- States with a vanishing production converge strongly, along a part, to a Maxwellian. No cutoff is needed. -/
theorem settle_compact (hκ : Tendsto κ atTop (𝓝 0)) (hγ : 0 ≤ γ) (hb : Angular b) (ha : 0 < angularMoment b 2)
    {g : ℕ → Density} (hg : ∀ n, Tame M κ (g n)) (hm : ∀ n, mass (g n) = 1)
    (hD : Tendsto (fun n => productionB (power γ b) (g n)) atTop (𝓝 0)) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ h, Tame M κ h ∧ mass h = 1 ∧ IsMaxwellian h ∧
      Tendsto (fun n => ∫ v, |g (p n) v - h v|) atTop (𝓝 0) := by
  obtain ⟨p,hp,h,hh,hw⟩ := tame_subseq hκ hg
  have hm' : mass h = 1 := by
    have := hw (fun _ => 1) measurable_const ⟨1,by simp⟩
    simp only [one_mul,Function.comp] at this
    exact tendsto_nhds_unique this ((tendsto_const_nhds (x := (1:ℝ))).congr fun n => (hm (p n)).symm)
  have hDp := hD.comp hp.tendsto_atTop
  have hsmall {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, productionB (power γ b) (g (p n)) ≤ ENNReal.ofReal δ :=
    (hDp.eventually_lt_const (ENNReal.ofReal_pos.mpr hδ)).mono fun _ h => h.le
  have hD' : productionB (power γ b) h = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (hsmall (NNReal.coe_pos.mpr hε))
    have h₁ : WeakL1 (fun n => (g ∘ p) (n+n₀)) h := fun φ hφ hb => (hw φ hφ hb).comp (tendsto_add_atTop_nat n₀)
    have := productionB_lower hκ (fun n => hg (p (n+n₀))) hh h₁ hb.1 (γ := γ) (C := ENNReal.ofReal ε)
      (fun n => hn₀ _ (Nat.le_add_left _ _))
    simpa using this
  have hE' : jolt h = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    obtain ⟨δ,_,hs⟩ := still hκ (M := M) hγ hb ha (NNReal.coe_pos.mpr hε)
    have := hs h hh (by rw [hD']; exact bot_le)
    simpa using this
  have hE : Tendsto (fun n => (jolt (g (p n))).toReal) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ,hδ,hs⟩ := still hκ (M := M) hγ hb ha (half_pos hε)
    filter_upwards [hsmall hδ] with n hn
    have h₁ := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hs _ (hg _) hn)
    rw [ENNReal.toReal_ofReal (half_pos hε).le] at h₁
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg]
    linarith
  have hnz : ¬ h =ᵐ[volume] 0 := fun h0 => by
    have : mass h = 0 := by
      rw [mass,integral_congr_ae h0]
      simp
    rw [hm'] at this
    exact one_ne_zero this
  exact ⟨p,hp,h,hh,hm',flat_maxwell hh.adm hnz (flat_boltzmann hb ha hh.adm hD'),
    strong_of_still (fun n => (hg (p n)).adm) hh.adm (fun n => hm _) hm'
      (near_of_weak hκ (fun n => hg (p n)) hh hw (fun n => hm _) hm') hE hE'⟩

end Kinetic.Kac.Free
end
