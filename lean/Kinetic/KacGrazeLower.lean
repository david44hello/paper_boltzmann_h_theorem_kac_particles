module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacLowerB
public import Kinetic.KacGrazeProd
public import Kinetic.KacGrazeLaw
public import Kinetic.KacMixed

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Weak
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic.Kac

/-- Finitely many dual tests give a lower bound of the production in the limit. The tests may depend on
the system, if their means over the directions are bounded and converge in the mean over the pairs. -/
theorem tests_below_mean {u : Vel} {θ : ℝ} (hθ : 0 < θ) {C : ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {Q : ∀ k, Law (n k + 2)} (hs : ∀ k, SymmetricProb (Q k))
    (hr : ∀ k, relativeN (Q k) (maxwellian 1 u θ) ≤ ENNReal.ofReal C)
    {R : ProbabilityMeasure Cloud} (h : Tendsto (fun k => cloudLaw (Q k)) atTop (𝓝 R))
    {B : ℕ → Kernel} (hB : ∀ k, Measurable (Function.uncurry (B k))) {m : ℕ}
    {X Y : ℕ → Fin (m+1) → Collision → ℝ} (hX : ∀ k i, Measurable (X k i)) (hY : ∀ k i, Measurable (Y k i))
    (hXd : ∀ k, ∃ d, ∀ i z, |X k i z| ≤ d ∧ |Y k i z| ≤ d)
    (hle : ∀ᶠ k in atTop, ∀ i z x y, 0 ≤ x → 0 ≤ y →
      ENNReal.ofReal (X k i z * x + Y k i z * y) ≤ diss (rateAt (B k) z) x y)
    {G : Fin (m+1) → Pair → ℝ} (hG : ∀ i, Measurable (G i)) {c : ℝ} (hc : ∀ i p, |G i p| ≤ c)
    {c' : ℝ} (hS : ∀ k i p, |sphereMean (X k i) (Y k i) p| ≤ c')
    (hlim : ∀ ε > 0, ∀ᶠ k in atTop, ∀ i, (∫ q : Pair × State (n k), |sphereMean (X k i) (Y k i) q.1 - G i q.1| *
      Q k (join q.1 q.2) ∂(volume : Measure Pair).prod volume) ≤ ε) :
    ENNReal.ofReal (∫ μ, peak (spread G μ) ∂(R : Measure Cloud)) ≤
      liminf (fun k => 4 * productionN (B k) (Q k)) atTop := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0 0)
  have hsb {G' : Fin (m+1) → Pair → ℝ} (hc' : ∀ i p, |G' i p| ≤ c) (μ) : |peak (spread G' μ)| ≤ c := by
    obtain ⟨i,hi⟩ := peak_mem (spread G' μ)
    rw [hi]; exact pairMean_bdd (hc' i) μ
  have hpm {G' : Fin (m+1) → Pair → ℝ} (hG' : ∀ i, Measurable (G' i)) : Measurable fun μ => peak (spread G' μ) :=
    peak_cont.measurable.comp (measurable_pi_iff.mpr fun i => pairMean_meas (hG' i))
  -- it is enough to prove the bound with a small loss
  suffices hmain : ∀ ε > 0, ENNReal.ofReal ((∫ μ, peak (spread G μ) ∂(R : Measure Cloud)) - ε) ≤
      liminf (fun k => 4 * productionN (B k) (Q k)) atTop by
    have ht : Tendsto (fun j : ℕ => ENNReal.ofReal ((∫ μ, peak (spread G μ) ∂(R : Measure Cloud)) - 1/((j:ℝ)+1))) atTop
        (𝓝 (ENNReal.ofReal ((∫ μ, peak (spread G μ) ∂(R : Measure Cloud)) - 0))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [sub_zero] at ht
    exact le_of_tendsto' ht fun j => hmain _ (by positivity)
  intro ε hε
  let M : ℝ := (m:ℝ)+1
  have hM : 0 < M := by simp only [M]; positivity
  let e := ε/(16*(M*(1+2*c)))
  have he : 0 < e := by positivity
  have heM : M*(e+2*c*e) = ε/16 := by simp only [e]; field_simp
  obtain ⟨η,hη,hsm⟩ := pair_small (u := u) hθ C he
  choose H U hHc hHb hU hUη hGH using fun i => pair_approx u hθ (hG i) (hc i) he hη
  have hδ : 0 < ε/4 := by positivity
  let w (i : Fin (m+1)) (μ : Cloud) := part (ε/4) i (spread H μ)
  have hsc : Continuous (spread H) := continuous_pi fun i => pairMean_cont (hHc i) (hHb i)
  have hwc (i) : Continuous (w i) := (part_cont hδ i).comp hsc
  have hw0 (i μ) : 0 ≤ w i μ := (part_facts hδ _).1 i
  have hw1 (μ) : (∑ i, w i μ) = 1 := (part_facts hδ _).2.1
  have hwb (i μ) : |w i μ| ≤ 1 := by rw [abs_of_nonneg (hw0 i μ)]; exact part_one hδ i _
  -- the limit of the tested means
  let L (i : Fin (m+1)) := ∫ μ, w i μ * pairMean (G i) μ ∂(R : Measure Cloud)
  let a (k : ℕ) (i : Fin (m+1)) := ∫ q : Pair × State (n k), w i (cloud (join (q.1.1,0) q.2)) *
    sphereMean (X k i) (Y k i) q.1 * Q k (join q.1 q.2) ∂(volume : Measure Pair).prod volume
  let a' (k : ℕ) (i : Fin (m+1)) := ∫ q : Pair × State (n k), w i (cloud (join q.1 q.2)) * G i q.1 * Q k (join q.1 q.2)
    ∂(volume : Measure Pair).prod volume
  have hla (i) : Tendsto (fun k => a' k i) atTop (𝓝 (L i)) :=
    pair_limit hθ hn hs hr h (hwc i) ⟨1,hwb i⟩ (hG i) ⟨c,hc i⟩
  have hL : (∫ μ, peak (spread G μ) ∂(R : Measure Cloud)) - ε/2 ≤ ∑ i, L i := by
    have hdiff (i) := pair_mean_close hθ hn hs hr h (hG i) (hc i) (hHc i) (hHb i) he (hU i) (hsm · · · · (U i) (hU i).measurableSet (hUη i)) (hGH i)
    have ig (i) : Integrable (fun μ => w i μ * pairMean (G i) μ) (R : Measure Cloud) :=
      Integrable.of_bound ((hwc i).measurable.mul (pairMean_meas (hG i))).aestronglyMeasurable (1*c) (ae_of_all _ fun μ => by
        rw [norm_mul]; exact mul_le_mul (hwb i μ) (pairMean_bdd (hc i) μ) (abs_nonneg _) zero_le_one)
    have id (i) : Integrable (fun μ => |pairMean (G i) μ - pairMean (H i) μ|) (R : Measure Cloud) :=
      Integrable.of_bound (((pairMean_meas (hG i)).sub (pairMean_meas (hHc i).measurable)).abs.aestronglyMeasurable) (c+c) (ae_of_all _ fun μ => by
        rw [Real.norm_eq_abs,abs_abs]
        have h₁ := abs_le.mp (pairMean_bdd (hc i) μ)
        have h₂ := abs_le.mp (pairMean_bdd (hHb i) μ)
        exact abs_le.mpr ⟨by linarith,by linarith⟩)
    have ip : Integrable (fun μ => peak (spread G μ)) (R : Measure Cloud) :=
      Integrable.of_bound (hpm hG).aestronglyMeasurable c (ae_of_all _ (hsb hc))
    have hpt (μ : Cloud) : peak (spread G μ) - ε/4 - 2 * ∑ i, |pairMean (G i) μ - pairMean (H i) μ| ≤ ∑ i, w i μ * pairMean (G i) μ := by
      have h₁ := (part_facts hδ (spread H μ)).2.2
      have h₂ := peak_near (spread G μ) (spread H μ)
      have h₃ : (∑ i, w i μ * pairMean (H i) μ) - ∑ i, |pairMean (G i) μ - pairMean (H i) μ| ≤ ∑ i, w i μ * pairMean (G i) μ := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have h₄ : w i μ * (pairMean (H i) μ - pairMean (G i) μ) ≤ |pairMean (G i) μ - pairMean (H i) μ| := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul,abs_sub_comm (pairMean (H i) μ)]
          exact mul_le_of_le_one_left (abs_nonneg _) (hwb i μ)
        linarith
      change peak (spread H μ) - ε/4 ≤ ∑ i, w i μ * pairMean (H i) μ at h₁
      change peak (spread G μ) ≤ peak (spread H μ) + ∑ i, |pairMean (G i) μ - pairMean (H i) μ| at h₂
      linarith
    have hint := integral_mono ((ip.sub (integrable_const (ε/4))).sub ((integrable_finsetSum Finset.univ fun i _ => id i).const_mul 2))
      (integrable_finsetSum Finset.univ fun i _ => ig i) hpt
    have e₁ : (∫ μ, (peak (spread G μ) - ε/4 - 2 * ∑ i, |pairMean (G i) μ - pairMean (H i) μ|) ∂(R : Measure Cloud)) =
        (∫ μ, peak (spread G μ) ∂(R : Measure Cloud)) - ε/4 - 2 * ∑ i, ∫ μ, |pairMean (G i) μ - pairMean (H i) μ| ∂(R : Measure Cloud) := by
      have j₁ : Integrable (fun μ => peak (spread G μ) - ε/4) (R : Measure Cloud) := ip.sub (integrable_const _)
      have j₂ : Integrable (fun μ => 2 * ∑ i, |pairMean (G i) μ - pairMean (H i) μ|) (R : Measure Cloud) :=
        (integrable_finsetSum Finset.univ fun i _ => id i).const_mul 2
      rw [integral_sub j₁ j₂,integral_sub ip (integrable_const _),integral_const_mul,integral_finsetSum _ fun i _ => id i]
      simp
    have e₂ : (∑ i, ∫ μ, |pairMean (G i) μ - pairMean (H i) μ| ∂(R : Measure Cloud)) ≤ ε/16 := by
      refine (Finset.sum_le_sum fun i _ => hdiff i).trans (le_of_eq ?_)
      rw [← heM]
      simp only [M,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      ring
    have e₃ : (∫ μ, ∑ i, w i μ * pairMean (G i) μ ∂(R : Measure Cloud)) = ∑ i, L i := integral_finsetSum _ fun i _ => ig i
    have hint' : (∫ μ, (peak (spread G μ) - ε/4 - 2 * ∑ i, |pairMean (G i) μ - pairMean (H i) μ|) ∂(R : Measure Cloud)) ≤
      ∫ μ, ∑ i, w i μ * pairMean (G i) μ ∂(R : Measure Cloud) := hint
    rw [e₁,e₃] at hint'
    linarith
  -- the tests of the systems are close to the limit tests
  have hc0' : 0 ≤ c' := (abs_nonneg _).trans (hS 0 0 0)
  let d := ε/(16*(M*(c'+1)))
  have hd : 0 < d := by positivity
  have hdM : M*(d*(c'+1)) ≤ ε/16 := le_of_eq (by simp only [d]; field_simp)
  obtain ⟨K,hK⟩ := weight_change (fun i => (hHc i).measurable) hHb hδ hd
  have hclose : ∀ᶠ k in atTop, ∀ i, |a k i - a' k i| ≤ d*(c'+1) := by
    filter_upwards [hlim d hd,hn.eventually_ge_atTop K] with k h₁ h₂ i
    have hSb := hS k i
    have iq := before_law_int (hs k)
    have m₁ : Measurable (fun q : Pair × State (n k) => w i (cloud (join (q.1.1,0) q.2)) * sphereMean (X k i) (Y k i) q.1) :=
      ((hwc i).measurable.comp (cloud_meas.comp (join_meas.comp (by fun_prop : Measurable fun q : Pair × State (n k) => ((q.1.1,(0:Vel)),q.2))))).mul
        ((sphereMean_meas (hX k i) (hY k i)).comp measurable_fst)
    have m₂ : Measurable (fun q : Pair × State (n k) => w i (cloud (join q.1 q.2)) * G i q.1) :=
      ((hwc i).measurable.comp (cloud_meas.comp join_meas)).mul ((hG i).comp measurable_fst)
    have m₃ : Measurable (fun q : Pair × State (n k) => |sphereMean (X k i) (Y k i) q.1 - G i q.1|) :=
      (((sphereMean_meas (hX k i) (hY k i)).sub (hG i)).comp measurable_fst).abs
    have i₁ : Integrable (fun q : Pair × State (n k) => w i (cloud (join (q.1.1,0) q.2)) * sphereMean (X k i) (Y k i) q.1 * Q k (join q.1 q.2))
        ((volume : Measure Pair).prod volume) := iq.bdd_mul (c := 1*c') m₁.aestronglyMeasurable (ae_of_all _ fun q => by
          rw [norm_mul]; exact mul_le_mul (hwb i _) (hSb _) (abs_nonneg _) zero_le_one)
    have i₂ : Integrable (fun q : Pair × State (n k) => w i (cloud (join q.1 q.2)) * G i q.1 * Q k (join q.1 q.2))
        ((volume : Measure Pair).prod volume) := iq.bdd_mul (c := 1*c) m₂.aestronglyMeasurable (ae_of_all _ fun q => by
          rw [norm_mul]; exact mul_le_mul (hwb i _) (hc i _) (abs_nonneg _) zero_le_one)
    have i₃ : Integrable (fun q : Pair × State (n k) => |sphereMean (X k i) (Y k i) q.1 - G i q.1| * Q k (join q.1 q.2))
        ((volume : Measure Pair).prod volume) := iq.bdd_mul (c := c'+c) m₃.aestronglyMeasurable (ae_of_all _ fun q => by
          rw [Real.norm_eq_abs,abs_abs]; exact (abs_sub _ _).trans (add_le_add (hSb _) (hc i _)))
    change |(∫ q, _ ∂_) - ∫ q, _ ∂_| ≤ _
    rw [← integral_sub i₁ i₂]
    have hb := norm_integral_le_of_norm_le (μ := (volume : Measure Pair).prod (volume : Measure (State (n k))))
      (f := fun q => w i (cloud (join (q.1.1,0) q.2)) * sphereMean (X k i) (Y k i) q.1 * Q k (join q.1 q.2) -
        w i (cloud (join q.1 q.2)) * G i q.1 * Q k (join q.1 q.2)) ((iq.const_mul (d*c')).add i₃) (ae_of_all _ fun q => by
        have h0 := (hs k).2.1 (join q.1 q.2)
        rw [← sub_mul,norm_mul,Real.norm_of_nonneg h0]
        simp only [Pi.add_apply]
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ h0
        have h₃ := hK (n k) h₂ (q.1.1,0) q.1 q.2 i
        have e : w i (cloud (join (q.1.1,0) q.2)) * sphereMean (X k i) (Y k i) q.1 - w i (cloud (join q.1 q.2)) * G i q.1 =
          (w i (cloud (join (q.1.1,0) q.2)) - w i (cloud (join q.1 q.2))) * sphereMean (X k i) (Y k i) q.1 +
          w i (cloud (join q.1 q.2)) * (sphereMean (X k i) (Y k i) q.1 - G i q.1) := by ring
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,norm_mul]
        have h₄ := mul_le_mul h₃ (hSb q.1) (abs_nonneg _) hd.le
        have h₅ := mul_le_mul_of_nonneg_right (hwb i (cloud (join q.1 q.2))) (abs_nonneg (sphereMean (X k i) (Y k i) q.1 - G i q.1))
        rw [one_mul] at h₅
        exact add_le_add h₄ h₅)
    have hone : (∫ q : Pair × State (n k), Q k (join q.1 q.2) ∂(volume : Measure Pair).prod volume) = 1 := by
      rw [← (hs k).2.2.2.1,← join_preserving.map_eq,integral_map join_meas.aemeasurable (hs k).1.aestronglyMeasurable]
    have e₁ := integral_add (iq.const_mul (d*c')) i₃
    rw [integral_const_mul,hone,mul_one] at e₁
    refine (hb.trans (le_of_eq e₁)).trans ?_
    linarith [h₁ i]
  have hev : ∀ᶠ k in atTop, (∫ μ, peak (spread G μ) ∂(R : Measure Cloud)) - ε ≤ ∑ i, a k i := by
    have hsum : Tendsto (fun k => ∑ i, a' k i) atTop (𝓝 (∑ i, L i)) := tendsto_finsetSum _ fun i _ => hla i
    filter_upwards [hclose,hsum.eventually (lt_mem_nhds (show (∑ i, L i) - ε/4 < ∑ i, L i by linarith))] with k h₁ h₂
    have h₃ : |(∑ i, a k i) - ∑ i, a' k i| ≤ ε/16 := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h₁ i).trans (le_trans (le_of_eq ?_) hdM))
      simp [M]
    have h₄ := (abs_le.mp h₃).1
    linarith
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hev,hle] with k h₁ h₂
  obtain ⟨d',hd'⟩ := hXd k
  exact (ENNReal.ofReal_le_ofReal h₁).trans (planes_below (hs k) (hB k) (hX k) (hY k) (fun i z => (hd' i z).1)
    (fun i z => (hd' i z).2) h₂ (fun i => (hwc i).measurable) hw0 hw1)
/-- Clouds in the limit have a finite energy. -/
theorem limit_warm {g : Density} {C : ℝ} {n : ℕ → ℕ} {Q : ∀ k, Law (n k + 2)} (hs : ∀ k, Sober g C (Q k))
    {R : ProbabilityMeasure Cloud} (h : Tendsto (fun k => cloudLaw (Q k)) atTop (𝓝 R)) :
    ∀ᵐ μ : Cloud ∂(R : Measure Cloud), warmth μ < ⊤ := by
  let U (j : ℕ) : Set Cloud := {μ | ¬ warmth μ ≤ ENNReal.ofReal ((j:ℝ)+1)}
  have hU (j) : IsOpen (U j) := (warm_closed (ENNReal.ofReal ((j:ℝ)+1))).isOpen_compl
  have hle (j k) : (cloudLaw (Q k) : Measure Cloud) (U j) ≤ ENNReal.ofReal C / ENNReal.ofReal ((j:ℝ)+1) := by
    have h₁ := meas_ge_le_lintegral_div (μ := (cloudLaw (Q k) : Measure Cloud)) warmth_meas.aemeasurable
      (ε := ENNReal.ofReal ((j:ℝ)+1)) (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
    refine (measure_mono fun μ hμ => ?_).trans (h₁.trans (ENNReal.div_le_div_right (law_warmth (hs k)) _))
    exact (not_le.mp hμ).le
  have hR (j) : (R : Measure Cloud) (U j) ≤ ENNReal.ofReal C / ENNReal.ofReal ((j:ℝ)+1) :=
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h (hU j)).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall (hle j)).frequently)
  have h0 : (R : Measure Cloud) {μ | ¬ warmth μ < ⊤} = 0 := by
    refine le_antisymm (ge_of_tendsto' (x := atTop) (b := (R : Measure Cloud) {μ | ¬ warmth μ < ⊤})
      (f := fun j : ℕ => ENNReal.ofReal C / ENNReal.ofReal ((j:ℝ)+1)) ?_ fun j => ?_) bot_le
    · have h₁ : Tendsto (fun j : ℕ => ENNReal.ofReal ((j:ℝ)+1)) atTop (𝓝 ⊤) :=
        ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      have h₂ := ENNReal.Tendsto.const_div (a := ENNReal.ofReal C) h₁ (Or.inr ENNReal.ofReal_ne_top)
      rwa [ENNReal.div_top] at h₂
    · refine (measure_mono fun μ hμ => ?_).trans (hR j)
      have : warmth μ = ⊤ := not_lt_top_iff.mp hμ
      change ¬ warmth μ ≤ _
      rw [this,not_le]
      exact ENNReal.ofReal_lt_top
  exact h0

namespace Spin

variable {γ : ℝ} {b : ℝ → ℝ} {Ψ : Fin 3 → Pair → ℝ}

/-- The two parts of a dual test of the Landau production, for the particles. -/
def one (Ψ : Fin 3 → Pair → ℝ) (z : Collision) : ℝ :=
  Graze.spinTest (Graze.scale (-2) Ψ) z.1 (‖z.1.2‖ • z.2.val)
def two (γ : ℝ) (Ψ : Fin 3 → Pair → ℝ) (z : Collision) : ℝ :=
  Graze.spinTest (Graze.scale (-(γ/2)-2) Ψ) z.1 (‖z.1.2‖ • z.2.val) ^ 2
def gX (γ : ℝ) (b : ℝ → ℝ) (Ψ : Fin 3 → Pair → ℝ) (z : Collision) : ℝ :=
  b (impact z) * (-(2 * one Ψ z) - two γ Ψ z / 2)
def gY (γ : ℝ) (b : ℝ → ℝ) (Ψ : Fin 3 → Pair → ℝ) (z : Collision) : ℝ :=
  b (impact z) * (2 * one Ψ z - two γ Ψ z / 2)

theorem one_meas (hΨ : OffTest Ψ) : Measurable (one Ψ) :=
  Graze.spin_joint fun i => ((Graze.scale_test hΨ (-2)).smooth i).continuous
theorem two_meas (γ : ℝ) (hΨ : OffTest Ψ) : Measurable (two γ Ψ) :=
  (Graze.spin_joint fun i => ((Graze.scale_test hΨ (-(γ/2)-2)).smooth i).continuous).pow_const 2

theorem g_meas (γ : ℝ) (hb : Measurable b) (hΨ : OffTest Ψ) : Measurable (gX γ b Ψ) ∧ Measurable (gY γ b Ψ) := by
  have h₁ := (one_meas hΨ).const_mul 2
  have h₂ := (two_meas γ hΨ).div_const 2
  exact ⟨(hb.comp impact_meas).mul (h₁.neg.sub h₂),(hb.comp impact_meas).mul (h₁.sub h₂)⟩

theorem one_reverse (Ψ : Fin 3 → Pair → ℝ) (z : Collision) : one Ψ (reverseCollision z) = -one Ψ z :=
  Graze.spin_reverse _ z
theorem two_reverse (γ : ℝ) (Ψ : Fin 3 → Pair → ℝ) (z : Collision) : two γ Ψ (reverseCollision z) = two γ Ψ z := by
  unfold two
  rw [Graze.spin_reverse]
  ring

theorem gY_reverse (γ : ℝ) (b : ℝ → ℝ) (Ψ : Fin 3 → Pair → ℝ) (z : Collision) :
    gY γ b Ψ (reverseCollision z) = gX γ b Ψ z := by
  rw [gY,gX,one_reverse,two_reverse,reverse_angle]
  ring

theorem family_point (γ : ℝ) (b : ℝ → ℝ) (Ψ : Fin 3 → Pair → ℝ) (p : Pair) (σ : Direction) :
    gX γ b Ψ (p,σ) + gY γ b Ψ (reverseCollision (p,σ)) =
      -(4 * (b (angle p.2 σ) * Graze.spinTest (Graze.scale (-2) Ψ) p (‖p.2‖ • σ.val)) +
        b (angle p.2 σ) * Graze.spinTest (Graze.scale (-(γ/2)-2) Ψ) p (‖p.2‖ • σ.val) ^ 2) := by
  rw [gY_reverse]
  simp only [gX,one,two]
  change b (angle p.2 σ) * _ + b (angle p.2 σ) * _ = _
  ring

/-- The direction mean of a dual test is the sum of the two means of the dual form. -/
theorem family_mean {β : ℕ → ℝ → ℝ} (h : Graze.Grazing β) (γ : ℝ) (hΨ : OffTest Ψ) (k : ℕ) (p : Pair) :
    sphereMean (gX γ (β k) Ψ) (gY γ (β k) Ψ) p = -(4 * Graze.meanA β Ψ k p + Graze.meanB γ β Ψ k p) := by
  have hZ := Graze.scale_test hΨ (-2)
  have hW := Graze.scale_test hΨ (-(γ/2)-2)
  let f₁ (σ : Direction) := Graze.spinTest (Graze.scale (-2) Ψ) p (‖p.2‖ • σ.val)
  let f₂ (σ : Direction) := Graze.spinTest (Graze.scale (-(γ/2)-2) Ψ) p (‖p.2‖ • σ.val)
  have hA : Graze.meanA β Ψ k p = ∫ σ, β k (angle p.2 σ) * f₁ σ ∂sphereLaw := rfl
  have hB : Graze.meanB γ β Ψ k p = ∫ σ, β k (angle p.2 σ) * f₂ σ ^ 2 ∂sphereLaw := rfl
  have he : sphereMean (gX γ (β k) Ψ) (gY γ (β k) Ψ) p =
      ∫ σ, -(4 * (β k (angle p.2 σ) * f₁ σ) + β k (angle p.2 σ) * f₂ σ ^ 2) ∂sphereLaw :=
    integral_congr_ae (ae_of_all _ fun σ => family_point γ (β k) Ψ p σ)
  rw [he,hA,hB,integral_neg]
  congr 1
  by_cases hp : p.2 = 0
  · have h0 (j : Fin 3) : tangent j (0:Vel) = 0 := map_zero (tangentMap j)
    have h₁ (σ) : f₁ σ = 0 := by simp [f₁,Graze.spinTest,hp,h0]
    have h₂ (σ) : f₂ σ = 0 := by simp [f₂,Graze.spinTest,hp,h0]
    simp only [h₁,h₂]
    simp
  · obtain ⟨A,hA0,_,_,hZp,_⟩ := h.spin_bound hZ.smooth hZ.compact
    obtain ⟨E,hE0,_,_,hWp,_⟩ := h.spin_bound hW.smooth hW.compact
    have hl : Measurable fun σ : Direction => ‖p.2‖ • σ.val := by fun_prop
    have m₁ : Measurable f₁ := (Graze.spinTest_meas (fun i => (hZ.smooth i).continuous) p).comp hl
    have m₂ : Measurable f₂ := (Graze.spinTest_meas (fun i => (hW.smooth i).continuous) p).comp hl
    have i₁ : Integrable (fun σ => β k (angle p.2 σ) * f₁ σ) sphereLaw :=
      h.fint hp k m₁ (C := A) fun σ => hZp p _ (norm_direction_scaled _ _)
    have i₂ : Integrable (fun σ => β k (angle p.2 σ) * f₂ σ ^ 2) sphereLaw :=
      h.fint hp k (m₂.pow_const 2) (C := E^2) fun σ => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hWp p _ (norm_direction_scaled _ _)) 2
    rw [integral_add (i₁.const_mul 4) i₂,integral_const_mul]

/-- What is used about the direction means of one dual test along a grazing sequence. -/
theorem family_facts {β : ℕ → ℝ → ℝ} (h : Graze.Grazing β) (hg : γ < 0) (hΨ : OffTest Ψ) :
    ∃ (G : Pair → ℝ) (c : ℝ), 0 ≤ c ∧ Measurable G ∧ (∀ p, |G p| ≤ c) ∧
      (∀ k p, |sphereMean (gX γ (β k) Ψ) (gY γ (β k) Ψ) p| ≤ c) ∧
      (∀ᵐ p : Pair, Tendsto (fun k => sphereMean (gX γ (β k) Ψ) (gY γ (β k) Ψ) p) atTop (𝓝 (G p))) ∧
      ∀ u, Admissible u → 4 * (4 * ell u Ψ - 2 * quad γ u Ψ) ≤ ∫ p : Pair, G p * binaryDensity u p := by
  have hZ := Graze.scale_test hΨ (-2)
  have hW := Graze.scale_test hΨ (-(γ/2)-2)
  obtain ⟨A,hA,hZb,_,_,_⟩ := h.spin_bound hZ.smooth hZ.compact
  obtain ⟨E,hE,_,hWb,_,_⟩ := h.spin_bound hW.smooth hW.compact
  let S (k : ℕ) (p : Pair) := 4 * Graze.meanA β Ψ k p + Graze.meanB γ β Ψ k p
  have hSS (k p) : sphereMean (gX γ (β k) Ψ) (gY γ (β k) Ψ) p = -S k p := family_mean h γ hΨ k p
  let Φ₀ (z : Pair) := 4 * (4 * ‖z.2‖^2 * divX (Graze.scale (-2) Ψ) z) +
    8 * ∑ j, Graze.spinLinear (Graze.scale (-(γ/2)-2) Ψ) z (tangent j z.2) ^ 2
  have hSb (k) (z) : |S k z| ≤ 4*A+E := by
    refine (abs_add_le _ _).trans (add_le_add ?_ (hWb _ z))
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact mul_le_mul_of_nonneg_left (hZb _ z) (by norm_num)
  have hlim (z : Pair) (hz : z.2 ≠ 0) : Tendsto (fun k => S k z) atTop (𝓝 (Φ₀ z)) :=
    ((h.spin_limit hZ.smooth hZ.compact hz).1.const_mul 4).add (h.spin_limit hW.smooth hW.compact hz).2
  have hΦ₀b (z) : |Φ₀ z| ≤ 4*A+E := by
    by_cases hz : z.2 = 0
    · have h0 (j : Fin 3) : tangent j (0:Vel) = 0 := map_zero (tangentMap j)
      have : Φ₀ z = 0 := by simp [Φ₀,hz,h0]
      rw [this,abs_zero]
      positivity
    · exact le_of_tendsto (hlim z hz).abs (Eventually.of_forall fun n => hSb n z)
  have ht (j : Fin 3) : Continuous (fun z : Pair => tangent j z.2) :=
    (tangentMap j).continuous.comp continuous_snd
  have hΦ₀m : Measurable Φ₀ := by
    have h₁ : Continuous fun z : Pair => ‖z.2‖^2 := by fun_prop
    have h₂ (j : Fin 3) : Continuous fun z : Pair =>
        Graze.spinLinear (Graze.scale (-(γ/2)-2) Ψ) z (tangent j z.2) := by
      simp only [Graze.spinLinear_apply]
      exact continuous_finsetSum _ fun i _ => ((hW.smooth i).continuous).mul ((ht i).inner (ht j))
    have : Continuous Φ₀ := (((h₁.const_mul 4).mul (divX_cont hZ)).const_mul 4).add
      ((continuous_finsetSum _ fun j _ => (h₂ j).pow 2).const_mul 8)
    exact this.measurable
  refine ⟨fun z => -Φ₀ z,4*A+E,by positivity,hΦ₀m.neg,fun z => by rw [abs_neg]; exact hΦ₀b z,
    fun k p => by rw [hSS,abs_neg]; exact hSb k p,?_,fun u hu => ?_⟩
  · filter_upwards [pair_norm_pos] with z hz
    simp only [hSS]
    exact (hlim z (norm_pos_iff.mp hz)).neg
  · have hpt : ∀ᵐ z : Pair, Φ₀ z * binaryDensity u z ≤ 16 * (divX Ψ z * binaryDensity u z) +
        8 * ((‖z.2‖ ^ (-γ) * ∑ i, Ψ i z ^ 2) * binaryDensity u z) := by
      filter_upwards [pair_norm_pos] with z hz
      have h₁ : 4 * ‖z.2‖^2 * divX (Graze.scale (-2) Ψ) z = 4 * divX Ψ z := by
        rw [Graze.divX_scale hΨ]
        have : ‖z.2‖^2 * ‖z.2‖ ^ (-2:ℝ) = 1 := by
          rw [← Real.rpow_natCast,← Real.rpow_add hz]
          norm_num
        linear_combination (4 * divX Ψ z) * this
      have h₂ : ∑ j, Graze.spinLinear (Graze.scale (-(γ/2)-2) Ψ) z (tangent j z.2) ^ 2 ≤
          ‖z.2‖ ^ (-γ) * ∑ i, Ψ i z ^ 2 := by
        refine (Graze.spin_square _ z).trans (le_of_eq ?_)
        have h₃ : ‖z.2‖^4 * (‖z.2‖ ^ (-(γ/2)-2))^2 = ‖z.2‖ ^ (-γ) := by
          rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul hz.le,← Real.rpow_add hz]
          congr 1
          push_cast
          ring
        simp only [Graze.scale,mul_pow,← Finset.mul_sum]
        rw [← mul_assoc,h₃]
      have h₄ : Φ₀ z ≤ 16 * divX Ψ z + 8 * (‖z.2‖ ^ (-γ) * ∑ i, Ψ i z ^ 2) := by
        simp only [Φ₀,h₁]
        linarith
      refine (mul_le_mul_of_nonneg_right h₄ (binary_nn hu z)).trans (le_of_eq ?_)
      ring
    have i₁ := divX_int hu hΨ
    have i₂ := quad_int hg hu hΨ
    have hcmp := integral_mono_ae (pair_bounded_int (binary_integrable hu.2.2.1) hΦ₀m hΦ₀b)
      ((i₁.const_mul 16).add (i₂.const_mul 8)) hpt
    have e := integral_add (i₁.const_mul 16) (i₂.const_mul 8)
    rw [integral_const_mul,integral_const_mul] at e
    have hcmp' : (∫ z : Pair, Φ₀ z * binaryDensity u z) ≤ 16 * (∫ z : Pair, divX Ψ z * binaryDensity u z) +
        8 * quad γ u Ψ := hcmp.trans_eq e
    simp only [neg_mul]
    rw [integral_neg,ell]
    linarith

/-- The dual test lies below the production, once the cut-off is large. -/
theorem family_below (hΨ : OffTest Ψ) (γ : ℝ) : ∃ N₀ : ℝ, ∀ (N : ℝ) (β b : ℝ → ℝ), N₀ ≤ N → (∀ θ, 0 ≤ β θ) →
    (∀ θ, β θ ≤ b θ) → ∀ z x y, 0 ≤ x → 0 ≤ y →
      ENNReal.ofReal (gX γ β Ψ z * x + gY γ β Ψ z * y) ≤ diss (rateAt (grazeKernel γ N b) z) x y := by
  choose N₁ hN₁ hs using fun i => speed_bound (hΨ.compact i) (hΨ.off i) γ
  refine ⟨∑ i, N₁ i,fun N β b hN h0 hle z x y hx hy => ?_⟩
  let ψ := Graze.spinTest (Graze.scale (-γ-2) Ψ) z.1 (‖z.1.2‖ • z.2.val)
  have hn : ‖‖z.1.2‖ • z.2.val‖ = ‖z.1.2‖ := norm_direction_scaled _ _
  by_cases hk : z.1.2 = 0
  · have h0' (j : Fin 3) : tangent j (0:Vel) = 0 := map_zero (tangentMap j)
    have hz (Y : Fin 3 → Pair → ℝ) (l : Vel) : Graze.spinTest Y z.1 l = 0 := by simp [Graze.spinTest,hk,h0']
    simp only [gX,gY,one,two,hz]
    simp
  have hz : 0 < ‖z.1.2‖ := norm_pos_iff.mpr hk
  have h₁ : one Ψ z = ‖z.1.2‖ ^ γ * ψ := by
    simp only [one,ψ,Graze.spinTest_scale _ z.1 hn]
    rw [← mul_assoc,← Real.rpow_add hz]
    congr 2
    ring
  have h₂ : two γ Ψ z = ‖z.1.2‖ ^ γ * ψ^2 := by
    simp only [two,ψ,Graze.spinTest_scale _ z.1 hn,mul_pow]
    rw [← mul_assoc,← Real.rpow_mul_natCast hz.le,← Real.rpow_mul_natCast hz.le,← Real.rpow_add hz]
    congr 2
    push_cast
    ring
  have hγ : 0 ≤ ‖z.1.2‖ ^ γ := Real.rpow_nonneg hz.le _
  have he : gX γ β Ψ z * x + gY γ β Ψ z * y = (‖z.1.2‖ ^ γ * β (impact z)) * (2 * ψ * (y-x) - ψ^2/2 * (x+y)) := by
    rw [gX,gY,h₁,h₂]
    ring
  rw [he]
  by_cases hψ : ψ = 0
  · rw [hψ]
    simp
  refine Graze.dual_le ψ (mul_nonneg hγ (h0 _)) ?_ hx hy
  have hsp : ‖z.1.2‖ ^ γ ≤ ∑ i, N₁ i := by
    have hex : ∃ i, Ψ i z.1 ≠ 0 ∨ Ψ i (z.1.1,‖z.1.2‖ • z.2.val) ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hψ
      simp only [ψ,Graze.spinTest,Graze.scale,(hno _).1,(hno _).2]
      simp
    obtain ⟨i,hi⟩ := hex
    have h₃ : ‖z.1.2‖ ^ γ ≤ N₁ i := by
      rcases hi with hi|hi
      · exact hs i _ hi
      · have := hs i _ hi
        rwa [hn] at this
    exact h₃.trans (Finset.single_le_sum (f := N₁) (fun i _ => hN₁ i) (Finset.mem_univ i))
  rw [graze_rate,min_eq_left (hsp.trans hN)]
  exact mul_le_mul_of_nonneg_left (hle _) hγ

theorem g_bdd (γ : ℝ) {β : ℕ → ℝ → ℝ} (h : Graze.Grazing β) (hΨ : OffTest Ψ) {k : ℕ} {A : ℝ} (hA : ∀ θ, β k θ ≤ A) :
    ∃ d, 0 ≤ d ∧ ∀ z, |gX γ (β k) Ψ z| ≤ d ∧ |gY γ (β k) Ψ z| ≤ d := by
  have hZ := Graze.scale_test hΨ (-2)
  have hW := Graze.scale_test hΨ (-(γ/2)-2)
  obtain ⟨B,hB,_,_,hZp,_⟩ := h.spin_bound hZ.smooth hZ.compact
  obtain ⟨E,hE,_,_,hWp,_⟩ := h.spin_bound hW.smooth hW.compact
  have hA0 : 0 ≤ A := (h.nn k 0).trans (hA 0)
  have h₁ (z) : |one Ψ z| ≤ B := hZp z.1 _ (norm_direction_scaled _ _)
  have h₂ (z) : 0 ≤ two γ Ψ z ∧ two γ Ψ z ≤ E^2 := by
    refine ⟨sq_nonneg _,?_⟩
    unfold two
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hWp z.1 _ (norm_direction_scaled _ _)) 2
  refine ⟨A*(2*B+E^2/2),by positivity,fun z => ?_⟩
  obtain ⟨a₁,a₂⟩ := abs_le.mp (h₁ z)
  obtain ⟨a₃,a₄⟩ := h₂ z
  constructor
  · rw [gX,abs_mul,abs_of_nonneg (h.nn k _)]
    exact mul_le_mul (hA _) (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _) hA0
  · rw [gY,abs_mul,abs_of_nonneg (h.nn k _)]
    exact mul_le_mul (hA _) (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _) hA0

end Spin

open Spin

variable {γ θ C : ℝ} {b : ℕ → ℝ → ℝ} {u : Vel} {n : ℕ → ℕ} {N : ℕ → ℝ} {Q : ∀ k, Law (n k + 2)}

private theorem graze_lower_small (hg : γ < 0) (hθ : 0 < θ) (hb : grazes b)
    (hc : ∀ k, ∃ C, ∀ θ, b k θ ≤ C) (h17 : ∀ k, angularMoment (b k) 2 ≤ 17) (hN0 : ∀ k, 0 ≤ N k)
    (hN : Tendsto N atTop atTop) (hn : Tendsto n atTop atTop) (hQ : ∀ k, Sober (maxwellian 1 u θ) C (Q k))
    {R : ProbabilityMeasure Cloud} (h : Tendsto (fun k => cloudLaw (Q k)) atTop (𝓝 R)) :
    (∫⁻ μ, productionL γ (dens μ) ∂(R : Measure Cloud)) ≤
      liminf (fun k => productionN (grazeKernel γ (N k) (b k)) (Q k)) atTop := by
  obtain ⟨η,_,hη,_⟩ := Graze.cut_angles hb h17
  let β (k : ℕ) := (Ioi (η k)).indicator (b k)
  have hβle (k θ) : β k θ ≤ b k θ := indicator_le_self' (fun θ _ => (hb.1 k).2 θ) θ
  have hs (k) := (hQ k).sym
  have hr (k) := (hQ k).level.1
  choose G' d' hd0' hGm' hGb' hSb' hGl' hGe' using fun j => family_facts (γ := γ) hη hg (fields_test j)
  let G : ℕ → Pair → ℝ := fun i => match i with
    | 0 => fun _ => 0
    | (j+1) => G' j
  let X : ℕ → ℕ → Collision → ℝ := fun k i => match i with
    | 0 => fun _ => 0
    | (j+1) => gX γ (β k) (fields j)
  let Y : ℕ → ℕ → Collision → ℝ := fun k i => match i with
    | 0 => fun _ => 0
    | (j+1) => gY γ (β k) (fields j)
  let d : ℕ → ℝ := fun i => match i with
    | 0 => 0
    | (j+1) => d' j
  have hd0 (i) : 0 ≤ d i := by
    cases i with
    | zero => exact le_rfl
    | succ j => exact hd0' j
  have hG (i) : Measurable (G i) := by
    cases i with
    | zero => exact measurable_const
    | succ j => exact hGm' j
  have hGb (i p) : |G i p| ≤ d i := by
    cases i with
    | zero => simp [G,d]
    | succ j => exact hGb' j p
  have hXm (k i) : Measurable (X k i) ∧ Measurable (Y k i) := by
    cases i with
    | zero => exact ⟨measurable_const,measurable_const⟩
    | succ j => exact g_meas γ (hη.meas k) (fields_test j)
  have hXb (k i) : ∃ a, 0 ≤ a ∧ ∀ z, |X k i z| ≤ a ∧ |Y k i z| ≤ a := by
    cases i with
    | zero => exact ⟨0,le_rfl,fun z => by simp [X,Y]⟩
    | succ j =>
      obtain ⟨A,hA⟩ := hc k
      exact g_bdd γ hη (fields_test j) fun θ => (hβle k θ).trans (hA θ)
  have hzero (p) : sphereMean (fun _ => 0) (fun _ => 0) p = 0 := by simp [sphereMean]
  have hSb (k i p) : |sphereMean (X k i) (Y k i) p| ≤ d i := by
    cases i with
    | zero =>
      change |sphereMean (fun _ => 0) (fun _ => 0) p| ≤ 0
      rw [hzero,abs_zero]
    | succ j => exact hSb' j k p
  have hSl (i) : ∀ᵐ p : Pair, Tendsto (fun k => sphereMean (X k i) (Y k i) p) atTop (𝓝 (G i p)) := by
    cases i with
    | zero =>
      refine ae_of_all _ fun p => ?_
      change Tendsto (fun _ : ℕ => sphereMean (fun _ => 0) (fun _ => 0) p) atTop (𝓝 0)
      rw [hzero]
      exact tendsto_const_nhds
    | succ j => exact hGl' j
  have hbelow (i) : ∀ᶠ k in atTop, ∀ z x y, 0 ≤ x → 0 ≤ y →
      ENNReal.ofReal (X k i z * x + Y k i z * y) ≤ diss (rateAt (grazeKernel γ (N k) (b k)) z) x y := by
    cases i with
    | zero => exact Eventually.of_forall fun k z x y _ _ => by simp [X,Y]
    | succ j =>
      obtain ⟨N₀,h₀⟩ := family_below (fields_test j) γ
      filter_upwards [hN.eventually (eventually_ge_atTop N₀)] with k hk
      exact h₀ (N k) (β k) (b k) hk (hη.nn k) (hβle k)
  have hmean (i) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, (∫ q : Pair × State (n k),
      |sphereMean (X k i) (Y k i) q.1 - G i q.1| * Q k (join q.1 q.2) ∂(volume : Measure Pair).prod volume) ≤ ε := by
    have hFm (k) : Measurable fun p => |sphereMean (X k i) (Y k i) p - G i p| :=
      ((sphereMean_meas (hXm k i).1 (hXm k i).2).sub (hG i)).abs
    filter_upwards [sober_vanish u hθ C hFm (fun δ hδ => ⟨d i + d i,add_nonneg (hd0 i) (hd0 i),fun k p => by
        have h₁ := (abs_sub (sphereMean (X k i) (Y k i) p) (G i p)).trans (add_le_add (hSb k i p) (hGb i p))
        have h₂ : 0 ≤ δ * ‖p.2‖^2 := by positivity
        linarith⟩) ((hSl i).mono fun p hp => by
          have := (hp.sub_const (G i p)).abs
          rwa [sub_self,abs_zero] at this) hε] with k hk
    exact heavy_real (hFm k) (fun p => abs_nonneg _) (hs k) hε.le (hk (n k) (Q k) (hQ k))
  let top (M : ℕ) (μ : Cloud) : ℝ := peak (spread (fun i : Fin (M+1) => G i) μ)
  have hsum (M : ℕ) (i : Fin (M+1)) : d i ≤ ∑ i : Fin (M+1), d i :=
    Finset.single_le_sum (f := fun i : Fin (M+1) => d i) (fun i _ => hd0 i) (Finset.mem_univ i)
  have hmain (M : ℕ) : ENNReal.ofReal (∫ μ, top M μ ∂(R : Measure Cloud)) ≤
      liminf (fun k => 4 * productionN (grazeKernel γ (N k) (b k)) (Q k)) atTop := by
    refine tests_below_mean hθ hn hs hr h (B := fun k => grazeKernel γ (N k) (b k))
      (fun k => (graze_mild γ (hN0 k) (hb.1 k).1 (hb.1 k).2 (hc k)).meas) (X := fun k i => X k i) (Y := fun k i => Y k i)
      (fun k i => (hXm k i).1) (fun k i => (hXm k i).2) (fun k => ?_) (eventually_all.mpr fun i => hbelow i)
      (G := fun i => G i) (fun i => hG i) (c := ∑ i : Fin (M+1), d i) (fun i p => (hGb i p).trans (hsum M i))
      (c' := ∑ i : Fin (M+1), d i) (fun k i p => (hSb k i p).trans (hsum M i))
      (fun ε hε => eventually_all.mpr fun i => hmean i hε)
    choose a ha0 ha using fun i : Fin (M+1) => hXb k i
    refine ⟨∑ i, a i,fun i z => ?_⟩
    have hle := Finset.single_le_sum (f := a) (fun i _ => ha0 i) (Finset.mem_univ i)
    exact ⟨(ha i z).1.trans hle,(ha i z).2.trans hle⟩
  have htop0 (M μ) : 0 ≤ top M μ := by
    refine le_trans (le_of_eq ?_) (le_peak _ (0 : Fin (M+1)))
    change 0 = pairMean (fun _ => 0) μ
    simp [pairMean]
  have htopm (M) : Measurable (top M) := peak_cont.measurable.comp (measurable_pi_iff.mpr fun i => pairMean_meas (hG i))
  have htopb (M μ) : |top M μ| ≤ ∑ i : Fin (M+1), d i := by
    obtain ⟨i,hi⟩ := peak_mem (spread (fun i : Fin (M+1) => G i) μ)
    change |peak _| ≤ _
    rw [hi]
    exact (pairMean_bdd (hGb i) μ).trans (hsum M i)
  have hmono (μ) : Monotone fun M => ENNReal.ofReal (top M μ) := by
    intro M M' hM
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨i,hi⟩ := peak_mem (spread (fun i : Fin (M+1) => G i) μ)
    change peak _ ≤ _
    rw [hi]
    exact le_peak (spread (fun i : Fin (M'+1) => G i) μ) (Fin.castLE (by omega) i)
  have hlim : (∫⁻ μ, ⨆ M, ENNReal.ofReal (top M μ) ∂(R : Measure Cloud)) ≤
      liminf (fun k => 4 * productionN (grazeKernel γ (N k) (b k)) (Q k)) atTop := by
    rw [lintegral_iSup (fun M => (htopm M).ennreal_ofReal) (fun M M' hM μ => hmono μ hM)]
    refine iSup_le fun M => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound (htopm M).aestronglyMeasurable _
      (ae_of_all _ (htopb M))) (ae_of_all _ (htop0 M))]
    exact hmain M
  have hpt : ∀ᵐ μ : Cloud ∂(R : Measure Cloud), 4 * productionL γ (dens μ) ≤ ⨆ M, ENNReal.ofReal (top M μ) := by
    filter_upwards [limit_density hθ hn hs hr h,limit_warm hQ h] with μ hμ hw
    have ha := (dens_state hμ.2.1 hw).1
    rw [landau_sup hg ha,ENNReal.mul_iSup]
    refine iSup_le fun j => le_iSup_of_le (j+1) ?_
    have h4 : (4:ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    rw [h4,← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (((hGe' j _ ha).trans (le_of_eq ?_)).trans (le_peak _ (Fin.last (j+1))))
    exact (pairMean_dens hμ.2.1 (hGm' j)).symm
  have h4 : 4 * (∫⁻ μ, productionL γ (dens μ) ∂(R : Measure Cloud)) ≤
      4 * liminf (fun k => productionN (grazeKernel γ (N k) (b k)) (Q k)) atTop := by
    rw [← ENNReal.liminf_const_mul_of_ne_top (by norm_num),← lintegral_const_mul' _ _ (by norm_num)]
    exact (lintegral_mono_ae hpt).trans hlim
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h4

/-- Proposition 10.1(b) in the grazing limit, with the production of the Landau equation. -/
theorem graze_lower (hg : γ < 0) (hθ : 0 < θ) (hb : grazes b)
    (hc : ∀ k, ∃ C, ∀ θ, b k θ ≤ C) (hN0 : ∀ k, 0 ≤ N k)
    (hN : Tendsto N atTop atTop) (hn : Tendsto n atTop atTop) (hQ : ∀ k, Sober (maxwellian 1 u θ) C (Q k))
    {R : ProbabilityMeasure Cloud} (h : Tendsto (fun k => cloudLaw (Q k)) atTop (𝓝 R)) :
    (∫⁻ μ, productionL γ (dens μ) ∂(R : Measure Cloud)) ≤
      liminf (fun k => productionN (grazeKernel γ (N k) (b k)) (Q k)) atTop := by
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.1 (hb.2.1.eventually (ge_mem_nhds (show (16:ℝ≥0∞) < 17 by norm_num)))
  have ht := tendsto_add_atTop_nat m₀
  have := graze_lower_small (n := fun k => n (k+m₀)) (N := fun k => N (k+m₀)) (b := fun k => b (k+m₀))
    (Q := fun k => Q (k+m₀)) hg hθ (Graze.grazes_shift hb m₀) (fun k => hc _)
    (fun k => hm₀ _ (Nat.le_add_left m₀ k)) (fun k => hN0 _) (hN.comp ht) (hn.comp ht) (fun k => hQ _) (h.comp ht)
  refine this.trans (le_of_eq ?_)
  exact Filter.liminf_nat_add (fun k => productionN (grazeKernel γ (N k) (b k)) (Q k)) m₀

end Kinetic.Kac
end
