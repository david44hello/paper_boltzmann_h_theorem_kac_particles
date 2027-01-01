module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacPlanes

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac

/-- The same state with the first two particles at their center. A collision does not change it. -/
def calm {n : ℕ} (q : Collision × State n) : Cloud := cloud (join (q.1.1.1,0) q.2)

theorem calm_meas {n : ℕ} : Measurable (calm (n := n)) :=
  cloud_meas.comp (join_meas.comp (show Measurable (fun q : Collision × State n => ((q.1.1.1,(0:Vel)),q.2)) by fun_prop))

/-- The mean over the directions of the two parts of a dual test. -/
def sphereMean (X Y : Collision → ℝ) (p : Pair) : ℝ := ∫ σ, (X (p,σ) + Y (reverseCollision (p,σ))) ∂sphereLaw

theorem sphereMean_meas {X Y : Collision → ℝ} (hX : Measurable X) (hY : Measurable Y) : Measurable (sphereMean X Y) := by
  have := Weak.sphere_prob
  have h : Measurable (fun z : Collision => X z + Y (reverseCollision z)) := hX.add (hY.comp reverseCollision_measurable)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := sphereLaw)).measurable

theorem diss_swap (b x y : ℝ) : diss b x y = diss b y x := by
  unfold diss
  by_cases h : b = 0 ∨ x = y
  · rw [if_pos h,if_pos (h.imp_right Eq.symm)]
  · have h' : ¬ (b = 0 ∨ y = x) := fun h' => h (h'.imp_right Eq.symm)
    by_cases h₂ : x = 0 ∨ y = 0
    · rw [if_neg h,if_neg h',if_pos h₂,if_pos (show y = 0 ∨ x = 0 from h₂.symm)]
    · have h₃ : ¬ (y = 0 ∨ x = 0) := fun h' => h₂ h'.symm
      rw [if_neg h,if_neg h',if_neg h₂,if_neg h₃]
      congr 1
      have : Real.log (y/x) = -Real.log (x/y) := by rw [← Real.log_inv,inv_div]
      rw [this]; ring

theorem ofReal_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have h₁ : (∫ x, f x ∂μ) ≤ ∫ x, max (f x) 0 ∂μ := integral_mono hf hf.pos_part fun x => le_max_left _ _
  refine (ENNReal.ofReal_le_ofReal h₁).trans (le_of_eq ?_)
  rw [ofReal_integral_eq_lintegral_ofReal hf.pos_part (ae_of_all _ fun x => le_max_right _ _)]
  exact lintegral_congr fun x => by rw [ENNReal.ofReal_max,ENNReal.ofReal_zero]; exact max_eq_left bot_le

theorem reverse_twice {z : Collision} (h : z.1.2 ≠ 0) : reverseCollision (reverseCollision z) = z := by
  have hk : 0 < ‖z.1.2‖ := norm_pos_iff.mpr h
  unfold reverseCollision
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · simp only [norm_direction_scaled,restore_direction]
  · exact scaled_unitDir hk z.2

theorem reverse_twice_ae {n : ℕ} : ∀ᵐ q ∂fullLaw n, reverseCollision (reverseCollision q.1) = q.1 := by
  have := collision_sigma_finite
  have := Weak.sphere_prob
  have h₁ : ∀ᵐ p : Pair, p.2 ≠ 0 := by
    refine Measure.quasiMeasurePreserving_snd.ae (p := fun k : Vel => k ≠ 0) ?_
    exact Measure.ae_ne volume (0 : Vel)
  have h₂ : ∀ᵐ z ∂collisionLaw, z.1.2 ≠ 0 := Measure.quasiMeasurePreserving_fst.ae h₁
  exact (Measure.quasiMeasurePreserving_fst (μ := collisionLaw) (ν := (volume : Measure (State n)))).ae
    (h₂.mono fun z hz => reverse_twice hz)

section one
variable {n m : ℕ} {Q : Law (n+2)} (hQ : SymmetricProb Q)
include hQ

theorem before_law_int : Integrable (fun q : Pair × State n => Q (join q.1 q.2)) ((volume : Measure Pair).prod volume) :=
  join_preserving.integrable_comp_of_integrable hQ.2.2.1

theorem full_before {F : Collision × State n → ℝ} (hF : Measurable F) {c : ℝ} (hc : ∀ q, |F q| ≤ c) :
    Integrable (fun q => F q * before Q q) (fullLaw n) ∧
    (∫ q, F q * before Q q ∂fullLaw n) =
      ∫ q : Pair × State n, (∫ σ, F ((q.1,σ),q.2) ∂sphereLaw) * Q (join q.1 q.2) ∂(volume : Measure Pair).prod volume := by
  have := Weak.sphere_prob
  let e : (Pair × State n) × Direction ≃ᵐ Collision × State n :=
    { toFun := fun x => ((x.1.1,x.2),x.1.2), invFun := fun q => ((q.1.1,q.2),q.1.2)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      measurable_toFun := (by fun_prop : Measurable fun x : (Pair × State n) × Direction => ((x.1.1,x.2),x.1.2))
      measurable_invFun := (by fun_prop : Measurable fun q : Collision × State n => ((q.1.1,q.2),q.1.2)) }
  have he : MeasurePreserving e (((volume : Measure Pair).prod (volume : Measure (State n))).prod sphereLaw) (fullLaw n) := by
    have h₁ : MeasurePreserving (MeasurableEquiv.prodAssoc : (Pair × State n) × Direction ≃ᵐ _)
        (((volume : Measure Pair).prod (volume : Measure (State n))).prod sphereLaw)
        ((volume : Measure Pair).prod ((volume : Measure (State n)).prod sphereLaw)) := measurePreserving_prodAssoc _ _ _
    haveI hσ0 : SFinite sphereLaw := inferInstance
    haveI hs' : SFinite ((volume : Measure (State n)).prod sphereLaw) := Measure.prod.instSFinite
    haveI hs2 : SFinite (sphereLaw.prod (volume : Measure (State n))) := Measure.prod.instSFinite
    have h₂ : MeasurePreserving (fun x : Pair × (State n × Direction) => (x.1,x.2.swap))
        ((volume : Measure Pair).prod ((volume : Measure (State n)).prod sphereLaw))
        ((volume : Measure Pair).prod (sphereLaw.prod (volume : Measure (State n)))) :=
      (MeasurePreserving.id _).prod Measure.measurePreserving_swap
    haveI hσ : SigmaFinite sphereLaw := inferInstance
    haveI hs : SFinite ((volume : Measure Pair).prod sphereLaw) := inferInstance
    have h₃ : MeasurePreserving (MeasurableEquiv.prodAssoc : (Pair × Direction) × State n ≃ᵐ _).symm
        ((volume : Measure Pair).prod (sphereLaw.prod (volume : Measure (State n)))) (fullLaw n) :=
      (measurePreserving_prodAssoc (volume : Measure Pair) sphereLaw (volume : Measure (State n))).symm
    exact h₃.comp (h₂.comp h₁)
  have hbase : Integrable (fun x : (Pair × State n) × Direction => Q (join x.1.1 x.1.2))
      (((volume : Measure Pair).prod (volume : Measure (State n))).prod sphereLaw) :=
    (before_law_int hQ).comp_fst sphereLaw
  have hi : Integrable (fun x : (Pair × State n) × Direction => F (e x) * Q (join x.1.1 x.1.2))
      (((volume : Measure Pair).prod (volume : Measure (State n))).prod sphereLaw) :=
    hbase.bdd_mul (c := c) (hF.comp e.measurable).aestronglyMeasurable (ae_of_all _ fun x => hc _)
  constructor
  · rw [← he.map_eq]
    exact (integrable_map_equiv e _).mpr hi
  · rw [← he.map_eq,integral_map_equiv]
    refine (integral_prod _ hi).trans (integral_congr_ae (ae_of_all _ fun q => ?_))
    change (∫ σ, F ((q.1,σ),q.2) * Q (join q.1 q.2) ∂sphereLaw) = _
    exact integral_mul_const _ _

theorem full_after {F : Collision × State n → ℝ} (hF : Measurable F) {c : ℝ} (hc : ∀ q, |F q| ≤ c) :
    Integrable (fun q => F q * after Q q) (fullLaw n) ∧
    (∫ q, F q * after Q q ∂fullLaw n) = ∫ q, F (reverseCollision q.1,q.2) * before Q q ∂fullLaw n := by
  have hT := exchange_preserving (n := n)
  have hG : Measurable (fun q : Collision × State n => F (reverseCollision q.1,q.2)) := hF.comp hT.measurable
  have hb := (full_before hQ hG (fun q => hc _)).1
  have hae : (fun q => F q * after Q q) =ᵐ[fullLaw n]
      fun q => (fun q => F (reverseCollision q.1,q.2) * before Q q) (reverseCollision q.1,q.2) := by
    filter_upwards [reverse_twice_ae (n := n)] with q hq
    change F q * after Q q = F (reverseCollision (reverseCollision q.1),q.2) * before Q (reverseCollision q.1,q.2)
    rw [hq,before_reverse]
  have hi := hT.integrable_comp_of_integrable hb
  refine ⟨hi.congr hae.symm,(integral_congr_ae hae).trans ?_⟩
  have hm : AEStronglyMeasurable (fun q => F (reverseCollision q.1,q.2) * before Q q) (Measure.map (fun q : Collision × State n => (reverseCollision q.1,q.2)) (fullLaw n)) := by
    rw [hT.map_eq]; exact hb.aestronglyMeasurable
  rw [← integral_map hT.measurable.aemeasurable hm,hT.map_eq]

/-- Weighted planes below the production of the particles. -/
theorem planes_below {B : Kernel} (hB : Measurable (Function.uncurry B)) {X Y : Fin (m+1) → Collision → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) {d : ℝ} (hXd : ∀ i z, |X i z| ≤ d) (hYd : ∀ i z, |Y i z| ≤ d)
    (hle : ∀ i z x y, 0 ≤ x → 0 ≤ y → ENNReal.ofReal (X i z * x + Y i z * y) ≤ diss (rateAt B z) x y)
    {w : Fin (m+1) → Cloud → ℝ} (hw : ∀ i, Measurable (w i)) (hw0 : ∀ i μ, 0 ≤ w i μ) (hw1 : ∀ μ, (∑ i, w i μ) = 1) :
    ENNReal.ofReal (∑ i, ∫ q : Pair × State n, w i (cloud (join (q.1.1,0) q.2)) * sphereMean (X i) (Y i) q.1 * Q (join q.1 q.2)
      ∂(volume : Measure Pair).prod volume) ≤ 4 * productionN B Q := by
  have := Weak.sphere_prob
  have hwb (i μ) : w i μ ≤ 1 := by
    rw [← hw1 μ]; exact Finset.single_le_sum (fun j _ => hw0 j μ) (Finset.mem_univ i)
  have hd : 0 ≤ d := (abs_nonneg _).trans (hXd 0 ((0,0),unitDir 0))
  have bd {Z : Fin (m+1) → Collision → ℝ} (hZ : ∀ i z, |Z i z| ≤ d) (i) (q : Collision × State n) : |w i (calm q) * Z i q.1| ≤ d := by
    rw [abs_mul,abs_of_nonneg (hw0 i _)]
    calc _ ≤ 1*d := mul_le_mul (hwb i _) (hZ i _) (abs_nonneg _) zero_le_one
      _ = d := one_mul d
  have ms {Z : Fin (m+1) → Collision → ℝ} (hZ : ∀ i, Measurable (Z i)) (i) :
      Measurable (fun q : Collision × State n => w i (calm q) * Z i q.1) := ((hw i).comp calm_meas).mul ((hZ i).comp measurable_fst)
  have a₁ (i) := full_before hQ (ms hX i) (bd hXd i)
  have a₂ (i) := full_after hQ (ms hY i) (bd hYd i)
  have hrev (i) : Measurable (fun q : Collision × State n => w i (calm q) * Y i (reverseCollision q.1)) :=
    ((hw i).comp calm_meas).mul (((hY i).comp reverseCollision_measurable).comp measurable_fst)
  have a₃ (i) := full_before hQ (hrev i) (c := d) (fun q => by
    rw [abs_mul,abs_of_nonneg (hw0 i _)]
    calc _ ≤ 1*d := mul_le_mul (hwb i _) (hYd i _) (abs_nonneg _) zero_le_one
      _ = d := one_mul d)
  have hterm (i) : (∫ q : Pair × State n, w i (cloud (join (q.1.1,0) q.2)) * sphereMean (X i) (Y i) q.1 * Q (join q.1 q.2)
      ∂(volume : Measure Pair).prod volume) = ∫ q, (w i (calm q) * X i q.1 * before Q q + w i (calm q) * Y i q.1 * after Q q) ∂fullLaw n := by
    rw [integral_add (a₁ i).1 (a₂ i).1,(a₂ i).2]
    have e : (∫ q, w i (calm (reverseCollision q.1,q.2)) * Y i (reverseCollision q.1) * before Q q ∂fullLaw n) =
        ∫ q, w i (calm q) * Y i (reverseCollision q.1) * before Q q ∂fullLaw n := rfl
    refine Eq.trans ?_ (congrArg₂ (· + ·) (a₁ i).2 (e.trans (a₃ i).2)).symm
    have i₁ : Integrable (fun q : Pair × State n => (∫ σ, w i (calm ((q.1,σ),q.2)) * X i (q.1,σ) ∂sphereLaw) * Q (join q.1 q.2))
        ((volume : Measure Pair).prod volume) := by
      refine (before_law_int hQ).bdd_mul (c := d) ?_ (ae_of_all _ fun q => ?_)
      · exact ((ms hX i).comp (show Measurable (fun x : (Pair × State n) × Direction => ((x.1.1,x.2),x.1.2)) by fun_prop)).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      · refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun σ => bd hXd i ((q.1,σ),q.2))).trans (by simp)
    have i₂ : Integrable (fun q : Pair × State n => (∫ σ, w i (calm ((q.1,σ),q.2)) * Y i (reverseCollision (q.1,σ)) ∂sphereLaw) * Q (join q.1 q.2))
        ((volume : Measure Pair).prod volume) := by
      refine (before_law_int hQ).bdd_mul (c := d) ?_ (ae_of_all _ fun q => ?_)
      · exact ((hrev i).comp (show Measurable (fun x : (Pair × State n) × Direction => ((x.1.1,x.2),x.1.2)) by fun_prop)).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      · refine (norm_integral_le_of_norm_le_const (C := d) (ae_of_all _ fun σ => ?_)).trans (by simp)
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw0 i _)]
        calc _ ≤ 1*d := mul_le_mul (hwb i _) (hYd i _) (abs_nonneg _) zero_le_one
          _ = d := one_mul d
    rw [← integral_add i₁ i₂]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    have j₁ : Integrable (fun σ => X i (q.1,σ)) sphereLaw :=
      Integrable.of_bound ((hX i).comp measurable_prodMk_left).aestronglyMeasurable d (ae_of_all _ fun σ => hXd i _)
    have j₂ : Integrable (fun σ => Y i (reverseCollision (q.1,σ))) sphereLaw :=
      Integrable.of_bound (((hY i).comp reverseCollision_measurable).comp measurable_prodMk_left).aestronglyMeasurable d (ae_of_all _ fun σ => hYd i _)
    change w i (cloud (join (q.1.1,0) q.2)) * sphereMean (X i) (Y i) q.1 * Q (join q.1 q.2) =
      (∫ σ, w i (cloud (join (q.1.1,0) q.2)) * X i (q.1,σ) ∂sphereLaw) * Q (join q.1 q.2) +
      (∫ σ, w i (cloud (join (q.1.1,0) q.2)) * Y i (reverseCollision (q.1,σ)) ∂sphereLaw) * Q (join q.1 q.2)
    rw [integral_const_mul,integral_const_mul,sphereMean,integral_add j₁ j₂]
    ring
  have hi (i) : Integrable (fun q => w i (calm q) * X i q.1 * before Q q + w i (calm q) * Y i q.1 * after Q q) (fullLaw n) :=
    (a₁ i).1.add (a₂ i).1
  rw [Finset.sum_congr rfl fun i _ => hterm i,← integral_finsetSum _ fun i _ => hi i]
  have h4 : 4 * productionN B Q = ∫⁻ q, diss (rateAt B q.1) (before Q q) (after Q q) ∂fullLaw n := by
    rw [production_join hB hQ.1,ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    exact lintegral_congr fun q => diss_swap _ _ _
  rw [h4]
  refine (ofReal_integral_le (integrable_finsetSum _ fun i _ => hi i)).trans (lintegral_mono fun q => ?_)
  have hb0 : 0 ≤ before Q q := hQ.2.1 _
  have ha0 : 0 ≤ after Q q := hQ.2.1 _
  -- a convex combination of the planes
  let v (i : Fin (m+1)) : ℝ := X i q.1 * before Q q + Y i q.1 * after Q q
  have hv : (∑ i, (w i (calm q) * X i q.1 * before Q q + w i (calm q) * Y i q.1 * after Q q)) ≤ peak v := by
    calc _ = ∑ i, w i (calm q) * v i := Finset.sum_congr rfl fun i _ => by simp only [v]; ring
      _ ≤ ∑ i, w i (calm q) * peak v := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_peak v i) (hw0 i _)
      _ = peak v := by rw [← Finset.sum_mul,hw1,one_mul]
  obtain ⟨i,hi'⟩ := peak_mem v
  exact (ENNReal.ofReal_le_ofReal (hv.trans hi'.le)).trans (hle i q.1 _ _ hb0 ha0)

end one

/-- The pair means of two close functions are close in the mean for the limit law. -/
theorem pair_mean_close {u : Vel} {θ : ℝ} (hθ : 0 < θ) {C : ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {Q : ∀ k, Law (n k + 2)} (hs : ∀ k, SymmetricProb (Q k))
    (hr : ∀ k, relativeN (Q k) (maxwellian 1 u θ) ≤ ENNReal.ofReal C)
    {R : ProbabilityMeasure Cloud} (h : Tendsto (fun k => cloudLaw (Q k)) atTop (𝓝 R))
    {G H : Pair → ℝ} (hG : Measurable G) {c : ℝ} (hc : ∀ p, |G p| ≤ c) (hHc : Continuous H) (hHb : ∀ p, |H p| ≤ c)
    {e : ℝ} (he : 0 < e) {U : Set Pair} (hU : IsOpen U)
    (hsm : ∀ (n : ℕ) (Q : Law (n+2)), SymmetricProb Q → relativeN Q (maxwellian 1 u θ) ≤ ENNReal.ofReal C →
      (∫⁻ q : Pair × State n in U ×ˢ univ, ENNReal.ofReal (Q (join q.1 q.2)) ∂(volume : Measure Pair).prod volume) ≤ ENNReal.ofReal e)
    (hGH : ∀ p, |G p - H p| ≤ e + 2*c * U.indicator (fun _ => 1) p) :
    (∫ μ, |pairMean G μ - pairMean H μ| ∂(R : Measure Cloud)) ≤ e + 2*c*e := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  let I : Pair → ℝ := U.indicator fun _ => 1
  have hIm : Measurable I := measurable_const.indicator hU.measurableSet
  have hI1 (p) : |I p| ≤ 1 := by
    by_cases hp : p ∈ U
    · rw [show I p = 1 from indicator_of_mem hp _,abs_one]
    · rw [show I p = 0 from indicator_of_notMem hp _,abs_zero]; exact zero_le_one
  have iI : Integrable (pairMean I) (R : Measure Cloud) :=
    Integrable.of_bound (pairMean_meas hIm).aestronglyMeasurable 1 (ae_of_all _ (pairMean_bdd hI1))
  have hR : (∫ μ, pairMean I μ ∂(R : Measure Cloud)) ≤ e := by
    have h₁ := limit_small hθ hn hs h hU he.le fun k => hsm _ (Q k) (hs k) (hr k)
    rw [← ofReal_integral_eq_lintegral_ofReal iI (ae_of_all _ fun μ => integral_nonneg fun x => indicator_nonneg (fun _ _ => zero_le_one) _)] at h₁
    exact (ENNReal.ofReal_le_ofReal_iff he.le).mp h₁
  have hpt (μ : Cloud) : |pairMean G μ - pairMean H μ| ≤ e + 2*c * pairMean I μ := by
    rw [pairMean_duo,pairMean_duo,← integral_sub (pairMean_int hG hc μ) (pairMean_int hHc.measurable hHb μ)]
    have := norm_integral_le_of_norm_le (μ := (μ : Measure Vel).prod (μ : Measure Vel))
      (f := fun x : Vel × Vel => G (duo x.1 x.2) - H (duo x.1 x.2)) (g := fun x => e + 2*c * I (duo x.1 x.2))
      ((integrable_const _).add ((pairMean_int hIm hI1 μ).const_mul _)) (ae_of_all _ fun x => hGH _)
    rw [integral_add (integrable_const _) ((pairMean_int hIm hI1 μ).const_mul _),integral_const_mul] at this
    simpa [pairMean_duo] using this
  refine (integral_mono_of_nonneg (ae_of_all _ fun μ => abs_nonneg _) ((integrable_const e).add (iI.const_mul (2*c))) (ae_of_all _ hpt)).trans ?_
  have e₁ : (∫ μ : Cloud, (e + 2*c * pairMean I μ) ∂(R : Measure Cloud)) = e + 2*c * ∫ μ, pairMean I μ ∂(R : Measure Cloud) := by
    have := integral_add (μ := (R : Measure Cloud)) (integrable_const e) (iI.const_mul (2*c))
    refine this.trans ?_
    rw [integral_const_mul (2*c) (pairMean I)]
    simp
  refine e₁.le.trans ?_
  have := mul_le_mul_of_nonneg_left hR (show 0 ≤ 2*c by positivity)
  linarith

/-- Finitely many dual tests give a lower bound of the production in the limit. The tests may depend on
the system, if their means over the directions converge uniformly. -/
theorem tests_below {u : Vel} {θ : ℝ} (hθ : 0 < θ) {C : ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {Q : ∀ k, Law (n k + 2)} (hs : ∀ k, SymmetricProb (Q k))
    (hr : ∀ k, relativeN (Q k) (maxwellian 1 u θ) ≤ ENNReal.ofReal C)
    {R : ProbabilityMeasure Cloud} (h : Tendsto (fun k => cloudLaw (Q k)) atTop (𝓝 R))
    {B : ℕ → Kernel} (hB : ∀ k, Measurable (Function.uncurry (B k))) {m : ℕ}
    {X Y : ℕ → Fin (m+1) → Collision → ℝ} (hX : ∀ k i, Measurable (X k i)) (hY : ∀ k i, Measurable (Y k i))
    (hXd : ∀ k, ∃ d, ∀ i z, |X k i z| ≤ d ∧ |Y k i z| ≤ d)
    (hle : ∀ᶠ k in atTop, ∀ i z x y, 0 ≤ x → 0 ≤ y →
      ENNReal.ofReal (X k i z * x + Y k i z * y) ≤ diss (rateAt (B k) z) x y)
    {G : Fin (m+1) → Pair → ℝ} (hG : ∀ i, Measurable (G i)) {c : ℝ} (hc : ∀ i p, |G i p| ≤ c)
    (hlim : ∀ ε > 0, ∀ᶠ k in atTop, ∀ i p, |sphereMean (X k i) (Y k i) p - G i p| ≤ ε) :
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
  let d := min 1 (ε/(16*(M*(c+2))))
  have hd : 0 < d := lt_min one_pos (by positivity)
  have hdM : M*(d*(c+2)) ≤ ε/16 := by
    have h₁ : d ≤ ε/(16*(M*(c+2))) := min_le_right _ _
    have h₂ : M*(ε/(16*(M*(c+2)))*(c+2)) = ε/16 := by field_simp
    calc M*(d*(c+2)) ≤ M*(ε/(16*(M*(c+2)))*(c+2)) := by gcongr
      _ = _ := h₂
  obtain ⟨K,hK⟩ := weight_change (fun i => (hHc i).measurable) hHb hδ hd
  have hclose : ∀ᶠ k in atTop, ∀ i, |a k i - a' k i| ≤ d*(c+2) := by
    filter_upwards [hlim d hd,hn.eventually_ge_atTop K] with k h₁ h₂ i
    have hSb (p) : |sphereMean (X k i) (Y k i) p| ≤ c+1 := by
      have h₃ := abs_le.mp (h₁ i p)
      have h₄ := abs_le.mp (hc i p)
      have h₅ : d ≤ 1 := min_le_left _ _
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have iq := before_law_int (hs k)
    have hqm : Measurable (fun q : Pair × State (n k) => (q.1.1,(0:Vel),q.2)) := by fun_prop
    have m₁ : Measurable (fun q : Pair × State (n k) => w i (cloud (join (q.1.1,0) q.2)) * sphereMean (X k i) (Y k i) q.1) :=
      ((hwc i).measurable.comp (cloud_meas.comp (join_meas.comp (by fun_prop : Measurable fun q : Pair × State (n k) => ((q.1.1,(0:Vel)),q.2))))).mul
        ((sphereMean_meas (hX k i) (hY k i)).comp measurable_fst)
    have m₂ : Measurable (fun q : Pair × State (n k) => w i (cloud (join q.1 q.2)) * G i q.1) :=
      ((hwc i).measurable.comp (cloud_meas.comp join_meas)).mul ((hG i).comp measurable_fst)
    have i₁ : Integrable (fun q : Pair × State (n k) => w i (cloud (join (q.1.1,0) q.2)) * sphereMean (X k i) (Y k i) q.1 * Q k (join q.1 q.2))
        ((volume : Measure Pair).prod volume) := iq.bdd_mul (c := 1*(c+1)) m₁.aestronglyMeasurable (ae_of_all _ fun q => by
          rw [norm_mul]; exact mul_le_mul (hwb i _) (hSb _) (abs_nonneg _) zero_le_one)
    have i₂ : Integrable (fun q : Pair × State (n k) => w i (cloud (join q.1 q.2)) * G i q.1 * Q k (join q.1 q.2))
        ((volume : Measure Pair).prod volume) := iq.bdd_mul (c := 1*c) m₂.aestronglyMeasurable (ae_of_all _ fun q => by
          rw [norm_mul]; exact mul_le_mul (hwb i _) (hc i _) (abs_nonneg _) zero_le_one)
    change |(∫ q, _ ∂_) - ∫ q, _ ∂_| ≤ _
    rw [← integral_sub i₁ i₂]
    have hb := norm_integral_le_of_norm_le (μ := (volume : Measure Pair).prod (volume : Measure (State (n k))))
      (f := fun q => w i (cloud (join (q.1.1,0) q.2)) * sphereMean (X k i) (Y k i) q.1 * Q k (join q.1 q.2) -
        w i (cloud (join q.1 q.2)) * G i q.1 * Q k (join q.1 q.2)) (iq.const_mul (d*(c+2))) (ae_of_all _ fun q => by
        rw [← sub_mul,norm_mul,Real.norm_of_nonneg ((hs k).2.1 _)]
        refine mul_le_mul_of_nonneg_right ?_ ((hs k).2.1 _)
        have h₃ := hK (n k) h₂ (q.1.1,0) q.1 q.2 i
        have e : w i (cloud (join (q.1.1,0) q.2)) * sphereMean (X k i) (Y k i) q.1 - w i (cloud (join q.1 q.2)) * G i q.1 =
          (w i (cloud (join (q.1.1,0) q.2)) - w i (cloud (join q.1 q.2))) * sphereMean (X k i) (Y k i) q.1 +
          w i (cloud (join q.1 q.2)) * (sphereMean (X k i) (Y k i) q.1 - G i q.1) := by ring
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,norm_mul]
        have h₄ := mul_le_mul h₃ (hSb q.1) (abs_nonneg _) hd.le
        have h₅ := mul_le_mul (hwb i (cloud (join q.1 q.2))) (h₁ i q.1) (abs_nonneg _) zero_le_one
        calc _ ≤ d*(c+1) + 1*d := add_le_add h₄ h₅
          _ = _ := by ring)
    refine hb.trans (le_of_eq ?_)
    have hone : (∫ q : Pair × State (n k), Q k (join q.1 q.2) ∂(volume : Measure Pair).prod volume) = 1 := by
      rw [← (hs k).2.2.2.1,← join_preserving.map_eq,integral_map join_meas.aemeasurable (hs k).1.aestronglyMeasurable]
    rw [integral_const_mul,hone,mul_one]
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
end Kinetic.Kac
end
