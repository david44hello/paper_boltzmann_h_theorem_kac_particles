module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacGibbs

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
variable {n : ℕ}

theorem tensor_gt {N : ℕ} {g : Density} (h : ∀ v, 0 < g v) (V : State N) : 0 < tensor g N V :=
  Finset.prod_pos fun i _ => h (V i)

theorem tensor_law {N : ℕ} {g : Density} (hg : Admissible g) (h1 : mass g = 1) :
    Integrable (tensor g N) ∧ (∫ V, tensor g N V) = 1 := by
  constructor
  · exact Integrable.fintype_prod (fun _ => hg.2.2.1)
  · have := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (fun _ : Fin N => g)
    unfold tensor
    rw [this]
    change ∏ _i : Fin N, mass g = 1
    simp [h1]

/-- The total relative entropy from the one per particle. -/
theorem total_relative {N : ℕ} (hN : 0 < N) {Q : Law N} {g : Density} {C : ℝ} (hC : 0 ≤ C)
    (h : relativeN Q g ≤ ENNReal.ofReal C) :
    (∫⁻ V, relativePoint (Q V) (tensor g N V)) ≤ ENNReal.ofReal (C*N) := by
  unfold relativeN at h
  rw [ENNReal.div_le_iff (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top _)] at h
  rwa [ENNReal.ofReal_mul hC,ENNReal.ofReal_natCast]

theorem lawOf_real {N : ℕ} {Q : Law N} (hQ : SymmetricProb Q) {F : State N → ℝ} (hF : Measurable F) (h0 : ∀ V, 0 ≤ F V) :
    (∫ V, F V * Q V) = (∫⁻ V, ENNReal.ofReal (F V) ∂lawOf Q).toReal := by
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hF.aestronglyMeasurable,lawOf_integral hQ.1 hQ.2.1]
  exact integral_congr_ae (ae_of_all _ fun V => mul_comm _ _)

/-- Few pairs lie in a small set, uniformly in the number of the particles. -/
theorem pair_small {u : Vel} {θ : ℝ} (hθ : 0 < θ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0,
    ∀ (n : ℕ) (Q : Law (n+2)), SymmetricProb Q → relativeN Q (maxwellian 1 u θ) ≤ ENNReal.ofReal C →
      ∀ A : Set Pair, MeasurableSet A → (∫⁻ p in A, ENNReal.ofReal (binaryDensity (maxwellian 1 u θ) p)) ≤
        ENNReal.ofReal η →
      (∫⁻ q : Pair × State n in A ×ˢ univ, ENNReal.ofReal (Q (join q.1 q.2)) ∂(volume : Measure Pair).prod volume) ≤
        ENNReal.ofReal ε := by
  let g := maxwellian 1 u θ
  obtain ⟨hg,hg1,hgp⟩ := maxwell_state u hθ
  let D := max C 0
  have hD : 0 ≤ D := le_max_right _ _
  let l := (3*D+1)/ε
  have hl : 0 < l := by positivity
  refine ⟨Real.exp (-l),Real.exp_pos _,fun n Q hQ hr A hA hs => ?_⟩
  let q := (n+2)/2
  have hq : 1 ≤ q := by change 1 ≤ (n+2)/2; omega
  have hq3 : n+2 ≤ 3*q := by change n+2 ≤ 3*((n+2)/2); omega
  let I (p : Pair) : ℝ := A.indicator (fun _ => 1) p
  have hIm : Measurable I := measurable_const.indicator hA
  have hI0 (p) : 0 ≤ I p := indicator_nonneg (fun _ _ => zero_le_one) p
  have hI1 (p) : I p ≤ 1 := by
    by_cases h : p ∈ A
    · exact (indicator_of_mem h _).le
    · exact (indicator_of_notMem h _).le.trans zero_le_one
  let Φ (V : State (n+2)) : ℝ := ∑ i ∈ Finset.range q, (l * I (spot V i) - 1)
  have hΦm : Measurable Φ := Finset.measurable_sum _ fun i _ => ((hIm.comp (spot_meas i)).const_mul l).sub_const 1
  have hΦb (V) : |Φ V| ≤ q*(l+1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => (?_ : _ ≤ l+1)).trans (by simp [mul_add]))
    have h₀ := mul_nonneg hl.le (hI0 (spot V i))
    have h₁ := mul_le_mul_of_nonneg_left (hI1 (spot V i)) hl.le
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨iG,mG⟩ := tensor_law (N := n+2) hg hg1
  have hb0 (p) : 0 ≤ binaryDensity g p := mul_nonneg (hgp _).le (hgp _).le
  have hmb : Measurable (binaryDensity g) := binary_measurable hg.1
  have hgone : (∫⁻ v, ENNReal.ofReal (g v)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg.2.2.1 (ae_of_all _ fun v => (hgp v).le)]
    change ENNReal.ofReal (mass g) = 1
    rw [hg1,ENNReal.ofReal_one]
  -- the exponential moment of one pair
  have hone : (∫⁻ p, ENNReal.ofReal (Real.exp (l * I p - 1)) * ENNReal.ofReal (binaryDensity g p)) ≤ 1 := by
    have hpt (p) : ENNReal.ofReal (Real.exp (l * I p - 1)) * ENNReal.ofReal (binaryDensity g p) ≤
        ENNReal.ofReal (Real.exp (-1)) * ENNReal.ofReal (binaryDensity g p) +
          ENNReal.ofReal (Real.exp (l-1)) * A.indicator (fun p => ENNReal.ofReal (binaryDensity g p)) p := by
      by_cases h : p ∈ A
      · have : I p = 1 := indicator_of_mem h _
        rw [this,indicator_of_mem h,mul_one]
        exact le_add_self
      · have : I p = 0 := indicator_of_notMem h _
        rw [this,indicator_of_notMem h,mul_zero,mul_zero,add_zero,zero_sub]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left (hmb.ennreal_ofReal.const_mul _),lintegral_const_mul _ hmb.ennreal_ofReal,
      lintegral_const_mul _ (hmb.ennreal_ofReal.indicator hA),lintegral_indicator hA]
    have hbone : (∫⁻ p, ENNReal.ofReal (binaryDensity g p)) = 1 := by
      have := spot_product hg.1 (fun v => (hgp v).le) hgone (h := fun _ => 1) measurable_const 2
      simp only [Finset.prod_const_one,one_mul,show 2/2 = 1 by norm_num,pow_one] at this
      rw [← this,← ofReal_integral_eq_lintegral_ofReal (tensor_law (N := 2) hg hg1).1
        (ae_of_all _ fun V => (tensor_gt hgp V).le),(tensor_law (N := 2) hg hg1).2,ENNReal.ofReal_one]
    rw [hbone,mul_one]
    refine (add_le_add le_rfl (mul_le_mul_right hs _)).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity),
      ← Real.exp_add,show l-1+-l = -1 by ring]
    refine ENNReal.ofReal_le_one.mpr ?_
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg]
    have h2 : (Real.exp 1)⁻¹ ≤ 1/2 := by
      rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    linarith
  have hexp : (∫ V, (Real.exp (Φ V) - 1) * tensor g (n+2) V) ≤ 0 := by
    have hp := spot_product hg.1 (fun v => (hgp v).le) hgone (h := fun p => ENNReal.ofReal (Real.exp (l * I p - 1)))
      ((hIm.const_mul l).sub_const 1).exp.ennreal_ofReal (n+2)
    have he (V : State (n+2)) : (∏ i ∈ Finset.range ((n+2)/2), ENNReal.ofReal (Real.exp (l * I (spot V i) - 1))) *
        ENNReal.ofReal (tensor g (n+2) V) = ENNReal.ofReal (Real.exp (Φ V) * tensor g (n+2) V) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le),← Real.exp_sum,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hle : (∫⁻ V, ENNReal.ofReal (Real.exp (Φ V) * tensor g (n+2) V)) ≤ 1 :=
      (lintegral_congr he).symm.le.trans (hp.le.trans (pow_le_one₀ bot_le hone))
    have hi : Integrable (fun V => Real.exp (Φ V) * tensor g (n+2) V) :=
      iG.bdd_mul (c := Real.exp (q*(l+1))) hΦm.exp.aestronglyMeasurable (ae_of_all _ fun V => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (abs_le.mp (hΦb V)).2)
    have h₁ : (∫ V, Real.exp (Φ V) * tensor g (n+2) V) ≤ 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun V =>
        mul_nonneg (Real.exp_pos _).le (tensor_gt hgp V).le)] at hle
      exact ENNReal.ofReal_le_one.mp hle
    have e : (∫ V, (Real.exp (Φ V) - 1) * tensor g (n+2) V) =
        (∫ V, Real.exp (Φ V) * tensor g (n+2) V) - ∫ V, tensor g (n+2) V := by
      rw [← integral_sub hi iG]
      exact integral_congr_ae (ae_of_all _ fun V => by ring)
    rw [e,mG]
    linarith
  have htot := total_relative (g := g) (Nat.succ_pos _) hD (hr.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hmain := gibbs hQ.2.2.1 iG hQ.1 (tensor_measurable hg.1) hQ.2.1 (tensor_gt hgp) (by positivity) htot hΦm hΦb
  -- all pairs have the same probability
  let x := ∫⁻ V, ENNReal.ofReal (I (duo (V 0) (V 1))) ∂lawOf Q
  have hx1 : x ≤ 1 := by
    have := lawOf_prob hQ
    calc x ≤ ∫⁻ _, 1 ∂lawOf Q := lintegral_mono fun V => ENNReal.ofReal_le_one.mpr (hI1 _)
      _ = 1 := by simp
  have hterm (i) (hi : i ∈ Finset.range q) : (∫ V, (l * I (spot V i) - 1) * Q V) = l * x.toReal - 1 := by
    have h₁ : (∫ V, I (spot V i) * Q V) = x.toReal := by
      rw [lawOf_real hQ (F := fun V => I (spot V i)) (hIm.comp (spot_meas i)) (fun V => hI0 _)]
      congr 1
      exact spot_law hQ (Finset.mem_range.mp hi) (F := fun p => ENNReal.ofReal (I p)) hIm.ennreal_ofReal
    have hi₁ : Integrable (fun V => I (spot V i) * Q V) :=
      hQ.2.2.1.bdd_mul (c := 1) (hIm.comp (spot_meas i)).aestronglyMeasurable (ae_of_all _ fun V => by
        rw [Real.norm_of_nonneg (hI0 _)]; exact hI1 _)
    have e : (∫ V, (l * I (spot V i) - 1) * Q V) = (∫ V, l * (I (spot V i) * Q V)) - ∫ V, Q V := by
      rw [← integral_sub (hi₁.const_mul l) hQ.2.2.1]
      exact integral_congr_ae (ae_of_all _ fun V => by ring)
    rw [e,integral_const_mul,h₁,hQ.2.2.2.1]
  have hsum : (∫ V, Φ V * Q V) = q * (l * x.toReal - 1) := by
    simp only [Φ,Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ => ?_),Finset.sum_congr rfl hterm]
    · simp [mul_sub]
    · exact hQ.2.2.1.bdd_mul (c := l+1) (((hIm.comp (spot_meas i)).const_mul l).sub_const 1).aestronglyMeasurable
        (ae_of_all _ fun V => by
          have h₀ := mul_nonneg hl.le (hI0 (spot V i))
          have h₁ := mul_le_mul_of_nonneg_left (hI1 (spot V i)) hl.le
          exact abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [hsum] at hmain
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hq3' : (((n+2 : ℕ)) : ℝ) ≤ 3*q := by exact_mod_cast hq3
  have hfin : l * x.toReal ≤ 3*D+1 := by
    have h₁ : (q:ℝ) * (l * x.toReal - 1) ≤ q * (3*D) := by
      have := mul_le_mul_of_nonneg_left hq3' hD
      linarith
    have := le_of_mul_le_mul_left h₁ hq0
    linarith
  have hxε : x.toReal ≤ ε := by
    have h₁ : l * ε = 3*D+1 := by simp only [l]; field_simp
    rw [← h₁] at hfin
    exact le_of_mul_le_mul_left hfin hl
  have hxe : (∫⁻ q : Pair × State n in A ×ˢ univ, ENNReal.ofReal (Q (join q.1 q.2)) ∂(volume : Measure Pair).prod volume) = x := by
    change _ = ∫⁻ V, ENNReal.ofReal (I (duo (V 0) (V 1))) ∂lawOf Q
    rw [pair_join hQ.1 (F := fun p => ENNReal.ofReal (I p)) hIm.ennreal_ofReal,
      ← lintegral_indicator (hA.prod MeasurableSet.univ)]
    refine lintegral_congr fun z => ?_
    by_cases h : z.1 ∈ A
    · rw [indicator_of_mem (show z ∈ A ×ˢ univ from ⟨h,mem_univ _⟩),show I z.1 = 1 from indicator_of_mem h _]
      simp
    · rw [indicator_of_notMem (show z ∉ A ×ˢ univ from fun h' => h h'.1),show I z.1 = 0 from indicator_of_notMem h _]
      simp
  rw [hxe,← ENNReal.ofReal_toReal (hx1.trans_lt ENNReal.one_lt_top).ne]
  exact ENNReal.ofReal_le_ofReal hxε

/-- The energy of the relative motion of the first pair. -/
theorem pair_energy {Q : Law (n+2)} (hQ : SymmetricProb Q) {C : ℝ}
    (h : (∫⁻ V, ENNReal.ofReal (∑ i, ‖V i‖^2) ∂lawOf Q) ≤ ((n+2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal C) :
    (∫⁻ q : Pair × State n, ENNReal.ofReal (‖q.1.2‖^2) * ENNReal.ofReal (Q (join q.1 q.2))
      ∂(volume : Measure Pair).prod volume) ≤ ENNReal.ofReal (4 * C) := by
  let e := ∫⁻ V, ENNReal.ofReal (‖V 0‖^2) ∂lawOf Q
  have hF : Measurable (fun v : Vel => ENNReal.ofReal (‖v‖^2)) := by fun_prop
  have h₁ : (∫⁻ V, ENNReal.ofReal (∑ i, ‖V i‖^2) ∂lawOf Q) = ((n+2 : ℕ) : ℝ≥0∞) * e := by
    have hs (V : State (n+2)) : ENNReal.ofReal (∑ i, ‖V i‖^2) = ∑ i, ENNReal.ofReal (‖V i‖^2) :=
      ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity
    simp_rw [hs]
    rw [lintegral_finsetSum (f := fun i (V : State (n+2)) => ENNReal.ofReal (‖V i‖^2)) _
        (fun i _ => hF.comp (measurable_pi_apply i)),
      Finset.sum_congr rfl (fun i _ => one_law hQ i hF)]
    simp [e]
  rw [h₁] at h
  have he : e ≤ ENNReal.ofReal C :=
    (ENNReal.mul_le_mul_iff_right (by simp) (ENNReal.natCast_ne_top _)).mp h
  rw [← pair_join hQ.1 (F := fun p => ENNReal.ofReal (‖p.2‖^2)) (by fun_prop)]
  have hpt (V : State (n+2)) : ENNReal.ofReal (‖(duo (V 0) (V 1)).2‖^2) ≤
      2 * ENNReal.ofReal (‖V 0‖^2) + 2 * ENNReal.ofReal (‖V 1‖^2) := by
    have h2 (a : ℝ) : 2 * ENNReal.ofReal a = ENNReal.ofReal (2*a) := by
      rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
    rw [h2,h2,← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    change ‖V 0 - V 1‖^2 ≤ _
    have := norm_sub_le (V 0) (V 1)
    nlinarith [norm_nonneg (V 0 - V 1),sq_nonneg (‖V 0‖ - ‖V 1‖)]
  refine (lintegral_mono hpt).trans ?_
  have hF0 : Measurable (fun V : State (n+2) => ENNReal.ofReal (‖V 0‖^2)) := hF.comp (measurable_pi_apply 0)
  have hF1 : Measurable (fun V : State (n+2) => ENNReal.ofReal (‖V 1‖^2)) := hF.comp (measurable_pi_apply 1)
  rw [lintegral_add_left (hF0.const_mul 2),lintegral_const_mul _ hF0,lintegral_const_mul _ hF1,one_law hQ 1 hF]
  change 2*e + 2*e ≤ _
  rw [ENNReal.ofReal_mul (by norm_num),← two_mul,← mul_assoc]
  refine (mul_le_mul_right he _).trans (le_of_eq ?_)
  norm_num

end Kinetic.Kac
end
