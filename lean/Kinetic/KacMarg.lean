module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacMargBase
public import Kinetic.MarginalBound
public import Kinetic.Temperature

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Marg
open Flow (clog cent)
variable {j r N : ℕ}

/-- The density of the first `j` velocities. -/
theorem density_exists {Q : Law N} (hQ : SymmetricProb Q) (hj : j ≤ N) : ∃ q : Law j, Measurable q ∧ (∀ W, 0 ≤ q W) ∧
    Integrable q ∧ (∫ W, q W) = 1 ∧ marginal j Q = lawOf q ∧
    ∀ ψ : State j → ℝ, Measurable ψ → (∫ V, ψ (V ∘ Fin.castLE hj) * Q V) = ∫ W, ψ W * q W := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hj
  have hQm : Measurable (fun x : State j × State r => ENNReal.ofReal (Q (glue x.1 x.2))) :=
    (hQ.1.comp glue_preserving.measurable).ennreal_ofReal
  let p (W : State j) : ℝ≥0∞ := ∫⁻ Z : State r, ENNReal.ofReal (Q (glue W Z))
  have hpm : Measurable p := hQm.lintegral_prod_right'
  have hp1 : (∫⁻ W, p W) = 1 := by
    have h₁ : (∫⁻ V, ENNReal.ofReal (Q V)) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hQ.2.2.1 (ae_of_all _ hQ.2.1),hQ.2.2.2.1,ENNReal.ofReal_one]
    rw [← h₁,← glue_preserving.lintegral_comp hQ.1.ennreal_ofReal]
    exact (lintegral_prod _ hQm.aemeasurable).symm
  have hpt : ∀ᵐ W, p W < ⊤ := ae_lt_top hpm (by rw [hp1]; exact ENNReal.one_ne_top)
  let q (W : State j) : ℝ := (p W).toReal
  have hqm : Measurable q := hpm.ennreal_toReal
  have hq0 (W) : 0 ≤ q W := ENNReal.toReal_nonneg
  have hqp : (fun W => ENNReal.ofReal (q W)) =ᵐ[volume] p := by
    filter_upwards [hpt] with W hW
    exact ENNReal.ofReal_toReal hW.ne
  have hq1 : (∫⁻ W, ENNReal.ofReal (q W)) = 1 := (lintegral_congr_ae hqp).trans hp1
  have hqi : Integrable q := ⟨hqm.aestronglyMeasurable,by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hq0),hq1]; exact ENNReal.one_lt_top⟩
  have hqI : (∫ W, q W) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hq0) hqm.aestronglyMeasurable,hq1,ENNReal.toReal_one]
  have hmap : (lawOf Q).map (head : State (j+r) → State j) = lawOf q := by
    ext S hS
    have hS' := (head_meas (j := j) (r := r)) hS
    rw [Measure.map_apply head_meas hS,lawOf,withDensity_apply _ hS',lawOf,withDensity_apply _ hS,
      ← lintegral_indicator hS',← lintegral_indicator hS,
      ← glue_preserving.lintegral_comp (hQ.1.ennreal_ofReal.indicator hS')]
    have e (x : State j × State r) : (head ⁻¹' S).indicator (fun V => ENNReal.ofReal (Q V)) (glue x.1 x.2) =
        S.indicator (fun _ => 1) x.1 * ENNReal.ofReal (Q (glue x.1 x.2)) := by
      by_cases h : x.1 ∈ S
      · rw [indicator_of_mem h,indicator_of_mem (show glue x.1 x.2 ∈ head ⁻¹' S by rw [mem_preimage,head_glue]; exact h),one_mul]
      · rw [indicator_of_notMem h,indicator_of_notMem (show glue x.1 x.2 ∉ head ⁻¹' S by rw [mem_preimage,head_glue]; exact h),zero_mul]
    simp_rw [e]
    have hm : Measurable (fun x : State j × State r => S.indicator (fun _ => (1:ℝ≥0∞)) x.1 * ENNReal.ofReal (Q (glue x.1 x.2))) :=
      ((measurable_const.indicator hS).comp measurable_fst).mul hQm
    rw [lintegral_prod _ hm.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hqp] with W hW
    have hsl : Measurable (fun Z : State r => ENNReal.ofReal (Q (glue W Z))) := hQm.comp measurable_prodMk_left
    change (∫⁻ Z : State r, S.indicator (fun _ => (1:ℝ≥0∞)) W * ENNReal.ofReal (Q (glue W Z))) = _
    rw [lintegral_const_mul _ hsl]
    change _ * p W = _
    rw [← hW]
    by_cases h : W ∈ S <;> simp [h]
  refine ⟨q,hqm,hq0,hqi,hqI,?_,fun ψ hψ => ?_⟩
  · unfold marginal
    rw [dif_pos hj]
    exact hmap
  · have h₁ : (∫ V, ψ (head V) ∂lawOf Q) = ∫ W, ψ W ∂lawOf q := by
      rw [← hmap,integral_map head_meas.aemeasurable hψ.aestronglyMeasurable]
    rw [lawOf_integral hQ.1 hQ.2.1,lawOf_integral hqm hq0] at h₁
    simp_rw [mul_comm (ψ _)]
    exact h₁

/-- Superadditivity of the relative entropy, for blocks of `j` particles. -/
theorem blocks_entropy {g : Density} (hg : Admissible g) (h1 : mass g = 1) (hp : ∀ v, 0 < g v) {Q : Law N}
    (hQ : SymmetricProb Q) (hj : j ≤ N) {q : Law j} (hqm : Measurable q) (hq0 : ∀ W, 0 ≤ q W) (hqi : Integrable q)
    (hq : ∀ ψ : State j → ℝ, Measurable ψ → (∫ V, ψ (V ∘ Fin.castLE hj) * Q V) = ∫ W, ψ W * q W) :
    ((N/j : ℕ) : ℝ≥0∞) * (∫⁻ W, relativePoint (q W) (tensor g j W)) ≤ ∫⁻ V, relativePoint (Q V) (tensor g N V) := by
  by_cases htop : (∫⁻ V, relativePoint (Q V) (tensor g N V)) = ⊤
  · rw [htop]; exact le_top
  obtain ⟨r,m,hN,hm⟩ : ∃ r m, N = dim j r m ∧ N/j = m :=
    ⟨N % j,N/j,by rw [dim_eq]; exact (Nat.div_add_mod' N j).symm,rfl⟩
  rw [hm]
  clear hm
  subst hN
  let R := (∫⁻ V, relativePoint (Q V) (tensor g (dim j r m) V)).toReal
  have hR : (∫⁻ V, relativePoint (Q V) (tensor g (dim j r m) V)) = ENNReal.ofReal R := (ENNReal.ofReal_toReal htop).symm
  have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
  let w := tensor g j
  obtain ⟨wi,w1,-⟩ := tensor_one hg.1 (fun v => (hp v).le) hg.2.2.1 h1 j
  obtain ⟨Gi,G1,-⟩ := tensor_one hg.1 (fun v => (hp v).le) hg.2.2.1 h1 (dim j r m)
  have hwm : Measurable w := Flow.tensor_meas hg.1 j
  have hGm : Measurable (tensor g (dim j r m)) := Flow.tensor_meas hg.1 _
  have hwp (W) : 0 < w W := Finset.prod_pos fun _ _ => hp _
  have hGp (V) : 0 < tensor g (dim j r m) V := Finset.prod_pos fun _ _ => hp _
  -- one cut
  have cut (k : ℕ) : (m : ℝ≥0∞) * (∫⁻ W, ENNReal.ofReal (w W * cent k (q W / w W))) ≤ ENNReal.ofReal R := by
    let ψ₀ (W : State j) := clog k (q W / w W)
    have hψ₀m : Measurable ψ₀ := (Flow.clog_cont k).measurable.comp (hqm.div hwm)
    have hψ₀b (W) : |ψ₀ W| ≤ k := Flow.clog_bound _ _
    have hexb (W) : |Real.exp (ψ₀ W)| ≤ Real.exp k := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (abs_le.mp (hψ₀b W)).2
    have he₀ : Integrable (fun W => Real.exp (ψ₀ W) * w W) :=
      wi.bdd_mul (c := Real.exp k) hψ₀m.exp.aestronglyMeasurable (ae_of_all _ hexb)
    let c := (∫ W, Real.exp (ψ₀ W) * w W) - 1
    let ψ (W : State j) := ψ₀ W - c
    have hψm : Measurable ψ := hψ₀m.sub_const c
    have hψb (W) : |ψ W| ≤ k + |c| := (abs_sub _ _).trans (by linarith [hψ₀b W])
    have hmom : (∫⁻ W, ENNReal.ofReal (Real.exp (ψ W)) * ENNReal.ofReal (tensor g j W)) ≤ 1 := by
      have e (W) : ENNReal.ofReal (Real.exp (ψ W)) * ENNReal.ofReal (tensor g j W) =
          ENNReal.ofReal (Real.exp (-c) * (Real.exp (ψ₀ W) * w W)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← mul_assoc,← Real.exp_add]
        congr 3
        simp only [ψ]
        ring
      simp_rw [e]
      rw [← ofReal_integral_eq_lintegral_ofReal (he₀.const_mul _) (ae_of_all _ fun W =>
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hwp W).le)),integral_const_mul]
      refine ENNReal.ofReal_le_one.mpr ?_
      have h₁ : (∫ W, Real.exp (ψ₀ W) * w W) = c + 1 := by simp only [c]; ring
      rw [h₁]
      calc Real.exp (-c) * (c+1) ≤ Real.exp (-c) * Real.exp c :=
            mul_le_mul_of_nonneg_left (Real.add_one_le_exp c) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hΦm := spread_meas hψm r m
    have hΦb := spread_bound hψb r m
    have hkey := gibbs hQ.2.2.1 Gi hQ.1 hGm hQ.2.1 hGp hR0 hR.le hΦm hΦb
    have hΦe : Integrable (fun V => Real.exp (spread ψ r m V) * tensor g (dim j r m) V) :=
      Gi.bdd_mul (c := Real.exp (m*(k+|c|))) hΦm.exp.aestronglyMeasurable (ae_of_all _ fun V => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (abs_le.mp (hΦb V)).2)
    have hneg : (∫ V, (Real.exp (spread ψ r m V) - 1) * tensor g (dim j r m) V) ≤ 0 := by
      have h₁ := spread_moment hg.1 (fun v => (hp v).le) hg.2.2.1 h1 hψm hmom r m
      have e (V) : ENNReal.ofReal (Real.exp (spread ψ r m V)) * ENNReal.ofReal (tensor g (dim j r m) V) =
          ENNReal.ofReal (Real.exp (spread ψ r m V) * tensor g (dim j r m) V) := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
      simp_rw [e] at h₁
      rw [← ofReal_integral_eq_lintegral_ofReal hΦe (ae_of_all _ fun V => mul_nonneg (Real.exp_pos _).le (hGp V).le)] at h₁
      have h₂ := ENNReal.ofReal_le_one.mp h₁
      have h₃ : (∫ V, (Real.exp (spread ψ r m V) - 1) * tensor g (dim j r m) V) =
          (∫ V, Real.exp (spread ψ r m V) * tensor g (dim j r m) V) - ∫ V, tensor g (dim j r m) V := by
        rw [← integral_sub hΦe Gi]
        exact integral_congr_ae (ae_of_all _ fun V => by ring)
      rw [h₃,G1]
      linarith
    have hmean : (∫ V, spread ψ r m V * Q V) = m * ∫ W, ψ W * q W := by
      have := spread_mean hQ (ι := Fin.castLE hj) (Fin.castLE_injective hj) hψm hψb r m id Function.injective_id
      rw [hq ψ hψm] at this
      exact this
    have hcent : (∫ W, ψ W * q W) = ∫ W, w W * cent k (q W / w W) := by
      have hi₁ : Integrable (fun W => ψ₀ W * q W) :=
        hqi.bdd_mul (c := (k:ℝ)) hψ₀m.aestronglyMeasurable (ae_of_all _ hψ₀b)
      have hq1 : (∫ W, q W) = 1 := by
        have := hq (fun _ => 1) measurable_const
        simp only [one_mul] at this
        rw [← this,hQ.2.2.2.1]
      have e (W) : w W * cent k (q W / w W) = ψ₀ W * q W - (Real.exp (ψ₀ W) * w W - w W) := by
        rw [cent_closed k (div_nonneg (hq0 W) (hwp W).le)]
        have := (hwp W).ne'
        change w W * (q W / w W * ψ₀ W - (Real.exp (ψ₀ W) - 1)) = _
        field_simp
      have hd : Integrable (fun W => Real.exp (ψ₀ W) * w W - w W) := he₀.sub wi
      simp_rw [e]
      rw [integral_sub hi₁ hd,integral_sub he₀ wi,w1]
      have h₁ : (∫ W, ψ W * q W) = (∫ W, ψ₀ W * q W) - ∫ W, c * q W := by
        rw [← integral_sub hi₁ (hqi.const_mul c)]
        exact integral_congr_ae (ae_of_all _ fun W => by simp only [ψ]; ring)
      rw [h₁,integral_const_mul,hq1,mul_one]
    have hci : Integrable (fun W => w W * cent k (q W / w W)) := by
      refine ((hqi.sub wi).abs.const_mul (k:ℝ)).mono'
        (hwm.mul ((Flow.cent_cont k).measurable.comp (hqm.div hwm))).aestronglyMeasurable (ae_of_all _ fun W => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hwp W).le (Flow.cent_nn _ _))]
      refine (mul_le_mul_of_nonneg_left (Flow.cent_bound k _) (hwp W).le).trans (le_of_eq ?_)
      change _ = (k:ℝ) * |q W - w W|
      rw [← mul_assoc,mul_comm _ (k:ℝ),mul_assoc]
      congr 1
      rw [← abs_of_pos (hwp W),← abs_mul,abs_of_pos (hwp W),mul_sub,mul_div_cancel₀ _ (hwp W).ne',mul_one]
    rw [← ofReal_integral_eq_lintegral_ofReal hci (ae_of_all _ fun W => mul_nonneg (hwp W).le (Flow.cent_nn _ _)),
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hcent,← hmean]
    linarith
  -- all cuts
  have hlim : Tendsto (fun k => ∫⁻ W, ENNReal.ofReal (w W * cent k (q W / w W))) atTop
      (𝓝 (∫⁻ W, relativePoint (q W) (tensor g j W))) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun k => ?_) (ae_of_all _ fun W k l hkl => ?_)
      (ae_of_all _ fun W => ?_)
    · exact (hwm.mul ((Flow.cent_cont k).measurable.comp (hqm.div hwm))).ennreal_ofReal.aemeasurable
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Flow.cent_mono hkl _) (hwp W).le)
    · rw [relativePoint,if_neg (hwp W).ne']
      exact (ENNReal.continuous_ofReal.tendsto _).comp ((Flow.cent_limit (div_nonneg (hq0 W) (hwp W).le)).const_mul _)
  rw [hR]
  exact le_of_tendsto' (ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.natCast_ne_top m))) cut

/-- The bound (8.super) in the form that Pinsker's inequality uses. -/
theorem super_bound {g : Density} (hg : Admissible g) (h1 : mass g = 1) (hp : ∀ v, 0 < g v) {Q : Law N}
    (hQ : SymmetricProb Q) (hj1 : 1 ≤ j) (hj : j ≤ N) {q : Law j} (hqm : Measurable q) (hq0 : ∀ W, 0 ≤ q W) (hqi : Integrable q)
    (hq : ∀ ψ : State j → ℝ, Measurable ψ → (∫ V, ψ (V ∘ Fin.castLE hj) * Q V) = ∫ W, ψ W * q W) :
    (∫⁻ W, relativePoint (q W) (tensor g j W)) ≤ (2 * (j : ℝ≥0∞)) * relativeN Q g := by
  have h := blocks_entropy hg h1 hp hQ hj hqm hq0 hqi hq
  have hN : 0 < N := by omega
  have hm : N ≤ 2 * j * (N/j) := by
    have h₁ : 1 ≤ N/j := (Nat.one_le_div_iff (by omega)).mpr hj
    have h₂ := Nat.div_add_mod' N j
    have h₃ := Nat.mod_lt N (show 0 < j by omega)
    nlinarith
  unfold relativeN
  rw [← mul_div_assoc,ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hN.ne')) (Or.inl (ENNReal.natCast_ne_top _))]
  calc (∫⁻ W, relativePoint (q W) (tensor g j W)) * (N : ℝ≥0∞)
      ≤ (∫⁻ W, relativePoint (q W) (tensor g j W)) * ((2 * j * (N/j) : ℕ) : ℝ≥0∞) :=
        mul_le_mul_right (by exact_mod_cast hm) _
    _ = (2 * (j:ℝ≥0∞)) * (((N/j : ℕ) : ℝ≥0∞) * ∫⁻ W, relativePoint (q W) (tensor g j W)) := by
        push_cast
        ring
    _ ≤ _ := mul_le_mul_right h _

end Kinetic.Kac.Marg

namespace Kinetic.Kac
variable {N : ℕ}

/-- The density of the first `j` velocities, and its relative entropy. -/
theorem marginal_state {Q : Law N} (hQ : SymmetricProb Q) {j : ℕ} (hj : j ≤ N) : ∃ q : Law j, Measurable q ∧ (∀ W, 0 ≤ q W) ∧
    Integrable q ∧ (∫ W, q W) = 1 ∧ marginal j Q = lawOf q ∧ marginal j Q ≪ volume ∧
    (∀ᵐ W, ((marginal j Q).rnDeriv volume W).toReal = q W) ∧
    (∀ ψ : State j → ℝ, Measurable ψ → (∫ V, ψ (V ∘ Fin.castLE hj) * Q V) = ∫ W, ψ W * q W) ∧
    ∀ (g : Density), Admissible g → mass g = 1 → (∀ v, 0 < g v) → 1 ≤ j →
      (∫⁻ W, relativePoint (q W) (tensor g j W)) ≤ (2 * (j : ℝ≥0∞)) * relativeN Q g := by
  obtain ⟨q,h₁,h₂,h₃,h₄,h₅,h₆⟩ := Marg.density_exists hQ hj
  refine ⟨q,h₁,h₂,h₃,h₄,h₅,?_,?_,h₆,fun g hg hg1 hp hj1 => Marg.super_bound hg hg1 hp hQ hj1 hj h₁ h₂ h₃ h₆⟩
  · rw [h₅]
    exact withDensity_absolutelyContinuous _ _
  · rw [h₅]
    filter_upwards [Measure.rnDeriv_withDensity (volume : Measure (State j)) h₁.ennreal_ofReal] with W hW
    unfold lawOf
    rw [hW,ENNReal.toReal_ofReal (h₂ W)]

/-- The distance of the marginals from the products, from the relative entropy per particle. -/
theorem marginal_close (hN : 2 ≤ N) {Q : Law N} (hQ : SymmetricProb Q) {g : Density} (hg : Admissible g) (h1 : mass g = 1)
    (hp : ∀ v, 0 < g v) {ε : ℝ} (hε : 0 ≤ ε) (h : relativeN Q g ≤ ENNReal.ofReal ε) {j : ℕ} (hj : j ≤ N) :
    marginalDist j Q g ≤ 2 * Real.sqrt (j * ε) := by
  obtain ⟨q,h₁,h₂,h₃,h₄,-,-,h₅,-,h₆⟩ := marginal_state hQ hj
  obtain ⟨ti,t1,-⟩ := Marg.tensor_one hg.1 (fun v => (hp v).le) hg.2.2.1 h1 j
  have hpos (V) : 0 < tensor g j V := Finset.prod_pos fun _ _ => hp _
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0
    have hc (W : State 0) : q W = 1 := by
      have : (∫ V : State 0, q V) = q W := by
        have hu (V : State 0) : q V = q W := congrArg q (Subsingleton.elim V W)
        simp_rw [hu]
        rw [integral_const,volume_pi,Measure.pi_of_empty (α := Fin 0)]
        simp
      rw [← this,h₄]
    have e : marginalDist 0 Q g = 0 := by
      unfold marginalDist
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h₅] with W hW
      rw [hW,hc W]
      simp [tensor]
    rw [e]
    positivity
  · exact marginal_pinsker hN hj q h₁ (Flow.tensor_meas hg.1 j) h₂ hpos h₃ ti h₄ t1 h₅ hε (h₆ g hg h1 hp h0) h

/-- The associated Maxwellian of a state is a density with mass one, positive, with the moments of the state. -/
theorem associated_state {f₀ : Density} (h : ProbState f₀) : ∃ (u : Vel) (θ : ℝ), 0 < θ ∧
    associated f₀ = maxwellian 1 u θ ∧ Admissible (associated f₀) ∧ mass (associated f₀) = 1 ∧ ∀ v, 0 < associated f₀ v := by
  have hθ := temperature_pos h.1 (by rw [h.2.1]; exact one_pos)
  have e : associated f₀ = maxwellian 1 ((mass f₀)⁻¹ • momentum f₀)
      ((energy f₀ / mass f₀ - ‖(mass f₀)⁻¹ • momentum f₀‖^2) / 3) := by
    unfold associated
    simp only [h.2.1]
  refine ⟨_,_,hθ,e,?_⟩
  rw [e]
  exact maxwell_state _ hθ

/-- The second half of `Near` follows from the first one. -/
theorem near_of_relative {f₀ : Density} (h : ProbState f₀) {P : Ensemble} (hN : 2 ≤ N) {t ε : ℝ}
    (hP : SymmetricProb (P N t)) (hε : 0 ≤ ε) (hr : relativeN (P N t) (associated f₀) ≤ ENNReal.ofReal ε) : Near f₀ P N t ε := by
  obtain ⟨u,θ,hθ,e,h₁,h₂,h₃⟩ := associated_state h
  exact ⟨hr,fun j hj => marginal_close hN hP h₁ h₂ h₃ hε hr hj⟩

end Kinetic.Kac
end
