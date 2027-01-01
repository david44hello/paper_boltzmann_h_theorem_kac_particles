module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFlowLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Flow
variable {n : ℕ} {γ : ℝ} {b : ℝ → ℝ}

theorem angle_joint : Measurable (fun x : Vel × Direction => angle x.1 x.2) := by
  unfold angle
  fun_prop

theorem _root_.Kinetic.Kac.cutoff_meas (hb : Measurable b) (r : ℝ≥0∞) : Measurable (Function.uncurry (cutoff γ b r)) := by
  have h₁ : Measurable (fun x : Vel × Direction => ‖x.1‖ ^ γ) := measurable_fst.norm.pow_const γ
  have h₂ : Measurable (fun x : Vel × Direction => max 0 (b (angle x.1 x.2))) :=
    measurable_const.max (hb.comp angle_joint)
  by_cases hr : r = ⊤
  · have : Function.uncurry (cutoff γ b r) = fun x : Vel × Direction => ‖x.1‖ ^ γ * max 0 (b (angle x.1 x.2)) := by
      funext x
      simp only [Function.uncurry,cutoff,if_pos hr,power]
    rw [this]
    exact h₁.mul h₂
  · have : Function.uncurry (cutoff γ b r) = fun x : Vel × Direction =>
        min (‖x.1‖ ^ γ) r.toReal * min (max 0 (b (angle x.1 x.2))) r.toReal := by
      funext x
      simp only [Function.uncurry,cutoff,if_neg hr]
    rw [this]
    exact (h₁.min measurable_const).mul (h₂.min measurable_const)

theorem _root_.Kinetic.Kac.cutoff_nn (r : ℝ≥0∞) (k : Vel) (σ : Direction) : 0 ≤ cutoff γ b r k σ := by
  have h₁ : 0 ≤ ‖k‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
  unfold cutoff
  split_ifs
  · exact mul_nonneg h₁ (le_max_left _ _)
  · exact mul_nonneg (le_min h₁ ENNReal.toReal_nonneg) (le_min (le_max_left _ _) ENNReal.toReal_nonneg)

/-- The kernels with a cut-off are bounded, and a collision and its reverse have the same rate. -/
theorem _root_.Kinetic.Kac.mild_cutoff (hb : Measurable b) {r : ℝ≥0∞} (hr : r < ⊤) : Mild (cutoff γ b r) := by
  refine ⟨cutoff_meas hb r,cutoff_nn r,⟨r.toReal * r.toReal,fun k σ => ?_⟩,fun z => ?_⟩
  · simp only [cutoff,if_neg hr.ne]
    exact mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min (le_max_left _ _) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg
  · have h₁ : ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ := norm_direction_scaled _ _
    have h₂ : angle (reverseCollision z).1.2 (reverseCollision z).2 = angle z.1.2 z.2 := reverse_angle z
    simp only [rateAt,cutoff,if_neg hr.ne,h₁,h₂]

/-- The cut-off level of the approximation. -/
def lev (k : ℕ) : ℝ := k + 1

theorem lev_pos (k : ℕ) : 0 < lev k := by unfold lev; positivity
theorem lev_limit : Tendsto lev atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem rate_limit (z : Collision) {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) :
    ∀ᶠ k in atTop, rateAt (cutoff γ b (ENNReal.ofReal (lev (p k)))) z = rateAt (power γ b) z := by
  filter_upwards [(lev_limit.comp hp).eventually (eventually_ge_atTop (‖z.1.2‖ ^ γ)),
    (lev_limit.comp hp).eventually (eventually_ge_atTop (max 0 (b (angle z.1.2 z.2))))] with k h₁ h₂
  simp only [rateAt,cutoff,if_neg ENNReal.ofReal_ne_top,power,ENNReal.toReal_ofReal (lev_pos _).le]
  simp only [Function.comp_apply] at h₁ h₂
  rw [min_eq_left h₁,min_eq_left h₂]

theorem cutDiss_cont (m : ℕ) (b w : ℝ) : Continuous (fun x : ℝ × ℝ => cutDiss m b x.1 x.2 w) := by
  unfold cutDiss
  have h := clog_cont m
  fun_prop

/-- The cut entropy depends continuously on the density. -/
theorem cent_lip (m : ℕ) {x y w : ℝ} (hw : 0 < w) : |w * cent m (x/w) - w * cent m (y/w)| ≤ m * |x-y| := by
  have hL : LipschitzWith ⟨m,Nat.cast_nonneg m⟩ (cent m) := lipschitzWith_of_nnnorm_deriv_le
    (fun x => (cent_deriv m x).differentiableAt) fun x => by rw [(cent_deriv m x).deriv]; exact clog_bound m x
  have h := hL.dist_le_mul (x/w) (y/w)
  rw [Real.dist_eq,Real.dist_eq] at h
  change _ ≤ (m:ℝ) * _ at h
  rw [← mul_sub,abs_mul,abs_of_pos hw]
  refine (mul_le_mul_of_nonneg_left h hw.le).trans (le_of_eq ?_)
  rw [← sub_div,abs_div,abs_of_pos hw]
  field_simp

section passage
variable {P : ℝ → Law (n+2)} {U : ℕ → ℝ → Law (n+2)} {u : Vel} {θ : ℝ}

theorem cutEnt_limit (hθ : 0 < θ) (m : ℕ) {Q : ℕ → Law (n+2)} {R : Law (n+2)} (hQ : ∀ k, SymmetricProb (Q k))
    (hR : SymmetricProb R) (hl : Tendsto (fun k => ∫ V, |Q k V - R V|) atTop (𝓝 0)) :
    Tendsto (fun k => ∫⁻ V, ENNReal.ofReal (cutEnt m u θ (Q k) V)) atTop (𝓝 (∫⁻ V, ENNReal.ofReal (cutEnt m u θ R V))) := by
  have hi (S : Law (n+2)) (hS : SymmetricProb S) := cutEnt_int (u := u) hθ m hS.1 hS.2.2.1
  have he (S : Law (n+2)) (hS : SymmetricProb S) : (∫⁻ V, ENNReal.ofReal (cutEnt m u θ S V)) =
      ENNReal.ofReal (∫ V, cutEnt m u θ S V) :=
    (ofReal_integral_eq_lintegral_ofReal (hi S hS) (ae_of_all _ (cutEnt_nn hθ m S))).symm
  simp_rw [he _ (hQ _),he _ hR]
  refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (by simpa using hl.const_mul (m:ℝ))
  rw [Real.dist_eq,← integral_sub (hi _ (hQ k)) (hi _ hR),← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono ((hi _ (hQ k)).sub (hi _ hR)).abs
    ((gap_int (hQ k).2.2.1 hR.2.2.1).const_mul _) fun V => ?_)
  exact cent_lip m (tensor_pos hθ V)

theorem side_gap {F G : Law (n+2)} (hF : Integrable F) (hG : Integrable G) :
    (∫ q, |after F q - after G q| ∂fullLaw n) = (∫ V, |F V - G V|) ∧
    (∫ q, |before F q - before G q| ∂fullLaw n) = ∫ V, |F V - G V| :=
  ⟨after_integral (gap_int hF hG),before_integral (gap_int hF hG)⟩

/-- The production of the cut entropy, below the limit. -/
theorem cutDiss_lower (hb : Measurable b) (hθ : 0 < θ) (m : ℕ) {Q : ℕ → Law (n+2)} {R : Law (n+2)}
    (hQ : ∀ k, SymmetricProb (Q k)) (hR : SymmetricProb R) (hl : Tendsto (fun k => ∫ V, |Q k V - R V|) atTop (𝓝 0)) :
    (∫⁻ q, ENNReal.ofReal (cutDiss m (rateAt (power γ b) q.1) (after R q) (before R q)
      (before (tensor (maxwellian 1 u θ) (n+2)) q)) ∂fullLaw n) ≤
    liminf (fun k => ∫⁻ q, ENNReal.ofReal (cutDiss m (rateAt (cutoff γ b (ENNReal.ofReal (lev k))) q.1) (after (Q k) q)
      (before (Q k) q) (before (tensor (maxwellian 1 u θ) (n+2)) q)) ∂fullLaw n) atTop := by
  have hw : Measurable (tensor (maxwellian 1 u θ) (n+2)) := tensor_meas (maxwellian_meas 1 u θ) (n+2)
  refine lsc_pair (a := fun k => after (Q k)) (b := fun k => before (Q k))
    (G := fun k q x y => ENNReal.ofReal (cutDiss m (rateAt (cutoff γ b (ENNReal.ofReal (lev k))) q.1) x y
      (before (tensor (maxwellian 1 u θ) (n+2)) q)))
    (G₀ := fun q x y => ENNReal.ofReal (cutDiss m (rateAt (power γ b) q.1) x y
      (before (tensor (maxwellian 1 u θ) (n+2)) q)))
    (fun k => after_int (hQ k).2.2.1) (after_int hR.2.2.1) (fun k => before_int (hQ k).2.2.1) (before_int hR.2.2.1)
    ?_ ?_ (fun k => ?_) (ae_of_all _ fun q p hp h₁ h₂ => ?_)
  · exact hl.congr fun k => (side_gap (hQ k).2.2.1 hR.2.2.1).1.symm
  · exact hl.congr fun k => (side_gap (hQ k).2.2.1 hR.2.2.1).2.symm
  · have hc := (clog_cont m).measurable
    have ha := after_meas (hQ k).1
    have hbe := before_meas (hQ k).1
    have hwb := before_meas hw
    exact ((rate_full_meas (mild_cutoff hb ENNReal.ofReal_lt_top)).mul ((ha.sub hbe).mul
      ((hc.comp (ha.div hwb)).sub (hc.comp (hbe.div hwb))))).ennreal_ofReal.aemeasurable
  · have h₃ := (ENNReal.continuous_ofReal.tendsto _).comp (((cutDiss_cont m (rateAt (power γ b) q.1)
      (before (tensor (maxwellian 1 u θ) (n+2)) q)).tendsto (after R q,before R q)).comp (h₁.prodMk_nhds h₂))
    refine h₃.congr' ?_
    filter_upwards [rate_limit (γ := γ) (b := b) q.1 hp] with k hk
    simp only [Function.comp_apply,hk]

/-- The inequality for one cut passes to the limit without cut-off. -/
theorem cut_passage (hb : Measurable b) (hθ : 0 < θ) (hU : ∀ k, MasterAt (cutoff γ b (ENNReal.ofReal (lev k))) (U k))
    (hPm : Measurable (Function.uncurry P)) (hP : ∀ t, 0 ≤ t → SymmetricProb (P t))
    (hl : ∀ t, 0 ≤ t → Tendsto (fun k => ∫ V, |U k t V - P t V|) atTop (𝓝 0)) (m : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫⁻ V, ENNReal.ofReal (cutEnt m u θ (P t) V)) + ENNReal.ofReal (((n+2 : ℕ) : ℝ)/4) * (∫⁻ τ in Ioc s t, ∫⁻ q,
      ENNReal.ofReal (cutDiss m (rateAt (power γ b) q.1) (after (P τ) q) (before (P τ) q)
        (before (tensor (maxwellian 1 u θ) (n+2)) q)) ∂fullLaw n) ≤
      ∫⁻ V, ENNReal.ofReal (cutEnt m u θ (P s) V) := by
  have hσ := full_sigma (n := n)
  have hM (k) := mild_cutoff (γ := γ) hb (r := ENNReal.ofReal (lev k)) ENNReal.ofReal_lt_top
  have hUs (k t) (ht : 0 ≤ t) := ((hU k).2 t ht).1
  have ht := hs.trans hst
  let E (Q : Law (n+2)) := ∫⁻ V, ENNReal.ofReal (cutEnt m u θ Q V)
  let I (k : ℕ) (τ : ℝ) := ∫⁻ q, ENNReal.ofReal (cutDiss m (rateAt (cutoff γ b (ENNReal.ofReal (lev k))) q.1) (after (U k τ) q)
    (before (U k τ) q) (before (tensor (maxwellian 1 u θ) (n+2)) q)) ∂fullLaw n
  let c := ENNReal.ofReal (((n+2 : ℕ) : ℝ)/4)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hEt : ∀ Q : Law (n+2), SymmetricProb Q → E Q ≠ ⊤ := fun Q hQ =>
    ((cutEnt_int (u := u) hθ m hQ.1 hQ.2.2.1).lintegral_lt_top).ne
  have h₁ := cutEnt_limit (u := u) hθ m (fun k => hUs k t ht) (hP t ht) (hl t ht)
  have h₂ := cutEnt_limit (u := u) hθ m (fun k => hUs k s hs) (hP s hs) (hl s hs)
  have hid (k) : E (U k t) + c * (∫⁻ τ in Ioc s t, I k τ) = E (U k s) := cut_identity (hM k) (hU k) hθ m hs hst
  have hle : E (P t) ≤ E (P s) := le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun k => by
    change E (U k t) ≤ E (U k s)
    rw [← hid k]
    exact le_self_add)
  have hA : Tendsto (fun k => c * ∫⁻ τ in Ioc s t, I k τ) atTop (𝓝 (E (P s) - E (P t))) := by
    refine (ENNReal.Tendsto.sub h₂ h₁ (Or.inl (hEt _ (hP s hs)))).congr fun k => ?_
    change E (U k s) - E (U k t) = _
    rw [← hid k]
    exact ENNReal.add_sub_cancel_left (hEt _ (hUs k t ht))
  have hw : Measurable (tensor (maxwellian 1 u θ) (n+2)) := tensor_meas (maxwellian_meas 1 u θ) (n+2)
  have hIm (k) : Measurable (I k) := by
    have ha : Measurable (fun x : ℝ × (Collision × State n) => after (U k x.1) x.2) :=
      (hU k).1.comp (measurable_fst.prodMk (after_preserving.measurable.comp measurable_snd))
    have hbe : Measurable (fun x : ℝ × (Collision × State n) => before (U k x.1) x.2) :=
      (hU k).1.comp (measurable_fst.prodMk (before_preserving.measurable.comp measurable_snd))
    have hwb : Measurable (fun x : ℝ × (Collision × State n) => before (tensor (maxwellian 1 u θ) (n+2)) x.2) :=
      (before_meas hw).comp measurable_snd
    have hcm := (clog_cont m).measurable
    have : Measurable (fun x : ℝ × (Collision × State n) => ENNReal.ofReal (cutDiss m
        (rateAt (cutoff γ b (ENNReal.ofReal (lev k))) x.2.1) (after (U k x.1) x.2) (before (U k x.1) x.2)
        (before (tensor (maxwellian 1 u θ) (n+2)) x.2))) :=
      (((rate_full_meas (hM k)).comp measurable_snd).mul ((ha.sub hbe).mul ((hcm.comp (ha.div hwb)).sub
        (hcm.comp (hbe.div hwb))))).ennreal_ofReal
    exact this.lintegral_prod_right'
  have hlow : (∫⁻ τ in Ioc s t, ∫⁻ q, ENNReal.ofReal (cutDiss m (rateAt (power γ b) q.1) (after (P τ) q) (before (P τ) q)
        (before (tensor (maxwellian 1 u θ) (n+2)) q)) ∂fullLaw n) ≤ liminf (fun k => ∫⁻ τ in Ioc s t, I k τ) atTop := by
    refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le hIm)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hτ0 := hs.trans hτ.1.le
    exact cutDiss_lower hb hθ m (fun k => hUs k τ hτ0) (hP τ hτ0) (hl τ hτ0)
  have hfin : c * (∫⁻ τ in Ioc s t, ∫⁻ q, ENNReal.ofReal (cutDiss m (rateAt (power γ b) q.1) (after (P τ) q) (before (P τ) q)
        (before (tensor (maxwellian 1 u θ) (n+2)) q)) ∂fullLaw n) ≤ E (P s) - E (P t) := by
    refine le_of_forall_gt_imp_ge_of_dense fun C hC => ?_
    have h₃ : ∀ᶠ k in atTop, (∫⁻ τ in Ioc s t, I k τ) ≤ C / c := by
      filter_upwards [hA.eventually (gt_mem_nhds hC)] with k hk
      rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hct),mul_comm]
      exact hk.le
    have h₄ := hlow.trans (liminf_le_of_frequently_le' h₃.frequently)
    rwa [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hct),mul_comm] at h₄
  change E (P t) + _ ≤ E (P s)
  exact (add_le_add_right hfin _).trans (add_tsub_cancel_of_le hle).le

/-- The inequalities for all cuts give the one for the entropy. -/
theorem drop_of_cuts {B : Kernel} (hBm : Measurable (Function.uncurry B)) (hB0 : ∀ k σ, 0 ≤ B k σ) (hθ : 0 < θ)
    (hPm : Measurable (Function.uncurry P)) {s t : ℝ} (hP : ∀ r, s ≤ r → SymmetricProb (P r)) (hst : s ≤ t)
    (h : ∀ m, (∫⁻ V, ENNReal.ofReal (cutEnt m u θ (P t) V)) + ENNReal.ofReal (((n+2 : ℕ) : ℝ)/4) * (∫⁻ τ in Ioc s t, ∫⁻ q,
      ENNReal.ofReal (cutDiss m (rateAt B q.1) (after (P τ) q) (before (P τ) q)
        (before (tensor (maxwellian 1 u θ) (n+2)) q)) ∂fullLaw n) ≤ ∫⁻ V, ENNReal.ofReal (cutEnt m u θ (P s) V)) :
    relativeN (P t) (maxwellian 1 u θ) + (∫⁻ τ in Ioc s t, productionN B (P τ)) ≤ relativeN (P s) (maxwellian 1 u θ) := by
  have hσ := full_sigma (n := n)
  have hw : Measurable (tensor (maxwellian 1 u θ) (n+2)) := tensor_meas (maxwellian_meas 1 u θ) (n+2)
  have hent (r : ℝ) (hr : s ≤ r) : Tendsto (fun m => ∫⁻ V, ENNReal.ofReal (cutEnt m u θ (P r) V)) atTop
      (𝓝 (∫⁻ V, relativePoint (P r V) (tensor (maxwellian 1 u θ) (n+2) V))) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun m => ?_) (ae_of_all _ fun V m k hmk => ?_)
      (ae_of_all _ fun V => point_limit hθ (hP r hr).2.1 V)
    · exact (hw.mul ((cent_cont m).measurable.comp ((hP r hr).1.div hw))).ennreal_ofReal.aemeasurable
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (cent_mono hmk _) (tensor_pos hθ V).le)
  have hra : Measurable (fun q : Collision × State n => rateAt B q.1) :=
    hBm.comp (by fun_prop : Measurable fun q : Collision × State n => (q.1.1.2,q.1.2))
  have hFm (m : ℕ) : Measurable (fun x : ℝ × (Collision × State n) => ENNReal.ofReal (cutDiss m (rateAt B x.2.1)
      (after (P x.1) x.2) (before (P x.1) x.2) (before (tensor (maxwellian 1 u θ) (n+2)) x.2))) := by
    have ha : Measurable (fun x : ℝ × (Collision × State n) => after (P x.1) x.2) :=
      hPm.comp (measurable_fst.prodMk (after_preserving.measurable.comp measurable_snd))
    have hb : Measurable (fun x : ℝ × (Collision × State n) => before (P x.1) x.2) :=
      hPm.comp (measurable_fst.prodMk (before_preserving.measurable.comp measurable_snd))
    have hc : Measurable (fun x : ℝ × (Collision × State n) => before (tensor (maxwellian 1 u θ) (n+2)) x.2) :=
      (before_meas hw).comp measurable_snd
    exact ((hra.comp measurable_snd).mul ((ha.sub hb).mul (((clog_cont m).measurable.comp (ha.div hc)).sub
      ((clog_cont m).measurable.comp (hb.div hc))))).ennreal_ofReal
  have hprod : Tendsto (fun m => ∫⁻ τ in Ioc s t, ∫⁻ q, ENNReal.ofReal (cutDiss m (rateAt B q.1) (after (P τ) q)
      (before (P τ) q) (before (tensor (maxwellian 1 u θ) (n+2)) q)) ∂fullLaw n) atTop
      (𝓝 (∫⁻ τ in Ioc s t, ∫⁻ q, diss (rateAt B q.1) (after (P τ) q) (before (P τ) q) ∂fullLaw n)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun m => (hFm m).lintegral_prod_right'.aemeasurable)
      (ae_of_all _ fun τ m k hmk => ?_) ?_
    · exact lintegral_mono fun q => ENNReal.ofReal_le_ofReal (cutDiss_mono hmk (hB0 _ _) (tensor_pos hθ _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have h0 := (hP τ hτ.1.le).2.1
      refine lintegral_tendsto_of_tendsto_of_monotone (fun m => ((hFm m).comp measurable_prodMk_left).aemeasurable)
        (ae_of_all _ fun q m k hmk => ENNReal.ofReal_le_ofReal (cutDiss_mono hmk (hB0 _ _) (tensor_pos hθ _)))
        (ae_of_all _ fun q => cutDiss_limit (hB0 _ _) (h0 _) (h0 _) (tensor_pos hθ _))
  have key := le_of_tendsto_of_tendsto' ((hent t hst).add (ENNReal.Tendsto.const_mul hprod
    (Or.inr (ENNReal.ofReal_ne_top (r := ((n+2 : ℕ) : ℝ)/4))))) (hent s le_rfl) h
  have hN0 : ((n+2 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have hN1 : ((n+2 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hpr : (∫⁻ τ in Ioc s t, productionN B (P τ)) =
      (ENNReal.ofReal (((n+2 : ℕ) : ℝ)/4) * ∫⁻ τ in Ioc s t, ∫⁻ q, diss (rateAt B q.1) (after (P τ) q) (before (P τ) q) ∂fullLaw n) /
        ((n+2 : ℕ) : ℝ≥0∞) := by
    have e₁ : (∫⁻ τ in Ioc s t, productionN B (P τ)) =
        ∫⁻ τ in Ioc s t, (∫⁻ q, diss (rateAt B q.1) (after (P τ) q) (before (P τ) q) ∂fullLaw n) * (4:ℝ≥0∞)⁻¹ := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      rw [production_join hBm (hP τ hτ.1.le).1,div_eq_mul_inv]
    rw [e₁,lintegral_mul_const' _ _ (by norm_num),ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_natCast]
    rw [show ENNReal.ofReal 4 = 4 by norm_num,div_eq_mul_inv,div_eq_mul_inv]
    rw [mul_comm (((n+2 : ℕ) : ℝ≥0∞) * _),mul_assoc,mul_assoc,mul_comm ((n+2 : ℕ) : ℝ≥0∞),mul_assoc,
      ENNReal.inv_mul_cancel hN0 hN1,mul_one]
  unfold relativeN
  rw [hpr,← ENNReal.add_div]
  exact ENNReal.div_le_div_right key _

theorem prob_congr {F G : Law (n+2)} (hF : SymmetricProb F) (hG : Measurable G) (h0 : ∀ V, 0 ≤ G V)
    (h : G =ᵐ[volume] F) : SymmetricProb G := by
  refine ⟨hG,h0,hF.2.2.1.congr h.symm,(integral_congr_ae h).trans hF.2.2.2.1,fun π => ?_⟩
  filter_upwards [h,(perm_preserving π).quasiMeasurePreserving.ae_eq_comp h,hF.2.2.2.2 π] with V h₁ h₂ h₃
  simp only [Function.comp_apply] at h₂
  rw [h₁,← h₃]
  exact h₂

theorem lawOf_congr {N : ℕ} {F G : Law N} (h : F =ᵐ[volume] G) : lawOf F = lawOf G :=
  withDensity_congr_ae (h.mono fun V hV => by simp only [hV])

/-- The law of the conserved sums in the limit. -/
theorem same_passage {B : ℕ → Kernel} (hB : ∀ k, Mild (B k)) (hU : ∀ k, MasterAt (B k) (U k)) {R : Law (n+2)}
    (h0 : ∀ k, U k 0 =ᵐ[volume] R) {Q : Law (n+2)} (hQ : SymmetricProb Q) {t : ℝ} (ht : 0 ≤ t)
    (hl : Tendsto (fun k => ∫ V, |U k t V - Q V|) atTop (𝓝 0)) {f : Vel × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ V, f (inv V) ∂lawOf Q) = ∫⁻ V, f (inv V) ∂lawOf R := by
  have hmap : (lawOf Q).map inv = (lawOf R).map inv := by
    ext A hA
    rw [Measure.map_apply inv_meas hA,Measure.map_apply inv_meas hA]
    have hS := inv_meas (n := n) hA
    have hk (k) : lawOf (U k t) (inv ⁻¹' A) = lawOf R (inv ⁻¹' A) := by
      have := same_of_master (hB k) (hU k) (measurable_const.indicator hA : Measurable (A.indicator fun _ => (1:ℝ≥0∞))) ht
      have e (F : Law (n+2)) : (∫⁻ V, A.indicator (fun _ => (1:ℝ≥0∞)) (inv V) ∂lawOf F) = lawOf F (inv ⁻¹' A) := by
        rw [← lintegral_indicator_one hS]
        rfl
      rw [e,e,lawOf_congr (h0 k)] at this
      exact this
    have hl' : Tendsto (fun k => lawOf (U k t) (inv ⁻¹' A)) atTop (𝓝 (lawOf Q (inv ⁻¹' A))) := by
      have hUt (k) := ((hU k).2 t ht).1
      simp_rw [lawOf_apply (hUt _) hS,lawOf_apply hQ hS]
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      have hb (V : State (n+2)) : |(inv ⁻¹' A).indicator (fun _ => (1:ℝ)) V| ≤ 1 := by
        by_cases hV : V ∈ inv ⁻¹' A
        · rw [indicator_of_mem hV,abs_one]
        · rw [indicator_of_notMem hV,abs_zero]; exact zero_le_one
      have hi (F : Law (n+2)) (hF : Integrable F) : Integrable (fun V => (inv ⁻¹' A).indicator (fun _ => (1:ℝ)) V * F V) :=
        hF.bdd_mul (c := 1) (measurable_const.indicator hS).aestronglyMeasurable (ae_of_all _ hb)
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hl
      rw [Real.dist_eq,← integral_sub (hi _ (hUt k).2.2.1) (hi _ hQ.2.2.1)]
      refine abs_integral_le_integral_abs.trans (integral_mono ((hi _ (hUt k).2.2.1).sub (hi _ hQ.2.2.1)).abs
        (gap_int (hUt k).2.2.1 hQ.2.2.1) fun V => ?_)
      change |_ * U k t V - _ * Q V| ≤ _
      rw [← mul_sub,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hb V)
    exact tendsto_nhds_unique (hl'.congr hk) tendsto_const_nhds |>.symm ▸ rfl
  rw [← lintegral_map hf inv_meas,hmap,lintegral_map hf inv_meas]

end passage

/-- Lemma 12.1 as far as the limit needs it: the evolution without cut-off, and its approximation. -/
theorem _root_.Kinetic.Kac.herd_of_approx (hb : Measurable b) {P : ℝ → Law (n+2)} (h : ApproxEvolution (cutoff γ b) P)
    {u : Vel} {θ : ℝ} (hθ : 0 < θ) :
    ∃ P' : ℝ → Law (n+2), Herd (power γ b) (maxwellian 1 u θ) P' ∧ (∀ t, 0 ≤ t → P' t =ᵐ[volume] P t) ∧
      ∀ F : Finset ℝ, (∀ t ∈ F, 0 ≤ t) → ∀ ε > 0, ∀ R : ℝ, ∃ r : ℝ, R < r ∧ 0 < r ∧ ∃ U : ℝ → Law (n+2),
        Herd (cutoff γ b (ENNReal.ofReal r)) (maxwellian 1 u θ) U ∧ WeakMaster (cutoff γ b (ENNReal.ofReal r)) U ∧
        U 0 =ᵐ[volume] P 0 ∧ ∀ t ∈ F, (∫ V, |U t V - P t V|) ≤ ε := by
  obtain ⟨hP,U,hU,hl⟩ := h
  have hU' (k : ℕ) := hU (lev k) (lev_pos k)
  have hUs (k t) (ht : 0 ≤ t) := ((hU' k).2.2 t ht).1
  have hl' (t) (ht : 0 ≤ t) : Tendsto (fun k => ∫ V, |U (lev k) t V - P t V|) atTop (𝓝 0) := (hl t ht).comp lev_limit
  obtain ⟨P',hm,h0,he⟩ := joint_version (μ := (volume : Measure (State (n+2)))) (u := fun k => U (lev k)) (f := P)
    (fun k => (hU' k).2.1) (fun k t ht => (hUs k t ht).2.2.1) (fun t ht => (hP t ht).2.2.1)
    (fun t V ht => (hP t ht).2.1 V) hl'
  have hS (t) (ht : 0 ≤ t) : SymmetricProb (P' t) :=
    prob_congr (hP t ht) (hm.comp measurable_prodMk_left) (h0 t) (he t ht)
  have hl'' (t) (ht : 0 ≤ t) : Tendsto (fun k => ∫ V, |U (lev k) t V - P' t V|) atTop (𝓝 0) := by
    refine (hl' t ht).congr fun k => integral_congr_ae ?_
    filter_upwards [he t ht] with V hV
    rw [hV]
  have hM (k) := mild_cutoff (γ := γ) hb (r := ENNReal.ofReal (lev k)) ENNReal.ofReal_lt_top
  refine ⟨P',⟨hm,hS,fun f hf t ht => ?_,fun s t hs hst => ?_⟩,he,fun F hF ε hε R => ?_⟩
  · refine same_passage hM (fun k => (hU' k).2) (R := P' 0) (fun k => ?_) (hS t ht) ht (hl'' t ht) hf
    exact (hU' k).1.trans (he 0 le_rfl).symm
  · have hc : cutoff γ b ⊤ = power γ b := by simp [cutoff]
    have hBm := cutoff_meas (γ := γ) hb ⊤
    have hB0 := cutoff_nn (γ := γ) (b := b) ⊤
    rw [hc] at hBm hB0
    exact drop_of_cuts hBm hB0 hθ hm (fun r hr => hS r (hs.trans hr)) hst
      (fun m => cut_passage hb hθ (fun k => (hU' k).2) hm hS hl'' m hs hst)
  · have hev : ∀ᶠ r in atTop, ∀ t ∈ F, (∫ V, |U r t V - P t V|) ≤ ε := by
      rw [Filter.eventually_all_finset]
      intro t ht
      exact ((hl t (hF t ht)).eventually (gt_mem_nhds hε)).mono fun r hr => hr.le
    obtain ⟨r,h₁,h₂,h₃⟩ := (hev.and ((eventually_gt_atTop R).and (eventually_gt_atTop 0))).exists
    obtain ⟨h₄,h₅⟩ := herd_of_master (mild_cutoff hb ENNReal.ofReal_lt_top) (hU r h₃).2 (u := u) hθ
    exact ⟨r,h₂,h₃,U r,h₄,h₅,(hU r h₃).1,h₁⟩

end Kinetic.Kac.Flow
end
