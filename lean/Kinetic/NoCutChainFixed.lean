module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutChainTime

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut.Link

/-! The entropy of the mollified curve, and the limit of the width. -/

section
variable {γ δ η : ℝ}

/-- The moment of a pair after the perturbation by a fixed density with a slow decay. -/
theorem pert_moment (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {f : Density} (hf : Admissible f)
    (hi : Integrable fun v => ‖v‖ ^ (2+γ) * f v) (hη : 0 ≤ η) (hη' : η ≤ 1) {M : ℝ} (hM : mass f ≤ M) (hM0 : 0 ≤ M) :
    (∫⁻ z : Pair, ENNReal.ofReal ((1 + ‖z.2‖ ^ (2+γ)) * binaryDensity (perturb η f heavyTail) z)) ≤
      ENNReal.ofReal (50 * (M + mass heavyTail) * ((M + mass heavyTail + 2 * mo γ heavyTail) + 2 * mo γ f)) := by
  let g := perturb η f heavyTail
  have hg : Admissible g := perturb_admissible hf heavyTail_admissible hη
  have ht := tail_moment h0 h1
  have hgi : Integrable fun v => ‖v‖ ^ (2+γ) * g v := by
    refine (hi.add (ht.const_mul η)).congr (ae_of_all _ fun v => ?_)
    simp only [Pi.add_apply,g,perturb]; ring
  have hmo : mo γ g = mo γ f + η * mo γ heavyTail := by
    unfold mo
    rw [← integral_const_mul,← integral_add hi (ht.const_mul η)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [g,perturb]; ring
  have hma := (perturb_measures hf heavyTail_admissible η).1
  obtain ⟨hw,hb⟩ := wide_bound h0 h1 hg hgi
  have hm0 : 0 ≤ mass heavyTail := integral_nonneg heavyTail_admissible.2.1
  have hm1 : 0 ≤ mo γ heavyTail := mo_nn heavyTail_admissible.2.1
  have hm2 : 0 ≤ mo γ f := mo_nn hf.2.1
  have hmf : 0 ≤ mass f := integral_nonneg hf.2.1
  have hn (z) : 0 ≤ wideEnv γ g z := mul_nonneg (arcMom_pos _ _).le (binary_nonneg hg.2.1 z)
  have hle (z : Pair) : (1 + ‖z.2‖ ^ (2+γ)) * binaryDensity g z ≤ 2 * wideEnv γ g z := by
    have hs := arcScale_one z
    have hp : 0 ≤ (2+γ)/2 := by linarith
    have a₁ : 1 ≤ arcMom γ z := Real.one_le_rpow hs hp
    have a₂ : ‖z.2‖ ^ (2+γ) ≤ arcMom γ z := by
      have e : ‖z.2‖ ^ (2+γ) = (‖z.2‖^2) ^ ((2+γ)/2) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
      rw [e]
      exact Real.rpow_le_rpow (sq_nonneg _) (by unfold arcScale; linarith [sq_nonneg ‖z.1‖]) hp
    have hb := binary_nonneg hg.2.1 z
    calc _ ≤ (2 * arcMom γ z) * binaryDensity g z := mul_le_mul_of_nonneg_right (by linarith) hb
      _ = _ := by unfold wideEnv; ring
  refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hle z)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hw.const_mul 2) (ae_of_all _ fun z => mul_nonneg (by norm_num) (hn z)),integral_const_mul]
  apply ENNReal.ofReal_le_ofReal
  have b₁ : mass g ≤ M + mass heavyTail := by
    rw [hma]; exact add_le_add hM (mul_le_of_le_one_left hm0 hη')
  have b₀ : 0 ≤ mass g := integral_nonneg hg.2.1
  have b₂ : mo γ g ≤ mo γ f + mo γ heavyTail := by
    rw [hmo]; exact add_le_add le_rfl (mul_le_of_le_one_left hm1 hη')
  have b₃ : 0 ≤ mo γ g := mo_nn hg.2.1
  calc 2 * ∫ z, wideEnv γ g z ≤ 2 * (25 * (mass g * (mass g + 2 * mo γ g))) := by gcongr
    _ ≤ 2 * (25 * ((M + mass heavyTail) * (M + mass heavyTail + 2 * (mo γ f + mo γ heavyTail)))) := by gcongr
    _ = _ := by ring

variable {B L : ℝ}

/-- What `Turns` says about one width. -/
def Moves (γ B δ L : ℝ) : Prop := ∀ w : Vel → ℝ, PowerWeight (-γ) B w →
  ∀ F : Pair → ℝ, Integrable F → Measurable F → (∀ z, 0 ≤ F z) → evenPair F →
    ∀ (R : Vel ≃ₗᵢ[ℝ] Vel) (ψ : ℝ), 0 ≤ ψ → (∀ k, ‖k - R k‖ ≤ ψ * ‖k‖) →
      rotD R w (pairSmoothed δ F) ≤ ENNReal.ofReal (L * ψ^2) * ∫⁻ z : Pair, ENNReal.ofReal ((1 + ‖z.2‖ ^ (2+γ)) * F z)

theorem pert_motion (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hL : 0 ≤ L) (hmot : Moves γ B δ L) (hd : 0 < δ) {w : Vel → ℝ} (hw : PowerWeight (-γ) B w)
    {f : Density} (hf : Admissible f) (hi : Integrable fun v => ‖v‖ ^ (2+γ) * f v) (hη : 0 ≤ η) (hη' : η ≤ 1)
    {M : ℝ} (hM : mass f ≤ M) (hM0 : 0 ≤ M) {R : Vel ≃ₗᵢ[ℝ] Vel} {ψ : ℝ} (hψ : 0 ≤ ψ) (hR : ∀ k, ‖k - R k‖ ≤ ψ * ‖k‖) :
    rotD R w (perturbedPair δ η f heavyTail) ≤ ENNReal.ofReal (L * ψ^2 *
      (50 * (M + mass heavyTail) * ((M + mass heavyTail + 2 * mo γ heavyTail) + 2 * mo γ f))) := by
  have hg : Admissible (perturb η f heavyTail) := perturb_admissible hf heavyTail_admissible hη
  have e : perturbedPair δ η f heavyTail = pairSmoothed δ (binaryDensity (perturb η f heavyTail)) := by
    unfold perturbedPair
    rw [← smooth_perturb hf heavyTail_admissible _ hd,binary_smoothing hd]
  rw [e]
  refine (hmot w hw _ (binary_integrable hg.2.2.1) (binary_measurable hg.1) (binary_nonneg hg.2.1) (binary_even _) R ψ hψ hR).trans ?_
  rw [ENNReal.ofReal_mul (p := L * ψ^2) (by positivity)]
  exact mul_le_mul' le_rfl (pert_moment h0 h1 hf hi hη hη' hM hM0)

end

section
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν] {γ B T ρ δ : ℝ}
  {S : TurnSystem X ν (-γ) B} {f : Path}

/-- The two pairings with the logarithm agree at almost every time and rotation. -/
theorem dual_hard (hT : Turns γ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (h : Track S f T ρ)
    (hd : 0 < δ) (hd' : δ ≤ 1) : S.dual f T δ := by
  obtain ⟨K,hK,hT₁,hT₂⟩ := hT B
  obtain ⟨L,hL,hmot⟩ := hT₂ δ hd hd'
  obtain ⟨M,hM0,hM⟩ := h.top
  intro η he he'
  obtain ⟨C,hC,hl⟩ := uniform_log_bound h.bound hd hd' he
  have hi := reach_int h0 h1 hρ hρ' h le_rfl
  have hj := against_int hd hd' hρ hρ' hi (logProfile_meas h.bound.2.1 δ η) (C := C) (fun τ hτ => hl τ ⟨hτ.1.le,hτ.2⟩)
  unfold TurnSystem.testMeasure at hj
  have hk := hj.integral_prod_left.prod_right_ae
  filter_upwards [hk,h.slice le_rfl] with x hx hs
  have hf := h.bound.2.2.1 x.1 hs.1
  have hm := heavyTail_admissible
  have hp := smooth_floor_pos hd
  obtain ⟨hg,hq,hle⟩ := perturbed_pair_props hf hm hd hd' he hp
  rw [binary_smoothing hd] at hle
  have hU := family_slice S.measU x
  have hD : rotD (S.R x.2) (S.w x.2) (perturbedPair δ η (f x.1) heavyTail) < ⊤ :=
    (pert_motion h0 h1 hL hmot hd (S.weight x.2) hf hs.2.1 he.le he' (hM _ hs.1).2.1 hM0 (S.nonneg x.2) (S.move x.2)).trans_lt
      ENNReal.ofReal_lt_top
  have ht : ∀ v, 0 < perturbedDensity (f x.1) heavyTail δ η v :=
    fun v => add_pos_of_nonneg_of_pos ((smooth_admissible hf hd hd').2.1 v) (mul_pos he (hp _))
  have hLm : Measurable (fun v => Real.log (perturbedDensity (f x.1) heavyTail δ η v)) :=
    ((smooth_measurable hf.1 δ).add ((smooth_measurable hm.1 δ).const_mul η)).log
  have hFi := binary_integrable hf.2.2.1
  have hFm := binary_measurable hf.1
  have hFn := binary_nonneg hf.2.1
  exact exchange_hard (S.weight x.2) hρ hρ' hK
    (fun V hV hAV => (hT₁ _ (S.weight x.2) δ hd hd' _ hFi hFm hFn (binary_even _) (S.R x.2)).2 V hV hAV) hd hFm hFn hg hq hle hD hU hs.2.2.1
    (rho_cs (S.weight x.2) h0 hρ hρ' hf (wide_bound h0 h1 hf hs.2.1).1 hU hs.2.2.1).1
    hC hLm (hl _ hs.1) (logarithmic_test ht) hx

theorem eta_hard (hT : Turns γ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (h : Track S f T ρ) (hd : 0 < δ) (hd' : δ ≤ 1) :
    Tendsto (fun n => ∫ τ in Ioc 0 T, ∫ r, S.P f heavyTail δ (reciprocalWidth n) (τ,r) ∂ν) atTop
      (𝓝 (∫ τ in Ioc 0 T, ∫ r, S.J f δ (τ,r) ∂ν)) := by
  obtain ⟨K,hK,hT₁,hT₂⟩ := hT B
  obtain ⟨L,hL,hmot⟩ := hT₂ δ hd hd'
  obtain ⟨M,hM0,hM⟩ := h.top
  have hm0 : 0 ≤ mass heavyTail := integral_nonneg heavyTail_admissible.2.1
  have hm1 : 0 ≤ mo γ heavyTail := mo_nn heavyTail_admissible.2.1
  let M₂ := M + mass heavyTail + 2 * mo γ heavyTail
  have hang : (∫⁻ r, ENNReal.ofReal (S.ψ r ^ (2:ℝ)) ∂ν) < ⊤ := by
    simp_rw [Real.rpow_two]; exact S.moment
  have hC : 0 ≤ K * (L * (50 * (M + mass heavyTail))) := by positivity
  have hlim := mixed_work_limit (μ := volume.restrict (Ioc 0 T)) (ν := ν)
    (J := fun n => S.P f heavyTail δ (reciprocalWidth n)) (j := S.J f δ)
    (S.measurable_costs h.bound.2.1).1 (heatCost_meas h.bound.2.1 M₂ 2) (h.active le_rfl) (h.budget le_rfl (h.heat M₂ hang))
    hC (fun n => S.measurable_P h.bound.2.1 heavyTail_admissible.1 δ _)
  refine (hlim ?_).2.2
  filter_upwards [h.slice le_rfl] with x hs
  intro _ _
  have hf := h.bound.2.2.1 x.1 hs.1
  have hm := heavyTail_admissible
  have hp := smooth_floor_pos hd
  have hw := S.weight x.2
  have hU := family_slice S.measU x
  have hFi := binary_integrable hf.2.2.1
  have hFm := binary_measurable hf.1
  have hFn := binary_nonneg hf.2.1
  let F := binaryDensity (smooth δ (f x.1))
  let V := Function.uncurry (smoothFlux δ (S.U x))
  let G := fun n => perturbedPair δ (reciprocalWidth n) (f x.1) heavyTail
  let E := L * (S.ψ x.2)^2 * (50 * (M + mass heavyTail) * (M₂ + 2 * mo γ (f x.1)))
  have hmo : 0 ≤ mo γ (f x.1) := mo_nn hf.2.1
  have hE : 0 ≤ E := by positivity
  have hF : Measurable F := binary_measurable (smooth_measurable hf.1 δ)
  have hV : Measurable V := smoothFlux_meas hU δ
  have hF₀ : ∀ z, 0 ≤ F z := binary_nonneg (smooth_admissible hf hd hd').2.1
  have hG (n) := perturbed_pair_props hf hm hd hd' (reciprocalWidth_pos n) hp
  obtain ⟨t₁,t₂⟩ := hT₁ _ hw δ hd hd' _ hFi hFm hFn (binary_even _) (S.R x.2)
  have hc : rotA (S.R x.2) (S.w x.2) F V ≤ ENNReal.ofReal K * S.A f x := by
    simp only [F,V]; rw [binary_smoothing hd]; exact t₂ _ hU hs.2.2.1
  have hv : rotA (S.R x.2) (S.w x.2) F V < ⊤ := hc.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs.2.2.1)
  have hbase : rotD (S.R x.2) (S.w x.2) F < ⊤ := by
    simp only [F]; rw [binary_smoothing hd]
    exact t₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs.2.2.2)
  have hh (n) : rotD (S.R x.2) (S.w x.2) (G n) ≤ ENNReal.ofReal E :=
    pert_motion h0 h1 hL hmot hd hw hf hs.2.1 (reciprocalWidth_pos n).le (reciprocalWidth_le n) (hM _ hs.1).2.1 hM0 (S.nonneg x.2) (S.move x.2)
  have hi (n) := (hh n).trans_lt ENNReal.ofReal_lt_top
  have hb (n) : (rotD (S.R x.2) (S.w x.2) (G n)).toReal ≤ E := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hh n)
    rwa [ENNReal.toReal_ofReal hE] at this
  constructor
  · intro n
    have h := (work_perturb_bound hw hF (hG n).1 hV hF₀ (hG n).2.1 (hG n).2.2 hv (hi n)).2.2
    have ha' := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs.2.2.1).ne hc
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hK] at ha'
    rw [heatCost,Real.rpow_two,ENNReal.toReal_ofReal (by positivity)]
    refine (abs_integral_sq _).trans (h.trans ((mul_le_mul ha' (hb n) ENNReal.toReal_nonneg
      (mul_nonneg hK ENNReal.toReal_nonneg)).trans_eq ?_))
    simp only [E]
    ring
  · have h := work_perturb_limit hw hF (fun n => (hG n).1) hV hF₀ (fun n => (hG n).2.1) (fun n => (hG n).2.2) hv hbase hi hb
      (ae_of_all _ (perturbed_pair_tendsto reciprocalWidth_limit))
    simp only [F] at h
    rw [binary_smoothing hd] at h
    exact h

/-- The entropy of the mollified curve between two times at which the equation is known. -/
theorem identity_hard (hT : Turns γ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (h : Track S f T ρ) {G : Set ℝ}
    (hG : ∀ᵐ r ∂volume.restrict (Icc 0 T), r ∈ G) (hG0 : 0 ∈ G) (hGT : T ∈ G)
    (hc : ∀ r ∈ G, 0 < r → r ≤ T → S.pairTested f 0 r) (hd : 0 < δ) (hd' : δ ≤ 1) :
    entropy (smooth δ (f T)) - entropy (smooth δ (f 0)) = (∫ τ in Ioc 0 T, ∫ r, S.J f δ (τ,r) ∂ν) / 4 := by
  have hT0 := h.bound.1
  have hf0 := h.bound.2.2.1 0 ⟨le_rfl,hT0.le⟩
  have hfT := h.bound.2.2.1 T ⟨hT0.le,le_rfl⟩
  have hi := reach_int h0 h1 hρ hρ' h le_rfl
  have hη (η : ℝ) (he : 0 < η) (he' : η ≤ 1) :
      regEntropy (f T) heavyTail δ η - regEntropy (f 0) heavyTail δ η = (∫ τ in Ioc 0 T, ∫ r, S.P f heavyTail δ η (τ,r) ∂ν) / 4 := by
    obtain ⟨C,_,hC⟩ := uniform_log_bound h.bound hd hd' he
    have hj := against_int hd hd' hρ hρ' hi (logProfile_meas h.bound.2.1 δ η) (C := C) (fun τ hτ => hC _ ⟨hτ.1.le,hτ.2⟩)
    obtain ⟨hl,eq⟩ := S.integral_against hj
    have hz := against_int hd hd' hρ hρ' hi (L := fun _ _ => 1) (C := 1) measurable_const
      (fun _ _ v => by simpa using velocityLog_one v)
    have hZ₁ := (S.integral_against hz).1
    simp only [one_mul] at hZ₁
    have hZ : Integrable (Function.uncurry (S.Z δ)) ((volume.restrict (Ioc 0 T)).prod volume) := hZ₁
    refine ((good_entropy_derivative h.bound heavyTail_admissible hd hd' he (smooth_floor_pos hd)
      le_rfl hT0 le_rfl hG hG0 hGT hZ hl (fun v r hr hrG => ?_)).trans eq).trans ?_
    · rcases hr.1.eq_or_lt with hx|hx
      · subst hx
        simp
      · exact increment hρ hρ' hf0 (h.bound.2.2.1 r hr) (hc r hrG hx hr.2) (reach_int h0 h1 hρ hρ' h hr.2) hd v
    · congr 1
      apply integral_congr_ae
      filter_upwards [Measure.ae_ae_of_ae_prod (dual_hard hT h0 h1 hρ hρ' h hd hd' η he he')] with τ hτ
      exact integral_congr_ae hτ
  have hl := eta_hard hT h0 h1 h hd hd'
  have h₁ := regEntropy_tendsto hd hd' hfT heavyTail_admissible
  have h₂ := regEntropy_tendsto hd hd' hf0 heavyTail_admissible
  have e := tendsto_nhds_unique ((h₁.sub h₂).congr' (Eventually.of_forall
    (fun n => hη _ (reciprocalWidth_pos n) (reciprocalWidth_le n)))) (hl.div_const 4)
  rw [mass_same hρ hρ' hf0 hfT (hc T hGT hT0 le_rfl) hi,sub_sub_sub_cancel_right] at e
  exact e

theorem width_hard (hT : Turns γ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (h : Track S f T ρ) :
    Integrable (S.L f) ((volume.restrict (Ioc 0 T)).prod ν) ∧
    Tendsto (fun n => ∫ τ in Ioc 0 T, ∫ r, S.J f (reciprocalWidth n) (τ,r) ∂ν) atTop
      (𝓝 (∫ τ in Ioc 0 T, ∫ r, S.L f (τ,r) ∂ν)) := by
  obtain ⟨K,hK,hT₁,hT₂⟩ := hT B
  obtain ⟨m₁,m₂⟩ := S.measurable_costs h.bound.2.1
  have hlim := mixed_work_limit (μ := volume.restrict (Ioc 0 T)) (ν := ν)
    (J := fun n => S.J f (reciprocalWidth n)) (j := S.L f) m₁ m₂ (h.active le_rfl) (h.budget le_rfl h.dis)
    (mul_nonneg hK hK) (fun n => S.measurable_J h.bound.2.1 (reciprocalWidth_pos n))
  refine (hlim ?_).2
  filter_upwards [h.slice le_rfl] with x hs
  intro _ _
  have hf := h.bound.2.2.1 x.1 hs.1
  have hw := S.weight x.2
  have hU := family_slice S.measU x
  have hFi := binary_integrable hf.2.2.1
  have hFm := binary_measurable hf.1
  have hFn := binary_nonneg hf.2.1
  have hr := (rho_cs hw h0 hρ hρ' hf (wide_bound h0 h1 hf hs.2.1).1 hU hs.2.2.1).1
  exact width_result hw h0 h1 hK (fun δ hd hd' V hV hAV => (hT₁ _ hw δ hd hd' _ hFi hFm hFn (binary_even _) (S.R x.2)).2 V hV hAV)
    (fun δ hd hd' => (hT₁ _ hw δ hd hd' _ hFi hFm hFn (binary_even _) (S.R x.2)).1) hFi hFm hFn (binary_even _) hU hs.2.2.1
    (Or.inr hs.2.2.2) (fun s hs' => outer_int hU hρ hr hs') reciprocalWidth_pos reciprocalWidth_le reciprocalWidth_limit

/-- The change of the entropy is the work of the current. -/
theorem entropy_hard (hT : Turns γ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (h : Track S f T ρ) {G : Set ℝ}
    (hG : ∀ᵐ r ∂volume.restrict (Icc 0 T), r ∈ G) (hG0 : 0 ∈ G) (hGT : T ∈ G)
    (hc : ∀ r ∈ G, 0 < r → r ≤ T → S.pairTested f 0 r) (he : EntropyFinite (f 0)) (he' : EntropyFinite (f T)) :
    entropy (f T) - entropy (f 0) = (∫ τ in Ioc 0 T, ∫ r, S.L f (τ,r) ∂ν) / 4 := by
  have hT0 := h.bound.1
  have h₁ := (recover_entropy (h.bound.2.2.1 T ⟨hT0.le,le_rfl⟩) reciprocalWidth_pos reciprocalWidth_le reciprocalWidth_limit).1 he'
  have h₂ := (recover_entropy (h.bound.2.2.1 0 ⟨le_rfl,hT0.le⟩) reciprocalWidth_pos reciprocalWidth_le reciprocalWidth_limit).1 he
  have hl := ((width_hard hT h0 h1 hρ hρ' h).2).div_const 4
  refine tendsto_nhds_unique (h₁.sub h₂) (hl.congr fun n => ?_)
  exact (identity_hard hT h0 h1 hρ hρ' h hG hG0 hGT hc (reciprocalWidth_pos n) (reciprocalWidth_le n)).symm

end

end Kinetic.NoCut.Link
end
