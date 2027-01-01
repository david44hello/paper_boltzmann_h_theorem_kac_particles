module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.ChainPrintedLift

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed
open NoCut NoCut.Link Weak

/-! Lemma 14.2 and the two conclusions after it, for the curves of Section 14. -/

/-- The function `b`, or the one with the two outgoing directions added, lies between two multiples of a
function `b₀` that does not increase, with the constant `B`. This is the constant `C_b` of the paper. -/
def Compared (B : ℝ) (b : ℝ → ℝ) : Prop :=
  1 ≤ B ∧ ∃ c, (c = b ∨ c = folded b) ∧ ∃ b₀ : ℝ → ℝ, AntitoneOn b₀ (Ioo 0 Real.pi) ∧ angularMoment b₀ 2 < ⊤ ∧
    ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b₀ θ ∧ b₀ θ / B ≤ c θ ∧ c θ ≤ B * b₀ θ

theorem compared_of_angular {b : ℝ → ℝ} (h : Angular b) : ∃ B, Compared B b := by
  rcases h.2.2 with ⟨b₀,B,hB,ha,hm,hc⟩ | ⟨b₀,B,hB,ha,hm,hc⟩
  · exact ⟨B,hB,b,Or.inl rfl,b₀,ha,hm,hc⟩
  · exact ⟨B,hB,folded b,Or.inr rfl,b₀,ha,hm,hc⟩

section
variable {c : ℝ → ℝ}

/-- The integrand `U_δ log (F_δ^R / F_δ)` for one rotation, where `U = w_R (F - F^R)`. -/
def turnTerm (A : AngleFactor c) (γ δ : ℝ) (r : Spin) (u : Density) (z : Pair) : ℝ :=
  smoothFlux δ (turnFlux A γ r u) z.1 z.2 *
    Real.log (binaryDensity (smooth δ u) (turn (spin r) z) / binaryDensity (smooth δ u) z)

def turnWork (A : AngleFactor c) (γ δ : ℝ) (r : Spin) (u : Density) : ℝ := ∫ z, turnTerm A γ δ r u z

theorem turnTerm_eq (A : AngleFactor c) (γ : ℝ) {δ : ℝ} (hd : 0 < δ) (r : Spin) (u : Density) :
    turnTerm A γ δ r u = smoothedPairing δ (spin r) (binaryDensity u) (turnFlux A γ r u) := by
  funext z
  unfold turnTerm
  rw [binary_smoothing hd]
  rfl

/-- The identity at a fixed width, with the absolute convergence of all integrals. -/
structure WidthIdentity (A : AngleFactor c) (μ : Measure ℝ) (γ : ℝ) (X : ℝ → Kac.Cloud) (s t δ : ℝ) : Prop where
  inner : ∀ᵐ x ∂(volume.restrict (Ioc s t)).prod (spinLaw μ), Integrable (turnTerm A γ δ x.2 (Kac.dens (X x.1)))
  outer : Integrable (fun x : ℝ × Spin => turnWork A γ δ x.2 (Kac.dens (X x.1))) ((volume.restrict (Ioc s t)).prod (spinLaw μ))
  identity : entropy (smooth δ (Kac.dens (X t))) - entropy (smooth δ (Kac.dens (X s))) =
    (∫ τ in Ioc s t, ∫ r, turnWork A γ δ r (Kac.dens (X τ)) ∂spinLaw μ) / 4
end

/-- Lemma 14.2. The measure on the rotations belongs to the comparison function, and the weight is `|k|^γ h`. -/
def FixedWidth : Prop :=
  ∀ γ b, Steep γ b → ∀ c, c = b ∨ c = folded b → ∀ (A : AngleFactor c) (μ : Measure ℝ), AngularMixture A.base μ →
    ∀ X s t, s < t → Trace γ b X s t → (X s : Measure Vel) ≪ volume → (X t : Measure Vel) ≪ volume →
      ∀ δ, 0 < δ → δ ≤ 1 → WidthIdentity A μ γ X s t δ

/-- The entropy at the scale `δ`, with a constant that depends only on the exponent and on `C_b`. -/
def ScaleBound : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 → ∀ B : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ b, Steep γ b → Compared B b →
    ∀ X s t, s < t → Trace γ b X s t → (X s : Measure Vel) ≪ volume → (X t : Measure Vel) ≪ volume → ∀ δ, 0 < δ → δ ≤ 1 →
      |entropy (smooth δ (Kac.dens (X t))) - entropy (smooth δ (Kac.dens (X s)))| ≤
        C * (∫⁻ τ in Ioc s t, productionB (power γ b) (Kac.dens (X τ))).toReal

/-- The H-theorem with equality between two times at which the entropy is finite. -/
def TraceEquality : Prop :=
  ∀ γ b, Steep γ b → ∀ X s t, s < t → Trace γ b X s t →
    (X s : Measure Vel) ≪ volume → EntropyFinite (Kac.dens (X s)) → (X t : Measure Vel) ≪ volume → EntropyFinite (Kac.dens (X t)) →
      entropy (Kac.dens (X t)) + (∫⁻ τ in Ioc s t, productionB (power γ b) (Kac.dens (X τ))).toReal = entropy (Kac.dens (X s))

/-! ### A shift of the time -/

theorem shift_preserves (s r : ℝ) :
    MeasurePreserving (fun τ => s + τ) (volume.restrict (Ioc 0 r)) (volume.restrict (Ioc s (s+r))) := by
  have := (measurePreserving_add_left (volume : Measure ℝ) s).restrict_preimage (measurableSet_Ioc (a := s) (b := s+r))
  rwa [show (fun τ => s + τ) ⁻¹' Ioc s (s+r) = Ioc 0 r by ext τ; simp] at this

theorem shift_trace {γ : ℝ} {b : ℝ → ℝ} {X : ℝ → Kac.Cloud} {s t : ℝ} (h : Trace γ b X s t) :
    Trace γ b (fun τ => X (s+τ)) 0 (t-s) := by
  have hst : s + (t-s) = t := by ring
  have hemb : MeasurableEmbedding fun τ : ℝ => s + τ := measurableEmbedding_addLeft s
  have hmp := shift_preserves s (t-s)
  rw [hst] at hmp
  obtain ⟨E,hE⟩ := h.heat
  refine ⟨h.meas.comp (measurable_const_add s),⟨E,fun τ hτ => hE _ ⟨by linarith [hτ.1],by linarith [hτ.2]⟩⟩,
    hmp.quasiMeasurePreserving.ae h.dens,?_,?_,fun φ hφ r hr hrt => ?_⟩
  · rw [hmp.lintegral_comp_emb hemb (fun τ => productionB (power γ b) (Kac.dens (X τ)))]; exact h.prod
  · rw [hmp.lintegral_comp_emb hemb (fun τ => gauge (2+γ) (X τ))]; exact h.mom
  · rw [(shift_preserves s r).integral_comp hemb (fun τ => pairingB γ b φ (Kac.dens (X τ))),add_zero]
    exact h.eqn φ hφ (s+r) (by linarith) (by linarith)

theorem shift_pairs {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [SFinite ν] (s r : ℝ) {E : Type*} [NormedAddCommGroup E] :
    (∀ {p : ℝ × Z → Prop}, (∀ᵐ x ∂(volume.restrict (Ioc 0 r)).prod ν, p (s+x.1,x.2)) → ∀ᵐ x ∂(volume.restrict (Ioc s (s+r))).prod ν, p x) ∧
    ∀ {g : ℝ × Z → E}, Integrable (fun x => g (s+x.1,x.2)) ((volume.restrict (Ioc 0 r)).prod ν) →
      Integrable g ((volume.restrict (Ioc s (s+r))).prod ν) := by
  have h := (shift_preserves s r).prod (MeasurePreserving.id ν)
  let e : ℝ × Z ≃ᵐ ℝ × Z := (MeasurableEquiv.addLeft s).prodCongr (MeasurableEquiv.refl Z)
  have he : MeasurableEmbedding (Prod.map (fun τ : ℝ => s + τ) (id : Z → Z)) := e.measurableEmbedding
  constructor
  · intro p hp
    rw [← h.map_eq]
    exact he.ae_map_iff.mpr hp
  · intro g hg
    rw [← h.map_eq]
    exact he.integrable_map_iff.mpr hg

/-! ### The proofs -/

theorem square_root {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^2 ≤ y * y) : x ≤ y := by
  nlinarith [sq_nonneg (x-y)]

/-- All conclusions from the time zero on. -/
theorem width_base {γ : ℝ} {b : ℝ → ℝ} (h : Steep γ b) {c : ℝ → ℝ} (hcb : c = b ∨ c = folded b) (A : AngleFactor c) {μ : Measure ℝ}
    (hm : AngularMixture A.base μ) {K : ℝ} (hK : 0 ≤ K)
    (hT : ∀ w : Vel → ℝ, PowerWeight (-γ) A.bound w → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ F : Pair → ℝ, Integrable F → Measurable F → (∀ z, 0 ≤ F z) → evenPair F → ∀ R : Vel ≃ₗᵢ[ℝ] Vel,
        rotD R w (pairSmoothed δ F) ≤ ENNReal.ofReal K * rotD R w F ∧
        ∀ U : Pair → ℝ, Measurable U → rotA R w F U < ⊤ →
          rotA R w (pairSmoothed δ F) (Function.uncurry (smoothFlux δ U)) ≤ ENNReal.ofReal K * rotA R w F U)
    {Y : ℝ → Kac.Cloud} {T : ℝ} (hT0 : 0 < T) (hY : Trace γ b Y 0 T)
    (h0 : (Y 0 : Measure Vel) ≪ volume) (h1 : (Y T : Measure Vel) ≪ volume) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    WidthIdentity A μ γ Y 0 T δ ∧ |entropy (smooth δ (Kac.dens (Y T))) - entropy (smooth δ (Kac.dens (Y 0)))| ≤
      K * (∫⁻ τ in Ioc 0 T, productionB (power γ b) (Kac.dens (Y τ))).toReal := by
  letI := hm.finite
  obtain ⟨f,hf,ρ,G,hρ,hρ',hf0,hfT,hfe,hTr,hG,hG0,hGT,hp,hDle⟩ := lifted h hcb A hm hT0 hY h0 h1
  let S := twist A hm γ f hf
  let ν := (volume.restrict (Ioc 0 T)).prod (spinLaw μ)
  have hid := identity_hard (turns_hard h.lo h.hi) h.lo h.hi hρ hρ' hTr hG hG0 hGT hp hd hd'
  have hfin : (∫⁻ τ in Ioc 0 T, ∫⁻ r, S.D f (τ,r) ∂spinLaw μ) < ⊤ := hTr.dis
  have hmD := (S.measurable_costs hf).2
  have hDi : Integrable (fun x => (S.D f x).toReal) ν := by
    refine integrable_toReal_of_lintegral_ne_top hmD.aemeasurable (ne_of_lt ?_)
    rw [lintegral_prod _ hmD.aemeasurable]; exact hfin
  have hs : ∀ᵐ x ∂ν, Integrable (turnTerm A γ δ x.2 (f x.1)) ∧ |turnWork A γ δ x.2 (f x.1)| ≤ K * (S.D f x).toReal := by
    filter_upwards [hTr.slice le_rfl] with x hx
    have hfx := hTr.bound.2.2.1 x.1 hx.1
    have hFi := binary_integrable hfx.2.2.1
    have hFm := binary_measurable hfx.1
    have hFn := binary_nonneg hfx.2.1
    have hw := S.weight x.2
    have ht := hT _ hw δ hd hd' _ hFi hFm hFn (binary_even _) (spin x.2)
    obtain ⟨a₁,a₂⟩ := smooth_bound (U := turnFlux A γ x.2 (f x.1)) hw hd (fun V hV hAV => ht.2 V hV hAV) ht.1 hK hFm hFn
      (family_slice S.measU x) hx.2.2.1 hx.2.2.2
    have hAD : rotA (spin x.2) (S.w x.2) (binaryDensity (f x.1)) (turnFlux A γ x.2 (f x.1)) =
      rotD (spin x.2) (S.w x.2) (binaryDensity (f x.1)) := twist_action A hm hf hfx.2.1
    rw [← turnTerm_eq A γ hd] at a₁ a₂
    refine ⟨a₁,abs_integral_le_integral_abs.trans (square_root (integral_nonneg fun _ => abs_nonneg _)
      (mul_nonneg hK ENNReal.toReal_nonneg) ?_)⟩
    rw [hAD] at a₂
    exact a₂
  have hJ (x : ℝ × Spin) : turnWork A γ δ x.2 (f x.1) = S.J f δ x := by
    unfold turnWork
    rw [turnTerm_eq A γ hd]
    rfl
  have hJi : Integrable (fun x : ℝ × Spin => turnWork A γ δ x.2 (f x.1)) ν := by
    refine (hDi.const_mul K).mono' ?_ (hs.mono fun x h => h.2)
    simp_rw [hJ]
    exact (S.measurable_J hf hd).aestronglyMeasurable
  have hfe' : ∀ᵐ x ∂ν, f x.1 = Kac.dens (Y x.1) := Measure.quasiMeasurePreserving_fst.ae hfe
  have hii : (∫ τ in Ioc 0 T, ∫ r, turnWork A γ δ r (Kac.dens (Y τ)) ∂spinLaw μ) = ∫ x, turnWork A γ δ x.2 (f x.1) ∂ν := by
    rw [integral_prod _ hJi]
    apply integral_congr_ae
    filter_upwards [hfe] with τ hτ
    simp only [hτ]
  have hid' : entropy (smooth δ (f T)) - entropy (smooth δ (f 0)) = (∫ x, turnWork A γ δ x.2 (f x.1) ∂ν) / 4 := by
    rw [hid,integral_prod _ hJi]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun τ => integral_congr_ae (ae_of_all _ fun r => (hJ (τ,r)).symm))
  rw [hf0,hfT] at hid'
  refine ⟨⟨?_,?_,by rw [hii]; exact hid'⟩,?_⟩
  · filter_upwards [hs,hfe'] with x h₁ h₂
    rw [← h₂]; exact h₁.1
  · exact hJi.congr (hfe'.mono fun x hx => by simp only [hx])
  · rw [hid',abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),div_le_iff₀ (by norm_num)]
    have b₁ : |∫ x, turnWork A γ δ x.2 (f x.1) ∂ν| ≤ ∫ x, K * (S.D f x).toReal ∂ν := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (hDi.const_mul K) (hs.mono fun x h => h.2)
    refine b₁.trans ?_
    have hmt : (∫⁻ x, S.D f x ∂ν) < ⊤ := by rw [lintegral_prod _ hmD.aemeasurable]; exact hfin
    rw [integral_const_mul,integral_toReal hmD.aemeasurable (ae_lt_top hmD hmt.ne),lintegral_prod _ hmD.aemeasurable]
    have b₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hY.prod.ne) hDle
    rw [ENNReal.toReal_mul] at b₂
    have b₃ : (ENNReal.toReal 4) = 4 := by norm_num
    rw [b₃] at b₂
    calc _ ≤ K * (4 * (∫⁻ τ in Ioc 0 T, productionB (power γ b) (Kac.dens (Y τ))).toReal) := mul_le_mul_of_nonneg_left b₂ hK
      _ = _ := by ring

theorem fixed_width : FixedWidth := by
  intro γ b h c hcb A μ hm X s t hst hX hXs hXt δ hd hd'
  letI := hm.finite
  obtain ⟨K,hK,hT,-⟩ := turns_hard h.lo h.hi A.bound
  have hts : s + (t-s) = t := by ring
  have h₀ : s + 0 = s := add_zero s
  obtain ⟨⟨h₁,h₂,h₃⟩,-⟩ := width_base h hcb A hm hK hT (sub_pos.mpr hst) (shift_trace hX) (by rw [h₀]; exact hXs) (by rw [hts]; exact hXt) hd hd'
  have hp := shift_pairs (spinLaw μ) s (t-s) (E := ℝ)
  rw [hts] at hp
  refine ⟨hp.1 (p := fun x => Integrable (turnTerm A γ δ x.2 (Kac.dens (X x.1)))) h₁,
    hp.2 (g := fun x => turnWork A γ δ x.2 (Kac.dens (X x.1))) h₂,?_⟩
  have hmp := shift_preserves s (t-s)
  rw [hts] at hmp
  rw [h₀,hts,hmp.integral_comp (measurableEmbedding_addLeft s) (fun τ => ∫ r, turnWork A γ δ r (Kac.dens (X τ)) ∂spinLaw μ)] at h₃
  exact h₃

/-- For each kernel of the class there are such a factor and such a measure on the rotations: `h` is the quotient
of the angular function and `b₀`, and `1` where `b₀` is zero, and the image of a unit vector under a random
rotation has the density `b₀` on the sphere. -/
theorem rotations_exist {b : ℝ → ℝ} (hb : Angular b) {B : ℝ} (h : Compared B b) :
    ∃ c, (c = b ∨ c = folded b) ∧ ∃ b₀ : ℝ → ℝ, AntitoneOn b₀ (Ioo 0 Real.pi) ∧ ∃ (A : AngleFactor c) (μ : Measure ℝ),
      AngularMixture A.base μ ∧ A.bound = B ∧ (∀ θ ∈ Ioo 0 Real.pi, A.base θ = b₀ θ) ∧
      (∀ θ ∈ Ioo 0 Real.pi, A.factor θ = if b₀ θ = 0 then 1 else c θ / b₀ θ) ∧
      ∀ e : Vel, ‖e‖ = 1 → ∀ G : Vel → ℝ≥0∞, Measurable G → (∫⁻ r, G (spin r e) ∂spinLaw μ) =
        ∫⁻ σ : Direction, ENNReal.ofReal (A.base (angle e σ)) * G σ.val ∂sphereLaw := by
  obtain ⟨hB1,c,hcb,b₀,ha,hmo,hc⟩ := h
  have hcm : Measurable c := by
    rcases hcb with e|e <;> rw [e]
    · exact hb.1
    · exact folded_meas hb.1
  obtain ⟨A,hAB,h₁,h₂⟩ := factor_with hB1 hcm ha hmo hc
  obtain ⟨μ,hm⟩ := A.good.mixture
  exact ⟨c,hcb,b₀,ha,A,μ,hm,hAB,h₁,h₂,fun e he G hG => hm.law he hG⟩

theorem scale_bound : ScaleBound := by
  intro γ hγ hγ' B
  obtain ⟨K,hK,hT,-⟩ := turns_hard hγ hγ' B
  refine ⟨K,hK,fun b h hB X s t hst hX hXs hXt δ hd hd' => ?_⟩
  obtain ⟨hB1,c,hcb,b₀,ha,hmo,hc⟩ := hB
  have hcm : Measurable c := by
    rcases hcb with e|e <;> rw [e]
    · exact h.ang.1
    · exact folded_meas h.ang.1
  obtain ⟨A,hAB,-,-⟩ := factor_with hB1 hcm ha hmo hc
  obtain ⟨μ,hm⟩ := A.good.mixture
  have hts : s + (t-s) = t := by ring
  have h₀ : s + 0 = s := add_zero s
  have h₁ := (width_base h hcb A hm hK (by rw [hAB]; exact hT) (sub_pos.mpr hst) (shift_trace hX) (by rw [h₀]; exact hXs)
    (by rw [hts]; exact hXt) hd hd').2
  have hmp := shift_preserves s (t-s)
  rw [hts] at hmp
  rw [h₀,hts,hmp.lintegral_comp_emb (measurableEmbedding_addLeft s) (fun τ => productionB (power γ b) (Kac.dens (X τ)))] at h₁
  exact h₁

theorem trace_equality : TraceEquality := by
  intro γ b h X s t hst hX hXs hEs hXt hEt
  have hts : s + (t-s) = t := by ring
  have h₀ : s + 0 = s := add_zero s
  have hY := shift_trace hX
  obtain ⟨E,hE⟩ := hY.heat
  have h₁ := chain_base h (turns_hard h.lo h.hi) hY.meas (sub_pos.mpr hst) hE hY.dens hY.prod hY.mom hY.eqn
    (by rw [h₀]; exact hXs) (by rw [h₀]; exact hEs) (by rw [hts]; exact hXt) (by rw [hts]; exact hEt)
  have hmp := shift_preserves s (t-s)
  rw [hts] at hmp
  rw [h₀,hts,hmp.lintegral_comp_emb (measurableEmbedding_addLeft s) (fun τ => productionB (power γ b) (Kac.dens (X τ)))] at h₁
  exact h₁

end Kinetic.Printed
end
