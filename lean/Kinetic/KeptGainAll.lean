module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KeptGain

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Hard.Gain
open Weak

/-! All moments of the conservative solutions are bounded at positive times. -/

variable {γ : ℝ} {b : ℝ → ℝ} {f₀ : Density} {f : Path} {E a c₀ C₀ L : ℝ} {g : Density} {ρ : ℝ}

/-- The flux of the fast particles decays like a power, in each time interval away from the time zero. -/
def Thin (γ : ℝ) (b : ℝ → ℝ) (E a : ℝ) : Prop := ∀ ℓ' ℓ : ℝ, 0 < ℓ' → ℓ' < ℓ → ∃ C ≥ (0:ℝ), ∃ r₀ > (0:ℝ),
  ∀ f, Stream γ b E f → ∀ t ≥ ℓ, ∀ r ≥ r₀, (∫ τ in Ioc (t-ℓ') t, far γ (f τ) r) ≤ C*r^(-a)

theorem thin_one (hh : Kinetic.Hard γ b) (hr : Rates γ b c₀ C₀ L) (hE : 0 ≤ E) : Thin γ b E 1 := by
  have hL := hr.big
  have hc := hr.pos
  have hC := hr.nn
  intro ℓ' ℓ h₁ h₂
  refine ⟨L/c₀*(E + C₀*E*(ℓ'*(1+E))),by positivity,L*(4*(2*E+1)),by positivity,fun f hf t ht r hr' => ?_⟩
  exact hf.first hh hr (by linarith) (by linarith) (by linarith) hr'

/-- The energy above a level, and the flux, from the decay in an earlier time interval. -/
theorem improve (hh : Kinetic.Hard γ b) (hr : Rates γ b c₀ C₀ L) (hE : 0 ≤ E) (hγ : 0 < γ) (ha : 1 ≤ a) (hT : Thin γ b E a)
    {ℓ' ℓ : ℝ} (h₁ : 0 < ℓ') (h₂ : ℓ' < ℓ) : ∃ C₁ ≥ (0:ℝ), ∃ ρ₁ ≥ (1:ℝ), ∀ f, Stream γ b E f → ∀ t ≥ ℓ, ∀ ρ ≥ ρ₁,
      brim ρ (f t) + c₀*ρ*(∫ τ in Ioc (t-ℓ') t, far γ (f τ) (L*ρ)) ≤ C₁*ρ^(1-γ/2-a) := by
  have hc := hr.pos
  have hC₀ := hr.nn
  let ℓ₁ := (ℓ+ℓ')/2
  have hℓ₁ : ℓ' < ℓ₁ := by simp only [ℓ₁]; linarith
  have hℓ₂ : ℓ₁ < ℓ := by simp only [ℓ₁]; linarith
  let δ := ℓ₁-ℓ'
  have hδ : 0 < δ := sub_pos.mpr hℓ₁
  obtain ⟨C,hC,r₀,hr₀,hfar⟩ := hT ℓ₁ ℓ (h₁.trans hℓ₁) hℓ₂
  have hda : 1-γ/2 < a := by linarith
  let K := C*dyadic a (1-γ/2)
  have hK : 0 ≤ K := mul_nonneg hC (dyadic_nn hda)
  refine ⟨K/δ + C₀*E*(C*(2:ℝ)^a),by positivity,max (4*(2*E+1)) (max (2*r₀) 1),(le_max_right _ _).trans (le_max_right _ _),
    fun f hf t ht ρ hρ => ?_⟩
  have hρ₁ : 4*(2*E+1) ≤ ρ := (le_max_left _ _).trans hρ
  have hρ₂ : 2*r₀ ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hρ
  have hρ₃ : 1 ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hρ
  have hρ0 : 0 < ρ := by linarith
  have hs : 0 ≤ t-ℓ₁ := by linarith
  let W := brim ρ (f t) + c₀*ρ*(∫ τ in Ioc (t-ℓ') t, far γ (f τ) (L*ρ))
  let D := C₀*E*∫ τ in Ioc (t-ℓ₁) t, far γ (f τ) (ρ/2)
  have hfn (r : ℝ) {x : ℝ} (hx : 0 ≤ x) : ∀ᵐ τ ∂volume.restrict (Ioc x t), 0 ≤ far γ (f τ) r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ using far_nn (hf.adm τ (hx.trans hτ.1.le)) r
  have hW (τ : ℝ) (hτ : τ ∈ Ioc (t-ℓ₁) (t-ℓ')) : W - D ≤ brim ρ (f τ) := by
    have hτ0 : 0 ≤ τ := hs.trans hτ.1.le
    have k₁ := hf.step hh hr hτ0 (by linarith [hτ.2] : τ ≤ t) hρ₁
    have k₂ : (∫ τ in Ioc (t-ℓ') t, far γ (f τ) (L*ρ)) ≤ ∫ s in Ioc τ t, far γ (f s) (L*ρ) :=
      setIntegral_mono_set (hf.far_on hh hτ0 _) (hfn _ hτ0) (ae_of_all _ fun x hx => Ioc_subset_Ioc_left hτ.2 hx)
    have k₃ : (∫ s in Ioc τ t, far γ (f s) (ρ/2)) ≤ ∫ τ in Ioc (t-ℓ₁) t, far γ (f τ) (ρ/2) :=
      setIntegral_mono_set (hf.far_on hh hs _) (hfn _ hs) (ae_of_all _ fun x hx => Ioc_subset_Ioc_left hτ.1.le hx)
    have k₄ := mul_le_mul_of_nonneg_left k₂ (by positivity : 0 ≤ c₀*ρ)
    have k₅ := mul_le_mul_of_nonneg_left k₃ (by positivity : 0 ≤ C₀*E)
    simp only [W,D]
    linarith
  have hmean : (W-D)*δ ≤ K*ρ^(1-γ/2-a) := by
    have k₁ := energy_time hh hf hs hda hC hr₀ (fun r hr' => hfar f hf t ht r hr') (by linarith : r₀ ≤ ρ)
    have k₂ : ENNReal.ofReal ((W-D)*δ) ≤ ∫⁻ τ in Ioc (t-ℓ₁) t, ENNReal.ofReal (brim ρ (f τ)) := by
      calc ENNReal.ofReal ((W-D)*δ) = ∫⁻ _ in Ioc (t-ℓ₁) (t-ℓ'), ENNReal.ofReal (W-D) := by
            rw [setLIntegral_const,Real.volume_Ioc,show t-ℓ'-(t-ℓ₁) = δ by simp only [δ]; ring,ENNReal.ofReal_mul' hδ.le]
        _ ≤ ∫⁻ τ in Ioc (t-ℓ₁) (t-ℓ'), ENNReal.ofReal (brim ρ (f τ)) :=
            setLIntegral_mono' measurableSet_Ioc fun τ hτ => ENNReal.ofReal_le_ofReal (hW τ hτ)
        _ ≤ _ := lintegral_mono_set (Ioc_subset_Ioc_right (by linarith))
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (k₂.trans k₁)
  have hD : D ≤ C₀*E*(C*(2:ℝ)^a)*ρ^(1-γ/2-a) := by
    have k₁ := hfar f hf t ht (ρ/2) (by linarith)
    have k₂ : (ρ/2)^(-a) = (2:ℝ)^a*ρ^(-a) := by
      rw [Real.div_rpow hρ0.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul,mul_comm]
    have k₃ : ρ^(-a) ≤ ρ^(1-γ/2-a) := Real.rpow_le_rpow_of_exponent_le hρ₃ (by linarith [hh.2.1])
    rw [k₂] at k₁
    have k₄ : C*((2:ℝ)^a*ρ^(-a)) ≤ C*(2:ℝ)^a*ρ^(1-γ/2-a) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left k₃ (by positivity)
    have := mul_le_mul_of_nonneg_left (k₁.trans k₄) (by positivity : 0 ≤ C₀*E)
    simp only [D]
    linarith
  have h₃ : W-D ≤ K/δ*ρ^(1-γ/2-a) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
    exact hmean
  change W ≤ _
  rw [add_mul]
  linarith

theorem thin_step (hh : Kinetic.Hard γ b) (hr : Rates γ b c₀ C₀ L) (hE : 0 ≤ E) (hγ : 0 < γ) (ha : 1 ≤ a) (hT : Thin γ b E a) :
    Thin γ b E (a+γ/2) := by
  have hc := hr.pos
  have hL0 : 0 < L := by linarith [hr.big]
  intro ℓ' ℓ h₁ h₂
  obtain ⟨C₁,hC₁,ρ₁,hρ₁,h⟩ := improve hh hr hE hγ ha hT h₁ h₂
  refine ⟨C₁/c₀*L^(a+γ/2),by positivity,L*ρ₁,by positivity,fun f hf t ht r hr' => ?_⟩
  have hρ : ρ₁ ≤ r/L := (le_div_iff₀ hL0).mpr (by linarith)
  have hρ0 : 0 < r/L := by linarith
  have hr0 : 0 < r := by rwa [div_pos_iff_of_pos_right hL0] at hρ0
  have k₁ := h f hf t ht (r/L) hρ
  rw [mul_div_cancel₀ r hL0.ne'] at k₁
  have k₂ := brim_nn (ρ := r/L) (hf.adm t (by linarith))
  have k₃ : (r/L)^(1-γ/2-a) = (r/L) * (L^(a+γ/2)*r^(-(a+γ/2))) := by
    have e₁ : L^(a+γ/2)*r^(-(a+γ/2)) = (r/L)^(-(a+γ/2)) := by
      rw [Real.div_rpow hr0.le hL0.le,Real.rpow_neg hL0.le,div_inv_eq_mul,mul_comm]
    rw [e₁]
    conv_rhs => rw [← Real.rpow_one (r/L),← Real.rpow_mul hρ0.le,one_mul,← Real.rpow_add hρ0]
    congr 1
    ring
  rw [k₃] at k₁
  have k₄ : (r/L)*(c₀*(∫ τ in Ioc (t-ℓ') t, far γ (f τ) r)) ≤ (r/L)*(C₁*(L^(a+γ/2)*r^(-(a+γ/2)))) := by linarith
  have k₅ := le_of_mul_le_mul_left k₄ hρ0
  have e : C₁/c₀*L^(a+γ/2)*r^(-(a+γ/2)) = C₁*(L^(a+γ/2)*r^(-(a+γ/2)))/c₀ := by ring
  rw [e,le_div_iff₀ hc]
  linarith

theorem thin_all (hh : Kinetic.Hard γ b) (hr : Rates γ b c₀ C₀ L) (hE : 0 ≤ E) (hγ : 0 < γ) (n : ℕ) : Thin γ b E (1+n*(γ/2)) := by
  induction n with
  | zero => simpa using thin_one hh hr hE
  | succ n ih =>
    have h₁ : (1:ℝ) ≤ 1+n*(γ/2) := le_add_of_nonneg_right (by positivity)
    have := thin_step hh hr hE hγ h₁ ih
    rwa [show (1:ℝ)+n*(γ/2)+γ/2 = 1+(n+1:ℕ)*(γ/2) by push_cast; ring] at this

/-- Gain of moments, with bounds that depend only on the kernel and the energy. -/
theorem moments_kept : MomentsKept := by
  intro γ b hγ hh E' q t₀ ht₀
  let E := max E' 0
  have hE : 0 ≤ E := le_max_right _ _
  obtain ⟨c₀,C₀,L,hr⟩ := rates_of hh
  have hc := hr.pos
  have hL0 : 0 < L := by linarith [hr.big]
  obtain ⟨n,hn⟩ := exists_nat_gt ((q:ℝ)/2/(γ/2))
  rw [div_lt_iff₀ (by positivity)] at hn
  have hn1 : (1:ℝ) ≤ 1+n*(γ/2) := le_add_of_nonneg_right (by positivity)
  obtain ⟨C₁,hC₁,ρ₁,hρ₁,h⟩ := improve hh hr hE hγ hn1 (thin_all hh hr hE hγ n) (by linarith : 0 < t₀/2) (by linarith : t₀/2 < t₀)
  let α := ((n:ℝ)+1)*(γ/2)
  have hα : (q:ℝ)/2 < α := by simp only [α]; linarith
  let r₁ := 2*ρ₁
  have hr₁ : 1 ≤ r₁ := by simp only [r₁]; linarith
  let B := 2*C₁*(2:ℝ)^α
  let K := B*dyadic α ((q:ℝ)/2)*r₁^((q:ℝ)/2-α)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by positivity) (dyadic_nn hα)) (by positivity)
  refine ⟨r₁^((q:ℝ)/2) + K,fun f₀ h0 hE₀ f hf t ht => ?_⟩
  have hs := stream_of hh h0 (hE₀.trans (le_max_left _ _) : energy f₀ ≤ E) hf
  have ht0 : 0 ≤ t := by linarith
  have ha := hs.adm t ht0
  have hX : Measurable fun v : Vel => ‖v‖^2 := by fun_prop
  have hF : Measurable fun v => ENNReal.ofReal (‖v‖^2 * f t v) := (hX.mul ha.1).ennreal_ofReal
  have htail (r : ℝ) (hr' : r ≥ r₁) : (∫⁻ v in {v : Vel | r ≤ ‖v‖^2}, ENNReal.ofReal (‖v‖^2 * f t v)) ≤ ENNReal.ofReal (B*r^(-α)) := by
    have hρ : ρ₁ ≤ r/2 := by simp only [r₁] at hr'; linarith
    have hr0 : 0 < r := by linarith
    have k₁ := far_brim (ρ := r/2) ha (by linarith)
    rw [show 2*(r/2) = r by ring] at k₁
    refine k₁.trans (ENNReal.ofReal_le_ofReal ?_)
    have k₂ := h f hs t ht (r/2) hρ
    have k₃ : 0 ≤ ∫ τ in Ioc (t-t₀/2) t, far γ (f τ) (L*(r/2)) :=
      setIntegral_nonneg measurableSet_Ioc fun τ hτ => far_nn (hs.adm τ (by linarith [hτ.1])) _
    have k₄ : 0 ≤ c₀*(r/2)*∫ τ in Ioc (t-t₀/2) t, far γ (f τ) (L*(r/2)) := by positivity
    have k₅ : (r/2)^(1-γ/2-(1+n*(γ/2))) = (2:ℝ)^α*r^(-α) := by
      rw [show 1-γ/2-(1+n*(γ/2)) = -α by simp only [α]; ring,Real.div_rpow hr0.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
        div_inv_eq_mul,mul_comm]
    rw [k₅] at k₂
    simp only [B]
    linarith
  have hl := layer (μ := (volume : Measure Vel)) hX hF (by positivity : 0 ≤ (q:ℝ)/2) hα (by positivity : 0 ≤ B) (by linarith : 0 < r₁) htail (le_refl r₁)
  have hpow (v : Vel) : ‖v‖^q = (‖v‖^2)^((q:ℝ)/2) := by
    rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg v)]
    congr 1
    push_cast
    ring
  have hG : Measurable fun v : Vel => ENNReal.ofReal (r₁^((q:ℝ)/2) * f t v) := (ha.1.const_mul _).ennreal_ofReal
  calc (∫⁻ v, ENNReal.ofReal (‖v‖^q * f t v)) ≤ ∫⁻ v, (ENNReal.ofReal (r₁^((q:ℝ)/2) * f t v) +
        {v : Vel | r₁ ≤ ‖v‖^2}.indicator (fun v => ENNReal.ofReal ((‖v‖^2)^((q:ℝ)/2)) * ENNReal.ofReal (‖v‖^2 * f t v)) v) := by
        refine lintegral_mono fun v => ?_
        have hv := ha.2.1 v
        rw [hpow]
        by_cases hc' : r₁ ≤ ‖v‖^2
        · rw [indicator_of_mem (show v ∈ {v : Vel | r₁ ≤ ‖v‖^2} from hc'),← ENNReal.ofReal_mul (by positivity)]
          refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hv (hr₁.trans hc')) (by positivity)
        · refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (sq_nonneg _) (not_le.mp hc').le (by positivity)) hv
    _ = (∫⁻ v, ENNReal.ofReal (r₁^((q:ℝ)/2) * f t v)) + ∫⁻ v in {v : Vel | r₁ ≤ ‖v‖^2}, ENNReal.ofReal ((‖v‖^2)^((q:ℝ)/2)) * ENNReal.ofReal (‖v‖^2 * f t v) := by
        rw [lintegral_add_left hG,lintegral_indicator (fast_set r₁)]
    _ ≤ ENNReal.ofReal (r₁^((q:ℝ)/2)) + ENNReal.ofReal K := by
        refine add_le_add (le_of_eq ?_) hl
        rw [← ofReal_integral_eq_lintegral_ofReal (ha.2.2.1.const_mul _) (ae_of_all _ fun v => mul_nonneg (by positivity) (ha.2.1 v)),integral_const_mul]
        have : (∫ v, f t v) = 1 := hs.one t ht0
        rw [this,mul_one]
    _ = _ := (ENNReal.ofReal_add (by positivity) hK).symm

/-! ### The moment that the uniqueness needs -/

theorem split_time {G : ℝ × Vel → ℝ≥0∞} (hG : Measurable G) (x y r : ℝ) :
    (∫⁻ p in {p : ℝ × Vel | r ≤ ‖p.2‖^2}, G p ∂(volume.restrict (Ioc x y)).prod (volume : Measure Vel)) =
      ∫⁻ τ in Ioc x y, ∫⁻ v in {v : Vel | r ≤ ‖v‖^2}, G (τ,v) := by
  have hs : MeasurableSet {p : ℝ × Vel | r ≤ ‖p.2‖^2} := measurableSet_le measurable_const (by fun_prop)
  rw [← lintegral_indicator hs,lintegral_prod _ (hG.indicator hs).aemeasurable]
  refine lintegral_congr fun τ => ?_
  rw [← lintegral_indicator (fast_set r)]
  rfl

theorem far_lint (hh : Kinetic.Hard γ b) (hg : Admissible g) (r : ℝ) :
    (∫⁻ v in {v : Vel | r ≤ ‖v‖^2}, ENNReal.ofReal (‖v‖^γ * g v)) = ENNReal.ofReal (far γ g r) :=
  (ofReal_integral_eq_lintegral_ofReal (speed_int hh.1 hh.2.1 hg).integrableOn
    (ae_of_all _ fun v => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hg.2.1 v))).symm

/-- The moment of the order `2+γ` with the weight `√τ` is integrable from the time zero on. -/
theorem root_moment (hh : Kinetic.Hard γ b) (hγ : 0 < γ) (h : Stream γ b E f) {T : ℝ} (hT : 0 < T) :
    (∫⁻ τ in Ioc 0 T, ENNReal.ofReal (Real.sqrt τ) * ∫⁻ v, ENNReal.ofReal (‖v‖^2 * (‖v‖^γ * f τ v))) < ⊤ := by
  have hE := h.E_nn
  obtain ⟨c₀,C₀,L,hr⟩ := rates_of hh
  have hc := hr.pos
  have hC₀ := hr.nn
  have hL := hr.big
  have hL0 : 0 < L := by linarith
  let C := L/c₀*(E + C₀*E*(T*(1+E)))
  have hC : 0 ≤ C := by positivity
  let r₀ := L*(4*(2*E+1))
  have hr₀ : 0 < r₀ := by positivity
  have hfirst (r : ℝ) (hr' : r ≥ r₀) : (∫ τ in Ioc 0 T, far γ (f τ) r) ≤ C*r^(-(1:ℝ)) :=
    h.first hh hr le_rfl hT.le (by linarith) hr'
  have hfm (r : ℝ) : Measurable fun τ => ENNReal.ofReal (far γ (f τ) r) := (h.far_meas r).ennreal_ofReal
  have hfl (r : ℝ) {x : ℝ} (hx : 0 ≤ x) : (∫⁻ τ in Ioc x T, ENNReal.ofReal (far γ (f τ) r)) = ENNReal.ofReal (∫ τ in Ioc x T, far γ (f τ) r) :=
    (ofReal_integral_eq_lintegral_ofReal (h.far_on hh hx r) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ using far_nn (h.adm τ (hx.trans hτ.1.le)) r)).symm
  let K := C*dyadic 1 (1-γ/2)
  have hK : 0 ≤ K := mul_nonneg hC (dyadic_nn (by linarith))
  let C₂ := (K + C₀*E*(C*2)*T)/c₀
  have hC₂ : 0 ≤ C₂ := by positivity
  let ρ₁ := max (2*r₀) 1
  -- the weight `τ`
  have hlin (ρ : ℝ) (hρ : ρ ≥ ρ₁) : (∫⁻ τ in Ioc 0 T, ENNReal.ofReal τ * ENNReal.ofReal (far γ (f τ) (L*ρ))) ≤ ENNReal.ofReal (C₂*ρ^(-(1+γ/2))) := by
    have hρ₂ : 2*r₀ ≤ ρ := (le_max_left _ _).trans hρ
    have hρ₃ : 1 ≤ ρ := (le_max_right _ _).trans hρ
    have hρ0 : 0 < ρ := by linarith
    have hρ₁ : 4*(2*E+1) ≤ ρ := by
      have : 4*(2*E+1) ≤ r₀ := le_mul_of_one_le_left (by positivity) hL
      linarith
    let D := C₀*E*(C*2*ρ⁻¹)
    have hD : 0 ≤ D := by positivity
    have k₁ (τ : ℝ) (hτ : τ ∈ Ioc 0 T) : c₀*ρ*(∫ s in Ioc τ T, far γ (f s) (L*ρ)) ≤ brim ρ (f τ) + D := by
      have j₁ := h.step hh hr hτ.1.le hτ.2 hρ₁
      have j₂ := brim_nn (ρ := ρ) (h.adm T hT.le)
      have j₃ : (∫ s in Ioc τ T, far γ (f s) (ρ/2)) ≤ ∫ s in Ioc 0 T, far γ (f s) (ρ/2) :=
        setIntegral_mono_set (h.far_on hh le_rfl _) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using far_nn (h.adm s hs.1.le) _) (ae_of_all _ fun x hx => Ioc_subset_Ioc_left hτ.1.le hx)
      have j₄ := hfirst (ρ/2) (by linarith)
      have j₅ : C*(ρ/2)^(-(1:ℝ)) = C*2*ρ⁻¹ := by rw [Real.rpow_neg_one]; field_simp
      rw [j₅] at j₄
      have j₆ := mul_le_mul_of_nonneg_left (j₃.trans j₄) (by positivity : 0 ≤ C₀*E)
      simp only [D]
      linarith
    have k₂ : ENNReal.ofReal (c₀*ρ) * (∫⁻ τ in Ioc 0 T, ENNReal.ofReal τ * ENNReal.ofReal (far γ (f τ) (L*ρ))) ≤
        ENNReal.ofReal (K*ρ^(1-γ/2-1)) + ENNReal.ofReal (D*T) := by
      rw [← time_swap (hfm _),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have j₁ := energy_time hh h le_rfl (by linarith : 1-γ/2 < 1) hC hr₀ hfirst (by linarith : r₀ ≤ ρ)
      calc _ ≤ ∫⁻ τ in Ioc 0 T, (ENNReal.ofReal (brim ρ (f τ)) + ENNReal.ofReal D) := by
            refine setLIntegral_mono' measurableSet_Ioc fun τ hτ => ?_
            rw [hfl _ hτ.1.le,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (brim_nn (h.adm τ hτ.1.le)) hD]
            exact ENNReal.ofReal_le_ofReal (k₁ τ hτ)
        _ = (∫⁻ τ in Ioc 0 T, ENNReal.ofReal (brim ρ (f τ))) + ENNReal.ofReal (D*T) := by
            rw [lintegral_add_right _ measurable_const,setLIntegral_const,Real.volume_Ioc,sub_zero,ENNReal.ofReal_mul hD]
        _ ≤ _ := add_le_add j₁ le_rfl
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at k₂
    have k₃ : K*ρ^(1-γ/2-1) + D*T ≤ (c₀*ρ)*(C₂*ρ^(-(1+γ/2))) := by
      have e₁ : ρ^(-(1+γ/2)) = ρ⁻¹*ρ^(-(γ/2)) := by
        rw [← Real.rpow_neg_one,← Real.rpow_add hρ0]
        congr 1
        ring
      have e₂ : ρ^(1-γ/2-1) = ρ^(-(γ/2)) := by congr 1; ring
      have e₃ : ρ⁻¹ ≤ ρ^(-(γ/2)) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hρ₃ (by linarith [hh.2.1])
      have e₄ : (c₀*ρ)*(C₂*ρ^(-(1+γ/2))) = (K + C₀*E*(C*2)*T)*ρ^(-(γ/2)) := by
        rw [e₁]
        simp only [C₂]
        field_simp
      rw [e₄,e₂,add_mul]
      have := mul_le_mul_of_nonneg_left e₃ (by positivity : 0 ≤ C₀*E*(C*2)*T)
      simp only [D]
      linarith
    have k₄ := k₂.trans (ENNReal.ofReal_le_ofReal k₃)
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ c₀*ρ)] at k₄
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top).mp k₄
  -- the weight `√τ`
  let C₃ := (C + C₂*L^(1+γ/2))/2
  have hC₃ : 0 ≤ C₃ := by positivity
  let r₁ := max r₀ (L*ρ₁)
  have hr₁ : 0 < r₁ := hr₀.trans_le (le_max_left _ _)
  let F (p : ℝ × Vel) : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt p.1) * ENNReal.ofReal (‖p.2‖^γ * f p.1 p.2)
  have hF : Measurable F := (Real.continuous_sqrt.measurable.comp measurable_fst).ennreal_ofReal.mul h.flux_meas.ennreal_ofReal
  have hFr (r : ℝ) : (∫⁻ p in {p : ℝ × Vel | r ≤ ‖p.2‖^2}, F p ∂(volume.restrict (Ioc 0 T)).prod (volume : Measure Vel)) =
      ∫⁻ τ in Ioc 0 T, ENNReal.ofReal (Real.sqrt τ) * ENNReal.ofReal (far γ (f τ) r) := by
    rw [split_time hF]
    refine setLIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
    simp only [F]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,far_lint hh (h.adm τ hτ.1.le)]
  have htail (r : ℝ) (hr' : r ≥ r₁) : (∫⁻ p in {p : ℝ × Vel | r ≤ ‖p.2‖^2}, F p ∂(volume.restrict (Ioc 0 T)).prod (volume : Measure Vel)) ≤
      ENNReal.ofReal (C₃*r^(-(1+γ/4))) := by
    have hr0 : 0 < r := hr₁.trans_le hr'
    have hr₂ : r₀ ≤ r := (le_max_left _ _).trans hr'
    have hρ : ρ₁ ≤ r/L := (le_div_iff₀ hL0).mpr (by linarith [(le_max_right _ _).trans hr'])
    let l := r^(γ/4)
    have hl : 0 < l := Real.rpow_pos_of_pos hr0 _
    have k₁ := hlin (r/L) hρ
    rw [mul_div_cancel₀ r hL0.ne'] at k₁
    have k₂ := hfirst r hr₂
    rw [hFr]
    calc _ ≤ ∫⁻ τ in Ioc 0 T, (ENNReal.ofReal (l⁻¹/2) * ENNReal.ofReal (far γ (f τ) r) +
          ENNReal.ofReal (l/2) * (ENNReal.ofReal τ * ENNReal.ofReal (far γ (f τ) r))) := by
          refine setLIntegral_mono' measurableSet_Ioc fun τ hτ => ?_
          rw [← mul_assoc,← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ l/2),← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) hτ.1.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          have j₁ := Real.sq_sqrt hτ.1.le
          have j₂ := sq_nonneg (l*Real.sqrt τ - 1)
          have j₃ : 0 ≤ l⁻¹*(l*Real.sqrt τ - 1)^2 := by positivity
          have j₄ : l⁻¹*(l*Real.sqrt τ - 1)^2 = l*(Real.sqrt τ)^2 - 2*Real.sqrt τ + l⁻¹ := by field_simp; ring
          rw [j₄,j₁] at j₃
          linarith
      _ = ENNReal.ofReal (l⁻¹/2) * ENNReal.ofReal (∫ τ in Ioc 0 T, far γ (f τ) r) +
          ENNReal.ofReal (l/2) * ∫⁻ τ in Ioc 0 T, ENNReal.ofReal τ * ENNReal.ofReal (far γ (f τ) r) := by
          rw [lintegral_add_left ((hfm r).const_mul _),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hfl r le_rfl]
      _ ≤ ENNReal.ofReal (l⁻¹/2) * ENNReal.ofReal (C*r^(-(1:ℝ))) + ENNReal.ofReal (l/2) * ENNReal.ofReal (C₂*(r/L)^(-(1+γ/2))) :=
          add_le_add (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal k₂) (by positivity)) (mul_le_mul_of_nonneg_left k₁ (by positivity))
      _ = _ := by
          have hrL : 0 < r/L := by positivity
          rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          have e₁ : l⁻¹*r^(-(1:ℝ)) = r^(-(1+γ/4)) := by
            simp only [l]
            rw [← Real.rpow_neg hr0.le,← Real.rpow_add hr0]
            congr 1
            ring
          have e₂ : l*(r/L)^(-(1+γ/2)) = L^(1+γ/2)*r^(-(1+γ/4)) := by
            rw [Real.div_rpow hr0.le hL0.le,Real.rpow_neg hL0.le,div_inv_eq_mul]
            simp only [l]
            rw [← mul_assoc,← Real.rpow_add hr0,mul_comm]
            congr 2
            ring
          calc l⁻¹/2*(C*r^(-(1:ℝ))) + l/2*(C₂*(r/L)^(-(1+γ/2))) = (C*(l⁻¹*r^(-(1:ℝ))) + C₂*(l*(r/L)^(-(1+γ/2))))/2 := by ring
            _ = _ := by rw [e₁,e₂]; simp only [C₃]; ring
  have hX : Measurable fun p : ℝ × Vel => ‖p.2‖^2 := by fun_prop
  have hl := layer hX hF zero_le_one (by linarith : (1:ℝ) < 1+γ/4) hC₃ hr₁ htail (le_refl r₁)
  -- all velocities
  have hall : (∫⁻ p, F p ∂(volume.restrict (Ioc 0 T)).prod (volume : Measure Vel)) < ⊤ := by
    have e : (∫⁻ p, F p ∂(volume.restrict (Ioc 0 T)).prod (volume : Measure Vel)) =
        ∫⁻ p in {p : ℝ × Vel | (0:ℝ) ≤ ‖p.2‖^2}, F p ∂(volume.restrict (Ioc 0 T)).prod (volume : Measure Vel) := by
      have : {p : ℝ × Vel | (0:ℝ) ≤ ‖p.2‖^2} = univ := eq_univ_of_forall fun p => show (0:ℝ) ≤ ‖p.2‖^2 from sq_nonneg _
      rw [this,Measure.restrict_univ]
    rw [e,hFr]
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc (g := fun _ => ENNReal.ofReal (Real.sqrt T) * ENNReal.ofReal (1+E)) fun τ hτ => ?_) ?_
    · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hτ.2)) (ENNReal.ofReal_le_ofReal (h.far_bound hh hτ.1.le 0))
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) measure_Ioc_lt_top
  have hG : Measurable fun p : ℝ × Vel => ENNReal.ofReal (‖p.2‖^2) * F p := hX.ennreal_ofReal.mul hF
  have hle : (∫⁻ p, ENNReal.ofReal (‖p.2‖^2) * F p ∂(volume.restrict (Ioc 0 T)).prod (volume : Measure Vel)) < ⊤ := by
    have hs : MeasurableSet {p : ℝ × Vel | r₁ ≤ ‖p.2‖^2} := measurableSet_le measurable_const hX
    rw [← lintegral_add_compl _ hs]
    refine ENNReal.add_lt_top.mpr ⟨?_,?_⟩
    · simp only [Real.rpow_one] at hl
      exact hl.trans_lt ENNReal.ofReal_lt_top
    · refine lt_of_le_of_lt (setLIntegral_mono' hs.compl (g := fun p => ENNReal.ofReal r₁ * F p) fun p hp => ?_) ?_
      · exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (not_le.mp hp).le) (by positivity)
      · refine lt_of_le_of_lt (setLIntegral_le_lintegral _ _) ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hall
  rw [lintegral_prod _ hG.aemeasurable] at hle
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_) hle
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun v => ?_
  simp only [F]
  rw [ENNReal.ofReal_mul (sq_nonneg _)]
  ring

end Kinetic.Kac.Hard.Gain
end
