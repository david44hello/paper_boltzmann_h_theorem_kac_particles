module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutCurveCarry

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut
open Weak Kac Kac.Hard

variable {γ κ : ℝ} {b : ℝ → ℝ} {f₀ : Density}

/-- A property that holds for almost every state at each positive time holds on almost every curve at almost all times. -/
theorem curve_fubini {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} [SFinite ρ] {X : Ω → ℝ → Cloud} (hX : Measurable (Function.uncurry X))
    {Q : ℝ → ProbabilityMeasure Cloud} (hQ : ∀ t ≥ 0, ρ.map (fun ω => X ω t) = Q t) {S : Set Cloud} (hS : MeasurableSet S)
    (h : ∀ t > 0, ∀ᵐ μ : Cloud ∂(Q t : Measure Cloud), μ ∈ S) :
    ∀ᵐ ω ∂ρ, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), X ω t ∈ S := by
  rw [Measure.ae_ae_comm (hX hS)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h₁ := h t ht
  rw [← hQ t (le_of_lt ht)] at h₁
  exact (ae_map_iff (hX.comp measurable_prodMk_right).aemeasurable hS).mp h₁

/-- A bound in the mean gives a finite integral along almost every curve. -/
theorem curve_integral {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} [SFinite ρ] {X : Ω → ℝ → Cloud} (hX : Measurable (Function.uncurry X))
    {Q : ℝ → ProbabilityMeasure Cloud} (hQ : ∀ t ≥ 0, ρ.map (fun ω => X ω t) = Q t) {G : Cloud → ℝ≥0∞} (hG : Measurable G)
    {I : Set ℝ} (hI : MeasurableSet I) (hI0 : I ⊆ Ioi 0) :
    (∫⁻ ω, (∫⁻ t in I, G (X ω t)) ∂ρ) = ∫⁻ t in I, (∫⁻ μ, G μ ∂(Q t : Measure Cloud)) := by
  have hj : Measurable fun p : Ω × ℝ => G (X p.1 p.2) := hG.comp hX
  rw [lintegral_lintegral_swap hj.aemeasurable]
  refine setLIntegral_congr_fun hI fun t ht => ?_
  simp only [← hQ t (le_of_lt (hI0 ht))]
  exact (lintegral_map hG (hX.comp measurable_prodMk_right)).symm

/-- The gained moment on an interval away from the time zero. -/
theorem curve_gain {C : ℝ → ℝ} (hg : 0 < γ) {q s t : ℝ} (hq : 2 < q) (hs : 0 < s) (hst : s ≤ t) :
    gainBound γ C q t ≤ ENNReal.ofReal (|C q| * (1 + s ^ (-(q-2)/γ))) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have h₁ : t ^ (-(q-2)/γ) ≤ s ^ (-(q-2)/γ) :=
    Real.rpow_le_rpow_of_nonpos hs hst (div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le)
  have h₂ : 0 ≤ t ^ (-(q-2)/γ) := Real.rpow_nonneg (hs.le.trans hst) _
  exact mul_le_mul (le_abs_self _) (by linarith) (by linarith) (abs_nonneg _)

/-- The superposition step, with the conservation laws and the good times. The laws in the limit are carried by
candidates. -/
theorem carried_hard (sp : Superposition) (h : Steep γ b) (hc : HardChain γ b) : Carried γ b := by
  intro f₀ h0 C Q hQc μ₀ hμ₀ hQ0 hT hL
  obtain ⟨κ,hκ⟩ := soft_exists h
  obtain ⟨χ,hχ⟩ := exists_rich
  obtain ⟨K,β,hK,hβ0,hβ,hKl⟩ := curve_mean h hκ hT hL
  have hDm := production_cloud γ h.ang.1
  have hgm (p : ℝ) : Measurable (gauge p) := curve_gauge_meas p
  have hlow (t : ℝ) (ht : t > 0) := hT.dens t ht.le
  -- the velocities are integrable with a weight
  have hint (l : ℕ) : (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-t)) *
      ∫⁻ μ, ENNReal.ofReal |pairingB γ b (χ l) (Kac.dens μ)| ∂(Q t : Measure Cloud)) < ⊤ := by
    obtain ⟨A,hA,hj⟩ := curve_test_gap (hχ.test l)
    obtain ⟨L,_,hLf,hall⟩ := curve_pairing h hκ hA
    have h₁ : (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-t)) *
        ∫⁻ μ, ENNReal.ofReal |pairingB γ b (χ l) (Kac.dens μ)| ∂(Q t : Measure Cloud)) ≤
        ∫⁻ t in Ioi (0:ℝ), L * ((∫⁻ μ, productionB (power γ b) (Kac.dens μ) ∂(Q t : Measure Cloud)) +
          ENNReal.ofReal (Real.exp (-t)) * curveLoad K β t) := by
      refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
      have ht0 : (0:ℝ) < t := ht
      have he : ENNReal.ofReal (Real.exp (-t)) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by linarith))
      have h₂ : (∫⁻ μ, ENNReal.ofReal |pairingB γ b (χ l) (Kac.dens μ)| ∂(Q t : Measure Cloud)) ≤
          L * ((∫⁻ μ, productionB (power γ b) (Kac.dens μ) ∂(Q t : Measure Cloud)) + curveLoad K β t) := by
        calc _ ≤ ∫⁻ μ, L * (productionB (power γ b) (Kac.dens μ) + gauge (γ+κ) μ) ∂(Q t : Measure Cloud) := by
              refine lintegral_mono_ae ((hlow t ht0).mono fun μ hμ => ?_)
              obtain ⟨a₁,a₂,_⟩ := dens_state hμ.1 (hμ.2.trans_lt ENNReal.ofReal_lt_top)
              rw [curve_gauge_mom hμ.1]
              exact hall _ (test_measurable (hχ.test l)) hj _ a₁ a₂
          _ ≤ _ := by
              rw [lintegral_const_mul' _ _ hLf.ne,lintegral_add_left hDm]
              exact mul_le_mul_right (add_le_add le_rfl (hKl t ht0)) _
      calc _ ≤ ENNReal.ofReal (Real.exp (-t)) * (L * ((∫⁻ μ, productionB (power γ b) (Kac.dens μ) ∂(Q t : Measure Cloud)) + curveLoad K β t)) :=
            mul_le_mul_right h₂ _
        _ = L * (ENNReal.ofReal (Real.exp (-t)) * (∫⁻ μ, productionB (power γ b) (Kac.dens μ) ∂(Q t : Measure Cloud)) +
              ENNReal.ofReal (Real.exp (-t)) * curveLoad K β t) := by ring
        _ ≤ _ := mul_le_mul_right (add_le_add (mul_le_of_le_one_left (by positivity) he) le_rfl) _
    refine h₁.trans_lt ?_
    rw [lintegral_const_mul' _ _ hLf.ne,lintegral_add_right _ (by
      have := curveLoad_meas K β
      fun_prop)]
    exact ENNReal.mul_lt_top hLf (ENNReal.add_lt_top.mpr ⟨hT.prod,curveLoad_decay hK hβ0 hβ⟩)
  obtain ⟨Ω,mΩ,ρ,X,hρ,hX,hXl,hcur⟩ := random_curves sp hQc hQ0 (fun t ht => (hT.dens t ht).mono fun μ hμ => hμ.2) hχ.test hχ.near
    (q := fun l μ => pairingB γ b (χ l) (Kac.dens μ)) (fun l => curve_pairing_meas γ h.ang.1 (test_measurable (hχ.test l))) hint
    (fun m ψ hψ s t hs hst => hL.equation m ψ (fun i => χ i) hψ (fun i => hχ.test i) s t hs hst)
  refine ⟨Ω,mΩ,ρ,X,hρ,hX,hXl,?_⟩
  have hXt (t : ℝ) : Measurable fun ω => X ω t := hX.comp measurable_prodMk_right
  have hXo (ω : Ω) : Measurable (X ω) := hX.comp measurable_prodMk_left
  have hat {t : ℝ} (ht : 0 ≤ t) {p : Cloud → Prop} (hp : ∀ᵐ μ : Cloud ∂(Q t : Measure Cloud), p μ) : ∀ᵐ ω ∂ρ, p (X ω t) := by
    rw [← hXl t ht] at hp
    exact ae_of_ae_map (hXt t).aemeasurable hp
  obtain ⟨u,θ,hθ,eg,hga,-,-⟩ := associated_state h0
  have h₁ : ∀ᵐ ω ∂ρ, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), (X ω t : Measure Vel) ≪ volume :=
    curve_fubini hX hXl smooth_set fun t ht => (hlow t ht).mono fun μ hμ => hμ.1
  have h₂ : ∀ᵐ ω ∂ρ, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), (∫⁻ v, relativePoint (Kac.dens (X ω t) v) (associated f₀ v)) < ⊤ := by
    have hm := curve_relative_meas (associated f₀) hga.1
    obtain ⟨c,hc'⟩ := hT.rich
    exact curve_fubini hX hXl (S := {μ | (∫⁻ v, relativePoint (Kac.dens μ v) (associated f₀ v)) < ⊤}) (hm measurableSet_Iio)
      fun t ht => ae_lt_top hm ((hc' t (le_of_lt ht)).trans_lt ENNReal.ofReal_lt_top).ne
  have h₃ : ∀ᵐ ω ∂ρ, (∫⁻ t in Ioi (0:ℝ), productionB (power γ b) (Kac.dens (X ω t))) < ⊤ := by
    have hgj : Measurable fun p : Ω × ℝ => productionB (power γ b) (Kac.dens (X p.1 p.2)) := hDm.comp hX
    refine ae_lt_top hgj.lintegral_prod_right' ?_
    have := curve_integral hX hXl hDm measurableSet_Ioi le_rfl
    exact (lt_of_eq_of_lt this hT.prod).ne
  have hfinite {p : ℝ} {I : Set ℝ} (hI : MeasurableSet I) (hI0 : I ⊆ Ioi 0)
      (hb' : (∫⁻ t in I, (∫⁻ μ, gauge p μ ∂(Q t : Measure Cloud))) < ⊤) : ∀ᵐ ω ∂ρ, (∫⁻ t in I, gauge p (X ω t)) < ⊤ := by
    have hgj : Measurable fun q : Ω × ℝ => gauge p (X q.1 q.2) := (hgm p).comp hX
    refine ae_lt_top hgj.lintegral_prod_right' ?_
    have := curve_integral hX hXl (hgm p) hI hI0
    exact (lt_of_eq_of_lt this hb').ne
  have h₄ : ∀ᵐ ω ∂ρ, ∀ N : ℕ, (∫⁻ t in Ioc (0:ℝ) N, gauge (γ+κ) (X ω t)) < ⊤ :=
    ae_all_iff.mpr fun N => hfinite measurableSet_Ioc (fun _ ht => ht.1)
      ((setLIntegral_mono' measurableSet_Ioc fun t ht => hKl t ht.1).trans_lt (curveLoad_part hK hβ N))
  have h₅ : ∀ᵐ ω ∂ρ, 0 < γ → ∀ q m N : ℕ, (∫⁻ t in Ioc (((m:ℝ)+1)⁻¹) N, gauge ((q+3 : ℕ) : ℝ) (X ω t)) < ⊤ := by
    by_cases hg : 0 < γ
    · refine (ae_all_iff.mpr fun q => ae_all_iff.mpr fun m => ae_all_iff.mpr fun N => ?_).mono fun ω a _ => a
      have hm0 : (0:ℝ) < ((m:ℝ)+1)⁻¹ := by positivity
      have hq : (2:ℝ) < ((q+3 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg q : (0:ℝ) ≤ q)]
      refine hfinite measurableSet_Ioc (fun _ ht => hm0.trans ht.1) ?_
      refine (setLIntegral_mono' measurableSet_Ioc fun t ht => (hL.gain hg _ hq t (hm0.trans ht.1)).trans (curve_gain hg hq hm0 ht.1.le)).trans_lt ?_
      rw [setLIntegral_const,Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    · exact ae_of_all _ fun ω a => absurd a hg
  have h₆ : ∀ᵐ ω ∂ρ, 0 < γ → ∃ A : ℝ, ∃ᶠ i : ℕ in atTop, (∫⁻ τ in Ioc (i:ℝ) (i+1), gauge 3 (X ω τ)) ≤ ENNReal.ofReal A := by
    by_cases hg : 0 < γ
    · let F (i : ℕ) (ω : Ω) := ∫⁻ τ in Ioc (i:ℝ) (i+1), gauge 3 (X ω τ)
      have hgj : Measurable fun q : Ω × ℝ => gauge 3 (X q.1 q.2) := (hgm 3).comp hX
      have hFm (i) : Measurable (F i) := hgj.lintegral_prod_right'
      let G := ENNReal.ofReal (|C 3| * (1 + (1:ℝ) ^ (-(3-2)/γ)))
      have hFb : ∀ᶠ i : ℕ in atTop, (∫⁻ ω, F i ω ∂ρ) ≤ G := by
        filter_upwards [eventually_ge_atTop 1] with i hi
        have hi1 : (1:ℝ) ≤ i := by exact_mod_cast hi
        have e := curve_integral hX hXl (hgm 3) (measurableSet_Ioc (a := (i:ℝ)) (b := i+1)) fun t ht => (show (0:ℝ) < t by linarith [ht.1])
        change (∫⁻ ω, (∫⁻ τ in Ioc (i:ℝ) (i+1), gauge 3 (X ω τ)) ∂ρ) ≤ G
        rw [e]
        refine (setLIntegral_mono' measurableSet_Ioc fun t ht => (hL.gain hg 3 (by norm_num) t (by linarith [ht.1])).trans
          (curve_gain hg (by norm_num) zero_lt_one (by linarith [ht.1]))).trans (le_of_eq ?_)
        rw [setLIntegral_const,Real.volume_Ioc]
        simp [G]
      have hlim : (∫⁻ ω, liminf (fun i => F i ω) atTop ∂ρ) < ⊤ := by
        refine (lintegral_liminf_le hFm).trans_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top : G < ⊤))
        exact liminf_le_of_frequently_le' hFb.frequently
      filter_upwards [ae_lt_top (Measurable.liminf hFm) hlim.ne] with ω a _
      refine ⟨(liminf (fun i => F i ω) atTop).toReal + 1,?_⟩
      have a₁ : liminf (fun i => F i ω) atTop < ENNReal.ofReal ((liminf (fun i => F i ω) atTop).toReal + 1) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,ENNReal.ofReal_toReal a.ne,ENNReal.ofReal_one]
        exact ENNReal.lt_add_right a.ne one_ne_zero
      exact (frequently_lt_of_liminf_lt (by isBoundedDefault) a₁).mono fun i hi => hi.le
    · exact ae_of_all _ fun ω a => absurd a hg
  have h₇ : ∀ᵐ ω ∂ρ, 0 < γ → (∫ v, v ∂(X ω 1 : Measure Vel)) = momentum f₀ := by
    filter_upwards [hat zero_le_one (hL.still 1 zero_le_one)] with ω a _ using a
  have h₈ : ∀ᵐ ω ∂ρ, 0 < γ → warmth (X ω 1) = ENNReal.ofReal (energy f₀) := by
    by_cases hg : 0 < γ
    · filter_upwards [hat zero_le_one (hL.warm hg 1 zero_lt_one)] with ω a _ using a
    · exact ae_of_all _ fun ω a => absurd a hg
  filter_upwards [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,hcur] with ω a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉
  obtain ⟨b₀,b₁,b₂⟩ := a₉
  have hload (S : ℝ) (_ : S > 0) : (∫⁻ t in Ioc 0 S, gauge (γ+κ) (X ω t)) < ⊤ := by
    obtain ⟨N,hN⟩ := exists_nat_ge S
    exact (lintegral_mono_set (Ioc_subset_Ioc le_rfl hN)).trans_lt (a₄ N)
  have T : Trail γ κ b f₀ (X ω) := by
    refine ⟨hXo ω,by rw [b₀,hμ₀],b₁,a₁,?_,a₃,hload,curve_tests h hκ hχ (hXo ω) b₁ a₁ a₃ hload b₂,a₇,a₈,fun hg q s t hs hst => ?_,a₆⟩
    · filter_upwards [a₁,a₂,ae_restrict_mem measurableSet_Ioi] with t c₁ c₂ ht
      obtain ⟨d₁,d₂,_⟩ := dens_state c₁ ((b₁ t (le_of_lt ht)).trans_lt ENNReal.ofReal_lt_top)
      rw [eg] at c₂
      exact curve_finite hθ d₁ d₂ c₂
    · obtain ⟨m,hm⟩ := exists_nat_ge (s⁻¹)
      obtain ⟨N,hN⟩ := exists_nat_ge t
      have hm' : ((m:ℝ)+1)⁻¹ ≤ s := by
        rw [inv_le_comm₀ (by positivity) hs]
        linarith
      have hsub : Ioc s t ⊆ Ioc (((m:ℝ)+1)⁻¹) N := Ioc_subset_Ioc hm' hN
      refine (lintegral_mono fun τ => curve_gauge_le (p := (q:ℝ)) (q := ((q+3 : ℕ) : ℝ)) (Nat.cast_nonneg q) (by push_cast; linarith) (X ω τ)).trans_lt ?_
      rw [lintegral_add_left measurable_const,setLIntegral_const,one_mul,Real.volume_Ioc]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,(lintegral_mono_set hsub).trans_lt (a₅ hg q m N)⟩
  exact T.candidate h hκ hc h0

end Kinetic.NoCut
end
