module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFreeRound
public import Kinetic.StabilityResult
public import Kinetic.GrazeRate

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Free
open Weak Rest

variable {M γ : ℝ} {κ : ℕ → ℝ} {b : ℝ → ℝ}

/-- An angular weight with the same production that stays above a positive number near zero. -/
theorem floor_rate (hb : Angular b) (h : 0 < angularMoment b 2) : ∃ b' : ℝ → ℝ, Angular b' ∧
    (∀ (γ : ℝ) (u : Density), Measurable u → productionB (power γ b') u = productionB (power γ b) u) ∧
    ∃ θ ∈ Ioo 0 Real.pi, ∃ m > 0, ∀ r ∈ Ioo 0 θ, m ≤ b' r := by
  have key {c : ℝ → ℝ} (hc : ComparableAngular c) {θ : ℝ} (ht : θ ∈ Ioo 0 Real.pi) (hp : 0 < c θ) :
      ∃ m > 0, ∀ r ∈ Ioo 0 θ, m ≤ c r := by
    obtain ⟨a,C,hC,hm,_,h⟩ := hc
    have hC' := zero_lt_one.trans_le hC
    have ha : 0 < a θ := pos_of_mul_pos_right (hp.trans_le (h θ ht).2.2) hC'.le
    refine ⟨a θ/C,div_pos ha hC',fun r hr => ?_⟩
    have hs : r ∈ Ioo 0 Real.pi := ⟨hr.1,hr.2.trans ht.2⟩
    exact (div_le_div_of_nonneg_right (hm hs ht hr.2.le) hC'.le).trans (h r hs).2.1
  obtain ⟨θ,ht,hp⟩ := positive_angle hb h
  rcases hb.2.2 with hc|hc
  · obtain ⟨m,hm,hl⟩ := key hc ht hp
    exact ⟨b,hb,fun _ _ _ => rfl,θ,ht,m,hm,hl⟩
  have he : ∃ s ∈ Ioo 0 Real.pi, 0 < folded b s := by
    have hk : Real.pi-θ ∈ Ioo 0 Real.pi := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    by_cases hu : θ ≤ Real.pi/2
    · exact ⟨θ,ht,by rw [folded,ite_eq_left hu]; exact add_pos_of_pos_of_nonneg hp (hb.2.1 _ hk)⟩
    · refine ⟨_,hk,?_⟩
      rw [folded,ite_eq_left (by linarith : Real.pi-θ ≤ Real.pi/2),sub_sub_cancel]
      exact add_pos_of_nonneg_of_pos (hb.2.1 _ hk) hp
  obtain ⟨s,hs,hf⟩ := he
  obtain ⟨m,hm,hl⟩ := key hc hs hf
  exact ⟨folded b,folded_angular hb hc,fun _ _ hu => folded_production hb hu,s,hs,m,hm,hl⟩

/-- The total change of the product in a collision. -/
def jolt (g : Density) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal |incoming g z - outgoing g z| ∂collisionLaw

/-- Collisions with a small turn. -/
def close (r : ℝ) : Set Collision := {z | ‖(unitDir z.1.2).val - z.2.val‖ < r}

theorem close_meas (r : ℝ) : MeasurableSet (close r) := by
  have h : Measurable (fun z : Collision => (unitDir z.1.2).val) :=
    measurable_subtype_coe.comp (unitDir_meas.comp (measurable_snd.comp measurable_fst))
  exact measurableSet_lt (h.sub (measurable_subtype_coe.comp measurable_snd)).norm measurable_const

theorem jolt_meas {g : Density} (hg : Measurable g) :
    Measurable (fun z => ENNReal.ofReal |incoming g z - outgoing g z|) :=
  ((incoming_meas hg).sub (outgoing_meas hg)).abs.ennreal_ofReal

/-- Small turns control all turns. -/
theorem jolt_near {r : ℝ} (hr : 0 < r) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ g : Density, Measurable g →
    jolt g ≤ C * ∫⁻ z in close r, ENNReal.ofReal |incoming g z - outgoing g z| ∂collisionLaw := by
  haveI := sphere_prob
  obtain ⟨C,hC,hs⟩ := sway_all hr
  refine ⟨C,hC,fun g hg => ?_⟩
  have hF : Measurable (fun p : Pair => pairValue g p.1 p.2) := by
    unfold Density at g
    unfold pairValue
    fun_prop
  let J (z : Collision) : ℝ≥0∞ := ENNReal.ofReal |incoming g z - outgoing g z|
  have hJ : Measurable J := jolt_meas hg
  let K := (close r).indicator J
  have hK : Measurable K := hJ.indicator (close_meas r)
  let φ (p : Pair) (σ : Direction) : ℝ := pairValue g p.1 (‖p.2‖ • σ.val)
  have hφ (p : Pair) : Measurable (φ p) := by
    have : Measurable (fun σ : Direction => (p.1,‖p.2‖ • σ.val)) := by fun_prop
    exact hF.comp this
  have hJe (p : Pair) (σ τ : Direction) : J ((p.1,‖p.2‖ • σ.val),τ) = ENNReal.ofReal |φ p σ - φ p τ| := by
    simp only [J,incoming,outgoing,φ,norm_direction_scaled]
  have h₁ : jolt g = ∫⁻ p : Pair, ∫⁻ σ, ∫⁻ τ, ENNReal.ofReal |φ p σ - φ p τ| ∂sphereLaw ∂sphereLaw := by
    rw [jolt,collisionLaw,lintegral_prod _ hJ.aemeasurable,
      ← polar_resample (fun p => ∫⁻ τ, J (p,τ) ∂sphereLaw) hJ.lintegral_prod_right']
    simp only [hJe]
  have h₂ : (∫⁻ z in close r, J z ∂collisionLaw) = ∫⁻ p : Pair, sway r (φ p) := by
    rw [← lintegral_indicator (close_meas r),collisionLaw,lintegral_prod _ hK.aemeasurable,
      ← polar_resample (fun p => ∫⁻ τ, K (p,τ) ∂sphereLaw) hK.lintegral_prod_right']
    refine lintegral_congr_ae ?_
    have hz : ∀ᵐ p : Pair, p.2 ≠ 0 := by
      have : ∀ᵐ k : Vel, k ≠ 0 := by simp [ae_iff]
      exact Measure.quasiMeasurePreserving_snd.ae this
    filter_upwards [hz] with p hp
    refine lintegral_congr fun σ => lintegral_congr fun τ => ?_
    have hc : ((p.1,‖p.2‖ • σ.val),τ) ∈ close r ↔
        (σ,τ) ∈ {x : Direction × Direction | ‖x.1.val - x.2.val‖ < r} := by
      simp only [close,mem_setOf_eq,scaled_unitDir (norm_pos_iff.mpr hp)]
    by_cases hm : ((p.1,‖p.2‖ • σ.val),τ) ∈ close r
    · simp only [K,indicator_of_mem hm,indicator_of_mem (hc.mp hm)]
      exact hJe p σ τ
    · simp only [K,indicator_of_notMem hm,indicator_of_notMem (fun h => hm (hc.mpr h))]
  have hsm : (∫⁻ p : Pair, C * sway r (φ p)) = C * ∫⁻ p : Pair, sway r (φ p) :=
    lintegral_const_mul' _ _ hC.ne
  change jolt g ≤ C * ∫⁻ z in close r, J z ∂collisionLaw
  rw [h₂,← hsm,h₁]
  exact lintegral_mono fun p => hs _ (hφ p)

theorem close_angle {θ : ℝ} (ht : θ ∈ Ioo 0 Real.pi) {z : Collision} (hk : z.1.2 ≠ 0)
    (hz : z ∈ close (Real.sqrt (2-2*Real.cos θ))) : angle z.1.2 z.2 < θ := by
  have hc : 0 ≤ 2-2*Real.cos θ := by linarith [Real.cos_le_one θ]
  have h₁ : ‖(unitDir z.1.2).val - z.2.val‖^2 < 2-2*Real.cos θ := by
    have := pow_lt_pow_left₀ (show ‖(unitDir z.1.2).val - z.2.val‖ < Real.sqrt (2-2*Real.cos θ) from hz)
      (norm_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt hc] at this
  rw [norm_sub_sq_real,unit_len,unit_len] at h₁
  have h₂ : inner ℝ (unitDir z.1.2).val z.2.val = inner ℝ z.1.2 z.2.val / ‖z.1.2‖ := by
    change inner ℝ (unitVel z.1.2) z.2.val = _
    rw [unitVel,if_neg hk,real_inner_smul_left]
    ring
  have h₃ : inner ℝ (unitDir z.1.2).val z.2.val ≤ 1 := by
    have := real_inner_le_norm (unitDir z.1.2).val z.2.val
    rwa [unit_len,unit_len,one_mul] at this
  rw [angle,← h₂]
  have h₄ := Real.arccos_lt_arccos (Real.neg_one_le_cos θ) (show Real.cos θ < _ by linarith) h₃
  rwa [Real.arccos_cos ht.1.le ht.2.le] at h₄

theorem out_total {u : Density} (hu : Measurable u) :
    (∫⁻ z, ENNReal.ofReal (outgoing u z) ∂collisionLaw) = ∫⁻ z, ENNReal.ofReal (incoming u z) ∂collisionLaw :=
  reverse_preserving.lintegral_comp (f := fun z => ENNReal.ofReal (incoming u z)) (incoming_meas hu).ennreal_ofReal

theorem slow_pairs (hκ : Tendsto κ atTop (𝓝 0)) (M : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∀ u, Tame M κ u →
    ∫ z : Pair, {z : Pair | ‖z.2‖ < ρ}.indicator (fun _ => (1:ℝ)) z * binaryDensity u z < ε := by
  have h := growing_uniform hκ M (Ψ := fun n z => {z : Pair | ‖z.2‖ < 1/((n:ℝ)+1)}.indicator (fun _ => (1:ℝ)) z)
    (fun n => measurable_const.indicator (measurableSet_lt measurable_snd.norm measurable_const))
    (fun n z => indicator_nonneg (fun _ _ => zero_le_one) _)
    (fun δ hδ => ⟨1,zero_le_one,fun n z => (indicator_le_self' (fun _ _ => zero_le_one) _).trans
      (by nlinarith [sq_nonneg ‖z.2‖])⟩) ?_ hε
  · obtain ⟨n,hn⟩ := h.exists
    exact ⟨1/((n:ℝ)+1),by positivity,hn⟩
  have hz : ∀ᵐ p : Pair, p.2 ≠ 0 := by
    have : ∀ᵐ k : Vel, k ≠ 0 := by simp [ae_iff]
    exact Measure.quasiMeasurePreserving_snd.ae this
  filter_upwards [hz] with z hz
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (norm_pos_iff.mpr hz)] with n hn
  rw [indicator_of_notMem]
  exact fun h => (lt_asymm hn h).elim

/-- A small production makes the change of the product small. -/
theorem still (hκ : Tendsto κ atTop (𝓝 0)) (hγ : 0 ≤ γ) (hb : Angular b) (ha : 0 < angularMoment b 2)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ u, Tame M κ u → productionB (power γ b) u ≤ ENNReal.ofReal δ →
      jolt u ≤ ENNReal.ofReal ε := by
  haveI := sphere_prob
  obtain ⟨b',hb',hpe,θ,ht,m,hm,hl⟩ := floor_rate hb ha
  have hcos : Real.cos θ < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ht.2.le ht.1
    rwa [Real.cos_zero] at this
  obtain ⟨C,hC,hj⟩ := jolt_near (r := Real.sqrt (2-2*Real.cos θ)) (Real.sqrt_pos.mpr (by linarith))
  let c := C.toReal + 1
  have hc : 0 < c := by positivity
  have hCc : C ≤ ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal hC.ne]
    exact ENNReal.ofReal_le_ofReal (by simp [c])
  obtain ⟨ρ,hρ,hslow⟩ := slow_pairs hκ M (show 0 < ε/(4*c) by positivity)
  let l := ρ^γ * m
  have hl0 : 0 < l := by positivity
  let Λ := (1/l) * (2*M^2+1)
  have hΛ : 0 < Λ := by positivity
  refine ⟨(ε/(2*c))^2/(4*Λ),by positivity,fun u hu hD => ?_⟩
  have humeas : Measurable u := hu.adm.1
  rw [← hpe γ u humeas] at hD
  let A (z : Collision) := diss (rateAt (power γ b') z) (incoming u z) (outgoing u z)
  have hA : Measurable A := measurable_diss (rate_meas hb'.1) (incoming_meas humeas) (outgoing_meas humeas)
  have hAt : (∫⁻ z, A z ∂collisionLaw) ≤ ENNReal.ofReal ((ε/(2*c))^2/Λ) := by
    have h₁ : (∫⁻ z, A z ∂collisionLaw) = 4 * productionB (power γ b') u := by
      rw [productionB,ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    rw [h₁]
    calc _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal ((ε/(2*c))^2/(4*Λ)) := by
          rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          field_simp
  have hAf : ∀ᵐ z ∂collisionLaw, A z < ⊤ := ae_lt_top hA (hAt.trans_lt ENNReal.ofReal_lt_top).ne
  let E (z : Collision) := ENNReal.ofReal ((1/l) * (incoming u z + outgoing u z))
  have hE : Measurable E := (((incoming_meas humeas).add (outgoing_meas humeas)).const_mul _).ennreal_ofReal
  have hin (z : Collision) : 0 ≤ incoming u z := binary_nn hu.adm z.1
  have hout (z : Collision) : 0 ≤ outgoing u z := binary_nn hu.adm (z.1.1,‖z.1.2‖ • z.2.val)
  have hmass : 0 ≤ mass u ∧ mass u ≤ M := by
    have h₁ := hu.bound
    have h₂ := energy_nn hu.adm
    exact ⟨integral_nonneg hu.adm.2.1,by linarith⟩
  have hinI : (∫⁻ z, ENNReal.ofReal (incoming u z) ∂collisionLaw) ≤ ENNReal.ofReal (M^2) := by
    have h₁ : (∫⁻ z, ENNReal.ofReal (incoming u z) ∂collisionLaw) = ∫⁻ p, ENNReal.ofReal (binaryDensity u p) := by
      rw [collisionLaw,lintegral_prod _ (incoming_meas humeas).ennreal_ofReal.aemeasurable]
      refine lintegral_congr fun p => ?_
      change (∫⁻ _, ENNReal.ofReal (binaryDensity u p) ∂sphereLaw) = _
      rw [lintegral_const,measure_univ,mul_one]
    rw [h₁,← ofReal_integral_eq_lintegral_ofReal (binary_integrable hu.adm.2.2.1) (ae_of_all _ (binary_nn hu.adm)),
      binary_total]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hmass.1 hmass.2 2)
  have hEt : (∫⁻ z, E z ∂collisionLaw) ≤ ENNReal.ofReal Λ := by
    have h₁ (z : Collision) : E z = ENNReal.ofReal (1/l) * (ENNReal.ofReal (incoming u z) + ENNReal.ofReal (outgoing u z)) := by
      rw [← ENNReal.ofReal_add (hin z) (hout z),← ENNReal.ofReal_mul (by positivity)]
    simp only [h₁]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left (incoming_meas humeas).ennreal_ofReal,
      out_total humeas]
    calc _ ≤ ENNReal.ofReal (1/l) * (ENNReal.ofReal (M^2) + ENNReal.ofReal (M^2)) := by gcongr
      _ = ENNReal.ofReal ((1/l) * (2*M^2)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity)]
          ring_nf
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by unfold Λ; gcongr; linarith)
  let S : Set Collision := {z | ‖z.1.2‖ < ρ}
  have hS : MeasurableSet S := measurableSet_lt (measurable_snd.comp measurable_fst).norm measurable_const
  let I (z : Collision) := S.indicator (fun z => ENNReal.ofReal (incoming u z) + ENNReal.ofReal (outgoing u z)) z
  have hk0 : ∀ᵐ z ∂collisionLaw, z.1.2 ≠ 0 := by
    have h₁ : ∀ᵐ k : Vel, k ≠ 0 := by simp [ae_iff]
    have h₂ : ∀ᵐ p : Pair, p.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae h₁
    exact Measure.quasiMeasurePreserving_fst.ae h₂
  have hgood : ∀ᵐ z ∂collisionLaw, goodAngle (impact z) := impact_regular
  have hpt : ∀ᵐ z ∂collisionLaw, (close (Real.sqrt (2-2*Real.cos θ))).indicator
      (fun z => ENNReal.ofReal |incoming u z - outgoing u z|) z ≤ (A z * E z)^(1/2:ℝ) + I z := by
    filter_upwards [hAf,hk0,hgood] with z hz hk hgz
    by_cases hcl : z ∈ close (Real.sqrt (2-2*Real.cos θ))
    swap
    · rw [indicator_of_notMem hcl]
      exact bot_le
    rw [indicator_of_mem hcl]
    by_cases hs : z ∈ S
    · refine le_trans ?_ le_add_self
      simp only [I]
      rw [indicator_of_mem hs,← ENNReal.ofReal_add (hin z) (hout z)]
      refine ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨?_,?_⟩) <;> linarith [hin z,hout z]
    refine le_trans ?_ le_self_add
    have hang := close_angle ht hk hcl
    have hrate : l ≤ rateAt (power γ b') z := by
      change ρ^γ * m ≤ ‖z.1.2‖^γ * max 0 (b' (angle z.1.2 z.2))
      have h₁ : ρ ≤ ‖z.1.2‖ := not_lt.mp hs
      have h₂ : m ≤ b' (angle z.1.2 z.2) := hl _ ⟨hgz.1.1,hang⟩
      have h₃ := Real.rpow_le_rpow hρ.le h₁ hγ
      exact mul_le_mul h₃ (h₂.trans (le_max_right _ _)) hm.le (by positivity)
    have hr0 : 0 < rateAt (power γ b') z := hl0.trans_le hrate
    have h := flux_point (j := 1/rateAt (power γ b') z) hr0.le (hin z) (hout z) hz
    have h₁ : rateAt (power γ b') z * (incoming u z - outgoing u z) * (1/rateAt (power γ b') z) =
        incoming u z - outgoing u z := by field_simp
    have h₂ : rateAt (power γ b') z * (1/rateAt (power γ b') z)^2 = 1/rateAt (power γ b') z := by field_simp
    rw [h₁,h₂] at h
    refine h.trans (ENNReal.rpow_le_rpow (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _) (by norm_num))
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hl0 hrate) (add_nonneg (hin z) (hout z))
  have hIm : Measurable I := ((incoming_meas humeas).ennreal_ofReal.add (outgoing_meas humeas).ennreal_ofReal).indicator hS
  have hI : (∫⁻ z, I z ∂collisionLaw) ≤ ENNReal.ofReal (ε/(2*c)) := by
    let In := S.indicator (fun z => ENNReal.ofReal (incoming u z))
    have hInm : Measurable In := (incoming_meas humeas).ennreal_ofReal.indicator hS
    have h₁ (z : Collision) : I z = In z + In (reverseCollision z) := by
      have h₂ : reverseCollision z ∈ S ↔ z ∈ S := by
        simp only [S,mem_setOf_eq,reverseCollision,norm_direction_scaled]
      by_cases hs : z ∈ S
      · simp only [I,In,indicator_of_mem hs,indicator_of_mem (h₂.mpr hs)]
        rfl
      · simp only [I,In,indicator_of_notMem hs,indicator_of_notMem (fun h => hs (h₂.mp h)),add_zero]
    have h₃ : (∫⁻ z, In z ∂collisionLaw) ≤ ENNReal.ofReal (ε/(4*c)) := by
      let w (p : Pair) := {z : Pair | ‖z.2‖ < ρ}.indicator (fun _ => (1:ℝ)) p * binaryDensity u p
      have hw (z : Collision) : In z = ENNReal.ofReal (w z.1) := by
        by_cases hs : z ∈ S
        · have hs' : z.1 ∈ {z : Pair | ‖z.2‖ < ρ} := hs
          simp only [In,w,indicator_of_mem hs,indicator_of_mem hs',one_mul]
          rfl
        · have hs' : z.1 ∉ {z : Pair | ‖z.2‖ < ρ} := hs
          simp only [In,w,indicator_of_notMem hs,indicator_of_notMem hs',zero_mul,ENNReal.ofReal_zero]
      have hwi : Integrable w := (binary_integrable hu.adm.2.2.1).bdd_mul (c := 1)
        (measurable_const.indicator (measurableSet_lt measurable_snd.norm measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun p => by
          rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)]
          exact indicator_le_self' (fun _ _ => zero_le_one) _)
      have h₄ : (∫⁻ z, In z ∂collisionLaw) = ∫⁻ p, ENNReal.ofReal (w p) := by
        rw [collisionLaw,lintegral_prod _ hInm.aemeasurable]
        refine lintegral_congr fun p => ?_
        simp only [hw]
        rw [lintegral_const,measure_univ,mul_one]
      rw [h₄,← ofReal_integral_eq_lintegral_ofReal hwi (ae_of_all _ fun p =>
        mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (binary_nn hu.adm p))]
      exact ENNReal.ofReal_le_ofReal (hslow u hu).le
    simp only [h₁]
    rw [lintegral_add_left hInm,reverse_preserving.lintegral_comp hInm]
    calc _ ≤ ENNReal.ofReal (ε/(4*c)) + ENNReal.ofReal (ε/(4*c)) := add_le_add h₃ h₃
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          field_simp
          ring
  have hmain : (∫⁻ z in close (Real.sqrt (2-2*Real.cos θ)), ENNReal.ofReal |incoming u z - outgoing u z| ∂collisionLaw) ≤
      ENNReal.ofReal (ε/(2*c)) + ENNReal.ofReal (ε/(2*c)) := by
    rw [← lintegral_indicator (close_meas _)]
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_add_right _ hIm]
    refine add_le_add ((root_product_lintegral hA hE).trans ?_) hI
    calc _ ≤ (ENNReal.ofReal ((ε/(2*c))^2/Λ) * ENNReal.ofReal Λ)^(1/2:ℝ) := by gcongr
      _ = ENNReal.ofReal (ε/(2*c)) := by
          rw [← ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ hΛ.ne',
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),← Real.sqrt_eq_rpow,
            Real.sqrt_sq (by positivity)]
  calc jolt u ≤ C * _ := hj u humeas
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (ε/(2*c)) + ENNReal.ofReal (ε/(2*c))) := by gcongr
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul hc.le]
        congr 1
        field_simp
        ring

end Kinetic.Kac.Free
end
