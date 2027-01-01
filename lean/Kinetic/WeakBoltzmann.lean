module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.WeakTail
public import Kinetic.WeakPassage
public import Kinetic.WeakLower
public import Kinetic.MetricCauchy
public import Kinetic.Current

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Weak

variable {M H T γ : ℝ} {κ : ℕ → ℝ} {b : ℝ → ℝ} {φ : Density}

/-- The tested collision flux of a density. -/
def fluxDensity (γ : ℝ) (b : ℝ → ℝ) (φ u : Density) (z : Collision) : ℝ :=
  rateAt (power γ b) z * (incoming u z - outgoing u z) * jump φ z

/-- The right side of the weak Boltzmann equation at one time. -/
def pairingB (γ : ℝ) (b : ℝ → ℝ) (φ u : Density) : ℝ :=
  (∫ z, fluxDensity γ b φ u z ∂collisionLaw) / 4

theorem incoming_nn {u : Density} (hu : Admissible u) (z : Collision) : 0 ≤ incoming u z :=
  mul_nonneg (hu.2.1 _) (hu.2.1 _)
theorem outgoing_nn {u : Density} (hu : Admissible u) (z : Collision) : 0 ≤ outgoing u z :=
  mul_nonneg (hu.2.1 _) (hu.2.1 _)

theorem fluxDensity_meas (hb : Measurable b) (hφ : IsTest φ) {u : Density} (hu : Measurable u) :
    Measurable (fluxDensity γ b φ u) :=
  ((rate_meas hb).mul ((incoming_meas hu).sub (outgoing_meas hu))).mul (Transport.jump_meas hφ)

theorem flux_point {B x y j : ℝ} (hB : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : diss B x y < ⊤) :
    ENNReal.ofReal |B * (x-y) * j| ≤ (diss B x y * ENNReal.ofReal (B * j^2 * (x+y))) ^ (1/2:ℝ) := by
  have hL := mean_nonneg hx hy
  have h := Transport.point_cauchy (u := B*(x-y)) (w := B * logMean x y) j (mul_nonneg hB hL)
    (by rw [natural_action B x y hx hy]; exact hd)
  rw [natural_action B x y hx hy] at h
  refine h.trans (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_)
    (by positivity : (0:ℝ≥0∞) ≤ diss B x y)) (by norm_num))
  have h₁ : logMean x y ≤ x+y := (mean_upper hx hy).trans (by linarith)
  calc B * logMean x y * j^2 = B * j^2 * logMean x y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)

/-- The flux through a set of collisions is controlled by the production and the weight there. -/
theorem flux_bound (hb : Measurable b) (hφ : IsTest φ) {S : Set Collision} (hS : MeasurableSet S)
    {u : Density} (hu : Admissible u) (hD : productionB (power γ b) u < ⊤) {w : ℝ} (hw : 0 ≤ w)
    (hW : (∫⁻ z, ENNReal.ofReal (S.indicator (fun _ => 1) z *
      (Transport.scaledJump γ b φ z * (incoming u z + outgoing u z))) ∂collisionLaw) ≤ ENNReal.ofReal w) :
    Integrable (fun z => S.indicator (fun _ => 1) z * fluxDensity γ b φ u z) collisionLaw ∧
    (∫ z, |S.indicator (fun _ => 1) z * fluxDensity γ b φ u z| ∂collisionLaw) ≤
      2 * Real.sqrt w * Real.sqrt (productionB (power γ b) u).toReal := by
  let D := productionB (power γ b) u
  let A (z : Collision) := diss (rateAt (power γ b) z) (incoming u z) (outgoing u z)
  let W (z : Collision) := ENNReal.ofReal (S.indicator (fun _ => 1) z *
      (Transport.scaledJump γ b φ z * (incoming u z + outgoing u z)))
  have hAm : Measurable A := measurable_diss (rate_meas hb) (incoming_meas hu.1) (outgoing_meas hu.1)
  have hSm : Measurable (S.indicator fun _ => (1:ℝ)) := measurable_const.indicator hS
  have hWm : Measurable W := (hSm.mul ((Transport.scaled_meas hb hφ γ).mul
    ((incoming_meas hu.1).add (outgoing_meas hu.1)))).ennreal_ofReal
  have hA : (∫⁻ z, A z ∂collisionLaw) = 4 * D := by
    unfold D productionB
    rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have hAf : (∫⁻ z, A z ∂collisionLaw) < ⊤ := by
    rw [hA]
    exact ENNReal.mul_lt_top (by norm_num) hD
  have hle : ∀ᵐ z ∂collisionLaw, ENNReal.ofReal |S.indicator (fun _ => 1) z * fluxDensity γ b φ u z| ≤
      (A z * W z) ^ (1/2:ℝ) := by
    filter_upwards [ae_lt_top hAm hAf.ne] with z hz
    by_cases hs : z ∈ S
    · simp only [W,indicator_of_mem hs,one_mul]
      exact flux_point (rate_nonneg _ _ _) (incoming_nn hu z) (outgoing_nn hu z) hz
    · simp [W,indicator_of_notMem hs]
  have hbd : (∫⁻ z, ENNReal.ofReal |S.indicator (fun _ => 1) z * fluxDensity γ b φ u z| ∂collisionLaw)
      ≤ (4 * D * ENNReal.ofReal w) ^ (1/2:ℝ) := by
    refine (lintegral_mono_ae hle).trans ((root_product_lintegral hAm hWm).trans ?_)
    rw [hA]
    exact ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left hW (by positivity)) (by norm_num)
  have hfin : (4 * D * ENNReal.ofReal w) ^ (1/2:ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hD.ne) ENNReal.ofReal_ne_top)
  have hm := hSm.mul (fluxDensity_meas (γ := γ) hb hφ hu.1)
  have hi : Integrable (fun z => S.indicator (fun _ => 1) z * fluxDensity γ b φ u z) collisionLaw := by
    refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact hbd.trans_lt hfin
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) hi.abs.aestronglyMeasurable]
  refine (ENNReal.toReal_mono hfin.ne hbd).trans (le_of_eq ?_)
  rw [← ENNReal.toReal_rpow,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hw,
    ← Real.sqrt_eq_rpow]
  have h4 : ((4:ℝ≥0∞)).toReal = 4 := by norm_num
  rw [h4,Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num),
    show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  ring

/-- The weight of a symmetric set, by exchange of the velocities before and after. -/
theorem weight_symmetric (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : IsTest φ)
    {S : Set Collision} (hS : MeasurableSet S) (hs : ∀ z, reverseCollision z ∈ S ↔ z ∈ S)
    {u : Density} (h : Tame M κ u) :
    (∫⁻ z, ENNReal.ofReal (S.indicator (fun _ => 1) z *
      (Transport.scaledJump γ b φ z * (incoming u z + outgoing u z))) ∂collisionLaw) =
    ENNReal.ofReal (2 * ∫ p : Pair, Transport.angularTest γ b φ (S.indicator fun _ => 1) p *
      binaryDensity u p) := by
  let := sphere_prob
  have hSm : Measurable (S.indicator fun _ => (1:ℝ)) := measurable_const.indicator hS
  have hS0 (z) : 0 ≤ S.indicator (fun _ => (1:ℝ)) z := indicator_nonneg (fun _ _ => zero_le_one) z
  have hW0 (z) : 0 ≤ Transport.scaledJump γ b φ z := Transport.scaled_nn _ _ _ _
  let g (z : Collision) := S.indicator (fun _ => (1:ℝ)) z * Transport.scaledJump γ b φ z * incoming u z
  have hgm : Measurable g :=
    (hSm.mul (Transport.scaled_meas hb.1 hφ γ)).mul (incoming_meas h.adm.1)
  have hg0 (z) : 0 ≤ g z := mul_nonneg (mul_nonneg (hS0 z) (hW0 z)) (incoming_nn h.adm z)
  have hrev (z) : g (reverseCollision z) =
      S.indicator (fun _ => (1:ℝ)) z * Transport.scaledJump γ b φ z * outgoing u z := by
    have h₁ : S.indicator (fun _ => (1:ℝ)) (reverseCollision z) = S.indicator (fun _ => (1:ℝ)) z := by
      by_cases hz : z ∈ S
      · rw [indicator_of_mem hz,indicator_of_mem ((hs z).mpr hz)]
      · rw [indicator_of_notMem hz,indicator_of_notMem (fun h' => hz ((hs z).mp h'))]
    simp only [g,h₁,Transport.scaled_reverse]
    rfl
  have hsplit : (∫⁻ z, ENNReal.ofReal (S.indicator (fun _ => 1) z *
      (Transport.scaledJump γ b φ z * (incoming u z + outgoing u z))) ∂collisionLaw) =
      2 * ∫⁻ z, ENNReal.ofReal (g z) ∂collisionLaw := by
    have he (z) : ENNReal.ofReal (S.indicator (fun _ => 1) z *
        (Transport.scaledJump γ b φ z * (incoming u z + outgoing u z))) =
        ENNReal.ofReal (g z) + ENNReal.ofReal (g (reverseCollision z)) := by
      rw [← ENNReal.ofReal_add (hg0 _) (hg0 _),hrev]
      congr 1
      simp only [g]
      ring
    simp_rw [he]
    rw [lintegral_add_left hgm.ennreal_ofReal,
      reverse_lintegral (F := fun z => ENNReal.ofReal (g z)) hgm.ennreal_ofReal,two_mul]
  rw [hsplit]
  have hslice (p : Pair) : (∫⁻ σ, ENNReal.ofReal (g (p,σ)) ∂sphereLaw) =
      ENNReal.ofReal (Transport.angularTest γ b φ (S.indicator fun _ => 1) p * binaryDensity u p) := by
    have hi : Integrable (fun σ => S.indicator (fun _ => (1:ℝ)) (p,σ) *
        Transport.scaledJump γ b φ (p,σ)) sphereLaw :=
      (scaled_slice hl hu hb hφ p).bdd_mul (c := 1)
        (hSm.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun σ => ind_bound _ _)
    rw [Transport.angularTest,← integral_mul_const,ofReal_integral_eq_lintegral_ofReal
      (hi.mul_const _) (ae_of_all _ fun σ => mul_nonneg (mul_nonneg (hS0 _) (hW0 _))
        (binary_nn h.adm p))]
    rfl
  have h0 (p : Pair) : 0 ≤ Transport.angularTest γ b φ (S.indicator fun _ => 1) p * binaryDensity u p :=
    mul_nonneg (integral_nonneg fun σ => mul_nonneg (hS0 _) (hW0 _)) (binary_nn h.adm p)
  have hAm : Measurable (Transport.angularTest γ b φ (S.indicator fun _ => 1)) :=
    ((hSm.mul (Transport.scaled_meas hb.1 hφ γ)).stronglyMeasurable.integral_prod_right'
      (ν := sphereLaw)).measurable
  have hint : Integrable (fun p : Pair => Transport.angularTest γ b φ (S.indicator fun _ => 1) p *
      binaryDensity u p) := by
    obtain ⟨K,hK,hg⟩ := uniform_subgrowth hl hu hb hφ 1 zero_lt_one
    refine (((binary_integrable h.adm.2.2.1).const_mul K).add (binary_moment h.adm).1).mono'
      (hAm.mul (binary_measurable h.adm.1)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [norm_mul,Real.norm_of_nonneg (binary_nn h.adm p)]
    refine (mul_le_mul_of_nonneg_right (hg _ (ind_bound S) p) (binary_nn h.adm p)).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    ring
  rw [collisionLaw,lintegral_prod _ hgm.ennreal_ofReal.aemeasurable]
  simp_rw [hslice]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ h0),ENNReal.ofReal_mul (by norm_num)]
  simp

theorem highRate_symmetric (N : ℕ) (z : Collision) :
    reverseCollision z ∈ highRate γ b N ↔ z ∈ highRate γ b N := by
  have er (p) : rateAt (power γ b) p = ‖p.1.2‖^γ * max 0 (b (impact p)) := rfl
  have hn : ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ := norm_direction_scaled _ _
  simp only [highRate,mem_setOf_eq,er,reverse_angle,hn]

/-- The whole weight is bounded in the family. -/
theorem whole_weight (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) (hφ : IsTest φ) (M : ℝ) (κ : ℕ → ℝ) :
    ∃ w, 0 ≤ w ∧ ∀ u, Tame M κ u → (∫⁻ z, ENNReal.ofReal ((univ : Set Collision).indicator (fun _ => 1) z *
      (Transport.scaledJump γ b φ z * (incoming u z + outgoing u z))) ∂collisionLaw) ≤ ENNReal.ofReal w := by
  obtain ⟨K,hK,hg⟩ := uniform_subgrowth hl hu hb hφ 1 zero_lt_one
  refine ⟨2 * (K * M^2 + 5*M^2),by positivity,fun u h => ?_⟩
  rw [weight_symmetric hl hu hb hφ MeasurableSet.univ (fun z => by simp) h]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hmass : (∫ z : Pair, binaryDensity u z) ≤ M^2 := by
    have := binary_velocity (fun _ => 1) u
    simp only [one_mul] at this
    rw [this]
    have e := integral_prod_mul (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel)) u u
    refine (le_of_eq e).trans ?_
    have := mul_le_mul h.mass_le h.mass_le (mass_nn h.adm) h.nn
    calc (∫ x, u x) * ∫ y, u y ≤ M * M := this
      _ = M^2 := by ring
  have hi₁ := (binary_integrable h.adm.2.2.1).const_mul K
  have hi₂ := (binary_moment h.adm).1
  have hle : (∫ p : Pair, Transport.angularTest γ b φ ((univ : Set Collision).indicator fun _ => 1) p *
      binaryDensity u p) ≤ ∫ p : Pair, (K * binaryDensity u p + ‖p.2‖^2 * binaryDensity u p) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun p => mul_nonneg (integral_nonneg fun σ =>
      mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (Transport.scaled_nn _ _ _ _))
      (binary_nn h.adm p)) (hi₁.add hi₂) (ae_of_all _ fun p => ?_)
    refine (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hg _ (ind_bound _) p))
      (binary_nn h.adm p)).trans (le_of_eq ?_)
    ring
  refine hle.trans ?_
  rw [integral_add hi₁ hi₂,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hmass hK) (moment_le h)

theorem pairingB_dominated (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) :
    Dominated M H (fun _ => productionB (power γ b)) (fun _ => pairingB γ b) := by
  intro φ hφ
  obtain ⟨w,hw,h⟩ := whole_weight hl hu hb hφ M (entropyLevel M H)
  refine ⟨Real.sqrt w,Real.sqrt_nonneg _,fun _ u ht hD => ?_⟩
  have := (flux_bound hb.1 hφ MeasurableSet.univ ht.adm hD hw (h u ht)).2
  simp only [indicator_univ,one_mul] at this
  change |(∫ z, fluxDensity γ b φ u z ∂collisionLaw) / 4| ≤
    Real.sqrt w * Real.sqrt (productionB (power γ b) u).toReal
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),div_le_iff₀ (by norm_num)]
  refine (abs_integral_le_integral_abs.trans this).trans ?_
  nlinarith [mul_nonneg (Real.sqrt_nonneg w) (Real.sqrt_nonneg (productionB (power γ b) u).toReal)]

/-- The flux with a bounded rate is weakly continuous. -/
def cutPairing (γ : ℝ) (b : ℝ → ℝ) (φ : Density) (N : ℕ) (u : Density) : ℝ :=
  (∫ z, (highRate γ b N)ᶜ.indicator (fun _ => 1) z * fluxDensity γ b φ u z ∂collisionLaw) / 4

theorem cut_kernel_bound (hφ : IsTest φ) (N : ℕ) : ∃ C, ∀ z,
    |(highRate γ b N)ᶜ.indicator (fun _ => 1) z * rateAt (power γ b) z * jump φ z| ≤ C := by
  obtain ⟨C,hC⟩ := test_bound hφ
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ⟨N * (4*C),fun z => ?_⟩
  have hj : |jump φ z| ≤ 4*C := by
    have h (a b c d : Vel) : |φ a + φ b - (φ c + φ d)| ≤ 4*C := by
      have h₁ := abs_le.mp (hC a)
      have h₂ := abs_le.mp (hC b)
      have h₃ := abs_le.mp (hC c)
      have h₄ := abs_le.mp (hC d)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    exact h _ _ _ _
  rw [abs_mul]
  refine mul_le_mul ?_ hj (abs_nonneg _) (Nat.cast_nonneg N)
  by_cases hz : z ∈ (highRate γ b N)ᶜ
  · rw [indicator_of_mem hz,one_mul,abs_of_nonneg (rate_nonneg _ _ _)]
    exact not_lt.mp hz
  · rw [indicator_of_notMem hz,zero_mul,abs_zero]
    exact Nat.cast_nonneg N

theorem cut_split (hb : Measurable b) (hφ : IsTest φ) (N : ℕ) {u : Density} (hu : Admissible u) :
    (∫ z, (highRate γ b N)ᶜ.indicator (fun _ => 1) z * fluxDensity γ b φ u z ∂collisionLaw) =
      (∫ z, ((highRate γ b N)ᶜ.indicator (fun _ => 1) z * rateAt (power γ b) z * jump φ z) *
        incoming u z ∂collisionLaw) -
      ∫ z, ((highRate γ b N)ᶜ.indicator (fun _ => 1) z * rateAt (power γ b) z * jump φ z) *
        outgoing u z ∂collisionLaw := by
  obtain ⟨C,hC⟩ := cut_kernel_bound (γ := γ) (b := b) hφ N
  have hm : Measurable (fun z => (highRate γ b N)ᶜ.indicator (fun _ => (1:ℝ)) z *
      rateAt (power γ b) z * jump φ z) :=
    ((measurable_const.indicator (highRate_meas hb N).compl).mul (rate_meas hb)).mul
      (Transport.jump_meas hφ)
  rw [← integral_sub (incoming_int hu hm hC) (outgoing_int hu hm hC)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [fluxDensity]
  ring

theorem cutPairing_limit (hκ : Tendsto κ atTop (𝓝 0)) (hb : Measurable b) (hφ : IsTest φ) (N : ℕ)
    {g : ℕ → Density} {h : Density} (hg : ∀ n, Tame M κ (g n)) (hh : Tame M κ h) (hw : WeakL1 g h) :
    Tendsto (fun n => cutPairing γ b φ N (g n)) atTop (𝓝 (cutPairing γ b φ N h)) := by
  obtain ⟨C,hC⟩ := cut_kernel_bound (γ := γ) (b := b) hφ N
  have hm : Measurable (fun z => (highRate γ b N)ᶜ.indicator (fun _ => (1:ℝ)) z *
      rateAt (power γ b) z * jump φ z) :=
    ((measurable_const.indicator (highRate_meas hb N).compl).mul (rate_meas hb)).mul
      (Transport.jump_meas hφ)
  unfold cutPairing
  simp_rw [cut_split hb hφ N (hg _).adm,cut_split hb hφ N hh.adm]
  exact ((incoming_limit hκ hg hh hw hm hC).sub (outgoing_limit hκ hg hh hw hm hC)).div_const 4

theorem cutPairing_bound (hb : Measurable b) (hφ : IsTest φ) (N : ℕ) (M : ℝ) (κ : ℕ → ℝ) :
    ∃ C, ∀ u, Tame M κ u → |cutPairing γ b φ N u| ≤ C := by
  let := sphere_prob
  obtain ⟨C,hC⟩ := cut_kernel_bound (γ := γ) (b := b) hφ N
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC ((0,0),unitDir 0))
  have hm : Measurable (fun z => (highRate γ b N)ᶜ.indicator (fun _ => (1:ℝ)) z *
      rateAt (power γ b) z * jump φ z) :=
    ((measurable_const.indicator (highRate_meas hb N).compl).mul (rate_meas hb)).mul
      (Transport.jump_meas hφ)
  refine ⟨C * M^2,fun u h => ?_⟩
  have hmass : (∫ z, incoming u z ∂collisionLaw) = mass u * mass u := by
    have e₁ : (∫ z, incoming u z ∂collisionLaw) = ∫ p : Pair, binaryDensity u p := by
      refine (integral_prod (μ := (volume : Measure Pair)) (ν := sphereLaw) (incoming u)
        ((binary_integrable h.adm.2.2.1).comp_fst sphereLaw)).trans ?_
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      change (∫ σ, binaryDensity u p ∂sphereLaw) = _
      simp
    rw [e₁]
    have := binary_velocity (fun _ => 1) u
    simp only [one_mul] at this
    rw [this]
    exact integral_prod_mul (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel)) u u
  have hiI : Integrable (incoming u) collisionLaw := (binary_integrable h.adm.2.2.1).comp_fst sphereLaw
  have hiO : Integrable (outgoing u) collisionLaw :=
    reverse_preserving.integrable_comp_of_integrable (g := incoming u) hiI
  have hmO : (∫ z, outgoing u z ∂collisionLaw) = mass u * mass u := by
    rw [← hmass]
    have := integral_map (μ := collisionLaw) reverseCollision_measurable.aemeasurable
      (f := incoming u) (incoming_meas h.adm.1).aestronglyMeasurable
    rw [reverse_preserving.map_eq] at this
    exact this.symm
  have hest {F : Collision → ℝ} (hF : Integrable F collisionLaw) (hF0 : ∀ z, 0 ≤ F z)
      (hFm : (∫ z, F z ∂collisionLaw) = mass u * mass u) (hFi : Integrable (fun z =>
        ((highRate γ b N)ᶜ.indicator (fun _ => 1) z * rateAt (power γ b) z * jump φ z) * F z) collisionLaw) :
      |∫ z, ((highRate γ b N)ᶜ.indicator (fun _ => 1) z * rateAt (power γ b) z * jump φ z) * F z
        ∂collisionLaw| ≤ C * M^2 := by
    refine abs_integral_le_integral_abs.trans ((integral_mono hFi.abs (hF.const_mul C) fun z => ?_).trans ?_)
    · rw [abs_mul,abs_of_nonneg (hF0 z)]
      exact mul_le_mul_of_nonneg_right (hC z) (hF0 z)
    · rw [integral_const_mul,hFm]
      refine mul_le_mul_of_nonneg_left ?_ hC0
      have := mul_le_mul h.mass_le h.mass_le (mass_nn h.adm) h.nn
      linarith [sq M]
  have h₁ := hest hiI (incoming_nn h.adm) hmass (incoming_int h.adm hm hC)
  have h₂ := hest hiO (outgoing_nn h.adm) hmO (outgoing_int h.adm hm hC)
  rw [cutPairing,cut_split hb hφ N h.adm,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),
    div_le_iff₀ (by norm_num)]
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have : 0 ≤ C * M^2 := by positivity
  linarith

theorem time_pairing_meas (hb : Measurable b) (hφ : IsTest φ) {S : Set Collision}
    (hS : MeasurableSet S) {w : Path} (hw : Measurable (Function.uncurry w)) :
    Measurable (fun t => (∫ z, S.indicator (fun _ => 1) z * fluxDensity γ b φ (w t) z ∂collisionLaw) / 4) := by
  let := collision_sigma_finite
  obtain ⟨hr,hx,hy⟩ := joint_inputs (γ := γ) hb hw
  have hm : Measurable (fun p : ℝ × Collision => S.indicator (fun _ => (1:ℝ)) p.2 *
      fluxDensity γ b φ (w p.1) p.2) :=
    ((measurable_const.indicator hS).comp measurable_snd).mul
      ((hr.mul (hx.sub hy)).mul ((Transport.jump_meas hφ).comp measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := collisionLaw)).measurable.div_const 4

theorem pairingB_approximable (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) :
    Approximable M H (fun _ => productionB (power γ b)) (productionB (power γ b))
      (fun _ => pairingB γ b) (pairingB γ b) := by
  intro φ hφ ε hε
  have hκ := entropyLevel_limit M H
  obtain ⟨N,hN⟩ := (high_weight (κ := entropyLevel M H) hκ M hl hu hb hφ
    (show 0 < ε^2 / 2 by positivity)).exists
  obtain ⟨C,hC⟩ := cutPairing_bound (γ := γ) hb.1 hφ N M (entropyLevel M H)
  have hclose : ∀ w, Tame M (entropyLevel M H) w → productionB (power γ b) w < ⊤ →
      |pairingB γ b φ w - cutPairing γ b φ N w| ≤ ε * Real.sqrt (productionB (power γ b) w).toReal := by
    intro w ht hD
    obtain ⟨W,hW,hall⟩ := whole_weight hl hu hb hφ M (entropyLevel M H)
    have hS := highRate_meas (γ := γ) hb.1 N
    have hw₁ := weight_symmetric hl hu hb hφ hS (highRate_symmetric N) ht
    have hlt := hN w ht
    obtain ⟨hi,hle⟩ := flux_bound (w := ε^2) hb.1 hφ hS ht.adm hD (sq_nonneg ε)
      (hw₁.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
    have hi' := (flux_bound hb.1 hφ MeasurableSet.univ ht.adm hD hW (hall w ht)).1
    simp only [indicator_univ,one_mul] at hi'
    have he : pairingB γ b φ w - cutPairing γ b φ N w =
        (∫ z, (highRate γ b N).indicator (fun _ => 1) z * fluxDensity γ b φ w z ∂collisionLaw)/4 := by
      have hic : Integrable (fun z => (highRate γ b N)ᶜ.indicator (fun _ => (1:ℝ)) z *
          fluxDensity γ b φ w z) collisionLaw :=
        hi'.bdd_mul (c := 1) (measurable_const.indicator hS.compl).aestronglyMeasurable
          (ae_of_all _ fun z => ind_bound _ _)
      rw [pairingB,cutPairing,← sub_div,← integral_sub hi' hic]
      congr 2
      ext z
      by_cases hz : z ∈ highRate γ b N
      · simp [hz]
      · simp [hz]
    rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),div_le_iff₀ (by norm_num)]
    rw [Real.sqrt_sq hε.le] at hle
    refine (abs_integral_le_integral_abs.trans hle).trans ?_
    nlinarith [mul_nonneg hε.le (Real.sqrt_nonneg (productionB (power γ b) w).toReal)]
  exact ⟨C,fun _ => cutPairing γ b φ N,cutPairing γ b φ N,fun _ w => hC w,hC,
    Eventually.of_forall fun _ => hclose,hclose,
    fun _ _ g h hg hh hw => cutPairing_limit hκ hb.1 hφ N hg hh hw,
    fun _ w hw => time_pairing_meas hb.1 hφ (highRate_meas hb.1 N).compl hw,
    fun w hw => time_pairing_meas hb.1 hφ (highRate_meas hb.1 N).compl hw⟩

/-- Finite production makes the weak equation absolutely convergent. -/
theorem continuity_of_evolves (hl : -4 ≤ γ) (hu : γ < 0) (hb : Angular b) {f : Path}
    (hfm : Measurable (Function.uncurry f)) (hf : ∀ t ∈ Icc 0 T, Tame M κ (f t))
    (hfin : total (productionB (power γ b) ∘ f) 0 T < ⊤) (h : Evolves (pairingB γ b) f T) :
    ContinuityB f (naturalFlux (power γ b) f) T := by
  intro s t hs hst ht φ hφ
  let := collision_sigma_finite
  obtain ⟨_,he⟩ := h φ hφ s t hs hst ht
  have hsub : Ioc s t ⊆ Ioc 0 T := Ioc_subset_Ioc hs ht
  obtain ⟨w,hw,hall⟩ := whole_weight hl hu hb hφ M κ
  obtain ⟨hr,hx,hy⟩ := joint_inputs (γ := γ) hb.1 hfm
  have hm : Measurable (fun p : ℝ × Collision => fluxDensity γ b φ (f p.1) p.2) :=
    (hr.mul (hx.sub hy)).mul ((Transport.jump_meas hφ).comp measurable_snd)
  have hDm : AEMeasurable (productionB (power γ b) ∘ f) (volume.restrict (Ioc 0 T)) := by
    exact ((Measurable.lintegral_prod_right' (ν := collisionLaw)
      (measurable_diss hr hx hy)).div_const 4).aemeasurable
  have hD₀ : IntegrableOn (fun r => (productionB (power γ b) (f r)).toReal) (Ioc 0 T) :=
    integrable_toReal_of_lintegral_ne_top hDm hfin.ne
  have hD : IntegrableOn (fun r => (productionB (power γ b) (f r)).toReal) (Ioc s t) :=
    hD₀.mono_set hsub
  have hslice : ∀ᵐ r ∂volume.restrict (Ioc s t), Integrable (fluxDensity γ b φ (f r)) collisionLaw ∧
      (∫ z, |fluxDensity γ b φ (f r) z| ∂collisionLaw) ≤
        2 * Real.sqrt w * Real.sqrt (productionB (power γ b) (f r)).toReal := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (ae_lt_top' hDm hfin.ne),
      ae_restrict_mem measurableSet_Ioc] with r h₁ h₂
    have ht := hf r (Ioc_subset_Icc_self (hsub h₂))
    have := flux_bound hb.1 hφ MeasurableSet.univ ht.adm h₁ hw (hall _ ht)
    simpa only [indicator_univ,one_mul] using this
  have hi : Integrable (fun p : ℝ × Collision => fluxDensity γ b φ (f p.1) p.2)
      ((volume.restrict (Ioc s t)).prod collisionLaw) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨hslice.mono fun r h => h.1,?_⟩
    refine ((root_int hD).const_mul (2 * Real.sqrt w)).mono'
      (hm.norm.stronglyMeasurable.integral_prod_right' (ν := collisionLaw)).aestronglyMeasurable
      (hslice.mono fun r h => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact h.2
  refine ⟨hi,?_⟩
  rw [he,← integral_div]
  rfl

theorem evolves_of_continuity {f : Path} : ContinuityB f (naturalFlux (power γ b) f) T →
    Evolves (pairingB γ b) f T := by
  intro h φ hφ s t hs hst ht
  let := collision_sigma_finite
  obtain ⟨hi,he⟩ := h s t hs hst ht φ hφ
  refine ⟨(hi.integral_prod_left).div_const 4,?_⟩
  rw [he,← integral_div]
  rfl

theorem productionB_meas (hb : Measurable b) {f : Path} (hf : Measurable (Function.uncurry f)) :
    Measurable (productionB (power γ b) ∘ f) := by
  let := collision_sigma_finite
  obtain ⟨hr,hx,hy⟩ := joint_inputs (γ := γ) hb hf
  exact (Measurable.lintegral_prod_right' (ν := collisionLaw) (measurable_diss hr hx hy)).div_const 4

end Weak

end Kinetic
end
