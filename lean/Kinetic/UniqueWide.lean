module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.MildPairing
public import Kinetic.Equilibrium

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Unique

open Weak Graze Tail

variable {γ M B : ℝ} {b : ℝ → ℝ} {φ u : Density}

/-- Kernels whose weak right side is bounded and continuous for test functions without decay. -/
structure Wide (γ : ℝ) (K : Dynamics) : Prop where
  bound : ∀ B M, ∃ A, 0 ≤ A ∧ ∀ φ, Mild φ B → ∀ u, Admissible u → mass u + energy u ≤ M →
    prodD γ K u < ⊤ → |pairing γ K φ u| ≤ A * Real.sqrt (prodD γ K u).toReal
  conv : ∀ (ψ : ℕ → Density) φ B, (∀ n, Mild (ψ n) B) → Mild φ B →
    (∀ v, Tendsto (fun n => ψ n v) atTop (𝓝 (φ v))) → ∀ u, Admissible u → prodD γ K u < ⊤ →
      Tendsto (fun n => pairing γ K (ψ n) u) atTop (𝓝 (pairing γ K φ u))

theorem jump_conv {ψ : ℕ → Density} (h : ∀ v, Tendsto (fun n => ψ n v) atTop (𝓝 (φ v))) (z : Collision) :
    Tendsto (fun n => jump (ψ n) z) atTop (𝓝 (jump φ z)) := by
  unfold jump pairTest
  exact ((h _).add (h _)).sub ((h _).add (h _))

/-- With a common bound for the second derivatives the gradients converge too. -/
theorem gradient_conv {ψ : ℕ → Density} (hψ : ∀ n, Mild (ψ n) B) (hφ : Mild φ B)
    (h : ∀ v, Tendsto (fun n => ψ n v) atTop (𝓝 (φ v))) (v k : Vel) :
    Tendsto (fun n => fderiv ℝ (ψ n) v k) atTop (𝓝 (fderiv ℝ φ v k)) := by
  have key {χ : Density} (hχ : Mild χ B) {s : ℝ} (hs : 0 < s) :
      |(χ (v + s • k) - χ v)/s - fderiv ℝ χ v k| ≤ B * s * ‖k‖^2 := by
    have hd := hχ.smooth.differentiable (by simp)
    have h₁ := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun x => χ x - fderiv ℝ χ v x) (s := Metric.closedBall v (s*‖k‖)) (C := B*(s*‖k‖))
      (fun x _ => (hd x).sub (fderiv ℝ χ v).differentiableAt) (fun x hx => by
        have : fderiv ℝ (fun x => χ x - fderiv ℝ χ v x) x = fderiv ℝ χ x - fderiv ℝ χ v := by
          rw [fderiv_fun_sub (hd x) (fderiv ℝ χ v).differentiableAt,ContinuousLinearMap.fderiv]
        rw [this]
        refine (hχ.lip x v).trans (mul_le_mul_of_nonneg_left ?_ hχ.nn)
        rwa [Metric.mem_closedBall,dist_eq_norm] at hx) (convex_closedBall _ _)
      (Metric.mem_closedBall_self (by positivity)) (y := v + s • k) (by
        rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.le])
    have e : (χ (v + s • k) - fderiv ℝ χ v (v + s • k)) - (χ v - fderiv ℝ χ v v) =
        s*((χ (v + s • k) - χ v)/s - fderiv ℝ χ v k) := by
      rw [map_add,map_smul,smul_eq_mul]
      field_simp
      ring
    rw [e,add_sub_cancel_left,norm_mul,norm_smul,Real.norm_of_nonneg hs.le,Real.norm_eq_abs] at h₁
    refine le_of_mul_le_mul_left (h₁.trans (le_of_eq ?_)) hs
    ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hB := hφ.nn
  let s := ε/(4*(B*‖k‖^2+1))
  have hs : 0 < s := by positivity
  have hsB : B * s * ‖k‖^2 ≤ ε/4 := by
    have h₁ : (B*‖k‖^2+1) ≠ 0 := by positivity
    have : s*(B*‖k‖^2+1) = ε/4 := by simp only [s]; field_simp
    nlinarith
  have h₁ : Tendsto (fun n => (ψ n (v + s • k) - ψ n v)/s) atTop (𝓝 ((φ (v + s • k) - φ v)/s)) :=
    ((h _).sub (h _)).div_const s
  filter_upwards [Metric.tendsto_nhds.mp h₁ (ε/4) (by positivity)] with n hn
  rw [Real.dist_eq] at hn ⊢
  have k₁ := abs_le.mp ((key (hψ n) hs).trans hsB)
  have k₂ := abs_le.mp ((key hφ hs).trans hsB)
  have k₃ := abs_lt.mp hn
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem testL_conv {ψ : ℕ → Density} (hψ : ∀ n, Mild (ψ n) B) (hφ : Mild φ B)
    (h : ∀ v, Tendsto (fun n => ψ n v) atTop (𝓝 (φ v))) (z : Pair) (i : Fin 3) :
    Tendsto (fun n => testL (ψ n) z i) atTop (𝓝 (testL φ z i)) := by
  simp only [testL_component (hψ _).smooth,testL_component hφ.smooth]
  exact ((gradient_conv hψ hφ h _ _).sub (gradient_conv hψ hφ h _ _)).div_const 2

theorem wide_good (hl : -4 ≤ γ) (hg : γ < 0) (hb : Good b) : Wide γ (.boltzmann b) := by
  refine ⟨(extends_good hl hg hb).bound,fun ψ φ B hψ hφ hv u hu hD => ?_⟩
  obtain ⟨A,hA,h⟩ := boltz_majorant hl hg hb B (mass u + energy u)
  obtain ⟨h₁,_⟩ := h u hu le_rfl hD
  refine Tendsto.div_const (tendsto_integral_of_dominated_convergence _ (fun n => ?_) h₁.abs
    (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)) 4
  · exact (((rate_meas hb.meas).mul ((incoming_meas hu.1).sub (outgoing_meas hu.1))).mul
      (hψ n).jump_meas).aestronglyMeasurable
  · have h0 : 0 ≤ jumpBound B z := (abs_nonneg _).trans (jump_le (hψ n) z)
    rw [Real.norm_eq_abs,fluxDensity,abs_mul,abs_mul (rateAt (power γ b) z * (incoming u z - outgoing u z)),
      abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (jump_le (hψ n) z) (abs_nonneg _)
  · simp only [fluxDensity]
    exact (jump_conv hv z).const_mul _

theorem gradient_le (hφ : Mild φ B) (p : Pair) : ‖testL φ p‖ ≤ 2*B*(‖p.2‖ * min ‖p.2‖ 1) := by
  have hB := hφ.nn
  refine le_of_sq_le_sq ?_ (by positivity)
  have hi (i : Fin 3) := pow_le_pow_left₀ (abs_nonneg _)
    (testL_component_bound hφ.smooth hφ.nn hφ.der hφ.lip p i) 2
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,Fin.sum_univ_three]
  have := hi 0
  have := hi 1
  have := hi 2
  have : 0 ≤ (B*(‖p.2‖ * min ‖p.2‖ 1))^2 := sq_nonneg _
  nlinarith

theorem landau_majorant (hl : -4 ≤ γ) (hg : γ < 0) (B : ℝ) (hu : Admissible u)
    (hD : productionL γ u < ⊤) (hB : 0 ≤ B) :
    Integrable (fun p : Pair => ‖p.2‖ ^ γ * ‖selected u p‖ * (2*B*(‖p.2‖ * min ‖p.2‖ 1))) := by
  obtain ⟨K₀,hK₀,hgr₀⟩ := heavy_growth hl hg (2*B) 1 zero_lt_one
  have hqi := (growth_int (heavy_meas γ (2*B)) (heavy_nn γ (2*B)) hK₀ hgr₀ hu).1
  exact (landau_weighted hu hD (y := fun p : Pair => 2*B*(‖p.2‖ * min ‖p.2‖ 1)) (by fun_prop)
    (fun p => by positivity) (W := fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ => le_rfl)
    (heavy_meas γ (2*B)) (heavy_nn γ (2*B)) (fun p _ => by rw [one_mul]; exact le_rfl) hqi).1

theorem flux_le (hφ : Mild φ B) (γ : ℝ) (u : Density) (p : Pair) :
    ‖inner ℝ ((-(‖p.2‖ ^ γ)) • selected u p) (testL φ p)‖ ≤
      ‖p.2‖ ^ γ * ‖selected u p‖ * (2*B*(‖p.2‖ * min ‖p.2‖ 1)) := by
  rw [Real.norm_eq_abs]
  exact (inner_bound γ u φ p).trans (mul_le_mul_of_nonneg_left (gradient_le hφ p) (by positivity))

theorem wide_landau (hl : -4 ≤ γ) (hg : γ < 0) : Wide γ .landau := by
  refine ⟨(extends_landau hl hg).bound,fun ψ φ B hψ hφ hv u hu hD => ?_⟩
  have hpm : Measurable (fun z : Pair => ‖z.2‖ ^ γ) := by fun_prop
  refine Tendsto.const_mul 2 (tendsto_integral_of_dominated_convergence _ (fun n => ?_)
    (landau_majorant hl hg B hu hD hφ.nn) (fun n => ae_of_all _ (flux_le (hψ n) γ u)) (ae_of_all _ fun p => ?_))
  · exact ((hpm.neg.smul (selected_meas hu.1)).inner (Weak.testL_meas (hψ n).smooth)).aestronglyMeasurable
  · simp only [vel_inner]
    have hi := testL_conv hψ hφ hv p
    exact (((hi 0).const_mul _).add ((hi 1).const_mul _)).add ((hi 2).const_mul _)

/-- A kernel without collisions. -/
theorem idle_rate (hb : Angular b) (h0 : angularMoment b 2 = 0) :
    ∀ᵐ z ∂collisionLaw, rateAt (power γ b) z = 0 := by
  have hsm : Measurable fun θ => ENNReal.ofReal (b θ * θ^(2:ℝ) * Real.sin θ/2) :=
    (((hb.1.mul (by fun_prop)).mul Real.measurable_sin).div_const 2).ennreal_ofReal
  have h₁ := (setLIntegral_eq_zero_iff measurableSet_Ioo hsm).mp h0
  let g (θ : ℝ) := max 0 (b θ)
  have hgm : Measurable g := measurable_const.max hb.1
  have h₂ : (∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (g θ * Real.sin θ/2)) = 0 := by
    have hgs : Measurable fun θ => ENNReal.ofReal (g θ * Real.sin θ/2) :=
      ((hgm.mul Real.measurable_sin).div_const 2).ennreal_ofReal
    rw [setLIntegral_eq_zero_iff measurableSet_Ioo hgs]
    filter_upwards [h₁] with θ hθ hm
    have h₃ := ENNReal.ofReal_eq_zero.mp (hθ hm)
    have h₄ := Real.sin_pos_of_pos_of_lt_pi hm.1 hm.2
    have h₅ : 0 < θ^(2:ℝ) := Real.rpow_pos_of_pos hm.1 _
    have h₆ : b θ ≤ 0 := by
      by_contra hn
      push Not at hn
      have : 0 < b θ * θ^(2:ℝ) * Real.sin θ/2 := by positivity
      linarith
    simp only [g,max_eq_left h₆,zero_mul,zero_div,ENNReal.ofReal_zero]
  have hm : Measurable (fun z : Collision => ENNReal.ofReal (g (impact z))) := (hgm.comp impact_meas).ennreal_ofReal
  have h₃ : (∫⁻ z, ENNReal.ofReal (g (impact z)) ∂collisionLaw) = 0 := by
    have := sphere_prob
    rw [collisionLaw,lintegral_prod _ hm.aemeasurable]
    refine (lintegral_congr_ae (pair_norm_pos.mono fun p hp => ?_)).trans (lintegral_zero)
    exact (sphere_angle hgm (fun θ => le_max_left _ _) (norm_pos_iff.mp hp)).trans h₂
  filter_upwards [(lintegral_eq_zero_iff hm).mp h₃] with z hz
  have : g (impact z) = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hz) (le_max_left _ _)
  change ‖z.1.2‖ ^ γ * g (impact z) = 0
  rw [this,mul_zero]

theorem wide_admits (hl : -4 ≤ γ) (hg : γ < 0) {K : Dynamics} (hK : Admits K) : Wide γ K := by
  cases K with
  | landau => exact wide_landau hl hg
  | boltzmann b =>
    have hb : Angular b := hK
    rcases (zero_le (a := angularMoment b 2)).eq_or_lt with h0|h0
    · have hz (φ u : Density) : pairing γ (.boltzmann b) φ u = 0 := by
        change (∫ z, fluxDensity γ b φ u z ∂collisionLaw)/4 = 0
        rw [integral_eq_zero_of_ae ((idle_rate (γ := γ) hb h0.symm).mono fun z hz => by
          simp only [fluxDensity,hz,zero_mul,Pi.zero_apply]),zero_div]
      refine ⟨fun B M => ⟨0,le_rfl,fun φ _ u _ _ _ => by rw [hz]; simp⟩,fun ψ φ B _ _ _ u _ _ => ?_⟩
      simp only [hz]
      exact tendsto_const_nhds
    · obtain ⟨h₁,h₂⟩ := wide_good hl hg (good_of_angular hb h0)
      simp only [pairing,pairing_max,prodD,power_max] at h₁ h₂
      exact ⟨h₁,h₂⟩

/-- Convergence with a quadratic weight follows from weak convergence and convergence of the energy. -/
theorem moment_weak {g : ℕ → Density} {u : Density} (hg : ∀ n, Admissible (g n)) (hu : Admissible u)
    (hw : WeakL1 g u) (he : Tendsto (fun n => energy (g n)) atTop (𝓝 (energy u))) {ψ : Density} {C : ℝ}
    (hψ : Measurable ψ) (hb : ∀ v, |ψ v| ≤ C*(1+‖v‖^2)) :
    Tendsto (fun n => ∫ v, ψ v * g n v) atTop (𝓝 (∫ v, ψ v * u v)) := by
  have hmom {w : Density} (hw : Admissible w) : (∫ v, (1+‖v‖^2) * w v) = mass w + energy w := by
    have e : (fun v => (1+‖v‖^2) * w v) = fun v => w v + ‖v‖^2 * w v := by ext v; ring
    rw [e,integral_add hw.2.2.1 hw.2.2.2]
    rfl
  let χ (ρ : ℝ) (v : Vel) := if ρ ≤ ‖v‖ then 0 else 1+‖v‖^2
  have hχm (ρ : ℝ) : Measurable (χ ρ) := Measurable.ite (measurableSet_le measurable_const measurable_norm)
    measurable_const (by fun_prop)
  have hχb (ρ : ℝ) (v) : |χ ρ v| ≤ 1+ρ^2 := by
    simp only [χ]
    split_ifs with h
    · rw [abs_zero]
      positivity
    · rw [abs_of_nonneg (by positivity)]
      have := pow_le_pow_left₀ (norm_nonneg v) (not_le.mp h).le 2
      linarith
  have hsplit {w : Density} (hw : Admissible w) (ρ : ℝ) :
      (∫ v, outer ρ v * w v) = mass w + energy w - ∫ v, χ ρ v * w v := by
    rw [← hmom hw,← integral_sub (moment_int hw) (bounded_int hw.2.2.1 (hχm ρ) (hχb ρ))]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [outer,χ]
    split_ifs <;> ring
  have htail : ∀ ε > 0, ∃ ρ, ∃ N, ∀ n ≥ N, ∫ v, outer ρ v * g n v ≤ ε := by
    intro ε hε
    obtain ⟨m,hm⟩ := ((outer_vanish hu).eventually (gt_mem_nhds hε)).exists
    have h₁ : Tendsto (fun n => ∫ v, outer m v * g n v) atTop (𝓝 (∫ v, outer m v * u v)) := by
      simp only [hsplit hu,hsplit (hg _)]
      exact ((mass_limit hw).add he).sub (hw (χ m) (hχm m) ⟨_,hχb m⟩)
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h₁.eventually (gt_mem_nhds hm))
    exact ⟨m,N,fun n hn => (hN n hn).le⟩
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hb 0)
    simpa using this
  let ψ' (v : Vel) := ψ v/(C+1)
  have h₁ : Tendsto (fun n => ∫ v, ψ' v * g n v) atTop (𝓝 (∫ v, ψ' v * u v)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨ρ,N,hN⟩ := htail (ε/8) (by positivity)
    obtain ⟨m,hm₁,hm₂⟩ := (((outer_vanish hu).eventually (gt_mem_nhds (show 0 < ε/8 by positivity))).and
      (eventually_ge_atTop ⌈ρ⌉₊)).exists
    have hρ : ρ ≤ m := (Nat.le_ceil ρ).trans (Nat.cast_le.mpr hm₂)
    let θ (v : Vel) := if (m:ℝ) ≤ ‖v‖ then 0 else ψ' v
    have hψ'm : Measurable ψ' := hψ.div_const _
    have hψ'b (v) : |ψ' v| ≤ 1+‖v‖^2 := by
      simp only [ψ']
      rw [abs_div,abs_of_pos (by linarith : 0 < C+1),div_le_iff₀ (by linarith)]
      have : 0 ≤ 1+‖v‖^2 := by positivity
      linarith [hb v]
    have hθm : Measurable θ := Measurable.ite (measurableSet_le measurable_const measurable_norm)
      measurable_const hψ'm
    have hθb (v) : |θ v| ≤ 1+(m:ℝ)^2 := by
      simp only [θ]
      split_ifs with h
      · rw [abs_zero]
        positivity
      · have := pow_le_pow_left₀ (norm_nonneg v) (not_le.mp h).le 2
        linarith [hψ'b v]
    have hdiff {w : Density} (hw' : Admissible w) :
        |(∫ v, ψ' v * w v) - ∫ v, θ v * w v| ≤ ∫ v, outer m v * w v := by
      have i₁ : Integrable (fun v => ψ' v * w v) := (moment_int hw').mono' (hψ'm.mul hw'.1).aestronglyMeasurable
        (ae_of_all _ fun v => by
          rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw'.2.1 v)]
          exact mul_le_mul_of_nonneg_right (hψ'b v) (hw'.2.1 v))
      have i₂ := bounded_int hw'.2.2.1 hθm hθb
      rw [← integral_sub i₁ i₂,← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (outer_int hw' m) (ae_of_all _ fun v => ?_)
      rw [← sub_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw'.2.1 v)]
      refine mul_le_mul_of_nonneg_right ?_ (hw'.2.1 v)
      simp only [θ,outer]
      split_ifs
      · rw [sub_zero]
        exact hψ'b v
      · simp
    filter_upwards [Metric.tendsto_nhds.mp (hw θ hθm ⟨_,hθb⟩) (ε/8) (by positivity),eventually_ge_atTop N] with n hn hnN
    rw [Real.dist_eq] at hn ⊢
    have k₁ := (hdiff (hg n)).trans ((integral_mono (outer_int (hg n) m) (outer_int (hg n) ρ) fun v =>
      mul_le_mul_of_nonneg_right (outer_mono hρ v) ((hg n).2.1 v)).trans (hN n hnN))
    have k₂ := (hdiff hu).trans hm₁.le
    have k₃ := abs_le.mp k₁
    have k₄ := abs_le.mp k₂
    have k₅ := abs_lt.mp hn
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have h₂ := h₁.const_mul (C+1)
  have e (w : Density) : (C+1) * (∫ v, ψ' v * w v) = ∫ v, ψ v * w v := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [ψ']
    field_simp
  simpa only [e] using h₂

end Unique

end Kinetic
end
