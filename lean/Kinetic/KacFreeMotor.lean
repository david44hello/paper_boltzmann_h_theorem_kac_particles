module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFreeSolve
public import Kinetic.KacGrazeFlux
public import Kinetic.KacLowerB
public import Kinetic.KacCore

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Free
open Weak

variable {γ A C θ : ℝ} {b : ℝ → ℝ} {g : Density} {u : Vel} {m : ℕ} {φ : Fin m → Density} {ψ : (Fin m → ℝ) → ℝ}

/-- The part of the total rate above the level `M`. -/
def lost (γ : ℝ) (b : ℝ → ℝ) (M : ℕ) (p : Pair) : ℝ :=
  ∫ σ, (rateAt (power γ b) (p,σ) - Kac.soft γ b M (p,σ)) ∂sphereLaw

theorem speed_quad (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 0 ≤ x) :
    x^γ ≤ (1 + 1/(4*δ)) + δ*x^2 := by
  have h₁ : x^γ ≤ 1 + x := by
    rcases le_total x 1 with h|h
    · have := Real.rpow_le_one hx h h0
      linarith
    · have h₁ : x^γ ≤ x^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le h h1
      rw [Real.rpow_one] at h₁
      linarith
  have h₂ : x ≤ 1/(4*δ) + δ*x^2 := by
    have : 1/(4*δ) + δ*x^2 - x = (2*δ*x-1)^2/(4*δ) := by field_simp; ring
    have h₃ : 0 ≤ (2*δ*x-1)^2/(4*δ) := by positivity
    linarith
  linarith

theorem soft_le (M : ℕ) (z : Collision) : 0 ≤ Kac.soft γ b M z ∧ Kac.soft γ b M z ≤ rateAt (power γ b) z :=
  ⟨(calm_rate M z).1,mul_le_of_le_one_left (rate_nonneg _ _ _)
    ((le_abs_self _).trans (Weak.ind_bound _ _))⟩

theorem lull_eventually_soft (γ : ℝ) (b : ℝ → ℝ) (z : Collision) :
    ∀ᶠ M : ℕ in atTop, Kac.soft γ b M z = rateAt (power γ b) z := by
  filter_upwards [calm_eventually γ b z] with M hM
  rw [Kac.soft,indicator_of_mem hM,one_mul]

/-- The rate in the directions of one relative velocity is integrable. -/
theorem rate_slice (h : Ample γ b A) {p : Pair} (hp : p.2 ≠ 0) :
    Integrable (fun σ => rateAt (power γ b) (p,σ)) sphereLaw ∧
      (∫ σ, rateAt (power γ b) (p,σ) ∂sphereLaw) ≤ A * ‖p.2‖^γ := by
  have hr : 0 ≤ ‖p.2‖^γ := Real.rpow_nonneg (norm_nonneg _) _
  have hm : Measurable (fun σ => rateAt (power γ b) (p,σ)) := (rate_meas h.meas).comp measurable_prodMk_left
  have hle : (∫⁻ σ, ENNReal.ofReal (rateAt (power γ b) (p,σ)) ∂sphereLaw) ≤ ENNReal.ofReal (A * ‖p.2‖^γ) := by
    have e (σ : Direction) : ENNReal.ofReal (rateAt (power γ b) (p,σ)) =
        ENNReal.ofReal (‖p.2‖^γ) * ENNReal.ofReal (max 0 (b (angle p.2 σ))) := ENNReal.ofReal_mul hr
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_comm A,ENNReal.ofReal_mul hr]
    exact mul_le_mul_of_nonneg_left (h.total p.2 hp) (by positivity)
  constructor
  · refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun σ => rate_nonneg _ _ _)]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun σ => rate_nonneg _ _ _) hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg h.nn hr) hle

/-- A bound for the total rate of one relative velocity, with the relative velocity zero included. -/
theorem lost_facts (h : Ample γ b A) : (∀ M, Measurable (lost γ b M)) ∧ (∀ M p, 0 ≤ lost γ b M p) ∧
    (∀ δ > 0, ∃ K, 0 ≤ K ∧ ∀ M p, lost γ b M p ≤ K + δ*‖p.2‖^2) ∧
    ∀ᵐ p : Pair, Tendsto (fun M => lost γ b M p) atTop (𝓝 0) := by
  haveI := sphere_prob
  have hm (M : ℕ) : Measurable (fun z => rateAt (power γ b) z - Kac.soft γ b M z) :=
    (rate_meas h.meas).sub (Kac.soft_meas γ h.meas M)
  refine ⟨fun M => ((hm M).stronglyMeasurable.integral_prod_right' (ν := sphereLaw)).measurable,
    fun M p => integral_nonneg fun σ => sub_nonneg.mpr (soft_le M _).2,fun δ hδ => ?_,?_⟩
  · let A' := A + max 0 (b (Real.pi/2)) + 1
    have hA' : 0 < A' := by
      have := h.nn
      have : 0 ≤ max 0 (b (Real.pi/2)) := le_max_left _ _
      simp only [A']
      linarith
    refine ⟨A'*(1+1/(4*(δ/A'))),by positivity,fun M p => ?_⟩
    have hr : 0 ≤ ‖p.2‖^γ := Real.rpow_nonneg (norm_nonneg _) _
    have h₁ : lost γ b M p ≤ A' * ‖p.2‖^γ := by
      by_cases hp : p.2 = 0
      · have hle (σ : Direction) : rateAt (power γ b) (p,σ) - Kac.soft γ b M (p,σ) ≤ A' * ‖p.2‖^γ := by
          have h₂ : rateAt (power γ b) (p,σ) = ‖p.2‖^γ * max 0 (b (Real.pi/2)) := by
            change ‖p.2‖^γ * max 0 (b (angle p.2 σ)) = _
            simp [angle,hp]
          have h₃ : ‖p.2‖^γ * max 0 (b (Real.pi/2)) ≤ A' * ‖p.2‖^γ := by
            rw [mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ hr
            have := h.nn
            simp only [A']
            linarith
          linarith [(soft_le (γ := γ) (b := b) M (p,σ)).1]
        by_cases hi : Integrable (fun σ => rateAt (power γ b) (p,σ) - Kac.soft γ b M (p,σ)) sphereLaw
        · refine (integral_mono hi (integrable_const _) hle).trans (le_of_eq ?_)
          simp
        · rw [lost,integral_undef hi]
          positivity
      · obtain ⟨i₁,i₂⟩ := rate_slice h hp
        have : lost γ b M p ≤ ∫ σ, rateAt (power γ b) (p,σ) ∂sphereLaw := by
          refine integral_mono_of_nonneg (ae_of_all _ fun σ => sub_nonneg.mpr (soft_le M _).2) i₁ (ae_of_all _ fun σ => ?_)
          exact sub_le_self _ (soft_le M _).1
        refine (this.trans i₂).trans (mul_le_mul_of_nonneg_right ?_ hr)
        have : 0 ≤ max 0 (b (Real.pi/2)) := le_max_left _ _
        simp only [A']
        linarith
    refine h₁.trans ?_
    have h₂ := mul_le_mul_of_nonneg_left (speed_quad h.lo h.hi (show 0 < δ/A' by positivity) (norm_nonneg p.2)) hA'.le
    refine h₂.trans (le_of_eq ?_)
    field_simp
  · filter_upwards [pair_norm_pos] with p hp
    obtain ⟨i₁,_⟩ := rate_slice h (norm_pos_iff.mp hp)
    have := tendsto_integral_of_dominated_convergence (μ := sphereLaw)
      (F := fun (M : ℕ) σ => rateAt (power γ b) (p,σ) - Kac.soft γ b M (p,σ)) (f := fun _ => 0)
      (fun σ => rateAt (power γ b) (p,σ)) (fun M => ((hm M).comp measurable_prodMk_left).aestronglyMeasurable) i₁
      (fun M => ae_of_all _ fun σ => ?_) (ae_of_all _ fun σ => ?_)
    · rw [integral_zero] at this
      exact this
    · rw [Real.norm_of_nonneg (sub_nonneg.mpr (soft_le M _).2)]
      exact sub_le_self _ (soft_le M _).1
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [lull_eventually_soft γ b (p,σ)] with M hM
      rw [hM,sub_self]

/-- The mean of the rate against the state before a collision. -/
theorem rate_before (h : Ample γ b A) {n : ℕ} {Q : Law (n+2)} (hQ : SymmetricProb Q) {f : Collision → ℝ}
    (hf : Measurable f) (h0 : ∀ z, 0 ≤ f z) {F : Pair → ℝ} (hF : ∀ᵐ p : Pair, (∫⁻ σ, ENNReal.ofReal (f (p,σ)) ∂sphereLaw) ≤
      ENNReal.ofReal (F p)) {w : ℝ} (hw : 0 ≤ w) (hW : heavy F Q ≤ ENNReal.ofReal w) :
    Integrable (fun q => f q.1 * before Q q) (fullLaw n) ∧ (∫ q, f q.1 * before Q q ∂fullLaw n) ≤ w := by
  have hb0 (q) : 0 ≤ before Q q := hQ.2.1 _
  have hm : Measurable (fun q : Collision × State n => f q.1 * before Q q) :=
    (hf.comp measurable_fst).mul (hQ.1.comp coord_meas)
  have hle : (∫⁻ q, ENNReal.ofReal (f q.1 * before Q q) ∂fullLaw n) ≤ ENNReal.ofReal w := by
    have h₁ := angle_first (n := n) (f := fun z => ENNReal.ofReal (f z)) hf.ennreal_ofReal
      (h := fun x => ENNReal.ofReal (Q (join x.1 x.2))) (density_meas hQ.1)
    have h₂ : (∫⁻ q, ENNReal.ofReal (f q.1 * before Q q) ∂fullLaw n) =
        ∫⁻ q, ENNReal.ofReal (f q.1) * ENNReal.ofReal (Q (join q.1.1 q.2)) ∂fullLaw n :=
      lintegral_congr fun q => ENNReal.ofReal_mul (h0 _)
    rw [h₂]
    refine h₁.trans_le (le_trans (lintegral_mono_ae ?_) hW)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hF] with x hx
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  have hn (q) : 0 ≤ f q.1 * before Q q := mul_nonneg (h0 _) (hb0 q)
  constructor
  · refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hw hle

/-- The mean total rate is bounded by the energy. -/
theorem rate_whole (h : Ample γ b A) (C : ℝ) : ∃ w, 0 ≤ w ∧ ∀ (n : ℕ) (g : Density) (Q : Law (n+2)), Sober g C Q →
    Integrable (fun q => rateAt (power γ b) q.1 * before Q q) (fullLaw n) ∧
      (∫ q, rateAt (power γ b) q.1 * before Q q ∂fullLaw n) ≤ w := by
  have hA := h.nn
  let K := A*(1+1/(4*(1/(A+1))))
  have hK : 0 ≤ K := by positivity
  refine ⟨K + 4*|C|,by positivity,fun n g Q hQ => ?_⟩
  refine rate_before h hQ.sym (rate_meas h.meas) (fun z => rate_nonneg _ _ _) (F := fun p => A * ‖p.2‖^γ) ?_
    (by positivity) (sober_whole C hK (fun p => ?_) hQ)
  · filter_upwards [pair_norm_pos] with p hp
    obtain ⟨i₁,i₂⟩ := rate_slice h (norm_pos_iff.mp hp)
    rw [← ofReal_integral_eq_lintegral_ofReal i₁ (ae_of_all _ fun σ => rate_nonneg _ _ _)]
    exact ENNReal.ofReal_le_ofReal i₂
  · have h₁ := mul_le_mul_of_nonneg_left (speed_quad h.lo h.hi (show 0 < 1/(A+1) by positivity) (norm_nonneg p.2)) hA
    have h₂ : A*(1/(A+1)*‖p.2‖^2) ≤ 1*‖p.2‖^2 := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [mul_one_div,div_le_one (by positivity)]
      linarith
    rw [mul_add] at h₁
    change A * ‖p.2‖^γ ≤ K + 1*‖p.2‖^2
    linarith

/-- The rate of change of a functional, before the exchange. -/
def push (γ : ℝ) (b : ℝ → ℝ) (ψ : (Fin m → ℝ) → ℝ) (φ : Fin m → Density) {n : ℕ} (Q : Law (n+2)) : ℝ :=
  (∫ q, rateAt (power γ b) q.1 * shift ψ φ q * before Q q ∂fullLaw n)/2

theorem push_int (h : Ample γ b A) (hψ : ContDiff ℝ 1 ψ) (hφ : ∀ i, IsTest (φ i)) (C : ℝ) : ∃ w, 0 ≤ w ∧
    ∀ (n : ℕ) (g : Density) (Q : Law (n+2)), Sober g C Q →
      Integrable (fun q => rateAt (power γ b) q.1 * shift ψ φ q * before Q q) (fullLaw n) ∧
      (∫ q, |rateAt (power γ b) q.1 * shift ψ φ q * before Q q| ∂fullLaw n) ≤ w ∧ |push γ b ψ φ Q| ≤ w := by
  obtain ⟨S,hS,hSb⟩ := shift_all hψ hφ
  obtain ⟨w,hw,hW⟩ := rate_whole h C
  refine ⟨S*w,by positivity,fun n g Q hQ => ?_⟩
  obtain ⟨i₁,i₂⟩ := hW n g Q hQ
  have hle (q : Collision × State n) : |rateAt (power γ b) q.1 * shift ψ φ q * before Q q| ≤
      S * (rateAt (power γ b) q.1 * before Q q) := by
    have h₁ := rate_nonneg γ b q.1
    have h₂ : 0 ≤ before Q q := hQ.sym.2.1 _
    rw [abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg h₂]
    calc _ ≤ rateAt (power γ b) q.1 * S * before Q q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hSb n q) h₁) h₂
      _ = _ := by ring
  have hm : Measurable (fun q : Collision × State n => rateAt (power γ b) q.1 * shift ψ φ q * before Q q) :=
    (((rate_meas h.meas).comp measurable_fst).mul (shift_meas hψ hφ)).mul (hQ.sym.1.comp coord_meas)
  have hi := (i₁.const_mul S).mono' hm.aestronglyMeasurable (ae_of_all _ hle)
  have hab : (∫ q, |rateAt (power γ b) q.1 * shift ψ φ q * before Q q| ∂fullLaw n) ≤ S*w := by
    refine (integral_mono hi.abs (i₁.const_mul S) hle).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left i₂ hS
  refine ⟨hi,hab,?_⟩
  rw [push,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
  have := norm_integral_le_of_norm_le (f := fun q : Collision × State n => rateAt (power γ b) q.1 * shift ψ φ q *
    before Q q) (i₁.const_mul S) (ae_of_all _ hle)
  rw [Real.norm_eq_abs,integral_const_mul] at this
  have h₃ := mul_le_mul_of_nonneg_left i₂ hS
  have h₄ : 0 ≤ S*w := by positivity
  linarith

end Kinetic.Kac.Free
end
