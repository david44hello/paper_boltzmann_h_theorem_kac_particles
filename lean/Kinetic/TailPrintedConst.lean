module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailPrintedDescent

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed
open Tail Graze Weak

variable {b : ℝ → ℝ} {γ A K R M : ℝ} {u : Density}

def fineAngle (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem fine_pos (n : ℕ) : 0 < fineAngle n := by unfold fineAngle; positivity
theorem fine_limit : Tendsto fineAngle atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem bow_pos {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) Real.pi) : 0 < bow θ := lt_min hθ.1 (sub_pos.mpr hθ.2)

theorem rate_limit (hb : Good b) (hR : 0 < R) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => levelRate (trim (fineAngle n) b) R x) atTop (𝓝 (levelRate b R x)) := by
  refine tendsto_integral_of_dominated_convergence (fun θ => b θ * lossLevel R x (bow θ) * Real.sin θ/2)
    (fun n => (rate_integrable (soft_trim hb _) hR hx).aestronglyMeasurable) (rate_integrable (soft_good hb) hR hx) (fun n => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have h₁ := Real.sin_pos_of_mem_Ioo hθ
    have h₃ := lossLevel_nn hR hx (bow_range hθ).1
    have h₄ := trim_nn hb.nn (fineAngle n) θ
    have h₅ := trim_le hb.nn (fineAngle n) θ
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [fine_limit.eventually (gt_mem_nhds (bow_pos hθ))] with n hn
    simp only [trim,if_pos hn]

/-- The far part without the cut-offs. -/
theorem far_limit (hl : -4 ≤ γ) (hg : γ < 0) (hb : Good b) (hK : 1 ≤ K) (hA : 4*K ≤ A) (hR : A ≤ R) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : 2^33*ρ ≤ A) {ζ : Pair → ℝ} (hζ : Split K ζ) (hζm : Measurable ζ)
    (hζr : ∀ c k l : Vel, ‖l‖ = ‖k‖ → ζ (c,l) = ζ (c,k)) (hu : Admissible u) (h1 : mass u = 1)
    (hM : mass u + energy u ≤ M) (hr : 2*M ≤ ρ^2) (hD : productionB (power γ b) u < ⊤) :
    (∫ z, ζ z.1 * fluxDensity γ b (phiR R) u z ∂collisionLaw) ≤
      2*M*(2^86/A^2+2^35/K^2) * (∫ v, speedRate γ b A R v * u v) - 1/2^31 * (∫ v, speedRate γ b A R v * u v) +
      2*M^2*(2^15*(bowMoment b).toReal*A^12/R^10) := by
  have hA1 : 1 ≤ A := by linarith
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hSb := soft_good hb
  have hf := flux_int hl hg hb hR1 hu hD
  -- the flux
  have hT : Tendsto (fun n : ℕ => ∫ z, (farZ ζ n z.1 * if fineAngle n < bow (impact z) then 1 else 0) * fluxDensity γ b (phiR R) u z ∂collisionLaw)
      atTop (𝓝 (∫ z, ζ z.1 * fluxDensity γ b (phiR R) u z ∂collisionLaw)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => |fluxDensity γ b (phiR R) u z|)
      (fun n => (far_flux_level hg hb hK hR0 (fine_pos n) (Nat.cast_nonneg n) hζ hζm hζr hu).1.aestronglyMeasurable) hf.abs (fun n => ae_of_all _ fun z => ?_) ?_
    · obtain ⟨h₁,h₂,-⟩ := farZ_bounds hζ n z.1
      rw [Real.norm_eq_abs,abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      split_ifs
      · rw [mul_one,abs_of_nonneg h₁]; exact h₂
      · rw [mul_zero,abs_zero]; exact zero_le_one
    · filter_upwards [impact_regular] with z hz
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨m,hm⟩ := exists_nat_ge (Tail.pairEnergy z.1)
      filter_upwards [fine_limit.eventually (gt_mem_nhds (bow_pos hz.1)),eventually_ge_atTop m] with n hn hmn
      have : Tail.pairEnergy z.1 ≤ n := hm.trans (by exact_mod_cast hmn)
      rw [if_pos hn,farZ,if_pos this,mul_one,mul_one]
  -- the loss
  let g (n : ℕ) (v : Vel) := if A ≤ ‖v‖ ∧ ‖v‖^2 ≤ (n:ℝ)-ρ^2 then ‖v‖^γ*levelRate (trim (fineAngle n) b) R ‖v‖ else 0
  have hY : Tendsto (fun n => ∫ v, g n v * u v) atTop (𝓝 (∫ v, speedRate γ b A R v * u v)) := by
    have hgm (n) : Measurable (g n) := Measurable.ite
      ((measurableSet_le measurable_const measurable_norm).inter (measurableSet_le (measurable_norm.pow_const 2) measurable_const))
      ((by fun_prop : Measurable fun v : Vel => ‖v‖^γ).mul ((rate_meas (soft_trim hb _) R).comp measurable_norm)) measurable_const
    refine tendsto_integral_of_dominated_convergence (fun v => speedRate γ b A R v * u v)
      (fun n => ((hgm n).mul hu.1).aestronglyMeasurable) (speed_int hSb hg hA1 hR0 hu) (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => ?_)
    · have h0 := (rate_bounds (soft_trim hb (fineAngle n)) hR0 (norm_nonneg v)).1
      have hn : 0 ≤ g n v := by simp only [g]; split_ifs <;> positivity
      rw [Real.norm_of_nonneg (mul_nonneg hn (hu.2.1 v))]
      refine mul_le_mul_of_nonneg_right ?_ (hu.2.1 v)
      simp only [g]
      by_cases hc : A ≤ ‖v‖ ∧ ‖v‖^2 ≤ (n:ℝ)-ρ^2
      · rw [if_pos hc,speedRate,if_pos hc.1]
        exact mul_le_mul_of_nonneg_left (rate_mono hSb (soft_trim hb _) (trim_le hb.nn _) hR0 (norm_nonneg v)) (by positivity)
      · rw [if_neg hc]; exact (speed_bounds hSb hg hA1 hR0 v).1
    · refine Tendsto.mul_const _ ?_
      by_cases hv : A ≤ ‖v‖
      · rw [speedRate,if_pos hv]
        refine ((rate_limit hb hR0 (norm_nonneg v)).const_mul (‖v‖^γ)).congr' ?_
        obtain ⟨m,hm⟩ := exists_nat_ge (‖v‖^2+ρ^2)
        filter_upwards [eventually_ge_atTop m] with n hn
        have : (m:ℝ) ≤ n := by exact_mod_cast hn
        simp only [g]
        rw [if_pos ⟨hv,by linarith⟩]
      · rw [speedRate,if_neg hv]
        refine tendsto_const_nhds.congr fun n => ?_
        simp only [g]
        rw [if_neg fun h => hv h.1]
  refine le_of_tendsto_of_tendsto' hT ((tendsto_const_nhds.sub (hY.const_mul (1/2^31))).add tendsto_const_nhds) fun n => ?_
  obtain ⟨-,h₂,h₃⟩ := far_flux_level hg hb hK hR0 (fine_pos n) (Nat.cast_nonneg n) hζ hζm hζr hu
  rw [h₃]
  exact far_total hl hg hb hK hA hR (fine_pos n) hρ0 hρ hζ hu h1 hM hr h₂

theorem root_share {X P τ : ℝ} (hX : 0 ≤ X) (hP : 0 ≤ P) (hτ : 0 < τ) : 2*Real.sqrt X*Real.sqrt P ≤ τ*X + P/τ := by
  have h₁ := Real.sq_sqrt hX
  have h₂ := Real.sq_sqrt hP
  have e : τ*X + P/τ - 2*Real.sqrt X*Real.sqrt P = (τ*Real.sqrt X - Real.sqrt P)^2/τ := by
    rw [sub_sq,mul_pow,h₁,h₂]; field_simp; ring
  have : 0 ≤ (τ*Real.sqrt X - Real.sqrt P)^2/τ := by positivity
  linarith

theorem moment_pos (hb : Good b) : 0 < (bowMoment b).toReal :=
  ENNReal.toReal_pos ((exchange_pos hb).trans_le (exchange_le hb)).ne' hb.fin.ne

/-- The arithmetic of the constants. -/
theorem descent_arith {q a₁ a₂ w τ c₃ C Y D P I R δ F N Z : ℝ} (hτ : 0 < τ) (hR : 0 < R) (hY : 0 ≤ Y) (hD : 0 ≤ D) (hP : 0 ≤ P) (hI : 0 ≤ I)
    (hq : 0 ≤ q) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hw : 0 ≤ w) (hc₃ : 0 ≤ c₃) (hτa : τ*(q*a₁) = 1/2^33) (hC : C = w + τ*(q*a₂) + 2*c₃ + 1/τ)
    (hδ : δ ≤ 1/2^33) (hnear : I ≤ a₁*Y + a₂/R) (hfar : F ≤ δ*Y - 1/2^31*Y + w/R)
    (hN : N ≤ 2*Real.sqrt (q*I)*Real.sqrt P + 2*(c₃/R)*Real.sqrt D) (hZ : Z = N + F) :
    Z/4 ≤ -(1/2^34)*Y + C/R*(1+D) + C*P := by
  have h₀ : 0 ≤ 1/τ := by positivity
  have h₁ : 0 ≤ τ*(q*a₂) := by positivity
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have e₁ : 2*Real.sqrt (q*I)*Real.sqrt P ≤ 1/2^33*Y + τ*(q*a₂)/R + P/τ := by
    refine (root_share (mul_nonneg hq hI) hP hτ).trans ?_
    have h₂ : τ*(q*I) ≤ τ*(q*(a₁*Y + a₂/R)) := by gcongr
    have h₃ : τ*(q*(a₁*Y + a₂/R)) = τ*(q*a₁)*Y + τ*(q*a₂)/R := by ring
    rw [h₃,hτa] at h₂
    linarith
  have e₂ : 2*(c₃/R)*Real.sqrt D ≤ 2*(c₃/R)*(1+D) := by
    have : Real.sqrt D ≤ 1+D := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    gcongr
  have e₃ : δ*Y ≤ 1/2^33*Y := mul_le_mul_of_nonneg_right hδ hY
  have e₄ : w/R + τ*(q*a₂)/R + 2*(c₃/R)*(1+D) ≤ C/R*(1+D) := by
    have h₂ : 0 ≤ (w + τ*(q*a₂))/R*D := by positivity
    have h₃ : 0 ≤ 1/τ/R*(1+D) := by positivity
    have h₄ : C/R*(1+D) = (w + τ*(q*a₂))/R*D + (w/R + τ*(q*a₂)/R) + 2*(c₃/R)*(1+D) + 1/τ/R*(1+D) := by rw [hC]; ring
    linarith
  have e₅ : P/τ ≤ C*P := by
    have h₂ : 1/τ ≤ C := by rw [hC]; linarith
    calc P/τ = 1/τ*P := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ hP
  have e₆ : 0 ≤ C/R*(1+D) := by positivity
  have e₇ : 0 ≤ C*P := mul_nonneg hC0 hP
  rw [hZ]
  norm_num at e₁ e₃ hfar ⊢
  linarith

/-- The inequality of Lemma 6.4 at one time. -/
theorem descent_level (hl : -4 ≤ γ) (hg : γ < 0) (hb : Good b) (E : ℝ) : ∃ A c₁ C : ℝ, 1 ≤ A ∧ 0 < c₁ ∧ 0 ≤ C ∧
    ∀ R, A ≤ R → ∀ u, Admissible u → mass u = 1 → energy u = E → productionB (power γ b) u < ⊤ →
      (∫ z, fluxDensity γ b (phiR R) u z ∂collisionLaw)/4 ≤ -c₁*(∫ v, speedRate γ b A R v * u v) +
        C/R^10*(1+(productionB (power γ b) u).toReal) + C*(levelPart γ b R u).toReal := by
  have hS := moment_pos hb
  generalize hSe : (bowMoment b).toReal = S at hS
  obtain ⟨M,hMe⟩ : ∃ M : ℝ, M = 1+|E| := ⟨_,rfl⟩
  have hM1 : 1 ≤ M := by rw [hMe]; linarith [abs_nonneg E]
  have hM0 : 0 < M := by linarith
  obtain ⟨ρ,hρe⟩ : ∃ ρ : ℝ, ρ = Real.sqrt (2*M)+1 := ⟨_,rfl⟩
  have hρ0 : 0 < ρ := by rw [hρe]; positivity
  have hρ2 : 2*M ≤ ρ^2 := by rw [hρe]; nlinarith [Real.sq_sqrt (show 0 ≤ 2*M by linarith),Real.sqrt_nonneg (2*M)]
  obtain ⟨K,hKe⟩ : ∃ K : ℝ, K = 2^36*M := ⟨_,rfl⟩
  have hK : 1 ≤ K := by rw [hKe]; linarith
  have hK0 : 0 < K := by linarith
  obtain ⟨A,hA,hAρ,hAM⟩ : ∃ A : ℝ, 4*K ≤ A ∧ 2^33*ρ ≤ A ∧ 2^62*M ≤ A :=
    ⟨max (4*K) (max (2^33*ρ) (2^62*M)),le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  have hδ : 2*M*(2^86/A^2+2^35/K^2) ≤ 1/2^33 := by
    have h₁ : 2*M*(2^86/A^2) ≤ 1/2^37 := by
      have : (2^62*M)^2 ≤ A^2 := pow_le_pow_left₀ (by positivity) hAM 2
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h₂ : 2*M*(2^35/K^2) ≤ 1/2^36 := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),hKe]
      nlinarith
    rw [mul_add]
    norm_num at h₁ h₂ ⊢
    linarith
  obtain ⟨ζ,hζ,hζs,hζr⟩ := split_exists hK
  have hζm : Measurable ζ := hζs.continuous.measurable
  obtain ⟨q,hqe⟩ : ∃ q : ℝ, q = 2^57*S := ⟨_,rfl⟩
  have hq : 0 < q := by rw [hqe]; positivity
  obtain ⟨a₁,ha₁e⟩ : ∃ a₁ : ℝ, a₁ = 2*M*((2*K)^4*2^22/S) := ⟨_,rfl⟩
  have ha₁ : 0 < a₁ := by rw [ha₁e]; positivity
  obtain ⟨a₂,ha₂e⟩ : ∃ a₂ : ℝ, a₂ = 2*M^2*((2*K)^4*2^11*A^10) := ⟨_,rfl⟩
  have ha₂ : 0 ≤ a₂ := by rw [ha₂e]; positivity
  obtain ⟨w,hwe⟩ : ∃ w : ℝ, w = 2*M^2*(2^15*S*A^12) := ⟨_,rfl⟩
  have hw : 0 ≤ w := by rw [hwe]; positivity
  obtain ⟨τ,hτe⟩ : ∃ τ : ℝ, τ = 1/2^33/(q*a₁) := ⟨_,rfl⟩
  have hτ : 0 < τ := by rw [hτe]; positivity
  have hτa : τ*(q*a₁) = 1/2^33 := by rw [hτe]; exact div_mul_cancel₀ _ (mul_pos hq ha₁).ne'
  obtain ⟨c₃,hc₃e⟩ : ∃ c₃ : ℝ, c₃ = Real.sqrt (2*(96*(32*K^2)^5)^2*S*((2*K)^4*1)) := ⟨_,rfl⟩
  have hc₃ : 0 ≤ c₃ := by rw [hc₃e]; exact Real.sqrt_nonneg _
  obtain ⟨C,hCe⟩ : ∃ C : ℝ, C = w + τ*(q*a₂) + 2*c₃ + 1/τ := ⟨_,rfl⟩
  have hC : 0 ≤ C := by rw [hCe]; positivity
  refine ⟨A,1/2^34,C,hA1,by norm_num,hC,fun R hR u hu h1 hE hD => ?_⟩
  have hR0 : 0 < R := by linarith
  have hM : mass u + energy u ≤ M := by rw [h1,hE,hMe]; linarith [le_abs_self E]
  have hf := flux_int hl hg hb (hA1.trans hR) hu hD
  obtain ⟨n₁,n₂⟩ := near_flux_level hl hg hb hK hR0 hζ hζm hu hD
  have hζf : Integrable (fun z => ζ z.1 * fluxDensity γ b (phiR R) u z) collisionLaw := by
    refine (hf.sub n₁).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.sub_apply]; ring
  have hsum : (∫ z, fluxDensity γ b (phiR R) u z ∂collisionLaw) = (∫ z, (1 - ζ z.1) * fluxDensity γ b (phiR R) u z ∂collisionLaw) +
      ∫ z, ζ z.1 * fluxDensity γ b (phiR R) u z ∂collisionLaw := by
    rw [← integral_add n₁ hζf]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  have hfar := far_limit hl hg hb hK hA hR hρ0 hAρ hζ hζm hζr hu h1 hM hρ2 hD
  have hnear := near_total hl hg hb (moment_pos hb) hK hA1 hR hu h1 hM
  have hY : 0 ≤ ∫ v, speedRate γ b A R v * u v :=
    integral_nonneg fun v => mul_nonneg (speed_bounds (soft_good hb) hg hA1 hR0 v).1 (hu.2.1 v)
  have hI0 : 0 ≤ ∫ p : Pair, nearW γ K R p * binaryDensity u p :=
    integral_nonneg fun p => mul_nonneg (nearW_le hl hg hK R p).1 (binary_nn hu p)
  have hR10 : 0 < R^10 := by positivity
  rw [binary_total,h1,one_pow] at n₂
  rw [hSe] at hfar hnear n₂
  have hroot : Real.sqrt (2*(96*(32*K^2)^5/R^10)^2*S*((2*K)^4*1)) = c₃/R^10 := by
    have : 2*(96*(32*K^2)^5/R^10)^2*S*((2*K)^4*1) = 2*(96*(32*K^2)^5)^2*S*((2*K)^4*1)/(R^10)^2 := by field_simp
    rw [this,Real.sqrt_div (by positivity),Real.sqrt_sq hR10.le,hc₃e]
  rw [hroot,← hqe] at n₂
  refine descent_arith (w := w) (a₁ := a₁) (a₂ := a₂) (q := q) (c₃ := c₃) (τ := τ) hτ hR10 hY ENNReal.toReal_nonneg ENNReal.toReal_nonneg hI0 hq.le ha₁.le ha₂ hw hc₃ hτa hCe hδ ?_ ?_
    ((le_abs_self _).trans n₂) hsum
  · refine hnear.trans (le_of_eq ?_)
    rw [ha₁e,ha₂e]; ring
  · refine hfar.trans (le_of_eq ?_)
    rw [hwe]; ring

end Kinetic.Printed
end
