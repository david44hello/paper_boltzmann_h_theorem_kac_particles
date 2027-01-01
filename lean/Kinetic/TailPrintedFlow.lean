module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailPrintedClose
public import Kinetic.MildPairing

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed
open Tail Graze Weak

variable {b : ℝ → ℝ} {γ A K R M N η : ℝ} {u : Density}

/-- The part of large relative velocities and bounded energies. -/
def farZ (ζ : Pair → ℝ) (N : ℝ) (p : Pair) : ℝ := ζ p * (if Tail.pairEnergy p ≤ N then 1 else 0)

theorem farZ_meas {ζ : Pair → ℝ} (h : Measurable ζ) (N : ℝ) : Measurable (farZ ζ N) :=
  h.mul (Measurable.ite (measurableSet_le energy_meas' measurable_const) measurable_const measurable_const)

theorem farZ_bounds {ζ : Pair → ℝ} (h : Split K ζ) (N : ℝ) (p : Pair) : 0 ≤ farZ ζ N p ∧ farZ ζ N p ≤ 1 ∧ farZ ζ N p ≤ ζ p := by
  have h₁ := h.nn p
  have h₂ := h.one p
  unfold farZ
  split_ifs
  · rw [mul_one]; exact ⟨h₁,h₂,le_rfl⟩
  · rw [mul_zero]; exact ⟨le_rfl,zero_le_one,h₁⟩

/-- The exchange of the velocities for the part of large relative velocities. -/
theorem far_flux_level (hg : γ < 0) (hb : Good b) (hK : 1 ≤ K) (hR : 0 < R) (hη : 0 < η) (hN : 0 ≤ N)
    {ζ : Pair → ℝ} (hζ : Split K ζ) (hζm : Measurable ζ)
    (hζr : ∀ c k l : Vel, ‖l‖ = ‖k‖ → ζ (c,l) = ζ (c,k)) (hu : Admissible u) :
    Integrable (fun z => (farZ ζ N z.1 * if η < bow (impact z) then 1 else 0) * fluxDensity γ b (phiR R) u z) collisionLaw ∧
    Integrable (fun p : Pair => farZ ζ N p * (‖p.2‖^γ * pairRate (trim η b) R p) * binaryDensity u p) ∧
    (∫ z, (farZ ζ N z.1 * if η < bow (impact z) then 1 else 0) * fluxDensity γ b (phiR R) u z ∂collisionLaw) =
      ∫ p : Pair, farZ ζ N p * (‖p.2‖^γ * pairRate (trim η b) R p) * binaryDensity u p := by
  let := sphere_prob
  have hβ := trim_rate hb hη
  have hjm := phi_jump_meas R
  have hzm := farZ_meas hζm N
  let Φ (z : Collision) := farZ ζ N z.1 * ‖z.1.2‖^γ * jump (phiR R) z
  have hpm : Measurable (fun z : Collision => ‖z.1.2‖^γ) := by fun_prop
  have hΦm : Measurable Φ := ((hzm.comp measurable_fst).mul hpm).mul hjm
  let C := 96*(N/R^2)^5*(Real.pi/2)*(2*N)
  have hC : 0 ≤ C := by positivity
  have hΦb (z) : |Φ z| ≤ C := by
    obtain ⟨n₀,n₁,n₂⟩ := farZ_bounds hζ N z.1
    have h₄ : 0 ≤ ‖z.1.2‖^γ := Real.rpow_nonneg (norm_nonneg _) _
    rcases le_or_gt ‖z.1.2‖ K with h | h
    · have : farZ ζ N z.1 = 0 := by unfold farZ; rw [hζ.small _ h,zero_mul]
      simp only [Φ,this,zero_mul,abs_zero]; exact hC
    by_cases hE : Tail.pairEnergy z.1 ≤ N
    · have hk : z.1.2 ≠ 0 := norm_pos_iff.mp (by linarith)
      have hj := jump_size hR z.1 hk z.2
      have h₁ : ‖z.1.2‖^γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hK.trans h.le) hg.le
      have h₂ : (fast z.1)^2 ≤ N := (energy_fast z.1).1.trans hE
      have h₃ : ‖z.1.2‖^2 ≤ 2*N := by rw [energy_eq] at hE; nlinarith [sq_nonneg ‖z.1.1‖]
      have h₅ : |jump (phiR R) z| ≤ C := by
        refine hj.trans ?_
        simp only [C]
        gcongr
      simp only [Φ]
      rw [abs_mul,abs_of_nonneg (mul_nonneg n₀ h₄)]
      calc farZ ζ N z.1 * ‖z.1.2‖^γ * |jump (phiR R) z| ≤ 1*1*C := by gcongr
        _ = C := by ring
    · have : farZ ζ N z.1 = 0 := by unfold farZ; rw [if_neg hE,mul_zero]
      simp only [Φ,this,zero_mul,abs_zero]; exact hC
  have hΦs (z) : Φ (reverseCollision z) = -1 * Φ z := by
    have e₁ : ‖(reverseCollision z).1.2‖ = ‖z.1.2‖ := norm_direction_scaled _ _
    have e₂ : ζ (reverseCollision z).1 = ζ z.1 := hζr z.1.1 z.1.2 _ (norm_direction_scaled _ _)
    have e₃ : Tail.pairEnergy (reverseCollision z).1 = Tail.pairEnergy z.1 := Tail.energy_radial z.1.1 z.1.2 _ (norm_direction_scaled _ _)
    have e₄ : farZ ζ N (reverseCollision z).1 = farZ ζ N z.1 := by unfold farZ; rw [e₂,e₃]
    simp only [Φ,e₁,e₄,reverse_jump]
    ring
  obtain ⟨i₁,e₁⟩ := hβ.int hΦm hΦb hu
  obtain ⟨i₂,e₂⟩ := hβ.swap hΦm hΦb hu hΦs (by norm_num)
  have he : (fun z => (farZ ζ N z.1 * if η < bow (impact z) then 1 else 0) * fluxDensity γ b (phiR R) u z) = fun z =>
      trim η b (impact z) * Φ z * incoming u z - trim η b (impact z) * Φ z * outgoing u z := by
    funext z
    simp only [fluxDensity,rate_power hb.nn,trim,Φ]
    split_ifs <;> ring
  have hmean (p : Pair) : 2*(∫ σ, trim η b (angle p.2 σ) * Φ (p,σ) ∂sphereLaw) = farZ ζ N p * (‖p.2‖^γ * pairRate (trim η b) R p) := by
    by_cases hp : p.2 = 0
    · have h₁ : farZ ζ N p = 0 := by unfold farZ; rw [hζ.small p (by rw [hp,norm_zero]; linarith),zero_mul]
      simp [Φ,h₁]
    have hσ : Measurable (fun σ : Direction => jump (phiR R) (p,σ)) := hjm.comp measurable_prodMk_left
    have hturn : axialTurn p.2 p.2 = p.2 :=
      Submodule.reflection_mem_subspace_eq_self (Submodule.subset_span (mem_singleton p.2))
    have h₁ := turn_rate hβ.meas (axialTurn p.2) hturn hσ
    have j₁ := hβ.fint hp hσ (jump_size hR p hp)
    have j₂ : Integrable (fun σ => trim η b (angle p.2 σ) *
        jump (phiR R) (p,dirMap (axialTurn p.2) σ)) sphereLaw :=
      hβ.fint hp (hσ.comp (dirMap_continuous _).measurable) fun σ => jump_size hR p hp _
    have h₂ : pairRate (trim η b) R p = 2 * ∫ σ, trim η b (angle p.2 σ) * jump (phiR R) (p,σ) ∂sphereLaw := by
      have : pairRate (trim η b) R p =
          (∫ σ, trim η b (angle p.2 σ) * jump (phiR R) (p,σ) ∂sphereLaw) +
          ∫ σ, trim η b (angle p.2 σ) * jump (phiR R) (p,dirMap (axialTurn p.2) σ) ∂sphereLaw := by
        rw [← integral_add j₁ j₂]
        refine integral_congr_ae (ae_of_all _ fun σ => ?_)
        simp only [axialJump]
        ring
      rw [this,h₁]
      ring
    have h₃ : (∫ σ, trim η b (angle p.2 σ) * Φ (p,σ) ∂sphereLaw) =
        farZ ζ N p * ‖p.2‖^γ * ∫ σ, trim η b (angle p.2 σ) * jump (phiR R) (p,σ) ∂sphereLaw := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      simp only [Φ]
      ring
    rw [h₃,h₂]
    ring
  have hfar : Integrable (fun p : Pair => farZ ζ N p * (‖p.2‖^γ * pairRate (trim η b) R p) * binaryDensity u p) := by
    have := i₁.integral_prod_left (μ := (volume : Measure Pair)) (ν := sphereLaw)
    refine (this.const_mul 2).congr (ae_of_all _ fun p => ?_)
    have : (∫ σ, trim η b (impact (p,σ)) * Φ (p,σ) * incoming u (p,σ) ∂sphereLaw) =
        (∫ σ, trim η b (angle p.2 σ) * Φ (p,σ) ∂sphereLaw) * binaryDensity u p :=
      integral_mul_const (binaryDensity u p) (fun σ => trim η b (angle p.2 σ) * Φ (p,σ))
    simp only [this,← hmean]
    ring
  rw [he]
  refine ⟨i₁.sub i₂,hfar,?_⟩
  rw [integral_sub i₁ i₂,e₂,e₁]
  have : (∫ p : Pair, farZ ζ N p * (‖p.2‖^γ * pairRate (trim η b) R p) * binaryDensity u p) =
      2 * ∫ p : Pair, (∫ σ, trim η b (angle p.2 σ) * Φ (p,σ) ∂sphereLaw) * binaryDensity u p := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [← hmean]
    ring
  rw [this]
  ring

/-- The energy does not change in a collision. -/
theorem low_jump_neg (R : ℝ) (z : Collision) : jump (lowR R) z = -jump (phiR R) z := by
  obtain ⟨⟨c,k⟩,σ⟩ := z
  have hn : ‖‖k‖ • σ.val‖ = ‖k‖ := norm_direction_scaled k σ
  have e (y : Vel) : ‖c + (1/2:ℝ) • y‖^2 + ‖c - (1/2:ℝ) • y‖^2 = 2*‖c‖^2 + ‖y‖^2/2 := by
    rw [norm_add_sq_real,norm_sub_sq_real,norm_smul]; norm_num; ring
  have h₁ := e (‖k‖ • σ.val)
  have h₂ := e k
  rw [hn] at h₁
  have h₃ : cap*‖c + (1/2:ℝ) • (‖k‖ • σ.val)‖^2 + cap*‖c - (1/2:ℝ) • (‖k‖ • σ.val)‖^2 =
      cap*‖c + (1/2:ℝ) • k‖^2 + cap*‖c - (1/2:ℝ) • k‖^2 := by rw [← mul_add,← mul_add,h₁,h₂]
  simp only [jump,pairTest,lowR]
  linarith

theorem flux_neg (R : ℝ) (u : Density) (z : Collision) : fluxDensity γ b (lowR R) u z = -fluxDensity γ b (phiR R) u z := by
  unfold fluxDensity; rw [low_jump_neg]; ring

theorem flux_int (hl : -4 ≤ γ) (hg : γ < 0) (hb : Good b) (hR : 1 ≤ R) (hu : Admissible u) (hD : productionB (power γ b) u < ⊤) :
    Integrable (fluxDensity γ b (phiR R) u) collisionLaw := by
  obtain ⟨A,hA,h⟩ := boltz_majorant hl hg hb (8*R) (mass u + energy u)
  obtain ⟨h₁,-⟩ := h u hu le_rfl hD
  have hm : Measurable (fluxDensity γ b (phiR R) u) := by
    have : fluxDensity γ b (phiR R) u = fun z => rateAt (power γ b) z * (incoming u z - outgoing u z) * jump (phiR R) z := by
      funext z; unfold fluxDensity; ring
    rw [this]
    exact ((Weak.rate_meas hb.meas).mul ((incoming_meas hu.1).sub (outgoing_meas hu.1))).mul (phi_jump_meas R)
  refine h₁.abs.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have hj := jump_le (low_mildR hR) z
  rw [low_jump_neg,abs_neg] at hj
  have h0 : 0 ≤ jumpBound (8*R) z := (abs_nonneg _).trans hj
  rw [Real.norm_eq_abs,fluxDensity,abs_mul,abs_mul (rateAt (power γ b) z * (incoming u z - outgoing u z)),abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)

/-- The rate of the loss at large speeds. -/
def speedRate (γ : ℝ) (β : ℝ → ℝ) (A R : ℝ) (v : Vel) : ℝ := if A ≤ ‖v‖ then ‖v‖^γ * levelRate β R ‖v‖ else 0

theorem speed_rate_borel {β : ℝ → ℝ} (h : Soft β) (γ A R : ℝ) : Measurable (speedRate γ β A R) :=
  Measurable.ite (measurableSet_le measurable_const measurable_norm)
    ((by fun_prop : Measurable fun v : Vel => ‖v‖^γ).mul ((rate_meas h R).comp measurable_norm)) measurable_const

theorem speed_bounds {β : ℝ → ℝ} (h : Soft β) (hg : γ < 0) (hA : 1 ≤ A) (hR : 0 < R) (v : Vel) :
    0 ≤ speedRate γ β A R v ∧ speedRate γ β A R v ≤ 2*(bowMoment β).toReal*‖v‖^2 := by
  have hS : 0 ≤ (bowMoment β).toReal := ENNReal.toReal_nonneg
  obtain ⟨h₁,h₂,-⟩ := rate_bounds h hR (norm_nonneg v)
  unfold speedRate
  split_ifs with hv
  · have h₃ : ‖v‖^γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hA.trans hv) hg.le
    have h₄ : 0 ≤ ‖v‖^γ := Real.rpow_nonneg (norm_nonneg _) _
    have h₅ := rise1_two (show 0 ≤ ‖v‖^2/R^2 by positivity)
    refine ⟨mul_nonneg h₄ h₁,?_⟩
    calc ‖v‖^γ*levelRate β R ‖v‖ ≤ 1*((bowMoment β).toReal*(‖v‖^2*2)) := by
          refine mul_le_mul h₃ (h₂.trans ?_) h₁ zero_le_one
          gcongr
      _ = _ := by ring
  · exact ⟨le_rfl,by positivity⟩

theorem speed_int {β : ℝ → ℝ} (h : Soft β) (hg : γ < 0) (hA : 1 ≤ A) (hR : 0 < R) (hu : Admissible u) :
    Integrable fun v => speedRate γ β A R v * u v := by
  refine (hu.2.2.2.const_mul (2*(bowMoment β).toReal)).mono' ((speed_rate_borel h γ A R).mul hu.1).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  obtain ⟨h₁,h₂⟩ := speed_bounds h hg hA hR v
  rw [Real.norm_of_nonneg (mul_nonneg h₁ (hu.2.1 v))]
  calc _ ≤ 2*(bowMoment β).toReal*‖v‖^2*u v := mul_le_mul_of_nonneg_right h₂ (hu.2.1 v)
    _ = _ := by ring

end Kinetic.Printed
end
