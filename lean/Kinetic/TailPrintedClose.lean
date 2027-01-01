module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.TailPrintedFar

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed
open Tail Graze Weak

variable {b : ℝ → ℝ} {γ A K R M : ℝ} {u : Density}

/-- The sum of the weights of the two particles. -/
def kappaPair (R : ℝ) (p : Pair) : ℝ := kappaR R (p.1 + (1/2:ℝ) • p.2) + kappaR R (p.1 - (1/2:ℝ) • p.2)

/-- The production D^R at large energies. -/
def levelPart (γ : ℝ) (b : ℝ → ℝ) (R : ℝ) (u : Density) : ℝ≥0∞ :=
  (∫⁻ z, ENNReal.ofReal (kappaPair R z.1) * diss (rateAt (power γ b) z) (incoming u z) (outgoing u z) ∂collisionLaw) / 4

/-- The weight as a function of the energy of the pair, which no collision changes. -/
def kappaJoint (R : ℝ) (p : Pair) : ℝ := Tail.pairEnergy p/R^2*rise2 (Tail.pairEnergy p/R^2)

theorem kappa_one (hR : 0 < R) (x : ℝ) : kappaLevel R x ≤ 1 := by
  rw [kappa_eq hR]; exact (rise2_half (by positivity)).2

theorem kappa_pair_nn (R : ℝ) (p : Pair) : 0 ≤ kappaPair R p := add_nonneg (kappa_nn _ _) (kappa_nn _ _)

theorem kappa_fast (hR : 0 < R) (p : Pair) : kappaLevel R (fast p) ≤ kappaPair R p := by
  have h₁ := kappa_nn R (p.1 + (1/2:ℝ) • p.2)
  have h₂ := kappa_nn R (p.1 - (1/2:ℝ) • p.2)
  unfold kappaPair fast
  rcases le_total ‖p.1 + (1/2:ℝ) • p.2‖ ‖p.1 - (1/2:ℝ) • p.2‖ with h | h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left h₁
  · rw [max_eq_left h]; exact le_add_of_nonneg_right h₂

theorem rise2_comp_meas {X : Type*} [MeasurableSpace X] {f : X → ℝ} (hf : Measurable f) : Measurable fun x => rise2 (f x) :=
  rise2_meas.comp hf

theorem kappa_meas (R : ℝ) : Measurable (kappaR R) := by
  unfold kappaR
  exact (by fun_prop : Measurable fun v : Vel => ‖v‖^2).mul ((rise2_comp_meas (by fun_prop)).div_const _)

theorem kappa_pair_meas (R : ℝ) : Measurable (kappaPair R) :=
  ((kappa_meas R).comp (by fun_prop)).add ((kappa_meas R).comp (by fun_prop))

theorem energy_meas' : Measurable Tail.pairEnergy := by unfold Tail.pairEnergy; fun_prop

theorem joint_meas (R : ℝ) : Measurable (kappaJoint R) :=
  (energy_meas'.div_const _).mul (rise2_comp_meas (energy_meas'.div_const _))

theorem joint_nn (R : ℝ) (p : Pair) : 0 ≤ kappaJoint R p :=
  mul_nonneg (div_nonneg (energy_nn' p) (sq_nonneg _)) (rise2_nn (div_nonneg (energy_nn' p) (sq_nonneg _)))

theorem joint_compare (hR : 0 < R) (p : Pair) : kappaLevel R (fast p) ≤ 2^10*kappaJoint R p ∧ kappaJoint R p ≤ 2^11*kappaLevel R (fast p) := by
  obtain ⟨h₁,h₂⟩ := energy_fast p
  have hR2 : 0 < R^2 := by positivity
  have hE := energy_nn' p
  have ha : 0 ≤ (fast p)^2/R^2 := by positivity
  have he : 0 ≤ Tail.pairEnergy p/R^2 := by positivity
  have k₁ : (fast p)^2/R^2 ≤ Tail.pairEnergy p/R^2 := by gcongr
  have k₂ : Tail.pairEnergy p/R^2 ≤ 2*((fast p)^2/R^2) := by rw [← mul_div_assoc]; gcongr
  have c₁ := rise2_compare (L := 2) (by norm_num) he (show Tail.pairEnergy p/R^2/2 ≤ (fast p)^2/R^2 by linarith) (by linarith)
  have c₂ := rise2_compare (L := 2) (by norm_num) ha (show (fast p)^2/R^2/2 ≤ Tail.pairEnergy p/R^2 by linarith) k₂
  have r₁ := rise2_nn ha
  have r₂ := rise2_nn he
  rw [kappa_eq hR]
  unfold kappaJoint
  constructor
  · calc _ ≤ Tail.pairEnergy p/R^2*(2^10*rise2 (Tail.pairEnergy p/R^2)) := mul_le_mul k₁ c₁ r₁ he
      _ = _ := by ring
  · calc _ ≤ 2*((fast p)^2/R^2)*(2^10*rise2 ((fast p)^2/R^2)) := mul_le_mul k₂ c₂ r₂ (by positivity)
      _ = _ := by ring

theorem level_part_le (hR : 0 < R) (γ : ℝ) (b : ℝ → ℝ) (u : Density) : levelPart γ b R u ≤ 2*productionB (power γ b) u := by
  unfold levelPart productionB
  rw [← mul_div_assoc,← lintegral_const_mul' _ _ (by norm_num)]
  gcongr with z
  refine (ENNReal.ofReal_le_ofReal (add_le_add (kappa_one hR _) (kappa_one hR _))).trans (le_of_eq ?_)
  norm_num

/-! ### The two parts at small relative velocities -/

open Classical in
/-- The pairs whose velocities are close in comparison with their size. -/
def tight (p : Pair) : Prop := 8*‖p.2‖^2 ≤ Tail.pairEnergy p


theorem tight_fast {p : Pair} (h : tight p) : ‖p.2‖ ≤ fast p/2 := by
  refine le_of_sq_le_sq ?_ (by have := fast_nn p; positivity)
  have := (energy_fast p).2
  unfold tight at h
  nlinarith

theorem loose_fast {p : Pair} (h : ¬ tight p) (hk : ‖p.2‖ ≤ 2*K) : (fast p)^2 ≤ 32*K^2 := by
  have := (energy_fast p).1
  unfold tight at h
  have := pow_le_pow_left₀ (norm_nonneg _) hk 2
  nlinarith

open Classical in
def nearW (γ K R : ℝ) (p : Pair) : ℝ := if ‖p.2‖ ≤ 2*K ∧ tight p then ‖p.2‖^γ*‖p.2‖^4*kappaJoint R p else 0
def nearV (γ K : ℝ) (p : Pair) : ℝ := if ‖p.2‖ ≤ 2*K then ‖p.2‖^γ*‖p.2‖^4 else 0

theorem tight_meas : MeasurableSet {p : Pair | tight p} := measurableSet_le (by fun_prop) energy_meas'

theorem nearW_meas (γ K R : ℝ) : Measurable (nearW γ K R) := by
  have h₁ : Measurable fun p : Pair => ‖p.2‖^γ*‖p.2‖^4 := by fun_prop
  exact Measurable.ite ((measurableSet_le measurable_snd.norm measurable_const).inter tight_meas) (h₁.mul (joint_meas R)) measurable_const

theorem nearV_meas (γ K : ℝ) : Measurable (nearV γ K) := by
  have h₁ : Measurable fun p : Pair => ‖p.2‖^γ*‖p.2‖^4 := by fun_prop
  exact Measurable.ite (measurableSet_le measurable_snd.norm measurable_const) h₁ measurable_const

theorem nearV_bounds (hl : -4 ≤ γ) (hg : γ < 0) (hK : 1 ≤ K) (p : Pair) : 0 ≤ nearV γ K p ∧ nearV γ K p ≤ (2*K)^4 := by
  unfold nearV
  split_ifs with h
  · refine ⟨by positivity,?_⟩
    rcases (norm_nonneg p.2).eq_or_lt with h0 | h0
    · rw [← h0]; simp; positivity
    · have h₁ : ‖p.2‖^γ*‖p.2‖^4 = ‖p.2‖^(γ+4) := by
        rw [Real.rpow_add h0,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      rw [h₁]
      have h₂ : ‖p.2‖^(γ+4) ≤ (2*K)^(γ+4) := Real.rpow_le_rpow h0.le h (by linarith)
      have h₃ : (2*K)^(γ+4) ≤ (2*K)^((4:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
      rw [Real.rpow_natCast] at h₃
      exact h₂.trans h₃
  · exact ⟨le_rfl,by positivity⟩

theorem nearW_le (hl : -4 ≤ γ) (hg : γ < 0) (hK : 1 ≤ K) (R : ℝ) (p : Pair) : 0 ≤ nearW γ K R p ∧
    nearW γ K R p ≤ (2*K)^4*kappaJoint R p := by
  have h := nearV_bounds hl hg hK p
  have hj := joint_nn R p
  unfold nearW
  unfold nearV at h
  split_ifs with h₁
  · rw [if_pos h₁.1] at h
    exact ⟨mul_nonneg h.1 hj,mul_le_mul_of_nonneg_right h.2 hj⟩
  · exact ⟨le_rfl,by positivity⟩

theorem nearW_int (hl : -4 ≤ γ) (hg : γ < 0) (hK : 1 ≤ K) (R : ℝ) (hu : Admissible u) :
    Integrable fun p : Pair => nearW γ K R p * binaryDensity u p := by
  refine (binary_integrable hu.2.2.1).bdd_mul (c := (2*K)^4) (nearW_meas γ K R).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  obtain ⟨h₁,h₂⟩ := nearW_le hl hg hK R p
  rw [Real.norm_of_nonneg h₁]
  have : kappaJoint R p ≤ 1 := (rise2_half (div_nonneg (energy_nn' p) (sq_nonneg _))).2
  refine h₂.trans (mul_le_of_le_one_right (by positivity) this)

theorem nearW_radial (γ K R : ℝ) (c k l : Vel) (h : ‖l‖ = ‖k‖) : nearW γ K R (c,l) = nearW γ K R (c,k) := by
  have h₁ := Tail.energy_radial c k l h
  have h₂ : tight (c,l) ↔ tight (c,k) := by unfold tight; rw [h₁]; simp only [h]
  have h₃ : kappaJoint R (c,l) = kappaJoint R (c,k) := by unfold kappaJoint; rw [h₁]
  unfold nearW
  by_cases hc : ‖k‖ ≤ 2*K ∧ tight (c,k)
  · rw [if_pos hc,if_pos (show ‖((c,l):Pair).2‖ ≤ 2*K ∧ tight (c,l) from ⟨by rw [show ‖((c,l):Pair).2‖ = ‖k‖ from h]; exact hc.1,h₂.mpr hc.2⟩),h₃]
    simp only [h]
  · rw [if_neg hc,if_neg (fun hh : ‖((c,l):Pair).2‖ ≤ 2*K ∧ tight (c,l) => hc ⟨by rw [← h]; exact hh.1,h₂.mp hh.2⟩)]

open Classical in
/-- The two parts of the flux at small relative velocities. -/
theorem near_flux_level (hl : -4 ≤ γ) (hg : γ < 0) (hb : Good b) (hK : 1 ≤ K) (hR : 0 < R)
    {ζ : Pair → ℝ} (hζ : Split K ζ) (hζm : Measurable ζ) (hu : Admissible u) (hD : productionB (power γ b) u < ⊤) :
    Integrable (fun z => (1 - ζ z.1) * fluxDensity γ b (phiR R) u z) collisionLaw ∧
    |∫ z, (1 - ζ z.1) * fluxDensity γ b (phiR R) u z ∂collisionLaw| ≤
      2*Real.sqrt (2^57*(bowMoment b).toReal*∫ p : Pair, nearW γ K R p * binaryDensity u p)*Real.sqrt (levelPart γ b R u).toReal +
      2*Real.sqrt (2*(96*(32*K^2)^5/R^10)^2*(bowMoment b).toReal*((2*K)^4*(∫ p : Pair, binaryDensity u p)))*
        Real.sqrt (productionB (power γ b) u).toReal := by
  have hφm : Measurable (phiR R) := (phi_cont R).measurable
  have hbow : Measurable fun z : Collision => b (impact z) * bow (impact z)^2 := (hb.meas.comp impact_meas).mul ((bow_meas.comp impact_meas).pow_const 2)
  have hϑm : Measurable fun z : Collision => 1 - ζ z.1 := measurable_const.sub (hζm.comp measurable_fst)
  have ht : MeasurableSet {z : Collision | tight z.1} := measurable_fst tight_meas
  have hS : 0 ≤ (bowMoment b).toReal := ENNReal.toReal_nonneg
  have hP : levelPart γ b R u < ⊤ := (level_part_le hR γ b u).trans_lt (ENNReal.mul_lt_top (by norm_num) hD)
  have hϑ1 (z : Collision) : (1 - ζ z.1)^2 ≤ 1 := pow_le_one₀ (by linarith [hζ.one z.1]) (by linarith [hζ.nn z.1])
  have hbr (z : Collision) := (part_bow (impact z) (Real.arccos_nonneg _) (Real.arccos_le_pi _)).2
  have hI0 : 0 ≤ ∫ p : Pair, nearW γ K R p * binaryDensity u p :=
    integral_nonneg fun p => mul_nonneg (nearW_le hl hg hK R p).1 (binary_nn hu p)
  have hF0 : 0 ≤ ∫ p : Pair, binaryDensity u p := integral_nonneg fun p => binary_nn hu p
  -- close in comparison with the size
  obtain ⟨c₁,hc₁⟩ : ∃ c₁ : ℝ, c₁ = 2^56 := ⟨_,rfl⟩
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; norm_num
  have h₁ := flux_mild (ϑ := fun z => (1 - ζ z.1) * (if tight z.1 then 1 else 0)) (W := kappaPair R) (P := levelPart γ b R u)
    (w := 2*c₁*(bowMoment b).toReal*∫ p : Pair, nearW γ K R p * binaryDensity u p)
    (q := fun z => c₁*(b (impact z)*bow (impact z)^2*nearW γ K R z.1)) hb.meas hφm
    (hϑm.mul (Measurable.ite ht measurable_const measurable_const)) hu hP (kappa_pair_meas R) (kappa_pair_nn R)
    (by unfold levelPart; rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]) hD (by positivity)
    ((hbow.mul ((nearW_meas γ K R).comp measurable_fst)).const_mul _)
    (fun z => mul_nonneg hc₁0 (mul_nonneg (mul_nonneg (hb.nn _) (sq_nonneg _)) (nearW_le hl hg hK R z.1).1))
    (fun z hz => by
      rw [rate_power hb.nn]
      have hkγ : 0 ≤ ‖z.1.2‖^γ := Real.rpow_nonneg (norm_nonneg _) _
      have hbz := hb.nn (impact z)
      have hn := (nearW_le hl hg hK R z.1).1
      have hw := kappa_pair_nn R z.1
      by_cases h : ‖z.1.2‖ ≤ 2*K ∧ tight z.1
      · have hJ := ((level_pair hR (norm_pos_iff.mp hz) z.1.1 z.2).near (tight_fast h.2)).1
        have hk0 := kappaLevel_nn R (fast z.1)
        have hc := (joint_compare hR z.1).1
        have hj := joint_nn R z.1
        have e : nearW γ K R z.1 = ‖z.1.2‖^γ*‖z.1.2‖^4*kappaJoint R z.1 := if_pos h
        have hsq : jump (phiR R) z^2 ≤ (2^23*bow (impact z)*‖z.1.2‖^2*kappaLevel R (fast z.1))^2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hJ 2
        have hkk : kappaLevel R (fast z.1)^2 ≤ kappaPair R z.1*(2^10*kappaJoint R z.1) := by
          rw [sq]; exact mul_le_mul (kappa_fast hR z.1) hc hk0 hw
        rw [if_pos h.2,mul_one,e]
        calc ‖z.1.2‖^γ*b (impact z)*((1 - ζ z.1)*jump (phiR R) z)^2 = ‖z.1.2‖^γ*b (impact z)*((1 - ζ z.1)^2*jump (phiR R) z^2) := by ring
          _ ≤ ‖z.1.2‖^γ*b (impact z)*(1*(2^23*bow (impact z)*‖z.1.2‖^2*kappaLevel R (fast z.1))^2) := by
              have := hϑ1 z
              gcongr
          _ = 2^46*(‖z.1.2‖^γ*b (impact z)*bow (impact z)^2*‖z.1.2‖^4)*kappaLevel R (fast z.1)^2 := by ring
          _ ≤ 2^46*(‖z.1.2‖^γ*b (impact z)*bow (impact z)^2*‖z.1.2‖^4)*(kappaPair R z.1*(2^10*kappaJoint R z.1)) := by gcongr
          _ = _ := by rw [hc₁]; ring
      · have h0 : (1 - ζ z.1)*(if tight z.1 then (1:ℝ) else 0) = 0 := by
          by_cases h2 : tight z.1
          · have : 2*K ≤ ‖z.1.2‖ := by
              by_contra hc; exact h ⟨(not_le.mp hc).le,h2⟩
            rw [hζ.large z.1 this,sub_self,zero_mul]
          · rw [if_neg h2,mul_zero]
        rw [h0,zero_mul]
        have : 0 ≤ kappaPair R z.1*(c₁*(b (impact z)*bow (impact z)^2*nearW γ K R z.1)) := by positivity
        simpa using this) (by
      have h₂ := bow_weight hb.meas hb.nn (nearW_meas γ K R) (fun p => (nearW_le hl hg hK R p).1)
        (nearW_radial γ K R) hu (nearW_int hl hg hK R hu)
      have h₃ (z : Collision) : ENNReal.ofReal (c₁*(b (impact z)*bow (impact z)^2*nearW γ K R z.1)*(incoming u z + outgoing u z)) =
          ENNReal.ofReal c₁*ENNReal.ofReal (b (impact z)*bow (impact z)^2*nearW γ K R z.1*(incoming u z + outgoing u z)) := by
        rw [← ENNReal.ofReal_mul hc₁0]; congr 1; ring
      simp_rw [h₃]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,h₂,← ENNReal.ofReal_toReal hb.fin.ne,ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,two_ofReal,← ENNReal.ofReal_mul hc₁0]
      exact le_of_eq (by congr 1; ring))
  -- the other pairs have bounded energies
  let c₂ := 96*(32*K^2)^5/R^10
  have hc₂ : 0 ≤ c₂ := by positivity
  have hVi : Integrable fun p : Pair => nearV γ K p * binaryDensity u p :=
    (binary_integrable hu.2.2.1).bdd_mul (c := (2*K)^4) (nearV_meas γ K).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (nearV_bounds hl hg hK p).1]; exact (nearV_bounds hl hg hK p).2)
  have hVle : (∫ p : Pair, nearV γ K p * binaryDensity u p) ≤ (2*K)^4*∫ p : Pair, binaryDensity u p := by
    rw [← integral_const_mul]
    exact integral_mono hVi ((binary_integrable hu.2.2.1).const_mul _) fun p => mul_le_mul_of_nonneg_right (nearV_bounds hl hg hK p).2 (binary_nn hu p)
  have h₂ := flux_mild (ϑ := fun z => (1 - ζ z.1) * (if tight z.1 then 0 else 1)) (W := fun _ => 1) (P := productionB (power γ b) u)
    (w := 2*c₂^2*(bowMoment b).toReal*((2*K)^4*∫ p : Pair, binaryDensity u p))
    (q := fun z => c₂^2*(b (impact z)*bow (impact z)^2*nearV γ K z.1)) hb.meas hφm
    (hϑm.mul (Measurable.ite ht measurable_const measurable_const)) hu hD measurable_const (fun _ => zero_le_one)
    (by unfold productionB; simp only [ENNReal.ofReal_one,one_mul]; rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]) hD (by positivity)
    ((hbow.mul ((nearV_meas γ K).comp measurable_fst)).const_mul _)
    (fun z => mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (hb.nn _) (sq_nonneg _)) (nearV_bounds hl hg hK z.1).1))
    (fun z hz => by
      rw [rate_power hb.nn,one_mul]
      have hkγ : 0 ≤ ‖z.1.2‖^γ := Real.rpow_nonneg (norm_nonneg _) _
      have hbz := hb.nn (impact z)
      have hn := (nearV_bounds hl hg hK z.1).1
      by_cases h : ‖z.1.2‖ ≤ 2*K ∧ ¬ tight z.1
      · have hJ := (level_pair hR (norm_pos_iff.mp hz) z.1.1 z.2).any
        change |jump (phiR R) z| ≤ 96*((fast z.1)^2/R^2)^5*bow (impact z)*‖z.1.2‖^2 at hJ
        have hf := loose_fast h.2 h.1
        have hb0 := (hbr z).1
        have hJ' : |jump (phiR R) z| ≤ c₂*bow (impact z)*‖z.1.2‖^2 := by
          refine hJ.trans ?_
          have : ((fast z.1)^2/R^2)^5 ≤ (32*K^2/R^2)^5 := by gcongr
          calc _ ≤ 96*(32*K^2/R^2)^5*bow (impact z)*‖z.1.2‖^2 := by gcongr
            _ = _ := by simp only [c₂]; field_simp
        have hsq : jump (phiR R) z^2 ≤ (c₂*bow (impact z)*‖z.1.2‖^2)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hJ' 2
        have e : nearV γ K z.1 = ‖z.1.2‖^γ*‖z.1.2‖^4 := if_pos h.1
        rw [if_neg h.2,mul_one,e]
        calc ‖z.1.2‖^γ*b (impact z)*((1 - ζ z.1)*jump (phiR R) z)^2 = ‖z.1.2‖^γ*b (impact z)*((1 - ζ z.1)^2*jump (phiR R) z^2) := by ring
          _ ≤ ‖z.1.2‖^γ*b (impact z)*(1*(c₂*bow (impact z)*‖z.1.2‖^2)^2) := by have := hϑ1 z; gcongr
          _ = _ := by ring
      · have h0 : (1 - ζ z.1)*(if tight z.1 then (0:ℝ) else 1) = 0 := by
          by_cases h2 : tight z.1
          · rw [if_pos h2,mul_zero]
          · have : 2*K ≤ ‖z.1.2‖ := by
              by_contra hc; exact h ⟨(not_le.mp hc).le,h2⟩
            rw [hζ.large z.1 this,sub_self,zero_mul]
        rw [h0,zero_mul]
        have : 0 ≤ c₂^2*(b (impact z)*bow (impact z)^2*nearV γ K z.1) := by positivity
        simpa using this) (by
      have h₂ := bow_weight hb.meas hb.nn (nearV_meas γ K) (fun p => (nearV_bounds hl hg hK p).1)
        (fun c k l h => by simp only [nearV,h]) hu hVi
      have h₃ (z : Collision) : ENNReal.ofReal (c₂^2*(b (impact z)*bow (impact z)^2*nearV γ K z.1)*(incoming u z + outgoing u z)) =
          ENNReal.ofReal (c₂^2)*ENNReal.ofReal (b (impact z)*bow (impact z)^2*nearV γ K z.1*(incoming u z + outgoing u z)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      simp_rw [h₃]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,h₂,← ENNReal.ofReal_toReal hb.fin.ne,ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,two_ofReal,← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ = 2*c₂^2*(bowMoment b).toReal*(∫ p : Pair, nearV γ K p * binaryDensity u p) := by ring
        _ ≤ _ := by gcongr)
  have hsum : (fun z => (1 - ζ z.1) * fluxDensity γ b (phiR R) u z) = fun z =>
      (1 - ζ z.1)*(if tight z.1 then 1 else 0) * fluxDensity γ b (phiR R) u z + (1 - ζ z.1)*(if tight z.1 then 0 else 1) * fluxDensity γ b (phiR R) u z := by
    funext z; split_ifs <;> ring
  rw [hsum]
  refine ⟨h₁.1.add h₂.1,?_⟩
  have e57 : (2:ℝ)^57 = 2*c₁ := by rw [hc₁]; norm_num
  rw [e57]
  rw [integral_add h₁.1 h₂.1]
  exact (abs_add_le _ _).trans (add_le_add (abs_integral_le_integral_abs.trans h₁.2) (abs_integral_le_integral_abs.trans h₂.2))

end Kinetic.Printed
end
