module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.UniqueFamily
public import Kinetic.MollLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Unique

open Weak Graze Tail

variable {γ R T : ℝ} {K : Dynamics} {ρ : ℝ → Density} {p : ℝ → Vel → Covector} {A : ℝ → Vel → Hessian}

/-- The angular weight is measurable. -/
def Readable : Dynamics → Prop
  | .boltzmann b => Measurable b
  | .landau => True

theorem readable_of_admits (h : Admits K) : Readable K := by
  cases K with
  | boltzmann b => exact (show Angular b from h).1
  | landau => trivial

/-- A measurable version of the collision values along the time. -/
def valueK (γ : ℝ) (K : Dynamics) (ρ : ℝ → Density) (p : ℝ → Vel → Covector) (A : ℝ → Vel → Hessian)
    (x : ℝ × Pair) : ℝ :=
  match K with
  | .boltzmann b => limsup (fun n => truncatedQ γ b (ρ x.1) x.2.1 x.2.2 n) atTop
  | .landau => 4 * ‖x.2.1 - x.2.2‖^γ * landauTerm (p x.1) (A x.1) x.2.1 x.2.2

theorem value_unique {t : ℝ} {v w : Vel} {q : ℝ} (h : CollisionValue γ K (ρ t) (p t) (A t) v w q) :
    valueK γ K ρ p A (t,(v,w)) = q := by
  cases K with
  | boltzmann b => exact coordinate_limit_real _ _ h.2
  | landau => exact (show q = _ from h).symm

theorem jump_joint (hρ : Measurable (Function.uncurry ρ)) :
    Measurable fun x : ℝ × Collision => jump (ρ x.1) x.2 := by
  have g₁ : Measurable fun x : ℝ × Collision => (x.1,x.2.1.1 + (1/2:ℝ) • (‖x.2.1.2‖ • (x.2.2 : Vel))) := by fun_prop
  have g₂ : Measurable fun x : ℝ × Collision => (x.1,x.2.1.1 - (1/2:ℝ) • (‖x.2.1.2‖ • (x.2.2 : Vel))) := by fun_prop
  have g₃ : Measurable fun x : ℝ × Collision => (x.1,x.2.1.1 + (1/2:ℝ) • x.2.1.2) := by fun_prop
  have g₄ : Measurable fun x : ℝ × Collision => (x.1,x.2.1.1 - (1/2:ℝ) • x.2.1.2) := by fun_prop
  exact ((hρ.comp g₁).add (hρ.comp g₂)).sub ((hρ.comp g₃).add (hρ.comp g₄))

/-- The integrand of the truncated value in the coordinates of the pair. -/
def piece (b : ℝ → ℝ) (ρ : ℝ → Density) (n : ℕ) (x : ℝ × Collision) : ℝ :=
  if 1/((n:ℝ)+1) < impact x.2 then b (impact x.2) * (Real.exp (jump (ρ x.1) x.2) - 1) else 0

theorem piece_meas {b : ℝ → ℝ} (hb : Measurable b) (hρ : Measurable (Function.uncurry ρ)) (n : ℕ) :
    Measurable (piece b ρ n) := by
  have ha : Measurable fun x : ℝ × Collision => impact x.2 := impact_meas.comp measurable_snd
  have hj := jump_joint hρ
  exact Measurable.ite (measurableSet_lt measurable_const ha) ((hb.comp ha).mul (hj.exp.sub_const 1)) measurable_const

/-- The coordinates of the pair with the time and the direction. -/
def place (y : (ℝ × Pair) × Direction) : ℝ × Collision :=
  (y.1.1,(((1/2:ℝ) • (y.1.2.1+y.1.2.2),y.1.2.1-y.1.2.2),y.2))

theorem place_meas : Measurable place := by
  have a₁ : Measurable fun y : (ℝ × Pair) × Direction => (1/2:ℝ) • (y.1.2.1+y.1.2.2) := by fun_prop
  have a₂ : Measurable fun y : (ℝ × Pair) × Direction => y.1.2.1-y.1.2.2 := by fun_prop
  have a₃ : Measurable fun y : (ℝ × Pair) × Direction => y.1.1 := measurable_fst.fst
  exact a₃.prodMk ((a₁.prodMk a₂).prodMk measurable_snd)

/-- The integrand of the truncated value on the whole space. -/
def slice (b : ℝ → ℝ) (ρ : ℝ → Density) (n : ℕ) (y : (ℝ × Pair) × Direction) : ℝ := piece b ρ n (place y)

theorem slice_meas {b : ℝ → ℝ} (hb : Measurable b) (hρ : Measurable (Function.uncurry ρ)) (n : ℕ) :
    Measurable (slice b ρ n) := (piece_meas hb hρ n).comp place_meas

theorem slice_eq (b : ℝ → ℝ) (ρ : ℝ → Density) (n : ℕ) (x : ℝ × Pair) (σ : Direction) : slice b ρ n (x,σ) =
    if 1/((n:ℝ)+1) < angle (x.2.1-x.2.2) σ then b (angle (x.2.1-x.2.2) σ) *
      (Real.exp (jump (ρ x.1) (((1/2:ℝ) • (x.2.1+x.2.2),x.2.1-x.2.2),σ)) - 1) else 0 := rfl

theorem truncated_meas {b : ℝ → ℝ} (hb : Measurable b) (hρ : Measurable (Function.uncurry ρ)) (n : ℕ) :
    Measurable fun x : ℝ × Pair => truncatedQ γ b (ρ x.1) x.2.1 x.2.2 n := by
  have := sphere_prob
  have h₁ := (slice_meas hb hρ n).stronglyMeasurable.integral_prod_right' (ν := sphereLaw)
  have h₂ : (fun x : ℝ × Pair => truncatedQ γ b (ρ x.1) x.2.1 x.2.2 n) =
      fun x => ‖x.2.1-x.2.2‖^γ * ∫ σ, slice b ρ n (x,σ) ∂sphereLaw := by
    ext x
    simp only [slice_eq]
    rfl
  rw [h₂]
  exact (by fun_prop : Measurable fun x : ℝ × Pair => ‖x.2.1-x.2.2‖^γ).mul h₁.measurable

theorem apply_meas {X : Type*} [MeasurableSpace X] {L : X → Covector} {g : X → Vel} (hL : Measurable L)
    (hg : Measurable g) : Measurable fun x => L x (g x) := by
  have : Continuous fun y : Covector × Vel => y.1 y.2 := isBoundedBilinearMap_apply.continuous
  exact this.measurable.comp (hL.prodMk hg)

theorem apply_two {X : Type*} [MeasurableSpace X] {L : X → Hessian} {g : X → Vel} (hL : Measurable L)
    (hg : Measurable g) : Measurable fun x => L x (g x) (g x) := by
  have : Continuous fun y : Hessian × Vel => y.1 y.2 := isBoundedBilinearMap_apply.continuous
  exact apply_meas (this.measurable.comp (hL.prodMk hg)) hg

theorem value_meas (hK : Readable K) (hρ : Measurable (Function.uncurry ρ)) (hp : Measurable (Function.uncurry p))
    (hA : Measurable (Function.uncurry A)) : Measurable (valueK γ K ρ p A) := by
  cases K with
  | boltzmann b => exact measurable_coord_limit fun n => truncated_meas (show Measurable b from hK) hρ n
  | landau =>
    have hd (i : Fin 3) : Measurable fun x : ℝ × Pair => component i (x.2.1-x.2.2) := by
      have h₀ : Measurable fun x : ℝ × Pair => x.2.1-x.2.2 := by fun_prop
      exact (tangentMap i).continuous.measurable.comp h₀
    have ha (i : Fin 3) : Measurable fun x : ℝ × Pair => component i (component i (x.2.1-x.2.2)) :=
      (tangentMap i).continuous.measurable.comp (hd i)
    have q₁ : Measurable fun x : ℝ × Pair => (x.1,x.2.1) := by fun_prop
    have q₂ : Measurable fun x : ℝ × Pair => (x.1,x.2.2) := by fun_prop
    have p₁ : Measurable fun x : ℝ × Pair => p x.1 x.2.1 := hp.comp q₁
    have p₂ : Measurable fun x : ℝ × Pair => p x.1 x.2.2 := hp.comp q₂
    have A₁ : Measurable fun x : ℝ × Pair => A x.1 x.2.1 := hA.comp q₁
    have A₂ : Measurable fun x : ℝ × Pair => A x.1 x.2.2 := hA.comp q₂
    have hterm : Measurable fun x : ℝ × Pair => landauTerm (p x.1) (A x.1) x.2.1 x.2.2 := by
      unfold landauTerm
      refine Finset.measurable_fun_sum _ fun i _ => ?_
      exact ((((apply_two A₁ (hd i)).add (apply_two A₂ (hd i))).div_const 4).add
        (((apply_meas p₁ (ha i)).sub (apply_meas p₂ (ha i))).div_const 2)).add
        ((((apply_meas p₁ (hd i)).sub (apply_meas p₂ (hd i))).div_const 2).pow_const 2)
    exact (by fun_prop : Measurable fun x : ℝ × Pair => 4 * ‖x.2.1-x.2.2‖^γ).mul hterm

theorem value_set (hK : Readable K) (hρ : Measurable (Function.uncurry ρ)) (hp : Measurable (Function.uncurry p))
    (hA : Measurable (Function.uncurry A)) : MeasurableSet {x : ℝ × Pair |
      CollisionValue γ K (ρ x.1) (p x.1) (A x.1) x.2.1 x.2.2 (valueK γ K ρ p A x)} := by
  have hv := value_meas (γ := γ) hK hρ hp hA
  cases K with
  | boltzmann b =>
    have := sphere_prob
    have hb := (show Measurable b from hK)
    have h₁ (n : ℕ) : MeasurableSet {x : ℝ × Pair | Integrable (fun σ => slice b ρ n (x,σ)) sphereLaw} :=
      measurableSet_integrable (slice_meas hb hρ n).stronglyMeasurable
    have h₂ : MeasurableSet {x : ℝ × Pair | Tendsto (fun n => truncatedQ γ b (ρ x.1) x.2.1 x.2.2 n -
        valueK γ (.boltzmann b) ρ p A x) atTop (𝓝 0)} :=
      measurableSet_tendsto (𝓝 0) fun n => (truncated_meas hb hρ n).sub hv
    refine ((MeasurableSet.iInter h₁).inter h₂).congr ?_
    ext x
    simp only [mem_inter_iff,mem_iInter,mem_setOf_eq,slice_eq]
    exact and_congr Iff.rfl tendsto_sub_nhds_zero_iff
  | landau =>
    refine MeasurableSet.univ.congr ?_
    ext x
    simp only [mem_univ,mem_setOf_eq,true_iff]
    exact rfl

/-- The derivative in time of the exponent. -/
def speed (γ : ℝ) (K : Dynamics) (ρ : ℝ → Density) (p : ℝ → Vel → Covector) (A : ℝ → Vel → Hessian) (g : Path)
    (t : ℝ) (v : Vel) : ℝ := ∫ w, valueK γ K ρ p A (t,(v,w)) * g t w

theorem speed_meas (hK : Readable K) (hρ : Measurable (Function.uncurry ρ)) (hp : Measurable (Function.uncurry p))
    (hA : Measurable (Function.uncurry A)) {g : Path} (hg : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry (speed γ K ρ p A g)) := by
  have q₁ : Measurable fun y : (ℝ × Vel) × Vel => (y.1.1,(y.1.2,y.2)) := by fun_prop
  have q₂ : Measurable fun y : (ℝ × Vel) × Vel => (y.1.1,y.2) := by fun_prop
  have h₁ : Measurable fun y : (ℝ × Vel) × Vel => valueK γ K ρ p A (y.1.1,(y.1.2,y.2)) * g y.1.1 y.2 :=
    ((value_meas hK hρ hp hA).comp q₁).mul (hg.comp q₂)
  exact h₁.stronglyMeasurable.integral_prod_right'.measurable

/-- What the equation in the strong form gives along the time. -/
theorem strong_facts {g : Path} (hK : Readable K) (h : StrongEq γ K T g ρ p A) :
    (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ z : Pair,
      CollisionValue γ K (ρ t) (p t) (A t) z.1 z.2 (valueK γ K ρ p A (t,z))) ∧
    ∀ v, ∀ᵐ t ∂volume.restrict (Ioc 0 T), HasDerivAt (fun s => ρ s v) (speed γ K ρ p A g t v) t := by
  obtain ⟨hρ,hp,hA,hg,_,hv⟩ := h
  have hS := value_set (γ := γ) hK hρ hp hA
  set S := {x : ℝ × Pair | CollisionValue γ K (ρ x.1) (p x.1) (A x.1) x.2.1 x.2.2 (valueK γ K ρ p A x)}
  have h₁ (v : Vel) : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ w, (t,(v,w)) ∈ S := by
    filter_upwards [(hv v).2] with t ht
    obtain ⟨q,hq,_⟩ := ht
    filter_upwards [hq] with w hw
    change CollisionValue _ _ _ _ _ _ _ _
    rw [value_unique hw]
    exact hw
  refine ⟨?_,fun v => ?_⟩
  · have hS' : MeasurableSet {y : (Vel × ℝ) × Vel | (y.1.2,(y.1.1,y.2)) ∈ S} :=
      hS.preimage (by fun_prop : Measurable fun y : (Vel × ℝ) × Vel => (y.1.2,(y.1.1,y.2)))
    have hm : MeasurableSet {x : Vel × ℝ | ∀ᵐ w, (x.2,(x.1,w)) ∈ S} := by
      have h₂ := measurable_measure_prodMk_left (ν := (volume : Measure Vel)) hS'.compl
      exact h₂ (measurableSet_singleton 0)
    have h₂ := (Measure.ae_ae_comm (μ := (volume : Measure Vel)) (ν := volume.restrict (Ioc 0 T))
      (p := fun v t => ∀ᵐ w, (t,(v,w)) ∈ S) hm).mp (ae_of_all _ h₁)
    filter_upwards [h₂] with t ht
    have hSt : MeasurableSet {z : Pair | (t,z) ∈ S} := hS.preimage measurable_prodMk_left
    exact (Measure.ae_prod_mem_iff_ae_ae_mem hSt).mpr ht
  · filter_upwards [(hv v).2] with t ht
    obtain ⟨q,hq,_,hd⟩ := ht
    have : speed γ K ρ p A g t v = ∫ w, q w * g t w := by
      refine integral_congr_ae (hq.mono fun w hw => ?_)
      simp only [value_unique hw]
    rw [this]
    exact hd

/-- A singular weight against the comparison state grows at most like the energy. -/
theorem weight_growth (hl : -4 ≤ γ) (hg0 : γ < 0) {A₀ a : ℝ} (hA : 0 < A₀) (ha : 0 < a) : ∃ C, 0 ≤ C ∧
    ∀ g, Below A₀ a g → ∀ v, Integrable (fun w => ‖v-w‖^(γ+2) * g w) ∧
      (∫ w, ‖v-w‖^(γ+2) * g w) ≤ C * (1+‖v‖^2) := by
  let μ := (Metric.ball (0:Vel) 1).indicator (fun k => ‖k‖^(γ+2))
  have hμ : Integrable μ := (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (power_ball (by linarith))
  let ν := ∫ k, μ k
  have hν : 0 ≤ ν := integral_nonneg fun k => indicator_nonneg (fun k _ => Real.rpow_nonneg (norm_nonneg _) _) k
  let N := A₀ * Real.exp (a/2) * ∫ v : Vel, (1+‖v‖^2)^2 * Real.exp (-(a/2)*‖v‖^2)
  have hN : 0 ≤ N := mul_nonneg (by positivity) (integral_nonneg fun v => by positivity)
  refine ⟨A₀*ν+2*N,by positivity,fun g hg v => ?_⟩
  have hga := hg.admissible hA ha
  obtain ⟨w₁,w₂⟩ := hg.weight hA ha
  have i₁ : Integrable fun w => A₀ * μ (v-w) := (hμ.comp_sub_left v).const_mul A₀
  have i₂ : Integrable fun w => 2*(1+‖v‖^2)*((1+‖w‖^2) * g w) := (moment_int hga).const_mul _
  have hm : (∫ w, (1+‖w‖^2) * g w) ≤ N := by
    refine (integral_mono (moment_int hga) w₁ fun w => ?_).trans w₂
    have h₁ : 1 ≤ Real.exp (a/2*(1+‖w‖^2)) := Real.one_le_exp (by positivity)
    have h₂ : 1+‖w‖^2 ≤ (1+‖w‖^2)^2 := by nlinarith [sq_nonneg ‖w‖]
    exact mul_le_mul_of_nonneg_right (h₂.trans (le_mul_of_one_le_right (by positivity) h₁)) (hg.pos w).le
  have hpt : ∀ᵐ w, ‖v-w‖^(γ+2) * g w ≤ A₀ * μ (v-w) + 2*(1+‖v‖^2)*((1+‖w‖^2) * g w) := by
    filter_upwards [hg.le] with w hw
    have hgA : g w ≤ A₀ := hw.trans (mul_le_of_le_one_right hA.le
      (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha.le (sq_nonneg ‖w‖)])))
    have hgw := (hg.pos w).le
    have hp : 0 ≤ ‖v-w‖^(γ+2) := Real.rpow_nonneg (norm_nonneg _) _
    have hn : 0 ≤ 2*(1+‖v‖^2)*((1+‖w‖^2) * g w) := by positivity
    by_cases h1 : ‖v-w‖ < 1
    · have : μ (v-w) = ‖v-w‖^(γ+2) := indicator_of_mem (by simpa using h1) _
      rw [this]
      have := mul_le_mul_of_nonneg_left hgA hp
      linarith
    · have : μ (v-w) = 0 := indicator_of_notMem (by simpa using h1) _
      rw [this]
      have h₃ : ‖v-w‖^(γ+2) ≤ ‖v-w‖^2 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (not_lt.mp h1) (by push_cast; linarith)
      have h₄ : ‖v-w‖^2 ≤ 2*(1+‖v‖^2)*(1+‖w‖^2) := by
        have h₆ := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v w) 2
        nlinarith [sq_nonneg (‖v‖-‖w‖),mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖w‖)]
      have := mul_le_mul_of_nonneg_right (h₃.trans h₄) hgw
      linarith
  have hmm : Measurable fun w => ‖v-w‖^(γ+2) * g w := (by fun_prop : Measurable fun w : Vel => ‖v-w‖^(γ+2)).mul hg.meas
  have hi : Integrable fun w => ‖v-w‖^(γ+2) * g w := (i₁.add i₂).mono' hmm.aestronglyMeasurable (hpt.mono fun w hw => by
    rwa [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hg.pos w).le)])
  refine ⟨hi,(integral_mono_ae hi (i₁.add i₂) hpt).trans ?_⟩
  have h₁ : (∫ w, (A₀ * μ (v-w) + 2*(1+‖v‖^2)*((1+‖w‖^2) * g w))) =
      A₀ * ν + 2*(1+‖v‖^2)*∫ w, (1+‖w‖^2) * g w := by
    rw [integral_add i₁ i₂,integral_const_mul,integral_const_mul,integral_sub_left_eq_self μ volume v]
  refine h₁.le.trans ?_
  have h₂ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*(1+‖v‖^2))
  have h₃ : 0 ≤ A₀*ν*‖v‖^2 := by positivity
  linarith

variable {P : ℕ → Density → Pair → ℝ} {Q C : ℝ} {e : ℕ → ℝ}

/-- The speed grows at most like the energy, and it has no mean against the comparison state. -/
theorem Family.speed_bound (h : Family γ K R P Q C e) (hl : -4 ≤ γ) (hg0 : γ < 0) {M : Density}
    (hM : ExactMaxwellian M) : ∃ C₂, 0 ≤ C₂ ∧ ∀ (ρ : ℝ → Density) (p : ℝ → Vel → Covector) (A : ℝ → Vel → Hessian)
      (g : Path) (t : ℝ), Jet (ρ t) (p t) (A t) R → g t = tilt M (ρ t) → Measurable (valueK γ K ρ p A) →
      (∀ᵐ z : Pair, CollisionValue γ K (ρ t) (p t) (A t) z.1 z.2 (valueK γ K ρ p A (t,z))) →
      (∀ᵐ v, |speed γ K ρ p A g t v| ≤ C₂*(1+‖v‖^2)) ∧
      (∀ u, Admissible u → (∫ v, u v * speed γ K ρ p A g t v) = ∫ z : Pair, u z.1 * tilt M (ρ t) z.2 * valueK γ K ρ p A (t,z)) ∧
      (∫ v, g t v * speed γ K ρ p A g t v) = 0 := by
  obtain ⟨A₀,a,hA₀,ha,hMm,hMp,hMl⟩ := exact_below hM
  have hA : 0 < A₀*Real.exp R := mul_pos hA₀ (Real.exp_pos R)
  obtain ⟨C₁,hC₁,hgr⟩ := weight_growth hl hg0 hA ha
  refine ⟨Q*C₁,mul_nonneg h.Qnn hC₁,fun ρ p A g t hJ hgt hvm hq => ?_⟩
  have B₀ : Below (A₀*Real.exp R) a (tilt M (ρ t)) := tilt_below hA₀ hMm hMp hMl hJ.meas hJ.zero
  have hga := B₀.admissible hA ha
  obtain ⟨Pj,l₁,l₂,l₃,l₄,_⟩ := h.limits hJ hq
  have hqm : Measurable fun z : Pair => valueK γ K ρ p A (t,z) := hvm.comp measurable_prodMk_left
  -- the bound in the velocities
  have hb : ∀ᵐ z : Pair, |valueK γ K ρ p A (t,z)| ≤ Q * ‖z.1-z.2‖^(γ+2) := by
    have hinv := (coordinate_volume.symm velocityEquiv).quasiMeasurePreserving.ae l₄
    filter_upwards [hinv] with z hz
    have e₁ : velocityEquiv.symm z = ((1/2:ℝ) • (z.1+z.2),z.1-z.2) := rfl
    rw [e₁] at hz
    have a₁ : (1/2:ℝ) • (z.1+z.2) + (1/2:ℝ) • (z.1-z.2) = z.1 := by module
    have a₂ : (1/2:ℝ) • (z.1+z.2) - (1/2:ℝ) • (z.1-z.2) = z.2 := by module
    simp only [a₁,a₂] at hz
    exact hz
  have hb' : ∀ᵐ v, ∀ᵐ w, |valueK γ K ρ p A (t,(v,w))| ≤ Q * ‖v-w‖^(γ+2) := Measure.ae_ae_of_ae_prod hb
  have hbd : ∀ᵐ v, |speed γ K ρ p A g t v| ≤ Q*C₁*(1+‖v‖^2) := by
    filter_upwards [hb'] with v hv
    obtain ⟨i₁,e₁⟩ := hgr _ B₀ v
    unfold speed
    rw [hgt]
    have := norm_integral_le_of_norm_le (f := fun w => valueK γ K ρ p A (t,(v,w)) * tilt M (ρ t) w) (i₁.const_mul Q)
      (hv.mono fun w hw => by
        rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (B₀.pos w).le]
        exact (mul_le_mul_of_nonneg_right hw (B₀.pos w).le).trans (le_of_eq (by ring)))
    rw [integral_const_mul,Real.norm_eq_abs] at this
    exact this.trans ((mul_le_mul_of_nonneg_left e₁ h.Qnn).trans (le_of_eq (by ring)))
  have pairs (u : Density) (hu : Admissible u) : (∫ v, u v * speed γ K ρ p A g t v) =
      ∫ z : Pair, u z.1 * tilt M (ρ t) z.2 * valueK γ K ρ p A (t,z) := by
    have hm : Measurable fun z : Pair => u z.1 * tilt M (ρ t) z.2 * valueK γ K ρ p A (t,z) :=
      ((hu.1.comp measurable_fst).mul (B₀.meas.comp measurable_snd)).mul hqm
    have hi : Integrable fun z : Pair => u z.1 * tilt M (ρ t) z.2 * valueK γ K ρ p A (t,z) := by
      rw [show (volume : Measure Pair) = (volume : Measure Vel).prod volume from rfl,
        integrable_prod_iff hm.aestronglyMeasurable]
      constructor
      · filter_upwards [hb'] with v hv
        refine ((hgr _ B₀ v).1.const_mul (u v*Q)).mono' (hm.comp measurable_prodMk_left).aestronglyMeasurable
          (hv.mono fun w hw => ?_)
        rw [norm_mul,Real.norm_of_nonneg (mul_nonneg (hu.2.1 v) (B₀.pos w).le),Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left hw (mul_nonneg (hu.2.1 v) (B₀.pos w).le)).trans (le_of_eq (by ring))
      · refine ((moment_int hu).const_mul (Q*C₁)).mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
        filter_upwards [hb'] with v hv
        rw [Real.norm_of_nonneg (integral_nonneg fun w => norm_nonneg _)]
        have h₁ := integral_mono_of_nonneg (ae_of_all _ fun w => norm_nonneg (u v * tilt M (ρ t) w * valueK γ K ρ p A (t,(v,w))))
          ((hgr _ B₀ v).1.const_mul (u v*Q)) (hv.mono fun w hw => by
            simp only
            rw [norm_mul,Real.norm_of_nonneg (mul_nonneg (hu.2.1 v) (B₀.pos w).le),Real.norm_eq_abs]
            exact (mul_le_mul_of_nonneg_left hw (mul_nonneg (hu.2.1 v) (B₀.pos w).le)).trans (le_of_eq (by ring)))
        rw [integral_const_mul] at h₁
        have h₂ := mul_le_mul_of_nonneg_left (hgr _ B₀ v).2 (mul_nonneg (hu.2.1 v) h.Qnn)
        exact h₁.trans (h₂.trans (le_of_eq (by ring)))
    have := integral_prod (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel)) _ hi
    rw [show (∫ z : Pair, u z.1 * tilt M (ρ t) z.2 * valueK γ K ρ p A (t,z)) = _ from this]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [speed]
    rw [← integral_const_mul,hgt]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only
    ring
  refine ⟨hbd,pairs,?_⟩
  have h₁ := pairs _ hga
  rw [hgt,h₁]
  have h₂ := h.mean_zero hl hg0 hM hJ l₁ l₂ l₃
  rw [← pair_product (fun z : Pair => tilt M (ρ t) z.1 * tilt M (ρ t) z.2 * valueK γ K ρ p A (t,z))]
  exact h₂

end Unique

end Kinetic
end
