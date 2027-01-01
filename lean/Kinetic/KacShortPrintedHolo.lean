module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacShortPrintedStrip
public import Kinetic.UniqueMollify

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Unique
open scoped ENNReal Topology NNReal ComplexConjugate ContDiff
namespace Kinetic.Short.Wide

theorem holo_taylor {φ : ℂ → ℂ} {R B : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ φ (Metric.ball 0 R))
    (hB : ∀ s ∈ Metric.ball (0:ℂ) R, ‖φ s‖ ≤ B) {s : ℂ} (hs : ‖s‖ ≤ R/2) : ‖φ s - φ 0 - s * deriv φ 0‖ ≤ 64*B/R^2 * ‖s‖^2 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Metric.mem_ball_self hR))
  have hR' : 0 < 3*R/4 := by positivity
  have hopen : Metric.ball (0:ℂ) (3*R/4) ⊆ Metric.ball 0 R := Metric.ball_subset_ball (by linarith)
  have hd' : DifferentiableOn ℂ (deriv φ) (Metric.ball 0 (3*R/4)) := (hd.deriv Metric.isOpen_ball).mono hopen
  have hB' : ∀ s ∈ Metric.ball (0:ℂ) (3*R/4), ‖deriv φ s‖ ≤ 8*B/R := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    refine (holo_deriv hR hd hB (a := R/8) (by positivity) (by linarith)).trans (le_of_eq ?_)
    field_simp
  have h2 : ∀ z ∈ Metric.closedBall (0:ℂ) ‖s‖, ‖deriv (deriv φ) z‖ ≤ 64*B/R^2 := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    refine (holo_deriv hR' hd' hB' (a := R/8) (by positivity) (by linarith)).trans (le_of_eq ?_)
    field_simp
    ring
  have hat {z : ℂ} (hz : z ∈ Metric.closedBall (0:ℂ) ‖s‖) : DifferentiableAt ℂ φ z ∧ DifferentiableAt ℂ (deriv φ) z := by
    rw [mem_closedBall_zero_iff] at hz
    exact ⟨hd.differentiableAt (Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith)),
      hd'.differentiableAt (Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith))⟩
  have h0 : (0:ℂ) ∈ Metric.closedBall (0:ℂ) ‖s‖ := Metric.mem_closedBall_self (norm_nonneg s)
  have hg {z : ℂ} (hz : z ∈ Metric.closedBall (0:ℂ) ‖s‖) : HasDerivAt (fun z => φ z - z * deriv φ 0) (deriv φ z - deriv φ 0) z :=
    ((hat hz).1.hasDerivAt.sub ((hasDerivAt_id z).mul_const (deriv φ 0))).congr_deriv (by simp)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := fun z => φ z - z * deriv φ 0) (s := Metric.closedBall 0 ‖s‖)
    (C := 64*B/R^2 * ‖s‖) (fun z hz => (hg hz).differentiableAt) (fun z hz => by
      rw [(hg hz).deriv]
      have h₃ := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := deriv φ) (s := Metric.closedBall 0 ‖s‖) (C := 64*B/R^2)
        (fun w hw => (hat hw).2) h2 (convex_closedBall _ _) h0 hz
      refine h₃.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [sub_zero]
      exact mem_closedBall_zero_iff.mp hz) (convex_closedBall _ _) h0 (mem_closedBall_zero_iff.mpr le_rfl)
  simp only [zero_mul,sub_zero] at h
  rw [show φ s - s * deriv φ 0 - φ 0 = φ s - φ 0 - s * deriv φ 0 by ring] at h
  exact h.trans (le_of_eq (by ring))

variable {ρ K : ℝ} {F : ComplexVel → ℂ}

theorem unit_norm (i : Fin 3) : ‖(unit3 i : Vel)‖ = 1 := by simp [unit3]

theorem tube_mono {a b : ℝ} {z : ComplexVel} (hz : z ∈ tube a) (h : a ≤ b) : z ∈ tube b := lt_of_lt_of_le hz h

/-- The derivative along a coordinate. -/
def partialC (F : ComplexVel → ℂ) (i : Fin 3) (z : ComplexVel) : ℂ := deriv (fun s : ℂ => F (z + s • up (unit3 i))) 0

theorem line_in {σ : ℝ} {z : ComplexVel} (hz : z ∈ tube (ρ-σ)) (i : Fin 3) {s : ℂ} (hs : s ∈ Metric.ball (0:ℂ) σ) : z + s • up (unit3 i) ∈ tube ρ := by
  have hz' : ‖im z‖ < ρ-σ := hz
  rw [mem_ball_zero_iff] at hs
  exact tube_line (by rw [unit_norm,mul_one]; linarith)

theorem partial_taylor (hs : Sliced ρ F) (hb : ∀ z ∈ tube ρ, ‖F z‖ ≤ K) {σ : ℝ} (hσ : 0 < σ) {z : ComplexVel} (hz : z ∈ tube (ρ-σ)) (i : Fin 3)
    {s : ℂ} (hs' : ‖s‖ ≤ σ/2) : ‖F (z + s • up (unit3 i)) - F z - s * partialC F i z‖ ≤ 64*K/σ^2*‖s‖^2 := by
  have := holo_taylor (φ := fun s : ℂ => F (z + s • up (unit3 i))) hσ (fun t ht => (hs.at (line_in hz i ht)).differentiableWithinAt)
    (fun t ht => hb _ (line_in hz i ht)) hs'
  simp only [zero_smul,add_zero] at this
  exact this

theorem partial_bound (hs : Sliced ρ F) (hb : ∀ z ∈ tube ρ, ‖F z‖ ≤ K) {σ : ℝ} (hσ : 0 < σ) {z : ComplexVel} (hz : z ∈ tube (ρ-σ)) (i : Fin 3) :
    ‖partialC F i z‖ ≤ 2*K/σ := by
  have := holo_deriv (φ := fun s : ℂ => F (z + s • up (unit3 i))) hσ (fun t ht => (hs.at (line_in hz i ht)).differentiableWithinAt)
    (fun t ht => hb _ (line_in hz i ht)) (a := σ/2) (by positivity) (s := 0) (by rw [norm_zero]; linarith)
  exact this.trans (le_of_eq (by field_simp))

theorem partial_sliced (hs : Sliced ρ F) (hb : ∀ z ∈ tube ρ, ‖F z‖ ≤ K) {σ : ℝ} (hσ : 0 < σ) (i : Fin 3) : Sliced (ρ-σ) (partialC F i) := by
  let a (n : ℕ) : ℝ := σ/2*(1/((n:ℝ)+1))
  have ha (n) : 0 < a n := by simp only [a]; positivity
  have ha' (n) : a n ≤ σ/2 := by
    simp only [a]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hlim : Tendsto (fun n => 64*K/σ^2*a n) atTop (𝓝 0) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (σ/2)).const_mul (64*K/σ^2)
    simpa only [mul_zero] using this
  refine sliced_limit (u := fun n z => ((a n : ℝ) : ℂ)⁻¹ * (F (z + up (a n • unit3 i)) - F z)) (fun n z hz e => ?_) hlim fun n z hz => ?_
  · have hz' : z ∈ tube ρ := tube_mono hz (by linarith)
    have h₁ := hs _ (tube_shift hz' (a n • unit3 i)) e
    have e₁ : (fun s : ℂ => F (z + up (a n • unit3 i) + s • up e)) = fun s : ℂ => F (z + s • up e + up (a n • unit3 i)) := by
      funext s; congr 1; abel
    rw [e₁] at h₁
    exact (h₁.sub (hs z hz' e)).const_mul _
  · have hn : ‖((a n : ℝ) : ℂ)‖ = a n := by rw [Complex.norm_real,Real.norm_of_nonneg (ha n).le]
    have h₁ := partial_taylor hs hb hσ hz i (s := ((a n : ℝ) : ℂ)) (by rw [hn]; exact ha' n)
    rw [hn] at h₁
    have hne : ((a n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha n).ne'
    have e : ((a n : ℝ) : ℂ)⁻¹ * (F (z + up (a n • unit3 i)) - F z) - partialC F i z =
        ((a n : ℝ) : ℂ)⁻¹ * (F (z + ((a n : ℝ) : ℂ) • up (unit3 i)) - F z - ((a n : ℝ) : ℂ) * partialC F i z) := by
      rw [up_smul]
      field_simp
    rw [e,norm_mul,norm_inv,hn]
    refine (mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr (ha n).le)).trans (le_of_eq ?_)
    have := (ha n).ne'
    field_simp

/-- The increments in three complex directions, one after the other. -/
theorem quad_increment (hs : Sliced ρ F) (hb : ∀ z ∈ tube ρ, ‖F z‖ ≤ K) {σ : ℝ} (hσ : 0 < σ) {z : ComplexVel} (hz : z ∈ tube (ρ-4*σ)) :
    ∃ C, ∀ h : ComplexVel, ‖h‖ ≤ σ/2 → ‖F (z + h) - F z - ∑ i, h i * partialC F i z‖ ≤ C*‖h‖^2 := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hb z (tube_mono hz (by linarith)))
  let A := 64*K/σ^2
  let B := 4*(2*K/σ)/σ
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨3*A+3*B,fun h hh => ?_⟩
  have hi (i : Fin 3) : ‖h i‖ ≤ ‖h‖ := PiLp.norm_apply_le h i
  have hz' : ‖im z‖ < ρ-4*σ := hz
  let z₁ := z + h 0 • up (unit3 0)
  let z₂ := z₁ + h 1 • up (unit3 1)
  have e : z + h = z₂ + h 2 • up (unit3 2) := by
    ext j
    fin_cases j <;> simp [z₁,z₂,up,unit3]
  have t₁ : z₁ ∈ tube (ρ-3*σ) := tube_line (by rw [unit_norm,mul_one]; linarith [hi 0])
  have t₂ : z₂ ∈ tube (ρ-2*σ) := by
    have : ‖im z₁‖ < ρ-3*σ := t₁
    exact tube_line (by rw [unit_norm,mul_one]; linarith [hi 1])
  have into {w : ComplexVel} {a : ℝ} (hw : w ∈ tube (ρ-a)) (ha : σ ≤ a) : w ∈ tube (ρ-σ) := tube_mono hw (by linarith)
  have step {w : ComplexVel} (hw : w ∈ tube (ρ-σ)) (i : Fin 3) : ‖F (w + h i • up (unit3 i)) - F w - h i * partialC F i w‖ ≤ A*‖h‖^2 :=
    (partial_taylor hs hb hσ hw i ((hi i).trans hh)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hi i) 2) hA)
  have move {w : ComplexVel} (hw : w ∈ tube (ρ-σ-σ)) (i j : Fin 3) : ‖partialC F i (w + h j • up (unit3 j)) - partialC F i w‖ ≤ B*‖h‖ := by
    have hD := partial_sliced hs hb hσ i
    have hDb : ∀ z ∈ tube (ρ-σ), ‖partialC F i z‖ ≤ 2*K/σ := fun z hz => partial_bound hs hb hσ hz i
    have := holo_first (φ := fun s : ℂ => partialC F i (w + s • up (unit3 j))) hσ (fun t ht => (hD.at (line_in hw j ht)).differentiableWithinAt)
      (fun t ht => hDb _ (line_in hw j ht)) (s := h j) ((hi j).trans hh)
    simp only [zero_smul,add_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hi j) hB)
  have m (w : ComplexVel) {a : ℝ} (hw : w ∈ tube (ρ-a)) (ha : 2*σ ≤ a) : w ∈ tube (ρ-σ-σ) := tube_mono hw (by linarith)
  have a₀ := step (into hz (by linarith)) 0
  have a₁ := step (into t₁ (by linarith)) 1
  have a₂ := step (into t₂ (by linarith)) 2
  have b₁ := move (m z hz (by linarith)) 1 0
  have b₂ := move (m z hz (by linarith)) 2 0
  have b₃ := move (m z₁ t₁ (by linarith)) 2 1
  have hsum : F (z + h) - F z - ∑ i, h i * partialC F i z =
      (F z₁ - F z - h 0 * partialC F 0 z) + (F z₂ - F z₁ - h 1 * partialC F 1 z₁) + (F (z₂ + h 2 • up (unit3 2)) - F z₂ - h 2 * partialC F 2 z₂) +
      (h 1 * (partialC F 1 z₁ - partialC F 1 z) + h 2 * (partialC F 2 z₁ - partialC F 2 z) + h 2 * (partialC F 2 z₂ - partialC F 2 z₁)) := by
    rw [e,Fin.sum_univ_three]; ring
  have p (i : Fin 3) {x : ℂ} (hx : ‖x‖ ≤ B*‖h‖) : ‖h i * x‖ ≤ B*‖h‖^2 := by
    rw [norm_mul]
    exact (mul_le_mul (hi i) hx (norm_nonneg _) (norm_nonneg _)).trans (le_of_eq (by ring))
  rw [hsum]
  have n₁ := norm_add_le ((F z₁ - F z - h 0 * partialC F 0 z) + (F z₂ - F z₁ - h 1 * partialC F 1 z₁) + (F (z₂ + h 2 • up (unit3 2)) - F z₂ - h 2 * partialC F 2 z₂))
    (h 1 * (partialC F 1 z₁ - partialC F 1 z) + h 2 * (partialC F 2 z₁ - partialC F 2 z) + h 2 * (partialC F 2 z₂ - partialC F 2 z₁))
  have n₂ := norm_add₃_le (a := F z₁ - F z - h 0 * partialC F 0 z) (b := F z₂ - F z₁ - h 1 * partialC F 1 z₁) (c := F (z₂ + h 2 • up (unit3 2)) - F z₂ - h 2 * partialC F 2 z₂)
  have n₃ := norm_add₃_le (a := h 1 * (partialC F 1 z₁ - partialC F 1 z)) (b := h 2 * (partialC F 2 z₁ - partialC F 2 z)) (c := h 2 * (partialC F 2 z₂ - partialC F 2 z₁))
  have q₁ := p 1 b₁
  have q₂ := p 2 b₂
  have q₃ := p 2 b₃
  linarith

/-- Bounded functions with holomorphic slices are holomorphic. -/
theorem Sliced_holo (hs : Sliced ρ F) (hb : ∀ z ∈ tube ρ, ‖F z‖ ≤ K) : DifferentiableOn ℂ F (tube ρ) := by
  intro z hz
  have hz' : ‖im z‖ < ρ := hz
  let σ := (ρ-‖im z‖)/8
  have hσ : 0 < σ := by simp only [σ]; linarith
  obtain ⟨C,hC⟩ := quad_increment hs hb hσ (z := z) (by change ‖im z‖ < ρ-4*σ; simp only [σ]; linarith)
  let L : ComplexVel →L[ℂ] ℂ := ∑ i : Fin 3, partialC F i z • (EuclideanSpace.proj i : ComplexVel →L[ℂ] ℂ)
  have hL (h : ComplexVel) : L h = ∑ i, h i * partialC F i z := by
    simp only [L]
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    change partialC F 0 z * h 0 + partialC F 1 z * h 1 + partialC F 2 z * h 2 = _
    ring
  have hd : HasFDerivAt F L z := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have h₁ : (fun h : ComplexVel => F (z+h) - F z - L h) =O[𝓝 0] fun h => ‖h‖^2 := by
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [Metric.closedBall_mem_nhds (0:ComplexVel) (show 0 < σ/2 by positivity)] with h hh
      rw [hL,Real.norm_of_nonneg (by positivity)]
      exact hC h (mem_closedBall_zero_iff.mp hh)
    exact h₁.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id (E' := ComplexVel) (n := 2) (by norm_num))
  exact hd.differentiableAt.differentiableWithinAt

/-! ### Real derivatives of every order -/

/-- A complex number in the direction of a coordinate. -/
def along (i : Fin 3) : ℂ →L[ℝ] (Vel →L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun w => (EuclideanSpace.proj i : Vel →L[ℝ] ℝ).smulRight w
      map_add' := fun w w' => by ext y; change (y i) • (w+w') = (y i) • w + (y i) • w'; exact smul_add _ _ _
      map_smul' := fun a w => by ext y; change (y i) • (a • w) = a • ((y i) • w); exact smul_comm _ _ _ }
    ‖(EuclideanSpace.proj i : Vel →L[ℝ] ℝ)‖ fun w => (ContinuousLinearMap.norm_smulRight_apply _ _).le

theorem along_apply (i : Fin 3) (w : ℂ) (y : Vel) : along i w y = (y i : ℂ) * w := by
  change (y i) • w = _
  exact Complex.real_smul

theorem real_deriv (hs : Sliced ρ F) (hb : ∀ z ∈ tube ρ, ‖F z‖ ≤ K) (hρ : 0 < ρ) (x : Vel) :
    HasFDerivAt (fun x : Vel => F (up x)) (∑ i, along i (partialC F i (up x))) x := by
  obtain ⟨C,hC⟩ := quad_increment hs hb (σ := ρ/8) (by positivity) (z := up x) (tube_axis (by linarith) x)
  have hup (y : Vel) : ‖up y‖ = ‖y‖ := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    simp [up]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h₁ : (fun y : Vel => F (up (x+y)) - F (up x) - (∑ i, along i (partialC F i (up x))) y) =O[𝓝 0] fun y => ‖y‖^2 := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Metric.closedBall_mem_nhds (0:Vel) (show 0 < ρ/8/2 by positivity)] with y hy
    have := hC (up y) (by rw [hup]; exact mem_closedBall_zero_iff.mp hy)
    rw [hup] at this
    rw [Real.norm_of_nonneg (by positivity),clm_sum,up_add]
    simp_rw [along_apply]
    exact this
  exact h₁.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id (E' := Vel) (n := 2) (by norm_num))

/-- All derivatives on the real velocities are bounded, with bounds that depend only on the width and on the bound in the strip. -/
theorem real_smooth (n : ℕ) : ∀ ρ K : ℝ, 0 < ρ → ∃ C, ∀ F : ComplexVel → ℂ, Sliced ρ F → (∀ z ∈ tube ρ, ‖F z‖ ≤ K) →
    ContDiff ℝ n (fun x : Vel => F (up x)) ∧ ∀ x, ‖iteratedFDeriv ℝ n (fun x : Vel => F (up x)) x‖ ≤ C := by
  induction n with
  | zero =>
    intro ρ K hρ
    refine ⟨K,fun F hs hb => ⟨?_,fun x => ?_⟩⟩
    · rw [Nat.cast_zero,contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun x => (real_deriv hs hb hρ x).continuousAt
    · rw [norm_iteratedFDeriv_zero]
      exact hb _ (tube_axis hρ x)
  | succ n ih =>
    intro ρ K hρ
    obtain ⟨C,hC⟩ := ih (ρ/2) (2*K/(ρ/2)) (by positivity)
    refine ⟨∑ i : Fin 3, ‖along i‖*C,fun F hs hb => ?_⟩
    have hh : ρ/2 = ρ-ρ/2 := by ring
    have hD (i : Fin 3) := hC (partialC F i) (by rw [hh]; exact partial_sliced hs hb (by positivity) i)
      (fun z hz => partial_bound hs hb (by positivity) (by rw [hh] at hz; exact hz) i)
    have hder : fderiv ℝ (fun x : Vel => F (up x)) = fun x => ∑ i, along i (partialC F i (up x)) :=
      funext fun x => (real_deriv hs hb hρ x).fderiv
    have hcomp (i : Fin 3) : ContDiff ℝ n (fun x : Vel => along i (partialC F i (up x))) := (along i).contDiff.comp (hD i).1
    constructor
    · rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_fderiv]
      refine ⟨fun x => (real_deriv hs hb hρ x).differentiableAt,by simp,?_⟩
      rw [hder]
      exact ContDiff.sum fun i _ => hcomp i
    · intro x
      rw [← norm_iteratedFDeriv_fderiv,hder]
      rw [iteratedFDeriv_sum (f := fun (i : Fin 3) (x : Vel) => along i (partialC F i (up x))) (u := Finset.univ) (fun i _ => hcomp i),
        Finset.sum_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (along i) ((hD i).1.contDiffAt (x := x)) le_rfl
      exact this.trans (mul_le_mul_of_nonneg_left ((hD i).2 x) (norm_nonneg _))

end Kinetic.Short.Wide
end
