module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacHardQ

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Hard
open Weak

variable {γ A : ℝ} {b : ℝ → ℝ}

/-- A bounded increasing concave function that tends to the identity. -/
def tame (R x : ℝ) : ℝ := x / (1 + x/R)

section scalar
variable {R x y : ℝ}

theorem tame_eq (hR : 0 < R) (hx : 0 ≤ x) : tame R x = R - R^2/(R+x) := by
  unfold tame
  have : R + x ≠ 0 := by positivity
  have : 1 + x/R ≠ 0 := by positivity
  field_simp
  ring

theorem tame_nn (hR : 0 < R) (hx : 0 ≤ x) : 0 ≤ tame R x := div_nonneg hx (by positivity)
theorem tame_le (hR : 0 < R) (hx : 0 ≤ x) : tame R x ≤ x := div_le_self hx (by linarith [div_nonneg hx hR.le])
theorem tame_bdd (hR : 0 < R) (hx : 0 ≤ x) : tame R x ≤ R := by
  rw [tame_eq hR hx]
  have : 0 ≤ R^2/(R+x) := by positivity
  linarith
theorem tame_mono (hR : 0 < R) (hx : 0 ≤ x) (h : x ≤ y) : tame R x ≤ tame R y := by
  rw [tame_eq hR hx,tame_eq hR (hx.trans h)]
  have : R^2/(R+y) ≤ R^2/(R+x) := div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  linarith

/-- The defect of additivity. -/
def lack (R x y : ℝ) : ℝ := tame R x + tame R y - tame R (x+y)

theorem lack_nn (hR : 0 < R) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ lack R x y := by
  have h₁ : tame R x + tame R y - tame R (x+y) = x * (1/(1+x/R) - 1/(1+(x+y)/R)) + y * (1/(1+y/R) - 1/(1+(x+y)/R)) := by
    unfold tame
    ring
  have h₂ : 1/(1+(x+y)/R) ≤ 1/(1+x/R) := one_div_le_one_div_of_le (by positivity) (by gcongr; linarith)
  have h₃ : 1/(1+(x+y)/R) ≤ 1/(1+y/R) := one_div_le_one_div_of_le (by positivity) (by gcongr; linarith)
  unfold lack
  rw [h₁]
  exact add_nonneg (mul_nonneg hx (by linarith)) (mul_nonneg hy (by linarith))

theorem lack_le (hR : 0 < R) (hx : 0 ≤ x) (hy : 0 ≤ y) : lack R x y ≤ min x y := by
  unfold lack
  refine le_min ?_ ?_
  · have := tame_mono hR hy (by linarith : y ≤ x+y)
    linarith [tame_le hR hx]
  · have := tame_mono hR hx (by linarith : x ≤ x+y)
    linarith [tame_le hR hy]

theorem tame_limit (x : ℝ) : Tendsto (fun n : ℕ => tame (n+1) x) atTop (𝓝 x) := by
  have h₁ : Tendsto (fun n : ℕ => x/((n:ℝ)+1)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) x
  have h₂ := (tendsto_const_nhds (x := x)).div (h₁.const_add 1) (by norm_num)
  rw [add_zero,div_one] at h₂
  exact h₂

theorem lack_limit (x y : ℝ) : Tendsto (fun n : ℕ => lack (n+1) x y) atTop (𝓝 0) := by
  have := ((tame_limit x).add (tame_limit y)).sub (tame_limit (x+y))
  simpa [lack] using this

/-- The majorant for one collision. -/
theorem lack_weight (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) {k : ℝ} (hk : 0 ≤ k)
    (hxy : k ≤ Real.sqrt x + Real.sqrt y) : k^γ * min x y ≤ 4 * ((1+x)*(1+y)) := by
  let a := Real.sqrt x
  let c := Real.sqrt y
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hax : a^2 = x := Real.sq_sqrt hx
  have hcy : c^2 = y := Real.sq_sqrt hy
  have hp : k^γ ≤ 1 + k := by
    rcases le_total k 1 with h|h
    · linarith [Real.rpow_le_one hk h h0]
    · have := Real.rpow_le_rpow_of_exponent_le h h1
      rw [Real.rpow_one] at this
      linarith
  have hm : min x y ≤ a*c := by
    rcases le_total a c with h|h
    · refine (min_le_left _ _).trans ?_
      rw [← hax]
      nlinarith
    · refine (min_le_right _ _).trans ?_
      rw [← hcy]
      nlinarith
  have hq : (1+k) ≤ (1+a)*(1+c) := by
    change k ≤ a + c at hxy
    nlinarith [mul_nonneg ha hc]
  have h₁ : a*(1+a) ≤ 2*(1+x) := by rw [← hax]; nlinarith [sq_nonneg (a-1)]
  have h₂ : c*(1+c) ≤ 2*(1+y) := by rw [← hcy]; nlinarith [sq_nonneg (c-1)]
  calc k^γ * min x y ≤ ((1+a)*(1+c)) * (a*c) :=
        mul_le_mul (hp.trans hq) hm (le_min hx hy) (by positivity)
    _ = (a*(1+a)) * (c*(1+c)) := by ring
    _ ≤ (2*(1+x)) * (2*(1+y)) := mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ = _ := by ring
end scalar

/-- The squares of the two velocities. -/
def fast (p : Pair) : ℝ := ‖p.1 + (1/2:ℝ) • p.2‖^2
def fast' (p : Pair) : ℝ := ‖p.1 - (1/2:ℝ) • p.2‖^2

/-- The majorant of the loss of the bounded energy. -/
def thick (A : ℝ) (g : Density) (p : Pair) : ℝ := A * (4 * ((1 + fast p) * (1 + fast' p))) * binaryDensity g p

theorem thick_facts {g : Density} {M : ℝ} (hg : Admissible g) (hA : 0 ≤ A) (hM : mass g + energy g ≤ M) :
    Integrable (thick A g) ∧ (∫ p, thick A g p) ≤ 4*A*M^2 := by
  have hu := Tail.moment_int hg
  let u (v : Vel) := (1+‖v‖^2) * g v
  have h₁ : Integrable (fun p : Pair => u (velocityEquiv p).1 * u (velocityEquiv p).2) :=
    coordinate_volume.integrable_comp_of_integrable (hu.mul_prod hu)
  have e (p : Pair) : thick A g p = (4*A) * (u (velocityEquiv p).1 * u (velocityEquiv p).2) := by
    change A * (4 * ((1 + ‖p.1 + (1/2:ℝ) • p.2‖^2) * (1 + ‖p.1 - (1/2:ℝ) • p.2‖^2))) *
      (g (p.1 + (1/2:ℝ) • p.2) * g (p.1 - (1/2:ℝ) • p.2)) = (4*A) * (((1+‖p.1 + (1/2:ℝ) • p.2‖^2) * g (p.1 + (1/2:ℝ) • p.2)) *
        ((1+‖p.1 - (1/2:ℝ) • p.2‖^2) * g (p.1 - (1/2:ℝ) • p.2)))
    ring
  refine ⟨(h₁.const_mul (4*A)).congr (ae_of_all _ fun p => (e p).symm),?_⟩
  simp_rw [e]
  rw [integral_const_mul]
  have h₂ : (∫ p : Pair, u (velocityEquiv p).1 * u (velocityEquiv p).2) = (∫ v, u v)^2 := by
    refine (coordinate_volume.integral_comp' (fun p : Pair => u p.1 * u p.2)).trans ?_
    rw [sq]
    exact integral_prod_mul u u
  have h₃ : (∫ v, u v) = mass g + energy g := by
    unfold mass energy
    rw [← integral_add hg.2.2.1 hg.2.2.2]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [u]
    ring
  rw [h₂,h₃]
  have h₄ := add_nonneg (mass_nn hg) (energy_nn hg)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₄ hM 2) (by positivity)

/-- The bounded energy as a test function. -/
def soft (n : ℕ) (v : Vel) : ℝ := tame (n+1) (‖v‖^2)

theorem soft_meas (n : ℕ) : Measurable (soft n) := by
  unfold soft tame
  fun_prop

theorem soft_bdd (n : ℕ) (v : Vel) : |soft n v| ≤ n+1 := by
  have hR : (0:ℝ) < (n:ℝ)+1 := by positivity
  have h₀ : 0 ≤ soft n v := tame_nn hR (sq_nonneg _)
  rw [abs_of_nonneg h₀]
  exact tame_bdd hR (sq_nonneg _)

/-- The loss of the bounded energy in one collision. -/
theorem soft_jump (h : Cap γ b A) {g : Density} (hg : Admissible g) (n : ℕ) (z : Collision) :
    -(A * (‖z.1.2‖^γ * lack (n+1) (fast z.1) (fast' z.1)) * binaryDensity g z.1) ≤ forth γ b g z * jump (soft n) z := by
  have hR : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hx : 0 ≤ fast z.1 := sq_nonneg _
  have hy : 0 ≤ fast' z.1 := sq_nonneg _
  have hl := lack_nn hR hx hy
  let x' := ‖z.1.1 + (1/2:ℝ) • (‖z.1.2‖ • z.2.val)‖^2
  let y' := ‖z.1.1 - (1/2:ℝ) • (‖z.1.2‖ • z.2.val)‖^2
  have hsum : x' + y' = fast z.1 + fast' z.1 := by
    have hn := norm_direction_scaled z.1.2 z.2
    simp only [x',y',fast,fast',norm_add_sq_real,norm_sub_sq_real,norm_smul (1/2:ℝ),hn]
    ring
  have h₁ : -lack (n+1) (fast z.1) (fast' z.1) ≤ jump (soft n) z := by
    change _ ≤ tame (n+1) x' + tame (n+1) y' - (tame (n+1) (fast z.1) + tame (n+1) (fast' z.1))
    have h₂ := lack_nn hR (sq_nonneg _ : 0 ≤ x') (sq_nonneg _ : 0 ≤ y')
    simp only [lack] at h₂ ⊢
    rw [hsum] at h₂
    linarith
  have hB : 0 ≤ binaryDensity g z.1 := binary_nn hg z.1
  have hf : forth γ b g z ≤ A * ‖z.1.2‖^γ * binaryDensity g z.1 := by
    refine mul_le_mul_of_nonneg_right ?_ hB
    change ‖z.1.2‖^γ * max 0 (b (angle z.1.2 z.2)) ≤ _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h.top _ ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩) (Real.rpow_nonneg (norm_nonneg _) _)
  have hf0 := forth_nn (γ := γ) (b := b) hg z
  calc _ = -((A * ‖z.1.2‖^γ * binaryDensity g z.1) * lack (n+1) (fast z.1) (fast' z.1)) := by ring
    _ ≤ -(forth γ b g z * lack (n+1) (fast z.1) (fast' z.1)) := neg_le_neg (mul_le_mul_of_nonneg_right hf hl)
    _ = forth γ b g z * -lack (n+1) (fast z.1) (fast' z.1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hf0

/-- The operator along a path of densities is integrable in time and velocity. -/
theorem hard_path (h : Cap γ b A) {f : Path} {M : ℝ} (hf : Measurable (Function.uncurry f))
    (hs : ∀ t ≥ 0, Admissible (f t) ∧ mass (f t) + energy (f t) ≤ M) (t : ℝ) :
    Integrable (fun p : ℝ × Vel => hardQ (power γ b) (f p.1) p.2) ((volume.restrict (Ioc 0 t)).prod volume) := by
  have hm := hard_meas (γ := γ) h.meas hf
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    obtain ⟨a₁,a₂⟩ := hs τ hτ.1.le
    exact (hard_facts h a₁ a₂).2.1
  · refine (integrable_const (12*A*M^2)).mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    obtain ⟨a₁,a₂⟩ := hs τ hτ.1.le
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hard_facts h a₁ a₂).2.2

/-- The energy of a conservative solution cannot decrease, so it is constant. -/
theorem energy_fixed (h : Cap γ b A) {f₀ : Density} (h0 : ProbState f₀) {f : Path} (hf : conservative (power γ b) f₀ f) :
    ∀ t ≥ 0, energy (f t) = energy f₀ := by
  let M := 1 + energy f₀
  obtain ⟨hd,hfm,hst,heq⟩ := hf
  have hs (t : ℝ) (ht : t ≥ 0) : Admissible (f t) ∧ mass (f t) + energy (f t) ≤ M := by
    obtain ⟨a₁,a₂,a₃,_⟩ := hst t ht
    exact ⟨a₁,by rw [a₂]; linarith⟩
  have he0 : energy (f 0) = energy f₀ := integral_congr_ae (hd.mono fun v hv => by simp only [hv])
  intro t ht
  refine le_antisymm (hst t ht).2.2.1 ?_
  rw [← he0]
  let E (n : ℕ) (g : Density) (p : Pair) := A * (‖p.2‖^γ * lack (n+1) (fast p) (fast' p)) * binaryDensity g p
  have hbj : Measurable fun x : ℝ × Pair => binaryDensity (f x.1) x.2 := by
    have h₁ : Measurable fun x : ℝ × Pair => f x.1 (x.2.1 + (1/2:ℝ) • x.2.2) := hfm.comp (measurable_fst.prodMk (by fun_prop))
    have h₂ : Measurable fun x : ℝ × Pair => f x.1 (x.2.1 - (1/2:ℝ) • x.2.2) := hfm.comp (measurable_fst.prodMk (by fun_prop))
    exact h₁.mul h₂
  have hlm (n : ℕ) : Measurable fun p : Pair => A * (‖p.2‖^γ * lack (n+1) (fast p) (fast' p)) := by
    unfold lack tame fast fast'
    fun_prop
  have hEj (n : ℕ) : Measurable fun x : ℝ × Pair => E n (f x.1) x.2 := ((hlm n).comp measurable_snd).mul hbj
  have hE0 (n : ℕ) {g : Density} (hg : Admissible g) (p : Pair) : 0 ≤ E n g p :=
    mul_nonneg (mul_nonneg h.nn (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (lack_nn (by positivity) (sq_nonneg _) (sq_nonneg _)))) (binary_nn hg p)
  have hEt (n : ℕ) {g : Density} (hg : Admissible g) (p : Pair) : E n g p ≤ thick A g p := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h.nn) (binary_nn hg p)
    refine (mul_le_mul_of_nonneg_left (lack_le (by positivity) (sq_nonneg _) (sq_nonneg _))
      (Real.rpow_nonneg (norm_nonneg _) _)).trans ?_
    refine lack_weight h.lo h.hi (sq_nonneg _) (sq_nonneg _) (norm_nonneg _) ?_
    change ‖p.2‖ ≤ Real.sqrt (‖p.1 + (1/2:ℝ) • p.2‖^2) + Real.sqrt (‖p.1 - (1/2:ℝ) • p.2‖^2)
    rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
    calc ‖p.2‖ = ‖(p.1 + (1/2:ℝ) • p.2) - (p.1 - (1/2:ℝ) • p.2)‖ := by congr 1; module
      _ ≤ _ := norm_sub_le _ _
  have hEi (n : ℕ) {g : Density} (hg : Admissible g) (hgM : mass g + energy g ≤ M) : Integrable (E n g) :=
    (thick_facts hg h.nn hgM).1.mono' ((hlm n).mul (binary_measurable hg.1)).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (hE0 n hg p)]
      exact hEt n hg p)
  let δ (n : ℕ) (s : ℝ) := ∫ p, E n (f s) p
  have hδm (n) : StronglyMeasurable (δ n) := (hEj n).stronglyMeasurable.integral_prod_right'
  have hδb (n : ℕ) (s : ℝ) (hs0 : 0 ≤ s) : |δ n s| ≤ 4*A*M^2 := by
    obtain ⟨a₁,a₂⟩ := hs s hs0
    obtain ⟨t₁,t₂⟩ := thick_facts a₁ h.nn a₂
    rw [abs_of_nonneg (integral_nonneg (hE0 n a₁))]
    exact (integral_mono (hEi n a₁ a₂) t₁ (hEt n a₁)).trans t₂
  have hδl (s : ℝ) (hs0 : 0 ≤ s) : Tendsto (fun n => δ n s) atTop (𝓝 0) := by
    obtain ⟨a₁,a₂⟩ := hs s hs0
    rw [← integral_zero Pair ℝ]
    refine tendsto_integral_of_dominated_convergence (thick A (f s)) (fun n => (hEi n a₁ a₂).aestronglyMeasurable)
      (thick_facts a₁ h.nn a₂).1 (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · rw [Real.norm_of_nonneg (hE0 n a₁ p)]
      exact hEt n a₁ p
    · have := (((lack_limit (fast p) (fast' p)).const_mul (‖p.2‖^γ)).const_mul A).mul_const (binaryDensity (f s) p)
      simpa using this
  have hj := hard_path h hfm hs t
  -- the bounded energies
  have hstep (n : ℕ) : (∫ v, soft n v * f 0 v) - (∫ s in Ioc 0 t, δ n s)/2 ≤ ∫ v, soft n v * f t v := by
    have a₀ := (hs 0 le_rfl).1.2.2.1
    have a₁ := (hs t ht).1.2.2.1
    have hjs : Integrable (fun p : ℝ × Vel => soft n p.2 * hardQ (power γ b) (f p.1) p.2) ((volume.restrict (Ioc 0 t)).prod volume) :=
      hj.bdd_mul (c := (n:ℝ)+1) ((soft_meas n).comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun p => soft_bdd n _)
    have h₁ : (∫ v, soft n v * f t v) - (∫ v, soft n v * f 0 v) = ∫ s in Ioc 0 t, ∫ v, soft n v * hardQ (power γ b) (f s) v := by
      rw [← integral_sub (bounded_int a₁ (soft_meas n) (soft_bdd n)) (bounded_int a₀ (soft_meas n) (soft_bdd n)),
        integral_integral_swap (f := fun s v => soft n v * hardQ (power γ b) (f s) v) hjs]
      refine integral_congr_ae ?_
      filter_upwards [heq t ht] with v hv
      simp only [integral_const_mul]
      rw [← hv.2]
      ring
    have h₂ : -((∫ s in Ioc 0 t, δ n s)/2) ≤ ∫ s in Ioc 0 t, ∫ v, soft n v * hardQ (power γ b) (f s) v := by
      rw [← integral_div,← integral_neg]
      have hi : IntegrableOn (δ n) (Ioc 0 t) := (integrable_const (4*A*M^2)).mono' (hδm n).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs' using hδb n s hs'.1.le)
      refine integral_mono_ae (hi.div_const 2).neg hjs.integral_prod_left ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
      obtain ⟨b₁,b₂⟩ := hs s hs'.1.le
      let := sphere_prob
      change -(δ n s/2) ≤ ∫ v, soft n v * hardQ (power γ b) (f s) v
      rw [(hard_test h b₁ (soft_meas n) (soft_bdd n)).2]
      have h₃ : -δ n s ≤ ∫ z, forth γ b (f s) z * jump (soft n) z ∂collisionLaw := by
        have h₄ : -δ n s = ∫ z : Collision, -E n (f s) z.1 ∂collisionLaw := by
          rw [integral_neg]
          congr 1
          change _ = ∫ z : Pair × Direction, E n (f s) z.1 ∂(volume : Measure Pair).prod sphereLaw
          rw [integral_fun_fst]
          simp [δ]
        rw [h₄]
        exact integral_mono ((hEi n b₁ b₂).comp_fst sphereLaw).neg (pairing_half h b₁ (soft_meas n) (soft_bdd n)).1
          fun z => soft_jump h b₁ n z
      linarith
    linarith
  have hsoft {g : Density} (hg : Admissible g) : Tendsto (fun n => ∫ v, soft n v * g v) atTop (𝓝 (energy g)) := by
    refine tendsto_integral_of_dominated_convergence (fun v => ‖v‖^2 * g v) (fun n => ((soft_meas n).mul hg.1).aestronglyMeasurable)
      hg.2.2.2 (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => (tame_limit (‖v‖^2)).mul_const _)
    have h₁ : 0 ≤ soft n v := tame_nn (by positivity) (sq_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg h₁ (hg.2.1 v))]
    exact mul_le_mul_of_nonneg_right (tame_le (by positivity) (sq_nonneg _)) (hg.2.1 v)
  have hzero : Tendsto (fun n => ∫ s in Ioc 0 t, δ n s) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 t)) (F := δ) (f := fun _ => 0) (fun _ => 4*A*M^2)
      (fun n => (hδm n).aestronglyMeasurable) (integrable_const _) (fun n => by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs' using hδb n s hs'.1.le) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs' using hδl s hs'.1.le)
    simpa using this
  have hl := (hsoft (hs 0 le_rfl).1).sub (hzero.div_const 2)
  rw [zero_div,sub_zero] at hl
  exact le_of_tendsto_of_tendsto' hl (hsoft (hs t ht).1) hstep

end Kinetic.Kac.Hard
end
