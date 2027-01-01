module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutChainLimit
public import Kinetic.KacTimesTurn

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.NoCut.Link

/-! The entropy identity for a curve in rotation coordinates, for the weights `|k|^γ` with `0 ≤ γ ≤ 1`. -/

/-! ### The moment of one particle -/

def mo (γ : ℝ) (u : Density) : ℝ := ∫ v, ‖v‖ ^ (2+γ) * u v

theorem mo_nn {γ : ℝ} {u : Density} (hu : ∀ v, 0 ≤ u v) : 0 ≤ mo γ u :=
  integral_nonneg fun v => mul_nonneg (by positivity) (hu v)

theorem wide_bound {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {u : Density} (hu : Admissible u)
    (hi : Integrable fun v => ‖v‖ ^ (2+γ) * u v) :
    Integrable (wideEnv γ u) ∧ (∫ z, wideEnv γ u z) ≤ 25 * (mass u * (mass u + 2 * mo γ u)) := by
  let g : Density := fun v => ‖v‖ ^ (2+γ) * u v
  have hf := hu.2.2.1
  let h : Pair → ℝ := fun z => 25 * (u z.1 * u z.2 + (g z.1 * u z.2 + u z.1 * g z.2))
  have hm : Integrable h := ((hf.mul_prod hf).add ((hi.mul_prod hf).add (hf.mul_prod hi))).const_mul 25
  have hle (z : Pair) : wideEnv γ u z ≤ h (velocityEquiv z) := by
    let x := ‖z.1+(1/2:ℝ) • z.2‖
    let y := ‖z.1-(1/2:ℝ) • z.2‖
    have hx : 0 ≤ x := norm_nonneg _
    have hy : 0 ≤ y := norm_nonneg _
    have hs : arcScale z = 1 + 2*x^2 + 2*y^2 := by
      simp only [arcScale,x,y]
      rw [norm_add_sq_real,norm_sub_sq_real,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      ring
    have hp : 0 ≤ (2+γ)/2 := by linarith
    have e (t : ℝ) (ht : 0 ≤ t) : (t^2) ^ ((2+γ)/2) = t ^ (2+γ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul ht]; congr 1; push_cast; ring
    have h5 : (5:ℝ) ^ ((2+γ)/2) ≤ 25 := by
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show (2+γ)/2 ≤ 2 by linarith)).trans ?_
      norm_num
    have hb : arcMom γ z ≤ 25 * (1 + (x ^ (2+γ) + y ^ (2+γ))) := by
      unfold arcMom
      rw [hs]
      let M := max 1 (max (x^2) (y^2))
      have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
      have h₁ : 1 + 2*x^2 + 2*y^2 ≤ 5 * M := by
        have a₁ : 1 ≤ M := le_max_left _ _
        have a₂ : x^2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
        have a₃ : y^2 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
        linarith
      have h₂ : M ^ ((2+γ)/2) ≤ 1 + (x ^ (2+γ) + y ^ (2+γ)) := by
        have p₁ : 0 ≤ x ^ (2+γ) := by positivity
        have p₂ : 0 ≤ y ^ (2+γ) := by positivity
        rcases max_choice 1 (max (x^2) (y^2)) with h | h
        · simp only [M,h,Real.one_rpow]; linarith
        · rcases max_choice (x^2) (y^2) with h' | h'
          · simp only [M,h,h',e x hx]; linarith
          · simp only [M,h,h',e y hy]; linarith
      calc _ ≤ (5*M) ^ ((2+γ)/2) := Real.rpow_le_rpow (by positivity) h₁ hp
        _ = 5 ^ ((2+γ)/2) * M ^ ((2+γ)/2) := Real.mul_rpow (by norm_num) hM
        _ ≤ _ := by gcongr
    have hbn := binary_nonneg hu.2.1 z
    refine (mul_le_mul_of_nonneg_right hb hbn).trans (le_of_eq ?_)
    change 25 * (1 + (x ^ (2+γ) + y ^ (2+γ))) * (u (z.1+(1/2:ℝ) • z.2) * u (z.1-(1/2:ℝ) • z.2)) = h (velocities z)
    simp only [h,g,velocities,x,y]
    ring
  have hj : Integrable fun z => h (velocityEquiv z) := coordinate_volume.integrable_comp_of_integrable hm
  have hw : Integrable (wideEnv γ u) := by
    refine hj.mono' ((arcMom_meas γ).mul (binary_measurable hu.1)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have hn : 0 ≤ wideEnv γ u z := mul_nonneg (arcMom_pos _ _).le (binary_nonneg hu.2.1 z)
    rw [Real.norm_of_nonneg hn]
    exact hle z
  refine ⟨hw,(integral_mono hw hj hle).trans (le_of_eq ?_)⟩
  rw [coordinate_volume.integral_comp' h]
  change (∫ z, 25 * (u z.1 * u z.2 + (g z.1 * u z.2 + u z.1 * g z.2)) ∂(volume.prod volume)) = _
  have i₁ : Integrable (fun z : Vel × Vel => u z.1 * u z.2) (volume.prod volume) := hf.mul_prod hf
  have i₂ : Integrable (fun z : Vel × Vel => g z.1 * u z.2) (volume.prod volume) := hi.mul_prod hf
  have i₃ : Integrable (fun z : Vel × Vel => u z.1 * g z.2) (volume.prod volume) := hf.mul_prod hi
  have i₄ : Integrable (fun z : Vel × Vel => g z.1 * u z.2 + u z.1 * g z.2) (volume.prod volume) := i₂.add i₃
  rw [integral_const_mul,integral_add i₁ i₄,integral_add i₂ i₃,integral_prod_mul,integral_prod_mul,integral_prod_mul]
  change 25 * (mass u * mass u + (mo γ u * mass u + mass u * mo γ u)) = _
  ring

theorem tail_moment {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : Integrable fun v : Vel => ‖v‖ ^ (2+γ) * heavyTail v := by
  have hr : (Module.finrank ℝ Vel : ℝ) < 7 := by
    rw [show Module.finrank ℝ Vel = 3 from finrank_euclideanSpace_fin]; norm_num
  have h := integrable_rpow_neg_one_add_norm_sq (E := Vel) (μ := (volume : Measure Vel)) (r := 7) hr
  refine h.mono' ((by fun_prop : Measurable fun v : Vel => ‖v‖ ^ (2+γ)).mul heavyTail_admissible.1).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  have hs : 1 ≤ 1 + ‖v‖^2 := le_add_of_nonneg_right (sq_nonneg _)
  have hs0 : 0 < 1 + ‖v‖^2 := by positivity
  have ht : heavyTail v = (1 + ‖v‖^2) ^ (-5:ℝ) := by
    unfold heavyTail
    rw [Real.rpow_neg hs0.le,inv_pow]
    norm_cast
  have hn : 0 ≤ ‖v‖ ^ (2+γ) * heavyTail v := mul_nonneg (by positivity) (heavyTail_admissible.2.1 v)
  have e : ‖v‖ ^ (2+γ) = (‖v‖^2) ^ ((2+γ)/2) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg v)]; congr 1; push_cast; ring
  rw [Real.norm_of_nonneg hn,e,ht]
  calc _ ≤ (1 + ‖v‖^2) ^ ((2+γ)/2) * (1 + ‖v‖^2) ^ (-5:ℝ) := by
        gcongr
        linarith
    _ = (1 + ‖v‖^2) ^ ((2+γ)/2 + (-5:ℝ)) := (Real.rpow_add hs0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hs (by linarith)

/-! ### Curves in rotation coordinates -/

theorem cross_le (a d : ℝ≥0∞) : crossRoot a d ≤ a + d := by
  have h : crossRoot (a+d) (a+d) = a + d := by
    rw [crossRoot,← sq,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  rw [← h]
  exact ENNReal.rpow_le_rpow (mul_le_mul' le_self_add le_add_self) (by norm_num)

theorem small_power {x ρ : ℝ} (hx : 0 ≤ x) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) : min 1 x ≤ x ^ ρ := by
  rcases le_total x 1 with h | h
  · rcases hx.eq_or_lt with h' | h'
    · subst h'
      exact (min_le_right _ _).trans (Real.rpow_nonneg le_rfl _)
    · refine (min_le_right _ _).trans ?_
      have := Real.rpow_le_rpow_of_exponent_ge h' h hρ'
      rwa [Real.rpow_one] at this
  · exact (min_le_left _ _).trans (Real.one_le_rpow h hρ)

section
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν] {γ B T t ρ δ : ℝ}
  {S : TurnSystem X ν (-γ) B} {f : Path}

/-- A curve whose action, production and moment of the order `2+γ` are integrable in the time. -/
structure Track (S : TurnSystem X ν (-γ) B) (f : Path) (T ρ : ℝ) : Prop where
  bound : EnergyBound f T
  act : (∫⁻ τ in Ioc 0 T, ∫⁻ r, S.A f (τ,r) ∂ν) < ⊤
  dis : (∫⁻ τ in Ioc 0 T, ∫⁻ r, S.D f (τ,r) ∂ν) < ⊤
  wide : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), Integrable fun v => ‖v‖ ^ (2+γ) * f τ v
  fin : IntegrableOn (fun τ => mo γ (f τ)) (Ioc 0 T)
  angle : (∫⁻ r, ENNReal.ofReal (S.ψ r ^ (2*ρ)) ∂ν) < ⊤

theorem mo_meas (hf : Measurable (Function.uncurry f)) : Measurable fun τ => mo γ (f τ) := by
  have h : Measurable fun p : ℝ × Vel => ‖p.2‖ ^ (2+γ) * f p.1 p.2 :=
    (by fun_prop : Measurable fun p : ℝ × Vel => ‖p.2‖ ^ (2+γ)).mul hf
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem Track.active (h : Track S f T ρ) (ht : t ≤ T) : S.active f 0 t := by
  have hm : Measurable fun τ => ∫⁻ r, S.A f (τ,r) ∂ν := (S.measurable_costs h.bound.2.1).1.lintegral_prod_right'
  exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht) (ae_lt_top hm h.act.ne)

theorem Track.budget (h : Track S f T ρ) (ht : t ≤ T) {G : ℝ × X → ℝ≥0∞}
    (hG : (∫⁻ τ in Ioc 0 T, ∫⁻ r, G (τ,r) ∂ν) < ⊤) : S.budget f G 0 t := by
  have hm : Measurable fun τ => ∫⁻ r, S.A f (τ,r) ∂ν := (S.measurable_costs h.bound.2.1).1.lintegral_prod_right'
  unfold TurnSystem.budget
  refine lt_of_le_of_lt (lintegral_mono fun τ => cross_le _ _) ?_
  rw [lintegral_add_left hm]
  exact ENNReal.add_lt_top.mpr ⟨(lintegral_mono_set (Ioc_subset_Ioc_right ht)).trans_lt h.act,
    (lintegral_mono_set (Ioc_subset_Ioc_right ht)).trans_lt hG⟩

/-- A cost of the angle with the moment as a factor. -/
def heatCost (S : TurnSystem X ν (-γ) B) (f : Path) (M κ : ℝ) (x : ℝ × X) : ℝ≥0∞ :=
  ENNReal.ofReal ((M + 2 * mo γ (f x.1)) * S.ψ x.2 ^ κ)

theorem heatCost_meas (hf : Measurable (Function.uncurry f)) (M κ : ℝ) : Measurable (heatCost S f M κ) := by
  have h₁ : Measurable fun x : ℝ × X => mo γ (f x.1) := (mo_meas hf).comp measurable_fst
  have h₂ : Measurable fun x : ℝ × X => S.ψ x.2 := S.measψ.comp measurable_snd
  exact (((h₁.const_mul 2).const_add M).mul (h₂.pow_const κ)).ennreal_ofReal

theorem Track.heat (h : Track S f T ρ) (M : ℝ) {κ : ℝ} (hκ : (∫⁻ r, ENNReal.ofReal (S.ψ r ^ κ) ∂ν) < ⊤) :
    (∫⁻ τ in Ioc 0 T, ∫⁻ r, heatCost S f M κ (τ,r) ∂ν) < ⊤ := by
  have hm : Measurable fun r => ENNReal.ofReal (S.ψ r ^ κ) := (S.measψ.pow_const κ).ennreal_ofReal
  have e (τ : ℝ) : (∫⁻ r, heatCost S f M κ (τ,r) ∂ν) =
      ENNReal.ofReal (M + 2 * mo γ (f τ)) * ∫⁻ r, ENNReal.ofReal (S.ψ r ^ κ) ∂ν := by
    rw [← lintegral_const_mul _ hm]
    exact lintegral_congr fun r => ENNReal.ofReal_mul' (Real.rpow_nonneg (S.nonneg r) _)
  simp_rw [e]
  have hmm : Measurable fun τ => ENNReal.ofReal (M + 2 * mo γ (f τ)) :=
    ((mo_meas h.bound.2.1).const_mul 2 |>.const_add M).ennreal_ofReal
  rw [lintegral_mul_const _ hmm]
  exact ENNReal.mul_lt_top ((integrable_const M).add (h.fin.const_mul 2)).lintegral_lt_top hκ

/-- The weight of a test function along the curve. -/
def reach (S : TurnSystem X ν (-γ) B) (ρ : ℝ) (p : (ℝ × X) × Pair) : ℝ :=
  S.ψ p.1.2 ^ ρ * (S.U p.1 p.2 * rhoWeight ρ p.2)

theorem reach_meas : Measurable (reach S ρ) :=
  (((S.measψ.comp measurable_snd).comp measurable_fst).pow_const ρ).mul
    (S.measU.mul ((rhoWeight_meas ρ).comp measurable_snd))

theorem Track.top (h : Track S f T ρ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Icc 0 T, mass (f τ) + energy (f τ) ≤ M ∧ mass (f τ) ≤ M ∧ 0 ≤ mass (f τ) := by
  obtain ⟨M,hM⟩ := h.bound.2.2.2
  have hx (τ) (hτ : τ ∈ Icc 0 T) : 0 ≤ mass (f τ) ∧ 0 ≤ energy (f τ) :=
    ⟨integral_nonneg (h.bound.2.2.1 τ hτ).2.1,integral_nonneg fun v => mul_nonneg (sq_nonneg _) ((h.bound.2.2.1 τ hτ).2.1 v)⟩
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,h.bound.1.le⟩
  exact ⟨M,by linarith [hM 0 h0,(hx 0 h0).1,(hx 0 h0).2],fun τ hτ => ⟨hM τ hτ,by linarith [hM τ hτ,(hx τ hτ).2],(hx τ hτ).1⟩⟩

/-- What is known at almost every time and rotation. -/
theorem Track.slice (h : Track S f T ρ) (ht : t ≤ T) : ∀ᵐ x ∂(volume.restrict (Ioc 0 t)).prod ν, x.1 ∈ Icc 0 T ∧
    (Integrable fun v => ‖v‖ ^ (2+γ) * f x.1 v) ∧ S.A f x < ⊤ ∧ S.D f x < ⊤ := by
  obtain ⟨h₁,h₂⟩ := S.measurable_costs h.bound.2.1
  have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht
  have hA : ∀ᵐ x ∂(volume.restrict (Ioc 0 t)).prod ν, S.A f x < ⊤ := by
    refine ae_lt_top h₁ (ne_of_lt ?_)
    rw [lintegral_prod _ h₁.aemeasurable]
    exact (lintegral_mono_set hsub).trans_lt h.act
  have hD : ∀ᵐ x ∂(volume.restrict (Ioc 0 t)).prod ν, S.D f x < ⊤ := by
    refine ae_lt_top h₂ (ne_of_lt ?_)
    rw [lintegral_prod _ h₂.aemeasurable]
    exact (lintegral_mono_set hsub).trans_lt h.dis
  filter_upwards [hA,hD,Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae_restrict_of_subset hsub h.wide)] with x a b c d
  exact ⟨⟨c.1.le,c.2.trans ht⟩,d,a,b⟩

theorem reach_int (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (h : Track S f T ρ) (ht : t ≤ T) :
    Integrable (reach S ρ) (TurnSystem.testMeasure ν 0 t) := by
  let μ := volume.restrict (Ioc 0 t)
  obtain ⟨M,hM0,hM⟩ := h.top
  let C := B * rhoConst ρ * (50 * M)
  have hr0 : 0 ≤ rhoConst ρ := sq_nonneg _
  have hc₀ : 0 ≤ C := mul_nonneg (mul_nonneg (zero_le_one.trans S.one_le) hr0) (by positivity)
  have hm := (S.measurable_costs h.bound.2.1).1
  have hq := heatCost_meas (S := S) h.bound.2.1 M (2*ρ)
  have hc := h.budget ht (h.heat M h.angle)
  have hroot : Measurable (fun z => crossRoot (S.A f z) (heatCost S f M (2*ρ) z)) := (hm.mul hq).pow_const _
  have hi := (integrable_toReal_of_lintegral_ne_top hroot.aemeasurable
    (mixed_root_finite (μ := μ) (ν := ν) hm hq hc).ne).const_mul (Real.sqrt C)
  have he : ∀ᵐ x ∂μ.prod ν, Integrable (fun z => reach S ρ (x,z)) ∧
      |∫ z, ‖reach S ρ (x,z)‖|^2 ≤ C * (S.A f x).toReal * (heatCost S f M (2*ρ) x).toReal := by
    filter_upwards [h.slice ht] with x hx
    have hf := h.bound.2.2.1 x.1 hx.1
    obtain ⟨hw₁,hw₂⟩ := wide_bound h0 h1 hf hx.2.1
    obtain ⟨h₁,h₂⟩ := rho_cs (S.weight x.2) h0 hρ hρ' hf hw₁ (family_slice S.measU x) hx.2.2.1
    refine ⟨h₁.const_mul (S.ψ x.2 ^ ρ),?_⟩
    have hψ := Real.rpow_nonneg (S.nonneg x.2) ρ
    have hmo := mo_nn (γ := γ) hf.2.1
    have hms := (hM x.1 hx.1).2
    have hψ2 : S.ψ x.2 ^ (2*ρ) = (S.ψ x.2 ^ ρ)^2 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (S.nonneg x.2)]; congr 1; push_cast; ring
    have hI : (∫ z, wideEnv γ (f x.1) z) ≤ 25 * (M * (M + 2 * mo γ (f x.1))) := by
      refine hw₂.trans ?_
      have := hms.2
      gcongr
      · exact hms.1
      · exact hms.1
    simp only [reach,Real.norm_eq_abs,abs_mul (S.ψ x.2 ^ ρ),abs_of_nonneg hψ,integral_const_mul,sq_abs,mul_pow]
    rw [heatCost,ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Real.rpow_nonneg (S.nonneg x.2) _)),hψ2]
    have hA0 : 0 ≤ (S.A f x).toReal := ENNReal.toReal_nonneg
    have hB0 : 0 ≤ B * rhoConst ρ := mul_nonneg (zero_le_one.trans S.one_le) hr0
    calc (S.ψ x.2 ^ ρ)^2 * (∫ z, |S.U x z * rhoWeight ρ z|)^2
        ≤ (S.ψ x.2 ^ ρ)^2 * ((S.A f x).toReal * (B * rhoConst ρ * (2 * ∫ z, wideEnv γ (f x.1) z))) :=
          mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
      _ ≤ (S.ψ x.2 ^ ρ)^2 * ((S.A f x).toReal * (B * rhoConst ρ * (2 * (25 * (M * (M + 2 * mo γ (f x.1))))))) := by gcongr
      _ = _ := by simp only [C]; ring
  unfold TurnSystem.testMeasure
  rw [integrable_prod_iff reach_meas.aestronglyMeasurable]
  refine ⟨he.mono (fun _ h => h.1),hi.mono' ?_ (he.mono (fun _ h => work_sqrt_control hc₀ h.2))⟩
  exact reach_meas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

/-! ### Test functions -/

theorem reach_test (hρ : 0 ≤ ρ) (hρ' : ρ < 1) {φ : Density} (h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ v, |φ v| ≤ M)
    (h1 : ∀ v, ‖fderiv ℝ φ v‖ ≤ M) (h2 : ∀ x y, ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ M * ‖x-y‖)
    (p : (ℝ × X) × Pair) : ‖S.testFlow φ p‖ ≤ 4 * M * ‖reach S ρ p‖ := by
  let z := p.2
  let r := p.1.2
  let x := S.ψ r * ‖z.2‖
  have hψ := S.nonneg r
  have hx : 0 ≤ x := mul_nonneg hψ (norm_nonneg _)
  have hj := velocity_jump_bound h hM h1 h2 z.1 z.2 (S.R r z.2) ((S.R r).norm_map z.2)
  rw [norm_sub_rev] at hj
  have j₁ : |testDifference (S.R r) φ z| ≤ 4 * M * x := by
    refine hj.trans ?_
    calc M * min ‖z.2‖ 1 * ‖z.2 - S.R r z.2‖ ≤ M * 1 * x := by
          gcongr
          · exact min_le_right _ _
          · exact S.move r z.2
      _ ≤ 4 * M * x := by nlinarith [mul_nonneg hM hx]
  have j₂ : |testDifference (S.R r) φ z| ≤ 4 * M := by
    unfold testDifference pairTest
    have a₁ := abs_le.mp (hb (z.1 + (1/2:ℝ) • S.R r z.2))
    have a₂ := abs_le.mp (hb (z.1 - (1/2:ℝ) • S.R r z.2))
    have a₃ := abs_le.mp (hb (z.1 + (1/2:ℝ) • z.2))
    have a₄ := abs_le.mp (hb (z.1 - (1/2:ℝ) • z.2))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have j₃ : |testDifference (S.R r) φ z| ≤ 4 * M * (S.ψ r ^ ρ * rhoWeight ρ z) := by
    have h₄ : |testDifference (S.R r) φ z| ≤ 4 * M * min 1 x := by
      rcases le_total 1 x with h | h
      · rw [min_eq_left h,mul_one]; exact j₂
      · rw [min_eq_right h]; exact j₁
    refine h₄.trans (mul_le_mul_of_nonneg_left ((small_power hx hρ hρ'.le).trans ?_) (by positivity))
    simp only [x]
    rw [Real.mul_rpow hψ (norm_nonneg _)]
    unfold rhoWeight
    have := arcLog_one z
    have a₁ := Real.rpow_nonneg hψ ρ
    have a₂ := Real.rpow_nonneg (norm_nonneg z.2) ρ
    gcongr
    exact le_mul_of_one_le_right a₂ this
  have hV : ‖reach S ρ p‖ = |S.U p.1 p.2| * (S.ψ r ^ ρ * rhoWeight ρ z) := by
    unfold reach
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg hψ _),abs_of_nonneg (rhoWeight_nn _ _)]
    ring
  rw [TurnSystem.testFlow,Real.norm_eq_abs,abs_mul,hV]
  calc |S.U p.1 p.2| * |testDifference (S.R p.1.2) φ p.2| ≤ |S.U p.1 p.2| * (4 * M * (S.ψ r ^ ρ * rhoWeight ρ z)) :=
        mul_le_mul_of_nonneg_left j₃ (abs_nonneg _)
    _ = _ := by ring

theorem gaussian_rho (hd : 0 < δ) (hd' : δ ≤ 1) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ψ : ℝ, 0 ≤ ψ →
    ∀ R : Vel ≃ₗᵢ[ℝ] Vel, ∀ z : Pair, ‖z.2 - R z.2‖ ≤ ψ * ‖z.2‖ →
      Integrable (testWeight δ R z) ∧ (∫ v, testWeight δ R z v) ≤ K * (ψ ^ ρ * rhoWeight ρ z) := by
  obtain ⟨K,hK,h⟩ := gaussian_weighted_test hd hd'
  have hs := scaleMoment_nonneg hd
  refine ⟨K + 4 * scaleMoment δ,by positivity,fun ψ hψ R z hR => ?_⟩
  obtain ⟨h₁,h₂⟩ := h ψ hψ R z hR
  refine ⟨h₁,?_⟩
  obtain ⟨h₃,h₄⟩ := weightTotal_bound hd z R
  let x := ψ * ‖z.2‖
  have hx : 0 ≤ x := mul_nonneg hψ (norm_nonneg _)
  have hl := zero_le_one.trans (arcLog_one z)
  have b₁ : (∫ v, testWeight δ R z v) ≤ K * x * arcLog z := by
    refine h₂.trans ?_
    unfold arcWeight
    have : min ‖z.2‖ 1 ≤ 1 := min_le_right _ _
    have hn := norm_nonneg z.2
    calc K * (ψ * (‖z.2‖ * min ‖z.2‖ 1 * arcLog z)) ≤ K * (ψ * (‖z.2‖ * 1 * arcLog z)) := by gcongr
      _ = _ := by simp only [x]; ring
  have b₂ : (∫ v, testWeight δ R z v) ≤ 4 * scaleMoment δ * arcLog z := by
    refine (integral_mono h₁ h₃ fun v => ?_).trans (h₄.trans_eq (by ring))
    simp only [testWeight,testDifference,pairTest,gaussianTest,weightTotal,translatedG]
    have hv := zero_le_one.trans (velocityLog_one v)
    have g (u : Vel) : 0 ≤ gVel δ u := (gaussian_at_width hd).2.1 u
    rw [← mul_add,← mul_add,← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hv
    have a₁ := g (v - (z.1 + (1/2:ℝ) • R z.2))
    have a₂ := g (v - (z.1 - (1/2:ℝ) • R z.2))
    have a₃ := g (v - (z.1 + (1/2:ℝ) • z.2))
    have a₄ := g (v - (z.1 - (1/2:ℝ) • z.2))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have b₃ : (∫ v, testWeight δ R z v) ≤ (K + 4 * scaleMoment δ) * min 1 x * arcLog z := by
    rcases le_total 1 x with h | h
    · rw [min_eq_left h,mul_one]
      exact b₂.trans (mul_le_mul_of_nonneg_right (by linarith) hl)
    · rw [min_eq_right h]
      exact b₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx) hl)
  refine b₃.trans ?_
  have hp := small_power hx hρ hρ'.le
  have e : x ^ ρ = ψ ^ ρ * ‖z.2‖ ^ ρ := Real.mul_rpow hψ (norm_nonneg _)
  rw [e] at hp
  calc (K + 4 * scaleMoment δ) * min 1 x * arcLog z ≤ (K + 4 * scaleMoment δ) * (ψ ^ ρ * ‖z.2‖ ^ ρ) * arcLog z := by gcongr
    _ = _ := by unfold rhoWeight; ring

theorem raw_int (hd : 0 < δ) (hd' : δ ≤ 1) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hw : Integrable (reach S ρ) (TurnSystem.testMeasure ν 0 t)) :
    Integrable (fun p => velocityLog p.2 * |S.rawFlow δ p|) ((TurnSystem.testMeasure ν 0 t).prod volume) := by
  obtain ⟨K,hK,h⟩ := gaussian_rho hd hd' hρ hρ'
  let V := fun p : ((ℝ × X) × Pair) × Vel => velocityLog p.2 * |S.rawFlow δ p|
  have hm : Measurable V := (velocityLog_measurable.comp measurable_snd).mul (S.measurable_rawFlow δ).abs
  have hp (p) : 0 ≤ V p := mul_nonneg (zero_le_one.trans (velocityLog_one _)) (abs_nonneg _)
  have hi (x : (ℝ × X) × Pair) : Integrable (fun v => V (x,v)) ∧ (∫ v, ‖V (x,v)‖) ≤ K * ‖reach S ρ x‖ := by
    obtain ⟨hj,hb⟩ := h _ (S.nonneg x.1.2) _ x.2 (S.move x.1.2 _)
    have hx (v) : V (x,v) = |S.U x.1 x.2| * testWeight δ (S.R x.1.2) x.2 v := by
      simp only [V,TurnSystem.rawFlow,TurnSystem.testFlow,testWeight,abs_mul]
      ring
    simp_rw [Real.norm_of_nonneg (hp _),hx]
    refine ⟨hj.const_mul _,?_⟩
    rw [integral_const_mul,reach,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg (S.nonneg _) _),
      abs_mul,abs_of_nonneg (rhoWeight_nn _ _)]
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg (S.U x.1 x.2))).trans_eq (by ring)
  have : SFinite (TurnSystem.testMeasure ν 0 t) := by unfold TurnSystem.testMeasure; infer_instance
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x => (hi x).1,(hw.norm.const_mul K).mono'
    hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_⟩
  filter_upwards with x
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (hi x).2

theorem against_int (hd : 0 < δ) (hd' : δ ≤ 1) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hw : Integrable (reach S ρ) (TurnSystem.testMeasure ν 0 t))
    {L : Path} (hl : Measurable (Function.uncurry L)) {C : ℝ} (h : ∀ τ ∈ Ioc 0 t, ∀ v, |L τ v| ≤ C * velocityLog v) :
    Integrable (S.flowAgainst δ L) ((TurnSystem.testMeasure ν 0 t).prod volume) := by
  have hm : Measurable (fun p : ((ℝ × X) × Pair) × Vel => L p.1.1.1 p.2) :=
    hl.comp (show Measurable (fun p : ((ℝ × X) × Pair) × Vel => (p.1.1.1,p.2)) by fun_prop)
  refine ((raw_int hd hd' hρ hρ' hw).const_mul C).mono' (hm.mul (S.measurable_rawFlow δ)).aestronglyMeasurable ?_
  unfold TurnSystem.testMeasure
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioc)))] with p hp
  rw [TurnSystem.flowAgainst,Real.norm_eq_abs,abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _ hp _) (abs_nonneg _)

theorem test_limit (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hfs : Admissible (f 0)) (hft : Admissible (f t)) (h : S.pairTested f 0 t)
    (hw : Integrable (reach S ρ) (TurnSystem.testMeasure ν 0 t)) {g : Density} (hg : boundedTestLimit g) (hm : Measurable g) :
    Integrable (S.testFlow g) (TurnSystem.testMeasure ν 0 t) ∧
    (∫ v, g v * (f t v - f 0 v)) = (∫ p, S.testFlow g p ∂TurnSystem.testMeasure ν 0 t) / 4 := by
  obtain ⟨φ,hφ,hl,M,hM,hv,h₁,h₂⟩ := hg
  have hF : Integrable (fun v => f t v - f 0 v) := hft.2.2.1.sub hfs.2.2.1
  have hφm (n) := (hφ n).1.continuous.measurable
  have hleft : Tendsto (fun n => ∫ v, φ n v * (f t v - f 0 v)) atTop (𝓝 (∫ v, g v * (f t v - f 0 v))) := by
    refine tendsto_integral_of_dominated_convergence (fun v => M * ‖f t v - f 0 v‖)
      (fun n => ((hφm n).aestronglyMeasurable.mul hF.aestronglyMeasurable))
      (hF.norm.const_mul _) ?_ (ae_of_all _ fun v => (hl v).mul_const _)
    intro n
    filter_upwards with v
    rw [norm_mul,Real.norm_eq_abs (φ n v)]
    exact mul_le_mul_of_nonneg_right (hv n v) (norm_nonneg _)
  have hb (n) := reach_test (S := S) hρ hρ' (hφ n).1 hM (hv n) (h₁ n) (h₂ n)
  have hp (p) : Tendsto (fun n => S.testFlow (φ n) p) atTop (𝓝 (S.testFlow g p)) :=
    (testDifference_tendsto hl (S.R p.1.2) p.2).const_mul (S.U p.1 p.2)
  have hright := tendsto_integral_of_dominated_convergence (fun p => 4 * M * ‖reach S ρ p‖)
    (fun n => (S.flow_measurable (hφm n)).aestronglyMeasurable)
    (hw.norm.const_mul _) (fun n => ae_of_all _ (hb n)) (ae_of_all _ hp)
  exact ⟨(hw.norm.const_mul (4*M)).mono' (S.flow_measurable hm).aestronglyMeasurable
    (ae_of_all _ fun p => le_of_tendsto' (hp p).norm (fun n => hb n p)),
    tendsto_nhds_unique (hleft.congr' (Eventually.of_forall (fun n => h _ (hφ n)))) (hright.div_const 4)⟩

theorem mass_same (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hfs : Admissible (f 0)) (hft : Admissible (f t)) (h : S.pairTested f 0 t)
    (hw : Integrable (reach S ρ) (TurnSystem.testMeasure ν 0 t)) : mass (f t) = mass (f 0) := by
  have hh := (test_limit hρ hρ' hfs hft h hw const_test measurable_const).2
  simp only [TurnSystem.testFlow,testDifference,pairTest,sub_self,mul_zero,integral_zero,zero_div,
    one_mul,integral_sub hft.2.2.1 hfs.2.2.1,sub_eq_zero] at hh
  exact hh

theorem increment (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hfs : Admissible (f 0)) (hft : Admissible (f t)) (h : S.pairTested f 0 t)
    (hw : Integrable (reach S ρ) (TurnSystem.testMeasure ν 0 t)) (hd : 0 < δ) (v : Vel) :
    smooth δ (f t) v - smooth δ (f 0) v = ∫ τ in Ioc 0 t, S.Z δ τ v := by
  have hm : Measurable (gaussianTest δ v) := by unfold gaussianTest gVel; fun_prop
  obtain ⟨hi,he⟩ := test_limit hρ hρ' hfs hft h hw (gaussian_test hd v) hm
  unfold TurnSystem.testMeasure at hi he
  rw [integral_prod _ hi,integral_prod _ hi.integral_prod_left] at he
  unfold TurnSystem.Z smooth
  rw [← integral_sub (smooth_point_integrable hft.2.2.1 hd v) (smooth_point_integrable hfs.2.2.1 hd v),integral_div]
  simp only [gaussianTest,mul_sub] at he
  exact he

end

end Kinetic.NoCut.Link
end
