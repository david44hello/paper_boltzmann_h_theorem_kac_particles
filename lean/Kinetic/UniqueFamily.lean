module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.UniqueGain
public import Kinetic.UniqueLevel
public import Kinetic.UniqueBracket

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal ContDiff
namespace Kinetic

namespace Unique

open Weak Graze Tail

variable {γ R : ℝ} {K : Dynamics}

/-- The common properties of the gains of both equations. -/
structure Family (γ : ℝ) (K : Dynamics) (R : ℝ) (P : ℕ → Density → Pair → ℝ) (Q C : ℝ) (e : ℕ → ℝ) : Prop where
  Qnn : 0 ≤ Q
  Cnn : 0 ≤ C
  small : Tendsto e atTop (𝓝 0)
  meas : ∀ j φ, Mild φ R → Measurable (P j φ)
  bound : ∀ j φ, Mild φ R → (∀ v, |φ v| ≤ R) → ∀ z : Pair, 0 < ‖z.2‖ → |P j φ z| ≤ Q * ‖z.2‖^(γ+2)
  even : ∀ j φ, Mild φ R → ∀ z : Pair, P j φ (z.1,-z.2) = P j φ z
  mean : ∀ j φ M, Mild φ R → (∀ v, |φ v| ≤ R) → ExactMaxwellian M →
    (∫ z, binaryDensity (tilt M φ) z * P j φ z) = 0
  level : ∀ j φ M u, Mild φ R → (∀ v, |φ v| ≤ R) → ExactMaxwellian M → Admissible u → prodD γ K u < ⊤ →
    -(prodD γ K u).toReal - pairing γ K φ u ≤ (∫ z, kept u (tilt M φ) z * P j φ z)/2 +
      C * (∫ z, dense u (tilt M φ) z) + C * (e j * ∫ z : Pair, (1+‖z.2‖^2) * binaryDensity u z)
  value : ∀ ρ p A, Jet ρ p A R → ∃ Pj : ℕ → Pair → ℝ,
    (∀ j, ∀ᵐ z, Tendsto (fun n => P j (mol n ρ) z) atTop (𝓝 (Pj j z))) ∧
    ∀ v w q, v - w ≠ 0 → CollisionValue γ K ρ p A v w q →
      Tendsto (fun j => Pj j ((1/2:ℝ) • (v+w),v-w)) atTop (𝓝 q)

theorem family_landau (hl : -4 ≤ γ) (hg : γ < 0) (hR : 0 ≤ R) :
    ∃ P Q C e, Family γ .landau R P Q C e := by
  obtain ⟨C,hC,hlev⟩ := level_landau hl hg R
  refine ⟨fun _ φ => gainL γ φ,12*(R+R^2),C,fun _ => 0,by positivity,hC,tendsto_const_nhds,
    fun _ φ hφ => gainL_meas hφ.smooth γ,fun _ φ hφ _ => gainL_bound γ hφ,fun _ φ hφ => gainL_even hφ.smooth,
    fun _ φ M hφ hb hM => gainL_mean hl hg hM hφ hb,fun _ φ M u hφ hb hM hu hD => ?_,
    fun ρ p A h => ⟨fun _ => valueL γ p A,fun _ => gainL_limit h,fun v w q _ hq => ?_⟩⟩
  · have := hlev M φ u hM hφ hb hu hD
    rw [zero_mul,mul_zero,add_zero]
    exact this
  · have e₁ : (1/2:ℝ) • (v+w) + (1/2:ℝ) • (v-w) = v := by module
    have e₂ : (1/2:ℝ) • (v+w) - (1/2:ℝ) • (v-w) = w := by module
    have hq' : q = 4 * ‖v-w‖^γ * landauTerm p A v w := hq
    have : valueL γ p A ((1/2:ℝ) • (v+w),v-w) = q := by
      unfold valueL
      simp only [e₁,e₂]
      exact hq'.symm
    simp only [this]
    exact tendsto_const_nhds

theorem ends_mass {b : ℝ → ℝ} (hb : Good b) :
    Tendsto (fun j : ℕ => rateMass (fun θ => ends (1/((j:ℝ)+1)) b θ * bow θ^2)) atTop (𝓝 0) := by
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ends_small hb)
  rw [ENNReal.toReal_zero] at this
  exact this

theorem family_good (hl : -4 ≤ γ) (hg : γ < 0) {b : ℝ → ℝ} (hb : Angular b) (h0 : 0 < angularMoment b 2)
    (hR : 0 ≤ R) : ∃ P Q C e, Family γ (.boltzmann b) R P Q C e := by
  have hb' := good_of_angular hb h0
  obtain ⟨C,hC,hlev⟩ := level_boltz hl hg hb' R
  obtain ⟨Q,hQ,hbd⟩ := gain_bound hb' γ R
  have hη (j : ℕ) : 0 < 1/((j:ℝ)+1) := by positivity
  refine ⟨fun j φ => gainB γ (fun θ => max 0 (b θ)) (1/((j:ℝ)+1)) φ,Q,C,_,hQ,hC,ends_mass hb',
    fun j φ hφ => gain_measurable hφ.jump_meas hb'.meas γ _,fun j φ hφ hφb => hbd φ hφ hφb _ (hη j),
    fun j φ hφ => gain_even hφ.jump_meas hb'.meas,fun j φ M hφ hφb hM => gain_mean hb' hM hφ hφb (hη j) hl hg,
    fun j φ M u hφ hφb hM hu hD => ?_,fun ρ p A h => ⟨fun j => gainB γ (fun θ => max 0 (b θ)) (1/((j:ℝ)+1)) ρ,
      fun j => gain_limit hb' (hη j) (fun n => (mol_smooth n h.jet.1.1).continuous.measurable)
        (fun n v => mol_bound n h.zero v) h.limit,
      fun v w q hvw hq => gain_value hb.2.1 hvw hq⟩⟩
  have := hlev M φ u hM hφ hφb hu (by rw [power_max]; exact hD) _ (hη j)
  rw [power_max,pairing_max] at this
  exact this

theorem family_idle {b : ℝ → ℝ} (hb : Angular b) (h0 : angularMoment b 2 = 0) :
    Family γ (.boltzmann b) R (fun _ _ _ => 0) 0 0 (fun _ => 0) := by
  have hr := idle_rate (γ := γ) hb h0
  refine ⟨le_rfl,le_rfl,tendsto_const_nhds,fun _ _ _ => measurable_const,fun _ _ _ _ _ _ => by simp,
    fun _ _ _ _ => rfl,fun _ _ _ _ _ _ => by simp,fun _ φ M u _ _ _ _ _ => ?_,
    fun ρ p A _ => ⟨fun _ _ => 0,fun _ => ae_of_all _ fun _ => tendsto_const_nhds,fun v w q hvw hq => ?_⟩⟩
  · have hz : pairing γ (.boltzmann b) φ u = 0 := by
      change (∫ z, fluxDensity γ b φ u z ∂collisionLaw)/4 = 0
      rw [integral_eq_zero_of_ae (hr.mono fun z hz => by
        simp only [fluxDensity,hz,zero_mul,Pi.zero_apply]),zero_div]
    rw [hz]
    have := ENNReal.toReal_nonneg (a := prodD γ (.boltzmann b) u)
    simp only [mul_zero,integral_zero,zero_mul,zero_div,add_zero]
    linarith
  · obtain ⟨_,h₂⟩ := hq
    have hsm : Measurable fun θ => ENNReal.ofReal (b θ * θ^(2:ℝ) * Real.sin θ/2) :=
      (((hb.1.mul (by fun_prop)).mul Real.measurable_sin).div_const 2).ennreal_ofReal
    have h₁ := (setLIntegral_eq_zero_iff measurableSet_Ioo hsm).mp h0
    let g (θ : ℝ) := max 0 (b θ)
    have hgm : Measurable g := measurable_const.max hb.1
    have h₃ : (∫⁻ θ in Ioo (0:ℝ) Real.pi, ENNReal.ofReal (g θ * Real.sin θ/2)) = 0 := by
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
    have h₄ := (sphere_angle hgm (fun θ => le_max_left _ _) hvw).trans h₃
    have h₅ := (lintegral_eq_zero_iff (hgm.comp (Graze.angle_meas (v-w))).ennreal_ofReal).mp h₄
    have hzero : ∀ᵐ σ ∂sphereLaw, b (angle (v-w) σ) = 0 := by
      filter_upwards [h₅,angle_regular hvw] with σ hσ hr
      have : g (angle (v-w) σ) = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hσ) (le_max_left _ _)
      have h₆ : g (angle (v-w) σ) = b (angle (v-w) σ) := max_eq_right (hb.2.1 _ hr.1)
      rw [← h₆,this]
    have ht (n : ℕ) : truncatedQ γ b ρ v w n = 0 := by
      have hi : (∫ σ : Direction, if (1/(n+1:ℝ)) < angle (v-w) σ then b (angle (v-w) σ) *
          (Real.exp (jump ρ (((1/2:ℝ) • (v+w),v-w),σ)) - 1) else 0 ∂sphereLaw) = 0 :=
        integral_eq_zero_of_ae (hzero.mono fun σ hσ => by simp [hσ])
      change ‖v-w‖^γ * (∫ σ : Direction, if (1/(n+1:ℝ)) < angle (v-w) σ then b (angle (v-w) σ) *
          (Real.exp (jump ρ (((1/2:ℝ) • (v+w),v-w),σ)) - 1) else 0 ∂sphereLaw) = 0
      rw [hi,mul_zero]
    rw [show truncatedQ γ b ρ v w = fun _ => 0 from funext ht] at h₂
    exact h₂

theorem family_exists (hl : -4 ≤ γ) (hg : γ < 0) (hK : Admits K) (hR : 0 ≤ R) :
    ∃ P Q C e, Family γ K R P Q C e := by
  cases K with
  | landau => exact family_landau hl hg hR
  | boltzmann b =>
    rcases (zero_le (a := angularMoment b 2)).eq_or_lt with h0|h0
    · exact ⟨_,_,_,_,family_idle hK h0.symm⟩
    · exact family_good hl hg hK h0 hR

theorem velocity_ae {P : Vel → Vel → Prop} (h : ∀ᵐ z : Pair, P z.1 z.2) :
    ∀ᵐ z : Pair, P (z.1 + (1/2:ℝ) • z.2) (z.1 - (1/2:ℝ) • z.2) := coordinate_volume.quasiMeasurePreserving.ae h

theorem flip_ae {P : Pair → Prop} (h : ∀ᵐ z : Pair, P z) : ∀ᵐ z : Pair, P (z.1,-z.2) := by
  have h' : MeasurePreserving (fun z : Pair => (z.1,-z.2)) (volume : Measure Pair) volume :=
    (MeasurePreserving.id (volume : Measure Vel)).prod (Measure.measurePreserving_neg (volume : Measure Vel))
  exact h'.quasiMeasurePreserving.ae h

variable {P : ℕ → Density → Pair → ℝ} {Q C : ℝ} {e : ℕ → ℝ} {ρ : Density} {p : Vel → Covector} {A : Vel → Hessian}

/-- The limit of the gains for one exponent. -/
theorem Family.limits (h : Family γ K R P Q C e) (hJ : Jet ρ p A R) {q : Pair → ℝ}
    (hq : ∀ᵐ z : Pair, CollisionValue γ K ρ p A z.1 z.2 (q z)) : ∃ Pj : ℕ → Pair → ℝ,
    (∀ j, ∀ᵐ z, Tendsto (fun n => P j (mol n ρ) z) atTop (𝓝 (Pj j z))) ∧
    (∀ j, ∀ᵐ z : Pair, |Pj j z| ≤ Q * ‖z.2‖^(γ+2)) ∧
    (∀ᵐ z : Pair, Tendsto (fun j => Pj j z) atTop (𝓝 (q (z.1 + (1/2:ℝ) • z.2,z.1 - (1/2:ℝ) • z.2)))) ∧
    (∀ᵐ z : Pair, |q (z.1 + (1/2:ℝ) • z.2,z.1 - (1/2:ℝ) • z.2)| ≤ Q * ‖z.2‖^(γ+2)) ∧
    ∀ᵐ z : Pair, q (z.1 + (1/2:ℝ) • (-z.2),z.1 - (1/2:ℝ) • (-z.2)) =
      q (z.1 + (1/2:ℝ) • z.2,z.1 - (1/2:ℝ) • z.2) := by
  obtain ⟨Pj,h₁,h₂⟩ := h.value ρ p A hJ
  have hb (n) (v) := mol_bound n hJ.zero v
  have h₃ (j) : ∀ᵐ z : Pair, |Pj j z| ≤ Q * ‖z.2‖^(γ+2) := by
    filter_upwards [h₁ j,pair_norm_pos] with z hz hk
    exact le_of_tendsto' hz.abs fun n => h.bound j _ (hJ.mild n) (hb n) z hk
  have h₄ : ∀ᵐ z : Pair, Tendsto (fun j => Pj j z) atTop (𝓝 (q (z.1 + (1/2:ℝ) • z.2,z.1 - (1/2:ℝ) • z.2))) := by
    have hq' := velocity_ae (P := fun v w => CollisionValue γ K ρ p A v w (q (v,w))) hq
    filter_upwards [hq',pair_norm_pos] with z hz hk
    have e₂ : (z.1 + (1/2:ℝ) • z.2) - (z.1 - (1/2:ℝ) • z.2) = z.2 := by module
    have e₁ : (1/2:ℝ) • ((z.1 + (1/2:ℝ) • z.2) + (z.1 - (1/2:ℝ) • z.2)) = z.1 := by module
    have := h₂ _ _ _ (by rw [e₂]; exact norm_pos_iff.mp hk) hz
    rw [e₁,e₂] at this
    exact this
  refine ⟨Pj,h₁,h₃,h₄,?_,?_⟩
  · filter_upwards [h₄,ae_all_iff.mpr h₃] with z a b
    exact le_of_tendsto' a.abs b
  · have h₅ : ∀ j, ∀ᵐ z : Pair, Pj j (z.1,-z.2) = Pj j z := fun j => by
      filter_upwards [h₁ j,flip_ae (h₁ j)] with z a b
      simp only [h.even j _ (hJ.mild _)] at b
      exact tendsto_nhds_unique b a
    filter_upwards [h₄,flip_ae h₄,ae_all_iff.mpr h₅] with z a b c
    simp only [c] at b
    exact tendsto_nhds_unique b a

theorem tilt_le {M φ : Density} (hMp : ∀ v, 0 < M v) {v : Vel} (h : φ v ≤ R) : tilt M φ v ≤ M v * Real.exp R :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (hMp v).le

/-- The comparison state has no gain in the mean, also for weak derivatives. -/
theorem Family.mean_zero (h : Family γ K R P Q C e) (hl : -4 ≤ γ) (hg : γ < 0) {M : Density} (hM : ExactMaxwellian M)
    (hJ : Jet ρ p A R) {q' : Pair → ℝ} {Pj : ℕ → Pair → ℝ}
    (l₁ : ∀ j, ∀ᵐ z, Tendsto (fun n => P j (mol n ρ) z) atTop (𝓝 (Pj j z)))
    (l₂ : ∀ j, ∀ᵐ z : Pair, |Pj j z| ≤ Q * ‖z.2‖^(γ+2))
    (l₃ : ∀ᵐ z : Pair, Tendsto (fun j => Pj j z) atTop (𝓝 (q' z))) :
    (∫ z, binaryDensity (tilt M ρ) z * q' z) = 0 := by
  obtain ⟨A₀,a,hA₀,ha,hMm,hMp,hMl⟩ := exact_below hM
  have hA : 0 < A₀*Real.exp R := mul_pos hA₀ (Real.exp_pos R)
  have hb (n) (v) : |mol n ρ v| ≤ R := mol_bound n hJ.zero v
  have hms (n) : Measurable (mol n ρ) := (mol_smooth n hJ.jet.1.1).continuous.measurable
  have B₀ : Below (A₀*Real.exp R) a (tilt M ρ) := tilt_below hA₀ hMm hMp hMl hJ.meas hJ.zero
  have Bn (n) : Below (A₀*Real.exp R) a (tilt M (mol n ρ)) :=
    tilt_below hA₀ hMm hMp hMl (hms n) (ae_of_all _ (hb n))
  have Bc : Below (A₀*Real.exp R) a (tilt M fun _ => R) :=
    tilt_below hA₀ hMm hMp hMl measurable_const (ae_of_all _ fun v => by rw [abs_of_nonneg hJ.nn])
  have w₀ := pair_weight (γ := γ) hA ha hl hg Bc
  have gle (n) (z : Pair) : binaryDensity (tilt M (mol n ρ)) z ≤ binaryDensity (tilt M fun _ => R) z :=
    mul_le_mul (tilt_le hMp ((le_abs_self _).trans (hb n _))) (tilt_le hMp ((le_abs_self _).trans (hb n _)))
      ((Bn n).pos _).le ((Bc.pos _).le)
  have gle₀ : ∀ᵐ z : Pair, binaryDensity (tilt M ρ) z ≤ binaryDensity (tilt M fun _ => R) z := by
    filter_upwards [pair_ae hJ.zero] with z hz
    exact mul_le_mul (tilt_le hMp ((le_abs_self _).trans hz.1)) (tilt_le hMp ((le_abs_self _).trans hz.2))
      (B₀.pos _).le ((Bc.pos _).le)
  have gconv : ∀ᵐ z : Pair, Tendsto (fun n => binaryDensity (tilt M (mol n ρ)) z) atTop (𝓝 (binaryDensity (tilt M ρ) z)) := by
    filter_upwards [pair_ae hJ.limit] with z hz
    have c (v : Vel) (hv : Tendsto (fun n => mol n ρ v) atTop (𝓝 (ρ v))) :
        Tendsto (fun n => tilt M (mol n ρ) v) atTop (𝓝 (tilt M ρ v)) :=
      ((Real.continuous_exp.tendsto _).comp hv).const_mul _
    exact (c _ hz.1).mul (c _ hz.2)
  have hPjm (j) : AEStronglyMeasurable (Pj j) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (h.meas j _ (hJ.mild n)).aestronglyMeasurable) (l₁ j)
  have dom {x : ℝ} {y : ℝ} {z : Pair} (hy0 : 0 ≤ y) (hy : y ≤ binaryDensity (tilt M fun _ => R) z)
      (hx : |x| ≤ Q * ‖z.2‖^(γ+2)) : ‖y * x‖ ≤ Q * (‖z.2‖^(γ+2) * binaryDensity (tilt M fun _ => R) z) := by
    rw [norm_mul,Real.norm_of_nonneg hy0,Real.norm_eq_abs]
    refine (mul_le_mul hy hx (abs_nonneg _) (hy0.trans hy)).trans (le_of_eq (by ring))
  have s₁ (j : ℕ) : (∫ z, binaryDensity (tilt M ρ) z * Pj j z) = 0 := by
    have := tendsto_integral_of_dominated_convergence (F := fun n z => binaryDensity (tilt M (mol n ρ)) z * P j (mol n ρ) z)
      (f := fun z => binaryDensity (tilt M ρ) z * Pj j z) _
      (fun n => ((binary_measurable (Bn n).meas).mul (h.meas j _ (hJ.mild n))).aestronglyMeasurable) (w₀.const_mul Q)
      (fun n => pair_norm_pos.mono fun z hz => dom (binary_pos (Bn n).pos z).le (gle n z)
        (h.bound j _ (hJ.mild n) (hb n) z hz)) (by filter_upwards [gconv,l₁ j] with z a b using a.mul b)
    simp only [h.mean j _ M (hJ.mild _) (hb _) hM] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  have := tendsto_integral_of_dominated_convergence (F := fun j z => binaryDensity (tilt M ρ) z * Pj j z)
      (f := fun z => binaryDensity (tilt M ρ) z * q' z) _
      (fun j => (binary_measurable B₀.meas).aestronglyMeasurable.mul (hPjm j)) (w₀.const_mul Q)
      (fun j => by filter_upwards [gle₀,l₂ j] with z a b using dom (binary_pos B₀.pos z).le a b)
      (l₃.mono fun z hz => hz.const_mul _)
  simp only [s₁] at this
  exact tendsto_nhds_unique this tendsto_const_nhds

/-- The estimate at one time after the passage to the limit, for both equations. -/
theorem Family.fixed (h : Family γ K R P Q C e) (hl : -4 ≤ γ) (hg : γ < 0) {M : Density} (hM : ExactMaxwellian M)
    (m : ℝ) : ∃ C', 0 ≤ C' ∧ ∀ ρ p A, Jet ρ p A R → ∀ u, Admissible u → mass u ≤ m → prodD γ K u < ⊤ →
      Integrable (fun v => tilt M ρ v * InformationTheory.klFun (u v/tilt M ρ v)) →
      ∀ q : Pair → ℝ, Measurable q → (∀ᵐ z : Pair, CollisionValue γ K ρ p A z.1 z.2 (q z)) →
      ∀ ε > 0, ∀ᶠ n in atTop, -(prodD γ K u).toReal - pairing γ K (mol n ρ) u -
        (∫ z : Pair, u z.1 * tilt M ρ z.2 * q z) ≤ C' * gap u (tilt M ρ) + ε := by
  obtain ⟨A₀,a,hA₀,ha,hMm,hMp,hMl⟩ := exact_below hM
  have hA : 0 < A₀*Real.exp R := mul_pos hA₀ (Real.exp_pos R)
  obtain ⟨C',hC',hbr⟩ := bracket hA ha hl hg m Q C h.Qnn h.Cnn
  refine ⟨C',hC',fun ρ p A hJ u hu hm hD hi q hqm hq ε hε => ?_⟩
  obtain ⟨Pj,l₁,l₂,l₃,l₄,l₅⟩ := h.limits hJ hq
  have hb (n) (v) : |mol n ρ v| ≤ R := mol_bound n hJ.zero v
  have hms (n) : Measurable (mol n ρ) := (mol_smooth n hJ.jet.1.1).continuous.measurable
  have B₀ : Below (A₀*Real.exp R) a (tilt M ρ) := tilt_below hA₀ hMm hMp hMl hJ.meas hJ.zero
  have Bn (n) : Below (A₀*Real.exp R) a (tilt M (mol n ρ)) :=
    tilt_below hA₀ hMm hMp hMl (hms n) (ae_of_all _ (hb n))
  have Bc : Below (A₀*Real.exp R) a (tilt M fun _ => R) :=
    tilt_below hA₀ hMm hMp hMl measurable_const (ae_of_all _ fun v => by rw [abs_of_nonneg hJ.nn])
  have w₀ := pair_weight (γ := γ) hA ha hl hg Bc
  have wn (n) := pair_weight (γ := γ) hA ha hl hg (Bn n)
  have wρ := pair_weight (γ := γ) hA ha hl hg B₀
  let q' (z : Pair) := q (z.1 + (1/2:ℝ) • z.2,z.1 - (1/2:ℝ) • z.2)
  have hq'm : Measurable q' := hqm.comp (by fun_prop)
  have hpm : Measurable (fun z : Pair => ‖z.2‖^(γ+2)) := by fun_prop
  have hFm := binary_measurable hu.1
  have hF := binary_integrable hu.2.2.1
  -- bounds by one function
  have gle (n) (z : Pair) : binaryDensity (tilt M (mol n ρ)) z ≤ binaryDensity (tilt M fun _ => R) z :=
    mul_le_mul (tilt_le hMp ((le_abs_self _).trans (hb n _))) (tilt_le hMp ((le_abs_self _).trans (hb n _)))
      ((Bn n).pos _).le ((Bc.pos _).le)
  have gle₀ : ∀ᵐ z : Pair, binaryDensity (tilt M ρ) z ≤ binaryDensity (tilt M fun _ => R) z := by
    filter_upwards [pair_ae hJ.zero] with z hz
    exact mul_le_mul (tilt_le hMp ((le_abs_self _).trans hz.1)) (tilt_le hMp ((le_abs_self _).trans hz.2))
      (B₀.pos _).le ((Bc.pos _).le)
  let Z (z : Pair) := Q * (32*(‖z.2‖^(γ+2) * binaryDensity (tilt M fun _ => R) z) + ‖z.2‖^2*binaryDensity u z)
  have hZ : Integrable Z := ((w₀.const_mul 32).add (binary_moment hu).1).const_mul Q
  have hp0 (z : Pair) : 0 ≤ ‖z.2‖^(γ+2) := Real.rpow_nonneg (norm_nonneg _) _
  have gconv : ∀ᵐ z : Pair, Tendsto (fun n => binaryDensity (tilt M (mol n ρ)) z) atTop (𝓝 (binaryDensity (tilt M ρ) z)) := by
    filter_upwards [pair_ae hJ.limit] with z hz
    have c (v : Vel) (hv : Tendsto (fun n => mol n ρ v) atTop (𝓝 (ρ v))) :
        Tendsto (fun n => tilt M (mol n ρ) v) atTop (𝓝 (tilt M ρ v)) :=
      ((Real.continuous_exp.tendsto _).comp hv).const_mul _
    exact (c _ hz.1).mul (c _ hz.2)
  have kconv : ∀ᵐ z : Pair, Tendsto (fun n => kept u (tilt M (mol n ρ)) z) atTop (𝓝 (kept u (tilt M ρ) z)) := by
    filter_upwards [gconv] with z hz
    have hz0 := (binary_pos B₀.pos z).ne'
    unfold kept
    split_ifs
    · exact hz.mul ((cap_smooth.continuous.tendsto _).comp (tendsto_const_nhds.div hz hz0))
    · exact tendsto_const_nhds
  have dconv : Tendsto (fun n => ∫ z, dense u (tilt M (mol n ρ)) z) atTop (𝓝 (∫ z, dense u (tilt M ρ) z)) := by
    refine tendsto_integral_of_dominated_convergence (binaryDensity u)
      (fun n => (dense_meas hu.1 (Bn n).meas).aestronglyMeasurable) hF (fun n => ae_of_all _ fun z => ?_)
      (gconv.mono fun z hz => ?_)
    · rw [Real.norm_of_nonneg (dense_bounds hu (Bn n).pos z).1]
      exact (dense_bounds hu (Bn n).pos z).2
    · unfold dense
      split_ifs
      · exact (tendsto_const_nhds.sub (hz.const_mul 8)).max tendsto_const_nhds
      · exact tendsto_const_nhds
  have Zb {x : ℝ} {g : Density} (hg' : ∀ v, 0 < g v) {z : Pair}
      (hle : binaryDensity g z ≤ binaryDensity (tilt M fun _ => R) z) (hx : |x| ≤ Q * ‖z.2‖^(γ+2)) :
      ‖kept u g z * x‖ ≤ Z z := by
    have h₁ := (kept_bounds hu hg' z).1
    have h₂ := kept_weight hg hu hg' z
    rw [norm_mul,Real.norm_of_nonneg h₁,Real.norm_eq_abs]
    have h₃ := mul_le_mul_of_nonneg_left hx h₁
    have h₄ := mul_le_mul_of_nonneg_left (h₂.trans (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hle (hp0 z)) (by norm_num : (0:ℝ) ≤ 32)) le_rfl)) h.Qnn
    simp only [Z]
    linarith
  have kPconv (j : ℕ) : Tendsto (fun n => ∫ z, kept u (tilt M (mol n ρ)) z * P j (mol n ρ) z) atTop
      (𝓝 (∫ z, kept u (tilt M ρ) z * Pj j z)) := by
    refine tendsto_integral_of_dominated_convergence Z (fun n =>
      ((kept_meas hu.1 (Bn n).meas).mul (h.meas j _ (hJ.mild n))).aestronglyMeasurable) hZ
      (fun n => pair_norm_pos.mono fun z hz => Zb (Bn n).pos (gle n z) (h.bound j _ (hJ.mild n) (hb n) z hz)) ?_
    filter_upwards [kconv,l₁ j] with z a b using a.mul b
  have hPjm (j) : AEStronglyMeasurable (Pj j) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (h.meas j _ (hJ.mild n)).aestronglyMeasurable) (l₁ j)
  have kqconv : Tendsto (fun j => ∫ z, kept u (tilt M ρ) z * Pj j z) atTop (𝓝 (∫ z, kept u (tilt M ρ) z * q' z)) := by
    refine tendsto_integral_of_dominated_convergence Z (fun j =>
      (kept_meas hu.1 B₀.meas).aestronglyMeasurable.mul (hPjm j)) hZ (fun j => ?_) (l₃.mono fun z hz => hz.const_mul _)
    filter_upwards [gle₀,l₂ j] with z a b using Zb B₀.pos a b
  have hmean := h.mean_zero hl hg hM hJ l₁ l₂ l₃
  have hfin := hbr u (tilt M ρ) B₀ hu hm hi q' hq'm l₄ (l₅.mono fun z hz => hz) hmean
  have hcross : (∫ z, cross u (tilt M ρ) z * q' z) = ∫ z : Pair, u z.1 * tilt M ρ z.2 * q z :=
    pair_product (fun z : Pair => u z.1 * tilt M ρ z.2 * q z)
  rw [hcross] at hfin
  set E := ∫ z : Pair, (1+‖z.2‖^2) * binaryDensity u z
  have eE : Tendsto (fun j => C * (e j * E)) atTop (𝓝 0) := by simpa using (h.small.mul_const E).const_mul C
  obtain ⟨j,hj₁,hj₂⟩ := (((kqconv.div_const 2).eventually (gt_mem_nhds (show
    (∫ z, kept u (tilt M ρ) z * q' z)/2 < (∫ z, kept u (tilt M ρ) z * q' z)/2 + ε/3 by linarith))).and
    (eE.eventually (gt_mem_nhds (show 0 < ε/3 by positivity)))).exists
  have hsum := ((kPconv j).div_const 2).add (dconv.const_mul C)
  filter_upwards [hsum.eventually (gt_mem_nhds (show _ < (∫ z, kept u (tilt M ρ) z * Pj j z)/2 +
    C * (∫ z, dense u (tilt M ρ) z) + ε/3 by linarith))] with n hn
  have := h.level j _ M u (hJ.mild n) (hb n) hM hu hD
  linarith

end Unique

end Kinetic
end
