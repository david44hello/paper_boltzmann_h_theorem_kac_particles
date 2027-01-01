module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacLower
public import Kinetic.KacRough
public import Kinetic.KacFlow2
public import Kinetic.WeakLower

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Kinetic.Weak
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
namespace Plane

/-! ### Slopes between two bounds -/

def keep (m : ℕ) (x : ℝ) : ℝ := max (1/((m:ℝ)+1)) (min ((m:ℝ)+1) x)

theorem low_le (m : ℕ) : 1/((m:ℝ)+1) ≤ (m:ℝ)+1 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
theorem keep_low (m : ℕ) (x : ℝ) : 1/((m:ℝ)+1) ≤ keep m x := le_max_left _ _
theorem keep_high (m : ℕ) (x : ℝ) : keep m x ≤ (m:ℝ)+1 := max_le (low_le m) (min_le_left _ _)
theorem keep_pos (m : ℕ) (x : ℝ) : 0 < keep m x := (by positivity : (0:ℝ) < 1/((m:ℝ)+1)).trans_le (keep_low m x)
theorem keep_cont (m : ℕ) : Continuous (keep m) := continuous_const.max (continuous_const.min continuous_id)
theorem keep_eq {m : ℕ} {x : ℝ} (h₁ : 1/((m:ℝ)+1) ≤ x) (h₂ : x ≤ (m:ℝ)+1) : keep m x = x := by
  rw [keep,min_eq_right h₂,max_eq_right h₁]

theorem slope_bdd {m : ℕ} {s : ℝ} (h₁ : 1/((m:ℝ)+1) ≤ s) (h₂ : s ≤ (m:ℝ)+1) :
    |slopeX s| ≤ 3*((m:ℝ)+1) ∧ |slopeY s| ≤ 3*((m:ℝ)+1) := by
  have hp : 0 < s := (by positivity : (0:ℝ) < 1/((m:ℝ)+1)).trans_le h₁
  have hm : (1:ℝ) ≤ (m:ℝ)+1 := by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hi : 1/s ≤ (m:ℝ)+1 := by
    rw [div_le_iff₀ hp]
    rw [div_le_iff₀ (by positivity)] at h₁
    linarith
  have hi' : 0 < 1/s := by positivity
  have l₁ := Real.log_le_sub_one_of_pos hp
  have l₂ := Real.one_sub_inv_le_log_of_pos hp
  rw [← one_div] at l₂
  constructor <;> rw [abs_le] <;> constructor <;> simp only [slopeX,slopeY] <;> linarith

theorem slopeX_keep (m : ℕ) : Continuous (fun x => slopeX (keep m x)) := by
  unfold slopeX
  exact (continuous_const.sub (keep_cont m)).sub ((keep_cont m).log fun x => (keep_pos m x).ne')
theorem slopeY_keep (m : ℕ) : Continuous (fun x => slopeY (keep m x)) := by
  unfold slopeY
  exact (continuous_const.sub (continuous_const.div (keep_cont m) fun x => (keep_pos m x).ne')).add
    ((keep_cont m).log fun x => (keep_pos m x).ne')

/-! ### The dual tests -/

variable {γ : ℝ} {b : ℝ → ℝ}

/-- The rate cut at the level `m+1`. -/
def low (γ : ℝ) (b : ℝ → ℝ) (m : ℕ) (z : Collision) : ℝ := rateAt (cutoff γ b (ENNReal.ofReal ((m:ℝ)+1))) z

theorem low_eq (m : ℕ) (z : Collision) : low γ b m z =
    min (‖z.1.2‖ ^ γ) ((m:ℝ)+1) * min (max 0 (b (angle z.1.2 z.2))) ((m:ℝ)+1) := by
  unfold low rateAt cutoff
  rw [if_neg ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity)]

theorem low_facts (m : ℕ) (z : Collision) : 0 ≤ low γ b m z ∧ low γ b m z ≤ ((m:ℝ)+1)*((m:ℝ)+1) := by
  rw [low_eq]
  have h₁ : 0 ≤ min (‖z.1.2‖ ^ γ) ((m:ℝ)+1) := le_min (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
  have h₂ : 0 ≤ min (max 0 (b (angle z.1.2 z.2))) ((m:ℝ)+1) := le_min (le_max_left _ _) (by positivity)
  exact ⟨mul_nonneg h₁ h₂,mul_le_mul (min_le_right _ _) (min_le_right _ _) h₂ (by positivity)⟩

theorem low_meas (hb : Measurable b) (m : ℕ) : Measurable (low γ b m) :=
  (cutoff_meas hb _).comp (by fun_prop : Measurable fun z : Collision => (z.1.2,z.2))

theorem low_reverse (hb : Measurable b) (m : ℕ) (z : Collision) : low γ b m (reverseCollision z) = low γ b m z :=
  (mild_cutoff hb ENNReal.ofReal_lt_top).reverse z

theorem low_le_cut {m : ℕ} {r : ℝ≥0∞} (h : ENNReal.ofReal ((m:ℝ)+1) ≤ r) (z : Collision) :
    low γ b m z ≤ rateAt (cutoff γ b r) z := by
  rw [low_eq]
  have h₀ : 0 ≤ min (max 0 (b (angle z.1.2 z.2))) ((m:ℝ)+1) := le_min (le_max_left _ _) (by positivity)
  unfold rateAt cutoff
  split_ifs with hr
  · exact mul_le_mul (min_le_left _ _) (min_le_left _ _) h₀ (Real.rpow_nonneg (norm_nonneg _) _)
  · have h₁ : (m:ℝ)+1 ≤ r.toReal := by
      rw [← ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ (m:ℝ)+1)]
      exact ENNReal.toReal_mono hr h
    exact mul_le_mul (min_le_min_left _ h₁) (min_le_min_left _ h₁) h₀
      (le_min (Real.rpow_nonneg (norm_nonneg _) _) ((by positivity : (0:ℝ) ≤ (m:ℝ)+1).trans h₁))

theorem low_eventually (z : Collision) : ∀ᶠ m : ℕ in atTop, low γ b m z = rateAt (power γ b) z ∧ rateAt (power γ b) z ≤ m := by
  obtain ⟨N₁,h₁⟩ := exists_nat_ge (‖z.1.2‖ ^ γ)
  obtain ⟨N₂,h₂⟩ := exists_nat_ge (max 0 (b (angle z.1.2 z.2)))
  obtain ⟨N₃,h₃⟩ := exists_nat_ge (rateAt (power γ b) z)
  filter_upwards [eventually_ge_atTop N₁,eventually_ge_atTop N₂,eventually_ge_atTop N₃] with m a₁ a₂ a₃
  have b₁ : (N₁:ℝ) ≤ m := by exact_mod_cast a₁
  have b₂ : (N₂:ℝ) ≤ m := by exact_mod_cast a₂
  have b₃ : (N₃:ℝ) ≤ m := by exact_mod_cast a₃
  refine ⟨?_,h₃.trans b₃⟩
  rw [low_eq,min_eq_left (by linarith),min_eq_left (by linarith)]
  rfl

theorem diss_mono {a b x y : ℝ} (ha : 0 ≤ a) (h : a ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) : diss a x y ≤ diss b x y := by
  unfold diss
  by_cases h₁ : a = 0 ∨ x = y
  · rw [if_pos h₁]; exact bot_le
  · push Not at h₁
    have hb : ¬ (b = 0 ∨ x = y) := by
      push Not
      exact ⟨((ha.lt_of_ne h₁.1.symm).trans_le h).ne',h₁.2⟩
    rw [if_neg (by push Not; exact h₁),if_neg hb]
    split_ifs with h₂
    · exact le_rfl
    · push Not at h₂
      refine ENNReal.ofReal_le_ofReal ?_
      have hx' := hx.lt_of_ne h₂.1.symm
      have hy' := hy.lt_of_ne h₂.2.symm
      have hn : 0 ≤ (x-y) * Real.log (x/y) := by
        rcases le_total x y with h₃ | h₃
        · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (Real.log_nonpos (by positivity) ((div_le_one hy').mpr h₃))
        · exact mul_nonneg (by linarith) (Real.log_nonneg ((one_le_div hy').mpr h₃))
      calc a*(x-y)*Real.log (x/y) = a*((x-y)*Real.log (x/y)) := by ring
        _ ≤ b*((x-y)*Real.log (x/y)) := mul_le_mul_of_nonneg_right h hn
        _ = _ := by ring

def tX (γ : ℝ) (b : ℝ → ℝ) (m : ℕ) (s : Collision → ℝ) (z : Collision) : ℝ := low γ b m z * slopeX (keep m (s z))
def tY (γ : ℝ) (b : ℝ → ℝ) (m : ℕ) (s : Collision → ℝ) (z : Collision) : ℝ := low γ b m z * slopeY (keep m (s z))

theorem t_meas (hb : Measurable b) (m : ℕ) {s : Collision → ℝ} (hs : Measurable s) : Measurable (tX γ b m s) ∧ Measurable (tY γ b m s) :=
  ⟨(low_meas hb m).mul ((slopeX_keep m).measurable.comp hs),(low_meas hb m).mul ((slopeY_keep m).measurable.comp hs)⟩

def top (m : ℕ) : ℝ := ((m:ℝ)+1)*((m:ℝ)+1)*(3*((m:ℝ)+1))

theorem t_bdd (m : ℕ) (s : Collision → ℝ) (z : Collision) : |tX γ b m s z| ≤ top m ∧ |tY γ b m s z| ≤ top m := by
  obtain ⟨h₁,h₂⟩ := slope_bdd (keep_low m (s z)) (keep_high m (s z))
  obtain ⟨h₃,h₄⟩ := low_facts (γ := γ) (b := b) m z
  have ht : (0:ℝ) ≤ ((m:ℝ)+1)*((m:ℝ)+1) := by positivity
  refine ⟨?_,?_⟩
  · rw [tX,abs_mul,abs_of_nonneg h₃]; exact mul_le_mul h₄ h₁ (abs_nonneg _) ht
  · rw [tY,abs_mul,abs_of_nonneg h₃]; exact mul_le_mul h₄ h₂ (abs_nonneg _) ht

/-- The tested production of a density. -/
def tested (γ : ℝ) (b : ℝ → ℝ) (m : ℕ) (s : Collision → ℝ) (f : Density) : ℝ :=
  ∫ z, (tX γ b m s z * incoming f z + tY γ b m s z * outgoing f z) ∂collisionLaw

/-- What is used about a density here. -/
structure Dense (f : Density) : Prop where
  meas : Measurable f
  nn : ∀ v, 0 ≤ f v
  int : Integrable f

variable {f : Density}

theorem Dense.bin (h : Dense f) : Integrable (binaryDensity f) := binary_integrable h.int
theorem Dense.inn (h : Dense f) (z : Collision) : 0 ≤ incoming f z := mul_nonneg (h.nn _) (h.nn _)
theorem Dense.out (h : Dense f) (z : Collision) : 0 ≤ outgoing f z := mul_nonneg (h.nn _) (h.nn _)
theorem Dense.inInt (h : Dense f) : Integrable (incoming f) collisionLaw := by
  have := sphere_prob
  exact h.bin.comp_fst sphereLaw
theorem Dense.outInt (h : Dense f) : Integrable (outgoing f) collisionLaw :=
  reverse_preserving.integrable_comp_of_integrable h.inInt

theorem tested_int (hb : Measurable b) (h : Dense f) (m : ℕ) {s : Collision → ℝ} (hs : Measurable s) :
    Integrable (fun z => tX γ b m s z * incoming f z) collisionLaw ∧ Integrable (fun z => tY γ b m s z * outgoing f z) collisionLaw :=
  ⟨h.inInt.bdd_mul (c := top m) (t_meas hb m hs).1.aestronglyMeasurable (ae_of_all _ fun z => (t_bdd m s z).1),
    h.outInt.bdd_mul (c := top m) (t_meas hb m hs).2.aestronglyMeasurable (ae_of_all _ fun z => (t_bdd m s z).2)⟩

/-- The tested production is a mean over the pairs. -/
theorem tested_pair (hb : Measurable b) {μ : Cloud} (hac : (μ : Measure Vel) ≪ volume) (h : Dense (dens μ)) (m : ℕ)
    {s : Collision → ℝ} (hs : Measurable s) :
    tested γ b m s (dens μ) = pairMean (sphereMean (tX γ b m s) (tY γ b m s)) μ := by
  have := sphere_prob
  have := collision_sigma_finite
  obtain ⟨hX,hY⟩ := t_meas (γ := γ) hb m hs
  obtain ⟨i₁,i₂⟩ := tested_int (γ := γ) hb h m hs
  rw [tested,integral_add i₁ i₂,pairMean_dens hac (sphereMean_meas hX hY)]
  have hY' : Measurable (fun z => tY γ b m s (reverseCollision z)) := hY.comp reverseCollision_measurable
  have i₃ : Integrable (fun z => tY γ b m s (reverseCollision z) * incoming (dens μ) z) collisionLaw :=
    h.inInt.bdd_mul (c := top m) hY'.aestronglyMeasurable (ae_of_all _ fun z => (t_bdd m s _).2)
  have hrev : (∫ z, tY γ b m s z * outgoing (dens μ) z ∂collisionLaw) =
      ∫ z, tY γ b m s (reverseCollision z) * incoming (dens μ) z ∂collisionLaw := by
    have hR := reverse_preserving
    have hm : AEStronglyMeasurable (fun z => tY γ b m s z * outgoing (dens μ) z) (Measure.map reverseCollision collisionLaw) := by
      rw [hR.map_eq]; exact i₂.aestronglyMeasurable
    have h₁ := integral_map hR.measurable.aemeasurable hm
    rw [hR.map_eq] at h₁
    rw [h₁]
    refine integral_congr_ae ?_
    have hz : ∀ᵐ z ∂collisionLaw, z.1.2 ≠ 0 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae (p := fun k : Vel => k ≠ 0) (Measure.ae_ne volume (0 : Vel)))
    filter_upwards [hz] with z hz
    rw [outgoing_eq,reverse_twice hz]
  rw [hrev,← integral_add i₁ i₃]
  refine (integral_prod _ (i₁.add i₃)).trans (integral_congr_ae (ae_of_all _ fun p => ?_))
  have e (σ : Direction) : ((fun z => tX γ b m s z * incoming (dens μ) z) + fun z => tY γ b m s (reverseCollision z) * incoming (dens μ) z) (p,σ) =
      (tX γ b m s (p,σ) + tY γ b m s (reverseCollision (p,σ))) * binaryDensity (dens μ) p := by
    change tX γ b m s (p,σ) * binaryDensity (dens μ) p + tY γ b m s (reverseCollision (p,σ)) * binaryDensity (dens μ) p = _
    ring
  simp_rw [e]
  exact integral_mul_const _ _

/-- The tested production is continuous along slopes that converge almost everywhere. -/
theorem tested_limit (hb : Measurable b) (h : Dense f) (m : ℕ) {s : ℕ → Collision → ℝ} (hs : ∀ j, Measurable (s j))
    {t : Collision → ℝ} (hl : ∀ᵐ z ∂collisionLaw, (incoming f z ≠ 0 ∨ outgoing f z ≠ 0) → Tendsto (fun j => s j z) atTop (𝓝 (t z))) :
    Tendsto (fun j => tested γ b m (s j) f) atTop (𝓝 (tested γ b m t f)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => top m * incoming f z + top m * outgoing f z)
    (fun j => ((tested_int hb h m (hs j)).1.add (tested_int hb h m (hs j)).2).aestronglyMeasurable)
    ((h.inInt.const_mul _).add (h.outInt.const_mul _)) (fun j => ae_of_all _ fun z => ?_) ?_
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul,Real.norm_of_nonneg (h.inn z)]; exact mul_le_mul_of_nonneg_right (t_bdd m _ z).1 (h.inn z)
    · rw [norm_mul,Real.norm_of_nonneg (h.out z)]; exact mul_le_mul_of_nonneg_right (t_bdd m _ z).2 (h.out z)
  · filter_upwards [hl] with z hz
    by_cases h0 : incoming f z ≠ 0 ∨ outgoing f z ≠ 0
    · have h₁ := hz h0
      exact ((((slopeX_keep m).tendsto _).comp h₁).const_mul _ |>.mul_const _).add
        ((((slopeY_keep m).tendsto _).comp h₁).const_mul _ |>.mul_const _)
    · push Not at h0
      simp only [h0.1,h0.2,mul_zero]
      exact tendsto_const_nhds

/-- A dense sequence of continuous slopes. -/
theorem slopes_exist : ∃ U : ℕ → Collision → ℝ, (∀ j, Continuous (U j)) ∧ ∀ w : Collision → ℝ, Continuous w →
    ∃ q : ℕ → ℕ, ∀ z, Tendsto (fun k => U (q k) z) atTop (𝓝 (w z)) := by
  haveI : Nonempty C(Collision, ℝ) := ⟨0⟩
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq C(Collision, ℝ)
  refine ⟨fun j => u j,fun j => (u j).continuous,fun w hw => ?_⟩
  obtain ⟨x,hx,hl⟩ := mem_closure_iff_seq_limit.mp (hu ⟨w,hw⟩)
  choose q hq using hx
  refine ⟨q,fun z => ?_⟩
  have := ((continuous_eval_const (F := C(Collision, ℝ)) z).tendsto _).comp hl
  refine this.congr fun k => ?_
  change (x k) z = (u (q k)) z
  rw [← hq k]

def slopes : ℕ → Collision → ℝ := Classical.choose slopes_exist
theorem slopes_cont (j : ℕ) : Continuous (slopes j) := (Classical.choose_spec slopes_exist).1 j

/-- A bound for the dense slopes is a bound for all slopes. -/
theorem tested_all (hb : Measurable b) (h : Dense f) (m : ℕ) {T : ℝ} (hT : ∀ j, tested γ b m (slopes j) f ≤ T)
    {t : Collision → ℝ} (ht : Measurable t) (ht1 : ∀ z, 1/((m:ℝ)+1) ≤ t z) (ht2 : ∀ z, t z ≤ (m:ℝ)+1) : tested γ b m t f ≤ T := by
  have := collision_sigma_finite
  have hcont {w : Collision → ℝ} (hw : Continuous w) : tested γ b m w f ≤ T := by
    obtain ⟨q,hq⟩ := (Classical.choose_spec slopes_exist).2 w hw
    exact le_of_tendsto' (tested_limit hb h m (fun k => (slopes_cont (q k)).measurable) (ae_of_all _ fun z _ => hq z)) fun k => hT _
  let ρ (z : Collision) : ℝ≥0∞ := ENNReal.ofReal (incoming f z + outgoing f z)
  have hρm : Measurable ρ := ((incoming_meas h.meas).add (outgoing_meas h.meas)).ennreal_ofReal
  let ν := collisionLaw.withDensity ρ
  haveI : IsFiniteMeasure ν := by
    refine isFiniteMeasure_withDensity_ofReal (h.inInt.add h.outInt).2
  have hti : Integrable t ν := Integrable.of_bound ht.aestronglyMeasurable ((m:ℝ)+1) (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg ((by positivity : (0:ℝ) ≤ 1/((m:ℝ)+1)).trans (ht1 z))]; exact ht2 z)
  have hex (j : ℕ) := hti.exists_boundedContinuous_integral_sub_le (show (0:ℝ) < 1/((j:ℝ)+1) by positivity)
  choose w hw hwi using hex
  have hlim : Tendsto (fun j => eLpNorm (fun z => (w j) z - t z) 1 ν) atTop (𝓝 0) := by
    have h₁ (j) : eLpNorm (fun z => (w j) z - t z) 1 ν ≤ ENNReal.ofReal (1/((j:ℝ)+1)) := by
      have h₂ : Integrable (fun z => (w j) z - t z) ν := (hwi j).sub hti
      rw [eLpNorm_one_eq_lintegral_eNorm h₂.aestronglyMeasurable,← ofReal_integral_norm_eq_lintegral_eNorm h₂]
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun z => ?_))) (hw j))
      exact norm_sub_rev _ _
    have h₂ : Tendsto (fun j : ℕ => ENNReal.ofReal (1/((j:ℝ)+1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]; exact (ENNReal.continuous_ofReal.tendsto _).comp tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ => bot_le) h₁
  obtain ⟨p,_,hp⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (f := fun j z => w j z) (g := t) one_ne_zero
    hlim).exists_seq_tendsto_ae
  have hp' : ∀ᵐ z ∂collisionLaw, (incoming f z ≠ 0 ∨ outgoing f z ≠ 0) → Tendsto (fun j => w (p j) z) atTop (𝓝 (t z)) := by
    have := (ae_withDensity_iff hρm).mp hp
    filter_upwards [this] with z hz h0
    refine hz ?_
    have : 0 < incoming f z + outgoing f z := by
      rcases h0 with h0 | h0
      · exact add_pos_of_pos_of_nonneg ((h.inn z).lt_of_ne h0.symm) (h.out z)
      · exact add_pos_of_nonneg_of_pos (h.inn z) ((h.out z).lt_of_ne h0.symm)
    exact (ENNReal.ofReal_pos.mpr this).ne'
  exact le_of_tendsto' (tested_limit hb h m (fun j => (w (p j)).continuous.measurable) hp') fun j => hcont (w (p j)).continuous

/-- The production is at most the supremum over the countable family of tests. -/
theorem production_family (hb : Measurable b) (h : Dense f) {S : ℝ≥0∞}
    (hS : ∀ m j, ENNReal.ofReal (tested γ b m (slopes j) f) ≤ S) :
    (∫⁻ z, diss (rateAt (power γ b) z) (incoming f z) (outgoing f z) ∂collisionLaw) ≤ S := by
  by_cases htop : S = ⊤
  · rw [htop]; exact le_top
  have hT (m j) : tested γ b m (slopes j) f ≤ S.toReal := by
    have := hS m j
    rw [← ENNReal.ofReal_toReal htop] at this
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp this
  have hx := incoming_meas h.meas
  have hy := outgoing_meas h.meas
  let pl (m : ℕ) (z : Collision) := slopeX (bestSlope m (incoming f z) (outgoing f z)) * incoming f z +
    slopeY (bestSlope m (incoming f z) (outgoing f z)) * outgoing f z
  have hbs (m) : Measurable (fun z => bestSlope m (incoming f z) (outgoing f z)) := (bestSlope_meas m).comp (hx.prodMk hy)
  have hpl (m) : Measurable (pl m) := ((slopeX_meas.comp (hbs m)).mul hx).add ((slopeY_meas.comp (hbs m)).mul hy)
  let t (m : ℕ) (z : Collision) : ℝ := if 0 ≤ pl m z then bestSlope m (incoming f z) (outgoing f z) else 1
  have htm (m) : Measurable (t m) := Measurable.ite (measurableSet_le measurable_const (hpl m)) (hbs m) measurable_const
  have hm1 (m : ℕ) : (1:ℝ) ≤ (m:ℝ)+1 := by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have ht1 (m : ℕ) (z) : 1/((m:ℝ)+1) ≤ t m z := by
    simp only [t]; split_ifs
    · exact (bestSlope_bounds m _ _).1
    · exact (div_le_one (by positivity)).mpr (hm1 m)
  have ht2 (m : ℕ) (z) : t m z ≤ (m:ℝ)+1 := by
    simp only [t]; split_ifs
    · exact (bestSlope_bounds m _ _).2
    · exact hm1 m
  have hval (m z) : tX γ b m (t m) z * incoming f z + tY γ b m (t m) z * outgoing f z = low γ b m z * max (pl m z) 0 := by
    rw [tX,tY,keep_eq (ht1 m z) (ht2 m z)]
    simp only [t]
    split_ifs with h0
    · rw [max_eq_left h0]; simp only [pl]; ring
    · rw [max_eq_right (not_le.mp h0).le]
      have h₁ : slopeX 1 = 0 := by simp [slopeX]
      have h₂ : slopeY 1 = 0 := by simp [slopeY]
      rw [h₁,h₂]; ring
  have hone (m) : (∫⁻ z, ENNReal.ofReal (low γ b m z * max (pl m z) 0) ∂collisionLaw) ≤ S := by
    have hi : Integrable (fun z => low γ b m z * max (pl m z) 0) collisionLaw :=
      ((tested_int hb h m (htm m)).1.add (tested_int hb h m (htm m)).2).congr (ae_of_all _ fun z => hval m z)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => mul_nonneg (low_facts m z).1 (le_max_right _ _)),
      ← ENNReal.ofReal_toReal htop]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (tested_all hb h m (hT m) (htm m) (ht1 m) (ht2 m)))
    exact integral_congr_ae (ae_of_all _ fun z => (hval m z).symm)
  have hrec (z) : diss (rateAt (power γ b) z) (incoming f z) (outgoing f z) ≤
      liminf (fun m : ℕ => ENNReal.ofReal (low γ b m z * max (pl m z) 0)) atTop := by
    refine (planes_recover (rate_nonneg _ _ _) (h.inn z) (h.out z)).trans (liminf_le_liminf ?_)
    filter_upwards [low_eventually (γ := γ) (b := b) z] with m hm
    rw [if_pos hm.2,hm.1]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left _ _) (rate_nonneg _ _ _))
  have hmm (m) : Measurable (fun z => ENNReal.ofReal (low γ b m z * max (pl m z) 0)) :=
    ((low_meas hb m).mul ((hpl m).max measurable_const)).ennreal_ofReal
  calc _ ≤ ∫⁻ z, liminf (fun m : ℕ => ENNReal.ofReal (low γ b m z * max (pl m z) 0)) atTop ∂collisionLaw := lintegral_mono hrec
    _ ≤ liminf (fun m : ℕ => ∫⁻ z, ENNReal.ofReal (low γ b m z * max (pl m z) 0) ∂collisionLaw) atTop := lintegral_liminf_le hmm
    _ ≤ liminf (fun _ : ℕ => S) atTop := liminf_le_liminf (Eventually.of_forall hone)
    _ = S := liminf_const _

/-! ### The family -/

def famX (γ : ℝ) (b : ℝ → ℝ) : ℕ → Collision → ℝ
  | 0 => fun _ => 0
  | (i+1) => tX γ b i.unpair.1 (slopes i.unpair.2)
def famY (γ : ℝ) (b : ℝ → ℝ) : ℕ → Collision → ℝ
  | 0 => fun _ => 0
  | (i+1) => tY γ b i.unpair.1 (slopes i.unpair.2)

theorem fam_meas (hb : Measurable b) (i : ℕ) : Measurable (famX γ b i) ∧ Measurable (famY γ b i) := by
  cases i with
  | zero => exact ⟨measurable_const,measurable_const⟩
  | succ i => exact t_meas hb _ (slopes_cont _).measurable

theorem fam_bdd (i : ℕ) : ∃ d, 0 ≤ d ∧ ∀ z, |famX γ b i z| ≤ d ∧ |famY γ b i z| ≤ d := by
  cases i with
  | zero => exact ⟨0,le_rfl,fun z => by simp [famX,famY]⟩
  | succ i => exact ⟨top i.unpair.1,by unfold top; positivity,fun z => t_bdd _ _ z⟩

theorem fam_below {r : ℕ → ℝ≥0∞} (hr : Tendsto r atTop (𝓝 ⊤)) (i : ℕ) : ∀ᶠ k in atTop, ∀ z x y, 0 ≤ x → 0 ≤ y →
    ENNReal.ofReal (famX γ b i z * x + famY γ b i z * y) ≤ diss (rateAt (cutoff γ b (r k)) z) x y := by
  cases i with
  | zero => exact Eventually.of_forall fun k z x y _ _ => by simp [famX,famY]
  | succ i =>
    filter_upwards [hr.eventually (Ioi_mem_nhds (ENNReal.ofReal_lt_top (r := ((i.unpair.1:ℝ)+1))))] with k hk z x y hx hy
    refine le_trans (le_of_eq ?_) ((plane_le (keep_pos i.unpair.1 (slopes i.unpair.2 z)) hx hy (low_facts (γ := γ) (b := b) i.unpair.1 z).1).trans
      (diss_mono (low_facts _ z).1 (low_le_cut (le_of_lt hk) z) hx hy))
    congr 1
    simp only [famX,famY,tX,tY]
    ring

end Plane

open Plane

theorem dens_dense {μ : Cloud} (hac : (μ : Measure Vel) ≪ volume) : Dense (dens μ) := by
  refine ⟨dens_one μ,dens_nn μ,⟨(dens_one μ).aestronglyMeasurable,?_⟩⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (dens_nn μ))]
  have := dens_lintegral hac (F := fun _ => 1) measurable_const
  simp only [one_mul,lintegral_const,measure_univ] at this
  rw [← this]; exact ENNReal.one_lt_top

/-- Proposition 10.1(a): almost every limit cloud has a density with finite relative entropy. -/
theorem limit_density {u : Vel} {θ : ℝ} (hθ : 0 < θ) {C : ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {Q : ∀ k, Law (n k + 2)} (hs : ∀ k, SymmetricProb (Q k))
    (hr : ∀ k, relativeN (Q k) (maxwellian 1 u θ) ≤ ENNReal.ofReal C)
    {R : ProbabilityMeasure Cloud} (h : Tendsto (fun k => cloudLaw (Q k)) atTop (𝓝 R)) :
    ∀ᵐ μ : Cloud ∂(R : Measure Cloud), rough (maxwellian 1 u θ) μ < ⊤ ∧ (μ : Measure Vel) ≪ volume ∧
      (∫⁻ v, relativePoint (dens μ v) (maxwellian 1 u θ v)) ≤ rough (maxwellian 1 u θ) μ := by
  obtain ⟨hg,h1,hp⟩ := maxwell_state u hθ
  have hfin : (∫⁻ μ, rough (maxwellian 1 u θ) μ ∂(R : Measure Cloud)) < ⊤ :=
    ((entropy_lower_dual hθ hn hs h).trans (liminf_le_of_frequently_le' (Eventually.of_forall hr).frequently)).trans_lt ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (rough_meas _) hfin.ne] with μ hμ
  exact ⟨hμ,rough_ac hg h1 hp hμ,rough_density hg h1 hp hμ⟩

/-- Proposition 10.1(b) for the Boltzmann equation. -/
theorem production_lower {γ : ℝ} {b : ℝ → ℝ} (hb : Measurable b) {u : Vel} {θ : ℝ} (hθ : 0 < θ) {C : ℝ} {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) {r : ℕ → ℝ≥0∞} (hr' : Tendsto r atTop (𝓝 ⊤))
    {Q : ∀ k, Law (n k + 2)} (hs : ∀ k, SymmetricProb (Q k))
    (hr : ∀ k, relativeN (Q k) (maxwellian 1 u θ) ≤ ENNReal.ofReal C)
    {R : ProbabilityMeasure Cloud} (h : Tendsto (fun k => cloudLaw (Q k)) atTop (𝓝 R)) :
    (∫⁻ μ, productionB (power γ b) (dens μ) ∂(R : Measure Cloud)) ≤
      liminf (fun k => productionN (cutoff γ b (r k)) (Q k)) atTop := by
  let G (i : ℕ) : Pair → ℝ := sphereMean (famX γ b i) (famY γ b i)
  have hG (i) : Measurable (G i) := sphereMean_meas (fam_meas hb i).1 (fam_meas hb i).2
  choose d hd0 hd using fun i => fam_bdd (γ := γ) (b := b) i
  have hGb (i p) : |G i p| ≤ 2 * d i := by
    have := sphere_prob
    have hle : ∀ σ, ‖famX γ b i (p,σ) + famY γ b i (reverseCollision (p,σ))‖ ≤ 2 * d i := fun σ => ?_
    · have := norm_integral_le_of_norm_le_const (μ := sphereLaw) (ae_of_all _ hle)
      rw [probReal_univ,mul_one] at this
      exact this
    refine (norm_add_le _ _).trans ?_
    have h₁ := (hd i (p,σ)).1
    have h₂ := (hd i (reverseCollision (p,σ))).2
    rw [Real.norm_eq_abs,Real.norm_eq_abs]; linarith
  let top (M : ℕ) (μ : Cloud) : ℝ := peak (spread (fun i : Fin (M+1) => G i) μ)
  have hmain (M : ℕ) : ENNReal.ofReal (∫ μ, top M μ ∂(R : Measure Cloud)) ≤
      liminf (fun k => 4 * productionN (cutoff γ b (r k)) (Q k)) atTop := by
    refine tests_below hθ hn hs hr h (B := fun k => cutoff γ b (r k)) (fun k => cutoff_meas hb _) (X := fun _ i => famX γ b i) (Y := fun _ i => famY γ b i)
      (fun _ i => (fam_meas hb i).1) (fun _ i => (fam_meas hb i).2) (fun _ => ⟨∑ i : Fin (M+1), d i,fun i z => ?_⟩) ?_
      (G := fun i => G i) (fun i => hG i) (c := ∑ i : Fin (M+1), 2 * d i) (fun i p => ?_) (fun ε hε => Eventually.of_forall fun k i p => by simp [G,hε.le])
    · have hle := Finset.single_le_sum (f := fun i : Fin (M+1) => d i) (fun i _ => hd0 i) (Finset.mem_univ i)
      exact ⟨((hd i z).1).trans hle,((hd i z).2).trans hle⟩
    · exact eventually_all.mpr fun i => fam_below hr' i
    · exact (hGb i p).trans (Finset.single_le_sum (f := fun i : Fin (M+1) => 2 * d i) (fun i _ => by have := hd0 i; positivity) (Finset.mem_univ i))
  have htop0 (M μ) : 0 ≤ top M μ := by
    refine le_trans (le_of_eq ?_) (le_peak _ (0 : Fin (M+1)))
    change 0 = pairMean (G 0) μ
    have : G 0 = fun _ => 0 := by funext p; simp [G,sphereMean,famX,famY]
    rw [this]; simp [pairMean]
  have htopm (M) : Measurable (top M) := peak_cont.measurable.comp (measurable_pi_iff.mpr fun i => pairMean_meas (hG i))
  have htopb (M μ) : |top M μ| ≤ ∑ i : Fin (M+1), 2 * d i := by
    obtain ⟨i,hi⟩ := peak_mem (spread (fun i : Fin (M+1) => G i) μ)
    change |peak _| ≤ _
    rw [hi]
    exact (pairMean_bdd (hGb i) μ).trans (Finset.single_le_sum (f := fun i : Fin (M+1) => 2 * d i) (fun i _ => by have := hd0 i; positivity) (Finset.mem_univ i))
  have hmono (μ) : Monotone fun M => ENNReal.ofReal (top M μ) := by
    intro M M' hM
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨i,hi⟩ := peak_mem (spread (fun i : Fin (M+1) => G i) μ)
    change peak _ ≤ _
    rw [hi]
    exact le_peak (spread (fun i : Fin (M'+1) => G i) μ) (Fin.castLE (by omega) i)
  have hlim : (∫⁻ μ, ⨆ M, ENNReal.ofReal (top M μ) ∂(R : Measure Cloud)) ≤
      liminf (fun k => 4 * productionN (cutoff γ b (r k)) (Q k)) atTop := by
    rw [lintegral_iSup (fun M => (htopm M).ennreal_ofReal) (fun M M' hM μ => hmono μ hM)]
    refine iSup_le fun M => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound (htopm M).aestronglyMeasurable _ (ae_of_all _ (htopb M))) (ae_of_all _ (htop0 M))]
    exact hmain M
  have hpt : ∀ᵐ μ : Cloud ∂(R : Measure Cloud), 4 * productionB (power γ b) (dens μ) ≤ ⨆ M, ENNReal.ofReal (top M μ) := by
    filter_upwards [limit_density hθ hn hs hr h] with μ hμ
    rw [productionB,ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    refine production_family hb (dens_dense hμ.2.1) fun m j => ?_
    refine le_iSup_of_le (Nat.pair m j + 1) (ENNReal.ofReal_le_ofReal ?_)
    rw [tested_pair hb hμ.2.1 (dens_dense hμ.2.1) m (slopes_cont j).measurable]
    refine le_trans (le_of_eq ?_) (le_peak _ (Fin.last (Nat.pair m j + 1)))
    change _ = pairMean (G (Nat.pair m j + 1)) μ
    change pairMean (sphereMean (tX γ b m (slopes j)) (tY γ b m (slopes j))) μ =
      pairMean (sphereMean (tX γ b (Nat.pair m j).unpair.1 (slopes (Nat.pair m j).unpair.2))
        (tY γ b (Nat.pair m j).unpair.1 (slopes (Nat.pair m j).unpair.2))) μ
    rw [Nat.unpair_pair]
  have h4 : 4 * (∫⁻ μ, productionB (power γ b) (dens μ) ∂(R : Measure Cloud)) ≤
      4 * liminf (fun k => productionN (cutoff γ b (r k)) (Q k)) atTop := by
    rw [← ENNReal.liminf_const_mul_of_ne_top (by norm_num),← lintegral_const_mul' _ _ (by norm_num)]
    exact (lintegral_mono_ae hpt).trans hlim
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h4

end Kinetic.Kac
end
