module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.NoCutChain
public import Kinetic.NoCutTurn

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed
open NoCut NoCut.Link Weak

/-! The collisions of a curve as an integral over rotations, with the current `w_R (F - F^R)` of the paper. -/

/-- The function `h = b / b₀` for a given comparison function and a given constant. -/
theorem factor_with {c b₀ : ℝ → ℝ} {B : ℝ} (hB : 1 ≤ B) (hm : Measurable c) (ha : AntitoneOn b₀ (Ioo 0 Real.pi))
    (hmo : angularMoment b₀ 2 < ⊤) (hc : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b₀ θ ∧ b₀ θ / B ≤ c θ ∧ c θ ≤ B * b₀ θ) :
    ∃ A : AngleFactor c, A.bound = B ∧ (∀ θ ∈ Ioo 0 Real.pi, A.base θ = b₀ θ) ∧
      ∀ θ ∈ Ioo 0 Real.pi, A.factor θ = if b₀ θ = 0 then 1 else c θ / b₀ θ := by
  classical
  have hp := zero_lt_one.trans_le hB
  let I := Ioo (0:ℝ) Real.pi
  let β := I.indicator b₀
  have hβ (θ) (hθ : θ ∈ I) : β θ = b₀ θ := Set.indicator_of_mem hθ _
  have hβm : Measurable β := by
    refine measurable_of_restrict_of_restrict_compl (s := I) measurableSet_Ioo ?_ ?_
    · have ha' : Antitone (I.domRestrict β) := by
        intro x y h
        change β y ≤ β x
        rw [hβ _ y.property,hβ _ x.property]
        exact ha x.property y.property h
      exact ha'.measurable
    · have he : Iᶜ.domRestrict β = fun _ => 0 := by
        funext x
        exact Set.indicator_of_notMem x.property _
      rw [he]
      exact measurable_const
  have hβ0 (θ) : 0 ≤ β θ := by
    by_cases hθ : θ ∈ I
    · rw [hβ _ hθ]; exact (hc _ hθ).1
    · exact le_of_eq (Set.indicator_of_notMem hθ b₀).symm
  have hgood : BaseAngular β := by
    refine ⟨hβm,hβ0,fun x hx y hy h => by rw [hβ _ hy,hβ _ hx]; exact ha hx hy h,?_⟩
    have he : angularMoment β 2 = angularMoment b₀ 2 := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro θ hθ
      simp only [hβ _ hθ]
    rw [he]; exact hmo
  let P := {θ | θ ∈ I ∧ 0 < β θ}
  have hP : MeasurableSet P := measurableSet_Ioo.inter (measurableSet_lt measurable_const hβm)
  let H (θ : ℝ) := if θ ∈ P then c θ / β θ else 1
  have hH : Measurable H := Measurable.ite hP (hm.div hβm) measurable_const
  refine ⟨⟨β,B,H,hgood,hH,hB,?_,?_,?_⟩,rfl,hβ,?_⟩
  · intro θ
    by_cases hθ : θ ∈ P
    · have h₁ := (div_le_iff₀ hp).mp (hc _ hθ.1).2.1
      simp only [H,ite_eq_left hθ]
      rw [← mul_div_assoc,le_div_iff₀ hθ.2,hβ _ hθ.1]
      linarith
    · simp [H,hθ,hB]
  · intro θ
    by_cases hθ : θ ∈ P
    · simp only [H,ite_eq_left hθ]
      rw [div_le_iff₀ hθ.2,hβ _ hθ.1]
      exact (hc _ hθ.1).2.2
    · simp [H,hθ,hB]
  · intro θ hθ
    obtain ⟨h₀,hl,hu⟩ := hc θ hθ
    have hn := (div_nonneg h₀ hp.le).trans hl
    rw [max_eq_right hn]
    rcases (hβ0 θ).eq_or_lt with hz | hz
    · have hz' : b₀ θ = 0 := by rw [← hβ _ hθ,← hz]
      rw [hz',mul_zero] at hu
      rw [← hz,zero_mul]
      exact le_antisymm hn hu
    · have hθ' : θ ∈ P := ⟨hθ,hz⟩
      simp only [H,ite_eq_left hθ']
      exact mul_div_cancel₀ _ hz.ne'
  · intro θ hθ
    change H θ = _
    by_cases hz : b₀ θ = 0
    · have hn : θ ∉ P := fun h => h.2.ne' ((hβ _ hθ).trans hz)
      simp only [H,if_neg hn,if_pos hz]
    · have hy : θ ∈ P := ⟨hθ,by rw [hβ _ hθ]; exact lt_of_le_of_ne (hc _ hθ).1 (Ne.symm hz)⟩
      simp only [H,if_pos hy,if_neg hz,hβ _ hθ]

section
variable {c : ℝ → ℝ} {μ : Measure ℝ}

/-- An angular function with such a factor is comparable. -/
theorem comparable_of_factor (A : AngleFactor c) (hc : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ c θ) : ComparableAngular c := by
  have hB := zero_lt_one.trans_le A.one_le
  refine ⟨A.base,A.bound,A.one_le,A.good.anti,A.good.moment,fun θ hθ => ?_⟩
  have h₀ := A.good.nonneg θ
  have he := A.eqn θ hθ
  rw [max_eq_right (hc θ hθ)] at he
  refine ⟨h₀,?_,?_⟩
  · rw [div_le_iff₀ hB,← he]
    nlinarith [mul_le_mul_of_nonneg_left (A.lower θ) h₀]
  · rw [← he,mul_comm]
    exact mul_le_mul_of_nonneg_right (A.upper θ) h₀

/-- The current `w_R (F - F^R)` at one rotation. -/
def turnFlux (A : AngleFactor c) (γ : ℝ) (r : Spin) (u : Density) (z : Pair) : ℝ :=
  A.weight (-γ) r z.2 * (binaryDensity u z - binaryDensity u (turn (spin r) z))

/-- The weight is `|k|^γ h` with `h` at the angle between `k` and `R k`. -/
theorem weight_eq (A : AngleFactor c) (γ : ℝ) (r : Spin) (k : Vel) :
    A.weight (-γ) r k = ‖k‖ ^ γ * A.factor (angle k (unitDir (spin r k))) := by
  change ‖k‖ ^ (- -γ) * _ = _
  rw [neg_neg]
  rfl

theorem flux_family {X : Type*} [MeasurableSpace X] {R : X → Vel ≃ₗᵢ[ℝ] Vel} {w : X → Vel → ℝ} {f : Path}
    (hr : Measurable fun p : X × Vel => R p.1 p.2) (hw : Measurable (Function.uncurry w)) (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry fun (x : ℝ × X) (z : Pair) =>
      w x.2 z.2 * (binaryDensity (f x.1) z - binaryDensity (f x.1) (turn (R x.2) z))) := by
  have e₁ : Measurable fun p : (ℝ × X) × Vel => (p.1.1,p.2) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have e₂ : Measurable fun p : (ℝ × X) × Vel => (p.1.2,p.2) := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have e₃ : Measurable fun p : (ℝ × X) × Pair => (p.1.2,p.2.2) :=
    (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have hf' : Measurable (Function.uncurry fun x : ℝ × X => f x.1) := hf.comp e₁
  have hb : Measurable fun p : (ℝ × X) × Pair => binaryDensity (f p.1.1) p.2 := binary_family hf'
  have hr' : Measurable fun p : (ℝ × X) × Vel => R p.1.2 p.2 := hr.comp e₂
  have ht : Measurable fun p : (ℝ × X) × Pair => binaryDensity (f p.1.1) (turn (R p.1.2) p.2) :=
    family_turn (R := fun x : ℝ × X => R x.2) (F := fun x => binaryDensity (f x.1)) hr' hb
  have hw' : Measurable fun p : (ℝ × X) × Pair => w p.1.2 p.2.2 := hw.comp e₃
  exact hw'.mul (hb.sub ht)

theorem turnFlux_meas (A : AngleFactor c) (γ : ℝ) {f : Path} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry fun x : ℝ × Spin => turnFlux A γ x.2 (f x.1)) :=
  flux_family spin_measurable (A.weight_meas (-γ)) hf

/-- The rotations of a curve with this current. -/
def twist (A : AngleFactor c) (hm : AngularMixture A.base μ) (γ : ℝ) (f : Path) (hf : Measurable (Function.uncurry f)) :
    TurnSystem Spin (spinLaw μ) (-γ) A.bound where
  R := spin
  ψ := spinAngle
  w := A.weight (-γ)
  U := fun x => turnFlux A γ x.2 (f x.1)
  measR := spin_measurable
  measψ := deflectionAngle_meas.comp measurable_fst
  measW := A.weight_meas (-γ)
  measU := turnFlux_meas A γ hf
  nonneg := fun _ => Real.arccos_nonneg _
  moment := hm.moment_finite
  move := spinAngle_move
  weight := A.weight_bounds (-γ)
  one_le := A.one_le

/-- The lift of the natural current is the printed one at almost all pairs and rotations. -/
theorem twist_ae (A : AngleFactor c) (hm : AngularMixture A.base μ) {γ : ℝ} {u : Density} {V : Collision → ℝ}
    (hV : ∀ z, goodAngle (impact z) → V z = rateAt (power γ c) z * (incoming u z - outgoing u z)) :
    ∀ᵐ p ∂(spinLaw μ).prod volume, V (spinCollision p) / A.density (spinCollision p) = turnFlux A γ p.1 u p.2 := by
  letI := hm.finite
  classical
  let N : Set Collision := {z | goodAngle (impact z) ∧ A.density z ≠ 0}ᶜ
  have hgm : MeasurableSet {θ : ℝ | goodAngle θ} := by
    have : {θ : ℝ | goodAngle θ} = Ioo 0 Real.pi ∩ {Real.pi/2}ᶜ := by ext θ; simp [goodAngle]
    rw [this]
    exact measurableSet_Ioo.inter (measurableSet_singleton _).compl
  have hNm : MeasurableSet N := ((hgm.preimage impact_meas).inter
    ((measurableSet_singleton (0:ℝ)).compl.preimage A.density_meas)).compl
  have hF : Measurable (N.indicator fun _ => (1:ℝ≥0∞)) := measurable_const.indicator hNm
  have h₀ : (∫⁻ p, N.indicator (fun _ => (1:ℝ≥0∞)) (spinCollision p) ∂(spinLaw μ).prod volume) = 0 := by
    have hq : Measurable fun z => ENNReal.ofReal (baseRate A.base z) * N.indicator (fun _ => (1:ℝ≥0∞)) z :=
      (show Measurable (fun z => ENNReal.ofReal (baseRate A.base z)) from A.density_meas.ennreal_ofReal).mul hF
    rw [hm.integrate hF]
    refine (lintegral_eq_zero_iff hq).mpr ?_
    filter_upwards [impact_regular] with z hz
    by_cases hd : A.density z = 0
    · have : baseRate A.base z = 0 := hd
      simp [this]
    · have : z ∉ N := fun h => h ⟨hz,hd⟩
      simp [this]
  have h₁ : ∀ᵐ p ∂(spinLaw μ).prod volume, N.indicator (fun _ => (1:ℝ≥0∞)) (spinCollision p) = 0 :=
    (lintegral_eq_zero_iff (hF.comp spinCollision_meas)).mp h₀
  filter_upwards [h₁] with p hp
  have hn : spinCollision p ∉ N := by
    intro h
    simp [h] at hp
  obtain ⟨hg,hd⟩ := not_not.mp hn
  have hpr := A.product (-γ) hg.1
  rw [neg_neg] at hpr
  rw [hV _ hg,← hpr,spin_outgoing,mul_assoc,mul_div_cancel_left₀ _ hd]
  rfl

/-- At each time the production of the current is its action. -/
theorem twist_action (A : AngleFactor c) (hm : AngularMixture A.base μ) {γ : ℝ} {f : Path} (hf : Measurable (Function.uncurry f))
    {x : ℝ × Spin} (hn : ∀ v, 0 ≤ f x.1 v) : (twist A hm γ f hf).A f x = (twist A hm γ f hf).D f x := by
  refine lintegral_congr fun z => ?_
  exact natural_action _ _ _ (binary_nonneg hn z) (binary_nonneg hn _)

end

variable {γ : ℝ} {b : ℝ → ℝ}

/-- A curve of probability measures between two times, with densities at almost all times, a bounded energy, a
finite production and an integrable moment of the order `2+γ`, that solves the tested equation. -/
structure Trace (γ : ℝ) (b : ℝ → ℝ) (Y : ℝ → Kac.Cloud) (s t : ℝ) : Prop where
  meas : Measurable Y
  heat : ∃ E : ℝ, ∀ τ ∈ Icc s t, Kac.warmth (Y τ) ≤ ENNReal.ofReal E
  dens : ∀ᵐ τ ∂volume.restrict (Ioc s t), (Y τ : Measure Vel) ≪ volume
  prod : (∫⁻ τ in Ioc s t, productionB (power γ b) (Kac.dens (Y τ))) < ⊤
  mom : (∫⁻ τ in Ioc s t, gauge (2+γ) (Y τ)) < ⊤
  eqn : ∀ φ, IsTest φ → ∀ r, s < r → r ≤ t →
    Kac.avg φ (Y r) - Kac.avg φ (Y s) = ∫ τ in Ioc s r, pairingB γ b φ (Kac.dens (Y τ))

/-- The curve in rotation coordinates, for each comparison function of the angle. -/
theorem lifted (h : Steep γ b) {c : ℝ → ℝ} (hcb : c = b ∨ c = folded b) (A : AngleFactor c) {μ : Measure ℝ} (hm : AngularMixture A.base μ)
    {Y : ℝ → Kac.Cloud} {T : ℝ} (hT0 : 0 < T) (hY : Trace γ b Y 0 T)
    (h0 : (Y 0 : Measure Vel) ≪ volume) (h1 : (Y T : Measure Vel) ≪ volume) :
    ∃ (f : Path) (hf : Measurable (Function.uncurry f)) (ρ : ℝ) (G : Set ℝ), 0 ≤ ρ ∧ ρ < 1 ∧ f 0 = Kac.dens (Y 0) ∧ f T = Kac.dens (Y T) ∧
      (∀ᵐ τ ∂volume.restrict (Ioc 0 T), f τ = Kac.dens (Y τ)) ∧ Track (twist A hm γ f hf) f T ρ ∧
      (∀ᵐ r ∂volume.restrict (Icc 0 T), r ∈ G) ∧ 0 ∈ G ∧ T ∈ G ∧
      (∀ r ∈ G, 0 < r → r ≤ T → (twist A hm γ f hf).pairTested f 0 r) ∧
      (∫⁻ τ in Ioc 0 T, ∫⁻ r, (twist A hm γ f hf).D f (τ,r) ∂spinLaw μ) ≤ 4 * ∫⁻ τ in Ioc 0 T, productionB (power γ b) (Kac.dens (Y τ)) := by
  classical
  letI := hm.finite
  obtain ⟨hYm,⟨E,hE⟩,hac,hD,hg,hw⟩ := hY
  have hb := h.ang
  have hcn : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ c θ := by
    rcases hcb with e|e <;> rw [e]
    · exact hb.2.1
    · exact fun θ hθ => folded_nonneg hb hθ
  have hcm : Measurable c := by
    rcases hcb with e|e <;> rw [e]
    · exact hb.1
    · exact folded_meas hb.1
  have hc : Angular c := ⟨hcm,hcn,Or.inl (comparable_of_factor A hcn)⟩
  obtain ⟨N,hNs,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hac)
  let G : Set ℝ := (Icc 0 T ∩ Nᶜ) ∪ ({0} ∪ {T})
  have hGm : MeasurableSet G := (measurableSet_Icc.inter hNm.compl).union ((measurableSet_singleton 0).union (measurableSet_singleton T))
  have hG0 : (0:ℝ) ∈ G := Or.inr (Or.inl rfl)
  have hGT : T ∈ G := Or.inr (Or.inr rfl)
  have hGI (t) (ht : t ∈ G) : t ∈ Icc 0 T := by
    rcases ht with h|h|h
    · exact h.1
    · rw [show t = 0 from h]; exact ⟨le_rfl,hT0.le⟩
    · rw [show t = T from h]; exact ⟨hT0.le,le_rfl⟩
  have hGac (t) (ht : t ∈ G) : (Y t : Measure Vel) ≪ volume := by
    rcases ht with h|h|h
    · by_contra hn
      exact h.2 (hNs hn)
    · rw [show t = 0 from h]; exact h0
    · rw [show t = T from h]; exact h1
  have hGae : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ G := by
    have : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∉ N := measure_eq_zero_iff_ae_notMem.mp hN0
    filter_upwards [this,ae_restrict_mem measurableSet_Ioc] with t h₁ h₂
    exact Or.inl ⟨⟨h₂.1.le,h₂.2⟩,h₁⟩
  have hGIc : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ G := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]; exact hGae
  have hwt (t) (ht : t ∈ Icc 0 T) : Kac.warmth (Y t) < ⊤ := (hE t ht).trans_lt ENNReal.ofReal_lt_top
  let f : Path := fun t => if t ∈ G then Kac.dens (Y t) else Kac.dens (Y 0)
  have hfG (t) (ht : t ∈ G) : f t = Kac.dens (Y t) := if_pos ht
  have hdm : Measurable (Function.uncurry fun t => Kac.dens (Y t)) :=
    Kac.dens_meas.comp ((hYm.comp measurable_fst).prodMk measurable_snd)
  have hfm : Measurable (Function.uncurry f) := by
    have : Function.uncurry f = fun p : ℝ × Vel => if p.1 ∈ G then Kac.dens (Y p.1) p.2 else Kac.dens (Y 0) p.2 := by
      funext p
      simp only [Function.uncurry,f]
      split_ifs <;> rfl
    rw [this]
    exact Measurable.ite (hGm.preimage measurable_fst) hdm ((Kac.dens_one _).comp measurable_snd)
  have hstate (t) (ht : t ∈ G) := Kac.dens_state (hGac t ht) (hwt t (hGI t ht))
  let E' := max E 0
  have hen (t) (ht : t ∈ Icc 0 T) : (Kac.warmth (Y t)).toReal ≤ E' := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hE t ht)
    rwa [ENNReal.toReal_ofReal'] at this
  have hfs (t) (ht : t ∈ Icc 0 T) : Admissible (f t) ∧ mass (f t) + energy (f t) ≤ 1 + E' := by
    by_cases hh : t ∈ G
    · obtain ⟨a₁,a₂,a₃⟩ := hstate t hh
      rw [hfG t hh]
      exact ⟨a₁,by rw [a₂,a₃]; linarith [hen t ht]⟩
    · obtain ⟨a₁,a₂,a₃⟩ := hstate 0 hG0
      rw [show f t = Kac.dens (Y 0) from if_neg hh]
      exact ⟨a₁,by rw [a₂,a₃]; linarith [hen 0 ⟨le_rfl,hT0.le⟩]⟩
  have hbd : EnergyBound f T := ⟨hT0,hfm,fun t ht => (hfs t ht).1,1+E',fun t ht => (hfs t ht).2⟩
  have hDe : (∫⁻ τ in Ioc 0 T, productionB (power γ b) (f τ)) = ∫⁻ τ in Ioc 0 T, productionB (power γ b) (Kac.dens (Y τ)) :=
    lintegral_congr_ae (hGae.mono fun t ht => by simp only [hfG t ht])
  have hDf : (∫⁻ τ in Ioc 0 T, productionB (power γ b) (f τ)) < ⊤ := by rw [hDe]; exact hD
  have hPm : Measurable fun τ => productionB (power γ b) (f τ) := productionB_meas hb.1 hfm
  have hDae : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), productionB (power γ b) (f τ) < ⊤ := ae_lt_top hPm hDf.ne
  have hgm : Measurable fun τ => gauge (2+γ) (Y τ) := (gauge_meas _).comp hYm
  have hgae : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), gauge (2+γ) (Y τ) < ⊤ := ae_lt_top hgm hg.ne
  have hwide : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), (Integrable fun v => ‖v‖ ^ (2+γ) * f τ v) ∧ mo γ (f τ) = (gauge (2+γ) (Y τ)).toReal := by
    filter_upwards [hGae,hgae] with τ h₁ h₂
    simp only [mo,hfG τ h₁]
    exact gauge_dens (hGac τ h₁) h₂
  let U := naturalFlux (power γ b) f
  have hUm : Measurable (Function.uncurry U) := natural_measurable hb.1 hfm
  have hγ : power (- -γ) b = power γ b := by rw [neg_neg]
  have hact (t : ℝ) (ht : t ∈ Ioc 0 T) : actionB (power γ b) (f t) (U t) = productionB (power γ b) (f t) :=
    action_naturalFlux _ f t (hfs t ⟨ht.1.le,ht.2⟩).1.2.1
  have hR : Rough (-γ) b f U T := by
    refine ⟨hbd,hUm,lt_of_eq_of_lt ?_ (sqrt_budget (d := fun τ => productionB (power γ b) (f τ)) hDf).1⟩
    rw [hγ]
    unfold total
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [hact t ht]
  -- the current for the chosen angular function
  have hprep : ∃ V : Flux, Measurable (Function.uncurry V) ∧ (∀ᵐ τ ∂volume.restrict (Ioc 0 T), preparedAt (-γ) b c f U V τ) ∧
      ∀ τ z, goodAngle (impact z) → V τ z = rateAt (power γ c) z * (incoming (f τ) z - outgoing (f τ) z) := by
    rcases hcb with e|e
    · subst e
      exact ⟨U,hUm,ae_of_all _ fun τ => ⟨le_rfl,le_rfl,fun _ _ hi => ⟨hi,rfl⟩⟩,fun τ z _ => rfl⟩
    · subst e
      refine ⟨mergeFlux U,merge_measurable hUm,?_,fun τ z hz => ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        have hf := (hfs τ ⟨hτ.1.le,hτ.2⟩).1
        have hc' := slice_measurable (measurable_cost (γ := - -γ) hb hfm hUm) τ
        have hh := slice_measurable (measurable_heat (γ := - -γ) hb hfm) τ
        refine ⟨?_,?_,?_⟩
        · exact (lintegral_mono_ae (impact_regular.mono fun _ hz => folded_cost hb (- -γ) U hf hz)).trans_eq (lintegral_merge hc')
        · exact ((lintegral_congr_ae (impact_regular.mono fun _ hz => folded_heat hb (- -γ) f τ hz)).trans (lintegral_merge hh)).le
        · intro J he hi
          rw [merge_pairing U τ he]
          exact integral_merge hi
      · have hi : incoming (f τ) (reverseOut z) = incoming (f τ) z := rfl
        rw [folded_rate hb γ hz]
        simp only [mergeFlux,merge,U,naturalFlux,outgoing_reverse,hi]
        split
        · ring
        · ring
  obtain ⟨V,hv,hpr,hVe⟩ := hprep
  let P := A.system hm (-γ) hv
  have hcmp : P.compares f U b T := A.compares hm hv hbd hpr
  have htr : ∀ᵐ τ ∂volume.restrict (Ioc 0 T), P.preservesAt U τ := by
    filter_upwards [hpr,hR.active hb] with τ hτ hi
    exact A.transfer hm hv hc hfm hτ hi
  obtain ⟨κ,hκ0,hκ2,hκ⟩ := h.weak
  have hκc : angularMoment c κ < ⊤ := by
    rcases hcb with h|h
    · rw [h]; exact hκ
    · rw [h]; exact folded_moment hb hκ0 hκ
  have hρ : 0 ≤ κ/2 := by linarith
  have hρ' : κ/2 < 1 := by linarith
  have hheat (τ : ℝ) : (∫⁻ z, heat (power γ b) f τ z ∂collisionLaw) = 4 * productionB (power γ b) (f τ) := by
    unfold productionB
    rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    rfl
  let S := twist A hm γ f hfm
  have hSD : (∫⁻ τ in Ioc 0 T, ∫⁻ r, S.D f (τ,r) ∂spinLaw μ) ≤ 4 * ∫⁻ τ in Ioc 0 T, productionB (power γ b) (f τ) := by
    rw [← lintegral_const_mul _ hPm]
    refine lintegral_mono_ae ?_
    filter_upwards [hcmp] with τ h₁
    have := h₁.2
    rw [hγ,hheat τ] at this
    exact this
  have hSf : (∫⁻ τ in Ioc 0 T, ∫⁻ r, S.D f (τ,r) ∂spinLaw μ) < ⊤ := hSD.trans_lt (ENNReal.mul_lt_top (by norm_num) hDf)
  have hTr : Track S f T (κ/2) := by
    refine ⟨hbd,?_,hSf,hwide.mono fun τ h => h.1,?_,?_⟩
    · refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioc fun τ hτ => lintegral_congr fun r => ?_) hSf
      exact twist_action A hm hfm (hfs τ ⟨hτ.1.le,hτ.2⟩).1.2.1
    · have hi : IntegrableOn (fun τ => (gauge (2+γ) (Y τ)).toReal) (Ioc 0 T) := integrable_toReal_of_lintegral_ne_top hgm.aemeasurable hg.ne
      exact hi.congr (hwide.mono fun τ h => h.2.symm)
    · rw [show 2*(κ/2) = κ by ring]
      exact spin_moment hc A hm hκ0 hκ2.le hκc
  refine ⟨f,hfm,κ/2,G,hρ,hρ',hfG 0 hG0,hfG T hGT,hGae.mono fun t ht => hfG t ht,hTr,hGIc,hG0,hGT,?_,by rw [← hDe]; exact hSD⟩
  intro r hrG hr0 hrT φ hφ
  have hsub : Ioc 0 r ⊆ Ioc 0 T := Ioc_subset_Ioc_right hrT
  obtain ⟨M₁,hM₁,h₁,h₂⟩ := compact_test_bound hφ
  obtain ⟨M₂,hM₂⟩ := test_bound hφ
  let M := max M₁ (max M₂ 0)
  have hM : 0 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hreach := reach_int h.lo h.hi hρ hρ' hTr hrT
  have hj : Integrable (S.testFlow φ) (TurnSystem.testMeasure (spinLaw μ) 0 r) :=
    (hreach.norm.const_mul (4*M)).mono' (S.flow_measurable hφ.1.continuous.measurable).aestronglyMeasurable
      (ae_of_all _ (reach_test hρ hρ' hφ.1 hM (fun v => (hM₂ v).trans ((le_max_left _ _).trans (le_max_right _ _)))
        (fun v => (h₁ v).trans (le_max_left _ _))
        (fun x y => (h₂ x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))))
  have hleft : (∫ v, φ v * (f r v - f 0 v)) = ∫ τ in Ioc 0 r, pairingB γ b φ (f τ) := by
    have e : (∫ τ in Ioc 0 r, pairingB γ b φ (f τ)) = ∫ τ in Ioc 0 r, pairingB γ b φ (Kac.dens (Y τ)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hGae] with τ hτ
      simp only [hfG τ hτ]
    rw [e,← hw φ hφ r hr0 hrT,hfG r hrG,hfG 0 hG0,Kac.avg_dens (hGac r hrG),Kac.avg_dens (hGac 0 hG0)]
    exact test_difference hφ (hstate r hrG).1.2.2.1 (hstate 0 hG0).1.2.2.1
  obtain ⟨C,hC,hflux⟩ := hard_flux h hφ
  unfold TurnSystem.testMeasure at hj ⊢
  rw [hleft,integral_prod _ hj,integral_prod _ hj.integral_prod_left,← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub htr,ae_restrict_of_ae_restrict_of_subset hsub hDae,
    ae_restrict_of_ae_restrict_of_subset hsub hwide,ae_restrict_mem measurableSet_Ioc] with τ hxτ hDτ hwτ hτ
  have hiτ := (hflux (f τ) (hfs τ ⟨hτ.1.le,hτ.2.trans hrT⟩).1 hDτ hwτ.1).1
  obtain ⟨hJ,hEq⟩ := hxτ _ (Transport.jump_meas hφ) (jump_reverse φ) hiτ
  have hsame : (fun p : Spin × Pair => P.U (τ,p.1) p.2 * jump φ (spinCollision p)) =ᵐ[(spinLaw μ).prod volume]
      fun p => S.U (τ,p.1) p.2 * jump φ (spinCollision p) := by
    filter_upwards [twist_ae A hm (V := V τ) (hVe τ)] with p hp
    exact congrArg (· * jump φ (spinCollision p)) hp
  have hJ' := hJ.congr hsame
  have e : pairingB γ b φ (f τ) = (∫ z, U τ z * jump φ z ∂collisionLaw) / 4 := rfl
  rw [e,← hEq,integral_congr_ae hsame,integral_prod _ hJ']
  have hRs : S.R = spin := rfl
  simp only [TurnSystem.testFlow,hRs,spin_jump,testDifference]

end Kinetic.Printed
end
