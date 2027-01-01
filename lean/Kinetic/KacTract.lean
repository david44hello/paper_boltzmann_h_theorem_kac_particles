module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacRelax
public import Kinetic.KacRough
public import Kinetic.SteadyResult

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac
open Tail
variable {u : Vel} {θ : ℝ}

/-! ### Relative entropies of densities with the same mass -/

theorem kl_real {X : Type*} [MeasurableSpace X] {μ : Measure X} {q w : X → ℝ} (hq0 : ∀ x, 0 ≤ q x) (hw0 : ∀ x, 0 < w x)
    (hq : Integrable q μ) (hw : Integrable w μ) (hm : (∫ x, q x ∂μ) = ∫ x, w x ∂μ)
    (h₁ : Integrable (fun x => q x * Real.log (q x)) μ) (h₂ : Integrable (fun x => q x * Real.log (w x)) μ) :
    (∫⁻ x, relativePoint (q x) (w x) ∂μ) = ENNReal.ofReal ((∫ x, q x * Real.log (q x) ∂μ) - ∫ x, q x * Real.log (w x) ∂μ) ∧
      0 ≤ (∫ x, q x * Real.log (q x) ∂μ) - ∫ x, q x * Real.log (w x) ∂μ := by
  have e (x) : w x * InformationTheory.klFun (q x / w x) = q x * Real.log (q x) - q x * Real.log (w x) + (w x - q x) := by
    rw [Weak.scaled_kl (hw0 x) (hq0 x)]
    ring
  have h₃ : Integrable (fun x => q x * Real.log (q x) - q x * Real.log (w x)) μ := h₁.sub h₂
  have h₄ : Integrable (fun x => w x - q x) μ := hw.sub hq
  have hI : (∫ x, w x * InformationTheory.klFun (q x / w x) ∂μ) =
      (∫ x, q x * Real.log (q x) ∂μ) - ∫ x, q x * Real.log (w x) ∂μ := by
    simp_rw [e]
    rw [integral_add h₃ h₄,integral_sub h₁ h₂,integral_sub hw hq,hm]
    ring
  have h0 (x) : 0 ≤ w x * InformationTheory.klFun (q x / w x) :=
    mul_nonneg (hw0 x).le (InformationTheory.klFun_nonneg (div_nonneg (hq0 x) (hw0 x).le))
  have hi : Integrable (fun x => w x * InformationTheory.klFun (q x / w x)) μ := by
    simp_rw [e]
    exact h₃.add h₄
  have hp (x) : relativePoint (q x) (w x) = ENNReal.ofReal (w x * InformationTheory.klFun (q x / w x)) := by
    rw [relativePoint,if_neg (hw0 x).ne']
  constructor
  · simp_rw [hp]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0),hI]
  · rw [← hI]
    exact integral_nonneg h0

/-- The mean of the logarithm of a Maxwellian under a state. -/
theorem log_mean (hθ : 0 < θ) {k : Density} (hk : Admissible k) (hk1 : mass k = 1) :
    Integrable (fun v => k v * Real.log (maxwellian 1 u θ v)) ∧
    (∫ v, k v * Real.log (maxwellian 1 u θ v)) = Real.log (1 * (2 * Real.pi * θ) ^ (-3/2 : ℝ)) - around u k/(2*θ) := by
  let a := Real.log (1 * (2 * Real.pi * θ) ^ (-3/2 : ℝ))
  have i₁ := hk.2.2.1.const_mul a
  have i₂ := (around_int u hk).1.div_const (2*θ)
  have e : (fun v => k v * Real.log (maxwellian 1 u θ v)) = fun v => a * k v - ‖v-u‖^2 * k v/(2*θ) := by
    ext v
    rw [maxwell_log u one_pos hθ]
    ring
  rw [e]
  refine ⟨i₁.sub i₂,?_⟩
  rw [integral_sub i₁ i₂,integral_const_mul,integral_div]
  change a * mass k - around u k/(2*θ) = _
  rw [hk1,mul_one]

/-! ### Densities close to a product -/

/-- A Maxwellian changed by a bounded factor. -/
structure Leaning (g φ w : Density) : Prop where
  eq : ∀ v, w v = Real.exp (φ v) * g v
  adm : Admissible w
  one : mass w = 1
  pos : ∀ v, 0 < w v

/-- The change by a bounded function, normalized. -/
theorem lean_exists (hθ : 0 < θ) {φ : Density} (hφ : Measurable φ) {c : ℝ} (hc : ∀ v, |φ v| ≤ c) :
    ∃ z : ℝ, z ≤ (∫ v, (Real.exp (φ v) - 1) * maxwellian 1 u θ v) ∧
      ∃ w, Leaning (maxwellian 1 u θ) (fun v => φ v - z) w := by
  obtain ⟨g1,g2,g3⟩ := maxwell_state u hθ
  let g := maxwellian 1 u θ
  have hi : Integrable (fun v => Real.exp (φ v) * g v) :=
    g1.2.2.1.bdd_mul (c := Real.exp c) hφ.exp.aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (abs_le.mp (hc v)).2)
  let Z := ∫ v, Real.exp (φ v) * g v
  have hlow : Real.exp (-c) ≤ Z := by
    have h₁ : (∫ v, Real.exp (-c) * g v) ≤ Z := integral_mono (g1.2.2.1.const_mul _) hi fun v =>
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (hc v)).1) (g3 v).le
    rw [integral_const_mul] at h₁
    change Real.exp (-c) * mass g ≤ Z at h₁
    rwa [g2,mul_one] at h₁
  have hZ : 0 < Z := (Real.exp_pos _).trans_le hlow
  have hZ1 : (∫ v, (Real.exp (φ v) - 1) * g v) = Z - 1 := by
    have : (∫ v, (Real.exp (φ v) - 1) * g v) = Z - ∫ v, g v := by
      rw [← integral_sub hi g1.2.2.1]
      exact integral_congr_ae (ae_of_all _ fun v => by ring)
    rw [this]
    change Z - mass g = _
    rw [g2]
  refine ⟨Real.log Z,by rw [hZ1]; exact Real.log_le_sub_one_of_pos hZ,fun v => Real.exp (φ v - Real.log Z) * g v,fun v => rfl,?_,?_,?_⟩
  · have hm : Measurable (fun v => Real.exp (φ v - Real.log Z)) := (hφ.sub_const _).exp
    have hbd (v) : ‖Real.exp (φ v - Real.log Z)‖ ≤ Real.exp (c - Real.log Z) := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hc v)).2])
    refine ⟨hm.mul g1.1,fun v => mul_nonneg (Real.exp_pos _).le (g3 v).le,
      g1.2.2.1.bdd_mul (c := Real.exp (c - Real.log Z)) hm.aestronglyMeasurable (ae_of_all _ hbd),?_⟩
    refine (g1.2.2.2.bdd_mul (c := Real.exp (c - Real.log Z)) hm.aestronglyMeasurable (ae_of_all _ hbd)).congr
      (ae_of_all _ fun v => ?_)
    change Real.exp (φ v - Real.log Z) * (‖v‖^2 * g v) = ‖v‖^2 * (Real.exp (φ v - Real.log Z) * g v)
    ring
  · change (∫ v, Real.exp (φ v - Real.log Z) * g v) = 1
    have e (v) : Real.exp (φ v - Real.log Z) * g v = Z⁻¹ * (Real.exp (φ v) * g v) := by
      rw [Real.exp_sub,Real.exp_log hZ]
      ring
    simp_rw [e]
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hZ.ne'
  · exact fun v => mul_pos (Real.exp_pos _) (g3 v)

theorem lean_log {g φ w : Density} (h : Leaning g φ w) (hg : ∀ v, 0 < g v) (v : Vel) : Real.log (w v) = φ v + Real.log (g v) := by
  rw [h.eq,Real.log_mul (Real.exp_pos _).ne' (hg v).ne',Real.log_exp]

/-- The relative entropy per particle with respect to the changed Maxwellian. -/
theorem lean_relative (hθ : 0 < θ) {φ w : Density} (hφ : Measurable φ) {c : ℝ} (hc : ∀ v, |φ v| ≤ c)
    (hw : Leaning (maxwellian 1 u θ) φ w) {n : ℕ} {Q : Law (n+2)} (hQ : SymmetricProb Q) (hF : FiniteN Q) :
    relativeN Q w = ENNReal.ofReal (entropyN Q - tilt (maxwellian 1 u θ) Q - ∫ V, Q V * avg φ (cloud V)) := by
  obtain ⟨g1,g2,g3⟩ := maxwell_state u hθ
  have hN := number_pos n
  obtain ⟨wi,w1,-⟩ := Marg.tensor_one hw.adm.1 (fun v => (hw.pos v).le) hw.adm.2.2.1 hw.one (n+2)
  obtain ⟨h₁,-⟩ := tilt_formula (u := u) hQ hF.1 hθ
  have hlog (V : State (n+2)) : Real.log (tensor w (n+2) V) = ((n+2 : ℕ) : ℝ) * avg φ (cloud V) +
      ∑ i, Real.log (maxwellian 1 u θ (V i)) := by
    unfold tensor
    rw [Real.log_prod fun i _ => (hw.pos _).ne']
    simp_rw [lean_log hw g3]
    rw [Finset.sum_add_distrib,avg_cloud,mul_div_cancel₀ _ hN.ne']
  have hi : Integrable (fun V => Q V * avg φ (cloud V)) :=
    (hQ.2.2.1.bdd_mul (c := c) ((avg_meas hφ).comp cloud_meas).aestronglyMeasurable
      (ae_of_all _ fun V => avg_abs hc _)).congr (ae_of_all _ fun V => mul_comm _ _)
  have e (V) : Q V * Real.log (tensor w (n+2) V) = ((n+2 : ℕ) : ℝ) * (Q V * avg φ (cloud V)) +
      Q V * ∑ i, Real.log (maxwellian 1 u θ (V i)) := by
    rw [hlog]
    ring
  have hi₂ : Integrable (fun V => Q V * Real.log (tensor w (n+2) V)) := by
    simp_rw [e]
    exact (hi.const_mul _).add h₁
  have hwp (V : State (n+2)) : 0 < tensor w (n+2) V := Finset.prod_pos fun _ _ => hw.pos _
  have hk := (kl_real hQ.2.1 hwp hQ.2.2.1 wi (hQ.2.2.2.1.trans w1.symm) hF.2 hi₂).1
  unfold relativeN
  rw [hk,← ENNReal.ofReal_natCast,← ENNReal.ofReal_div_of_pos hN]
  congr 1
  simp_rw [e]
  rw [integral_add (hi.const_mul _) h₁,integral_const_mul]
  unfold entropyN tilt
  field_simp
  ring

/-- The distance of a state from the changed Maxwellian. -/
theorem lean_distance (hθ : 0 < θ) {φ w : Density} (hφ : Measurable φ) {c : ℝ} (hc : ∀ v, |φ v| ≤ c)
    (hw : Leaning (maxwellian 1 u θ) φ w) {f : Density} (hf : Admissible f) (hf1 : mass f = 1) (he : EntropyFinite f) {δ : ℝ}
    (h : entropy f - (∫ v, f v * Real.log (maxwellian 1 u θ v)) - (∫ v, φ v * f v) ≤ δ) :
    (∫ v, |f v - w v|) ≤ Real.sqrt (2*δ) := by
  obtain ⟨g1,g2,g3⟩ := maxwell_state u hθ
  have h₁ := (log_mean (u := u) hθ hf hf1).1
  have hi : Integrable (fun v => φ v * f v) := hf.2.2.1.bdd_mul (c := c) hφ.aestronglyMeasurable (ae_of_all _ hc)
  have e (v) : f v * Real.log (w v) = φ v * f v + f v * Real.log (maxwellian 1 u θ v) := by
    rw [lean_log hw g3]
    ring
  have hi₂ : Integrable (fun v => f v * Real.log (w v)) := by
    simp_rw [e]
    exact hi.add h₁
  have hk := kl_real hf.2.1 hw.pos hf.2.2.1 hw.adm.2.2.1 (hf1.trans hw.one.symm) he hi₂
  have hval : (∫ v, f v * Real.log (f v)) - (∫ v, f v * Real.log (w v)) ≤ δ := by
    simp_rw [e]
    rw [integral_add hi h₁]
    unfold entropy at h
    linarith
  have hδ : 0 ≤ δ := hk.2.trans hval
  have hp := pinsker (μ := (volume : Measure Vel)) (m := 1) hf.1 hw.adm.1 hf.2.1 (fun v => (hw.pos v).le)
    (ae_of_all _ fun v h => absurd h (hw.pos v).ne') hf.2.2.1 hw.adm.2.2.1 hf1 hw.one
  have hrel (v) : ENNReal.ofReal (w v * InformationTheory.klFun (f v / w v)) = relativePoint (f v) (w v) := by
    rw [relativePoint,if_neg (hw.pos v).ne']
  simp_rw [hrel] at hp
  rw [hk.1,← ENNReal.ofReal_mul (by norm_num)] at hp
  have ha : Integrable (fun v => |f v - w v|) := (hf.2.2.1.sub hw.adm.2.2.1).abs
  have h0 : 0 ≤ ∫ v, |f v - w v| := integral_nonneg fun _ => abs_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal ha (ae_of_all _ fun _ => abs_nonneg _),← ENNReal.ofReal_pow h0,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hk.2)] at hp
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Products of close densities are close. -/
theorem tensor_gap {f w : Density} (hf : Admissible f) (hf1 : mass f = 1) (hw : Admissible w) (hw1 : mass w = 1) (j : ℕ) :
    (∫ V : State j, |tensor f j V - tensor w j V|) ≤ j * ∫ v, |f v - w v| := by
  induction j with
  | zero => simp [tensor]
  | succ j h =>
    obtain ⟨fi,fo,-⟩ := Marg.tensor_one hf.1 hf.2.1 hf.2.2.1 hf1 j
    obtain ⟨wi,wo,-⟩ := Marg.tensor_one hw.1 hw.2.1 hw.2.2.1 hw1 j
    obtain ⟨fi',-,-⟩ := Marg.tensor_one hf.1 hf.2.1 hf.2.2.1 hf1 (j+1)
    obtain ⟨wi',-,-⟩ := Marg.tensor_one hw.1 hw.2.1 hw.2.2.1 hw1 (j+1)
    have hp := cons_preserving j
    have hd : Integrable (fun V : State (j+1) => |tensor f (j+1) V - tensor w (j+1) V|) := (fi'.sub wi').abs
    have hmap := integral_map hp.measurable.aemeasurable (f := fun V : State (j+1) => |tensor f (j+1) V - tensor w (j+1) V|)
      (by rw [hp.map_eq]; exact hd.aestronglyMeasurable)
    rw [hp.map_eq] at hmap
    have hcons (g : Density) (v : Vel) (W : State j) : tensor g (j+1) (Matrix.vecCons v W) = g v * tensor g j W := by
      unfold tensor
      rw [Fin.prod_univ_succ]
      rfl
    have hda : Integrable (fun v => |f v - w v|) := (hf.2.2.1.sub hw.2.2.1).abs
    have hdb : Integrable (fun V : State j => |tensor f j V - tensor w j V|) := (fi.sub wi).abs
    have h₁ : Integrable (fun q : Vel × State j => f q.1 * |tensor f j q.2 - tensor w j q.2|)
      ((volume : Measure Vel).prod volume) := hf.2.2.1.mul_prod hdb
    have h₂ : Integrable (fun q : Vel × State j => |f q.1 - w q.1| * tensor w j q.2)
      ((volume : Measure Vel).prod volume) := hda.mul_prod wi
    have hi := hp.integrable_comp_of_integrable hd
    rw [hmap]
    refine (integral_mono hi (h₁.add h₂) fun q => ?_).trans ?_
    · change |tensor f (j+1) (Matrix.vecCons q.1 q.2) - tensor w (j+1) (Matrix.vecCons q.1 q.2)| ≤
        f q.1 * |tensor f j q.2 - tensor w j q.2| + |f q.1 - w q.1| * tensor w j q.2
      rw [hcons,hcons]
      have hw0 : 0 ≤ tensor w j q.2 := Finset.prod_nonneg fun _ _ => hw.2.1 _
      have e : f q.1 * tensor f j q.2 - w q.1 * tensor w j q.2 =
          f q.1 * (tensor f j q.2 - tensor w j q.2) + (f q.1 - w q.1) * tensor w j q.2 := by ring
      rw [e]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul,abs_mul,abs_of_nonneg (hf.2.1 _),abs_of_nonneg hw0]
    · have e : (∫ q : Vel × State j, ((fun q : Vel × State j => f q.1 * |tensor f j q.2 - tensor w j q.2|) +
          fun q : Vel × State j => |f q.1 - w q.1| * tensor w j q.2) q ∂(volume : Measure Vel).prod volume) =
          (∫ q : Vel × State j, f q.1 * |tensor f j q.2 - tensor w j q.2| ∂(volume : Measure Vel).prod volume) +
          ∫ q : Vel × State j, |f q.1 - w q.1| * tensor w j q.2 ∂(volume : Measure Vel).prod volume := integral_add h₁ h₂
      rw [e,integral_prod_mul (μ := (volume : Measure Vel)) (ν := (volume : Measure (State j))) f
        (fun W => |tensor f j W - tensor w j W|),integral_prod_mul (μ := (volume : Measure Vel))
        (ν := (volume : Measure (State j))) (fun v => |f v - w v|) (tensor w j),wo]
      have : (∫ v, f v) = 1 := hf1
      rw [this]
      push_cast
      linarith

theorem dist_triangle {N : ℕ} {Q : Law N} (hQ : SymmetricProb Q) {f w : Density} (hf : Admissible f) (hf1 : mass f = 1)
    (hw : Admissible w) (hw1 : mass w = 1) {j : ℕ} (hj : j ≤ N) :
    marginalDist j Q f ≤ marginalDist j Q w + j * ∫ v, |f v - w v| := by
  obtain ⟨q,-,-,h₃,-,-,-,h₅,-⟩ := marginal_state hQ hj
  obtain ⟨fi,-,-⟩ := Marg.tensor_one hf.1 hf.2.1 hf.2.2.1 hf1 j
  obtain ⟨wi,-,-⟩ := Marg.tensor_one hw.1 hw.2.1 hw.2.2.1 hw1 j
  have he (g : Density) : marginalDist j Q g = ∫ W, |q W - tensor g j W| :=
    integral_congr_ae (h₅.mono fun W hW => by simp only [hW])
  rw [he,he]
  have i₁ : Integrable (fun W => |q W - tensor w j W|) := (h₃.sub wi).abs
  have i₂ : Integrable (fun W => |tensor f j W - tensor w j W|) := (fi.sub wi).abs
  refine (integral_mono (h₃.sub fi).abs (i₁.add i₂) fun W => ?_).trans ?_
  · have := abs_sub_le (q W) (tensor w j W) (tensor f j W)
    rw [abs_sub_comm (tensor w j W)] at this
    exact this
  · have e : (∫ W, ((fun W => |q W - tensor w j W|) + fun W => |tensor f j W - tensor w j W|) W) =
        (∫ W, |q W - tensor w j W|) + ∫ W, |tensor f j W - tensor w j W| := integral_add i₁ i₂
    rw [e]
    linarith [tensor_gap hf hf1 hw hw1 j]

/-- Systems whose entropy and averages follow a sequence of states are close to these states. -/
theorem close_along (hθ : 0 < θ) {n : ℕ → ℕ} {Q : ∀ k, Law (n k + 2)} {f : ℕ → Density} (hQ : ∀ k, SymmetricProb (Q k))
    (hF : ∀ k, FiniteN (Q k)) (hf : ∀ k, Admissible (f k)) (hf1 : ∀ k, mass (f k) = 1) (hfe : ∀ k, EntropyFinite (f k)) {h : ℝ}
    (hQh : Tendsto (fun k => entropyN (Q k) - tilt (maxwellian 1 u θ) (Q k)) atTop (𝓝 h))
    (hfh : Tendsto (fun k => entropy (f k) - ∫ v, f k v * Real.log (maxwellian 1 u θ v)) atTop (𝓝 h))
    (hφ : ∀ δ > 0, ∃ (φ : Density) (x : ℝ), Measurable φ ∧ (∃ c, ∀ v, |φ v| ≤ c) ∧
      Tendsto (fun k => ∫ V, Q k V * avg φ (cloud V)) atTop (𝓝 x) ∧ Tendsto (fun k => ∫ v, φ v * f k v) atTop (𝓝 x) ∧
      h - (x - ∫ v, (Real.exp (φ v) - 1) * maxwellian 1 u θ v) ≤ δ) {j : ℕ} (hj : ∀ᶠ k in atTop, j ≤ n k + 2) :
    Tendsto (fun k => marginalDist j (Q k) (f k)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let a := ε/(8*((j:ℝ)+1))
  have ha : 0 < a := by positivity
  let δ := a^2
  have hδ : 0 < δ := by positivity
  obtain ⟨φ,x,hφm,⟨c,hc⟩,h₁,h₂,h₃⟩ := hφ δ hδ
  obtain ⟨z,hz,w,hw⟩ := lean_exists (u := u) hθ hφm hc
  have hφz : Measurable (fun v => φ v - z) := hφm.sub_const z
  have hcz (v) : |φ v - z| ≤ c + |z| := (abs_sub _ _).trans (add_le_add (hc v) le_rfl)
  have hmean₁ (k) : (∫ V, Q k V * avg (fun v => φ v - z) (cloud V)) = (∫ V, Q k V * avg φ (cloud V)) - z := by
    have e (V : State (n k + 2)) : avg (fun v => φ v - z) (cloud V) = avg φ (cloud V) - z := by
      have hN := number_pos (n k)
      rw [avg_cloud,avg_cloud,Finset.sum_sub_distrib]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
    have hi : Integrable (fun V => Q k V * avg φ (cloud V)) :=
      ((hQ k).2.2.1.bdd_mul (c := c) ((avg_meas hφm).comp cloud_meas).aestronglyMeasurable
        (ae_of_all _ fun V => avg_abs hc _)).congr (ae_of_all _ fun V => mul_comm _ _)
    simp_rw [e,mul_sub]
    rw [integral_sub hi ((hQ k).2.2.1.mul_const z),integral_mul_const,(hQ k).2.2.2.1,one_mul]
  have hmean₂ (k) : (∫ v, (φ v - z) * f k v) = (∫ v, φ v * f k v) - z := by
    have hi : Integrable (fun v => φ v * f k v) :=
      (hf k).2.2.1.bdd_mul (c := c) hφm.aestronglyMeasurable (ae_of_all _ hc)
    simp_rw [sub_mul]
    rw [integral_sub hi ((hf k).2.2.1.const_mul z),integral_const_mul]
    change _ - z * mass (f k) = _
    rw [hf1,mul_one]
  have hlim : h - (x - z) < 2*δ := by linarith
  have t₁ := (hQh.sub (h₁.sub_const z)).eventually (gt_mem_nhds hlim)
  have t₂ := (hfh.sub (h₂.sub_const z)).eventually (gt_mem_nhds hlim)
  filter_upwards [t₁,t₂,hj] with k k₁ k₂ k₃
  have r₁ : relativeN (Q k) w ≤ ENNReal.ofReal (2*δ) := by
    rw [lean_relative hθ hφz hcz hw (hQ k) (hF k),hmean₁]
    exact ENNReal.ofReal_le_ofReal k₁.le
  have r₂ := marginal_close (by omega : 2 ≤ n k + 2) (hQ k) hw.adm hw.one hw.pos (by positivity) r₁ k₃
  have r₃ : (∫ v, |f k v - w v|) ≤ Real.sqrt (2*(2*δ)) :=
    lean_distance hθ hφz hcz hw (hf k) (hf1 k) (hfe k) (by rw [hmean₂]; exact k₂.le)
  have r₄ := dist_triangle (hQ k) (hf k) (hf1 k) hw.adm hw.one k₃
  have h0 : 0 ≤ marginalDist j (Q k) (f k) := integral_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg h0]
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have s₁ : Real.sqrt ((j:ℝ) * (2*δ)) ≤ ((j:ℝ)+1) * a := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    simp only [δ]
    nlinarith [sq_nonneg a,sq_nonneg (j:ℝ),mul_nonneg (sq_nonneg (j:ℝ)) (sq_nonneg a)]
  have s₂ : Real.sqrt (2*(2*δ)) = 2*a := by
    rw [show 2*(2*δ) = (2*a)^2 by simp only [δ]; ring,Real.sqrt_sq (by positivity)]
  have s₃ : ((j:ℝ)+1)*a = ε/8 := by simp only [a]; field_simp
  rw [s₂] at r₃
  have s₄ := mul_le_mul_of_nonneg_left r₃ hj0
  have s₅ : (j:ℝ)*(2*a) ≤ 2*(((j:ℝ)+1)*a) := by nlinarith
  linarith

end Kinetic.Kac
end
