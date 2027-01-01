module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.KacFlow
public import Kinetic.KacGibbs

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Kac.Marg
open Flow (clog cent)
variable {j r N : ℕ}

/-- Closed form of the cut entropy. -/
theorem cent_closed (m : ℕ) {y : ℝ} (hy : 0 ≤ y) : cent m y = y * clog m y - (Real.exp (clog m y) - 1) := by
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hlo : Real.exp (-(m:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hhi : 1 ≤ Real.exp (m:ℝ) := Real.one_le_exp hm0
  have hci (a b : ℝ) : IntervalIntegrable (clog m) volume a b := (Flow.clog_cont m).intervalIntegrable _ _
  -- inside the window
  have hin (y : ℝ) (h₁ : Real.exp (-(m:ℝ)) ≤ y) (h₂ : y ≤ Real.exp m) : clog m y = Real.log y := by
    have hy0 : 0 < y := (Real.exp_pos _).trans_le h₁
    rw [Flow.clog_formula m hy0,min_eq_left ((Real.log_le_iff_le_exp hy0).mpr h₂),
      max_eq_right ((Real.le_log_iff_exp_le hy0).mpr h₁)]
  have hmid (y : ℝ) (h₁ : Real.exp (-(m:ℝ)) ≤ y) (h₂ : y ≤ Real.exp m) : cent m y = y * Real.log y - y + 1 := by
    have : cent m y = ∫ x in (1:ℝ)..y, Real.log x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      have := uIcc_subset_Icc (⟨hlo,hhi⟩ : (1:ℝ) ∈ Icc (Real.exp (-(m:ℝ))) (Real.exp m)) ⟨h₁,h₂⟩ hx
      exact hin x this.1 this.2
    rw [this,integral_log]
    simp
  rcases le_total y (Real.exp (-(m:ℝ))) with h | h
  · have hc (x : ℝ) (hx : x ≤ Real.exp (-(m:ℝ))) : clog m x = -m := by
      rcases le_or_gt x 0 with h0 | h0
      · exact Flow.clog_nonpos m h0
      · rw [Flow.clog_formula m h0]
        have : Real.log x ≤ -m := (Real.log_le_iff_le_exp h0).mpr hx
        exact max_eq_left ((min_le_left _ _).trans this)
    have hs : cent m y = cent m (Real.exp (-(m:ℝ))) + ∫ x in Real.exp (-(m:ℝ))..y, clog m x :=
      (intervalIntegral.integral_add_adjacent_intervals (hci _ _) (hci _ _)).symm
    have hc' : (∫ x in Real.exp (-(m:ℝ))..y, clog m x) = ∫ _x in Real.exp (-(m:ℝ))..y, (-(m:ℝ)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_ge h] at hx
      exact hc x hx.2
    rw [hs,hc',hmid _ le_rfl (hlo.trans hhi),Real.log_exp,intervalIntegral.integral_const,hc y h]
    simp only [smul_eq_mul]
    ring
  rcases le_total y (Real.exp m) with h' | h'
  · have hy0 : 0 < y := (Real.exp_pos _).trans_le h
    rw [hmid y h h',hin y h h',Real.exp_log hy0]
    ring
  · have hc (x : ℝ) (hx : Real.exp (m:ℝ) ≤ x) : clog m x = m := by
      have h0 : 0 < x := (Real.exp_pos _).trans_le hx
      rw [Flow.clog_formula m h0]
      have : (m:ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le h0).mpr hx
      rw [min_eq_right this]
      exact max_eq_right (by linarith)
    have hs : cent m y = cent m (Real.exp (m:ℝ)) + ∫ x in Real.exp (m:ℝ)..y, clog m x :=
      (intervalIntegral.integral_add_adjacent_intervals (hci _ _) (hci _ _)).symm
    have hc' : (∫ x in Real.exp (m:ℝ)..y, clog m x) = ∫ _x in Real.exp (m:ℝ)..y, (m:ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le h'] at hx
      exact hc x hx.1
    rw [hs,hc',hmid _ (hlo.trans hhi) le_rfl,Real.log_exp,intervalIntegral.integral_const,hc y h']
    simp only [smul_eq_mul]
    ring

/-! Blocks of particles -/

def glue (W : State j) (Z : State r) : State (j+r) := Fin.append W Z
def head (V : State (j+r)) : State j := fun i => V (Fin.castAdd r i)
def tail (V : State (j+r)) : State r := fun i => V (Fin.natAdd j i)

theorem head_glue (W : State j) (Z : State r) : head (glue W Z) = W := by
  funext i
  exact Fin.append_left W Z i
theorem tail_glue (W : State j) (Z : State r) : tail (glue W Z) = Z := by
  funext i
  exact Fin.append_right W Z i

theorem head_meas : Measurable (head : State (j+r) → State j) := by unfold head; fun_prop
theorem tail_meas : Measurable (tail : State (j+r) → State r) := by unfold tail; fun_prop

theorem glue_preserving : MeasurePreserving (fun q : State j × State r => glue q.1 q.2)
    ((volume : Measure (State j)).prod volume) volume := by
  have h₁ := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin j ⊕ Fin r => Vel)
  have h₂ := volume_measurePreserving_piCongrLeft (fun _ : Fin (j+r) => Vel) finSumFinEquiv
  have h := h₂.comp h₁
  refine (?_ : (fun q : State j × State r => glue q.1 q.2) = _) ▸ h
  funext q i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · have := Equiv.piCongrLeft_apply_apply (fun _ : Fin (j+r) => Vel) finSumFinEquiv
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin j ⊕ Fin r => Vel)).symm q) (Sum.inl a)
    exact (Fin.append_left q.1 q.2 a).trans this.symm
  · have := Equiv.piCongrLeft_apply_apply (fun _ : Fin (j+r) => Vel) finSumFinEquiv
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin j ⊕ Fin r => Vel)).symm q) (Sum.inr a)
    exact (Fin.append_right q.1 q.2 a).trans this.symm

theorem tensor_glue (g : Density) (W : State j) (Z : State r) :
    tensor g (j+r) (glue W Z) = tensor g j W * tensor g r Z := by
  unfold tensor
  rw [Fin.prod_univ_add]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by rw [show glue W Z (Fin.castAdd r i) = W i from Fin.append_left W Z i]
  · exact Finset.prod_congr rfl fun i _ => by rw [show glue W Z (Fin.natAdd j i) = Z i from Fin.append_right W Z i]

/-- The number of the particles in `m` blocks of the length `j` and a rest. -/
def dim (j r : ℕ) : ℕ → ℕ
  | 0 => r
  | m+1 => j + dim j r m

theorem dim_eq (j r m : ℕ) : dim j r m = m*j + r := by
  induction m with
  | zero => simp [dim]
  | succ m h => rw [dim,h]; ring

/-- The sum of a function over the blocks. -/
def spread (ψ : State j → ℝ) (r : ℕ) : ∀ m, State (dim j r m) → ℝ
  | 0 => fun _ => 0
  | m+1 => fun V => ψ (head V) + spread ψ r m (tail V)

theorem spread_meas {ψ : State j → ℝ} (h : Measurable ψ) (r m : ℕ) : Measurable (spread ψ r m) := by
  induction m with
  | zero => exact measurable_const
  | succ m hm => exact (h.comp head_meas).add (hm.comp tail_meas)

theorem spread_bound {ψ : State j → ℝ} {C : ℝ} (h : ∀ V, |ψ V| ≤ C) (r m : ℕ) (V) : |spread ψ r m V| ≤ m * C := by
  induction m with
  | zero => simp [spread]
  | succ m hm =>
    have h₁ := abs_add_le (ψ (head V)) (spread ψ r m (tail V))
    have h₂ := h (head V)
    have h₃ := hm (tail V)
    change |ψ (head V) + spread ψ r m (tail V)| ≤ _
    push_cast
    linarith

theorem tensor_one {g : Density} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) (hi : Integrable g) (h1 : (∫ v, g v) = 1) (N : ℕ) :
    Integrable (tensor g N) ∧ (∫ V, tensor g N V) = 1 ∧ (∫⁻ V, ENNReal.ofReal (tensor g N V)) = 1 := by
  have h₁ : Integrable (tensor g N) := Flow.tensor_int hi N
  have h₂ : (∫ V, tensor g N V) = 1 := by
    have := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (fun _ : Fin N => g)
    unfold tensor
    rw [this]
    simp [h1]
  refine ⟨h₁,h₂,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h₁ (ae_of_all _ fun V => Finset.prod_nonneg fun _ _ => h0 _),h₂,ENNReal.ofReal_one]

/-- The exponential moment of the sum over the blocks under the product law. -/
theorem spread_moment {g : Density} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) (hi : Integrable g) (h1 : (∫ v, g v) = 1)
    {ψ : State j → ℝ} (hψ : Measurable ψ)
    (h : (∫⁻ W, ENNReal.ofReal (Real.exp (ψ W)) * ENNReal.ofReal (tensor g j W)) ≤ 1) (r m : ℕ) :
    (∫⁻ V, ENNReal.ofReal (Real.exp (spread ψ r m V)) * ENNReal.ofReal (tensor g (dim j r m) V)) ≤ 1 := by
  induction m with
  | zero =>
    simp only [spread,Real.exp_zero,ENNReal.ofReal_one,one_mul]
    exact (tensor_one hg h0 hi h1 _).2.2.le
  | succ m hm =>
    have hF {N : ℕ} {f : State N → ℝ} (hf : Measurable f) :
        Measurable (fun V => ENNReal.ofReal (Real.exp (f V)) * ENNReal.ofReal (tensor g N V)) :=
      hf.exp.ennreal_ofReal.mul (Flow.tensor_meas hg N).ennreal_ofReal
    have := glue_preserving.lintegral_comp (hF (spread_meas hψ r (m+1)) : Measurable (fun V : State (j + dim j r m) =>
      ENNReal.ofReal (Real.exp (spread ψ r (m+1) V)) * ENNReal.ofReal (tensor g (j + dim j r m) V)))
    change (∫⁻ V : State (j + dim j r m), ENNReal.ofReal (Real.exp (spread ψ r (m+1) V)) *
      ENNReal.ofReal (tensor g (j + dim j r m) V)) ≤ 1
    rw [← this]
    have e (q : State j × State (dim j r m)) : ENNReal.ofReal (Real.exp (spread ψ r (m+1) (glue q.1 q.2))) *
        ENNReal.ofReal (tensor g (j + dim j r m) (glue q.1 q.2)) =
        (ENNReal.ofReal (Real.exp (ψ q.1)) * ENNReal.ofReal (tensor g j q.1)) *
        (ENNReal.ofReal (Real.exp (spread ψ r m q.2)) * ENNReal.ofReal (tensor g (dim j r m) q.2)) := by
      have hs : spread ψ r (m+1) (glue q.1 q.2) = ψ q.1 + spread ψ r m q.2 := by
        change ψ (head (glue q.1 q.2)) + spread ψ r m (tail (glue q.1 q.2)) = _
        rw [head_glue,tail_glue]
      have ht : 0 ≤ tensor g j q.1 := Finset.prod_nonneg fun _ _ => h0 _
      rw [hs,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le,tensor_glue,ENNReal.ofReal_mul ht]
      ring
    simp_rw [e]
    rw [lintegral_prod_mul (hF hψ).aemeasurable (hF (spread_meas hψ r m)).aemeasurable]
    exact mul_le_one' h hm

/-- Two injective labelings differ by a permutation. -/
theorem label_perm {ι κ : Fin j → Fin N} (hι : Function.Injective ι) (hκ : Function.Injective κ) :
    ∃ π : Equiv.Perm (Fin N), ∀ i, π (ι i) = κ i := by
  have h := Equiv.Perm.isMultiplyPretransitive (Fin N) j
  obtain ⟨π,hπ⟩ := h.exists_smul_eq ⟨ι,hι⟩ ⟨κ,hκ⟩
  exact ⟨π,fun i => congrArg (fun f : Fin j ↪ Fin N => f i) hπ⟩

theorem label_law {Q : Law N} (hQ : SymmetricProb Q) {ι κ : Fin j → Fin N} (hι : Function.Injective ι)
    (hκ : Function.Injective κ) {ψ : State j → ℝ} (hψ : Measurable ψ) :
    (∫ V, ψ (V ∘ κ) * Q V) = ∫ V, ψ (V ∘ ι) * Q V := by
  obtain ⟨π,hπ⟩ := label_perm hι hκ
  have hp := perm_volume π
  have hc : Measurable (fun V : State N => (V ∘ ι : State j)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (ι i)
  have hm : Measurable (fun V : State N => ψ (V ∘ ι) * Q V) := (hψ.comp hc).mul hQ.1
  have h₁ := integral_map (μ := volume) hp.measurable.aemeasurable (f := fun V : State N => ψ (V ∘ ι) * Q V)
    hm.aestronglyMeasurable
  rw [hp.map_eq] at h₁
  rw [h₁]
  refine integral_congr_ae ?_
  filter_upwards [hQ.2.2.2.2 π] with V hV
  have : (V ∘ π) ∘ ι = V ∘ κ := by
    funext i
    simp only [Function.comp_apply,hπ]
  rw [this,hV]

theorem spread_mean {Q : Law N} (hQ : SymmetricProb Q) {ι : Fin j → Fin N} (hι : Function.Injective ι)
    {ψ : State j → ℝ} (hψ : Measurable ψ) {C : ℝ} (hC : ∀ V, |ψ V| ≤ C) (r : ℕ) : ∀ (m : ℕ) (e : Fin (dim j r m) → Fin N),
    Function.Injective e → (∫ V, spread ψ r m (V ∘ e) * Q V) = m * ∫ V, ψ (V ∘ ι) * Q V
  | 0, e, he => by simp [spread]
  | m+1, e, he => by
    have h₁ : Function.Injective (e ∘ Fin.castAdd (dim j r m) : Fin j → Fin N) :=
      he.comp (Fin.castAdd_injective _ _)
    have h₂ : Function.Injective (e ∘ Fin.natAdd j : Fin (dim j r m) → Fin N) := he.comp (Fin.natAdd_injective _ _)
    have hcm {k : ℕ} (f : Fin k → Fin N) : Measurable (fun V : State N => (V ∘ f : State k)) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply (f i)
    have hi₁ : Integrable (fun V => ψ (V ∘ (e ∘ Fin.castAdd (dim j r m))) * Q V) :=
      hQ.2.2.1.bdd_mul (c := C) (hψ.comp (hcm _)).aestronglyMeasurable (ae_of_all _ fun V => hC _)
    have hi₂ : Integrable (fun V => spread ψ r m (V ∘ (e ∘ Fin.natAdd j)) * Q V) :=
      hQ.2.2.1.bdd_mul (c := m*C) ((spread_meas hψ r m).comp (hcm _)).aestronglyMeasurable
        (ae_of_all _ fun V => spread_bound hC r m _)
    have hs (V : State N) : spread ψ r (m+1) (V ∘ e) * Q V =
        ψ (V ∘ (e ∘ Fin.castAdd (dim j r m))) * Q V + spread ψ r m (V ∘ (e ∘ Fin.natAdd j)) * Q V := by
      rw [← add_mul]
      rfl
    simp_rw [hs]
    rw [integral_add hi₁ hi₂,spread_mean hQ hι hψ hC r m _ h₂,label_law hQ hι h₁ hψ]
    push_cast
    ring

end Kinetic.Kac.Marg
end
