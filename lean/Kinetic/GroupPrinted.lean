module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Kinetic.DirectionMap
public import Kinetic.AngularNull
public import Kinetic.GrazeSphere

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace Kinetic.Printed
attribute [local instance] frame_topological

/-! ### Lemma 2.1 with a measure on the group of rotations -/

/-- The group SO(3) of the rotations of space. -/
abbrev Rotation : Type := ↥(Matrix.specialOrthogonalGroup (Fin 3) ℝ)

/-- A rotation applied to a vector: the matrix times the vector. -/
def rotate (R : Rotation) (v : Vel) : Vel := Matrix.toEuclideanLin R.1 v

theorem rotate_norm (R : Rotation) (v : Vel) : ‖rotate R v‖ = ‖v‖ := by
  have hR : R.1.transpose * R.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1
  have h : ‖rotate R v‖^2 = ‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    have e : (rotate R v).ofLp = R.1.mulVec v.ofLp := rfl
    rw [e]
    simp only [star_trivial]
    rw [Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,hR,Matrix.vecMul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- A rotation applied to a unit vector. -/
def rotateDir (R : Rotation) (e : Direction) : Direction :=
  ⟨rotate R e.val,mem_sphere_zero_iff_norm.mpr ((rotate_norm R _).trans (mem_sphere_zero_iff_norm.mp e.property))⟩

/-- The angle of a rotation, a number in [0,π]. The trace of a rotation by the angle ψ is 1 + 2 cos ψ. -/
def turnAngle (R : Rotation) : ℝ := Real.arccos ((R.1.trace - 1) / 2)

/-- Lemma 2.1 as it is printed. A function that does not increase, with a finite second moment, is a mixture of
rotations: a measure on SO(3) without the identity, invariant under the inverse and under conjugation. -/
def lemAngles : Prop :=
  ∀ b₀ : ℝ → ℝ, AntitoneOn b₀ (Ioo 0 Real.pi) → (∀ θ ∈ Ioo 0 Real.pi, 0 ≤ b₀ θ) → ∀ e₀ : Direction,
    (∫⁻ σ, ENNReal.ofReal (b₀ (angle e₀ σ) * angle e₀ σ ^ 2) ∂sphereLaw) < ⊤ →
    ∃ ν : Measure Rotation, ν {1} = 0 ∧
      (∀ e : Direction, ∀ φ : Direction → ℝ≥0∞, Measurable φ →
        (∫⁻ σ, ENNReal.ofReal (b₀ (angle e σ)) * φ σ ∂sphereLaw) = ∫⁻ R, φ (rotateDir R e) ∂ν) ∧
      ν.map (fun R => R⁻¹) = ν ∧ (∀ S : Rotation, ν.map (fun R => S⁻¹ * R * S) = ν) ∧
      (∫⁻ R, ENNReal.ofReal (turnAngle R ^ 2) ∂ν) ≤
        ENNReal.ofReal (3 * Real.pi^2 / 8) * ∫⁻ σ, ENNReal.ofReal (b₀ (angle e₀ σ) * angle e₀ σ ^ 2) ∂sphereLaw

/-! ### Isometries as matrices -/

/-- The matrix of an isometry. -/
def matOf (L : Vel ≃ₗᵢ[ℝ] Vel) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.toEuclideanLin.symm L.toLinearEquiv.toLinearMap

theorem matOf_apply (L : Vel ≃ₗᵢ[ℝ] Vel) (v : Vel) : Matrix.toEuclideanLin (matOf L) v = L v := by
  unfold matOf
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem matOf_entry (L : Vel ≃ₗᵢ[ℝ] Vel) (i j : Fin 3) : matOf L i j = L (EuclideanSpace.single j 1) i := by
  rw [← matOf_apply]
  change _ = ((matOf L).mulVec (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one]
  rfl

theorem mat_ext {A B : Matrix (Fin 3) (Fin 3) ℝ} (h : ∀ v : Vel, Matrix.toEuclideanLin A v = Matrix.toEuclideanLin B v) : A = B :=
  Matrix.toEuclideanLin.injective (LinearMap.ext h)

theorem euclidean_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) (v : Vel) :
    Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  ext i
  change ((A * B).mulVec v.ofLp) i = (A.mulVec (B.mulVec v.ofLp)) i
  rw [Matrix.mulVec_mulVec]

theorem euclidean_one (v : Vel) : Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) v = v := by
  ext i
  change ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v.ofLp) i = _
  rw [Matrix.one_mulVec]

theorem matOf_mul (L M : Vel ≃ₗᵢ[ℝ] Vel) : matOf L * matOf M = matOf (M.trans L) :=
  mat_ext fun v => by rw [euclidean_mul,matOf_apply,matOf_apply,matOf_apply]; rfl

theorem matOf_symm (L : Vel ≃ₗᵢ[ℝ] Vel) : matOf L * matOf L.symm = 1 :=
  mat_ext fun v => by rw [euclidean_mul,matOf_apply,matOf_apply,euclidean_one,L.apply_symm_apply]

theorem matOf_orthogonal (L : Vel ≃ₗᵢ[ℝ] Vel) : matOf L ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  have h : inner ℝ (L (EuclideanSpace.single j 1)) (L (EuclideanSpace.single i 1)) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    rw [L.inner_map_map,Matrix.one_apply]
    simp [EuclideanSpace.inner_single_left,eq_comm]
  rw [← h,Matrix.mul_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.transpose_apply,matOf_entry,matOf_entry]
  simp

/-! ### The rotations of the mixture -/

theorem plane_mat (q : ℝ) : (matOf (spinPlane q)).det = 1 ∧
    (q ∈ Icc (0:ℝ) 1 → (matOf (spinPlane q)).trace = 3 - 4*q) := by
  by_cases h : q ∈ Icc (0:ℝ) 1
  · have hs := Real.sq_sqrt (mul_nonneg h.1 (sub_nonneg.mpr h.2))
    have e (i j : Fin 3) : matOf (spinPlane q) i j = basicSpin q (EuclideanSpace.single j 1) i := by
      rw [matOf_entry,spinPlane_eq h]
    constructor
    · rw [Matrix.det_fin_three]
      simp only [e,basicSpin]
      simp
      nlinarith
    · intro _
      rw [Matrix.trace_fin_three]
      simp only [e,basicSpin]
      simp
      ring
  · have e : matOf (spinPlane q) = 1 := mat_ext fun v => by
      rw [matOf_apply,euclidean_one,spinPlane,dif_neg h]; rfl
    exact ⟨by rw [e,Matrix.det_one],fun h' => absurd h' h⟩

theorem spin_mat (r : Spin) : matOf (spin r) = matOf (frameAction r.2) * matOf (spinPlane r.1) * matOf (frameAction r.2⁻¹) := by
  rw [matOf_mul,matOf_mul]
  rfl

theorem frame_mat (g : Frame) : matOf (frameAction g⁻¹) * matOf (frameAction g) = 1 := by
  rw [matOf_mul]
  exact mat_ext fun v => by rw [matOf_apply,euclidean_one]; exact frame_inv g v

theorem spin_det (r : Spin) : (matOf (spin r)).det = 1 := by
  have h := congrArg Matrix.det (frame_mat r.2)
  rw [Matrix.det_mul,Matrix.det_one] at h
  rw [spin_mat,Matrix.det_mul,Matrix.det_mul,(plane_mat r.1).1,mul_one,mul_comm]
  exact h

theorem spin_trace (r : Spin) (h : r.1 ∈ Icc (0:ℝ) 1) : (matOf (spin r)).trace = 3 - 4*r.1 := by
  rw [spin_mat,Matrix.trace_mul_comm,← mul_assoc,frame_mat,one_mul]
  exact (plane_mat r.1).2 h

/-- The element of SO(3) that belongs to an angle and a frame. -/
def toRot (r : Spin) : Rotation :=
  ⟨matOf (spin r),Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨matOf_orthogonal _,spin_det r⟩⟩

theorem toRot_apply (r : Spin) (v : Vel) : rotate (toRot r) v = spin r v := matOf_apply _ v

theorem rot_ext {R S : Rotation} (h : ∀ v, rotate R v = rotate S v) : R = S := Subtype.ext (mat_ext h)
theorem rotate_mul (R S : Rotation) (v : Vel) : rotate (R * S) v = rotate R (rotate S v) := euclidean_mul R.1 S.1 v
theorem rotate_one (v : Vel) : rotate 1 v = v := euclidean_one v

theorem toRot_meas : Measurable toRot := by
  refine Measurable.subtype_mk (Measurable.of_eval_matrix _ fun i j => ?_)
  simp only [matOf_entry]
  have h := spin_at_meas (EuclideanSpace.single j 1)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).comp h

theorem trace_meas : Measurable (fun R : Rotation => R.1.trace) := by
  have h (i j : Fin 3) : Measurable (fun R : Rotation => R.1 i j) := measurable_subtype_coe.eval_matrix
  simp only [Matrix.trace_fin_three]
  exact ((h 0 0).add (h 1 1)).add (h 2 2)

theorem rotMul_meas : Measurable (fun p : Rotation × Rotation => p.1 * p.2) := by
  have h₁ (i j : Fin 3) : Measurable (fun p : Rotation × Rotation => p.1.1 i j) :=
    (measurable_subtype_coe.comp measurable_fst).eval_matrix
  have h₂ (i j : Fin 3) : Measurable (fun p : Rotation × Rotation => p.2.1 i j) :=
    (measurable_subtype_coe.comp measurable_snd).eval_matrix
  refine Measurable.subtype_mk (Measurable.of_eval_matrix _ fun i j => ?_)
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun l _ => (h₁ i l).mul (h₂ l j)

theorem rotInv_meas : Measurable (fun R : Rotation => R⁻¹) := by
  refine Measurable.subtype_mk (Measurable.of_eval_matrix _ fun i j => ?_)
  exact (measurable_subtype_coe.eval_matrix : Measurable fun R : Rotation => R.1 j i)

/-! ### The two symmetries -/

theorem haar_left (a : Frame) : MeasurePreserving (fun g => a * g) (normalizedHaar Frame) (normalizedHaar Frame) := by
  unfold normalizedHaar
  exact measurePreserving_mul_left _ a

theorem haar_right (s : Frame) : MeasurePreserving (fun g => g * s) (normalizedHaar Frame) (normalizedHaar Frame) := by
  have hm : Measurable (fun g : Frame => g * s) := (continuous_mul_const s).measurable
  refine ⟨hm,?_⟩
  haveI : (normalizedHaar Frame).IsHaarMeasure := by unfold normalizedHaar; infer_instance
  haveI : IsProbabilityMeasure ((normalizedHaar Frame).map fun g => g * s) := inferInstance
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace ((normalizedHaar Frame).map fun g => g * s) (normalizedHaar Frame)
  have h₁ := congrArg (fun μ : Measure Frame => μ univ) h
  simp only [measure_univ,Measure.smul_apply] at h₁
  have h₂ : Measure.haarScalarFactor ((normalizedHaar Frame).map fun g => g * s) (normalizedHaar Frame) = 1 := by
    simpa [ENNReal.smul_def] using h₁.symm
  rw [h₂,one_smul] at h
  exact h

theorem spin_symmetry {μ : Measure ℝ} [SFinite μ] {T : Frame → Frame} (hT : MeasurePreserving T (normalizedHaar Frame) (normalizedHaar Frame)) :
    MeasurePreserving (fun r : Spin => (r.1,T r.2)) (spinLaw μ) (spinLaw μ) := (MeasurePreserving.id μ).prod hT

/-- The reflection that changes the sign of the second coordinate. -/
def fold : Vel →ₗᵢ[ℝ] Vel where
  toFun v := !₂[v 0,-v 1,v 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' v := by
    have h : ‖(!₂[v 0,-v 1,v 2] : Vel)‖^2 = ‖v‖^2 := by
      rw [vel_sq,vel_sq]
      change (v 0)^2 + (-v 1)^2 + (v 2)^2 = _
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem fold_spin (q : ℝ) (v : Vel) : fold (spinPlane q (fold (spinPlane q v))) = v := by
  by_cases h : q ∈ Icc (0:ℝ) 1
  · have hs := Real.sq_sqrt (mul_nonneg h.1 (sub_nonneg.mpr h.2))
    rw [spinPlane_eq h,spinPlane_eq h]
    set s := Real.sqrt (q*(1-q))
    ext i
    fin_cases i
    · change (1-2*q)*((1-2*q)*v 0 - 2*s*v 1) - 2*s*(-(2*s*v 0 + (1-2*q)*v 1)) = v 0
      linear_combination 4*v 0*hs
    · change -(2*s*((1-2*q)*v 0 - 2*s*v 1) + (1-2*q)*(-(2*s*v 0 + (1-2*q)*v 1))) = v 1
      linear_combination 4*v 1*hs
    · rfl
  · have e (x : Vel) : spinPlane q x = x := by rw [spinPlane,dif_neg h]; rfl
    rw [e,e]
    ext i
    fin_cases i
    · rfl
    · change -(-v 1) = v 1
      ring
    · rfl

theorem fold_fold (v : Vel) : fold (fold v) = v := by
  ext i
  fin_cases i
  · rfl
  · change -(-v 1) = v 1
    ring
  · rfl

theorem inverse_spin : ∃ s : Frame, ∀ r : Spin, (toRot r)⁻¹ = toRot (r.1,r.2 * s) := by
  obtain ⟨s,hs⟩ := frame_surj (fold.toLinearIsometryEquiv rfl)
  have hs' (v : Vel) : frameAction s v = fold v := by rw [hs]; rfl
  have hi (v : Vel) : frameAction s⁻¹ v = fold v := by
    have := frame_inv s (fold v)
    rwa [hs',fold_fold] at this
  refine ⟨s,fun r => inv_eq_of_mul_eq_one_left (rot_ext fun v => ?_)⟩
  rw [rotate_mul,rotate_one,toRot_apply,toRot_apply,spin_apply,spin_apply,mul_inv_rev,frame_mul,frame_mul,frame_inv,hs',hi,
    fold_spin,← frame_mul,mul_inv_cancel,frame_one]

theorem conjugate_spin (S : Rotation) : ∃ a : Frame, ∀ r : Spin, S⁻¹ * toRot r * S = toRot (r.1,a * r.2) := by
  let L : Vel →ₗᵢ[ℝ] Vel := ⟨Matrix.toEuclideanLin (S⁻¹).1,rotate_norm S⁻¹⟩
  obtain ⟨a,ha⟩ := frame_surj (L.toLinearIsometryEquiv rfl)
  have ha' (v : Vel) : frameAction a v = rotate S⁻¹ v := by rw [ha]; rfl
  refine ⟨a,fun r => rot_ext fun v => ?_⟩
  have h := spin_conjugation a r.2 r.1 (rotate S v)
  have hv : frameAction a (rotate S v) = v := by rw [ha',← rotate_mul,inv_mul_cancel,rotate_one]
  rw [hv] at h
  rw [rotate_mul,rotate_mul,toRot_apply,toRot_apply,h,ha']

/-! ### The lemma -/

/-- The printed Lemma 2.1. -/
theorem angles_printed : lemAngles := by
  intro b₀ ha h0 e₀ hfin
  have hn (e : Direction) : ‖e.val‖ = 1 := mem_sphere_zero_iff_norm.mp e.property
  have hne (e : Direction) : e.val ≠ 0 := norm_ne_zero_iff.mp ((hn e).trans_ne one_ne_zero)
  let I := Ioo (0:ℝ) Real.pi
  let b := I.indicator b₀
  have hb (θ) (hθ : θ ∈ I) : b θ = b₀ θ := Set.indicator_of_mem hθ _
  have hbae (e : Direction) : ∀ᵐ σ ∂sphereLaw, b (angle e σ) = b₀ (angle e σ) := by
    filter_upwards [angle_regular (hne e)] with σ hσ
    exact hb _ hσ.1
  have hbm : Measurable b := by
    refine measurable_of_restrict_of_restrict_compl (s := I) measurableSet_Ioo ?_ ?_
    · have h : Antitone (I.domRestrict b) := by
        intro x y h
        change b y ≤ b x
        rw [hb _ y.property,hb _ x.property]
        exact ha x.property y.property h
      exact h.measurable
    · have h : Iᶜ.domRestrict b = fun _ => 0 := by
        funext x
        exact Set.indicator_of_notMem x.property _
      rw [h]
      exact measurable_const
  have hb0 (θ) : 0 ≤ b θ := by
    by_cases hθ : θ ∈ I
    · rw [hb _ hθ]; exact h0 _ hθ
    · exact le_of_eq (Set.indicator_of_notMem hθ b₀).symm
  have hmom : (∫⁻ σ, ENNReal.ofReal (b₀ (angle e₀ σ) * angle e₀ σ ^ 2) ∂sphereLaw) = angularMoment b 2 := by
    have h₁ := Graze.sphere_angle (g := fun θ => b θ * θ^2) (hbm.mul (measurable_id.pow_const 2))
      (fun θ => mul_nonneg (hb0 θ) (sq_nonneg θ)) (hne e₀)
    refine (lintegral_congr_ae ?_).trans (h₁.trans (setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_))
    · filter_upwards [hbae e₀] with σ hσ
      rw [hσ]
    · simp only [Real.rpow_two]
  have hB : BaseAngular b := by
    refine ⟨hbm,hb0,fun x hx y hy h => ?_,by rw [← hmom]; exact hfin⟩
    rw [hb _ hx,hb _ hy]
    exact ha hx hy h
  obtain ⟨μ,hm⟩ := hB.mixture
  letI := hm.finite
  have hq : ∀ᵐ r ∂spinLaw μ, r.1 ∈ Ioo (0:ℝ) 1 := Measure.quasiMeasurePreserving_fst.ae hm.support
  have hangle : ∀ᵐ r ∂spinLaw μ, turnAngle (toRot r) = spinAngle r := by
    filter_upwards [hq] with r hr
    have h := spin_trace r ⟨hr.1.le,hr.2.le⟩
    change Real.arccos (((matOf (spin r)).trace - 1)/2) = Real.arccos (1 - 2*r.1)
    rw [h]
    congr 1
    ring
  refine ⟨(spinLaw μ).map toRot,?_,fun e φ hφ => ?_,?_,fun S => ?_,?_⟩
  · have hsub : ({1} : Set Rotation) ⊆ {R | R.1.trace = 3} := by
      rintro R rfl
      change (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3
      simp [Matrix.trace_one]
    refine measure_mono_null hsub ?_
    have hset : MeasurableSet {R : Rotation | R.1.trace = 3} := trace_meas (measurableSet_singleton 3)
    rw [Measure.map_apply toRot_meas hset]
    refine measure_mono_null (t := {r : Spin | ¬ r.1 ∈ Ioo (0:ℝ) 1}) (fun r hr hr' => ?_) hq
    have h := spin_trace r ⟨hr'.1.le,hr'.2.le⟩
    have h' : (matOf (spin r)).trace = 3 := hr
    linarith [hr'.1]
  · have hrot : Measurable (fun R : Rotation => rotateDir R e) := by
      refine Measurable.subtype_mk ?_
      have h (i j : Fin 3) : Measurable (fun R : Rotation => R.1 i j) := measurable_subtype_coe.eval_matrix
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
      change Measurable fun R : Rotation => ∑ j, R.1 i j * e.val j
      exact Finset.measurable_sum _ fun j _ => (h i j).mul_const _
    have hφr : Measurable (fun R : Rotation => φ (rotateDir R e)) := hφ.comp hrot
    rw [lintegral_map hφr toRot_meas]
    have h := hm.law (hn e) (G := fun v => φ (unitDir v)) (hφ.comp unitDir_meas)
    have h₁ : (∫⁻ r, φ (rotateDir (toRot r) e) ∂spinLaw μ) = ∫⁻ r, φ (unitDir (spin r e.val)) ∂spinLaw μ := by
      refine lintegral_congr fun r => congrArg φ ?_
      rw [← unitDir_id (rotateDir (toRot r) e)]
      exact congrArg unitDir (toRot_apply r e.val)
    rw [h₁,h]
    refine lintegral_congr_ae ?_
    filter_upwards [hbae e] with σ hσ
    rw [hσ,unitDir_id]
  · obtain ⟨s,hs⟩ := inverse_spin
    rw [Measure.map_map rotInv_meas toRot_meas]
    have e : ((fun R : Rotation => R⁻¹) ∘ toRot) = toRot ∘ fun r : Spin => (r.1,r.2 * s) := funext hs
    have hp := spin_symmetry (μ := μ) (haar_right s)
    rw [e,← Measure.map_map toRot_meas hp.measurable,hp.map_eq]
  · obtain ⟨a,hs⟩ := conjugate_spin S
    have hc : Measurable (fun R : Rotation => S⁻¹ * R * S) :=
      rotMul_meas.comp ((rotMul_meas.comp (measurable_const.prodMk measurable_id)).prodMk measurable_const)
    rw [Measure.map_map hc toRot_meas]
    have e : ((fun R : Rotation => S⁻¹ * R * S) ∘ toRot) = toRot ∘ fun r : Spin => (r.1,a * r.2) := funext hs
    have hp := spin_symmetry (μ := μ) (haar_left a)
    rw [e,← Measure.map_map toRot_meas hp.measurable,hp.map_eq]
  · have ht : Measurable (fun R : Rotation => ENNReal.ofReal (turnAngle R ^ 2)) :=
      ((Real.measurable_arccos.comp ((trace_meas.sub_const 1).div_const 2)).pow_const 2).ennreal_ofReal
    rw [lintegral_map ht toRot_meas,hmom]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hm.moment
    filter_upwards [hangle] with r hr
    rw [hr]

end Kinetic.Printed
end
