-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.FiberAlgebra

/-! # The change of variables `(X, W, Q) ↦ (X, τ W, τ g(W) + b Q)` for measurable `g` -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

namespace FiberAlg

/-! ### Shears and block scalings of `ℝ^ι` -/

/-- Adding to some coordinates a measurable function of the other coordinates preserves volume. -/
theorem measurePreserving_shear_fiberVolume {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    {g : (ι → ℝ) → ι → ℝ} (hg : Measurable g) (h0 : ∀ y i, p i → g y i = 0)
    (hdep : ∀ y y', (∀ i, p i → y i = y' i) → g y = g y') :
    MeasurePreserving (fun y : ι → ℝ => y + g y) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p
  have he : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piEquivPiSubtypeProd (fun _ : ι => ℝ) p
  let g' : ({i // p i} → ℝ) → {i // ¬p i} → ℝ := fun a i => g (e.symm (a, 0)) i
  have hg' : Measurable g' := by
    refine measurable_pi_iff.2 fun i => ?_
    exact (measurable_pi_apply (i : ι)).comp
      (hg.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const)))
  have h1 : MeasurePreserving (fun q : ({i // p i} → ℝ) × ({i // ¬p i} → ℝ) =>
      (q.1, q.2 + g' q.1)) (volume.prod volume) (volume.prod volume) := by
    refine (MeasurePreserving.id volume).skew_product (g := fun a b => b + g' a) ?_ ?_
    · exact measurable_snd.add (hg'.comp measurable_fst)
    · exact Eventually.of_forall fun a => (measurePreserving_add_right volume (g' a)).map_eq
  have h2 := (he.symm e).comp (h1.comp he)
  convert h2 using 1
  funext y i
  by_cases hi : p i
  · simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hi, h0 y i hi]
  · have h3 : g y = g (e.symm ((e y).1, 0)) := by
      refine hdep _ _ fun j hj => ?_
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hj]
    simp only [Pi.add_apply, h3]
    simp [e, g', MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hi]

/-- Multiplication by a complex number on the last two of three real coordinates. -/
def rotBlock (c : ℂ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, c.re, -c.im; 0, c.im, c.re]

lemma det_rotBlock (c : ℂ) : (rotBlock c).det = ‖c‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Matrix.det_fin_three]
  simp [rotBlock]

/-- The block matrix with the blocks `rotBlock (c i)`. -/
def rotMat {n : ℕ} (c : Fin n → ℂ) : Matrix (Fin n × Fin 3) (Fin n × Fin 3) ℝ :=
  (Matrix.blockDiagonal fun i => rotBlock (c i)).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)

lemma det_rotMat {n : ℕ} (c : Fin n → ℂ) : (rotMat c).det = ∏ i, ‖c i‖ ^ 2 := by
  rw [rotMat, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  simp only [det_rotBlock]

lemma toLin'_rotMat {n : ℕ} (c : Fin n → ℂ) (y : Fin n × Fin 3 → ℝ) (i : Fin n) (α : Fin 3) :
    Matrix.toLin' (rotMat c) y (i, α) = ∑ β, rotBlock (c i) α β * y (i, β) := by
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [rotMat, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Matrix.blockDiagonal_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · simp

/-! ### The map on the slots -/

variable {d : ℕ}

/-- The first `d` auxiliary coordinates. -/
def slopePart (Y : Slot (d + 1)) : CSpace d := WithLp.toLp 2 fun j => auxPart Y j.castSucc

/-- The point with real coordinates `X` and auxiliary coordinates `P`. -/
def mkSlot {n : ℕ} (X : Fin n → ℝ) (P : Fin n → ℂ) : Slot n :=
  WithLp.toLp 2 fun p => ![X p.1, (P p.1).re, (P p.1).im] p.2

/-- The map `(X, W, Q) ↦ (X, τ W, τ g(W) + b Q)`. -/
noncomputable def fibMap (τ : ℂ) (b : ℝ) (g : CSpace d → ℂ) (Y : Slot (d + 1)) : Slot (d + 1) :=
  mkSlot (fun i => Y (i, 0)) (Fin.snoc (α := fun _ => ℂ) (fun j => τ * slopePart Y j)
    (τ * g (slopePart Y) + (b : ℂ) * auxPart Y (Fin.last d)))

@[simp] lemma posPart_mkSlot {n : ℕ} (X : Fin n → ℝ) (P : Fin n → ℂ) (i : Fin n) :
    posPart (mkSlot X P) i = X i := by
  simp [posPart, mkSlot]

@[simp] lemma auxPart_mkSlot {n : ℕ} (X : Fin n → ℝ) (P : Fin n → ℂ) :
    auxPart (mkSlot X P) = P := by
  funext i
  apply Complex.ext <;> simp [auxPart, mkSlot]

lemma slot_ext {n : ℕ} {Y Y' : Slot n} (h : posPart Y = posPart Y') (h' : auxPart Y = auxPart Y') :
    Y = Y' := by
  ext ⟨i, α⟩
  have h1 : Y (i, 0) = Y' (i, 0) := congrFun (congrArg WithLp.ofLp h) i
  have h2 := congrFun h' i
  have h3 : Y (i, 1) = Y' (i, 1) := congrArg Complex.re h2
  have h4 : Y (i, 2) = Y' (i, 2) := congrArg Complex.im h2
  fin_cases α
  · exact h1
  · exact h3
  · exact h4

@[simp] lemma posPart_fibMap (τ : ℂ) (b : ℝ) (g : CSpace d → ℂ) (Y : Slot (d + 1)) :
    posPart (fibMap τ b g Y) = posPart Y := by
  ext i
  rw [fibMap, posPart_mkSlot]
  rfl

@[simp] lemma auxPart_fibMap_castSucc (τ : ℂ) (b : ℝ) (g : CSpace d → ℂ) (Y : Slot (d + 1))
    (j : Fin d) : auxPart (fibMap τ b g Y) j.castSucc = τ * auxPart Y j.castSucc := by
  rw [fibMap, auxPart_mkSlot, Fin.snoc_castSucc]
  rfl

@[simp] lemma auxPart_fibMap_last (τ : ℂ) (b : ℝ) (g : CSpace d → ℂ) (Y : Slot (d + 1)) :
    auxPart (fibMap τ b g Y) (Fin.last d) =
      τ * g (slopePart Y) + (b : ℂ) * auxPart Y (Fin.last d) := by
  rw [fibMap, auxPart_mkSlot, Fin.snoc_last]

lemma slopePart_fibMap (τ : ℂ) (b : ℝ) (g : CSpace d → ℂ) (Y : Slot (d + 1)) :
    slopePart (fibMap τ b g Y) = τ • slopePart Y := by
  ext j
  simp [slopePart]

/-- The inverse is a map of the same kind. -/
lemma fibMap_leftInverse {τ : ℂ} (hτ : τ ≠ 0) {b : ℝ} (hb : b ≠ 0) (g : CSpace d → ℂ) :
    Function.LeftInverse (fibMap τ⁻¹ b⁻¹ fun P => -(τ ^ 2 / b * g (τ⁻¹ • P))) (fibMap τ b g) := by
  intro Y
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  refine slot_ext (by simp) (funext fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [auxPart_fibMap_last, auxPart_fibMap_last, slopePart_fibMap, smul_smul, inv_mul_cancel₀ hτ,
      one_smul]
    push_cast
    field_simp
    ring
  · rw [auxPart_fibMap_castSucc, auxPart_fibMap_castSucc, inv_mul_cancel_left₀ hτ]

lemma fibMap_rightInverse {τ : ℂ} (hτ : τ ≠ 0) {b : ℝ} (hb : b ≠ 0) (g : CSpace d → ℂ) :
    Function.RightInverse (fibMap τ⁻¹ b⁻¹ fun P => -(τ ^ 2 / b * g (τ⁻¹ • P))) (fibMap τ b g) := by
  intro Y
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  refine slot_ext (by simp) (funext fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [auxPart_fibMap_last, auxPart_fibMap_last, slopePart_fibMap]
    push_cast
    field_simp
    ring
  · rw [auxPart_fibMap_castSucc, auxPart_fibMap_castSucc, mul_inv_cancel_left₀ hτ]

lemma continuous_slopePart : Continuous (slopePart : Slot (d + 1) → CSpace d) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j => (continuous_apply j.castSucc).comp continuous_auxPart_fiberAlgebra)

lemma measurable_mkSlot {α : Type*} [MeasurableSpace α] {n : ℕ} {X : α → Fin n → ℝ}
    {P : α → Fin n → ℂ} (hX : ∀ i, Measurable fun a => X a i)
    (hP : ∀ i, Measurable fun a => P a i) :
    Measurable fun a => mkSlot (X a) (P a) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 ?_)
  rintro ⟨i, α⟩
  fin_cases α
  · exact hX i
  · exact Complex.measurable_re.comp (hP i)
  · exact Complex.measurable_im.comp (hP i)

lemma measurable_fibMap (τ : ℂ) (b : ℝ) {g : CSpace d → ℂ} (hg : Measurable g) :
    Measurable (fibMap τ b g) := by
  have h1 : ∀ i, Measurable fun Y : Slot (d + 1) => auxPart Y i := fun i =>
    ((continuous_apply i).comp continuous_auxPart_fiberAlgebra).measurable
  refine measurable_mkSlot (fun i => ?_) fun i => ?_
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (i, (0 : Fin 3))).continuous.measurable
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact ((hg.comp continuous_slopePart.measurable).const_mul τ).add ((h1 _).const_mul _)
    · simp only [Fin.snoc_castSucc]
      exact (h1 j.castSucc).const_mul τ

lemma measurable_inv_aux {g : CSpace d → ℂ} (hg : Measurable g) (c a : ℂ) :
    Measurable fun P : CSpace d => -(c * g (a • P)) := by
  have h1 : Measurable fun P : CSpace d => g (a • P) :=
    hg.comp (continuous_const_smul a).measurable
  exact (h1.const_mul c).neg

lemma measurable_fibMap_inv (τ : ℂ) (b : ℝ) {g : CSpace d → ℂ} (hg : Measurable g) :
    Measurable (fibMap τ⁻¹ b⁻¹ fun P => -(τ ^ 2 / b * g (τ⁻¹ • P))) :=
  measurable_fibMap τ⁻¹ b⁻¹ (measurable_inv_aux hg (τ ^ 2 / b) τ⁻¹)

/-- The map as a measurable equivalence. -/
noncomputable def fibEquiv {τ : ℂ} (hτ : τ ≠ 0) {b : ℝ} (hb : b ≠ 0) {g : CSpace d → ℂ}
    (hg : Measurable g) : Slot (d + 1) ≃ᵐ Slot (d + 1) where
  toFun := fibMap τ b g
  invFun := fibMap τ⁻¹ b⁻¹ fun P => -(τ ^ 2 / b * g (τ⁻¹ • P))
  left_inv := fibMap_leftInverse hτ hb g
  right_inv := fibMap_rightInverse hτ hb g
  measurable_toFun := measurable_fibMap τ b hg
  measurable_invFun := measurable_fibMap_inv τ b hg

/-- The shear part, in coordinates. -/
noncomputable def shearFn (τ : ℂ) (b : ℝ) (g : CSpace d → ℂ) (y : Fin (d + 1) × Fin 3 → ℝ) :
    Fin (d + 1) × Fin 3 → ℝ := fun p =>
  if p.1 = Fin.last d then
    ![0, (τ * g (slopePart (WithLp.toLp 2 y)) / b).re, (τ * g (slopePart (WithLp.toLp 2 y)) / b).im]
      p.2
  else 0

lemma measurePreserving_shearFn (τ : ℂ) (b : ℝ) {g : CSpace d → ℂ} (hg : Measurable g) :
    MeasurePreserving (fun y : Fin (d + 1) × Fin 3 → ℝ => y + shearFn τ b g y) := by
  refine measurePreserving_shear_fiberVolume
    (fun p : Fin (d + 1) × Fin 3 => p.1 ≠ Fin.last d) ?_ ?_ ?_
  · have h1 : Measurable fun y : Fin (d + 1) × Fin 3 → ℝ =>
        τ * g (slopePart (WithLp.toLp 2 y)) / b :=
      ((hg.comp (continuous_slopePart.measurable.comp
        (PiLp.continuous_toLp 2 _).measurable)).const_mul τ).div_const _
    refine measurable_pi_iff.2 ?_
    rintro ⟨i, α⟩
    by_cases hi : i = Fin.last d
    · simp only [shearFn, hi, ite_true]
      fin_cases α
      · exact measurable_const
      · exact Complex.measurable_re.comp h1
      · exact Complex.measurable_im.comp h1
    · simp only [shearFn, hi, ite_false]
      exact measurable_const
  · rintro y ⟨i, α⟩ hi
    exact ite_eq_right hi
  · intro y y' h
    have h1 : slopePart (WithLp.toLp 2 y : Slot (d + 1)) = slopePart (WithLp.toLp 2 y') := by
      ext j
      apply Complex.ext
      · exact h (j.castSucc, 1) (Fin.castSucc_ne_last j)
      · exact h (j.castSucc, 2) (Fin.castSucc_ne_last j)
    unfold shearFn
    rw [h1]

/-- The scaling factors `τ, …, τ, b`. -/
noncomputable def scaleVec (d : ℕ) (τ : ℂ) (b : ℝ) : Fin (d + 1) → ℂ :=
  Fin.snoc (α := fun _ => ℂ) (fun _ => τ) (b : ℂ)

lemma prod_scaleVec (τ : ℂ) (b : ℝ) :
    ∏ i, ‖scaleVec d τ b i‖ ^ 2 = ‖τ‖ ^ (2 * d) * b ^ 2 := by
  rw [Fin.prod_univ_castSucc]
  simp [scaleVec, pow_mul]

lemma fibMap_eq (τ : ℂ) {b : ℝ} (hb : b ≠ 0) (g : CSpace d → ℂ) :
    fibMap τ b g = (WithLp.toLp 2 : (Fin (d + 1) × Fin 3 → ℝ) → Slot (d + 1)) ∘
      (Matrix.toLin' (rotMat (scaleVec d τ b))) ∘ (fun y => y + shearFn τ b g y) ∘ WithLp.ofLp := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  funext Y
  have h1 : τ * g (slopePart Y) + (b : ℂ) * auxPart Y (Fin.last d) =
      (b : ℂ) * (auxPart Y (Fin.last d) + τ * g (slopePart Y) / b) := by
    field_simp
    ring
  ext ⟨i, α⟩
  rw [Function.comp_apply, Function.comp_apply]
  change _ = Matrix.toLin' (rotMat (scaleVec d τ b)) _ (i, α)
  rw [toLin'_rotMat, Fin.sum_univ_three, fibMap, h1, mkSlot]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · fin_cases α <;>
      simp [rotBlock, scaleVec, shearFn, auxPart]
  · fin_cases α <;>
      simp [rotBlock, scaleVec, shearFn, slopePart, auxPart, Fin.castSucc_ne_last, sub_eq_add_neg,
        add_comm]

/-- The change of variables. -/
theorem map_fibMap {τ : ℂ} (hτ : τ ≠ 0) {b : ℝ} (hb : b ≠ 0) {g : CSpace d → ℂ}
    (hg : Measurable g) :
    Measure.map (fibMap τ b g) volume =
      ENNReal.ofReal ((‖τ‖ ^ (2 * d) * b ^ 2)⁻¹) • (volume : Measure (Slot (d + 1))) := by
  have h1 : 0 < ‖τ‖ ^ (2 * d) * b ^ 2 := by positivity
  have hdet : (rotMat (scaleVec d τ b)).det = ‖τ‖ ^ (2 * d) * b ^ 2 := by
    rw [det_rotMat, prod_scaleVec]
  have h2 := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := rotMat (scaleVec d τ b))
    (by rw [hdet]; exact h1.ne')
  rw [hdet, abs_of_pos (inv_pos.2 h1)] at h2
  have h3 := (measurePreserving_shearFn τ b hg).comp
    (PiLp.volume_preserving_ofLp (Fin (d + 1) × Fin 3))
  have hlin : Measurable (Matrix.toLin' (rotMat (scaleVec d τ b))) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hto := PiLp.volume_preserving_toLp (Fin (d + 1) × Fin 3)
  rw [fibMap_eq τ hb g, ← Measure.map_map hto.measurable (hlin.comp h3.measurable),
    ← Measure.map_map hlin h3.measurable, h3.map_eq, h2, Measure.map_smul _ hto.aemeasurable,
    hto.map_eq]

/-- Volumes under the change of variables. -/
theorem volume_eq_fibMap {τ : ℂ} (hτ : τ ≠ 0) {b : ℝ} (hb : b ≠ 0) {g : CSpace d → ℂ}
    (hg : Measurable g) (s : Set (Slot (d + 1))) :
    volume s = ENNReal.ofReal (‖τ‖ ^ (2 * d) * b ^ 2) * volume (fibMap τ b g ⁻¹' s) := by
  have h1 : 0 < ‖τ‖ ^ (2 * d) * b ^ 2 := by positivity
  have h2 : Measure.map (fibMap τ b g) volume s = volume (fibMap τ b g ⁻¹' s) :=
    (fibEquiv hτ hb hg).map_apply s
  rw [← h2, map_fibMap hτ hb hg, Measure.smul_apply, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul h1.le, mul_inv_cancel₀ h1.ne', ENNReal.ofReal_one, one_mul]

/-- Integrals under the change of variables. -/
theorem setIntegral_eq_fibMap {τ : ℂ} (hτ : τ ≠ 0) {b : ℝ} (hb : b ≠ 0) {g : CSpace d → ℂ}
    (hg : Measurable g) (s : Set (Slot (d + 1))) (G : Slot (d + 1) → ℝ) :
    ∫ Y in s, G Y =
      ‖τ‖ ^ (2 * d) * b ^ 2 * ∫ Y in fibMap τ b g ⁻¹' s, G (fibMap τ b g Y) := by
  have h1 : 0 < ‖τ‖ ^ (2 * d) * b ^ 2 := by positivity
  have h2 : ∫ Y in s, G Y ∂(Measure.map (fibMap τ b g) volume) =
      ∫ Y in fibMap τ b g ⁻¹' s, G (fibMap τ b g Y) :=
    (fibEquiv hτ hb hg).measurableEmbedding.setIntegral_map G s
  rw [← h2, map_fibMap hτ hb hg, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.2 h1).le, smul_eq_mul, mul_inv_cancel_left₀ h1.ne']

end FiberAlg

end ReverseSquareKnapp
