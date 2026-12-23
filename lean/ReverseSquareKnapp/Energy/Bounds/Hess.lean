-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Setup

/-! # The Hessian and the gradient of a chart: two-sided bounds -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

namespace BoundsAux

lemma euclidean_eq_sum_single (z : Space d) : z = ∑ i, z i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

lemma hess_form_eq (f : Space d → ℝ) (v z : Space d) :
    iteratedFDeriv ℝ 2 f v ![z, z] = ⇑z ⬝ᵥ hessMat f v *ᵥ ⇑z := by
  have h1 : ∀ x y : Space d, iteratedFDeriv ℝ 2 f v ![x, y] = fderiv ℝ (fderiv ℝ f) v x y := by
    intro x y
    rw [iteratedFDeriv_two_apply]
    rfl
  simp only [dotProduct, Matrix.mulVec, hessMat, h1, Finset.mul_sum]
  conv_lhs => rw [euclidean_eq_sum_single z]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

section chart

variable {P : Params} {f : Space d → ℝ} {L : CSpace d → ℂ} {v : Space d}

lemma C_nonneg (hP : P.Valid) (hf : IsChart P f L) (k : ℕ) : 0 ≤ P.C k :=
  (norm_nonneg _).trans (hf.bound k 0 (by simpa using hP.r₀_pos.le))

lemma abs_hessMat_le (hf : IsChart P f L) (hv : ‖v‖ ≤ P.r₀) (i j : Fin d) :
    |hessMat f v i j| ≤ P.C 2 := by
  have h := (iteratedFDeriv ℝ 2 f v).le_opNorm
    ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
  have h1 : ∀ k : Fin d, ‖(EuclideanSpace.single k 1 : Space d)‖ = 1 := fun k => by simp
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h1, mul_one] at h
  exact h.trans (hf.bound 2 v hv)

lemma sum_sq_mulVec_le (hf : IsChart P f L) (hv : ‖v‖ ≤ P.r₀) (z : Fin d → ℝ) :
    ∑ i, (hessMat f v *ᵥ z) i ^ 2 ≤ (d : ℝ) ^ 2 * P.C 2 ^ 2 * ∑ i, z i ^ 2 := by
  have h1 : ∀ i, (hessMat f v *ᵥ z) i ^ 2 ≤ d * P.C 2 ^ 2 * ∑ j, z j ^ 2 := by
    intro i
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (hessMat f v i) z).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine (Finset.sum_le_sum fun j _ => sq_le_sq' (abs_le.1 (abs_hessMat_le hf hv i j)).1
      (abs_le.1 (abs_hessMat_le hf hv i j)).2).trans ?_
    simp
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma le_hess_form (hf : IsChart P f L) (hv : ‖v‖ ≤ P.r₀) (z : Fin d → ℝ) :
    P.c₀ * ∑ i, z i ^ 2 ≤ z ⬝ᵥ hessMat f v *ᵥ z := by
  have h := hf.hessian v hv (WithLp.toLp 2 z)
  rw [hess_form_eq, EuclideanSpace.norm_sq_eq] at h
  simpa using h

lemma isUnit_hessMat (hP : P.Valid) (hf : IsChart P f L) (hv : ‖v‖ ≤ P.r₀) :
    IsUnit (hessMat f v) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin (hessMat f v))).2 fun z hz => ?_
  have h1 := le_hess_form hf hv z
  have h2 : hessMat f v *ᵥ z = 0 := hz
  rw [h2, dotProduct_zero] at h1
  have h3 : ∑ i, z i ^ 2 = 0 := le_antisymm (by nlinarith [hP.c₀_pos])
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  funext i
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h3 i (Finset.mem_univ i)
  simpa using h4

/-- The lower bound of the inverse Hessian. -/
noncomputable def invLow (d : ℕ) (P : Params) : ℝ := P.c₀ / (1 + (d : ℝ) ^ 2 * P.C 2 ^ 2)

lemma invLow_pos (d : ℕ) (hP : P.Valid) : 0 < invLow d P :=
  div_pos hP.c₀_pos (by positivity)

lemma le_inv_form (hP : P.Valid) (hf : IsChart P f L) (hv : ‖v‖ ≤ P.r₀) (a : Fin d → ℝ) :
    invLow d P * ∑ i, a i ^ 2 ≤ a ⬝ᵥ (hessMat f v)⁻¹ *ᵥ a := by
  set z := (hessMat f v)⁻¹ *ᵥ a with hz
  have h1 : hessMat f v *ᵥ z = a := by
    rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_hessMat hP hf hv)), Matrix.one_mulVec]
  have h2 := sum_sq_mulVec_le hf hv z
  have h3 := le_hess_form hf hv z
  rw [h1] at h2 h3
  rw [dotProduct_comm]
  refine le_trans ?_ h3
  have h4 : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [invLow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hP.c₀_pos.le, mul_nonneg hP.c₀_pos.le h4]

lemma le_invForm (hP : P.Valid) (hf : IsChart P f L) (hv : ‖v‖ ≤ P.r₀) (y : CSpace d) :
    invLow d P * ‖y‖ ^ 2 ≤ invForm f v y := by
  have h1 : invForm f v y = (fun i => (y i).re) ⬝ᵥ (hessMat f v)⁻¹ *ᵥ (fun i => (y i).re) +
      (fun i => (y i).im) ⬝ᵥ (hessMat f v)⁻¹ *ᵥ (fun i => (y i).im) := by
    simp only [invForm, dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp
    ring
  have h2 : ‖y‖ ^ 2 = ∑ i, (y i).re ^ 2 + ∑ i, (y i).im ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [h1, h2, mul_add]
  exact add_le_add (le_inv_form hP hf hv _) (le_inv_form hP hf hv _)

lemma invForm_nonneg (hP : P.Valid) (hf : IsChart P f L) (hv : ‖v‖ ≤ P.r₀) (y : CSpace d) :
    0 ≤ invForm f v y :=
  (mul_nonneg (invLow_pos d hP).le (sq_nonneg _)).trans (le_invForm hP hf hv y)

/-! ### The gradient -/

lemma gradient_sub (f : Space d → ℝ) (v w : Space d) :
    ‖gradient f v - gradient f w‖ = ‖fderiv ℝ f v - fderiv ℝ f w‖ := by
  rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]

lemma norm_fderiv_fderiv (f : Space d → ℝ) (v : Space d) :
    ‖fderiv ℝ (fderiv ℝ f) v‖ = ‖iteratedFDeriv ℝ 2 f v‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

lemma differentiable_fderiv (hf : IsChart P f L) : Differentiable ℝ (fderiv ℝ f) :=
  (hf.smooth.fderiv_right (m := 1) (by norm_cast)).differentiable (by norm_num)

lemma norm_gradient_sub_le (hf : IsChart P f L) {w : Space d} (hv : ‖v‖ ≤ P.r₀) (hw : ‖w‖ ≤ P.r₀) :
    ‖gradient f v - gradient f w‖ ≤ P.C 2 * ‖v - w‖ := by
  rw [gradient_sub]
  refine (convex_closedBall (0 : Space d) P.r₀).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x _ => differentiable_fderiv hf x) (fun x hx => ?_) (by simpa using hw) (by simpa using hv)
  rw [norm_fderiv_fderiv]
  exact hf.bound 2 x (by simpa using hx)

lemma le_norm_gradient_sub (hf : IsChart P f L) {w : Space d} (hv : ‖v‖ ≤ P.r₀) (hw : ‖w‖ ≤ P.r₀) :
    P.c₀ * ‖v - w‖ ≤ ‖gradient f v - gradient f w‖ := by
  set u : Space d := v - w with hu
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => fderiv ℝ f (w + s • u) u)
      (fderiv ℝ (fderiv ℝ f) (w + t • u) u u) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => w + s • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add w
    have h2 := (differentiable_fderiv hf (w + t • u)).hasFDerivAt.comp_hasDerivAt t h1
    simpa using h2.clm_apply (hasDerivAt_const t u)
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, ‖w + t • u‖ ≤ P.r₀ := by
    intro t ht
    have h1 := (convex_closedBall (0 : Space d) P.r₀).add_smul_sub_mem (x := w) (y := v)
      (by simpa using hw) (by simpa using hv) ht
    simpa using h1
  have h1 := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv (C := P.c₀ * ‖u‖ ^ 2)
    (f := fun s : ℝ => fderiv ℝ f (w + s • u) u)
    (fun t _ => (hline t).continuousAt.continuousWithinAt)
    (fun t _ => (hline t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hline t).deriv]
      have h2 := hf.hessian (w + t • u) (hball t (interior_subset ht)) u
      rw [iteratedFDeriv_two_apply] at h2
      exact h2) 0 (by simp) 1 (by simp) zero_le_one
  have h3 : w + (1 : ℝ) • u = v := by simp [hu]
  simp only [h3, zero_smul, add_zero, sub_zero, mul_one] at h1
  have h4 : fderiv ℝ f v u - fderiv ℝ f w u ≤ ‖gradient f v - gradient f w‖ * ‖u‖ := by
    rw [gradient_sub, ← _root_.sub_apply]
    exact (le_abs_self _).trans ((fderiv ℝ f v - fderiv ℝ f w).le_opNorm u)
  rcases (norm_nonneg u).eq_or_lt with h5 | h5
  · rw [← h5, mul_zero]
    exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ h5
    calc P.c₀ * ‖u‖ * ‖u‖ = P.c₀ * ‖u‖ ^ 2 := by ring
      _ ≤ _ := h1.trans h4

lemma norm_gradient_le (hP : P.Valid) (hf : IsChart P f L) (hv : ‖v‖ ≤ P.r₀) :
    ‖gradient f v‖ ≤ P.C 2 * ‖v‖ := by
  have h := norm_gradient_sub_le hf hv (w := 0) (by simpa using hP.r₀_pos.le)
  simpa [hf.gradient_zero] using h

end chart

end BoundsAux

end ReverseSquareKnapp
