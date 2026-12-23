-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Setup
public import ReverseSquareKnapp.Energy.GaussKernel.Calculus

/-!
# The Gaussian exponent as a function of finitely many variables

The exponent of the Gaussian weight is a fixed smooth function of the height, the Hessian form of `f`,
the differential of `f` and `W`. These variables stay in a compact set.
-/

@[expose] public section

namespace ReverseSquareKnapp.GaussKer

open Set Filter Topology Matrix
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ}

/-- The variables: height, Hessian form, differential, and `W`. -/
abbrev OuterVar (d : ℕ) : Type :=
  ℝ × (Space d →L[ℝ] Space d →L[ℝ] ℝ) × (Space d →L[ℝ] ℝ) × CSpace d

/-- The matrix of a bilinear form. -/
noncomputable def matOf (B : Space d →L[ℝ] Space d →L[ℝ] ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- The real part of `W - ∇f`. -/
noncomputable def outerRe (p : OuterVar d) (i : Fin d) : ℝ :=
  (p.2.2.2 i).re - p.2.2.1 (EuclideanSpace.single i 1)

/-- The imaginary part of `W - ∇f`. -/
def outerIm (p : OuterVar d) (i : Fin d) : ℝ := (p.2.2.2 i).im

/-- The exponent `(κ/2) y* H⁻¹ y` with `y = W - ∇f`. -/
noncomputable def outerForm (p : OuterVar d) : ℝ :=
  p.1 / 2 * ∑ i, ∑ j, (matOf p.2.1)⁻¹ i j *
    (outerRe p i * outerRe p j + outerIm p i * outerIm p j)

theorem apply_matOf (B : Space d →L[ℝ] Space d →L[ℝ] ℝ) (x : Fin d → ℝ) :
    B (WithLp.toLp 2 x) (WithLp.toLp 2 x) = ∑ i, ∑ j, x i * x j * matOf B i j := by
  have hx : (WithLp.toLp 2 x : Space d) = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, matOf, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A coercive form has an invertible matrix. -/
theorem det_matOf_ne_zero {B : Space d →L[ℝ] Space d →L[ℝ] ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hB : ∀ w, c₀ * ‖w‖ ^ 2 ≤ B w w) : (matOf B).det ≠ 0 := by
  intro h
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have h1 : B (WithLp.toLp 2 x) (WithLp.toLp 2 x) = 0 := by
    rw [apply_matOf]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h2 := congrFun hx i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h2
    calc ∑ j, x i * x j * matOf B i j = x i * ∑ j, matOf B i j * x j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [h2, mul_zero]
  have h3 := hB (WithLp.toLp 2 x)
  rw [h1] at h3
  have h4 : ‖(WithLp.toLp 2 x : Space d)‖ ^ 2 ≤ 0 := by
    by_contra h5
    push Not at h5
    have := mul_pos hc₀ h5
    linarith
  have h5 : (WithLp.toLp 2 x : Space d) = 0 := by
    rw [← norm_eq_zero]
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h4 (sq_nonneg _))
  apply hx0
  ext i
  have := congrArg (fun v : Space d => v i) h5
  simpa using this

/-- The inverse of the matrix of a coercive form is nonnegative. -/
theorem inv_form_nonneg {B : Space d →L[ℝ] Space d →L[ℝ] ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hB : ∀ w, c₀ * ‖w‖ ^ 2 ≤ B w w) (a : Fin d → ℝ) :
    0 ≤ ∑ i, ∑ j, (matOf B)⁻¹ i j * (a i * a j) := by
  set x := (matOf B)⁻¹ *ᵥ a with hx
  have hdet : IsUnit (matOf B).det := (det_matOf_ne_zero hc₀ hB).isUnit
  have hMx : matOf B *ᵥ x = a := by
    rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h1 : ∑ i, ∑ j, (matOf B)⁻¹ i j * (a i * a j) = ∑ i, a i * x i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, a i * x i = B (WithLp.toLp 2 x) (WithLp.toLp 2 x) := by
    rw [apply_matOf]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← hMx]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2]
  exact (mul_nonneg hc₀.le (sq_nonneg _)).trans (hB _)

theorem outerForm_nonneg {p : OuterVar d} {c₀ : ℝ} (hc₀ : 0 < c₀) (hp : 0 ≤ p.1)
    (hB : ∀ w, c₀ * ‖w‖ ^ 2 ≤ p.2.1 w w) : 0 ≤ outerForm p := by
  refine mul_nonneg (by linarith) ?_
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_nonneg (inv_form_nonneg hc₀ hB _) (inv_form_nonneg hc₀ hB _)

theorem outerForm_smul (κ : ℝ) (B : Space d →L[ℝ] Space d →L[ℝ] ℝ) (l : Space d →L[ℝ] ℝ)
    (W : CSpace d) (t : ℝ) :
    outerForm (κ, B, t • l, t • W) = t ^ 2 * outerForm (κ, B, l, W) := by
  simp only [outerForm, outerRe, outerIm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.smul_apply, Complex.smul_re, Complex.smul_im, _root_.smul_apply,
    smul_eq_mul]
  ring

/-! ### Smoothness -/

theorem contDiff_matOf (i j : Fin d) : ContDiff ℝ ∞ fun p : OuterVar d => matOf p.2.1 i j := by
  simp only [matOf, Matrix.of_apply]
  fun_prop

theorem contDiff_det {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : X → Matrix (Fin d) (Fin d) ℝ} (hM : ∀ i j, ContDiff ℝ ∞ fun x => M x i j) :
    ContDiff ℝ ∞ fun x => (M x).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hM _ _)

theorem contDiff_adjugate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : X → Matrix (Fin d) (Fin d) ℝ} (hM : ∀ i j, ContDiff ℝ ∞ fun x => M x i j)
    (i j : Fin d) : ContDiff ℝ ∞ fun x => (M x).adjugate i j := by
  simp only [Matrix.adjugate_apply]
  refine contDiff_det fun k l => ?_
  by_cases hk : k = j
  · subst hk
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simp only [Matrix.updateRow_ne hk]
    exact hM k l

/-- The open set of invertible forms. -/
def outerDom (d : ℕ) : Set (OuterVar d) := {p | (matOf p.2.1).det ≠ 0}

theorem isOpen_outerDom : IsOpen (outerDom d) :=
  isOpen_ne.preimage (contDiff_det contDiff_matOf).continuous

theorem contDiffOn_matOf_inv (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun p : OuterVar d => (matOf p.2.1)⁻¹ i j) (outerDom d) := by
  have h : ∀ p : OuterVar d, (matOf p.2.1)⁻¹ i j =
      ((matOf p.2.1).det)⁻¹ * (matOf p.2.1).adjugate i j := fun p => by
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  simp only [h]
  exact ((contDiff_det contDiff_matOf).contDiffOn.inv fun p hp => hp).mul
    (contDiff_adjugate contDiff_matOf i j).contDiffOn

theorem contDiff_outerRe (i : Fin d) : ContDiff ℝ ∞ fun p : OuterVar d => outerRe p i := by
  have h1 : ContDiff ℝ ∞ fun p : OuterVar d => (p.2.2.2 i).re :=
    Complex.reCLM.contDiff.comp
      (((EuclideanSpace.proj i : CSpace d →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  have h2 : ContDiff ℝ ∞ fun p : OuterVar d => p.2.2.1 (EuclideanSpace.single i 1) := by
    fun_prop
  exact h1.sub h2

theorem contDiff_outerIm (i : Fin d) : ContDiff ℝ ∞ fun p : OuterVar d => outerIm p i :=
  Complex.imCLM.contDiff.comp
    (((EuclideanSpace.proj i : CSpace d →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))

theorem contDiffOn_outerForm : ContDiffOn ℝ ∞ (outerForm (d := d)) (outerDom d) := by
  refine (contDiff_fst.div_const 2).contDiffOn.mul ?_
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  exact (contDiffOn_matOf_inv i j).mul (((contDiff_outerRe i).mul (contDiff_outerRe j)).add
    ((contDiff_outerIm i).mul (contDiff_outerIm j))).contDiffOn

/-! ### The compact set -/

/-- The compact set in which the variables stay. -/
def outerSet (d : ℕ) (a b c₀ B₁ B₂ : ℝ) : Set (OuterVar d) :=
  {p | p ∈ Icc a b ×ˢ Metric.closedBall 0 B₂ ×ˢ Metric.closedBall 0 B₁ ×ˢ Metric.closedBall 0 2 ∧
    ∀ w, c₀ * ‖w‖ ^ 2 ≤ p.2.1 w w}

theorem isCompact_outerSet (a b c₀ B₁ B₂ : ℝ) : IsCompact (outerSet d a b c₀ B₁ B₂) := by
  have : ProperSpace (Space d →L[ℝ] Space d →L[ℝ] ℝ) :=
    FiniteDimensional.proper_real (Space d →L[ℝ] Space d →L[ℝ] ℝ)
  have : ProperSpace (Space d →L[ℝ] ℝ) := FiniteDimensional.proper_real (Space d →L[ℝ] ℝ)
  have : ProperSpace (CSpace d) := FiniteDimensional.proper_real (CSpace d)
  have h1 : IsCompact (Icc a b ×ˢ Metric.closedBall (0 : Space d →L[ℝ] Space d →L[ℝ] ℝ) B₂ ×ˢ
      Metric.closedBall (0 : Space d →L[ℝ] ℝ) B₁ ×ˢ Metric.closedBall (0 : CSpace d) 2) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  refine h1.inter_right (t := {p : OuterVar d | ∀ w, c₀ * ‖w‖ ^ 2 ≤ p.2.1 w w}) ?_
  rw [ofPred_forall]
  refine isClosed_iInter fun w => isClosed_le continuous_const ?_
  fun_prop

theorem outerSet_subset {a b c₀ B₁ B₂ : ℝ} (hc₀ : 0 < c₀) :
    outerSet d a b c₀ B₁ B₂ ⊆ outerDom d := fun _ hp => det_matOf_ne_zero hc₀ hp.2

/-! ### The Gaussian weight -/

/-- The variables of a chart at height `κ` and slope `v`. -/
noncomputable def outerPoint (f : Space d → ℝ) (W : CSpace d) (κ : ℝ) (v : Space d) : OuterVar d :=
  (κ, fderiv ℝ (fderiv ℝ f) v, fderiv ℝ f v, W)

theorem hessMat_eq (f : Space d → ℝ) (v : Space d) :
    hessMat f v = matOf (fderiv ℝ (fderiv ℝ f) v) := by
  ext i j
  simp [hessMat, matOf, iteratedFDeriv_two_apply]

theorem gradient_apply (f : Space d → ℝ) (v : Space d) (i : Fin d) :
    gradient f v i = fderiv ℝ f v (EuclideanSpace.single i 1) := by
  have h := inner_gradient_left (𝕜 := ℝ) (f := f) (x := v) (y := EuclideanSpace.single i 1)
  rw [← h, EuclideanSpace.inner_single_right]
  simp

theorem invForm_eq (f : Space d → ℝ) (W : CSpace d) (κ : ℝ) (v : Space d) :
    κ / 2 * invForm f v (W - toC (gradient f v)) = outerForm (outerPoint f W κ v) := by
  unfold invForm outerForm
  congr 1
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∀ i, (W - toC (gradient f v)) i =
      (outerRe (outerPoint f W κ v) i : ℂ) + outerIm (outerPoint f W κ v) i * Complex.I := by
    intro i
    apply Complex.ext <;> simp [toC, outerRe, outerIm, outerPoint, gradient_apply]
  rw [h i, h j, hessMat_eq]
  simp [outerPoint]
  ring

end ReverseSquareKnapp.GaussKer
