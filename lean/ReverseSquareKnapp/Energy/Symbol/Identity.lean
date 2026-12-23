-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Defect
public import ReverseSquareKnapp.Energy.Symbol.Remainder

/-! # The cubic error as a sum of Taylor remainders

With `U = ∇f(v)` and `U' = ∇f(v')` the Legendre relation turns `E(v, v'; W)` into
`2 R₂(W, U') + R₁(W, U')(U - W)`, where `R₂` is the second order remainder of `L` at `U'` and `R₁`
the first order remainder of `∇L`. -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

-- needed for the norm on nested spaces of linear maps
set_option maxSynthPendingDepth 3

variable {d : ℕ}

/-- The inclusion `ℝᵈ ⊆ ℂᵈ` as a continuous linear map. -/
noncomputable def toCLSymbol (d : ℕ) : Space d →L[ℝ] CSpace d :=
  LinearMap.toContinuousLinearMap
    { toFun := toC
      map_add' := fun x y => by ext j; simp [toC]
      map_smul' := fun c x => by ext j; simp [toC] }

theorem toCLSymbol_apply (v : Space d) : toCLSymbol d v = toC v := rfl

theorem toC_sub_symbol (v w : Space d) : toC (v - w) = toC v - toC w := (toCLSymbol d).map_sub v w

theorem norm_toC_symbol (v : Space d) : ‖toC v‖ = ‖v‖ := by
  simp [EuclideanSpace.norm_eq, toC]

theorem bdot_add_symbol (v w z : CSpace d) : bdot v (w + z) = bdot v w + bdot v z := by
  simp [bdot, mul_add, Finset.sum_add_distrib]

theorem bdot_toC_toC_symbol (v w : Space d) : bdot (toC v) (toC w) = ((⟪v, w⟫ : ℝ) : ℂ) := by
  simp [bdot, toC, PiLp.inner_apply, mul_comm]

/-- `v ↦ bdot (toC v) z` as a continuous linear map. -/
noncomputable def bdotCLSymbol (z : CSpace d) : Space d →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => bdot (toC v) z
      map_add' := fun x y => by simp [bdot, toC, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [bdot, toC, Finset.mul_sum, mul_assoc] }

theorem bdotCLSymbol_apply (z : CSpace d) (v : Space d) : bdotCLSymbol z v = bdot (toC v) z := rfl

theorem gradient_apply_symbol (f : Space d → ℝ) (v : Space d) (i : Fin d) :
    gradient f v i = fderiv ℝ f v (EuclideanSpace.single i 1) := by
  have h1 : ⟪gradient f v, EuclideanSpace.single i (1 : ℝ)⟫ =
      fderiv ℝ f v (EuclideanSpace.single i 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [← h1, EuclideanSpace.inner_single_right]
  simp

/-- The gradient as a linear function of the derivative. -/
noncomputable def gradCLSymbol (d : ℕ) : (Space d →L[ℝ] ℝ) →L[ℝ] Space d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T => WithLp.toLp 2 fun i => T (EuclideanSpace.single i 1)
      map_add' := fun x y => by ext j; simp
      map_smul' := fun c x => by ext j; simp }

theorem gradient_eq_gradCLSymbol (f : Space d → ℝ) (v : Space d) :
    gradient f v = gradCLSymbol d (fderiv ℝ f v) := by
  ext i
  exact gradient_apply_symbol f v i

section Real

variable {f : Space d → ℝ}

theorem hasFDerivAt_gradient_symbol (hf : ContDiff ℝ ∞ f) (v : Space d) :
    HasFDerivAt (gradient f) (gradCLSymbol d ∘L fderiv ℝ (fderiv ℝ f) v) v := by
  have h1 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) v) v :=
    (((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) v).hasFDerivAt
  have h2 : gradient f = fun x => gradCLSymbol d (fderiv ℝ f x) :=
    funext fun x => gradient_eq_gradCLSymbol f x
  rw [h2]
  exact (gradCLSymbol d).hasFDerivAt.comp v h1

theorem hessMat_mulVec_symbol (hf : ContDiff ℝ ∞ f) (v y : Space d) (i : Fin d) :
    (hessMat f v *ᵥ y) i = fderiv ℝ (fderiv ℝ f) v y (EuclideanSpace.single i 1) := by
  have hsym := (hf.contDiffAt (x := v)).isSymmSndFDerivAt (by simp)
  rw [hsym.eq y (EuclideanSpace.single i 1)]
  have hy : y = ∑ j, y j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hy]
  simp [Matrix.mulVec, dotProduct, hessMat, iteratedFDeriv_two_apply, mul_comm]

theorem fderiv_gradient_symbol (hf : ContDiff ℝ ∞ f) (v y : Space d) :
    fderiv ℝ (gradient f) v y = WithLp.toLp 2 (hessMat f v *ᵥ y) := by
  rw [(hasFDerivAt_gradient_symbol hf v).fderiv]
  ext i
  exact (hessMat_mulVec_symbol hf v y i).symm

theorem isUnit_det_hessMat_symbol {P : Params} {L : CSpace d → ℂ} (hP : P.Valid)
    (hc : IsChart P f L)
    {v : Space d} (hv : ‖v‖ ≤ P.r₀) : IsUnit (hessMat f v).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨y, hy, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  set w : Space d := WithLp.toLp 2 y with hw
  have h1 := hc.hessian v hv w
  have h2 : fderiv ℝ (fderiv ℝ f) v w = 0 := by
    have h3 : ∀ i, fderiv ℝ (fderiv ℝ f) v w (EuclideanSpace.single i 1) = 0 := fun i => by
      rw [← hessMat_mulVec_symbol hc.smooth]
      exact congrFun hy0 i
    refine ContinuousLinearMap.ext fun z => ?_
    have hz : z = ∑ j, z j • EuclideanSpace.single j (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hz, map_sum]
    simp [h3]
  rw [iteratedFDeriv_two_apply] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2] at h1
  have h4 : 0 < ‖w‖ := norm_pos_iff.2 fun h => hy (by simpa [hw] using h)
  have h5 := hP.c₀_pos
  have : 0 < P.c₀ * ‖w‖ ^ 2 := by positivity
  simp at h1
  linarith

end Real

section Chart

variable {P : Params} {f : Space d → ℝ} {L : CSpace d → ℂ}

theorem IsChart.contDiffAt_symbol (hc : IsChart P f L) {W : CSpace d} (hW : ‖W‖ < P.ϱ) :
    ContDiffAt ℂ ∞ L W :=
  hc.holomorphic.contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using hW))

theorem IsChart.contDiffAt_real_symbol (hc : IsChart P f L) {W : CSpace d} (hW : ‖W‖ < P.ϱ) :
    ContDiffAt ℝ ∞ L W := (hc.contDiffAt_symbol hW).restrict_scalars ℝ

theorem IsChart.fderiv_eq_symbol (hc : IsChart P f L) {W : CSpace d} (hW : ‖W‖ < P.ϱ)
    (z : CSpace d) : fderiv ℂ L W z = fderiv ℝ L W z := by
  rw [((hc.contDiffAt_symbol hW).differentiableAt (by simp)).fderiv_restrictScalars ℝ]
  rfl

theorem IsChart.norm_grad_symbol (hc : IsChart P f L) {v : Space d} (hv : ‖v‖ ≤ P.r₀) :
    ‖toC (gradient f v)‖ < P.ϱ := by
  rw [norm_toC_symbol]
  exact hc.gradient_mem v hv

theorem IsChart.slope_eq_symbol (hc : IsChart P f L) {v : Space d} (hv : ‖v‖ ≤ P.r₀)
    (z : CSpace d) : bdot (toC v) z = -fderiv ℝ L (toC (gradient f v)) z := by
  rw [← hc.fderiv_eq_symbol (hc.norm_grad_symbol hv), hc.legendre_deriv v hv, neg_neg]

/-- The second derivative of the Legendre relation along a real direction. -/
theorem IsChart.sndDeriv_symbol (hc : IsChart P f L) {v : Space d} (hv : ‖v‖ < P.r₀) (y : Space d)
    (z : CSpace d) : fderiv ℝ (fderiv ℝ L) (toC (gradient f v))
      (toC (WithLp.toLp 2 (hessMat f v *ᵥ y))) z = -bdot (toC y) z := by
  have h1 : HasFDerivAt (fun x => fderiv ℝ L (toC (gradient f x)) z)
      (-bdotCLSymbol z) v := by
    refine ((bdotCLSymbol z).hasFDerivAt.neg).congr_of_eventuallyEq ?_
    have : Metric.ball (0 : Space d) P.r₀ ∈ 𝓝 v := Metric.isOpen_ball.mem_nhds (by simpa using hv)
    filter_upwards [this] with x hx
    have h2 := hc.slope_eq_symbol (v := x) (by simpa using (mem_ball_zero_iff.1 hx).le) z
    simp only [Pi.neg_apply, bdotCLSymbol_apply]
    rw [h2, neg_neg]
  have h3 : HasFDerivAt (fun x => toC (gradient f x)) (toCLSymbol d ∘L fderiv ℝ (gradient f) v) v :=
    (toCLSymbol d).hasFDerivAt.comp v
      (hasFDerivAt_gradient_symbol hc.smooth v).differentiableAt.hasFDerivAt
  have h4 : HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) (toC (gradient f v)))
      (toC (gradient f v)) :=
    (((hc.contDiffAt_real_symbol (hc.norm_grad_symbol hv.le)).fderiv_right (m := ∞)
      (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h5 := (h4.comp v h3).clm_apply (hasFDerivAt_const z v)
  have h6 := congrArg (fun T => T y) (h5.unique h1)
  simpa [toCLSymbol_apply, bdotCLSymbol_apply, fderiv_gradient_symbol hc.smooth] using h6

/-- The last term of the cubic error through the second derivative of `L`. -/
theorem IsChart.lastTerm_symbol (hP : P.Valid) (hc : IsChart P f L) (v : Space d) {v' : Space d}
    (hv' : ‖v'‖ < P.r₀) (W : CSpace d) :
    ∑ i, ∑ j, (W i - (gradient f v' i : ℂ)) * (((hessMat f v')⁻¹ i j : ℝ) : ℂ) *
      ((gradient f v j - gradient f v' j : ℝ) : ℂ) =
      -fderiv ℝ (fderiv ℝ L) (toC (gradient f v')) (toC (gradient f v) - toC (gradient f v'))
        (W - toC (gradient f v')) := by
  set y : Space d := WithLp.toLp 2 ((hessMat f v')⁻¹ *ᵥ (gradient f v - gradient f v' : Space d))
    with hy
  have h1 : WithLp.toLp 2 (hessMat f v' *ᵥ y) = gradient f v - gradient f v' := by
    rw [hy]
    simp only [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_det_hessMat_symbol hP hc hv'.le),
      Matrix.one_mulVec]
  have h2 := hc.sndDeriv_symbol hv' y (W - toC (gradient f v'))
  rw [h1, toC_sub_symbol] at h2
  rw [h2, neg_neg]
  simp only [bdot, hy, toC, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp
  ring

/-- The cubic error in terms of `U = ∇f(v)`, `U' = ∇f(v')` and `W` alone. -/
noncomputable def cubicAux (L : CSpace d → ℂ) (U U' W : CSpace d) : ℂ :=
  2 * (L W - L U' - fderiv ℝ L U' (W - U')) + (fderiv ℝ L W - fderiv ℝ L U') (U - W) -
    fderiv ℝ (fderiv ℝ L) U' (U - U') (W - U')

theorem IsChart.cubicErr_eq_aux (hP : P.Valid) (hc : IsChart P f L) (v : Space d) {v' : Space d}
    (hv' : ‖v'‖ < P.r₀) {W : CSpace d} (hW : ‖W‖ < P.ϱ) :
    cubicErr f L v v' W = cubicAux L (toC (gradient f v)) (toC (gradient f v')) W := by
  unfold cubicErr cubicAux
  rw [hc.lastTerm_symbol hP v hv' W, hc.slope_eq_symbol hv'.le, hc.fderiv_eq_symbol hW]
  have h1 := hc.legendre v' hv'.le
  have h2 : ((⟪v', gradient f v'⟫ : ℝ) : ℂ) =
      -fderiv ℝ L (toC (gradient f v')) (toC (gradient f v')) := by
    rw [← bdot_toC_toC_symbol, hc.slope_eq_symbol hv'.le]
  rw [ofReal_sub, h2] at h1
  have h3 : (f v' : ℂ) = L (toC (gradient f v')) -
      fderiv ℝ L (toC (gradient f v')) (toC (gradient f v')) := by
    rw [h1]; ring
  rw [h3]
  simp only [map_add, map_sub, _root_.sub_apply]
  ring

/-- The cubic error as a sum of Taylor remainders. -/
theorem cubicAux_eq {U U' W : CSpace d} (hL : ContDiffAt ℝ ∞ L U') :
    cubicAux L U U' W = 2 * taylorRemTwo L W U' + taylorRemOne (fderiv ℝ L) W U' (U - W) := by
  unfold cubicAux taylorRemTwo taylorRemOne
  have hsym := (hL.isSymmSndFDerivAt (by simp)).eq
  have h1 : U - U' = (W - U') + (U - W) := by abel
  rw [h1, map_add, _root_.add_apply, hsym (U - W) (W - U')]
  simp only [_root_.sub_apply, Complex.real_smul]
  push_cast
  ring

/-- The derivative of the cubic error in `W`. -/
theorem fderiv_cubicAux {U U' W : CSpace d} (hL : ContDiffAt ℝ ∞ L U') (hW : ContDiffAt ℝ ∞ L W)
    (z : CSpace d) : fderiv ℝ (cubicAux L U U') W z = taylorRemOne (fderiv ℝ L) W U' z +
      (fderiv ℝ (fderiv ℝ L) W - fderiv ℝ (fderiv ℝ L) U') z (U - W) := by
  have h1 : HasFDerivAt L (fderiv ℝ L W) W := (hW.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) W) W :=
    ((hW.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (fun X : CSpace d => X - U') (ContinuousLinearMap.id ℝ (CSpace d)) W :=
    (hasFDerivAt_id W).sub_const U'
  have h4 : HasFDerivAt (fun X : CSpace d => U - X) (-ContinuousLinearMap.id ℝ (CSpace d)) W :=
    (hasFDerivAt_id W).const_sub U
  have h5 := ((((h1.sub_const (L U')).sub ((fderiv ℝ L U').hasFDerivAt.comp W h3)).const_mul
    (2 : ℂ)).add ((h2.sub_const (fderiv ℝ L U')).clm_apply h4)).sub
    ((fderiv ℝ (fderiv ℝ L) U' (U - U')).hasFDerivAt.comp W h3)
  have h6 : HasFDerivAt (cubicAux L U U') _ W := h5
  rw [h6.fderiv]
  have hsym := (hL.isSymmSndFDerivAt (by simp)).eq
  have h7 : U - U' = (W - U') + (U - W) := by abel
  unfold taylorRemOne
  simp only [_root_.sub_apply, _root_.add_apply, _root_.neg_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, map_neg, h7, map_add,
    hsym (U - W) z, smul_eq_mul]
  ring

theorem IsChart.differentiableAt_cubicErr (hc : IsChart P f L) (v v' : Space d) {W : CSpace d}
    (hW : ‖W‖ < P.ϱ) : DifferentiableAt ℂ (cubicErr f L v v') W := by
  have h1 : DifferentiableAt ℂ L W := (hc.contDiffAt_symbol hW).differentiableAt (by simp)
  have h2 : DifferentiableAt ℂ (fderiv ℂ L) W :=
    ((hc.contDiffAt_symbol hW).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h3 : ∀ i : Fin d, DifferentiableAt ℂ (fun X : CSpace d => X i) W := fun i => by fun_prop
  have h4 : DifferentiableAt ℂ (fun X : CSpace d => bdot (toC v') (X + toC (gradient f v))) W := by
    unfold bdot
    fun_prop
  have h5 : DifferentiableAt ℂ (fun X : CSpace d => fderiv ℂ L X (toC (gradient f v) - X)) W :=
    h2.clm_apply (by fun_prop)
  unfold cubicErr
  refine (((h4.const_add _).add (h1.const_mul 2)).add h5).add ?_
  fun_prop

theorem IsChart.fderiv_cubicErr (hP : P.Valid) (hc : IsChart P f L) (v : Space d) {v' : Space d}
    (hv' : ‖v'‖ < P.r₀) {W : CSpace d} (hW : ‖W‖ < P.ϱ) (z : CSpace d) :
    fderiv ℂ (cubicErr f L v v') W z =
      taylorRemOne (fderiv ℝ L) W (toC (gradient f v')) z +
      (fderiv ℝ (fderiv ℝ L) W - fderiv ℝ (fderiv ℝ L) (toC (gradient f v'))) z
        (toC (gradient f v) - W) := by
  rw [← fderiv_cubicAux (hc.contDiffAt_real_symbol (hc.norm_grad_symbol hv'.le))
    (hc.contDiffAt_real_symbol hW)]
  have h1 : cubicErr f L v v' =ᶠ[𝓝 W]
      cubicAux L (toC (gradient f v)) (toC (gradient f v')) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hW)] with X hX
    exact hc.cubicErr_eq_aux hP v hv' (mem_ball_zero_iff.1 hX)
  rw [← h1.fderiv_eq, (hc.differentiableAt_cubicErr v v' hW).fderiv_restrictScalars ℝ]
  rfl

end Chart

end ReverseSquareKnapp
