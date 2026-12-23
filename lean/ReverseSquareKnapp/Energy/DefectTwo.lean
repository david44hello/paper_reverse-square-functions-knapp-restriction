-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Defect

/-! # The exact double divergence of the tangent current -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

namespace Defect

variable {d m : ℕ} {P : Params} {f : Space d → ℝ} {L : CSpace d → ℂ}

/-! ### The coefficient of a pair is holomorphic -/

lemma differentiableAt_cubicErr (hf : IsChart P f L) (v v' : Space d) {W : CSpace d}
    (hW : ‖W‖ < P.ϱ) : DifferentiableAt ℂ (cubicErr f L v v') W := by
  have h1 : DifferentiableAt ℂ L W := (contDiffAt_chart hf hW).differentiableAt (by simp)
  have h2 : DifferentiableAt ℂ (fun Y : CSpace d => fderiv ℂ L Y (toC (gradient f v) - Y)) W :=
    (differentiableAt_fderiv_chart hf hW).clm_apply (differentiableAt_id.const_sub _)
  have h3 : ∀ i, DifferentiableAt ℂ (fun Y : CSpace d => Y i) W := fun i =>
    (EuclideanSpace.proj i : CSpace d →L[ℂ] ℂ).differentiableAt
  have h4 : DifferentiableAt ℂ (fun Y : CSpace d => bdot (toC v') (Y + toC (gradient f v))) W :=
    DifferentiableAt.fun_sum fun i _ => ((h3 i).add_const _).const_mul _
  have h5 : DifferentiableAt ℂ (fun Y : CSpace d => ∑ i, ∑ j, (Y i - (gradient f v' i : ℂ)) *
      (((hessMat f v')⁻¹ i j : ℝ) : ℂ) * ((gradient f v j - gradient f v' j : ℝ) : ℂ)) W :=
    DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
      (((h3 i).sub_const _).mul_const _).mul_const _
  exact (((h4.const_add _).add (h1.const_mul 2)).add h2).add h5

lemma differentiableAt_pairSym (hf : IsChart P f L) (ξ ξ' : Space (d + 1)) {W : CSpace d}
    (hW : ‖W‖ < P.ϱ) : DifferentiableAt ℂ (pairSym f L ξ ξ') W :=
  ((differentiableAt_cubicErr hf (slope ξ) (slope ξ') hW).const_mul _).sub
    ((differentiableAt_cubicErr hf (slope ξ) (slope ξ) hW).const_mul _)

/-! ### Conjugation of the column divergence -/

/-- The real functional `q ↦ Re(ē q)`. -/
noncomputable def reLeft (e : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => (star e * q).re
      map_add' := fun p q => by rw [mul_add]; rfl
      map_smul' := fun c q => by rw [mul_smul_comm]; rfl }

lemma reLeft_apply (e q : ℍ[ℝ]) : reLeft e q = (star e * q).re := rfl

lemma slotDiv_smul_defect (c : ℝ) {F : Slot m → Fin m → ℍ[ℝ]} {x : Slot m}
    (h : ∀ μ, DifferentiableAt ℝ (fun y => F y μ) x) :
    slotDiv (fun y μ => c • F y μ) x = c • slotDiv F x := by
  unfold slotDiv
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => ?_
  unfold slotDeriv
  rw [fderiv_fun_const_smul (h μ), _root_.smul_apply, mul_smul_comm]

/-- The double divergence as the real part of the divergence of the conjugate column. -/
lemma divDiv_eq_re_slotDiv {A : Slot m → QMat m} {Q : Slot m → Fin m → ℍ[ℝ]} {x : Slot m}
    (h : ∀ᶠ y in 𝓝 x, ∀ ν, colDiv A y ν = star (Q y ν))
    (hQ : ∀ ν, DifferentiableAt ℝ (fun y => Q y ν) x) : divDiv A x = (slotDiv Q x).re := by
  unfold divDiv slotDiv
  rw [re_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [re_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have h1 : (fun y => (colDiv A y ν * slotUnit β).re) =ᶠ[𝓝 x]
      fun y => reLeft (slotUnit β) (Q y ν) := h.mono fun y hy => by
    beta_reduce
    rw [hy ν, reLeft_apply, ← Quaternion.re_star, star_mul, star_star]
  unfold slotDeriv
  rw [h1.fderiv_eq]
  have h2 := ((reLeft (slotUnit β)).hasFDerivAt.comp x (hQ ν).hasFDerivAt).fderiv
  exact congrArg (fun D => D (EuclideanSpace.single (ν, β) 1)) h2

/-- The conjugate of the term of a pair in the column divergence. -/
lemma star_pairTerm (f : Space d → ℝ) (L : CSpace d → ℂ) (a : Space (d + 1) → ℂ)
    (ξ ξ' : Space (d + 1)) {y : Slot (d + 2)} (hy : tauOf y ≠ 0) (ν : Fin (d + 2)) :
    embK (pairSym f L ξ ξ' (slopeVar y)) * iotaE (unitOf y) I *
        iotaE (unitOf y) (star (modeB f a y ξ) * modeB f a y ξ') *
        star (embK (liftCol f L (slope ξ') y ν)) =
      star (embK (liftCol f L (slope ξ') y ν) *
        pairFun f a ξ' ξ (-I) (pairSym f L ξ ξ') y) := by
  rw [pairFun, star_mul, star_mul, star_star, ← iotaE_star_defect, mul_assoc (embK _),
    ← iotaE_mul_defect (unitOf_sq hy)]
  congr 3
  simp only [star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.conj_conj,
    neg_neg]
  ring

end Defect

open Defect

/-- The exact double divergence of the current. -/
theorem divDiv_waveMat {d : ℕ} {P : Params} (hP : P.Valid) {f : Space d → ℝ} {L : CSpace d → ℂ}
    (hf : IsChart P f L) {Λ : Finset (Space (d + 1))}
    (hΛ : ∀ ξ ∈ Λ, 0 < height ξ ∧ ‖slope ξ‖ ≤ P.r₀) (a : Space (d + 1) → ℂ) {x : Slot (d + 2)}
    (hx : x ∈ Setup.domain P) :
    divDiv (waveMat f L Λ a) x = ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ,
      pairSymTwo f L ‖tauOf x‖ ξ ξ' (slopeVar x) *
        (star (modeB f a x ξ) * modeB f a x ξ').re := by
  have h1 : ∀ᶠ y in 𝓝 x, ∀ ν, colDiv (waveMat f L Λ a) y ν =
      star ((1 / 2 : ℝ) • ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, embK (liftCol f L (slope ξ') y ν) *
        pairFun f a ξ' ξ (-I) (pairSym f L ξ ξ') y) :=
    (eventually_mem_domain hx).mono fun y hy ν => by
      rw [colDiv_waveMat hP hf hΛ a hy ν, Quaternion.star_smul]
      simp only [star_sum]
      congr 1
      exact Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun ξ' _ =>
        star_pairTerm f L a ξ ξ' hy.1 ν
  have h2 : ∀ ξ ∈ Λ, ∀ ξ' ∈ Λ, ∀ ν, DifferentiableAt ℝ (fun y =>
      embK (liftCol f L (slope ξ') y ν) * pairFun f a ξ' ξ (-I) (pairSym f L ξ ξ') y) x :=
    fun ξ hξ ξ' hξ' ν => differentiableAt_pairTerm hf a (hΛ ξ' hξ').1 (hΛ ξ hξ).1 (-I) hx
      (differentiableAt_pairSym hf ξ ξ' hx.2) ν
  have h3 : ∀ ξ ∈ Λ, ∀ ν, DifferentiableAt ℝ (fun y => ∑ ξ' ∈ Λ,
      embK (liftCol f L (slope ξ') y ν) * pairFun f a ξ' ξ (-I) (pairSym f L ξ ξ') y) x :=
    fun ξ hξ ν => DifferentiableAt.fun_sum fun ξ' hξ' => h2 ξ hξ ξ' hξ' ν
  have h4 : ∀ ν, DifferentiableAt ℝ (fun y => ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ,
      embK (liftCol f L (slope ξ') y ν) * pairFun f a ξ' ξ (-I) (pairSym f L ξ ξ') y) x :=
    fun ν => DifferentiableAt.fun_sum fun ξ hξ => h3 ξ hξ ν
  rw [divDiv_eq_re_slotDiv h1 fun ν => (h4 ν).const_smul (1 / 2 : ℝ), slotDiv_smul_defect _ h4,
    slotDiv_sum Λ h3, Quaternion.re_smul, re_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [slotDiv_sum Λ (h2 ξ hξ), re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ' hξ' => ?_
  rw [slotDiv_pair hf a (hΛ ξ' hξ').1 (hΛ ξ hξ).1 (-I) hx (differentiableAt_pairSym hf ξ ξ' hx.2),
    Quaternion.re_add, Quaternion.re_smul, Quaternion.re_smul, re_embK_iotaE_embK,
    Quaternion.re_star, pairSymTwo]
  have h5 : I * (-I * (star (modeB f a x ξ') * modeB f a x ξ)) =
      star (modeB f a x ξ') * modeB f a x ξ := by
    linear_combination (-(star (modeB f a x ξ') * modeB f a x ξ)) * Complex.I_mul_I
  have h6 : (star (modeB f a x ξ') * modeB f a x ξ).re =
      (star (modeB f a x ξ) * modeB f a x ξ').re := by
    simp
    ring
  have h7 : (-I * (star (modeB f a x ξ') * modeB f a x ξ)).im =
      -(star (modeB f a x ξ) * modeB f a x ξ').re := by
    rw [← h6]
    simp
  have h8 : ∀ z : ℂ, (embK z).re = z.re := fun z => rfl
  rw [h5, h6, h7, h8, smul_eq_mul, smul_eq_mul]
  ring

end ReverseSquareKnapp
