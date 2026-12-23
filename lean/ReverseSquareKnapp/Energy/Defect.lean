-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Setup
public import ReverseSquareKnapp.Energy.Defect.Pair

/-! # The exact divergence of the tangent current: definitions and the column divergence

For every chart the column divergence of `A₀ = χ χ*` is a double sum over the modes with the
coefficient `κ' E(v, v'; W) - κ E(v, v; W)`, where `E` vanishes to third order on the set
`v = v'`, `W = ∇f(v)`. For the quadratic phase `E = 0`. -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

/-- `E(v, v'; W) = 2 ℓ(v')·V_v + (W - ∇f(v'))·H(v')⁻¹(∇f(v) - ∇f(v'))`, where `ℓ(v') = (-f(v'), v', 1)`.
Written out, the first term is `-2 f(v') + v'·(W + ∇f(v)) + 2 L(W) + ∇L(W)·(∇f(v) - W)`. -/
noncomputable def cubicErr (f : Space d → ℝ) (L : CSpace d → ℂ) (v v' : Space d) (W : CSpace d) :
    ℂ :=
  -2 * (f v' : ℂ) + bdot (toC v') (W + toC (gradient f v)) + 2 * L W +
    fderiv ℂ L W (toC (gradient f v) - W) +
    ∑ i, ∑ j, (W i - (gradient f v' i : ℂ)) * (((hessMat f v')⁻¹ i j : ℝ) : ℂ) *
      ((gradient f v j - gradient f v' j : ℝ) : ℂ)

/-- The coefficient `κ' E(v, v'; W) - κ E(v, v; W)` of a pair of frequencies. -/
noncomputable def pairSym (f : Space d → ℝ) (L : CSpace d → ℂ) (ξ ξ' : Space (d + 1))
    (W : CSpace d) : ℂ :=
  height ξ' * cubicErr f L (slope ξ) (slope ξ') W - height ξ * cubicErr f L (slope ξ) (slope ξ) W

/-- The coefficient of a pair of frequencies in the double divergence. -/
noncomputable def pairSymTwo (f : Space d → ℝ) (L : CSpace d → ℂ) (s : ℝ) (ξ ξ' : Space (d + 1))
    (W : CSpace d) : ℝ :=
  1 / 4 * (pairSym f L ξ' ξ W * star (pairSym f L ξ ξ' W)).re -
    1 / (2 * s) * (pairSym f L ξ ξ' W +
      fderiv ℂ (pairSym f L ξ ξ') W (toC (gradient f (slope ξ')) - W)).re

namespace Defect

/-! ### The columns as functions of `W` -/

/-- The entries of the column (4.1) as functions of `W`. -/
noncomputable def colFn (f : Space d → ℝ) (L : CSpace d → ℂ) (v : Space d) (μ : Fin (d + 2))
    (W : CSpace d) : ℂ :=
  (Fin.cons 1 (Fin.snoc (fun j => (W j + (gradient f v j : ℂ)) / 2)
    (L W + 1 / 2 * fderiv ℂ L W (toC (gradient f v) - W))) : Fin (d + 2) → ℂ) μ

lemma liftCol_eq_colFn (f : Space d → ℝ) (L : CSpace d → ℂ) (v : Space d) (x : Slot (d + 2))
    (μ : Fin (d + 2)) : liftCol f L v x μ = colFn f L v μ (slopeVar x) := rfl

lemma colFn_zero (f : Space d → ℝ) (L : CSpace d → ℂ) (v : Space d) :
    colFn f L v 0 = fun _ => 1 := by
  funext W
  simp [colFn]

lemma colFn_mid (f : Space d → ℝ) (L : CSpace d → ℂ) (v : Space d) (j : Fin d) :
    colFn f L v j.castSucc.succ = fun W => (W j + (gradient f v j : ℂ)) / 2 := by
  funext W
  simp [colFn]

lemma colFn_last (f : Space d → ℝ) (L : CSpace d → ℂ) (v : Space d) :
    colFn f L v (Fin.last d).succ =
      fun W => L W + 1 / 2 * fderiv ℂ L W (toC (gradient f v) - W) := by
  funext W
  simp only [colFn, Fin.cons_succ, Fin.snoc_last]

lemma hasFDerivAt_colFn_mid (f : Space d → ℝ) (L : CSpace d → ℂ) (v : Space d) (j : Fin d)
    (W : CSpace d) :
    HasFDerivAt (colFn f L v j.castSucc.succ)
      ((2 : ℂ)⁻¹ • (EuclideanSpace.proj j : CSpace d →L[ℂ] ℂ)) W := by
  rw [colFn_mid]
  have h1 := (((EuclideanSpace.proj j : CSpace d →L[ℂ] ℂ).hasFDerivAt (x := W)).add_const
    (gradient f v j : ℂ)).const_mul (2 : ℂ)⁻¹
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp [div_eq_inv_mul]

variable {P : Params} {f : Space d → ℝ} {L : CSpace d → ℂ}

lemma contDiffAt_chart (hf : IsChart P f L) {W : CSpace d} (hW : ‖W‖ < P.ϱ) :
    ContDiffAt ℂ ∞ L W :=
  hf.holomorphic.contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using hW))

lemma differentiableAt_fderiv_chart (hf : IsChart P f L) {W : CSpace d} (hW : ‖W‖ < P.ϱ) :
    DifferentiableAt ℂ (fderiv ℂ L) W :=
  ((contDiffAt_chart hf hW).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)

lemma hasFDerivAt_colFn_last (hf : IsChart P f L) (v : Space d) {W : CSpace d} (hW : ‖W‖ < P.ϱ) :
    HasFDerivAt (colFn f L v (Fin.last d).succ)
      (fderiv ℂ L W + (1 / 2 : ℂ) • ((fderiv ℂ L W).comp (-ContinuousLinearMap.id ℂ (CSpace d)) +
        (fderiv ℂ (fderiv ℂ L) W).flip (toC (gradient f v) - W))) W := by
  rw [colFn_last]
  have h1 := ((contDiffAt_chart hf hW).differentiableAt (by simp)).hasFDerivAt
  have h2 := (differentiableAt_fderiv_chart hf hW).hasFDerivAt
  exact h1.add ((h2.clm_apply ((hasFDerivAt_id W).const_sub _)).const_mul _)

lemma differentiableAt_colFn (hf : IsChart P f L) (v : Space d) (μ : Fin (d + 2)) {W : CSpace d}
    (hW : ‖W‖ < P.ϱ) : DifferentiableAt ℂ (colFn f L v μ) W := by
  refine Fin.cases ?_ (fun i => ?_) μ
  · rw [colFn_zero]
    exact differentiableAt_const _
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (hasFDerivAt_colFn_last hf v hW).differentiableAt
    · exact (hasFDerivAt_colFn_mid f L v j W).differentiableAt

/-- The first order Taylor sum of a column of the second frequency at the slope of the first one is
symmetric in the two frequencies. -/
lemma colFn_symm (hf : IsChart P f L) (v v' : Space d) (μ : Fin (d + 2)) {W : CSpace d}
    (hW : ‖W‖ < P.ϱ) :
    colFn f L v' μ W + fderiv ℂ (colFn f L v' μ) W (toC (gradient f v) - W) =
      colFn f L v μ W + fderiv ℂ (colFn f L v μ) W (toC (gradient f v') - W) := by
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp [colFn_zero]
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [(hasFDerivAt_colFn_last hf v hW).fderiv, (hasFDerivAt_colFn_last hf v' hW).fderiv,
        colFn_last, colFn_last]
      have h1 : fderiv ℂ (fderiv ℂ L) W (toC (gradient f v) - W) (toC (gradient f v') - W) =
          fderiv ℂ (fderiv ℂ L) W (toC (gradient f v') - W) (toC (gradient f v) - W) :=
        ((contDiffAt_chart hf hW).isSymmSndFDerivAt (by simp)) _ _
      simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, _root_.neg_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.flip_apply, h1, map_neg, smul_eq_mul]
      ring
    · rw [(hasFDerivAt_colFn_mid f L v j W).fderiv, (hasFDerivAt_colFn_mid f L v' j W).fderiv,
        colFn_mid, colFn_mid]
      simp [toC]
      ring

/-! ### The divergence of one pair -/

lemma auxPart_single_ne {m : ℕ} {μ ν : Fin m} (h : ν ≠ μ) (α : Fin 3) :
    auxPart (EuclideanSpace.single (μ, α) (1 : ℝ)) ν = 0 := by
  apply Complex.ext <;> simp [auxPart, h]

lemma slopeRate_single_last (x : Slot (d + 2)) (α : Fin 3) :
    slopeRate x (EuclideanSpace.single ((Fin.last d).succ, α) (1 : ℝ)) = 0 := by
  ext j
  have h1 : j.castSucc.succ ≠ (Fin.last d).succ := fun h =>
    (Fin.castSucc_lt_last j).ne (Fin.succ_injective _ h)
  have h2 : tauOf (EuclideanSpace.single ((Fin.last d).succ, α) (1 : ℝ)) = 0 :=
    auxPart_single_ne (Fin.succ_ne_zero _).symm α
  simp only [slopeRate, auxPart_single_ne h1, h2]
  simp

lemma slopeRate_single_mid (x : Slot (d + 2)) (j : Fin d) (α : Fin 3) :
    slopeRate x (EuclideanSpace.single (j.castSucc.succ, α) (1 : ℝ)) j =
      auxPart (EuclideanSpace.single (j.castSucc.succ, α) (1 : ℝ)) j.castSucc.succ / tauOf x := by
  have h2 : tauOf (EuclideanSpace.single (j.castSucc.succ, α) (1 : ℝ)) = 0 :=
    auxPart_single_ne (Fin.succ_ne_zero _).symm α
  simp [slopeRate, h2]

lemma slopeRate_single_real (x : Slot (d + 2)) (μ : Fin (d + 2)) :
    slopeRate x (EuclideanSpace.single (μ, 0) (1 : ℝ)) = 0 := by
  ext j
  simp [slopeRate, tauOf, auxPart_single_real]

/-- The divergence of the column (4.1). -/
lemma slotDiv_liftCol (hf : IsChart P f L) (v : Space d) {x : Slot (d + 2)}
    (hx : x ∈ Setup.domain P) :
    slotDiv (fun y μ => embK (liftCol f L v y μ)) x =
      -(((d : ℝ) / ‖tauOf x‖) • (qUnit 1 * embK (star (unitOf x)))) := by
  have h1 : ∀ μ α, slotDeriv μ α (fun y => embK (liftCol f L v y μ)) x =
      embK (fderiv ℂ (colFn f L v μ) (slopeVar x)
        (slopeRate x (EuclideanSpace.single (μ, α) 1))) := fun μ α =>
    fderiv_embK_comp hx.1 (differentiableAt_colFn hf v μ hx.2) _
  have h2 : embK 0 = 0 := map_zero embKLin
  have h3 : ∀ j : Fin d, ∑ α, star (slotUnit α) * embK (fderiv ℂ (colFn f L v j.castSucc.succ)
      (slopeVar x) (slopeRate x (EuclideanSpace.single (j.castSucc.succ, α) 1))) =
      -(‖tauOf x‖⁻¹ • (qUnit 1 * embK (star (unitOf x)))) := fun j => by
    simp only [(hasFDerivAt_colFn_mid f L v j _).fderiv, _root_.smul_apply, PiLp.proj_apply,
      slopeRate_single_mid, Fin.sum_univ_three, auxPart_single_real, auxPart_single_one,
      auxPart_single_two, Pi.zero_apply, Pi.single_eq_same,
      star_slotUnit_one, star_slotUnit_two, div_eq_mul_inv _ (tauOf x), inv_tauOf hx.1]
    ext <;> simp [qUnit, embK] <;> ring
  have h4 : ∀ F : Fin (d + 2) → ℍ[ℝ],
      ∑ μ, F μ = F 0 + (∑ j : Fin d, F j.castSucc.succ + F (Fin.last d).succ) := fun F => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [slotDiv, h1]
  rw [h4]
  simp only [h3, colFn_zero, slopeRate_single_last, map_zero, h2, mul_zero, Finset.sum_const_zero,
    add_zero, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, zero_add, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_eq_mul_inv]

lemma modePhase_single_zero (f : Space d → ℝ) (ξ : Space (d + 1)) :
    modePhase f ξ (EuclideanSpace.single (0, 0) 1) = -(height ξ * f (slope ξ)) := by
  simp [modePhase_eq, chartPhase]

lemma modePhase_single_succ (f : Space d → ℝ) (ξ : Space (d + 1)) (i : Fin (d + 1)) :
    modePhase f ξ (EuclideanSpace.single (i.succ, 0) 1) = ξ i := by
  simp [modePhase_eq, PiLp.single_apply]

lemma modePhase_auxDir (f : Space d → ℝ) (ξ : Space (d + 1)) (w : Fin (d + 2) → ℂ) :
    modePhase f ξ (auxDir w) = 0 := by
  simp [modePhase_eq]

/-- The contraction of the column with the real frequency. -/
lemma sum_liftCol_modePhase (f : Space d → ℝ) (L : CSpace d → ℂ) (v : Space d)
    {ξ : Space (d + 1)} (hξ : 0 < height ξ) (x : Slot (d + 2)) :
    ∑ μ, modePhase f ξ (EuclideanSpace.single (μ, 0) 1) • liftCol f L v x μ =
      height ξ / 2 * (cubicErr f L v (slope ξ) (slopeVar x) -
        mixForm f v (slope ξ) (slopeVar x)) := by
  have h1 : ∀ j : Fin d, ξ j.castSucc = height ξ * slope ξ j := fun j => by
    have := hξ.ne'
    simp only [slope, height] at this ⊢
    field_simp
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h3 : ξ (Fin.last d) = height ξ := rfl
  simp only [modePhase_single_zero, modePhase_single_succ, liftCol_eq_colFn, colFn_zero, colFn_mid,
    colFn_last, h1, h3]
  rw [cubicErr, mixForm, add_sub_cancel_right]
  have h2 : ∑ j : Fin d, (height ξ * slope ξ j) • ((slopeVar x j + (gradient f v j : ℂ)) / 2) =
      height ξ / 2 * bdot (toC (slope ξ)) (slopeVar x + toC (gradient f v)) := by
    rw [bdot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [toC, PiLp.add_apply, Complex.real_smul]
    push_cast
    ring
  rw [h2]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- The derivative of a pair in the direction of a complex multiple of the column. -/
lemma fderiv_pairFun_auxDir (hf : IsChart P f L) (a : Space (d + 1) → ℂ) {ξ ξ' : Space (d + 1)}
    (hξ : 0 < height ξ) (hξ' : 0 < height ξ') (c : ℂ) {K : CSpace d → ℂ} {x : Slot (d + 2)}
    (hx : x ∈ Setup.domain P) (hK : DifferentiableAt ℂ K (slopeVar x)) (z : ℂ) :
    fderiv ℝ (pairFun f a ξ ξ' c K) x (auxDir (z • liftCol f L (slope ξ) x)) =
      lineVal (unitOf x) (c * (star (modeB f a x ξ) * modeB f a x ξ')) (K (slopeVar x))
        (fderiv ℂ K (slopeVar x) (toC (gradient f (slope ξ)) - slopeVar x))
        (mixForm f (slope ξ) (slope ξ') (slopeVar x)) d (height ξ') ‖tauOf x‖
        (z * (‖tauOf x‖⁻¹ • star (unitOf x))) := by
  have h1 : tauOf (auxDir (z • liftCol f L (slope ξ) x)) = z := by
    simp [tauOf, liftCol]
  have h2 : slopeRate x (auxDir (z • liftCol f L (slope ξ) x)) =
      (tauOf (auxDir (z • liftCol f L (slope ξ) x)) / tauOf x / 2) •
        (toC (gradient f (slope ξ)) - slopeVar x) := by
    ext j
    have := hx.1
    simp only [slopeRate, h1, auxPart_auxDir, Pi.smul_apply, liftCol_eq_colFn, colFn_mid,
      PiLp.smul_apply, PiLp.sub_apply, toC, smul_eq_mul]
    field_simp
    ring
  rw [fderiv_eq_of_line (differentiableAt_pairFun f a hξ hξ' c hx.1 hK)
    (hasDerivAt_pairFun_line hf.smooth a hξ hξ' c hx.1 hK h2), modePhase_auxDir, modePhase_auxDir,
    sub_zero, zero_smul, add_zero, h1, div_eq_mul_inv, inv_tauOf hx.1]

lemma fderiv_pairFun_single (hf : IsChart P f L) (a : Space (d + 1) → ℂ) {ξ ξ' : Space (d + 1)}
    (hξ : 0 < height ξ) (hξ' : 0 < height ξ') (c : ℂ) {K : CSpace d → ℂ} {x : Slot (d + 2)}
    (hx : x ∈ Setup.domain P) (hK : DifferentiableAt ℂ K (slopeVar x)) (μ : Fin (d + 2)) :
    fderiv ℝ (pairFun f a ξ ξ' c K) x (EuclideanSpace.single (μ, 0) 1) =
      (modePhase f ξ' (EuclideanSpace.single (μ, 0) 1) -
          modePhase f ξ (EuclideanSpace.single (μ, 0) 1)) •
        (iotaE (unitOf x) (I * (c * (star (modeB f a x ξ) * modeB f a x ξ'))) *
          star (embK (K (slopeVar x)))) := by
  have h1 : tauOf (EuclideanSpace.single (μ, (0 : Fin 3)) (1 : ℝ) : Slot (d + 2)) = 0 :=
    congrFun (auxPart_single_real μ) 0
  have h2 : slopeRate x (EuclideanSpace.single (μ, 0) 1) =
      (tauOf (EuclideanSpace.single (μ, (0 : Fin 3)) (1 : ℝ) : Slot (d + 2)) / tauOf x / 2) •
        (toC (gradient f (slope ξ)) - slopeVar x) := by
    rw [slopeRate_single_real, h1]
    simp
  have h3 : iotaE (unitOf x) 0 = 0 := by ext <;> simp [iotaE]
  have h4 : embK 0 = 0 := map_zero embKLin
  rw [fderiv_eq_of_line (differentiableAt_pairFun f a hξ hξ' c hx.1 hK)
    (hasDerivAt_pairFun_line hf.smooth a hξ hξ' c hx.1 hK h2), h1]
  simp [lineVal, h3, h4]

/-- The divergence of the term of one pair of frequencies. -/
theorem slotDiv_pair (hf : IsChart P f L) (a : Space (d + 1) → ℂ) {ξ ξ' : Space (d + 1)}
    (hξ : 0 < height ξ) (hξ' : 0 < height ξ') (c : ℂ) {K : CSpace d → ℂ} {x : Slot (d + 2)}
    (hx : x ∈ Setup.domain P) (hK : DifferentiableAt ℂ K (slopeVar x)) :
    slotDiv (fun y μ => embK (liftCol f L (slope ξ) y μ) * pairFun f a ξ ξ' c K y) x =
      (1 / 2 : ℝ) • (embK (pairSym f L ξ ξ' (slopeVar x)) *
          iotaE (unitOf x) (I * (c * (star (modeB f a x ξ) * modeB f a x ξ'))) *
          star (embK (K (slopeVar x)))) +
        ((c * (star (modeB f a x ξ) * modeB f a x ξ')).im / ‖tauOf x‖) •
          star (embK (K (slopeVar x) + fderiv ℂ K (slopeVar x)
            (toC (gradient f (slope ξ)) - slopeVar x))) := by
  have h1 := slotDiv_embK_mul (V := fun y => liftCol f L (slope ξ) y)
    (fun μ => differentiableAt_embK_comp hx.1 (differentiableAt_colFn hf (slope ξ) μ hx.2))
    (differentiableAt_pairFun f a hξ hξ' c hx.1 hK)
  have h2 := fderiv_pairFun_auxDir hf a hξ hξ' c hx hK 1
  rw [one_smul, one_mul] at h2
  rw [h1, slotDiv_liftCol hf (slope ξ) hx, h2, fderiv_pairFun_auxDir hf a hξ hξ' c hx hK I,
    lineVal_combine (unitOf_sq hx.1) _ _ _ _ _ _ (norm_ne_zero_iff.2 hx.1)]
  simp only [fderiv_pairFun_single hf a hξ hξ' c hx hK]
  have h3 : ∀ X : ℍ[ℝ], ∑ μ, embK (liftCol f L (slope ξ) x μ) *
      ((modePhase f ξ' (EuclideanSpace.single (μ, 0) 1) -
          modePhase f ξ (EuclideanSpace.single (μ, 0) 1)) • X) =
      (1 / 2 : ℝ) • (embK (pairSym f L ξ ξ' (slopeVar x)) * X) -
        (height ξ' / 2) • (embK (mixForm f (slope ξ) (slope ξ') (slopeVar x)) * X) := fun X => by
    have h4 : ∀ μ, embK (liftCol f L (slope ξ) x μ) *
        ((modePhase f ξ' (EuclideanSpace.single (μ, 0) 1) -
          modePhase f ξ (EuclideanSpace.single (μ, 0) 1)) • X) =
        embK (modePhase f ξ' (EuclideanSpace.single (μ, 0) 1) • liftCol f L (slope ξ) x μ -
          modePhase f ξ (EuclideanSpace.single (μ, 0) 1) • liftCol f L (slope ξ) x μ) * X :=
      fun μ => by rw [← sub_smul, embK_smul_defect, mul_smul_comm, smul_mul_assoc]
    simp only [h4]
    rw [← Finset.sum_mul, ← embK_sum_defect, Finset.sum_sub_distrib,
      sum_liftCol_modePhase f L (slope ξ) hξ' x, sum_liftCol_modePhase f L (slope ξ) hξ x,
      mixForm_self, ← smul_mul_assoc, ← smul_mul_assoc, ← embK_smul_defect, ← embK_smul_defect,
      ← sub_mul, ← embK_sub_defect, pairSym]
    congr 2
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [h3]
  simp only [pairFun, neg_mul, smul_mul_assoc, mul_assoc]
  abel

/-- The current as a sum over the pairs of frequencies. -/
lemma waveMat_eq_sum (f : Space d → ℝ) (L : CSpace d → ℂ) (Λ : Finset (Space (d + 1)))
    (a : Space (d + 1) → ℂ) {y : Slot (d + 2)} (hy : tauOf y ≠ 0) (μ ν : Fin (d + 2)) :
    waveMat f L Λ a y μ ν = ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ,
      embK (liftCol f L (slope ξ) y μ) * pairFun f a ξ ξ' 1 (colFn f L (slope ξ') ν) y := by
  simp only [waveMat, qOuter, Matrix.vecMulVec_apply, Pi.star_apply, waveCol, star_sum,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun ξ' _ => ?_
  rw [star_mul, ← iotaE_star_defect, star_star, pairFun, one_mul, iotaE_mul_defect (unitOf_sq hy),
    liftCol_eq_colFn f L (slope ξ')]
  simp only [mul_assoc]

/-- The set `domain P` is a neighborhood of each of its points. -/
lemma eventually_mem_domain {x : Slot (d + 2)} (hx : x ∈ Setup.domain P) :
    ∀ᶠ y in 𝓝 x, y ∈ Setup.domain P := by
  have h1 : ∀ᶠ y in 𝓝 x, tauOf y ≠ 0 :=
    differentiable_tauOf.continuous.continuousAt.eventually_ne hx.1
  have h2 : ∀ᶠ y in 𝓝 x, ‖slopeVar y‖ < P.ϱ :=
    (differentiableAt_slopeVar hx.1).continuousAt.norm.eventually_lt_const hx.2
  exact h1.and h2

lemma differentiableAt_pairTerm (hf : IsChart P f L) (a : Space (d + 1) → ℂ)
    {ξ ξ' : Space (d + 1)} (hξ : 0 < height ξ) (hξ' : 0 < height ξ') (c : ℂ) {K : CSpace d → ℂ}
    {x : Slot (d + 2)} (hx : x ∈ Setup.domain P) (hK : DifferentiableAt ℂ K (slopeVar x))
    (μ : Fin (d + 2)) :
    DifferentiableAt ℝ (fun y => embK (liftCol f L (slope ξ) y μ) * pairFun f a ξ ξ' c K y) x :=
  (differentiableAt_embK_comp hx.1 (differentiableAt_colFn hf (slope ξ) μ hx.2)).fun_mul
    (differentiableAt_pairFun f a hξ hξ' c hx.1 hK)

lemma eq_zero_of_eq_neg {q : ℍ[ℝ]} (h : q = -q) : q = 0 := by
  have h2 : (2 : ℝ) • q = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel q
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

end Defect

/-! ### The current -/

open Defect

/-- Tangency: `∂Φ` annihilates the current. -/
theorem waveMat_mulVec_passiveDiff {P : Params} {f : Space d → ℝ} {L : CSpace d → ℂ}
    (hf : IsChart P f L) (Λ : Finset (Space (d + 1))) (a : Space (d + 1) → ℂ) {x : Slot (d + 2)}
    (hx : x ∈ Setup.domain P) :
    (waveMat f L Λ a x *ᵥ fun μ => star (embK (passiveDiff L x μ))) = 0 := by
  have h1 : ∀ (D : CSpace d →L[ℂ] ℂ) (w : CSpace d),
      ∑ j, D (EuclideanSpace.single j 1) * w j = D w := fun D w => by
    have h2 : w = ∑ j, w j • EuclideanSpace.single j (1 : ℂ) := by
      ext i
      simp [Pi.single_apply]
    conv_rhs => rw [h2, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have h3 : ∀ v, ∑ ν, passiveDiff L x ν * liftCol f L v x ν = 0 := fun v => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [liftCol_eq_colFn, colFn_zero, colFn_mid, colFn_last, passiveDiff, Fin.cons_zero,
      Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last]
    have h4 : ∑ j, -fderiv ℂ L (slopeVar x) (EuclideanSpace.single j 1) *
        ((slopeVar x j + (gradient f v j : ℂ)) / 2) =
        -(1 / 2) * fderiv ℂ L (slopeVar x) (slopeVar x + toC (gradient f v)) := by
      rw [← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [toC, PiLp.add_apply]
      ring
    rw [h4, map_add, map_sub]
    ring
  have h5 : ∑ ν, embK (passiveDiff L x ν) * waveCol f L Λ a x ν = 0 := by
    simp only [waveCol, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ξ _ => ?_
    simp only [← mul_assoc, ← embK_mul_defect]
    rw [← Finset.sum_mul, ← embK_sum_defect, h3]
    ext <;> simp [embK]
  ext1 μ
  simp only [waveMat, qOuter, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
    Pi.zero_apply, mul_assoc]
  rw [← Finset.mul_sum]
  have h6 := congrArg star h5
  rw [star_sum, star_zero] at h6
  simp only [star_mul] at h6
  rw [h6, mul_zero]

/-- The exact column divergence of the current. -/
theorem colDiv_waveMat {P : Params} (hP : P.Valid) {f : Space d → ℝ} {L : CSpace d → ℂ}
    (hf : IsChart P f L) {Λ : Finset (Space (d + 1))}
    (hΛ : ∀ ξ ∈ Λ, 0 < height ξ ∧ ‖slope ξ‖ ≤ P.r₀) (a : Space (d + 1) → ℂ) {x : Slot (d + 2)}
    (hx : x ∈ Setup.domain P) (ν : Fin (d + 2)) :
    colDiv (waveMat f L Λ a) x ν = (1 / 2 : ℝ) • ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ,
      embK (pairSym f L ξ ξ' (slopeVar x)) * iotaE (unitOf x) I *
        iotaE (unitOf x) (star (modeB f a x ξ) * modeB f a x ξ') *
        star (embK (liftCol f L (slope ξ') x ν)) := by
  have h1 : colDiv (waveMat f L Λ a) x ν = ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ,
      slotDiv (fun y μ => embK (liftCol f L (slope ξ) y μ) *
        pairFun f a ξ ξ' 1 (colFn f L (slope ξ') ν) y) x := by
    have h2 : ∀ ξ ∈ Λ, ∀ ξ' ∈ Λ, ∀ μ, DifferentiableAt ℝ (fun y =>
        embK (liftCol f L (slope ξ) y μ) * pairFun f a ξ ξ' 1 (colFn f L (slope ξ') ν) y) x :=
      fun ξ hξ ξ' hξ' μ => differentiableAt_pairTerm hf a (hΛ ξ hξ).1 (hΛ ξ' hξ').1 1 hx
        (differentiableAt_colFn hf (slope ξ') ν hx.2) μ
    calc colDiv (waveMat f L Λ a) x ν = slotDiv (fun y μ => waveMat f L Λ a y μ ν) x := rfl
      _ = slotDiv (fun y μ => ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, embK (liftCol f L (slope ξ) y μ) *
            pairFun f a ξ ξ' 1 (colFn f L (slope ξ') ν) y) x :=
          slotDiv_congr ((eventually_mem_domain hx).mono fun y hy =>
            funext fun μ => waveMat_eq_sum f L Λ a hy.1 μ ν)
      _ = _ := by
          rw [slotDiv_sum Λ fun ξ hξ μ => DifferentiableAt.fun_sum fun ξ' hξ' => h2 ξ hξ ξ' hξ' μ]
          exact Finset.sum_congr rfl fun ξ hξ => slotDiv_sum Λ (h2 ξ hξ)
  have h3 : ∀ ξ ∈ Λ, ∀ ξ' ∈ Λ, slotDiv (fun y μ => embK (liftCol f L (slope ξ) y μ) *
        pairFun f a ξ ξ' 1 (colFn f L (slope ξ') ν) y) x =
      (1 / 2 : ℝ) • (embK (pairSym f L ξ ξ' (slopeVar x)) * iotaE (unitOf x) I *
        iotaE (unitOf x) (star (modeB f a x ξ) * modeB f a x ξ') *
        star (embK (liftCol f L (slope ξ') x ν))) +
      ((star (modeB f a x ξ) * modeB f a x ξ').im / ‖tauOf x‖) •
        star (embK (colFn f L (slope ξ') ν (slopeVar x) + fderiv ℂ (colFn f L (slope ξ') ν)
          (slopeVar x) (toC (gradient f (slope ξ)) - slopeVar x))) := fun ξ hξ ξ' hξ' => by
    rw [slotDiv_pair hf a (hΛ ξ hξ).1 (hΛ ξ' hξ').1 1 hx
      (differentiableAt_colFn hf (slope ξ') ν hx.2), one_mul, iotaE_mul_defect (unitOf_sq hx.1),
      liftCol_eq_colFn f L (slope ξ')]
    simp only [mul_assoc]
  have h4 : ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, ((star (modeB f a x ξ) * modeB f a x ξ').im / ‖tauOf x‖) •
      star (embK (colFn f L (slope ξ') ν (slopeVar x) + fderiv ℂ (colFn f L (slope ξ') ν)
        (slopeVar x) (toC (gradient f (slope ξ)) - slopeVar x))) = 0 := by
    refine Defect.eq_zero_of_eq_neg ?_
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun ξ' _ => ?_
    rw [colFn_symm hf (slope ξ') (slope ξ) ν hx.2, ← neg_smul]
    congr 1
    simp
    ring
  rw [h1, Finset.sum_congr rfl fun ξ hξ => Finset.sum_congr rfl (h3 ξ hξ)]
  simp only [Finset.sum_add_distrib]
  rw [h4, add_zero]
  simp only [Finset.smul_sum]

end ReverseSquareKnapp
