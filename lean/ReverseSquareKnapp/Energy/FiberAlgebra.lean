-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Setup
public import ReverseSquareKnapp.Energy.HolomorphicHess
public import ReverseSquareKnapp.Energy.FiberAlgebra.Jacobian

/-! # Geometry of the fibers: smoothness and the null line -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

namespace FiberAlg

lemma norm_tauOf (x : Slot (d + 2)) : ‖tauOf x‖ = axisDist (timePart x) := by
  rw [axisDist, Complex.norm_def, Complex.normSq_apply]
  simp [tauOf, auxPart, timePart, sq]

lemma auxPart_add_spaceVec (x : Slot (d + 2)) (v : Space (d + 1)) :
    auxPart (x + spaceVec v) = auxPart x := by
  funext a
  refine Fin.cases ?_ (fun i => ?_) a <;> apply Complex.ext <;>
    simp [auxPart, spaceVec, joinSlot, realVec]

lemma b_pos {S : Setup d} (hh : 0 < S.h) : 0 < S.b := Real.rpow_pos_of_pos hh _

lemma lam_pos {S : Setup d} (hh : 0 < S.h) : 0 < S.lam := pow_pos (inv_pos.2 hh) _

lemma hessQ_back {S : Setup d} {ϱ : ℝ} (hL : ContDiffOn ℂ ∞ S.L (Metric.ball 0 ϱ))
    {x : Slot (d + 2)} (hw : tauOf x ≠ 0) (hW : ‖slopeVar x‖ < ϱ) :
    hessQ S.back x = S.lam • hessQ (fun y => ‖passiveVar S.L y‖ ^ 2) x :=
  hessQ_const_mul _ (contDiffAt_norm_sq (N := 2) ((contDiffAt_passiveFn hL hw hW).of_le (by simp)))

end FiberAlg

namespace Setup

open FiberAlg

/-- The closed total domain lies in the open set where the chart is holomorphic. -/
theorem isOpen_domain (P : Params) : IsOpen (domain (d := d) P) := by
  have hτ : Continuous (tauOf : Slot (d + 2) → ℂ) :=
    (continuous_apply 0).comp continuous_auxPart_fiberAlgebra
  have h1 : IsOpen {x : Slot (d + 2) | tauOf x ≠ 0} := isOpen_ne.preimage hτ
  have h2 : ContinuousOn (fun x : Slot (d + 2) => ‖slopeVar x‖) {x | tauOf x ≠ 0} := by
    intro x hx
    exact ((contDiffAt_slopeFn hx).continuousAt.comp
      continuous_auxPart_fiberAlgebra.continuousAt).norm.continuousWithinAt
  exact h2.isOpen_inter_preimage h1 isOpen_Iio

theorem body_subset {P : Params} (hP : P.Valid) {h₀ : ℝ} {S : Setup d} (hS : S.Meets P h₀) :
    regionBody S.times S.wall ⊆ domain P := by
  rintro x ⟨⟨h1, _⟩, h2⟩
  have hw₀ : 0 < S.w₀ := hS.w₀_eq ▸ hP.w₀_pos
  constructor
  · rw [← norm_pos_iff, norm_tauOf]
    exact (b_pos hS.h_pos).trans h1
  · have h3 : ‖slopeVar x‖ ^ 2 / S.w₀ ^ 2 ≤ 1 := by
      have : 0 ≤ 100 * ‖S.qVar x‖ ^ 2 := by positivity
      rw [wall] at h2
      linarith
    rw [div_le_one (by positivity)] at h3
    have h4 := (sq_le_sq₀ (norm_nonneg _) hw₀.le).1 h3
    have h5 := hP.w₀_ϱ
    rw [← hS.w₀_eq] at h5
    linarith

theorem smooth_wall_back {P : Params} {h₀ : ℝ} {S : Setup d} (hS : S.Meets P h₀) :
    ContDiffOn ℝ ∞ S.wall (domain P) ∧ ContDiffOn ℝ ∞ S.back (domain P) ∧
      PeriodicOn S.O S.ℓ (domain P) S.wall ∧ PeriodicOn S.O S.ℓ (domain P) S.back := by
  have hL := hS.chart.holomorphic
  have hdom : ∀ x ∈ domain P, ∀ v : Space (d + 1), x + spaceVec v ∈ domain P := by
    intro x hx v
    simpa only [domain, mem_ofPred_eq, tauOf, slopeVar_eq, auxPart_add_spaceVec] using hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx k => ⟨hdom x hx _, ?_⟩,
    fun x hx k => ⟨hdom x hx _, ?_⟩⟩
  · rw [wall_eq]
    exact ((ContDiffAt.sum fun ν _ => contDiffAt_norm_sq (N := ⊤)
      (contDiffAt_chartFn hL hx.1 hx.2 ν)).add contDiffAt_const).contDiffWithinAt
  · exact (contDiffAt_const.mul (contDiffAt_norm_sq (N := ⊤)
      (contDiffAt_passiveFn hL hx.1 hx.2))).contDiffWithinAt
  · simp only [wall_eq, auxPart_add_spaceVec]
  · simp only [back, passiveVar_eq, auxPart_add_spaceVec]

/-- The gradient and the Hessian of `|Φ|²`. -/
theorem passive_calculus {P : Params} {h₀ : ℝ} {S : Setup d} (hS : S.Meets P h₀)
    {x : Slot (d + 2)} (hx : x ∈ domain P) :
    (gradQ (fun y => ‖passiveVar S.L y‖ ^ 2) x = fun μ =>
      (2 : ℝ) • (star (embK (passiveDiff S.L x μ)) * embK (passiveVar S.L x) * qUnit 1)) ∧
    hessQ (fun y => ‖passiveVar S.L y‖ ^ 2) x =
      (4 : ℝ) • qOuter fun μ => star (embK (passiveDiff S.L x μ)) := by
  have hL := hS.chart.holomorphic
  have h1 := contDiffAt_passiveFn hL hx.1 hx.2
  have h2 := cderiv_passiveFn hL hx.1 hx.2
  constructor
  · refine (gradQ_norm_sq_holomorphic (G := passiveFn S.L) (h1.of_le (by simp))).trans ?_
    simp only [h2, passiveVar_eq]
  · refine (hessQ_norm_sq_holomorphic (G := passiveFn S.L) (h1.of_le (by simp))).trans ?_
    funext μ ν
    simp only [h2, qOuter, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_star]

/-- The algebra of the null line. -/
theorem null_line {P : Params} (hP : P.Valid) {h₀ : ℝ} {S : Setup d} (hS : S.Meets P h₀)
    {x : Slot (d + 2)} (hx : x ∈ domain P) :
    nullVec S.L x ≠ 0 ∧ QPos (hessQ S.wall x) ∧ QPos (hessQ S.back x) ∧
      hessQ S.wall x *ᵥ nullVec S.L x = 0 ∧ hessQ S.back x *ᵥ nullVec S.L x = 0 ∧
      star (gradQ S.wall x) ⬝ᵥ nullVec S.L x = 0 ∧ QPosDef (fiberHess S.wall x) ∧
      mooreCof (hessQ S.wall x) *ᵥ gradQ S.wall x = 0 ∧
      (mooreCof (hessQ S.wall x) *ᵥ fun μ => star (embK (passiveDiff S.L x μ))) = 0 := by
  have hL := hS.chart.holomorphic
  have hw₀ : 0 < S.w₀ := hS.w₀_eq ▸ hP.w₀_pos
  have hb : 0 < S.b := b_pos hS.h_pos
  have hJN := jac_mulVec_nullVec hL hx.1 hx.2
  have hH := hessQ_wall hL hx.1 hx.2
  have hG := gradQ_wall hL hx.1 hx.2
  have hN : nullVec S.L x ≠ 0 := by
    intro h
    have h1 := congrFun h 0
    simp [nullVec, embK_one] at h1
  have hpos : QPos (hessQ S.wall x) := by
    rw [hH]
    exact (qPos_conjTranspose_mul_self _).smul (by norm_num)
  have hHN : hessQ S.wall x *ᵥ nullVec S.L x = 0 := by
    rw [hH, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hJN, Matrix.mulVec_zero, smul_zero]
  have hdN : star (fun μ => star (embK (passiveDiff S.L x μ))) ⬝ᵥ nullVec S.L x = 0 := by
    have h1 := congrFun hJN (Fin.last d)
    simp only [Matrix.mulVec, dotProduct, jac_last hL hx.1 hx.2, smul_mul_assoc,
      ← Finset.smul_sum, Pi.zero_apply] at h1
    simpa only [dotProduct, Pi.star_apply, star_star] using
      (smul_eq_zero.1 h1).resolve_left (by positivity)
  have hC : mooreCof (hessQ S.wall x) * (jac S x)ᴴ = 0 := by
    refine mul_conjTranspose_eq_zero (mooreCof_isHermitian _ hpos.1) ?_
    have h1 := hpos.mooreCof_mul_eq_zero (mooreDet_eq_zero_of_mulVec hpos.1 hN hHN)
    rw [congrArg (mooreCof (hessQ S.wall x) * ·) hH, mul_smul_comm] at h1
    exact (smul_eq_zero.1 h1).resolve_left (by norm_num)
  refine ⟨hN, hpos, ?_, hHN, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hessQ_back hL hx.1 hx.2, (passive_calculus hS hx).2]
    exact ((qPos_qOuter _).smul (by norm_num)).smul (lam_pos hS.h_pos).le
  · rw [hessQ_back hL hx.1 hx.2, (passive_calculus hS hx).2, Matrix.smul_mulVec,
      Matrix.smul_mulVec, qOuter_mulVec, hdN]
    ext1 i
    simp
  · rw [hG, star_smul_vec, smul_dotProduct, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      ← Matrix.dotProduct_mulVec, hJN, dotProduct_zero, smul_zero]
  · rw [fiberHess_wall hL hx.1 hx.2]
    refine ⟨((qPos_conjTranspose_mul_self _).smul (by norm_num)).1, fun y hy => ?_⟩
    rw [qForm_smul, qForm_conjTranspose_mul_self, ← qNormSq_eq_sum_norm]
    exact mul_pos (by norm_num) (qNormSq_pos fun h =>
      hy (fiberJac_injective hL hx.1 hx.2 hw₀.ne' hb.ne' h))
  · rw [hG, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hC, Matrix.zero_mulVec, smul_zero]
  · ext1 μ
    have h1 := congrFun (congrFun hC μ) (Fin.last d)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, jac_last hL hx.1 hx.2,
      star_smul_real, mul_smul_comm, ← Finset.smul_sum, Matrix.zero_apply] at h1
    exact (smul_eq_zero.1 h1).resolve_left (by positivity)

end Setup

end ReverseSquareKnapp
