-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Current.Average
public import ReverseSquareKnapp.Energy.Cutoff
public import ReverseSquareKnapp.Energy.Defect

/-! # Smoothness, positivity and tangency of the averaged current -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

namespace CurrentAux

lemma height_pos_of_meets {P : Params} (hP : P.Valid) {h₀ : ℝ} {S : Setup d} (hS : S.Meets P h₀)
    {ξ : Space (d + 1)} (hξ : ξ ∈ S.Λ) : 0 < height ξ :=
  (mul_pos_iff_of_pos_left hS.h_pos).1 (hP.κ₁_pos.trans_le (hS.height_mem ξ hξ).1)

lemma finite_of_meets (hd : 1 ≤ d) {P : Params} (hP : P.Valid) {h₀ : ℝ} (hh₀ : h₀ ≤ 1)
    {S : Setup d} (hS : S.Meets P h₀) : IsFiniteMeasure (avgMeasure d S.h S.ρ) :=
  isFiniteMeasure_avgMeasure_current hd (hS.ρ_eq ▸ hP.ρ_pos) (hS.ρ_eq ▸ hP.ρ_lt) hS.h_pos
    (hS.h_lt.trans_le hh₀)

/-! ### Smoothness -/

lemma contDiffOn_modeCol {P : Params} {f : Space d → ℝ} {L : CSpace d → ℂ} (hf : IsChart P f L)
    (a : Space (d + 1) → ℂ) {p : Space (d + 1) × Fin 2} (hp : 0 < height p.1) (μ : Fin (d + 2)) :
    ContDiffOn ℝ ∞ (fun x : Slot (d + 2) => modeCol f L a p x μ) (Setup.domain P) := by
  unfold modeCol
  exact (contDiffOn_embK (contDiffOn_liftCol hf _ μ)).mul (contDiffOn_iotaE (contDiffOn_unitOf P)
    (contDiffOn_complex_star (contDiffOn_const.mul (contDiffOn_modeB P f a hp))))

lemma smoothMat_avgPair {P : Params} (hP : P.Valid) {h₀ : ℝ} {S : Setup d} (hS : S.Meets P h₀)
    {i : AvgIdx d S.M} (hi : i ∈ avgIdx S.M S.Λ) : SmoothMat (Setup.domain P) (avgPair S i) := by
  intro μ ν
  simp only [avgIdx, modeIdx, Finset.mem_product, Finset.mem_univ, true_and, and_true] at hi
  change ContDiffOn ℝ ∞ (fun x => modeCol S.f S.L (S.c i.1) i.2.1 x μ *
    star (modeCol S.f S.L (S.c i.1) i.2.2 x ν)) _
  exact (contDiffOn_modeCol hS.chart _ (height_pos_of_meets hP hS hi.1) μ).mul
    (contDiffOn_quaternion_star
      (contDiffOn_modeCol hS.chart _ (height_pos_of_meets hP hS hi.2) ν))

lemma smoothMat_avgMat {P : Params} (hP : P.Valid) {h₀ : ℝ} {S : Setup d} (hS : S.Meets P h₀)
    [IsFiniteMeasure (avgMeasure d S.h S.ρ)] : SmoothMat (Setup.domain P) S.avgMat := by
  rw [funext (avgMat_eq S)]
  exact smoothMat_sum _ _ fun i hi => smoothMat_avgPair hP hS hi

lemma smoothMat_mooreCof {P : Params} {h₀ : ℝ} {S : Setup d} (hS : S.Meets P h₀) :
    SmoothMat (Setup.domain P) fun x => mooreCof (hessQ S.wall x) :=
  contDiffOn_mooreCof fun μ ν =>
    contDiffOn_hessQ (Setup.isOpen_domain P) (Setup.smooth_wall_back hS).1 μ ν

/-- The cutoff as a function of `|Φ|²`. -/
noncomputable def cutFun (b t : ℝ) : ℝ :=
  Real.smoothTransition ((1 / 400 - t / b ^ 2) / (1 / 400 - 1 / 10000))

lemma contDiff_cutFun (b : ℝ) : ContDiff ℝ ∞ (cutFun b) := by
  unfold cutFun
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

lemma b_pos_of_meets {P : Params} {h₀ : ℝ} {S : Setup d} (hS : S.Meets P h₀) : 0 < S.b :=
  Real.rpow_pos_of_pos hS.h_pos _

lemma cut_eq_cutFun (S : Setup d) (x : Slot (d + 2)) :
    S.cut x = cutFun S.b (‖passiveVar S.L x‖ ^ 2) := by
  rw [Setup.cut, cutFun, Setup.qVar, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma contDiffOn_normSq_passiveVar {P : Params} {h₀ : ℝ} {S : Setup d} (hS : S.Meets P h₀) :
    ContDiffOn ℝ ∞ (fun x => ‖passiveVar S.L x‖ ^ 2) (Setup.domain P) := by
  have hl : S.lam ≠ 0 := (pow_pos (inv_pos.2 hS.h_pos) _).ne'
  have h : (fun x => ‖passiveVar S.L x‖ ^ 2) = fun x => S.lam⁻¹ * S.back x := by
    funext x
    rw [Setup.back, inv_mul_cancel_left₀ hl]
  rw [h]
  exact contDiffOn_const.mul (Setup.smooth_wall_back hS).2.1

lemma contDiffOn_cut {P : Params} {h₀ : ℝ} {S : Setup d} (hS : S.Meets P h₀) :
    ContDiffOn ℝ ∞ S.cut (Setup.domain P) := by
  rw [funext (cut_eq_cutFun S)]
  exact (contDiff_cutFun S.b).comp_contDiffOn (contDiffOn_normSq_passiveVar hS)

lemma cut_nonneg (S : Setup d) (x : Slot (d + 2)) : 0 ≤ S.cut x :=
  Real.smoothTransition.nonneg _

lemma cut_le_one (S : Setup d) (x : Slot (d + 2)) : S.cut x ≤ 1 :=
  Real.smoothTransition.le_one _

/-! ### Positivity and tangency of the average -/

section average

variable (S : Setup d) [IsFiniteMeasure (avgMeasure d S.h S.ρ)] (x : Slot (d + 2))

lemma map_avgMat_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : QMat (d + 2) →ₗ[ℝ] E) (hT : ∀ a, T (waveMat S.f S.L S.Λ a x) = 0) :
    T (S.avgMat x) = 0 := by
  rw [map_avgMat]
  simp [hT]

lemma isHermitian_avgMat : (S.avgMat x).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => sub_eq_zero.1 ?_
  let T : QMat (d + 2) →ₗ[ℝ] ℍ[ℝ] :=
    { toFun := fun A => star (A j i) - A i j
      map_add' := fun A B => by
        simp only [Matrix.add_apply, star_add]
        abel
      map_smul' := fun r A => by
        simp only [Matrix.smul_apply, Quaternion.star_smul, smul_sub, RingHom.id_apply] }
  exact map_avgMat_eq_zero S x T fun a =>
    sub_eq_zero.2 ((isHermitian_qOuter (waveCol S.f S.L S.Λ a x)).apply i j)

/-- The form of a matrix at a vector as a linear map in the matrix. -/
def qFormL {m : ℕ} (y : Fin m → ℍ[ℝ]) : QMat m →ₗ[ℝ] ℝ where
  toFun A := qForm A y
  map_add' A B := qForm_add A B y
  map_smul' r A := qForm_smul r A y

lemma qForm_avgMat (y : Fin (d + 2) → ℍ[ℝ]) :
    qForm (S.avgMat x) y = ∫ q, ∑ j, qForm (waveMat S.f S.L S.Λ (twist q (S.c j)) x) y
      ∂(avgMeasure d S.h S.ρ) := map_avgMat S x (qFormL y)

lemma qPos_avgMat : QPos (S.avgMat x) := by
  refine ⟨isHermitian_avgMat S x, fun y => ?_⟩
  rw [qForm_avgMat]
  exact integral_nonneg fun q => Finset.sum_nonneg fun j _ => (qPos_qOuter _).2 y

lemma avgMat_mulVec_eq_zero (w : Fin (d + 2) → ℍ[ℝ])
    (hw : ∀ a, waveMat S.f S.L S.Λ a x *ᵥ w = 0) : S.avgMat x *ᵥ w = 0 := by
  let T : QMat (d + 2) →ₗ[ℝ] (Fin (d + 2) → ℍ[ℝ]) :=
    { toFun := fun A => A *ᵥ w
      map_add' := fun A B => Matrix.add_mulVec A B w
      map_smul' := fun r A => Matrix.smul_mulVec r A w }
  exact map_avgMat_eq_zero S x T hw

end average

lemma waveMat_zero_zero (f : Space d → ℝ) (L : CSpace d → ℂ) (Λ : Finset (Space (d + 1)))
    (a : Space (d + 1) → ℂ) {x : Slot (d + 2)} (hx : tauOf x ≠ 0) :
    waveMat f L Λ a x 0 0 = ((‖∑ ξ ∈ Λ, modeB f a x ξ‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  have h : waveCol f L Λ a x 0 = iotaE (unitOf x) (star (∑ ξ ∈ Λ, modeB f a x ξ)) := by
    rw [star_sum, iotaE_sum_right]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    simp [liftCol, embK_one_current]
  rw [waveMat, qOuter, vecMulVec_apply, Pi.star_apply, h, Quaternion.self_mul_star,
    normSq_iotaE (norm_unitOf hx), norm_star]

lemma avgMat_zero_zero (S : Setup d) [IsFiniteMeasure (avgMeasure d S.h S.ρ)] {x : Slot (d + 2)}
    (hx : tauOf x ≠ 0) : S.avgMat x 0 0 = ((S.avgDensity x : ℝ) : ℍ[ℝ]) := by
  have h1 : ∀ r : ℝ, (r : ℍ[ℝ]) = r • (1 : ℍ[ℝ]) := fun r => by ext <;> simp
  rw [Setup.avgDensity, h1, ← integral_smul_const]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [waveMat_zero_zero S.f S.L S.Λ _ hx, h1, Finset.sum_smul]

lemma avgDensity_nonneg (S : Setup d) (x : Slot (d + 2)) : 0 ≤ S.avgDensity x :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => by positivity

end CurrentAux

end ReverseSquareKnapp
