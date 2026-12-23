-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.FiberAlgebra
public import ReverseSquareKnapp.Energy.Current.Linear

/-! # The modes and the columns of the current: smoothness and periodicity -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

namespace CurrentAux

/-! ### The embeddings of the complex plane -/

lemma embK_eq (w : ℂ) : embK w = w.re • (1 : ℍ[ℝ]) + w.im • qUnit 3 := by
  ext <;> simp [embK, qUnit]

lemma iotaE_eq (e w : ℂ) : iotaE e w =
    w.re • (1 : ℍ[ℝ]) + (w.im * e.re) • qUnit 1 + (w.im * e.im) • qUnit 2 := by
  ext <;> simp [iotaE, qUnit]

lemma embK_one_current : embK 1 = 1 := by ext <;> simp [embK]

lemma iotaE_zero_right (e : ℂ) : iotaE e 0 = 0 := by ext <;> simp [iotaE]

lemma iotaE_add_right (e w z : ℂ) : iotaE e (w + z) = iotaE e w + iotaE e z := by
  ext <;> simp [iotaE] <;> ring

lemma iotaE_sum_right (e : ℂ) {ι : Type*} (I : Finset ι) (w : ι → ℂ) :
    iotaE e (∑ i ∈ I, w i) = ∑ i ∈ I, iotaE e (w i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [iotaE_zero_right]
  | insert i I hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, iotaE_add_right, ih]

lemma iotaE_smul_right (e : ℂ) (r : ℝ) (w : ℂ) : iotaE e ((r : ℂ) * w) = r • iotaE e w := by
  ext <;> simp [iotaE] <;> ring

lemma normSq_iotaE {e : ℂ} (he : ‖e‖ = 1) (w : ℂ) : Quaternion.normSq (iotaE e w) = ‖w‖ ^ 2 := by
  have h1 : e.re ^ 2 + e.im ^ 2 = 1 := by
    have := Complex.sq_norm e
    rw [he, Complex.normSq_apply] at this
    nlinarith
  rw [Quaternion.normSq_def', Complex.sq_norm, Complex.normSq_apply]
  simp only [iotaE]
  linear_combination w.im ^ 2 * h1

lemma normSq_embK_current (w : ℂ) : Quaternion.normSq (embK w) = ‖w‖ ^ 2 := by
  rw [Quaternion.normSq_def', Complex.sq_norm, Complex.normSq_apply]
  simp only [embK]
  ring

section smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

lemma contDiffOn_embK {w : E → ℂ} (hw : ContDiffOn ℝ ∞ w s) :
    ContDiffOn ℝ ∞ (fun x => embK (w x)) s := by
  simp only [embK_eq]
  exact ((Complex.reCLM.contDiff.comp_contDiffOn hw).smul contDiffOn_const).add
    ((Complex.imCLM.contDiff.comp_contDiffOn hw).smul contDiffOn_const)

lemma contDiffOn_iotaE {e w : E → ℂ} (he : ContDiffOn ℝ ∞ e s) (hw : ContDiffOn ℝ ∞ w s) :
    ContDiffOn ℝ ∞ (fun x => iotaE (e x) (w x)) s := by
  simp only [iotaE_eq]
  have h1 := Complex.reCLM.contDiff.comp_contDiffOn hw
  have h2 := Complex.imCLM.contDiff.comp_contDiffOn hw
  have h3 := Complex.reCLM.contDiff.comp_contDiffOn he
  have h4 := Complex.imCLM.contDiff.comp_contDiffOn he
  exact ((h1.smul contDiffOn_const).add ((h2.mul h3).smul contDiffOn_const)).add
    ((h2.mul h4).smul contDiffOn_const)

lemma contDiffOn_quaternion_star {p : E → ℍ[ℝ]} (hp : ContDiffOn ℝ ∞ p s) :
    ContDiffOn ℝ ∞ (fun x => star (p x)) s := by
  let T : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun r q => Quaternion.star_smul r q }
  exact (LinearMap.toContinuousLinearMap T).contDiff.comp_contDiffOn hp

lemma contDiffOn_complex_star {p : E → ℂ} (hp : ContDiffOn ℝ ∞ p s) :
    ContDiffOn ℝ ∞ (fun x => star (p x)) s :=
  (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp_contDiffOn hp

end smooth

lemma contDiffOn_div_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {p q : E → ℂ} (hp : ContDiffOn ℝ ∞ p s) (hq : ContDiffOn ℝ ∞ q s) (h0 : ∀ x ∈ s, q x ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => p x / q x) s := by
  simp only [div_eq_mul_inv]
  exact hp.mul (hq.inv h0)

/-! ### The coordinates -/

lemma contDiff_auxPart_current {m : ℕ} (i : Fin m) :
    ContDiff ℝ ∞ fun x : Slot m => auxPart x i := by
  have h : (fun x : Slot m => auxPart x i) = fun x =>
      ((x (i, 1) : ℝ) : ℂ) + ((x (i, 2) : ℝ) : ℂ) * I := by
    funext x
    apply Complex.ext <;> simp [auxPart]
  rw [h]
  exact (Complex.ofRealCLM.contDiff.comp (by fun_prop)).add
    ((Complex.ofRealCLM.contDiff.comp (by fun_prop)).mul contDiff_const)

lemma contDiff_tauOf : ContDiff ℝ ∞ (tauOf : Slot (d + 2) → ℂ) := contDiff_auxPart_current 0

lemma contDiffOn_slopeVar (P : Params) :
    ContDiffOn ℝ ∞ (slopeVar : Slot (d + 2) → CSpace d) (Setup.domain P) := by
  rw [contDiffOn_piLp]
  intro j
  exact contDiffOn_div_complex (contDiff_auxPart_current _).contDiffOn contDiff_tauOf.contDiffOn
    fun x hx => hx.1

lemma contDiffOn_norm_tauOf (P : Params) :
    ContDiffOn ℝ ∞ (fun x : Slot (d + 2) => ‖tauOf x‖) (Setup.domain P) :=
  contDiff_tauOf.contDiffOn.norm ℝ fun _ hx => hx.1

lemma contDiffOn_unitOf (P : Params) :
    ContDiffOn ℝ ∞ (unitOf : Slot (d + 2) → ℂ) (Setup.domain P) := by
  have h : ContDiffOn ℝ ∞ (fun x : Slot (d + 2) => ((‖tauOf x‖ : ℝ) : ℂ)) (Setup.domain P) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_norm_tauOf P)
  refine contDiffOn_div_complex contDiff_tauOf.contDiffOn h fun x hx => ?_
  exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx.1)

lemma norm_unitOf {x : Slot (d + 2)} (hx : tauOf x ≠ 0) : ‖unitOf x‖ = 1 := by
  rw [unitOf, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hx)]

/-! ### Smoothness of the modes -/

lemma contDiffOn_invForm (f : Space d → ℝ) (v : Space d) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {y : E → CSpace d} (hy : ContDiffOn ℝ ∞ y s) :
    ContDiffOn ℝ ∞ (fun x => invForm f v (y x)) s := by
  unfold invForm
  have hy' := (contDiffOn_piLp 2).1 hy
  refine Complex.reCLM.contDiff.comp_contDiffOn
    (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_)
  exact ((contDiffOn_complex_star (hy' i)).mul contDiffOn_const).mul (hy' j)

lemma contDiffOn_gaussWeight (P : Params) (f : Space d → ℝ) {ξ : Space (d + 1)}
    (hξ : 0 < height ξ) :
    ContDiffOn ℝ ∞ (fun x : Slot (d + 2) => gaussWeight f ‖tauOf x‖ (slopeVar x) ξ)
      (Setup.domain P) := by
  unfold gaussWeight
  have hs := contDiffOn_norm_tauOf (d := d) P
  refine ContDiffOn.mul (ContDiffOn.rpow_const_of_ne (contDiffOn_const.div hs fun x hx => ?_)
    fun x hx => ?_) ?_
  · exact norm_ne_zero_iff.2 hx.1
  · exact (div_pos hξ (norm_pos_iff.2 hx.1)).ne'
  · refine Real.contDiff_exp.comp_contDiffOn (ContDiffOn.mul ?_ ?_)
    · exact ((contDiffOn_const.mul hs).div_const 2).neg
    · exact contDiffOn_invForm f _ ((contDiffOn_slopeVar P).sub contDiffOn_const)

lemma contDiff_posPart_fiberPart {m : ℕ} :
    ContDiff ℝ ∞ fun x : Slot (m + 1) => posPart (fiberPart x) := by
  rw [contDiff_piLp]
  intro i
  change ContDiff ℝ ∞ fun x : Slot (m + 1) => x (i.succ, 0)
  fun_prop

lemma contDiffOn_modeB (P : Params) (f : Space d → ℝ) (a : Space (d + 1) → ℂ) {ξ : Space (d + 1)}
    (hξ : 0 < height ξ) :
    ContDiffOn ℝ ∞ (fun x : Slot (d + 2) => modeB f a x ξ) (Setup.domain P) := by
  unfold modeB
  refine (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_gaussWeight P f hξ)).mul
    (contDiffOn_const.mul ?_)
  refine (Complex.contDiff_exp (𝕜 := ℝ)).comp_contDiffOn (contDiffOn_const.mul ?_)
  refine Complex.ofRealCLM.contDiff.comp_contDiffOn (ContDiff.contDiffOn ?_)
  exact (contDiff_posPart_fiberPart.inner ℝ contDiff_const).sub
    ((by fun_prop : ContDiff ℝ ∞ fun x : Slot (d + 2) => x (0, 0)).mul contDiff_const)

lemma contDiffOn_chart {P : Params} {f : Space d → ℝ} {L : CSpace d → ℂ} (hf : IsChart P f L) :
    ContDiffOn ℝ ∞ (fun x : Slot (d + 2) => L (slopeVar x)) (Setup.domain P) :=
  (hf.holomorphic.restrict_scalars ℝ).comp (contDiffOn_slopeVar P) fun x hx => by
    simpa using hx.2

lemma contDiffOn_chart_deriv {P : Params} {f : Space d → ℝ} {L : CSpace d → ℂ}
    (hf : IsChart P f L) {w : Slot (d + 2) → CSpace d} (hw : ContDiffOn ℝ ∞ w (Setup.domain P)) :
    ContDiffOn ℝ ∞ (fun x : Slot (d + 2) => fderiv ℂ L (slopeVar x) (w x)) (Setup.domain P) := by
  have h1 : ContDiffOn ℂ ∞ (fderiv ℂ L) (Metric.ball 0 P.ϱ) :=
    hf.holomorphic.fderiv_of_isOpen Metric.isOpen_ball (by simp)
  have h2 : ContDiffOn ℝ ∞ (fun x : Slot (d + 2) => fderiv ℂ L (slopeVar x)) (Setup.domain P) :=
    (h1.restrict_scalars ℝ).comp (contDiffOn_slopeVar P) fun x hx => by simpa using hx.2
  exact ((ContinuousLinearMap.restrictScalarsL ℂ (CSpace d) ℂ ℝ ℝ).contDiff.comp_contDiffOn
    h2).clm_apply hw

lemma contDiffOn_liftCol {P : Params} {f : Space d → ℝ} {L : CSpace d → ℂ} (hf : IsChart P f L)
    (v : Space d) (μ : Fin (d + 2)) :
    ContDiffOn ℝ ∞ (fun x : Slot (d + 2) => liftCol f L v x μ) (Setup.domain P) := by
  unfold liftCol
  refine Fin.cases ?_ (fun i => ?_) μ
  · simpa using contDiffOn_const
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.cons_succ, Fin.snoc_last]
      exact (contDiffOn_chart hf).add (contDiffOn_const.mul
        (contDiffOn_chart_deriv hf (contDiffOn_const.sub (contDiffOn_slopeVar P))))
    · simp only [Fin.cons_succ, Fin.snoc_castSucc]
      have h : ContDiffOn ℝ ∞ (fun x : Slot (d + 2) => slopeVar x j) (Setup.domain P) :=
        (contDiffOn_piLp 2).1 (contDiffOn_slopeVar P) j
      exact contDiffOn_div_complex (h.add contDiffOn_const) contDiffOn_const fun _ _ => two_ne_zero

end CurrentAux

end ReverseSquareKnapp
