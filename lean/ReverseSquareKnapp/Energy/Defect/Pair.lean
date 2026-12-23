-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Defect.Lines

/-! # The column divergence of a product -/
@[expose] public section

namespace ReverseSquareKnapp.Defect

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {m d : ℕ}

/-! ### Products of two modes along lines -/

lemma iotaE_add_defect (e z w : ℂ) : iotaE e (z + w) = iotaE e z + iotaE e w := by
  ext <;> simp [iotaE, add_mul]

lemma starModule_quaternion_defect : StarModule ℝ ℍ[ℝ] :=
  ⟨fun c q => by simp⟩

lemma hasDerivAt_iotaE {e g : ℝ → ℂ} {e' g' : ℂ} {t : ℝ} (he : HasDerivAt e e' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun r => iotaE (e r) (g r))
      (iotaE (e t) g' + (g t).im • (embK e' * qUnit 1)) t := by
  simp only [iotaE_eq_defect]
  have h1 : HasDerivAt (fun r => (g r).re) g'.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg
  have h2 : HasDerivAt (fun r => (g r).im) g'.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hg
  have h3 : HasDerivAt (fun r => embK (e r)) (embK e') t :=
    embKLin.hasFDerivAt.comp_hasDerivAt t he
  refine ((h1.smul_const (1 : ℍ[ℝ])).add (h2.smul (h3.mul_const (qUnit 1)))).congr_deriv ?_
  abel

lemma differentiableAt_iotaE {e g : Slot m → ℂ} {x : Slot m} (he : DifferentiableAt ℝ e x)
    (hg : DifferentiableAt ℝ g x) : DifferentiableAt ℝ (fun y => iotaE (e y) (g y)) x := by
  simp only [iotaE_eq_defect]
  have h1 : DifferentiableAt ℝ (fun y => (g y).re) x := Complex.reCLM.differentiableAt.comp x hg
  have h2 : DifferentiableAt ℝ (fun y => (g y).im) x := Complex.imCLM.differentiableAt.comp x hg
  have h3 : DifferentiableAt ℝ (fun y => embK (e y)) x := embKLin.differentiableAt.comp x he
  exact (h1.smul_const (1 : ℍ[ℝ])).add (h2.smul (h3.mul_const (qUnit 1)))

/-- The product `ι_e(c conj(B_ξ) B_ξ') conj(K(W))`. -/
noncomputable def pairFun (f : Space d → ℝ) (a : Space (d + 1) → ℂ) (ξ ξ' : Space (d + 1)) (c : ℂ)
    (K : CSpace d → ℂ) (y : Slot (d + 2)) : ℍ[ℝ] :=
  iotaE (unitOf y) (c * (star (modeB f a y ξ) * modeB f a y ξ')) * star (embK (K (slopeVar y)))

lemma hasDerivAt_comp_slopeVar {K : CSpace d → ℂ} {x : Slot (d + 2)} (hx : tauOf x ≠ 0)
    (hK : DifferentiableAt ℂ K (slopeVar x)) (u : Slot (d + 2)) :
    HasDerivAt (fun t : ℝ => K (slopeVar (x + t • u))) (fderiv ℂ K (slopeVar x) (slopeRate x u))
      0 := by
  have h1 : HasFDerivAt K ((fderiv ℂ K (slopeVar x)).restrictScalars ℝ)
      (slopeVar (x + (0 : ℝ) • u)) := by
    rw [zero_smul, add_zero]
    exact hK.hasFDerivAt.restrictScalars ℝ
  exact h1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_slopeVar_line hx u)

lemma differentiableAt_embK_comp {K : CSpace d → ℂ} {x : Slot (d + 2)} (hx : tauOf x ≠ 0)
    (hK : DifferentiableAt ℂ K (slopeVar x)) :
    DifferentiableAt ℝ (fun y => embK (K (slopeVar y))) x :=
  embKLin.differentiableAt.comp x
    (DifferentiableAt.comp x (hK.restrictScalars ℝ) (differentiableAt_slopeVar hx))

lemma fderiv_embK_comp {K : CSpace d → ℂ} {x : Slot (d + 2)} (hx : tauOf x ≠ 0)
    (hK : DifferentiableAt ℂ K (slopeVar x)) (u : Slot (d + 2)) :
    fderiv ℝ (fun y => embK (K (slopeVar y))) x u =
      embK (fderiv ℂ K (slopeVar x) (slopeRate x u)) :=
  fderiv_eq_of_line (differentiableAt_embK_comp hx hK)
    (embKLin.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_comp_slopeVar hx hK u))

lemma differentiableAt_pairFun (f : Space d → ℝ) (a : Space (d + 1) → ℂ) {ξ ξ' : Space (d + 1)}
    (hξ : 0 < height ξ) (hξ' : 0 < height ξ') (c : ℂ) {K : CSpace d → ℂ} {x : Slot (d + 2)}
    (hx : tauOf x ≠ 0) (hK : DifferentiableAt ℂ K (slopeVar x)) :
    DifferentiableAt ℝ (pairFun f a ξ ξ' c K) x := by
  have := starModule_quaternion_defect
  have h1 : DifferentiableAt ℝ (fun y => star (embK (K (slopeVar y)))) x :=
    (differentiableAt_embK_comp hx hK).star
  exact (differentiableAt_iotaE (differentiableAt_unitOf hx)
    (((differentiableAt_modeB f a hx hξ).star.fun_mul
      (differentiableAt_modeB f a hx hξ')).const_mul c)).fun_mul h1

lemma hasDerivAt_pairFun_line {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (a : Space (d + 1) → ℂ)
    {ξ ξ' : Space (d + 1)} (hξ : 0 < height ξ) (hξ' : 0 < height ξ') (c : ℂ) {K : CSpace d → ℂ}
    {x : Slot (d + 2)} (hx : tauOf x ≠ 0) (hK : DifferentiableAt ℂ K (slopeVar x))
    {u : Slot (d + 2)}
    (hu : slopeRate x u =
      (tauOf u / tauOf x / 2) • (toC (gradient f (slope ξ)) - slopeVar x)) :
    HasDerivAt (fun t : ℝ => pairFun f a ξ ξ' c K (x + t • u))
      (lineVal (unitOf x) (c * (star (modeB f a x ξ) * modeB f a x ξ')) (K (slopeVar x))
          (fderiv ℂ K (slopeVar x) (toC (gradient f (slope ξ)) - slopeVar x))
          (mixForm f (slope ξ) (slope ξ') (slopeVar x)) d (height ξ') ‖tauOf x‖
          (tauOf u / tauOf x) +
        (modePhase f ξ' u - modePhase f ξ u) •
          (iotaE (unitOf x) (I * (c * (star (modeB f a x ξ) * modeB f a x ξ'))) *
            star (embK (K (slopeVar x))))) 0 := by
  have h1 := ((hasDerivAt_modeB_line hf a hx (slope ξ) hξ hu).star.fun_mul
    (hasDerivAt_modeB_line hf a hx (slope ξ) hξ' hu)).const_mul c
  have h2 := hasDerivAt_iotaE (hasDerivAt_unitOf_line hx u) h1
  have := starModule_quaternion_defect
  have h3 : HasDerivAt (fun t : ℝ => star (embK (K (slopeVar (x + t • u))))) _ 0 :=
    (embKLin.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_comp_slopeVar hx hK u)).star
  refine (h2.fun_mul h3).congr_deriv ?_
  simp only [zero_smul, add_zero, mixForm_self, star_zero, mul_zero, Complex.zero_re, sub_zero]
  rw [hu, map_smul, smul_eq_mul, embKLin_apply, lineVal]
  generalize modeB f a x ξ = B
  generalize modeB f a x ξ' = B'
  set N := (tauOf u / tauOf x * star (mixForm f (slope ξ) (slope ξ') (slopeVar x))).re
  generalize modePhase f ξ' u = θ'
  generalize modePhase f ξ u = θ
  generalize tauOf u / tauOf x = ζ
  have h4 : c * (star (B * ((-(d / 2) * ζ.re : ℝ) + I * θ)) * B' +
      star B * (B' * ((-(d / 2) * ζ.re - height ξ' / 2 * ‖tauOf x‖ * N : ℝ) + I * θ'))) =
      (-d * ζ.re - height ξ' / 2 * ‖tauOf x‖ * N : ℝ) • (c * (star B * B')) +
        (θ' - θ) • (I * (c * (star B * B'))) := by
    simp only [Complex.real_smul, star_mul', star_add, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast
    ring
  rw [h4, iotaE_add_defect, iotaE_real_defect _ (θ' - θ)]
  simp only [add_mul, smul_mul_assoc]
  abel

/-! ### The column divergence -/

/-- The quaternionic divergence `∑ ē_α ∂_{μα} F_μ` of a column. -/
noncomputable def slotDiv (F : Slot m → Fin m → ℍ[ℝ]) (x : Slot m) : ℍ[ℝ] :=
  ∑ μ, ∑ α, star (slotUnit α) * slotDeriv μ α (fun y => F y μ) x

lemma star_slotUnit_zero : star (slotUnit 0) = 1 := by
  ext <;> simp [slotUnit, qUnit]

lemma star_slotUnit_one : star (slotUnit 1) = -(qUnit 1) := by
  ext <;> simp [slotUnit, qUnit]

lemma star_slotUnit_two : star (slotUnit 2) = qUnit 1 * embK I := by
  ext <;> simp [slotUnit, qUnit, embK]

/-- The auxiliary part of the divergence of a product by a vector `V` in terms of the derivatives
in the directions `V` and `kV`. -/
lemma sum_aux_derivative (V : Fin m → ℂ) (D : Slot m →L[ℝ] ℍ[ℝ]) :
    ∑ μ, (star (slotUnit 1) * (embK (V μ) * D (EuclideanSpace.single (μ, 1) 1)) +
        star (slotUnit 2) * (embK (V μ) * D (EuclideanSpace.single (μ, 2) 1))) =
      -(qUnit 1) * (D (auxDir V) - embK I * D (auxDir (I • V))) := by
  rw [auxDir_eq_sum, auxDir_eq_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [star_slotUnit_one, star_slotUnit_two]
  simp only [map_add, map_smul]
  generalize D (EuclideanSpace.single (μ, 1) 1) = p
  generalize D (EuclideanSpace.single (μ, 2) 1) = q
  ext <;> simp [qUnit, embK] <;> ring

/-- The divergence of the product of a column in the auxiliary plane by a scalar function. -/
lemma slotDiv_embK_mul {V : Slot m → Fin m → ℂ} {G : Slot m → ℍ[ℝ]} {x : Slot m}
    (hV : ∀ μ, DifferentiableAt ℝ (fun y => embK (V y μ)) x) (hG : DifferentiableAt ℝ G x) :
    slotDiv (fun y μ => embK (V y μ) * G y) x =
      slotDiv (fun y μ => embK (V y μ)) x * G x +
        ∑ μ, embK (V x μ) * fderiv ℝ G x (EuclideanSpace.single (μ, 0) 1) +
        -(qUnit 1) * (fderiv ℝ G x (auxDir (V x)) -
          embK I * fderiv ℝ G x (auxDir (I • V x))) := by
  rw [← sum_aux_derivative, slotDiv, slotDiv, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h1 : ∀ α, slotDeriv μ α (fun y => embK (V y μ) * G y) x =
      embK (V x μ) * fderiv ℝ G x (EuclideanSpace.single (μ, α) 1) +
        slotDeriv μ α (fun y => embK (V y μ)) x * G x := fun α => by
    unfold slotDeriv
    rw [fderiv_fun_mul' (hV μ) hG]
    simp
  simp only [h1, Fin.sum_univ_three, star_slotUnit_zero, one_mul, mul_add, add_mul, mul_assoc]
  abel

lemma slotDiv_congr {F G : Slot m → Fin m → ℍ[ℝ]} {x : Slot m} (h : F =ᶠ[𝓝 x] G) :
    slotDiv F x = slotDiv G x := by
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => ?_
  have h1 : (fun y => F y μ) =ᶠ[𝓝 x] fun y => G y μ := h.mono fun y hy => congrFun hy μ
  rw [slotDeriv, slotDeriv, h1.fderiv_eq]

lemma slotDiv_sum {ι : Type*} (S : Finset ι) {F : ι → Slot m → Fin m → ℍ[ℝ]} {x : Slot m}
    (h : ∀ i ∈ S, ∀ μ, DifferentiableAt ℝ (fun y => F i y μ) x) :
    slotDiv (fun y μ => ∑ i ∈ S, F i y μ) x = ∑ i ∈ S, slotDiv (F i) x := by
  symm
  unfold slotDiv
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  unfold slotDeriv
  rw [fderiv_fun_sum fun i hi => h i hi μ]
  simp

end ReverseSquareKnapp.Defect
