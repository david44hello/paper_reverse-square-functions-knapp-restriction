-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Slots
public import ReverseSquareKnapp.Energy.MooreMore

/-! # The Hessian of the product of the defining function with a slowly varying positive function -/
@[expose] public section

namespace ReverseSquareKnapp.InitialStep

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal ContDiff Quaternion

variable {m : ℕ}

theorem norm_star_dotProduct_sq_le (v y : Fin m → ℍ[ℝ]) {a : ℝ} (hv : ∀ i, ‖v i‖ ≤ a) :
    ‖star v ⬝ᵥ y‖ ^ 2 ≤ a ^ 2 * m * ∑ i, ‖y i‖ ^ 2 := by
  have h1 : ‖star v ⬝ᵥ y‖ ≤ ∑ i, ‖v i‖ * ‖y i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Pi.star_apply, norm_star]
  have h2 : (∑ i, ‖v i‖ * ‖y i‖) ^ 2 ≤ (∑ i, ‖v i‖ ^ 2) * ∑ i, ‖y i‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ i, ‖v i‖ ^ 2 ≤ a ^ 2 * m := by
    calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin m, a ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hv i) 2
      _ = a ^ 2 * m := by simp [mul_comm]
  calc ‖star v ⬝ᵥ y‖ ^ 2 ≤ (∑ i, ‖v i‖ * ‖y i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))

theorem abs_qForm_le (A : QMat m) (y : Fin m → ℍ[ℝ]) {a : ℝ} (ha : 0 ≤ a) (hA : ∀ i j, ‖A i j‖ ≤ a) :
    |qForm A y| ≤ a * m * ∑ i, ‖y i‖ ^ 2 := by
  have h0 : ∀ q : ℍ[ℝ], |q.re| ≤ ‖q‖ := fun q => by
    rw [← Real.norm_eq_abs]
    have := abs_real_inner_le_norm q 1
    simpa [Quaternion.inner_def] using this
  have h1 : ‖star y ⬝ᵥ A *ᵥ y‖ ≤ ∑ i, ‖y i‖ * ∑ j, a * ‖y j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Pi.star_apply, norm_star]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    change ‖∑ j, A i j * y j‖ ≤ _
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _)
  have h2 : ∑ i, ‖y i‖ * ∑ j, a * ‖y j‖ = a * (∑ i, ‖y i‖) ^ 2 := by
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have h3 : (∑ i, ‖y i‖) ^ 2 ≤ m * ∑ i, ‖y i‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := fun i => ‖y i‖)
    simpa using this
  calc |qForm A y| ≤ ‖star y ⬝ᵥ A *ᵥ y‖ := h0 _
    _ ≤ a * (∑ i, ‖y i‖) ^ 2 := h1.trans h2.le
    _ ≤ a * (m * ∑ i, ‖y i‖ ^ 2) := mul_le_mul_of_nonneg_left h3 ha
    _ = _ := by ring

theorem abs_qForm_vecMulVec_le (v w y : Fin m → ℍ[ℝ]) :
    |qForm (vecMulVec v (star w)) y| ≤ ‖star v ⬝ᵥ y‖ * ‖star w ⬝ᵥ y‖ := by
  have h0 : ∀ q : ℍ[ℝ], |q.re| ≤ ‖q‖ := fun q => by
    rw [← Real.norm_eq_abs]
    have := abs_real_inner_le_norm q 1
    simpa [Quaternion.inner_def] using this
  have h1 : star y ⬝ᵥ vecMulVec v (star w) *ᵥ y = (star y ⬝ᵥ v) * (star w ⬝ᵥ y) := by
    simp only [dotProduct, mulVec, vecMulVec_apply]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [mul_assoc]
  calc |qForm (vecMulVec v (star w)) y| ≤ ‖(star y ⬝ᵥ v) * (star w ⬝ᵥ y)‖ := by
        rw [qForm, h1]
        exact h0 _
    _ = _ := by rw [norm_mul, star_dotProduct_eq_star y v, norm_star]

/-- The Hessian of `r V` is at least half of `V H(r)`. -/
theorem half_le_product {HV HR : QMat m} {gV gR y : Fin m → ℍ[ℝ]} {R V a C₀ : ℝ}
    (hR : |R| ≤ 1) (hV : 0 < V) (ha : 0 ≤ a) (hHV : ∀ i j, ‖HV i j‖ ≤ 18 * a ^ 2 * V)
    (hgV : ∀ i, ‖gV i‖ ≤ 3 * a * V) (hgR : ‖star gR ⬝ᵥ y‖ ^ 2 ≤ qForm HR y)
    (hy : ∑ i, ‖y i‖ ^ 2 ≤ C₀ * qForm HR y) (hsmall : 216 * a ^ 2 * m * C₀ ≤ 1) :
    V / 2 * qForm HR y ≤ qForm (R • HV + V • HR + vecMulVec gR (star gV) + vecMulVec gV (star gR)) y := by
  set q := qForm HR y with hq
  set N := ∑ i, ‖y i‖ ^ 2 with hN
  have hq0 : 0 ≤ q := (sq_nonneg _).trans hgR
  have hN0 : 0 ≤ N := by positivity
  have h1 := abs_qForm_le HV y (by positivity) hHV
  have h2 := norm_star_dotProduct_sq_le gV y hgV
  have h3 := abs_qForm_vecMulVec_le gR gV y
  have h4 := abs_qForm_vecMulVec_le gV gR y
  rw [qForm_add, qForm_add, qForm_add, qForm_smul, qForm_smul, ← hq]
  rw [← hN] at h1 h2
  set x := ‖star gR ⬝ᵥ y‖
  set w := ‖star gV ⬝ᵥ y‖
  have h5 : 2 * (x * w) ≤ V / 4 * x ^ 2 + 4 / V * w ^ 2 := by
    have h6 : 0 ≤ (V / 2 * x - 2 * w) ^ 2 / V := by positivity
    have h7 : (V / 2 * x - 2 * w) ^ 2 / V = V / 4 * x ^ 2 + 4 / V * w ^ 2 - 2 * (x * w) := by
      field_simp
      ring
    linarith
  have h8 : 4 / V * w ^ 2 ≤ 36 * a ^ 2 * m * N * V := by
    calc 4 / V * w ^ 2 ≤ 4 / V * ((3 * a * V) ^ 2 * m * N) := by gcongr
      _ = _ := by field_simp; ring
  have h9 : V / 4 * x ^ 2 ≤ V / 4 * q := by gcongr
  have h10 : |R * qForm HV y| ≤ 18 * a ^ 2 * V * m * N := by
    rw [abs_mul]
    calc |R| * |qForm HV y| ≤ 1 * (18 * a ^ 2 * V * m * N) := by gcongr
      _ = _ := one_mul _
  have h11 : 54 * a ^ 2 * m * N * V ≤ V / 4 * q := by
    calc 54 * a ^ 2 * m * N * V ≤ 54 * a ^ 2 * m * (C₀ * q) * V := by gcongr
      _ = (216 * a ^ 2 * m * C₀) * (V / 4 * q) := by ring
      _ ≤ 1 * (V / 4 * q) := by gcongr
      _ = _ := one_mul _
  have h12 := (abs_le.1 h10).1
  have h13 := (abs_le.1 h3).1
  have h14 := (abs_le.1 h4).1
  rw [mul_comm w x] at h14
  linarith

theorem norm_slotUnit (α : Fin 3) : ‖slotUnit α‖ = 1 := by
  have h : ‖slotUnit α‖ ^ 2 = 1 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self]
    fin_cases α <;> simp [slotUnit, qUnit, Quaternion.normSq_def']
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem norm_gradQ_le (u : Slot m → ℝ) (x : Slot m) {a : ℝ}
    (h : ∀ μ α, |slotDeriv μ α u x| ≤ a) (μ : Fin m) : ‖gradQ u x μ‖ ≤ 3 * a := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ α, ‖slotDeriv μ α u x • slotUnit α‖ ≤ ∑ _α : Fin 3, a :=
        Finset.sum_le_sum fun α _ => by
          rw [norm_smul, norm_slotUnit, mul_one]
          exact h μ α
    _ = 3 * a := by simp

theorem norm_hessQ_le (u : Slot m → ℝ) (x : Slot m) {a : ℝ}
    (h : ∀ μ α ν β, |slotDeriv μ α (slotDeriv ν β u) x| ≤ a) (μ ν : Fin m) :
    ‖hessQ u x μ ν‖ ≤ 9 * a := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ α, ‖∑ β, slotDeriv μ α (slotDeriv ν β u) x • (slotUnit α * star (slotUnit β))‖
      ≤ ∑ _α : Fin 3, ∑ _β : Fin 3, a :=
        Finset.sum_le_sum fun α _ => (norm_sum_le _ _).trans <| Finset.sum_le_sum fun β _ => by
          rw [norm_smul, norm_mul, norm_star, norm_slotUnit, norm_slotUnit, mul_one, mul_one]
          exact h μ α ν β
    _ = 9 * a := by simp; ring

/-- The bounds of the gradient and of the Hessian of a function of the real coordinates. -/
theorem comp_posPart_bounds {V : Space m → ℝ} (hV : ContDiff ℝ 2 V) {a₁ a₂ : ℝ} (Y : Slot m)
    (h1 : ‖fderiv ℝ V (posPart Y)‖ ≤ a₁) (h2 : ‖fderiv ℝ (fderiv ℝ V) (posPart Y)‖ ≤ a₂) :
    ContDiff ℝ 2 (fun Y : Slot m => V (posPart Y)) ∧
      (∀ μ, ‖gradQ (fun Y : Slot m => V (posPart Y)) Y μ‖ ≤ 3 * a₁) ∧
      ∀ μ ν, ‖hessQ (fun Y : Slot m => V (posPart Y)) Y μ ν‖ ≤ 9 * a₂ := by
  let P : Slot m →L[ℝ] Space m := LinearMap.toContinuousLinearMap
    { toFun := posPart
      map_add' := fun x y => by ext i; simp [posPart]
      map_smul' := fun c x => by ext i; simp [posPart] }
  have hP : ∀ Y, P Y = posPart Y := fun Y => rfl
  have hPe : ∀ μ α, ‖P (EuclideanSpace.single (μ, α) 1)‖ ≤ 1 := fun μ α => by
    rw [hP]
    by_cases hα : α = 0
    · have : posPart (EuclideanSpace.single (μ, α) (1 : ℝ) : Slot m) = EuclideanSpace.single μ 1 := by
        ext i
        simp [posPart, hα]
      rw [this]
      simp
    · have : posPart (EuclideanSpace.single (μ, α) (1 : ℝ) : Slot m) = 0 := by
        ext i
        simp [posPart, Ne.symm hα]
      rw [this]
      simp
  have hd1 : ∀ μ α, slotDeriv μ α (fun Y : Slot m => V (posPart Y)) =
      fun Y => fderiv ℝ V (posPart Y) (P (EuclideanSpace.single (μ, α) 1)) := fun μ α => by
    funext Y
    have h3 : HasFDerivAt (fun Y => V (P Y)) ((fderiv ℝ V (P Y)).comp P) Y :=
      (hV.differentiable two_ne_zero (P Y)).hasFDerivAt.comp Y P.hasFDerivAt
    change fderiv ℝ (fun Y => V (P Y)) Y _ = _
    rw [h3.fderiv]
    rfl
  have hV1 : ContDiff ℝ 1 (fderiv ℝ V) := hV.fderiv_right (by norm_num)
  have hd2 : ∀ μ α ν β, slotDeriv μ α (slotDeriv ν β (fun Y : Slot m => V (posPart Y))) Y =
      fderiv ℝ (fderiv ℝ V) (posPart Y) (P (EuclideanSpace.single (μ, α) 1))
        (P (EuclideanSpace.single (ν, β) 1)) := fun μ α ν β => by
    rw [hd1]
    have h3 : HasFDerivAt (fun Y => fderiv ℝ V (P Y)) ((fderiv ℝ (fderiv ℝ V) (P Y)).comp P) Y :=
      (hV1.differentiable one_ne_zero (P Y)).hasFDerivAt.comp Y P.hasFDerivAt
    have h4 := h3.clm_apply (hasFDerivAt_const (P (EuclideanSpace.single (ν, β) (1 : ℝ))) Y)
    change fderiv ℝ (fun Y => fderiv ℝ V (P Y) (P (EuclideanSpace.single (ν, β) 1))) Y _ = _
    rw [h4.fderiv]
    simp [hP]
  have ha₁ : 0 ≤ a₁ := (norm_nonneg _).trans h1
  have ha₂ : 0 ≤ a₂ := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ V) (posPart Y))) h2
  refine ⟨hV.comp P.contDiff, norm_gradQ_le _ _ fun μ α => ?_, norm_hessQ_le _ _ fun μ α ν β => ?_⟩
  · rw [hd1, ← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    calc _ ≤ a₁ * 1 := mul_le_mul h1 (hPe μ α) (norm_nonneg _) ha₁
      _ = a₁ := mul_one _
  · rw [hd2, ← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    calc _ ≤ a₂ * 1 * 1 := by
          gcongr
          · exact hPe μ α
          · exact hPe ν β
      _ = a₂ := by ring

end ReverseSquareKnapp.InitialStep
