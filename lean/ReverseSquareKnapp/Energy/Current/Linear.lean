-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Slots

/-! # Linearity of the divergences on finite sums with constant coefficients -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

namespace CurrentAux

variable {m : ℕ}

/-- A field of matrices with smooth entries on `D`. -/
def SmoothMat (D : Set (Slot m)) (A : Slot m → QMat m) : Prop :=
  ∀ μ ν, ContDiffOn ℝ ∞ (fun x => A x μ ν) D

section deriv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set (Slot m)}

lemma differentiableAt_of_smooth (hD : IsOpen D) {f : Slot m → F} (hf : ContDiffOn ℝ ∞ f D)
    {x : Slot m} (hx : x ∈ D) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp)

lemma slotDeriv_congr {f g : Slot m → F} {x : Slot m} (h : f =ᶠ[𝓝 x] g) (μ : Fin m) (α : Fin 3) :
    slotDeriv μ α f x = slotDeriv μ α g x := by
  rw [slotDeriv, slotDeriv, h.fderiv_eq]

lemma contDiffOn_slotDeriv (hD : IsOpen D) {f : Slot m → F} (hf : ContDiffOn ℝ ∞ f D) (μ : Fin m)
    (α : Fin 3) : ContDiffOn ℝ ∞ (slotDeriv μ α f) D :=
  (hf.fderiv_of_isOpen hD (m := ∞) (by simp)).clm_apply contDiffOn_const

lemma slotDeriv_sum_smul {ι : Type*} (I : Finset ι) (c : ι → ℝ) {f : ι → Slot m → F} {x : Slot m}
    (hf : ∀ i ∈ I, DifferentiableAt ℝ (f i) x) (μ : Fin m) (α : Fin 3) :
    slotDeriv μ α (fun y => ∑ i ∈ I, c i • f i y) x = ∑ i ∈ I, c i • slotDeriv μ α (f i) x := by
  have h : HasFDerivAt (fun y => ∑ i ∈ I, c i • f i y) (∑ i ∈ I, c i • fderiv ℝ (f i) x) x :=
    HasFDerivAt.fun_sum fun i hi => (hf i hi).hasFDerivAt.fun_const_smul (c i)
  rw [slotDeriv, h.fderiv, _root_.sum_apply]
  rfl

end deriv

variable {D : Set (Slot m)}

lemma colDiv_congr {A B : Slot m → QMat m} {x : Slot m} (h : A =ᶠ[𝓝 x] B) (ν : Fin m) :
    colDiv A x ν = colDiv B x ν := by
  unfold colDiv
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => ?_
  have h1 : (fun y => A y μ ν) =ᶠ[𝓝 x] fun y => B y μ ν := by
    filter_upwards [h] with y hy
    rw [hy]
  rw [slotDeriv_congr h1]

lemma divDiv_congr {A B : Slot m → QMat m} {x : Slot m} (h : A =ᶠ[𝓝 x] B) :
    divDiv A x = divDiv B x := by
  unfold divDiv
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => ?_
  refine slotDeriv_congr ?_ _ _
  filter_upwards [h.eventuallyEq_nhds] with y hy
  rw [colDiv_congr hy]

lemma contDiffOn_colDiv (hD : IsOpen D) {A : Slot m → QMat m} (hA : SmoothMat D A) (ν : Fin m) :
    ContDiffOn ℝ ∞ (fun x => colDiv A x ν) D := by
  unfold colDiv
  refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun α _ => ?_
  exact contDiffOn_const.mul (contDiffOn_slotDeriv hD (hA μ ν) μ α)

lemma contDiffOn_re {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {f : E → ℍ[ℝ]}
    (hf : ContDiffOn ℝ ∞ f s) : ContDiffOn ℝ ∞ (fun x => (f x).re) s :=
  (LinearMap.toContinuousLinearMap
    (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1) : ℍ[ℝ] →ₗ[ℝ] ℝ)).contDiff.comp_contDiffOn hf

lemma smoothMat_sum {ι : Type*} (I : Finset ι) (c : ι → ℝ) {G : ι → Slot m → QMat m}
    (hG : ∀ i ∈ I, SmoothMat D (G i)) : SmoothMat D fun y => ∑ i ∈ I, c i • G i y := by
  intro μ ν
  have h : (fun x => (∑ i ∈ I, c i • G i x) μ ν) = fun x => ∑ i ∈ I, c i • G i x μ ν := by
    funext x
    rw [Matrix.sum_apply]
    rfl
  rw [h]
  exact ContDiffOn.sum fun i hi => (hG i hi μ ν).const_smul (c i)

lemma colDiv_sum_smul (hD : IsOpen D) {ι : Type*} (I : Finset ι) (c : ι → ℝ)
    {G : ι → Slot m → QMat m} (hG : ∀ i ∈ I, SmoothMat D (G i)) {x : Slot m} (hx : x ∈ D)
    (ν : Fin m) :
    colDiv (fun y => ∑ i ∈ I, c i • G i y) x ν = ∑ i ∈ I, c i • colDiv (G i) x ν := by
  have h : ∀ μ, (fun x => (∑ i ∈ I, c i • G i x) μ ν) = fun x => ∑ i ∈ I, c i • G i x μ ν := by
    intro μ
    funext x
    rw [Matrix.sum_apply]
    rfl
  simp only [colDiv, h]
  have h2 : ∀ μ α, slotDeriv μ α (fun x => ∑ i ∈ I, c i • G i x μ ν) x =
      ∑ i ∈ I, c i • slotDeriv μ α (fun x => G i x μ ν) x := fun μ α =>
    slotDeriv_sum_smul I c (fun i hi => differentiableAt_of_smooth hD (hG i hi μ ν) hx) μ α
  simp only [h2, Finset.mul_sum, Finset.smul_sum, mul_smul_comm]
  have h3 : ∀ μ : Fin m, ∑ α, ∑ i ∈ I, c i • (star (slotUnit α) *
      slotDeriv μ α (fun x => G i x μ ν) x) = ∑ i ∈ I, ∑ α, c i • (star (slotUnit α) *
      slotDeriv μ α (fun x => G i x μ ν) x) := fun μ => Finset.sum_comm
  rw [Finset.sum_congr rfl fun μ _ => h3 μ]
  exact Finset.sum_comm

lemma re_smul_mul_current (c : ℝ) (p q : ℍ[ℝ]) : ((c • p) * q).re = c * (p * q).re := by
  rw [smul_mul_assoc, Quaternion.re_smul, smul_eq_mul]

lemma re_sum_smul_mul_current {ι : Type*} (I : Finset ι) (c : ι → ℝ) (p : ι → ℍ[ℝ]) (q : ℍ[ℝ]) :
    ((∑ i ∈ I, c i • p i) * q).re = ∑ i ∈ I, c i * (p i * q).re := by
  rw [Finset.sum_mul, re_sum]
  exact Finset.sum_congr rfl fun i _ => re_smul_mul_current _ _ _

lemma contDiffOn_colDiv_re (hD : IsOpen D) {A : Slot m → QMat m} (hA : SmoothMat D A) (ν : Fin m)
    (q : ℍ[ℝ]) : ContDiffOn ℝ ∞ (fun x => (colDiv A x ν * q).re) D :=
  contDiffOn_re ((contDiffOn_colDiv hD hA ν).mul contDiffOn_const)

lemma divDiv_sum_smul (hD : IsOpen D) {ι : Type*} (I : Finset ι) (c : ι → ℝ)
    {G : ι → Slot m → QMat m} (hG : ∀ i ∈ I, SmoothMat D (G i)) {x : Slot m} (hx : x ∈ D) :
    divDiv (fun y => ∑ i ∈ I, c i • G i y) x = ∑ i ∈ I, c i * divDiv (G i) x := by
  have h1 : ∀ ν β, slotDeriv ν β
      (fun y => (colDiv (fun y => ∑ i ∈ I, c i • G i y) y ν * slotUnit β).re) x =
      ∑ i ∈ I, c i • slotDeriv ν β (fun y => (colDiv (G i) y ν * slotUnit β).re) x := by
    intro ν β
    rw [← slotDeriv_sum_smul I c fun i hi =>
      differentiableAt_of_smooth hD (contDiffOn_colDiv_re hD (hG i hi) ν (slotUnit β)) hx]
    refine slotDeriv_congr ?_ _ _
    filter_upwards [hD.mem_nhds hx] with y hy
    rw [colDiv_sum_smul hD I c hG hy, re_sum_smul_mul_current]
    rfl
  simp only [divDiv, h1, Finset.mul_sum, smul_eq_mul]
  have h3 : ∀ ν : Fin m, ∑ β, ∑ i ∈ I, c i * slotDeriv ν β
      (fun y => (colDiv (G i) y ν * slotUnit β).re) x = ∑ i ∈ I, ∑ β, c i * slotDeriv ν β
      (fun y => (colDiv (G i) y ν * slotUnit β).re) x := fun ν => Finset.sum_comm
  rw [Finset.sum_congr rfl fun ν _ => h3 ν]
  exact Finset.sum_comm

lemma timeDiv_sum_smul {m : ℕ} {D : Set (Slot (m + 1))} (hD : IsOpen D) {ι : Type*} (I : Finset ι)
    (c : ι → ℝ) {G : ι → Slot (m + 1) → QMat (m + 1)} (hG : ∀ i ∈ I, SmoothMat D (G i))
    {x : Slot (m + 1)} (hx : x ∈ D) (β : Fin 3) :
    timeDiv (fun y => ∑ i ∈ I, c i • G i y) x β = ∑ i ∈ I, c i * timeDiv (G i) x β := by
  rw [timeDiv, colDiv_sum_smul hD I c hG hx, re_sum_smul_mul_current]
  rfl

/-- The divergences of a multiple of a sum whose second term has divergence-free columns. -/
lemma colDiv_smul_add_smul (hD : IsOpen D) {A B : Slot m → QMat m} (hA : SmoothMat D A)
    (hB : SmoothMat D B) (hB0 : ∀ x ∈ D, colDiv B x = 0) (k c : ℝ) {x : Slot m} (hx : x ∈ D) :
    (∀ ν, colDiv (fun y => k • (A y + c • B y)) x ν = k • colDiv A x ν) ∧
      divDiv (fun y => k • (A y + c • B y)) x = k * divDiv A x := by
  have h1 : (fun y => k • (A y + c • B y)) = fun y =>
      ∑ i ∈ (Finset.univ : Finset (Fin 2)), (![k, k * c] : Fin 2 → ℝ) i •
        (![A, B] : Fin 2 → Slot m → QMat m) i y := by
    funext y
    simp [Fin.sum_univ_two, smul_add, smul_smul]
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      SmoothMat D ((![A, B] : Fin 2 → Slot m → QMat m) i) := by
    intro i _
    fin_cases i
    · exact hA
    · exact hB
  have h3 : divDiv B x = 0 := by
    have h4 : ∀ ν β, slotDeriv ν β (fun y => (colDiv B y ν * slotUnit β).re) x = 0 := by
      intro ν β
      have h5 : (fun y => (colDiv B y ν * slotUnit β).re) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hD.mem_nhds hx] with y hy
        rw [hB0 y hy]
        simp
      rw [slotDeriv_congr h5]
      simp [slotDeriv]
    exact Finset.sum_eq_zero fun ν _ => Finset.sum_eq_zero fun β _ => h4 ν β
  rw [h1]
  refine ⟨fun ν => ?_, ?_⟩
  · rw [colDiv_sum_smul hD _ _ h2 hx]
    simp [Fin.sum_univ_two, hB0 x hx]
  · rw [divDiv_sum_smul hD _ _ h2 hx]
    simp [Fin.sum_univ_two, h3]

end CurrentAux

end ReverseSquareKnapp
