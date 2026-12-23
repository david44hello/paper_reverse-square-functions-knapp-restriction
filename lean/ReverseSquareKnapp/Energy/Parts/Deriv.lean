-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Stokes

/-! # Partial derivatives and the divergence identity for a symmetric tensor -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix
open scoped ContDiff Quaternion

section general

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The partial derivative of a real function in the coordinate `i`. -/
noncomputable def pdParts (i : ι) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

variable {D : Set (EuclideanSpace ℝ ι)} {f g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}

omit [Fintype ι] in
lemma pdParts_congr {i : ι} (h : f =ᶠ[𝓝 x] g) : pdParts i f x = pdParts i g x := by
  rw [pdParts, pdParts, h.fderiv_eq]

omit [Fintype ι] in
lemma pdParts_congr_on (hD : IsOpen D) (hx : x ∈ D) {i : ι} (h : ∀ y ∈ D, f y = g y) :
    pdParts i f x = pdParts i g x :=
  pdParts_congr (by filter_upwards [hD.mem_nhds hx] with y hy using h y hy)

lemma pdParts_mul {i : ι} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pdParts i (fun y => f y * g y) x = f x * pdParts i g x + g x * pdParts i f x := by
  simp [pdParts, fderiv_fun_mul hf hg]

lemma pdParts_add {i : ι} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pdParts i (fun y => f y + g y) x = pdParts i f x + pdParts i g x := by
  simp [pdParts, fderiv_fun_add hf hg]

lemma pdParts_sub {i : ι} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pdParts i (fun y => f y - g y) x = pdParts i f x - pdParts i g x := by
  simp [pdParts, fderiv_fun_sub hf hg]

lemma pdParts_sum {i : ι} {κ : Type*} (s : Finset κ) {F : κ → EuclideanSpace ℝ ι → ℝ}
    (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) x) :
    pdParts i (fun y => ∑ k ∈ s, F k y) x = ∑ k ∈ s, pdParts i (F k) x := by
  simp [pdParts, fderiv_fun_sum hF]

lemma ContDiffOn.pd_parts (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ f D) (i : ι) :
    ContDiffOn ℝ ∞ (pdParts i f) D := by
  have h := hf.fderiv_of_isOpen hD (m := ∞) (by simp)
  exact h.clm_apply contDiffOn_const

omit [DecidableEq ι] in
lemma ContDiffOn.diffAt_parts (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ f D) (hx : x ∈ D) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp)

omit [DecidableEq ι] in
/-- A sum over pairs that is antisymmetric vanishes. -/
lemma sum_swap_sub_eq_zero {F : ι → ι → ℝ} : ∑ j, ∑ i, (F i j - F j i) = 0 := by
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun j i => F i j), sub_self]

/-- The field whose divergence is `b : D²w - w div div b`. -/
noncomputable def partsField (b : ι → ι → EuclideanSpace ℝ ι → ℝ) (w : EuclideanSpace ℝ ι → ℝ)
    (j : ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, (b i j x * pdParts i w x - w x * pdParts i (b i j) x)

lemma contDiffOn_partsField (hD : IsOpen D) {b : ι → ι → EuclideanSpace ℝ ι → ℝ}
    {w : EuclideanSpace ℝ ι → ℝ} (hb : ∀ i j, ContDiffOn ℝ ∞ (b i j) D) (hw : ContDiffOn ℝ ∞ w D)
    (j : ι) : ContDiffOn ℝ ∞ (partsField b w j) D := by
  unfold partsField
  exact ContDiffOn.sum fun i _ =>
    ((hb i j).mul (ContDiffOn.pd_parts hD hw i)).sub (hw.mul (ContDiffOn.pd_parts hD (hb i j) i))

/-- The divergence identity for a symmetric tensor. -/
lemma sum_pd_partsField (hD : IsOpen D) {b : ι → ι → EuclideanSpace ℝ ι → ℝ}
    {w : EuclideanSpace ℝ ι → ℝ} (hb : ∀ i j, ContDiffOn ℝ ∞ (b i j) D) (hw : ContDiffOn ℝ ∞ w D)
    (hsymm : ∀ i j, ∀ y ∈ D, b i j y = b j i y) (hx : x ∈ D) :
    ∑ j, pdParts j (partsField b w j) x =
      ∑ j, ∑ i, b i j x * pdParts j (pdParts i w) x - w x * ∑ j, ∑ i, pdParts j (pdParts i (b i j)) x := by
  have h1 : ∀ j, pdParts j (partsField b w j) x = ∑ i, ((b i j x * pdParts j (pdParts i w) x -
      w x * pdParts j (pdParts i (b i j)) x) + (pdParts i w x * pdParts j (b j i) x - pdParts j w x * pdParts i (b i j) x)) := by
    intro j
    unfold partsField
    have hdw := ContDiffOn.diffAt_parts hD hw hx
    have hdw' := fun i => ContDiffOn.diffAt_parts hD (ContDiffOn.pd_parts hD hw i) hx
    have hdb := fun i => ContDiffOn.diffAt_parts hD (hb i j) hx
    have hdb' := fun i => ContDiffOn.diffAt_parts hD (ContDiffOn.pd_parts hD (hb i j) i) hx
    rw [pdParts_sum _ fun i _ => ((hdb i).fun_mul (hdw' i)).fun_sub (hdw.fun_mul (hdb' i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pdParts_sub ((hdb i).fun_mul (hdw' i)) (hdw.fun_mul (hdb' i)), pdParts_mul (hdb i) (hdw' i),
      pdParts_mul hdw (hdb' i), pdParts_congr_on hD hx (hsymm j i)]
    ring
  simp only [h1, Finset.sum_add_distrib]
  rw [sum_swap_sub_eq_zero (F := fun i j => pdParts i w x * pdParts j (b j i) x), add_zero]
  simp only [Finset.sum_sub_distrib, Finset.mul_sum]

/-- The double divergence of the product of a function with a symmetric tensor. -/
lemma sum_pd_pd_mul (hD : IsOpen D) {a : ι → ι → EuclideanSpace ℝ ι → ℝ}
    {H : EuclideanSpace ℝ ι → ℝ} (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) D) (hH : ContDiffOn ℝ ∞ H D)
    (hsymm : ∀ i j, ∀ y ∈ D, a i j y = a j i y) (hx : x ∈ D) :
    ∑ j, ∑ i, pdParts j (pdParts i fun y => H y * a i j y) x =
      ∑ j, ∑ i, a i j x * pdParts j (pdParts i H) x + 2 * ∑ j, (∑ i, pdParts i (a i j) x) * pdParts j H x +
        H x * ∑ j, ∑ i, pdParts j (pdParts i (a i j)) x := by
  have h1 : ∀ j i, pdParts j (pdParts i fun y => H y * a i j y) x =
      a i j x * pdParts j (pdParts i H) x + 2 * (pdParts i (a i j) x * pdParts j H x) + H x * pdParts j (pdParts i (a i j)) x +
        (pdParts i H x * pdParts j (a j i) x - pdParts j H x * pdParts i (a i j) x) := by
    intro j i
    have hdH := ContDiffOn.diffAt_parts hD hH hx
    have hdH' := ContDiffOn.diffAt_parts hD (ContDiffOn.pd_parts hD hH i) hx
    have hda := ContDiffOn.diffAt_parts hD (ha i j) hx
    have hda' := ContDiffOn.diffAt_parts hD (ContDiffOn.pd_parts hD (ha i j) i) hx
    rw [pdParts_congr_on hD hx (g := fun y => H y * pdParts i (a i j) y + a i j y * pdParts i H y) fun y hy =>
        pdParts_mul (ContDiffOn.diffAt_parts hD hH hy) (ContDiffOn.diffAt_parts hD (ha i j) hy),
      pdParts_add (hdH.fun_mul hda') (hda.fun_mul hdH'), pdParts_mul hdH hda', pdParts_mul hda hdH',
      pdParts_congr_on hD hx (hsymm j i)]
    ring
  simp only [h1, Finset.sum_add_distrib]
  rw [sum_swap_sub_eq_zero (F := fun i j => pdParts i H x * pdParts j (a j i) x), add_zero]
  simp only [Finset.mul_sum, Finset.sum_mul]

end general

/-! ### The real tensor of a quaternionic matrix field -/

variable {m n : ℕ}

/-- The real linear functional `q ↦ Re(ē_α q e_β)`. -/
noncomputable def sandL_parts (α β : Fin 3) : ℍ[ℝ] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => (star (slotUnit α) * q * slotUnit β).re
      map_add' := fun p q => by rw [mul_add, add_mul, Quaternion.re_add]
      map_smul' := fun c q => by
        rw [mul_smul_comm, smul_mul_assoc, Quaternion.re_smul]; rfl }

lemma sandL_apply_parts (α β : Fin 3) (q : ℍ[ℝ]) :
    sandL_parts α β q = (star (slotUnit α) * q * slotUnit β).re := rfl

/-- The real tensor `Re(ē_α A_{μν} e_β)`. -/
noncomputable def realTensor_parts (A : Slot m → QMat m) (p q : Fin m × Fin 3) (x : Slot m) : ℝ :=
  sandL_parts p.2 q.2 (A x p.1 q.1)

lemma contDiffOn_realTensor_parts {A : Slot m → QMat m} {D : Set (Slot m)}
    (hA : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => A x μ ν) D) (p q : Fin m × Fin 3) :
    ContDiffOn ℝ ∞ (realTensor_parts A p q) D :=
  (sandL_parts p.2 q.2).contDiff.comp_contDiffOn (hA p.1 q.1)

lemma realTensor_symm_parts {A : Slot m → QMat m} {x : Slot m} (hA : (A x).IsHermitian)
    (p q : Fin m × Fin 3) : realTensor_parts A p q x = realTensor_parts A q p x := by
  have h1 : A x p.1 q.1 = star (A x q.1 p.1) := (hA.apply p.1 q.1).symm
  rw [realTensor_parts, realTensor_parts, sandL_apply_parts, sandL_apply_parts, h1, ← Quaternion.re_star]
  simp [mul_assoc]

lemma pdParts_realTensor_parts {A : Slot m → QMat m} {x : Slot m} {p q i : Fin m × Fin 3}
    (hA : DifferentiableAt ℝ (fun x => A x p.1 q.1) x) :
    pdParts i (realTensor_parts A p q) x = sandL_parts p.2 q.2 (slotDeriv i.1 i.2 (fun y => A y p.1 q.1) x) := by
  have h : HasFDerivAt (realTensor_parts A p q)
      ((sandL_parts p.2 q.2).comp (fderiv ℝ (fun x => A x p.1 q.1) x)) x :=
    (sandL_parts p.2 q.2).hasFDerivAt.comp x hA.hasFDerivAt
  rw [pdParts, h.fderiv]
  rfl

lemma qPair_hessQ_eq_parts (A : Slot m → QMat m) (u : Slot m → ℝ) (x : Slot m) :
    qPair (A x) (hessQ u x) = ∑ j, ∑ i, realTensor_parts A i j x * pdParts j (pdParts i u) x := by
  rw [qPair_hessQ, Finset.sum_comm (f := fun j i => realTensor_parts A i j x * pdParts j (pdParts i u) x)]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_comm]
  rfl

lemma colDiv_mul_re_parts {A : Slot m → QMat m} {x : Slot m}
    (hA : ∀ μ ν, DifferentiableAt ℝ (fun x => A x μ ν) x) (j : Fin m × Fin 3) :
    (colDiv A x j.1 * slotUnit j.2).re = ∑ i, pdParts i (realTensor_parts A i j) x := by
  rw [colDiv, Finset.sum_mul, re_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_mul, re_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [pdParts_realTensor_parts (hA _ _)]
  rfl

lemma divDiv_eq_parts {A : Slot m → QMat m} {D : Set (Slot m)} (hD : IsOpen D)
    (hA : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => A x μ ν) D) {x : Slot m} (hx : x ∈ D) :
    divDiv A x = ∑ j, ∑ i, pdParts j (pdParts i (realTensor_parts A i j)) x := by
  rw [divDiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun β _ => ?_
  rw [← pdParts_sum _ fun i _ => ContDiffOn.diffAt_parts hD
    (ContDiffOn.pd_parts hD (contDiffOn_realTensor_parts hA i (ν, β)) i) hx]
  exact pdParts_congr_on hD hx fun y hy => colDiv_mul_re_parts (fun μ ν' =>
    ((hA μ ν').contDiffAt (hD.mem_nhds hy)).differentiableAt (by simp)) (ν, β)

lemma sandL_real_parts (α β : Fin 3) (t : ℝ) : sandL_parts α β (t : ℍ[ℝ]) = if α = β then t else 0 := by
  rw [sandL_apply_parts]
  fin_cases α <;> fin_cases β <;> simp [slotUnit, qUnit]

/-! ### Functions of the time variables -/

lemma timePart_single_zero_parts (β : Fin 3) :
    timePart (EuclideanSpace.single ((0 : Fin (n + 1)), β) (1 : ℝ)) = EuclideanSpace.single β 1 := by
  ext i
  by_cases h : i = β <;> simp [timePart, h]

lemma timePart_single_succ_parts (ν : Fin n) (β : Fin 3) :
    timePart (EuclideanSpace.single (ν.succ, β) (1 : ℝ)) = 0 := by
  ext i
  simp [timePart, (Fin.succ_ne_zero _).symm]

lemma pdParts_comp_timePart {η : Space 3 → ℝ} (hη : Differentiable ℝ η) (j : Fin (n + 1) × Fin 3)
    (x : Slot (n + 1)) :
    pdParts j (fun y => η (timePart y)) x =
      fderiv ℝ η (timePart x) (timePart (EuclideanSpace.single j 1)) := by
  have h : HasFDerivAt (fun y : Slot (n + 1) => η (timePart y))
      ((fderiv ℝ η (timePart x)).comp (timePartL_stokes n)) x :=
    (hη (timePart x)).hasFDerivAt.comp x (timePartL_stokes n).hasFDerivAt
  rw [pdParts, h.fderiv]
  rfl

lemma pdParts_pd_comp_timePart {η : Space 3 → ℝ} (hη : ContDiff ℝ ∞ η) (i j : Fin (n + 1) × Fin 3)
    (x : Slot (n + 1)) :
    pdParts j (pdParts i (fun y => η (timePart y))) x =
      iteratedFDeriv ℝ 2 η (timePart x) ![timePart (EuclideanSpace.single j 1),
        timePart (EuclideanSpace.single i 1)] := by
  have hη' : ContDiff ℝ ∞ (fderiv ℝ η) := hη.fderiv_right (by simp)
  have h1 : pdParts i (fun y => η (timePart y)) =
      fun x => fderiv ℝ η (timePart x) (timePart (EuclideanSpace.single i 1)) :=
    funext fun x => pdParts_comp_timePart (hη.differentiable (by simp)) i x
  rw [h1]
  have h2 := (hη'.differentiable (by simp) (timePart x)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (timePart (EuclideanSpace.single i (1 : ℝ))) (timePart x))
  have h3 := h2.comp x (timePartL_stokes n).hasFDerivAt
  rw [pdParts]
  erw [h3.fderiv]
  rw [iteratedFDeriv_two_apply]
  simp

/-- The right side of the integration by parts formula. -/
noncomputable def partsRHS (A : Slot (n + 1) → QMat (n + 1)) (η : Space 3 → ℝ)
    (x : Slot (n + 1)) : ℝ :=
  (A x 0 0).re * laplacianThree η (timePart x) +
    2 * ∑ β, timeDiv A x β * fderiv ℝ η (timePart x) (EuclideanSpace.single β 1) +
    η (timePart x) * divDiv A x

lemma partsRHS_eq {A : Slot (n + 1) → QMat (n + 1)} {D : Set (Slot (n + 1))} (hD : IsOpen D)
    (hA : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => A x μ ν) D) (hherm : ∀ x ∈ D, (A x).IsHermitian)
    {η : Space 3 → ℝ} (hη : ContDiff ℝ ∞ η) {x : Slot (n + 1)} (hx : x ∈ D) :
    ∑ j, ∑ i, pdParts j (pdParts i fun y => η (timePart y) * realTensor_parts A i j y) x = partsRHS A η x := by
  have hH : ContDiffOn ℝ ∞ (fun y : Slot (n + 1) => η (timePart y)) D :=
    (hη.comp (timePartL_stokes n).contDiff).contDiffOn
  rw [sum_pd_pd_mul hD (contDiffOn_realTensor_parts hA) hH
    (fun i j y hy => realTensor_symm_parts (hherm y hy) i j) hx, partsRHS, ← divDiv_eq_parts hD hA hx]
  congr 2
  · have h00 : A x 0 0 = ((A x 0 0).re : ℍ[ℝ]) :=
      (Quaternion.star_eq_self.1 ((hherm x hx).apply 0 0))
    simp only [Fintype.sum_prod_type, Fin.sum_univ_succ (n := n), pdParts_pd_comp_timePart hη,
      timePart_single_zero_parts, timePart_single_succ_parts]
    have hz1 : ∀ v : Space 3, iteratedFDeriv ℝ 2 η (timePart x) ![0, v] = 0 := fun v =>
      ContinuousMultilinearMap.map_coord_zero _ 0 rfl
    have hz2 : ∀ v : Space 3, iteratedFDeriv ℝ 2 η (timePart x) ![v, 0] = 0 := fun v =>
      ContinuousMultilinearMap.map_coord_zero _ 1 rfl
    simp only [hz1, hz2, mul_zero, Finset.sum_const_zero, add_zero]
    rw [laplacianThree, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have h1 : ∀ α, realTensor_parts A (0, α) (0, β) x = if α = β then (A x 0 0).re else 0 := by
      intro α
      rw [realTensor_parts, h00, sandL_real_parts, Quaternion.re_coe]
    simp only [h1, ite_mul, zero_mul]
    simp
  · congr 1
    simp only [Fintype.sum_prod_type, Fin.sum_univ_succ (n := n),
      pdParts_comp_timePart (hη.differentiable (by simp)), timePart_single_zero_parts, timePart_single_succ_parts,
      map_zero, mul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun β _ => ?_
    congr 1
    have := colDiv_mul_re_parts (A := A) (x := x) (fun μ ν =>
      ((hA μ ν).contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp)) (0, β)
    simp only [Fintype.sum_prod_type, Fin.sum_univ_succ (n := n)] at this
    exact this.symm

end ReverseSquareKnapp
