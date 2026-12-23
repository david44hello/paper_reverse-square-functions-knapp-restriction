-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Slots
public import ReverseSquareKnapp.Energy.MooreMore
public import ReverseSquareKnapp.Energy.CofactorDivergence.Algebra

/-! # The cofactor of a quaternionic Hessian has divergence-free columns -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {m : ℕ}

/-- A matrix as a function of two indices, with the norm of the function space. -/
def entries (A : QMat m) : Fin m → Fin m → ℍ[ℝ] := fun a b => A a b

/-- The entries of the cofactor as functions of the entries of the matrix. -/
noncomputable def cofEntry (a b : Fin m) (M : Fin m → Fin m → ℍ[ℝ]) : ℍ[ℝ] :=
  mooreCof (Matrix.of M) a b

lemma contDiff_cofEntry (a b : Fin m) : ContDiff ℝ ∞ (cofEntry a b) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_mooreCof (A := fun M : Fin m → Fin m → ℍ[ℝ] => Matrix.of M)
    (fun i j => (contDiff_apply_apply ℝ i j).contDiffOn) a b

/-- The matrix with the single entry `e_β ē_γ`. -/
noncomputable def unitEntry (j k : Fin m × Fin 3) : Fin m → Fin m → ℍ[ℝ] := fun a b =>
  if a = j.1 then (if b = k.1 then slotUnit j.2 * star (slotUnit k.2) else 0) else 0

lemma sum_unitEntry (c : Fin m × Fin 3 → Fin m × Fin 3 → ℝ) (a b : Fin m) :
    (∑ j, ∑ k, c j k • unitEntry j k) a b =
      ∑ β, ∑ γ, c (a, β) (b, γ) • (slotUnit β * star (slotUnit γ)) := by
  simp only [Finset.sum_apply, Pi.smul_apply, Fintype.sum_prod_type, unitEntry]
  rw [Finset.sum_eq_single a (fun a' _ ha => by simp [ha.symm]) (by simp)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_eq_single b (fun b' _ hb => by simp [hb.symm]) (by simp)]
  simp

/-- The rank-one direction of the derivative of the cofactor. -/
lemma sum_star_mul_fderiv_cofEntry {H₀ : QMat m} (hH : H₀.IsHermitian) (g : Fin m → ℍ[ℝ])
    (ν : Fin m) :
    ∑ μ, star (g μ) * fderiv ℝ (cofEntry μ ν) (entries H₀) (entries (qOuter g)) = 0 := by
  have h1 : ∀ μ, HasDerivAt (fun t : ℝ => cofEntry μ ν (entries H₀ + t • entries (qOuter g)))
      (fderiv ℝ (cofEntry μ ν) (entries H₀) (entries (qOuter g))) 0 := by
    intro μ
    have hl : HasDerivAt (fun t : ℝ => entries H₀ + t • entries (qOuter g)) (entries (qOuter g))
        0 := by
      have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const (entries (qOuter g))).const_add (entries H₀)
      simpa using h2
    refine HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((contDiff_cofEntry μ ν).differentiable (by simp) _).hasFDerivAt hl ?_
    rw [zero_smul, add_zero]
  have h2 : HasDerivAt (fun t : ℝ => ∑ μ, star (g μ) *
      cofEntry μ ν (entries H₀ + t • entries (qOuter g)))
      (∑ μ, star (g μ) * fderiv ℝ (cofEntry μ ν) (entries H₀) (entries (qOuter g))) 0 :=
    HasDerivAt.fun_sum fun μ _ => (h1 μ).const_mul (star (g μ))
  have h3 : (fun t : ℝ => ∑ μ, star (g μ) * cofEntry μ ν (entries H₀ + t • entries (qOuter g))) =
      fun _ => star ((mooreCof H₀ *ᵥ g) ν) := by
    ext1 t
    rw [← mooreCof_add_smul_mulVec hH t g]
    exact star_col_mooreCof (hH.add (isHermitian_smul t (isHermitian_qOuter g))) g ν
  rw [h3] at h2
  exact h2.unique (hasDerivAt_const _ _)

lemma slotDeriv_comm_cofactor {f : Slot m → ℝ} {x : Slot m} (hf : ContDiffAt ℝ 2 f x)
    (i j : Fin m × Fin 3) :
    slotDeriv i.1 i.2 (slotDeriv j.1 j.2 f) x = slotDeriv j.1 j.2 (slotDeriv i.1 i.2 f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : ∀ v w : Slot m, fderiv ℝ (fun y => fderiv ℝ f y w) x v =
      fderiv ℝ (fderiv ℝ f) x v w := by
    intro v w
    rw [fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  have h2 := (hf.isSymmSndFDerivAt (by simp)).eq (EuclideanSpace.single (i.1, i.2) 1)
    (EuclideanSpace.single (j.1, j.2) 1)
  change fderiv ℝ (fun y => fderiv ℝ f y _) x _ = fderiv ℝ (fun y => fderiv ℝ f y _) x _
  rw [h1, h1, h2]

lemma contDiffOn_slotDeriv_cofactor {f : Slot m → ℝ} {D : Set (Slot m)} (hD : IsOpen D)
    (hf : ContDiffOn ℝ ∞ f D) (i : Fin m × Fin 3) :
    ContDiffOn ℝ ∞ (slotDeriv i.1 i.2 f) D :=
  (hf.fderiv_of_isOpen hD (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem colDiv_mooreCof_hessQ {m : ℕ} {u : Slot m → ℝ} {D : Set (Slot m)} (hD : IsOpen D)
    (hu : ContDiffOn ℝ ∞ u D) :
    ∀ x ∈ D, colDiv (fun y => mooreCof (hessQ u y)) x = 0 := by
  intro x hx
  have h2le : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hnhds := hD.mem_nhds hx
  have hdiff : ∀ {f : Slot m → ℝ}, ContDiffOn ℝ ∞ f D → DifferentiableAt ℝ f x := fun hf =>
    (hf.contDiffAt hnhds).differentiableAt (by simp)
  have hu1 := fun k => contDiffOn_slotDeriv_cofactor hD hu k
  have hu2 := fun j k => contDiffOn_slotDeriv_cofactor hD (hu1 k) j
  set T : Fin m × Fin 3 → Fin m × Fin 3 → Fin m × Fin 3 → ℝ := fun i j k =>
    slotDeriv i.1 i.2 (slotDeriv j.1 j.2 (slotDeriv k.1 k.2 u)) x with hT
  have hT1 : ∀ i j k, T i j k = T j i k := fun i j k =>
    slotDeriv_comm_cofactor (((hu1 k).contDiffAt hnhds).of_le h2le) i j
  have hT2 : ∀ i j k, T i j k = T i k j := by
    intro i j k
    have h1 : slotDeriv j.1 j.2 (slotDeriv k.1 k.2 u) =ᶠ[𝓝 x]
        slotDeriv k.1 k.2 (slotDeriv j.1 j.2 u) := by
      filter_upwards [hnhds] with y hy
      exact slotDeriv_comm_cofactor ((hu.contDiffAt (hD.mem_nhds hy)).of_le h2le) j k
    exact congrArg (fun L : Slot m →L[ℝ] ℝ => L (EuclideanSpace.single (i.1, i.2) 1)) h1.fderiv_eq
  have hH : (hessQ u x).IsHermitian := hessQ_isHermitian ((hu.contDiffAt hnhds).of_le h2le)
  -- the derivative of the Hessian
  have hHd : ∀ i : Fin m × Fin 3, fderiv ℝ (fun y => entries (hessQ u y)) x
      (EuclideanSpace.single i 1) = ∑ j, ∑ k, T i j k • unitEntry j k := by
    intro i
    have h1 : HasFDerivAt (fun y => entries (hessQ u y))
        (ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b =>
          ∑ β, ∑ γ, (fderiv ℝ (slotDeriv a β (slotDeriv b γ u)) x).smulRight
            (slotUnit β * star (slotUnit γ))) x := by
      rw [hasFDerivAt_pi]
      intro a
      rw [hasFDerivAt_pi]
      intro b
      change HasFDerivAt (fun y => ∑ β, ∑ γ, slotDeriv a β (slotDeriv b γ u) y •
        (slotUnit β * star (slotUnit γ))) _ x
      exact HasFDerivAt.fun_sum fun β _ => HasFDerivAt.fun_sum fun γ _ =>
        (hdiff (hu2 (a, β) (b, γ))).hasFDerivAt.smul_const (slotUnit β * star (slotUnit γ))
    rw [h1.fderiv]
    ext1 a
    ext1 b
    rw [sum_unitEntry]
    simp only [ContinuousLinearMap.coe_pi', FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply]
    rfl
  have hHdiff : DifferentiableAt ℝ (fun y => entries (hessQ u y)) x := by
    refine differentiableAt_pi.2 fun a => differentiableAt_pi.2 fun b => ?_
    change DifferentiableAt ℝ (fun y => ∑ β, ∑ γ, slotDeriv a β (slotDeriv b γ u) y •
      (slotUnit β * star (slotUnit γ))) x
    exact DifferentiableAt.fun_sum fun β _ => DifferentiableAt.fun_sum fun γ _ =>
      (hdiff (hu2 (a, β) (b, γ))).smul_const (slotUnit β * star (slotUnit γ))
  ext1 ν
  have hchain : ∀ i : Fin m × Fin 3, slotDeriv i.1 i.2 (fun y => mooreCof (hessQ u y) i.1 ν) x =
      ∑ j, ∑ k, T i j k • fderiv ℝ (cofEntry i.1 ν) (entries (hessQ u x)) (unitEntry j k) := by
    intro i
    have h1 : HasFDerivAt (fun y => cofEntry i.1 ν (entries (hessQ u y)))
        ((fderiv ℝ (cofEntry i.1 ν) (entries (hessQ u x))).comp
          (fderiv ℝ (fun y => entries (hessQ u y)) x)) x :=
      ((contDiff_cofEntry i.1 ν).differentiable (by simp) _).hasFDerivAt.comp x hHdiff.hasFDerivAt
    have h2 : slotDeriv i.1 i.2 (fun y => mooreCof (hessQ u y) i.1 ν) x =
        fderiv ℝ (cofEntry i.1 ν) (entries (hessQ u x))
          (fderiv ℝ (fun y => entries (hessQ u y)) x (EuclideanSpace.single i 1)) := by
      rw [slotDeriv]
      change fderiv ℝ (fun y => cofEntry i.1 ν (entries (hessQ u y))) x _ = _
      rw [h1.fderiv]
      rfl
    rw [h2, hHd, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  have hsum : colDiv (fun y => mooreCof (hessQ u y)) x ν = ∑ i, ∑ j, ∑ k, T i j k •
      (star (slotUnit i.2) * fderiv ℝ (cofEntry i.1 ν) (entries (hessQ u x)) (unitEntry j k)) := by
    rw [colDiv, ← Fintype.sum_prod_type' (f := fun μ α => star (slotUnit α) *
      slotDeriv μ α (fun y => mooreCof (hessQ u y) μ ν) x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hchain i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_smul_comm _ _ _
  rw [hsum]
  refine sum_symmetric_cubic_eq_zero hT1 hT2 fun ξ => ?_
  -- the cubic form
  set g : Fin m → ℍ[ℝ] := fun μ => ∑ α, ξ (μ, α) • slotUnit α with hg
  have hgg : ∑ j, ∑ k, (ξ j * ξ k) • unitEntry j k = entries (qOuter g) := by
    ext1 a
    ext1 b
    rw [sum_unitEntry]
    simp only [entries, qOuter, Matrix.vecMulVec_apply, Pi.star_apply, hg, star_sum, Finset.sum_mul_sum,
      Quaternion.star_smul, smul_mul_smul_comm]
  rw [← sum_star_mul_fderiv_cofEntry hH g ν]
  have h5 : ∀ μ, fderiv ℝ (cofEntry μ ν) (entries (hessQ u x)) (entries (qOuter g)) =
      ∑ j, ∑ k, (ξ j * ξ k) • fderiv ℝ (cofEntry μ ν) (entries (hessQ u x)) (unitEntry j k) := by
    intro μ
    rw [← hgg, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [h5, hg, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Quaternion.star_smul, smul_mul_smul_comm]
  congr 1
  ring

end ReverseSquareKnapp
