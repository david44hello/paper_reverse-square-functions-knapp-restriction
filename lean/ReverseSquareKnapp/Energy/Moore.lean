-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Proofs.Prelude
public import ReverseSquareKnapp.Defs.Dirichlet

/-! # Hermitian quaternionic matrices, the Moore determinant and its cofactor -/

@[expose] public section

namespace ReverseSquareKnapp

open Matrix
open scoped Quaternion ContDiff

/-- The real pairing `A : B = Re tr(AB)`. -/
def qPair {m : ℕ} (A B : QMat m) : ℝ := (Matrix.trace (A * B)).re

/-- The rank-one matrix `v v*`. -/
def qOuter {m : ℕ} (v : Fin m → ℍ[ℝ]) : QMat m := vecMulVec v (star v)

/-- The directional derivative of the Moore determinant at `A` in the direction `B`. -/
noncomputable def mooreDeriv {m : ℕ} (A B : QMat m) : ℝ :=
  deriv (fun t : ℝ => mooreDet m (A + t • B)) 0

/-- The cofactor: the Hermitian matrix that represents `B ↦ mooreDeriv A B` for the pairing
`qPair`. -/
noncomputable def mooreCof {m : ℕ} (A : QMat m) : QMat m := fun a b =>
  if a = b then ((mooreDeriv A (Matrix.single a a 1) : ℝ) : ℍ[ℝ])
  else ∑ α, ((1 / 2 * mooreDeriv A (Matrix.single b a (qUnit α) +
    Matrix.single a b (star (qUnit α))) : ℝ) : ℍ[ℝ]) * star (qUnit α)

variable {m : ℕ}

/-! ### Vectors and Hermitian forms -/

/-- The sum of the squared norms of the entries. -/
def qNormSq (v : Fin m → ℍ[ℝ]) : ℝ := ∑ i, Quaternion.normSq (v i)

lemma qNormSq_nonneg (v : Fin m → ℍ[ℝ]) : 0 ≤ qNormSq v :=
  Finset.sum_nonneg fun _ _ => Quaternion.normSq_nonneg

lemma qNormSq_eq_zero {v : Fin m → ℍ[ℝ]} : qNormSq v = 0 ↔ v = 0 := by
  unfold qNormSq
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Quaternion.normSq_nonneg]
  simp [funext_iff]

lemma qNormSq_pos {v : Fin m → ℍ[ℝ]} (hv : v ≠ 0) : 0 < qNormSq v :=
  lt_of_le_of_ne (qNormSq_nonneg v) fun h => hv (qNormSq_eq_zero.1 h.symm)

lemma star_dotProduct_self_eq (v : Fin m → ℍ[ℝ]) : star v ⬝ᵥ v = ((qNormSq v : ℝ) : ℍ[ℝ]) := by
  have h : ∀ i, star (v i) * v i = algebraMap ℝ ℍ[ℝ] (Quaternion.normSq (v i)) := fun i =>
    Quaternion.star_mul_self _
  simp only [dotProduct, Pi.star_apply, h, qNormSq]
  rw [← map_sum]
  rfl

lemma star_dotProduct_eq_star (v w : Fin m → ℍ[ℝ]) : star v ⬝ᵥ w = star (star w ⬝ᵥ v) := by
  simp [dotProduct]

lemma re_mul_comm (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]
  ring

lemma re_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) : (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) f s

lemma star_mulVec_dotProduct (A : QMat m) (x y : Fin m → ℍ[ℝ]) :
    star (A *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ star A *ᵥ y := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.star_eq_conjTranspose]

lemma isHermitian_iff_star {A : QMat m} : A.IsHermitian ↔ star A = A := Iff.rfl

lemma isHermitian_conj {A : QMat m} (hA : A.IsHermitian) (P : QMat m) :
    (P * A * star P).IsHermitian := by
  rw [isHermitian_iff_star] at *
  rw [star_mul, star_mul, star_star, hA, mul_assoc]

lemma isHermitian_conj' {A : QMat m} (hA : A.IsHermitian) (P : QMat m) :
    (star P * A * P).IsHermitian := by
  simpa using isHermitian_conj hA (star P)

lemma isHermitian_diagonal (d : Fin m → ℝ) :
    (Matrix.diagonal fun i => (d i : ℍ[ℝ]) : QMat m).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  ext1 i
  exact Quaternion.star_coe _

lemma qForm_conj (A P : QMat m) (x : Fin m → ℍ[ℝ]) :
    qForm (star P * A * P) x = qForm A (P *ᵥ x) := by
  unfold qForm
  rw [star_mulVec_dotProduct, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc]

/-! ### Block matrices -/

/-- The block matrix `[[a, c], [b, D]]`. -/
def qBlock (a : ℍ[ℝ]) (c b : Fin m → ℍ[ℝ]) (D : QMat m) : QMat (m + 1) :=
  Matrix.of (Fin.cons (Fin.cons a c) (fun i => Fin.cons (b i) (D i)))

@[simp] lemma qBlock_zero_zero (a : ℍ[ℝ]) (c b : Fin m → ℍ[ℝ]) (D : QMat m) :
    qBlock a c b D 0 0 = a := rfl

@[simp] lemma qBlock_zero_succ (a : ℍ[ℝ]) (c b : Fin m → ℍ[ℝ]) (D : QMat m) (j : Fin m) :
    qBlock a c b D 0 j.succ = c j := rfl

@[simp] lemma qBlock_succ_zero (a : ℍ[ℝ]) (c b : Fin m → ℍ[ℝ]) (D : QMat m) (i : Fin m) :
    qBlock a c b D i.succ 0 = b i := rfl

@[simp] lemma qBlock_succ_succ (a : ℍ[ℝ]) (c b : Fin m → ℍ[ℝ]) (D : QMat m) (i j : Fin m) :
    qBlock a c b D i.succ j.succ = D i j := rfl

lemma eq_qBlock (A : QMat (m + 1)) :
    A = qBlock (A 0 0) (fun j => A 0 j.succ) (fun i => A i.succ 0) (fun i j => A i.succ j.succ) := by
  ext1 i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> rfl

lemma qBlock_mul (a a' : ℍ[ℝ]) (c b c' b' : Fin m → ℍ[ℝ]) (D D' : QMat m) :
    qBlock a c b D * qBlock a' c' b' D' =
      qBlock (a * a' + c ⬝ᵥ b') (fun j => a * c' j + (c ᵥ* D') j)
        (fun i => b i * a' + (D *ᵥ b') i) (vecMulVec b c' + D * D') := by
  ext1 i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, dotProduct, Matrix.vecMul, Matrix.mulVec,
      Matrix.vecMulVec_apply]

lemma star_qBlock (a : ℍ[ℝ]) (c b : Fin m → ℍ[ℝ]) (D : QMat m) :
    star (qBlock a c b D) = qBlock (star a) (star b) (star c) (star D) := by
  ext1 i j
  rw [Matrix.star_apply]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.star_apply]

lemma qBlock_one : qBlock 1 0 0 (1 : QMat m) = 1 := by
  ext1 i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

lemma qBlock_diagonal (a : ℝ) (d : Fin m → ℝ) :
    qBlock (a : ℍ[ℝ]) 0 0 (Matrix.diagonal fun i => (d i : ℍ[ℝ])) =
      Matrix.diagonal fun i => ((Fin.cons a d : Fin (m + 1) → ℝ) i : ℍ[ℝ]) := by
  ext1 i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.diagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

lemma qBlock_diag_mul (a a' : ℍ[ℝ]) (D D' : QMat m) :
    qBlock a 0 0 D * qBlock a' 0 0 D' = qBlock (a * a') 0 0 (D * D') := by
  rw [qBlock_mul]
  congr 1 <;> first | (ext1 i; simp) | simp

lemma star_qBlock_diag (a : ℍ[ℝ]) (D : QMat m) :
    star (qBlock a 0 0 D) = qBlock (star a) 0 0 (star D) := by
  rw [star_qBlock]; simp

/-! ### Reflections -/

/-- The quaternionic reflection in the hyperplane orthogonal to `w`. -/
noncomputable def qRefl (w : Fin m → ℍ[ℝ]) : QMat m := 1 - (2 / qNormSq w) • qOuter w

lemma star_qOuter (w : Fin m → ℍ[ℝ]) : star (qOuter w) = qOuter w := by
  ext1 i j
  simp [Matrix.star_apply, qOuter, Matrix.vecMulVec_apply]

lemma qOuter_mulVec (w x : Fin m → ℍ[ℝ]) :
    qOuter w *ᵥ x = fun i => w i * (star w ⬝ᵥ x) := by
  rw [qOuter, Matrix.vecMulVec_mulVec]
  rfl

lemma qOuter_mul_qOuter (w : Fin m → ℍ[ℝ]) : qOuter w * qOuter w = qNormSq w • qOuter w := by
  rw [qOuter, Matrix.vecMulVec_mul_vecMulVec, star_dotProduct_self_eq]
  ext1 i j
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Quaternion.coe_mul_eq_smul, mul_smul_comm]

lemma star_qRefl (w : Fin m → ℍ[ℝ]) : star (qRefl w) = qRefl w := by
  have h : star ((2 / qNormSq w) • qOuter w) = (2 / qNormSq w) • qOuter w := by
    ext1 i j
    have := congrFun (congrFun (star_qOuter w) i) j
    rw [Matrix.star_apply] at this ⊢
    rw [Matrix.smul_apply, Matrix.smul_apply, Quaternion.star_smul, this]
  unfold qRefl
  rw [star_sub, star_one, h]

lemma qRefl_mul_self {w : Fin m → ℍ[ℝ]} (hw : w ≠ 0) : qRefl w * qRefl w = 1 := by
  have h : qNormSq w ≠ 0 := (qNormSq_pos hw).ne'
  unfold qRefl
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm, qOuter_mul_qOuter,
    smul_smul]
  have h2 : 2 / qNormSq w * (2 / qNormSq w) * qNormSq w = 2 / qNormSq w + 2 / qNormSq w := by
    field_simp
    ring
  rw [h2, add_smul]
  abel

/-- A unitary matrix that maps a multiple of the first coordinate vector to a given vector. -/
lemma exists_unitary_col (v : Fin (m + 1) → ℍ[ℝ]) :
    ∃ (U : QMat (m + 1)) (p : ℍ[ℝ]), U * star U = 1 ∧ star U * U = 1 ∧
      v = U *ᵥ Pi.single 0 p := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨1, 0, by simp, by simp, by simp⟩
  have hN := qNormSq_pos hv
  set N := qNormSq v with hNdef
  obtain ⟨p, s, hs, hp, hvp⟩ : ∃ (p : ℍ[ℝ]) (s : ℝ), s ≤ 0 ∧ star p * p = (N : ℍ[ℝ]) ∧
      star (v 0) * p = (s : ℍ[ℝ]) := by
    rcases eq_or_ne (v 0) 0 with h0 | h0
    · refine ⟨((√N : ℝ) : ℍ[ℝ]), 0, le_rfl, ?_, by simp [h0]⟩
      rw [Quaternion.star_coe, ← Quaternion.coe_mul, Real.mul_self_sqrt hN.le]
    · have hn : 0 < Quaternion.normSq (v 0) :=
        lt_of_le_of_ne Quaternion.normSq_nonneg fun h => h0 (Quaternion.normSq_eq_zero.1 h.symm)
      set n := Quaternion.normSq (v 0)
      have hv0 : star (v 0) * v 0 = (n : ℍ[ℝ]) := Quaternion.star_mul_self _
      refine ⟨(-√(N / n)) • v 0, -√(N / n) * n, ?_, ?_, ?_⟩
      · have := Real.sqrt_nonneg (N / n)
        nlinarith
      · rw [Quaternion.star_smul, smul_mul_smul_comm, hv0, ← Quaternion.coe_smul]
        congr 1
        simp only [smul_eq_mul, neg_mul_neg]
        rw [Real.mul_self_sqrt (by positivity)]
        field_simp
      · rw [mul_smul_comm, hv0, ← Quaternion.coe_smul]
        rfl
  set e : Fin (m + 1) → ℍ[ℝ] := Pi.single 0 p with he
  set w : Fin (m + 1) → ℍ[ℝ] := v - e with hw
  have hve : star v ⬝ᵥ e = (s : ℍ[ℝ]) := by
    rw [he, dotProduct_single, Pi.star_apply, hvp]
  have hee : star e ⬝ᵥ e = (N : ℍ[ℝ]) := by
    rw [he, dotProduct_single, Pi.star_apply, Pi.single_eq_same, hp]
  have hev : star e ⬝ᵥ v = (s : ℍ[ℝ]) := by
    rw [star_dotProduct_eq_star, hve, Quaternion.star_coe]
  have hwe : star w ⬝ᵥ e = ((s - N : ℝ) : ℍ[ℝ]) := by
    rw [hw, star_sub, sub_dotProduct, hve, hee, Quaternion.coe_sub]
  have hww : qNormSq w = 2 * (N - s) := by
    have h1 : star w ⬝ᵥ w = ((2 * (N - s) : ℝ) : ℍ[ℝ]) := by
      rw [hw, dotProduct_sub, star_sub, sub_dotProduct, sub_dotProduct, hve, hee, hev,
        star_dotProduct_self_eq, ← hNdef]
      norm_cast
      ring_nf
    rw [star_dotProduct_self_eq] at h1
    exact Quaternion.coe_injective h1
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hww
    have : qNormSq (0 : Fin (m + 1) → ℍ[ℝ]) = 0 := qNormSq_eq_zero.2 rfl
    linarith
  refine ⟨qRefl w, p, ?_, ?_, ?_⟩
  · rw [star_qRefl, qRefl_mul_self hw0]
  · rw [star_qRefl, qRefl_mul_self hw0]
  · have h2 : 2 / (2 * (N - s)) * (s - N) = -1 := by
      have : N - s ≠ 0 := by linarith
      field_simp
      ring
    rw [qRefl, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← he, qOuter_mulVec, hwe,
      hww]
    ext1 i
    simp only [Pi.sub_apply, Pi.smul_apply, Quaternion.mul_coe_eq_smul, smul_smul, h2]
    simp [hw]

/-! ### The spectral theorem -/

lemma exists_real_eigenvector {A : QMat (m + 1)} (hA : A.IsHermitian) :
    ∃ (l : ℝ) (x : Fin (m + 1) → ℍ[ℝ]), x ≠ 0 ∧ A *ᵥ x = l • x := by
  let E := PiLp 2 (fun _ : Fin (m + 1) => ℍ[ℝ])
  let T : E →ₗ[ℝ] E :=
    { toFun := fun x => WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)
      map_add' := fun x y => by
        change WithLp.toLp 2 (A *ᵥ (WithLp.ofLp x + WithLp.ofLp y)) = _
        rw [Matrix.mulVec_add]
        rfl
      map_smul' := fun c x => by
        change WithLp.toLp 2 (A *ᵥ (c • WithLp.ofLp x)) = _
        rw [Matrix.mulVec_smul]
        rfl }
  have hin : ∀ x y : E, inner ℝ x y = (star (WithLp.ofLp y) ⬝ᵥ WithLp.ofLp x).re := by
    intro x y
    rw [PiLp.inner_apply, dotProduct, re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Quaternion.inner_def, re_mul_comm]
    rfl
  have hT : T.IsSymmetric := by
    intro x y
    rw [hin, hin]
    change (star (WithLp.ofLp y) ⬝ᵥ A *ᵥ WithLp.ofLp x).re =
      (star (A *ᵥ WithLp.ofLp y) ⬝ᵥ WithLp.ofLp x).re
    rw [star_mulVec_dotProduct, isHermitian_iff_star.1 hA]
  obtain ⟨x, hx⟩ := hT.hasEigenvalue_iSup_of_finiteDimensional.exists_hasEigenvector
  have h1 := congrArg WithLp.ofLp hx.apply_eq_smul
  exact ⟨_, WithLp.ofLp x, fun h => hx.2 (WithLp.ofLp_injective 2 h), h1⟩

theorem exists_unitary_diagonalization {A : QMat m} (hA : A.IsHermitian) :
    ∃ (U : QMat m) (d : Fin m → ℝ), U * star U = 1 ∧ star U * U = 1 ∧
      A = U * Matrix.diagonal (fun i => (d i : ℍ[ℝ])) * star U := by
  induction m with
  | zero => exact ⟨1, 0, by simp, by simp, Subsingleton.elim _ _⟩
  | succ m ih =>
    obtain ⟨l, x, hx, hl⟩ := exists_real_eigenvector hA
    obtain ⟨U, p, hU, hU', hp⟩ := exists_unitary_col x
    have hp0 : p ≠ 0 := by
      rintro rfl
      exact hx (by simpa using hp)
    set A' := star U * A * U with hA'def
    have hA' : A'.IsHermitian := isHermitian_conj' hA U
    have h1 : A' *ᵥ Pi.single 0 p = l • Pi.single 0 p := by
      rw [hA'def, ← Matrix.mulVec_mulVec, ← hp, ← Matrix.mulVec_mulVec, hl, Matrix.mulVec_smul, hp,
        Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]
    have h2 : ∀ i, A' i 0 * p = l • (Pi.single 0 p : Fin (m + 1) → ℍ[ℝ]) i := by
      intro i
      have := congrFun h1 i
      rwa [Matrix.mulVec, dotProduct_single] at this
    have h00 : A' 0 0 = (l : ℍ[ℝ]) := by
      have := h2 0
      rw [Pi.single_eq_same, ← Quaternion.coe_mul_eq_smul] at this
      exact mul_right_cancel₀ hp0 this
    have hi0 : ∀ i : Fin m, A' i.succ 0 = 0 := by
      intro i
      have := h2 i.succ
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i), smul_zero] at this
      exact (mul_eq_zero.1 this).resolve_right hp0
    have h0i : ∀ i : Fin m, A' 0 i.succ = 0 := by
      intro i
      rw [← hA'.apply, hi0, star_zero]
    obtain ⟨V, d, hV, hV', hD⟩ := ih (A := fun i j => A' i.succ j.succ)
      (Matrix.IsHermitian.ext fun i j => hA'.apply _ _)
    have hblock : A' = qBlock 1 0 0 V * Matrix.diagonal (fun i =>
        ((Fin.cons l d : Fin (m + 1) → ℝ) i : ℍ[ℝ])) * star (qBlock 1 0 0 V) := by
      rw [← qBlock_diagonal, star_qBlock_diag, qBlock_diag_mul, qBlock_diag_mul, ← hD,
        eq_qBlock A', h00]
      simp only [star_one, one_mul, mul_one, hi0, h0i]
      rfl
    have hW : qBlock 1 0 0 V * star (qBlock 1 0 0 V) = 1 := by
      rw [star_qBlock_diag, qBlock_diag_mul, hV, star_one, one_mul, qBlock_one]
    have hW' : star (qBlock 1 0 0 V) * qBlock 1 0 0 V = 1 := by
      rw [star_qBlock_diag, qBlock_diag_mul, hV', star_one, one_mul, qBlock_one]
    refine ⟨U * qBlock 1 0 0 V, Fin.cons l d, ?_, ?_, ?_⟩
    · rw [star_mul, mul_assoc, ← mul_assoc _ _ (star U), hW, one_mul, hU]
    · rw [star_mul, mul_assoc, ← mul_assoc _ U, hU', one_mul, hW']
    · have h3 : A = U * A' * star U := by
        rw [hA'def, mul_assoc (star U), ← mul_assoc U, hU, one_mul, mul_assoc, hU, mul_one]
      rw [h3, hblock, star_mul]
      simp only [mul_assoc]

/-! ### The real determinant -/

/-- Multiplication by a quaternionic matrix as a real linear map. -/
def qLin (A : QMat m) : (Fin m → ℍ[ℝ]) →ₗ[ℝ] (Fin m → ℍ[ℝ]) where
  toFun x := A *ᵥ x
  map_add' x y := Matrix.mulVec_add A x y
  map_smul' c x := Matrix.mulVec_smul A c x

/-- The determinant of the real linear map defined by a quaternionic matrix. -/
noncomputable def realDet (A : QMat m) : ℝ := LinearMap.det (qLin A)

lemma realDet_mul (A B : QMat m) : realDet (A * B) = realDet A * realDet B := by
  have h : qLin (A * B) = (qLin A).comp (qLin B) :=
    LinearMap.ext fun x => (Matrix.mulVec_mulVec x A B).symm
  rw [realDet, h, LinearMap.det_comp]
  rfl

lemma realDet_one : realDet (1 : QMat m) = 1 := by
  have h : qLin (1 : QMat m) = LinearMap.id := LinearMap.ext fun x => Matrix.one_mulVec x
  rw [realDet, h, LinearMap.det_id]

lemma realDet_diagonal (d : Fin m → ℝ) :
    realDet (Matrix.diagonal fun i => (d i : ℍ[ℝ])) = (∏ i, d i) ^ 4 := by
  have h : qLin (Matrix.diagonal fun i => (d i : ℍ[ℝ])) =
      LinearMap.pi fun i => (d i • (LinearMap.id : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])).comp (LinearMap.proj i) := by
    refine LinearMap.ext fun x => funext fun i => ?_
    change (Matrix.diagonal (fun i => (d i : ℍ[ℝ])) *ᵥ x) i = d i • x i
    rw [Matrix.mulVec_diagonal, Quaternion.coe_mul_eq_smul]
  rw [realDet, h, LinearMap.det_pi, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [LinearMap.det_smul, LinearMap.det_id, Quaternion.finrank_eq_four, mul_one]

lemma realDet_conj {U : QMat m} (hU : U * star U = 1) (A : QMat m) :
    realDet (U * A * star U) = realDet A := by
  have h : realDet U * realDet (star U) = 1 := by rw [← realDet_mul, hU, realDet_one]
  rw [realDet_mul, realDet_mul, mul_right_comm, h, one_mul]

lemma linearMap_det_one_add_comp {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (f : W →ₗ[ℝ] V)
    (g : V →ₗ[ℝ] W) :
    LinearMap.det (LinearMap.id + f.comp g) = LinearMap.det (LinearMap.id + g.comp f) := by
  classical
  let bV := Module.finBasis ℝ V
  let bW := Module.finBasis ℝ W
  rw [← LinearMap.det_toMatrix bV, ← LinearMap.det_toMatrix bW, map_add, map_add,
    LinearMap.toMatrix_id, LinearMap.toMatrix_id, LinearMap.toMatrix_comp bV bW bV,
    LinearMap.toMatrix_comp bW bV bW, Matrix.det_one_add_mul_comm]

lemma realDet_one_add_vecMulVec (u w : Fin m → ℍ[ℝ]) (b : ℝ) (h : star w ⬝ᵥ u = (b : ℍ[ℝ])) :
    realDet (1 + vecMulVec u (star w)) = (1 + b) ^ 4 := by
  let f : ℍ[ℝ] →ₗ[ℝ] (Fin m → ℍ[ℝ]) :=
    { toFun := fun q i => u i * q
      map_add' := fun p q => funext fun i => mul_add _ _ _
      map_smul' := fun c q => funext fun i => mul_smul_comm _ _ _ }
  let g : (Fin m → ℍ[ℝ]) →ₗ[ℝ] ℍ[ℝ] :=
    { toFun := fun x => star w ⬝ᵥ x
      map_add' := fun x y => dotProduct_add _ _ _
      map_smul' := fun c x => dotProduct_smul _ _ _ }
  have h1 : qLin (1 + vecMulVec u (star w)) = LinearMap.id + f.comp g := by
    refine LinearMap.ext fun x => ?_
    change (1 + vecMulVec u (star w)) *ᵥ x = x + fun i => u i * (star w ⬝ᵥ x)
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
    rfl
  have h2 : LinearMap.id + g.comp f = (1 + b) • (LinearMap.id : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) := by
    refine LinearMap.ext fun q => ?_
    change q + (star w ⬝ᵥ fun i => u i * q) = (1 + b) • q
    have h3 : (star w ⬝ᵥ fun i => u i * q) = (star w ⬝ᵥ u) * q := by
      simp only [dotProduct, Finset.sum_mul, mul_assoc]
    rw [h3, h, Quaternion.coe_mul_eq_smul, add_smul, one_smul]
  rw [realDet, h1, linearMap_det_one_add_comp, h2, LinearMap.det_smul, LinearMap.det_id,
    Quaternion.finrank_eq_four, mul_one]

lemma realDet_qBlock_diag (a : ℝ) {D : QMat m} (hD : D.IsHermitian) :
    realDet (qBlock (a : ℍ[ℝ]) 0 0 D) = a ^ 4 * realDet D := by
  obtain ⟨V, d, hV, hV', h⟩ := exists_unitary_diagonalization hD
  have hW : qBlock 1 0 0 V * star (qBlock 1 0 0 V) = 1 := by
    rw [star_qBlock_diag, qBlock_diag_mul, hV, star_one, one_mul, qBlock_one]
  have h1 : qBlock (a : ℍ[ℝ]) 0 0 D = qBlock 1 0 0 V * Matrix.diagonal (fun i =>
        ((Fin.cons a d : Fin (m + 1) → ℝ) i : ℍ[ℝ])) * star (qBlock 1 0 0 V) := by
    rw [← qBlock_diagonal, star_qBlock_diag, qBlock_diag_mul, qBlock_diag_mul, ← h, star_one,
      one_mul, mul_one]
  rw [h1, realDet_conj hW, realDet_diagonal, h, realDet_conj hV, realDet_diagonal,
    Fin.prod_univ_succ, mul_pow]
  simp

/-! ### Inverses and Schur complements -/

lemma exists_hermitian_inverse {D : QMat m} (hD : D.IsHermitian) (h : realDet D ≠ 0) :
    ∃ D' : QMat m, D'.IsHermitian ∧ D * D' = 1 ∧ D' * D = 1 := by
  obtain ⟨U, d, hU, hU', hd⟩ := exists_unitary_diagonalization hD
  have hd0 : ∀ i, d i ≠ 0 := by
    rw [hd, realDet_conj hU, realDet_diagonal] at h
    intro i hi
    exact h (by rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]; norm_num)
  have h1 : (Matrix.diagonal (fun i => (d i : ℍ[ℝ])) : QMat m) *
      Matrix.diagonal (fun i => (((d i)⁻¹ : ℝ) : ℍ[ℝ])) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext1 i
    rw [← Quaternion.coe_mul, mul_inv_cancel₀ (hd0 i), Quaternion.coe_one]
  have h2 : (Matrix.diagonal (fun i => (((d i)⁻¹ : ℝ) : ℍ[ℝ])) : QMat m) *
      Matrix.diagonal (fun i => (d i : ℍ[ℝ])) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext1 i
    rw [← Quaternion.coe_mul, inv_mul_cancel₀ (hd0 i), Quaternion.coe_one]
  have h3 : ∀ X Y : QMat m, U * X * star U * (U * Y * star U) = U * (X * Y) * star U := by
    intro X Y
    rw [mul_assoc (U * X), ← mul_assoc (star U), ← mul_assoc (star U), hU', one_mul]
    simp only [mul_assoc]
  refine ⟨U * Matrix.diagonal (fun i => (((d i)⁻¹ : ℝ) : ℍ[ℝ])) * star U,
    isHermitian_conj (isHermitian_diagonal _) U, ?_, ?_⟩
  · rw [hd, h3, h1, mul_one, hU]
  · rw [hd, h3, h2, mul_one, hU]

lemma exists_real_form {D : QMat m} (hD : D.IsHermitian) (b : Fin m → ℍ[ℝ]) :
    star b ⬝ᵥ D *ᵥ b = ((qForm D b : ℝ) : ℍ[ℝ]) := by
  refine Quaternion.star_eq_self.1 ?_
  rw [← star_dotProduct_eq_star, star_mulVec_dotProduct, isHermitian_iff_star.1 hD]

lemma qBlock_schur {D D' : QMat m} (hD : D.IsHermitian) (h : D * D' = 1) (a : ℝ)
    (b : Fin m → ℍ[ℝ]) (hD' : D'.IsHermitian) :
    qBlock (a : ℍ[ℝ]) (star b) b D = star (qBlock 1 0 (D' *ᵥ b) 1) *
      qBlock ((a - qForm D' b : ℝ) : ℍ[ℝ]) 0 0 D * qBlock 1 0 (D' *ᵥ b) 1 := by
  have h1 : D *ᵥ (D' *ᵥ b) = b := by rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  have h2 : star (D' *ᵥ b) ᵥ* D = star b := by
    have := Matrix.star_mulVec D (D' *ᵥ b)
    rw [h1, hD] at this
    exact this.symm
  rw [star_qBlock, qBlock_mul, qBlock_mul, h2]
  have h3 : star b ⬝ᵥ (D' *ᵥ b) = ((qForm D' b : ℝ) : ℍ[ℝ]) := exists_real_form hD' b
  have h4 : ((a - qForm D' b : ℝ) : ℍ[ℝ]) + ((qForm D' b : ℝ) : ℍ[ℝ]) = (a : ℍ[ℝ]) := by
    rw [← Quaternion.coe_add]; congr 1; ring
  congr 1
  · have h5 : (fun j => star (1 : ℍ[ℝ]) * (0 : Fin m → ℍ[ℝ]) j + star b j) = star b := by
      ext1 j; simp
    rw [h5, h3, star_one, one_mul, dotProduct_zero, add_zero, mul_one, h4]
  · ext1 j; simp
  · ext1 j; simp [h1]
  · simp

lemma realDet_unipotent (u : Fin m → ℍ[ℝ]) : realDet (qBlock 1 0 u 1) = 1 := by
  have h : qBlock 1 0 u 1 = 1 + vecMulVec (Fin.cons 0 u) (star (Pi.single 0 1)) := by
    rw [← qBlock_one]
    ext1 i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [Matrix.vecMulVec_apply]
  rw [h, realDet_one_add_vecMulVec _ _ 0]
  · norm_num
  · simp [dotProduct, Fin.sum_univ_succ]

lemma realDet_unipotent' (u : Fin m → ℍ[ℝ]) : realDet (star (qBlock 1 0 u 1)) = 1 := by
  have h : star (qBlock 1 0 u 1) = 1 + vecMulVec (Pi.single 0 1) (star (Fin.cons 0 u)) := by
    rw [← qBlock_one, star_qBlock]
    ext1 i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [Matrix.vecMulVec_apply]
  rw [h, realDet_one_add_vecMulVec _ _ 0]
  · norm_num
  · simp [dotProduct, Fin.sum_univ_succ]

lemma realDet_schur {D D' : QMat m} (hD : D.IsHermitian) (h : D * D' = 1) (a : ℝ)
    (b : Fin m → ℍ[ℝ]) (hD' : D'.IsHermitian) :
    realDet (qBlock (a : ℍ[ℝ]) (star b) b D) = (a - qForm D' b) ^ 4 * realDet D := by
  rw [qBlock_schur hD h a b hD', realDet_mul, realDet_mul, realDet_unipotent, realDet_unipotent',
    realDet_qBlock_diag _ hD]
  ring

lemma realDet_add_smul_qOuter {D D' : QMat m} (h : D * D' = 1)
    (b : Fin m → ℍ[ℝ]) (hD' : D'.IsHermitian) (t : ℝ) :
    realDet (D + t • qOuter b) = realDet D * (1 + t * qForm D' b) ^ 4 := by
  have h1 : D + t • qOuter b = D * (1 + vecMulVec (t • (D' *ᵥ b)) (star b)) := by
    rw [mul_add, mul_one, Matrix.mul_vecMulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, h,
      Matrix.one_mulVec, qOuter]
    congr 1
    ext1 i j
    simp [Matrix.vecMulVec_apply]
  rw [h1, realDet_mul, realDet_one_add_vecMulVec _ _ (t * qForm D' b)]
  rw [dotProduct_smul, exists_real_form hD', ← Quaternion.coe_smul]
  rfl

/-! ### Analyticity -/

/-- Conjugation as a continuous real linear map. -/
noncomputable def qStarL : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => star q
      map_add' := star_add
      map_smul' := fun c q => Quaternion.star_smul c q }

/-- The real part as a continuous real linear map. -/
noncomputable def qReL : ℍ[ℝ] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1))

lemma analyticAt_mooreDet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E → QMat m}
    {x : E} (hA : ∀ i j, AnalyticAt ℝ (fun y => A y i j) x) :
    AnalyticAt ℝ (fun y => mooreDet m (A y)) x := by
  induction m with
  | zero => exact analyticAt_const
  | succ m ih =>
    have hre : AnalyticAt ℝ (fun y => (A y 0 0).re) x := (qReL.analyticAt _).comp (hA 0 0)
    have hst : ∀ i j, AnalyticAt ℝ (fun y => star (A y i j)) x := fun i j =>
      (qStarL.analyticAt _).comp (hA i j)
    exact ((hre.add analyticAt_const).mul (ih fun i j => hA _ _)).sub
      (ih fun i j => (hA _ _).add ((hA _ _).mul (hst _ _)))

lemma analyticAt_mooreDet_line (A B : QMat m) (t : ℝ) :
    AnalyticAt ℝ (fun s : ℝ => mooreDet m (A + s • B)) t := by
  refine analyticAt_mooreDet fun i j => ?_
  change AnalyticAt ℝ (fun s : ℝ => A i j + s • B i j) t
  exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)

lemma eq_of_pow_four_eq {p q : ℝ → ℝ} (hp : ∀ t, AnalyticAt ℝ p t) (hq : ∀ t, AnalyticAt ℝ q t)
    (h : ∀ t, p t ^ 4 = q t ^ 4) (h0 : p 0 = q 0) (hq0 : q 0 ≠ 0) : p = q := by
  refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℝ) (z₀ := 0) (fun t _ => hp t) (fun t _ => hq t) ?_
  have h1 : ∀ᶠ t in nhds 0, 0 < p t * q t := by
    refine ((hp 0).continuousAt.mul (hq 0).continuousAt).eventually (lt_mem_nhds ?_)
    rw [Pi.mul_apply, h0]
    exact mul_self_pos.2 hq0
  filter_upwards [h1] with t ht
  have h2 : |p t| = |q t| := by
    refine (pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) (four_ne_zero)).1 ?_
    rw [← abs_pow, ← abs_pow, h t]
  rcases abs_eq_abs.1 h2 with h3 | h3
  · exact h3
  · rw [h3] at ht
    nlinarith [mul_self_nonneg (q t)]

/-! ### The fourth power of the Moore determinant is the real determinant -/

lemma mooreDet_qBlock (a : ℍ[ℝ]) (c b : Fin m → ℍ[ℝ]) (D : QMat m) :
    mooreDet (m + 1) (qBlock a c b D) = (a.re + 1) * mooreDet m D - mooreDet m (D + qOuter b) := rfl

lemma mooreDet_add_qOuter_aux (ih : ∀ A : QMat m, A.IsHermitian → mooreDet m A ^ 4 = realDet A)
    {D D' : QMat m} (hD : D.IsHermitian) (h0 : realDet D ≠ 0) (h : D * D' = 1)
    (hD' : D'.IsHermitian) (b : Fin m → ℍ[ℝ]) :
    mooreDet m (D + qOuter b) = mooreDet m D * (1 + qForm D' b) := by
  have hb : ∀ t : ℝ, (t • qOuter b).IsHermitian := by
    intro t
    refine Matrix.IsHermitian.ext fun i j => ?_
    have := congrFun (congrFun (star_qOuter b) i) j
    rw [Matrix.star_apply] at this
    rw [Matrix.smul_apply, Matrix.smul_apply, Quaternion.star_smul, this]
  have key : (fun t : ℝ => mooreDet m (D + t • qOuter b)) =
      fun t : ℝ => mooreDet m D * (1 + t * qForm D' b) := by
    refine eq_of_pow_four_eq (analyticAt_mooreDet_line _ _) (fun t => ?_) (fun t => ?_) ?_ ?_
    · exact analyticAt_const.mul (analyticAt_const.add (analyticAt_id.mul analyticAt_const))
    · rw [ih _ (hD.add (hb t)), realDet_add_smul_qOuter h b hD', mul_pow, ih _ hD]
    · simp
    · simp only [zero_mul, add_zero, mul_one]
      intro h1
      rw [← ih _ hD, h1] at h0
      norm_num at h0
  simpa using congrFun key 1

lemma mooreDet_qBlock_aux (ih : ∀ A : QMat m, A.IsHermitian → mooreDet m A ^ 4 = realDet A)
    {D D' : QMat m} (hD : D.IsHermitian) (h0 : realDet D ≠ 0) (h : D * D' = 1)
    (hD' : D'.IsHermitian) (a : ℝ) (b : Fin m → ℍ[ℝ]) :
    mooreDet (m + 1) (qBlock (a : ℍ[ℝ]) (star b) b D) = mooreDet m D * (a - qForm D' b) := by
  rw [mooreDet_qBlock, mooreDet_add_qOuter_aux ih hD h0 h hD', Quaternion.re_coe]
  ring

lemma eq_qBlock_of_isHermitian {A : QMat (m + 1)} (hA : A.IsHermitian) :
    A = qBlock (((A 0 0).re : ℝ) : ℍ[ℝ]) (star fun i => A i.succ 0) (fun i => A i.succ 0)
      (fun i j => A i.succ j.succ) := by
  have h1 : (((A 0 0).re : ℝ) : ℍ[ℝ]) = A 0 0 := (Quaternion.star_eq_self.1 (hA.apply 0 0)).symm
  have h2 : (star fun i : Fin m => A i.succ 0) = fun j => A 0 j.succ :=
    funext fun j => hA.apply 0 j.succ
  rw [h1, h2]
  exact eq_qBlock A

lemma isHermitian_block {A : QMat (m + 1)} (hA : A.IsHermitian) :
    (Matrix.IsHermitian (fun i j => A i.succ j.succ : QMat m)) :=
  Matrix.IsHermitian.ext fun _ _ => hA.apply _ _

lemma conj_add_smul_one {U : QMat m} (hU : U * star U = 1) (d : Fin m → ℝ) (t : ℝ) :
    U * Matrix.diagonal (fun i => (d i : ℍ[ℝ])) * star U + t • (1 : QMat m) =
      U * Matrix.diagonal (fun i => ((d i + t : ℝ) : ℍ[ℝ])) * star U := by
  have h1 : (Matrix.diagonal (fun i => ((d i + t : ℝ) : ℍ[ℝ])) : QMat m) =
      Matrix.diagonal (fun i => (d i : ℍ[ℝ])) + t • (1 : QMat m) := by
    ext1 i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.diagonal_apply,
      Matrix.one_apply]
    split_ifs
    · rw [Quaternion.coe_add, ← Quaternion.coe_one, ← Quaternion.coe_smul]
      simp
    · simp
  rw [h1, mul_add, add_mul, mul_smul_comm, mul_one, smul_mul_assoc, hU]

theorem mooreDet_pow_four {A : QMat m} (hA : A.IsHermitian) : mooreDet m A ^ 4 = realDet A := by
  induction m with
  | zero =>
    have : A = 1 := Subsingleton.elim _ _
    rw [this, realDet_one]
    simp [mooreDet]
  | succ m ih =>
    have ih' : ∀ A : QMat m, A.IsHermitian → mooreDet m A ^ 4 = realDet A := fun _ h => ih h
    have hD := isHermitian_block hA
    obtain ⟨V, d, hV, hV', hVd⟩ := exists_unitary_diagonalization hD
    obtain ⟨W, a, hW, hW', hWa⟩ := exists_unitary_diagonalization hA
    have hone : ∀ (n : ℕ) (t : ℝ), (t • (1 : QMat n)).IsHermitian := by
      intro n t
      refine Matrix.IsHermitian.ext fun i j => ?_
      rw [Matrix.smul_apply, Matrix.smul_apply, Quaternion.star_smul, Matrix.one_apply,
        Matrix.one_apply]
      by_cases h : i = j <;> simp [h, eq_comm]
    have h1 : ∀ t : ℝ, realDet (A + t • (1 : QMat (m + 1))) = (∏ i, (a i + t)) ^ 4 := by
      intro t
      rw [hWa, conj_add_smul_one hW, realDet_conj hW, realDet_diagonal]
    have h2 : ∀ t : ℝ, (∀ i, d i + t ≠ 0) →
        mooreDet (m + 1) (A + t • (1 : QMat (m + 1))) ^ 4 = (∏ i, (a i + t)) ^ 4 := by
      intro t ht
      have hAt : (A + t • (1 : QMat (m + 1))).IsHermitian := hA.add (hone _ t)
      rw [← h1]
      set B := A + t • (1 : QMat (m + 1)) with hB
      have hBD : (fun i j => B i.succ j.succ : QMat m) =
          V * Matrix.diagonal (fun i => ((d i + t : ℝ) : ℍ[ℝ])) * star V := by
        rw [← conj_add_smul_one hV, ← hVd]
        refine Matrix.ext fun i j => ?_
        change A i.succ j.succ + t • (1 : QMat (m + 1)) i.succ j.succ =
          A i.succ j.succ + t • (1 : QMat m) i j
        rw [Matrix.one_apply, Matrix.one_apply]
        simp
      have hBH := isHermitian_block hAt
      have h0 : realDet (fun i j => B i.succ j.succ : QMat m) ≠ 0 := by
        rw [hBD, realDet_conj hV, realDet_diagonal]
        exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => ht i)
      obtain ⟨D', hD', h3, -⟩ := exists_hermitian_inverse hBH h0
      rw [eq_qBlock_of_isHermitian hAt, mooreDet_qBlock_aux ih' hBH h0 h3 hD',
        realDet_schur hBH h3 _ _ hD', mul_pow, ih hBH, mul_comm]
    have h3 : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, ∀ i, d i + t ≠ 0 := by
      rw [Filter.eventually_all]
      intro i
      rcases eq_or_ne (d i) 0 with h | h
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [h, zero_add]
        exact ht
      · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
        have : Filter.Tendsto (fun t : ℝ => d i + t) (nhds 0) (nhds (d i)) := by
          have h4 : Continuous fun t : ℝ => d i + t := by fun_prop
          simpa using h4.tendsto 0
        exact this.eventually_ne h
    have hc1 : Filter.Tendsto (fun t : ℝ => mooreDet (m + 1) (A + t • (1 : QMat (m + 1))) ^ 4)
        (nhdsWithin 0 {0}ᶜ) (nhds (mooreDet (m + 1) A ^ 4)) := by
      have h4 : Filter.Tendsto (fun t : ℝ => mooreDet (m + 1) (A + t • (1 : QMat (m + 1))))
          (nhds 0) (nhds (mooreDet (m + 1) A)) := by
        have := (analyticAt_mooreDet_line A 1 0).continuousAt.tendsto
        rwa [zero_smul, add_zero] at this
      exact (h4.pow 4).mono_left nhdsWithin_le_nhds
    have hc2 : Filter.Tendsto (fun t : ℝ => (∏ i, (a i + t)) ^ 4) (nhdsWithin 0 {0}ᶜ)
        (nhds (realDet A)) := by
      have h4 : Continuous fun t : ℝ => (∏ i, (a i + t)) ^ 4 := by fun_prop
      have h5 := h4.tendsto 0
      rw [← h1, zero_smul, add_zero] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique hc1 (hc2.congr' ?_)
    filter_upwards [h3] with t ht
    exact (h2 t ht).symm

theorem mooreDet_unitary {A U : QMat m} (hA : A.IsHermitian) (hU : U * star U = 1)
    (hU' : star U * U = 1) : mooreDet m (U * A * star U) = mooreDet m A := by
  have hone : (1 : QMat m).IsHermitian := Matrix.isHermitian_one
  have hsm : ∀ (t : ℝ) {B : QMat m}, B.IsHermitian → (t • B).IsHermitian := by
    intro t B hB
    refine Matrix.IsHermitian.ext fun i j => ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, Quaternion.star_smul, hB.apply]
  have h1 : ∀ t : ℝ, 1 + t • (U * A * star U - 1) = U * (1 + t • (A - 1)) * star U := by
    intro t
    rw [mul_add, add_mul, mul_one, hU, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one,
      hU]
  have hm : mooreDet m (1 : QMat m) ≠ 0 := by
    intro h
    have := mooreDet_pow_four hone
    rw [h, realDet_one] at this
    norm_num at this
  have key := eq_of_pow_four_eq (analyticAt_mooreDet_line 1 (U * A * star U - 1))
    (analyticAt_mooreDet_line 1 (A - 1)) (fun t => ?_) (by simp) (by simpa using hm)
  · simpa using congrFun key 1
  · rw [h1, mooreDet_pow_four (isHermitian_conj (hone.add (hsm t (hA.sub hone))) U),
      mooreDet_pow_four (hone.add (hsm t (hA.sub hone))), realDet_conj hU]

theorem mooreDet_diagonal (d : Fin m → ℝ) :
    mooreDet m (Matrix.diagonal fun i => (d i : ℍ[ℝ])) = ∏ i, d i := by
  induction m with
  | zero => simp [mooreDet]
  | succ m ih =>
    have h1 : d = Fin.cons (d 0) (fun i => d i.succ) := (Fin.cons_self_tail d).symm
    have h2 : qOuter (0 : Fin m → ℍ[ℝ]) = 0 := by
      ext1 i j
      simp [qOuter, Matrix.vecMulVec_apply]
    rw [h1, ← qBlock_diagonal, mooreDet_qBlock, h2, add_zero, ih, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Quaternion.re_coe]
    ring

lemma isHermitian_smul (t : ℝ) {B : QMat m} (hB : B.IsHermitian) : (t • B).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, Quaternion.star_smul, hB.apply]

lemma isHermitian_qOuter (v : Fin m → ℍ[ℝ]) : (qOuter v).IsHermitian := star_qOuter v

lemma mooreDet_conj_diagonal {U : QMat m} (hU : U * star U = 1) (hU' : star U * U = 1)
    (d : Fin m → ℝ) :
    mooreDet m (U * Matrix.diagonal (fun i => (d i : ℍ[ℝ])) * star U) = ∏ i, d i := by
  rw [mooreDet_unitary (isHermitian_diagonal d) hU hU', mooreDet_diagonal]

/-! ### Values of the form in a diagonalizing basis -/

lemma qForm_diagonal (d : Fin m → ℝ) (y : Fin m → ℍ[ℝ]) :
    qForm (Matrix.diagonal fun i => (d i : ℍ[ℝ])) y = ∑ i, d i * Quaternion.normSq (y i) := by
  rw [qForm, dotProduct, re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal, Pi.star_apply, Quaternion.coe_mul_eq_smul, mul_smul_comm,
    Quaternion.star_mul_self, Quaternion.re_smul, Quaternion.re_coe, smul_eq_mul]

lemma qForm_conj_diagonal (U : QMat m) (d : Fin m → ℝ) (x : Fin m → ℍ[ℝ]) :
    qForm (U * Matrix.diagonal (fun i => (d i : ℍ[ℝ])) * star U) x =
      ∑ i, d i * Quaternion.normSq ((star U *ᵥ x) i) := by
  have h := qForm_conj (Matrix.diagonal fun i => (d i : ℍ[ℝ])) (star U) x
  rw [star_star] at h
  rw [h, qForm_diagonal]

lemma qForm_conj_diagonal_col {U : QMat m} (hU' : star U * U = 1) (d : Fin m → ℝ) (i : Fin m) :
    qForm (U * Matrix.diagonal (fun i => (d i : ℍ[ℝ])) * star U) (U *ᵥ Pi.single i 1) = d i := by
  rw [qForm_conj_diagonal, Matrix.mulVec_mulVec, hU', Matrix.one_mulVec,
    Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

lemma mulVec_ne_zero_of_left_inv {U V : QMat m} (h : V * U = 1) {x : Fin m → ℍ[ℝ]} (hx : x ≠ 0) :
    U *ᵥ x ≠ 0 := by
  intro h1
  apply hx
  rw [← Matrix.one_mulVec x, ← h, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]

/-- A nonnegative form has a diagonalization with nonnegative entries. -/
lemma QPos.exists_diagonalization {A : QMat m} (hA : QPos A) :
    ∃ (U : QMat m) (d : Fin m → ℝ), U * star U = 1 ∧ star U * U = 1 ∧ (∀ i, 0 ≤ d i) ∧
      A = U * Matrix.diagonal (fun i => (d i : ℍ[ℝ])) * star U := by
  obtain ⟨U, d, hU, hU', h⟩ := exists_unitary_diagonalization hA.1
  refine ⟨U, d, hU, hU', fun i => ?_, h⟩
  rw [← qForm_conj_diagonal_col hU' d i, ← h]
  exact hA.2 _

lemma conj_diagonal_eq_sum (U : QMat m) (d : Fin m → ℝ) :
    U * Matrix.diagonal (fun i => (d i : ℍ[ℝ])) * star U =
      ∑ i, d i • qOuter (U *ᵥ Pi.single i 1) := by
  ext1 a b
  rw [Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply, Matrix.smul_apply, qOuter, Matrix.vecMulVec_apply,
    Matrix.mulVec_single_one, Quaternion.mul_coe_eq_smul, smul_mul_assoc]
  rfl

lemma mooreDet_eq_zero_of_mulVec {A : QMat m} (hA : A.IsHermitian) {x : Fin m → ℍ[ℝ]}
    (hx : x ≠ 0) (h : A *ᵥ x = 0) : mooreDet m A = 0 := by
  obtain ⟨U, d, hU, hU', hd⟩ := exists_unitary_diagonalization hA
  have hy : star U *ᵥ x ≠ 0 := mulVec_ne_zero_of_left_inv hU hx
  have h1 : Matrix.diagonal (fun i => (d i : ℍ[ℝ])) *ᵥ (star U *ᵥ x) = 0 := by
    have h2 : star U *ᵥ (A *ᵥ x) = 0 := by rw [h, Matrix.mulVec_zero]
    rwa [hd, Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc, hU', one_mul,
      ← Matrix.mulVec_mulVec] at h2
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have h3 := congrFun h1 i
  rw [Matrix.mulVec_diagonal, Pi.zero_apply] at h3
  have h4 : d i = 0 := by
    have := (mul_eq_zero.1 h3).resolve_right hi
    exact Quaternion.coe_injective (by simpa using this)
  rw [hd, mooreDet_conj_diagonal hU hU', Finset.prod_eq_zero (Finset.mem_univ i) h4]

lemma QPos.mulVec_eq_zero {A : QMat m} (hA : QPos A) {x : Fin m → ℍ[ℝ]} (h : qForm A x = 0) :
    A *ᵥ x = 0 := by
  obtain ⟨U, d, hU, hU', hd0, hd⟩ := hA.exists_diagonalization
  rw [hd, qForm_conj_diagonal, Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (hd0 i) Quaternion.normSq_nonneg] at h
  have h1 : Matrix.diagonal (fun i => (d i : ℍ[ℝ])) *ᵥ (star U *ᵥ x) = 0 := by
    ext1 i
    rw [Matrix.mulVec_diagonal, Pi.zero_apply]
    rcases mul_eq_zero.1 (h i (Finset.mem_univ i)) with h2 | h2
    · rw [h2, Quaternion.coe_zero, zero_mul]
    · rw [Quaternion.normSq_eq_zero.1 h2, mul_zero]
  rw [hd, mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]

/-! ### Stability of positivity -/

lemma QPos.conj {A : QMat m} (hA : QPos A) (P : QMat m) : QPos (star P * A * P) :=
  ⟨isHermitian_conj' hA.1 P, fun x => by rw [qForm_conj]; exact hA.2 _⟩

lemma qForm_block (A : QMat (m + 1)) (x : Fin m → ℍ[ℝ]) :
    qForm (fun i j => A i.succ j.succ : QMat m) x = qForm A (Fin.cons 0 x) := by
  simp [qForm, dotProduct, Matrix.mulVec, Fin.sum_univ_succ]

lemma QPos.block {A : QMat (m + 1)} (hA : QPos A) :
    QPos (fun i j => A i.succ j.succ : QMat m) :=
  ⟨isHermitian_block hA.1, fun x => by rw [qForm_block]; exact hA.2 _⟩

lemma qForm_add (A B : QMat m) (x : Fin m → ℍ[ℝ]) : qForm (A + B) x = qForm A x + qForm B x := by
  rw [qForm, Matrix.add_mulVec, dotProduct_add, Quaternion.re_add]
  rfl

lemma qForm_smul (t : ℝ) (A : QMat m) (x : Fin m → ℍ[ℝ]) : qForm (t • A) x = t * qForm A x := by
  rw [qForm, Matrix.smul_mulVec, dotProduct_smul, Quaternion.re_smul]
  rfl

lemma QPos.add {A B : QMat m} (hA : QPos A) (hB : QPos B) : QPos (A + B) :=
  ⟨hA.1.add hB.1, fun x => by rw [qForm_add]; exact add_nonneg (hA.2 x) (hB.2 x)⟩

lemma QPos.smul {A : QMat m} (hA : QPos A) {t : ℝ} (ht : 0 ≤ t) : QPos (t • A) :=
  ⟨isHermitian_smul t hA.1, fun x => by rw [qForm_smul]; exact mul_nonneg ht (hA.2 x)⟩

lemma qPos_qOuter (v : Fin m → ℍ[ℝ]) : QPos (qOuter v) := by
  refine ⟨isHermitian_qOuter v, fun x => ?_⟩
  have h : star x ⬝ᵥ (fun i => v i * (star v ⬝ᵥ x)) = star (star v ⬝ᵥ x) * (star v ⬝ᵥ x) := by
    rw [← star_dotProduct_eq_star]
    simp only [dotProduct, Finset.sum_mul, mul_assoc]
  rw [qForm, qOuter_mulVec, h, Quaternion.star_mul_self, Quaternion.re_coe]
  exact Quaternion.normSq_nonneg

/-! ### The pairing -/

lemma qPair_eq_sum (A B : QMat m) : qPair A B = ∑ i, ∑ j, (A i j * B j i).re := by
  simp only [qPair, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, re_sum]

lemma qPair_comm (A B : QMat m) : qPair A B = qPair B A := by
  rw [qPair_eq_sum, qPair_eq_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => re_mul_comm _ _

lemma qPair_qOuter (A : QMat m) (v : Fin m → ℍ[ℝ]) : qPair A (qOuter v) = qForm A v := by
  rw [qPair_eq_sum, qForm, dotProduct, re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [re_mul_comm, Matrix.mulVec, dotProduct, Finset.sum_mul, re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [qOuter, Matrix.vecMulVec_apply, mul_assoc]

lemma qPair_sum_smul (A : QMat m) {ι : Type*} (s : Finset ι) (d : ι → ℝ) (B : ι → QMat m) :
    qPair A (∑ i ∈ s, d i • B i) = ∑ i ∈ s, d i * qPair A (B i) := by
  simp only [qPair, Finset.mul_sum, Matrix.trace_sum, re_sum, mul_smul_comm, Matrix.trace_smul,
    Quaternion.re_smul, smul_eq_mul]

/-! ### Rank-one directions -/

lemma mooreDet_qBlock_add_smul_single (a : ℍ[ℝ]) (c b : Fin m → ℍ[ℝ]) (D : QMat m) (t : ℝ) :
    mooreDet (m + 1) (qBlock a c b D + t • Matrix.single 0 0 1) =
      mooreDet (m + 1) (qBlock a c b D) + t * mooreDet m D := by
  have h : qBlock a c b D + t • Matrix.single 0 0 1 = qBlock (a + (t : ℍ[ℝ])) c b D := by
    ext1 i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [(Fin.succ_ne_zero _).symm, ← Quaternion.coe_mul_eq_smul]
  rw [h, mooreDet_qBlock, mooreDet_qBlock, Quaternion.re_add, Quaternion.re_coe]
  ring

lemma mooreDet_add_smul_single (A : QMat (m + 1)) (t : ℝ) :
    mooreDet (m + 1) (A + t • Matrix.single 0 0 1) =
      mooreDet (m + 1) A + t * mooreDet m (fun i j => A i.succ j.succ) := by
  have h := mooreDet_qBlock_add_smul_single (A 0 0) (fun j => A 0 j.succ) (fun i => A i.succ 0)
    (fun i j => A i.succ j.succ) t
  rw [← eq_qBlock A] at h
  exact h

lemma qOuter_mulVec_eq (U : QMat m) (w : Fin m → ℍ[ℝ]) :
    qOuter (U *ᵥ w) = U * qOuter w * star U := by
  rw [qOuter, qOuter, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec,
    Matrix.star_eq_conjTranspose]

lemma qOuter_single (p : ℍ[ℝ]) :
    qOuter (Pi.single 0 p : Fin (m + 1) → ℍ[ℝ]) =
      Quaternion.normSq p • (Matrix.single 0 0 1 : QMat (m + 1)) := by
  ext1 i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [qOuter, Matrix.vecMulVec_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm,
      Quaternion.self_mul_star, ← Quaternion.coe_mul_eq_smul]

lemma mooreDet_add_smul_qOuter_aux {A U : QMat (m + 1)} (hA : A.IsHermitian)
    (hU : U * star U = 1) (hU' : star U * U = 1) (p : ℍ[ℝ]) (t : ℝ) :
    mooreDet (m + 1) (A + t • qOuter (U *ᵥ Pi.single 0 p)) = mooreDet (m + 1) A +
      t * (Quaternion.normSq p *
        mooreDet m (fun i j => (star U * A * U) i.succ j.succ)) := by
  have h1 : A = U * (star U * A * U) * star U := by
    rw [mul_assoc (star U), ← mul_assoc U, hU, one_mul, mul_assoc, hU, mul_one]
  have hA' : (star U * A * U).IsHermitian := isHermitian_conj' hA U
  have h2 : A + t • qOuter (U *ᵥ Pi.single 0 p) =
      U * (star U * A * U + t • qOuter (Pi.single 0 p)) * star U := by
    rw [mul_add, add_mul, ← h1, qOuter_mulVec_eq, mul_smul_comm, smul_mul_assoc]
  have h3 : mooreDet (m + 1) A = mooreDet (m + 1) (star U * A * U) := by
    conv_lhs => rw [h1]
    exact mooreDet_unitary hA' hU hU'
  rw [h2, mooreDet_unitary (hA'.add (isHermitian_smul t (isHermitian_qOuter _))) hU hU',
    qOuter_single, smul_smul, mooreDet_add_smul_single, h3, mul_assoc t]

/-! ### Smoothness and the derivative -/

/-- The Moore determinant as a function on the space of families of entries. -/
lemma contDiff_mooreDet_entries :
    ContDiff ℝ ∞ (fun M : Fin m → Fin m → ℍ[ℝ] => mooreDet m M) := by
  have h : AnalyticOnNhd ℝ (fun M : Fin m → Fin m → ℍ[ℝ] => mooreDet m M) Set.univ := by
    intro x _
    refine analyticAt_mooreDet fun i j => ?_
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℍ[ℝ]) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℍ[ℝ]) i)).analyticAt x
  exact contDiffOn_univ.1 (h.contDiffOn uniqueDiffOn_univ)

/-- The determinant of a smooth family of matrices is smooth. -/
theorem contDiffOn_mooreDet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {A : E → QMat m} (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) s) :
    ContDiffOn ℝ ∞ (fun x => mooreDet m (A x)) s :=
  contDiff_mooreDet_entries.comp_contDiffOn (contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => hA i j)

theorem mooreDet_smul (c : ℝ) (A : QMat m) (hA : A.IsHermitian) :
    mooreDet m (c • A) = c ^ m * mooreDet m A := by
  obtain ⟨U, d, hU, hU', hd⟩ := exists_unitary_diagonalization hA
  have h1 : c • A = U * Matrix.diagonal (fun i => ((c * d i : ℝ) : ℍ[ℝ])) * star U := by
    have h2 : (Matrix.diagonal (fun i => ((c * d i : ℝ) : ℍ[ℝ])) : QMat m) =
        c • Matrix.diagonal (fun i => (d i : ℍ[ℝ])) := by
      rw [← Matrix.diagonal_smul]
      congr 1
      ext1 i
      rw [Quaternion.coe_mul, Quaternion.coe_mul_eq_smul]
      rfl
    rw [h2, mul_smul_comm, smul_mul_assoc, ← hd]
  rw [h1, mooreDet_conj_diagonal hU hU', hd, mooreDet_conj_diagonal hU hU', Finset.prod_mul_distrib]
  simp

theorem QPosDef.mooreDet_pos {A : QMat m} (hA : QPosDef A) : 0 < mooreDet m A := by
  obtain ⟨U, d, hU, hU', hd⟩ := exists_unitary_diagonalization hA.1
  rw [hd, mooreDet_conj_diagonal hU hU']
  refine Finset.prod_pos fun i _ => ?_
  rw [← qForm_conj_diagonal_col hU' d i, ← hd]
  refine hA.2 _ (mulVec_ne_zero_of_left_inv hU' fun h => ?_)
  have := congrFun h i
  rw [Pi.single_eq_same] at this
  exact one_ne_zero this

theorem QPos.mooreDet_nonneg {A : QMat m} (hA : QPos A) : 0 ≤ mooreDet m A := by
  obtain ⟨U, d, hU, hU', hd0, hd⟩ := hA.exists_diagonalization
  rw [hd, mooreDet_conj_diagonal hU hU']
  exact Finset.prod_nonneg fun i _ => hd0 i

/-- A positive semidefinite matrix with nonzero determinant is positive definite. -/
theorem QPos.posDef_of_det_ne_zero {A : QMat m} (hA : QPos A) (h : mooreDet m A ≠ 0) :
    QPosDef A := by
  refine ⟨hA.1, fun x hx => lt_of_le_of_ne (hA.2 x) fun h0 => h ?_⟩
  exact mooreDet_eq_zero_of_mulVec hA.1 hx (hA.mulVec_eq_zero h0.symm)

lemma hasDerivAt_mooreDet_line (A B : QMat m) :
    HasDerivAt (fun t : ℝ => mooreDet m (A + t • B)) (mooreDeriv A B) 0 :=
  (analyticAt_mooreDet_line A B 0).differentiableAt.hasDerivAt

lemma mooreDeriv_eq_of_affine {A B : QMat m} {c k : ℝ}
    (h : ∀ t : ℝ, mooreDet m (A + t • B) = c + t * k) : mooreDeriv A B = k := by
  have h1 : (fun t : ℝ => mooreDet m (A + t • B)) = fun t => c + t * k := funext h
  have h2 : HasDerivAt (fun t : ℝ => c + t * k) k 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const k).const_add c
  rw [mooreDeriv, h1, h2.deriv]

lemma mooreDeriv_eq_fderiv (A B : QMat m) :
    mooreDeriv A B = fderiv ℝ (fun M : Fin m → Fin m → ℍ[ℝ] => mooreDet m M) A B := by
  let F : (Fin m → Fin m → ℍ[ℝ]) → ℝ := fun M => mooreDet m M
  let A' : Fin m → Fin m → ℍ[ℝ] := A
  let B' : Fin m → Fin m → ℍ[ℝ] := B
  have h1 : HasDerivAt (fun t : ℝ => A' + t • B') B' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const B').const_add A'
  have h2 : HasFDerivAt F (fderiv ℝ F A') (A' + (0 : ℝ) • B') := by
    rw [zero_smul, add_zero]
    exact (contDiff_mooreDet_entries.differentiable (by simp) A').hasFDerivAt
  exact (h2.comp_hasDerivAt (0 : ℝ) h1).deriv

/-- The derivative of the Moore determinant as a linear map. -/
noncomputable def mooreDerivL (A : QMat m) : QMat m →ₗ[ℝ] ℝ where
  toFun B := mooreDeriv A B
  map_add' B C := by
    simp only [mooreDeriv_eq_fderiv]
    exact map_add (fderiv ℝ (fun M : Fin m → Fin m → ℍ[ℝ] => mooreDet m M) A) B C
  map_smul' c B := by
    simp only [mooreDeriv_eq_fderiv]
    exact map_smul (fderiv ℝ (fun M : Fin m → Fin m → ℍ[ℝ] => mooreDet m M) A) c B

lemma mooreCof_apply (A : QMat m) (a b : Fin m) :
    mooreCof A a b = ∑ α, ((1 / 2 * mooreDeriv A (Matrix.single b a (qUnit α) +
      Matrix.single a b (star (qUnit α))) : ℝ) : ℍ[ℝ]) * star (qUnit α) := by
  unfold mooreCof
  split_ifs with h
  · subst h
    have h1 : ∀ q : ℍ[ℝ], mooreDeriv A (Matrix.single a a q + Matrix.single a a (star q)) =
        2 * q.re * mooreDeriv A (Matrix.single a a 1) := by
      intro q
      have h2 : Matrix.single a a q + Matrix.single a a (star q) =
          (2 * q.re) • (Matrix.single a a 1 : QMat m) := by
        rw [← Matrix.single_add, Matrix.smul_single, Quaternion.self_add_star,
          ← Quaternion.coe_mul_eq_smul, mul_one, two_mul, two_mul, Quaternion.coe_add]
      rw [h2]
      exact map_smul (mooreDerivL A) _ _
    have e0 : 1 / 2 * (2 * (qUnit 0).re * mooreDeriv A (Matrix.single a a 1)) =
        mooreDeriv A (Matrix.single a a 1) := by
      simp [qUnit]
    have e1 : ∀ i : Fin 3, 1 / 2 * (2 * (qUnit i.succ).re * mooreDeriv A (Matrix.single a a 1)) =
        0 := by
      intro i
      fin_cases i <;> simp [qUnit]
    simp only [Fin.sum_univ_succ (n := 3), h1, e0, e1]
    simp [qUnit]
  · rfl

/-- The real linear functional attached to an entry of the cofactor. -/
noncomputable def mooreEntryL (A : QMat m) (a b : Fin m) : ℍ[ℝ] →ₗ[ℝ] ℝ where
  toFun q := 1 / 2 * mooreDeriv A (Matrix.single b a q + Matrix.single a b (star q))
  map_add' p q := by
    have h : Matrix.single b a (p + q) + Matrix.single a b (star (p + q)) =
        (Matrix.single b a p + Matrix.single a b (star p)) +
          (Matrix.single b a q + Matrix.single a b (star q)) := by
      rw [star_add, Matrix.single_add, Matrix.single_add]
      abel
    rw [h, ← mul_add]
    congr 1
    exact map_add (mooreDerivL A) _ _
  map_smul' c q := by
    have h : Matrix.single b a (c • q) + Matrix.single a b (star (c • q)) =
        c • (Matrix.single b a q + Matrix.single a b (star q)) := by
      rw [Quaternion.star_smul, smul_add, Matrix.smul_single, Matrix.smul_single]
    rw [h, RingHom.id_apply, smul_eq_mul, mul_left_comm]
    congr 1
    exact map_smul (mooreDerivL A) _ _

lemma quaternion_eq_units (q : ℍ[ℝ]) : q = q.re • qUnit 0 + q.imI • qUnit 1 + q.imJ • qUnit 2 +
    q.imK • qUnit 3 := by
  ext <;> simp [qUnit]

lemma re_mooreCof_mul (A : QMat m) (a b : Fin m) (q : ℍ[ℝ]) :
    (mooreCof A a b * q).re =
      1 / 2 * mooreDeriv A (Matrix.single b a q + Matrix.single a b (star q)) := by
  have h1 : mooreCof A a b =
      ∑ α, ((mooreEntryL A a b (qUnit α) : ℝ) : ℍ[ℝ]) * star (qUnit α) := mooreCof_apply A a b
  change _ = mooreEntryL A a b q
  rw [h1]
  conv_rhs => rw [quaternion_eq_units q]
  simp only [map_add, map_smul, Fin.sum_univ_four, smul_eq_mul]
  generalize mooreEntryL A a b (qUnit 0) = c0
  generalize mooreEntryL A a b (qUnit 1) = c1
  generalize mooreEntryL A a b (qUnit 2) = c2
  generalize mooreEntryL A a b (qUnit 3) = c3
  simp [qUnit]
  ring

lemma eq_of_forall_re_mul {p r : ℍ[ℝ]} (h : ∀ q : ℍ[ℝ], (p * q).re = (r * q).re) : p = r := by
  have h1 := h (star (p - r))
  have h2 : ((p - r) * star (p - r)).re = 0 := by
    rw [sub_mul, Quaternion.re_sub, h1, sub_self]
  rw [Quaternion.self_mul_star, Quaternion.re_coe, Quaternion.normSq_eq_zero] at h2
  exact sub_eq_zero.1 h2

theorem mooreCof_isHermitian (A : QMat m) (hA : A.IsHermitian) : (mooreCof A).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => eq_of_forall_re_mul fun q => ?_
  have h : (star (mooreCof A j i) * q).re = (mooreCof A j i * star q).re := by
    rw [← Quaternion.re_star, star_mul, star_star, re_mul_comm]
  rw [h, re_mooreCof_mul, re_mooreCof_mul, star_star, add_comm]

theorem qPair_mooreCof {A B : QMat m} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    qPair (mooreCof A) B = mooreDeriv A B := by
  have h1 : ∀ a b, (mooreCof A a b * B b a).re =
      1 / 2 * mooreDerivL A (Matrix.single b a (B b a)) +
        1 / 2 * mooreDerivL A (Matrix.single a b (B a b)) := by
    intro a b
    rw [re_mooreCof_mul, hB.apply, ← mul_add, ← map_add]
    rfl
  have h2 : mooreDerivL A B = ∑ a, ∑ b, mooreDerivL A (Matrix.single a b (B a b)) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single B]
    simp only [map_sum]
  change _ = mooreDerivL A B
  rw [qPair_eq_sum]
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun a b => mooreDerivL A (Matrix.single b a (B b a))), ← h2]
  ring

lemma qForm_mooreCof {A : QMat m} (hA : A.IsHermitian) (v : Fin m → ℍ[ℝ]) :
    qForm (mooreCof A) v = mooreDeriv A (qOuter v) := by
  rw [← qPair_qOuter, qPair_mooreCof hA (isHermitian_qOuter v)]

lemma qForm_mooreCof_aux {A U : QMat (m + 1)} (hA : A.IsHermitian)
    (hU : U * star U = 1) (hU' : star U * U = 1) (p : ℍ[ℝ]) :
    qForm (mooreCof A) (U *ᵥ Pi.single 0 p) = Quaternion.normSq p *
      mooreDet m (fun i j => (star U * A * U) i.succ j.succ) := by
  rw [qForm_mooreCof hA]
  exact mooreDeriv_eq_of_affine (mooreDet_add_smul_qOuter_aux hA hU hU' p)

theorem contDiffOn_mooreCof {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {A : E → QMat m} (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) s) (i j : Fin m) :
    ContDiffOn ℝ ∞ (fun x => mooreCof (A x) i j) s := by
  have hA' : ContDiffOn (F := Fin m → Fin m → ℍ[ℝ]) ℝ ∞ A s :=
    contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => hA i j
  have h1 : ∀ B : QMat m, ContDiffOn ℝ ∞ (fun x => mooreDeriv (A x) B) s := by
    intro B
    simp only [mooreDeriv_eq_fderiv]
    have h2 : ContDiff ℝ ∞ (fderiv ℝ (fun M : Fin m → Fin m → ℍ[ℝ] => mooreDet m M)) :=
      contDiff_mooreDet_entries.fderiv_right (by simp)
    exact (h2.comp_contDiffOn hA').clm_apply contDiffOn_const
  simp only [mooreCof_apply, Quaternion.coe_mul_eq_smul]
  exact ContDiffOn.sum fun α _ => (contDiffOn_const.mul (h1 _)).smul contDiffOn_const

theorem QPos.mooreCof_pos {A : QMat m} (hA : QPos A) : QPos (mooreCof A) := by
  refine ⟨mooreCof_isHermitian A hA.1, fun x => ?_⟩
  cases m with
  | zero => simp [qForm]
  | succ m =>
    obtain ⟨U, p, hU, hU', rfl⟩ := exists_unitary_col x
    rw [qForm_mooreCof_aux hA.1 hU hU']
    exact mul_nonneg Quaternion.normSq_nonneg (hA.conj U).block.mooreDet_nonneg

theorem qPair_mooreCof_self {A : QMat m} (hA : A.IsHermitian) :
    qPair (mooreCof A) A = m * mooreDet m A := by
  rw [qPair_mooreCof hA hA, mooreDeriv]
  have h1 : (fun t : ℝ => mooreDet m (A + t • A)) = fun t => (1 + t) ^ m * mooreDet m A := by
    ext1 t
    rw [← mooreDet_smul _ _ hA, add_smul, one_smul]
  have h2 : HasDerivAt (fun t : ℝ => (1 + t) ^ m * mooreDet m A) (m * mooreDet m A) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).pow m).mul_const (mooreDet m A)
  rw [h1, h2.deriv]

/-- The cofactor of a singular positive semidefinite matrix annihilates its image. -/
theorem QPos.mooreCof_mul_eq_zero {A : QMat m} (hA : QPos A) (h : mooreDet m A = 0) :
    mooreCof A * A = 0 := by
  obtain ⟨U, d, hU, hU', hd0, hd⟩ := hA.mooreCof_pos.exists_diagonalization
  rw [conj_diagonal_eq_sum] at hd
  have h1 : ∑ i, d i * qForm A (U *ᵥ Pi.single i 1) = 0 := by
    have h2 := qPair_mooreCof_self hA.1
    rw [h, mul_zero, qPair_comm, hd, qPair_sum_smul] at h2
    simpa only [qPair_qOuter] using h2
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hd0 i) (hA.2 _)] at h1
  have h3 : A * mooreCof A = 0 := by
    rw [hd, Finset.mul_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [mul_smul_comm]
    rcases mul_eq_zero.1 (h1 i hi) with h4 | h4
    · rw [h4, zero_smul]
    · rw [qOuter, Matrix.mul_vecMulVec, hA.mulVec_eq_zero h4, Matrix.zero_vecMulVec, smul_zero]
  have h5 := congrArg star h3
  rwa [star_mul, star_zero, isHermitian_iff_star.1 hA.1,
    isHermitian_iff_star.1 (mooreCof_isHermitian A hA.1)] at h5

/-- The determinant is affine along rank-one directions. -/
theorem mooreDet_add_smul_qOuter {A : QMat m} (hA : A.IsHermitian) (v : Fin m → ℍ[ℝ]) (t : ℝ) :
    mooreDet m (A + t • qOuter v) = mooreDet m A + t * qForm (mooreCof A) v := by
  cases m with
  | zero => simp [qForm, mooreDet]
  | succ m =>
    obtain ⟨U, p, hU, hU', rfl⟩ := exists_unitary_col v
    rw [qForm_mooreCof_aux hA hU hU', mooreDet_add_smul_qOuter_aux hA hU hU']

/-- Monotonicity on positive semidefinite matrices. -/
theorem mooreDet_mono {A B : QMat m} (hA : QPos A) (hAB : QPos (B - A)) :
    mooreDet m A ≤ mooreDet m B := by
  obtain ⟨U, d, hU, hU', hd0, hd⟩ := hAB.exists_diagonalization
  rw [conj_diagonal_eq_sum] at hd
  have key : ∀ s : Finset (Fin m), QPos (A + ∑ i ∈ s, d i • qOuter (U *ᵥ Pi.single i 1)) ∧
      mooreDet m A ≤ mooreDet m (A + ∑ i ∈ s, d i • qOuter (U *ᵥ Pi.single i 1)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hA
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, add_comm (d i • _), ← add_assoc]
      refine ⟨ih.1.add ((qPos_qOuter _).smul (hd0 i)), ih.2.trans ?_⟩
      rw [mooreDet_add_smul_qOuter ih.1.1]
      exact le_add_of_nonneg_right (mul_nonneg (hd0 i) (ih.1.mooreCof_pos.2 _))
  have h := (key Finset.univ).2
  rwa [← hd, add_sub_cancel] at h

/-- The first diagonal entry of the cofactor is the determinant of the complementary block. -/
theorem mooreCof_zero_zero {A : QMat (m + 1)} (hA : A.IsHermitian) :
    mooreCof A 0 0 = ((mooreDet m (fun i j => A i.succ j.succ) : ℝ) : ℍ[ℝ]) := by
  rw [mooreCof, ite_eq_left rfl, mooreDeriv_eq_of_affine (mooreDet_add_smul_single A)]

/-- If the form of `A` vanishes at some nonzero `x` orthogonal to `v`, together with `A x = 0`
modulo `v`, then the cofactor form vanishes at `v`. -/
theorem qForm_mooreCof_eq_zero {A : QMat m} (hA : A.IsHermitian) {v x : Fin m → ℍ[ℝ]} (hx : x ≠ 0)
    (hvx : star v ⬝ᵥ x = 0) (hAx : ∃ c : ℍ[ℝ], A *ᵥ x = fun i => v i * c) :
    qForm (mooreCof A) v = 0 := by
  cases m with
  | zero => simp [qForm]
  | succ m =>
    obtain ⟨U, p, hU, hU', rfl⟩ := exists_unitary_col v
    obtain ⟨c, hc⟩ := hAx
    rw [qForm_mooreCof_aux hA hU hU']
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    have hy : star U *ᵥ x ≠ 0 := mulVec_ne_zero_of_left_inv hU hx
    have hy0 : (star U *ᵥ x) 0 = 0 := by
      rw [star_mulVec_dotProduct, dotProduct, Fin.sum_univ_succ] at hvx
      simpa [hp] using hvx
    have hAy : (star U * A * U) *ᵥ (star U *ᵥ x) = fun i => (Pi.single 0 p : _ → ℍ[ℝ]) i * c := by
      have h1 : (fun i => (U *ᵥ Pi.single 0 p) i * c) =
          U *ᵥ fun i => (Pi.single 0 p : _ → ℍ[ℝ]) i * c := by
        ext1 i
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
      rw [Matrix.mulVec_mulVec, mul_assoc, hU, mul_one, ← Matrix.mulVec_mulVec, hc, h1,
        Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]
    have hz : (fun i : Fin m => (star U *ᵥ x) i.succ) ≠ 0 := by
      intro h
      refine hy (funext fun i => ?_)
      refine Fin.cases hy0 (fun i => ?_) i
      exact congrFun h i
    have hDz : (fun i j => (star U * A * U) i.succ j.succ : QMat m) *ᵥ
        (fun i : Fin m => (star U *ᵥ x) i.succ) = 0 := by
      ext1 i
      have h1 := congrFun hAy i.succ
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hy0, mul_zero, zero_add,
        Pi.single_eq_of_ne (Fin.succ_ne_zero i), zero_mul] at h1
      exact h1
    rw [mooreDet_eq_zero_of_mulVec (isHermitian_block (isHermitian_conj' hA U)) hz hDz, mul_zero]

/-- Schur complement of the first entry over a positive definite block. -/
theorem exists_schur {M : QMat (m + 1)} (hM : M.IsHermitian)
    (hD : QPosDef (fun i j : Fin m => M i.succ j.succ)) :
    ∃ σ : ℝ, mooreDet (m + 1) M = mooreDet m (fun i j => M i.succ j.succ) * σ ∧
      QPos (M - Matrix.single 0 0 (σ : ℍ[ℝ])) := by
  set D : QMat m := fun i j => M i.succ j.succ with hDdef
  have h0 : realDet D ≠ 0 := by
    rw [← mooreDet_pow_four hD.1]
    exact pow_ne_zero _ hD.mooreDet_pos.ne'
  obtain ⟨D', hD', h1, -⟩ := exists_hermitian_inverse hD.1 h0
  set b : Fin m → ℍ[ℝ] := fun i => M i.succ 0 with hb
  have hMb : M = qBlock (((M 0 0).re : ℝ) : ℍ[ℝ]) (star b) b D := eq_qBlock_of_isHermitian hM
  refine ⟨(M 0 0).re - qForm D' b, ?_, ?_⟩
  · conv_lhs => rw [hMb]
    exact mooreDet_qBlock_aux (fun _ h => mooreDet_pow_four h) hD.1 h0 h1 hD' _ b
  · have h2 : M - Matrix.single 0 0 (((M 0 0).re - qForm D' b : ℝ) : ℍ[ℝ]) =
        qBlock ((qForm D' b : ℝ) : ℍ[ℝ]) (star b) b D := by
      conv_lhs => rw [hMb]
      ext1 i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
        simp [(Fin.succ_ne_zero _).symm]
    rw [h2, qBlock_schur hD.1 h1 _ b hD', sub_self]
    refine QPos.conj ⟨?_, fun x => ?_⟩ _
    · rw [isHermitian_iff_star, star_qBlock_diag, isHermitian_iff_star.1 hD.1]
      simp
    · have h3 : qForm (qBlock ((0 : ℝ) : ℍ[ℝ]) 0 0 D) x = qForm D fun i => x i.succ := by
        simp [qForm, dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
      rw [h3]
      rcases eq_or_ne (fun i : Fin m => x i.succ) 0 with h4 | h4
      · rw [h4]; simp [qForm]
      · exact (hD.2 _ h4).le

theorem qPair_nonneg {A B : QMat m} (hA : QPos A) (hB : QPos B) : 0 ≤ qPair A B := by
  obtain ⟨U, d, hU, hU', hd0, hd⟩ := hB.exists_diagonalization
  rw [hd, conj_diagonal_eq_sum, qPair_sum_smul]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hd0 i) ?_
  rw [qPair_qOuter]
  exact hA.2 _

end ReverseSquareKnapp
