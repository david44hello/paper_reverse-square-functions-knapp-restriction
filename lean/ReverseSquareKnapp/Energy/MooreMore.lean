-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Moore

/-! # Further facts on the Moore determinant: strict monotonicity and rank-one backgrounds -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {m : ℕ}

theorem QPosDef.pos {A : QMat m} (hA : QPosDef A) : QPos A := by
  refine ⟨hA.1, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, qForm]
  · exact (hA.2 x hx).le

theorem QPosDef.add_pos {A B : QMat m} (hA : QPosDef A) (hB : QPos B) : QPosDef (A + B) := by
  refine ⟨hA.1.add hB.1, fun x hx => ?_⟩
  rw [qForm_add]
  exact add_pos_of_pos_of_nonneg (hA.2 x hx) (hB.2 x)

/-- `J* J` is positive semidefinite. -/
theorem qPos_conjTranspose_mul_self {k : ℕ} (J : Matrix (Fin k) (Fin m) ℍ[ℝ]) :
    QPos (Jᴴ * J) := by
  refine ⟨Matrix.isHermitian_conjTranspose_mul_self J, fun x => ?_⟩
  have h : star x ⬝ᵥ (Jᴴ * J) *ᵥ x = star (J *ᵥ x) ⬝ᵥ (J *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
  rw [qForm, h, star_dotProduct_self_eq]
  exact qNormSq_nonneg _

lemma qPos_sum {ι : Type*} (s : Finset ι) {A : ι → QMat m} (hA : ∀ i ∈ s, QPos (A i)) :
    QPos (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun x => by simp [qForm]⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hA i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hA j (Finset.mem_insert_of_mem hj))

lemma qForm_one (x : Fin m → ℍ[ℝ]) : qForm (1 : QMat m) x = qNormSq x := by
  rw [qForm, Matrix.one_mulVec, star_dotProduct_self_eq, Quaternion.re_coe]

lemma qNormSq_eq_sum_norm (x : Fin m → ℍ[ℝ]) : qNormSq x = ∑ i, ‖x i‖ ^ 2 := by
  simp only [qNormSq, Quaternion.normSq_eq_norm_mul_self, sq]

lemma qNormSq_unitary {U : QMat m} (hU' : star U * U = 1) (x : Fin m → ℍ[ℝ]) :
    qNormSq (U *ᵥ x) = qNormSq x := by
  have h : star (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = star x ⬝ᵥ x := by
    rw [star_mulVec_dotProduct, Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]
  rw [star_dotProduct_self_eq, star_dotProduct_self_eq] at h
  exact Quaternion.coe_injective h

lemma qNormSq_single (p : ℍ[ℝ]) :
    qNormSq (Pi.single 0 p : Fin (m + 1) → ℍ[ℝ]) = Quaternion.normSq p := by
  rw [qNormSq, Fin.sum_univ_succ]
  simp

lemma QPosDef.block_conj {A U : QMat (m + 1)} (hA : QPosDef A) (hU' : star U * U = 1) :
    QPosDef (fun i j => (star U * A * U) i.succ j.succ : QMat m) := by
  refine ⟨isHermitian_block (isHermitian_conj' hA.1 U), fun x hx => ?_⟩
  rw [qForm_block, qForm_conj]
  refine hA.2 _ (mulVec_ne_zero_of_left_inv hU' fun h => hx ?_)
  ext1 i
  simpa using congrFun h i.succ

lemma mooreDet_lt_add_smul_qOuter {A U : QMat (m + 1)} (hA : QPosDef A) (hU : U * star U = 1)
    (hU' : star U * U = 1) {t : ℝ} (ht : 0 < t) :
    mooreDet (m + 1) A < mooreDet (m + 1) (A + t • qOuter (U *ᵥ Pi.single 0 1)) := by
  rw [mooreDet_add_smul_qOuter hA.1, qForm_mooreCof_aux hA.1 hU hU']
  have h := (hA.block_conj hU').mooreDet_pos
  have h1 : (0 : ℝ) < Quaternion.normSq (1 : ℍ[ℝ]) := by simp
  linarith [mul_pos ht (mul_pos h1 h)]

theorem mooreDet_lt_add (hm : 0 < m) {A R : QMat m} (hA : QPosDef A) (hR : QPosDef R) :
    mooreDet m A < mooreDet m (A + R) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨U, d, hU, hU', hd0, hd⟩ := hR.pos.exists_diagonalization
  have h0 : 0 < d 0 := by
    rw [← qForm_conj_diagonal_col hU' d 0, ← hd]
    refine hR.2 _ (mulVec_ne_zero_of_left_inv hU' fun h => ?_)
    simpa using congrFun h 0
  refine (mooreDet_lt_add_smul_qOuter hA hU hU' h0).trans_le ?_
  have hq : ∀ i, QPos (d i • qOuter (U *ᵥ Pi.single i 1)) := fun i => (qPos_qOuter _).smul (hd0 i)
  refine mooreDet_mono (hA.pos.add (hq 0)) ?_
  have h2 : A + R - (A + d 0 • qOuter (U *ᵥ Pi.single 0 1)) =
      ∑ i : Fin k, d i.succ • qOuter (U *ᵥ Pi.single i.succ 1) := by
    rw [hd, conj_diagonal_eq_sum, Fin.sum_univ_succ]
    abel
  rw [h2]
  exact qPos_sum _ fun i _ => hq i.succ

lemma mooreDet_one : mooreDet m (1 : QMat m) = 1 := by
  have h := mooreDet_diagonal (fun _ : Fin m => (1 : ℝ))
  simpa using h

theorem mooreDet_smul_one (c : ℝ) : mooreDet m (c • (1 : QMat m)) = c ^ m := by
  rw [mooreDet_smul _ _ Matrix.isHermitian_one, mooreDet_one, mul_one]

/-- The cofactor is homogeneous of degree `m - 1`. -/
lemma qForm_mooreCof_smul {D : QMat (m + 1)} (hD : D.IsHermitian) (θ : ℝ)
    (v : Fin (m + 1) → ℍ[ℝ]) :
    qForm (mooreCof (θ • D)) v = θ ^ m * qForm (mooreCof D) v := by
  obtain ⟨U, p, hU, hU', rfl⟩ := exists_unitary_col v
  rw [qForm_mooreCof_aux (isHermitian_smul θ hD) hU hU', qForm_mooreCof_aux hD hU hU']
  have h : mooreDet m (fun i j => (star U * (θ • D) * U) i.succ j.succ) =
      θ ^ m * mooreDet m (fun i j => (star U * D * U) i.succ j.succ) := by
    rw [← mooreDet_smul _ _ (isHermitian_block (isHermitian_conj' hD U)), mul_smul_comm,
      smul_mul_assoc]
    rfl
  rw [h]
  ring

lemma qForm_mooreCof_one (v : Fin (m + 1) → ℍ[ℝ]) :
    qForm (mooreCof (1 : QMat (m + 1))) v = ∑ i, ‖v i‖ ^ 2 := by
  rw [← qNormSq_eq_sum_norm]
  obtain ⟨U, p, hU, hU', rfl⟩ := exists_unitary_col v
  rw [qForm_mooreCof_aux Matrix.isHermitian_one hU hU', qNormSq_unitary hU', qNormSq_single]
  have h : mooreDet m (fun i j => (star U * 1 * U) i.succ j.succ) = 1 := by
    refine Eq.trans ?_ (mooreDet_one (m := m))
    rw [mul_one, hU']
    congr 1
    funext i j
    simp [Matrix.one_apply]
  rw [h, mul_one]

/-- The determinant along the segment from a rank-one background. -/
theorem mooreDet_segment (v : Fin (m + 1) → ℍ[ℝ]) {D : QMat (m + 1)} (hD : D.IsHermitian) (θ : ℝ) :
    mooreDet (m + 1) (θ • D + (1 - θ) • qOuter v) =
      θ ^ (m + 1) * mooreDet (m + 1) D + (1 - θ) * θ ^ m * qForm (mooreCof D) v := by
  rw [mooreDet_add_smul_qOuter (isHermitian_smul θ hD), mooreDet_smul _ _ hD,
    qForm_mooreCof_smul hD]
  ring

/-- The determinant of a rank-one background plus a multiple of the identity. -/
theorem mooreDet_qOuter_add_smul_one (v : Fin (m + 1) → ℍ[ℝ]) (c : ℝ) :
    mooreDet (m + 1) (qOuter v + c • (1 : QMat (m + 1))) =
      c ^ (m + 1) + c ^ m * ∑ i, ‖v i‖ ^ 2 := by
  have h := mooreDet_add_smul_qOuter (isHermitian_smul c (Matrix.isHermitian_one (n := Fin (m + 1))
    (α := ℍ[ℝ]))) v 1
  rw [one_smul, one_mul, mooreDet_smul_one, qForm_mooreCof_smul Matrix.isHermitian_one,
    qForm_mooreCof_one] at h
  rw [add_comm (qOuter v), h]

theorem mooreDet_qOuter (hm : 2 ≤ m) (v : Fin m → ℍ[ℝ]) : mooreDet m (qOuter v) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h := mooreDet_qOuter_add_smul_one v 0
  have hk : k ≠ 0 := by omega
  simpa [hk] using h

/-- The lower bound with a rank-one background. -/
theorem le_mooreDet_qOuter_add (v : Fin (m + 1) → ℍ[ℝ]) {M : QMat (m + 1)} {c : ℝ} (hc : 0 ≤ c)
    (hM : QPos (M - c • (1 : QMat (m + 1)))) :
    c ^ m * ∑ i, ‖v i‖ ^ 2 ≤ mooreDet (m + 1) (qOuter v + M) := by
  have hone : QPos (1 : QMat (m + 1)) :=
    ⟨Matrix.isHermitian_one, fun x => by rw [qForm_one]; exact qNormSq_nonneg x⟩
  have h := mooreDet_mono (A := qOuter v + c • (1 : QMat (m + 1))) (B := qOuter v + M)
    ((qPos_qOuter v).add (hone.smul hc)) (by rwa [add_sub_add_left_eq_sub])
  rw [mooreDet_qOuter_add_smul_one] at h
  linarith [pow_nonneg hc (m + 1)]

/-- The derivative of the determinant along a line, at any point of the line. -/
theorem hasDerivAt_mooreDet_add_smul {A B : QMat m} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ => mooreDet m (A + s • B)) (qPair (mooreCof (A + t • B)) B) t := by
  rw [qPair_mooreCof (hA.add (isHermitian_smul t hB)) hB]
  have h := hasDerivAt_mooreDet_line (A + t • B) B
  have h' : HasDerivAt (fun s : ℝ => mooreDet m (A + t • B + s • B)) (mooreDeriv (A + t • B) B)
      (t - t) := (sub_self t).symm ▸ h
  refine (h'.comp_sub_const t t).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  change mooreDet m (A + s • B) = mooreDet m (A + t • B + (s - t) • B)
  rw [add_assoc, ← add_smul, add_sub_cancel]

theorem qForm_smul_one_le {M : QMat m} {c : ℝ} (hM : QPos (M - c • (1 : QMat m)))
    (x : Fin m → ℍ[ℝ]) : c * ∑ i, ‖x i‖ ^ 2 ≤ qForm M x := by
  have h1 : qForm M x = qForm (M - c • (1 : QMat m)) x + c * qNormSq x := by
    rw [← qForm_one, ← qForm_smul, ← qForm_add, sub_add_cancel]
  rw [h1, qNormSq_eq_sum_norm]
  linarith [hM.2 x]

end ReverseSquareKnapp
