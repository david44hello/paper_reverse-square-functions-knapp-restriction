-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Slots
public import ReverseSquareKnapp.Energy.MooreMore

/-! # The cofactor along a rank-one direction, and symmetric trilinear sums -/

@[expose] public section

namespace ReverseSquareKnapp

open Set Filter Topology Matrix
open scoped ContDiff Quaternion

variable {m : ℕ}

lemma conj_add_qOuter_cofactor {k : ℕ} {U : QMat k} (hU' : star U * U = 1) (M : QMat k)
    (v : Fin k → ℍ[ℝ]) :
    star U * (M + qOuter (U *ᵥ v)) * U = star U * M * U + qOuter v := by
  have h : star U * (U * qOuter v * star U) * U = (star U * U) * qOuter v * (star U * U) := by
    noncomm_ring
  rw [qOuter_mulVec_eq, mul_add, add_mul, h, hU', one_mul, mul_one]

/-- In a frame that begins with `g`, the matrices `(g + w)(g + w)*` and `w w*` have the same block. -/
lemma qForm_mooreCof_add_frame {M : QMat m} (hM : M.IsHermitian) (g w : Fin m → ℍ[ℝ]) :
    qForm (mooreCof (M + qOuter (g + w))) g = qForm (mooreCof (M + qOuter w)) g := by
  cases m with
  | zero => simp [qForm]
  | succ k =>
    obtain ⟨U, p, hU, hU', rfl⟩ := exists_unitary_col g
    obtain ⟨w', rfl⟩ : ∃ w', w = U *ᵥ w' :=
      ⟨star U *ᵥ w, by rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]⟩
    rw [← Matrix.mulVec_add, qForm_mooreCof_aux (hM.add (isHermitian_qOuter _)) hU hU',
      qForm_mooreCof_aux (hM.add (isHermitian_qOuter _)) hU hU', conj_add_qOuter_cofactor hU',
      conj_add_qOuter_cofactor hU']
    have h : ∀ i : Fin k, (Pi.single 0 p + w' : Fin (k + 1) → ℍ[ℝ]) i.succ = w' i.succ := by
      intro i
      simp
    have h2 : mooreDet k (fun i j => (star U * M * U + qOuter ((Pi.single 0 p : Fin (k + 1) → ℍ[ℝ]) + w')) i.succ j.succ) =
        mooreDet k (fun i j => (star U * M * U + qOuter w') i.succ j.succ) := by
      congr 1
      funext i j
      simp only [Matrix.add_apply, qOuter, Matrix.vecMulVec_apply, Pi.star_apply, h]
    rw [h2]

lemma qForm_mooreCof_add_smul {M : QMat m} (hM : M.IsHermitian) (t : ℝ) (g v : Fin m → ℍ[ℝ]) :
    qForm (mooreCof (M + t • qOuter g)) v = qForm (mooreCof M) v +
      t * (qForm (mooreCof (M + qOuter v)) g - qForm (mooreCof M) g) := by
  have h1 := mooreDet_add_smul_qOuter (hM.add (isHermitian_smul t (isHermitian_qOuter g))) v 1
  have h2 := mooreDet_add_smul_qOuter hM g t
  have h3 := mooreDet_add_smul_qOuter (hM.add (isHermitian_qOuter v)) g t
  have h4 := mooreDet_add_smul_qOuter hM v 1
  rw [one_smul] at h1 h4
  rw [add_right_comm] at h1
  linarith

lemma re_dotProduct_symm_cofactor {A : QMat m} (hA : A.IsHermitian) (v w : Fin m → ℍ[ℝ]) :
    (star v ⬝ᵥ A *ᵥ w).re = (star w ⬝ᵥ A *ᵥ v).re := by
  rw [star_dotProduct_eq_star, Quaternion.re_star, star_mulVec_dotProduct,
    isHermitian_iff_star.1 hA]

lemma qForm_add_vec_cofactor {A : QMat m} (hA : A.IsHermitian) (g w : Fin m → ℍ[ℝ]) :
    qForm A (g + w) = qForm A g + qForm A w + 2 * (star w ⬝ᵥ A *ᵥ g).re := by
  have h := re_dotProduct_symm_cofactor hA g w
  simp only [qForm, star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, Quaternion.re_add]
  linarith

/-- The image of `g` under the cofactor does not change along `g g*`. -/
lemma mooreCof_add_smul_mulVec {M : QMat m} (hM : M.IsHermitian) (t : ℝ) (g : Fin m → ℍ[ℝ]) :
    mooreCof (M + t • qOuter g) *ᵥ g = mooreCof M *ᵥ g := by
  have hM' := hM.add (isHermitian_smul t (isHermitian_qOuter g))
  have hg0 : qForm (mooreCof (M + qOuter g)) g = qForm (mooreCof M) g := by
    have h := qForm_mooreCof_add_frame hM g 0
    have h0 : qOuter (0 : Fin m → ℍ[ℝ]) = 0 := by
      ext1 i j
      simp [qOuter, Matrix.vecMulVec_apply]
    rwa [add_zero, h0, add_zero] at h
  have key : ∀ w : Fin m → ℍ[ℝ], (star w ⬝ᵥ mooreCof (M + t • qOuter g) *ᵥ g).re =
      (star w ⬝ᵥ mooreCof M *ᵥ g).re := by
    intro w
    have h1 := qForm_add_vec_cofactor (mooreCof_isHermitian _ hM') g w
    have h2 := qForm_add_vec_cofactor (mooreCof_isHermitian _ hM) g w
    rw [qForm_mooreCof_add_smul hM, qForm_mooreCof_add_smul hM, qForm_mooreCof_add_smul hM,
      qForm_mooreCof_add_frame hM, hg0] at h1
    linarith
  ext1 i
  refine eq_of_forall_re_mul fun q => ?_
  have h := key (Pi.single i (star q))
  rw [Pi.star_single, star_star, single_dotProduct, single_dotProduct] at h
  rwa [re_mul_comm, re_mul_comm _ q]

lemma star_col_mooreCof {M : QMat m} (hM : M.IsHermitian) (g : Fin m → ℍ[ℝ]) (ν : Fin m) :
    ∑ μ, star (g μ) * mooreCof M μ ν = star ((mooreCof M *ᵥ g) ν) := by
  rw [Matrix.mulVec, dotProduct, star_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [star_mul, (mooreCof_isHermitian M hM).apply]

/-! ### Symmetric trilinear sums -/

section Trilinear

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup F] [Module ℝ F]

omit [DecidableEq ι] in
lemma polarize_cubic {L : ι → ι → ι → F}
    (hL : ∀ ξ : ι → ℝ, ∑ i, ∑ j, ∑ k, (ξ i * ξ j * ξ k) • L i j k = 0) (a b c : ι → ℝ) :
    ∑ i, ∑ j, ∑ k, (a i * b j * c k + a i * c j * b k + b i * a j * c k + b i * c j * a k +
      c i * a j * b k + c i * b j * a k) • L i j k = 0 := by
  have h : ∑ i, ∑ j, ∑ k, (a i * b j * c k + a i * c j * b k + b i * a j * c k + b i * c j * a k +
      c i * a j * b k + c i * b j * a k) • L i j k =
      (∑ i, ∑ j, ∑ k, ((a + b + c) i * (a + b + c) j * (a + b + c) k) • L i j k) -
      (∑ i, ∑ j, ∑ k, ((a + b) i * (a + b) j * (a + b) k) • L i j k) -
      (∑ i, ∑ j, ∑ k, ((a + c) i * (a + c) j * (a + c) k) • L i j k) -
      (∑ i, ∑ j, ∑ k, ((b + c) i * (b + c) j * (b + c) k) • L i j k) +
      (∑ i, ∑ j, ∑ k, (a i * a j * a k) • L i j k) +
      (∑ i, ∑ j, ∑ k, (b i * b j * b k) • L i j k) +
      (∑ i, ∑ j, ∑ k, (c i * c j * c k) • L i j k) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← sub_smul, ← add_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp only [Pi.add_apply]
    ring
  rw [h, hL, hL, hL, hL, hL, hL, hL]
  simp

lemma sum_single_cubic (L : ι → ι → ι → F) (a b c : ι) :
    ∑ i, ∑ j, ∑ k, ((Pi.single a 1 : ι → ℝ) i * (Pi.single b 1 : ι → ℝ) j *
      (Pi.single c 1 : ι → ℝ) k) • L i j k = L a b c := by
  rw [Finset.sum_eq_single a (fun i _ hi => by simp [hi]) (by simp),
    Finset.sum_eq_single b (fun j _ hj => by simp [hj]) (by simp),
    Finset.sum_eq_single c (fun k _ hk => by simp [hk]) (by simp)]
  simp

omit [DecidableEq ι] in
lemma sum_swap_left_cubic {T : ι → ι → ι → ℝ} (h1 : ∀ i j k, T i j k = T j i k)
    (L : ι → ι → ι → F) :
    ∑ i, ∑ j, ∑ k, T i j k • L j i k = ∑ i, ∑ j, ∑ k, T i j k • L i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by rw [h1]

omit [DecidableEq ι] in
lemma sum_swap_right_cubic {T : ι → ι → ι → ℝ} (h2 : ∀ i j k, T i j k = T i k j)
    (L : ι → ι → ι → F) :
    ∑ i, ∑ j, ∑ k, T i j k • L i k j = ∑ i, ∑ j, ∑ k, T i j k • L i j k := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [h2]

/-- A cubic form that vanishes is orthogonal to all symmetric tensors. -/
lemma sum_symmetric_cubic_eq_zero {T : ι → ι → ι → ℝ} {L : ι → ι → ι → F}
    (h1 : ∀ i j k, T i j k = T j i k) (h2 : ∀ i j k, T i j k = T i k j)
    (hL : ∀ ξ : ι → ℝ, ∑ i, ∑ j, ∑ k, (ξ i * ξ j * ξ k) • L i j k = 0) :
    ∑ i, ∑ j, ∑ k, T i j k • L i j k = 0 := by
  have hS : ∀ a b c, L a b c + L a c b + L b a c + L b c a + L c a b + L c b a = 0 := by
    intro a b c
    have h := polarize_cubic hL (Pi.single a 1) (Pi.single b 1) (Pi.single c 1)
    simp only [add_smul, Finset.sum_add_distrib] at h
    rwa [sum_single_cubic, sum_single_cubic, sum_single_cubic, sum_single_cubic, sum_single_cubic,
      sum_single_cubic] at h
  set X := ∑ i, ∑ j, ∑ k, T i j k • L i j k with hX
  have e1 : ∑ i, ∑ j, ∑ k, T i j k • L i k j = X := sum_swap_right_cubic h2 L
  have e2 : ∑ i, ∑ j, ∑ k, T i j k • L j i k = X := sum_swap_left_cubic h1 L
  have e3 : ∑ i, ∑ j, ∑ k, T i j k • L j k i = X :=
    (sum_swap_left_cubic h1 fun i j k => L i k j).trans e1
  have e4 : ∑ i, ∑ j, ∑ k, T i j k • L k i j = X :=
    (sum_swap_right_cubic h2 fun i j k => L j i k).trans e2
  have e5 : ∑ i, ∑ j, ∑ k, T i j k • L k j i = X :=
    (sum_swap_right_cubic h2 fun i j k => L j k i).trans e3
  have h6 : (6 : ℝ) • X = 0 := by
    have h7 : X + X + X + X + X + X = 0 := by
      nth_rewrite 6 [← e5]
      nth_rewrite 5 [← e4]
      nth_rewrite 4 [← e3]
      nth_rewrite 3 [← e2]
      nth_rewrite 2 [← e1]
      rw [hX]
      simp only [← Finset.sum_add_distrib, ← smul_add]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun k _ => ?_
      rw [hS, smul_zero]
    rw [← h7]
    module
  exact (smul_eq_zero.1 h6).resolve_left (by norm_num)

end Trilinear

end ReverseSquareKnapp
