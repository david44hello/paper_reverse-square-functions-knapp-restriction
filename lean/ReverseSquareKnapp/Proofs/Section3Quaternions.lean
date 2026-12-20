-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Defs.Core
public import ReverseSquareKnapp.Defs.PaperInterfaces
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

namespace ReverseSquareKnapp.Proofs

open scoped BigOperators

/-! ### Section 3: Quaternionic Conjugated-Mode Lift & Sign Check -/

private lemma q_re_add (p q : Quaternion ℝ) : (p + q).re = p.re + q.re := rfl

private lemma q_re_sum {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, q_re_add, ih]

private lemma q_star_mk (r i j k : ℝ) :
    star (⟨r, i, j, k⟩ : Quaternion ℝ) = ⟨r, -i, -j, -k⟩ := by
  ext <;> simp

private lemma q_star_smul (r : ℝ) (q : Quaternion ℝ) :
    star (r • q) = r • star q := by
  rcases q with ⟨a, b, c, d⟩
  ext <;> simp

private lemma iotaE_add (e : Quaternion ℝ) (z₁ z₂ : ℂ) :
    iotaE e (z₁ + z₂) = iotaE e z₁ + iotaE e z₂ := by
  ext <;> simp [iotaE, qI] <;> ring

private lemma iotaE_zero (e : Quaternion ℝ) :
    iotaE e 0 = 0 := by
  ext <;> simp [iotaE, qI]

lemma iotaE_sum_conj {ι : Type} (s : Finset ι) (e : Quaternion ℝ) (B : ι → ℂ) :
    ∑ i ∈ s, iotaE e (starRingEnd ℂ (B i)) = iotaE e (starRingEnd ℂ (∑ i ∈ s, B i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iotaE_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, iotaE_add, ih]

private lemma quaternion_mul_star_re (q : Quaternion ℝ) :
    (q * star q).re = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rcases q with ⟨r, i, j, k⟩
  rw [q_star_mk]
  simp only [QuaternionAlgebra.re_mul]
  ring

private lemma quaternion_mul_star_re_nonneg (q : Quaternion ℝ) :
    0 ≤ (q * star q).re := by
  rw [quaternion_mul_star_re]
  positivity

lemma iotaE_conj_norm_sq (a b : ℝ) (z : ℂ) (hab : a ^ 2 + b ^ 2 = 1) :
    (iotaE (ckEmbed a b) (starRingEnd ℂ z) *
      star (iotaE (ckEmbed a b) (starRingEnd ℂ z))).re = z.re ^ 2 + z.im ^ 2 := by
  rw [quaternion_mul_star_re]
  simp only [iotaE, ckEmbed, qI, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
    QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
    QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
    Complex.conj_re, Complex.conj_im]
  nlinarith

lemma summed_time_row_isometry {ι : Type} (s : Finset ι) (a b : ℝ) (B : ι → ℂ)
    (hab : a ^ 2 + b ^ 2 = 1) :
    let χT := ∑ i ∈ s, iotaE (ckEmbed a b) (starRingEnd ℂ (B i))
    χT = iotaE (ckEmbed a b) (starRingEnd ℂ (∑ i ∈ s, B i)) ∧
    (χT * star χT).re = (∑ i ∈ s, B i).re ^ 2 + (∑ i ∈ s, B i).im ^ 2 := by
  dsimp only
  have h1 := iotaE_sum_conj s (ckEmbed a b) B
  refine ⟨h1, ?_⟩
  rw [h1]
  exact iotaE_conj_norm_sq a b (∑ i ∈ s, B i) hab

lemma graphDiffPairing_tangentVec {d : ℕ} (W u_v : Fin d → ℂ) (LW : ℂ) (gradLW : Fin d → ℂ) :
    graphDiffPairing W LW gradLW (tangentVec W u_v LW gradLW) = 0 := by
  simp only [graphDiffPairing, tangentVec, mul_one, Finset.mul_sum]
  have hsum :
      ∑ i : Fin d, ((1 : ℂ) / 2) * (gradLW i * (u_v i - W i)) =
      ∑ i : Fin d, gradLW i * ((W i + u_v i) / 2 - W i) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  ring

lemma realTensorEntry_outerCurrent_psd {m : ℕ} (χ : Fin m → Quaternion ℝ)
    (ξ : Fin m → Fin 3 → ℝ) :
    0 ≤ ∑ μ : Fin m, ∑ α : Fin 3, ∑ ν : Fin m, ∑ β : Fin 3,
      ξ μ α * realTensorEntry (outerCurrent χ) μ α ν β * ξ ν β := by
  let v : Fin m × Fin 3 → Quaternion ℝ :=
    fun p => (ξ p.1 p.2 : ℝ) • (star (slotBasis p.2) * χ p.1)
  let Q : Quaternion ℝ := ∑ p : Fin m × Fin 3, v p
  have hQ : 0 ≤ (Q * star Q).re := quaternion_mul_star_re_nonneg Q
  have hexpand :
      (Q * star Q).re =
        ∑ μ : Fin m, ∑ α : Fin 3, ∑ ν : Fin m, ∑ β : Fin 3,
          ξ μ α * realTensorEntry (outerCurrent χ) μ α ν β * ξ ν β := by
    have hmul : Q * star Q = ∑ p : Fin m × Fin 3, ∑ q : Fin m × Fin 3, v p * star (v q) := by
      dsimp only [Q]
      rw [star_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.mul_sum]
    rw [hmul, q_re_sum]
    simp_rw [q_re_sum]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro μ _
    apply Finset.sum_congr rfl; intro α _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro ν _
    apply Finset.sum_congr rfl; intro β _
    dsimp only [v, realTensorEntry, outerCurrent]
    rw [q_star_smul, star_mul, star_star, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul, QuaternionAlgebra.re_smul, smul_eq_mul]
    simp only [mul_assoc]
    ring
  linarith

lemma frozenFrame_tangentVec {d : ℕ} (δ : ℝ) (u₀ v₀ : Fin d → ℝ) (L₀ : ℝ)
    (J Jinv : Matrix (Fin d) (Fin d) ℝ)
    (Wtilde utilde : Fin d → ℂ) (Ltilde : ℂ) (gradLtilde : Fin d → ℂ)
    (hJinv : ∀ i k : Fin d, ∑ j : Fin d, J i j * Jinv j k = if i = k then 1 else 0)
    (hJsym : ∀ i j : Fin d, J i j = J j i) :
    let W : Fin d → ℂ := fun i => (u₀ i : ℂ) + (δ : ℂ) * ∑ j : Fin d, (J i j : ℂ) * Wtilde j
    let uv : Fin d → ℂ := fun i => (u₀ i : ℂ) + (δ : ℂ) * ∑ j : Fin d, (J i j : ℂ) * utilde j
    let LW : ℂ := (L₀ : ℂ) - (δ : ℂ) * ∑ i : Fin d, (v₀ i : ℂ) * ∑ j : Fin d, (J i j : ℂ) * Wtilde j
      + ((δ ^ 2 : ℝ) : ℂ) * Ltilde
    let gradLW : Fin d → ℂ := fun i =>
      -(v₀ i : ℂ) + (δ : ℂ) * ∑ j : Fin d, (Jinv j i : ℂ) * gradLtilde j
    frozenFrameMap δ u₀ v₀ L₀ J (tangentVec Wtilde utilde Ltilde gradLtilde) =
      tangentVec W uv LW gradLW := by
  dsimp only [frozenFrameMap, tangentVec]
  apply Prod.ext
  · rfl
  apply Prod.ext
  · funext i
    simp only [mul_one]
    have hsum :
        ∑ j : Fin d, (J i j : ℂ) * ((Wtilde j + utilde j) / 2) =
          (∑ j : Fin d, (J i j : ℂ) * Wtilde j + ∑ j : Fin d, (J i j : ℂ) * utilde j) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hsum]
    ring
  · simp only [mul_one]
    have hdiff : ∀ i : Fin d,
        ((u₀ i : ℂ) + (δ : ℂ) * ∑ j : Fin d, (J i j : ℂ) * utilde j) -
        ((u₀ i : ℂ) + (δ : ℂ) * ∑ j : Fin d, (J i j : ℂ) * Wtilde j) =
        (δ : ℂ) * ∑ k : Fin d, (J i k : ℂ) * (utilde k - Wtilde k) := by
      intro i
      have hsub : ∑ k : Fin d, (J i k : ℂ) * (utilde k - Wtilde k) =
          ∑ k : Fin d, (J i k : ℂ) * utilde k - ∑ k : Fin d, (J i k : ℂ) * Wtilde k := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hsub]; ring
    simp_rw [hdiff]
    have hgrad_split :
        ∑ i : Fin d, (-(v₀ i : ℂ) + (δ : ℂ) * ∑ j : Fin d, (Jinv j i : ℂ) * gradLtilde j) *
            ((δ : ℂ) * ∑ k : Fin d, (J i k : ℂ) * (utilde k - Wtilde k)) =
        -(δ : ℂ) * ∑ i : Fin d, (v₀ i : ℂ) * ∑ k : Fin d, (J i k : ℂ) * (utilde k - Wtilde k) +
        ((δ ^ 2 : ℝ) : ℂ) * ∑ j : Fin d, gradLtilde j * (utilde j - Wtilde j) := by
      have h1 :
          ∑ i : Fin d, (-(v₀ i : ℂ) + (δ : ℂ) * ∑ j : Fin d, (Jinv j i : ℂ) * gradLtilde j) *
              ((δ : ℂ) * ∑ k : Fin d, (J i k : ℂ) * (utilde k - Wtilde k)) =
          ∑ i : Fin d, (-(δ : ℂ) * ((v₀ i : ℂ) * ∑ k : Fin d, (J i k : ℂ) * (utilde k - Wtilde k))) +
          ∑ i : Fin d, ((δ : ℂ) * (δ : ℂ)) *
            ((∑ j : Fin d, (Jinv j i : ℂ) * gradLtilde j) *
              (∑ k : Fin d, (J i k : ℂ) * (utilde k - Wtilde k))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [h1, ← Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      have hδ2 : (δ : ℂ) * (δ : ℂ) = ((δ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hδ2]
      congr 1
      have hquad :
          ∑ i : Fin d, (∑ j : Fin d, (Jinv j i : ℂ) * gradLtilde j) *
              (∑ k : Fin d, (J i k : ℂ) * (utilde k - Wtilde k)) =
          ∑ k : Fin d, ∑ j : Fin d,
            (∑ i : Fin d, ((J k i * Jinv j i : ℝ) : ℂ)) *
              (gradLtilde j * (utilde k - Wtilde k)) := by
        trans ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            ((J k i * Jinv j i : ℝ) : ℂ) * (gradLtilde j * (utilde k - Wtilde k))
        · apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _
          rw [hJsym i k]
          push_cast; ring
        · rw [Finset.sum_comm]
          trans ∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin d,
              ((J k i * Jinv j i : ℝ) : ℂ) * (gradLtilde j * (utilde k - Wtilde k))
          · apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro k _
            apply Finset.sum_congr rfl; intro j _
            rw [← Finset.sum_mul]
      have hJinv_sym : ∀ j i : Fin d, Jinv j i = Jinv i j := by
        intro j i
        have hleft : ∀ a b : Fin d, ∑ c : Fin d, Jinv c a * J c b = if a = b then 1 else 0 := by
          intro a b
          have h := hJinv b a
          have hrew : ∑ c : Fin d, Jinv c a * J c b = ∑ c : Fin d, J b c * Jinv c a := by
            apply Finset.sum_congr rfl; intro c _; rw [hJsym c b, mul_comm]
          rw [hrew, h]
          by_cases hab : a = b
          · subst hab; simp
          · simp [hab, Ne.symm hab]
        have hstep1 : Jinv j i = ∑ c : Fin d, (if j = c then 1 else 0) * Jinv c i := by simp
        have hstep2 : ∑ c : Fin d, (if j = c then 1 else 0) * Jinv c i =
            ∑ c : Fin d, (∑ a : Fin d, Jinv a j * J a c) * Jinv c i := by
          apply Finset.sum_congr rfl; intro c _; rw [hleft j c]
        have hstep3 : ∑ c : Fin d, (∑ a : Fin d, Jinv a j * J a c) * Jinv c i =
            ∑ a : Fin d, Jinv a j * (∑ c : Fin d, J a c * Jinv c i) := by
          trans ∑ c : Fin d, ∑ a : Fin d, Jinv a j * (J a c * Jinv c i)
          · apply Finset.sum_congr rfl; intro c _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro a _; ring
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro a _
            rw [← Finset.mul_sum]
        have hstep4 : ∑ a : Fin d, Jinv a j * (∑ c : Fin d, J a c * Jinv c i) = Jinv i j := by
          simp_rw [hJinv]
          simp
        linarith
      rw [hquad]
      have hdelta : ∀ k j : Fin d,
          (∑ i : Fin d, ((J k i * Jinv j i : ℝ) : ℂ)) = if k = j then 1 else 0 := by
        intro k j
        have hr : ∑ i : Fin d, J k i * Jinv j i = if k = j then 1 else 0 := by
          have : ∑ i : Fin d, J k i * Jinv j i = ∑ i : Fin d, J k i * Jinv i j := by
            apply Finset.sum_congr rfl; intro i _; rw [hJinv_sym j i]
          rw [this, hJinv k j]
        have hc : (∑ i : Fin d, ((J k i * Jinv j i : ℝ) : ℂ)) =
            ((∑ i : Fin d, J k i * Jinv j i : ℝ) : ℂ) := by push_cast; rfl
        rw [hc, hr]
        split_ifs <;> simp
      simp_rw [hdelta]
      simp
    rw [hgrad_split]
    have hv0_comb :
        -(δ : ℂ) * ∑ i : Fin d, (v₀ i : ℂ) * ∑ j : Fin d, (J i j : ℂ) * ((Wtilde j + utilde j) / 2) =
        -(δ : ℂ) * ∑ i : Fin d, (v₀ i : ℂ) * ∑ j : Fin d, (J i j : ℂ) * Wtilde j +
          ((1 : ℂ) / 2) * (-(δ : ℂ) * ∑ i : Fin d, (v₀ i : ℂ) *
            ∑ k : Fin d, (J i k : ℂ) * (utilde k - Wtilde k)) := by
      have hpt : ∀ i : Fin d,
          (v₀ i : ℂ) * ∑ j : Fin d, (J i j : ℂ) * ((Wtilde j + utilde j) / 2) =
          (v₀ i : ℂ) * ∑ j : Fin d, (J i j : ℂ) * Wtilde j +
          ((1 : ℂ) / 2) * ((v₀ i : ℂ) * ∑ k : Fin d, (J i k : ℂ) * (utilde k - Wtilde k)) := by
        intro i
        have hinner :
            ∑ j : Fin d, (J i j : ℂ) * ((Wtilde j + utilde j) / 2) =
            ∑ j : Fin d, (J i j : ℂ) * Wtilde j +
            ((1 : ℂ) / 2) * ∑ k : Fin d, (J i k : ℂ) * (utilde k - Wtilde k) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _; ring
        rw [hinner]; ring
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    calc (L₀ : ℂ) - (δ : ℂ) * ∑ i : Fin d, (v₀ i : ℂ) *
            ∑ j : Fin d, (J i j : ℂ) * ((Wtilde j + utilde j) / 2) +
          ((δ ^ 2 : ℝ) : ℂ) * (Ltilde + 1 / 2 * ∑ i : Fin d, gradLtilde i * (utilde i - Wtilde i))
        = (L₀ : ℂ) + (-(δ : ℂ) * ∑ i : Fin d, (v₀ i : ℂ) *
            ∑ j : Fin d, (J i j : ℂ) * ((Wtilde j + utilde j) / 2)) +
          ((δ ^ 2 : ℝ) : ℂ) * (Ltilde + 1 / 2 * ∑ i : Fin d, gradLtilde i * (utilde i - Wtilde i)) := by ring
      _ = (L₀ : ℂ) + (-(δ : ℂ) * ∑ i : Fin d, (v₀ i : ℂ) * ∑ j : Fin d, (J i j : ℂ) * Wtilde j +
          ((1 : ℂ) / 2) * (-(δ : ℂ) * ∑ i : Fin d, (v₀ i : ℂ) *
            ∑ k : Fin d, (J i k : ℂ) * (utilde k - Wtilde k))) +
          ((δ ^ 2 : ℝ) : ℂ) * (Ltilde + 1 / 2 * ∑ i : Fin d, gradLtilde i * (utilde i - Wtilde i)) := by
            rw [hv0_comb]
      _ = (L₀ : ℂ) - (δ : ℂ) * ∑ i : Fin d, (v₀ i : ℂ) * ∑ j : Fin d, (J i j : ℂ) * Wtilde j +
          ((δ ^ 2 : ℝ) : ℂ) * Ltilde +
          1 / 2 * (-(δ : ℂ) * ∑ i : Fin d, (v₀ i : ℂ) *
            ∑ k : Fin d, (J i k : ℂ) * (utilde k - Wtilde k) +
            ((δ ^ 2 : ℝ) : ℂ) * ∑ j : Fin d, gradLtilde j * (utilde j - Wtilde j)) := by ring

lemma twoMode_conjugated_vanishes (κ₁ v₁ κ₂ v₂ : ℝ) (B₁ B₂ : ℂ) :
    twoModeTimeDiv (-1) κ₁ v₁ κ₂ v₂ B₁ B₂ = 0 ∧
    twoModeDoubleDiv (-1) κ₁ v₁ κ₂ v₂ B₁ B₂ = 0 := by
  constructor
  · unfold twoModeTimeDiv; ring
  · unfold twoModeDoubleDiv; ring

lemma twoMode_unconjugated_counterexample (N : ℝ) (B₁ B₂ : ℂ) (hN : N ≠ 0) :
    quadPhysContraction (1 / N) (N ^ 2) (1 / N) (N ^ 2) (2 / N) = -1 ∧
    quadPhysContraction (2 / N) (N ^ 2) (1 / N) (N ^ 2) (2 / N) = -(1 / 2) ∧
    twoModeTimeDiv 1 (N ^ 2) (1 / N) (N ^ 2) (2 / N) B₁ B₂ =
      3 * (B₂ * starRingEnd ℂ B₁).im ∧
    twoModeDoubleDiv 1 (N ^ 2) (1 / N) (N ^ 2) (2 / N) B₁ B₂ =
      -4 * (B₂ * starRingEnd ℂ B₁).re := by
  have hp1 : quadPhysContraction (1 / N) (N ^ 2) (1 / N) (N ^ 2) (2 / N) = -1 := by
    unfold quadPhysContraction quadPhaseCovector quadTangentVecAtZero
    field_simp [hN]
    ring
  have hp2 : quadPhysContraction (2 / N) (N ^ 2) (1 / N) (N ^ 2) (2 / N) = -(1 / 2) := by
    unfold quadPhysContraction quadPhaseCovector quadTangentVecAtZero
    field_simp [hN]
    ring
  refine ⟨hp1, hp2, ?_, ?_⟩
  · unfold twoModeTimeDiv
    rw [hp1, hp2]
    ring
  · unfold twoModeDoubleDiv
    rw [hp1, hp2]
    ring

theorem section3_quaternionic_lift_and_sign_check :
    (∀ {ι : Type} (s : Finset ι) (a b : ℝ) (B : ι → ℂ), a ^ 2 + b ^ 2 = 1 →
      let χT := ∑ i ∈ s, iotaE (ckEmbed a b) (starRingEnd ℂ (B i))
      χT = iotaE (ckEmbed a b) (starRingEnd ℂ (∑ i ∈ s, B i)) ∧
      (χT * star χT).re = (∑ i ∈ s, B i).re ^ 2 + (∑ i ∈ s, B i).im ^ 2) ∧
    (∀ {d : ℕ} (W u_v : Fin d → ℂ) (LW : ℂ) (gradLW : Fin d → ℂ),
      graphDiffPairing W LW gradLW (tangentVec W u_v LW gradLW) = 0) ∧
    (∀ {m : ℕ} (χ : Fin m → Quaternion ℝ) (ξ : Fin m → Fin 3 → ℝ),
      0 ≤ ∑ μ : Fin m, ∑ α : Fin 3, ∑ ν : Fin m, ∑ β : Fin 3,
        ξ μ α * realTensorEntry (outerCurrent χ) μ α ν β * ξ ν β) ∧
    (∀ {d : ℕ} (δ : ℝ) (u₀ v₀ : Fin d → ℝ) (L₀ : ℝ)
      (J Jinv : Matrix (Fin d) (Fin d) ℝ)
      (Wtilde utilde : Fin d → ℂ) (Ltilde : ℂ) (gradLtilde : Fin d → ℂ),
      (∀ i k : Fin d, ∑ j : Fin d, J i j * Jinv j k = if i = k then 1 else 0) →
      (∀ i j : Fin d, J i j = J j i) →
      let W : Fin d → ℂ := fun i => (u₀ i : ℂ) + (δ : ℂ) * ∑ j : Fin d, (J i j : ℂ) * Wtilde j
      let uv : Fin d → ℂ := fun i => (u₀ i : ℂ) + (δ : ℂ) * ∑ j : Fin d, (J i j : ℂ) * utilde j
      let LW : ℂ := (L₀ : ℂ) - (δ : ℂ) * ∑ i : Fin d, (v₀ i : ℂ) * ∑ j : Fin d, (J i j : ℂ) * Wtilde j
        + ((δ ^ 2 : ℝ) : ℂ) * Ltilde
      let gradLW : Fin d → ℂ := fun i =>
        -(v₀ i : ℂ) + (δ : ℂ) * ∑ j : Fin d, (Jinv j i : ℂ) * gradLtilde j
      frozenFrameMap δ u₀ v₀ L₀ J (tangentVec Wtilde utilde Ltilde gradLtilde) =
        tangentVec W uv LW gradLW) ∧
    (∀ (κ₁ v₁ κ₂ v₂ : ℝ) (B₁ B₂ : ℂ),
      twoModeTimeDiv (-1) κ₁ v₁ κ₂ v₂ B₁ B₂ = 0 ∧
      twoModeDoubleDiv (-1) κ₁ v₁ κ₂ v₂ B₁ B₂ = 0) ∧
    (∀ (N : ℝ) (B₁ B₂ : ℂ), N ≠ 0 →
      quadPhysContraction (1 / N) (N ^ 2) (1 / N) (N ^ 2) (2 / N) = -1 ∧
      quadPhysContraction (2 / N) (N ^ 2) (1 / N) (N ^ 2) (2 / N) = -(1 / 2) ∧
      twoModeTimeDiv 1 (N ^ 2) (1 / N) (N ^ 2) (2 / N) B₁ B₂ =
        3 * (B₂ * starRingEnd ℂ B₁).im ∧
      twoModeDoubleDiv 1 (N ^ 2) (1 / N) (N ^ 2) (2 / N) B₁ B₂ =
        -4 * (B₂ * starRingEnd ℂ B₁).re) :=
  ⟨fun s a b B hab => summed_time_row_isometry s a b B hab,
    fun W u_v LW gradLW => graphDiffPairing_tangentVec W u_v LW gradLW,
    fun χ ξ => realTensorEntry_outerCurrent_psd χ ξ,
    fun δ u₀ v₀ L₀ J Jinv Wt ut Lt gLt h1 h2 =>
      frozenFrame_tangentVec δ u₀ v₀ L₀ J Jinv Wt ut Lt gLt h1 h2,
    twoMode_conjugated_vanishes,
    twoMode_unconjugated_counterexample⟩

theorem prop_current (T : TangentCurrentSystem) :
    T.currentPSD ∧
    T.currentTangent ∧
    (∀ c : Fin 4, T.productRuleHolds c) ∧
    (∀ (c : Fin 4) (h s : ℝ) (i : Fin T.K),
      0 < h → h < 1 → h ^ (1 - T.ε) ≤ s → s ≤ 3 →
      T.symSupported (Real.log (1 / h)) (T.defectSym c h s i)) ∧
    (∀ M : ℕ, ∃ C_M : ℝ, 0 < C_M ∧
      ∀ (c : Fin 4) (h s : ℝ) (i : Fin T.K),
        0 < h → h < 1 → h ^ (1 - T.ε) ≤ s → s ≤ 3 →
        T.symNorm M (T.defectSym c h s i) ≤
          C_M * Real.sqrt (h / s) * (1 + Real.log (1 / h)) ^ C_M) ∧
    (∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧
      ∀ (c : Fin 4) (h s : ℝ) (modes : T.ModeData),
        0 < h → h < 1 → h ^ (1 - T.ε) ≤ s → s ≤ 3 →
        |T.scaledDivError c h s modes - ∑ i : Fin T.K, T.evalPair (T.defectSym c h s i) modes| ≤
          C_N * h ^ N) := by
  have hpsd : T.currentPSD := T.h_psd_from_outer (fun χ ξ => realTensorEntry_outerCurrent_psd χ ξ)
  have htan : T.currentTangent :=
    T.h_tangent_from_dPhi (fun W u_v LW gradLW => graphDiffPairing_tangentVec W u_v LW gradLW)
  refine ⟨hpsd, htan, T.h_product_rule htan, T.h_sym_supported, ?_, T.h_gaussian_tail⟩
  intro M
  obtain ⟨C_M, hCM, hdiff⟩ := T.h_taylor_diff M
  refine ⟨C_M, hCM, fun c h s i hh0 hh1 hhs hs3 => ?_⟩
  have hd := hdiff c h s i hh0 hh1 hhs hs3
  rw [T.h_oai_quad_conservation M c h s i, sub_zero] at hd
  exact hd

/-! ### Section 3.1: Angular Averaging Exponents & Schur Weight Bound -/

lemma interpolation_exponent_eq (n : ℕ) (hn : 2 ≤ n) :
    1 - 2 / criticalExp n = 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  unfold criticalExp
  field_simp [hn_pos.ne', hn1_pos.ne']
  ring

lemma radial_exponent_integrable (n : ℕ) (ρ : ℝ) (hn : 3 ≤ n) (_hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 4) :
    2 / (n : ℝ) - (1 - ρ) - 1 < -1 := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n : 2 / (n : ℝ) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

lemma japaneseBracketVec_ge_one {d : ℕ} (a : Fin d → ℝ) :
    1 ≤ japaneseBracketVec a := by
  unfold japaneseBracketVec
  have hsum : 0 ≤ ∑ i : Fin d, (a i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  calc (1 : ℝ) = Real.sqrt 1 := by simp
    _ ≤ Real.sqrt (1 + ∑ i : Fin d, (a i) ^ 2) := Real.sqrt_le_sqrt (by linarith)

lemma japaneseBracketVec_pos {d : ℕ} (a : Fin d → ℝ) :
    0 < japaneseBracketVec a :=
  lt_of_lt_of_le zero_lt_one (japaneseBracketVec_ge_one a)

lemma schur_atom_majorization (d N : ℕ) (ρ h δ : ℝ) (x : Fin d → ℝ)
    (_hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 4) (hh0 : 0 < h) (_hh1 : h < 1)
    (hδ1 : h ^ 2 ≤ δ) (hδ2 : δ ≤ 1) (hN : d + 6 ≤ N) :
    schurKernel δ N x ≤ δ ^ (-(1 - ρ)) * angularWeight (1 - ρ) h x := by
  have hδ0 : 0 < δ := lt_of_lt_of_le (sq_pos_of_pos hh0) hδ1
  set β : ℝ := 1 - ρ
  set Bδ : ℝ := japaneseBracketVec (fun i => δ * x i)
  set Bx : ℝ := japaneseBracketVec x
  set Bh : ℝ := japaneseBracketVec (fun i => h ^ 2 * x i)
  have hBδ1 : 1 ≤ Bδ := japaneseBracketVec_ge_one _
  have hBδ0 : 0 < Bδ := lt_of_lt_of_le zero_lt_one hBδ1
  have hBx0 : 0 < Bx := japaneseBracketVec_pos _
  have hBh0 : 0 < Bh := japaneseBracketVec_pos _
  have h_scale : δ * Bx ≤ Bδ := by
    have hsq : (δ * Bx) ^ 2 ≤ Bδ ^ 2 := by
      have h1 : Bx ^ 2 = 1 + ∑ i : Fin d, (x i) ^ 2 := by
        dsimp [Bx, japaneseBracketVec]
        exact Real.sq_sqrt (by positivity)
      have h2 : Bδ ^ 2 = 1 + ∑ i : Fin d, (δ * x i) ^ 2 := by
        dsimp [Bδ, japaneseBracketVec]
        exact Real.sq_sqrt (by positivity)
      rw [mul_pow, h1, h2]
      have hsum : δ ^ 2 * ∑ i : Fin d, (x i) ^ 2 = ∑ i : Fin d, (δ * x i) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      have hδsq : δ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hpos1 : 0 ≤ δ * Bx := by positivity
    nlinarith [sq_nonneg (Bδ - δ * Bx)]
  have h_h2 : Bh ≤ Bδ := by
    dsimp [Bh, Bδ, japaneseBracketVec]
    apply Real.sqrt_le_sqrt
    have hsum : ∑ i : Fin d, (h ^ 2 * x i) ^ 2 ≤ ∑ i : Fin d, (δ * x i) ^ 2 := by
      apply Finset.sum_le_sum; intro i _
      have hsq : (h ^ 2) ^ 2 ≤ δ ^ 2 := by nlinarith
      have hxsq : 0 ≤ (x i) ^ 2 := sq_nonneg _
      have : (h ^ 2 * x i) ^ 2 = (h ^ 2) ^ 2 * (x i) ^ 2 := by ring
      have : (δ * x i) ^ 2 = δ ^ 2 * (x i) ^ 2 := by ring
      nlinarith
    linarith
  have hexp_le : (-(N : ℝ)) ≤ -((d : ℝ) + β + 4) := by
    have hN' : (d : ℝ) + 6 ≤ (N : ℝ) := by exact_mod_cast hN
    dsimp [β]
    linarith
  have hpow1 : Bδ ^ (-(N : ℝ)) ≤ Bδ ^ (-((d : ℝ) + β + 4)) :=
    Real.rpow_le_rpow_of_exponent_le hBδ1 hexp_le
  have hsplit : Bδ ^ (-((d : ℝ) + β + 4)) = Bδ ^ (-((d : ℝ) + β)) * Bδ ^ (-4 : ℝ) := by
    rw [← Real.rpow_add hBδ0]
    congr 1; ring
  have hdβ_pos : 0 ≤ (d : ℝ) + β := by dsimp [β]; linarith
  have hpow_x : Bδ ^ (-((d : ℝ) + β)) ≤ (δ * Bx) ^ (-((d : ℝ) + β)) := by
    rw [Real.rpow_neg hBδ0.le, Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) h_scale hdβ_pos)
  have hpow_h : Bδ ^ (-4 : ℝ) ≤ Bh ^ (-4 : ℝ) := by
    rw [Real.rpow_neg hBδ0.le, Real.rpow_neg hBh0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hBh0 _)
      (Real.rpow_le_rpow hBh0.le h_h2 (by norm_num))
  have h_combine :
      δ ^ d * ((δ * Bx) ^ (-((d : ℝ) + β)) * Bh ^ (-4 : ℝ)) =
        δ ^ (-β) * (Bx ^ (-(d : ℝ) - β) * Bh ^ (-4 : ℝ)) := by
    rw [Real.mul_rpow hδ0.le hBx0.le, ← Real.rpow_natCast δ d]
    have hδmul : δ ^ (d : ℝ) * δ ^ (-((d : ℝ) + β)) = δ ^ (-β) := by
      rw [← Real.rpow_add hδ0]
      congr 1; ring
    have hneg : -((d : ℝ) + β) = -(d : ℝ) - β := by ring
    rw [hneg]
    calc δ ^ (d : ℝ) * (δ ^ (-(d : ℝ) - β) * Bx ^ (-(d : ℝ) - β) * Bh ^ (-4 : ℝ))
        = (δ ^ (d : ℝ) * δ ^ (-((d : ℝ) + β))) * (Bx ^ (-(d : ℝ) - β) * Bh ^ (-4 : ℝ)) := by
            rw [hneg]; ring
      _ = δ ^ (-β) * (Bx ^ (-(d : ℝ) - β) * Bh ^ (-4 : ℝ)) := by rw [hδmul]
  unfold schurKernel angularWeight
  change δ ^ d * Bδ ^ (-(N : ℝ)) ≤ δ ^ (-β) * (Bx ^ (-(d : ℝ) - β) * Bh ^ (-4 : ℝ))
  calc δ ^ d * Bδ ^ (-(N : ℝ))
      ≤ δ ^ d * Bδ ^ (-((d : ℝ) + β + 4)) :=
        mul_le_mul_of_nonneg_left hpow1 (pow_nonneg hδ0.le d)
    _ = δ ^ d * (Bδ ^ (-((d : ℝ) + β)) * Bδ ^ (-4 : ℝ)) := by rw [hsplit]
    _ ≤ δ ^ d * ((δ * Bx) ^ (-((d : ℝ) + β)) * Bh ^ (-4 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hδ0.le d)
        exact mul_le_mul hpow_x hpow_h (Real.rpow_nonneg hBδ0.le _)
          (Real.rpow_nonneg (by positivity) _)
    _ = δ ^ (-β) * (Bx ^ (-(d : ℝ) - β) * Bh ^ (-4 : ℝ)) := h_combine

lemma averaging_power_saving (h s ε ρ : ℝ)
    (hh0 : 0 < h) (_hh1 : h < 1) (_hε : 0 < ε) (hρ0 : 0 < ρ) (_hρ1 : ρ < 1 / 4)
    (hs : h ^ (1 - ε) ≤ s) :
    Real.sqrt (h / s) * (Real.sqrt (h / s)) ^ (-(1 - ρ)) ≤ h ^ (ε * ρ / 2) := by
  have hs0 : 0 < s := lt_of_lt_of_le (Real.rpow_pos_of_pos hh0 _) hs
  have hhs0 : 0 < h / s := div_pos hh0 hs0
  have hsqrt0 : 0 < Real.sqrt (h / s) := Real.sqrt_pos.mpr hhs0
  have h1 : Real.sqrt (h / s) * (Real.sqrt (h / s)) ^ (-(1 - ρ)) =
      (Real.sqrt (h / s)) ^ ρ := by
    calc Real.sqrt (h / s) * (Real.sqrt (h / s)) ^ (-(1 - ρ))
        = (Real.sqrt (h / s)) ^ (1 : ℝ) * (Real.sqrt (h / s)) ^ (-(1 - ρ)) := by
            rw [Real.rpow_one]
      _ = (Real.sqrt (h / s)) ^ ((1 : ℝ) + -(1 - ρ)) := (Real.rpow_add hsqrt0 _ _).symm
      _ = (Real.sqrt (h / s)) ^ ρ := by congr 1; ring
  rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_mul hhs0.le]
  have h_div : h / s ≤ h ^ ε := by
    rw [div_le_iff₀ hs0]
    have hmul : h ^ ε * h ^ (1 - ε) = h := by
      rw [← Real.rpow_add hh0]
      have : ε + (1 - ε) = 1 := by ring
      rw [this, Real.rpow_one]
    calc h = h ^ ε * h ^ (1 - ε) := hmul.symm
      _ ≤ h ^ ε * s := mul_le_mul_of_nonneg_left hs (Real.rpow_pos_of_pos hh0 _).le
  calc (h / s) ^ ((1 : ℝ) / 2 * ρ)
      ≤ (h ^ ε) ^ ((1 : ℝ) / 2 * ρ) :=
        Real.rpow_le_rpow hhs0.le h_div (by positivity)
    _ = h ^ (ε * ((1 : ℝ) / 2 * ρ)) := by rw [← Real.rpow_mul hh0.le]
    _ = h ^ (ε * ρ / 2) := by congr 1; ring

theorem section3_averaging_exponents_and_schur :
    (∀ n : ℕ, 2 ≤ n → 1 - 2 / criticalExp n = 1 / (n : ℝ)) ∧
    (∀ (n : ℕ) (ρ : ℝ), 3 ≤ n → 0 < ρ → ρ < 1 / 4 →
      2 / (n : ℝ) - (1 - ρ) - 1 < -1) ∧
    (∀ (d N : ℕ) (ρ h δ : ℝ) (x : Fin d → ℝ),
      0 < ρ → ρ < 1 / 4 → 0 < h → h < 1 → h ^ 2 ≤ δ → δ ≤ 1 →
      d + 6 ≤ N →
      schurKernel δ N x ≤ δ ^ (-(1 - ρ)) * angularWeight (1 - ρ) h x) ∧
    (∀ (h s ε ρ : ℝ), 0 < h → h < 1 → 0 < ε → 0 < ρ → ρ < 1 / 4 →
      h ^ (1 - ε) ≤ s →
      Real.sqrt (h / s) * (Real.sqrt (h / s)) ^ (-(1 - ρ)) ≤ h ^ (ε * ρ / 2)) :=
  ⟨interpolation_exponent_eq, radial_exponent_integrable,
    schur_atom_majorization, averaging_power_saving⟩

theorem prop_averaging_input (A : AngularAveragingSystem)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 4) :
    (∃ C : ℝ, 0 < C ∧
      ∀ h f, 0 < h → h < 1 →
        A.mhLpHalf h ρ f ≤ A.avgInputLpHalf h ρ f ∧
        A.avgInputLpHalf h ρ f ≤ A.intLpSq h ρ f ∧
        A.intLpSq h ρ f ≤ C * (if A.n = 2 then h ^ (-2 * ρ) else 1) * (A.lpNorm f) ^ 2) ∧
    (∀ h U, 0 < h → h < 1 → A.atomConvPointwise h U ≤ A.mhPointwise h ρ U) := by
  refine ⟨?_, fun h U hh0 hh1 => A.h_atom_lower h ρ U hh0 hh1 hρ0 hρ1⟩
  obtain ⟨C_m, hCm, hmult⟩ := A.h_multiplier_factor (interpolation_exponent_eq A.n A.hn)
  have hrad_pair := A.h_radial_integral_bound ρ hρ0 hρ1
  by_cases hn2 : A.n = 2
  · obtain ⟨C_r, hCr, hrad⟩ := hrad_pair.2 hn2
    refine ⟨C_m * C_r, mul_pos hCm hCr, fun h f hh0 hh1 => ?_⟩
    have hm := A.h_minkowski h ρ f hh0 hh1 hρ0 hρ1
    refine ⟨hm.2, hm.1, ?_⟩
    simp only [hn2, ↓reduceIte]
    have h1 := hmult ρ h f hρ0 hρ1 hh0 hh1
    have h2 := hrad h hh0 hh1
    calc A.intLpSq h ρ f
        ≤ C_m * A.radialWeightIntegral ρ h * A.lpNorm f ^ 2 := h1
      _ ≤ C_m * (C_r * h ^ (-2 * ρ)) * A.lpNorm f ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCm.le) (sq_nonneg _)
      _ = C_m * C_r * h ^ (-2 * ρ) * A.lpNorm f ^ 2 := by ring
  · have hn3 : 3 ≤ A.n := by have := A.hn; omega
    obtain ⟨C_r, hCr, hrad⟩ :=
      hrad_pair.1 hn3 (radial_exponent_integrable A.n ρ hn3 hρ0 hρ1)
    refine ⟨C_m * C_r, mul_pos hCm hCr, fun h f hh0 hh1 => ?_⟩
    have hm := A.h_minkowski h ρ f hh0 hh1 hρ0 hρ1
    refine ⟨hm.2, hm.1, ?_⟩
    simp only [hn2, ↓reduceIte, mul_one]
    have h1 := hmult ρ h f hρ0 hρ1 hh0 hh1
    have h2 := hrad h hh0 hh1
    calc A.intLpSq h ρ f
        ≤ C_m * A.radialWeightIntegral ρ h * A.lpNorm f ^ 2 := h1
      _ ≤ C_m * C_r * A.lpNorm f ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCm.le) (sq_nonneg _)

/-- Elementary log-vs-power bound: for `0 < h < 1`, `M : ℕ`, `θ > 0`,
`(log (1 / h)) ^ M ≤ C_log * h ^ (-θ)`. -/
lemma log_pow_le_rpow (M : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    ∃ C_log : ℝ, 0 < C_log ∧
      ∀ h : ℝ, 0 < h → h < 1 → (Real.log (1 / h)) ^ M ≤ C_log * h ^ (-θ) := by
  let α : ℝ := θ / ((M : ℝ) + 1)
  have hα : 0 < α := div_pos hθ (by positivity)
  refine ⟨(1 / α) ^ M, by positivity, fun h hh0 hh1 => ?_⟩
  have h_log_nonneg : 0 ≤ Real.log (1 / h) := by
    apply Real.log_nonneg
    rw [one_le_div hh0]
    exact hh1.le
  have h_one_step : Real.log (1 / h) ≤ (1 / α) * (1 / h) ^ α := by
    have hpos : 0 < (1 / h) ^ α := Real.rpow_pos_of_pos (one_div_pos.mpr hh0) α
    have hle : Real.log ((1 / h) ^ α) ≤ (1 / h) ^ α := by
      have := Real.log_le_sub_one_of_pos hpos
      linarith
    rw [Real.log_rpow (one_div_pos.mpr hh0)] at hle
    calc Real.log (1 / h) = (1 / α) * (α * Real.log (1 / h)) := by field_simp [hα.ne']
      _ ≤ (1 / α) * (1 / h) ^ α := mul_le_mul_of_nonneg_left hle (by positivity)
  have hpow : (Real.log (1 / h)) ^ M ≤ ((1 / α) * (1 / h) ^ α) ^ M :=
    pow_le_pow_left₀ h_log_nonneg h_one_step M
  have h_rpow : ((1 / h) ^ α) ^ M ≤ h ^ (-θ) := by
    rw [← Real.rpow_natCast ((1 / h) ^ α) M, ← Real.rpow_mul (one_div_pos.mpr hh0).le]
    have hinv : (1 / h) ^ (α * (M : ℝ)) = h ^ (-(α * (M : ℝ))) := by
      rw [one_div, Real.inv_rpow hh0.le, ← Real.rpow_neg hh0.le]
    rw [hinv]
    apply Real.rpow_le_rpow_of_exponent_ge hh0 hh1.le
    have : α * (M : ℝ) ≤ θ := by
      dsimp [α]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  calc (Real.log (1 / h)) ^ M
      ≤ ((1 / α) * (1 / h) ^ α) ^ M := hpow
    _ = (1 / α) ^ M * ((1 / h) ^ α) ^ M := mul_pow _ _ _
    _ ≤ (1 / α) ^ M * h ^ (-θ) := mul_le_mul_of_nonneg_left h_rpow (by positivity)

theorem prop_averaging_bilinear (A : AngularAveragingSystem)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 4) :
    ∃ C : ℝ, 0 < C ∧
      (∀ h δ R amp U V, 0 < h → h < 1 → h ^ 2 ≤ δ → δ ≤ 1 → 1 ≤ R → 0 ≤ amp →
        A.bilinearAvgError h ρ δ R amp U V ≤
          C * amp * R ^ (2 * transverseDim A.n) * δ ^ (-(1 - ρ)) *
            Real.sqrt (A.mhPointwise h ρ U) * Real.sqrt (A.mhPointwise h ρ V)) ∧
      (∀ (j : ℕ) (ε C₀ : ℝ) (k : ℕ), 0 < ε → ε < 1 / 4 → 0 ≤ C₀ →
        ∃ C' h₀ : ℝ, 0 < C' ∧ 0 < h₀ ∧ h₀ < 1 ∧
          ∀ h s amp U V, 0 < h → h ≤ h₀ → h ^ (1 - ε) ≤ s → s ≤ 4 →
            0 ≤ amp →
            amp ≤ C₀ * s ^ (-(j : ℝ)) * Real.sqrt (h / s) * (Real.log (1 / h)) ^ k →
            A.bilinearAvgError h ρ (Real.sqrt (h / s)) (Real.log (1 / h)) amp U V ≤
              C' * s ^ (-(j : ℝ)) * h ^ (ε * ρ / 4) *
                Real.sqrt (A.mhPointwise h ρ U) * Real.sqrt (A.mhPointwise h ρ V)) := by
  obtain ⟨C_f, hCf, hinv⟩ := A.h_fourier_inversion_factor
  obtain ⟨C_s, hCs, hschur⟩ := A.h_schur_conv_bound schur_atom_majorization ρ hρ0 hρ1
  let C : ℝ := C_f * C_s
  have hC : 0 < C := mul_pos hCf hCs
  have hbil : ∀ h δ R amp U V, 0 < h → h < 1 → h ^ 2 ≤ δ → δ ≤ 1 → 1 ≤ R → 0 ≤ amp →
      A.bilinearAvgError h ρ δ R amp U V ≤
        C * amp * R ^ (2 * transverseDim A.n) * δ ^ (-(1 - ρ)) *
          Real.sqrt (A.mhPointwise h ρ U) * Real.sqrt (A.mhPointwise h ρ V) := by
    intro h δ R amp U V hh0 hh1 hδ1 hδ2 hR hamp
    have h1 := hinv ρ h δ R amp U V hρ0 hρ1 hh0 hh1 hδ1 hδ2 hR hamp
    have h2 := hschur h δ hh0 hh1 hδ1 hδ2
    have hnn1 : 0 ≤ C_f * amp * R ^ (2 * transverseDim A.n) := by positivity
    have hnn2 : 0 ≤ Real.sqrt (A.mhPointwise h ρ U) * Real.sqrt (A.mhPointwise h ρ V) := by
      positivity
    calc A.bilinearAvgError h ρ δ R amp U V
        ≤ C_f * amp * R ^ (2 * transverseDim A.n) * A.schurConvFactor ρ h δ *
            Real.sqrt (A.mhPointwise h ρ U) * Real.sqrt (A.mhPointwise h ρ V) := h1
      _ = (C_f * amp * R ^ (2 * transverseDim A.n)) * A.schurConvFactor ρ h δ *
            (Real.sqrt (A.mhPointwise h ρ U) * Real.sqrt (A.mhPointwise h ρ V)) := by ring
      _ ≤ (C_f * amp * R ^ (2 * transverseDim A.n)) * (C_s * δ ^ (-(1 - ρ))) *
            (Real.sqrt (A.mhPointwise h ρ U) * Real.sqrt (A.mhPointwise h ρ V)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hnn1) hnn2
      _ = C * amp * R ^ (2 * transverseDim A.n) * δ ^ (-(1 - ρ)) *
            Real.sqrt (A.mhPointwise h ρ U) * Real.sqrt (A.mhPointwise h ρ V) := by
          dsimp [C]; ring
  refine ⟨C, hC, hbil, fun j ε C₀ k hε0 hε1 hC₀ => ?_⟩
  obtain ⟨C_log, hC_log, hlog⟩ :=
    log_pow_le_rpow (k + 2 * transverseDim A.n) (ε * ρ / 4) (by positivity)
  let h₀ : ℝ := min (1 / 4) (Real.exp (-1))
  have hh₀_pos : 0 < h₀ := lt_min (by norm_num) (Real.exp_pos _)
  have hh₀_lt1 : h₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨C * (C₀ + 1) * C_log, h₀, by positivity, hh₀_pos, hh₀_lt1, ?_⟩
  intro h s amp U V hh0 hhh0 hs_lo hs_hi hamp0 hamp_ub
  have hh1 : h < 1 := lt_of_le_of_lt hhh0 hh₀_lt1
  have hs_pos : 0 < s := lt_of_lt_of_le (Real.rpow_pos_of_pos hh0 _) hs_lo
  have hδ_le1 : Real.sqrt (h / s) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one hs_pos]
    calc h = h ^ (1 : ℝ) := (Real.rpow_one h).symm
      _ ≤ h ^ (1 - ε) := Real.rpow_le_rpow_of_exponent_ge hh0 hh1.le (by linarith)
      _ ≤ s := hs_lo
  have hδ_ge : h ^ 2 ≤ Real.sqrt (h / s) := by
    rw [Real.le_sqrt (sq_nonneg h) (div_nonneg hh0.le hs_pos.le)]
    have hh_le_q : h ≤ 1 / 4 := le_trans hhh0 (min_le_left _ _)
    rw [le_div_iff₀ hs_pos]
    have hh3_le : h ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hh0.le hh_le_q 3
    have hh3s : h ^ 3 * s ≤ 1 := by nlinarith
    have heq : (h ^ 2) ^ 2 * s = h * (h ^ 3 * s) := by ring
    rw [heq]
    nlinarith
  have hR_ge1 : 1 ≤ Real.log (1 / h) := by
    have hh_exp : h ≤ Real.exp (-1) := le_trans hhh0 (min_le_right _ _)
    have h1h : Real.exp 1 ≤ 1 / h := by
      rw [le_div_iff₀ hh0]
      calc Real.exp 1 * h ≤ Real.exp 1 * Real.exp (-1) :=
            mul_le_mul_of_nonneg_left hh_exp (Real.exp_pos 1).le
        _ = 1 := by rw [← Real.exp_add]; simp
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 / h) := Real.log_le_log (Real.exp_pos 1) h1h
  have hstep1 := hbil h (Real.sqrt (h / s)) (Real.log (1 / h)) amp U V
    hh0 hh1 hδ_ge hδ_le1 hR_ge1 hamp0
  have hsave := averaging_power_saving h s ε ρ hh0 hh1 hε0 hρ0 hρ1 hs_lo
  have hlog_bd := hlog h hh0 hh1
  have hsj_nn : 0 ≤ s ^ (-(j : ℝ)) := (Real.rpow_pos_of_pos hs_pos _).le
  have h_δpow_nonneg : 0 ≤ (Real.sqrt (h / s)) ^ (-(1 - ρ)) :=
    Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have h_coeff :
      C * amp * (Real.log (1 / h)) ^ (2 * transverseDim A.n) *
          (Real.sqrt (h / s)) ^ (-(1 - ρ))
        ≤ C * (C₀ + 1) * C_log * s ^ (-(j : ℝ)) * h ^ (ε * ρ / 4) := by
    have hnonneg : 0 ≤ (Real.log (1 / h)) ^ (2 * transverseDim A.n) *
        (Real.sqrt (h / s)) ^ (-(1 - ρ)) :=
      mul_nonneg (pow_nonneg (by linarith) _) h_δpow_nonneg
    have h1 :
        C * amp * (Real.log (1 / h)) ^ (2 * transverseDim A.n) *
            (Real.sqrt (h / s)) ^ (-(1 - ρ))
          ≤ C * (C₀ * s ^ (-(j : ℝ)) * Real.sqrt (h / s) * (Real.log (1 / h)) ^ k) *
              (Real.log (1 / h)) ^ (2 * transverseDim A.n) *
              (Real.sqrt (h / s)) ^ (-(1 - ρ)) := by
      have hmul := mul_le_mul_of_nonneg_left hamp_ub hC.le
      have := mul_le_mul_of_nonneg_right hmul hnonneg
      linarith
    have h2 :
        C * (C₀ * s ^ (-(j : ℝ)) * Real.sqrt (h / s) * (Real.log (1 / h)) ^ k) *
            (Real.log (1 / h)) ^ (2 * transverseDim A.n) *
            (Real.sqrt (h / s)) ^ (-(1 - ρ))
          = C * C₀ * s ^ (-(j : ℝ)) *
              ((Real.log (1 / h)) ^ (k + 2 * transverseDim A.n) *
                (Real.sqrt (h / s) * (Real.sqrt (h / s)) ^ (-(1 - ρ)))) := by
      rw [pow_add]; ring
    have h3 :
        (Real.log (1 / h)) ^ (k + 2 * transverseDim A.n) *
            (Real.sqrt (h / s) * (Real.sqrt (h / s)) ^ (-(1 - ρ)))
          ≤ C_log * h ^ (ε * ρ / 4) := by
      have hprod := mul_le_mul hlog_bd hsave
        (mul_nonneg (Real.sqrt_nonneg _) h_δpow_nonneg)
        (mul_nonneg hC_log.le (Real.rpow_pos_of_pos hh0 _).le)
      have h4 : h ^ (-(ε * ρ / 4)) * h ^ (ε * ρ / 2) = h ^ (ε * ρ / 4) := by
        rw [← Real.rpow_add hh0]; congr 1; ring
      calc (Real.log (1 / h)) ^ (k + 2 * transverseDim A.n) *
              (Real.sqrt (h / s) * (Real.sqrt (h / s)) ^ (-(1 - ρ)))
          ≤ (C_log * h ^ (-(ε * ρ / 4))) * h ^ (ε * ρ / 2) := hprod
        _ = C_log * (h ^ (-(ε * ρ / 4)) * h ^ (ε * ρ / 2)) := by ring
        _ = C_log * h ^ (ε * ρ / 4) := by rw [h4]
    have h4 :
        C * C₀ * s ^ (-(j : ℝ)) * (C_log * h ^ (ε * ρ / 4))
          ≤ C * (C₀ + 1) * C_log * s ^ (-(j : ℝ)) * h ^ (ε * ρ / 4) := by
      have hnn : 0 ≤ C * C_log * s ^ (-(j : ℝ)) * h ^ (ε * ρ / 4) := by positivity
      nlinarith
    have hCC0s : 0 ≤ C * C₀ * s ^ (-(j : ℝ)) := by positivity
    calc C * amp * (Real.log (1 / h)) ^ (2 * transverseDim A.n) *
            (Real.sqrt (h / s)) ^ (-(1 - ρ))
        ≤ C * C₀ * s ^ (-(j : ℝ)) *
            ((Real.log (1 / h)) ^ (k + 2 * transverseDim A.n) *
              (Real.sqrt (h / s) * (Real.sqrt (h / s)) ^ (-(1 - ρ)))) := by linarith
      _ ≤ C * C₀ * s ^ (-(j : ℝ)) * (C_log * h ^ (ε * ρ / 4)) :=
          mul_le_mul_of_nonneg_left h3 hCC0s
      _ ≤ C * (C₀ + 1) * C_log * s ^ (-(j : ℝ)) * h ^ (ε * ρ / 4) := h4
  have hprod_nn : 0 ≤ Real.sqrt (A.mhPointwise h ρ U) * Real.sqrt (A.mhPointwise h ρ V) := by
    positivity
  calc A.bilinearAvgError h ρ (Real.sqrt (h / s)) (Real.log (1 / h)) amp U V
      ≤ (C * amp * (Real.log (1 / h)) ^ (2 * transverseDim A.n) *
          (Real.sqrt (h / s)) ^ (-(1 - ρ))) *
          (Real.sqrt (A.mhPointwise h ρ U) * Real.sqrt (A.mhPointwise h ρ V)) := by
            linarith
    _ ≤ (C * (C₀ + 1) * C_log * s ^ (-(j : ℝ)) * h ^ (ε * ρ / 4)) *
          (Real.sqrt (A.mhPointwise h ρ U) * Real.sqrt (A.mhPointwise h ρ V)) :=
        mul_le_mul_of_nonneg_right h_coeff hprod_nn
    _ = C * (C₀ + 1) * C_log * s ^ (-(j : ℝ)) * h ^ (ε * ρ / 4) *
          Real.sqrt (A.mhPointwise h ρ U) * Real.sqrt (A.mhPointwise h ρ V) := by ring

end ReverseSquareKnapp.Proofs
