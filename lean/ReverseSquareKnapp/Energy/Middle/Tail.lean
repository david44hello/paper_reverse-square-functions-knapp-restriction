-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Potential
public import ReverseSquareKnapp.Energy.Final.Modes
public import ReverseSquareKnapp.Energy.Final.Coord

/-! # A sum over caps: the near caps by Cauchy-Schwarz, the far caps as a tail -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-- Cauchy-Schwarz for the near terms, the rest as a tail. -/
theorem norm_sq_sum_le_near {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) (b : ι → ℂ) :
    ‖∑ j, b j‖ ^ 2 ≤ 2 * s.card * ∑ j, ‖b j‖ ^ 2 + 2 * (∑ j ∈ sᶜ, ‖b j‖) ^ 2 := by
  have h1 : ∑ j, b j = ∑ j ∈ s, b j + ∑ j ∈ sᶜ, b j := (Finset.sum_add_sum_compl s b).symm
  have h2 : ‖∑ j ∈ s, b j‖ ^ 2 ≤ s.card * ∑ j, ‖b j‖ ^ 2 := by
    calc ‖∑ j ∈ s, b j‖ ^ 2 ≤ (∑ j ∈ s, ‖b j‖) ^ 2 := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ s.card * ∑ j ∈ s, ‖b j‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ s.card * ∑ j, ‖b j‖ ^ 2 := by
          gcongr
          exact Finset.subset_univ s
  have h3 : ‖∑ j ∈ sᶜ, b j‖ ^ 2 ≤ (∑ j ∈ sᶜ, ‖b j‖) ^ 2 := by
    gcongr
    exact norm_sum_le _ _
  have h4 : ‖∑ j, b j‖ ^ 2 ≤ 2 * (‖∑ j ∈ s, b j‖ ^ 2 + ‖∑ j ∈ sᶜ, b j‖ ^ 2) := by
    rw [h1]
    calc ‖∑ j ∈ s, b j + ∑ j ∈ sᶜ, b j‖ ^ 2 ≤ (‖∑ j ∈ s, b j‖ + ‖∑ j ∈ sᶜ, b j‖) ^ 2 := by
          gcongr
          exact norm_add_le _ _
      _ ≤ _ := add_sq_le
  linarith

namespace Setup

variable {d : ℕ}

theorem gaussWeight_nonneg_middle (f : Space d → ℝ) {s : ℝ} (hs : 0 ≤ s) (W : CSpace d)
    {ξ : Space (d + 1)} (hξ : 0 ≤ height ξ) : 0 ≤ gaussWeight f s W ξ :=
  mul_nonneg (Real.rpow_nonneg (div_nonneg hξ hs) _) (Real.exp_pos _).le

/-- The modes of the sum of the coefficient functions. -/
theorem modeB_sum (f : Space d → ℝ) {M : ℕ} (c : Fin M → Space (d + 1) → ℂ)
    (q : Space (d + 1) × Space d) (x : Slot (d + 2)) (ξ : Space (d + 1)) :
    modeB f (twist q fun ξ => ∑ j, c j ξ) x ξ = ∑ j, modeB f (twist q (c j)) x ξ := by
  simp only [modeB, twist, Finset.sum_mul, Finset.mul_sum]

/-- The number of frequencies of a setup. -/
theorem exists_card_freq (hd : 1 ≤ d) {P : Params} (hP : P.Valid) : ∃ C : ℝ, 0 < C ∧
    ∀ (S : Setup d) (h₀ : ℝ), h₀ ≤ 1 → S.Meets P h₀ → (S.Λ.card : ℝ) ≤ C * S.h⁻¹ ^ (d + 1) := by
  obtain ⟨C, hC, H⟩ := exists_card_le (d + 1)
  have hℓ := hP.ℓ_pos
  have hCv := hP.Cv_nonneg
  have hκ := hP.κ₁_pos
  refine ⟨C * (1 + P.ℓ * (|P.κ₂| * (1 + P.Cv))) ^ (d + 1), by positivity, fun S h₀ hh₀ hS => ?_⟩
  have hh := hS.h_pos
  have hh1 : S.h < 1 := hS.h_lt.trans_le hh₀
  have hinv : 1 ≤ S.h⁻¹ := (one_le_inv₀ hh).2 hh1.le
  have h1 : ∀ ξ ∈ S.Λ, ξ ∈ torusFrequencies S.O S.ℓ ∧ ‖ξ‖ ≤ |P.κ₂| * (1 + P.Cv) * S.h⁻¹ := by
    intro ξ hξ
    refine ⟨hS.lattice ξ hξ, ?_⟩
    obtain ⟨h2, h3⟩ := hS.height_mem ξ hξ
    have h4 : 0 < height ξ := by
      by_contra h5
      push Not at h5
      nlinarith
    have h5 : height ξ ≤ |P.κ₂| * S.h⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hh, mul_comm]
      exact h3.trans (le_abs_self _)
    have h6 : ‖slope ξ‖ ≤ P.Cv := by
      refine (hS.slope_le ξ hξ).trans ?_
      have := Real.rpow_le_one hh.le hh1.le hP.ε_pos.le
      nlinarith
    have h7 : ‖ξ‖ ^ 2 = height ξ ^ 2 * (1 + ‖slope ξ‖ ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, mul_add,
        Finset.mul_sum, add_comm]
      congr 1
      · rw [Real.norm_eq_abs, sq_abs, mul_one]
        rfl
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
        have h8 : slope ξ j = ξ j.castSucc / height ξ := rfl
        rw [h8]
        field_simp
    have h8 : ‖ξ‖ ≤ height ξ * (1 + ‖slope ξ‖) := by
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      rw [h7, mul_pow]
      gcongr
      nlinarith [norm_nonneg (slope ξ)]
    calc ‖ξ‖ ≤ height ξ * (1 + ‖slope ξ‖) := h8
      _ ≤ |P.κ₂| * S.h⁻¹ * (1 + P.Cv) := by gcongr
      _ = _ := by ring
  have h2 := H S.O S.ℓ (|P.κ₂| * (1 + P.Cv) * S.h⁻¹) S.Λ (hS.ℓ_eq ▸ hℓ) (by positivity) h1
  refine h2.trans ?_
  rw [hS.ℓ_eq, mul_assoc C, ← mul_pow]
  gcongr
  nlinarith [show 0 ≤ P.ℓ * (|P.κ₂| * (1 + P.Cv)) by positivity]

/-- The coherent sum at a point, for every modulation: a set `s` of near caps, and all frequencies of
the other caps have weight at most `t`. -/
theorem coherent_sum_le (S : Setup d) (x : Slot (d + 2)) (q : Space (d + 1) × Space d)
    (s : Finset (Fin S.M)) {t : ℝ} (ht : 0 ≤ t)
    (hfar : ∀ j ∉ s, ∀ ξ ∈ S.Λ, S.c j ξ ≠ 0 →
      |gaussWeight S.f ‖tauOf x‖ (slopeVar x) ξ| ≤ t) :
    ‖∑ ξ ∈ S.Λ, modeB S.f (twist q fun ξ => ∑ j, S.c j ξ) x ξ‖ ^ 2 ≤
      2 * s.card * ∑ j, ‖∑ ξ ∈ S.Λ, modeB S.f (twist q (S.c j)) x ξ‖ ^ 2 +
        2 * (t * ∑ j, ∑ ξ ∈ S.Λ, ‖S.c j ξ‖) ^ 2 := by
  classical
  have h1 : ∑ ξ ∈ S.Λ, modeB S.f (twist q fun ξ => ∑ j, S.c j ξ) x ξ =
      ∑ j, ∑ ξ ∈ S.Λ, modeB S.f (twist q (S.c j)) x ξ := by
    simp only [modeB_sum]
    exact Finset.sum_comm
  rw [h1]
  refine (norm_sq_sum_le_near s _).trans ?_
  gcongr
  calc ∑ j ∈ sᶜ, ‖∑ ξ ∈ S.Λ, modeB S.f (twist q (S.c j)) x ξ‖
      ≤ ∑ j ∈ sᶜ, ∑ ξ ∈ S.Λ, t * ‖S.c j ξ‖ := by
        refine Finset.sum_le_sum fun j hj => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun ξ hξ => ?_)
        rw [norm_modeB, norm_twist]
        by_cases h0 : S.c j ξ = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_right (hfar j (Finset.mem_compl.1 hj) ξ hξ h0) (norm_nonneg _)
    _ ≤ ∑ j, ∑ ξ ∈ S.Λ, t * ‖S.c j ξ‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun j _ _ => by positivity
    _ = t * ∑ j, ∑ ξ ∈ S.Λ, ‖S.c j ξ‖ := by simp only [Finset.mul_sum]

/-- The number of `c √h`-separated points within `A₀ h^{1/2-η}` of a point. -/
theorem exists_card_caps (d : ℕ) {c η A₀ : ℝ} (hc : 0 < c) (hη : 0 < η) (hA₀ : 0 ≤ A₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℝ) (M : ℕ) (y : Fin M → Space d) (s : Finset (Fin M)) (y₀ : Space d),
      0 < h → h < 1 → (∀ i j, i ≠ j → c * √h ≤ ‖y i - y j‖) →
      (∀ i ∈ s, ‖y i - y₀‖ ≤ A₀ * (√h * h ^ (-η))) → (s.card : ℝ) ≤ C * h ^ (-(d * η)) := by
  obtain ⟨C, hC, H⟩ := exists_card_separated_le d
  refine ⟨C * (1 + A₀ / c) ^ d, by positivity, fun h M y s y₀ h0 h1 hsep hs => ?_⟩
  have hsq : 0 < √h := Real.sqrt_pos.2 h0
  have hp : 1 ≤ h ^ (-η) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1.le (by linarith)
  have h2 := H M y s y₀ (c * √h) (A₀ * (√h * h ^ (-η))) (by positivity) (by positivity) hsep hs
  refine h2.trans ?_
  have h3 : A₀ * (√h * h ^ (-η)) / (c * √h) = A₀ / c * h ^ (-η) := by field_simp
  have h4 : h ^ (-(d * η)) = (h ^ (-η)) ^ d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    congr 1
    ring
  rw [h3, h4, mul_assoc C, ← mul_pow]
  gcongr
  have : 0 ≤ A₀ / c := by positivity
  nlinarith

/-- The sum of the absolute coefficients, by the number of frequencies, the number of caps over a
frequency, and the mass. -/
theorem sum_norm_coeff_le {M : ℕ} (Λ : Finset (Space (d + 1))) (c : Fin M → Space (d + 1) → ℂ)
    {N₀ : ℝ} (hN : ∀ ξ ∈ Λ, ((Finset.univ.filter fun j => c j ξ ≠ 0).card : ℝ) ≤ N₀) :
    ∑ j, ∑ ξ ∈ Λ, ‖c j ξ‖ ≤ Λ.card * N₀ + ∑ j, ∑ ξ ∈ Λ, ‖c j ξ‖ ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j ξ => ‖c j ξ‖ ^ 2)]
  have h1 : ∀ ξ ∈ Λ, ∑ j, ‖c j ξ‖ ≤ N₀ + ∑ j, ‖c j ξ‖ ^ 2 := fun ξ hξ => by
    refine le_trans ?_ (add_le_add_left (hN ξ hξ) _)
    rw [Finset.card_filter]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h0 : c j ξ = 0
    · simp [h0]
    · rw [ite_eq_left h0]
      nlinarith [sq_nonneg (‖c j ξ‖ - 1), norm_nonneg (c j ξ)]
  calc ∑ ξ ∈ Λ, ∑ j, ‖c j ξ‖ ≤ ∑ ξ ∈ Λ, (N₀ + ∑ j, ‖c j ξ‖ ^ 2) := Finset.sum_le_sum h1
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

end Setup

end ReverseSquareKnapp
