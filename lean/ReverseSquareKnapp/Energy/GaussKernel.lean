-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Setup
public import ReverseSquareKnapp.Energy.Kernel
public import ReverseSquareKnapp.Energy.GaussKernel.ChartPhase

/-! # Pointwise bounds for the Gaussian multiplier, its inverse and the time multiplier -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

namespace GaussKer

/-- Small `h` make `h^ε` small. -/
theorem exists_rpow_small {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ < 1 ∧
    ∀ h : ℝ, 0 < h → h < h₀ → h ^ ε ≤ δ := by
  refine ⟨min (1 / 2) (δ ^ (1 / ε)), lt_min (by norm_num) (Real.rpow_pos_of_pos hδ _),
    (min_le_left _ _).trans_lt (by norm_num), fun h hh hlt => ?_⟩
  calc h ^ ε ≤ (δ ^ (1 / ε)) ^ ε :=
        Real.rpow_le_rpow hh.le (hlt.le.trans (min_le_right _ _)) hε.le
    _ = δ := by rw [← Real.rpow_mul hδ.le, one_div_mul_cancel hε.ne', Real.rpow_one]

theorem trigSum_congr {n : ℕ} {Λ : Finset (Space n)} {a b : Space n → ℂ}
    (h : ∀ ξ ∈ Λ, a ξ = b ξ) (X : Space n) : trigSum Λ a X = trigSum Λ b X :=
  Finset.sum_congr rfl fun ξ hξ => by rw [h ξ hξ]

theorem trigSum_const_mul {n : ℕ} (Λ : Finset (Space n)) (q : ℂ) (a : Space n → ℂ)
    (X : Space n) : trigSum Λ (fun ξ => q * a ξ) X = q * trigSum Λ a X := by
  simp only [trigSum, Finset.mul_sum, mul_assoc]

/-- The Gaussian weight in the scaled variables. -/
theorem gaussWeight_eq (f : Space d → ℝ) {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (W : CSpace d)
    {ξ : Space (d + 1)} (hξ : 0 < h * height ξ) :
    gaussWeight f s W ξ = (h * s) ^ (-((d : ℝ) / 2)) * ((h * height ξ) ^ ((d : ℝ) / 2) *
      Real.exp (-(s / h * outerForm (outerPoint f W (h * height ξ) (slope ξ))))) := by
  have h1 : height ξ / s = (h * s)⁻¹ * (h * height ξ) := by field_simp
  have h2 : -(height ξ * s / 2) * invForm f (slope ξ) (W - toC (gradient f (slope ξ))) =
      -(s / h * outerForm (outerPoint f W (h * height ξ) (slope ξ))) := by
    rw [← invForm_eq]
    field_simp
  rw [gaussWeight, h1, h2, Real.mul_rpow (by positivity) hξ.le, Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity), mul_assoc]

theorem sq_rpow_half {x : ℝ} (hx : 0 < x) (d : ℕ) : (x ^ ((d : ℝ) / 2)) ^ 2 = x ^ d := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  norm_num

/-- The data of a member of the class with the parameters `W`, `h` and `s`. -/
abbrev GaussIndex (d : ℕ) : Type := (Space d → ℝ) × (CSpace d → ℂ) × CSpace d × ℝ × ℝ

end GaussKer

open GaussKer

/-- The Gaussian multiplier at fixed `s` and `W`. -/
theorem exists_gauss_forward (hd : 1 ≤ d) {P : Params} (hP : P.Valid) : ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧
    h₀ < 1 ∧ ∀ (f : Space d → ℝ) (L : CSpace d → ℂ), IsChart P f L → ∀ (h s : ℝ) (W : CSpace d)
      (Λ : Finset (Space (d + 1))) (a : Space (d + 1) → ℂ) (X : Space (d + 1)), 0 < h → h < h₀ →
      h ^ (1 - P.ε) ≤ s → s ≤ 3 → ‖W‖ ≤ P.w₀ →
      (∀ ξ ∈ Λ, P.κ₁ ≤ h * height ξ ∧ h * height ξ ≤ P.κ₂ ∧ ‖slope ξ‖ ≤ P.Cv * h ^ P.ε) →
      ‖trigSum Λ (fun ξ => (gaussWeight f s W ξ : ℂ) * a ξ) X‖ ^ 2 ≤
        C * (h * s)⁻¹ ^ d * (s / h) ^ (4 * d + 12) *
          ∫ y, bump (d + 1) h y * ‖trigSum Λ a (X - y)‖ ^ 2 := by
  have hr₀ := hP.r₀_pos
  obtain ⟨h₀, hh₀, hh₁, hsmall⟩ := exists_rpow_small (δ := P.r₀ / 3 / (P.Cv + 1)) hP.ε_pos
    (by have := hP.Cv_nonneg; positivity)
  set κ₂ := max P.κ₁ P.κ₂ with hκ₂
  let ι := {q : GaussIndex d // IsChart P q.1 q.2.1 ∧ ‖q.2.2.1‖ ≤ 2 ∧ 0 < q.2.2.2.1 ∧
    q.2.2.2.1 ≤ q.2.2.2.2}
  have hκ4 : 0 < P.κ₁ / 4 := by linarith [hP.κ₁_pos]
  have hrr : 3 * (P.r₀ / 3) * 1 = P.r₀ := by ring
  have hU : ∀ _ : ι, IsOpen (slopeBall d (P.κ₁ / 4) (κ₂ + P.κ₁) P.r₀) :=
    fun _ => isOpen_slopeBall hκ4.le _ _
  have hΛ : ∀ i : ι, 1 ≤ i.1.2.2.2.2 / i.1.2.2.2.1 := fun i =>
    (one_le_div i.2.2.2.1).2 i.2.2.2.2
  have hψ := ubound_gauss_exponent hP (fun i : ι => i.1.1) (fun i => i.1.2.1) (fun i => i.2.1)
    (fun i => i.1.2.2.1) (fun i => i.2.2.1) hκ4 (κ₂ + P.κ₁)
  obtain ⟨hφ, hφb⟩ := hψ.smul_large hU hΛ (q := fun i => i.1.2.2.2.2 / i.1.2.2.2.1) zero_le_one
    fun i => by rw [abs_of_nonneg (zero_le_one.trans (hΛ i)), one_mul]
  obtain ⟨C, hC, hker⟩ := exists_family_kernel d (r₀ := P.r₀) (A := P.r₀ / 3) hP.κ₁_pos
    (le_max_left P.κ₁ P.κ₂) (by positivity) ((d : ℝ) / 2) (-1) 0 (fun _ : ι => 1)
    (fun i => i.1.2.2.2.2 / i.1.2.2.2.1)
    (fun i η => (i.1.2.2.2.2 / i.1.2.2.2.1) •
      outerForm (outerPoint i.1.1 i.1.2.2.1 (height η) (slope η)))
    (fun _ => one_pos) (fun _ => hrr.le) hΛ (fun i => by simpa using hΛ i)
    (by simpa only [hrr] using hφ) (by simpa only [hrr] using hφb) (fun i η hη => by
      rw [hrr] at hη
      have h1 := gauss_exponent_nonneg hP i.2.1 i.1.2.2.1 (hκ4.trans hη.1).le hη.2.2.le
      have h2 := mul_nonneg (zero_le_one.trans (hΛ i)) h1
      simpa using h2)
  refine ⟨C ^ 2, h₀, by positivity, hh₀, hh₁, fun f L hf h s W Λ a X hh hlt hbs _ hW hΛξ => ?_⟩
  have hs : h ≤ s := by
    refine le_trans ?_ hbs
    calc h = h ^ (1 : ℝ) := (Real.rpow_one h).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hh (hlt.le.trans hh₁.le) (by linarith [hP.ε_pos])
  have hs0 : 0 < s := hh.trans_le hs
  obtain ⟨k, hk1, hk2, hk3⟩ :=
    hker ⟨(f, L, W, h, s), hf, by linarith [hP.w₀_le], hh, hs⟩ h hh
  have hval : ∀ ξ ∈ Λ, (gaussWeight f s W ξ : ℂ) * a ξ = (((h * s) ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) *
      ((∫ y, k y * cexp (-(I * (⟪y, ξ⟫ : ℝ)))) * a ξ) := fun ξ hξ => by
    obtain ⟨h1, h2, h3⟩ := hΛξ ξ hξ
    have h4 : ‖slope ξ‖ ≤ P.r₀ / 3 * 1 := by
      have h5 := hsmall h hh hlt
      have h6 : 0 < P.Cv + 1 := by linarith [hP.Cv_nonneg]
      rw [le_div_iff₀ h6] at h5
      have h7 := Real.rpow_nonneg hh.le P.ε
      nlinarith
    rw [hk3 ξ h1 (h2.trans (le_max_right _ _)) h4,
      gaussWeight_eq f hh hs0 W (hP.κ₁_pos.trans_le h1), height_smul_gauss, slope_smul_gauss hh.ne']
    push_cast
    simp only [smul_eq_mul, neg_mul, one_mul]
    push_cast
    ring
  rw [trigSum_congr hval, trigSum_const_mul, norm_mul, mul_pow]
  have h8 : ‖(((h * s) ^ (-((d : ℝ) / 2)) : ℝ) : ℂ)‖ ^ 2 = (h * s)⁻¹ ^ d := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), sq_rpow_half (by positivity)]
  rw [h8]
  have h9 := sq_multiplier_le hh hk1 hk2 Λ a X
  calc _ ≤ (h * s)⁻¹ ^ d * _ := mul_le_mul_of_nonneg_left h9 (by positivity)
    _ = _ := by
      have : (s / h) ^ (4 * d + 12) = ((s / h) ^ (2 * d + 6)) ^ 2 := by
        rw [← pow_mul]; congr 1; ring
      rw [this]
      ring

/-- The inverse of the Gaussian multiplier for `b ≤ s ≤ 3b` and `|W| ≤ 2 h^ε`. -/
theorem exists_gauss_inverse (hd : 1 ≤ d) {P : Params} (hP : P.Valid) : ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧
    h₀ < 1 ∧ ∀ (f : Space d → ℝ) (L : CSpace d → ℂ), IsChart P f L → ∀ (h s : ℝ) (W : CSpace d)
      (Λ : Finset (Space (d + 1))) (a : Space (d + 1) → ℂ) (X : Space (d + 1)), 0 < h → h < h₀ →
      h ^ (1 - P.ε) ≤ s → s ≤ 3 * h ^ (1 - P.ε) → ‖W‖ ≤ 2 * h ^ P.ε →
      (∀ ξ ∈ Λ, P.κ₁ ≤ h * height ξ ∧ h * height ξ ≤ P.κ₂ ∧ ‖slope ξ‖ ≤ P.Cv * h ^ P.ε) →
      ‖trigSum Λ a X‖ ^ 2 ≤ C * (h * s) ^ d * h ^ (-((8 * d + 24) * P.ε)) *
        ∫ y, bump (d + 1) h y * ‖trigSum Λ (fun ξ => (gaussWeight f s W ξ : ℂ) * a ξ) (X - y)‖ ^ 2 := by
  have hr₀ := hP.r₀_pos
  have hCv := hP.Cv_nonneg
  have hε := hP.ε_pos
  obtain ⟨h₀, hh₀, hh₁, hsmall⟩ := exists_rpow_small (δ := P.r₀ / (3 * (P.Cv + 1))) hP.ε_pos
    (by positivity)
  set κ₂ := max P.κ₁ P.κ₂ with hκ₂
  have hκ4 : 0 < P.κ₁ / 4 := by linarith [hP.κ₁_pos]
  obtain ⟨M, hM0, hM⟩ := exists_gauss_exponent_le d hP (P.κ₁ / 4) (κ₂ + P.κ₁) (3 * (P.Cv + 1))
  let ι := {q : GaussIndex d // IsChart P q.1 q.2.1 ∧ ‖q.2.2.1‖ ≤ 2 * q.2.2.2.1 ^ P.ε ∧
    0 < q.2.2.2.1 ∧ q.2.2.2.1 < h₀ ∧ 0 < q.2.2.2.2 ∧ q.2.2.2.2 ≤ 3 * q.2.2.2.1 ^ (1 - P.ε)}
  have ht0 : ∀ i : ι, 0 < i.1.2.2.2.1 ^ P.ε := fun i => Real.rpow_pos_of_pos i.2.2.2.1 _
  have ht1 : ∀ i : ι, i.1.2.2.2.1 ^ P.ε ≤ 1 := fun i =>
    Real.rpow_le_one i.2.2.2.1.le (i.2.2.2.2.1.le.trans hh₁.le) hε.le
  have hΛ : ∀ i : ι, 1 ≤ (i.1.2.2.2.1 ^ P.ε)⁻¹ := fun i => (one_le_inv₀ (ht0 i)).2 (ht1 i)
  have htr : ∀ i : ι, 3 * (P.Cv + 1) * i.1.2.2.2.1 ^ P.ε ≤ P.r₀ := fun i => by
    have h1 := hsmall _ i.2.2.2.1 i.2.2.2.2.1
    rwa [le_div_iff₀ (by positivity), mul_comm] at h1
  have hq : ∀ i : ι, i.1.2.2.2.2 / i.1.2.2.2.1 ≤ 3 * (i.1.2.2.2.1 ^ P.ε)⁻¹ := fun i => by
    have hh := i.2.2.2.1
    rw [div_le_iff₀ hh]
    refine i.2.2.2.2.2.2.trans (le_of_eq ?_)
    rw [Real.rpow_sub hh, Real.rpow_one]
    ring
  have hq0 : ∀ i : ι, 0 ≤ i.1.2.2.2.2 / i.1.2.2.2.1 := fun i =>
    (div_pos i.2.2.2.2.2.1 i.2.2.2.1).le
  have hU : ∀ i : ι, IsOpen (slopeBall d (P.κ₁ / 4) (κ₂ + P.κ₁)
      (3 * (P.Cv + 1) * i.1.2.2.2.1 ^ P.ε)) := fun _ => isOpen_slopeBall hκ4.le _ _
  have hψ := (ubound_gauss_exponent hP (fun i : ι => i.1.1) (fun i => i.1.2.1) (fun i => i.2.1)
    (fun i => i.1.2.2.1) (fun i => i.2.2.1.trans (by linarith [ht1 i])) hκ4 (κ₂ + P.κ₁)).mono
    (fun i => slopeBall_mono (htr i)) (fun _ => zero_le_one) (fun _ => le_rfl)
  obtain ⟨hφ, hφb⟩ := hψ.smul_large hU hΛ (q := fun i => i.1.2.2.2.2 / i.1.2.2.2.1)
    (A := 3) (by norm_num) fun i => by rw [abs_of_nonneg (hq0 i)]; exact hq i
  obtain ⟨C, hC, hker⟩ := exists_family_kernel d (r₀ := P.r₀) (A := P.Cv + 1) hP.κ₁_pos
    (le_max_left P.κ₁ P.κ₂) (by positivity) (-((d : ℝ) / 2)) 1 (3 * M)
    (fun i : ι => i.1.2.2.2.1 ^ P.ε) (fun i => (i.1.2.2.2.1 ^ P.ε)⁻¹)
    (fun i η => (i.1.2.2.2.2 / i.1.2.2.2.1) •
      outerForm (outerPoint i.1.1 i.1.2.2.1 (height η) (slope η)))
    ht0 htr hΛ (fun _ => le_rfl) hφ hφb (fun i η hη => by
      have h1 := hM i.1.1 i.1.2.1 i.2.1 _ i.1.2.2.1 (height η) (slope η) (ht0 i) i.2.2.1
        ⟨hη.1.le, hη.2.1.le⟩ (hη.2.2.le.trans (htr i)) hη.2.2.le
      rw [Complex.one_re, one_mul, smul_eq_mul]
      calc _ ≤ i.1.2.2.2.2 / i.1.2.2.2.1 * ((i.1.2.2.2.1 ^ P.ε) ^ 2 * M) :=
            mul_le_mul_of_nonneg_left h1 (hq0 i)
        _ ≤ 3 * (i.1.2.2.2.1 ^ P.ε)⁻¹ * ((i.1.2.2.2.1 ^ P.ε) ^ 2 * M) :=
            mul_le_mul_of_nonneg_right (hq i) (by positivity)
        _ = 3 * M * i.1.2.2.2.1 ^ P.ε := by
            have := (ht0 i).ne'
            field_simp
        _ ≤ 3 * M := mul_le_of_le_one_right (by positivity) (ht1 i))
  refine ⟨C ^ 2, h₀, by positivity, hh₀, hh₁, fun f L hf h s W Λ a X hh hlt hbs hs3 hW hΛξ => ?_⟩
  have hs0 : 0 < s := (Real.rpow_pos_of_pos hh _).trans_le hbs
  obtain ⟨k, hk1, hk2, hk3⟩ := hker ⟨(f, L, W, h, s), hf, hW, hh, hlt, hs0, hs3⟩ h hh
  have hval : ∀ ξ ∈ Λ, a ξ = (((h * s) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
      ((∫ y, k y * cexp (-(I * (⟪y, ξ⟫ : ℝ)))) * ((gaussWeight f s W ξ : ℂ) * a ξ)) :=
    fun ξ hξ => by
    obtain ⟨h1, h2, h3⟩ := hΛξ ξ hξ
    have h4 : ‖slope ξ‖ ≤ (P.Cv + 1) * h ^ P.ε := by
      have h7 := Real.rpow_nonneg hh.le P.ε
      nlinarith
    have h5 := hP.κ₁_pos.trans_le h1
    have h6 : 0 < h * s := by positivity
    rw [hk3 ξ h1 (h2.trans (le_max_right _ _)) h4, gaussWeight_eq f hh hs0 W h5,
      height_smul_gauss, slope_smul_gauss hh.ne', one_mul, ← Complex.ofReal_exp]
    simp only [← mul_assoc, ← Complex.ofReal_mul]
    have h7 : (h * s) ^ ((d : ℝ) / 2) * (h * height ξ) ^ (-((d : ℝ) / 2)) *
        Real.exp ((s / h) • outerForm (outerPoint f W (h * height ξ) (slope ξ))) *
        (h * s) ^ (-((d : ℝ) / 2)) * (h * height ξ) ^ ((d : ℝ) / 2) *
        Real.exp (-(s / h * outerForm (outerPoint f W (h * height ξ) (slope ξ)))) = 1 := by
      have e1 := (Real.rpow_pos_of_pos h6 ((d : ℝ) / 2)).ne'
      have e2 := (Real.rpow_pos_of_pos h5 ((d : ℝ) / 2)).ne'
      rw [Real.rpow_neg h6.le, Real.rpow_neg h5.le, Real.exp_neg, smul_eq_mul]
      field_simp
    rw [h7, Complex.ofReal_one, one_mul]
  have h8 : ‖(((h * s) ^ ((d : ℝ) / 2) : ℝ) : ℂ)‖ ^ 2 = (h * s) ^ d := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq_rpow_half (by positivity)]
  have h9 := sq_multiplier_le hh hk1 hk2 Λ (fun ξ => (gaussWeight f s W ξ : ℂ) * a ξ) X
  have h10 : ((h ^ P.ε)⁻¹ ^ (2 * d + 6)) ^ 2 ≤ h ^ (-((8 * d + 24) * P.ε)) := by
    rw [← pow_mul, ← Real.rpow_neg hh.le, ← Real.rpow_natCast, ← Real.rpow_mul hh.le]
    refine Real.rpow_le_rpow_of_exponent_ge hh (hlt.le.trans hh₁.le) ?_
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hε.le]
  have hJ : 0 ≤ ∫ y, bump (d + 1) h y *
      ‖trigSum Λ (fun ξ => (gaussWeight f s W ξ : ℂ) * a ξ) (X - y)‖ ^ 2 :=
    integral_nonneg fun y => mul_nonneg ((bump_facts _ hh).2.1 y).le (sq_nonneg _)
  rw [trigSum_congr hval, trigSum_const_mul, norm_mul, mul_pow, h8]
  calc _ ≤ (h * s) ^ d * _ := mul_le_mul_of_nonneg_left h9 (by positivity)
    _ = C ^ 2 * (h * s) ^ d * ((h ^ P.ε)⁻¹ ^ (2 * d + 6)) ^ 2 * _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h10 (by positivity)) hJ

/-- The time multiplier `e^{-iTκf(v)}`, for a family. -/
theorem exists_time_multiplier (hd : 1 ≤ d) {P : Params} (hP : P.Valid) : ∃ C h₀ : ℝ, 0 < C ∧
    0 < h₀ ∧ h₀ < 1 ∧ ∀ (f : Space d → ℝ) (L : CSpace d → ℂ), IsChart P f L → ∀ (h T : ℝ) (M : ℕ)
      (Λ : Finset (Space (d + 1))) (c : Fin M → Space (d + 1) → ℂ) (X : Space (d + 1)), 0 < h →
      h < h₀ → (∀ ξ ∈ Λ, P.κ₁ ≤ h * height ξ ∧ h * height ξ ≤ P.κ₂ ∧ ‖slope ξ‖ ≤ P.Cv * h ^ P.ε) →
      √(∑ j, ‖periodicWave (chartPhase f) Λ (c j) T X‖ ^ 2) ≤ C * (1 + |T| / h) ^ (2 * d + 6) *
        ∫ y, bump (d + 1) h y * √(∑ j, ‖trigSum Λ (c j) (X - y)‖ ^ 2) := by
  have hr₀ := hP.r₀_pos
  obtain ⟨h₀, hh₀, hh₁, hsmall⟩ := exists_rpow_small (δ := P.r₀ / 3 / (P.Cv + 1)) hP.ε_pos
    (by have := hP.Cv_nonneg; positivity)
  set κ₂ := max P.κ₁ P.κ₂ with hκ₂
  let ι := {q : (Space d → ℝ) × (CSpace d → ℂ) × ℝ // IsChart P q.1 q.2.1}
  have hκ4 : 0 < P.κ₁ / 4 := by linarith [hP.κ₁_pos]
  have hrr : 3 * (P.r₀ / 3) * 1 = P.r₀ := by ring
  have hU : ∀ _ : ι, IsOpen (slopeBall d (P.κ₁ / 4) (κ₂ + P.κ₁) P.r₀) :=
    fun _ => isOpen_slopeBall hκ4.le _ _
  have hΛ : ∀ i : ι, 1 ≤ 1 + |i.1.2.2| := fun i => by linarith [abs_nonneg i.1.2.2]
  have hψ := ubound_time_exponent (fun i : ι => i.1.1) (fun i => i.1.2.1) (fun i => i.2)
    hκ4 (κ₂ + P.κ₁)
  obtain ⟨hφ, hφb⟩ := hψ.smul_large hU hΛ (q := fun i => i.1.2.2) zero_le_one
    fun i => by linarith
  obtain ⟨C, hC, hker⟩ := exists_family_kernel d (r₀ := P.r₀) (A := P.r₀ / 3) hP.κ₁_pos
    (le_max_left P.κ₁ P.κ₂) (by positivity) 0 (-I) 0 (fun _ : ι => 1)
    (fun i => 1 + |i.1.2.2|) (fun i η => i.1.2.2 • (height η * i.1.1 (slope η)))
    (fun _ => one_pos) (fun _ => hrr.le) hΛ (fun i => by simp)
    (by simpa only [hrr] using hφ) (by simpa only [hrr] using hφb) (fun i η _ => by simp)
  refine ⟨C, h₀, hC, hh₀, hh₁, fun f L hf h T M Λ c X hh hlt hΛξ => ?_⟩
  obtain ⟨k, hk1, hk2, hk3⟩ := hker ⟨(f, L, T / h), hf⟩ h hh
  have hval : ∀ j, periodicWave (chartPhase f) Λ (c j) T X =
      trigSum Λ (fun ξ => (∫ y, k y * cexp (-(I * (⟪y, ξ⟫ : ℝ)))) * c j ξ) X := fun j => by
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    obtain ⟨h1, h2, h3⟩ := hΛξ ξ hξ
    have h4 : ‖slope ξ‖ ≤ P.r₀ / 3 * 1 := by
      have h5 := hsmall h hh hlt
      have h6 : 0 < P.Cv + 1 := by linarith [hP.Cv_nonneg]
      rw [le_div_iff₀ h6] at h5
      have h7 := Real.rpow_nonneg hh.le P.ε
      nlinarith
    have h8 : T / h * (h * height ξ * f (slope ξ)) = T * chartPhase f ξ := by
      rw [chartPhase]
      field_simp
    beta_reduce
    rw [hk3 ξ h1 (h2.trans (le_max_right _ _)) h4, height_smul_gauss, slope_smul_gauss hh.ne',
      Real.rpow_zero, Complex.ofReal_one, one_mul, smul_eq_mul]
    simp only [h8]
    rw [mul_comm (cexp _) (c j ξ), mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp only [hval]
  have h9 := sqrt_sum_multiplier_le hh hk1 hk2 Λ c X
  have h10 : |T / h| = |T| / h := by rw [abs_div, abs_of_pos hh]
  simp only [h10] at h9
  exact h9

end ReverseSquareKnapp
