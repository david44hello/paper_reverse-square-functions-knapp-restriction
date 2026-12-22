-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.Basic
public import ReverseSquareKnapp.Energy.Torus
public import ReverseSquareKnapp.Square.FreeFromPeriodic.Cube

/-! # The crude supremum bound and the case of `h` bounded away from zero -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-- Finiteness of the volume of the cell. -/
instance isFiniteMeasure_torusCell_crude {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) (L : ℝ) :
    IsFiniteMeasure (volume.restrict (torusCell O L)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  refine lt_of_le_of_lt (measure_mono (t := Metric.closedBall (0 : Space n) (√n * |L|)) ?_)
    (isCompact_closedBall _ _).measure_lt_top
  intro x hx
  rw [torusCell_eq_preimage] at hx
  have h := FreePer.norm_le_of_mem_cell hx
  rw [O.symm.norm_map] at h
  simpa using h

theorem continuous_squareFunction_periodicWave {n m : ℕ} (φ : Space n → ℝ)
    (Λ : Fin m → Finset (Space n)) (a : Fin m → Space n → ℂ) :
    Continuous (squareFunction fun j => periodicWave φ (Λ j) (a j) 0) :=
  FreePer.continuous_squareFunction fun j => FreePer.continuous_periodicWave_time φ (Λ j) (a j) 0

theorem periodicWave_zero_eq_trigSum {n : ℕ} (φ : Space n → ℝ) (Λ : Finset (Space n))
    (a : Space n → ℂ) : periodicWave φ Λ a 0 = trigSum Λ a := by
  funext x
  rw [FreePer.periodicWave_zero, trigSum]

/-- Parseval for the square function, as an identity of `L²` norms. -/
theorem ofReal_coeff_eq_eLpNorm_two {n m : ℕ} {L : ℝ} (hL : 0 < L) (O : Space n ≃ₗᵢ[ℝ] Space n)
    (φ : Space n → ℝ) (Λ : Fin m → Finset (Space n)) (a : Fin m → Space n → ℂ)
    (hΛ : ∀ j, ∀ ξ ∈ Λ j, ξ ∈ torusFrequencies O L) :
    ENNReal.ofReal (√(L ^ n) * √(∑ j, ∑ ξ ∈ Λ j, ‖a j ξ‖ ^ 2)) =
      eLpNorm (squareFunction fun j => periodicWave φ (Λ j) (a j) 0) 2
        (volume.restrict (torusCell O L)) := by
  set S : Space n → ℝ := squareFunction fun j => periodicWave φ (Λ j) (a j) 0 with hS
  have hSc : Continuous S := continuous_squareFunction_periodicWave φ Λ a
  have hsq : ∀ x, S x ^ 2 = ∑ j, ‖trigSum (Λ j) (a j) x‖ ^ 2 := by
    intro x
    rw [hS, squareFunction, Real.sq_sqrt (by positivity)]
    simp only [periodicWave_zero_eq_trigSum]
  have hI : ∫ x in torusCell O L, S x ^ 2 = L ^ n * ∑ j, ∑ ξ ∈ Λ j, ‖a j ξ‖ ^ 2 := by
    simp only [hsq]
    have hi : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        Integrable (fun x => ‖trigSum (Λ j) (a j) x‖ ^ 2) (volume.restrict (torusCell O L)) := fun j _ =>
      integrableOn_torusCell O hL ((continuous_trigSum (Λ j) (a j)).norm.pow 2)
    rw [integral_finsetSum _ hi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => integral_norm_sq_trigSum O hL (hΛ j) (a j)
  have h1 := FreePer.eLpNorm_rpow_eq (p := 2) two_pos
    (hSc.aestronglyMeasurable (μ := volume.restrict (torusCell O L)))
  have h2 : ∫⁻ x in torusCell O L, ‖S x‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ x in torusCell O L, S x ^ 2) := by
    have hi : Integrable (fun x => S x ^ 2) (volume.restrict (torusCell O L)) :=
      integrableOn_torusCell O hL (hSc.pow 2)
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => sq_nonneg (S x))]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
    congr 1
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [ENNReal.ofReal_ofNat, h2, hI] at h1
  have h3 : 0 ≤ ∑ j, ∑ ξ ∈ Λ j, ‖a j ξ‖ ^ 2 := by positivity
  rw [← Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← h1, ← ENNReal.rpow_mul]
  norm_num

/-- The Cauchy-Schwarz step of the supremum bound. -/
theorem norm_sum_le_card_mul_coeff {n m : ℕ} (Λ : Fin m → Finset (Space n))
    (a w : Fin m → Space n → ℂ) {B N : ℝ} (hB : 0 ≤ B) (hw : ∀ j, ∀ ξ ∈ Λ j, ‖w j ξ‖ ≤ B)
    (hN : ∀ j, ((Λ j).card : ℝ) ≤ N) (x : Space n) :
    ‖∑ j, ∑ ξ ∈ Λ j, w j ξ * a j ξ * cexp (I * (⟪x, ξ⟫ : ℝ))‖ ≤
      B * √(m * N) * √(∑ j, ∑ ξ ∈ Λ j, ‖a j ξ‖ ^ 2) := by
  have h1 : ‖∑ j, ∑ ξ ∈ Λ j, w j ξ * a j ξ * cexp (I * (⟪x, ξ⟫ : ℝ))‖ ≤
      B * ∑ j, ∑ ξ ∈ Λ j, ‖a j ξ‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ hξ => ?_)
    rw [norm_mul, norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_mul_of_nonneg_right (hw j ξ hξ) (norm_nonneg _)
  have h2 : ∑ j, ∑ ξ ∈ Λ j, ‖a j ξ‖ ≤ √(m * N) * √(∑ j, ∑ ξ ∈ Λ j, ‖a j ξ‖ ^ 2) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    have h3 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ.sigma Λ) (fun _ => (1 : ℝ))
      fun q => ‖a q.1 q.2‖
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h3
    refine h3.trans ?_
    gcongr
    rw [Finset.card_sigma]
    push_cast
    calc ∑ j, ((Λ j).card : ℝ) ≤ ∑ _j : Fin m, N := Finset.sum_le_sum fun j _ => hN j
      _ = m * N := by simp
  calc _ ≤ _ := h1
    _ ≤ B * (√(m * N) * √(∑ j, ∑ ξ ∈ Λ j, ‖a j ξ‖ ^ 2)) := by gcongr
    _ = _ := by ring

/-- The supremum of a sum of trigonometric polynomials with coefficients changed by factors of size at
most `B`, in terms of the square function in `Lᵖ` of the cell. -/
theorem exists_sup_bound {n : ℕ} (hn : 2 ≤ n) {L p : ℝ} (hL : 0 < L) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (O : Space n ≃ₗᵢ[ℝ] Space n) (m : ℕ) (Λ : Fin m → Finset (Space n))
      (a w : Fin m → Space n → ℂ) (φ : Space n → ℝ) (B ϱ : ℝ), 0 ≤ ϱ →
      (∀ j, ∀ ξ ∈ Λ j, ξ ∈ torusFrequencies O L ∧ ‖ξ‖ ≤ ϱ ∧ ‖w j ξ‖ ≤ B) → ∀ x,
      ‖∑ j, ∑ ξ ∈ Λ j, w j ξ * a j ξ * cexp (I * (⟪x, ξ⟫ : ℝ))‖ₑ ≤
        ENNReal.ofReal (C * B * √m * (1 + L * ϱ) ^ n) *
          eLpNorm (squareFunction fun j => periodicWave φ (Λ j) (a j) 0) (ENNReal.ofReal p)
            (volume.restrict (torusCell O L)) := by
  obtain ⟨C₀, hC₀, hcard⟩ := exists_card_le n
  have hp0 : 0 < p := by linarith
  set v : ℝ := (L ^ n) ^ (1 / 2 - 1 / p) with hv
  have hv0 : 0 < v := by positivity
  have hs0 : 0 < √(L ^ n) := by positivity
  refine ⟨√C₀ * (√(L ^ n))⁻¹ * v, by positivity, ?_⟩
  intro O m Λ a w φ B ϱ hϱ hΛ x
  by_cases hem : ∀ j, Λ j = ∅
  · simp [hem]
  push Not at hem
  obtain ⟨j₀, ξ₀, hξ₀⟩ := hem
  have hB : 0 ≤ B := (norm_nonneg _).trans (hΛ j₀ ξ₀ hξ₀).2.2
  set S : Space n → ℝ := squareFunction fun j => periodicWave φ (Λ j) (a j) 0 with hS
  have hSc : Continuous S := continuous_squareFunction_periodicWave φ Λ a
  set T : ℝ := √(∑ j, ∑ ξ ∈ Λ j, ‖a j ξ‖ ^ 2) with hT
  have hLϱ : 0 ≤ L * ϱ := by positivity
  have h1 := norm_sum_le_card_mul_coeff Λ a w hB (fun j ξ hξ => (hΛ j ξ hξ).2.2)
    (fun j => hcard O L ϱ (Λ j) hL hϱ fun ξ hξ => ⟨(hΛ j ξ hξ).1, (hΛ j ξ hξ).2.1⟩) x
  have h2 : ENNReal.ofReal (√(L ^ n) * T) ≤
      eLpNorm S (ENNReal.ofReal p) (volume.restrict (torusCell O L)) * ENNReal.ofReal v := by
    rw [ofReal_coeff_eq_eLpNorm_two hL O φ Λ a fun j ξ hξ => (hΛ j ξ hξ).1]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := ENNReal.ofReal p) ?_
      hSc.aestronglyMeasurable).trans (le_of_eq ?_)
    · rw [← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal hp
    · rw [Measure.restrict_apply_univ, volume_torusCell O hL, ENNReal.toReal_ofReal hp0.le,
        ENNReal.ofReal_rpow_of_pos (by positivity)]
      norm_num [hv, hS]
  have h3 : √(m * (C₀ * (1 + L * ϱ) ^ n)) ≤ √C₀ * √m * (1 + L * ϱ) ^ n := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, mul_pow, Real.sq_sqrt hC₀.le,
      Real.sq_sqrt (Nat.cast_nonneg m)]
    have h4 : 1 ≤ (1 + L * ϱ) ^ n := one_le_pow₀ (by linarith)
    have h5 : (1 + L * ϱ) ^ n ≤ ((1 + L * ϱ) ^ n) ^ 2 := le_self_pow₀ h4 two_ne_zero
    calc (m : ℝ) * (C₀ * (1 + L * ϱ) ^ n) = C₀ * m * (1 + L * ϱ) ^ n := by ring
      _ ≤ _ := by gcongr
  rw [← ofReal_norm]
  calc ENNReal.ofReal _ ≤ ENNReal.ofReal
        (√C₀ * (√(L ^ n))⁻¹ * B * √m * (1 + L * ϱ) ^ n * (√(L ^ n) * T)) := by
        refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
        have h6 : √C₀ * (√(L ^ n))⁻¹ * B * √m * (1 + L * ϱ) ^ n * (√(L ^ n) * T) =
            B * (√C₀ * √m * (1 + L * ϱ) ^ n) * T := by
          field_simp
        rw [h6]
        gcongr
    _ = ENNReal.ofReal (√C₀ * (√(L ^ n))⁻¹ * B * √m * (1 + L * ϱ) ^ n) *
          ENNReal.ofReal (√(L ^ n) * T) := ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (√C₀ * (√(L ^ n))⁻¹ * B * √m * (1 + L * ϱ) ^ n) *
          (eLpNorm S (ENNReal.ofReal p) (volume.restrict (torusCell O L)) * ENNReal.ofReal v) := by
        gcongr
    _ = ENNReal.ofReal (√C₀ * (√(L ^ n))⁻¹ * B * √m * (1 + L * ϱ) ^ n) * ENNReal.ofReal v *
          eLpNorm S (ENNReal.ofReal p) (volume.restrict (torusCell O L)) := by ring
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

theorem two_le_critical {n : ℕ} (hn : 2 ≤ n) : (2 : ℝ) ≤ 2 * n / (n - 1) := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The number of caps is at most `C (1 + 1 / (c √h))ⁿ`. -/
theorem exists_card_caps_le (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {K : Set (Space n)},
    (∀ θ ∈ K, ‖θ‖ = 1) → ∀ (m : ℕ) (θ : Fin m → Space n) (ϱ : ℝ), 0 < ϱ →
      IsSeparatedFamily K ϱ θ → (m : ℝ) ≤ C * (1 + 1 / ϱ) ^ n := by
  obtain ⟨C, hC, H⟩ := exists_card_separated_le n
  refine ⟨C, hC, fun {K} hK m θ ϱ hϱ hθ => ?_⟩
  have h := H m θ Finset.univ 0 ϱ 1 hϱ zero_le_one hθ.separated fun i _ => by
    rw [sub_zero, hK _ (hθ.mem i)]
  simpa using h

theorem sum_periodicWave_eq {n m : ℕ} (φ : Space n → ℝ) (Λ : Fin m → Finset (Space n))
    (a : Fin m → Space n → ℂ) (t : ℝ) (x : Space n) :
    ∑ j, periodicWave φ (Λ j) (a j) t x =
      ∑ j, ∑ ξ ∈ Λ j, cexp ((-(t * φ ξ) : ℝ) * I) * a j ξ * cexp (I * (⟪x, ξ⟫ : ℝ)) := by
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ξ _ => ?_
  have h : cexp (I * (⟪x, ξ⟫ - t * φ ξ : ℝ)) =
      cexp ((-(t * φ ξ) : ℝ) * I) * cexp (I * (⟪x, ξ⟫ : ℝ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h]
  ring

theorem continuous_sum_periodicWave {n m : ℕ} (φ : Space n → ℝ) (Λ : Fin m → Finset (Space n))
    (a : Fin m → Space n → ℂ) :
    Continuous fun z : Space n × ℝ => ∑ j, periodicWave φ (Λ j) (a j) z.2 z.1 :=
  continuous_finsetSum _ fun j _ => FreePer.continuous_periodicWave φ (Λ j) (a j)

theorem measure_cell_prod_univ {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) {L : ℝ} (hL : 0 < L) :
    ((volume.restrict (torusCell O L)).prod (volume.restrict (Icc (-1 : ℝ) 1))) univ =
      ENNReal.ofReal (L ^ n) * 2 := by
  rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
    Measure.restrict_apply_univ, volume_torusCell O hL, Real.volume_Icc]
  norm_num

/-- The estimate without loss for `h₁ ≤ h < 1`. -/
theorem exists_large_h {n : ℕ} (hn : 2 ≤ n) (φ : Space n → ℝ) {K : Set (Space n)}
    (hK : ∀ θ ∈ K, ‖θ‖ = 1) {c C₁ L h₁ : ℝ} (hc : 0 < c) (hL : 0 < L) (hh₁ : 0 < h₁) :
    ∃ A : ℝ≥0, ∀ h : ℝ, h₁ ≤ h → h < 1 → ∀ (O : Space n ≃ₗᵢ[ℝ] Space n) (m : ℕ)
      (θ : Fin m → Space n) (Λ : Fin m → Finset (Space n)) (a : Fin m → Space n → ℂ),
      IsSeparatedFamily K (c * √h) θ →
      (∀ j, ∀ ξ ∈ Λ j, h * ‖ξ‖ ≤ C₁ ∧ ξ ∈ torusFrequencies O L) →
      eLpNorm (fun z : Space n × ℝ => ∑ j, periodicWave φ (Λ j) (a j) z.2 z.1)
          (ENNReal.ofReal (2 * n / (n - 1)))
          ((volume.restrict (torusCell O L)).prod (volume.restrict (Icc (-1) 1)))
        ≤ A * eLpNorm (squareFunction fun j => periodicWave φ (Λ j) (a j) 0)
            (ENNReal.ofReal (2 * n / (n - 1))) (volume.restrict (torusCell O L)) := by
  have hp := two_le_critical hn
  set p : ℝ := 2 * n / (n - 1) with hpdef
  obtain ⟨C, hC, hsup⟩ := exists_sup_bound hn hL hp
  obtain ⟨C', hC', hcaps⟩ := exists_card_caps_le n
  set M : ℝ := C' * (1 + 1 / (c * √h₁)) ^ n with hM
  set D : ℝ := C * 1 * √M * (1 + L * (|C₁| / h₁)) ^ n with hD
  set V : ℝ≥0∞ := (ENNReal.ofReal (L ^ n) * 2) ^ p⁻¹ with hV
  have hp0 : 0 < p := by linarith
  have hVt : V ≠ ⊤ := by finiteness
  refine ⟨(ENNReal.ofReal D * V).toNNReal, ?_⟩
  intro h hh hh1 O m θ Λ a hθ hΛ
  have hh0 : 0 < h := hh₁.trans_le hh
  set Q : ℝ≥0∞ := eLpNorm (squareFunction fun j => periodicWave φ (Λ j) (a j) 0)
    (ENNReal.ofReal p) (volume.restrict (torusCell O L)) with hQ
  have hm : (m : ℝ) ≤ M := by
    refine (hcaps hK m θ (c * √h) (by positivity) hθ).trans ?_
    rw [hM]
    gcongr
  have hb : ∀ z : Space n × ℝ, ‖∑ j, periodicWave φ (Λ j) (a j) z.2 z.1‖ₑ ≤
      ENNReal.ofReal D * Q := by
    intro z
    rw [sum_periodicWave_eq]
    refine (hsup O m Λ a (fun j ξ => cexp ((-(z.2 * φ ξ) : ℝ) * I)) φ 1 (|C₁| / h₁)
      (by positivity) (fun j ξ hξ => ⟨(hΛ j ξ hξ).2, ?_, ?_⟩) z.1).trans ?_
    · rw [le_div_iff₀ hh₁]
      calc ‖ξ‖ * h₁ ≤ ‖ξ‖ * h := by gcongr
        _ = h * ‖ξ‖ := mul_comm _ _
        _ ≤ C₁ := (hΛ j ξ hξ).1
        _ ≤ |C₁| := le_abs_self _
    · rw [Complex.norm_exp_ofReal_mul_I]
    · rw [hD]
      gcongr
  refine (eLpNorm_le_of_ae_enorm_bound
    (continuous_sum_periodicWave φ Λ a).aestronglyMeasurable
    (Eventually.of_forall hb)).trans (le_of_eq ?_)
  rw [measure_cell_prod_univ O hL, ENNReal.toReal_ofReal hp0.le,
    ENNReal.coe_toNNReal (by finiteness), smul_eq_mul]
  ring

end ReverseSquareKnapp
