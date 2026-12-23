-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.FreeFromPeriodic.Poisson

/-! # The error between a function and the periodization of its cutoff, seen through the kernel -/

@[expose] public section

namespace ReverseSquareKnapp.FreePer

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {n : ℕ}

theorem norm_lat_ge {L : ℝ} (hL : 0 < L) {k : Fin n → ℤ} (hk : k ≠ 0) : L ≤ ‖lat L k‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  refine le_trans ?_ (PiLp.norm_apply_le (lat L k) i)
  rw [lat_apply, norm_mul, Real.norm_eq_abs, abs_of_pos hL]
  refine le_mul_of_one_le_right hL.le ?_
  have h1 : (1 : ℤ) ≤ |k i| := Int.one_le_abs hi
  rw [Real.norm_eq_abs]
  exact_mod_cast h1

/-- Kernel times cutoff error, pointwise. -/
theorem exists_pointwise_bound {κ : ℝ → ℝ → Space n → ℂ} {χ : ℝ → Space n → ℂ} {D R L : ℝ}
    (hκ1 : ∃ C : ℝ, ∀ h : ℝ, 0 < h → ∀ (t : ℝ) (X : Space n), ‖κ h t X‖ ≤ C * h⁻¹ ^ n)
    (hκ2 : ∀ A : ℕ, ∃ C : ℝ, ∀ h : ℝ, 0 < h → h < 1 → ∀ t : ℝ, |t| ≤ 1 → ∀ X : Space n,
      D ≤ ‖X‖ → ‖κ h t X‖ ≤ C * h ^ A * wtr X)
    (hχ1 : ∃ C : ℝ, ∀ h : ℝ, 0 < h → h < 1 → ∀ x, ‖χ h x‖ ≤ C * wtr x)
    (hχ2 : ∀ A : ℕ, ∃ C : ℝ, ∀ h : ℝ, 0 < h → h < 1 → ∀ x, ‖x‖ ≤ R → ‖1 - χ h x‖ ≤ C * h ^ A)
    (hχ3 : ∀ A : ℕ, ∃ C : ℝ, ∀ h : ℝ, 0 < h → h < 1 → ∀ x, 4 * R ≤ ‖x‖ →
      ‖χ h x‖ ≤ C * h ^ A * wtr x)
    (hR0 : 0 < R) (hR : √n + D ≤ R) (hL : 5 * R ≤ L) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h < 1 → ∀ t : ℝ, |t| ≤ 1 → ∀ x ∈ cell n 1, ∀ y : Space n,
      ‖κ h t (x - y)‖ * ‖1 - χ h y‖ ≤ C * h ^ A * wtr y ∧
      ∀ k : Fin n → ℤ, k ≠ 0 → ‖κ h t (x - y)‖ * ‖χ h (y + lat L k)‖ ≤
        C * h ^ A * wtr y * wtr (y + lat L k) := by
  obtain ⟨C₁, hC₁⟩ := hκ1
  obtain ⟨C₂, hC₂⟩ := hκ2 A
  obtain ⟨C₃, hC₃⟩ := hχ1
  obtain ⟨C₄, hC₄⟩ := hχ2 (A + n)
  obtain ⟨C₅, hC₅⟩ := hχ3 (A + n)
  have hL0 : 0 < L := by linarith
  set M : ℝ := (1 + R) ^ (n + 1) with hM
  set M' : ℝ := (1 + √n) ^ (n + 1) with hM'
  have hM0 : 0 ≤ M := by positivity
  have hM0' : 0 ≤ M' := by positivity
  refine ⟨|C₁| * M * (|C₄| + |C₅|) + |C₂| * M' * (1 + |C₃|), by positivity,
    fun h hh hh1 t ht x hx y => ?_⟩
  have hxn : ‖x‖ ≤ √n := by simpa using norm_le_of_mem_cell hx
  have hw := (wtr_pos y).le
  have hhA : 0 ≤ h ^ A := by positivity
  rcases le_total ‖y‖ R with hy | hy
  · -- near region
    have h1 : ‖κ h t (x - y)‖ ≤ |C₁| * h⁻¹ ^ n :=
      (hC₁ h hh t _).trans (by gcongr; exact le_abs_self _)
    have h2 : 1 ≤ M * wtr y := one_le_mul_wtr hy
    have hpow : h⁻¹ ^ n * h ^ (A + n) = h ^ A := by
      rw [pow_add, inv_pow]
      field_simp
    have key : ∀ c v : ℝ, 0 ≤ c → 0 ≤ v → |C₁| * h⁻¹ ^ n * (c * h ^ (A + n) * v) ≤
        |C₁| * M * c * (h ^ A * wtr y * v) := by
      intro c v hc hv
      calc |C₁| * h⁻¹ ^ n * (c * h ^ (A + n) * v)
          = |C₁| * c * (h⁻¹ ^ n * h ^ (A + n)) * v * 1 := by ring
        _ ≤ |C₁| * c * (h⁻¹ ^ n * h ^ (A + n)) * v * (M * wtr y) := by gcongr
        _ = _ := by rw [hpow]; ring
    constructor
    · have h3 : ‖1 - χ h y‖ ≤ |C₄| * h ^ (A + n) * 1 := by
        rw [mul_one]
        exact (hC₄ h hh hh1 y hy).trans (by gcongr; exact le_abs_self _)
      calc ‖κ h t (x - y)‖ * ‖1 - χ h y‖ ≤ |C₁| * h⁻¹ ^ n * (|C₄| * h ^ (A + n) * 1) := by gcongr
        _ ≤ |C₁| * M * |C₄| * (h ^ A * wtr y * 1) := key _ _ (abs_nonneg _) zero_le_one
        _ ≤ (|C₁| * M * (|C₄| + |C₅|) + |C₂| * M' * (1 + |C₃|)) * (h ^ A * wtr y * 1) := by
            gcongr
            have : 0 ≤ |C₁| * M * |C₅| := by positivity
            have : 0 ≤ |C₂| * M' * (1 + |C₃|) := by positivity
            linarith
        _ = _ := by ring
    · intro k hk
      have h4 : 4 * R ≤ ‖y + lat L k‖ := by
        have h5 := norm_lat_ge hL0 hk
        have h6 := norm_sub_norm_le (lat L k) (-y)
        rw [norm_neg, sub_neg_eq_add, add_comm (lat L k)] at h6
        linarith
      have hw2 := (wtr_pos (y + lat L k)).le
      have h3 : ‖χ h (y + lat L k)‖ ≤ |C₅| * h ^ (A + n) * wtr (y + lat L k) :=
        (hC₅ h hh hh1 _ h4).trans (by gcongr; exact le_abs_self _)
      calc ‖κ h t (x - y)‖ * ‖χ h (y + lat L k)‖
          ≤ |C₁| * h⁻¹ ^ n * (|C₅| * h ^ (A + n) * wtr (y + lat L k)) := by gcongr
        _ ≤ |C₁| * M * |C₅| * (h ^ A * wtr y * wtr (y + lat L k)) := key _ _ (abs_nonneg _) hw2
        _ ≤ (|C₁| * M * (|C₄| + |C₅|) + |C₂| * M' * (1 + |C₃|)) *
              (h ^ A * wtr y * wtr (y + lat L k)) := by
            gcongr
            have : 0 ≤ |C₁| * M * |C₄| := by positivity
            have : 0 ≤ |C₂| * M' * (1 + |C₃|) := by positivity
            linarith
        _ = _ := by ring
  · -- far region
    have h1 : D ≤ ‖x - y‖ := by
      have := norm_sub_norm_le y x
      rw [norm_sub_rev] at this
      linarith
    have h2 : wtr (x - y) ≤ M' * wtr y := by
      have h3 := wtr_le_mul (x - y) (-x)
      rw [norm_neg, sub_add_eq_add_sub, add_neg_cancel, zero_sub, wtr_neg] at h3
      refine h3.trans ?_
      rw [hM']
      gcongr
    have h4 : ‖κ h t (x - y)‖ ≤ |C₂| * h ^ A * (M' * wtr y) := by
      refine (hC₂ h hh hh1 t ht _ h1).trans ?_
      have := (wtr_pos (x - y)).le
      gcongr
      exact le_abs_self _
    have h5 : ∀ z, ‖χ h z‖ ≤ |C₃| * wtr z := fun z => (hC₃ h hh hh1 z).trans (by
      have := (wtr_pos z).le
      gcongr
      exact le_abs_self _)
    have key : ∀ c v : ℝ, 0 ≤ c → c ≤ 1 + |C₃| → 0 ≤ v →
        |C₂| * h ^ A * (M' * wtr y) * (c * v) ≤
        (|C₁| * M * (|C₄| + |C₅|) + |C₂| * M' * (1 + |C₃|)) * h ^ A * wtr y * v := by
      intro c v hc hc1 hv
      calc |C₂| * h ^ A * (M' * wtr y) * (c * v)
          ≤ |C₂| * h ^ A * (M' * wtr y) * ((1 + |C₃|) * v) := by gcongr
        _ = |C₂| * M' * (1 + |C₃|) * (h ^ A * wtr y * v) := by ring
        _ ≤ (|C₁| * M * (|C₄| + |C₅|) + |C₂| * M' * (1 + |C₃|)) * (h ^ A * wtr y * v) := by
            gcongr
            have : 0 ≤ |C₁| * M * (|C₄| + |C₅|) := by positivity
            linarith
        _ = _ := by ring
    constructor
    · have h6 : ‖1 - χ h y‖ ≤ (1 + |C₃|) * 1 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, mul_one]
        gcongr
        refine (h5 y).trans (mul_le_of_le_one_right (abs_nonneg _) (wtr_le_one y))
      calc ‖κ h t (x - y)‖ * ‖1 - χ h y‖
          ≤ |C₂| * h ^ A * (M' * wtr y) * ((1 + |C₃|) * 1) := by gcongr
        _ ≤ _ := key _ _ (by positivity) le_rfl zero_le_one
        _ = _ := by ring
    · intro k _
      have hw2 := (wtr_pos (y + lat L k)).le
      calc ‖κ h t (x - y)‖ * ‖χ h (y + lat L k)‖
          ≤ |C₂| * h ^ A * (M' * wtr y) * (|C₃| * wtr (y + lat L k)) := by
            gcongr
            exact h5 _
        _ ≤ _ := key _ _ (abs_nonneg _) (by linarith) hw2

/-- The integrated error bound. -/
theorem exists_error_bound {κ : ℝ → ℝ → Space n → ℂ} {χ : ℝ → Space n → ℂ} {D R L : ℝ}
    (hκ1 : ∃ C : ℝ, ∀ h : ℝ, 0 < h → ∀ (t : ℝ) (X : Space n), ‖κ h t X‖ ≤ C * h⁻¹ ^ n)
    (hκ2 : ∀ A : ℕ, ∃ C : ℝ, ∀ h : ℝ, 0 < h → h < 1 → ∀ t : ℝ, |t| ≤ 1 → ∀ X : Space n,
      D ≤ ‖X‖ → ‖κ h t X‖ ≤ C * h ^ A * wtr X)
    (hχ1 : ∃ C : ℝ, ∀ h : ℝ, 0 < h → h < 1 → ∀ x, ‖χ h x‖ ≤ C * wtr x)
    (hχ2 : ∀ A : ℕ, ∃ C : ℝ, ∀ h : ℝ, 0 < h → h < 1 → ∀ x, ‖x‖ ≤ R → ‖1 - χ h x‖ ≤ C * h ^ A)
    (hχ3 : ∀ A : ℕ, ∃ C : ℝ, ∀ h : ℝ, 0 < h → h < 1 → ∀ x, 4 * R ≤ ‖x‖ →
      ‖χ h x‖ ≤ C * h ^ A * wtr x)
    (hR0 : 0 < R) (hR : √n + D ≤ R) (hL : 5 * R ≤ L) (A : ℕ) :
    ∃ C : ℝ≥0, ∀ h : ℝ, 0 < h → h < 1 → ∀ t : ℝ, |t| ≤ 1 → ∀ x ∈ cell n 1,
      ∀ g : Space n → ℂ, Continuous g → (∃ B, ∀ y, ‖g y‖ ≤ B) →
        ∫⁻ y, ‖κ h t (x - y) * (g y - per L (fun y => χ h y * g y) y)‖ₑ ≤
          C * ENNReal.ofReal (h ^ A) * ∫⁻ y, wt y * ‖g y‖ₑ := by
  have hL0 : 0 < L := by linarith
  obtain ⟨C, hC0, hC⟩ := exists_pointwise_bound hκ1 hκ2 hχ1 hχ2 hχ3 hR0 hR hL A
  obtain ⟨C', hC'⟩ := exists_tsum_lintegral_wt_le (n := n) hL0
  refine ⟨C.toNNReal * (1 + C'), fun h hh hh1 t ht x hx g hg ⟨B, hB⟩ => ?_⟩
  obtain ⟨C₃, hC₃⟩ := hχ1
  have hhA : 0 ≤ h ^ A := by positivity
  have hsum : ∀ y, Summable fun k : Fin n → ℤ => χ h (y + lat L k) * g (y + lat L k) := by
    refine summable_per hL0 (G := fun y => χ h y * g y) (C := C₃ * B) fun z => ?_
    have h1 := hC₃ h hh hh1 z
    have h2 := (norm_nonneg _).trans (hB z)
    rw [norm_mul]
    calc ‖χ h z‖ * ‖g z‖ ≤ C₃ * wtr z * B := by
          gcongr
          · exact (norm_nonneg _).trans h1
          · exact hB z
      _ = _ := by ring
  set F : Space n → ℝ≥0∞ := fun y => wt y * ‖g y‖ₑ with hF
  have hFm : Measurable F := measurable_wt.mul hg.enorm.measurable
  have hpt : ∀ y, ‖κ h t (x - y) * (g y - per L (fun y => χ h y * g y) y)‖ₑ ≤
      ENNReal.ofReal (C * h ^ A) * (F y + ∑' k : Fin n → ℤ, wt y * F (y + lat L k)) := by
    intro y
    obtain ⟨h1, h2⟩ := hC h hh hh1 t ht x hx y
    have h3 : g y - per L (fun y => χ h y * g y) y = (1 - χ h y) * g y -
        ∑' k : Fin n → ℤ, if k = 0 then 0 else χ h (y + lat L k) * g (y + lat L k) := by
      rw [per, (hsum y).tsum_eq_add_tsum_ite 0, lat_zero, add_zero]
      ring
    rw [h3, enorm_mul]
    have h4 : ‖κ h t (x - y)‖ₑ * ‖(1 - χ h y) * g y‖ₑ ≤ ENNReal.ofReal (C * h ^ A) * F y := by
      rw [enorm_mul, ← mul_assoc, ← enorm_mul, hF]
      simp only
      rw [← mul_assoc]
      gcongr
      rw [wt, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm, norm_mul]
      exact ENNReal.ofReal_le_ofReal h1
    have h5 : ‖κ h t (x - y)‖ₑ * ‖∑' k : Fin n → ℤ,
        if k = 0 then 0 else χ h (y + lat L k) * g (y + lat L k)‖ₑ ≤
        ENNReal.ofReal (C * h ^ A) * ∑' k : Fin n → ℤ, wt y * F (y + lat L k) := by
      refine (mul_le_mul_right enorm_tsum_le_tsum_enorm _).trans ?_
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun k => ?_
      by_cases hk : k = 0
      · simp [hk]
      · rw [ite_eq_right hk, enorm_mul, ← mul_assoc, ← enorm_mul, hF]
        simp only
        rw [← mul_assoc, ← mul_assoc]
        gcongr
        have hw := (wtr_pos y).le
        rw [wt, wt, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ofReal_norm, norm_mul]
        exact ENNReal.ofReal_le_ofReal (h2 k hk)
    calc _ ≤ ‖κ h t (x - y)‖ₑ * (‖(1 - χ h y) * g y‖ₑ + ‖∑' k : Fin n → ℤ,
          if k = 0 then 0 else χ h (y + lat L k) * g (y + lat L k)‖ₑ) := by
          gcongr
          exact enorm_sub_le
      _ ≤ _ := by
          rw [mul_add, mul_add]
          exact add_le_add h4 h5
  have hmk : ∀ k : Fin n → ℤ, Measurable fun y => wt y * F (y + lat L k) := fun k =>
    measurable_wt.mul (hFm.comp (measurable_id.add_const _))
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (C * h ^ A) *
        (F y + ∑' k : Fin n → ℤ, wt y * F (y + lat L k)) := lintegral_mono hpt
    _ = ENNReal.ofReal (C * h ^ A) * ((∫⁻ y, F y) +
          ∑' k : Fin n → ℤ, ∫⁻ y, wt y * F (y + lat L k)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hFm,
          lintegral_tsum fun k => (hmk k).aemeasurable]
    _ ≤ ENNReal.ofReal (C * h ^ A) * ((∫⁻ y, F y) + C' * ∫⁻ y, F y) := by
        gcongr
        exact hC' F hFm
    _ = _ := by
        rw [ENNReal.ofReal_mul hC0, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one,
          show (C.toNNReal : ℝ≥0∞) = ENNReal.ofReal C from rfl]
        ring

/-! ### The square function of the periodized data -/

theorem squareFunction_eq_norm {α : Type*} {m : ℕ} (f : Fin m → α → ℂ) (x : α) :
    squareFunction f x = ‖(WithLp.toLp 2 fun j => f j x : EuclideanSpace ℂ (Fin m))‖ := by
  rw [squareFunction, EuclideanSpace.norm_eq]

theorem continuous_squareFunction {m : ℕ} {f : Fin m → Space n → ℂ} (hf : ∀ j, Continuous (f j)) :
    Continuous (squareFunction f) := by
  unfold squareFunction
  fun_prop

theorem norm_le_squareFunction {α : Type*} {m : ℕ} (f : Fin m → α → ℂ) (x : α) (j : Fin m) :
    ‖f j x‖ ≤ squareFunction f x := by
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun j => ‖f j x‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ j)

theorem enorm_le_squareFunction {α : Type*} {m : ℕ} (f : Fin m → α → ℂ) (x : α) (j : Fin m) :
    ‖f j x‖ₑ ≤ ‖squareFunction f x‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((norm_le_squareFunction f x j).trans ?_)
  exact le_abs_self _

theorem enorm_squareFunction_per_le {L : ℝ} {m : ℕ} {χ : Space n → ℂ} {g : Fin m → Space n → ℂ}
    (y : Space n) (hsum : ∀ j, Summable fun k : Fin n → ℤ => χ (y + lat L k) * g j (y + lat L k)) :
    ‖squareFunction (fun j => per L fun y => χ y * g j y) y‖ₑ ≤
      ∑' k : Fin n → ℤ, ‖χ (y + lat L k)‖ₑ * ‖squareFunction g (y + lat L k)‖ₑ := by
  set v : (Fin n → ℤ) → EuclideanSpace ℂ (Fin m) := fun k =>
    χ (y + lat L k) • WithLp.toLp 2 fun j => g j (y + lat L k) with hv
  have h1 : HasSum v (WithLp.toLp 2 fun j => per L (fun y => χ y * g j y) y) := by
    have h2 : HasSum (fun k => WithLp.ofLp (v k)) fun j => per L (fun y => χ y * g j y) y :=
      Pi.hasSum.2 fun j => (hsum j).hasSum
    exact ((PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin m => ℂ).symm :
      (Fin m → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin m)).hasSum h2
  have h3 : ∀ k, ‖v k‖ₑ = ‖χ (y + lat L k)‖ₑ * ‖squareFunction g (y + lat L k)‖ₑ := by
    intro k
    rw [hv, squareFunction_eq_norm, enorm_norm]
    exact enorm_smul _ _
  rw [squareFunction_eq_norm, enorm_norm, ← h1.tsum_eq]
  refine enorm_tsum_le_tsum_enorm.trans_eq (tsum_congr h3)

/-- The periodized data on one cell are controlled by the weighted data on the whole space. -/
theorem exists_lintegral_per_le {χ : ℝ → Space n → ℂ} {L : ℝ} (hL : 0 < L)
    (hχ1 : ∃ C : ℝ, ∀ h : ℝ, 0 < h → h < 1 → ∀ x, ‖χ h x‖ ≤ C * wtr x) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ h : ℝ, 0 < h → h < 1 → ∀ (m : ℕ) (g : Fin m → Space n → ℂ),
      (∀ j, Continuous (g j)) → (∀ j, ∃ B, ∀ y, ‖g j y‖ ≤ B) →
      ∫⁻ y in cell n L, ‖squareFunction (fun j => per L fun y => χ h y * g j y) y‖ₑ ^ p ≤
        C * ∫⁻ y, wt y * ‖squareFunction g y‖ₑ ^ p := by
  obtain ⟨C₃, hC₃⟩ := hχ1
  obtain ⟨C', hC'⟩ := exists_tsum_wt_le (n := n) hL
  have hp0 : 0 < p := by linarith
  have hC3 : ∀ h : ℝ, 0 < h → h < 1 → ∀ x, ‖χ h x‖ₑ ≤ ENNReal.ofReal C₃ * wt x := by
    intro h hh hh1 x
    rw [wt, ← ENNReal.ofReal_mul' (wtr_pos x).le, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC₃ h hh hh1 x)
  refine ⟨C₃.toNNReal ^ p * C' ^ (p - 1), fun h hh hh1 m g hg hB => ?_⟩
  have hsum : ∀ y j, Summable fun k : Fin n → ℤ => χ h (y + lat L k) * g j (y + lat L k) := by
    intro y j
    obtain ⟨B, hB⟩ := hB j
    refine summable_per hL (G := fun y => χ h y * g j y) (C := C₃ * B) (fun z => ?_) y
    have h1 := hC₃ h hh hh1 z
    rw [norm_mul]
    calc ‖χ h z‖ * ‖g j z‖ ≤ C₃ * wtr z * B := by
          gcongr
          · exact (norm_nonneg _).trans h1
          · exact hB z
      _ = _ := by ring
  set S : Space n → ℝ≥0∞ := fun y => ‖squareFunction g y‖ₑ with hS
  have hSm : Measurable S := (continuous_squareFunction hg).enorm.measurable
  have hpt : ∀ y, ‖squareFunction (fun j => per L fun y => χ h y * g j y) y‖ₑ ^ p ≤
      ENNReal.ofReal C₃ ^ p * (C' : ℝ≥0∞) ^ (p - 1) *
        ∑' k : Fin n → ℤ, wt (y + lat L k) * S (y + lat L k) ^ p := by
    intro y
    calc _ ≤ (ENNReal.ofReal C₃ * ∑' k : Fin n → ℤ, wt (y + lat L k) * S (y + lat L k)) ^ p := by
          gcongr
          refine (enorm_squareFunction_per_le y (hsum y)).trans ?_
          rw [← ENNReal.tsum_mul_left]
          refine ENNReal.tsum_le_tsum fun k => ?_
          rw [← mul_assoc]
          gcongr
          exact hC3 h hh hh1 _
      _ ≤ ENNReal.ofReal C₃ ^ p * ((∑' k : Fin n → ℤ, wt (y + lat L k)) ^ (p - 1) *
            ∑' k : Fin n → ℤ, wt (y + lat L k) * S (y + lat L k) ^ p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
          gcongr
          exact tsum_weight_rpow_le hp _ _
      _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul' le_rfl (mul_le_mul'
            (ENNReal.rpow_le_rpow (hC' y) (by linarith)) le_rfl)
  have hcoe : ENNReal.ofReal C₃ ^ p * (C' : ℝ≥0∞) ^ (p - 1) =
      ((C₃.toNNReal ^ p * C' ^ (p - 1) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hp0.le,
      ENNReal.coe_rpow_of_nonneg _ (by linarith : 0 ≤ p - 1)]
    rfl
  rw [← hcoe]
  refine (setLIntegral_mono' (measurableSet_cell L) fun y _ => hpt y).trans ?_
  rw [lintegral_const_mul' _ _ (by rw [hcoe]; exact ENNReal.coe_ne_top)]
  refine mul_le_mul' le_rfl ?_
  have hm : ∀ k : Fin n → ℤ, AEMeasurable (fun y => wt (y + lat L k) * S (y + lat L k) ^ p)
      (volume.restrict (cell n L)) := fun k =>
    ((measurable_wt.mul (hSm.pow_const p)).comp (measurable_id.add_const _)).aemeasurable
  rw [lintegral_tsum hm]
  exact (tsum_lintegral_cell hL fun y => wt y * S y ^ p).le

end ReverseSquareKnapp.FreePer
