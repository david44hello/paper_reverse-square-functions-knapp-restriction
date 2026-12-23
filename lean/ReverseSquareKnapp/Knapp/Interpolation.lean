-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Basic
public import ReverseSquareKnapp.Knapp.Interpolation.PiecesNorm
public import ReverseSquareKnapp.Knapp.Interpolation.Decomposition

/-! # Real interpolation from restricted bounds, with Lorentz norms -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-- Dyadic interpolation. If the pieces `F k` satisfy geometric bounds at two exponents
`q₀ < q < q₁`, then their sum lies in `L^{q,u}` with norm at most a constant times the `ℓ^u` norm of
the coefficients. -/
theorem eLorentzNorm_le_of_pieces {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {q₀ q q₁ γ : ℝ} (hq₀ : 1 ≤ q₀) (h₀ : q₀ < q) (h₁ : q < q₁) (hγ : γ ≠ 0) {u : ℝ≥0∞}
    (hu : 1 ≤ u) :
    ∃ C : ℝ≥0, ∀ (F : ℤ → β → ℂ) (c : ℤ → ℝ≥0∞) (f : β → ℂ),
      (∀ k, AEStronglyMeasurable (F k) ν) →
      (∀ k, eLpNorm (F k) (ENNReal.ofReal q₀) ν
        ≤ c k * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * γ * (1 / q - 1 / q₀)))) →
      (∀ k, eLpNorm (F k) (ENNReal.ofReal q₁) ν
        ≤ c k * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * γ * (1 / q - 1 / q₁)))) →
      (∀ᵐ y ∂ν, ‖f y‖ₑ ≤ ∑' k, ‖F k y‖ₑ) →
      eLorentzNorm f q u ν ≤ C * seqNorm c u := by
  have hε := decayExponent_pos hq₀ h₀ h₁
  obtain ⟨W₁, hW₁⟩ := exists_tsum_geomWeight_le hε hγ
  obtain ⟨W₂, hW₂⟩ := exists_tsum_geomWeight_le hε one_ne_zero
  set W : ℝ≥0∞ := ((max W₁ W₂ : ℝ≥0) : ℝ≥0∞) with hWdef
  set D : ℝ≥0∞ := W + ENNReal.ofReal q ^ (1 / u.toReal) *
    (ENNReal.ofReal ((2 : ℝ) ^ (1 / q + decayExponent q₀ q q₁)) * W) with hD
  have hDtop : D ≠ ⊤ := by
    rw [hD, ENNReal.add_ne_top]
    exact ⟨ENNReal.coe_ne_top, ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)⟩
  refine ⟨max 1 D.toNNReal, fun F c f hmeas hleft hright hf => ?_⟩
  by_cases hc : seqNorm c u = ⊤
  · rw [hc, ENNReal.mul_top (by simp)]
    exact le_top
  have hF : HasPieceBounds ν q₀ q q₁ γ F c := ⟨hmeas, hleft, hright⟩
  have hW : ∀ s : ℝ, ∑' k : ℤ, geomWeight (decayExponent q₀ q q₁) (k * γ + s) ≤ W := fun s =>
    (hW₁ s).trans (by rw [hWdef]; exact_mod_cast le_max_left _ _)
  have hW' : ∀ s : ℝ, ∑' j : ℤ, geomWeight (decayExponent q₀ q q₁) (s + j) ≤ W := by
    intro s
    have h := hW₂ s
    simp_rw [mul_one, add_comm _ s] at h
    exact h.trans (by rw [hWdef]; exact_mod_cast le_max_right _ _)
  refine (hF.eLorentzNorm_le hq₀ h₀ h₁ ENNReal.coe_ne_top hW hW' hf hu hc).trans ?_
  gcongr
  rw [← hD, ← ENNReal.coe_toNNReal hDtop]
  exact_mod_cast le_max_right _ _

/-- Decomposition of a function by the dyadic values of its distribution function. -/
theorem exists_dyadic_decomposition {α : Type*} [MeasurableSpace α] {μ : Measure α} {a : ℝ}
    (ha : 0 < a) {u : ℝ≥0∞} (hu : 1 ≤ u) :
    ∃ C : ℝ≥0, ∀ g : α → ℂ, Measurable g → eLorentzNorm g a u μ < ⊤ →
      ∃ (B : ℤ → Set α) (H : ℤ → ℝ≥0), (∀ k, MeasurableSet (B k)) ∧
        Pairwise (Function.onFun Disjoint B) ∧ (∀ᵐ x ∂μ, g x ≠ 0 → x ∈ ⋃ k, B k) ∧
        (∀ k, ∀ x ∈ B k, ‖g x‖ₑ ≤ H k) ∧
        (∀ k, μ (B k) ≤ ENNReal.ofReal ((2 : ℝ) ^ (k : ℝ))) ∧
        seqNorm (fun k => H k * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / a))) u
          ≤ C * eLorentzNorm g a u μ := by
  obtain ⟨D, hD⟩ := seqNorm_dyadicLorentz_le (μ := μ) ha hu
  refine ⟨(twoPow (1 + 1 / a)).toNNReal * D, fun g hg hfin => ?_⟩
  have h1 : seqNorm (dyadicLorentz μ g a) u ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin.ne) (hD g)
  have h2 := seqNorm_blockHeight_le (μ := μ) g ha hu
  have h3 : ∀ k, blockHeight μ g k ≠ ⊤ := by
    intro k htop
    have h4 := (le_seqNorm (fun k => blockHeight μ g k * twoPow (k / a)) hu k).trans h2
    rw [htop, ENNReal.top_mul (twoPow_pos _).ne', top_le_iff] at h4
    exact ENNReal.mul_ne_top (twoPow_ne_top _) h1 h4
  have h5 : ∀ j : ℤ, distrib μ g (twoPow j) ≠ ⊤ := fun j =>
    distrib_twoPow_ne_top ha (ne_top_of_le_ne_top h1 (le_seqNorm _ hu j))
  refine ⟨layerBlock μ g, fun k => (blockHeight μ g k).toNNReal, measurableSet_layerBlock hg,
    pairwise_disjoint_layerBlock g, ae_mem_iUnion_layerBlock h5, fun k x hx => ?_,
    measure_layerBlock_le g, ?_⟩
  · rw [ENNReal.coe_toNNReal (h3 k)]
    exact enorm_le_blockHeight hx
  · simp_rw [ENNReal.coe_toNNReal (h3 _)]
    refine h2.trans ?_
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (twoPow_ne_top _), mul_assoc]
    gcongr
    exact hD g

/-- Off-diagonal real interpolation: restricted bounds at two points of a line of exponents give
Lorentz bounds between them. The constant depends only on the exponents and on the bound `K`. -/
theorem lorentz_of_restricted {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {a₀ a a₁ q₀ q q₁ γ : ℝ} (ha₀ : 1 ≤ a₀) (ha : 1 ≤ a)
    (ha₁ : 1 ≤ a₁) (hq₀ : 1 ≤ q₀) (h₀ : q₀ < q) (h₁ : q < q₁) (hγ : γ ≠ 0)
    (hline₀ : 1 / a₀ - 1 / a = γ * (1 / q - 1 / q₀))
    (hline₁ : 1 / a₁ - 1 / a = γ * (1 / q - 1 / q₁)) {u : ℝ≥0∞} (hu : 1 ≤ u) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (T : (α → ℂ) → β → ℂ) (g : α → ℂ), Measurable g →
      eLorentzNorm g a u μ < ⊤ →
      (∀ f : α → ℂ, AEStronglyMeasurable (T f) ν) →
      (∀ (A : Set α) (H : ℝ≥0) (f : α → ℂ), MeasurableSet A → μ A < ⊤ → Measurable f →
        (∀ x, ‖f x‖ₑ ≤ A.indicator (fun _ => (H : ℝ≥0∞)) x) →
        eLpNorm (T f) (ENNReal.ofReal q₀) ν ≤ K * H * μ A ^ (1 / a₀) ∧
          eLpNorm (T f) (ENNReal.ofReal q₁) ν ≤ K * H * μ A ^ (1 / a₁)) →
      (∀ B : ℤ → Set α, (∀ k, MeasurableSet (B k)) → Pairwise (Function.onFun Disjoint B) →
        (∀ᵐ x ∂μ, g x ≠ 0 → x ∈ ⋃ k, B k) →
        ∀ᵐ y ∂ν, ‖T g y‖ₑ ≤ ∑' k, ‖T ((B k).indicator g) y‖ₑ) →
      eLorentzNorm (T g) q u ν ≤ C * eLorentzNorm g a u μ := by
  obtain ⟨C₁, hC₁⟩ := eLorentzNorm_le_of_pieces (ν := ν) hq₀ h₀ h₁ hγ hu
  obtain ⟨C₂, hC₂⟩ := exists_dyadic_decomposition (μ := μ) (lt_of_lt_of_le one_pos ha) hu
  refine ⟨C₁ * (K * C₂), fun T g hg hfin hmeas hT hsum => ?_⟩
  obtain ⟨B, H, hB, hdisj, hcover, hH, hμB, hnorm⟩ := hC₂ g hg hfin
  have hpiece : ∀ k, eLpNorm (T ((B k).indicator g)) (ENNReal.ofReal q₀) ν
        ≤ K * H k * μ (B k) ^ (1 / a₀) ∧
      eLpNorm (T ((B k).indicator g)) (ENNReal.ofReal q₁) ν ≤ K * H k * μ (B k) ^ (1 / a₁) := by
    intro k
    refine hT (B k) (H k) _ (hB k) ((hμB k).trans_lt ENNReal.ofReal_lt_top)
      (hg.indicator (hB k)) fun x => ?_
    by_cases hx : x ∈ B k
    · simpa [hx] using hH k x hx
    · simp [hx]
  have hpow : ∀ (k : ℤ) (b r : ℝ), 1 ≤ b → 1 / b - 1 / a = γ * (1 / q - 1 / r) →
      K * H k * μ (B k) ^ (1 / b) ≤ K * (H k * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / a))) *
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * γ * (1 / q - 1 / r))) := by
    intro k b r hb hline
    have h1 : μ (B k) ^ (1 / b) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (1 / b))) := by
      rw [← ofReal_two_rpow_rpow]
      exact ENNReal.rpow_le_rpow (hμB k) (by positivity)
    refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
    rw [mul_assoc, mul_assoc, mul_assoc, ofReal_two_rpow_mul]
    congr 5
    rw [mul_assoc, ← hline]
    ring
  refine (hC₁ (fun k => T ((B k).indicator g))
    (fun k => K * (H k * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / a)))) (T g) (fun k => hmeas _)
    (fun k => (hpiece k).1.trans (hpow k a₀ q₀ ha₀ hline₀))
    (fun k => (hpiece k).2.trans (hpow k a₁ q₁ ha₁ hline₁)) (hsum B hB hdisj hcover)).trans ?_
  rw [seqNorm_const_mul _ _ hu, ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
  gcongr

end ReverseSquareKnapp
