-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Crude

/-! # A small change of the phase, and removal of the empty caps -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {n : ℕ}

theorem norm_cexp_sub_cexp_le_local (s t : ℝ) :
    ‖cexp ((s : ℝ) * I) - cexp ((t : ℝ) * I)‖ ≤ |s - t| := by
  have h1 : cexp ((s : ℝ) * I) - cexp ((t : ℝ) * I) =
      cexp ((t : ℝ) * I) * (cexp (I * ((s - t : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The number of caps is at most polynomial in `1 / h`. -/
theorem exists_card_caps_le_pow (n : ℕ) {c : ℝ} (hc : 0 < c) : ∃ M : ℝ, 0 < M ∧
    ∀ {K : Set (Space n)}, (∀ θ ∈ K, ‖θ‖ = 1) → ∀ h : ℝ, 0 < h → h < 1 →
      ∀ (m : ℕ) (θ : Fin m → Space n), IsSeparatedFamily K (c * √h) θ →
        (m : ℝ) ≤ M * h⁻¹ ^ n := by
  obtain ⟨C, hC, H⟩ := exists_card_caps_le n
  refine ⟨C * (1 + 1 / c) ^ n, by positivity, fun {K} hK h hh hh1 m θ hθ => ?_⟩
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have h1 : h ≤ √h := by
    rw [Real.le_sqrt hh.le hh.le]
    nlinarith
  refine (H hK m θ _ (by positivity) hθ).trans ?_
  rw [mul_assoc, ← mul_pow]
  gcongr
  have h2 : 1 / (c * √h) ≤ 1 / c * h⁻¹ := by
    rw [one_div, mul_inv, one_div]
    gcongr
  have h3 : 1 ≤ h⁻¹ := (one_le_inv₀ hh).2 hh1.le
  linarith

/-- Two phases that differ by `O(h^{2n})` at the frequencies give waves that differ by a bounded
multiple of the square function. -/
theorem exists_phase_error (hn : 2 ≤ n) {c C₁ L G p : ℝ} (hc : 0 < c) (hL : 0 < L) (hG : 0 ≤ G)
    (hp : 2 ≤ p) : ∃ E : ℝ, 0 ≤ E ∧ ∀ {K : Set (Space n)}, (∀ θ ∈ K, ‖θ‖ = 1) →
      ∀ h : ℝ, 0 < h → h < 1 → ∀ (O : Space n ≃ₗᵢ[ℝ] Space n) (m : ℕ) (θ : Fin m → Space n)
      (Λ : Fin m → Finset (Space n)) (a : Fin m → Space n → ℂ) (φ ψ : Space n → ℝ),
      IsSeparatedFamily K (c * √h) θ →
      (∀ j, ∀ ξ ∈ Λ j, h * ‖ξ‖ ≤ C₁ ∧ ξ ∈ torusFrequencies O L ∧
        |φ ξ - ψ ξ| ≤ G * h ^ (2 * n)) →
      eLpNorm (fun z : Space n × ℝ => ∑ j, periodicWave φ (Λ j) (a j) z.2 z.1 -
          ∑ j, periodicWave ψ (Λ j) (a j) z.2 z.1) (ENNReal.ofReal p)
          ((volume.restrict (torusCell O L)).prod (volume.restrict (Icc (-1) 1))) ≤
        ENNReal.ofReal E * eLpNorm (squareFunction fun j => periodicWave φ (Λ j) (a j) 0)
          (ENNReal.ofReal p) (volume.restrict (torusCell O L)) := by
  obtain ⟨Cs, hCs, hsup⟩ := exists_sup_bound hn hL hp
  obtain ⟨M, hM, hcaps⟩ := exists_card_caps_le_pow n hc
  have hp0 : 0 < p := by linarith
  set V : ℝ≥0∞ := (ENNReal.ofReal (L ^ n) * 2) ^ p⁻¹ with hV
  have hVt : V ≠ ⊤ := by finiteness
  set D : ℝ := Cs * G * M * (1 + L * |C₁|) ^ n with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D * V.toReal, by positivity, ?_⟩
  intro K hK h hh hh1 O m θ Λ a φ ψ hθ hΛ
  set Q : ℝ≥0∞ := eLpNorm (squareFunction fun j => periodicWave φ (Λ j) (a j) 0)
    (ENNReal.ofReal p) (volume.restrict (torusCell O L)) with hQ
  have hm := hcaps hK h hh hh1 m θ hθ
  have hinv : 1 ≤ h⁻¹ := (one_le_inv₀ hh).2 hh1.le
  have hsq : √(m : ℝ) ≤ M * h⁻¹ ^ n := by
    refine le_trans ?_ hm
    rw [Real.sqrt_le_left (Nat.cast_nonneg m)]
    exact_mod_cast Nat.le_self_pow two_ne_zero m
  have hfac : 1 + L * (|C₁| / h) ≤ (1 + L * |C₁|) * h⁻¹ := by
    have : L * (|C₁| / h) = L * |C₁| * h⁻¹ := by ring
    rw [this]
    linarith
  have hb : ∀ᵐ z ∂((volume.restrict (torusCell O L)).prod (volume.restrict (Icc (-1 : ℝ) 1))),
      ‖∑ j, periodicWave φ (Λ j) (a j) z.2 z.1 - ∑ j, periodicWave ψ (Λ j) (a j) z.2 z.1‖ₑ ≤
        ENNReal.ofReal D * Q := by
    rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem ((measurableSet_torusCell O L).prod measurableSet_Icc) ?_
    rintro ⟨x, t⟩ ⟨-, ht⟩
    have ht1 : |t| ≤ 1 := abs_le.2 ht
    simp only
    have h1 : ∑ j, periodicWave φ (Λ j) (a j) t x - ∑ j, periodicWave ψ (Λ j) (a j) t x =
        ∑ j, ∑ ξ ∈ Λ j, (cexp ((-(t * φ ξ) : ℝ) * I) - cexp ((-(t * ψ ξ) : ℝ) * I)) * a j ξ *
          cexp (I * (⟪x, ξ⟫ : ℝ)) := by
      rw [sum_periodicWave_eq, sum_periodicWave_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ξ _ => by ring
    rw [h1]
    refine (hsup O m Λ a (fun j ξ => cexp ((-(t * φ ξ) : ℝ) * I) - cexp ((-(t * ψ ξ) : ℝ) * I)) φ
      (G * h ^ (2 * n)) (|C₁| / h) (by positivity) (fun j ξ hξ => ⟨(hΛ j ξ hξ).2.1, ?_, ?_⟩)
      x).trans ?_
    · rw [le_div_iff₀ hh, mul_comm]
      exact (hΛ j ξ hξ).1.trans (le_abs_self _)
    · refine (norm_cexp_sub_cexp_le_local _ _).trans ?_
      have h2 : -(t * φ ξ) - -(t * ψ ξ) = -(t * (φ ξ - ψ ξ)) := by ring
      rw [h2, abs_neg, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht1).trans (hΛ j ξ hξ).2.2
    · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      calc Cs * (G * h ^ (2 * n)) * √m * (1 + L * (|C₁| / h)) ^ n
          ≤ Cs * (G * h ^ (2 * n)) * (M * h⁻¹ ^ n) * ((1 + L * |C₁|) * h⁻¹) ^ n := by gcongr
        _ = D * (h * h⁻¹) ^ (2 * n) := by rw [hD, mul_pow]; ring
        _ = D := by rw [mul_inv_cancel₀ hh.ne', one_pow, mul_one]
  refine (eLpNorm_le_of_ae_enorm_bound ((continuous_sum_periodicWave φ Λ a).sub
    (continuous_sum_periodicWave ψ Λ a)).aestronglyMeasurable hb).trans (le_of_eq ?_)
  rw [measure_cell_prod_univ O hL, ENNReal.toReal_ofReal hp0.le, smul_eq_mul,
    ENNReal.ofReal_mul hD0, ENNReal.ofReal_toReal hVt]
  ring

/-- The caps with frequencies, enumerated again. -/
theorem exists_nonempty_family {m : ℕ} (Λ : Fin m → Finset (Space n)) :
    ∃ (m' : ℕ) (e : Fin m' → Fin m), Function.Injective e ∧ (∀ i, (Λ (e i)).Nonempty) ∧
      ∀ {E : Type} [AddCommMonoid E] (F : Fin m → E), (∀ j, Λ j = ∅ → F j = 0) →
        ∑ i, F (e i) = ∑ j, F j := by
  classical
  set s : Finset (Fin m) := Finset.univ.filter fun j => (Λ j).Nonempty with hs
  refine ⟨s.card, fun i => (s.equivFin.symm i : Fin m), ?_, fun i => ?_, ?_⟩
  · exact Subtype.val_injective.comp s.equivFin.symm.injective
  · exact (Finset.mem_filter.1 (s.equivFin.symm i).2).2
  · intro E _ F hF
    rw [Equiv.sum_comp s.equivFin.symm fun j : s => F j, Finset.sum_coe_sort s F, hs]
    refine Finset.sum_filter_of_ne fun j _ hj => ?_
    by_contra hc
    exact hj (hF j (Finset.not_nonempty_iff_eq_empty.1 hc))

end ReverseSquareKnapp
