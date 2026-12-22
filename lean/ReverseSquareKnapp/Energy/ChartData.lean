-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.ChartEstimate

/-! # Removing the normalization on a chart -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-- The members of a family of coefficients that are not zero. -/
noncomputable def activeSet {n m : ℕ} (Λ : Fin m → Finset (Space n)) (a : Fin m → Space n → ℂ) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun j => ∃ ξ ∈ Λ j, a j ξ ≠ 0

theorem mem_activeSet {n m : ℕ} {Λ : Fin m → Finset (Space n)} {a : Fin m → Space n → ℂ}
    {j : Fin m} : j ∈ activeSet Λ a ↔ ∃ ξ ∈ Λ j, a j ξ ≠ 0 := by
  simp [activeSet]

/-- The union of the frequency sets. -/
noncomputable def commonSet {n m : ℕ} (Λ : Fin m → Finset (Space n)) : Finset (Space n) := by
  classical
  exact Finset.univ.biUnion Λ

theorem mem_commonSet {n m : ℕ} {Λ : Fin m → Finset (Space n)} {ξ : Space n} :
    ξ ∈ commonSet Λ ↔ ∃ j, ξ ∈ Λ j := by
  simp [commonSet]

/-- The coefficients extended by zero. -/
noncomputable def zeroExt {n : ℕ} (Λ : Finset (Space n)) (a : Space n → ℂ) (ξ : Space n) : ℂ := by
  classical
  exact if ξ ∈ Λ then a ξ else 0

theorem zeroExt_of_mem {n : ℕ} {Λ : Finset (Space n)} {a : Space n → ℂ} {ξ : Space n} (h : ξ ∈ Λ) :
    zeroExt Λ a ξ = a ξ := by
  simp [zeroExt, h]

theorem zeroExt_of_notMem {n : ℕ} {Λ : Finset (Space n)} {a : Space n → ℂ} {ξ : Space n}
    (h : ξ ∉ Λ) : zeroExt Λ a ξ = 0 := by
  simp [zeroExt, h]

theorem periodicWave_zeroExt {n m : ℕ} (φ : Space n → ℝ) (Λ : Fin m → Finset (Space n))
    (a : Fin m → Space n → ℂ) (j : Fin m) (T : ℝ) (X : Space n) :
    periodicWave φ (commonSet Λ) (zeroExt (Λ j) (a j)) T X = periodicWave φ (Λ j) (a j) T X := by
  unfold periodicWave
  rw [← Finset.sum_subset (s₁ := Λ j) (fun ξ hξ => mem_commonSet.2 ⟨j, hξ⟩) fun ξ _ hξ => by
    rw [zeroExt_of_notMem hξ, zero_mul]]
  exact Finset.sum_congr rfl fun ξ hξ => by rw [zeroExt_of_mem hξ]

theorem trigSum_eq_periodicWave {n : ℕ} (φ : Space n → ℝ) (Λ : Finset (Space n)) (a : Space n → ℂ)
    (X : Space n) : trigSum Λ a X = periodicWave φ Λ a 0 X := by
  simp [trigSum, periodicWave]

theorem periodicWave_const_mul {n : ℕ} (φ : Space n → ℝ) (Λ : Finset (Space n)) (a : Space n → ℂ)
    (t : ℂ) (T : ℝ) (X : Space n) :
    periodicWave φ Λ (fun ξ => t * a ξ) T X = t * periodicWave φ Λ a T X := by
  unfold periodicWave
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ξ _ => mul_assoc _ _ _

/-- Sums over the active members. -/
theorem sum_activeSet {n m : ℕ} {Λ : Fin m → Finset (Space n)} {a : Fin m → Space n → ℂ}
    {E : Type*} [AddCommMonoid E] (g : Fin m → E) (hg : ∀ j ∉ activeSet Λ a, g j = 0) :
    ∑ i : Fin (activeSet Λ a).card, g ((activeSet Λ a).equivFin.symm i) = ∑ j, g j := by
  rw [Equiv.sum_comp (activeSet Λ a).equivFin.symm fun j : activeSet Λ a => g j,
    Finset.sum_coe_sort (activeSet Λ a) g]
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hg j hj

theorem zeroExt_eq_zero_of_notMem {n m : ℕ} {Λ : Fin m → Finset (Space n)}
    {a : Fin m → Space n → ℂ} {j : Fin m} (hj : j ∉ activeSet Λ a) :
    zeroExt (Λ j) (a j) = fun _ => 0 := by
  ext1 ξ
  by_cases hξ : ξ ∈ Λ j
  · rw [zeroExt_of_mem hξ]
    by_contra h
    exact hj (mem_activeSet.2 ⟨ξ, hξ, h⟩)
  · exact zeroExt_of_notMem hξ

theorem periodicWave_zero {n : ℕ} (φ : Space n → ℝ) (Λ : Finset (Space n)) (T : ℝ) (X : Space n) :
    periodicWave φ Λ (fun _ => 0) T X = 0 := by
  simp [periodicWave]

/-- The number of caps that carry a coefficient is at most a power of `1/h`. -/
theorem exists_card_active_le (d : ℕ) {c : ℝ} (hc : 0 < c) (C₀ : ℝ) {Cv : ℝ} (hCv : 0 ≤ Cv) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (h ε η : ℝ) (m : ℕ) (y : Fin m → Space d)
      (Λ : Fin m → Finset (Space (d + 1))) (a : Fin m → Space (d + 1) → ℂ), 0 < h → h < 1 →
      h < h₀ → 0 < ε → η < 1 / 8 → (∀ i j, i ≠ j → c * √h ≤ ‖y i - y j‖) →
      (∀ j, ∀ ξ ∈ Λ j, ‖slope ξ‖ ≤ Cv * h ^ ε ∧ ‖slope ξ - y j‖ ≤ C₀ * h ^ (1 / 2 - η)) →
      ((activeSet Λ a).card : ℝ) ≤ h⁻¹ ^ (d + 1) := by
  obtain ⟨C, hC, H⟩ := exists_card_separated_le d
  set R : ℝ := Cv + |C₀| with hR
  have hR0 : 0 ≤ R := by positivity
  refine ⟨(C * (1 + R / c) ^ d)⁻¹, by positivity, ?_⟩
  intro h ε η m y Λ a hh hh1 hhs hε hη hsep hcap
  have hsq : 0 < √h := Real.sqrt_pos.2 hh
  have h1 := H m y (activeSet Λ a) 0 (c * √h) R (by positivity) hR0 hsep fun j hj => by
    obtain ⟨ξ, hξ, -⟩ := mem_activeSet.1 hj
    obtain ⟨e1, e2⟩ := hcap j ξ hξ
    have p1 : h ^ ε ≤ 1 := Real.rpow_le_one hh.le hh1.le hε.le
    have p2 : h ^ (1 / 2 - η) ≤ 1 := Real.rpow_le_one hh.le hh1.le (by linarith)
    have p3 : 0 ≤ h ^ (1 / 2 - η) := (Real.rpow_pos_of_pos hh _).le
    calc ‖y j - 0‖ = ‖slope ξ - (slope ξ - y j)‖ := by rw [sub_zero, sub_sub_cancel]
      _ ≤ ‖slope ξ‖ + ‖slope ξ - y j‖ := norm_sub_le _ _
      _ ≤ Cv * h ^ ε + C₀ * h ^ (1 / 2 - η) := add_le_add e1 e2
      _ ≤ Cv * 1 + |C₀| * 1 := by
          refine add_le_add (mul_le_mul_of_nonneg_left p1 hCv) ?_
          exact mul_le_mul (le_abs_self _) p2 p3 (abs_nonneg _)
      _ = R := by rw [hR]; ring
  refine h1.trans ?_
  have hsqh : h ≤ √h := by
    rw [Real.le_sqrt hh.le hh.le]
    nlinarith
  have h2 : 1 + R / (c * √h) ≤ (1 + R / c) * h⁻¹ := by
    have h3 : R / (c * √h) ≤ R / c * h⁻¹ := by
      rw [← div_div, div_eq_mul_inv (R / c)]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hh hsqh) (by positivity)
    have h4 : 1 ≤ h⁻¹ := (one_le_inv₀ hh).2 hh1.le
    linarith [add_mul 1 (R / c) h⁻¹]
  calc C * (1 + R / (c * √h)) ^ d ≤ C * ((1 + R / c) * h⁻¹) ^ d := by gcongr
    _ = C * (1 + R / c) ^ d * h⁻¹ ^ d := by rw [mul_pow]; ring
    _ ≤ h⁻¹ * h⁻¹ ^ d := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← inv_inv (C * (1 + R / c) ^ d)]
        exact inv_anti₀ hh hhs.le
    _ = h⁻¹ ^ (d + 1) := by rw [pow_succ]; ring

/-- The chart estimate for the families of Theorem 2.1 from the estimate for normalized setups: extend
the coefficients by zero to a common frequency set, drop the empty caps, count the remaining caps for
the mass of the coherent sum, and divide by the `ℓ²` norm of the coefficients. -/
theorem chartEstimate_of_normalized {d : ℕ} (hd : 1 ≤ d) {Cd : ℝ}
    (H : ∀ P : Params, P.Valid → ∀ c C₀ η : ℝ, 0 < c → 0 < η → η < 1 / 8 → P.ε = η / 4 →
      P.ρ = η / 4 → ∃ A h₀ : ℝ, 0 < A ∧ 0 < h₀ ∧ h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ →
        S.coherent.Meets P h₀ → ∑ j, ∑ ξ ∈ S.Λ, ‖S.c j ξ‖ ^ 2 = 1 → ∀ y,
        S.IsCapFamily c C₀ η y →
        ∫ T in Icc (-1 : ℝ) 1, ∫ X in torusCell S.O S.ℓ,
            ‖∑ j, periodicWave (chartPhase S.f) S.Λ (S.c j) T X‖ ^ (2 * ((d : ℝ) + 1) / d) ≤
          A * S.h ^ (-(Cd * η)) * ∫ X in torusCell S.O S.ℓ,
            (∑ j, ‖trigSum S.Λ (S.c j) X‖ ^ 2) ^ (((d : ℝ) + 1) / d)) :
    ChartEstimate d Cd := by
  intro P hP c C₀ η hc hη hη' hε hρ
  obtain ⟨A, h₁, hA, hh₁, hh₁1, HS⟩ := H P hP c C₀ η hc hη hη' hε hρ
  obtain ⟨h₂, hh₂, HM⟩ := exists_card_active_le d hc C₀ hP.Cv_nonneg
  refine ⟨A, min h₁ h₂, hA, by positivity, (min_le_left _ _).trans_lt hh₁1, ?_⟩
  intro f L hf h hh hhlt O m y Λ a hsep hΛ
  have hhl1 : h < h₁ := hhlt.trans_le (min_le_left _ _)
  have hh1 : h < 1 := hhl1.trans hh₁1
  have hcard := HM h P.ε η m y Λ a hh hh1 (hhlt.trans_le (min_le_right _ _)) hP.ε_pos hη' hsep
    fun j ξ hξ => ⟨(hΛ j ξ hξ).2.2.2.1, (hΛ j ξ hξ).2.2.2.2⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set p : ℝ := 2 * ((d : ℝ) + 1) / d with hp
  have hp0 : 0 < p := by positivity
  have hpq : 2 * (((d : ℝ) + 1) / d) = p := by rw [hp]; ring
  set ψ := chartPhase f with hψ
  set Λ' := commonSet Λ with hΛ'
  set b : Fin m → Space (d + 1) → ℂ := fun j => zeroExt (Λ j) (a j) with hb
  set mass : ℝ := ∑ j, ∑ ξ ∈ Λ', ‖b j ξ‖ ^ 2 with hmass
  have hmass0 : 0 ≤ mass := by positivity
  have hsqf : ∀ X, squareFunction (fun j => periodicWave ψ (Λ j) (a j) 0) X ^ p =
      (∑ j, ‖periodicWave ψ (Λ j) (a j) 0 X‖ ^ 2) ^ (((d : ℝ) + 1) / d) := by
    intro X
    have h0 : 0 ≤ ∑ j, ‖periodicWave ψ (Λ j) (a j) 0 X‖ ^ 2 := by positivity
    rw [squareFunction, Real.sqrt_eq_rpow, ← Real.rpow_mul h0]
    congr 1
    rw [← hpq]
    ring
  rcases hmass0.eq_or_lt with hz | hpos
  · -- all coefficients vanish
    have hb0 : ∀ j, ∀ T X, periodicWave ψ (Λ j) (a j) T X = 0 := by
      intro j T X
      rw [← periodicWave_zeroExt]
      refine Finset.sum_eq_zero fun ξ hξ => ?_
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).1 hz.symm j
        (Finset.mem_univ j)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun ξ _ => by positivity).1 h1 ξ hξ
      have h3 : b j ξ = 0 := norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h2)
      change b j ξ * _ = 0
      rw [h3, zero_mul]
    have hl : ∀ T X, ‖∑ j, periodicWave ψ (Λ j) (a j) T X‖ ^ p = 0 := by
      intro T X
      simp only [hb0, Finset.sum_const_zero, norm_zero]
      exact Real.zero_rpow hp0.ne'
    simp only [hl, integral_zero]
    refine mul_nonneg (by positivity) (integral_nonneg fun X => ?_)
    exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
  · set t : ℝ := (√mass)⁻¹ with ht
    have ht0 : 0 < t := inv_pos.2 (Real.sqrt_pos.2 hpos)
    have ht2 : t ^ 2 * mass = 1 := by
      rw [ht, inv_pow, Real.sq_sqrt hmass0, inv_mul_cancel₀ hpos.ne']
    set J := activeSet Λ a with hJ
    set e := J.equivFin.symm with he
    set S : Setup d :=
      { f := f, L := L, w₀ := P.w₀, h := h, ε := P.ε, ρ := P.ρ, O := O, ℓ := P.ℓ, Λ := Λ',
        M := J.card, c := fun i ξ => (t : ℂ) * b (e i) ξ, K := 1 } with hSdef
    have hbz : ∀ j ∉ J, b j = fun _ => 0 := fun j hj => zeroExt_eq_zero_of_notMem hj
    have hhi : 1 ≤ h⁻¹ ^ (d + 1) := one_le_pow₀ ((one_le_inv₀ hh).2 hh1.le)
    have hnorm : ∑ i : Fin J.card, ∑ ξ ∈ Λ', ‖(t : ℂ) * b (e i) ξ‖ ^ 2 = 1 := by
      rw [sum_activeSet (Λ := Λ) (a := a) (fun j => ∑ ξ ∈ Λ', ‖(t : ℂ) * b j ξ‖ ^ 2) fun j hj => by
        simp [hbz j hj]]
      rw [← ht2, hmass, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have hmem : ∀ ξ ∈ Λ', ξ ∈ torusFrequencies O P.ℓ ∧ P.κ₁ ≤ h * height ξ ∧
        h * height ξ ≤ P.κ₂ ∧ ‖slope ξ‖ ≤ P.Cv * h ^ P.ε := by
      intro ξ hξ
      obtain ⟨j, hj⟩ := mem_commonSet.1 hξ
      obtain ⟨e1, e2, e3, e4, -⟩ := hΛ j ξ hj
      exact ⟨e1, e2, e3, e4⟩
    have hS : S.Meets P h₁ :=
      { w₀_eq := rfl, ε_eq := rfl, ρ_eq := rfl, ℓ_eq := rfl, h_pos := hh, h_lt := hhl1
        chart := hf
        lattice := fun ξ hξ => (hmem ξ hξ).1
        height_mem := fun ξ hξ => ⟨(hmem ξ hξ).2.1, (hmem ξ hξ).2.2.1⟩
        slope_le := fun ξ hξ => (hmem ξ hξ).2.2.2
        mass := by
          change ∑ i : Fin J.card, ∑ ξ ∈ Λ', ‖(t : ℂ) * b (e i) ξ‖ ^ 2 ≤ h⁻¹ ^ (d + 1)
          rw [hnorm]
          exact hhi
        one_le_K := le_refl _
        K_le := hhi }
    have hSc : S.coherent.Meets P h₁ :=
      { w₀_eq := rfl, ε_eq := rfl, ρ_eq := rfl, ℓ_eq := rfl, h_pos := hh, h_lt := hhl1
        chart := hf
        lattice := fun ξ hξ => (hmem ξ hξ).1
        height_mem := fun ξ hξ => ⟨(hmem ξ hξ).2.1, (hmem ξ hξ).2.2.1⟩
        slope_le := fun ξ hξ => (hmem ξ hξ).2.2.2
        mass := by
          change ∑ _j : Fin 1, ∑ ξ ∈ Λ', ‖∑ i : Fin J.card, (t : ℂ) * b (e i) ξ‖ ^ 2 ≤ h⁻¹ ^ (d + 1)
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
          calc ∑ ξ ∈ Λ', ‖∑ i : Fin J.card, (t : ℂ) * b (e i) ξ‖ ^ 2
              ≤ ∑ ξ ∈ Λ', (J.card : ℝ) * ∑ i : Fin J.card, ‖(t : ℂ) * b (e i) ξ‖ ^ 2 := by
                refine Finset.sum_le_sum fun ξ _ => ?_
                have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin J.card)))
                  (f := fun i => ‖(t : ℂ) * b (e i) ξ‖)
                rw [Finset.card_univ, Fintype.card_fin] at h1
                exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans h1
            _ = (J.card : ℝ) * 1 := by rw [← Finset.mul_sum, Finset.sum_comm, hnorm]
            _ ≤ h⁻¹ ^ (d + 1) := by rw [mul_one]; exact hcard
        one_le_K := le_refl _
        K_le := hhi }
    have hcapS : S.IsCapFamily c C₀ η fun i => y (e i) :=
      { separated := fun i j hij => hsep _ _ fun hh => hij (e.injective (Subtype.ext hh))
        cap := fun j ξ hξ => by
          have h1 : ξ ∈ Λ (e j) := by
            by_contra hn
            apply hξ
            change (t : ℂ) * zeroExt (Λ (e j)) (a (e j)) ξ = 0
            rw [zeroExt_of_notMem hn, mul_zero]
          exact (hΛ _ ξ h1).2.2.2.2 }
    have key := HS S hS hSc hnorm _ hcapS
    have hwave : ∀ (i : Fin J.card) T X, periodicWave ψ Λ' (fun ξ => (t : ℂ) * b (e i) ξ) T X =
        t * periodicWave ψ (Λ (e i)) (a (e i)) T X := fun i T X => by
      rw [periodicWave_const_mul, periodicWave_zeroExt]
    have hz0 : ∀ j ∉ J, ∀ T X, periodicWave ψ (Λ j) (a j) T X = 0 := fun j hj T X => by
      rw [← periodicWave_zeroExt, zeroExt_eq_zero_of_notMem hj, periodicWave_zero]
    have hleft : ∀ T X, ‖∑ i : Fin J.card, periodicWave ψ Λ' (fun ξ => (t : ℂ) * b (e i) ξ) T X‖ ^ p =
        t ^ p * ‖∑ j, periodicWave ψ (Λ j) (a j) T X‖ ^ p := by
      intro T X
      simp only [hwave]
      rw [← Finset.mul_sum, sum_activeSet (Λ := Λ) (a := a)
        (fun j => periodicWave ψ (Λ j) (a j) T X) fun j hj => hz0 j hj T X, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg ht0.le, Real.mul_rpow ht0.le (norm_nonneg _)]
    have hright : ∀ X, (∑ i : Fin J.card, ‖trigSum Λ' (fun ξ => (t : ℂ) * b (e i) ξ) X‖ ^ 2) ^
        (((d : ℝ) + 1) / d) =
        t ^ p * squareFunction (fun j => periodicWave ψ (Λ j) (a j) 0) X ^ p := by
      intro X
      rw [hsqf]
      simp only [trigSum_eq_periodicWave ψ, hwave, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg ht0.le]
      rw [← Finset.mul_sum, sum_activeSet (Λ := Λ) (a := a)
        (fun j => ‖periodicWave ψ (Λ j) (a j) 0 X‖ ^ 2) fun j hj => by simp [hz0 j hj],
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast t 2,
        ← Real.rpow_mul ht0.le]
      congr 2
    change ∫ T in Icc (-1 : ℝ) 1, ∫ X in torusCell O P.ℓ,
        ‖∑ i : Fin J.card, periodicWave ψ Λ' (fun ξ => (t : ℂ) * b (e i) ξ) T X‖ ^ p ≤
      A * h ^ (-(Cd * η)) * ∫ X in torusCell O P.ℓ,
        (∑ i : Fin J.card, ‖trigSum Λ' (fun ξ => (t : ℂ) * b (e i) ξ) X‖ ^ 2) ^
          (((d : ℝ) + 1) / d) at key
    simp only [hleft, hright, integral_const_mul] at key
    have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht0 _
    refine le_of_mul_le_mul_left (key.trans (le_of_eq ?_)) htp
    ring

end ReverseSquareKnapp
