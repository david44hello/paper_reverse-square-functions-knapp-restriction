-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Chain

/-! # The estimate on one chart -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-- The estimate on one chart at `p = 2(d+1)/d`, with loss `h^{-Cd η}` for the integrals of the `p`-th
powers. The constants depend on the class `P` of charts, not on the chart. -/
def ChartEstimate (d : ℕ) (Cd : ℝ) : Prop :=
  ∀ P : Params, P.Valid → ∀ c C₀ η : ℝ, 0 < c → 0 < η → η < 1 / 8 → P.ε = η / 4 → P.ρ = η / 4 →
    ∃ A h₀ : ℝ, 0 < A ∧ 0 < h₀ ∧ h₀ < 1 ∧ ∀ (f : Space d → ℝ) (L : CSpace d → ℂ), IsChart P f L →
      ∀ h : ℝ, 0 < h → h < h₀ → ∀ (O : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)) (m : ℕ)
        (y : Fin m → Space d) (Λ : Fin m → Finset (Space (d + 1)))
        (a : Fin m → Space (d + 1) → ℂ), (∀ i j, i ≠ j → c * √h ≤ ‖y i - y j‖) →
        (∀ j, ∀ ξ ∈ Λ j, ξ ∈ torusFrequencies O P.ℓ ∧ P.κ₁ ≤ h * height ξ ∧ h * height ξ ≤ P.κ₂ ∧
          ‖slope ξ‖ ≤ P.Cv * h ^ P.ε ∧ ‖slope ξ - y j‖ ≤ C₀ * h ^ (1 / 2 - η)) →
        ∫ T in Icc (-1 : ℝ) 1, ∫ X in torusCell O P.ℓ,
            ‖∑ j, periodicWave (chartPhase f) (Λ j) (a j) T X‖ ^ (2 * ((d : ℝ) + 1) / d) ≤
          A * h ^ (-(Cd * η)) * ∫ X in torusCell O P.ℓ,
            squareFunction (fun j => periodicWave (chartPhase f) (Λ j) (a j) 0) X ^
              (2 * ((d : ℝ) + 1) / d)

namespace Setup

variable {d : ℕ}

theorem periodicWave_coherent (S : Setup d) (T : ℝ) (X : Space (d + 1)) :
    periodicWave (chartPhase S.coherent.f) S.coherent.Λ (S.coherent.c (0 : Fin 1)) T X =
      ∑ j, periodicWave (chartPhase S.f) S.Λ (S.c j) T X := by
  simp only [periodicWave, coherent, Finset.sum_mul]
  exact Finset.sum_comm

/-- The estimate for a setup with normalized coefficients. -/
theorem exists_normalized (hA1 : PeriodicDirichlet) (hd : 1 ≤ d) : ∃ Cd : ℝ, 0 ≤ Cd ∧
    ∀ P : Params, P.Valid → ∀ c C₀ η : ℝ, 0 < c → 0 < η → η < 1 / 8 → P.ε = η / 4 → P.ρ = η / 4 →
    ∃ A h₀ : ℝ, 0 < A ∧ 0 < h₀ ∧ h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ → S.coherent.Meets P h₀ →
      ∑ j, ∑ ξ ∈ S.Λ, ‖S.c j ξ‖ ^ 2 = 1 → ∀ y, S.IsCapFamily c C₀ η y →
      ∫ T in Icc (-1 : ℝ) 1, ∫ X in torusCell S.O S.ℓ,
          ‖∑ j, periodicWave (chartPhase S.f) S.Λ (S.c j) T X‖ ^ (2 * ((d : ℝ) + 1) / d) ≤
        A * S.h ^ (-(Cd * η)) * ∫ X in torusCell S.O S.ℓ,
          (∑ j, ‖trigSum S.Λ (S.c j) X‖ ^ 2) ^ (((d : ℝ) + 1) / d) := by
  obtain ⟨m₁, hm₁, HI⟩ := exists_initial hd
  obtain ⟨m₂, hm₂, HF⟩ := exists_final hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set p : ℝ := 2 * ((d : ℝ) + 1) / d with hp
  have hp0 : 0 < p := by positivity
  refine ⟨9 / 4 + 2 * d + (m₁ + m₂ + p) / 4, by positivity, ?_⟩
  intro P hP c C₀ η hc hη hη' hε hρ
  obtain ⟨σ, CR, ζ₀, b₀, A, hσ, hσ', hCR, hζ₀, hb₀, hbσ, hA, HD⟩ :=
    annulus_drift (α := η / 4) (by positivity) (by linarith)
  obtain ⟨CK, hM, hCK, hM0, hM1, HM⟩ := exists_middle hd hP (c := c) (C₀ := C₀) hc hη hη' hσ hσ'
  obtain ⟨Cw, hW, hCw, hW0, hW1, HW⟩ := exists_weakDrift hd hP
  obtain ⟨hS', hS0, hS1, HS⟩ := exists_energy_smooth hd hP
  obtain ⟨hL, hL0, hL1, HL⟩ := exists_energy_lower hd hP
  obtain ⟨hE, hE0, hE1, HE⟩ := exists_isPotential hA1 hd hP
  obtain ⟨Ci, hi, hCi, hi0, hi1, HI⟩ := HI hP CR
  obtain ⟨Cf, hf, hCf, hf0, hf1, HF⟩ := HF hP
  have hε0 := hP.ε_pos
  have hε1 := hP.ε_lt
  obtain ⟨t₁, ht₁0, ht₁1, Ht₁⟩ := exists_rpow_lt (e := 1 - P.ε) (t := min b₀ 1) (by linarith)
    (by positivity)
  obtain ⟨t₂, ht₂0, ht₂1, Ht₂⟩ := exists_rpow_lt (e := P.ε * P.ρ / 4) (t := ζ₀ / Cw)
    (by have := hP.ρ_pos; positivity) (by positivity)
  have hdη : 0 < (d : ℝ) + 1 - d * η := by nlinarith
  obtain ⟨t₃, ht₃0, ht₃1, Ht₃⟩ := exists_rpow_lt hdη (t := 1 / CK) (by positivity)
  set h₀ : ℝ := min hM (min hW (min hS' (min hL (min hE (min hi (min hf
    (min t₁ (min t₂ t₃)))))))) with hh₀
  have hh0 : 0 < h₀ := by simp only [hh₀, lt_min_iff]; tauto
  refine ⟨3 * A ^ 2 * Ci * CK ^ 2 * Cf / (5 * Real.pi), h₀, by positivity, hh0,
    (min_le_left _ _).trans_lt hM1, ?_⟩
  intro S hS hSc hnorm y hy
  have hle : h₀ ≤ hM ∧ h₀ ≤ hW ∧ h₀ ≤ hS' ∧ h₀ ≤ hL ∧ h₀ ≤ hE ∧ h₀ ≤ hi ∧ h₀ ≤ hf ∧ h₀ ≤ t₁ ∧
      h₀ ≤ t₂ ∧ h₀ ≤ t₃ := by
    have := le_refl h₀
    simp only [hh₀, le_min_iff] at this ⊢
    tauto
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ := hle
  have hh := hS.h_pos
  have hhlt := hS.h_lt
  have hh1 : S.h < 1 := hhlt.trans_le (l1.trans hM1.le)
  have hb : S.b < min b₀ 1 := by
    have := Ht₁ S.h hh (hhlt.trans_le l8)
    rwa [← hS.ε_eq] at this
  have hbpos : 0 < S.b := Real.rpow_pos_of_pos hh _
  have hb1 : S.b < 1 := hb.trans_le (min_le_right _ _)
  have hbb₀ : S.b < b₀ := hb.trans_le (min_le_left _ _)
  set K : ℝ := CK * S.h ^ (-(d * η)) with hK
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le hCK
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh1.le (by nlinarith))
  have hK2 : K ≤ S.h⁻¹ ^ (d + 1) := by
    have h3 := (Ht₃ S.h hh (hhlt.trans_le l10)).le
    rw [le_div_iff₀ (by positivity)] at h3
    have e1 : S.h⁻¹ ^ (d + 1) = S.h ^ (-((d : ℝ) + 1)) := by
      rw [Real.rpow_neg hh.le, inv_pow]
      congr 1
      exact_mod_cast (Real.rpow_natCast S.h (d + 1)).symm
    have e2 : S.h ^ (-(d * η)) = S.h ^ (-((d : ℝ) + 1)) * S.h ^ ((d : ℝ) + 1 - d * η) := by
      rw [← Real.rpow_add hh]; ring_nf
    rw [hK, e1, e2]
    calc CK * (S.h ^ (-((d : ℝ) + 1)) * S.h ^ ((d : ℝ) + 1 - d * η))
        = S.h ^ (-((d : ℝ) + 1)) * (S.h ^ ((d : ℝ) + 1 - d * η) * CK) := by ring
      _ ≤ S.h ^ (-((d : ℝ) + 1)) * 1 := by gcongr
      _ = _ := mul_one _
  have hSd : (S.diagonal K).Meets P h₀ := hS.diagonal hK1 hK2
  obtain ⟨u₁, hu₁⟩ := HE _ (hSc.mono l5)
  obtain ⟨u₂, hu₂⟩ := HE _ (hSd.mono l5)
  have hζ : Cw * S.h ^ (P.ε * P.ρ / 4) ≤ ζ₀ := by
    have := (Ht₂ S.h hh (hhlt.trans_le l9)).le
    rwa [le_div_iff₀' hCw] at this
  have hζ' : 0 ≤ Cw * S.h ^ (P.ε * P.ρ / 4) := by positivity
  have hF₁ := HS _ (hSc.mono l3) u₁ hu₁
  have hF₂ := HS _ (hSd.mono l3) u₂ hu₂
  have hpos₁ : ∀ z, S.b < axisDist z → axisDist z < 3 → 0 ≤ S.coherent.energy u₁ z :=
    fun z h1 h2 => (pow_nonneg hh.le _).trans (HL _ (hSc.mono l4) u₁ hu₁ z ⟨h1, h2⟩)
  have hpos₂ : ∀ z, S.b < axisDist z → axisDist z < 3 → 0 ≤ (S.diagonal K).energy u₂ z :=
    fun z h1 h2 => (pow_nonneg hh.le _).trans (HL _ (hSd.mono l4) u₂ hu₂ z ⟨h1, h2⟩)
  have hD₁ := HD S.b _ hbpos hbb₀ hζ' hζ _ hF₁ hpos₁ (HW _ (hSc.mono l2) u₁ hu₁)
  have hD₂ := HD S.b _ hbpos hbb₀ hζ' hζ _ hF₂ hpos₂ (HW _ (hSd.mono l2) u₂ hu₂)
  set In : ℝ := ∫ X in torusCell S.O S.ℓ, (∑ j, ‖trigSum S.Λ (S.c j) X‖ ^ 2) ^ (((d : ℝ) + 1) / d)
    with hIn
  have hIn0 : 0 ≤ In := integral_nonneg fun X => by positivity
  have hin := hD₂.2 (Ci * S.b ^ 2 * K ^ 2 * S.h ^ (-(m₁ * P.ε + p * P.ρ)) * In)
    fun z h1 h2 => HI _ (hSd.mono l6) hnorm u₂ hu₂ z h1 h2
  have hmid := HM S (hSc.mono l1) (hSd.mono l1) y hy u₁ u₂ hu₁ hu₂
  set J : ℝ → ℝ := fun T => ∫ X in torusCell S.O S.ℓ,
    ‖∑ j, periodicWave (chartPhase S.f) S.Λ (S.c j) T X‖ ^ p with hJ
  have hfin : ∀ z, 2 * S.b < axisDist z → axisDist z < 3 * S.b →
      Cf⁻¹ * S.h ^ (m₂ * P.ε) * S.b ^ 2 * J (z 0) ≤ S.coherent.energy u₁ z := by
    intro z h1 h2
    have key := HF _ (hSc.mono l7) u₁ hu₁ z h1 h2 (0 : Fin 1)
    simp only [periodicWave_coherent] at key
    change S.b ^ 2 * S.h ^ (m₂ * P.ε) * J (z 0) ≤ Cf * S.coherent.energy u₁ z at key
    calc Cf⁻¹ * S.h ^ (m₂ * P.ε) * S.b ^ 2 * J (z 0)
        = Cf⁻¹ * (S.b ^ 2 * S.h ^ (m₂ * P.ε) * J (z 0)) := by ring
      _ ≤ Cf⁻¹ * (Cf * S.coherent.energy u₁ z) := by gcongr
      _ = _ := by field_simp
  have hJ0 : ∀ T, 0 ≤ J T := fun T => integral_nonneg fun X => by positivity
  have hchain := chain_bound (α := η / 4) (ζ := ζ₀) (C₁ := Ci) (I := In) (C := CR) hbpos hb1
    (hbb₀.trans hbσ) hσ' hA (by positivity) hF₁.continuousOn hF₂.continuousOn hJ0 hD₁.1 hin hmid
    hfin
  change ∫ T in Icc (-1 : ℝ) 1, J T ≤ _
  set Jn : ℝ := ∫ T in Icc (-1 : ℝ) 1, J T with hJn
  have hq : 0 < 5 * Real.pi * (Cf⁻¹ * S.h ^ (m₂ * P.ε)) * S.b ^ 2 := by positivity
  have hbh : S.b ^ (-(9 * (η / 4))) ≤ S.h ^ (-(9 * (η / 4))) := by
    have : S.h ≤ S.b := by
      calc S.h = S.h ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ S.h ^ (1 - S.ε) := Real.rpow_le_rpow_of_exponent_ge hh hh1.le
            (by rw [hS.ε_eq]; linarith)
    exact Real.rpow_le_rpow_of_nonpos hh this (by linarith)
  have hexp : S.h ^ (-((9 / 4 + 2 * d + (m₁ + m₂ + p) / 4) * η)) =
      S.h ^ (-(9 * (η / 4))) * (S.h ^ (-(d * η))) ^ 2 * S.h ^ (-(m₁ * P.ε + p * P.ρ)) *
        (S.h ^ (m₂ * P.ε))⁻¹ := by
    rw [← Real.rpow_neg hh.le, ← Real.rpow_natCast, ← Real.rpow_mul hh.le, ← Real.rpow_add hh,
      ← Real.rpow_add hh, ← Real.rpow_add hh, hε, hρ]
    congr 1
    push_cast
    ring
  have hfinal : Jn ≤ (3 * A ^ 2 * S.h ^ (-(9 * (η / 4))) *
      (Ci * S.b ^ 2 * K ^ 2 * S.h ^ (-(m₁ * P.ε + p * P.ρ)) * In)) /
        (5 * Real.pi * (Cf⁻¹ * S.h ^ (m₂ * P.ε)) * S.b ^ 2) := by
    rw [le_div_iff₀' hq]
    refine hchain.trans ?_
    gcongr
  refine hfinal.trans (le_of_eq ?_)
  rw [hexp, hK]
  have hz : S.h ^ (m₂ * P.ε) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
  field_simp

end Setup

end ReverseSquareKnapp
