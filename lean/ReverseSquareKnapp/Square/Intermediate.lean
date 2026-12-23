-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.Plates
public import ReverseSquareKnapp.Square.ExponentTwo
public import ReverseSquareKnapp.Square.Intermediate.Bounds

/-! # Free waves at intermediate exponents -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap

namespace Intermediate

/-- A larger loss is weaker. -/
lemma freeEstimate_mono_loss {n : ℕ} {φ : Space n → ℝ} {K : Set (Space n)} {r γ γ' : ℝ}
    (h : FreeEstimate φ K r γ) (hγ : γ ≤ γ') : FreeEstimate φ K r γ' := by
  intro c c₁ C₁ C₀ hc hc₁
  obtain ⟨A, hA⟩ := h c c₁ C₁ C₀ hc hc₁
  refine ⟨A, fun h hh hh1 m θ f hθ hf => (hA h hh hh1 m θ f hθ hf).trans ?_⟩
  gcongr _ * ?_ * _
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_ge hh hh1.le (by linarith))

/-- The case strictly between the endpoints. -/
lemma freeEstimate_interior {n : ℕ} (hn : 2 ≤ n) {φ : Space n → ℝ} {Ω K : Set (Space n)}
    (hφ : IsHomogeneousPhase φ Ω) (hK : IsAngularPatch K Ω)
    (h : ∀ K' : Set (Space n), IsAngularPatch K' Ω → ∀ γ : ℝ, 0 < γ →
      FreeEstimate φ K' (2 * n / (n - 1)) γ) {r γ : ℝ} (hr : 2 < r) (hrp : r < 2 * n / (n - 1))
    (hγ : 0 < γ) : FreeEstimate φ K r γ := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hd : (0 : ℝ) < n - 1 := by linarith
  set p : ℝ := 2 * n / (n - 1) with hp
  set q : ℝ := (n : ℝ) / (n - 1) with hq
  have hpq : p / 2 = q := by rw [hp, hq]; ring
  have hr0 : 0 < r := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by positivity
  set γ₀ : ℝ := γ * r / (p + q) with hγ₀def
  have hγ₀ : 0 < γ₀ := by positivity
  have hγ₀e : γ₀ * p + γ₀ * q = γ * r := by rw [hγ₀def]; field_simp
  obtain ⟨K', hK', hKK', hker⟩ := exists_capKernels hn hφ hK
  obtain ⟨Cm, hCm⟩ := plate_maximal hn
  intro c c₁ C₁ C₀ hc hc₁
  obtain ⟨c₁', C₁', C₀', C, hc₁', hker⟩ := hker c₁ C₁ C₀ hc₁
  obtain ⟨A₂, hA₂⟩ := freeEstimate_two hn hφ hK' c c₁' C₁' C₀' hc hc₁'
  obtain ⟨Ap, hAp⟩ := h K' hK' γ₀ hγ₀ c c₁' C₁' C₀' hc hc₁'
  set Ba : ℝ≥0∞ := A₂ ^ (2 : ℝ) * C ^ 2 with hBa
  set Bb : ℝ≥0∞ := Ap ^ p *
    (2 * C ^ 2 * (Cm * ENNReal.ofReal (2 ^ (2 * γ₀) / (2 * γ₀)))) ^ q with hBb
  set B : ℝ≥0∞ := (ENNReal.ofReal (interpConst 2 p r) * (Ba + Bb)) ^ (1 / r) with hB
  have hBat : Ba ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.coe_ne_top)
      (by finiteness)
  have hBbt : Bb ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hq0.le (by finiteness))
  have hBt : B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hBat, hBbt⟩))
  refine ⟨B.toNNReal, fun h hh hh1 m θ f hθ hf => ?_⟩
  rw [ENNReal.coe_toNNReal hBt]
  obtain ⟨s, δ, hs, hδ, hδ1, hk⟩ := hker h hh hh1
  choose k hkd hks hk1 using fun j => hk (θ j) (hθ.mem j)
  have hδ0 : 0 < δ := (Real.sqrt_pos.2 hh).trans_le hδ
  have hθ' : IsSeparatedFamily K' (c * √h) θ := ⟨fun j => hKK' (hθ.mem j), hθ.separated⟩
  have hsupp : ∀ j g, FourierSupportedIn (convOp (k j) g)
      (spatialCap K' h c₁' C₁' (C₀' * √h) (θ j)) := fun j g =>
    fourierSupportedIn_convOp (hks j) g
  -- the loss
  set Y : ℝ≥0∞ := ENNReal.ofReal (h ^ (-γ₀)) with hY
  set Z : ℝ≥0∞ := ENNReal.ofReal (h ^ (-(γ * r))) with hZ
  have hYZ : Y ^ p * Y ^ q = Z := by
    have h0 : 0 ≤ h ^ (-γ₀) := Real.rpow_nonneg hh.le _
    rw [hY, hZ, ENNReal.ofReal_rpow_of_nonneg h0 hp0.le, ENNReal.ofReal_rpow_of_nonneg h0 hq0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg h0 _), ← Real.rpow_mul hh.le, ← Real.rpow_mul hh.le,
      ← Real.rpow_add hh]
    congr 2
    linarith
  have hZ1 : 1 ≤ Z := by
    rw [hZ, ENNReal.one_le_ofReal]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh1.le (by nlinarith)
  have hZt : Z ≠ ⊤ := ENNReal.ofReal_ne_top
  -- the two endpoint bounds
  have ha : ∀ g : Fin m → 𝓢(Space n, ℂ),
      AEStronglyMeasurable (waveSum φ fun j => convOp (k j) (g j)) (slabMeasure n) ∧
      ∫⁻ z, ‖waveSum φ (fun j => convOp (k j) (g j)) z‖ₑ ^ (2 : ℝ) ∂(slabMeasure n) ≤
        Ba * ∫⁻ x, sumSq g x ^ ((2 : ℝ) / 2) := by
    intro g
    have h1 := hA₂ h hh hh1 m θ (fun j => convOp (k j) (g j)) hθ' fun j => hsupp j (g j)
    rw [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one] at h1
    obtain ⟨h2, h3⟩ := lintegral_le_of_eLpNorm_le (μ := slabMeasure n)
      (F := waveSum φ fun j => convOp (k j) (g j)) le_rfl ENNReal.coe_ne_top h1
    refine ⟨h2, h3.trans ?_⟩
    simp only [div_self (two_ne_zero (α := ℝ)), ENNReal.rpow_one]
    rw [hBa, mul_assoc]
    gcongr
    exact lintegral_sumSq_convOp_le (fun j => (hkd j).l1) g
  have hL : (Cm : ℝ≥0∞) * ENNReal.ofReal (Real.log (2 / δ)) ≤
      Cm * ENNReal.ofReal (2 ^ (2 * γ₀) / (2 * γ₀)) * Y := by
    rw [mul_assoc, hY, ← ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact log_two_div_le hh hδ hγ₀
  have hb : ∀ g : Fin m → 𝓢(Space n, ℂ),
      ∫⁻ z, ‖waveSum φ (fun j => convOp (k j) (g j)) z‖ₑ ^ p ∂(slabMeasure n) ≤
        Bb * Z * ∫⁻ x, sumSq g x ^ (p / 2) := by
    intro g
    have h1 := hAp h hh hh1 m θ (fun j => convOp (k j) (g j)) hθ' fun j => hsupp j (g j)
    obtain ⟨-, h3⟩ := lintegral_le_of_eLpNorm_le (μ := slabMeasure n)
      (F := waveSum φ fun j => convOp (k j) (g j)) (hr.trans hrp).le
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h1
    refine h3.trans ?_
    rw [hpq]
    calc _ ≤ (Ap * Y) ^ p * ((2 * C ^ 2 * (Cm * ENNReal.ofReal (Real.log (2 / δ)))) ^ q *
          ∫⁻ x, sumSq g x ^ q) := by
          gcongr
          exact lintegral_sumSq_convOp_rpow_le hn hs hkd
            (hCm δ hδ0 hδ1 m θ fun j => hK.unit _ (hθ.mem j)) g
      _ ≤ (Ap * Y) ^ p * ((2 * C ^ 2 * (Cm * ENNReal.ofReal (2 ^ (2 * γ₀) / (2 * γ₀)) * Y)) ^ q *
          ∫⁻ x, sumSq g x ^ q) := by gcongr
      _ = Bb * (Y ^ p * Y ^ q) * ∫⁻ x, sumSq g x ^ q := by
          rw [← mul_assoc (2 * (C : ℝ≥0∞) ^ 2), ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            ENNReal.mul_rpow_of_nonneg _ Y hq0.le, hBb]
          ring
      _ = _ := by rw [hYZ]
  -- interpolation
  obtain ⟨hmeas, hint⟩ := lintegral_waveSum_le hφ (k := k) (f := f)
    (fun j g => fourierSupportedIn_mono (hsupp j g) (spatialCap_subset_cone hφ hK'.subset hh hc₁'))
    (fun j => convOp_eq_self (hk1 j) (hf j)) hr hrp hBat (ENNReal.mul_ne_top hBbt hZt) ha hb
  change eLpNorm (waveSum φ f) (ENNReal.ofReal r) (slabMeasure n) ≤ _
  rw [eLpNorm_squareFunction f hr0,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hr0.le]
  have hr1 : 0 ≤ 1 / r := by positivity
  have hZr : Z ^ (1 / r) = ENNReal.ofReal (h ^ (-γ)) := by
    rw [hZ, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hh.le _) hr1, ← Real.rpow_mul hh.le]
    congr 2
    field_simp
  calc _ ≤ (ENNReal.ofReal (interpConst 2 p r) * (Ba + Bb) * Z *
        ∫⁻ x, sumSq f x ^ (r / 2)) ^ (1 / r) := by
        have hsum : Ba + Bb * Z ≤ (Ba + Bb) * Z := by
          rw [add_mul]
          exact add_le_add (le_mul_of_one_le_right zero_le hZ1) le_rfl
        refine ENNReal.rpow_le_rpow (hint.trans (mul_le_mul_left ?_ _)) hr1
        exact (mul_le_mul_right hsum _).trans_eq (mul_assoc _ _ _).symm
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr1, ENNReal.mul_rpow_of_nonneg _ Z hr1, hZr]

end Intermediate

/-- If the free wave estimate holds at `p = 2n/(n-1)` with every positive loss and on every angular
patch, then it holds for all `2 ≤ r ≤ p`. -/
theorem freeEstimate_of_critical {n : ℕ} (hn : 2 ≤ n) {φ : Space n → ℝ} {Ω K : Set (Space n)}
    (hφ : IsHomogeneousPhase φ Ω) (hK : IsAngularPatch K Ω)
    (h : ∀ K' : Set (Space n), IsAngularPatch K' Ω → ∀ γ : ℝ, 0 < γ →
      FreeEstimate φ K' (2 * n / (n - 1)) γ) {r γ : ℝ} (hr : 2 ≤ r) (hrp : r ≤ 2 * n / (n - 1))
    (hγ : 0 < γ) : FreeEstimate φ K r γ := by
  rcases hr.eq_or_lt with rfl | hr2
  · exact Intermediate.freeEstimate_mono_loss (freeEstimate_two hn hφ hK) hγ.le
  rcases hrp.eq_or_lt with rfl | hrp2
  · exact h K hK γ hγ
  exact Intermediate.freeEstimate_interior hn hφ hK h hr2 hrp2 hγ

end ReverseSquareKnapp
