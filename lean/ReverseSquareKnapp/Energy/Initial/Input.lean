-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Initial.DensityBound
public import ReverseSquareKnapp.Energy.AngularInput
public import ReverseSquareKnapp.Energy.TorusConv

/-! # The integral of the envelope of the angular average -/
@[expose] public section

namespace ReverseSquareKnapp.InitialStep

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

variable {n : ℕ}

/-- Young's inequality for nonnegative functions. -/
theorem conv_rpow_le {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} (hℓ : 0 < ℓ) {J F : Space n → ℝ}
    (hJ : Integrable J) (hJ0 : ∀ x, 0 ≤ J x) (hJ1 : ∫ x, J x = 1) (hF : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) {B : ℝ} (hFB : ∀ x, F x ≤ B) (hFp : LatticePeriodic O ℓ F) {p : ℝ}
    (hp : 1 ≤ p) :
    ∫ x in torusCell O ℓ, (∫ y, J y * F (x - y)) ^ p ≤ ∫ x in torusCell O ℓ, F x ^ p := by
  have h1 := integral_conv_rpow_le (E := ℂ) (O := O) hℓ (k := fun y => (J y : ℂ)) hJ.ofReal
    (F := fun x => (F x : ℂ)) (Complex.measurable_ofReal.comp hF)
    ⟨B, fun x => by rw [Complex.norm_real, Real.norm_of_nonneg (hF0 x)]; exact hFB x⟩
    (fun x k => by simp only [hFp x k]) hp
  have e1 : ∀ x, ‖∫ y, (J y : ℂ) • (F (x - y) : ℂ)‖ = ∫ y, J y * F (x - y) := fun x => by
    have e2 : ∫ y, (J y : ℂ) • (F (x - y) : ℂ) = ((∫ y, J y * F (x - y) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp)
    rw [e2, Complex.norm_real, Real.norm_of_nonneg
      (integral_nonneg fun y => mul_nonneg (hJ0 _) (hF0 _))]
  have e3 : ∫ y, ‖(J y : ℂ)‖ = 1 := by
    rw [← hJ1]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      simp only [Complex.norm_real, Real.norm_of_nonneg (hJ0 y)])
  have e4 : ∀ x, ‖(F x : ℂ)‖ = F x := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hF0 x)]
  simp only [e1, e3, e4, Real.one_rpow, one_mul] at h1
  exact h1

/-- A bounded measurable function is integrable on the cell. -/
theorem integrableOn_cell (O : Space n ≃ₗᵢ[ℝ] Space n) {ℓ : ℝ} (hℓ : 0 < ℓ) {F : Space n → ℝ}
    (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x) {B : ℝ} (hFB : ∀ x, F x ≤ B) :
    IntegrableOn F (torusCell O ℓ) := by
  refine Measure.integrableOn_of_bounded (M := B)
    (by rw [(torusCell_basic O hℓ).1]; exact ENNReal.ofReal_ne_top)
    hF.aestronglyMeasurable (Eventually.of_forall fun X => ?_)
  rw [Real.norm_of_nonneg (hF0 X)]
  exact hFB X

/-- If a nonnegative function has mean one, then the integral of its power is at least a quarter of the
volume. -/
theorem volume_le_four_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ)
    (hfp : Integrable (fun x => f x ^ p) μ) (h1 : ∫ x, f x ∂μ = μ.real univ) :
    μ.real univ ≤ 4 * ∫ x, f x ^ p ∂μ := by
  have h2 : ∀ x, f x ≤ 1 / 2 + 2 * f x ^ p := fun x => by
    rcases le_or_gt (f x) (1 / 2) with h | h
    · have := Real.rpow_nonneg (hf0 x) p
      linarith
    · have h3 : (0 : ℝ) < f x := by linarith
      have h4 : f x ^ p = f x ^ (p - 1) * f x := by
        rw [← Real.rpow_add_one h3.ne']
        congr 1
        ring
      have h5 : (1 / 2 : ℝ) ≤ f x ^ (p - 1) := by
        calc (1 / 2 : ℝ) = (1 / 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 2) ^ (p - 1) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
          _ ≤ f x ^ (p - 1) := Real.rpow_le_rpow (by norm_num) h.le (by linarith)
      rw [h4]
      nlinarith
  have h6 := integral_mono hf ((integrable_const (1 / 2 : ℝ)).add (hfp.const_mul 2)) h2
  have h7 : ∫ x, (1 / 2 + 2 * f x ^ p) ∂μ = 1 / 2 * μ.real univ + 2 * ∫ x, f x ^ p ∂μ := by
    rw [integral_add (integrable_const _) (hfp.const_mul 2), integral_const, integral_const_mul,
      smul_eq_mul, mul_comm (μ.real univ)]
  have h8 : ∫ x, f x ∂μ ≤ ∫ x, (1 / 2 + 2 * f x ^ p) ∂μ := h6
  rw [h7, h1] at h8
  linarith

/-- The convexity bound for a power of a sum with one. -/
theorem add_one_rpow_le {t p : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ p) (hp2 : p ≤ 2) :
    (t + 1) ^ p ≤ 4 * (t ^ p + 1) := by
  have h1 : 0 ≤ t ^ p := Real.rpow_nonneg ht p
  have h4 : (2 : ℝ) ^ p ≤ 4 := by
    calc (2 : ℝ) ^ p ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hp2
      _ = 4 := by norm_num
  rcases le_total t 1 with h | h
  · calc (t + 1) ^ p ≤ 2 ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp
      _ ≤ 4 * (t ^ p + 1) := by linarith
  · calc (t + 1) ^ p ≤ (2 * t) ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp
      _ = 2 ^ p * t ^ p := Real.mul_rpow (by norm_num) ht
      _ ≤ 4 * t ^ p := by gcongr
      _ ≤ _ := by linarith

/-! ### The integral of the envelope -/

theorem sqrt_rpow_two_mul {t q : ℝ} (ht : 0 ≤ t) : √t ^ (2 * q) = t ^ q := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht]
  congr 1
  ring

section
variable {d M : ℕ}

theorem continuous_sum_sq (Λ : Finset (Space (d + 1))) (c : Fin M → Space (d + 1) → ℂ) :
    Continuous fun X => ∑ j, ‖trigSum Λ (c j) X‖ ^ 2 :=
  continuous_finsetSum _ fun j _ => continuous_trigSum_sq Λ (c j)

theorem sum_sq_le (Λ : Finset (Space (d + 1))) (c : Fin M → Space (d + 1) → ℂ) (X : Space (d + 1)) :
    ∑ j, ‖trigSum Λ (c j) X‖ ^ 2 ≤ ∑ j, (∑ ξ ∈ Λ, ‖c j ξ‖) ^ 2 :=
  Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_trigSum_le _ _ _) 2

/-- Integrability of the powers of the square function on the cell. -/
theorem integrableOn_sum_sq_rpow (O : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (Λ : Finset (Space (d + 1))) (c : Fin M → Space (d + 1) → ℂ) {q : ℝ} (hq : 0 ≤ q) :
    IntegrableOn (fun X => (∑ j, ‖trigSum Λ (c j) X‖ ^ 2) ^ q) (torusCell O ℓ) :=
  integrableOn_cell O hℓ (((continuous_sum_sq Λ c).rpow_const fun _ => Or.inr hq).measurable)
    (fun X => Real.rpow_nonneg (by positivity) _)
    fun X => Real.rpow_le_rpow (by positivity) (sum_sq_le Λ c X) hq

/-- The time multiplier in the norm of the square function. -/
theorem time_rpow_le {O : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {Λ : Finset (Space (d + 1))} (hΛ : ∀ ξ ∈ Λ, ξ ∈ torusFrequencies O ℓ)
    (c : Fin M → Space (d + 1) → ℂ) {f : Space d → ℝ} {T A q h : ℝ} (hq : 1 ≤ q) (hA : 0 ≤ A)
    (hh : 0 < h)
    (hker : ∀ X, √(∑ j, ‖periodicWave (chartPhase f) Λ (c j) T X‖ ^ 2) ≤
      A * ∫ y, bump (d + 1) h y * √(∑ j, ‖trigSum Λ (c j) (X - y)‖ ^ 2)) :
    ∫ X in torusCell O ℓ, (∑ j, ‖trigSum Λ (phaseCoef f T (c j)) X‖ ^ 2) ^ q ≤
      A ^ (2 * q) * ∫ X in torusCell O ℓ, (∑ j, ‖trigSum Λ (c j) X‖ ^ 2) ^ q := by
  obtain ⟨C, -, H⟩ := exists_bump_bounds (d + 1)
  obtain ⟨hsm, hpos, hint, hone, -⟩ := H h hh
  set g : Space (d + 1) → ℝ := fun X => √(∑ j, ‖trigSum Λ (c j) X‖ ^ 2) with hg
  have hgc : Continuous g := (continuous_sum_sq Λ c).sqrt
  have hg0 : ∀ X, 0 ≤ g X := fun X => Real.sqrt_nonneg _
  have hgB : ∀ X, g X ≤ √(∑ j, (∑ ξ ∈ Λ, ‖c j ξ‖) ^ 2) := fun X =>
    Real.sqrt_le_sqrt (sum_sq_le Λ c X)
  have hgp : LatticePeriodic O ℓ g := fun X k => by
    simp only [hg, latticePeriodic_trigSum hℓ hΛ _ X k]
  have h0q : 0 ≤ q := zero_le_one.trans hq
  have hconv0 : ∀ X, 0 ≤ ∫ y, bump (d + 1) h y * g (X - y) := fun X =>
    integral_nonneg fun y => mul_nonneg (hpos _).le (hg0 _)
  have hY := conv_rpow_le (p := 2 * q) hℓ hint (fun x => (hpos x).le) hone hgc.measurable hg0 hgB hgp
    (by linarith)
  have hconvB : ∀ X, ∫ y, bump (d + 1) h y * g (X - y) ≤ √(∑ j, (∑ ξ ∈ Λ, ‖c j ξ‖) ^ 2) := fun X => by
    calc ∫ y, bump (d + 1) h y * g (X - y)
        ≤ ∫ y, bump (d + 1) h y * √(∑ j, (∑ ξ ∈ Λ, ‖c j ξ‖) ^ 2) := by
          refine integral_mono (integrable_mul_bounded hint hgc.measurable
            (fun x => by rw [abs_of_nonneg (hg0 x)]; exact hgB x) X) (hint.mul_const _) fun y => ?_
          exact mul_le_mul_of_nonneg_left (hgB _) (hpos y).le
      _ = _ := by rw [integral_mul_const, hone, one_mul]
  have hconvm : Measurable fun X => ∫ y, bump (d + 1) h y * g (X - y) := by
    have h1 : Continuous fun p : Space (d + 1) × Space (d + 1) =>
        bump (d + 1) h p.2 * g (p.1 - p.2) :=
      (hsm.continuous.comp continuous_snd).mul (hgc.comp (continuous_fst.sub continuous_snd))
    exact (h1.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
  calc ∫ X in torusCell O ℓ, (∑ j, ‖trigSum Λ (phaseCoef f T (c j)) X‖ ^ 2) ^ q
      ≤ ∫ X in torusCell O ℓ, A ^ (2 * q) * (∫ y, bump (d + 1) h y * g (X - y)) ^ (2 * q) := by
        refine setIntegral_mono (integrableOn_sum_sq_rpow O hℓ Λ _ h0q) ?_ fun X => ?_
        · refine Integrable.const_mul (integrableOn_cell O hℓ (hconvm.pow_const _)
            (fun X => Real.rpow_nonneg (hconv0 X) _) fun X =>
              Real.rpow_le_rpow (hconv0 X) (hconvB X) (by linarith)) _
        · simp only [trigSum_phaseCoef]
          rw [← sqrt_rpow_two_mul (by positivity), ← Real.mul_rpow hA (hconv0 X)]
          exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (hker X) (by linarith)
    _ ≤ A ^ (2 * q) * ∫ X in torusCell O ℓ, g X ^ (2 * q) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hY (Real.rpow_nonneg hA _)
    _ = _ := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun X => ?_)
        exact sqrt_rpow_two_mul (by positivity)

/-- The integral of the power `p / 2` of the envelope of the angular average, for times `|T| ≤ CR b`. -/
theorem exists_envelope_integral (hd : 1 ≤ d) {P : Params} (hP : P.Valid) (CR : ℝ) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ →
      ∑ j, ∑ ξ ∈ S.Λ, ‖S.c j ξ‖ ^ 2 = 1 → ∀ T s : ℝ, |T| ≤ CR * S.b → 0 < s →
        ∫ X in torusCell S.O S.ℓ, envelope s (setupAvg S T) X ^ (((d : ℝ) + 1) / d) ≤
          C * S.h ^ (-((2 * d + 6 : ℝ) * (2 * (((d : ℝ) + 1) / d)) * P.ε +
            2 * ((d : ℝ) + 1) / d * P.ρ)) *
            ∫ X in torusCell S.O S.ℓ, (∑ j, ‖trigSum S.Λ (S.c j) X‖ ^ 2) ^ (((d : ℝ) + 1) / d) := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_angular_input (κ₂ := P.κ₂) (Rv := P.Cv) hd hP.κ₁_pos hP.ρ_pos hP.ρ_lt
  obtain ⟨C₂, h₂, hC₂, hh₂, hh₂1, H₂⟩ := exists_time_multiplier hd hP
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set q : ℝ := ((d : ℝ) + 1) / d with hq
  have hq1 : 1 ≤ q := by rw [hq, one_le_div hd0]; linarith
  have hq2 : q ≤ 2 := by
    rw [hq, div_le_iff₀ hd0]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hq0 : 0 ≤ q := zero_le_one.trans hq1
  set A₀ : ℝ := C₂ * (1 + |CR|) ^ (2 * d + 6) with hA₀
  have hA₀0 : 0 < A₀ := by positivity
  refine ⟨4 * C₁ * A₀ ^ (2 * q) + 16, h₂, by positivity, hh₂, hh₂1, fun S hS hmass T s hT hs => ?_⟩
  have hh := hS.h_pos
  have hh1 : S.h < 1 := hS.h_lt.trans hh₂1
  have hℓ : 0 < S.ℓ := by rw [hS.ℓ_eq]; exact hP.ℓ_pos
  have hρ : 0 < S.ρ := by rw [hS.ρ_eq]; exact hP.ρ_pos
  have hρ' : S.ρ < 1 / 4 := by rw [hS.ρ_eq]; exact hP.ρ_lt
  have := isFiniteMeasure_angular hd hρ hρ' hh hh1
  obtain ⟨hvol, hmeas, -⟩ := torusCell_basic S.O hℓ
  have hfin : IsFiniteMeasure (volume.restrict (torusCell S.O S.ℓ)) :=
    ⟨by rw [Measure.restrict_apply_univ, hvol]; exact ENNReal.ofReal_lt_top⟩
  have hfreq : ∀ ξ ∈ S.Λ, P.κ₁ ≤ S.h * height ξ ∧ S.h * height ξ ≤ P.κ₂ ∧
      ‖slope ξ‖ ≤ P.Cv * S.h ^ P.ε := fun ξ hξ =>
    ⟨(hS.height_mem ξ hξ).1, (hS.height_mem ξ hξ).2, hS.slope_le ξ hξ⟩
  set F := setupAvg S T with hF
  have hFm : Measurable F := measurable_angAvg S.Λ _
  have hF0 : ∀ X, 0 ≤ F X := angAvg_nonneg S.Λ _
  have hFB := angAvg_le (h := S.h) (ρ := S.ρ) S.Λ fun j => phaseCoef S.f T (S.c j)
  change ∀ X, F X ≤ _ at hFB
  have hFp : LatticePeriodic S.O S.ℓ F := angAvg_periodic S.Λ _ hℓ hS.lattice
  set I := ∫ X in torusCell S.O S.ℓ, (∑ j, ‖trigSum S.Λ (S.c j) X‖ ^ 2) ^ q with hI
  have hI0 : 0 ≤ I := integral_nonneg fun X => Real.rpow_nonneg (by positivity) _
  -- Young
  obtain ⟨C₃, -, H₃⟩ := exists_bump_bounds (d + 1)
  obtain ⟨-, hpos, hint, hone, -⟩ := H₃ s hs
  have a1 : ∫ X in torusCell S.O S.ℓ, envelope s F X ^ q ≤
      ∫ X in torusCell S.O S.ℓ, (F X + 1) ^ q :=
    conv_rpow_le (F := fun X => F X + 1) hℓ hint (fun x => (hpos x).le) hone (hFm.add_const 1)
      (fun X => by linarith [hF0 X]) (fun X => add_le_add_left (hFB X) 1)
      (fun X k => by simp only [hFp X k]) hq1
  have hFq : IntegrableOn (fun X => F X ^ q) (torusCell S.O S.ℓ) :=
    integrableOn_cell S.O hℓ (hFm.pow_const _) (fun X => Real.rpow_nonneg (hF0 X) _)
      fun X => Real.rpow_le_rpow (hF0 X) (hFB X) hq0
  have hF1q : IntegrableOn (fun X => (F X + 1) ^ q) (torusCell S.O S.ℓ) :=
    integrableOn_cell S.O hℓ ((hFm.add_const 1).pow_const _)
      (fun X => Real.rpow_nonneg (by linarith [hF0 X]) _)
      fun X => Real.rpow_le_rpow (by linarith [hF0 X]) (add_le_add_left (hFB X) 1) hq0
  set v := (volume.restrict (torusCell S.O S.ℓ)).real univ with hv
  have a2 : ∫ X in torusCell S.O S.ℓ, (F X + 1) ^ q ≤
      4 * (∫ X in torusCell S.O S.ℓ, F X ^ q) + 4 * v := by
    have b1 : ∫ X in torusCell S.O S.ℓ, 4 * (F X ^ q + 1) =
        4 * (∫ X in torusCell S.O S.ℓ, F X ^ q) + 4 * v := by
      rw [integral_const_mul, integral_add hFq (integrable_const _), integral_const, smul_eq_mul,
        mul_one, mul_add]
    rw [← b1]
    exact setIntegral_mono hF1q ((hFq.add (integrable_const _)).const_mul 4) fun X =>
      add_one_rpow_le (hF0 X) hq0 hq2
  -- the angular input
  have a3 : ∫ X in torusCell S.O S.ℓ, F X ^ q ≤ C₁ * S.h ^ (-(2 * ((d : ℝ) + 1) / d * P.ρ)) *
      ∫ X in torusCell S.O S.ℓ, (∑ j, ‖trigSum S.Λ (phaseCoef S.f T (S.c j)) X‖ ^ 2) ^ q := by
    have b1 := H₁ S.h S.ℓ S.O S.M S.Λ (fun j => phaseCoef S.f T (S.c j)) hh hh1 hℓ fun ξ hξ =>
      ⟨hS.lattice ξ hξ, (hfreq ξ hξ).1, (hfreq ξ hξ).2.1, (hfreq ξ hξ).2.2.trans
        (mul_le_of_le_one_right hP.Cv_nonneg (Real.rpow_le_one hh.le hh1.le hP.ε_pos.le))⟩
    rw [← hS.ρ_eq] at b1 ⊢
    exact b1
  -- the time multiplier
  set A : ℝ := C₂ * (1 + |T| / S.h) ^ (2 * d + 6) with hA
  have hA0 : 0 ≤ A := by positivity
  have a4 := time_rpow_le hℓ hS.lattice S.c (f := S.f) (T := T) hq1 hA0 hh fun X =>
    H₂ S.f S.L hS.chart S.h T S.M S.Λ S.c X hh hS.h_lt hfreq
  have hhε : 1 ≤ S.h ^ (-P.ε) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh1.le
    (by linarith [hP.ε_pos])
  have a5 : A ≤ A₀ * S.h ^ (-((2 * d + 6 : ℝ) * P.ε)) := by
    have b1 : |T| / S.h ≤ |CR| * S.h ^ (-P.ε) := by
      rw [div_le_iff₀ hh]
      have b2 : S.b = S.h ^ (-P.ε) * S.h := by
        rw [Setup.b, hS.ε_eq, ← Real.rpow_add_one hh.ne']
        congr 1
        ring
      calc |T| ≤ CR * S.b := hT
        _ ≤ |CR| * S.b := by
            have : 0 ≤ S.b := by rw [Setup.b]; positivity
            exact mul_le_mul_of_nonneg_right (le_abs_self CR) this
        _ = _ := by rw [b2]; ring
    have b3 : 1 + |T| / S.h ≤ (1 + |CR|) * S.h ^ (-P.ε) := by
      have := abs_nonneg CR
      nlinarith
    calc A ≤ C₂ * ((1 + |CR|) * S.h ^ (-P.ε)) ^ (2 * d + 6) := by
          rw [hA]
          gcongr
      _ = A₀ * (S.h ^ (-P.ε)) ^ (2 * d + 6) := by rw [mul_pow, hA₀]; ring
      _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]
          congr 2
          push_cast
          ring
  have a6 : A ^ (2 * q) ≤ A₀ ^ (2 * q) * S.h ^ (-((2 * d + 6 : ℝ) * (2 * q) * P.ε)) := by
    calc A ^ (2 * q) ≤ (A₀ * S.h ^ (-((2 * d + 6 : ℝ) * P.ε))) ^ (2 * q) :=
          Real.rpow_le_rpow hA0 a5 (by linarith)
      _ = _ := by
          rw [Real.mul_rpow hA₀0.le (Real.rpow_nonneg hh.le _), ← Real.rpow_mul hh.le]
          congr 2
          ring
  -- the volume
  have a7 : v ≤ 4 * I := by
    refine volume_le_four_mul hq1 hq2 (fun X => by positivity) ?_
      (integrableOn_sum_sq_rpow S.O hℓ S.Λ S.c hq0) ?_
    · have := integrableOn_sum_sq_rpow S.O hℓ S.Λ S.c zero_le_one
      simp only [Real.rpow_one] at this
      exact this
    · rw [integral_finsetSum]
      · simp only [integral_norm_sq_trigSum S.O hℓ hS.lattice]
        rw [← Finset.mul_sum, hmass, mul_one, measureReal_restrict_apply_univ, measureReal_def, hvol,
          ENNReal.toReal_ofReal (by positivity)]
      · intro j _
        exact integrableOn_cell S.O hℓ (continuous_trigSum_sq S.Λ (S.c j)).measurable
          (fun X => by positivity) fun X =>
            pow_le_pow_left₀ (norm_nonneg _) (norm_trigSum_le S.Λ (S.c j) X) 2
  set e₁ : ℝ := (2 * d + 6 : ℝ) * (2 * q) * P.ε with he₁
  set e₂ : ℝ := 2 * ((d : ℝ) + 1) / d * P.ρ with he₂
  have he₁0 : 0 ≤ e₁ := by have := hP.ε_pos; positivity
  have he₂0 : 0 ≤ e₂ := by have := hP.ρ_pos; positivity
  have hsplit : S.h ^ (-(e₁ + e₂)) = S.h ^ (-e₁) * S.h ^ (-e₂) := by
    rw [← Real.rpow_add hh]
    congr 1
    ring
  have hone' : 1 ≤ S.h ^ (-(e₁ + e₂)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh1.le (by linarith)
  calc ∫ X in torusCell S.O S.ℓ, envelope s F X ^ q
      ≤ 4 * (∫ X in torusCell S.O S.ℓ, F X ^ q) + 4 * v := a1.trans a2
    _ ≤ 4 * (C₁ * S.h ^ (-e₂) * (A₀ ^ (2 * q) * S.h ^ (-e₁) * I)) + 4 * (4 * I) := by
        have c1 := a4.trans (mul_le_mul_of_nonneg_right a6 hI0)
        have c2 : 0 ≤ C₁ * S.h ^ (-e₂) := by positivity
        have c3 := a3.trans (mul_le_mul_of_nonneg_left c1 c2)
        linarith
    _ = 4 * C₁ * A₀ ^ (2 * q) * S.h ^ (-(e₁ + e₂)) * I + 16 * 1 * I := by rw [hsplit]; ring
    _ ≤ 4 * C₁ * A₀ ^ (2 * q) * S.h ^ (-(e₁ + e₂)) * I + 16 * S.h ^ (-(e₁ + e₂)) * I := by gcongr
    _ = _ := by ring

end

end ReverseSquareKnapp.InitialStep
