-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Interpolate
public import ReverseSquareKnapp.Energy.ModulationKernel
public import ReverseSquareKnapp.Energy.Kernel
public import ReverseSquareKnapp.Energy.AngularInput.Weight

/-! # Proposition 3.2 (1): the angular average of the squared input, with values in `ℓ²` -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-! ### Two general facts on integrals -/

theorem integral_le_of_lintegral_le_angularInput {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal c) : ∫ x, f x ∂μ ≤ c := by
  by_cases hi : Integrable f μ
  · rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf)] at h
    exact (ENNReal.ofReal_le_ofReal_iff hc).1 h
  · rwa [integral_undef hi]

theorem ofReal_integral_le_lintegral_angularInput {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf)]
  · rw [integral_undef hi]
    simp

/-- Minkowski's inequality in the form of a weighted Jensen inequality: if the `q`-th moments of
`g(·, b)` are at most `w(b)^q A`, then that of `∫ g(·, b) dν(b)` is at most `(∫ w dν)^q A`. -/
theorem lintegral_rpow_lintegral_le_angularInput {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {g : α → β → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) {w : β → ℝ≥0∞} (hw : Measurable w)
    (hw0 : ∀ b, w b ≠ 0) (hwt : ∀ b, w b ≠ ⊤) {q : ℝ} (hq : 1 ≤ q) {A : ℝ≥0∞}
    (h : ∀ b, ∫⁻ x, g x b ^ q ∂μ ≤ w b ^ q * A) :
    ∫⁻ x, (∫⁻ b, g x b ∂ν) ^ q ∂μ ≤ (∫⁻ b, w b ∂ν) ^ q * A := by
  have hq0 : 0 ≤ q := by linarith
  have hm : Measurable (Function.uncurry fun x b => w b * (g x b * (w b)⁻¹) ^ q) :=
    (hw.comp measurable_snd).mul ((hg.mul (hw.comp measurable_snd).inv).pow_const q)
  calc ∫⁻ x, (∫⁻ b, g x b ∂ν) ^ q ∂μ
      ≤ ∫⁻ x, (∫⁻ b, w b ∂ν) ^ (q - 1) * ∫⁻ b, w b * (g x b * (w b)⁻¹) ^ q ∂ν ∂μ := by
        refine lintegral_mono fun x => ?_
        have h1 : ∀ b, g x b = w b * (g x b * (w b)⁻¹) := by
          intro b
          rw [mul_left_comm, ENNReal.mul_inv_cancel (hw0 b) (hwt b), mul_one]
        have h2 : Measurable fun b => g x b * (w b)⁻¹ :=
          (hg.comp measurable_prodMk_left).mul hw.inv
        calc (∫⁻ b, g x b ∂ν) ^ q = (∫⁻ b, w b * (g x b * (w b)⁻¹) ∂ν) ^ q := by
              simp only [← h1]
          _ ≤ _ := lintegral_weight_rpow_le_torusConv hw.aemeasurable h2.aemeasurable hq
    _ = (∫⁻ b, w b ∂ν) ^ (q - 1) * ∫⁻ b, (∫⁻ x, w b * (g x b * (w b)⁻¹) ^ q ∂μ) ∂ν := by
        have hm' : Measurable fun x => ∫⁻ b, w b * (g x b * (w b)⁻¹) ^ q ∂ν :=
          hm.lintegral_prod_right'
        rw [lintegral_const_mul _ hm', lintegral_lintegral_swap hm.aemeasurable]
    _ ≤ (∫⁻ b, w b ∂ν) ^ (q - 1) * ∫⁻ b, w b * A ∂ν := by
        gcongr with b
        have h3 : ∀ x, w b * (g x b * (w b)⁻¹) ^ q = w b * (w b)⁻¹ ^ q * g x b ^ q := by
          intro x
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
          ring
        have h4 : (w b)⁻¹ ^ q * w b ^ q = 1 := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0, ENNReal.inv_mul_cancel (hw0 b) (hwt b),
            ENNReal.one_rpow]
        have h5 : Measurable fun x => g x b ^ q := (hg.comp measurable_prodMk_right).pow_const q
        simp only [h3]
        rw [lintegral_const_mul _ h5]
        calc w b * (w b)⁻¹ ^ q * ∫⁻ x, g x b ^ q ∂μ ≤ w b * (w b)⁻¹ ^ q * (w b ^ q * A) := by
              gcongr
              exact h b
          _ = w b * ((w b)⁻¹ ^ q * w b ^ q) * A := by ring
          _ = w b * A := by rw [h4, mul_one]
    _ = (∫⁻ b, w b ∂ν) ^ q * A := by
        rw [lintegral_mul_const _ hw, ← mul_assoc]
        congr 1
        nth_rw 2 [← ENNReal.rpow_one (∫⁻ b, w b ∂ν)]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]

/-! ### Families of trigonometric polynomials -/

/-- A finite family of trigonometric polynomials as a function with values in `ℂᴹ`. -/
noncomputable def trigVec {n M : ℕ} (Λ : Finset (Space n)) (c : Fin M → Space n → ℂ)
    (X : Space n) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun j => trigSum Λ (c j) X

theorem norm_sq_trigVec {n M : ℕ} (Λ : Finset (Space n)) (c : Fin M → Space n → ℂ)
    (X : Space n) : ‖trigVec Λ c X‖ ^ 2 = ∑ j, ‖trigSum Λ (c j) X‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

theorem continuous_trigVec {n M : ℕ} (Λ : Finset (Space n)) (c : Fin M → Space n → ℂ) :
    Continuous (trigVec Λ c) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => continuous_trigSum Λ (c j))

theorem norm_trigSum_le_angularInput {n : ℕ} (Λ : Finset (Space n)) (c : Space n → ℂ)
    (X : Space n) : ‖trigSum Λ c X‖ ≤ ∑ ξ ∈ Λ, ‖c ξ‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => ?_)
  rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem exists_norm_trigVec_le {n M : ℕ} (Λ : Finset (Space n)) (c : Fin M → Space n → ℂ) :
    ∃ B, ∀ X, ‖trigVec Λ c X‖ ≤ B := by
  refine ⟨√(∑ j, (∑ ξ ∈ Λ, ‖c j ξ‖) ^ 2), fun X => ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg (trigVec Λ c X)), norm_sq_trigVec]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_trigSum_le_angularInput Λ (c j) X) 2)

theorem latticePeriodic_trigVec {n M : ℕ} {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {Λ : Finset (Space n)} (hΛ : ∀ ξ ∈ Λ, ξ ∈ torusFrequencies O ℓ) (c : Fin M → Space n → ℂ) :
    LatticePeriodic O ℓ (trigVec Λ c) := fun X l => by
  unfold trigVec
  congr 1
  exact funext fun j => latticePeriodic_trigSum hℓ hΛ (c j) X l

/-- The modulation as a convolution. -/
theorem trigVec_twist_eq_conv {d M : ℕ} {Λ : Finset (Space (d + 1))} {k : Space (d + 1) → ℂ}
    (hk : Integrable k) {a : Space d}
    (hka : ∀ ξ ∈ Λ, ∫ y, k y * cexp (-(I * (⟪y, ξ⟫ : ℝ))) = cexp (I * (⟪a, slope ξ⟫ : ℝ)))
    (c : Fin M → Space (d + 1) → ℂ) (X : Space (d + 1)) :
    trigVec Λ (fun j => twist (0, a) (c j)) X = ∫ y, k y • trigVec Λ c (X - y) := by
  obtain ⟨B, hB⟩ := exists_norm_trigVec_le Λ c
  ext j
  have h1 := (EuclideanSpace.proj (𝕜 := ℂ) j : EuclideanSpace ℂ (Fin M) →L[ℂ] ℂ).integral_comp_comm
    (integrable_smul_torusConv hk (continuous_trigVec Λ c).measurable hB X)
  have h2 : (∫ y, k y • trigVec Λ c (X - y)) j = ∫ y, k y * trigSum Λ (c j) (X - y) := by
    simpa [trigVec] using h1.symm
  rw [h2, ← trigSum_eq_conv hk]
  change trigSum Λ (twist (0, a) (c j)) X = _
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  simp only [hka ξ hξ, twist, inner_zero_left, sub_zero]
  ring

theorem measurable_norm_sq_trigVec_twist {d M : ℕ} (Λ : Finset (Space (d + 1)))
    (c : Fin M → Space (d + 1) → ℂ) :
    Measurable (Function.uncurry fun (X : Space (d + 1)) (a : Space d) =>
      ENNReal.ofReal (‖trigVec Λ (fun j => twist (0, a) (c j)) X‖ ^ 2)) := by
  refine Measurable.ennreal_ofReal ?_
  simp only [norm_sq_trigVec, trigSum, twist]
  refine Continuous.measurable ?_
  fun_prop

/-- The `L^p` bound of one modulation. -/
theorem exists_integral_trigVec_twist_le {d : ℕ} (hd : 1 ≤ d) {κ₁ κ₂ Rv : ℝ} (hκ₁ : 0 < κ₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h ℓ : ℝ) (O : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1))
      (M : ℕ) (Λ : Finset (Space (d + 1))) (c : Fin M → Space (d + 1) → ℂ) (a : Space d), 0 < h →
      0 < ℓ → (∀ ξ ∈ Λ, ξ ∈ torusFrequencies O ℓ ∧ κ₁ ≤ h * height ξ ∧ h * height ξ ≤ κ₂ ∧
        ‖slope ξ‖ ≤ Rv) →
      ∫ X in torusCell O ℓ, ‖trigVec Λ (fun j => twist (0, a) (c j)) X‖ ^ (2 * (((d : ℝ) + 1) / d))
        ≤ C * (1 + ‖a‖) ^ (((d : ℝ) + 1) / d) *
          ∫ X in torusCell O ℓ, ‖trigVec Λ c X‖ ^ (2 * (((d : ℝ) + 1) / d)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set q : ℝ := ((d : ℝ) + 1) / d with hq
  have hq1 : q = 1 + 1 / d := by
    rw [hq]
    field_simp
  have hp : 2 < 2 * q := by
    have : 0 < 1 / (d : ℝ) := by positivity
    linarith
  obtain ⟨C₀, hC₀, H₀⟩ := exists_modulation_kernel (κ₂ := κ₂) (Rv := Rv) hd hκ₁
  obtain ⟨C₁, hC₁, H₁⟩ := integral_conv_interpolate hp
  refine ⟨C₁ * C₀ ^ (2 * q - 2), by positivity, fun h ℓ O M Λ c a hh hℓ hΛ => ?_⟩
  obtain ⟨k, hk, hkn, hk1, hka⟩ := H₀ h a hh
  have h1 : 0 < 1 + ‖a‖ := by positivity
  have h2 := H₁ (F := trigVec Λ c) hℓ hk (mul_pos hC₀ (Real.rpow_pos_of_pos h1 _)) hkn
    (fun ξ _ => hk1 ξ) (continuous_trigVec Λ c).measurable (exists_norm_trigVec_le Λ c)
    (latticePeriodic_trigVec hℓ (fun ξ hξ => (hΛ ξ hξ).1) c)
  simp only [← trigVec_twist_eq_conv hk (fun ξ hξ => hka ξ (hΛ ξ hξ).2.1 (hΛ ξ hξ).2.2.1
    (hΛ ξ hξ).2.2.2) c] at h2
  refine h2.trans (le_of_eq ?_)
  have h3 : ((d : ℝ) + 1) / 2 * (2 * q - 2) = q := by
    rw [hq]
    field_simp
    ring
  rw [Real.mul_rpow hC₀.le (by positivity), ← Real.rpow_mul h1.le, h3]
  ring

instance sFinite_angularMeasure (d : ℕ) (h ρ : ℝ) : SFinite (angularMeasure d h ρ) := by
  unfold angularMeasure
  infer_instance

/-- (3.6), with a sum of squares over a family, for `0 < ρ < 1/4` and frequencies in a fixed patch: at
`p = 2(d+1)/d` the angular average of the squares costs at most `C h^{-pρ}`. -/
theorem exists_angular_input {d : ℕ} (hd : 1 ≤ d) {κ₁ κ₂ Rv ρ : ℝ} (hκ₁ : 0 < κ₁) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 4) : ∃ C : ℝ, 0 < C ∧ ∀ (h ℓ : ℝ) (O : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1))
      (M : ℕ) (Λ : Finset (Space (d + 1))) (c : Fin M → Space (d + 1) → ℂ), 0 < h → h < 1 →
      0 < ℓ → (∀ ξ ∈ Λ, ξ ∈ torusFrequencies O ℓ ∧ κ₁ ≤ h * height ξ ∧ h * height ξ ≤ κ₂ ∧
        ‖slope ξ‖ ≤ Rv) →
      ∫ X in torusCell O ℓ, (∫ a, ∑ j, ‖trigSum Λ (twist (0, a) (c j)) X‖ ^ 2
          ∂(angularMeasure d h ρ)) ^ (((d : ℝ) + 1) / d)
        ≤ C * h ^ (-(2 * ((d : ℝ) + 1) / d * ρ)) *
          ∫ X in torusCell O ℓ, (∑ j, ‖trigSum Λ (c j) X‖ ^ 2) ^ (((d : ℝ) + 1) / d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨K, hK, HK⟩ := exists_lintegral_weight_angularMeasure hd hρ hρ'
  obtain ⟨C, hC, HC⟩ := exists_integral_trigVec_twist_le (κ₂ := κ₂) (Rv := Rv) hd hκ₁
  have hexp : ∀ h : ℝ, 0 < h → h ^ (-(2 * ((d : ℝ) + 1) / d * ρ)) =
      (h ^ (-(2 * ρ))) ^ (((d : ℝ) + 1) / d) := by
    intro h hh
    rw [← Real.rpow_mul hh.le]
    congr 1
    ring
  have hq1 : 1 ≤ ((d : ℝ) + 1) / d := by
    rw [le_div_iff₀ hd0]
    linarith
  set q : ℝ := ((d : ℝ) + 1) / d with hq
  have hq0 : 0 ≤ q := by linarith
  have hsq : ∀ {x : ℝ}, 0 ≤ x → (x ^ 2) ^ q = x ^ (2 * q) := by
    intro x hx
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
    norm_num
  refine ⟨K ^ q * C, by positivity, fun h ℓ O M Λ c hh hh1 hℓ hΛ => ?_⟩
  simp only [← norm_sq_trigVec, hsq (norm_nonneg _)]
  set J := ∫ X in torusCell O ℓ, ‖trigVec Λ c X‖ ^ (2 * q) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [hexp h hh]
  refine integral_le_of_lintegral_le_angularInput
    (fun X => Real.rpow_nonneg (integral_nonneg fun a => by positivity) _) (by positivity) ?_
  have hmom : ∀ a : Space d, ∫⁻ X in torusCell O ℓ,
      ENNReal.ofReal (‖trigVec Λ (fun j => twist (0, a) (c j)) X‖ ^ 2) ^ q ≤
        ENNReal.ofReal (1 + ‖a‖) ^ q * ENNReal.ofReal (C * J) := by
    intro a
    have h1 := ENNReal.ofReal_le_ofReal (HC h ℓ O M Λ c a hh hℓ hΛ)
    rw [ofReal_integral_norm_rpow_torusCell hℓ
      (continuous_trigVec Λ fun j => twist (0, a) (c j)).stronglyMeasurable
      (exists_norm_trigVec_le Λ _) (by positivity)] at h1
    calc _ = ∫⁻ X in torusCell O ℓ, ‖trigVec Λ (fun j => twist (0, a) (c j)) X‖ₑ ^ (2 * q) := by
          refine lintegral_congr fun X => ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0, hsq (norm_nonneg _),
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity), ofReal_norm]
      _ ≤ _ := h1
      _ = _ := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  calc ∫⁻ X in torusCell O ℓ, ENNReal.ofReal
        ((∫ a, ‖trigVec Λ (fun j => twist (0, a) (c j)) X‖ ^ 2 ∂(angularMeasure d h ρ)) ^ q)
      ≤ ∫⁻ X in torusCell O ℓ, (∫⁻ a, ENNReal.ofReal
          (‖trigVec Λ (fun j => twist (0, a) (c j)) X‖ ^ 2) ∂(angularMeasure d h ρ)) ^ q := by
        refine lintegral_mono fun X => ?_
        rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun a => by positivity) hq0]
        exact ENNReal.rpow_le_rpow
          (ofReal_integral_le_lintegral_angularInput fun a => by positivity) hq0
    _ ≤ (∫⁻ a, ENNReal.ofReal (1 + ‖a‖) ∂(angularMeasure d h ρ)) ^ q * ENNReal.ofReal (C * J) :=
        lintegral_rpow_lintegral_le_angularInput (measurable_norm_sq_trigVec_twist Λ c)
          (by fun_prop)
          (fun a => (ENNReal.ofReal_pos.2 (by positivity)).ne') (fun a => ENNReal.ofReal_ne_top)
          hq1 hmom
    _ ≤ ENNReal.ofReal (K * h ^ (-(2 * ρ))) ^ q * ENNReal.ofReal (C * J) := by
        gcongr
        exact HK h hh hh1
    _ = ENNReal.ofReal (K ^ q * C * (h ^ (-(2 * ρ))) ^ q * J) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0, ← ENNReal.ofReal_mul (by positivity),
          Real.mul_rpow hK.le (by positivity)]
        congr 1
        ring

end ReverseSquareKnapp
