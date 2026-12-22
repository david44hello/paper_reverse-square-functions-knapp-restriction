-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.FreeFromPeriodic.Kernel
public import ReverseSquareKnapp.Square.FreeFromPeriodic.Compare

/-! # Free and periodic waves through the same kernel -/

@[expose] public section

namespace ReverseSquareKnapp.FreePer

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap

variable {n : ℕ}

theorem integrable_kernel_mul (κ : 𝓢(Space n, ℂ)) (x : Space n) {u : Space n → ℂ}
    (hu : Continuous u) {B : ℝ} (hB : ∀ y, ‖u y‖ ≤ B) : Integrable fun y => κ (x - y) * u y := by
  have h1 : Integrable fun y => κ (x - y) := κ.integrable.comp_sub_left x
  have h2 : Continuous fun y => κ (x - y) := κ.continuous.comp (by fun_prop)
  refine (h1.norm.mul_const B).mono' (h2.mul hu).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul]
  gcongr
  exact hB y

theorem integral_kernel_character (κ : 𝓢(Space n, ℂ)) (x ξ : Space n) :
    ∫ y, κ (x - y) * cexp (I * (⟪y, ξ⟫ : ℝ)) =
      cexp (I * (⟪x, ξ⟫ : ℝ)) * 𝓕 (κ : Space n → ℂ) ((2 * Real.pi)⁻¹ • ξ) := by
  rw [← integral_sub_left_eq_self (fun y => κ (x - y) * cexp (I * (⟪y, ξ⟫ : ℝ))) volume x,
    Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [sub_sub_cancel, smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add, mul_comm]
  congr 2
  rw [inner_sub_left, inner_smul_right]
  have := Real.pi_pos.ne'
  have h1 : -2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪v, ξ⟫) = -⟪v, ξ⟫ := by
    field_simp
  rw [h1]
  push_cast
  ring

theorem two_pi_smul_inv (ξ : Space n) : (2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ) = ξ := by
  rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem periodicWave_eq_integral {φ : Space n → ℝ} {W : Set (Space n)} {κ : 𝓢(Space n, ℂ)}
    {h t : ℝ} (hκ : ∀ ζ : Space n, h • ((2 * Real.pi) • ζ) ∈ W →
      𝓕 (κ : Space n → ℂ) ζ = cexp (-(I * (t * φ ((2 * Real.pi) • ζ) : ℝ))))
    (Λ : Finset (Space n)) (hΛW : ∀ ξ ∈ Λ, h • ξ ∈ W) (a : Space n → ℂ) (x : Space n) :
    periodicWave φ Λ a t x = ∫ y, κ (x - y) * ∑ ξ ∈ Λ, a ξ * cexp (I * (⟪y, ξ⟫ : ℝ)) := by
  have h1 : ∀ y, κ (x - y) * ∑ ξ ∈ Λ, a ξ * cexp (I * (⟪y, ξ⟫ : ℝ)) =
      ∑ ξ ∈ Λ, a ξ * (κ (x - y) * cexp (I * (⟪y, ξ⟫ : ℝ))) := by
    intro y
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ξ _ => by ring
  simp_rw [h1]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun ξ hξ => ?_
    rw [integral_const_mul, integral_kernel_character, hκ _ (by
      rw [two_pi_smul_inv]
      exact hΛW ξ hξ), two_pi_smul_inv, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · intro ξ _
    refine (integrable_kernel_mul κ x (u := fun y => cexp (I * (⟪y, ξ⟫ : ℝ))) (by fun_prop)
      (B := 1) fun y => ?_).const_mul _
    rw [mul_comm I, norm_exp_ofReal_mul_I]

/-- The difference of the two waves as an integral against the kernel. -/
theorem wave_sub_eq {φ : Space n → ℝ} {W : Set (Space n)} {κ : 𝓢(Space n, ℂ)}
    {h t : ℝ} (hκ : ∀ ζ : Space n, h • ((2 * Real.pi) • ζ) ∈ W →
      𝓕 (κ : Space n → ℂ) ζ = cexp (-(I * (t * φ ((2 * Real.pi) • ζ) : ℝ))))
    (g : 𝓢(Space n, ℂ)) (hg : ∀ ζ, 𝓕 (g : Space n → ℂ) ζ ≠ 0 → h • ((2 * Real.pi) • ζ) ∈ W)
    (Λ : Finset (Space n)) (hΛW : ∀ ξ ∈ Λ, h • ξ ∈ W) (a : Space n → ℂ) {P : Space n → ℂ}
    (hP : ∀ y, P y = ∑ ξ ∈ Λ, a ξ * cexp (I * (⟪y, ξ⟫ : ℝ))) (x : Space n) :
    freeWave φ t g x - periodicWave φ Λ a t x = ∫ y, κ (x - y) * (g y - P y) := by
  have hPc : Continuous P := by
    rw [funext hP]
    fun_prop
  have hPB : ∀ y, ‖P y‖ ≤ ∑ ξ ∈ Λ, ‖a ξ‖ := by
    intro y
    rw [hP]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => ?_)
    rw [norm_mul, mul_comm I, norm_exp_ofReal_mul_I, mul_one]
  simp_rw [mul_sub]
  rw [integral_sub (integrable_kernel_mul κ x g.continuous (SchwartzMap.norm_le_seminorm ℝ g))
    (integrable_kernel_mul κ x hPc hPB), freeWave_eq_integral hκ g hg,
    periodicWave_eq_integral hκ Λ hΛW]
  simp_rw [hP]

/-- The free wave is jointly continuous. -/
theorem continuous_freeWave {φ : Space n → ℝ} {W : Set (Space n)} {κ : ℝ → 𝓢(Space n, ℂ)}
    {h : ℝ} (hκ : ∀ (t : ℝ) (ζ : Space n), h • ((2 * Real.pi) • ζ) ∈ W →
      𝓕 (κ t : Space n → ℂ) ζ = cexp (-(I * (t * φ ((2 * Real.pi) • ζ) : ℝ))))
    (g : 𝓢(Space n, ℂ)) (hg : ∀ ζ, 𝓕 (g : Space n → ℂ) ζ ≠ 0 → h • ((2 * Real.pi) • ζ) ∈ W) :
    Continuous fun z : Space n × ℝ => freeWave φ z.2 g z.1 := by
  have hgc : Continuous (𝓕 (g : Space n → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact SchwartzMap.continuous _
  have hgi : Integrable (𝓕 (g : Space n → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact SchwartzMap.integrable _
  simp only [freeWave, Real.fourierInv_eq]
  refine continuous_of_dominated (bound := fun ζ => ‖𝓕 (g : Space n → ℂ) ζ‖) (fun z => ?_)
    (fun z => Eventually.of_forall fun ζ => ?_) hgi.norm (Eventually.of_forall fun ζ => ?_)
  · have h1 : (fun ζ => Real.fourierChar ⟪ζ, z.1⟫ •
        (cexp (-(I * (z.2 * φ ((2 * Real.pi) • ζ) : ℝ))) * 𝓕 (g : Space n → ℂ) ζ)) =
        fun ζ => Real.fourierChar ⟪ζ, z.1⟫ •
          (𝓕 (κ z.2 : Space n → ℂ) ζ * 𝓕 (g : Space n → ℂ) ζ) := by
      ext ζ
      by_cases hζ : 𝓕 (g : Space n → ℂ) ζ = 0
      · rw [hζ, mul_zero, mul_zero]
      · rw [hκ _ ζ (hg ζ hζ)]
    have h2 : Continuous (𝓕 (κ z.2 : Space n → ℂ)) := by
      rw [← SchwartzMap.fourier_coe]
      exact SchwartzMap.continuous _
    have h3 : Continuous fun ζ : Space n => Real.fourierChar ⟪ζ, z.1⟫ :=
      Real.continuous_fourierChar.comp (by fun_prop)
    rw [h1]
    exact (h3.smul (h2.mul hgc)).aestronglyMeasurable
  · rw [Circle.norm_smul, norm_mul, ← mul_neg, ← ofReal_neg, mul_comm I, norm_exp_ofReal_mul_I,
      one_mul]
  · have h3 : Continuous fun z : Space n × ℝ => Real.fourierChar ⟪ζ, z.1⟫ :=
      Real.continuous_fourierChar.comp (by fun_prop)
    exact h3.smul (by fun_prop)

/-! ### Translations -/

/-- The translate `x ↦ f (x + v)`. -/
noncomputable def shift (v : Space n) (f : 𝓢(Space n, ℂ)) : 𝓢(Space n, ℂ) :=
  SchwartzMap.compSubConstCLM ℂ (-v) f

@[simp] theorem shift_apply (v : Space n) (f : 𝓢(Space n, ℂ)) (x : Space n) :
    shift v f x = f (x + v) := by
  rw [shift, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]

theorem fourier_shift (v : Space n) (f : 𝓢(Space n, ℂ)) (ζ : Space n) :
    𝓕 (shift v f : Space n → ℂ) ζ = Real.fourierChar ⟪v, ζ⟫ • 𝓕 (f : Space n → ℂ) ζ := by
  have h1 : (shift v f : Space n → ℂ) = (f : Space n → ℂ) ∘ fun x => x + v := by
    ext x
    simp
  rw [h1]
  exact congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ (Space n)) f v) ζ

theorem freeWave_shift (φ : Space n → ℝ) (t : ℝ) (v : Space n) (f : 𝓢(Space n, ℂ)) (x : Space n) :
    freeWave φ t (shift v f) x = freeWave φ t f (x + v) := by
  rw [freeWave, freeWave, Real.fourierInv_eq, Real.fourierInv_eq]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  simp only
  rw [fourier_shift, inner_add_right, AddChar.map_add_eq_mul, mul_smul_comm,
    real_inner_comm v ζ, smul_smul]

theorem fourierSupportedIn_shift {f : 𝓢(Space n, ℂ)} {P : Set (Space n)}
    (hf : FourierSupportedIn f P) (v : Space n) : FourierSupportedIn (shift v f) P := by
  intro ξ hξ
  refine hf ξ fun h0 => hξ ?_
  rw [fourier_shift, h0, smul_zero]

theorem squareFunction_shift {m : ℕ} (f : Fin m → 𝓢(Space n, ℂ)) (v x : Space n) :
    squareFunction (fun j => ⇑(shift v (f j))) x = squareFunction (fun j => ⇑(f j)) (x + v) := by
  simp [squareFunction]

/-- Powers of the norm as integrals. -/
theorem eLpNorm_rpow_eq {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {p : ℝ}
    (hp : 0 < p) {f : α → F} {μ : Measure α} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne',
    ENNReal.rpow_one]

end ReverseSquareKnapp.FreePer
