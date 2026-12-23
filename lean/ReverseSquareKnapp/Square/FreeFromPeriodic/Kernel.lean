-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.FreeFromPeriodic.Phase
public import ReverseSquareKnapp.Square.FreeFromPeriodic.Weight

/-! # The kernel of the frequency localized propagator -/

@[expose] public section

namespace ReverseSquareKnapp.FreePer

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap Manifold

variable {n : ℕ}

theorem exists_smooth_cutoff {W Ω : Set (Space n)} (hW : IsCompact W) (hΩ : IsOpen Ω)
    (hWΩ : W ⊆ Ω) :
    ∃ ψ : Space n → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω ∧
      ∀ x ∈ W, ψ x = 1 := by
  obtain ⟨V, hV, hWV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure hW hΩ hWΩ
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞))
    𝓘(ℝ, Space n) hV.isClosed_compl hW.isClosed
    (disjoint_left.2 fun x hx hxW => hx (hWV hxW))
  have hsupp : Function.support f ⊆ V := fun x hx => by
    by_contra h
    exact hx (hf0 h)
  exact ⟨f, f.contMDiff.contDiff, hVc.of_isClosed_subset (isClosed_tsupport _)
    (closure_mono hsupp), (closure_mono hsupp).trans hVΩ, fun x hx => hf1 hx⟩

/-- A function smooth near a compact set agrees there with a smooth compactly supported function. -/
theorem exists_smooth_extension {φ : Space n → ℝ} {W Ω : Set (Space n)} (hW : IsCompact W)
    (hΩ : IsOpen Ω) (hWΩ : W ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) :
    ∃ Φ : Space n → ℝ, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧ ∀ x ∈ W, Φ x = φ x := by
  obtain ⟨ψ, hψ, hψc, hψΩ, hψ1⟩ := exists_smooth_cutoff hW hΩ hWΩ
  refine ⟨fun x => ψ x * φ x, ?_, hψc.mul_right, fun x hx => by simp only [hψ1 x hx, one_mul]⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ω
  · exact hψ.contDiffAt.mul (hφ.contDiffAt (hΩ.mem_nhds hx))
  · have h1 : (fun x => ψ x * φ x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hψΩ h)] with y hy
      rw [hy, Pi.zero_apply, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq h1

/-- The symbol `e^{-i (t/h) φ(2πhζ)} ψ(2πhζ)`. -/
noncomputable def sym (φ ψ : Space n → ℝ) (h t : ℝ) (ζ : Space n) : ℂ :=
  cexp (-(I * (t / h * φ ((2 * Real.pi * h) • ζ) : ℝ))) * (ψ ((2 * Real.pi * h) • ζ) : ℂ)

theorem contDiff_sym {φ ψ : Space n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (h t : ℝ) :
    ContDiff ℝ ∞ (sym φ ψ h t) := by
  have h1 : ContDiff ℝ ∞ fun ζ : Space n => (2 * Real.pi * h) • ζ := contDiff_const_smul _
  have h2 : ContDiff ℝ ∞ fun ζ : Space n => ((t / h * φ ((2 * Real.pi * h) • ζ) : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp (contDiff_const.mul (hφ.comp h1))
  exact ((contDiff_const.mul h2).neg.cexp).mul (ofRealCLM.contDiff.comp (hψ.comp h1))

theorem hasCompactSupport_sym {φ ψ : Space n → ℝ} (hψ : HasCompactSupport ψ) {h : ℝ} (hh : 0 < h)
    (t : ℝ) : HasCompactSupport (sym φ ψ h t) := by
  have h0 : 2 * Real.pi * h ≠ 0 := by positivity
  have h1 : HasCompactSupport fun ζ : Space n => (ψ ((2 * Real.pi * h) • ζ) : ℂ) :=
    (hψ.comp_smul h0).comp_left (g := fun y : ℝ => (y : ℂ)) (by simp)
  exact h1.mul_left

open Classical in
/-- The kernel of the localized propagator at time `t`, as a Schwartz function. -/
noncomputable def ker (φ ψ : Space n → ℝ) (h t : ℝ) : 𝓢(Space n, ℂ) :=
  if H : HasCompactSupport (sym φ ψ h t) ∧ ContDiff ℝ ∞ (sym φ ψ h t) then
    𝓕⁻ (H.1.toSchwartzMap H.2) else 0

section
variable {φ ψ : Space n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
  (hψc : HasCompactSupport ψ) {h : ℝ} (hh : 0 < h)
include hφ hψ hψc hh

theorem ker_eq (t : ℝ) : ⇑(ker φ ψ h t) = 𝓕⁻ (sym φ ψ h t) := by
  have H : HasCompactSupport (sym φ ψ h t) ∧ ContDiff ℝ ∞ (sym φ ψ h t) :=
    ⟨hasCompactSupport_sym hψc hh t, contDiff_sym hφ hψ h t⟩
  rw [ker, dite_eq_left_of_eq_true (eq_true H), SchwartzMap.fourierInv_coe]
  rfl

theorem fourier_ker (t : ℝ) : 𝓕 (ker φ ψ h t : Space n → ℂ) = sym φ ψ h t := by
  have H : HasCompactSupport (sym φ ψ h t) ∧ ContDiff ℝ ∞ (sym φ ψ h t) :=
    ⟨hasCompactSupport_sym hψc hh t, contDiff_sym hφ hψ h t⟩
  rw [ker, dite_eq_left_of_eq_true (eq_true H), ← SchwartzMap.fourier_coe,
    FourierTransform.fourier_fourierInv_eq]
  rfl

theorem ker_apply (t : ℝ) (X : Space n) : ker φ ψ h t X = |((2 * Real.pi * h) ^ n)⁻¹| •
    ∫ η, cexp (I * ((⟪X, η⟫ - t * φ η) / h : ℝ)) * (ψ η : ℂ) := by
  have h1 := Measure.integral_comp_smul (volume : Measure (Space n))
    (fun η => cexp (I * ((⟪X, η⟫ - t * φ η) / h : ℝ)) * (ψ η : ℂ)) (2 * Real.pi * h)
  rw [finrank_euclideanSpace_fin] at h1
  rw [← h1, ker_eq hφ hψ hψc hh, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [sym, smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [inner_smul_right, real_inner_comm]
  have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  push_cast
  field_simp
  ring

theorem norm_ker_le (t : ℝ) (X : Space n) :
    ‖ker φ ψ h t X‖ ≤ (∫ η, ‖(ψ η : ℂ)‖) * h⁻¹ ^ n := by
  rw [ker_apply hφ hψ hψc hh, norm_smul, Real.norm_eq_abs, abs_abs, mul_comm]
  have hpi := Real.pi_gt_three
  gcongr
  · refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    simp only
    rw [norm_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul]
  · rw [abs_of_pos (by positivity), inv_pow]
    gcongr
    nlinarith

end

theorem exists_norm_ker_le_of_far {φ ψ : Space n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∃ D : ℝ, 0 < D ∧ ∀ A : ℕ, ∃ C : ℝ, ∀ h : ℝ, 0 < h → h < 1 → ∀ t : ℝ, |t| ≤ 1 →
      ∀ X : Space n, D ≤ ‖X‖ → ‖ker φ ψ h t X‖ ≤ C * h ^ A * wtr X := by
  obtain ⟨V, hV⟩ := (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hφc.fderiv (𝕜 := ℝ))
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV 0)
  set D : ℝ := 2 * V + 1 with hD
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  refine ⟨D, hD0, fun A => ?_⟩
  set Q : Set (Space n × ℝ) := Metric.sphere 0 1 ×ˢ Icc (-D⁻¹) D⁻¹ with hQ
  have hQ0 : ∀ q ∈ Q, ∀ η, dirDeriv φ (η, q) ≠ 0 := by
    rintro ⟨e, s⟩ ⟨he, hs⟩ η
    have he1 : ‖e‖ = 1 := by simpa using he
    have hs1 : |s| ≤ D⁻¹ := abs_le.2 hs
    have h1 : |fderiv ℝ φ η e| ≤ V := by
      have := (fderiv ℝ φ η).le_of_opNorm_le (hV η) e
      rwa [he1, mul_one, Real.norm_eq_abs] at this
    have h2 : |s * fderiv ℝ φ η e| ≤ D⁻¹ * V := by
      rw [abs_mul]
      gcongr
    have h3 : D⁻¹ * V < 1 := by
      rw [inv_mul_lt_iff₀ hD0]
      linarith
    have h4 : dirDeriv φ (η, (e, s)) = 1 - s * fderiv ℝ φ η e := by
      simp [dirDeriv, he1]
    rw [h4]
    have h5 := (abs_le.1 h2).2
    exact (by linarith : 0 < 1 - s * fderiv ℝ φ η e).ne'
  obtain ⟨C, hC⟩ := exists_norm_integral_linPhase_le hφ
    (ψ := fun η => (ψ η : ℂ)) (ofRealCLM.contDiff.comp hψ)
    (hψc.comp_left (g := fun y : ℝ => (y : ℂ)) (by simp))
    ((isCompact_sphere (0 : Space n) 1).prod isCompact_Icc) hQ0 (A + n + (n + 1))
  refine ⟨|C| * 2 ^ (n + 1), fun h hh hh1 t ht X hX => ?_⟩
  have hX0 : 0 < ‖X‖ := hD0.trans_le hX
  have hq : ((‖X‖⁻¹ • X, t / ‖X‖) : Space n × ℝ) ∈ Q := by
    refine ⟨by simp [norm_smul, hX0.ne'], ?_⟩
    refine abs_le.1 ?_
    simp only [abs_div, abs_norm]
    calc |t| / ‖X‖ ≤ 1 / D := by gcongr
      _ = D⁻¹ := one_div D
  have h1 := hC _ hq (‖X‖ / h) (by positivity)
  have h2 : ∀ η, ‖X‖ / h * linPhase φ (‖X‖⁻¹ • X, t / ‖X‖) η = (⟪X, η⟫ - t * φ η) / h := by
    intro η
    simp only [linPhase, inner_smul_left, conj_trivial]
    field_simp
  simp only [h2] at h1
  rw [ker_apply hφ hψ hψc hh, norm_smul, Real.norm_eq_abs, abs_abs]
  have hpi := Real.pi_gt_three
  have h3 : |((2 * Real.pi * h) ^ n)⁻¹| ≤ h⁻¹ ^ n := by
    rw [abs_of_pos (by positivity), inv_pow]
    gcongr
    nlinarith
  have h4 : ‖X‖⁻¹ ≤ 2 * (1 + ‖X‖)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ hX0]
    linarith
  have h5 : ‖X‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hD1.trans hX)
  calc |((2 * Real.pi * h) ^ n)⁻¹| *
        ‖∫ η, cexp (I * ((⟪X, η⟫ - t * φ η) / h : ℝ)) * (ψ η : ℂ)‖
      ≤ h⁻¹ ^ n * (|C| * (‖X‖ / h)⁻¹ ^ (A + n + (n + 1))) := by
        refine mul_le_mul h3 (h1.trans ?_) (norm_nonneg _) (by positivity)
        gcongr
        exact le_abs_self C
    _ = |C| * (h ^ A * h ^ (n + 1)) * (‖X‖⁻¹ ^ (A + n) * ‖X‖⁻¹ ^ (n + 1)) := by
        rw [inv_div, div_eq_mul_inv, mul_pow, ← pow_add ‖X‖⁻¹, pow_add h, pow_add h, inv_pow]
        have : h ^ n ≠ 0 := by positivity
        field_simp
    _ ≤ |C| * (h ^ A * 1) * (1 * (2 * (1 + ‖X‖)⁻¹) ^ (n + 1)) := by
        gcongr
        · exact pow_le_one₀ hh.le hh1.le
        · exact pow_le_one₀ (by positivity) h5
    _ = |C| * 2 ^ (n + 1) * h ^ A * wtr X := by
        rw [wtr, mul_pow, inv_pow]
        ring

/-- The localized propagator: smooth kernels with the two bounds, whose transform is the symbol
of the free wave on the scaled set `W`. -/
theorem exists_kernel {φ : Space n → ℝ} {Ω W : Set (Space n)} (hφ : IsHomogeneousPhase φ Ω)
    (hW : IsCompact W) (hWΩ : W ⊆ Ω) :
    ∃ (κ : ℝ → ℝ → 𝓢(Space n, ℂ)) (D : ℝ), 0 < D ∧
      (∃ C : ℝ, ∀ h : ℝ, 0 < h → ∀ (t : ℝ) (X : Space n), ‖κ h t X‖ ≤ C * h⁻¹ ^ n) ∧
      (∀ A : ℕ, ∃ C : ℝ, ∀ h : ℝ, 0 < h → h < 1 → ∀ t : ℝ, |t| ≤ 1 → ∀ X : Space n, D ≤ ‖X‖ →
        ‖κ h t X‖ ≤ C * h ^ A * wtr X) ∧
      ∀ h : ℝ, 0 < h → ∀ (t : ℝ) (ζ : Space n), h • ((2 * Real.pi) • ζ) ∈ W →
        𝓕 (κ h t : Space n → ℂ) ζ = cexp (-(I * (t * φ ((2 * Real.pi) • ζ) : ℝ))) := by
  obtain ⟨ψ, hψ, hψc, hψΩ, hψ1⟩ := exists_smooth_cutoff hW hφ.isOpen hWΩ
  obtain ⟨Φ, hΦ, hΦc, hΦ1⟩ := exists_smooth_extension hW hφ.isOpen hWΩ hφ.smooth
  obtain ⟨D, hD, hfar⟩ := exists_norm_ker_le_of_far hΦ hΦc hψ hψc
  refine ⟨ker Φ ψ, D, hD, ⟨_, fun h hh t X => norm_ker_le hΦ hψ hψc hh t X⟩, hfar,
    fun h hh t ζ hζ => ?_⟩
  rw [fourier_ker hΦ hψ hψc hh]
  have h1 : (2 * Real.pi * h) • ζ = h • ((2 * Real.pi) • ζ) := by
    rw [smul_smul, mul_comm]
  have h2 : (2 * Real.pi) • ζ ∈ Ω := by
    have := hφ.cone h⁻¹ (by positivity) _ (hWΩ hζ)
    rwa [smul_smul, inv_mul_cancel₀ hh.ne', one_smul] at this
  rw [sym, h1, hψ1 _ hζ, hΦ1 _ hζ, hφ.homogeneous h hh _ h2]
  have h3 : t / h * (h * φ ((2 * Real.pi) • ζ)) = t * φ ((2 * Real.pi) • ζ) := by
    field_simp
  rw [h3]
  simp

/-- The free wave as a convolution with the kernel. -/
theorem freeWave_eq_integral {φ : Space n → ℝ} {W : Set (Space n)} {κ : 𝓢(Space n, ℂ)} {h t : ℝ}
    (hκ : ∀ ζ : Space n, h • ((2 * Real.pi) • ζ) ∈ W →
      𝓕 (κ : Space n → ℂ) ζ = cexp (-(I * (t * φ ((2 * Real.pi) • ζ) : ℝ))))
    (g : 𝓢(Space n, ℂ)) (hg : ∀ ζ, 𝓕 (g : Space n → ℂ) ζ ≠ 0 → h • ((2 * Real.pi) • ζ) ∈ W)
    (x : Space n) : freeWave φ t g x = ∫ y, κ (x - y) * g y := by
  have h1 : SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g κ x =
      ∫ y, κ (x - y) * g y := by
    rw [SchwartzMap.convolution_apply]
    simp only [convolution, ContinuousLinearMap.mul_apply']
    exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  have h2 : SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g κ =
      𝓕⁻ (𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g κ)) := by simp
  rw [← h1, h2, SchwartzMap.fourierInv_coe, freeWave]
  refine congrArg (fun F : Space n → ℂ => 𝓕⁻ F x) (funext fun ζ => ?_)
  rw [SchwartzMap.fourier_convolution_apply, Real.fourier_mul_convolution_eq g.integrable
    κ.integrable]
  by_cases hζ : 𝓕 (g : Space n → ℂ) ζ = 0
  · rw [hζ, mul_zero, zero_mul]
  · rw [hκ ζ (hg ζ hζ), mul_comm]

end ReverseSquareKnapp.FreePer
