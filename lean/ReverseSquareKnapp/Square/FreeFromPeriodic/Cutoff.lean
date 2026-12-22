-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.FreeFromPeriodic.Weight

/-! # A band-limited spatial cutoff that is almost one on a ball and almost zero far away -/

@[expose] public section

namespace ReverseSquareKnapp.FreePer

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap Convolution

variable {n : ℕ}

/-- A Schwartz function of integral one with transform supported in a given ball. -/
theorem exists_bandlimited {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ β : 𝓢(Space n, ℂ), (∀ ζ, ρ ≤ ‖ζ‖ → 𝓕 (β : Space n → ℂ) ζ = 0) ∧ ∫ x, β x = 1 := by
  let b : ContDiffBump (0 : Space n) := ⟨ρ / 2, ρ, by linarith, by linarith⟩
  have hb1 : HasCompactSupport fun x => (b x : ℂ) :=
    b.hasCompactSupport.comp_left (g := fun y : ℝ => (y : ℂ)) (by simp)
  have hb2 : ContDiff ℝ ∞ fun x => (b x : ℂ) := ofRealCLM.contDiff.comp b.contDiff
  have h1 : 𝓕 ((𝓕⁻ (hb1.toSchwartzMap hb2) : 𝓢(Space n, ℂ)) : Space n → ℂ) =
      fun x => (b x : ℂ) := by
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
    rfl
  refine ⟨𝓕⁻ (hb1.toSchwartzMap hb2), fun ζ hζ => ?_, ?_⟩
  · rw [h1]
    have : b ζ = 0 := b.zero_of_le_dist (by simpa using hζ)
    simp [this]
  · have h2 := congrFun h1 0
    rw [Real.fourier_eq] at h2
    simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul] at h2
    rw [h2, b.one_of_mem_closedBall (by simp [b.rIn_pos.le])]
    simp

/-- The cutoff: the indicator of a ball of radius `R` averaged at scale `s`. -/
noncomputable def chi (β : 𝓢(Space n, ℂ)) (R s : ℝ) (x : Space n) : ℂ :=
  ((s ^ n)⁻¹ : ℝ) • ∫ y in Metric.closedBall (0 : Space n) R, β (s⁻¹ • (x - y))

theorem continuous_chi (β : 𝓢(Space n, ℂ)) (R s : ℝ) : Continuous (chi β R s) := by
  suffices h : Continuous fun x : Space n =>
      ∫ y in Metric.closedBall (0 : Space n) R, β (s⁻¹ • (x - y)) from h.const_smul ((s ^ n)⁻¹ : ℝ)
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Space n) R)) :=
    ⟨by simpa using (isCompact_closedBall (0 : Space n) R).measure_lt_top⟩
  refine continuous_of_dominated (bound := fun _ => SchwartzMap.seminorm ℝ 0 0 β)
    (fun x => ?_) (fun x => Eventually.of_forall fun y => SchwartzMap.norm_le_seminorm ℝ β _)
    (integrable_const _) (Eventually.of_forall fun y => ?_)
  · exact (β.continuous.comp (by fun_prop)).aestronglyMeasurable
  · exact β.continuous.comp (by fun_prop)

/-- The moments of `β`. -/
noncomputable def moment (β : 𝓢(Space n, ℂ)) (A : ℕ) : ℝ := ∫ u, ‖u‖ ^ A * ‖β u‖

theorem moment_nonneg (β : 𝓢(Space n, ℂ)) (A : ℕ) : 0 ≤ moment β A :=
  integral_nonneg fun u => by positivity

theorem integral_scaled {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Space n → F)
    {s : ℝ} (hs : 0 < s) (x : Space n) :
    ∫ y, f (s⁻¹ • (x - y)) = s ^ n • ∫ u, f u := by
  rw [integral_sub_left_eq_self (fun y => f (s⁻¹ • y)) volume x,
    Measure.integral_comp_smul, finrank_euclideanSpace_fin]
  rw [inv_pow, inv_inv, abs_of_pos (by positivity)]

theorem integrable_scaled {F : Type*} [NormedAddCommGroup F] {f : Space n → F}
    (hf : Integrable f) {s : ℝ} (hs : 0 < s) (x : Space n) :
    Integrable fun y => f (s⁻¹ • (x - y)) :=
  (hf.comp_smul (inv_ne_zero hs.ne')).comp_sub_left x

/-- Tail bound for the scaled function. -/
theorem tail_le (β : 𝓢(Space n, ℂ)) (A : ℕ) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (x : Space n)
    {S : Set (Space n)} (hS : MeasurableSet S) (hSr : ∀ y ∈ S, r ≤ ‖x - y‖) :
    ‖((s ^ n)⁻¹ : ℝ) • ∫ y in S, β (s⁻¹ • (x - y))‖ ≤ (s / r) ^ A * moment β A := by
  have hint : Integrable fun y => ‖s⁻¹ • (x - y)‖ ^ A * ‖β (s⁻¹ • (x - y))‖ :=
    integrable_scaled (f := fun u => ‖u‖ ^ A * ‖β u‖) (β.integrable_pow_mul volume A) hs x
  have hint0 : Integrable fun y => ‖β (s⁻¹ • (x - y))‖ :=
    integrable_scaled (f := fun u => ‖β u‖) β.integrable.norm hs x
  have h1 : ∫ y in S, ‖β (s⁻¹ • (x - y))‖ ≤
      ∫ y in S, (s / r) ^ A * (‖s⁻¹ • (x - y)‖ ^ A * ‖β (s⁻¹ • (x - y))‖) := by
    refine setIntegral_mono_on hint0.integrableOn (hint.const_mul _).integrableOn hS fun y hy => ?_
    rw [← mul_assoc, ← mul_pow]
    refine le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ?_)
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs, div_mul_eq_mul_div,
      mul_inv_cancel_left₀ hs.ne', one_le_div hr]
    exact hSr y hy
  have h2 : ∫ y in S, (s / r) ^ A * (‖s⁻¹ • (x - y)‖ ^ A * ‖β (s⁻¹ • (x - y))‖) ≤
      (s / r) ^ A * (s ^ n * moment β A) := by
    rw [integral_const_mul]
    gcongr
    refine (setIntegral_le_integral hint (Eventually.of_forall fun y => by positivity)).trans_eq ?_
    rw [integral_scaled (fun u => ‖u‖ ^ A * ‖β u‖) hs x, smul_eq_mul, moment]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc (s ^ n)⁻¹ * ‖∫ y in S, β (s⁻¹ • (x - y))‖
      ≤ (s ^ n)⁻¹ * ((s / r) ^ A * (s ^ n * moment β A)) := by
        gcongr
        exact (norm_integral_le_integral_norm _).trans (h1.trans h2)
    _ = (s / r) ^ A * moment β A := by
        have : s ^ n ≠ 0 := by positivity
        field_simp

theorem norm_chi_le_moment (β : 𝓢(Space n, ℂ)) (R : ℝ) {s : ℝ} (hs : 0 < s) (x : Space n) :
    ‖chi β R s x‖ ≤ moment β 0 := by
  have hint0 : Integrable fun y => ‖β (s⁻¹ • (x - y))‖ :=
    integrable_scaled (f := fun u => ‖β u‖) β.integrable.norm hs x
  rw [chi, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (setIntegral_le_integral hint0 (Eventually.of_forall fun y => by positivity)).trans_eq ?_
  rw [integral_scaled (fun u => ‖β u‖) hs x, smul_eq_mul, moment]
  simp

theorem norm_chi_far (β : 𝓢(Space n, ℂ)) (A : ℕ) {R s : ℝ} (hR : 1 ≤ R) (hs : 0 < s) (hs1 : s ≤ 1)
    {x : Space n} (hx : 2 * R ≤ ‖x‖) :
    ‖chi β R s x‖ ≤ 4 ^ (A + (n + 1)) * moment β (A + (n + 1)) * s ^ A * wtr x := by
  have hx0 : 0 < ‖x‖ := by linarith
  have h1 := tail_le β (A + (n + 1)) hs (r := ‖x‖ / 2) (by positivity) x
    (S := Metric.closedBall (0 : Space n) R) measurableSet_closedBall fun y hy => by
      have hy1 : ‖y‖ ≤ R := by simpa using hy
      have := norm_sub_norm_le x y
      linarith
  refine h1.trans ?_
  have hm := moment_nonneg β (A + (n + 1))
  have h2 : s / (‖x‖ / 2) ≤ 4 * (s * (1 + ‖x‖)⁻¹) := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : 4 * (s * (1 + ‖x‖)⁻¹) * (‖x‖ / 2) = s * (2 * ‖x‖ / (1 + ‖x‖)) := by
      field_simp
      ring
    rw [h3]
    refine le_mul_of_one_le_right hs.le ?_
    rw [one_le_div (by positivity)]
    linarith
  have h4 : (1 + ‖x‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  calc (s / (‖x‖ / 2)) ^ (A + (n + 1)) * moment β (A + (n + 1))
      ≤ (4 * (s * (1 + ‖x‖)⁻¹)) ^ (A + (n + 1)) * moment β (A + (n + 1)) := by gcongr
    _ = 4 ^ (A + (n + 1)) * moment β (A + (n + 1)) * (s ^ A * s ^ (n + 1)) *
          ((1 + ‖x‖)⁻¹ ^ A * (1 + ‖x‖)⁻¹ ^ (n + 1)) := by
        rw [mul_pow, mul_pow, pow_add s, pow_add (1 + ‖x‖)⁻¹]
        ring
    _ ≤ 4 ^ (A + (n + 1)) * moment β (A + (n + 1)) * (s ^ A * 1) *
          (1 * (1 + ‖x‖)⁻¹ ^ (n + 1)) := by
        gcongr
        · exact pow_le_one₀ hs.le hs1
        · exact pow_le_one₀ (by positivity) h4
    _ = _ := by rw [wtr, mul_one, one_mul, inv_pow]

theorem norm_one_sub_chi (β : 𝓢(Space n, ℂ)) (hβ : ∫ x, β x = 1) (A : ℕ) {R s : ℝ} (hR : 1 ≤ R)
    (hs : 0 < s) {x : Space n} (hx : ‖x‖ ≤ R / 2) :
    ‖1 - chi β R s x‖ ≤ 2 ^ A * moment β A * s ^ A := by
  have hint : Integrable fun y => β (s⁻¹ • (x - y)) := integrable_scaled β.integrable hs x
  have h0 : (1 : ℂ) = ((s ^ n)⁻¹ : ℝ) • ∫ y, β (s⁻¹ • (x - y)) := by
    rw [integral_scaled (fun u => β u) hs x, hβ, smul_smul, inv_mul_cancel₀ (by positivity),
      one_smul]
  have h1 : 1 - chi β R s x = ((s ^ n)⁻¹ : ℝ) •
      ∫ y in (Metric.closedBall (0 : Space n) R)ᶜ, β (s⁻¹ • (x - y)) := by
    rw [chi]
    nth_rewrite 1 [h0]
    rw [← smul_sub, ← integral_add_compl (measurableSet_closedBall (x := (0 : Space n)) (ε := R))
      hint, add_sub_cancel_left]
  rw [h1]
  have h2 := tail_le β A hs (r := R / 2) (by positivity) x
    (S := (Metric.closedBall (0 : Space n) R)ᶜ) measurableSet_closedBall.compl fun y hy => by
      have hy1 : R < ‖y‖ := by simpa using hy
      have := norm_sub_norm_le y x
      rw [norm_sub_rev] at this
      linarith
  refine h2.trans ?_
  have hm := moment_nonneg β A
  calc (s / (R / 2)) ^ A * moment β A ≤ (2 * s) ^ A * moment β A := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        nlinarith
    _ = _ := by rw [mul_pow]; ring

theorem exists_norm_chi_le (β : 𝓢(Space n, ℂ)) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ x : Space n, ‖chi β R s x‖ ≤ C * wtr x := by
  refine ⟨moment β 0 * (1 + 2 * R) ^ (n + 1) + 4 ^ (0 + (n + 1)) * moment β (0 + (n + 1)),
    fun s hs hs1 x => ?_⟩
  have h0 := moment_nonneg β 0
  have h1 := moment_nonneg β (0 + (n + 1))
  have h2 := (wtr_pos x).le
  rw [add_mul]
  rcases le_total ‖x‖ (2 * R) with hx | hx
  · have h3 := one_le_mul_wtr (n := n) hx
    have h4 : moment β 0 * 1 ≤ moment β 0 * ((1 + 2 * R) ^ (n + 1) * wtr x) := by gcongr
    have h5 := norm_chi_le_moment β R hs x
    have h6 : 0 ≤ 4 ^ (0 + (n + 1)) * moment β (0 + (n + 1)) * wtr x := by positivity
    linarith
  · have h3 := norm_chi_far β 0 hR hs hs1 hx
    rw [pow_zero, mul_one] at h3
    have h6 : 0 ≤ moment β 0 * (1 + 2 * R) ^ (n + 1) * wtr x := by positivity
    linarith

theorem integrable_chi (β : 𝓢(Space n, ℂ)) {R s : ℝ} (hR : 1 ≤ R) (hs : 0 < s) (hs1 : s ≤ 1) :
    Integrable (chi β R s) := by
  obtain ⟨C, hC⟩ := exists_norm_chi_le β hR
  exact (integrable_wtr.const_mul C).mono' (continuous_chi β R s).aestronglyMeasurable
    (Eventually.of_forall fun x => hC s hs hs1 x)

theorem fourier_chi (β : 𝓢(Space n, ℂ)) {ρ : ℝ}
    (hβ : ∀ ζ, ρ ≤ ‖ζ‖ → 𝓕 (β : Space n → ℂ) ζ = 0) (R : ℝ) {s : ℝ} (hs : 0 < s) {ζ : Space n}
    (hζ : ρ / s ≤ ‖ζ‖) : 𝓕 (chi β R s) ζ = 0 := by
  set b : Space n → ℂ := fun y => ((s ^ n)⁻¹ : ℝ) • β (s⁻¹ • y) with hb
  set u : Space n → ℂ := (Metric.closedBall (0 : Space n) R).indicator fun _ => 1 with hu
  have hb0 : Integrable fun y : Space n => β (s⁻¹ • y) :=
    β.integrable.comp_smul (inv_ne_zero hs.ne')
  have hbi : Integrable b := hb0.fun_smul ((s ^ n)⁻¹ : ℝ)
  have hui : Integrable u := (integrable_indicator_iff measurableSet_closedBall).2
    (integrableOn_const (isCompact_closedBall (0 : Space n) R).measure_lt_top.ne)
  have h1 : chi β R s = u ⋆[ContinuousLinearMap.mul ℂ ℂ] b := by
    ext x
    rw [convolution_def, chi, ← integral_smul, ← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Metric.closedBall (0 : Space n) R
    · simp [hu, hb, hy]
    · simp [hu, hb, hy]
  have h2 : 𝓕 b ζ = 𝓕 (β : Space n → ℂ) (s • ζ) := by
    rw [Real.fourier_eq, Real.fourier_eq]
    have h3 := Measure.integral_comp_smul (volume : Measure (Space n))
      (fun v => Real.fourierChar (-⟪v, s • ζ⟫) • β v) s⁻¹
    rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (by positivity)] at h3
    have h4 : ∀ v : Space n, Real.fourierChar (-⟪v, ζ⟫) • b v = ((s ^ n)⁻¹ : ℝ) •
        (Real.fourierChar (-⟪s⁻¹ • v, s • ζ⟫) • β (s⁻¹ • v)) := by
      intro v
      rw [inner_smul_left, inner_smul_right, conj_trivial, inv_mul_cancel_left₀ hs.ne', hb]
      simp only
      rw [smul_comm]
    simp_rw [h4]
    rw [integral_smul, h3, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  rw [h1, Real.fourier_mul_convolution_eq hui hbi, h2, hβ, mul_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_comm]
  exact (div_le_iff₀ hs).1 hζ

/-- The transform of a product as a convolution of transforms. -/
theorem fourier_mul_eq (u : Space n → ℂ) (hu : Integrable u) (g : 𝓢(Space n, ℂ)) (ζ : Space n) :
    𝓕 (fun x => u x * g x) ζ = ∫ η, 𝓕 u (ζ - η) * 𝓕 (g : Space n → ℂ) η := by
  set v : Space n → ℂ := fun x => Real.fourierChar (-⟪x, ζ⟫) • u x with hv
  have hvi : Integrable v := (Real.fourierIntegral_convergent_iff ζ).2 hu
  have hgi : Integrable (𝓕 (g : Space n → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact SchwartzMap.integrable _
  have hcont : Continuous fun p : Space n × Space n => (-innerₗ (Space n)) p.1 p.2 := by
    simp only [LinearMap.neg_apply, innerₗ_apply_apply]
    fun_prop
  have h1 := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := (volume : Measure (Space n)))
    (ν := (volume : Measure (Space n))) (e := Real.fourierChar) (L := -innerₗ (Space n))
    (f := v) (g := 𝓕 (g : Space n → ℂ)) Real.continuous_fourierChar
    hcont hvi hgi
  have h2 : ∀ η, VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ (Space n)) v η =
      𝓕 u (ζ - η) := by
    intro η
    rw [VectorFourier.fourierIntegral, Real.fourier_eq]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hv, LinearMap.neg_apply, innerₗ_apply_apply, neg_neg]
    rw [smul_smul, ← AddChar.map_add_eq_mul, inner_sub_right]
    congr 2
    ring
  have h3 : ∀ x, VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ (Space n)).flip
      (𝓕 (g : Space n → ℂ)) x = g x := by
    intro x
    have h4 : 𝓕⁻ (𝓕 (g : Space n → ℂ)) x = g x := by
      rw [Continuous.fourierInv_fourier_eq g.continuous g.integrable hgi]
    rw [← h4, Real.fourierInv_eq, VectorFourier.fourierIntegral]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [real_inner_comm]
  simp only [h2, h3, smul_eq_mul] at h1
  rw [h1, Real.fourier_eq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hv]
  rw [smul_mul_assoc]

/-- The cutoffs `χ_h` at scale `√h`. -/
theorem exists_cutoff {ρ R : ℝ} (hρ : 0 < ρ) (hR : 1 ≤ R) :
    ∃ χ : ℝ → Space n → ℂ, (∀ h, Continuous (χ h)) ∧
      (∃ C : ℝ, ∀ h : ℝ, 0 < h → h < 1 → ∀ x, ‖χ h x‖ ≤ C * wtr x) ∧
      (∀ A : ℕ, ∃ C : ℝ, ∀ h : ℝ, 0 < h → h < 1 → ∀ x, ‖x‖ ≤ R → ‖1 - χ h x‖ ≤ C * h ^ A) ∧
      (∀ A : ℕ, ∃ C : ℝ, ∀ h : ℝ, 0 < h → h < 1 → ∀ x, 4 * R ≤ ‖x‖ →
        ‖χ h x‖ ≤ C * h ^ A * wtr x) ∧
      ∀ h : ℝ, 0 < h → h < 1 → ∀ (g : 𝓢(Space n, ℂ)) (ζ : Space n),
        𝓕 (fun x => χ h x * g x) ζ ≠ 0 → ∃ η, 𝓕 (g : Space n → ℂ) η ≠ 0 ∧ ‖ζ - η‖ ≤ ρ / √h := by
  obtain ⟨β, hβ1, hβ2⟩ := exists_bandlimited (n := n) hρ
  have hR2 : 1 ≤ 2 * R := by linarith
  have hsq : ∀ h : ℝ, 0 < h → h < 1 → 0 < √h ∧ √h ≤ 1 := fun h hh hh1 =>
    ⟨Real.sqrt_pos.2 hh, Real.sqrt_le_one.2 hh1.le⟩
  have hpow : ∀ (h : ℝ) (A : ℕ), 0 < h → √h ^ (2 * A) = h ^ A := fun h A hh => by
    rw [pow_mul, Real.sq_sqrt hh.le]
  refine ⟨fun h => chi β (2 * R) √h, fun h => continuous_chi _ _ _, ?_, fun A => ?_, fun A => ?_,
    fun h hh hh1 g ζ hζ => ?_⟩
  · obtain ⟨C, hC⟩ := exists_norm_chi_le β hR2
    exact ⟨C, fun h hh hh1 x => hC _ (hsq h hh hh1).1 (hsq h hh hh1).2 x⟩
  · refine ⟨2 ^ (2 * A) * moment β (2 * A), fun h hh hh1 x hx => ?_⟩
    rw [← hpow h A hh]
    exact norm_one_sub_chi β hβ2 (2 * A) hR2 (hsq h hh hh1).1 (by linarith)
  · refine ⟨4 ^ (2 * A + (n + 1)) * moment β (2 * A + (n + 1)), fun h hh hh1 x hx => ?_⟩
    rw [← hpow h A hh]
    exact norm_chi_far β (2 * A) hR2 (hsq h hh hh1).1 (hsq h hh hh1).2 (by linarith)
  · by_contra hcon
    push Not at hcon
    refine hζ ?_
    rw [fourier_mul_eq _ (integrable_chi β hR2 (hsq h hh hh1).1 (hsq h hh hh1).2)]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun η => ?_)
    by_cases hη : 𝓕 (g : Space n → ℂ) η = 0
    · simp [hη]
    · simp only [Pi.zero_apply]
      rw [fourier_chi β hβ1 _ (hsq h hh hh1).1 (hcon η hη).le, zero_mul]

end ReverseSquareKnapp.FreePer
