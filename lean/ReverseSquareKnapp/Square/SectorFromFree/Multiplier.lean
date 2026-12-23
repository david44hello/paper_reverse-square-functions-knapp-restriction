-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.SectorFromFree.Holder

/-! # Free waves on `L^r` with polynomial loss

The free wave at time `u` is bounded on `L^r` for data with frequencies in the spatial patch, with a
constant that is polynomial in `|u| / h`. The kernel of the localized propagator is estimated by
integration by parts. -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap Convolution Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The derivatives of `s ↦ e^{-is}` have norm one. -/
theorem norm_iteratedFDeriv_cexp_neg (i : ℕ) (s : ℝ) :
    ‖iteratedFDeriv ℝ i (fun s : ℝ => cexp (-(I * s))) s‖ = 1 := by
  have h : ∀ i : ℕ, iteratedDeriv i (fun s : ℝ => cexp (-(I * s)))
      = fun s : ℝ => (-I) ^ i * cexp (-(I * s)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iteratedDeriv_succ, ih]
      funext s
      have h1 : HasDerivAt (fun s : ℝ => -(I * (s : ℂ))) (-I) s := by
        simpa [neg_mul] using (hasDerivAt_id s).ofReal_comp.const_mul (-I)
      rw [(h1.cexp.const_mul ((-I) ^ i)).deriv]
      ring
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, h, norm_mul, norm_pow, norm_neg, norm_I, one_pow,
    one_mul, Complex.norm_exp]
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Finitely many derivatives of a smooth compactly supported function are uniformly bounded. -/
theorem exists_deriv_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (N : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ B := by
  choose C hC0 hC using fun i => (hc.toSchwartzMap hf).decay 0 i
  refine ⟨1 + ∑ i ∈ Finset.range (N + 1), C i,
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (hC0 i).le), fun i hi x => ?_⟩
  have h1 := hC i x
  rw [pow_zero, one_mul] at h1
  refine h1.trans ((Finset.single_le_sum (f := C) (fun i _ => (hC0 i).le)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).trans ?_)
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivatives of a localized oscillating factor grow polynomially in the frequency. -/
theorem exists_phase_deriv_bound {ψ p : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ τ : ℝ, ∀ i ≤ N, ∀ x,
      ‖iteratedFDeriv ℝ i (fun ξ => (ψ ξ : ℂ) * cexp (-(I * (τ * p ξ : ℝ)))) x‖
        ≤ Q * (1 + |τ|) ^ N := by
  have hψ' : ContDiff ℝ ∞ fun ξ => (ψ ξ : ℂ) := Complex.ofRealCLM.contDiff.comp hψ
  obtain ⟨B, hB1, hB⟩ := exists_deriv_bound hψ' (hψc.comp_left Complex.ofReal_zero) N
  obtain ⟨D, hD1, hD⟩ := exists_deriv_bound hp hpc N
  refine ⟨2 ^ N * (B * (N.factorial * D ^ N)), by positivity, fun τ i hi x => ?_⟩
  set T : ℝ := 1 + |τ| with hT
  have hT1 : 1 ≤ T := by rw [hT]; linarith [abs_nonneg τ]
  have hDT : 1 ≤ D * T := one_le_mul_of_one_le_of_one_le hD1 hT1
  have he : ContDiff ℝ ∞ fun s : ℝ => cexp (-(I * s)) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).neg.cexp
  have hτp : ContDiff ℝ ∞ fun ξ => τ * p ξ := contDiff_const.mul hp
  have hexp : ∀ j ≤ N, ‖iteratedFDeriv ℝ j (fun ξ => cexp (-(I * (τ * p ξ : ℝ)))) x‖
      ≤ N.factorial * D ^ N * T ^ N := by
    intro j hj
    have h1 := norm_iteratedFDeriv_comp_le (n := j) (N := ∞) he hτp (by exact_mod_cast le_top) x
      (C := 1) (D := D * T) (fun i _ => (norm_iteratedFDeriv_cexp_neg i _).le) (fun i hi1 hi2 => by
        have h2 : (fun ξ => τ * p ξ) = τ • p := by funext ξ; simp
        rw [h2, iteratedFDeriv_const_smul_apply (hp.contDiffAt.of_le (by exact_mod_cast le_top)),
          norm_smul, Real.norm_eq_abs]
        calc |τ| * ‖iteratedFDeriv ℝ i p x‖ ≤ T * D :=
              mul_le_mul (by rw [hT]; linarith) (hD i (hi2.trans hj) x) (norm_nonneg _)
                (by positivity)
          _ = (D * T) ^ 1 := by ring
          _ ≤ (D * T) ^ i := pow_le_pow_right₀ hDT hi1)
    refine h1.trans ?_
    rw [mul_one, mul_assoc, ← mul_pow]
    refine mul_le_mul (by exact_mod_cast Nat.factorial_le hj) (pow_le_pow_right₀ hDT hj)
      (by positivity) (by positivity)
  have hprod := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞) hψ' (he.comp hτp) x (n := i)
    (by exact_mod_cast le_top)
  refine hprod.trans ?_
  calc ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun ξ => (ψ ξ : ℂ)) x‖
        * ‖iteratedFDeriv ℝ (i - j) ((fun s : ℝ => cexp (-(I * s))) ∘ fun ξ => τ * p ξ) x‖
      ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (B * (N.factorial * D ^ N * T ^ N)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (hB j (hj'.trans hi) x) (hexp (i - j) (by omega)) (norm_nonneg _)
          (by positivity)
    _ = 2 ^ i * (B * (N.factorial * D ^ N * T ^ N)) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose i
    _ ≤ 2 ^ N * (B * (N.factorial * D ^ N * T ^ N)) := by
        refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi) (by positivity)
    _ = _ := by ring

/-- Integration by parts: decay of the inverse Fourier transform. -/
theorem exists_pow_mul_norm_fourierInv_le (R : ℝ) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : 𝓢(E, ℂ)) (Q : ℝ), (∀ x, R < ‖x‖ → f x = 0) →
      (∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ Q) →
      ∀ w, ‖w‖ ^ N * ‖𝓕⁻ (f : E → ℂ) w‖ ≤ C * Q := by
  refine ⟨2 ^ N * ((N + 1) * volume.real (Metric.closedBall (0 : E) R)), by positivity,
    fun f Q hs hQ w => ?_⟩
  have hint : ∀ k n : ℕ, Integrable fun v => ‖v‖ ^ k * ‖iteratedFDeriv ℝ n f v‖ := fun k n =>
    f.integrable_pow_mul_iteratedFDeriv volume k n
  have h1 := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := 0) (N := N) (f := (f : E → ℂ))
    ((f.smooth ⊤).of_le (by exact_mod_cast le_top)) (fun k n _ _ => hint k n) (k := 0) (n := N)
    le_rfl le_rfl (-w)
  rw [norm_neg, norm_iteratedFDeriv_zero, ← Real.fourierInv_eq_fourier_neg] at h1
  refine h1.trans ?_
  rw [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hder : ∀ n ≤ N, ∫ v, ‖iteratedFDeriv ℝ n f v‖
      ≤ volume.real (Metric.closedBall (0 : E) R) * Q := by
    intro n hn
    have hz : ∀ v, v ∉ Metric.closedBall (0 : E) R → ‖iteratedFDeriv ℝ n f v‖ = 0 := by
      intro v hv
      rw [mem_closedBall_zero_iff, not_le] at hv
      have h2 : (f : E → ℂ) =ᶠ[𝓝 v] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hv] with x hx
        exact hs x hx
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ h2 n).eq_of_nhds]
      simp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, mul_comm]
    exact norm_setIntegral_le_of_norm_le_const (by exact measure_closedBall_lt_top) fun v _ => by
      rw [norm_norm]; exact hQ n hn v
  calc ∑ q ∈ Finset.range 1 ×ˢ Finset.range (N + 1), ∫ v, ‖v‖ ^ q.1 * ‖iteratedFDeriv ℝ q.2 f v‖
      ≤ ∑ q ∈ Finset.range 1 ×ˢ Finset.range (N + 1),
          volume.real (Metric.closedBall (0 : E) R) * Q := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
        have h0 : q.1 = 0 := by omega
        simp only [h0, pow_zero, one_mul]
        exact hder q.2 (by omega)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range]
        simp only [one_mul, nsmul_eq_mul]
        push_cast
        ring

/-- The `L¹` norm of the inverse Fourier transform of a function with controlled derivatives. -/
theorem exists_lintegral_fourierInv_le (R : ℝ) : ∃ C : ℝ≥0,
    ∀ (f : 𝓢(E, ℂ)) (Q : ℝ), (∀ x, R < ‖x‖ → f x = 0) →
      (∀ i ≤ Module.finrank ℝ E + 1, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ Q) →
      ∫⁻ w, ‖𝓕⁻ (f : E → ℂ) w‖ₑ ≤ C * ENNReal.ofReal Q := by
  set N := Module.finrank ℝ E + 1 with hN
  obtain ⟨C₁, hC₁, h1⟩ := exists_pow_mul_norm_fourierInv_le (E := E) R 0
  obtain ⟨C₂, hC₂, h2⟩ := exists_pow_mul_norm_fourierInv_le (E := E) R N
  have hJ : ∫⁻ x : E, ENNReal.ofReal ((1 + ‖x‖) ^ (-(N : ℝ))) < ⊤ :=
    finite_integral_one_add_norm (E := E) (r := N) (by rw [hN]; push_cast; linarith)
  refine ⟨Real.toNNReal (2 ^ (N - 1) * (C₁ + C₂)) *
    (∫⁻ x : E, ENNReal.ofReal ((1 + ‖x‖) ^ (-(N : ℝ)))).toNNReal, fun f Q hs hQ => ?_⟩
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hQ 0 (Nat.zero_le _) 0)
  have hpt : ∀ w, ‖𝓕⁻ (f : E → ℂ) w‖ ≤ (2 ^ (N - 1) * (C₁ + C₂)) * Q * (1 + ‖w‖) ^ (-(N : ℝ)) := by
    intro w
    have h3 := h1 f Q hs (fun i hi => hQ i (hi.trans (Nat.zero_le _))) w
    have h4 := h2 f Q hs hQ w
    rw [pow_zero, one_mul] at h3
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    calc ‖𝓕⁻ (f : E → ℂ) w‖ * (1 + ‖w‖) ^ N
        ≤ ‖𝓕⁻ (f : E → ℂ) w‖ * (2 ^ (N - 1) * (1 ^ N + ‖w‖ ^ N)) := by
          gcongr
          exact add_pow_le zero_le_one (norm_nonneg _) N
      _ = 2 ^ (N - 1) * (‖𝓕⁻ (f : E → ℂ) w‖ + ‖w‖ ^ N * ‖𝓕⁻ (f : E → ℂ) w‖) := by
          rw [one_pow]; ring
      _ ≤ 2 ^ (N - 1) * (C₁ * Q + C₂ * Q) := by gcongr
      _ = _ := by ring
  calc ∫⁻ w, ‖𝓕⁻ (f : E → ℂ) w‖ₑ
      ≤ ∫⁻ w : E, ENNReal.ofReal ((2 ^ (N - 1) * (C₁ + C₂)) * Q) *
          ENNReal.ofReal ((1 + ‖w‖) ^ (-(N : ℝ))) := by
        refine lintegral_mono fun w => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hpt w)
    _ = _ := by
        rw [lintegral_const_mul _ (by fun_prop), ENNReal.coe_mul, ENNReal.coe_toNNReal hJ.ne,
          ENNReal.ofReal_mul (by positivity)]
        change ENNReal.ofReal _ * _ * _ = ENNReal.ofReal _ * _ * _
        ring

/-- The `L¹` norm of the inverse Fourier transform is invariant under dilations of the function. -/
theorem lintegral_fourierInv_comp_smul (f : 𝓢(E, ℂ)) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x, ‖𝓕⁻ (fun η => f (c • η)) x‖ₑ = ∫⁻ x, ‖𝓕⁻ (f : E → ℂ) x‖ₑ := by
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  have h1 : ∀ x, 𝓕⁻ (fun η => f (c • η)) x
      = |(c ^ Module.finrank ℝ E)⁻¹| • 𝓕⁻ (f : E → ℂ) (c⁻¹ • x) := by
    intro x
    rw [Real.fourierInv_eq, Real.fourierInv_eq, ← Measure.integral_comp_smul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [inner_smul_left, inner_smul_right]
    congr 3
    simp only [conj_trivial]
    field_simp
  have hm : Measurable fun x => ‖𝓕⁻ (f : E → ℂ) x‖ₑ := by
    rw [← SchwartzMap.fourierInv_coe]
    exact (SchwartzMap.continuous _).measurable.enorm
  simp_rw [h1, enorm_smul]
  rw [lintegral_const_mul _ (show Measurable fun x => ‖𝓕⁻ (f : E → ℂ) (c⁻¹ • x)‖ₑ from
    hm.comp (measurable_const_smul _))]
  have h2 : ∫⁻ x, ‖𝓕⁻ (f : E → ℂ) (c⁻¹ • x)‖ₑ
      = ENNReal.ofReal |(c⁻¹ ^ Module.finrank ℝ E)⁻¹| * ∫⁻ x, ‖𝓕⁻ (f : E → ℂ) x‖ₑ := by
    rw [← lintegral_map (f := fun x => ‖𝓕⁻ (f : E → ℂ) x‖ₑ) hm (measurable_const_smul c⁻¹),
      Measure.map_addHaar_smul _ hci.ne', lintegral_smul_measure, smul_eq_mul]
  rw [h2, ← mul_assoc, Real.enorm_abs, ← ofReal_norm, Real.norm_eq_abs,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul]
  have h3 : (c ^ Module.finrank ℝ E)⁻¹ * (c⁻¹ ^ Module.finrank ℝ E)⁻¹ = 1 := by
    rw [inv_pow, inv_inv, inv_mul_cancel₀ (by positivity)]
  rw [h3, abs_one, ENNReal.ofReal_one, one_mul]

/-- A Fourier multiplier with integrable kernel is bounded on `L^r`. -/
theorem lintegral_multiplier_rpow_le {r : ℝ} (hr : 1 ≤ r) (F f : 𝓢(E, ℂ)) :
    ∫⁻ x, ‖𝓕⁻ (fun η => F η * 𝓕 (f : E → ℂ) η) x‖ₑ ^ r
      ≤ (∫⁻ x, ‖𝓕⁻ (F : E → ℂ) x‖ₑ) ^ r * ∫⁻ x, ‖f x‖ₑ ^ r := by
  have hr0 : 0 < r := by linarith
  set K : 𝓢(E, ℂ) := 𝓕⁻ F with hK
  have hKF : (K : E → ℂ) = 𝓕⁻ (F : E → ℂ) := SchwartzMap.fourierInv_coe F
  have h1 : 𝓕⁻ (fun η => F η * 𝓕 (f : E → ℂ) η)
      = (K : E → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (f : E → ℂ) := by
    funext x
    rw [← SchwartzMap.convolution_apply]
    have h0 : 𝓕⁻ (𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) K f))
        = SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) K f :=
      FourierTransform.fourierInv_fourier_eq (E := 𝓢(E, ℂ)) (F := 𝓢(E, ℂ)) _
    rw [← h0, SchwartzMap.fourierInv_coe]
    refine congrArg (fun G : E → ℂ => 𝓕⁻ G x) ?_
    funext η
    rw [SchwartzMap.fourier_convolution]
    simp [hK, SchwartzMap.fourier_coe]
  have h2 : ∀ x, ‖𝓕⁻ (fun η => F η * 𝓕 (f : E → ℂ) η) x‖ₑ ≤ ∫⁻ y, ‖K y‖ₑ * ‖f (x - y)‖ₑ := by
    intro x
    rw [h1, convolution_def]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    refine lintegral_congr fun y => ?_
    rw [ContinuousLinearMap.mul_apply', enorm_mul]
  have hKm : Measurable fun y => ‖K y‖ₑ := K.continuous.measurable.enorm
  have hfm : Measurable fun y => ‖f y‖ₑ := f.continuous.measurable.enorm
  rw [← hKF]
  calc ∫⁻ x, ‖𝓕⁻ (fun η => F η * 𝓕 (f : E → ℂ) η) x‖ₑ ^ r
      ≤ ∫⁻ x, (∫⁻ y, ‖K y‖ₑ * ‖f (x - y)‖ₑ) ^ r :=
        lintegral_mono fun x => ENNReal.rpow_le_rpow (h2 x) hr0.le
    _ ≤ (∫⁻ y, ‖K y‖ₑ) ^ (r - 1) * ∫⁻ y, ‖K y‖ₑ * ∫⁻ x, ‖f (x - y)‖ₑ ^ r :=
        lintegral_lintegral_weight_rpow_le (F := fun p : E × E => ‖f (p.1 - p.2)‖ₑ) hr hKm
          (hfm.comp (measurable_fst.sub measurable_snd))
    _ = (∫⁻ y, ‖K y‖ₑ) ^ (r - 1) * ((∫⁻ y, ‖K y‖ₑ) * ∫⁻ x, ‖f x‖ₑ ^ r) := by
        congr 1
        rw [← lintegral_mul_const _ hKm]
        refine lintegral_congr fun y => ?_
        rw [lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ ^ r) y]
    _ = _ := by
        rw [← mul_assoc]
        congr 1
        conv_lhs => rw [← ENNReal.rpow_one (∫⁻ y, ‖K y‖ₑ), ← ENNReal.rpow_mul]
        rw [one_mul, ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]

end General

end ReverseSquareKnapp
