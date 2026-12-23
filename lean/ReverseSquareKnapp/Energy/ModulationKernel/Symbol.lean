-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Chart
public import ReverseSquareKnapp.Square.FreeFromPeriodic.Kernel

/-! # The localized symbol of an angular modulation -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion SchwartzMap

theorem slope_smul_modulationKernel {d : ℕ} {h : ℝ} (hh : h ≠ 0) (ξ : Space (d + 1)) :
    slope (h • ξ) = slope ξ := by
  ext j
  simp only [slope, PiLp.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ hh

/-- A smooth cutoff with values in `[0, 1]`. -/
theorem exists_unit_cutoff_modulationKernel {n : ℕ} {W Ω : Set (Space n)} (hW : IsCompact W)
    (hΩ : IsOpen Ω) (hWΩ : W ⊆ Ω) :
    ∃ χ : Space n → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      (∀ x ∈ W, χ x = 1) ∧ ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := by
  obtain ⟨ψ, hψ, hψc, hψΩ, hψ1⟩ := FreePer.exists_smooth_cutoff hW hΩ hWΩ
  have h0 : Real.smoothTransition 0 = 0 := Real.smoothTransition.zero
  refine ⟨fun x => Real.smoothTransition (ψ x), Real.smoothTransition.contDiff.comp hψ,
    hψc.comp_left h0, (closure_mono fun x (hx : Real.smoothTransition (ψ x) ≠ 0)
      (h1 : ψ x = 0) => hx (by rw [h1, h0])).trans hψΩ, fun x hx => ?_,
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩
  simp only [hψ1 x hx, Real.smoothTransition.one]

/-- A map smooth near a compact set agrees there with a smooth compactly supported map. -/
theorem exists_smooth_extension_modulationKernel {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : Space n → F} {W Ω : Set (Space n)} (hW : IsCompact W)
    (hΩ : IsOpen Ω) (hWΩ : W ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) :
    ∃ Φ : Space n → F, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧ ∀ x ∈ W, Φ x = φ x := by
  obtain ⟨ψ, hψ, hψc, hψΩ, hψ1⟩ := FreePer.exists_smooth_cutoff hW hΩ hWΩ
  refine ⟨fun x => ψ x • φ x, ?_, hψc.smul_right, fun x hx => by simp only [hψ1 x hx, one_smul]⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ω
  · exact hψ.contDiffAt.smul (hφ.contDiffAt (hΩ.mem_nhds hx))
  · have h1 : (fun x => ψ x • φ x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hψΩ h)] with y hy
      rw [hy, Pi.zero_apply, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq h1

/-- All derivatives up to a given order of a smooth compactly supported map are bounded. -/
theorem exists_iteratedFDeriv_bound_modulationKernel {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Φ : Space n → F} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) (m : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i Φ x‖ ≤ M := by
  choose C hC0 hC using fun i => (hc.toSchwartzMap hΦ).decay 0 i
  refine ⟨1 + ∑ i ∈ Finset.range (m + 1), C i, ?_, fun i hi x => ?_⟩
  · have : 0 ≤ ∑ i ∈ Finset.range (m + 1), C i := Finset.sum_nonneg fun i _ => (hC0 i).le
    linarith
  · have h1 := hC i x
    rw [pow_zero, one_mul] at h1
    have h2 : C i ≤ ∑ i ∈ Finset.range (m + 1), C i :=
      Finset.single_le_sum (f := C) (fun i _ => (hC0 i).le) (Finset.mem_range.2 (by omega))
    refine le_trans h1 (by linarith)

theorem iteratedDeriv_cexp_I_mul (i : ℕ) :
    iteratedDeriv i (fun t : ℝ => cexp (I * t)) = fun t : ℝ => I ^ i * cexp (I * t) := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h1 : HasDerivAt (fun s : ℝ => cexp (I * s)) (cexp (I * t) * (I * 1)) t :=
      (((hasDerivAt_id (t : ℂ)).const_mul I).cexp).comp_ofReal
    rw [(h1.const_mul (I ^ k)).deriv]
    ring

theorem norm_iteratedFDeriv_cexp_I_mul_le (i : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ i (fun t : ℝ => cexp (I * t)) t‖ ≤ 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_cexp_I_mul, norm_mul, norm_pow,
    Complex.norm_I, one_pow, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem contDiff_cexp_I_mul : ContDiff ℝ ∞ fun t : ℝ => cexp (I * t) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

/-- Each derivative of the modulation costs at most a factor `C (1 + |a|)`. -/
theorem norm_iteratedFDeriv_modulation_le {n d : ℕ} {Φ : Space n → Space d} (hΦ : ContDiff ℝ ∞ Φ)
    {m : ℕ} {M : ℝ} (hM : 1 ≤ M) (hb : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i Φ x‖ ≤ M) (a : Space d)
    {l : ℕ} (hl : l ≤ m) (x : Space n) :
    ‖iteratedFDeriv ℝ l (fun x => cexp (I * (⟪a, Φ x⟫ : ℝ))) x‖ ≤
      m.factorial * (M * (1 + ‖a‖)) ^ m := by
  have ha := norm_nonneg a
  have hD : 1 ≤ M * (1 + ‖a‖) := by nlinarith
  have hf : ContDiff ℝ ∞ fun x => ⟪a, Φ x⟫ := contDiff_const.inner ℝ hΦ
  have h1 := norm_iteratedFDeriv_comp_le (n := l) contDiff_cexp_I_mul hf
    (by exact_mod_cast le_top) x (C := 1) (D := M * (1 + ‖a‖))
    (fun i _ => norm_iteratedFDeriv_cexp_I_mul_le i _) (fun i hi1 hi => by
      have h2 := (innerSL ℝ a).norm_iteratedFDeriv_comp_left (hΦ.contDiffAt (x := x)) (n := i)
        (by exact_mod_cast le_top)
      rw [innerSL_apply_norm] at h2
      calc _ ≤ ‖a‖ * ‖iteratedFDeriv ℝ i Φ x‖ := h2
        _ ≤ ‖a‖ * M := by gcongr; exact hb i (by omega) x
        _ ≤ M * (1 + ‖a‖) := by nlinarith
        _ ≤ _ := le_self_pow₀ hD (by omega))
  refine h1.trans ?_
  rw [mul_one]
  gcongr

theorem contDiffOn_slope_modulationKernel {d : ℕ} :
    ContDiffOn ℝ ∞ (slope (d := d)) {ξ | 0 < height ξ} := by
  rw [contDiffOn_euclidean]
  intro j
  have h1 : ∀ i : Fin (d + 1), ContDiff ℝ ∞ fun ξ : Space (d + 1) => ξ i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i : Space (d + 1) →L[ℝ] ℝ).contDiff
  exact (h1 _).contDiffOn.div (h1 _).contDiffOn fun ξ hξ => ne_of_gt hξ

theorem isOpen_height_modulationKernel {d : ℕ} : IsOpen {ξ : Space (d + 1) | 0 < height ξ} :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).continuous

theorem norm_le_of_slope_modulationKernel {d : ℕ} {ξ : Space (d + 1)} (hξ : 0 < height ξ) :
    ‖ξ‖ ≤ height ξ * (1 + ‖slope ξ‖) := by
  have h1 : ‖ξ‖ ^ 2 = height ξ ^ 2 * (‖slope ξ‖ ^ 2 + 1) := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, mul_add,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      have h2 : slope ξ j = ξ j.castSucc / height ξ := rfl
      rw [h2]
      field_simp
    · rw [Real.norm_eq_abs, sq_abs, mul_one]; rfl
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h1, mul_pow]
  gcongr
  nlinarith [norm_nonneg (slope ξ)]

/-- The localized symbol `χ(η) e^{i a·(η'/η_n)}`. -/
theorem exists_angular_symbol (d : ℕ) {κ₁ κ₂ Rv : ℝ} (hκ₁ : 0 < κ₁) :
    ∃ R B : ℝ, 0 < B ∧ ∀ a : Space d, ∃ σ : 𝓢(Space (d + 1), ℂ), (∀ x, σ x ≠ 0 → ‖x‖ ≤ R) ∧
      (∀ x, ‖σ x‖ ≤ 1) ∧
      (∀ x, ‖iteratedFDeriv ℝ (d + 1) σ x‖ ≤ B * (1 + ‖a‖) ^ (d + 1)) ∧
      ∀ ξ, κ₁ ≤ height ξ → height ξ ≤ κ₂ → ‖slope ξ‖ ≤ Rv →
        σ ξ = cexp (I * (⟪a, slope ξ⟫ : ℝ)) := by
  set W : Set (Space (d + 1)) := {ξ | κ₁ ≤ height ξ} ∩ Metric.closedBall 0 (κ₂ * (1 + Rv))
  have hWc : IsCompact W := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).continuous)
  have hWΩ : W ⊆ {ξ | 0 < height ξ} := fun ξ hξ => lt_of_lt_of_le hκ₁ hξ.1
  obtain ⟨χ, hχ, hχc, hχΩ, hχ1, hχ01⟩ :=
    exists_unit_cutoff_modulationKernel hWc isOpen_height_modulationKernel hWΩ
  obtain ⟨Φ, hΦ, hΦc, hΦe⟩ :=
    exists_smooth_extension_modulationKernel hχc isOpen_height_modulationKernel hχΩ
      contDiffOn_slope_modulationKernel
  obtain ⟨M, hM, hMb⟩ := exists_iteratedFDeriv_bound_modulationKernel hΦ hΦc (d + 1)
  have hχC : ContDiff ℝ ∞ fun x => (χ x : ℂ) := Complex.ofRealCLM.contDiff.comp hχ
  have hχCc : HasCompactSupport fun x => (χ x : ℂ) :=
    hχc.comp_left (g := fun y : ℝ => (y : ℂ)) (by simp)
  obtain ⟨N, hN, hNb⟩ := exists_iteratedFDeriv_bound_modulationKernel hχC hχCc (d + 1)
  obtain ⟨R, hR⟩ := hχc.isBounded.subset_closedBall (0 : Space (d + 1))
  refine ⟨R, 2 ^ (d + 1) * (N * ((d + 1).factorial * M ^ (d + 1))), by positivity, fun a => ?_⟩
  set e : Space (d + 1) → ℂ := fun x => cexp (I * (⟪a, Φ x⟫ : ℝ)) with he
  have heC : ContDiff ℝ ∞ e := contDiff_cexp_I_mul.comp (contDiff_const.inner ℝ hΦ)
  have hsC : ContDiff ℝ ∞ fun x => (χ x : ℂ) * e x := hχC.mul heC
  have hsc : HasCompactSupport fun x => (χ x : ℂ) * e x := hχCc.mul_right
  have hen : ∀ x, ‖e x‖ = 1 := fun x => by
    change ‖cexp (I * (⟪a, Φ x⟫ : ℝ))‖ = 1
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  refine ⟨hsc.toSchwartzMap hsC, fun x hx => ?_, fun x => ?_, fun x => ?_, fun ξ h1 h2 h3 => ?_⟩
  · have hx' : χ x ≠ 0 := fun h0 => hx (by
      change (χ x : ℂ) * e x = 0
      rw [h0, Complex.ofReal_zero, zero_mul])
    simpa using hR (subset_tsupport _ hx')
  · change ‖(χ x : ℂ) * e x‖ ≤ 1
    rw [norm_mul, hen, mul_one, Complex.norm_of_nonneg (hχ01 x).1]
    exact (hχ01 x).2
  · change ‖iteratedFDeriv ℝ (d + 1) (fun x => (χ x : ℂ) * e x) x‖ ≤ _
    refine (norm_iteratedFDeriv_mul_le hχC heC x (by exact_mod_cast le_top)).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range (d + 1 + 1), ((d + 1).choose i : ℝ) *
          (N * ((d + 1).factorial * (M * (1 + ‖a‖)) ^ (d + 1))) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [mul_assoc]
          gcongr
          · exact hNb i (by omega) x
          · exact norm_iteratedFDeriv_modulation_le hΦ hM hMb a (by omega) x
      _ = _ := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, mul_pow]
          push_cast
          ring
  · have h0 : 0 < height ξ := hκ₁.trans_le h1
    have hκ₂ : 0 ≤ κ₂ := h0.le.trans h2
    have hξW : ξ ∈ W := by
      refine ⟨h1, ?_⟩
      rw [mem_closedBall_zero_iff]
      refine (norm_le_of_slope_modulationKernel h0).trans ?_
      gcongr
    have h4 : χ ξ = 1 := hχ1 ξ hξW
    have h5 : ξ ∈ tsupport χ := subset_tsupport _ (by
      rw [Function.mem_support, h4]; exact one_ne_zero)
    change (χ ξ : ℂ) * cexp (I * (⟪a, Φ ξ⟫ : ℝ)) = _
    rw [h4, Complex.ofReal_one, one_mul, hΦe ξ h5]

end ReverseSquareKnapp
