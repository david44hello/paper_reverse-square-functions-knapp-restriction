-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Symbol

/-! # Fourier representation of the scaled symbols -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-- The real pairing of two points of `PairVar d`. -/
noncomputable def pairDot {d : ℕ} (q z : PairVar d) : ℝ :=
  q.1.1 * z.1.1 + ⟪q.1.2, z.1.2⟫ + (q.2.1 * z.2.1 + ⟪q.2.2, z.2.2⟫)

section Decay

open FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The integral of a derivative that is bounded by `B` and supported in `S`. -/
theorem integral_norm_iteratedFDeriv_le_of_support {f : E → ℂ} {S : Set E} (hS : IsClosed S)
    (hSf : volume S ≠ ⊤) (hsupp : ∀ x, f x ≠ 0 → x ∈ S) {B : ℝ} {j : ℕ}
    (hB : ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B) :
    ∫ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B * volume.real S := by
  have h0 : ∀ x, x ∉ S → iteratedFDeriv ℝ j f x = 0 := by
    intro x hx
    by_contra hne
    exact hx (closure_minimal (fun y hy => hsupp y hy) hS
      (support_iteratedFDeriv_subset (𝕜 := ℝ) (f := f) j hne))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (fun x hx => by
    rw [h0 x hx, norm_zero])]
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := S)
    (f := fun x => ‖iteratedFDeriv ℝ j f x‖) (C := B) (lt_top_iff_ne_top.2 hSf)
    (fun x _ => by rw [norm_norm]; exact hB x)
  exact (le_abs_self _).trans h1

/-- Decay of the Fourier transform from bounds of the derivatives and of the support. -/
theorem norm_fourier_le_of_support {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {S : Set E} (hS : IsClosed S) (hSf : volume S ≠ ⊤) (hsupp : ∀ x, f x ≠ 0 → x ∈ S) {B : ℝ}
    (n : ℕ) (hB : ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B) (w : E) :
    (1 + ‖w‖) ^ n * ‖𝓕 f w‖ ≤ 2 ^ n * (1 + 2 ^ n * (n + 1)) * (B * volume.real S) := by
  have hint : ∀ (k m : ℕ), (k : ℕ∞) ≤ 0 → (m : ℕ∞) ≤ n →
      Integrable (fun v => ‖v‖ ^ k * ‖iteratedFDeriv ℝ m f v‖) := by
    intro k m _ _
    have h1 : Continuous fun v => ‖v‖ ^ k * ‖iteratedFDeriv ℝ m f v‖ :=
      (by fun_prop : Continuous fun v : E => ‖v‖ ^ k).mul
        (hf.of_le (mod_cast le_top)).continuous_iteratedFDeriv'.norm
    exact h1.integrable_of_hasCompactSupport ((hc.iteratedFDeriv _).norm.mul_left)
  have hfn : ContDiff ℝ (n : ℕ∞) f := hf.of_le (by exact_mod_cast le_top)
  have hI : ∀ j ≤ n, ∫ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B * volume.real S := fun j hj =>
    integral_norm_iteratedFDeriv_le_of_support hS hSf hsupp (hB j hj)
  have hBS : 0 ≤ B * volume.real S :=
    (integral_nonneg fun _ => norm_nonneg _).trans (hI 0 (by simp))
  have h0 : ‖𝓕 f w‖ ≤ B * volume.real S := by
    have := Real.pow_mul_norm_iteratedFDeriv_fourier_le hfn hint (k := 0) (n := 0) le_rfl
      (by simp) w
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, zero_add, Finset.range_one,
      Finset.product_singleton, Finset.sum_map, Finset.sum_singleton,
      Function.Embedding.sectL_apply] at this
    exact this.trans (hI 0 (Nat.zero_le _))
  have h1 : ‖w‖ ^ n * ‖𝓕 f w‖ ≤ 2 ^ n * (n + 1) * (B * volume.real S) := by
    have := Real.pow_mul_norm_iteratedFDeriv_fourier_le hfn hint (k := 0) (n := n) le_rfl le_rfl w
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, zero_add, Finset.range_one,
      Finset.sum_product, Finset.sum_singleton, Nat.cast_zero, mul_zero] at this
    refine this.trans ?_
    rw [mul_assoc]
    gcongr
    refine (Finset.sum_le_card_nsmul _ _ (B * volume.real S) fun j hj => hI j ?_).trans ?_
    · have := Finset.mem_range.1 hj
      omega
    · simp
  have h2 : (1 + ‖w‖) ^ n ≤ 2 ^ n * (1 + ‖w‖ ^ n) := by
    have h3 : (1 + ‖w‖) ^ n ≤ (2 * max 1 ‖w‖) ^ n := by
      gcongr
      rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    refine h3.trans ?_
    rw [mul_pow]
    gcongr
    rcases le_total 1 ‖w‖ with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h, one_pow]
      have : 0 ≤ ‖w‖ ^ n := by positivity
      linarith
  calc (1 + ‖w‖) ^ n * ‖𝓕 f w‖ ≤ 2 ^ n * (1 + ‖w‖ ^ n) * ‖𝓕 f w‖ := by gcongr
    _ = 2 ^ n * (‖𝓕 f w‖ + ‖w‖ ^ n * ‖𝓕 f w‖) := by ring
    _ ≤ 2 ^ n * (B * volume.real S + 2 ^ n * (n + 1) * (B * volume.real S)) := by gcongr
    _ = _ := by ring

/-- Fourier inversion with the kernel `e^{i⟨w, v⟩}`. -/
theorem eq_integral_fourier_exp {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (v : E) : f v = ∫ w : E, ((|(2 * Real.pi)⁻¹ ^ Module.finrank ℝ E| : ℝ) : ℂ) *
      𝓕 f ((2 * Real.pi)⁻¹ • w) * cexp (I * (⟪w, v⟫ : ℝ)) := by
  have hπ := Real.pi_pos
  have h1 : 𝓕⁻ (𝓕 f) v = f v := by
    have h2 := hf.continuous.fourierInv_fourier_eq
      (hf.continuous.integrable_of_hasCompactSupport hc) (by
        have := (𝓕 (hc.toSchwartzMap hf)).integrable (μ := volume)
        rwa [SchwartzMap.fourier_coe] at this)
    exact congrFun h2 v
  rw [← h1, Real.fourierInv_eq']
  have h3 := Measure.integral_comp_smul (volume : Measure E) (fun w : E =>
    cexp ((2 * Real.pi * ⟪w, v⟫ : ℝ) * I) • 𝓕 f w) (2 * Real.pi)⁻¹
  have h4 : ((|(2 * Real.pi)⁻¹ ^ Module.finrank ℝ E| : ℝ) : ℂ) *
      ((|((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E)⁻¹| : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← abs_mul, mul_inv_cancel₀ (by positivity), abs_one, ofReal_one]
  calc _ = ((|(2 * Real.pi)⁻¹ ^ Module.finrank ℝ E| : ℝ) : ℂ) *
        ∫ w : E, cexp ((2 * Real.pi * ⟪(2 * Real.pi)⁻¹ • w, v⟫ : ℝ) * I) •
          𝓕 f ((2 * Real.pi)⁻¹ • w) := by
        rw [h3, real_smul, ← mul_assoc, h4, one_mul]
    _ = _ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        have h5 : 2 * Real.pi * ⟪(2 * Real.pi)⁻¹ • w, v⟫ = ⟪w, v⟫ := by
          rw [real_inner_smul_left]
          field_simp
        simp only [h5, smul_eq_mul]
        rw [mul_comm I]
        ring

end Decay

section Transport

/-- The Euclidean model of `PairVar d`. -/
abbrev PairE (d : ℕ) : Type := WithLp 2 (WithLp 2 (ℝ × Space d) × WithLp 2 (ℝ × Space d))

/-- The identification of the Euclidean model with `PairVar d`. -/
noncomputable def pairEquiv (d : ℕ) : PairE d ≃L[ℝ] PairVar d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).trans
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Space d)).prodCongr
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Space d)))

theorem measurePreserving_pairEquiv (d : ℕ) : MeasurePreserving (pairEquiv d) := by
  have h1 := WithLp.volume_preserving_ofLp ℝ (Space d)
  exact (h1.prod h1).comp
    (WithLp.volume_preserving_ofLp (WithLp 2 (ℝ × Space d)) (WithLp 2 (ℝ × Space d)))

theorem inner_pairEquiv_symm {d : ℕ} (q z : PairVar d) :
    ⟪(pairEquiv d).symm z, (pairEquiv d).symm q⟫ = pairDot q z := by
  have h : ∀ x : PairVar d,
      (pairEquiv d).symm x = WithLp.toLp 2 (WithLp.toLp 2 x.1, WithLp.toLp 2 x.2) := fun _ => rfl
  rw [h, h, WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [pairDot, real_inner_comm]
  simp [mul_comm]

theorem norm_le_pairEquiv_symm {d : ℕ} (z : PairVar d) :
    |z.1.1| ≤ ‖(pairEquiv d).symm z‖ ∧ ‖z.1.2‖ ≤ ‖(pairEquiv d).symm z‖ ∧
      |z.2.1| ≤ ‖(pairEquiv d).symm z‖ ∧ ‖z.2.2‖ ≤ ‖(pairEquiv d).symm z‖ := by
  have h : ‖(pairEquiv d).symm z‖ ^ 2 =
      |z.1.1| ^ 2 + ‖z.1.2‖ ^ 2 + (|z.2.1| ^ 2 + ‖z.2.2‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, inner_pairEquiv_symm, pairDot, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, sq_abs, sq_abs]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [h]
    nlinarith [sq_nonneg |z.1.1|, sq_nonneg ‖z.1.2‖, sq_nonneg |z.2.1|, sq_nonneg ‖z.2.2‖]

/-- The box that contains the support of a symbol. -/
def symbolBox (d : ℕ) (κ₁ κ₂ R : ℝ) : Set (PairVar d) :=
  (Icc (κ₁ / 2) (κ₁ + κ₂) ×ˢ Metric.closedBall 0 (2 * R)) ×ˢ
    (Icc (κ₁ / 2) (κ₁ + κ₂) ×ˢ Metric.closedBall 0 (2 * R))

theorem isCompact_symbolBox (d : ℕ) (κ₁ κ₂ R : ℝ) : IsCompact (symbolBox d κ₁ κ₂ R) :=
  (isCompact_Icc.prod (isCompact_closedBall _ _)).prod
    (isCompact_Icc.prod (isCompact_closedBall _ _))

theorem volume_symbolBox (d : ℕ) (κ₁ κ₂ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (symbolBox d κ₁ κ₂ R) =
      (volume.real (Icc (κ₁ / 2) (κ₁ + κ₂)) *
        (2 ^ d * volume.real (Metric.ball (0 : Space d) 1))) ^ 2 * R ^ (2 * d) := by
  have h1 : volume.real (Metric.closedBall (0 : Space d) (2 * R)) =
      (2 * R) ^ d * volume.real (Metric.ball (0 : Space d) 1) := by
    rw [measureReal_def, Measure.addHaar_closedBall _ _ (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, measureReal_def]
  rw [symbolBox, Measure.volume_eq_prod, measureReal_prod_prod, Measure.volume_eq_prod,
    measureReal_prod_prod, h1]
  ring

end Transport

/-- The derivatives of a symbol, transported to the Euclidean model. -/
theorem norm_iteratedFDeriv_symbol_comp_le {d : ℕ} {T : PairVar d → ℝ} (hT : ContDiff ℝ ∞ T)
    {A : ℝ} {J : ℕ} (hA : ∀ j ≤ J, ∀ q, ‖iteratedFDeriv ℝ j T q‖ ≤ A) {j : ℕ} (hj : j ≤ J)
    (x : PairE d) :
    ‖iteratedFDeriv ℝ j (fun x => ((T (pairEquiv d x) : ℝ) : ℂ)) x‖
      ≤ A * max 1 ‖(pairEquiv d : PairE d →L[ℝ] PairVar d)‖ ^ J := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA j hj (pairEquiv d x))
  have hTe : ContDiff ℝ ∞ (T ∘ (pairEquiv d : PairE d →L[ℝ] PairVar d)) :=
    hT.comp (pairEquiv d).contDiff
  have h1 : ‖iteratedFDeriv ℝ j (ofRealLI ∘ (T ∘ (pairEquiv d : PairE d →L[ℝ] PairVar d))) x‖ =
      ‖iteratedFDeriv ℝ j (T ∘ (pairEquiv d : PairE d →L[ℝ] PairVar d)) x‖ :=
    ofRealLI.norm_iteratedFDeriv_comp_left hTe.contDiffAt (by exact_mod_cast le_top)
  refine (le_of_eq h1).trans ?_
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hT x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 : ‖(pairEquiv d : PairE d →L[ℝ] PairVar d)‖ ^ j ≤
      max 1 ‖(pairEquiv d : PairE d →L[ℝ] PairVar d)‖ ^ J :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hj)
  exact mul_le_mul (hA j hj _) h2 (by positivity) hA0

/-- The separated weight against the weight in the Euclidean norm. -/
theorem prod_one_add_le_pairEquiv_symm {d : ℕ} (z : PairVar d) :
    (1 + |z.1.1|) * (1 + ‖z.1.2‖) * (1 + |z.2.1|) * (1 + ‖z.2.2‖) ≤
      (2 * Real.pi) ^ 4 * (1 + ‖(2 * Real.pi)⁻¹ • (pairEquiv d).symm z‖) ^ 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := norm_le_pairEquiv_symm z
  have hπ := Real.pi_gt_three
  have h5 : 1 + ‖(pairEquiv d).symm z‖ ≤
      2 * Real.pi * (1 + ‖(2 * Real.pi)⁻¹ • (pairEquiv d).symm z‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_add, ← mul_assoc,
      mul_inv_cancel₀ (by positivity)]
    linarith
  calc _ ≤ (1 + ‖(pairEquiv d).symm z‖) * (1 + ‖(pairEquiv d).symm z‖) *
        (1 + ‖(pairEquiv d).symm z‖) * (1 + ‖(pairEquiv d).symm z‖) := by gcongr
    _ = (1 + ‖(pairEquiv d).symm z‖) ^ 4 := by ring
    _ ≤ (2 * Real.pi * (1 + ‖(2 * Real.pi)⁻¹ • (pairEquiv d).symm z‖)) ^ 4 := by gcongr
    _ = _ := by rw [mul_pow]

open FourierTransform in
/-- A symbol is an integral of separated exponentials, with a density that decays to any order. -/
theorem exists_symbol_fourier (d N : ℕ) {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) :
    ∃ (C : ℝ) (J : ℕ), 0 < C ∧ ∀ (R A : ℝ) (T : PairVar d → ℝ), 1 ≤ R → 0 ≤ A →
      IsSymbol κ₁ κ₂ R A J T → ∃ g : PairVar d → ℂ, Continuous g ∧
        (∀ z, ‖g z‖ ≤ C * A * R ^ (2 * d) *
          ((1 + |z.1.1|) * (1 + ‖z.1.2‖) * (1 + |z.2.1|) * (1 + ‖z.2.2‖))⁻¹ ^ N) ∧
        ∀ q, (T q : ℂ) = ∫ z, g z * cexp (I * (pairDot q z : ℝ)) := by
  have hπ := Real.pi_pos
  set c : ℝ := |(2 * Real.pi)⁻¹ ^ Module.finrank ℝ (PairE d)| with hc
  set K : ℝ := max 1 ‖(pairEquiv d : PairE d →L[ℝ] PairVar d)‖ ^ (4 * N) with hK
  set V₀ : ℝ := (volume.real (Icc (κ₁ / 2) (κ₁ + κ₂)) *
    (2 ^ d * volume.real (Metric.ball (0 : Space d) 1))) ^ 2 with hV₀
  set C₁ : ℝ := 2 ^ (4 * N) * (1 + 2 ^ (4 * N) * ((4 * N : ℕ) + 1)) with hC₁
  have hc0 : 0 ≤ c := abs_nonneg _
  have hK0 : 0 ≤ K := by positivity
  have hV₀0 : 0 ≤ V₀ := by positivity
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨c * C₁ * K * V₀ * ((2 * Real.pi) ^ 4) ^ N + 1, 4 * N, by positivity, ?_⟩
  intro R A T hR hA hT
  set f : PairE d → ℂ := fun x => ((T (pairEquiv d x) : ℝ) : ℂ) with hfdef
  set S : Set (PairE d) := pairEquiv d ⁻¹' symbolBox d κ₁ κ₂ R with hSdef
  have hf : ContDiff ℝ ∞ f := ofRealCLM.contDiff.comp (hT.smooth.comp (pairEquiv d).contDiff)
  have hScomp : IsCompact S :=
    (pairEquiv d).toHomeomorph.isCompact_preimage.2 (isCompact_symbolBox d κ₁ κ₂ R)
  have hsupp : ∀ x, f x ≠ 0 → x ∈ S := by
    intro x hx
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hT.support (pairEquiv d x) (by simpa [hfdef] using hx)
    exact ⟨⟨⟨h1, h2⟩, by simpa using h3⟩, ⟨⟨h4, h5⟩, by simpa using h6⟩⟩
  have hcs : HasCompactSupport f :=
    HasCompactSupport.intro hScomp fun x hx => by
      by_contra hne
      exact hx (hsupp x hne)
  have hSv : volume.real S = V₀ * R ^ (2 * d) := by
    rw [hSdef, measureReal_def, (measurePreserving_pairEquiv d).measure_preimage
      (isCompact_symbolBox d κ₁ κ₂ R).measurableSet.nullMeasurableSet, ← measureReal_def,
      volume_symbolBox d κ₁ κ₂ (by linarith)]
  refine ⟨fun z => (c : ℂ) * 𝓕 f ((2 * Real.pi)⁻¹ • (pairEquiv d).symm z), ?_, ?_, ?_⟩
  · have h1 : Continuous (𝓕 f) := by
      have := (𝓕 (hcs.toSchwartzMap hf)).continuous
      rwa [SchwartzMap.fourier_coe] at this
    have h2 : Continuous fun z : PairVar d => (2 * Real.pi)⁻¹ • (pairEquiv d).symm z :=
      (continuous_const_smul (2 * Real.pi)⁻¹).comp (pairEquiv d).symm.continuous
    exact continuous_const.mul (h1.comp h2)
  · intro z
    set w := (2 * Real.pi)⁻¹ • (pairEquiv d).symm z with hw
    set P := (1 + |z.1.1|) * (1 + ‖z.1.2‖) * (1 + |z.2.1|) * (1 + ‖z.2.2‖) with hP
    have hP0 : 0 < P := by positivity
    have h1 := norm_fourier_le_of_support hf hcs hScomp.isClosed hScomp.measure_lt_top.ne hsupp
      (4 * N) (fun j hj x => norm_iteratedFDeriv_symbol_comp_le hT.smooth hT.bound hj x) w
    rw [hSv] at h1
    have h2 : P ^ N ≤ ((2 * Real.pi) ^ 4) ^ N * (1 + ‖w‖) ^ (4 * N) := by
      rw [pow_mul (1 + ‖w‖), ← mul_pow]
      exact pow_le_pow_left₀ hP0.le (prod_one_add_le_pairEquiv_symm z) _
    have h3 : P ^ N * ‖𝓕 f w‖ ≤ C₁ * K * V₀ * ((2 * Real.pi) ^ 4) ^ N * (A * R ^ (2 * d)) := by
      calc P ^ N * ‖𝓕 f w‖ ≤ ((2 * Real.pi) ^ 4) ^ N * (1 + ‖w‖) ^ (4 * N) * ‖𝓕 f w‖ := by gcongr
        _ = ((2 * Real.pi) ^ 4) ^ N * ((1 + ‖w‖) ^ (4 * N) * ‖𝓕 f w‖) := by ring
        _ ≤ ((2 * Real.pi) ^ 4) ^ N * (C₁ * (A * K * (V₀ * R ^ (2 * d)))) := by gcongr
        _ = _ := by ring
    rw [norm_mul, norm_real, Real.norm_of_nonneg hc0, inv_pow, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    have hAR : 0 ≤ A * R ^ (2 * d) := by positivity
    calc c * ‖𝓕 f w‖ * P ^ N = c * (P ^ N * ‖𝓕 f w‖) := by ring
      _ ≤ c * (C₁ * K * V₀ * ((2 * Real.pi) ^ 4) ^ N * (A * R ^ (2 * d))) := by gcongr
      _ ≤ _ := by nlinarith
  · intro q
    have h1 := eq_integral_fourier_exp hf hcs ((pairEquiv d).symm q)
    have h2 := (measurePreserving_pairEquiv d).integral_comp
      (pairEquiv d).toHomeomorph.measurableEmbedding
      (fun z : PairVar d => (c : ℂ) * 𝓕 f ((2 * Real.pi)⁻¹ • (pairEquiv d).symm z) *
        cexp (I * (pairDot q z : ℝ)))
    rw [← h2]
    have h3 : f ((pairEquiv d).symm q) = (T q : ℂ) := by simp [hfdef]
    rw [← h3, h1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ContinuousLinearEquiv.symm_apply_apply, ← inner_pairEquiv_symm]
    rfl

end ReverseSquareKnapp
