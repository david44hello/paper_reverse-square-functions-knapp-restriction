-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Kernel.Bump

/-! # The `L¹` norm of an inverse Fourier transform by weighted Plancherel -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex FourierTransform LineDeriv
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion SchwartzMap

variable {n : ℕ}

theorem integral_norm_sq_fourierInv (f : 𝓢(Space n, ℂ)) :
    ∫ x, ‖(𝓕⁻ f : 𝓢(Space n, ℂ)) x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [← SchwartzMap.integral_norm_sq_fourier (𝓕⁻ f : 𝓢(Space n, ℂ)),
    FourierTransform.fourier_fourierInv_eq]

theorem integrable_norm_sq_schwartz (f : 𝓢(Space n, ℂ)) : Integrable fun x => ‖f x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).1 (f.memLp 2)

theorem fourierInv_iteratedLineDeriv (e : Space n) (m : ℕ) (f : 𝓢(Space n, ℂ)) (x : Space n) :
    ‖(𝓕⁻ (∂^{fun _ : Fin m => e} f) : 𝓢(Space n, ℂ)) x‖ =
      (2 * Real.pi) ^ m * |⟪x, e⟫| ^ m * ‖(𝓕⁻ f : 𝓢(Space n, ℂ)) x‖ := by
  induction m with
  | zero => simp
  | succ k ih =>
    have ht : (inner ℝ · e : Space n → ℝ).HasTemperateGrowth := by fun_prop
    have h1 : (∂^{fun _ : Fin (k + 1) => e} f) = ∂_{e} (∂^{fun _ : Fin k => e} f) := rfl
    rw [h1, SchwartzMap.fourierInv_lineDerivOp_eq, _root_.smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply ht, norm_smul, norm_smul, ih]
    have h2 : ‖-(2 * (Real.pi : ℂ) * I)‖ = 2 * Real.pi := by
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, Complex.norm_of_nonneg Real.pi_pos.le]
      simp
    rw [h2, Real.norm_eq_abs]
    ring

theorem abs_pow_mul_le (e : Space n) (m : ℕ) (f : 𝓢(Space n, ℂ)) (x : Space n) :
    |⟪x, e⟫| ^ m * ‖(𝓕⁻ f : 𝓢(Space n, ℂ)) x‖ ≤
      ‖(𝓕⁻ (∂^{fun _ : Fin m => e} f) : 𝓢(Space n, ℂ)) x‖ := by
  rw [fourierInv_iteratedLineDeriv, mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [Real.pi_gt_three]))

/-- The `L²` norm of a function bounded by `S` and supported in a ball. -/
theorem integral_norm_sq_le_of_support {R S : ℝ} (g : 𝓢(Space n, ℂ))
    (hsupp : ∀ x, g x ≠ 0 → ‖x‖ ≤ R) (hS : ∀ x, ‖g x‖ ≤ S) :
    ∫ x, ‖g x‖ ^ 2 ≤ volume.real (Metric.closedBall (0 : Space n) R) * S ^ 2 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0 : Space n) R)
    fun x hx => by
      have : g x = 0 := by_contra fun h => hx (by simpa using hsupp x h)
      rw [this]; simp]
  have h3 : ∀ x ∈ Metric.closedBall (0 : Space n) R, ‖‖g x‖ ^ 2‖ ≤ S ^ 2 := fun x _ => by
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hS x) 2
  exact (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const
    (isCompact_closedBall _ _).measure_lt_top h3).trans_eq (mul_comm _ _))

theorem norm_pow_le_sum (d : ℕ) (x : Space (d + 1)) :
    ‖x‖ ^ (2 * (d + 1)) ≤ ((d : ℝ) + 1) ^ d *
      ∑ i, (|⟪x, EuclideanSpace.single i (1 : ℝ)⟫| ^ (d + 1)) ^ 2 := by
  have h1 := pow_sum_div_card_le_sum_pow (s := Finset.univ) (f := fun i => x i ^ 2)
    (fun i _ => sq_nonneg _) d
  rw [Finset.card_univ, Fintype.card_fin, div_le_iff₀' (by positivity)] at h1
  have h2 : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  rw [pow_mul, h2]
  refine h1.trans_eq ?_
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 : ⟪x, EuclideanSpace.single i (1 : ℝ)⟫ = x i := by
    simp [EuclideanSpace.inner_single_right]
  rw [h3, ← sq_abs (x i), ← pow_mul, ← pow_mul, mul_comm]

/-- The weighted square is controlled by the transforms of the function and of its derivatives. -/
theorem weight_mul_sq_le {d : ℕ} {D : ℝ} (hD : 0 < D) (f : 𝓢(Space (d + 1), ℂ))
    (x : Space (d + 1)) :
    (1 + ‖D⁻¹ • x‖ ^ 2) ^ (d + 1) * ‖(𝓕⁻ f : 𝓢(Space (d + 1), ℂ)) x‖ ^ 2 ≤
      2 ^ (d + 1) * (‖(𝓕⁻ f : 𝓢(Space (d + 1), ℂ)) x‖ ^ 2 +
        D⁻¹ ^ (2 * (d + 1)) * (((d : ℝ) + 1) ^ d * ∑ i : Fin (d + 1),
          ‖(𝓕⁻ (∂^{fun _ : Fin (d + 1) => EuclideanSpace.single i (1 : ℝ)} f) :
            𝓢(Space (d + 1), ℂ)) x‖ ^ 2)) := by
  set K := ‖(𝓕⁻ f : 𝓢(Space (d + 1), ℂ)) x‖
  have h1 : (1 + ‖D⁻¹ • x‖ ^ 2) ^ (d + 1) ≤
      2 ^ (d + 1) * (1 + D⁻¹ ^ (2 * (d + 1)) * ‖x‖ ^ (2 * (d + 1))) := by
    have h3 := add_pow_le (zero_le_one) (sq_nonneg ‖D⁻¹ • x‖) (d + 1)
    rw [one_pow, ← pow_mul, norm_smul, Real.norm_of_nonneg (by positivity)] at h3
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_pow D⁻¹]
    refine h3.trans ?_
    gcongr
    · norm_num
    · omega
  have h2 : ‖x‖ ^ (2 * (d + 1)) * K ^ 2 ≤ ((d : ℝ) + 1) ^ d * ∑ i : Fin (d + 1),
      ‖(𝓕⁻ (∂^{fun _ : Fin (d + 1) => EuclideanSpace.single i (1 : ℝ)} f) :
        𝓢(Space (d + 1), ℂ)) x‖ ^ 2 := by
    calc _ ≤ (((d : ℝ) + 1) ^ d *
          ∑ i, (|⟪x, EuclideanSpace.single i (1 : ℝ)⟫| ^ (d + 1)) ^ 2) * K ^ 2 := by
          gcongr
          exact norm_pow_le_sum d x
      _ = ((d : ℝ) + 1) ^ d *
          ∑ i, (|⟪x, EuclideanSpace.single i (1 : ℝ)⟫| ^ (d + 1) * K) ^ 2 := by
          rw [mul_assoc, Finset.sum_mul]
          simp only [mul_pow]
      _ ≤ _ := by
          gcongr with i _
          exact abs_pow_mul_le _ _ f x
  calc _ ≤ 2 ^ (d + 1) * (1 + D⁻¹ ^ (2 * (d + 1)) * ‖x‖ ^ (2 * (d + 1))) * K ^ 2 := by gcongr
    _ = 2 ^ (d + 1) * (K ^ 2 + D⁻¹ ^ (2 * (d + 1)) * (‖x‖ ^ (2 * (d + 1)) * K ^ 2)) := by ring
    _ ≤ _ := by gcongr

theorem le_weight_split {l w K : ℝ} (hl : 0 < l) (hw : 0 < w) :
    K ≤ l * w⁻¹ + l⁻¹ * (w * K ^ 2) := by
  have h1 : 0 ≤ (l * w⁻¹) * (1 - l⁻¹ * w * K) ^ 2 := by positivity
  have e : (l * w⁻¹) * (1 - l⁻¹ * w * K) ^ 2 = l * w⁻¹ + l⁻¹ * (w * K ^ 2) - 2 * K := by
    field_simp
    ring
  have h2 : 0 ≤ l * w⁻¹ + l⁻¹ * (w * K ^ 2) := by positivity
  linarith

/-- The `L¹` norm of the inverse transform of a function of size `S`, supported in a ball, whose
derivatives of order `d + 1` have size `S D^{d+1}`. -/
theorem exists_integral_norm_fourierInv_le (d : ℕ) (R : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (f : 𝓢(Space (d + 1), ℂ)) (D S : ℝ), 1 ≤ D → (∀ x, f x ≠ 0 → ‖x‖ ≤ R) →
    (∀ x, ‖f x‖ ≤ S) → (∀ x, ‖iteratedFDeriv ℝ (d + 1) f x‖ ≤ S * D ^ (d + 1)) →
    ∫ x, ‖(𝓕⁻ f : 𝓢(Space (d + 1), ℂ)) x‖ ≤ C * (1 + S ^ 2) * D ^ (((d : ℝ) + 1) / 2) := by
  set V := volume.real (Metric.closedBall (0 : Space (d + 1)) R) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set J := ∫ x : Space (d + 1), japInv (d + 1) x with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun x => (japInv_pos _ x).le
  set W : ℝ := 2 ^ (d + 1) * (V + ((d : ℝ) + 1) ^ d * ((d + 1) * V)) with hW
  have hW0 : 0 ≤ W := by positivity
  refine ⟨J + W + 1, by positivity, fun f D S hD hsupp hS hder => ?_⟩
  have hD0 : 0 < D := by linarith
  have hts : tsupport f ⊆ Metric.closedBall 0 R :=
    closure_minimal (fun x hx => by simpa using hsupp x hx) Metric.isClosed_closedBall
  set G : Fin (d + 1) → 𝓢(Space (d + 1), ℂ) := fun i =>
    ∂^{fun _ : Fin (d + 1) => EuclideanSpace.single i (1 : ℝ)} f with hG
  have hG1 : ∀ i, ∫ x, ‖(𝓕⁻ (G i) : 𝓢(Space (d + 1), ℂ)) x‖ ^ 2 ≤ V * (S * D ^ (d + 1)) ^ 2 := by
    intro i
    rw [integral_norm_sq_fourierInv]
    refine integral_norm_sq_le_of_support (G i) (fun x hx => ?_) fun x => ?_
    · have h1 : iteratedFDeriv ℝ (d + 1) f x ≠ 0 := fun h0 => hx (by
        rw [hG, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, h0]; rfl)
      have h2 := hts (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (d + 1) (subset_tsupport _ h1))
      simpa using h2
    · rw [hG, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
      refine ((iteratedFDeriv ℝ (d + 1) f x).le_opNorm _).trans ?_
      simpa using hder x
  have hG0 : ∫ x, ‖(𝓕⁻ f : 𝓢(Space (d + 1), ℂ)) x‖ ^ 2 ≤ V * S ^ 2 := by
    rw [integral_norm_sq_fourierInv]
    exact integral_norm_sq_le_of_support f hsupp hS
  set E : ℝ := D ^ (((d : ℝ) + 1) / 2) with hE
  have hE0 : 0 < E := Real.rpow_pos_of_pos hD0 _
  have hE2 : E ^ 2 = D ^ (d + 1) := by
    rw [hE, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  set T : Space (d + 1) → ℝ := fun x => 2 ^ (d + 1) * (‖(𝓕⁻ f : 𝓢(Space (d + 1), ℂ)) x‖ ^ 2 +
        D⁻¹ ^ (2 * (d + 1)) * (((d : ℝ) + 1) ^ d * ∑ i,
          ‖(𝓕⁻ (G i) : 𝓢(Space (d + 1), ℂ)) x‖ ^ 2)) with hT
  have iS : Integrable fun x => ∑ i, ‖(𝓕⁻ (G i) : 𝓢(Space (d + 1), ℂ)) x‖ ^ 2 :=
    integrable_finsetSum _ fun i _ => integrable_norm_sq_schwartz _
  have i0 := integrable_norm_sq_schwartz (𝓕⁻ f : 𝓢(Space (d + 1), ℂ))
  have iT : Integrable T := (i0.add ((iS.const_mul _).const_mul _)).const_mul _
  have hTle : ∫ x, T x ≤ W * S ^ 2 := by
    rw [hT, integral_const_mul, integral_add i0 ((iS.const_mul _).const_mul _), integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun i _ => integrable_norm_sq_schwartz _]
    calc _ ≤ 2 ^ (d + 1) * (V * S ^ 2 + D⁻¹ ^ (2 * (d + 1)) * (((d : ℝ) + 1) ^ d *
          ∑ _i : Fin (d + 1), V * (S * D ^ (d + 1)) ^ 2)) := by
          gcongr with i _
          exact hG1 i
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hW, mul_comm 2,
            pow_mul, inv_pow]
          push_cast
          field_simp
  have iJ : Integrable fun x : Space (d + 1) => japInv (d + 1) (D⁻¹ • x) :=
    (integrable_japInv (by omega)).comp_smul (inv_ne_zero hD0.ne')
  have hJi : ∫ x : Space (d + 1), japInv (d + 1) (D⁻¹ • x) = D ^ (d + 1) * J := by
    rw [Measure.integral_comp_smul, finrank_euclideanSpace_fin, smul_eq_mul,
      abs_of_pos (by positivity), inv_pow, inv_inv]
  calc ∫ x, ‖(𝓕⁻ f : 𝓢(Space (d + 1), ℂ)) x‖
      ≤ ∫ x, (E⁻¹ * japInv (d + 1) (D⁻¹ • x) + E * T x) := by
        refine integral_mono (SchwartzMap.integrable _).norm
          ((iJ.const_mul _).add (iT.const_mul _)) fun x => ?_
        have h1 := le_weight_split (K := ‖(𝓕⁻ f : 𝓢(Space (d + 1), ℂ)) x‖) (inv_pos.2 hE0)
          (w := (1 + ‖D⁻¹ • x‖ ^ 2) ^ (d + 1)) (by positivity)
        rw [inv_inv] at h1
        refine h1.trans (add_le_add le_rfl ?_)
        exact mul_le_mul_of_nonneg_left (weight_mul_sq_le hD0 f x) hE0.le
    _ = E * J + E * ∫ x, T x := by
        rw [integral_add (iJ.const_mul _) (iT.const_mul _), integral_const_mul, integral_const_mul,
          hJi, ← hE2]
        field_simp
    _ ≤ E * J + E * (W * S ^ 2) := by gcongr
    _ ≤ _ := by
        have h1 : 0 ≤ E * (J * S ^ 2 + W + (1 + S ^ 2)) := by positivity
        linarith

end ReverseSquareKnapp
