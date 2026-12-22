-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Basic

/-! # The sum map of a convex curve and its change of variables -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-- Transport of a density along an injective differentiable map of the plane. -/
theorem exists_transport {Θ : ℝ × ℝ → ℝ × ℝ} {Θ' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ} {D : Set (ℝ × ℝ)}
    {h : ℝ × ℝ → ℂ} (hD : MeasurableSet D)
    (hΘ : ∀ p ∈ D, HasFDerivWithinAt Θ (Θ' p) D p) (hinj : InjOn Θ D)
    (hdet : ∀ p ∈ D, (Θ' p).det ≠ 0) (hdetm : Measurable fun p => (Θ' p).det)
    (hh : Measurable h) :
    ∃ F : ℝ × ℝ → ℂ, Measurable F ∧
      (∀ e : ℝ × ℝ → ℂ, ∫ y, e y * F y = ∫ p in D, e (Θ p) * h p) ∧
      ∀ r : ℝ, 0 < r → ∫⁻ y, ‖F y‖ₑ ^ r =
        ∫⁻ p in D, ENNReal.ofReal |(Θ' p).det| ^ (1 - r) * ‖h p‖ₑ ^ r := by
  have hemb := measurableEmbedding_of_fderivWithin hD hΘ hinj
  have himg := measurable_image_of_fderivWithin hD hΘ hinj
  set k : ℝ × ℝ → ℂ := fun p => ((|(Θ' p).det|⁻¹ : ℝ) : ℂ) * h p with hk
  have hkm : Measurable k := by
    refine Measurable.mul (Complex.measurable_ofReal.comp ?_) hh
    exact (hdetm.norm).inv
  set F : ℝ × ℝ → ℂ := Function.extend (D.domRestrict Θ) (fun p : D => k p) (fun _ => 0) with hF
  have hFm : Measurable F := hemb.measurable_extend (hkm.comp measurable_subtype_coe)
    measurable_const
  have hFin : ∀ p ∈ D, F (Θ p) = k p := fun p hp =>
    hemb.injective.extend_apply (fun p : D => k p) (fun _ => 0) ⟨p, hp⟩
  have hFout : ∀ y, y ∉ Θ '' D → F y = 0 := fun y hy => by
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨p, hp⟩
    exact hy ⟨p, p.2, hp⟩
  refine ⟨F, hFm, fun e => ?_, fun r hr => ?_⟩
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Θ '' D)
      (fun y hy => by rw [hFout y hy, mul_zero]),
      integral_image_eq_integral_abs_det_fderiv_smul volume hD hΘ hinj]
    refine setIntegral_congr_fun hD fun p hp => ?_
    have h0 : ((|(Θ' p).det| : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast abs_ne_zero.2 (hdet p hp)
    simp only [hFin p hp, hk, Complex.real_smul, Complex.ofReal_inv]
    field_simp
  · have h1 : ∫⁻ y, ‖F y‖ₑ ^ r = ∫⁻ y in Θ '' D, ‖F y‖ₑ ^ r := by
      rw [← lintegral_indicator himg]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ Θ '' D
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy, hFout y hy]; simp [hr]
    rw [h1, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hD hΘ hinj]
    refine setLIntegral_congr_fun hD fun p hp => ?_
    have h0 : 0 < |(Θ' p).det| := abs_pos.2 (hdet p hp)
    have h0' : ENNReal.ofReal |(Θ' p).det| ≠ 0 := by simpa using hdet p hp
    have h2 : ‖((|(Θ' p).det|⁻¹ : ℝ) : ℂ)‖ₑ = (ENNReal.ofReal |(Θ' p).det|)⁻¹ := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 h0.le),
        ENNReal.ofReal_inv_of_pos h0]
    simp only [hFin p hp, hk]
    rw [enorm_mul, h2, ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← mul_assoc]
    congr 1
    rw [sub_eq_add_neg, ENNReal.rpow_add _ _ h0' ENNReal.ofReal_ne_top, ENNReal.rpow_one,
      ENNReal.rpow_neg, ENNReal.inv_rpow]

/-- The sum of two points on the graph of `φ`. -/
def curveMap (φ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + p.2, φ p.1 + φ p.2)

/-- The derivative of `curveMap`. -/
noncomputable def curveMapDeriv (φ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![1, 1; deriv φ p.1, deriv φ p.2]).toContinuousLinearMap

theorem det_curveMapDeriv (φ : ℝ → ℝ) (p : ℝ × ℝ) :
    (curveMapDeriv φ p).det = deriv φ p.2 - deriv φ p.1 := by
  unfold curveMapDeriv
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

theorem hasFDerivAt_curveMap {φ : ℝ → ℝ} {p : ℝ × ℝ} (h1 : DifferentiableAt ℝ φ p.1)
    (h2 : DifferentiableAt ℝ φ p.2) : HasFDerivAt (curveMap φ) (curveMapDeriv φ p) p := by
  unfold curveMapDeriv
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have h := HasFDerivAt.prodMk (𝕜 := ℝ) (hasFDerivAt_fst.add hasFDerivAt_snd)
    ((h1.hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst).add
      (h2.hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd))
  change HasFDerivAt (fun x : ℝ × ℝ => (x.1 + x.2, φ x.1 + φ x.2)) _ p
  simpa [Function.comp_def] using h

/-- Two increments of equal length of a function with increasing derivative. -/
theorem increment_lt {φ : ℝ → ℝ} {K : Set ℝ} (hK : OrdConnected K)
    (hφ : ∀ s ∈ K, DifferentiableAt ℝ φ s)
    (hmono : ∀ v ∈ K, ∀ w ∈ K, v < w → deriv φ v < deriv φ w) {v v' w' w : ℝ}
    (hv : v ∈ K) (hw : w ∈ K) (h1 : v < v') (h2 : v' < w') (h3 : w' < w)
    (hs : v + w = v' + w') : φ v' + φ w' < φ v + φ w := by
  have hsub : ∀ s, v ≤ s → s ≤ w → s ∈ K := fun s hs1 hs2 => hK.out hv hw ⟨hs1, hs2⟩
  obtain ⟨x, hx, hx'⟩ := exists_deriv_eq_slope φ h1
    (fun s hs => (hφ s (hsub s hs.1 (by linarith [hs.2]))).continuousAt.continuousWithinAt)
    (fun s hs => (hφ s (hsub s hs.1.le (by linarith [hs.2]))).differentiableWithinAt)
  obtain ⟨y, hy, hy'⟩ := exists_deriv_eq_slope φ h3
    (fun s hs => (hφ s (hsub s (by linarith [hs.1]) hs.2)).continuousAt.continuousWithinAt)
    (fun s hs => (hφ s (hsub s (by linarith [hs.1]) hs.2.le)).differentiableWithinAt)
  have hlt := hmono x (hsub x hx.1.le (by linarith [hx.2])) y (hsub y (by linarith [hy.1]) hy.2.le)
    (by linarith [hx.2, hy.1])
  rw [hx', hy', show w - w' = v' - v by linarith, div_lt_div_iff_of_pos_right (by linarith)] at hlt
  linarith

theorem injOn_curveMap {φ : ℝ → ℝ} {K : Set ℝ} (hK : OrdConnected K)
    (hφ : ∀ s ∈ K, DifferentiableAt ℝ φ s)
    (hmono : ∀ v ∈ K, ∀ w ∈ K, v < w → deriv φ v < deriv φ w) :
    InjOn (curveMap φ) {p | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 < p.2} := by
  rintro ⟨v, w⟩ ⟨hv, hw, hvw⟩ ⟨v', w'⟩ ⟨hv', hw', hvw'⟩ h
  simp only [curveMap, Prod.mk.injEq] at h hv hw hvw hv' hw' hvw'
  obtain ⟨h1, h2⟩ := h
  rcases lt_trichotomy v v' with hlt | heq | hgt
  · have := increment_lt hK hφ hmono hv hw hlt hvw' (by linarith) h1
    linarith
  · subst heq
    simp only [Prod.mk.injEq, true_and]
    linarith
  · have := increment_lt hK hφ hmono hv' hw' hgt hvw (by linarith) h1.symm
    linarith

end ReverseSquareKnapp
