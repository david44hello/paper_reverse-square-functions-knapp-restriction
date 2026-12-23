-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.FiberSize.Fiber
public import ReverseSquareKnapp.Energy.FiberSize.Scalar
public import ReverseSquareKnapp.Energy.CofactorDivergence

/-! # The Dirichlet inequality for the cofactor on one fiber -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal ContDiff Quaternion

variable {n : ℕ} {U : Set (Space 3)} {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ V : ℝ}
  {D : Set (Slot (n + 1))} {r : Slot (n + 1) → ℝ} {z : Space 3} {E : Set (Slot n)}

/-! ### Periodicity -/

lemma PeriodicFiberSize.hessQ (hE : IsOpen E) {f : Slot n → ℝ} (hf : PeriodicFiberSize O ℓ E f) :
    PeriodicFiberSize O ℓ E (hessQ f) := by
  refine fun Y hY k => ⟨(hf Y hY k).1, ?_⟩
  ext1 μ ν
  simp only [ReverseSquareKnapp.hessQ]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  congr 1
  exact (((hf.pd hE (ν, β)).pd hE (μ, α)) Y hY k).2

lemma PeriodicFiberSize.comp {β γ : Type*} {f : Slot n → β} (hf : PeriodicFiberSize O ℓ E f)
    (g : β → γ) : PeriodicFiberSize O ℓ E fun Y => g (f Y) :=
  fun Y hY k => ⟨(hf Y hY k).1, congrArg g (hf Y hY k).2⟩

lemma PeriodicFiberSize.partsField (hE : IsOpen E) {A : Slot n → QMat n} {w : Slot n → ℝ}
    (hA : PeriodicFiberSize O ℓ E A) (hw : PeriodicFiberSize O ℓ E w) (j : Fin n × Fin 3) :
    PeriodicFiberSize O ℓ E (partsField (realTensor_parts A) w j) := by
  have h1 : ∀ i, PeriodicFiberSize O ℓ E (realTensor_parts A i j) := fun i =>
    hA.comp fun M => sandL_parts i.2 j.2 (M i.1 j.1)
  refine fun Y hY k => ⟨(hA Y hY k).1, ?_⟩
  simp only [ReverseSquareKnapp.partsField]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h1 i Y hY k).2, (hw Y hY k).2, (hw.pd hE i Y hY k).2, ((h1 i).pd hE i Y hY k).2]

/-! ### Divergence-free tensors -/

lemma divDiv_eq_zero_fiberSize (hE : IsOpen E) {A : Slot n → QMat n}
    (hA : ∀ Y ∈ E, colDiv A Y = 0) {Y : Slot n} (hY : Y ∈ E) : divDiv A Y = 0 := by
  rw [divDiv]
  refine Finset.sum_eq_zero fun ν _ => Finset.sum_eq_zero fun β _ => ?_
  have h : (fun y => (colDiv A y ν * slotUnit β).re) =ᶠ[𝓝 Y] fun _ => 0 := by
    filter_upwards [hE.mem_nhds hY] with y hy
    simp [hA y hy]
  rw [slotDeriv, h.fderiv_eq]
  simp

lemma eventuallyEq_zero_partsField {A : Slot n → QMat n} {w : Slot n → ℝ} {Y : Slot n}
    (hw : w =ᶠ[𝓝 Y] fun _ => 0) (j : Fin n × Fin 3) :
    partsField (realTensor_parts A) w j =ᶠ[𝓝 Y] fun _ => 0 := by
  filter_upwards [hw.eventually_nhds] with y hy
  have h1 : ∀ i, pdParts i w y = 0 := fun i => by
    rw [pdParts, Filter.EventuallyEq.fderiv_eq hy]
    simp
  simp [partsField, h1, hy.self_of_nhds]

/-- The Hessian of a function that vanishes near the wall has mean zero against a divergence-free
Hermitian field. -/
lemma integral_qPair_hessQ_eq_zero (hR : IsRegion U O ℓ D r V) (hz : z ∈ U) {A : Slot n → QMat n}
    {w : Slot n → ℝ} (hA : ∀ μ ν, ContDiffOn ℝ ∞ (fun Y => A Y μ ν) (domFiberSize D z))
    (hAh : ∀ Y ∈ domFiberSize D z, (A Y).IsHermitian)
    (hAp : PeriodicFiberSize O ℓ (domFiberSize D z) A)
    (hAd : ∀ Y ∈ domFiberSize D z, colDiv A Y = 0) (hw : ContDiffOn ℝ ∞ w (domFiberSize D z))
    (hwp : PeriodicFiberSize O ℓ (domFiberSize D z) w)
    (hw0 : ∀ Y, r (joinSlot z Y) = 0 → w =ᶠ[𝓝 Y] fun _ => 0) :
    ∫ Y in fiberSet O ℓ r z, qPair (A Y) (hessQ w Y) = 0 := by
  have hE := hR.isOpen_domFiberSize z
  have hb := contDiffOn_realTensor_parts hA
  have key : ∀ j : Fin n × Fin 3,
      IntegrableOn (pdParts j (partsField (realTensor_parts A) w j)) (fiberSet O ℓ r z) ∧
        ∫ Y in fiberSet O ℓ r z, pdParts j (partsField (realTensor_parts A) w j) Y = 0 := fun j =>
    hR.integral_slotDeriv_fiberSize hz (contDiffOn_partsField hE hb hw j) (hAp.partsField hE hwp j)
      (fun Y hY => eventuallyEq_zero_partsField (hw0 Y hY) j) j.1 j.2
  have hsum : ∫ Y in fiberSet O ℓ r z,
      ∑ j, pdParts j (partsField (realTensor_parts A) w j) Y = 0 := by
    rw [integral_finsetSum _ fun j _ => (key j).1]
    exact Finset.sum_eq_zero fun j _ => (key j).2
  rw [← hsum]
  refine setIntegral_congr_fun (hR.measurableSet_fiberSize hz) fun Y hY => ?_
  have hYE : Y ∈ domFiberSize D z := hR.subset_domFiberSize hz (fiberSet_subset_fiberSize hY)
  change qPair (A Y) (hessQ w Y) = ∑ j, pdParts j (partsField (realTensor_parts A) w j) Y
  rw [sum_pd_partsField hE hb hw (fun i j y hy => realTensor_symm_parts (hAh y hy) i j) hYE,
    ← divDiv_eq_parts hE hA hYE, divDiv_eq_zero_fiberSize hE hAd hYE, mul_zero, sub_zero,
    qPair_hessQ_eq_parts]

/-- The Dirichlet inequality: a divergence-free positive field pairs nonnegatively with the Hessian
of `u`, weighted by `-u`, if `u ≤ 0` vanishes on the wall. -/
lemma integral_neg_mul_qPair_nonneg (hR : IsRegion U O ℓ D r V) (hz : z ∈ U) {A : Slot n → QMat n}
    {u : Slot n → ℝ} (hA : ∀ μ ν, ContDiffOn ℝ ∞ (fun Y => A Y μ ν) (domFiberSize D z))
    (hAh : ∀ Y ∈ domFiberSize D z, (A Y).IsHermitian)
    (hAp : PeriodicFiberSize O ℓ (domFiberSize D z) A)
    (hAd : ∀ Y ∈ domFiberSize D z, colDiv A Y = 0)
    (hApos : ∀ Y ∈ fiberSet O ℓ r z, QPos (A Y)) (hu : ContDiffOn ℝ ∞ u (domFiberSize D z))
    (hup : PeriodicFiberSize O ℓ (domFiberSize D z) u) (hu0 : ∀ Y, r (joinSlot z Y) = 0 → u Y = 0)
    (hun : ∀ Y ∈ fiberSet O ℓ r z, u Y ≤ 0) :
    0 ≤ ∫ Y in fiberSet O ℓ r z, -u Y * qPair (A Y) (hessQ u Y) := by
  have hE := hR.isOpen_domFiberSize z
  have hSm := hR.measurableSet_fiberSize (O := O) (ℓ := ℓ) hz
  have hSE : fiberSet O ℓ r z ⊆ domFiberSize D z :=
    fiberSet_subset_fiberSize.trans (hR.subset_domFiberSize hz)
  have hq : ContDiffOn ℝ ∞ (fun Y => qPair (A Y) (hessQ u Y)) (domFiberSize D z) :=
    contDiffOn_qPair_parts hA (contDiffOn_hessQ hE hu)
  have hstep : ∀ ε > 0,
      0 ≤ ∫ Y in fiberSet O ℓ r z, -truncId ε (u Y) * qPair (A Y) (hessQ u Y) := by
    intro ε hε
    have hd1 : ContDiffOn ℝ ∞ (fun Y => truncId ε (u Y)) (domFiberSize D z) :=
      (contDiff_truncId ε).comp_contDiffOn hu
    have hd2 : ContDiffOn ℝ ∞ (fun Y => deriv (truncId ε) (u Y)) (domFiberSize D z) :=
      (contDiff_infty_iff_deriv.1 (contDiff_truncId ε)).2.comp_contDiffOn hu
    have hi1 := hR.integrableOn_fiberSize (O := O) (ℓ := ℓ) hz (hd1.mul hq)
    have hi2 := hR.integrableOn_fiberSize (O := O) (ℓ := ℓ) hz
      (hd2.mul (contDiffOn_qForm_parts hA (contDiffOn_gradQ hE hu)))
    have h0 := integral_qPair_hessQ_eq_zero (w := fun Y => truncSq ε (u Y)) hR hz hA hAh hAp hAd
      ((contDiff_truncSq ε).comp_contDiffOn hu) (hup.comp (truncSq ε)) (fun Y hY => by
        have hYE : Y ∈ domFiberSize D z := hR.mem_domFiberSize hz hY.le
        have hc : ContinuousAt u Y := (hu.contDiffAt (hE.mem_nhds hYE)).continuousAt
        filter_upwards [hc.eventually_const_lt (show -ε < u Y by rw [hu0 Y hY]; linarith)]
          with y hy
        exact truncSq_eq_zero hε hy.le)
    have h1 : ∫ Y in fiberSet O ℓ r z, qPair (A Y) (hessQ (fun Y => truncSq ε (u Y)) Y) =
        ∫ Y in fiberSet O ℓ r z, (truncId ε (u Y) * qPair (A Y) (hessQ u Y) +
          deriv (truncId ε) (u Y) * qForm (A Y) (gradQ u Y)) := by
      refine setIntegral_congr_fun hSm fun Y hY => ?_
      have hu2 : ContDiffAt ℝ 2 u Y := (hu.contDiffAt (hE.mem_nhds (hSE hY))).of_le (by simp)
      have hs2 : ContDiffAt ℝ 2 (truncSq ε) (u Y) :=
        ((contDiff_truncSq ε).of_le (by simp)).contDiffAt
      change qPair (A Y) (hessQ (fun Y => truncSq ε (u Y)) Y) = _
      rw [hessQ_comp hs2 hu2, qPair_add_right_parts, qPair_smul_right_parts,
        qPair_smul_right_parts, qPair_qOuter, deriv_truncSq]
    have h2 : 0 ≤ ∫ Y in fiberSet O ℓ r z, deriv (truncId ε) (u Y) * qForm (A Y) (gradQ u Y) :=
      setIntegral_nonneg hSm fun Y hY =>
        mul_nonneg (deriv_truncId_nonneg hε _) ((hApos Y hY).2 _)
    rw [h1, integral_add hi1 hi2] at h0
    simp only [neg_mul, integral_neg]
    linarith
  have hlim : Tendsto (fun ε : ℝ => ∫ Y in fiberSet O ℓ r z,
      -truncId ε (u Y) * qPair (A Y) (hessQ u Y)) (𝓝[>] 0)
      (𝓝 (∫ Y in fiberSet O ℓ r z, -u Y * qPair (A Y) (hessQ u Y))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun Y => ‖u Y * qPair (A Y) (hessQ u Y)‖) ?_ ?_
      (hR.integrableOn_fiberSize hz (hu.mul hq)).norm ?_
    · refine Eventually.of_forall fun ε => ?_
      have h1 : ContDiffOn ℝ ∞ (fun Y => -truncId ε (u Y)) (domFiberSize D z) :=
        ((contDiff_truncId ε).comp_contDiffOn hu).neg
      exact (hR.integrableOn_fiberSize hz (h1.mul hq)).aestronglyMeasurable
    · refine Eventually.of_forall fun ε => Eventually.of_forall fun Y => ?_
      rw [norm_mul, norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_right (abs_truncId_le ε (u Y)) (norm_nonneg _)
    · refine (ae_restrict_iff' hSm).2 (Eventually.of_forall fun Y hY => ?_)
      exact (tendsto_truncId (hun Y hY)).neg.mul_const _
  exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with ε hε using hstep ε hε)

end ReverseSquareKnapp
