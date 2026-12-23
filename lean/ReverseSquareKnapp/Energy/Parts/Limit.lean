-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Parts.Truncate

/-! # Removal of the cutoff at the wall -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix
open scoped ContDiff Quaternion

variable {n : ℕ} {U : Set (Space 3)} {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ V P κ : ℝ}
  {D : Set (Slot (n + 1))} {r u : Slot (n + 1) → ℝ} {A : Slot (n + 1) → QMat (n + 1)}
  {η : Space 3 → ℝ}

/-- The difference of the two integrands of the integration by parts formula. -/
noncomputable def partsDefect (A : Slot (n + 1) → QMat (n + 1)) (η : Space 3 → ℝ)
    (u : Slot (n + 1) → ℝ) (x : Slot (n + 1)) : ℝ :=
  η (timePart x) * qPair (A x) (hessQ u x) - u x * partsRHS A η x

/-- The wall terms of the Hessian of the function truncated by `φ`. -/
noncomputable def wallTerms (A : Slot (n + 1) → QMat (n + 1)) (φ : ℝ → ℝ)
    (r u : Slot (n + 1) → ℝ) (x : Slot (n + 1)) : ℝ :=
  u x * (deriv φ (r x) * qPair (A x) (hessQ r x)) +
    u x * (deriv (deriv φ) (r x) * qForm (A x) (gradQ r x)) +
    deriv φ (r x) * crossPair_parts (A x) (gradQ r x) (gradQ u x)

lemma contDiffOn_partsDefect (hD : IsOpen D) (hu : ContDiffOn ℝ ∞ u D)
    (hA : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => A x μ ν) D) (hherm : ∀ x ∈ D, (A x).IsHermitian)
    (hη : ContDiff ℝ ∞ η) : ContDiffOn ℝ ∞ (partsDefect A η u) D :=
  ((contDiff_comp_timePart_parts hη).contDiffOn.mul (contDiffOn_qPair_parts hA (contDiffOn_hessQ hD hu))).sub
    (hu.mul (contDiffOn_partsRHS hD hη hA hherm))

lemma contDiffOn_wallTerms (hD : IsOpen D) (hr : ContDiffOn ℝ ∞ r D) (hu : ContDiffOn ℝ ∞ u D)
    (hA : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => A x μ ν) D) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiffOn ℝ ∞ (wallTerms A φ r u) D := by
  have h1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.1 hφ).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.1 h1).2
  have hgr := contDiffOn_gradQ hD hr
  have hgu := contDiffOn_gradQ hD hu
  exact ((hu.mul ((h1.comp_contDiffOn hr).mul (contDiffOn_qPair_parts hA (contDiffOn_hessQ hD hr)))).add
    (hu.mul ((h2.comp_contDiffOn hr).mul (contDiffOn_qForm_parts hA hgr)))).add
    ((h1.comp_contDiffOn hr).mul (contDiffOn_crossPair_parts hA hgr hgu))

/-- The truncated defect is the integral of the wall terms. -/
lemma integral_truncated_defect (hR : IsRegion U O ℓ D r V) (hu : IsWallFunction U O ℓ D r P u)
    (hA : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => A x μ ν) D) (hherm : ∀ x ∈ D, (A x).IsHermitian)
    (hAper : PeriodicOn O ℓ D A) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηU : tsupport η ⊆ U) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {ε : ℝ} (hε : 0 < ε)
    (hφ0 : ∀ t, -ε < t → φ t = 0) :
    ∫ x in regionCell (tsupport η) O ℓ r, φ (r x) * partsDefect A η u x =
      -∫ x in regionCell (tsupport η) O ℓ r, η (timePart x) * wallTerms A φ r u x := by
  have hD := hR.isOpen
  have hφr : ContDiffOn ℝ ∞ (fun x => φ (r x)) D := hφ.comp_contDiffOn hR.smooth
  have h := integral_truncated_eq_zero hR hA hherm hAper hη hηc hηU (hφr.mul hu.smooth)
    (fun x hx k => ⟨(hu.periodic x hx k).1, by
      rw [(hu.periodic x hx k).2, (hR.periodic x hx k).2]⟩) hε
    (fun x _ hrx => by rw [hφ0 _ hrx, zero_mul])
  have hi1 := hR.integrableOn_regionCell hηc hηU
    (hφr.mul (contDiffOn_partsDefect hD hu.smooth hA hherm hη))
  have hi2 := hR.integrableOn_regionCell hηc hηU
    ((contDiff_comp_timePart_parts hη).contDiffOn.mul (contDiffOn_wallTerms hD hR.smooth hu.smooth hA hφ))
  rw [eq_neg_iff_add_eq_zero, ← integral_add hi1 hi2, ← h]
  refine setIntegral_congr_fun (hR.measurableSet_regionCell hηc hηU) fun x hx => ?_
  have hxD : x ∈ D := hR.subset (regionK_subset_body hηU (regionCell_subset hx))
  have h1 := qPair_hessQ_cutoff (A x) hφ
    ((hR.smooth.contDiffAt (hD.mem_nhds hxD)).of_le (by simp))
    ((hu.smooth.contDiffAt (hD.mem_nhds hxD)).of_le (by simp))
  change φ (r x) * partsDefect A η u x + η (timePart x) * wallTerms A φ r u x =
    η (timePart x) * qPair (A x) (hessQ (fun y => φ (r y) * u y) x) -
      φ (r x) * u x * partsRHS A η x
  rw [h1, partsDefect, wallTerms]
  ring

/-- The size of the wall terms at one point of the layer. -/
lemma abs_wallTerms_le {χ : ℝ → ℝ} {c ε δ M : ℝ} (hc : 0 < c) (hε : 0 < ε) (hP : 0 ≤ P)
    (hd1 : ∀ t, |deriv χ t| ≤ c) (hd2 : ∀ t, |deriv (deriv χ) t| ≤ c) {x : Slot (n + 1)}
    (hu : |u x| ≤ 2 * ε * P) (h1 : |qPair (A x) (hessQ r x)| ≤ M)
    (h2 : |qForm (A x) (gradQ r x)| ≤ κ + δ)
    (h3 : |crossPair_parts (A x) (gradQ r x) (gradQ u x)| ≤ 2 * P * κ + δ) :
    |wallTerms A (fun t => χ (ε⁻¹ * t)) r u x| ≤
      2 * P * c * M + 2 * P * c * ε⁻¹ * (κ + δ) + c * ε⁻¹ * (2 * P * κ + δ) := by
  have hε' : 0 < ε⁻¹ := inv_pos.2 hε
  have hee : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have e1 : |ε⁻¹ * deriv χ (ε⁻¹ * r x)| ≤ ε⁻¹ * c := by
    rw [abs_mul, abs_of_pos hε']
    exact mul_le_mul_of_nonneg_left (hd1 _) hε'.le
  have e2 : |ε⁻¹ ^ 2 * deriv (deriv χ) (ε⁻¹ * r x)| ≤ ε⁻¹ ^ 2 * c := by
    rw [abs_mul, abs_of_pos (pow_pos hε' 2)]
    exact mul_le_mul_of_nonneg_left (hd2 _) (by positivity)
  rw [wallTerms, deriv_deriv_scaled_parts, deriv_scaled_parts]
  refine (abs_add_three _ _ _).trans (add_le_add_three ?_ ?_ ?_)
  · rw [abs_mul, abs_mul]
    calc |u x| * (|ε⁻¹ * deriv χ (ε⁻¹ * r x)| * |qPair (A x) (hessQ r x)|)
        ≤ 2 * ε * P * (ε⁻¹ * c * M) := by gcongr
      _ = ε * ε⁻¹ * (2 * P * c * M) := by ring
      _ = 2 * P * c * M := by rw [hee, one_mul]
  · rw [abs_mul, abs_mul]
    calc |u x| * (|ε⁻¹ ^ 2 * deriv (deriv χ) (ε⁻¹ * r x)| * |qForm (A x) (gradQ r x)|)
        ≤ 2 * ε * P * (ε⁻¹ ^ 2 * c * (κ + δ)) := by gcongr
      _ = ε * ε⁻¹ * (2 * P * c * ε⁻¹ * (κ + δ)) := by ring
      _ = 2 * P * c * ε⁻¹ * (κ + δ) := by rw [hee, one_mul]
  · rw [abs_mul]
    calc |ε⁻¹ * deriv χ (ε⁻¹ * r x)| * |crossPair_parts (A x) (gradQ r x) (gradQ u x)|
        ≤ ε⁻¹ * c * (2 * P * κ + δ) := by gcongr
      _ = c * ε⁻¹ * (2 * P * κ + δ) := by ring

/-- The bound of the truncated defect. -/
lemma abs_truncated_defect_le {χ : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ t, -1 ≤ t → χ t = 0) (hd1 : ∀ t, |deriv χ t| ≤ c)
    (hd2 : ∀ t, |deriv (deriv χ) t| ≤ c)
    (hd0 : ∀ t, t < -2 → deriv χ t = 0 ∧ deriv (deriv χ) t = 0)
    (hR : IsRegion U O ℓ D r V) (hV : 0 ≤ V) (hP : 0 ≤ P) (hu : IsWallFunction U O ℓ D r P u)
    (hA : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => A x μ ν) D) (hherm : ∀ x ∈ D, (A x).IsHermitian)
    (hAper : PeriodicOn O ℓ D A) (hκ0 : 0 ≤ κ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη0 : ∀ z, 0 ≤ η z) (hηU : tsupport η ⊆ U) {M δ t ε : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (hb : ∀ x ∈ regionK (tsupport η) O ℓ r, |qPair (A x) (hessQ r x)| ≤ M ∧
      (-t ≤ r x → |qForm (A x) (gradQ r x)| ≤ κ + δ ∧
        |crossPair_parts (A x) (gradQ r x) (gradQ u x)| ≤ 2 * P * κ + δ)) (hε : 0 < ε)
    (hεt : 2 * ε ≤ t) :
    |∫ x in regionCell (tsupport η) O ℓ r, χ (ε⁻¹ * r x) * partsDefect A η u x| ≤
      V * (∫ z, η z) *
        (4 * P * c * M * ε + 4 * P * c * (κ + δ) + 2 * c * (2 * P * κ + δ)) := by
  have hε' : 0 < ε⁻¹ := inv_pos.2 hε
  have hee : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε.ne'
  have hφ : ContDiff ℝ ∞ fun t => χ (ε⁻¹ * t) := hχ.comp (contDiff_const.mul contDiff_id)
  rw [integral_truncated_defect hR hu hA hherm hAper hη hηc hηU hφ hε
    (fun t ht => hχ0 _ (by nlinarith)), abs_neg]
  set N := 2 * P * c * M + 2 * P * c * ε⁻¹ * (κ + δ) + c * ε⁻¹ * (2 * P * κ + δ) with hN
  have hN0 : 0 ≤ N := by positivity
  set S := regionCell (tsupport η) O ℓ r with hS
  set T := S ∩ {x | -(2 * ε) ≤ r x} with hT
  have hTm : MeasurableSet T := hR.measurableSet_regionLayer hηc hηU _
  have hSm : MeasurableSet S := hR.measurableSet_regionCell hηc hηU
  have hηi : IntegrableOn (fun x : Slot (n + 1) => N * η (timePart x)) S :=
    hR.integrableOn_regionCell hηc hηU
      (contDiffOn_const.mul (contDiff_comp_timePart_parts hη).contDiffOn)
  have hpt : ∀ x ∈ S, ‖η (timePart x) * wallTerms A (fun t => χ (ε⁻¹ * t)) r u x‖ ≤
      T.indicator (fun x => N * η (timePart x)) x := by
    intro x hx
    have hxK := regionCell_subset hx
    have hxb := regionK_subset_body hηU hxK
    by_cases hxT : -(2 * ε) ≤ r x
    · rw [indicator_of_mem (show x ∈ T from ⟨hx, hxT⟩), norm_mul, Real.norm_of_nonneg (hη0 _),
        mul_comm, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (hη0 _)
      obtain ⟨h1, h23⟩ := hb x hxK
      obtain ⟨h2, h3⟩ := h23 (by linarith)
      refine abs_wallTerms_le hc hε hP hd1 hd2 ?_ h1 h2 h3
      rw [abs_of_nonpos (hu.nonpos x hxb)]
      nlinarith [hu.lower x hxb]
    · rw [indicator_of_notMem fun h => hxT h.2]
      have h2 : ε⁻¹ * r x < -2 := by
        have := mul_lt_mul_of_pos_left (not_le.1 hxT) hε'
        linarith [show ε⁻¹ * -(2 * ε) = -2 * (ε⁻¹ * ε) by ring]
      simp [wallTerms, deriv_scaled_parts, (hd0 _ h2).1, (hd0 _ h2).2]
  have h1 := norm_integral_le_of_norm_le (hηi.integrable.indicator hTm)
    ((ae_restrict_iff' hSm).2 (Eventually.of_forall hpt))
  rw [setIntegral_indicator hTm, show S ∩ T = T from inter_eq_self_of_subset_right inter_subset_left,
    integral_const_mul, Real.norm_eq_abs] at h1
  refine h1.trans ?_
  have h2 := hR.integral_layer_le hV hηc hηU hη.continuous hη0
    (fun z hz => image_eq_zero_of_notMem_tsupport hz) (t := 2 * ε) (by positivity)
  refine (mul_le_mul_of_nonneg_left h2 hN0).trans (le_of_eq ?_)
  have h3 : N * ε = 2 * P * c * M * ε + 2 * P * c * (κ + δ) + c * (2 * P * κ + δ) := by
    calc N * ε = 2 * P * c * M * ε + (ε⁻¹ * ε) * (2 * P * c * (κ + δ)) +
          (ε⁻¹ * ε) * (c * (2 * P * κ + δ)) := by rw [hN]; ring
      _ = _ := by rw [hee]; ring
  calc N * (V * (2 * ε) * ∫ z, η z) = V * (∫ z, η z) * (2 * (N * ε)) := by ring
    _ = _ := by rw [h3]; ring

/-- The truncated defects converge to the full defect. -/
lemma tendsto_truncated_defect {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ t, t ≤ -2 → χ t = 1)
    (hχb : ∀ t, |χ t| ≤ 1) (hR : IsRegion U O ℓ D r V) (hu : ContDiffOn ℝ ∞ u D)
    (hA : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => A x μ ν) D) (hherm : ∀ x ∈ D, (A x).IsHermitian)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ U) :
    Tendsto (fun ε : ℝ => ∫ x in regionCell (tsupport η) O ℓ r,
      χ (ε⁻¹ * r x) * partsDefect A η u x) (𝓝[>] 0)
      (𝓝 (∫ x in regionCell (tsupport η) O ℓ r, partsDefect A η u x)) := by
  have hJ := contDiffOn_partsDefect hR.isOpen hu hA hherm hη
  have hSm := hR.measurableSet_regionCell hηc hηU
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖partsDefect A η u x‖) ?_ ?_
    (hR.integrableOn_regionCell hηc hηU hJ).norm ?_
  · refine Eventually.of_forall fun ε => ?_
    have h1 : ContDiffOn ℝ ∞ (fun x => χ (ε⁻¹ * r x)) D :=
      hχ.comp_contDiffOn (contDiffOn_const.mul hR.smooth)
    exact (hR.integrableOn_regionCell hηc hηU (h1.mul hJ)).aestronglyMeasurable
  · refine Eventually.of_forall fun ε => Eventually.of_forall fun x => ?_
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχb _)
  · refine (ae_restrict_iff' hSm).2 (Eventually.of_forall fun x hx => ?_)
    have hrx : r x < 0 := hx.2.2
    refine tendsto_const_nhds.congr' ?_
    have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < -r x / 2 :=
      (eventually_lt_nhds (by linarith)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, self_mem_nhdsWithin] with ε hε1 hε0
    have hε0' : 0 < ε := hε0
    have h2 : ε⁻¹ * r x ≤ -2 := by
      rw [inv_mul_le_iff₀ hε0']
      linarith
    rw [hχ1 _ h2, one_mul]

end ReverseSquareKnapp
