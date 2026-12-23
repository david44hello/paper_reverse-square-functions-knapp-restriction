-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.FiberVolume.Shear
public import ReverseSquareKnapp.Energy.Torus

/-! # Volumes of one period of the fixed ellipsoid and of its layers -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

namespace FiberAlg

variable {d : ℕ}

/-- The quadratic form `|W|²/w₀² + 100 |Q|²`. -/
noncomputable def refForm (w₀ : ℝ) (Y : Slot (d + 1)) : ℝ :=
  (∑ j : Fin d, ‖auxPart Y j.castSucc‖ ^ 2) / w₀ ^ 2 + 100 * ‖auxPart Y (Fin.last d)‖ ^ 2

/-- One period of the ellipsoid `|W|²/w₀² + 100 |Q|² ≤ ρ`. -/
def refBall (O : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)) (ℓ w₀ ρ : ℝ) : Set (Slot (d + 1)) :=
  {Y | posPart Y ∈ torusCell O ℓ ∧ refForm w₀ Y ≤ ρ}

lemma continuous_refForm (w₀ : ℝ) : Continuous (refForm w₀ : Slot (d + 1) → ℝ) := by
  have h : ∀ i, Continuous fun Y : Slot (d + 1) => auxPart Y i := fun i =>
    (continuous_apply i).comp continuous_auxPart_fiberAlgebra
  exact ((continuous_finsetSum _ fun j _ => (h _).norm.pow 2).div_const _).add
    (continuous_const.mul ((h _).norm.pow 2))

lemma continuous_posPart_slot {n : ℕ} : Continuous (posPart : Slot n → Space n) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (EuclideanSpace.proj (𝕜 := ℝ) (i, (0 : Fin 3))).continuous)

lemma measurableSet_refBall (O : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)) (ℓ w₀ ρ : ℝ) :
    MeasurableSet (refBall O ℓ w₀ ρ) :=
  (continuous_posPart_slot.measurable (measurableSet_torusCell O ℓ)).inter
    ((continuous_refForm w₀).measurable measurableSet_Iic)

lemma norm_sq_slot_fiberVolume {n : ℕ} (Y : Slot n) :
    ‖Y‖ ^ 2 = ‖posPart Y‖ ^ 2 + ∑ i, ‖auxPart Y i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [posPart, auxPart, sq]
  ring

/-- The scaling of the ellipsoids. -/
lemma volume_refBall_sq (O : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)) (ℓ w₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    volume (refBall O ℓ w₀ (r ^ 2)) =
      ENNReal.ofReal ((r ^ 2) ^ (d + 1)) * volume (refBall O ℓ w₀ 1) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [volume_eq_fibMap hr' hr.ne' (g := fun _ => 0) measurable_const]
  congr 1
  · rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
    ring_nf
  · congr 1
    ext Y
    simp only [refBall, mem_preimage, mem_ofPred_eq, posPart_fibMap]
    refine and_congr_right fun _ => ?_
    have h1 : refForm w₀ (fibMap (r : ℂ) r (fun _ => 0) Y) = r ^ 2 * refForm w₀ Y := by
      simp only [refForm, auxPart_fibMap_castSucc, auxPart_fibMap_last, mul_zero, zero_add,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_pow, ← Finset.mul_sum]
      ring
    rw [h1]
    exact mul_le_iff_le_one_right (by positivity)

/-- The radius of a ball that contains one period of the ellipsoid. -/
noncomputable def refRadius (d : ℕ) (ℓ w₀ : ℝ) : ℝ := √((d + 1 : ℕ) : ℝ) * ℓ + w₀ + 1

/-- A bound for the volume of one period of the ellipsoid. -/
noncomputable def refVol (d : ℕ) (ℓ w₀ : ℝ) : ℝ :=
  volume.real (Metric.closedBall (0 : Slot (d + 1)) (refRadius d ℓ w₀))

lemma refVol_nonneg (d : ℕ) (ℓ w₀ : ℝ) : 0 ≤ refVol d ℓ w₀ := measureReal_nonneg

lemma volume_refBall_one_le (O : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)) {ℓ w₀ : ℝ} (hℓ : 0 < ℓ)
    (hw₀ : 0 < w₀) : volume (refBall O ℓ w₀ 1) ≤ ENNReal.ofReal (refVol d ℓ w₀) := by
  rw [refVol, measureReal_def, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  refine measure_mono ?_
  rintro Y ⟨h1, h2⟩
  rw [mem_closedBall_zero_iff]
  have h3 := norm_le_of_mem_torusCell hℓ.le h1
  have hA : 0 ≤ √((d + 1 : ℕ) : ℝ) * ℓ := by positivity
  rw [refForm] at h2
  have h4 : 0 ≤ (∑ j : Fin d, ‖auxPart Y j.castSucc‖ ^ 2) / w₀ ^ 2 := by positivity
  have h5 : 0 ≤ ‖auxPart Y (Fin.last d)‖ ^ 2 := by positivity
  have h6 : (∑ j : Fin d, ‖auxPart Y j.castSucc‖ ^ 2) ≤ w₀ ^ 2 := by
    have : (∑ j : Fin d, ‖auxPart Y j.castSucc‖ ^ 2) / w₀ ^ 2 ≤ 1 := by linarith
    rwa [div_le_one (by positivity)] at this
  have h7 : ‖posPart Y‖ ^ 2 ≤ (√((d + 1 : ℕ) : ℝ) * ℓ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h3 2
  have h8 : ‖Y‖ ^ 2 ≤ refRadius d ℓ w₀ ^ 2 := by
    rw [norm_sq_slot_fiberVolume, Fin.sum_univ_castSucc, refRadius]
    nlinarith [mul_nonneg hA hw₀.le]
  exact (sq_le_sq₀ (norm_nonneg _) (by rw [refRadius]; positivity)).1 h8

/-- The layers of the ellipsoid. -/
lemma volume_refLayer_le (O : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)) {ℓ w₀ : ℝ} (hℓ : 0 < ℓ)
    (hw₀ : 0 < w₀) {t : ℝ} (ht : 0 ≤ t) :
    volume {Y : Slot (d + 1) | posPart Y ∈ torusCell O ℓ ∧ -t ≤ refForm w₀ Y - 1 ∧
      refForm w₀ Y - 1 ≤ 0} ≤ ENNReal.ofReal (((d : ℝ) + 1) * refVol d ℓ w₀ * t) := by
  set E := {Y : Slot (d + 1) | posPart Y ∈ torusCell O ℓ ∧ -t ≤ refForm w₀ Y - 1 ∧
      refForm w₀ Y - 1 ≤ 0} with hE
  have hV := volume_refBall_one_le O hℓ hw₀
  have hfin : volume (refBall O ℓ w₀ 1) ≠ ⊤ := (hV.trans_lt ENNReal.ofReal_lt_top).ne
  set v := volume.real (refBall O ℓ w₀ 1) with hv
  have hv0 : 0 ≤ v := measureReal_nonneg
  have hv1 : volume (refBall O ℓ w₀ 1) = ENNReal.ofReal v := by
    rw [hv, measureReal_def, ENNReal.ofReal_toReal hfin]
  have hv2 : v ≤ refVol d ℓ w₀ := by
    rw [hv1] at hV
    exact (ENNReal.ofReal_le_ofReal_iff (refVol_nonneg _ _ _)).1 hV
  have key : ∀ t' > t, volume E ≤ ENNReal.ofReal (((d : ℝ) + 1) * refVol d ℓ w₀ * t') := by
    intro t' ht'
    have ht0 : 0 < t' := ht.trans_lt ht'
    have hsub : E ⊆ refBall O ℓ w₀ 1 := fun Y hY => ⟨hY.1, by linarith [hY.2.2]⟩
    rcases le_or_gt 1 t' with h1 | h1
    · refine (measure_mono hsub).trans (hV.trans (ENNReal.ofReal_le_ofReal ?_))
      have h2 := refVol_nonneg d ℓ w₀
      have h3 : (1 : ℝ) ≤ ((d : ℝ) + 1) * t' := by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        nlinarith
      calc refVol d ℓ w₀ = refVol d ℓ w₀ * 1 := (mul_one _).symm
        _ ≤ refVol d ℓ w₀ * (((d : ℝ) + 1) * t') := mul_le_mul_of_nonneg_left h3 h2
        _ = _ := by ring
    · have hr : 0 < √(1 - t') := Real.sqrt_pos.2 (by linarith)
      have hrs : √(1 - t') ^ 2 = 1 - t' := Real.sq_sqrt (by linarith)
      have h2 := volume_refBall_sq O ℓ w₀ hr
      rw [hrs, hv1, ← ENNReal.ofReal_mul (pow_nonneg (by linarith) _)] at h2
      have hsub' : E ⊆ refBall O ℓ w₀ 1 \ refBall O ℓ w₀ (1 - t') := fun Y hY =>
        ⟨hsub hY, fun h => by linarith [h.2, hY.2.1]⟩
      have hmono : refBall O ℓ w₀ (1 - t') ⊆ refBall O ℓ w₀ 1 := fun Y hY =>
        ⟨hY.1, by linarith [hY.2]⟩
      refine (measure_mono hsub').trans ?_
      rw [measure_sdiff hmono (measurableSet_refBall O ℓ w₀ _).nullMeasurableSet
        (by rw [h2]; exact ENNReal.ofReal_ne_top), hv1, h2,
        ← ENNReal.ofReal_sub _ (mul_nonneg (pow_nonneg (by linarith) _) hv0)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 := one_add_mul_le_pow (a := -t') (by linarith) (d + 1)
      push_cast at h3
      have h4 : (1 - t') ^ (d + 1) = (1 + -t') ^ (d + 1) := by ring
      rw [h4]
      have h5 : v - (1 + -t') ^ (d + 1) * v ≤ ((d : ℝ) + 1) * t' * v := by nlinarith
      have h6 : ((d : ℝ) + 1) * t' * v ≤ ((d : ℝ) + 1) * t' * refVol d ℓ w₀ :=
        mul_le_mul_of_nonneg_left hv2 (by positivity)
      linarith
  have hlim : Tendsto (fun t' => ENNReal.ofReal (((d : ℝ) + 1) * refVol d ℓ w₀ * t')) (𝓝[>] t)
      (𝓝 (ENNReal.ofReal (((d : ℝ) + 1) * refVol d ℓ w₀ * t))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    exact (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto t
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

end FiberAlg

end ReverseSquareKnapp
