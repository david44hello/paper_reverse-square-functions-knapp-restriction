-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Parts.Domain
public import ReverseSquareKnapp.Energy.Parts.Pointwise

/-! # Integration by parts for the truncated function, and the size of the wall terms -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix
open scoped ContDiff Quaternion

variable {n : ℕ} {U : Set (Space 3)} {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ V P κ : ℝ}
  {D : Set (Slot (n + 1))} {r u : Slot (n + 1) → ℝ} {A : Slot (n + 1) → QMat (n + 1)}
  {η : Space 3 → ℝ}

lemma pdParts_periodicOn (hD : IsOpen D) {f : Slot (n + 1) → ℝ} (hf : PeriodicOn O ℓ D f)
    (i : Fin (n + 1) × Fin 3) : PeriodicOn O ℓ D (pdParts i f) := by
  refine fun x hx k => ⟨(hf x hx k).1, ?_⟩
  have h1 : (fun y => f (y + spaceVec (latticeVec O ℓ k))) =ᶠ[𝓝 x] f := by
    filter_upwards [hD.mem_nhds hx] with y hy using (hf y hy k).2
  rw [pdParts, pdParts, ← h1.fderiv_eq, fderiv_comp_add_right]

/-- The weighted tensor. -/
noncomputable def weightedTensor (η : Space 3 → ℝ) (A : Slot (n + 1) → QMat (n + 1))
    (i j : Fin (n + 1) × Fin 3) (x : Slot (n + 1)) : ℝ :=
  η (timePart x) * realTensor_parts A i j x

lemma contDiff_comp_timePart_parts (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ fun x : Slot (n + 1) => η (timePart x) :=
  hη.comp (timePartL_stokes n).contDiff

lemma contDiffOn_weightedTensor (hη : ContDiff ℝ ∞ η)
    (hA : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => A x μ ν) D) (i j : Fin (n + 1) × Fin 3) :
    ContDiffOn ℝ ∞ (weightedTensor η A i j) D :=
  (contDiff_comp_timePart_parts hη).contDiffOn.mul (contDiffOn_realTensor_parts hA i j)

lemma contDiffOn_partsRHS (hD : IsOpen D) (hη : ContDiff ℝ ∞ η)
    (hA : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => A x μ ν) D) (hherm : ∀ x ∈ D, (A x).IsHermitian) :
    ContDiffOn ℝ ∞ (partsRHS A η) D := by
  refine ContDiffOn.congr (f := fun x => ∑ j, ∑ i, pdParts j (pdParts i (weightedTensor η A i j)) x) ?_
    fun x hx => (partsRHS_eq hD hA hherm hη hx).symm
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun i _ =>
    ContDiffOn.pd_parts hD (ContDiffOn.pd_parts hD (contDiffOn_weightedTensor hη hA i j) i) j

lemma eventuallyEq_zero_of_notMem_tsupport {z : Space 3} (hz : z ∉ tsupport η) :
    η =ᶠ[𝓝 z] fun _ => 0 :=
  notMem_tsupport_iff_eventuallyEq.1 hz

lemma partsRHS_eq_zero {x : Slot (n + 1)} (hx : timePart x ∉ tsupport η) :
    partsRHS A η x = 0 := by
  have h := eventuallyEq_zero_of_notMem_tsupport hx
  have h1 : fderiv ℝ η (timePart x) = 0 := by rw [h.fderiv_eq]; simp
  have h2 : iteratedFDeriv ℝ 2 η (timePart x) = 0 := by
    rw [(h.iteratedFDeriv ℝ 2).self_of_nhds]
    simp
  simp [partsRHS, laplacianThree, h.self_of_nhds, h1, h2]

/-- The exact identity for a smooth periodic function that vanishes near the wall. -/
theorem integral_truncated_eq_zero (hR : IsRegion U O ℓ D r V)
    (hA : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => A x μ ν) D) (hherm : ∀ x ∈ D, (A x).IsHermitian)
    (hAper : PeriodicOn O ℓ D A) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηU : tsupport η ⊆ U) {w : Slot (n + 1) → ℝ} (hw : ContDiffOn ℝ ∞ w D)
    (hwper : PeriodicOn O ℓ D w) {ε : ℝ} (hε : 0 < ε) (hw0 : ∀ x ∈ D, -ε < r x → w x = 0) :
    ∫ x in regionCell (tsupport η) O ℓ r,
      (η (timePart x) * qPair (A x) (hessQ w x) - w x * partsRHS A η x) = 0 := by
  have hD := hR.isOpen
  have hb := contDiffOn_weightedTensor hη hA
  have hbper : ∀ i j, PeriodicOn O ℓ D (weightedTensor η A i j) := fun i j x hx k =>
    ⟨(hAper x hx k).1, by
      rw [weightedTensor, weightedTensor, timePart_add_spaceVec_parts, realTensor_parts, realTensor_parts,
        (hAper x hx k).2]⟩
  have key : ∀ j : Fin (n + 1) × Fin 3,
      IntegrableOn (pdParts j (partsField (weightedTensor η A) w j)) (regionCell (tsupport η) O ℓ r) ∧
        ∫ x in regionCell (tsupport η) O ℓ r, pdParts j (partsField (weightedTensor η A) w j) x = 0 :=
    fun j => hR.integral_slotDeriv_field hηc hηU hε
    (contDiffOn_partsField hD hb hw j)
    (fun x hx k => ⟨(hAper x hx k).1, by
      simp only [partsField]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hbper i j x hx k).2, (hwper x hx k).2, (pdParts_periodicOn hD hwper i x hx k).2,
        (pdParts_periodicOn hD (hbper i j) i x hx k).2]⟩)
    (fun x hx _ hrx => by
      have hc : ContinuousAt r x := (hR.smooth.contDiffAt (hD.mem_nhds hx)).continuousAt
      have h0 : w =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hD.mem_nhds hx, hc.eventually_const_lt hrx] with y hy hry
        exact hw0 y hy hry
      have h1 : ∀ i, pdParts i w x = 0 := fun i => by rw [pdParts, h0.fderiv_eq]; simp
      simp [partsField, h1, h0.self_of_nhds])
    (fun x hx => by
      have h0 : ∀ i, weightedTensor η A i j =ᶠ[𝓝 x] fun _ => 0 := by
        intro i
        filter_upwards [continuous_timePart_stokes.continuousAt.eventually
          (eventuallyEq_zero_of_notMem_tsupport hx)] with y hy
        rw [weightedTensor, hy, zero_mul]
      have h1 : ∀ i, pdParts i (weightedTensor η A i j) x = 0 := fun i => by
        rw [pdParts, (h0 i).fderiv_eq]; simp
      simp [partsField, h1, fun i => (h0 i).self_of_nhds]) j.1 j.2
  have hsum : ∫ x in regionCell (tsupport η) O ℓ r,
      ∑ j, pdParts j (partsField (weightedTensor η A) w j) x = 0 := by
    rw [integral_finsetSum _ fun j _ => (key j).1]
    exact Finset.sum_eq_zero fun j _ => (key j).2
  rw [← hsum]
  refine setIntegral_congr_fun (hR.measurableSet_regionCell hηc hηU) fun x hx => ?_
  have hxD : x ∈ D := hR.subset (regionK_subset_body hηU (regionCell_subset hx))
  change η (timePart x) * qPair (A x) (hessQ w x) - w x * partsRHS A η x =
    ∑ j, pdParts j (partsField (weightedTensor η A) w j) x
  rw [sum_pd_partsField hD hb hw (fun i j y hy => by
    rw [weightedTensor, weightedTensor, realTensor_symm_parts (hherm y hy)]) hxD,
    qPair_hessQ_eq_parts, ← partsRHS_eq hD hA hherm hη hxD, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weightedTensor]
  ring

/-- The bounds of the three wall terms on the layer. -/
lemma exists_wall_bounds (hR : IsRegion U O ℓ D r V) (hu : IsWallFunction U O ℓ D r P u)
    (hP : 0 ≤ P) (hA : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => A x μ ν) D)
    (hκ : ∀ x ∈ regionBody U r, r x = 0 → |qForm (A x) (gradQ r x)| ≤ κ)
    {Z : Set (Space 3)} (hZ : IsCompact Z) (hZU : Z ⊆ U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ > 0, ∃ t > 0, ∀ x ∈ regionK Z O ℓ r,
      |qPair (A x) (hessQ r x)| ≤ M ∧ (-t ≤ r x → |qForm (A x) (gradQ r x)| ≤ κ + δ ∧
        |crossPair_parts (A x) (gradQ r x) (gradQ u x)| ≤ 2 * P * κ + δ) := by
  have hD := hR.isOpen
  have hK := hR.isCompact_regionK hZ hZU
  have hrK := hR.continuousOn_regionK hZU hR.smooth
  have hgr := contDiffOn_gradQ hD hR.smooth
  have hgu := contDiffOn_gradQ hD hu.smooth
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hR.continuousOn_regionK hZU (contDiffOn_qPair_parts hA (contDiffOn_hessQ hD hR.smooth)))
  refine ⟨|M|, abs_nonneg _, fun δ hδ => ?_⟩
  have hwall : ∀ x ∈ regionK Z O ℓ r, r x = 0 →
      |crossPair_parts (A x) (gradQ r x) (gradQ u x)| ≤ 2 * P * κ := by
    intro x hx hx0
    have hxb := regionK_subset_body hZU hx
    have hxD := hR.subset hxb
    obtain ⟨c, hc0, hcP, hc⟩ := wall_gradient (P := P)
      ((hR.smooth.contDiffAt (hD.mem_nhds hxD)).of_le (by simp))
      ((hu.smooth.contDiffAt (hD.mem_nhds hxD)).of_le (by simp)) hx0
      (fun h => hR.fiberGrad_ne x hxb.1 hx0 (funext fun i => congrFun h i.succ))
      (by
        filter_upwards [continuous_timePart_stokes.continuousAt.eventually
          (hR.isOpen_time.mem_nhds hxb.1)] with y hy hry
        exact ⟨hu.lower y ⟨hy, hry⟩, hu.nonpos y ⟨hy, hry⟩⟩)
    rw [hc, crossPair_smul_parts, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * c)]
    have h1 := hκ x hxb hx0
    have h2 := abs_nonneg (qForm (A x) (gradQ r x))
    calc 2 * c * |qForm (A x) (gradQ r x)| ≤ 2 * P * |qForm (A x) (gradQ r x)| :=
          mul_le_mul_of_nonneg_right (by linarith) h2
      _ ≤ 2 * P * κ := mul_le_mul_of_nonneg_left h1 (by positivity)
  obtain ⟨t₁, ht₁, h₁⟩ := exists_layer_bound_parts hK hrK
    (hR.continuousOn_regionK hZU (contDiffOn_qForm_parts hA hgr)) (fun x hx => hx.2.2)
    (fun x hx => hκ x (regionK_subset_body hZU hx)) hδ
  obtain ⟨t₂, ht₂, h₂⟩ := exists_layer_bound_parts hK hrK
    (hR.continuousOn_regionK hZU (contDiffOn_crossPair_parts hA hgr hgu)) (fun x hx => hx.2.2)
    hwall hδ
  refine ⟨min t₁ t₂, lt_min ht₁ ht₂, fun x hx => ⟨(hM x hx).trans (le_abs_self _), fun hxt => ?_⟩⟩
  exact ⟨h₁ x hx (by linarith [min_le_left t₁ t₂]), h₂ x hx (by linarith [min_le_right t₁ t₂])⟩

end ReverseSquareKnapp
