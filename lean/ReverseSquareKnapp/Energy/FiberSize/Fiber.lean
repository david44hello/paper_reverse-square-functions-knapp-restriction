-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Parts.Truncate
public import ReverseSquareKnapp.Energy.RegionComparison

/-! # One fiber of a region: compactness, measurability, Stokes for fields zero near the wall -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

variable {n : ℕ} {U : Set (Space 3)} {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ V : ℝ}
  {D : Set (Slot (n + 1))} {r : Slot (n + 1) → ℝ} {z : Space 3}

/-- One closed period of the closed fiber. -/
def closedFiberSize (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) (r : Slot (n + 1) → ℝ) (z : Space 3) :
    Set (Slot n) :=
  {Y | posPart Y ∈ closure (torusCell O ℓ) ∧ r (joinSlot z Y) ≤ 0}

/-- The slice of a set of the total space. -/
def domFiberSize (D : Set (Slot (n + 1))) (z : Space 3) : Set (Slot n) := {Y | joinSlot z Y ∈ D}

/-- Periodicity in the fiber variables. -/
def PeriodicFiberSize {β : Type*} (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) (E : Set (Slot n))
    (f : Slot n → β) : Prop :=
  ∀ Y ∈ E, ∀ k : Fin n → ℤ, Y + realVec (latticeVec O ℓ k) ∈ E ∧
    f (Y + realVec (latticeVec O ℓ k)) = f Y

lemma PeriodicOn.toFiberSize {β : Type*} {f : Slot (n + 1) → β}
    (hf : PeriodicOn O ℓ D f) (z : Space 3) :
    PeriodicFiberSize O ℓ (domFiberSize D z) fun Y => f (joinSlot z Y) := by
  intro Y hY k
  have h := hf (joinSlot z Y) hY k
  rw [← joinSlot_add_realVec] at h
  exact h

lemma PeriodicFiberSize.pd {E : Set (Slot n)} (hE : IsOpen E) {f : Slot n → ℝ}
    (hf : PeriodicFiberSize O ℓ E f) (i : Fin n × Fin 3) :
    PeriodicFiberSize O ℓ E (pdParts i f) := by
  refine fun x hx k => ⟨(hf x hx k).1, ?_⟩
  have h1 : (fun y => f (y + realVec (latticeVec O ℓ k))) =ᶠ[𝓝 x] f := by
    filter_upwards [hE.mem_nhds hx] with y hy using (hf y hy k).2
  rw [pdParts, pdParts, ← h1.fderiv_eq, fderiv_comp_add_right]

lemma continuous_joinSlot_fiberSize (z : Space 3) : Continuous fun Y : Slot n => joinSlot z Y :=
  (contDiff_joinSlot_right z).continuous

lemma contDiffOn_fiberSize {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Slot (n + 1) → F} (hf : ContDiffOn ℝ ∞ f D) (z : Space 3) :
    ContDiffOn ℝ ∞ (fun Y => f (joinSlot z Y)) (domFiberSize D z) :=
  hf.comp (contDiff_joinSlot_right z).contDiffOn fun _ hY => hY

lemma mem_body_fiberSize (hz : z ∈ U) {Y : Slot n} (hY : r (joinSlot z Y) ≤ 0) :
    joinSlot z Y ∈ regionBody U r := ⟨by rwa [timePart_joinSlot], hY⟩

lemma fiberSet_subset_fiberSize : fiberSet O ℓ r z ⊆ closedFiberSize O ℓ r z :=
  fun _ hY => ⟨subset_closure hY.1, hY.2.le⟩

namespace IsRegion

lemma isOpen_domFiberSize (hR : IsRegion U O ℓ D r V) (z : Space 3) : IsOpen (domFiberSize D z) :=
  hR.isOpen.preimage (continuous_joinSlot_fiberSize z)

lemma mem_domFiberSize (hR : IsRegion U O ℓ D r V) (hz : z ∈ U) {Y : Slot n}
    (hY : r (joinSlot z Y) ≤ 0) : Y ∈ domFiberSize D z := hR.subset (mem_body_fiberSize hz hY)

lemma subset_domFiberSize (hR : IsRegion U O ℓ D r V) (hz : z ∈ U) :
    closedFiberSize O ℓ r z ⊆ domFiberSize D z :=
  fun _ hY => hR.mem_domFiberSize hz hY.2

lemma isCompact_fiberSize (hR : IsRegion U O ℓ D r V) (hz : z ∈ U) :
    IsCompact (closedFiberSize O ℓ r z) := by
  have h1 := (hR.compact {z} (singleton_subset_iff.2 hz) isCompact_singleton).image
    continuous_fiberPart
  convert h1 using 1
  ext Y
  constructor
  · exact fun hY => ⟨joinSlot z Y, ⟨by simp, by simpa using hY.1, hY.2⟩, by simp⟩
  · rintro ⟨y, ⟨h2, h3, h4⟩, rfl⟩
    have h5 : joinSlot z (fiberPart y) = y := by
      rw [← mem_singleton_iff.1 h2, joinSlot_parts]
    exact ⟨h3, by rw [h5]; exact h4⟩

lemma isOpen_neg_fiberSize (hR : IsRegion U O ℓ D r V) (hz : z ∈ U) :
    IsOpen {Y : Slot n | r (joinSlot z Y) < 0} := by
  have h1 := (contDiffOn_fiberSize hR.smooth z).continuousOn.isOpen_inter_preimage
    (hR.isOpen_domFiberSize z) isOpen_Iio (t := Iio 0)
  have h2 : domFiberSize D z ∩ (fun Y => r (joinSlot z Y)) ⁻¹' Iio 0 =
      {Y : Slot n | r (joinSlot z Y) < 0} :=
    inter_eq_right.2 fun Y hY => hR.mem_domFiberSize hz (show r (joinSlot z Y) < 0 from hY).le
  rwa [h2] at h1

lemma measurableSet_fiberSize (hR : IsRegion U O ℓ D r V) (hz : z ∈ U) :
    MeasurableSet (fiberSet O ℓ r z) :=
  (measurableSet_posPart_cell_stokes O ℓ).inter (hR.isOpen_neg_fiberSize hz).measurableSet

lemma integrableOn_fiberSize (hR : IsRegion U O ℓ D r V) (hz : z ∈ U) {f : Slot n → ℝ}
    (hf : ContDiffOn ℝ ∞ f (domFiberSize D z)) : IntegrableOn f (fiberSet O ℓ r z) :=
  ((hf.continuousOn.mono (hR.subset_domFiberSize hz)).integrableOn_compact
    (hR.isCompact_fiberSize hz)).mono_set fiberSet_subset_fiberSize

lemma add_iff_fiberSize (hR : IsRegion U O ℓ D r V) (hz : z ∈ U) (Y : Slot n) (k : Fin n → ℤ) :
    r (joinSlot z (Y + realVec (latticeVec O ℓ k))) ≤ 0 ↔ r (joinSlot z Y) ≤ 0 := by
  have h := hR.mem_body_add (x := joinSlot z Y) k
  rw [← joinSlot_add_realVec] at h
  exact ⟨fun hY => (h.1 (mem_body_fiberSize hz hY)).2, fun hY => (h.2 (mem_body_fiberSize hz hY)).2⟩

/-- Stokes on one fiber, for a periodic field that vanishes near the wall. -/
theorem integral_slotDeriv_fiberSize (hR : IsRegion U O ℓ D r V) (hz : z ∈ U) {G : Slot n → ℝ}
    (hG : ContDiffOn ℝ ∞ G (domFiberSize D z)) (hper : PeriodicFiberSize O ℓ (domFiberSize D z) G)
    (h0 : ∀ Y, r (joinSlot z Y) = 0 → G =ᶠ[𝓝 Y] fun _ => 0) (μ : Fin n) (α : Fin 3) :
    IntegrableOn (slotDeriv μ α G) (fiberSet O ℓ r z) ∧
      ∫ Y in fiberSet O ℓ r z, slotDeriv μ α G Y = 0 := by
  have hint : IntegrableOn (slotDeriv μ α G) (fiberSet O ℓ r z) :=
    hR.integrableOn_fiberSize hz (ContDiffOn.pd_parts (hR.isOpen_domFiberSize z) hG (μ, α))
  refine ⟨hint, ?_⟩
  set K : Set (Slot n) := {Y | r (joinSlot z Y) ≤ 0} with hK
  set g : Slot n → ℝ := K.indicator G with hg
  have hneg : ∀ Y, r (joinSlot z Y) < 0 → g =ᶠ[𝓝 Y] G := fun Y hY => by
    filter_upwards [(hR.isOpen_neg_fiberSize hz).mem_nhds hY] with y hy
    exact indicator_of_mem (show y ∈ K from le_of_lt hy) G
  have hzero : ∀ Y, r (joinSlot z Y) = 0 → g =ᶠ[𝓝 Y] fun _ => 0 := fun Y hY => by
    filter_upwards [h0 Y hY] with y hy
    by_cases hyK : y ∈ K
    · rw [hg, indicator_of_mem hyK, hy]
    · rw [hg, indicator_of_notMem hyK]
  have hpos : ∀ Y, 0 < r (joinSlot z Y) → g =ᶠ[𝓝 Y] fun _ => 0 := fun Y hY => by
    have h1 := hR.eventually_notMem_body (x := joinSlot z Y) (by rwa [timePart_joinSlot])
      fun h => absurd h.2 (not_le.2 hY)
    filter_upwards [(continuous_joinSlot_fiberSize z).continuousAt.eventually h1] with y hy
    exact indicator_of_notMem (fun h : y ∈ K => hy (mem_body_fiberSize hz h)) G
  have hgsm : ContDiff ℝ 1 g := by
    refine contDiff_iff_contDiffAt.2 fun Y => ?_
    rcases lt_trichotomy (r (joinSlot z Y)) 0 with h | h | h
    · exact ((hG.contDiffAt ((hR.isOpen_domFiberSize z).mem_nhds
        (hR.mem_domFiberSize hz h.le))).of_le (by simp)).congr_of_eventuallyEq (hneg Y h)
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero Y h)
    · exact contDiffAt_const.congr_of_eventuallyEq (hpos Y h)
  have hgper : ∀ Y k, g (Y + realVec (latticeVec O ℓ k)) = g Y := by
    intro Y k
    have hiff : Y + realVec (latticeVec O ℓ k) ∈ K ↔ Y ∈ K := hR.add_iff_fiberSize hz Y k
    by_cases hY : Y ∈ K
    · rw [hg, indicator_of_mem hY, indicator_of_mem (hiff.2 hY)]
      exact (hper Y (hR.mem_domFiberSize hz hY) k).2
    · rw [hg, indicator_of_notMem hY,
        indicator_of_notMem fun h => hY (hiff.1 h)]
  obtain ⟨R, hRK⟩ := (hR.isCompact_fiberSize hz).isBounded.exists_norm_le
  have hgsupp : ∃ R : ℝ, ∀ Y, g Y ≠ 0 → ∀ i, ‖auxPart Y i‖ ≤ R := by
    refine ⟨R + R, fun Y hY i => ?_⟩
    have hYK : Y ∈ K := by
      by_contra h
      exact hY (indicator_of_notMem h G)
    obtain ⟨k, hk⟩ := exists_latticeVec_posPart_mem O hR.period_pos Y
    have hn := hRK _ ⟨subset_closure hk, (hR.add_iff_fiberSize hz Y k).2 hYK⟩
    have haux : auxPart (Y + realVec (latticeVec O ℓ k)) i = auxPart Y i := by
      apply Complex.ext <;> simp [auxPart, realVec]
    rw [← haux]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
    · exact (PiLp.norm_apply_le (Y + realVec (latticeVec O ℓ k)) (i, 1)).trans hn
    · exact (PiLp.norm_apply_le (Y + realVec (latticeVec O ℓ k)) (i, 2)).trans hn
  have h2 := integral_slotDeriv_fiber_eq_zero hR.period_pos hgsm hgper hgsupp μ α
  have heq : ∀ Y ∈ fiberSet O ℓ r z, slotDeriv μ α g Y = slotDeriv μ α G Y := fun Y hY => by
    rw [slotDeriv, slotDeriv, (hneg Y hY.2).fderiv_eq]
  have hout : ∀ Y ∈ {Y : Slot n | posPart Y ∈ torusCell O ℓ} \ fiberSet O ℓ r z,
      slotDeriv μ α g Y = 0 := by
    rintro Y ⟨hY1, hY2⟩
    have hge : 0 ≤ r (joinSlot z Y) := not_lt.1 fun h => hY2 ⟨hY1, h⟩
    have h3 : g =ᶠ[𝓝 Y] fun _ => 0 := by
      rcases hge.eq_or_lt with h | h
      · exact hzero Y h.symm
      · exact hpos Y h
    rw [slotDeriv, h3.fderiv_eq]
    simp
  rw [← setIntegral_congr_fun (hR.measurableSet_fiberSize hz) heq, ← h2]
  exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_posPart_cell_stokes O ℓ) (fun Y hY => hY.1) hout).symm

end IsRegion

end ReverseSquareKnapp
