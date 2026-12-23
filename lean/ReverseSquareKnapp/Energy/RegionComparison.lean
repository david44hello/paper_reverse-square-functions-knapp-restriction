-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Region
public import ReverseSquareKnapp.Energy.Comparison
public import ReverseSquareKnapp.Energy.Torus

/-! # The comparison principle on the fibers of a region -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {n : ℕ}

theorem contDiff_joinSlot_right (z : Space 3) : ContDiff ℝ ∞ fun Y : Slot n => joinSlot z Y := by
  rw [contDiff_euclidean]
  rintro ⟨μ, α⟩
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact contDiff_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (i, α)).contDiff

theorem continuous_fiberPart : Continuous (fiberPart : Slot (n + 1) → Slot n) := by
  unfold fiberPart
  fun_prop

theorem joinSlot_add_realVec (z : Space 3) (Y : Slot n) (v : Space n) :
    joinSlot z (Y + realVec v) = joinSlot z Y + spaceVec v := by
  ext ⟨μ, α⟩
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp [joinSlot, spaceVec]
  · simp [joinSlot, spaceVec]

theorem posPart_add_realVec (Y : Slot n) (v : Space n) : posPart (Y + realVec v) = v + posPart Y := by
  ext i
  simp [posPart, realVec, add_comm]

/-- Every point of a fiber has a translate by a period over the closed cell. -/
theorem exists_latticeVec_posPart_mem (O : Space n ≃ₗᵢ[ℝ] Space n) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (Y : Slot n) : ∃ k, posPart (Y + realVec (latticeVec O ℓ k)) ∈ torusCell O ℓ := by
  obtain ⟨⟨_, k, rfl⟩, hk, -⟩ := existsUnique_add_mem_torusCell O hℓ (posPart Y)
  exact ⟨k, by rw [posPart_add_realVec]; exact hk⟩

theorem hessQ_joinSlot_add {B u : Slot (n + 1) → ℝ} {z : Space 3} {Y : Slot n}
    (hB : ContDiffAt ℝ 2 B (joinSlot z Y)) (hu : ContDiffAt ℝ 2 u (joinSlot z Y)) :
    hessQ (fun y => B (joinSlot z y) + u (joinSlot z y)) Y =
      fiberHess (fun x => B x + u x) (joinSlot z Y) :=
  hessQ_joinSlot (u := fun x => B x + u x) (hB.add hu)

/-- Comparison on one fiber: if `det H_Y(B + u₂) ≤ det H_Y(B + u₁)` in the fiber, `H_Y(B + u₁) > 0`, and
`u₁ ≤ u₂` on the wall, then `u₁ ≤ u₂`. -/
theorem region_comparison (hn : 0 < n) {U : Set (Space 3)} {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ}
    {D : Set (Slot (n + 1))} {r B u₁ u₂ : Slot (n + 1) → ℝ} {V : ℝ} (hreg : IsRegion U O ℓ D r V)
    (hB : ContDiffOn ℝ ∞ B D) (hu₁ : ContDiffOn ℝ ∞ u₁ D) (hu₂ : ContDiffOn ℝ ∞ u₂ D)
    (hp₁ : PeriodicOn O ℓ D u₁) (hp₂ : PeriodicOn O ℓ D u₂)
    (hr : ∀ x ∈ regionBody U r, QPosDef (fiberHess r x))
    (hpos : ∀ x ∈ regionBody U r, QPosDef (fiberHess (fun y => B y + u₁ y) x))
    (hdet : ∀ x ∈ regionBody U r, mooreDet n (fiberHess (fun y => B y + u₂ y) x) ≤
      mooreDet n (fiberHess (fun y => B y + u₁ y) x))
    (hbd : ∀ x ∈ regionBody U r, r x = 0 → u₁ x ≤ u₂ x) :
    ∀ x ∈ regionBody U r, u₁ x ≤ u₂ x := by
  intro x hx
  set z := timePart x with hz
  have hzU : z ∈ U := hx.1
  have hbody : ∀ Y, r (joinSlot z Y) ≤ 0 → joinSlot z Y ∈ regionBody U r := fun Y hY =>
    ⟨by rw [timePart_joinSlot]; exact hzU, hY⟩
  set K : Set (Slot n) := {Y | r (joinSlot z Y) ≤ 0} with hK
  set G : Set (Slot n) := {Y | r (joinSlot z Y) < 0} with hG
  set DD : Set (Slot n) := (fun Y => joinSlot z Y) ⁻¹' D with hDD
  have hj := contDiff_joinSlot_right (n := n) z
  have hDDo : IsOpen DD := hreg.isOpen.preimage hj.continuous
  have hKD : K ⊆ DD := fun Y hY => hreg.subset (hbody Y hY)
  have hGK : G ⊆ K := fun Y hY => (show r (joinSlot z Y) < 0 from hY).le
  have hslice : ∀ {f : Slot (n + 1) → ℝ}, ContDiffOn ℝ ∞ f D →
      ContDiffOn ℝ ∞ (fun Y => f (joinSlot z Y)) DD := fun hf =>
    hf.comp hj.contDiffOn fun _ hY => hY
  have hGo : IsOpen G := by
    have h1 := (hslice hreg.smooth).continuousOn.isOpen_inter_preimage hDDo isOpen_Iio (t := Iio 0)
    have h2 : DD ∩ (fun Y => r (joinSlot z Y)) ⁻¹' Iio 0 = G :=
      inter_eq_right.2 fun Y hY => hKD (hGK hY)
    rwa [h2] at h1
  have h2le : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hat : ∀ {f : Slot (n + 1) → ℝ}, ContDiffOn ℝ ∞ f D → ∀ Y ∈ K,
      ContDiffAt ℝ 2 f (joinSlot z Y) := fun hf Y hY =>
    (hf.contDiffAt (hreg.isOpen.mem_nhds (hKD hY))).of_le h2le
  set K₀ : Set (Slot n) := {Y | posPart Y ∈ closure (torusCell O ℓ) ∧ r (joinSlot z Y) ≤ 0} with hK₀
  have hK₀c : IsCompact K₀ := by
    have h1 := (hreg.compact {z} (singleton_subset_iff.2 hzU) isCompact_singleton).image
      continuous_fiberPart
    convert h1 using 1
    ext Y
    constructor
    · exact fun hY => ⟨joinSlot z Y, ⟨by simp, by simpa using hY.1, hY.2⟩, by simp⟩
    · rintro ⟨y, ⟨h2, h3, h4⟩, rfl⟩
      have h5 : joinSlot z (fiberPart y) = y := by
        rw [← mem_singleton_iff.1 h2, joinSlot_parts]
      exact ⟨h3, by rw [h5]; exact h4⟩
  have hper : ∀ Y ∈ K, ∃ Y' ∈ K₀, u₁ (joinSlot z Y') = u₁ (joinSlot z Y) ∧
      u₂ (joinSlot z Y') = u₂ (joinSlot z Y) ∧ r (joinSlot z Y') = r (joinSlot z Y) := by
    intro Y hY
    obtain ⟨k, hk⟩ := exists_latticeVec_posPart_mem O hreg.period_pos Y
    have h1 := joinSlot_add_realVec z Y (latticeVec O ℓ k)
    have h2 := (hreg.periodic _ (hKD hY) k).2
    refine ⟨Y + realVec (latticeVec O ℓ k), ⟨subset_closure hk, ?_⟩, ?_, ?_, ?_⟩
    · rw [h1, h2]
      exact hY
    · rw [h1, (hp₁ _ (hKD hY) k).2]
    · rw [h1, (hp₂ _ (hKD hY) k).2]
    · rw [h1, h2]
  have key := moore_comparison hn (K := K) (G := G) (K₀ := K₀) (B := fun Y => B (joinSlot z Y))
    (u₁ := fun Y => u₁ (joinSlot z Y)) (u₂ := fun Y => u₂ (joinSlot z Y))
    (q := fun Y => r (joinSlot z Y)) hGo hGK hK₀c (fun Y hY => hY.2) hper
    (((hslice hB).mono (hGK.trans hKD)).of_le h2le) (((hslice hu₁).mono (hGK.trans hKD)).of_le h2le)
    (((hslice hu₂).mono (hGK.trans hKD)).of_le h2le)
    (((hslice hreg.smooth).mono (hGK.trans hKD)).of_le h2le)
    ((hslice hu₁).continuousOn.mono hKD) ((hslice hu₂).continuousOn.mono hKD)
    ((hslice hreg.smooth).continuousOn.mono hKD)
    (fun Y hY => by
      rw [hessQ_joinSlot (hat hreg.smooth Y (hGK hY))]
      exact hr _ (hbody Y (hGK hY)))
    (fun Y hY => by
      rw [hessQ_joinSlot_add (hat hB Y (hGK hY)) (hat hu₁ Y (hGK hY))]
      exact hpos _ (hbody Y (hGK hY)))
    (fun Y hY _ => by
      rw [hessQ_joinSlot_add (hat hB Y (hGK hY)) (hat hu₁ Y (hGK hY)),
        hessQ_joinSlot_add (hat hB Y (hGK hY)) (hat hu₂ Y (hGK hY))]
      exact hdet _ (hbody Y (hGK hY)))
    (fun Y hY hn => hbd _ (hbody Y hY) (le_antisymm hY (not_lt.1 hn)))
  have h3 := key (fiberPart x) (by rw [hK, mem_ofPred_eq, hz, joinSlot_parts]; exact hx.2)
  simpa only [hz, joinSlot_parts] using h3

/-- The closed fiber over the closed cell is compact. -/
theorem IsRegion.isCompact_closedFiber {U : Set (Space 3)} {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ}
    {D : Set (Slot (n + 1))} {r : Slot (n + 1) → ℝ} {V : ℝ} (hreg : IsRegion U O ℓ D r V)
    {z : Space 3} (hz : z ∈ U) :
    IsCompact {Y : Slot n | posPart Y ∈ closure (torusCell O ℓ) ∧ r (joinSlot z Y) ≤ 0} := by
  have h1 := (hreg.compact {z} (singleton_subset_iff.2 hz) isCompact_singleton).image
    continuous_fiberPart
  convert h1 using 1
  ext Y
  constructor
  · exact fun hY => ⟨joinSlot z Y, ⟨by simp, by simpa using hY.1, hY.2⟩, by simp⟩
  · rintro ⟨y, ⟨h2, h3, h4⟩, rfl⟩
    have h5 : joinSlot z (fiberPart y) = y := by
      rw [← mem_singleton_iff.1 h2, joinSlot_parts]
    exact ⟨h3, by rw [h5]; exact h4⟩

/-- Functions that are continuous near the closed total domain are integrable on the fibers. -/
theorem IsRegion.integrableOn_fiberSet {U : Set (Space 3)} {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ}
    {D : Set (Slot (n + 1))} {r : Slot (n + 1) → ℝ} {V : ℝ} (hreg : IsRegion U O ℓ D r V)
    {z : Space 3} (hz : z ∈ U) {g : Slot (n + 1) → ℝ} (hg : ContinuousOn g D) :
    IntegrableOn (fun Y => g (joinSlot z Y)) (fiberSet O ℓ r z) := by
  refine (ContinuousOn.integrableOn_compact (hreg.isCompact_closedFiber hz) ?_).mono_set
    fun Y hY => ⟨subset_closure hY.1, le_of_lt hY.2⟩
  exact hg.comp (contDiff_joinSlot_right z).continuous.continuousOn fun Y hY =>
    hreg.subset ⟨by rw [timePart_joinSlot]; exact hz, hY.2⟩

theorem continuous_posPart : Continuous (posPart : Slot n → Space n) := by
  unfold posPart
  fun_prop

theorem IsRegion.measurableSet_fiberSet {U : Set (Space 3)} {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ}
    {D : Set (Slot (n + 1))} {r : Slot (n + 1) → ℝ} {V : ℝ} (hreg : IsRegion U O ℓ D r V)
    {z : Space 3} (hz : z ∈ U) : MeasurableSet (fiberSet O ℓ r z) := by
  have h2 : fiberSet O ℓ r z = posPart ⁻¹' torusCell O ℓ ∩
      ((fun Y => joinSlot z Y) ⁻¹' D ∩ (fun Y => r (joinSlot z Y)) ⁻¹' Iio 0) := by
    ext Y
    exact ⟨fun hY => ⟨hY.1, hreg.subset ⟨by rw [timePart_joinSlot]; exact hz, hY.2.le⟩, hY.2⟩,
      fun hY => ⟨hY.1, hY.2.2⟩⟩
  rw [h2]
  refine (continuous_posPart.measurable (measurableSet_torusCell _ _)).inter ?_
  have hj := (contDiff_joinSlot_right (n := n) z).continuous
  exact ((hreg.smooth.continuousOn.comp hj.continuousOn fun _ hY => hY).isOpen_inter_preimage
    (hreg.isOpen.preimage hj) isOpen_Iio).measurableSet

end ReverseSquareKnapp
