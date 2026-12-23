-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Stokes

/-! # Fields on a fibered region that vanish near the wall: Stokes, Fubini and the layer bound -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

variable {n : ℕ} {U Z : Set (Space 3)} {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ V : ℝ}
  {D : Set (Slot (n + 1))} {r : Slot (n + 1) → ℝ}

/-- One closed period of the closed domain over the times in `Z`. -/
def regionK (Z : Set (Space 3)) (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) (r : Slot (n + 1) → ℝ) :
    Set (Slot (n + 1)) :=
  {x | timePart x ∈ Z ∧ posPart (fiberPart x) ∈ closure (torusCell O ℓ) ∧ r x ≤ 0}

/-- One period of the open domain over the times in `Z`. -/
def regionCell (Z : Set (Space 3)) (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) (r : Slot (n + 1) → ℝ) :
    Set (Slot (n + 1)) :=
  {x | timePart x ∈ Z ∧ posPart (fiberPart x) ∈ torusCell O ℓ ∧ r x < 0}

lemma regionCell_subset : regionCell Z O ℓ r ⊆ regionK Z O ℓ r :=
  fun _ hx => ⟨hx.1, subset_closure hx.2.1, hx.2.2.le⟩

lemma regionK_subset_body (hZU : Z ⊆ U) : regionK Z O ℓ r ⊆ regionBody U r :=
  fun _ hx => ⟨hZU hx.1, hx.2.2⟩

/-! ### Translations -/

lemma timePart_add_spaceVec_parts (x : Slot (n + 1)) (v : Space n) :
    timePart (x + spaceVec v) = timePart x := by
  rw [← timePartL_apply_stokes, map_add, timePartL_apply_stokes, timePartL_apply_stokes, timePart_spaceVec_stokes, add_zero]

lemma auxPart_add_spaceVec_parts (x : Slot (n + 1)) (v : Space n) (i : Fin n) :
    auxPart (fiberPart (x + spaceVec v)) i = auxPart (fiberPart x) i := by
  apply Complex.ext <;> simp [auxPart, fiberPart, spaceVec, joinSlot, realVec]

lemma add_lattice_neg_parts (x : Slot (n + 1)) (k : Fin n → ℤ) :
    x + spaceVec (latticeVec O ℓ k) + spaceVec (latticeVec O ℓ (-k)) = x := by
  have h : ∀ j, (spaceVec (latticeVec O ℓ j) : Slot (n + 1)) = latticeHomTotal O ℓ j :=
    fun _ => rfl
  rw [h, h, map_neg, add_neg_cancel_right]

lemma exists_lattice_mem_cell_parts (hℓ : 0 < ℓ) (x : Slot (n + 1)) :
    ∃ k, posPart (fiberPart (x + spaceVec (latticeVec O ℓ k))) ∈ torusCell O ℓ := by
  obtain ⟨⟨_, k, rfl⟩, hk, -⟩ := existsUnique_lattice_linCell (cellCoord O) (latticeHom O ℓ) hℓ
    (cellCoord_latticeHom O ℓ) 0 (fiberPart x)
  refine ⟨k, ?_⟩
  have h1 : (latticeHom O ℓ k) + fiberPart x ∈ linCell (cellCoord O) ℓ 0 := hk
  rw [linCell_cellCoord] at h1
  have h2 : fiberPart (x + spaceVec (latticeVec O ℓ k)) = latticeHom O ℓ k + fiberPart x := by
    rw [← fiberPartL_apply_stokes, map_add, fiberPartL_apply_stokes, fiberPartL_apply_stokes, fiberPart_spaceVec_stokes,
      add_comm]
    rfl
  rw [h2]
  exact h1

lemma finite_lattice_norm_le (hℓ : 0 < ℓ) (R : ℝ) :
    {k : Fin n → ℤ | ‖(spaceVec (latticeVec O ℓ k) : Slot (n + 1))‖ ≤ R}.Finite := by
  set L := (cellCoord O).comp (fiberPartL_stokes n) with hL
  obtain ⟨N, hN⟩ := exists_nat_ge (‖L‖ * R / ℓ)
  refine (Set.finite_Icc (fun _ : Fin n => -(N : ℤ)) fun _ => (N : ℤ)).subset fun k hk => ?_
  have h1 : ∀ i, |(k i : ℝ)| ≤ N := by
    intro i
    have h2 : L (spaceVec (latticeVec O ℓ k)) i = ℓ * k i := by
      change cellCoord O (fiberPart (spaceVec (latticeVec O ℓ k))) i = _
      rw [fiberPart_spaceVec_stokes]
      exact cellCoord_latticeHom O ℓ k i
    have h3 : |ℓ * k i| ≤ ‖L‖ * R := by
      rw [← h2]
      exact ((norm_le_pi_norm _ i).trans (L.le_opNorm _)).trans
        (mul_le_mul_of_nonneg_left hk (norm_nonneg _))
    rw [abs_mul, abs_of_pos hℓ] at h3
    refine le_trans ?_ hN
    rw [le_div_iff₀ hℓ]
    linarith
  constructor <;> intro i
  · have := (abs_le.1 (h1 i)).1
    exact_mod_cast this
  · have := (abs_le.1 (h1 i)).2
    exact_mod_cast this

namespace IsRegion

lemma mem_body_add (hR : IsRegion U O ℓ D r V) {x : Slot (n + 1)} (k : Fin n → ℤ) :
    x + spaceVec (latticeVec O ℓ k) ∈ regionBody U r ↔ x ∈ regionBody U r := by
  have key : ∀ y : Slot (n + 1), ∀ j : Fin n → ℤ, y ∈ regionBody U r →
      y + spaceVec (latticeVec O ℓ j) ∈ regionBody U r := by
    intro y j hy
    refine ⟨by rw [timePart_add_spaceVec_parts]; exact hy.1, ?_⟩
    rw [(hR.periodic y (hR.subset hy) j).2]
    exact hy.2
  refine ⟨fun h => ?_, key x k⟩
  have := key _ (-k) h
  rwa [add_lattice_neg_parts] at this

/-- The closed domain is relatively closed over the open time set. -/
lemma eventually_notMem_body (hR : IsRegion U O ℓ D r V) {x : Slot (n + 1)} (hxU : timePart x ∈ U)
    (hx : x ∉ regionBody U r) : ∀ᶠ y in 𝓝 x, y ∉ regionBody U r := by
  obtain ⟨Z, hZ, hZx, hZU⟩ := exists_compact_subset hR.isOpen_time hxU
  have hK := hR.compact Z hZU hZ
  obtain ⟨R, hRK⟩ := hK.isBounded.exists_norm_le
  have hF := finite_lattice_norm_le (O := O) hR.period_pos (R + (‖x‖ + 1))
  have h1 : ∀ᶠ y in 𝓝 x, ∀ k ∈ {k : Fin n → ℤ |
      ‖(spaceVec (latticeVec O ℓ k) : Slot (n + 1))‖ ≤ R + (‖x‖ + 1)},
      y + spaceVec (latticeVec O ℓ k) ∉ regionK Z O ℓ r := by
    refine (Filter.eventually_all_finite hF).2 fun k _ => ?_
    have hcl : IsClosed {y : Slot (n + 1) | y + spaceVec (latticeVec O ℓ k) ∈ regionK Z O ℓ r} :=
      hK.isClosed.preimage (continuous_id.add continuous_const)
    refine hcl.isOpen_compl.mem_nhds fun hxk => hx ?_
    exact (hR.mem_body_add k).1 (regionK_subset_body hZU hxk)
  have h2 : ∀ᶠ y in 𝓝 x, ‖y‖ < ‖x‖ + 1 :=
    continuousAt_id.norm.eventually_lt_const (lt_add_one _)
  have h3 : ∀ᶠ y in 𝓝 x, timePart y ∈ Z :=
    continuous_timePart_stokes.continuousAt.eventually (mem_interior_iff_mem_nhds.1 hZx)
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3 hyb
  obtain ⟨k, hk⟩ := exists_lattice_mem_cell_parts (O := O) hR.period_pos y
  have hmem : y + spaceVec (latticeVec O ℓ k) ∈ regionK Z O ℓ r :=
    ⟨by rwa [timePart_add_spaceVec_parts], subset_closure hk, ((hR.mem_body_add k).2 hyb).2⟩
  refine hy1 k ?_ hmem
  have h4 : (spaceVec (latticeVec O ℓ k) : Slot (n + 1)) =
      y + spaceVec (latticeVec O ℓ k) - y := by abel
  rw [h4]
  exact (norm_sub_le _ _).trans (add_le_add (hRK _ hmem) hy2.le)

lemma continuousOn_regionK (hR : IsRegion U O ℓ D r V) (hZU : Z ⊆ U) {f : Slot (n + 1) → ℝ}
    (hf : ContDiffOn ℝ ∞ f D) : ContinuousOn f (regionK Z O ℓ r) :=
  hf.continuousOn.mono ((regionK_subset_body hZU).trans hR.subset)

lemma isCompact_regionK (hR : IsRegion U O ℓ D r V) (hZ : IsCompact Z) (hZU : Z ⊆ U) :
    IsCompact (regionK Z O ℓ r) := hR.compact Z hZU hZ

lemma measurableSet_regionCell (hR : IsRegion U O ℓ D r V) (hZ : IsCompact Z) (hZU : Z ⊆ U) :
    MeasurableSet (regionCell Z O ℓ r) := by
  obtain ⟨T, hT, hTK⟩ := continuousOn_iff'.1 (hR.continuousOn_regionK hZU hR.smooth) (Iio 0)
    isOpen_Iio
  have h1 : regionCell Z O ℓ r =
      fiberPart ⁻¹' {Y | posPart Y ∈ torusCell O ℓ} ∩ (T ∩ regionK Z O ℓ r) := by
    rw [← hTK]
    ext x
    constructor
    · intro hx
      exact ⟨hx.2.1, hx.2.2, regionCell_subset hx⟩
    · rintro ⟨hx1, hx2, hx3⟩
      exact ⟨hx3.1, hx1, hx2⟩
  rw [h1]
  exact (continuous_fiberPart_stokes.measurable (measurableSet_posPart_cell_stokes O ℓ)).inter
    (hT.measurableSet.inter (hR.isCompact_regionK hZ hZU).isClosed.measurableSet)

lemma measurableSet_regionLayer (hR : IsRegion U O ℓ D r V) (hZ : IsCompact Z) (hZU : Z ⊆ U)
    (t : ℝ) : MeasurableSet (regionCell Z O ℓ r ∩ {x | -t ≤ r x}) := by
  have h1 : regionCell Z O ℓ r ∩ {x | -t ≤ r x} =
      regionCell Z O ℓ r ∩ (regionK Z O ℓ r ∩ r ⁻¹' Ici (-t)) := by
    ext x
    exact ⟨fun hx => ⟨hx.1, regionCell_subset hx.1, hx.2⟩, fun hx => ⟨hx.1, hx.2.2⟩⟩
  rw [h1]
  exact (hR.measurableSet_regionCell hZ hZU).inter
    ((hR.continuousOn_regionK hZU hR.smooth).preimage_isClosed_of_isClosed
      (hR.isCompact_regionK hZ hZU).isClosed isClosed_Ici).measurableSet

lemma volume_regionCell_lt_top (hR : IsRegion U O ℓ D r V) (hZ : IsCompact Z) (hZU : Z ⊆ U) :
    volume (regionCell Z O ℓ r) < ⊤ :=
  (measure_mono regionCell_subset).trans_lt (hR.isCompact_regionK hZ hZU).measure_lt_top

lemma integrableOn_regionCell (hR : IsRegion U O ℓ D r V) (hZ : IsCompact Z) (hZU : Z ⊆ U)
    {f : Slot (n + 1) → ℝ} (hf : ContDiffOn ℝ ∞ f D) : IntegrableOn f (regionCell Z O ℓ r) :=
  ((hR.continuousOn_regionK hZU hf).integrableOn_compact (hR.isCompact_regionK hZ hZU)).mono_set
    regionCell_subset

/-- The iterated integral over the times and the fibers is one integral over the total space. -/
lemma integral_fiberSet_eq (hR : IsRegion U O ℓ D r V) (hZ : IsCompact Z) (hZU : Z ⊆ U)
    {f : Slot (n + 1) → ℝ} (hf : IntegrableOn f (regionCell Z O ℓ r))
    (h0 : ∀ x, timePart x ∉ Z → f x = 0) :
    ∫ z, ∫ Y in fiberSet O ℓ r z, f (joinSlot z Y) = ∫ x in regionCell Z O ℓ r, f x := by
  rw [← setIntegral_joinSlot_stokes (hR.measurableSet_regionCell hZ hZU) hf]
  congr 1
  funext z
  by_cases hz : z ∈ Z
  · congr 2
    ext Y
    simp [fiberSet, regionCell, hz]
  · have h1 : ∀ Y : Slot n, f (joinSlot z Y) = 0 := fun Y => h0 _ (by simpa using hz)
    simp [h1]

/-- The weighted volume of a layer at the wall. -/
lemma integral_layer_le (hR : IsRegion U O ℓ D r V) (hV : 0 ≤ V) (hZ : IsCompact Z) (hZU : Z ⊆ U)
    {η : Space 3 → ℝ} (hη : Continuous η) (hη0 : ∀ z, 0 ≤ η z) (hηZ : ∀ z, z ∉ Z → η z = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in regionCell Z O ℓ r ∩ {x | -t ≤ r x}, η (timePart x) ≤ V * t * ∫ z, η z := by
  have hint : IntegrableOn (fun x : Slot (n + 1) => η (timePart x))
      (regionCell Z O ℓ r ∩ {x | -t ≤ r x}) :=
    (((hη.comp continuous_timePart_stokes).continuousOn.integrableOn_compact
      (hR.isCompact_regionK hZ hZU)).mono_set regionCell_subset).mono_set inter_subset_left
  rw [← setIntegral_joinSlot_stokes (hR.measurableSet_regionLayer hZ hZU t) hint, ← integral_const_mul]
  have hηi : Integrable η := hη.integrable_of_hasCompactSupport
    (HasCompactSupport.intro hZ hηZ)
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => ?_) (hηi.const_mul _)
    (Eventually.of_forall fun z => ?_)
  · exact integral_nonneg fun Y => hη0 _
  · simp only [timePart_joinSlot, integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
    by_cases hz : z ∈ Z
    · refine mul_le_mul_of_nonneg_right ?_ (hη0 z)
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      refine le_trans (measure_mono ?_) (hR.volume_layer z (hZU hz) t ht)
      intro Y hY
      have hY' : joinSlot z Y ∈ regionCell Z O ℓ r ∩ {x | -t ≤ r x} := hY
      have hY1 := hY'.1.2.1
      rw [fiberPart_joinSlot] at hY1
      exact ⟨hY1, hY'.2, hY'.1.2.2.le⟩
    · simp [hηZ z hz]

/-! ### Fields that vanish near the wall -/

section field

variable {G : Slot (n + 1) → ℝ} {ε : ℝ}

lemma indicator_eventuallyEq_of_mem (hR : IsRegion U O ℓ D r V) (hε : 0 < ε)
    (hG0 : ∀ x ∈ D, timePart x ∈ U → -ε < r x → G x = 0) {x : Slot (n + 1)} (hx : x ∈ D)
    (hxU : timePart x ∈ U) : (regionBody U r).indicator G =ᶠ[𝓝 x] G := by
  filter_upwards [hR.isOpen.mem_nhds hx,
    continuous_timePart_stokes.continuousAt.eventually (hR.isOpen_time.mem_nhds hxU)] with y hy hyU
  by_cases hry : r y ≤ 0
  · exact indicator_of_mem (show y ∈ regionBody U r from ⟨hyU, hry⟩) G
  · rw [indicator_of_notMem fun h => hry h.2, hG0 y hy hyU (by linarith [not_le.1 hry])]

lemma indicator_eventuallyEq_zero_of_notMem (hR : IsRegion U O ℓ D r V) {x : Slot (n + 1)}
    (hxU : timePart x ∈ U) (hx : x ∉ regionBody U r) :
    (regionBody U r).indicator G =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [hR.eventually_notMem_body hxU hx] with y hy using indicator_of_notMem hy G

lemma indicator_eventuallyEq_zero_of_time (hZ : IsCompact Z)
    (hGZ : ∀ x, timePart x ∉ Z → G x = 0) {x : Slot (n + 1)} (hx : timePart x ∉ Z) :
    (regionBody U r).indicator G =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [continuous_timePart_stokes.continuousAt.eventually
    (hZ.isClosed.isOpen_compl.mem_nhds hx)] with y hy
  by_cases h : y ∈ regionBody U r
  · rw [indicator_of_mem h, hGZ y hy]
  · exact indicator_of_notMem h G

lemma indicator_eventuallyEq_zero_of_wall (hR : IsRegion U O ℓ D r V) (hε : 0 < ε)
    (hG0 : ∀ x ∈ D, timePart x ∈ U → -ε < r x → G x = 0) {x : Slot (n + 1)}
    (hxU : timePart x ∈ U) (hx : 0 ≤ r x) :
    (regionBody U r).indicator G =ᶠ[𝓝 x] fun _ => 0 := by
  rcases hx.eq_or_lt with h0 | h0
  · have hxD : x ∈ D := hR.subset ⟨hxU, h0.symm.le⟩
    refine (hR.indicator_eventuallyEq_of_mem hε hG0 hxD hxU).trans ?_
    have hc : ContinuousAt r x := (hR.smooth.contDiffAt (hR.isOpen.mem_nhds hxD)).continuousAt
    filter_upwards [hR.isOpen.mem_nhds hxD, hc.eventually_const_lt (show -ε < r x by linarith),
      continuous_timePart_stokes.continuousAt.eventually (hR.isOpen_time.mem_nhds hxU)] with y hy hry hyU
    exact hG0 y hy hyU hry
  · exact hR.indicator_eventuallyEq_zero_of_notMem hxU fun h => absurd h.2 (not_le.2 h0)

/-- Stokes on a fibered region, for a field that vanishes near the wall. -/
theorem integral_slotDeriv_field (hR : IsRegion U O ℓ D r V) (hZ : IsCompact Z) (hZU : Z ⊆ U)
    (hε : 0 < ε) (hG : ContDiffOn ℝ ∞ G D) (hper : PeriodicOn O ℓ D G)
    (hG0 : ∀ x ∈ D, timePart x ∈ U → -ε < r x → G x = 0) (hGZ : ∀ x, timePart x ∉ Z → G x = 0)
    (μ : Fin (n + 1)) (α : Fin 3) :
    IntegrableOn (slotDeriv μ α G) (regionCell Z O ℓ r) ∧
      ∫ x in regionCell Z O ℓ r, slotDeriv μ α G x = 0 := by
  set g := (regionBody U r).indicator G with hg
  have hgsm : ContDiff ℝ 1 g := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hxZ : timePart x ∈ Z
    · by_cases hxb : x ∈ regionBody U r
      · refine ContDiffAt.congr_of_eventuallyEq ?_
          (hR.indicator_eventuallyEq_of_mem hε hG0 (hR.subset hxb) hxb.1)
        exact (hG.contDiffAt (hR.isOpen.mem_nhds (hR.subset hxb))).of_le (by simp)
      · exact contDiffAt_const.congr_of_eventuallyEq
          (hR.indicator_eventuallyEq_zero_of_notMem (hZU hxZ) hxb)
    · exact contDiffAt_const.congr_of_eventuallyEq (indicator_eventuallyEq_zero_of_time hZ hGZ hxZ)
  have hgper : PeriodicOn O ℓ univ g := by
    refine fun x _ k => ⟨mem_univ _, ?_⟩
    by_cases hxb : x ∈ regionBody U r
    · rw [hg, indicator_of_mem hxb, indicator_of_mem ((hR.mem_body_add k).2 hxb)]
      exact (hper x (hR.subset hxb) k).2
    · rw [hg, indicator_of_notMem hxb, indicator_of_notMem fun h => hxb ((hR.mem_body_add k).1 h)]
  obtain ⟨R, hRK⟩ := (hR.compact Z hZU hZ).isBounded.exists_norm_le
  have hgsupp : ∃ R : ℝ, ∀ x, g x ≠ 0 →
      ‖timePart x‖ ≤ R ∧ ∀ i, ‖auxPart (fiberPart x) i‖ ≤ R := by
    refine ⟨max (‖timePartL_stokes n‖ * R) (R + R), fun x hx => ?_⟩
    have hxb : x ∈ regionBody U r := by
      by_contra h
      exact hx (indicator_of_notMem h G)
    have hxZ : timePart x ∈ Z := by
      by_contra h
      exact hx (by rw [hg, indicator_of_mem hxb, hGZ x h])
    obtain ⟨k, hk⟩ := exists_lattice_mem_cell_parts (O := O) hR.period_pos x
    have hmem : x + spaceVec (latticeVec O ℓ k) ∈ regionK Z O ℓ r :=
      ⟨by rwa [timePart_add_spaceVec_parts], subset_closure hk, ((hR.mem_body_add k).2 hxb).2⟩
    have hn := hRK _ hmem
    constructor
    · refine le_trans ?_ (le_max_left _ _)
      rw [← timePart_add_spaceVec_parts x (latticeVec O ℓ k), ← timePartL_apply_stokes]
      exact ((timePartL_stokes n).le_opNorm _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
    · intro i
      refine le_trans ?_ (le_max_right _ _)
      rw [← auxPart_add_spaceVec_parts x (latticeVec O ℓ k)]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
      · exact (PiLp.norm_apply_le (x + spaceVec (latticeVec O ℓ k)) (i.succ, 1)).trans hn
      · exact (PiLp.norm_apply_le (x + spaceVec (latticeVec O ℓ k)) (i.succ, 2)).trans hn
  obtain ⟨h1, h2⟩ := integral_slotDeriv_total hR.period_pos hgsm hgper hgsupp μ α
  have hsub : regionCell Z O ℓ r ⊆
      {x : Slot (n + 1) | posPart (fiberPart x) ∈ torusCell O ℓ} := fun x hx => hx.2.1
  have heq : ∀ x ∈ regionCell Z O ℓ r, slotDeriv μ α g x = slotDeriv μ α G x := by
    intro x hx
    have hxb := regionK_subset_body hZU (regionCell_subset hx)
    rw [slotDeriv, slotDeriv,
      (hR.indicator_eventuallyEq_of_mem hε hG0 (hR.subset hxb) hxb.1).fderiv_eq]
  have hzero : ∀ x ∈ {x : Slot (n + 1) | posPart (fiberPart x) ∈ torusCell O ℓ} \
      regionCell Z O ℓ r, slotDeriv μ α g x = 0 := by
    rintro x ⟨hx1, hx2⟩
    have h0 : g =ᶠ[𝓝 x] fun _ => 0 := by
      by_cases hxZ : timePart x ∈ Z
      · refine hR.indicator_eventuallyEq_zero_of_wall hε hG0 (hZU hxZ) ?_
        by_contra h
        exact hx2 ⟨hxZ, hx1, not_le.1 h⟩
      · exact indicator_eventuallyEq_zero_of_time hZ hGZ hxZ
    rw [slotDeriv, h0.fderiv_eq]
    simp
  have hmeas := hR.measurableSet_regionCell hZ hZU
  refine ⟨(h1.mono_set hsub).congr_fun heq hmeas, ?_⟩
  rw [← setIntegral_congr_fun hmeas heq, ← h2]
  exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (continuous_fiberPart_stokes.measurable (measurableSet_posPart_cell_stokes O ℓ)) hsub hzero).symm

end field

end IsRegion

end ReverseSquareKnapp
