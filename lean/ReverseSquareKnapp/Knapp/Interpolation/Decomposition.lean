-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Interpolation.Dyadic

/-! # Decomposition of a function by the dyadic size of its level sets

The layers `{2^j < |g| ≤ 2^{j+1}}` are grouped by the integer `k` with
`2^{k-1} < μ{|g| > 2^j} ≤ 2^k`. -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The level set at height `2^j` has measure in `(2^{k-1}, 2^k]`. -/
def LevelIndex (μ : Measure α) (g : α → ℂ) (k j : ℤ) : Prop :=
  twoPow ((k : ℝ) - 1) < distrib μ g (twoPow j) ∧ distrib μ g (twoPow j) ≤ twoPow k

lemma LevelIndex.unique {g : α → ℂ} {k k' j : ℤ} (h : LevelIndex μ g k j)
    (h' : LevelIndex μ g k' j) : k = k' := by
  have h1 : k - 1 = k' - 1 := by
    apply dyadic_unique (m := distrib μ g (twoPow j))
    · push_cast
      exact h.1
    · push_cast
      rw [sub_add_cancel]
      exact h.2
    · push_cast
      exact h'.1
    · push_cast
      rw [sub_add_cancel]
      exact h'.2
  omega

lemma exists_levelIndex {g : α → ℂ} {j : ℤ} (h0 : distrib μ g (twoPow j) ≠ 0)
    (ht : distrib μ g (twoPow j) ≠ ⊤) : ∃ k, LevelIndex μ g k j := by
  obtain ⟨k, hk, hk'⟩ := dyadic_exists h0 ht
  refine ⟨k + 1, ?_, ?_⟩
  · push_cast
    rwa [add_sub_cancel_right]
  · push_cast
    exact hk'

/-- The dyadic layer `{2^j < |g| ≤ 2^{j+1}}`. -/
def dyadicLayer (g : α → ℂ) (j : ℤ) : Set α := {x | twoPow j < ‖g x‖ₑ ∧ ‖g x‖ₑ ≤ twoPow (j + 1)}

lemma measurableSet_dyadicLayer {g : α → ℂ} (hg : Measurable g) (j : ℤ) :
    MeasurableSet (dyadicLayer g j) :=
  (measurableSet_lt measurable_const hg.enorm).inter (measurableSet_le hg.enorm measurable_const)

/-- The union of the layers whose level index is `k`. -/
def layerBlock (μ : Measure α) (g : α → ℂ) (k : ℤ) : Set α :=
  ⋃ j, ⋃ (_ : LevelIndex μ g k j), dyadicLayer g j

lemma mem_layerBlock {g : α → ℂ} {k : ℤ} {x : α} :
    x ∈ layerBlock μ g k ↔ ∃ j, LevelIndex μ g k j ∧ x ∈ dyadicLayer g j := by
  simp [layerBlock]

lemma measurableSet_layerBlock {g : α → ℂ} (hg : Measurable g) (k : ℤ) :
    MeasurableSet (layerBlock μ g k) :=
  MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => measurableSet_dyadicLayer hg j

lemma pairwise_disjoint_layerBlock (g : α → ℂ) :
    Pairwise (Function.onFun Disjoint (layerBlock μ g)) := by
  intro k k' hkk
  rw [Function.onFun, Set.disjoint_left]
  intro x hx hx'
  obtain ⟨j, hj, hxj⟩ := mem_layerBlock.1 hx
  obtain ⟨j', hj', hxj'⟩ := mem_layerBlock.1 hx'
  have h1 : j = j' := dyadic_unique hxj.1 hxj.2 hxj'.1 hxj'.2
  subst h1
  exact hkk (hj.unique hj')

lemma ae_mem_iUnion_layerBlock {g : α → ℂ} (hfin : ∀ j : ℤ, distrib μ g (twoPow j) ≠ ⊤) :
    ∀ᵐ x ∂μ, g x ≠ 0 → x ∈ ⋃ k, layerBlock μ g k := by
  have h1 : ∀ᵐ x ∂μ, ∀ j : ℤ, distrib μ g (twoPow j) = 0 → ¬ (twoPow j < ‖g x‖ₑ) := by
    rw [ae_all_iff]
    intro j
    by_cases h0 : distrib μ g (twoPow j) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx _
      exact hx
    · exact Eventually.of_forall fun x h => absurd h h0
  filter_upwards [h1] with x hx hgx
  obtain ⟨j, hj, hj'⟩ := dyadic_exists (m := ‖g x‖ₑ) (by simpa using hgx) enorm_ne_top
  have h0 : distrib μ g (twoPow j) ≠ 0 := fun h => hx j h hj
  obtain ⟨k, hk⟩ := exists_levelIndex h0 (hfin j)
  exact mem_iUnion.2 ⟨k, mem_layerBlock.2 ⟨j, hk, hj, hj'⟩⟩

lemma measure_layerBlock_le (g : α → ℂ) (k : ℤ) : μ (layerBlock μ g k) ≤ twoPow k := by
  have h1 : layerBlock μ g k ⊆
      ⋃ j : {j : ℤ // LevelIndex μ g k j}, {x | twoPow (j : ℤ) < ‖g x‖ₑ} := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_layerBlock.1 hx
    exact mem_iUnion.2 ⟨⟨j, hj⟩, hxj.1⟩
  have hanti : Antitone fun j : {j : ℤ // LevelIndex μ g k j} =>
      {x | twoPow ((j : ℤ) : ℝ) < ‖g x‖ₑ} := by
    intro i j hij x hx
    have hx' : twoPow ((j : ℤ) : ℝ) < ‖g x‖ₑ := hx
    have hij' : ((i : ℤ) : ℝ) ≤ ((j : ℤ) : ℝ) := by exact_mod_cast hij
    exact lt_of_le_of_lt (twoPow_le_twoPow.2 hij') hx'
  refine (measure_mono h1).trans ?_
  rw [hanti.directed_le.measure_iUnion]
  exact iSup_le fun j => j.2.2

/-- The height of the block `k`. -/
noncomputable def blockHeight (μ : Measure α) (g : α → ℂ) (k : ℤ) : ℝ≥0∞ :=
  ⨆ j : ℤ, ⨆ (_ : LevelIndex μ g k j), twoPow (j + 1)

lemma enorm_le_blockHeight {g : α → ℂ} {k : ℤ} {x : α} (hx : x ∈ layerBlock μ g k) :
    ‖g x‖ₑ ≤ blockHeight μ g k := by
  obtain ⟨j, hj, hxj⟩ := mem_layerBlock.1 hx
  exact hxj.2.trans (le_iSup₂_of_le j hj le_rfl)

lemma blockHeight_mul_le (g : α → ℂ) {a : ℝ} (ha : 0 < a) (k : ℤ) :
    blockHeight μ g k * twoPow (k / a)
      ≤ twoPow (1 + 1 / a) * ⨆ j : ℤ, ⨆ (_ : LevelIndex μ g k j), dyadicLorentz μ g a j := by
  unfold blockHeight
  simp_rw [ENNReal.iSup_mul]
  refine iSup₂_le fun j hj => ?_
  have h1 : twoPow (((k : ℝ) - 1) / a) ≤ distrib μ g (twoPow j) ^ (1 / a) := by
    rw [← mul_one_div, ← twoPow_rpow]
    exact ENNReal.rpow_le_rpow hj.1.le (by positivity)
  calc twoPow (j + 1) * twoPow (k / a)
      = twoPow (1 + 1 / a) * (twoPow j * twoPow (((k : ℝ) - 1) / a)) := by
        rw [twoPow_mul, twoPow_mul, twoPow_mul]
        congr 1
        ring
    _ ≤ twoPow (1 + 1 / a) * dyadicLorentz μ g a j := by
        unfold dyadicLorentz
        gcongr
    _ ≤ _ := by
        gcongr
        exact le_iSup₂_of_le j hj le_rfl

/-- Taking suprema over disjoint groups of indices does not increase the sequence norm. -/
lemma seqNorm_iSup_le {J : ℤ → ℤ → Prop} (hJ : ∀ k k' j, J k j → J k' j → k = k')
    (b : ℤ → ℝ≥0∞) {u : ℝ≥0∞} (hu : 1 ≤ u) :
    seqNorm (fun k => ⨆ j, ⨆ (_ : J k j), b j) u ≤ seqNorm b u := by
  classical
  by_cases hut : u = ⊤
  · rw [seqNorm, ite_eq_left hut, seqNorm, ite_eq_left hut]
    exact iSup_le fun k => iSup₂_le fun j _ => le_iSup b j
  have hu0 : 0 < u.toReal := lt_of_lt_of_le one_pos (one_le_toReal hu hut)
  rw [seqNorm, ite_eq_right hut, seqNorm, ite_eq_right hut]
  gcongr ?_ ^ _
  calc ∑' k, (⨆ j, ⨆ (_ : J k j), b j) ^ u.toReal
      ≤ ∑' k, ∑' j, if J k j then b j ^ u.toReal else 0 := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [← ENNReal.le_rpow_inv_iff hu0]
        refine iSup₂_le fun j hj => ?_
        rw [ENNReal.le_rpow_inv_iff hu0]
        refine le_trans (le_of_eq ?_) (ENNReal.le_tsum j)
        rw [ite_eq_left hj]
    _ = ∑' j, ∑' k, if J k j then b j ^ u.toReal else 0 := ENNReal.tsum_comm
    _ ≤ ∑' j, b j ^ u.toReal := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        by_cases h : ∃ k, J k j
        · obtain ⟨k, hk⟩ := h
          rw [tsum_eq_single k, ite_eq_left hk]
          intro k' hk'
          exact ite_eq_right fun h' => hk' (hJ _ _ _ h' hk)
        · have h1 : ∀ k, (if J k j then b j ^ u.toReal else 0) = 0 := fun k =>
            ite_eq_right fun h' => h ⟨k, h'⟩
          simp [h1]

lemma seqNorm_mono {b c : ℤ → ℝ≥0∞} (h : ∀ k, b k ≤ c k) (u : ℝ≥0∞) :
    seqNorm b u ≤ seqNorm c u := by
  unfold seqNorm
  split_ifs with hu
  · exact iSup_mono h
  · gcongr with k
    exact h k

lemma seqNorm_blockHeight_le (g : α → ℂ) {a : ℝ} (ha : 0 < a) {u : ℝ≥0∞} (hu : 1 ≤ u) :
    seqNorm (fun k => blockHeight μ g k * twoPow (k / a)) u
      ≤ twoPow (1 + 1 / a) * seqNorm (dyadicLorentz μ g a) u := by
  refine (seqNorm_mono (blockHeight_mul_le g ha) u).trans ?_
  rw [seqNorm_const_mul _ _ hu]
  gcongr
  exact seqNorm_iSup_le (fun _ _ _ h h' => h.unique h') _ hu

lemma distrib_twoPow_ne_top {g : α → ℂ} {a : ℝ} (ha : 0 < a) {j : ℤ}
    (h : dyadicLorentz μ g a j ≠ ⊤) : distrib μ g (twoPow j) ≠ ⊤ := by
  intro htop
  apply h
  rw [dyadicLorentz, htop, ENNReal.top_rpow_of_pos (by positivity),
    ENNReal.mul_top (twoPow_pos _).ne']

end ReverseSquareKnapp
