-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Basic

/-! # Dyadic grids: indices, adjacency, counting and volumes -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Indices -/

/-- Index vectors of grid cubes. -/
abbrev GridIdx (d : ℕ) : Type := Fin d → ℤ

/-- The index of the half-open grid cube of side `r` containing `v`. -/
noncomputable def gridIdx {d : ℕ} (r : ℝ) (v : Space d) : GridIdx d := fun i => ⌊v i / r⌋

/-- The index of the parent cube. -/
def gridParent {d : ℕ} (m : GridIdx d) : GridIdx d := fun i => m i / 2

/-- The lower corner of the cube with index `m`. -/
noncomputable def gridCorner {d : ℕ} (r : ℝ) (m : GridIdx d) : Space d :=
  WithLp.toLp 2 fun i => r * m i

/-- Two cubes are adjacent (or equal) if all coordinates of their indices differ by at most one. -/
def GridAdj {d : ℕ} (m m' : GridIdx d) : Prop := ∀ i, |m i - m' i| ≤ 1

instance {d : ℕ} (m m' : GridIdx d) : Decidable (GridAdj m m') :=
  inferInstanceAs (Decidable (∀ i, |m i - m' i| ≤ 1))

/-- The indices of the cubes of level `k` in the root cube. -/
def gridBox (d k : ℕ) : Finset (GridIdx d) :=
  Fintype.piFinset fun _ => Finset.Ico (-2 ^ k) (2 ^ k)

theorem mem_gridBox {d k : ℕ} {m : GridIdx d} :
    m ∈ gridBox d k ↔ ∀ i, -2 ^ k ≤ m i ∧ m i < 2 ^ k := by
  simp [gridBox, Fintype.mem_piFinset]

theorem gridAdj_of_mem_zero {d : ℕ} {m m' : GridIdx d} (hm : m ∈ gridBox d 0)
    (hm' : m' ∈ gridBox d 0) : GridAdj m m' := by
  intro i
  have h1 := mem_gridBox.1 hm i
  have h2 := mem_gridBox.1 hm' i
  rw [abs_le]
  simp only [pow_zero] at h1 h2
  omega

theorem GridAdj.parent {d : ℕ} {m m' : GridIdx d} (h : GridAdj m m') :
    GridAdj (gridParent m) (gridParent m') := by
  intro i
  have := h i
  rw [abs_le] at this ⊢
  simp only [gridParent]
  omega

theorem abs_sub_le_of_parent {d : ℕ} {m m' : GridIdx d}
    (h : GridAdj (gridParent m) (gridParent m')) (i : Fin d) : |m i - m' i| ≤ 3 := by
  have := h i
  simp only [gridParent] at this
  rw [abs_le] at this ⊢
  omega

theorem gridParent_mem {d k : ℕ} {m : GridIdx d} (hm : m ∈ gridBox d (k + 1)) :
    gridParent m ∈ gridBox d k := by
  rw [mem_gridBox] at hm ⊢
  intro i
  have := hm i
  simp only [gridParent]
  rw [pow_succ] at this
  omega

theorem gridIdx_parent {d : ℕ} (r : ℝ) (v : Space d) :
    gridParent (gridIdx (r / 2) v) = gridIdx r v := by
  funext i
  simp only [gridParent, gridIdx]
  have h := Int.floor_div_natCast (v i / (r / 2)) 2
  rw [Nat.cast_ofNat] at h
  rw [← Nat.cast_ofNat (R := ℤ) (n := 2), ← h]
  congr 1
  push_cast
  field_simp

theorem gridIdx_mem_box {d k : ℕ} {r : ℝ} (hr : 0 < r) {v : Space d}
    (hv : ∀ i, |v i| < r * 2 ^ k) : gridIdx r v ∈ gridBox d k := by
  rw [mem_gridBox]
  intro i
  have h := abs_lt.1 (hv i)
  simp only [gridIdx]
  constructor
  · rw [Int.le_floor, le_div_iff₀ hr]
    push_cast
    linarith
  · rw [Int.floor_lt, div_lt_iff₀ hr]
    push_cast
    linarith

theorem measurable_gridIdx {d : ℕ} (r : ℝ) : Measurable (gridIdx (d := d) r) := by
  refine Measurable.of_eval fun i => Int.measurable_floor.comp ?_
  fun_prop

/-! ### Cubes -/

theorem mem_closedCube_gridIdx {d : ℕ} {r : ℝ} (hr : 0 < r) (v : Space d) :
    v ∈ closedCube (gridCorner r (gridIdx r v)) r := by
  intro i
  have h1 := Int.floor_le (v i / r)
  have h2 := (Int.lt_floor_add_one (v i / r)).le
  rw [le_div_iff₀ hr] at h1
  rw [div_le_iff₀ hr] at h2
  simp only [gridCorner, gridIdx]
  constructor <;> linarith

theorem abs_coord_sub_le {d : ℕ} {r : ℝ} (hr : 0 < r) {m m' : GridIdx d}
    (h : ∀ i, |m i - m' i| ≤ 3) {v w : Space d} (hv : v ∈ closedCube (gridCorner r m) r)
    (hw : w ∈ closedCube (gridCorner r m') r) (i : Fin d) : |v i - w i| ≤ 4 * r := by
  have h1 := hv i
  have h2 := hw i
  have h3 : |(m i : ℝ) - m' i| ≤ 3 := by exact_mod_cast h i
  simp only [gridCorner] at h1 h2
  rw [abs_le] at h3 ⊢
  constructor <;> nlinarith

theorem le_norm_sub_of_not_adj {d : ℕ} {r : ℝ} (hr : 0 < r) {m m' : GridIdx d}
    (h : ¬ GridAdj m m') {v w : Space d} (hv : v ∈ closedCube (gridCorner r m) r)
    (hw : w ∈ closedCube (gridCorner r m') r) : r ≤ ‖v - w‖ := by
  simp only [GridAdj, not_forall, not_le] at h
  obtain ⟨i, hi⟩ := h
  have h1 := hv i
  have h2 := hw i
  simp only [gridCorner] at h1 h2
  refine le_trans ?_ (PiLp.norm_apply_le (v - w) i)
  rw [Real.norm_eq_abs, PiLp.sub_apply]
  rcases lt_abs.1 hi with hi | hi
  · have h3 : (2 : ℝ) ≤ m i - m' i := by exact_mod_cast hi
    refine le_trans ?_ (le_abs_self _)
    nlinarith
  · have h3 : (2 : ℝ) ≤ -(m i - m' i) := by exact_mod_cast hi
    refine le_trans ?_ (neg_le_abs _)
    nlinarith

theorem norm_le_of_coord {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) {v : Space d} (hv : ∀ i, |v i| ≤ ρ) :
    ‖v‖ ≤ d * ρ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin d, ρ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
    _ = d * ρ ^ 2 := by simp
    _ ≤ (d * ρ) ^ 2 := by
        rw [mul_pow]
        have : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d
        gcongr

theorem closedCube_subset_ball {d k : ℕ} {r ρ η : ℝ} (hr : 0 < r) (hρ : r * 2 ^ k = ρ)
    (hη : d * ρ < η) {m : GridIdx d} (hm : m ∈ gridBox d k) :
    closedCube (gridCorner r m) r ⊆ Metric.ball 0 η := by
  intro v hv
  rw [mem_ball_zero_iff]
  refine (norm_le_of_coord (ρ := ρ) (by rw [← hρ]; positivity) fun i => ?_).trans_lt hη
  have h1 := hv i
  have h2 := mem_gridBox.1 hm i
  have h3 : -(2 : ℝ) ^ k ≤ m i := by exact_mod_cast h2.1
  have h4 : (m i : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast h2.2
  simp only [gridCorner] at h1
  rw [abs_le, ← hρ]
  constructor <;> nlinarith

theorem volume_closedCube_le {d : ℕ} (p : Space d) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedCube p r) ≤ ENNReal.ofReal (r ^ d) := by
  have h : closedCube p r =
      (WithLp.ofLp : Space d → Fin d → ℝ) ⁻¹' Set.univ.pi fun i => Icc (p i) (p i + r) := by
    ext v
    simp only [closedCube, mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, true_imp_iff, mem_Icc]
  rw [h, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp [ENNReal.ofReal_pow hr]

/-! ### Counting -/

/-- The pairs of cubes of level `k + 1` that are not adjacent and have adjacent parents. -/
def whitneyPairs (d k : ℕ) : Finset (GridIdx d × GridIdx d) :=
  (gridBox d (k + 1) ×ˢ gridBox d (k + 1)).filter fun p =>
    GridAdj (gridParent p.1) (gridParent p.2) ∧ ¬ GridAdj p.1 p.2

theorem mem_whitneyPairs {d k : ℕ} {p : GridIdx d × GridIdx d} :
    p ∈ whitneyPairs d k ↔ (p.1 ∈ gridBox d (k + 1) ∧ p.2 ∈ gridBox d (k + 1)) ∧
      GridAdj (gridParent p.1) (gridParent p.2) ∧ ¬ GridAdj p.1 p.2 := by
  simp [whitneyPairs]

/-- Index vectors with entries bounded by `n`. -/
def gridNear (d : ℕ) (n : ℤ) : Finset (GridIdx d) := Fintype.piFinset fun _ => Finset.Icc (-n) n

theorem mem_gridNear {d : ℕ} {n : ℤ} {m : GridIdx d} : m ∈ gridNear d n ↔ ∀ i, |m i| ≤ n := by
  simp [gridNear, Fintype.mem_piFinset, abs_le]

/-- Each cube has a bounded number of first cubes of pairs near it. -/
theorem card_near_le {d k : ℕ} {r : ℝ} (hr : 0 < r) (i : whitneyPairs d k) :
    Nat.card {j : whitneyPairs d k | ∀ l, |gridCorner r j.1.1 l - gridCorner r i.1.1 l| ≤ 20 * r} ≤
      (gridNear d 20 ×ˢ gridNear d 3).card := by
  have hcard : (gridNear d 20 ×ˢ gridNear d 3).card =
      Nat.card ↥(gridNear d 20 ×ˢ gridNear d 3) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard]
  refine Nat.card_le_card_of_injective (fun j => ⟨(j.1.1.1 - i.1.1, j.1.1.1 - j.1.1.2), ?_⟩) ?_
  · refine Finset.mem_product.2 ⟨mem_gridNear.2 fun l => ?_, mem_gridNear.2 fun l =>
      abs_sub_le_of_parent (mem_whitneyPairs.1 j.1.2).2.1 l⟩
    have h := j.2 l
    simp only [gridCorner] at h
    rw [← mul_sub, abs_mul, abs_of_pos hr, mul_comm, mul_le_mul_iff_left₀ hr] at h
    exact_mod_cast h
  · rintro ⟨⟨⟨a, b⟩, _⟩, _⟩ ⟨⟨⟨a', b'⟩, _⟩, _⟩ hab
    simp only [Subtype.mk.injEq, Prod.mk.injEq, sub_left_inj] at hab ⊢
    obtain ⟨rfl, hab⟩ := hab
    simpa using hab

theorem sum_pairs_fst_le {d k : ℕ} (f : GridIdx d → ℝ≥0∞) :
    ∑ p ∈ whitneyPairs d k, f p.1 ≤ (gridNear d 3).card * ∑ m ∈ gridBox d (k + 1), f m := by
  have h : whitneyPairs d k ⊆ (gridBox d (k + 1) ×ˢ gridNear d 3).image
      fun p => (p.1, p.1 - p.2) := by
    intro p hp
    rw [mem_whitneyPairs] at hp
    refine Finset.mem_image.2 ⟨(p.1, p.1 - p.2), ?_, by simp⟩
    exact Finset.mem_product.2 ⟨hp.1.1, mem_gridNear.2 fun i => abs_sub_le_of_parent hp.2.1 i⟩
  calc ∑ p ∈ whitneyPairs d k, f p.1
      ≤ ∑ p ∈ (gridBox d (k + 1) ×ˢ gridNear d 3).image fun p => (p.1, p.1 - p.2), f p.1 :=
        Finset.sum_le_sum_of_subset h
    _ = ∑ p ∈ gridBox d (k + 1) ×ˢ gridNear d 3, f p.1 := by
        rw [Finset.sum_image]
        rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ hab
        simp only [Prod.mk.injEq] at hab
        obtain ⟨rfl, hab⟩ := hab
        simpa using hab
    _ = (gridNear d 3).card * ∑ m ∈ gridBox d (k + 1), f m := by
        rw [Finset.sum_product]
        simp [Finset.mul_sum]

theorem sum_pairs_snd_le {d k : ℕ} (f : GridIdx d → ℝ≥0∞) :
    ∑ p ∈ whitneyPairs d k, f p.2 ≤ (gridNear d 3).card * ∑ m ∈ gridBox d (k + 1), f m := by
  refine le_trans (le_of_eq ?_) (sum_pairs_fst_le f)
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
  all_goals
    intro p hp
    try simp only [mem_whitneyPairs, Prod.fst_swap, Prod.snd_swap, Prod.swap_swap] at hp ⊢
  all_goals
    try exact ⟨hp.1.symm, fun i => by rw [abs_sub_comm]; exact hp.2.1 i,
      fun h => hp.2.2 fun i => by rw [abs_sub_comm]; exact h i⟩

theorem card_adj_le {d k : ℕ} :
    ((gridBox d k ×ˢ gridBox d k).filter fun p => GridAdj p.1 p.2).card ≤
      (2 * 2 ^ k) ^ d * (gridNear d 1).card := by
  have hbox : (gridBox d k).card = (2 * 2 ^ k) ^ d := by
    simp only [gridBox, Fintype.card_piFinset, Int.card_Ico, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    have : ((2 : ℤ) ^ k - -2 ^ k) = ((2 * 2 ^ k : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  rw [← hbox, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => (p.1, p.1 - p.2)) ?_ ?_
  · intro p hp
    have hp' := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
    exact Finset.mem_coe.2 (Finset.mem_product.2
      ⟨(Finset.mem_product.1 hp'.1).1, mem_gridNear.2 fun l => hp'.2 l⟩)
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ hab
    simp only [Prod.mk.injEq] at hab
    obtain ⟨rfl, hab⟩ := hab
    simpa using hab

end ReverseSquareKnapp
