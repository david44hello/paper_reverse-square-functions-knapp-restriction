-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.BlockSum
public import ReverseSquareKnapp.Knapp.Whitney.Telescope

/-! # The bound for the pairs of separated cubes of one side length -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal RealInnerProductSpace

theorem mul_rpow_le_add (a b : ℝ≥0∞) {p : ℝ} (hp : 0 ≤ p) :
    (a * b) ^ p ≤ a ^ (2 * p) + b ^ (2 * p) := by
  have h : ∀ c : ℝ≥0∞, (c * c) ^ p = c ^ (2 * p) := fun c => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ← ENNReal.rpow_add_of_nonneg _ _ hp hp, two_mul]
  rcases le_total a b with hab | hab
  · calc (a * b) ^ p ≤ (b * b) ^ p := by gcongr
      _ = b ^ (2 * p) := h b
      _ ≤ _ := le_add_self
  · calc (a * b) ^ p ≤ (a * a) ^ p := by gcongr
      _ = a ^ (2 * p) := h a
      _ ≤ _ := le_self_add

theorem volume_gridCell_le {d : ℕ} (A : Set (Space d)) {r : ℝ} (hr : 0 < r) (m : GridIdx d) :
    volume (A ∩ gridIdx r ⁻¹' {m}) ≤ ENNReal.ofReal (r ^ d) := by
  refine (measure_mono ?_).trans (volume_closedCube_le (gridCorner r m) hr.le)
  rintro v ⟨_, hv⟩
  rw [← show gridIdx r v = m from hv]
  exact mem_closedCube_gridIdx hr v

theorem sum_volume_gridCell_le {d : ℕ} {A : Set (Space d)} (hA : MeasurableSet A) (r : ℝ)
    (F : Finset (GridIdx d)) : ∑ c ∈ F, volume (A ∩ gridIdx r ⁻¹' {c}) ≤ volume A := by
  rw [← measure_biUnion_finset]
  · exact measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)
  · intro c _ c' _ hcc
    refine Set.disjoint_left.2 fun v hv hv' => hcc ?_
    exact (show gridIdx r v = c from hv.2).symm.trans hv'.2
  · exact fun c _ => hA.inter (measurableSet_gridCell r c)

theorem sum_volume_rpow_le {d : ℕ} {A : Set (Space d)} (hA : MeasurableSet A) {r : ℝ} (hr : 0 < r)
    (F : Finset (GridIdx d)) {p : ℝ} (hp : 0 ≤ p - 1) :
    ∑ c ∈ F, volume (A ∩ gridIdx r ⁻¹' {c}) ^ p ≤
      volume A * min (volume A) (ENNReal.ofReal (r ^ d)) ^ (p - 1) := by
  calc ∑ c ∈ F, volume (A ∩ gridIdx r ⁻¹' {c}) ^ p
      ≤ ∑ c ∈ F, volume (A ∩ gridIdx r ⁻¹' {c}) *
          min (volume A) (ENNReal.ofReal (r ^ d)) ^ (p - 1) := by
        refine Finset.sum_le_sum fun c _ => ?_
        conv_lhs => rw [show p = 1 + (p - 1) by ring,
          ENNReal.rpow_add_of_nonneg _ _ zero_le_one hp, ENNReal.rpow_one]
        have : volume (A ∩ gridIdx r ⁻¹' {c}) ≤ min (volume A) (ENNReal.ofReal (r ^ d)) :=
          le_min (measure_mono inter_subset_left) (volume_gridCell_le A hr c)
        gcongr
    _ = (∑ c ∈ F, volume (A ∩ gridIdx r ⁻¹' {c})) *
          min (volume A) (ENNReal.ofReal (r ^ d)) ^ (p - 1) := by rw [Finset.sum_mul]
    _ ≤ _ := by
        gcongr
        exact sum_volume_gridCell_le hA r F

/-- The sum over pairs of powers of products of measures. -/
theorem sum_pairs_rpow_le {d k : ℕ} {A : Set (Space d)} (hA : MeasurableSet A) {r : ℝ}
    (hr : 0 < r) {p : ℝ} (hp : 0 ≤ 2 * p - 1) :
    ∑ q ∈ whitneyPairs d k,
        (volume (A ∩ gridIdx r ⁻¹' {q.1}) * volume (A ∩ gridIdx r ⁻¹' {q.2})) ^ p ≤
      (2 * (gridNear d 3).card : ℕ) *
        (volume A * min (volume A) (ENNReal.ofReal (r ^ d)) ^ (2 * p - 1)) := by
  set a : GridIdx d → ℝ≥0∞ := fun c => volume (A ∩ gridIdx r ⁻¹' {c})
  calc ∑ q ∈ whitneyPairs d k, (a q.1 * a q.2) ^ p
      ≤ ∑ q ∈ whitneyPairs d k, (a q.1 ^ (2 * p) + a q.2 ^ (2 * p)) :=
        Finset.sum_le_sum fun q _ => mul_rpow_le_add _ _ (by linarith)
    _ ≤ (gridNear d 3).card * ∑ m ∈ gridBox d (k + 1), a m ^ (2 * p) +
          (gridNear d 3).card * ∑ m ∈ gridBox d (k + 1), a m ^ (2 * p) := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (sum_pairs_fst_le fun m => a m ^ (2 * p))
          (sum_pairs_snd_le fun m => a m ^ (2 * p))
    _ = (2 * (gridNear d 3).card : ℕ) * ∑ m ∈ gridBox d (k + 1), a m ^ (2 * p) := by
        push_cast
        ring
    _ ≤ _ := by
        gcongr
        exact sum_volume_rpow_le hA hr _ hp

/-- The bilinear bound for one pair of separated cubes. -/
theorem pair_bound {d k : ℕ} {ψ : Space d → ℝ} {η q x : ℝ} {C : ℝ≥0}
    (hC : ∀ (p₁ p₂ : Space d) (r : ℝ), 0 < r →
      closedCube p₁ r ⊆ Metric.ball 0 η → closedCube p₂ r ⊆ Metric.ball 0 η →
      (∀ v ∈ closedCube p₁ r, ∀ w ∈ closedCube p₂ r, r ≤ ‖v - w‖) →
      (∀ v ∈ closedCube p₁ r, ∀ w ∈ closedCube p₂ r, ∀ i, |v i - w i| ≤ 4 * r) →
      ∀ (A₁ A₂ : Set (Space d)) (g₁ g₂ : Space d → ℂ), MeasurableSet A₁ → MeasurableSet A₂ →
        A₁ ⊆ closedCube p₁ r → A₂ ⊆ closedCube p₂ r → Measurable g₁ → Measurable g₂ →
        (∀ v, ‖g₁ v‖ ≤ A₁.indicator (fun _ => (1 : ℝ)) v) →
        (∀ v, ‖g₂ v‖ ≤ A₂.indicator (fun _ => (1 : ℝ)) v) →
        eLpNorm (fun z => graphExtension ψ (Metric.closedBall 0 η) g₁ z *
            graphExtension ψ (Metric.closedBall 0 η) g₂ z) (ENNReal.ofReal (q / 2)) volume
          ≤ C * ENNReal.ofReal (r ^ (2 * (d : ℝ) * (1 - ((d : ℝ) + 2) / (d * q) - x))) *
            (volume A₁ * volume A₂) ^ x)
    {A : Set (Space d)} {g : Space d → ℂ} (hA : MeasurableSet A) (hg : Measurable g)
    (hgA : ∀ v, ‖g v‖ ≤ A.indicator (fun _ => (1 : ℝ)) v) {r : ℝ} (hr : 0 < r)
    (hη : d * (r * 2 ^ (k + 1)) < η) {p : GridIdx d × GridIdx d} (hp : p ∈ whitneyPairs d k) :
    eLpNorm (fun z => graphExtension ψ (Metric.closedBall 0 η) (gridPiece g r p.1) z *
        graphExtension ψ (Metric.closedBall 0 η) (gridPiece g r p.2) z)
        (ENNReal.ofReal (q / 2)) volume ≤
      C * ENNReal.ofReal ((r ^ d) ^ (2 * (1 - ((d : ℝ) + 2) / (d * q) - x))) *
        (volume (A ∩ gridIdx r ⁻¹' {p.1}) * volume (A ∩ gridIdx r ⁻¹' {p.2})) ^ x := by
  rw [mem_whitneyPairs] at hp
  have hcell : ∀ m : GridIdx d, A ∩ gridIdx r ⁻¹' {m} ⊆ closedCube (gridCorner r m) r := by
    rintro m v ⟨_, hv⟩
    rw [← show gridIdx r v = m from hv]
    exact mem_closedCube_gridIdx hr v
  have hpow : (r ^ d) ^ (2 * (1 - ((d : ℝ) + 2) / (d * q) - x)) =
      r ^ (2 * (d : ℝ) * (1 - ((d : ℝ) + 2) / (d * q) - x)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    ring
  rw [hpow]
  exact hC _ _ r hr (closedCube_subset_ball hr rfl hη hp.1.1)
    (closedCube_subset_ball hr rfl hη hp.1.2)
    (fun v hv w hw => le_norm_sub_of_not_adj hr hp.2.2 hv hw)
    (fun v hv w hw i => abs_coord_sub_le hr (abs_sub_le_of_parent hp.2.1) hv hw i)
    _ _ _ _ (hA.inter (measurableSet_gridCell r _)) (hA.inter (measurableSet_gridCell r _))
    (hcell _) (hcell _) (measurable_gridPiece hg r _) (measurable_gridPiece hg r _)
    (norm_gridPiece_le hgA r _) (norm_gridPiece_le hgA r _)

/-- The bound for all pairs of separated cubes of side `r`. -/
theorem exists_whitneyPart_le {d : ℕ} {ψ : Space d → ℝ} (hψ : Measurable ψ) {η q x : ℝ}
    (hq : 2 < q) (hq4 : q < 4) (hx : 0 ≤ 2 * x * (q / 2) - 1) (h : BilinearGain ψ η q x) :
    ∃ C : ℝ≥0, ∀ (A : Set (Space d)) (g : Space d → ℂ), MeasurableSet A → volume A < ⊤ →
      Measurable g → (∀ v, ‖g v‖ ≤ A.indicator (fun _ => (1 : ℝ)) v) →
      ∀ (k : ℕ) (r : ℝ), 0 < r → d * (r * 2 ^ (k + 1)) < η →
        eLpNorm (whitneyPart ψ (Metric.closedBall 0 η) g r k) (ENNReal.ofReal (q / 2)) volume ≤
          C * ENNReal.ofReal ((r ^ d) ^ (2 * (1 - ((d : ℝ) + 2) / (d * q) - x)) *
            ((volume A).toReal * min (volume A).toReal (r ^ d) ^ (2 * x * (q / 2) - 1)) ^
              (1 / (q / 2))) := by
  set s : ℝ := q / 2 with hs
  have hs1 : 1 < s := by rw [hs]; linarith
  have hs2 : s < 2 := by rw [hs]; linarith
  have hs0 : 0 < s := by linarith
  have hx0 : 0 ≤ x * s := by nlinarith
  have hx1 : 0 ≤ 2 * (x * s) - 1 := by linarith
  obtain ⟨C₁, hC₁⟩ := block_sum (d := d) hs1 hs2 (gridNear d 20 ×ˢ gridNear d 3).card
  obtain ⟨C₂, hC₂⟩ := h
  refine ⟨C₁ * (C₂ * ((2 * (gridNear d 3).card : ℕ) : ℝ≥0) ^ (1 / s)), ?_⟩
  intro A g hA hAfin hg hgA k r hr hη
  set κ : ℝ := 1 - ((d : ℝ) + 2) / (d * q)
  set R : ℝ := r ^ d with hR
  have hR0 : 0 < R := by positivity
  set M := volume A
  set Y : ℝ≥0∞ := M * min M (ENNReal.ofReal R) ^ (2 * (x * s) - 1) with hY
  have hsupp : ∀ (m : GridIdx d) (v : Space d), gridPiece g r m v ≠ 0 →
      v ∈ closedCube (gridCorner r m) r := by
    intro m v hv
    have hv' : v ∈ gridIdx r ⁻¹' {m} := mem_of_indicator_ne_zero hv
    rw [← show gridIdx r v = m from hv']
    exact mem_closedCube_gridIdx hr v
  have hb : ∀ v, ‖g v‖ ≤ 1 := fun v => (hgA v).trans (indicator_le_self' (by simp) v)
  have h1 := hC₁ (whitneyPairs d k) ψ (Metric.closedBall 0 η) r (fun p => gridCorner r p.1.1)
    (fun p => gridCorner r p.1.2) (fun p => gridPiece g r p.1.1) (fun p => gridPiece g r p.1.2)
    hψ Metric.isClosed_closedBall.measurableSet hr
    (fun p v hv w hw l => abs_coord_sub_le hr
      (abs_sub_le_of_parent (mem_whitneyPairs.1 p.2).2.1) hv hw l)
    (fun p => card_near_le hr p)
    (fun p => ⟨measurable_gridPiece hg r _, measurable_gridPiece hg r _⟩)
    (fun p => ⟨1, fun v => ⟨norm_gridPiece_le_one hb r _ v, norm_gridPiece_le_one hb r _ v⟩⟩)
    (fun p v hv => hsupp _ v hv) (fun p v hv => hsupp _ v hv)
  have hfun : (fun z => ∑ p : whitneyPairs d k,
      graphExtension ψ (Metric.closedBall 0 η) (gridPiece g r p.1.1) z *
        graphExtension ψ (Metric.closedBall 0 η) (gridPiece g r p.1.2) z) =
      whitneyPart ψ (Metric.closedBall 0 η) g r k := by
    funext z
    exact Finset.sum_coe_sort (whitneyPairs d k) fun p =>
      graphExtension ψ (Metric.closedBall 0 η) (gridPiece g r p.1) z *
        graphExtension ψ (Metric.closedBall 0 η) (gridPiece g r p.2) z
  rw [hfun] at h1
  have h2 : ∑ p : whitneyPairs d k, eLpNorm (fun z =>
      graphExtension ψ (Metric.closedBall 0 η) (gridPiece g r p.1.1) z *
        graphExtension ψ (Metric.closedBall 0 η) (gridPiece g r p.1.2) z)
          (ENNReal.ofReal s) volume ^ s ≤
      (C₂ * ENNReal.ofReal (R ^ (2 * (κ - x)))) ^ s * ((2 * (gridNear d 3).card : ℕ) * Y) := by
    calc _ ≤ ∑ p : whitneyPairs d k, (C₂ * ENNReal.ofReal (R ^ (2 * (κ - x)))) ^ s *
          (volume (A ∩ gridIdx r ⁻¹' {p.1.1}) * volume (A ∩ gridIdx r ⁻¹' {p.1.2})) ^ (x * s) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [ENNReal.rpow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ hs0.le]
          exact ENNReal.rpow_le_rpow (pair_bound hC₂ hA hg hgA hr hη p.2) hs0.le
      _ = (C₂ * ENNReal.ofReal (R ^ (2 * (κ - x)))) ^ s * ∑ p ∈ whitneyPairs d k,
          (volume (A ∩ gridIdx r ⁻¹' {p.1}) * volume (A ∩ gridIdx r ⁻¹' {p.2})) ^ (x * s) := by
          rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_coe_sort (whitneyPairs d k) fun p =>
            (volume (A ∩ gridIdx r ⁻¹' {p.1}) * volume (A ∩ gridIdx r ⁻¹' {p.2})) ^ (x * s)
      _ ≤ _ := by
          gcongr
          exact sum_pairs_rpow_le hA hr hx1
  have hYr : Y ^ (1 / s) =
      ENNReal.ofReal ((M.toReal * min M.toReal R ^ (2 * x * s - 1)) ^ (1 / s)) := by
    have hMR : min M (ENNReal.ofReal R) = ENNReal.ofReal (min M.toReal R) := by
      rw [ENNReal.ofReal_min, ENNReal.ofReal_toReal hAfin.ne]
    have hmin : 0 ≤ min M.toReal R := le_min ENNReal.toReal_nonneg hR0.le
    have hMZ : ∀ Z : ℝ≥0∞, M * Z = ENNReal.ofReal M.toReal * Z := fun Z => by
      rw [ENNReal.ofReal_toReal hAfin.ne]
    rw [hY, hMR, ENNReal.ofReal_rpow_of_nonneg hmin hx1, hMZ,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hmin _)) (by positivity), mul_assoc 2 x s]
  refine h1.trans ?_
  calc _ ≤ (C₁ : ℝ≥0∞) * ((C₂ * ENNReal.ofReal (R ^ (2 * (κ - x)))) ^ s *
        ((2 * (gridNear d 3).card : ℕ) * Y)) ^ (1 / s) := by gcongr
    _ = C₁ * (C₂ * ENNReal.ofReal (R ^ (2 * (κ - x))) *
        (((2 * (gridNear d 3).card : ℕ) : ℝ≥0∞) ^ (1 / s) * Y ^ (1 / s))) := by
        have h1s : 0 ≤ 1 / s := by positivity
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1s, ENNReal.mul_rpow_of_nonneg _ _ h1s,
          ← ENNReal.rpow_mul, mul_one_div_cancel hs0.ne', ENNReal.rpow_one]
    _ = _ := by
        have h1s : 0 ≤ 1 / s := by positivity
        rw [hYr, ENNReal.ofReal_mul (by positivity), ENNReal.coe_mul, ENNReal.coe_mul,
          ENNReal.coe_rpow_of_nonneg _ h1s, ENNReal.coe_natCast]
        ring

end ReverseSquareKnapp
