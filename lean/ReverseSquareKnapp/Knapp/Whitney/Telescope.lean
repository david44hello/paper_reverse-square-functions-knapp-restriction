-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Whitney.Grid

/-! # The square of an extension as a sum over pairs of separated cubes -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Finite sums over pairs of cubes -/

theorem sum_adj_succ {d k : ℕ} (e e' : GridIdx d → ℂ)
    (h : ∀ m ∈ gridBox d k, e m = ∑ c ∈ (gridBox d (k + 1)).filter (gridParent · = m), e' c) :
    ∑ p ∈ (gridBox d k ×ˢ gridBox d k).filter (fun p => GridAdj p.1 p.2), e p.1 * e p.2 =
      ∑ p ∈ (gridBox d (k + 1) ×ˢ gridBox d (k + 1)).filter (fun p => GridAdj p.1 p.2),
          e' p.1 * e' p.2 + ∑ p ∈ whitneyPairs d k, e' p.1 * e' p.2 := by
  set X := (gridBox d (k + 1) ×ˢ gridBox d (k + 1)).filter
    fun p => GridAdj (gridParent p.1) (gridParent p.2) with hX
  have h1 : (gridBox d (k + 1) ×ˢ gridBox d (k + 1)).filter (fun p => GridAdj p.1 p.2) =
      X.filter fun p => GridAdj p.1 p.2 := by
    ext p
    simp only [hX, Finset.mem_filter]
    exact ⟨fun hp => ⟨⟨hp.1, hp.2.parent⟩, hp.2⟩, fun hp => ⟨hp.1.1, hp.2⟩⟩
  have h2 : whitneyPairs d k = X.filter fun p => ¬ GridAdj p.1 p.2 := by
    ext p
    simp only [hX, Finset.mem_filter, whitneyPairs, and_assoc]
  rw [h1, h2, Finset.sum_filter_add_sum_filter_not]
  rw [← Finset.sum_fiberwise_of_maps_to (s := X)
    (t := (gridBox d k ×ˢ gridBox d k).filter fun p => GridAdj p.1 p.2)
    (g := fun p => (gridParent p.1, gridParent p.2))]
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_filter, Finset.mem_product] at hq
    rw [h _ hq.1.1, h _ hq.1.2, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [hX, Finset.mem_filter, Finset.mem_product, Prod.ext_iff]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨c, e⟩⟩
      exact ⟨⟨⟨a, c⟩, by rw [b, e]; exact hq.2⟩, b, e⟩
    · rintro ⟨⟨⟨a, c⟩, _⟩, b, e⟩
      exact ⟨⟨a, b⟩, ⟨c, e⟩⟩
  · intro p hp
    rw [hX, Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨gridParent_mem hp.1.1, gridParent_mem hp.1.2⟩,
      hp.2⟩

theorem sum_adj_zero {d : ℕ} (e : GridIdx d → ℂ) :
    ∑ p ∈ (gridBox d 0 ×ˢ gridBox d 0).filter (fun p => GridAdj p.1 p.2), e p.1 * e p.2 =
      (∑ m ∈ gridBox d 0, e m) * ∑ m ∈ gridBox d 0, e m := by
  rw [Finset.filter_true_of_mem, Finset.sum_mul_sum, ← Finset.sum_product']
  intro p hp
  rw [Finset.mem_product] at hp
  exact gridAdj_of_mem_zero hp.1 hp.2

/-! ### Extensions of bounded functions -/

theorem stronglyMeasurable_graphExtension {d : ℕ} {ψ : Space d → ℝ} (hψ : Measurable ψ)
    (D : Set (Space d)) {g : Space d → ℂ} (hg : Measurable g) :
    StronglyMeasurable (graphExtension ψ D g) := by
  unfold graphExtension
  refine StronglyMeasurable.integral_prod_right (ν := volume.restrict D)
    (f := fun (z : Space d × ℝ) v => cexp (I * (⟪z.1, v⟫ + z.2 * ψ v : ℝ)) * g v) ?_
  refine Measurable.stronglyMeasurable ?_
  unfold Function.uncurry
  fun_prop

theorem enorm_graphExtension_le {d : ℕ} {ψ : Space d → ℝ} {D A : Set (Space d)}
    {g : Space d → ℂ} (hA : MeasurableSet A)
    (hg : ∀ v, ‖g v‖ ≤ A.indicator (fun _ => (1 : ℝ)) v) (z : Space d × ℝ) :
    ‖graphExtension ψ D g z‖ₑ ≤ volume A := by
  unfold graphExtension
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc ∫⁻ v in D, ‖cexp (I * (⟪z.1, v⟫ + z.2 * ψ v : ℝ)) * g v‖ₑ
      ≤ ∫⁻ v in D, A.indicator (fun _ => (1 : ℝ≥0∞)) v := by
        refine lintegral_mono fun v => ?_
        rw [enorm_mul, mul_comm I, ← ofReal_norm, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one,
          one_mul, ← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal (hg v)).trans ?_
        by_cases hv : v ∈ A <;> simp [hv]
    _ = volume.restrict D A := by rw [lintegral_indicator hA]; simp
    _ ≤ volume A := Measure.restrict_apply_le _ _

theorem graphExtension_sum {d : ℕ} {ι : Type*} {ψ : Space d → ℝ} (hψ : Measurable ψ)
    {D : Set (Space d)} (F : Finset ι) {f : ι → Space d → ℂ}
    (hf : ∀ i ∈ F, IntegrableOn (f i) D) (z : Space d × ℝ) :
    graphExtension ψ D (fun v => ∑ i ∈ F, f i v) z = ∑ i ∈ F, graphExtension ψ D (f i) z := by
  unfold graphExtension
  simp_rw [Finset.mul_sum]
  refine integral_finsetSum F fun i hi => ?_
  refine (hf i hi).bdd_mul (c := 1) ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    fun_prop
  · refine Eventually.of_forall fun v => ?_
    rw [mul_comm I, Complex.norm_exp_ofReal_mul_I]

/-! ### Pieces of a function on the cubes of a grid -/

/-- The restriction of `g` to the grid cube of side `r` with index `m`. -/
noncomputable def gridPiece {d : ℕ} (g : Space d → ℂ) (r : ℝ) (m : GridIdx d) : Space d → ℂ :=
  (gridIdx r ⁻¹' {m}).indicator g

theorem gridPiece_apply {d : ℕ} (g : Space d → ℂ) (r : ℝ) (m : GridIdx d) (v : Space d) :
    gridPiece g r m v = if gridIdx r v = m then g v else 0 := by
  unfold gridPiece
  by_cases hv : gridIdx r v = m
  · rw [ite_eq_left hv, indicator_of_mem (show v ∈ gridIdx r ⁻¹' {m} from hv)]
  · rw [ite_eq_right hv, indicator_of_notMem (show v ∉ gridIdx r ⁻¹' {m} from hv)]

theorem measurableSet_gridCell {d : ℕ} (r : ℝ) (m : GridIdx d) :
    MeasurableSet (gridIdx r ⁻¹' {m}) :=
  measurable_gridIdx r (measurableSet_singleton m)

theorem measurable_gridPiece {d : ℕ} {g : Space d → ℂ} (hg : Measurable g) (r : ℝ)
    (m : GridIdx d) : Measurable (gridPiece g r m) :=
  hg.indicator (measurableSet_gridCell r m)

theorem norm_gridPiece_le {d : ℕ} {g : Space d → ℂ} {A : Set (Space d)}
    (hg : ∀ v, ‖g v‖ ≤ A.indicator (fun _ => (1 : ℝ)) v) (r : ℝ) (m : GridIdx d) (v : Space d) :
    ‖gridPiece g r m v‖ ≤ (A ∩ gridIdx r ⁻¹' {m}).indicator (fun _ => (1 : ℝ)) v := by
  unfold gridPiece
  by_cases hv : v ∈ gridIdx r ⁻¹' {m}
  · rw [indicator_of_mem hv]
    refine (hg v).trans (le_of_eq ?_)
    by_cases hA : v ∈ A
    · rw [indicator_of_mem hA, indicator_of_mem (mem_inter hA hv)]
    · rw [indicator_of_notMem hA, indicator_of_notMem fun h => hA h.1]
  · rw [indicator_of_notMem hv, norm_zero]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

theorem sum_gridPiece {d : ℕ} (g : Space d → ℂ) (r : ℝ) (F : Finset (GridIdx d)) (v : Space d) :
    ∑ c ∈ F, gridPiece g r c v = if gridIdx r v ∈ F then g v else 0 := by
  simp only [gridPiece_apply]
  exact Finset.sum_ite_eq F (gridIdx r v) fun _ => g v

theorem gridPiece_eq_sum {d k : ℕ} {g : Space d → ℂ} {r : ℝ}
    (hg : ∀ v, g v ≠ 0 → gridIdx (r / 2) v ∈ gridBox d (k + 1)) (m : GridIdx d) (v : Space d) :
    gridPiece g r m v =
      ∑ c ∈ (gridBox d (k + 1)).filter (gridParent · = m), gridPiece g (r / 2) c v := by
  rw [sum_gridPiece]
  by_cases hv : g v = 0
  · simp [gridPiece_apply, hv]
  · simp only [gridPiece_apply, Finset.mem_filter, gridIdx_parent, hg v hv, true_and]

theorem integrableOn_of_bounded {d : ℕ} {g : Space d → ℂ} {D : Set (Space d)}
    (hD : volume D < ⊤) (hg : Measurable g) (hb : ∀ v, ‖g v‖ ≤ 1) : IntegrableOn g D :=
  Measure.integrableOn_of_bounded hD.ne hg.aestronglyMeasurable (Eventually.of_forall hb)

theorem norm_gridPiece_le_one {d : ℕ} {g : Space d → ℂ} (hb : ∀ v, ‖g v‖ ≤ 1) (r : ℝ)
    (m : GridIdx d) (v : Space d) : ‖gridPiece g r m v‖ ≤ 1 :=
  (norm_indicator_le_norm_self g v).trans (hb v)

/-! ### The expansion of the square -/

/-- The part of the square of the extension from pairs of separated cubes of side `r`. -/
noncomputable def whitneyPart {d : ℕ} (ψ : Space d → ℝ) (D : Set (Space d)) (g : Space d → ℂ)
    (r : ℝ) (k : ℕ) (z : Space d × ℝ) : ℂ :=
  ∑ p ∈ whitneyPairs d k,
    graphExtension ψ D (gridPiece g r p.1) z * graphExtension ψ D (gridPiece g r p.2) z

/-- The remaining part, from pairs of adjacent cubes of side `r`. -/
noncomputable def adjacentPart {d : ℕ} (ψ : Space d → ℝ) (D : Set (Space d)) (g : Space d → ℂ)
    (r : ℝ) (k : ℕ) (z : Space d × ℝ) : ℂ :=
  ∑ p ∈ (gridBox d k ×ˢ gridBox d k).filter (fun p => GridAdj p.1 p.2),
    graphExtension ψ D (gridPiece g r p.1) z * graphExtension ψ D (gridPiece g r p.2) z

theorem adjacentPart_succ {d k : ℕ} {ψ : Space d → ℝ} (hψ : Measurable ψ) {D : Set (Space d)}
    (hD : volume D < ⊤) {g : Space d → ℂ} (hg : Measurable g) (hb : ∀ v, ‖g v‖ ≤ 1) {r : ℝ}
    (hsupp : ∀ v, g v ≠ 0 → gridIdx (r / 2) v ∈ gridBox d (k + 1)) (z : Space d × ℝ) :
    adjacentPart ψ D g r k z =
      adjacentPart ψ D g (r / 2) (k + 1) z + whitneyPart ψ D g (r / 2) k z := by
  refine sum_adj_succ (fun m => graphExtension ψ D (gridPiece g r m) z)
    (fun m => graphExtension ψ D (gridPiece g (r / 2) m) z) fun m _ => ?_
  rw [← graphExtension_sum hψ _ (fun i _ => integrableOn_of_bounded hD (measurable_gridPiece hg _ i)
    (norm_gridPiece_le_one hb _ i))]
  congr 1
  funext v
  exact gridPiece_eq_sum hsupp m v

theorem adjacentPart_zero {d : ℕ} {ψ : Space d → ℝ} (hψ : Measurable ψ) {D : Set (Space d)}
    (hD : volume D < ⊤) {g : Space d → ℂ} (hg : Measurable g) (hb : ∀ v, ‖g v‖ ≤ 1) {r : ℝ}
    (hsupp : ∀ v, g v ≠ 0 → gridIdx r v ∈ gridBox d 0) (z : Space d × ℝ) :
    adjacentPart ψ D g r 0 z = graphExtension ψ D g z * graphExtension ψ D g z := by
  have h : ∑ m ∈ gridBox d 0, graphExtension ψ D (gridPiece g r m) z = graphExtension ψ D g z := by
    rw [← graphExtension_sum hψ _ (fun i _ => integrableOn_of_bounded hD
      (measurable_gridPiece hg _ i) (norm_gridPiece_le_one hb _ i))]
    congr 1
    funext v
    rw [sum_gridPiece]
    by_cases hv : g v = 0
    · simp [hv]
    · rw [ite_eq_left (hsupp v hv)]
  unfold adjacentPart
  rw [sum_adj_zero (fun m => graphExtension ψ D (gridPiece g r m) z), h]

theorem mul_self_eq_sum {d : ℕ} {ψ : Space d → ℝ} (hψ : Measurable ψ) {D : Set (Space d)}
    (hD : volume D < ⊤) {g : Space d → ℂ} (hg : Measurable g) (hb : ∀ v, ‖g v‖ ≤ 1) {ρ : ℝ}
    (hsupp : ∀ (k : ℕ) (v), g v ≠ 0 → gridIdx (ρ * 2⁻¹ ^ k) v ∈ gridBox d k) (z : Space d × ℝ)
    (N : ℕ) :
    graphExtension ψ D g z * graphExtension ψ D g z =
      ∑ k ∈ Finset.range N, whitneyPart ψ D g (ρ * 2⁻¹ ^ (k + 1)) k z +
        adjacentPart ψ D g (ρ * 2⁻¹ ^ N) N z := by
  have hstep : ∀ k : ℕ, ρ * 2⁻¹ ^ (k + 1) = ρ * 2⁻¹ ^ k / 2 := fun k => by rw [pow_succ]; ring
  induction N with
  | zero => simpa using (adjacentPart_zero hψ hD hg hb (by simpa using hsupp 0) z).symm
  | succ N ih =>
    rw [ih, Finset.sum_range_succ, adjacentPart_succ hψ hD hg hb
      (fun v hv => hstep N ▸ hsupp (N + 1) v hv) z, ← hstep]
    ring

theorem norm_graphExtension_gridPiece_le {d : ℕ} {ψ : Space d → ℝ} {D : Set (Space d)}
    {g : Space d → ℂ} (hb : ∀ v, ‖g v‖ ≤ 1) {r : ℝ} (hr : 0 < r) (m : GridIdx d)
    (z : Space d × ℝ) : ‖graphExtension ψ D (gridPiece g r m) z‖ ≤ r ^ d := by
  have h := enorm_graphExtension_le (ψ := ψ) (D := D) (MeasurableSet.univ.inter
    (measurableSet_gridCell r m)) (norm_gridPiece_le (A := univ) (by simpa using hb) r m) z
  have h2 : volume (univ ∩ gridIdx r ⁻¹' {m}) ≤ ENNReal.ofReal (r ^ d) := by
    refine (measure_mono ?_).trans (volume_closedCube_le (gridCorner r m) hr.le)
    rintro v ⟨_, hv⟩
    rw [← show gridIdx r v = m from hv]
    exact mem_closedCube_gridIdx hr v
  have h3 := h.trans h2
  rw [← ofReal_norm] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3

theorem tendsto_adjacentPart {d : ℕ} (hd : 1 ≤ d) {ψ : Space d → ℝ} {D : Set (Space d)}
    {g : Space d → ℂ} (hb : ∀ v, ‖g v‖ ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) (z : Space d × ℝ) :
    Tendsto (fun N => adjacentPart ψ D g (ρ * 2⁻¹ ^ N) N z) atTop (𝓝 0) := by
  have hbound : ∀ N : ℕ, ‖adjacentPart ψ D g (ρ * 2⁻¹ ^ N) N z‖ ≤
      ((2 * ρ ^ 2) ^ d * (gridNear d 1).card) * ((2⁻¹ : ℝ) ^ d) ^ N := by
    intro N
    have hr : 0 < ρ * 2⁻¹ ^ N := by positivity
    calc ‖adjacentPart ψ D g (ρ * 2⁻¹ ^ N) N z‖
        ≤ ∑ p ∈ (gridBox d N ×ˢ gridBox d N).filter (fun p => GridAdj p.1 p.2),
            (ρ * 2⁻¹ ^ N) ^ d * (ρ * 2⁻¹ ^ N) ^ d := by
          refine norm_sum_le_of_le _ fun p _ => ?_
          rw [norm_mul]
          exact mul_le_mul (norm_graphExtension_gridPiece_le hb hr _ z)
            (norm_graphExtension_gridPiece_le hb hr _ z) (norm_nonneg _) (by positivity)
      _ ≤ ((2 * 2 ^ N) ^ d * (gridNear d 1).card : ℕ) *
            ((ρ * 2⁻¹ ^ N) ^ d * (ρ * 2⁻¹ ^ N) ^ d) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have := @card_adj_le d N
          gcongr
      _ = ((2 * ρ ^ 2) ^ d * (gridNear d 1).card) * ((2⁻¹ : ℝ) ^ d) ^ N := by
          push_cast
          have : (2 : ℝ) ^ N * 2⁻¹ ^ N = 1 := by rw [← mul_pow]; norm_num
          calc _ = (gridNear d 1).card * (2 * ρ ^ 2 * (2 ^ N * 2⁻¹ ^ N) * 2⁻¹ ^ N) ^ d := by
                rw [mul_pow (2 * ρ ^ 2 * ((2 : ℝ) ^ N * 2⁻¹ ^ N)) (2⁻¹ ^ N) d]
                simp only [mul_pow, sq]
                ring
            _ = _ := by
                rw [this, mul_one, mul_pow, ← pow_mul, ← pow_mul, mul_comm N d]
                ring
  refine squeeze_zero_norm hbound ?_
  have : Tendsto (fun N : ℕ => ((2⁻¹ : ℝ) ^ d) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  simpa using this.const_mul ((2 * ρ ^ 2) ^ d * ((gridNear d 1).card : ℝ))

theorem tendsto_whitney_sum {d : ℕ} (hd : 1 ≤ d) {ψ : Space d → ℝ} (hψ : Measurable ψ)
    {D : Set (Space d)} (hD : volume D < ⊤) {g : Space d → ℂ} (hg : Measurable g)
    (hb : ∀ v, ‖g v‖ ≤ 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hsupp : ∀ (k : ℕ) (v), g v ≠ 0 → gridIdx (ρ * 2⁻¹ ^ k) v ∈ gridBox d k) (z : Space d × ℝ) :
    Tendsto (fun N => ∑ k ∈ Finset.range N, whitneyPart ψ D g (ρ * 2⁻¹ ^ (k + 1)) k z) atTop
      (𝓝 (graphExtension ψ D g z * graphExtension ψ D g z)) := by
  have h : (fun N => ∑ k ∈ Finset.range N, whitneyPart ψ D g (ρ * 2⁻¹ ^ (k + 1)) k z) =
      fun N => graphExtension ψ D g z * graphExtension ψ D g z -
        adjacentPart ψ D g (ρ * 2⁻¹ ^ N) N z := by
    funext N
    rw [mul_self_eq_sum hψ hD hg hb hsupp z N]
    ring
  rw [h]
  simpa using (tendsto_adjacentPart hd hb hρ z).const_sub _

theorem measurable_whitneyPart {d : ℕ} {ψ : Space d → ℝ} (hψ : Measurable ψ) (D : Set (Space d))
    {g : Space d → ℂ} (hg : Measurable g) (r : ℝ) (k : ℕ) :
    Measurable (whitneyPart ψ D g r k) := by
  unfold whitneyPart
  refine Finset.measurable_fun_sum _ fun p _ => ?_
  exact (stronglyMeasurable_graphExtension hψ D (measurable_gridPiece hg r p.1)).measurable.mul
    (stronglyMeasurable_graphExtension hψ D (measurable_gridPiece hg r p.2)).measurable

end ReverseSquareKnapp
