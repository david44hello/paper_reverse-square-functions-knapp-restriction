-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.Basic

/-! # Cells of a cubic lattice, tiling, and a polynomial weight -/

@[expose] public section

namespace ReverseSquareKnapp.FreePer

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {n : ℕ}

/-- The point `L k` of the lattice `L ℤⁿ`. -/
noncomputable def lat (L : ℝ) (k : Fin n → ℤ) : Space n := WithLp.toLp 2 fun i => L * k i

/-- The cube `[0, L)ⁿ`. -/
def cell (n : ℕ) (L : ℝ) : Set (Space n) := {x | ∀ i, x i ∈ Ico 0 L}

@[simp] theorem lat_apply (L : ℝ) (k : Fin n → ℤ) (i : Fin n) : lat L k i = L * k i := rfl

@[simp] theorem lat_zero (L : ℝ) : lat L (0 : Fin n → ℤ) = 0 := by
  ext i
  simp

theorem lat_neg (L : ℝ) (k : Fin n → ℤ) : lat L (-k) = -lat L k := by
  ext i
  simp

theorem torusCell_refl (L : ℝ) :
    torusCell (LinearIsometryEquiv.refl ℝ (Space n)) L = cell n L := by
  simp [torusCell, cell]

theorem measurableSet_cell (L : ℝ) : MeasurableSet (cell n L) := by
  have h1 : cell n L = ⋂ i, (fun x : Space n => x i) ⁻¹' Ico 0 L := by
    ext x
    simp [cell]
  rw [h1]
  exact MeasurableSet.iInter fun i => (by fun_prop : Measurable fun x : Space n => x i)
    measurableSet_Ico

theorem norm_le_of_mem_cell {L : ℝ} {x : Space n} (hx : x ∈ cell n L) : ‖x‖ ≤ √n * |L| := by
  rw [EuclideanSpace.norm_eq]
  calc √(∑ i, ‖x i‖ ^ 2) ≤ √(∑ _i : Fin n, |L| ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
        have h1 := hx i
        gcongr
        rw [Real.norm_eq_abs, abs_of_nonneg h1.1]
        exact h1.2.le.trans (le_abs_self L)
    _ = √n * |L| := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (abs_nonneg L)]

theorem volume_cell_lt_top (L : ℝ) : volume (cell n L) < ⊤ := by
  refine (measure_mono (t := Metric.closedBall (0 : Space n) (√n * |L|)) fun x hx => ?_).trans_lt
    (isCompact_closedBall _ _).measure_lt_top
  simpa using norm_le_of_mem_cell hx

theorem volume_cell_pos {L : ℝ} (hL : 0 < L) : 0 < volume (cell n L) := by
  have hopen : IsOpen {x : Space n | ∀ i, x i ∈ Ioo 0 L} := by
    have h1 : {x : Space n | ∀ i, x i ∈ Ioo 0 L} = ⋂ i, (fun x : Space n => x i) ⁻¹' Ioo 0 L := by
      ext x
      simp
    rw [h1]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)
  refine (hopen.measure_pos volume ⟨WithLp.toLp 2 fun _ => L / 2, fun i => ?_⟩).trans_le
    (measure_mono fun x hx i => Ioo_subset_Ico_self (hx i))
  exact ⟨half_pos hL, half_lt_self hL⟩

theorem iUnion_cell {L : ℝ} (hL : 0 < L) :
    ⋃ k : Fin n → ℤ, (fun x => x - lat L k) ⁻¹' cell n L = univ := by
  rw [eq_univ_iff_forall]
  intro x
  refine mem_iUnion.2 ⟨fun i => ⌊x i / L⌋, fun i => ?_⟩
  have h2 := Int.floor_le (x i / L)
  have h3 := Int.lt_floor_add_one (x i / L)
  rw [le_div_iff₀ hL] at h2
  rw [div_lt_iff₀ hL] at h3
  simp only [PiLp.sub_apply, lat_apply, mem_Ico]
  constructor <;> linarith

theorem disjoint_cell {L : ℝ} (hL : 0 < L) : Pairwise (Function.onFun Disjoint
    fun k : Fin n → ℤ => (fun x => x - lat L k) ⁻¹' cell n L) := by
  intro k l hkl
  refine Set.disjoint_left.2 fun x hx hy => hkl ?_
  ext i
  have h2 := hx i
  have h3 := hy i
  simp only [PiLp.sub_apply, lat_apply, mem_Ico] at h2 h3
  have h4 : L * ((k i : ℝ) - l i) < L * 1 := by linarith
  have h5 : L * ((l i : ℝ) - k i) < L * 1 := by linarith
  have h6 := lt_of_mul_lt_mul_left h4 hL.le
  have h7 := lt_of_mul_lt_mul_left h5 hL.le
  have h8 : k i - l i < 1 := by exact_mod_cast h6
  have h9 : l i - k i < 1 := by exact_mod_cast h7
  omega

/-- Space is tiled by the translates of the cube `[0, L)ⁿ` by the lattice `L ℤⁿ`. -/
theorem tsum_lintegral_cell {L : ℝ} (hL : 0 < L) (F : Space n → ℝ≥0∞) :
    ∑' k : Fin n → ℤ, ∫⁻ x in cell n L, F (x + lat L k) = ∫⁻ x, F x := by
  have h1 : ∀ k : Fin n → ℤ, ∫⁻ x in cell n L, F (x + lat L k) =
      ∫⁻ x in (fun x => x - lat L k) ⁻¹' cell n L, F x := by
    intro k
    rw [← (measurePreserving_add_right (volume : Measure (Space n))
      (lat L k)).setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _) F, ← preimage_comp]
    congr 2
    ext x
    simp
  simp_rw [h1]
  have h2 : ∀ k : Fin n → ℤ, MeasurableSet ((fun x => x - lat L k) ⁻¹' cell n L) :=
    fun k => (measurable_id.sub_const _) (measurableSet_cell L)
  rw [← lintegral_iUnion h2 (disjoint_cell hL), iUnion_cell hL, Measure.restrict_univ]

/-! ### The weight -/

/-- The weight `(1 + |x|)^{-(n+1)}`. -/
noncomputable def wtr (x : Space n) : ℝ := ((1 + ‖x‖) ^ (n + 1))⁻¹

/-- The weight as an extended nonnegative number. -/
noncomputable def wt (x : Space n) : ℝ≥0∞ := ENNReal.ofReal (wtr x)

theorem wtr_pos (x : Space n) : 0 < wtr x := by
  unfold wtr
  positivity

theorem wtr_le_one (x : Space n) : wtr x ≤ 1 := by
  refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
  linarith [norm_nonneg x]

@[simp] theorem wtr_neg (x : Space n) : wtr (-x) = wtr x := by simp [wtr]

@[simp] theorem wt_neg (x : Space n) : wt (-x) = wt x := by simp [wt]

theorem continuous_wtr : Continuous (wtr (n := n)) := by
  unfold wtr
  refine Continuous.inv₀ (by fun_prop) fun x => ?_
  positivity

theorem measurable_wt : Measurable (wt (n := n)) :=
  ENNReal.measurable_ofReal.comp continuous_wtr.measurable

theorem wt_ne_top (x : Space n) : wt x ≠ ⊤ := ENNReal.ofReal_ne_top

/-- Moving the argument by a bounded vector changes the weight by a bounded factor. -/
theorem wtr_le_mul (x y : Space n) : wtr x ≤ (1 + ‖y‖) ^ (n + 1) * wtr (x + y) := by
  unfold wtr
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have h1 := norm_add_le x y
  nlinarith [norm_nonneg x, norm_nonneg y, mul_nonneg (norm_nonneg x) (norm_nonneg y)]

theorem one_le_mul_wtr {x : Space n} {R : ℝ} (hx : ‖x‖ ≤ R) :
    1 ≤ (1 + R) ^ (n + 1) * wtr x := by
  unfold wtr
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
  gcongr

theorem lintegral_wt_lt_top : ∫⁻ x : Space n, wt x < ⊤ := by
  have h1 := finite_integral_one_add_norm (E := Space n) (μ := volume) (r := (n : ℝ) + 1)
    (by simp)
  refine (lintegral_congr fun x => ?_).trans_lt h1
  have h2 : (0 : ℝ) < 1 + ‖x‖ := by positivity
  simp only [wt, wtr]
  rw [Real.rpow_neg h2.le]
  norm_cast

theorem integrable_wtr : Integrable (wtr (n := n)) := by
  refine ⟨continuous_wtr.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine (lintegral_congr fun x => ?_).trans_lt lintegral_wt_lt_top
  rw [wt, Real.enorm_of_nonneg (wtr_pos x).le]

/-- Lattice sums of the weight are bounded. -/
theorem exists_tsum_wt_le {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ≥0, ∀ x : Space n, ∑' k : Fin n → ℤ, wt (x + lat L k) ≤ C := by
  set r : ℝ := √n * |L| with hr
  set c : ℝ≥0∞ := ENNReal.ofReal ((1 + r) ^ (n + 1)) with hc
  have hv0 := (volume_cell_pos (n := n) hL).ne'
  have hvt := (volume_cell_lt_top (n := n) L).ne
  have hfin : c * (∫⁻ x : Space n, wt x) / volume (cell n L) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top lintegral_wt_lt_top.ne) hv0
  refine ⟨(c * (∫⁻ x : Space n, wt x) / volume (cell n L)).toNNReal, fun x => ?_⟩
  rw [ENNReal.coe_toNNReal hfin, ENNReal.le_div_iff_mul_le (Or.inl hv0) (Or.inl hvt),
    ← ENNReal.tsum_mul_right]
  calc ∑' k : Fin n → ℤ, wt (x + lat L k) * volume (cell n L)
      = ∑' k : Fin n → ℤ, ∫⁻ _ in cell n L, wt (x + lat L k) := by simp
    _ ≤ ∑' k : Fin n → ℤ, ∫⁻ s in cell n L, c * wt (x + (s + lat L k)) := by
        refine ENNReal.tsum_le_tsum fun k =>
          setLIntegral_mono' (measurableSet_cell L) fun s hs => ?_
        rw [hc, wt, wt, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((wtr_le_mul _ s).trans ?_)
        rw [show x + lat L k + s = x + (s + lat L k) by abel]
        have := norm_le_of_mem_cell hs
        have := (wtr_pos (x + (s + lat L k))).le
        gcongr
    _ = ∫⁻ s, c * wt (x + s) := tsum_lintegral_cell hL fun s => c * wt (x + s)
    _ = c * ∫⁻ x : Space n, wt x := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left_eq_self]

/-- Summing weighted integrals over lattice translates. -/
theorem exists_tsum_lintegral_wt_le {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ≥0, ∀ F : Space n → ℝ≥0∞, Measurable F →
      ∑' k : Fin n → ℤ, ∫⁻ y, wt y * F (y + lat L k) ≤ C * ∫⁻ y, F y := by
  obtain ⟨C, hC⟩ := exists_tsum_wt_le (n := n) hL
  refine ⟨C, fun F hF => ?_⟩
  have h1 : ∀ k : Fin n → ℤ, ∫⁻ y, wt y * F (y + lat L k) = ∫⁻ y, wt (y + lat L (-k)) * F y := by
    intro k
    rw [← lintegral_add_right_eq_self (fun y => wt (y + lat L (-k)) * F y) (lat L k)]
    refine lintegral_congr fun y => ?_
    rw [lat_neg, add_neg_cancel_right]
  simp_rw [h1]
  have h2 : ∀ k : Fin n → ℤ, AEMeasurable (fun y => wt (y + lat L (-k)) * F y) volume :=
    fun k => ((measurable_wt.comp (measurable_id.add_const _)).mul hF).aemeasurable
  rw [← lintegral_tsum h2, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun y => ?_
  rw [ENNReal.tsum_mul_right]
  gcongr
  exact ((Equiv.neg (Fin n → ℤ)).tsum_eq fun k => wt (y + lat L k)).trans_le (hC y)

/-- The tiling identity on a product with a second factor. -/
theorem tsum_lintegral_cell_prod {L : ℝ} (hL : 0 < L) (ν : Measure ℝ) [SFinite ν]
    (F : Space n × ℝ → ℝ≥0∞) :
    ∑' k : Fin n → ℤ, ∫⁻ z, F (z.1 + lat L k, z.2) ∂((volume.restrict (cell n L)).prod ν) =
      ∫⁻ z, F z ∂((volume : Measure (Space n)).prod ν) := by
  have hres : (volume.restrict (cell n L)).prod ν =
      ((volume : Measure (Space n)).prod ν).restrict (cell n L ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hemb : ∀ k : Fin n → ℤ, MeasurableEmbedding
      (Prod.map (fun x : Space n => x + lat L k) (id : ℝ → ℝ)) := fun k =>
    (measurableEmbedding_addRight _).prodMap MeasurableEmbedding.id
  have hmp : ∀ k : Fin n → ℤ, MeasurePreserving
      (Prod.map (fun x : Space n => x + lat L k) (id : ℝ → ℝ)) (volume.prod ν)
        (volume.prod ν) := fun k =>
    (measurePreserving_add_right (volume : Measure (Space n)) (lat L k)).prod
      (MeasurePreserving.id ν)
  have h1 : ∀ k : Fin n → ℤ,
      ∫⁻ z, F (z.1 + lat L k, z.2) ∂((volume.restrict (cell n L)).prod ν) =
      ∫⁻ z in ((fun x => x - lat L k) ⁻¹' cell n L) ×ˢ univ, F z ∂(volume.prod ν) := by
    intro k
    rw [hres, ← (hmp k).setLIntegral_comp_preimage_emb (hemb k) F]
    congr 2
    ext z
    simp
  simp_rw [h1]
  have h0 := iUnion_cell (n := n) hL
  rw [← lintegral_iUnion, ← iUnion_prod_const, h0, univ_prod_univ, Measure.restrict_univ]
  · exact fun k => ((measurable_id.sub_const _) (measurableSet_cell L)).prod MeasurableSet.univ
  · exact fun k l hkl => (disjoint_cell hL hkl).set_prod_left _ _

/-! ### Hölder's inequality with a weight -/

theorem lintegral_weight_rpow_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : ℝ}
    (hp : 1 < p) {w F : α → ℝ≥0∞} (hw : Measurable w) (hF : Measurable F) :
    (∫⁻ x, w x * F x ∂μ) ^ p ≤ (∫⁻ x, w x ∂μ) ^ (p - 1) * ∫⁻ x, w x * F x ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hq := Real.HolderConjugate.conjExponent hp
  set q := p.conjExponent with hqdef
  have hq0 : 0 < q := hq.symm.pos
  have h1 : ∀ x, w x * F x = w x ^ (1 / q) * (w x ^ (1 / p) * F x) := by
    intro x
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    have h2 : 1 / q + 1 / p = 1 := by
      have := hq.inv_add_inv_eq_one
      rw [one_div, one_div, add_comm]
      exact this
    rw [h2, ENNReal.rpow_one]
  have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq.symm (hw.pow_const (1 / q)).aemeasurable
    ((hw.pow_const (1 / p)).mul hF).aemeasurable
  simp only [Pi.mul_apply, ← h1] at h3
  have h4 : ∀ x, (w x ^ (1 / q)) ^ q = w x := by
    intro x
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]
  have h5 : ∀ x, (w x ^ (1 / p) * F x) ^ p = w x * F x ^ p := by
    intro x
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div,
      inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
  simp only [h4, h5] at h3
  refine (ENNReal.rpow_le_rpow h3 hp0.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  have h6 : 1 / q * p = p - 1 := by
    have := hq.sub_one_mul_conj
    rw [one_div, inv_mul_eq_div, div_eq_iff hq0.ne', this]
  rw [h6, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]

theorem tsum_weight_rpow_le {ι : Type*} [Countable ι] {p : ℝ} (hp : 1 < p) (w F : ι → ℝ≥0∞) :
    (∑' i, w i * F i) ^ p ≤ (∑' i, w i) ^ (p - 1) * ∑' i, w i * F i ^ p := by
  let : MeasurableSpace ι := ⊤
  have : DiscreteMeasurableSpace ι := ⟨fun _ => trivial⟩
  have h1 := lintegral_weight_rpow_le (Measure.count : Measure ι) hp (w := w) (F := F)
    (measurable_of_countable _) (measurable_of_countable _)
  simpa only [lintegral_count] using h1

end ReverseSquareKnapp.FreePer
