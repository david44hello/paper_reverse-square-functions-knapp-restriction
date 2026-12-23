-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Slots
public import ReverseSquareKnapp.Energy.Chart
public import ReverseSquareKnapp.Square.FreeFromPeriodic.Weight

/-! # Periodic functions on the torus with period lattice `O(ℓ ℤⁿ)` -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {n : ℕ}

/-- `F` has the period lattice `O(ℓ ℤⁿ)`. -/
def LatticePeriodic {β : Type*} (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) (F : Space n → β) : Prop :=
  ∀ x k, F (x + latticeVec O ℓ k) = F x

/-! ### The lattice and its cell -/

theorem mem_torusCell_iff {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} {x : Space n} :
    x ∈ torusCell O ℓ ↔ ∀ i, O.symm x i ∈ Ico 0 ℓ := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · exact fun h => ⟨O.symm x, h, by simp⟩

theorem torusCell_eq_preimage (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) :
    torusCell O ℓ = O.symm ⁻¹' FreePer.cell n ℓ :=
  Set.ext fun _ => mem_torusCell_iff

theorem measurableSet_torusCell (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) :
    MeasurableSet (torusCell O ℓ) := by
  rw [torusCell_eq_preimage]
  exact O.symm.continuous.measurable (FreePer.measurableSet_cell ℓ)

theorem norm_le_of_mem_torusCell {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {x : Space n}
    (hx : x ∈ torusCell O ℓ) : ‖x‖ ≤ √n * ℓ := by
  rw [torusCell_eq_preimage] at hx
  have h := FreePer.norm_le_of_mem_cell hx
  rwa [O.symm.norm_map, abs_of_nonneg hℓ] at h

theorem latticeVec_add (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) (k l : Fin n → ℤ) :
    latticeVec O ℓ (k + l) = latticeVec O ℓ k + latticeVec O ℓ l := by
  rw [latticeVec, latticeVec, latticeVec, ← map_add]
  congr 1
  ext i
  simp [mul_add]

/-- The period lattice as a subgroup. -/
noncomputable def periodLattice (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) : AddSubgroup (Space n) :=
  (AddMonoidHom.mk' (latticeVec O ℓ) (latticeVec_add O ℓ)).range

instance (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) : Countable (periodLattice O ℓ) :=
  (Set.countable_range (latticeVec O ℓ)).to_subtype

theorem existsUnique_add_mem_torusCell (O : Space n ≃ₗᵢ[ℝ] Space n) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (x : Space n) : ∃! g : periodLattice O ℓ, (g : Space n) + x ∈ torusCell O ℓ := by
  have key : ∀ k : Fin n → ℤ, latticeVec O ℓ k + x ∈ torusCell O ℓ ↔
      ∀ i, k i = -⌊O.symm x i / ℓ⌋ := by
    intro k
    rw [mem_torusCell_iff]
    refine forall_congr' fun i => ?_
    have h1 : O.symm (latticeVec O ℓ k + x) i = ℓ * k i + O.symm x i := by
      rw [map_add, latticeVec, O.symm_apply_apply]
      rfl
    rw [h1, mem_Ico, eq_neg_iff_add_eq_zero, add_comm (k i), ← eq_neg_iff_add_eq_zero,
      Int.floor_eq_iff, le_div_iff₀ hℓ, div_lt_iff₀ hℓ]
    push_cast
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> nlinarith
  refine ⟨⟨latticeVec O ℓ fun i => -⌊O.symm x i / ℓ⌋, _, rfl⟩, (key _).2 fun _ => rfl, ?_⟩
  rintro ⟨_, k, rfl⟩ hk
  have h2 : k = fun i => -⌊O.symm x i / ℓ⌋ := funext ((key k).1 hk)
  exact Subtype.ext (by rw [← h2]; rfl)

/-- Every translate of the cell is a fundamental domain. -/
theorem isAddFundamentalDomain_torusCell (O : Space n ≃ₗᵢ[ℝ] Space n) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (y : Space n) :
    IsAddFundamentalDomain (periodLattice O ℓ) {x | x + y ∈ torusCell O ℓ} volume := by
  refine IsAddFundamentalDomain.mk' ?_ fun x => ?_
  · exact ((measurable_id.add_const y) (measurableSet_torusCell O ℓ)).nullMeasurableSet
  · have h := existsUnique_add_mem_torusCell O hℓ (x + y)
    simpa only [mem_ofPred_eq, AddSubgroup.vadd_def, vadd_eq_add, add_assoc] using h

theorem setIntegral_torusCell_add_general {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} (hℓ : 0 < ℓ) {F : Space n → E}
    (hF : LatticePeriodic O ℓ F) (y : Space n) :
    ∫ x in torusCell O ℓ, F (x + y) = ∫ x in torusCell O ℓ, F x := by
  have h1 : torusCell O ℓ = (fun x => x + y) ⁻¹' {x | x + -y ∈ torusCell O ℓ} := by
    ext x
    simp
  have h2 : ∫ x in torusCell O ℓ, F (x + y) = ∫ x in {x | x + -y ∈ torusCell O ℓ}, F x := by
    conv_lhs => rw [h1]
    exact (measurePreserving_add_right volume y).setIntegral_preimage_emb
      (measurableEmbedding_addRight y) F _
  have h3 := isAddFundamentalDomain_torusCell O hℓ 0
  simp only [add_zero, ofPred_mem_eq] at h3
  rw [h2]
  refine (isAddFundamentalDomain_torusCell O hℓ (-y)).setIntegral_eq h3 ?_
  rintro ⟨_, k, rfl⟩ x
  rw [AddSubgroup.vadd_def, vadd_eq_add, add_comm]
  exact hF x k

/-! ### Characters -/

theorem inner_latticeVec_torusFrequency {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {ξ : Space n} (hξ : ξ ∈ torusFrequencies O ℓ) (k : Fin n → ℤ) :
    ∃ N : ℤ, ⟪latticeVec O ℓ k, ξ⟫ = N * (2 * Real.pi) := by
  obtain ⟨m, rfl⟩ := hξ
  refine ⟨∑ i, k i * m i, ?_⟩
  rw [latticeVec, O.inner_map_map, PiLp.inner_apply]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  field_simp

theorem latticePeriodic_character {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} (hℓ : 0 < ℓ) {ξ : Space n}
    (hξ : ξ ∈ torusFrequencies O ℓ) :
    LatticePeriodic O ℓ fun x => cexp (I * (⟪x, ξ⟫ : ℝ)) := by
  intro x k
  obtain ⟨N, hN⟩ := inner_latticeVec_torusFrequency hℓ hξ k
  simp only [inner_add_left, hN]
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨N, by push_cast; ring⟩

theorem latticePeriodic_trigSum {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {Λ : Finset (Space n)} (hΛ : ∀ ξ ∈ Λ, ξ ∈ torusFrequencies O ℓ) (a : Space n → ℂ) :
    LatticePeriodic O ℓ (trigSum Λ a) := fun x k =>
  Finset.sum_congr rfl fun ξ hξ => congrArg (a ξ * ·) (latticePeriodic_character hℓ (hΛ ξ hξ) x k)

theorem volume_torusCell (O : Space n ≃ₗᵢ[ℝ] Space n) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    volume (torusCell O ℓ) = ENNReal.ofReal (ℓ ^ n) := by
  have h1 : FreePer.cell n ℓ = WithLp.ofLp ⁻¹' (pi univ fun _ : Fin n => Ico 0 ℓ) := by
    ext x
    simp [FreePer.cell]
  rw [torusCell_eq_preimage, O.symm.measurePreserving.measure_preimage
    (FreePer.measurableSet_cell ℓ).nullMeasurableSet, h1,
    (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp [ENNReal.ofReal_pow hℓ.le]

/-- The cell has volume `ℓⁿ`, is measurable and is bounded. -/
theorem torusCell_basic (O : Space n ≃ₗᵢ[ℝ] Space n) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    volume (torusCell O ℓ) = ENNReal.ofReal (ℓ ^ n) ∧ MeasurableSet (torusCell O ℓ) ∧
      ∀ x ∈ torusCell O ℓ, ‖x‖ ≤ √n * ℓ :=
  ⟨volume_torusCell O hℓ, measurableSet_torusCell O ℓ, fun _ => norm_le_of_mem_torusCell hℓ.le⟩

/-- Integrals over a period are invariant under translations. -/
theorem setIntegral_torusCell_add {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {F : Space n → ℝ} (hF : LatticePeriodic O ℓ F) (y : Space n) :
    ∫ x in torusCell O ℓ, F (x + y) = ∫ x in torusCell O ℓ, F x :=
  setIntegral_torusCell_add_general hℓ hF y

theorem integrableOn_torusCell {E : Type*} [NormedAddCommGroup E] (O : Space n ≃ₗᵢ[ℝ] Space n)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {F : Space n → E} (hF : Continuous F) :
    IntegrableOn F (torusCell O ℓ) :=
  (hF.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space n) (√n * ℓ))).mono_set
    fun x hx => by simpa using norm_le_of_mem_torusCell hℓ.le hx

/-- A character with a nonzero frequency has mean zero. -/
theorem integral_character_eq_zero {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} (hℓ : 0 < ℓ) {η : Space n}
    (hη : LatticePeriodic O ℓ fun x => cexp (I * (⟪x, η⟫ : ℝ))) (h0 : η ≠ 0) :
    ∫ x in torusCell O ℓ, cexp (I * (⟪x, η⟫ : ℝ)) = 0 := by
  have h1 := setIntegral_torusCell_add_general hℓ hη ((Real.pi / ‖η‖ ^ 2) • η)
  have hn : ‖η‖ ^ 2 ≠ 0 := by positivity
  have h2 : ∀ x : Space n, cexp (I * (⟪x + (Real.pi / ‖η‖ ^ 2) • η, η⟫ : ℝ)) =
      -cexp (I * (⟪x, η⟫ : ℝ)) := by
    intro x
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hn,
      Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm I (Real.pi : ℂ), Complex.exp_pi_mul_I,
      mul_neg_one]
  simp only [h2, integral_neg] at h1
  exact self_eq_neg.1 h1.symm

theorem continuous_trigSum (Λ : Finset (Space n)) (a : Space n → ℂ) : Continuous (trigSum Λ a) := by
  unfold trigSum
  fun_prop

/-- Parseval for trigonometric polynomials. -/
theorem integral_norm_sq_trigSum (O : Space n ≃ₗᵢ[ℝ] Space n) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {Λ : Finset (Space n)} (hΛ : ∀ ξ ∈ Λ, ξ ∈ torusFrequencies O ℓ) (a : Space n → ℂ) :
    ∫ x in torusCell O ℓ, ‖trigSum Λ a x‖ ^ 2 = ℓ ^ n * ∑ ξ ∈ Λ, ‖a ξ‖ ^ 2 := by
  have hvol : (volume.restrict (torusCell O ℓ)).real univ = ℓ ^ n := by
    rw [measureReal_restrict_apply_univ, measureReal_def, volume_torusCell O hℓ,
      ENNReal.toReal_ofReal (by positivity)]
  have h1 : ∀ x, ((‖trigSum Λ a x‖ ^ 2 : ℝ) : ℂ) =
      ∑ ξ ∈ Λ, ∑ θ ∈ Λ, a ξ * star (a θ) * cexp (I * (⟪x, ξ - θ⟫ : ℝ)) := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, trigSum, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun θ _ => ?_
    have h2 : cexp (I * (⟪x, ξ - θ⟫ : ℝ)) =
        cexp (I * (⟪x, ξ⟫ : ℝ)) * (starRingEnd ℂ) (cexp (I * (⟪x, θ⟫ : ℝ))) := by
      rw [← Complex.exp_conj, ← Complex.exp_add, inner_sub_right]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
    rw [h2, map_mul]
    change _ = a ξ * (starRingEnd ℂ) (a θ) * _
    ring
  have h3 : ∀ ξ ∈ Λ, ∀ θ ∈ Λ, ∫ x in torusCell O ℓ,
      a ξ * star (a θ) * cexp (I * (⟪x, ξ - θ⟫ : ℝ)) =
        if ξ = θ then ((ℓ ^ n * ‖a ξ‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro ξ hξ θ hθ
    rw [integral_const_mul]
    split_ifs with h
    · subst h
      have h4 : a ξ * star (a ξ) = ((‖a ξ‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq]
        exact Complex.mul_conj _
      simp only [sub_self, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        integral_const, hvol, h4]
      rw [Complex.real_smul]
      push_cast
      ring
    · rw [integral_character_eq_zero hℓ ?_ (sub_ne_zero.2 h), mul_zero]
      intro x k
      have h5 := latticePeriodic_character hℓ (hΛ ξ hξ) x k
      have h6 := latticePeriodic_character hℓ (hΛ θ hθ) x k
      have h7 : ∀ y : Space n, cexp (I * (⟪y, ξ - θ⟫ : ℝ)) =
          cexp (I * (⟪y, ξ⟫ : ℝ)) / cexp (I * (⟪y, θ⟫ : ℝ)) := by
        intro y
        rw [← Complex.exp_sub, inner_sub_right]
        congr 1
        push_cast
        ring
      simp only at h5 h6
      simp only [h7, h5, h6]
  have hint : ∀ ξ θ : Space n, Integrable (fun x : Space n =>
      a ξ * star (a θ) * cexp (I * (⟪x, ξ - θ⟫ : ℝ))) (volume.restrict (torusCell O ℓ)) :=
    fun ξ θ => integrableOn_torusCell O hℓ (by fun_prop)
  have h8 : ((∫ x in torusCell O ℓ, ‖trigSum Λ a x‖ ^ 2 : ℝ) : ℂ) =
      ((ℓ ^ n * ∑ ξ ∈ Λ, ‖a ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [h1]
    rw [integral_finsetSum _ fun ξ _ => integrable_finsetSum _ fun θ _ => hint ξ θ]
    have h9 : ∀ ξ ∈ Λ, ∫ x in torusCell O ℓ,
        ∑ θ ∈ Λ, a ξ * star (a θ) * cexp (I * (⟪x, ξ - θ⟫ : ℝ)) =
          ((ℓ ^ n * ‖a ξ‖ ^ 2 : ℝ) : ℂ) := by
      intro ξ hξ
      rw [integral_finsetSum _ fun θ _ => hint ξ θ, Finset.sum_congr rfl (h3 ξ hξ),
        Finset.sum_ite_eq, ite_eq_left hξ]
    rw [Finset.sum_congr rfl h9, ← Complex.ofReal_sum, Finset.mul_sum]
  exact_mod_cast h8

/-! ### Counting -/

/-- The number of `ϱ`-separated points in a ball. -/
theorem exists_card_separated_le (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (y : Fin m → Space n)
    (s : Finset (Fin m)) (y₀ : Space n) (ϱ R : ℝ), 0 < ϱ → 0 ≤ R →
    (∀ i j, i ≠ j → ϱ ≤ ‖y i - y j‖) → (∀ i ∈ s, ‖y i - y₀‖ ≤ R) →
    (s.card : ℝ) ≤ C * (1 + R / ϱ) ^ n := by
  refine ⟨2 ^ n, by positivity, fun m y s y₀ ϱ R hϱ hR hsep hs => ?_⟩
  set v : ℝ≥0∞ := volume (Metric.ball (0 : Space n) 1) with hv
  have hv0 : v ≠ 0 := (Metric.measure_ball_pos volume _ one_pos).ne'
  have hvt : v ≠ ⊤ := measure_ball_lt_top.ne
  have hball : ∀ (x : Space n) {r : ℝ}, 0 < r → volume (Metric.ball x r) = ENNReal.ofReal (r ^ n) * v := by
    intro x r hr
    rw [Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin]
  have hdisj : (s : Set (Fin m)).PairwiseDisjoint fun i => Metric.ball (y i) (ϱ / 2) := by
    intro i _ j _ hij
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm]
    linarith [hsep i j hij]
  have hsub : ⋃ i ∈ s, Metric.ball (y i) (ϱ / 2) ⊆ Metric.ball y₀ (R + ϱ / 2) := by
    refine iUnion₂_subset fun i hi => Metric.ball_subset_ball' ?_
    rw [dist_eq_norm]
    linarith [hs i hi]
  have h1 := measure_mono (μ := (volume : Measure (Space n))) hsub
  rw [measure_biUnion_finset hdisj fun i _ => measurableSet_ball, hball _ (by positivity),
    Finset.sum_congr rfl fun i _ => hball (y i) (half_pos hϱ), Finset.sum_const, nsmul_eq_mul,
    ← mul_assoc, ENNReal.mul_le_mul_iff_left hv0 hvt, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 : (s.card : ℝ) ≤ (R + ϱ / 2) ^ n / (ϱ / 2) ^ n := (le_div_iff₀ (by positivity)).2 h1
  refine h2.trans ?_
  rw [← div_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  rw [div_le_iff₀ (by positivity)]
  have h3 : 2 * (1 + R / ϱ) * (ϱ / 2) = ϱ + R := by field_simp
  rw [h3]
  linarith

theorem separated_torusFrequencies {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} (hℓ : 0 < ℓ) {ξ θ : Space n}
    (hξ : ξ ∈ torusFrequencies O ℓ) (hθ : θ ∈ torusFrequencies O ℓ) (h : ξ ≠ θ) :
    2 * Real.pi / ℓ ≤ ‖ξ - θ‖ := by
  obtain ⟨k, rfl⟩ := hξ
  obtain ⟨l, rfl⟩ := hθ
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ l i := by
    by_contra hc
    push Not at hc
    exact h (by rw [funext hc])
  rw [← map_sub, O.norm_map]
  refine le_trans ?_ (PiLp.norm_apply_le (p := 2) _ i)
  have h1 : (1 : ℝ) ≤ |(k i : ℝ) - l i| := by
    have h2 : (1 : ℤ) ≤ |k i - l i| := Int.one_le_abs (sub_ne_zero.2 hi)
    exact_mod_cast h2
  have h3 : ((WithLp.toLp 2 fun i => 2 * Real.pi * k i / ℓ) -
      WithLp.toLp 2 fun i => 2 * Real.pi * l i / ℓ : Space n) i =
        2 * Real.pi / ℓ * ((k i : ℝ) - l i) := by
    simp only [PiLp.sub_apply]
    ring
  rw [h3, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact le_mul_of_one_le_right (by positivity) h1

/-- The number of torus frequencies in a ball. -/
theorem exists_card_le (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ ϱ : ℝ)
    (Λ : Finset (Space n)), 0 < ℓ → 0 ≤ ϱ →
    (∀ ξ ∈ Λ, ξ ∈ torusFrequencies O ℓ ∧ ‖ξ‖ ≤ ϱ) → (Λ.card : ℝ) ≤ C * (1 + ℓ * ϱ) ^ n := by
  obtain ⟨C, hC, H⟩ := exists_card_separated_le n
  refine ⟨C, hC, fun O ℓ ϱ Λ hℓ hϱ hΛ => ?_⟩
  have h1 := H Λ.card (fun i => (Λ.equivFin.symm i : Space n)) Finset.univ 0 (2 * Real.pi / ℓ) ϱ
    (by positivity) hϱ (fun i j hij => separated_torusFrequencies hℓ
      (hΛ _ (Λ.equivFin.symm i).2).1 (hΛ _ (Λ.equivFin.symm j).2).1 fun h =>
        hij (Λ.equivFin.symm.injective (Subtype.ext h)))
    fun i _ => by simpa using (hΛ _ (Λ.equivFin.symm i).2).2
  rw [Finset.card_univ, Fintype.card_fin] at h1
  refine h1.trans ?_
  have h2 : ϱ / (2 * Real.pi / ℓ) ≤ ℓ * ϱ := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : ℓ * ϱ * (2 * Real.pi / ℓ) = ϱ * (2 * Real.pi) := by field_simp
    rw [h3]
    nlinarith [Real.pi_gt_three]
  gcongr

end ReverseSquareKnapp
