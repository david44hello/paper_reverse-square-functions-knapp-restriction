-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Proofs.Prelude

/-! # The integral of a derivative of a periodic function over a cell of its lattice

The cell is `{x | L x ∈ [0, ℓ)ⁿ}` for a linear map `L`, and the lattice consists of vectors `v k` with
`L (v k) = ℓ k`. Directions in the kernel of `L` are allowed: there the function has bounded support. -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The cell of the coordinates `L`, translated by `w`. -/
def linCell (L : E →L[ℝ] (Fin n → ℝ)) (ℓ : ℝ) (w : E) : Set E :=
  {x | ∀ i, L (x - w) i ∈ Ico 0 ℓ}

/-- Every point has exactly one lattice translate in the cell. -/
lemma existsUnique_lattice_linCell (L : E →L[ℝ] (Fin n → ℝ)) (v : (Fin n → ℤ) →+ E) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hv : ∀ k i, L (v k) i = ℓ * k i) (w x : E) :
    ∃! p : v.range, (p : E) + x ∈ linCell L ℓ w := by
  have key : ∀ i, ∃! k : ℤ, L (x - w) i + k • ℓ ∈ Ico (0 : ℝ) (0 + ℓ) := fun i =>
    existsUnique_add_zsmul_mem_Ico hℓ _ 0
  choose k hk hku using key
  have hmem : ∀ j : Fin n → ℤ, v j + x ∈ linCell L ℓ w ↔
      ∀ i, L (x - w) i + j i • ℓ ∈ Ico (0 : ℝ) (0 + ℓ) := by
    intro j
    refine forall_congr' fun i => ?_
    have : L (v j + x - w) i = L (x - w) i + j i • ℓ := by
      rw [add_sub_assoc, map_add, Pi.add_apply, hv, zsmul_eq_mul]
      ring
    rw [this, zero_add]
  refine ⟨⟨v k, k, rfl⟩, (hmem k).2 hk, ?_⟩
  rintro ⟨_, j, rfl⟩ hj
  have : j = k := funext fun i => hku i _ ((hmem j).1 hj i)
  subst this
  rfl

variable [MeasurableSpace E] [BorelSpace E]

lemma measurableSet_linCell (L : E →L[ℝ] (Fin n → ℝ)) (ℓ : ℝ) (w : E) :
    MeasurableSet (linCell L ℓ w) := by
  have h : linCell L ℓ w = ⋂ i, (fun x => L (x - w) i) ⁻¹' Ico 0 ℓ := by
    ext x; simp [linCell]
  rw [h]
  refine MeasurableSet.iInter fun i => ?_
  have hc : Continuous fun x => L (x - w) i := by fun_prop
  exact hc.measurable measurableSet_Ico

lemma isAddFundamentalDomain_linCell (μ : Measure E) (L : E →L[ℝ] (Fin n → ℝ))
    (v : (Fin n → ℤ) →+ E) {ℓ : ℝ} (hℓ : 0 < ℓ) (hv : ∀ k i, L (v k) i = ℓ * k i) (w : E) :
    IsAddFundamentalDomain v.range (linCell L ℓ w) μ := by
  exact IsAddFundamentalDomain.mk' (measurableSet_linCell L ℓ w).nullMeasurableSet
    fun x => existsUnique_lattice_linCell L v hℓ hv w x

/-- Integrals over the cell are invariant under translations. -/
lemma setIntegral_linCell_add (μ : Measure E) [μ.IsAddLeftInvariant] (L : E →L[ℝ] (Fin n → ℝ))
    (v : (Fin n → ℤ) →+ E) {ℓ : ℝ} (hℓ : 0 < ℓ) (hv : ∀ k i, L (v k) i = ℓ * k i) {g : E → ℝ}
    (hper : ∀ x k, g (x + v k) = g x) (w : E) :
    ∫ x in linCell L ℓ 0, g (x + w) ∂μ = ∫ x in linCell L ℓ 0, g x ∂μ := by
  have hmp : MeasurePreserving (fun x : E => x + w) μ μ := by
    simpa [add_comm] using measurePreserving_add_left μ w
  have h1 := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight w) g (linCell L ℓ w)
  have h2 : (fun x : E => x + w) ⁻¹' linCell L ℓ w = linCell L ℓ 0 := by
    ext x; simp [linCell]
  rw [h2] at h1
  rw [h1]
  have : Countable v.range := (Set.countable_range v).to_subtype
  refine (isAddFundamentalDomain_linCell μ L v hℓ hv w).setIntegral_eq
    (isAddFundamentalDomain_linCell μ L v hℓ hv 0) ?_
  rintro ⟨_, k, rfl⟩ x
  change g (v k + x) = g x
  rw [add_comm, hper]

/-- The integral of a partial derivative over the cell vanishes, and the derivative is integrable. -/
lemma integral_fderiv_linCell [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (L : E →L[ℝ] (Fin n → ℝ)) (v : (Fin n → ℤ) →+ E) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hv : ∀ k i, L (v k) i = ℓ * k i) {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hper : ∀ x k, g (x + v k) = g x)
    (hsupp : ∀ M : ℝ, ∃ R : ℝ, ∀ x, g x ≠ 0 → ‖L x‖ ≤ M → ‖x‖ ≤ R) (e : E) :
    IntegrableOn (fun x => fderiv ℝ g x e) (linCell L ℓ 0) μ ∧
      ∫ x in linCell L ℓ 0, fderiv ℝ g x e ∂μ = 0 := by
  obtain ⟨R, hR⟩ := hsupp (ℓ + ‖L e‖ + 1)
  have hcell : ∀ x ∈ linCell L ℓ 0, ‖L x‖ ≤ ℓ := by
    intro x hx
    refine (pi_norm_le_iff_of_nonneg hℓ.le).2 fun i => ?_
    have := hx i
    rw [sub_zero] at this
    rw [Real.norm_of_nonneg this.1]
    exact this.2.le
  -- away from a ball the function vanishes near the points `x + t e`
  have hzero : ∀ x ∈ linCell L ℓ 0, ∀ t : ℝ, |t| ≤ 1 → R + ‖e‖ < ‖x‖ →
      g (x + t • e) = 0 ∧ fderiv ℝ g (x + t • e) = 0 := by
    intro x hx t ht hxR
    have hte : ‖t • e‖ ≤ ‖e‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [norm_nonneg e]
    have hy : ∀ᶠ y in 𝓝 (x + t • e), g y = 0 := by
      have h1 : R < ‖x + t • e‖ := by
        have := norm_sub_le (x + t • e) (t • e)
        rw [add_sub_cancel_right] at this
        linarith
      have h2 : ‖L (x + t • e)‖ < ℓ + ‖L e‖ + 1 := by
        rw [map_add, map_smul]
        refine (norm_add_le _ _).trans_lt ?_
        have : ‖t • L e‖ ≤ ‖L e‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          nlinarith [norm_nonneg (L e)]
        linarith [hcell x hx]
      have h3 : ∀ᶠ y in 𝓝 (x + t • e), R < ‖y‖ := continuousAt_id.norm.eventually_const_lt h1
      have h4 : ∀ᶠ y in 𝓝 (x + t • e), ‖L y‖ < ℓ + ‖L e‖ + 1 :=
        L.continuous.continuousAt.norm.eventually_lt_const h2
      filter_upwards [h3, h4] with y hy1 hy2
      by_contra hne
      exact absurd (hR y hne hy2.le) (not_le.2 hy1)
    refine ⟨hy.self_of_nhds, ?_⟩
    have : g =ᶠ[𝓝 (x + t • e)] fun _ => 0 := hy
    rw [this.fderiv_eq]
    simp
  have hdc : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) (R + ‖e‖ + ‖e‖)).exists_bound_of_continuousOn
    (f := fun x => fderiv ℝ g x e) (by fun_prop)
  obtain ⟨M', hM'⟩ := (isCompact_closedBall (0 : E) (R + ‖e‖)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  set B : Set E := Metric.closedBall (0 : E) (R + ‖e‖) with hB
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hBint : ∀ c : ℝ, Integrable (B.indicator fun _ => c) (μ.restrict (linCell L ℓ 0)) := by
    intro c
    refine (integrable_indicator_iff hBm).2 ?_
    refine integrableOn_const ?_
    refine ne_top_of_le_ne_top
      ((isCompact_closedBall (0 : E) (R + ‖e‖)).measure_lt_top (μ := μ)).ne ?_
    exact Measure.restrict_apply_le _ _
  have hmem : ∀ᵐ x ∂μ.restrict (linCell L ℓ 0), x ∈ linCell L ℓ 0 :=
    ae_restrict_mem (measurableSet_linCell L ℓ 0)
  have hF_int : Integrable (fun x => g (x + (0 : ℝ) • e)) (μ.restrict (linCell L ℓ 0)) := by
    refine (hBint M').mono' (by fun_prop) ?_
    filter_upwards [hmem] with x hx
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB, zero_smul, add_zero]
      exact hM' x hxB
    · rw [indicator_of_notMem hxB, (hzero x hx 0 (by simp) ?_).1, norm_zero]
      simpa [hB] using hxB
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict (linCell L ℓ 0))
    (F := fun (t : ℝ) x => g (x + t • e)) (F' := fun (t : ℝ) x => fderiv ℝ g (x + t • e) e)
    (x₀ := (0 : ℝ)) (s := Metric.closedBall (0 : ℝ) 1) (bound := B.indicator fun _ => M)
    (Metric.closedBall_mem_nhds _ one_pos)
    (Eventually.of_forall fun t => by
      have : Continuous fun x => g (x + t • e) := hg.continuous.comp (by fun_prop)
      exact this.aestronglyMeasurable) hF_int
    (by
      have : Continuous fun x => fderiv ℝ g (x + (0 : ℝ) • e) e := by fun_prop
      exact this.aestronglyMeasurable)
    (by
      filter_upwards [hmem] with x hx t ht
      have ht1 : |t| ≤ 1 := by simpa using ht
      by_cases hxB : x ∈ B
      · rw [indicator_of_mem hxB]
        refine hM _ ?_
        rw [mem_closedBall_zero_iff]
        refine (norm_add_le _ _).trans (add_le_add (by simpa [hB] using hxB) ?_)
        rw [norm_smul, Real.norm_eq_abs]
        nlinarith [norm_nonneg e]
      · rw [indicator_of_notMem hxB, (hzero x hx t ht1 ?_).2]
        · simp
        · simpa [hB] using hxB)
    (hBint M)
    (by
      refine Eventually.of_forall fun x t _ => ?_
      have h1 : HasDerivAt (fun t : ℝ => x + t • e) e t := by
        simpa using ((hasDerivAt_id t).smul_const e).const_add x
      exact ((hg.differentiable one_ne_zero) (x + t • e)).hasFDerivAt.comp_hasDerivAt t h1)
  have hconst : (fun t : ℝ => ∫ x in linCell L ℓ 0, g (x + t • e) ∂μ) =
      fun _ => ∫ x in linCell L ℓ 0, g x ∂μ :=
    funext fun t => setIntegral_linCell_add μ L v hℓ hv hper (t • e)
  simp only [zero_smul, add_zero] at hder
  refine ⟨hder.1, ?_⟩
  have h2 := hder.2
  rw [hconst] at h2
  exact h2.unique (hasDerivAt_const _ _)

end ReverseSquareKnapp
