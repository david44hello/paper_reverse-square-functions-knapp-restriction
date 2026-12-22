-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Basic

/-! # Products of extensions are reproduced by frequency projections -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

theorem norm_cexp_I_mul (x : ℝ) : ‖cexp (I * x)‖ = 1 := by
  rw [mul_comm]
  exact norm_exp_ofReal_mul_I x

theorem closedCube_subset_closedBall {d : ℕ} (p : Space d) {r : ℝ} (hr : 0 ≤ r) :
    closedCube p r ⊆ Metric.closedBall p (√d * r) := by
  intro v hv
  rw [mem_closedBall_iff_norm, EuclideanSpace.norm_eq]
  calc √(∑ l, ‖(v - p) l‖ ^ 2) ≤ √(∑ _l : Fin d, r ^ 2) := by
        gcongr with l
        have h := hv l
        change |v l - p l| ≤ r
        rw [abs_le]
        constructor <;> linarith [h.1, h.2]
    _ = √d * r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hr]

/-- Bounded measurable functions supported in a cube are integrable. -/
theorem integrable_of_cube {d : ℕ} {g : Space d → ℂ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ v, ‖g v‖ ≤ B) {p : Space d} {r : ℝ} (hr : 0 ≤ r)
    (hs : ∀ v, g v ≠ 0 → v ∈ closedCube p r) : Integrable g := by
  have hsub : Function.support g ⊆ Metric.closedBall p (√d * r) := fun v hv =>
    closedCube_subset_closedBall p hr (hs v hv)
  rw [← integrableOn_iff_integrable_of_support_subset hsub]
  exact Measure.integrableOn_of_bounded (M := B) measure_closedBall_lt_top.ne
    hg.aestronglyMeasurable (Eventually.of_forall hB)

theorem measurable_graphExtension {d : ℕ} {ψ : Space d → ℝ} (hψ : Measurable ψ)
    (D : Set (Space d)) {g : Space d → ℂ} (hg : Measurable g) :
    Measurable (graphExtension ψ D g) := by
  have h : Measurable (Function.uncurry fun (x : Space d × ℝ) (v : Space d) =>
      cexp (I * (⟪x.1, v⟫ + x.2 * ψ v : ℝ)) * g v) := by
    have h1 : Measurable fun p : (Space d × ℝ) × Space d => (⟪p.1.1, p.2⟫ : ℝ) :=
      (by fun_prop : Continuous fun p : (Space d × ℝ) × Space d => (⟪p.1.1, p.2⟫ : ℝ)).measurable
    have h2 : Measurable fun p : (Space d × ℝ) × Space d => p.1.2 * ψ p.2 := by fun_prop
    have h3 := (measurable_ofReal.comp (h1.add h2)).const_mul I
    exact (Complex.measurable_exp.comp h3).mul (hg.comp measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right (ν := volume.restrict D)).measurable

theorem norm_graphExtension_le {d : ℕ} (ψ : Space d → ℝ) (D : Set (Space d)) {g : Space d → ℂ}
    (hg : Integrable g) (z : Space d × ℝ) :
    ‖graphExtension ψ D g z‖ ≤ ∫ v in D, ‖g v‖ := by
  apply norm_integral_le_of_norm_le hg.norm.restrict
  filter_upwards with v
  rw [norm_mul, norm_cexp_I_mul, one_mul]

/-- A kernel whose Fourier transform is one on the horizontal frequencies of a product of two
extensions reproduces this product. -/
theorem integral_kernel_mul_product {d : ℕ} {ψ : Space d → ℝ} (hψ : Measurable ψ)
    (D : Set (Space d)) {g h : Space d → ℂ} (hg : Integrable g) (hh : Integrable h)
    {k : Space d → ℂ} (hk : Integrable k) {S : Set (Space d)}
    (h1 : ∀ η ∈ S, ∫ y, cexp (-(I * (⟪y, η⟫ : ℝ))) * k y = 1)
    (hS : ∀ v w, g v ≠ 0 → h w ≠ 0 → v + w ∈ S) (x : Space d) (t : ℝ) :
    ∫ y, k y * (graphExtension ψ D g (x - y, t) * graphExtension ψ D h (x - y, t)) =
      graphExtension ψ D g (x, t) * graphExtension ψ D h (x, t) := by
  set ν : Measure (Space d × Space d) := (volume.restrict D).prod (volume.restrict D) with hν
  set H : Space d × Space d → ℂ := fun p =>
    cexp (I * (t * ψ p.1 + t * ψ p.2 : ℝ)) * (g p.1 * h p.2) with hH
  have hprod : ∀ x : Space d, graphExtension ψ D g (x, t) * graphExtension ψ D h (x, t) =
      ∫ p, cexp (I * (⟪x, p.1 + p.2⟫ : ℝ)) * H p ∂ν := by
    intro x
    unfold graphExtension
    rw [← integral_prod_mul]
    congr 1
    ext p
    simp only [hH]
    have : cexp (I * (⟪x, p.1⟫ + t * ψ p.1 : ℝ)) * cexp (I * (⟪x, p.2⟫ + t * ψ p.2 : ℝ)) =
        cexp (I * (⟪x, p.1 + p.2⟫ : ℝ)) * cexp (I * (t * ψ p.1 + t * ψ p.2 : ℝ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, inner_add_right]
      congr 1
      push_cast
      ring
    calc _ = (cexp (I * (⟪x, p.1⟫ + t * ψ p.1 : ℝ)) * cexp (I * (⟪x, p.2⟫ + t * ψ p.2 : ℝ))) *
          (g p.1 * h p.2) := by ring
      _ = _ := by rw [this]; ring
  have hHi : Integrable H ν := by
    refine (hg.restrict.mul_prod hh.restrict).bdd_mul (c := 1) ?_ ?_
    · have hm : Measurable fun p : Space d × Space d => (t * ψ p.1 + t * ψ p.2 : ℝ) := by fun_prop
      exact (Complex.measurable_exp.comp
        ((measurable_ofReal.comp hm).const_mul I)).aestronglyMeasurable
    · exact Eventually.of_forall fun p => (norm_cexp_I_mul _).le
  have hint : Integrable (Function.uncurry fun (y : Space d) (p : Space d × Space d) =>
      k y * (cexp (I * (⟪x - y, p.1 + p.2⟫ : ℝ)) * H p)) (volume.prod ν) := by
    have h0 : Integrable (fun q : Space d × (Space d × Space d) =>
        cexp (I * (⟪x - q.1, q.2.1 + q.2.2⟫ : ℝ)) * (k q.1 * H q.2)) (volume.prod ν) := by
      refine (hk.mul_prod hHi).bdd_mul (c := 1) ?_ ?_
      · refine Continuous.aestronglyMeasurable ?_
        have : Continuous fun q : Space d × (Space d × Space d) =>
          (⟪x - q.1, q.2.1 + q.2.2⟫ : ℝ) := by fun_prop
        fun_prop
      · exact Eventually.of_forall fun p => (norm_cexp_I_mul _).le
    refine h0.congr (Eventually.of_forall fun q => ?_)
    simp only [Function.uncurry]
    ring
  simp_rw [hprod, ← integral_const_mul]
  rw [integral_integral_swap hint]
  congr 1
  ext p
  by_cases hp : g p.1 * h p.2 = 0
  · simp [hH, hp]
  have hmem := hS p.1 p.2 (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)
  have hexp : ∀ y : Space d, k y * (cexp (I * (⟪x - y, p.1 + p.2⟫ : ℝ)) * H p) =
      (cexp (I * (⟪x, p.1 + p.2⟫ : ℝ)) * H p) * (cexp (-(I * (⟪y, p.1 + p.2⟫ : ℝ))) * k y) := by
    intro y
    have : cexp (I * (⟪x - y, p.1 + p.2⟫ : ℝ)) =
        cexp (I * (⟪x, p.1 + p.2⟫ : ℝ)) * cexp (-(I * (⟪y, p.1 + p.2⟫ : ℝ))) := by
      rw [← Complex.exp_add, inner_sub_left]
      congr 1
      push_cast
      ring
    rw [this]
    ring
  simp_rw [hexp]
  rw [integral_const_mul, h1 _ hmem, mul_one]

end ReverseSquareKnapp
