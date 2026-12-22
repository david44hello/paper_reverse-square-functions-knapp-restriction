-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Basic

/-! # Change of variables for graph extensions under parabolic rescaling -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

variable {d : ℕ}

/-- Data supported in the domain of integration can be extended by zero. -/
theorem graphExtension_eq_univ {ψ : Space d → ℝ} {D : Set (Space d)} {g : Space d → ℂ}
    (h : ∀ v, v ∉ D → g v = 0) (X : Space d × ℝ) :
    graphExtension ψ D g X = graphExtension ψ univ g X := by
  rw [graphExtension, graphExtension, Measure.restrict_univ]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => by rw [h v hv, mul_zero]

/-- The affine change of variables in physical space. -/
noncomputable def physMap (a : Space d) (R : ℝ) (X : Space d × ℝ) : Space d × ℝ :=
  (R • (X.1 + X.2 • a), R ^ 2 * X.2)

theorem graphExtension_rescale (ψ : Space d → ℝ) (z : Space d) {R : ℝ} (hR : 0 < R)
    (g : Space d → ℂ) (X : Space d × ℝ) :
    graphExtension ψ univ g X = (R ^ d : ℝ) * (cexp (I * (⟪X.1, z⟫ + X.2 * ψ z : ℝ)) *
      graphExtension (rescaledPhase ψ z R) univ (fun u => g (z + R • u))
        (physMap (gradient ψ z) R X)) := by
  obtain ⟨x, t⟩ := X
  have hRd : (R : ℝ) ^ d ≠ 0 := by positivity
  simp only [graphExtension, Measure.restrict_univ, physMap]
  set f : Space d → ℂ := fun v => cexp (I * (⟪x, v⟫ + t * ψ v : ℝ)) * g v with hf
  have h1 : ∫ v, f v = (R ^ d : ℝ) • ∫ u, f (z + R • u) := by
    have h2 := Measure.integral_comp_smul (volume : Measure (Space d)) (fun v => f (z + v)) R
    rw [integral_add_left_eq_self, finrank_euclideanSpace_fin,
      abs_of_nonneg (by positivity)] at h2
    rw [h2, smul_smul, mul_inv_cancel₀ hRd, one_smul]
  change ∫ v, f v = _
  rw [h1, Complex.real_smul]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [hf]
  rw [← mul_assoc, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
  congr 4
  have h3 : ⟪gradient ψ z, u⟫ = fderiv ℝ ψ z u := inner_gradient_left
  simp only [rescaledPhase, inner_add_right, inner_add_left, inner_smul_left, inner_smul_right, h3]
  simp only [conj_trivial]
  field_simp
  ring

theorem measurable_physMap (a : Space d) (R : ℝ) : Measurable (physMap a R) := by
  unfold physMap
  fun_prop

theorem measurePreserving_shear (a : Space d) :
    MeasurePreserving (fun X : Space d × ℝ => (X.1 + X.2 • a, X.2)) volume volume := by
  have h1 : MeasurePreserving (fun p : ℝ × Space d => (p.1, p.2 + p.1 • a))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun t x => x + t • a) (by fun_prop)
      (ae_of_all _ fun t => (measurePreserving_add_right volume (t • a)).map_eq)
  exact (Measure.measurePreserving_swap.comp h1).comp Measure.measurePreserving_swap

theorem map_physMap (a : Space d) {R : ℝ} (hR : 0 < R) :
    Measure.map (physMap a R) volume = ENNReal.ofReal ((R ^ (d + 2))⁻¹) • volume := by
  have e : physMap a R = Prod.map (fun x : Space d => R • x) (fun t : ℝ => R ^ 2 • t) ∘
      fun X : Space d × ℝ => (X.1 + X.2 • a, X.2) := by
    ext1 X; simp [physMap]
  have hR2 : R ^ 2 ≠ 0 := by positivity
  rw [e, ← Measure.map_map (by fun_prop) (measurePreserving_shear a).measurable,
    (measurePreserving_shear a).map_eq, Measure.volume_eq_prod,
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_addHaar_smul _ hR.ne', Measure.map_addHaar_smul _ hR2,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (abs_nonneg _), finrank_euclideanSpace_fin, Module.finrank_self,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  congr 2
  rw [← mul_inv]
  congr 1
  ring

theorem aestronglyMeasurable_comp_physMap (a : Space d) {R : ℝ} (hR : 0 < R)
    {F : Space d × ℝ → ℂ} (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (fun X => F (physMap a R X)) volume := by
  refine hF.comp_quasiMeasurePreserving ⟨measurable_physMap a R, ?_⟩
  rw [map_physMap a hR]
  exact Measure.smul_absolutelyContinuous

theorem eLpNorm_comp_physMap (a : Space d) {R : ℝ} (hR : 0 < R)
    {F : Space d × ℝ → ℂ} (hF : AEStronglyMeasurable F volume) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun X => F (physMap a R X)) (ENNReal.ofReal p) volume =
      ENNReal.ofReal ((R ^ (d + 2))⁻¹) ^ (1 / p) * eLpNorm F (ENNReal.ofReal p) volume := by
  have hc : ENNReal.ofReal ((R ^ (d + 2))⁻¹) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have h1 := eLpNorm_map_measure (p := ENNReal.ofReal p) (μ := volume) (f := physMap a R) (g := F)
    (by rw [map_physMap a hR]; exact hF.smul_measure _) (measurable_physMap a R).aemeasurable
  rw [map_physMap a hR, eLpNorm_smul_measure_of_ne_zero hc] at h1
  rw [smul_eq_mul, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le] at h1
  rw [one_div]
  exact h1.symm

/-- The change of variables `X ↦ c X`, at the exponent `2`. -/
theorem eLpNorm_two_le_comp_smul (d : ℕ) {c : ℝ} (hc : c ≠ 0) :
    ∃ K : ℝ≥0, ∀ F : Space d × ℝ → ℂ, AEStronglyMeasurable F volume →
      eLpNorm F 2 volume ≤ K * eLpNorm (fun X => F (c • X)) 2 volume := by
  set k : ℝ := |(c ^ Module.finrank ℝ (Space d × ℝ))⁻¹| with hk
  have hk0 : 0 < k := by positivity
  have hk1 : ENNReal.ofReal k ≠ 0 := by rwa [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  refine ⟨((ENNReal.ofReal k ^ (1 / (2 : ℝ≥0∞)).toReal)⁻¹).toNNReal, fun F hF => ?_⟩
  have : (volume : Measure (Space d × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hmap := Measure.map_addHaar_smul (volume : Measure (Space d × ℝ)) hc
  have h1 := eLpNorm_map_measure (p := 2) (μ := volume) (f := fun X : Space d × ℝ => c • X) (g := F)
    (by rw [hmap]; exact hF.smul_measure _) (by fun_prop)
  rw [hmap, eLpNorm_smul_measure_of_ne_zero hk1, smul_eq_mul] at h1
  have h2 : ENNReal.ofReal k ^ (1 / (2 : ℝ≥0∞)).toReal ≠ 0 := by
    simp [hk0]
  have h3 : ENNReal.ofReal k ^ (1 / (2 : ℝ≥0∞)).toReal ≠ ⊤ := by
    simp
  rw [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 h2)]
  change _ ≤ _ * eLpNorm (F ∘ fun X => c • X) 2 volume
  rw [← h1, ← mul_assoc, ENNReal.inv_mul_cancel h2 h3, one_mul]

theorem volume_preimage_affine (z : Space d) {R : ℝ} (hR : 0 < R) (A : Set (Space d)) :
    volume ((fun u : Space d => z + R • u) ⁻¹' A) = ENNReal.ofReal ((R ^ d)⁻¹) * volume A := by
  have e : (fun u : Space d => z + R • u) ⁻¹' A = (R • ·) ⁻¹' ((fun v => z + v) ⁻¹' A) := rfl
  rw [e, Measure.addHaar_preimage_smul _ hR.ne', measure_preimage_add,
    finrank_euclideanSpace_fin, abs_of_nonneg (by positivity)]

/-- Cubes under the affine change of variables. -/
theorem mem_closedCube_affine {z p : Space d} {r : ℝ} (hr : 0 < r) (u : Space d) :
    z + (5 * r) • u ∈ closedCube p r ↔ u ∈ closedCube ((5 * r)⁻¹ • (p - z)) (1 / 5) := by
  simp only [closedCube, mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  have h1 : (z + (5 * r) • u) i = z i + 5 * r * u i := by simp
  have h2 : ((5 * r)⁻¹ • (p - z)) i = (p i - z i) / (5 * r) := by
    simp [div_eq_inv_mul]
  have h3 : (p i - z i) / (5 * r) + 1 / 5 = (p i - z i + r) / (5 * r) := by field_simp
  rw [h1, h2, h3, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor <;> rintro ⟨h4, h5⟩ <;> constructor <;> linarith

end ReverseSquareKnapp
