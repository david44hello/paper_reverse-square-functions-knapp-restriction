-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Crude

/-! # Norms of periodic waves as iterated integrals, and the change of variables by a rotation -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {n : ℕ}

theorem squareFunction_nonneg_local {α : Type*} {m : ℕ} (f : Fin m → α → ℂ) (x : α) :
    0 ≤ squareFunction f x := Real.sqrt_nonneg _

/-- The `p`-th power of the norm of a continuous function on a finite set of finite measure. -/
theorem eLpNorm_rpow_eq_ofReal_integral {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {p : ℝ} (hp : 0 < p) {f : α → F} (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun x => ‖f x‖ ^ p) μ) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ENNReal.ofReal (∫ x, ‖f x‖ ^ p ∂μ) := by
  rw [FreePer.eLpNorm_rpow_eq hp hf,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => by positivity)]
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

theorem integrable_cell_prod (O : Space n ≃ₗᵢ[ℝ] Space n) {L : ℝ} (hL : 0 < L)
    {F : Space n × ℝ → ℝ} (hF : Continuous F) :
    Integrable F ((volume.restrict (torusCell O L)).prod (volume.restrict (Icc (-1) 1))) := by
  rw [Measure.prod_restrict]
  refine IntegrableOn.mono_set (t := Metric.closedBall (0 : Space n) (√n * L) ×ˢ Icc (-1 : ℝ) 1)
    (hF.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)) ?_
  refine prod_mono (fun x hx => ?_) subset_rfl
  simpa using norm_le_of_mem_torusCell hL.le hx

/-- The norm over space-time as an iterated integral. -/
theorem eLpNorm_cell_prod_rpow (O : Space n ≃ₗᵢ[ℝ] Space n) {L p : ℝ} (hL : 0 < L) (hp : 0 < p)
    {F : Space n × ℝ → ℂ} (hF : Continuous F) :
    eLpNorm F (ENNReal.ofReal p)
        ((volume.restrict (torusCell O L)).prod (volume.restrict (Icc (-1) 1))) ^ p =
      ENNReal.ofReal (∫ t in Icc (-1 : ℝ) 1, ∫ x in torusCell O L, ‖F (x, t)‖ ^ p) := by
  have h1 := integrable_cell_prod O hL (F := fun z => ‖F z‖ ^ p)
    (hF.norm.rpow_const fun _ => Or.inr hp.le)
  rw [eLpNorm_rpow_eq_ofReal_integral hp hF.aestronglyMeasurable h1, integral_prod_symm _ h1]

/-- The norm over the cell as an integral. -/
theorem eLpNorm_cell_rpow (O : Space n ≃ₗᵢ[ℝ] Space n) {L p : ℝ} (hL : 0 < L) (hp : 0 < p)
    {F : Space n → ℝ} (hF : Continuous F) :
    eLpNorm F (ENNReal.ofReal p) (volume.restrict (torusCell O L)) ^ p =
      ENNReal.ofReal (∫ x in torusCell O L, ‖F x‖ ^ p) :=
  eLpNorm_rpow_eq_ofReal_integral hp hF.aestronglyMeasurable
    (integrableOn_torusCell O hL (hF.norm.rpow_const fun _ => Or.inr hp.le))

/-- Taking `p`-th roots with a constant at least one. -/
theorem le_mul_of_rpow_le_local {x y : ℝ≥0∞} {D p : ℝ} (hD : 1 ≤ D) (hp : 1 ≤ p)
    (h : x ^ p ≤ ENNReal.ofReal D * y ^ p) : x ≤ ENNReal.ofReal D * y := by
  have hp0 : 0 < p := by linarith
  rw [← ENNReal.rpow_le_rpow_iff hp0]
  refine h.trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  gcongr
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal D := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hD
  calc ENNReal.ofReal D = ENNReal.ofReal D ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
    _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le h1 hp

/-! ### Rotations -/

/-- The rotated lattice frame. -/
noncomputable def rotFrame (O R : Space n ≃ₗᵢ[ℝ] Space n) : Space n ≃ₗᵢ[ℝ] Space n := O.trans R.symm

theorem mem_torusFrequencies_rotFrame {O R : Space n ≃ₗᵢ[ℝ] Space n} {L : ℝ} {ξ : Space n}
    (hξ : ξ ∈ torusFrequencies O L) : R.symm ξ ∈ torusFrequencies (rotFrame O R) L := by
  obtain ⟨k, rfl⟩ := hξ
  exact ⟨k, rfl⟩

theorem mem_torusCell_rotFrame {O R : Space n ≃ₗᵢ[ℝ] Space n} {L : ℝ} {x : Space n} :
    R.symm x ∈ torusCell (rotFrame O R) L ↔ x ∈ torusCell O L := by
  rw [mem_torusCell_iff, mem_torusCell_iff]
  simp [rotFrame, LinearIsometryEquiv.symm_trans]

theorem setIntegral_rotFrame (O R : Space n ≃ₗᵢ[ℝ] Space n) (L : ℝ) (H : Space n → ℝ) :
    ∫ x in torusCell O L, H (R.symm x) = ∫ X in torusCell (rotFrame O R) L, H X := by
  have h1 : torusCell O L = R.symm ⁻¹' torusCell (rotFrame O R) L :=
    Set.ext fun x => mem_torusCell_rotFrame.symm
  rw [h1]
  exact R.symm.measurePreserving.setIntegral_preimage_emb
    R.symm.toHomeomorph.measurableEmbedding H _

/-- The frequencies in the rotated coordinates. -/
noncomputable def rotFreq (R : Space n ≃ₗᵢ[ℝ] Space n) (Λ : Finset (Space n)) : Finset (Space n) :=
  Λ.map R.symm.toEquiv.toEmbedding

theorem mem_rotFreq {R : Space n ≃ₗᵢ[ℝ] Space n} {Λ : Finset (Space n)} {ζ : Space n} :
    ζ ∈ rotFreq R Λ ↔ ∃ ξ ∈ Λ, R.symm ξ = ζ := by
  rw [rotFreq, Finset.mem_map]
  rfl

/-- A wave in rotated and moving coordinates. -/
theorem periodicWave_rotFreq (R : Space n ≃ₗᵢ[ℝ] Space n) (ψ : Space n → ℝ) (b : Space n)
    (Λ : Finset (Space n)) (a : Space n → ℂ) (t : ℝ) (x : Space n) :
    periodicWave (fun ξ => ⟪b, R.symm ξ⟫ + ψ (R.symm ξ)) Λ a t x =
      periodicWave ψ (rotFreq R Λ) (fun ζ => a (R ζ)) t (R.symm x + -(t • b)) := by
  rw [periodicWave, periodicWave, rotFreq, Finset.sum_map]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have h1 : (R.symm.toEquiv.toEmbedding ξ : Space n) = R.symm ξ := rfl
  rw [h1, R.apply_symm_apply, inner_add_left, R.symm.inner_map_map, inner_neg_left,
    real_inner_smul_left]
  congr 4
  ring

theorem periodicWave_rotFreq_zero (R : Space n ≃ₗᵢ[ℝ] Space n) (φ ψ : Space n → ℝ)
    (Λ : Finset (Space n)) (a : Space n → ℂ) (x : Space n) :
    periodicWave φ Λ a 0 x = periodicWave ψ (rotFreq R Λ) (fun ζ => a (R ζ)) 0 (R.symm x) := by
  have h := periodicWave_rotFreq R ψ 0 Λ a 0 x
  rw [smul_zero, neg_zero, add_zero] at h
  rw [← h, periodicWave_zero_eq_trigSum, periodicWave_zero_eq_trigSum]

/-- A free wave is periodic at every time. -/
theorem latticePeriodic_periodicWave {O : Space n ≃ₗᵢ[ℝ] Space n} {L : ℝ} (hL : 0 < L)
    (φ : Space n → ℝ) {Λ : Finset (Space n)} (hΛ : ∀ ξ ∈ Λ, ξ ∈ torusFrequencies O L)
    (a : Space n → ℂ) (t : ℝ) : LatticePeriodic O L (periodicWave φ Λ a t) := by
  have h1 : periodicWave φ Λ a t = trigSum Λ fun ξ => a ξ * cexp (I * (-(t * φ ξ) : ℝ)) := by
    funext x
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h1]
  exact latticePeriodic_trigSum hL hΛ _

/-- The estimate of integrals in rotated coordinates gives the estimate of norms for a phase that
differs from the rotated phase by a linear function. -/
theorem eLpNorm_le_of_rotated {O R : Space n ≃ₗᵢ[ℝ] Space n} {L p D : ℝ} (hL : 0 < L) (hp : 1 ≤ p)
    (hD : 1 ≤ D) (φ ψ : Space n → ℝ) (b : Space n) {m : ℕ} (Λ : Fin m → Finset (Space n))
    (a : Fin m → Space n → ℂ) (hΛ : ∀ j, ∀ ξ ∈ Λ j, ξ ∈ torusFrequencies O L)
    (H : ∫ T in Icc (-1 : ℝ) 1, ∫ X in torusCell (rotFrame O R) L,
        ‖∑ j, periodicWave ψ (rotFreq R (Λ j)) (fun ζ => a j (R ζ)) T X‖ ^ p ≤
      D * ∫ X in torusCell (rotFrame O R) L,
        squareFunction (fun j => periodicWave ψ (rotFreq R (Λ j)) (fun ζ => a j (R ζ)) 0) X ^ p) :
    eLpNorm (fun z : Space n × ℝ => ∑ j,
        periodicWave (fun ξ => ⟪b, R.symm ξ⟫ + ψ (R.symm ξ)) (Λ j) (a j) z.2 z.1)
        (ENNReal.ofReal p) ((volume.restrict (torusCell O L)).prod (volume.restrict (Icc (-1) 1))) ≤
      ENNReal.ofReal D * eLpNorm (squareFunction fun j => periodicWave φ (Λ j) (a j) 0)
        (ENNReal.ofReal p) (volume.restrict (torusCell O L)) := by
  have hp0 : 0 < p := by linarith
  refine le_mul_of_rpow_le_local hD hp ?_
  rw [eLpNorm_cell_prod_rpow O hL hp0 (continuous_sum_periodicWave _ Λ a),
    eLpNorm_cell_rpow O hL hp0 (continuous_squareFunction_periodicWave φ Λ a),
    ← ENNReal.ofReal_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ∀ t : ℝ, ∫ x in torusCell O L, ‖∑ j,
      periodicWave (fun ξ => ⟪b, R.symm ξ⟫ + ψ (R.symm ξ)) (Λ j) (a j) t x‖ ^ p =
        ∫ X in torusCell (rotFrame O R) L,
          ‖∑ j, periodicWave ψ (rotFreq R (Λ j)) (fun ζ => a j (R ζ)) t X‖ ^ p := by
    intro t
    simp only [periodicWave_rotFreq]
    rw [setIntegral_rotFrame O R L fun X =>
      ‖∑ j, periodicWave ψ (rotFreq R (Λ j)) (fun ζ => a j (R ζ)) t (X + -(t • b))‖ ^ p]
    refine setIntegral_torusCell_add hL (F := fun X =>
      ‖∑ j, periodicWave ψ (rotFreq R (Λ j)) (fun ζ => a j (R ζ)) t X‖ ^ p) (fun x k => ?_) _
    simp only
    congr 2
    refine Finset.sum_congr rfl fun j _ => latticePeriodic_periodicWave hL ψ ?_ _ t x k
    intro ζ hζ
    obtain ⟨ξ, hξ, rfl⟩ := mem_rotFreq.1 hζ
    exact mem_torusFrequencies_rotFrame (hΛ j ξ hξ)
  have h2 : ∫ x in torusCell O L, ‖squareFunction (fun j => periodicWave φ (Λ j) (a j) 0) x‖ ^ p =
      ∫ X in torusCell (rotFrame O R) L,
        squareFunction (fun j => periodicWave ψ (rotFreq R (Λ j)) (fun ζ => a j (R ζ)) 0) X ^
          p := by
    rw [← setIntegral_rotFrame O R L fun X =>
      squareFunction (fun j => periodicWave ψ (rotFreq R (Λ j)) (fun ζ => a j (R ζ)) 0) X ^ p]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    have h3 : squareFunction (fun j => periodicWave φ (Λ j) (a j) 0) x =
        squareFunction (fun j => periodicWave ψ (rotFreq R (Λ j)) (fun ζ => a j (R ζ)) 0)
          (R.symm x) := by
      rw [squareFunction, squareFunction]
      simp only [periodicWave_rotFreq_zero R φ ψ]
    rw [h3, Real.norm_of_nonneg (squareFunction_nonneg_local _ _)]
  simp only [h1, h2]
  exact H

end ReverseSquareKnapp
