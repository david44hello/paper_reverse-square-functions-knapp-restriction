-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Slots

/-! # Splitting the fiber variables into the real and the auxiliary coordinates -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-- The slot `0` against the slots `1` and `2`. -/
def slotSplit (n : ℕ) : Fin n × Fin 3 ≃ Fin n ⊕ Fin n × Fin 2 where
  toFun p := Fin.cases (Sum.inl p.1) (fun β => Sum.inr (p.1, β)) p.2
  invFun := Sum.elim (fun i => (i, 0)) (fun p => (p.1, p.2.succ))
  left_inv := by
    rintro ⟨i, α⟩
    exact Fin.cases rfl (fun _ => rfl) α
  right_inv := by
    rintro (i | ⟨i, β⟩) <;> rfl

/-- The real coordinates and the auxiliary coordinates of a point. -/
noncomputable def slotEquiv (n : ℕ) : Slot n ≃ᵐ Space n × (Fin n × Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin n × Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (slotSplit n)).trans
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)).trans
        ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).prodCongr (MeasurableEquiv.refl _))))

theorem measurePreserving_slotEquiv (n : ℕ) : MeasurePreserving (slotEquiv n) volume volume := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n × Fin 3)
  have h2 := volume_measurePreserving_piCongrLeft (fun _ => ℝ) (slotSplit n)
  have h3 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n × Fin 2 => ℝ)
  have h4 := ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm).prod
    (MeasurePreserving.id (volume : Measure (Fin n × Fin 2 → ℝ)))
  exact ((h4.comp h3).comp h2).comp h1

theorem slotEquiv_apply {n : ℕ} (Y : Slot n) :
    slotEquiv n Y = (posPart Y, fun p => Y (p.1, p.2.succ)) := by
  have h : ∀ q, MeasurableEquiv.piCongrLeft (fun _ => ℝ) (slotSplit n) (WithLp.ofLp Y) q =
      Y ((slotSplit n).symm q) := fun q => by
    conv_lhs => rw [← (slotSplit n).apply_symm_apply q]
    exact MeasurableEquiv.piCongrLeft_apply_apply (slotSplit n) _ _
  refine Prod.ext ?_ ?_
  · ext i
    exact h (Sum.inl i)
  · funext p
    exact h (Sum.inr p)

/-- Integral of a function of the real coordinates over a box in the auxiliary coordinates. -/
theorem setIntegral_slot_box {n : ℕ} (A : Set (Space n)) {r : ℝ} (hr : 0 ≤ r) (F : Space n → ℝ) :
    ∫ Y in {Y : Slot n | posPart Y ∈ A ∧ ∀ i (β : Fin 2), |Y (i, β.succ)| ≤ r}, F (posPart Y) =
      (2 * r) ^ (2 * n) * ∫ X in A, F X := by
  have h1 : {Y : Slot n | posPart Y ∈ A ∧ ∀ i (β : Fin 2), |Y (i, β.succ)| ≤ r} =
      slotEquiv n ⁻¹' (A ×ˢ Metric.closedBall (0 : Fin n × Fin 2 → ℝ) r) := by
    ext Y
    rw [mem_preimage, slotEquiv_apply, mem_prod, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr,
      Prod.forall]
    rfl
  have h2 := (measurePreserving_slotEquiv n).setIntegral_preimage_emb
    (slotEquiv n).measurableEmbedding (fun p => F p.1 * 1)
    (A ×ˢ Metric.closedBall (0 : Fin n × Fin 2 → ℝ) r)
  have h3 : (volume : Measure (Space n × (Fin n × Fin 2 → ℝ))) = volume.prod volume := rfl
  rw [h3, setIntegral_prod_mul F (fun _ => (1 : ℝ)), setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, Real.volume_pi_closedBall _ hr, ENNReal.toReal_ofReal (by positivity)] at h2
  rw [h1, mul_comm]
  have h4 : Fintype.card (Fin n × Fin 2) = 2 * n := by simp [mul_comm]
  rw [h4] at h2
  rw [← h2]
  refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
  simp only [slotEquiv_apply, mul_one]

end ReverseSquareKnapp
