-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.FiberVolume

/-! # Coordinates of a fiber: the slope and passive variables, and their variation -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-- A positive power of a small number is small. -/
theorem exists_rpow_lt_final {e t : ℝ} (he : 0 < e) (ht : 0 < t) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ < 1 ∧ ∀ h, 0 < h → h < h₀ → h ^ e < t := by
  refine ⟨min (1 / 2) (t ^ (1 / e)), by positivity,
    (min_le_left _ _).trans_lt (by norm_num), fun h h0 h1 => ?_⟩
  calc h ^ e < (t ^ (1 / e)) ^ e :=
        Real.rpow_lt_rpow h0.le (h1.trans_le (min_le_right _ _)) he
    _ = t := by rw [← Real.rpow_mul ht.le, one_div_mul_cancel he.ne', Real.rpow_one]

namespace Setup

variable {d : ℕ}

/-- The slope coordinates of a point of the reference set. -/
def refW (Y : Slot (d + 1)) : CSpace d := WithLp.toLp 2 fun j => auxPart Y j.castSucc

/-- The passive coordinate of a point of the reference set. -/
def refQ (Y : Slot (d + 1)) : ℂ := auxPart Y (Fin.last d)

theorem tauOf_joinSlot (z : Space 3) (Y : Slot (d + 1)) :
    tauOf (joinSlot z Y) = ⟨z 1, z 2⟩ := rfl

theorem norm_tauOf_joinSlot (z : Space 3) (Y : Slot (d + 1)) :
    ‖tauOf (joinSlot z Y)‖ = axisDist z := by
  rw [tauOf_joinSlot, Complex.norm_def, Complex.normSq_mk, axisDist, sq, sq]

theorem slopeVar_joinSlot (z : Space 3) (Y : Slot (d + 1)) (j : Fin d) :
    slopeVar (joinSlot z Y) j = auxPart Y j.castSucc / (⟨z 1, z 2⟩ : ℂ) := rfl

theorem passiveVar_joinSlot (L : CSpace d → ℂ) (z : Space 3) (Y : Slot (d + 1)) :
    passiveVar L (joinSlot z Y) =
      auxPart Y (Fin.last d) - (⟨z 1, z 2⟩ : ℂ) * L (slopeVar (joinSlot z Y)) := rfl

theorem posPart_fiberMap (S : Setup d) (z : Space 3) (Y : Slot (d + 1)) :
    posPart (S.fiberMap z Y) = posPart Y := rfl

theorem auxPart_fiberMap_castSucc (S : Setup d) (z : Space 3) (Y : Slot (d + 1)) (j : Fin d) :
    auxPart (S.fiberMap z Y) j.castSucc = (⟨z 1, z 2⟩ : ℂ) * refW Y j := by
  apply Complex.ext <;> simp [auxPart, fiberMap, refW]

theorem auxPart_fiberMap_last (S : Setup d) (z : Space 3) (Y : Slot (d + 1)) :
    auxPart (S.fiberMap z Y) (Fin.last d) =
      (⟨z 1, z 2⟩ : ℂ) * S.L (refW Y) + (S.b : ℂ) * refQ Y := by
  apply Complex.ext <;> simp [auxPart, fiberMap, refW, refQ]

theorem slopeVar_fiberMap (S : Setup d) {z : Space 3} (hz : axisDist z ≠ 0) (Y : Slot (d + 1)) :
    slopeVar (joinSlot z (S.fiberMap z Y)) = refW Y := by
  have hτ : (⟨z 1, z 2⟩ : ℂ) ≠ 0 := by
    rw [← tauOf_joinSlot z Y, ← norm_ne_zero_iff, norm_tauOf_joinSlot]
    exact hz
  ext1 j
  rw [slopeVar_joinSlot, auxPart_fiberMap_castSucc, mul_div_cancel_left₀ _ hτ]

theorem qVar_fiberMap (S : Setup d) (hb : S.b ≠ 0) {z : Space 3} (hz : axisDist z ≠ 0)
    (Y : Slot (d + 1)) : S.qVar (joinSlot z (S.fiberMap z Y)) = refQ Y := by
  have hb' : (S.b : ℂ) ≠ 0 := by exact_mod_cast hb
  rw [qVar, passiveVar_joinSlot, slopeVar_fiberMap S hz, auxPart_fiberMap_last, add_sub_cancel_left,
    mul_div_cancel_left₀ _ hb']

theorem wall_fiberMap (S : Setup d) (hb : S.b ≠ 0) {z : Space 3} (hz : axisDist z ≠ 0)
    (Y : Slot (d + 1)) : S.wall (joinSlot z (S.fiberMap z Y)) =
      (∑ j : Fin d, ‖auxPart Y j.castSucc‖ ^ 2) / S.w₀ ^ 2 +
        100 * ‖auxPart Y (Fin.last d)‖ ^ 2 - 1 := by
  rw [wall, qVar_fiberMap S hb hz, slopeVar_fiberMap S hz, EuclideanSpace.norm_sq_eq]
  rfl

/-! ### Variation -/

theorem norm_sq_slot (Y : Slot (d + 1)) :
    ‖Y‖ ^ 2 = ‖posPart Y‖ ^ 2 + (‖refW Y‖ ^ 2 + ‖refQ Y‖ ^ 2) := by
  have h : ‖refW Y‖ ^ 2 + ‖refQ Y‖ ^ 2 = ∑ i, ‖auxPart Y i‖ ^ 2 := by
    rw [Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]
    rfl
  rw [h, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
  simp only [auxPart, posPart, Real.norm_eq_abs, sq_abs]
  ring

theorem norm_posPart_le (Y : Slot (d + 1)) : ‖posPart Y‖ ≤ ‖Y‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_slot Y]
  linarith [sq_nonneg ‖refW Y‖, sq_nonneg ‖refQ Y‖]

theorem norm_refW_le (Y : Slot (d + 1)) : ‖refW Y‖ ≤ ‖Y‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_slot Y]
  linarith [sq_nonneg ‖posPart Y‖, sq_nonneg ‖refQ Y‖]

theorem norm_refQ_le (Y : Slot (d + 1)) : ‖refQ Y‖ ≤ ‖Y‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_slot Y]
  linarith [sq_nonneg ‖posPart Y‖, sq_nonneg ‖refW Y‖]

theorem norm_slopeVar_sub_le {z : Space 3} (hz : 0 < axisDist z) (Y Y' : Slot (d + 1)) :
    ‖slopeVar (joinSlot z Y') - slopeVar (joinSlot z Y)‖ ≤ ‖Y' - Y‖ / axisDist z := by
  have h : slopeVar (joinSlot z Y') - slopeVar (joinSlot z Y) =
      (⟨z 1, z 2⟩ : ℂ)⁻¹ • refW (Y' - Y) := by
    ext1 j
    rw [PiLp.sub_apply, slopeVar_joinSlot, slopeVar_joinSlot, PiLp.smul_apply, smul_eq_mul,
      ← sub_div, div_eq_inv_mul]
    congr 1
  rw [h, norm_smul, norm_inv, ← tauOf_joinSlot z Y, norm_tauOf_joinSlot, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (norm_refW_le _) hz.le

/-- `L` is Lipschitz on the ball of the chart. -/
theorem norm_L_sub_le {P : Params} {f : Space d → ℝ} {L : CSpace d → ℂ} (hc : IsChart P f L)
    {W W' : CSpace d} (hW : ‖W‖ < P.ϱ) (hW' : ‖W'‖ < P.ϱ) : ‖L W' - L W‖ ≤ P.C 1 * ‖W' - W‖ := by
  have hL : ContDiffOn ℝ ∞ L (Metric.ball 0 P.ϱ) := hc.holomorphic.restrict_scalars ℝ
  refine (convex_ball (0 : CSpace d) P.ϱ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x hx => (hL.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
    (fun x hx => ?_) (by simpa using hW) (by simpa using hW')
  rw [← norm_iteratedFDeriv_one]
  exact hc.bound_L 1 x (by simpa using hx)

theorem norm_qVar_sub_le {P : Params} {S : Setup d} (hc : IsChart P S.f S.L) (hb : 0 < S.b)
    {z : Space 3} (hz : 0 < axisDist z) {Y Y' : Slot (d + 1)}
    (hW : ‖slopeVar (joinSlot z Y)‖ < P.ϱ) (hW' : ‖slopeVar (joinSlot z Y')‖ < P.ϱ) :
    ‖S.qVar (joinSlot z Y') - S.qVar (joinSlot z Y)‖ ≤ (1 + P.C 1) * ‖Y' - Y‖ / S.b := by
  have h : S.qVar (joinSlot z Y') - S.qVar (joinSlot z Y) =
      (refQ (Y' - Y) - tauOf (joinSlot z Y) *
        (S.L (slopeVar (joinSlot z Y')) - S.L (slopeVar (joinSlot z Y)))) / (S.b : ℂ) := by
    rw [qVar, qVar, passiveVar_joinSlot, passiveVar_joinSlot, ← sub_div, tauOf_joinSlot]
    congr 1
    have : refQ (Y' - Y) = auxPart Y' (Fin.last d) - auxPart Y (Fin.last d) := rfl
    rw [this]
    ring
  rw [h, norm_div, Complex.norm_real, Real.norm_of_nonneg hb.le]
  refine div_le_div_of_nonneg_right ?_ hb.le
  have hC : 0 ≤ P.C 1 := (norm_nonneg _).trans (hc.bound_L 1 _ hW)
  have h1 := norm_L_sub_le hc hW hW'
  have h2 := norm_slopeVar_sub_le hz Y Y'
  calc _ ≤ ‖refQ (Y' - Y)‖ + axisDist z *
        ‖S.L (slopeVar (joinSlot z Y')) - S.L (slopeVar (joinSlot z Y))‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_tauOf_joinSlot]
    _ ≤ ‖Y' - Y‖ + axisDist z * (P.C 1 * (‖Y' - Y‖ / axisDist z)) := by
        refine add_le_add (norm_refQ_le _) (mul_le_mul_of_nonneg_left ?_ hz.le)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hC)
    _ = (1 + P.C 1) * ‖Y' - Y‖ := by
        field_simp

end Setup

end ReverseSquareKnapp
