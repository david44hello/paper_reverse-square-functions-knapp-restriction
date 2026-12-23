-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.FiberVolume
public import ReverseSquareKnapp.Energy.Torus

/-! # Integrals of functions of the real coordinates over the reference fiber -/
@[expose] public section

namespace ReverseSquareKnapp.InitialStep

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

variable {m : ℕ}

/-- The real slots of a point in coordinates. -/
theorem posPart_apply (Y : Slot m) (i : Fin m) : posPart Y i = Y (i, 0) := rfl

theorem continuous_posPart : Continuous (posPart : Slot m → Space m) := by
  unfold posPart
  fun_prop

/-- Fubini for the splitting of the real slots from the auxiliary slots, in the form of a push-forward
of the box `|aux| ≤ 1`. -/
theorem map_posPart_box :
    (volume.restrict {Y : Slot m | ∀ i, ∀ α : Fin 3, α ≠ 0 → Y (i, α) ∈ Icc (-1 : ℝ) 1}).map
      (posPart : Slot m → Space m) = (4 : ℝ≥0∞) ^ m • (volume : Measure (Space m)) := by
  set box := {Y : Slot m | ∀ i, ∀ α : Fin 3, α ≠ 0 → Y (i, α) ∈ Icc (-1 : ℝ) 1} with hbox
  have h4 : (4 : ℝ≥0∞) ^ m ≠ 0 := by positivity
  have h4' : (4 : ℝ≥0∞) ^ m ≠ ⊤ := by finiteness
  have hq : Measurable fun (Y : Slot m) (i : Fin m) => Y (i, 0) := by fun_prop
  have hvol : (volume : Measure (Fin m → ℝ)) =
      ((4 : ℝ≥0∞) ^ m)⁻¹ • (volume.restrict box).map fun (Y : Slot m) (i : Fin m) => Y (i, 0) := by
    refine Measure.pi_eq fun s hs => ?_
    set t : Fin m × Fin 3 → Set ℝ := fun p => if p.2 = 0 then s p.1 else Icc (-1) 1 with ht
    have htm : ∀ p, MeasurableSet (t p) := fun p => by
      rw [ht]
      dsimp only
      split_ifs
      exacts [hs _, measurableSet_Icc]
    have e1 : (fun (Y : Slot m) (i : Fin m) => Y (i, 0)) ⁻¹' univ.pi s ∩ box =
        (WithLp.ofLp : Slot m → _) ⁻¹' univ.pi t := by
      ext Y
      simp only [hbox, ht, mem_inter_iff, mem_preimage, mem_univ_pi, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩ ⟨i, α⟩
        by_cases hα : α = 0
        · subst hα
          simpa using h1 i
        · simpa [hα] using h2 i α hα
      · intro h
        refine ⟨fun i => by simpa using h (i, 0), fun i α hα => by simpa [hα] using h (i, α)⟩
    rw [Measure.smul_apply, Measure.map_apply hq (MeasurableSet.univ_pi hs),
      Measure.restrict_apply (hq (MeasurableSet.univ_pi hs)), e1,
      (PiLp.volume_preserving_ofLp (Fin m × Fin 3)).measure_preimage
        (MeasurableSet.univ_pi htm).nullMeasurableSet, volume_pi_pi, Fintype.prod_prod_type]
    have e2 : ∀ i, ∏ α : Fin 3, volume (t (i, α)) = 4 * volume (s i) := fun i => by
      have e3 : ENNReal.ofReal (1 - -1) * ENNReal.ofReal (1 - -1) = 4 := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      simp only [ht, Fin.prod_univ_three, Fin.isValue, ite_true, one_ne_zero, ite_false,
        Real.volume_Icc, Fin.reduceEq]
      rw [mul_assoc, e3, mul_comm]
    simp only [e2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    rw [← mul_assoc, ENNReal.inv_mul_cancel h4 h4', one_mul]
  have e5 : (volume.restrict box).map (fun (Y : Slot m) (i : Fin m) => Y (i, 0)) =
      (4 : ℝ≥0∞) ^ m • (volume : Measure (Fin m → ℝ)) := by
    rw [hvol, smul_smul, ENNReal.mul_inv_cancel h4 h4', one_smul]
  have e6 : (posPart : Slot m → Space m) =
      (WithLp.toLp 2 : (Fin m → ℝ) → Space m) ∘ fun (Y : Slot m) (i : Fin m) => Y (i, 0) := rfl
  rw [e6, ← Measure.map_map (by fun_prop) hq, e5, Measure.map_smul,
    (PiLp.volume_preserving_toLp (Fin m)).map_eq]
  exact (PiLp.volume_preserving_toLp (Fin m)).measurable.aemeasurable

theorem posPart_fiberMap {d : ℕ} (S : Setup d) (z : Space 3) (Y : Slot (d + 1)) :
    posPart (S.fiberMap z Y) = posPart Y := by
  ext i
  simp [posPart, Setup.fiberMap]

theorem refSet_subset {d : ℕ} {S : Setup d} (h0 : 0 < S.w₀) (h1 : S.w₀ ≤ 1) :
    S.refSet ⊆ {Y | posPart Y ∈ torusCell S.O S.ℓ} ∩
      {Y : Slot (d + 1) | ∀ i, ∀ α : Fin 3, α ≠ 0 → Y (i, α) ∈ Icc (-1 : ℝ) 1} := by
  rintro Y ⟨hY, hr⟩
  refine ⟨hY, ?_⟩
  have key : ∀ i, ‖auxPart Y i‖ ≤ 1 := by
    have h2 : (∑ j : Fin d, ‖auxPart Y j.castSucc‖ ^ 2) ≤
        (∑ j : Fin d, ‖auxPart Y j.castSucc‖ ^ 2) / S.w₀ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : S.w₀ ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
      exact mul_le_of_le_one_right (by positivity) this
    have h3 : 0 ≤ ∑ j : Fin d, ‖auxPart Y j.castSucc‖ ^ 2 := by positivity
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have : ‖auxPart Y (Fin.last d)‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖auxPart Y (Fin.last d)‖]
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 this
    · have h4 : ‖auxPart Y j.castSucc‖ ^ 2 ≤ ∑ j : Fin d, ‖auxPart Y j.castSucc‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin d => ‖auxPart Y j.castSucc‖ ^ 2)
          (fun j _ => by positivity) (Finset.mem_univ j)
      have : ‖auxPart Y j.castSucc‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖auxPart Y (Fin.last d)‖]
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 this
  intro i α hα
  rw [mem_Icc, ← abs_le]
  fin_cases α
  · exact absurd rfl hα
  · exact (Complex.abs_re_le_norm (auxPart Y i)).trans (key i)
  · exact (Complex.abs_im_le_norm (auxPart Y i)).trans (key i)

/-- The integral over the reference fiber of a function of the real coordinates. -/
theorem setIntegral_refSet_le {d : ℕ} {S : Setup d} (h0 : 0 < S.w₀) (h1 : S.w₀ ≤ 1) (hℓ : 0 < S.ℓ)
    {G : Space (d + 1) → ℝ} (hG : Continuous G) (hG0 : ∀ X, 0 ≤ G X) {B : ℝ} (hGB : ∀ X, G X ≤ B) :
    ∫ Y in S.refSet, G (posPart Y) ≤ 4 ^ (d + 1) * ∫ X in torusCell S.O S.ℓ, G X := by
  obtain ⟨hvol, hmeas, -⟩ := torusCell_basic S.O hℓ
  set box := {Y : Slot (d + 1) | ∀ i, ∀ α : Fin 3, α ≠ 0 → Y (i, α) ∈ Icc (-1 : ℝ) 1} with hbox
  have hpos := (continuous_posPart (m := d + 1)).measurable
  have hint : IntegrableOn G (torusCell S.O S.ℓ) := by
    refine Measure.integrableOn_of_bounded (M := B) (by rw [hvol]; exact ENNReal.ofReal_ne_top)
      hG.aestronglyMeasurable (Eventually.of_forall fun X => ?_)
    rw [Real.norm_of_nonneg (hG0 X)]
    exact hGB X
  have e1 : ((volume.restrict box).restrict (posPart ⁻¹' torusCell S.O S.ℓ)).map posPart =
      (4 : ℝ≥0∞) ^ (d + 1) • volume.restrict (torusCell S.O S.ℓ) := by
    rw [← Measure.restrict_map hpos hmeas, map_posPart_box, Measure.restrict_smul]
  have e2 : (volume.restrict box).restrict (posPart ⁻¹' torusCell S.O S.ℓ) =
      volume.restrict ({Y | posPart Y ∈ torusCell S.O S.ℓ} ∩ box) :=
    Measure.restrict_restrict (hpos hmeas)
  have hint2 : IntegrableOn (fun Y => G (posPart Y))
      ({Y | posPart Y ∈ torusCell S.O S.ℓ} ∩ box) := by
    rw [IntegrableOn, ← e2]
    refine (integrable_map_measure (f := posPart) (g := G) ?_ hpos.aemeasurable).1 ?_
    · exact hG.aestronglyMeasurable
    · rw [e1]
      exact hint.smul_measure (by finiteness)
  calc ∫ Y in S.refSet, G (posPart Y)
      ≤ ∫ Y in {Y | posPart Y ∈ torusCell S.O S.ℓ} ∩ box, G (posPart Y) :=
        setIntegral_mono_set hint2 (Eventually.of_forall fun Y => hG0 _)
          (refSet_subset h0 h1).eventuallyLE
    _ = ∫ X, G X ∂((volume.restrict box).restrict (posPart ⁻¹' torusCell S.O S.ℓ)).map posPart := by
        rw [integral_map hpos.aemeasurable hG.aestronglyMeasurable, e2]
    _ = 4 ^ (d + 1) * ∫ X in torusCell S.O S.ℓ, G X := by
        rw [e1, integral_smul_measure]
        simp

end ReverseSquareKnapp.InitialStep
