-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.Intermediate.Kernel

/-!
# Smooth truncations of families of Schwartz functions

A finite family of Schwartz functions is cut at the height `t` of its square function `S`. The part
where `S` is large has compact support, so both parts are Schwartz.
-/

@[expose] public section

namespace ReverseSquareKnapp.Intermediate

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap

lemma sq_squareFunction {n m : ℕ} (f : Fin m → 𝓢(Space n, ℂ)) (x : Space n) :
    squareFunction (fun j => ⇑(f j)) x ^ 2 = ∑ j, ‖f j x‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)

lemma squareFunction_nonneg {n m : ℕ} (f : Fin m → 𝓢(Space n, ℂ)) (x : Space n) :
    0 ≤ squareFunction (fun j => ⇑(f j)) x := Real.sqrt_nonneg _

lemma continuous_squareFunction {n m : ℕ} (f : Fin m → 𝓢(Space n, ℂ)) :
    Continuous (squareFunction fun j => ⇑(f j)) := by
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ => ?_)
  exact (f j).continuous.norm.pow 2

lemma sumSq_eq {n m : ℕ} (f : Fin m → 𝓢(Space n, ℂ)) (x : Space n) :
    sumSq f x = ENNReal.ofReal (squareFunction (fun j => ⇑(f j)) x ^ 2) := by
  rw [sq_squareFunction, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  exact Finset.sum_congr rfl fun j _ => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma sumSq_rpow_eq {n m : ℕ} (f : Fin m → 𝓢(Space n, ℂ)) (x : Space n) {a : ℝ} (ha : 0 ≤ a) :
    sumSq f x ^ (a / 2) = ENNReal.ofReal (squareFunction (fun j => ⇑(f j)) x ^ a) := by
  have h0 := squareFunction_nonneg f x
  rw [sumSq_eq, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_two,
    ← Real.rpow_mul h0]
  congr 2
  ring

lemma tendsto_sum_sq_cocompact {n m : ℕ} (f : Fin m → 𝓢(Space n, ℂ)) :
    Tendsto (fun x => ∑ j, ‖f j x‖ ^ 2) (cocompact (Space n)) (𝓝 0) := by
  have h : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      Tendsto (fun x => ‖f j x‖ ^ 2) (cocompact (Space n)) (𝓝 0) := fun j _ => by
    simpa using ((f j).tendsto_cocompact.norm).pow 2
  simpa using tendsto_finsetSum _ h

/-- The smooth cutoff to the set where `∑ |f j|²` is at least `t²`. -/
noncomputable def heightCutoff {n m : ℕ} (f : Fin m → 𝓢(Space n, ℂ)) (t : ℝ) (x : Space n) : ℝ :=
  Real.smoothTransition ((∑ j, ‖f j x‖ ^ 2 - t ^ 2) / (3 * t ^ 2))

lemma contDiff_heightCutoff {n m : ℕ} (f : Fin m → 𝓢(Space n, ℂ)) (t : ℝ) :
    ContDiff ℝ ∞ (heightCutoff f t) := by
  refine Real.smoothTransition.contDiff.comp (ContDiff.div_const (ContDiff.sub ?_ contDiff_const) _)
  exact ContDiff.sum fun j _ => ((f j).smooth ⊤).norm_sq ℝ

lemma heightCutoff_eq_zero {n m : ℕ} (f : Fin m → 𝓢(Space n, ℂ)) {t : ℝ} (ht : 0 < t)
    {x : Space n} (hx : ∑ j, ‖f j x‖ ^ 2 ≤ t ^ 2) : heightCutoff f t x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by positivity))

lemma heightCutoff_eq_one {n m : ℕ} (f : Fin m → 𝓢(Space n, ℂ)) {t : ℝ} (ht : 0 < t)
    {x : Space n} (hx : (2 * t) ^ 2 ≤ ∑ j, ‖f j x‖ ^ 2) : heightCutoff f t x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma hasCompactSupport_heightCutoff_mul {n m : ℕ} (f : Fin m → 𝓢(Space n, ℂ)) {t : ℝ}
    (ht : 0 < t) (j : Fin m) :
    HasCompactSupport fun x => (heightCutoff f t x : ℂ) * f j x := by
  have h := (tendsto_sum_sq_cocompact f).eventually_lt_const (by positivity : (0 : ℝ) < t ^ 2)
  obtain ⟨Q, hQ, hsub⟩ := mem_cocompact.1 h
  refine HasCompactSupport.intro hQ fun x hx => ?_
  have : ∑ j, ‖f j x‖ ^ 2 < t ^ 2 := hsub hx
  rw [heightCutoff_eq_zero f ht this.le]
  simp

/-- The part of the family at large height. -/
noncomputable def highPart {n m : ℕ} (f : Fin m → 𝓢(Space n, ℂ)) {t : ℝ} (ht : 0 < t)
    (j : Fin m) : 𝓢(Space n, ℂ) :=
  (hasCompactSupport_heightCutoff_mul f ht j).toSchwartzMap
    ((ofRealCLM.contDiff.comp (contDiff_heightCutoff f t)).mul ((f j).smooth ⊤))

lemma highPart_apply {n m : ℕ} (f : Fin m → 𝓢(Space n, ℂ)) {t : ℝ} (ht : 0 < t) (j : Fin m)
    (x : Space n) : highPart f ht j x = (heightCutoff f t x : ℂ) * f j x := rfl

lemma enorm_real_mul_le {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (w : ℂ) : ‖(c : ℂ) * w‖ₑ ≤ ‖w‖ₑ := by
  rw [enorm_le_iff_norm_le, norm_mul, norm_real, Real.norm_of_nonneg h0]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

lemma sumSq_highPart_le {n m : ℕ} (f : Fin m → 𝓢(Space n, ℂ)) {t : ℝ} (ht : 0 < t)
    (x : Space n) :
    sumSq (highPart f ht) x ≤
      if t < squareFunction (fun j => ⇑(f j)) x then sumSq f x else 0 := by
  split_ifs with h
  · refine Finset.sum_le_sum fun j _ => ?_
    rw [highPart_apply]
    gcongr
    exact enorm_real_mul_le (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) _
  · have h0 : heightCutoff f t x = 0 := by
      refine heightCutoff_eq_zero f ht ?_
      rw [← sq_squareFunction]
      exact pow_le_pow_left₀ (squareFunction_nonneg f x) (not_lt.1 h) 2
    simp [sumSq, highPart_apply, h0]

lemma sumSq_lowPart_le {n m : ℕ} (f : Fin m → 𝓢(Space n, ℂ)) {t : ℝ} (ht : 0 < t)
    (x : Space n) :
    sumSq (fun j => f j - highPart f ht j) x ≤
      if squareFunction (fun j => ⇑(f j)) x ≤ 2 * t then sumSq f x else 0 := by
  have e : ∀ j, (f j - highPart f ht j) x = ((1 - heightCutoff f t x : ℝ) : ℂ) * f j x := by
    intro j
    rw [sub_apply, highPart_apply]
    push_cast
    ring
  have hc0 : 0 ≤ heightCutoff f t x := Real.smoothTransition.nonneg _
  have hc1 : heightCutoff f t x ≤ 1 := Real.smoothTransition.le_one _
  split_ifs with h
  · refine Finset.sum_le_sum fun j _ => ?_
    simp only [e]
    gcongr
    exact enorm_real_mul_le (by linarith) (by linarith) _
  · have h1 : heightCutoff f t x = 1 := by
      refine heightCutoff_eq_one f ht ?_
      rw [← sq_squareFunction]
      exact pow_le_pow_left₀ (by positivity) (not_le.1 h).le 2
    simp [sumSq, e, h1]

end ReverseSquareKnapp.Intermediate
