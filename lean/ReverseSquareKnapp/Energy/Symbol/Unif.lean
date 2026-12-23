-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Proofs.Prelude

/-! # Families of smooth functions with uniform bounds for all derivatives

`UnifSym S A F` says that the functions `F i` are smooth on `S i` and that each derivative of `F i`
is bounded on `S i` by a constant times the amplitude `A i`, where the constant does not depend on
`i`. The calculus of these families replaces the bookkeeping of constants. -/
@[expose] public section

namespace ReverseSquareKnapp

open Set Filter Topology
open scoped ContDiff

variable {ι E F G H V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The functions `u i` are smooth on `S i`, and their derivatives are bounded there by constants,
which do not depend on `i`, times `A i`. -/
structure UnifSym (S : ι → Set E) (A : ι → ℝ) (u : ι → E → G) : Prop where
  smooth : ∀ i, ContDiffOn ℝ ∞ (u i) (S i)
  bound : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ z ∈ S i, ‖iteratedFDeriv ℝ j (u i) z‖ ≤ C * A i

namespace UnifSym

variable {S : ι → Set E} {A A' : ι → ℝ} {u v : ι → E → G}

theorem mono (hu : UnifSym S A u) (K : ℝ) (hK : 0 ≤ K) (hA : ∀ i, A i ≤ K * A' i) :
    UnifSym S A' u := by
  refine ⟨hu.smooth, fun j => ?_⟩
  obtain ⟨C, hC, h⟩ := hu.bound j
  refine ⟨C * K, by positivity, fun i z hz => (h i z hz).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA i) hC

theorem contDiffAt (hS : ∀ i, IsOpen (S i)) (hu : UnifSym S A u) {i : ι} {z : E} (hz : z ∈ S i) :
    ContDiffAt ℝ ∞ (u i) z := (hu.smooth i).contDiffAt ((hS i).mem_nhds hz)

theorem value (hu : UnifSym S A u) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ z ∈ S i, ‖u i z‖ ≤ C * A i := by
  obtain ⟨C, hC, h⟩ := hu.bound 0
  exact ⟨C, hC, fun i z hz => by simpa using h i z hz⟩

theorem congr (hS : ∀ i, IsOpen (S i)) (hu : UnifSym S A u) (h : ∀ i, EqOn (v i) (u i) (S i)) :
    UnifSym S A v := by
  refine ⟨fun i => (hu.smooth i).congr (h i), fun j => ?_⟩
  obtain ⟨C, hC, hb⟩ := hu.bound j
  refine ⟨C, hC, fun i z hz => ?_⟩
  rw [((h i).eventuallyEq_of_mem ((hS i).mem_nhds hz)).iteratedFDeriv (𝕜 := ℝ) j |>.eq_of_nhds]
  exact hb i z hz

theorem fderiv (hS : ∀ i, IsOpen (S i)) (hu : UnifSym S A u) :
    UnifSym S A (fun i => fderiv ℝ (u i)) := by
  refine ⟨fun i => (hu.smooth i).fderiv_of_isOpen (hS i) (by simp), fun j => ?_⟩
  obtain ⟨C, hC, hb⟩ := hu.bound (j + 1)
  exact ⟨C, hC, fun i z hz => by rw [norm_iteratedFDeriv_fderiv]; exact hb i z hz⟩

theorem of_fderiv (hs : ∀ i, ContDiffOn ℝ ∞ (u i) (S i))
    (h0 : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ z ∈ S i, ‖u i z‖ ≤ C * A i)
    (hd : UnifSym S A (fun i => _root_.fderiv ℝ (u i))) : UnifSym S A u := by
  refine ⟨hs, fun j => ?_⟩
  cases j with
  | zero =>
    obtain ⟨C, hC, h⟩ := h0
    exact ⟨C, hC, fun i z hz => by simpa using h i z hz⟩
  | succ j =>
    obtain ⟨C, hC, hb⟩ := hd.bound j
    exact ⟨C, hC, fun i z hz => by rw [← norm_iteratedFDeriv_fderiv]; exact hb i z hz⟩

theorem const (c : ι → G) (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖c i‖ ≤ C * A i) (hA : ∀ i, 0 ≤ A i) :
    UnifSym S A (fun i _ => c i) := by
  refine ⟨fun i => contDiffOn_const, fun j => ?_⟩
  cases j with
  | zero =>
    obtain ⟨C, hC, h⟩ := h
    exact ⟨C, hC, fun i z _ => by simpa using h i⟩
  | succ j =>
    refine ⟨0, le_rfl, fun i z _ => ?_⟩
    rw [iteratedFDeriv_succ_const]
    simp

/-- A fixed continuous linear map preserves uniform families. -/
theorem clm (hS : ∀ i, IsOpen (S i)) (T : G →L[ℝ] H) (hu : UnifSym S A u) :
    UnifSym S A (fun i z => T (u i z)) := by
  refine ⟨fun i => T.contDiff.comp_contDiffOn (hu.smooth i), fun j => ?_⟩
  obtain ⟨C, hC, hb⟩ := hu.bound j
  refine ⟨‖T‖ * C, by positivity, fun i z hz => ?_⟩
  refine (T.norm_iteratedFDeriv_comp_left (hu.contDiffAt hS hz) (mod_cast le_top)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb i z hz) (norm_nonneg _)

/-- A fixed continuous bilinear map of two uniform families. -/
theorem bilin (hS : ∀ i, IsOpen (S i)) (B : F →L[ℝ] G →L[ℝ] H) {w : ι → E → F} (hA : ∀ i, 0 ≤ A i)
    (hw : UnifSym S A w) (hu : UnifSym S A' u) :
    UnifSym S (fun i => A i * A' i) (fun i z => B (w i z) (u i z)) := by
  refine ⟨fun i => B.isBoundedBilinearMap.contDiff.comp_contDiffOn
    ((hw.smooth i).prodMk (hu.smooth i)), fun j => ?_⟩
  choose C hC hb using hw.bound
  choose C' hC' hb' using hu.bound
  refine ⟨‖B‖ * ∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) * C m * C' (j - m),
    mul_nonneg (norm_nonneg B) (Finset.sum_nonneg fun m _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC _)) (hC' _)), fun i z hz => ?_⟩
  have h1 := B.norm_iteratedFDerivWithin_le_of_bilinear (hw.smooth i) (hu.smooth i)
    (hS i).uniqueDiffOn hz (n := j) (mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen j (hS i) hz] at h1
  refine h1.trans ?_
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (norm_nonneg B)
  rw [iteratedFDerivWithin_of_isOpen m (hS i) hz, iteratedFDerivWithin_of_isOpen (j - m) (hS i) hz]
  calc (j.choose m : ℝ) * ‖iteratedFDeriv ℝ m (w i) z‖ * ‖iteratedFDeriv ℝ (j - m) (u i) z‖
      ≤ (j.choose m : ℝ) * (C m * A i) * (C' (j - m) * A' i) := by
        gcongr
        · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hC _) (hA i))
        · exact hb m i z hz
        · exact hb' (j - m) i z hz
    _ = _ := by ring

theorem add (hS : ∀ i, IsOpen (S i)) (hu : UnifSym S A u) (hv : UnifSym S A v) :
    UnifSym S A (fun i z => u i z + v i z) := by
  refine ⟨fun i => (hu.smooth i).add (hv.smooth i), fun j => ?_⟩
  obtain ⟨C, hC, hb⟩ := hu.bound j
  obtain ⟨C', hC', hb'⟩ := hv.bound j
  refine ⟨C + C', by positivity, fun i z hz => ?_⟩
  have h1 : iteratedFDeriv ℝ j (fun z => u i z + v i z) z =
      iteratedFDeriv ℝ j (u i) z + iteratedFDeriv ℝ j (v i) z :=
    fun_iteratedFDeriv_add_apply ((hu.contDiffAt hS hz).of_le (mod_cast le_top))
      ((hv.contDiffAt hS hz).of_le (mod_cast le_top))
  rw [h1, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb i z hz) (hb' i z hz))

theorem neg (hS : ∀ i, IsOpen (S i)) (hu : UnifSym S A u) : UnifSym S A (fun i z => -u i z) := by
  simpa using hu.clm hS (-ContinuousLinearMap.id ℝ G)

theorem sub (hS : ∀ i, IsOpen (S i)) (hu : UnifSym S A u) (hv : UnifSym S A v) :
    UnifSym S A (fun i z => u i z - v i z) := by
  simpa [sub_eq_add_neg] using hu.add hS (hv.neg hS)

/-- Multiplication by constants that depend on the index. -/
theorem smul (hS : ∀ i, IsOpen (S i)) (c B : ι → ℝ) (hc : ∀ i, |c i| ≤ B i)
    (hu : UnifSym S A u) : UnifSym S (fun i => B i * A i) (fun i z => c i • u i z) :=
  have hB : ∀ i, 0 ≤ B i := fun i => (abs_nonneg _).trans (hc i)
  bilin hS (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G) hB
    (const c ⟨1, zero_le_one, fun i => by simpa using hc i⟩ hB) hu

/-- Composition: the inner functions need bounds for the derivatives of order at least one only. -/
theorem comp (hS : ∀ i, IsOpen (S i)) {S' : ι → Set V} (hS' : ∀ i, IsOpen (S' i)) {φ : ι → E → V}
    {g : ι → V → G} (hA : ∀ i, 0 ≤ A i) (hg : UnifSym S' A g) (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) (S i))
    (hd : UnifSym S (fun _ => 1) (fun i => _root_.fderiv ℝ (φ i)))
    (hm : ∀ i, MapsTo (φ i) (S i) (S' i)) : UnifSym S A (fun i z => g i (φ i z)) := by
  refine ⟨fun i => (hg.smooth i).comp (hφ i) (hm i), fun j => ?_⟩
  choose C hC hb using hg.bound
  choose D hD hbd using hd.bound
  set C₀ : ℝ := ∑ m ∈ Finset.range (j + 1), C m with hC₀
  set D₀ : ℝ := 1 + ∑ m ∈ Finset.range (j + 1), D m with hD₀
  have hC₀0 : 0 ≤ C₀ := Finset.sum_nonneg fun m _ => hC m
  have hD₀1 : 1 ≤ D₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun m _ => hD m)
  refine ⟨(j.factorial : ℝ) * C₀ * D₀ ^ j, by positivity, fun i z hz => ?_⟩
  have h1 := norm_iteratedFDerivWithin_comp_le (hg.smooth i) (hφ i) (n := j) (mod_cast le_top)
    (hS' i).uniqueDiffOn (hS i).uniqueDiffOn (hm i) hz (C := C₀ * A i) (D := D₀)
    (fun m hmj => by
      rw [iteratedFDerivWithin_of_isOpen m (hS' i) (hm i hz)]
      refine (hb m i _ (hm i hz)).trans (mul_le_mul_of_nonneg_right ?_ (hA i))
      exact Finset.single_le_sum (f := C) (fun m _ => hC m) (Finset.mem_range.2 (by omega)))
    (fun m hm1 hmj => by
      rw [iteratedFDerivWithin_of_isOpen m (hS i) hz]
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [← norm_iteratedFDeriv_fderiv]
      refine (hbd m i z hz).trans ?_
      rw [mul_one]
      refine le_trans ?_ (le_self_pow₀ hD₀1 (by omega))
      have := Finset.single_le_sum (f := D) (fun m _ => hD m)
        (Finset.mem_range.2 (show m < j + 1 by omega))
      linarith)
  rw [iteratedFDerivWithin_of_isOpen j (hS i) hz] at h1
  refine h1.trans (le_of_eq ?_)
  ring

end UnifSym

end ReverseSquareKnapp
