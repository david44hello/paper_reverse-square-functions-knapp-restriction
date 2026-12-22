-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Proofs.Prelude

/-!
# Families of functions with uniform derivative bounds

`UBound U Λ F` says that the functions `F i` are smooth on the open sets `U i`, and that the `j`-th
derivative of `F i` on `U i` is at most `C_j Λ_i^j`, with `C_j` independent of `i`.
-/

@[expose] public section

namespace ReverseSquareKnapp.GaussKer

open Set Filter Topology
open scoped ContDiff

variable {ι E V V' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- Smooth functions on `U i` with `j`-th derivative at most `C_j Λ_i^j`, uniformly in `i`. -/
structure UBound (U : ι → Set E) (Λ : ι → ℝ) (F : ι → E → V) : Prop where
  smooth : ∀ i, ContDiffOn ℝ ∞ (F i) (U i)
  bound : ∀ j : ℕ, ∃ C : ℝ, ∀ i, ∀ x ∈ U i, ‖iteratedFDeriv ℝ j (F i) x‖ ≤ C * Λ i ^ j

/-- A family of numbers chosen for each order has a common nonnegative bound up to a given order. -/
theorem exists_common (C : ℕ → ℝ) (n : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ ∀ j ≤ n, C j ≤ D := by
  refine ⟨1 + ∑ j ∈ Finset.range (n + 1), |C j|, ?_, fun j hj => ?_⟩
  · have : 0 ≤ ∑ j ∈ Finset.range (n + 1), |C j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · have := Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    have h2 := le_abs_self (C j)
    linarith

theorem UBound.mono {U U' : ι → Set E} {Λ Λ' : ι → ℝ} {F : ι → E → V} (hF : UBound U Λ F)
    (hU : ∀ i, U' i ⊆ U i) (hΛ₀ : ∀ i, 0 ≤ Λ i) (hΛ : ∀ i, Λ i ≤ Λ' i) : UBound U' Λ' F := by
  refine ⟨fun i => (hF.smooth i).mono (hU i), fun j => ?_⟩
  obtain ⟨C, hC⟩ := hF.bound j
  refine ⟨|C|, fun i x hx => (hC i x (hU i hx)).trans ?_⟩
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (hΛ₀ i) (hΛ i) j) (pow_nonneg (hΛ₀ i) j)
    (abs_nonneg C)

/-- A fixed smooth function on an open set has bounded derivatives on compact subsets. -/
theorem exists_bound_of_compact {g : E → V} {O K : Set E} (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (hK : IsCompact K) (hKO : K ⊆ O) (j : ℕ) :
    ∃ C : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ j g x‖ ≤ C := by
  have h1 : ContinuousOn (iteratedFDerivWithin ℝ j g O) K :=
    (hg.continuousOn_iteratedFDerivWithin (mod_cast le_top) hO.uniqueDiffOn).mono hKO
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn h1
  refine ⟨C, fun x hx => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen j hO (hKO hx)]
  exact hC x hx

theorem ubound_of_compact {g : E → V} {O K : Set E} (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (hK : IsCompact K) (hKO : K ⊆ O) {U : ι → Set E}
    (hU : ∀ i, U i ⊆ K) : UBound U (fun _ => 1) (fun _ => g) := by
  refine ⟨fun i => hg.mono ((hU i).trans hKO), fun j => ?_⟩
  obtain ⟨C, hC⟩ := exists_bound_of_compact hO hg hK hKO j
  exact ⟨C, fun i x hx => by simpa using hC x (hU i hx)⟩

/-- Composition: the inner family has `j`-th derivatives at most `C_j Λ^j` for `j ≥ 1`, the outer family
has bounded derivatives on the image. -/
theorem UBound.comp {U : ι → Set E} {Λ : ι → ℝ} (hU : ∀ i, IsOpen (U i)) (hΛ : ∀ i, 0 ≤ Λ i)
    {O : ι → Set V} (hO : ∀ i, IsOpen (O i)) {g : ι → V → V'} {F : ι → E → V}
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (O i)) (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (U i))
    (hmaps : ∀ i, ∀ x ∈ U i, F i x ∈ O i)
    (hgb : ∀ j : ℕ, ∃ C : ℝ, ∀ i, ∀ x ∈ U i, ‖iteratedFDeriv ℝ j (g i) (F i x)‖ ≤ C)
    (hFb : ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, ∀ i, ∀ x ∈ U i,
      ‖iteratedFDeriv ℝ j (F i) x‖ ≤ C * Λ i ^ j) :
    UBound U Λ (fun i x => g i (F i x)) := by
  refine ⟨fun i => (hg i).comp (hF i) (hmaps i), fun n => ?_⟩
  choose C hC using hgb
  choose! D hD using hFb
  obtain ⟨C', hC'1, hC'⟩ := exists_common C n
  obtain ⟨D', hD'1, hD'⟩ := exists_common D n
  refine ⟨n.factorial * C' * D' ^ n, fun i x hx => ?_⟩
  have key := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (n := n) (N := ∞) (hg i) (hF i)
    (mod_cast le_top) (hO i).uniqueDiffOn (hU i).uniqueDiffOn (hmaps i) hx (C := C')
    (D := D' * Λ i)
    (fun j hj => by
      rw [iteratedFDerivWithin_of_isOpen j (hO i) (hmaps i x hx)]
      exact (hC j i x hx).trans (hC' j hj))
    (fun j hj1 hj => by
      rw [iteratedFDerivWithin_of_isOpen j (hU i) hx, mul_pow]
      refine (hD j hj1 i x hx).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (hΛ i) j))
      exact (hD' j hj).trans (le_self_pow₀ hD'1 (by omega)))
  rw [iteratedFDerivWithin_of_isOpen n (hU i) hx, mul_pow, ← mul_assoc] at key
  exact key

/-- Composition of two bounded families, with unit scale outside. -/
theorem UBound.comp' {U : ι → Set E} {Λ : ι → ℝ} (hU : ∀ i, IsOpen (U i)) (hΛ : ∀ i, 0 ≤ Λ i)
    {O : ι → Set V} (hO : ∀ i, IsOpen (O i)) {g : ι → V → V'} {F : ι → E → V}
    (hg : UBound O (fun _ => 1) g) (hF : UBound U Λ F)
    (hmaps : ∀ i, ∀ x ∈ U i, F i x ∈ O i) : UBound U Λ (fun i x => g i (F i x)) := by
  refine UBound.comp hU hΛ hO hg.smooth hF.smooth hmaps (fun j => ?_) fun j _ => hF.bound j
  obtain ⟨C, hC⟩ := hg.bound j
  exact ⟨C, fun i x hx => by simpa using hC i _ (hmaps i x hx)⟩

/-- Composition with a fixed function which is smooth near a compact set containing the images. -/
theorem UBound.comp_compact {U : ι → Set E} {Λ : ι → ℝ} (hU : ∀ i, IsOpen (U i))
    (hΛ : ∀ i, 0 ≤ Λ i) {O K : Set V} (hO : IsOpen O) {g : V → V'} {F : ι → E → V}
    (hg : ContDiffOn ℝ ∞ g O) (hK : IsCompact K) (hKO : K ⊆ O) (hF : UBound U Λ F)
    (hmaps : ∀ i, ∀ x ∈ U i, F i x ∈ K) : UBound U Λ (fun i x => g (F i x)) := by
  refine UBound.comp (O := fun _ => O) (g := fun _ => g) hU hΛ (fun _ => hO) (fun _ => hg)
    hF.smooth (fun i x hx => hKO (hmaps i x hx)) (fun j => ?_) fun j _ => hF.bound j
  obtain ⟨C, hC⟩ := exists_bound_of_compact hO hg hK hKO j
  exact ⟨C, fun i x hx => hC _ (hmaps i x hx)⟩

theorem ubound_const {U : ι → Set E} {Λ : ι → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) {c : ι → V} {B : ℝ}
    (hc : ∀ i, ‖c i‖ ≤ B) : UBound U Λ (fun i _ => c i) := by
  refine ⟨fun i => contDiffOn_const, fun j => ⟨|B|, fun i x _ => ?_⟩⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using (hc i).trans (le_abs_self B)
  · rw [iteratedFDeriv_const_of_ne (by omega)]
    simpa using mul_nonneg (abs_nonneg B) (pow_nonneg (hΛ i) j)

theorem UBound.mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {U : ι → Set E} {Λ : ι → ℝ}
    (hU : ∀ i, IsOpen (U i)) (hΛ : ∀ i, 0 ≤ Λ i) {F G : ι → E → A} (hF : UBound U Λ F)
    (hG : UBound U Λ G) : UBound U Λ (fun i x => F i x * G i x) := by
  refine ⟨fun i => (hF.smooth i).mul (hG.smooth i), fun n => ?_⟩
  choose C hC using hF.bound
  choose D hD using hG.bound
  refine ⟨∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * |C j| * |D (n - j)|, fun i x hx => ?_⟩
  have key := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (hF.smooth i) (hG.smooth i)
    (hU i).uniqueDiffOn hx (n := n) (mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen n (hU i) hx] at key
  refine key.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [iteratedFDerivWithin_of_isOpen _ (hU i) hx, iteratedFDerivWithin_of_isOpen _ (hU i) hx]
  have h1 : ‖iteratedFDeriv ℝ j (F i) x‖ ≤ |C j| * Λ i ^ j :=
    (hC j i x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (hΛ i) _))
  have h2 : ‖iteratedFDeriv ℝ (n - j) (G i) x‖ ≤ |D (n - j)| * Λ i ^ (n - j) :=
    (hD _ i x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (hΛ i) _))
  calc (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j (F i) x‖ * ‖iteratedFDeriv ℝ (n - j) (G i) x‖
      ≤ (n.choose j : ℝ) * (|C j| * Λ i ^ j) * (|D (n - j)| * Λ i ^ (n - j)) := by
        have := pow_nonneg (hΛ i) j
        gcongr
    _ = (n.choose j : ℝ) * |C j| * |D (n - j)| * (Λ i ^ j * Λ i ^ (n - j)) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hjn]

theorem UBound.prodMk {U : ι → Set E} {Λ : ι → ℝ} {F : ι → E → V}
    {G : ι → E → V'} (hU : ∀ i, IsOpen (U i)) (hΛ : ∀ i, 0 ≤ Λ i) (hF : UBound U Λ F)
    (hG : UBound U Λ G) :
    UBound U Λ (fun i x => (F i x, G i x)) := by
  refine ⟨fun i => (hF.smooth i).prodMk (hG.smooth i), fun n => ?_⟩
  obtain ⟨C, hC⟩ := hF.bound n
  obtain ⟨D, hD⟩ := hG.bound n
  refine ⟨max C D, fun i x hx => ?_⟩
  have h1 : ContDiffAt ℝ n (F i) x :=
    ((hF.smooth i).contDiffAt ((hU i).mem_nhds hx)).of_le (mod_cast le_top)
  have h2 : ContDiffAt ℝ n (G i) x :=
    ((hG.smooth i).contDiffAt ((hU i).mem_nhds hx)).of_le (mod_cast le_top)
  rw [iteratedFDeriv_prodMk h1 h2 le_rfl]
  have h0 := pow_nonneg (hΛ i) n
  refine (ContinuousMultilinearMap.opNorm_prod _ _).trans_le (max_le ?_ ?_)
  · exact (hC i x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)
  · exact (hD i x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h0)

/-- The derivative of a family with unit scale. -/
theorem UBound.fderiv {U : ι → Set E} (hU : ∀ i, IsOpen (U i)) {F : ι → E → V}
    (hF : UBound U (fun _ => 1) F) : UBound U (fun _ => 1) (fun i => fderiv ℝ (F i)) := by
  refine ⟨fun i => (hF.smooth i).fderiv_of_isOpen (hU i) (by simp), fun n => ?_⟩
  obtain ⟨C, hC⟩ := hF.bound (n + 1)
  refine ⟨C, fun i x hx => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  simpa using hC i x hx

/-- Extension by zero: bounds on an open set containing the closed set off which the function
vanishes are global bounds. -/
theorem UBound.global {U S : ι → Set E} {Λ : ι → ℝ} (hU : ∀ i, IsOpen (U i))
    (hS : ∀ i, IsClosed (S i)) (hSU : ∀ i, S i ⊆ U i) (hΛ : ∀ i, 0 ≤ Λ i) {F : ι → E → V}
    (hF : UBound U Λ F) (hz : ∀ i, ∀ x, x ∉ S i → F i x = 0) :
    UBound (fun _ => univ) Λ F := by
  have hloc : ∀ i x, x ∉ U i → F i =ᶠ[𝓝 x] fun _ => 0 := fun i x hx =>
    Filter.eventually_of_mem ((hS i).isOpen_compl.mem_nhds fun h => hx (hSU i h))
      fun y hy => hz i y hy
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [contDiffOn_univ, contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U i
    · exact (hF.smooth i).contDiffAt ((hU i).mem_nhds hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (hloc i x hx)
  · obtain ⟨C, hC⟩ := hF.bound j
    refine ⟨|C|, fun i x _ => ?_⟩
    have h0 := pow_nonneg (hΛ i) j
    by_cases hx : x ∈ U i
    · exact (hC i x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self C) h0)
    · rw [((hloc i x hx).iteratedFDeriv ℝ j).eq_of_nhds]
      have : ‖iteratedFDeriv ℝ j (fun _ : E => (0 : V)) x‖ = 0 := by
        simp
      rw [this]
      positivity

/-- The derivatives of `t ↦ e^{ct}`. -/
theorem norm_iteratedFDeriv_cexp (c : ℂ) (j : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ j (fun t : ℝ => Complex.exp (c * t)) t‖ = ‖c‖ ^ j * Real.exp (c.re * t) := by
  have h : ∀ j : ℕ, iteratedDeriv j (fun t : ℝ => Complex.exp (c * t)) =
      fun t : ℝ => c ^ j * Complex.exp (c * t) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      ext t
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      rw [(h1.cexp.const_mul (c ^ j)).deriv]
      ring
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, h j, norm_mul, norm_pow, Complex.norm_exp]
  simp

/-- The exponential of a phase whose derivatives of order `j ≥ 1` are at most `C_j Λ^j`, with exponent
bounded above. -/
theorem ubound_cexp {U : ι → Set E} {Λ : ι → ℝ} (hU : ∀ i, IsOpen (U i)) (hΛ : ∀ i, 0 ≤ Λ i)
    {φ : ι → E → ℝ} (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) (U i))
    (hφb : ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, ∀ i, ∀ x ∈ U i,
      ‖iteratedFDeriv ℝ j (φ i) x‖ ≤ C * Λ i ^ j) (c : ℂ) {B : ℝ}
    (hB : ∀ i, ∀ x ∈ U i, c.re * φ i x ≤ B) :
    UBound U Λ (fun i x => Complex.exp (c * φ i x)) := by
  refine UBound.comp (O := fun _ => univ) (g := fun _ (t : ℝ) => Complex.exp (c * t)) hU hΛ
    (fun _ => isOpen_univ) (fun _ => ?_) hφ (fun _ _ _ => mem_univ _) (fun j => ?_) hφb
  · exact (Complex.contDiff_exp.comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff)).contDiffOn
  · refine ⟨‖c‖ ^ j * Real.exp B, fun i x hx => ?_⟩
    rw [norm_iteratedFDeriv_cexp]
    have := Real.exp_le_exp.2 (hB i x hx)
    gcongr

/-- A family with unit scale, multiplied by numbers of size at most `Λ`, has derivatives of order
`j ≥ 1` at most `C_j Λ^j`. -/
theorem UBound.smul_large {U : ι → Set E} {Λ : ι → ℝ} (hU : ∀ i, IsOpen (U i))
    (hΛ : ∀ i, 1 ≤ Λ i) {F : ι → E → V}
    (hF : UBound U (fun _ => 1) F) {q : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (hq : ∀ i, |q i| ≤ A * Λ i) :
    (∀ i, ContDiffOn ℝ ∞ (fun x => q i • F i x) (U i)) ∧
    ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, ∀ i, ∀ x ∈ U i,
      ‖iteratedFDeriv ℝ j (fun x => q i • F i x) x‖ ≤ C * Λ i ^ j := by
  refine ⟨fun i => contDiffOn_const.smul (hF.smooth i), fun j hj => ?_⟩
  obtain ⟨C, hC⟩ := hF.bound j
  refine ⟨A * |C|, fun i x hx => ?_⟩
  have h1 : ContDiffAt ℝ j (F i) x :=
    ((hF.smooth i).contDiffAt ((hU i).mem_nhds hx)).of_le (mod_cast le_top)
  have h2 : iteratedFDeriv ℝ j (fun x => q i • F i x) x = q i • iteratedFDeriv ℝ j (F i) x :=
    iteratedFDeriv_const_smul_apply h1
  rw [h2, norm_smul, Real.norm_eq_abs]
  have h3 : ‖iteratedFDeriv ℝ j (F i) x‖ ≤ |C| := by
    simpa using (hC i x hx).trans (by simpa using le_abs_self C)
  have h0 : 0 ≤ Λ i := by linarith [hΛ i]
  calc |q i| * ‖iteratedFDeriv ℝ j (F i) x‖ ≤ (A * Λ i) * |C| := by
        gcongr
        exact hq i
    _ = A * |C| * Λ i := by ring
    _ ≤ A * |C| * Λ i ^ j := by
        gcongr
        exact le_self_pow₀ (hΛ i) (by omega)

end ReverseSquareKnapp.GaussKer
