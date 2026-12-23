-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Symbol.Unif

/-! # Taylor remainders as functions of the center

For a smooth function `g` and a fixed point `w` the remainders of `g(w)` expanded about `x` have, as
functions of `x`, derivatives that consist of one term. Composed with `x = φ(z)`, where `φ` stays
within `b` of `w` and has derivatives of size `b`, the remainders of order `k` are uniform families of
size `b^k`. -/
@[expose] public section

namespace ReverseSquareKnapp

open Set Filter Topology
open scoped ContDiff

-- needed for the norm on three times nested spaces of linear maps
set_option maxSynthPendingDepth 3

variable {ι E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The remainder of order one. -/
noncomputable def taylorRemOne (g : V → G) (w x : V) : G := g w - g x - fderiv ℝ g x (w - x)

/-- The remainder of order two. -/
noncomputable def taylorRemTwo (g : V → G) (w x : V) : G :=
  g w - g x - fderiv ℝ g x (w - x) - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ g) x (w - x) (w - x)

@[simp] theorem taylorRemOne_self (g : V → G) (w : V) : taylorRemOne g w w = 0 := by
  simp [taylorRemOne]

@[simp] theorem taylorRemTwo_self (g : V → G) (w : V) : taylorRemTwo g w w = 0 := by
  simp [taylorRemTwo]

theorem hasFDerivAt_taylorRemOne {g : V → G} {w x : V} (hg : ContDiffAt ℝ ∞ g x) :
    HasFDerivAt (taylorRemOne g w) (-((fderiv ℝ (fderiv ℝ g) x).flip (w - x))) x := by
  have h1 : HasFDerivAt g (fderiv ℝ g x) x := (hg.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
    ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (fun y : V => w - y) (-ContinuousLinearMap.id ℝ V) x :=
    (hasFDerivAt_id x).const_sub w
  have h4 := ((hasFDerivAt_const (g w) x).sub h1).sub (h2.clm_apply h3)
  refine h4.congr_fderiv ?_
  ext z
  simp

theorem hasFDerivAt_taylorRemTwo {g : V → G} {w x : V} (hg : ContDiffAt ℝ ∞ g x) :
    HasFDerivAt (taylorRemTwo g w)
      (-(1 / 2 : ℝ) • ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x).flip (w - x)).flip (w - x)) x := by
  have hg1 : ContDiffAt ℝ ∞ (fderiv ℝ g) x := hg.fderiv_right (m := ∞) (by simp)
  have hg2 : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ g)) x := hg1.fderiv_right (m := ∞) (by simp)
  have h2 : HasFDerivAt (fderiv ℝ (fderiv ℝ g)) (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) x :=
    (hg2.differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (fun y : V => w - y) (-ContinuousLinearMap.id ℝ V) x :=
    (hasFDerivAt_id x).const_sub w
  have h4 := (hasFDerivAt_taylorRemOne (w := w) hg).sub
    (((h2.clm_apply h3).clm_apply h3).const_smul (1 / 2 : ℝ))
  refine h4.congr_fderiv ?_
  ext z
  have hsym := (hg.isSymmSndFDerivAt (by simp)).eq (w - x) z
  simp only [sub_apply, neg_apply, ContinuousLinearMap.flip_apply, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_neg]
  rw [hsym]
  module

theorem norm_flip_apply_le_symbol (T : V →L[ℝ] V →L[ℝ] G) (x : V) : ‖T.flip x‖ ≤ ‖T‖ * ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [ContinuousLinearMap.flip_apply]
  calc ‖T y x‖ ≤ ‖T‖ * ‖y‖ * ‖x‖ := T.le_opNorm₂ y x
    _ = _ := by ring

theorem norm_flip_flip_apply_le_symbol (T : V →L[ℝ] V →L[ℝ] V →L[ℝ] G) (x : V) :
    ‖(T.flip x).flip x‖ ≤ ‖T‖ * ‖x‖ * ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
  calc ‖T y x x‖ ≤ ‖T y‖ * ‖x‖ * ‖x‖ := (T y).le_opNorm₂ x x
    _ ≤ ‖T‖ * ‖y‖ * ‖x‖ * ‖x‖ := by gcongr; exact T.le_opNorm y
    _ = _ := by ring

/-- Mean value inequality on the segment, for a function that vanishes at `w`. -/
theorem norm_le_of_fderiv_segment_symbol {O : Set V} (hO : Convex ℝ O) {ψ : V → G}
    {ψ' : V → V →L[ℝ] G} {w x : V} (hw : w ∈ O) (hx : x ∈ O)
    (hψ : ∀ y ∈ O, HasFDerivAt ψ (ψ' y) y) (h0 : ψ w = 0) {B : ℝ}
    (hB : ∀ y ∈ O, ‖w - y‖ ≤ ‖w - x‖ → ‖ψ' y‖ ≤ B) : ‖ψ x‖ ≤ B * ‖w - x‖ := by
  have hs : segment ℝ w x ⊆ O := hO.segment_subset hw hx
  have h1 := (convex_segment (𝕜 := ℝ) w x).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := ψ) (f' := ψ') (C := B) (fun y hy => (hψ y (hs hy)).hasFDerivWithinAt)
    (fun y hy => hB y (hs hy) (by
      have := norm_sub_le_of_mem_segment hy
      rwa [norm_sub_rev, norm_sub_rev w x])) (left_mem_segment ℝ w x) (right_mem_segment ℝ w x)
  rwa [h0, sub_zero, norm_sub_rev] at h1

theorem norm_sub_le_of_unif {O : Set V} (hO : Convex ℝ O) (ho : IsOpen O) {g : V → G}
    (hg : ContDiffOn ℝ ∞ g O) {M : ℝ} (hM : ∀ y ∈ O, ‖iteratedFDeriv ℝ 1 g y‖ ≤ M) {w x : V}
    (hw : w ∈ O) (hx : x ∈ O) : ‖g w - g x‖ ≤ M * ‖w - x‖ := by
  have h1 := hO.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := g) (f' := fderiv ℝ g) (C := M)
    (fun y hy => (((hg.contDiffAt (ho.mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt).hasFDerivWithinAt)
    (fun y hy => by simpa using hM y hy) hx hw
  exact h1

theorem norm_taylorRemOne_le {O : Set V} (hO : Convex ℝ O) (ho : IsOpen O) {g : V → G}
    (hg : ContDiffOn ℝ ∞ g O) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y ∈ O, ‖iteratedFDeriv ℝ 2 g y‖ ≤ M)
    {w x : V} (hw : w ∈ O) (hx : x ∈ O) : ‖taylorRemOne g w x‖ ≤ M * ‖w - x‖ ^ 2 := by
  have h1 := norm_le_of_fderiv_segment_symbol hO hw hx (ψ := taylorRemOne g w)
    (fun y hy => hasFDerivAt_taylorRemOne (hg.contDiffAt (ho.mem_nhds hy))) (by simp)
    (B := M * ‖w - x‖) (fun y hy hle => by
      rw [norm_neg]
      refine (norm_flip_apply_le_symbol _ _).trans ?_
      have h2 := hM y hy
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h2
      gcongr)
  calc _ ≤ _ := h1
    _ = _ := by ring

theorem norm_taylorRemTwo_le {O : Set V} (hO : Convex ℝ O) (ho : IsOpen O) {g : V → G}
    (hg : ContDiffOn ℝ ∞ g O) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y ∈ O, ‖iteratedFDeriv ℝ 3 g y‖ ≤ M)
    {w x : V} (hw : w ∈ O) (hx : x ∈ O) : ‖taylorRemTwo g w x‖ ≤ M * ‖w - x‖ ^ 3 := by
  have h1 := norm_le_of_fderiv_segment_symbol hO hw hx (ψ := taylorRemTwo g w)
    (fun y hy => hasFDerivAt_taylorRemTwo (hg.contDiffAt (ho.mem_nhds hy))) (by simp)
    (B := M * ‖w - x‖ * ‖w - x‖) (fun y hy hle => by
      have h2 := hM y hy
      rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h2
      rw [norm_smul]
      have h3 : ‖((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y).flip (w - y)).flip (w - y)‖ ≤
          M * ‖w - x‖ * ‖w - x‖ := by
        refine (norm_flip_flip_apply_le_symbol _ _).trans ?_
        gcongr
      have h6 : ‖-(1 / 2 : ℝ)‖ ≤ 1 := by norm_num
      calc _ ≤ 1 * (M * ‖w - x‖ * ‖w - x‖) := by gcongr
        _ = _ := one_mul _)
  calc _ ≤ _ := h1
    _ = _ := by ring

/-! ### Uniform families -/

section Families

variable {S : ι → Set E} {O : Set V} {g : ι → V → G} {φ : ι → E → V} {w : ι → V} {a b : ι → ℝ}

theorem UnifSym.flip {A : ι → ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hS : ∀ i, IsOpen (S i)) {u : ι → E → V →L[ℝ] F →L[ℝ] G} (hu : UnifSym S A u) :
    UnifSym S A (fun i z => (u i z).flip) :=
  hu.clm (H := F →L[ℝ] V →L[ℝ] G) hS
    ((ContinuousLinearMap.flipₗᵢ ℝ V F G).toContinuousLinearEquiv :
      (V →L[ℝ] F →L[ℝ] G) →L[ℝ] (F →L[ℝ] V →L[ℝ] G))

theorem UnifSym.clm_apply {A A' : ι → ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hS : ∀ i, IsOpen (S i)) (hA : ∀ i, 0 ≤ A i) {u : ι → E → F →L[ℝ] G} {v : ι → E → F}
    (hu : UnifSym S A u) (hv : UnifSym S A' v) :
    UnifSym S (fun i => A i * A' i) (fun i z => u i z (v i z)) :=
  UnifSym.bilin (G := F) hS (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) hA hu hv

/-- The hypotheses on the inner functions `φ i` and the points `w i`: the derivatives of `φ i` have
size `b i ≤ 1`, and `φ i` stays within a multiple of `b i` of `w i`. -/
structure NearFamily (S : ι → Set E) (O : Set V) (φ : ι → E → V) (w : ι → V)
    (b : ι → ℝ) : Prop where
  isOpen : ∀ i, IsOpen (S i)
  isOpen' : IsOpen O
  convex : Convex ℝ O
  mem : ∀ i, w i ∈ O
  mapsTo : ∀ i, MapsTo (φ i) (S i) O
  smooth : ∀ i, ContDiffOn ℝ ∞ (φ i) (S i)
  deriv : UnifSym S b (fun i => fderiv ℝ (φ i))
  nonneg : ∀ i, 0 ≤ b i
  le_one : ∀ i, b i ≤ 1
  near : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ z ∈ S i, ‖w i - φ i z‖ ≤ C * b i

namespace NearFamily

theorem comp (h : NearFamily S O φ w b) (hg : UnifSym (fun _ => O) (fun _ => (1 : ℝ)) g) :
    UnifSym S (fun _ => (1 : ℝ)) (fun i z => g i (φ i z)) :=
  UnifSym.comp h.isOpen (fun _ => h.isOpen') (fun _ => zero_le_one) hg h.smooth
    (h.deriv.mono 1 zero_le_one fun i => by simpa using h.le_one i) h.mapsTo

theorem diff (h : NearFamily S O φ w b) : UnifSym S b (fun i z => w i - φ i z) := by
  refine UnifSym.of_fderiv (fun i => contDiffOn_const.sub (h.smooth i)) h.near ?_
  refine (h.deriv.neg h.isOpen).congr h.isOpen fun i z _ => ?_
  exact fderiv_const_sub (w i)

theorem hasFDerivAt (h : NearFamily S O φ w b) {i : ι} {z : E} (hz : z ∈ S i) :
    HasFDerivAt (φ i) (fderiv ℝ (φ i) z) z :=
  (((h.smooth i).contDiffAt ((h.isOpen i).mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt

/-- The generic step: a function `ψ i` of `x = φ i z` with derivative `Θ i z ∘ Dφ i`, where `Θ` has
size `a`, and with values of size `a b`. -/
theorem step (h : NearFamily S O φ w b) (ha : ∀ i, 0 ≤ a i) {ψ : ι → V → G}
    {Θ : ι → E → V →L[ℝ] G}
    (hs : ∀ i, ContDiffOn ℝ ∞ (fun z => ψ i (φ i z)) (S i)) (hΘ : UnifSym S a Θ)
    (hd : ∀ i, ∀ z ∈ S i, HasFDerivAt (ψ i) (Θ i z) (φ i z))
    (hv : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ z ∈ S i, ‖ψ i (φ i z)‖ ≤ C * (a i * b i)) :
    UnifSym S (fun i => a i * b i) (fun i z => ψ i (φ i z)) := by
  refine UnifSym.of_fderiv hs hv ?_
  refine ((UnifSym.bilin h.isOpen (ContinuousLinearMap.compL ℝ E V G) ha hΘ h.deriv)).congr
    h.isOpen fun i z hz => ?_
  exact ((hd i z hz).comp z (h.hasFDerivAt hz)).fderiv

theorem remZero (h : NearFamily S O φ w b) (hg : UnifSym (fun _ => O) (fun _ => (1 : ℝ)) g) :
    UnifSym S b (fun i z => g i (w i) - g i (φ i z)) := by
  have hg1 := hg.fderiv (fun _ => h.isOpen')
  have h1 := h.step (a := fun _ => 1) (fun _ => zero_le_one) (ψ := fun i x => g i (w i) - g i x)
    (Θ := fun i z => -fderiv ℝ (g i) (φ i z))
    (fun i => contDiffOn_const.sub ((h.comp hg).smooth i)) ((h.comp hg1).neg h.isOpen)
    (fun i z hz => (((hg.smooth i).contDiffAt
      (h.isOpen'.mem_nhds (h.mapsTo i hz))).differentiableAt
        (by simp)).hasFDerivAt.const_sub (g i (w i))) (by
      obtain ⟨C, hC, hn⟩ := h.near
      obtain ⟨M, hM, hb⟩ := hg.bound 1
      refine ⟨M * C, by positivity, fun i z hz => ?_⟩
      refine (norm_sub_le_of_unif h.convex h.isOpen' (hg.smooth i) (M := M)
        (fun y hy => by simpa using hb i y hy) (h.mem i) (h.mapsTo i hz)).trans ?_
      calc M * ‖w i - φ i z‖ ≤ M * (C * b i) := by gcongr; exact hn i z hz
        _ = _ := by ring)
  simpa using h1

theorem remOne (h : NearFamily S O φ w b) (hg : UnifSym (fun _ => O) (fun _ => (1 : ℝ)) g) :
    UnifSym S (fun i => b i ^ 2) (fun i z => taylorRemOne (g i) (w i) (φ i z)) := by
  have ho : ∀ _ : ι, IsOpen O := fun _ => h.isOpen'
  have hg1 := hg.fderiv ho
  have hg2 := hg1.fderiv ho
  have hf2 := (h.comp hg2).flip h.isOpen
  have hΘ := (UnifSym.clm_apply h.isOpen (fun _ => zero_le_one) hf2 h.diff).neg h.isOpen
  have h1 := h.step (a := fun i => 1 * b i) (fun i => by simpa using h.nonneg i)
    (ψ := fun i => taylorRemOne (g i) (w i)) (Θ := _) (fun i => by
      unfold taylorRemOne
      exact (contDiffOn_const.sub ((h.comp hg).smooth i)).sub
        (((h.comp hg1).smooth i).clm_apply (h.diff.smooth i))) hΘ
    (fun i z hz => hasFDerivAt_taylorRemOne
      ((hg.smooth i).contDiffAt (h.isOpen'.mem_nhds (h.mapsTo i hz)))) (by
      obtain ⟨C, hC, hn⟩ := h.near
      obtain ⟨M, hM, hb⟩ := hg.bound 2
      refine ⟨M * C ^ 2, by positivity, fun i z hz => ?_⟩
      refine (norm_taylorRemOne_le h.convex h.isOpen' (hg.smooth i) hM
        (fun y hy => by simpa using hb i y hy) (h.mem i) (h.mapsTo i hz)).trans ?_
      calc M * ‖w i - φ i z‖ ^ 2 ≤ M * (C * b i) ^ 2 := by gcongr; exact hn i z hz
        _ = _ := by ring)
  exact h1.mono 1 zero_le_one fun i => le_of_eq (by ring)

theorem remTwo (h : NearFamily S O φ w b) (hg : UnifSym (fun _ => O) (fun _ => (1 : ℝ)) g) :
    UnifSym S (fun i => b i ^ 3) (fun i z => taylorRemTwo (g i) (w i) (φ i z)) := by
  have ho : ∀ _ : ι, IsOpen O := fun _ => h.isOpen'
  have hg1 := hg.fderiv ho
  have hg2 := hg1.fderiv ho
  have hg3 := hg2.fderiv ho
  have hf3 := (h.comp hg3).flip h.isOpen
  have hf2 := (UnifSym.clm_apply h.isOpen (fun _ => zero_le_one) hf3 h.diff).flip h.isOpen
  have hΘ := (UnifSym.clm_apply h.isOpen (fun i => by simpa using h.nonneg i) hf2 h.diff).clm
    h.isOpen (-(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (V →L[ℝ] G))
  have h1 := h.step (a := fun i => 1 * b i * b i)
    (fun i => by have := h.nonneg i; positivity)
    (ψ := fun i => taylorRemTwo (g i) (w i)) (Θ := _) (fun i => by
      unfold taylorRemTwo
      exact ((contDiffOn_const.sub ((h.comp hg).smooth i)).sub
        (((h.comp hg1).smooth i).clm_apply (h.diff.smooth i))).sub
        (contDiffOn_const.smul ((((h.comp hg2).smooth i).clm_apply (h.diff.smooth i)).clm_apply
          (h.diff.smooth i)))) hΘ
    (fun i z hz => hasFDerivAt_taylorRemTwo
      ((hg.smooth i).contDiffAt (h.isOpen'.mem_nhds (h.mapsTo i hz)))) (by
      obtain ⟨C, hC, hn⟩ := h.near
      obtain ⟨M, hM, hb⟩ := hg.bound 3
      refine ⟨M * C ^ 3, by positivity, fun i z hz => ?_⟩
      refine (norm_taylorRemTwo_le h.convex h.isOpen' (hg.smooth i) hM
        (fun y hy => by simpa using hb i y hy) (h.mem i) (h.mapsTo i hz)).trans ?_
      calc M * ‖w i - φ i z‖ ^ 3 ≤ M * (C * b i) ^ 3 := by gcongr; exact hn i z hz
        _ = _ := by ring)
  exact h1.mono 1 zero_le_one fun i => le_of_eq (by ring)

end NearFamily

end Families

end ReverseSquareKnapp
