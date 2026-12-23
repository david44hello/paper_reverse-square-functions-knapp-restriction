-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Region

/-! # First and second derivatives on the wall of a function that vanishes there -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-! ### Functions of one variable -/

lemma eventually_pos_of_deriv_wall {g : ℝ → ℝ} {a : ℝ} (hg : HasDerivAt g a 0) (h0 : g 0 = 0)
    (ha : 0 < a) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g t := by
  have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 hg).mono_left
    (nhdsWithin_mono (0 : ℝ) fun t (ht : 0 < t) => ht.ne')
  filter_upwards [h1.eventually_const_lt ha, self_mem_nhdsWithin] with t ht ht0
  rw [zero_add, h0, sub_zero, smul_eq_mul] at ht
  exact (pos_iff_pos_of_mul_pos ht).1 (inv_pos.2 ht0)

lemma eventually_neg_of_second_deriv_wall {g g' : ℝ → ℝ} {a : ℝ}
    (hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t) (hg' : HasDerivAt g' a 0) (h0 : g 0 = 0)
    (h0' : g' 0 = 0) (ha : a < 0) : ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → g t < 0 := by
  set f : ℝ → ℝ := fun t => -g t + a / 4 * t ^ 2 with hf
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (-g' t + a / 2 * t) t := by
    filter_upwards [hg] with t ht
    have h2 := ht.neg.add (((hasDerivAt_id t).pow 2).const_mul (a / 4))
    refine h2.congr_deriv ?_
    simp
    ring
  have h2 : HasDerivAt (fun t => -g' t + a / 2 * t) (-a + a / 2) 0 := by
    have h3 := hg'.neg.add ((hasDerivAt_id (0 : ℝ)).const_mul (a / 2))
    rw [mul_one] at h3
    exact h3
  have h3 : deriv f =ᶠ[𝓝 0] fun t => -g' t + a / 2 * t := h1.mono fun t ht => ht.deriv
  have h4 : IsLocalMin f 0 := by
    refine isLocalMin_of_deriv_deriv_pos ?_ ?_ h1.self_of_nhds.continuousAt
    · rw [h3.deriv_eq, h2.deriv]
      linarith
    · rw [h3.self_of_nhds]
      simp [h0']
  filter_upwards [h4] with t ht ht0
  have h5 : 0 < t ^ 2 := by positivity
  simp only [hf, h0] at ht
  nlinarith

lemma second_deriv_nonpos_wall {g g' : ℝ → ℝ} {a : ℝ}
    (hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t) (hg' : HasDerivAt g' a 0) (h0 : g 0 = 0)
    (h0' : g' 0 = 0) (hle : ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → g t ≤ 0) : a ≤ 0 := by
  by_contra! ha
  have h1 := eventually_neg_of_second_deriv_wall (g := fun t => -g t) (g' := fun t => -g' t)
    (a := -a) (hg.mono fun t ht => ht.neg) hg'.neg (by simp [h0]) (by simp [h0']) (by linarith)
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), False := by
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, hle.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht1 ht2 ht0
    linarith [ht1 ht0, ht2 ht0]
  exact h2.exists.elim fun _ h => h

/-! ### Curves with a quadratic correction -/

section curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The curve `x + t e + t² w`. -/
def curveWall (x e w : E) (t : ℝ) : E := x + t • e + t ^ 2 • w

lemma curveWall_zero (x e w : E) : curveWall x e w 0 = x := by simp [curveWall]

lemma hasDerivAt_curveWall (x e w : E) (t : ℝ) :
    HasDerivAt (curveWall x e w) (e + (2 * t) • w) t := by
  have h1 := (((hasDerivAt_id t).smul_const e).const_add x).add
    (((hasDerivAt_id t).pow 2).smul_const w)
  refine h1.congr_deriv ?_
  simp

lemma tendsto_curveWall (x e w : E) : Tendsto (curveWall x e w) (𝓝 0) (𝓝 x) := by
  have h := (hasDerivAt_curveWall x e w 0).continuousAt.tendsto
  rwa [curveWall_zero] at h

lemma hasDerivAt_comp_curveWall {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (e w : E) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t => f (curveWall x e w t))
      (fderiv ℝ f (curveWall x e w t) (e + (2 * t) • w)) t := by
  have h1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  filter_upwards [(tendsto_curveWall x e w).eventually h1] with t ht
  exact ht.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_curveWall x e w t)

lemma hasDerivAt_deriv_curveWall {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (e w : E) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (curveWall x e w t) (e + (2 * t) • w))
      (fderiv ℝ (fderiv ℝ f) x e e + 2 * fderiv ℝ f x w) 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ f (curveWall x e w t))
      (fderiv ℝ (fderiv ℝ f) x e) 0 := by
    have h2 := hasDerivAt_curveWall x e w 0
    have h3 := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (curveWall_zero x e w).symm
    rw [mul_zero, zero_smul, add_zero] at h3
    exact h3
  have h4 : HasDerivAt (fun t : ℝ => e + (2 * t) • w) ((2 : ℝ) • w) 0 := by
    have h5 := (((hasDerivAt_id (0 : ℝ)).const_mul 2).smul_const w).const_add e
    simpa using h5
  have h6 := h1.clm_apply h4
  simpa [curveWall_zero] using h6

variable {r u : E → ℝ} {x : E} {P : ℝ}

omit [NormedSpace ℝ E] in
lemma eq_zero_wall (hrx : r x = 0)
    (hle : ∀ᶠ y in 𝓝 x, r y ≤ 0 → P * r y ≤ u y ∧ u y ≤ 0) : u x = 0 := by
  have h := hle.self_of_nhds hrx.le
  rw [hrx, mul_zero] at h
  exact le_antisymm h.2 h.1

lemma hasDerivAt_line_wall {f : E → ℝ} (hf : DifferentiableAt ℝ f x) (e : E) :
    HasDerivAt (fun t : ℝ => f (x + t • e)) (fderiv ℝ f x e) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)

/-- The derivative in an inward direction. -/
lemma fderiv_bounds_wall (hr : DifferentiableAt ℝ r x) (hu : DifferentiableAt ℝ u x)
    (hrx : r x = 0) (hle : ∀ᶠ y in 𝓝 x, r y ≤ 0 → P * r y ≤ u y ∧ u y ≤ 0) {e : E}
    (he : fderiv ℝ r x e < 0) :
    P * fderiv ℝ r x e ≤ fderiv ℝ u x e ∧ fderiv ℝ u x e ≤ 0 := by
  have hux := eq_zero_wall hrx hle
  have hR := hasDerivAt_line_wall hr e
  have hU := hasDerivAt_line_wall hu e
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), r (x + t • e) < 0 := by
    have h1 := eventually_pos_of_deriv_wall hR.neg (by simp [hrx]) (by linarith)
    filter_upwards [h1] with t ht
    simpa using ht
  have hc : Tendsto (fun t : ℝ => x + t • e) (𝓝[>] 0) (𝓝 x) := by
    have h1 : Continuous fun t : ℝ => x + t • e := by fun_prop
    have h2 := h1.tendsto 0
    simp only [zero_smul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hboth := hc.eventually hle
  constructor
  · by_contra! hcon
    have h1 := eventually_pos_of_deriv_wall ((hR.const_mul P).sub hU) (by simp [hrx, hux])
      (sub_pos.2 hcon)
    obtain ⟨t, h2, h3, h4⟩ := (h1.and (hneg.and hboth)).exists
    have := (h4 h3.le).1
    simp only [Pi.sub_apply] at h2
    linarith
  · by_contra! hcon
    have h1 := eventually_pos_of_deriv_wall hU (by simp [hux]) hcon
    obtain ⟨t, h2, h3, h4⟩ := (h1.and (hneg.and hboth)).exists
    linarith [(h4 h3.le).2]

/-- The derivative of `u` is a multiple of the derivative of `r`. -/
lemma fderiv_eq_smul_wall (hr : DifferentiableAt ℝ r x) (hu : DifferentiableAt ℝ u x)
    (hrx : r x = 0) (hgr : fderiv ℝ r x ≠ 0)
    (hle : ∀ᶠ y in 𝓝 x, r y ≤ 0 → P * r y ≤ u y ∧ u y ≤ 0) :
    ∃ (c : ℝ) (ν : E), 0 ≤ c ∧ c ≤ P ∧ fderiv ℝ r x ν = 1 ∧ fderiv ℝ u x = c • fderiv ℝ r x := by
  obtain ⟨ν₀, hν₀⟩ : ∃ ν₀, fderiv ℝ r x ν₀ ≠ 0 := by
    by_contra! h
    exact hgr (ContinuousLinearMap.ext h)
  set ν : E := (fderiv ℝ r x ν₀)⁻¹ • ν₀ with hν
  have hν1 : fderiv ℝ r x ν = 1 := by
    rw [hν, map_smul, smul_eq_mul, inv_mul_cancel₀ hν₀]
  have key : ∀ e, fderiv ℝ r x e < 0 → P * fderiv ℝ r x e ≤ fderiv ℝ u x e ∧
      fderiv ℝ u x e ≤ 0 := fun e he => fderiv_bounds_wall hr hu hrx hle he
  have hker : ∀ e, fderiv ℝ r x e = 0 → fderiv ℝ u x e = 0 := by
    intro e he
    by_contra hne
    have h1 := (key (((fderiv ℝ u x ν + 1) / fderiv ℝ u x e) • e - ν) (by
      rw [map_sub, map_smul, he, hν1]; simp)).2
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h1
    linarith
  have h2 := key (-ν) (by rw [map_neg, hν1]; norm_num)
  rw [map_neg, map_neg, hν1] at h2
  refine ⟨fderiv ℝ u x ν, ν, by linarith [h2.2], by linarith [h2.1], hν1, ?_⟩
  ext y
  have h3 := hker (y - fderiv ℝ r x y • ν) (by rw [map_sub, map_smul, hν1]; simp)
  rw [map_sub, map_smul, smul_eq_mul] at h3
  rw [_root_.smul_apply, smul_eq_mul]
  linarith

/-- On real tangent vectors the second derivatives are proportional with the same factor. -/
lemma second_fderiv_tangent_wall (hr : ContDiffAt ℝ 2 r x) (hu : ContDiffAt ℝ 2 u x)
    (hrx : r x = 0) (hle : ∀ᶠ y in 𝓝 x, r y ≤ 0 → P * r y ≤ u y ∧ u y ≤ 0) {c : ℝ} {ν : E}
    (hP : c ≤ P) (hν : fderiv ℝ r x ν = 1) (hc : fderiv ℝ u x = c • fderiv ℝ r x) {e : E}
    (he : fderiv ℝ r x e = 0) :
    fderiv ℝ (fderiv ℝ u) x e e = c * fderiv ℝ (fderiv ℝ r) x e e := by
  have hux := eq_zero_wall hrx hle
  have hue : fderiv ℝ u x e = 0 := by rw [hc, _root_.smul_apply, he, smul_zero]
  have huν : fderiv ℝ u x ν = c := by rw [hc, _root_.smul_apply, hν, smul_eq_mul, mul_one]
  set a := fderiv ℝ (fderiv ℝ r) x e e with ha
  set b := fderiv ℝ (fderiv ℝ u) x e e with hb
  have key : ∀ δ > 0, b - c * a ≤ c * δ ∧ -((P - c) * δ) ≤ b - c * a := by
    intro δ hδ
    set w : E := (-(a + δ) / 2) • ν with hw
    have hR1 := hasDerivAt_comp_curveWall hr e w
    have hR2 := hasDerivAt_deriv_curveWall hr e w
    have hU1 := hasDerivAt_comp_curveWall hu e w
    have hU2 := hasDerivAt_deriv_curveWall hu e w
    have hrw : fderiv ℝ r x w = -(a + δ) / 2 := by
      rw [hw, map_smul, hν, smul_eq_mul, mul_one]
    have huw : fderiv ℝ u x w = -(a + δ) / 2 * c := by
      rw [hw, map_smul, huν, smul_eq_mul]
    rw [hrw, ← ha] at hR2
    rw [huw, ← hb] at hU2
    have hR0 : fderiv ℝ r (curveWall x e w 0) (e + (2 * 0 : ℝ) • w) = 0 := by
      simp [curveWall_zero, he]
    have hU0 : fderiv ℝ u (curveWall x e w 0) (e + (2 * 0 : ℝ) • w) = 0 := by
      simp [curveWall_zero, hue]
    have hneg := eventually_neg_of_second_deriv_wall hR1 hR2 (by rw [curveWall_zero, hrx]) hR0
      (by linarith)
    have hboth := (tendsto_curveWall x e w).eventually hle
    have h1 := second_deriv_nonpos_wall hU1 hU2 (by rw [curveWall_zero, hux]) hU0 (by
      filter_upwards [hneg, hboth] with t ht1 ht2 ht0
      exact (ht2 (ht1 ht0).le).2)
    have h2 := second_deriv_nonpos_wall
      (g := fun t => P * r (curveWall x e w t) - u (curveWall x e w t))
      (g' := fun t => P * fderiv ℝ r (curveWall x e w t) (e + (2 * t) • w) -
        fderiv ℝ u (curveWall x e w t) (e + (2 * t) • w))
      (by filter_upwards [hR1, hU1] with t ht1 ht2 using (ht1.const_mul P).sub ht2)
      ((hR2.const_mul P).sub hU2) (by simp [curveWall_zero, hrx, hux])
      (by simp only [hR0, hU0]; simp) (by
        filter_upwards [hneg, hboth] with t ht1 ht2 ht0
        linarith [(ht2 (ht1 ht0).le).1])
    constructor <;> nlinarith
  have hc1 : Tendsto (fun δ : ℝ => c * δ) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun δ : ℝ => c * δ := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hc2 : Tendsto (fun δ : ℝ => -((P - c) * δ)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun δ : ℝ => -((P - c) * δ) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h1 : b - c * a ≤ 0 := ge_of_tendsto hc1 (by
    filter_upwards [self_mem_nhdsWithin] with δ hδ using (key δ hδ).1)
  have h2 : 0 ≤ b - c * a := le_of_tendsto hc2 (by
    filter_upwards [self_mem_nhdsWithin] with δ hδ using (key δ hδ).2)
  linarith

/-- A symmetric form that vanishes on the kernel of `l` is a symmetric product with `l`. -/
lemma exists_factor_wall {S : E → E → ℝ} (hadd : ∀ a b y, S (a + b) y = S a y + S b y)
    (hsmul : ∀ (t : ℝ) a y, S (t • a) y = t * S a y) (hsymm : ∀ a b, S a b = S b a) {l : E →L[ℝ] ℝ}
    {ν : E} (hν : l ν = 1) (h0 : ∀ e, l e = 0 → S e e = 0) (y z : E) :
    S y z = (S ν y - 1 / 2 * S ν ν * l y) * l z + l y * (S ν z - 1 / 2 * S ν ν * l z) := by
  have hadd' : ∀ a b y, S y (a + b) = S y a + S y b := fun a b y => by
    rw [hsymm, hadd, hsymm a, hsymm b]
  have hsmul' : ∀ (t : ℝ) a y, S y (t • a) = t * S y a := fun t a y => by
    rw [hsymm, hsmul, hsymm a]
  have hpol : ∀ a b, l a = 0 → l b = 0 → S a b = 0 := by
    intro a b ha hb
    have h1 := h0 (a + b) (by rw [map_add, ha, hb, add_zero])
    rw [hadd, hadd', hadd', h0 a ha, h0 b hb, hsymm b a] at h1
    linarith
  have h1 := hpol (y + (-l y) • ν) (z + (-l z) • ν) (by simp [hν]) (by simp [hν])
  rw [hadd, hadd', hadd', hsmul, hsmul, hsmul', hsmul', hsymm y ν] at h1
  linarith

end curve

/-! ### The quaternionic gradient and Hessian -/

lemma gradQ_smul_of_fderiv_wall {m : ℕ} {r u : Slot m → ℝ} {x : Slot m} {c : ℝ}
    (hc : fderiv ℝ u x = c • fderiv ℝ r x) : gradQ u x = c • gradQ r x := by
  funext μ
  simp only [gradQ, slotDeriv, hc, Pi.smul_apply, Finset.smul_sum, smul_smul]
  rfl

lemma fderiv_ne_zero_of_gradQ_wall {m : ℕ} {r : Slot m → ℝ} {x : Slot m} (hgr : gradQ r x ≠ 0) :
    fderiv ℝ r x ≠ 0 := by
  intro h
  refine hgr (funext fun μ => ?_)
  simp [gradQ, slotDeriv, h]

/-- If `P r ≤ u ≤ 0` on `{r ≤ 0}` near a wall point `x` with `dr(x) ≠ 0`, then `∇u(x) = c ∇r(x)`
with `0 ≤ c ≤ P`. -/
theorem wall_gradient {m : ℕ} {r u : Slot m → ℝ} {x : Slot m} {P : ℝ} (hr : ContDiffAt ℝ 2 r x)
    (hu : ContDiffAt ℝ 2 u x) (hrx : r x = 0) (hgr : gradQ r x ≠ 0)
    (hle : ∀ᶠ y in 𝓝 x, r y ≤ 0 → P * r y ≤ u y ∧ u y ≤ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ P ∧ gradQ u x = c • gradQ r x := by
  obtain ⟨c, -, h1, h2, -, h3⟩ := fderiv_eq_smul_wall (hr.differentiableAt (by simp))
    (hu.differentiableAt (by simp)) hrx (fderiv_ne_zero_of_gradQ_wall hgr) hle
  exact ⟨c, h1, h2, gradQ_smul_of_fderiv_wall h3⟩

lemma slotDeriv_slotDeriv_wall {m : ℕ} {f : Slot m → ℝ} {x : Slot m} (hf : ContDiffAt ℝ 2 f x)
    (μ ν : Fin m) (α β : Fin 3) : slotDeriv μ α (slotDeriv ν β f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single (μ, α) 1)
        (EuclideanSpace.single (ν, β) 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  change fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single (ν, β) 1)) x _ = _
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- At a wall point the Hessian of `u` maps a null vector of `H(r)` that is orthogonal to `G(r)`
into the line of `G(r)`: `D²u - c D²r` vanishes on real tangent vectors. -/
theorem wall_hessian {m : ℕ} {r u : Slot m → ℝ} {x : Slot m} {P : ℝ} (hr : ContDiffAt ℝ 2 r x)
    (hu : ContDiffAt ℝ 2 u x) (hrx : r x = 0) (hgr : gradQ r x ≠ 0)
    (hle : ∀ᶠ y in 𝓝 x, r y ≤ 0 → P * r y ≤ u y ∧ u y ≤ 0) {w : Fin m → ℍ[ℝ]}
    (hw : hessQ r x *ᵥ w = 0) (hgw : star (gradQ r x) ⬝ᵥ w = 0) :
    ∃ c : ℍ[ℝ], hessQ u x *ᵥ w = fun i => gradQ r x i * c := by
  obtain ⟨c, ν, -, hcP, hν, hc⟩ := fderiv_eq_smul_wall (hr.differentiableAt (by simp))
    (hu.differentiableAt (by simp)) hrx (fderiv_ne_zero_of_gradQ_wall hgr) hle
  set S : Slot m → Slot m → ℝ := fun a b =>
    fderiv ℝ (fderiv ℝ u) x a b - c * fderiv ℝ (fderiv ℝ r) x a b with hS
  have hfac := exists_factor_wall (S := S) (l := fderiv ℝ r x) (ν := ν)
    (fun a b y => by simp only [hS, map_add, _root_.add_apply]; ring)
    (fun t a y => by simp only [hS, map_smul, _root_.smul_apply, smul_eq_mul]; ring)
    (fun a b => by
      simp only [hS]
      rw [(hu.isSymmSndFDerivAt (by simp)).eq a b, (hr.isSymmSndFDerivAt (by simp)).eq a b]) hν
    (fun e he => sub_eq_zero.2 (second_fderiv_tangent_wall hr hu hrx hle hcP hν hc he))
  set lam : Slot m → ℝ := fun y => S ν y - 1 / 2 * S ν ν * fderiv ℝ r x y with hlam
  set Λ : Fin m → ℍ[ℝ] := fun μ => ∑ α, lam (EuclideanSpace.single (μ, α) 1) • slotUnit α with hΛ
  have hmat : hessQ u x = c • hessQ r x + vecMulVec Λ (star (gradQ r x)) +
      vecMulVec (gradQ r x) (star Λ) := by
    ext1 μ κ
    have h1 : ∀ α β, slotDeriv μ α (slotDeriv κ β u) x =
        c * slotDeriv μ α (slotDeriv κ β r) x +
          lam (EuclideanSpace.single (μ, α) 1) * slotDeriv κ β r x +
          slotDeriv μ α r x * lam (EuclideanSpace.single (κ, β) 1) := by
      intro α β
      have h2 := hfac (EuclideanSpace.single (μ, α) 1) (EuclideanSpace.single (κ, β) 1)
      rw [slotDeriv_slotDeriv_wall hu, slotDeriv_slotDeriv_wall hr]
      simp only [hS] at h2
      simp only [hlam, hS, slotDeriv]
      linarith
    simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, hessQ, h1, hΛ,
      gradQ, star_sum, Quaternion.star_smul, Finset.sum_mul_sum, smul_mul_smul_comm, add_smul,
      Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  refine ⟨star Λ ⬝ᵥ w, ?_⟩
  rw [hmat, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, hw, smul_zero, zero_add,
    Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec, hgw]
  funext i
  simp

end ReverseSquareKnapp
