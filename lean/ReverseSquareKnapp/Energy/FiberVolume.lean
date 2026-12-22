-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.FiberAlgebra
public import ReverseSquareKnapp.Energy.Torus
public import ReverseSquareKnapp.Energy.FiberVolume.Reference

/-! # Geometry of the fibers: change of variables and volumes -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

namespace FiberAlg

/-! ### Coordinates of a joined point -/

lemma auxPart_joinSlot_zero {m : ℕ} (z : Space 3) (Y : Slot m) :
    auxPart (joinSlot z Y) 0 = ⟨z 1, z 2⟩ := rfl

lemma auxPart_joinSlot_succ {m : ℕ} (z : Space 3) (Y : Slot m) (i : Fin m) :
    auxPart (joinSlot z Y) i.succ = auxPart Y i := rfl

lemma norm_time (z : Space 3) : ‖(⟨z 1, z 2⟩ : ℂ)‖ = axisDist z := by
  rw [axisDist, Complex.norm_def, Complex.normSq_apply]
  simp [sq]

/-- `L` on the ball of radius `ϱ`, zero outside. -/
noncomputable def cutL (L : CSpace d → ℂ) (ϱ : ℝ) : CSpace d → ℂ := by
  classical exact (Metric.ball (0 : CSpace d) ϱ).piecewise L 0

lemma cutL_eq (L : CSpace d → ℂ) {ϱ : ℝ} {W : CSpace d} (hW : ‖W‖ < ϱ) : cutL L ϱ W = L W := by
  classical exact piecewise_eq_of_mem _ _ _ (mem_ball_zero_iff.2 hW)

lemma measurable_cutL {L : CSpace d → ℂ} {ϱ : ℝ} (hL : ContinuousOn L (Metric.ball 0 ϱ)) :
    Measurable (cutL L ϱ) := by
  classical exact hL.measurable_piecewise continuousOn_const measurableSet_ball

lemma refForm_eq (w₀ : ℝ) (Y : Slot (d + 1)) :
    refForm w₀ Y = ‖slopePart Y‖ ^ 2 / w₀ ^ 2 + 100 * ‖auxPart Y (Fin.last d)‖ ^ 2 := by
  rw [refForm, EuclideanSpace.norm_sq_eq]
  rfl

lemma slopeVar_join {z : Space 3} (hz : (⟨z 1, z 2⟩ : ℂ) ≠ 0) (b : ℝ) (g : CSpace d → ℂ)
    (Y : Slot (d + 1)) : slopeVar (joinSlot z (fibMap ⟨z 1, z 2⟩ b g Y)) = slopePart Y := by
  ext j
  change auxPart (joinSlot z _) j.castSucc.succ / auxPart (joinSlot z _) 0 = auxPart Y j.castSucc
  rw [auxPart_joinSlot_zero, auxPart_joinSlot_succ, auxPart_fibMap_castSucc,
    mul_div_cancel_left₀ _ hz]

/-- The defining function in the coordinates `(X, W, Q)`. -/
lemma wall_join {S : Setup d} {ϱ : ℝ} (hb : S.b ≠ 0) {z : Space 3} (hz : (⟨z 1, z 2⟩ : ℂ) ≠ 0)
    {Y : Slot (d + 1)} (hY : ‖slopePart Y‖ < ϱ) :
    S.wall (joinSlot z (fibMap ⟨z 1, z 2⟩ S.b (cutL S.L ϱ) Y)) = refForm S.w₀ Y - 1 := by
  have hb' : (S.b : ℂ) ≠ 0 := by exact_mod_cast hb
  have h1 : S.qVar (joinSlot z (fibMap ⟨z 1, z 2⟩ S.b (cutL S.L ϱ) Y)) =
      auxPart Y (Fin.last d) := by
    rw [Setup.qVar, passiveVar, slopeVar_join hz, tauOf, auxPart_joinSlot_zero,
      auxPart_joinSlot_succ, auxPart_fibMap_last, cutL_eq S.L hY, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hb']
  rw [Setup.wall, h1, slopeVar_join hz, refForm_eq]

/-- Outside the ball of radius `ϱ` both functions are positive. -/
lemma wall_join_cases {S : Setup d} {ϱ : ℝ} (hw₀ : 0 < S.w₀) (hϱ : S.w₀ < ϱ) (hb : S.b ≠ 0)
    {z : Space 3} (hz : (⟨z 1, z 2⟩ : ℂ) ≠ 0) (Y : Slot (d + 1)) :
    S.wall (joinSlot z (fibMap ⟨z 1, z 2⟩ S.b (cutL S.L ϱ) Y)) = refForm S.w₀ Y - 1 ∨
      (0 < S.wall (joinSlot z (fibMap ⟨z 1, z 2⟩ S.b (cutL S.L ϱ) Y)) ∧
        0 < refForm S.w₀ Y - 1) := by
  rcases lt_or_ge ‖slopePart Y‖ ϱ with h | h
  · exact Or.inl (wall_join hb hz h)
  · right
    have h1 : 1 < ‖slopePart Y‖ ^ 2 / S.w₀ ^ 2 := by
      rw [one_lt_div (by positivity)]
      exact pow_lt_pow_left₀ (hϱ.trans_le h) hw₀.le two_ne_zero
    rw [Setup.wall, slopeVar_join hz, refForm_eq]
    constructor <;> nlinarith [sq_nonneg ‖auxPart Y (Fin.last d)‖,
      sq_nonneg ‖S.qVar (joinSlot z (fibMap ⟨z 1, z 2⟩ S.b (cutL S.L ϱ) Y))‖]

/-- Bounds on the closed fibers. -/
lemma bounds_of_wall_le {S : Setup d} (hw₀ : 0 < S.w₀) {x : Slot (d + 2)} (hx : S.wall x ≤ 0) :
    ‖slopeVar x‖ ≤ S.w₀ ∧ ‖S.qVar x‖ ≤ 1 / 10 := by
  rw [Setup.wall] at hx
  have h1 : 0 ≤ ‖slopeVar x‖ ^ 2 / S.w₀ ^ 2 := by positivity
  have h2 : 0 ≤ ‖S.qVar x‖ ^ 2 := by positivity
  constructor
  · have h3 : ‖slopeVar x‖ ^ 2 / S.w₀ ^ 2 ≤ 1 := by linarith
    rw [div_le_one (by positivity)] at h3
    exact (sq_le_sq₀ (norm_nonneg _) hw₀.le).1 h3
  · refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    linarith

lemma b_le_one {S : Setup d} (hh : 0 < S.h) (h1 : S.h ≤ 1) (hε : S.ε ≤ 1) : S.b ≤ 1 :=
  Real.rpow_le_one hh.le h1 (by linarith)

/-- The adjoint of the fiber Jacobian is injective. -/
lemma fiberJac_adjoint_injective {S : Setup d} {ϱ : ℝ}
    (hL : ContDiffOn ℂ ∞ S.L (Metric.ball 0 ϱ)) {x : Slot (d + 2)} (hw : tauOf x ≠ 0)
    (hW : ‖slopeVar x‖ < ϱ) (h₀ : S.w₀ ≠ 0) (hb : S.b ≠ 0) {v : Fin (d + 1) → ℍ[ℝ]}
    (h : (fiberJac S x)ᴴ *ᵥ v = 0) : v = 0 := by
  have hentry : ∀ i : Fin (d + 1), ∑ ν, star (jac S x ν i.succ) * v ν = 0 := fun i => congrFun h i
  have h1 : v (Fin.last d) = 0 := by
    have h2 := hentry (Fin.last d)
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add, jac_last hL hw hW] at h2
    · refine (mul_eq_zero.1 h2).resolve_left ?_
      rw [star_eq_zero, smul_eq_zero, embK_eq_zero]
      simp [passiveDiff, hb]
    · intro j _
      rw [jac_castSucc_succ hw, ite_eq_right (Fin.castSucc_ne_last j), star_zero, zero_mul]
  ext1 ν
  refine Fin.lastCases h1 (fun j => ?_) ν
  have h2 := hentry j.castSucc
  rw [Fin.sum_univ_castSucc, h1, mul_zero, add_zero, Finset.sum_eq_single j,
    jac_castSucc_succ hw, ite_eq_left rfl] at h2
  · refine (mul_eq_zero.1 h2).resolve_left ?_
    rw [star_eq_zero, embK_eq_zero]
    simp [h₀, hw]
  · intro k _ hk
    rw [jac_castSucc_succ hw, ite_eq_right (by simpa using hk), star_zero, zero_mul]
  · simp

lemma isBounded_of_coord {ι : Type*} [Fintype ι] {s : Set (EuclideanSpace ℝ ι)} (C : ℝ)
    (h : ∀ x ∈ s, ∀ i, |x i| ≤ C) : Bornology.IsBounded s := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ ι))
    (r := √(∑ _i : ι, C ^ 2))).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h x hx i) 2

end FiberAlg

namespace Setup

open FiberAlg

/-- The fiber over `z` in the coordinates `(X, W, Q)`: `P = τ W`, `Z = τ L(W) + b Q`. -/
noncomputable def fiberMap (S : Setup d) (z : Space 3) (Y : Slot (d + 1)) : Slot (d + 1) :=
  let τ : ℂ := ⟨z 1, z 2⟩
  let W : CSpace d := WithLp.toLp 2 fun j => auxPart Y j.castSucc
  let P : Fin (d + 1) → ℂ :=
    Fin.snoc (fun j => τ * W j) (τ * S.L W + (S.b : ℂ) * auxPart Y (Fin.last d))
  WithLp.toLp 2 fun p => ![Y (p.1, 0), (P p.1).re, (P p.1).im] p.2

/-- One period of the fixed ellipsoid `|W|²/w₀² + 100 |Q|² < 1`. -/
def refSet (S : Setup d) : Set (Slot (d + 1)) :=
  {Y | posPart Y ∈ torusCell S.O S.ℓ ∧
    (∑ j : Fin d, ‖auxPart Y j.castSucc‖ ^ 2) / S.w₀ ^ 2 +
      100 * ‖auxPart Y (Fin.last d)‖ ^ 2 - 1 < 0}

lemma fiberMap_eq (S : Setup d) (z : Space 3) {ϱ : ℝ} {Y : Slot (d + 1)}
    (hY : ‖slopePart Y‖ < ϱ) : S.fiberMap z Y = fibMap ⟨z 1, z 2⟩ S.b (cutL S.L ϱ) Y := by
  rw [fibMap, cutL_eq S.L hY]
  rfl

/-- The preimage of a sublevel piece of a fiber. -/
lemma preimage_fiber {P : Params} (hP : P.Valid) {h₀ : ℝ} {S : Setup d} (hS : S.Meets P h₀)
    {z : Space 3} (hz : z ∈ S.times) (p : ℝ → Prop) (hp : ∀ r, 0 < r → ¬p r) :
    fibMap ⟨z 1, z 2⟩ S.b (cutL S.L P.ϱ) ⁻¹'
        {Y | posPart Y ∈ torusCell S.O S.ℓ ∧ p (S.wall (joinSlot z Y))} =
      {Y | posPart Y ∈ torusCell S.O S.ℓ ∧ p (refForm S.w₀ Y - 1)} := by
  have hb := b_pos hS.h_pos
  have hw₀ : 0 < S.w₀ := hS.w₀_eq ▸ hP.w₀_pos
  have hϱ : S.w₀ < P.ϱ := by
    have h1 := hP.w₀_ϱ
    rw [← hS.w₀_eq] at h1
    linarith
  have hτ : (⟨z 1, z 2⟩ : ℂ) ≠ 0 := by
    rw [← norm_pos_iff, norm_time]
    exact hb.trans hz.1
  ext Y
  simp only [mem_preimage, mem_ofPred_eq, posPart_fibMap]
  refine and_congr_right fun _ => ?_
  rcases wall_join_cases (S := S) hw₀ hϱ hb.ne' hτ Y with h | h
  · rw [h]
  · exact iff_of_false (hp _ h.1) (hp _ h.2)

lemma refSet_eq (S : Setup d) :
    S.refSet = {Y | posPart Y ∈ torusCell S.O S.ℓ ∧ refForm S.w₀ Y - 1 < 0} := rfl

/-- The change of variables on a fiber; the Jacobian is `s^{2d} b²`. -/
theorem setIntegral_fiber {P : Params} (hP : P.Valid) {h₀ : ℝ} {S : Setup d} (hS : S.Meets P h₀)
    {z : Space 3} (hz : z ∈ S.times) (G : Slot (d + 1) → ℝ) :
    ∫ Y in fiberSet S.O S.ℓ S.wall z, G Y =
      axisDist z ^ (2 * d) * S.b ^ 2 * ∫ Y in S.refSet, G (S.fiberMap z Y) := by
  have hb := b_pos hS.h_pos
  have hw₀ : 0 < S.w₀ := hS.w₀_eq ▸ hP.w₀_pos
  have hτ : (⟨z 1, z 2⟩ : ℂ) ≠ 0 := by
    rw [← norm_pos_iff, norm_time]
    exact hb.trans hz.1
  have hg := measurable_cutL hS.chart.holomorphic.continuousOn
  have hpre := preimage_fiber hP hS hz (fun r => r < 0) fun r hr => not_lt.2 hr.le
  rw [setIntegral_eq_fibMap hτ hb.ne' hg, norm_time]
  congr 1
  have h1 : fibMap ⟨z 1, z 2⟩ S.b (cutL S.L P.ϱ) ⁻¹' fiberSet S.O S.ℓ S.wall z = S.refSet := hpre
  rw [h1]
  have hmeas : MeasurableSet S.refSet :=
    (continuous_posPart_slot.measurable (measurableSet_torusCell S.O S.ℓ)).inter
      (((continuous_refForm S.w₀).sub continuous_const).measurable measurableSet_Iio)
  refine setIntegral_congr_fun hmeas fun Y hY => ?_
  have h2 : refForm S.w₀ Y - 1 < 0 := hY.2
  have h3 : ‖slopePart Y‖ < P.ϱ := by
    rw [refForm_eq] at h2
    have h4 : ‖slopePart Y‖ ^ 2 / S.w₀ ^ 2 < 1 := by
      nlinarith [sq_nonneg ‖auxPart Y (Fin.last d)‖]
    rw [div_lt_one (by positivity)] at h4
    have h5 := (sq_lt_sq₀ (norm_nonneg _) hw₀.le).1 h4
    have h6 := hP.w₀_ϱ
    rw [← hS.w₀_eq] at h6
    linarith
  simp only [S.fiberMap_eq z h3]

/-- The Jacobian is at most `3^{2d}`. -/
lemma jacobian_le {P : Params} (hP : P.Valid) {S : Setup d} (hS : S.Meets P 1)
    {z : Space 3} (hz : z ∈ S.times) :
    axisDist z ^ (2 * d) * S.b ^ 2 ≤ 3 ^ (2 * d) := by
  have hb := b_pos hS.h_pos
  have h1 : S.b ≤ 1 := b_le_one hS.h_pos hS.h_lt.le (by
    rw [hS.ε_eq]
    linarith [hP.ε_lt])
  have h2 : axisDist z ^ (2 * d) ≤ 3 ^ (2 * d) :=
    pow_le_pow_left₀ (hb.trans hz.1).le hz.2.le _
  have h3 : S.b ^ 2 ≤ 1 := pow_le_one₀ hb.le h1
  calc axisDist z ^ (2 * d) * S.b ^ 2 ≤ 3 ^ (2 * d) * 1 :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = _ := mul_one _

/-- The volume of a piece of a fiber. -/
lemma volume_fiber_le {P : Params} (hP : P.Valid) {S : Setup d} (hS : S.Meets P 1)
    {z : Space 3} (hz : z ∈ S.times) (p : ℝ → Prop) (hp : ∀ r, 0 < r → ¬p r) {V : ℝ}
    (hV : volume {Y : Slot (d + 1) | posPart Y ∈ torusCell S.O S.ℓ ∧ p (refForm S.w₀ Y - 1)} ≤
      ENNReal.ofReal V) :
    volume {Y : Slot (d + 1) | posPart Y ∈ torusCell S.O S.ℓ ∧ p (S.wall (joinSlot z Y))} ≤
      ENNReal.ofReal (3 ^ (2 * d) * V) := by
  have hb := b_pos hS.h_pos
  have hτ : (⟨z 1, z 2⟩ : ℂ) ≠ 0 := by
    rw [← norm_pos_iff, norm_time]
    exact hb.trans hz.1
  have hg := measurable_cutL hS.chart.holomorphic.continuousOn
  rw [volume_eq_fibMap hτ hb.ne' hg, norm_time, preimage_fiber hP hS hz p hp,
    ENNReal.ofReal_mul (p := 3 ^ (2 * d)) (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (jacobian_le hP hS hz)) hV

/-- The pieces of the closed domain over compact sets of times are compact modulo periods. -/
lemma isCompact_body {P : Params} (hP : P.Valid) {S : Setup d} (hS : S.Meets P 1)
    {Z : Set (Space 3)} (hZU : Z ⊆ S.times) (hZ : IsCompact Z) :
    IsCompact {x : Slot (d + 2) | timePart x ∈ Z ∧
      posPart (fiberPart x) ∈ closure (torusCell S.O S.ℓ) ∧ S.wall x ≤ 0} := by
  have hw₀ : 0 < S.w₀ := hS.w₀_eq ▸ hP.w₀_pos
  have hb := b_pos hS.h_pos
  have hℓ : 0 < S.ℓ := hS.ℓ_eq ▸ hP.ℓ_pos
  have hbody : ∀ x, timePart x ∈ Z → S.wall x ≤ 0 → x ∈ domain P := fun x h1 h2 =>
    body_subset hP hS ⟨hZU h1, h2⟩
  have hτ : ∀ x : Slot (d + 2), timePart x ∈ Z → tauOf x ≠ 0 := by
    intro x hx
    rw [← norm_pos_iff, norm_tauOf]
    exact hb.trans (hZU hx).1
  have hct : Continuous (timePart : Slot (d + 2) → Space 3) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α =>
      (EuclideanSpace.proj (𝕜 := ℝ) ((0 : Fin (d + 2)), α)).continuous)
  have hcf : Continuous (fiberPart : Slot (d + 2) → Slot (d + 1)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p =>
      (EuclideanSpace.proj (𝕜 := ℝ) (p.1.succ, p.2)).continuous)
  have h1 : IsClosed {x : Slot (d + 2) | timePart x ∈ Z ∧
      posPart (fiberPart x) ∈ closure (torusCell S.O S.ℓ)} :=
    (hZ.isClosed.preimage hct).inter (isClosed_closure.preimage (continuous_posPart_slot.comp hcf))
  have h2 : ContinuousOn (fun x : Slot (d + 2) => ‖slopeVar x‖) {x : Slot (d + 2) | timePart x ∈ Z ∧
      posPart (fiberPart x) ∈ closure (torusCell S.O S.ℓ)} := fun x hx =>
    ((contDiffAt_slopeFn (hτ x hx.1)).continuousAt.comp
      continuous_auxPart_fiberAlgebra.continuousAt).norm.continuousWithinAt
  have h3 := h2.preimage_isClosed_of_isClosed h1 (isClosed_Iic (a := S.w₀))
  have h4 : ContinuousOn S.wall ({x : Slot (d + 2) | timePart x ∈ Z ∧
      posPart (fiberPart x) ∈ closure (torusCell S.O S.ℓ)} ∩
        (fun x : Slot (d + 2) => ‖slopeVar x‖) ⁻¹' Iic S.w₀) := by
    refine (smooth_wall_back hS).1.continuousOn.mono ?_
    rintro x ⟨hx1, hx2⟩
    refine ⟨hτ x hx1.1, lt_of_le_of_lt hx2 ?_⟩
    have h6 := hP.w₀_ϱ
    rw [← hS.w₀_eq] at h6
    linarith
  have h5 := h4.preimage_isClosed_of_isClosed h3 (isClosed_Iic (a := (0 : ℝ)))
  have hcl : IsClosed {x : Slot (d + 2) | timePart x ∈ Z ∧
      posPart (fiberPart x) ∈ closure (torusCell S.O S.ℓ) ∧ S.wall x ≤ 0} := by
    convert h5 using 1
    ext x
    constructor
    · rintro ⟨h6, h7, h8⟩
      exact ⟨⟨⟨h6, h7⟩, (bounds_of_wall_le hw₀ h8).1⟩, h8⟩
    · rintro ⟨⟨⟨h6, h7⟩, _⟩, h8⟩
      exact ⟨h6, h7, h8⟩
  obtain ⟨R, hR⟩ := hZ.isBounded.exists_norm_le
  have hbd : Bornology.IsBounded {x : Slot (d + 2) | timePart x ∈ Z ∧
      posPart (fiberPart x) ∈ closure (torusCell S.O S.ℓ) ∧ S.wall x ≤ 0} := by
    have hM : ∃ M, ∀ x ∈ {x : Slot (d + 2) | timePart x ∈ Z ∧
        posPart (fiberPart x) ∈ closure (torusCell S.O S.ℓ) ∧ S.wall x ≤ 0},
          (∀ a, |x (a, 0)| ≤ M) ∧ ∀ a, ‖auxPart x a‖ ≤ M := by
      set M : ℝ := |R| + √((d + 1 : ℕ) : ℝ) * S.ℓ + 3 + 3 * S.w₀ + S.b + 3 * |P.C 0| with hMdef
      have t1 := abs_nonneg R
      have t2 : 0 ≤ √((d + 1 : ℕ) : ℝ) * S.ℓ := by positivity
      have t3 := abs_nonneg (P.C 0)
      refine ⟨M, fun x hx => ?_⟩
      obtain ⟨hx1, hx2, hx3⟩ := hx
      have hdom := hbody x hx1 hx3
      have hτ3 : ‖tauOf x‖ ≤ 3 := by
        rw [norm_tauOf]
        exact (hZU hx1).2.le
      obtain ⟨hWle, hQle⟩ := bounds_of_wall_le hw₀ hx3
      constructor
      · intro a
        refine Fin.cases ?_ (fun i => ?_) a
        · have h6 : |x (0, 0)| ≤ ‖timePart x‖ := PiLp.norm_apply_le (timePart x) 0
          have h7 := (hR _ hx1).trans (le_abs_self R)
          rw [hMdef]
          linarith
        · have h6 : |x (i.succ, 0)| ≤ ‖posPart (fiberPart x)‖ :=
            PiLp.norm_apply_le (posPart (fiberPart x)) i
          have h7 : ‖posPart (fiberPart x)‖ ≤ √((d + 1 : ℕ) : ℝ) * S.ℓ := by
            have h8 : closure (torusCell S.O S.ℓ) ⊆
                Metric.closedBall 0 (√((d + 1 : ℕ) : ℝ) * S.ℓ) :=
              closure_minimal (fun y hy => mem_closedBall_zero_iff.2
                (norm_le_of_mem_torusCell hℓ.le hy)) Metric.isClosed_closedBall
            exact mem_closedBall_zero_iff.1 (h8 hx2)
          rw [hMdef]
          linarith
      · intro a
        refine Fin.cases ?_ (fun i => ?_) a
        · have h6 : ‖auxPart x 0‖ ≤ 3 := hτ3
          rw [hMdef]
          linarith
        · refine Fin.lastCases ?_ (fun j => ?_) i
          · have h6 : auxPart x (Fin.last d).succ =
                S.qVar x * S.b + tauOf x * S.L (slopeVar x) := by
              have hb' : (S.b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
              rw [qVar, div_mul_cancel₀ _ hb', passiveVar]
              ring
            have h7 : ‖S.L (slopeVar x)‖ ≤ |P.C 0| := by
              have h8 := hS.chart.bound_L 0 (slopeVar x) hdom.2
              rw [norm_iteratedFDeriv_zero] at h8
              exact h8.trans (le_abs_self _)
            have h9 : ‖S.qVar x * S.b‖ ≤ 1 / 10 * S.b := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le]
              exact mul_le_mul_of_nonneg_right hQle hb.le
            have h10 : ‖tauOf x * S.L (slopeVar x)‖ ≤ 3 * |P.C 0| := by
              rw [norm_mul]
              exact mul_le_mul hτ3 h7 (norm_nonneg _) (by norm_num)
            have h11 := norm_add_le (S.qVar x * S.b) (tauOf x * S.L (slopeVar x))
            rw [h6, hMdef]
            linarith
          · have h6 : auxPart x j.castSucc.succ = tauOf x * slopeVar x j := by
              change _ = tauOf x * (auxPart x j.castSucc.succ / tauOf x)
              rw [mul_div_cancel₀ _ hdom.1]
            have h7 : ‖slopeVar x j‖ ≤ S.w₀ := (PiLp.norm_apply_le (slopeVar x) j).trans hWle
            have h8 : ‖tauOf x * slopeVar x j‖ ≤ 3 * S.w₀ := by
              rw [norm_mul]
              exact mul_le_mul hτ3 h7 (norm_nonneg _) (by norm_num)
            rw [h6, hMdef]
            linarith
    obtain ⟨M, hM⟩ := hM
    refine isBounded_of_coord M fun x hx => ?_
    rintro ⟨a, α⟩
    fin_cases α
    · exact (hM x hx).1 a
    · exact (Complex.abs_re_le_norm (auxPart x a)).trans ((hM x hx).2 a)
    · exact (Complex.abs_im_le_norm (auxPart x a)).trans ((hM x hx).2 a)
  exact Metric.isCompact_of_isClosed_isBounded hcl hbd

/-- The fiber gradient of the defining function does not vanish on the wall. -/
lemma fiberGrad_wall_ne {P : Params} (hP : P.Valid) {h₀ : ℝ} {S : Setup d} (hS : S.Meets P h₀)
    {x : Slot (d + 2)} (hx : timePart x ∈ S.times) (hr : S.wall x = 0) :
    fiberGrad S.wall x ≠ 0 := by
  have hw₀ : 0 < S.w₀ := hS.w₀_eq ▸ hP.w₀_pos
  have hb := b_pos hS.h_pos
  have hdom := body_subset hP hS ⟨hx, hr.le⟩
  have hL := hS.chart.holomorphic
  intro h
  rw [fiberGrad_wall hL hdom.1 hdom.2] at h
  have h1 := fiberJac_adjoint_injective hL hdom.1 hdom.2 hw₀.ne' hb.ne'
    ((smul_eq_zero.1 h).resolve_left (by norm_num))
  have h2 : ∀ ν, chartFn S ν (auxPart x) = 0 := by
    intro ν
    have h3 := (mul_eq_zero.1 (congrFun h1 ν)).resolve_right qUnit_one_ne_zero
    exact embK_eq_zero.1 h3
  rw [wall_eq] at hr
  simp [h2] at hr

/-- The region over `b < s < 3`, with volume constant independent of `h`. -/
theorem exists_isRegion (hd : 1 ≤ d) {P : Params} (hP : P.Valid) : ∃ V h₀ : ℝ, 0 ≤ V ∧ 0 < h₀ ∧
    ∀ S : Setup d, S.Meets P h₀ → ∀ D : Set (Slot (d + 2)), IsOpen D → D ⊆ domain P →
      regionBody S.times S.wall ⊆ D → (∀ x ∈ D, ∀ k, x + spaceVec (latticeVec S.O S.ℓ k) ∈ D) →
      IsRegion S.times S.O S.ℓ D S.wall V := by
  have hV0 := refVol_nonneg d P.ℓ P.w₀
  refine ⟨3 ^ (2 * d) * (((d : ℝ) + 1) * refVol d P.ℓ P.w₀), 1, by positivity, one_pos, ?_⟩
  intro S hS D hD hDP hbD hper
  have hw₀ : 0 < S.w₀ := hS.w₀_eq ▸ hP.w₀_pos
  have hℓ : 0 < S.ℓ := hS.ℓ_eq ▸ hP.ℓ_pos
  have hsm := smooth_wall_back hS
  refine
    { isOpen_time := ?_
      period_pos := hℓ
      isOpen := hD
      subset := hbD
      smooth := hsm.1.mono hDP
      periodic := fun x hx k => ⟨hper x hx k, (hsm.2.2.1 x (hDP hx) k).2⟩
      compact := fun Z hZU hZ => isCompact_body hP hS hZU hZ
      fiberGrad_ne := fun x hx hr => fiberGrad_wall_ne hP hS hx hr
      volume_fiber := ?_
      volume_layer := ?_ }
  · have h1 : Continuous axisDist := by
      unfold axisDist
      fun_prop
    exact (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)
  · intro z hz
    refine volume_fiber_le hP hS hz (fun r => r < 0) (fun r hr => not_lt.2 hr.le) ?_
    have h1 : {Y : Slot (d + 1) | posPart Y ∈ torusCell S.O S.ℓ ∧ refForm S.w₀ Y - 1 < 0} ⊆
        refBall S.O S.ℓ S.w₀ 1 := fun Y hY => ⟨hY.1, by linarith [hY.2]⟩
    refine (measure_mono h1).trans ((volume_refBall_one_le S.O hℓ hw₀).trans ?_)
    rw [hS.w₀_eq, hS.ℓ_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  · intro z hz t ht
    rw [mul_assoc]
    refine volume_fiber_le hP hS hz (fun r => -t ≤ r ∧ r ≤ 0) (fun r hr h => ?_) ?_
    · exact absurd h.2 (not_le.2 hr)
    · have h1 := volume_refLayer_le S.O hℓ hw₀ ht
      rw [hS.w₀_eq, hS.ℓ_eq] at h1 ⊢
      exact h1

end Setup

end ReverseSquareKnapp
