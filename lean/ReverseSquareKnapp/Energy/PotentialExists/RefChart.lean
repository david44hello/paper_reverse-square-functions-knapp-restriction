-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.FiberVolume
public import ReverseSquareKnapp.Energy.RegionComparison

/-!
# The fixed reference domain of the fibers and its chart

The map `S.fiberMap z` carries the fixed domain `{refWall < 0}` to the fiber over `z`. Both this map
and its inverse `S.fiberInv` are smooth in all variables.
-/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-! ### Smoothness of the coordinate maps -/

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem contDiffOn_mk_refChart {s : Set E} {f g : E → ℝ} (hf : ContDiffOn ℝ ∞ f s)
    (hg : ContDiffOn ℝ ∞ g s) : ContDiffOn ℝ ∞ (fun x => (⟨f x, g x⟩ : ℂ)) s := by
  have h : (fun x => (⟨f x, g x⟩ : ℂ)) = fun x => (f x : ℂ) + (g x : ℂ) * I :=
    funext fun x => Complex.mk_eq_add_mul_I _ _
  rw [h]
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hf).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn hg).mul contDiffOn_const)

theorem contDiff_coord_refChart {ι : Type*} [Fintype ι] (i : ι) :
    ContDiff ℝ ∞ fun Y : EuclideanSpace ℝ ι => Y i :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i).contDiff

theorem contDiff_auxPart_refChart (i : Fin n) : ContDiff ℝ ∞ fun Y : Slot n => auxPart Y i := by
  rw [← contDiffOn_univ]
  exact contDiffOn_mk_refChart (contDiff_coord_refChart (i, 1)).contDiffOn
    (contDiff_coord_refChart (i, 2)).contDiffOn

theorem contDiff_joinSlot_refChart : ContDiff ℝ ∞ fun q : Space 3 × Slot n => joinSlot q.1 q.2 := by
  rw [contDiff_euclidean]
  rintro ⟨μ, α⟩
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact (contDiff_coord_refChart α).comp contDiff_fst
  · exact (contDiff_coord_refChart (i, α)).comp contDiff_snd

theorem contDiff_parts_refChart :
    ContDiff ℝ ∞ fun x : Slot (n + 1) => (timePart x, fiberPart x) := by
  refine ContDiff.prodMk ?_ ?_
  · rw [contDiff_euclidean]
    exact fun α => contDiff_coord_refChart ((0 : Fin (n + 1)), α)
  · rw [contDiff_euclidean]
    exact fun p => contDiff_coord_refChart (p.1.succ, p.2)

/-- A point given by its real and auxiliary coordinates. -/
def ofCoords (X : Fin n → ℝ) (w : Fin n → ℂ) : Slot n :=
  WithLp.toLp 2 fun p => ![X p.1, (w p.1).re, (w p.1).im] p.2

theorem auxPart_ofCoords_refChart (X : Fin n → ℝ) (w : Fin n → ℂ) (i : Fin n) :
    auxPart (ofCoords X w) i = w i := rfl

theorem ofCoords_self_refChart (Y : Slot n) : ofCoords (fun i => Y (i, 0)) (auxPart Y) = Y := by
  ext ⟨i, α⟩
  fin_cases α <;> rfl

theorem ofCoords_add_realVec_refChart (X : Fin n → ℝ) (w : Fin n → ℂ) (v : Space n) :
    ofCoords (fun i => X i + v i) w = ofCoords X w + realVec v := by
  ext ⟨i, α⟩
  fin_cases α <;> simp [ofCoords, realVec]

theorem contDiffOn_ofCoords_refChart {s : Set E} {X : E → Fin n → ℝ} {w : E → Fin n → ℂ}
    (hX : ∀ i, ContDiffOn ℝ ∞ (fun x => X x i) s) (hw : ∀ i, ContDiffOn ℝ ∞ (fun x => w x i) s) :
    ContDiffOn ℝ ∞ (fun x => ofCoords (X x) (w x)) s := by
  rw [contDiffOn_euclidean]
  rintro ⟨i, α⟩
  fin_cases α
  · exact hX i
  · exact Complex.reCLM.contDiff.comp_contDiffOn (hw i)
  · exact Complex.imCLM.contDiff.comp_contDiffOn (hw i)

theorem auxPart_add_realVec_refChart (Y : Slot n) (v : Space n) (i : Fin n) :
    auxPart (Y + realVec v) i = auxPart Y i := by
  simp [auxPart, realVec]

end Coordinates

/-! ### A vanishing gradient -/

theorem fderiv_eq_zero_of_gradQ_refChart {n : ℕ} {u : Slot n → ℝ} {x : Slot n} (h : gradQ u x = 0) :
    fderiv ℝ u x = 0 := by
  have h1 : ∀ i α, slotDeriv i α u x = 0 := by
    intro i α
    have h2 : gradQ u x i = 0 := congrFun h i
    rw [gradQ, Fin.sum_univ_three] at h2
    have h3 := congrArg QuaternionAlgebra.re h2
    have h4 := congrArg QuaternionAlgebra.imI h2
    have h5 := congrArg QuaternionAlgebra.imJ h2
    simp [slotUnit, qUnit] at h3 h4 h5
    fin_cases α
    · exact h3
    · exact h4
    · exact h5
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin n × Fin 3) ℝ).toBasis.ext fun p => ?_)
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  exact h1 p.1 p.2

/-! ### The reference domain -/

variable {d : ℕ}

/-- The variable `W` of the reference domain. -/
def refSlope (Y : Slot (d + 1)) : CSpace d := WithLp.toLp 2 fun j => auxPart Y j.castSucc

/-- The defining function `|W|²/w₀² + 100 |Q|² - 1` of the reference domain. -/
noncomputable def refWall (w₀ : ℝ) (Y : Slot (d + 1)) : ℝ :=
  ‖refSlope Y‖ ^ 2 / w₀ ^ 2 + 100 * ‖auxPart Y (Fin.last d)‖ ^ 2 - 1

theorem contDiff_refSlope : ContDiff ℝ ∞ (refSlope : Slot (d + 1) → CSpace d) := by
  have h : ContDiff ℝ ∞ fun Y : Slot (d + 1) => fun j : Fin d => auxPart Y j.castSucc :=
    contDiff_pi.2 fun j => contDiff_auxPart_refChart _
  exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℂ).symm.contDiff).comp h

theorem contDiff_refWall (w₀ : ℝ) : ContDiff ℝ ∞ (refWall w₀ : Slot (d + 1) → ℝ) := by
  unfold refWall
  exact (((contDiff_refSlope.norm_sq ℝ).div_const _).add
    (contDiff_const.mul ((contDiff_auxPart_refChart _).norm_sq ℝ))).sub contDiff_const

theorem refWall_add_realVec (w₀ : ℝ) (Y : Slot (d + 1)) (v : Space (d + 1)) :
    refWall w₀ (Y + realVec v) = refWall w₀ Y := by
  simp only [refWall, refSlope, auxPart_add_realVec_refChart]

theorem auxPart_smul_refChart {n : ℕ} (t : ℝ) (Y : Slot n) (i : Fin n) :
    auxPart (t • Y) i = (t : ℂ) * auxPart Y i := by
  apply Complex.ext <;> simp [auxPart]

theorem refWall_smul (w₀ t : ℝ) (Y : Slot (d + 1)) :
    refWall w₀ (t • Y) = t ^ 2 * (refWall w₀ Y + 1) - 1 := by
  have h1 : refSlope (t • Y) = (t : ℂ) • refSlope Y := by
    ext j
    exact auxPart_smul_refChart t Y _
  rw [refWall, refWall, h1, auxPart_smul_refChart, norm_smul, norm_mul, Complex.norm_real, mul_pow,
    mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem isConnected_refWall_neg (w₀ : ℝ) : IsConnected {Y : Slot (d + 1) | refWall w₀ Y < 0} := by
  have h0 : (0 : Slot (d + 1)) ∈ {Y : Slot (d + 1) | refWall w₀ Y < 0} := by
    have h1 := refWall_smul w₀ 0 (0 : Slot (d + 1))
    rw [zero_smul] at h1
    rw [mem_ofPred_eq, h1]
    norm_num
  refine (StarConvex.isPathConnected (a := 0) ?_ h0).isConnected
  rw [starConvex_iff_forall_pos h0]
  intro Y hY a b ha hb hab
  rw [smul_zero, zero_add, mem_ofPred_eq, refWall_smul]
  rw [mem_ofPred_eq] at hY
  have h2 : b ≤ 1 := by linarith
  have h3 : 0 ≤ refWall w₀ Y + 1 := by
    rw [refWall]
    have : 0 ≤ ‖refSlope Y‖ ^ 2 / w₀ ^ 2 + 100 * ‖auxPart Y (Fin.last d)‖ ^ 2 := by positivity
    linarith
  have h4 : b ^ 2 ≤ 1 := by nlinarith
  nlinarith

theorem norm_refSlope_le {w₀ : ℝ} (hw : 0 < w₀) {Y : Slot (d + 1)} (hY : refWall w₀ Y ≤ 0) :
    ‖refSlope Y‖ ≤ w₀ := by
  have h1 : ‖refSlope Y‖ ^ 2 / w₀ ^ 2 ≤ 1 := by
    rw [refWall] at hY
    nlinarith [sq_nonneg ‖auxPart Y (Fin.last d)‖]
  rw [div_le_iff₀ (by positivity), one_mul] at h1
  exact (sq_le_sq₀ (norm_nonneg _) hw.le).1 h1

theorem norm_refLast_le {w₀ : ℝ} {Y : Slot (d + 1)} (hY : refWall w₀ Y ≤ 0) :
    ‖auxPart Y (Fin.last d)‖ ≤ 1 := by
  have h1 : 0 ≤ ‖refSlope Y‖ ^ 2 / w₀ ^ 2 := by positivity
  rw [refWall] at hY
  nlinarith [norm_nonneg (auxPart Y (Fin.last d))]

theorem norm_auxPart_le_of_refWall_refChart {w₀ : ℝ} (hw : 0 < w₀) {Y : Slot (d + 1)}
    (hY : refWall w₀ Y ≤ 0) (i : Fin (d + 1)) : ‖auxPart Y i‖ ≤ max w₀ 1 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact (norm_refLast_le hY).trans (le_max_right _ _)
  · exact ((PiLp.norm_apply_le (refSlope Y) j).trans (norm_refSlope_le hw hY)).trans
      (le_max_left _ _)

theorem gradQ_refWall_ne {w₀ : ℝ} {Y : Slot (d + 1)} (hY : refWall w₀ Y = 0) :
    gradQ (refWall w₀) Y ≠ 0 := by
  intro h
  have h1 := fderiv_eq_zero_of_gradQ_refChart h
  have h2 : HasFDerivAt (refWall w₀) (0 : Slot (d + 1) →L[ℝ] ℝ) ((1 : ℝ) • Y) := by
    rw [one_smul, ← h1]
    exact ((contDiff_refWall w₀).differentiable (by simp) Y).hasFDerivAt
  have h3 : HasDerivAt (fun t : ℝ => t • Y) ((1 : ℝ) • Y) 1 := (hasDerivAt_id (1 : ℝ)).smul_const Y
  have h4 := h2.comp_hasDerivAt (1 : ℝ) h3
  have h5 : HasDerivAt (fun t : ℝ => t ^ 2 * (refWall w₀ Y + 1) - 1) 2 1 := by
    have h6 := (((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (refWall w₀ Y + 1)).sub_const 1
    refine h6.congr_deriv ?_
    rw [hY]
    norm_num
  have h7 : (refWall w₀ ∘ fun t : ℝ => t • Y) = fun t : ℝ => t ^ 2 * (refWall w₀ Y + 1) - 1 :=
    funext fun t => refWall_smul w₀ t Y
  rw [h7] at h4
  have := h4.unique h5
  simp at this

/-! ### The chart of the fibers -/

namespace Setup

variable (S : Setup d)

/-- The auxiliary coordinates of `fiberMap`. -/
noncomputable def fiberAux (z : Space 3) (Y : Slot (d + 1)) : Fin (d + 1) → ℂ :=
  Fin.snoc (fun j => (⟨z 1, z 2⟩ : ℂ) * refSlope Y j)
    ((⟨z 1, z 2⟩ : ℂ) * S.L (refSlope Y) + (S.b : ℂ) * auxPart Y (Fin.last d))

theorem fiberMap_eq_refChart (z : Space 3) (Y : Slot (d + 1)) :
    S.fiberMap z Y = ofCoords (fun i => Y (i, 0)) (S.fiberAux z Y) := rfl

/-- The inverse of `fiberMap`. -/
noncomputable def fiberInv (z : Space 3) (Y : Slot (d + 1)) : Slot (d + 1) :=
  ofCoords (fun i => Y (i, 0))
    (Fin.snoc (fun j => slopeVar (joinSlot z Y) j) (S.qVar (joinSlot z Y)) : Fin (d + 1) → ℂ)

theorem refSlope_fiberInv (z : Space 3) (Y : Slot (d + 1)) :
    refSlope (S.fiberInv z Y) = slopeVar (joinSlot z Y) := by
  ext j
  rw [refSlope, fiberInv]
  simp only [auxPart_ofCoords_refChart, Fin.snoc_castSucc]

theorem auxPart_last_fiberInv (z : Space 3) (Y : Slot (d + 1)) :
    auxPart (S.fiberInv z Y) (Fin.last d) = S.qVar (joinSlot z Y) := by
  rw [fiberInv, auxPart_ofCoords_refChart, Fin.snoc_last]

theorem refWall_fiberInv (z : Space 3) (Y : Slot (d + 1)) :
    refWall S.w₀ (S.fiberInv z Y) = S.wall (joinSlot z Y) := by
  rw [refWall, refSlope_fiberInv, auxPart_last_fiberInv, wall]

theorem slopeVar_fiberMap_refChart {z : Space 3} (hz : (⟨z 1, z 2⟩ : ℂ) ≠ 0) (Y : Slot (d + 1)) :
    slopeVar (joinSlot z (S.fiberMap z Y)) = refSlope Y := by
  ext j
  have h1 : slopeVar (joinSlot z (S.fiberMap z Y)) j =
      S.fiberAux z Y j.castSucc / (⟨z 1, z 2⟩ : ℂ) := rfl
  rw [h1, fiberAux, Fin.snoc_castSucc, mul_div_cancel_left₀ _ hz]

theorem qVar_fiberMap_refChart (hb : S.b ≠ 0) {z : Space 3} (hz : (⟨z 1, z 2⟩ : ℂ) ≠ 0)
    (Y : Slot (d + 1)) :
    S.qVar (joinSlot z (S.fiberMap z Y)) = auxPart Y (Fin.last d) := by
  have h1 : passiveVar S.L (joinSlot z (S.fiberMap z Y)) = S.fiberAux z Y (Fin.last d) -
      (⟨z 1, z 2⟩ : ℂ) * S.L (slopeVar (joinSlot z (S.fiberMap z Y))) := rfl
  rw [qVar, h1, slopeVar_fiberMap_refChart S hz, fiberAux, Fin.snoc_last, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hb)]

theorem wall_fiberMap_refChart (hb : S.b ≠ 0) {z : Space 3} (hz : (⟨z 1, z 2⟩ : ℂ) ≠ 0)
    (Y : Slot (d + 1)) :
    S.wall (joinSlot z (S.fiberMap z Y)) = refWall S.w₀ Y := by
  rw [wall, slopeVar_fiberMap_refChart S hz, qVar_fiberMap_refChart S hb hz, refWall]

theorem fiberInv_fiberMap_refChart (hb : S.b ≠ 0) {z : Space 3} (hz : (⟨z 1, z 2⟩ : ℂ) ≠ 0)
    (Y : Slot (d + 1)) : S.fiberInv z (S.fiberMap z Y) = Y := by
  conv_rhs => rw [← ofCoords_self_refChart Y]
  rw [fiberInv, slopeVar_fiberMap_refChart S hz, qVar_fiberMap_refChart S hb hz]
  congr 1
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    rfl

theorem fiberMap_fiberInv_refChart (hb : S.b ≠ 0) {z : Space 3} (hz : (⟨z 1, z 2⟩ : ℂ) ≠ 0)
    (Y : Slot (d + 1)) : S.fiberMap z (S.fiberInv z Y) = Y := by
  conv_rhs => rw [← ofCoords_self_refChart Y]
  rw [fiberMap_eq_refChart]
  congr 1
  ext i
  rw [fiberAux, refSlope_fiberInv, auxPart_last_fiberInv]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last, qVar, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hb)]
    change (⟨z 1, z 2⟩ : ℂ) * _ + (auxPart Y (Fin.last d) - (⟨z 1, z 2⟩ : ℂ) * _) = _
    ring
  · rw [Fin.snoc_castSucc]
    change (⟨z 1, z 2⟩ : ℂ) * (auxPart Y j.castSucc / (⟨z 1, z 2⟩ : ℂ)) = _
    rw [mul_div_cancel₀ _ hz]

theorem fiberMap_add_realVec_refChart (z : Space 3) (Y : Slot (d + 1)) (v : Space (d + 1)) :
    S.fiberMap z (Y + realVec v) = S.fiberMap z Y + realVec v := by
  rw [fiberMap_eq_refChart, fiberMap_eq_refChart, ← ofCoords_add_realVec_refChart]
  have h1 : S.fiberAux z (Y + realVec v) = S.fiberAux z Y := by
    simp only [fiberAux, refSlope, auxPart_add_realVec_refChart]
  rw [h1]
  congr 1

theorem contDiffOn_fiberMap_refChart {P : Params} (hL : ContDiffOn ℂ ∞ S.L (Metric.ball 0 P.ϱ)) :
    ContDiffOn ℝ ∞ (fun q : Space 3 × Slot (d + 1) => S.fiberMap q.1 q.2)
      {q | ‖refSlope q.2‖ < P.ϱ} := by
  have hτ : ContDiff ℝ ∞ fun q : Space 3 × Slot (d + 1) => (⟨q.1 1, q.1 2⟩ : ℂ) := by
    have h1 : ContDiff ℝ ∞ fun q : Space 3 × Slot (d + 1) => q.1 1 :=
      (contDiff_coord_refChart (1 : Fin 3)).comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun q : Space 3 × Slot (d + 1) => q.1 2 :=
      (contDiff_coord_refChart (2 : Fin 3)).comp contDiff_fst
    rw [← contDiffOn_univ]
    exact contDiffOn_mk_refChart h1.contDiffOn h2.contDiffOn
  have hY : ∀ i, ContDiff ℝ ∞ fun q : Space 3 × Slot (d + 1) => auxPart q.2 i := fun i =>
    (contDiff_auxPart_refChart i).comp contDiff_snd
  refine contDiffOn_ofCoords_refChart (X := fun q : Space 3 × Slot (d + 1) => fun i => q.2 (i, 0))
    (w := fun q => S.fiberAux q.1 q.2) (fun i => ?_) fun i => ?_
  · exact ((contDiff_coord_refChart (i, (0 : Fin 3))).comp contDiff_snd).contDiffOn
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [fiberAux, Fin.snoc_last]
      refine (hτ.contDiffOn.mul ?_).add (contDiff_const.mul (hY _)).contDiffOn
      exact (hL.restrict_scalars ℝ).comp (contDiff_refSlope.comp contDiff_snd).contDiffOn
        fun q hq => by simpa using hq
    · simp only [fiberAux, Fin.snoc_castSucc]
      exact (hτ.mul (hY _)).contDiffOn

theorem contDiffOn_tauOf_refChart (s : Set (Slot (d + 2))) : ContDiffOn ℝ ∞ tauOf s :=
  (contDiff_auxPart_refChart 0).contDiffOn

theorem contDiffOn_slopeVar_refChart (P : Params) :
    ContDiffOn ℝ ∞ (slopeVar : Slot (d + 2) → CSpace d) (domain P) := by
  have h : ContDiffOn ℝ ∞ (fun x : Slot (d + 2) => fun j : Fin d =>
      auxPart x j.castSucc.succ / tauOf x) (domain P) := by
    rw [contDiffOn_pi]
    intro j
    simp only [div_eq_mul_inv]
    exact (contDiff_auxPart_refChart _).contDiffOn.mul
      ((contDiffOn_tauOf_refChart _).inv fun x hx => hx.1)
  exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℂ).symm.contDiff).comp_contDiffOn h

theorem contDiffOn_qVar_refChart {P : Params} (hL : ContDiffOn ℂ ∞ S.L (Metric.ball 0 P.ϱ)) :
    ContDiffOn ℝ ∞ S.qVar (domain P) := by
  unfold qVar passiveVar
  simp only [div_eq_mul_inv]
  refine ((contDiff_auxPart_refChart _).contDiffOn.sub ((contDiffOn_tauOf_refChart _).mul ?_)).mul
    contDiffOn_const
  exact (hL.restrict_scalars ℝ).comp (contDiffOn_slopeVar_refChart P) fun x hx => by
    simpa using hx.2

theorem contDiffOn_fiberInv_refChart {P : Params} (hL : ContDiffOn ℂ ∞ S.L (Metric.ball 0 P.ϱ)) :
    ContDiffOn ℝ ∞ (fun q : Space 3 × Slot (d + 1) => S.fiberInv q.1 q.2)
      {q | joinSlot q.1 q.2 ∈ domain P} := by
  have hj := (contDiff_joinSlot_refChart (n := d + 1)).contDiffOn
    (s := {q | joinSlot q.1 q.2 ∈ domain P})
  refine contDiffOn_ofCoords_refChart (X := fun q : Space 3 × Slot (d + 1) => fun i => q.2 (i, 0))
    (w := fun q => (Fin.snoc (fun j => slopeVar (joinSlot q.1 q.2) j) (S.qVar (joinSlot q.1 q.2)) :
      Fin (d + 1) → ℂ)) (fun i => ?_) fun i => ?_
  · exact ((contDiff_coord_refChart (i, (0 : Fin 3))).comp contDiff_snd).contDiffOn
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact (contDiffOn_qVar_refChart S hL).comp hj fun q hq => hq
    · simp only [Fin.snoc_castSucc]
      have h1 := (contDiffOn_slopeVar_refChart P).comp hj fun q hq => hq
      exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℂ) j).contDiff.comp_contDiffOn h1

end Setup

end ReverseSquareKnapp
