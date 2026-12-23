-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Initial.Forms
public import ReverseSquareKnapp.Energy.Initial.FiberInt
public import ReverseSquareKnapp.Energy.Initial.DensityBound
public import ReverseSquareKnapp.Energy.Comparison
public import ReverseSquareKnapp.Energy.Balance

/-! # The barrier with a slowly varying factor -/
@[expose] public section

namespace ReverseSquareKnapp.InitialStep

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

theorem contDiff_joinSlot {m : ℕ} (z : Space 3) : ContDiff ℝ ∞ (joinSlot z : Slot m → Slot (m + 1)) := by
  rw [contDiff_euclidean]
  rintro ⟨i, α⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · exact contDiff_const
  · change ContDiff ℝ ∞ fun Y : Slot m => Y (j, α)
    fun_prop

theorem joinSlot_add_realVec {m : ℕ} (z : Space 3) (Y : Slot m) (v : Space m) :
    joinSlot z (Y + realVec v) = joinSlot z Y + spaceVec v := by
  ext ⟨i, α⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [joinSlot, spaceVec]
  · simp [joinSlot, spaceVec]

theorem posPart_add_realVec {m : ℕ} (Y : Slot m) (v : Space m) :
    posPart (Y + realVec v) = posPart Y + v := by
  ext i
  simp [posPart, realVec]

/-- Every point is moved into the cell by a lattice vector. -/
theorem exists_mem_cell {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) {ℓ : ℝ} (hℓ : 0 < ℓ) (X : Space n) :
    ∃ k : Fin n → ℤ, X + latticeVec O ℓ k ∈ torusCell O ℓ := by
  refine ⟨fun i => -⌊O.symm X i / ℓ⌋, O.symm X + WithLp.toLp 2 fun i => ℓ * ((-⌊O.symm X i / ℓ⌋ : ℤ) : ℝ),
    fun i => ?_, ?_⟩
  · have h2 := Int.floor_le (O.symm X i / ℓ)
    have h3 := Int.lt_floor_add_one (O.symm X i / ℓ)
    rw [le_div_iff₀ hℓ] at h2
    rw [div_lt_iff₀ hℓ] at h3
    simp only [PiLp.add_apply, Int.cast_neg, mem_Ico]
    constructor <;> linarith
  · rw [map_add, LinearIsometryEquiv.apply_symm_apply]
    rfl

theorem isHermitian_hess_mul {m : ℕ} {u v : Slot m → ℝ} {x : Slot m} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) : (hessQ (fun y => u y * v y) x).IsHermitian :=
  hessQ_isHermitian (hu.mul hv)

/-- The lower bound of the Hessian of the barrier at one point, as a form. -/
theorem qPos_barrier {m : ℕ} {R V : Slot m → ℝ} {Y : Slot m} (hR : ContDiffAt ℝ 2 R Y)
    (hV : ContDiffAt ℝ 2 V Y) {a c₀ C₁ : ℝ} (hR1 : |R Y| ≤ 1) (hV0 : 0 < V Y) (ha : 0 ≤ a)
    (hc₀ : 0 < c₀) (hC₁ : 0 ≤ C₁) (hg : ∀ μ, ‖gradQ V Y μ‖ ≤ 3 * (a * V Y))
    (hh : ∀ μ ν, ‖hessQ V Y μ ν‖ ≤ 9 * (2 * a ^ 2 * V Y))
    (hgR : ∀ y : Fin m → ℍ[ℝ], ‖star (gradQ R Y) ⬝ᵥ y‖ ^ 2 ≤ qForm (hessQ R Y) y)
    (hlow : QPos (hessQ R Y - c₀⁻¹ • (1 : QMat m))) (hsmall : 216 * a ^ 2 * m * c₀ ≤ 1) :
    QPos (C₁ • hessQ (fun y => R y * V y) Y - (C₁ * V Y / (2 * c₀)) • (1 : QMat m)) := by
  refine ⟨(isHermitian_smul _ (isHermitian_hess_mul hR hV)).sub
    (isHermitian_smul _ Matrix.isHermitian_one), fun y => ?_⟩
  have h1 := qForm_smul_one_le hlow y
  have h2 : ∑ i, ‖y i‖ ^ 2 ≤ c₀ * qForm (hessQ R Y) y := by
    rwa [inv_mul_le_iff₀ hc₀] at h1
  have h3 := half_le_product (HV := hessQ V Y) (gV := gradQ V Y) (gR := gradQ R Y) (a := a) hR1 hV0 ha
    (fun i j => (hh i j).trans (by linarith)) (fun i => (hg i).trans (by linarith)) (hgR y) h2 hsmall
  rw [← hessQ_mul hR hV] at h3
  have h4 : qForm (C₁ • hessQ (fun y => R y * V y) Y - (C₁ * V Y / (2 * c₀)) • (1 : QMat m)) y =
      C₁ * qForm (hessQ (fun y => R y * V y) Y) y - C₁ * V Y / (2 * c₀) * ∑ i, ‖y i‖ ^ 2 := by
    have h5 := qForm_add (C₁ • hessQ (fun y => R y * V y) Y - (C₁ * V Y / (2 * c₀)) • (1 : QMat m))
      ((C₁ * V Y / (2 * c₀)) • (1 : QMat m)) y
    rw [sub_add_cancel, qForm_smul, qForm_smul, qForm_one, qNormSq_eq_sum_norm] at h5
    linarith
  rw [h4]
  have h6 : C₁ * V Y / (2 * c₀) * ∑ i, ‖y i‖ ^ 2 ≤ C₁ * (V Y / 2 * qForm (hessQ R Y) y) := by
    calc C₁ * V Y / (2 * c₀) * ∑ i, ‖y i‖ ^ 2
        ≤ C₁ * V Y / (2 * c₀) * (c₀ * qForm (hessQ R Y) y) := by gcongr
      _ = _ := by field_simp
  have h7 := mul_le_mul_of_nonneg_left h3 hC₁
  linarith

/-- The barrier `2 C₀ Q r V ≤ u`. -/
theorem barrier_le {P : Params} (hP : P.Valid) {h₀ : ℝ} {S : Setup d} (hS : S.Meets P h₀)
    {u : Slot (d + 2) → ℝ} (hu : S.IsPotential P u) {Dm : Set (Slot (d + 2))}
    {Vv Pp : ℝ} (hreg : IsRegion S.times S.O S.ℓ Dm S.wall Vv)
    (hw : IsWallFunction S.times S.O S.ℓ Dm S.wall Pp u) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hfib : ∀ x ∈ regionBody S.times S.wall,
      QPos (fiberHess S.wall x - (C₀ * ‖tauOf x‖ ^ 2)⁻¹ • (1 : QMat (d + 1))) ∧
      (∀ y : Fin (d + 1) → ℍ[ℝ], ‖star (fiberGrad S.wall x) ⬝ᵥ y‖ ^ 2 ≤
        qForm (fiberHess S.wall x) y) ∧
      ∃ v : Fin (d + 1) → ℍ[ℝ], fiberHess S.back x = qOuter v ∧ S.lam ≤ ∑ i, ‖v i‖ ^ 2)
    {z : Space 3} (hz : z ∈ S.times) (hs : 0 < axisDist z) {V : Space (d + 1) → ℝ}
    (hV : ContDiff ℝ 2 V) (hV0 : ∀ X, 0 < V X) (hVp : LatticePeriodic S.O S.ℓ V) {a : ℝ} (ha : 0 ≤ a)
    (h1 : ∀ X, ‖fderiv ℝ V X‖ ≤ a * V X)
    (h2 : ∀ X, ‖fderiv ℝ (fderiv ℝ V) X‖ ≤ 2 * a ^ 2 * V X)
    (hsmall : 216 * a ^ 2 * ((d + 1 : ℕ) : ℝ) * (C₀ * axisDist z ^ 2) ≤ 1) {Q : ℝ} (hQ : 1 ≤ Q)
    (hd : 1 ≤ d)
    (hdens : ∀ Y, S.wall (joinSlot z Y) ≤ 0 → S.density (joinSlot z Y) ≤
      Q * (axisDist z)⁻¹ ^ (2 * d) * V (posPart Y) ^ d) :
    ∀ Y, S.wall (joinSlot z Y) ≤ 0 →
      2 * C₀ * Q * (S.wall (joinSlot z Y) * V (posPart Y)) ≤ u (joinSlot z Y) := by
  set s := axisDist z with hsdef
  have hj := contDiff_joinSlot (m := d + 1) z
  have hbody : ∀ {Y : Slot (d + 1)}, S.wall (joinSlot z Y) ≤ 0 →
      joinSlot z Y ∈ regionBody S.times S.wall := fun {Y} hY =>
    ⟨by rw [timePart_joinSlot]; exact hz, hY⟩
  obtain ⟨hsw, hsb, -, -⟩ := Setup.smooth_wall_back hS
  have hdo : IsOpen (Setup.domain (d := d) P) := Setup.isOpen_domain P
  have hdom : ∀ {Y : Slot (d + 1)}, S.wall (joinSlot z Y) ≤ 0 → joinSlot z Y ∈ Setup.domain P :=
    fun hY => Setup.body_subset hP hS (hbody hY)
  have h2inf : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    have h := WithTop.coe_le_coe.2 (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤)
    exact h
  have hj2 : ContDiff ℝ 2 (joinSlot z : Slot (d + 1) → Slot (d + 2)) := hj.of_le h2inf
  -- smoothness at the points of the region
  have cw : ∀ {Y : Slot (d + 1)}, S.wall (joinSlot z Y) ≤ 0 → ContDiffAt ℝ 2 S.wall (joinSlot z Y) :=
    fun hY => (hsw.contDiffAt (hdo.mem_nhds (hdom hY))).of_le h2inf
  have cb : ∀ {Y : Slot (d + 1)}, S.wall (joinSlot z Y) ≤ 0 → ContDiffAt ℝ 2 S.back (joinSlot z Y) :=
    fun hY => (hsb.contDiffAt (hdo.mem_nhds (hdom hY))).of_le h2inf
  have cu : ∀ {Y : Slot (d + 1)}, S.wall (joinSlot z Y) ≤ 0 → ContDiffAt ℝ 2 u (joinSlot z Y) :=
    fun hY => (hw.smooth.contDiffAt (hreg.isOpen.mem_nhds (hreg.subset (hbody hY)))).of_le h2inf
  have cwj : ∀ {Y : Slot (d + 1)}, S.wall (joinSlot z Y) ≤ 0 →
      ContDiffAt ℝ 2 (fun Y => S.wall (joinSlot z Y)) Y := fun {Y} hY =>
    (cw hY).comp Y hj2.contDiffAt
  have cbj : ∀ {Y : Slot (d + 1)}, S.wall (joinSlot z Y) ≤ 0 →
      ContDiffAt ℝ 2 (fun Y => S.back (joinSlot z Y)) Y := fun {Y} hY =>
    (cb hY).comp Y hj2.contDiffAt
  have cuj : ∀ {Y : Slot (d + 1)}, S.wall (joinSlot z Y) ≤ 0 →
      ContDiffAt ℝ 2 (fun Y => u (joinSlot z Y)) Y := fun {Y} hY =>
    (cu hY).comp Y hj2.contDiffAt
  have hVY := fun Y : Slot (d + 1) => comp_posPart_bounds hV Y (h1 _) (h2 _)
  have cV : ContDiff ℝ 2 fun Y : Slot (d + 1) => V (posPart Y) := (hVY 0).1
  set C₁ := 2 * C₀ * Q with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  have hlam : 0 < S.lam := by
    have := hS.h_pos
    rw [Setup.lam]
    positivity
  have c1j : ∀ {Y : Slot (d + 1)}, S.wall (joinSlot z Y) ≤ 0 →
      ContDiffAt ℝ 2 (fun Y => C₁ * (S.wall (joinSlot z Y) * V (posPart Y))) Y := fun {Y} hY =>
    contDiffAt_const.mul ((cwj hY).mul cV.contDiffAt)
  -- the Hessian of the background plus the barrier
  have key : ∀ {Y : Slot (d + 1)}, S.wall (joinSlot z Y) ≤ 0 →
      QPosDef (hessQ (fun Y => S.back (joinSlot z Y) +
        C₁ * (S.wall (joinSlot z Y) * V (posPart Y))) Y) ∧
      S.lam * S.density (joinSlot z Y) ≤ mooreDet (d + 1) (hessQ (fun Y => S.back (joinSlot z Y) +
        C₁ * (S.wall (joinSlot z Y) * V (posPart Y))) Y) := by
    intro Y hY
    obtain ⟨f1, f2, v, f3, f4⟩ := hfib _ (hbody hY)
    rw [norm_tauOf_joinSlot] at f1
    rw [← hessQ_joinSlot (cw hY)] at f1
    have f2' : ∀ y : Fin (d + 1) → ℍ[ℝ],
        ‖star (gradQ (fun Y => S.wall (joinSlot z Y)) Y) ⬝ᵥ y‖ ^ 2 ≤
          qForm (hessQ (fun Y => S.wall (joinSlot z Y)) Y) y := fun y => by
      rw [hessQ_joinSlot (cw hY), gradQ_joinSlot ((cw hY).of_le (by norm_num))]
      exact f2 y
    rw [← hessQ_joinSlot (cb hY)] at f3
    have hR1 : |S.wall (joinSlot z Y)| ≤ 1 := by
      rw [abs_le]
      exact ⟨wall_ge _, hY.trans zero_le_one⟩
    have q1 := qPos_barrier (cwj hY) cV.contDiffAt (C₁ := C₁) (c₀ := C₀ * s ^ 2) hR1 (hV0 _) ha
      (by positivity) hC₁0.le (hVY Y).2.1 (hVY Y).2.2 f2' f1 hsmall
    set c := C₁ * V (posPart Y) / (2 * (C₀ * s ^ 2)) with hc
    have hVpos := hV0 (posPart Y)
    have hc0 : 0 < c := by positivity
    have q2 : hessQ (fun Y => S.back (joinSlot z Y) + C₁ * (S.wall (joinSlot z Y) * V (posPart Y))) Y =
        qOuter v + C₁ • hessQ (fun Y => S.wall (joinSlot z Y) * V (posPart Y)) Y := by
      rw [hessQ_add (cbj hY) (c1j hY), f3, hessQ_const_mul C₁ ((cwj hY).mul cV.contDiffAt)]
    rw [q2]
    constructor
    · have q3 : QPosDef (C₁ • hessQ (fun Y => S.wall (joinSlot z Y) * V (posPart Y)) Y) := by
        refine ⟨isHermitian_smul _ (isHermitian_hess_mul (cwj hY) cV.contDiffAt), fun y hy => ?_⟩
        refine lt_of_lt_of_le ?_ (qForm_smul_one_le q1 y)
        rw [← qNormSq_eq_sum_norm]
        exact mul_pos hc0 (qNormSq_pos hy)
      rw [add_comm (qOuter v)]
      exact q3.add_pos (qPos_qOuter v)
    · refine le_trans ?_ (le_mooreDet_qOuter_add v hc0.le q1)
      have q4 : c = Q * V (posPart Y) * s⁻¹ ^ 2 := by
        rw [hc, hC₁]
        field_simp
      calc S.lam * S.density (joinSlot z Y)
          ≤ S.lam * (Q * s⁻¹ ^ (2 * d) * V (posPart Y) ^ d) := by
            gcongr
            exact hdens Y hY
        _ ≤ S.lam * (Q ^ d * s⁻¹ ^ (2 * d) * V (posPart Y) ^ d) := by
            gcongr
            exact le_self_pow₀ hQ (by omega)
        _ = c ^ d * S.lam := by
            rw [q4, mul_pow, mul_pow, ← pow_mul]
            ring
        _ ≤ _ := by gcongr
  -- comparison
  intro Y₀ hY₀
  have hopen : IsOpen {Y : Slot (d + 1) | S.wall (joinSlot z Y) < 0} := by
    have e1 : {Y : Slot (d + 1) | S.wall (joinSlot z Y) < 0} =
        joinSlot z ⁻¹' (Setup.domain P ∩ S.wall ⁻¹' Iio 0) := by
      ext Y
      exact ⟨fun hY => ⟨hdom (le_of_lt hY), hY⟩, fun hY => hY.2⟩
    rw [e1]
    exact (hsw.continuousOn.isOpen_inter_preimage hdo isOpen_Iio).preimage hj.continuous
  have hcomp : IsCompact {Y : Slot (d + 1) | posPart Y ∈ closure (torusCell S.O S.ℓ) ∧
      S.wall (joinSlot z Y) ≤ 0} := by
    have e1 := hreg.compact {z} (singleton_subset_iff.2 hz) isCompact_singleton
    have hfc : Continuous (fiberPart : Slot (d + 2) → Slot (d + 1)) := by
      unfold fiberPart
      fun_prop
    convert e1.image hfc using 1
    ext Y
    constructor
    · rintro ⟨a1, a2⟩
      exact ⟨joinSlot z Y, ⟨by rw [timePart_joinSlot]; rfl, by rwa [fiberPart_joinSlot], a2⟩,
        fiberPart_joinSlot z Y⟩
    · rintro ⟨x, ⟨a1, a2, a3⟩, rfl⟩
      refine ⟨a2, ?_⟩
      have a4 : timePart x = z := a1
      rw [← a4, joinSlot_parts]
      exact a3
  refine moore_comparison (m := d + 1) (by omega)
    (K := {Y : Slot (d + 1) | S.wall (joinSlot z Y) ≤ 0})
    (G := {Y : Slot (d + 1) | S.wall (joinSlot z Y) < 0})
    (K₀ := {Y : Slot (d + 1) | posPart Y ∈ closure (torusCell S.O S.ℓ) ∧ S.wall (joinSlot z Y) ≤ 0})
    (B := fun Y => S.back (joinSlot z Y))
    (u₁ := fun Y => C₁ * (S.wall (joinSlot z Y) * V (posPart Y)))
    (u₂ := fun Y => u (joinSlot z Y)) (q := fun Y => S.wall (joinSlot z Y))
    hopen (fun Y hY => show S.wall (joinSlot z Y) ≤ 0 from le_of_lt hY) hcomp (fun Y hY => hY.2) ?_
    (fun Y hY => (cbj (le_of_lt hY)).contDiffWithinAt) (fun Y hY => (c1j (le_of_lt hY)).contDiffWithinAt)
    (fun Y hY => (cuj (le_of_lt hY)).contDiffWithinAt) (fun Y hY => (cwj (le_of_lt hY)).contDiffWithinAt)
    (fun Y hY => (c1j hY).continuousAt.continuousWithinAt)
    (fun Y hY => (cuj hY).continuousAt.continuousWithinAt)
    (fun Y hY => (cwj hY).continuousAt.continuousWithinAt) ?_ (fun Y hY => (key (le_of_lt hY)).1)
    ?_ ?_ Y₀ hY₀
  · -- periodicity
    intro Y hY
    obtain ⟨k, hk⟩ := exists_mem_cell S.O hreg.period_pos (posPart Y)
    have hYD := hreg.subset (hbody hY)
    have p1 := hreg.periodic _ hYD k
    have p2 := hw.periodic _ hYD k
    rw [← joinSlot_add_realVec] at p1 p2
    refine ⟨Y + realVec (latticeVec S.O S.ℓ k), ⟨?_, ?_⟩, ?_, p2.2, p1.2⟩
    · rw [posPart_add_realVec]
      exact subset_closure hk
    · rw [p1.2]
      exact hY
    · simp only [p1.2, posPart_add_realVec, hVp (posPart Y) k]
  · intro Y hY
    have := (Setup.null_line hP hS (hdom (le_of_lt hY))).2.2.2.2.2.2.1
    rwa [← hessQ_joinSlot (cw (le_of_lt hY))] at this
  · intro Y hY _
    have e1 : hessQ (fun Y => S.back (joinSlot z Y) + u (joinSlot z Y)) Y =
        fiberHess (fun y => S.back y + u y) (joinSlot z Y) :=
      hessQ_joinSlot (u := fun y => S.back y + u y) ((cb (le_of_lt hY)).add (cu (le_of_lt hY)))
    rw [e1, hu.det_eq _ (hbody (le_of_lt hY))]
    exact (key (le_of_lt hY)).2
  · intro Y hY hY'
    have e1 : S.wall (joinSlot z Y) = 0 := le_antisymm hY (not_lt.1 hY')
    simp only [e1, zero_mul, mul_zero]
    exact (hu.wall_eq _ (hbody hY) e1).ge

end ReverseSquareKnapp.InitialStep
