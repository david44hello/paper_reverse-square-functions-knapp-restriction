-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Fiber
public import ReverseSquareKnapp.Energy.Cutoff
public import ReverseSquareKnapp.Energy.DefectTwo
public import ReverseSquareKnapp.Energy.CofactorDivergence
public import ReverseSquareKnapp.Energy.Averaging
public import ReverseSquareKnapp.Energy.Current.Periodic
public import ReverseSquareKnapp.Energy.Current.Positive

/-! # The averaged current: positivity, tangency, time entry, divergences -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

namespace CurrentAux

/-- The column `(∂Φ)*`. -/
noncomputable def passiveCol (S : Setup d) (x : Slot (d + 2)) : Fin (d + 2) → ℍ[ℝ] := fun μ =>
  star (embK (passiveDiff S.L x μ))

section

variable {P : Params} {h₀ : ℝ} {S : Setup d}

lemma smoothMat_current (hP : P.Valid) (hS : S.Meets P h₀)
    [IsFiniteMeasure (avgMeasure d S.h S.ρ)] : SmoothMat (Setup.domain P) S.current := by
  intro μ ν
  have hs : ∀ {u : Slot (d + 2) → ℝ} {g : Slot (d + 2) → ℍ[ℝ]}, ContDiffOn ℝ ∞ u (Setup.domain P) →
      ContDiffOn ℝ ∞ g (Setup.domain P) → ContDiffOn ℝ ∞ (fun x => u x • g x) (Setup.domain P) :=
    fun hu hg => hu.smul hg
  exact hs (u := fun _ => S.K) contDiffOn_const
    ((hs (contDiffOn_cut hS) (smoothMat_avgMat hP hS μ ν)).add
      (hs (u := fun _ => S.h ^ (50 * (d + 1))) contDiffOn_const (smoothMat_mooreCof hS μ ν)))

lemma qPos_current (hP : P.Valid) (hS : S.Meets P h₀) [IsFiniteMeasure (avgMeasure d S.h S.ρ)]
    {x : Slot (d + 2)} (hx : x ∈ Setup.domain P) : QPos (S.current x) :=
  (((qPos_avgMat S x).smul (cut_nonneg S x)).add
    ((Setup.null_line hP hS hx).2.1.mooreCof_pos.smul (pow_nonneg hS.h_pos.le _))).smul
      (zero_le_one.trans hS.one_le_K)

lemma current_zero_zero (hP : P.Valid) (hS : S.Meets P h₀)
    [IsFiniteMeasure (avgMeasure d S.h S.ρ)] {x : Slot (d + 2)} (hx : x ∈ Setup.domain P) :
    S.current x 0 0 = ((S.density x : ℝ) : ℍ[ℝ]) := by
  have h1 : mooreCof (hessQ S.wall x) 0 0 =
      ((mooreDet (d + 1) (fiberHess S.wall x) : ℝ) : ℍ[ℝ]) :=
    mooreCof_zero_zero (Setup.null_line hP hS hx).2.1.1
  change S.K • (S.cut x • S.avgMat x 0 0 + S.h ^ (50 * (d + 1)) • mooreCof (hessQ S.wall x) 0 0) = _
  rw [avgMat_zero_zero S hx.1, h1, Setup.density]
  simp only [Quaternion.smul_coe, ← Quaternion.coe_add]

lemma avgMat_mulVec_passiveCol (hS : S.Meets P h₀) [IsFiniteMeasure (avgMeasure d S.h S.ρ)]
    {x : Slot (d + 2)} (hx : x ∈ Setup.domain P) : S.avgMat x *ᵥ passiveCol S x = 0 :=
  avgMat_mulVec_eq_zero S x _ fun a => waveMat_mulVec_passiveDiff hS.chart S.Λ a hx

lemma current_mulVec_passiveCol (hP : P.Valid) (hS : S.Meets P h₀)
    [IsFiniteMeasure (avgMeasure d S.h S.ρ)] {x : Slot (d + 2)} (hx : x ∈ Setup.domain P) :
    S.current x *ᵥ passiveCol S x = 0 := by
  have h1 : mooreCof (hessQ S.wall x) *ᵥ passiveCol S x = 0 :=
    (Setup.null_line hP hS hx).2.2.2.2.2.2.2.2
  rw [Setup.current, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    avgMat_mulVec_passiveCol hS hx, h1]
  simp

lemma qPair_smul_qOuter_eq_zero {m : ℕ} {A : QMat m} {w : Fin m → ℍ[ℝ]} (h : A *ᵥ w = 0) (r : ℝ) :
    qPair A (r • qOuter w) = 0 := by
  have h1 := qPair_sum_smul A (Finset.univ : Finset (Fin 1)) (fun _ => r) (fun _ => qOuter w)
  simp only [Finset.univ_unique, Finset.sum_singleton] at h1
  rw [h1, qPair_qOuter, qForm, h]
  simp

lemma hessQ_normSq_passiveVar (hS : S.Meets P h₀) {x : Slot (d + 2)} (hx : x ∈ Setup.domain P) :
    hessQ (fun y => ‖passiveVar S.L y‖ ^ 2) x = (4 : ℝ) • qOuter (passiveCol S x) :=
  (Setup.passive_calculus hS hx).2

lemma hessQ_back_current (hS : S.Meets P h₀) {x : Slot (d + 2)} (hx : x ∈ Setup.domain P) :
    hessQ S.back x = (S.lam * 4) • qOuter (passiveCol S x) := by
  have h0 : ContDiffAt ℝ ∞ (fun y => ‖passiveVar S.L y‖ ^ 2) x :=
    (contDiffOn_normSq_passiveVar hS).contDiffAt ((Setup.isOpen_domain P).mem_nhds hx)
  have h : ContDiffAt ℝ 2 (fun y => ‖passiveVar S.L y‖ ^ 2) x := h0.of_le contDiff_two_le
  rw [mul_smul, ← hessQ_normSq_passiveVar hS hx]
  exact hessQ_const_mul S.lam h

lemma avgMat_mulVec_gradQ (hS : S.Meets P h₀) [IsFiniteMeasure (avgMeasure d S.h S.ρ)]
    {x : Slot (d + 2)} (hx : x ∈ Setup.domain P) :
    S.avgMat x *ᵥ gradQ (fun y => ‖passiveVar S.L y‖ ^ 2) x = 0 := by
  rw [(Setup.passive_calculus hS hx).1]
  have h := avgMat_mulVec_passiveCol hS hx
  funext μ
  have h1 := congrFun h μ
  simp only [Matrix.mulVec, dotProduct, passiveCol, Pi.zero_apply] at h1 ⊢
  simp only [mul_smul_comm, ← mul_assoc, ← Finset.smul_sum, ← Finset.sum_mul]
  rw [h1]
  simp

/-- The divergences of the current reduce to those of the average. -/
lemma current_div_avg (hP : P.Valid) (hS : S.Meets P h₀) [IsFiniteMeasure (avgMeasure d S.h S.ρ)]
    {x : Slot (d + 2)} (hx : x ∈ Setup.domain P) :
    (∀ ν, colDiv S.current x ν = S.K • S.cut x • colDiv S.avgMat x ν) ∧
      divDiv S.current x = S.K * (S.cut x * divDiv S.avgMat x) := by
  have hD := Setup.isOpen_domain (d := d) P
  have hcut := div_cutoff hD (smoothMat_avgMat hP hS) (fun y _ => isHermitian_avgMat S y)
    (contDiff_cutFun S.b) (contDiffOn_normSq_passiveVar hS) (fun y hy => avgMat_mulVec_gradQ hS hy)
    (fun y hy => by
      rw [hessQ_normSq_passiveVar hS hy]
      exact qPair_smul_qOuter_eq_zero (avgMat_mulVec_passiveCol hS hy) 4) x hx
  simp only [← cut_eq_cutFun] at hcut
  have h1 : SmoothMat (Setup.domain P) fun y => S.cut y • S.avgMat y := fun μ ν =>
    (contDiffOn_cut hS).smul (smoothMat_avgMat hP hS μ ν)
  have h2 := colDiv_smul_add_smul hD h1 (smoothMat_mooreCof hS)
    (colDiv_mooreCof_hessQ hD (Setup.smooth_wall_back hS).1) S.K (S.h ^ (50 * (d + 1))) hx
  refine ⟨fun ν => (h2.1 ν).trans ?_, h2.2.trans ?_⟩
  · rw [hcut.1]
  · rw [hcut.2]

/-- The time divergence passes through the average. -/
lemma timeDiv_avgMat (hP : P.Valid) (hS : S.Meets P h₀) [IsFiniteMeasure (avgMeasure d S.h S.ρ)]
    {x : Slot (d + 2)} (hx : x ∈ Setup.domain P) (β : Fin 3) :
    timeDiv S.avgMat x β = ∫ q, ∑ j, timeDiv (waveMat S.f S.L S.Λ (twist q (S.c j))) x β
      ∂(avgMeasure d S.h S.ρ) := by
  have hD := Setup.isOpen_domain (d := d) P
  have hw : ∀ (q : Space (d + 1) × Space d), ∑ j, timeDiv (waveMat S.f S.L S.Λ (twist q (S.c j)))
      x β = ∑ i ∈ avgIdx S.M S.Λ, avgCoef i q • timeDiv (avgPair S i) x β := by
    intro q
    rw [avgIdx, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [funext (waveMat_twist S.f S.L S.Λ q (S.c j))]
    exact timeDiv_sum_smul hD _ _ (G := fun p => avgPair S (j, p)) (fun p hp =>
      smoothMat_avgPair hP hS (Finset.mem_product.2 ⟨Finset.mem_univ _, hp⟩)) hx β
  simp only [hw]
  rw [integral_sum_avgCoef, funext (avgMat_eq S),
    timeDiv_sum_smul hD _ _ (fun i hi => smoothMat_avgPair hP hS hi) hx]
  rfl

/-- The double divergence passes through the average. -/
lemma divDiv_avgMat (hP : P.Valid) (hS : S.Meets P h₀) [IsFiniteMeasure (avgMeasure d S.h S.ρ)]
    {x : Slot (d + 2)} (hx : x ∈ Setup.domain P) :
    divDiv S.avgMat x = ∫ q, ∑ j, divDiv (waveMat S.f S.L S.Λ (twist q (S.c j))) x
      ∂(avgMeasure d S.h S.ρ) := by
  have hD := Setup.isOpen_domain (d := d) P
  have hw : ∀ (q : Space (d + 1) × Space d), ∑ j, divDiv (waveMat S.f S.L S.Λ (twist q (S.c j)))
      x = ∑ i ∈ avgIdx S.M S.Λ, avgCoef i q • divDiv (avgPair S i) x := by
    intro q
    rw [avgIdx, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [funext (waveMat_twist S.f S.L S.Λ q (S.c j))]
    exact divDiv_sum_smul hD _ _ (G := fun p => avgPair S (j, p)) (fun p hp =>
      smoothMat_avgPair hP hS (Finset.mem_product.2 ⟨Finset.mem_univ _, hp⟩)) hx
  simp only [hw]
  rw [integral_sum_avgCoef, funext (avgMat_eq S),
    divDiv_sum_smul hD _ _ (fun i hi => smoothMat_avgPair hP hS hi) hx]
  rfl

end

end CurrentAux

open CurrentAux

namespace Setup

/-- Smoothness, periodicity, positivity and tangency of the current, and its time entry. -/
theorem current_basic (hd : 1 ≤ d) {P : Params} (hP : P.Valid) {h₀ : ℝ} (hh₀ : h₀ ≤ 1)
    {S : Setup d} (hS : S.Meets P h₀) :
    (∀ μ ν, ContDiffOn ℝ ∞ (fun x => S.current x μ ν) (domain P)) ∧
    ContDiffOn ℝ ∞ S.density (domain P) ∧
    PeriodicOn S.O S.ℓ (domain P) S.current ∧ PeriodicOn S.O S.ℓ (domain P) S.density ∧
    ∀ x ∈ domain P, QPos (S.current x) ∧ S.current x 0 0 = ((S.density x : ℝ) : ℍ[ℝ]) ∧
      qPair (S.current x) (hessQ S.back x) = 0 ∧ 0 ≤ S.avgDensity x := by
  have hfin := finite_of_meets hd hP hh₀ hS
  have hℓ : 0 < S.ℓ := hS.ℓ_eq ▸ hP.ℓ_pos
  have hsm := smoothMat_current hP hS
  have hper := (smooth_wall_back hS).2.2.1
  refine ⟨hsm, ?_, fun x hx k => ⟨(hper x hx k).1, current_add_latticeVec x S hℓ hS.lattice k⟩,
    fun x hx k => ⟨(hper x hx k).1, density_add_latticeVec x S hℓ hS.lattice k⟩, fun x hx =>
    ⟨qPos_current hP hS hx, current_zero_zero hP hS hx, ?_, avgDensity_nonneg S x⟩⟩
  · refine (contDiffOn_re (hsm 0 0)).congr fun x hx => ?_
    rw [current_zero_zero hP hS hx, Quaternion.re_coe]
  · rw [hessQ_back_current hS hx]
    exact qPair_smul_qOuter_eq_zero (current_mulVec_passiveCol hP hS hx) _

/-- The divergences pass through the cutoff and the average, and the regularizer has none. -/
theorem current_div (hd : 1 ≤ d) {P : Params} (hP : P.Valid) {h₀ : ℝ} (hh₀ : h₀ ≤ 1)
    {S : Setup d} (hS : S.Meets P h₀) {x : Slot (d + 2)} (hx : x ∈ domain P) :
    (∀ β, timeDiv S.current x β = S.K * (S.cut x *
      ∫ q, ∑ j, timeDiv (waveMat S.f S.L S.Λ (twist q (S.c j))) x β ∂(avgMeasure d S.h S.ρ))) ∧
    divDiv S.current x = S.K * (S.cut x *
      ∫ q, ∑ j, divDiv (waveMat S.f S.L S.Λ (twist q (S.c j))) x ∂(avgMeasure d S.h S.ρ)) := by
  have hfin := finite_of_meets hd hP hh₀ hS
  obtain ⟨h1, h2⟩ := current_div_avg hP hS hx
  refine ⟨fun β => ?_, by rw [h2, divDiv_avgMat hP hS hx]⟩
  rw [← timeDiv_avgMat hP hS hx, timeDiv, h1, re_smul_mul_current, re_smul_mul_current]
  rfl

end Setup

end ReverseSquareKnapp
