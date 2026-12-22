-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Bounds
public import ReverseSquareKnapp.Energy.FiberVolume
public import ReverseSquareKnapp.Energy.RegionComparison

/-! # The lower barrier of the potential -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

namespace Setup

/-- The barrier `h^{-10n} r ≤ u`. -/
theorem exists_barrier (hd : 1 ≤ d) {P : Params} (hP : P.Valid) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ → ∀ u, S.IsPotential P u →
      ∀ x ∈ regionBody S.times S.wall, S.h⁻¹ ^ (10 * (d + 1)) * S.wall x ≤ u x := by
  obtain ⟨V, h₁, -, hh₁, HV⟩ := exists_isRegion hd hP
  obtain ⟨C, h₂, hC, hh₂, HC⟩ := exists_fiber_bounds hd hP
  obtain ⟨h₃, hh₃, -, HD⟩ := exists_density_bounds hd hP
  refine ⟨min (min h₁ h₂) (min h₃ (min (1 / 2) (9 * C)⁻¹)), by positivity,
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt
      (by norm_num))), fun S hS u hu => ?_⟩
  have hh0 := hS.h_pos
  have hlt := hS.h_lt
  have hS₁ : S.Meets P h₁ := { hS with h_lt := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)) }
  have hS₂ : S.Meets P h₂ :=
    { hS with h_lt := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)) }
  have hS₃ : S.Meets P h₃ :=
    { hS with h_lt := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _)) }
  have hhalf : S.h < 1 / 2 := hlt.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsmall : S.h < (9 * C)⁻¹ := hlt.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hC0 : 0 < C := by linarith
  have hHone : 1 ≤ S.h⁻¹ := (one_le_inv₀ hh0).2 (by linarith)
  have hHC : 9 * C ≤ S.h⁻¹ := by
    rw [← inv_inv (9 * C)]
    exact inv_anti₀ hh0 hsmall.le
  set Pw : ℝ := S.h⁻¹ ^ (10 * (d + 1)) with hPw
  have hPw0 : 0 < Pw := by positivity
  obtain ⟨D, hDo, hDP, hDb, huD, hup⟩ := hu.smooth
  have hreg := HV S hS₁ D hDo hDP hDb fun x hx k => (hup x hx k).1
  obtain ⟨-, hBs, -, hBp⟩ := smooth_wall_back hS
  have hBD : ContDiffOn ℝ ∞ S.back D := hBs.mono hDP
  have hvD : ContDiffOn ℝ ∞ (fun x => Pw * S.wall x) D := contDiffOn_const.mul hreg.smooth
  have h2le : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hat : ∀ {f : Slot (d + 2) → ℝ}, ContDiffOn ℝ ∞ f D → ∀ x ∈ regionBody S.times S.wall,
      ContDiffAt ℝ 2 f x := fun hf x hx => (hf.contDiffAt (hDo.mem_nhds (hDb hx))).of_le h2le
  have hhess : ∀ x ∈ regionBody S.times S.wall,
      fiberHess (fun y => S.back y + Pw * S.wall y) x =
        fiberHess S.back x + Pw • fiberHess S.wall x := by
    intro x hx
    have h1 : hessQ (fun y => S.back y + Pw * S.wall y) x =
        hessQ S.back x + Pw • hessQ S.wall x := by
      rw [hessQ_add (hat hBD x hx) (hat hvD x hx), hessQ_const_mul _ (hat hreg.smooth x hx)]
    ext1 i j
    exact congrFun (congrFun h1 i.succ) j.succ
  have hdom : ∀ x ∈ regionBody S.times S.wall, x ∈ domain P := fun x hx => hDP (hDb hx)
  have hwallpos : ∀ x ∈ regionBody S.times S.wall, QPosDef (fiberHess S.wall x) := fun x hx =>
    (null_line hP hS (hdom x hx)).2.2.2.2.2.2.1
  refine region_comparison (B := S.back) (by omega) hreg hBD hvD huD ?_ hup hwallpos ?_ ?_ ?_
  · intro x hx k
    exact ⟨(hup x hx k).1, congrArg (Pw * ·) (hreg.periodic x hx k).2⟩
  · intro x hx
    obtain ⟨-, -, -, -, v, hv, -, -⟩ := HC S hS₂ x hx
    rw [hhess x hx, hv, add_comm (qOuter v)]
    exact ((hwallpos x hx).smul_pos hPw0).add_pos (qPos_qOuter v)
  · intro x hx
    obtain ⟨h1, -, -, -, v, hv, hv1, -⟩ := HC S hS₂ x hx
    rw [hhess x hx, hv, hu.det_eq x hx]
    have hτ0 : 0 < ‖tauOf x‖ := norm_pos_iff.2 (hdom x hx).1
    have hτ3 : ‖tauOf x‖ ≤ 3 := by
      have h2 : axisDist (timePart x) = ‖tauOf x‖ := by
        rw [Complex.norm_def, Complex.normSq_apply, axisDist]
        simp only [timePart, tauOf, auxPart, sq]
      rw [← h2]
      exact hx.1.2.le
    set c : ℝ := Pw * (C * ‖tauOf x‖ ^ 2)⁻¹ with hc
    have hc0 : 0 ≤ c := by positivity
    have hM : QPos (Pw • fiberHess S.wall x - c • (1 : QMat (d + 1))) := by
      have h2 := h1.smul hPw0.le
      rwa [smul_sub, smul_smul] at h2
    have h3 := le_mooreDet_qOuter_add v hc0 hM
    refine le_trans ?_ h3
    have h4 : S.density x ≤ S.h⁻¹ ^ (6 * (d + 1)) := (HD S hS₃ x hx).2
    have h5 : S.h⁻¹ ^ (6 * (d + 1)) ≤ c := by
      have h6 : C * ‖tauOf x‖ ^ 2 ≤ S.h⁻¹ ^ (4 * (d + 1)) := by
        calc C * ‖tauOf x‖ ^ 2 ≤ C * 3 ^ 2 := by gcongr
          _ = 9 * C := by ring
          _ ≤ S.h⁻¹ := hHC
          _ ≤ S.h⁻¹ ^ (4 * (d + 1)) := le_self_pow₀ hHone (by omega)
      rw [hc, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc S.h⁻¹ ^ (6 * (d + 1)) * (C * ‖tauOf x‖ ^ 2)
          ≤ S.h⁻¹ ^ (6 * (d + 1)) * S.h⁻¹ ^ (4 * (d + 1)) := by gcongr
        _ = Pw := by rw [hPw, ← pow_add]; congr 1; ring
    have h7 : 1 ≤ c := (one_le_pow₀ hHone).trans h5
    have h8 : c ≤ c ^ d := le_self_pow₀ h7 (by omega)
    have h9 : 0 ≤ S.lam := by
      have := hS.h_pos
      unfold lam
      positivity
    calc S.lam * S.density x ≤ S.lam * c ^ d := by
          gcongr
          exact h4.trans (h5.trans h8)
      _ = c ^ d * S.lam := mul_comm _ _
      _ ≤ c ^ d * ∑ i, ‖v i‖ ^ 2 := by gcongr
  · intro x hx h0
    rw [h0, mul_zero, hu.wall_eq x hx h0]

end Setup

end ReverseSquareKnapp
