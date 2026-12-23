-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Proofs.Prelude
public import ReverseSquareKnapp.Energy.Bounds
public import ReverseSquareKnapp.Energy.FiberVolume
public import ReverseSquareKnapp.Defs.Dirichlet
public import ReverseSquareKnapp.Energy.PotentialExists.RefChart

/-! # Existence of the potential of a setup -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

namespace Setup

theorem b_pos_of_meets_potentialExists {P : Params} {h₀ : ℝ} {S : Setup d}
    (hS : S.Meets P h₀) : 0 < S.b :=
  Real.rpow_pos_of_pos hS.h_pos _

theorem tau_ne_of_mem_times_potentialExists {S : Setup d} (hb : 0 < S.b) {z : Space 3}
    (hz : z ∈ S.times) :
    (⟨z 1, z 2⟩ : ℂ) ≠ 0 := by
  intro h
  have h1 : z 1 = 0 := congrArg Complex.re h
  have h2 : z 2 = 0 := congrArg Complex.im h
  have h3 : axisDist z = 0 := by simp [axisDist, h1, h2]
  have h4 := hz.1
  rw [h3] at h4
  linarith

theorem isOpen_times_potentialExists (S : Setup d) : IsOpen S.times := by
  have h : Continuous (axisDist : Space 3 → ℝ) := by
    unfold axisDist
    fun_prop
  exact (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)

/-- The fibers of a setup are a smooth family of domains. -/
theorem isDomainFamily_wall {P : Params} (hP : P.Valid) {h₀ : ℝ} {S : Setup d}
    (hS : S.Meets P h₀) :
    IsDomainFamily S.times fun q : Space 3 × Slot (d + 1) => S.wall (joinSlot q.1 q.2) := by
  have hb := b_pos_of_meets_potentialExists hS
  have hw : 0 < S.w₀ := by rw [hS.w₀_eq]; exact hP.w₀_pos
  have hwϱ : S.w₀ < P.ϱ := by
    rw [hS.w₀_eq]
    linarith [hP.w₀_pos, hP.w₀_ϱ]
  have hinv : ∀ (z : Space 3) (Y : Slot (d + 1)) (v : Space (d + 1)),
      S.wall (joinSlot z (Y + realVec v)) = S.wall (joinSlot z Y) := by
    intro z Y v
    rw [← refWall_fiberInv, ← refWall_fiberInv]
    have h1 : ∀ i, auxPart (joinSlot z (Y + realVec v)) i = auxPart (joinSlot z Y) i := by
      intro i
      rw [joinSlot_add_realVec, spaceVec]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [auxPart, joinSlot]
      · simp [auxPart, joinSlot, realVec]
    have h2 : slopeVar (joinSlot z (Y + realVec v)) = slopeVar (joinSlot z Y) := by
      simp only [slopeVar, tauOf, h1]
    rw [refWall_fiberInv, refWall_fiberInv, wall, wall, qVar, qVar, passiveVar, passiveVar, h2, h1,
      tauOf, tauOf, h1]
  refine ⟨fun q _ Y v => hinv q Y v, refWall S.w₀, fun q => S.fiberMap q.1 q.2,
    fun q => S.fiberInv q.1 q.2, {q | ‖refSlope q.2‖ < P.ϱ}, {q | joinSlot q.1 q.2 ∈ domain P},
    ?_, ?_, contDiffOn_fiberMap_refChart S hS.chart.holomorphic,
    contDiffOn_fiberInv_refChart S hS.chart.holomorphic,
    contDiff_refWall _, refWall_add_realVec _, isConnected_refWall_neg _,
    ⟨max S.w₀ 1, fun Y hY => norm_auxPart_le_of_refWall_refChart hw hY⟩,
    fun Y => gradQ_refWall_ne, ?_⟩
  · exact isOpen_lt (contDiff_refSlope.continuous.comp continuous_snd).norm continuous_const
  · exact (isOpen_domain P).preimage contDiff_joinSlot_refChart.continuous
  · intro z hz Y
    have hτ := tau_ne_of_mem_times_potentialExists hb hz
    have h1 := wall_fiberMap_refChart S hb.ne' hτ Y
    refine ⟨fun hY => ⟨(norm_refSlope_le hw hY).trans_lt hwϱ, h1.trans_le hY,
      fiberInv_fiberMap_refChart S hb.ne' hτ Y, by simp only [h1]⟩, fun hY => ⟨?_, ?_, ?_⟩,
      fiberMap_add_realVec_refChart S z Y⟩
    · exact body_subset hP hS ⟨by rw [timePart_joinSlot]; exact hz, hY⟩
    · exact (refWall_fiberInv S z Y).trans_le hY
    · exact fiberMap_fiberInv_refChart S hb.ne' hτ Y

/-- Existence of the potential, from the periodic Dirichlet problem with the three time parameters. -/
theorem exists_isPotential (hA1 : PeriodicDirichlet) (hd : 1 ≤ d) {P : Params} (hP : P.Valid) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ →
      ∃ u : Slot (d + 2) → ℝ, S.IsPotential P u := by
  obtain ⟨V, h₁, -, hh₁, HV⟩ := exists_isRegion hd hP
  obtain ⟨C, h₂, -, hh₂, HC⟩ := exists_fiber_bounds hd hP
  obtain ⟨h₃, hh₃, hh₃1, HD⟩ := exists_density_bounds hd hP
  refine ⟨min (min h₁ h₂) h₃, by positivity, (min_le_right _ _).trans_lt hh₃1, fun S hS => ?_⟩
  have hh0 := hS.h_pos
  have hS₁ : S.Meets P h₁ :=
    { hS with h_lt := hS.h_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)) }
  have hS₂ : S.Meets P h₂ :=
    { hS with h_lt := hS.h_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)) }
  have hS₃ : S.Meets P h₃ := { hS with h_lt := hS.h_lt.trans_le (min_le_right _ _) }
  have hbody := body_subset hP hS
  have hDo := isOpen_domain (d := d) P
  obtain ⟨hrs, hBs, hrp, hBp⟩ := smooth_wall_back hS
  obtain ⟨-, hμs, -, hμp, -⟩ := current_basic hd hP hh₃1.le hS₃
  have hreg := HV S hS₁ (domain P) hDo subset_rfl hbody fun x hx k => (hrp x hx k).1
  have hlam : 0 < S.lam := by
    unfold lam
    positivity
  have h2le : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hj := contDiff_joinSlot_refChart (n := d + 1)
  have hmem : ∀ z ∈ S.times, ∀ Y, S.wall (joinSlot z Y) ≤ 0 →
      joinSlot z Y ∈ regionBody S.times S.wall := fun z hz Y hY =>
    ⟨by rw [timePart_joinSlot]; exact hz, hY⟩
  have hat : ∀ {f : Slot (d + 2) → ℝ}, ContDiffOn ℝ ∞ f (domain P) →
      ∀ x ∈ regionBody S.times S.wall, ContDiffAt ℝ 2 f x := fun hf x hx =>
    (hf.contDiffAt (hDo.mem_nhds (hbody hx))).of_le h2le
  obtain ⟨u, D', hD'o, hD'D, hD'b, huD, hup, hu⟩ := hA1 (d + 1) 3 (by omega) S.O S.ℓ
    (by rw [hS.ℓ_eq]; exact hP.ℓ_pos) S.times {q | joinSlot q.1 q.2 ∈ domain P}
    (fun q => S.wall (joinSlot q.1 q.2)) (fun q => S.back (joinSlot q.1 q.2))
    (fun q => S.lam * S.density (joinSlot q.1 q.2)) (isOpen_times_potentialExists S)
    (hDo.preimage hj.continuous)
    (fun z hz Y hY => hbody (hmem z hz Y hY)) (hrs.comp hj.contDiffOn fun q hq => hq)
    (hBs.comp hj.contDiffOn fun q hq => hq)
    (contDiffOn_const.mul (hμs.comp hj.contDiffOn fun q hq => hq))
    (fun q hq k => by
      have h1 := joinSlot_add_realVec q.1 q.2 (latticeVec S.O S.ℓ k)
      refine ⟨?_, ?_, ?_⟩
      · rw [mem_ofPred_eq, h1]
        exact (hBp _ hq k).1
      · rw [h1]
        exact (hBp _ hq k).2
      · rw [h1, (hμp _ hq k).2])
    (isDomainFamily_wall hP hS)
    (fun z hz Y hY => by
      have hx := hmem z hz Y hY.le
      rw [gradQ_joinSlot ((hat hrs _ hx).of_le one_le_two)]
      exact hreg.fiberGrad_ne _ hx.1 hY)
    (fun z hz Y hY => by
      have hx := hmem z hz Y hY
      obtain ⟨-, -, -, -, v, hv, -, -⟩ := HC S hS₂ _ hx
      rw [hessQ_joinSlot (hat hrs _ hx), hessQ_joinSlot (hat hBs _ hx), hv,
        mooreDet_qOuter (by omega)]
      exact ⟨(null_line hP hS (hbody hx)).2.2.2.2.2.2.1, qPos_qOuter v,
        mul_pos hlam ((pow_pos hh0 _).trans_le (HD S hS₃ _ hx).1)⟩)
  have hpart := contDiff_parts_refChart (n := d + 1)
  have hsplit : ∀ x ∈ regionBody S.times S.wall, ∃ z ∈ S.times, ∃ Y,
      x = joinSlot z Y ∧ S.wall (joinSlot z Y) ≤ 0 := fun x hx =>
    ⟨timePart x, hx.1, fiberPart x, (joinSlot_parts x).symm, by rw [joinSlot_parts]; exact hx.2⟩
  have huo : ContDiffOn ℝ ∞ (fun x : Slot (d + 2) => u (timePart x, fiberPart x))
      {x | (timePart x, fiberPart x) ∈ D'} := huD.comp hpart.contDiffOn fun x hx => hx
  have hhess : ∀ z ∈ S.times, ∀ Y, S.wall (joinSlot z Y) ≤ 0 →
      fiberHess (fun y => S.back y + u (timePart y, fiberPart y)) (joinSlot z Y) =
        hessQ (fun y => S.back (joinSlot z y) + u (z, y)) Y := by
    intro z hz Y hY
    have hu2 : ContDiffAt ℝ 2 (fun x : Slot (d + 2) => u (timePart x, fiberPart x))
        (joinSlot z Y) := by
      refine (huo.contDiffAt ((hD'o.preimage hpart.continuous).mem_nhds ?_)).of_le h2le
      rw [mem_preimage, timePart_joinSlot, fiberPart_joinSlot]
      exact hD'b z hz Y hY
    rw [← hessQ_joinSlot_add (hat hBs _ (hmem z hz Y hY)) hu2]
    simp only [timePart_joinSlot, fiberPart_joinSlot]
  refine ⟨fun x => u (timePart x, fiberPart x), ⟨{x | (timePart x, fiberPart x) ∈ D'},
    hD'o.preimage hpart.continuous, ?_, ?_, huo, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h1 := hD'D hx
    rwa [mem_ofPred_eq, joinSlot_parts] at h1
  · intro x hx
    obtain ⟨z, hz, Y, rfl, hY⟩ := hsplit x hx
    rw [mem_ofPred_eq, timePart_joinSlot, fiberPart_joinSlot]
    exact hD'b z hz Y hY
  · intro x hx k
    have h1 : x + spaceVec (latticeVec S.O S.ℓ k) =
        joinSlot (timePart x) (fiberPart x + realVec (latticeVec S.O S.ℓ k)) := by
      rw [joinSlot_add_realVec, joinSlot_parts]
    have h2 := hup _ hx k
    rw [mem_ofPred_eq, h1, timePart_joinSlot, fiberPart_joinSlot]
    exact h2
  · intro x hx
    obtain ⟨z, hz, Y, rfl, hY⟩ := hsplit x hx
    rw [hhess z hz Y hY]
    exact (hu z hz Y hY).1
  · intro x hx
    obtain ⟨z, hz, Y, rfl, hY⟩ := hsplit x hx
    rw [hhess z hz Y hY]
    exact (hu z hz Y hY).2.1
  · intro x hx h0
    obtain ⟨z, hz, Y, rfl, hY⟩ := hsplit x hx
    simp only [timePart_joinSlot, fiberPart_joinSlot]
    exact (hu z hz Y hY).2.2.1 h0
  · intro x hx
    obtain ⟨z, hz, Y, rfl, hY⟩ := hsplit x hx
    simp only [timePart_joinSlot, fiberPart_joinSlot]
    exact (hu z hz Y hY).2.2.2

end Setup

end ReverseSquareKnapp
