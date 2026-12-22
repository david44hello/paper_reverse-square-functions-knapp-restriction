-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Balance
public import ReverseSquareKnapp.Energy.Comparison
public import ReverseSquareKnapp.Energy.FiberSize.Inequality

/-! # Size of the energy on a fiber, and monotonicity of the depth -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

lemma IsWallFunction.eq_zero_wall {n : ℕ} {U : Set (Space 3)} {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ P : ℝ}
    {D : Set (Slot (n + 1))} {r u : Slot (n + 1) → ℝ} (hu : IsWallFunction U O ℓ D r P u)
    {x : Slot (n + 1)} (hx : timePart x ∈ U) (hrx : r x = 0) : u x = 0 := by
  have h1 := hu.lower x ⟨hx, hrx.le⟩
  rw [hrx, mul_zero] at h1
  exact le_antisymm (hu.nonpos x ⟨hx, hrx.le⟩) h1

/-- The identities of the potential equation at one point of the fiber. -/
lemma pointwise_fiberSize {m : ℕ} {B u : Slot (m + 1) → ℝ} {Y : Slot (m + 1)}
    (hB : ContDiffAt ℝ 2 B Y) (hu : ContDiffAt ℝ 2 u Y) {v : Fin (m + 1) → ℍ[ℝ]}
    (hv : hessQ B Y = qOuter v) (hpos : QPosDef (hessQ (fun y => B y + u y) Y)) {δ : ℝ}
    (hdet : mooreDet (m + 1) (hessQ (fun y => B y + u y) Y) = δ) :
    0 ≤ qPair (mooreCof (hessQ (fun y => B y + u y) Y)) (hessQ B Y) ∧
      qPair (mooreCof (hessQ (fun y => B y + u y) Y)) (hessQ B Y) +
        qPair (mooreCof (hessQ (fun y => B y + u y) Y)) (hessQ u Y) = (m + 1) * δ ∧
      ∫ θ in (0 : ℝ)..1, mooreDet (m + 1) (hessQ (fun y => B y + θ * u y) Y) =
        δ / (m + 2) + qPair (mooreCof (hessQ (fun y => B y + u y) Y)) (hessQ B Y) /
          ((m + 1) * (m + 2)) := by
  have hadd : hessQ (fun y => B y + u y) Y = hessQ B Y + hessQ u Y := hessQ_add hB hu
  refine ⟨?_, ?_, ?_⟩
  · rw [hv]
    exact qPair_nonneg hpos.pos.mooreCof_pos (qPos_qOuter v)
  · rw [← qPair_add_right_parts, ← hadd, qPair_mooreCof_self hpos.1, hdet]
    push_cast
    ring
  · rw [← integral_segment_scalar]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h1 : hessQ (fun y => B y + θ * u y) Y =
        θ • hessQ (fun y => B y + u y) Y + (1 - θ) • qOuter v := by
      rw [hessQ_add hB (contDiffAt_const.mul hu), hessQ_const_mul θ hu, hadd, ← hv, smul_add,
        sub_smul, one_smul]
      abel
    change mooreDet (m + 1) (hessQ (fun y => B y + θ * u y) Y) = _
    rw [h1, mooreDet_segment v hpos.1, hdet, hv, qPair_qOuter]

/-- The arithmetic of (5.3). -/
lemma arith_fiberSize {a lam X I F : ℝ} (ha : 1 ≤ a) (hlam : 0 < lam) (hX : 0 ≤ X) (hI : 0 ≤ I)
    (hIX : I ≤ (a + 1) * (lam * X))
    (hF : F = X + lam⁻¹ * (-(lam * X) / (a + 2) - I / ((a + 1) * (a + 2)))) :
    F ≤ X ∧ X ≤ 3 * F := by
  have ha1 : 0 < a + 1 := by linarith
  have ha2 : 0 < a + 2 := by linarith
  obtain ⟨K, hK⟩ : ∃ K, I = lam * K := ⟨lam⁻¹ * I, by field_simp⟩
  have hK0 : 0 ≤ K := by
    rw [hK] at hI
    exact nonneg_of_mul_nonneg_right hI hlam
  have hKX : K ≤ (a + 1) * X := by
    rw [hK] at hIX
    refine le_of_mul_le_mul_left ?_ hlam
    linarith
  have hF' : F * ((a + 1) * (a + 2)) = (a + 1) * (a + 1) * X - K := by
    rw [hF, hK]
    field_simp
    ring
  have hp : 0 < (a + 1) * (a + 2) := by positivity
  constructor
  · refine le_of_mul_le_mul_right ?_ hp
    rw [hF']
    nlinarith
  · refine le_of_mul_le_mul_right ?_ hp
    rw [mul_assoc 3, hF']
    nlinarith [mul_nonneg (mul_nonneg ha1.le hX) (sub_nonneg.2 ha)]

/-- The comparison (5.3) of the energy with the depth. -/
theorem regionEnergy_bounds {n : ℕ} (hn : 2 ≤ n) {U : Set (Space 3)}
    {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} {D : Set (Slot (n + 1))} {r B₀ μ u : Slot (n + 1) → ℝ}
    {lam V P : ℝ} {N : Slot (n + 1) → Fin (n + 1) → ℍ[ℝ]} (hreg : IsRegion U O ℓ D r V)
    (hu : IsWallFunction U O ℓ D r P u) (hsol : IsFiberSolution U O ℓ D r B₀ μ lam u N)
    {z : Space 3} (hz : z ∈ U) :
    regionEnergy O ℓ r B₀ μ lam u z ≤ regionDepth O ℓ r μ u z ∧
      regionDepth O ℓ r μ u z ≤ 3 * regionEnergy O ℓ r B₀ μ lam u z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hE := hreg.isOpen_domFiberSize z
  have hSm := hreg.measurableSet_fiberSize (O := O) (ℓ := ℓ) hz
  have hbody : ∀ Y ∈ fiberSet O ℓ r z, joinSlot z Y ∈ regionBody U r := fun Y hY =>
    mem_body_fiberSize hz hY.2.le
  have hSE : fiberSet O ℓ r z ⊆ domFiberSize D z :=
    fiberSet_subset_fiberSize.trans (hreg.subset_domFiberSize hz)
  have hus := contDiffOn_fiberSize hu.smooth z
  have hBs := contDiffOn_fiberSize hsol.smooth_back z
  have hμs := contDiffOn_fiberSize hsol.smooth_density z
  have hat : ∀ {f : Slot (m + 1 + 1) → ℝ}, ContDiffOn ℝ ∞ f D → ∀ Y ∈ domFiberSize D z,
      ContDiffAt ℝ 2 f (joinSlot z Y) := fun hf Y hY =>
    (hf.contDiffAt (hreg.isOpen.mem_nhds hY)).of_le (by simp)
  have hat' : ∀ {f : Slot (m + 1) → ℝ}, ContDiffOn ℝ ∞ f (domFiberSize D z) →
      ∀ Y ∈ domFiberSize D z, ContDiffAt ℝ 2 f Y := fun hf Y hY =>
    (hf.contDiffAt (hE.mem_nhds hY)).of_le (by simp)
  set uf : Slot (m + 1) → ℝ := fun Y => u (joinSlot z Y) with huf
  set Bf : Slot (m + 1) → ℝ := fun Y => B₀ (joinSlot z Y) with hBf
  set μf : Slot (m + 1) → ℝ := fun Y => μ (joinSlot z Y) with hμf
  set A : Slot (m + 1) → QMat (m + 1) := fun Y => mooreCof (hessQ (fun y => Bf y + uf y) Y) with hA
  have hws : ContDiffOn ℝ ∞ (fun y => Bf y + uf y) (domFiberSize D z) := hBs.add hus
  have hwp : PeriodicFiberSize O ℓ (domFiberSize D z) fun y => Bf y + uf y := fun Y hY k =>
    ⟨(hsol.periodic_back.toFiberSize z Y hY k).1, congrArg₂ (· + ·)
      (hsol.periodic_back.toFiberSize z Y hY k).2 (hu.periodic.toFiberSize z Y hY k).2⟩
  have hAs : ∀ i j, ContDiffOn ℝ ∞ (fun Y => A Y i j) (domFiberSize D z) :=
    contDiffOn_mooreCof (contDiffOn_hessQ hE hws)
  have hHess : ∀ Y ∈ fiberSet O ℓ r z, hessQ (fun y => Bf y + uf y) Y =
      fiberHess (fun x => B₀ x + u x) (joinSlot z Y) := fun Y hY =>
    hessQ_joinSlot_add (hat hsol.smooth_back Y (hSE hY)) (hat hu.smooth Y (hSE hY))
  have hposD : ∀ Y ∈ fiberSet O ℓ r z, QPosDef (hessQ (fun y => Bf y + uf y) Y) := fun Y hY => by
    rw [hHess Y hY]
    exact hsol.posDef _ (hbody Y hY)
  set β : Slot (m + 1) → ℝ := fun Y => qPair (A Y) (hessQ Bf Y) with hβ
  set q : Slot (m + 1) → ℝ := fun Y => qPair (A Y) (hessQ uf Y) with hq
  have hβs : ContDiffOn ℝ ∞ β (domFiberSize D z) :=
    contDiffOn_qPair_parts hAs (contDiffOn_hessQ hE hBs)
  have hqs : ContDiffOn ℝ ∞ q (domFiberSize D z) :=
    contDiffOn_qPair_parts hAs (contDiffOn_hessQ hE hus)
  have hpt : ∀ Y ∈ fiberSet O ℓ r z, 0 ≤ β Y ∧ β Y + q Y = (m + 1) * (lam * μf Y) ∧
      ∫ θ in (0 : ℝ)..1, mooreDet (m + 1) (fiberHess (fun y => B₀ y + θ * u y) (joinSlot z Y)) =
        lam * μf Y / (m + 2) + β Y / ((m + 1) * (m + 2)) := by
    intro Y hY
    obtain ⟨v, hv⟩ := hsol.back_fiber _ (hbody Y hY)
    have hv' : hessQ Bf Y = qOuter v := by
      rw [← hv]
      exact hessQ_joinSlot (hat hsol.smooth_back Y (hSE hY))
    obtain ⟨h1, h2, h3⟩ := pointwise_fiberSize (hat' hBs Y (hSE hY)) (hat' hus Y (hSE hY)) hv'
      (hposD Y hY) (δ := lam * μf Y) (by
        rw [hHess Y hY]
        exact hsol.det_eq _ (hbody Y hY))
    refine ⟨h1, h2, ?_⟩
    rw [← h3]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    congr 1
    exact (hessQ_joinSlot (u := fun x => B₀ x + θ * u x) ((hat hsol.smooth_back Y (hSE hY)).add
      (contDiffAt_const.mul (hat hu.smooth Y (hSE hY))))).symm
  have hun : ∀ Y ∈ fiberSet O ℓ r z, uf Y ≤ 0 := fun Y hY => hu.nonpos _ (hbody Y hY)
  have hJ : 0 ≤ ∫ Y in fiberSet O ℓ r z, -uf Y * q Y :=
    integral_neg_mul_qPair_nonneg hreg hz hAs
      (fun Y hY => mooreCof_isHermitian _ (hessQ_isHermitian (hat' hws Y hY)))
      ((hwp.hessQ hE).comp mooreCof) (colDiv_mooreCof_hessQ hE hws)
      (fun Y hY => (hposD Y hY).pos.mooreCof_pos) hus (hu.periodic.toFiberSize z)
      (fun Y hY => hu.eq_zero_wall (by rwa [timePart_joinSlot]) hY) hun
  have hiX : IntegrableOn (fun Y => -uf Y * μf Y) (fiberSet O ℓ r z) :=
    hreg.integrableOn_fiberSize hz (hus.neg.mul hμs)
  have hiI : IntegrableOn (fun Y => -uf Y * β Y) (fiberSet O ℓ r z) :=
    hreg.integrableOn_fiberSize hz (hus.neg.mul hβs)
  have hX : 0 ≤ ∫ Y in fiberSet O ℓ r z, -uf Y * μf Y := setIntegral_nonneg hSm fun Y hY =>
    mul_nonneg (neg_nonneg.2 (hun Y hY)) (hsol.density_pos _ (hbody Y hY)).le
  have hI : 0 ≤ ∫ Y in fiberSet O ℓ r z, -uf Y * β Y := setIntegral_nonneg hSm fun Y hY =>
    mul_nonneg (neg_nonneg.2 (hun Y hY)) (hpt Y hY).1
  have hJI : ∫ Y in fiberSet O ℓ r z, -uf Y * q Y =
      (m + 1) * (lam * ∫ Y in fiberSet O ℓ r z, -uf Y * μf Y) -
        ∫ Y in fiberSet O ℓ r z, -uf Y * β Y := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((hiX.const_mul lam).const_mul _) hiI]
    refine setIntegral_congr_fun hSm fun Y hY => ?_
    change -uf Y * q Y = (m + 1) * (lam * (-uf Y * μf Y)) - -uf Y * β Y
    have h1 : q Y = (m + 1) * (lam * μf Y) - β Y := by linarith [(hpt Y hY).2.1]
    rw [h1]
    ring
  have hdep : regionDepth O ℓ r μ u z = ∫ Y in fiberSet O ℓ r z, -uf Y * μf Y := rfl
  rw [regionEnergy, hdep]
  refine arith_fiberSize (a := m) (lam := lam) (I := ∫ Y in fiberSet O ℓ r z, -uf Y * β Y)
    (by exact_mod_cast (by omega : 1 ≤ m)) hsol.lam_pos hX hI (by linarith) ?_
  congr 2
  have hi1 : IntegrableOn (fun Y => -(lam * (-uf Y * μf Y)) / ((m : ℝ) + 2)) (fiberSet O ℓ r z) :=
    (hiX.const_mul lam).neg.div_const _
  rw [← integral_const_mul, ← integral_neg, ← integral_div, ← integral_div,
    ← integral_sub hi1 (hiI.div_const _)]
  refine setIntegral_congr_fun hSm fun Y hY => ?_
  change uf Y * (∫ θ in (0 : ℝ)..1,
    mooreDet (m + 1) (fiberHess (fun y => B₀ y + θ * u y) (joinSlot z Y))) =
      -(lam * (-uf Y * μf Y)) / (m + 2) - -uf Y * β Y / ((m + 1) * (m + 2))
  rw [(hpt Y hY).2.2]
  ring

/-- Comparison on one fiber, with the equation and the inequality of the densities on this fiber
only. -/
lemma le_of_density_le_fiberSize {n : ℕ} (hn : 0 < n) {U : Set (Space 3)}
    {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} {D₁ D₂ : Set (Slot (n + 1))}
    {r B₀ μ₁ μ₂ u₁ u₂ : Slot (n + 1) → ℝ} {lam V₁ V₂ P₁ P₂ : ℝ}
    {N : Slot (n + 1) → Fin (n + 1) → ℍ[ℝ]}
    (hreg₁ : IsRegion U O ℓ D₁ r V₁) (hreg₂ : IsRegion U O ℓ D₂ r V₂)
    (hu₁ : IsWallFunction U O ℓ D₁ r P₁ u₁) (hu₂ : IsWallFunction U O ℓ D₂ r P₂ u₂)
    (hsol₁ : IsFiberSolution U O ℓ D₁ r B₀ μ₁ lam u₁ N)
    (hsol₂ : IsFiberSolution U O ℓ D₂ r B₀ μ₂ lam u₂ N)
    (hr : ∀ x ∈ regionBody U r, QPosDef (fiberHess r x)) {z : Space 3} (hz : z ∈ U)
    (hμ : ∀ Y, r (joinSlot z Y) ≤ 0 → μ₁ (joinSlot z Y) ≤ μ₂ (joinSlot z Y)) :
    ∀ Y, r (joinSlot z Y) ≤ 0 → u₂ (joinSlot z Y) ≤ u₁ (joinSlot z Y) := by
  have hK₁ : {Y : Slot n | r (joinSlot z Y) ≤ 0} ⊆ domFiberSize D₁ z := fun Y hY =>
    hreg₁.mem_domFiberSize hz hY
  have hK₂ : {Y : Slot n | r (joinSlot z Y) ≤ 0} ⊆ domFiberSize D₂ z := fun Y hY =>
    hreg₂.mem_domFiberSize hz hY
  have hGK : {Y : Slot n | r (joinSlot z Y) < 0} ⊆ {Y : Slot n | r (joinSlot z Y) ≤ 0} :=
    fun Y hY => (show r (joinSlot z Y) < 0 from hY).le
  have h2le : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hat₁ : ∀ {f : Slot (n + 1) → ℝ}, ContDiffOn ℝ ∞ f D₁ → ∀ Y, r (joinSlot z Y) < 0 →
      ContDiffAt ℝ 2 f (joinSlot z Y) := fun hf Y hY =>
    (hf.contDiffAt (hreg₁.isOpen.mem_nhds (hreg₁.mem_domFiberSize hz hY.le))).of_le h2le
  have hat₂ : ∀ {f : Slot (n + 1) → ℝ}, ContDiffOn ℝ ∞ f D₂ → ∀ Y, r (joinSlot z Y) < 0 →
      ContDiffAt ℝ 2 f (joinSlot z Y) := fun hf Y hY =>
    (hf.contDiffAt (hreg₂.isOpen.mem_nhds (hreg₂.mem_domFiberSize hz hY.le))).of_le h2le
  refine moore_comparison hn (K := {Y | r (joinSlot z Y) ≤ 0}) (G := {Y | r (joinSlot z Y) < 0})
    (K₀ := closedFiberSize O ℓ r z) (B := fun Y => B₀ (joinSlot z Y))
    (u₁ := fun Y => u₂ (joinSlot z Y)) (u₂ := fun Y => u₁ (joinSlot z Y))
    (q := fun Y => r (joinSlot z Y)) (hreg₁.isOpen_neg_fiberSize hz)
    hGK (hreg₁.isCompact_fiberSize hz) (fun Y hY => hY.2) ?_
    (((contDiffOn_fiberSize hsol₁.smooth_back z).mono (hGK.trans hK₁)).of_le h2le)
    (((contDiffOn_fiberSize hu₂.smooth z).mono (hGK.trans hK₂)).of_le h2le)
    (((contDiffOn_fiberSize hu₁.smooth z).mono (hGK.trans hK₁)).of_le h2le)
    (((contDiffOn_fiberSize hreg₁.smooth z).mono (hGK.trans hK₁)).of_le h2le)
    ((contDiffOn_fiberSize hu₂.smooth z).continuousOn.mono hK₂)
    ((contDiffOn_fiberSize hu₁.smooth z).continuousOn.mono hK₁)
    ((contDiffOn_fiberSize hreg₁.smooth z).continuousOn.mono hK₁) ?_ ?_ ?_ ?_
  · intro Y hY
    obtain ⟨k, hk⟩ := exists_latticeVec_posPart_mem O hreg₁.period_pos Y
    exact ⟨_, ⟨subset_closure hk, (hreg₁.add_iff_fiberSize hz Y k).2 hY⟩,
      (hu₂.periodic.toFiberSize z Y (hK₂ hY) k).2, (hu₁.periodic.toFiberSize z Y (hK₁ hY) k).2,
      (hreg₁.periodic.toFiberSize z Y (hK₁ hY) k).2⟩
  · intro Y hY
    rw [hessQ_joinSlot (hat₁ hreg₁.smooth Y hY)]
    exact hr _ (mem_body_fiberSize hz (hGK hY))
  · intro Y hY
    rw [hessQ_joinSlot_add (hat₂ hsol₂.smooth_back Y hY) (hat₂ hu₂.smooth Y hY)]
    exact hsol₂.posDef _ (mem_body_fiberSize hz (hGK hY))
  · intro Y hY _
    rw [hessQ_joinSlot_add (hat₂ hsol₂.smooth_back Y hY) (hat₂ hu₂.smooth Y hY),
      hessQ_joinSlot_add (hat₁ hsol₁.smooth_back Y hY) (hat₁ hu₁.smooth Y hY),
      hsol₁.det_eq _ (mem_body_fiberSize hz (hGK hY)),
      hsol₂.det_eq _ (mem_body_fiberSize hz (hGK hY))]
    exact mul_le_mul_of_nonneg_left (hμ Y (hGK hY)) hsol₁.lam_pos.le
  · intro Y hY hn
    have h0 : r (joinSlot z Y) = 0 := le_antisymm hY (not_lt.1 hn)
    have ht : timePart (joinSlot z Y) ∈ U := by rwa [timePart_joinSlot]
    exact (hu₂.eq_zero_wall ht h0).trans_le (hu₁.eq_zero_wall ht h0).ge

/-- Monotonicity of the depth in the density: larger density, deeper potential. -/
theorem regionDepth_mono {n : ℕ} (hn : 2 ≤ n) {U : Set (Space 3)}
    {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} {D₁ D₂ : Set (Slot (n + 1))}
    {r B₀ μ₁ μ₂ u₁ u₂ : Slot (n + 1) → ℝ} {lam V₁ V₂ P₁ P₂ : ℝ}
    {N : Slot (n + 1) → Fin (n + 1) → ℍ[ℝ]}
    (hreg₁ : IsRegion U O ℓ D₁ r V₁) (hreg₂ : IsRegion U O ℓ D₂ r V₂)
    (hu₁ : IsWallFunction U O ℓ D₁ r P₁ u₁) (hu₂ : IsWallFunction U O ℓ D₂ r P₂ u₂)
    (hsol₁ : IsFiberSolution U O ℓ D₁ r B₀ μ₁ lam u₁ N)
    (hsol₂ : IsFiberSolution U O ℓ D₂ r B₀ μ₂ lam u₂ N)
    (hr : ∀ x ∈ regionBody U r, QPosDef (fiberHess r x)) {z : Space 3} (hz : z ∈ U)
    (hμ : ∀ Y, r (joinSlot z Y) ≤ 0 → μ₁ (joinSlot z Y) ≤ μ₂ (joinSlot z Y)) :
    regionDepth O ℓ r μ₁ u₁ z ≤ regionDepth O ℓ r μ₂ u₂ z := by
  have hcmp := le_of_density_le_fiberSize (by omega) hreg₁ hreg₂ hu₁ hu₂ hsol₁ hsol₂ hr hz hμ
  refine setIntegral_mono_on
    (hreg₁.integrableOn_fiberSize hz ((contDiffOn_fiberSize hu₁.smooth z).neg.mul
      (contDiffOn_fiberSize hsol₁.smooth_density z)))
    (hreg₂.integrableOn_fiberSize hz ((contDiffOn_fiberSize hu₂.smooth z).neg.mul
      (contDiffOn_fiberSize hsol₂.smooth_density z))) (hreg₁.measurableSet_fiberSize hz)
    fun Y hY => ?_
  have hb := mem_body_fiberSize hz hY.2.le
  exact mul_le_mul (neg_le_neg (hcmp Y hY.2.le)) (hμ Y hY.2.le) (hsol₁.density_pos _ hb).le
    (neg_nonneg.2 (hu₂.nonpos _ hb))

end ReverseSquareKnapp
