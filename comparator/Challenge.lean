-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Defs.Core
public import ReverseSquareKnapp.Defs.PaperInterfaces
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

@[expose] public section

namespace ReverseSquareKnapp

open scoped BigOperators

theorem thm_main_free_wave (S : ReverseSquareFunctionSystem)
    (r γ : ℝ) (hr2 : 2 ≤ r) (hrp : r ≤ criticalExp S.periodic.n) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ h f, 0 < h → h < 1 →
        S.freeWaveNorm r h f ≤ C * h ^ (-γ) * S.freeSqNorm r f := by
  sorry

theorem thm_main_cone_sector (S : ReverseSquareFunctionSystem)
    (r γ : ℝ) (hr2 : 2 ≤ r) (hrp : r ≤ criticalExp S.periodic.n) (hγ : 0 < γ) :
    (∃ C : ℝ, 0 < C ∧
      ∀ h g, 0 < h → h < 1 →
        S.sectorSumNorm r h g ≤ C * h ^ (-γ) * S.sectorSqNorm r g) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ h c, 0 < h → h < 1 →
        S.coneSumNorm r h c ≤ C * h ^ (-γ) * S.coneSqNorm r c) := by
  sorry

theorem thm_main_hypersurface (S : ReverseSquareFunctionSystem)
    (r γ : ℝ) (hr2 : 2 ≤ r) (hrp : r ≤ criticalExp S.periodic.n) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ h u, 0 < h → h < 1 →
        S.surfaceSumNorm r h u ≤ C * h ^ (-γ) * S.surfaceSqNorm r u := by
  sorry

theorem thm_main_L2_lossless (S : ReverseSquareFunctionSystem) :
    ∃ C : ℝ, 0 < C ∧
      (∀ h f, 0 < h → h < 1 → S.freeWaveNorm 2 h f ≤ C * S.freeSqNorm 2 f) ∧
      (∀ h g, 0 < h → h < 1 → S.sectorSumNorm 2 h g ≤ C * S.sectorSqNorm 2 g) ∧
      (∀ h c, 0 < h → h < 1 → S.coneSumNorm 2 h c ≤ C * S.coneSqNorm 2 c) ∧
      (∀ h u, 0 < h → h < 1 → S.surfaceSumNorm 2 h u ≤ C * S.surfaceSqNorm 2 u) := by
  sorry

theorem thm_periodic (P : PeriodicEnergySystem) :
    ∀ η : ℝ, 0 < η → η < 1 / 8 →
      ∃ C_η : ℝ, 0 < C_η ∧
        ∀ (h : ℝ) (g : P.PeriodicData η h), 0 < h → h < 1 →
          P.smoothWaveLp g ≤ C_η * h ^ (-((2 * (P.n : ℝ) + 4) * η)) * P.squareFnLp g := by
  sorry

theorem prop_current (T : TangentCurrentSystem) :
    T.currentPSD ∧
    T.currentTangent ∧
    (∀ c : Fin 4, T.productRuleHolds c) ∧
    (∀ (c : Fin 4) (h s : ℝ) (i : Fin T.K),
      0 < h → h < 1 → h ^ (1 - T.ε) ≤ s → s ≤ 3 →
      T.symSupported (Real.log (1 / h)) (T.defectSym c h s i)) ∧
    (∀ M : ℕ, ∃ C_M : ℝ, 0 < C_M ∧
      ∀ (c : Fin 4) (h s : ℝ) (i : Fin T.K),
        0 < h → h < 1 → h ^ (1 - T.ε) ≤ s → s ≤ 3 →
        T.symNorm M (T.defectSym c h s i) ≤
          C_M * Real.sqrt (h / s) * (1 + Real.log (1 / h)) ^ C_M) ∧
    (∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧
      ∀ (c : Fin 4) (h s : ℝ) (modes : T.ModeData),
        0 < h → h < 1 → h ^ (1 - T.ε) ≤ s → s ≤ 3 →
        |T.scaledDivError c h s modes - ∑ i : Fin T.K, T.evalPair (T.defectSym c h s i) modes| ≤
          C_N * h ^ N) := by
  sorry

theorem prop_averaging_input (A : AngularAveragingSystem)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 4) :
    (∃ C : ℝ, 0 < C ∧
      ∀ h f, 0 < h → h < 1 →
        A.mhLpHalf h ρ f ≤ A.avgInputLpHalf h ρ f ∧
        A.avgInputLpHalf h ρ f ≤ A.intLpSq h ρ f ∧
        A.intLpSq h ρ f ≤ C * (if A.n = 2 then h ^ (-2 * ρ) else 1) * (A.lpNorm f) ^ 2) ∧
    (∀ h U, 0 < h → h < 1 → A.atomConvPointwise h U ≤ A.mhPointwise h ρ U) := by
  sorry

theorem prop_averaging_bilinear (A : AngularAveragingSystem)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 4) :
    ∃ C : ℝ, 0 < C ∧
      (∀ h δ R amp U V, 0 < h → h < 1 → h ^ 2 ≤ δ → δ ≤ 1 → 1 ≤ R → 0 ≤ amp →
        A.bilinearAvgError h ρ δ R amp U V ≤
          C * amp * R ^ (2 * transverseDim A.n) * δ ^ (-(1 - ρ)) *
            Real.sqrt (A.mhPointwise h ρ U) * Real.sqrt (A.mhPointwise h ρ V)) ∧
      (∀ (j : ℕ) (ε C₀ : ℝ) (k : ℕ), 0 < ε → ε < 1 / 4 → 0 ≤ C₀ →
        ∃ C' h₀ : ℝ, 0 < C' ∧ 0 < h₀ ∧ h₀ < 1 ∧
          ∀ h s amp U V, 0 < h → h ≤ h₀ → h ^ (1 - ε) ≤ s → s ≤ 4 →
            0 ≤ amp →
            amp ≤ C₀ * s ^ (-(j : ℝ)) * Real.sqrt (h / s) * (Real.log (1 / h)) ^ k →
            A.bilinearAvgError h ρ (Real.sqrt (h / s)) (Real.log (1 / h)) amp U V ≤
              C' * s ^ (-(j : ℝ)) * h ^ (ε * ρ / 4) *
                Real.sqrt (A.mhPointwise h ρ U) * Real.sqrt (A.mhPointwise h ρ V)) := by
  sorry

theorem lem_drift_outward (D : AnnulusDriftSystem)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 16) :
    ∃ sStar ζStar C_out b₀ : ℝ,
      0 < sStar ∧ sStar < 1 / 4 ∧ 0 < ζStar ∧ 0 < C_out ∧ 0 < b₀ ∧
      ∀ b ζ F, 0 < b → b ≤ b₀ → 0 ≤ ζ → ζ ≤ ζStar → D.WeakDrift b ζ F →
        b ^ (-2 : ℝ) * D.obsIntegral b F ≤ C_out * b ^ (-α) * D.bandIntegral sStar F := by
  sorry

theorem lem_drift_inward (D : AnnulusDriftSystem)
    (α sStar : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 16) (hs0 : 0 < sStar) (hs1 : sStar < 1 / 4) :
    ∃ C ζStar C_in b₀ : ℝ,
      4 < C ∧ 0 < ζStar ∧ 0 < C_in ∧ 0 < b₀ ∧
      ∀ b ζ F, 0 < b → b ≤ b₀ → 0 ≤ ζ → ζ ≤ ζStar → D.WeakDrift b ζ F →
        D.bandIntegral sStar F ≤ C_in * b ^ (-8 * α) * D.initSup b C F := by
  sorry

theorem lem_comparison_middle (P : PeriodicEnergySystem)
    (η ε ρ sStar : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 8)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 4)
    (hs0 : 0 < sStar) (hs1 : sStar < 1 / 4) :
    ∃ C_mid h₀ : ℝ, 0 < C_mid ∧ 0 < h₀ ∧
      ∀ (h : ℝ) (g₀ : P.NormalizedGroup η h), 0 < h → h ≤ h₀ → h < 1 →
        P.drift.bandIntegral sStar (P.coherentEnergy ε ρ g₀) ≤
          C_mid * h ^ (-((P.n : ℝ) + 1) * η) *
            P.drift.bandIntegral sStar (P.diagonalEnergy ε ρ g₀) := by
  sorry

theorem lem_comparison_initial (P : PeriodicEnergySystem)
    (η ε ρ C : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 8)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 4) (hC : 4 < C) :
    ∃ C_init h₀ : ℝ, 0 < C_init ∧ 0 < h₀ ∧
      ∀ (h : ℝ) (g₀ : P.NormalizedGroup η h), 0 < h → h ≤ h₀ →
        P.drift.initSup (h ^ (1 - ε)) C (P.diagonalEnergy ε ρ g₀) ≤
          C_init * (h ^ (1 - ε)) ^ (2 : ℝ) *
            h ^ (-(P.m_init + P.m_vec) * ε - criticalExp P.n * ρ) *
            (P.groupSqFnLp g₀) ^ (criticalExp P.n) := by
  sorry

theorem lem_comparison_final (P : PeriodicEnergySystem)
    (η ε ρ : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 8)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 4) :
    ∃ c_fin h₀ : ℝ, 0 < c_fin ∧ 0 < h₀ ∧
      ∀ (h : ℝ) (g₀ : P.NormalizedGroup η h), 0 < h → h ≤ h₀ → h < 1 →
        c_fin * (h ^ (1 - ε)) ^ (2 : ℝ) * h ^ (P.m_fin * ε) *
            (P.chartWaveLp ε g₀) ^ (criticalExp P.n) ≤
          (h ^ (1 - ε)) ^ (-2 : ℝ) *
            P.drift.obsIntegral (h ^ (1 - ε)) (P.coherentEnergy ε ρ g₀) := by
  sorry

theorem prop_transfer_free (S : ReverseSquareFunctionSystem)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ h f, 0 < h → h < 1 →
        S.freeWaveNorm (criticalExp S.periodic.n) h f ≤
          C * h ^ (-γ) * S.freeSqNorm (criticalExp S.periodic.n) f := by
  sorry

theorem prop_transfer_sector (S : ReverseSquareFunctionSystem)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ h g, 0 < h → h < 1 →
        S.sectorSumNorm (criticalExp S.periodic.n) h g ≤
          C * h ^ (-γ) * S.sectorSqNorm (criticalExp S.periodic.n) g := by
  sorry

theorem sec_sections_hypersurface (S : ReverseSquareFunctionSystem)
    (γ : ℝ) (hγ : 0 < γ) :
    (∃ C : ℝ, 0 < C ∧
      ∀ h c, 0 < h → h < 1 →
        S.coneSumNorm (criticalExp S.periodic.n) h c ≤
          C * h ^ (-γ) * S.coneSqNorm (criticalExp S.periodic.n) c) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ h u, 0 < h → h < 1 →
        S.surfaceSumNorm (criticalExp S.periodic.n) h u ≤
          C * h ^ (-γ) * S.surfaceSqNorm (criticalExp S.periodic.n) u) := by
  sorry

theorem cor_lower (S : ReverseSquareFunctionSystem) :
    (∀ r γ : ℝ, 2 ≤ r → r ≤ criticalExp S.periodic.n → 0 < γ →
      (∃ C₁ : ℝ, 0 < C₁ ∧
        ∀ h f, 0 < h → h < 1 → S.freeWaveNorm r h f ≤ C₁ * h ^ (-γ) * S.freeSqNorm r f) ∧
      (∃ C₂ : ℝ, 0 < C₂ ∧
        ∀ h g, 0 < h → h < 1 → S.sectorSumNorm r h g ≤ C₂ * h ^ (-γ) * S.sectorSqNorm r g) ∧
      (∃ C₃ : ℝ, 0 < C₃ ∧
        ∀ h c, 0 < h → h < 1 → S.coneSumNorm r h c ≤ C₃ * h ^ (-γ) * S.coneSqNorm r c) ∧
      (∃ C₄ : ℝ, 0 < C₄ ∧
        ∀ h u, 0 < h → h < 1 → S.surfaceSumNorm r h u ≤ C₄ * h ^ (-γ) * S.surfaceSqNorm r u)) ∧
    (∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ h f, 0 < h → h < 1 → S.freeWaveNorm 2 h f ≤ C₀ * S.freeSqNorm 2 f) ∧
      (∀ h g, 0 < h → h < 1 → S.sectorSumNorm 2 h g ≤ C₀ * S.sectorSqNorm 2 g) ∧
      (∀ h c, 0 < h → h < 1 → S.coneSumNorm 2 h c ≤ C₀ * S.coneSqNorm 2 c) ∧
      (∀ h u, 0 < h → h < 1 → S.surfaceSumNorm 2 h u ≤ C₀ * S.surfaceSqNorm 2 u)) := by
  sorry

theorem lem_uniform_diagonal (K : KnappBoundarySystem)
    (s : ℝ) (hs : criticalExp K.n < s) :
    K.UniformRescaledDiag s := by
  sorry

theorem thm_knapp_patch_strong (K : KnappBoundarySystem)
    (q : ℝ) (hq : criticalExp K.n < q) :
    ∃ M : ℝ, 0 ≤ M ∧
      K.PatchLorentzBounded (knappInputExp K.n q) (ENNReal.ofReal (knappInputExp K.n q))
        q (ENNReal.ofReal q) M := by
  sorry

theorem thm_knapp_cone_strong (K : KnappBoundarySystem)
    (q : ℝ) (hq : criticalExp K.n < q) :
    ∃ M : ℝ, 0 ≤ M ∧
      K.ConeLorentzBounded (knappInputExp K.n q) (ENNReal.ofReal (knappInputExp K.n q))
        q (ENNReal.ofReal q) M := by
  sorry

theorem thm_knapp_lorentz_sufficient (K : KnappBoundarySystem)
    (q : ℝ) (hq : criticalExp K.n < q)
    (u w : ENNReal) (hu : 1 ≤ u) (huw : u ≤ w) :
    (∃ M_p : ℝ, 0 ≤ M_p ∧ K.PatchLorentzBounded (knappInputExp K.n q) u q w M_p) ∧
    (∃ M_c : ℝ, 0 ≤ M_c ∧ K.ConeLorentzBounded (knappInputExp K.n q) u q w M_c) := by
  sorry

theorem thm_knapp_lorentz_necessary (K : KnappBoundarySystem)
    (hint : K.hasNonemptyInterior)
    (q : ℝ) (hq : criticalExp K.n < q)
    (u w : ENNReal) (hu : 1 ≤ u) (hw : 1 ≤ w)
    (M : ℝ) (hM : 0 ≤ M) :
    (K.PatchLorentzBounded (knappInputExp K.n q) u q w M → u ≤ w) ∧
    (K.ConeLorentzBounded (knappInputExp K.n q) u q w M → u ≤ w) := by
  sorry

theorem section3_quaternionic_lift_and_sign_check :
    (∀ {ι : Type} (s : Finset ι) (a b : ℝ) (B : ι → ℂ), a ^ 2 + b ^ 2 = 1 →
      let χT := ∑ i ∈ s, iotaE (ckEmbed a b) (starRingEnd ℂ (B i))
      χT = iotaE (ckEmbed a b) (starRingEnd ℂ (∑ i ∈ s, B i)) ∧
      (χT * star χT).re = (∑ i ∈ s, B i).re ^ 2 + (∑ i ∈ s, B i).im ^ 2) ∧
    (∀ {d : ℕ} (W u_v : Fin d → ℂ) (LW : ℂ) (gradLW : Fin d → ℂ),
      graphDiffPairing W LW gradLW (tangentVec W u_v LW gradLW) = 0) ∧
    (∀ {m : ℕ} (χ : Fin m → Quaternion ℝ) (ξ : Fin m → Fin 3 → ℝ),
      0 ≤ ∑ μ : Fin m, ∑ α : Fin 3, ∑ ν : Fin m, ∑ β : Fin 3,
        ξ μ α * realTensorEntry (outerCurrent χ) μ α ν β * ξ ν β) ∧
    (∀ {d : ℕ} (δ : ℝ) (u₀ v₀ : Fin d → ℝ) (L₀ : ℝ)
      (J Jinv : Matrix (Fin d) (Fin d) ℝ)
      (Wtilde utilde : Fin d → ℂ) (Ltilde : ℂ) (gradLtilde : Fin d → ℂ),
      (∀ i k : Fin d, ∑ j : Fin d, J i j * Jinv j k = if i = k then 1 else 0) →
      (∀ i j : Fin d, J i j = J j i) →
      let W : Fin d → ℂ := fun i => (u₀ i : ℂ) + (δ : ℂ) * ∑ j : Fin d, (J i j : ℂ) * Wtilde j
      let uv : Fin d → ℂ := fun i => (u₀ i : ℂ) + (δ : ℂ) * ∑ j : Fin d, (J i j : ℂ) * utilde j
      let LW : ℂ := (L₀ : ℂ) - (δ : ℂ) * ∑ i : Fin d, (v₀ i : ℂ) * ∑ j : Fin d, (J i j : ℂ) * Wtilde j
        + ((δ ^ 2 : ℝ) : ℂ) * Ltilde
      let gradLW : Fin d → ℂ := fun i =>
        -(v₀ i : ℂ) + (δ : ℂ) * ∑ j : Fin d, (Jinv j i : ℂ) * gradLtilde j
      frozenFrameMap δ u₀ v₀ L₀ J (tangentVec Wtilde utilde Ltilde gradLtilde) =
        tangentVec W uv LW gradLW) ∧
    (∀ (κ₁ v₁ κ₂ v₂ : ℝ) (B₁ B₂ : ℂ),
      twoModeTimeDiv (-1) κ₁ v₁ κ₂ v₂ B₁ B₂ = 0 ∧
      twoModeDoubleDiv (-1) κ₁ v₁ κ₂ v₂ B₁ B₂ = 0) ∧
    (∀ (N : ℝ) (B₁ B₂ : ℂ), N ≠ 0 →
      quadPhysContraction (1 / N) (N ^ 2) (1 / N) (N ^ 2) (2 / N) = -1 ∧
      quadPhysContraction (2 / N) (N ^ 2) (1 / N) (N ^ 2) (2 / N) = -(1 / 2) ∧
      twoModeTimeDiv 1 (N ^ 2) (1 / N) (N ^ 2) (2 / N) B₁ B₂ =
        3 * (B₂ * starRingEnd ℂ B₁).im ∧
      twoModeDoubleDiv 1 (N ^ 2) (1 / N) (N ^ 2) (2 / N) B₁ B₂ =
        -4 * (B₂ * starRingEnd ℂ B₁).re) := by
  sorry

theorem section3_averaging_exponents_and_schur :
    (∀ n : ℕ, 2 ≤ n → 1 - 2 / criticalExp n = 1 / (n : ℝ)) ∧
    (∀ (n : ℕ) (ρ : ℝ), 3 ≤ n → 0 < ρ → ρ < 1 / 4 →
      2 / (n : ℝ) - (1 - ρ) - 1 < -1) ∧
    (∀ (d N : ℕ) (ρ h δ : ℝ) (x : Fin d → ℝ),
      0 < ρ → ρ < 1 / 4 → 0 < h → h < 1 → h ^ 2 ≤ δ → δ ≤ 1 →
      d + 6 ≤ N →
      schurKernel δ N x ≤ δ ^ (-(1 - ρ)) * angularWeight (1 - ρ) h x) ∧
    (∀ (h s ε ρ : ℝ), 0 < h → h < 1 → 0 < ε → 0 < ρ → ρ < 1 / 4 →
      h ^ (1 - ε) ≤ s →
      Real.sqrt (h / s) * (Real.sqrt (h / s)) ^ (-(1 - ρ)) ≤ h ^ (ε * ρ / 2)) := by
  sorry

theorem section4_drift_laplacian_cores :
    (∀ T : ℝ,
      deriv (deriv outwardTimeWeight) T = (Real.pi ^ 2 / 8) * (1 - 2 * outwardTimeWeight T) ∧
      |deriv outwardTimeWeight T| ≤ (Real.pi / 2) * Real.sqrt (outwardTimeWeight T)) ∧
    (∀ α : ℝ, 0 < α → α < 1 / 16 →
      ∃ sStar ζStar cα : ℝ, 0 < sStar ∧ sStar < 1 / 4 ∧ 0 < ζStar ∧ 0 < cα ∧
        ∀ b s T ζ : ℝ, 0 < b → b < sStar / 4 → 3 * b / 2 < s → s < sStar →
          |T| ≤ 2 → 0 ≤ ζ → ζ ≤ ζStar →
          cα * s ^ (α - 2) * outwardTimeWeight T ≤
            α ^ 2 * s ^ (α - 2) * outwardTimeWeight T
            + (Real.pi ^ 2 / 8) * outwardRadialFactor α b s * (1 - 2 * outwardTimeWeight T)
            - ζ * ((1 + α) * s ^ (α - 2) * outwardTimeWeight T
              + (Real.pi / 2) * (outwardRadialFactor α b s + s ^ (α - 2) * outwardTimeWeight T))) ∧
    (∀ α : ℝ, 0 < α → α < 1 / 16 →
      ∃ C ζStar cα : ℝ, 4 < C ∧ 0 < ζStar ∧ 0 < cα ∧
        (∀ t m r ζ : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ m → m ≤ 1 / 2 → 0 ≤ r → r ≤ 1 →
          0 ≤ ζ → ζ ≤ ζStar →
          cα * (t ^ 2 + r ^ 2) ≤
            inwardLaplacianCoeff α (1 + 8 * α) t m r
            - ζ * inwardDriftBoundCoeff α (1 + 8 * α) t r) ∧
        (∀ t m r ζ : ℝ, 1 / 2 < t ^ 2 → t ≤ 1 → 1 / 2 < m → m ≤ 1 →
          0 ≤ r → r ≤ (2 : ℝ) ^ (1 / α) * (3 / 2) / C → 0 ≤ ζ → ζ ≤ ζStar →
          cα * (t ^ 2 + r ^ 2) ≤
            inwardLaplacianCoeff α (1 + 8 * α) t m r
            - ζ * inwardDriftBoundCoeff α (1 + 8 * α) t r)) ∧
    (∀ α b : ℝ, 0 < α → 0 < b → b ≤ 1 →
      1 + α - (1 + 8 * α) = -7 * α ∧ b ^ (-7 * α) ≤ b ^ (-8 * α)) := by
  sorry

theorem section5_energy_scaling_and_final_exponent :
    (∀ (n : ℕ) (F X : ℝ → ℝ) (c : ℝ), 2 ≤ n → 1 ≤ c →
      (∀ t, 1 ≤ t → t ≤ c → 0 < F t) →
      (∀ t, 1 ≤ t → t ≤ c → HasDerivAt F (X t) t) →
      (∀ t, 1 ≤ t → t ≤ c → ((n : ℝ) - 1) / ((n : ℝ) + 1) * (t * X t) ≤ F t) →
      F c ≤ c ^ (((n : ℝ) + 1) / ((n : ℝ) - 1)) * F 1) ∧
    (∀ n : ℕ, 2 ≤ n →
      (transverseDim n : ℝ) * (((n : ℝ) + 1) / ((n : ℝ) - 1)) = (n : ℝ) + 1) ∧
    (∀ (n : ℕ) (h s : ℝ), 2 ≤ n → 0 < h → h ≤ s →
      h ^ (2 : ℝ) * s ^ (2 * (transverseDim n : ℝ)) *
        (h * s) ^ (-(transverseDim n : ℝ) * criticalExp n / 2) =
        (s / h) ^ ((n : ℝ) - 2) ∧
      1 ≤ (s / h) ^ ((n : ℝ) - 2)) := by
  sorry

theorem section7_legendre_and_plate_maximal_cores :
    (∀ (C₀ : ℝ) (J : ℕ) (A : ℝ), 0 ≤ C₀ →
      ∃ C_A h₀ : ℝ, 0 < C_A ∧ 0 < h₀ ∧ h₀ < 1 / 2 ∧
        ∀ (h : ℝ) (j : ℕ), 0 < h → h ≤ h₀ → j ≤ J →
          legendreRemainderBound C₀ (Nat.ceil (Real.log (1 / h))) j ≤ C_A * h ^ A) ∧
    (∀ (B C δ : ℝ), 0 ≤ B → 0 ≤ C → 0 < δ → δ ≤ 1 →
      B ^ 2 ≤ C * Real.log (2 / δ) * B →
      B ≤ C * Real.log (2 / δ)) ∧
    (∀ n : ℕ, 2 ≤ n → holderConj (criticalExp n / 2) = (n : ℝ)) := by
  sorry

theorem section8_knapp_and_tvv_algebra (n : ℕ) (hn : 2 ≤ n) (q : ℝ) (hq : criticalExp n < q) :
    1 < knappInputExp n q ∧
    knappInputExp n q < q ∧
    q = ((n : ℝ) + 1) * holderConj (knappInputExp n q) / ((n : ℝ) - 1) ∧
    (transverseDim n : ℝ) / holderConj (knappInputExp n q) = ((transverseDim n : ℝ) + 2) / q ∧
    (-(transverseDim n : ℝ) + ((transverseDim n : ℝ) + 2) / criticalExp n
      + (transverseDim n : ℝ) / criticalExp n = 0) ∧
    (∃ γ : ℝ, 0 < γ ∧ -1 + holderConj q * (1 / holderConj (criticalExp n) + γ) < 0) ∧
    (tvvPoint n).1 - knappLineX n (tvvPoint n).2 = 1 / (2 * (n : ℝ) * ((n : ℝ) - 1)) ∧
    1 < 2 * dyadicTheta q * knappLineX n (2 / q) ∧
    0 < 1 / holderConj q - 1 / knappInputExp n q ∧
    ((n : ℝ) - 2 - (n : ℝ) / q =
      ((n : ℝ) - 2) / knappInputExp n q - (1 / holderConj q - 1 / knappInputExp n q)) := by
  sorry

theorem section8_dyadic_geometric_summation (n : ℕ) (hn : 2 ≤ n)
    (q x m : ℝ) (hq : criticalExp n < q) (hx : knappLineX n (2 / q) < x) (hm : 0 < m) :
    (∀ r : ℝ, 0 < r → m ≤ r ^ transverseDim n →
      dyadicScaleBound (transverseDim n) x (knappLineX n (2 / q)) (dyadicTheta q) m r =
        m ^ (2 * knappLineX n (2 / q)) *
          (m / r ^ transverseDim n) ^ (2 * (x - knappLineX n (2 / q)))) ∧
    (∀ r : ℝ, 0 < r → r ^ transverseDim n ≤ m →
      dyadicScaleBound (transverseDim n) x (knappLineX n (2 / q)) (dyadicTheta q) m r =
        m ^ (2 * knappLineX n (2 / q)) *
          (r ^ transverseDim n / m) ^ (2 * knappLineX n (2 / q) - 1 / dyadicTheta q)) ∧
    Summable (fun k : ℕ =>
      ((2 : ℝ) ^ (-(transverseDim n : ℝ) * (k : ℝ))) ^ (2 * (x - knappLineX n (2 / q)))) ∧
    Summable (fun k : ℕ =>
      ((2 : ℝ) ^ (-(transverseDim n : ℝ) * (k : ℝ))) ^
        (2 * knappLineX n (2 / q) - 1 / dyadicTheta q)) := by
  sorry

theorem section8_lorentz_index_necessity_core
    (u w : ENNReal) (hu : 1 ≤ u) (hw : 1 ≤ w)
    (M c₁ c₂ : ℝ) (hM : 0 ≤ M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hJ : ∀ J : ℕ, 1 ≤ J →
      c₂ * (J : ℝ) ^ (lorentzInvExp w) ≤ M * c₁ * (J : ℝ) ^ (lorentzInvExp u)) :
    u ≤ w := by
  sorry

theorem interfaces_nonvacuous :
    Nonempty TangentCurrentSystem ∧
    Nonempty AngularAveragingSystem ∧
    Nonempty AnnulusDriftSystem ∧
    Nonempty PeriodicEnergySystem ∧
    Nonempty ReverseSquareFunctionSystem ∧
    Nonempty KnappBoundarySystem := by
  sorry

end ReverseSquareKnapp
