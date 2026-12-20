-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Defs.Core
public import ReverseSquareKnapp.Defs.PaperInterfaces
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import ReverseSquareKnapp.Proofs.Section3Quaternions
import ReverseSquareKnapp.Proofs.Section4Drift
import ReverseSquareKnapp.Proofs.Section5Energy
import ReverseSquareKnapp.Proofs.Section7Transfer
import ReverseSquareKnapp.Proofs.Section8Algebra
import ReverseSquareKnapp.Proofs.Section8Main
import ReverseSquareKnapp.Proofs.Witnesses

@[expose] public section

namespace ReverseSquareKnapp

open scoped BigOperators

/-! ### Section 1: Main Reverse Square Function Estimates (Theorem 1.1) -/

/-- Theorem 1.1(a): Free-wave initial-slice reverse square function estimate for
`2 ≤ r ≤ p = 2n / (n - 1)` and every `γ > 0`. -/
theorem thm_main_free_wave (S : ReverseSquareFunctionSystem)
    (r γ : ℝ) (hr2 : 2 ≤ r) (hrp : r ≤ criticalExp S.periodic.n) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ h f, 0 < h → h < 1 →
        S.freeWaveNorm r h f ≤ C * h ^ (-γ) * S.freeSqNorm r f :=
  Proofs.thm_main_free_wave S r γ hr2 hrp hγ

/-- Theorem 1.1(b): Space-time cone-sector reverse square function estimate (both on a single
conic chart and on a general compact truncated smooth positively curved cone) for
`2 ≤ r ≤ p = 2n / (n - 1)` and every `γ > 0`. -/
theorem thm_main_cone_sector (S : ReverseSquareFunctionSystem)
    (r γ : ℝ) (hr2 : 2 ≤ r) (hrp : r ≤ criticalExp S.periodic.n) (hγ : 0 < γ) :
    (∃ C : ℝ, 0 < C ∧
      ∀ h g, 0 < h → h < 1 →
        S.sectorSumNorm r h g ≤ C * h ^ (-γ) * S.sectorSqNorm r g) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ h c, 0 < h → h < 1 →
        S.coneSumNorm r h c ≤ C * h ^ (-γ) * S.coneSqNorm r c) :=
  Proofs.thm_main_cone_sector S r γ hr2 hrp hγ

/-- Theorem 1.1(c): Reverse square function estimate on a fixed compact smooth hypersurface
patch in `ℝ^n` with definite second fundamental form, for `2 ≤ r ≤ p` and every `γ > 0`. -/
theorem thm_main_hypersurface (S : ReverseSquareFunctionSystem)
    (r γ : ℝ) (hr2 : 2 ≤ r) (hrp : r ≤ criticalExp S.periodic.n) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ h u, 0 < h → h < 1 →
        S.surfaceSumNorm r h u ≤ C * h ^ (-γ) * S.surfaceSqNorm r u :=
  Proofs.thm_main_hypersurface S r γ hr2 hrp hγ

/-- Theorem 1.1(d): At `r = 2`, all reverse square function bounds (free waves, single-chart
sectors, general truncated smooth cones, and compact positively curved hypersurface patches)
hold without loss (constant uniform in `h`). -/
theorem thm_main_L2_lossless (S : ReverseSquareFunctionSystem) :
    ∃ C : ℝ, 0 < C ∧
      (∀ h f, 0 < h → h < 1 → S.freeWaveNorm 2 h f ≤ C * S.freeSqNorm 2 f) ∧
      (∀ h g, 0 < h → h < 1 → S.sectorSumNorm 2 h g ≤ C * S.sectorSqNorm 2 g) ∧
      (∀ h c, 0 < h → h < 1 → S.coneSumNorm 2 h c ≤ C * S.coneSqNorm 2 c) ∧
      (∀ h u, 0 < h → h < 1 → S.surfaceSumNorm 2 h u ≤ C * S.surfaceSqNorm 2 u) :=
  Proofs.thm_main_L2_lossless S

/-! ### Section 2: Periodic Formulation at Critical Exponent (Theorem 2.1) -/

/-- Theorem 2.1: Periodic torus reverse square function estimate at `r = p = 2n / (n - 1)`
with explicit dimension-only loss exponent `(2n + 4) η` for `0 < η < 1 / 8`, on `h`-indexed
periodic data with cap aperture `C h^{1/2 - η}`. -/
theorem thm_periodic (P : PeriodicEnergySystem) :
    ∀ η : ℝ, 0 < η → η < 1 / 8 →
      ∃ C_η : ℝ, 0 < C_η ∧
        ∀ (h : ℝ) (g : P.PeriodicData η h), 0 < h → h < 1 →
          P.smoothWaveLp g ≤ C_η * h ^ (-((2 * (P.n : ℝ) + 4) * η)) * P.squareFnLp g :=
  Proofs.thm_periodic P

/-! ### Section 3: Tangent Current & Angular Averaging (Propositions 3.1 and 3.2) -/

/-- Proposition 3.1: Tangent current positivity, tangency, exact product rule for `g(Φ/b)`,
and uniform pair-defect symbol bounds (with constants `C_M, C_N` independent of `h, s` and
explicit symbol evaluation via `T.evalPair`) across all four divergence slots (`Fin 4`) on
the domain `b = h^{1 - ε} ≤ s ≤ 3`. -/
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
          C_N * h ^ N) :=
  Proofs.prop_current T

/-- Proposition 3.2(1): Angular modulation average `L^{p/2}` input bound (`h^{-2ρ}` for `n = 2`,
uniform for `n ≥ 3`), matching bound for `M_h[f]`, and independent pointwise atom lower bound
`M_h[U] ≥ J_h * |U|²` (quantified outside `Input`). -/
theorem prop_averaging_input (A : AngularAveragingSystem)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 4) :
    (∃ C : ℝ, 0 < C ∧
      ∀ h f, 0 < h → h < 1 →
        A.mhLpHalf h ρ f ≤ A.avgInputLpHalf h ρ f ∧
        A.avgInputLpHalf h ρ f ≤ A.intLpSq h ρ f ∧
        A.intLpSq h ρ f ≤ C * (if A.n = 2 then h ^ (-2 * ρ) else 1) * (A.lpNorm f) ^ 2) ∧
    (∀ h U, 0 < h → h < 1 → A.atomConvPointwise h U ≤ A.mhPointwise h ρ U) :=
  Proofs.prop_averaging_input A ρ hρ0 hρ1

/-- Proposition 3.2(2): Bilinear angular-average error control `A R^{2d} δ^{-(1-ρ)} M_h[U]^{1/2} M_h[V]^{1/2}`,
together with the positive power-saving bound `C' s^{-j} h^{ε ρ / 4}` when `b = h^{1-ε} ≤ s ≤ 4`,
`δ = √(h / s)`, `R = log(1 / h)`, and `amp ≤ C₀ s^{-j} δ R^k`. -/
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
                Real.sqrt (A.mhPointwise h ρ U) * Real.sqrt (A.mhPointwise h ρ V)) :=
  Proofs.prop_averaging_bilinear A ρ hρ0 hρ1

/-! ### Section 4: Annulus Propagation with Drift (Lemma 4.1) -/

/-- Lemma 4.1(a): Outward drift propagation (4.2) from the band `A` to `2b < s < 3b, |T| ≤ 1`. -/
theorem lem_drift_outward (D : AnnulusDriftSystem)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 16) :
    ∃ sStar ζStar C_out b₀ : ℝ,
      0 < sStar ∧ sStar < 1 / 4 ∧ 0 < ζStar ∧ 0 < C_out ∧ 0 < b₀ ∧
      ∀ b ζ F, 0 < b → b ≤ b₀ → 0 ≤ ζ → ζ ≤ ζStar → D.WeakDrift b ζ F →
        b ^ (-2 : ℝ) * D.obsIntegral b F ≤ C_out * b ^ (-α) * D.bandIntegral sStar F :=
  Proofs.lem_drift_outward D α hα0 hα1

/-- Lemma 4.1(b): Inward drift propagation (4.3) from `{s > b, R ≤ C b}` to the band `A` for
any band radius `s_* ∈ (0, 1/4)` (sharing `s_*` with Lemma 4.1(a)). -/
theorem lem_drift_inward (D : AnnulusDriftSystem)
    (α sStar : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 16) (hs0 : 0 < sStar) (hs1 : sStar < 1 / 4) :
    ∃ C ζStar C_in b₀ : ℝ,
      4 < C ∧ 0 < ζStar ∧ 0 < C_in ∧ 0 < b₀ ∧
      ∀ b ζ F, 0 < b → b ≤ b₀ → 0 ≤ ζ → ζ ≤ ζStar → D.WeakDrift b ζ F →
        D.bandIntegral sStar F ≤ C_in * b ^ (-8 * α) * D.initSup b C F :=
  Proofs.lem_drift_inward D α sStar hα0 hα1 hs0 hs1

/-! ### Section 6: Coherent vs Diagonal Energy Comparisons (Lemma 6.1) -/

/-- Lemma 6.1(a): Integrated middle-band energy comparison (6.1), `∫_A F_c ≲ h^{-(n+1) η} ∫_A F_d`
for normalized analytic-chart groups. -/
theorem lem_comparison_middle (P : PeriodicEnergySystem)
    (η ε ρ sStar : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 8)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 4)
    (hs0 : 0 < sStar) (hs1 : sStar < 1 / 4) :
    ∃ C_mid h₀ : ℝ, 0 < C_mid ∧ 0 < h₀ ∧
      ∀ (h : ℝ) (g₀ : P.NormalizedGroup η h), 0 < h → h ≤ h₀ → h < 1 →
        P.drift.bandIntegral sStar (P.coherentEnergy ε ρ g₀) ≤
          C_mid * h ^ (-((P.n : ℝ) + 1) * η) *
            P.drift.bandIntegral sStar (P.diagonalEnergy ε ρ g₀) :=
  Proofs.lem_comparison_middle P η ε ρ sStar hη0 hη1 hε0 hε1 hρ0 hρ1 hs0 hs1

/-- Lemma 6.1(b): Initial-slice diagonal energy upper bound (6.2),
`sup_{s > b, R ≤ C b} F_d ≲ b² h^{-(m_init + m_vec) ε - p ρ} ‖S_{g₀}‖_p^p` on normalized groups. -/
theorem lem_comparison_initial (P : PeriodicEnergySystem)
    (η ε ρ C : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 8)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 4) (hC : 4 < C) :
    ∃ C_init h₀ : ℝ, 0 < C_init ∧ 0 < h₀ ∧
      ∀ (h : ℝ) (g₀ : P.NormalizedGroup η h), 0 < h → h ≤ h₀ →
        P.drift.initSup (h ^ (1 - ε)) C (P.diagonalEnergy ε ρ g₀) ≤
          C_init * (h ^ (1 - ε)) ^ (2 : ℝ) *
            h ^ (-(P.m_init + P.m_vec) * ε - criticalExp P.n * ρ) *
            (P.groupSqFnLp g₀) ^ (criticalExp P.n) :=
  Proofs.lem_comparison_initial P η ε ρ C hη0 hη1 hε0 hε1 hρ0 hρ1 hC

/-- Lemma 6.1(c): Integrated final observation-band coherent energy lower bound (6.3) on
normalized groups, retaining the `b²` factor from integrating `F_c ≳ b² h^{m_fin ε} ‖G(T)‖_p^p`
over the 2D annulus `2b < s < 3b` of area `5 π b²` and dividing by `b²`. -/
theorem lem_comparison_final (P : PeriodicEnergySystem)
    (η ε ρ : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 8)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 4) :
    ∃ c_fin h₀ : ℝ, 0 < c_fin ∧ 0 < h₀ ∧
      ∀ (h : ℝ) (g₀ : P.NormalizedGroup η h), 0 < h → h ≤ h₀ → h < 1 →
        c_fin * (h ^ (1 - ε)) ^ (2 : ℝ) * h ^ (P.m_fin * ε) *
            (P.chartWaveLp ε g₀) ^ (criticalExp P.n) ≤
          (h ^ (1 - ε)) ^ (-2 : ℝ) *
            P.drift.obsIntegral (h ^ (1 - ε)) (P.coherentEnergy ε ρ g₀) :=
  Proofs.lem_comparison_final P η ε ρ hη0 hη1 hε0 hε1 hρ0 hρ1

/-! ### Section 7: Transfer, Sections, and Lower Exponents (Prop 7.1, Sec 7.1, Cor 7.2) -/

/-- Proposition 7.1(a): Transfer from periodic waves to Euclidean free waves (7.1) at `r = p`. -/
theorem prop_transfer_free (S : ReverseSquareFunctionSystem)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ h f, 0 < h → h < 1 →
        S.freeWaveNorm (criticalExp S.periodic.n) h f ≤
          C * h ^ (-γ) * S.freeSqNorm (criticalExp S.periodic.n) f :=
  Proofs.prop_transfer_free S γ hγ

/-- Proposition 7.1(b): Transfer to single-chart space-time cone-sector data (7.2) at `r = p`. -/
theorem prop_transfer_sector (S : ReverseSquareFunctionSystem)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ h g, 0 < h → h < 1 →
        S.sectorSumNorm (criticalExp S.periodic.n) h g ≤
          C * h ^ (-γ) * S.sectorSqNorm (criticalExp S.periodic.n) g :=
  Proofs.prop_transfer_sector S γ hγ

/-- Section 7.1: Critical `r = p` reverse square function estimates on general compact
truncated smooth positively curved cones and on compact smooth positively curved hypersurface
patches in `ℝ^n`, deduced from Proposition 7.1(b) via finite chart covers and affine sections. -/
theorem sec_sections_hypersurface (S : ReverseSquareFunctionSystem)
    (γ : ℝ) (hγ : 0 < γ) :
    (∃ C : ℝ, 0 < C ∧
      ∀ h c, 0 < h → h < 1 →
        S.coneSumNorm (criticalExp S.periodic.n) h c ≤
          C * h ^ (-γ) * S.coneSqNorm (criticalExp S.periodic.n) c) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ h u, 0 < h → h < 1 →
        S.surfaceSumNorm (criticalExp S.periodic.n) h u ≤
          C * h ^ (-γ) * S.surfaceSqNorm (criticalExp S.periodic.n) u) :=
  Proofs.sec_sections_hypersurface S γ hγ

/-- Corollary 7.2: Lower exponents `2 ≤ r ≤ p = 2n / (n - 1)` for free waves, single-chart
sectors, general truncated cones, and hypersurface sections with loss `h^{-γ}` for every
`γ > 0`, and uniform lossless constant at `r = 2`. -/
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
      (∀ h u, 0 < h → h < 1 → S.surfaceSumNorm 2 h u ≤ C₀ * S.surfaceSqNorm 2 u)) :=
  Proofs.cor_lower S

/-! ### Section 8: Finite Knapp Scaling Boundary (Theorem 8.1 and Lemma 8.2) -/

/-- Lemma 8.2: Uniform diagonal extension estimate `E_{z,r} : L^s(D) → L^s(ℝ^n)` for every
`s > p_c = 2n / (n - 1)`. -/
theorem lem_uniform_diagonal (K : KnappBoundarySystem)
    (s : ℝ) (hs : criticalExp K.n < s) :
    K.UniformRescaledDiag s :=
  Proofs.lem_uniform_diagonal K s hs

/-- Theorem 8.1(a): Strong Fourier extension `E_Σ : L^a → L^q` on the finite Knapp boundary
`p_c < q < ∞`, `1 / a = 1 - (d + 2) / (d q)`. -/
theorem thm_knapp_patch_strong (K : KnappBoundarySystem)
    (q : ℝ) (hq : criticalExp K.n < q) :
    ∃ M : ℝ, 0 ≤ M ∧
      K.PatchLorentzBounded (knappInputExp K.n q) (ENNReal.ofReal (knappInputExp K.n q))
        q (ENNReal.ofReal q) M :=
  Proofs.thm_knapp_patch_strong K q hq

/-- Theorem 8.1(b): Strong Fourier extension on the entire homogeneous cone `(r ω, r)`,
`0 < r < ∞`, `ω ∈ Σ`, with measure `r^{n-2} dr dσ(ω)`. -/
theorem thm_knapp_cone_strong (K : KnappBoundarySystem)
    (q : ℝ) (hq : criticalExp K.n < q) :
    ∃ M : ℝ, 0 ≤ M ∧
      K.ConeLorentzBounded (knappInputExp K.n q) (ENNReal.ofReal (knappInputExp K.n q))
        q (ENNReal.ofReal q) M :=
  Proofs.thm_knapp_cone_strong K q hq

/-- Theorem 8.1(c): Sufficiency of the Lorentz index condition `1 ≤ u ≤ w ≤ ∞` for both the
positively curved hypersurface patch and the entire homogeneous cone on the finite Knapp line
(no interior assumption required). -/
theorem thm_knapp_lorentz_sufficient (K : KnappBoundarySystem)
    (q : ℝ) (hq : criticalExp K.n < q)
    (u w : ENNReal) (hu : 1 ≤ u) (huw : u ≤ w) :
    (∃ M_p : ℝ, 0 ≤ M_p ∧ K.PatchLorentzBounded (knappInputExp K.n q) u q w M_p) ∧
    (∃ M_c : ℝ, 0 ≤ M_c ∧ K.ConeLorentzBounded (knappInputExp K.n q) u q w M_c) :=
  Proofs.thm_knapp_lorentz_sufficient K q hq u w hu huw

/-- Theorem 8.1(d): Necessity of the Lorentz index condition `u ≤ w` when the patch has
nonempty relative interior, independently for the hypersurface patch and for the entire
homogeneous cone (with `u, w ∈ [1, ∞]`, including `⊤`). -/
theorem thm_knapp_lorentz_necessary (K : KnappBoundarySystem)
    (hint : K.hasNonemptyInterior)
    (q : ℝ) (hq : criticalExp K.n < q)
    (u w : ENNReal) (hu : 1 ≤ u) (hw : 1 ≤ w)
    (M : ℝ) (hM : 0 ≤ M) :
    (K.PatchLorentzBounded (knappInputExp K.n q) u q w M → u ≤ w) ∧
    (K.ConeLorentzBounded (knappInputExp K.n q) u q w M → u ≤ w) :=
  Proofs.thm_knapp_lorentz_necessary K hint q hq u w hu hw M hM

/-! ### Unconditional Mathlib-Only Mathematical Cores -/

/-- Section 3 unconditional core: quaternionic `ι_e` isometry and summed time-row identity
`(A_0)_{TT} = |∑ B|²`, exact tangency `dΦ(V_v) = 0`, positive semidefiniteness of `A_0^ℝ`,
frozen-frame linear relation `D(V~_y) = V_v`, and the contracted two-mode quadratic-phase
sign test (`σ = -1` conjugated vanishes identically vs `σ = +1` unconjugated gives `3 Im(C)`
and `-4 Re(C)` at `κ₁ = κ₂ = N²`, `v₁ = 1/N`, `v₂ = 2/N`). -/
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
        -4 * (B₂ * starRingEnd ℂ B₁).re) :=
  Proofs.section3_quaternionic_lift_and_sign_check

/-- Section 3.1 unconditional core: interpolation exponent `1 - 2/p = 1/n`, radial integral
convergence threshold (`n ≥ 3` vs `n = 2`), pointwise Schur atom majorization
`K_δ(x) ≤ δ^{-(1-ρ)} w_h(x)`, and positive power-saving exponent `δ · δ^{-(1-ρ)} ≤ h^{ε ρ / 2}`. -/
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
      Real.sqrt (h / s) * (Real.sqrt (h / s)) ^ (-(1 - ρ)) ≤ h ^ (ε * ρ / 2)) :=
  Proofs.section3_averaging_exponents_and_schur

/-- Section 4 unconditional core: outward time-weight ODE `w'' = (π²/8)(1 - 2w)` and
`|w'| ≤ (π/2) √w`, pointwise outward and inward drift Laplacian inequalities for `0 < α < 1/16`,
and the inward exponent comparison `1 + α - (1 + 8α) = -7α` with `b^{-7α} ≤ b^{-8α}`. -/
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
      1 + α - (1 + 8 * α) = -7 * α ∧ b ^ (-7 * α) ≤ b ^ (-8 * α)) :=
  Proofs.section4_drift_laplacian_cores

/-- Sections 5 & 6 unconditional core: logarithmic-derivative energy scaling law
`F(c) ≤ c^{(n+1)/(n-1)} F(1)` for `c ≥ 1` from (5.3), middle-band exponent identity
`d * (n+1)/(n-1) = n + 1`, and Lemma 6.1(c) exact cancellation `h² s^{2d} (hs)^{-dp/2} = (s/h)^{n-2} ≥ 1`. -/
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
      1 ≤ (s / h) ^ ((n : ℝ) - 2)) :=
  Proofs.section5_energy_scaling_and_final_exponent

/-- Section 7 unconditional core: super-polynomial decay of the Legendre reproducing-kernel
remainder `legendreRemainderBound C₀ ⌈log(1/h)⌉ j ≤ C_A h^A`, plate maximal operator
self-improvement bootstrap `B² ≤ C log(2/δ) B → B ≤ C log(2/δ)`, and duality exponent
`(p/2)' = n`. -/
theorem section7_legendre_and_plate_maximal_cores :
    (∀ (C₀ : ℝ) (J : ℕ) (A : ℝ), 0 ≤ C₀ →
      ∃ C_A h₀ : ℝ, 0 < C_A ∧ 0 < h₀ ∧ h₀ < 1 / 2 ∧
        ∀ (h : ℝ) (j : ℕ), 0 < h → h ≤ h₀ → j ≤ J →
          legendreRemainderBound C₀ (Nat.ceil (Real.log (1 / h))) j ≤ C_A * h ^ A) ∧
    (∀ (B C δ : ℝ), 0 ≤ B → 0 ≤ C → 0 < δ → δ ≤ 1 →
      B ^ 2 ≤ C * Real.log (2 / δ) * B →
      B ≤ C * Real.log (2 / δ)) ∧
    (∀ n : ℕ, 2 ≤ n → holderConj (criticalExp n / 2) = (n : ℝ)) :=
  Proofs.section7_legendre_and_plate_maximal_cores

/-- Section 8 unconditional algebra core: Knapp scaling identities (`1 < a < q`,
`q = (n+1) a' / (n-1)`, `d / a' = (d+2) / q`), Lemma 8.2 rescaling invariance and dyadic
lattice exponent decay, TVV bilinear excess `1 / (2 n (n - 1)) > 0`, `2 θ x_K(2/q) > 1`, and
Nicola slicing exponent identities `1/α = 1/q' - 1/a > 0` and `n - 2 - n/q = (n-2)/a - 1/α`. -/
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
      ((n : ℝ) - 2) / knappInputExp n q - (1 / holderConj q - 1 / knappInputExp n q)) :=
  Proofs.section8_knapp_and_tvv_algebra n hn q hq

/-- Section 8.2 unconditional dyadic summation core: exact reformulation of `dyadicScaleBound`
in both scale regimes (`r^d ≥ m` and `r^d < m`) and summability of both resulting dyadic
geometric series whenever `x > x_K(2/q)` and `2 θ x_K(2/q) > 1`. -/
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
        (2 * knappLineX n (2 / q) - 1 / dyadicTheta q)) :=
  Proofs.section8_dyadic_geometric_summation n hn q x m hq hx hm

/-- Section 8.3 unconditional Lorentz index necessity core: over `[1, ∞]` (`ENNReal`), the
asymptotic Knapp-family bound `c₂ J^{1/w} ≤ M c₁ J^{1/u}` for all `J ≥ 1` forces `u ≤ w`. -/
theorem section8_lorentz_index_necessity_core
    (u w : ENNReal) (hu : 1 ≤ u) (hw : 1 ≤ w)
    (M c₁ c₂ : ℝ) (hM : 0 ≤ M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hJ : ∀ J : ℕ, 1 ≤ J →
      c₂ * (J : ℝ) ^ (lorentzInvExp w) ≤ M * c₁ * (J : ℝ) ^ (lorentzInvExp u)) :
    u ≤ w :=
  Proofs.section8_lorentz_index_necessity_core u w hu hw M c₁ c₂ hM hc₁ hc₂ hJ

/-- Abstract non-vacuity witnesses showing logical consistency of all six explicit interface
structures (abstract models only; not constructions of the analytic PDE or Fourier operators). -/
theorem interfaces_nonvacuous :
    Nonempty TangentCurrentSystem ∧
    Nonempty AngularAveragingSystem ∧
    Nonempty AnnulusDriftSystem ∧
    Nonempty PeriodicEnergySystem ∧
    Nonempty ReverseSquareFunctionSystem ∧
    Nonempty KnappBoundarySystem :=
  Proofs.interfaces_nonvacuous

end ReverseSquareKnapp
