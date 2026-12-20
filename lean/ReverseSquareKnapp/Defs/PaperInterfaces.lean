-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Defs.Core
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

@[expose] public section

namespace ReverseSquareKnapp

/-! ### Explicit Paper Interfaces (Sections 1–8)

Each structure below records the analytic objects, outside published/preprint inputs, and
unformalized PDE / Fourier-analytic machinery used by the paper's deductions, without assuming
any conclusion of the paper's numbered theorems, propositions, lemmas, or corollaries. -/

/-- Interface for Section 3 (Proposition 3.1: estimates before angular averaging).
Covers all four divergence slots (`Fin 4`: three time components of `div A_0^ℝ` for `j = 1`,
and the scalar double divergence `div div A_0^ℝ` for `j = 2`) on the paper's exact auxiliary
radius domain `b = h^{1 - ε} ≤ s ≤ 3`. Separates outer-product positivity, tangency from
`dΦ(V_v) = 0`, holomorphicity product rule [OAI, (3.3)–(3.4)], independent full quadratic-model
conservation [OAI, Proposition 2.2; Chen, (3.4)], frozen-frame Taylor difference, and uniform
Gaussian tail bounds (with `K`, `C_M`, `C_N` independent of `h, s`). Pair-defect sums act
explicitly through `evalPair` on `defectSym` and mode data. -/
structure TangentCurrentSystem where
  /-- Spatial dimension `n ≥ 2`. -/
  n : ℕ
  hn : 2 ≤ n
  /-- Fixed small chart parameter `ε ∈ (0, 1 / 4)` setting `b = h^{1 - ε}`. -/
  ε : ℝ
  hε0 : 0 < ε
  hε1 : ε < 1 / 4
  /-- Bounded count `K` of bilinear pair-defect sums (independent of `h, s`). -/
  K : ℕ
  /-- Pair-defect symbol type and normalized mode-coefficient family (`∑ |c_{κ,v}|² ≤ 1`). -/
  DefectSym : Type
  ModeData : Type
  /-- Zero mode family (used to ensure non-vacuous symbol evaluation). -/
  zeroMode : ModeData
  /-- Smoothness `C^M` seminorm of a pair-defect symbol. -/
  symNorm : ℕ → DefectSym → ℝ
  /-- Support bound `|scaled slopes|, |Im W|/δ ≤ 2 log(1/h)`. -/
  symSupported : ℝ → DefectSym → Prop
  /-- Real bilinear evaluation `∑_{a,a'} D_{a,a'} B_a^{(r)} B_{a'}^{(r')}` of a symbol on
  mode data (vanishes when mode data vanish). -/
  evalPair : DefectSym → ModeData → ℝ
  h_eval_zero : ∀ S, evalPair S zeroMode = 0
  /-- Scaled divergence error `s^j D_j A_0` across all four slots (`Fin 4`: slots `0, 1, 2` are
  the three time components of `div A_0^ℝ` with `j = 1`; slot `3` is `div div A_0^ℝ` with `j = 2`). -/
  scaledDivError : Fin 4 → ℝ → ℝ → ModeData → ℝ
  /-- Pair-defect symbols indexed by divergence slot `c : Fin 4`, scale `(h, s)`, and term `i : Fin K`. -/
  defectSym : Fin 4 → ℝ → ℝ → Fin K → DefectSym
  /-- Reference quadratic-model defect symbol norm. -/
  quadSymNorm : ℕ → Fin 4 → ℝ → ℝ → Fin K → ℝ
  /-- Exact product-rule identity `D_j(g(Φ/b) A_0) = g(Φ/b) D_j A_0` across all four slots. -/
  productRuleHolds : Fin 4 → Prop
  /-- Positive semidefiniteness of `A_0 = χ χ^*` and tangency `(∂Φ) A_0 = 0`. -/
  currentPSD : Prop
  currentTangent : Prop
  /-- Outer-product positivity transfers from the algebraic quaternion PSD form to `A_0`. -/
  h_psd_from_outer :
    (∀ {m : ℕ} (χ : Fin m → Quaternion ℝ) (ξ : Fin m → Fin 3 → ℝ),
      0 ≤ ∑ μ : Fin m, ∑ α : Fin 3, ∑ ν : Fin m, ∑ β : Fin 3,
        ξ μ α * realTensorEntry (outerCurrent χ) μ α ν β * ξ ν β) →
    currentPSD
  /-- Graph differential annihilation `dΦ(V_v) = 0` gives tangency `(∂Φ) A_0 = 0`. -/
  h_tangent_from_dPhi :
    (∀ {d : ℕ} (W u_v : Fin d → ℂ) (LW : ℂ) (gradLW : Fin d → ℂ),
      graphDiffPairing W LW gradLW (tangentVec W u_v LW gradLW) = 0) →
    currentTangent
  /-- Holomorphicity chain rule [OAI, (3.3)–(3.4)]: tangency implies `D_j(g A_0) = g D_j A_0`. -/
  h_product_rule : currentTangent → ∀ c : Fin 4, productRuleHolds c
  /-- Support localization after smooth cutoffs to `2 δ log(1/h)` on `b = h^{1 - ε} ≤ s ≤ 3`. -/
  h_sym_supported :
    ∀ (c : Fin 4) (h s : ℝ) (i : Fin K),
      0 < h → h < 1 → h ^ (1 - ε) ≤ s → s ≤ 3 →
      symSupported (Real.log (1 / h)) (defectSym c h s i)
  /-- Independent full quadratic-model conservation [OAI, Proposition 2.2] with conjugated-mode
  conventions [OAI, (2.1), (2.6), (2.14); Chen, (3.4)]: the quadratic-part bilinear symbol
  vanishes identically in all dimensions and all four divergence slots. -/
  h_oai_quad_conservation :
    ∀ (M : ℕ) (c : Fin 4) (h s : ℝ) (i : Fin K),
      quadSymNorm M c h s i = 0
  /-- Frozen-frame Taylor comparison (uniform constant `C_M` independent of `h, s`):
  replacing the normalized phase and Legendre transform by their quadratic parts changes each
  symbol in `C^M` by at most `C_M δ (1 + ℓ)^{C_M}` on `b = h^{1 - ε} ≤ s ≤ 3`. -/
  h_taylor_diff :
    ∀ M : ℕ, ∃ C_M : ℝ, 0 < C_M ∧
      ∀ (c : Fin 4) (h s : ℝ) (i : Fin K),
        0 < h → h < 1 → h ^ (1 - ε) ≤ s → s ≤ 3 →
        symNorm M (defectSym c h s i) - quadSymNorm M c h s i ≤
          C_M * Real.sqrt (h / s) * (1 + Real.log (1 / h)) ^ C_M
  /-- Uniform Gaussian tail outside the `2 δ ℓ` cutoff on `b = h^{1 - ε} ≤ s ≤ 3` (uniform
  constant `C_N` independent of `h, s, modes`), with the pair sum evaluated through `evalPair`. -/
  h_gaussian_tail :
    ∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧
      ∀ (c : Fin 4) (h s : ℝ) (modes : ModeData),
        0 < h → h < 1 → h ^ (1 - ε) ≤ s → s ≤ 3 →
        |scaledDivError c h s modes - ∑ i : Fin K, evalPair (defectSym c h s i) modes| ≤
          C_N * h ^ N

/-- Interface for Section 3.1 (Proposition 3.2: averaging angular modulations).
Separates the intermediate multiplier-integral factorization and Fourier-inversion / Schur
convolution factor from the deduced bounds (3.6), (3.7), and the positive power-saving
corollary `s^{-j} h^{ε ρ / 4}`. -/
structure AngularAveragingSystem where
  /-- Spatial dimension `n ≥ 2`. -/
  n : ℕ
  hn : 2 ≤ n
  /-- Spatial inputs and mode families on the fixed patch. -/
  Input : Type
  Mode : Type
  /-- `L^p` norm of a spatial input `f`. -/
  lpNorm : Input → ℝ
  /-- `L^{p/2}` norm of `∫ |f_a|^2 dν_h(a)`. -/
  avgInputLpHalf : ℝ → ℝ → Input → ℝ
  /-- Integral `∫ ‖f_a‖_p^2 dν_h(a)`. -/
  intLpSq : ℝ → ℝ → Input → ℝ
  /-- `L^{p/2}` norm of `M_h[f]`. -/
  mhLpHalf : ℝ → ℝ → Input → ℝ
  /-- Radial multiplier integral `∫_1^∞ t^{2/n - (1 - ρ) - 1} ⟨h² t⟩^{-4} dt + 1`. -/
  radialWeightIntegral : ℝ → ℝ → ℝ
  /-- Schur convolution factor `sup_x (K_δ * ν_h)(x) / w_h(x)` in (3.8). -/
  schurConvFactor : ℝ → ℝ → ℝ → ℝ
  /-- Pointwise value of `M_h[U](X)` and `J_h * |U|^2(X)`. -/
  mhPointwise : ℝ → ℝ → Mode → ℝ
  atomConvPointwise : ℝ → Mode → ℝ
  /-- Averaged bilinear error `J_h *_X ∫ |B_a[U, V]| dν_h(a)` for symbol amplitude `amp`,
  support radius `R`, angular scale `δ`, parameter `ρ`, scale `h`. -/
  bilinearAvgError : ℝ → ℝ → ℝ → ℝ → ℝ → Mode → Mode → ℝ
  /-- Nonnegativity of norms, integrals, and densities. -/
  h_lp_nonneg : ∀ f, 0 ≤ lpNorm f
  h_mh_nonneg : ∀ h ρ U, 0 ≤ mhPointwise h ρ U
  h_rad_nonneg : ∀ ρ h, 0 ≤ radialWeightIntegral ρ h
  h_schur_nonneg : ∀ ρ h δ, 0 ≤ schurConvFactor ρ h δ
  /-- Minkowski's inequality `‖∫ |f_a|^2 dν_h‖_{p/2} ≤ ∫ ‖f_a‖_p^2 dν_h` and Young convolution
  bound `‖M_h[f]‖_{p/2} ≤ ‖∫ |f_a|^2 dν_h‖_{p/2}`. -/
  h_minkowski : ∀ h ρ f, 0 < h → h < 1 → 0 < ρ → ρ < 1 / 4 →
    avgInputLpHalf h ρ f ≤ intLpSq h ρ f ∧ mhLpHalf h ρ f ≤ avgInputLpHalf h ρ f
  /-- Pointwise lower bound from the unit Dirac atom `δ_0` in `ν_h = δ_0 + w_h da`. -/
  h_atom_lower : ∀ h ρ U, 0 < h → h < 1 → 0 < ρ → ρ < 1 / 4 →
    atomConvPointwise h U ≤ mhPointwise h ρ U
  /-- Plancherel + `L^2/L^∞` interpolation (`‖f_a‖_p ≲ ⟨a⟩^{1 - 2/p} ‖f‖_p`, using `1 - 2/p = 1/n`)
  factors `∫ ‖f_a‖_p^2 dν_h` through the radial integral `radialWeightIntegral ρ h`. -/
  h_multiplier_factor :
    (1 - 2 / criticalExp n = 1 / (n : ℝ)) →
    ∃ C_m : ℝ, 0 < C_m ∧
      ∀ ρ h f, 0 < ρ → ρ < 1 / 4 → 0 < h → h < 1 →
        intLpSq h ρ f ≤ C_m * radialWeightIntegral ρ h * (lpNorm f) ^ 2
  /-- Radial integral upper bound: uniform for `n ≥ 3` (using `2/n - (1 - ρ) - 1 < -1`),
  and `O_ρ(h^{-2 ρ})` for `n = 2` (from the cutoff `⟨h² t⟩^{-4}`). -/
  h_radial_integral_bound :
    ∀ ρ, 0 < ρ → ρ < 1 / 4 →
      (3 ≤ n → 2 / (n : ℝ) - (1 - ρ) - 1 < -1 →
        ∃ C_r : ℝ, 0 < C_r ∧ ∀ h, 0 < h → h < 1 → radialWeightIntegral ρ h ≤ C_r) ∧
      (n = 2 →
        ∃ C_r : ℝ, 0 < C_r ∧ ∀ h, 0 < h → h < 1 → radialWeightIntegral ρ h ≤ C_r * h ^ (-2 * ρ))
  /-- Fourier inversion of `B`, lattice radial shift `J_h(X + h t e_n) ≲ ⟨t⟩^M J_h(X)`,
  and Cauchy–Schwarz factor the bilinear error through `schurConvFactor ρ h δ`. -/
  h_fourier_inversion_factor :
    ∃ C_f : ℝ, 0 < C_f ∧
      ∀ ρ h δ R amp U V, 0 < ρ → ρ < 1 / 4 → 0 < h → h < 1 →
        h ^ 2 ≤ δ → δ ≤ 1 → 1 ≤ R → 0 ≤ amp →
        bilinearAvgError h ρ δ R amp U V ≤
          C_f * amp * R ^ (2 * transverseDim n) * schurConvFactor ρ h δ *
            Real.sqrt (mhPointwise h ρ U) * Real.sqrt (mhPointwise h ρ V)
  /-- Schur convolution inequality (3.8): splitting `|a| ≤ |x|/2` and `|a| > |x|/2`, paired
  with the unconditional atom bound `K_δ(x) ≤ δ^{-(1-ρ)} w_h(x)`, bounds `schurConvFactor`. -/
  h_schur_conv_bound :
    (∀ (d N : ℕ) (ρ h δ : ℝ) (x : Fin d → ℝ),
      0 < ρ → ρ < 1 / 4 → 0 < h → h < 1 → h ^ 2 ≤ δ → δ ≤ 1 → d + 6 ≤ N →
      schurKernel δ N x ≤ δ ^ (-(1 - ρ)) * angularWeight (1 - ρ) h x) →
    ∀ ρ, 0 < ρ → ρ < 1 / 4 →
      ∃ C_s : ℝ, 0 < C_s ∧
        ∀ h δ, 0 < h → h < 1 → h ^ 2 ≤ δ → δ ≤ 1 →
          schurConvFactor ρ h δ ≤ C_s * δ ^ (-(1 - ρ))

/-- Interface for Section 4 (Lemma 4.1: propagation through an annulus with drift).
Separates the distributional weak-drift inequality (4.1) and mollification of positive-part
test functions from the explicit pointwise Laplacian inequalities proved unconditionally in
`Proofs/Section4Drift.lean`. -/
structure AnnulusDriftSystem where
  /-- Nonnegative smooth energy function `F(z)` on `{b < s < 3}` for small `b > 0`. -/
  EnergyFn : Type
  /-- Weak-drift hypothesis (4.1) with drift constant `ζ` on `{b < s < 3}`. -/
  WeakDrift : ℝ → ℝ → EnergyFn → Prop
  /-- Integral `∫_{|T| ≤ 1, 2b < s < 3b} F dz`. -/
  obsIntegral : ℝ → EnergyFn → ℝ
  /-- Integral `∫_{A} F dz` over `A = {|T| ≤ 2, s_* ≤ s ≤ 2 s_*}`. -/
  bandIntegral : ℝ → EnergyFn → ℝ
  /-- Supremum `sup_{s > b, R ≤ C b} F`. -/
  initSup : ℝ → ℝ → EnergyFn → ℝ
  /-- Nonnegativity of integrals and suprema. -/
  h_obs_nonneg : ∀ b F, 0 ≤ obsIntegral b F
  h_band_nonneg : ∀ sStar F, 0 ≤ bandIntegral sStar F
  h_sup_nonneg : ∀ b C F, 0 ≤ initSup b C F
  /-- Outward test-function integration: whenever the pointwise outward Laplacian inequality
  holds on `3b/2 < s < s_*` with lower bound `c_α s^{α-2} w(T)`, testing (4.1) against the
  mollified outward test function yields (4.2). -/
  h_outward_test :
    ∀ α sStar ζStar cα : ℝ,
      0 < α → α < 1 / 16 → 0 < sStar → sStar < 1 / 4 → 0 < ζStar → 0 < cα →
      (∀ b s T ζ : ℝ, 0 < b → b < sStar / 4 → 3 * b / 2 < s → s < sStar →
        |T| ≤ 2 → 0 ≤ ζ → ζ ≤ ζStar →
        cα * s ^ (α - 2) * outwardTimeWeight T ≤
          α ^ 2 * s ^ (α - 2) * outwardTimeWeight T
          + (Real.pi ^ 2 / 8) * outwardRadialFactor α b s * (1 - 2 * outwardTimeWeight T)
          - ζ * ((1 + α) * s ^ (α - 2) * outwardTimeWeight T
            + (Real.pi / 2) * (outwardRadialFactor α b s + s ^ (α - 2) * outwardTimeWeight T))) →
      ∃ C_out b₀ : ℝ, 0 < C_out ∧ 0 < b₀ ∧
        ∀ b ζ F, 0 < b → b ≤ b₀ → 0 ≤ ζ → ζ ≤ ζStar → WeakDrift b ζ F →
          b ^ (-2 : ℝ) * obsIntegral b F ≤ C_out * b ^ (-α) * bandIntegral sStar F
  /-- Inward test-function integration: for any band radius `s_* ∈ (0, 1/4)`, whenever the
  pointwise inward Laplacian inequality with `l = 1 + 8α` dominates `ζ((1 + α) t² + 3 l r t)`
  outside `R ≤ C b`, testing (4.1) against `[s^α R^{-l}(t² - m)]_+` yields
  `∫_A F ≤ C_in b^{1 + α - l} sup_{s > b, R ≤ C b} F`. -/
  h_inward_test :
    ∀ α sStar C ζStar cα : ℝ,
      0 < α → α < 1 / 16 → 0 < sStar → sStar < 1 / 4 → 4 < C → 0 < ζStar → 0 < cα →
      (∀ t m r ζ : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ m → m ≤ 1 / 2 → 0 ≤ r → r ≤ 1 →
        0 ≤ ζ → ζ ≤ ζStar →
        cα * (t ^ 2 + r ^ 2) ≤
          inwardLaplacianCoeff α (1 + 8 * α) t m r
          - ζ * inwardDriftBoundCoeff α (1 + 8 * α) t r) →
      (∀ t m r ζ : ℝ, 1 / 2 < t ^ 2 → t ≤ 1 → 1 / 2 < m → m ≤ 1 →
        0 ≤ r → r ≤ (2 : ℝ) ^ (1 / α) * (3 / 2) / C → 0 ≤ ζ → ζ ≤ ζStar →
        cα * (t ^ 2 + r ^ 2) ≤
          inwardLaplacianCoeff α (1 + 8 * α) t m r
          - ζ * inwardDriftBoundCoeff α (1 + 8 * α) t r) →
      ∃ C_in b₀ : ℝ, 0 < C_in ∧ 0 < b₀ ∧
        ∀ b ζ F, 0 < b → b ≤ b₀ → 0 ≤ ζ → ζ ≤ ζStar → WeakDrift b ζ F →
          bandIntegral sStar F ≤ C_in * b ^ (1 + α - (1 + 8 * α)) * initSup b C F

/-- Interface for Sections 2, 5, and 6 (Lemma 6.1 and Theorem 2.1: periodic reverse square
function estimate on a fixed cubic torus at `r = p = 2n/(n-1)`).
Separates arbitrary smooth periodic data `PeriodicData η h` (indexed by cap aperture `η` and
scale `h`) from normalized analytic-chart groups `NormalizedGroup η h` (`∑ ‖g_θ‖₂² = 1`,
compatible with the positive regularizer `h^{50n} C(H r)`; zero data satisfy `smoothWaveLp = 0`
directly by homogeneity without entering the regularizer). Preserves the exact `b²` factor in
Lemma 6.1(c) and supports the explicit dimension-only exponent `2n + 4` in Theorem 2.1 via
`ε = η / (4 * (1 + m_init + m_vec + m_fin))`, `α = ρ = η / 4`. -/
structure PeriodicEnergySystem where
  /-- Spatial dimension `n ≥ 2`. -/
  n : ℕ
  hn : 2 ≤ n
  /-- Underlying drift system for the weak-drift propagation (Lemma 4.1). -/
  drift : AnnulusDriftSystem
  /-- Arbitrary periodic initial data family `(g_θ)` on a fixed cubic torus with cap radii
  `C h^{1/2-η}` at scale `h`. -/
  PeriodicData : ℝ → ℝ → Type
  /-- Normalized single-chart analytic group (`∑ ‖g_θ‖₂² = 1`) at aperture `η` and scale `h`,
  compatible with the positive regularizer `h^{50n} C(H r)`. -/
  NormalizedGroup : ℝ → ℝ → Type
  /-- Periodic `L^p(T^n × [-1, 1])` norm of `∑_θ U(t) g_θ` (smooth phase). -/
  smoothWaveLp : ∀ {η h : ℝ}, PeriodicData η h → ℝ
  /-- Periodic `L^p(T^n)` norm of the input square function `S_g = (∑_θ |g_θ|²)^{1/2}`. -/
  squareFnLp : ∀ {η h : ℝ}, PeriodicData η h → ℝ
  /-- Analytic-chart normalized group wave norm `L^p(T^n × [-1, 1])` and square-function norm. -/
  chartWaveLp : ∀ {η h : ℝ}, ℝ → NormalizedGroup η h → ℝ
  groupSqFnLp : ∀ {η h : ℝ}, NormalizedGroup η h → ℝ
  /-- Coherent, diagonal, and scaled-diagonal energy functions on `{b < s < 3}` for a
  normalized analytic-chart group. -/
  coherentEnergy : ∀ {η h : ℝ}, ℝ → ℝ → NormalizedGroup η h → drift.EnergyFn
  diagonalEnergy : ∀ {η h : ℝ}, ℝ → ℝ → NormalizedGroup η h → drift.EnergyFn
  scaledDiagonalEnergy : ∀ {η h : ℝ}, ℝ → ℝ → ℝ → NormalizedGroup η h → drift.EnergyFn
  /-- Intermediate initial-slice barrier integral `∫ P_*^{d+1} dX` in Section 6 (proof of (6.2)). -/
  initialPStarIntegral : ∀ {η h : ℝ}, ℝ → ℝ → NormalizedGroup η h → ℝ
  /-- Intermediate final observation-band fiber volume factor `h² b^{2d} (h b)^{-d p / 2}`. -/
  finalFiberFactor : ℝ → ℝ → ℝ
  /-- Nonnegativity of norms and intermediate integrals. -/
  h_wave_nonneg : ∀ {η h} (g : PeriodicData η h), 0 ≤ smoothWaveLp g
  h_sq_nonneg : ∀ {η h} (g : PeriodicData η h), 0 ≤ squareFnLp g
  h_chart_nonneg : ∀ {η h} ε (g₀ : NormalizedGroup η h), 0 ≤ chartWaveLp ε g₀
  h_group_sq_nonneg : ∀ {η h} (g₀ : NormalizedGroup η h), 0 ≤ groupSqFnLp g₀
  h_pstar_nonneg : ∀ {η h} ε ρ (g₀ : NormalizedGroup η h), 0 ≤ initialPStarIntegral ε ρ g₀
  /-- Weak-drift satisfaction (4.1) with `ζ ≤ C_ζ h^{ε ρ / 4}` from Chen's balance law
  [Chen, Proposition 2.4], barrier boundary flux bound, and Proposition 3.2(2) (5.2). -/
  h_energies_weak_drift :
    ∀ η ε ρ : ℝ, 0 < η → η < 1 / 8 → 0 < ε → ε < 1 / 4 → 0 < ρ → ρ < 1 / 4 →
      ∃ C_ζ h₀ : ℝ, 0 < C_ζ ∧ 0 < h₀ ∧
        ∀ h (g₀ : NormalizedGroup η h), 0 < h → h ≤ h₀ →
          drift.WeakDrift (h ^ (1 - ε)) (C_ζ * h ^ (ε * ρ / 4))
            (coherentEnergy ε ρ g₀) ∧
          drift.WeakDrift (h ^ (1 - ε)) (C_ζ * h ^ (ε * ρ / 4))
            (diagonalEnergy ε ρ g₀)
  /-- Middle-band packing & monotonicity on `A`: packing bounds the cap count by
  `C_pack h^{-d η}`, so `μ_c ≤ C_pack h^{-d η} μ_d`, and monotonicity of `F` [OAI, Lemma 4.3]
  gives `∫_A F_c ≤ ∫_A F(c μ_d)` with `c = C_pack h^{-d η} ≥ 1`. -/
  h_middle_packing_mono :
    ∀ η ε ρ sStar : ℝ, 0 < η → η < 1 / 8 → 0 < ε → ε < 1 / 4 → 0 < ρ → ρ < 1 / 4 →
      0 < sStar → sStar < 1 / 4 →
      ∃ C_pack h₀ : ℝ, 1 ≤ C_pack ∧ 0 < h₀ ∧
        ∀ h (g₀ : NormalizedGroup η h), 0 < h → h ≤ h₀ →
          drift.bandIntegral sStar (coherentEnergy ε ρ g₀) ≤
            drift.bandIntegral sStar
              (scaledDiagonalEnergy (C_pack * h ^ (-(transverseDim n : ℝ) * η)) ε ρ g₀)
  /-- Energy scaling law `F(c μ) ≤ c^{(n+1)/(n-1)} F(μ)` for `c ≥ 1` on `A` [OAI, Section 4.4,
  Lemma 4.3], tied to our unconditional calculus proof `energy_scaling_from_log_deriv`. -/
  h_energy_scaling_band :
    (∀ (k : ℕ) (F X : ℝ → ℝ) (c : ℝ), 2 ≤ k → 1 ≤ c →
      (∀ t, 1 ≤ t → t ≤ c → 0 < F t) →
      (∀ t, 1 ≤ t → t ≤ c → HasDerivAt F (X t) t) →
      (∀ t, 1 ≤ t → t ≤ c → ((k : ℝ) - 1) / ((k : ℝ) + 1) * (t * X t) ≤ F t) →
      F c ≤ c ^ (((k : ℝ) + 1) / ((k : ℝ) - 1)) * F 1) →
    ∀ {η h : ℝ} (c ε ρ sStar : ℝ) (g₀ : NormalizedGroup η h),
      1 ≤ c → 0 < sStar → sStar < 1 / 4 →
      drift.bandIntegral sStar (scaledDiagonalEnergy c ε ρ g₀) ≤
        c ^ (((n : ℝ) + 1) / ((n : ℝ) - 1)) *
          drift.bandIntegral sStar (diagonalEnergy ε ρ g₀)
  /-- Initial-slice diagonal barrier [OAI, Section 5] bounds `sup_{s > b, R ≤ C b} F_d` by
  `C_bar b² h^{-m_init ε} ∫ P_*^{d+1} dX` (step 1 of Lemma 6.1(b)). -/
  m_init : ℝ
  hm_init : 0 ≤ m_init
  h_initial_pstar_barrier :
    ∀ η ε ρ C : ℝ, 0 < η → η < 1 / 8 → 0 < ε → ε < 1 / 4 → 0 < ρ → ρ < 1 / 4 → 4 < C →
      ∃ C_bar h₀ : ℝ, 0 < C_bar ∧ 0 < h₀ ∧
        ∀ h (g₀ : NormalizedGroup η h), 0 < h → h ≤ h₀ →
          drift.initSup (h ^ (1 - ε)) C (diagonalEnergy ε ρ g₀) ≤
            C_bar * (h ^ (1 - ε)) ^ (2 : ℝ) * h ^ (-m_init * ε) *
              initialPStarIntegral ε ρ g₀
  /-- Vector-valued Khintchine/Minkowski extension of Proposition 3.2(1) and time-multiplier
  kernel bound on `R ≤ C b`: bounds `∫ P_*^{d+1} dX` by `C_vec h^{-m_vec ε - p ρ} ‖S_{g₀}‖_p^p`
  using `p = 2(d + 1)/d` (step 2 of Lemma 6.1(b)). -/
  m_vec : ℝ
  hm_vec : 0 ≤ m_vec
  h_initial_pstar_to_sq :
    ∀ η ε ρ : ℝ, 0 < η → η < 1 / 8 → 0 < ε → ε < 1 / 4 → 0 < ρ → ρ < 1 / 4 →
      ∃ C_vec h₀ : ℝ, 0 < C_vec ∧ 0 < h₀ ∧
        ∀ h (g₀ : NormalizedGroup η h), 0 < h → h ≤ h₀ →
          initialPStarIntegral ε ρ g₀ ≤
            C_vec * h ^ (-m_vec * ε - criticalExp n * ρ) * (groupSqFnLp g₀) ^ (criticalExp n)
  /-- Final observation-band lower bound (6.3) integrated over `{|T| ≤ 1, 2b < s < 3b}` (2D
  annulus area `5 π b²`): inverting the time row at atom `a = 0` and comparing with the
  quadratic barrier gives `b^{-2} ∫ F_c ≥ c_fin b² h^{m_fin ε} * finalFiberFactor h b * ‖G‖_p^p`,
  where `finalFiberFactor h b = (b / h)^{n - 2} ≥ 1` by `final_barrier_exponent_cancel`. -/
  m_fin : ℝ
  hm_fin : 0 ≤ m_fin
  h_final_fiber_eq :
    ∀ h b : ℝ, 0 < h → h ≤ b →
      finalFiberFactor h b =
        h ^ (2 : ℝ) * b ^ (2 * (transverseDim n : ℝ)) *
          (h * b) ^ (-(transverseDim n : ℝ) * criticalExp n / 2)
  h_final_barrier_raw :
    ∀ η ε ρ : ℝ, 0 < η → η < 1 / 8 → 0 < ε → ε < 1 / 4 → 0 < ρ → ρ < 1 / 4 →
      ∃ c_fin h₀ : ℝ, 0 < c_fin ∧ 0 < h₀ ∧
        ∀ h (g₀ : NormalizedGroup η h), 0 < h → h ≤ h₀ →
          c_fin * (h ^ (1 - ε)) ^ (2 : ℝ) * h ^ (m_fin * ε) *
              finalFiberFactor h (h ^ (1 - ε)) * (chartWaveLp ε g₀) ^ (criticalExp n) ≤
            (h ^ (1 - ε)) ^ (-2 : ℝ) *
              drift.obsIntegral (h ^ (1 - ε)) (coherentEnergy ε ρ g₀)
  /-- Section 2 Taylor polynomial replacement (`(m + 1) ε > 5n + 5`), angular grouping into
  `O(h^{-d ε})` slope balls of radius `h^ε`, and homogeneity rescaling to a maximizing
  normalized group `g₀`: for any `g : PeriodicData η h`, either `smoothWaveLp g = 0` (covering
  zero data without entering the positive regularizer), or there exists a normalized group
  `g₀ : NormalizedGroup η h` and scale factor `λ ≥ 0` with `λ * groupSqFnLp g₀ ≤ squareFnLp g`
  such that `smoothWaveLp g ≤ C_grp * (h^{-d ε} * λ * chartWaveLp ε g₀ + squareFnLp g)`. -/
  h_taylor_and_grouping :
    ∀ η ε : ℝ, 0 < η → η < 1 / 8 → 0 < ε → ε < 1 / 32 →
      ∃ C_grp : ℝ, 0 < C_grp ∧
        ∀ h (g : PeriodicData η h), 0 < h → h < 1 →
          smoothWaveLp g = 0 ∨
          ∃ (g₀ : NormalizedGroup η h) (lam : ℝ),
            0 ≤ lam ∧
            lam * groupSqFnLp g₀ ≤ squareFnLp g ∧
            smoothWaveLp g ≤
              C_grp * (h ^ (-(transverseDim n : ℝ) * ε) * (lam * chartWaveLp ε g₀) + squareFnLp g)
  /-- Bounded-scale regime `h₀ ≤ h < 1`: finite frequency lattice and cap count yield a
  constant bound depending only on `η, h₀`. -/
  h_large_h_bound :
    ∀ η h₀ : ℝ, 0 < η → η < 1 / 8 → 0 < h₀ →
      ∃ C_big : ℝ, 0 < C_big ∧
        ∀ h (g : PeriodicData η h), h₀ ≤ h → h < 1 → smoothWaveLp g ≤ C_big * squareFnLp g

/-- Interface for Section 7 (Proposition 7.1, Section 7.1, Corollary 7.2, and Theorem 1.1).
Separates single-chart cone sectors (`SectorData`), arbitrary smooth positively curved
truncated cones (`ConeData`, via finite chart cover in Section 7.1), and compact smooth
positively curved hypersurface patches (`SurfaceData`, via transverse section and 1D
tensoring [Temur, Section 8]). Uses squared Plancherel overlap inputs at `r = 2`. -/
structure ReverseSquareFunctionSystem where
  /-- Underlying periodic torus system (Theorem 2.1). -/
  periodic : PeriodicEnergySystem
  /-- Euclidean free-wave data `(f_θ)`, single-chart cone-sector data `(g_θ)`, general smooth
  positively curved truncated cone data `(c_θ)`, and compact smooth positively curved
  hypersurface-patch data `(u_θ)`. -/
  FreeData : Type
  SectorData : Type
  ConeData : Type
  SurfaceData : Type
  /-- Norms `‖∑ U(t) f_θ‖_{L^r(ℝ^n × [-1, 1])}` and `‖S(f)‖_{L^r(ℝ^n)}`. -/
  freeWaveNorm : ℝ → ℝ → FreeData → ℝ
  freeSqNorm : ℝ → FreeData → ℝ
  /-- Norms `‖∑ g_θ‖_{L^r(ℝ^{n+1})}` and `‖S(g)‖_{L^r(ℝ^{n+1})}` on a single conic chart. -/
  sectorSumNorm : ℝ → ℝ → SectorData → ℝ
  sectorSqNorm : ℝ → SectorData → ℝ
  /-- Norms `‖∑ c_θ‖_{L^r(ℝ^{n+1})}` and `‖S(c)‖_{L^r(ℝ^{n+1})}` on a general truncated smooth
  positively curved cone (Section 7.1). -/
  coneSumNorm : ℝ → ℝ → ConeData → ℝ
  coneSqNorm : ℝ → ConeData → ℝ
  /-- Norms `‖∑ u_θ‖_{L^r(ℝ^n)}` and `‖S(u)‖_{L^r(ℝ^n)}` on a compact smooth positively curved
  hypersurface patch (Section 7.1). -/
  surfaceSumNorm : ℝ → ℝ → SurfaceData → ℝ
  surfaceSqNorm : ℝ → SurfaceData → ℝ
  /-- Nonnegativity of all norms. -/
  h_free_nonneg : ∀ r h f, 0 ≤ freeWaveNorm r h f ∧ 0 ≤ freeSqNorm r f
  h_sector_nonneg : ∀ r h g, 0 ≤ sectorSumNorm r h g ∧ 0 ≤ sectorSqNorm r g
  h_cone_nonneg : ∀ r h c, 0 ≤ coneSumNorm r h c ∧ 0 ≤ coneSqNorm r c
  h_surface_nonneg : ∀ r h u, 0 ≤ surfaceSumNorm r h u ∧ 0 ≤ surfaceSqNorm r u
  /-- Section 7 (Removing the spatial period): unit-cube tiling, band-limited spatial cutoff
  `χ_h`, and kernel decay (7.3) transfer any periodic `L^p` bound (at any fixed aperture `η`)
  with loss `h^{-γ}` directly to the Euclidean free-wave `L^p` bound (7.1). -/
  h_period_removal :
    ∀ η γ C_per : ℝ, 0 < η → η < 1 / 8 → 0 < γ → 0 < C_per →
      (∀ h (g : periodic.PeriodicData η h), 0 < h → h < 1 →
        periodic.smoothWaveLp g ≤ C_per * h ^ (-γ) * periodic.squareFnLp g) →
      ∃ C_euc : ℝ, 0 < C_euc ∧
        ∀ h f, 0 < h → h < 1 →
          freeWaveNorm (criticalExp periodic.n) h f ≤
            C_euc * h ^ (-γ) * freeSqNorm (criticalExp periodic.n) f
  /-- Section 7 (Reproduction from `[-1, 1]`): given the free-wave bound at exponent `r ∈ [2, p]`
  with loss `h^{-γ/2}` and super-polynomial decay of the Legendre reproducing-kernel remainder
  (proved in `Proofs/Section7Transfer.lean`), unit-slab Minkowski/Hölder summation yields the
  single-chart space-time sector bound at `r` with loss `h^{-γ}`. -/
  h_temporal_reproduction :
    (∀ (C₀ : ℝ) (J : ℕ) (A : ℝ), 0 ≤ C₀ →
      ∃ C_A h₀ : ℝ, 0 < C_A ∧ 0 < h₀ ∧ h₀ < 1 / 2 ∧
        ∀ (h : ℝ) (j : ℕ), 0 < h → h ≤ h₀ → j ≤ J →
          legendreRemainderBound C₀ (Nat.ceil (Real.log (1 / h))) j ≤ C_A * h ^ A) →
    ∀ r γ C_free : ℝ, 2 ≤ r → r ≤ criticalExp periodic.n → 0 < γ → 0 < C_free →
      (∀ h f, 0 < h → h < 1 →
        freeWaveNorm r h f ≤ C_free * h ^ (-(γ / 2)) * freeSqNorm r f) →
      ∃ C_sec : ℝ, 0 < C_sec ∧
        ∀ h g, 0 < h → h < 1 →
          sectorSumNorm r h g ≤ C_sec * h ^ (-γ) * sectorSqNorm r g
  /-- Section 7.1 (General truncated cones): finite conic graph-chart cover, isotropic
  frequency dilation by `h`, and affine invariance transfer any single-chart sector `L^r` bound
  to an arbitrary compact truncated smooth positively curved cone (preserving lossless `r = 2`). -/
  h_cone_chart_cover :
    ∀ r γ C_sec : ℝ, 2 ≤ r → r ≤ criticalExp periodic.n → 0 ≤ γ → 0 < C_sec →
      (∀ h g, 0 < h → h < 1 →
        sectorSumNorm r h g ≤ C_sec * h ^ (-γ) * sectorSqNorm r g) →
      ∃ C_cone : ℝ, 0 < C_cone ∧
        ∀ h c, 0 < h → h < 1 →
          coneSumNorm r h c ≤ C_cone * h ^ (-γ) * coneSqNorm r c
  /-- Section 7.1 (Affine hypersurface sections): parametrizing a compact smooth positively
  curved hypersurface patch `Σ ⊂ ℝ^n` as a transverse section of the cone `(r ω, r)` and
  tensoring with a 1D Schwartz bump supported in `[-h, h]` [Temur, Section 8] transfers any
  general truncated cone `L^r` bound to the hypersurface patch (preserving lossless `r = 2`). -/
  h_section_reduction :
    ∀ r γ C_cone : ℝ, 2 ≤ r → r ≤ criticalExp periodic.n → 0 ≤ γ → 0 < C_cone →
      (∀ h c, 0 < h → h < 1 →
        coneSumNorm r h c ≤ C_cone * h ^ (-γ) * coneSqNorm r c) →
      ∃ C_surf : ℝ, 0 < C_surf ∧
        ∀ h u, 0 < h → h < 1 →
          surfaceSumNorm r h u ≤ C_surf * h ^ (-γ) * surfaceSqNorm r u
  /-- Squared Plancherel + bounded cap-overlap multiplicity `M_ov` at `r = 2` for free waves
  and single-chart space-time sectors (from which the `L^2` bounds with constant `√M_ov` are
  deduced). -/
  h_plancherel_overlap_sq :
    ∃ M_ov : ℝ, 0 < M_ov ∧
      (∀ h f, 0 < h → h < 1 → (freeWaveNorm 2 h f) ^ 2 ≤ M_ov * (freeSqNorm 2 f) ^ 2) ∧
      (∀ h g, 0 < h → h < 1 → (sectorSumNorm 2 h g) ^ 2 ≤ M_ov * (sectorSqNorm 2 g) ^ 2)
  /-- Section 7.2 (Corollary 7.2 spatial projection interpolation): given the `L^p` free-wave
  bound with loss `h^{-γ/2}`, the lossless `L^2` bound, the plate maximal bootstrap
  `B² ≤ C log(2/δ) B → B ≤ C log(2/δ)`, and duality `(p/2)' = n`, complex interpolation on
  `L^r(ℓ^2)` yields the free-wave `L^r` bound for every `2 ≤ r ≤ p` with loss `h^{-γ}`. -/
  h_spatial_interpolation :
    (∀ (B C δ : ℝ), 0 ≤ B → 0 ≤ C → 0 < δ → δ ≤ 1 →
      B ^ 2 ≤ C * Real.log (2 / δ) * B → B ≤ C * Real.log (2 / δ)) →
    (holderConj (criticalExp periodic.n / 2) = (periodic.n : ℝ)) →
    ∀ r γ C_p C_2 : ℝ, 2 ≤ r → r ≤ criticalExp periodic.n → 0 < γ → 0 < C_p → 0 < C_2 →
      (∀ h f, 0 < h → h < 1 →
        freeWaveNorm (criticalExp periodic.n) h f ≤
          C_p * h ^ (-(γ / 2)) * freeSqNorm (criticalExp periodic.n) f) →
      (∀ h f, 0 < h → h < 1 → freeWaveNorm 2 h f ≤ C_2 * freeSqNorm 2 f) →
      ∃ C_r : ℝ, 0 < C_r ∧
        ∀ h f, 0 < h → h < 1 → freeWaveNorm r h f ≤ C_r * h ^ (-γ) * freeSqNorm r f

/-- Interface for Section 8 (Lemma 8.2 and Theorem 8.1: finite Knapp scaling boundary for
positively curved hypersurfaces and their entire homogeneous cones, including both directions
of the sharp Lorentz index range `1 ≤ u ≤ w ≤ ∞`).
Separates the outside inputs of Chen [Chen, Theorem 1.8, Lemma 7.5], Chung [Chung, Sections
3.2–3.3], Tao–Vargas–Vega [TVV, Theorem 2.3, Section 2.5], and Nicola [Nicola, Section 2,
(2.2), Lemma 2.1] plus unformalized analytic reductions of this paper (rescaling uniformity,
cap-mass-uniform dyadic summation, compatible weak-input extension, and disjoint-cap test
construction) from the deduced theorems and lemmas. -/
structure KnappBoundarySystem where
  /-- Ambient hypersurface dimension `n ≥ 2` (`d = n - 1`, `p_c = 2n / (n - 1)`). -/
  n : ℕ
  hn : 2 ≤ n
  /-- Whether the compact smooth positively curved patch `Σ` has nonempty relative interior. -/
  hasNonemptyInterior : Prop
  /-- Uniform boundedness of rescaled graph extensions `E_{z,r} : L^s(D) → L^s(ℝ^n)` over
  centers `z` in the unit cube and `0 < r ≤ 1` (target of Lemma 8.2). -/
  UniformRescaledDiag : ℝ → Prop
  /-- Uniform local `L^{p_c}` bound `C_η R^η` on balls of radius `R ≥ 2` for `E_{z,r}`. -/
  UniformLocalPc : Prop
  /-- Uniform bilinear bound `‖E_{z,r} g · E_{z,r} h‖_{q/2} ≲ ‖g‖_{1/x} ‖h‖_{1/x}` for
  separated subcubes of fixed size and separation. -/
  UniformBilinear : ℝ → ℝ → Prop
  /-- Restricted strong-type bound `‖E_Σ g‖_q ≤ C |A|^{1/a}` for `|g| ≤ 1_A` on the patch. -/
  RestrictedPatchBound : ℝ → ℝ → Prop
  /-- Boundedness of patch extension `E_Σ : L^{a,u}(Σ, dσ) → L^{q,w}(ℝ^n)` with constant `M`. -/
  PatchLorentzBounded : ℝ → ENNReal → ℝ → ENNReal → ℝ → Prop
  /-- Boundedness of entire-cone extension `E_{Γ_Σ} : L^{a,u}(r^{n-2} dr dσ) → L^{q,w}(ℝ^{n+1})`
  (defined by compatible density extension on strong spaces and real interpolation on their sum). -/
  ConeLorentzBounded : ℝ → ENNReal → ℝ → ENNReal → ℝ → Prop
  /-- Local `L^{p_c}` estimate on the fixed unscaled graph and fixed compact paraboloid from
  Chen [Chen, Theorem 1.8 and Lemma 7.5], together with this paper's rescaling dichotomy
  (`r ≥ R^{-K}` using `r^{-d + (d+2)/p_c + d/p_c} = 1` vs `r < R^{-K}` Taylor replacement):
  gives `UniformLocalPc`. -/
  h_chen_local_dichotomy :
    (-(transverseDim n : ℝ) + ((transverseDim n : ℝ) + 2) / criticalExp n
      + (transverseDim n : ℝ) / criticalExp n = 0) →
    UniformLocalPc
  /-- Local-to-global passage following Chung [Chung, Sections 3.2–3.3] + this paper's uniform
  multi-scale ball coloring and dyadic lattice summation: given `UniformLocalPc` and
  convergence of the dyadic exponent series `∑_{j ≥ 0} 2^{-j + j s' (1/t + γ)} < ∞` for
  `s' < t = p_c'`, duality yields `UniformRescaledDiag s` for every `s > p_c`. -/
  h_chung_local_to_global :
    UniformLocalPc →
    ∀ s : ℝ, criticalExp n < s →
      (∃ γ : ℝ, 0 < γ ∧ -1 + holderConj s * (1 / holderConj (criticalExp n) + γ) < 0) →
      UniformRescaledDiag s
  /-- Tao–Vargas–Vega bilinear gain [TVV, Theorem 2.3] at `((3n - 2)/(4n), 1/2)`. -/
  h_tvv_bilinear : UniformBilinear (tvvPoint n).1 (tvvPoint n).2
  /-- Trivial `(L^1 × L^1 → L^∞)` bilinear endpoint `(1, 0)`. -/
  h_trivial_bilinear : UniformBilinear 1 0
  /-- Diagonal `L^s` bound implies bilinear `(1 / s, 2 / s)` by Hölder. -/
  h_diag_to_bilinear :
    ∀ s : ℝ, criticalExp n < s → UniformRescaledDiag s →
      UniformBilinear (1 / s) (2 / s)
  /-- Bilinear interpolation between two valid `(x, y)` pairs. -/
  h_bilinear_interp :
    ∀ x₁ y₁ x₂ y₂ θ : ℝ,
      UniformBilinear x₁ y₁ → UniformBilinear x₂ y₂ →
      0 ≤ θ → θ ≤ 1 →
      UniformBilinear ((1 - θ) * x₁ + θ * x₂) ((1 - θ) * y₁ + θ * y₂)
  /-- Dyadic cube-pair decomposition and horizontal Plancherel/`ℓ^θ` summation [TVV, Section 2.5]
  (including the cap-mass-uniform scale shift): given `UniformBilinear x (2/q)` with
  `x > x_K(2/q)` and the proved summability of BOTH dyadic geometric series (`r^d ≥ m` and
  `r^d < m`), we obtain `RestrictedPatchBound (knappInputExp n q) q`. -/
  h_dyadic_summation :
    ∀ q x : ℝ, criticalExp n < q →
      knappLineX n (2 / q) < x →
      UniformBilinear x (2 / q) →
      Summable (fun k : ℕ =>
        ((2 : ℝ) ^ (-(transverseDim n : ℝ) * (k : ℝ))) ^ (2 * (x - knappLineX n (2 / q)))) →
      Summable (fun k : ℕ =>
        ((2 : ℝ) ^ (-(transverseDim n : ℝ) * (k : ℝ))) ^
          (2 * knappLineX n (2 / q) - 1 / dyadicTheta q)) →
      RestrictedPatchBound (knappInputExp n q) q
  /-- Real interpolation along the Knapp line (8.1): given restricted strong-type bounds at two
  neighboring exponents `q₁ < q < q₂` above `p_c`, real interpolation yields the Lorentz bound
  `L^{a, u} → L^{q, u}` for every `1 ≤ u ≤ ∞`. -/
  h_real_interp_patch :
    ∀ q q₁ q₂ : ℝ, criticalExp n < q₁ → q₁ < q → q < q₂ →
      RestrictedPatchBound (knappInputExp n q₁) q₁ →
      RestrictedPatchBound (knappInputExp n q₂) q₂ →
      ∀ u : ENNReal, 1 ≤ u →
        ∃ M : ℝ, 0 ≤ M ∧ PatchLorentzBounded (knappInputExp n q) u q u M
  /-- Lorentz secondary-index monotonicity (`L^{q, u} ↪ L^{q, w}` for `u ≤ w`) for both
  the patch and the entire cone. -/
  h_lorentz_mono_patch :
    ∀ a q M : ℝ, ∀ u w : ENNReal, 1 ≤ u → u ≤ w →
      PatchLorentzBounded a u q u M →
      ∃ M' : ℝ, 0 ≤ M' ∧ PatchLorentzBounded a u q w M'
  h_lorentz_mono_cone :
    ∀ a q M : ℝ, ∀ u w : ENNReal, 1 ≤ u → u ≤ w →
      ConeLorentzBounded a u q u M →
      ∃ M' : ℝ, 0 ≤ M' ∧ ConeLorentzBounded a u q w M'
  /-- Nicola's slicing method [Nicola, Section 2, (2.2), Lemma 2.1] + this paper's compatible
  density extension and real interpolation along the Knapp line: given strong patch bounds
  `L^a → L^q` at `q` (with `a < q` and the exact slicing exponent identities), we obtain the
  strong cone bound `L^a → L^q`, and interpolating two neighboring strong cone bounds gives
  `L^{a, u} → L^{q, u}` for all `1 ≤ u ≤ ∞`. -/
  h_nicola_slicing :
    ∀ q M : ℝ, criticalExp n < q →
      knappInputExp n q < q →
      0 < 1 / holderConj q - 1 / knappInputExp n q →
      ((n : ℝ) - 2 - (n : ℝ) / q =
        ((n : ℝ) - 2) / knappInputExp n q - (1 / holderConj q - 1 / knappInputExp n q)) →
      PatchLorentzBounded (knappInputExp n q) (ENNReal.ofReal (knappInputExp n q))
        q (ENNReal.ofReal q) M →
      ∃ M_c : ℝ, 0 ≤ M_c ∧
        ConeLorentzBounded (knappInputExp n q) (ENNReal.ofReal (knappInputExp n q))
          q (ENNReal.ofReal q) M_c
  h_real_interp_cone :
    ∀ q q₁ q₂ M₁ M₂ : ℝ, criticalExp n < q₁ → q₁ < q → q < q₂ →
      ConeLorentzBounded (knappInputExp n q₁) (ENNReal.ofReal (knappInputExp n q₁))
        q₁ (ENNReal.ofReal q₁) M₁ →
      ConeLorentzBounded (knappInputExp n q₂) (ENNReal.ofReal (knappInputExp n q₂))
        q₂ (ENNReal.ofReal q₂) M₂ →
      ∀ u : ENNReal, 1 ≤ u →
        ∃ M : ℝ, 0 ≤ M ∧ ConeLorentzBounded (knappInputExp n q) u q u M
  /-- Disjoint-cap Knapp test family on a patch with nonempty relative interior (Section 8.3):
  using `d / a' = (d + 2) / q` and stationary phase / radial integration by parts to separate
  the `J` physical boxes, any boundedness constant `M` for `L^{a, u} → L^{q, w}` (independently
  for either the patch or the cone) forces `c₂ J^{1/w} ≤ M c₁ J^{1/u}` with constants `c₁, c₂`
  preceding `J` for all `J ≥ 1`. -/
  h_knapp_test_family_patch :
    hasNonemptyInterior →
    ∀ q M : ℝ, ∀ u w : ENNReal,
      criticalExp n < q → 1 ≤ u → 1 ≤ w →
      ((transverseDim n : ℝ) / holderConj (knappInputExp n q) =
        ((transverseDim n : ℝ) + 2) / q) →
      PatchLorentzBounded (knappInputExp n q) u q w M →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ J : ℕ, 1 ≤ J →
          c₂ * (J : ℝ) ^ (lorentzInvExp w) ≤ M * c₁ * (J : ℝ) ^ (lorentzInvExp u)
  h_knapp_test_family_cone :
    hasNonemptyInterior →
    ∀ q M : ℝ, ∀ u w : ENNReal,
      criticalExp n < q → 1 ≤ u → 1 ≤ w →
      ((transverseDim n : ℝ) / holderConj (knappInputExp n q) =
        ((transverseDim n : ℝ) + 2) / q) →
      ConeLorentzBounded (knappInputExp n q) u q w M →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ J : ℕ, 1 ≤ J →
          c₂ * (J : ℝ) ^ (lorentzInvExp w) ≤ M * c₁ * (J : ℝ) ^ (lorentzInvExp u)

end ReverseSquareKnapp
