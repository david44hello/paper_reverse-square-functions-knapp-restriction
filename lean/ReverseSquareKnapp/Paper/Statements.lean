-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Defs.Dirichlet
public import ReverseSquareKnapp.Defs.SquareFunction
import ReverseSquareKnapp.Proofs.Main

/-!
# The statements of the paper

Theorems 1.1, 1.2, 2.1 and 3.1 and Lemma 2.2. All objects are the concrete ones, defined in `Defs/All.lean`.
Three results of other authors enter as hypotheses: `PeriodicDirichlet` in Theorems 1.2 and 3.1 (not
at `r = 2`), `ChenOpenRange` in Lemma 2.2 for `d ≥ 2`, and `ChenOpenRange` and
`TaoVargasVegaBilinear` in the bounds of Theorems 1.1 and 2.1 for `n ≥ 3`. The necessity statements use none
of them.
-/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap MeasureTheory

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1, the bounds.** Let `S` be a compact patch of a smooth hypersurface in `ℝⁿ`, `n ≥ 2`, with
definite second fundamental form, and let `1 ≤ a ≤ ∞`. If `q > 2n/(n-1)` and `q ≥ (n+1)/(n-1) a'`, with
`q = ∞` allowed, then the extension operator is bounded from `L^a(S)` to `L^q(ℝⁿ)`. For `n ≥ 3` it assumes
`ChenOpenRange n` and `TaoVargasVegaBilinear (n - 1)`, for `n = 2` nothing. -/
theorem thm_full_range_bounded {n : ℕ} (hn : 2 ≤ n)
    (hChen : 3 ≤ n → ChenOpenRange n) (hTVV : 3 ≤ n → TaoVargasVegaBilinear (n - 1))
    {M S : Set (Space n)} (hS : IsEllipticPatch M S) {a q : ℝ≥0∞} (ha : 1 ≤ a)
    (haq : IsRestrictionPair n a q) :
    ∃ C : ℝ≥0, ∀ g : Space n → ℂ, MemLp g a (areaMeasure S) →
      eLpNorm (extension S g) q volume ≤ C * eLpNorm g a (areaMeasure S) := by
  exact extension_bounded_of_pair hn hChen hTVV hS ha haq

/-- **Theorem 1.1, no other pair.** Let `S` be a compact elliptic patch with nonempty relative interior, and
let `1 ≤ a, q ≤ ∞`. If the extension operator is bounded from `L^a` to `L^q(ℝⁿ)`, even if only on bounded
measurable functions, then `q > 2n/(n-1)` and `q ≥ (n+1)/(n-1) a'`. It assumes no outside result. -/
theorem thm_full_range_necessary {n : ℕ} (hn : 2 ≤ n) {M S : Set (Space n)}
    (hS : IsEllipticPatch M S) (hint : HasRelativeInterior M S) {a q : ℝ≥0∞} (ha : 1 ≤ a)
    (hq : 1 ≤ q) (C : ℝ≥0)
    (hbound : ∀ g : Space n → ℂ, Measurable g → (∃ B : ℝ, ∀ ξ, ‖g ξ‖ ≤ B) →
      eLpNorm (extension S g) q volume ≤ C * eLpNorm g a (areaMeasure S)) :
    IsRestrictionPair n a q := by
  exact pair_of_extension_bounded hn hS hint ha hq C hbound

/-! ### Theorems 1.2 and 3.1 -/

/-- **Theorem 3.1.** It assumes `PeriodicDirichlet`. The periodic estimate at `p = 2n/(n-1)` on a cubic
torus of side `L` in any orientation, for caps of radius `C₀ h^{1/2-η}` with `c√h`-separated centers and
`0 < η < 1/8`, with loss `h^{-Cₙ η}` where `Cₙ` depends only on `n`. The prefactor does not depend on
`0 < h < 1`, on the orientation or on the family. The directions lie in one compact patch `K`. The prefactor
may depend on all other data, also on `K` and on `L`. -/
theorem thm_periodic_estimate {n : ℕ} (hn : 2 ≤ n) (hA1 : PeriodicDirichlet) :
    ∃ Cn : ℝ, ∀ (φ : Space n → ℝ) (Ω K : Set (Space n)), IsHomogeneousPhase φ Ω →
      IsAngularPatch K Ω → ∀ c c₁ C₁ C₀ η L : ℝ, 0 < c → 0 < c₁ → 0 < η → η < 1 / 8 → 0 < L →
      ∃ A : ℝ≥0, ∀ h : ℝ, 0 < h → h < 1 → ∀ (O : Space n ≃ₗᵢ[ℝ] Space n) (m : ℕ)
        (θ : Fin m → Space n) (Λ : Fin m → Finset (Space n)) (a : Fin m → Space n → ℂ),
        IsSeparatedFamily K (c * √h) θ →
        (∀ j, ∀ ξ ∈ Λ j, ξ ∈ spatialCap K h c₁ C₁ (C₀ * h ^ (1 / 2 - η)) (θ j) ∧
          ξ ∈ torusFrequencies O L) →
        eLpNorm (fun z : Space n × ℝ => ∑ j, periodicWave φ (Λ j) (a j) z.2 z.1)
            (ENNReal.ofReal (2 * n / (n - 1)))
            ((volume.restrict (torusCell O L)).prod (volume.restrict (Icc (-1) 1)))
          ≤ A * ENNReal.ofReal (h ^ (-(Cn * η))) *
            eLpNorm (squareFunction fun j => periodicWave φ (Λ j) (a j) 0)
              (ENNReal.ofReal (2 * n / (n - 1))) (volume.restrict (torusCell O L)) := by
  exact periodicEstimate hn hA1

/-- **Theorem 1.2, free waves**, for `2 ≤ r ≤ 2n/(n-1)` and every loss exponent `γ > 0`. It assumes
`PeriodicDirichlet`. The initial data are Schwartz functions with frequencies in caps of angular size
`C₀√h` with `c√h`-separated centers. The norm on the right is the one of the square function of the
initial data. The directions lie in one compact patch `K`, and the constant depends on `K`. -/
theorem thm_main_free {n : ℕ} (hn : 2 ≤ n) (hA1 : PeriodicDirichlet) {φ : Space n → ℝ}
    {Ω K : Set (Space n)}
    (hφ : IsHomogeneousPhase φ Ω) (hK : IsAngularPatch K Ω) {c c₁ : ℝ} (C₁ C₀ : ℝ) (hc : 0 < c)
    (hc₁ : 0 < c₁) {r γ : ℝ} (hr : 2 ≤ r) (hrp : r ≤ 2 * n / (n - 1)) (hγ : 0 < γ) :
    ∃ A : ℝ≥0, ∀ h : ℝ, 0 < h → h < 1 → ∀ (m : ℕ) (θ : Fin m → Space n)
      (f : Fin m → 𝓢(Space n, ℂ)), IsSeparatedFamily K (c * √h) θ →
      (∀ j, FourierSupportedIn (f j) (spatialCap K h c₁ C₁ (C₀ * √h) (θ j))) →
      eLpNorm (fun z : Space n × ℝ => ∑ j, freeWave φ z.2 (f j) z.1) (ENNReal.ofReal r)
          (volume.prod (volume.restrict (Icc (-1) 1)))
        ≤ A * ENNReal.ofReal (h ^ (-γ)) *
          eLpNorm (squareFunction fun j => ⇑(f j)) (ENNReal.ofReal r) volume := by
  obtain ⟨Cn, hper⟩ := periodicEstimate hn hA1
  exact freeEstimate_all hn hper hφ hK hr hrp hγ c c₁ C₁ C₀ hc hc₁

/-- **Theorem 1.2, space-time sectors**, for `2 ≤ r ≤ 2n/(n-1)` and every loss exponent `γ > 0`. It
assumes `PeriodicDirichlet`. The Schwartz functions on `ℝⁿ⁺¹` have frequencies in the sectors
`|λ + φ(ξ)| ≤ C₀` over the same caps with `c√h`-separated centers.
The directions lie in one compact patch `K`, and the constant depends on `K`. -/
theorem thm_main_sector {n : ℕ} (hn : 2 ≤ n) (hA1 : PeriodicDirichlet) {φ : Space n → ℝ}
    {Ω K : Set (Space n)}
    (hφ : IsHomogeneousPhase φ Ω) (hK : IsAngularPatch K Ω) {c c₁ : ℝ} (C₁ C₀ : ℝ) (hc : 0 < c)
    (hc₁ : 0 < c₁) {r γ : ℝ} (hr : 2 ≤ r) (hrp : r ≤ 2 * n / (n - 1)) (hγ : 0 < γ) :
    ∃ A : ℝ≥0, ∀ h : ℝ, 0 < h → h < 1 → ∀ (m : ℕ) (θ : Fin m → Space n)
      (g : Fin m → 𝓢(WithLp 2 (Space n × ℝ), ℂ)), IsSeparatedFamily K (c * √h) θ →
      (∀ j, FourierSupportedIn (g j) (sector φ (spatialCap K h c₁ C₁ (C₀ * √h) (θ j)) C₀)) →
      eLpNorm (fun z => ∑ j, g j z) (ENNReal.ofReal r) volume
        ≤ A * ENNReal.ofReal (h ^ (-γ)) *
          eLpNorm (squareFunction fun j => ⇑(g j)) (ENNReal.ofReal r) volume := by
  obtain ⟨Cn, hper⟩ := periodicEstimate hn hA1
  exact sectorEstimate_all hn hper hφ hK hr hrp hγ c c₁ C₁ C₀ hc hc₁

/-- **Theorem 1.2 for general truncated cones** in `ℝⁿ⁺¹` with definite transverse curvature, as in the
abstract and Section 8.1, for `2 ≤ r ≤ 2n/(n-1)` and every loss exponent `γ > 0`. It assumes
`PeriodicDirichlet`. The Schwartz functions have frequencies in sectors with `c√h`-separated directions
in a compact set `K` of unit vectors of the cone. The constant depends on `K`. -/
theorem thm_main_cone {n : ℕ} (hn : 2 ≤ n) (hA1 : PeriodicDirichlet) {Γ K : Set (Space (n + 1))}
    (hΓ : IsEllipticCone Γ) (hK : IsAngularPatch K Γ) {c c₁ : ℝ} (C₁ C₀ : ℝ) (hc : 0 < c)
    (hc₁ : 0 < c₁) {r γ : ℝ} (hr : 2 ≤ r) (hrp : r ≤ 2 * n / (n - 1)) (hγ : 0 < γ) :
    ∃ A : ℝ≥0, ∀ h : ℝ, 0 < h → h < 1 → ∀ (m : ℕ) (θ ν : Fin m → Space (n + 1))
      (g : Fin m → 𝓢(Space (n + 1), ℂ)), IsSeparatedFamily K (c * √h) θ →
      (∀ j, IsUnitNormal Γ (θ j) (ν j)) →
      (∀ j, FourierSupportedIn (g j) (coneSector (θ j) (ν j) h c₁ C₁ C₀)) →
      eLpNorm (fun z => ∑ j, g j z) (ENNReal.ofReal r) volume
        ≤ A * ENNReal.ofReal (h ^ (-γ)) *
          eLpNorm (squareFunction fun j => ⇑(g j)) (ENNReal.ofReal r) volume := by
  obtain ⟨Cn, hper⟩ := periodicEstimate hn hA1
  exact coneEstimate_all hn hper hΓ hK hr hrp hγ c c₁ C₁ C₀ hc hc₁

/-- **Theorem 1.2, hypersurfaces**, for `2 ≤ r ≤ 2n/(n-1)` and every loss exponent `γ > 0`. It assumes
`PeriodicDirichlet`. The Schwartz functions have frequencies in caps of radius `C₀√h` and normal
thickness `C₀ h` with `c√h`-separated centers on a compact elliptic patch. -/
theorem thm_main_surface {n : ℕ} (hn : 2 ≤ n) (hA1 : PeriodicDirichlet) {M S : Set (Space n)}
    (hS : IsEllipticPatch M S) {c : ℝ} (C₀ : ℝ) (hc : 0 < c) {r γ : ℝ} (hr : 2 ≤ r) (hrp : r ≤ 2 * n / (n - 1))
    (hγ : 0 < γ) :
    ∃ A : ℝ≥0, ∀ h : ℝ, 0 < h → h < 1 → ∀ (m : ℕ) (θ ν : Fin m → Space n)
      (f : Fin m → 𝓢(Space n, ℂ)), IsSeparatedFamily S (c * √h) θ →
      (∀ j, IsUnitNormal M (θ j) (ν j)) →
      (∀ j, FourierSupportedIn (f j) (surfaceCap (θ j) (ν j) (C₀ * √h) (C₀ * h))) →
      eLpNorm (fun x => ∑ j, f j x) (ENNReal.ofReal r) volume
        ≤ A * ENNReal.ofReal (h ^ (-γ)) *
          eLpNorm (squareFunction fun j => ⇑(f j)) (ENNReal.ofReal r) volume := by
  obtain ⟨Cn, hper⟩ := periodicEstimate hn hA1
  exact surfaceEstimate_all hn hper hS hr hrp hγ c C₀ hc

/-- **Theorem 1.2 at the endpoint `r = 2`, free waves**: the bound of `thm_main_free` for the same data,
without loss. No result from the literature is assumed. -/
theorem thm_main_free_two {n : ℕ} (hn : 2 ≤ n) {φ : Space n → ℝ} {Ω K : Set (Space n)}
    (hφ : IsHomogeneousPhase φ Ω) (hK : IsAngularPatch K Ω) {c c₁ : ℝ} (C₁ C₀ : ℝ) (hc : 0 < c)
    (hc₁ : 0 < c₁) :
    ∃ A : ℝ≥0, ∀ h : ℝ, 0 < h → h < 1 → ∀ (m : ℕ) (θ : Fin m → Space n)
      (f : Fin m → 𝓢(Space n, ℂ)), IsSeparatedFamily K (c * √h) θ →
      (∀ j, FourierSupportedIn (f j) (spatialCap K h c₁ C₁ (C₀ * √h) (θ j))) →
      eLpNorm (fun z : Space n × ℝ => ∑ j, freeWave φ z.2 (f j) z.1) 2
          (volume.prod (volume.restrict (Icc (-1) 1)))
        ≤ A * eLpNorm (squareFunction fun j => ⇑(f j)) 2 volume := by
  obtain ⟨A, hA⟩ := freeEstimate_two hn hφ hK c c₁ C₁ C₀ hc hc₁
  exact ⟨A, fun h h0 h1 m θ g hθ hg => lossless_two (hA h h0 h1 m θ g hθ hg)⟩

/-- **Theorem 1.2 at the endpoint `r = 2`, space-time sectors**: the bound of `thm_main_sector` for the
same data, without loss. No result from the literature is assumed. -/
theorem thm_main_sector_two {n : ℕ} (hn : 2 ≤ n) {φ : Space n → ℝ} {Ω K : Set (Space n)}
    (hφ : IsHomogeneousPhase φ Ω) (hK : IsAngularPatch K Ω) {c c₁ : ℝ} (C₁ C₀ : ℝ) (hc : 0 < c)
    (hc₁ : 0 < c₁) :
    ∃ A : ℝ≥0, ∀ h : ℝ, 0 < h → h < 1 → ∀ (m : ℕ) (θ : Fin m → Space n)
      (g : Fin m → 𝓢(WithLp 2 (Space n × ℝ), ℂ)), IsSeparatedFamily K (c * √h) θ →
      (∀ j, FourierSupportedIn (g j) (sector φ (spatialCap K h c₁ C₁ (C₀ * √h) (θ j)) C₀)) →
      eLpNorm (fun z => ∑ j, g j z) 2 volume
        ≤ A * eLpNorm (squareFunction fun j => ⇑(g j)) 2 volume := by
  obtain ⟨A, hA⟩ := sectorEstimate_two hn hφ hK c c₁ C₁ C₀ hc hc₁
  exact ⟨A, fun h h0 h1 m θ g hθ hg => lossless_two (hA h h0 h1 m θ g hθ hg)⟩

/-- **Theorem 1.2 at the endpoint `r = 2`, general truncated cones**: the bound of `thm_main_cone` for the
same data, without loss. No result from the literature is assumed. -/
theorem thm_main_cone_two {n : ℕ} (hn : 2 ≤ n) {Γ K : Set (Space (n + 1))}
    (hΓ : IsEllipticCone Γ) (hK : IsAngularPatch K Γ) {c c₁ : ℝ} (C₁ C₀ : ℝ) (hc : 0 < c)
    (hc₁ : 0 < c₁) :
    ∃ A : ℝ≥0, ∀ h : ℝ, 0 < h → h < 1 → ∀ (m : ℕ) (θ ν : Fin m → Space (n + 1))
      (g : Fin m → 𝓢(Space (n + 1), ℂ)), IsSeparatedFamily K (c * √h) θ →
      (∀ j, IsUnitNormal Γ (θ j) (ν j)) →
      (∀ j, FourierSupportedIn (g j) (coneSector (θ j) (ν j) h c₁ C₁ C₀)) →
      eLpNorm (fun z => ∑ j, g j z) 2 volume
        ≤ A * eLpNorm (squareFunction fun j => ⇑(g j)) 2 volume := by
  obtain ⟨A, hA⟩ := coneEstimate_two hn hΓ hK c c₁ C₁ C₀ hc hc₁
  exact ⟨A, fun h h0 h1 m θ ν g hθ hν hg => lossless_two (hA h h0 h1 m θ ν g hθ hν hg)⟩

/-- **Theorem 1.2 at the endpoint `r = 2`, hypersurfaces**: the bound of `thm_main_surface` for the same
data, without loss. No result from the literature is assumed. -/
theorem thm_main_surface_two {n : ℕ} (hn : 2 ≤ n) {M S : Set (Space n)} (hS : IsEllipticPatch M S)
    {c : ℝ} (C₀ : ℝ) (hc : 0 < c) :
    ∃ A : ℝ≥0, ∀ h : ℝ, 0 < h → h < 1 → ∀ (m : ℕ) (θ ν : Fin m → Space n)
      (f : Fin m → 𝓢(Space n, ℂ)), IsSeparatedFamily S (c * √h) θ →
      (∀ j, IsUnitNormal M (θ j) (ν j)) →
      (∀ j, FourierSupportedIn (f j) (surfaceCap (θ j) (ν j) (C₀ * √h) (C₀ * h))) →
      eLpNorm (fun x => ∑ j, f j x) 2 volume
        ≤ A * eLpNorm (squareFunction fun j => ⇑(f j)) 2 volume := by
  obtain ⟨A, hA⟩ := surfaceEstimate_two hn hS c C₀ hc
  exact ⟨A, fun h h0 h1 m θ ν g hθ hν hg => lossless_two (hA h h0 h1 m θ ν g hθ hν hg)⟩

/-! ### Theorem 2.1 -/

/-- A compact elliptic patch has finite area. So the extension integrals over the patch converge
absolutely for bounded measurable functions and for functions in `L^a` with `a ≥ 1`. On the cone the same
holds for the shells `r₁ < r < r₂` with `0 < r₁ < r₂ < ∞`. The integral over the entire cone need not
converge absolutely. -/
theorem patch_area_lt_top {n : ℕ} (hn : 2 ≤ n) {M S : Set (Space n)} (hS : IsEllipticPatch M S) :
    areaMeasure S univ < ⊤ := by
  exact areaMeasure_lt_top (by omega) hS

/-- **Lemma 2.2.** Let `ψ` be smooth with positive definite Hessian on an open set `Ω`, let `Z` be
compact, `ϱ > 0`, and let the closed balls of radius `ϱ` centered in `Z` lie in `Ω`. For every
finite `s > p_c` the extension operators of the rescaled phases `ψ_{z,r}`, `z ∈ Z`, `0 < r ≤ 1`, over the ball
of radius `ϱ` are bounded on `L^s`, uniformly in `z` and `r`. For `d ≥ 2` it assumes
`ChenOpenRange (d + 1)`, for `d = 1` nothing. -/
theorem lem_uniform_diagonal {d : ℕ} (hd : 1 ≤ d) (hChen : 2 ≤ d → ChenOpenRange (d + 1))
    {ψ : Space d → ℝ} {Ω Z : Set (Space d)} {ϱ : ℝ} (hΩ : IsOpen Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hpos : ∀ v ∈ Ω, ∀ w : Space d, w ≠ 0 → 0 < iteratedFDeriv ℝ 2 ψ v ![w, w])
    (hZ : IsCompact Z) (hϱ : 0 < ϱ) (hball : ∀ z ∈ Z, Metric.closedBall z ϱ ⊆ Ω)
    {s : ℝ} (hs : 2 * ((d : ℝ) + 1) / d < s) :
    ∃ C : ℝ≥0, ∀ z ∈ Z, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ g : Space d → ℂ,
      MemLp g (ENNReal.ofReal s) (volume.restrict (Metric.closedBall 0 ϱ)) →
      eLpNorm (graphExtension (rescaledPhase ψ z r) (Metric.closedBall 0 ϱ) g)
          (ENNReal.ofReal s) volume
        ≤ C * eLpNorm g (ENNReal.ofReal s) (volume.restrict (Metric.closedBall 0 ϱ)) := by
  have h : ChenOpenRange (d + 1) := by
    rcases hd.eq_or_lt with rfl | hd'
    · exact chenOpenRange_two
    · exact hChen hd'
  exact uniform_diagonal hd h hΩ hψ hpos hZ hϱ hball hs

/-- **Theorem 2.1, the strong bound on the patch.** For a compact elliptic patch `S`, the operator
`E_S : L^a → L^q` is bounded on the finite scaling line (2.1). For `n ≥ 3` it assumes `ChenOpenRange n` and
`TaoVargasVegaBilinear (n - 1)`, for `n = 2` nothing. -/
theorem thm_knapp_patch_strong {n : ℕ} (hn : 2 ≤ n)
    (hChen : 3 ≤ n → ChenOpenRange n) (hTVV : 3 ≤ n → TaoVargasVegaBilinear (n - 1))
    {M S : Set (Space n)} (hS : IsEllipticPatch M S) {q a : ℝ} (hqa : IsKnappPair n q a) :
    ∃ C : ℝ≥0, ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal a) (areaMeasure S) →
      eLpNorm (extension S g) (ENNReal.ofReal q) volume
        ≤ C * eLpNorm g (ENNReal.ofReal a) (areaMeasure S) := by
  exact knapp_patch_strong hn hChen hTVV hS hqa

/-- **Theorem 2.1, the strong bound on the entire cone** over a compact elliptic patch, on the finite
scaling line (2.1). For every `g ∈ L^a(r^{n-2} dr dσ)` the extension of `g` from the entire cone exists,
as the limit in measure of the extensions of the radial truncations, and its norm in `L^q(ℝⁿ⁺¹)` is
at most a constant times the norm of `g` in `L^a`. For `n ≥ 3` it assumes `ChenOpenRange n` and
`TaoVargasVegaBilinear (n - 1)`, for `n = 2` nothing. -/
theorem thm_knapp_cone_strong {n : ℕ} (hn : 2 ≤ n)
    (hChen : 3 ≤ n → ChenOpenRange n) (hTVV : 3 ≤ n → TaoVargasVegaBilinear (n - 1))
    {M S : Set (Space n)} (hS : IsEllipticPatch M S) {q a : ℝ} (hqa : IsKnappPair n q a) :
    ∃ C : ℝ≥0, ∀ g : ℝ × Space n → ℂ, MemLp g (ENNReal.ofReal a) (coneMeasure S) →
      ∃ G : Space n × ℝ → ℂ, IsConeExtension S g G ∧
        eLpNorm G (ENNReal.ofReal q) volume
          ≤ C * eLpNorm g (ENNReal.ofReal a) (coneMeasure S) := by
  exact knapp_cone_strong hn hChen hTVV hS hqa

/-- **Theorem 2.1, the Lorentz bound on the patch**: `L^{a,u} → L^{q,w}` for `1 ≤ u ≤ w ≤ ∞` on the
finite scaling line (2.1), for a compact elliptic patch. For `n ≥ 3` it assumes `ChenOpenRange n` and
`TaoVargasVegaBilinear (n - 1)`, for `n = 2` nothing. -/
theorem thm_knapp_patch_lorentz {n : ℕ} (hn : 2 ≤ n)
    (hChen : 3 ≤ n → ChenOpenRange n) (hTVV : 3 ≤ n → TaoVargasVegaBilinear (n - 1))
    {M S : Set (Space n)} (hS : IsEllipticPatch M S) {q a : ℝ} (hqa : IsKnappPair n q a)
    {u w : ℝ≥0∞} (hu : 1 ≤ u) (huw : u ≤ w) :
    ∃ C : ℝ≥0, ∀ g : Space n → ℂ, AEStronglyMeasurable g (areaMeasure S) →
      eLorentzNorm g a u (areaMeasure S) < ⊤ →
      Integrable g (areaMeasure S) ∧
        eLorentzNorm (extension S g) q w volume ≤ C * eLorentzNorm g a u (areaMeasure S) := by
  exact knapp_patch_lorentz hn hChen hTVV hS hqa hu huw

/-- **Theorem 2.1, the Lorentz bound on the entire cone** over a compact elliptic patch:
`L^{a,u} → L^{q,w}` for `1 ≤ u ≤ w ≤ ∞` on the finite scaling line (2.1). The extension exists as in
`thm_knapp_cone_strong`. For `n ≥ 3` it assumes `ChenOpenRange n` and
`TaoVargasVegaBilinear (n - 1)`, for `n = 2` nothing. -/
theorem thm_knapp_cone_lorentz {n : ℕ} (hn : 2 ≤ n)
    (hChen : 3 ≤ n → ChenOpenRange n) (hTVV : 3 ≤ n → TaoVargasVegaBilinear (n - 1))
    {M S : Set (Space n)} (hS : IsEllipticPatch M S) {q a : ℝ} (hqa : IsKnappPair n q a)
    {u w : ℝ≥0∞} (hu : 1 ≤ u) (huw : u ≤ w) :
    ∃ C : ℝ≥0, ∀ g : ℝ × Space n → ℂ, AEStronglyMeasurable g (coneMeasure S) →
      eLorentzNorm g a u (coneMeasure S) < ⊤ →
      ∃ G : Space n × ℝ → ℂ, IsConeExtension S g G ∧
        eLorentzNorm G q w volume ≤ C * eLorentzNorm g a u (coneMeasure S) := by
  exact knapp_cone_lorentz hn hChen hTVV hS hqa hu huw

/-- **Theorem 2.1, necessity of `u ≤ w` on the patch.** Let `q` and `a` be on the finite scaling line
(2.1) and `u, w ≥ 1`. If the compact elliptic patch `S` has nonempty relative interior and the Lorentz
bound holds for all bounded measurable functions, then `u ≤ w`. No result from the literature is
assumed. -/
theorem thm_knapp_patch_necessary {n : ℕ} (hn : 2 ≤ n)
    {M S : Set (Space n)} (hS : IsEllipticPatch M S) (hint : HasRelativeInterior M S)
    {q a : ℝ} (hqa : IsKnappPair n q a) {u w : ℝ≥0∞} (hu : 1 ≤ u) (hw : 1 ≤ w) (C : ℝ≥0)
    (hbound : ∀ g : Space n → ℂ, Measurable g → (∃ B : ℝ, ∀ ξ, ‖g ξ‖ ≤ B) →
      eLorentzNorm (extension S g) q w volume ≤ C * eLorentzNorm g a u (areaMeasure S)) :
    u ≤ w := by
  exact knapp_patch_necessary hn hS hint hqa hu hw C hbound

/-- **Theorem 2.1, necessity of `u ≤ w` on the entire cone.** Let `q` and `a` be on the finite scaling
line (2.1) and `u, w ≥ 1`. If the compact elliptic patch `S` has nonempty relative interior and the
Lorentz bound holds for all bounded measurable functions supported in `1 < r < 2`, then `u ≤ w`. No
result from the literature is assumed. -/
theorem thm_knapp_cone_necessary {n : ℕ} (hn : 2 ≤ n)
    {M S : Set (Space n)} (hS : IsEllipticPatch M S) (hint : HasRelativeInterior M S)
    {q a : ℝ} (hqa : IsKnappPair n q a) {u w : ℝ≥0∞} (hu : 1 ≤ u) (hw : 1 ≤ w) (C : ℝ≥0)
    (hbound : ∀ g : ℝ × Space n → ℂ, Measurable g → (∃ B : ℝ, ∀ y, ‖g y‖ ≤ B) →
      (∀ y, g y ≠ 0 → 1 < y.1 ∧ y.1 < 2) →
      eLorentzNorm (coneExtension S g) q w volume ≤ C * eLorentzNorm g a u (coneMeasure S)) :
    u ≤ w := by
  exact knapp_cone_necessary hn hS hint hqa hu hw C hbound

end ReverseSquareKnapp
