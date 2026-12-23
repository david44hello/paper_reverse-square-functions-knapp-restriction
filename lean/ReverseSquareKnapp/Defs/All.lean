-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# All definitions of the statements

The objects of Theorems 1.1, 1.2, 2.1 and 3.1 and of Lemma 2.2, and the three results of other authors that the theorems
take as hypotheses: `ChenOpenRange`, `TaoVargasVegaBilinear` and `PeriodicDirichlet`. `RegistryChallenge.lean` repeats
the definitions of this file word for word.

The Fourier transform of the paper is taken with the kernel `e^{-i x·ξ}`. In terms of Mathlib's transform `𝓕 f`, whose
kernel is `e^{-2πi x·ξ}`, its value at `ξ` is `𝓕 f (ξ / 2π)`. The comparison principle for the Moore determinant is not
part of `PeriodicDirichlet`. It is proved in `Energy/Comparison.lean`.

Outside the range for which a definition is meant, Lean still gives a value: the integral `∫` of a function that is not
integrable is `0`, and so are the derivative of a function without a derivative and a quotient of real numbers by zero.
The theorems name the range of all parameters.
-/

@[expose] public section

namespace ReverseSquareKnapp

/-! ## Hypersurfaces, cones, extension operators and Lorentz quasi-norms -/

section ExtensionPart

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-- Euclidean space `ℝⁿ`. -/
abbrev Space (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-! ### Hypersurfaces and patches -/

/-- `ρ` is a smooth defining function of `M` on the open neighborhood `U` of `ξ`, with nonzero
derivative at `ξ`. -/
structure IsLocalDefining {n : ℕ} (M : Set (Space n)) (ξ : Space n) (U : Set (Space n))
    (ρ : Space n → ℝ) : Prop where
  isOpen : IsOpen U
  mem : ξ ∈ U
  smooth : ContDiffOn ℝ ∞ ρ U
  zeroSet : M ∩ U = {x ∈ U | ρ x = 0}
  fderiv_ne_zero : fderiv ℝ ρ ξ ≠ 0

/-- `M` is a smooth embedded hypersurface of `ℝⁿ`: near each of its points it is the zero set of a
smooth function with nonzero derivative. -/
def IsSmoothHypersurface {n : ℕ} (M : Set (Space n)) : Prop :=
  ∀ ξ ∈ M, ∃ (U : Set (Space n)) (ρ : Space n → ℝ), IsLocalDefining M ξ U ρ

/-- For a point `ξ` of `M`: the second fundamental form of `M` at `ξ` is definite. That is, for a
suitable choice of sign of a local defining function `ρ`, the second derivative of `ρ` at `ξ` is positive
on nonzero tangent vectors. The definition itself does not ask that `ξ` lies in `M`. In
`IsEllipticPatch` this follows from the inclusion of the patch in `M`. -/
def HasDefiniteSecondForm {n : ℕ} (M : Set (Space n)) (ξ : Space n) : Prop :=
  ∃ (U : Set (Space n)) (ρ : Space n → ℝ), IsLocalDefining M ξ U ρ ∧
    ∀ v : Space n, fderiv ℝ ρ ξ v = 0 → v ≠ 0 → 0 < iteratedFDeriv ℝ 2 ρ ξ ![v, v]

/-- `S` is a compact patch of the smooth hypersurface `M`, and the second fundamental form of `M` is
definite at every point of `S`. -/
structure IsEllipticPatch {n : ℕ} (M S : Set (Space n)) : Prop where
  hypersurface : IsSmoothHypersurface M
  subset : S ⊆ M
  isCompact : IsCompact S
  definite : ∀ ξ ∈ S, HasDefiniteSecondForm M ξ

/-- For a part `S` of the hypersurface `M`: `S` has nonempty interior relative to `M`. The definition itself does
not ask that `S` lies in `M`. In the theorems this follows from `IsEllipticPatch M S`. -/
def HasRelativeInterior {n : ℕ} (M S : Set (Space n)) : Prop :=
  ∃ ξ ∈ S, S ∈ 𝓝[M] ξ

/-- Area measure on `S ⊆ ℝⁿ`: the `(n-1)`-dimensional Hausdorff measure, normalized to agree with
Lebesgue measure on `(n-1)`-dimensional Euclidean spaces, restricted to `S`. -/
noncomputable def areaMeasure {n : ℕ} (S : Set (Space n)) : Measure (Space n) :=
  (μHE[n - 1] : Measure (Space n)).restrict S

/-- The extension operator `E_S g(x) = ∫_S e^{i x·ξ} g(ξ) dσ(ξ)`. -/
noncomputable def extension {n : ℕ} (S : Set (Space n)) (g : Space n → ℂ) (x : Space n) : ℂ :=
  ∫ ξ, cexp (I * (⟪x, ξ⟫ : ℝ)) * g ξ ∂(areaMeasure S)

/-! ### The entire cone over a patch -/

/-- For `S` of finite area, as for every compact elliptic patch: the measure `r^{n-2} dr dσ(ξ)` on
`(0, ∞) × S`, for the cone parametrized by `(r ξ, r)`. -/
noncomputable def coneMeasure {n : ℕ} (S : Set (Space n)) : Measure (ℝ × Space n) :=
  ((volume.restrict (Ioi (0 : ℝ))).withDensity fun r => ENNReal.ofReal (r ^ (n - 2))).prod
    (areaMeasure S)

/-- The extension integral of the cone, `∫ e^{i r (x·ξ + t)} g(r, ξ) r^{n-2} dr dσ(ξ)`, at the
space-time point `(x, t)`. -/
noncomputable def coneExtension {n : ℕ} (S : Set (Space n)) (g : ℝ × Space n → ℂ)
    (z : Space n × ℝ) : ℂ :=
  ∫ y, cexp (I * (y.1 * (⟪z.1, y.2⟫ + z.2) : ℝ)) * g y ∂(coneMeasure S)

/-- All `(r, ξ)` with `1/(R+1) < r < R+1`. The measure `coneMeasure S` restricts `ξ` to `S`. -/
def coneShell {n : ℕ} (R : ℕ) : Set (ℝ × Space n) :=
  {y | ((R : ℝ) + 1)⁻¹ < y.1 ∧ y.1 < (R : ℝ) + 1}

/-- `G` is the extension of `g` from the entire cone: `g` is integrable on every shell, and the
extension integrals of the radial truncations of `g` converge to `G` in measure. The limit is unique
up to null sets, and up to null sets it is linear in `g`. For integrable `g` it is almost everywhere the
extension integral of `g`. -/
def IsConeExtension {n : ℕ} (S : Set (Space n)) (g : ℝ × Space n → ℂ) (G : Space n × ℝ → ℂ) :
    Prop :=
  (∀ R : ℕ, IntegrableOn g (coneShell R) (coneMeasure S)) ∧ AEStronglyMeasurable G volume ∧
    TendstoInMeasure volume (fun R : ℕ => coneExtension S ((coneShell R).indicator g)) atTop G

/-! ### Lorentz quasi-norms -/

/-- The Lorentz quasi-norm of `L^{p,u}` for `0 < p < ∞` and `0 < u ≤ ∞`, by the distribution
function: `p^{1/u} ‖ t μ(|f| > t)^{1/p} ‖_{L^u(dt/t)}`, and the supremum over `t` if `u = ∞`.
It is meant for measurable `f`. -/
noncomputable def eLorentzNorm {α : Type*} [MeasurableSpace α] (f : α → ℂ) (p : ℝ) (u : ℝ≥0∞)
    (μ : Measure α) : ℝ≥0∞ :=
  if u = ⊤ then ⨆ t : ℝ≥0, (t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) < ‖f x‖ₑ} ^ (1 / p)
  else (ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
    (ENNReal.ofReal t * μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (1 / p)) ^ u.toReal *
      ENNReal.ofReal t⁻¹) ^ (1 / u.toReal)

/-! ### Exponents -/

/-- The finite scaling line (2.1): `p_c < q < ∞` and `1/a = 1 - (d+2)/(d q)`, where `d = n - 1` and
`p_c = 2n/d`. -/
structure IsKnappPair (n : ℕ) (q a : ℝ) : Prop where
  critical_lt : 2 * (n : ℝ) / ((n : ℝ) - 1) < q
  line : 1 / a = 1 - ((n : ℝ) + 1) / (((n : ℝ) - 1) * q)

/-- The range of Theorem 1.1 for `n ≥ 2` and exponents `a` and `q` in `[1, ∞]`: `q > 2n/(n-1)` and
`q ≥ (n+1)/(n-1) a'`, where `1/a + 1/a' = 1`. The computation is in `[0, ∞]`, with
`a' = (1 - a⁻¹)⁻¹`. So `a' = ∞` for `a = 1`, and `a' = 1` for `a = ∞`. -/
structure IsRestrictionPair (n : ℕ) (a q : ℝ≥0∞) : Prop where
  critical_lt : 2 * (n : ℝ≥0∞) / ((n : ℝ≥0∞) - 1) < q
  scaling : ((n : ℝ≥0∞) + 1) / ((n : ℝ≥0∞) - 1) * (1 - a⁻¹)⁻¹ ≤ q

/-! ### Extension from graphs -/

/-- Extension from the graph of `ψ` over `D ⊆ ℝᵈ` with parameter measure `dv`, at the point
`(x', xₙ)`. -/
noncomputable def graphExtension {d : ℕ} (ψ : Space d → ℝ) (D : Set (Space d)) (g : Space d → ℂ)
    (x : Space d × ℝ) : ℂ :=
  ∫ v in D, cexp (I * (⟪x.1, v⟫ + x.2 * ψ v : ℝ)) * g v

/-- The rescaled phase `ψ_{z,r}(v) = r^{-2} (ψ(z + r v) - ψ(z) - r ∇ψ(z)·v)`. -/
noncomputable def rescaledPhase {d : ℕ} (ψ : Space d → ℝ) (z : Space d) (r : ℝ) (v : Space d) : ℝ :=
  r⁻¹ ^ 2 * (ψ (z + r • v) - ψ z - r * fderiv ℝ ψ z v)

/-! ### The two results used from the literature -/

/-- X. Chen, *Critical local smoothing for convex homogeneous phases*, Theorem 1.6, for finite input
exponents: if `S` is a compact subset of a smooth embedded hypersurface of `ℝⁿ` whose second
fundamental form is definite at every point of `S`, `p_c < b < ∞`, `1 < a < ∞` and
`b > (n+1)/(n-1) a'`, then the extension operator is bounded from `L^a(S)` to `L^b(ℝⁿ)`. -/
def ChenOpenRange (n : ℕ) : Prop :=
  ∀ M S : Set (Space n), IsEllipticPatch M S → ∀ a b : ℝ, 1 < a →
    2 * (n : ℝ) / ((n : ℝ) - 1) < b → ((n : ℝ) + 1) / ((n : ℝ) - 1) * (a / (a - 1)) < b →
    ∃ C : ℝ≥0, ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal a) (areaMeasure S) →
      eLpNorm (extension S g) (ENNReal.ofReal b) volume
        ≤ C * eLpNorm g (ENNReal.ofReal a) (areaMeasure S)

/-- The closed axis-parallel cube with lower corner `p` and side length `s`. -/
def closedCube {d : ℕ} (p : Space d) (s : ℝ) : Set (Space d) :=
  {v | ∀ i, p i ≤ v i ∧ v i ≤ p i + s}

/-- The class of elliptic phases of Tao, Vargas and Vega, Section 2: functions that are smooth on an open
neighborhood of the cube `Q = [-1, 1]ᵈ`, with derivatives up to order `N` bounded by `A` on `Q`, vanishing to
first order at the origin, and with Hessian eigenvalues in `[1 - ε, 1 + ε]` on `Q`. -/
structure IsEllipticPhase {d : ℕ} (A : ℝ) (N : ℕ) (ε : ℝ) (Φ : Space d → ℝ) : Prop where
  smooth : ∃ V : Set (Space d), IsOpen V ∧ closedCube (WithLp.toLp 2 fun _ => (-1 : ℝ)) 2 ⊆ V ∧
    ContDiffOn ℝ ∞ Φ V
  bound : ∀ k ≤ N, ∀ v ∈ closedCube (WithLp.toLp 2 fun _ => (-1 : ℝ)) 2,
    ‖iteratedFDeriv ℝ k Φ v‖ ≤ A
  zero : Φ 0 = 0
  fderiv_zero : fderiv ℝ Φ 0 = 0
  hessian : ∀ v ∈ closedCube (WithLp.toLp 2 fun _ => (-1 : ℝ)) 2, ∀ w : Space d,
    (1 - ε) * ‖w‖ ^ 2 ≤ iteratedFDeriv ℝ 2 Φ v ![w, w] ∧
      iteratedFDeriv ℝ 2 Φ v ![w, w] ≤ (1 + ε) * ‖w‖ ^ 2

/-- T. Tao, A. Vargas and L. Vega, *A bilinear approach to the restriction and Kakeya conjectures*,
Theorem 2.3 (sufficiency, at the endpoint `4n/(3n-2)`), in `ℝⁿ` with `n = d + 1`: for subcubes
`Q₁, Q₂` of `[-1, 1]ᵈ` with side lengths and separation at least `c`, the product of the extensions
`ℜ* f(x, xₙ) = ∫ e^{-2πi (x·y + xₙ Φ(y))} f(y) dy` of bounded measurable functions on `Q₁` and `Q₂` is
bounded in `L²(ℝⁿ)` by the product of their norms in `L^{4n/(3n-2)}`, uniformly over the class of elliptic
phases with some `N` and `ε > 0` that depend on `A` and `c`. -/
def TaoVargasVegaBilinear (d : ℕ) : Prop :=
  ∀ A c : ℝ, 0 < A → 0 < c → ∃ (N : ℕ) (ε : ℝ) (C : ℝ≥0), 0 < ε ∧
    ∀ Φ : Space d → ℝ, IsEllipticPhase A N ε Φ →
    ∀ (p₁ p₂ : Space d) (s₁ s₂ : ℝ), c ≤ s₁ → c ≤ s₂ →
      closedCube p₁ s₁ ⊆ closedCube (WithLp.toLp 2 fun _ => (-1 : ℝ)) 2 →
      closedCube p₂ s₂ ⊆ closedCube (WithLp.toLp 2 fun _ => (-1 : ℝ)) 2 →
      (∀ v ∈ closedCube p₁ s₁, ∀ w ∈ closedCube p₂ s₂, c ≤ ‖v - w‖) →
    ∀ f g : Space d → ℂ, Measurable f → Measurable g → (∃ B : ℝ, ∀ v, ‖f v‖ ≤ B ∧ ‖g v‖ ≤ B) →
      eLpNorm (fun x : Space d × ℝ =>
          (∫ y in closedCube p₁ s₁,
            cexp (-(2 * Real.pi * I * (⟪x.1, y⟫ + x.2 * Φ y : ℝ))) * f y) *
          ∫ y in closedCube p₂ s₂,
            cexp (-(2 * Real.pi * I * (⟪x.1, y⟫ + x.2 * Φ y : ℝ))) * g y) 2 volume
        ≤ C * eLpNorm f (ENNReal.ofReal (4 * ((d : ℝ) + 1) / (3 * ((d : ℝ) + 1) - 2)))
              (volume.restrict (closedCube p₁ s₁))
            * eLpNorm g (ENNReal.ofReal (4 * ((d : ℝ) + 1) / (3 * ((d : ℝ) + 1) - 2)))
              (volume.restrict (closedCube p₂ s₂))

end ExtensionPart

/-! ## Phases, caps, sectors, free waves and square functions -/

section SquareFunctionPart

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap

/-- A phase as in the introduction: real, smooth and positively homogeneous of degree one on an open
cone `Ω` that does not contain the origin, with `D²φ(ξ)` positive definite on `ξ^⊥`. -/
structure IsHomogeneousPhase {n : ℕ} (φ : Space n → ℝ) (Ω : Set (Space n)) : Prop where
  isOpen : IsOpen Ω
  zero_notMem : (0 : Space n) ∉ Ω
  cone : ∀ r : ℝ, 0 < r → ∀ ξ ∈ Ω, r • ξ ∈ Ω
  smooth : ContDiffOn ℝ ∞ φ Ω
  homogeneous : ∀ r : ℝ, 0 < r → ∀ ξ ∈ Ω, φ (r • ξ) = r * φ ξ
  hessian : ∀ ξ ∈ Ω, ∀ v : Space n, ⟪ξ, v⟫ = 0 → v ≠ 0 → 0 < iteratedFDeriv ℝ 2 φ ξ ![v, v]

/-- `K` is a compact angular subpatch of the cone `Ω`: a compact set of unit vectors in `Ω`. -/
structure IsAngularPatch {n : ℕ} (K Ω : Set (Space n)) : Prop where
  isCompact : IsCompact K
  subset : K ⊆ Ω
  unit : ∀ θ ∈ K, ‖θ‖ = 1

/-- The spatial cap about the direction `θ`: `c₁ ≤ h|ξ| ≤ C₁`, the direction of `ξ` lies in the
angular patch `K` and within `ϱ` of `θ`. -/
def spatialCap {n : ℕ} (K : Set (Space n)) (h c₁ C₁ ϱ : ℝ) (θ : Space n) : Set (Space n) :=
  {ξ | c₁ ≤ h * ‖ξ‖ ∧ h * ‖ξ‖ ≤ C₁ ∧ ‖ξ‖⁻¹ • ξ ∈ K ∧ ‖‖ξ‖⁻¹ • ξ - θ‖ ≤ ϱ}

/-- The Fourier support condition of the paper: the transform with kernel `e^{-i x·ξ}` vanishes off
`P`. -/
def FourierSupportedIn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → ℂ) (P : Set E) : Prop :=
  ∀ ξ : E, 𝓕 f ((2 * Real.pi)⁻¹ • ξ) ≠ 0 → ξ ∈ P

/-- The space-time sector over a spatial cap: `|λ + φ(ξ)| ≤ C₀`. -/
def sector {n : ℕ} (φ : Space n → ℝ) (P : Set (Space n)) (C₀ : ℝ) :
    Set (WithLp 2 (Space n × ℝ)) :=
  {ζ | ζ.fst ∈ P ∧ |ζ.snd + φ ζ.fst| ≤ C₀}

/-- The free wave `U(t) f = e^{-i t φ(D)} f` at `x`, as the inverse Fourier integral. -/
noncomputable def freeWave {n : ℕ} (φ : Space n → ℝ) (t : ℝ) (f : Space n → ℂ) (x : Space n) : ℂ :=
  𝓕⁻ (fun ζ : Space n => cexp (-(I * (t * φ ((2 * Real.pi) • ζ) : ℝ))) * 𝓕 f ζ) x

/-- The square function `(∑ |f_θ|²)^{1/2}` of a finite family. -/
noncomputable def squareFunction {α : Type*} {m : ℕ} (f : Fin m → α → ℂ) (x : α) : ℝ :=
  √(∑ j, ‖f j x‖ ^ 2)

/-- A finite family of directions in `K` separated by `ϱ`. -/
structure IsSeparatedFamily {n m : ℕ} (K : Set (Space n)) (ϱ : ℝ) (θ : Fin m → Space n) : Prop where
  mem : ∀ j, θ j ∈ K
  separated : ∀ i j, i ≠ j → ϱ ≤ ‖θ i - θ j‖

/-- The cap of a hypersurface at `θ` with unit normal `ν`: the points at distance at most `ϱ` from `θ`
whose distance from the plane through `θ` orthogonal to `ν` is at most `τ`. -/
def surfaceCap {n : ℕ} (θ ν : Space n) (ϱ τ : ℝ) : Set (Space n) :=
  {ξ | ‖ξ - θ‖ ≤ ϱ ∧ |⟪ξ - θ, ν⟫| ≤ τ}

/-- For a point `θ` of `M`: `ν` is a unit normal of the hypersurface `M` at `θ`. The definition itself
does not ask that `θ` lies in `M`. In the theorems this follows from `IsSeparatedFamily` and from the
inclusion of the patch in `M`. -/
def IsUnitNormal {n : ℕ} (M : Set (Space n)) (θ ν : Space n) : Prop :=
  ‖ν‖ = 1 ∧ ∃ (U : Set (Space n)) (ρ : Space n → ℝ), IsLocalDefining M θ U ρ ∧
    ∀ v : Space n, fderiv ℝ ρ θ v = 0 → ⟪v, ν⟫ = 0

/-- `Γ` is a smooth cone with definite transverse curvature: a smooth hypersurface without the
origin, invariant under positive dilations, whose second fundamental form is definite on the tangent
vectors orthogonal to the ray. -/
structure IsEllipticCone {N : ℕ} (Γ : Set (Space N)) : Prop where
  hypersurface : IsSmoothHypersurface Γ
  zero_notMem : (0 : Space N) ∉ Γ
  cone : ∀ r : ℝ, 0 < r → ∀ ζ ∈ Γ, r • ζ ∈ Γ
  definite : ∀ ζ ∈ Γ, ∃ (U : Set (Space N)) (ρ : Space N → ℝ), IsLocalDefining Γ ζ U ρ ∧
    ∀ v, fderiv ℝ ρ ζ v = 0 → ⟪ζ, v⟫ = 0 → v ≠ 0 → 0 < iteratedFDeriv ℝ 2 ρ ζ ![v, v]

/-- The sector of a general cone at the unit direction `θ` with unit normal `ν`, dilated by `1/h`:
`c₁ ≤ h|ζ| ≤ C₁`, angular width `C₀√h`, and thickness `C₀`. -/
def coneSector {N : ℕ} (θ ν : Space N) (h c₁ C₁ C₀ : ℝ) : Set (Space N) :=
  {ζ | c₁ ≤ h * ‖ζ‖ ∧ h * ‖ζ‖ ≤ C₁ ∧ ‖‖ζ‖⁻¹ • ζ - θ‖ ≤ C₀ * √h ∧ |⟪ζ, ν⟫| ≤ C₀}

/-- For `L > 0`: the cube of side `L` that is the image under the orthogonal map `O` of the cube `[0, L)ⁿ`, a
fundamental cell of the cubic torus with period lattice `O(L ℤⁿ)`. -/
def torusCell {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) (L : ℝ) : Set (Space n) :=
  O '' {x | ∀ i, x i ∈ Ico 0 L}

/-- For `L ≠ 0`: the frequencies of the cubic torus with period lattice `O(L ℤⁿ)`. The theorem that uses them has
`L > 0`. -/
def torusFrequencies {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) (L : ℝ) : Set (Space n) :=
  {ξ | ∃ k : Fin n → ℤ, ξ = O (WithLp.toLp 2 fun i => 2 * Real.pi * k i / L)}

/-- The free wave of a trigonometric polynomial with frequencies in the finite set `Λ` and
coefficients `a`. At `t = 0` this is the polynomial itself. -/
noncomputable def periodicWave {n : ℕ} (φ : Space n → ℝ) (Λ : Finset (Space n)) (a : Space n → ℂ)
    (t : ℝ) (x : Space n) : ℂ :=
  ∑ ξ ∈ Λ, a ξ * cexp (I * (⟪x, ξ⟫ - t * φ ξ : ℝ))

end SquareFunctionPart

/-! ## The periodic Dirichlet problem for the Moore determinant -/

section DirichletPart

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-! ### Hermitian quaternionic matrices -/

/-- Square quaternionic matrices. -/
abbrev QMat (m : ℕ) : Type := Matrix (Fin m) (Fin m) ℍ[ℝ]

/-- The Hermitian form `x* A x` (its real part). -/
def qForm {m : ℕ} (A : QMat m) (x : Fin m → ℍ[ℝ]) : ℝ := (star x ⬝ᵥ A *ᵥ x).re

/-- `A` is Hermitian and positive semidefinite. -/
def QPos {m : ℕ} (A : QMat m) : Prop := A.IsHermitian ∧ ∀ x, 0 ≤ qForm A x

/-- `A` is Hermitian and positive definite. -/
def QPosDef {m : ℕ} (A : QMat m) : Prop := A.IsHermitian ∧ ∀ x, x ≠ 0 → 0 < qForm A x

/-- The four quaternion units `1, i, j, k`. -/
def qUnit : Fin 4 → ℍ[ℝ] := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

/-- The Moore determinant of a Hermitian quaternionic matrix, by expansion along the first row and
column: `det [[a, b*], [b, D]] = (a + 1) det D - det (D + b b*)`. It is the product of the real
eigenvalues, by `mooreDet_unitary`, `mooreDet_diagonal` and `exists_unitary_diagonalization`. -/
noncomputable def mooreDet : (m : ℕ) → QMat m → ℝ
  | 0, _ => 1
  | m + 1, A => ((A 0 0).re + 1) * mooreDet m (fun i j => A i.succ j.succ) -
      mooreDet m (fun i j => A i.succ j.succ + A i.succ 0 * star (A j.succ 0))

/-! ### Three real slots per index -/

/-- Three real coordinates for each of `m` indices. -/
abbrev Slot (m : ℕ) : Type := EuclideanSpace ℝ (Fin m × Fin 3)

/-- The units `1, i, j` of the three slots. -/
def slotUnit (α : Fin 3) : ℍ[ℝ] := qUnit α.castSucc

/-- The partial derivative in the slot `(μ, α)`. -/
noncomputable def slotDeriv {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Fin m) (α : Fin 3) (f : Slot m → F) (x : Slot m) : F :=
  fderiv ℝ f x (EuclideanSpace.single (μ, α) 1)

/-- The gradient as a quaternionic column. -/
noncomputable def gradQ {m : ℕ} (u : Slot m → ℝ) (x : Slot m) : Fin m → ℍ[ℝ] := fun μ =>
  ∑ α, slotDeriv μ α u x • slotUnit α

/-- The quaternionic Hessian `∑ e_α ē_β ∂_{μα} ∂_{νβ} u`. -/
noncomputable def hessQ {m : ℕ} (u : Slot m → ℝ) (x : Slot m) : QMat m := fun μ ν =>
  ∑ α, ∑ β, slotDeriv μ α (slotDeriv ν β u) x • (slotUnit α * star (slotUnit β))

/-- The auxiliary complex coordinates of a point. -/
def auxPart {m : ℕ} (Y : Slot m) : Fin m → ℂ := fun i => ⟨Y (i, 1), Y (i, 2)⟩

/-- A translation in the real slots. -/
def realVec {m : ℕ} (v : Space m) : Slot m :=
  WithLp.toLp 2 fun p => if p.2 = 0 then v p.1 else 0

/-- The lattice vector `O(ℓ k)`. -/
noncomputable def latticeVec {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) (k : Fin n → ℤ) :
    Space n :=
  O (WithLp.toLp 2 fun i => ℓ * k i)

/-! ### The periodic Dirichlet problem -/

/-- The sets `{r(q, ·) < 0}`, `q ∈ 𝒪`, form a smooth family of connected domains that are invariant under
translations in the real slots and bounded in the auxiliary coordinates. So they are bounded modulo a
period lattice of the real slots, but for `m ≥ 1` not in the space of all slots.

A smooth family of maps `Ψ(q, ·)` with smooth inverses `Θ(q, ·)` identifies the closed domains with the
fixed closed domain `{r₀ ≤ 0}`, which has a smooth boundary. The maps `Ψ(q, ·)` commute with real
translations. That `r` itself is smooth and has a nonzero gradient on the boundary is not part of this
definition. `PeriodicDirichlet` asks for it separately. -/
structure IsDomainFamily {N m : ℕ} (𝒪 : Set (Space N)) (r : Space N × Slot m → ℝ) : Prop where
  real_invariant : ∀ q ∈ 𝒪, ∀ Y v, r (q, Y + realVec v) = r (q, Y)
  chart : ∃ (r₀ : Slot m → ℝ) (Ψ Θ : Space N × Slot m → Slot m) (D₀ D₁ : Set (Space N × Slot m)),
    IsOpen D₀ ∧ IsOpen D₁ ∧ ContDiffOn ℝ ∞ Ψ D₀ ∧ ContDiffOn ℝ ∞ Θ D₁ ∧ ContDiff ℝ ∞ r₀ ∧
    (∀ Y v, r₀ (Y + realVec v) = r₀ Y) ∧ IsConnected {Y | r₀ Y < 0} ∧
    (∃ R : ℝ, ∀ Y, r₀ Y ≤ 0 → ∀ i, ‖auxPart Y i‖ ≤ R) ∧ (∀ Y, r₀ Y = 0 → gradQ r₀ Y ≠ 0) ∧
    ∀ q ∈ 𝒪, ∀ Y,
      (r₀ Y ≤ 0 → (q, Y) ∈ D₀ ∧ r (q, Ψ (q, Y)) ≤ 0 ∧ Θ (q, Ψ (q, Y)) = Y ∧
        (r (q, Ψ (q, Y)) = 0 ↔ r₀ Y = 0)) ∧
      (r (q, Y) ≤ 0 → (q, Y) ∈ D₁ ∧ r₀ (Θ (q, Y)) ≤ 0 ∧ Ψ (q, Θ (q, Y)) = Y) ∧
      ∀ v, Ψ (q, Y + realVec v) = Ψ (q, Y) + realVec v

/-- **Periodic Dirichlet problem.** OpenAI, *Local smoothing for the Euclidean wave equation*,
Theorem A.1, existence, with smooth parameters.

The data are smooth and periodic on the open, lattice-invariant neighborhood `D` of the closed total domain
`{(q, Y) : q ∈ 𝒪, r(q, Y) ≤ 0}`. The parameter set `𝒪` is open. The domains form a family as in
`IsDomainFamily`. The defining function `r` is smooth, has positive definite quaternionic Hessian on the
closed domains and nonzero gradient on the boundary. The quaternionic matrices have size `m ≥ 1`. If `H(B₀) ≥ 0` and `g > det H(B₀)` on the closed domains,
then there is a solution `u ≤ 0` of `det H(B₀ + u) = g`, `H(B₀ + u) > 0`, that vanishes on the boundary, is
periodic, and is smooth in all variables up to the boundary, that is on a neighborhood of the closed total
domain. -/
def PeriodicDirichlet : Prop :=
  ∀ (m N : ℕ), 1 ≤ m → ∀ (O : Space m ≃ₗᵢ[ℝ] Space m) (ℓ : ℝ), 0 < ℓ →
    ∀ (𝒪 : Set (Space N)) (D : Set (Space N × Slot m)) (r B₀ g : Space N × Slot m → ℝ),
    IsOpen 𝒪 → IsOpen D → (∀ q ∈ 𝒪, ∀ Y, r (q, Y) ≤ 0 → (q, Y) ∈ D) →
    ContDiffOn ℝ ∞ r D → ContDiffOn ℝ ∞ B₀ D → ContDiffOn ℝ ∞ g D →
    (∀ x ∈ D, ∀ k, (x.1, x.2 + realVec (latticeVec O ℓ k)) ∈ D ∧
      B₀ (x.1, x.2 + realVec (latticeVec O ℓ k)) = B₀ x ∧
      g (x.1, x.2 + realVec (latticeVec O ℓ k)) = g x) →
    IsDomainFamily 𝒪 r →
    (∀ q ∈ 𝒪, ∀ Y, r (q, Y) = 0 → gradQ (fun y => r (q, y)) Y ≠ 0) →
    (∀ q ∈ 𝒪, ∀ Y, r (q, Y) ≤ 0 → QPosDef (hessQ (fun y => r (q, y)) Y) ∧
      QPos (hessQ (fun y => B₀ (q, y)) Y) ∧
      mooreDet m (hessQ (fun y => B₀ (q, y)) Y) < g (q, Y)) →
    ∃ (u : Space N × Slot m → ℝ) (D' : Set (Space N × Slot m)), IsOpen D' ∧ D' ⊆ D ∧
      (∀ q ∈ 𝒪, ∀ Y, r (q, Y) ≤ 0 → (q, Y) ∈ D') ∧ ContDiffOn ℝ ∞ u D' ∧
      (∀ x ∈ D', ∀ k, (x.1, x.2 + realVec (latticeVec O ℓ k)) ∈ D' ∧
        u (x.1, x.2 + realVec (latticeVec O ℓ k)) = u x) ∧
      ∀ q ∈ 𝒪, ∀ Y, r (q, Y) ≤ 0 →
        QPosDef (hessQ (fun y => B₀ (q, y) + u (q, y)) Y) ∧
        mooreDet m (hessQ (fun y => B₀ (q, y) + u (q, y)) Y) = g (q, Y) ∧
        (r (q, Y) = 0 → u (q, Y) = 0) ∧ u (q, Y) ≤ 0

end DirichletPart

end ReverseSquareKnapp
