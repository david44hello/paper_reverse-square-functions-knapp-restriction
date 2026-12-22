-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import ReverseSquareKnapp.Defs.Extension

/-!
# Caps, sectors, free waves and square functions

The objects of Theorems 1.1 and 2.1. The Fourier transform of the paper is taken with the kernel
`e^{-i x·ξ}`. In terms of Mathlib's transform `𝓕 f`, whose kernel is `e^{-2πi x·ξ}`, its value at `ξ`
is `𝓕 f (ξ / 2π)`.
-/

@[expose] public section

namespace ReverseSquareKnapp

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

/-- The cap of a hypersurface at `θ` with unit normal `ν`: tangential size `ϱ`, normal thickness
`τ`. -/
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

/-- The cube of side `L` that is the image under the rotation `O` of the cube `[0, L)ⁿ`: a
fundamental cell of the cubic torus with period lattice `O(L ℤⁿ)`. -/
def torusCell {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) (L : ℝ) : Set (Space n) :=
  O '' {x | ∀ i, x i ∈ Ico 0 L}

/-- The frequencies of the cubic torus with period lattice `O(L ℤⁿ)`. -/
def torusFrequencies {n : ℕ} (O : Space n ≃ₗᵢ[ℝ] Space n) (L : ℝ) : Set (Space n) :=
  {ξ | ∃ k : Fin n → ℤ, ξ = O (WithLp.toLp 2 fun i => 2 * Real.pi * k i / L)}

/-- The free wave of a trigonometric polynomial with frequencies in the finite set `Λ` and
coefficients `a`. At `t = 0` this is the polynomial itself. -/
noncomputable def periodicWave {n : ℕ} (φ : Space n → ℝ) (Λ : Finset (Space n)) (a : Space n → ℂ)
    (t : ℝ) (x : Space n) : ℂ :=
  ∑ ξ ∈ Λ, a ξ * cexp (I * (⟪x, ξ⟫ - t * φ ξ : ℝ))

end ReverseSquareKnapp
