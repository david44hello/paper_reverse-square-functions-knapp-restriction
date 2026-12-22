-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Fourier extension from hypersurfaces and cones, and Lorentz norms

The objects of Section 8: compact patches of smooth hypersurfaces with definite second fundamental
form, their area measure, the extension operators of the patch and of the cone over it, Lorentz
quasi-norms, and the exponents of the finite scaling line.
-/

@[expose] public section

namespace ReverseSquareKnapp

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

/-- `S` has nonempty interior relative to the hypersurface `M`. -/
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

/-- The measure `r^{n-2} dr dσ(ξ)` on `(0, ∞) × S`, for the cone parametrized by `(r ξ, r)`. -/
noncomputable def coneMeasure {n : ℕ} (S : Set (Space n)) : Measure (ℝ × Space n) :=
  ((volume.restrict (Ioi (0 : ℝ))).withDensity fun r => ENNReal.ofReal (r ^ (n - 2))).prod
    (areaMeasure S)

/-- The extension integral of the cone, `∫ e^{i r (x·ξ + t)} g(r, ξ) r^{n-2} dr dσ(ξ)`, at the
space-time point `(x, t)`. -/
noncomputable def coneExtension {n : ℕ} (S : Set (Space n)) (g : ℝ × Space n → ℂ)
    (z : Space n × ℝ) : ℂ :=
  ∫ y, cexp (I * (y.1 * (⟪z.1, y.2⟫ + z.2) : ℝ)) * g y ∂(coneMeasure S)

/-- The part of the cone with radial variable in `(1/(R+1), R+1)`. -/
def coneShell {n : ℕ} (R : ℕ) : Set (ℝ × Space n) :=
  {y | ((R : ℝ) + 1)⁻¹ < y.1 ∧ y.1 < (R : ℝ) + 1}

/-- `G` is the extension of `g` from the entire cone: `g` is integrable on every shell, and the
extension integrals of the radial truncations of `g` converge to `G` in measure. For integrable `g`
this is the extension integral of `g` itself. The limit is unique up to null sets and linear in
`g`. -/
def IsConeExtension {n : ℕ} (S : Set (Space n)) (g : ℝ × Space n → ℂ) (G : Space n × ℝ → ℂ) :
    Prop :=
  (∀ R : ℕ, IntegrableOn g (coneShell R) (coneMeasure S)) ∧ AEStronglyMeasurable G volume ∧
    TendstoInMeasure volume (fun R : ℕ => coneExtension S ((coneShell R).indicator g)) atTop G

/-! ### Lorentz quasi-norms -/

/-- The Lorentz quasi-norm of `L^{p,u}` for `0 < p < ∞` and `0 < u ≤ ∞`, by the distribution
function: `p^{1/u} ‖ t μ(|f| > t)^{1/p} ‖_{L^u(dt/t)}`, and the supremum over `t` if `u = ∞`. -/
noncomputable def eLorentzNorm {α : Type*} [MeasurableSpace α] (f : α → ℂ) (p : ℝ) (u : ℝ≥0∞)
    (μ : Measure α) : ℝ≥0∞ :=
  if u = ⊤ then ⨆ t : ℝ≥0, (t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) < ‖f x‖ₑ} ^ (1 / p)
  else (ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
    (ENNReal.ofReal t * μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (1 / p)) ^ u.toReal *
      ENNReal.ofReal t⁻¹) ^ (1 / u.toReal)

/-! ### Exponents -/

/-- The finite scaling line (8.1): `p_c < q < ∞` and `1/a = 1 - (d+2)/(d q)`, where `d = n - 1` and
`p_c = 2n/d`. -/
structure IsKnappPair (n : ℕ) (q a : ℝ) : Prop where
  critical_lt : 2 * (n : ℝ) / ((n : ℝ) - 1) < q
  line : 1 / a = 1 - ((n : ℝ) + 1) / (((n : ℝ) - 1) * q)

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

/-- The class of elliptic phases of Tao, Vargas and Vega, Section 2: smooth functions on the cube
`Q = [-1, 1]ᵈ` with derivatives up to order `N` bounded by `A`, vanishing to first order at the
origin, and with Hessian eigenvalues in `[1 - ε, 1 + ε]`. -/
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
`ℜ* f(x, xₙ) = ∫ e^{-2πi (x·y + xₙ Φ(y))} f(y) dy` of functions supported on `Q₁` and `Q₂` is bounded
in `L²(ℝⁿ)`, uniformly over the class of elliptic phases. -/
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

end ReverseSquareKnapp
