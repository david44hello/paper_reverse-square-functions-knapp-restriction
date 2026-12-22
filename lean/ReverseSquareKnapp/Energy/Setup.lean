-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Region
public import ReverseSquareKnapp.Energy.Chart

/-!
# The tangent current, the averaged current and the energy of a family of waves (definitions)

A point of `Slot (d + 2)` has the time variables `(T, τ)` over the index `0`, the variables
`(X_j, P_j)` over the indices of the slopes, and `(X_n, Z)` over the last index.
-/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-- The data of an energy: chart `(f, L)`, radius `w₀`, scale `h`, exponents `ε`, `ρ`, the period
lattice `O(ℓ ℤⁿ)`, frequencies `Λ`, a family of coefficient functions, and an amplitude `K`. One
coefficient function gives the coherent energy, one for each cap gives the diagonal energy. -/
structure Setup (d : ℕ) where
  f : Space d → ℝ
  L : CSpace d → ℂ
  w₀ : ℝ
  h : ℝ
  ε : ℝ
  ρ : ℝ
  O : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)
  ℓ : ℝ
  Λ : Finset (Space (d + 1))
  M : ℕ
  c : Fin M → Space (d + 1) → ℂ
  K : ℝ

variable {d : ℕ}

/-! ### Coordinates of a point -/

/-- `τ`, the auxiliary variable over the time index. -/
def tauOf (x : Slot (d + 2)) : ℂ := auxPart x 0

/-- `W = P / τ`. -/
noncomputable def slopeVar (x : Slot (d + 2)) : CSpace d :=
  WithLp.toLp 2 fun j => auxPart x j.castSucc.succ / tauOf x

/-- `Φ = Z - τ L(W)`. -/
noncomputable def passiveVar (L : CSpace d → ℂ) (x : Slot (d + 2)) : ℂ :=
  auxPart x (Fin.last d).succ - tauOf x * L (slopeVar x)

/-- The covector `∂Φ = (-L(W) + ∇L(W)·W, -∇L(W), 1)`. -/
noncomputable def passiveDiff (L : CSpace d → ℂ) (x : Slot (d + 2)) : Fin (d + 2) → ℂ :=
  Fin.cons (-L (slopeVar x) + fderiv ℂ L (slopeVar x) (slopeVar x))
    (Fin.snoc (fun j => -fderiv ℂ L (slopeVar x) (EuclideanSpace.single j 1)) 1)

/-- The common null direction `(1, W, L(W))`: the variation of `τ` at fixed `W` and `Φ`. -/
noncomputable def nullVec (L : CSpace d → ℂ) (x : Slot (d + 2)) : Fin (d + 2) → ℍ[ℝ] := fun μ =>
  embK ((Fin.cons 1 (Fin.snoc (fun j => slopeVar x j) (L (slopeVar x))) : Fin (d + 2) → ℂ) μ)

/-! ### Modes and the current -/

/-- The embedding `ι_e(a + ib) = a + e i b` of the Fourier plane, `e ∈ ℝ + kℝ`. -/
def iotaE (e w : ℂ) : ℍ[ℝ] := ⟨w.re, w.im * e.re, w.im * e.im, 0⟩

/-- The unit `e = τ / |τ|`. -/
noncomputable def unitOf (x : Slot (d + 2)) : ℂ := tauOf x / (‖tauOf x‖ : ℂ)

/-- The quadratic form `y* H(v)⁻¹ y`. -/
noncomputable def invForm (f : Space d → ℝ) (v : Space d) (y : CSpace d) : ℝ :=
  (∑ i, ∑ j, star (y i) * (((hessMat f v)⁻¹ i j : ℝ) : ℂ) * y j).re

/-- The Gaussian weight (3.2). -/
noncomputable def gaussWeight (f : Space d → ℝ) (s : ℝ) (W : CSpace d) (ξ : Space (d + 1)) : ℝ :=
  (height ξ / s) ^ ((d : ℝ) / 2) *
    Real.exp (-(height ξ * s / 2) * invForm f (slope ξ) (W - toC (gradient f (slope ξ))))

/-- The weighted mode `B_ξ = m_ξ U_ξ` at a point. -/
noncomputable def modeB (f : Space d → ℝ) (a : Space (d + 1) → ℂ) (x : Slot (d + 2))
    (ξ : Space (d + 1)) : ℂ :=
  (gaussWeight f ‖tauOf x‖ (slopeVar x) ξ : ℂ) *
    (a ξ * cexp (I * (⟪posPart (fiberPart x), ξ⟫ - x (0, 0) * chartPhase f ξ : ℝ)))

/-- The column (3.1). -/
noncomputable def liftCol (f : Space d → ℝ) (L : CSpace d → ℂ) (v : Space d) (x : Slot (d + 2)) :
    Fin (d + 2) → ℂ :=
  Fin.cons 1 (Fin.snoc (fun j => (slopeVar x j + (gradient f v j : ℂ)) / 2)
    (L (slopeVar x) + 1 / 2 * fderiv ℂ L (slopeVar x) (toC (gradient f v) - slopeVar x)))

/-- `χ = ∑ V_v ι_e(conj B_ξ)`. -/
noncomputable def waveCol (f : Space d → ℝ) (L : CSpace d → ℂ) (Λ : Finset (Space (d + 1)))
    (a : Space (d + 1) → ℂ) (x : Slot (d + 2)) : Fin (d + 2) → ℍ[ℝ] := fun μ =>
  ∑ ξ ∈ Λ, embK (liftCol f L (slope ξ) x μ) * iotaE (unitOf x) (star (modeB f a x ξ))

/-- The current `A₀ = χ χ*`. -/
noncomputable def waveMat (f : Space d → ℝ) (L : CSpace d → ℂ) (Λ : Finset (Space (d + 1)))
    (a : Space (d + 1) → ℂ) (x : Slot (d + 2)) : QMat (d + 2) :=
  qOuter (waveCol f L Λ a x)

namespace Setup

variable (S : Setup d)

/-- The inner radius `b = h^{1-ε}`. -/
noncomputable def b : ℝ := S.h ^ (1 - S.ε)

/-- The size `λ = h^{-40n}` of the background. -/
noncomputable def lam : ℝ := S.h⁻¹ ^ (40 * (d + 1))

/-- The time variables `b < |τ| < 3`. -/
def times : Set (Space 3) := {z | S.b < axisDist z ∧ axisDist z < 3}

/-- `Q = Φ / b`. -/
noncomputable def qVar (x : Slot (d + 2)) : ℂ := passiveVar S.L x / (S.b : ℂ)

/-- The defining function `r = |W|²/w₀² + 100 |Q|² - 1`. -/
noncomputable def wall (x : Slot (d + 2)) : ℝ :=
  ‖slopeVar x‖ ^ 2 / S.w₀ ^ 2 + 100 * ‖S.qVar x‖ ^ 2 - 1

/-- The background potential `B₀ = λ |Φ|²`. -/
noncomputable def back (x : Slot (d + 2)) : ℝ := S.lam * ‖passiveVar S.L x‖ ^ 2

/-- The cutoff `γ(Q)`: one for `|Q| ≤ 1/100`, zero for `|Q| ≥ 1/20`. -/
noncomputable def cut (x : Slot (d + 2)) : ℝ :=
  Real.smoothTransition ((1 / 400 - ‖S.qVar x‖ ^ 2) / (1 / 400 - 1 / 10000))

/-- The current averaged over translations and angular modulations. -/
noncomputable def avgMat (x : Slot (d + 2)) : QMat (d + 2) := fun μ ν =>
  ∫ q, ∑ j, waveMat S.f S.L S.Λ (twist q (S.c j)) x μ ν ∂(avgMeasure d S.h S.ρ)

/-- The regularized current `A = K (γ(Q) avg A₀ + h^{50n} C(H(r)))`. -/
noncomputable def current (x : Slot (d + 2)) : QMat (d + 2) :=
  S.K • (S.cut x • S.avgMat x + S.h ^ (50 * (d + 1)) • mooreCof (hessQ S.wall x))

/-- The averaged squared density `∫ ∑_j |∑ B_ξ|²`. -/
noncomputable def avgDensity (x : Slot (d + 2)) : ℝ :=
  ∫ q, ∑ j, ‖∑ ξ ∈ S.Λ, modeB S.f (twist q (S.c j)) x ξ‖ ^ 2 ∂(avgMeasure d S.h S.ρ)

/-- The density `μ`, the time entry of the current. -/
noncomputable def density (x : Slot (d + 2)) : ℝ :=
  S.K * (S.cut x * S.avgDensity x + S.h ^ (50 * (d + 1)) * mooreDet (d + 1) (fiberHess S.wall x))

/-- The open set where all objects are smooth: `τ ≠ 0`, `|W| < ϱ`. -/
def domain (P : Params) : Set (Slot (d + 2)) := {x | tauOf x ≠ 0 ∧ ‖slopeVar x‖ < P.ϱ}

/-- The energy `F` of a potential. -/
noncomputable def energy (u : Slot (d + 2) → ℝ) (z : Space 3) : ℝ :=
  regionEnergy S.O S.ℓ S.wall S.back S.density S.lam u z

/-- The depth `X₀` of a potential. -/
noncomputable def depth (u : Slot (d + 2) → ℝ) (z : Space 3) : ℝ :=
  regionDepth S.O S.ℓ S.wall S.density u z

/-- The setup belongs to the class `P`, and `0 < h < h₀`. The coefficients have polynomial mass. -/
structure Meets (S : Setup d) (P : Params) (h₀ : ℝ) : Prop where
  w₀_eq : S.w₀ = P.w₀
  ε_eq : S.ε = P.ε
  ρ_eq : S.ρ = P.ρ
  ℓ_eq : S.ℓ = P.ℓ
  h_pos : 0 < S.h
  h_lt : S.h < h₀
  chart : IsChart P S.f S.L
  lattice : ∀ ξ ∈ S.Λ, ξ ∈ torusFrequencies S.O S.ℓ
  height_mem : ∀ ξ ∈ S.Λ, P.κ₁ ≤ S.h * height ξ ∧ S.h * height ξ ≤ P.κ₂
  slope_le : ∀ ξ ∈ S.Λ, ‖slope ξ‖ ≤ P.Cv * S.h ^ P.ε
  mass : ∑ j, ∑ ξ ∈ S.Λ, ‖S.c j ξ‖ ^ 2 ≤ S.h⁻¹ ^ (d + 1)
  one_le_K : 1 ≤ S.K
  K_le : S.K ≤ S.h⁻¹ ^ (d + 1)

/-- `u` solves the potential equation of the setup, smoothly up to the wall. -/
structure IsPotential (S : Setup d) (P : Params) (u : Slot (d + 2) → ℝ) : Prop where
  smooth : ∃ D : Set (Slot (d + 2)), IsOpen D ∧ D ⊆ domain P ∧ regionBody S.times S.wall ⊆ D ∧
    ContDiffOn ℝ ∞ u D ∧ PeriodicOn S.O S.ℓ D u
  posDef : ∀ x ∈ regionBody S.times S.wall, QPosDef (fiberHess (fun y => S.back y + u y) x)
  det_eq : ∀ x ∈ regionBody S.times S.wall,
    mooreDet (d + 1) (fiberHess (fun y => S.back y + u y) x) = S.lam * S.density x
  wall_eq : ∀ x ∈ regionBody S.times S.wall, S.wall x = 0 → u x = 0
  nonpos : ∀ x ∈ regionBody S.times S.wall, u x ≤ 0

end Setup

end ReverseSquareKnapp
