-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Proofs.Prelude
public import ReverseSquareKnapp.Defs.SquareFunction

/-!
# Charts, slopes and the averaging kernels (definitions)

After a rotation the frequencies are `ξ = κ (v, 1)` with slope `v ∈ ℝᵈ`, and the phase is
`κ f(v)`. The chart consists of `f` and of the holomorphic function `L` with
`L(∇f(v)) = f(v) - v·∇f(v)`.
-/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-- Complex Euclidean space `ℂᵈ`. -/
abbrev CSpace (d : ℕ) : Type := EuclideanSpace ℂ (Fin d)

/-- The inclusion `ℝᵈ ⊆ ℂᵈ`. -/
noncomputable def toC {d : ℕ} (v : Space d) : CSpace d := WithLp.toLp 2 fun j => (v j : ℂ)

/-- The bilinear dot product on `ℂᵈ`. -/
def bdot {d : ℕ} (v w : CSpace d) : ℂ := ∑ j, v j * w j

/-- The last coordinate `κ` of a frequency `ξ = κ (v, 1)`. -/
def height {d : ℕ} (ξ : Space (d + 1)) : ℝ := ξ (Fin.last d)

/-- The slope `v` of a frequency `ξ = κ (v, 1)`. -/
noncomputable def slope {d : ℕ} (ξ : Space (d + 1)) : Space d :=
  WithLp.toLp 2 fun j => ξ j.castSucc / ξ (Fin.last d)

/-- The frequency with height `κ` and slope `v`. -/
noncomputable def ofSlope {d : ℕ} (κ : ℝ) (v : Space d) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.snoc (fun j => κ * v j) κ : Fin (d + 1) → ℝ)

/-- The homogeneous phase `κ f(v)`. -/
noncomputable def chartPhase {d : ℕ} (f : Space d → ℝ) (ξ : Space (d + 1)) : ℝ :=
  height ξ * f (slope ξ)

/-- The Hessian matrix of `f`. -/
noncomputable def hessMat {d : ℕ} (f : Space d → ℝ) (v : Space d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => iteratedFDeriv ℝ 2 f v ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]

/-- The constants of a class of charts (`r₀`, `ϱ`, `w₀`, `c₀`, `C`), the small exponents `ε`, `ρ`, the
period `ℓ`, and the support constants: `κ₁ ≤ hκ ≤ κ₂`, `|v| ≤ Cv h^ε`. -/
structure Params where
  r₀ : ℝ
  ϱ : ℝ
  w₀ : ℝ
  c₀ : ℝ
  C : ℕ → ℝ
  ε : ℝ
  ρ : ℝ
  ℓ : ℝ
  κ₁ : ℝ
  κ₂ : ℝ
  Cv : ℝ

/-- The conditions on the constants. -/
structure Params.Valid (P : Params) : Prop where
  r₀_pos : 0 < P.r₀
  w₀_pos : 0 < P.w₀
  w₀_le : P.w₀ ≤ 1
  w₀_ϱ : 2 * P.w₀ ≤ P.ϱ
  c₀_pos : 0 < P.c₀
  ε_pos : 0 < P.ε
  ε_lt : P.ε < 1 / 16
  ρ_pos : 0 < P.ρ
  ρ_lt : P.ρ < 1 / 4
  ℓ_pos : 0 < P.ℓ
  κ₁_pos : 0 < P.κ₁
  Cv_nonneg : 0 ≤ P.Cv

/-- `f` with `L` is a chart of the class `P`: bounds for all derivatives on the slope ball of radius
`r₀` and on the complex ball of radius `ϱ`, Hessian at least `c₀`, the Legendre relation, and every real
point of the ball of radius `w₀` is a gradient `∇f(v)` with `|v| ≤ r₀ / 2`. -/
structure IsChart {d : ℕ} (P : Params) (f : Space d → ℝ) (L : CSpace d → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ k v, ‖v‖ ≤ P.r₀ → ‖iteratedFDeriv ℝ k f v‖ ≤ P.C k
  zero : f 0 = 0
  gradient_zero : gradient f 0 = 0
  hessian : ∀ v, ‖v‖ ≤ P.r₀ → ∀ w, P.c₀ * ‖w‖ ^ 2 ≤ iteratedFDeriv ℝ 2 f v ![w, w]
  holomorphic : ContDiffOn ℂ ∞ L (Metric.ball 0 P.ϱ)
  bound_L : ∀ k W, ‖W‖ < P.ϱ → ‖iteratedFDeriv ℝ k L W‖ ≤ P.C k
  gradient_mem : ∀ v, ‖v‖ ≤ P.r₀ → ‖gradient f v‖ < P.ϱ
  legendre : ∀ v, ‖v‖ ≤ P.r₀ → L (toC (gradient f v)) = ((f v - ⟪v, gradient f v⟫ : ℝ) : ℂ)
  legendre_deriv : ∀ v, ‖v‖ ≤ P.r₀ → ∀ w, fderiv ℂ L (toC (gradient f v)) w = -bdot (toC v) w
  surjective : ∀ y : Space d, ‖y‖ ≤ P.w₀ → ∃ v, ‖v‖ ≤ P.r₀ / 2 ∧ gradient f v = y

/-! ### Kernels -/

/-- The probability kernel `J_h(x) = c_n h^{-n} (1 + |x/h|²)^{-(n+2)}` on `ℝⁿ`. -/
noncomputable def bump (n : ℕ) (h : ℝ) (x : Space n) : ℝ :=
  (∫ y : Space n, (1 + ‖y‖ ^ 2) ^ (-((n : ℝ) + 2)))⁻¹ * h⁻¹ ^ n *
    (1 + ‖h⁻¹ • x‖ ^ 2) ^ (-((n : ℝ) + 2))

/-- The density `w_h(a) = ⟨a⟩^{-d-1+ρ} ⟨h² a⟩^{-4}` of (3.4). -/
noncomputable def angularDensity (d : ℕ) (h ρ : ℝ) (a : Space d) : ℝ :=
  (1 + ‖a‖ ^ 2) ^ (-(((d : ℝ) + 1 - ρ) / 2)) * (1 + ‖h ^ 2 • a‖ ^ 2) ^ (-2 : ℝ)

/-- The angular measure `ν_h = δ₀ + w_h(a) da`. -/
noncomputable def angularMeasure (d : ℕ) (h ρ : ℝ) : Measure (Space d) :=
  Measure.dirac 0 + volume.withDensity fun a => ENNReal.ofReal (angularDensity d h ρ a)

/-- The measure `J_h(x') dx' dν_h(a)` of the average over translations and modulations. -/
noncomputable def avgMeasure (d : ℕ) (h ρ : ℝ) : Measure (Space (d + 1) × Space d) :=
  (volume.withDensity fun x => ENNReal.ofReal (bump (d + 1) h x)).prod (angularMeasure d h ρ)

/-- The coefficients of the wave translated by `x'` and modulated by `a`: both are multiplications of
the coefficients by unimodular numbers. -/
noncomputable def twist {d : ℕ} (q : Space (d + 1) × Space d) (a : Space (d + 1) → ℂ)
    (ξ : Space (d + 1)) : ℂ :=
  a ξ * cexp (I * (⟪q.2, slope ξ⟫ - ⟪q.1, ξ⟫ : ℝ))

/-- The trigonometric polynomial with coefficients `a`. -/
noncomputable def trigSum {n : ℕ} (Λ : Finset (Space n)) (a : Space n → ℂ) (x : Space n) : ℂ :=
  ∑ ξ ∈ Λ, a ξ * cexp (I * (⟪x, ξ⟫ : ℝ))

end ReverseSquareKnapp
