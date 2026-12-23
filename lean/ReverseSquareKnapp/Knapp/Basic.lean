-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Proofs.Prelude
public import ReverseSquareKnapp.Defs.Extension

/-! # Restricted extension bounds: common definitions -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-- The `ℓ^u` norm of a two-sided sequence in `[0, ∞]`. -/
noncomputable def seqNorm (c : ℤ → ℝ≥0∞) (u : ℝ≥0∞) : ℝ≥0∞ :=
  if u = ⊤ then ⨆ k, c k else (∑' k, c k ^ u.toReal) ^ (1 / u.toReal)

/-- Restricted extension bound for the patch `S` at the exponents `(a, q)`. -/
def PatchRestricted {n : ℕ} (S : Set (Space n)) (q a : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ (A : Set (Space n)) (g : Space n → ℂ), MeasurableSet A → Measurable g →
    (∀ ξ, ‖g ξ‖ ≤ A.indicator (fun _ => (1 : ℝ)) ξ) →
    eLpNorm (extension S g) (ENNReal.ofReal q) volume ≤ C * areaMeasure S A ^ (1 / a)

/-- `ψ` is smooth with positive definite Hessian on the ball of radius `δ` about the origin. -/
structure IsConvexPhase {d : ℕ} (ψ : Space d → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  smooth : ContDiffOn ℝ ∞ ψ (Metric.ball 0 δ)
  hessian : ∀ v ∈ Metric.ball (0 : Space d) δ, ∀ w : Space d, w ≠ 0 →
    0 < iteratedFDeriv ℝ 2 ψ v ![w, w]

/-- Restricted extension bound for the graph of `ψ` over the closed ball of radius `η`. -/
def GraphRestrictedOn {d : ℕ} (ψ : Space d → ℝ) (η q a : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ (A : Set (Space d)) (g : Space d → ℂ), MeasurableSet A →
    A ⊆ Metric.closedBall 0 η → Measurable g →
    (∀ v, ‖g v‖ ≤ A.indicator (fun _ => (1 : ℝ)) v) →
    eLpNorm (graphExtension ψ (Metric.closedBall 0 η) g) (ENNReal.ofReal q) volume
      ≤ C * volume A ^ (1 / a)

/-- Every convex phase satisfies the restricted bound near the origin. -/
def GraphRestricted (d : ℕ) (q a : ℝ) : Prop :=
  ∀ (ψ : Space d → ℝ) (δ : ℝ), IsConvexPhase ψ δ → ∃ η, 0 < η ∧ η < δ ∧ GraphRestrictedOn ψ η q a

/-- The same for phases whose Hessian at the origin is the identity. -/
def GraphRestrictedNormalized (d : ℕ) (q a : ℝ) : Prop :=
  ∀ (ψ : Space d → ℝ) (δ : ℝ), IsConvexPhase ψ δ →
    (∀ w : Space d, iteratedFDeriv ℝ 2 ψ 0 ![w, w] = ‖w‖ ^ 2) →
    ∃ η, 0 < η ∧ η < δ ∧ GraphRestrictedOn ψ η q a

/-- Scale-invariant bilinear bound with input exponent `1/x` and output exponent `q/2`, for pairs of
cubes of equal side `r` inside the ball of radius `η`, at distance at least `r` and with coordinates
differing by at most `4 r`. -/
def BilinearGain {d : ℕ} (ψ : Space d → ℝ) (η q x : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ (p₁ p₂ : Space d) (r : ℝ), 0 < r →
    closedCube p₁ r ⊆ Metric.ball 0 η → closedCube p₂ r ⊆ Metric.ball 0 η →
    (∀ v ∈ closedCube p₁ r, ∀ w ∈ closedCube p₂ r, r ≤ ‖v - w‖) →
    (∀ v ∈ closedCube p₁ r, ∀ w ∈ closedCube p₂ r, ∀ i, |v i - w i| ≤ 4 * r) →
    ∀ (A₁ A₂ : Set (Space d)) (g₁ g₂ : Space d → ℂ), MeasurableSet A₁ → MeasurableSet A₂ →
      A₁ ⊆ closedCube p₁ r → A₂ ⊆ closedCube p₂ r → Measurable g₁ → Measurable g₂ →
      (∀ v, ‖g₁ v‖ ≤ A₁.indicator (fun _ => (1 : ℝ)) v) →
      (∀ v, ‖g₂ v‖ ≤ A₂.indicator (fun _ => (1 : ℝ)) v) →
      eLpNorm (fun z => graphExtension ψ (Metric.closedBall 0 η) g₁ z *
          graphExtension ψ (Metric.closedBall 0 η) g₂ z) (ENNReal.ofReal (q / 2)) volume
        ≤ C * ENNReal.ofReal (r ^ (2 * (d : ℝ) * (1 - ((d : ℝ) + 2) / (d * q) - x))) *
          (volume A₁ * volume A₂) ^ x

end ReverseSquareKnapp
