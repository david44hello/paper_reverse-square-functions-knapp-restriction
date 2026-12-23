-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Proofs.Prelude
public import ReverseSquareKnapp.Defs.SquareFunction
public import ReverseSquareKnapp.Energy.Slots
public import ReverseSquareKnapp.Energy.MooreMore

/-! # Fibered regions, the determinant energy and its depth (definitions) -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {n : ℕ}

/-- The closed total domain over the time set `U`. -/
def regionBody (U : Set (Space 3)) (r : Slot (n + 1) → ℝ) : Set (Slot (n + 1)) :=
  {x | timePart x ∈ U ∧ r x ≤ 0}

/-- One period of the fiber over `z`: the real coordinates lie in the torus cell and `r < 0`. -/
def fiberSet (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) (r : Slot (n + 1) → ℝ) (z : Space 3) :
    Set (Slot n) :=
  {Y | posPart Y ∈ torusCell O ℓ ∧ r (joinSlot z Y) < 0}

/-- `f` is periodic on `D`, and `D` is invariant under the lattice. -/
def PeriodicOn {β : Type*} (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) (D : Set (Slot (n + 1)))
    (f : Slot (n + 1) → β) : Prop :=
  ∀ x ∈ D, ∀ k : Fin n → ℤ, x + spaceVec (latticeVec O ℓ k) ∈ D ∧
    f (x + spaceVec (latticeVec O ℓ k)) = f x

/-- The standing assumptions on a fibered region: `r` is smooth and periodic on the neighborhood `D` of
the closed total domain, has nonzero fiber gradient on the wall, the pieces of the closed domain over
compact sets of times are compact modulo periods, and the volume of the fibers and of the layers
`-t ≤ r ≤ 0` is at most `V` and `V t`. -/
structure IsRegion (U : Set (Space 3)) (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ)
    (D : Set (Slot (n + 1))) (r : Slot (n + 1) → ℝ) (V : ℝ) : Prop where
  isOpen_time : IsOpen U
  period_pos : 0 < ℓ
  isOpen : IsOpen D
  subset : regionBody U r ⊆ D
  smooth : ContDiffOn ℝ ∞ r D
  periodic : PeriodicOn O ℓ D r
  compact : ∀ Z ⊆ U, IsCompact Z → IsCompact
    {x : Slot (n + 1) | timePart x ∈ Z ∧ posPart (fiberPart x) ∈ closure (torusCell O ℓ) ∧ r x ≤ 0}
  fiberGrad_ne : ∀ x, timePart x ∈ U → r x = 0 → fiberGrad r x ≠ 0
  volume_fiber : ∀ z ∈ U, volume (fiberSet O ℓ r z) ≤ ENNReal.ofReal V
  volume_layer : ∀ z ∈ U, ∀ t : ℝ, 0 ≤ t →
    volume {Y : Slot n | posPart Y ∈ torusCell O ℓ ∧ -t ≤ r (joinSlot z Y) ∧ r (joinSlot z Y) ≤ 0} ≤
      ENNReal.ofReal (V * t)

/-- A smooth periodic function on the region that vanishes on the wall and lies between `P r` and
zero. -/
structure IsWallFunction (U : Set (Space 3)) (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ)
    (D : Set (Slot (n + 1))) (r : Slot (n + 1) → ℝ) (P : ℝ) (u : Slot (n + 1) → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ u D
  periodic : PeriodicOn O ℓ D u
  lower : ∀ x ∈ regionBody U r, P * r x ≤ u x
  nonpos : ∀ x ∈ regionBody U r, u x ≤ 0

/-- `X₀(z) = ∫ (-u) μ` over the fiber. -/
noncomputable def regionDepth (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) (r μ u : Slot (n + 1) → ℝ)
    (z : Space 3) : ℝ :=
  ∫ Y in fiberSet O ℓ r z, -u (joinSlot z Y) * μ (joinSlot z Y)

/-- The energy `F(z) = X₀(z) + λ⁻¹ ∫ u ∫₀¹ det H_Y(B₀ + θ u) dθ` over the fiber. -/
noncomputable def regionEnergy (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) (r B₀ μ : Slot (n + 1) → ℝ)
    (lam : ℝ) (u : Slot (n + 1) → ℝ) (z : Space 3) : ℝ :=
  regionDepth O ℓ r μ u z + lam⁻¹ * ∫ Y in fiberSet O ℓ r z, u (joinSlot z Y) *
    ∫ θ in (0 : ℝ)..1, mooreDet n (fiberHess (fun y => B₀ y + θ * u y) (joinSlot z Y))

end ReverseSquareKnapp
