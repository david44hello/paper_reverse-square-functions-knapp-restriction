-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Quaternion
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import ReverseSquareKnapp.Defs.Extension

/-!
# The periodic Dirichlet problem for the Moore determinant

Quaternionic Hermitian matrices, the Moore determinant, the quaternionic Hessian of a function of
three real variables per index, and `PeriodicDirichlet`: the existence part of Theorem A.1 of
*Local smoothing for the Euclidean wave equation*, for smooth finite-dimensional families of data and
domains. The comparison principle is proved in `Energy/Comparison.lean` and is not part of that
statement.
-/

@[expose] public section

namespace ReverseSquareKnapp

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

/-- The sets `{r(q, ·) < 0}`, `q ∈ 𝒪`, form a smooth family of domains that are invariant under
translations in the real slots and bounded in the auxiliary coordinates. So they are bounded modulo a
period lattice of the real slots, but not in the space of all slots.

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

The data are smooth and periodic on the open, lattice-invariant neighborhood `D` of the closed total
domain `{(q, Y) : q ∈ 𝒪, r(q, Y) ≤ 0}`, and `r` is a defining function with positive definite
quaternionic Hessian. If `H(B₀) ≥ 0` and `g > det H(B₀)` on the closed domains, then there is a solution
`u ≤ 0` of `det H(B₀ + u) = g`, `H(B₀ + u) > 0`, that vanishes on the boundary, is periodic, and is
smooth in all variables up to the boundary, that is on a neighborhood of the closed total domain. -/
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

end ReverseSquareKnapp
