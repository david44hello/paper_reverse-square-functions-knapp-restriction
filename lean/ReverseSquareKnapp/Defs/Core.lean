-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace ReverseSquareKnapp

open scoped BigOperators

/-! ### Section 1 & Section 8: Dimensions, Critical Exponents, and Knapp Line -/

/-- Transverse dimension `d = n - 1` of a hypersurface or truncated cone in `ℝ^n`. -/
def transverseDim (n : ℕ) : ℕ := n - 1

/-- Critical reverse-square-function and Knapp-boundary exponent `p = p_c = 2n / (n - 1)`. -/
noncomputable def criticalExp (n : ℕ) : ℝ :=
  (2 * (n : ℝ)) / ((n : ℝ) - 1)

/-- Hölder conjugate exponent `r' = r / (r - 1)` for `r > 1`. -/
noncomputable def holderConj (r : ℝ) : ℝ :=
  r / (r - 1)

/-- Knapp-line horizontal coordinate `x_K(y) = 1 - (d + 2) y / (2d) = 1 - (n + 1) y / (2(n - 1))`. -/
noncomputable def knappLineX (n : ℕ) (y : ℝ) : ℝ :=
  1 - (((n : ℝ) + 1) * y) / (2 * ((n : ℝ) - 1))

/-- Reciprocal input exponent `1 / a = 1 - (n + 1) / ((n - 1) q)` on the finite Knapp line (8.1). -/
noncomputable def knappInputInv (n : ℕ) (q : ℝ) : ℝ :=
  1 - ((n : ℝ) + 1) / (((n : ℝ) - 1) * q)

/-- Input exponent `a` on the finite Knapp line (8.1). -/
noncomputable def knappInputExp (n : ℕ) (q : ℝ) : ℝ :=
  (knappInputInv n q)⁻¹

/-- Bilinear gain point `((3n - 2)/(4n), 1/2)` of Tao, Vargas and Vega [TVV, Theorem 2.3]. -/
noncomputable def tvvPoint (n : ℕ) : ℝ × ℝ :=
  ((3 * (n : ℝ) - 2) / (4 * (n : ℝ)), (1 : ℝ) / 2)

/-- Summation exponent `θ = min(q/2, (q/2)')` in Section 8.2. -/
noncomputable def dyadicTheta (q : ℝ) : ℝ :=
  min (q / 2) (holderConj (q / 2))

/-- Dyadic scale contribution at side length `r` in Section 8.2. -/
noncomputable def dyadicScaleBound (d : ℕ) (x xK θ m r : ℝ) : ℝ :=
  r ^ (2 * (d : ℝ) * (xK - x)) * (m * (min m (r ^ d)) ^ (2 * θ * x - 1)) ^ (1 / θ)

/-- Reciprocal Lorentz secondary index `1 / u` on `[1, ∞]`, sending `∞` (`⊤`) to `0`. -/
noncomputable def lorentzInvExp (u : ENNReal) : ℝ :=
  if u = ⊤ then 0 else (u.toReal)⁻¹

/-! ### Section 3: Quaternionic Conjugated-Mode Tangent Lift -/

/-- Quaternionic unit `1`. -/
def qOne : Quaternion ℝ := ⟨1, 0, 0, 0⟩

/-- Quaternionic unit `i`. -/
def qI : Quaternion ℝ := ⟨0, 1, 0, 0⟩

/-- Quaternionic unit `j`. -/
def qJ : Quaternion ℝ := ⟨0, 0, 1, 0⟩

/-- Quaternionic unit `k = i * j`. -/
def qK : Quaternion ℝ := ⟨0, 0, 0, 1⟩

/-- Auxiliary complex plane `ℂ_k = ℝ + k ℝ` inside the quaternions. -/
def ckEmbed (a b : ℝ) : Quaternion ℝ := ⟨a, 0, 0, b⟩

/-- The three real-slot basis quaternions `e_0 = 1`, `e_1 = i`, `e_2 = j`. -/
def slotBasis : Fin 3 → Quaternion ℝ
  | ⟨0, _⟩ => qOne
  | ⟨1, _⟩ => qI
  | ⟨2, _⟩ => qJ

/-- Real-linear isometry `ι_e(a + i b) = a + e i b` embedding `ℂ` into `ℍ` for unit `e ∈ ℂ_k`. -/
def iotaE (e : Quaternion ℝ) (z : ℂ) : Quaternion ℝ :=
  ⟨z.re, 0, 0, 0⟩ + e * qI * ⟨z.im, 0, 0, 0⟩

/-- Conjugated-mode tangent lift contribution `V_v · ι_e(conj B)` (Section 3, corrected lift). -/
def conjugatedLift {m : ℕ} (V : Fin m → Quaternion ℝ) (e : Quaternion ℝ) (B : ℂ) :
    Fin m → Quaternion ℝ :=
  fun μ => V μ * iotaE e (starRingEnd ℂ B)

/-- Unconjugated lift `V_v · ι_e(B)` (retained only to formalize the two-mode sign test). -/
def unconjugatedLift {m : ℕ} (V : Fin m → Quaternion ℝ) (e : Quaternion ℝ) (B : ℂ) :
    Fin m → Quaternion ℝ :=
  fun μ => V μ * iotaE e B

/-- Quaternionic outer-product current `A_0 = χ χ^*`. -/
def outerCurrent {m : ℕ} (χ : Fin m → Quaternion ℝ) (μ ν : Fin m) : Quaternion ℝ :=
  χ μ * star (χ ν)

/-- Real tensor entries `A^ℝ_{μα,νβ} = Re(conj(e_α) A_{μν} e_β)` of a quaternionic matrix. -/
def realTensorEntry {m : ℕ} (A : Fin m → Fin m → Quaternion ℝ)
    (μ : Fin m) (α : Fin 3) (ν : Fin m) (β : Fin 3) : ℝ :=
  (star (slotBasis α) * A μ ν * slotBasis β).re

/-- Complex tangent lift column `V_v = (1, (W + u(v))/2, L(W) + (1/2) ∇L(W)·(u(v) - W))` (3.1). -/
noncomputable def tangentVec {d : ℕ} (W u_v : Fin d → ℂ) (LW : ℂ) (gradLW : Fin d → ℂ) :
    ℂ × (Fin d → ℂ) × ℂ :=
  (1,
   fun i => (W i + u_v i) / 2,
   LW + ((1 : ℂ) / 2) * ∑ i : Fin d, gradLW i * (u_v i - W i))

/-- Graph differential pairing `dΦ(v_τ, v_P, v_Z) = v_Z - L(W) v_τ - ∇L(W)·(v_P - W v_τ)`. -/
def graphDiffPairing {d : ℕ} (W : Fin d → ℂ) (LW : ℂ) (gradLW : Fin d → ℂ)
    (v : ℂ × (Fin d → ℂ) × ℂ) : ℂ :=
  v.2.2 - LW * v.1 - ∑ i : Fin d, gradLW i * (v.2.1 i - W i * v.1)

/-- Frozen-frame linear transformation `D(t, x, z) = (t, u_0 t + δ J x, L_0 t - δ v_0·(J x) + δ^2 z)`. -/
def frozenFrameMap {d : ℕ} (δ : ℝ) (u₀ v₀ : Fin d → ℝ) (L₀ : ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ) (v : ℂ × (Fin d → ℂ) × ℂ) :
    ℂ × (Fin d → ℂ) × ℂ :=
  ((v.1 : ℂ),
   fun i => (u₀ i : ℂ) * v.1 + (δ : ℂ) * ∑ j : Fin d, (J i j : ℂ) * v.2.1 j,
   (L₀ : ℂ) * v.1
     - (δ : ℂ) * ∑ i : Fin d, (v₀ i : ℂ) * ∑ j : Fin d, (J i j : ℂ) * v.2.1 j
     + ((δ ^ 2 : ℝ) : ℂ) * v.2.2)

/-- Phase covector `π(κ, v) = κ (-v²/2, v, 1)` for the quadratic model phase `f(v) = v²/2` in
dimension `n = 2` (`d = 1`). -/
noncomputable def quadPhaseCovector (κ v : ℝ) : ℝ × ℝ × ℝ :=
  (-(κ * v ^ 2 / 2), κ * v, κ)

/-- Tangent lift vector `V_v = (1, v/2, 0)` at `W = 0` for the quadratic model `f(v) = v²/2`. -/
noncomputable def quadTangentVecAtZero (v : ℝ) : ℝ × ℝ × ℝ :=
  (1, v / 2, 0)

/-- Physical contraction `V_v · (π₂ - π₁)` for the quadratic model at `W = 0`. -/
noncomputable def quadPhysContraction (v : ℝ) (κ₁ v₁ κ₂ v₂ : ℝ) : ℝ :=
  let π₁ := quadPhaseCovector κ₁ v₁
  let π₂ := quadPhaseCovector κ₂ v₂
  let V := quadTangentVecAtZero v
  V.1 * (π₂.1 - π₁.1) + V.2.1 * (π₂.2.1 - π₁.2.1) + V.2.2 * (π₂.2.2 - π₁.2.2)

/-- Two-mode quadratic-phase (`f(v) = v^2/2`, `d = 1`, `W = 0`, `τ = 1`) algebraic time-slot
single divergence after contraction, parametrized by `σ = -1` (conjugated lift) or `σ = +1`
(unconjugated lift). With `C = B₂ * conj B₁`, the physical contribution is `-(p₁ + p₂) Im(C)`
where `p₁ = V_{v₁}·(π₂ - π₁)` and `p₂ = V_{v₂}·(π₂ - π₁)`; the auxiliary contribution carries
sign `σ` on the mixed real-auxiliary term, canceling identically for `σ = -1` and failing to
cancel for `σ = +1` whenever `(p₁ + p₂) Im(C) ≠ 0`. -/
noncomputable def twoModeTimeDiv (σ : ℝ) (κ₁ v₁ κ₂ v₂ : ℝ) (B₁ B₂ : ℂ) : ℝ :=
  let C := B₂ * starRingEnd ℂ B₁
  let p₁ := quadPhysContraction v₁ κ₁ v₁ κ₂ v₂
  let p₂ := quadPhysContraction v₂ κ₁ v₁ κ₂ v₂
  let phys := -(p₁ + p₂) * C.im
  let aux := -σ * (p₁ + p₂) * C.im
  phys + aux

/-- Two-mode quadratic-phase scalar double divergence (`f(v) = v^2/2`, `d = 1`, `W = 0`, `τ = 1`),
decomposed into physical-physical (`-2 p₁ p₂ Re(C)`), mixed (`-2 σ (2 p₁ p₂) Re(C)`), and
auxiliary-auxiliary (`-2 p₁ p₂ Re(C)`) terms. With `σ = -1` (conjugated lift), the sum vanishes
identically; with `σ = +1` (unconjugated lift), the mixed terms reverse sign and double the error. -/
noncomputable def twoModeDoubleDiv (σ : ℝ) (κ₁ v₁ κ₂ v₂ : ℝ) (B₁ B₂ : ℂ) : ℝ :=
  let C := B₂ * starRingEnd ℂ B₁
  let p₁ := quadPhysContraction v₁ κ₁ v₁ κ₂ v₂
  let p₂ := quadPhysContraction v₂ κ₁ v₁ κ₂ v₂
  let physPhys := -(2 * p₁ * p₂) * C.re
  let mixed := (-2 * σ) * (2 * p₁ * p₂) * C.re
  let auxAux := -(2 * p₁ * p₂) * C.re
  physPhys + mixed + auxAux

/-! ### Section 3.1: Angular Averaging Weights and Kernels -/

/-- Japanese bracket `⟨x⟩ = √(1 + x²)` on `ℝ`. -/
noncomputable def japaneseBracket (x : ℝ) : ℝ :=
  Real.sqrt (1 + x ^ 2)

/-- Japanese bracket `⟨a⟩ = √(1 + ∑ a_i²)` on `ℝ^d`. -/
noncomputable def japaneseBracketVec {d : ℕ} (a : Fin d → ℝ) : ℝ :=
  Real.sqrt (1 + ∑ i : Fin d, (a i) ^ 2)

/-- Angular modulation weight `w_h(a) = ⟨a⟩^{-d-β} ⟨h² a⟩^{-4}` (3.4). -/
noncomputable def angularWeight {d : ℕ} (β h : ℝ) (a : Fin d → ℝ) : ℝ :=
  (japaneseBracketVec a) ^ (-(d : ℝ) - β) *
    (japaneseBracketVec (fun i => h ^ 2 * a i)) ^ (-4 : ℝ)

/-- Scaled Fourier-inversion kernel `K_δ(y) = δ^d ⟨δ y⟩^{-N}` in Proposition 3.2. -/
noncomputable def schurKernel {d : ℕ} (δ : ℝ) (N : ℕ) (y : Fin d → ℝ) : ℝ :=
  δ ^ d * (japaneseBracketVec (fun i => δ * y i)) ^ (-(N : ℝ))

/-! ### Section 4: Drift Test Functions and Laplacian Coefficients -/

/-- Outward drift time weight `w(T) = cos²(π T / 4)` on `[-2, 2]`. -/
noncomputable def outwardTimeWeight (T : ℝ) : ℝ :=
  (Real.cos (Real.pi * T / 4)) ^ 2

/-- Outward drift radial factor `g(s) = s^α - (3b/2)^α`. -/
noncomputable def outwardRadialFactor (α b s : ℝ) : ℝ :=
  s ^ α - (3 * b / 2) ^ α

/-- Inward drift Laplacian coefficient in units of `s^{α-2} R^{-l}` (Section 4 proof of (4.3)). -/
def inwardLaplacianCoeff (α l t m r : ℝ) : ℝ :=
  α ^ 2 * t ^ 2 + l * α * r ^ 2 * (6 - 8 * m) + l * (l + 1 + 2 * α) * r ^ 2 * (1 - t) ^ 2

/-- Inward drift upper bound on `s^{-2} η + s^{-1} |∇η|` in units of `s^{α-2} R^{-l}`. -/
def inwardDriftBoundCoeff (α l t r : ℝ) : ℝ :=
  (1 + α) * t ^ 2 + 3 * l * r * t

/-! ### Section 7: Legendre Reproducing Kernel Remainder Bound -/

/-- Quantitative Taylor-Legendre remainder bound `(m + 1)^2 * (2 C₀ + 2)^(m + 1) / (m - j + 1)!`
in Proposition 7.1 (reproduction from `[-1, 1]`). -/
noncomputable def legendreRemainderBound (C₀ : ℝ) (m j : ℕ) : ℝ :=
  ((m + 1 : ℝ) ^ 2) * (2 * C₀ + 2) ^ (m + 1) / (Nat.factorial (m - j + 1) : ℝ)

end ReverseSquareKnapp
