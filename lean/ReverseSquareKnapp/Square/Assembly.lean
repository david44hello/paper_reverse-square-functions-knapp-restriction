-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.FreeFromPeriodic
public import ReverseSquareKnapp.Square.Intermediate
public import ReverseSquareKnapp.Square.SectorFromFree
public import ReverseSquareKnapp.Square.ConeFromSector
public import ReverseSquareKnapp.Square.SurfaceFromSector

/-! # Theorem 1.2 from the periodic estimate -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap

variable {n : ℕ} {Cn : ℝ} {φ : Space n → ℝ} {Ω K : Set (Space n)} {r γ : ℝ}

theorem freeEstimate_all (hn : 2 ≤ n) (hper : PeriodicEstimate n Cn)
    (hφ : IsHomogeneousPhase φ Ω) (hK : IsAngularPatch K Ω) (hr : 2 ≤ r)
    (hrp : r ≤ 2 * n / (n - 1)) (hγ : 0 < γ) : FreeEstimate φ K r γ :=
  freeEstimate_of_critical hn hφ hK
    (fun _ hK' _ hγ' => freeEstimate_critical hn hper hφ hK' hγ') hr hrp hγ

theorem sectorEstimate_all (hn : 2 ≤ n) (hper : PeriodicEstimate n Cn)
    (hφ : IsHomogeneousPhase φ Ω) (hK : IsAngularPatch K Ω) (hr : 2 ≤ r)
    (hrp : r ≤ 2 * n / (n - 1)) (hγ : 0 < γ) : SectorEstimate φ K r γ :=
  sectorEstimate_of_free hn hφ hK hr
    (fun _ hK' _ hγ' => freeEstimate_all hn hper hφ hK' hr hrp hγ') hγ

theorem coneEstimate_all (hn : 2 ≤ n) (hper : PeriodicEstimate n Cn)
    {Γ K : Set (Space (n + 1))} (hΓ : IsEllipticCone Γ) (hK : IsAngularPatch K Γ) (hr : 2 ≤ r)
    (hrp : r ≤ 2 * n / (n - 1)) (hγ : 0 < γ) : ConeEstimate Γ K r γ :=
  coneEstimate_of_sector hn hΓ hK hr
    (fun _ _ _ hφ hK' _ hγ' => sectorEstimate_all hn hper hφ hK' hr hrp hγ') hγ

theorem surfaceEstimate_all (hn : 2 ≤ n) (hper : PeriodicEstimate n Cn)
    {M S : Set (Space n)} (hS : IsEllipticPatch M S) (hr : 2 ≤ r)
    (hrp : r ≤ 2 * n / (n - 1)) (hγ : 0 < γ) : SurfaceEstimate M S r γ :=
  surfaceEstimate_of_sector hn hS hr
    (fun _ _ _ hφ hK' _ hγ' => sectorEstimate_all hn hper hφ hK' hr hrp hγ') hγ

/-- At exponent two and loss zero the factors in the estimates disappear. -/
theorem lossless_two {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {F : α → ℂ} {G : β → ℝ} {A : ℝ≥0} {h : ℝ}
    (H : eLpNorm F (ENNReal.ofReal 2) μ
      ≤ A * ENNReal.ofReal (h ^ (-(0 : ℝ))) * eLpNorm G (ENNReal.ofReal 2) ν) :
    eLpNorm F 2 μ ≤ A * eLpNorm G 2 ν := by
  simpa using H

end ReverseSquareKnapp
