-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.ChartData
public import ReverseSquareKnapp.Energy.Grouping

/-! # Theorem 2.1 from the periodic Dirichlet problem -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-- **Theorem 2.1.** The periodic reverse square function estimate at `p = 2n/(n-1)`, from the periodic
Dirichlet problem for the Moore determinant. -/
theorem periodicEstimate {n : ℕ} (hn : 2 ≤ n) (hA1 : PeriodicDirichlet) :
    ∃ Cn, PeriodicEstimate n Cn := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd : 1 ≤ d := by omega
  obtain ⟨Cd, hCd, H⟩ := Setup.exists_normalized hA1 hd
  exact ⟨_, periodicEstimate_of_local hn hCd
    (localEstimate_of_chart hd hCd (chartEstimate_of_normalized hd H))⟩

end ReverseSquareKnapp
