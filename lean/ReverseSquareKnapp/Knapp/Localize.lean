-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Charts
public import ReverseSquareKnapp.Knapp.Localize.Chart

/-! # Localization of restricted bounds to graphs -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-- The restricted bound for graphs near the origin gives the restricted bound for every compact
elliptic patch. -/
theorem patchRestricted_of_graphRestricted {d : ℕ} {M S : Set (Space (d + 1))}
    (hS : IsEllipticPatch M S) {q a : ℝ} (hq : 1 ≤ q) (ha : 1 ≤ a) (h : GraphRestricted d q a) :
    PatchRestricted S q a :=
  patchRestricted_of_graphRestricted_aux hS hq ha h

set_option linter.unusedVariables false in
/-- A linear change of variables reduces to phases with Hessian the identity at the origin. -/
theorem graphRestricted_of_normalized {d : ℕ} {q a : ℝ} (hq : 1 ≤ q) (ha : 1 ≤ a)
    (h : GraphRestrictedNormalized d q a) : GraphRestricted d q a :=
  graphRestricted_of_normalized_aux ha h

end ReverseSquareKnapp
