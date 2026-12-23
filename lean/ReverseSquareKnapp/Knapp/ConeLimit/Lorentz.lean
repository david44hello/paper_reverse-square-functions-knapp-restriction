-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.ConeLimit.Basic
public import ReverseSquareKnapp.Knapp.Interpolation
public import ReverseSquareKnapp.Knapp.LorentzBasic

/-! # Lorentz bounds for the cone from strong bounds at neighboring exponents -/

@[expose] public section

namespace ReverseSquareKnapp.ConeLimit

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

variable {n : ℕ} {S : Set (Space n)}

/-! ### The scaling line -/

theorem two_lt_of_isKnappPair (hn : 2 ≤ n) {q a : ℝ} (h : IsKnappPair n q a) : 2 < q := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine lt_trans ?_ h.critical_lt
  rw [lt_div_iff₀ (by linarith)]
  linarith

theorem one_lt_of_isKnappPair (hn : 2 ≤ n) {q a : ℝ} (h : IsKnappPair n q a) : 1 < a := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq := two_lt_of_isKnappPair hn h
  have hc := h.critical_lt
  rw [div_lt_iff₀ (by linarith)] at hc
  have hpos : 0 < ((n : ℝ) - 1) * q := mul_pos (by linarith) (by linarith)
  have h1 : ((n : ℝ) + 1) / (((n : ℝ) - 1) * q) < 1 := by
    rw [div_lt_one hpos]
    linarith
  have h0 : 0 < ((n : ℝ) + 1) / (((n : ℝ) - 1) * q) := div_pos (by linarith) hpos
  have hl := h.line
  have ha : 0 < a := one_div_pos.1 (by rw [hl]; linarith)
  exact (one_div_lt_one_div ha one_pos).1 (by rw [hl]; linarith)

theorem isKnappPair_of_critical_lt {q : ℝ} (hq : 2 * (n : ℝ) / ((n : ℝ) - 1) < q) :
    IsKnappPair n q (1 - ((n : ℝ) + 1) / (((n : ℝ) - 1) * q))⁻¹ :=
  ⟨hq, by rw [one_div, inv_inv]⟩

theorem isKnappPair_line_sub (hn : 2 ≤ n) {q a q' a' : ℝ} (h : IsKnappPair n q a)
    (h' : IsKnappPair n q' a') :
    1 / a' - 1 / a = ((n : ℝ) + 1) / ((n : ℝ) - 1) * (1 / q - 1 / q') := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq := two_lt_of_isKnappPair hn h
  have hq' := two_lt_of_isKnappPair hn h'
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : q ≠ 0 := by linarith
  have h3 : q' ≠ 0 := by linarith
  rw [h.line, h'.line]
  field_simp
  ring

theorem isKnappPair_anti (hn : 2 ≤ n) {q a q' a' : ℝ} (h : IsKnappPair n q a)
    (h' : IsKnappPair n q' a') (hlt : q < q') : a' < a := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq := two_lt_of_isKnappPair hn h
  have h1 := isKnappPair_line_sub hn h h'
  have h2 : 0 < 1 / q - 1 / q' := sub_pos.2 (one_div_lt_one_div_of_lt (by linarith) hlt)
  have h3 : 0 < ((n : ℝ) + 1) / ((n : ℝ) - 1) * (1 / q - 1 / q') :=
    mul_pos (div_pos (by linarith) (by linarith)) h2
  exact lt_of_one_div_lt_one_div (by linarith [one_lt_of_isKnappPair hn h]) (by linarith)

/-! ### Sums of extensions -/

theorem tendstoInMeasure_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f f' : ℕ → α → ℂ}
    {g g' : α → ℂ} (h : TendstoInMeasure μ f atTop g) (h' : TendstoInMeasure μ f' atTop g') :
    TendstoInMeasure μ (fun k => f k + f' k) atTop (g + g') := by
  intro ε hε
  have h2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hsum := (h _ h2).add (h' _ h2)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun k => ?_
  refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
  by_contra hnot
  rw [mem_union, not_or] at hnot
  have h3 : edist (f k x) (g x) < ε / 2 := not_le.1 hnot.1
  have h4 : edist (f' k x) (g' x) < ε / 2 := not_le.1 hnot.2
  have h5 : ε ≤ edist (f k x + f' k x) (g x + g' x) := hx
  have h6 := (h5.trans (edist_add_add_le _ _ _ _)).trans_lt (ENNReal.add_lt_add h3 h4)
  rw [ENNReal.add_halves] at h6
  exact lt_irrefl _ h6

theorem isConeExtension_add {g g' : ℝ × Space n → ℂ} {G G' : Space n × ℝ → ℂ}
    (h : IsConeExtension S g G) (h' : IsConeExtension S g' G') :
    IsConeExtension S (g + g') (G + G') := by
  refine ⟨fun R => (h.1 R).add (h'.1 R), h.2.1.add h'.2.1, ?_⟩
  refine (tendstoInMeasure_add h.2.2 h'.2.2).congr_left fun R => ?_
  rw [indicator_add', coneExtension_add
    ((integrable_indicator_iff (measurableSet_coneShell R)).2 (h.1 R))
    ((integrable_indicator_iff (measurableSet_coneShell R)).2 (h'.1 R))]

/-! ### Restricted bounds -/

theorem eLpNorm_le_of_le_indicator {α : Type*} [MeasurableSpace α] {μ : Measure α} {A : Set α}
    {H : ℝ≥0} {f : α → ℂ} (hA : MeasurableSet A) (hf : Measurable f)
    (hle : ∀ x, ‖f x‖ₑ ≤ A.indicator (fun _ => (H : ℝ≥0∞)) x) (p : ℝ≥0∞) :
    eLpNorm f p μ ≤ H * μ A ^ (1 / p.toReal) := by
  have h1 : ∀ x, ‖f x‖ₑ ≤ ‖A.indicator (fun _ => (H : ℝ)) x‖ₑ := fun x => by
    refine (hle x).trans (le_of_eq ?_)
    by_cases hx : x ∈ A <;> simp [hx, enorm_eq_nnnorm]
  refine (eLpNorm_mono_enorm_ae hf.aestronglyMeasurable (ae_of_all _ h1)).trans ?_
  refine (eLpNorm_indicator_const_le (H : ℝ) p hA.nullMeasurableSet).trans (le_of_eq ?_)
  simp [enorm_eq_nnnorm]

/-- The strong bound for the extension defined by truncation gives the restricted bound for the
extension integral. -/
theorem restricted_of_strong {q a : ℝ} (ha : 1 ≤ a) {C : ℝ≥0}
    (h : ∀ g : ℝ × Space n → ℂ, MemLp g (ENNReal.ofReal a) (coneMeasure S) →
      ∃ G : Space n × ℝ → ℂ, IsConeExtension S g G ∧
        eLpNorm G (ENNReal.ofReal q) volume ≤ C * eLpNorm g (ENNReal.ofReal a) (coneMeasure S))
    {A : Set (ℝ × Space n)} {H : ℝ≥0} {f : ℝ × Space n → ℂ} (hA : MeasurableSet A)
    (hAfin : coneMeasure S A < ⊤) (hf : Measurable f)
    (hle : ∀ x, ‖f x‖ₑ ≤ A.indicator (fun _ => (H : ℝ≥0∞)) x) :
    eLpNorm (coneExtension S f) (ENNReal.ofReal q) volume ≤ C * H * coneMeasure S A ^ (1 / a) := by
  have hbound : ∀ p : ℝ≥0∞, eLpNorm f p (coneMeasure S) ≤
      H * coneMeasure S A ^ (1 / p.toReal) := eLpNorm_le_of_le_indicator hA hf hle
  have hmem : ∀ p : ℝ≥0∞, MemLp f p (coneMeasure S) := fun p =>
    (hbound p).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hAfin.ne))
  obtain ⟨G, hG, hGle⟩ := h f (hmem _)
  rw [eLpNorm_congr_ae (coneExtension_ae_eq hG (memLp_one_iff_integrable.1 (hmem 1))), mul_assoc]
  refine hGle.trans ?_
  gcongr
  simpa [ENNReal.toReal_ofReal (zero_le_one.trans ha)] using hbound (ENNReal.ofReal a)

end ReverseSquareKnapp.ConeLimit
