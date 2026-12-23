-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Defect
public import ReverseSquareKnapp.Energy.Symbol.Family

/-! # The defect symbols in the scaled variables -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-- The scaled variables `((k, y), (k', y'))` of a pair of frequencies. -/
abbrev PairVar (d : ℕ) : Type := (ℝ × Space d) × (ℝ × Space d)

/-- The scaled variables of the pair `ξ, ξ'` at the scales `h` and `δ` about the slope `v₀`. -/
noncomputable def pairVar {d : ℕ} (h δ : ℝ) (v₀ : Space d) (ξ ξ' : Space (d + 1)) : PairVar d :=
  ((h * height ξ, δ⁻¹ • (slope ξ - v₀)), (h * height ξ', δ⁻¹ • (slope ξ' - v₀)))

/-- `T` is a smooth symbol supported in `k, k' ∈ [κ₁/2, κ₁ + κ₂]`, `|y|, |y'| ≤ 2R`, whose derivatives
up to order `J` are at most `A`. -/
structure IsSymbol {d : ℕ} (κ₁ κ₂ R A : ℝ) (J : ℕ) (T : PairVar d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ T
  support : ∀ q, T q ≠ 0 → (κ₁ / 2 ≤ q.1.1 ∧ q.1.1 ≤ κ₁ + κ₂ ∧ ‖q.1.2‖ ≤ 2 * R) ∧
    κ₁ / 2 ≤ q.2.1 ∧ q.2.1 ≤ κ₁ + κ₂ ∧ ‖q.2.2‖ ≤ 2 * R
  bound : ∀ j ≤ J, ∀ q, ‖iteratedFDeriv ℝ j T q‖ ≤ A

theorem IsSymbol.mono {d : ℕ} {κ₁ κ₂ R A A' : ℝ} {J : ℕ} {T : PairVar d → ℝ}
    (hT : IsSymbol κ₁ κ₂ R A J T) (h : A ≤ A') : IsSymbol κ₁ κ₂ R A' J T :=
  ⟨hT.smooth, hT.support, fun j hj q => (hT.bound j hj q).trans h⟩

theorem isSymbol_zero {d : ℕ} {κ₁ κ₂ R A : ℝ} {J : ℕ} (hA : 0 ≤ A) :
    IsSymbol κ₁ κ₂ R A J (fun _ : PairVar d => (0 : ℝ)) :=
  ⟨contDiff_const, fun q h => absurd rfl h, fun j _ q => by simpa using hA⟩

/-- The scale below which the scaled variables stay in the chart. -/
theorem exists_symbol_scale {P : Params} (hP : P.Valid) : ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ < 1 ∧
    ∀ h s : ℝ, 0 < h → h < h₀ → h ^ (1 - P.ε) ≤ s → 1 ≤ Real.log h⁻¹ ∧
      √(h / s) * Real.log h⁻¹ ≤ 1 ∧ 3 * (√(h / s) * Real.log h⁻¹) < P.r₀ / 2 := by
  have hε := hP.ε_pos
  have hr := hP.r₀_pos
  have h1 := tendsto_log_mul_rpow_nhdsGT_zero (r := P.ε / 2) (by positivity)
  have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), -(min 1 (P.r₀ / 7)) < Real.log x * x ^ (P.ε / 2) :=
    h1.eventually_const_lt (by simp only [Left.neg_neg_iff]; positivity)
  have h3 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < Real.exp (-1) :=
    (eventually_lt_nhds (Real.exp_pos _)).filter_mono nhdsWithin_le_nhds
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h2.and h3)
  have hu0 : 0 < u := hu
  refine ⟨min u (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num),
    fun h s hh hlt hs => ?_⟩
  obtain ⟨h4, h5⟩ := hsub ⟨hh, hlt.trans_le (min_le_left _ _)⟩
  have hlog : Real.log h < -1 := by
    have := Real.log_lt_log hh h5
    rwa [Real.log_exp] at this
  have hs0 : 0 < h ^ (1 - P.ε) := Real.rpow_pos_of_pos hh _
  have h6 : √(h / s) ≤ h ^ (P.ε / 2) := by
    have h7 : h / s ≤ h ^ P.ε := by
      calc h / s ≤ h / h ^ (1 - P.ε) := by gcongr
        _ = h ^ P.ε := by
          rw [div_eq_iff hs0.ne', ← Real.rpow_add hh]
          simp
    calc √(h / s) ≤ √(h ^ P.ε) := Real.sqrt_le_sqrt h7
      _ = h ^ (P.ε / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]
        congr 1
        ring
  have h8 : √(h / s) * Real.log h⁻¹ < min 1 (P.r₀ / 7) := by
    rw [Real.log_inv]
    calc √(h / s) * -Real.log h ≤ h ^ (P.ε / 2) * -Real.log h := by
          gcongr
          linarith
      _ < _ := by linarith
  refine ⟨by rw [Real.log_inv]; linarith, (h8.trans_le (min_le_left _ _)).le, ?_⟩
  have := h8.trans_le (min_le_right _ _)
  linarith

section Families

variable {d : ℕ} {P : Params}

namespace SymIdx

/-- The size of the symbols. -/
theorem size_eq (i : SymIdx d P) : i.h⁻¹ * (i.δ * i.R) ^ 3 = i.s⁻¹ * i.δ * i.R ^ 3 := by
  have h1 := i.δ_pos
  have h2 := i.s_pos
  rw [← i.δ_sq]
  field_simp

theorem size_nonneg (i : SymIdx d P) (m : ℕ) : 0 ≤ i.s⁻¹ * i.δ * i.R ^ m := by
  have h1 := i.δ_pos
  have h2 := i.s_pos
  have h3 := i.R_pos
  positivity

/-- The combination `h⁻¹ (t' X - t Y)` of two families of size `(δR)³`. -/
theorem unif_comb {K : ℝ} (hK : 0 ≤ K) {t t' : ((ℝ × Space d) × (ℝ × Space d)) →L[ℝ] ℝ}
    (ht : ∀ i : SymIdx d P, ∀ q ∈ i.region K, ‖t q‖ ≤ K)
    (ht' : ∀ i : SymIdx d P, ∀ q ∈ i.region K, ‖t' q‖ ≤ K)
    {X Y : SymIdx d P → ((ℝ × Space d) × (ℝ × Space d)) → ℂ}
    (hX : UnifSym (fun i : SymIdx d P => i.region K) (fun i => (i.δ * i.R) ^ 3) X)
    (hY : UnifSym (fun i : SymIdx d P => i.region K) (fun i => (i.δ * i.R) ^ 3) Y) :
    UnifSym (fun i : SymIdx d P => i.region K) (fun i => i.s⁻¹ * i.δ * i.R ^ 3)
      (fun i q => ((i.h⁻¹ * t' q : ℝ) : ℂ) * X i q - ((i.h⁻¹ * t q : ℝ) : ℂ) * Y i q) := by
  have hS : ∀ i : SymIdx d P, IsOpen (i.region K) := isOpen_region K
  have h1 := UnifSym.bilin (G := ℂ) hS (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
    (fun _ => zero_le_one) (UnifSym.linear hS t' K hK ht') hX
  have h2 := UnifSym.bilin (G := ℂ) hS (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
    (fun _ => zero_le_one) (UnifSym.linear hS t K hK ht) hY
  have h3 := (h1.sub hS h2).smul hS (fun i => i.h⁻¹) (fun i => i.h⁻¹)
    (fun i => (abs_of_pos (inv_pos.2 i.h_pos)).le)
  refine (h3.mono 1 zero_le_one fun i => le_of_eq ?_).congr hS fun i q _ => ?_
  · rw [one_mul, one_mul, i.size_eq]
  · simp only [ContinuousLinearMap.lsmul_apply, Complex.real_smul]
    push_cast
    ring

/-- The first symbol before the cutoff. -/
noncomputable def sym (i : SymIdx d P) (κ κ' : ℝ) (y y' : Space d) (W : CSpace d) : ℂ :=
  ((i.h⁻¹ * κ' : ℝ) : ℂ) * cubicErr i.f i.L (i.pt y) (i.pt y') W -
    ((i.h⁻¹ * κ : ℝ) : ℂ) * cubicErr i.f i.L (i.pt y) (i.pt y) W

/-- The symbol of the double divergence before the cutoff. -/
noncomputable def symTwo (i : SymIdx d P) (κ κ' : ℝ) (y y' : Space d) : ℝ :=
  1 / 4 * (i.sym κ' κ y' y i.W * star (i.sym κ κ' y y' i.W)).re -
    1 / (2 * i.s) * (i.sym κ κ' y y' i.W + fderiv ℂ (i.sym κ κ' y y') i.W (i.U y' - i.W)).re

theorem fderiv_sym (hP : P.Valid) (i : SymIdx d P) (κ κ' : ℝ) (y y' : Space d) (z : CSpace d) :
    fderiv ℂ (i.sym κ κ' y y') i.W z =
      ((i.h⁻¹ * κ' : ℝ) : ℂ) * fderiv ℂ (cubicErr i.f i.L (i.pt y) (i.pt y')) i.W z -
        ((i.h⁻¹ * κ : ℝ) : ℂ) * fderiv ℂ (cubicErr i.f i.L (i.pt y) (i.pt y)) i.W z := by
  have h1 := (i.chart.differentiableAt_cubicErr (i.pt y) (i.pt y') (i.W_lt hP)).hasFDerivAt
  have h2 := (i.chart.differentiableAt_cubicErr (i.pt y) (i.pt y) (i.W_lt hP)).hasFDerivAt
  have h3 : HasFDerivAt (i.sym κ κ' y y') _ i.W :=
    (h1.const_mul ((i.h⁻¹ * κ' : ℝ) : ℂ)).sub (h2.const_mul ((i.h⁻¹ * κ : ℝ) : ℂ))
  rw [h3.fderiv]
  simp

variable {K : ℝ}

theorem prK_le (i : SymIdx d P) : ∀ q ∈ i.region K, ‖prK d q‖ ≤ K := fun _ hq => hq.1.1.le
theorem prK'_le (i : SymIdx d P) : ∀ q ∈ i.region K, ‖prK' d q‖ ≤ K := fun _ hq => hq.2.1.le
theorem prY_lt (i : SymIdx d P) : ∀ q ∈ i.region K, ‖prY d q‖ < 3 * i.R := fun _ hq => hq.1.2
theorem prY'_lt (i : SymIdx d P) : ∀ q ∈ i.region K, ‖prY' d q‖ < 3 * i.R := fun _ hq => hq.2.2

theorem unif_sym (hP : P.Valid) (hK : 0 ≤ K) :
    UnifSym (fun i : SymIdx d P => i.region K) (fun i => i.s⁻¹ * i.δ * i.R ^ 3)
      (fun i q => i.sym q.1.1 q.2.1 q.1.2 q.2.2 i.W) :=
  unif_comb hK prK_le prK'_le (unif_cubicErr K (prY d) (prY' d) hP prY_lt prY'_lt)
    (unif_cubicErr K (prY d) (prY d) hP prY_lt prY_lt)

theorem unif_sym_swap (hP : P.Valid) (hK : 0 ≤ K) :
    UnifSym (fun i : SymIdx d P => i.region K) (fun i => i.s⁻¹ * i.δ * i.R ^ 3)
      (fun i q => i.sym q.2.1 q.1.1 q.2.2 q.1.2 i.W) :=
  unif_comb hK prK'_le prK_le (unif_cubicErr K (prY' d) (prY d) hP prY'_lt prY_lt)
    (unif_cubicErr K (prY' d) (prY' d) hP prY'_lt prY'_lt)

theorem unif_fderiv_sym (hP : P.Valid) (hK : 0 ≤ K) :
    UnifSym (fun i : SymIdx d P => i.region K) (fun i => i.s⁻¹ * i.δ * i.R ^ 3)
      (fun i q => fderiv ℂ (i.sym q.1.1 q.2.1 q.1.2 q.2.2) i.W (i.U q.2.2 - i.W)) :=
  (unif_comb hK prK_le prK'_le
    (unif_fderiv_cubicErr K (prY d) (prY' d) (prY' d) hP prY_lt prY'_lt prY'_lt)
    (unif_fderiv_cubicErr K (prY d) (prY d) (prY' d) hP prY_lt prY_lt prY'_lt)).congr
    (isOpen_region K) fun i _ _ => i.fderiv_sym hP _ _ _ _ _

theorem unif_symTwo (hP : P.Valid) (hK : 0 ≤ K) :
    UnifSym (fun i : SymIdx d P => i.region K) (fun i => i.s⁻¹ ^ 2 * i.δ * i.R ^ 6)
      (fun i q => i.symTwo q.1.1 q.2.1 q.1.2 q.2.2) := by
  have hS : ∀ i : SymIdx d P, IsOpen (i.region K) := isOpen_region K
  have h1 := UnifSym.bilin (G := ℂ) hS (ContinuousLinearMap.mul ℝ ℂ) (fun i => i.size_nonneg 3)
    (unif_sym_swap hP hK) ((unif_sym hP hK).clm hS (conjCLE : ℂ →L[ℝ] ℂ))
  have h2 := h1.clm hS ((1 / 4 : ℝ) • reCLM)
  have h3 := (((unif_sym hP hK).add hS (unif_fderiv_sym hP hK)).clm hS reCLM).smul hS
    (fun i => 1 / (2 * i.s)) (fun i => i.s⁻¹) (fun i => by
      have := i.s_pos
      rw [abs_of_pos (by positivity), one_div, mul_inv]
      have h4 : 0 < i.s⁻¹ := by positivity
      linarith)
  have h5 := h2.mono (A' := fun i => i.s⁻¹ ^ 2 * i.δ * i.R ^ 6) 1 zero_le_one fun i => by
    have h6 := i.δ_pos
    have h7 := i.s_pos
    have h8 := i.R_pos
    have h9 := i.δ_le_one
    calc i.s⁻¹ * i.δ * i.R ^ 3 * (i.s⁻¹ * i.δ * i.R ^ 3) =
          i.δ * (i.s⁻¹ ^ 2 * i.δ * i.R ^ 6) := by ring
      _ ≤ 1 * (i.s⁻¹ ^ 2 * i.δ * i.R ^ 6) := by gcongr
  have h10 := h3.mono (A' := fun i => i.s⁻¹ ^ 2 * i.δ * i.R ^ 6) 1 zero_le_one fun i => by
    have h6 := i.δ_pos
    have h7 := i.s_pos
    have h11 := pow_le_pow_right₀ i.R_one (show 3 ≤ 6 by norm_num)
    calc i.s⁻¹ * (i.s⁻¹ * i.δ * i.R ^ 3) = i.s⁻¹ ^ 2 * i.δ * i.R ^ 3 := by ring
      _ ≤ 1 * (i.s⁻¹ ^ 2 * i.δ * i.R ^ 6) := by rw [one_mul]; gcongr
  refine (h5.sub hS h10).congr hS fun i q _ => ?_
  simp [symTwo]

theorem unif_sym_six (hP : P.Valid) (hK : 0 ≤ K) :
    UnifSym (fun i : SymIdx d P => i.region K) (fun i => i.s⁻¹ * i.δ * i.R ^ 6)
      (fun i q => i.sym q.1.1 q.2.1 q.1.2 q.2.2 i.W) :=
  (unif_sym hP hK).mono 1 zero_le_one fun i => by
    have h6 := i.δ_pos
    have h7 := i.s_pos
    have h11 := pow_le_pow_right₀ i.R_one (show 3 ≤ 6 by norm_num)
    rw [one_mul]
    gcongr

/-- The scaled variables of a frequency give back its slope. -/
theorem pt_slope (i : SymIdx d P) (v : Space d) : i.pt (i.δ⁻¹ • (v - i.v₀)) = v := by
  rw [pt, smul_smul, mul_inv_cancel₀ i.δ_pos.ne', one_smul, add_sub_cancel]

theorem sym_eq_pairSym (i : SymIdx d P) (ξ ξ' : Space (d + 1)) :
    i.sym (i.h * height ξ) (i.h * height ξ') (i.δ⁻¹ • (slope ξ - i.v₀))
      (i.δ⁻¹ • (slope ξ' - i.v₀)) = pairSym i.f i.L ξ ξ' := by
  funext W
  rw [sym, pairSym, i.pt_slope, i.pt_slope, inv_mul_cancel_left₀ i.h_pos.ne',
    inv_mul_cancel_left₀ i.h_pos.ne']

theorem symTwo_eq_pairSymTwo (i : SymIdx d P) (ξ ξ' : Space (d + 1)) :
    i.symTwo (i.h * height ξ) (i.h * height ξ') (i.δ⁻¹ • (slope ξ - i.v₀))
      (i.δ⁻¹ • (slope ξ' - i.v₀)) = pairSymTwo i.f i.L i.s ξ ξ' i.W := by
  rw [symTwo, pairSymTwo, i.sym_eq_pairSym, i.sym_eq_pairSym, U, i.pt_slope]

end SymIdx

end Families

/-- At the scale `δ = (h/s)^{1/2}` the coefficients of both divergences are smooth symbols of size
`s⁻¹ δ` and `s⁻² δ`, up to powers of `R = log(1/h)`. -/
theorem exists_symbols {d : ℕ} (hd : 1 ≤ d) {P : Params} (hP : P.Valid) (J : ℕ) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ h₀ < 1 ∧ ∀ (f : Space d → ℝ) (L : CSpace d → ℂ), IsChart P f L →
      ∀ (h s δ R : ℝ) (W : CSpace d) (v₀ : Space d), 0 < h → h < h₀ → h ^ (1 - P.ε) ≤ s → s ≤ 3 →
      δ = √(h / s) → R = Real.log h⁻¹ → ‖W‖ ≤ P.w₀ → ‖v₀‖ ≤ P.r₀ / 2 →
      (∀ j, (W j).re = gradient f v₀ j) → (∀ j, |(W j).im| ≤ δ * R) →
      ∃ T₁ T₂ T₃ : PairVar d → ℝ, IsSymbol P.κ₁ P.κ₂ R (C * s⁻¹ * δ * R ^ 6) J T₁ ∧
        IsSymbol P.κ₁ P.κ₂ R (C * s⁻¹ * δ * R ^ 6) J T₂ ∧
        IsSymbol P.κ₁ P.κ₂ R (C * s⁻¹ ^ 2 * δ * R ^ 6) J T₃ ∧
        ∀ ξ ξ' : Space (d + 1), P.κ₁ ≤ h * height ξ → h * height ξ ≤ P.κ₂ →
          P.κ₁ ≤ h * height ξ' → h * height ξ' ≤ P.κ₂ → ‖slope ξ - v₀‖ ≤ δ * R →
          ‖slope ξ' - v₀‖ ≤ δ * R →
          T₁ (pairVar h δ v₀ ξ ξ') = (pairSym f L ξ ξ' W).re ∧
          T₂ (pairVar h δ v₀ ξ ξ') = (pairSym f L ξ ξ' W).im ∧
          T₃ (pairVar h δ v₀ ξ ξ') = pairSymTwo f L s ξ ξ' W := by
  obtain ⟨h₀, h₀0, h₀1, hscale⟩ := exists_symbol_scale hP
  have hκ₁ := hP.κ₁_pos
  by_cases hκ : P.κ₁ ≤ P.κ₂
  swap
  · refine ⟨1, h₀, one_pos, h₀0, h₀1, fun f L hc h s δ R W v₀ hh hlt hs hs3 hδ hR _ _ _ _ => ?_⟩
    have hs0 : 0 < s := (Real.rpow_pos_of_pos hh _).trans_le hs
    have hR0 : 0 ≤ R := by rw [hR]; linarith [(hscale h s hh hlt hs).1]
    have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
    exact ⟨_, _, _, isSymbol_zero (by positivity), isSymbol_zero (by positivity),
      isSymbol_zero (by positivity), fun ξ ξ' h1 h2 => absurd (h1.trans h2) hκ⟩
  have hK : 0 ≤ P.κ₁ + P.κ₂ + 1 := by linarith
  have hS : ∀ i : SymIdx d P, IsOpen (i.region (P.κ₁ + P.κ₂ + 1)) := SymIdx.isOpen_region _
  obtain ⟨C₁, hC₁, H₁⟩ := exists_cutoff_of_unif hκ₁ hκ (fun i : SymIdx d P => i.R_one)
    (fun i => i.size_nonneg 6) ((SymIdx.unif_sym_six hP hK).clm hS reCLM) J
  obtain ⟨C₂, hC₂, H₂⟩ := exists_cutoff_of_unif hκ₁ hκ (fun i : SymIdx d P => i.R_one)
    (fun i => i.size_nonneg 6) ((SymIdx.unif_sym_six hP hK).clm hS imCLM) J
  obtain ⟨C₃, hC₃, H₃⟩ := exists_cutoff_of_unif hκ₁ hκ (fun i : SymIdx d P => i.R_one)
    (fun i => by have := i.δ_pos; have := i.R_pos; positivity) (SymIdx.unif_symTwo hP hK) J
  refine ⟨C₁ + C₂ + C₃ + 1, h₀, by positivity, h₀0, h₀1,
    fun f L hc h s δ R W v₀ hh hlt hs hs3 hδ hR hW hv₀ hre him => ?_⟩
  have hs0 : 0 < s := (Real.rpow_pos_of_pos hh _).trans_le hs
  obtain ⟨a1, a2, a3⟩ := hscale h s hh hlt hs
  rw [← hR, ← hδ] at a2 a3
  rw [← hR] at a1
  let i : SymIdx d P :=
    { f := f, L := L, chart := hc, h := h, s := s, δ := δ, R := R, W := W, v₀ := v₀
      h_pos := hh
      s_pos := hs0
      δ_pos := by rw [hδ]; positivity
      δ_sq := by rw [hδ, Real.sq_sqrt (by positivity)]; field_simp
      R_one := a1
      δR_le := a2
      small := a3
      W_le := hW
      v₀_le := hv₀
      re_eq := hre
      im_le := him }
  obtain ⟨T₁, b1, b2, b3, b4⟩ := H₁ i
  obtain ⟨T₂, c1, c2, c3, c4⟩ := H₂ i
  obtain ⟨T₃, e1, e2, e3, e4⟩ := H₃ i
  have hδ0 : 0 < δ := i.δ_pos
  have hR0 : 0 < R := i.R_pos
  have t1 : IsSymbol P.κ₁ P.κ₂ R (C₁ * (s⁻¹ * δ * R ^ 6)) J T₁ := ⟨b1, b2, b3⟩
  have t2 : IsSymbol P.κ₁ P.κ₂ R (C₂ * (s⁻¹ * δ * R ^ 6)) J T₂ := ⟨c1, c2, c3⟩
  have t3 : IsSymbol P.κ₁ P.κ₂ R (C₃ * (s⁻¹ ^ 2 * δ * R ^ 6)) J T₃ := ⟨e1, e2, e3⟩
  have hsize : ∀ (C A : ℝ), C ≤ C₁ + C₂ + C₃ + 1 → 0 ≤ A → C * (A * δ * R ^ 6) ≤
      (C₁ + C₂ + C₃ + 1) * A * δ * R ^ 6 := fun C A hC hA => by
    calc C * (A * δ * R ^ 6) ≤ (C₁ + C₂ + C₃ + 1) * (A * δ * R ^ 6) := by gcongr
      _ = _ := by ring
  refine ⟨T₁, T₂, T₃, t1.mono (hsize _ _ (by linarith) (by positivity)),
    t2.mono (hsize _ _ (by linarith) (by positivity)),
    t3.mono (hsize _ _ (by linarith) (by positivity)), fun ξ ξ' k1 k2 k3 k4 k5 k6 => ?_⟩
  have hy : ∀ v : Space d, ‖v - v₀‖ ≤ δ * R → ‖δ⁻¹ • (v - v₀)‖ ≤ R := fun v hv => by
    rwa [norm_smul, norm_inv, Real.norm_of_nonneg hδ0.le, inv_mul_le_iff₀ hδ0]
  refine ⟨(b4 (pairVar h δ v₀ ξ ξ') k1 k2 k3 k4 (hy _ k5) (hy _ k6)).trans ?_,
    (c4 (pairVar h δ v₀ ξ ξ') k1 k2 k3 k4 (hy _ k5) (hy _ k6)).trans ?_,
    (e4 (pairVar h δ v₀ ξ ξ') k1 k2 k3 k4 (hy _ k5) (hy _ k6)).trans ?_⟩
  · exact congrArg Complex.re (congrFun (i.sym_eq_pairSym ξ ξ') W)
  · exact congrArg Complex.im (congrFun (i.sym_eq_pairSym ξ ξ') W)
  · exact i.symTwo_eq_pairSymTwo ξ ξ'

end ReverseSquareKnapp
