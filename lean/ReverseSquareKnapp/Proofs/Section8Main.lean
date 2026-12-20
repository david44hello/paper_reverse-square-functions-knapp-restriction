-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Defs.Core
public import ReverseSquareKnapp.Defs.PaperInterfaces
public import ReverseSquareKnapp.Proofs.Section8Algebra

@[expose] public section

namespace ReverseSquareKnapp.Proofs

open ReverseSquareKnapp

/-- Lemma 8.2: Uniform diagonal extension estimate `E_{z,r} : L^s(D) → L^s(ℝ^n)` for every
`s > p_c = 2n / (n - 1)`. -/
theorem lem_uniform_diagonal (K : KnappBoundarySystem)
    (s : ℝ) (hs : criticalExp K.n < s) :
    K.UniformRescaledDiag s := by
  have h_alg := section8_knapp_and_tvv_algebra K.n K.hn s hs
  have h_local : K.UniformLocalPc := K.h_chen_local_dichotomy h_alg.2.2.2.2.1
  exact K.h_chung_local_to_global h_local s hs h_alg.2.2.2.2.2.1

/-- Section 8.2 bilinear interpolation gain: for every `q > p_c`, there exists `x > x_K(2 / q)`
such that the uniform bilinear bound `UniformBilinear x (2 / q)` holds. -/
lemma uniform_bilinear_strict_gain (K : KnappBoundarySystem)
    (q : ℝ) (hq : criticalExp K.n < q) :
    ∃ x : ℝ, knappLineX K.n (2 / q) < x ∧ K.UniformBilinear x (2 / q) := by
  have hn_r : (2 : ℝ) ≤ (K.n : ℝ) := by exact_mod_cast K.hn
  have hn_pos : (0 : ℝ) < (K.n : ℝ) := by linarith
  have hd_pos : (0 : ℝ) < (K.n : ℝ) - 1 := by linarith
  have hn_ne : (K.n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hd_ne : (K.n : ℝ) - 1 ≠ 0 := ne_of_gt hd_pos
  have hq2 : (2 : ℝ) < q := lt_trans (criticalExp_gt_two K.n K.hn) hq
  have hq0 : (0 : ℝ) < q := by linarith
  have h_alg := section8_knapp_and_tvv_algebra K.n K.hn q hq
  have h_tvv_excess : (tvvPoint K.n).1 - knappLineX K.n (1 / 2) =
      1 / (2 * (K.n : ℝ) * ((K.n : ℝ) - 1)) := h_alg.2.2.2.2.2.2.1
  set y : ℝ := 2 / q
  have hy_pos : 0 < y := div_pos (by norm_num) hq0
  have hy_lt_crit : y < ((K.n : ℝ) - 1) / (K.n : ℝ) := by
    have hp0 : 0 < criticalExp K.n := by linarith [criticalExp_gt_two K.n K.hn]
    have h1 : 2 / q < 2 / criticalExp K.n := div_lt_div_of_pos_left (by norm_num) hp0 hq
    have h2 : 2 / criticalExp K.n = ((K.n : ℝ) - 1) / (K.n : ℝ) := by
      unfold criticalExp
      field_simp [hd_ne, hn_ne]
    rwa [h2] at h1
  rcases lt_trichotomy y (1 / 2) with hy_lt | hy_eq | hy_gt
  · -- Case 0 < y < 1/2: interpolate (1, 0) with TVV point ((3n-2)/(4n), 1/2)
    set θ : ℝ := 2 * y
    have hθ0 : 0 ≤ θ := by linarith
    have hθ1 : θ ≤ 1 := by linarith
    have hbil := K.h_bilinear_interp 1 0 (tvvPoint K.n).1 (tvvPoint K.n).2 θ
      K.h_trivial_bilinear K.h_tvv_bilinear hθ0 hθ1
    have hy_comb : (1 - θ) * 0 + θ * (tvvPoint K.n).2 = y := by
      unfold tvvPoint
      dsimp only
      ring
    rw [hy_comb] at hbil
    refine ⟨(1 - θ) * 1 + θ * (tvvPoint K.n).1, ?_, hbil⟩
    have hdiff : ((1 - θ) * 1 + θ * (tvvPoint K.n).1) - knappLineX K.n y =
        θ * ((tvvPoint K.n).1 - knappLineX K.n (1 / 2)) := by
      unfold knappLineX
      have : y = θ / 2 := by ring
      rw [this]
      ring
    have hpos : 0 < θ * ((tvvPoint K.n).1 - knappLineX K.n (1 / 2)) := by
      rw [h_tvv_excess]
      exact mul_pos (by linarith) (div_pos (by norm_num) (by positivity))
    linarith
  · -- Case y = 1/2: TVV point directly
    refine ⟨(tvvPoint K.n).1, ?_, ?_⟩
    · rw [hy_eq]
      have hpos : 0 < 1 / (2 * (K.n : ℝ) * ((K.n : ℝ) - 1)) :=
        div_pos (by norm_num) (by positivity)
      linarith
    · rw [hy_eq]
      exact K.h_tvv_bilinear
  · -- Case 1/2 < y < (n-1)/n: interpolate TVV point with Lemma 8.2 diagonal point (z₁/2, z₁)
    set E₀ : ℝ := 1 / (2 * (K.n : ℝ) * ((K.n : ℝ) - 1))
    have hE₀ : 0 < E₀ := div_pos (by norm_num) (by positivity)
    set L : ℝ := ((K.n : ℝ) - 1) / (K.n : ℝ) - y
    have hL : 0 < L := by linarith
    set slope : ℝ := (K.n : ℝ) / ((K.n : ℝ) - 1)
    have hslope : 0 < slope := div_pos hn_pos hd_pos
    set denom : ℝ := 2 * (E₀ + (y - 1 / 2) * slope)
    have hdenom : 0 < denom := by
      have : 0 < (y - 1 / 2) * slope := mul_pos (by linarith) hslope
      dsimp only [denom]
      linarith
    set δ : ℝ := L * E₀ / denom
    have hδ_pos : 0 < δ := div_pos (mul_pos hL hE₀) hdenom
    have hδ_lt_L : δ < L := by
      dsimp only [δ]
      rw [div_lt_iff₀ hdenom]
      have : 0 < (y - 1 / 2) * slope := mul_pos (by linarith) hslope
      have hden_gt : E₀ < denom := by dsimp only [denom]; linarith
      nlinarith
    set z₁ : ℝ := ((K.n : ℝ) - 1) / (K.n : ℝ) - δ
    have hz₁_gt_y : y < z₁ := by
      change y < ((K.n : ℝ) - 1) / (K.n : ℝ) - δ
      linarith
    have hz₁_lt_crit : z₁ < ((K.n : ℝ) - 1) / (K.n : ℝ) := by linarith
    have hz₁_pos : 0 < z₁ := lt_trans hy_pos hz₁_gt_y
    set s : ℝ := 2 / z₁
    have hs_gt : criticalExp K.n < s := by
      have hcrit_eq : criticalExp K.n = 2 / (((K.n : ℝ) - 1) / (K.n : ℝ)) := by
        unfold criticalExp
        field_simp [hd_ne, hn_ne]
      rw [hcrit_eq]
      exact div_lt_div_of_pos_left (by norm_num) hz₁_pos hz₁_lt_crit
    have hdiag := K.h_diag_to_bilinear s hs_gt (lem_uniform_diagonal K s hs_gt)
    have h1s : 1 / s = z₁ / 2 := by
      dsimp only [s]
      field_simp [ne_of_gt hz₁_pos]
    have h2s : 2 / s = z₁ := by
      dsimp only [s]
      field_simp [ne_of_gt hz₁_pos]
    rw [h1s, h2s] at hdiag
    set θ : ℝ := (y - 1 / 2) / (z₁ - 1 / 2)
    have hz₁_half : 0 < z₁ - 1 / 2 := by linarith
    have hθ0 : 0 ≤ θ := le_of_lt (div_pos (by linarith) hz₁_half)
    have hθ1 : θ ≤ 1 := by
      rw [div_le_one hz₁_half]
      linarith
    have hbil := K.h_bilinear_interp (tvvPoint K.n).1 (tvvPoint K.n).2 (z₁ / 2) z₁ θ
      K.h_tvv_bilinear hdiag hθ0 hθ1
    have hy_comb : (1 - θ) * (tvvPoint K.n).2 + θ * z₁ = y := by
      unfold tvvPoint
      dsimp only [θ]
      calc (1 - (y - 1 / 2) / (z₁ - 1 / 2)) * (1 / 2) + (y - 1 / 2) / (z₁ - 1 / 2) * z₁
          = 1 / 2 + ((y - 1 / 2) / (z₁ - 1 / 2)) * (z₁ - 1 / 2) := by ring
        _ = 1 / 2 + (y - 1 / 2) := by rw [div_mul_cancel₀ _ (ne_of_gt hz₁_half)]
        _ = y := by ring
    rw [hy_comb] at hbil
    refine ⟨(1 - θ) * (tvvPoint K.n).1 + θ * (z₁ / 2), ?_, hbil⟩
    have hdiag_excess : z₁ / 2 - knappLineX K.n z₁ = -slope * δ := by
      unfold knappLineX
      dsimp only [z₁, slope]
      field_simp [hd_ne, hn_ne]
      ring
    have h_affine : ((1 - θ) * (tvvPoint K.n).1 + θ * (z₁ / 2)) - knappLineX K.n y =
        (1 - θ) * ((tvvPoint K.n).1 - knappLineX K.n (1 / 2)) +
          θ * (z₁ / 2 - knappLineX K.n z₁) := by
      have h_lin : knappLineX K.n y =
          (1 - θ) * knappLineX K.n (1 / 2) + θ * knappLineX K.n z₁ := by
        unfold knappLineX
        have h_y : y = (1 - θ) * (1 / 2) + θ * z₁ := by
          simpa [tvvPoint] using hy_comb.symm
        rw [h_y]
        ring
      linarith
    rw [← sub_pos, h_affine, h_tvv_excess, hdiag_excess]
    have h_1sub : 1 - θ = (L - δ) / (z₁ - 1 / 2) := by
      dsimp only [θ, L, z₁]
      have hne : z₁ - 1 / 2 ≠ 0 := ne_of_gt hz₁_half
      have hnum : (z₁ - 1 / 2) - (y - 1 / 2) = L - δ := by
        dsimp only [L, z₁]
        ring
      calc 1 - (y - 1 / 2) / (z₁ - 1 / 2)
          = (z₁ - 1 / 2) / (z₁ - 1 / 2) - (y - 1 / 2) / (z₁ - 1 / 2) := by
              rw [div_self hne]
        _ = ((z₁ - 1 / 2) - (y - 1 / 2)) / (z₁ - 1 / 2) := by rw [← sub_div]
        _ = (L - δ) / (z₁ - 1 / 2) := by rw [hnum]
    have h_comb : (1 - θ) * E₀ + θ * (-slope * δ) =
        ((L - δ) * E₀ - (y - 1 / 2) * slope * δ) / (z₁ - 1 / 2) := by
      rw [h_1sub]
      dsimp only [θ]
      ring
    rw [h_comb]
    apply div_pos _ hz₁_half
    have h_key : δ * (E₀ + (y - 1 / 2) * slope) = L * E₀ / 2 := by
      have hne : E₀ + (y - 1 / 2) * slope ≠ 0 := by
        have : 0 < (y - 1 / 2) * slope := mul_pos (by linarith) hslope
        linarith
      dsimp only [δ, denom]
      rw [← div_div, div_mul_cancel₀ _ hne]
    have hLE₀ : 0 < L * E₀ := mul_pos hL hE₀
    linarith

/-- Restricted strong-type patch bound `RestrictedPatchBound a q` for every `q > p_c`. -/
lemma restricted_patch_bound_of_gt (K : KnappBoundarySystem)
    (q : ℝ) (hq : criticalExp K.n < q) :
    K.RestrictedPatchBound (knappInputExp K.n q) q := by
  obtain ⟨x, hx, hbil⟩ := uniform_bilinear_strict_gain K q hq
  have h_sum := section8_dyadic_geometric_summation K.n K.hn q x 1 hq hx (by norm_num)
  exact K.h_dyadic_summation q x hq hx hbil h_sum.2.2.1 h_sum.2.2.2

/-- Diagonal Lorentz patch bound `L^{a, u} → L^{q, u}` for `q > p_c` and `1 ≤ u ≤ ∞`. -/
lemma patch_lorentz_diag (K : KnappBoundarySystem)
    (q : ℝ) (hq : criticalExp K.n < q) (u : ENNReal) (hu : 1 ≤ u) :
    ∃ M : ℝ, 0 ≤ M ∧ K.PatchLorentzBounded (knappInputExp K.n q) u q u M := by
  let q₁ : ℝ := (criticalExp K.n + q) / 2
  let q₂ : ℝ := q + 1
  have hq₁ : criticalExp K.n < q₁ := by dsimp only [q₁]; linarith
  have hq₁q : q₁ < q := by dsimp only [q₁]; linarith
  have hqq₂ : q < q₂ := by dsimp only [q₂]; linarith
  have hq₂ : criticalExp K.n < q₂ := lt_trans hq hqq₂
  exact K.h_real_interp_patch q q₁ q₂ hq₁ hq₁q hqq₂
    (restricted_patch_bound_of_gt K q₁ hq₁)
    (restricted_patch_bound_of_gt K q₂ hq₂)
    u hu

/-- Theorem 8.1(a): Strong Fourier extension `E_Σ : L^a → L^q` on the finite Knapp boundary
`p_c < q < ∞`, `1 / a = 1 - (d + 2) / (d q)`. -/
theorem thm_knapp_patch_strong (K : KnappBoundarySystem)
    (q : ℝ) (hq : criticalExp K.n < q) :
    ∃ M : ℝ, 0 ≤ M ∧
      K.PatchLorentzBounded (knappInputExp K.n q) (ENNReal.ofReal (knappInputExp K.n q))
        q (ENNReal.ofReal q) M := by
  have h_alg := section8_knapp_and_tvv_algebra K.n K.hn q hq
  have ha1 : (1 : ENNReal) ≤ ENNReal.ofReal (knappInputExp K.n q) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_of_lt h_alg.1)
  have haq : ENNReal.ofReal (knappInputExp K.n q) ≤ ENNReal.ofReal q :=
    ENNReal.ofReal_le_ofReal (le_of_lt h_alg.2.1)
  obtain ⟨M, _, hdiag⟩ := patch_lorentz_diag K q hq (ENNReal.ofReal (knappInputExp K.n q)) ha1
  exact K.h_lorentz_mono_patch (knappInputExp K.n q) q M
    (ENNReal.ofReal (knappInputExp K.n q)) (ENNReal.ofReal q) ha1 haq hdiag

/-- Theorem 8.1(b): Strong Fourier extension on the entire homogeneous cone `(r ω, r)`,
`0 < r < ∞`, `ω ∈ Σ`, with measure `r^{n-2} dr dσ(ω)`. -/
theorem thm_knapp_cone_strong (K : KnappBoundarySystem)
    (q : ℝ) (hq : criticalExp K.n < q) :
    ∃ M : ℝ, 0 ≤ M ∧
      K.ConeLorentzBounded (knappInputExp K.n q) (ENNReal.ofReal (knappInputExp K.n q))
        q (ENNReal.ofReal q) M := by
  have h_alg := section8_knapp_and_tvv_algebra K.n K.hn q hq
  obtain ⟨M, _, hpatch⟩ := thm_knapp_patch_strong K q hq
  exact K.h_nicola_slicing q M hq h_alg.2.1 h_alg.2.2.2.2.2.2.2.2.1
    h_alg.2.2.2.2.2.2.2.2.2 hpatch

/-- Theorem 8.1(c): Sufficiency of the Lorentz index condition `1 ≤ u ≤ w ≤ ∞` for both the
positively curved hypersurface patch and the entire homogeneous cone on the finite Knapp line. -/
theorem thm_knapp_lorentz_sufficient (K : KnappBoundarySystem)
    (q : ℝ) (hq : criticalExp K.n < q)
    (u w : ENNReal) (hu : 1 ≤ u) (huw : u ≤ w) :
    (∃ M_p : ℝ, 0 ≤ M_p ∧ K.PatchLorentzBounded (knappInputExp K.n q) u q w M_p) ∧
    (∃ M_c : ℝ, 0 ≤ M_c ∧ K.ConeLorentzBounded (knappInputExp K.n q) u q w M_c) := by
  constructor
  · obtain ⟨M, _, hdiag⟩ := patch_lorentz_diag K q hq u hu
    exact K.h_lorentz_mono_patch (knappInputExp K.n q) q M u w hu huw hdiag
  · let q₁ : ℝ := (criticalExp K.n + q) / 2
    let q₂ : ℝ := q + 1
    have hq₁ : criticalExp K.n < q₁ := by dsimp only [q₁]; linarith
    have hq₁q : q₁ < q := by dsimp only [q₁]; linarith
    have hqq₂ : q < q₂ := by dsimp only [q₂]; linarith
    have hq₂ : criticalExp K.n < q₂ := lt_trans hq hqq₂
    obtain ⟨M₁, _, hcone₁⟩ := thm_knapp_cone_strong K q₁ hq₁
    obtain ⟨M₂, _, hcone₂⟩ := thm_knapp_cone_strong K q₂ hq₂
    obtain ⟨M, _, hdiag⟩ := K.h_real_interp_cone q q₁ q₂ M₁ M₂ hq₁ hq₁q hqq₂ hcone₁ hcone₂ u hu
    exact K.h_lorentz_mono_cone (knappInputExp K.n q) q M u w hu huw hdiag

/-- Theorem 8.1(d): Necessity of the Lorentz index condition `u ≤ w` when the patch has
nonempty relative interior, for both the hypersurface patch and the entire homogeneous cone. -/
theorem thm_knapp_lorentz_necessary (K : KnappBoundarySystem)
    (hint : K.hasNonemptyInterior)
    (q : ℝ) (hq : criticalExp K.n < q)
    (u w : ENNReal) (hu : 1 ≤ u) (hw : 1 ≤ w)
    (M : ℝ) (hM : 0 ≤ M) :
    (K.PatchLorentzBounded (knappInputExp K.n q) u q w M → u ≤ w) ∧
    (K.ConeLorentzBounded (knappInputExp K.n q) u q w M → u ≤ w) := by
  have h_alg := section8_knapp_and_tvv_algebra K.n K.hn q hq
  have h_da' := h_alg.2.2.2.1
  constructor
  · intro hbound
    obtain ⟨c₁, c₂, hc₁, hc₂, hJ⟩ :=
      K.h_knapp_test_family_patch hint q M u w hq hu hw h_da' hbound
    exact section8_lorentz_index_necessity_core u w hu hw M c₁ c₂ hM hc₁ hc₂ hJ
  · intro hbound
    obtain ⟨c₁, c₂, hc₁, hc₂, hJ⟩ :=
      K.h_knapp_test_family_cone hint q M u w hq hu hw h_da' hbound
    exact section8_lorentz_index_necessity_core u w hu hw M c₁ c₂ hM hc₁ hc₂ hJ

end ReverseSquareKnapp.Proofs
