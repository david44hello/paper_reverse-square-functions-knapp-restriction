-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Potential
public import ReverseSquareKnapp.Energy.Torus
public import ReverseSquareKnapp.Energy.Middle.Tail

/-! # The comparison (6.1) of the coherent with the diagonal energy at a fixed radius -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

namespace Setup

variable {d : ℕ}

/-- The coherent setup: the sum of all coefficient functions, amplitude one. -/
def coherent (S : Setup d) : Setup d :=
  { S with M := 1, c := fun _ ξ => ∑ j, S.c j ξ, K := 1 }

/-- The diagonal setup with amplitude `K`. -/
def diagonal (S : Setup d) (K : ℝ) : Setup d := { S with K := K }

/-- The coefficient functions belong to caps of radius `C₀ h^{1/2-η}` about `c √h`-separated slopes
`y`. -/
structure IsCapFamily (S : Setup d) (c C₀ η : ℝ) (y : Fin S.M → Space d) : Prop where
  separated : ∀ i j, i ≠ j → c * √S.h ≤ ‖y i - y j‖
  cap : ∀ j ξ, S.c j ξ ≠ 0 → ‖slope ξ - y j‖ ≤ C₀ * S.h ^ (1 / 2 - η)

/-- The averaged coherent density: near caps by Cauchy-Schwarz, far caps as a tail. -/
theorem coherent_avgDensity_le (hd : 1 ≤ d) {P : Params} (hP : P.Valid) {S : Setup d} {h₀ : ℝ}
    (hh₀ : h₀ ≤ 1) (hS : S.Meets P h₀) (x : Slot (d + 2)) (s : Finset (Fin S.M)) {t V : ℝ}
    (ht : 0 ≤ t) (hV : (avgMeasure d S.h S.ρ).real univ ≤ V)
    (hfar : ∀ j ∉ s, ∀ ξ ∈ S.Λ, S.c j ξ ≠ 0 →
      |gaussWeight S.f ‖tauOf x‖ (slopeVar x) ξ| ≤ t) :
    S.coherent.avgDensity x ≤ 2 * s.card * S.avgDensity x +
      2 * (t * ∑ j, ∑ ξ ∈ S.Λ, ‖S.c j ξ‖) ^ 2 * V := by
  have hh1 : S.h < 1 := hS.h_lt.trans_le hh₀
  have hρ : 0 < S.ρ := hS.ρ_eq ▸ hP.ρ_pos
  have hρ' : S.ρ < 1 / 4 := hS.ρ_eq ▸ hP.ρ_lt
  have := isFiniteMeasure_avgMeasure hd hρ hρ' hS.h_pos hh1
  have hi := integrable_modeSum hd hρ hρ' hS.h_pos hh1 S.f S.Λ S.c x
  have hi1 := integrable_modeSum hd hρ hρ' hS.h_pos hh1 S.f S.Λ (M := 1)
    (fun _ ξ => ∑ j, S.c j ξ) x
  set E : ℝ := 2 * (t * ∑ j, ∑ ξ ∈ S.Λ, ‖S.c j ξ‖) ^ 2 with hE
  calc S.coherent.avgDensity x
      = ∫ q, ∑ _j : Fin 1, ‖∑ ξ ∈ S.Λ, modeB S.f (twist q fun ξ => ∑ j, S.c j ξ) x ξ‖ ^ 2
          ∂(avgMeasure d S.h S.ρ) := rfl
    _ ≤ ∫ q, (2 * s.card * ∑ j, ‖∑ ξ ∈ S.Λ, modeB S.f (twist q (S.c j)) x ξ‖ ^ 2 + E)
          ∂(avgMeasure d S.h S.ρ) := by
        refine integral_mono hi1 ((hi.const_mul _).add (integrable_const E)) fun q => ?_
        simp only [Finset.univ_unique, Finset.sum_singleton]
        exact coherent_sum_le S x q s ht hfar
    _ = 2 * s.card * S.avgDensity x + (avgMeasure d S.h S.ρ).real univ * E := by
        rw [integral_add (hi.const_mul _) (integrable_const E), integral_const_mul,
          integral_const, smul_eq_mul]
        rfl
    _ ≤ 2 * s.card * S.avgDensity x + E * V := by
        rw [mul_comm _ E]
        gcongr

theorem cut_mem (S : Setup d) (x : Slot (d + 2)) : 0 ≤ S.cut x ∧ S.cut x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Distance of the center of a cap to the slopes of its frequencies. -/
theorem IsCapFamily.norm_sub_le {S : Setup d} {c C₀ η : ℝ} {y : Fin S.M → Space d}
    (hy : S.IsCapFamily c C₀ η y) (hh : 0 < S.h) {j : Fin S.M} {ξ : Space (d + 1)}
    (h0 : S.c j ξ ≠ 0) : ‖y j - slope ξ‖ ≤ |C₀| * (√S.h * S.h ^ (-η)) := by
  have hhalf : S.h ^ (1 / 2 - η) = √S.h * S.h ^ (-η) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hh, sub_eq_add_neg]
  rw [norm_sub_rev, ← hhalf]
  refine (hy.cap j ξ h0).trans ?_
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hh.le _)

/-- The sum of the absolute values of all coefficients. -/
theorem exists_coeff_sum (hd : 1 ≤ d) {P : Params} (hP : P.Valid) {c C₀ η : ℝ} (hc : 0 < c)
    (hη : 0 < η) (hη' : η < 1 / 8) : ∃ C : ℝ, 0 < C ∧ ∀ S : Setup d, S.Meets P 1 →
      ∀ y, S.IsCapFamily c C₀ η y →
        ∑ j, ∑ ξ ∈ S.Λ, ‖S.c j ξ‖ ≤ C * S.h⁻¹ ^ (2 * (d + 1)) := by
  classical
  obtain ⟨Cc, hCc, Hc⟩ := exists_card_caps d hc hη (abs_nonneg C₀)
  obtain ⟨Cl, hCl, Hl⟩ := exists_card_freq hd hP
  refine ⟨Cl * Cc + 1, by positivity, fun S hS y hy => ?_⟩
  have hh := hS.h_pos
  have hh1 : S.h < 1 := hS.h_lt
  have hinv : 1 ≤ S.h⁻¹ := (one_le_inv₀ hh).2 hh1.le
  have hηd : S.h ^ (-(d * η)) ≤ S.h⁻¹ ^ (d + 1) := by
    rw [← Real.rpow_natCast S.h⁻¹, Real.inv_rpow hh.le, ← Real.rpow_neg hh.le]
    refine Real.rpow_le_rpow_of_exponent_ge hh hh1.le ?_
    push_cast
    have : (0 : ℝ) ≤ d := by positivity
    nlinarith
  refine (sum_norm_coeff_le S.Λ S.c (N₀ := Cc * S.h⁻¹ ^ (d + 1)) fun ξ hξ => ?_).trans ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hηd hCc.le)
    exact Hc S.h S.M y _ (slope ξ) hh hh1 hy.separated fun j hj =>
      hy.norm_sub_le hh (Finset.mem_filter.1 hj).2
  · have h1 := Hl S 1 le_rfl hS
    have h2 : S.h⁻¹ ^ (d + 1) ≤ S.h⁻¹ ^ (2 * (d + 1)) := pow_le_pow_right₀ hinv (by omega)
    calc (S.Λ.card : ℝ) * (Cc * S.h⁻¹ ^ (d + 1)) + ∑ j, ∑ ξ ∈ S.Λ, ‖S.c j ξ‖ ^ 2
        ≤ Cl * S.h⁻¹ ^ (d + 1) * (Cc * S.h⁻¹ ^ (d + 1)) + S.h⁻¹ ^ (2 * (d + 1)) := by
          gcongr
          exact hS.mass.trans h2
      _ = _ := by ring

/-- The radius of the near caps. -/
theorem near_radius_le {h s σ η : ℝ} (hh : 0 < h) (hh1 : h < 1) (hσ : 0 < σ) (hs : σ ≤ s)
    (hη : 0 < η) : √(h / s) * Real.log h⁻¹ ≤ 1 / (√σ * η) * (√h * h ^ (-η)) := by
  have hσs : 0 < √σ := Real.sqrt_pos.2 hσ
  have h1 : √(h / s) ≤ √h / √σ := by
    rw [← Real.sqrt_div hh.le]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hh.le hσ hs)
  have h2 : Real.log h⁻¹ ≤ h ^ (-η) / η := by
    rw [Real.rpow_neg hh.le, ← Real.inv_rpow hh.le]
    exact Real.log_le_rpow_div (by positivity) hη
  calc √(h / s) * Real.log h⁻¹ ≤ √h / √σ * (h ^ (-η) / η) :=
        mul_le_mul h1 h2 (Real.log_nonneg ((one_le_inv₀ hh).2 hh1.le)) (by positivity)
    _ = _ := by field_simp

/-- The real part of `W` is the gradient of `f` at a slope of the chart. -/
theorem exists_base_slope {P : Params} (hP : P.Valid) {S : Setup d} {h₀ : ℝ} (hS : S.Meets P h₀)
    {x : Slot (d + 2)} (hx : S.wall x ≤ 0) : ‖slopeVar x‖ ≤ P.w₀ ∧
      ∃ v₀, ‖v₀‖ ≤ P.r₀ / 2 ∧ ∀ j, (slopeVar x j).re = gradient S.f v₀ j := by
  have hw := hP.w₀_pos
  have hW : ‖slopeVar x‖ ≤ P.w₀ := by
    rw [wall, hS.w₀_eq] at hx
    have h2 : ‖slopeVar x‖ ^ 2 / P.w₀ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖S.qVar x‖]
    rw [div_le_one (by positivity)] at h2
    exact (abs_le_of_sq_le_sq' h2 hw.le).2
  refine ⟨hW, ?_⟩
  obtain ⟨v₀, hv₀, hv₀'⟩ := hS.chart.surjective (WithLp.toLp 2 fun j => (slopeVar x j).re) (by
    refine le_trans ((abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2) hW
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun j _ => ?_
    gcongr
    exact Complex.abs_re_le_norm _)
  exact ⟨v₀, hv₀, fun j => by rw [hv₀']⟩

/-- The caps that interact at a point: their number, and the size of the weights of the others. -/
theorem exists_near_caps (hd : 1 ≤ d) {P : Params} (hP : P.Valid) {c C₀ η σ : ℝ} (hc : 0 < c)
    (hη : 0 < η) (hσ : 0 < σ) (hσ' : σ < 1 / 4) (N : ℕ) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ →
      ∀ y, S.IsCapFamily c C₀ η y → ∀ x ∈ regionBody S.times S.wall,
      σ ≤ ‖tauOf x‖ → ‖tauOf x‖ ≤ 2 * σ → ∃ s : Finset (Fin S.M),
        (s.card : ℝ) ≤ C * S.h ^ (-(d * η)) ∧ ∀ j ∉ s, ∀ ξ ∈ S.Λ, S.c j ξ ≠ 0 →
          |gaussWeight S.f ‖tauOf x‖ (slopeVar x) ξ| ≤ S.h ^ N := by
  classical
  have hσs : 0 < √σ := Real.sqrt_pos.2 hσ
  obtain ⟨Cc, hCc, Hc⟩ := exists_card_caps d hc hη (A₀ := |C₀| + 1 / (√σ * η)) (by positivity)
  obtain ⟨h₁, h10, h11, H1⟩ := exists_gauss_tail hd hP N
  obtain ⟨h₃, h30, h31, H3⟩ := exists_rpow_lt_final (e := P.ε) (t := P.r₀ / (P.Cv + 1)) hP.ε_pos
    (div_pos hP.r₀_pos (by linarith [hP.Cv_nonneg]))
  refine ⟨Cc, min h₁ h₃, hCc, lt_min h10 h30, (min_le_left _ _).trans_lt h11,
    fun S hS y hy x hx hs1 hs2 => ?_⟩
  have hlt1 : S.h < h₁ := hS.h_lt.trans_le (min_le_left _ _)
  have hlt3 : S.h < h₃ := hS.h_lt.trans_le (min_le_right _ _)
  have hh := hS.h_pos
  have hh1 : S.h < 1 := hlt1.trans h11
  have hτ : 0 < ‖tauOf x‖ := hσ.trans_le hs1
  obtain ⟨hW, v₀, hv₀, hv₀'⟩ := exists_base_slope hP hS hx.2
  refine ⟨Finset.univ.filter fun j => ∃ ξ ∈ S.Λ, S.c j ξ ≠ 0 ∧
    ‖slope ξ - v₀‖ ≤ √(S.h / ‖tauOf x‖) * Real.log S.h⁻¹, ?_, fun j hj ξ hξ h0 => ?_⟩
  · refine Hc S.h S.M y _ v₀ hh hh1 hy.separated fun j hj => ?_
    obtain ⟨ξ, -, h0, h1⟩ := (Finset.mem_filter.1 hj).2
    calc ‖y j - v₀‖ ≤ ‖y j - slope ξ‖ + ‖slope ξ - v₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ |C₀| * (√S.h * S.h ^ (-η)) + 1 / (√σ * η) * (√S.h * S.h ^ (-η)) :=
          add_le_add (hy.norm_sub_le hh h0) (h1.trans (near_radius_le hh hh1 hσ hs1 hη))
      _ = _ := by ring
  · have h1 : √(S.h / ‖tauOf x‖) * Real.log S.h⁻¹ < ‖slope ξ - v₀‖ := by
      by_contra h2
      push Not at h2
      exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, ξ, hξ, h0, h2⟩)
    have hbs : S.h ^ (1 - P.ε) ≤ ‖tauOf x‖ := by
      have h1 : S.b < axisDist (timePart x) := hx.1.1
      have h2 : axisDist (timePart x) = ‖tauOf x‖ := by
        rw [← norm_tauOf_joinSlot (timePart x) (fiberPart x), joinSlot_parts]
      rw [h2, b, hS.ε_eq] at h1
      exact h1.le
    obtain ⟨h3, h4⟩ := hS.height_mem ξ hξ
    have h5 : 0 ≤ height ξ := by
      by_contra h6
      push Not at h6
      nlinarith [hP.κ₁_pos]
    rw [abs_of_nonneg (gaussWeight_nonneg_middle S.f hτ.le _ h5)]
    refine H1 S.f S.L hS.chart S.h ‖tauOf x‖ (slopeVar x) v₀ ξ hh hlt1 hbs (by linarith) hW hv₀
      hv₀' h3 h4 ?_ (Or.inl h1)
    refine (hS.slope_le ξ hξ).trans ?_
    have h6 := (H3 S.h hh hlt3).le
    have h7 := hP.Cv_nonneg
    have h8 : 0 < S.h ^ P.ε := Real.rpow_pos_of_pos hh _
    rw [le_div_iff₀ (by linarith)] at h6
    nlinarith

/-- The tail is smaller than the lower bound of the density. -/
theorem tail_arith {n : ℕ} (hn : 1 ≤ n) {h A V Q T : ℝ} (hh : 0 < h) (hh1 : h < 1) (hA : 0 ≤ A)
    (hV : 0 ≤ V) (hQ : 4 * A ^ 2 * V ≤ Q) (hhQ : Q * h ≤ 1) (hT0 : 0 ≤ T)
    (hT : T ≤ A * h⁻¹ ^ (2 * n)) : 2 * (h ^ (28 * n) * T) ^ 2 * V ≤ 1 / 2 * h ^ (51 * n) := by
  have h1 : h ^ (28 * n) * T ≤ A * h ^ (26 * n) := by
    calc _ ≤ h ^ (28 * n) * (A * h⁻¹ ^ (2 * n)) := mul_le_mul_of_nonneg_left hT (by positivity)
      _ = _ := by
          have h2 : 28 * n = 26 * n + 2 * n := by ring
          rw [h2, pow_add, inv_pow]
          field_simp
  have h4 : h ^ n ≤ h := pow_le_of_le_one hh.le hh1.le (by omega)
  have hQ0 : 0 ≤ Q := le_trans (by positivity) hQ
  calc 2 * (h ^ (28 * n) * T) ^ 2 * V ≤ 2 * (A * h ^ (26 * n)) ^ 2 * V := by gcongr
    _ = 1 / 2 * (4 * A ^ 2 * V * h ^ n) * h ^ (51 * n) := by ring
    _ ≤ 1 / 2 * 1 * h ^ (51 * n) := by
        gcongr
        exact (mul_le_mul hQ h4 (by positivity) hQ0).trans hhQ
    _ = _ := by ring

/-- The comparison of the two densities at a point, from the comparison of the averages. -/
theorem density_arith {K cut ac ad reg s E : ℝ} (hcut0 : 0 ≤ cut) (hcut1 : cut ≤ 1) (had : 0 ≤ ad)
    (hreg : 0 ≤ reg) (hE0 : 0 ≤ E) (hK1 : 2 * s ≤ K / 2) (hK2 : 1 ≤ K / 2)
    (hac : ac ≤ 2 * s * ad + E) (hE : E ≤ 1 / 2 * (K * (cut * ad + reg))) :
    1 * (cut * ac + reg) ≤ K * (cut * ad + reg) := by
  have h1 : cut * ac ≤ K / 2 * (cut * ad) + E := by
    calc cut * ac ≤ cut * (2 * s * ad + E) := mul_le_mul_of_nonneg_left hac hcut0
      _ = 2 * s * (cut * ad) + cut * E := by ring
      _ ≤ K / 2 * (cut * ad) + 1 * E :=
          add_le_add (mul_le_mul_of_nonneg_right hK1 (mul_nonneg hcut0 had))
            (mul_le_mul_of_nonneg_right hcut1 hE0)
      _ = _ := by ring
  have h2 := mul_le_mul_of_nonneg_right hK2 hreg
  linarith

/-- The density of the diagonal current with a large amplitude dominates the coherent density. -/
theorem exists_density_compare (hd : 1 ≤ d) {P : Params} (hP : P.Valid) {c C₀ η σ : ℝ} (hc : 0 < c)
    (hη : 0 < η) (hη' : η < 1 / 8) (hσ : 0 < σ) (hσ' : σ < 1 / 4) :
    ∃ C h₀ : ℝ, 1 ≤ C ∧ 0 < h₀ ∧ h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ →
      C * S.h ^ (-(d * η)) ≤ S.K → ∀ y, S.IsCapFamily c C₀ η y → ∀ x,
      x ∈ regionBody S.times S.wall → σ ≤ ‖tauOf x‖ → ‖tauOf x‖ ≤ 2 * σ →
        S.coherent.density x ≤ S.density x := by
  obtain ⟨Cc, h₁, hCc, h10, h11, H1⟩ :=
    exists_near_caps hd hP hc (C₀ := C₀) hη hσ hσ' (28 * (d + 1))
  obtain ⟨A, hA, HA⟩ := exists_coeff_sum hd hP hc (C₀ := C₀) hη hη'
  obtain ⟨Cν, Hν⟩ := exists_avgMeasure_le hd hP.ρ_pos hP.ρ_lt
  obtain ⟨h₂, h20, h21, H2⟩ := exists_density_bounds hd hP
  have hQ0 : 0 < 4 * A ^ 2 * (Cν : ℝ) + 1 := by positivity
  refine ⟨4 * Cc + 2, min (min h₁ h₂) (4 * A ^ 2 * (Cν : ℝ) + 1)⁻¹, by linarith,
    lt_min (lt_min h10 h20) (by positivity),
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt h11,
    fun S hS hK y hy x hx hs1 hs2 => ?_⟩
  have hlt1 : S.h < h₁ := hS.h_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hlt2 : S.h < h₂ := hS.h_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hlt4 := hS.h_lt.trans_le (min_le_right _ _)
  have hh := hS.h_pos
  have hh1 : S.h < 1 := hlt1.trans h11
  have hS1 : S.Meets P 1 := { hS with h_lt := hh1 }
  have hxd : x ∈ domain P := body_subset hP hS hx
  obtain ⟨s, hcard, hfar⟩ := H1 S { hS with h_lt := hlt1 } y hy x hx hs1 hs2
  have hV : (avgMeasure d S.h S.ρ).real univ ≤ Cν := by
    have h1 := (Hν S.h hh hh1).1
    rw [← hS.ρ_eq] at h1
    exact ENNReal.toReal_le_coe_of_le_coe h1
  have havg := coherent_avgDensity_le hd hP le_rfl hS1 x s (pow_nonneg hh.le _) hV hfar
  have hlow := (H2 S { hS with h_lt := hlt2 } x hx).1
  have htail := tail_arith (n := d + 1) (by omega) hh hh1 hA.le Cν.coe_nonneg
    (le_add_of_nonneg_right one_pos.le)
    ((mul_le_mul_of_nonneg_left hlt4.le hQ0.le).trans (mul_inv_cancel₀ hQ0.ne').le)
    (by positivity) (HA S hS1 y hy)
  have hpd : 1 ≤ S.h ^ (-(d * η)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh1.le (by
      have : (0 : ℝ) ≤ d * η := by positivity
      linarith)
  obtain ⟨hcut0, hcut1⟩ := S.cut_mem x
  exact density_arith hcut0 hcut1 ((current_basic hd hP le_rfl hS1).2.2.2.2 x hxd).2.2.2
    (mul_nonneg (pow_nonneg hh.le _) (null_line hP hS hxd).2.2.2.2.2.2.1.mooreDet_pos.le)
    (by positivity) (by nlinarith) (by nlinarith) havg (htail.trans
      (mul_le_mul_of_nonneg_left hlow (by norm_num : (0 : ℝ) ≤ 1 / 2)))

/-- (6.1). The diagonal current is multiplied by `K = C h^{-dη}`, an upper bound for the number of caps that
interact, so that its density dominates the coherent density. -/
theorem exists_middle (hd : 1 ≤ d) {P : Params} (hP : P.Valid) {c C₀ η σ : ℝ} (hc : 0 < c)
    (hη : 0 < η) (hη' : η < 1 / 8) (hσ : 0 < σ) (hσ' : σ < 1 / 4) :
    ∃ C h₀ : ℝ, 1 ≤ C ∧ 0 < h₀ ∧ h₀ < 1 ∧ ∀ S : Setup d,
      S.coherent.Meets P h₀ → (S.diagonal (C * S.h ^ (-(d * η)))).Meets P h₀ →
      ∀ y, S.IsCapFamily c C₀ η y → ∀ u₁ u₂, S.coherent.IsPotential P u₁ →
      (S.diagonal (C * S.h ^ (-(d * η)))).IsPotential P u₂ → ∀ z ∈ driftBand σ,
        S.coherent.energy u₁ z ≤ 3 * (S.diagonal (C * S.h ^ (-(d * η)))).energy u₂ z := by
  obtain ⟨C, h₁, hC, h10, h11, H1⟩ := exists_density_compare hd hP hc (C₀ := C₀) hη hη' hσ hσ'
  obtain ⟨V, h₂, -, h20, h21, H2⟩ := exists_solution hd hP
  obtain ⟨h₃, h30, h31, H3⟩ := exists_energy_depth hd hP
  obtain ⟨h₄, h40, h41, H4⟩ := exists_rpow_lt_final (e := 1 - P.ε) (t := σ)
    (by linarith [hP.ε_lt]) hσ
  refine ⟨C, min (min h₁ h₂) (min h₃ h₄), hC, lt_min (lt_min h10 h20) (lt_min h30 h40),
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt h11,
    fun S hSc hSd y hy u₁ u₂ hu₁ hu₂ z hz => ?_⟩
  set S' := S.diagonal (C * S.h ^ (-(d * η))) with hS'
  have hl1 : min (min h₁ h₂) (min h₃ h₄) ≤ h₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hl2 : min (min h₁ h₂) (min h₃ h₄) ≤ h₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hl3 : min (min h₁ h₂) (min h₃ h₄) ≤ h₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hl4 : min (min h₁ h₂) (min h₃ h₄) ≤ h₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hh := hSd.h_pos
  have hbσ : S'.b < σ := by
    rw [b, hSd.ε_eq]
    exact H4 S'.h hh (hSd.h_lt.trans_le hl4)
  have hzt : z ∈ S'.times := ⟨hbσ.trans_le hz.2.1, by linarith [hz.2.2]⟩
  have hztc : z ∈ S.coherent.times := hzt
  obtain ⟨D₁, -, hreg₁, hw₁, hsol₁⟩ := H2 S.coherent { hSc with h_lt := hSc.h_lt.trans_le hl2 } u₁ hu₁
  obtain ⟨D₂, -, hreg₂, hw₂, hsol₂⟩ := H2 S' { hSd with h_lt := hSd.h_lt.trans_le hl2 } u₂ hu₂
  have hcmp : S.coherent.depth u₁ z ≤ S'.depth u₂ z := by
    refine regionDepth_mono (n := d + 1) (by omega) hreg₁ hreg₂ hw₁ hw₂ hsol₁ hsol₂
      (fun x hx => (null_line hP hSd (body_subset hP hSd hx)).2.2.2.2.2.2.1) hztc fun Y hY => ?_
    refine H1 S' { hSd with h_lt := hSd.h_lt.trans_le hl1 } le_rfl y ⟨hy.separated, hy.cap⟩ _
      ⟨?_, hY⟩ ?_ ?_
    · rw [timePart_joinSlot]
      exact hzt
    · rw [norm_tauOf_joinSlot]
      exact hz.2.1
    · rw [norm_tauOf_joinSlot]
      exact hz.2.2
  calc S.coherent.energy u₁ z ≤ S.coherent.depth u₁ z :=
        (H3 S.coherent { hSc with h_lt := hSc.h_lt.trans_le hl3 } u₁ hu₁ z hztc).1
    _ ≤ S'.depth u₂ z := hcmp
    _ ≤ 3 * S'.energy u₂ z :=
        (H3 S' { hSd with h_lt := hSd.h_lt.trans_le hl3 } u₂ hu₂ z hzt).2

end Setup

end ReverseSquareKnapp
