-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Defs.Core
public import ReverseSquareKnapp.Defs.PaperInterfaces
public import ReverseSquareKnapp.Proofs.Section5Energy
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

namespace ReverseSquareKnapp.Proofs

open Filter

/-! ### Section 7: Legendre Remainder, Plate Maximal Bootstrap, Transfer & Theorem 1.1 -/

private lemma pow_div_factorial_eventually_le_one (D : ℝ) (hD : 0 < D) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → D ^ k / (Nat.factorial k : ℝ) ≤ 1 := by
  let N : ℕ := Nat.ceil (2 * D) + 1
  have hN_ge : 2 * D ≤ (N : ℝ) := by
    have h1 : 2 * D ≤ (Nat.ceil (2 * D) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * D) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ _
    linarith
  have hstep : ∀ r : ℕ,
      D ^ (N + r) / (Nat.factorial (N + r) : ℝ) ≤
        (D ^ N / (Nat.factorial N : ℝ)) * (1 / 2 : ℝ) ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
        have hfact_succ : (Nat.factorial (N + (r + 1)) : ℝ) =
            ((N + r + 1 : ℕ) : ℝ) * (Nat.factorial (N + r) : ℝ) := by
          have : N + (r + 1) = (N + r) + 1 := by omega
          rw [this, Nat.factorial_succ]
          push_cast; ring
        have hden_ge : 2 * D ≤ ((N + r + 1 : ℕ) : ℝ) := by
          have : (N : ℝ) ≤ ((N + r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + r + 1)
          linarith
        have hden_pos : (0 : ℝ) < ((N + r + 1 : ℕ) : ℝ) := by linarith
        have hratio : D / ((N + r + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hden_pos (by norm_num)]
          linarith
        have hrew : D ^ (N + (r + 1)) / (Nat.factorial (N + (r + 1)) : ℝ) =
            (D / ((N + r + 1 : ℕ) : ℝ)) * (D ^ (N + r) / (Nat.factorial (N + r) : ℝ)) := by
          rw [hfact_succ, show N + (r + 1) = (N + r) + 1 by omega, pow_succ]
          field_simp [hden_pos.ne', (Nat.cast_pos.mpr (Nat.factorial_pos (N + r))).ne']
        rw [hrew, pow_succ (1 / 2 : ℝ) r]
        have hnn1 : 0 ≤ D ^ (N + r) / (Nat.factorial (N + r) : ℝ) := by positivity
        have h1 : (D / ((N + r + 1 : ℕ) : ℝ)) * (D ^ (N + r) / (Nat.factorial (N + r) : ℝ)) ≤
            (1 / 2 : ℝ) * ((D ^ N / (Nat.factorial N : ℝ)) * (1 / 2 : ℝ) ^ r) :=
          mul_le_mul hratio ih hnn1 (by norm_num)
        linarith
  let R : ℕ := Nat.ceil (D ^ N / (Nat.factorial N : ℝ)) + 1
  refine ⟨N + R, fun k hk => ?_⟩
  let r : ℕ := k - N
  have hr_ge : R ≤ r := by omega
  have hk_eq : k = N + r := by omega
  rw [hk_eq]
  have h1 := hstep r
  have h2r_ge : D ^ N / (Nat.factorial N : ℝ) ≤ (2 : ℝ) ^ r := by
    have hR : D ^ N / (Nat.factorial N : ℝ) ≤ (R : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
    have hRr : (R : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
    have hr2 : (r : ℝ) ≤ (2 : ℝ) ^ r := by
      have : r ≤ 2 ^ r := Nat.le_of_lt Nat.lt_two_pow_self
      exact_mod_cast this
    linarith
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hprod : (D ^ N / (Nat.factorial N : ℝ)) * (1 / 2 : ℝ) ^ r ≤ 1 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one h2r_pos]
    exact h2r_ge
  exact le_trans h1 hprod

lemma legendre_remainder_super_poly (C₀ : ℝ) (J : ℕ) (A : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C_A h₀ : ℝ, 0 < C_A ∧ 0 < h₀ ∧ h₀ < 1 / 2 ∧
      ∀ (h : ℝ) (j : ℕ), 0 < h → h ≤ h₀ → j ≤ J →
        legendreRemainderBound C₀ (Nat.ceil (Real.log (1 / h))) j ≤ C_A * h ^ A := by
  let B : ℝ := 2 * C₀ + 2
  have hB_pos : 0 < B := by dsimp [B]; linarith
  let A' : ℝ := max A 0
  have hA'_nn : 0 ≤ A' := le_max_right _ _
  have hA_le_A' : A ≤ A' := le_max_left _ _
  let D : ℝ := 4 * B * Real.exp A'
  obtain ⟨k₀, hk₀⟩ := pow_div_factorial_eventually_le_one D (by positivity)
  let K_pre : ℝ := ((J + 2 : ℝ) ^ 2) * (B * Real.exp A') ^ (J + 1)
  have hKpre_pos : 0 < K_pre := by positivity
  let h₀ : ℝ := min (1 / 4) (Real.exp (-((k₀ + J + 2 : ℕ) : ℝ)))
  have hh₀_pos : 0 < h₀ := lt_min (by norm_num) (Real.exp_pos _)
  have hh₀_lt : h₀ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨K_pre, h₀, hKpre_pos, hh₀_pos, hh₀_lt, ?_⟩
  intro h j hh0 hhh0 hj
  set m : ℕ := Nat.ceil (Real.log (1 / h))
  have hh_lt1 : h < 1 := lt_of_le_of_lt hhh0 (lt_trans hh₀_lt (by norm_num))
  have hm_ge : k₀ + J + 2 ≤ m := by
    have hh_exp : h ≤ Real.exp (-((k₀ + J + 2 : ℕ) : ℝ)) := le_trans hhh0 (min_le_right _ _)
    have h1h : Real.exp ((k₀ + J + 2 : ℕ) : ℝ) ≤ 1 / h := by
      rw [le_div_iff₀ hh0]
      calc Real.exp ((k₀ + J + 2 : ℕ) : ℝ) * h
          ≤ Real.exp ((k₀ + J + 2 : ℕ) : ℝ) * Real.exp (-((k₀ + J + 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hh_exp (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hlog : ((k₀ + J + 2 : ℕ) : ℝ) ≤ Real.log (1 / h) := by
      calc ((k₀ + J + 2 : ℕ) : ℝ) = Real.log (Real.exp ((k₀ + J + 2 : ℕ) : ℝ)) :=
            (Real.log_exp _).symm
        _ ≤ Real.log (1 / h) := Real.log_le_log (Real.exp_pos _) h1h
    exact_mod_cast (le_trans hlog (Nat.le_ceil _))
  set k : ℕ := m - J + 1
  have hk_ge : k₀ ≤ k := by omega
  have hm_eq : m + 1 = k + J := by omega
  have hfact_le : Nat.factorial k ≤ Nat.factorial (m - j + 1) :=
    Nat.factorial_le (by omega)
  have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
  have h_hA : Real.exp (-(A' * (m : ℝ))) ≤ h ^ A := by
    have hlog_le : Real.log (1 / h) ≤ (m : ℝ) := Nat.le_ceil _
    have hh_ge_exp : Real.exp (-(m : ℝ)) ≤ h := by
      have h1 : 1 / h ≤ Real.exp (m : ℝ) := by
        rw [← Real.exp_log (one_div_pos.mpr hh0)]
        exact Real.exp_le_exp.mpr hlog_le
      rw [div_le_iff₀ hh0] at h1
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(m : ℝ))).le
      have hcancel : Real.exp (-(m : ℝ)) * (Real.exp (m : ℝ) * h) = h := by
        rw [← mul_assoc, ← Real.exp_add]; simp
      linarith
    have h1 : h ^ A' ≤ h ^ A := Real.rpow_le_rpow_of_exponent_ge hh0 hh_lt1.le hA_le_A'
    have h2 : (Real.exp (-(m : ℝ))) ^ A' ≤ h ^ A' :=
      Real.rpow_le_rpow (Real.exp_pos _).le hh_ge_exp hA'_nn
    have h3 : (Real.exp (-(m : ℝ))) ^ A' = Real.exp (-(A' * (m : ℝ))) := by
      rw [← Real.exp_mul]; congr 1; ring
    linarith
  have hm_sq : ((m + 1 : ℝ) ^ 2) ≤ ((J + 2 : ℝ) ^ 2) * (4 : ℝ) ^ k := by
    have h1 : (m + 1 : ℝ) ≤ (J + 2 : ℝ) * (2 : ℝ) ^ k := by
      have hm_nat : m + 1 ≤ (J + 2) * 2 ^ k := by
        have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
        have h2k_ge1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have : k + J ≤ (J + 2) * 2 ^ k := by nlinarith
        omega
      exact_mod_cast hm_nat
    have hsq : (m + 1 : ℝ) ^ 2 ≤ ((J + 2 : ℝ) * (2 : ℝ) ^ k) ^ 2 := by
      have hpos1 : (0 : ℝ) ≤ (m + 1 : ℝ) := by positivity
      have hpos2 : (0 : ℝ) ≤ (J + 2 : ℝ) * (2 : ℝ) ^ k := by positivity
      nlinarith
    calc (m + 1 : ℝ) ^ 2 ≤ ((J + 2 : ℝ) * (2 : ℝ) ^ k) ^ 2 := hsq
      _ = ((J + 2 : ℝ) ^ 2) * ((2 : ℝ) ^ 2) ^ k := by
          rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      _ = ((J + 2 : ℝ) ^ 2) * (4 : ℝ) ^ k := by norm_num
  have hDk : D ^ k / (Nat.factorial k : ℝ) ≤ 1 := hk₀ k hk_ge
  have hexp_split : Real.exp (A' * (m : ℝ)) ≤ (Real.exp A') ^ (k + J) := by
    have h_m_le : (m : ℝ) ≤ ((k + J : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ k + J)
    calc Real.exp (A' * (m : ℝ))
        ≤ Real.exp (A' * ((k + J : ℕ) : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h_m_le hA'_nn)
      _ = Real.exp (((k + J : ℕ) : ℝ) * A') := by congr 1; ring
      _ = (Real.exp A') ^ (k + J) := Real.exp_nat_mul A' (k + J)
  unfold legendreRemainderBound
  change ((m + 1 : ℝ) ^ 2) * B ^ (m + 1) / (Nat.factorial (m - j + 1) : ℝ) ≤ K_pre * h ^ A
  have h_step1 :
      ((m + 1 : ℝ) ^ 2) * B ^ (m + 1) / (Nat.factorial (m - j + 1) : ℝ) ≤
        ((m + 1 : ℝ) ^ 2) * B ^ (k + J) / (Nat.factorial k : ℝ) := by
    rw [hm_eq]
    exact div_le_div_of_nonneg_left (by positivity) hfact_pos (by exact_mod_cast hfact_le)
  have h_step2 :
      ((m + 1 : ℝ) ^ 2) * B ^ (k + J) / (Nat.factorial k : ℝ) * Real.exp (A' * (m : ℝ)) ≤
        K_pre := by
    have hA :
        ((m + 1 : ℝ) ^ 2) * B ^ (k + J) * Real.exp (A' * (m : ℝ)) ≤
          (((J + 2 : ℝ) ^ 2) * (4 : ℝ) ^ k) * B ^ (k + J) * (Real.exp A') ^ (k + J) := by
      have h1 := mul_le_mul_of_nonneg_right hm_sq (pow_nonneg hB_pos.le (k + J))
      exact mul_le_mul h1 hexp_split (Real.exp_pos _).le (by positivity)
    have hB_rew :
        (((J + 2 : ℝ) ^ 2) * (4 : ℝ) ^ k) * B ^ (k + J) * (Real.exp A') ^ (k + J) =
          (((J + 2 : ℝ) ^ 2) * (B * Real.exp A') ^ J) * D ^ k := by
      dsimp [D]
      rw [pow_add B k J, pow_add (Real.exp A') k J, mul_pow, mul_pow, mul_pow]
      ring
    have hJ_le : ((J + 2 : ℝ) ^ 2) * (B * Real.exp A') ^ J ≤ K_pre := by
      dsimp [K_pre]
      have hBE1 : 1 ≤ B * Real.exp A' := by
        have h1 : 1 ≤ Real.exp A' := Real.one_le_exp hA'_nn
        dsimp [B]; nlinarith
      have hpow : (B * Real.exp A') ^ J ≤ (B * Real.exp A') ^ (J + 1) := by
        rw [pow_succ]
        nlinarith [pow_nonneg (by linarith : 0 ≤ B * Real.exp A') J]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    calc ((m + 1 : ℝ) ^ 2) * B ^ (k + J) / (Nat.factorial k : ℝ) * Real.exp (A' * (m : ℝ))
        = ((m + 1 : ℝ) ^ 2) * B ^ (k + J) * Real.exp (A' * (m : ℝ)) / (Nat.factorial k : ℝ) := by ring
      _ ≤ ((((J + 2 : ℝ) ^ 2) * (4 : ℝ) ^ k) * B ^ (k + J) * (Real.exp A') ^ (k + J)) /
            (Nat.factorial k : ℝ) := div_le_div_of_nonneg_right hA hfact_pos.le
      _ = (((J + 2 : ℝ) ^ 2) * (B * Real.exp A') ^ J) * (D ^ k / (Nat.factorial k : ℝ)) := by
            rw [hB_rew]; ring
      _ ≤ (((J + 2 : ℝ) ^ 2) * (B * Real.exp A') ^ J) * 1 :=
            mul_le_mul_of_nonneg_left hDk (by positivity)
      _ = ((J + 2 : ℝ) ^ 2) * (B * Real.exp A') ^ J := mul_one _
      _ ≤ K_pre := hJ_le
  have h_step3 :
      ((m + 1 : ℝ) ^ 2) * B ^ (k + J) / (Nat.factorial k : ℝ) ≤
        K_pre * Real.exp (-(A' * (m : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_right h_step2 (Real.exp_pos (-(A' * (m : ℝ)))).le
    have hcancel : Real.exp (A' * (m : ℝ)) * Real.exp (-(A' * (m : ℝ))) = 1 := by
      rw [← Real.exp_add]; simp
    have hrew : ((m + 1 : ℝ) ^ 2) * B ^ (k + J) / (Nat.factorial k : ℝ) *
        Real.exp (A' * (m : ℝ)) * Real.exp (-(A' * (m : ℝ))) =
        ((m + 1 : ℝ) ^ 2) * B ^ (k + J) / (Nat.factorial k : ℝ) := by
      rw [mul_assoc, hcancel, mul_one]
    linarith
  exact le_trans h_step1 (le_trans h_step3 (mul_le_mul_of_nonneg_left h_hA hKpre_pos.le))

lemma plate_maximal_bootstrap (B C δ : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsq : B ^ 2 ≤ C * Real.log (2 / δ) * B) :
    B ≤ C * Real.log (2 / δ) := by
  by_cases hB0 : B = 0
  · subst hB0
    have h2δ : 1 ≤ 2 / δ := by rw [one_le_div hδ0]; linarith
    exact mul_nonneg hC (Real.log_nonneg h2δ)
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    nlinarith

lemma duality_exponent_eq_n (n : ℕ) (hn : 2 ≤ n) :
    holderConj (criticalExp n / 2) = (n : ℝ) := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  unfold holderConj criticalExp
  field_simp [hn1]
  ring

theorem section7_legendre_and_plate_maximal_cores :
    (∀ (C₀ : ℝ) (J : ℕ) (A : ℝ), 0 ≤ C₀ →
      ∃ C_A h₀ : ℝ, 0 < C_A ∧ 0 < h₀ ∧ h₀ < 1 / 2 ∧
        ∀ (h : ℝ) (j : ℕ), 0 < h → h ≤ h₀ → j ≤ J →
          legendreRemainderBound C₀ (Nat.ceil (Real.log (1 / h))) j ≤ C_A * h ^ A) ∧
    (∀ (B C δ : ℝ), 0 ≤ B → 0 ≤ C → 0 < δ → δ ≤ 1 →
      B ^ 2 ≤ C * Real.log (2 / δ) * B →
      B ≤ C * Real.log (2 / δ)) ∧
    (∀ n : ℕ, 2 ≤ n → holderConj (criticalExp n / 2) = (n : ℝ)) :=
  ⟨legendre_remainder_super_poly, plate_maximal_bootstrap, duality_exponent_eq_n⟩

private lemma sqrt_bound_of_sq_le {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 < M)
    (hsq : a ^ 2 ≤ M * b ^ 2) : a ≤ Real.sqrt M * b := by
  have h1 : Real.sqrt (a ^ 2) ≤ Real.sqrt (M * b ^ 2) := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq ha, Real.sqrt_mul hM.le, Real.sqrt_sq hb] at h1
  exact h1

theorem prop_transfer_free (S : ReverseSquareFunctionSystem)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ h f, 0 < h → h < 1 →
        S.freeWaveNorm (criticalExp S.periodic.n) h f ≤
          C * h ^ (-γ) * S.freeSqNorm (criticalExp S.periodic.n) f := by
  let C_n : ℝ := 2 * (S.periodic.n : ℝ) + 4
  have hCn : 0 < C_n := by dsimp [C_n]; positivity
  let η : ℝ := min (1 / 16) (γ / C_n)
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hγ hCn)
  have hη1 : η < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨C_η, hCη, hbound⟩ := thm_periodic S.periodic η hη0 hη1
  have h_lift : ∀ h (g : S.periodic.PeriodicData η h), 0 < h → h < 1 →
      S.periodic.smoothWaveLp g ≤ C_η * h ^ (-γ) * S.periodic.squareFnLp g := by
    intro h g hh0 hh1
    have hCnη : C_n * η ≤ γ := by
      have h1 : η ≤ γ / C_n := min_le_right _ _
      have := mul_le_mul_of_nonneg_left h1 hCn.le
      have hcancel : C_n * (γ / C_n) = γ := by field_simp [hCn.ne']
      linarith
    have hpow : h ^ (-(C_n * η)) ≤ h ^ (-γ) :=
      Real.rpow_le_rpow_of_exponent_ge hh0 hh1.le (by linarith)
    calc S.periodic.smoothWaveLp g
        ≤ C_η * h ^ (-(C_n * η)) * S.periodic.squareFnLp g := hbound h g hh0 hh1
      _ ≤ C_η * h ^ (-γ) * S.periodic.squareFnLp g :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCη.le)
            (S.periodic.h_sq_nonneg g)
  exact S.h_period_removal η γ C_η hη0 hη1 hγ hCη h_lift

theorem prop_transfer_sector (S : ReverseSquareFunctionSystem)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ h g, 0 < h → h < 1 →
        S.sectorSumNorm (criticalExp S.periodic.n) h g ≤
          C * h ^ (-γ) * S.sectorSqNorm (criticalExp S.periodic.n) g := by
  obtain ⟨C_free, hCfree, hfree⟩ := prop_transfer_free S (γ / 2) (by linarith)
  have hp_ge2 : 2 ≤ criticalExp S.periodic.n := by
    unfold criticalExp
    have hn : (2 : ℝ) ≤ (S.periodic.n : ℝ) := by exact_mod_cast S.periodic.hn
    rw [le_div_iff₀ (by linarith)]
    linarith
  exact S.h_temporal_reproduction legendre_remainder_super_poly
    (criticalExp S.periodic.n) γ C_free hp_ge2 le_rfl hγ hCfree hfree

theorem sec_sections_hypersurface (S : ReverseSquareFunctionSystem)
    (γ : ℝ) (hγ : 0 < γ) :
    (∃ C : ℝ, 0 < C ∧
      ∀ h c, 0 < h → h < 1 →
        S.coneSumNorm (criticalExp S.periodic.n) h c ≤
          C * h ^ (-γ) * S.coneSqNorm (criticalExp S.periodic.n) c) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ h u, 0 < h → h < 1 →
        S.surfaceSumNorm (criticalExp S.periodic.n) h u ≤
          C * h ^ (-γ) * S.surfaceSqNorm (criticalExp S.periodic.n) u) := by
  obtain ⟨C_sec, hCsec, hsec⟩ := prop_transfer_sector S γ hγ
  have hp_ge2 : 2 ≤ criticalExp S.periodic.n := by
    unfold criticalExp
    have hn : (2 : ℝ) ≤ (S.periodic.n : ℝ) := by exact_mod_cast S.periodic.hn
    rw [le_div_iff₀ (by linarith)]
    linarith
  obtain ⟨C_cone, hCcone, hcone⟩ :=
    S.h_cone_chart_cover (criticalExp S.periodic.n) γ C_sec hp_ge2 le_rfl hγ.le hCsec hsec
  obtain ⟨C_surf, hCsurf, hsurf⟩ :=
    S.h_section_reduction (criticalExp S.periodic.n) γ C_cone hp_ge2 le_rfl hγ.le hCcone hcone
  exact ⟨⟨C_cone, hCcone, hcone⟩, ⟨C_surf, hCsurf, hsurf⟩⟩

theorem cor_lower (S : ReverseSquareFunctionSystem) :
    (∀ r γ : ℝ, 2 ≤ r → r ≤ criticalExp S.periodic.n → 0 < γ →
      (∃ C₁ : ℝ, 0 < C₁ ∧
        ∀ h f, 0 < h → h < 1 → S.freeWaveNorm r h f ≤ C₁ * h ^ (-γ) * S.freeSqNorm r f) ∧
      (∃ C₂ : ℝ, 0 < C₂ ∧
        ∀ h g, 0 < h → h < 1 → S.sectorSumNorm r h g ≤ C₂ * h ^ (-γ) * S.sectorSqNorm r g) ∧
      (∃ C₃ : ℝ, 0 < C₃ ∧
        ∀ h c, 0 < h → h < 1 → S.coneSumNorm r h c ≤ C₃ * h ^ (-γ) * S.coneSqNorm r c) ∧
      (∃ C₄ : ℝ, 0 < C₄ ∧
        ∀ h u, 0 < h → h < 1 → S.surfaceSumNorm r h u ≤ C₄ * h ^ (-γ) * S.surfaceSqNorm r u)) ∧
    (∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ h f, 0 < h → h < 1 → S.freeWaveNorm 2 h f ≤ C₀ * S.freeSqNorm 2 f) ∧
      (∀ h g, 0 < h → h < 1 → S.sectorSumNorm 2 h g ≤ C₀ * S.sectorSqNorm 2 g) ∧
      (∀ h c, 0 < h → h < 1 → S.coneSumNorm 2 h c ≤ C₀ * S.coneSqNorm 2 c) ∧
      (∀ h u, 0 < h → h < 1 → S.surfaceSumNorm 2 h u ≤ C₀ * S.surfaceSqNorm 2 u)) := by
  obtain ⟨M_ov, hMov, hfree2_sq, hsec2_sq⟩ := S.h_plancherel_overlap_sq
  let C_2 : ℝ := Real.sqrt M_ov
  have hC2 : 0 < C_2 := Real.sqrt_pos.mpr hMov
  have hfree2 : ∀ h f, 0 < h → h < 1 → S.freeWaveNorm 2 h f ≤ C_2 * S.freeSqNorm 2 f :=
    fun h f hh0 hh1 =>
      sqrt_bound_of_sq_le (S.h_free_nonneg 2 h f).1 (S.h_free_nonneg 2 h f).2 hMov
        (hfree2_sq h f hh0 hh1)
  have hsec2 : ∀ h g, 0 < h → h < 1 → S.sectorSumNorm 2 h g ≤ C_2 * S.sectorSqNorm 2 g :=
    fun h g hh0 hh1 =>
      sqrt_bound_of_sq_le (S.h_sector_nonneg 2 h g).1 (S.h_sector_nonneg 2 h g).2 hMov
        (hsec2_sq h g hh0 hh1)
  have hp_ge2 : 2 ≤ criticalExp S.periodic.n := by
    unfold criticalExp
    have hn : (2 : ℝ) ≤ (S.periodic.n : ℝ) := by exact_mod_cast S.periodic.hn
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hdual := duality_exponent_eq_n S.periodic.n S.periodic.hn
  constructor
  · intro r γ hr2 hrp hγ
    obtain ⟨C_p1, hCp1, hp1⟩ := prop_transfer_free S (γ / 2) (by linarith)
    obtain ⟨C₁, hC₁, hfree_r⟩ :=
      S.h_spatial_interpolation plate_maximal_bootstrap hdual r γ C_p1 C_2
        hr2 hrp hγ hCp1 hC2 hp1 hfree2
    obtain ⟨C_p2, hCp2, hp2⟩ := prop_transfer_free S (γ / 4) (by linarith)
    obtain ⟨C_free_half, hCfh, hfree_r_half⟩ :=
      S.h_spatial_interpolation plate_maximal_bootstrap hdual r (γ / 2) C_p2 C_2
        hr2 hrp (by linarith) hCp2 hC2
        (by
          intro h f hh0 hh1
          have hrew : -((γ / 2) / 2) = -(γ / 4) := by ring
          rw [hrew]
          exact hp2 h f hh0 hh1) hfree2
    obtain ⟨C₂, hC₂, hsec_r⟩ :=
      S.h_temporal_reproduction legendre_remainder_super_poly
        r γ C_free_half hr2 hrp hγ hCfh hfree_r_half
    obtain ⟨C₃, hC₃, hcone_r⟩ :=
      S.h_cone_chart_cover r γ C₂ hr2 hrp hγ.le hC₂ hsec_r
    obtain ⟨C₄, hC₄, hsurf_r⟩ :=
      S.h_section_reduction r γ C₃ hr2 hrp hγ.le hC₃ hcone_r
    exact ⟨⟨C₁, hC₁, hfree_r⟩, ⟨C₂, hC₂, hsec_r⟩, ⟨C₃, hC₃, hcone_r⟩, ⟨C₄, hC₄, hsurf_r⟩⟩
  · have hsec2_zero : ∀ h g, 0 < h → h < 1 →
        S.sectorSumNorm 2 h g ≤ C_2 * h ^ (-(0 : ℝ)) * S.sectorSqNorm 2 g := by
      intro h g hh0 hh1
      simp only [neg_zero, Real.rpow_zero, mul_one]
      exact hsec2 h g hh0 hh1
    obtain ⟨C_cone2, hCcone2, hcone2_zero⟩ :=
      S.h_cone_chart_cover 2 0 C_2 le_rfl hp_ge2 le_rfl hC2 hsec2_zero
    obtain ⟨C_surf2, hCsurf2, hsurf2_zero⟩ :=
      S.h_section_reduction 2 0 C_cone2 le_rfl hp_ge2 le_rfl hCcone2 hcone2_zero
    let C₀ : ℝ := max C_2 (max C_cone2 C_surf2)
    refine ⟨C₀, lt_of_lt_of_le hC2 (le_max_left _ _), ?_, ?_, ?_, ?_⟩
    · intro h f hh0 hh1
      exact le_trans (hfree2 h f hh0 hh1)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (S.h_free_nonneg 2 h f).2)
    · intro h g hh0 hh1
      exact le_trans (hsec2 h g hh0 hh1)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (S.h_sector_nonneg 2 h g).2)
    · intro h c hh0 hh1
      have h1 := hcone2_zero h c hh0 hh1
      simp only [neg_zero, Real.rpow_zero, mul_one] at h1
      exact le_trans h1
        (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _))
          (S.h_cone_nonneg 2 h c).2)
    · intro h u hh0 hh1
      have h1 := hsurf2_zero h u hh0 hh1
      simp only [neg_zero, Real.rpow_zero, mul_one] at h1
      exact le_trans h1
        (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _))
          (S.h_surface_nonneg 2 h u).2)

theorem thm_main_free_wave (S : ReverseSquareFunctionSystem)
    (r γ : ℝ) (hr2 : 2 ≤ r) (hrp : r ≤ criticalExp S.periodic.n) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ h f, 0 < h → h < 1 →
        S.freeWaveNorm r h f ≤ C * h ^ (-γ) * S.freeSqNorm r f :=
  ((cor_lower S).1 r γ hr2 hrp hγ).1

theorem thm_main_cone_sector (S : ReverseSquareFunctionSystem)
    (r γ : ℝ) (hr2 : 2 ≤ r) (hrp : r ≤ criticalExp S.periodic.n) (hγ : 0 < γ) :
    (∃ C : ℝ, 0 < C ∧
      ∀ h g, 0 < h → h < 1 →
        S.sectorSumNorm r h g ≤ C * h ^ (-γ) * S.sectorSqNorm r g) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ h c, 0 < h → h < 1 →
        S.coneSumNorm r h c ≤ C * h ^ (-γ) * S.coneSqNorm r c) :=
  ⟨((cor_lower S).1 r γ hr2 hrp hγ).2.1, ((cor_lower S).1 r γ hr2 hrp hγ).2.2.1⟩

theorem thm_main_hypersurface (S : ReverseSquareFunctionSystem)
    (r γ : ℝ) (hr2 : 2 ≤ r) (hrp : r ≤ criticalExp S.periodic.n) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ h u, 0 < h → h < 1 →
        S.surfaceSumNorm r h u ≤ C * h ^ (-γ) * S.surfaceSqNorm r u :=
  ((cor_lower S).1 r γ hr2 hrp hγ).2.2.2

theorem thm_main_L2_lossless (S : ReverseSquareFunctionSystem) :
    ∃ C : ℝ, 0 < C ∧
      (∀ h f, 0 < h → h < 1 → S.freeWaveNorm 2 h f ≤ C * S.freeSqNorm 2 f) ∧
      (∀ h g, 0 < h → h < 1 → S.sectorSumNorm 2 h g ≤ C * S.sectorSqNorm 2 g) ∧
      (∀ h c, 0 < h → h < 1 → S.coneSumNorm 2 h c ≤ C * S.coneSqNorm 2 c) ∧
      (∀ h u, 0 < h → h < 1 → S.surfaceSumNorm 2 h u ≤ C * S.surfaceSqNorm 2 u) :=
  (cor_lower S).2

end ReverseSquareKnapp.Proofs
