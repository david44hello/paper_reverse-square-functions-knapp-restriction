-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Defs.Core
public import ReverseSquareKnapp.Defs.PaperInterfaces
public import ReverseSquareKnapp.Proofs.Section4Drift
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic

@[expose] public section

namespace ReverseSquareKnapp.Proofs

/-! ### Sections 5 & 6: Energy Scaling, Comparison Lemma 6.1, and Theorem 2.1 -/

lemma energy_scaling_from_log_deriv (n : ℕ) (F X : ℝ → ℝ) (c : ℝ)
    (hn : 2 ≤ n) (hc : 1 ≤ c)
    (_hF_pos : ∀ t, 1 ≤ t → t ≤ c → 0 < F t)
    (hF_deriv : ∀ t, 1 ≤ t → t ≤ c → HasDerivAt F (X t) t)
    (h_ineq : ∀ t, 1 ≤ t → t ≤ c → ((n : ℝ) - 1) / ((n : ℝ) + 1) * (t * X t) ≤ F t) :
    F c ≤ c ^ (((n : ℝ) + 1) / ((n : ℝ) - 1)) * F 1 := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnp1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let κ : ℝ := ((n : ℝ) + 1) / ((n : ℝ) - 1)
  have hκ_pos : 0 < κ := div_pos hnp1 hn1
  let G : ℝ → ℝ := fun t => t ^ (-κ) * F t
  have hG_deriv : ∀ t ∈ Set.Icc (1 : ℝ) c,
      HasDerivAt G (t ^ (-κ - 1) * (t * X t - κ * F t)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hp : HasDerivAt (fun s : ℝ => s ^ (-κ)) (-κ * t ^ (-κ - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
    have hmul : HasDerivAt G ((-κ * t ^ (-κ - 1)) * F t + t ^ (-κ) * X t) t :=
      hp.mul (hF_deriv t ht.1 ht.2)
    have hrew : (-κ * t ^ (-κ - 1)) * F t + t ^ (-κ) * X t =
        t ^ (-κ - 1) * (t * X t - κ * F t) := by
      have ht_pow : t ^ (-κ - 1) * t = t ^ (-κ) := by
        calc t ^ (-κ - 1) * t = t ^ (-κ - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ ((-κ - 1) + 1) := (Real.rpow_add ht_pos _ _).symm
          _ = t ^ (-κ) := by congr 1; ring
      calc (-κ * t ^ (-κ - 1)) * F t + t ^ (-κ) * X t
          = (-κ * t ^ (-κ - 1)) * F t + (t ^ (-κ - 1) * t) * X t := by rw [ht_pow]
        _ = t ^ (-κ - 1) * (t * X t - κ * F t) := by ring
    rwa [hrew] at hmul
  have hG_anti : AntitoneOn G (Set.Icc 1 c) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 1 c)
    · exact fun t ht => (hG_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hG_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htm : t ∈ Set.Icc (1 : ℝ) c := interior_subset ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one htm.1
      rw [(hG_deriv t htm).deriv]
      have h1 := h_ineq t htm.1 htm.2
      have h2 : t * X t ≤ κ * F t := by
        have hmul := mul_le_mul_of_nonneg_left h1 hκ_pos.le
        have hcancel : κ * (((n : ℝ) - 1) / ((n : ℝ) + 1) * (t * X t)) = t * X t := by
          dsimp [κ]; field_simp [hn1.ne', hnp1.ne']
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos ht_pos _).le (by linarith)
  have hGc_le : G c ≤ G 1 := hG_anti ⟨le_rfl, hc⟩ ⟨hc, le_rfl⟩ hc
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hG1 : G 1 = F 1 := by simp [G]
  rw [hG1] at hGc_le
  have hmul := mul_le_mul_of_nonneg_left hGc_le (Real.rpow_pos_of_pos hc_pos κ).le
  have hcancel : c ^ κ * G c = F c := by
    dsimp [G]
    rw [← mul_assoc, ← Real.rpow_add hc_pos]
    simp
  linarith

lemma middle_band_exponent_eq (n : ℕ) (hn : 2 ≤ n) :
    (transverseDim n : ℝ) * (((n : ℝ) + 1) / ((n : ℝ) - 1)) = (n : ℝ) + 1 := by
  have hd : (transverseDim n : ℝ) = (n : ℝ) - 1 := by
    unfold transverseDim
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [hd]
  field_simp [hn1]

lemma final_barrier_exponent_cancel (n : ℕ) (h s : ℝ)
    (hn : 2 ≤ n) (hh : 0 < h) (hhs : h ≤ s) :
    h ^ (2 : ℝ) * s ^ (2 * (transverseDim n : ℝ)) *
      (h * s) ^ (-(transverseDim n : ℝ) * criticalExp n / 2) =
      (s / h) ^ ((n : ℝ) - 2) ∧
    1 ≤ (s / h) ^ ((n : ℝ) - 2) := by
  have hs : 0 < s := lt_of_lt_of_le hh hhs
  have hd : (transverseDim n : ℝ) = (n : ℝ) - 1 := by
    unfold transverseDim
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hexp : -(transverseDim n : ℝ) * criticalExp n / 2 = -(n : ℝ) := by
    rw [hd]; unfold criticalExp; field_simp [hn1]
  constructor
  · rw [hexp, Real.mul_rpow hh.le hs.le]
    have hh_comb : h ^ (2 : ℝ) * h ^ (-(n : ℝ)) = h ^ (2 - (n : ℝ)) := by
      rw [← Real.rpow_add hh, sub_eq_add_neg]
    have hs_comb : s ^ (2 * (transverseDim n : ℝ)) * s ^ (-(n : ℝ)) = s ^ ((n : ℝ) - 2) := by
      rw [← Real.rpow_add hs, hd]; congr 1; ring
    have hdiv : (s / h) ^ ((n : ℝ) - 2) = s ^ ((n : ℝ) - 2) * h ^ (2 - (n : ℝ)) := by
      rw [Real.div_rpow hs.le hh.le, div_eq_mul_inv, ← Real.rpow_neg hh.le]
      have : -((n : ℝ) - 2) = 2 - (n : ℝ) := by ring
      rw [this]
    calc h ^ (2 : ℝ) * s ^ (2 * (transverseDim n : ℝ)) * (h ^ (-(n : ℝ)) * s ^ (-(n : ℝ)))
        = (h ^ (2 : ℝ) * h ^ (-(n : ℝ))) * (s ^ (2 * (transverseDim n : ℝ)) * s ^ (-(n : ℝ))) := by ring
      _ = h ^ (2 - (n : ℝ)) * s ^ ((n : ℝ) - 2) := by rw [hh_comb, hs_comb]
      _ = s ^ ((n : ℝ) - 2) * h ^ (2 - (n : ℝ)) := mul_comm _ _
      _ = (s / h) ^ ((n : ℝ) - 2) := hdiv.symm
  · have hsh1 : 1 ≤ s / h := (one_le_div hh).mpr hhs
    have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact Real.one_le_rpow hsh1 hn2

theorem section5_energy_scaling_and_final_exponent :
    (∀ (n : ℕ) (F X : ℝ → ℝ) (c : ℝ), 2 ≤ n → 1 ≤ c →
      (∀ t, 1 ≤ t → t ≤ c → 0 < F t) →
      (∀ t, 1 ≤ t → t ≤ c → HasDerivAt F (X t) t) →
      (∀ t, 1 ≤ t → t ≤ c → ((n : ℝ) - 1) / ((n : ℝ) + 1) * (t * X t) ≤ F t) →
      F c ≤ c ^ (((n : ℝ) + 1) / ((n : ℝ) - 1)) * F 1) ∧
    (∀ n : ℕ, 2 ≤ n →
      (transverseDim n : ℝ) * (((n : ℝ) + 1) / ((n : ℝ) - 1)) = (n : ℝ) + 1) ∧
    (∀ (n : ℕ) (h s : ℝ), 2 ≤ n → 0 < h → h ≤ s →
      h ^ (2 : ℝ) * s ^ (2 * (transverseDim n : ℝ)) *
        (h * s) ^ (-(transverseDim n : ℝ) * criticalExp n / 2) =
        (s / h) ^ ((n : ℝ) - 2) ∧
      1 ≤ (s / h) ^ ((n : ℝ) - 2)) :=
  ⟨energy_scaling_from_log_deriv, middle_band_exponent_eq, final_barrier_exponent_cancel⟩

theorem lem_comparison_middle (P : PeriodicEnergySystem)
    (η ε ρ sStar : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 8)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 4)
    (hs0 : 0 < sStar) (hs1 : sStar < 1 / 4) :
    ∃ C_mid h₀ : ℝ, 0 < C_mid ∧ 0 < h₀ ∧
      ∀ (h : ℝ) (g₀ : P.NormalizedGroup η h), 0 < h → h ≤ h₀ → h < 1 →
        P.drift.bandIntegral sStar (P.coherentEnergy ε ρ g₀) ≤
          C_mid * h ^ (-((P.n : ℝ) + 1) * η) *
            P.drift.bandIntegral sStar (P.diagonalEnergy ε ρ g₀) := by
  obtain ⟨C_pack, h₀, hCpack, hh₀, hpack⟩ :=
    P.h_middle_packing_mono η ε ρ sStar hη0 hη1 hε0 hε1 hρ0 hρ1 hs0 hs1
  let κ : ℝ := ((P.n : ℝ) + 1) / ((P.n : ℝ) - 1)
  have hCpack_pos : 0 < C_pack := lt_of_lt_of_le zero_lt_one hCpack
  refine ⟨C_pack ^ κ, h₀, Real.rpow_pos_of_pos hCpack_pos κ, hh₀, ?_⟩
  intro h g₀ hh0 hhh0 hh1
  have h1 := hpack h g₀ hh0 hhh0
  have hc_ge1 : 1 ≤ C_pack * h ^ (-(transverseDim P.n : ℝ) * η) := by
    have hpow_ge1 : 1 ≤ h ^ (-(transverseDim P.n : ℝ) * η) := by
      calc (1 : ℝ) = h ^ (0 : ℝ) := (Real.rpow_zero h).symm
        _ ≤ h ^ (-(transverseDim P.n : ℝ) * η) :=
            Real.rpow_le_rpow_of_exponent_ge hh0 hh1.le (by nlinarith)
    nlinarith
  have h2 := P.h_energy_scaling_band energy_scaling_from_log_deriv
    (C_pack * h ^ (-(transverseDim P.n : ℝ) * η)) ε ρ sStar g₀ hc_ge1 hs0 hs1
  have hpow :
      (C_pack * h ^ (-(transverseDim P.n : ℝ) * η)) ^ κ =
        C_pack ^ κ * h ^ (-((P.n : ℝ) + 1) * η) := by
    rw [Real.mul_rpow hCpack_pos.le (Real.rpow_pos_of_pos hh0 _).le,
      ← Real.rpow_mul hh0.le]
    congr 2
    have hme := middle_band_exponent_eq P.n P.hn
    dsimp [κ]
    calc -(transverseDim P.n : ℝ) * η * (((P.n : ℝ) + 1) / ((P.n : ℝ) - 1))
        = -((transverseDim P.n : ℝ) * (((P.n : ℝ) + 1) / ((P.n : ℝ) - 1))) * η := by ring
      _ = -((P.n : ℝ) + 1) * η := by rw [hme]
  have h3 := le_trans h1 h2
  rwa [hpow] at h3

theorem lem_comparison_initial (P : PeriodicEnergySystem)
    (η ε ρ C : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 8)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 4) (hC : 4 < C) :
    ∃ C_init h₀ : ℝ, 0 < C_init ∧ 0 < h₀ ∧
      ∀ (h : ℝ) (g₀ : P.NormalizedGroup η h), 0 < h → h ≤ h₀ →
        P.drift.initSup (h ^ (1 - ε)) C (P.diagonalEnergy ε ρ g₀) ≤
          C_init * (h ^ (1 - ε)) ^ (2 : ℝ) *
            h ^ (-(P.m_init + P.m_vec) * ε - criticalExp P.n * ρ) *
            (P.groupSqFnLp g₀) ^ (criticalExp P.n) := by
  obtain ⟨C_bar, h₁, hCbar, hh₁, hbar⟩ :=
    P.h_initial_pstar_barrier η ε ρ C hη0 hη1 hε0 hε1 hρ0 hρ1 hC
  obtain ⟨C_vec, h₂, hCvec, hh₂, hvec⟩ :=
    P.h_initial_pstar_to_sq η ε ρ hη0 hη1 hε0 hε1 hρ0 hρ1
  refine ⟨C_bar * C_vec, min h₁ h₂, mul_pos hCbar hCvec, lt_min hh₁ hh₂, ?_⟩
  intro h g₀ hh0 hhh0
  have h1 := hbar h g₀ hh0 (le_trans hhh0 (min_le_left _ _))
  have h2 := hvec h g₀ hh0 (le_trans hhh0 (min_le_right _ _))
  have hnn : 0 ≤ C_bar * (h ^ (1 - ε)) ^ (2 : ℝ) * h ^ (-P.m_init * ε) := by positivity
  have hcomb :
      h ^ (-P.m_init * ε) * h ^ (-P.m_vec * ε - criticalExp P.n * ρ) =
        h ^ (-(P.m_init + P.m_vec) * ε - criticalExp P.n * ρ) := by
    rw [← Real.rpow_add hh0]; congr 1; ring
  calc P.drift.initSup (h ^ (1 - ε)) C (P.diagonalEnergy ε ρ g₀)
      ≤ C_bar * (h ^ (1 - ε)) ^ (2 : ℝ) * h ^ (-P.m_init * ε) * P.initialPStarIntegral ε ρ g₀ := h1
    _ ≤ C_bar * (h ^ (1 - ε)) ^ (2 : ℝ) * h ^ (-P.m_init * ε) *
          (C_vec * h ^ (-P.m_vec * ε - criticalExp P.n * ρ) *
            (P.groupSqFnLp g₀) ^ (criticalExp P.n)) :=
        mul_le_mul_of_nonneg_left h2 hnn
    _ = C_bar * C_vec * (h ^ (1 - ε)) ^ (2 : ℝ) *
          (h ^ (-P.m_init * ε) * h ^ (-P.m_vec * ε - criticalExp P.n * ρ)) *
          (P.groupSqFnLp g₀) ^ (criticalExp P.n) := by ring
    _ = C_bar * C_vec * (h ^ (1 - ε)) ^ (2 : ℝ) *
          h ^ (-(P.m_init + P.m_vec) * ε - criticalExp P.n * ρ) *
          (P.groupSqFnLp g₀) ^ (criticalExp P.n) := by rw [hcomb]

theorem lem_comparison_final (P : PeriodicEnergySystem)
    (η ε ρ : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 8)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 4) :
    ∃ c_fin h₀ : ℝ, 0 < c_fin ∧ 0 < h₀ ∧
      ∀ (h : ℝ) (g₀ : P.NormalizedGroup η h), 0 < h → h ≤ h₀ → h < 1 →
        c_fin * (h ^ (1 - ε)) ^ (2 : ℝ) * h ^ (P.m_fin * ε) *
            (P.chartWaveLp ε g₀) ^ (criticalExp P.n) ≤
          (h ^ (1 - ε)) ^ (-2 : ℝ) *
            P.drift.obsIntegral (h ^ (1 - ε)) (P.coherentEnergy ε ρ g₀) := by
  obtain ⟨c_fin, h₀, hcfin, hh₀, hraw⟩ := P.h_final_barrier_raw η ε ρ hη0 hη1 hε0 hε1 hρ0 hρ1
  refine ⟨c_fin, h₀, hcfin, hh₀, fun h g₀ hh0 hhh0 hh1 => ?_⟩
  have hhb : h ≤ h ^ (1 - ε) := by
    calc h = h ^ (1 : ℝ) := (Real.rpow_one h).symm
      _ ≤ h ^ (1 - ε) := Real.rpow_le_rpow_of_exponent_ge hh0 hh1.le (by linarith)
  have hfib_eq := P.h_final_fiber_eq h (h ^ (1 - ε)) hh0 hhb
  have hfib_ge1 : 1 ≤ P.finalFiberFactor h (h ^ (1 - ε)) := by
    rw [hfib_eq]
    have hc := final_barrier_exponent_cancel P.n h (h ^ (1 - ε)) P.hn hh0 hhb
    rw [hc.1]
    exact hc.2
  have h1 := hraw h g₀ hh0 hhh0
  have hnn : 0 ≤ c_fin * (h ^ (1 - ε)) ^ (2 : ℝ) * h ^ (P.m_fin * ε) *
      (P.chartWaveLp ε g₀) ^ (criticalExp P.n) := by
    have hch := P.h_chart_nonneg ε g₀
    have hp_nn : 0 ≤ (P.chartWaveLp ε g₀) ^ (criticalExp P.n) := Real.rpow_nonneg hch _
    positivity
  have hle :
      c_fin * (h ^ (1 - ε)) ^ (2 : ℝ) * h ^ (P.m_fin * ε) *
          (P.chartWaveLp ε g₀) ^ (criticalExp P.n) ≤
      c_fin * (h ^ (1 - ε)) ^ (2 : ℝ) * h ^ (P.m_fin * ε) *
          P.finalFiberFactor h (h ^ (1 - ε)) * (P.chartWaveLp ε g₀) ^ (criticalExp P.n) := by
    have := mul_le_mul_of_nonneg_left hfib_ge1 hnn
    linarith
  exact le_trans hle h1

lemma criticalExp_ge_two (n : ℕ) (hn : 2 ≤ n) : 2 ≤ criticalExp n := by
  unfold criticalExp
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma criticalExp_pos (n : ℕ) (hn : 2 ≤ n) : 0 < criticalExp n :=
  lt_of_lt_of_le (by norm_num) (criticalExp_ge_two n hn)

/-- Purely dimensional exponent bound used in Theorem 2.1: choosing
`ε = η / (4 (1 + M))` and `α = ρ = η / 4` makes the combined loss exponent
`d ε + ((n + 1) η + 9 α + M ε + p ρ) / p` bounded above by `(2 n + 4) η` independently of `M`. -/
private lemma dimensional_exponent_bound (n : ℕ) (hn : 2 ≤ n) (M η : ℝ)
    (hM : 0 ≤ M) (hη : 0 < η) :
    let p := criticalExp n
    let ε := η / (4 * (1 + M))
    (transverseDim n : ℝ) * ε +
      (((n : ℝ) + 1) * η + 9 * (η / 4) + M * ε + p * (η / 4)) / p ≤
      (2 * (n : ℝ) + 4) * η := by
  dsimp only
  have hp2 : 2 ≤ criticalExp n := criticalExp_ge_two n hn
  have hp_pos : 0 < criticalExp n := by linarith
  have h1M : 1 ≤ 1 + M := by linarith
  have hε_le : η / (4 * (1 + M)) ≤ η / 4 := by
    exact div_le_div_of_nonneg_left hη.le (by norm_num) (by linarith)
  have hMε_le : M * (η / (4 * (1 + M))) ≤ η / 4 := by
    have hM1 : M / (1 + M) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hrew : M * (η / (4 * (1 + M))) = (M / (1 + M)) * (η / 4) := by
      field_simp [(by linarith : (1 + M) ≠ 0)]
    rw [hrew]
    nlinarith
  have hd_le : (transverseDim n : ℝ) ≤ (n : ℝ) := by
    unfold transverseDim
    exact_mod_cast Nat.sub_le n 1
  have hterm1 : (transverseDim n : ℝ) * (η / (4 * (1 + M))) ≤ (n : ℝ) * (η / 4) :=
    mul_le_mul hd_le hε_le (by positivity) (by positivity)
  have hnum :
      ((n : ℝ) + 1) * η + 9 * (η / 4) + M * (η / (4 * (1 + M))) + criticalExp n * (η / 4) ≤
        ((n : ℝ) + 4) * η + criticalExp n * (η / 4) := by linarith
  have hdiv :
      (((n : ℝ) + 1) * η + 9 * (η / 4) + M * (η / (4 * (1 + M))) + criticalExp n * (η / 4)) /
          criticalExp n ≤
        ((n : ℝ) + 4) * η / 2 + η / 4 := by
    have h1 := div_le_div_of_nonneg_right hnum hp_pos.le
    have hsplit : (((n : ℝ) + 4) * η + criticalExp n * (η / 4)) / criticalExp n =
        ((n : ℝ) + 4) * η / criticalExp n + η / 4 := by
      field_simp [hp_pos.ne']
    have h2 : ((n : ℝ) + 4) * η / criticalExp n ≤ ((n : ℝ) + 4) * η / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hp2
    linarith
  nlinarith

/-- Algebraic chaining helper for Theorem 2.1: cancels the common `b^2` factor between
Lemma 6.1(c) and Lemma 6.1(b), combines the `b^(-9α)` and `h` exponents, and takes the
`(1 / p)`-th root. -/
private lemma periodic_chart_root_bound
    {h b p η α ε m_fin m_init m_vec c_fin C_out C_mid C_in C_init chart sq : ℝ}
    {n : ℕ}
    (hh0 : 0 < h) (hh1 : h < 1) (hb_eq : b = h ^ (1 - ε))
    (hp_pos : 0 < p) (hα0 : 0 < α) (hε0 : 0 < ε) (_hε1 : ε < 1)
    (hcfin : 0 < c_fin) (hCout : 0 < C_out) (hCmid : 0 < C_mid) (hCin : 0 < C_in) (hCinit : 0 < C_init)
    (hchart : 0 ≤ chart) (hsq : 0 ≤ sq)
    (h_tot :
      c_fin * b ^ (2 : ℝ) * h ^ (m_fin * ε) * chart ^ p ≤
        (C_out * b ^ (-α)) *
          (C_mid * h ^ (-((n : ℝ) + 1) * η) *
            (C_in * b ^ (-8 * α) *
              (C_init * b ^ (2 : ℝ) * h ^ (-(m_init + m_vec) * ε - p * α) * sq ^ p)))) :
    chart ≤
      (C_out * C_mid * C_in * C_init / c_fin) ^ (1 / p) *
        h ^ (-((((n : ℝ) + 1) * η + 9 * α + (m_init + m_vec + m_fin) * ε + p * α) / p)) * sq := by
  have hb_pos : 0 < b := by rw [hb_eq]; exact Real.rpow_pos_of_pos hh0 _
  have hb2_pos : 0 < b ^ (2 : ℝ) := Real.rpow_pos_of_pos hb_pos 2
  have h_chain_b2 :
      b ^ (2 : ℝ) * (c_fin * h ^ (m_fin * ε) * chart ^ p) ≤
        b ^ (2 : ℝ) * ((C_out * C_mid * C_in * C_init) *
          (b ^ (-α) * h ^ (-((n : ℝ) + 1) * η) * b ^ (-8 * α) *
            h ^ (-(m_init + m_vec) * ε - p * α)) * sq ^ p) := by
    linarith
  have h_chain :
      c_fin * h ^ (m_fin * ε) * chart ^ p ≤
        (C_out * C_mid * C_in * C_init) *
          (b ^ (-α) * h ^ (-((n : ℝ) + 1) * η) * b ^ (-8 * α) *
            h ^ (-(m_init + m_vec) * ε - p * α)) * sq ^ p :=
    le_of_mul_le_mul_left h_chain_b2 hb2_pos
  set E_num : ℝ := ((n : ℝ) + 1) * η + 9 * α + (m_init + m_vec + m_fin) * ε + p * α
  set K_tot : ℝ := C_out * C_mid * C_in * C_init / c_fin
  have hKtot_pos : 0 < K_tot := by positivity
  have h_pow_ub :
      b ^ (-α) * h ^ (-((n : ℝ) + 1) * η) * b ^ (-8 * α) *
          h ^ (-(m_init + m_vec) * ε - p * α) * h ^ (-(m_fin * ε)) ≤
        h ^ (-E_num) := by
    have hb9 : b ^ (-α) * b ^ (-8 * α) = h ^ (-9 * (1 - ε) * α) := by
      rw [← Real.rpow_add hb_pos, hb_eq, ← Real.rpow_mul hh0.le]
      congr 1; ring
    have hb9_le : h ^ (-9 * (1 - ε) * α) ≤ h ^ (-9 * α) :=
      Real.rpow_le_rpow_of_exponent_ge hh0 hh1.le (by nlinarith)
    have h_all_h :
        h ^ (-9 * α) * h ^ (-((n : ℝ) + 1) * η) * h ^ (-(m_init + m_vec) * ε - p * α) *
            h ^ (-(m_fin * ε)) = h ^ (-E_num) := by
      rw [← Real.rpow_add hh0, ← Real.rpow_add hh0, ← Real.rpow_add hh0]
      congr 1; dsimp [E_num]; ring
    have hnn1 : 0 ≤ h ^ (-((n : ℝ) + 1) * η) * h ^ (-(m_init + m_vec) * ε - p * α) *
        h ^ (-(m_fin * ε)) := by positivity
    calc b ^ (-α) * h ^ (-((n : ℝ) + 1) * η) * b ^ (-8 * α) *
            h ^ (-(m_init + m_vec) * ε - p * α) * h ^ (-(m_fin * ε))
        = (b ^ (-α) * b ^ (-8 * α)) *
            (h ^ (-((n : ℝ) + 1) * η) * h ^ (-(m_init + m_vec) * ε - p * α) *
              h ^ (-(m_fin * ε))) := by ring
      _ = h ^ (-9 * (1 - ε) * α) *
            (h ^ (-((n : ℝ) + 1) * η) * h ^ (-(m_init + m_vec) * ε - p * α) *
              h ^ (-(m_fin * ε))) := by rw [hb9]
      _ ≤ h ^ (-9 * α) *
            (h ^ (-((n : ℝ) + 1) * η) * h ^ (-(m_init + m_vec) * ε - p * α) *
              h ^ (-(m_fin * ε))) := mul_le_mul_of_nonneg_right hb9_le hnn1
      _ = h ^ (-9 * α) * h ^ (-((n : ℝ) + 1) * η) * h ^ (-(m_init + m_vec) * ε - p * α) *
            h ^ (-(m_fin * ε)) := by ring
      _ = h ^ (-E_num) := h_all_h
  have h_chart_pow : chart ^ p ≤ K_tot * h ^ (-E_num) * sq ^ p := by
    have hdiv_pos : 0 < c_fin * h ^ (m_fin * ε) := mul_pos hcfin (Real.rpow_pos_of_pos hh0 _)
    have h1 : chart ^ p ≤
        (C_out * C_mid * C_in * C_init) *
          (b ^ (-α) * h ^ (-((n : ℝ) + 1) * η) * b ^ (-8 * α) *
            h ^ (-(m_init + m_vec) * ε - p * α)) * sq ^ p / (c_fin * h ^ (m_fin * ε)) := by
      rw [le_div_iff₀ hdiv_pos]; linarith
    have h2 : (C_out * C_mid * C_in * C_init) *
          (b ^ (-α) * h ^ (-((n : ℝ) + 1) * η) * b ^ (-8 * α) *
            h ^ (-(m_init + m_vec) * ε - p * α)) * sq ^ p / (c_fin * h ^ (m_fin * ε)) =
        K_tot *
          (b ^ (-α) * h ^ (-((n : ℝ) + 1) * η) * b ^ (-8 * α) *
            h ^ (-(m_init + m_vec) * ε - p * α) * h ^ (-(m_fin * ε))) * sq ^ p := by
      rw [Real.rpow_neg hh0.le]
      dsimp [K_tot]
      field_simp [hcfin.ne', (Real.rpow_pos_of_pos hh0 _).ne']
    rw [h2] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h_pow_ub hKtot_pos.le) (Real.rpow_nonneg hsq p))
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hchart p)
    h_chart_pow (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [← Real.rpow_mul hchart, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hroot
  rw [Real.mul_rpow (mul_nonneg hKtot_pos.le (Real.rpow_pos_of_pos hh0 _).le)
      (Real.rpow_nonneg hsq p),
    Real.mul_rpow hKtot_pos.le (Real.rpow_pos_of_pos hh0 _).le,
    ← Real.rpow_mul hh0.le, ← Real.rpow_mul hsq,
    mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hroot
  have hexp_eq : -E_num * (1 / p) = -(E_num / p) := by ring
  rwa [hexp_eq] at hroot

theorem thm_periodic (P : PeriodicEnergySystem) :
    ∀ η : ℝ, 0 < η → η < 1 / 8 →
      ∃ C_η : ℝ, 0 < C_η ∧
        ∀ (h : ℝ) (g : P.PeriodicData η h), 0 < h → h < 1 →
          P.smoothWaveLp g ≤ C_η * h ^ (-((2 * (P.n : ℝ) + 4) * η)) * P.squareFnLp g := by
  intro η hη0 hη1
  set p : ℝ := criticalExp P.n
  have hp_pos : 0 < p := criticalExp_pos P.n P.hn
  set M : ℝ := P.m_init + P.m_vec + P.m_fin
  have hM_nn : 0 ≤ M := by
    have := P.hm_init; have := P.hm_vec; have := P.hm_fin; dsimp [M]; linarith
  set α : ℝ := η / 4
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα16 : α < 1 / 16 := by dsimp [α]; linarith
  have hα4 : α < 1 / 4 := by linarith
  set ε : ℝ := η / (4 * (1 + M))
  have hε0 : 0 < ε := div_pos hη0 (by linarith)
  have hε_le_α : ε ≤ α := div_le_div_of_nonneg_left hη0.le (by norm_num) (by linarith)
  have hε32 : ε < 1 / 32 := lt_of_le_of_lt hε_le_α (by dsimp [α]; linarith)
  have hε4 : ε < 1 / 4 := by linarith
  obtain ⟨sStar, ζ₁, C_out, b₁, hs0, hs1, hζ₁, hCout, hb₁, hd_out⟩ :=
    lem_drift_outward P.drift α hα0 hα16
  obtain ⟨C, ζ₂, C_in, b₂, hC4, hζ₂, hCin, hb₂, hd_in⟩ :=
    lem_drift_inward P.drift α sStar hα0 hα16 hs0 hs1
  set ζStar : ℝ := min ζ₁ ζ₂
  have hζStar : 0 < ζStar := lt_min hζ₁ hζ₂
  set b₀ : ℝ := min (min b₁ b₂) 1
  have hb₀ : 0 < b₀ := lt_min (lt_min hb₁ hb₂) zero_lt_one
  obtain ⟨C_ζ, h₁, hCζ, hh₁, hwd⟩ := P.h_energies_weak_drift η ε α hη0 hη1 hε0 hε4 hα0 hα4
  obtain ⟨C_mid, h₂, hCmid, hh₂, hmid⟩ :=
    lem_comparison_middle P η ε α sStar hη0 hη1 hε0 hε4 hα0 hα4 hs0 hs1
  obtain ⟨C_init, h₃, hCinit, hh₃, hinit⟩ :=
    lem_comparison_initial P η ε α C hη0 hη1 hε0 hε4 hα0 hα4 hC4
  obtain ⟨c_fin, h₄, hcfin, hh₄, hfin⟩ :=
    lem_comparison_final P η ε α hη0 hη1 hε0 hε4 hα0 hα4
  obtain ⟨C_grp, hCgrp, hgrp⟩ := P.h_taylor_and_grouping η ε hη0 hη1 hε0 hε32
  set h_b : ℝ := b₀ ^ (1 / (1 - ε))
  have hh_b : 0 < h_b := Real.rpow_pos_of_pos hb₀ _
  set h_ζ : ℝ := (min 1 (ζStar / C_ζ)) ^ (4 / (ε * α))
  have hh_ζ : 0 < h_ζ := Real.rpow_pos_of_pos (lt_min zero_lt_one (div_pos hζStar hCζ)) _
  set h_a : ℝ := min (min h₁ h₂) (min h₃ h₄)
  have hh_a : 0 < h_a := lt_min (lt_min hh₁ hh₂) (lt_min hh₃ hh₄)
  set h_c : ℝ := min (min h_b h_ζ) (1 / 2)
  have hh_c : 0 < h_c := lt_min (lt_min hh_b hh_ζ) (by norm_num)
  set h_s : ℝ := min h_a h_c
  have hh_s_pos : 0 < h_s := lt_min hh_a hh_c
  obtain ⟨C_big, hCbig, hbig⟩ := P.h_large_h_bound η h_s hη0 hη1 hh_s_pos
  set K_tot : ℝ := C_out * C_mid * C_in * C_init / c_fin
  have hKtot_pos : 0 < K_tot := by positivity
  set C_small : ℝ := C_grp * (K_tot ^ (1 / p) + 1)
  have hCsmall_pos : 0 < C_small := by positivity
  set D_exp : ℝ := (2 * (P.n : ℝ) + 4) * η
  have hD_pos : 0 < D_exp := by dsimp [D_exp]; positivity
  refine ⟨max C_small C_big, lt_of_lt_of_le hCsmall_pos (le_max_left _ _), fun h g hh0 hh1 => ?_⟩
  have h1_le_hD : 1 ≤ h ^ (-D_exp) := by
    calc (1 : ℝ) = h ^ (0 : ℝ) := (Real.rpow_zero h).symm
      _ ≤ h ^ (-D_exp) := Real.rpow_le_rpow_of_exponent_ge hh0 hh1.le (by linarith)
  by_cases hh_le : h ≤ h_s
  · rcases hgrp h g hh0 hh1 with hzero | ⟨g₀, lam, hlam_nn, hlam_sq, hg_bound⟩
    · rw [hzero]
      have hCmax_nn : 0 ≤ max C_small C_big := le_trans hCsmall_pos.le (le_max_left _ _)
      exact mul_nonneg (mul_nonneg hCmax_nn (Real.rpow_pos_of_pos hh0 _).le) (P.h_sq_nonneg g)
    · have hh_a_le : h ≤ h_a := le_trans hh_le (min_le_left _ _)
      have hh_c_le : h ≤ h_c := le_trans hh_le (min_le_right _ _)
      have hh_h1 : h ≤ h₁ := le_trans hh_a_le (le_trans (min_le_left _ _) (min_le_left _ _))
      have hh_h2 : h ≤ h₂ := le_trans hh_a_le (le_trans (min_le_left _ _) (min_le_right _ _))
      have hh_h3 : h ≤ h₃ := le_trans hh_a_le (le_trans (min_le_right _ _) (min_le_left _ _))
      have hh_h4 : h ≤ h₄ := le_trans hh_a_le (le_trans (min_le_right _ _) (min_le_right _ _))
      have hh_hb : h ≤ h_b := le_trans hh_c_le (le_trans (min_le_left _ _) (min_le_left _ _))
      have hh_hζ : h ≤ h_ζ := le_trans hh_c_le (le_trans (min_le_left _ _) (min_le_right _ _))
      set b : ℝ := h ^ (1 - ε)
      have hb_pos : 0 < b := Real.rpow_pos_of_pos hh0 _
      have hb_leb₀ : b ≤ b₀ := by
        have h1e_pos : 0 < 1 - ε := by linarith
        calc b = h ^ (1 - ε) := rfl
          _ ≤ h_b ^ (1 - ε) := Real.rpow_le_rpow hh0.le hh_hb h1e_pos.le
          _ = b₀ ^ (1 / (1 - ε) * (1 - ε)) := (Real.rpow_mul hb₀.le _ _).symm
          _ = b₀ := by rw [one_div_mul_cancel h1e_pos.ne', Real.rpow_one]
      have hb_leb1 : b ≤ b₁ := le_trans hb_leb₀ (le_trans (min_le_left _ _) (min_le_left _ _))
      have hb_leb2 : b ≤ b₂ := le_trans hb_leb₀ (le_trans (min_le_left _ _) (min_le_right _ _))
      set ζ : ℝ := C_ζ * h ^ (ε * α / 4)
      have hζ_nn : 0 ≤ ζ := mul_nonneg hCζ.le (Real.rpow_pos_of_pos hh0 _).le
      have hζ_le : ζ ≤ ζStar := by
        have heα_pos : 0 < ε * α / 4 := by positivity
        have hpow : h ^ (ε * α / 4) ≤ min 1 (ζStar / C_ζ) := by
          calc h ^ (ε * α / 4)
              ≤ h_ζ ^ (ε * α / 4) := Real.rpow_le_rpow hh0.le hh_hζ heα_pos.le
            _ = (min 1 (ζStar / C_ζ)) ^ ((4 / (ε * α)) * (ε * α / 4)) :=
                (Real.rpow_mul (lt_min zero_lt_one (div_pos hζStar hCζ)).le _ _).symm
            _ = min 1 (ζStar / C_ζ) := by
                have hne : ε * α ≠ 0 := by positivity
                have : (4 / (ε * α)) * (ε * α / 4) = 1 := by field_simp [hne]
                rw [this, Real.rpow_one]
        have hpow2 : h ^ (ε * α / 4) ≤ ζStar / C_ζ := le_trans hpow (min_le_right _ _)
        have hmul := mul_le_mul_of_nonneg_left hpow2 hCζ.le
        have hcancel : C_ζ * (ζStar / C_ζ) = ζStar := by field_simp [hCζ.ne']
        linarith
      have hwd_pair := hwd h g₀ hh0 hh_h1
      have hstep1 := hfin h g₀ hh0 hh_h4 hh1
      have hstep2 := hd_out b ζ (P.coherentEnergy ε α g₀) hb_pos hb_leb1 hζ_nn
        (le_trans hζ_le (min_le_left _ _)) hwd_pair.1
      have hstep3 := hmid h g₀ hh0 hh_h2 hh1
      have hstep4 := hd_in b ζ (P.diagonalEnergy ε α g₀) hb_pos hb_leb2 hζ_nn
        (le_trans hζ_le (min_le_right _ _)) hwd_pair.2
      have hstep5 := hinit h g₀ hh0 hh_h3
      have h_b1_nn : 0 ≤ C_out * b ^ (-α) :=
        mul_nonneg hCout.le (Real.rpow_pos_of_pos hb_pos _).le
      have h_m1_nn : 0 ≤ C_mid * h ^ (-((P.n : ℝ) + 1) * η) :=
        mul_nonneg hCmid.le (Real.rpow_pos_of_pos hh0 _).le
      have h_b2_nn : 0 ≤ C_in * b ^ (-8 * α) :=
        mul_nonneg hCin.le (Real.rpow_pos_of_pos hb_pos _).le
      have htot :
          c_fin * b ^ (2 : ℝ) * h ^ (P.m_fin * ε) * (P.chartWaveLp ε g₀) ^ p ≤
            (C_out * b ^ (-α)) *
              (C_mid * h ^ (-((P.n : ℝ) + 1) * η) *
                (C_in * b ^ (-8 * α) *
                  (C_init * b ^ (2 : ℝ) * h ^ (-(P.m_init + P.m_vec) * ε - p * α) *
                    (P.groupSqFnLp g₀) ^ p))) :=
        le_trans (le_trans (le_trans (le_trans hstep1 hstep2)
          (mul_le_mul_of_nonneg_left hstep3 h_b1_nn))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep4 h_m1_nn) h_b1_nn))
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep5 h_b2_nn) h_m1_nn) h_b1_nn)
      have h_chart := periodic_chart_root_bound hh0 hh1 rfl hp_pos hα0 hε0 (by linarith)
        hcfin hCout hCmid hCin hCinit (P.h_chart_nonneg ε g₀) (P.h_group_sq_nonneg g₀) htot
      set E_num : ℝ := ((P.n : ℝ) + 1) * η + 9 * α + M * ε + p * α
      have hdim := dimensional_exponent_bound P.n P.hn M η hM_nn hη0
      have h_comb :
          h ^ (-(transverseDim P.n : ℝ) * ε) * h ^ (-(E_num / p)) ≤ h ^ (-D_exp) := by
        rw [← Real.rpow_add hh0]
        apply Real.rpow_le_rpow_of_exponent_ge hh0 hh1.le
        have hE_eq : E_num = ((P.n : ℝ) + 1) * η + 9 * (η / 4) + M * (η / (4 * (1 + M))) +
            criticalExp P.n * (η / 4) := rfl
        have hD_eq : D_exp = (2 * (P.n : ℝ) + 4) * η := rfl
        rw [hE_eq, hD_eq]
        have hε_eq : ε = η / (4 * (1 + M)) := rfl
        have hp_eq : p = criticalExp P.n := rfl
        rw [hε_eq, hp_eq]
        linarith
      have h_termA :
          h ^ (-(transverseDim P.n : ℝ) * ε) * (lam * P.chartWaveLp ε g₀) ≤
            K_tot ^ (1 / p) * h ^ (-D_exp) * P.squareFnLp g := by
        have h1 : lam * P.chartWaveLp ε g₀ ≤
            K_tot ^ (1 / p) * h ^ (-(E_num / p)) * P.squareFnLp g := by
          calc lam * P.chartWaveLp ε g₀
              ≤ lam * (K_tot ^ (1 / p) * h ^ (-(E_num / p)) * P.groupSqFnLp g₀) :=
                mul_le_mul_of_nonneg_left h_chart hlam_nn
            _ = (K_tot ^ (1 / p) * h ^ (-(E_num / p))) * (lam * P.groupSqFnLp g₀) := by ring
            _ ≤ (K_tot ^ (1 / p) * h ^ (-(E_num / p))) * P.squareFnLp g :=
                mul_le_mul_of_nonneg_left hlam_sq (by positivity)
        calc h ^ (-(transverseDim P.n : ℝ) * ε) * (lam * P.chartWaveLp ε g₀)
            ≤ h ^ (-(transverseDim P.n : ℝ) * ε) *
                (K_tot ^ (1 / p) * h ^ (-(E_num / p)) * P.squareFnLp g) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hh0 _).le
          _ = K_tot ^ (1 / p) * (h ^ (-(transverseDim P.n : ℝ) * ε) * h ^ (-(E_num / p))) *
                P.squareFnLp g := by ring
          _ ≤ K_tot ^ (1 / p) * h ^ (-D_exp) * P.squareFnLp g :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h_comb (Real.rpow_pos_of_pos hKtot_pos _).le)
                (P.h_sq_nonneg g)
      have h_termB : P.squareFnLp g ≤ h ^ (-D_exp) * P.squareFnLp g := by
        calc P.squareFnLp g = 1 * P.squareFnLp g := (one_mul _).symm
          _ ≤ h ^ (-D_exp) * P.squareFnLp g :=
              mul_le_mul_of_nonneg_right h1_le_hD (P.h_sq_nonneg g)
      have hCmax : C_small ≤ max C_small C_big := le_max_left _ _
      have hfin_nn : 0 ≤ h ^ (-D_exp) * P.squareFnLp g :=
        mul_nonneg (Real.rpow_pos_of_pos hh0 _).le (P.h_sq_nonneg g)
      calc P.smoothWaveLp g
          ≤ C_grp * (h ^ (-(transverseDim P.n : ℝ) * ε) * (lam * P.chartWaveLp ε g₀) +
              P.squareFnLp g) := hg_bound
        _ ≤ C_grp * ((K_tot ^ (1 / p) + 1) * h ^ (-D_exp) * P.squareFnLp g) :=
            mul_le_mul_of_nonneg_left (by linarith) hCgrp.le
        _ = C_small * (h ^ (-D_exp) * P.squareFnLp g) := by dsimp [C_small]; ring
        _ ≤ max C_small C_big * (h ^ (-D_exp) * P.squareFnLp g) :=
            mul_le_mul_of_nonneg_right hCmax hfin_nn
        _ = max C_small C_big * h ^ (-D_exp) * P.squareFnLp g := by ring
  · have hh_ge : h_s ≤ h := le_of_not_ge hh_le
    have h1 := hbig h g hh_ge hh1
    have hCmax : C_big ≤ max C_small C_big := le_max_right _ _
    calc P.smoothWaveLp g
        ≤ C_big * P.squareFnLp g := h1
      _ = C_big * 1 * P.squareFnLp g := by ring
      _ ≤ max C_small C_big * h ^ (-D_exp) * P.squareFnLp g := by
          apply mul_le_mul_of_nonneg_right _ (P.h_sq_nonneg g)
          exact mul_le_mul hCmax h1_le_hD zero_le_one (le_trans hCbig.le hCmax)

end ReverseSquareKnapp.Proofs
