-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Proofs.Prelude
public import ReverseSquareKnapp.Defs.Extension
public import ReverseSquareKnapp.Energy.Drift.Cutoff
public import ReverseSquareKnapp.Energy.Drift.Outward
public import ReverseSquareKnapp.Energy.Drift.Inward

/-! # Lemma 5.1: propagation through an annulus with drift -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- The distance `s = |τ|` of `z = (T, τ) ∈ ℝ × ℝ²` from the time axis. -/
noncomputable def axisDist (z : Space 3) : ℝ := √(z 1 ^ 2 + z 2 ^ 2)

/-- The Laplacian in the three variables `z = (T, τ)`. -/
noncomputable def laplacianThree (η : Space 3 → ℝ) (z : Space 3) : ℝ :=
  ∑ i, iteratedFDeriv ℝ 2 η z ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]

/-- The weak drift inequality (5.1) on `b < s < 3`, tested against nonnegative smooth functions with
compact support in that region. -/
def WeakDrift (b ζ : ℝ) (F : Space 3 → ℝ) : Prop :=
  ∀ η : Space 3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → (∀ z, 0 ≤ η z) →
    tsupport η ⊆ {z | b < axisDist z ∧ axisDist z < 3} →
    ∫ z, F z * laplacianThree η z
      ≤ ζ * ∫ z, F z * ((axisDist z)⁻¹ * ‖fderiv ℝ η z‖ + (axisDist z)⁻¹ ^ 2 * η z)

/-- The band `𝒜 = {|T| ≤ 2, σ ≤ s ≤ 2σ}`. -/
def driftBand (σ : ℝ) : Set (Space 3) :=
  {z | |z 0| ≤ 2 ∧ σ ≤ axisDist z ∧ axisDist z ≤ 2 * σ}

theorem driftBand_isCompact (σ : ℝ) : IsCompact (driftBand σ) := isCompact_band σ (2 * σ) 2

theorem driftBand_subset {b σ : ℝ} (hb : b < σ) (hσ : σ < 1) :
    driftBand σ ⊆ {z | b < axisDist z ∧ axisDist z < 3} :=
  fun _ hz => ⟨hb.trans_le hz.2.1, hz.2.2.trans_lt (by linarith)⟩

theorem setIntegral_drift_nonneg {b : ℝ} {F : Space 3 → ℝ}
    (hF0 : ∀ z, b < axisDist z → axisDist z < 3 → 0 ≤ F z) {S : Set (Space 3)}
    (hS : MeasurableSet S) (hSV : S ⊆ {z | b < axisDist z ∧ axisDist z < 3}) :
    0 ≤ ∫ z in S, F z :=
  setIntegral_nonneg hS fun z hz => hF0 z (hSV hz).1 (hSV hz).2

/-- The inner set of (5.2) is measurable. -/
theorem measurableSet_driftCore (b : ℝ) :
    MeasurableSet {z : Space 3 | |z 0| ≤ 1 ∧ 2 * b < axisDist z ∧ axisDist z < 3 * b} := by
  have h0 : Continuous fun z : Space 3 => |z 0| := by fun_prop
  exact (isClosed_le h0 continuous_const).measurableSet.inter
    ((isOpen_lt continuous_const continuous_axis).measurableSet.inter
      (isOpen_lt continuous_axis continuous_const).measurableSet)

/-- The outward comparison, before the powers of `b` are collected. -/
theorem drift_outward_raw {a k σ b ζ : ℝ} {F : Space 3 → ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 32)
    (hk : 2 ≤ k) (hσ : σ = a / 2) (hkn : 4 * k ^ 2 * (1 / 4 : ℝ) ^ (k - a) ≤ a ^ 2)
    (hb : 0 < b) (hb1 : 4 * b ≤ σ) (hb2 : 18 * b ^ 2 ≤ (4 ^ a - (9 / 4) ^ a) * σ ^ 2)
    (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ a ^ 2 / 4)
    (hF : ContDiffOn ℝ ∞ F {z | b < axisDist z ∧ axisDist z < 3})
    (hF0 : ∀ z, b < axisDist z → axisDist z < 3 → 0 ≤ F z) (hW : WeakDrift b ζ F) :
    a ^ 2 / 2 * (9 * b ^ 2) ^ (a - 1) *
        ∫ z in {z | |z 0| ≤ 1 ∧ 2 * b < axisDist z ∧ axisDist z < 3 * b}, F z ≤
      (4 * k ^ 2 + 2 * k + 7) * (σ ^ 2) ^ (a - 1) * ∫ z in driftBand σ, F z := by
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσ1 : σ < 1 := by rw [hσ]; linarith
  have hκ : 0 < (4 : ℝ) ^ a - (9 / 4) ^ a :=
    sub_pos.2 (Real.rpow_lt_rpow (by norm_num) (by norm_num) ha)
  refine weakDrift_test (O := outRegion b) (g := outTest a k σ b) (K₂ := driftBand σ)
    (δ := (b ^ 2) ^ a * (4 ^ a - (9 / 4) ^ a) / 4) hb hζ0 hF hF0 hW (isOpen_outRegion b)
    (fun z hz => hz.2) (fun z hz => (contDiffAt_outTest (axis_pos hb hz.2.1.le)).contDiffWithinAt)
    (fun ε hε => isCompact_outTest ha (by linarith) hσ0 hσ1 hb hε) (measurableSet_driftCore b)
    (driftBand_isCompact σ).measurableSet Subset.rfl (driftBand_isCompact σ)
    (driftBand_subset (by linarith) hσ1) (by positivity) ?_ (by positivity) (by positivity) ?_
  · intro z hz
    refine ⟨⟨by linarith [hz.1], ?_, ?_⟩, outTest_ge ha (by linarith) (by linarith) hσ0 hb
      (by linarith) hb2 hz.1 hz.2.1 hz.2.2⟩
    · exact lt_trans (by linarith) hz.2.1
    · exact lt_trans hz.2.2 (by linarith)
  · intro z hz hpos
    have hu := axis_pos hb hz.2.1.le
    have hs2 := Real.sq_sqrt hu.le
    have hs0 := Real.sqrt_nonneg (z 1 ^ 2 + z 2 ^ 2)
    obtain ⟨G, L, hGL, hnear, hfar⟩ := outTest_lower ha ha1 hk hσ hkn hζ0 hζ hu hpos
    refine ⟨G, L, hGL, ?_⟩
    rcases lt_or_ge (√(z 1 ^ 2 + z 2 ^ 2)) σ with hs | hs
    · refine le_trans ?_ (hnear hs.le)
      have h2 : 0 ≤ (driftBand σ).indicator
          (fun _ => (4 * k ^ 2 + 2 * k + 7) * (σ ^ 2) ^ (a - 1)) z :=
        indicator_nonneg (fun _ _ => by positivity) z
      by_cases hz1 : z ∈ {z : Space 3 | |z 0| ≤ 1 ∧ 2 * b < axisDist z ∧ axisDist z < 3 * b}
      · rw [indicator_of_mem hz1]
        have h3 : (9 * b ^ 2) ^ (a - 1) ≤ (z 1 ^ 2 + z 2 ^ 2) ^ (a - 1) := by
          refine Real.rpow_le_rpow_of_nonpos hu ?_ (by linarith)
          have : √(z 1 ^ 2 + z 2 ^ 2) < 3 * b := hz1.2.2
          nlinarith
        have h4 := timeWeight_ge hz1.1
        have h5 : a ^ 2 / 2 * (9 * b ^ 2) ^ (a - 1) ≤
            a ^ 2 * (Real.cos (Real.pi * z 0 / 4) ^ 2 * (z 1 ^ 2 + z 2 ^ 2) ^ (a - 1)) := by
          calc a ^ 2 / 2 * (9 * b ^ 2) ^ (a - 1) = a ^ 2 * (1 / 2 * (9 * b ^ 2) ^ (a - 1)) := by
                ring
            _ ≤ _ := by gcongr
        linarith
      · rw [indicator_of_notMem hz1]
        have h3 : 0 ≤ a ^ 2 *
            (Real.cos (Real.pi * z 0 / 4) ^ 2 * (z 1 ^ 2 + z 2 ^ 2) ^ (a - 1)) := by positivity
        linarith
    · refine le_trans ?_ hfar
      have hG : 0 < outRadial a k σ b (z 1 ^ 2 + z 2 ^ 2) :=
        pos_of_mul_pos_left hpos (sq_nonneg _)
      have h1 := (outRadial_pos ha (by linarith) hσ0 hu hG).2
      have hz2 : z ∈ driftBand σ :=
        ⟨hz.1.le, hs, Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩⟩
      have hz1 : z ∉ {z : Space 3 | |z 0| ≤ 1 ∧ 2 * b < axisDist z ∧ axisDist z < 3 * b} := by
        intro h
        have : √(z 1 ^ 2 + z 2 ^ 2) < 3 * b := h.2.2
        linarith
      rw [indicator_of_notMem hz1, indicator_of_mem hz2, zero_sub, neg_le_neg_iff]
      have h3 : (z 1 ^ 2 + z 2 ^ 2) ^ (a - 1) ≤ (σ ^ 2) ^ (a - 1) := by
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
        rw [← hs2]; gcongr
      gcongr

/-- The inward comparison, before the powers of `b` are collected. -/
theorem drift_inward_raw {a c σ b ζ : ℝ} {F : Space 3 → ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 32)
    (hc : c = 1 / 2 + 8 * a) (hσ : σ = a / 2) (hb : 0 < b) (hb1 : 4 * b ≤ σ)
    (hb2 : 3 * 2 ^ (1 / a) / a * b < 3) (hb3 : (9 * b ^ 2 / 4) ^ a ≤ (σ ^ 2) ^ a / 20)
    (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ a ^ 2 / 4)
    (hF : ContDiffOn ℝ ∞ F {z | b < axisDist z ∧ axisDist z < 3})
    (hF0 : ∀ z, b < axisDist z → axisDist z < 3 → 0 ≤ F z) (hW : WeakDrift b ζ F) :
    a ^ 2 * 9 ^ (-c) / 10 * ∫ z in driftBand σ, F z ≤
      (b ^ 2) ^ (a - 1) * (b ^ 2) ^ (-c) *
        ∫ z in {z | 3 * b / 2 ≤ axisDist z ∧ ‖z‖ ≤ 3 * 2 ^ (1 / a) / a * b}, F z := by
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσ1 : σ < 1 := by rw [hσ]; linarith
  have hc0 : 0 < c := by linarith
  set R₀ := 3 * 2 ^ (1 / a) / a * b with hR₀
  have hK₂ : IsCompact {z : Space 3 | 3 * b / 2 ≤ axisDist z ∧ ‖z‖ ≤ R₀} :=
    isCompact_shell (3 * b / 2) R₀
  refine weakDrift_test (O := inRegion b) (g := inTest a c b)
    (K₂ := {z | 3 * b / 2 ≤ axisDist z ∧ ‖z‖ ≤ R₀})
    (δ := (σ ^ 2) ^ a * 9 ^ (-c) / 20) hb hζ0 hF hF0 hW (isOpen_inRegion b)
    (fun z hz => ⟨hz.1, (axis_le_norm z).trans_lt hz.2⟩)
    (fun z hz => (contDiffAt_inTest (axis_pos hb hz.1.le)).contDiffWithinAt)
    (fun ε hε => isCompact_inTest ha hc0 hb hε) (driftBand_isCompact σ).measurableSet
    hK₂.measurableSet Subset.rfl hK₂
    (fun z hz => ⟨lt_of_lt_of_le (by linarith) hz.1,
      ((axis_le_norm z).trans hz.2).trans_lt hb2⟩) (by positivity) ?_ (by positivity)
    (by positivity) ?_
  · intro z hz
    have h := inTest_band ha ha1 hc hσ hb3 hz.1 hz.2.1 hz.2.2
    exact ⟨⟨lt_of_lt_of_le (by linarith) hz.2.1, h.1⟩, h.2.2.2⟩
  · intro z hz hpos
    have hu := axis_pos hb hz.1.le
    have hs2 := Real.sq_sqrt hu.le
    have hs0 := Real.sqrt_nonneg (z 1 ^ 2 + z 2 ^ 2)
    have hR : 0 < ‖z‖ := (hb.trans hz.1).trans_le (axis_le_norm z)
    obtain ⟨G, L, hGL, hnear, hfar, hbad⟩ := inTest_lower ha ha1 hc hζ0 hζ hb hz.1 hz.2 hpos
    have hs := (inTest_pos ha hc0 hb hz.1 hz.2 hpos).2
    refine ⟨G, L, hGL, ?_⟩
    have h2 : 0 ≤ {z : Space 3 | 3 * b / 2 ≤ axisDist z ∧ ‖z‖ ≤ R₀}.indicator
        (fun _ => (b ^ 2) ^ (a - 1) * (b ^ 2) ^ (-c)) z :=
      indicator_nonneg (fun _ _ => by positivity) z
    by_cases hz1 : z ∈ driftBand σ
    · have h := inTest_band ha ha1 hc hσ hb3 hz1.1 hz1.2.1 hz1.2.2
      refine le_trans ?_ (hnear h.2.2.1)
      rw [indicator_of_mem hz1]
      have hz2 : √(z 1 ^ 2 + z 2 ^ 2) ≤ 2 * σ := hz1.2.2
      have h3 : 1 ≤ (z 1 ^ 2 + z 2 ^ 2) ^ (a - 1) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu
          (by rw [hσ] at hz2; nlinarith) (by linarith)
      have h4 : (9 : ℝ) ^ (-c) ≤ (‖z‖ ^ 2) ^ (-c) :=
        rpow_neg_ge (by positivity) (by nlinarith [hz.2]) hc0.le
      have h5 := h.2.1
      have h6 : a ^ 2 * 9 ^ (-c) / 10 ≤ (z 1 ^ 2 + z 2 ^ 2) ^ (a - 1) * (‖z‖ ^ 2) ^ (-c) *
          (a ^ 2 * (1 - inRatio c z) ^ 2) := by
        calc a ^ 2 * 9 ^ (-c) / 10 = 1 * 9 ^ (-c) * (a ^ 2 * (1 / 10)) := by ring
          _ ≤ _ := by gcongr
      linarith
    · rw [indicator_of_notMem hz1]
      rcases le_or_gt R₀ ‖z‖ with hzR | hzR
      · linarith [hfar hzR]
      · refine le_trans ?_ hbad
        rw [indicator_of_mem (show z ∈ {z : Space 3 | 3 * b / 2 ≤ axisDist z ∧ ‖z‖ ≤ R₀} from
          ⟨hs.le, hzR.le⟩), zero_sub, neg_le_neg_iff]
        have h3 : (z 1 ^ 2 + z 2 ^ 2) ^ (a - 1) ≤ (b ^ 2) ^ (a - 1) := by
          refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
          have := hz.1
          rw [← hs2]; gcongr
        have h4 : (‖z‖ ^ 2) ^ (-c) ≤ (b ^ 2) ^ (-c) := by
          refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
          have := (hz.1.trans_le (axis_le_norm z)).le
          gcongr
        gcongr

/-- The conditions on `b` hold for all small `b`. -/
theorem exists_small_radius {a σ κ C : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hκ : 0 < κ) (hC : 0 < C) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ b₀ < σ ∧ ∀ b : ℝ, 0 < b → b < b₀ → b ≤ 1 ∧ 4 * b ≤ σ ∧
      18 * b ^ 2 ≤ κ * σ ^ 2 ∧ C * b < 3 ∧ (9 * b ^ 2 / 4) ^ a ≤ (σ ^ 2) ^ a / 20 := by
  set e : ℝ := (1 / 20) ^ (1 / a) with he
  have he0 : 0 < e := by positivity
  refine ⟨min 1 (min (σ / 4) (min (κ * σ ^ 2 / 18) (min (3 / C) (4 / 9 * (σ ^ 2 * e))))),
    by positivity, ?_, fun b hb hb' => ?_⟩
  · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  · simp only [lt_min_iff] at hb'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hb'
    have hbb : b ^ 2 ≤ b := by nlinarith
    refine ⟨h1.le, by linarith, by linarith, ?_, ?_⟩
    · rw [lt_div_iff₀ hC] at h4; linarith
    · calc (9 * b ^ 2 / 4) ^ a ≤ (σ ^ 2 * e) ^ a :=
            Real.rpow_le_rpow (by positivity) (by linarith) ha.le
        _ = (σ ^ 2) ^ a / 20 := by
            rw [Real.mul_rpow (by positivity) he0.le, he, ← Real.rpow_mul (by norm_num),
              one_div_mul_cancel ha.ne', Real.rpow_one]
            ring

/-- The integral over the ball of radius `C b` is at most the volume times the bound. -/
theorem setIntegral_ball_le {b C B : ℝ} {F : Space 3 → ℝ} (hb : 0 < b) (hC : 2 ≤ C)
    (hb2 : C * b < 3) (hF : ContDiffOn ℝ ∞ F {z | b < axisDist z ∧ axisDist z < 3})
    (hF0 : ∀ z, b < axisDist z → axisDist z < 3 → 0 ≤ F z)
    (hB : ∀ z, b < axisDist z → ‖z‖ ≤ C * b → F z ≤ B) :
    0 ≤ B ∧ ∫ z in {z | 3 * b / 2 ≤ axisDist z ∧ ‖z‖ ≤ C * b}, F z ≤
      C ^ 3 * volume.real (Metric.ball (0 : Space 3) 1) * b ^ 3 * B := by
  have hC0 : 0 < C := by linarith
  have hB0 : 0 ≤ B := by
    have h1 : axisDist (EuclideanSpace.single 1 (2 * b)) = 2 * b := by
      simp [axisDist, Real.sqrt_sq (by positivity : 0 ≤ 2 * b)]
    refine (hF0 (EuclideanSpace.single 1 (2 * b)) (by rw [h1]; linarith)
      (by rw [h1]; nlinarith)).trans (hB _ (by rw [h1]; linarith) ?_)
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
    gcongr
  refine ⟨hB0, ?_⟩
  have hK : IsCompact {z : Space 3 | 3 * b / 2 ≤ axisDist z ∧ ‖z‖ ≤ C * b} :=
    isCompact_shell (3 * b / 2) (C * b)
  have hKV : {z : Space 3 | 3 * b / 2 ≤ axisDist z ∧ ‖z‖ ≤ C * b} ⊆
      {z | b < axisDist z ∧ axisDist z < 3} := fun z hz =>
    ⟨lt_of_lt_of_le (by linarith) hz.1, ((axis_le_norm z).trans hz.2).trans_lt hb2⟩
  have hsub : {z : Space 3 | 3 * b / 2 ≤ axisDist z ∧ ‖z‖ ≤ C * b} ⊆
      Metric.closedBall 0 (C * b) := fun z hz => by simpa using hz.2
  have hvol : volume.real {z : Space 3 | 3 * b / 2 ≤ axisDist z ∧ ‖z‖ ≤ C * b} ≤
      (C * b) ^ 3 * volume.real (Metric.ball (0 : Space 3) 1) := by
    refine (measureReal_mono hsub (isCompact_closedBall _ _).measure_lt_top.ne).trans ?_
    rw [Measure.addHaar_real_closedBall _ _ (by positivity)]
    simp
  calc ∫ z in {z | 3 * b / 2 ≤ axisDist z ∧ ‖z‖ ≤ C * b}, F z
      ≤ ∫ _ in {z : Space 3 | 3 * b / 2 ≤ axisDist z ∧ ‖z‖ ≤ C * b}, B :=
        setIntegral_mono_on ((hF.continuousOn.mono hKV).integrableOn_compact hK)
          (integrableOn_const hK.measure_lt_top.ne) hK.measurableSet
          fun z hz => hB z (hKV hz).1 hz.2
    _ = volume.real {z : Space 3 | 3 * b / 2 ≤ axisDist z ∧ ‖z‖ ≤ C * b} * B := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ (C * b) ^ 3 * volume.real (Metric.ball (0 : Space 3) 1) * B := by gcongr
    _ = _ := by ring

theorem sq_rpow_eq {b : ℝ} (hb : 0 ≤ b) (e : ℝ) : (b ^ 2) ^ e = b ^ (2 * e) := by
  rw [← Real.rpow_natCast_mul hb]; norm_num

theorem inv_sq_eq_rpow {a b : ℝ} (hb : 0 < b) :
    b⁻¹ ^ 2 = b ^ (-(2 * a)) * (b ^ 2) ^ (a - 1) := by
  rw [sq_rpow_eq hb.le, ← Real.rpow_add hb, show -(2 * a) + 2 * (a - 1) = -(2 : ℝ) by ring,
    Real.rpow_neg hb.le, Real.rpow_two, inv_pow]

theorem inward_powers {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 1)
    (hc : c = 1 / 2 + 8 * a) :
    (b ^ 2) ^ (a - 1) * (b ^ 2) ^ (-c) * b ^ 3 ≤ b ^ (-(16 * a)) := by
  rw [sq_rpow_eq hb.le, sq_rpow_eq hb.le, ← Real.rpow_natCast b 3, ← Real.rpow_add hb,
    ← Real.rpow_add hb]
  refine Real.rpow_le_rpow_of_exponent_ge hb hb1 ?_
  rw [hc]; push_cast; linarith

/-- **Lemma 5.1.** For `0 < α < 1/16` there are a band and constants depending only on `α` such that
the outward bound (5.2) and the inward bound (5.3) hold for all small `b` and all drifts of size at
most `ζ₀`. The supremum in (5.3) is expressed by an arbitrary upper bound `B`. -/
theorem annulus_drift {α : ℝ} (hα : 0 < α) (hα' : α < 1 / 16) :
    ∃ σ C ζ₀ b₀ A : ℝ, 0 < σ ∧ σ < 1 / 4 ∧ 4 < C ∧ 0 < ζ₀ ∧ 0 < b₀ ∧ b₀ < σ ∧ 0 < A ∧
      ∀ b ζ : ℝ, 0 < b → b < b₀ → 0 ≤ ζ → ζ ≤ ζ₀ → ∀ F : Space 3 → ℝ,
        ContDiffOn ℝ ∞ F {z | b < axisDist z ∧ axisDist z < 3} →
        (∀ z, b < axisDist z → axisDist z < 3 → 0 ≤ F z) → WeakDrift b ζ F →
        b⁻¹ ^ 2 * ∫ z in {z | |z 0| ≤ 1 ∧ 2 * b < axisDist z ∧ axisDist z < 3 * b}, F z
            ≤ A * b ^ (-α) * ∫ z in driftBand σ, F z ∧
        ∀ B : ℝ, (∀ z, b < axisDist z → ‖z‖ ≤ C * b → F z ≤ B) →
          ∫ z in driftBand σ, F z ≤ A * b ^ (-(8 * α)) * B := by
  obtain ⟨a, rfl⟩ : ∃ a, α = 2 * a := ⟨α / 2, by ring⟩
  have ha : 0 < a := by linarith
  have ha1 : a ≤ 1 / 32 := by linarith
  obtain ⟨k, hk, hkn⟩ := exists_large_exponent ha (by linarith)
  have hκ : 0 < (4 : ℝ) ^ a - (9 / 4) ^ a :=
    sub_pos.2 (Real.rpow_lt_rpow (by norm_num) (by norm_num) ha)
  set C : ℝ := 3 * 2 ^ (1 / a) / a with hC
  have hC4 : 4 < C := by
    have h1 : (1 : ℝ) ≤ 2 ^ (1 / a) := Real.one_le_rpow (by norm_num) (by positivity)
    rw [hC, lt_div_iff₀ ha]; linarith
  obtain ⟨b₀, hb₀, hb₀σ, hsmall⟩ :=
    exists_small_radius (σ := a / 2) (C := C) ha (by positivity) hκ (by linarith)
  set c : ℝ := 1 / 2 + 8 * a with hc
  set c₂ : ℝ := (4 * k ^ 2 + 2 * k + 7) * ((a / 2) ^ 2) ^ (a - 1) with hc₂
  set v₁ : ℝ := volume.real (Metric.ball (0 : Space 3) 1) with hv₁
  have hv₁0 : 0 ≤ v₁ := measureReal_nonneg
  have hc₂0 : 0 < c₂ := by positivity
  have hd : 0 < a ^ 2 * (9 : ℝ) ^ (-c) / 10 := by positivity
  refine ⟨a / 2, C, a ^ 2 / 4, b₀, 18 / a ^ 2 * c₂ + C ^ 3 * v₁ / (a ^ 2 * 9 ^ (-c) / 10),
    by positivity, by linarith, hC4, by positivity, hb₀, hb₀σ, by positivity, ?_⟩
  intro b ζ hb hbb hζ0 hζ F hF hF0 hW
  obtain ⟨hb1, hb4, hb18, hbC, hb20⟩ := hsmall b hb hbb
  have hband := driftBand_subset (b := b) (σ := a / 2) (by linarith) (by linarith)
  have hJ : 0 ≤ ∫ z in driftBand (a / 2), F z :=
    setIntegral_drift_nonneg hF0 (driftBand_isCompact _).measurableSet hband
  constructor
  · have hraw := drift_outward_raw ha ha1 hk rfl hkn hb hb4 hb18 hζ0 hζ hF hF0 hW
    have hI : 0 ≤ ∫ z in {z | |z 0| ≤ 1 ∧ 2 * b < axisDist z ∧ axisDist z < 3 * b}, F z :=
      setIntegral_drift_nonneg hF0 (measurableSet_driftCore b) fun z hz =>
        ⟨lt_trans (by linarith) hz.2.1, lt_trans hz.2.2 (by linarith)⟩
    set I := ∫ z in {z | |z 0| ≤ 1 ∧ 2 * b < axisDist z ∧ axisDist z < 3 * b}, F z
    set J := ∫ z in driftBand (a / 2), F z
    have h9 : (1 / 9 : ℝ) ≤ 9 ^ (a - 1) := by
      rw [Real.rpow_sub_one (by norm_num)]
      gcongr
      exact Real.one_le_rpow (by norm_num) ha.le
    have h1 : a ^ 2 / 18 * (b ^ 2) ^ (a - 1) * I ≤ c₂ * J := by
      refine le_trans ?_ hraw
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      calc a ^ 2 / 18 * (b ^ 2) ^ (a - 1) * I
          = a ^ 2 / 2 * (1 / 9 * (b ^ 2) ^ (a - 1)) * I := by ring
        _ ≤ _ := by gcongr
    have h2 : (b ^ 2) ^ (a - 1) * I ≤ 18 / a ^ 2 * c₂ * J := by
      calc (b ^ 2) ^ (a - 1) * I = 18 / a ^ 2 * (a ^ 2 / 18 * (b ^ 2) ^ (a - 1) * I) := by
            field_simp
        _ ≤ 18 / a ^ 2 * (c₂ * J) := by gcongr
        _ = _ := by ring
    have h3 : 0 ≤ C ^ 3 * v₁ / (a ^ 2 * 9 ^ (-c) / 10) := by positivity
    calc b⁻¹ ^ 2 * I = b ^ (-(2 * a)) * ((b ^ 2) ^ (a - 1) * I) := by
          rw [inv_sq_eq_rpow (a := a) hb]; ring
      _ ≤ b ^ (-(2 * a)) *
          ((18 / a ^ 2 * c₂ + C ^ 3 * v₁ / (a ^ 2 * 9 ^ (-c) / 10)) * J) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) hJ
      _ = _ := by ring
  · intro B hB
    have hraw := drift_inward_raw ha ha1 hc rfl hb hb4 hbC hb20 hζ0 hζ hF hF0 hW
    obtain ⟨hB0, hball⟩ := setIntegral_ball_le hb (by linarith) hbC hF hF0 hB
    set J := ∫ z in driftBand (a / 2), F z
    have hpow := inward_powers ha hb hb1 hc
    have h1 : a ^ 2 * 9 ^ (-c) / 10 * J ≤ C ^ 3 * v₁ * b ^ (-(16 * a)) * B := by
      refine hraw.trans ?_
      calc _ ≤ (b ^ 2) ^ (a - 1) * (b ^ 2) ^ (-c) * (C ^ 3 * v₁ * b ^ 3 * B) := by gcongr
        _ = C ^ 3 * v₁ * ((b ^ 2) ^ (a - 1) * (b ^ 2) ^ (-c) * b ^ 3) * B := by ring
        _ ≤ _ := by gcongr
    have h2 : J ≤ C ^ 3 * v₁ / (a ^ 2 * 9 ^ (-c) / 10) * (b ^ (-(16 * a)) * B) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]; linarith
    have h3 : 0 ≤ 18 / a ^ 2 * c₂ := by positivity
    rw [show -(8 * (2 * a)) = -(16 * a) by ring, mul_assoc]
    refine h2.trans ?_
    gcongr
    linarith

end ReverseSquareKnapp
