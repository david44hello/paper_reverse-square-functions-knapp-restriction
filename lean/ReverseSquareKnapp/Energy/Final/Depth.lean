-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Final.Ball
public import ReverseSquareKnapp.Energy.Potential

/-! # The depth of the potential at a central point of a fiber -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

theorem contDiff_joinSlot {m : ℕ} (z : Space 3) :
    ContDiff ℝ ∞ (fun Y : Slot m => joinSlot z Y) := by
  refine contDiff_euclidean.2 fun p => ?_
  obtain ⟨i, α⟩ := p
  refine Fin.cases ?_ (fun i => ?_) i
  · exact contDiff_const
  · change ContDiff ℝ ∞ fun Y : Slot m => Y (i, α)
    fun_prop

/-- The determinant of a rank-one background plus a small multiple of the identity. -/
theorem barrier_arith {d : ℕ} (hd : 1 ≤ d) {Cf Λ D m V : ℝ} (hCf : 0 ≤ Cf) (hm : 0 ≤ m)
    (hmD : m ≤ D) (hD : 1 ≤ D) (hDΛ : D ≤ Λ) (hV : V ≤ Cf * Λ) :
    ((1 + Cf)⁻¹ * m ^ (1 / (d : ℝ))) ^ (d + 1) + ((1 + Cf)⁻¹ * m ^ (1 / (d : ℝ))) ^ d * V ≤
      Λ * m := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ0 : 0 < (1 + Cf)⁻¹ := by positivity
  have hκ1 : (1 + Cf)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h1 : (m ^ (1 / (d : ℝ))) ^ d = m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm, one_div_mul_cancel hd0, Real.rpow_one]
  have h2 : m ^ (1 / (d : ℝ)) ≤ Λ := by
    calc m ^ (1 / (d : ℝ)) ≤ D ^ (1 / (d : ℝ)) := Real.rpow_le_rpow hm hmD (by positivity)
      _ ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD ((div_le_one (by linarith)).2 hd1)
      _ ≤ Λ := by rwa [Real.rpow_one]
  have h3 : 0 ≤ m ^ (1 / (d : ℝ)) := Real.rpow_nonneg hm _
  have h4 : (1 + Cf)⁻¹ * m ^ (1 / (d : ℝ)) ≤ Λ := by nlinarith
  have h5 : ((1 + Cf)⁻¹ * m ^ (1 / (d : ℝ))) ^ d ≤ (1 + Cf)⁻¹ * m := by
    rw [mul_pow, h1]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hκ0.le hκ1 (by omega)) hm
  have hΛ : 0 ≤ Λ := by linarith
  calc _ = ((1 + Cf)⁻¹ * m ^ (1 / (d : ℝ))) ^ d * ((1 + Cf)⁻¹ * m ^ (1 / (d : ℝ)) + V) := by ring
    _ ≤ ((1 + Cf)⁻¹ * m ^ (1 / (d : ℝ))) ^ d * ((1 + Cf) * Λ) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (1 + Cf)⁻¹ * m * ((1 + Cf) * Λ) := mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = Λ * m := by field_simp

namespace Setup

variable {d : ℕ}

theorem Meets.mono_final {S : Setup d} {P : Params} {h₀ h₁ : ℝ} (hS : S.Meets P h₀)
    (h : h₀ ≤ h₁) : S.Meets P h₁ :=
  { hS with h_lt := hS.h_lt.trans_le h }

/-- If the density is at least `m` on a ball about `Y₀` inside the fiber, then `-u(Y₀)` is at least a
multiple of `ϱ² m^{1/d}`. -/
theorem exists_depth_ge (hd : 1 ≤ d) {P : Params} (hP : P.Valid) : ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧
    h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ → ∀ u, S.IsPotential P u → ∀ (z : Space 3)
      (Y₀ : Slot (d + 1)) (ϱ m : ℝ), z ∈ S.times → 0 < ϱ → 0 ≤ m →
      (∀ Y ∈ Metric.closedBall Y₀ ϱ, S.wall (joinSlot z Y) ≤ 0 ∧ m ≤ S.density (joinSlot z Y)) →
      u (joinSlot z Y₀) ≤ -(c * m ^ (1 / (d : ℝ)) * ϱ ^ 2) := by
  obtain ⟨Cf, h₁, hCf, h10, H1⟩ := exists_fiber_bounds hd hP
  obtain ⟨h₂, h20, h21, H2⟩ := exists_density_bounds hd hP
  refine ⟨(1 + Cf)⁻¹ / 6, min h₁ h₂, by positivity, lt_min h10 h20,
    (min_le_right _ _).trans_lt h21, fun S hS u hu z Y₀ ϱ m hz hϱ hm hball => ?_⟩
  have hS1 := hS.mono_final (min_le_left _ _)
  have hS2 := hS.mono_final (min_le_right _ _)
  have hh := hS.h_pos
  have hh1 : S.h < 1 := hS2.h_lt.trans h21
  have hinv : 1 ≤ S.h⁻¹ := (one_le_inv₀ hh).2 hh1.le
  have hbody : ∀ Y ∈ Metric.closedBall Y₀ ϱ, joinSlot z Y ∈ regionBody S.times S.wall :=
    fun Y hY => ⟨by rwa [timePart_joinSlot], (hball Y hY).1⟩
  have hsub : ∀ Y ∈ Metric.ball Y₀ ϱ, Y ∈ Metric.closedBall Y₀ ϱ :=
    fun Y hY => Metric.ball_subset_closedBall hY
  obtain ⟨D, hD, hDP, hbD, huD, -⟩ := hu.smooth
  have hdom : IsOpen (domain (d := d) P) := isOpen_domain P
  have hback := (smooth_wall_back hS).2.1
  have hBat : ∀ Y ∈ Metric.closedBall Y₀ ϱ, ContDiffAt ℝ ∞ S.back (joinSlot z Y) := fun Y hY =>
    hback.contDiffAt (hdom.mem_nhds (hDP (hbD (hbody Y hY))))
  have huat : ∀ Y ∈ Metric.closedBall Y₀ ϱ, ContDiffAt ℝ ∞ u (joinSlot z Y) := fun Y hY =>
    huD.contDiffAt (hD.mem_nhds (hbD (hbody Y hY)))
  have hj : ∀ Y, ContDiffAt ℝ ∞ (fun Y : Slot (d + 1) => joinSlot z Y) Y :=
    fun Y => (contDiff_joinSlot z).contDiffAt
  have hhess : ∀ Y ∈ Metric.closedBall Y₀ ϱ,
      hessQ (fun Y => S.back (joinSlot z Y) + u (joinSlot z Y)) Y =
        fiberHess (fun y => S.back y + u y) (joinSlot z Y) := fun Y hY =>
    hessQ_joinSlot (u := fun y => S.back y + u y)
      (((hBat Y hY).add (huat Y hY)).of_le (by simp))
  have key := le_neg_of_det_ball (m := d + 1) (by omega) (B := fun Y => S.back (joinSlot z Y))
    (u := fun Y => u (joinSlot z Y)) (Y₀ := Y₀) (ϱ := ϱ)
    (c := (1 + Cf)⁻¹ * m ^ (1 / (d : ℝ)) / 6) (g₀ := S.lam * m) hϱ
    (by positivity)
    (fun Y hY => (((hBat Y (hsub Y hY)).comp Y (hj Y)).of_le (by simp)).contDiffWithinAt)
    (fun Y hY => (((huat Y (hsub Y hY)).comp Y (hj Y)).of_le (by simp)).contDiffWithinAt)
    (fun Y hY => ((huat Y hY).comp Y (hj Y)).continuousAt.continuousWithinAt)
    (fun Y hY => hu.nonpos _ (hbody Y hY))
    (fun Y hY => by
      rw [hhess Y (hsub Y hY)]
      exact hu.posDef _ (hbody Y (hsub Y hY)))
    (fun Y hY => by
      rw [hhess Y (hsub Y hY), hu.det_eq _ (hbody Y (hsub Y hY))]
      exact mul_le_mul_of_nonneg_left (hball Y (hsub Y hY)).2 (pow_nonneg (by positivity) _))
    (fun Y hY => by
      obtain ⟨-, -, -, -, v, hv, -, hv2⟩ := H1 S hS1 _ (hbody Y (hsub Y hY))
      rw [hessQ_joinSlot ((hBat Y (hsub Y hY)).of_le (by simp)), hv,
        mooreDet_qOuter_add_smul_one, mul_div_cancel₀ _ (by norm_num : (6 : ℝ) ≠ 0)]
      refine barrier_arith hd (D := S.h⁻¹ ^ (6 * (d + 1))) (by linarith) hm ?_
        (one_le_pow₀ hinv) (pow_le_pow_right₀ hinv (by omega)) hv2
      exact (hball Y (hsub Y hY)).2.trans (H2 S hS2 _ (hbody Y (hsub Y hY))).2)
  calc u (joinSlot z Y₀) ≤ _ := key
    _ = _ := by ring

/-- The integrand of the depth at a central point of the fiber. -/
theorem exists_integrand_ge (hd : 1 ≤ d) {P : Params} (hP : P.Valid) : ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧
    h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ → ∀ u, S.IsPotential P u → ∀ z : Space 3,
      S.b < axisDist z → axisDist z ≤ 3 * S.b → axisDist z < 3 → ∀ (Y₀ : Slot (d + 1)) (j : Fin S.M),
      ‖slopeVar (joinSlot z Y₀)‖ ≤ S.h ^ P.ε → ‖S.qVar (joinSlot z Y₀)‖ ≤ 1 / 400 →
      S.wall (joinSlot z Y₀) < 0 ∧
      c * (S.h ^ 2 * ((S.h * axisDist z)⁻¹ ^ d * S.h ^ ((8 * d + 24) * P.ε) *
        ‖periodicWave (chartPhase S.f) S.Λ (S.c j) (z 0) (posPart Y₀)‖ ^ 2) ^
          (((d : ℝ) + 1) / d)) ≤ -u (joinSlot z Y₀) * S.density (joinSlot z Y₀) := by
  obtain ⟨c₁, h₁, hc₁, h10, h11, H1⟩ := exists_density_ge hd hP
  obtain ⟨c₂, h₂, hc₂, h20, h21, H2⟩ := exists_depth_ge hd hP
  obtain ⟨h₃, h30, h31, H3⟩ := exists_rpow_lt_final (e := P.ε) (t := P.w₀ / 4) hP.ε_pos
    (by linarith [hP.w₀_pos])
  set K₀ : ℝ := (400 * (1 + |P.C 1|))⁻¹ with hK₀
  have hK0 : 0 < K₀ := by positivity
  refine ⟨c₂ * c₁ ^ (((d : ℝ) + 1) / d) * K₀ ^ 2, min (min h₁ h₂) h₃, by positivity,
    lt_min (lt_min h10 h20) h30, (min_le_right _ _).trans_lt h31,
    fun S hS u hu z hz1 hz2 hz3 Y₀ j hW hQ => ?_⟩
  have hh := hS.h_pos
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hb := hS.b_pos_final
  have hs : 0 < axisDist z := hb.trans hz1
  have hS1 := hS.mono_final ((min_le_left _ _).trans (min_le_left _ _))
  have hS2 := hS.mono_final ((min_le_left _ _).trans (min_le_right _ _))
  have hε := (H3 S.h hh (hS.h_lt.trans_le (min_le_right _ _))).le
  have hε1 : S.h ^ P.ε ≤ 1 := by linarith [hP.w₀_le]
  have hC : 0 ≤ P.C 1 := by
    refine (norm_nonneg _).trans (hS.chart.bound_L 1 0 ?_)
    rw [norm_zero]
    linarith [hP.w₀_pos, hP.w₀_ϱ]
  have hK1 : K₀ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg (P.C 1)])
  have hcen : ∀ Y ∈ Metric.closedBall Y₀ (K₀ * S.h), S.IsCentral P (joinSlot z Y) := fun Y hY => by
    refine isCentral_of_mem_ball hP hS hε hε1 hz1.le hW hQ ?_
    rw [← abs_of_nonneg hC, ← dist_eq_norm]
    exact Metric.mem_closedBall.1 hY
  set mm : ℝ := (S.h * axisDist z)⁻¹ ^ d * S.h ^ ((8 * d + 24) * P.ε) *
    ‖periodicWave (chartPhase S.f) S.Λ (S.c j) (z 0) (posPart Y₀)‖ ^ 2 with hmm
  have hr : 0 < S.h ^ ((8 * d + 24) * P.ε) := Real.rpow_pos_of_pos hh _
  have hmm0 : 0 ≤ mm := by positivity
  have hball : ∀ Y ∈ Metric.closedBall Y₀ (K₀ * S.h), S.wall (joinSlot z Y) ≤ 0 ∧
      c₁ * mm ≤ S.density (joinSlot z Y) := fun Y hY => by
    refine ⟨((hcen Y hY).wall_neg hP hS hε).le, H1 S hS1 z (posPart Y₀) Y hz1.le hz2 (hcen Y hY) ?_ j⟩
    have h1 : posPart Y - posPart Y₀ = posPart (Y - Y₀) := rfl
    rw [h1]
    refine (norm_posPart_le _).trans ?_
    have h2 : ‖Y - Y₀‖ ≤ K₀ * S.h := by
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.1 hY
    nlinarith
  have hself : Y₀ ∈ Metric.closedBall Y₀ (K₀ * S.h) := Metric.mem_closedBall_self (by positivity)
  have h1 := H2 S hS2 u hu z Y₀ (K₀ * S.h) (c₁ * mm) ⟨hz1, hz3⟩ (by positivity) (by positivity) hball
  refine ⟨(hcen Y₀ hself).wall_neg hP hS hε, ?_⟩
  have h2 : (c₁ * mm) ^ (((d : ℝ) + 1) / d) = (c₁ * mm) ^ (1 / (d : ℝ)) * (c₁ * mm) := by
    have h3 : ((d : ℝ) + 1) / d = 1 / d + 1 := by field_simp; ring
    rw [h3, Real.rpow_add_one' (by positivity) (by positivity)]
  rw [Real.mul_rpow hc₁.le hmm0] at h2
  have h4 : 0 ≤ (c₁ * mm) ^ (1 / (d : ℝ)) := by positivity
  calc c₂ * c₁ ^ (((d : ℝ) + 1) / d) * K₀ ^ 2 * (S.h ^ 2 * mm ^ (((d : ℝ) + 1) / d))
      = c₂ * (c₁ ^ (((d : ℝ) + 1) / d) * mm ^ (((d : ℝ) + 1) / d)) * (K₀ * S.h) ^ 2 := by ring
    _ = c₂ * (c₁ * mm) ^ (1 / (d : ℝ)) * (K₀ * S.h) ^ 2 * (c₁ * mm) := by rw [h2]; ring
    _ ≤ -u (joinSlot z Y₀) * S.density (joinSlot z Y₀) :=
        mul_le_mul (by linarith) (hball Y₀ hself).2 (by positivity) (by
          have : 0 ≤ c₂ * (c₁ * mm) ^ (1 / (d : ℝ)) * (K₀ * S.h) ^ 2 := by positivity
          linarith)

/-! ### Integrability of the integrand in the coordinates of the reference set -/

theorem continuous_auxPart (i : Fin (d + 1)) :
    Continuous fun Y : Slot (d + 1) => auxPart Y i := by
  have h : (fun Y : Slot (d + 1) => auxPart Y i) =
      fun Y => ((Y (i, 1) : ℝ) : ℂ) + ((Y (i, 2) : ℝ) : ℂ) * I := by
    funext Y
    apply Complex.ext <;> simp [auxPart]
  rw [h]
  fun_prop

theorem continuous_refW : Continuous (refW (d := d)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => continuous_auxPart j.castSucc)

theorem continuous_posPart : Continuous (posPart (m := d + 1)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fun_prop)

theorem continuousOn_fiberMap {S : Setup d} {P : Params} (hc : IsChart P S.f S.L) (z : Space 3) :
    ContinuousOn (fun Y => joinSlot z (S.fiberMap z Y)) {Y | ‖refW Y‖ < P.ϱ} := by
  refine (contDiff_joinSlot z).continuous.comp_continuousOn ?_
  have hL : ContinuousOn (fun Y => S.L (refW Y)) {Y | ‖refW Y‖ < P.ϱ} :=
    hc.holomorphic.continuousOn.comp continuous_refW.continuousOn
      fun Y hY => by simpa using hY
  have haux : ∀ i, ContinuousOn (fun Y => auxPart (S.fiberMap z Y) i) {Y | ‖refW Y‖ < P.ϱ} := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [auxPart_fiberMap_last]
      exact (continuousOn_const.mul hL).add
        (continuous_const.mul (continuous_auxPart (Fin.last d))).continuousOn
    · simp only [auxPart_fiberMap_castSucc]
      exact (continuous_const.mul (continuous_auxPart j.castSucc)).continuousOn
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun p => ?_)
  obtain ⟨i, α⟩ := p
  fin_cases α
  · exact (by fun_prop : Continuous fun Y : Slot (d + 1) => Y (i, 0)).continuousOn
  · exact Complex.continuous_re.comp_continuousOn (haux i)
  · exact Complex.continuous_im.comp_continuousOn (haux i)

theorem mem_refSet_iff (S : Setup d) (Y : Slot (d + 1)) :
    Y ∈ S.refSet ↔ posPart Y ∈ torusCell S.O S.ℓ ∧
      ‖refW Y‖ ^ 2 / S.w₀ ^ 2 + 100 * ‖refQ Y‖ ^ 2 - 1 < 0 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

theorem refSet_basic {P : Params} (hP : P.Valid) {S : Setup d} {h₀ : ℝ} (hS : S.Meets P h₀) :
    MeasurableSet S.refSet ∧ volume S.refSet < ⊤ ∧ S.refSet ⊆ {Y | ‖refW Y‖ < P.ϱ} := by
  have hℓ : 0 < S.ℓ := hS.ℓ_eq ▸ hP.ℓ_pos
  have hw : 0 < S.w₀ := hS.w₀_eq ▸ hP.w₀_pos
  obtain ⟨-, hT1, hT2⟩ := torusCell_basic S.O hℓ
  have h1 : ∀ Y ∈ S.refSet, ‖refW Y‖ < S.w₀ ∧ ‖refQ Y‖ < 1 := fun Y hY => by
    have h := ((mem_refSet_iff S Y).1 hY).2
    have h2 : 0 ≤ ‖refW Y‖ ^ 2 / S.w₀ ^ 2 := by positivity
    have h3 : ‖refW Y‖ ^ 2 / S.w₀ ^ 2 < 1 := by nlinarith [sq_nonneg ‖refQ Y‖]
    rw [div_lt_one (by positivity)] at h3
    exact ⟨lt_of_pow_lt_pow_left₀ 2 hw.le h3,
      lt_of_pow_lt_pow_left₀ 2 one_pos.le (by nlinarith [norm_nonneg (refQ Y)])⟩
  refine ⟨?_, ?_, fun Y hY => ?_⟩
  · have h2 : S.refSet = posPart ⁻¹' torusCell S.O S.ℓ ∩
        {Y | ‖refW Y‖ ^ 2 / S.w₀ ^ 2 + 100 * ‖refQ Y‖ ^ 2 - 1 < 0} := by
      ext Y
      exact mem_refSet_iff S Y
    rw [h2]
    refine (continuous_posPart.measurable hT1).inter (isOpen_lt ?_ continuous_const).measurableSet
    have h3 := continuous_refW (d := d)
    have h4 : Continuous (refQ (d := d)) := continuous_auxPart (Fin.last d)
    fun_prop
  · refine (Metric.isBounded_closedBall (x := (0 : Slot (d + 1)))
      (r := √((√(d + 1 : ℕ) * S.ℓ) ^ 2 + (S.w₀ ^ 2 + 1)))).subset (fun Y hY => ?_) |>.measure_lt_top
    rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_sq_slot]
    have h2 := hT2 _ ((mem_refSet_iff S Y).1 hY).1
    obtain ⟨h3, h4⟩ := h1 Y hY
    have h5 : ‖refQ Y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (refQ Y)]
    gcongr
  · have h2 := (h1 Y hY).1
    rw [hS.w₀_eq] at h2
    change ‖refW Y‖ < P.ϱ
    linarith [hP.w₀_ϱ, hP.w₀_pos]

theorem exists_integrableOn_refSet (hd : 1 ≤ d) {P : Params} (hP : P.Valid) : ∃ h₀ : ℝ, 0 < h₀ ∧
    h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ → ∀ u, S.IsPotential P u → ∀ z ∈ S.times,
      IntegrableOn (fun Y => -u (joinSlot z (S.fiberMap z Y)) *
        S.density (joinSlot z (S.fiberMap z Y))) S.refSet ∧
      ∀ Y ∈ S.refSet, 0 ≤ -u (joinSlot z (S.fiberMap z Y)) *
        S.density (joinSlot z (S.fiberMap z Y)) := by
  obtain ⟨h₁, h10, h11, H1⟩ := exists_barrier hd hP
  obtain ⟨h₂, h20, h21, H2⟩ := exists_density_bounds hd hP
  refine ⟨min h₁ h₂, lt_min h10 h20, (min_le_left _ _).trans_lt h11, fun S hS u hu z hz => ?_⟩
  have hS1 := hS.mono_final (min_le_left _ _)
  have hS2 := hS.mono_final (min_le_right _ _)
  have hh := hS.h_pos
  have hb := hS.b_pos_final
  have hs : 0 < axisDist z := hb.trans hz.1
  obtain ⟨hm1, hm2, hm3⟩ := refSet_basic hP hS
  obtain ⟨D, hD, hDP, hbD, huD, -⟩ := hu.smooth
  have hwall : ∀ Y ∈ S.refSet, S.wall (joinSlot z (S.fiberMap z Y)) < 0 := fun Y hY => by
    rw [wall_fiberMap S hb.ne' hs.ne']
    exact hY.2
  have hbody : ∀ Y ∈ S.refSet, joinSlot z (S.fiberMap z Y) ∈ regionBody S.times S.wall :=
    fun Y hY => ⟨by rwa [timePart_joinSlot], (hwall Y hY).le⟩
  have hmap : ContinuousOn (fun Y => joinSlot z (S.fiberMap z Y)) S.refSet :=
    (continuousOn_fiberMap hS.chart z).mono hm3
  have hdc := (current_basic hd hP h21.le hS2).2.1.continuousOn
  have hbd : ∀ Y ∈ S.refSet, 0 ≤ -u (joinSlot z (S.fiberMap z Y)) ∧
      -u (joinSlot z (S.fiberMap z Y)) ≤ S.h⁻¹ ^ (10 * (d + 1)) ∧
      0 ≤ S.density (joinSlot z (S.fiberMap z Y)) ∧
      S.density (joinSlot z (S.fiberMap z Y)) ≤ S.h⁻¹ ^ (6 * (d + 1)) := fun Y hY => by
    have h1 := hu.nonpos _ (hbody Y hY)
    have h2 := H1 S hS1 u hu _ (hbody Y hY)
    have h3 := H2 S hS2 _ (hbody Y hY)
    have h4 : -1 ≤ S.wall (joinSlot z (S.fiberMap z Y)) := by
      rw [wall]
      have : 0 ≤ ‖slopeVar (joinSlot z (S.fiberMap z Y))‖ ^ 2 / S.w₀ ^ 2 +
        100 * ‖S.qVar (joinSlot z (S.fiberMap z Y))‖ ^ 2 := by positivity
      linarith
    have h5 : 0 < S.h⁻¹ ^ (10 * (d + 1)) := by positivity
    exact ⟨by linarith, by nlinarith, (pow_nonneg hh.le _).trans h3.1, h3.2⟩
  refine ⟨?_, fun Y hY => mul_nonneg (hbd Y hY).1 (hbd Y hY).2.2.1⟩
  refine IntegrableOn.of_bound hm2 (ContinuousOn.aestronglyMeasurable ?_ hm1)
    (S.h⁻¹ ^ (10 * (d + 1)) * S.h⁻¹ ^ (6 * (d + 1))) ?_
  · exact ((huD.continuousOn.comp hmap fun Y hY => hbD (hbody Y hY)).neg).mul
      (hdc.comp hmap fun Y hY => hDP (hbD (hbody Y hY)))
  · refine (ae_restrict_mem hm1).mono fun Y hY => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hbd Y hY
    rw [Real.norm_of_nonneg (mul_nonneg h1 h3)]
    exact mul_le_mul h2 h4 h3 (h1.trans h2)

end Setup

end ReverseSquareKnapp
