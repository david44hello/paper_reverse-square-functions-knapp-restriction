-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.PotentialExists
public import ReverseSquareKnapp.Energy.Barrier
public import ReverseSquareKnapp.Energy.FiberSize
public import ReverseSquareKnapp.Energy.Potential.Center

/-! # The potential of a setup: abstract hypotheses, size and lower bound of the energy -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

namespace Setup

/-- A potential, with the geometry of its setup, satisfies the hypotheses of the abstract energy
theorems. -/
theorem exists_solution (hd : 1 ≤ d) {P : Params} (hP : P.Valid) :
    ∃ V h₀ : ℝ, 0 ≤ V ∧ 0 < h₀ ∧ h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ → ∀ u, S.IsPotential P u →
      ∃ D ⊆ domain P, IsRegion S.times S.O S.ℓ D S.wall V ∧
        IsWallFunction S.times S.O S.ℓ D S.wall (S.h⁻¹ ^ (10 * (d + 1))) u ∧
        IsFiberSolution S.times S.O S.ℓ D S.wall S.back S.density S.lam u (nullVec S.L) := by
  obtain ⟨V, h₁, hV, hh₁, HV⟩ := exists_isRegion hd hP
  obtain ⟨C, h₂, hC, hh₂, HC⟩ := exists_fiber_bounds hd hP
  obtain ⟨h₃, hh₃, hh₃1, HD⟩ := exists_density_bounds hd hP
  obtain ⟨h₄, hh₄, -, HB⟩ := exists_barrier hd hP
  refine ⟨V, min (min h₁ h₂) (min h₃ h₄), hV, by positivity,
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt hh₃1), fun S hS u hu => ?_⟩
  have hh0 := hS.h_pos
  have hlt := hS.h_lt
  have hS₁ : S.Meets P h₁ := { hS with h_lt := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)) }
  have hS₂ : S.Meets P h₂ :=
    { hS with h_lt := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)) }
  have hS₃ : S.Meets P h₃ :=
    { hS with h_lt := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _)) }
  have hS₄ : S.Meets P h₄ :=
    { hS with h_lt := hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _)) }
  obtain ⟨D, hDo, hDP, hDb, huD, hup⟩ := hu.smooth
  obtain ⟨-, hBs, -, hBp⟩ := smooth_wall_back hS
  obtain ⟨-, hμs, -, hμp, -⟩ := current_basic hd hP hh₃1.le hS₃
  have hnull : ∀ x ∈ regionBody S.times S.wall, _ := fun x hx => null_line hP hS (hDP (hDb hx))
  refine ⟨D, hDP, HV S hS₁ D hDo hDP hDb fun x hx k => (hup x hx k).1,
    ⟨huD, hup, HB S hS₄ u hu, hu.nonpos⟩, ?_⟩
  exact
    { lam_pos := by unfold lam; positivity
      smooth_back := hBs.mono hDP
      periodic_back := fun x hx k => ⟨(hup x hx k).1, (hBp x (hDP hx) k).2⟩
      smooth_density := hμs.mono hDP
      periodic_density := fun x hx k => ⟨(hup x hx k).1, (hμp x (hDP hx) k).2⟩
      density_pos := fun x hx => (pow_pos hh0 _).trans_le (HD S hS₃ x hx).1
      back_pos := fun x hx => (hnull x hx).2.2.1
      back_fiber := fun x hx => by
        obtain ⟨-, -, -, -, v, hv, -, -⟩ := HC S hS₂ x hx
        exact ⟨v, hv⟩
      null_ne := fun x hx => (hnull x hx).1
      null_back := fun x hx => (hnull x hx).2.2.2.2.1
      null_hess := fun x hx => (hnull x hx).2.2.2.1
      null_grad := fun x hx => (hnull x hx).2.2.2.2.2.1
      posDef := hu.posDef
      det_eq := hu.det_eq }

/-- The energy and the depth are comparable. -/
theorem exists_energy_depth (hd : 1 ≤ d) {P : Params} (hP : P.Valid) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ → ∀ u, S.IsPotential P u →
      ∀ z ∈ S.times, S.energy u z ≤ S.depth u z ∧ S.depth u z ≤ 3 * S.energy u z := by
  obtain ⟨V, h₀, -, h0, h1, H⟩ := exists_solution hd hP
  refine ⟨h₀, h0, h1, fun S hS u hu z hz => ?_⟩
  obtain ⟨D, -, hreg, hw, hsol⟩ := H S hS u hu
  exact regionEnergy_bounds (by omega) hreg hw hsol hz

/-- The potential is bounded above on a ball about the center of the fiber. -/
theorem IsPotential.le_neg {P : Params} (hP : P.Valid) {S : Setup d} {h₂ h₃ C : ℝ} (hC : 1 ≤ C)
    (hS : S.Meets P h₃) (hh : S.h < 1) {u : Slot (d + 2) → ℝ} (hu : S.IsPotential P u) (hd : 1 ≤ d)
    (hS₂ : S.Meets P h₂)
    (HC : ∀ x ∈ regionBody S.times S.wall, ∃ v : Fin (d + 1) → ℍ[ℝ],
      fiberHess S.back x = qOuter v ∧ ∑ i, ‖v i‖ ^ 2 ≤ C * S.lam)
    (HD : ∀ x ∈ regionBody S.times S.wall, S.h ^ (51 * (d + 1)) ≤ S.density x)
    {z : Space 3} {Y₀ : Slot (d + 1)} {ϱ : ℝ} (hϱ : 0 < ϱ)
    (hball : ∀ Y ∈ Metric.closedBall Y₀ ϱ, joinSlot z Y ∈ regionBody S.times S.wall) :
    u (joinSlot z Y₀) ≤ -((12 * C)⁻¹ * S.h ^ (51 * (d + 1)) * ϱ ^ 2) := by
  have hh0 := hS.h_pos
  have h2le : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hC0 : 0 < C := by linarith
  have hlam : 1 ≤ S.lam := one_le_pow₀ ((one_le_inv₀ hh0).2 hh.le)
  obtain ⟨D, hDo, hDP, hDb, huD, -⟩ := hu.smooth
  obtain ⟨-, hBs, -, -⟩ := smooth_wall_back hS
  have hBD : ContDiffOn ℝ ∞ S.back D := hBs.mono hDP
  have hj := contDiff_joinSlot_right (n := d + 1) z
  have hslice : ∀ {f : Slot (d + 2) → ℝ}, ContDiffOn ℝ ∞ f D →
      ContDiffOn ℝ ∞ (fun Y => f (joinSlot z Y)) (Metric.closedBall Y₀ ϱ) := fun hf =>
    hf.comp hj.contDiffOn fun Y hY => hDb (hball Y hY)
  have hat : ∀ {f : Slot (d + 2) → ℝ}, ContDiffOn ℝ ∞ f D → ∀ Y ∈ Metric.ball Y₀ ϱ,
      ContDiffAt ℝ 2 f (joinSlot z Y) := fun hf Y hY =>
    (hf.contDiffAt (hDo.mem_nhds (hDb (hball Y (Metric.ball_subset_closedBall hY))))).of_le h2le
  set t : ℝ := (2 * C)⁻¹ * S.h ^ (51 * (d + 1)) with ht
  have ht0 : 0 < t := by positivity
  have hpow1 : S.h ^ (51 * (d + 1)) ≤ 1 := pow_le_one₀ hh0.le hh.le
  have ht1 : t ≤ 1 := by
    have h1 : (2 * C)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact mul_le_one₀ h1 (by positivity) hpow1
  have h6 : 6 * ((12 * C)⁻¹ * S.h ^ (51 * (d + 1))) = t := by
    rw [ht]
    field_simp
    ring
  refine le_neg_of_det_ball (m := d + 1) (by omega) (B := fun Y => S.back (joinSlot z Y))
    (u := fun Y => u (joinSlot z Y)) (g₀ := S.lam * S.h ^ (51 * (d + 1))) hϱ (by positivity)
    (((hslice hBD).mono Metric.ball_subset_closedBall).of_le h2le)
    (((hslice huD).mono Metric.ball_subset_closedBall).of_le h2le)
    (hslice huD).continuousOn (fun Y hY => hu.nonpos _ (hball Y hY)) ?_ ?_ ?_
  · intro Y hY
    rw [hessQ_joinSlot_add (hat hBD Y hY) (hat huD Y hY)]
    exact hu.posDef _ (hball Y (Metric.ball_subset_closedBall hY))
  · intro Y hY
    have hb := hball Y (Metric.ball_subset_closedBall hY)
    rw [hessQ_joinSlot_add (hat hBD Y hY) (hat huD Y hY), hu.det_eq _ hb]
    exact mul_le_mul_of_nonneg_left (HD _ hb) (by linarith)
  · intro Y hY
    have hb := hball Y (Metric.ball_subset_closedBall hY)
    obtain ⟨v, hv, hv2⟩ := HC _ hb
    rw [hessQ_joinSlot (hat hBD Y hY), hv, h6, mooreDet_qOuter_add_smul_one]
    have h7 : t ^ (d + 1) ≤ t := pow_le_of_le_one ht0.le ht1 (by omega)
    have h8 : t ^ d ≤ t := pow_le_of_le_one ht0.le ht1 (by omega)
    have h9 : 1 ≤ C * S.lam := one_le_mul_of_one_le_of_one_le hC hlam
    have h10 : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    calc t ^ (d + 1) + t ^ d * ∑ i, ‖v i‖ ^ 2 ≤ t * (C * S.lam) + t * (C * S.lam) := by
          refine add_le_add (h7.trans (le_mul_of_one_le_right ht0.le h9)) ?_
          exact mul_le_mul h8 hv2 h10 ht0.le
      _ = S.lam * S.h ^ (51 * (d + 1)) := by
          rw [ht]
          field_simp
          ring

theorem Meets.b_pos {S : Setup d} {P : Params} {h₀ : ℝ} (hS : S.Meets P h₀) : 0 < S.b :=
  Real.rpow_pos_of_pos hS.h_pos _

theorem Meets.b_le_one {S : Setup d} {P : Params} (hP : P.Valid) {h₀ : ℝ} (hS : S.Meets P h₀)
    (hh : S.h < 1) : S.b ≤ 1 :=
  Real.rpow_le_one hS.h_pos.le hh.le (by rw [hS.ε_eq]; linarith [hP.ε_lt])

theorem Meets.h_le_b {S : Setup d} {P : Params} (hP : P.Valid) {h₀ : ℝ} (hS : S.Meets P h₀)
    (hh : S.h < 1) : S.h ≤ S.b := by
  calc S.h = S.h ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ S.h ^ (1 - S.ε) := Real.rpow_le_rpow_of_exponent_ge hS.h_pos hh.le
        (by rw [hS.ε_eq]; linarith [hP.ε_pos])

/-- A ball of radius `c₁ b` inside one period of the fiber. -/
theorem exists_fiber_ball (d : ℕ) {P : Params} (hP : P.Valid) : ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ (h₀ : ℝ) (S : Setup d), S.Meets P h₀ → S.h < 1 → ∀ z ∈ S.times, ∃ Y₀ : Slot (d + 1),
      Metric.ball Y₀ (c₁ * S.b) ⊆ fiberSet S.O S.ℓ S.wall z := by
  obtain ⟨c₀, hc₀, -, H⟩ := exists_center_radius d hP
  have hℓ := hP.ℓ_pos
  refine ⟨min c₀ (P.ℓ / 2), by positivity, fun h₀ S hS hh z hz => ?_⟩
  set c₁ : ℝ := min c₀ (P.ℓ / 2) with hc₁
  have hb0 := hS.b_pos
  have hb1 := hS.b_le_one hP hh
  set x₀ : Space (d + 1) := S.O (WithLp.toLp 2 fun _ => P.ℓ / 2) with hx₀
  refine ⟨realVec x₀, fun Y hY => ?_⟩
  rw [mem_ball_iff_norm] at hY
  have h1 : ∀ i, ‖auxPart Y i‖ ≤ c₀ * S.b := by
    intro i
    have h2 : auxPart Y i = auxPart (Y - realVec x₀) i := by
      apply Complex.ext <;> simp [auxPart, realVec]
    rw [h2]
    exact (norm_auxPart_le _ i).trans (hY.le.trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hb0.le))
  refine ⟨mem_torusCell_iff.2 fun i => ?_, H h₀ S hS z hz Y h1⟩
  have h3 : posPart Y = posPart (Y - realVec x₀) + x₀ := by
    ext j
    simp [posPart, realVec]
  have h4 : S.O.symm (posPart Y) i = S.O.symm (posPart (Y - realVec x₀)) i + P.ℓ / 2 := by
    rw [h3, map_add, hx₀, S.O.symm_apply_apply]
    rfl
  have h5 : |S.O.symm (posPart (Y - realVec x₀)) i| < P.ℓ / 2 := by
    calc |S.O.symm (posPart (Y - realVec x₀)) i| ≤ ‖S.O.symm (posPart (Y - realVec x₀))‖ :=
          (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (p := 2) _ i)
      _ = ‖posPart (Y - realVec x₀)‖ := S.O.symm.norm_map _
      _ ≤ ‖Y - realVec x₀‖ := norm_posPart_le _
      _ < c₁ * S.b := hY
      _ ≤ P.ℓ / 2 * 1 := by
          gcongr
          exact min_le_right _ _
      _ = P.ℓ / 2 := mul_one _
  rw [h4, hS.ℓ_eq, mem_Ico]
  constructor <;> linarith [abs_lt.1 h5]

/-- A polynomial lower bound of the energy. -/
theorem exists_energy_lower (hd : 1 ≤ d) {P : Params} (hP : P.Valid) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ < 1 ∧ ∀ S : Setup d, S.Meets P h₀ → ∀ u, S.IsPotential P u →
      ∀ z ∈ S.times, S.h ^ (200 * (d + 1)) ≤ S.energy u z := by
  obtain ⟨V, h₁, hV, hh₁, hh₁1, HV⟩ := exists_solution hd hP
  obtain ⟨C, h₂, hC, hh₂, HC⟩ := exists_fiber_bounds hd hP
  obtain ⟨h₃, hh₃, hh₃1, HD⟩ := exists_density_bounds hd hP
  obtain ⟨c₁, hc₁, HY⟩ := exists_fiber_ball d hP
  have hC0 : 0 < C := by linarith
  set v : ℝ := volume.real (Metric.ball (0 : Slot (d + 1)) 1) with hv
  have hv0 : 0 < v := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  set κ : ℝ := 1 / 3 * ((12 * C)⁻¹ * (c₁ / 4) ^ 2 * ((c₁ / 4) ^ ((d + 1) * 3) * v)) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨min (min h₁ h₂) (min h₃ κ), by positivity,
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt hh₁1), fun S hS u hu z hz => ?_⟩
  have hh0 := hS.h_pos
  have hlt := hS.h_lt
  have hS₁ : S.Meets P h₁ := { hS with h_lt := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)) }
  have hS₂ : S.Meets P h₂ :=
    { hS with h_lt := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)) }
  have hS₃ : S.Meets P h₃ :=
    { hS with h_lt := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _)) }
  have hhκ : S.h ≤ κ := hlt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hh1 : S.h < 1 := hS₁.h_lt.trans hh₁1
  obtain ⟨D, -, hreg, hw, hsol⟩ := HV S hS₁ u hu
  have hED := (regionEnergy_bounds (by omega) hreg hw hsol hz).2
  obtain ⟨Y₀, hY₀⟩ := HY _ S hS hh1 z hz
  set ϱ : ℝ := c₁ * S.b / 4 with hϱ
  have hb0 := hS.b_pos
  have hϱ0 : 0 < ϱ := by positivity
  have hbody : ∀ Y ∈ fiberSet S.O S.ℓ S.wall z, joinSlot z Y ∈ regionBody S.times S.wall :=
    fun Y hY => ⟨by rw [timePart_joinSlot]; exact hz, hY.2.le⟩
  set c : ℝ := (12 * C)⁻¹ * S.h ^ (51 * (d + 1)) * ϱ ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hup : ∀ Y ∈ Metric.ball Y₀ ϱ, u (joinSlot z Y) ≤ -c := by
    intro Y hY
    refine hu.le_neg hP hC hS₃ hh1 hd hS₂ (fun x hx => ?_) (fun x hx => (HD S hS₃ x hx).1) hϱ0
      fun Y' hY' => hbody Y' (hY₀ ?_)
    · obtain ⟨-, -, -, -, w, hw1, -, hw2⟩ := HC S hS₂ x hx
      exact ⟨w, hw1, hw2⟩
    · rw [Metric.mem_ball] at hY ⊢
      rw [Metric.mem_closedBall] at hY'
      have h1 := dist_triangle Y' Y Y₀
      have h2 : c₁ * S.b = 4 * ϱ := by rw [hϱ]; ring
      linarith
  have hsub : Metric.ball Y₀ ϱ ⊆ fiberSet S.O S.ℓ S.wall z := by
    refine (Metric.ball_subset_ball ?_).trans hY₀
    have h2 : c₁ * S.b = 4 * ϱ := by rw [hϱ]; ring
    linarith
  have hcont : ContinuousOn (fun x => -u x * S.density x) D :=
    hw.smooth.continuousOn.neg.mul hsol.smooth_density.continuousOn
  have hint := hreg.integrableOn_fiberSet hz hcont
  have hmeas : MeasurableSet (fiberSet S.O S.ℓ S.wall z) := by
    have h1 := (hreg.isCompact_closedFiber hz).isClosed
    have h2 : fiberSet S.O S.ℓ S.wall z = {Y | posPart Y ∈ torusCell S.O S.ℓ} ∩
        ((fun Y => joinSlot z Y) ⁻¹' D ∩ (fun Y => S.wall (joinSlot z Y)) ⁻¹' Iio 0) := by
      ext Y
      exact ⟨fun hY => ⟨hY.1, hreg.subset (hbody Y hY), hY.2⟩, fun hY => ⟨hY.1, hY.2.2⟩⟩
    rw [h2]
    have h3 : Continuous (posPart : Slot (d + 1) → Space (d + 1)) := by
      unfold posPart
      fun_prop
    refine (h3.measurable (measurableSet_torusCell _ _)).inter ?_
    have hj := (contDiff_joinSlot_right (n := d + 1) z).continuous
    exact ((hreg.smooth.continuousOn.comp hj.continuousOn fun _ hY => hY).isOpen_inter_preimage
      (hreg.isOpen.preimage hj) isOpen_Iio).measurableSet
  have hnonneg : ∀ Y ∈ fiberSet S.O S.ℓ S.wall z,
      0 ≤ -u (joinSlot z Y) * S.density (joinSlot z Y) := fun Y hY =>
    mul_nonneg (neg_nonneg.2 (hu.nonpos _ (hbody Y hY))) (hsol.density_pos _ (hbody Y hY)).le
  have hX : c * S.h ^ (51 * (d + 1)) * volume.real (Metric.ball Y₀ ϱ) ≤
      regionDepth S.O S.ℓ S.wall S.density u z := by
    refine (setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne
      (fun Y hY => ?_) (hint.mono_set hsub)).trans
      (setIntegral_mono_set hint ((ae_restrict_mem hmeas).mono hnonneg) hsub.eventuallyLE)
    have h1 := hup Y hY
    have h2 := (HD S hS₃ _ (hbody Y (hsub hY))).1
    exact mul_le_mul (by linarith) h2 (by positivity) (by linarith)
  have hvol : volume.real (Metric.ball Y₀ ϱ) = ϱ ^ ((d + 1) * 3) * v := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume Y₀ hϱ0, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    rfl
  have hϱh : c₁ / 4 * S.h ≤ ϱ := by
    rw [hϱ]
    have := hS.h_le_b hP hh1
    nlinarith
  have hlow : 3 * κ * S.h ^ (105 * (d + 1) + 2) ≤
      c * S.h ^ (51 * (d + 1)) * volume.real (Metric.ball Y₀ ϱ) := by
    rw [hvol, hc]
    calc 3 * κ * S.h ^ (105 * (d + 1) + 2) = (12 * C)⁻¹ * S.h ^ (51 * (d + 1)) *
          (c₁ / 4 * S.h) ^ 2 * S.h ^ (51 * (d + 1)) * ((c₁ / 4 * S.h) ^ ((d + 1) * 3) * v) := by
          rw [hκ, mul_pow, mul_pow]
          have h1 : S.h ^ (105 * (d + 1) + 2) = S.h ^ (51 * (d + 1)) * S.h ^ 2 *
              S.h ^ (51 * (d + 1)) * S.h ^ ((d + 1) * 3) := by
            rw [← pow_add, ← pow_add, ← pow_add]
            congr 1
            ring
          rw [h1]
          ring
      _ ≤ _ := by gcongr
  have hpow : S.h ^ (200 * (d + 1)) ≤ κ * S.h ^ (105 * (d + 1) + 2) := by
    have h1 : S.h ^ (200 * (d + 1)) = S.h ^ (95 * (d + 1) - 2) * S.h ^ (105 * (d + 1) + 2) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h1]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hhκ) (by positivity)
    exact pow_le_of_le_one hh0.le hh1.le (by omega)
  change S.h ^ (200 * (d + 1)) ≤ regionEnergy S.O S.ℓ S.wall S.back S.density S.lam u z
  linarith [hlow.trans (hX.trans hED)]

end Setup

end ReverseSquareKnapp
