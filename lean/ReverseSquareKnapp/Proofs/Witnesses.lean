-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Defs.Core
public import ReverseSquareKnapp.Defs.PaperInterfaces
public import ReverseSquareKnapp.Proofs.Section8Algebra

@[expose] public section

namespace ReverseSquareKnapp.Proofs

open ReverseSquareKnapp

/-- Elementary abstract witness for `TangentCurrentSystem`. -/
noncomputable def witnessTangentCurrent : TangentCurrentSystem where
  n := 2
  hn := le_rfl
  ε := 1 / 8
  hε0 := by norm_num
  hε1 := by norm_num
  K := 0
  DefectSym := Unit
  ModeData := Unit
  zeroMode := ()
  symNorm := fun _ _ => 0
  symSupported := fun _ _ => True
  evalPair := fun _ _ => 0
  h_eval_zero := fun _ => rfl
  scaledDivError := fun _ _ _ _ => 0
  defectSym := fun _ _ _ i => i.elim0
  quadSymNorm := fun _ _ _ _ i => i.elim0
  productRuleHolds := fun _ => True
  currentPSD := True
  currentTangent := True
  h_psd_from_outer := fun _ => trivial
  h_tangent_from_dPhi := fun _ => trivial
  h_product_rule := fun _ _ => trivial
  h_sym_supported := fun _ _ _ i _ _ _ _ => i.elim0
  h_oai_quad_conservation := fun _ _ _ _ i => i.elim0
  h_taylor_diff := fun _ => ⟨1, by norm_num, fun _ _ _ i _ _ _ _ => i.elim0⟩
  h_gaussian_tail := fun _ => ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ => by simp⟩

/-- Elementary abstract witness for `AngularAveragingSystem`. -/
def witnessAngularAveraging : AngularAveragingSystem where
  n := 2
  hn := le_rfl
  Input := Unit
  Mode := Unit
  lpNorm := fun _ => 0
  avgInputLpHalf := fun _ _ _ => 0
  intLpSq := fun _ _ _ => 0
  mhLpHalf := fun _ _ _ => 0
  radialWeightIntegral := fun _ _ => 0
  schurConvFactor := fun _ _ _ => 0
  mhPointwise := fun _ _ _ => 0
  atomConvPointwise := fun _ _ => 0
  bilinearAvgError := fun _ _ _ _ _ _ _ => 0
  h_lp_nonneg := fun _ => le_rfl
  h_mh_nonneg := fun _ _ _ => le_rfl
  h_rad_nonneg := fun _ _ => le_rfl
  h_schur_nonneg := fun _ _ _ => le_rfl
  h_minkowski := fun _ _ _ _ _ _ _ => ⟨le_rfl, le_rfl⟩
  h_atom_lower := fun _ _ _ _ _ _ _ => le_rfl
  h_multiplier_factor := fun _ => ⟨1, by norm_num, fun _ _ _ _ _ _ _ => by simp⟩
  h_radial_integral_bound := fun _ _ _ =>
    ⟨fun h3 _ => by omega,
     fun _ => ⟨1, by norm_num, fun h hh _ => by positivity⟩⟩
  h_fourier_inversion_factor :=
    ⟨1, by norm_num, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp⟩
  h_schur_conv_bound := fun _ _ _ _ =>
    ⟨1, by norm_num, fun h δ hh _ hδ _ => by
      have hδ0 : 0 < δ := lt_of_lt_of_le (pow_pos hh 2) hδ
      positivity⟩

/-- Elementary abstract witness for `AnnulusDriftSystem`. -/
def witnessAnnulusDrift : AnnulusDriftSystem where
  EnergyFn := Unit
  WeakDrift := fun _ _ _ => True
  obsIntegral := fun _ _ => 0
  bandIntegral := fun _ _ => 0
  initSup := fun _ _ _ => 0
  h_obs_nonneg := fun _ _ => le_rfl
  h_band_nonneg := fun _ _ => le_rfl
  h_sup_nonneg := fun _ _ _ => le_rfl
  h_outward_test := fun _ _ _ _ _ _ _ _ _ _ _ =>
    ⟨1, 1, by norm_num, by norm_num, fun _ _ _ _ _ _ _ _ => by simp⟩
  h_inward_test := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    ⟨1, 1, by norm_num, by norm_num, fun _ _ _ _ _ _ _ _ => by simp⟩

/-- Elementary abstract witness for `PeriodicEnergySystem`. -/
noncomputable def witnessPeriodicEnergy : PeriodicEnergySystem where
  n := 2
  hn := le_rfl
  drift := witnessAnnulusDrift
  PeriodicData := fun _ _ => Unit
  NormalizedGroup := fun _ _ => Unit
  smoothWaveLp := fun _ => 0
  squareFnLp := fun _ => 0
  chartWaveLp := fun _ _ => 0
  groupSqFnLp := fun _ => 0
  coherentEnergy := fun _ _ _ => ()
  diagonalEnergy := fun _ _ _ => ()
  scaledDiagonalEnergy := fun _ _ _ _ => ()
  initialPStarIntegral := fun _ _ _ => 0
  finalFiberFactor := fun h b =>
    h ^ (2 : ℝ) * b ^ (2 * (transverseDim 2 : ℝ)) *
      (h * b) ^ (-(transverseDim 2 : ℝ) * criticalExp 2 / 2)
  h_wave_nonneg := fun _ => le_rfl
  h_sq_nonneg := fun _ => le_rfl
  h_chart_nonneg := fun _ _ => le_rfl
  h_group_sq_nonneg := fun _ => le_rfl
  h_pstar_nonneg := fun _ _ _ => le_rfl
  h_energies_weak_drift := fun _ _ _ _ _ _ _ _ _ =>
    ⟨1, 1, by norm_num, by norm_num, fun _ _ _ _ => ⟨trivial, trivial⟩⟩
  h_middle_packing_mono := fun _ _ _ _ _ _ _ _ _ _ _ _ =>
    ⟨1, 1, le_rfl, by norm_num, fun _ _ _ _ => le_rfl⟩
  h_energy_scaling_band := fun _ _ _ _ _ _ _ _ _ _ _ => by
    change (0 : ℝ) ≤ _ * 0
    simp
  m_init := 0
  hm_init := le_rfl
  h_initial_pstar_barrier := fun _ _ _ _ _ _ _ _ _ _ _ =>
    ⟨1, 1, by norm_num, by norm_num, fun _ _ _ _ => by
      change (0 : ℝ) ≤ _ * 0
      simp⟩
  m_vec := 0
  hm_vec := le_rfl
  h_initial_pstar_to_sq := fun _ _ _ _ _ _ _ _ _ =>
    ⟨1, 1, by norm_num, by norm_num, fun h _ hh _ => by positivity⟩
  m_fin := 0
  hm_fin := le_rfl
  h_final_fiber_eq := fun _ _ _ _ => rfl
  h_final_barrier_raw := fun _ _ _ _ _ _ _ _ _ =>
    ⟨1, 1, by norm_num, by norm_num, fun h _ _ _ => by
      have hp : criticalExp 2 ≠ 0 := by
        unfold criticalExp
        norm_num
      change 1 * (h ^ _) ^ (2 : ℝ) * h ^ (0 * _) * _ * (0 : ℝ) ^ (criticalExp 2) ≤
        (h ^ _) ^ (-2 : ℝ) * 0
      simp [Real.zero_rpow hp]⟩
  h_taylor_and_grouping := fun _ _ _ _ _ _ =>
    ⟨1, by norm_num, fun _ _ _ _ => Or.inl rfl⟩
  h_large_h_bound := fun _ _ _ _ _ =>
    ⟨1, by norm_num, fun _ _ _ _ => by simp⟩

/-- Elementary abstract witness for `ReverseSquareFunctionSystem`. -/
noncomputable def witnessReverseSquareFunction : ReverseSquareFunctionSystem where
  periodic := witnessPeriodicEnergy
  FreeData := Unit
  SectorData := Unit
  ConeData := Unit
  SurfaceData := Unit
  freeWaveNorm := fun _ _ _ => 0
  freeSqNorm := fun _ _ => 0
  sectorSumNorm := fun _ _ _ => 0
  sectorSqNorm := fun _ _ => 0
  coneSumNorm := fun _ _ _ => 0
  coneSqNorm := fun _ _ => 0
  surfaceSumNorm := fun _ _ _ => 0
  surfaceSqNorm := fun _ _ => 0
  h_free_nonneg := fun _ _ _ => ⟨le_rfl, le_rfl⟩
  h_sector_nonneg := fun _ _ _ => ⟨le_rfl, le_rfl⟩
  h_cone_nonneg := fun _ _ _ => ⟨le_rfl, le_rfl⟩
  h_surface_nonneg := fun _ _ _ => ⟨le_rfl, le_rfl⟩
  h_period_removal := fun _ _ _ _ _ _ _ _ => ⟨1, by norm_num, fun _ _ _ _ => by simp⟩
  h_temporal_reproduction := fun _ _ _ _ _ _ _ _ _ => ⟨1, by norm_num, fun _ _ _ _ => by simp⟩
  h_cone_chart_cover := fun _ _ _ _ _ _ _ _ => ⟨1, by norm_num, fun _ _ _ _ => by simp⟩
  h_section_reduction := fun _ _ _ _ _ _ _ _ => ⟨1, by norm_num, fun _ _ _ _ => by simp⟩
  h_plancherel_overlap_sq := ⟨1, by norm_num, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp⟩
  h_spatial_interpolation := fun _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    ⟨1, by norm_num, fun _ _ _ _ => by simp⟩

/-- Antitonicity (weak) of `lorentzInvExp` on `[1, ∞]`. -/
private lemma lorentzInvExp_anti {u w : ENNReal} (hu : 1 ≤ u) (huw : u ≤ w) :
    lorentzInvExp w ≤ lorentzInvExp u := by
  rcases eq_or_lt_of_le huw with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (lorentzInvExp_strictAnti_of_lt hu hlt)

/-- Non-vacuous abstract witness for `KnappBoundarySystem` (with `hasNonemptyInterior := True`). -/
def witnessKnappBoundary : KnappBoundarySystem where
  n := 2
  hn := le_rfl
  hasNonemptyInterior := True
  UniformRescaledDiag := fun _ => True
  UniformLocalPc := True
  UniformBilinear := fun _ _ => True
  RestrictedPatchBound := fun _ _ => True
  PatchLorentzBounded := fun _ u _ w M => u ≤ w ∧ 1 ≤ M
  ConeLorentzBounded := fun _ u _ w M => u ≤ w ∧ 1 ≤ M
  h_chen_local_dichotomy := fun _ => trivial
  h_chung_local_to_global := fun _ _ _ _ => trivial
  h_tvv_bilinear := trivial
  h_trivial_bilinear := trivial
  h_diag_to_bilinear := fun _ _ _ => trivial
  h_bilinear_interp := fun _ _ _ _ _ _ _ _ _ => trivial
  h_dyadic_summation := fun _ _ _ _ _ _ _ => trivial
  h_real_interp_patch := fun _ _ _ _ _ _ _ _ u _ => ⟨1, by norm_num, le_rfl, le_rfl⟩
  h_lorentz_mono_patch := fun _ _ _ u w _ huw _ => ⟨1, by norm_num, huw, le_rfl⟩
  h_lorentz_mono_cone := fun _ _ _ u w _ huw _ => ⟨1, by norm_num, huw, le_rfl⟩
  h_nicola_slicing := fun q _ _ haq _ _ _ =>
    ⟨1, by norm_num, ENNReal.ofReal_le_ofReal (le_of_lt haq), le_rfl⟩
  h_real_interp_cone := fun _ _ _ _ _ _ _ _ _ _ u _ => ⟨1, by norm_num, le_rfl, le_rfl⟩
  h_knapp_test_family_patch := fun _ _ M u w _ hu _ _ ⟨huw, hM1⟩ => by
    refine ⟨1, 1, by norm_num, by norm_num, fun J hJ => ?_⟩
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    have h_inv : lorentzInvExp w ≤ lorentzInvExp u := lorentzInvExp_anti hu huw
    have hpow : (J : ℝ) ^ (lorentzInvExp w) ≤ (J : ℝ) ^ (lorentzInvExp u) :=
      Real.rpow_le_rpow_of_exponent_le hJ1 h_inv
    have hJu_nonneg : 0 ≤ (J : ℝ) ^ (lorentzInvExp u) :=
      Real.rpow_nonneg (by linarith) _
    nlinarith
  h_knapp_test_family_cone := fun _ _ M u w _ hu _ _ ⟨huw, hM1⟩ => by
    refine ⟨1, 1, by norm_num, by norm_num, fun J hJ => ?_⟩
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    have h_inv : lorentzInvExp w ≤ lorentzInvExp u := lorentzInvExp_anti hu huw
    have hpow : (J : ℝ) ^ (lorentzInvExp w) ≤ (J : ℝ) ^ (lorentzInvExp u) :=
      Real.rpow_le_rpow_of_exponent_le hJ1 h_inv
    have hJu_nonneg : 0 ≤ (J : ℝ) ^ (lorentzInvExp u) :=
      Real.rpow_nonneg (by linarith) _
    nlinarith

/-- Abstract non-vacuity witnesses showing logical consistency of all six explicit interface
structures (abstract models only; not constructions of the analytic PDE or Fourier operators). -/
theorem interfaces_nonvacuous :
    Nonempty TangentCurrentSystem ∧
    Nonempty AngularAveragingSystem ∧
    Nonempty AnnulusDriftSystem ∧
    Nonempty PeriodicEnergySystem ∧
    Nonempty ReverseSquareFunctionSystem ∧
    Nonempty KnappBoundarySystem :=
  ⟨⟨witnessTangentCurrent⟩,
   ⟨witnessAngularAveraging⟩,
   ⟨witnessAnnulusDrift⟩,
   ⟨witnessPeriodicEnergy⟩,
   ⟨witnessReverseSquareFunction⟩,
   ⟨witnessKnappBoundary⟩⟩

end ReverseSquareKnapp.Proofs
