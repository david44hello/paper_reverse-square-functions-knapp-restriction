-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.Basic

/-! # Volumes of plates and of intersections of two plates

All sets are compared with boxes in the coordinates of a suitable orthonormal basis.
-/

@[expose] public section

namespace ReverseSquareKnapp

namespace Plates

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

/-- The volume of a box in the coordinates of an orthonormal basis. -/
lemma volume_box {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (Space n)) (lo hi : Fin n → ℝ) :
    volume {y : Space n | ∀ i, lo i ≤ ⟪b i, y⟫ ∧ ⟪b i, y⟫ ≤ hi i}
      = ∏ i, ENNReal.ofReal (hi i - lo i) := by
  have hset : {y : Space n | ∀ i, lo i ≤ ⟪b i, y⟫ ∧ ⟪b i, y⟫ ≤ hi i}
      = b.repr ⁻¹' ((fun z : Space n => (WithLp.ofLp z : Fin n → ℝ)) ⁻¹' (Icc lo hi)) := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, OrthonormalBasis.repr_apply_apply]
    exact forall_and
  have hmeas : MeasurableSet ((fun z : Space n => (WithLp.ofLp z : Fin n → ℝ)) ⁻¹' (Icc lo hi)) :=
    (PiLp.volume_preserving_ofLp (Fin n)).measurable measurableSet_Icc
  rw [hset, b.measurePreserving_repr.measure_preimage hmeas.nullMeasurableSet,
    (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]

/-- A unit vector is the first vector of an orthonormal basis. -/
lemma exists_basis_one {n : ℕ} (i₀ : Fin n) (θ : Space n) (hθ : ‖θ‖ = 1) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (Space n), b i₀ = θ := by
  have hv : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict fun _ => θ) := by
    refine ⟨fun i => by simpa using hθ, fun i j hij => ?_⟩
    exact absurd (Subsingleton.elim i j) hij
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb i₀ rfl⟩

/-- Two orthonormal vectors are the first vectors of an orthonormal basis. -/
lemma exists_basis_two {n : ℕ} (i₀ i₁ : Fin n) (h01 : i₀ ≠ i₁) (θ ω : Space n) (hθ : ‖θ‖ = 1)
    (hω : ‖ω‖ = 1) (hθω : ⟪θ, ω⟫ = 0) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (Space n), b i₀ = θ ∧ b i₁ = ω := by
  have hv : Orthonormal ℝ (({i₀, i₁} : Set (Fin n)).domRestrict
      fun i => if i = i₀ then θ else ω) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · simp only [domRestrict_apply]
      split_ifs <;> assumption
    · obtain ⟨i, hi⟩ := i
      obtain ⟨j, hj⟩ := j
      have hij' : i ≠ j := fun h => hij (Subtype.ext h)
      simp only [domRestrict_apply]
      rcases hi with rfl | hi <;> rcases hj with rfl | hj
      · exact absurd rfl hij'
      · rw [ite_eq_left rfl, ite_eq_right hij'.symm]; exact hθω
      · rw [ite_eq_right hij', ite_eq_left rfl, real_inner_comm]; exact hθω
      · exact absurd (hi.trans hj.symm) hij'
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b, ?_, ?_⟩
  · rw [hb i₀ (by simp), ite_eq_left rfl]
  · rw [hb i₁ (by simp), ite_eq_right h01.symm]

lemma volume_plate_le {n : ℕ} (hn : 2 ≤ n) (θ : Space n) (hθ : ‖θ‖ = 1) (δ : ℝ) :
    volume {x : Space n | ‖x‖ ≤ 1 ∧ |⟪x, θ⟫| ≤ δ} ≤ ENNReal.ofReal (2 ^ n * δ) := by
  have h0 : 0 < n := by omega
  obtain ⟨b, hb⟩ := exists_basis_one ⟨0, h0⟩ θ hθ
  set i₀ : Fin n := ⟨0, h0⟩ with hi₀
  calc volume {x : Space n | ‖x‖ ≤ 1 ∧ |⟪x, θ⟫| ≤ δ}
      ≤ volume {y : Space n | ∀ i, -(if i = i₀ then δ else 1) ≤ ⟪b i, y⟫ ∧
          ⟪b i, y⟫ ≤ (if i = i₀ then δ else 1)} := by
        refine measure_mono fun x hx i => ?_
        rw [← abs_le]
        split_ifs with hi
        · rw [hi, hb, real_inner_comm]; exact hx.2
        · refine (abs_real_inner_le_norm _ _).trans ?_
          rw [b.orthonormal.1 i, one_mul]; exact hx.1
    _ = ENNReal.ofReal (2 ^ n * δ) := by
        rw [volume_box, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
          Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal 2)]
        · rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num), ite_eq_left rfl,
            ← ENNReal.ofReal_mul' (by positivity)]
          congr 1
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          ring
        · intro i hi
          rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
          norm_num

lemma le_volume_plate {n : ℕ} (hn : 2 ≤ n) (θ : Space n) (hθ : ‖θ‖ = 1) (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ENNReal.ofReal ((2 / n) ^ n * δ) ≤ volume {x : Space n | ‖x‖ ≤ 1 ∧ |⟪x, θ⟫| ≤ δ} := by
  have h0 : 0 < n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨b, hb⟩ := exists_basis_one ⟨0, h0⟩ θ hθ
  set i₀ : Fin n := ⟨0, h0⟩ with hi₀
  calc ENNReal.ofReal ((2 / n) ^ n * δ)
      = volume {y : Space n | ∀ i, -(if i = i₀ then δ / n else 1 / n) ≤ ⟪b i, y⟫ ∧
          ⟪b i, y⟫ ≤ (if i = i₀ then δ / n else 1 / n)} := by
        rw [volume_box, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
          Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal (2 / n))]
        · rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity), ite_eq_left rfl,
            ← ENNReal.ofReal_mul' (by positivity)]
          congr 1
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          ring
        · intro i hi
          rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
          congr 1; ring
    _ ≤ volume {x : Space n | ‖x‖ ≤ 1 ∧ |⟪x, θ⟫| ≤ δ} := by
        refine measure_mono fun x hx => ⟨?_, ?_⟩
        · have hb1 : ∀ i, ⟪b i, x⟫ ^ 2 ≤ 1 / (n : ℝ) := by
            intro i
            have h1 : |⟪b i, x⟫| ≤ 1 / n := by
              refine (abs_le.2 (hx i)).trans ?_
              split_ifs
              · gcongr
              · exact le_rfl
            have h2 : (1 : ℝ) / n ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            calc ⟪b i, x⟫ ^ 2 = |⟪b i, x⟫| * |⟪b i, x⟫| := by rw [← sq_abs, sq]
              _ ≤ 1 / n * 1 := by gcongr; exact h1.trans h2
              _ = 1 / n := mul_one _
          have h3 : ‖x‖ ^ 2 ≤ 1 := by
            rw [← b.sum_sq_inner_right x]
            calc ∑ i, ⟪b i, x⟫ ^ 2 ≤ ∑ _i : Fin n, 1 / (n : ℝ) := Finset.sum_le_sum fun i _ => hb1 i
              _ = 1 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp
          exact (sq_le_one_iff₀ (norm_nonneg _)).1 h3
        · have h1 := abs_le.2 (hx i₀)
          rw [ite_eq_left rfl, hb, real_inner_comm] at h1
          refine h1.trans (div_le_self hδ.le (by linarith))

/-- Two translated plates of thickness `δ` whose normals have angle with sine `a` overlap in volume
at most `C δ² / a`. -/
lemma volume_overlap_le {n : ℕ} (hn : 2 ≤ n) (θ ν : Space n) (hν : ‖ν‖ = 1)
    (δ a : ℝ) (hδ : 0 < δ) (ha : 0 < a) (haeq : ‖θ - ⟪θ, ν⟫ • ν‖ = a) (hc : |⟪θ, ν⟫| ≤ 1)
    (p q : Space n) :
    volume {y : Space n | (‖y - p‖ ≤ 1 ∧ |⟪y - p, θ⟫| ≤ δ) ∧ |⟪y - q, ν⟫| ≤ δ}
      ≤ ENNReal.ofReal (2 ^ (n + 1) * (δ ^ 2 / a)) := by
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  set c : ℝ := ⟪θ, ν⟫ with hcdef
  set ω : Space n := a⁻¹ • (θ - c • ν) with hω
  have hω1 : ‖ω‖ = 1 := by
    rw [hω, norm_smul, haeq, norm_inv, Real.norm_of_nonneg ha.le, inv_mul_cancel₀ ha.ne']
  have hων : ⟪ν, ω⟫ = 0 := by
    rw [hω, inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hν,
      real_inner_comm, ← hcdef]
    ring
  have h01 : (⟨0, h0⟩ : Fin n) ≠ ⟨1, h1⟩ := by simp
  obtain ⟨b, hb0, hb1⟩ := exists_basis_two ⟨0, h0⟩ ⟨1, h1⟩ h01 ν ω hν hω1 hων
  set i₀ : Fin n := ⟨0, h0⟩ with hi₀
  set i₁ : Fin n := ⟨1, h1⟩ with hi₁
  set m : ℝ := a⁻¹ * (⟪p, θ⟫ - c * ⟪q, ν⟫) with hm
  let ctr : Fin n → ℝ := fun i => if i = i₀ then ⟪q, ν⟫ else if i = i₁ then m else ⟪b i, p⟫
  let rad : Fin n → ℝ := fun i => if i = i₀ then δ else if i = i₁ then 2 * δ / a else 1
  calc volume {y : Space n | (‖y - p‖ ≤ 1 ∧ |⟪y - p, θ⟫| ≤ δ) ∧ |⟪y - q, ν⟫| ≤ δ}
      ≤ volume {y : Space n | ∀ i, ctr i - rad i ≤ ⟪b i, y⟫ ∧ ⟪b i, y⟫ ≤ ctr i + rad i} := by
        refine measure_mono fun y hy i => ?_
        obtain ⟨⟨hy1, hy2⟩, hy3⟩ := hy
        suffices h : |⟪b i, y⟫ - ctr i| ≤ rad i by
          rw [abs_le] at h
          constructor <;> linarith [h.1, h.2]
        simp only [ctr, rad]
        rw [inner_sub_left] at hy2 hy3
        split_ifs with hi hi'
        · rw [hi, hb0, real_inner_comm]; exact hy3
        · rw [hi', hb1]
          have hexp : ⟪ω, y⟫ - m = a⁻¹ * ((⟪y, θ⟫ - ⟪p, θ⟫) - c * (⟪y, ν⟫ - ⟪q, ν⟫)) := by
            rw [hω, hm, inner_smul_left, inner_sub_left, inner_smul_left, real_inner_comm θ y,
              real_inner_comm ν y]
            simp only [conj_trivial]
            ring
          rw [hexp, abs_mul, abs_of_pos (inv_pos.2 ha), div_eq_inv_mul]
          refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 ha).le
          refine (abs_sub _ _).trans ?_
          rw [abs_mul]
          have h5 : |c| * |⟪y, ν⟫ - ⟪q, ν⟫| ≤ 1 * δ :=
            mul_le_mul hc hy3 (abs_nonneg _) zero_le_one
          linarith
        · rw [← inner_sub_right]
          refine (abs_real_inner_le_norm _ _).trans ?_
          rw [b.orthonormal.1 i, one_mul]; exact hy1
    _ = ENNReal.ofReal (2 ^ (n + 1) * (δ ^ 2 / a)) := by
        have hmem : i₁ ∈ Finset.univ.erase i₀ :=
          Finset.mem_erase.2 ⟨h01.symm, Finset.mem_univ _⟩
        rw [volume_box, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase _ _ hmem,
          Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal 2)]
        · rw [Finset.prod_const, Finset.card_erase_of_mem hmem,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num)]
          have e0 : rad i₀ = δ := by simp [rad]
          have e1 : rad i₁ = 2 * δ / a := by simp [rad, h01.symm]
          rw [show ctr i₀ + rad i₀ - (ctr i₀ - rad i₀) = 2 * rad i₀ by ring,
            show ctr i₁ + rad i₁ - (ctr i₁ - rad i₁) = 2 * rad i₁ by ring, e0, e1,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
          simp only [show k + 2 - 1 - 1 = k by omega]
          ring
        · intro i hi
          have hi1 := Finset.ne_of_mem_erase hi
          have hi0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
          have e2 : rad i = 1 := by simp [rad, hi0, hi1]
          rw [show ctr i + rad i - (ctr i - rad i) = 2 * rad i by ring, e2, mul_one]

/-- The dyadic scale comparable to the larger one of the thickness and the angle. -/
lemma exists_scale (δ a : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ha1 : a ≤ 1) (N : ℕ)
    (hN : 1 ≤ 2 ^ N * δ) :
    ∃ k ≤ N, a ≤ min 1 (2 ^ k * δ) ∧ min 1 (2 ^ k * δ) ≤ 2 * max a δ := by
  classical
  have hex : ∃ k : ℕ, a ≤ min 1 (2 ^ k * δ) := ⟨N, le_min ha1 (ha1.trans hN)⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (le_min ha1 (ha1.trans hN)), Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h, pow_zero, one_mul]
    refine (min_le_right _ _).trans ?_
    linarith [le_max_right a δ]
  · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hlt := Nat.find_min hex (m := j) (by omega)
    rw [not_le, min_lt_iff] at hlt
    rw [hj]
    refine (min_le_right _ _).trans ?_
    rcases hlt with hlt | hlt
    · linarith
    · rw [pow_succ]
      linarith [le_max_left a δ]

end Plates

end ReverseSquareKnapp
