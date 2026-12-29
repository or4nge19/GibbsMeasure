/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauDirichlet
public import GibbsMeasure.Model.LatticeGauge.LineLiftEnergy
public import GibbsMeasure.Model.LatticeGauge.LineLiftError
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineLift

/-!
# The uniform energy right inverse of the line sums (R17-4)

Research note rs17 §14, (14.6)–(14.14), on the torus `(ℤ/n)^ι` at the trivial gauge field, for the
bonds of the levels (`LevelBond univ L k Ω`, T. Bałaban, CMP 99 (1985), 389, (3.16)), the weights
`m_r = L^{j_r}`, the norm `‖b‖²_F = ∑_r m_r^d ‖b_r‖²` and `K_d = oneFormLiftConst d`:

* **The columns of the lift** (`sum_liftProfile_sq_le_and_sum_add_single_sub_sq_le`):
  `∑ Ψ_c² ≤ 36·16^{d-1} m^{d+2}` and across the bond `∑ (Ψ_c(x + e_ν) - Ψ_c(x))² ≤
  1152·16^{d-2} m^d` (torus differences), from the one-dimensional bounds of the profiles and the
  product form (`sum_sq_le_and_sum_add_single_sub_sq_le_of_prod`).
* **The defect is small** (rs17 (14.12), `sum_mul_norm_liftDefect_apply_sq_le`):
  `‖E b‖²_F ≤ L⁻² ‖b‖²_F` for domains separated by `ϱ > 2 d L + 2`, from
  `sum_mul_norm_inv_smul_levelLineSum_sub_sq_le` and the defect in real scalars
  (`liftDefect_apply`).
* **The curl energy of the raw lift** (rs17 (14.13),
  `sum_norm_covariantCurlMatrix_one_mulVec_liftRaw_sq_le`): `½ ‖C J_raw b‖² ≤ 4 K_d ‖b‖²_F` for
  `L ≥ 2`, `J_raw = J₀ ∑_{r ≤ k} (-E)^r` (`liftRaw_apply`).
* **The gauge-fixed lift** (`lineLift`, `J = J_raw - D λ(J_raw)`, at the axial cell sum of any
  order of the axes, `layerCellSumMatrix_one_eq`): `S⁻¹ Q J = I` (`levelLineSum_one_lineLift`),
  Landau gauge (`isLandauGauge_lineLift`), and the curl of `J_raw`
  (`covariantCurlMatrix_one_mulVec_lineLift`).
* **R17-4** (`exists_levelLineSum_rightInverse_energy_le`): the three together. The constant
  `4 K_d` depends only on the dimension, not on `n`, the depth or the domains. Its hypotheses hold
  at every depth (`isMultiscaleGeometry_const_univ_and_separated`).
* **The energy of the gauge-fixed lift** (rs17 (14.14),
  `re_star_dotProduct_gaugeFixed_mulVec_lineLift_le`): `⟨J b, T J b⟩ ≤ (4 K_d + a) ‖b‖²_F` for the
  flat gauge-fixed form `T = ½ C* C + D R D* + Q* W Q` with the averaging energy of coupling
  `a ≥ 0`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-! ### The bounds of the columns -/

section Columns

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)}

/-- **The bounds of the columns of the lift** (rs17 (14.7), (14.8)): `∑ Ψ_c² ≤ 36·16^{d-1}
m^{d+2}` and, across the bond, `∑ (Ψ_c(x + e_ν) - Ψ_c(x))² ≤ 1152·16^{d-2} m^d`, `m = L^j`, with
the torus differences. -/
theorem sum_liftProfile_sq_le_and_sum_add_single_sub_sq_le (hgeom : IsMultiscaleGeometry L k Ω)
    (c : LevelBond S L k Ω) :
    ∑ μ, ∑ x, liftProfile L k Ω c μ x ^ 2 ≤
        36 * 16 ^ (Fintype.card ι - 1) * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) ∧
      ∀ ν, ν ≠ c.1.2 → ∑ x, (liftProfile L k Ω c c.1.2 (x + Pi.single ν 1) -
        liftProfile L k Ω c c.1.2 x) ^ 2 ≤
          1152 * 16 ^ (Fintype.card ι - 2) * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι := by
  have hL : 0 < L := hgeom.one_le
  have hjk : (c.1.1.1 : ℕ) ≤ k := Nat.lt_succ_iff.1 c.1.1.1.2
  have hLn : L ^ (c.1.1.1 : ℕ) ∣ n := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
  have hmn : L ^ (c.1.1.1 : ℕ) ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hLn
  have hm0 : 0 < L ^ (c.1.1.1 : ℕ) := pow_pos hL _
  have hm : (0 : ℝ) < (L : ℝ) ^ (c.1.1.1 : ℕ) := by positivity
  have hcast : ((L ^ (c.1.1.1 : ℕ) : ℕ) : ℝ) = (L : ℝ) ^ (c.1.1.1 : ℕ) := Nat.cast_pow L _
  set φ : ι → ZMod n → ℝ := fun ν s ↦ liftFactor L k Ω c.1.1.1 c.1.1.2 c.1.2 ν (s + c.1.1.2 ν)
    with hφ
  have hw : ∀ z, liftWeight L k Ω c.1.1.1 c.1.1.2 c.1.2 z =
      (L : ℝ) ^ (c.1.1.1 : ℕ) * ∏ ν, φ ν (z ν - c.1.1.2 ν) := fun z ↦ by
    simp only [liftWeight, hφ, sub_add_cancel]
  have hφμ : ∀ s, φ c.1.2 s = if layer k Ω c.1.1.2 = c.1.1.1 then
      liftNormalProfile (L ^ (c.1.1.1 : ℕ)) s.val
      else liftEndProfile (L ^ (c.1.1.1 : ℕ)) s.val := fun s ↦ by
    simp only [hφ, liftFactor, ↓reduceIte, add_sub_cancel_right]
  have hφν : ∀ ν, ν ≠ c.1.2 → ∀ s, φ ν s = liftTentProfile (L ^ (c.1.1.1 : ℕ)) s.val :=
    fun ν hν s ↦ by simp only [hφ, liftFactor, hν, ↓reduceIte, add_sub_cancel_right]
  have h0 : ∑ s, φ c.1.2 s ^ 2 ≤ 36 * (L : ℝ) ^ (c.1.1.1 : ℕ) := by
    rw [← hcast]
    by_cases hl : layer k Ω c.1.1.2 = c.1.1.1
    · simp only [hφμ, ite_eq_left hl]
      exact sum_liftNormalProfile_val_sq_le hmn
    · simp only [hφμ, ite_eq_right hl]
      exact sum_liftEndProfile_val_sq_le (two_mul_le_of_isLevelBond hgeom hjk c.2 hl)
  have h1 : ∀ ν, ν ≠ c.1.2 → ∑ s, φ ν s ^ 2 ≤ 16 * (L : ℝ) ^ (c.1.1.1 : ℕ) := fun ν hν ↦ by
    simp only [hφν ν hν]
    rw [← hcast]
    exact sum_liftTentProfile_val_sq_le hmn
  have h2 : ∀ ν, ν ≠ c.1.2 → ∑ s, (φ ν (s + 1) - φ ν s) ^ 2 ≤ 32 / (L : ℝ) ^ (c.1.1.1 : ℕ) :=
    fun ν hν ↦ by
      simp only [hφν ν hν]
      rw [← hcast]
      exact sum_liftTentProfile_val_add_one_sub_sq_le hm0 hLn
  obtain ⟨hc, hd⟩ := sum_sq_le_and_sum_add_single_sub_sq_le_of_prod hm c.1.2 c.1.1.2 φ h0 h1 h2
  refine ⟨?_, fun ν hν ↦ ?_⟩
  · rw [Fintype.sum_eq_single c.1.2 fun μ hμ ↦ by simp [liftProfile_of_ne c hμ]]
    simp only [liftProfile_self, hw]
    exact hc
  · simp only [liftProfile_self, hw]
    exact hd ν hν

end Columns

/-! ### The defect of the lift is small -/

section Defect

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

variable {S : Finset (ι → ZMod n)} {o : List ι} {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

omit [DecidableEq κ] in
/-- **The defect in real scalars**: `E b r = m^{-(d+2)} Q_r(J₀ b) - b_r`, `m = L^{j_r}`. -/
theorem liftDefect_apply (b : LevelBond S L k Ω → 𝔼) (r : LevelBond S L k Ω) :
    liftDefect S o L k Ω b r = (((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ •
      levelLineSum o L r.1.1.1 1 (liftMap S L k Ω b) r.1.1.2 r.1.2 - b r := by
  change (liftMoment (ι := ι) L r.1.1.1)⁻¹ •
      levelLineSum o L r.1.1.1 1 (liftMap S L k Ω b) r.1.1.2 r.1.2 - b r = _
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_inv]

omit [DecidableEq κ] in
/-- **The defect of the lift is small** (rs17 (14.12)): `‖E b‖²_F ≤ L⁻² ‖b‖²_F`,
`‖b‖²_F = ∑_r m_r^d ‖b_r‖²`, for domains separated by `ϱ > 2 d L + 2`. -/
theorem sum_mul_norm_liftDefect_apply_sq_le (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι)
    {ϱ : ℝ} (hϱ : 2 * Fintype.card ι * L + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼) :
    ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι * ‖liftDefect univ o L k Ω b r‖ ^ 2 ≤
      ((L : ℝ) ^ 2)⁻¹ * ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b r‖ ^ 2 := by
  simp only [liftDefect_apply]
  exact sum_mul_norm_inv_smul_levelLineSum_sub_sq_le o hgeom hϱ hsep (liftProfile L k Ω)
    (fun c _ _ h ↦ blockCorner_of_liftProfile_ne_zero hgeom c h)
    (fun c c' h ↦ blockLineSum_liftProfile_of_lt hgeom c c' h)
    (fun c _ μ hy ↦ blockLineSum_liftProfile hgeom c hy μ) b _ (euclideanField_liftMap b)

omit [DecidableEq κ] in
/-- **The raw lift in Neumann form**: `J_raw b = J₀ ∑_{r ≤ k} (-E)^r b`. -/
theorem liftRaw_apply (b : LevelBond S L k Ω → 𝔼) :
    liftRaw S o L k Ω b =
      liftMap S L k Ω (∑ r ∈ range (k + 1), ((-liftDefect S o L k Ω) ^ r) b) := by
  have h : ∀ r : ℕ, (-liftDefect (κ := κ) S o L k Ω) ^ r =
      (-1 : ℂ) ^ r • liftDefect S o L k Ω ^ r := fun r ↦ by
    rw [← smul_pow, neg_one_smul]
  simp only [liftRaw, LinearMap.comp_apply, h, LinearMap.sum_apply]

/-- **The curl energy of the raw lift** (rs17 (14.13)): for `L ≥ 2` and domains separated by
`ϱ > 2 d L + 2`, `½ ‖C J_raw b‖² ≤ 4 K_d ∑_r m_r^d ‖b_r‖²`. -/
theorem sum_norm_covariantCurlMatrix_one_mulVec_liftRaw_sq_le (hL : 2 ≤ L)
    (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι) {ϱ : ℝ}
    (hϱ : 2 * Fintype.card ι * L + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼) :
    (1 / 2) * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ
          liftRaw univ o L k Ω b) p‖ ^ 2 ≤
      4 * oneFormLiftConst (Fintype.card ι) *
        ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b r‖ ^ 2 := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have h := sum_norm_covariantCurlMatrix_one_mulVec_sq_le_of_sum_neg_pow_of_two_le
    (liftProfile L k Ω) (fun c ↦ c.1.2) (fun c ↦ (L : ℝ) ^ (c.1.1.1 : ℕ))
    (fun c ↦ by positivity) (fun c μ x hμ ↦ liftProfile_of_ne c hμ x)
    (fun μ x ↦ card_filter_liftProfile_ne_zero_le_two hgeom μ x)
    (fun c ν hν ↦ (sum_liftProfile_sq_le_and_sum_add_single_sub_sq_le hgeom c).2 ν hν) hL
    (liftDefect univ o L k Ω) (sum_mul_norm_liftDefect_apply_sq_le hgeom o hϱ hsep) (k + 1) b
    (liftRaw univ o L k Ω b) (fun x μ ↦ by rw [liftRaw_apply, euclideanField_liftMap])
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun r _ ↦ by positivity))
  have hq : ((L : ℝ) / (L - 1)) ^ 2 ≤ 4 := by
    rw [div_pow, div_le_iff₀ (by nlinarith)]
    nlinarith
  rw [mul_comm 4]
  exact mul_le_mul_of_nonneg_left hq (oneFormLiftConst_nonneg _)

end Defect

/-! ### The gauge-fixed lift at the trivial gauge field -/

section Lift

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

omit [NeZero n] in
/-- **At the trivial gauge field the axial cell sum does not depend on the order of the axes.** -/
theorem layerCellSumMatrix_one_eq (o o' : List ι) :
    layerCellSumMatrix o L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) =
      layerCellSumMatrix o' L k Ω 1 := by
  ext b y
  simp only [layerCellSumMatrix, of_apply, layerTransport_one]

/-- **`G'` of the flat axial cell sum is invertible**, for every order of the axes (`a = 1`). -/
theorem isUnit_multiscaleOperatorOn_layerCellSumMatrix_one [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι) :
    IsUnit (multiscaleOperatorOn univ L k Ω 1 (layerCellSumMatrix o L k Ω
      (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))) 1) := by
  exact isUnit_multiscaleOperatorOn_layerCellSumMatrix_one_of_pos hgeom o univ one_pos

/-- **The gauge-fixed lift** (rs17 §14.4): `J b = J_raw b - D λ(J_raw b)`, `λ` the Landau gauge
function of the axial cell sum at the trivial gauge field (`a = 1`). -/
noncomputable def lineLift (o : List ι) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) :
    (LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼) →ₗ[ℂ] (((ι → ZMod n) × ι) × κ → ℂ) :=
  Matrix.mulVecLin (1 - (torusDiffMatrix (κ := κ) 1).submatrix id Subtype.val *
      multiscaleLandauGauge univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1) ∘ₗ
    liftRaw univ o L k Ω

theorem lineLift_apply (o : List ι) (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼) :
    lineLift o L k Ω b = liftRaw univ o L k Ω b -
      (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
        Subtype.val *ᵥ (multiscaleLandauGauge univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1 *ᵥ
          liftRaw univ o L k Ω b) := by
  rw [lineLift, LinearMap.comp_apply, mulVecLin_apply, sub_mulVec, one_mulVec, mulVec_mulVec]

/-- **The curl of the gauge-fixed lift is that of the raw lift**: `C D λ = 0` at `U = 1`. -/
theorem covariantCurlMatrix_one_mulVec_lineLift (o : List ι)
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼) :
    covariantCurlMatrix (Pi.single · 1) (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ
        lineLift o L k Ω b =
      covariantCurlMatrix (Pi.single · 1) 1 *ᵥ liftRaw univ o L k Ω b := by
  rw [lineLift_apply, mulVec_sub, submatrix_mulVec_univ,
    covariantCurlMatrix_one_mulVec_torusDiffMatrix_one_mulVec, sub_zero]

/-- **The gauge-fixed lift is in the Landau gauge** (rs17 §14.4): `R D* J b = 0`. -/
theorem isLandauGauge_lineLift (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι)
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼) :
    IsLandauGauge univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1 (lineLift o L k Ω b) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h0 : lineLift o L k Ω b = 0 := funext fun p ↦ isEmptyElim p.1.2
    rw [h0]
    exact isLandauGauge_zero
  · have hB := isUnit_multiscaleOperatorOn_layerCellSumMatrix_one (κ := κ) hgeom o
    rw [lineLift_apply]
    exact isLandauGauge_sub_multiscaleLandauGauge_mulVec hgeom
      (fun _ _ h ↦ layerCellSumMatrix_apply_ne_zero h) univ (fun x _ ↦ mem_univ _) hB
      (isUnit_cornerGreenSq_layerCellSumMatrix univ hB) _

/-- **The gauge-fixed lift has the prescribed line sums** (rs17 (14.14)): `S⁻¹ Q J = I`, the line
sum of every bond of the levels `r` of `J b` is `m_r^{d+2} b_r`. -/
theorem levelLineSum_one_lineLift (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι)
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼)
    (r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
    levelLineSum o L r.1.1.1 1 (lineLift o L k Ω b) r.1.1.2 r.1.2 =
      liftMoment (ι := ι) L r.1.1.1 • b r := by
  have : Nonempty ι := ⟨r.1.2⟩
  have hB := isUnit_multiscaleOperatorOn_layerCellSumMatrix_one (κ := κ) hgeom o
  obtain ⟨hl, -⟩ := multiscaleLandauGauge_mulVec_spec hgeom
    (fun _ _ h ↦ layerCellSumMatrix_apply_ne_zero h) univ (fun x _ ↦ mem_univ _) hB
    (isUnit_cornerGreenSq_layerCellSumMatrix univ hB) (liftRaw univ o L k Ω b)
  have hD := levelLineSumMatrix_one_mulVec_torusDiffMatrix_one_mulVec hgeom univ o
    ((averageOn_univ_layerCellSumMatrix_one_mulVec_eq_zero_iff o _).1 hl)
  have h : levelLineSumMatrix univ o L k Ω
      (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ lineLift o L k Ω b =
      levelLineSumMatrix univ o L k Ω 1 *ᵥ liftRaw univ o L k Ω b := by
    rw [lineLift_apply, mulVec_sub, submatrix_mulVec_univ, hD, sub_zero]
  rw [← levelLineSum_one_liftRaw (o := o) hgeom b r]
  ext i
  simpa only [levelLineSumMatrix_mulVec] using congrFun h (r, i)

/-- **R17-4: the uniform energy right inverse of the line sums** (rs17 (14.13)–(14.14)): for
`L ≥ 2` and domains separated by `ϱ > 2 d L + 2`, a linear `J` from the colour data on the bonds of
the levels to the `1`-forms with the prescribed line sums `Q_r J b = m_r^{d+2} b_r` (`S⁻¹ Q J = I`),
in the Landau gauge of the axial cell sum (`R D* J b = 0`), with
`½ ‖C J b‖² ≤ 4 K_d ∑_r m_r^d ‖b_r‖²`, `K_d = oneFormLiftConst d`. Here `‖C J b‖²` is the `ℓ²`
energy `∑_p ‖(C J b)_p‖²` of the curl, as in the source; the sup norm of the plaquettes would give
a weaker statement. The constant depends only on the dimension: not on `n`, the depth, the domains
or the order `o` of the axes. -/
theorem exists_levelLineSum_rightInverse_energy_le (hL : 2 ≤ L)
    (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι) {ϱ : ℝ}
    (hϱ : 2 * Fintype.card ι * L + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ)) :
    ∃ J : (LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼) →ₗ[ℂ]
        (((ι → ZMod n) × ι) × κ → ℂ),
      (∀ b r, levelLineSum o L r.1.1.1 1 (J b) r.1.1.2 r.1.2 =
        ((L : ℂ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) • b r) ∧
      (∀ b, IsLandauGauge univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1 (J b)) ∧
      ∀ b, (1 / 2) * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ J b) p‖ ^ 2 ≤
        4 * oneFormLiftConst (Fintype.card ι) *
          ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b r‖ ^ 2 := by
  refine ⟨lineLift o L k Ω, fun b r ↦ ?_, isLandauGauge_lineLift hgeom o, fun b ↦ ?_⟩
  · rw [levelLineSum_one_lineLift hgeom o b r]
    simp only [liftMoment, Complex.ofReal_pow, Complex.ofReal_natCast]
  · rw [covariantCurlMatrix_one_mulVec_lineLift]
    exact sum_norm_covariantCurlMatrix_one_mulVec_liftRaw_sq_le hL hgeom o hϱ hsep b

/-- **The energy of the gauge-fixed lift** (rs17 (14.14)): for `L ≥ 2`, domains separated by
`ϱ > 2 d L + 2` and a coupling `a ≥ 0`, the flat gauge-fixed form
`T = ½ C* C + D R D* + Q* W Q` (`W` the weights `a (L^j)^{-d-4}` of the averaging energy,
`levelBondWeight`) has `⟨J b, T J b⟩ ≤ (4 K_d + a) ∑_r m_r^d ‖b_r‖²`: the curl part from R17-4,
no Landau part, and the averaging part `a ∑_r m_r^d ‖b_r‖²` exactly. -/
theorem re_star_dotProduct_gaugeFixed_mulVec_lineLift_le (hL : 2 ≤ L)
    (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι) {ϱ : ℝ}
    (hϱ : 2 * Fintype.card ι * L + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ)) {a : ℝ} (ha : 0 ≤ a)
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼) :
    RCLike.re (star (lineLift o L k Ω b) ⬝ᵥ
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
            covariantCurlMatrix (Pi.single · 1)
              (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))) +
        (torusDiffMatrix (κ := κ) 1).submatrix id Subtype.val *
          multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1 *
            ((torusDiffMatrix (κ := κ) 1).submatrix id Subtype.val)ᴴ +
        (levelLineSumMatrix univ o L k Ω 1)ᴴ *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω 1) *ᵥ lineLift o L k Ω b)) ≤
      (4 * oneFormLiftConst (Fintype.card ι) + a) *
        ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b r‖ ^ 2 := by
  have hnn : 0 ≤ (4 * oneFormLiftConst (Fintype.card ι) + a) *
      ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b r‖ ^ 2 :=
    mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (oneFormLiftConst_nonneg _)) ha)
      (sum_nonneg fun r _ ↦ by positivity)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h0 : lineLift o L k Ω b = 0 := funext fun p ↦ isEmptyElim p.1.2
    rw [h0, star_zero, zero_dotProduct, map_zero]
    exact hnn
  have hB := isUnit_multiscaleOperatorOn_layerCellSumMatrix_one (κ := κ) hgeom o
  have hP := isStarProjection_multiscaleLandauProjection univ
    (isUnit_cornerGreenSq_layerCellSumMatrix univ hB)
  refine (le_of_eq (re_star_dotProduct_half_gaugeFixed_mulVec
    ((torusDiffMatrix (κ := κ) 1).submatrix id Subtype.val)
    (covariantCurlMatrix (Pi.single · 1) (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))
    (levelLineSumMatrix univ o L k Ω 1)
    (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) hP.isSelfAdjoint hP.isIdempotentElem.eq
    (lineLift o L k Ω b))).trans ?_
  have hC : 1 / 2 * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1)
      (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ lineLift o L k Ω b) p‖ ^ 2 ≤
      4 * oneFormLiftConst (Fintype.card ι) *
        ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b r‖ ^ 2 := by
    rw [covariantCurlMatrix_one_mulVec_lineLift]
    exact sum_norm_covariantCurlMatrix_one_mulVec_liftRaw_sq_le hL hgeom o hϱ hsep b
  have hR0 : ∑ x, ‖(multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1 *ᵥ
      (((torusDiffMatrix (κ := κ) 1).submatrix id Subtype.val)ᴴ *ᵥ lineLift o L k Ω b)) x‖ ^ 2 =
      0 := by
    have hR := isLandauGauge_lineLift (κ := κ) hgeom o b
    unfold IsLandauGauge at hR
    rw [show ((torusDiffMatrix (κ := κ) 1).submatrix id Subtype.val)ᴴ *ᵥ lineLift o L k Ω b =
      fun x : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦
        ((torusDiffMatrix 1)ᴴ *ᵥ lineLift o L k Ω b) x.1 from rfl, hR]
    simp
  have hQ : ∑ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ,
      levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
        ‖(levelLineSumMatrix univ o L k Ω
          (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ lineLift o L k Ω b) r‖ ^ 2 =
      a * ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b r‖ ^ 2 := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    have hm : (0 : ℝ) < (L : ℝ) ^ (r.1.1.1 : ℕ) := pow_pos (by exact_mod_cast hgeom.one_le) _
    rw [EuclideanSpace.norm_sq_eq, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [levelLineSumMatrix_mulVec]
    dsimp only
    rw [levelLineSum_one_lineLift hgeom o b r]
    simp only [liftMoment, PiLp.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, levelBondWeight]
    rw [abs_of_pos (by positivity : (0 : ℝ) < ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))]
    field_simp
    ring
  rw [hR0, hQ]
  linarith

/-- **Witness of the hypotheses of R17-4 at every depth**: on a torus with `L^k ∣ n` the constant
domains `Ω j = univ` form a multiscale geometry separated at every `ϱ` (no site leaves a domain). -/
theorem isMultiscaleGeometry_const_univ_and_separated (hL : 1 ≤ L) (hLn : L ^ k ∣ n) (ϱ : ℝ) :
    IsMultiscaleGeometry L k (fun _ ↦ (univ : Finset (ι → ZMod n))) ∧
      ∀ j, 1 ≤ j → j < k → ∀ x ∉ (univ : Finset (ι → ZMod n)), ∀ y ∈ (univ : Finset _),
        ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ) :=
  ⟨isMultiscaleGeometry_const_univ hL hLn, fun _ _ _ x hx ↦ absurd (mem_univ x) hx⟩

end Lift

end LatticeGauge.Multiscale
