/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumCompare
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineLift
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.MinimalRightInverse

/-!
# The lift of the rows of a level of the tower

Research note rs17 §14.1 ((14.3)–(14.4), the columns of the local lift) on the tower of tori,
and §49 ((49.5), the averages in a local frame) for the columns at a field `U ≠ 1`. The rows of
level `i ≤ K` are the corner bonds of level `K - i` of the finest torus (`levelBondChart`), the
level bonds of the geometry with every domain the whole torus and `K - i` layers
(`towerLevelBond`). Their columns are the profiles `Ψ_c = liftProfile` of `MultiscaleLineLift`
with values in the Lie algebra:

* `towerLiftColumn hi c a = (L^{K-i})⁻¹ Ψ_c ⊗ a`;
* `towerBlockSumAverageNormalized_one_towerLiftColumn`: **flat exactness**,
  `Q_j(1) (Ψ_c ⊗ a) (c') = a` if `c' = c` and `0` otherwise, `j = K - i` (rs17 (14.4) through
  (L4), `map_towerBlockSumAverageNormalized_one`);
* `torusDist_le_of_towerLiftColumn_ne_zero`, `norm_towerLiftColumn_le`: the column lies within
  `(d + 1) L^{K-i}` of the corner of its row and is bounded by `6^d ‖a‖`;
* `exists_norm_towerBlockSumAverageNormalized_towerLiftFrame_sub_le`: **the columns at `U ≠ 1`**,
  transported by one axial frame per column, `J_U(c, a) = Ad(u⁻¹) (Ψ_c ⊗ Ad(ū(c)) a)`, are read
  by the rows within `s L^{K-i}` as `δ_{c c'} a + O(Θ L^{-i} 6^d ‖a‖)`, `Θ = O(α₀)`
  (`exists_norm_towerBlockSumAverageNormalized_sub_axialFrame_le`);
  `exists_towerBlockSumAverageNormalized_frameConjInv_towerLiftColumn_eq_zero`: the rows farther
  than `(7 d + 5) L^{K-i}` do not read the column, in any frame
  (`exists_towerBlockSumAverage_congr`);
* `torusDist_towerCorner`, `card_filter_torusDist_towerCorner_le`: the corners of a level are the
  `L^{K-i}`-dilation of its torus, so at most `d e 4^d s^d` rows lie within `s L^{K-i}` of a row;
* `exists_sum_norm_towerBlockSumAverageNormalized_towerLift_sub_sq_le`: **the defect of the lift
  at `U ≠ 1`** (Schur's test): with one axial frame per column,
  `J_U y = ∑_c Ad(u_c⁻¹) (Ψ_c ⊗ Ad(ū_c(c)) y_c)` has
  `∑_{c'} ‖P_i(U) (J_U y) (c') - y_{c'}‖² ≤ ε² ∑_c ‖y_c‖²`,
  `ε = towerLiftDefectConst ι A L α₀ i = O(α₀ L^{-i})` (`towerLiftDefectConst_zero`), uniformly
  in `N` and `K`: the hypothesis of the approximate lift
  (`Matrix.one_sub_mul_sum_mul_norm_sq_le_re_star_dotProduct`) in the norm of `A`;
* `exists_norm_sq_le_sum_repr_sq`: the norm of `A` and the coordinates of a basis `b` of the Lie
  algebra are equivalent (rs17 (49.1), constants of the representation);
* `exists_sq_mul_sum_sq_le_toMatrix_towerBlockSumAverageNormalized`: **reduction of rs17 (14.15)
  at `U`** to the coercivity of the nonflat operator `T_U` (positive semidefinite and invertible;
  owed, rs17 O-1 / N1.1) and the energy (14.14) of `J_U` at `U` (owed with it): in the
  coordinates `levelBasis b`, `(1 - χ² ε)² ‖y‖² ≤ C ⟨y, B T⁻¹ Bᵀ y⟩`, `B` the matrix of the tower
  `P_i(U)` itself (`LinearMap.toMatrix`, no second encoding);
* `toMatrix_towerBlockSumAverage_one_mulVec`: **the bridge of the encodings at `U = 1`**: in the
  coordinates of `b` the matrix of the tower `Q^B_i(1)` is `L^{-d (K-i)}` times the carrier's
  `levelLineSumMatrix` of the uniform geometry on `towerLevelBond`. The mixed-row theorem
  `toMatrix_towerBlockSumAverage_one_mulVec_levelBond` chooses each retained row's own tower
  level; the uniform theorem is its corollary. At `U ≠ 1` the line-sum matrix is to be this
  `toMatrix` (its curl and gauge matrices then need `Ad U` in the coordinates of `b`).
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L]
  [NeZero N]

/-- **The level bond of a link of level `i`**: in the geometry of the finest torus with every
domain the whole torus and `K - i` layers, the corner bond `(K - i, towerCorner c, μ)` of
`levelBondChart`. -/
def towerLevelBond {i : ℕ} (hi : i ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
      (fun _ ↦ univ) :=
  ⟨((Fin.last (K - i), towerCorner L N K i c.site), c.dir),
    (Multiscale.isLevelBond_univ_const_univ_iff L (K - i) _ _ _).2
      ⟨rfl, blockCorner_towerCorner hi c.site⟩⟩

/-- **The column of a link of level `i` with value `a`** (rs17 (14.3) on the tower):
`l ↦ (L^{K-i})⁻¹ Ψ_c(l) a`, `Ψ_c` the profile of the level bond of `c` (`liftProfile`). -/
noncomputable def towerLiftColumn {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (a : selfAdjoint A) : FineField ι A L N K :=
  fun l ↦ (((L : ℝ) ^ (K - i))⁻¹ *
    Multiscale.liftProfile L (K - i) (fun _ ↦ univ) (towerLevelBond hi c) l.dir l.site) • a

/-- **Flat exactness of the columns** (rs17 (14.4) on the tower, through (L4)): the normalised
block-sum average of level `i` at the trivial field reads the column of `c` as `a` on `c` and
`0` on every other row, `Q_j(1) (Ψ_c ⊗ a) (c') = δ_{c c'} a`, `j = K - i`. -/
theorem towerBlockSumAverageNormalized_one_towerLiftColumn {i : ℕ} (hi : i ≤ K)
    (c c' : LatticeLink (ι → ZMod (towerSize L N i)) ι) (a : selfAdjoint A) :
    towerBlockSumAverageNormalized contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i
        (towerLiftColumn hi c a) c' = if c' = c then a else 0 := by
  have hL : 0 < L := NeZero.pos L
  have hLn : L ^ (K - i) ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L (Nat.sub_le K i)) N
  have hgeom := Multiscale.isMultiscaleGeometry_const_univ (ι := ι) hL hLn
  have hm : ((L : ℝ) ^ (K - i)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hL.ne')
  have hcc : (towerCorner L N K i c'.site = towerCorner L N K i c.site ∧ c'.dir = c.dir) ↔
      c' = c := by
    refine ⟨fun h ↦ LatticeLink.ext (towerCorner_injective hi h.1) h.2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
  refine Subtype.ext (sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ ↦ ?_))
  rw [map_sub, sub_eq_zero, map_towerBlockSumAverageNormalized_one φ hi]
  have hY : (fun μ x ↦ φ (towerLiftColumn (L := L) (N := N) (K := K) hi c a ⟨x, μ⟩ : A)) =
      fun μ x ↦ ((L : ℝ) ^ (K - i))⁻¹ * φ a *
        Multiscale.liftProfile L (K - i) (fun _ ↦ univ) (towerLevelBond hi c) μ x := by
    funext μ x
    simp only [towerLiftColumn, selfAdjoint.val_smul, map_smul, smul_eq_mul]
    ring
  have hB := Multiscale.blockLineSum_liftProfile hgeom (towerLevelBond hi c)
    (y := towerCorner L N K i c'.site) (blockCorner_towerCorner hi c'.site) c'.dir
  have hsum : Multiscale.blockLineSum L (K - i)
      (fun μ x ↦ ((L : ℝ) ^ (K - i))⁻¹ * φ a *
        Multiscale.liftProfile L (K - i) (fun _ ↦ univ) (towerLevelBond hi c) μ x) c'.dir
        (towerCorner L N K i c'.site) =
      ((L : ℝ) ^ (K - i))⁻¹ * φ a * Multiscale.blockLineSum L (K - i)
        (Multiscale.liftProfile L (K - i) (fun _ ↦ univ) (towerLevelBond hi c)) c'.dir
        (towerCorner L N K i c'.site) := by
    simp only [Multiscale.blockLineSum, mul_sum]
  rw [hY, hsum]
  erw [hB]
  change _ * (_ * _ * if towerCorner L N K i c'.site = towerCorner L N K i c.site ∧
    c'.dir = c.dir then ((L : ℝ) ^ (K - i)) ^ (Fintype.card ι + 2) else 0) = _
  by_cases h : c' = c
  · rw [ite_eq_left (hcc.2 h), ite_eq_left h]
    field_simp
    ring
  · rw [ite_eq_right (fun h' ↦ h (hcc.1 h')), ite_eq_right h]
    simp

/-- The geometry of the level bonds of level `i`: every domain the whole torus, `K - i` layers. -/
theorem isMultiscaleGeometry_towerLevel (i : ℕ) (hL : 0 < L) :
    Multiscale.IsMultiscaleGeometry L (K - i)
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) :=
  Multiscale.isMultiscaleGeometry_const_univ (ι := ι) hL (by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L (Nat.sub_le K i)) N)

/-- **The columns lie near their rows**: the column of `c` vanishes off the two blocks of level
`K - i` of `c`, within `(d + 1) L^{K-i}` of the corner of `c`. -/
theorem torusDist_le_of_towerLiftColumn_ne_zero {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (a : selfAdjoint A)
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι} (hl : towerLiftColumn hi c a l ≠ 0) :
    torusDist l.site (towerCorner L N K i c.site) ≤
      (Fintype.card ι + 1) * (L : ℝ) ^ (K - i) := by
  have hL : 0 < L := NeZero.pos L
  have hgeom := isMultiscaleGeometry_towerLevel (ι := ι) (N := N) (K := K) i hL
  have hΨ : Multiscale.liftProfile L (K - i) (fun _ ↦ univ) (towerLevelBond hi c) l.dir l.site ≠
      0 := fun h ↦ hl (by simp [towerLiftColumn, h])
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ (L : ℝ) ^ (K - i) := by positivity
  rcases Multiscale.blockCorner_of_liftProfile_ne_zero hgeom _ hΨ with h | h
  · change Multiscale.blockCorner L (K - i) l.site = towerCorner L N K i c.site at h
    have h' := Multiscale.torusDist_le_of_blockCorner_eq hL
      (h.trans (blockCorner_towerCorner hi c.site).symm)
    nlinarith
  · change Multiscale.blockCorner L (K - i) l.site = towerCorner L N K i c.site +
      (L ^ (K - i)) • (Pi.single c.dir 1 : ι → ZMod (towerSize L N K)) at h
    have hLn : L ^ (K - i) ∣ towerSize L N K := hgeom.pow_dvd
    have hb : Multiscale.blockCorner L (K - i) (towerCorner L N K i c.site +
        (L ^ (K - i)) • (Pi.single c.dir 1 : ι → ZMod (towerSize L N K))) =
        towerCorner L N K i c.site +
          (L ^ (K - i)) • (Pi.single c.dir 1 : ι → ZMod (towerSize L N K)) := by
      rw [Multiscale.blockCorner_add_pow_smul_single hL hLn, blockCorner_towerCorner hi c.site]
    have h' := Multiscale.torusDist_le_of_blockCorner_eq hL (h.trans hb.symm)
    have h2 := Abelian.torusDist_add_nsmul_single_le (towerCorner L N K i c.site) (L ^ (K - i))
      c.dir
    have h3 := torusDist_triangle l.site
      (towerCorner L N K i c.site + (L ^ (K - i)) • (Pi.single c.dir 1 : ι → ZMod _))
      (towerCorner L N K i c.site)
    push_cast at h2
    nlinarith

/-- **The columns are bounded**: `‖Ψ_c ⊗ a‖ ≤ 6^d ‖a‖` on every link (`abs_liftProfile_le`). -/
theorem norm_towerLiftColumn_le {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (a : selfAdjoint A)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    ‖(towerLiftColumn hi c a l : A)‖ ≤ 6 ^ Fintype.card ι * ‖(a : A)‖ := by
  have hm : (0 : ℝ) < (L : ℝ) ^ (K - i) := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have h := Multiscale.abs_liftProfile_le (towerLevelBond hi c) l.dir l.site
  change _ ≤ 6 ^ Fintype.card ι * (L : ℝ) ^ (K - i) at h
  rw [towerLiftColumn, selfAdjoint.val_smul, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.2 hm)]
  gcongr
  rw [inv_mul_le_iff₀ hm, mul_comm]
  exact h

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- `Ad(u)` undoes `Ad(u⁻¹)` on the links: `frameConjInv u⁻¹ (frameConjInv u Y) = Y`. -/
theorem frameConjInv_inv_frameConjInv {X : Type*} (u : X → unitary A)
    (Y : LatticeLink X ι → selfAdjoint A) :
    frameConjInv (fun x ↦ (u x)⁻¹) (frameConjInv u Y) = Y := by
  have h := frameConjInv_frameConjInv_inv (fun x ↦ (u x)⁻¹) Y
  simp only [inv_inv] at h
  exact h

/-- **The columns in their axial frames** (rs17 (49.5) with (14.4), at `U ≠ 1`; reduction of
the defect of the lift to the comparison in a frame): there is `r > 0` such that on the tower of
tori, `L ≥ 2`, `2 ((2 d + 3) L + 1) ≤ L N`, `4 (3 d + 2) + 2 s ≤ N`, for every field with
`TowerLoopsNear r U` whose plaquettes are within `α₀ η²` of `1` (52), `η = L^{-K}`,
`2 α₀ < stepCompareRadius`, `432 κ² α₀ ≤ 1/3`, and every row `c` of level `i ≤ K`, there is one
gauge `u` (the axial frame of the column,
`exists_norm_towerBlockSumAverageNormalized_sub_axialFrame_le`; its links within `s L^{K-i}` of
`c` are within `β L^{-K}` of `1`) for which the transported
column `J_U(c, a) = Ad(u⁻¹) (Ψ_c ⊗ Ad(ū(c)) a)` is read by every row `c'` within `s L^{K-i}` of
`c` as `δ_{c c'} a` up to `Θ L^{-i} e^Θ 6^d ‖a‖`, `Θ = blockSumCompareConst ι A L α₀ β`,
`β = d (4 (3 d + 2) + 2 s) α₀`. -/
theorem exists_norm_towerBlockSumAverageNormalized_towerLiftFrame_sub_le (hL : 2 ≤ L) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ s : ℕ, 4 * (3 * Fintype.card ι + 2) + 2 * s ≤ N →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, TowerLoopsNear A L N K r U →
      ∀ α₀ : ℝ, 0 ≤ α₀ → 2 * α₀ < stepCompareRadius ι A L →
      432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3 →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ i (hi : i ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι),
      ∃ u : (ι → ZMod (towerSize L N K)) → unitary A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        torusDist l.site (towerCorner L N K i c.site) ≤ s * (L : ℝ) ^ (K - i) →
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
          unitary A) : A) - 1‖ ≤
          Fintype.card ι * (4 * (3 * Fintype.card ι + 2) + 2 * s) * α₀ * ((L : ℝ) ^ K)⁻¹) ∧
      ∀ c' : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      torusDist (towerCorner L N K i c'.site) (towerCorner L N K i c.site) ≤
        s * (L : ℝ) ^ (K - i) → ∀ a : selfAdjoint A,
      ‖(towerBlockSumAverageNormalized contourFamily U i (frameConjInv u (towerLiftColumn hi c
          (selfAdjoint.unitaryConjLinear (levelGaugeN A L N K u i c.site) a))) c' : A) -
        ((if c' = c then a else 0 : selfAdjoint A) : A)‖ ≤
        blockSumCompareConst ι A L α₀
            (Fintype.card ι * (4 * (3 * Fintype.card ι + 2) + 2 * s) * α₀) *
          ((L : ℝ) ^ i)⁻¹ * Real.exp (blockSumCompareConst ι A L α₀
            (Fintype.card ι * (4 * (3 * Fintype.card ι + 2) + 2 * s) * α₀)) *
          (6 ^ Fintype.card ι * ‖(a : A)‖) := by
  obtain ⟨r, hr, H⟩ :=
    exists_norm_towerBlockSumAverageNormalized_sub_axialFrame_le (ι := ι) (A := A) hL
  refine ⟨r, hr, fun N K _ hN s hNb U hU α₀ hα₀ hρ hκ hUp i hi c ↦ ?_⟩
  obtain ⟨u, hlink, hu⟩ := H N K hN s hNb U hU α₀ hα₀ hρ hκ hUp i hi c
  refine ⟨u, hlink, fun c' hc' a ↦ ?_⟩
  set g := levelGaugeN A L N K u i c.site with hg
  have h := hu c' hc'
    (frameConjInv u (towerLiftColumn hi c (selfAdjoint.unitaryConjLinear g a)))
    (6 ^ Fintype.card ι * ‖(a : A)‖) (by positivity) (fun l _ ↦ by
      change ‖((frameConjInv u _ l : selfAdjoint A) : A)‖ ≤ _
      rw [coe_frameConjInv_apply, ← unitaryConj_apply, norm_unitaryConj_apply]
      refine (norm_towerLiftColumn_le hi c _ l).trans_eq ?_
      rw [selfAdjoint.coe_unitaryConjLinear_apply, ← unitaryConj_apply, norm_unitaryConj_apply])
  rw [frameConjInv_inv_frameConjInv, towerBlockSumAverageNormalized_one_towerLiftColumn hi c c']
    at h
  convert h using 3
  by_cases hcc : c' = c
  · rw [ite_eq_left hcc, ite_eq_left hcc, hcc, selfAdjoint.coe_unitaryConjLinear_apply,
      ← unitaryConj_apply, unitaryConj_inv_unitaryConj]
  · rw [ite_eq_right hcc, ite_eq_right hcc]
    simp

/-- **The far rows do not read a column** (locality, `exists_towerBlockSumAverage_congr`, with the
support `torusDist_le_of_towerLiftColumn_ne_zero`): for `L ≥ 2` there is `r > 0` such that at
every field with `TowerLoopsNear r U`, in every frame `u`, a row `c'` of level `i` whose corner is
farther than `(7 d + 5) L^{K-i}` from the corner of `c` reads the column of `c` as `0`. -/
theorem exists_towerBlockSumAverageNormalized_frameConjInv_towerLiftColumn_eq_zero (hL : 2 ≤ L) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N] (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A),
      TowerLoopsNear A L N K r U → ∀ {i : ℕ} (hi : i ≤ K)
      (c c' : LatticeLink (ι → ZMod (towerSize L N i)) ι),
      (7 * Fintype.card ι + 5) * (L : ℝ) ^ (K - i) <
        torusDist (towerCorner L N K i c'.site) (towerCorner L N K i c.site) →
      ∀ (u : (ι → ZMod (towerSize L N K)) → unitary A) (a : selfAdjoint A),
      towerBlockSumAverageNormalized contourFamily U i
        (frameConjInv u (towerLiftColumn hi c a)) c' = 0 := by
  obtain ⟨r, hr, H⟩ := exists_towerBlockSumAverage_congr (ι := ι) (A := A) hL
  refine ⟨r, hr, fun N K _ U hU i hi c c' hcc u a ↦ ?_⟩
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (0 : ℝ) < L - 1 := by linarith
  have hm : (1 : ℝ) ≤ (L : ℝ) ^ (K - i) := one_le_pow₀ (by linarith)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hq : L * (((L : ℝ) ^ (K - i) - 1) / (L - 1)) ≤ 2 * (L : ℝ) ^ (K - i) := by
    rw [mul_div_assoc', div_le_iff₀ hL1]
    nlinarith
  have hρ : (3 * Fintype.card ι + 2) * L * (((L : ℝ) ^ (K - i) - 1) / (L - 1)) ≤
      (3 * Fintype.card ι + 2) * (2 * (L : ℝ) ^ (K - i)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hq (by positivity)
  rw [towerBlockSumAverageNormalized_eq_smul, LinearMap.smul_apply, Pi.smul_apply,
    H N K U hU hi c' _ 0 fun l hl ↦ ?_, map_zero, Pi.zero_apply, smul_zero]
  have hcol : towerLiftColumn hi c a l = 0 := by
    by_contra hne
    have h1 := torusDist_le_of_towerLiftColumn_ne_zero hi c a hne
    have h2 := torusDist_triangle (towerCorner L N K i c'.site) l.site (towerCorner L N K i c.site)
    rw [torusDist_comm] at hl
    nlinarith
  ext
  rw [coe_frameConjInv_apply, hcol]
  simp

omit [LinearOrder ι] in
/-- **The corners of a level are a dilation of its torus**: `d(towerCorner a, towerCorner b) =
L^{K-i} d(a, b)` for the periodic `ℓ¹` distances (`ZMod.valMinAbs_spec`). -/
theorem torusDist_towerCorner {i : ℕ} (hi : i ≤ K) (a b : ι → ZMod (towerSize L N i)) :
    torusDist (towerCorner L N K i a) (towerCorner L N K i b) =
      (L : ℝ) ^ (K - i) * torusDist a b := by
  have hn : (towerSize L N K : ℤ) = (L : ℤ) ^ (K - i) * towerSize L N i := by
    rw [towerSize_eq, towerSize_eq]
    push_cast
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
  have hm : (0 : ℤ) < (L : ℤ) ^ (K - i) := pow_pos (by exact_mod_cast NeZero.pos L) _
  rw [torusDist, torusDist, mul_sum]
  refine sum_congr rfl fun ν _ ↦ ?_
  set v := (a ν - b ν).valMinAbs with hv
  have hM : (((((a ν).val : ℤ) - (b ν).val) : ℤ) : ZMod (towerSize L N i)) = (v : ZMod _) := by
    rw [hv, ZMod.coe_valMinAbs]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hM
  have he : towerCorner L N K i a ν - towerCorner L N K i b ν =
      ((v * (L : ℤ) ^ (K - i) : ℤ) : ZMod (towerSize L N K)) := by
    have e : towerCorner L N K i a ν - towerCorner L N K i b ν =
        (((((a ν).val : ℤ) - (b ν).val) * (L : ℤ) ^ (K - i) : ℤ) : ZMod (towerSize L N K)) := by
      simp only [towerCorner]
      push_cast
      ring
    rw [e]
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ⟨q, ?_⟩
    rw [hn]
    linear_combination (L : ℤ) ^ (K - i) * hq
  have hval : (towerCorner L N K i a ν - towerCorner L N K i b ν).valMinAbs =
      v * (L : ℤ) ^ (K - i) := by
    refine (ZMod.valMinAbs_spec _ _).2 ⟨he, ?_⟩
    have h := ZMod.valMinAbs_mem_Ioc (a ν - b ν)
    rw [← hv] at h
    obtain ⟨h1, h2⟩ := h
    rw [hn]
    constructor <;> nlinarith
  rw [hval, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  push_cast
  ring

/-- **The rows near a row are boundedly many**: at most `d e 4^d s^d` rows of level `i` have a
corner within `s L^{K-i}` of the corner of `c`, `s ≥ 1`, uniformly in `N`, `K`, `i`
(`torusDist_towerCorner`, `Multiscale.card_filter_torusDist_le_pow`). -/
theorem card_filter_torusDist_towerCorner_le {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) {s : ℝ} (hs : 1 ≤ s) :
    (#{c' : LatticeLink (ι → ZMod (towerSize L N i)) ι | torusDist (towerCorner L N K i c'.site)
        (towerCorner L N K i c.site) ≤ s * (L : ℝ) ^ (K - i)} : ℝ) ≤
      Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι * s ^ Fintype.card ι) := by
  have hm : (0 : ℝ) < (L : ℝ) ^ (K - i) := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hsub : #{c' : LatticeLink (ι → ZMod (towerSize L N i)) ι | torusDist
      (towerCorner L N K i c'.site) (towerCorner L N K i c.site) ≤ s * (L : ℝ) ^ (K - i)} ≤
      #((univ.filter fun y ↦ torusDist c.site y ≤ s) ×ˢ (univ : Finset ι)) := by
    refine card_le_card_of_injOn (fun c' ↦ (c'.site, c'.dir)) (fun c' hc' ↦ ?_)
      (fun x _ y _ h ↦ LatticeLink.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc'
    rw [torusDist_towerCorner hi, mul_comm s] at hc'
    have h := le_of_mul_le_mul_left hc' hm
    rw [torusDist_comm] at h
    simp [h]
  rw [card_product, card_univ] at hsub
  have hb := Multiscale.card_filter_torusDist_le_pow c.site hs
  calc (#{c' : LatticeLink (ι → ZMod (towerSize L N i)) ι | torusDist
        (towerCorner L N K i c'.site) (towerCorner L N K i c.site) ≤
          s * (L : ℝ) ^ (K - i)} : ℝ)
      ≤ ((#(univ.filter fun y ↦ torusDist c.site y ≤ s) * Fintype.card ι : ℕ) : ℝ) := by
        exact_mod_cast hsub
    _ = Fintype.card ι * (#(univ.filter fun y ↦ torusDist c.site y ≤ s) : ℝ) := by
        push_cast
        ring
    _ ≤ _ := by gcongr

variable (ι A) in
/-- The constant of `exists_sum_norm_towerBlockSumAverageNormalized_towerLift_sub_sq_le`:
`ε = M Θ L^{-i} e^Θ 6^d`, `M = d e 4^d s^d`, `s = 7 d + 5`, `Θ = blockSumCompareConst ι A L α₀ β`,
`β = d (4 (3 d + 2) + 2 s) α₀`; `Θ = O(α₀)`, so `ε = O(α₀ L^{-i})`. -/
noncomputable def towerLiftDefectConst (L : ℕ) [NeZero L] (α₀ : ℝ) (i : ℕ) : ℝ :=
  Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
      ((7 * Fintype.card ι + 5 : ℕ) : ℝ) ^ Fintype.card ι) *
    (blockSumCompareConst ι A L α₀ (Fintype.card ι *
        (4 * (3 * Fintype.card ι + 2) + 2 * ((7 * Fintype.card ι + 5 : ℕ) : ℝ)) * α₀) *
      ((L : ℝ) ^ i)⁻¹ * Real.exp (blockSumCompareConst ι A L α₀ (Fintype.card ι *
        (4 * (3 * Fintype.card ι + 2) + 2 * ((7 * Fintype.card ι + 5 : ℕ) : ℝ)) * α₀)) *
      6 ^ Fintype.card ι)

/-- **The defect of the lift at `U ≠ 1`** (rs17 (49.5)–(49.6) for the lift: the defect
`E = S⁻¹ P(U) J_U - I` of (14.15) at a background `U`; T. Bałaban, CMP 98 (1985), 17,
(139)–(147) in the axial frames of the columns; Schur's test with the bounded overlap of the
columns, `card_filter_torusDist_towerCorner_le`): for `L ≥ 2` there is `r > 0` such that on the
tower of tori, `2 ((2 d + 3) L + 1) ≤ L N`, `4 (3 d + 2) + 2 (7 d + 5) ≤ N`, for every field
with `TowerLoopsNear r U` whose plaquettes are within `α₀ η²` of `1` (52), `η = L^{-K}`,
`2 α₀ < stepCompareRadius`, `432 κ² α₀ ≤ 1/3`, and every level `i ≤ K`, there are frames `u_c`,
one per row, such that the lift `J_U y = ∑_c Ad(u_c⁻¹) (Ψ_c ⊗ Ad(ū_c(c)) y_c)` satisfies
`∑_{c'} ‖P_i(U) (J_U y) (c') - y_{c'}‖² ≤ ε² ∑_c ‖y_c‖²` for every `y`,
`ε = towerLiftDefectConst ι A L α₀ i = O(α₀ L^{-i})`, uniformly in `N` and `K`; in its frame the
links within `(7 d + 5) L^{K-i}` of the corner of `c` are within `β L^{-K}` of `1`. -/
theorem exists_sum_norm_towerBlockSumAverageNormalized_towerLift_sub_sq_le (hL : 2 ≤ L) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      4 * (3 * Fintype.card ι + 2) + 2 * (7 * Fintype.card ι + 5) ≤ N →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, TowerLoopsNear A L N K r U →
      ∀ α₀ : ℝ, 0 ≤ α₀ → 2 * α₀ < stepCompareRadius ι A L →
      432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3 →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ i (hi : i ≤ K), ∃ u : LatticeLink (ι → ZMod (towerSize L N i)) ι →
        (ι → ZMod (towerSize L N K)) → unitary A,
      (∀ c, ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        torusDist l.site (towerCorner L N K i c.site) ≤
          ((7 * Fintype.card ι + 5 : ℕ) : ℝ) * (L : ℝ) ^ (K - i) →
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (u c) U l :
          unitary A) : A) - 1‖ ≤ Fintype.card ι *
            (4 * (3 * Fintype.card ι + 2) + 2 * ((7 * Fintype.card ι + 5 : ℕ) : ℝ)) * α₀ *
              ((L : ℝ) ^ K)⁻¹) ∧
      ∀ y : LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A,
      ∑ c', ‖(towerBlockSumAverageNormalized contourFamily U i
          (∑ c, frameConjInv (u c) (towerLiftColumn hi c (selfAdjoint.unitaryConjLinear
            (levelGaugeN A L N K (u c) i c.site) (y c)))) c' : A) - (y c' : A)‖ ^ 2 ≤
        towerLiftDefectConst ι A L α₀ i ^ 2 * ∑ c, ‖(y c : A)‖ ^ 2 := by
  obtain ⟨r₁, hr₁, H₁⟩ :=
    exists_norm_towerBlockSumAverageNormalized_towerLiftFrame_sub_le (ι := ι) (A := A) hL
  obtain ⟨r₂, hr₂, H₂⟩ :=
    exists_towerBlockSumAverageNormalized_frameConjInv_towerLiftColumn_eq_zero (ι := ι) (A := A) hL
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun N K _ hN hNb U hU α₀ hα₀ hρ hκ hUp i hi ↦ ?_⟩
  have hU₁ : TowerLoopsNear A L N K r₁ U := fun j hj c t ht ↦
    (hU j hj c t ht).trans_le (min_le_left _ _)
  have hU₂ : TowerLoopsNear A L N K r₂ U := fun j hj c t ht ↦
    (hU j hj c t ht).trans_le (min_le_right _ _)
  set s : ℕ := 7 * Fintype.card ι + 5 with hs
  have hcol := fun c ↦ H₁ N K hN s hNb U hU₁ α₀ hα₀ hρ hκ hUp i hi c
  choose u hlink hu using hcol
  refine ⟨u, hlink, fun y ↦ ?_⟩
  set m : ℝ := (L : ℝ) ^ (K - i) with hm
  set Θ' : ℝ := blockSumCompareConst ι A L α₀
      (Fintype.card ι * (4 * (3 * Fintype.card ι + 2) + 2 * (s : ℝ)) * α₀) * ((L : ℝ) ^ i)⁻¹ *
    Real.exp (blockSumCompareConst ι A L α₀
      (Fintype.card ι * (4 * (3 * Fintype.card ι + 2) + 2 * (s : ℝ)) * α₀)) *
    6 ^ Fintype.card ι with hΘ'
  set M : ℝ := Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι * (s : ℝ) ^ Fintype.card ι)
    with hM
  have hconst : towerLiftDefectConst ι A L α₀ i = M * Θ' := rfl
  set col : LatticeLink (ι → ZMod (towerSize L N i)) ι → FineField ι A L N K := fun c ↦
    frameConjInv (u c) (towerLiftColumn hi c (selfAdjoint.unitaryConjLinear
      (levelGaugeN A L N K (u c) i c.site) (y c))) with hcol'
  set P := towerBlockSumAverageNormalized contourFamily U i with hP
  -- the entries of the defect
  have hentry : ∀ c' c, ‖((P (col c) c' - if c' = c then y c else 0 : selfAdjoint A) : A)‖ ≤
      if torusDist (towerCorner L N K i c'.site) (towerCorner L N K i c.site) ≤ s * m then
        Θ' * ‖(y c : A)‖ else 0 := by
    intro c' c
    by_cases h : torusDist (towerCorner L N K i c'.site) (towerCorner L N K i c.site) ≤ s * m
    · rw [ite_eq_left h, AddSubgroup.coe_sub]
      refine (hu c c' h (y c)).trans (le_of_eq ?_)
      simp only [hΘ']
      ring
    · rw [ite_eq_right h]
      have hfar : (7 * Fintype.card ι + 5) * (L : ℝ) ^ (K - i) <
          torusDist (towerCorner L N K i c'.site) (towerCorner L N K i c.site) := by
        rw [not_le] at h
        simpa [hs, hm] using h
      have hne : c' ≠ c := fun e ↦ h (by
        rw [e, torusDist_self]
        positivity)
      rw [ite_eq_right hne, sub_zero]
      simp only [P, col]
      rw [H₂ N K U hU₂ hi c c' hfar (u c) _]
      simp
  -- the rows of the defect
  have hrow : ∀ c', ‖(P (∑ c, col c) c' : A) - (y c' : A)‖ ≤
      ∑ c, if torusDist (towerCorner L N K i c'.site) (towerCorner L N K i c.site) ≤ s * m then
        Θ' * ‖(y c : A)‖ else 0 := by
    intro c'
    have e : P (∑ c, col c) c' - y c' = ∑ c, (P (col c) c' - if c' = c then y c else 0) := by
      rw [map_sum, Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        ite_eq_left (mem_univ _)]
    rw [← AddSubgroup.coe_sub, e, AddSubmonoidClass.coe_finsetSum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun c _ ↦ hentry c' c)
  -- Schur's test
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (0 : ℝ) < L - 1 := by linarith
  have hCB := stepBlockSumConst_nonneg (ι := ι) (A := A) L
  have hΘ0 : 0 ≤ Θ' := by
    simp only [hΘ', blockSumCompareConst]
    positivity
  have hM0 : 0 ≤ M := by positivity
  have hs1 : (1 : ℝ) ≤ s := by
    simp only [hs]
    push_cast
    linarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
  have hcount : ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      (#{c' : LatticeLink (ι → ZMod (towerSize L N i)) ι | torusDist
        (towerCorner L N K i c'.site) (towerCorner L N K i c.site) ≤ s * m} : ℝ) ≤ M :=
    fun c ↦ card_filter_torusDist_towerCorner_le hi c hs1
  have hcount' : ∀ c' : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      (#{c : LatticeLink (ι → ZMod (towerSize L N i)) ι | torusDist
        (towerCorner L N K i c'.site) (towerCorner L N K i c.site) ≤ s * m} : ℝ) ≤ M := by
    intro c'
    have h := card_filter_torusDist_towerCorner_le hi c' hs1
    simp only [torusDist_comm (towerCorner L N K i c'.site)]
    exact h
  set w : LatticeLink (ι → ZMod (towerSize L N i)) ι → ℝ := fun c ↦ Θ' * ‖(y c : A)‖ with hw
  set S : LatticeLink (ι → ZMod (towerSize L N i)) ι →
      Finset (LatticeLink (ι → ZMod (towerSize L N i)) ι) := fun c' ↦
    {c | torusDist (towerCorner L N K i c'.site) (towerCorner L N K i c.site) ≤ s * m} with hS
  set S' : LatticeLink (ι → ZMod (towerSize L N i)) ι →
      Finset (LatticeLink (ι → ZMod (towerSize L N i)) ι) := fun c ↦
    {c' | torusDist (towerCorner L N K i c'.site) (towerCorner L N K i c.site) ≤ s * m} with hS'
  calc _ ≤ ∑ c', (∑ c ∈ S c', w c) ^ 2 := by
        refine sum_le_sum fun c' _ ↦ ?_
        rw [hS, sum_filter]
        exact pow_le_pow_left₀ (norm_nonneg _) (hrow c') 2
    _ ≤ ∑ c', M * ∑ c ∈ S c', w c ^ 2 := by
        refine sum_le_sum fun c' _ ↦ (sq_sum_le_card_mul_sum_sq).trans ?_
        exact mul_le_mul_of_nonneg_right (hcount' c') (sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = M * ∑ c, w c ^ 2 * (#(S' c) : ℝ) := by
        rw [← mul_sum]
        congr 1
        simp only [hS, hS', sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun c _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ M * ∑ c, w c ^ 2 * M := by
        gcongr with c
        exact hcount c
    _ = _ := by
        rw [hconst, mul_sum, mul_sum]
        refine sum_congr rfl fun c _ ↦ ?_
        simp only [hw]
        ring

/-- The defect constant vanishes at the flat field (`α₀ = 0`): the hypothesis `χ ε ≤ 1` of
`exists_sq_mul_sum_sq_le_toMatrix_towerBlockSumAverageNormalized` holds for small `α₀`
(witness). -/
theorem towerLiftDefectConst_zero (i : ℕ) : towerLiftDefectConst ι A L 0 i = 0 := by
  simp [towerLiftDefectConst, blockSumCompareConst]

section Coordinates

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [LinearOrder ι] [NeZero L] [NeZero N] [Fintype ι] [DecidableEq κ] in
/-- **The norm of the Lie algebra and the coordinates of a basis are equivalent** (rs17 (49.1)):
there is `χ > 0` with `‖z‖² ≤ χ² ∑_a b_a(z)²` and `∑_a b_a(z)² ≤ χ² ‖z‖²`, the constants of the
representation, independent of the lattice. -/
theorem exists_norm_sq_le_sum_repr_sq (b : Module.Basis κ ℝ (selfAdjoint A)) :
    ∃ χ > 0, ∀ z : selfAdjoint A, ‖(z : A)‖ ^ 2 ≤ χ ^ 2 * ∑ a, b.repr z a ^ 2 ∧
      ∑ a, b.repr z a ^ 2 ≤ χ ^ 2 * ‖(z : A)‖ ^ 2 := by
  have : FiniteDimensional ℝ (selfAdjoint A) := Module.Finite.of_basis b
  set E := b.equivFun.toContinuousLinearEquiv with hE
  set c₁ := ‖(E.symm : (κ → ℝ) →L[ℝ] selfAdjoint A)‖ with hc₁d
  set c₂ := ‖(E : selfAdjoint A →L[ℝ] κ → ℝ)‖ with hc₂d
  have hc₁ : 0 ≤ c₁ := by
    rw [hc₁d]
    exact norm_nonneg (E.symm : (κ → ℝ) →L[ℝ] selfAdjoint A)
  have hc₂ : 0 ≤ c₂ := by
    rw [hc₂d]
    exact norm_nonneg (E : selfAdjoint A →L[ℝ] κ → ℝ)
  have hd : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hY : 1 ≤ ((Fintype.card κ : ℝ) + 1) * (c₂ + 1) := by nlinarith
  have hX₁ : c₁ ≤ (Fintype.card κ + 1) * (c₁ + 1) * (c₂ + 1) := by
    calc c₁ ≤ (c₁ + 1) * 1 := by linarith
      _ ≤ (c₁ + 1) * ((Fintype.card κ + 1) * (c₂ + 1)) :=
          mul_le_mul_of_nonneg_left hY (by linarith)
      _ = _ := by ring
  have hX₂ : (Fintype.card κ + 1) * (c₂ + 1) ≤ (Fintype.card κ + 1) * (c₁ + 1) * (c₂ + 1) := by
    calc ((Fintype.card κ : ℝ) + 1) * (c₂ + 1) = 1 * ((Fintype.card κ + 1) * (c₂ + 1)) := by ring
      _ ≤ (c₁ + 1) * ((Fintype.card κ + 1) * (c₂ + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hX₂' : (Fintype.card κ : ℝ) * c₂ ^ 2 ≤ ((Fintype.card κ + 1) * (c₂ + 1)) ^ 2 := by
    calc (Fintype.card κ : ℝ) * c₂ ^ 2 ≤ (Fintype.card κ + 1) ^ 2 * (c₂ + 1) ^ 2 :=
          mul_le_mul (by nlinarith) (by nlinarith) (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hEz : ∀ z : selfAdjoint A, ∀ a, E z a = b.repr z a := fun z a ↦ by
    simp [hE, Module.Basis.equivFun_apply]
  refine ⟨(Fintype.card κ + 1) * (c₁ + 1) * (c₂ + 1), by positivity, fun z ↦ ⟨?_, ?_⟩⟩
  · have h1 : ‖z‖ ≤ c₁ * ‖E z‖ := by
      have := (E.symm : (κ → ℝ) →L[ℝ] selfAdjoint A).le_opNorm (E z)
      simpa using this
    have h2 : ‖E z‖ ^ 2 ≤ ∑ a, b.repr z a ^ 2 := by
      have h0 : 0 ≤ ∑ a, b.repr z a ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
      have : ‖E z‖ ≤ √(∑ a, b.repr z a ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
        fun a ↦ by
          rw [Real.norm_eq_abs, hEz]
          exact Real.abs_le_sqrt (single_le_sum (fun a _ ↦ sq_nonneg (b.repr z a)) (mem_univ a))
      calc ‖E z‖ ^ 2 ≤ √(∑ a, b.repr z a ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
        _ = _ := Real.sq_sqrt h0
    have h3 : ‖(z : A)‖ ^ 2 ≤ c₁ ^ 2 * ∑ a, b.repr z a ^ 2 := by
      have : ‖(z : A)‖ = ‖z‖ := rfl
      rw [this]
      calc ‖z‖ ^ 2 ≤ (c₁ * ‖E z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = c₁ ^ 2 * ‖E z‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    exact h3.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc₁ hX₁ 2)
      (sum_nonneg fun _ _ ↦ sq_nonneg _))
  · have h1 : ‖E z‖ ≤ c₂ * ‖z‖ := (E : selfAdjoint A →L[ℝ] κ → ℝ).le_opNorm z
    have h2 : ∑ a, b.repr z a ^ 2 ≤ Fintype.card κ * ‖E z‖ ^ 2 := by
      calc ∑ a, b.repr z a ^ 2 ≤ ∑ _a : κ, ‖E z‖ ^ 2 := sum_le_sum fun a _ ↦ by
            rw [← hEz, ← sq_abs, ← Real.norm_eq_abs]
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (E z) a) 2
        _ = _ := by simp
    have h3 : ∑ a, b.repr z a ^ 2 ≤ Fintype.card κ * c₂ ^ 2 * ‖(z : A)‖ ^ 2 := by
      have : ‖(z : A)‖ = ‖z‖ := rfl
      rw [this]
      calc ∑ a, b.repr z a ^ 2 ≤ Fintype.card κ * ‖E z‖ ^ 2 := h2
        _ ≤ Fintype.card κ * (c₂ * ‖z‖) ^ 2 := by gcongr
        _ = _ := by ring
    refine h3.trans (mul_le_mul_of_nonneg_right (hX₂'.trans ?_) (sq_nonneg _))
    exact pow_le_pow_left₀ (by positivity) hX₂ 2

open Matrix in
/-- **(14.15) at a background `U ≠ 1`: reduction to the coercivity of `T_U`** (reduction of rs17
(14.15) at `U`, through (7.10) with a defect
(`Matrix.one_sub_mul_sum_mul_norm_sq_le_re_star_dotProduct`,
`Matrix.sq_mul_sum_norm_sq_le_re_star_dotProduct_mul_inv_mul_conjTranspose_mulVec`), to two owed
inputs on the nonflat one-form operator `T_U` in the coordinates `levelBasis b K`: (i) `T_U`
positive semidefinite and invertible, the covariant principal coercivity (owed: rs17 O-1 / N1.1;
the carrier has it only at the constant curvature backgrounds `U_s`), and (ii) the energy (14.14)
of the lift at `U`, `⟨J_U y, T_U J_U y⟩ ≤ C ‖y‖²` (owed with it)). For `L ≥ 2` and a basis `b` of
the Lie algebra there are `r > 0` and `χ > 0` (the representation constants of `b`,
`exists_norm_sq_le_sum_repr_sq`) such that under the hypotheses of
`exists_sum_norm_towerBlockSumAverageNormalized_towerLift_sub_sq_le` and `χ² ε ≤ 1`, every level
`i ≤ K` has a lift `J_U` (one axial frame per column) for which every positive semidefinite
invertible `T` and every `y` with `⟨J_U y, T J_U y⟩ ≤ C ‖y‖²` satisfy
`(1 - χ² ε)² ‖y‖² ≤ C ⟨y, B T⁻¹ Bᵀ y⟩`, `B` the matrix of `P_i(U)`, `‖y‖²` the sum of the squares
of the coordinates, `ε = towerLiftDefectConst ι A L α₀ i = O(α₀ L^{-i})`. -/
theorem exists_sq_mul_sum_sq_le_toMatrix_towerBlockSumAverageNormalized (hL : 2 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) :
    ∃ r > 0, ∃ χ > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      4 * (3 * Fintype.card ι + 2) + 2 * (7 * Fintype.card ι + 5) ≤ N →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, TowerLoopsNear A L N K r U →
      ∀ α₀ : ℝ, 0 ≤ α₀ → 2 * α₀ < stepCompareRadius ι A L →
      432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3 →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ i, i ≤ K → χ ^ 2 * towerLiftDefectConst ι A L α₀ i ≤ 1 →
      ∃ J : (LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A) → FineField ι A L N K,
      ∀ T : Matrix (levelCoordIndex ι κ L N K) (levelCoordIndex ι κ L N K) ℝ, T.PosSemidef →
      IsUnit T → ∀ (C : ℝ) (y : LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A),
      ⇑((levelBasis b K).repr (J y)) ⬝ᵥ (T *ᵥ ⇑((levelBasis b K).repr (J y))) ≤
        C * ∑ p, (levelBasis b i).repr y p ^ 2 →
      (1 - χ ^ 2 * towerLiftDefectConst ι A L α₀ i) ^ 2 * ∑ p, (levelBasis b i).repr y p ^ 2 ≤
        C * (⇑((levelBasis b i).repr y) ⬝ᵥ
          ((LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
              (towerBlockSumAverageNormalized contourFamily U i) * T⁻¹ *
            (LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
              (towerBlockSumAverageNormalized contourFamily U i))ᵀ) *ᵥ
            ⇑((levelBasis b i).repr y))) := by
  obtain ⟨r, hr, H⟩ :=
    exists_sum_norm_towerBlockSumAverageNormalized_towerLift_sub_sq_le (ι := ι) (A := A) hL
  obtain ⟨χ, hχ, hb⟩ := exists_norm_sq_le_sum_repr_sq b
  refine ⟨r, hr, χ, hχ, fun N K _ hN hNb U hU α₀ hα₀ hρ hκ hUp i hi hχε ↦ ?_⟩
  obtain ⟨u, -, hu⟩ := H N K hN hNb U hU α₀ hα₀ hρ hκ hUp i hi
  refine ⟨fun y ↦ ∑ c, frameConjInv (u c) (towerLiftColumn hi c (selfAdjoint.unitaryConjLinear
    (levelGaugeN A L N K (u c) i c.site) (y c))), fun T hT hTu C y hx ↦ ?_⟩
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (0 : ℝ) < L - 1 := by linarith
  have hCB := stepBlockSumConst_nonneg (ι := ι) (A := A) L
  have hε0 : 0 ≤ towerLiftDefectConst ι A L α₀ i := by
    simp only [towerLiftDefectConst, blockSumCompareConst]
    positivity
  set ε := towerLiftDefectConst ι A L α₀ i with hε
  set P := towerBlockSumAverageNormalized contourFamily U i with hP
  set B := LinearMap.toMatrix (levelBasis b K) (levelBasis b i) P with hB
  set J := ∑ c, frameConjInv (u c) (towerLiftColumn hi c (selfAdjoint.unitaryConjLinear
    (levelGaugeN A L N K (u c) i c.site) (y c))) with hJ
  set X := ⇑((levelBasis b K).repr J) with hX
  set Y := ⇑((levelBasis b i).repr y) with hY
  have hsum : ∀ Z : LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A,
      ∑ p, (levelBasis b i).repr Z p ^ 2 = ∑ c, ∑ a, b.repr (Z c) a ^ 2 := fun Z ↦ by
    rw [Fintype.sum_prod_type]
    simp only [levelBasis_repr_apply]
  have hBX : B *ᵥ X = ⇑((levelBasis b i).repr (P J)) := LinearMap.toMatrix_mulVec_repr _ _ _ _
  have hdef : ∑ p, ‖(B *ᵥ X) p - Y p‖ ^ 2 ≤ (χ ^ 2 * ε) ^ 2 * ∑ p, ‖Y p‖ ^ 2 := by
    simp only [Real.norm_eq_abs, sq_abs]
    have e : ∑ p, ((B *ᵥ X) p - Y p) ^ 2 = ∑ p, (levelBasis b i).repr (P J - y) p ^ 2 := by
      rw [hBX]
      simp [hY, map_sub]
    rw [e, hsum, hY, hsum]
    calc ∑ c, ∑ a, b.repr ((P J - y) c) a ^ 2
        ≤ ∑ c, χ ^ 2 * ‖((P J - y) c : A)‖ ^ 2 := sum_le_sum fun c _ ↦ (hb _).2
      _ = χ ^ 2 * ∑ c, ‖(P J c : A) - (y c : A)‖ ^ 2 := by
          rw [mul_sum]
          rfl
      _ ≤ χ ^ 2 * (ε ^ 2 * ∑ c, ‖(y c : A)‖ ^ 2) := by gcongr; exact hu y
      _ ≤ χ ^ 2 * (ε ^ 2 * ∑ c, χ ^ 2 * ∑ a, b.repr (y c) a ^ 2) := by
          gcongr with c
          exact (hb _).1
      _ = (χ ^ 2 * ε) ^ 2 * ∑ c, ∑ a, b.repr (y c) a ^ 2 := by
          rw [← mul_sum]
          ring
  have h1 := Matrix.one_sub_mul_sum_mul_norm_sq_le_re_star_dotProduct (𝕜 := ℝ)
    (ω := fun _ ↦ 1) (fun _ ↦ zero_le_one) (y := Y) (v := B *ᵥ X) (ε := χ ^ 2 * ε)
    (by positivity)
    (by simpa using hdef)
  have h2 := Matrix.sq_mul_sum_norm_sq_le_re_star_dotProduct_mul_inv_mul_conjTranspose_mulVec
    (𝕜 := ℝ) hT hTu B (x := X) (y := Y) (θ := 1 - χ ^ 2 * ε) (C := C) (by linarith)
    (by simpa using h1) (by simpa [Real.norm_eq_abs, sq_abs] using hx)
  simpa [Real.norm_eq_abs, sq_abs, conjTranspose_eq_transpose_of_trivial] using h2

open Matrix in
/-- Every mixed retained row of the flat corrected bond derivative is the
native line sum, in the coordinates of the original Lie algebra. Its tower
level is selected by the row's own depth; the domains are arbitrary. This
identifies the existing symmetric centre-rooted operation at the flat field. -/
theorem toMatrix_towerBlockSumAverage_one_mulVec_levelBond
    (b : Module.Basis κ ℝ (selfAdjoint A)) (o : List ι) {k : ℕ} (hk : k ≤ K)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (S : Finset (ι → ZMod (towerSize L N K)))
    (X : levelCoordIndex ι κ L N K → ℝ) (c : Multiscale.LevelBond S L k Ω) (a : κ) :
    ((((L : ℝ) ^ (Fintype.card ι * (c.1.1.1 : ℕ))) *
        (LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - c.1.1.1))
          (towerBlockSumAverage contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
            (K - c.1.1.1)) *ᵥ X)
          (⟨towerIndex L N K (K - c.1.1.1) c.1.1.2, c.1.2⟩, a) : ℝ) : ℂ) =
      (Multiscale.levelLineSumMatrix S o L k Ω 1 *ᵥ
        fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ((X (⟨r.1.1, r.1.2⟩, r.2) : ℝ) : ℂ)) (c, a) := by
  have hj : (c.1.1.1 : ℕ) ≤ K := (Nat.le_of_lt_succ c.1.1.1.2).trans hk
  have hi : K - (c.1.1.1 : ℕ) ≤ K := Nat.sub_le _ _
  have he : K - (K - (c.1.1.1 : ℕ)) = c.1.1.1 := Nat.sub_sub_self hj
  have hc : towerCorner L N K (K - c.1.1.1)
      (towerIndex L N K (K - c.1.1.1) c.1.1.2) = c.1.1.2 := by
    apply towerCorner_towerIndex_of_blockCorner hi
    rw [he]
    exact c.2.1
  set Y := (levelBasis b K).equivFun.symm X with hY
  have hXY : X = ⇑((levelBasis b K).repr Y) := by
    rw [hY, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  set φ : A →ₗ[ℝ] ℝ := (b.coord a).comp (selfAdjointPart ℝ) with hφ
  have hφY : ∀ l, φ (Y l : A) = X (l, a) := fun l ↦ by
    rw [hXY, levelBasis_repr_apply, hφ, LinearMap.comp_apply, (Y l).2.selfAdjointPart_apply ℝ,
      Module.Basis.coord_apply]
  have hm : ((L : ℝ) ^ (Fintype.card ι * (c.1.1.1 : ℕ))) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  conv_lhs => rw [hXY, LinearMap.toMatrix_mulVec_repr, levelBasis_repr_apply]
  rw [Multiscale.levelLineSumMatrix_mulVec, Multiscale.levelLineSum_one_eq_blockLineSum]
  have h1 : b.repr ((towerBlockSumAverage contourFamily
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (K - c.1.1.1) Y)
        ⟨towerIndex L N K (K - c.1.1.1) c.1.1.2, c.1.2⟩) a =
      φ ((towerBlockSumAverage contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (K - c.1.1.1) Y
        ⟨towerIndex L N K (K - c.1.1.1) c.1.1.2, c.1.2⟩ : selfAdjoint A) :
          A) := by
    rw [hφ, LinearMap.comp_apply,
      (towerBlockSumAverage contourFamily _ (K - c.1.1.1) Y
        ⟨towerIndex L N K (K - c.1.1.1) c.1.1.2, c.1.2⟩).2.selfAdjointPart_apply ℝ,
      Module.Basis.coord_apply]
  rw [h1, map_towerBlockSumAverage_one φ hi, he, hc, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
  simp only [Multiscale.blockLineSum, hφY, euclideanField,
    WithLp.ofLp_sum, Finset.sum_apply, Complex.ofReal_sum]

open Matrix in
omit [DecidableEq κ] in
/-- **The tower average at the trivial field is the line-sum matrix** (the bridge between the two
encodings of CMP 99 (3.15) at `U = 1`, through (L4), `map_towerBlockSumAverage_one`): in the
coordinates of a basis `b` of the Lie algebra, the matrix of the tower `Q^B_i(1)` on the links of
level `i` (as level bonds, `towerLevelBond`) is `L^{-d (K - i)}` times `levelLineSumMatrix` of the
geometry with every domain the whole torus and `K - i` layers, its colours the coordinates of `b`:
`L^{d (K-i)} (toMatrix Q^B_i(1) X)(c, a) = (levelLineSumMatrix … 1 v)(towerLevelBond c, a)` with
`v((x, μ), a) = X((x, μ), a)`. -/
theorem toMatrix_towerBlockSumAverage_one_mulVec [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (o : List ι) {i : ℕ} (hi : i ≤ K)
    (X : levelCoordIndex ι κ L N K → ℝ) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (a : κ) :
    ((((L : ℝ) ^ (Fintype.card ι * (K - i))) *
        (LinearMap.toMatrix (levelBasis b K) (levelBasis b i) (towerBlockSumAverage contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i) *ᵥ X) (c, a) : ℝ) :
        ℂ) =
      (Multiscale.levelLineSumMatrix univ o L (K - i) (fun _ ↦ univ) 1 *ᵥ
        fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ((X (⟨r.1.1, r.1.2⟩, r.2) : ℝ) : ℂ))
        (towerLevelBond hi c, a) := by
  have h := toMatrix_towerBlockSumAverage_one_mulVec_levelBond b o (Nat.sub_le K i)
    (fun _ ↦ univ) univ X (towerLevelBond hi c) a
  have he : K - (K - i) = i := Nat.sub_sub_self hi
  simp only [towerLevelBond, Fin.val_last] at h
  let f (j : ℕ) : ℂ :=
    ((((L : ℝ) ^ (Fintype.card ι * (K - i))) *
      (LinearMap.toMatrix (levelBasis b K) (levelBasis b j)
        (towerBlockSumAverage contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) j) *ᵥ X)
        (⟨towerIndex L N K j (towerCorner L N K i c.site), c.dir⟩, a) : ℝ) : ℂ)
  have hf : f (K - (K - i)) = f i := congrArg f he
  simpa only [f, towerIndex_towerCorner hi, Multiscale.levelLineSumMatrix_mulVec,
    towerLevelBond, Fin.val_last] using hf.symm.trans h

end Coordinates

end LatticeGauge
