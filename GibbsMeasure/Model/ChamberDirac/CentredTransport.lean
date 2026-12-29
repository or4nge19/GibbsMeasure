/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LevelZeroCovariance

/-!
# FBM1's centred blocks as the carrier's cornered blocks, translated

FBM1 and QED3 centre their blocks: the unit blocks `Δ_z = {c : |c - z|_∞ < 1/2}`, the `L`-blocks
`E_{z'} = {c : |c - z'|_∞ < L/2}`, `z' ∈ L ℤ³` (QED3.tex 31a47c5 l.6884–6887), and the `M`-cubes
`{c : |c - z_□|_∞ < M/2}`, `z_□ ∈ M ℤ³` (l.7210–7211). The carrier's blocks are cornered
(`blockIndex`, `blockCenter`, `cubeCorner`). For odd sides one translation `x ↦ x + ⌊s/2⌋`
carries the centred geometry to the cornered one (`LatticeGauge.blockIndex_add_half_pow_eq_iff`).
This file conjugates the carrier's objects by that translation (the lattice map
`g = blockSymm 1 1 ⌊s/2⌋`, `x ↦ x + ⌊s/2⌋`, with its chamber lift `Φ`) and identifies the
conjugates with the source's centred objects, written out in the carrier's primitives.

## Main results

* `LatticeGauge.blockCenter_blockIndex_add_half`: for odd `t ∣ s` with `s / t` odd the carrier's
  block centre of `y + ⌊s/2⌋` is the centred centre `t ⌊(y + ⌊t/2⌋) / t⌋` of `y`, translated.
* `LatticeGauge.Abelian.nestedContourSumₗ_add_half_fieldAct`: the carrier's nested contour sum
  from the translated site, of the translated field, is the sum of the contour averages along the
  centred centres `L^j ⌊(y + ⌊L^j/2⌋) / L^j⌋`, `j ≤ k` (FBM1 §1, the centred `τ_k`).
* `AffineSignedPerm.blockSymm_one_one_smul` (in `LatticeGauge/BlockSymmetry`): `blockSymm 1 1 a`
  is the translation by `a`.
* `AffineSignedPerm.nestedPhaseMap_translate_half`: on the torus, the carrier's phases at `g x`
  are the centred phases at `x` of the pulled-back connection `g* A`.
* `AffineSignedPerm.submatrix_chamberDiracC_add_blockMeanUnits_smul`: covariance of
  `F₀ = D_A + c Π_{φ_L}` under every lattice map `g` with an even spin intertwiner, the blocks
  transported (`β ∘ g`), no block preservation assumed;
  `AffineSignedPerm.submatrix_chamberDiracC_add_blockMeanUnits_translate`: its translation case.
* `EuclideanSpace.torusCoarse_add_half`: the carrier's `L`-blocks of `x + ⌊s/2⌋` are FBM1's
  centred `L`-blocks, labelled `torusCoarse L N' (x + ⌊L/2⌋)`, relabelled.
* `AffineSignedPerm.submatrix_chamberDiracC_add_blockMeanUnits_translate_half`: FBM1's level-zero
  `F₀` with centred block means and centred phases is the carrier's `F₀`, translated.
* `AffineSignedPerm.submatrix_cutoffMatrix_translate_half`: FBM1's cutoffs of the centred
  `M`-cubes (centres `z_□ = M k`) are the carrier's, translated;
  `AffineSignedPerm.chartSite_eq_blockSymm_smul_half`: the carrier's charts are the translates of
  the charts based at `z_□ = M k`.
* `AffineSignedPerm.submatrix_chartInverse_trans_symm`, `AffineSignedPerm.submatrix_lie`,
  `AffineSignedPerm.submatrix_polymerKernel`: local inverses, brackets and polymer propagators
  under relabellings.
* `AffineSignedPerm.submatrix_levelZeroPolymerKernel_translate_half`: the carrier's level-zero
  propagator, translated, is the polymer propagator built from the centred cutoffs, the charts
  based at `z_□`, and the translated operator;
  `AffineSignedPerm.localDeterminantZero_translate_half`: the level-zero term `Ẽ₀` of the
  translated objects is the carrier's.
* `EuclideanSpace.torusCoarse_pow_zero_add_intCast`: `torusCoarse (L ^ 0) N` commutes with integer
  translations.
* `AffineSignedPerm.submatrix_levelZeroOperator_translate_half`: FBM1's centred `F₀^c(g* A)` is
  `F₀(A)(Φ ·, Φ ·)` on the torus `(ℤ/L⁰ L N')^(n+1)` of the level-zero statement;
  `AffineSignedPerm.det_levelZeroOperator_pullback_translate_half`: `det F₀^c(g* A) = det F₀(A)`;
  `AffineSignedPerm.det_levelZeroOperator_add_pullback_of_invariant`:
  `det F₀^c(A + g* C) = det F₀(A + C)` for a translation-invariant `A`;
  `AffineSignedPerm.localDeterminantZero_levelZeroOperator_pullback_translate_half`:
  `Ẽ^c₀(Z, g* A) = Ẽ₀(Z, A)`.
* `AffineSignedPerm.torusCoarse_blockSymm_one_one_smul_half`,
  `AffineSignedPerm.submatrix_blockAverageUnits_translate_half`,
  `AffineSignedPerm.submatrix_blockLiftUnits_translate_half`: at every depth `k` the carrier's
  fine block average and lift, relabelled by `Φ` on the fine chambers and by `· + ⌊M/2⌋` on the
  coarse sites, are FBM1's centred block maps at `g* A` (DEF-W111-CHAR (a3)).

Not here (DEF-W111-CHAR (a)): the restatement of FBM1 Proposition 6.1 at the character on the
source's centred objects and domain (the `11 M` enlargements of the centred cubes) and the
transport at depth `k₀ ≥ 1` (coarse transports, `localDeterminantC`) are in
`ChamberDirac/CentredCharacter` and `ChamberDirac/CentredDepth`
(`AffineSignedPerm.exists_chargeCeiling_centred_expansion_add_seam_forall_level`).

Home (later): `blockCenter_blockIndex_add_half`, `odd_div_pow_of_le` next to `blockCenter`
(`LatticeGauge/Block`); `nestedContourSumₗ_add_half_fieldAct` in
`LatticeGauge/Abelian/NestedContourSymmetry`; `torusCoarse_add_half` next to `torusCoarse`;
`nestedPhaseMap_translate_half` in
`ChamberDirac/LatticeCovariance`; `submatrix_chamberDiracC_add_blockMeanUnits_smul` in
`ChamberDirac/LevelZeroCovariance` (the block-symmetry version becomes its corollary);
`submatrix_chartInverse_trans_symm`, `submatrix_lie`, `submatrix_polymerKernel`,
`submatrix_cutoffMatrix_translate_half`, `chartSite_eq_blockSymm_smul_half` in
`ChamberDirac/LocalInverseCovariance`.

## References

* FBM1: *Chamber fermion locality and local integration* (QED3/OLD/Submanuscripts), §1, §3.3.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell CubicalCochain Parametrix
open scoped Kronecker

namespace LatticeGauge

/-- **The carrier's block centres after the translation by `⌊s/2⌋` are the centred centres**:
for odd `t` with `t ∣ s` and `s / t` odd, the centre of the carrier's block of side `t` of
`y + ⌊s/2⌋` is `t ⌊(y + ⌊t/2⌋) / t⌋ + ⌊s/2⌋`; here `t ⌊(y + ⌊t/2⌋) / t⌋` is the centre of the
centred block `{c : |c - t z|_∞ ≤ ⌊t/2⌋}` of `y` (`blockIndex_add_half_pow_eq_iff`). -/
theorem blockCenter_blockIndex_add_half {ι : Type*} {t s : ℕ} (ht : Odd t) (hts : t ∣ s)
    (hodd : Odd (s / t)) (y : ι → ℤ) :
    blockCenter t (blockIndex t (y + fun _ ↦ ((s / 2 : ℕ) : ℤ))) =
      (t : ℤ) • blockIndex t (y + fun _ ↦ ((t / 2 : ℕ) : ℤ)) + fun _ ↦ ((s / 2 : ℕ) : ℤ) := by
  obtain ⟨m, rfl⟩ := hts
  rw [Nat.mul_div_cancel_left m ht.pos] at hodd
  obtain ⟨a, rfl⟩ := ht
  obtain ⟨b, rfl⟩ := hodd
  have h1 : (2 * a + 1) * (2 * b + 1) / 2 = (2 * a + 1) * b + a := by
    rw [show (2 * a + 1) * (2 * b + 1) = 2 * ((2 * a + 1) * b + a) + 1 by ring]
    generalize (2 * a + 1) * b + a = K
    omega
  have h2 : (2 * a + 1) / 2 = a := by omega
  funext μ
  simp only [blockCenter, blockIndex, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2]
  push_cast
  rw [show y μ + ((2 * (a : ℤ) + 1) * b + a) = (y μ + a) + b * (2 * a + 1) by ring,
    Int.add_mul_ediv_right _ _ (by positivity)]
  ring

/-- For odd `L`, `L^k ∣ s` and `s / L^k` odd, every `s / L^j`, `j ≤ k`, is odd. -/
theorem odd_div_pow_of_le {L k s j : ℕ} (hL : Odd L) (hks : L ^ k ∣ s) (hodd : Odd (s / L ^ k))
    (hj : j ≤ k) : Odd (s / L ^ j) := by
  obtain ⟨m, rfl⟩ := hks
  rw [Nat.mul_div_cancel_left m (pow_pos hL.pos k)] at hodd
  rw [show L ^ k = L ^ j * L ^ (k - j) by rw [← pow_add, Nat.add_sub_cancel' hj], mul_assoc,
    Nat.mul_div_cancel_left _ (pow_pos hL.pos j)]
  exact hL.pow.mul hodd

end LatticeGauge

namespace LatticeGauge.Abelian

variable {X ι : Type*} [AddCommGroup X] [Fintype ι] [DecidableEq ι]

/-- **FBM1's centred phases are the carrier's, translated** (FBM1 §1, `τ_k A`: the sum along the
centres of the nested blocks of the contour averages): for odd `L`, `L^k ∣ s` with `s / L^k` odd
and the translation `φ x = x + p ⌊s/2⌋` (directions and signs `1`), the carrier's nested contour
sum from `y + ⌊s/2⌋` of the moved field is the sum over `j < k` of the contour averages from the
centred centre `c_{j+1}` with offset `c_j - c_{j+1}`, `c_j = L^j ⌊(y + ⌊L^j/2⌋) / L^j⌋`
(`blockCenter_blockIndex_add_half`, `contourSumₗ_fieldAct`). -/
theorem nestedContourSumₗ_add_half_fieldAct (p : (ι → ℤ) →+ X) {L k s : ℕ} (hL : Odd L)
    (hks : L ^ k ∣ s) (hodd : Odd (s / L ^ k)) {φ : X ≃ X} {σ : Equiv.Perm ι} {sg : ι → ℤˣ}
    (hφ : ∀ x, φ x = x + p fun _ ↦ ((s / 2 : ℕ) : ℤ)) (hσ : σ = 1) (hsg : ∀ i, sg i = 1)
    (A : LatticeLink X ι → ℝ) (y : ι → ℤ) :
    nestedContourSumₗ p L k (y + fun _ ↦ ((s / 2 : ℕ) : ℤ))
        (fieldAct (fun ν ↦ p (Pi.single ν 1)) φ σ sg A) =
      ∑ j ∈ range k, contourSumₗ (fun ν ↦ p (Pi.single ν 1))
        (p (((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
          (y + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ))))
        (((L ^ j : ℕ) : ℤ) • blockIndex (L ^ j) (y + fun _ ↦ ((L ^ j / 2 : ℕ) : ℤ)) -
          ((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
            (y + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ))) A := by
  subst hσ
  have hφ' : ∀ x i, φ (x + p (Pi.single i 1)) =
      φ x + ((sg i : ℤˣ) : ℤ) • p (Pi.single ((1 : Equiv.Perm ι) i) 1) := fun x i ↦ by
    rw [hφ, hφ, hsg, Units.val_one, one_smul, Equiv.Perm.one_apply, add_right_comm]
  have hc : ∀ j ≤ k, blockCenter (L ^ j) (blockIndex (L ^ j) (y + fun _ ↦ ((s / 2 : ℕ) : ℤ))) =
      ((L ^ j : ℕ) : ℤ) • blockIndex (L ^ j) (y + fun _ ↦ ((L ^ j / 2 : ℕ) : ℤ)) +
        fun _ ↦ ((s / 2 : ℕ) : ℤ) := fun j hj ↦
    blockCenter_blockIndex_add_half hL.pow ((pow_dvd_pow L hj).trans hks)
      (odd_div_pow_of_le hL hks hodd hj) y
  simp only [nestedContourSumₗ]
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  rw [hc j hj'.le, hc (j + 1) hj', add_sub_add_right_eq_sub, map_add, ← hφ]
  have h := contourSumₗ_fieldAct hφ' A
    (p (((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
      (y + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ))))
    (((L ^ j : ℕ) : ℤ) • blockIndex (L ^ j) (y + fun _ ↦ ((L ^ j / 2 : ℕ) : ℤ)) -
      ((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
        (y + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ)))
  have h1 : ∀ ν, (1 : Equiv.Perm ι).symm ν = ν := fun _ ↦ rfl
  simp only [h1, hsg, Units.val_one, one_mul] at h
  exact h

end LatticeGauge.Abelian

namespace EuclideanSpace

/-- **The carrier's `L`-blocks after the translation by `⌊s/2⌋` are FBM1's centred `L`-blocks,
relabelled**: for odd `L`, `L ∣ s` and `s / L` odd, on the torus `(ℤ/L N')^ι` the block of
`x + ⌊s/2⌋` is the block of `x + ⌊L/2⌋` shifted by `⌊(s/L)/2⌋`. The labels
`torusCoarse L N' (x + ⌊L/2⌋)` are the centred blocks `E_{L z} = {c : |c - L z|_∞ < L/2}` of FBM1
(QED3.tex 31a47c5 l.6884–6887; on the lifts, `LatticeGauge.blockIndex_add_half_pow_eq_iff`). -/
theorem torusCoarse_add_half {ι : Type*} {L N' s : ℕ} [NeZero L] [NeZero N'] (hL : Odd L)
    (hdvd : L ∣ s) (hodd : Odd (s / L)) (x : ι → ZMod (L * N')) :
    torusCoarse L N' (x + fun _ ↦ (((s / 2 : ℕ) : ℤ) : ZMod (L * N'))) =
      torusCoarse L N' (x + fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))) +
        fun _ ↦ (((s / L / 2 : ℕ) : ℤ) : ZMod N') := by
  obtain ⟨m, rfl⟩ := hdvd
  rw [Nat.mul_div_cancel_left m hL.pos] at hodd ⊢
  have key : L * m / 2 = L / 2 + L * (m / 2) := by
    obtain ⟨a, rfl⟩ := hL
    obtain ⟨b, rfl⟩ := hodd
    rw [show (2 * a + 1) * (2 * b + 1) = 2 * ((2 * a + 1) * b + a) + 1 by ring,
      show (2 * b + 1) / 2 = b by omega, show (2 * a + 1) / 2 = a by omega]
    generalize (2 * a + 1) * b = K
    omega
  have hcast : ∀ c : ℕ, (x + fun _ ↦ (((c : ℕ) : ℤ) : ZMod (L * N'))) =
      fun i ↦ (((ZMod.torusLift x i + c : ℤ)) : ZMod (L * N')) := fun c ↦ by
    funext i
    simp [ZMod.torusLift_apply]
  have hL0 : (L : ℤ) ≠ 0 := by exact_mod_cast hL.pos.ne'
  rw [hcast, hcast, torusCoarse_intCast, torusCoarse_intCast, key]
  funext i
  simp only [Pi.add_apply]
  rw [show ZMod.torusLift x i + ((L / 2 + L * (m / 2) : ℕ) : ℤ) =
      (ZMod.torusLift x i + ((L / 2 : ℕ) : ℤ)) + ((m / 2 : ℕ) : ℤ) * L by push_cast; ring,
    Int.add_mul_ediv_right _ _ hL0, Int.cast_add]

/-- **The level-zero coarsening commutes with the translations**: `torusCoarse (L ^ 0) N` reads a
site of `(ℤ/L⁰N)^ι` in `(ℤ/N)^ι`, so it carries `x + a` to its value at `x` plus `a`. -/
theorem torusCoarse_pow_zero_add_intCast {ι : Type*} (L : ℕ) [NeZero L] {N : ℕ} [NeZero N]
    (x : ι → ZMod (L ^ 0 * N)) (a : ι → ℤ) :
    torusCoarse (L ^ 0) N (x + fun i ↦ ((a i : ℤ) : ZMod (L ^ 0 * N))) =
      torusCoarse (L ^ 0) N x + fun i ↦ ((a i : ℤ) : ZMod N) := by
  have hx : x = fun i ↦ ((ZMod.torusLift x i : ℤ) : ZMod (L ^ 0 * N)) := funext fun i ↦ by
    rw [ZMod.torusLift_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hxa : (x + fun i ↦ ((a i : ℤ) : ZMod (L ^ 0 * N))) =
      fun i ↦ (((ZMod.torusLift x i + a i : ℤ)) : ZMod (L ^ 0 * N)) := funext fun i ↦ by
    rw [Pi.add_apply, Int.cast_add, ZMod.torusLift_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hxa, torusCoarse_intCast]
  conv_rhs => rw [hx, torusCoarse_intCast]
  funext i
  simp

end EuclideanSpace

namespace AffineSignedPerm

open LatticeGauge.Abelian ZMod EuclideanSpace

variable {n : ℕ}

/-- **The carrier's phases at the translated site are FBM1's centred phases** (FBM1 §1,
`ψ_A = e^{i q τ_k A}` with centred nested blocks): for odd `L`, `L^k ∣ s` with `s / L^k` odd and
`L^k ∣ M`, on the torus `(ℤ/M)^(n+1)` with `g = blockSymm 1 1 ⌊s/2⌋` (`x ↦ x + ⌊s/2⌋`), the
carrier's phase `τ_k A` at `g x` is the sum over `j < k` of the contour averages of the pulled-back
connection `g* A` from the centred centre `c_{j+1}` with offset `c_j - c_{j+1}`,
`c_j = L^j ⌊(x̃ + ⌊L^j/2⌋) / L^j⌋`, `x̃ = torusLift x`
(`LatticeGauge.Abelian.nestedContourSumₗ_add_half_fieldAct`). -/
theorem nestedPhaseMap_translate_half {L k s M : ℕ} [NeZero M] (hL : Odd L) (hM : L ^ k ∣ M)
    (hks : L ^ k ∣ s) (hodd : Odd (s / L ^ k))
    (A : CubicalCell (Fin (n + 1) → ZMod M) (Fin (n + 1)) 1 → ℂ)
    (v : (Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1))) :
    (∑ j ∈ range k, contourSumₗ (fun ν ↦ torusCast M (Pi.single ν 1))
        (torusCast M (((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
          (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ))))
        (((L ^ j : ℕ) : ℤ) • blockIndex (L ^ j) (torusLift v.1 + fun _ ↦ ((L ^ j / 2 : ℕ) : ℤ)) -
          ((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
            (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ)))).complexExtend
        (latticeLinkField (pullback
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((s / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single M)).toFun
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((s / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single M)).dirs
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((s / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single M)).sign
          (fun μ ↦ torusCast M (Pi.single μ 1)) 1 A)) =
      nestedPhaseMap (torusCast M) L k torusLift A
        ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((s / 2 : ℕ) : ℤ)) • v.1, v.2) := by
  set g := blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((s / 2 : ℕ) : ℤ) with hg
  set ψ := g.toLatticeIsometry (torusCast_single M) with hψ
  have hgx : ∀ x : Fin (n + 1) → ZMod M,
      g • x = x + torusCast M (fun _ ↦ ((s / 2 : ℕ) : ℤ)) := fun x ↦ by
    rw [hg, blockSymm_one_one_smul]
    rfl
  have hφ : ∀ x, ψ.toEquiv x = x + torusCast M (fun _ ↦ ((s / 2 : ℕ) : ℤ)) := hgx
  have hσ : ψ.dirs = 1 := rfl
  have hsg : ∀ i, ψ.sign i = 1 := fun _ ↦ rfl
  have hlift : nestedContourSumₗ (torusCast M) L k (torusLift (g • v.1)) =
      nestedContourSumₗ (torusCast M) L k (torusLift v.1 + fun _ ↦ ((s / 2 : ℕ) : ℤ)) := by
    obtain ⟨N', hN'⟩ := hM
    have h := eq_torusLift_torusCast_add_smul M (torusLift v.1 + fun _ ↦ ((s / 2 : ℕ) : ℤ))
    rw [map_add, torusCast_torusLift, ← hgx] at h
    obtain ⟨W, hW⟩ : ∃ W : Fin (n + 1) → ℤ,
        torusLift v.1 + (fun _ ↦ ((s / 2 : ℕ) : ℤ)) = torusLift (g • v.1) + (M : ℤ) • W :=
      ⟨_, h⟩
    have hMW : (M : ℤ) • W = ((L ^ k : ℕ) : ℤ) • ((N' : ℤ) • W) := by
      rw [← mul_smul, hN', Nat.cast_mul]
    rw [hW, hMW]
    refine (nestedContourSumₗ_add_pow_smul _ hL.pos _ _ ?_).symm
    rw [← hMW, torusCast_smul_self]
  have hmain : ∀ f : ℂ →ₗ[ℝ] ℝ,
      (∑ j ∈ range k, contourSumₗ (fun ν ↦ torusCast M (Pi.single ν 1))
        (torusCast M (((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
          (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ))))
        (((L ^ j : ℕ) : ℤ) • blockIndex (L ^ j) (torusLift v.1 + fun _ ↦ ((L ^ j / 2 : ℕ) : ℤ)) -
          ((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
            (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ))))
        (fun l ↦ f (latticeLinkField
          (pullback ψ.toFun ψ.dirs ψ.sign (fun μ ↦ torusCast M (Pi.single μ 1)) 1 A) l)) =
      nestedContourSumₗ (torusCast M) L k (torusLift (g • v.1))
        (fun l ↦ f (latticeLinkField A l)) := fun f ↦ by
    rw [LinearMap.sum_apply, hlift, ← fieldAct_latticeLinkField_pullback ψ f A]
    exact (nestedContourSumₗ_add_half_fieldAct _ hL hks hodd hφ hσ hsg _ _).symm
  apply Complex.ext
  · rw [nestedPhaseMap_apply, LinearMap.re_complexExtend, LinearMap.re_complexExtend]
    exact hmain Complex.reLm
  · rw [nestedPhaseMap_apply, LinearMap.im_complexExtend, LinearMap.im_complexExtend]
    exact hmain Complex.imLm

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **Covariance of `F₀ = D_A + c Π_{φ_L}` under a lattice map, blocks transported**: for every
affine signed permutation `g` of the torus `(ℤ/N)^(n+1)` with chamber lift `Φ` and an even spin
intertwiner `S S' = 1` of its linear part, `(D_{e^{iqA}} + c Π_{β, φ_L})(Φ ·, Φ ·)` is
`(1 ⊗ S) (D_{e^{iq g* A}} + c Π_{β ∘ g, φ_L ∘ Φ}) (1 ⊗ S')`.
No block preservation is assumed: the block map is transported (`submatrix_blockMeanUnits`); for
the block symmetries of aligned blocks it is the old one
(`submatrix_chamberDiracC_add_blockMeanUnits_blockSymm_smul`). -/
theorem submatrix_chamberDiracC_add_blockMeanUnits_smul {N : ℕ} [NeZero N] {B : Type*}
    [DecidableEq B] (β : (Fin (n + 1) → ZMod N) → B) {γ : Fin (n + 1) → Matrix s s ℂ}
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M q : ℝ) (g : AffineSignedPerm (Fin (n + 1)))
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (g.right * r') i = S * bondHopping γ w ρ r' i * S') (c : ℂ)
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) :
    (chamberDiracC (torusCast N) γ w ρ M (expLinkC q A) +
        c • blockMeanUnits (s := s) (fun v ↦ β v.1) φL).submatrix
        ((chamberEquiv (MulAction.toPerm g) g.right).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm g) g.right).prodCongr (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        (chamberDiracC (torusCast N) γ w ρ M
          (expLinkC q (pullback (g.toLatticeIsometry (torusCast_single N)).toFun
            (g.toLatticeIsometry (torusCast_single N)).dirs
            (g.toLatticeIsometry (torusCast_single N)).sign
            (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A)) +
          c • blockMeanUnits (fun v ↦ β (g • v.1))
            (φL ∘ chamberEquiv (MulAction.toPerm g) g.right)) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') := by
  have hp := torusCast_single (ι := Fin (n + 1)) N
  have hRr := signedPerm_toLatticeIsometry g hp
  have hφ : ∀ x v, MulAction.toPerm g (x + torusCast N v) =
      MulAction.toPerm g x + torusCast N (g.right • v) := fun x v ↦ by
    have h := (g.toLatticeIsometry hp).toFun_add x v
    rw [hRr] at h
    exact h
  have hz : ∀ x i, bondPhaseC (torusCast N) (expLinkC q A)
      (chamberMap (MulAction.toPerm g) g.right x) i =
      bondPhaseC (torusCast N) (expLinkC q (pullback
          (g.toLatticeIsometry (torusCast_single N)).toFun
          (g.toLatticeIsometry (torusCast_single N)).dirs
          (g.toLatticeIsometry (torusCast_single N)).sign
          (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A)) x i := fun x i ↦ by
    have h := bondPhaseC_expLinkC_pullback (g.toLatticeIsometry hp) q A x i
    rw [hRr] at h
    exact h
  have hP : (blockMeanUnits (s := s) (fun v ↦ β v.1) φL).submatrix
        ((chamberEquiv (MulAction.toPerm g) g.right).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm g) g.right).prodCongr (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        blockMeanUnits (fun v ↦ β (g • v.1)) (φL ∘ chamberEquiv (MulAction.toPerm g) g.right) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') := by
    rw [submatrix_blockMeanUnits, kronecker_one_mul_blockMeanUnits, Matrix.mul_assoc,
      ← mul_kronecker_mul, Matrix.one_mul, hS, one_kronecker_one, Matrix.mul_one]
    rfl
  exact submatrix_prodCongr_chamberDiracC_add_smul_eq_mul_mul M hφ hz hS hB _ _ hP c

omit [Fintype s] in
/-- **Covariance of `F₀` under a translation**: for `g = blockSymm 1 1 a` (`x ↦ x + a`) with
chamber lift `Φ`, `(D_{e^{iqA}} + c Π_{β, φ_L})(Φ ·, Φ ·)` is
`D_{e^{iq g* A}} + c Π_{β(· + a), φ_L ∘ Φ}`
(`submatrix_chamberDiracC_add_blockMeanUnits_smul` at `S = S' = 1`). -/
theorem submatrix_chamberDiracC_add_blockMeanUnits_translate {N : ℕ} [NeZero N] {B : Type*}
    [DecidableEq B] [Finite s] (β : (Fin (n + 1) → ZMod N) → B) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M q : ℝ) (a : Fin (n + 1) → ℤ) (c : ℂ)
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) :
    (chamberDiracC (torusCast N) γ w ρ M (expLinkC q A) +
        c • blockMeanUnits (s := s) (fun v ↦ β v.1) φL).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm 1 1 a)) 1).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm 1 1 a)) 1).prodCongr (Equiv.refl s)) =
      chamberDiracC (torusCast N) γ w ρ M
          (expLinkC q (pullback ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).toFun
            ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).dirs
            ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).sign
            (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A)) +
        c • blockMeanUnits (fun v ↦ β (v.1 + fun i ↦ (a i : ZMod N)))
          (φL ∘ chamberEquiv (MulAction.toPerm (blockSymm 1 1 a)) 1) := by
  have := Fintype.ofFinite s
  have h := submatrix_chamberDiracC_add_blockMeanUnits_smul β (γ := γ) (w := w) (ρ := ρ) M q
    (blockSymm 1 1 a) (S := (1 : Matrix s s ℂ)) (S' := 1) (Matrix.one_mul 1) (fun r' i ↦ by
      rw [blockSymm_right, _root_.one_mul, Matrix.one_mul, Matrix.mul_one]) c A φL
  rw [one_kronecker_one, Matrix.one_mul, Matrix.mul_one] at h
  simp only [blockSymm_right, blockSymm_one_one_smul] at h
  exact h

omit [Fintype s] in
/-- **FBM1's level-zero operator with centred blocks and centred phases is the carrier's,
translated** (DEF-W111-CHAR (a), the operator): for odd `L`, `L ∣ s` with `s / L` odd, on
the torus `(ℤ/L N')^(n+1)` with `g = blockSymm 1 1 ⌊s/2⌋` (`x ↦ x + ⌊s/2⌋`) and chamber lift
`Φ`, the carrier's `F₀(A) = D_{e^{iqA}} + c Π_L(A)` (cornered blocks `torusCoarse L N'`,
phases `e^{i q τ₁ A}`) at `(Φ ·, Φ ·)` is `D_{e^{iq A'}} + c Π^c_L(A')` at the pulled-back
connection `A' = g* A`, where `Π^c_L` is the block mean over FBM1's centred `L`-blocks
`E_{L z}` (labels `torusCoarse L N' (x + ⌊L/2⌋)`, `EuclideanSpace.torusCoarse_add_half`) with
FBM1's centred phases `e^{i q τ^c A'}`, `τ^c A'(x)` the contour average of `A'` from the
centred block centre `L ⌊(x̃ + ⌊L/2⌋) / L⌋` to `x̃ = torusLift x` (QED3.tex 31a47c5
l.6884–6887; FBM1 §1). -/
theorem submatrix_chamberDiracC_add_blockMeanUnits_translate_half {L N' sc : ℕ} [NeZero L]
    [NeZero N'] [Finite s] (hL : Odd L) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M q : ℝ) (c : ℂ)
    (A : CubicalCell (Fin (n + 1) → ZMod (L * N')) (Fin (n + 1)) 1 → ℂ) :
    (chamberDiracC (torusCast (L * N')) γ w ρ M (expLinkC q A) +
        c • blockMeanUnits (s := s) (fun v ↦ torusCoarse L N' v.1)
          (expPhaseC q (nestedPhaseMap (torusCast (L * N')) L 1 torusLift) A)).submatrix
        ((chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s)) =
      chamberDiracC (torusCast (L * N')) γ w ρ M (expLinkC q (pullback
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single (L * N'))).toFun
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single (L * N'))).dirs
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single (L * N'))).sign
          (fun μ ↦ torusCast (L * N') (Pi.single μ 1)) 1 A)) +
        c • blockMeanUnits (s := s)
          (fun v ↦ torusCoarse L N' (v.1 + fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
          (expPhaseC q (fun B v ↦ (contourSumₗ
              (fun ν : Fin (n + 1) ↦ torusCast (L * N') (Pi.single ν 1))
              (torusCast (L * N')
                ((L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
              (torusLift v.1 -
                (L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField B))
            (pullback
              ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                (torusCast_single (L * N'))).toFun
              ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                (torusCast_single (L * N'))).dirs
              ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                (torusCast_single (L * N'))).sign
              (fun μ ↦ torusCast (L * N') (Pi.single μ 1)) 1 A)) := by
  have hk1 : ∀ y : Fin (n + 1) → ℤ,
      (∑ j ∈ range 1, contourSumₗ (fun ν : Fin (n + 1) ↦ torusCast (L * N') (Pi.single ν 1))
        (torusCast (L * N') (((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
          (y + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ))))
        (((L ^ j : ℕ) : ℤ) • blockIndex (L ^ j) (y + fun _ ↦ ((L ^ j / 2 : ℕ) : ℤ)) -
          ((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
            (y + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ)))) =
      contourSumₗ (fun ν : Fin (n + 1) ↦ torusCast (L * N') (Pi.single ν 1))
        (torusCast (L * N') ((L : ℤ) • blockIndex L (y + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
        (y - (L : ℤ) • blockIndex L (y + fun _ ↦ ((L / 2 : ℕ) : ℤ))) := fun y ↦ by
    have h0 : ((L ^ 0 : ℕ) : ℤ) • blockIndex (L ^ 0) (y + fun _ ↦ ((L ^ 0 / 2 : ℕ) : ℤ)) = y := by
      funext μ
      simp [blockIndex]
    rw [Finset.sum_range_one, h0, zero_add, pow_one]
  have hphase : ∀ v : (Fin (n + 1) → ZMod (L * N')) × SignedPerm (Fin (n + 1)),
      nestedPhaseMap (torusCast (L * N')) L 1 torusLift A
          (chamberEquiv (MulAction.toPerm
            (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1 v) =
        (contourSumₗ (fun ν : Fin (n + 1) ↦ torusCast (L * N') (Pi.single ν 1))
            (torusCast (L * N')
              ((L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
            (torusLift v.1 -
              (L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
          (latticeLinkField (pullback
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L * N'))).toFun
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L * N'))).dirs
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L * N'))).sign
            (fun μ ↦ torusCast (L * N') (Pi.single μ 1)) 1 A)) := fun v ↦ by
    rw [chamberEquiv_apply, chamberMap, _root_.one_mul, MulAction.toPerm_apply,
      ← nestedPhaseMap_translate_half hL (by rw [pow_one]; exact dvd_mul_right L N')
        (by rwa [pow_one]) (by rwa [pow_one]) A v, hk1]
  rw [submatrix_chamberDiracC_add_blockMeanUnits_translate,
    blockMeanUnits_congr_of_iff (β := fun v : (Fin (n + 1) → ZMod (L * N')) ×
        SignedPerm (Fin (n + 1)) ↦
      torusCoarse L N' (v.1 + fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
      (fun v v' ↦ by
        rw [torusCoarse_add_half hL hdvd hodd, torusCoarse_add_half hL hdvd hodd, add_left_inj])]
  congr 3
  funext v
  refine Units.ext ?_
  rw [Function.comp_apply, coe_expPhaseC, coe_expPhaseC, hphase v]

omit [Fintype s] in
/-- **FBM1's cutoffs of the centred `M`-cubes are the carrier's, translated** (DEF-W111-CHAR (a),
the cutoffs; FBM1 §3.3, `h_□(x) = ∏_μ h₀(|x_μ - z_{□,μ}| / M)`): with `g = blockSymm 1 1 ⌊M/2⌋`
and chamber lift `Φ`, the carrier's cutoff of the cube `k` (centred at `M k + ⌊M/2⌋`) at
`(Φ ·, Φ ·)` is the product cutoff centred at FBM1's centre `z_□ = M k` (QED3.tex 31a47c5
l.7210–7211: the `M`-cubes have centres in `M ℤ³`). -/
theorem submatrix_cutoffMatrix_translate_half {N K sc : ℕ} (k : Fin (n + 1) → ZMod K) :
    (cutoffMatrix (s := s) (N := N) sc k).submatrix
        ((chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s)) =
      diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        ((∏ μ : Fin (n + 1), cosCutoff
          ((circleDist (a.1.1 μ - cubeCorner sc N (k μ)) : ℝ) / sc) : ℝ) : ℂ) := by
  rw [cutoffMatrix, submatrix_diagonal_equiv]
  congr 1
  funext a
  simp only [Function.comp_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    chamberEquiv_apply, chamberMap, MulAction.toPerm_apply, blockSymm_one_one_smul,
    cosCubePartition, Pi.add_apply]
  congr 1
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  rw [Int.cast_natCast, add_sub_add_right_eq_sub]

/-- **The carrier's charts are FBM1's, translated** (DEF-W111-CHAR (a), the charts): the carrier's
chart of the cube `k` puts the auxiliary-torus site `y` over `z_k + d(y)`, `z_k = M k + ⌊M/2⌋`
(`chartSite`); it is the translate by `g = blockSymm 1 1 ⌊M/2⌋` of the site `M k + d(y)` over
FBM1's centre `z_□ = M k`. -/
theorem chartSite_eq_blockSymm_smul_half {K N : ℕ} (a J sc : ℕ) (k : Fin (n + 1) → ZMod K)
    (y : Fin (n + 1) → ZMod (chartSide a J)) :
    chartSite (torusCast N) a J sc k y =
      (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)) •
        torusCast N (fun ν ↦ ((sc * (k ν).val : ℕ) : ℤ) + chartOffset a J sc k y ν) := by
  rw [blockSymm_one_one_smul]
  funext ν
  simp only [chartSite, Pi.add_apply, torusCast_apply]
  push_cast
  ring

/-- **The local inverse along a relabelled chart**: relabelling the big index set by `e` turns the
local inverse along `π` into the local inverse along `π` followed by `e⁻¹`
(`Matrix.submatrix_chartInverse_of_map`). -/
theorem submatrix_chartInverse_trans_symm {m m' : Type*} [DecidableEq m] [Fintype m']
    [DecidableEq m'] (π : m' ≃. m) (e : m ≃ m) (A' : Matrix m' m' ℂ) :
    (chartInverse π A').submatrix e e = chartInverse (π.trans e.symm.toPEquiv) A' := by
  rw [submatrix_chartInverse_of_map (π := π.trans e.symm.toPEquiv) (ψ := Equiv.refl m')
    (fun x ↦ ?_), Equiv.coe_refl, submatrix_id_id]
  change π x = ((π x).bind e.symm.toPEquiv).map e
  cases π x <;> simp

/-- The Lie bracket of matrices commutes with relabellings. -/
theorem submatrix_lie {m : Type*} [Fintype m] (A B : Matrix m m ℂ) (e : m ≃ m) :
    ⁅A, B⁆.submatrix e e = ⁅A.submatrix e e, B.submatrix e e⁆ := by
  rw [Ring.lie_def, Ring.lie_def, submatrix_mul_equiv, submatrix_mul_equiv]
  rfl

/-- **Polymer propagators under a relabelling of the indices**: relabelling the pieces and the
defects by `e` relabels the polymer propagator (`Parametrix.submatrix_polymerKernel_comp_equiv` at
the identity of the cubes). -/
theorem submatrix_polymerKernel {m ι κ' : Type*} [Fintype m] [DecidableEq m] [DecidableEq κ']
    (e : m ≃ m) (P T : ι → Matrix m m ℂ) (X' : ι → Finset κ') (Z : Finset κ') :
    (polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → ι) ↦ X' (ω.2 0) ∪ walkSupport X' ω.2) 1
        P T Z).submatrix e e =
      polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → ι) ↦ X' (ω.2 0) ∪ walkSupport X' ω.2) 1
        (fun k ↦ (P k).submatrix e e) (fun k ↦ (T k).submatrix e e) Z := by
  have h := Parametrix.submatrix_polymerKernel_comp_equiv e (Equiv.refl ι) 1 (P := P) (T := T)
    (P' := fun k ↦ (P k).submatrix e e) (T' := fun k ↦ (T k).submatrix e e)
    (fun k ↦ by simp) (fun k ↦ by simp) X' (Equiv.refl κ') (fun k ↦ by simp) Z
  simpa using h

/-- **FBM1's level-zero polymer propagators along the centred cubes are the carrier's, translated**
(DEF-W111-CHAR (a), the propagators): with `g = blockSymm 1 1 ⌊M/2⌋` and chamber lift `Φ`, the
carrier's propagator `S_{0,y}(Z)` at `(Φ ·, Φ ·)` is the polymer propagator of the same walks whose
pieces and defects are built from FBM1's centred cutoffs `h^c_k` (product cutoffs centred at
`z_□ = M k`, `submatrix_cutoffMatrix_translate_half`), the charts `π_k ∘ Φ⁻¹` (based at
`z_□ = M k`, `chartSite_eq_blockSymm_smul_half`), the local operators of the data read along these
charts (the carrier's local operators: they read the data along the chart), and the operator
`F_y(Φ ·, Φ ·)` (`submatrix_chamberDiracC_add_blockMeanUnits_translate_half` at FBM1's data). -/
theorem submatrix_levelZeroPolymerKernel_translate_half {N K ℓ sc : ℕ} [NeZero N] [NeZero K]
    [NeZero ℓ] {B : Type*} [DecidableEq B] (β : (Fin (n + 1) → ZMod N) → B)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (Γ : Matrix s s ℂ)
    (bL : ℝ) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ') (y : ℝ) :
    (levelZeroPolymerKernel γ w ρ (torusCast N) β ℓ M Γ bL sc u φL X' Z y).submatrix
        ((chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s)) =
      polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
          X' (ω.2 0) ∪ walkSupport X' ω.2) 1
        (fun k ↦ (diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            ((∏ μ : Fin (n + 1), cosCutoff
              ((circleDist (a.1.1 μ - cubeCorner sc N (k μ)) : ℝ) / sc) : ℝ) : ℂ)) *
          chartInverse ((cornerChart (s := s) (N := N) ℓ (3 * (sc / ℓ) / 2) sc k).trans
            ((chamberEquiv (MulAction.toPerm
              (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr
                (Equiv.refl s)).symm.toPEquiv)
            (levelZeroLocalOperator γ w ρ (torusCast N) β ℓ M Γ bL (3 * (sc / ℓ) / 2) sc u φL y k) *
          (diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            ((∏ μ : Fin (n + 1), cosCutoff
              ((circleDist (a.1.1 μ - cubeCorner sc N (k μ)) : ℝ) / sc) : ℝ) : ℂ)))
        (fun k ↦ ⁅(diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            ((∏ μ : Fin (n + 1), cosCutoff
              ((circleDist (a.1.1 μ - cubeCorner sc N (k μ)) : ℝ) / sc) : ℝ) : ℂ)),
            (levelZeroDiracAt (torusCast N) γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL
              y).submatrix
              ((chamberEquiv (MulAction.toPerm
                (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr
                  (Equiv.refl s))
              ((chamberEquiv (MulAction.toPerm
                (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr
                  (Equiv.refl s))⁆ *
          chartInverse ((cornerChart (s := s) (N := N) ℓ (3 * (sc / ℓ) / 2) sc k).trans
            ((chamberEquiv (MulAction.toPerm
              (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr
                (Equiv.refl s)).symm.toPEquiv)
            (levelZeroLocalOperator γ w ρ (torusCast N) β ℓ M Γ bL (3 * (sc / ℓ) / 2) sc u φL y k) *
          (diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            ((∏ μ : Fin (n + 1), cosCutoff
              ((circleDist (a.1.1 μ - cubeCorner sc N (k μ)) : ℝ) / sc) : ℝ) : ℂ))) Z := by
  set Φ : (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ≃
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :=
    (chamberEquiv (MulAction.toPerm
      (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s)
    with hΦ
  rw [levelZeroPolymerKernel, submatrix_polymerKernel]
  refine congrArg₂ (fun P T ↦ polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) →
      (Fin (n + 1) → ZMod K)) ↦ X' (ω.2 0) ∪ walkSupport X' ω.2) 1 P T Z)
    (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · rw [levelZeroPiece, ← submatrix_mul_equiv _ _ _ Φ _, ← submatrix_mul_equiv _ _ _ Φ _, hΦ,
      submatrix_cutoffMatrix_translate_half, submatrix_chartInverse_trans_symm]
  · rw [levelZeroDefect, ← submatrix_mul_equiv _ _ _ Φ _, ← submatrix_mul_equiv _ _ _ Φ _,
      submatrix_lie, hΦ, submatrix_cutoffMatrix_translate_half, submatrix_chartInverse_trans_symm]

omit [DecidableEq s] in
/-- **FBM1's level-zero local determinant term at the centred geometry is the carrier's**
(DEF-W111-CHAR (a), `Ẽ₀`): the level-zero term of the relabelled operator, involution and
propagators (FBM1's centred objects, `submatrix_chamberDiracC_add_blockMeanUnits_translate_half`,
`submatrix_levelZeroPolymerKernel_translate_half`) is the carrier's `Ẽ₀`
(`localDeterminantZero_submatrix`). -/
theorem localDeterminantZero_translate_half {N : ℕ} [NeZero N] (sc : ℕ) (Γ : Matrix s s ℂ)
    (F : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (G : ℝ → Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) :
    localDeterminantZero
        (F.submatrix
          ((chamberEquiv (MulAction.toPerm
            (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s))
          ((chamberEquiv (MulAction.toPerm
            (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s)))
        (1 ⊗ₖ Γ)
        (fun y ↦ (G y).submatrix
          ((chamberEquiv (MulAction.toPerm
            (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s))
          ((chamberEquiv (MulAction.toPerm
            (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr
              (Equiv.refl s))) =
      localDeterminantZero F (1 ⊗ₖ Γ) G := by
  conv_lhs => rw [← submatrix_prodCongr_one_kronecker (MulAction.toPerm
    (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1 Γ]
  exact localDeterminantZero_submatrix F _ G _

section LevelZeroTransport

variable {s : Type*} [DecidableEq s]

/-- **FBM1's level-zero operator with centred blocks and centred phases is the carrier's,
translated**, on the torus `(ℤ/L⁰ L N')^(n+1)` of the periodic level-zero statement (the form of
`submatrix_chamberDiracC_add_blockMeanUnits_translate_half` with blocks
`torusCoarse L N' ∘ torusCoarse (L ^ 0) (L N')`): for odd `L`, `L ∣ sc` with `sc / L` odd and
`g = blockSymm 1 1 ⌊sc/2⌋`, the carrier's `F₀(A)` at `(Φ ·, Φ ·)` is
`D_{e^{iq g* A}} + c Π^c_L(g* A)`, with FBM1's centred `L`-blocks `E_{L z}` (labels
`torusCoarse L N' (x + ⌊L/2⌋)`) and centred phases (QED3.tex 31a47c5 l.6884–6887). -/
theorem submatrix_levelZeroOperator_translate_half {L N' sc : ℕ} [NeZero L] [NeZero N']
    [Finite s] (hL : Odd L) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M q : ℝ) (c : ℂ)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ w ρ M (expLinkC q A) +
        c • blockMeanUnits (s := s)
          (fun v ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
          (expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift) A)).submatrix
        ((chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s)) =
      chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ w ρ M (expLinkC q (pullback
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single (L ^ 0 * (L * N')))).toFun
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single (L ^ 0 * (L * N')))).dirs
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single (L ^ 0 * (L * N')))).sign
          (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 A)) +
        c • blockMeanUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1 +
              fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
          (expPhaseC q (fun
              (D : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ)
              (v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1))) ↦
              (contourSumₗ
              (fun ν : Fin (n + 1) ↦ torusCast (L ^ 0 * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ 0 * (L * N'))
                ((L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
              (torusLift v.1 -
                (L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D))
            (pullback
              ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).toFun
              ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).dirs
              ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).sign
              (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 A)) := by
  have hk1 : ∀ y : Fin (n + 1) → ℤ,
      (∑ j ∈ range 1, contourSumₗ
        (fun ν : Fin (n + 1) ↦ torusCast (L ^ 0 * (L * N')) (Pi.single ν 1))
        (torusCast (L ^ 0 * (L * N')) (((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
          (y + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ))))
        (((L ^ j : ℕ) : ℤ) • blockIndex (L ^ j) (y + fun _ ↦ ((L ^ j / 2 : ℕ) : ℤ)) -
          ((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
            (y + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ)))) =
      contourSumₗ (fun ν : Fin (n + 1) ↦ torusCast (L ^ 0 * (L * N')) (Pi.single ν 1))
        (torusCast (L ^ 0 * (L * N')) ((L : ℤ) • blockIndex L (y + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
        (y - (L : ℤ) • blockIndex L (y + fun _ ↦ ((L / 2 : ℕ) : ℤ))) := fun y ↦ by
    have h0 : ((L ^ 0 : ℕ) : ℤ) • blockIndex (L ^ 0) (y + fun _ ↦ ((L ^ 0 / 2 : ℕ) : ℤ)) = y := by
      funext μ
      simp [blockIndex]
    rw [Finset.sum_range_one, h0, zero_add, pow_one]
  have hphase : ∀ v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)),
      nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift A
          (chamberEquiv (MulAction.toPerm
            (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1 v) =
        (contourSumₗ (fun ν : Fin (n + 1) ↦ torusCast (L ^ 0 * (L * N')) (Pi.single ν 1))
            (torusCast (L ^ 0 * (L * N'))
              ((L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
            (torusLift v.1 -
              (L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
          (latticeLinkField (pullback
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L ^ 0 * (L * N')))).toFun
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L ^ 0 * (L * N')))).dirs
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L ^ 0 * (L * N')))).sign
            (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 A)) := fun v ↦ by
    have hM1 : L ^ 1 ∣ L ^ 0 * (L * N') := by
      rw [pow_one, pow_zero, one_mul]
      exact dvd_mul_right L N'
    rw [chamberEquiv_apply, chamberMap, _root_.one_mul, MulAction.toPerm_apply,
      ← nestedPhaseMap_translate_half hL hM1 (by rwa [pow_one]) (by rwa [pow_one]) A v, hk1]
  rw [submatrix_chamberDiracC_add_blockMeanUnits_translate
      (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)),
    blockMeanUnits_congr_of_iff (β := fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) ×
        SignedPerm (Fin (n + 1)) ↦
      torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1 +
        fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
      (fun v v' ↦ by
        rw [torusCoarse_pow_zero_add_intCast, torusCoarse_pow_zero_add_intCast,
          torusCoarse_add_half hL hdvd hodd, torusCoarse_add_half hL hdvd hodd, add_left_inj])]
  congr 3
  funext v
  refine Units.ext ?_
  rw [Function.comp_apply, coe_expPhaseC, coe_expPhaseC, hphase v]

/-- **The centred level-zero determinant is the carrier's**: `det F₀^c(g* A) = det F₀(A)`
(`submatrix_levelZeroOperator_translate_half`, `Matrix.det_submatrix_equiv_self`). -/
theorem det_levelZeroOperator_pullback_translate_half {L N' sc : ℕ} [NeZero L] [NeZero N']
    [Fintype s] (hL : Odd L) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M q : ℝ) (c : ℂ)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ w ρ M (expLinkC q (pullback
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single (L ^ 0 * (L * N')))).toFun
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single (L ^ 0 * (L * N')))).dirs
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single (L ^ 0 * (L * N')))).sign
          (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 A)) +
        c • blockMeanUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1 +
              fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
          (expPhaseC q (fun
              (D : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ)
              (v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1))) ↦
              (contourSumₗ
              (fun ν : Fin (n + 1) ↦ torusCast (L ^ 0 * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ 0 * (L * N'))
                ((L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
              (torusLift v.1 -
                (L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D))
            (pullback
              ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).toFun
              ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).dirs
              ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).sign
              (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 A))).det =
      (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ w ρ M (expLinkC q A) +
        c • blockMeanUnits (s := s)
          (fun v ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
          (expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift) A)).det := by
  rw [← submatrix_levelZeroOperator_translate_half hL hdvd hodd γ w ρ M q c A,
    det_submatrix_equiv_self]

section Determinant

variable [Fintype s]

/-- **The centred level-zero determinant at a translation-invariant field plus a pulled-back
connection is the cornered one**: if `g* A = A` for `g = blockSymm 1 1 ⌊sc/2⌋`, then
`det F₀^c(A + g* C) = det F₀(A + C)` (`det_levelZeroOperator_pullback_translate_half`,
`pullback_blockSymm_one_one_add`). -/
theorem det_levelZeroOperator_add_pullback_of_invariant {L N' sc : ℕ} [NeZero L] [NeZero N']
    (hL : Odd L) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M q : ℝ) (c : ℂ)
    (A C : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ)
    (hA : pullback ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
          (torusCast_single (L ^ 0 * (L * N')))).toFun
        ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
          (torusCast_single (L ^ 0 * (L * N')))).dirs
        ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
          (torusCast_single (L ^ 0 * (L * N')))).sign
        (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 A = A) :
    (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ w ρ M (expLinkC q (A + pullback
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single (L ^ 0 * (L * N')))).toFun
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single (L ^ 0 * (L * N')))).dirs
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single (L ^ 0 * (L * N')))).sign
          (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 C)) +
        c • blockMeanUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1 +
              fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
          (expPhaseC q (fun
              (D : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ)
              (v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1))) ↦
              (contourSumₗ
              (fun ν : Fin (n + 1) ↦ torusCast (L ^ 0 * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ 0 * (L * N'))
                ((L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
              (torusLift v.1 -
                (L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D))
            (A + pullback
              ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).toFun
              ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).dirs
              ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).sign
              (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 C))).det =
      (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ w ρ M (expLinkC q (A + C)) +
        c • blockMeanUnits (s := s)
          (fun v ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
          (expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
            (A + C))).det := by
  have h := det_levelZeroOperator_pullback_translate_half hL hdvd hodd γ w ρ M q c (A + C)
  rw [pullback_blockSymm_one_one_add, hA] at h
  exact h

end Determinant

/-- **The centred level-zero term is the carrier's**: FBM1's `Ẽ^c₀(Z, C)`, the level-zero term of
the centred operator `F₀^c(C)` with the propagator of the centred pieces at `C` (written as the
carrier's propagator at `(g*)⁻¹ C` relabelled by the chamber lift `Φ` of `g`; it is the polymer
propagator of FBM1's cutoffs centred at `z_□ = M k`, the charts based at `z_□` and the operator
`F_y(Φ ·, Φ ·)`, `submatrix_levelZeroPolymerKernel_translate_half`), satisfies
`Ẽ^c₀(Z, g* A) = Ẽ₀(Z, A)` (`localDeterminantZero_translate_half`). -/
theorem localDeterminantZero_levelZeroOperator_pullback_translate_half {L N' sc K : ℕ}
    [NeZero L] [NeZero N'] [NeZero K] [Fintype s] (hL : Odd L) (hdvd : L ∣ sc)
    (hodd : Odd (sc / L)) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M q : ℝ)
    (Γ : Matrix s s ℂ) (bL : ℝ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    localDeterminantZero
      (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ w ρ M (expLinkC q (pullback
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single (L ^ 0 * (L * N')))).toFun
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single (L ^ 0 * (L * N')))).dirs
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single (L ^ 0 * (L * N')))).sign
          (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 A)) +
        (bL : ℂ) • blockMeanUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1 +
              fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
          (expPhaseC q (fun
              (D : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ)
              (v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1))) ↦
              (contourSumₗ
              (fun ν : Fin (n + 1) ↦ torusCast (L ^ 0 * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ 0 * (L * N'))
                ((L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
              (torusLift v.1 -
                (L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D))
            (pullback
              ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).toFun
              ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).dirs
              ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).sign
              (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 A)))
      (1 ⊗ₖ Γ)
      (fun y ↦ (levelZeroPolymerKernel γ w ρ (torusCast (L ^ 0 * (L * N')))
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L M Γ bL sc
          (expLinkC q ((((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single (L ^ 0 * (L * N')))).pullbackEquiv ℂ 1).symm (pullback
              ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).toFun
              ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).dirs
              ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).sign
              (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 A)))
          (expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
            ((((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L ^ 0 * (L * N')))).pullbackEquiv ℂ 1).symm (pullback
                ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                  (torusCast_single (L ^ 0 * (L * N')))).toFun
                ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                  (torusCast_single (L ^ 0 * (L * N')))).dirs
                ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                  (torusCast_single (L ^ 0 * (L * N')))).sign
                (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 A)))
          X' Z y).submatrix
        ((chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s))) =
    localDeterminantZero
      (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ w ρ M (expLinkC q A) +
        (bL : ℂ) • blockMeanUnits (s := s)
          (fun v ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
          (expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift) A))
      (1 ⊗ₖ Γ)
      (levelZeroPolymerKernel γ w ρ (torusCast (L ^ 0 * (L * N')))
        (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L M Γ bL sc (expLinkC q A)
        (expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift) A) X' Z) := by
  have hsymm : (((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
      (torusCast_single (L ^ 0 * (L * N')))).pullbackEquiv ℂ 1).symm (pullback
        ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
          (torusCast_single (L ^ 0 * (L * N')))).toFun
        ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
          (torusCast_single (L ^ 0 * (L * N')))).dirs
        ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
          (torusCast_single (L ^ 0 * (L * N')))).sign
        (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 A) = A :=
    LinearEquiv.symm_apply_apply _ A
  rw [hsymm, ← submatrix_levelZeroOperator_translate_half hL hdvd hodd γ w ρ M q (bL : ℂ) A]
  exact localDeterminantZero_translate_half sc Γ _ _

/-- **At depth `k`, the fine translation by `⌊sc/2⌋` carries FBM1's centred `L^k`-blocks to the
carrier's, the coarse labels translated by `⌊M/2⌋`** (`M = sc / L^k`): for odd `L`, `L^k ∣ sc`
and `sc / L^k` odd, the carrier's block of `g x = x + ⌊sc/2⌋` is the centred block
`torusCoarse (L^k) (L N') (x + ⌊L^k/2⌋)` (the blocks `{c : |c - L^k z|_∞ < L^k/2}`, QED3.tex
31a47c5 l.6884–6887 at side `L^k`) plus `⌊M/2⌋` (`EuclideanSpace.torusCoarse_add_half`). -/
theorem torusCoarse_blockSymm_one_one_smul_half {L N' k sc : ℕ} [NeZero L] [NeZero N']
    (hL : Odd L) (hks : L ^ k ∣ sc) (hodd : Odd (sc / L ^ k))
    (x : Fin (n + 1) → ZMod (L ^ k * (L * N'))) :
    torusCoarse (L ^ k) (L * N') ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)) • x) =
      torusCoarse (L ^ k) (L * N') (x + fun _ ↦ (((L ^ k / 2 : ℕ) : ℤ) : ZMod (L ^ k * (L * N')))) +
        fun _ ↦ (((sc / L ^ k / 2 : ℕ) : ℤ) : ZMod (L * N')) := by
  rw [blockSymm_one_one_smul]
  exact torusCoarse_add_half hL.pow hks hodd x

/-- **FBM1's fine block average at depth `k` with centred blocks and centred phases is the
carrier's, translated** (DEF-W111-CHAR (a3), the fine block maps): with
`g = blockSymm 1 1 ⌊sc/2⌋` on the fine torus `(ℤ/L^k L N')^(n+1)`, chamber lift `Φ`, and the
coarse translation `g_B = (· + ⌊M/2⌋)` (`M = sc / L^k`), the carrier's
`𝒬_{ψ_A}(g_B ·, Φ ·)` (blocks `torusCoarse (L^k) (L N')`, phases `e^{i q τ_k A}`) is the block
average over FBM1's centred `L^k`-blocks with the centred phases of `g* A`
(`AffineSignedPerm.nestedPhaseMap_translate_half`). -/
theorem submatrix_blockAverageUnits_translate_half {L N' k sc : ℕ} [NeZero L] [NeZero N']
    (hL : Odd L) (hks : L ^ k ∣ sc) (hodd : Odd (sc / L ^ k)) (q : ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    (blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
          torusCoarse (L ^ k) (L * N') v.1)
        (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * (L * N'))) L k torusLift) A)).submatrix
        ((Equiv.addRight fun _ : Fin (n + 1) ↦
          (((sc / L ^ k / 2 : ℕ) : ℤ) : ZMod (L * N'))).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s)) =
      blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
          torusCoarse (L ^ k) (L * N')
            (v.1 + fun _ ↦ (((L ^ k / 2 : ℕ) : ℤ) : ZMod (L ^ k * (L * N')))))
        (expPhaseC q (fun
            (D : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ)
            (v : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1))) ↦
            (∑ j ∈ range k, contourSumₗ
              (fun ν : Fin (n + 1) ↦ torusCast (L ^ k * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ k * (L * N')) (((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
                (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ))))
              (((L ^ j : ℕ) : ℤ) • blockIndex (L ^ j)
                  (torusLift v.1 + fun _ ↦ ((L ^ j / 2 : ℕ) : ℤ)) -
                ((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
                  (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D))
          (pullback
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L ^ k * (L * N')))).toFun
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L ^ k * (L * N')))).dirs
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L ^ k * (L * N')))).sign
            (fun μ ↦ torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1 A)) := by
  rw [submatrix_blockAverageUnits_of_comp _ _ (fun v ↦ by
    rw [chamberEquiv_apply, chamberMap, MulAction.toPerm_apply,
      torusCoarse_blockSymm_one_one_smul_half hL hks hodd]
    rfl)]
  congr 1
  funext v
  refine Units.ext ?_
  rw [Function.comp_apply, coe_expPhaseC, coe_expPhaseC, chamberEquiv_apply, chamberMap,
    _root_.one_mul, MulAction.toPerm_apply,
    ← nestedPhaseMap_translate_half hL (dvd_mul_right _ _) hks hodd A v]

/-- **FBM1's fine block lift at depth `k` with centred blocks and centred phases is the
carrier's, translated** (DEF-W111-CHAR (a3), the fine block maps): with
`g = blockSymm 1 1 ⌊sc/2⌋` on the fine torus `(ℤ/L^k L N')^(n+1)`, chamber lift `Φ`, and the
coarse translation `g_B = (· + ⌊M/2⌋)` (`M = sc / L^k`), the carrier's
`𝒬♯_{ψ_A}(Φ ·, g_B ·)` (blocks `torusCoarse (L^k) (L N')`, phases `e^{i q τ_k A}`) is the block
lift over FBM1's centred `L^k`-blocks with the centred phases of `g* A`
(`AffineSignedPerm.nestedPhaseMap_translate_half`). -/
theorem submatrix_blockLiftUnits_translate_half {L N' k sc : ℕ} [NeZero L] [NeZero N']
    (hL : Odd L) (hks : L ^ k ∣ sc) (hodd : Odd (sc / L ^ k)) (q : ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    (blockLiftUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
          torusCoarse (L ^ k) (L * N') v.1)
        (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * (L * N'))) L k torusLift) A)).submatrix
        ((chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s))
        ((Equiv.addRight fun _ : Fin (n + 1) ↦
          (((sc / L ^ k / 2 : ℕ) : ℤ) : ZMod (L * N'))).prodCongr (Equiv.refl s)) =
      blockLiftUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
          torusCoarse (L ^ k) (L * N')
            (v.1 + fun _ ↦ (((L ^ k / 2 : ℕ) : ℤ) : ZMod (L ^ k * (L * N')))))
        (expPhaseC q (fun
            (D : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ)
            (v : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1))) ↦
            (∑ j ∈ range k, contourSumₗ
              (fun ν : Fin (n + 1) ↦ torusCast (L ^ k * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ k * (L * N')) (((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
                (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ))))
              (((L ^ j : ℕ) : ℤ) • blockIndex (L ^ j)
                  (torusLift v.1 + fun _ ↦ ((L ^ j / 2 : ℕ) : ℤ)) -
                ((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
                  (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D))
          (pullback
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L ^ k * (L * N')))).toFun
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L ^ k * (L * N')))).dirs
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L ^ k * (L * N')))).sign
            (fun μ ↦ torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1 A)) := by
  rw [submatrix_blockLiftUnits_of_comp _ _ (fun v ↦ by
    rw [chamberEquiv_apply, chamberMap, MulAction.toPerm_apply,
      torusCoarse_blockSymm_one_one_smul_half hL hks hodd]
    rfl)]
  congr 1
  funext v
  refine Units.ext ?_
  rw [Function.comp_apply, coe_expPhaseC, coe_expPhaseC, chamberEquiv_apply, chamberMap,
    _root_.one_mul, MulAction.toPerm_apply,
    ← nestedPhaseMap_translate_half hL (dvd_mul_right _ _) hks hodd A v]

end LevelZeroTransport

end AffineSignedPerm
