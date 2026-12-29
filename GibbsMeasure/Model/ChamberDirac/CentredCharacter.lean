/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CharacterDeterminant
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.IsometryInverse

/-!
# The level-zero character quotient on FBM1's centred objects

FBM1 and QED3 centre their blocks and `M`-cubes (QED3.tex 31a47c5 l.6884–6887, l.7210–7211); the
carrier's are cornered. `ChamberDirac/CentredTransport` identifies FBM1's centred level-zero
objects with the carrier's, conjugated by `g = blockSymm 1 1 ⌊M/2⌋` (`x ↦ x + ⌊M/2⌋`) and its
chamber lift `Φ`. This file transports the level-zero conjuncts of the corrected character theorem
`AffineSignedPerm.exists_chargeCeiling_localDeterminantExpansion_add_seam_forall_level` to those
centred objects and the source's domains `G̃_k` of the centred cubes (DEF-W111-CHAR (a1), (a2));
the restated theorem is in `ChamberDirac/CentredDepth`.

## Main results

* `AffineSignedPerm.norm_valMinAbs_sub_half_sub_lt_of_mem_enlargedCube`: the carrier's cornered
  enlargement by `r M` blocks, translated by `-⌊sc/2⌋`, lies in FBM1's centred `(2r + 1) M`
  enlargement (`r = 5` for `G̃_k`, `r = L` for `R̃_k`).
* `AffineSignedPerm.isLocallyGaugeBounded_pullbackEquiv_symm_translate_half_pow`: at every depth
  `k` the source's `G̃_k` on the centred cubes (unit-lattice variables, strict bounds, `11 M`
  enlargements `|y - sc k|_∞ < 11 sc / 2`, `sc = L^k M`) is carried by `(g*)⁻¹` into the
  carrier's closed `IsLocallyGaugeBounded (L^k)` on the cornered cubes;
  `AffineSignedPerm.isLocallyGaugeBounded_pullbackEquiv_symm_translate_half`: its case `k = 0`.
* `AffineSignedPerm.zero_mem_centred_domain`, `AffineSignedPerm.zero_mem_centred_levelZero_domain`:
  the zero connection witnesses these domains;
  `AffineSignedPerm.const_mem_centred_levelZero_domain`: so does the constant real field along `0`
  in the source's strict centred `G̃₀` when `11 sc + 2 ≤ N`.
* `AffineSignedPerm.levelZero_centred_expansion_add_seam_of_cornered`: the carrier's level-zero
  conjuncts at given constants give the same conjuncts (convergence, the first identity, the
  corrected quotient, the bounds, analyticity and propagator row bounds, locality on the centred
  cubes, evenness, reality, gauge invariance and step covariance) on FBM1's centred objects.

Inputs at their homes (names unchanged):
* `ChamberDirac/CentredTransport`: `EuclideanSpace.torusCoarse_pow_zero_add_intCast`
  (`torusCoarse (L ^ 0) N` commutes with integer translations; `TreeLength/TorusCoarse` does not
  import `torusLift`); `AffineSignedPerm.submatrix_levelZeroOperator_translate_half` (FBM1's
  centred `F₀^c(g* A)` is `F₀(A)(Φ ·, Φ ·)`), `det_levelZeroOperator_pullback_translate_half`,
  `det_levelZeroOperator_add_pullback_of_invariant`,
  `localDeterminantZero_levelZeroOperator_pullback_translate_half` (`Ẽ^c₀(Z, g* A) = Ẽ₀(Z, A)`),
  `torusCoarse_blockSymm_one_one_smul_half`, `submatrix_blockAverageUnits_translate_half`,
  `submatrix_blockLiftUnits_translate_half` (at every depth `k` FBM1's centred fine block maps,
  DEF-W111-CHAR (a3)).
* `ChamberDirac/LatticeCovariance`: `pullback_blockSymm_one_one_linkEquiv`
  (`(g* A)(x, μ) = A(x + a, μ)`), `pullbackEquiv_symm_blockSymm_one_one_linkEquiv`,
  `pullback_blockSymm_one_one_add`, `_const`, `_neg_const`; `toLatticeIsometry_mul`,
  `pullbackEquiv_symm_toLatticeIsometry_of_mul_eq`; `card_filter_eq_of_comp_equiv_of_comp`,
  `submatrix_blockAverageUnits_of_comp`, `submatrix_blockLiftUnits_of_comp` (block maps under
  relabellings that change the block map).
* `LatticeGauge/BlockSymmetry`: `blockSymm_mul_blockSymm_one_one_half` (the carrier's
  `blockSymm M r t` is FBM1's step symmetry `x ↦ r x + M t` of the centred cubes conjugated by
  `g = blockSymm 1 1 ⌊M/2⌋`).
* `ChamberDirac/ConnectionGain`: `analyticAt_of_forall_eq_comp_linearEquiv`.
* `Mathlib/Data/ZMod/ValMinAbs`: `ZMod.valMinAbs_intCast_of_eq`; `Mathlib/Data/ZMod/TorusSupDist`:
  `ZMod.natAbs_valMinAbs_intCast_sub_mul_add_le` (a fine offset is bounded by its block offset).

Not here: at depth `k₀ ≥ 1` the coarse transports, `P_L`, the blocked operator, `coarseDetC` and
`localDeterminantC` are transported, and Proposition 6.1 is restated on the centred objects at
every level with one tuple of constants, in `ChamberDirac/CentredDepth`
(`AffineSignedPerm.exists_chargeCeiling_centred_expansion_add_seam_forall_level`).

Home (later): the two domain transports stay here (`LatticeGauge/Abelian/LineDomain` does not
import `blockSymm`, `pullbackEquiv` or `torusCast`); `card_filter_eq_of_comp_equiv_of_comp`,
`submatrix_blockAverageUnits_of_comp`, `submatrix_blockLiftUnits_of_comp` are to replace
`card_filter_eq_of_comp_equiv`, `submatrix_blockAverageUnits`, `submatrix_blockLiftUnits`
(`ChamberDirac/LatticeCovariance`, generalise in place, a signature change).

## References

* FBM1: *Chamber fermion locality and local integration* (QED3/OLD/Submanuscripts), §1, §3.3.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell CubicalCochain EuclideanSpace LatticeGauge Parametrix
open LatticeGauge.Abelian ZMod Complex SimpleGraph AbelianGauge.Extraction
open scoped Kronecker

namespace AffineSignedPerm

open LatticeGauge.Abelian ZMod EuclideanSpace

variable {n : ℕ}

variable {s : Type*} [DecidableEq s]

omit [DecidableEq s] in
/-- **The carrier's enlarged cubes lie in FBM1's centred enlargements, translated**: on the fine
torus `(ℤ/L^k L N')^(n+1)` with `sc = L^k M` fine sites per `M`-cube (`sc` odd), a site `y` of the
carrier's enlargement by `r M` blocks of the cornered `M`-cube of the block `z₀`
(`enlargedCube`, side `(2 r + 1) M` blocks) has `y - ⌊sc/2⌋` within sup distance
`< (2 r + 1) sc / 2` of the centre `sc c` of FBM1's centred cube `c = ⌊z₀ / M⌋` (QED3.tex 31a47c5
l.7210–7211: centres `z_□ ∈ M ℤ³`; `r = 5`: the `11 M` enlargement `□^{∼5}` of `G̃_k`,
l.7206–7219; `r = L`: `□† = □^{∼L}`, the enlargement by `L M` of side `(2L + 1) M`, l.5861–5862,
of `R̃_k`, l.6214–6218, l.8417–8418) (`ZMod.natAbs_valMinAbs_intCast_sub_mul_add_le`). -/
theorem norm_valMinAbs_sub_half_sub_lt_of_mem_enlargedCube {L N' k sc M K : ℕ} [NeZero L]
    [NeZero N'] [NeZero K] (hNK : sc * K = L ^ k * (L * N')) (hscM : sc = L ^ k * M)
    (hsc : Odd sc) (r : ℕ) (z₀ : Fin (n + 1) → ZMod (L * N'))
    {y : Fin (n + 1) → ZMod (L ^ k * (L * N'))}
    (hy : y ∈ enlargedCube (L ^ k) (L * N') M z₀ ((r * M : ℕ) : ℝ)) :
    ‖fun σ ↦ (((y - fun _ ↦ (((sc / 2 : ℕ) : ℤ) : ZMod (L ^ k * (L * N')))) :
        Fin (n + 1) → ZMod (L ^ k * (L * N'))) σ -
      ((sc * ((((z₀ σ).val / M : ℕ) : ZMod K)).val : ℕ) : ZMod (L ^ k * (L * N')))).valMinAbs‖ <
      (2 * (r : ℝ) + 1) * (sc : ℝ) / 2 := by
  set a : Fin (n + 1) → ZMod (L ^ k * (L * N')) :=
    fun _ ↦ (((sc / 2 : ℕ) : ℤ) : ZMod (L ^ k * (L * N'))) with ha
  set c : Fin (n + 1) → ZMod K := fun σ ↦ (((z₀ σ).val / M : ℕ) : ZMod K) with hc
  have hn : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hMK : L * N' = M * K := by
    have h : L ^ k * (M * K) = L ^ k * (L * N') := by rw [← mul_assoc, ← hscM, hNK]
    exact (Nat.eq_of_mul_eq_mul_left hn h).symm
  have hM : Odd M := by
    rw [hscM] at hsc
    exact (Nat.odd_mul.1 hsc).2
  have hM0 : 0 < M := hM.pos
  have hM2 : (M - 1) / 2 = M / 2 := by
    obtain ⟨b, rfl⟩ := hM
    omega
  have hsc2 : sc / 2 = L ^ k * (M / 2) + L ^ k / 2 := by
    obtain ⟨b, rfl⟩ := hM
    rw [hscM, show L ^ k * (2 * b + 1) = 2 * (L ^ k * b) + L ^ k by ring,
      show (2 * b + 1) / 2 = b by omega]
    generalize L ^ k * b = P
    generalize L ^ k = Q
    omega
  have hy' : ‖fun σ ↦ (torusBlockIndex (L ^ k) (L * N') y σ - cubeCentre M z₀ σ).valMinAbs‖
      ≤ ((M / 2 : ℕ) : ℝ) + ((r * M : ℕ) : ℝ) := hy
  have h11 : (0 : ℝ) < (2 * (r : ℝ) + 1) * (sc : ℝ) / 2 := by
    have : (0 : ℝ) < sc := by exact_mod_cast hsc.pos
    positivity
  refine (pi_norm_lt_iff h11).2 fun σ ↦ ?_
  have hq : (c σ).val = (z₀ σ).val / M := by
    have hz : (z₀ σ).val < M * K := lt_of_lt_of_eq (z₀ σ).val_lt hMK
    rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul hM0]
    linarith [Nat.mul_comm M K]
  have hd : ((((y σ).val / L ^ k : ℕ) : ℤ) : ZMod (L * N')) -
      (((((z₀ σ).val / M * M + (M - 1) / 2 : ℕ) : ℤ)) : ZMod (L * N')) =
      ((torusBlockIndex (L ^ k) (L * N') y σ - cubeCentre M z₀ σ).valMinAbs :
        ZMod (L * N')) := by
    rw [ZMod.coe_valMinAbs, Int.cast_natCast, Int.cast_natCast]
    rfl
  have hnat : sc / 2 + sc * ((z₀ σ).val / M) =
      L ^ k * ((z₀ σ).val / M * M + (M - 1) / 2) + L ^ k / 2 := by
    rw [hsc2, hscM, hM2]
    ring
  have he : (y - a) σ - ((sc * (c σ).val : ℕ) : ZMod (L ^ k * (L * N'))) =
      ((((y σ).val : ℤ) - (((L ^ k : ℕ) : ℤ) *
        (((z₀ σ).val / M * M + (M - 1) / 2 : ℕ) : ℤ) + ((L ^ k / 2 : ℕ) : ℤ)) : ℤ) :
          ZMod (L ^ k * (L * N'))) := by
    have h1 : ((L ^ k : ℕ) : ℤ) * (((z₀ σ).val / M * M + (M - 1) / 2 : ℕ) : ℤ) +
        ((L ^ k / 2 : ℕ) : ℤ) = ((sc / 2 + sc * ((z₀ σ).val / M) : ℕ) : ℤ) := by
      rw [hnat]
      push_cast
      ring
    rw [h1, hq, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      Nat.cast_add]
    simp only [Pi.sub_apply, ha, Int.cast_natCast]
    ring
  have hbound : ((y - a) σ - ((sc * (c σ).val : ℕ) : ZMod (L ^ k * (L * N')))).valMinAbs.natAbs
      ≤ L ^ k * (torusBlockIndex (L ^ k) (L * N') y σ - cubeCentre M z₀ σ).valMinAbs.natAbs
        + L ^ k / 2 := by
    rw [he]
    exact ZMod.natAbs_valMinAbs_intCast_sub_mul_add_le (n := L ^ k) (N := L * N')
      (y σ).val _ _ hd
  have hdσ' : (torusBlockIndex (L ^ k) (L * N') y σ - cubeCentre M z₀ σ).valMinAbs.natAbs ≤
      M / 2 + r * M := by
    have h := (norm_le_pi_norm (fun σ ↦
      (torusBlockIndex (L ^ k) (L * N') y σ - cubeCentre M z₀ σ).valMinAbs) σ).trans hy'
    rw [Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs] at h
    exact_mod_cast h
  have hfin : ((y - a) σ - ((sc * (c σ).val : ℕ) : ZMod (L ^ k * (L * N')))).valMinAbs.natAbs
      ≤ sc / 2 + r * sc := by
    refine hbound.trans ?_
    calc L ^ k * (torusBlockIndex (L ^ k) (L * N') y σ - cubeCentre M z₀ σ).valMinAbs.natAbs
          + L ^ k / 2 ≤ L ^ k * (M / 2 + r * M) + L ^ k / 2 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hdσ') _
      _ = sc / 2 + r * sc := by rw [hsc2, hscM]; ring
  have h3 : 2 * (sc / 2) + 1 = sc := by
    obtain ⟨b, rfl⟩ := hsc
    omega
  have h3' : (2 : ℝ) * ((sc / 2 : ℕ) : ℝ) + 1 = sc := by exact_mod_cast h3
  have hfin' : (((y - a) σ - ((sc * (c σ).val : ℕ) :
      ZMod (L ^ k * (L * N')))).valMinAbs.natAbs : ℝ) ≤
        ((sc / 2 : ℕ) : ℝ) + (r : ℝ) * (sc : ℝ) := by
    exact_mod_cast hfin
  rw [Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs]
  linarith

omit [DecidableEq s] in
/-- **FBM1's connection domain `G̃_k` on the centred cubes is the carrier's, translated**
(QED3.tex 31a47c5 l.7206–7219 at level `k`, in the unit-lattice variables of l.6467–6470 with the
charge left in the phases: `B(c/η_k, c'/η_k) = η_k A(c, c')`, `η_k = L^{-k}` (l.6878), so
`‖A‖_∞ = L^k ‖B‖_∞` and `η_k (dλ)(c, c') = λ(c') - λ(c)`; `A = A₀ + A₁` with `A₀` real,
`‖A₁‖_∞ < t`, and on the `11 M` enlargement of every `M`-cube, centre `z_□ ∈ M ℤ³`,
`A₀ = B₀ + dλ` with `λ` real and `‖B₀‖_∞ < t`; the links of an enlargement are those with both
ends in it): on the fine torus `(ℤ/L^k L N')^(n+1)` with `sc = L^k M` fine sites per `M`-cube
(`sc` odd; centre `sc k`, enlargement `|y - sc k|_∞ < 11 sc / 2`), for
`g = blockSymm 1 1 ⌊sc/2⌋`, if `B` lies in the source's domain then `(g*)⁻¹ B` lies in the
carrier's closed domain `IsLocallyGaugeBounded (L^k)` on the cornered `M`-cubes of blocks
enlarged by `5 M` (`ZMod.natAbs_valMinAbs_intCast_sub_mul_add_le`). -/
theorem isLocallyGaugeBounded_pullbackEquiv_symm_translate_half_pow {L N' k sc M K : ℕ}
    [NeZero L] [NeZero N'] [NeZero K] (hNK : sc * K = L ^ k * (L * N'))
    (hscM : sc = L ^ k * M) (hsc : Odd sc) {t : ℝ}
    {B : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ}
    (hB : ∃ A₀ A₁ : LatticeLink (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) → ℂ,
      (fun l ↦ B (LatticeLink.equivCubicalCell l)) = A₀ + A₁ ∧ (∀ l, (A₀ l).im = 0) ∧
      (∀ l, ((L ^ k : ℕ) : ℝ) * ‖A₁ l‖ < t) ∧ ∀ c : Fin (n + 1) → ZMod K,
        ∃ lam : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) → ℝ,
        ∀ (y : Fin (n + 1) → ZMod (L ^ k * (L * N'))) (μ : Fin (n + 1)),
          ‖fun σ ↦ (y σ - ((sc * (c σ).val : ℕ) : ZMod (L ^ k * (L * N')))).valMinAbs‖ <
            11 * (sc : ℝ) / 2 →
          ‖fun σ ↦ ((y + Pi.single μ 1 : Fin (n + 1) → ZMod (L ^ k * (L * N'))) σ -
            ((sc * (c σ).val : ℕ) : ZMod (L ^ k * (L * N')))).valMinAbs‖ < 11 * (sc : ℝ) / 2 →
          ((L ^ k : ℕ) : ℝ) * ‖A₀ ⟨y, μ⟩ - (gradient (Pi.single · 1) lam ⟨y, μ⟩ : ℂ)‖ < t) :
    IsLocallyGaugeBounded (L ^ k) (L * N') M ((5 * M : ℕ) : ℝ) t (fun l ↦
      (((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
        (torusCast_single (L ^ k * (L * N')))).pullbackEquiv ℂ 1).symm B
        (LatticeLink.equivCubicalCell l)) := by
  obtain ⟨A₀, A₁, hB, hre, hA₁, hloc⟩ := hB
  set ψ := (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
    (torusCast_single (L ^ k * (L * N'))) with hψ
  set a : Fin (n + 1) → ZMod (L ^ k * (L * N')) :=
    fun _ ↦ (((sc / 2 : ℕ) : ℤ) : ZMod (L ^ k * (L * N')))
  have hAB : ∀ x μ, (ψ.pullbackEquiv ℂ 1).symm B (linkEquiv (x, μ)) =
      B (linkEquiv (x - a, μ)) := fun x μ ↦ by
    have h := pullback_blockSymm_one_one_linkEquiv (fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))
      ((ψ.pullbackEquiv ℂ 1).symm B) (x - a) μ
    rw [sub_add_cancel] at h
    rw [← h]
    exact congrFun ((ψ.pullbackEquiv ℂ 1).apply_symm_apply B) _
  refine ⟨fun l ↦ A₀ ⟨l.site - a, l.dir⟩, fun l ↦ A₁ ⟨l.site - a, l.dir⟩, funext fun l ↦ ?_,
    fun l ↦ hre _, fun l ↦ (hA₁ _).le, fun z₀ ↦ ?_⟩
  · have h := congrFun hB ⟨l.site - a, l.dir⟩
    simp only [Pi.add_apply, LatticeLink.equivCubicalCell_apply] at h ⊢
    rw [hAB]
    exact h
  · set c : Fin (n + 1) → ZMod K := fun σ ↦ (((z₀ σ).val / M : ℕ) : ZMod K)
    obtain ⟨lam, hlam⟩ := hloc c
    have hball : ∀ y ∈ enlargedCube (L ^ k) (L * N') M z₀ ((5 * M : ℕ) : ℝ),
        ‖fun σ ↦ ((y - a) σ - ((sc * (c σ).val : ℕ) : ZMod (L ^ k * (L * N')))).valMinAbs‖ <
          11 * (sc : ℝ) / 2 := fun y hy ↦
      (norm_valMinAbs_sub_half_sub_lt_of_mem_enlargedCube hNK hscM hsc 5 z₀ hy).trans_eq
        (show (2 * ((5 : ℕ) : ℝ) + 1) * (sc : ℝ) / 2 = 11 * (sc : ℝ) / 2 by norm_num)
    refine ⟨fun y ↦ lam (y - a), fun y hy μ hyμ ↦ ?_⟩
    have hgrad : (gradient (Pi.single · 1) (fun y ↦ lam (y - a)) ⟨y, μ⟩ : ℝ) =
        gradient (Pi.single · 1) lam ⟨y - a, μ⟩ := by
      rw [gradient_apply, gradient_apply]
      simp only [LatticeLink.target]
      rw [add_sub_right_comm]
    rw [hgrad]
    refine (hlam (y - a) μ (hball y hy) ?_).le
    have h4 := hball (y + Pi.single μ 1) hyμ
    rwa [add_sub_right_comm] at h4

omit [DecidableEq s] in
/-- **FBM1's connection domain `G̃₀` on the centred cubes is the carrier's, translated**
(QED3.tex 31a47c5 l.7208–7219 at level zero: `A = A₀ + A₁` with `A₀` real, `‖A₁‖_∞ < t`, and on
the `11 M` enlargement `{c : |c - z_□|_∞ < 11 M / 2}` of every `M`-cube, centre `z_□ = M k`,
`A₀ = B₀ + dλ` with `λ` real and `‖B₀‖_∞ < t`; the links of an enlargement are those with both
ends in it): for odd `M = sc` and `g = blockSymm 1 1 ⌊sc/2⌋`, if `B` lies in the source's domain
then `(g*)⁻¹ B` lies in the carrier's closed domain `IsLocallyGaugeBounded` on the cornered
`M`-cubes enlarged by `5 M`; the case `k = 0` of
`isLocallyGaugeBounded_pullbackEquiv_symm_translate_half_pow`. -/
theorem isLocallyGaugeBounded_pullbackEquiv_symm_translate_half {L N' sc K : ℕ} [NeZero L]
    [NeZero N'] [NeZero K] (hNK : sc * K = L ^ 0 * (L * N')) (hsc : Odd sc) {t : ℝ}
    {B : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ}
    (hB : ∃ A₀ A₁ : LatticeLink (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) → ℂ,
      (fun l ↦ B (LatticeLink.equivCubicalCell l)) = A₀ + A₁ ∧ (∀ l, (A₀ l).im = 0) ∧
      (∀ l, ‖A₁ l‖ < t) ∧ ∀ k : Fin (n + 1) → ZMod K,
        ∃ lam : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) → ℝ,
        ∀ (y : Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (μ : Fin (n + 1)),
          ‖fun σ ↦ (y σ - ((sc * (k σ).val : ℕ) : ZMod (L ^ 0 * (L * N')))).valMinAbs‖ <
            11 * (sc : ℝ) / 2 →
          ‖fun σ ↦ ((y + Pi.single μ 1 : Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) σ -
            ((sc * (k σ).val : ℕ) : ZMod (L ^ 0 * (L * N')))).valMinAbs‖ < 11 * (sc : ℝ) / 2 →
          ‖A₀ ⟨y, μ⟩ - (gradient (Pi.single · 1) lam ⟨y, μ⟩ : ℂ)‖ < t) :
    IsLocallyGaugeBounded (L ^ 0) (L * N') sc ((5 * sc : ℕ) : ℝ) t (fun l ↦
      (((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
        (torusCast_single (L ^ 0 * (L * N')))).pullbackEquiv ℂ 1).symm B
        (LatticeLink.equivCubicalCell l)) := by
  have h1 : ((L ^ 0 : ℕ) : ℝ) = 1 := by norm_num
  obtain ⟨A₀, A₁, hB, hre, hA₁, hloc⟩ := hB
  refine isLocallyGaugeBounded_pullbackEquiv_symm_translate_half_pow (k := 0) (M := sc) hNK
    (by rw [pow_zero, one_mul]) hsc ⟨A₀, A₁, hB, hre, fun l ↦ ?_, fun c ↦ ?_⟩
  · rw [h1, one_mul]
    exact hA₁ l
  · obtain ⟨lam, hlam⟩ := hloc c
    exact ⟨lam, fun y μ hy hyμ ↦ by rw [h1, one_mul]; exact hlam y μ hy hyμ⟩

/-- **Witness for the centred domain at every depth**: the zero connection satisfies the source's
`G̃_k` on the centred cubes in the unit-lattice variables at scale `p` (`p = L^k`; the domain
hypothesis of `isLocallyGaugeBounded_pullbackEquiv_symm_translate_half_pow` and
`exists_chargeCeiling_centred_expansion_add_seam_forall_level`) for every `t > 0`. -/
theorem zero_mem_centred_domain {N K sc : ℕ} (p : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ A₀ A₁ : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℂ,
      (fun l ↦ (0 : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
        (LatticeLink.equivCubicalCell l)) = A₀ + A₁ ∧ (∀ l, (A₀ l).im = 0) ∧
      (∀ l, (p : ℝ) * ‖A₁ l‖ < t) ∧ ∀ k : Fin (n + 1) → ZMod K,
        ∃ lam : (Fin (n + 1) → ZMod N) → ℝ,
        ∀ (y : Fin (n + 1) → ZMod N) (μ : Fin (n + 1)),
          ‖fun σ ↦ (y σ - ((sc * (k σ).val : ℕ) : ZMod N)).valMinAbs‖ < 11 * (sc : ℝ) / 2 →
          ‖fun σ ↦ ((y + Pi.single μ 1 : Fin (n + 1) → ZMod N) σ -
            ((sc * (k σ).val : ℕ) : ZMod N)).valMinAbs‖ < 11 * (sc : ℝ) / 2 →
          (p : ℝ) * ‖A₀ ⟨y, μ⟩ - (gradient (Pi.single · 1) lam ⟨y, μ⟩ : ℂ)‖ < t :=
  ⟨0, 0, funext fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simpa using ht,
    fun _ ↦ ⟨0, fun _ _ _ _ ↦ by simpa [gradient_apply] using ht⟩⟩

/-- **Witness for the centred domain**: the zero connection satisfies the source's `G̃₀` on the
centred cubes (the domain hypothesis of `isLocallyGaugeBounded_pullbackEquiv_symm_translate_half`
and `exists_chargeCeiling_centred_expansion_add_seam_forall_level`) for every `t > 0`; the case
`p = 1` of `zero_mem_centred_domain`. -/
theorem zero_mem_centred_levelZero_domain {N K sc : ℕ} {t : ℝ} (ht : 0 < t) :
    ∃ A₀ A₁ : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℂ,
      (fun l ↦ (0 : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
        (LatticeLink.equivCubicalCell l)) = A₀ + A₁ ∧ (∀ l, (A₀ l).im = 0) ∧
      (∀ l, ‖A₁ l‖ < t) ∧ ∀ k : Fin (n + 1) → ZMod K,
        ∃ lam : (Fin (n + 1) → ZMod N) → ℝ,
        ∀ (y : Fin (n + 1) → ZMod N) (μ : Fin (n + 1)),
          ‖fun σ ↦ (y σ - ((sc * (k σ).val : ℕ) : ZMod N)).valMinAbs‖ < 11 * (sc : ℝ) / 2 →
          ‖fun σ ↦ ((y + Pi.single μ 1 : Fin (n + 1) → ZMod N) σ -
            ((sc * (k σ).val : ℕ) : ZMod N)).valMinAbs‖ < 11 * (sc : ℝ) / 2 →
          ‖A₀ ⟨y, μ⟩ - (gradient (Pi.single · 1) lam ⟨y, μ⟩ : ℂ)‖ < t := by
  obtain ⟨A₀, A₁, h1, h2, h3, h4⟩ := zero_mem_centred_domain (n := n) (N := N) (K := K)
    (sc := sc) 1 ht
  refine ⟨A₀, A₁, h1, h2, fun l ↦ ?_, fun k ↦ ?_⟩
  · have h := h3 l
    rwa [Nat.cast_one, one_mul] at h
  · obtain ⟨lam, hlam⟩ := h4 k
    refine ⟨lam, fun y μ hy hyμ ↦ ?_⟩
    have h := hlam y μ hy hyμ
    rwa [Nat.cast_one, one_mul] at h

/-- **The constant field lies in FBM1's STRICT centred domain `G̃₀`** (QED3.tex 31a47c5
l.7215–7219 at level zero; the domain hypothesis of
`exists_chargeCeiling_centred_expansion_add_seam_forall_level`): the real field `a₀` on every link
along `0` is `A₀ + A₁` with `A₀` that field and `A₁ = 0`, and on the `11 M` enlargement
`|y - sc k|_∞ < 11 sc / 2` of every centred cube, `A₀ = dλ` exactly for the local gauge
`λ(y) = a₀ ⌊y₀ - sc k₀⌉` (`⌊·⌉` the minimal representative), which does not wrap when
`11 sc + 2 ≤ N`. Hence the strict bounds hold at every `t > 0` (`ZMod.valMinAbs_spec`, the
argument of `ZMod.valMinAbs_add_intCast_of_two_mul_natAbs_lt`). -/
theorem const_mem_centred_levelZero_domain {N K sc : ℕ} [NeZero N] (hN : 11 * sc + 2 ≤ N)
    {t : ℝ} (ht : 0 < t) (a₀ : ℝ) :
    ∃ A₀ A₁ : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℂ,
      (fun l ↦ (fun b : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 ↦
          if (linkEquiv.symm b).2 = 0 then (a₀ : ℂ) else 0)
        (LatticeLink.equivCubicalCell l)) = A₀ + A₁ ∧ (∀ l, (A₀ l).im = 0) ∧
      (∀ l, ‖A₁ l‖ < t) ∧ ∀ k : Fin (n + 1) → ZMod K,
        ∃ lam : (Fin (n + 1) → ZMod N) → ℝ,
        ∀ (y : Fin (n + 1) → ZMod N) (μ : Fin (n + 1)),
          ‖fun σ ↦ (y σ - ((sc * (k σ).val : ℕ) : ZMod N)).valMinAbs‖ < 11 * (sc : ℝ) / 2 →
          ‖fun σ ↦ ((y + Pi.single μ 1 : Fin (n + 1) → ZMod N) σ -
            ((sc * (k σ).val : ℕ) : ZMod N)).valMinAbs‖ < 11 * (sc : ℝ) / 2 →
          ‖A₀ ⟨y, μ⟩ - (gradient (Pi.single · 1) lam ⟨y, μ⟩ : ℂ)‖ < t := by
  refine ⟨fun l ↦ if l.dir = 0 then (a₀ : ℂ) else 0, 0, funext fun l ↦ ?_, fun l ↦ ?_,
    fun _ ↦ by simpa using ht, fun k ↦ ⟨fun y ↦ a₀ *
      ((y 0 - ((sc * (k 0).val : ℕ) : ZMod N)).valMinAbs : ℝ), fun y μ hy _ ↦ ?_⟩⟩
  · simp only [LatticeLink.equivCubicalCell_apply, Equiv.symm_apply_apply, Pi.add_apply,
      Pi.zero_apply, add_zero]
  · dsimp only
    split_ifs <;> simp
  · rw [gradient_apply]
    dsimp only [LatticeLink.target]
    by_cases hμ : μ = 0
    · subst hμ
      set v : ZMod N := y 0 - ((sc * (k 0).val : ℕ) : ZMod N) with hv
      have h0 : |((v.valMinAbs : ℤ) : ℝ)| < 11 * (sc : ℝ) / 2 := by
        have h := (norm_le_pi_norm (fun σ ↦ (y σ - ((sc * (k σ).val : ℕ) :
          ZMod N)).valMinAbs) 0).trans_lt hy
        rwa [Int.norm_eq_abs] at h
      have h1 : 2 * |v.valMinAbs| < 11 * (sc : ℤ) := by
        have h2 : (2 : ℝ) * |((v.valMinAbs : ℤ) : ℝ)| < 11 * (sc : ℝ) := by linarith
        exact_mod_cast h2
      have h3 : 2 * (v.valMinAbs + 1).natAbs < N := by
        have ha := le_abs_self v.valMinAbs
        have hb := neg_abs_le v.valMinAbs
        rcases Int.natAbs_eq (v.valMinAbs + 1) with h8 | h8 <;> omega
      have hstep : (v + ((1 : ℤ) : ZMod N)).valMinAbs = v.valMinAbs + 1 := by
        rw [ZMod.valMinAbs_spec]
        refine ⟨by push_cast [ZMod.coe_valMinAbs]; rfl, ?_⟩
        rw [Set.mem_Ioc]
        rcases Int.natAbs_eq (v.valMinAbs + 1) with h8 | h8 <;> omega
      have hy1 : (y + Pi.single 0 1 : Fin (n + 1) → ZMod N) 0 - ((sc * (k 0).val : ℕ) : ZMod N) =
          v + ((1 : ℤ) : ZMod N) := by
        rw [Pi.add_apply, Pi.single_eq_same, hv, Int.cast_one]
        ring
      have hA : (if (0 : Fin (n + 1)) = 0 then (a₀ : ℂ) else 0) = a₀ := ite_eq_left rfl
      rw [hA, hy1, hstep]
      rw [show (a₀ : ℂ) - (((a₀ * (((v.valMinAbs + 1 : ℤ)) : ℝ) - a₀ * ((v.valMinAbs : ℤ) : ℝ)) :
          ℝ) : ℂ) = 0 by push_cast; ring, norm_zero]
      exact ht
    · have hy1 : (y + Pi.single μ 1 : Fin (n + 1) → ZMod N) 0 = y 0 := by
        rw [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hμ), add_zero]
      rw [hy1]
      simp only [hμ, ite_false, sub_self, Complex.ofReal_zero, norm_zero]
      exact ht

section AllLevels

variable (ρ : ℝ)

/-- **Transport of the carrier's level-zero conjuncts to FBM1's centred objects** (the level-zero
step of `exists_chargeCeiling_centred_expansion_add_seam_forall_level`; a reduction, NOT a source
statement): if the level-zero conjunct of
`exists_chargeCeiling_localDeterminantExpansion_add_seam_forall_level` holds on the cornered
objects at the constants `γd, a', κ, κw, ē₀, M₀, C_F, C_P^ph, γ_w`, then at the same constants,
for `B` in the source's `G̃₀` on the centred `M`-cubes and `T = B + B_χ`, `B_χ = g* (seam α)`,
FBM1's centred `F₀^c`, `S^c`, `Ẽ^c` and `E^{d,c}` satisfy all the conjuncts: convergence, the first
identity, the corrected quotient, the bounds, analyticity and row bounds, locality on the centred
cubes, evenness, reality, gauge invariance and step covariance. Proof: `(g*)⁻¹ B` is in the
carrier's domain (`isLocallyGaugeBounded_pullbackEquiv_symm_translate_half`);
`Ẽ^c(Z, C) = Ẽ(Z, (g*)⁻¹ C)` (`localDeterminantZero_levelZeroOperator_pullback_translate_half`)
and `E^{d,c}(Z, C) = E^d(Z, (g*)⁻¹ C)` (`symmetrizedTerm_comp_eq`); the operator and the
propagator are the carrier's relabelled by `Φ` (`submatrix_levelZeroOperator_translate_half`),
`(g*)⁻¹` reads the links translated back (`pullbackEquiv_symm_blockSymm_one_one_linkEquiv`) and
the step symmetries are the carrier's conjugated (`blockSymm_mul_blockSymm_one_one_half`). -/
theorem levelZero_centred_expansion_add_seam_of_cornered (L : ℕ) [NeZero L] (hL : Odd L)
    {ε γd a' κ κw ē₀ M₀ CF CPph γw : ℝ}
    (H : (∀ (N' : ℕ) [NeZero N'], ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
        ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * N') → L ∣ sc → Odd (sc / L) →
        3 * sc + L ≤ L ^ 0 * (L * N') → 4 * L < sc → M₀ ≤ (sc : ℝ) →
        L * sc ∣ L * N' → Odd ((L * N') / (L * sc)) → 13 ≤ (L * N') / (L * sc) →
        ∀ e : ℝ, 0 < e → e ≤ ē₀ →
        ∀ A : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ,
        IsLocallyGaugeBounded (L ^ 0) (L * N') sc ((5 * sc : ℕ) : ℝ) (e ^ (-1 + ε))
          (fun l ↦ A (LatticeLink.equivCubicalCell l)) →
        ∀ α : Set.powersetCard (Fin 3) 1 → ℝ,
        let Aχ : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ :=
          fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)
        let T : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ := A + Aχ
        let Et : Finset (Fin 3 → ZMod K) →
            (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun Z B ↦
          localDeterminantZero (chamberDiracC (torusCast (L ^ 0 * (L * N')))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
            (expLinkC e B) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B))
            (1 ⊗ₖ fromBlocks 0 1 1 0)
            (levelZeroPolymerKernel (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
              (L : ℝ)⁻¹ sc (expLinkC e B)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)
              (fun k ↦ cubeNeighbours k) Z)
        let δZ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun B ↦
          (chamberDiracC (torusCast (L ^ 0 * (L * N')))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
            (expLinkC e B) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)).det
        let Pk : Finset (Finset (Fin 3 → ZMod K)) := univ.filter fun X ↦
          ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected
        (∀ Z : Finset (Fin 3 → ZMod K), MeasureTheory.IntegrableOn (fun y : ℝ ↦ (y : ℂ)⁻¹ *
            ((chamberDiracC (torusCast (L ^ 0 * (L * N')))
                (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (expLinkC e T) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
              (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
                torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) T)) *
            levelZeroPolymerKernel (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
              (L : ℝ)⁻¹ sc (expLinkC e T)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) T)
              (fun k ↦ cubeNeighbours k) Z y).trace) (Set.Ioi 1) ∧
          IntervalIntegrable (fun y : ℝ ↦ (((1 : Matrix
              ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
              ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ℂ) ⊗ₖ
                (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)) *
            levelZeroPolymerKernel (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
              (L : ℝ)⁻¹ sc (expLinkC e T)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) T)
              (fun k ↦ cubeNeighbours k) Z y).trace) MeasureTheory.volume 0 1) ∧
        δZ T = Complex.exp (∑ Z ∈ Pk, Et Z T) ∧
        δZ T / δZ Aχ =
          Complex.exp (∑ Z ∈ Pk, (symmetrizedTerm (Et Z) T - symmetrizedTerm (Et Z) Aχ)) ∧
        (∀ X : Finset (Fin 3 → ZMod K),
          ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
          ‖Et X T‖ ≤
            16 * 54 * (64 * (72 ^ 54 / 36) * max CF
              (max (116 * CPph * (sc : ℝ) ^ (402 * (1 / 54 : ℝ)))
                (4 * Real.exp (2 * γw) * (sc : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
              max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
                (2 + 58 * Real.exp 1 + Real.exp 1) * (sc : ℝ) ^ 3 *
              Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
          ‖symmetrizedTerm (Et X) T‖ ≤
            16 * 54 * (64 * (72 ^ 54 / 36) * max CF
              (max (116 * CPph * (sc : ℝ) ^ (402 * (1 / 54 : ℝ)))
                (4 * Real.exp (2 * γw) * (sc : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
              max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
                (2 + 58 * Real.exp 1 + Real.exp 1) * (sc : ℝ) ^ 3 *
              Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
          AnalyticAt ℂ (Et X) T ∧ AnalyticAt ℂ (symmetrizedTerm (Et X)) T ∧
          (γw ≤ γd → ∀ (y : ℝ)
            (v : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (v' : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)),
            ∑ j : Fin 2 ⊕ Fin 2, ‖levelZeroPolymerKernel
                (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
                ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
                (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
                (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
                (L : ℝ)⁻¹ sc (expLinkC e T)
                (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) T)
                (fun k ↦ cubeNeighbours k) X y v (v', j)‖ ≤
              32 * a' * Real.exp (27 * κw) * (1 + |y|)⁻¹ *
              Real.exp (-(γw * ZMod.torusSupDist v.1.1 v'.1) -
                κw * AbelianGauge.Polymer.size K X))) ∧
        (∀ (Z : Finset (Fin 3 → ZMod K))
          (B B' : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
          (∀ x μ, cubeIndex sc K x ∈ Z → B' (linkEquiv (x, μ)) = B (linkEquiv (x, μ))) →
          Et Z B' = Et Z B ∧ symmetrizedTerm (Et Z) B' = symmetrizedTerm (Et Z) B) ∧
        (∀ (Z : Finset (Fin 3 → ZMod K))
          (B : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
          symmetrizedTerm (Et Z) (-B) = symmetrizedTerm (Et Z) B ∧
            starRingEnd ℂ (symmetrizedTerm (Et Z) (star B)) = symmetrizedTerm (Et Z) B) ∧
        (∀ (Z : Finset (Fin 3 → ZMod K)) (lam : (Fin 3 → ZMod (L ^ 0 * (L * N'))) → ℝ)
          (B B' : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
          (∀ l, B' l = B l - ((lam ((linkEquiv.symm l).1 +
            torusCast (L ^ 0 * (L * N')) (Pi.single (linkEquiv.symm l).2 1)) -
              lam (linkEquiv.symm l).1 : ℝ) : ℂ)) →
          symmetrizedTerm (Et Z) B' = symmetrizedTerm (Et Z) B) ∧
        ∀ (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ) (Z : Finset (Fin 3 → ZMod K))
          (B : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
          symmetrizedTerm (Et Z)
            (pullback ((blockSymm sc r t).toLatticeIsometry
                (torusCast_single (L ^ 0 * (L * N')))).toFun
              ((blockSymm sc r t).toLatticeIsometry (torusCast_single (L ^ 0 * (L * N')))).dirs
              ((blockSymm sc r t).toLatticeIsometry (torusCast_single (L ^ 0 * (L * N')))).sign
              (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 B) =
            symmetrizedTerm (Et (Z.image (MulAction.toPerm (blockSymm 1 r t)))) B)) :
      ∀ (N' : ℕ) [NeZero N'], ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * N') → L ∣ sc → Odd (sc / L) →
      3 * sc + L ≤ L ^ 0 * (L * N') → 4 * L < sc → M₀ ≤ (sc : ℝ) →
      L * sc ∣ L * N' → Odd ((L * N') / (L * sc)) → 13 ≤ (L * N') / (L * sc) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ B : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ,
      (∃ A₀ A₁ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ,
        (fun l ↦ B (LatticeLink.equivCubicalCell l)) = A₀ + A₁ ∧ (∀ l, (A₀ l).im = 0) ∧
        (∀ l, ‖A₁ l‖ < e ^ (-1 + ε)) ∧ ∀ k : Fin 3 → ZMod K,
          ∃ lam : (Fin 3 → ZMod (L ^ 0 * (L * N'))) → ℝ,
          ∀ (y : Fin 3 → ZMod (L ^ 0 * (L * N'))) (μ : Fin 3),
            ‖fun σ ↦ (y σ - ((sc * (k σ).val : ℕ) : ZMod (L ^ 0 * (L * N')))).valMinAbs‖ <
              11 * (sc : ℝ) / 2 →
            ‖fun σ ↦ ((y + Pi.single μ 1 : Fin 3 → ZMod (L ^ 0 * (L * N'))) σ -
              ((sc * (k σ).val : ℕ) : ZMod (L ^ 0 * (L * N')))).valMinAbs‖ < 11 * (sc : ℝ) / 2 →
            ‖A₀ ⟨y, μ⟩ - (gradient (Pi.single · 1) lam ⟨y, μ⟩ : ℂ)‖ < e ^ (-1 + ε)) →
      ∀ α : Set.powersetCard (Fin 3) 1 → ℝ,
      let ψ := (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
        (torusCast_single (L ^ 0 * (L * N')))
      let Φ : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ≃
          ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) :=
        (chamberEquiv (MulAction.toPerm (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)))
          1).prodCongr (Equiv.refl (Fin 2 ⊕ Fin 2))
      let Bχ : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ :=
        pullback ψ.toFun ψ.dirs ψ.sign (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1
          fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)
      let F₀c : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) →
          Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
        fun C ↦ chamberDiracC (torusCast (L ^ 0 * (L * N')))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          (expLinkC e C) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1 +
              fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
          (expPhaseC e (fun (D : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ)
              (v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ↦ (contourSumₗ
              (fun ν : Fin 3 ↦ torusCast (L ^ 0 * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ 0 * (L * N'))
                ((L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
              (torusLift v.1 -
                (L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D)) C)
      let Kc : Finset (Fin 3 → ZMod K) → ℝ →
          (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) →
          Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
        fun Z y C ↦ (levelZeroPolymerKernel (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ 0 * (L * N')))
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
            (L : ℝ)⁻¹ sc (expLinkC e ((ψ.pullbackEquiv ℂ 1).symm C))
            (expPhaseC e (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
              ((ψ.pullbackEquiv ℂ 1).symm C))
            (fun k ↦ cubeNeighbours k) Z y).submatrix Φ Φ
      let Et : Finset (Fin 3 → ZMod K) →
          (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun Z C ↦
        localDeterminantZero (F₀c C) (1 ⊗ₖ fromBlocks 0 1 1 0) (fun y ↦ Kc Z y C)
      let Pk : Finset (Finset (Fin 3 → ZMod K)) := univ.filter fun X ↦
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected
      (∀ Z : Finset (Fin 3 → ZMod K), MeasureTheory.IntegrableOn (fun y : ℝ ↦ (y : ℂ)⁻¹ *
          (F₀c (B + Bχ) * Kc Z y (B + Bχ)).trace) (Set.Ioi 1) ∧
        IntervalIntegrable (fun y : ℝ ↦ (((1 : Matrix
            ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
            ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ℂ) ⊗ₖ
              (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)) *
          Kc Z y (B + Bχ)).trace) MeasureTheory.volume 0 1) ∧
      (F₀c (B + Bχ)).det = Complex.exp (∑ Z ∈ Pk, Et Z (B + Bχ)) ∧
      (F₀c (B + Bχ)).det / (F₀c Bχ).det =
        Complex.exp (∑ Z ∈ Pk, (symmetrizedTerm (Et Z) (B + Bχ) - symmetrizedTerm (Et Z) Bχ)) ∧
      (∀ X : Finset (Fin 3 → ZMod K),
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
        ‖Et X (B + Bχ)‖ ≤
          16 * 54 * (64 * (72 ^ 54 / 36) * max CF
            (max (116 * CPph * (sc : ℝ) ^ (402 * (1 / 54 : ℝ)))
              (4 * Real.exp (2 * γw) * (sc : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
            max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
              (2 + 58 * Real.exp 1 + Real.exp 1) * (sc : ℝ) ^ 3 *
            Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
        ‖symmetrizedTerm (Et X) (B + Bχ)‖ ≤
          16 * 54 * (64 * (72 ^ 54 / 36) * max CF
            (max (116 * CPph * (sc : ℝ) ^ (402 * (1 / 54 : ℝ)))
              (4 * Real.exp (2 * γw) * (sc : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
            max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
              (2 + 58 * Real.exp 1 + Real.exp 1) * (sc : ℝ) ^ 3 *
            Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
        AnalyticAt ℂ (Et X) (B + Bχ) ∧ AnalyticAt ℂ (symmetrizedTerm (Et X)) (B + Bχ) ∧
        (γw ≤ γd → ∀ (y : ℝ)
          (v : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
          (v' : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)),
          ∑ j : Fin 2 ⊕ Fin 2, ‖Kc X y (B + Bχ) v (v', j)‖ ≤
            32 * a' * Real.exp (27 * κw) * (1 + |y|)⁻¹ *
            Real.exp (-(γw * ZMod.torusSupDist v.1.1 v'.1) -
              κw * AbelianGauge.Polymer.size K X))) ∧
      (∀ (Z : Finset (Fin 3 → ZMod K))
        (D D' : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
        (∀ x μ, cubeIndex sc K (x + fun _ ↦ (((sc / 2 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N')))) ∈ Z →
          D' (linkEquiv (x, μ)) = D (linkEquiv (x, μ))) →
        Et Z D' = Et Z D ∧ symmetrizedTerm (Et Z) D' = symmetrizedTerm (Et Z) D) ∧
      (∀ (Z : Finset (Fin 3 → ZMod K))
        (D : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
        symmetrizedTerm (Et Z) (-D) = symmetrizedTerm (Et Z) D ∧
          starRingEnd ℂ (symmetrizedTerm (Et Z) (star D)) = symmetrizedTerm (Et Z) D) ∧
      (∀ (Z : Finset (Fin 3 → ZMod K)) (lam : (Fin 3 → ZMod (L ^ 0 * (L * N'))) → ℝ)
        (D D' : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
        (∀ l, D' l = D l - ((lam ((linkEquiv.symm l).1 +
          torusCast (L ^ 0 * (L * N')) (Pi.single (linkEquiv.symm l).2 1)) -
            lam (linkEquiv.symm l).1 : ℝ) : ℂ)) →
        symmetrizedTerm (Et Z) D' = symmetrizedTerm (Et Z) D) ∧
      ∀ (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ) (Z : Finset (Fin 3 → ZMod K))
        (D : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
        symmetrizedTerm (Et Z)
          (pullback ((blockSymm 1 r ((sc : ℤ) • t)).toLatticeIsometry
              (torusCast_single (L ^ 0 * (L * N')))).toFun
            ((blockSymm 1 r ((sc : ℤ) • t)).toLatticeIsometry
              (torusCast_single (L ^ 0 * (L * N')))).dirs
            ((blockSymm 1 r ((sc : ℤ) • t)).toLatticeIsometry
              (torusCast_single (L ^ 0 * (L * N')))).sign
            (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 D) =
          symmetrizedTerm (Et (Z.image (MulAction.toPerm (blockSymm 1 r t)))) D := by
  intro N' _ m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM hLM hoddLM h13 e he he₀ B hB α ψ Φ Bχ F₀c Kc
    Et Pk
  have hsc' : Odd sc := by
    obtain ⟨c, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left c (NeZero.pos L)] at hodd
    exact hL.mul hodd
  have hA := isLocallyGaugeBounded_pullbackEquiv_symm_translate_half hNK hsc' hB
  obtain ⟨c₁, c₃, c₄, c₅, c₆, c₇, c₈, c₉⟩ := H N' m hm0 hm1
    sc K hNK hdvd hodd hN3 hsc hM hLM hoddLM h13 e he he₀ ((ψ.pullbackEquiv ℂ 1).symm B) hA α
  have hTs : (ψ.pullbackEquiv ℂ 1).symm (B + Bχ) = (ψ.pullbackEquiv ℂ 1).symm B +
      fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ) := by
    rw [map_add]
    exact congrArg₂ (· + ·) rfl ((ψ.pullbackEquiv ℂ 1).symm_apply_apply _)
  rw [← hTs] at c₁ c₅
  have hT : B + Bχ = pullback ψ.toFun ψ.dirs ψ.sign
      (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1
      ((ψ.pullbackEquiv ℂ 1).symm B +
        fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)) := by
    rw [map_add]
    exact congrArg₂ (· + ·) ((ψ.pullbackEquiv ℂ 1).apply_symm_apply B).symm rfl
  have hχ : Bχ = pullback ψ.toFun ψ.dirs ψ.sign
      (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1
      (fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)) := rfl
  have k1 : ∀ C, (F₀c (pullback ψ.toFun ψ.dirs ψ.sign
      (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 C)).det = _ := fun C ↦
    det_levelZeroOperator_pullback_translate_half hL hdvd hodd _ _ ρ _ e _ C
  have k2 : ∀ Z C, Et Z (pullback ψ.toFun ψ.dirs ψ.sign
      (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 C) = _ := fun Z C ↦
    localDeterminantZero_levelZeroOperator_pullback_translate_half hL hdvd hodd _ _ ρ _ e _ _ _
      Z C
  have k3 : ∀ Z C, symmetrizedTerm (Et Z) (pullback ψ.toFun ψ.dirs ψ.sign
      (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 C) = _ := fun Z C ↦
    symmetrizedTerm_comp_eq (fun D ↦ map_neg _ D) (fun D ↦ (star_pullback _ _ _ _ _ D).symm)
      (k2 Z) C
  have k2' : ∀ Z D, Et Z D = _ := fun Z D ↦
    (congrArg (Et Z) ((ψ.pullbackEquiv ℂ 1).apply_symm_apply D)).symm.trans (k2 Z _)
  have k3' : ∀ Z D, symmetrizedTerm (Et Z) D = _ := fun Z D ↦
    (congrArg (symmetrizedTerm (Et Z)) ((ψ.pullbackEquiv ℂ 1).apply_symm_apply D)).symm.trans
      (k3 Z _)
  have hF := (submatrix_levelZeroOperator_translate_half (s := Fin 2 ⊕ Fin 2) hL hdvd hodd
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
    (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) e (((L : ℝ)⁻¹ : ℝ) : ℂ)
    ((ψ.pullbackEquiv ℂ 1).symm (B + Bχ))).trans
      (congrArg F₀c ((ψ.pullbackEquiv ℂ 1).apply_symm_apply (B + Bχ)))
  have hΓ : ((1 : Matrix ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
      ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ℂ) ⊗ₖ
        (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix Φ Φ =
      (1 : Matrix ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
        ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ℂ) ⊗ₖ
        (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
    rw [show (Φ : _ → _) = Prod.map (chamberEquiv (MulAction.toPerm
        (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1) id from rfl,
      ← kroneckerMap_submatrix_submatrix, submatrix_one_equiv, submatrix_id_id]
  have htr : ∀ M : Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2)) (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2)) ℂ, (M.submatrix Φ Φ).trace = M.trace := fun M ↦
    Equiv.sum_comp Φ fun i ↦ M i i
  have hint : ∀ Z (y : ℝ), (F₀c (B + Bχ) * Kc Z y (B + Bχ)).trace = _ := fun Z y ↦
    (congrArg Matrix.trace ((congrArg (· * Kc Z y (B + Bχ)) hF.symm).trans
      (submatrix_mul_equiv _ _ _ _ _))).trans (htr _)
  have hint₂ : ∀ Z (y : ℝ), (((1 : Matrix ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
      ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ℂ) ⊗ₖ
        (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)) *
      Kc Z y (B + Bχ)).trace = _ := fun Z y ↦
    (congrArg Matrix.trace ((congrArg (· * Kc Z y (B + Bχ)) hΓ.symm).trans
      (submatrix_mul_equiv _ _ _ _ _))).trans (htr _)
  refine ⟨fun Z ↦ ⟨(c₁ Z).1.congr_fun (fun y _ ↦ congrArg (fun t ↦ (y : ℂ)⁻¹ * t)
      (hint Z y).symm) measurableSet_Ioi,
    IntervalIntegrable.congr (fun y _ ↦ (hint₂ Z y).symm) (c₁ Z).2⟩, ?_, ?_, fun X hX ↦ ?_,
    fun Z D D' hDD' ↦ ?_, fun Z D ↦ ⟨symmetrizedTerm_neg _ _, conj_symmetrizedTerm_star _ _⟩,
    fun Z lam D D' hDD' ↦ ?_, fun r t Z D ↦ ?_⟩
  · rw [hT, k1]
    simp only [k2]
    exact c₃
  · rw [hT, hχ, k1, k1]
    simp only [k3]
    exact c₄
  · obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := c₅ X hX
    refine ⟨(congrArg norm (k2' X (B + Bχ))).trans_le b₁,
      (congrArg norm (k3' X (B + Bχ))).trans_le b₂,
      analyticAt_of_forall_eq_comp_linearEquiv (ψ.pullbackEquiv ℂ 1).symm b₃ (k2' X),
      analyticAt_of_forall_eq_comp_linearEquiv (ψ.pullbackEquiv ℂ 1).symm b₄ (k3' X),
      fun hγ y v v' ↦ ?_⟩
    have hd : ZMod.torusSupDist (Φ v).1.1 (chamberEquiv (MulAction.toPerm
        (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1 v').1 =
        ZMod.torusSupDist v.1.1 v'.1 := by
      simp only [Φ, Equiv.prodCongr_apply, chamberEquiv_apply, chamberMap, Prod.map_fst,
        MulAction.toPerm_apply, blockSymm_one_one_smul]
      exact ZMod.torusSupDist_add_right _ _ _
    have h := b₅ hγ y (Φ v) (chamberEquiv (MulAction.toPerm
      (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1 v')
    rw [hd] at h
    exact h
  · have hloc : ∀ x μ, cubeIndex sc K x ∈ Z →
        (ψ.pullbackEquiv ℂ 1).symm D' (linkEquiv (x, μ)) =
          (ψ.pullbackEquiv ℂ 1).symm D (linkEquiv (x, μ)) := fun x μ hx ↦
      (pullbackEquiv_symm_blockSymm_one_one_linkEquiv _ D' x μ).trans
        ((hDD' _ μ (by rwa [sub_add_cancel])).trans
          (pullbackEquiv_symm_blockSymm_one_one_linkEquiv _ D x μ).symm)
    obtain ⟨h1, h2⟩ := c₆ Z _ _ hloc
    exact ⟨(k2' Z D').trans (h1.trans (k2' Z D).symm), (k3' Z D').trans (h2.trans (k3' Z D).symm)⟩
  · refine (k3' Z D').trans (Eq.trans ?_ (k3' Z D).symm)
    refine c₈ Z (fun y ↦ lam (y - fun _ ↦ (((sc / 2 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N'))))) _ _
      fun l ↦ ?_
    obtain ⟨⟨x, μ⟩, rfl⟩ := linkEquiv.surjective l
    refine (pullbackEquiv_symm_blockSymm_one_one_linkEquiv _ D' x μ).trans
      ((hDD' _).trans (congrArg₂ (· - ·)
        (pullbackEquiv_symm_blockSymm_one_one_linkEquiv _ D x μ).symm ?_))
    simp only [Equiv.symm_apply_apply, add_sub_right_comm]
  · refine (k3' Z _).trans (Eq.trans ?_ (k3' _ D).symm)
    exact (congrArg (symmetrizedTerm (_)) (pullbackEquiv_symm_toLatticeIsometry_of_mul_eq
      (torusCast_single (L ^ 0 * (L * N'))) (blockSymm_mul_blockSymm_one_one_half sc r t)
        D)).trans (c₉ r t Z _)

end AllLevels

end AffineSignedPerm
