/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLattice
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ExtractionSign

/-!
# The antiperiodic signs of the lattice symmetries

[RN1, §2.1–2.2]: the generators are antiperiodic ("ordinary generators acquire the sign
`(-1)^{n₁+n₂+n₃}` under translation by `ℓ n`") and a lattice symmetry `g̃` acts by
`a_{g̃} ψ(x) = S ψ(g̃⁻¹ x)` on the covering lattice. Read on the torus through the lifts
`[0, N)^ι`, the substitution carries the signs
`ε_g(x) = sgn(g x̃) sgn(x̃)` (`sgn = latticeFermionSign N`), independent of the lift `x̃` because
a signed permutation preserves the parity of `∑ m` (`SignedPerm.negOnePow_sum_smul`).

* `OddCover.latticeSymmetrySign`: `ε_g(x)`; `latticeFermionSign_smul_mul`: its lift independence.
* `AffineSignedPerm.latticeCoarse_blockSymm_smul`: for odd `s` the blocks of the covering lattice
  move by `blockSymm 1 r a` (the integer form of `cubeIndex_blockSymm_smul`).
* `Extraction.polymerLiftSign_smul_mul`: the extraction signs `polymerLiftSign` of a small
  wall-connected polymer are covariant with the signs `ε_g`,
  `σ_{φX}(g x) σ_{φX}(g x') ε_g(x) ε_g(x') = σ_X(x) σ_X(x')`, for every symmetry `g` moving the
  blocks by `φ`, on a torus of at least `2 (L + 2)` cubes.
* `Extraction.isLatticeCovariant_chamberContraction_polymerLiftSign`: the lattice clause of
  [RN1, prop:rg-activity-contraction] at the antiperiodic extraction signs, without the
  sign hypothesis, for any invariant family of wall-connected polymers; at RN1's polymers `𝒫_k`
  (all wall-connected polymers) `isLatticeCovariant_chamberContraction_polymerLiftSign_connected`.

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §2.1 (antiperiodic generators), §2.2 (eq:rg-activity-symmetries) and
  eq:rg-local-extractions (the extraction signs).
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge EuclideanSpace

namespace SignedPerm

variable {ι : Type*} [Fintype ι]

/-- **A signed permutation preserves the parity of a coordinate sum**:
`(-1)^{∑ (r m)} = (-1)^{∑ m}`. -/
theorem negOnePow_sum_smul (r : SignedPerm ι) (m : ι → ℤ) :
    (∑ i, (r • m) i).negOnePow = (∑ i, m i).negOnePow := by
  rw [Int.negOnePow_eq_iff, ← Equiv.sum_comp r.right⁻¹ m, ← sum_sub_distrib]
  refine even_sum _ fun i _ ↦ ?_
  rw [smul_apply, Units.smul_def, smul_eq_mul]
  rcases Int.units_eq_one_or (r.left i) with h | h
  · exact ⟨0, by rw [h, Units.val_one, one_mul, sub_self, add_zero]⟩
  · exact ⟨-m (r.right⁻¹ i), by rw [h, Units.val_neg, Units.val_one]; ring⟩

end SignedPerm

namespace AbelianGauge.OddCover

variable {ι : Type*}

/-- A lattice symmetry moves a period translate to a period translate:
`g (z + N m) = g z + N (r m)`. -/
theorem smul_add_natCast_smul (N : ℕ) (g : AffineSignedPerm ι) (z m : ι → ℤ) :
    g • (z + (N : ℤ) • m) = g • z + (N : ℤ) • (g.right • m) := by
  rw [AffineSignedPerm.smul_def, AffineSignedPerm.smul_def, smul_add, smul_comm g.right (N : ℤ) m,
    add_assoc]

variable [Fintype ι]

/-- **The antiperiodic sign of a lattice symmetry** at a site `x` of the torus `(ℤ/N)^ι`
([RN1, §2.1–2.2]): `ε_g(x) = sgn(g x̃)` for the lift `x̃ ∈ [0, N)^ι` (whose own sign is `1`); for
every lift `z` of `x` it is `sgn(g z) sgn(z)` (`latticeFermionSign_smul_mul`). -/
def latticeSymmetrySign (N : ℕ) (g : AffineSignedPerm ι) (x : ι → ZMod N) : ℂ :=
  latticeFermionSign N (g • fun μ ↦ ((x μ).val : ℤ))

theorem latticeSymmetrySign_mul_self (N : ℕ) (g : AffineSignedPerm ι) (x : ι → ZMod N) :
    latticeSymmetrySign N g x * latticeSymmetrySign N g x = 1 :=
  latticeFermionSign_mul_self _ _

/-- **The antiperiodic sign of a symmetry does not depend on the lift**:
`sgn(g z) sgn(z) = ε_g(z mod N)` for every `z ∈ ℤ^ι`. -/
theorem latticeFermionSign_smul_mul (N : ℕ) [NeZero N] (g : AffineSignedPerm ι) (z : ι → ℤ) :
    latticeFermionSign N (g • z) * latticeFermionSign N z =
      latticeSymmetrySign N g (latticeProj N z) := by
  set w : ι → ℤ := fun μ ↦ ((latticeProj N z μ).val : ℤ) with hw
  have hz : z = w + (N : ℤ) • fun μ ↦ z μ / N := funext fun μ ↦ by
    simp only [hw, latticeProj, ZMod.val_intCast, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (Int.emod_add_mul_ediv (z μ) N).symm
  have hw1 : latticeFermionSign N w = 1 := by
    have h0 : ∀ μ, w μ / (N : ℤ) = 0 := fun μ ↦
      Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by
        simp only [hw]
        exact_mod_cast ZMod.val_lt _)
    simp [latticeFermionSign, h0]
  have key : ∀ m : ι → ℤ, latticeFermionSign N (g • (w + (N : ℤ) • m)) *
      latticeFermionSign N (w + (N : ℤ) • m) = latticeFermionSign N (g • w) := fun m ↦ by
    rw [smul_add_natCast_smul, latticeFermionSign_add_smul, latticeFermionSign_add_smul, hw1,
      SignedPerm.negOnePow_sum_smul]
    have h' : (((∑ μ, m μ).negOnePow : ℤˣ) : ℂ) * (((∑ μ, m μ).negOnePow : ℤˣ) : ℂ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    linear_combination latticeFermionSign N (g • w) * h'
  have := key fun μ ↦ z μ / N
  rwa [← hz] at this

theorem latticeSymmetrySign_siteCast {N N' : ℕ} (h : N = N') (g : AffineSignedPerm ι)
    (x : ι → ZMod N) :
    latticeSymmetrySign N' g (LatticeGauge.Abelian.siteCast h x) = latticeSymmetrySign N g x := by
  subst h
  rw [LatticeGauge.Abelian.siteCast_rfl]

end AbelianGauge.OddCover

namespace AffineSignedPerm

variable {ι : Type*}

open AbelianGauge.OddCover in
/-- **The block symmetries permute the blocks of the covering lattice**: for odd `s`,
`⌊(blockSymm s r a z) / s⌋ = r ⌊z / s⌋ + a` (the integer form of `cubeIndex_blockSymm_smul`). -/
theorem latticeCoarse_blockSymm_smul {s : ℕ} [NeZero s] (hs : Odd s) (r : SignedPerm ι)
    (a z : ι → ℤ) :
    latticeCoarse s (blockSymm s r a • z) = blockSymm 1 r a • latticeCoarse s z := by
  ext i
  rw [blockSymm_one_smul_apply]
  simp only [latticeCoarse]
  rw [blockSymm_smul_apply]
  simp only [Int.cast_id]
  have hs0 : (0 : ℤ) < s := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
  obtain ⟨k, hk⟩ := hs
  have hk2 : ((s / 2 : ℕ) : ℤ) = k := by rw [hk]; push_cast; omega
  set v := z (r.right⁻¹ i)
  have hdm := Int.mul_ediv_add_emod v s
  have hlt := Int.emod_lt_of_pos v hs0
  have h0 := Int.emod_nonneg v hs0.ne'
  have hs' : (s : ℤ) = 2 * k + 1 := by exact_mod_cast hk
  rw [hk2]
  rcases Int.units_eq_one_or (r.left i) with h | h
  · rw [h, Units.val_one, one_mul, one_mul, show v - k + k + s * a i = v + a i * s by ring,
      Int.add_mul_ediv_right _ _ hs0.ne']
  · rw [h, Units.val_neg, Units.val_one]
    refine ((Int.ediv_emod_unique (r := 2 * (k : ℤ) - v % s) hs0).2 ⟨?_, ?_, ?_⟩).1
    · linear_combination (-1 : ℤ) * hdm
    · linarith
    · linarith

end AffineSignedPerm

namespace AbelianGauge.Extraction

open OddCover Polymer SimpleGraph
open scoped ENNReal

/-- **A small polymer has a lift with fine sites within half a period** ([RN1, §2.1]: "a small
polymer has an injective lift"): a wall-connected `X` of `(ℤ/K)³` with `d_M(X) ≤ L` and
`2 (L + 2) ≤ K` is the reduction of a set `Z` of cubes of `ℤ³` whose fine sites (blocks of side
`s_c`) differ by less than `s_c K / 2` in every coordinate (the premise of
`exists_polymerLiftSign_eq_mul`). -/
theorem exists_image_latticeProj_eq_of_size_le {sc K L : ℕ} [NeZero sc] [NeZero K]
    (hK : 2 * (L + 2) ≤ K) {X : Finset (Fin 3 → ZMod K)}
    (hX : ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected)
    (hsz : size K X ≤ L) :
    ∃ Z : Finset (Fin 3 → ℤ), Z.image (latticeProj K) = X ∧
      ∀ z z', latticeCoarse sc z ∈ Z → latticeCoarse sc z' ∈ Z → ∀ μ,
        2 * |z μ - z' μ| < sc * K := by
  obtain ⟨Z, hZ, hZd⟩ := exists_image_eq_treeLength_eq_torusFreeTreeLength
    (torusFreeTreeLength_ne_top hX)
  refine ⟨Z, hZ, fun z z' hz hz' μ ↦ ?_⟩
  have hle : torusFreeTreeLength K X ≤ L := by
    have h := torusFreeTreeLength_le_ofReal_of_size_le hX hsz
    rwa [ENNReal.ofReal_natCast] at h
  have hc : |latticeCoarse sc z μ - latticeCoarse sc z' μ| + ((0 : ℕ) : ℤ) <
      ((L + 2 : ℕ) : ℤ) := by
    refine abs_sub_add_lt_of_treeLength_add_lt (S := Set.univ) hz hz' μ ?_
    rw [hZd, Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_two]
    calc torusFreeTreeLength K X + 1 ≤ L + 1 := by gcongr
      _ < L + 2 := ENNReal.add_lt_add_left (ENNReal.natCast_ne_top L) (by norm_num)
  have hf := abs_sub_add_one_le_of_latticeCoarse (L := sc) (z := z) (z' := z') μ
  have hsc : (0 : ℤ) ≤ sc := Nat.cast_nonneg _
  have hK' : ((2 * (L + 2) : ℕ) : ℤ) ≤ K := by exact_mod_cast hK
  push_cast at hc hK'
  have h1 : (sc : ℤ) * |latticeCoarse sc z μ - latticeCoarse sc z' μ| ≤ sc * (L + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hsc
  have h2 : (sc : ℤ) * (2 * (L + 2)) ≤ sc * K := mul_le_mul_of_nonneg_left hK' hsc
  linarith

/-- **The extraction signs are covariant with the antiperiodic signs of the symmetries**
([RN1, §2.2 and eq:rg-local-extractions]: the two antiperiodic signs of a pair cancel): let `g`
be a lattice symmetry of the fine torus `(ℤ/T)³`, `T = s_c K`, moving the blocks of side `s_c` by
`φ` on `ℤ³`. For a wall-connected polymer `X` with `d_M(X) ≤ L`, `2 (L + 2) ≤ K`, and sites
`x, x'` over `X`, `σ_{φX}(g x) σ_{φX}(g x') ε_g(x) ε_g(x') = σ_X(x) σ_X(x')`. -/
theorem polymerLiftSign_smul_mul {sc K T L : ℕ} [NeZero sc] [NeZero K] (hT : sc * K = T)
    (hK : 2 * (L + 2) ≤ K) (g φ : AffineSignedPerm (Fin 3))
    (hcube : ∀ z : Fin 3 → ℤ, latticeCoarse sc (g • z) = φ • latticeCoarse sc z)
    {X : Finset (Fin 3 → ZMod K)}
    (hX : ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected)
    (hsz : size K X ≤ L) {x x' : ChamberSite T} (hx : cubeIndex sc K x.1 ∈ X)
    (hx' : cubeIndex sc K x'.1 ∈ X) :
    polymerLiftSign sc K ((MulAction.toPerm φ).finsetCongr X) (chamberSiteAct g x) *
        polymerLiftSign sc K ((MulAction.toPerm φ).finsetCongr X) (chamberSiteAct g x') *
        (latticeSymmetrySign T g x.1 * latticeSymmetrySign T g x'.1) =
      polymerLiftSign sc K X x * polymerLiftSign sc K X x' := by
  subst hT
  have : NeZero (sc * K) := ⟨Nat.mul_ne_zero (NeZero.ne sc) (NeZero.ne K)⟩
  obtain ⟨Z, hZ, hsmall⟩ := exists_image_latticeProj_eq_of_size_le (sc := sc) hK hX hsz
  have hZ' : (Z.image (φ • ·)).image (latticeProj K) = (MulAction.toPerm φ).finsetCongr X := by
    rw [Equiv.finsetCongr_apply, map_eq_image, ← hZ, image_image, image_image]
    refine image_congr fun c _ ↦ ?_
    exact (AffineSignedPerm.smul_intCast φ c).symm
  have habs : ∀ μ, |(g.right.left μ : ℤ)| = 1 := fun μ ↦ by
    rcases Int.units_eq_one_or (g.right.left μ) with hu | hu <;> simp [hu]
  have hsmall' : ∀ w w', latticeCoarse sc w ∈ Z.image (φ • ·) →
      latticeCoarse sc w' ∈ Z.image (φ • ·) → ∀ μ, 2 * |w μ - w' μ| < sc * K := by
    intro w w' hw hw' μ
    obtain ⟨u, rfl⟩ : ∃ u, w = g • u := ⟨g⁻¹ • w, (smul_inv_smul g w).symm⟩
    obtain ⟨u', rfl⟩ : ∃ u, w' = g • u := ⟨g⁻¹ • w', (smul_inv_smul g w').symm⟩
    rw [hcube, (MulAction.injective φ).mem_finset_image] at hw hw'
    have h := hsmall u u' hw hw' (g.right.right⁻¹ μ)
    rwa [AffineSignedPerm.smul_apply, AffineSignedPerm.smul_apply, SignedPerm.smul_apply,
      SignedPerm.smul_apply, Units.smul_def, Units.smul_def, smul_eq_mul, smul_eq_mul,
      add_sub_add_left_eq_sub, ← mul_sub, abs_mul, habs, one_mul]
  obtain ⟨η, hη, hσ⟩ := exists_polymerLiftSign_eq_mul sc K hsmall
  obtain ⟨η', hη', hσ'⟩ := exists_polymerLiftSign_eq_mul sc K hsmall'
  rw [hZ] at hσ
  rw [hZ'] at hσ'
  have hlift : ∀ y : Fin 3 → ZMod (sc * K), cubeIndex sc K y ∈ X →
      ∃ z, latticeCoarse sc z ∈ Z ∧ latticeProj (sc * K) z = y := by
    intro y hy
    rw [← hZ] at hy
    obtain ⟨c, hc, hcy⟩ := mem_image.1 hy
    obtain ⟨z, hzc, hzy⟩ := exists_latticeCoarse_eq (L := sc) (N' := K) (x := y) hcy.symm
    exact ⟨z, hzc ▸ hc, hzy⟩
  have hside : ∀ (z : Fin 3 → ℤ) (h : SignedPerm (Fin 3)), latticeCoarse sc z ∈ Z →
      polymerLiftSign sc K ((MulAction.toPerm φ).finsetCongr X)
        (chamberSiteAct g (latticeProj (sc * K) z, h)) =
        η' * latticeFermionSign (sc * K) (g • z) := by
    intro z h hz
    rw [chamberSiteAct_apply]
    have hg : g • latticeProj (sc * K) z = latticeProj (sc * K) (g • z) :=
      AffineSignedPerm.smul_intCast g z
    rw [hg]
    exact hσ' (g • z) (by rw [hcube]; exact mem_image_of_mem _ hz) _
  obtain ⟨x, h⟩ := x
  obtain ⟨x', h'⟩ := x'
  obtain ⟨z, hz, rfl⟩ := hlift x hx
  obtain ⟨z', hz', rfl⟩ := hlift x' hx'
  rw [hside z h hz, hside z' h' hz', hσ z hz h, hσ z' hz' h', ← latticeFermionSign_smul_mul,
    ← latticeFermionSign_smul_mul]
  have ha := latticeFermionSign_mul_self (sc * K) (g • z)
  have hb := latticeFermionSign_mul_self (sc * K) (g • z')
  set a := latticeFermionSign (sc * K) (g • z)
  set b := latticeFermionSign (sc * K) (g • z')
  set c := latticeFermionSign (sc * K) z
  set d := latticeFermionSign (sc * K) z'
  linear_combination (a * a * b * b * c * d) * hη' + (b * b * c * d) * ha + (c * d) * hb -
    (c * d) * hη

/-- **The lattice symmetries preserve wall-connectedness** of a set of cubes: an affine signed
permutation is an automorphism of the cube graph (`cubeWallGraph_adj_smul`). -/
theorem connected_induce_finsetCongr_toPerm {K : ℕ} (φ : AffineSignedPerm (Fin 3))
    (X : Finset (Fin 3 → ZMod K)) :
    ((cubeWallGraph (Fin 3) (ZMod K)).induce
        (((MulAction.toPerm φ).finsetCongr X : Finset (Fin 3 → ZMod K)) :
          Set (Fin 3 → ZMod K))).Connected ↔
      ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected := by
  let e : cubeWallGraph (Fin 3) (ZMod K) ≃g cubeWallGraph (Fin 3) (ZMod K) :=
    ⟨MulAction.toPerm φ, fun {x y} ↦ cubeWallGraph_adj_smul φ x y⟩
  have hb : Set.BijOn e (X : Set (Fin 3 → ZMod K))
      (((MulAction.toPerm φ).finsetCongr X : Finset (Fin 3 → ZMod K)) :
        Set (Fin 3 → ZMod K)) := by
    rw [Equiv.finsetCongr_apply, coe_map]
    exact (MulAction.injective φ).injOn.bijOn_image
  exact (e.induce hb).connected_iff.symm

section Contraction

variable {s : Type*} [Fintype s] {n L M Nu Nc : ℕ} [NeZero n] [NeZero L] [NeZero M] [NeZero Nu]
  [NeZero Nc] [LinearOrder (ActivityLeg (n * (L * Nu)) (n * M) s)]
  [LinearOrder (ActivityLeg (L * n * Nu) (L * n * M) s)]

omit [NeZero Nu] in
/-- **The extraction-sign premise `hσ` of `isLatticeCovariant_chamberContraction` at the
antiperiodic extraction signs** `σ = polymerLiftSign` with the antiperiodic signs
`ε' = latticeSymmetrySign` of the symmetry `g' = blockSymm (L n M) r a'`: for wall-connected
polymers on a torus of `L N_c ≥ 2 (L + 2)` cubes (RN1's admissible side, `ℓ/(LM) ≥ 13`)
(`polymerLiftSign_smul_mul` with the block map of `latticeCoarse_blockSymm_smul`). -/
theorem polymerLiftSign_blockSymm_mul (hMN : M * Nc = Nu) (hLN : 2 * (L + 2) ≤ L * Nc)
    (hL : Odd L) (hnM : Odd (n * M)) (r : SignedPerm (Fin 3)) (a' : Fin 3 → ℤ)
    {X : Finset (Fin 3 → ZMod (L * Nc))}
    (hX : ((cubeWallGraph (Fin 3) (ZMod (L * Nc))).induce
      (X : Set (Fin 3 → ZMod (L * Nc)))).Connected) (hsz : size (L * Nc) X ≤ L)
    {x x' : ChamberSite (n * (L * Nu))} (hx : cubeIndex (n * M) (L * Nc) x.1 ∈ X)
    (hx' : cubeIndex (n * M) (L * Nc) x'.1 ∈ X) :
    polymerLiftSign (n * M) (L * Nc) ((MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (AffineSignedPerm.blockSymm L r a')).finsetCongr X)
        (chamberSiteAct (AffineSignedPerm.blockSymm (L * n * M) r a') x) *
      polymerLiftSign (n * M) (L * Nc) ((MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (AffineSignedPerm.blockSymm L r a')).finsetCongr X)
        (chamberSiteAct (AffineSignedPerm.blockSymm (L * n * M) r a') x') *
      (latticeSymmetrySign (L * n * Nu) (AffineSignedPerm.blockSymm (L * n * M) r a')
          (LatticeGauge.Abelian.siteCast (show n * (L * Nu) = L * n * Nu by ring) x.1) *
        latticeSymmetrySign (L * n * Nu) (AffineSignedPerm.blockSymm (L * n * M) r a')
          (LatticeGauge.Abelian.siteCast (show n * (L * Nu) = L * n * Nu by ring) x'.1)) =
      polymerLiftSign (n * M) (L * Nc) X x * polymerLiftSign (n * M) (L * Nc) X x' := by
  rw [latticeSymmetrySign_siteCast, latticeSymmetrySign_siteCast]
  have hT : n * M * (L * Nc) = n * (L * Nu) := by rw [← hMN]; ring
  refine polymerLiftSign_smul_mul hT hLN _ _ (fun z ↦ ?_) hX hsz hx hx'
  rw [show L * n * M = L * (n * M) by ring, AffineSignedPerm.blockSymm_mul_eq hnM hL,
    AffineSignedPerm.latticeCoarse_blockSymm_smul hnM,
    AffineSignedPerm.blockSymm_one_fineTranslation]

/-- **The lattice requirement of `K_{k+1}^{x,ℂ}` at the antiperiodic extraction signs, for any
invariant family of wall-connected polymers** (reduction of [RN1, prop:rg-activity-contraction],
the lattice part of `K_k^{x,ℂ} → K_{k+1}^{x,ℂ}`, to the invariance of `𝒳`; RN1's `𝒫_k` is
`isLatticeCovariant_chamberContraction_polymerLiftSign_connected`): with the
extraction signs `σ = polymerLiftSign` and the antiperiodic signs `ε_g = latticeSymmetrySign` of
the symmetry `g' = blockSymm (L n M) r a'` (odd `L` and `n M`, `L N_c ≥ 2 (L + 2)`, RN1's
admissible side), if the wall-connected polymers `𝒳` are invariant and `𝓔` is covariant under
the fine representative of `g'` on `dom ∋ 0`, then `𝓛 (R𝓔)^{nat}` is covariant under `g'` on
`dom'` (`isLatticeCovariant_chamberContraction` with `polymerLiftSign_blockSymm_mul`). -/
theorem isLatticeCovariant_chamberContraction_polymerLiftSign (hMN : M * Nc = Nu)
    (hLN : 2 * (L + 2) ≤ L * Nc) (hL : Odd L) (hnM : Odd (n * M)) (e α ν : ℝ)
    (r : SignedPerm (Fin 3)) (a' : Fin 3 → ℤ) (Ms : Fin 2 → Matrix s s ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc))))
    (hconn : ∀ X ∈ 𝒳, ((cubeWallGraph (Fin 3) (ZMod (L * Nc))).induce
      (X : Set (Fin 3 → ZMod (L * Nc)))).Connected)
    (h𝒳 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
      (AffineSignedPerm.blockSymm L r a')).finsetCongr X ∈ 𝒳 ↔ X ∈ 𝒳)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ))}
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ))}
    (hdom : ∀ ζ ∈ dom', connectionScale L n Nu ζ ∈ dom) (h0 : 0 ∈ dom)
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) → (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    (hE : IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (AffineSignedPerm.blockSymm L r a')).finsetCongr
      (connectionPairAct (AffineSignedPerm.blockSymm (L * n * M) r a'))
      (chamberLatticeSubst (AffineSignedPerm.blockSymm (L * n * M) r a')
        (latticeSymmetrySign (n * (L * Nu)) (AffineSignedPerm.blockSymm (L * n * M) r a'))
        Ms) dom 𝓔) :
    IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (AffineSignedPerm.blockSymm 1 r a')).finsetCongr
      (connectionPairAct (AffineSignedPerm.blockSymm (L * n * M) r a'))
      (chamberLatticeSubst (AffineSignedPerm.blockSymm (L * n * M) r a')
        (latticeSymmetrySign (L * n * Nu) (AffineSignedPerm.blockSymm (L * n * M) r a')) Ms)
      dom' (chamberContraction hMN e α ν (polymerLiftSign (n * M) (L * Nc)) 𝒳 𝓔) := by
  have hε : latticeSymmetrySign (L * n * Nu) (AffineSignedPerm.blockSymm (L * n * M) r a') ∘
      LatticeGauge.Abelian.siteCast (show n * (L * Nu) = L * n * Nu by ring) =
      latticeSymmetrySign (n * (L * Nu)) (AffineSignedPerm.blockSymm (L * n * M) r a') :=
    funext fun x ↦ latticeSymmetrySign_siteCast _ _ x
  refine isLatticeCovariant_chamberContraction hMN (by nlinarith) hL hnM e α ν r a' _
    (fun x ↦ latticeSymmetrySign_mul_self _ _ x) Ms _ 𝒳 h𝒳
    (fun X hX hsz x hx x' hx' ↦ polymerLiftSign_blockSymm_mul hMN hLN hL hnM r a' (hconn X hX)
      hsz (mem_filter.1 hx).2 (mem_filter.1 hx').2) hdom h0 ?_
  rwa [hε]

open Classical in
/-- **The lattice requirement of `K_{k+1}^{x,ℂ}` on RN1's polymers** ([RN1,
prop:rg-activity-contraction]; `𝒫_k` = the wall-connected polymers, invariant under every lattice
symmetry by `connected_induce_finsetCongr_toPerm`): the instance of
`isLatticeCovariant_chamberContraction_polymerLiftSign` at `𝒳 = 𝒫_k`. -/
theorem isLatticeCovariant_chamberContraction_polymerLiftSign_connected (hMN : M * Nc = Nu)
    (hLN : 2 * (L + 2) ≤ L * Nc) (hL : Odd L) (hnM : Odd (n * M)) (e α ν : ℝ)
    (r : SignedPerm (Fin 3)) (a' : Fin 3 → ℤ) (Ms : Fin 2 → Matrix s s ℂ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ))}
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ))}
    (hdom : ∀ ζ ∈ dom', connectionScale L n Nu ζ ∈ dom) (h0 : 0 ∈ dom)
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) → (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    (hE : IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (AffineSignedPerm.blockSymm L r a')).finsetCongr
      (connectionPairAct (AffineSignedPerm.blockSymm (L * n * M) r a'))
      (chamberLatticeSubst (AffineSignedPerm.blockSymm (L * n * M) r a')
        (latticeSymmetrySign (n * (L * Nu)) (AffineSignedPerm.blockSymm (L * n * M) r a'))
        Ms) dom 𝓔) :
    IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (AffineSignedPerm.blockSymm 1 r a')).finsetCongr
      (connectionPairAct (AffineSignedPerm.blockSymm (L * n * M) r a'))
      (chamberLatticeSubst (AffineSignedPerm.blockSymm (L * n * M) r a')
        (latticeSymmetrySign (L * n * Nu) (AffineSignedPerm.blockSymm (L * n * M) r a')) Ms)
      dom' (chamberContraction hMN e α ν (polymerLiftSign (n * M) (L * Nc))
        (univ.filter fun X ↦ ((cubeWallGraph (Fin 3) (ZMod (L * Nc))).induce
          (X : Set (Fin 3 → ZMod (L * Nc)))).Connected) 𝓔) :=
  isLatticeCovariant_chamberContraction_polymerLiftSign hMN hLN hL hnM e α ν r a' Ms _
    (fun X hX ↦ (mem_filter.1 hX).2)
    (fun X ↦ by simp only [mem_filter, mem_univ, true_and, connected_induce_finsetCongr_toPerm])
    hdom h0 hE

end Contraction

end AbelianGauge.Extraction
