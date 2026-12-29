/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationField
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedSymmetry
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.BoxSignedPerm
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockGauge

/-!
# Lattice covariance of the fluctuation fields

The photon part of the lattice symmetry of the truncated fluctuation integral ([NL1,
prop:rgnl-symmetries, eq:rgnl-lattice-symmetry], QED3.tex 31a47c5 l.12249–12260; codex rs74 (8)):
for a coordinate sign change `r` and a step translation, the weakened photon field of box
coordinates satisfies `Z(g s)[σ_g z] = T_g Z(s)[z]`, where `T_g` is the oriented action on the fine
links, `σ_g` the signed permutation of the box coordinates (the basis `{e_i^y} ∪ {δ_b}` transforms
by a signed permutation, QED3.tex l.5428–5430, l.5598–5609) and `g s` the transformed weakening
parameters. MBM1 claims no covariance under permutations of the axes (`r.right = 1` throughout).

* `SignedPerm.apply_right_right_of_toMatrix_mul_eq`: the entries of a rectangular matrix that
  intertwines two signed permutation matrices transform with the signs.
* `toMatrix_mul_sliceCoordinate_mul_sliceBasis`: the photon coordinate map `C E` intertwines the
  oriented action on the unit links with the signed permutation of the basis.
* `linkParams_linkMap_blockSymm`, `weakenedDiagonal_mul_lineLandauMinimizer_linkMap_blockSymm`: the
  parameter cubes of a link move with the block symmetry, and MBM1's level-zero family `H_0(s)`
  (photon-weakened-level-zero) is covariant.
* `weakenedFluctuation_linkMap_sliceBasisSignedPerm`: the weakened field matrix
  `H(s) C E C^{1/2}(s')` is covariant at every odd level, from the covariance of `H(s)`
  (`weakenedLineMinimizer_linkMap_blockSymm`; at level zero `H_0`), of `C E` and of the root
  (`weakenedSliceCovarianceRoot_sliceBasisSignedPerm`).
* `blockSymm_fineTranslation_eq`: the minimiser and root translations of one step symmetry.
* `weakenedBasisFluctuation_linkMap_blockSymm`: rs74 (8) for coordinates related by the signed
  permutation; `weakenedBasisFluctuation_boxSignedPerm`: the same at the box map
  `boxSignedPerm` of the Gaussian box (whose law it preserves, `measurePreserving_boxSignedPerm`).
* `Localization.interpolate_finsetCongr`, `Localization.localize_finsetCongr`,
  `firstActivity_finsetCongr`, `finiteActivity_finsetCongr`: the two localizations commute with a
  relabelling of the blocks and the weakening parameters (rs74 §6), the generic part of the
  covariance of the local terms `F(Y)`.
* `Polymer.weakeningParamPerm`, `Polymer.weakeningCells_weakeningParamPerm`,
  `Polymer.filter_weakeningCells_subset_finsetCongr`,
  `Polymer.union_biUnion_weakeningCells_finsetCongr`: the weakening parameters of the first
  localization move with the polymers (the `hP₀`, `hY'` of `finiteActivity_finsetCongr`).
* `siteSpinMatrix`, `siteSpinMatrix_mul_transpose`, `siteSpinMatrix_units_mul_transpose`,
  `ExteriorAlgebra.map_pairMap_gaussianForm_one_of_mul_transpose`,
  `ExteriorAlgebra.det_pairMap_of_mul_transpose`: the lattice substitution of the fermion
  fluctuation pairs `ψ ↦ ε S⁻¹ ψ(ρ ·)`, `ψ̄ ↦ ε Sᵀ ψ̄(ρ ·)` fixes the unit Gaussian form and has
  determinant one (codex rs74 §5, (10)–(11); the premises `hh`, `hdet` of
  `map_fluctuationActivity_eq`).

## References

* [NL1] *Nonlinear renormalization step* (QED3.tex at 31a47c5), prop:rgnl-symmetries.
* MBM1 (*Maxwell block analysis*), §5 (photon-weakened-definitions, the closing paragraph).
-/

@[expose] public section

noncomputable section

open Finset Function AffineSignedPerm Matrix

namespace SignedPerm

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]

/-- **The entries of a matrix intertwining two signed permutation matrices** transform with the
signs: if `O₁ A = A O₂`, then `A (σ₁ i) (σ₂ j) = t₁ (σ₁ i) t₂ (σ₂ j) A i j` (home:
LineSliceSymmetry, after `apply_right_right_of_commute_toMatrix`, the square case `O₁ = O₂`). -/
theorem apply_right_right_of_toMatrix_mul_eq {r₁ : SignedPerm m} {r₂ : SignedPerm n}
    {A : Matrix m n R} (h : toMatrix R r₁ * A = A * toMatrix R r₂) (i : m) (j : n) :
    A (r₁.right i) (r₂.right j) =
      ((r₁.left (r₁.right i) : ℤ) : R) * ((r₂.left (r₂.right j) : ℤ) : R) * A i j := by
  have h1 := congrFun (congrFun h (r₁.right i)) j
  simp only [Matrix.mul_apply, toMatrix_apply, r₁.right.injective.eq_iff, ite_mul, zero_mul,
    mul_ite, mul_zero, sum_ite_eq', sum_ite_eq, mem_univ, ↓reduceIte] at h1
  have hu : ((r₂.left (r₂.right j) : ℤ) : R) * ((r₂.left (r₂.right j) : ℤ) : R) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  calc A (r₁.right i) (r₂.right j)
      = A (r₁.right i) (r₂.right j) * ((r₂.left (r₂.right j) : ℤ) : R) *
          ((r₂.left (r₂.right j) : ℤ) : R) := by rw [mul_assoc, hu, mul_one]
    _ = _ := by rw [← h1]; ring

end SignedPerm

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- A unit of `ℤ` squares to one in `ℂ`. -/
theorem complex_intCast_units_mul_self (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

section CoordinateMap

variable {L N : ℕ} [NeZero L] [NeZero N] {κ : Type*} [Fintype κ]

/-- **The photon coordinate map intertwines the lattice actions** (MBM1.tex:1322–1331; QED3.tex
31a47c5 l.5428–5430): for a sign change `r` (`L` odd) and signs `t` of the basis of `ker τ_0`, the
map `C E` from the basis coordinates to the unit links satisfies `O_G (C E) = (C E) Π`: `C`
commutes with `O_G` (`sliceCoordinate_mulVec_fieldAct`) and `O_G E = E Π`
(`toMatrix_mul_sliceBasis_blockSymm`). -/
theorem toMatrix_mul_sliceCoordinate_mul_sliceBasis [DecidableEq κ] (hL : Odd L) {r : SignedPerm ι}
    (hr : r.right = 1) (a : ι → ℤ) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (t : κ → ℤˣ)
    (ht : ∀ i, blockSignChange ι L r.left (b i) =
      ((t i : ℤ) : ℝ) • (b i : EuclideanSpace ℝ (BlockBond ι L))) :
    SignedPerm.toMatrix ℝ (linkSignedPerm (Pi.single · 1)
        (MulAction.toPerm (blockSymm L r a) : Equiv.Perm (ι → ZMod (L * N))) r.right
          fun i ↦ r.left (r.right i)) * (sliceCoordinate ι L N * sliceBasis N b) =
      (sliceCoordinate ι L N * sliceBasis N b) *
        SignedPerm.toMatrix ℝ (sliceBasisSignedPerm N hL hr a t) := by
  have hφf := isCubical_toPerm_blockSymm (M := L * N) L r a
  have hcen : ∀ z, (MulAction.toPerm (blockSymm L r a) : Equiv.Perm (ι → ZMod (L * N)))
      (torusBlockCenter L N z) = torusBlockCenter L N
        ((MulAction.toPerm (blockSymm 1 r a) : Equiv.Perm (ι → ZMod N)) z) :=
    fun z ↦ blockSymm_smul_torusBlockCenter r a z
  have hoff := fun n (hn : n ∈ blockOffsets L) ↦ cubicalOffset_mem_blockOffsets r (.inl hL) hn
  have hC := (SignedPerm.commute_toMatrix_iff _ (sliceCoordinate ι L N)).2 fun v ↦ by
    simpa only [fieldAct_eq_linkSignedPerm_smul] using
      sliceCoordinate_mulVec_fieldAct hL hφf hcen hoff v
  rw [← Matrix.mul_assoc, hC.eq, Matrix.mul_assoc,
    toMatrix_mul_sliceBasis_blockSymm hL hr a b t ht, Matrix.mul_assoc]

/-- **The entries of the photon coordinate map transform with the signs**:
`(C E)(G b, Π Υ) = ε(b) σ(Π Υ) (C E)(b, Υ)`, `ε(b) = r_{dir b}` the orientation sign. -/
theorem sliceCoordinate_mul_sliceBasis_linkMap (hL : Odd L) {r : SignedPerm ι}
    (hr : r.right = 1) (a : ι → ℤ) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (t : κ → ℤˣ)
    (ht : ∀ i, blockSignChange ι L r.left (b i) =
      ((t i : ℤ) : ℝ) • (b i : EuclideanSpace ℝ (BlockBond ι L)))
    (l : LatticeLink (ι → ZMod (L * N)) ι) (Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    (sliceCoordinate ι L N * sliceBasis N b)
        (linkMap (Pi.single · 1)
          (MulAction.toPerm (blockSymm L r a) : Equiv.Perm (ι → ZMod (L * N))) r.right
          (fun i ↦ r.left (r.right i)) l) ((sliceBasisSignedPerm N hL hr a t).right Υ) =
      ((r.left (r.right l.dir) : ℤ) : ℝ) *
        (((sliceBasisSignedPerm N hL hr a t).left ((sliceBasisSignedPerm N hL hr a t).right Υ) :
          ℤ) : ℝ) * (sliceCoordinate ι L N * sliceBasis N b) l Υ := by
  classical
  have h := SignedPerm.apply_right_right_of_toMatrix_mul_eq
    (toMatrix_mul_sliceCoordinate_mul_sliceBasis (N := N) hL hr a b t ht) l Υ
  have hd : (linkSignedPerm (Pi.single · 1)
      (MulAction.toPerm (blockSymm L r a) : Equiv.Perm (ι → ZMod (L * N))) r.right
        fun i ↦ r.left (r.right i)).left
      ((linkSignedPerm (Pi.single · 1)
        (MulAction.toPerm (blockSymm L r a) : Equiv.Perm (ι → ZMod (L * N))) r.right
          fun i ↦ r.left (r.right i)).right l) = r.left (r.right l.dir) := by
    simp only [linkSignedPerm, dir_linkMap, Equiv.symm_apply_apply]
  rw [hd] at h
  exact h

end CoordinateMap

section LevelZero

variable {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K]

/-- **The parameter cubes of a link move with the block symmetry** (MBM1.tex:1322–1325): on
`(ℤ/sK)^ι` the cubical link map of `G = blockSymm s r a` maps the parameter cubes containing both
end points of `b` onto those of `G b`, relabelled by `g = blockSymm 1 r a`
(`inParamCube_blockSymm_smul_iff`, `eq_or_eq_linkMap_iff`): `P(G b) = g P(b)`. -/
theorem linkParams_linkMap_blockSymm {s T : ℕ} (hT : s * K = T) (r : SignedPerm ι)
    (a : ι → ℤ) (b : LatticeLink (ι → ZMod T) ι) :
    linkParams s K (linkMap (fun i ↦ Pi.single i 1)
        (MulAction.toPerm (blockSymm s r a) : Equiv.Perm (ι → ZMod T)) r.right
        (fun i ↦ r.left (r.right i)) b) =
      (linkParams s K b).image (blockSymm 1 r a • ·) := by
  have hφ : ∀ (x : ι → ZMod T) i,
      (MulAction.toPerm (blockSymm s r a) : Equiv.Perm (ι → ZMod T)) (x + Pi.single i 1) =
        (MulAction.toPerm (blockSymm s r a) : Equiv.Perm (ι → ZMod T)) x +
          (r.left (r.right i) : ℤ) • Pi.single (r.right i) 1 :=
    fun x i ↦ by
      simpa only [MulAction.toPerm_apply, blockSymm_right] using
        AffineSignedPerm.smul_add_single (blockSymm s r a) x i
  have hl := eq_or_eq_linkMap_iff (e := fun i ↦ (Pi.single i 1 : ι → ZMod T)) hφ b
  have hset : ∀ P : (ι → ZMod T) → Prop,
      (P (linkMap (fun i ↦ Pi.single i 1)
          (MulAction.toPerm (blockSymm s r a) : Equiv.Perm (ι → ZMod T)) r.right
          (fun i ↦ r.left (r.right i)) b).site ∧
        P ((linkMap (fun i ↦ Pi.single i 1)
          (MulAction.toPerm (blockSymm s r a) : Equiv.Perm (ι → ZMod T)) r.right
          (fun i ↦ r.left (r.right i)) b).site + Pi.single (linkMap (fun i ↦ Pi.single i 1)
            (MulAction.toPerm (blockSymm s r a) : Equiv.Perm (ι → ZMod T)) r.right
            (fun i ↦ r.left (r.right i)) b).dir 1)) ↔
        P (blockSymm s r a • b.site) ∧ P (blockSymm s r a • (b.site + Pi.single b.dir 1)) := by
    intro P
    have h1 := (hl _).1 (Or.inl rfl)
    have h2 := (hl _).1 (Or.inr rfl)
    have h3 := (hl (blockSymm s r a • b.site)).2 (Or.inl rfl)
    have h4 := (hl (blockSymm s r a • (b.site + Pi.single b.dir 1))).2 (Or.inr rfl)
    simp only [MulAction.toPerm_apply] at h1 h2 h3 h4
    constructor
    · rintro ⟨hp1, hp2⟩
      refine ⟨?_, ?_⟩
      · rcases h3 with h | h <;> rw [h] <;> assumption
      · rcases h4 with h | h <;> rw [h] <;> assumption
    · rintro ⟨hp1, hp2⟩
      refine ⟨?_, ?_⟩
      · rcases h1 with h | h <;> rw [h] <;> assumption
      · rcases h2 with h | h <;> rw [h] <;> assumption
  ext c
  obtain ⟨c', rfl⟩ : ∃ c', blockSymm 1 r a • c' = c :=
    ⟨(blockSymm 1 r a)⁻¹ • c, smul_inv_smul _ _⟩
  simp only [linkParams, mem_filter, mem_univ, true_and, mem_image]
  refine (hset fun x ↦ InParamCube s (blockSymm 1 r a • c') x).trans ?_
  simp only [inParamCube_blockSymm_smul_iff hT]
  constructor
  · exact fun h ↦ ⟨c', h, rfl⟩
  · rintro ⟨c'', hc'', he⟩
    rwa [MulAction.injective (blockSymm 1 r a) he] at hc''

/-- **The level-zero weakened family is covariant** (MBM1 (photon-weakened-level-zero) with
MBM1.tex:1322–1331): the diagonal family `H_0(s) = δ_{b b'} ∏_{a ∋ b} s_a` after the minimiser
`H_n` of side `n` (the relabelling at `n = 1`, `lineLandauMinimizer_one_one`), on an odd torus,
satisfies `H_0(s)(G b, g' b') = ε(b) ε(b') H_0(s ∘ g)(b, b')`, `G = blockSymm (n M) r a` on the fine
links, `g' = blockSymm 1 r a'`, `a' = M a + c₀ - r c₀`, `c₀ = ⌊M/2⌋`, on the coarse links, `g`
on the parameters (`linkParams_linkMap_blockSymm`, `lineLandauMinimizer_single_linkMap_blockSymm`).
-/
theorem weakenedDiagonal_mul_lineLandauMinimizer_linkMap_blockSymm (hN : M * K = N) (hn : Odd n)
    (hM : Odd M) (r : SignedPerm ι) (a : ι → ℤ) (s : (ι → ZMod K) → ℂ)
    (b : LatticeLink (ι → ZMod (n * N)) ι) (b' : LatticeLink (ι → ZMod N) ι) :
    (weakenedDiagonal (N := n * N) (n * M) K s * (LinearMap.toMatrix' (lineLandauMinimizer n N 1) :
        Matrix (LatticeLink (ι → ZMod (n * N)) ι) (LatticeLink (ι → ZMod N) ι) ℝ).map
          ((↑) : ℝ → ℂ) : Matrix (LatticeLink (ι → ZMod (n * N)) ι) (LatticeLink (ι → ZMod N) ι) ℂ)
        (linkMap (fun i ↦ Pi.single i 1)
          (MulAction.toPerm (blockSymm (n * M) r a) : Equiv.Perm (ι → ZMod (n * N))) r.right
          (fun i ↦ r.left (r.right i)) b)
        (linkMap (fun i ↦ Pi.single i 1)
          (MulAction.toPerm (blockSymm 1 r ((M : ℤ) • a + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
            r • fun _ ↦ ((M / 2 : ℕ) : ℤ))) : Equiv.Perm (ι → ZMod N)) r.right
          (fun i ↦ r.left (r.right i)) b') =
      ((r.left (r.right b.dir) : ℤ) : ℂ) * ((r.left (r.right b'.dir) : ℤ) : ℂ) *
        (weakenedDiagonal (N := n * N) (n * M) K (fun x ↦ s (blockSymm 1 r a • x)) *
          (LinearMap.toMatrix' (lineLandauMinimizer n N 1) :
            Matrix (LatticeLink (ι → ZMod (n * N)) ι) (LatticeLink (ι → ZMod N) ι) ℝ).map
              ((↑) : ℝ → ℂ) :
          Matrix (LatticeLink (ι → ZMod (n * N)) ι) (LatticeLink (ι → ZMod N) ι) ℂ) b b' := by
  have hG : blockSymm (n * M) r a = blockSymm (n ^ 1) r ((M : ℤ) • a +
      (fun _ ↦ ((M / 2 : ℕ) : ℤ)) - r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) := by
    rw [pow_one, mul_comm, blockSymm_mul_eq hn hM]
  have hH : (LinearMap.toMatrix' (lineLandauMinimizer n N 1) :
      Matrix (LatticeLink (ι → ZMod (n * N)) ι) (LatticeLink (ι → ZMod N) ι) ℝ)
      (linkMap (fun i ↦ Pi.single i 1)
        (MulAction.toPerm (blockSymm (n * M) r a) : Equiv.Perm (ι → ZMod (n * N))) r.right
        (fun i ↦ r.left (r.right i)) b)
      (linkMap (fun i ↦ Pi.single i 1)
        (MulAction.toPerm (blockSymm 1 r ((M : ℤ) • a + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
          r • fun _ ↦ ((M / 2 : ℕ) : ℤ))) : Equiv.Perm (ι → ZMod N)) r.right
        (fun i ↦ r.left (r.right i)) b') =
      ((r.left (r.right b.dir) : ℤ) : ℝ) * ((r.left (r.right b'.dir) : ℤ) : ℝ) *
        (LinearMap.toMatrix' (lineLandauMinimizer n N 1) :
          Matrix (LatticeLink (ι → ZMod (n * N)) ι) (LatticeLink (ι → ZMod N) ι) ℝ) b b' := by
    rw [hG]
    exact lineLandauMinimizer_single_linkMap_blockSymm hn r _ 1 b b'
  have hP : ∏ c ∈ linkParams (n * M) K (linkMap (fun i ↦ Pi.single i 1)
      (MulAction.toPerm (blockSymm (n * M) r a) : Equiv.Perm (ι → ZMod (n * N))) r.right
      (fun i ↦ r.left (r.right i)) b), s c =
      ∏ c ∈ linkParams (n * M) K b, s (blockSymm 1 r a • c) := by
    rw [linkParams_linkMap_blockSymm (by rw [mul_assoc, hN]) r a b,
      prod_image fun x _ y _ h ↦ MulAction.injective (blockSymm 1 r a) h]
  rw [weakenedDiagonal, weakenedDiagonal, Matrix.diagonal_mul, Matrix.diagonal_mul,
    Matrix.map_apply, Matrix.map_apply, hH, hP]
  push_cast
  ring

end LevelZero

section WeakenedField

variable {n L N M K M' K' : ℕ} [NeZero n] [NeZero L] [NeZero N] [NeZero K] [NeZero K']
  {κ : Type*} [Fintype κ]

/-- **The weakened photon field matrix is covariant** (MBM1.tex:1322–1331 for `H(s)`, `C E` and
`C^{1/2}(s')`; codex rs74 (8) as a matrix identity): for a sign change `r`, a translation `a_R` of
the root cubes (side `L M'`) and a translation `a_H` of the minimiser cubes (side `M`) with the
same affine map of the unit torus (`hG`), on odd tori, at every odd level `n`,
`𝒵(s, s')(G l, Π Υ) = ε(l) σ(Π Υ) 𝒵(s ∘ g_H, s' ∘ g_R)(l, Υ)`: `G` the fine symmetry, `Π` the
signed permutation of the basis (`sliceBasisSignedPerm`, signs `σ`), `ε(l) = r_{dir l}`. At level
zero, `n = 1`, the weakened family is the diagonal `H_0` (MBM1 (photon-weakened-level-zero),
`weakenedDiagonal_mul_lineLandauMinimizer_linkMap_blockSymm`); otherwise the weakened minimiser
(`weakenedLineMinimizer_linkMap_blockSymm`). -/
theorem weakenedFluctuation_linkMap_sliceBasisSignedPerm (hN : M * K = L * N)
    (hN' : M' * K' = N) (hn : Odd n) (hL : Odd L) (hM : Odd M) (hK : Odd K)
    (hM' : Odd M') (hK' : Odd K') {r : SignedPerm ι} (hr : r.right = 1) (aH aR : ι → ℤ)
    (hG : blockSymm M r aH = blockSymm (M' * L) r aR) (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (t : κ → ℤˣ)
    (ht : ∀ i, blockSignChange ι L r.left (b i) =
      ((t i : ℤ) : ℝ) • (b i : EuclideanSpace ℝ (BlockBond ι L)))
    (s : (ι → ZMod K) → ℂ) (s' : (ι → ZMod K') → ℂ) (l : LatticeLink (ι → ZMod (n * (L * N))) ι)
    (Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    weakenedFluctuation n L M K M' K' k b s s'
        (linkMap (fun i ↦ Pi.single i 1)
          (MulAction.toPerm (blockSymm (n * M) r aH) : Equiv.Perm (ι → ZMod (n * (L * N))))
          r.right (fun i ↦ r.left (r.right i)) l)
        ((sliceBasisSignedPerm N hL hr ((M' : ℤ) • aR + (fun _ ↦ ((M' / 2 : ℕ) : ℤ)) -
          r • fun _ ↦ ((M' / 2 : ℕ) : ℤ)) t).right Υ) =
      ((r.left (r.right l.dir) : ℤ) : ℂ) *
        (((sliceBasisSignedPerm N hL hr ((M' : ℤ) • aR + (fun _ ↦ ((M' / 2 : ℕ) : ℤ)) -
          r • fun _ ↦ ((M' / 2 : ℕ) : ℤ)) t).left
            ((sliceBasisSignedPerm N hL hr ((M' : ℤ) • aR + (fun _ ↦ ((M' / 2 : ℕ) : ℤ)) -
              r • fun _ ↦ ((M' / 2 : ℕ) : ℤ)) t).right Υ) : ℤ) : ℂ) *
        weakenedFluctuation n L M K M' K' k b (fun x ↦ s (blockSymm 1 r aH • x))
          (fun x ↦ s' (blockSymm 1 r aR • x)) l Υ := by
  classical
  set aB : ι → ℤ := (M' : ℤ) • aR + (fun _ ↦ ((M' / 2 : ℕ) : ℤ)) - r • fun _ ↦ ((M' / 2 : ℕ) : ℤ)
    with haB
  set P := sliceBasisSignedPerm N hL hr aB t with hP
  set Gu := linkMap (fun i ↦ Pi.single i 1)
    (MulAction.toPerm (blockSymm L r aB) : Equiv.Perm (ι → ZMod (L * N))) r.right
    (fun i ↦ r.left (r.right i)) with hGu
  set H := (if n = 1 then weakenedDiagonal (N := n * (L * N)) (n * M) K s *
      (LinearMap.toMatrix' (lineLandauMinimizer n (L * N) 1) : Matrix
        (LatticeLink (ι → ZMod (n * (L * N))) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℝ).map
        ((↑) : ℝ → ℂ)
    else weakenedLineMinimizer (N := L * N) n M K s) with hH
  set H' := (if n = 1 then
      weakenedDiagonal (N := n * (L * N)) (n * M) K (fun x ↦ s (blockSymm 1 r aH • x)) *
      (LinearMap.toMatrix' (lineLandauMinimizer n (L * N) 1) : Matrix
        (LatticeLink (ι → ZMod (n * (L * N))) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℝ).map
        ((↑) : ℝ → ℂ)
    else weakenedLineMinimizer (N := L * N) n M K (fun x ↦ s (blockSymm 1 r aH • x))) with hH'
  set CE := sliceCoordinate ι L N * sliceBasis N b with hCE
  set R := weakenedSliceCovarianceRoot (N := N) L M' K' k b s' with hR
  set R' := weakenedSliceCovarianceRoot (N := N) L M' K' k b (fun x ↦ s' (blockSymm 1 r aR • x))
    with hR'
  have hGc : blockSymm 1 r ((M : ℤ) • aH + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
      r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) = blockSymm L r aB := by
    rw [blockSymm_one_fineTranslation, hG, haB, blockSymm_mul_eq hL hM']
  have hHe : ∀ b', H (linkMap (fun i ↦ Pi.single i 1)
      (MulAction.toPerm (blockSymm (n * M) r aH) : Equiv.Perm (ι → ZMod (n * (L * N))))
      r.right (fun i ↦ r.left (r.right i)) l) (Gu b') =
      ((r.left (r.right l.dir) : ℤ) : ℂ) * ((r.left (r.right b'.dir) : ℤ) : ℂ) * H' l b' := by
    intro b'
    by_cases hn1 : n = 1
    · rw [hH, hH', ite_eq_left hn1, ite_eq_left hn1]
      have h := weakenedDiagonal_mul_lineLandauMinimizer_linkMap_blockSymm hN hn hM r aH s l b'
      rw [hGc] at h
      exact h
    · rw [hH, hH', ite_eq_right hn1, ite_eq_right hn1]
      have h := weakenedLineMinimizer_linkMap_blockSymm hN hn hM hK r hr aH s l b'
      rw [hGc] at h
      exact h
  have hCEe : ∀ b' Υ', CE (Gu b') (P.right Υ') =
      ((r.left (r.right b'.dir) : ℤ) : ℝ) * ((P.left (P.right Υ') : ℤ) : ℝ) * CE b' Υ' :=
    fun b' Υ' ↦ sliceCoordinate_mul_sliceBasis_linkMap hL hr aB b t ht b' Υ'
  have hRe : ∀ Υ' Υ'', R (P.right Υ') (P.right Υ'') =
      ((P.left (P.right Υ') : ℤ) : ℂ) * ((P.left (P.right Υ'') : ℤ) : ℂ) * R' Υ' Υ'' :=
    fun Υ' Υ'' ↦ weakenedSliceCovarianceRoot_sliceBasisSignedPerm hN' hL hM' hK' hr aR k b t ht s'
      Υ' Υ''
  set Gf := linkMap (fun i ↦ Pi.single i 1)
    (MulAction.toPerm (blockSymm (n * M) r aH) : Equiv.Perm (ι → ZMod (n * (L * N))))
    r.right (fun i ↦ r.left (r.right i)) with hGf
  simp only [weakenedFluctuation]
  rw [← hH, ← hH', ← hCE, ← hR, ← hR']
  have hHC : ∀ j, (H * CE.map ((↑) : ℝ → ℂ)) (Gf l) (P.right j) =
      ((r.left (r.right l.dir) : ℤ) : ℂ) * ((P.left (P.right j) : ℤ) : ℂ) *
        (H' * CE.map ((↑) : ℝ → ℂ)) l j := by
    intro j
    conv_lhs => rw [Matrix.mul_apply, ← Equiv.sum_comp Gu]
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [Matrix.map_apply, Matrix.map_apply, hHe, hCEe]
    push_cast
    have hu := complex_intCast_units_mul_self (r.left (r.right b'.dir))
    linear_combination (((r.left (r.right l.dir) : ℤ) : ℂ) * ((P.left (P.right j) : ℤ) : ℂ) *
      H' l b' * (CE b' j : ℂ)) * hu
  conv_lhs => rw [Matrix.mul_apply, ← Equiv.sum_comp P.right]
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hHC, hRe]
  have hu := complex_intCast_units_mul_self (P.left (P.right j))
  linear_combination (((r.left (r.right l.dir) : ℤ) : ℂ) * ((P.left (P.right Υ) : ℤ) : ℂ) *
    (H' * CE.map ((↑) : ℝ → ℂ)) l j * R' j Υ) * hu

end WeakenedField

section BasisField

variable {n L N M K M' K' : ℕ} [NeZero n] [NeZero L] [NeZero N] [NeZero K] [NeZero K']
  {κ : Type*} [Fintype κ]

omit [Fintype ι] [LinearOrder ι] [NeZero L] in
/-- **The two cube translations of a step symmetry** (the witness of `hG` in
`weakenedFluctuation_linkMap_sliceBasisSignedPerm`): for odd `M`, `L`, the translation `a_R` of
the cubes of side `L M` and `a_H = L a_R + c₀ - r c₀`, `c₀ = ⌊L/2⌋`, of the cubes of side `M` give
the same affine map (`AffineSignedPerm.blockSymm_mul_eq`). -/
theorem blockSymm_fineTranslation_eq (hM : Odd M) (hL : Odd L) (r : SignedPerm ι)
    (aR : ι → ℤ) :
    blockSymm M r ((L : ℤ) • aR + (fun _ ↦ ((L / 2 : ℕ) : ℤ)) - r • fun _ ↦ ((L / 2 : ℕ) : ℤ)) =
      blockSymm (M * L) r aR := by
  rw [mul_comm M L, blockSymm_mul_eq hM hL]

/-- **The weakened photon fluctuation is lattice covariant** (codex rs74 (8), the photon part of
[NL1, eq:rgnl-lattice-symmetry], QED3.tex 31a47c5 l.12249–12260; MBM1.tex:1322–1331): under the
hypotheses of `weakenedFluctuation_linkMap_sliceBasisSignedPerm`, if the box coordinates are
related by the signed permutation of the basis, `z'(Π Υ) = σ(Π Υ) z(Υ)`, then
`Z(σ'; z')(G l) = ε(l) Z(σ' ∘ g; z)(l)`, `g` acting on the minimiser parameters by `g_H` and on the
root parameters by `g_R`: `Z(g s)[σ_g z] = T_g Z(s)[z]` with `s = σ' ∘ g`. -/
theorem weakenedBasisFluctuation_linkMap_blockSymm (hN : M * K = L * N) (hN' : M' * K' = N)
    (hn : Odd n) (hL : Odd L) (hM : Odd M) (hK : Odd K) (hM' : Odd M')
    (hK' : Odd K') {r : SignedPerm ι} (hr : r.right = 1) (aH aR : ι → ℤ)
    (hG : blockSymm M r aH = blockSymm (M' * L) r aR) (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (t : κ → ℤˣ)
    (ht : ∀ i, blockSignChange ι L r.left (b i) =
      ((t i : ℤ) : ℝ) • (b i : EuclideanSpace ℝ (BlockBond ι L)))
    (z z' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℝ)
    (hz : ∀ Υ, z' ((sliceBasisSignedPerm N hL hr ((M' : ℤ) • aR + (fun _ ↦ ((M' / 2 : ℕ) : ℤ)) -
        r • fun _ ↦ ((M' / 2 : ℕ) : ℤ)) t).right Υ) =
      (((sliceBasisSignedPerm N hL hr ((M' : ℤ) • aR + (fun _ ↦ ((M' / 2 : ℕ) : ℤ)) -
        r • fun _ ↦ ((M' / 2 : ℕ) : ℤ)) t).left
          ((sliceBasisSignedPerm N hL hr ((M' : ℤ) • aR + (fun _ ↦ ((M' / 2 : ℕ) : ℤ)) -
            r • fun _ ↦ ((M' / 2 : ℕ) : ℤ)) t).right Υ) : ℤ) : ℝ) * z Υ)
    (σ' : (ι → ZMod K) ⊕ (ι → ZMod K') → ℂ) (l : LatticeLink (ι → ZMod (n * (L * N))) ι) :
    weakenedBasisFluctuation n L M K M' K' k b z' σ'
        (linkMap (fun i ↦ Pi.single i 1)
          (MulAction.toPerm (blockSymm (n * M) r aH) : Equiv.Perm (ι → ZMod (n * (L * N))))
          r.right (fun i ↦ r.left (r.right i)) l) =
      ((r.left (r.right l.dir) : ℤ) : ℂ) *
        weakenedBasisFluctuation n L M K M' K' k b z
          (fun c ↦ σ' (Sum.map (blockSymm 1 r aH • ·) (blockSymm 1 r aR • ·) c)) l := by
  set P := sliceBasisSignedPerm N hL hr ((M' : ℤ) • aR + (fun _ ↦ ((M' / 2 : ℕ) : ℤ)) -
    r • fun _ ↦ ((M' / 2 : ℕ) : ℤ)) t with hP
  simp only [weakenedBasisFluctuation, Matrix.mulVec, dotProduct, Sum.map_inl, Sum.map_inr]
  conv_lhs => rw [← Equiv.sum_comp P.right]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [weakenedFluctuation_linkMap_sliceBasisSignedPerm hN hN' hn hL hM hK hM' hK' hr aH aR hG
    k b t ht, hz, ← hP]
  simp only [Complex.ofReal_mul, Complex.ofReal_intCast]
  have hu := complex_intCast_units_mul_self (P.left (P.right j))
  linear_combination (((r.left (r.right l.dir) : ℤ) : ℂ) *
    weakenedFluctuation n L M K M' K' k b (fun x ↦ σ' (Sum.inl (blockSymm 1 r aH • x)))
      (fun x ↦ σ' (Sum.inr (blockSymm 1 r aR • x))) l j * (z j : ℂ)) * hu

/-- **The weakened photon fluctuation at the box map** (codex rs74 (2), (8)): for box coordinates
`z ∈ ∏ [-p₀, p₀]` and the signed permutation `σ_g = boxSignedPerm` of the box by the basis
permutation `Π` and its signs (a homeomorphism preserving the Gaussian box law,
`measurePreserving_boxSignedPerm`), `Z(σ'; σ_g z)(G l) = ε(l) Z(σ' ∘ g; z)(l)`. -/
theorem weakenedBasisFluctuation_boxSignedPerm (hN : M * K = L * N) (hN' : M' * K' = N)
    (hn : Odd n) (hL : Odd L) (hM : Odd M) (hK : Odd K) (hM' : Odd M')
    (hK' : Odd K') {r : SignedPerm ι} (hr : r.right = 1) (aH aR : ι → ℤ)
    (hG : blockSymm M r aH = blockSymm (M' * L) r aR) (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (t : κ → ℤˣ)
    (ht : ∀ i, blockSignChange ι L r.left (b i) =
      ((t i : ℤ) : ℝ) • (b i : EuclideanSpace ℝ (BlockBond ι L))) (p₀ : ℝ)
    (z : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → Set.Icc (-p₀) p₀)
    (σ' : (ι → ZMod K) ⊕ (ι → ZMod K') → ℂ) (l : LatticeLink (ι → ZMod (n * (L * N))) ι) :
    weakenedBasisFluctuation n L M K M' K' k b (fun Υ ↦ (ProbabilityTheory.boxSignedPerm
        (sliceBasisSignedPerm N hL hr ((M' : ℤ) • aR + (fun _ ↦ ((M' / 2 : ℕ) : ℤ)) -
          r • fun _ ↦ ((M' / 2 : ℕ) : ℤ)) t).right
        (fun Υ' ↦ (sliceBasisSignedPerm N hL hr ((M' : ℤ) • aR + (fun _ ↦ ((M' / 2 : ℕ) : ℤ)) -
          r • fun _ ↦ ((M' / 2 : ℕ) : ℤ)) t).left
            ((sliceBasisSignedPerm N hL hr ((M' : ℤ) • aR + (fun _ ↦ ((M' / 2 : ℕ) : ℤ)) -
              r • fun _ ↦ ((M' / 2 : ℕ) : ℤ)) t).right Υ')) p₀ z Υ : ℝ)) σ'
        (linkMap (fun i ↦ Pi.single i 1)
          (MulAction.toPerm (blockSymm (n * M) r aH) : Equiv.Perm (ι → ZMod (n * (L * N))))
          r.right (fun i ↦ r.left (r.right i)) l) =
      ((r.left (r.right l.dir) : ℤ) : ℂ) *
        weakenedBasisFluctuation n L M K M' K' k b (fun Υ ↦ (z Υ : ℝ))
          (fun c ↦ σ' (Sum.map (blockSymm 1 r aH • ·) (blockSymm 1 r aR • ·) c)) l :=
  weakenedBasisFluctuation_linkMap_blockSymm hN hN' hn hL hM hK hM' hK' hr aH aR hG k b t ht
    _ _ (fun Υ ↦ ProbabilityTheory.coe_boxSignedPerm_apply _ _ p₀ z Υ) σ' l

end BasisField

end LatticeGauge.Abelian

namespace ExteriorAlgebra

section ContragredientPair

open Matrix

variable {R κ : Type*} [CommRing R] [Fintype κ] [LinearOrder κ]

/-- **A pair substitution with `Q Pᵀ = 1` fixes the unit Gaussian form** `-⟨ψ̄, ψ⟩` (home:
BlockGauge): `map_pairMap_gaussianForm` at `D = 1`. -/
theorem map_pairMap_gaussianForm_one_of_mul_transpose {P Q : Matrix κ κ R} (h : Q * Pᵀ = 1) :
    map (pairMap P Q) (gaussianForm 1) = gaussianForm (1 : Matrix κ κ R) := by
  rw [map_pairMap_gaussianForm, Matrix.mul_one, h]

/-- **A pair substitution with `Q Pᵀ = 1` has determinant one** (home: BlockGauge, as a
corollary of `det_pairMap`): `det P · det Q = det (Q Pᵀ) = 1` (`det_comp_basisFun_pairMap`). -/
theorem det_pairMap_of_mul_transpose {P Q : Matrix κ κ R} (h : Q * Pᵀ = 1) :
    LinearMap.det (pairMap P Q) = 1 := by
  have h' := Module.Basis.det_comp (Pi.basisFun R (κ ×ₗ Fin 2)) (pairMap P Q)
    (Pi.basisFun R (κ ×ₗ Fin 2))
  rw [Module.Basis.det_self, mul_one, det_comp_basisFun_pairMap] at h'
  rw [← h', mul_comm, ← Matrix.det_transpose P, ← Matrix.det_mul, h, Matrix.det_one]

end ContragredientPair

end ExteriorAlgebra

namespace AbelianGauge

open Matrix ExteriorAlgebra

section SiteSpinPair

variable {V s : Type*} [Fintype V] [DecidableEq V] [Fintype s] [DecidableEq s]

/-- **The matrix of a site–spin substitution** of the generators `ψ(v, β)`: column `(v, β)` is
`ε_v ∑_γ M_{β γ} e_{(ρ v, γ)}`, so that `pairMap (siteSpinMatrix ρ ε M) Q` sends
`ψ(v, β) ↦ ε_v ∑_γ M_{β γ} ψ(ρ v, γ)` (`pairMap_single_zero`), the substitution of the site–spin
form in `map_diagBilin_siteSpin`. -/
def siteSpinMatrix (ρ : V ≃ V) (ε : V → ℂ) (M : Matrix s s ℂ) : Matrix (V × s) (V × s) ℂ :=
  fun y x ↦ if y.1 = ρ x.1 then ε x.1 * M x.2 y.2 else 0

/-- **Contragredient site–spin substitutions**: for signs with `ε₁ ε₀ = 1` and spin matrices with
`M₁ᵀ M₀ = 1`, `Q Pᵀ = 1` for `P = siteSpinMatrix ρ ε₀ M₀`, `Q = siteSpinMatrix ρ ε₁ M₁`. At
RN1's `a_{g̃}⁻¹` (`M₀ = S⁻¹`, `M₁ = Sᵀ`, antiperiodic signs with `ε² = 1`,
`siteSpinMatrix_units_mul_transpose`) these are the premises of
`map_pairMap_gaussianForm_one_of_mul_transpose` and `det_pairMap_of_mul_transpose`: the lattice
substitution of the fermion fluctuation pairs fixes the unit Gaussian form and has determinant
one (codex rs74 (10)–(11)). -/
theorem siteSpinMatrix_mul_transpose (ρ : V ≃ V) {ε₀ ε₁ : V → ℂ} {M₀ M₁ : Matrix s s ℂ}
    (hε : ∀ v, ε₁ v * ε₀ v = 1) (hM : M₁ᵀ * M₀ = 1) :
    siteSpinMatrix ρ ε₁ M₁ * (siteSpinMatrix ρ ε₀ M₀)ᵀ = 1 := by
  ext ⟨y, γ⟩ ⟨y', γ'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single (ρ.symm y) fun x hx ↦ ?_]
  · simp only [Matrix.transpose_apply, siteSpinMatrix, Equiv.apply_symm_apply, ↓reduceIte]
    by_cases hyy : y' = y
    · subst hyy
      simp only [↓reduceIte, Matrix.one_apply, Prod.mk.injEq, true_and]
      have h1 := congrFun (congrFun hM γ) γ'
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      linear_combination (M₁ β γ * M₀ β γ') * hε (ρ.symm y')
    · simp only [hyy, Ne.symm hyy, ↓reduceIte, mul_zero, Finset.sum_const_zero, Matrix.one_apply,
        Prod.mk.injEq, false_and]
  · refine Finset.sum_eq_zero fun β _ ↦ ?_
    have : ¬ y = ρ x := fun h ↦ hx (by rw [h, Equiv.symm_apply_apply])
    simp only [Matrix.transpose_apply, siteSpinMatrix, this, ↓reduceIte, zero_mul]

/-- **RN1's lattice substitution of the fluctuation pairs is contragredient** (codex rs74 §5):
for a site permutation `ρ`, signs with `ε² = 1` (the antiperiodic `latticeSymmetrySign`,
`latticeSymmetrySign_mul_self`) and a spin matrix `S`, the substitution
`ψ ↦ ε S⁻¹ ψ(ρ ·)`, `ψ̄ ↦ ε Sᵀ ψ̄(ρ ·)` (RN1's `a_{g̃}⁻¹`, the spin matrices `![S⁻¹, Sᵀ]` of
`chamberActivitySpace`) has `Q Pᵀ = 1`. -/
theorem siteSpinMatrix_units_mul_transpose (ρ : V ≃ V) {ε : V → ℂ} (hε : ∀ v, ε v * ε v = 1)
    (S : (Matrix s s ℂ)ˣ) :
    siteSpinMatrix ρ ε (S : Matrix s s ℂ)ᵀ *
        (siteSpinMatrix ρ ε ((S⁻¹ : (Matrix s s ℂ)ˣ) : Matrix s s ℂ))ᵀ = 1 :=
  siteSpinMatrix_mul_transpose ρ hε (by rw [Matrix.transpose_transpose, Units.mul_inv])

end SiteSpinPair

end AbelianGauge

namespace Localization

variable {B ι E F : Type*} [DecidableEq B] [Fintype ι] [DecidableEq ι] [AddCommGroup E]
  [AddCommGroup F]

omit [Fintype ι] in
/-- **The interpolated terms under a relabelling of the parameters** (home: Localize, after
`map_interpolate`): `T_{ψ P} G (1_{ψ P₀}) = T_P (G ∘ (· ∘ ψ⁻¹)) (1_{P₀})`. -/
theorem interpolate_finsetCongr (ψ : ι ≃ ι) (P₀ P : Finset ι) (G : (ι → ℂ) → E) :
    interpolate (ψ.finsetCongr P₀) (ψ.finsetCongr P) G =
      interpolate P₀ P fun t ↦ G (t ∘ ψ.symm) := by
  simp only [interpolate, mixedFwdDiff]
  refine (Finset.sum_equiv ψ.finsetCongr (fun v ↦ ?_) (fun v _ ↦ ?_)).symm
  · rw [mem_powerset, mem_powerset, Equiv.finsetCongr_apply, Equiv.finsetCongr_apply,
      Finset.map_subset_map]
  · rw [Equiv.finsetCongr_apply, Equiv.finsetCongr_apply, Equiv.finsetCongr_apply,
      ← Finset.map_sdiff, Finset.card_map]
    congr 2
    funext p
    simp only [Pi.add_apply, Finset.sum_apply, Function.comp_apply, vertex, Finset.mem_map_equiv,
      Finset.sum_map, Equiv.coe_toEmbedding, Pi.single_apply, Equiv.symm_apply_eq]

/-- **The localization under a relabelling of the blocks and the parameters** (home: Localize,
after `map_localize`; [NL1, eq:rgnl-localization], codex rs74 §6: "the bijections `Q ↦ g Q`,
`P ↦ g P` preserve cardinality, `P₀(g X) = g P₀(X)`, `Y'(g X, g P) = g Y'(X, P)`"): if the polymer
family is invariant under `φ`, the parameter sets and the reached block sets move with `φ` and
`ψ`, and `G'(φ X; t) = f (G(X; t ∘ ψ))` for an additive `f`, then
`Loc G' (φ Y) = f (Loc G (Y))`. -/
theorem localize_finsetCongr (φ : B ≃ B) (ψ : ι ≃ ι) {𝒳 : Finset (Finset B)}
    {P₀ : Finset B → Finset ι} {Y' : Finset B → Finset ι → Finset B}
    (h𝒳 : ∀ X, φ.finsetCongr X ∈ 𝒳 ↔ X ∈ 𝒳)
    (hP₀ : ∀ X, P₀ (φ.finsetCongr X) = ψ.finsetCongr (P₀ X))
    (hY' : ∀ X P, Y' (φ.finsetCongr X) (ψ.finsetCongr P) = φ.finsetCongr (Y' X P))
    (f : E →+ F) {G : Finset B → (ι → ℂ) → E} {G' : Finset B → (ι → ℂ) → F}
    (hG : ∀ X t, G' (φ.finsetCongr X) t = f (G X (t ∘ ψ))) (Y : Finset B) :
    localize 𝒳 P₀ Y' G' (φ.finsetCongr Y) = f (localize 𝒳 P₀ Y' G Y) := by
  rw [map_localize]
  simp only [localize]
  refine (Finset.sum_equiv φ.finsetCongr (fun X ↦ (h𝒳 X).symm) (fun X _ ↦ ?_)).symm
  rw [hP₀]
  refine Finset.sum_equiv ψ.finsetCongr (fun P ↦ ?_) (fun P _ ↦ ?_)
  · rw [mem_filter, mem_filter, mem_powerset, mem_powerset, hY', Equiv.apply_eq_iff_eq]
    refine and_congr_left' ?_
    have h : univ \ ψ.finsetCongr (P₀ X) = ψ.finsetCongr (univ \ P₀ X) := by
      rw [Equiv.finsetCongr_apply, Equiv.finsetCongr_apply, Finset.map_sdiff,
        Finset.map_univ_equiv]
    rw [h, Equiv.finsetCongr_apply, Equiv.finsetCongr_apply, Finset.map_subset_map]
  · rw [interpolate_finsetCongr]
    congr 1
    funext t
    rw [hG, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

end Localization

namespace AbelianGauge

section FiniteActivityRelabel

open Localization

variable {B ι ι₂ T E E' : Type*} [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype ι₂]
  [DecidableEq ι₂] [Fintype T] [AddCommGroup E] [Module ℂ E] [AddCommGroup E']
  [Module ℂ E']

/-- **The first activity under a relabelling** (home: FiniteActivity, after `map_firstActivity`):
`E_{≤3}'(φ Y) = a E_{≤3}(Y)` when the families, the substitutions and the localization data are
covariant (`localize_finsetCongr`). -/
theorem firstActivity_finsetCongr (φ : B ≃ B) (ψ : ι ≃ ι) {𝒳 : Finset (Finset B)}
    {P₀ : Finset B → Finset ι} {Y' : Finset B → Finset ι → Finset B}
    (h𝒳 : ∀ X, φ.finsetCongr X ∈ 𝒳 ↔ X ∈ 𝒳)
    (hP₀ : ∀ X, P₀ (φ.finsetCongr X) = ψ.finsetCongr (P₀ X))
    (hY' : ∀ X P, Y' (φ.finsetCongr X) (ψ.finsetCongr P) = φ.finsetCongr (Y' X P))
    (a : E →ₗ[ℂ] E') {sub : Finset B → E →ₗ[ℂ] E} {sub' : Finset B → E' →ₗ[ℂ] E'}
    (hsub : ∀ Y x, sub' (φ.finsetCongr Y) (a x) = a (sub Y x))
    {G : T → Finset B → (ι → ℂ) → E} {G' : T → Finset B → (ι → ℂ) → E'}
    (hG : ∀ i X t, G' i (φ.finsetCongr X) t = a (G i X (t ∘ ψ))) (Y : Finset B) :
    firstActivity 𝒳 P₀ Y' sub' G' (φ.finsetCongr Y) = a (firstActivity 𝒳 P₀ Y' sub G Y) := by
  simp only [firstActivity, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [localize_finsetCongr φ ψ h𝒳 hP₀ hY' a.toAddMonoidHom (G := G i) (fun X t ↦ hG i X t),
    LinearMap.toAddMonoidHom_coe, hsub]

/-- **The localized fluctuation activity under a lattice relabelling** (home: FiniteActivity;
[NL1, eq:rgnl-finite-activity] with codex rs74 §6, "both `𝒯` and the sum defining `Loc` commute
with the action"): for a relabelling `φ` of the blocks, `ψ`, `ψ₂` of the parameters of the two
localizations and a linear map `a` of the generators, if the polymer families are invariant, the
localization data move with the relabellings, and the substitutions, the families, the shifts and
the local terms are covariant, then `F'(φ Y) = a F(Y)`. -/
theorem finiteActivity_finsetCongr (φ : B ≃ B) (ψ : ι ≃ ι) (ψ₂ : ι₂ ≃ ι₂)
    {𝒳 : Finset (Finset B)} {P₀ : Finset B → Finset ι} {Y' : Finset B → Finset ι → Finset B}
    (h𝒳 : ∀ X, φ.finsetCongr X ∈ 𝒳 ↔ X ∈ 𝒳)
    (hP₀ : ∀ X, P₀ (φ.finsetCongr X) = ψ.finsetCongr (P₀ X))
    (hY' : ∀ X P, Y' (φ.finsetCongr X) (ψ.finsetCongr P) = φ.finsetCongr (Y' X P))
    {𝒴 : Finset (Finset B)} {P₀₂ : Finset B → Finset ι₂} {Y'₂ : Finset B → Finset ι₂ → Finset B}
    (h𝒴 : ∀ X, φ.finsetCongr X ∈ 𝒴 ↔ X ∈ 𝒴)
    (hP₀₂ : ∀ X, P₀₂ (φ.finsetCongr X) = ψ₂.finsetCongr (P₀₂ X))
    (hY'₂ : ∀ X P, Y'₂ (φ.finsetCongr X) (ψ₂.finsetCongr P) = φ.finsetCongr (Y'₂ X P))
    (a : E →ₗ[ℂ] E') {sub : Finset B → E →ₗ[ℂ] E} {sub' : Finset B → E' →ₗ[ℂ] E'}
    (hsub : ∀ Y x, sub' (φ.finsetCongr Y) (a x) = a (sub Y x))
    {G : T → Finset B → (ι → ℂ) → E} {G' : T → Finset B → (ι → ℂ) → E'}
    (hG : ∀ i X t, G' i (φ.finsetCongr X) t = a (G i X (t ∘ ψ)))
    {shift : (ι₂ → ℂ) → E →ₗ[ℂ] E} {shift' : (ι₂ → ℂ) → E' →ₗ[ℂ] E'}
    (hshift : ∀ t x, shift' t (a x) = a (shift (t ∘ ψ₂) x))
    {I : Finset B → E} {I' : Finset B → E'} (hI : ∀ X, I' (φ.finsetCongr X) = a (I X))
    (Y : Finset B) :
    finiteActivity 𝒳 P₀ Y' sub' G' 𝒴 P₀₂ Y'₂ shift' I' (φ.finsetCongr Y) =
      a (finiteActivity 𝒳 P₀ Y' sub G 𝒴 P₀₂ Y'₂ shift I Y) := by
  refine localize_finsetCongr φ ψ₂ h𝒴 hP₀₂ hY'₂ a.toAddMonoidHom (fun X t ↦ ?_) Y
  simp only [secondFamily, LinearMap.toAddMonoidHom_coe, map_add, map_sub,
    firstActivity_finsetCongr φ ψ h𝒳 hP₀ hY' a hsub hG, hI, hshift]

end FiniteActivityRelabel

end AbelianGauge

namespace AbelianGauge.Polymer

section WeakeningRelabel

open AffineSignedPerm LatticeGauge

variable {n K L : ℕ} [NeZero n] [NeZero K]

/-- **The relabelling of the weakening parameters by a lattice symmetry** (sign changes `r`, the
translation `a` of the cubes of side `L` of the polymer torus `(ℤ/n)³`, `n = L K`): the
reconstruction parameters `c ∈ (ℤ/n)³` and the partition cubes move with the polymers
(`blockSymm L r a`, read on the cube labels as `blockSymm 1 r a'`, `a' = L a + c₀ - r c₀`), the
square-root parameters
`c ∈ (ℤ/K)³` by `blockSymm 1 r a`. -/
def weakeningParamPerm (L : ℕ) (r : SignedPerm (Fin 3)) (a : Fin 3 → ℤ) :
    Equiv.Perm (((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n)) :=
  Equiv.sumCongr (Equiv.sumCongr (MulAction.toPerm (blockSymm L r a))
    (MulAction.toPerm (blockSymm 1 r a))) (MulAction.toPerm (blockSymm L r a))

/-- **The cubes met by a weakening parameter move with the parameter** (MBM1.tex:1322–1325, the
block symmetries permute the parameter cubes; `inParamCube_blockSymm_smul_iff`): for `L K = n`,
`Cells(π q) = G Cells(q)`, `G = blockSymm L r a` on the cubes. -/
theorem weakeningCells_weakeningParamPerm (hT : L * K = n) (r : SignedPerm (Fin 3))
    (a : Fin 3 → ℤ) (q : ((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n)) :
    weakeningCells L (weakeningParamPerm L r a q) =
      (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr
        (weakeningCells L q) := by
  have h1 : blockSymm L r a = blockSymm 1 r ((L : ℤ) • a + (fun _ ↦ ((L / 2 : ℕ) : ℤ)) -
      r • fun _ ↦ ((L / 2 : ℕ) : ℤ)) := (blockSymm_one_fineTranslation L r a).symm
  rcases q with (c | c) | c
  · ext x
    simp only [weakeningParamPerm, Equiv.sumCongr_apply, Sum.map_inl, weakeningCells,
      Equiv.finsetCongr_apply, mem_map_equiv, mem_filter, mem_univ, true_and,
      MulAction.toPerm_symm_apply, MulAction.toPerm_apply]
    rw [h1]
    rw [← inParamCube_blockSymm_smul_iff (s := 1) (one_mul n) r _ c, smul_inv_smul]
  · ext x
    simp only [weakeningParamPerm, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      weakeningCells, Equiv.finsetCongr_apply, mem_map_equiv, mem_filter, mem_univ, true_and,
      MulAction.toPerm_symm_apply, MulAction.toPerm_apply]
    rw [← inParamCube_blockSymm_smul_iff hT r a c, smul_inv_smul]
  · ext x
    simp only [weakeningParamPerm, Equiv.sumCongr_apply, Sum.map_inr, weakeningCells,
      Equiv.finsetCongr_apply, mem_map_equiv, mem_singleton, MulAction.toPerm_symm_apply,
      MulAction.toPerm_apply, inv_smul_eq_iff]

/-- **The parameters inside a polymer move with the polymer** (the `hP₀` of
`finiteActivity_finsetCongr` for the first localization, `P₀(X) = {q | Cells(q) ⊆ X}`). -/
theorem filter_weakeningCells_subset_finsetCongr (hT : L * K = n) (r : SignedPerm (Fin 3))
    (a : Fin 3 → ℤ) (X : Finset (Fin 3 → ZMod n)) :
    ({q | weakeningCells L q ⊆
        (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr X} :
        Finset (((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n))) =
      (weakeningParamPerm L r a).finsetCongr {q | weakeningCells L q ⊆ X} := by
  ext q
  obtain ⟨q, rfl⟩ := (weakeningParamPerm (n := n) (K := K) L r a).surjective q
  have hm : ∀ S : Finset (((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n)),
      weakeningParamPerm L r a q ∈ (weakeningParamPerm L r a).finsetCongr S ↔ q ∈ S := fun S ↦ by
    rw [Equiv.finsetCongr_apply, mem_map_equiv, Equiv.symm_apply_apply]
  rw [hm, mem_filter, mem_filter, weakeningCells_weakeningParamPerm hT, Equiv.finsetCongr_apply,
    Equiv.finsetCongr_apply, map_subset_map]
  simp only [mem_univ, true_and]

/-- **The block set reached by the parameters moves with the polymer** (the `hY'` of
`finiteActivity_finsetCongr` for the first localization, `Y'(X, P) = X ∪ ⋃_{q ∈ P} Cells(q)`). -/
theorem union_biUnion_weakeningCells_finsetCongr (hT : L * K = n) (r : SignedPerm (Fin 3))
    (a : Fin 3 → ℤ) (X : Finset (Fin 3 → ZMod n))
    (P : Finset (((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n))) :
    (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr X ∪
        ((weakeningParamPerm L r a).finsetCongr P).biUnion (weakeningCells L) =
      (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr
        (X ∪ P.biUnion (weakeningCells L)) := by
  rw [Equiv.finsetCongr_apply (weakeningParamPerm L r a), Finset.map_eq_image, image_biUnion]
  simp only [Equiv.coe_toEmbedding, weakeningCells_weakeningParamPerm hT, Equiv.finsetCongr_apply,
    Finset.map_eq_image, ← biUnion_image, ← image_union]

end WeakeningRelabel

end AbelianGauge.Polymer
