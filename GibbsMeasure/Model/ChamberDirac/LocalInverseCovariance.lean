/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LatticeCovariance
public import GibbsMeasure.Model.LatticeGauge.CosCubePartitionSymmetry
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Restrict
public import GibbsMeasure.Model.ChamberDirac.ConnectionGain
public import GibbsMeasure.Model.ChamberDirac.CoarseTransport
public import GibbsMeasure.Model.ChamberDirac.BlockBloch

/-!
# Covariance of the local inverses under the block symmetries

FBM1 Proposition 6.1 (`prop:local-determinant-expansion`, FBM1.tex l.2146–2163; QED3.tex
l.7317–7334) states the local determinant terms covariant under the lattice step group. From the
covariance of the local operators `F_y(A^W)` (`Model/ChamberDirac/LatticeCovariance`) this file
derives that of the local inverses `S_k = res F'_k⁻¹ ext` and of the pieces `h_k S_k h_k` and
defects `⁅h_k, F'⁆ S_k h_k` of the parametrix, of the polymer propagators and of the local
determinant terms.

* `Matrix.submatrix_toMatrix_of_map`, `Matrix.submatrix_chartInverse_of_map`: charts intertwining
  relabellings `ψ`, `φ` (`π' ∘ ψ = φ ∘ π`) carry local inverses to local inverses;
  `Matrix.chartInverse_mul_mul`: the local inverse of a conjugate `V A' V'`, `V V' = 1`;
* `Matrix.submatrix_localOfRef`, `Matrix.localOfRef_mul_mul`: the local operators
  `R + 1_S (A - R)` under relabellings and conjugations that preserve `S`;
* `blockSymm_smul_mem_chartWindow_iff`, `cornerChart_blockSymm_smul`,
  `prodCongr_chamberEquiv_mem_chartRows_iff`, `submatrix_cutoffMatrix_blockSymm_smul`: for
  FBM1's aligned windows the chamber symmetry `h = blockSymm w r 0` of the auxiliary torus
  preserves the chamber, the chart of the cube `g_K k` at `h` is `g` of the chart of `k`, the rows
  of the cutoff correspond, and the cutoff `h_{g_K k}` at `g` is `h_k`;
* `submatrix_perturbedLocalOperator_blockSymm_smul`,
  `submatrix_perturbedParametrixPiece_blockSymm_smul`,
  `submatrix_perturbedParametrixDefect_blockSymm_smul`: if the auxiliary operators and the
  perturbation are covariant, `R_{g_K k}(h ·, h ·) = (1 ⊗ S) R'_k (1 ⊗ S')` and
  `F(g ·, g ·) = (1 ⊗ S) F' (1 ⊗ S')`, so are the local operators, the pieces and the defects;
* `Parametrix.submatrix_walkProd_comp`, `submatrix_perturbedPolymerKernel_blockSymm_smul`: hence
  so are the walk products along `g_K ∘ ω` and the polymer propagators `S'(σ Z)`, for polymer
  supports with `X' (g_K k) = σ (X' k)` (`singleton_blockSymm_smul_eq_image`: `X' k = {k}`);
  the four are corollaries of the forms at any odd chart side `a`
  (`submatrix_localOfRef_cornerChart_blockSymm_smul`,
  `submatrix_cutoffMatrix_chartInverse_blockSymm_smul`,
  `submatrix_lie_cutoffMatrix_chartInverse_blockSymm_smul`) and of
  `Parametrix.submatrix_polymerKernel_comp_equiv` (any relabelling of the cubes), which also
  serve the level zero (`Model/ChamberDirac/LevelZeroCovariance`);
* `localDeterminant_submatrix`: the local determinant term is invariant under relabellings;
  `one_kronecker_mul_submatrix_mul_one_kronecker`: `1 ⊗ Γ` is carried by every relabelling;
* `blockedPropagatorC_pullback_blockSymm`,
  `localDeterminant_blockedPropagatorC_pullback_blockSymm`, `localDeterminantC_pullback_blockSymm`:
  for an even spin intertwiner `S` of `r` fixing `Γ`, FBM1's polymer propagators satisfy
  `S_y(Z, φ_g* A) = (1 ⊗ S') S_y(σ Z, A)(Φ ·, Φ ·) (1 ⊗ S)` and the local determinant terms
  `Ẽ(Z, φ_g* A) = Ẽ(σ Z, A)` (with the coarse projection transported by `g_B`).

* `symmetrizedTerm_comp_eq`, `symmetrizedTerm_localDeterminantC_pullback_blockSymm`: hence FBM1's
  symmetrized terms `E^d(Z, φ_g* A) = E^d(σ Z, A)` for coarse projections `P(A)` with
  `(1 ⊗ S') P(A)(g_B ·, g_B ·) (1 ⊗ S) = P(φ_g* A)` (`CubicalCochain.star_pullback`: `φ_g*`
  commutes with `A ↦ -A`, `A ↦ Ā`);
* `exists_spinIntertwiner_fromBlocks_gammaFive`, `exists_bondHopping_intertwiner_fromBlocks`: in
  the doubled spinors `γ = diag(σ, -σ)`, `γ₅ = (0 1; 1 0)` every signed permutation has an even
  intertwiner fixing `γ₅` (the odd sign of `σ` is absorbed by `γ₅`), so
  `symmetrizedTerm_localDeterminantC_pullback_blockSymm_fromBlocks` covers the whole lattice step
  group with `Su = 1 ⊗ γ₅` and spin-diagonal `P(A)`.

* `LatticeGauge.Abelian.contourSumₗ_blockCenter_blockSymm_smul_fieldAct`,
  `coarseTransportMap_pullback_blockSymm`, `blockMeanUnits_coarseTransportMap_pullback_blockSymm`:
  FBM1's transports `τ A(z', z)` and transported coarse mean `P_L(A) = Π_χ`, `χ = e^{i q τ A}`,
  are covariant, `P_L(φ_g* A) = P_L(A)(H ·, H ·)` for `g = blockSymm (L^(k+1)) r a`,
  `H = blockSymm L r a`; `one_kronecker_mul_submatrix_blockMean_one_mul_one_kronecker`: so is the
  real coarse mean `Π = blockMean (torusCoarse L N') 1`;
* `symmetrizedTerm_localDeterminantC_coarseTransportMap_pullback_blockSymm`: FBM1 Proposition 6.1,
  "`E^d` covariant under the lattice step group", at FBM1's data in the doubled spinors, for
  polymer cubes of side `s` with `L^(k+1) ∣ s`.

## References

* FBM1: *Chamber fermion locality and local integration*, §6, Proposition 6.1.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix PEquiv
open scoped Kronecker

namespace Matrix

variable {m m' α : Type*} [DecidableEq m] [DecidableEq m']

omit [DecidableEq m'] in
/-- **Charts intertwining relabellings**: if `π' ∘ ψ = φ ∘ π` as partial maps, the matrix of
`π'` at `(ψ ·, φ ·)` is that of `π`. -/
theorem submatrix_toMatrix_of_map [Zero α] [One α] {π π' : m' ≃. m} {φ : m ≃ m} {ψ : m' ≃ m'}
    (h : ∀ x, π' (ψ x) = (π x).map φ) :
    (π'.toMatrix : Matrix m' m α).submatrix ψ φ = π.toMatrix := by
  ext x b
  rw [submatrix_apply, PEquiv.toMatrix_apply, PEquiv.toMatrix_apply, h]
  rcases π x with - | c
  · rfl
  · simp [φ.injective.eq_iff]

omit [DecidableEq m] in
theorem submatrix_toMatrix_symm_of_map [Zero α] [One α] {π π' : m' ≃. m} {φ : m ≃ m}
    {ψ : m' ≃ m'} (h : ∀ x, π' (ψ x) = (π x).map φ) :
    (π'.symm.toMatrix : Matrix m m' α).submatrix φ ψ = π.symm.toMatrix := by
  have hmem : ∀ a y, ψ y ∈ π'.symm (φ a) ↔ y ∈ π.symm a := fun a y ↦ by
    rw [Option.mem_def, Option.mem_def, PEquiv.eq_some_iff, PEquiv.eq_some_iff, h]
    rcases π y with - | c <;> simp [φ.injective.eq_iff]
  ext a y
  rw [submatrix_apply, PEquiv.toMatrix_apply, PEquiv.toMatrix_apply]
  simp only [hmem]

variable [Fintype m] [Fintype m']

omit [Fintype m'] in
/-- **Transport along charts intertwining relabellings**: `π' A π'♯` at `(ψ ·, ψ ·)` is
`π A(φ ·, φ ·) π♯`. -/
theorem submatrix_toMatrix_mul_mul_of_map {π π' : m' ≃. m} {φ : m ≃ m} {ψ : m' ≃ m'}
    (h : ∀ x, π' (ψ x) = (π x).map φ) (A : Matrix m m ℂ) :
    ((π'.toMatrix : Matrix m' m ℂ) * A * π'.symm.toMatrix).submatrix ψ ψ =
      π.toMatrix * A.submatrix φ φ * π.symm.toMatrix := by
  rw [← submatrix_mul_equiv _ _ _ φ _, ← submatrix_mul_equiv _ _ _ φ _,
    submatrix_toMatrix_of_map h, submatrix_toMatrix_symm_of_map h]

omit [Fintype m] in
/-- **The local inverse under relabellings**: if the chart `π'` at `ψ` is `φ` of the chart `π`,
the local inverse along `π'` at `(φ ·, φ ·)` is the local inverse along `π` of the relabelled
operator. -/
theorem submatrix_chartInverse_of_map {π π' : m' ≃. m} {φ : m ≃ m} {ψ : m' ≃ m'}
    (h : ∀ x, π' (ψ x) = (π x).map φ) (A' : Matrix m' m' ℂ) :
    (chartInverse π' A').submatrix φ φ = chartInverse π (A'.submatrix ψ ψ) := by
  rw [chartInverse, chartInverse, ← submatrix_mul_equiv _ _ _ ψ _,
    ← submatrix_mul_equiv _ _ _ ψ _, submatrix_toMatrix_symm_of_map h,
    submatrix_toMatrix_of_map h, ← nonsing_inv_eq_ringInverse, ← nonsing_inv_eq_ringInverse,
    inv_submatrix_equiv]

/-- **The local inverse of a conjugate**: for `V V' = 1` on `m'` intertwined along the chart with
`U`, `U'` on `m` (`π♯ V = U π♯`, `V' π = π U'`), the local inverse of `V A' V'` is `U S U'`. -/
theorem chartInverse_mul_mul (π : m' ≃. m) {V V' : Matrix m' m' ℂ} {U U' : Matrix m m ℂ}
    (hV : V * V' = 1) (hU : (π.symm.toMatrix : Matrix m m' ℂ) * V = U * π.symm.toMatrix)
    (hU' : V' * (π.toMatrix : Matrix m' m ℂ) = π.toMatrix * U') (A' : Matrix m' m' ℂ) :
    chartInverse π (V * A' * V') = U * chartInverse π A' * U' := by
  rw [chartInverse, chartInverse, ← nonsing_inv_eq_ringInverse, ← nonsing_inv_eq_ringInverse,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv hV, inv_eq_right_inv hV]
  simp only [← Matrix.mul_assoc, hU]
  simp only [Matrix.mul_assoc, hU']

omit [Fintype m] in
/-- **The local operator under relabellings**: `(R + 1_S (A - R))(ψ ·, ψ ·)` is the local
operator of `A(ψ ·, ψ ·)`, `R(ψ ·, ψ ·)` on `S' = ψ⁻¹ S`. -/
theorem submatrix_localOfRef {S S' : Finset m} (ψ : m ≃ m) (hS : ∀ x, ψ x ∈ S ↔ x ∈ S')
    (A R : Matrix m m ℂ) :
    (localOfRef S A R).submatrix ψ ψ = localOfRef S' (A.submatrix ψ ψ) (R.submatrix ψ ψ) := by
  ext x y
  simp only [submatrix_apply, localOfRef, Matrix.add_apply, rowRestrict_apply, Matrix.sub_apply, hS]

/-- **The local operator of conjugates**: if `V` preserves `S` (`V x y ≠ 0` only when `x`, `y`
lie both in `S` or both outside it), the local operator of `V A V'`, `V R V'` is
`V (R + 1_S (A - R)) V'`. -/
theorem localOfRef_mul_mul {S : Finset m} {V : Matrix m m ℂ}
    (hV : ∀ x y, V x y ≠ 0 → (x ∈ S ↔ y ∈ S)) (V' A R : Matrix m m ℂ) :
    localOfRef S (V * A * V') (V * R * V') = V * localOfRef S A R * V' := by
  have hD : diagonal (fun i ↦ if i ∈ S then (1 : ℂ) else 0) * V =
      V * diagonal (fun i ↦ if i ∈ S then (1 : ℂ) else 0) := by
    ext x y
    rw [diagonal_mul, mul_diagonal]
    by_cases hxy : V x y = 0
    · simp [hxy]
    · by_cases hy : y ∈ S
      · simp [hy, (hV x y hxy).2 hy]
      · simp [hy, mt (hV x y hxy).1 hy]
  rw [localOfRef, localOfRef, rowRestrict_eq_diagonal_mul, rowRestrict_eq_diagonal_mul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
    hD]

end Matrix

namespace Parametrix

/-- **Walk products along relabelled walks**: if `P (g k)`, `T (g k)` at `(φ ·, φ ·)` are the
conjugates `D P' k D⁻¹`, `D T' k D⁻¹`, the walk product along `g ∘ ω` at `(φ ·, φ ·)` is the
conjugate of the walk product of `P'`, `T'` along `ω`. -/
theorem submatrix_walkProd_comp {m ι : Type*} [Fintype m] [DecidableEq m] (φ : m ≃ m)
    (g : ι → ι) (D : (Matrix m m ℂ)ˣ) {P T P' T' : ι → Matrix m m ℂ}
    (hP : ∀ k, (P (g k)).submatrix φ φ = (D : Matrix m m ℂ) * P' k * (↑D⁻¹ : Matrix m m ℂ))
    (hT : ∀ k, (T (g k)).submatrix φ φ = (D : Matrix m m ℂ) * T' k * (↑D⁻¹ : Matrix m m ℂ))
    {j : ℕ} (ω : Fin (j + 1) → ι) :
    (walkProd P T (g ∘ ω)).submatrix φ φ =
      (D : Matrix m m ℂ) * walkProd P' T' ω * (↑D⁻¹ : Matrix m m ℂ) := by
  rw [submatrix_walkProd_of_row_support φ.injective (fun _ i _ ↦ φ.surjective i)
    (fun _ _ i _ ↦ φ.surjective i)]
  change walkProd (fun k ↦ (P (g k)).submatrix φ φ) (fun k ↦ (T (g k)).submatrix φ φ) ω = _
  simp only [hP, hT]
  exact walkProd_units_conj D P' T' ω

/-- **Polymer propagators along relabelled cubes**: for an equivalence `π` of the cubes carrying
the supports to their images under `σ` (`X' (π k) = σ (X' k)`) and pieces and defects with
`P (π k)(e ·, e ·) = D P' k D⁻¹`, `T (π k)(e ·, e ·) = D T' k D⁻¹`, the polymer propagator of
`σ Z` at `(e ·, e ·)` is `D S'(Z) D⁻¹`: the walks of support `σ Z` are the `π`-images of those of
support `Z` (`submatrix_polymerPart_eq_of_equiv`). -/
theorem submatrix_polymerKernel_comp_equiv {m ι κ' : Type*} [Fintype m] [DecidableEq m]
    [DecidableEq κ'] (e : m ≃ m) (π : ι ≃ ι) (D : (Matrix m m ℂ)ˣ)
    {P T P' T' : ι → Matrix m m ℂ}
    (hP : ∀ k, (P (π k)).submatrix e e = (D : Matrix m m ℂ) * P' k * (↑D⁻¹ : Matrix m m ℂ))
    (hT : ∀ k, (T (π k)).submatrix e e = (D : Matrix m m ℂ) * T' k * (↑D⁻¹ : Matrix m m ℂ))
    (X' : ι → Finset κ') (σ : κ' ≃ κ') (hX : ∀ k, X' (π k) = (X' k).image σ) (Z : Finset κ') :
    (polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → ι) ↦ X' (ω.2 0) ∪ walkSupport X' ω.2) 1
        P T (Z.image σ)).submatrix e e =
      (D : Matrix m m ℂ) * polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → ι) ↦
        X' (ω.2 0) ∪ walkSupport X' ω.2) 1 P' T' Z * (↑D⁻¹ : Matrix m m ℂ) := by
  have hsupp : ∀ (j : ℕ) (ω : Fin (j + 1) → ι),
      X' ((π ∘ ω) 0) ∪ walkSupport X' (π ∘ ω) = (X' (ω 0) ∪ walkSupport X' ω).image σ :=
    fun j ω ↦ by simp only [walkSupport, Function.comp_apply, hX, image_union, biUnion_image]
  have hΨ : ∀ (j : ℕ) (ω : Fin (j + 1) → ι), X' (ω 0) ∪ walkSupport X' ω = Z.image σ →
      X' ((π.symm ∘ ω) 0) ∪ walkSupport X' (π.symm ∘ ω) = Z := fun j ω h ↦ by
    have h' := hsupp j (π.symm ∘ ω)
    rw [← Function.comp_assoc, Equiv.self_comp_symm, Function.id_comp, h] at h'
    exact image_injective σ.injective h'.symm
  let Ψ : {ω : (j : ℕ) × (Fin (j + 1) → ι) // X' (ω.2 0) ∪ walkSupport X' ω.2 = Z.image σ} ≃
      {ω : (j : ℕ) × (Fin (j + 1) → ι) // X' (ω.2 0) ∪ walkSupport X' ω.2 = Z} :=
    { toFun := fun a ↦ ⟨⟨a.1.1, π.symm ∘ a.1.2⟩, hΨ a.1.1 a.1.2 a.2⟩
      invFun := fun a ↦ ⟨⟨a.1.1, π ∘ a.1.2⟩, by rw [hsupp, a.2]⟩
      left_inv := fun a ↦ Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun i ↦ by simp)))
      right_inv := fun a ↦ Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun i ↦ by simp))) }
  obtain ⟨h₁, h₂⟩ := submatrix_polymerPart_eq_of_equiv
    (supp := fun ω : (j : ℕ) × (Fin (j + 1) → ι) ↦ X' (ω.2 0) ∪ walkSupport X' ω.2)
    (G := fun ω : (j : ℕ) × (Fin (j + 1) → ι) ↦ 1 * walkProd P T ω.2)
    (supp' := fun ω : (j : ℕ) × (Fin (j + 1) → ι) ↦ X' (ω.2 0) ∪ walkSupport X' ω.2)
    (G' := fun ω : (j : ℕ) × (Fin (j + 1) → ι) ↦ 1 * walkProd P' T' ω.2)
    (f := ⇑e) (f' := id) (fun _ _ i j _ ↦ ⟨e.surjective i, e.surjective j⟩)
    (fun _ _ i j _ ↦ ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩) Ψ D 1 (fun a ↦ 1 * walkProd P' T' (Ψ a).1.2)
    (fun a ↦ by
      have hω : a.1.2 = π ∘ (Ψ a).1.2 := funext fun i ↦ by simp [Ψ]
      simp only [Matrix.one_mul]
      conv_lhs => rw [hω]
      exact submatrix_walkProd_comp e π D hP hT _)
    (fun a ↦ by simp)
  rw [Units.val_one, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one, submatrix_id_id] at h₂
  unfold polymerKernel
  rw [h₁, ← h₂]

end Parametrix

namespace CubicalCochain

/-- **The pullback of complex cochains commutes with complex conjugation** (the orientation signs
are real): `(φ* u)‾ = φ* ū`. -/
theorem star_pullback {X Y ι ι' : Type*} [AddCommGroup Y] [LinearOrder ι] [LinearOrder ι']
    (φ : X → Y) (σ : ι ≃ ι') (s : ι → ℤˣ) (e' : ι' → Y)
    (k : ℕ) (u : CubicalCell Y ι' k → ℂ) :
    star (pullback φ σ s e' k u) = pullback φ σ s e' k (star u) := by
  funext c
  simp only [Pi.star_apply, pullback_apply, star_mul', orientation, star_prod, star_intCast,
    apply_ite star, star_neg, star_one]

end CubicalCochain

namespace LatticeGauge.Abelian

open AffineSignedPerm

variable {ι : Type*}

/-- The half side of an odd power: `⌊L^(k+1)/2⌋ = L^k ⌊L/2⌋ + ⌊L^k/2⌋`. -/
theorem pow_succ_div_two_of_odd {L : ℕ} (hL : Odd L) (k : ℕ) :
    L ^ (k + 1) / 2 = L ^ k * (L / 2) + L ^ k / 2 := by
  obtain ⟨m, rfl⟩ := hL
  obtain ⟨j, hj⟩ := (Odd.pow ⟨m, rfl⟩ : Odd ((2 * m + 1) ^ k))
  rw [pow_succ, hj, show (2 * j + 1) * (2 * m + 1) = 2 * ((2 * j + 1) * m + j) + 1 by ring,
    show (2 * m + 1) / 2 = m by omega, show (2 * j + 1) / 2 = j by omega]
  omega

/-- **Centres of nested odd blocks**: the centre of the block `v` of side `L^(k+1)` is the centre
of the block of side `L^k` at the centre of `v` in the blocks of side `L`. -/
theorem blockCenter_pow_succ {L : ℕ} (hL : Odd L) (k : ℕ) (v : ι → ℤ) :
    blockCenter (L ^ (k + 1)) v = blockCenter (L ^ k) (blockCenter L v) := by
  funext μ
  simp only [blockCenter, pow_succ_div_two_of_odd hL k]
  push_cast
  ring

/-- **The block symmetries of side `L` on the blocks of side `L^k`**: the centre of the block
`blockSymm L r a • u` of side `L^k` is `blockSymm (L^(k+1)) r a` of the centre of `u`. -/
theorem blockCenter_blockSymm_smul {L : ℕ} (hL : Odd L) (k : ℕ) (r : SignedPerm ι) (a : ι → ℤ)
    (u : ι → ℤ) :
    blockCenter (L ^ k) (blockSymm L r a • u) =
      blockSymm (L ^ (k + 1)) r a • blockCenter (L ^ k) u := by
  funext i
  simp only [blockCenter, blockSymm_smul_apply, pow_succ_div_two_of_odd hL k]
  push_cast
  ring

/-- **The centres of the blocks are periodic**: `c_t(u + m w) = c_t(u) + t m w`. -/
theorem blockCenter_add_smul (t : ℕ) (u w : ι → ℤ) (m : ℤ) :
    blockCenter t (u + m • w) = blockCenter t u + ((t : ℤ) * m) • w := by
  funext μ
  simp only [blockCenter, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The blocks of side `L` are periodic** with periods in `L ℤ`:
`⌊(u + L N' w)/L⌋ = ⌊u/L⌋ + N' w`. -/
theorem blockIndex_add_mul_smul {L : ℕ} (hL : 0 < L) (N' : ℤ) (u w : ι → ℤ) :
    blockIndex L (u + ((L : ℤ) * N') • w) = blockIndex L u + N' • w := by
  funext μ
  simp only [blockIndex, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show u μ + L * N' * w μ = u μ + N' * w μ * L by ring,
    Int.add_mul_ediv_right _ _ (by exact_mod_cast hL.ne')]

variable [Fintype ι] [DecidableEq ι] {X : Type*} [AddCommGroup X]

/-- **The transport contour of a coarse site under the block symmetries** (FBM1's `τ A(z', z)`):
for odd `L`, `H = blockSymm L r a` on the blocks of side `L^k`, `g = blockSymm (L^(k+1)) r a` on
the sites and a cubical bijection `φ` with linear part `r` and `φ (p y) = p (g y)`, the contour
average of the moved field from the centre of the `L^(k+1)`-block of `H u` to the centre of `H u`
is that of the field from the centre of the `L^(k+1)`-block of `u` to the centre of `u`. -/
theorem contourSumₗ_blockCenter_blockSymm_smul_fieldAct (p : (ι → ℤ) →+ X) {L : ℕ}
    (hL : Odd L) (k : ℕ) (r : SignedPerm ι) (a : ι → ℤ) {φ : X ≃ X}
    (hφ : ∀ x i, φ (x + p (Pi.single i 1)) =
      φ x + ((r.left (r.right i) : ℤˣ) : ℤ) • p (Pi.single (r.right i) 1))
    (hp : ∀ y, φ (p y) = p (blockSymm (L ^ (k + 1)) r a • y)) (A : LatticeLink X ι → ℝ)
    (u : ι → ℤ) :
    contourSumₗ (fun ν ↦ p (Pi.single ν 1))
        (p (blockCenter (L ^ (k + 1)) (blockIndex L (blockSymm L r a • u))))
        (blockCenter (L ^ k) (blockSymm L r a • u) -
          blockCenter (L ^ (k + 1)) (blockIndex L (blockSymm L r a • u)))
        (fieldAct (fun ν ↦ p (Pi.single ν 1)) φ r.right (fun μ ↦ r.left (r.right μ)) A) =
      contourSumₗ (fun ν ↦ p (Pi.single ν 1)) (p (blockCenter (L ^ (k + 1)) (blockIndex L u)))
        (blockCenter (L ^ k) u - blockCenter (L ^ (k + 1)) (blockIndex L u)) A := by
  have h1 : blockCenter (L ^ (k + 1)) (blockIndex L (blockSymm L r a • u)) =
      blockSymm (L ^ (k + 1)) r a • blockCenter (L ^ (k + 1)) (blockIndex L u) := by
    rw [blockCenter_pow_succ hL, blockCenter_pow_succ hL,
      blockCenter_blockIndex_blockSymm_smul hL hL dvd_rfl, blockCenter_blockSymm_smul hL]
  rw [h1, blockCenter_blockSymm_smul hL, ← hp]
  have hoff : blockSymm (L ^ (k + 1)) r a • blockCenter (L ^ k) u -
      blockSymm (L ^ (k + 1)) r a • blockCenter (L ^ (k + 1)) (blockIndex L u) =
      fun ν ↦ ((r.left (r.right (r.right.symm ν)) : ℤˣ) : ℤ) *
        (blockCenter (L ^ k) u - blockCenter (L ^ (k + 1)) (blockIndex L u)) (r.right.symm ν) := by
    rw [AffineSignedPerm.smul_def, AffineSignedPerm.smul_def, add_sub_add_left_eq_sub, ← smul_sub]
    funext ν
    rw [SignedPerm.smul_apply, Equiv.apply_symm_apply, Units.smul_def, smul_eq_mul,
      Equiv.Perm.inv_def, blockSymm_right]
  rw [hoff]
  exact contourSumₗ_fieldAct hφ A _ _

end LatticeGauge.Abelian

namespace AffineSignedPerm

/-! ### The chart, the rows and the cutoff of a cube under the block symmetries -/

section Chart

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]

/-- **The chamber symmetry preserves the chamber**: for odd `a` and `w = chartWidth a J ≤ N`,
`h = blockSymm w r 0` maps the chamber `chartWindow N a J` of the auxiliary torus onto itself. -/
theorem blockSymm_smul_mem_chartWindow_iff {N a J : ℕ} [NeZero a] (ha : Odd a)
    (hN : chartWidth a J ≤ N) (r : SignedPerm (Fin (n + 1)))
    (y : Fin (n + 1) → ZMod (chartSide a J)) :
    blockSymm (chartWidth a J) r 0 • y ∈ chartWindow N a J ↔ y ∈ chartWindow N a J := by
  have hsub : ∀ y : Fin (n + 1) → ZMod (chartSide a J), y ∈ chartWindow N a J →
      blockSymm (chartWidth a J) r 0 • y ∈ chartWindow N a J := fun y hy ↦ by
    rw [mem_chartWindow_iff hN] at hy ⊢
    intro ν
    have h := val_blockSymm_chartWidth_smul ha r hy ν
    have hc := two_mul_chartWidth_div_two (J := J) ha
    have hyν := hy (r.right⁻¹ ν)
    rcases Int.units_eq_one_or (r.left ν) with h1 | h1 <;> rw [h1] at h <;> push_cast at h <;>
      omega
  refine ⟨fun h ↦ ?_, hsub y⟩
  have hmap : (chartWindow N a J).map
      ⟨(blockSymm (chartWidth a J) r 0 • ·), MulAction.injective _⟩ = chartWindow (n := n) N a J :=
    eq_of_subset_of_card_le (fun z hz ↦ by
      obtain ⟨y', hy', rfl⟩ := mem_map.1 hz
      exact hsub y' hy') (card_map _).ge
  rw [← hmap] at h
  obtain ⟨y', hy', hyy'⟩ := mem_map.1 h
  rwa [MulAction.injective (blockSymm (chartWidth a J) r 0) hyy'] at hy'

/-- **The chart of the cube `g_K k` at the chamber symmetry**: for FBM1's aligned windows (`a ∣ s`
with `a`, `s / a` odd, `s K = N`) and an embedded chamber, `w ≤ N`, the chart of `g_K k`,
`g_K = blockSymm 1 r b`, at the chamber lift of `h = blockSymm w r 0` is the chamber lift of
`g = blockSymm s r b` after the chart of `k`. -/
theorem cornerChart_blockSymm_smul {N K a J sc : ℕ} [NeZero N] [NeZero K] [NeZero a]
    (hNK : sc * K = N) (ha : Odd a) (hdvd : a ∣ sc) (hodd : Odd (sc / a))
    (hN : chartWidth a J ≤ N) (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ)
    (k : Fin (n + 1) → ZMod K)
    (x : ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s) :
    cornerChart (N := N) a J sc (blockSymm 1 r b • k)
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth a J) r 0)) r).prodCongr
          (Equiv.refl s) x) =
      (cornerChart a J sc k x).map
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) := by
  have hx' : ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth a J) r 0)) r).prodCongr
      (Equiv.refl s) x).1.1 = blockSymm (chartWidth a J) r 0 • x.1.1 := rfl
  unfold cornerChart
  by_cases hx : x.1.1 ∈ chartWindow N a J
  · rw [chartPEquiv_apply_of_mem hx,
      chartPEquiv_apply_of_mem (by rwa [hx', blockSymm_smul_mem_chartWindow_iff ha hN]),
      Option.map_some]
    simp only [chartIndex, Equiv.prodCongr_apply, Prod.map, chamberEquiv_apply, chamberMap,
      MulAction.toPerm_apply, Equiv.refl_apply,
      chartSite_blockSymm_smul_of_lt hNK ha hdvd hodd (ZMod.torusCast_single N) r b k
        ((mem_chartWindow_iff hN _).1 hx)]
  · have hx₂ : ¬ ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth a J) r 0)) r).prodCongr
        (Equiv.refl s) x).1.1 ∈ chartWindow N a J := by
      rwa [hx', blockSymm_smul_mem_chartWindow_iff ha hN]
    rw [Option.eq_none_iff_forall_ne_some.2 fun c h ↦ hx (chartPEquiv_eq_some_iff.1 h).1,
      Option.eq_none_iff_forall_ne_some.2 fun c h ↦ hx₂ (chartPEquiv_eq_some_iff.1 h).1,
      Option.map_none]

omit [DecidableEq s] in
/-- **The rows of the cutoff correspond**: with `g`, `g_K`, `h` as in `cornerChart_blockSymm_smul`,
the chamber lift of `h` carries the rows of the cutoff of `k` onto those of `g_K k`
(`LatticeGauge.cosCubePartition_blockSymm_smul`). -/
theorem prodCongr_chamberEquiv_mem_chartRows_iff {N K a J sc : ℕ} [NeZero N] [NeZero K]
    [NeZero a] (hNK : sc * K = N) (ha : Odd a) (hdvd : a ∣ sc) (hodd : Odd (sc / a))
    (hN : chartWidth a J ≤ N) (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ)
    (k : Fin (n + 1) → ZMod K)
    (x : ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s) :
    (chamberEquiv (MulAction.toPerm (blockSymm (chartWidth a J) r 0)) r).prodCongr
        (Equiv.refl s) x ∈ chartRows s N a J sc (blockSymm 1 r b • k) ↔
      x ∈ chartRows s N a J sc k := by
  rw [mem_chartRows, mem_chartRows]
  change blockSymm (chartWidth a J) r 0 • x.1.1 ∈ chartWindow N a J ∧
      cosCubePartition sc (blockSymm 1 r b • k)
        (chartSite (ZMod.torusCast N) a J sc (blockSymm 1 r b • k)
          (blockSymm (chartWidth a J) r 0 • x.1.1)) ≠ 0 ↔ _
  rw [blockSymm_smul_mem_chartWindow_iff ha hN]
  refine and_congr_right fun hx ↦ ?_
  rw [chartSite_blockSymm_smul_of_lt hNK ha hdvd hodd (ZMod.torusCast_single N) r b k
    ((mem_chartWindow_iff hN _).1 hx)]
  subst hNK
  rw [cosCubePartition_blockSymm_smul]

omit [Fintype s] in
/-- **The cutoff is covariant**: `h_{g_K k}` at the chamber lift of `g = blockSymm s r b` is `h_k`
(`LatticeGauge.cosCubePartition_blockSymm_smul`, `s K = N`). -/
theorem submatrix_cutoffMatrix_blockSymm_smul {N K sc : ℕ} [NeZero K] (hNK : sc * K = N)
    (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ) (k : Fin (n + 1) → ZMod K) :
    (cutoffMatrix (s := s) (N := N) sc (blockSymm 1 r b • k)).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) =
      cutoffMatrix sc k := by
  subst hNK
  rw [cutoffMatrix, cutoffMatrix, submatrix_diagonal_equiv]
  congr 1
  funext x
  exact congrArg (fun t : ℝ ↦ (t : ℂ)) (cosCubePartition_blockSymm_smul r b k x.1.1)

/-- The cutoff acts on the sites only: it commutes with the spin matrices `1 ⊗ V`. -/
theorem cutoffMatrix_mul_kronecker_one {N K sc : ℕ} [NeZero N] (k : Fin (n + 1) → ZMod K)
    (V : Matrix s s ℂ) :
    cutoffMatrix (s := s) (N := N) sc k *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        cutoffMatrix sc k := by
  ext i j
  rw [cutoffMatrix, diagonal_mul, mul_diagonal, kroneckerMap_apply]
  by_cases h : i.1 = j.1
  · rw [h]
    ring
  · rw [one_apply_ne h, zero_mul, mul_zero, zero_mul]

/-- The cutoff commutes past conjugation by `1 ⊗ S`: `⁅h_k, (1 ⊗ S) F (1 ⊗ S')⁆ =
(1 ⊗ S) ⁅h_k, F⁆ (1 ⊗ S')`. -/
theorem lie_cutoffMatrix_kronecker_one_mul_mul {N K sc : ℕ} [NeZero N] (k : Fin (n + 1) → ZMod K)
    (S S' : Matrix s s ℂ)
    (F : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) :
    ⁅cutoffMatrix (s := s) (N := N) sc k,
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
          S) * F * ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
            ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S')⁆ =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) *
        ⁅cutoffMatrix (s := s) (N := N) sc k, F⁆ *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
          S') := by
  simp only [Ring.lie_def, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
    cutoffMatrix_mul_kronecker_one]
  simp only [Matrix.mul_assoc, ← cutoffMatrix_mul_kronecker_one]

/-- **The local inverse of a corner of a conjugate**: for `S S' = 1`, the local inverse along
the chart of the cube `k` of `(1 ⊗ S) A' (1 ⊗ S')` is `(1 ⊗ S) (res A'⁻¹ ext) (1 ⊗ S')`. -/
theorem chartInverse_cornerChart_kronecker_one_mul_mul {N K a J sc : ℕ} [NeZero N] [NeZero a]
    (k : Fin (n + 1) → ZMod K) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (A' : Matrix (((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s) ℂ) :
    chartInverse (cornerChart (s := s) (N := N) a J sc k)
        (((1 : Matrix ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ
          S) * A' *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ
          S')) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        chartInverse (cornerChart a J sc k) A' *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') := by
  refine chartInverse_mul_mul _ ?_ ?_ ?_ A'
  · rw [← mul_kronecker_mul, Matrix.one_mul, hS, one_kronecker_one]
  · unfold cornerChart
    exact (kronecker_one_mul_toMatrix_symm_chartPEquiv S).symm
  · unfold cornerChart
    exact (toMatrix_chartPEquiv_mul_kronecker_one S').symm

end Chart

/-! ### The local operators, pieces and defects of a perturbation -/

section Pieces

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]

/-- **Covariance of the local operators along a chart**: with `g`, `g_K`, `h` as in
`cornerChart_blockSymm_smul` (chart side `a`), if `R` at the chamber lifts of `h` is
`(1 ⊗ S) R' (1 ⊗ S')` and `F` at those of `g` is `(1 ⊗ S) F' (1 ⊗ S')`, the local operator
`R + 1_{rows} (π F π♯ - R)` of the cube `g_K k` at the lifts of `h` is `(1 ⊗ S)` times that of
`R'`, `F'` at `k` times `(1 ⊗ S')`. -/
theorem submatrix_localOfRef_cornerChart_blockSymm_smul {N K a J sc : ℕ} [NeZero N] [NeZero K]
    [NeZero a] (hNK : sc * K = N) (ha : Odd a) (hdvd : a ∣ sc) (hodd : Odd (sc / a))
    (hN : chartWidth a J ≤ N) (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ)
    (S S' : Matrix s s ℂ)
    (R R' : Matrix (((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (k : Fin (n + 1) → ZMod K)
    (hR : R.submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth a J) r 0)) r).prodCongr
          (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth a J) r 0)) r).prodCongr
          (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        R' * ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) _
          ℂ) ⊗ₖ S'))
    (hF : F.submatrix ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr
          (Equiv.refl s)) ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr
          (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) * F' *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S')) :
    (localOfRef (chartRows s N a J sc (blockSymm 1 r b • k))
        ((cornerChart (s := s) (N := N) a J sc (blockSymm 1 r b • k)).toMatrix * F *
          (cornerChart (s := s) (N := N) a J sc (blockSymm 1 r b • k)).symm.toMatrix) R).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth a J) r 0)) r).prodCongr
          (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth a J) r 0)) r).prodCongr
          (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        localOfRef (chartRows s N a J sc k)
          ((cornerChart (s := s) (N := N) a J sc k).toMatrix * F' *
            (cornerChart (s := s) (N := N) a J sc k).symm.toMatrix) R' *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ
          S') := by
  have hK₁ : ((cornerChart (s := s) (N := N) a J sc k).toMatrix : Matrix _ _ ℂ) *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) =
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) *
        (cornerChart a J sc k).toMatrix := by
    unfold cornerChart
    exact toMatrix_chartPEquiv_mul_kronecker_one S
  have hK₂ : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
      ((cornerChart (s := s) (N := N) a J sc k).symm.toMatrix : Matrix _ _ ℂ) =
      (cornerChart a J sc k).symm.toMatrix *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') := by
    unfold cornerChart
    exact kronecker_one_mul_toMatrix_symm_chartPEquiv S'
  have hV : ∀ x y, ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide a J)) ×
      SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) x y ≠ 0 →
      (x ∈ chartRows s N a J sc k ↔ y ∈ chartRows s N a J sc k) := fun x y hxy ↦ by
    have h : x.1 = y.1 := by
      by_contra h
      exact hxy (by rw [kroneckerMap_apply, one_apply_ne h, zero_mul])
    rw [mem_chartRows, mem_chartRows, h]
  have hA : ((cornerChart (s := s) (N := N) a J sc k).toMatrix : Matrix _ _ ℂ) *
      (((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) * F' *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S')) *
      (cornerChart a J sc k).symm.toMatrix =
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) *
        (((cornerChart (s := s) (N := N) a J sc k).toMatrix : Matrix _ _ ℂ) * F' *
          (cornerChart a J sc k).symm.toMatrix) *
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') := by
    simp only [← Matrix.mul_assoc, hK₁]
    simp only [Matrix.mul_assoc, hK₂]
  rw [submatrix_localOfRef _ (prodCongr_chamberEquiv_mem_chartRows_iff hNK ha hdvd hodd hN r b k),
    submatrix_toMatrix_mul_mul_of_map (cornerChart_blockSymm_smul hNK ha hdvd hodd hN r b k), hF,
    hR, hA, localOfRef_mul_mul hV]

/-- **Covariance of the pieces along a chart** `h_k res X⁻¹ ext h_k`: in the setting of
`submatrix_localOfRef_cornerChart_blockSymm_smul` with `S S' = 1`, if `X` at the chamber lifts of
`h` is `(1 ⊗ S) X' (1 ⊗ S')`, the piece of the cube `g_K k` at the chamber lifts of `g` is
`(1 ⊗ S)` times the piece of `X'` at `k` times `(1 ⊗ S')` (`submatrix_chartInverse_of_map`,
`submatrix_cutoffMatrix_blockSymm_smul`). -/
theorem submatrix_cutoffMatrix_chartInverse_blockSymm_smul {N K a J sc : ℕ} [NeZero N]
    [NeZero K] [NeZero a] (hNK : sc * K = N) (ha : Odd a) (hdvd : a ∣ sc) (hodd : Odd (sc / a))
    (hN : chartWidth a J ≤ N) (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (X X' : Matrix (((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (k : Fin (n + 1) → ZMod K)
    (hX : X.submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth a J) r 0)) r).prodCongr
          (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth a J) r 0)) r).prodCongr
          (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        X' * ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) _
          ℂ) ⊗ₖ S')) :
    (cutoffMatrix (s := s) (N := N) sc (blockSymm 1 r b • k) *
        chartInverse (cornerChart (s := s) (N := N) a J sc (blockSymm 1 r b • k)) X *
        cutoffMatrix sc (blockSymm 1 r b • k)).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        (cutoffMatrix sc k * chartInverse (cornerChart (s := s) (N := N) a J sc k) X' *
          cutoffMatrix sc k) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') := by
  have hπ := cornerChart_blockSymm_smul (s := s) hNK ha hdvd hodd hN r b k
  rw [← submatrix_mul_equiv _ _ _
      ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) _,
    ← submatrix_mul_equiv _ _ _
      ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) _,
    submatrix_cutoffMatrix_blockSymm_smul hNK, submatrix_chartInverse_of_map hπ, hX,
    chartInverse_cornerChart_kronecker_one_mul_mul k hS]
  simp only [← Matrix.mul_assoc, cutoffMatrix_mul_kronecker_one]
  simp only [Matrix.mul_assoc, ← cutoffMatrix_mul_kronecker_one]

/-- **Covariance of the defects along a chart** `⁅h_k, F⁆ res X⁻¹ ext h_k`: in the setting of
`submatrix_cutoffMatrix_chartInverse_blockSymm_smul`, if moreover `F` at the chamber lifts of `g`
is `(1 ⊗ S) F' (1 ⊗ S')`, the defect of the cube `g_K k` at the chamber lifts of `g` is
`(1 ⊗ S)` times the defect of `F'`, `X'` at `k` times `(1 ⊗ S')`. -/
theorem submatrix_lie_cutoffMatrix_chartInverse_blockSymm_smul {N K a J sc : ℕ} [NeZero N]
    [NeZero K] [NeZero a] (hNK : sc * K = N) (ha : Odd a) (hdvd : a ∣ sc) (hodd : Odd (sc / a))
    (hN : chartWidth a J ≤ N) (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (X X' : Matrix (((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (k : Fin (n + 1) → ZMod K)
    (hX : X.submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth a J) r 0)) r).prodCongr
          (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth a J) r 0)) r).prodCongr
          (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        X' * ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) _
          ℂ) ⊗ₖ S'))
    (hF : F.submatrix ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr
          (Equiv.refl s)) ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr
          (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) * F' *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S')) :
    (⁅cutoffMatrix (s := s) (N := N) sc (blockSymm 1 r b • k), F⁆ *
        chartInverse (cornerChart (s := s) (N := N) a J sc (blockSymm 1 r b • k)) X *
        cutoffMatrix sc (blockSymm 1 r b • k)).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        (⁅cutoffMatrix (s := s) (N := N) sc k, F'⁆ *
          chartInverse (cornerChart (s := s) (N := N) a J sc k) X' * cutoffMatrix sc k) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') := by
  have hπ := cornerChart_blockSymm_smul (s := s) hNK ha hdvd hodd hN r b k
  have hSS : ∀ Y : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ,
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
        (((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) * Y) = Y := fun Y ↦ by
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, mul_eq_one_comm.1 hS,
      one_kronecker_one, Matrix.one_mul]
  rw [← submatrix_mul_equiv _ _ _
      ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) _,
    ← submatrix_mul_equiv _ _ _
      ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) _,
    Ring.lie_def, submatrix_sub, Pi.sub_apply, Pi.sub_apply,
    ← submatrix_mul_equiv _ _ _
      ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) _,
    ← submatrix_mul_equiv _ _ _
      ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) _,
    submatrix_cutoffMatrix_blockSymm_smul hNK, hF, ← Ring.lie_def,
    lie_cutoffMatrix_kronecker_one_mul_mul, submatrix_chartInverse_of_map hπ, hX,
    chartInverse_cornerChart_kronecker_one_mul_mul k hS]
  simp only [Matrix.mul_assoc, hSS, ← cutoffMatrix_mul_kronecker_one]

/-- **Covariance of the local operators of a perturbation**: with `g`, `g_K`, `h` as in
`cornerChart_blockSymm_smul` (`a = L ℓ₁`), if the auxiliary operator of `g_K k` at the chamber
lifts of `h` is `(1 ⊗ S) R'_k (1 ⊗ S')` and the perturbation at those of `g` is
`(1 ⊗ S) F' (1 ⊗ S')`, the local operator `R + 1_{rows} (π F π♯ - R)` of `g_K k` at the lifts of
`h` is `(1 ⊗ S)` times that of `R'`, `F'` at `k` times `(1 ⊗ S')`. -/
theorem submatrix_perturbedLocalOperator_blockSymm_smul {N K L ℓ₁ J sc : ℕ} [NeZero N]
    [NeZero K] [NeZero L] [NeZero ℓ₁] (hNK : sc * K = N) (ha : Odd (L * ℓ₁))
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (hN : chartWidth (L * ℓ₁) J ≤ N)
    (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ) (S S' : Matrix s s ℂ)
    (R R' : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (k : Fin (n + 1) → ZMod K)
    (hR : (R (blockSymm 1 r b • k)).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth (L * ℓ₁) J) r 0)) r).prodCongr
          (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth (L * ℓ₁) J) r 0)) r).prodCongr
          (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) _
          ℂ) ⊗ₖ S) * R' k *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) _
          ℂ) ⊗ₖ S'))
    (hF : F.submatrix ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr
          (Equiv.refl s)) ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr
          (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) * F' *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S')) :
    (perturbedLocalOperator L ℓ₁ J sc R F (blockSymm 1 r b • k)).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth (L * ℓ₁) J) r 0)) r).prodCongr
          (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth (L * ℓ₁) J) r 0)) r).prodCongr
          (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) _
          ℂ) ⊗ₖ S) * perturbedLocalOperator L ℓ₁ J sc R' F' k *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) _
          ℂ) ⊗ₖ S') :=
  submatrix_localOfRef_cornerChart_blockSymm_smul hNK ha hdvd hodd hN r b S S' _ _ F F' k hR hF

/-- **Covariance of the pieces** `h_k S_k h_k` of the parametrix, `S_k = res F'_k⁻¹ ext`: in the
setting of `submatrix_perturbedLocalOperator_blockSymm_smul` with `S S' = 1`, the piece of the cube
`g_K k` at the chamber lifts of `g` is `(1 ⊗ S)` times the piece of `R'`, `F'` at `k` times
`(1 ⊗ S')` (`submatrix_chartInverse_of_map`, `submatrix_cutoffMatrix_blockSymm_smul`). -/
theorem submatrix_perturbedParametrixPiece_blockSymm_smul {N K L ℓ₁ J sc : ℕ} [NeZero N]
    [NeZero K] [NeZero L] [NeZero ℓ₁] (hNK : sc * K = N) (ha : Odd (L * ℓ₁))
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (hN : chartWidth (L * ℓ₁) J ≤ N)
    (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (R R' : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (k : Fin (n + 1) → ZMod K)
    (hR : (R (blockSymm 1 r b • k)).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth (L * ℓ₁) J) r 0)) r).prodCongr
          (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth (L * ℓ₁) J) r 0)) r).prodCongr
          (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) _
          ℂ) ⊗ₖ S) * R' k *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) _
          ℂ) ⊗ₖ S'))
    (hF : F.submatrix ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr
          (Equiv.refl s)) ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr
          (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) * F' *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S')) :
    (perturbedParametrixPiece L ℓ₁ J sc R F (blockSymm 1 r b • k)).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        perturbedParametrixPiece L ℓ₁ J sc R' F' k *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') :=
  submatrix_cutoffMatrix_chartInverse_blockSymm_smul hNK ha hdvd hodd hN r b hS _ _ k
    (submatrix_perturbedLocalOperator_blockSymm_smul hNK ha hdvd hodd hN r b S S' R R' F F' k hR
      hF)

/-- **Covariance of the defects** `⁅h_k, F⁆ S_k h_k` of the parametrix: in the setting of
`submatrix_perturbedParametrixPiece_blockSymm_smul`, the defect of the cube `g_K k` at the chamber
lifts of `g` is `(1 ⊗ S)` times the defect of `R'`, `F'` at `k` times `(1 ⊗ S')`. -/
theorem submatrix_perturbedParametrixDefect_blockSymm_smul {N K L ℓ₁ J sc : ℕ} [NeZero N]
    [NeZero K] [NeZero L] [NeZero ℓ₁] (hNK : sc * K = N) (ha : Odd (L * ℓ₁))
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (hN : chartWidth (L * ℓ₁) J ≤ N)
    (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (R R' : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (k : Fin (n + 1) → ZMod K)
    (hR : (R (blockSymm 1 r b • k)).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth (L * ℓ₁) J) r 0)) r).prodCongr
          (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth (L * ℓ₁) J) r 0)) r).prodCongr
          (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) _
          ℂ) ⊗ₖ S) * R' k *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) _
          ℂ) ⊗ₖ S'))
    (hF : F.submatrix ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr
          (Equiv.refl s)) ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr
          (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) * F' *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S')) :
    (perturbedParametrixDefect L ℓ₁ J sc R F (blockSymm 1 r b • k)).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        perturbedParametrixDefect L ℓ₁ J sc R' F' k *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') :=
  submatrix_lie_cutoffMatrix_chartInverse_blockSymm_smul hNK ha hdvd hodd hN r b hS _ _ F F' k
    (submatrix_perturbedLocalOperator_blockSymm_smul hNK ha hdvd hodd hN r b S S' R R' F F' k hR
      hF) hF

/-- **Covariance of the polymer propagators** `S'(Z)` (`perturbedPolymerKernel`): in the setting of
`submatrix_perturbedParametrixPiece_blockSymm_smul`, with the auxiliary operators covariant at
every cube and polymer supports `X'` carried by `g_K` to their images under a relabelling `σ`
of the polymer cubes (`X' (g_K k) = σ (X' k)`; e.g. `X' k = {k}`, `σ = g_K`:
`image_singleton_blockSymm_smul`), the polymer propagator of `σ Z` at the chamber lifts of `g` is
`(1 ⊗ S) S'(Z) (1 ⊗ S')` for `R'`, `F'`: the walks of support `σ Z` are the `g_K`-images of those
of support `Z` (`Parametrix.submatrix_polymerPart_eq_of_equiv`). -/
theorem submatrix_perturbedPolymerKernel_blockSymm_smul {N K L ℓ₁ J sc : ℕ} [NeZero N]
    [NeZero K] [NeZero L] [NeZero ℓ₁] (hNK : sc * K = N) (ha : Odd (L * ℓ₁))
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (hN : chartWidth (L * ℓ₁) J ≤ N)
    (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (R R' : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (σ : κ' ≃ κ')
    (hX : ∀ k, X' (blockSymm 1 r b • k) = (X' k).image σ)
    (hR : ∀ k, (R (blockSymm 1 r b • k)).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth (L * ℓ₁) J) r 0)) r).prodCongr
          (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth (L * ℓ₁) J) r 0)) r).prodCongr
          (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) _
          ℂ) ⊗ₖ S) * R' k *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) _
          ℂ) ⊗ₖ S'))
    (hF : F.submatrix ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr
          (Equiv.refl s)) ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr
          (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) * F' *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S'))
    (Z : Finset κ') :
    (perturbedPolymerKernel L ℓ₁ J sc R F X' (Z.image σ)).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        perturbedPolymerKernel L ℓ₁ J sc R' F' X' Z *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') := by
  have hS' : S' * S = 1 := mul_eq_one_comm.1 hS
  exact submatrix_polymerKernel_comp_equiv
    ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
    (MulAction.toPerm (blockSymm 1 r b))
    ⟨(1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S,
      (1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S',
      by rw [← mul_kronecker_mul, Matrix.one_mul, hS, one_kronecker_one],
      by rw [← mul_kronecker_mul, Matrix.one_mul, hS', one_kronecker_one]⟩
    (fun k ↦ submatrix_perturbedParametrixPiece_blockSymm_smul hNK ha hdvd hodd hN r b hS R R'
      F F' k (hR k) hF)
    (fun k ↦ submatrix_perturbedParametrixDefect_blockSymm_smul hNK ha hdvd hodd hN r b hS R R'
      F F' k (hR k) hF) X' σ hX Z

/-- The singleton supports `X' k = {k}` are covariant, with `σ = g_K`: the witness of the
support hypothesis of `submatrix_perturbedPolymerKernel_blockSymm_smul`. -/
theorem singleton_blockSymm_smul_eq_image {K : ℕ} (r : SignedPerm (Fin (n + 1)))
    (b : Fin (n + 1) → ℤ) (k : Fin (n + 1) → ZMod K) :
    ({blockSymm 1 r b • k} : Finset (Fin (n + 1) → ZMod K)) =
      ({k} : Finset (Fin (n + 1) → ZMod K)).image (MulAction.toPerm (blockSymm 1 r b)) := by
  rw [image_singleton, MulAction.toPerm_apply]

end Pieces

/-! ### The polymer propagators and the local determinant terms -/

section Determinant

/-- **The local determinant term is invariant under relabellings** `e` of the coarse and `f` of
the fine indices: `S(e ·, e ·)`, `P(e ·, e ·)`, `𝒬(e ·, f ·)`, `𝒬♯(f ·, e ·)` and `G(f ·, f ·)`
give the same term (`localDeterminant_conj_conj` with the permutation matrices of `e`, `f`). -/
theorem localDeterminant_submatrix {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V]
    (S P : Matrix ι ι ℂ) (b c ab2 : ℝ) (Q : Matrix ι V ℂ) (Q' : Matrix V ι ℂ)
    (G : ℝ → Matrix V V ℂ) (e : ι ≃ ι) (f : V ≃ V) :
    localDeterminant (S.submatrix e e) (P.submatrix e e) b c ab2 (Q.submatrix e f)
        (Q'.submatrix f e) (fun y ↦ (G y).submatrix f f) =
      localDeterminant S P b c ab2 Q Q' G := by
  classical
  have hW : (e.toPEquiv.toMatrix : Matrix ι ι ℂ) * e.symm.toPEquiv.toMatrix = 1 := by
    rw [← toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm, Equiv.toPEquiv_refl,
      toMatrix_refl]
  have hW' : (e.symm.toPEquiv.toMatrix : Matrix ι ι ℂ) * e.toPEquiv.toMatrix = 1 := by
    rw [← toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self, Equiv.toPEquiv_refl,
      toMatrix_refl]
  have hU : (f.symm.toPEquiv.toMatrix : Matrix V V ℂ) * f.toPEquiv.toMatrix = 1 := by
    rw [← toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self, Equiv.toPEquiv_refl,
      toMatrix_refl]
  have h := localDeterminant_conj_conj S P b c ab2 Q Q' G hU hW hW'
  simp only [toMatrix_toPEquiv_mul, mul_toMatrix_toPEquiv, Equiv.symm_symm,
    submatrix_submatrix, Function.comp_id, Function.id_comp] at h
  exact h

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **Covariance of FBM1's polymer propagators `S_y(Z, A)`** (`blockedPropagatorC`) under the
block symmetries, for an even spin intertwiner: for FBM1's aligned windows (`L ℓ₁ ∣ s`, `L ℓ₁` and
`s / (L ℓ₁)` odd, `s K = N`), `g = blockSymm s r t` on the torus, `g_K = blockSymm 1 r t` on the
cubes, `Φ` the chamber lift of `g`, `S S' = 1` with `w(r r', i) = S w(r', i) S'` and
`S' Γ S = Γ`, supports with `X' (g_K k) = σ (X' k)`, and block maps `𝒬₂`, `𝒬₂♯` whose fine means
are the transported ones of `𝒬`, `𝒬♯` (`(1 ⊗ S') (𝒬♯ 𝒬)(Φ ·, Φ ·) (1 ⊗ S) = 𝒬₂♯ 𝒬₂` and
`(1 ⊗ S') (𝒬♯ P 𝒬)(Φ ·, Φ ·) (1 ⊗ S) = 𝒬₂♯ P₂ 𝒬₂`), the polymer propagator of `Z` at
`e^{i q φ_g* A}` with `𝒬₂`, `𝒬₂♯`, `P₂` is `(1 ⊗ S') S_y(σ Z, A)(Φ ·, Φ ·) (1 ⊗ S)`. -/
theorem blockedPropagatorC_pullback_blockSymm {N K L ℓ₁ sc : ℕ} [NeZero N] [NeZero K]
    [NeZero L] [NeZero ℓ₁] (hNK : sc * K = N) (ha : Odd (L * ℓ₁)) (hdvd : L * ℓ₁ ∣ sc)
    (hodd : Odd (sc / (L * ℓ₁))) (hN : chartWidth (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) ≤ N)
    (M q : ℝ) (Γ : Matrix s s ℂ) (a b bL : ℝ) (r : SignedPerm (Fin (n + 1)))
    (t : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (hΓ : S' * Γ * S = Γ) {B₁ : Type*} [Fintype B₁]
    (Q Q₂ : Matrix (B₁ × s) (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (Q' Q₂' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ)
    (P P₂ : Matrix (B₁ × s) (B₁ × s) ℂ)
    (h₁ :
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
        (Q' * Q).submatrix
          ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s))
          ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s)) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) =
        Q₂' * Q₂)
    (h₂ :
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
        (Q' * P * Q).submatrix
          ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s))
          ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s)) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) =
        Q₂' * P₂ * Q₂)
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (σ : κ' ≃ κ')
    (hX : ∀ c, X' (blockSymm 1 r t • c) = (X' c).image σ) (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) :
    blockedPropagatorC γ w ρ (ZMod.torusCast N) L ℓ₁ M sc Γ a b bL
        (expLinkC q (CubicalCochain.pullback
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).toFun
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).dirs
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).sign
          (fun μ ↦ ZMod.torusCast N (Pi.single μ 1)) 1 A)) Q₂ Q₂' P₂ X' Z =
      fun y ↦
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
        (blockedPropagatorC γ w ρ (ZMod.torusCast N) L ℓ₁ M sc Γ a b bL (expLinkC q A) Q
          Q' P X' (Z.image σ) y).submatrix
          ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s))
          ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s)) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) := by
  funext y
  have hS' : S' * S = 1 := mul_eq_one_comm.1 hS
  have hp := ZMod.torusCast_single (ι := Fin (n + 1)) N
  have hRr := signedPerm_toLatticeIsometry (blockSymm sc r t) hp
  have hφ : ∀ x v, MulAction.toPerm (blockSymm sc r t) (x + ZMod.torusCast N v) =
      MulAction.toPerm (blockSymm sc r t) x + ZMod.torusCast N (r • v) := fun x v ↦ by
    have h := ((blockSymm sc r t).toLatticeIsometry hp).toFun_add x v
    rw [hRr] at h
    exact h
  have hz : ∀ x i, bondPhaseC (ZMod.torusCast N) (expLinkC q A)
      (chamberMap (MulAction.toPerm (blockSymm sc r t)) r x) i =
      bondPhaseC (ZMod.torusCast N) (expLinkC q (CubicalCochain.pullback
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).toFun
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).dirs
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).sign
          (fun μ ↦ ZMod.torusCast N (Pi.single μ 1)) 1 A)) x i := fun x i ↦ by
    have h := bondPhaseC_expLinkC_pullback ((blockSymm sc r t).toLatticeIsometry hp) q A x i
    rw [hRr] at h
    exact h
  have hSu :
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s)) *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) := by
    rw [show ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr
        (Equiv.refl s) : _ → _) =
        Prod.map (chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r) id from rfl,
      ← kroneckerMap_submatrix_submatrix, submatrix_one_equiv, submatrix_id_id,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hΓ]
  have hF := submatrix_prodCongr_blockedChamberDiracC_eq_mul_mul M hφ hz hS hB
    ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) (Q' * Q) (Q' * P * Q)
    (blockPenaltyCoeffs a b bL y)
  rw [hSu, h₁, h₂] at hF
  have hR := fun c ↦ submatrix_prodCongr_chartBlockedChamberDiracC_expLinkC_pullback
      (J := 3 * (sc / (L * ℓ₁)) / 2) hNK ha hdvd hodd M q r t hS hB c A Γ (Q' * Q) (Q' * P * Q)
      (blockPenaltyCoeffs a b bL y)
  simp only [hΓ, h₁, h₂] at hR
  have key := submatrix_perturbedPolymerKernel_blockSymm_smul hNK ha hdvd hodd hN r t hS
    (fun c ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ M (3 * (sc / (L * ℓ₁)) / 2) sc c (expLinkC q A)
      Γ (Q' * Q) (Q' * P * Q) (blockPenaltyCoeffs a b bL y))
    (fun c ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ M (3 * (sc / (L * ℓ₁)) / 2) sc c
      (expLinkC q (CubicalCochain.pullback
        ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).toFun
        ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).dirs
        ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).sign
        (fun μ ↦ ZMod.torusCast N (Pi.single μ 1)) 1 A))
      Γ (Q₂' * Q₂) (Q₂' * P₂ * Q₂) (blockPenaltyCoeffs a b bL y)) _ _ X' σ hX hR hF Z
  generalize hD : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
    ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) = D at key ⊢
  generalize hD' : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
    ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') = D' at key ⊢
  have hDD : D' * D = 1 := by
    rw [← hD, ← hD', ← mul_kronecker_mul, Matrix.one_mul, hS', one_kronecker_one]
  have hcancel : ∀ T : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ, D' * (D * T * D') * D = T :=
    fun T ↦ by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hDD, Matrix.one_mul, Matrix.mul_assoc, hDD,
        Matrix.mul_one]
  simp only [blockedPropagatorC]
  rw [key, hcancel]

omit [DecidableEq s] in
/-- **A spin-diagonal involution is carried by every relabelling** `g` of the sites fixed by the
spin intertwiner: `(1 ⊗ S') (1 ⊗ Γ)(g ·, g ·) (1 ⊗ S) = 1 ⊗ Γ` for `S' Γ S = Γ` (the witness of
the coarse hypothesis of `localDeterminantC_pullback_blockSymm` at FBM1's `Su = 1 ⊗ γ₅`). -/
theorem one_kronecker_mul_submatrix_mul_one_kronecker {B : Type*} [DecidableEq B] [Fintype B]
    (g : B ≃ B) {S S' Γ : Matrix s s ℂ} (hΓ : S' * Γ * S = Γ) :
    ((1 : Matrix B B ℂ) ⊗ₖ S') *
        ((1 : Matrix B B ℂ) ⊗ₖ Γ).submatrix (g.prodCongr (Equiv.refl s))
          (g.prodCongr (Equiv.refl s)) * ((1 : Matrix B B ℂ) ⊗ₖ S) =
      (1 : Matrix B B ℂ) ⊗ₖ Γ := by
  rw [show (g.prodCongr (Equiv.refl s) : _ → _) = Prod.map g id from rfl,
    ← kroneckerMap_submatrix_submatrix, submatrix_one_equiv, submatrix_id_id,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hΓ]

/-- **Reduction of the covariance of FBM1's local determinant terms** (FBM1 Proposition 6.1,
"covariant under the lattice step group", even spin intertwiners) **to the covariance of the
block maps**: in the setting of `blockedPropagatorC_pullback_blockSymm`, with a relabelling
`g_B` of the blocks, block maps `𝒬₂ = 𝒬(g_B ·, Φ ·)`, `𝒬₂♯ = 𝒬♯(Φ ·, g_B ·)` commuting with the
spin matrices (`𝒬₂ (1 ⊗ S) = (1 ⊗ S) 𝒬₂`, `(1 ⊗ S') 𝒬₂♯ = 𝒬₂♯ (1 ⊗ S')`), and coarse data
`Su₂ = (1 ⊗ S') Su(g_B ·, g_B ·) (1 ⊗ S)`, `P₂ = (1 ⊗ S') P(g_B ·, g_B ·) (1 ⊗ S)`, the local
determinant term of `Z` at `e^{i q φ_g* A}` with `Su₂`, `P₂`, `𝒬₂`, `𝒬₂♯` is that of `σ Z` at
`e^{i q A}` with `Su`, `P`, `𝒬`, `𝒬♯`. At FBM1's block maps the hypotheses on `𝒬₂`, `𝒬₂♯` are
discharged in `localDeterminantC_pullback_blockSymm`. -/
theorem localDeterminant_blockedPropagatorC_pullback_blockSymm {N K L ℓ₁ sc : ℕ} [NeZero N]
    [NeZero K] [NeZero L] [NeZero ℓ₁] (hNK : sc * K = N) (ha : Odd (L * ℓ₁))
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN : chartWidth (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) ≤ N) (M q : ℝ) (Γ : Matrix s s ℂ)
    (a b bL ab2 : ℝ) (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (hΓ : S' * Γ * S = Γ) {B₁ : Type*} [Fintype B₁] [DecidableEq B₁] (gB : B₁ ≃ B₁)
    (Su Su₂ P P₂ : Matrix (B₁ × s) (B₁ × s) ℂ)
    (hSu : ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S') *
      Su.submatrix (gB.prodCongr (Equiv.refl s)) (gB.prodCongr (Equiv.refl s)) *
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S) = Su₂)
    (hP : ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S') *
      P.submatrix (gB.prodCongr (Equiv.refl s)) (gB.prodCongr (Equiv.refl s)) *
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S) = P₂)
    (Q Q₂ : Matrix (B₁ × s) (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (Q' Q₂' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ)
    (hQ : Q₂ = Q.submatrix (gB.prodCongr (Equiv.refl s))
      ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s)))
    (hQ' : Q₂' = Q'.submatrix
      ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s))
      (gB.prodCongr (Equiv.refl s)))
    (hQS : Q₂ * ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S) * Q₂)
    (hQS' : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') * Q₂' =
      Q₂' * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S'))
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (σ : κ' ≃ κ')
    (hX : ∀ c, X' (blockSymm 1 r t • c) = (X' c).image σ) (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) :
    localDeterminant Su₂ P₂ b bL ab2 Q₂ Q₂'
        (blockedPropagatorC γ w ρ (ZMod.torusCast N) L ℓ₁ M sc Γ a b bL
          (expLinkC q (CubicalCochain.pullback
            ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).toFun
            ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).dirs
            ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single N)).sign
            (fun μ ↦ ZMod.torusCast N (Pi.single μ 1)) 1 A)) Q₂ Q₂' P₂ X' Z) =
      localDeterminant Su P b bL ab2 Q Q'
        (blockedPropagatorC γ w ρ (ZMod.torusCast N) L ℓ₁ M sc Γ a b bL (expLinkC q A) Q Q' P X'
          (Z.image σ)) := by
  have hS' : S' * S = 1 := mul_eq_one_comm.1 hS
  have hc : ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S') * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hS', one_kronecker_one]
  have hc' : ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S) * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S') = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hS, one_kronecker_one]
  have hf : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hS, one_kronecker_one]
  have hQc : ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S') * Q₂ *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) = Q₂ := by
    rw [Matrix.mul_assoc, hQS, ← Matrix.mul_assoc, hc, Matrix.one_mul]
  have hQc' : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') * Q₂' *
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S) = Q₂' := by
    rw [hQS', Matrix.mul_assoc, hc, Matrix.mul_one]
  have h₁ : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
      (Q' * Q).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s)) *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) = Q₂' * Q₂ := by
    rw [← submatrix_mul_equiv Q' Q _ (gB.prodCongr (Equiv.refl s)) _, ← hQ, ← hQ']
    simp only [Matrix.mul_assoc]
    rw [hQS, ← Matrix.mul_assoc _ Q₂', hQS', Matrix.mul_assoc Q₂', ← Matrix.mul_assoc _ _ Q₂, hc,
      Matrix.one_mul]
  have h₂ : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
      (Q' * P * Q).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s)) *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) = Q₂' * P₂ * Q₂ := by
    rw [← submatrix_mul_equiv (Q' * P) Q _ (gB.prodCongr (Equiv.refl s)) _,
      ← submatrix_mul_equiv Q' P _ (gB.prodCongr (Equiv.refl s)) _, ← hQ, ← hQ', ← hP]
    simp only [Matrix.mul_assoc]
    rw [hQS, ← Matrix.mul_assoc _ Q₂', hQS']
    simp only [Matrix.mul_assoc]
  rw [blockedPropagatorC_pullback_blockSymm γ w ρ hNK ha hdvd hodd hN M q Γ a b bL r t hS hB hΓ Q
    Q₂ Q' Q₂' P P₂ h₁ h₂ X' σ hX Z A]
  have h := localDeterminant_conj_conj
    (Su.submatrix (gB.prodCongr (Equiv.refl s)) (gB.prodCongr (Equiv.refl s)))
    (P.submatrix (gB.prodCongr (Equiv.refl s)) (gB.prodCongr (Equiv.refl s))) b bL ab2 Q₂ Q₂'
    (fun y ↦ (blockedPropagatorC γ w ρ (ZMod.torusCast N) L ℓ₁ M sc Γ a b bL (expLinkC q A) Q Q' P
      X' (Z.image σ) y).submatrix
      ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s))
      ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s))) hf hc hc'
  rw [hSu, hP, hQc, hQc'] at h
  rw [h, hQ, hQ']
  exact localDeterminant_submatrix Su P b bL ab2 Q Q' _ (gB.prodCongr (Equiv.refl s))
    ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s))

/-- **Covariance of FBM1's local determinant terms `Ẽ(Z, A)`** (`localDeterminantC`) under the
block symmetries with an even spin intertwiner (FBM1 Proposition 6.1, "covariant under the lattice
step group", for the maps with an even intertwiner): on the torus `(ℤ/L^k N')^{n+1}` with the lift
`torusLift` and the unit blocks `torusCoarse (L^k) N'`, for FBM1's aligned windows (`L` odd,
`L ℓ₁ ∣ s`, `L ℓ₁` and `s / (L ℓ₁)` odd, `L^k ∣ s`, `s K = L^k N'`), `g = blockSymm s r t`,
`g_K = blockSymm 1 r t` on the cubes and `g_B = blockSymm (s / L^k) r t` on the blocks, an even
spin intertwiner `S S' = 1` of `r` (`w(r r', i) = S w(r', i) S'`) with `S' Γ S = Γ`, a coarse
involution carried by `g_B` (`(1 ⊗ S') Su(g_B ·, g_B ·) (1 ⊗ S) = Su`; at `Su = 1 ⊗ Γ`:
`one_kronecker_mul_submatrix_mul_one_kronecker`), coarse projections
`P₂ = (1 ⊗ S') P(g_B ·, g_B ·) (1 ⊗ S)` and supports with `X' (g_K k) = σ (X' k)`
(`singleton_blockSymm_smul_eq_image`): `Ẽ(Z, φ_g* A)` with `P₂` is `Ẽ(σ Z, A)` with `P`. The
block maps of `φ_g* A` are those of `A` relabelled by `g_B` and the chamber lift of `g`
(`blockAverageUnits_blockLiftUnits_nestedPhaseMap_pullback_blockSymm`); the rest is
`localDeterminant_blockedPropagatorC_pullback_blockSymm`. In FBM1's doubled spinors
`γ = diag(σ, -σ)`, `Γ = γ₅` every `r` has such an intertwiner
(`exists_bondHopping_intertwiner_fromBlocks`), so no odd intertwiner is needed; FBM1's
transported coarse mean is covariant (`blockMeanUnits_coarseTransportMap_pullback_blockSymm`),
which gives `symmetrizedTerm_localDeterminantC_coarseTransportMap_pullback_blockSymm`. -/
theorem localDeterminantC_pullback_blockSymm {L N' K ℓ₁ sc : ℕ} [NeZero L] [NeZero N']
    [NeZero K] [NeZero ℓ₁] (k : ℕ) (hL : Odd L) (hNK : sc * K = L ^ k * N')
    (ha : Odd (L * ℓ₁)) (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (hk : L ^ k ∣ sc)
    (hN : chartWidth (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) ≤ L ^ k * N') (M : ℝ)
    (Γ : Matrix s s ℂ) (b bL q : ℝ) (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (hΓ : S' * Γ * S = Γ)
    (Su P P₂ : Matrix ((Fin (n + 1) → ZMod N') × s) ((Fin (n + 1) → ZMod N') × s) ℂ)
    (hSu : ((1 : Matrix (Fin (n + 1) → ZMod N') (Fin (n + 1) → ZMod N') ℂ) ⊗ₖ S') *
      Su.submatrix ((MulAction.toPerm (blockSymm (sc / L ^ k) r t)).prodCongr (Equiv.refl s))
        ((MulAction.toPerm (blockSymm (sc / L ^ k) r t)).prodCongr (Equiv.refl s)) *
      ((1 : Matrix (Fin (n + 1) → ZMod N') (Fin (n + 1) → ZMod N') ℂ) ⊗ₖ S) = Su)
    (hP : ((1 : Matrix (Fin (n + 1) → ZMod N') (Fin (n + 1) → ZMod N') ℂ) ⊗ₖ S') *
      P.submatrix ((MulAction.toPerm (blockSymm (sc / L ^ k) r t)).prodCongr (Equiv.refl s))
        ((MulAction.toPerm (blockSymm (sc / L ^ k) r t)).prodCongr (Equiv.refl s)) *
      ((1 : Matrix (Fin (n + 1) → ZMod N') (Fin (n + 1) → ZMod N') ℂ) ⊗ₖ S) = P₂)
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (σ : κ' ≃ κ')
    (hX : ∀ c, X' (blockSymm 1 r t • c) = (X' c).image σ) (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ) :
    localDeterminantC γ w ρ (ZMod.torusCast (L ^ k * N')) (EuclideanSpace.torusCoarse (L ^ k) N')
        L ℓ₁ M sc Γ b bL q k ZMod.torusLift Su P₂ X' Z
        (CubicalCochain.pullback
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * N'))).toFun
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * N'))).dirs
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * N'))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * N') (Pi.single μ 1)) 1 A) =
      localDeterminantC γ w ρ (ZMod.torusCast (L ^ k * N')) (EuclideanSpace.torusCoarse (L ^ k) N')
        L ℓ₁ M sc Γ b bL q k ZMod.torusLift Su P X' (Z.image σ) A := by
  obtain ⟨a, hg, hgB⟩ : ∃ a, blockSymm sc r t = blockSymm (L ^ k) r a ∧
      blockSymm 1 r a = blockSymm (sc / L ^ k) r t := by
    have hsc : Odd sc := by
      rw [← Nat.div_mul_cancel hdvd]
      exact hodd.mul ha
    have hm : Odd (sc / L ^ k) := by
      rw [← Nat.div_mul_cancel hk] at hsc
      exact (Nat.odd_mul.1 hsc).1
    refine ⟨_, ?_, blockSymm_one_fineTranslation (sc / L ^ k) r t⟩
    conv_lhs => rw [← Nat.div_mul_cancel hk]
    exact blockSymm_mul_eq hL.pow hm r t
  obtain ⟨hQ, hQ'⟩ := blockAverageUnits_blockLiftUnits_nestedPhaseMap_pullback_blockSymm
    (s := s) (N' := N') hL q r a A
  rw [← hg, hgB] at hQ hQ'
  unfold localDeterminantC
  exact localDeterminant_blockedPropagatorC_pullback_blockSymm γ w ρ hNK ha hdvd hodd hN M q Γ _
    b bL _ r t hS hB hΓ _ Su Su P P₂ hSu hP _ _ _ _ hQ hQ'
    (blockAverageUnits_mul_kronecker_one _ _ S) (kronecker_one_mul_blockLiftUnits _ _ S') X' σ hX
    Z A

omit [DecidableEq s] [Fintype s] in
/-- **The symmetrized term of a covariant family is covariant**: if a map `f` of complex
connections commutes with `A ↦ -A` and `A ↦ Ā` and `Ẽ(f A) = Ẽ'(A)` for all `A`, then
`E^d(f A) = E'^d(A)`. -/
theorem symmetrizedTerm_comp_eq {E E' : Type*} {e : (E → ℂ) → ℂ} {e' : (E' → ℂ) → ℂ}
    {f : (E' → ℂ) → E → ℂ} (hneg : ∀ A, f (-A) = -f A) (hstar : ∀ A, f (star A) = star (f A))
    (h : ∀ A, e (f A) = e' A) (A : E' → ℂ) :
    symmetrizedTerm e (f A) = symmetrizedTerm e' A := by
  simp only [symmetrizedTerm, ← hstar, ← hneg, h]

/-- **Reduction of FBM1 Proposition 6.1 ("`E^d` covariant under the lattice step group") to the
covariance of the coarse projection**: in the setting of `localDeterminantC_pullback_blockSymm`,
for coarse projections `P(A)` depending on the connection with
`(1 ⊗ S') P(A)(g_B ·, g_B ·) (1 ⊗ S) = P(φ_g* A)` for all `A`, FBM1's symmetrized terms
`E^d(Z, A) = ¼ (Ẽ(Z, A) + Ẽ(Z, -A) + conj Ẽ(Z, Ā) + conj Ẽ(Z, -Ā))` (`symmetrizedTerm`) satisfy
`E^d(Z, φ_g* A) = E^d(σ Z, A)`. The hypothesis on `P` at FBM1's transported coarse mean
`P_L(A)` is `blockMeanUnits_coarseTransportMap_pullback_blockSymm`. -/
theorem symmetrizedTerm_localDeterminantC_pullback_blockSymm {L N' K ℓ₁ sc : ℕ} [NeZero L]
    [NeZero N'] [NeZero K] [NeZero ℓ₁] (k : ℕ) (hL : Odd L) (hNK : sc * K = L ^ k * N')
    (ha : Odd (L * ℓ₁)) (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (hk : L ^ k ∣ sc)
    (hN : chartWidth (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) ≤ L ^ k * N') (M : ℝ)
    (Γ : Matrix s s ℂ) (b bL q : ℝ) (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (hΓ : S' * Γ * S = Γ)
    (Su : Matrix ((Fin (n + 1) → ZMod N') × s) ((Fin (n + 1) → ZMod N') × s) ℂ)
    (hSu : ((1 : Matrix (Fin (n + 1) → ZMod N') (Fin (n + 1) → ZMod N') ℂ) ⊗ₖ S') *
      Su.submatrix ((MulAction.toPerm (blockSymm (sc / L ^ k) r t)).prodCongr (Equiv.refl s))
        ((MulAction.toPerm (blockSymm (sc / L ^ k) r t)).prodCongr (Equiv.refl s)) *
      ((1 : Matrix (Fin (n + 1) → ZMod N') (Fin (n + 1) → ZMod N') ℂ) ⊗ₖ S) = Su)
    (P : (CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ) →
      Matrix ((Fin (n + 1) → ZMod N') × s) ((Fin (n + 1) → ZMod N') × s) ℂ)
    (hP : ∀ A, ((1 : Matrix (Fin (n + 1) → ZMod N') (Fin (n + 1) → ZMod N') ℂ) ⊗ₖ S') *
      (P A).submatrix ((MulAction.toPerm (blockSymm (sc / L ^ k) r t)).prodCongr (Equiv.refl s))
        ((MulAction.toPerm (blockSymm (sc / L ^ k) r t)).prodCongr (Equiv.refl s)) *
      ((1 : Matrix (Fin (n + 1) → ZMod N') (Fin (n + 1) → ZMod N') ℂ) ⊗ₖ S) =
        P (CubicalCochain.pullback
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * N'))).toFun
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * N'))).dirs
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * N'))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * N') (Pi.single μ 1)) 1 A))
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (σ : κ' ≃ κ')
    (hX : ∀ c, X' (blockSymm 1 r t • c) = (X' c).image σ) (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ) :
    symmetrizedTerm (fun A ↦ localDeterminantC γ w ρ (ZMod.torusCast (L ^ k * N'))
        (EuclideanSpace.torusCoarse (L ^ k) N') L ℓ₁ M sc Γ b bL q k ZMod.torusLift Su (P A) X' Z
        A)
        (CubicalCochain.pullback
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * N'))).toFun
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * N'))).dirs
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * N'))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * N') (Pi.single μ 1)) 1 A) =
      symmetrizedTerm (fun A ↦ localDeterminantC γ w ρ (ZMod.torusCast (L ^ k * N'))
        (EuclideanSpace.torusCoarse (L ^ k) N') L ℓ₁ M sc Γ b bL q k ZMod.torusLift Su (P A) X'
        (Z.image σ) A) A :=
  symmetrizedTerm_comp_eq (fun A ↦ map_neg _ A) (fun A ↦ (CubicalCochain.star_pullback _ _ _ _ _
    A).symm) (fun A ↦ localDeterminantC_pullback_blockSymm γ w ρ k hL hNK ha hdvd hodd hk hN M Γ b
      bL q r t hS hB hΓ Su (P A) _ hSu (hP A) X' σ hX Z A) A

end Determinant

/-! ### The whole lattice step group in the doubled spinors -/

section Doubled

variable {n : ℕ} {u : Type*} [Fintype u] [DecidableEq u] {σ : Fin (n + 1) → Matrix u u ℂ}

/-- **Every signed permutation has an even spin intertwiner fixing `γ₅`** in the doubling
`γ = diag(σ, -σ)`, `γ₅ = (0 1; 1 0)` of a Clifford family `σ`: `S S' = 1`, `S γ_v S' = γ_{R v}`
and `S' γ₅ S = γ₅`. From `U σ_v U' = ε σ_{R v}` (`exists_spinIntertwiner`), `S = diag(U, U)` for
`ε = 1` and `S = γ₅ diag(U, U)` for `ε = -1`. -/
theorem exists_spinIntertwiner_fromBlocks_gammaFive
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0)
    (R : SignedPerm (Fin (n + 1))) :
    ∃ S S' : Matrix (u ⊕ u) (u ⊕ u) ℂ, S * S' = 1 ∧
      (∀ v, S * spinMatrix (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) v * S' =
        spinMatrix (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) (R • v)) ∧
      S' * fromBlocks 0 1 1 0 * S = fromBlocks 0 1 1 0 := by
  obtain ⟨U, U', hUU', ε, hε⟩ := exists_spinIntertwiner hσσ R
  have hU'U : U' * U = 1 := mul_eq_one_comm.1 hUU'
  have hsp : ∀ v, spinMatrix (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) v =
      fromBlocks (spinMatrix σ v) 0 0 (-spinMatrix σ v) := fun v ↦ by
    ext (i | i) (j | j) <;> simp [spinMatrix, Matrix.sum_apply, Finset.sum_neg_distrib]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · refine ⟨fromBlocks U 0 0 U, fromBlocks U' 0 0 U', ?_, fun v ↦ ?_, ?_⟩
    · simp [fromBlocks_multiply, hUU', fromBlocks_one]
    · have h := hε v
      simp only [Units.val_one, Int.cast_one, one_smul] at h
      rw [hsp, hsp, fromBlocks_multiply, fromBlocks_multiply]
      simp [h]
    · simp [fromBlocks_multiply, hU'U]
  · refine ⟨fromBlocks 0 U U 0, fromBlocks 0 U' U' 0, ?_, fun v ↦ ?_, ?_⟩
    · simp [fromBlocks_multiply, hUU', fromBlocks_one]
    · have h := hε v
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul,
        one_smul] at h
      rw [hsp, hsp, fromBlocks_multiply, fromBlocks_multiply]
      simp [h]
    · simp [fromBlocks_multiply, hU'U]

/-- **The hopping intertwiners of the doubled spinors** (the witness of the hypotheses `hB`,
`hΓ` of `localDeterminantC_pullback_blockSymm` for every element of the lattice step group): for
`γ = diag(σ, -σ)` and every `R` there are `S S' = 1` with `w(R r, i) = S w(r, i) S'` and
`S' γ₅ S = γ₅`. -/
theorem exists_bondHopping_intertwiner_fromBlocks
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (w : Fin (n + 2) → ℝ)
    (ρ : ℝ) (R : SignedPerm (Fin (n + 1))) :
    ∃ S S' : Matrix (u ⊕ u) (u ⊕ u) ℂ, S * S' = 1 ∧
      (∀ r i, bondHopping (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (R * r) i =
        S * bondHopping (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ r i * S') ∧
      S' * fromBlocks 0 1 1 0 * S = fromBlocks 0 1 1 0 := by
  obtain ⟨S, S', hSS', hε, hΓ⟩ := exists_spinIntertwiner_fromBlocks_gammaFive hσσ R
  refine ⟨S, S', hSS', fun r i ↦ ?_, hΓ⟩
  rw [bondHopping_eq_spinMatrix, bondHopping_eq_spinMatrix, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hSS', hε,
    bondDirection_mul]

/-- **Reduction of FBM1 Proposition 6.1 ("`E^d` covariant under the lattice step group") in the
doubled spinors to the covariance of the coarse projection**: for `γ = diag(σ, -σ)` (`σ` a
Clifford family; FBM1's chamber spinors at `σ` the Pauli matrices), the involution
`Su = 1 ⊗ γ₅`, `γ₅ = (0 1; 1 0)`, and spin-diagonal coarse projections `P(A)` (commuting with
every `1 ⊗ V`) with `P(A)(g_B ·, g_B ·) = P(φ_g* A)`, FBM1's symmetrized terms satisfy
`E^d(Z, φ_g* A) = E^d(σ' Z, A)` for **every** block symmetry `g = blockSymm s r t`: the spin
intertwiner is `exists_bondHopping_intertwiner_fromBlocks`. At FBM1's transported coarse mean
`P_L(A)` the hypotheses on `P` are `blockMeanUnits_coarseTransportMap_pullback_blockSymm` and
`kronecker_one_mul_blockMeanUnits` (`symmetrizedTerm_localDeterminantC_coarseTransportMap_
pullback_blockSymm`). -/
theorem symmetrizedTerm_localDeterminantC_pullback_blockSymm_fromBlocks
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (w : Fin (n + 2) → ℝ)
    (ρ : ℝ) {L N' K ℓ₁ sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] [NeZero ℓ₁] (k : ℕ)
    (hL : Odd L) (hNK : sc * K = L ^ k * N') (ha : Odd (L * ℓ₁)) (hdvd : L * ℓ₁ ∣ sc)
    (hodd : Odd (sc / (L * ℓ₁))) (hk : L ^ k ∣ sc)
    (hN : chartWidth (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) ≤ L ^ k * N') (M b bL q : ℝ)
    (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ)
    (P : (CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ) →
      Matrix ((Fin (n + 1) → ZMod N') × (u ⊕ u)) ((Fin (n + 1) → ZMod N') × (u ⊕ u)) ℂ)
    (hPs : ∀ A (V : Matrix (u ⊕ u) (u ⊕ u) ℂ),
      ((1 : Matrix (Fin (n + 1) → ZMod N') (Fin (n + 1) → ZMod N') ℂ) ⊗ₖ V) * P A =
        P A * ((1 : Matrix (Fin (n + 1) → ZMod N') (Fin (n + 1) → ZMod N') ℂ) ⊗ₖ V))
    (hP : ∀ A, (P A).submatrix
        ((MulAction.toPerm (blockSymm (sc / L ^ k) r t)).prodCongr (Equiv.refl (u ⊕ u)))
        ((MulAction.toPerm (blockSymm (sc / L ^ k) r t)).prodCongr (Equiv.refl (u ⊕ u))) =
        P (CubicalCochain.pullback
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * N'))).toFun
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * N'))).dirs
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * N'))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * N') (Pi.single μ 1)) 1 A))
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (σ' : κ' ≃ κ')
    (hX : ∀ c, X' (blockSymm 1 r t • c) = (X' c).image σ') (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ) :
    symmetrizedTerm (fun A ↦ localDeterminantC (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ
        (ZMod.torusCast (L ^ k * N')) (EuclideanSpace.torusCoarse (L ^ k) N') L ℓ₁ M sc
        (fromBlocks 0 1 1 0) b bL q k ZMod.torusLift (1 ⊗ₖ fromBlocks 0 1 1 0) (P A) X' Z A)
        (CubicalCochain.pullback
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * N'))).toFun
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * N'))).dirs
          ((blockSymm sc r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * N'))).sign
          (fun μ ↦ ZMod.torusCast (L ^ k * N') (Pi.single μ 1)) 1 A) =
      symmetrizedTerm (fun A ↦ localDeterminantC (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ
        (ZMod.torusCast (L ^ k * N')) (EuclideanSpace.torusCoarse (L ^ k) N') L ℓ₁ M sc
        (fromBlocks 0 1 1 0) b bL q k ZMod.torusLift (1 ⊗ₖ fromBlocks 0 1 1 0) (P A) X'
        (Z.image σ') A) A := by
  obtain ⟨S, S', hS, hB, hΓ⟩ := exists_bondHopping_intertwiner_fromBlocks hσσ w ρ r
  have hS' : S' * S = 1 := mul_eq_one_comm.1 hS
  refine symmetrizedTerm_localDeterminantC_pullback_blockSymm _ w ρ k hL hNK ha hdvd hodd hk hN M
    _ b bL q r t hS hB hΓ _ (one_kronecker_mul_submatrix_mul_one_kronecker _ hΓ) P
    (fun A ↦ ?_) X' σ' hX Z A
  rw [hP A, hPs, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hS', one_kronecker_one,
    Matrix.mul_one]

end Doubled


/-! ### FBM1's transported coarse mean under the block symmetries -/

section TransportedMean

open ZMod EuclideanSpace LatticeGauge.Abelian CubicalCochain

variable {n : ℕ}

/-- **FBM1's transports of the coarse sites are covariant under the block symmetries**: on the
torus `(ℤ/L^k L N')^{n+1}` with the blocks of side `L^k` (coarse sites `(ℤ/L N')^{n+1}`), for odd
`L`, `g = blockSymm (L^(k+1)) r a` on the sites and `H = blockSymm L r a` on the coarse sites,
`τ(φ_g* A)(z) = τ(A)(H z)` (`coarseTransportMap`). -/
theorem coarseTransportMap_pullback_blockSymm {L N' : ℕ} [NeZero L] [NeZero N'] (hL : Odd L)
    (k : ℕ) (r : SignedPerm (Fin (n + 1))) (a : Fin (n + 1) → ℤ)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ)
    (z : Fin (n + 1) → ZMod (L * N')) :
    coarseTransportMap (torusCast (L ^ k * (L * N'))) L k (L * N')
        (pullback ((blockSymm (L ^ (k + 1)) r a).toLatticeIsometry
            (torusCast_single (L ^ k * (L * N')))).toFun
          ((blockSymm (L ^ (k + 1)) r a).toLatticeIsometry
            (torusCast_single (L ^ k * (L * N')))).dirs
          ((blockSymm (L ^ (k + 1)) r a).toLatticeIsometry
            (torusCast_single (L ^ k * (L * N')))).sign
          (fun μ ↦ torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1 A) z =
      coarseTransportMap (torusCast (L ^ k * (L * N'))) L k (L * N') A (blockSymm L r a • z) := by
  set g := blockSymm (L ^ (k + 1)) r a with hg
  set ψ := g.toLatticeIsometry (torusCast_single (L ^ k * (L * N'))) with hψ
  have hφ : ∀ x i, ψ.toEquiv (x + torusCast (L ^ k * (L * N')) (Pi.single i 1)) =
      ψ.toEquiv x + ((r.left (r.right i) : ℤˣ) : ℤ) •
        torusCast (L ^ k * (L * N')) (Pi.single (r.right i) 1) := fun x i ↦ ψ.map_add_step x i
  have hp : ∀ y, ψ.toEquiv (torusCast (L ^ k * (L * N')) y) =
      torusCast (L ^ k * (L * N')) (g • y) := fun y ↦
    smul_intCast (R := ZMod (L ^ k * (L * N'))) g y
  obtain ⟨w, hw⟩ : ∃ w : Fin (n + 1) → ℤ, blockSymm L r a • torusLift z =
      torusLift (blockSymm L r a • z) + ((L : ℤ) * N') • w := by
    have hc : torusCast (L * N') (blockSymm L r a • torusLift z) = blockSymm L r a • z :=
      calc torusCast (L * N') (blockSymm L r a • torusLift z) =
          blockSymm L r a • torusCast (L * N') (torusLift z) :=
            (smul_intCast (R := ZMod (L * N')) _ _).symm
        _ = blockSymm L r a • z := by rw [torusCast_torusLift]
    have h := eq_torusLift_torusCast_add_smul (L * N') (blockSymm L r a • torusLift z)
    rw [hc] at h
    refine ⟨fun i ↦ (blockSymm L r a • torusLift z) i / ((L * N' : ℕ) : ℤ), h.trans ?_⟩
    rw [Nat.cast_mul]
  have hper : ∀ u : Fin (n + 1) → ℤ,
      torusCast (L ^ k * (L * N')) (blockCenter (L ^ (k + 1)) (blockIndex L
        (u + ((L : ℤ) * N') • w))) =
        torusCast (L ^ k * (L * N')) (blockCenter (L ^ (k + 1)) (blockIndex L u)) ∧
      blockCenter (L ^ k) (u + ((L : ℤ) * N') • w) -
          blockCenter (L ^ (k + 1)) (blockIndex L (u + ((L : ℤ) * N') • w)) =
        blockCenter (L ^ k) u - blockCenter (L ^ (k + 1)) (blockIndex L u) := fun u ↦ by
    have hT : ((L ^ (k + 1) : ℕ) : ℤ) * N' = ((L ^ k * (L * N') : ℕ) : ℤ) := by
      push_cast
      ring
    have hT' : ((L ^ k : ℕ) : ℤ) * ((L : ℤ) * N') = ((L ^ k * (L * N') : ℕ) : ℤ) := by
      push_cast
      ring
    rw [blockIndex_add_mul_smul (NeZero.pos L), blockCenter_add_smul, blockCenter_add_smul, hT,
      hT']
    refine ⟨?_, by abel⟩
    rw [map_add, torusCast_smul_self, add_zero]
  have hmain : ∀ f : ℂ →ₗ[ℝ] ℝ,
      contourSumₗ (fun ν ↦ torusCast (L ^ k * (L * N')) (Pi.single ν 1))
        (torusCast (L ^ k * (L * N')) (blockCenter (L ^ (k + 1)) (blockIndex L (torusLift z))))
        (blockCenter (L ^ k) (torusLift z) - blockCenter (L ^ (k + 1)) (blockIndex L (torusLift z)))
        (fun l ↦ f (latticeLinkField (pullback ψ.toFun ψ.dirs ψ.sign
          (fun μ ↦ torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1 A) l)) =
      contourSumₗ (fun ν ↦ torusCast (L ^ k * (L * N')) (Pi.single ν 1))
        (torusCast (L ^ k * (L * N')) (blockCenter (L ^ (k + 1))
          (blockIndex L (torusLift (blockSymm L r a • z)))))
        (blockCenter (L ^ k) (torusLift (blockSymm L r a • z)) -
          blockCenter (L ^ (k + 1)) (blockIndex L (torusLift (blockSymm L r a • z))))
        (fun l ↦ f (latticeLinkField A l)) := fun f ↦ by
    rw [← (hper (torusLift (blockSymm L r a • z))).1, ← (hper (torusLift (blockSymm L r a • z))).2,
      ← hw, ← fieldAct_latticeLinkField_pullback ψ f A]
    exact (contourSumₗ_blockCenter_blockSymm_smul_fieldAct _ hL k r a hφ hp _ _).symm
  rw [coarseTransportMap_apply, coarseTransportMap_apply]
  apply Complex.ext
  · rw [LinearMap.re_complexExtend, LinearMap.re_complexExtend]
    exact hmain Complex.reLm
  · rw [LinearMap.im_complexExtend, LinearMap.im_complexExtend]
    exact hmain Complex.imLm

/-- **The block means only see the partition into blocks**: two block maps with the same fibres
(`β' v = β' v' ↔ β v = β v'`) give the same block means. -/
theorem blockMeanUnits_congr_of_iff {V B B' s : Type*} [Fintype V] [DecidableEq B]
    [DecidableEq B'] [DecidableEq s] {β' : V → B'} {β : V → B}
    (hβ : ∀ v v', β' v = β' v' ↔ β v = β v') (ψ : V → ℂˣ) :
    blockMeanUnits (s := s) β' ψ = blockMeanUnits β ψ := by
  ext a b
  simp only [blockMeanUnits_apply, hβ]

/-- **The block means only see the partition into blocks**: relabelling the blocks by an
injective `h` does not change them. -/
theorem blockMeanUnits_comp_of_injective {V B B' s : Type*} [Fintype V] [DecidableEq B]
    [DecidableEq B'] [DecidableEq s] {h : B → B'} (hh : Function.Injective h) (β : V → B)
    (ψ : V → ℂˣ) :
    blockMeanUnits (s := s) (h ∘ β) ψ = blockMeanUnits β ψ :=
  blockMeanUnits_congr_of_iff (fun _ _ ↦ hh.eq_iff) ψ

/-- **FBM1's transported coarse mean is covariant under the block symmetries**: for odd `L`,
`g = blockSymm (L^(k+1)) r a` on the sites of the torus `(ℤ/L^k L N')^{n+1}` and
`H = blockSymm L r a` on its coarse sites, `P_L(φ_g* A) = P_L(A)(H ·, H ·)` for
`P_L(A) = Π_χ` the block mean of side `L` with the transports `χ = e^{i q τ A}`
(`coarseTransportMap_pullback_blockSymm`; the blocks are permuted, `torusCoarse_blockSymm_smul`). -/
theorem blockMeanUnits_coarseTransportMap_pullback_blockSymm {s : Type*} [DecidableEq s]
    {L N' : ℕ} [NeZero L] [NeZero N'] (hL : Odd L) (k : ℕ) (q : ℝ) (r : SignedPerm (Fin (n + 1)))
    (a : Fin (n + 1) → ℤ)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    blockMeanUnits (s := s) (torusCoarse L N') (expPhaseC q (coarseTransportMap
        (torusCast (L ^ k * (L * N'))) L k (L * N'))
        (pullback ((blockSymm (L ^ (k + 1)) r a).toLatticeIsometry
            (torusCast_single (L ^ k * (L * N')))).toFun
          ((blockSymm (L ^ (k + 1)) r a).toLatticeIsometry
            (torusCast_single (L ^ k * (L * N')))).dirs
          ((blockSymm (L ^ (k + 1)) r a).toLatticeIsometry
            (torusCast_single (L ^ k * (L * N')))).sign
          (fun μ ↦ torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1 A)) =
      (blockMeanUnits (s := s) (torusCoarse L N') (expPhaseC q (coarseTransportMap
        (torusCast (L ^ k * (L * N'))) L k (L * N')) A)).submatrix
        ((MulAction.toPerm (blockSymm L r a)).prodCongr (Equiv.refl s))
        ((MulAction.toPerm (blockSymm L r a)).prodCongr (Equiv.refl s)) := by
  rw [submatrix_blockMeanUnits]
  have hβ : torusCoarse (ι := Fin (n + 1)) L N' ∘ MulAction.toPerm (blockSymm L r a) =
      (MulAction.toPerm (blockSymm 1 r a) : (Fin (n + 1) → ZMod N') → _) ∘ torusCoarse L N' := by
    funext z
    exact torusCoarse_blockSymm_smul hL r a z
  have hψ : expPhaseC q (coarseTransportMap (torusCast (L ^ k * (L * N'))) L k (L * N')) A ∘
      MulAction.toPerm (blockSymm L r a) = expPhaseC q (coarseTransportMap
        (torusCast (L ^ k * (L * N'))) L k (L * N'))
        (pullback ((blockSymm (L ^ (k + 1)) r a).toLatticeIsometry
            (torusCast_single (L ^ k * (L * N')))).toFun
          ((blockSymm (L ^ (k + 1)) r a).toLatticeIsometry
            (torusCast_single (L ^ k * (L * N')))).dirs
          ((blockSymm (L ^ (k + 1)) r a).toLatticeIsometry
            (torusCast_single (L ^ k * (L * N')))).sign
          (fun μ ↦ torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1 A) := by
    funext z
    ext
    rw [Function.comp_apply, coe_expPhaseC, coe_expPhaseC, MulAction.toPerm_apply,
      coarseTransportMap_pullback_blockSymm hL]
  rw [hβ, hψ, blockMeanUnits_comp_of_injective (MulAction.toPerm (blockSymm 1 r a)).injective]

/-- **FBM1's real coarse mean is carried by the block symmetries** (the witness of the coarse
hypothesis of `localDeterminantC_pullback_blockSymm` at `P = Π = blockMean (torusCoarse L N') 1`):
for odd `L`, `H = blockSymm L r a` and `S' S = 1`, `(1 ⊗ S') Π(H ·, H ·) (1 ⊗ S) = Π`. -/
theorem one_kronecker_mul_submatrix_blockMean_one_mul_one_kronecker {s : Type*} [DecidableEq s]
    [Fintype s] {L N' : ℕ} [NeZero L] [NeZero N'] (hL : Odd L) (r : SignedPerm (Fin (n + 1)))
    (a : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S' * S = 1) :
    ((1 : Matrix (Fin (n + 1) → ZMod (L * N')) (Fin (n + 1) → ZMod (L * N')) ℂ) ⊗ₖ S') *
        (blockMean (s := s) (torusCoarse L N') 1).submatrix
          ((MulAction.toPerm (blockSymm L r a)).prodCongr (Equiv.refl s))
          ((MulAction.toPerm (blockSymm L r a)).prodCongr (Equiv.refl s)) *
        ((1 : Matrix (Fin (n + 1) → ZMod (L * N')) (Fin (n + 1) → ZMod (L * N')) ℂ) ⊗ₖ S) =
      blockMean (torusCoarse L N') 1 := by
  have hβ : torusCoarse (ι := Fin (n + 1)) L N' ∘ MulAction.toPerm (blockSymm L r a) =
      (MulAction.toPerm (blockSymm 1 r a) : (Fin (n + 1) → ZMod N') → _) ∘ torusCoarse L N' := by
    funext z
    exact torusCoarse_blockSymm_smul hL r a z
  simp only [blockMean]
  rw [submatrix_blockMeanUnits, hβ,
    blockMeanUnits_comp_of_injective (MulAction.toPerm (blockSymm 1 r a)).injective,
    kronecker_one_mul_blockMeanUnits, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hS,
    one_kronecker_one, Matrix.mul_one]
  rfl

/-- **FBM1 Proposition 6.1, "`E^d` covariant under the lattice step group"**, in the doubled
spinors at FBM1's transported coarse mean: for `γ = diag(σ, -σ)` (`σ` a Clifford family; FBM1's
chamber spinors at the Pauli matrices), `Su = 1 ⊗ γ₅`, the coarse projection
`P_L(A) = Π_χ`, `χ = e^{i q τ A}` (`coarseTransportMap`), on the torus `(ℤ/L^k L N')^{n+1}`,
FBM1's aligned windows (`L` odd, `L ℓ₁ ∣ s`, `L ℓ₁` and `s / (L ℓ₁)` odd, `s K = L^k L N'`) and
polymer cubes of side `s` with `L^(k+1) ∣ s` (at FBM1's `ℓ₁ = L^k` this is `L ℓ₁ ∣ s`), every block
symmetry `g = blockSymm s r t` and supports with `X' (g_K c) = σ' (X' c)`:
`E^d(Z, φ_g* A) = E^d(σ' Z, A)`. -/
theorem symmetrizedTerm_localDeterminantC_coarseTransportMap_pullback_blockSymm
    {u : Type*} [Fintype u] [DecidableEq u] {σ : Fin (n + 1) → Matrix u u ℂ}
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (w : Fin (n + 2) → ℝ)
    (ρ : ℝ) {L N' K ℓ₁ sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] [NeZero ℓ₁] (k : ℕ)
    (hL : Odd L) (hNK : sc * K = L ^ k * (L * N')) (ha : Odd (L * ℓ₁)) (hdvd : L * ℓ₁ ∣ sc)
    (hodd : Odd (sc / (L * ℓ₁))) (hk : L ^ (k + 1) ∣ sc)
    (hN : chartWidth (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) ≤ L ^ k * (L * N')) (M b bL q : ℝ)
    (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ)
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (σ' : κ' ≃ κ')
    (hX : ∀ c, X' (blockSymm 1 r t • c) = (X' c).image σ') (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    symmetrizedTerm (fun A ↦ localDeterminantC (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ
        (torusCast (L ^ k * (L * N'))) (torusCoarse (L ^ k) (L * N')) L ℓ₁ M sc
        (fromBlocks 0 1 1 0) b bL q k torusLift (1 ⊗ₖ fromBlocks 0 1 1 0)
        (blockMeanUnits (torusCoarse L N') (expPhaseC q (coarseTransportMap
          (torusCast (L ^ k * (L * N'))) L k (L * N')) A)) X' Z A)
        (pullback ((blockSymm sc r t).toLatticeIsometry (torusCast_single (L ^ k * (L * N')))).toFun
          ((blockSymm sc r t).toLatticeIsometry (torusCast_single (L ^ k * (L * N')))).dirs
          ((blockSymm sc r t).toLatticeIsometry (torusCast_single (L ^ k * (L * N')))).sign
          (fun μ ↦ torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1 A) =
      symmetrizedTerm (fun A ↦ localDeterminantC (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ
        (torusCast (L ^ k * (L * N'))) (torusCoarse (L ^ k) (L * N')) L ℓ₁ M sc
        (fromBlocks 0 1 1 0) b bL q k torusLift (1 ⊗ₖ fromBlocks 0 1 1 0)
        (blockMeanUnits (torusCoarse L N') (expPhaseC q (coarseTransportMap
          (torusCast (L ^ k * (L * N'))) L k (L * N')) A)) X' (Z.image σ') A) A := by
  obtain ⟨m, hm⟩ := hk
  have hsc : Odd sc := by
    rw [← Nat.div_mul_cancel hdvd]
    exact hodd.mul ha
  have hmo : Odd m := by
    rw [hm] at hsc
    exact (Nat.odd_mul.1 hsc).2
  have hdiv : sc / L ^ k = m * L := by
    rw [hm, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hL.pos k), mul_comm]
  have hg : blockSymm sc r t = blockSymm (L ^ (k + 1)) r ((m : ℤ) • t +
      (fun _ ↦ ((m / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((m / 2 : ℕ) : ℤ))) := by
    rw [hm, mul_comm]
    exact blockSymm_mul_eq hL.pow hmo r t
  have hgB : blockSymm (sc / L ^ k) r t = blockSymm L r ((m : ℤ) • t +
      (fun _ ↦ ((m / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((m / 2 : ℕ) : ℤ))) := by
    rw [hdiv]
    exact blockSymm_mul_eq hL hmo r t
  refine symmetrizedTerm_localDeterminantC_pullback_blockSymm_fromBlocks hσσ w ρ k hL hNK ha hdvd
    hodd ((pow_dvd_pow L k.le_succ).trans ⟨m, hm⟩) hN M b bL q r t
    (fun A ↦ blockMeanUnits (torusCoarse L N') (expPhaseC q (coarseTransportMap
      (torusCast (L ^ k * (L * N'))) L k (L * N')) A))
    (fun A V ↦ kronecker_one_mul_blockMeanUnits _ _ V) (fun A ↦ ?_) X' σ' hX Z A
  rw [hgB, hg]
  exact (blockMeanUnits_coarseTransportMap_pullback_blockSymm hL k q r _ A).symm

end TransportedMean

end AffineSignedPerm
