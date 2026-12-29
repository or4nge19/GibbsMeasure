/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.ChamberChainSlab
public import GibbsMeasure.Model.ChamberDirac.Gauge
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CrossFock
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.ReflectionTranslate

/-!
# The reflection of the slab Fock matrices of a chain

The slab Fock matrix of a slab of a chain (`AffineSignedPerm.slabFock`) is the crossing Fock
matrix (`ExteriorAlgebra.crossFock`) of the Gaussian of its block matrix between the crossing
modes of its lower level, placed at the sites above that level (`slabHigh`), and those of its upper
level, placed at the sites below it (`slabLow`) (`slabFock_eq_crossFock`). Hence the slab Fock
matrix of the adjoint block, with the two families of modes exchanged, is the conjugate transpose
(`crossFock_slabLow_slabHigh_conjTranspose`, [LP1] `eq:slab-matrix-adjoint`): the fermion half of
the reflection rule of the slab operators. With an insertion `x`, the Gaussian of the adjoint block
carries the reflected insertion `Θ x = reverse (pairConj x)`
(`ExteriorAlgebra.crossFock_exp_gaussianForm_conjTranspose_mul`).

* **The reflected slab** (`chainBlockReflect`, `slabBlockMatrix_reflectLinkField`): for a lattice
  reflection `θ` with linear part the reflection in the normal `m` and `h (θ x) = c - h x`, the
  slab from `a'` to `b'` above the mirror and the slab from `a` to `b` below it,
  `a' + b = c = a + b'`, the block of the reflected link field is
  `B_{θ* u}(z, z') = J B_u(θ z', θ z)ᴴ J`, `J = γ_{m̂} = diag(j)` ([M] Proposition 2.18). Its
  Gaussian is that of the adjoint block relabeled along `θ`, with the signs `-j` of the generators
  (`exp_gaussianForm_slabBlockMatrix_reflectLinkField`).
* **The reflected insertion** (`slabReflectIns`, [LP1] `eq:reg-grassmann-reflection` on the open
  slab): `Θ x` relabeled along `θ`, followed by `-γ_{m̂}` on the spinor index at every site,
  `Θ ψ_α(z) = -∑_β (γ_{m̂})_{βα} ψ̄_β(θ z)`; the signs `-j` for `γ_{m̂} = diag(j)`
  (`slabReflectIns_diagonal`). A change of spin frame `ℓ_U` conjugates the spin matrix
  (`slabReflectIns_map_pairMap`: `Θ_{U⋆ J U} ∘ ℓ_U = ℓ_U ∘ Θ_J`), through the commutations of
  `ExteriorAlgebra.pairMap` with `pairConj` and `relabel` (`ExteriorAlgebra.pairConj_comp_pairMap`,
  `ExteriorAlgebra.relabel_comp_pairMap`) and the spin matrices `1 ⊗ A` at every site
  (`Matrix.submatrix_one_kronecker_mul`, `Matrix.reindex_submatrix_one_kronecker`).
* **[LP1] `eq:slab-matrix-adjoint` with weighted crossing modes and insertions**
  (`fockWeight_mul_slabFock_reflectLinkField_mul_fockWeight`): `β' 𝔑[B_{θ* u}; Θ x] α' =
  (β 𝔑[B_u; x] α)ᴴ` when the reflected weights are the conjugates up to the signs `-j` and the
  reflection fixes every weighted mode.
* **The crossings at a level `o` of sites** (`crossing_of_chamberKey`): a bond from a site of key
  `2o - 1` to one of key `2o + 1` is a wall reflection at a photon site of height `o` along the
  normal, ending at the mirror image. Hence the crossing coefficients of the level do not depend
  on the link field or the translation (`slabCross_level_eq`), vanish off the mirror pairs with
  equal spins (`eq_chamberReflect_of_slabCross_ne_zero`), and have the sign `-j` of the upper
  spin, `c = -j_σ |c|` for `wᵢ ≥ 0`, `|ρ| ≤ 1` (`slabCross_level_eq_mul_norm`, [LP1]
  `eq:reg-crossing-modes`, positive `ω`).
* **[LP1] `eq:slab-matrix-adjoint` with the symmetric weights `α = √|c|`, `β = -j_σ √|c|`**
  between two levels of sites (`symSlabFock_reflectLinkField_of_levels`), and across one level
  (`symSlabFock_reflectLinkField_translate`).
* **The symmetric slab transfer matrices** (`chainSymFock`, [LP1] `eq:slab-kernel`): the crossing
  weights `c = α β` of each level split between the two adjacent slabs, with the same trace of the
  chain (`trace_chainFock_eq_trace_chainSymFock`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §2.3
  (`eq:reg-grassmann-reflection`, `eq:reg-crossing-projectors`, `eq:reg-crossing-modes`), §4.2
  (`eq:slab-fermion-matrix`, `eq:slab-matrix-adjoint`, `eq:slab-kernel`).
* [M] the QED₃ manuscript, Proposition 2.18.
-/

@[expose] public section

open Matrix ExteriorAlgebra

/-! ### Spin substitutions at every site -/

namespace ExteriorAlgebra

variable {κ κ' : Type*} [Fintype κ] [LinearOrder κ] [LinearOrder κ']

/-- **The conjugation of the generators after a substitution** is the conjugated substitution
with the two halves exchanged: `pairConj ∘ pairMap P Q = pairMap Q̄ P̄ ∘ pairConj`. -/
theorem pairConj_comp_pairMap [Finite κ'] (P Q : Matrix κ' κ ℂ) :
    (pairConj : (κ' ×ₗ Fin 2 → ℂ) →ₛₗ[starRingEnd ℂ] _).comp (pairMap P Q) =
      (pairMap (Q.map star) (P.map star)).comp pairConj := by
  have := Fintype.ofFinite κ'
  refine (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ext fun q ↦ ?_
  obtain ⟨⟨j, c⟩, rfl⟩ := toLex.surjective q
  rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply, pairConj_single]
  fin_cases c
  · simp [pairMap_single_zero, pairMap_single_one, pairConj_single]
  · simp [pairMap_single_zero, pairMap_single_one, pairConj_single]

/-- **The relabeling after a substitution** is the reindexed substitution after the relabeling. -/
theorem relabel_comp_pairMap [Fintype κ'] (e : κ ≃ κ') (P Q : Matrix κ κ ℂ) :
    (relabel (R := ℂ) e).toLinearMap ∘ₗ pairMap P Q =
      pairMap (reindex e e P) (reindex e e Q) ∘ₗ (relabel e).toLinearMap := by
  refine (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ext fun q ↦ ?_
  obtain ⟨⟨j, c⟩, rfl⟩ := toLex.surjective q
  rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  fin_cases c
  · simp only [Fin.zero_eta, pairMap_single_zero, map_sum, map_smul, LinearEquiv.coe_coe,
      relabel_single, ofLex_toLex, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    exact Fintype.sum_equiv e _ _ fun k ↦ by rw [Equiv.symm_apply_apply]
  · simp only [Fin.mk_one, pairMap_single_one, map_sum, map_smul, LinearEquiv.coe_coe,
      relabel_single, ofLex_toLex, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    exact Fintype.sum_equiv e _ _ fun k ↦ by rw [Equiv.symm_apply_apply]

/-- **The conjugation of an element after a substitution** (`pairConj_comp_pairMap` on the
exterior algebra). -/
theorem mapSemilinear_pairConj_map_pairMap [Finite κ'] (P Q : Matrix κ' κ ℂ)
    (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    mapSemilinear pairConj (map (pairMap P Q) x) =
      map (pairMap (Q.map star) (P.map star)) (mapSemilinear pairConj x) := by
  have h := congrArg (fun f ↦ mapSemilinear f x) (pairConj_comp_pairMap P Q)
  simp only [← mapSemilinear_comp, RingHom.comp_apply, mapSemilinear_eq_map] at h
  exact h

end ExteriorAlgebra

namespace Matrix

open scoped Kronecker

variable {α β R : Type*} [DecidableEq α] [CommSemiring R] {s : Set α}

/-- **Spin matrices at every site of a set of sites with spins multiply spinwise**: on the sites
`(y, σ)` with `y ∈ s`, `(1 ⊗ A) (1 ⊗ B) = 1 ⊗ A B`. -/
theorem submatrix_one_kronecker_mul [Fintype β] [Fintype {z : α × β // z.1 ∈ s}]
    (A B : Matrix β β R) :
    (((1 : Matrix α α R) ⊗ₖ A).submatrix (Subtype.val : {z : α × β // z.1 ∈ s} → α × β)
        Subtype.val : Matrix {z : α × β // z.1 ∈ s} {z : α × β // z.1 ∈ s} R) *
        ((1 : Matrix α α R) ⊗ₖ B).submatrix Subtype.val Subtype.val =
      ((1 : Matrix α α R) ⊗ₖ (A * B)).submatrix Subtype.val Subtype.val := by
  ext z z'
  simp only [Matrix.mul_apply, submatrix_apply, kroneckerMap_apply, Matrix.one_apply,
      Finset.mul_sum]
  refine (Fintype.sum_of_injective (fun b ↦ (⟨(z.1.1, b), z.2⟩ : {z : α × β // z.1 ∈ s}))
    (fun b b' h ↦ by simpa using congrArg (fun w ↦ w.1.2) h) _ _ ?_ fun b ↦ ?_).symm
  · rintro w hw
    have : z.1.1 ≠ w.1.1 := fun h ↦ hw ⟨w.1.2, Subtype.ext (by simp [h])⟩
    simp [this]
  · simp only [ite_true]
    split_ifs <;> ring

/-- The entrywise conjugate of a spin matrix at every site. -/
theorem submatrix_one_kronecker_map_star [StarRing R] (A : Matrix β β R) :
    (((1 : Matrix α α R) ⊗ₖ A).submatrix Subtype.val Subtype.val :
        Matrix {z : α × β // z.1 ∈ s} {z : α × β // z.1 ∈ s} R).map star =
      ((1 : Matrix α α R) ⊗ₖ A.map star).submatrix Subtype.val Subtype.val := by
  ext z z'
  simp only [map_apply, submatrix_apply, kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- A diagonal spin matrix at every site is diagonal. -/
theorem submatrix_one_kronecker_diagonal [DecidableEq β] (d : β → R) :
    (((1 : Matrix α α R) ⊗ₖ diagonal d).submatrix Subtype.val Subtype.val :
        Matrix {z : α × β // z.1 ∈ s} {z : α × β // z.1 ∈ s} R) = diagonal fun z ↦ d z.1.2 := by
  ext z z'
  simp only [submatrix_apply, kroneckerMap_apply, Matrix.one_apply, diagonal_apply, Subtype.ext_iff,
    Prod.ext_iff]
  split_ifs <;> simp_all

/-- **A spin matrix at every site is invariant under a relabeling of the sites that moves the
sites injectively and keeps the spins.** -/
theorem reindex_submatrix_one_kronecker {s' : Set α}
    (e : {z : α × β // z.1 ∈ s} ≃ {z : α × β // z.1 ∈ s'}) {g : α → α}
    (hg : Function.Injective g) (he : ∀ z, (e z).1 = (g z.1.1, z.1.2)) (A : Matrix β β R) :
    reindex e e (((1 : Matrix α α R) ⊗ₖ A).submatrix Subtype.val Subtype.val) =
      ((1 : Matrix α α R) ⊗ₖ A).submatrix Subtype.val Subtype.val := by
  ext z z'
  have h1 := he (e.symm z)
  have h2 := he (e.symm z')
  rw [Equiv.apply_symm_apply] at h1 h2
  simp only [reindex_apply, submatrix_apply, kroneckerMap_apply, Matrix.one_apply, h1, h2,
      hg.eq_iff]

end Matrix

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ} {Sp : Type*}
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)]

/-- **The slab Fock matrix is a crossing Fock matrix**: of the Gaussian of the block times the
insertion, between the crossing modes of the lower level placed at the sites above it and those of
the upper level placed at the sites below it. -/
theorem slabFock_eq_crossFock {o o' H : ℤ}
    (B : Matrix (chainBlockSite h m Sp o H) (chainBlockSite h m Sp o H) ℂ)
    (x : ExteriorAlgebra ℂ (chainBlockSite h m Sp o H ×ₗ Fin 2 → ℂ)) (v : X)
    (hH : H = h v + o') (hgap : o < H) [Fintype (chainBlockSite h m Sp o H)] :
    slabFock h m B x v hH hgap =
      crossFock (fun μ : chainMode h m Sp o ↦ slabHigh (Sp := Sp) hgap (ofLex μ).2)
        (fun μ : chainMode h m Sp o' ↦ slabLow (Sp := Sp) v hH hgap (ofLex μ).1)
        (IsNilpotent.exp (gaussianForm B) * x) :=
  by
    have hdec : (inferInstance : DecidableEq (chainBlockSite h m Sp o H)) =
        @LinearOrder.toDecidableEq (chainBlockSite h m Sp o H) inferInstance :=
      Subsingleton.elim _ _
    dsimp only [inferInstance] at hdec
    unfold slabFock
    rw [hdec] <;> rfl

/-- **[LP1] `eq:slab-matrix-adjoint` for a slab of a chain**: the crossing Fock matrix of the
Gaussian of the adjoint block, with the modes of the upper level as rows and those of the lower
level as columns, is the conjugate transpose of the slab Fock matrix. -/
theorem crossFock_slabLow_slabHigh_conjTranspose {o o' H : ℤ}
    (B : Matrix (chainBlockSite h m Sp o H) (chainBlockSite h m Sp o H) ℂ) (v : X)
    (hH : H = h v + o') (hgap : o < H) [Fintype (chainBlockSite h m Sp o H)] :
    crossFock (fun μ : chainMode h m Sp o' ↦ slabLow (Sp := Sp) v hH hgap (ofLex μ).1)
        (fun μ : chainMode h m Sp o ↦ slabHigh (Sp := Sp) hgap (ofLex μ).2)
        (IsNilpotent.exp (gaussianForm Bᴴ)) =
      (slabFock h m B 1 v hH hgap)ᴴ := by
  rw [slabFock_eq_crossFock, mul_one, crossFock_exp_gaussianForm_conjTranspose]

/-- **[LP1] `eq:slab-matrix-adjoint` with an insertion, between two families of crossing modes**:
the crossing Fock matrix of the Gaussian of the adjoint block times the reflected insertion
`Θ x = reverse (pairConj x)` is the conjugate transpose, `𝔑_{L,U}[e^{G(Aᴴ)} Θ x] =
𝔑_{U,L}[e^{G(A)} x]ᴴ` (`Θ(e^{G(A)} x) = Θ(x) e^{G(Aᴴ)}`, and the Gaussian is central). -/
theorem _root_.ExteriorAlgebra.crossFock_exp_gaussianForm_conjTranspose_mul {R : Type*}
    [CommRing R] [StarRing R] [Algebra ℚ R] {κ M M' : Type*} [Fintype κ] [LinearOrder κ]
    [LinearOrder M] [LinearOrder M'] (U : M → κ) (L : M' → κ) (A : Matrix κ κ R)
    (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    crossFock L U (IsNilpotent.exp (gaussianForm Aᴴ) *
        CliffordAlgebra.reverse (mapSemilinear pairConj x)) =
      (crossFock U L (IsNilpotent.exp (gaussianForm A) * x))ᴴ := by
  rw [← crossFock_reflection, map_mul, CliffordAlgebra.reverse.map_mul,
    reverse_mapSemilinear_exp_gaussianForm]
  have hc := mem_center_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower (R := R) Aᴴ)
  exact congrArg (crossFock L U)
    (IsNilpotent.commute_exp_left ((Subalgebra.mem_center_iff.1 hc _).symm)).eq

/-! ### The block of the reflected slab -/

section Block

open CubicalCochain

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (hm : m ⬝ᵥ m ∣ 2) {p : (Fin (n + 1) → ℤ) →+ X} {θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)}
  (hθ : θ.signedPerm = SignedPerm.reflection m hm) {c : ℤ} (hθh : ∀ x, h (θ.toFun x) = c - h x)

include hθ hθh in
/-- **The keys of reflected chamber sites**: a reflection whose linear part is the reflection in
the normal `m`, with `h (θ x) = c - h x`, carries the key `k` to `2 c - k`. -/
theorem chamberKey_chamberReflect (z : X × SignedPerm (Fin (n + 1))) :
    chamberKey h m (chamberReflect θ z) = 2 * c - chamberKey h m z := by
  have hR : θ.signedPerm⁻¹ = θ.signedPerm :=
    inv_eq_of_mul_eq_one_right (LatticeReflection.signedPerm_mul_self _)
  have hRm : θ.signedPerm • m = -m := by
    rw [hθ, SignedPerm.reflection_smul (R := ℤ)]
    simp only [Int.cast_id]
    rw [Int.ediv_mul_cancel hm, two_smul]
    abel
  simp only [chamberKey, chamberReflect_fst, chamberReflect_snd, hθh, _root_.mul_inv_rev,
    mul_smul, hR, hRm, smul_neg, leadSign_neg]
  ring

variable (Sp : Type*) {a b a' b' : ℤ}

include hθ hθh in
theorem chamberReflect_mem_stdChamberBlock (ha : a + b' = c) (hb : a' + b = c)
    {z : X × SignedPerm (Fin (n + 1))} (hz : z ∈ stdChamberBlock h m a' b') :
    chamberReflect θ z ∈ stdChamberBlock h m a b := by
  have hk := chamberKey_chamberReflect hm hθ hθh z
  simp only [stdChamberBlock, Set.mem_ofPred_eq] at hz ⊢
  omega

/-- **The reflection of the chamber sites with spins of the reflected slab onto those of the
slab**: for a slab between the levels `a < b` and the slab `a' < b'` above its mirror,
`a' + b = c = a + b'`, the map `(z, σ) ↦ (θ z, σ)`. -/
def chainBlockReflect (ha : a + b' = c) (hb : a' + b = c) :
    chainBlockSite h m Sp a' b' ≃ chainBlockSite h m Sp a b where
  toFun z := ⟨(chamberReflect θ z.1.1, z.1.2),
    chamberReflect_mem_stdChamberBlock hm hθ hθh ha hb z.2⟩
  invFun z := ⟨(chamberReflect θ z.1.1, z.1.2),
    chamberReflect_mem_stdChamberBlock hm hθ hθh (by omega) (by omega) z.2⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)

@[simp]
theorem chainBlockReflect_apply (ha : a + b' = c) (hb : a' + b = c)
    (z : chainBlockSite h m Sp a' b') :
    (chainBlockReflect hm hθ hθh Sp ha hb z).1 = (chamberReflect θ z.1.1, z.1.2) :=
  rfl

variable [DecidableEq X] [Fintype Sp] [DecidableEq Sp] {γ : Fin (n + 1) → Matrix Sp Sp ℂ}
  (hγ : ∀ μ, (γ μ).IsHermitian) (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  {j : Sp → ℂ} (hJ : spinMatrix γ (unitNormal m) = diagonal j) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

include hγ hγγ hJ in
/-- **[M] Proposition 2.18 for the slab blocks**: the block matrix of the slab above the mirror
in the reflected link field is the reflected adjoint of the block matrix of the slab,
`B_{θ* u}(z, z') = J B_u(θ z', θ z)ᴴ J` with `J = γ_{m̂} = diag(j)`. -/
theorem slabBlockMatrix_reflectLinkField (ha : a + b' = c) (hb : a' + b = c)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (z z' : chainBlockSite h m Sp a' b') :
    slabBlockMatrix h m p γ w ρ M (reflectLinkField θ u) a' b' z z' =
      j z.1.2 * star (slabBlockMatrix h m p γ w ρ M u a b
        (chainBlockReflect hm hθ hθh Sp ha hb z') (chainBlockReflect hm hθ hθh Sp ha hb z)) *
        j z'.1.2 := by
  have hk := chamberKey_chamberReflect hm hθ hθh z.1.1
  have hk' := chamberKey_chamberReflect hm hθ hθh z'.1.1
  simp only [slabBlockMatrix, Matrix.of_apply, chainBlockReflect_apply, hk, hk']
  have habs : |2 * c - chamberKey h m z.1.1 - (2 * c - chamberKey h m z'.1.1)| =
      |chamberKey h m z'.1.1 - chamberKey h m z.1.1| := by
    congr 1
    ring
  rw [habs]
  split_ifs
  · have hD := congrFun₂ (submatrix_chamberDirac_reflectLinkField hγ hγγ
      (unitNormal_dotProduct_self hm) (reflection_smul_eq hm) θ hθ w ρ M u z.1.1 z'.1.1)
      z.1.2 z'.1.2
    simp only [Matrix.submatrix_apply, hJ, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.conjTranspose_apply] at hD
    exact hD
  · simp

variable [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)]
  [Fintype (chainBlockSite h m Sp a b)] [Fintype (chainBlockSite h m Sp a' b')]

include hγ hγγ hJ in
/-- **The Gaussian of the reflected block** is the Gaussian of the adjoint block relabeled along
the reflection, with the generators multiplied by the signs `-j` of `-γ_{m̂}`. -/
theorem exp_gaussianForm_slabBlockMatrix_reflectLinkField (ha : a + b' = c) (hb : a' + b = c)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    IsNilpotent.exp (gaussianForm (slabBlockMatrix h m p γ w ρ M (reflectLinkField θ u) a' b')) =
      ExteriorAlgebra.map (pairMap (diagonal fun z : chainBlockSite h m Sp a' b' ↦ -j z.1.2)
        (diagonal fun z ↦ -j z.1.2))
        (ExteriorAlgebra.map
          (relabel (R := ℂ) (chainBlockReflect hm hθ hθh Sp ha hb).symm).toLinearMap
          (IsNilpotent.exp (gaussianForm (slabBlockMatrix h m p γ w ρ M u a b)ᴴ))) := by
  have hB : slabBlockMatrix h m p γ w ρ M (reflectLinkField θ u) a' b' =
      (diagonal fun z : chainBlockSite h m Sp a' b' ↦ -j z.1.2) *
        Matrix.reindex (chainBlockReflect hm hθ hθh Sp ha hb).symm
          (chainBlockReflect hm hθ hθh Sp ha hb).symm (slabBlockMatrix h m p γ w ρ M u a b)ᴴ *
        (diagonal fun z : chainBlockSite h m Sp a' b' ↦ -j z.1.2)ᵀ := by
    ext z z'
    rw [slabBlockMatrix_reflectLinkField hm hθ hθh Sp hγ hγγ hJ w ρ M ha hb u, diagonal_transpose,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Matrix.conjTranspose_apply]
    ring
  have hnil : IsNilpotent (gaussianForm (slabBlockMatrix h m p γ w ρ M u a b)ᴴ) :=
    isNilpotent_of_mem_exteriorPower (Pi.basisFun ℂ _) two_ne_zero
      (gaussianForm_mem_exteriorPower _)
  rw [hB, ← map_pairMap_gaussianForm, ← map_relabel_gaussianForm, IsNilpotent.map_exp hnil,
    IsNilpotent.map_exp (hnil.map _)]

omit [Fintype Sp] [Fintype (chainBlockSite h m Sp a b)] in
open scoped Kronecker in
/-- **The reflection of an insertion of a slab into the slab above its mirror** ([LP1]
`eq:reg-grassmann-reflection` on the open slab, the `Θ_{c'}` of `eq:slab-operator-rules`): the
Grassmann reflection `Θ x = reverse (pairConj x)` of an element of the slab from `a` to `b`,
relabeled along the reflection of the sites (`chainBlockReflect`) onto the slab from `a'` to `b'`,
followed by the spin matrix `J = γ_{m̂}` at every site: `Θ ψ_α(z) = -∑_β J_{βα} ψ̄_β(θ z)` and
`Θ ψ̄_α(z) = -∑_β J_{αβ} ψ_β(θ z)`. For a diagonal `J = diag(j)` it multiplies the generators by
the signs `-j` (`slabReflectIns_diagonal`), as for the Gaussian of the block
(`exp_gaussianForm_slabBlockMatrix_reflectLinkField`); a change of spin frame conjugates `J`
(`slabReflectIns_map_pairMap`). -/
noncomputable def slabReflectIns (J : Matrix Sp Sp ℂ) (ha : a + b' = c) (hb : a' + b = c)
    (x : ExteriorAlgebra ℂ (chainBlockSite h m Sp a b ×ₗ Fin 2 → ℂ)) :
    ExteriorAlgebra ℂ (chainBlockSite h m Sp a' b' ×ₗ Fin 2 → ℂ) :=
  ExteriorAlgebra.map (pairMap
      (((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ (-Jᵀ)).submatrix Subtype.val
        Subtype.val)
      (((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ (-J)).submatrix Subtype.val
        Subtype.val))
    (ExteriorAlgebra.map
      (relabel (R := ℂ) (chainBlockReflect hm hθ hθh Sp ha hb).symm).toLinearMap
      (CliffordAlgebra.reverse (mapSemilinear pairConj x)))

omit [Fintype Sp] [DecidableEq Sp] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)]
  [Fintype (chainBlockSite h m Sp a b)] in
/-- **The reflection of the insertions is conjugate-linear**: `mapSemilinear pairConj` is
conjugate-linear, the reversal and the two algebra maps are linear. -/
theorem exists_semilinearMap_eq_slabReflectIns (J : Matrix Sp Sp ℂ) (ha : a + b' = c)
    (hb : a' + b = c) :
    ∃ f : ExteriorAlgebra ℂ (chainBlockSite h m Sp a b ×ₗ Fin 2 → ℂ) →ₛₗ[starRingEnd ℂ]
      ExteriorAlgebra ℂ (chainBlockSite h m Sp a' b' ×ₗ Fin 2 → ℂ),
      ⇑f = slabReflectIns hm hθ hθh Sp J ha hb :=
  ⟨{ toFun := slabReflectIns hm hθ hθh Sp J ha hb
     map_add' := fun x y ↦ by simp only [slabReflectIns, map_add]
     map_smul' := fun c x ↦ by simp only [slabReflectIns, mapSemilinear_smul, map_smul] }, rfl⟩

omit [Fintype Sp] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)]
  [Fintype (chainBlockSite h m Sp a b)] in
variable (j) in
/-- **The reflection for a diagonal spin matrix** `J = diag(j)` multiplies the reflected
generators by the signs `-j`. -/
theorem slabReflectIns_diagonal (ha : a + b' = c) (hb : a' + b = c)
    (x : ExteriorAlgebra ℂ (chainBlockSite h m Sp a b ×ₗ Fin 2 → ℂ)) :
    slabReflectIns hm hθ hθh Sp (diagonal j) ha hb x =
      ExteriorAlgebra.map (pairMap (diagonal fun z : chainBlockSite h m Sp a' b' ↦ -j z.1.2)
          (diagonal fun z ↦ -j z.1.2))
        (ExteriorAlgebra.map
          (relabel (R := ℂ) (chainBlockReflect hm hθ hθh Sp ha hb).symm).toLinearMap
          (CliffordAlgebra.reverse (mapSemilinear pairConj x))) := by
  rw [slabReflectIns, diagonal_transpose, diagonal_neg, submatrix_one_kronecker_diagonal]

open scoped Kronecker in
/-- **The reflection in a conjugated spin frame** ([LP1] the frame `e^±_n` of
`eq:reg-clifford-reflection`): the substitution `ℓ_U = pairMap (1 ⊗ U)ᵀ (1 ⊗ U⋆)` of the spinor
generators at every site intertwines the reflections of the spin matrices `U⋆ J U` and `J`,
`Θ_{U⋆ J U} (ℓ_U x) = ℓ_U (Θ_J x)`. -/
theorem slabReflectIns_map_pairMap (U : unitaryGroup Sp ℂ) (J : Matrix Sp Sp ℂ)
    (ha : a + b' = c) (hb : a' + b = c)
    (x : ExteriorAlgebra ℂ (chainBlockSite h m Sp a b ×ₗ Fin 2 → ℂ)) :
    slabReflectIns hm hθ hθh Sp (star (U : Matrix Sp Sp ℂ) * J * (U : Matrix Sp Sp ℂ)) ha hb
        (ExteriorAlgebra.map (pairMap
          (((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ (U : Matrix Sp Sp ℂ)ᵀ).submatrix
            Subtype.val Subtype.val)
          (((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ
            star (U : Matrix Sp Sp ℂ)).submatrix Subtype.val Subtype.val)) x) =
      ExteriorAlgebra.map (pairMap
          (((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ (U : Matrix Sp Sp ℂ)ᵀ).submatrix
            Subtype.val Subtype.val)
          (((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ
            star (U : Matrix Sp Sp ℂ)).submatrix Subtype.val Subtype.val))
        (slabReflectIns hm hθ hθh Sp J ha hb x) := by
  have hT : ((U : Matrix Sp Sp ℂ)ᵀ).map star = star (U : Matrix Sp Sp ℂ) := by
    ext; simp
  have hS : (star (U : Matrix Sp Sp ℂ)).map star = (U : Matrix Sp Sp ℂ)ᵀ := by
    ext; simp [star_eq_conjTranspose]
  have he : ∀ z : chainBlockSite h m Sp a b,
      ((chainBlockReflect hm hθ hθh Sp ha hb).symm z).1 = (chamberReflect θ z.1.1, z.1.2) :=
    fun _ ↦ rfl
  simp only [slabReflectIns]
  rw [mapSemilinear_pairConj_map_pairMap, submatrix_one_kronecker_map_star,
    submatrix_one_kronecker_map_star, hS, hT, ← map_reverse, ← AlgHom.comp_apply,
    ← AlgHom.comp_apply, ← AlgHom.comp_apply, ← AlgHom.comp_apply, map_comp_map, map_comp_map,
    map_comp_map, map_comp_map]
  congr 2
  rw [LinearMap.comp_assoc, relabel_comp_pairMap,
    reindex_submatrix_one_kronecker _ (chamberReflect_involutive θ).injective he,
    reindex_submatrix_one_kronecker _ (chamberReflect_involutive θ).injective he,
    ← LinearMap.comp_assoc, pairMap_comp_pairMap, pairMap_comp_pairMap,
    submatrix_one_kronecker_mul, submatrix_one_kronecker_mul, submatrix_one_kronecker_mul,
    submatrix_one_kronecker_mul]
  congr 4
  · rw [neg_mul, mul_neg, ← transpose_mul, ← transpose_mul, ← mul_assoc, ← mul_assoc,
      mem_unitaryGroup_iff.mp U.2, one_mul]
  · rw [neg_mul, mul_neg, mul_assoc (star (U : Matrix Sp Sp ℂ) * J),
      mem_unitaryGroup_iff.mp U.2, mul_one]

omit [Fintype Sp] [DecidableEq Sp] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)]
  [Fintype (chainBlockSite h m Sp a b)] in
/-- **The reflection of the trivial insertion is trivial.** -/
theorem slabReflectIns_one {J : Matrix Sp Sp ℂ} (ha : a + b' = c) (hb : a' + b = c) :
    slabReflectIns hm hθ hθh Sp J ha hb 1 = 1 := by
  rw [slabReflectIns, map_one, CliffordAlgebra.reverse.map_one, map_one, map_one]

omit [Fintype Sp] [DecidableEq Sp] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)]
  [Fintype (chainBlockSite h m Sp a b)] in
/-- **The reflection of an insertion depends only on the reflection**, not on the form of its
height datum: proofs of `h (θ x) = c - h x` and of `h (θ x) = c' - h x` give the same `Θ x`. -/
theorem slabReflectIns_congr {J : Matrix Sp Sp ℂ} {c' : ℤ}
    (hθh' : ∀ x, h (θ.toFun x) = c' - h x) (ha : a + b' = c) (hb : a' + b = c)
    (ha' : a + b' = c') (hb' : a' + b = c')
    (x : ExteriorAlgebra ℂ (chainBlockSite h m Sp a b ×ₗ Fin 2 → ℂ)) :
    slabReflectIns hm hθ hθh Sp J ha hb x = slabReflectIns hm hθ hθh' Sp J ha' hb' x := by
  obtain rfl : c = c' := ha.symm.trans ha'
  rfl

omit [Fintype Sp] [DecidableEq Sp] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)]
  [Fintype (chainBlockSite h m Sp a b)] in
/-- **The reflection of a scalar insertion is its conjugate**: `Θ z = z̄`. -/
theorem slabReflectIns_algebraMap {J : Matrix Sp Sp ℂ} (ha : a + b' = c) (hb : a' + b = c)
    (z : ℂ) :
    slabReflectIns hm hθ hθh Sp J ha hb (algebraMap ℂ _ z) =
      algebraMap ℂ _ (starRingEnd ℂ z) := by
  rw [slabReflectIns, ExteriorAlgebra.mapSemilinear_algebraMap,
    CliffordAlgebra.reverse.commutes, AlgHom.commutes, AlgHom.commutes]

include hγ hγγ hJ in
/-- **[LP1] `eq:slab-matrix-adjoint` for a slab and its reflection, with weighted crossing
modes**: for a slab from `a` to `b = h v + a'` in the link field `u` and the slab from `a'` to
`b' = h v' + a` above its mirror in the reflected link field `θ* u`, the weighted slab Fock
matrices are adjoint,

`β' 𝔑[B_{θ* u}; Θ x] α' = (β 𝔑[B_u; x] α)ᴴ`,

for every insertion `x` of the slab and its reflection `Θ x` (`slabReflectIns`), if the weights
of the reflected slab are the conjugates of those of the slab up to the signs `-j` of the
generators (`hα`, `hβ`) and the reflection carries every weighted crossing mode of a level to
itself (`hfα`, `hfβ`, the crossing pairs at a mirror being mirror pairs). -/
theorem fockWeight_mul_slabFock_reflectLinkField_mul_fockWeight [∀ k, Fintype (keySite h m Sp k)]
    (hj : ∀ σ, j σ * j σ = 1) (ha : a + b' = c) (hb : a' + b = c) {v v' : X}
    (hH : b = h v + a') (hgap : a < b) (hH' : b' = h v' + a) (hgap' : a' < b')
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (x : ExteriorAlgebra ℂ (chainBlockSite h m Sp a b ×ₗ Fin 2 → ℂ))
    (x' : ExteriorAlgebra ℂ (chainBlockSite h m Sp a' b' ×ₗ Fin 2 → ℂ))
    (hx : x' = slabReflectIns hm hθ hθh Sp (diagonal j) ha hb x)
    {α : chainMode h m Sp a' ×ₗ Fin 2 → ℂ}
    {β : chainMode h m Sp a ×ₗ Fin 2 → ℂ} {α' : chainMode h m Sp a ×ₗ Fin 2 → ℂ}
    {β' : chainMode h m Sp a' ×ₗ Fin 2 → ℂ}
    (hα : ∀ q, β' q * -j (ofLex (ofLex q).1).2.1.2 = star (α q))
    (hβ : ∀ q, α' q * -j (ofLex (ofLex q).1).1.1.2 = star (β q))
    (hfα : ∀ q, α q ≠ 0 → chainBlockReflect hm hθ hθh Sp ha hb
      (slabHigh hgap' (ofLex (ofLex q).1).2) = slabLow v hH hgap (ofLex (ofLex q).1).1)
    (hfβ : ∀ q, β q ≠ 0 → chainBlockReflect hm hθ hθh Sp ha hb
      (slabLow v' hH' hgap' (ofLex (ofLex q).1).1) = slabHigh hgap (ofLex (ofLex q).1).2) :
    fockWeight β' * slabFock h m (slabBlockMatrix h m p γ w ρ M (reflectLinkField θ u) a' b') x'
        v' hH' hgap' * fockWeight α' =
      (fockWeight β * slabFock h m (slabBlockMatrix h m p γ w ρ M u a b) x v hH hgap *
        fockWeight α)ᴴ := by
  ext I' I
  rw [slabFock_eq_crossFock, slabFock_eq_crossFock, hx, slabReflectIns_diagonal,
    exp_gaussianForm_slabBlockMatrix_reflectLinkField hm hθ hθh Sp hγ hγγ hJ w ρ M ha hb u,
    ← map_mul, ← map_mul]
  set φ := chainBlockReflect hm hθ hθh Sp ha hb with hφ
  have hs : ∀ z : chainBlockSite h m Sp a' b', -j z.1.2 * -j z.1.2 = 1 := fun z ↦ by
    rw [neg_mul_neg, hj]
  have hrel : ∀ x, crossFock (fun μ : chainMode h m Sp a' ↦ slabHigh (Sp := Sp) hgap' (ofLex μ).2)
      (fun μ : chainMode h m Sp a ↦ slabLow (Sp := Sp) v' hH' hgap' (ofLex μ).1)
      (ExteriorAlgebra.map (relabel (R := ℂ) φ.symm).toLinearMap x) =
      crossFock (fun μ : chainMode h m Sp a' ↦ φ (slabHigh (Sp := Sp) hgap' (ofLex μ).2))
        (fun μ : chainMode h m Sp a ↦ φ (slabLow (Sp := Sp) v' hH' hgap' (ofLex μ).1)) x := by
    intro x
    rw [← crossFock_map_relabel φ.symm]
    congr 1 <;> funext μ <;> simp
  rw [crossFock_map_pairMap_of_diag (S := diagonal fun z : chainBlockSite h m Sp a' b' ↦ -j z.1.2)
    (fun k k' hk ↦ diagonal_apply_ne _ hk) (fun k ↦ diagonal_apply_eq _ k) hs, hrel]
  simp only [fockWeight, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply,
    star_mul', star_prod]
  by_cases hI' : ∀ q ∈ I', α q ≠ 0
  · by_cases hI : ∀ q ∈ I, β q ≠ 0
    · rw [crossFock_congr _ (U₁ := fun μ ↦ slabLow (Sp := Sp) v hH hgap (ofLex μ).1)
        (L₁ := fun μ ↦ slabHigh (Sp := Sp) hgap (ofLex μ).2)
        (fun q hq ↦ hfα q (hI' q hq)) (fun q hq ↦ hfβ q (hI q hq)),
        crossFock_exp_gaussianForm_conjTranspose_mul, Matrix.conjTranspose_apply]
      have h1 : ∏ q ∈ I', star (α q) =
          (∏ q ∈ I', β' q) * ∏ q ∈ I', -j (ofLex (ofLex q).1).2.1.2 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun q _ ↦ (hα q).symm
      have h2 : ∏ q ∈ I, star (β q) =
          (∏ q ∈ I, α' q) * ∏ q ∈ I, -j (ofLex (ofLex q).1).1.1.2 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun q _ ↦ (hβ q).symm
      rw [h1, h2]
      simp only [slabHigh, slabLow]
      ring
    · obtain ⟨q, hq, hq0⟩ : ∃ q ∈ I, β q = 0 := by
        by_contra hc
        exact hI fun q hq h0 ↦ hc ⟨q, hq, h0⟩
      have h0 : α' q = 0 := by
        have := hβ q
        rw [hq0, star_zero] at this
        have h' := congrArg (· * -j (ofLex (ofLex q).1).1.1.2) this
        simp only [zero_mul, mul_assoc, neg_mul_neg, hj, mul_one] at h'
        exact h'
      rw [Finset.prod_eq_zero hq h0,
        Finset.prod_eq_zero (f := fun q ↦ star (β q)) hq (by simp [hq0])]
      ring
  · obtain ⟨q, hq, hq0⟩ : ∃ q ∈ I', α q = 0 := by
      by_contra hc
      exact hI' fun q hq h0 ↦ hc ⟨q, hq, h0⟩
    have h0 : β' q = 0 := by
      have := hα q
      rw [hq0, star_zero] at this
      have h' := congrArg (· * -j (ofLex (ofLex q).1).2.1.2) this
      simp only [zero_mul, mul_assoc, neg_mul_neg, hj, mul_one] at h'
      exact h'
    rw [Finset.prod_eq_zero hq h0,
      Finset.prod_eq_zero (f := fun q ↦ star (α q)) hq (by simp [hq0])]
    ring

end Block

/-! ### The crossing bonds at a level `0` -/

section Crossing

open CubicalCochain

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (hm : m ⬝ᵥ m ∣ 2) {p : (Fin (n + 1) → ℤ) →+ X} (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v))
  (hp : Function.Surjective p) {θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)}
  (hθ : θ.signedPerm = SignedPerm.reflection m hm) {o : ℤ} (ho : ∃ x, h x = o)
  (hθ0 : ∀ x, h x = o → θ.toFun x = x)

include hm hh hp hθ ho hθ0 in
/-- **The bonds crossing a level `o` of sites are mirror pairs along the normal** ([LP1] §2.3:
the crossing bond with lower end `x` has upper end `θ x`; [M] Lemma 4.3): a bond from a chamber
site of key `2o - 1` to one of key `2o + 1` is a wall reflection at a photon site of height `o`
(not of type `n + 1`), its upper end is the reflection of its lower end in the mirror fixing the
height `o`, and its direction is the unit normal `m̂`. The level contains a site (`ho`): for
`m ⬝ m = 1` the heights are even, and a level of odd height is a link plane, crossed by the bonds
of type `n + 1`. -/
theorem crossing_of_chamberKey {z z' : X × SignedPerm (Fin (n + 1))}
    (hz : chamberKey h m z = 2 * o - 1) (hz' : chamberKey h m z' = 2 * o + 1) {i : Fin (n + 2)}
    (hi : chamberNeighbor p z i = z') :
    i ≠ Fin.last (n + 1) ∧ z' = chamberReflect θ z ∧ bondDirection z.2 i = unitNormal m := by
  subst hi
  have hw := (show (z.2⁻¹ • m) ⬝ᵥ (z.2⁻¹ • m) ∣ 2 by
    rw [SignedPerm.dotProduct_smul_smul]; exact hm)
  have hls := leadSign_inv_smul_eq_one_or hm z.2
  have hil : i ≠ Fin.last (n + 1) := by
    rintro rfl
    have happ := inv_smul_chamberNeighbor_last_apply p z m
    have hfst : h (chamberNeighbor p z (Fin.last (n + 1))).1 =
        h z.1 + 2 / (m ⬝ᵥ m) * (z.2⁻¹ • m) 0 := by
      rw [chamberNeighbor_last_fst_eq, map_add, hh, dotProduct_smul_single_zero]
    have hw0 := coord_eq_of_dotProduct_self_dvd hw 0
    have hc : (m ⬝ᵥ m = 1 ∧ 2 / (m ⬝ᵥ m) = 2) ∨ (m ⬝ᵥ m = 2 ∧ 2 / (m ⬝ᵥ m) = 1) := by
      rcases dotProduct_self_eq_one_or_two hm with h' | h' <;> simp [h']
    obtain ⟨y, hy⟩ := hp z.1
    have hzy : h z.1 = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ y) := by rw [← hy, hh]
    obtain ⟨x₀, hx₀⟩ := ho
    obtain ⟨y₀, hy₀⟩ := hp x₀
    have hoy : o = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ y₀) := by rw [← hx₀, ← hy₀, hh]
    by_cases h0 : (z.2⁻¹ • m) 0 = 0
    · have hside : (chamberNeighbor p z (Fin.last (n + 1))).2⁻¹ • m = z.2⁻¹ • m := by
        ext k
        rw [happ]
        split_ifs with hk
        · rw [hk, h0, neg_zero]
        · rfl
      rw [chamberKey, hside, hfst, h0, mul_zero, add_zero] at hz'
      rw [chamberKey] at hz
      omega
    · have hs1 : leadSign (z.2⁻¹ • m) = (z.2⁻¹ • m) 0 :=
        leadSign_eq_of h0 fun k hk ↦ absurd hk (Fin.not_lt_zero k)
      have hs2 : leadSign ((chamberNeighbor p z (Fin.last (n + 1))).2⁻¹ • m) =
          -(z.2⁻¹ • m) 0 := by
        rw [leadSign_eq_of (j := 0) (by rw [happ, ite_eq_left rfl]; exact neg_ne_zero.2 h0)
          fun k hk ↦ absurd hk (Fin.not_lt_zero k), happ, ite_eq_left rfl]
      rw [chamberKey, hs2, hfst] at hz'
      rw [chamberKey, hs1] at hz
      rcases hc with ⟨-, hc2⟩ | ⟨-, hc2⟩ <;> rw [hc2] at hz' hzy hoy <;>
        rcases hw0 with hw0 | hw0 | hw0 <;> rw [hw0] at hz hz' h0 <;> omega
  have hfst := chamberNeighbor_fst_of_ne p z hil
  have hls' := leadSign_inv_smul_eq_one_or hm (chamberNeighbor p z i).2
  have hsy : leadSign ((chamberNeighbor p z i).2⁻¹ • m) =
      leadSign ((wallReflection i).right • (z.2⁻¹ • m)) := by
    rw [chamberNeighbor_snd, inv_mul_wallReflection_right_smul]
  rw [chamberKey, hfst] at hz'
  rw [chamberKey] at hz
  have h00 : h z.1 = o ∧ leadSign (z.2⁻¹ • m) = -1 ∧
      leadSign ((chamberNeighbor p z i).2⁻¹ • m) = 1 := by
    omega
  have hw' := eq_leadSign_smul_wallNormal hw hil (by rw [← hsy, h00.2.1, h00.2.2]; decide)
  rw [h00.2.1] at hw'
  have hσ : z.2⁻¹ • m = (((-1 : ℤˣ) : ℤ)) • wallNormal i := by
    rw [hw']
    rfl
  refine ⟨hil, Prod.ext ?_ ?_, ?_⟩
  · rw [hfst, chamberReflect_fst, hθ0 _ h00.1]
  · rw [chamberNeighbor_snd, chamberReflect_snd, hθ,
      reflection_mul_eq_mul_wallReflection_right hm hσ]
  · rw [bondDirection_eq_of_inv_smul_eq hσ]
    simp

variable [DecidableEq X] {Sp : Type*} [DecidableEq Sp] {γ : Fin (n + 1) → Matrix Sp Sp ℂ}
  {j : Sp → ℂ} (hJ : spinMatrix γ (unitNormal m) = diagonal j) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

omit [DecidableEq X] [DecidableEq Sp] in
theorem chamberNeighbor_siteAdd_iff (v : X) (z z' : (X × SignedPerm (Fin (n + 1))) × Sp)
    (i : Fin (n + 2)) :
    chamberNeighbor p (siteAdd z v).1 i = (siteAdd z' v).1 ↔ chamberNeighbor p z.1 i = z'.1 := by
  simp only [siteAdd, chamberNeighbor_add_fst, Prod.mk.injEq, add_left_inj]
  exact ⟨fun h' ↦ Prod.ext h'.1 h'.2, fun h' ↦ ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩⟩

omit [DecidableEq X] [DecidableEq Sp] in
theorem siteAdd_ne_of_chamberKey {z z' : (X × SignedPerm (Fin (n + 1))) × Sp} (v : X)
    (hzz : chamberKey h m z.1 ≠ chamberKey h m z'.1) : siteAdd z v ≠ siteAdd z' v := by
  intro h'
  have h1 : z.1 = z'.1 := Prod.ext (add_right_cancel (congrArg (fun y ↦ y.1.1) h'))
    (congrArg (fun y ↦ y.1.2) h')
  exact hzz (by rw [h1])

include hm hh hp hθ ho hθ0 hJ in
/-- **The crossing entries upwards across a level `o` of sites**: between a site of key `2o - 1`
and one of key `2o + 1`, in every link field and at every translation, the chamber Dirac entry
is the sum over the bonds of the pair of `-(wᵢ / 2) (ρ - j_σ)` for equal spins: the crossing
hopping `(wᵢ / 2) (ρ - γ_{m̂})` with `γ_{m̂} = diag(j)` ([LP1] `eq:reg-crossing-projectors`). -/
theorem chamberDirac_siteAdd_crossing_up (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (v : X)
    {z z' : (X × SignedPerm (Fin (n + 1))) × Sp} (hz : chamberKey h m z.1 = 2 * o - 1)
    (hz' : chamberKey h m z'.1 = 2 * o + 1) :
    chamberDirac p γ w ρ M u (siteAdd z v) (siteAdd z' v) =
      -∑ i, if chamberNeighbor p z.1 i = z'.1 then
        ((w i / 2 : ℝ) : ℂ) * (if z.2 = z'.2 then (ρ : ℂ) - j z.2 else 0) else 0 := by
  rw [chamberDirac_apply, ite_eq_right (siteAdd_ne_of_chamberKey v (by rw [hz, hz']; omega)),
    zero_sub]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hc : chamberNeighbor p z.1 i = z'.1
  · obtain ⟨hil, -, hdir⟩ := crossing_of_chamberKey hm hh hp hθ ho hθ0 hz hz' hc
    rw [ite_eq_left ((chamberNeighbor_siteAdd_iff v z z' i).2 hc), ite_eq_left hc]
    have hph : bondPhase p u (siteAdd z v).1 i = 1 := by simp [bondPhase, hil]
    rw [hph, bondHopping_eq_spinMatrix]
    change (((1 : Circle) : ℂ)) * (((w i / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 -
      spinMatrix γ (bondDirection z.1.2 i))) z.2 z'.2 = _
    rw [hdir, hJ]
    by_cases hs : z.2 = z'.2
    · rw [ite_eq_left hs, ← hs]
      simp
    · rw [ite_eq_right hs]
      simp [diagonal_apply_ne _ hs, one_apply_ne hs]
  · rw [ite_eq_right (fun h' ↦ hc ((chamberNeighbor_siteAdd_iff v z z' i).1 h')), ite_eq_right hc]

include hm hh hp hθ ho hθ0 hJ in
/-- **The crossing entries downwards across a level `o` of sites**: `-(wᵢ / 2) (ρ + j_σ)` for equal
spins, summed over the bonds of the pair: the reversed crossing hopping `(wᵢ / 2) (ρ + γ_{m̂})`. -/
theorem chamberDirac_siteAdd_crossing_down (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (v : X)
    {z z' : (X × SignedPerm (Fin (n + 1))) × Sp} (hz : chamberKey h m z.1 = 2 * o - 1)
    (hz' : chamberKey h m z'.1 = 2 * o + 1) :
    chamberDirac p γ w ρ M u (siteAdd z' v) (siteAdd z v) =
      -∑ i, if chamberNeighbor p z.1 i = z'.1 then
        ((w i / 2 : ℝ) : ℂ) * (if z.2 = z'.2 then (ρ : ℂ) + j z.2 else 0) else 0 := by
  rw [chamberDirac_apply, ite_eq_right (siteAdd_ne_of_chamberKey v (by rw [hz, hz']; omega)),
    zero_sub]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsymm : chamberNeighbor p z'.1 i = z.1 ↔ chamberNeighbor p z.1 i = z'.1 :=
    ⟨fun h' ↦ by rw [← h', chamberNeighbor_chamberNeighbor],
      fun h' ↦ by rw [← h', chamberNeighbor_chamberNeighbor]⟩
  by_cases hc : chamberNeighbor p z.1 i = z'.1
  · obtain ⟨hil, -, hdir⟩ := crossing_of_chamberKey hm hh hp hθ ho hθ0 hz hz' hc
    rw [ite_eq_left ((chamberNeighbor_siteAdd_iff v z' z i).2 (hsymm.2 hc)), ite_eq_left hc]
    have hph : bondPhase p u (siteAdd z' v).1 i = 1 := by simp [bondPhase, hil]
    have hdir' : bondDirection z'.1.2 i = -unitNormal m := by
      rw [← hc, chamberNeighbor_snd, bondDirection_mul_wallReflection_right, hdir]
    rw [hph, bondHopping_eq_spinMatrix]
    change (((1 : Circle) : ℂ)) * (((w i / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 -
      spinMatrix γ (bondDirection z'.1.2 i))) z'.2 z.2 = _
    rw [hdir', spinMatrix_neg, hJ]
    by_cases hs : z.2 = z'.2
    · rw [ite_eq_left hs, ← hs]
      simp
    · rw [ite_eq_right hs]
      simp [diagonal_apply_ne _ (Ne.symm hs), one_apply_ne (Ne.symm hs)]
  · rw [ite_eq_right (fun h' ↦ hc (hsymm.1 ((chamberNeighbor_siteAdd_iff v z' z i).1 h'))),
      ite_eq_right hc]

include hm hh hp hθ ho hθ0 hJ in
/-- **The crossing coefficients at a level `o` of sites** ([LP1] `eq:reg-crossing-modes`): for
the pair `(zl, zu)` of a site of key `2o - 1` and one of key `2o + 1`, the coefficient of the mode
`ε = 0` is `∑ (wᵢ/2) (ρ - j_σ)` and that of `ε = 1` is `-∑ (wᵢ/2) (ρ + j_σ)`, over the bonds of
the pair and for equal spins, in every link field and at every translation. -/
theorem slabCross_level_apply (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (v : X)
    (zl : keySite h m Sp (2 * o - 1)) (zu : keySite h m Sp (2 * o + 1)) (ε : Fin 2) :
    slabCross h m p γ w ρ M u v (toLex (toLex (zl, zu), ε)) =
      if ε = 0 then ∑ i, (if chamberNeighbor p zl.1.1 i = zu.1.1 then
          ((w i / 2 : ℝ) : ℂ) * (if zl.1.2 = zu.1.2 then (ρ : ℂ) - j zl.1.2 else 0) else 0)
      else -∑ i, (if chamberNeighbor p zl.1.1 i = zu.1.1 then
          ((w i / 2 : ℝ) : ℂ) * (if zl.1.2 = zu.1.2 then (ρ : ℂ) + j zl.1.2 else 0) else 0) := by
  simp only [slabCross, crossCoeff, ofLex_toLex]
  rw [chamberDirac_siteAdd_crossing_up hm hh hp hθ ho hθ0 hJ w ρ M u v zl.2 zu.2,
    chamberDirac_siteAdd_crossing_down hm hh hp hθ ho hθ0 hJ w ρ M u v zl.2 zu.2, neg_neg]
  split_ifs with hε <;> simp only [hε, ↓reduceIte]

include hm hh hp hθ ho hθ0 hJ in
/-- **The crossing coefficients at a level `o` of sites do not depend on the link field or the
translation**: the crossing bonds at a site or diagonal mirror lie over a photon site (no cut
link, [LP1] Proposition `prop:reg-crossing-expansion`, `u_i = 1`). -/
theorem slabCross_level_eq (u u' : CubicalCell X (Fin (n + 1)) 1 → Circle) (v v' : X) :
    slabCross h m p γ w ρ M u v (o' := o) = slabCross h m p γ w ρ M u' v' := by
  funext q
  obtain ⟨⟨μ, ε⟩, rfl⟩ := toLex.surjective q
  obtain ⟨⟨zl, zu⟩, rfl⟩ := toLex.surjective μ
  rw [slabCross_level_apply hm hh hp hθ ho hθ0 hJ w ρ M,
    slabCross_level_apply hm hh hp hθ ho hθ0 hJ w ρ M]

include hm hh hp hθ ho hθ0 hJ in
/-- **A weighted crossing mode at a level `o` of sites is a mirror pair with equal spins**: if its
crossing coefficient does not vanish, its upper site is the reflection of its lower site. -/
theorem eq_chamberReflect_of_slabCross_ne_zero (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (v : X) {q : chainMode h m Sp o ×ₗ Fin 2} (hq : slabCross h m p γ w ρ M u v q ≠ 0) :
    (ofLex (ofLex q).1).2.1 =
      (chamberReflect θ (ofLex (ofLex q).1).1.1.1, (ofLex (ofLex q).1).1.1.2) := by
  obtain ⟨⟨μ, ε⟩, rfl⟩ := toLex.surjective q
  obtain ⟨⟨zl, zu⟩, rfl⟩ := toLex.surjective μ
  rw [slabCross_level_apply hm hh hp hθ ho hθ0 hJ w ρ M] at hq
  simp only [ofLex_toLex]
  by_contra hne
  have hterm : ∀ (i : Fin (n + 2)) (b : ℂ), (if chamberNeighbor p zl.1.1 i = zu.1.1 then
      ((w i / 2 : ℝ) : ℂ) * (if zl.1.2 = zu.1.2 then b else 0) else 0) = 0 := by
    intro i b
    by_cases h1 : chamberNeighbor p zl.1.1 i = zu.1.1
    · have hc := (crossing_of_chamberKey hm hh hp hθ ho hθ0 zl.2 zu.2 h1).2.1
      have h2 : ¬zl.1.2 = zu.1.2 := fun h2 ↦ hne (Prod.ext hc h2.symm)
      simp [h1, h2]
    · simp [h1]
  apply hq
  rw [Finset.sum_eq_zero fun i _ ↦ hterm i _, Finset.sum_eq_zero fun i _ ↦ hterm i _]
  simp

include hm hh hp hθ ho hθ0 hJ in
/-- **The sign of a crossing coefficient at a level `o` of sites is the sign of its upper spin**
([LP1] `eq:reg-crossing-modes`: all crossing weights `ω` are positive once the reflection
carries the factor `-γ_{m̂}`): for `wᵢ ≥ 0`, `|ρ| ≤ 1` and `j_σ = ± 1`, the coefficient of every
mode is `c = -j_{σᵤ} |c|`, `σᵤ` the spin of the upper site of the mode. -/
theorem slabCross_level_eq_mul_norm (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (hj : ∀ σ, j σ = 1 ∨ j σ = -1) (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (v : X)
    (q : chainMode h m Sp o ×ₗ Fin 2) :
    slabCross h m p γ w ρ M u v q =
      -j (ofLex (ofLex q).1).2.1.2 * (‖slabCross h m p γ w ρ M u v q‖ : ℂ) := by
  obtain ⟨⟨μ, ε⟩, rfl⟩ := toLex.surjective q
  obtain ⟨⟨zl, zu⟩, rfl⟩ := toLex.surjective μ
  rw [slabCross_level_apply hm hh hp hθ ho hθ0 hJ w ρ M]
  simp only [ofLex_toLex]
  set W : ℝ := ∑ i, if chamberNeighbor p zl.1.1 i = zu.1.1 then w i / 2 else 0 with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ by
    split_ifs
    · exact div_nonneg (hw i) zero_le_two
    · exact le_rfl
  have hsum : ∀ b : ℂ, ∑ i, (if chamberNeighbor p zl.1.1 i = zu.1.1 then
      ((w i / 2 : ℝ) : ℂ) * b else 0) = (W : ℂ) * b := fun b ↦ by
    rw [hW, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have hρ' := abs_le.1 hρ
  have key : ∀ r s : ℝ, (s = 1 ∨ s = -1) → 0 ≤ s * r →
      (r : ℂ) = (s : ℂ) * (‖(r : ℂ)‖ : ℂ) := by
    intro r s hs hsr
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases hs with rfl | rfl
    · rw [one_mul] at hsr
      rw [abs_of_nonneg hsr]
      simp
    · rw [abs_of_nonpos (by linarith)]
      push_cast
      ring
  by_cases hs : zl.1.2 = zu.1.2
  · simp only [hs, ↓reduceIte, hsum]
    have hgen : ∀ r s : ℝ, (s = 1 ∨ s = -1) → 0 ≤ s * r → ∀ c : ℂ, c = (r : ℂ) →
        c = (s : ℂ) * (‖c‖ : ℂ) := fun r s hs hsr c hc ↦ by
      subst hc
      exact key r s hs hsr
    rcases hj zu.1.2 with hjσ | hjσ <;> rw [hjσ] <;> split_ifs
    · exact (hgen (W * (ρ - 1)) (-1) (Or.inr rfl) (by nlinarith) _ (by push_cast; ring)).trans
        (by norm_num)
    · exact (hgen (-(W * (ρ + 1))) (-1) (Or.inr rfl) (by nlinarith) _
        (by push_cast; ring)).trans (by norm_num)
    · exact (hgen (W * (ρ + 1)) 1 (Or.inl rfl) (by nlinarith) _ (by push_cast; ring)).trans
        (by norm_num)
    · exact (hgen (-(W * (ρ - 1))) 1 (Or.inl rfl) (by nlinarith) _
        (by push_cast; ring)).trans (by norm_num)
  · simp only [hs, ↓reduceIte, mul_zero, ite_self, Finset.sum_const_zero, neg_zero, norm_zero,
      Complex.ofReal_zero]

end Crossing

/-! ### The symmetric weights at a level of sites and the reflection of a slab across it -/

section Level

open CubicalCochain

@[simp]
theorem _root_.CubicalCochain.LatticeReflection.signedPerm_translate {n : ℕ} {X : Type*}
    [AddCommGroup X] {e : Fin (n + 1) → X} (θ : LatticeReflection e) (v : X)
    (hv : ∀ x, θ.toFun (x + v) = θ.toFun x - v) :
    (θ.translate v hv).signedPerm = θ.signedPerm :=
  rfl

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (hm : m ⬝ᵥ m ∣ 2) {p : (Fin (n + 1) → ℤ) →+ X} (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v))
  (hp : Function.Surjective p) {θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)}
  (hθ : θ.signedPerm = SignedPerm.reflection m hm) {o : ℤ} (ho : ∃ x, h x = o)
  (hθ0 : ∀ x, h x = o → θ.toFun x = x)

include hm hh hp hθ ho hθ0 in
/-- **The reflection fixing a level `o` of sites reverses the heights about it**:
`h (θ x) = 2 o - h x`. -/
theorem height_toFun_of_level (x : X) : h (θ.toFun x) = 2 * o - h x := by
  obtain ⟨x₀, hx₀⟩ := ho
  obtain ⟨y, rfl⟩ := hp x
  obtain ⟨y₀, rfl⟩ := hp x₀
  have hR : θ.signedPerm⁻¹ = θ.signedPerm :=
    inv_eq_of_mul_eq_one_right (LatticeReflection.signedPerm_mul_self _)
  have hRm : θ.signedPerm • m = -m := by
    rw [hθ, SignedPerm.reflection_smul (R := ℤ)]
    simp only [Int.cast_id]
    rw [Int.ediv_mul_cancel hm, two_smul]
    abel
  have hθp := θ.toFun_add (p y₀) (y - y₀)
  rw [← map_add, add_sub_cancel, hθ0 _ hx₀] at hθp
  have hx₀' : 2 / (m ⬝ᵥ m) * (m ⬝ᵥ y₀) = o := by rw [← hh]; exact hx₀
  rw [hθp, map_add, hx₀, hh, hh, dotProduct_comm m (θ.signedPerm • (y - y₀)),
    SignedPerm.smul_dotProduct_eq_dotProduct_inv_smul, hR, hRm, dotProduct_neg,
    dotProduct_comm (y - y₀) m, dotProduct_sub]
  linear_combination hx₀'

include hm hh hp hθ ho hθ0 in
/-- **The reflection across the level `H = h v + o`** (`θ_v = θ + v` with `θ (x + v) = θ x - v`)
reverses the heights about the midpoint of `o` and `H`: `h (θ_v x) = H + o - h x`. -/
theorem height_translate_toFun {v : X} (hv : ∀ x, θ.toFun (x + v) = θ.toFun x - v) {H : ℤ}
    (hH : H = h v + o) (x : X) : h ((θ.translate v hv).toFun x) = H + o - h x := by
  rw [LatticeReflection.translate_toFun, map_add, height_toFun_of_level hm hh hp hθ ho hθ0, hH]
  ring

variable [DecidableEq X] {Sp : Type*} [Fintype Sp] [DecidableEq Sp]
  {γ : Fin (n + 1) → Matrix Sp Sp ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {j : Sp → ℂ}
  (hJ : spinMatrix γ (unitNormal m) = diagonal j) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

omit [Fintype Sp] in
include hm hh hp hθ ho hθ0 hJ in
/-- **The crossing coefficients of a level `o` of sites split as `√|c| (-j_σ √|c|)`**, in every
link field and at every translation, `c` the crossing coefficients of the level (`wᵢ ≥ 0`,
`|ρ| ≤ 1`, `j = ± 1`): the witness of the splitting hypothesis of
`trace_chainFock_eq_trace_chainSymFock` at site and diagonal mirrors. -/
theorem slabCross_level_eq_mul (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (hj : ∀ σ, j σ = 1 ∨ j σ = -1) (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (v : X) :
    slabCross h m p γ w ρ M u v (o' := o) =
      (fun q ↦ (√‖slabCross h m p γ w ρ M 1 0 q‖ : ℂ)) *
        fun q ↦ -j (ofLex (ofLex q).1).2.1.2 * (√‖slabCross h m p γ w ρ M 1 0 q‖ : ℂ) := by
  funext q
  rw [slabCross_level_eq hm hh hp hθ ho hθ0 hJ w ρ M u 1 v 0, Pi.mul_apply]
  conv_lhs => rw [slabCross_level_eq_mul_norm hm hh hp hθ ho hθ0 hJ w ρ M hw hρ hj]
  have hs := Real.mul_self_sqrt (norm_nonneg (slabCross h m p γ w ρ M 1 0 q))
  calc -j (ofLex (ofLex q).1).2.1.2 * (‖slabCross h m p γ w ρ M 1 0 q‖ : ℂ) =
      -j (ofLex (ofLex q).1).2.1.2 * ((√‖slabCross h m p γ w ρ M 1 0 q‖ *
        √‖slabCross h m p γ w ρ M 1 0 q‖ : ℝ) : ℂ) := by rw [hs]
    _ = _ := by push_cast; ring

variable [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  {H : ℤ} [Fintype (chainBlockSite h m Sp o H)]

omit [Fintype (chainBlockSite h m Sp o H)] in
include hm hh hp hγ hγγ hJ in
/-- **[LP1] `eq:slab-matrix-adjoint` between two levels of sites, with the symmetric weights**:
for a reflection `Θ` with linear part the reflection in the normal, `h (Θ x) = c - h x`, the
slab from the level `a` to `b = h v + a'` and the slab from `a'` to `b' = h v' + a`
(`a + b' = c = a' + b`, steps `v, v'` along the normal), such that `x ↦ Θ x - v'` fixes the level
`a` and `x ↦ Θ x - v` fixes the level `a'`, the symmetric slab Fock matrices `β 𝔑 α` (`α = √|c|`,
`β = -j_σ √|c|`, `c` the crossing coefficients of the level of each family) of the reflected link
field on the second slab with the reflected insertion `Θ x` (`slabReflectIns`) and of the link
field on the first with the insertion `x` are adjoint. -/
theorem symSlabFock_reflectLinkField_of_levels (hj : ∀ σ, j σ = 1 ∨ j σ = -1)
    {Θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)}
    (hΘ : Θ.signedPerm = SignedPerm.reflection m hm) {a a' b b' c : ℤ}
    (hΘh : ∀ x, h (Θ.toFun x) = c - h x) (hab : a + b' = c) (hab' : a' + b = c) {v v' : X}
    (hv : ∀ x, Θ.toFun (x + v) = Θ.toFun x - v)
    (hv' : ∀ x, Θ.toFun (x + v') = Θ.toFun x - v') (ha : ∃ x, h x = a) (ha' : ∃ x, h x = a')
    (hfix : ∀ x, h x = a → Θ.toFun x - v' = x) (hfix' : ∀ x, h x = a' → Θ.toFun x - v = x)
    (hH : b = h v + a') (hgap : a < b) (hH' : b' = h v' + a) (hgap' : a' < b')
    [Fintype (chainBlockSite h m Sp a b)] [Fintype (chainBlockSite h m Sp a' b')]
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (x : ExteriorAlgebra ℂ (chainBlockSite h m Sp a b ×ₗ Fin 2 → ℂ))
    (x' : ExteriorAlgebra ℂ (chainBlockSite h m Sp a' b' ×ₗ Fin 2 → ℂ))
    (hx : x' = slabReflectIns hm hΘ hΘh Sp (diagonal j) hab hab' x) :
    fockWeight (fun q : chainMode h m Sp a' ×ₗ Fin 2 ↦ -j (ofLex (ofLex q).1).2.1.2 *
          (√‖slabCross h m p γ w ρ M 1 0 q‖ : ℂ)) *
        slabFock h m (slabBlockMatrix h m p γ w ρ M (reflectLinkField Θ u) a' b') x' v' hH'
          hgap' *
        fockWeight (fun q : chainMode h m Sp a ×ₗ Fin 2 ↦ (√‖slabCross h m p γ w ρ M 1 0 q‖ : ℂ)) =
      (fockWeight (fun q : chainMode h m Sp a ×ₗ Fin 2 ↦ -j (ofLex (ofLex q).1).2.1.2 *
          (√‖slabCross h m p γ w ρ M 1 0 q‖ : ℂ)) *
        slabFock h m (slabBlockMatrix h m p γ w ρ M u a b) x v hH hgap *
        fockWeight (fun q : chainMode h m Sp a' ×ₗ Fin 2 ↦
          (√‖slabCross h m p γ w ρ M 1 0 q‖ : ℂ)))ᴴ := by
  have hneg : ∀ {w : X}, (∀ x, Θ.toFun (x + w) = Θ.toFun x - w) →
      ∀ x, Θ.toFun (x + -w) = Θ.toFun x - -w := fun {w} hw x ↦ by
    have h1 := hw (x + -w)
    rw [neg_add_cancel_right] at h1
    rw [h1]
    abel
  -- the reflections fixing the two levels
  set θa := Θ.translate (-v') (hneg hv') with hθa
  set θa' := Θ.translate (-v) (hneg hv) with hθa'
  have hθa0 : ∀ x, h x = a → θa.toFun x = x := fun x hx ↦ by
    rw [hθa, LatticeReflection.translate_toFun, ← sub_eq_add_neg, hfix x hx]
  have hθa'0 : ∀ x, h x = a' → θa'.toFun x = x := fun x hx ↦ by
    rw [hθa', LatticeReflection.translate_toFun, ← sub_eq_add_neg, hfix' x hx]
  have hθas : θa.signedPerm = SignedPerm.reflection m hm := by
    rw [hθa, LatticeReflection.signedPerm_translate, hΘ]
  have hθa's : θa'.signedPerm = SignedPerm.reflection m hm := by
    rw [hθa', LatticeReflection.signedPerm_translate, hΘ]
  have hjj : ∀ σ, j σ * j σ = 1 := fun σ ↦ by rcases hj σ with h' | h' <;> rw [h'] <;> norm_num
  have hstar : ∀ σ, star (j σ) = j σ := fun σ ↦ by
    rcases hj σ with h' | h' <;> rw [h'] <;> simp
  have hR : Θ.signedPerm * Θ.signedPerm = 1 := LatticeReflection.signedPerm_mul_self _
  have hroot : ∀ {o' : ℤ} (q : chainMode h m Sp o' ×ₗ Fin 2),
      (√‖slabCross h m p γ w ρ M 1 0 q‖ : ℂ) ≠ 0 → slabCross h m p γ w ρ M 1 0 q ≠ 0 :=
    fun q hq hc ↦ hq (by rw [hc, norm_zero, Real.sqrt_zero, Complex.ofReal_zero])
  refine fockWeight_mul_slabFock_reflectLinkField_mul_fockWeight hm hΘ hΘh Sp hγ hγγ hJ w ρ M
    hjj hab hab' hH hgap hH' hgap' u x x' hx ?_ ?_ ?_ ?_
  · intro q
    simp only [Complex.star_def, Complex.conj_ofReal]
    linear_combination (√‖slabCross h m p γ w ρ M 1 0 q‖ : ℂ) * hjj _
  · intro q
    by_cases hc : slabCross h m p γ w ρ M 1 0 q = 0
    · simp [hc]
    · have hq := eq_chamberReflect_of_slabCross_ne_zero hm hh hp hθas ha hθa0 hJ w ρ M 1 0 hc
      have hs : (ofLex (ofLex q).1).2.1.2 = (ofLex (ofLex q).1).1.1.2 := by rw [hq]
      simp only [star_mul', star_neg, hstar, Complex.star_def, Complex.conj_ofReal, hs]
      ring
  · intro q hq
    have hq' := eq_chamberReflect_of_slabCross_ne_zero hm hh hp hθa's ha' hθa'0 hJ w ρ M 1 0
      (hroot q hq)
    refine Subtype.ext ?_
    rw [chainBlockReflect_apply]
    change (chamberReflect Θ (ofLex (ofLex q).1).2.1.1,
      (ofLex (ofLex q).1).2.1.2) = (((ofLex (ofLex q).1).1.1.1.1 + v,
        (ofLex (ofLex q).1).1.1.1.2), (ofLex (ofLex q).1).1.1.2)
    rw [hq']
    simp [chamberReflect, hθa', hneg hv, Θ.toFun_toFun, ← mul_assoc, hR]
  · intro q hq
    have hq' := eq_chamberReflect_of_slabCross_ne_zero hm hh hp hθas ha hθa0 hJ w ρ M 1 0
      (hroot q (by rintro h0; exact hq (by rw [h0, mul_zero])))
    refine Subtype.ext ?_
    rw [chainBlockReflect_apply]
    change (chamberReflect Θ ((ofLex (ofLex q).1).1.1.1.1 + v',
      (ofLex (ofLex q).1).1.1.1.2), (ofLex (ofLex q).1).1.1.2) = (ofLex (ofLex q).1).2.1
    rw [hq']
    simp [chamberReflect, hθa, hv', sub_eq_add_neg]

include hm hh hp hθ ho hθ0 hγ hγγ hJ in
/-- **[LP1] `eq:slab-matrix-adjoint` across a level `o` of sites, with the symmetric weights**:
for the slab from the level `o` to `H = h v + o` of a chain along the normal
(`θ (x + v) = θ x - v`) and its reflection `θ_v = θ + v` across the upper level, read from its
own base point, the symmetric slab Fock matrices `β 𝔑 α` with `α = √|c|`, `β = -j_σ √|c|` (`c`
the crossing coefficients of the level `o`) of the reflected link field and of the link field
are adjoint, with the insertion `x` on the slab and its reflection `Θ_v x` (`slabReflectIns`) on
the reflected one. -/
theorem symSlabFock_reflectLinkField_translate (hj : ∀ σ, j σ = 1 ∨ j σ = -1) {v : X}
    (hv : ∀ x, θ.toFun (x + v) = θ.toFun x - v)
    (hH : H = h v + o) (hgap : o < H) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (x x' : ExteriorAlgebra ℂ (chainBlockSite h m Sp o H ×ₗ Fin 2 → ℂ))
    (hx : x' = slabReflectIns hm ((θ.signedPerm_translate v hv).trans hθ)
      (height_translate_toFun hm hh hp hθ ho hθ0 hv hH) Sp (diagonal j) (add_comm o H)
      (add_comm o H) x) :
    fockWeight (fun q ↦ -j (ofLex (ofLex q).1).2.1.2 *
          (√‖slabCross h m p γ w ρ M 1 0 q‖ : ℂ)) *
        slabFock h m (slabBlockMatrix h m p γ w ρ M (reflectLinkField (θ.translate v hv) u) o H) x'
          v hH hgap *
        fockWeight (fun q ↦ (√‖slabCross h m p γ w ρ M 1 0 q‖ : ℂ)) =
      (fockWeight (fun q ↦ -j (ofLex (ofLex q).1).2.1.2 *
          (√‖slabCross h m p γ w ρ M 1 0 q‖ : ℂ)) *
        slabFock h m (slabBlockMatrix h m p γ w ρ M u o H) x v hH hgap *
        fockWeight (fun q ↦ (√‖slabCross h m p γ w ρ M 1 0 q‖ : ℂ)))ᴴ := by
  have hvΘ : ∀ x, (θ.translate v hv).toFun (x + v) = (θ.translate v hv).toFun x - v := fun x ↦ by
    rw [LatticeReflection.translate_toFun, LatticeReflection.translate_toFun, hv]
    abel
  have hfix : ∀ x, h x = o → (θ.translate v hv).toFun x - v = x := fun x hx ↦ by
    rw [LatticeReflection.translate_toFun, add_sub_cancel_right, hθ0 x hx]
  exact symSlabFock_reflectLinkField_of_levels hm hh hp hγ hγγ hJ w ρ M hj
    ((θ.signedPerm_translate v hv).trans hθ) (height_translate_toFun hm hh hp hθ ho hθ0 hv hH)
    (add_comm o H) (add_comm o H) hvΘ hvΘ ho ho hfix hfix hH hgap hH hgap u x x' hx

end Level

/-! ### Gauge transformations of a slab and the closing seam -/

section Gauge

open ExteriorAlgebra

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  {p : (Fin (n + 1) → ℤ) →+ X} [DecidableEq X] {Sp : Type*} [DecidableEq Sp]
  (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **The entries of the chamber Dirac matrix under a gauge transformation of the photon sites**
(entrywise, on any lattice): `𝒟_{u · dg}(a, b) = g(π a)⁻¹ 𝒟_u(a, b) g(π b)`. -/
theorem chamberDirac_mul_gaugeLinkField_apply (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (g : X → Circle) (a b : (X × SignedPerm (Fin (n + 1))) × Sp) :
    chamberDirac p γ w ρ M (u * gaugeLinkField p g) a b =
      (((g a.1.1)⁻¹ : Circle) : ℂ) * chamberDirac p γ w ρ M u a b * (g b.1.1 : ℂ) := by
  rw [chamberDirac_apply, chamberDirac_apply, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · split_ifs with hab
    · rw [hab, mul_comm, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
    · rw [mul_zero, zero_mul]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hN
    · rw [bondPhase_mul_gaugeLinkField, hN, Circle.coe_mul, Circle.coe_mul]
      ring
    · rw [mul_zero, zero_mul]

/-- **A gauge transformation of the photon sites conjugates the block matrix of a slab.** -/
theorem slabBlockMatrix_mul_gaugeLinkField (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (g : X → Circle) (o H : ℤ) (z z' : chainBlockSite h m Sp o H) :
    slabBlockMatrix h m p γ w ρ M (u * gaugeLinkField p g) o H z z' =
      (((g z.1.1.1)⁻¹ : Circle) : ℂ) * slabBlockMatrix h m p γ w ρ M u o H z z' *
        (g z'.1.1.1 : ℂ) := by
  simp only [slabBlockMatrix, Matrix.of_apply]
  split_ifs
  · exact chamberDirac_mul_gaugeLinkField_apply γ w ρ M u g z.1 z'.1
  · simp

variable [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]

/-- **The slab Fock matrix under a gauge transformation of the block** with signs: if the block
matrices are conjugate by the diagonal signs `g`, `g² = 1`, and the insertion `x'` is `x` with
every generator multiplied by its sign, the slab Fock matrices are conjugate by the signs of the
crossing generators, `𝔑[g B g; g x] = g_{high} 𝔑[B; x] g_{low}`. -/
theorem slabFock_of_gauge {o o' H : ℤ} (v : X) (hH : H = h v + o') (hgap : o < H)
    [Fintype (chainBlockSite h m Sp o H)]
    {B B' : Matrix (chainBlockSite h m Sp o H) (chainBlockSite h m Sp o H) ℂ}
    {g : chainBlockSite h m Sp o H → ℂ} (hg : ∀ z, g z * g z = 1)
    (hB : ∀ z z', B' z z' = g z * B z z' * g z')
    (x x' : ExteriorAlgebra ℂ (chainBlockSite h m Sp o H ×ₗ Fin 2 → ℂ))
    (hx : x' = ExteriorAlgebra.map (pairMap (diagonal g) (diagonal g)) x) :
    slabFock h m B' x' v hH hgap =
      fockWeight (fun q ↦ g (slabHigh (Sp := Sp) hgap (ofLex (ofLex q).1).2)) *
        slabFock h m B x v hH hgap *
        fockWeight (fun q ↦ g (slabLow (Sp := Sp) v hH hgap (ofLex (ofLex q).1).1)) := by
  have hB' : B' = diagonal g * B * (diagonal g)ᵀ := by
    ext z z'
    rw [hB, diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hnil : IsNilpotent (gaussianForm B) :=
    isNilpotent_of_mem_exteriorPower (Pi.basisFun ℂ _) two_ne_zero
      (gaussianForm_mem_exteriorPower _)
  rw [slabFock_eq_crossFock, slabFock_eq_crossFock, hB', hx,
    ← map_pairMap_gaussianForm,
    ← IsNilpotent.map_exp hnil, ← map_mul,
    crossFock_map_pairMap_of_diag (S := diagonal g) (fun k k' hk ↦ diagonal_apply_ne _ hk)
      (fun k ↦ diagonal_apply_eq _ k) hg]

/-- **A gauge transformation `g = ± 1` trivial at the lower crossing sites of a slab moves onto
the crossing modes of its upper level**: `𝔑[u · dg; g x] = 𝔑[u; x] · diag(g)`, the insertion
`x'` being `x` with every generator multiplied by `g` at its photon site, `g` read at the site
below the upper level of each mode, translated by the step `v`. -/
theorem slabFock_mul_gaugeLinkField_eq_mul_fockWeight {o o' H : ℤ} (v : X)
    (hH : H = h v + o') (hgap : o < H) [Fintype (chainBlockSite h m Sp o H)]
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) {g : X → Circle}
    (hg : ∀ x, g x = 1 ∨ g x = -1)
    (hlow : ∀ z : keySite h m Sp (2 * o + 1), g z.1.1.1 = 1)
    (x x' : ExteriorAlgebra ℂ (chainBlockSite h m Sp o H ×ₗ Fin 2 → ℂ))
    (hx : x' = ExteriorAlgebra.map (pairMap (diagonal fun z : chainBlockSite h m Sp o H ↦
      (g z.1.1.1 : ℂ)) (diagonal fun z : chainBlockSite h m Sp o H ↦ (g z.1.1.1 : ℂ))) x) :
    slabFock h m (slabBlockMatrix h m p γ w ρ M (u * gaugeLinkField p g) o H) x' v hH hgap =
      slabFock h m (slabBlockMatrix h m p γ w ρ M u o H) x v hH hgap *
        fockWeight fun q : chainMode h m Sp o' ×ₗ Fin 2 ↦
          (g ((ofLex (ofLex q).1).1.1.1.1 + v) : ℂ) := by
  have hsq : ∀ x, ((g x : Circle) : ℂ) * (g x : ℂ) = 1 := fun x ↦ by
    rcases hg x with h' | h' <;> rw [h'] <;> simp
  have hinv : ∀ x, (((g x)⁻¹ : Circle) : ℂ) = (g x : ℂ) := fun x ↦ by
    rcases hg x with h' | h' <;> rw [h'] <;> simp
  rw [slabFock_of_gauge v hH hgap (g := fun z ↦ (g z.1.1.1 : ℂ)) (fun z ↦ hsq _)
    (fun z z' ↦ by rw [slabBlockMatrix_mul_gaugeLinkField, hinv]) x x' hx]
  have h1 : (fun q : chainMode h m Sp o ×ₗ Fin 2 ↦
      ((g (slabHigh (Sp := Sp) hgap (ofLex (ofLex q).1).2).1.1.1 : Circle) : ℂ)) = fun _ ↦ 1 := by
    funext q
    simp only [slabHigh, hlow, Circle.coe_one]
  rw [h1, fockWeight_one, Matrix.one_mul]
  rfl

/-- **A gauge transformation with signs `1` below and `-1` above a slab** moves the closing
parity onto the upper level: `𝔑[u · dg; g x] = 𝔑[u; x] P`, for `g = ± 1` equal to `1` at the
photon sites of the lower crossing sites and `-1` at those of the upper crossing sites, the
insertion `x'` being `x` with every generator multiplied by `g` at its photon site. This is the
seam of an antiperiodic closing ([LP1] `eq:slab-trace`, `χ(g) = -1`) carried by the gauge `g`
across the slab. -/
theorem slabFock_mul_gaugeLinkField_eq_mul_fockParity {o o' H : ℤ} (v : X)
    (hH : H = h v + o') (hgap : o < H) [Fintype (chainBlockSite h m Sp o H)]
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) {g : X → Circle}
    (hg : ∀ x, g x = 1 ∨ g x = -1)
    (hlow : ∀ z : keySite h m Sp (2 * o + 1), g z.1.1.1 = 1)
    (hhigh : ∀ z : keySite h m Sp (2 * o' - 1), g (z.1.1.1 + v) = -1)
    (x x' : ExteriorAlgebra ℂ (chainBlockSite h m Sp o H ×ₗ Fin 2 → ℂ))
    (hx : x' = ExteriorAlgebra.map (pairMap (diagonal fun z : chainBlockSite h m Sp o H ↦
      (g z.1.1.1 : ℂ)) (diagonal fun z : chainBlockSite h m Sp o H ↦ (g z.1.1.1 : ℂ))) x) :
    slabFock h m (slabBlockMatrix h m p γ w ρ M (u * gaugeLinkField p g) o H) x' v hH hgap =
      slabFock h m (slabBlockMatrix h m p γ w ρ M u o H) x v hH hgap * fockParity := by
  have h2 : (fun q : chainMode h m Sp o' ×ₗ Fin 2 ↦ (g ((ofLex (ofLex q).1).1.1.1.1 + v) : ℂ)) =
      fun _ ↦ -1 := funext fun q ↦ by
    rw [hhigh (ofLex (ofLex q).1).1, Circle.coe_neg, Circle.coe_one]
  rw [slabFock_mul_gaugeLinkField_eq_mul_fockWeight γ w ρ M v hH hgap u hg hlow x x' hx, h2,
    fockWeight_neg_one]

end Gauge

/-! ### The symmetric slab transfer matrices of a chain -/

section Sym

open ExteriorAlgebra CubicalCochain CubicalCell

variable {n : ℕ} {X T : Type*} [AddCommGroup X] [AddCommGroup T] {h : X →+ ℤ}
  {m : Fin (n + 1) → ℤ} (p : (Fin (n + 1) → ℤ) →+ X) (π : X →+ T)
  (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (δ : ℤ) (r : ℝ) {L : ℕ} {s : Fin (L + 2 + 1) → X}
  {O : Type*} [DecidableEq O] {ofs : O → ℤ} {q : Fin (L + 2 + 1) → O} [DecidableEq X]
  {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) (τ : CubicalCell T (Fin (n + 1)) 1 → Circle)
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  [∀ j, Fintype (chainBlockSite h m Sp (ofs (q j.castSucc))
    (chainHeight (h := h) s j + ofs (q j.succ)))]

variable (h m) in
/-- **The symmetric slab transfer matrix of the slab `l` of a chain, with the insertion `x` in
its open slab** ([LP1] `eq:slab-kernel`, the factor `√(ω_{I'} ω_I)`): the slab Fock matrix of the
slab with the insertion between the weights `β` of the crossing modes of its lower level and `α`
of those of its upper level, the closing parity on the last slab, placed between the Fock spaces
of the classes of its levels. With `c = α β` the
crossing coefficients of each level, the chain carries the same trace as with the full crossing
weights at the upper levels (`trace_chainFock_eq_trace_chainSymFock`). -/
noncomputable def chainSymFock (α β : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ)
    (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (l : Fin (L + 2))
    (D : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin δ ℝ ℤ 1 (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)))
    (x : ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2 → ℂ)) :
    Matrix (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))
      (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) ℂ :=
  Matrix.sigmaBlock (q l.castSucc) (q (finRotate (L + 2) l).castSucc)
    (fockWeight (β (q l.castSucc)) *
      slabFock h m (slabBlockMatrix h m p γ w ρ M
        (slabLinkField p hfin δ r (readLinkField π (s l.castSucc) τ) D) (ofs (q l.castSucc))
          (chainHeight (h := h) s l + ofs (q l.succ))) x
        (s l.succ - s l.castSucc) (chainHeight_add_eq ofs hq l)
        (lt_chainHeight_add_of_gap ofs hgap l) *
      fockWeight (α (q (finRotate (L + 2) l).castSucc)) *
      (if l = Fin.last (L + 1) then fockParity else 1))

/-- **The symmetric slab transfer matrices carry the trace of the slab transfer matrices**, for
every insertions `ξ_l` of the slabs: if the crossing coefficients of the upper level of every slab
split as `α β` of its class, moving `β` to the lower level of the next slab leaves the trace of the
chain unchanged. -/
theorem trace_chainFock_eq_trace_chainSymFock [Fintype O]
    (α β : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ) (hq : q (Fin.last (L + 2)) = q 0)
    (hgap : ∀ j : Fin (L + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    (D : (l : Fin (L + 2)) → SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin δ ℝ ℤ 1
      (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)))
    (hαβ : ∀ l, slabCross h m p γ w ρ M
      (slabLinkField p hfin δ r (readLinkField π (s l.castSucc) τ) (D l))
        (s l.succ - s l.castSucc) (o' := ofs (q (finRotate (L + 2) l).castSucc)) =
      α (q (finRotate (L + 2) l).castSucc) * β (q (finRotate (L + 2) l).castSucc))
    (ξ : (l : Fin (L + 2)) → ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2 → ℂ)) :
    trace (List.ofFn fun l ↦ chainFock h m p π hfin δ r γ w ρ M τ hq hgap l (D l) (ξ l)).prod =
      trace (List.ofFn fun l ↦
        chainSymFock h m p π hfin δ r γ w ρ M τ α β hq hgap l (D l) (ξ l)).prod := by
  simp only [chainFock, chainSymFock, slabTransfer]
  exact trace_list_ofFn_prod_sigmaBlock_fockWeight_split (K := fun o ↦ chainMode h m Sp (ofs o))
    (fun i ↦ q i.castSucc) _ _ α β hαβ _

end Sym

end AffineSignedPerm
