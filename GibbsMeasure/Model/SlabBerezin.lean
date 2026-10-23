/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.SlabDirac
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Substitution
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ThickBlock

/-!
# The chamber Berezin integral with insertions as a transfer trace

On the photon lattice `T × Y` with `k + 2` slabs at the times `e i`, the chamber Dirac matrix,
twisted by `γ₀ = diag(ev)` on the upper half-slabs (`slabTwist`) and indexed by the half-slabs
(`slabEquiv`), is block-cyclic (`submatrix_slabTwist_mul_chamberDirac`). This file transports the
**Berezin integral** along these two changes of generators, not only the determinant:

* the twist is the substitution `pairMap S S` of the generators, which multiplies the Berezin
  integral by `(det S)² = 1` and carries `-ψ̄ 𝒟 ψ` to `-ψ̄ (S 𝒟 S) ψ`;
* the half-slab indexing is the relabeling `relabel`, which preserves the Berezin integral.

A Grassmann element of the half-slab `j` (an element of the exterior algebra of its generators
`SlabIndex ×ₗ Fin 2`) enters the chamber algebra by `halfSlabEmb j`: the block embedding, the
relabeling and the twist. With even insertions `Yu i`, `Yl i` in the upper and lower half-slabs
of the slab `i` (`berezin_exp_chamberDirac_mul_eq_trace`, [LP] `eq:slab-trace` before the photon
integral):

`∫ e^{-ψ̄ 𝒟 ψ} ∏ⱼ Yⱼ = tr ∏ᵢ (𝔑[e^{G(uᵢ)} Yuᵢ] cuᵢ 𝔑[e^{G(lᵢ)} Ylᵢ] clᵢ Pᵢ)`,

`lᵢ` the block of the lower half-slab of the slab `e i` (`lowerBlock`), `uᵢ` the adjoint of the
block of the lower half-slab of the slab above, `cuᵢ` the link-plane crossings with the weights
`linkWeight` and the phases `linkPhase` of the time links, `clᵢ` the site-plane crossings with the
weights `siteWeight`, and `Pᵢ` the closing parity after the last slab.

With `2k + 4 = (K + 2)(H + 1)` the half-slabs group into `K + 2` thick slabs of `H + 1`
half-slabs (`thickSlabEmb`), and arbitrary even insertions `X_J` of the thick slabs give
(`berezin_exp_chamberDirac_mul_thick_eq_trace`, [LP] `eq:slab-trace`, `eq:slab-fermion-matrix`
for slabs of several steps) `∫ e^{-ψ̄ 𝒟 ψ} ∏_J X_J = tr ∏_J (𝔗[e^{G(C_J)} X_J] cl P_J)`, with the
thick slab fermion matrices `ExteriorAlgebra.thickSlabMatrix` of the chain matrices `C_J` of the
half-slab blocks and the crossings inside the thick slab.

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4 `eq:slab-fermion-matrix`, `eq:slab-matrix-composition`, `eq:slab-trace`, §5.1.
-/

@[expose] public section

open Equiv Finset Function Matrix CubicalCochain CubicalCell ExteriorAlgebra

namespace AffineSignedPerm

/-! ### The twist of the upper half-slabs -/

section Twist

variable {n : ℕ} {T Y : Type*} [DecidableEq T] [DecidableEq Y] [Fintype T] [Fintype Y]
  {s : Type*} [DecidableEq s] [Fintype s] {ev : s → ℝ}

theorem slabTwist_mul_self (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1) :
    slabTwist (T := T) (Y := Y) (n := n) ev * slabTwist ev = 1 := by
  rw [slabTwist, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  split_ifs
  · exact one_mul 1
  · rcases hev x.2 with h | h <;> simp [h]

/-- The twist substitution is an involution. -/
theorem pairMap_slabTwist_comp_self [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)]
    (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1) :
    pairMap (R := ℂ) (slabTwist (T := T) (Y := Y) (n := n) ev) (slabTwist ev) ∘ₗ
      pairMap (slabTwist ev) (slabTwist ev) = LinearMap.id := by
  rw [pairMap_comp_pairMap, slabTwist_mul_self hev, pairMap_one_one]

end Twist

variable {n : ℕ} {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y]
  [Fintype T] [Fintype Y] (τ : T) (e' : Fin n → Y) {s : Type*} [DecidableEq s] [Fintype s]
  [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] {k : ℕ} (e : Fin (k + 2) ≃ T)

/-! ### The half-slab generators in the chamber algebra -/

variable (s) in
/-- **The block-cyclic generators of `k + 2` slabs as chamber generators**: the half-slab pairs
(`ExteriorAlgebra.pairEquiv`) followed by `slabEquiv`. -/
noncomputable def slabBlockEquiv :
    (Fin (2 * k + 2 + 2) ×ₗ SlabIndex s n Y) ≃ ((T × Y) × SignedPerm (Fin (n + 1))) × s :=
  (pairEquiv k (SlabIndex s n Y)).trans (slabEquiv τ e)

/-- **The embedding of the generators of the half-slab `j` into the chamber generators**: the
block embedding, the relabeling along `slabBlockEquiv` and the twist by `γ₀` on the upper
half-slabs. -/
noncomputable def halfSlabEmb (ev : s → ℝ) (j : Fin (2 * k + 2 + 2)) :
    (SlabIndex s n Y ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      ((((T × Y) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
  pairMap (slabTwist ev) (slabTwist ev) ∘ₗ
    ((relabel (slabBlockEquiv τ s e)).toLinearMap ∘ₗ blockEmb j)

/-! ### The Berezin integral as a transfer trace -/

section Transport

variable {γ : Fin (n + 1) → Matrix s s ℂ} {ev : s → ℝ} (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (u : CubicalCell (T × Y) (Fin (n + 1)) 1 → Circle)

omit [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The twisted chamber Dirac matrix in the block-cyclic generators** is the block-cyclic matrix
of the half-slabs (`submatrix_slabTwist_mul_chamberDirac`). -/
theorem reindex_slabTwist_mul_chamberDirac (he : ∀ i, e (finRotate (k + 2) i) + τ = e i)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1) :
    reindex (slabBlockEquiv τ s e).symm (slabBlockEquiv τ s e).symm
        (slabTwist ev * chamberDirac (timeHom τ e') γ w ρ M u * (slabTwist ev)ᵀ) =
      blockMatrix (pairBlocks
        (fun i ↦ (lowerBlock τ e' γ w ρ M u (e ((finRotate (k + 2)).symm i)))ᴴ)
        (fun i ↦ lowerBlock τ e' γ w ρ M u (e i))) +
      ∑ j, crossMatrix j (pairBlocks (fun i m ↦ (linkWeight w ρ ev m : ℂ) * linkPhase u (e i) m)
        (fun _ m ↦ (siteWeight w ρ ev m : ℂ)) j) := by
  have h := submatrix_slabTwist_mul_chamberDirac τ e' γ w ρ M u e he hγ hγγ hγ0 hev
  rw [slabTwist, diagonal_transpose, ← slabTwist, reindex_apply, Equiv.symm_symm]
  change (slabTwist ev * chamberDirac (timeHom τ e') γ w ρ M u * slabTwist ev).submatrix
    (slabEquiv τ e ∘ pairEquiv k (SlabIndex s n Y)) (slabEquiv τ e ∘ pairEquiv k (SlabIndex s n Y))
    = _
  rw [← submatrix_submatrix, h, pairedMatrix, submatrix_submatrix]
  simp

/-- **The chamber Berezin integral with half-slab insertions as a transfer trace** ([LP]
`eq:slab-trace` before the photon integral): for even insertions `Yu i`, `Yl i` of the upper and
lower half-slabs of the slab `e i`,
`∫ e^{-ψ̄ 𝒟 ψ} ∏ⱼ Yⱼ = tr ∏ᵢ (𝔑[e^{G(uᵢ)} Yuᵢ] cuᵢ 𝔑[e^{G(lᵢ)} Ylᵢ] clᵢ Pᵢ)`. -/
theorem berezin_exp_chamberDirac_mul_eq_trace (he : ∀ i, e (finRotate (k + 2) i) + τ = e i)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (Yu Yl : Fin (k + 2) → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    (hYu : ∀ i, Yu i ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)))
    (hYl : ∀ i, Yl i ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))) :
    berezin (Pi.basisFun ℂ _)
        (IsNilpotent.exp (gaussianForm (chamberDirac (timeHom τ e') γ w ρ M u)) *
          (List.ofFn fun j ↦ ExteriorAlgebra.map (halfSlabEmb τ e ev j)
            (pairBlocks Yu Yl j)).prod) =
      trace (List.ofFn fun i ↦ slabFermionMatrix (IsNilpotent.exp (gaussianForm
          ((lowerBlock τ e' γ w ρ M u (e ((finRotate (k + 2)).symm i)))ᴴ)) * Yu i) *
        fockWeight (fun m ↦ (linkWeight w ρ ev m : ℂ) * linkPhase u (e i) m) *
          (slabFermionMatrix (IsNilpotent.exp (gaussianForm
              (lowerBlock τ e' γ w ρ M u (e i))) * Yl i) *
            fockWeight (fun m ↦ (siteWeight w ρ ev m : ℂ)) *
            (if i = Fin.last (k + 1) then fockParity else 1))).prod := by
  set S := slabTwist (T := T) (Y := Y) (n := n) ev
  set D := chamberDirac (timeHom τ e') γ w ρ M u
  set E := slabBlockEquiv (Y := Y) (n := n) τ s e
  have hnil : ∀ A : Matrix (((T × Y) × SignedPerm (Fin (n + 1))) × s)
      (((T × Y) × SignedPerm (Fin (n + 1))) × s) ℂ, IsNilpotent (gaussianForm A) := fun A ↦
    isNilpotent_of_mem_exteriorPower (Pi.basisFun ℂ _) two_ne_zero
      (gaussianForm_mem_exteriorPower A)
  have hdet : S.det * S.det = 1 := by
    rw [← det_mul, slabTwist_mul_self hev, det_one]
  -- the twist
  have hS : ∀ (j : Fin (2 * k + 2 + 2)) (y : ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)),
      ExteriorAlgebra.map (pairMap S S)
      (ExteriorAlgebra.map (halfSlabEmb (Y := Y) (n := n) τ e ev j) y) =
      ExteriorAlgebra.map ((relabel E).toLinearMap ∘ₗ blockEmb j) y := fun j y ↦ by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, halfSlabEmb, ← LinearMap.comp_assoc,
      pairMap_slabTwist_comp_self hev, LinearMap.id_comp]
  -- the relabeling
  have hR : ∀ (j : Fin (2 * k + 2 + 2)) (y : ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)),
      ExteriorAlgebra.map (relabel E.symm).toLinearMap
      (ExteriorAlgebra.map ((relabel E).toLinearMap ∘ₗ blockEmb j) y) =
        ExteriorAlgebra.map (blockEmb j) y := fun j y ↦ by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    congr 2
    refine LinearMap.ext fun x ↦ ?_
    exact relabel_symm_apply_relabel (R := ℂ) E (blockEmb j x)
  have h1 : berezin (Pi.basisFun ℂ _) (ExteriorAlgebra.map (pairMap S S)
      (IsNilpotent.exp (gaussianForm D) * (List.ofFn fun j ↦ ExteriorAlgebra.map
        (halfSlabEmb (Y := Y) (n := n) τ e ev j) (pairBlocks Yu Yl j)).prod)) =
      berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm D) * (List.ofFn fun j ↦
        ExteriorAlgebra.map (halfSlabEmb (Y := Y) (n := n) τ e ev j)
          (pairBlocks Yu Yl j)).prod) := by
    convert berezin_map_pairMap S S _ using 1
    convert (one_mul _).symm using 2
    all_goals convert hdet
  rw [← h1, map_mul,
    IsNilpotent.map_exp (hnil D), map_pairMap_gaussianForm, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, hS]
  rw [← berezin_map_relabel E.symm, map_mul,
    IsNilpotent.map_exp (hnil (S * D * Sᵀ)), map_relabel_gaussianForm, map_list_prod,
    List.map_ofFn]
  simp only [Function.comp_def, hR]
  rw [reindex_slabTwist_mul_chamberDirac τ e' e w ρ M u he hγ hγγ hγ0 hev]
  exact berezin_exp_pairBlocks_mul _ _ _ _ Yu Yl hYu hYl

end Transport

/-! ### Thick slabs -/

section Thick

variable {γ : Fin (n + 1) → Matrix s s ℂ} {ev : s → ℝ} (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (u : CubicalCell (T × Y) (Fin (n + 1)) 1 → Circle) {K H : ℕ}

variable (ev) in
/-- **The embedding of the generators of the thick slab `J`** (`H + 1` consecutive half-slabs
of `2k + 4 = (K + 1)(H + 1)`) into the chamber generators: the block embedding, the relabeling to
half-slabs, the relabeling along `slabBlockEquiv` and the twist by `γ₀`. -/
noncomputable def thickSlabEmb (hk : 2 * k + 2 + 2 = (K + 1) * (H + 1)) (J : Fin (K + 1)) :
    ((Fin (H + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      ((((T × Y) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
  pairMap (slabTwist ev) (slabTwist ev) ∘ₗ ((relabel (slabBlockEquiv τ s e)).toLinearMap ∘ₗ
    ((relabel (thickEquiv (SlabIndex s n Y) hk)).toLinearMap ∘ₗ blockEmb J))

/-- **The chamber Berezin integral with insertions in thick slabs as a transfer trace** ([LP]
`eq:slab-trace` before the photon integral, slabs of several steps): grouping the `2k + 4`
half-slabs into `K + 2` thick slabs of `H + 1` half-slabs, for even insertions `X_J` of the thick
slabs, `∫ e^{-ψ̄ 𝒟 ψ} ∏_J X_J = tr ∏_J (𝔗[e^{G(C_J)} X_J] c_J P_J)`: the thick slab fermion
matrices of the chain matrices `C_J` (the half-slab blocks and the crossings inside the thick
slab), the weights of the crossing below each thick slab, and the closing parity. -/
theorem berezin_exp_chamberDirac_mul_thick_eq_trace (hk : 2 * k + 2 + 2 = (K + 2) * (H + 1))
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (X : Fin (K + 2) → ExteriorAlgebra ℂ ((Fin (H + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ))
    (hX : ∀ J, X J ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ ((Fin (H + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ))) :
    berezin (Pi.basisFun ℂ _)
        (IsNilpotent.exp (gaussianForm (chamberDirac (timeHom τ e') γ w ρ M u)) *
          (List.ofFn fun J ↦ ExteriorAlgebra.map (thickSlabEmb τ e ev hk J) (X J)).prod) =
      trace (List.ofFn fun J ↦ thickSlabMatrix (IsNilpotent.exp (gaussianForm (chainMatrix
          (fun b ↦ pairBlocks
            (fun i ↦ (lowerBlock τ e' γ w ρ M u (e ((finRotate (k + 2)).symm i)))ᴴ)
            (fun i ↦ lowerBlock τ e' γ w ρ M u (e i)) (thickCut hk J b))
          (fun b ↦ pairBlocks (fun i m ↦ (linkWeight w ρ ev m : ℂ) * linkPhase u (e i) m)
            (fun _ m ↦ (siteWeight w ρ ev m : ℂ)) (thickCut hk J b)))) * X J) *
        fockWeight (pairBlocks (fun i m ↦ (linkWeight w ρ ev m : ℂ) * linkPhase u (e i) m)
          (fun _ m ↦ (siteWeight w ρ ev m : ℂ)) (thickCut hk J (Fin.last H))) *
        (if J = Fin.last (K + 1) then fockParity else 1)).prod := by
  set S := slabTwist (T := T) (Y := Y) (n := n) ev
  set D := chamberDirac (timeHom τ e') γ w ρ M u
  set E := slabBlockEquiv (Y := Y) (n := n) τ s e
  set Th := thickEquiv (SlabIndex s n Y) hk
  have hnil : ∀ A : Matrix (((T × Y) × SignedPerm (Fin (n + 1))) × s)
      (((T × Y) × SignedPerm (Fin (n + 1))) × s) ℂ, IsNilpotent (gaussianForm A) := fun A ↦
    isNilpotent_of_mem_exteriorPower (Pi.basisFun ℂ _) two_ne_zero
      (gaussianForm_mem_exteriorPower A)
  have hdet : S.det * S.det = 1 := by
    rw [← det_mul, slabTwist_mul_self hev, det_one]
  -- the twist
  have hS : ∀ (J : Fin (K + 2))
      (y : ExteriorAlgebra ℂ ((Fin (H + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ)),
      ExteriorAlgebra.map (pairMap S S)
      (ExteriorAlgebra.map (thickSlabEmb (Y := Y) (n := n) τ e ev hk J) y) =
      ExteriorAlgebra.map ((relabel E).toLinearMap ∘ₗ ((relabel Th).toLinearMap ∘ₗ blockEmb J))
        y := fun J y ↦ by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, thickSlabEmb, ← LinearMap.comp_assoc,
      pairMap_slabTwist_comp_self hev, LinearMap.id_comp]
  -- the relabeling
  have hR : ∀ (J : Fin (K + 2))
      (y : ExteriorAlgebra ℂ ((Fin (H + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ)),
      ExteriorAlgebra.map (relabel E.symm).toLinearMap
      (ExteriorAlgebra.map ((relabel E).toLinearMap ∘ₗ ((relabel Th).toLinearMap ∘ₗ blockEmb J))
        y) = ExteriorAlgebra.map (relabel Th).toLinearMap (ExteriorAlgebra.map (blockEmb J) y) :=
      fun J y ↦ by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map]
    congr 2
    refine LinearMap.ext fun x ↦ ?_
    exact relabel_symm_apply_relabel (R := ℂ) E (relabel Th (blockEmb J x))
  have h1 : berezin (Pi.basisFun ℂ _) (ExteriorAlgebra.map (pairMap S S)
      (IsNilpotent.exp (gaussianForm D) * (List.ofFn fun J ↦ ExteriorAlgebra.map
        (thickSlabEmb (Y := Y) (n := n) τ e ev hk J) (X J)).prod)) =
      berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm D) * (List.ofFn fun J ↦
        ExteriorAlgebra.map (thickSlabEmb (Y := Y) (n := n) τ e ev hk J) (X J)).prod) := by
    convert berezin_map_pairMap S S _ using 1
    convert (one_mul _).symm using 2
    all_goals convert hdet
  have hP : (List.ofFn fun J ↦ ExteriorAlgebra.map (relabel Th).toLinearMap
      (ExteriorAlgebra.map (blockEmb J) (X J))).prod = ExteriorAlgebra.map (relabel Th).toLinearMap
        (List.ofFn fun J ↦ ExteriorAlgebra.map (blockEmb J) (X J)).prod := by
    rw [map_list_prod, List.map_ofFn]
    rfl
  rw [← h1, map_mul,
    IsNilpotent.map_exp (hnil D), map_pairMap_gaussianForm, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, hS]
  rw [← berezin_map_relabel E.symm, map_mul,
    IsNilpotent.map_exp (hnil (S * D * Sᵀ)), map_relabel_gaussianForm, map_list_prod,
    List.map_ofFn]
  simp only [Function.comp_def, hR]
  rw [hP, reindex_slabTwist_mul_chamberDirac τ e' e w ρ M u he hγ hγγ hγ0 hev]
  exact berezin_exp_blockMatrix_add_crossMatrix_mul_thick_eq_trace hk _ _ X hX

end Thick


end AffineSignedPerm
