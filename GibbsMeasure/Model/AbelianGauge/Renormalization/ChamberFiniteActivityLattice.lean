/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationFieldSymmetry
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberMassCounterterm
public import GibbsMeasure.Model.ChamberDirac.LatticeCovariance
public import GibbsMeasure.Model.ChamberDirac.BoundaryCharacter
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityGauge

/-!
# The lattice substitution of the first-localization generators and the local terms

The old-generator part of the lattice symmetry of the localized fluctuation activity `F(Y)`
([NL1, prop:rgnl-symmetries, eq:rgnl-lattice-symmetry], QED3.tex 31a47c5 l.12249–12260; codex
rs74 §6, (12)): RN1's substitution `a_g` on the generators of NLM1's first localization (the unit
legs `Ψ(b, β)` and the chamber legs), and the covariance of the local terms
`I(X) = 𝓔^r(X) - [|X| = 1] m ⟨ψ̄, ψ⟩_X` under the step group `𝔾_k^L` (the premise `hI` of
`finiteActivity_finsetCongr` at the chamber data).

* `firstLegAct`, `firstGenAct`, `firstLatticeSubst`: the unit legs move by a permutation `ρ` of
  the unit sites with signs `ε_u`, the chamber legs by `legAct g` with signs `ε`, the spins by the
  spin matrices (`legSpinSubst firstLegChart 1 M`).
* `firstLatticeSubst_comp_extendByZero_inr`, `funLeft_comp_firstLatticeSubst`: on the chamber legs
  it is `chamberLatticeSubst g ε M` (the extension by zero and the restriction intertwine them).
* `firstLatticeSubst_ordinaryGen`, `firstLatticeSubst_row`: the site–spin form on the ordinary
  generators and their rows (the premises `ha`, `hab`, `hrow`, `hrowb` of
  `IsLatticeCovariant.remainderFamily`).
* `IsLatticeCovariant.map_of_comp`: the covariance passes along an intertwining map.
* `IsLatticeCovariant.localInteraction`: a contragredient site–spin substitution (`M₁ᵀ M₀ = 1`,
  `ε₁ ε₀ = 1`) keeps the covariance of the local terms (`map_diagBilin_siteSpin`).
* `pullback_connectionAct`: the oriented cochain pullback along the lattice isometry of `g`
  (`toLatticeIsometry`) undoes RN1's action `connectionAct g` on the bond fields, so FBM1's
  covariances at `φ_g* A` (the nested phases, the block maps, the chamber Dirac matrix of
  `Model/ChamberDirac/LatticeCovariance`) apply at `A = g B`.
* `connectionAct_eq_pullbackEquiv_symm`, `connectionAct_mul`, `connectionAct_one`,
  `connectionPairAct_inv_apply`: `connectionAct` is a group action (through the pullbacks);
  `AffineSignedPerm.blockSymm_inv`, `connectionPairAct_blockSymm_mem_connectionDomain_of_mul_eq`,
  `mem_connectionDomain_of_connectionPairAct_blockSymm_mem`: the block symmetries preserve the
  connection domain and its complement.
* `IsLatticeCovariant.univ_of_eq_add`: a covariance on an invariant domain of `E + c`, `E` an
  extension by zero, holds on all connection pairs.
* `isLatticeCovariant_extendByZero_of_mem_chamberActivitySpace`,
  `isLatticeCovariant_remainderFamily_of_mem_chamberActivitySpace`,
  `isLatticeCovariant_univ_remainderFamily_of_mem_chamberActivitySpace`: for `𝓔 ∈ K_k^{x,ℂ}` the
  extension to the first-localization generators and its normalized remainder `𝓔^r` are covariant
  under the step group, `𝓔^r` on all connection pairs (the input of `G₂` at shifted connections).
* `ExteriorAlgebra.transpose_mul_substRows_of_iff`,
  `ExteriorAlgebra.pairMap_substRows_comp_pairMap`: a pair substitution `pairMap P Q` moving the
  substituted labels `U` onto `U'` intertwines the row substitutions when the rows do
  (`T Pᵀ = Pᵀ T'` on `U`) — the generator form of the premise `hsub` of
  `finiteActivity_finsetCongr` for `sub_{Y,B}` (`localSubstitutionMap` is such a `pairMap`).
* The reconstruction rows at lifted sites (codex rs74 §6 (13), the periodic covariance under a
  lattice map `φ` with linear part `R`, block relabelling `g_B`, `Φ = chamberEquiv φ R` and an even
  spin intertwiner `S S' = 1`): `submatrix_bondDifferenceC_chamberEquiv`,
  `submatrix_prodCongr_bondDifferenceC`, `submatrix_prodCongr_hoppingMatrix_id`,
  `submatrix_prodCongr_outDiag`, `blockAverageUnits_mul_one_kronecker`, `outDiag_mul_one_kronecker`,
  `submatrix_reconstructionForm`, and **`submatrix_reconstructionInC`**,
  **`submatrix_reconstructionOutC`**: `T_{Y'}^{(i)}(z', ψ')(g_B ·, Φ ·) = (1 ⊗ S) T_Y^{(i)}(z, ψ)
  (1 ⊗ S')`; `submatrix_barRow`: the barred rows `C⁻¹ T C` transform by `C⁻¹ S C`, `C⁻¹ S' C`.
* `blockSymm_rowData`, `submatrix_reconstructionInC_blockSymm`,
  `submatrix_reconstructionOutC_blockSymm`: the instance at the block symmetries
  `g = blockSymm (L^k) r a` of the fine torus (odd `L`), `g_B = blockSymm 1 r a`, `A = φ_g* A'`
  (FBM1's `expPhaseC_nestedPhaseMap_pullback_blockSymm`, `bondPhaseC_expLinkC_pullback`,
  `torusCoarse_blockSymm_smul`); with `pullback_connectionAct`, `A' = g A` is RN1's moved
  connection.
* `exists_chargeConj_mul_mul_transpose_eq_of_mem_chamberSpinGroup`,
  `exists_chargeConj_conj_eq_of_mem_chamberSpinGroup` (with `transpose_chamberGamma`,
  `chargeConj_mul_chamberGamma_mul_transpose`, `conj_eq_smul_transpose_of_conj_mul_transpose_eq`):
  for RN1's `𝖢 = i γ₂` and `S` in the spin group, `𝖢⁻¹ S 𝖢 = ε (S⁻¹)ᵀ`, `𝖢⁻¹ S⁻¹ 𝖢 = ε Sᵀ` for a
  sign `ε`, so the barred rows transform by the spin matrices `(S⁻¹)ᵀ`, `Sᵀ` of `a_g` on the barred
  generators.

These row covariances are sign-free. QED3's fermions are antiperiodic (QED3.tex 31a47c5 l.948–949;
the rows map antiperiodic fields to antiperiodic coarse fields, l.9056–9058): the rows are read at
the total fermion connection `A + A_χ`, `A_χ = seam α` the flat seam connection of W111
(DEF-W111-CHAR), at the antiperiodic character `e^{i q α {ν}} = -1`:

* `latticeFermionSign_add_single_mul`, `expLinkC_seam_linkEquiv_torusCast`: on the cover, the seam
  link factor of the link `w → w + e_d` is `sgn(w + e_d) sgn(w)`;
* `expLinkC_pullback_seam_linkEquiv` (the seam pullback identity, link form): for every affine
  signed permutation `g`,
  `e^{i q φ_g* A_χ}(x → x + e_ν) = ε_g(x) ε_g(x + e_ν) e^{i q A_χ}(x → x + e_ν)`,
  `ε_g = latticeSymmetrySign`; on the cover `φ_g* A_χ - A_χ = ∇(Ω ∘ g - Ω)`, `e^{i q Ω} = sgn`;
* `bondPhaseC_mul_of_linkEquiv`: the `ℂˣ` link gauges on the bond phases;
* `latticeSymmetrySign_blockSymm`: for an odd side `ℓ` the signs of `g = blockSymm ℓ r a` are
  constant on the blocks, the signs of `g_B = blockSymm 1 r a`;
* `nestedPhase_add_seam_eq`, `nestedPhase_add_pullback_seam_eq`: FBM1's averaging phases see neither
  `A_χ` nor `φ_g* A_χ`;
* `reconstructionInC_add_pullback_seam`, `reconstructionOutC_add_pullback_seam`: the rows at
  `A + φ_g* A_χ` are the rows at `A + A_χ` between `diag(ε_{g_B})` and `diag(ε_g)` (the `±1`-gauge
  covariance of the complex rows, `reconstructionInC_gauge`);
* **`submatrix_reconstructionInC_blockSymm_add_seam`**,
  **`submatrix_reconstructionOutC_blockSymm_add_seam`** (rs74 §6 (d3′)):
  `T_{Y'}(A' + A_χ)(g_B ·, Φ ·) = diag(ε_{g_B}) (1 ⊗ S) T_Y(A + A_χ) (1 ⊗ S') diag(ε_g)` for
  `A = φ_g* A'`: the generator identity behind `hsub` at the source signs;
* `mul_mul_mul_mul_eq_of_commute`: the sign diagonals pass the spin intertwiners.

* `isLatticeCovariant_localInteraction_of_mem_chamberActivitySpace`: for `𝓔 ∈ K_k^{x,ℂ}` and an
  element `(S, a')` of the step group (odd `L`, odd `n M`, `2 (L + 2) ≤ L N_c`), the local terms
  of the normalized remainder (small polymers, antiperiodic extraction signs) of the extension of
  `𝓔` to the first-localization generators are covariant on the connection domain, for any action
  on the unit legs; `firstLatticeSubst_localInteraction_zero`: the mass term `y` of `G₃` is
  covariant.

## References

* [NL1] *Nonlinear renormalization step* (QED3.tex at 31a47c5), prop:rgnl-symmetries,
  eq:rgnl-local-terms (l.12414–12421).
* [RN1] *Relevant extraction and contraction of local interactions*, §2.2 (the lattice
  symmetries `(S, a)` and `a_g`).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace ExteriorAlgebra

open Matrix

section MovedSubstitution

variable {R κ κ' : Type*} [CommRing R] [DecidableEq κ] [Fintype κ] [DecidableEq κ'] [Fintype κ']

/-- **A substitution of rows conjugated by a matrix moving the substituted labels** (the case
`κ' = κ`, `U' = U` is `transpose_mul_substRows` of ChamberChargeConjugation; the labels may move
to another index type `κ'`): if `G` maps `U` onto `U'` and
the complement of `U` onto the complement of `U'` (`G j l ≠ 0 → (j ∈ U ↔ l ∈ U')`) and
`T G = G T'` on the rows of `U`, then `Gᵀ substRows U T = substRows U' T' Gᵀ`. -/
theorem transpose_mul_substRows_of_iff {G : Matrix κ κ' R} {U : Finset κ} {U' : Finset κ'}
    {T : Matrix κ κ R} {T' : Matrix κ' κ' R} (hU : ∀ j l, G j l ≠ 0 → (j ∈ U ↔ l ∈ U'))
    (hT : ∀ j ∈ U, ∀ k, (T * G) j k = (G * T') j k) :
    Gᵀ * substRows U T = substRows U' T' * Gᵀ := by
  ext k j
  simp only [Matrix.mul_apply, transpose_apply, substRows, of_apply]
  by_cases hj : j ∈ U
  · simp only [hj, ite_true]
    rw [show ∑ l, G l k * T j l = (T * G) j k by
      simp only [Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, hT j hj k,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : G j l = 0
    · simp [hl]
    · rw [ite_eq_left_iff.2 fun h ↦ absurd ((hU j l hl).1 hj) h, mul_comm]
  · simp only [hj, ite_false, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [Fintype.sum_eq_single k fun l hl ↦ ?_]
    · by_cases h : G j k = 0
      · simp [h]
      · simp [show k ∉ U' from fun hk ↦ hj ((hU j k h).2 hk)]
    · by_cases h : G j l = 0
      · simp [h]
      · simp only [show l ∉ U' from fun hl' ↦ hj ((hU j l h).2 hl'), ite_false,
          ite_mul, one_mul, zero_mul]
        exact ite_eq_right_iff.2 fun e ↦ absurd e.symm hl

variable [LinearOrder κ] [LinearOrder κ']

/-- **A pair substitution intertwines two row substitutions** (the generator form of the
premise `hsub` of `finiteActivity_finsetCongr`; `P`, `Q` may change the index type, as
`pairMap` does): if `P` (resp. `Q`) maps the substituted labels
`U` onto `U'` and their complement onto the complement of `U'`, and the rows satisfy
`T Pᵀ = Pᵀ T'`, `T̄ Qᵀ = Qᵀ T̄'` on `U`, then
`pairMap (substRows U' T') (substRows U' T̄') ∘ pairMap P Q =
pairMap P Q ∘ pairMap (substRows U T) (substRows U T̄)`. -/
theorem pairMap_substRows_comp_pairMap {P Q : Matrix κ' κ R} {U : Finset κ} {U' : Finset κ'}
    {T Tb : Matrix κ κ R} {T' Tb' : Matrix κ' κ' R} (hP : ∀ j l, P l j ≠ 0 → (j ∈ U ↔ l ∈ U'))
    (hQ : ∀ j l, Q l j ≠ 0 → (j ∈ U ↔ l ∈ U'))
    (hT : ∀ j ∈ U, ∀ k, (T * Pᵀ) j k = (Pᵀ * T') j k)
    (hTb : ∀ j ∈ U, ∀ k, (Tb * Qᵀ) j k = (Qᵀ * Tb') j k) :
    pairMap (substRows U' T') (substRows U' Tb') ∘ₗ pairMap P Q =
      pairMap P Q ∘ₗ pairMap (substRows U T) (substRows U Tb) := by
  have h1 := transpose_mul_substRows_of_iff (G := Pᵀ) (fun j l h ↦ hP j l h) hT
  have h2 := transpose_mul_substRows_of_iff (G := Qᵀ) (fun j l h ↦ hQ j l h) hTb
  rw [transpose_transpose] at h1 h2
  rw [pairMap_comp_pairMap, pairMap_comp_pairMap, h1, h2]

end MovedSubstitution

end ExteriorAlgebra

namespace AffineSignedPerm

open Matrix
open scoped Kronecker

/-! ### The reconstruction rows at lifted sites -/

section RowCovariance

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] {s : Type*} [DecidableEq s]
  {p : (Fin (n + 1) → ℤ) →+ X} {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}

omit [DecidableEq s] in
/-- The blocks of a hopping matrix: the `(x, y)` block is `B x` if `N x = y`, else `0`. -/
theorem submatrix_hoppingMatrix_prodMk {V : Type*} [DecidableEq V] (N : V → V)
    (B : V → Matrix s s ℂ) (x y : V) :
    (hoppingMatrix N B).submatrix (Prod.mk x) (Prod.mk y) = if N x = y then B x else 0 := by
  ext α β
  rw [submatrix_apply, hoppingMatrix_apply]
  split_ifs <;> rfl

/-- **The blocks of a difference of the chamber stencil at lifted sites**: if the bond phases of
`z'` at the lifted sites `chamberMap φ R x` are those of `z` at `x` and
`w(R r, i) = S w(r, i) S'`, the `(Φ a, Φ b)` block of `Δᵢ(z')`, `Φ = chamberEquiv φ R`, is
`S Δᵢ(z)_{(a, b)} S'`. -/
theorem submatrix_bondDifferenceC_chamberEquiv [Fintype s] {φ : X ≃ X}
    {R : SignedPerm (Fin (n + 1))} (hφ : ∀ x v, φ (x + p v) = φ x + p (R • v))
    {z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ x i, bondPhaseC p z' (chamberMap φ R x) i = bondPhaseC p z x i)
    {S S' : Matrix s s ℂ} {i : Fin (n + 2)}
    (hB : ∀ r, bondHopping γ w ρ (R * r) i = S * bondHopping γ w ρ r i * S')
    (a b : X × SignedPerm (Fin (n + 1))) :
    (bondDifferenceC p γ w ρ z' i).submatrix (Prod.mk (chamberEquiv φ R a))
        (Prod.mk (chamberEquiv φ R b)) =
      S * (bondDifferenceC p γ w ρ z i).submatrix (Prod.mk a) (Prod.mk b) * S' := by
  have hN : chamberNeighbor p (chamberEquiv φ R a) i = chamberEquiv φ R b ↔
      chamberNeighbor p a i = b := by
    rw [chamberEquiv_apply, chamberNeighbor_chamberMap hφ, ← chamberEquiv_apply,
      (chamberEquiv φ R).injective.eq_iff]
  have h2 : (chamberEquiv φ R a).2 = R * a.2 := rfl
  simp only [bondDifferenceC, submatrix_sub, Pi.sub_apply, submatrix_hoppingMatrix_prodMk, id,
    (chamberEquiv φ R).injective.eq_iff, hN]
  rw [h2, hB, chamberEquiv_apply, hz, Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp

/-- **Covariance of a difference of the chamber stencil under a lattice map**: with
`Φ = chamberEquiv φ R`, `Δᵢ(z')(Φ ·, Φ ·) = (1 ⊗ S) Δᵢ(z) (1 ⊗ S')`. -/
theorem submatrix_prodCongr_bondDifferenceC [Fintype X] [Fintype s] {φ : X ≃ X}
    {R : SignedPerm (Fin (n + 1))} (hφ : ∀ x v, φ (x + p v) = φ x + p (R • v))
    {z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ x i, bondPhaseC p z' (chamberMap φ R x) i = bondPhaseC p z x i)
    {S S' : Matrix s s ℂ} {i : Fin (n + 2)}
    (hB : ∀ r, bondHopping γ w ρ (R * r) i = S * bondHopping γ w ρ r i * S') :
    (bondDifferenceC p γ w ρ z' i).submatrix ((chamberEquiv φ R).prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) *
        bondDifferenceC p γ w ρ z i *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') := by
  ext a b
  rw [one_kronecker_mul_mul_one_kronecker_apply,
    ← submatrix_bondDifferenceC_chamberEquiv hφ hz hB]
  rfl

omit [AddCommGroup X] in
/-- **Covariance of the hopping blocks of one bond type**: with `Φ = chamberEquiv φ R`,
`H(Φ ·, Φ ·) = (1 ⊗ S) H (1 ⊗ S')` for `H = hoppingMatrix id (w(·, i))`. -/
theorem submatrix_prodCongr_hoppingMatrix_id [Fintype X] [Fintype s] {φ : X ≃ X}
    {R : SignedPerm (Fin (n + 1))} {S S' : Matrix s s ℂ} {i : Fin (n + 2)}
    (hB : ∀ r, bondHopping γ w ρ (R * r) i = S * bondHopping γ w ρ r i * S') :
    (hoppingMatrix id fun x : X × SignedPerm (Fin (n + 1)) ↦ bondHopping γ w ρ x.2 i).submatrix
        ((chamberEquiv φ R).prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) *
        (hoppingMatrix id fun x : X × SignedPerm (Fin (n + 1)) ↦ bondHopping γ w ρ x.2 i) *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') := by
  ext a b
  rw [one_kronecker_mul_mul_one_kronecker_apply, submatrix_hoppingMatrix_prodMk]
  simp only [submatrix_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    hoppingMatrix_apply, id, (chamberEquiv φ R).injective.eq_iff]
  split_ifs
  · rw [show (chamberEquiv φ R a.1).2 = R * a.1.2 from rfl, hB]
  · simp

/-- **The leaving sites at lifted sites**: if `φ` maps `Y` onto `Y'` (`φ x ∈ Y' ↔ x ∈ Y`), the
diagonal of the sites whose bond of the last type leaves `Y'` reads, at `Φ = chamberEquiv φ R`,
the diagonal of `Y`. -/
theorem submatrix_prodCongr_outDiag {φ : X ≃ X}
    {R : SignedPerm (Fin (n + 1))} (hφ : ∀ x v, φ (x + p v) = φ x + p (R • v)) {Y Y' : Set X}
    [DecidablePred (· ∈ Y)] [DecidablePred (· ∈ Y')] (hY : ∀ x, φ x ∈ Y' ↔ x ∈ Y) :
    (outDiag (s := s) p Y').submatrix ((chamberEquiv φ R).prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) = outDiag p Y := by
  rw [outDiag, outDiag, submatrix_diagonal_equiv]
  congr 1
  funext v
  simp only [Function.comp_apply, Equiv.prodCongr_apply, Prod.map, chamberEquiv_apply]
  rw [chamberNeighbor_chamberMap hφ]
  simp only [chamberMap, hY]

/-- A diagonal matrix constant in the spin commutes with `1 ⊗ S`. -/
theorem diagonal_mul_one_kronecker {V : Type*} [Fintype V] [DecidableEq V] [Fintype s]
    {d : V × s → ℂ} (hd : ∀ v α β, d (v, α) = d (v, β)) (S : Matrix s s ℂ) :
    diagonal d * ((1 : Matrix V V ℂ) ⊗ₖ S) = ((1 : Matrix V V ℂ) ⊗ₖ S) * diagonal d := by
  ext a b
  rw [diagonal_mul, mul_diagonal, kroneckerMap_apply, Matrix.one_apply]
  split_ifs with h
  · obtain ⟨v, α⟩ := a
    obtain ⟨u, β⟩ := b
    simp only at h
    subst h
    rw [hd v α β, mul_comm]
  · simp

/-- **The block average commutes with the spin matrices**: `𝒬 (1 ⊗ S) = (1 ⊗ S) 𝒬`. -/
theorem blockAverageUnits_mul_one_kronecker {V B : Type*} [Fintype V] [DecidableEq V]
    [Fintype B] [DecidableEq B] [Fintype s] (β : V → B) (ψ : V → ℂˣ) (S : Matrix s s ℂ) :
    blockAverageUnits (s := s) β ψ * ((1 : Matrix V V ℂ) ⊗ₖ S) =
      ((1 : Matrix B B ℂ) ⊗ₖ S) * blockAverageUnits β ψ := by
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    blockAverageUnits_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  obtain ⟨e, α⟩ := a
  obtain ⟨v, δ⟩ := b
  simp only [ite_and]
  rw [Fintype.sum_eq_single v fun x hx ↦ by simp [hx],
    Fintype.sum_eq_single α fun x hx ↦ by simp [hx],
    Fintype.sum_eq_single (β v) fun x hx ↦ by simp [Ne.symm hx],
    Fintype.sum_eq_single δ fun x hx ↦ by simp [Ne.symm hx]]
  by_cases h : β v = e
  · subst h
    simp only [ite_true]
    ring
  · simp [h, Ne.symm h]

/-- `outDiag` commutes with `1 ⊗ S`. -/
theorem outDiag_mul_one_kronecker [Fintype X] [Fintype s] (Y : Set X) [DecidablePred (· ∈ Y)]
    (S : Matrix s s ℂ) :
    outDiag (s := s) p Y *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) *
        outDiag p Y :=
  diagonal_mul_one_kronecker (fun _ _ _ ↦ rfl) S

/-- **The reconstruction operator form under a relabelling**: if `D'(e ·, e ·) = U D U'`,
`D_l'(e ·, e ·) = U D_l U'`, `O'(e ·, e ·) = O`, `O U = U O` and `U U' = 1`, then
`b⁻¹ (η⁻¹ (D' - O' D_l')) + c` reads `U (b⁻¹ (η⁻¹ (D - O D_l)) + c) U'` at `e`. -/
theorem submatrix_reconstructionForm {V : Type*} [Fintype V] [DecidableEq V] (e : V ≃ V)
    {D D' Dl Dl' O O' U U' : Matrix V V ℂ} (hD : D'.submatrix e e = U * D * U')
    (hDl : Dl'.submatrix e e = U * Dl * U') (hO : O'.submatrix e e = O) (hOU : O * U = U * O)
    (hUU : U * U' = 1) (b' η' c : ℂ) :
    (b' • (η' • (D' - O' * Dl')) + c • 1).submatrix e e =
      U * (b' • (η' • (D - O * Dl)) + c • 1) * U' := by
  have h : (b' • (η' • (D' - O' * Dl')) + c • (1 : Matrix V V ℂ)).submatrix e e =
      b' • (η' • (D'.submatrix e e - (O' * Dl').submatrix e e)) +
        c • (1 : Matrix V V ℂ).submatrix e e := rfl
  rw [h, hD, ← submatrix_mul_equiv _ _ _ e _, hO, hDl, submatrix_one_equiv]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_one, ← Matrix.mul_assoc, hOU, hUU]

/-- **Covariance of the first reconstruction row under a lattice map** ([RN1,
eq:rg-reconstruction-two-pieces] at a lattice symmetry; codex rs74 §6 (13)): for a lattice
bijection `φ` with linear part `R` (`φ (x + p v) = φ x + p (R v)`), a relabelling `g_B` of the
blocks with `β ∘ φ = g_B ∘ β`, sets with `φ x ∈ Y' ↔ x ∈ Y`, link fields `z'`, `z` whose bond
phases correspond at the lifted sites, phases `ψ' ∘ φ = ψ` and an even spin intertwiner
`S S' = 1`, `w(R r, i) = S w(r, i) S'`:
`T_{Y'}^{(1)}(z', ψ')(g_B ·, Φ ·) = (1 ⊗ S) T_Y^{(1)}(z, ψ) (1 ⊗ S')`, `Φ = chamberEquiv φ R`. -/
theorem submatrix_reconstructionInC [Fintype X] [Fintype s] {B : Type*} [Fintype B]
    [DecidableEq B] {β : X → B} {Y Y' : Set X} [DecidablePred (· ∈ Y)] [DecidablePred (· ∈ Y')]
    (η b μ : ℝ) {φ : X ≃ X} {R : SignedPerm (Fin (n + 1))}
    (hφ : ∀ x v, φ (x + p v) = φ x + p (R • v)) {gB : B ≃ B} (hβ : ∀ x, β (φ x) = gB (β x))
    (hY : ∀ x, φ x ∈ Y' ↔ x ∈ Y) {z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ x i, bondPhaseC p z' (chamberMap φ R x) i = bondPhaseC p z x i)
    {ψ ψ' : X → ℂˣ} (hψ : ∀ x, ψ' (φ x) = ψ x) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r i, bondHopping γ w ρ (R * r) i = S * bondHopping γ w ρ r i * S') :
    (reconstructionInC p γ w ρ β Y' η b μ z' ψ').submatrix (gB.prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) =
      ((1 : Matrix B B ℂ) ⊗ₖ S) * reconstructionInC p γ w ρ β Y η b μ z ψ *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') := by
  have hQ := submatrix_blockAverageUnits (s := s) (chamberEquiv φ R) gB
    (β := fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ hβ v.1) (fun v ↦ ψ' v.1)
  have hψ' : ((fun v : X × SignedPerm (Fin (n + 1)) ↦ ψ' v.1) ∘ chamberEquiv φ R) =
      fun v ↦ ψ v.1 := funext fun v ↦ hψ v.1
  rw [hψ'] at hQ
  have hUU : ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) *
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hS, one_kronecker_one]
  have hsum : (∑ i, bondDifferenceC p γ w ρ z' i).submatrix
      ((chamberEquiv φ R).prodCongr (Equiv.refl s))
      ((chamberEquiv φ R).prodCongr (Equiv.refl s)) =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) *
        (∑ i, bondDifferenceC p γ w ρ z i) *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    simp only [← submatrix_prodCongr_bondDifferenceC hφ hz (hB · _)]
    ext a b'
    simp only [submatrix_apply, Matrix.sum_apply]
  unfold reconstructionInC
  rw [← submatrix_mul_equiv _ _ _ ((chamberEquiv φ R).prodCongr (Equiv.refl s)) _, hQ,
    submatrix_reconstructionForm _ hsum (submatrix_prodCongr_bondDifferenceC hφ hz (hB · _))
      (submatrix_prodCongr_outDiag hφ hY) (outDiag_mul_one_kronecker Y S) hUU,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, blockAverageUnits_mul_one_kronecker]
  simp only [Matrix.mul_assoc]

/-- **Covariance of the second reconstruction row under a lattice map** (as
`submatrix_reconstructionInC`, without the link fields):
`T_{Y'}^{(2)}(ψ')(g_B ·, Φ ·) = (1 ⊗ S) T_Y^{(2)}(ψ) (1 ⊗ S')`. -/
theorem submatrix_reconstructionOutC [Fintype X] [Fintype s] {B : Type*} [Fintype B]
    [DecidableEq B] {β : X → B} {Y Y' : Set X} [DecidablePred (· ∈ Y)] [DecidablePred (· ∈ Y')]
    (η b h : ℝ) {φ : X ≃ X} {R : SignedPerm (Fin (n + 1))}
    (hφ : ∀ x v, φ (x + p v) = φ x + p (R • v)) {gB : B ≃ B} (hβ : ∀ x, β (φ x) = gB (β x))
    (hY : ∀ x, φ x ∈ Y' ↔ x ∈ Y) {ψ ψ' : X → ℂˣ} (hψ : ∀ x, ψ' (φ x) = ψ x)
    {S S' : Matrix s s ℂ}
    (hB : ∀ r, bondHopping γ w ρ (R * r) (Fin.last (n + 1)) =
      S * bondHopping γ w ρ r (Fin.last (n + 1)) * S') :
    (reconstructionOutC p γ w ρ β Y' η b h ψ').submatrix (gB.prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) =
      ((1 : Matrix B B ℂ) ⊗ₖ S) * reconstructionOutC p γ w ρ β Y η b h ψ *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') := by
  have hQ := submatrix_blockAverageUnits (s := s) (chamberEquiv φ R) gB
    (β := fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ hβ v.1) (fun v ↦ ψ' v.1)
  have hψ' : ((fun v : X × SignedPerm (Fin (n + 1)) ↦ ψ' v.1) ∘ chamberEquiv φ R) =
      fun v ↦ ψ v.1 := funext fun v ↦ hψ v.1
  rw [hψ'] at hQ
  unfold reconstructionOutC
  rw [submatrix_smul, Pi.smul_apply, Pi.smul_apply,
    ← submatrix_mul_equiv _ _ _ ((chamberEquiv φ R).prodCongr (Equiv.refl s)) _,
    ← submatrix_mul_equiv _ _ _ ((chamberEquiv φ R).prodCongr (Equiv.refl s)) _, hQ,
    submatrix_prodCongr_outDiag hφ hY, submatrix_prodCongr_hoppingMatrix_id hB,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (outDiag p Y),
    outDiag_mul_one_kronecker Y S, ← Matrix.mul_assoc, blockAverageUnits_mul_one_kronecker]
  simp only [Matrix.mul_assoc]

omit [DecidableEq s] in
/-- `1 ⊗ J` is unchanged by a relabelling `e × id` on both sides. -/
theorem submatrix_prodCongr_refl_one_kronecker {W : Type*} [DecidableEq W] (e : W ≃ W)
    (J : Matrix s s ℂ) :
    ((1 : Matrix W W ℂ) ⊗ₖ J).submatrix (e.prodCongr (Equiv.refl s))
        (e.prodCongr (Equiv.refl s)) = (1 : Matrix W W ℂ) ⊗ₖ J := by
  rw [show (e.prodCongr (Equiv.refl s) : _ → _) = Prod.map e id from rfl,
    ← kroneckerMap_submatrix_submatrix, submatrix_one_equiv, submatrix_id_id]

omit [AddCommGroup X] in
/-- **Covariance of the barred rows** `C⁻¹ T C` ([RN1, thm:reconstruction (i)]): if
`T'(g_B ·, Φ ·) = (1 ⊗ S) T (1 ⊗ S')` and `C C' = 1`, the barred rows satisfy
`T̄'(g_B ·, Φ ·) = (1 ⊗ C' S C) T̄ (1 ⊗ C' S' C)`. -/
theorem submatrix_barRow [Fintype X] [Fintype s] {B : Type*} [Fintype B] [DecidableEq B]
    {C C' : Matrix s s ℂ} (hCC : C * C' = 1) {gB : B ≃ B} {φ : X ≃ X}
    {R : SignedPerm (Fin (n + 1))} {S S' : Matrix s s ℂ}
    {T T' : Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hT : T'.submatrix (gB.prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) =
      ((1 : Matrix B B ℂ) ⊗ₖ S) * T *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S')) :
    (barRow C C' T').submatrix (gB.prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) =
      ((1 : Matrix B B ℂ) ⊗ₖ (C' * S * C)) * barRow C C' T *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
          (C' * S' * C)) := by
  have hL : ((1 : Matrix B B ℂ) ⊗ₖ (C' * (S * C))) * ((1 : Matrix B B ℂ) ⊗ₖ C') =
      ((1 : Matrix B B ℂ) ⊗ₖ C') * ((1 : Matrix B B ℂ) ⊗ₖ S) := by
    simp only [← mul_kronecker_mul, Matrix.mul_assoc, hCC, Matrix.mul_one]
  have hR : ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ C) *
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
        (C' * (S' * C))) =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ C) := by
    simp only [← mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc, hCC]
  unfold barRow
  rw [← submatrix_mul_equiv _ _ _ ((chamberEquiv φ R).prodCongr (Equiv.refl s)) _,
    ← submatrix_mul_equiv _ _ _ (gB.prodCongr (Equiv.refl s)) _,
    submatrix_prodCongr_refl_one_kronecker, submatrix_prodCongr_refl_one_kronecker, hT]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix B B ℂ) ⊗ₖ (C' * (S * C))), hL, hR]
  simp only [Matrix.mul_assoc]

end RowCovariance

/-! ### The reconstruction rows under the block symmetries of the torus -/

section RowCovarianceTorus

open LatticeGauge EuclideanSpace ZMod CubicalCochain

variable {n L k N' : ℕ} [NeZero L] [NeZero N'] {s : Type*} [DecidableEq s] [Fintype s]
  {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}

/-- **The lattice data of a block symmetry on the rows** (the premises `hφ`, `hβ`, `hz`, `hψ` of
`submatrix_reconstructionInC` at `g = blockSymm (L^k) r a` on the fine torus `(ℤ/L^k N')^{n+1}`,
odd `L`): `g` is affine with linear part `r`, moves the blocks by `blockSymm 1 r a`
(`torusCoarse_blockSymm_smul`), and for `A = φ_g* A'` the bond phases of `e^{i q A'}` at the
lifted sites and FBM1's averaging phases of `A'` at `g x` are those of `A` at `x`
(`bondPhaseC_expLinkC_pullback`, `expPhaseC_nestedPhaseMap_pullback_blockSymm`). -/
theorem blockSymm_rowData (hL : Odd L) (q : ℝ) (r : SignedPerm (Fin (n + 1)))
    (a : Fin (n + 1) → ℤ) {A A' : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ}
    (hA : pullback ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).toFun
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
      (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1 A' = A) :
    (∀ (x : Fin (n + 1) → ZMod (L ^ k * N')) (v : Fin (n + 1) → ℤ),
      MulAction.toPerm (blockSymm (L ^ k) r a) (x + torusCast (L ^ k * N') v) =
      MulAction.toPerm (blockSymm (L ^ k) r a) x + torusCast (L ^ k * N') (r • v)) ∧
    (∀ x : Fin (n + 1) → ZMod (L ^ k * N'),
      torusCoarse (L ^ k) N' (MulAction.toPerm (blockSymm (L ^ k) r a) x) =
      MulAction.toPerm (blockSymm 1 r a) (torusCoarse (L ^ k) N' x)) ∧
    (∀ (x : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)),
      bondPhaseC (torusCast (L ^ k * N')) (expLinkC q A')
      (chamberMap (MulAction.toPerm (blockSymm (L ^ k) r a)) r x) i =
        bondPhaseC (torusCast (L ^ k * N')) (expLinkC q A) x i) ∧
    ∀ x : Fin (n + 1) → ZMod (L ^ k * N'),
      nestedPhase (torusCast (L ^ k * N')) q A' (MulAction.toPerm (blockSymm (L ^ k) r a) x) =
      nestedPhase (torusCast (L ^ k * N')) q A x := by
  subst hA
  have hR := signedPerm_toLatticeIsometry (blockSymm (L ^ k) r a)
    (torusCast_single (L ^ k * N'))
  rw [blockSymm_right] at hR
  refine ⟨fun x v ↦ ?_, fun x ↦ torusCoarse_blockSymm_smul hL.pow r a x, fun x i ↦ ?_,
    fun x ↦ ?_⟩
  · have h := ((blockSymm (L ^ k) r a).toLatticeIsometry
      (torusCast_single (L ^ k * N'))).toFun_add x v
    rw [hR] at h
    exact h
  · have h := bondPhaseC_expLinkC_pullback ((blockSymm (L ^ k) r a).toLatticeIsometry
      (torusCast_single (L ^ k * N'))) q A' x i
    rw [hR] at h
    exact h
  · exact (congrFun (expPhaseC_nestedPhaseMap_pullback_blockSymm hL q r a A') (x, 1)).symm

/-- **The first reconstruction row under the block symmetries** ([RN1,
eq:rg-reconstruction-two-pieces] at `g = blockSymm (L^k) r a`; codex rs74 §6 (13)): for odd `L`,
`g Y = Y'`, `A = φ_g* A'` and an even spin intertwiner of `r`,
`T_{Y'}^{(1)}(A')(g_B ·, Φ ·) = (1 ⊗ S) T_Y^{(1)}(A) (1 ⊗ S')`, `g_B = blockSymm 1 r a`,
`Φ` the chamber lift of `g`. -/
theorem submatrix_reconstructionInC_blockSymm (hL : Odd L) (q η b μ : ℝ)
    (r : SignedPerm (Fin (n + 1))) (a : Fin (n + 1) → ℤ)
    {Y Y' : Set (Fin (n + 1) → ZMod (L ^ k * N'))} [DecidablePred (· ∈ Y)]
    [DecidablePred (· ∈ Y')] (hY : ∀ x, blockSymm (L ^ k) r a • x ∈ Y' ↔ x ∈ Y)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {A A' : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ}
    (hA : pullback ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).toFun
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
      (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1 A' = A) :
    (reconstructionInC (torusCast (L ^ k * N')) γ w ρ (torusCoarse (L ^ k) N') Y' η b μ
        (expLinkC q A') (nestedPhase (torusCast (L ^ k * N')) q A')).submatrix
        ((MulAction.toPerm (blockSymm 1 r a)).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm (L ^ k) r a)) r).prodCongr (Equiv.refl s)) =
      ((1 : Matrix (Fin (n + 1) → ZMod N') (Fin (n + 1) → ZMod N') ℂ) ⊗ₖ S) *
        reconstructionInC (torusCast (L ^ k * N')) γ w ρ (torusCoarse (L ^ k) N') Y η b μ
          (expLinkC q A) (nestedPhase (torusCast (L ^ k * N')) q A) *
        ((1 : Matrix ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') := by
  obtain ⟨hφ, hβ, hz, hψ⟩ := blockSymm_rowData hL q r a hA
  exact submatrix_reconstructionInC η b μ hφ hβ hY hz hψ hS hB

/-- **The second reconstruction row under the block symmetries** (as
`submatrix_reconstructionInC_blockSymm`). -/
theorem submatrix_reconstructionOutC_blockSymm (hL : Odd L) (q η b h : ℝ)
    (r : SignedPerm (Fin (n + 1))) (a : Fin (n + 1) → ℤ)
    {Y Y' : Set (Fin (n + 1) → ZMod (L ^ k * N'))} [DecidablePred (· ∈ Y)]
    [DecidablePred (· ∈ Y')] (hY : ∀ x, blockSymm (L ^ k) r a • x ∈ Y' ↔ x ∈ Y)
    {S S' : Matrix s s ℂ}
    (hB : ∀ r', bondHopping γ w ρ (r * r') (Fin.last (n + 1)) =
      S * bondHopping γ w ρ r' (Fin.last (n + 1)) * S')
    {A A' : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ}
    (hA : pullback ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).toFun
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
      (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1 A' = A) :
    (reconstructionOutC (torusCast (L ^ k * N')) γ w ρ (torusCoarse (L ^ k) N') Y' η b h
        (nestedPhase (torusCast (L ^ k * N')) q A')).submatrix
        ((MulAction.toPerm (blockSymm 1 r a)).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm (L ^ k) r a)) r).prodCongr (Equiv.refl s)) =
      ((1 : Matrix (Fin (n + 1) → ZMod N') (Fin (n + 1) → ZMod N') ℂ) ⊗ₖ S) *
        reconstructionOutC (torusCast (L ^ k * N')) γ w ρ (torusCoarse (L ^ k) N') Y η b h
          (nestedPhase (torusCast (L ^ k * N')) q A) *
        ((1 : Matrix ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') := by
  obtain ⟨hφ, hβ, -, hψ⟩ := blockSymm_rowData hL q r a hA
  exact submatrix_reconstructionOutC η b h hφ hβ hY hψ hB

end RowCovarianceTorus

/-! ### The rows at the antiperiodic character -/

section SeamPullback

open Function Matrix CubicalCell CubicalCochain ZMod EuclideanSpace AbelianGauge.OddCover
open scoped Kronecker

variable {n K : ℕ} [NeZero K]

/-- **The antiperiodic sign steps at the seam**: `sgn(w + e_d) sgn(w) = -1` iff the link
`w → w + e_d` crosses the seam `w_d ≡ -1 (mod K)` (`seam_torusCast_eq_gradient` at `α = 1`). -/
theorem latticeFermionSign_add_single_mul (w : Fin (n + 1) → ℤ) (d : Fin (n + 1)) :
    latticeFermionSign K (w + Pi.single d 1) * latticeFermionSign K w =
      if torusCast K w d = -1 then -1 else 1 := by
  have h := seam_torusCast_eq_gradient (K := K) (fun _ ↦ (1 : ℝ)) ⟨w, d⟩
  rw [CubicalCochain.seam_linkEquiv, gradient_apply] at h
  simp only [LatticeLink.target, one_mul] at h
  have hz : (∑ μ, (w + Pi.single d 1 : Fin (n + 1) → ℤ) μ / (K : ℤ)) =
      (∑ μ, w μ / (K : ℤ)) + if torusCast K w d = -1 then 1 else 0 := by
    have hr : ((∑ μ, (w + Pi.single d 1 : Fin (n + 1) → ℤ) μ / (K : ℤ) : ℤ) : ℝ) =
        (((∑ μ, w μ / (K : ℤ)) + if torusCast K w d = -1 then 1 else 0 : ℤ) : ℝ) := by
      push_cast
      split_ifs at h ⊢ <;> linarith
    exact_mod_cast hr
  have hw := latticeFermionSign_mul_self (ι := Fin (n + 1)) K w
  unfold latticeFermionSign at hw ⊢
  rw [hz, Int.negOnePow_add]
  split_ifs
  · simp only [Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul,
      Int.cast_neg, Int.cast_one]
    linear_combination (-1 : ℂ) * hw
  · simpa only [Int.negOnePow_zero, mul_one] using hw

/-- **The seam link factor of the antiperiodic character on the cover**: for
`e^{i q α {ν}} = -1` (QED3's antiperiodic fermions, QED3.tex 31a47c5 l.948–949), the link field
`e^{i q A_χ}` of `A_χ = seam α` on the link `w → w + e_d` is `sgn(w + e_d) sgn(w)`. -/
theorem expLinkC_seam_linkEquiv_torusCast {q : ℝ} {α : Set.powersetCard (Fin (n + 1)) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1)
    (w : Fin (n + 1) → ℤ) (d : Fin (n + 1)) :
    expLinkC q (fun b ↦ ((seam (n := fun _ ↦ K) α b : ℝ) : ℂ)) (linkEquiv (torusCast K w, d)) =
      latticeFermionSign K (w + Pi.single d 1) * latticeFermionSign K w := by
  rw [latticeFermionSign_add_single_mul, expLinkC, AbelianGauge.exp_seam_linkEquiv, hχ]

/-- **The seam pullback identity of a lattice symmetry, link form** (DEF-W111-CHAR, Divergences
NLM1-8.1-M′ (m)): for an affine signed permutation `g` of the torus `(ℤ/K)^(n+1)` and the
antiperiodic character (`e^{i q α {ν}} = -1`), the pulled-back seam link field is the seam link
field gauged by the antiperiodic signs `ε_g = latticeSymmetrySign K g`:
`e^{i q φ_g* A_χ}(x → x + e_ν) = ε_g(x) ε_g(x + e_ν) e^{i q A_χ}(x → x + e_ν)`. On the cover
`φ_g* A_χ - A_χ` is the gradient of `Ω ∘ g - Ω` (`pullback_seam_linkEquiv_torusCast`), and
`e^{i q (Ω ∘ g - Ω)} = ε_g`. -/
theorem expLinkC_pullback_seam_linkEquiv (g : AffineSignedPerm (Fin (n + 1))) {q : ℝ}
    {α : Set.powersetCard (Fin (n + 1)) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1)
    (x : Fin (n + 1) → ZMod K) (ν : Fin (n + 1)) :
    expLinkC q (pullback (g.toLatticeIsometry (torusCast_single K)).toFun
        (g.toLatticeIsometry (torusCast_single K)).dirs
        (g.toLatticeIsometry (torusCast_single K)).sign
        (fun μ ↦ torusCast K (Pi.single μ 1)) 1
        (fun b ↦ ((seam (n := fun _ ↦ K) α b : ℝ) : ℂ))) (linkEquiv (x, ν)) =
      latticeSymmetrySign K g x * latticeSymmetrySign K g (x + Pi.single ν 1) *
        expLinkC q (fun b ↦ ((seam (n := fun _ ↦ K) α b : ℝ) : ℂ)) (linkEquiv (x, ν)) := by
  set x₀ := torusLift x with hx₀
  have hx : torusCast K x₀ = x := torusCast_torusLift K x
  have hgx : g • x = torusCast K (g • x₀) := by
    rw [← hx]
    exact smul_intCast g x₀
  have hp0 : latticeProj K x₀ = x := hx
  have hp1 : latticeProj K (x₀ + Pi.single ν 1) = x + Pi.single ν 1 := by
    rw [← hx]
    funext μ
    simp only [latticeProj, Pi.add_apply, torusCast_apply, Int.cast_add]
    rcases eq_or_ne μ ν with rfl | h
    · simp
    · simp [h]
  have hε0 := latticeFermionSign_smul_mul K g x₀
  have hε1 := latticeFermionSign_smul_mul K g (x₀ + Pi.single ν 1)
  rw [hp0] at hε0
  rw [hp1] at hε1
  have hgs := smul_add_single g x₀ ν
  have hc := latticeFermionSign_mul_self (ι := Fin (n + 1)) K x₀
  have hd := latticeFermionSign_mul_self (ι := Fin (n + 1)) K (x₀ + Pi.single ν 1)
  rw [expLinkC_pullback_linkEquiv, ← hε0, ← hε1, ← hx, expLinkC_seam_linkEquiv_torusCast hχ,
    toLatticeIsometry_toFun, hx, hgx]
  change expLinkC q (fun b ↦ ((seam (n := fun _ ↦ K) α b : ℝ) : ℂ))
      (linkEquiv (torusCast K (g • x₀) -
        (if g.right.left (g.right.right ν) = -1 then
          torusCast K (Pi.single (g.right.right ν) 1) else 0), g.right.right ν)) ^
        ((g.right.left (g.right.right ν) : ℤˣ) : ℤ) = _
  rcases Int.units_eq_one_or (g.right.left (g.right.right ν)) with hs | hs
  · rw [hs] at hgs ⊢
    simp only [Units.val_one, one_smul] at hgs
    rw [ite_eq_right (by decide), sub_zero, expLinkC_seam_linkEquiv_torusCast hχ, Units.val_one,
      zpow_one, hgs]
    linear_combination (-(latticeFermionSign K (g • x₀ + Pi.single (g.right.right ν) 1) *
      latticeFermionSign K (g • x₀) * latticeFermionSign K (x₀ + Pi.single ν 1) *
        latticeFermionSign K (x₀ + Pi.single ν 1))) * hc -
      (latticeFermionSign K (g • x₀ + Pi.single (g.right.right ν) 1) *
        latticeFermionSign K (g • x₀)) * hd
  · rw [hs] at hgs ⊢
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, ← sub_eq_add_neg] at hgs
    rw [ite_eq_left rfl, ← map_sub, expLinkC_seam_linkEquiv_torusCast hχ, sub_add_cancel,
      Units.val_neg, Units.val_one, _root_.zpow_neg_one, hgs]
    have hab : latticeFermionSign K (g • x₀) *
        latticeFermionSign K (g • x₀ - Pi.single (g.right.right ν) 1) *
        (latticeFermionSign K (g • x₀) *
          latticeFermionSign K (g • x₀ - Pi.single (g.right.right ν) 1)) = 1 := by
      linear_combination (latticeFermionSign K (g • x₀ - Pi.single (g.right.right ν) 1) *
        latticeFermionSign K (g • x₀ - Pi.single (g.right.right ν) 1)) *
          latticeFermionSign_mul_self (ι := Fin (n + 1)) K (g • x₀) +
        latticeFermionSign_mul_self (ι := Fin (n + 1)) K
          (g • x₀ - Pi.single (g.right.right ν) 1)
    rw [inv_eq_of_mul_eq_one_right hab]
    linear_combination (-(latticeFermionSign K (g • x₀ - Pi.single (g.right.right ν) 1) *
      latticeFermionSign K (g • x₀) * latticeFermionSign K (x₀ + Pi.single ν 1) *
        latticeFermionSign K (x₀ + Pi.single ν 1))) * hc -
      (latticeFermionSign K (g • x₀ - Pi.single (g.right.right ν) 1) *
        latticeFermionSign K (g • x₀)) * hd

/-- **The complex bond phases of a link field multiplied by a link gauge** `t(y → y + e ν) =
c(y)⁻¹ c(y + e ν)`, `c : X → ℂˣ`: `U_{z t}(x, x') = c(π x)⁻¹ U_z(x, x') c(π x')` (the `ℂˣ` form of
`bondPhaseC_mul_gaugeLinkField`; home: `ChamberDirac/ComplexGauge`). -/
theorem bondPhaseC_mul_of_linkEquiv {X : Type*} [AddCommGroup X]
    (p : (Fin (n + 1) → ℤ) →+ X) (z t : CubicalCell X (Fin (n + 1)) 1 → ℂ) (c : X → ℂˣ)
    (ht : ∀ y ν, t (linkEquiv (y, ν)) = (((c y)⁻¹ : ℂˣ) : ℂ) * c (y + p (Pi.single ν 1)))
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhaseC p (z * t) x i =
      (((c x.1)⁻¹ : ℂˣ) : ℂ) * bondPhaseC p z x i * c (chamberNeighbor p x i).1 := by
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    rw [bondPhaseC_last, bondPhaseC_last, chamberNeighbor_last_fst, bondLink]
    rcases Int.units_eq_one_or (x.2.left (x.2.right 0)) with h | h
    · simp only [h, ite_true, Pi.mul_apply, ht, Units.val_one, one_smul]
      ring
    · have h1 : x.2.left (x.2.right 0) ≠ 1 := by rw [h]; decide
      simp only [ite_eq_right h1]
      simp only [Pi.mul_apply, ht, sub_add_cancel, h, Units.val_neg, Units.val_one, neg_smul,
        one_smul, ← sub_eq_add_neg, mul_inv, Units.val_inv_eq_inv_val, inv_inv]
      ring
  · simp only [bondPhaseC, hi, ite_false, chamberNeighbor_fst_of_ne p x hi, mul_one,
      Units.inv_mul]

end SeamPullback

section SeamRows

open Function Matrix CubicalCell CubicalCochain ZMod EuclideanSpace AbelianGauge.OddCover
open scoped Kronecker

variable {n L k N' : ℕ} [NeZero L] [NeZero N'] {s : Type*} [DecidableEq s] [Fintype s]
  {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}

/-- **The antiperiodic signs of a block symmetry are constant on the blocks** (for an odd block
side `ℓ`, e.g. `ℓ = L^k`): the sign of `g = blockSymm ℓ r a` at a fine site of `(ℤ/ℓ N')^(n+1)` is
the sign of `g_B = blockSymm 1 r a` at its block (`latticeFermionSign_mul_eq_latticeCoarse`,
`latticeCoarse_blockSymm_smul`). -/
theorem latticeSymmetrySign_blockSymm {ℓ : ℕ} (hℓ : Odd ℓ) (r : SignedPerm (Fin (n + 1)))
    (a : Fin (n + 1) → ℤ) (x : Fin (n + 1) → ZMod (ℓ * N')) :
    latticeSymmetrySign (ℓ * N') (blockSymm ℓ r a) x =
      latticeSymmetrySign N' (blockSymm 1 r a) (torusCoarse ℓ N' x) := by
  have : NeZero ℓ := ⟨hℓ.pos.ne'⟩
  unfold latticeSymmetrySign
  rw [latticeFermionSign_mul_eq_latticeCoarse, latticeCoarse_blockSymm_smul hℓ]
  congr 2
  funext μ
  have hlt : (x μ).val / ℓ < N' :=
    Nat.div_lt_of_lt_mul (x μ).val_lt
  simp only [latticeCoarse, torusCoarse]
  rw [ZMod.val_natCast_of_lt hlt]
  exact (Int.natCast_div _ _).symm

/-- **FBM1's averaging phases do not see the seam nor its pullback** (for odd `L`, the cornered
blocks of side `L^k` of `(ℤ/L^k N')^(n+1)`): `τ_k(A + A_χ) = τ_k(A + φ_g* A_χ) = τ_k A` for
`g = blockSymm (L^k) r a` (`nestedPhaseMap_seam_eq_zero`, `nestedPhaseMap_pullback_blockSymm`). -/
theorem nestedPhase_add_seam_eq (hL : Odd L) (q : ℝ) (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ) :
    nestedPhase (torusCast (L ^ k * N')) q
        (A + fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ)) =
      nestedPhase (torusCast (L ^ k * N')) q A := by
  funext x
  refine Units.ext ?_
  simp only [nestedPhase, coe_expPhaseC, map_add, Pi.add_apply,
    nestedPhaseMap_seam_eq_zero hL.pos (dvd_mul_right _ _), Pi.zero_apply, add_zero]

theorem nestedPhase_add_pullback_seam_eq (hL : Odd L) (q : ℝ) (r : SignedPerm (Fin (n + 1)))
    (a : Fin (n + 1) → ℤ) (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ) :
    nestedPhase (torusCast (L ^ k * N')) q
        (A + pullback ((blockSymm (L ^ k) r a).toLatticeIsometry
            (torusCast_single (L ^ k * N'))).toFun
          ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
          ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
          (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1
          (fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ))) =
      nestedPhase (torusCast (L ^ k * N')) q A := by
  funext x
  refine Units.ext ?_
  simp only [nestedPhase, coe_expPhaseC, map_add, Pi.add_apply,
    nestedPhaseMap_pullback_blockSymm hL (dvd_mul_right _ _),
    nestedPhaseMap_seam_eq_zero hL.pos (dvd_mul_right _ _), Pi.zero_apply, add_zero]

/-- **The first reconstruction row at the pulled-back seam** (the antiperiodic character,
`e^{i q α {ν}} = -1`): for `g = blockSymm (L^k) r a`, odd `L`, the row at `A + φ_g* A_χ` is the
row at `A + A_χ` between the antiperiodic signs, `ε_{g_B}` of the blocks and `ε_g` of the fine
sites: `T_Y^{(1)}(A + φ_g* A_χ) = diag(ε_{g_B}) T_Y^{(1)}(A + A_χ) diag(ε_g)`
(`expLinkC_pullback_seam_linkEquiv`: the link fields differ by the `±1` gauge `ε_g`;
`nestedPhase_add_pullback_seam_eq`: the phases agree; `latticeSymmetrySign_blockSymm`: `ε_g` is
constant on the blocks; `reconstructionInC_gauge`). -/
theorem reconstructionInC_add_pullback_seam (hL : Odd L) (q η b μ : ℝ)
    (r : SignedPerm (Fin (n + 1))) (a : Fin (n + 1) → ℤ)
    {α : Set.powersetCard (Fin (n + 1)) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1)
    (Y : Set (Fin (n + 1) → ZMod (L ^ k * N'))) [DecidablePred (· ∈ Y)]
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ) :
    reconstructionInC (torusCast (L ^ k * N')) γ w ρ (torusCoarse (L ^ k) N') Y η b μ
        (expLinkC q (A + pullback ((blockSymm (L ^ k) r a).toLatticeIsometry
            (torusCast_single (L ^ k * N'))).toFun
          ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
          ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
          (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1
          (fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ))))
        (nestedPhase (torusCast (L ^ k * N')) q
          (A + pullback ((blockSymm (L ^ k) r a).toLatticeIsometry
              (torusCast_single (L ^ k * N'))).toFun
            ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
            ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
            (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1
            (fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ)))) =
      diagonal (fun e : (Fin (n + 1) → ZMod N') × s ↦
          latticeSymmetrySign N' (blockSymm 1 r a) e.1) *
        reconstructionInC (torusCast (L ^ k * N')) γ w ρ (torusCoarse (L ^ k) N') Y η b μ
          (expLinkC q (A + fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ)))
          (nestedPhase (torusCast (L ^ k * N')) q
            (A + fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ))) *
        diagonal (fun v : ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))) × s ↦
          latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a) v.1.1) := by
  set c : (Fin (n + 1) → ZMod (L ^ k * N')) → ℂˣ := fun x ↦ Units.mkOfMulEqOne _ _
    (latticeSymmetrySign_mul_self (L ^ k * N') (blockSymm (L ^ k) r a) x) with hc
  set κ : (Fin (n + 1) → ZMod N') → ℂˣ := fun e ↦ Units.mkOfMulEqOne _ _
    (latticeSymmetrySign_mul_self N' (blockSymm 1 r a) e) with hκ
  have hz : expLinkC q (A + pullback ((blockSymm (L ^ k) r a).toLatticeIsometry
        (torusCast_single (L ^ k * N'))).toFun
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
      (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1
      (fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ))) =
      expLinkC q (A + fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ)) * fun b ↦
        latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a) (linkEquiv.symm b).1 *
          latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a)
            ((linkEquiv.symm b).1 + Pi.single (linkEquiv.symm b).2 1) := by
    funext b
    obtain ⟨⟨y, ν⟩, rfl⟩ := linkEquiv.surjective b
    have h := expLinkC_pullback_seam_linkEquiv (blockSymm (L ^ k) r a) hχ y ν
    simp only [expLinkC, Pi.add_apply, Pi.mul_apply, mul_add, Complex.exp_add,
      Equiv.symm_apply_apply] at h ⊢
    rw [h]
    ring
  have hbond : ∀ x i, bondPhaseC (torusCast (L ^ k * N')) (expLinkC q (A + pullback
        ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).toFun
        ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
        ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
        (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1
        (fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ)))) x i =
      (((c x.1)⁻¹ : ℂˣ) : ℂ) * bondPhaseC (torusCast (L ^ k * N'))
        (expLinkC q (A + fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ))) x i *
        c (chamberNeighbor (torusCast (L ^ k * N')) x i).1 := fun x i ↦ by
    rw [hz]
    refine bondPhaseC_mul_of_linkEquiv _ _ _ c (fun y ν ↦ ?_) x i
    simp only [Equiv.symm_apply_apply, torusCast_single]
    rfl
  have hcκ : ∀ x, c x = κ (torusCoarse (L ^ k) N' x) := fun x ↦
    Units.ext (latticeSymmetrySign_blockSymm hL.pow r a x)
  have hψ : nestedPhase (torusCast (L ^ k * N')) q (A + pullback
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).toFun
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
      (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1
      (fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ))) = fun x ↦
      nestedPhase (torusCast (L ^ k * N')) q
        (A + fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ)) x * c x *
          (κ (torusCoarse (L ^ k) N' x))⁻¹ := by
    funext x
    rw [nestedPhase_add_pullback_seam_eq hL, nestedPhase_add_seam_eq hL, hcκ,
      mul_inv_cancel_right]
  rw [hψ]
  exact reconstructionInC_gauge (torusCast (L ^ k * N')) γ w ρ (torusCoarse (L ^ k) N') c κ _ Y
    η b μ hbond

/-- **The second reconstruction row at the pulled-back seam** (as
`reconstructionInC_add_pullback_seam`; the row reads only the phases, which agree, and the signs
cancel on the blocks): `T_Y^{(2)}(A + φ_g* A_χ) = diag(ε_{g_B}) T_Y^{(2)}(A + A_χ) diag(ε_g)`. -/
theorem reconstructionOutC_add_pullback_seam (hL : Odd L) (q η b h : ℝ)
    (r : SignedPerm (Fin (n + 1))) (a : Fin (n + 1) → ℤ)
    (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ)
    (Y : Set (Fin (n + 1) → ZMod (L ^ k * N'))) [DecidablePred (· ∈ Y)]
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ) :
    reconstructionOutC (torusCast (L ^ k * N')) γ w ρ (torusCoarse (L ^ k) N') Y η b h
        (nestedPhase (torusCast (L ^ k * N')) q
          (A + pullback ((blockSymm (L ^ k) r a).toLatticeIsometry
              (torusCast_single (L ^ k * N'))).toFun
            ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
            ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
            (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1
            (fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ)))) =
      diagonal (fun e : (Fin (n + 1) → ZMod N') × s ↦
          latticeSymmetrySign N' (blockSymm 1 r a) e.1) *
        reconstructionOutC (torusCast (L ^ k * N')) γ w ρ (torusCoarse (L ^ k) N') Y η b h
          (nestedPhase (torusCast (L ^ k * N')) q
            (A + fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ))) *
        diagonal (fun v : ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))) × s ↦
          latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a) v.1.1) := by
  set c : (Fin (n + 1) → ZMod (L ^ k * N')) → ℂˣ := fun x ↦ Units.mkOfMulEqOne _ _
    (latticeSymmetrySign_mul_self (L ^ k * N') (blockSymm (L ^ k) r a) x) with hc
  set κ : (Fin (n + 1) → ZMod N') → ℂˣ := fun e ↦ Units.mkOfMulEqOne _ _
    (latticeSymmetrySign_mul_self N' (blockSymm 1 r a) e) with hκ
  have hcκ : ∀ x, c x = κ (torusCoarse (L ^ k) N' x) := fun x ↦
    Units.ext (latticeSymmetrySign_blockSymm hL.pow r a x)
  have hψ : nestedPhase (torusCast (L ^ k * N')) q (A + pullback
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).toFun
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
      (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1
      (fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ))) = fun x ↦
      nestedPhase (torusCast (L ^ k * N')) q
        (A + fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ)) x * c x *
          (κ (torusCoarse (L ^ k) N' x))⁻¹ := by
    funext x
    rw [nestedPhase_add_pullback_seam_eq hL, nestedPhase_add_seam_eq hL, hcκ,
      mul_inv_cancel_right]
  rw [hψ]
  exact reconstructionOutC_gauge (torusCast (L ^ k * N')) γ w ρ (torusCoarse (L ^ k) N') c κ _ Y
    η b h

/-- Matrices commuting with the outer factors move through a triple product:
`P (D₁ T D₂) P' = D₁ (P T P') D₂` when `P D₁ = D₁ P` and `D₂ P' = P' D₂` (the sign diagonals of
the sites and the blocks commute with the spin intertwiners `1 ⊗ S`,
`diagonal_mul_kronecker_one`). -/
theorem mul_mul_mul_mul_eq_of_commute {V W : Type*} [Fintype V] [Fintype W]
    {P D₁ : Matrix V V ℂ} {P' D₂ : Matrix W W ℂ} (T : Matrix V W ℂ) (h₁ : P * D₁ = D₁ * P)
    (h₂ : D₂ * P' = P' * D₂) : P * (D₁ * T * D₂) * P' = D₁ * (P * T * P') * D₂ := by
  calc P * (D₁ * T * D₂) * P' = (P * D₁) * T * (D₂ * P') := by simp only [Matrix.mul_assoc]
    _ = (D₁ * P) * T * (P' * D₂) := by rw [h₁, h₂]
    _ = D₁ * (P * T * P') * D₂ := by simp only [Matrix.mul_assoc]

/-- **The first reconstruction row under the block symmetries at the antiperiodic character**
(rs74 §6 (d3′); the generator identity behind the premise `hsub` of `finiteActivity_finsetCongr`
at the source signs, eq:rgnl-lattice-symmetry, QED3.tex 31a47c5 L12249–12260; the rows act on
antiperiodic fields, L9056–9058): for odd `L`, `g = blockSymm (L^k) r a`, `g Y = Y'`,
`A = φ_g* A'`, an even spin intertwiner of `r` and the antiperiodic character
(`e^{i q α {ν}} = -1`), the rows at the total fermion connections `A' + A_χ`, `A + A_χ` satisfy
`T_{Y'}^{(1)}(A' + A_χ)(g_B ·, Φ ·) = diag(ε_{g_B}) (1 ⊗ S) T_Y^{(1)}(A + A_χ) (1 ⊗ S') diag(ε_g)`,
`ε = latticeSymmetrySign` (`submatrix_reconstructionInC_blockSymm`,
`reconstructionInC_add_pullback_seam`). -/
theorem submatrix_reconstructionInC_blockSymm_add_seam (hL : Odd L) (q η b μ : ℝ)
    (r : SignedPerm (Fin (n + 1))) (a : Fin (n + 1) → ℤ)
    {α : Set.powersetCard (Fin (n + 1)) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1)
    {Y Y' : Set (Fin (n + 1) → ZMod (L ^ k * N'))} [DecidablePred (· ∈ Y)]
    [DecidablePred (· ∈ Y')] (hY : ∀ x, blockSymm (L ^ k) r a • x ∈ Y' ↔ x ∈ Y)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {A A' : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ}
    (hA : pullback ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).toFun
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
      (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1 A' = A) :
    (reconstructionInC (torusCast (L ^ k * N')) γ w ρ (torusCoarse (L ^ k) N') Y' η b μ
        (expLinkC q (A' + fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ)))
        (nestedPhase (torusCast (L ^ k * N')) q
          (A' + fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ)))).submatrix
        ((MulAction.toPerm (blockSymm 1 r a)).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm (L ^ k) r a)) r).prodCongr (Equiv.refl s)) =
      diagonal (fun e : (Fin (n + 1) → ZMod N') × s ↦
          latticeSymmetrySign N' (blockSymm 1 r a) e.1) *
        (((1 : Matrix (Fin (n + 1) → ZMod N') (Fin (n + 1) → ZMod N') ℂ) ⊗ₖ S) *
          reconstructionInC (torusCast (L ^ k * N')) γ w ρ (torusCoarse (L ^ k) N') Y η b μ
            (expLinkC q (A + fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ)))
            (nestedPhase (torusCast (L ^ k * N')) q
              (A + fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ))) *
          ((1 : Matrix ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)))
            ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S')) *
        diagonal (fun v : ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))) × s ↦
          latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a) v.1.1) := by
  have hpb : pullback ((blockSymm (L ^ k) r a).toLatticeIsometry
      (torusCast_single (L ^ k * N'))).toFun
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
      (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1
      (A' + fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ)) =
      A + pullback ((blockSymm (L ^ k) r a).toLatticeIsometry
        (torusCast_single (L ^ k * N'))).toFun
        ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
        ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
        (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1
        (fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ)) := by
    rw [map_add, hA]
  rw [submatrix_reconstructionInC_blockSymm hL q η b μ r a hY hS hB hpb,
    reconstructionInC_add_pullback_seam hL q η b μ r a hχ Y A]
  have h₁ : ((1 : Matrix (Fin (n + 1) → ZMod N') (Fin (n + 1) → ZMod N') ℂ) ⊗ₖ S) *
      diagonal (fun e : (Fin (n + 1) → ZMod N') × s ↦
        latticeSymmetrySign N' (blockSymm 1 r a) e.1) =
      diagonal (fun e : (Fin (n + 1) → ZMod N') × s ↦
        latticeSymmetrySign N' (blockSymm 1 r a) e.1) *
      ((1 : Matrix (Fin (n + 1) → ZMod N') (Fin (n + 1) → ZMod N') ℂ) ⊗ₖ S) :=
    (diagonal_mul_kronecker_one (fun e : Fin (n + 1) → ZMod N' ↦
      latticeSymmetrySign N' (blockSymm 1 r a) e) S).symm
  have h₂ : diagonal (fun v : ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))) × s ↦
        latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a) v.1.1) *
      ((1 : Matrix ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') =
      ((1 : Matrix ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
      diagonal (fun v : ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))) × s ↦
        latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a) v.1.1) :=
    diagonal_mul_kronecker_one (fun v : (Fin (n + 1) → ZMod (L ^ k * N')) ×
      SignedPerm (Fin (n + 1)) ↦ latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a) v.1) S'
  exact mul_mul_mul_mul_eq_of_commute _ h₁ h₂

/-- **The second reconstruction row under the block symmetries at the antiperiodic character**
(as `submatrix_reconstructionInC_blockSymm_add_seam`). -/
theorem submatrix_reconstructionOutC_blockSymm_add_seam (hL : Odd L) (q η b h : ℝ)
    (r : SignedPerm (Fin (n + 1))) (a : Fin (n + 1) → ℤ)
    (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ)
    {Y Y' : Set (Fin (n + 1) → ZMod (L ^ k * N'))} [DecidablePred (· ∈ Y)]
    [DecidablePred (· ∈ Y')] (hY : ∀ x, blockSymm (L ^ k) r a • x ∈ Y' ↔ x ∈ Y)
    {S S' : Matrix s s ℂ}
    (hB : ∀ r', bondHopping γ w ρ (r * r') (Fin.last (n + 1)) =
      S * bondHopping γ w ρ r' (Fin.last (n + 1)) * S')
    {A A' : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ}
    (hA : pullback ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).toFun
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
      (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1 A' = A) :
    (reconstructionOutC (torusCast (L ^ k * N')) γ w ρ (torusCoarse (L ^ k) N') Y' η b h
        (nestedPhase (torusCast (L ^ k * N')) q
          (A' + fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ)))).submatrix
        ((MulAction.toPerm (blockSymm 1 r a)).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm (L ^ k) r a)) r).prodCongr (Equiv.refl s)) =
      diagonal (fun e : (Fin (n + 1) → ZMod N') × s ↦
          latticeSymmetrySign N' (blockSymm 1 r a) e.1) *
        (((1 : Matrix (Fin (n + 1) → ZMod N') (Fin (n + 1) → ZMod N') ℂ) ⊗ₖ S) *
          reconstructionOutC (torusCast (L ^ k * N')) γ w ρ (torusCoarse (L ^ k) N') Y η b h
            (nestedPhase (torusCast (L ^ k * N')) q
              (A + fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ))) *
          ((1 : Matrix ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)))
            ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S')) *
        diagonal (fun v : ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))) × s ↦
          latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a) v.1.1) := by
  have hpb : pullback ((blockSymm (L ^ k) r a).toLatticeIsometry
      (torusCast_single (L ^ k * N'))).toFun
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
      (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1
      (A' + fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ)) =
      A + pullback ((blockSymm (L ^ k) r a).toLatticeIsometry
        (torusCast_single (L ^ k * N'))).toFun
        ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
        ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
        (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1
        (fun b ↦ ((seam (n := fun _ ↦ L ^ k * N') α b : ℝ) : ℂ)) := by
    rw [map_add, hA]
  rw [submatrix_reconstructionOutC_blockSymm hL q η b h r a hY hB hpb,
    reconstructionOutC_add_pullback_seam hL q η b h r a α Y A]
  have h₁ : ((1 : Matrix (Fin (n + 1) → ZMod N') (Fin (n + 1) → ZMod N') ℂ) ⊗ₖ S) *
      diagonal (fun e : (Fin (n + 1) → ZMod N') × s ↦
        latticeSymmetrySign N' (blockSymm 1 r a) e.1) =
      diagonal (fun e : (Fin (n + 1) → ZMod N') × s ↦
        latticeSymmetrySign N' (blockSymm 1 r a) e.1) *
      ((1 : Matrix (Fin (n + 1) → ZMod N') (Fin (n + 1) → ZMod N') ℂ) ⊗ₖ S) :=
    (diagonal_mul_kronecker_one (fun e : Fin (n + 1) → ZMod N' ↦
      latticeSymmetrySign N' (blockSymm 1 r a) e) S).symm
  have h₂ : diagonal (fun v : ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))) × s ↦
        latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a) v.1.1) *
      ((1 : Matrix ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') =
      ((1 : Matrix ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
      diagonal (fun v : ((Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))) × s ↦
        latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a) v.1.1) :=
    diagonal_mul_kronecker_one (fun v : (Fin (n + 1) → ZMod (L ^ k * N')) ×
      SignedPerm (Fin (n + 1)) ↦ latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a) v.1) S'
  exact mul_mul_mul_mul_eq_of_commute _ h₁ h₂

end SeamRows

end AffineSignedPerm

namespace AbelianGauge.Extraction

open OddCover Polymer
open scoped Matrix

/-! ### The lattice substitution of the first-localization generators -/

section FirstLatticeSubst

variable {N sc : ℕ} {s B₁ : Type*}

/-- **The lattice symmetry of the first-localization legs** ([RN1, §2.2] on NLM1's generators of
the first localization): the unit legs `(b, β)` move by a permutation `ρ` of the unit sites, the
chamber legs by `legAct g`; the spin is kept (the spin matrices act in `firstLatticeSubst`). -/
def firstLegAct (ρ : B₁ ≃ B₁) (g : AffineSignedPerm (Fin 3)) :
    FirstLeg N sc s B₁ ≃ FirstLeg N sc s B₁ :=
  Equiv.sumCongr (Equiv.prodCongr ρ (Equiv.refl s)) (legAct g)

/-- **The lattice symmetry of the first-localization generators**: the leg moves, the bar is
kept. -/
def firstGenAct (ρ : B₁ ≃ B₁) (g : AffineSignedPerm (Fin 3)) :
    FirstLeg N sc s B₁ ×ₗ Fin 2 ≃ FirstLeg N sc s B₁ ×ₗ Fin 2 :=
  ofLex.trans ((Equiv.prodCongr (firstLegAct ρ g) (Equiv.refl _)).trans toLex)

theorem firstGenAct_apply (ρ : B₁ ≃ B₁) (g : AffineSignedPerm (Fin 3))
    (j : FirstLeg N sc s B₁ ×ₗ Fin 2) :
    firstGenAct ρ g j = toLex (firstLegAct ρ g (ofLex j).1, (ofLex j).2) :=
  rfl

variable [Fintype s] [NeZero N] [LinearOrder (FirstLeg N sc s B₁)]

/-- **The lattice substitution of the first-localization generators** ([RN1, §2.2] on NLM1's
generators of the first localization; eq:rgnl-lattice-symmetry, QED3.tex 31a47c5 l.12249–12260):
for a permutation `ρ` and signs `ε_u` of the unit sites, a lattice symmetry `g` with signs `ε` of
the photon sites and spin matrices `M ω` on the two bars,
`e_{(ξ, ω)} ↦ ε(site ξ) ∑_γ (M ω)_{spin ξ, γ} e_{(g ξ[γ], ω)}`, the unit legs moving by `ρ` with
the signs `ε_u`: the spin part `legSpinSubst firstLegChart 1 M` followed by the relabelling of the
legs. On the chamber legs it is `chamberLatticeSubst g ε M`
(`firstLatticeSubst_comp_extendByZero_inr`). -/
def firstLatticeSubst (ρ : B₁ ≃ B₁) (εu : B₁ → ℂ) (g : AffineSignedPerm (Fin 3))
    (ε : (Fin 3 → ZMod N) → ℂ) (M : Fin 2 → Matrix s s ℂ) :
    (FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ) :=
  monomialSubst (firstGenAct ρ g)
      (fun j ↦ Sum.elim (fun b ↦ εu b.1) (fun ξ ↦ ε (legSite ξ)) (ofLex j).1) ∘ₗ
    legSpinSubst firstLegChart 1 M

/-- **The first-localization lattice substitution extends the chamber one**:
`a_g ∘ ext_inr = ext_inr ∘ chamberLatticeSubst g ε M`, so `a_g` maps the chamber-leg subalgebra to
itself and acts there by RN1's `a_g`. -/
theorem firstLatticeSubst_comp_extendByZero_inr (ρ : B₁ ≃ B₁) (εu : B₁ → ℂ)
    (g : AffineSignedPerm (Fin 3)) (ε : (Fin 3 → ZMod N) → ℂ) (M : Fin 2 → Matrix s s ℂ) :
    firstLatticeSubst ρ εu g ε M ∘ₗ Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap (Sum.inr : ActivityLeg N sc s → FirstLeg N sc s B₁)) =
      Function.ExtendByZero.linearMap ℂ ℂ (lexMap Sum.inr) ∘ₗ chamberLatticeSubst g ε M := by
  have hinj := lexMap_injective
    (Sum.inr_injective : Function.Injective (Sum.inr : ActivityLeg N sc s → FirstLeg N sc s B₁))
  rw [firstLatticeSubst, chamberLatticeSubst, LinearMap.comp_assoc,
    legSpinSubst_firstLegChart_comp_extendByZero_inr, ← LinearMap.comp_assoc,
    ← LinearMap.comp_assoc]
  congr 1
  refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
  simp only [LinearMap.comp_apply, Function.ExtendByZero.linearMap_apply, monomialSubst,
    LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hj : ∃ i, lexMap Sum.inr i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [show (firstGenAct ρ g).symm (lexMap Sum.inr i) = lexMap Sum.inr ((genAct g).symm i) from
      rfl, hinj.extend_apply, hinj.extend_apply]
    rfl
  · have hj' : ¬ ∃ i, lexMap Sum.inr i = (firstGenAct ρ g).symm j := by
      rintro ⟨i, hi⟩
      exact hj ⟨genAct g i, by rw [← (firstGenAct ρ g).apply_symm_apply j, ← hi]; rfl⟩
    rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj', Pi.zero_apply,
      Pi.zero_apply, mul_zero]

omit [NeZero N] [LinearOrder (FirstLeg N sc s B₁)] in
/-- **The restriction to the chamber legs intertwines the lattice substitutions**:
`(a_g u)|_{chamber legs} = chamberLatticeSubst g ε M (u|_{chamber legs})`. -/
theorem funLeft_comp_firstLatticeSubst (ρ : B₁ ≃ B₁) (εu : B₁ → ℂ)
    (g : AffineSignedPerm (Fin 3)) (ε : (Fin 3 → ZMod N) → ℂ) (M : Fin 2 → Matrix s s ℂ) :
    LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg N sc s → FirstLeg N sc s B₁)) ∘ₗ
        firstLatticeSubst ρ εu g ε M =
      chamberLatticeSubst g ε M ∘ₗ LinearMap.funLeft ℂ ℂ (lexMap Sum.inr) := by
  refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
  exact congrArg (ε (legSite (ofLex ((genAct g).symm j)).1) * ·)
    (congrFun (legSpinSubst_firstLegChart_comp_lexMap_inr (B₁ := B₁) 1 M v) ((genAct g).symm j))

/-- **The lattice substitution of an ordinary generator**:
`a_g ψ_ω(x, β) = ε(x) ∑_γ (M ω)_{β γ} ψ_ω(g x, γ)`. -/
theorem firstLatticeSubst_ordinaryGen [LinearOrder (ActivityLeg N sc s)] (ρ : B₁ ≃ B₁)
    (εu : B₁ → ℂ) (g : AffineSignedPerm (Fin 3)) (ε : (Fin 3 → ZMod N) → ℂ)
    (M : Fin 2 → Matrix s s ℂ) (ω : Fin 2) (v : ChamberSite N) (β : s) :
    firstLatticeSubst ρ εu g ε M (Pi.single (ordinaryGen N sc s B₁ ω (v, β)) 1) =
      ∑ γ, (ε v.1 * M ω β γ) • Pi.single (ordinaryGen N sc s B₁ ω (chamberSiteAct g v, γ)) 1 := by
  have hs := extendByZero_single (R := ℂ) (lexMap_injective
    (Sum.inr_injective : Function.Injective (Sum.inr : ActivityLeg N sc s → FirstLeg N sc s B₁)))
  have h := LinearMap.congr_fun (firstLatticeSubst_comp_extendByZero_inr (sc := sc) ρ εu g ε M)
    (Pi.single (toLex (Sum.inl (v, β), ω)) 1)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hs, chamberLatticeSubst_single, map_sum] at h
  refine h.trans (sum_congr rfl fun γ _ ↦ ?_)
  rw [map_smul, hs]
  rfl

omit [NeZero N] in
/-- **The ordinary rows of the lattice substitution** (the premises `hrow`, `hrowb` of
`IsLatticeCovariant.remainderFamily`): only ordinary generators of the same bar reach an ordinary
generator. -/
theorem firstLatticeSubst_row (ρ : B₁ ≃ B₁) (εu : B₁ → ℂ) (g : AffineSignedPerm (Fin 3))
    (ε : (Fin 3 → ZMod N) → ℂ) (M : Fin 2 → Matrix s s ℂ) (ω : Fin 2)
    (i : FirstLeg N sc s B₁ ×ₗ Fin 2) (y : ChamberSite N) (γ : s)
    (h : firstLatticeSubst ρ εu g ε M (Pi.single i 1) (ordinaryGen N sc s B₁ ω (y, γ)) ≠ 0) :
    ∃ b : ChamberSite N × s, i = ordinaryGen N sc s B₁ ω b := by
  rw [firstLatticeSubst, LinearMap.comp_apply] at h
  simp only [monomialSubst, LinearMap.coe_mk, AddHom.coe_mk] at h
  have h' := right_ne_zero_of_mul h
  rw [legSpinSubst_apply] at h'
  obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  have hk := right_ne_zero_of_mul hβ
  rw [Pi.single_apply] at hk
  split_ifs at hk with hki
  · exact ⟨((chamberSiteAct g).symm y, β), hki.symm⟩
  · exact absurd rfl hk

end FirstLatticeSubst

/-! ### The local terms -/

/-- **The lattice covariance passes along an intertwining map**: if `a' ∘ f = f ∘ a` (e.g. the
extension by zero from the chamber legs to the first-localization legs,
`firstLatticeSubst_comp_extendByZero_inr`), then `X ζ ↦ f_* 𝓔(X; ζ)` is covariant for `a'`
whenever `𝓔` is for `a`. -/
theorem IsLatticeCovariant.map_of_comp {C D G G' : Type*} {φ : Finset C → Finset C} {g : D → D}
    {a : (G → ℂ) →ₗ[ℂ] (G → ℂ)} {a' : (G' → ℂ) →ₗ[ℂ] (G' → ℂ)} {f : (G → ℂ) →ₗ[ℂ] (G' → ℂ)}
    (hf : a' ∘ₗ f = f ∘ₗ a) {dom : Set D} {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : IsLatticeCovariant φ g a dom E) :
    IsLatticeCovariant φ g a' dom fun X ζ ↦ map f (E X ζ) := fun X ζ hζ ↦ by
  change map f (E (φ X) (g ζ)) = map a' (map f (E X ζ))
  rw [hE X ζ hζ, ← AlgHom.comp_apply, ← AlgHom.comp_apply, map_comp_map, map_comp_map, hf]

section LocalInteraction

variable {G C V s D : Type*} [Finite G] [LinearOrder G] [DecidableEq C] [Fintype V] [Fintype s]
  [DecidableEq s] {cube : V → C} {ψ ψb : V × s → G}

omit [Finite G] in
/-- **The local terms keep the lattice covariance** (QED3.tex 31a47c5 l.12414–12421, the local
terms `I(X) = 𝓔(X) - [|X| = 1] m ⟨ψ̄, ψ⟩_X` of NLM1's vertex; codex rs74 §6, "the mass form
`ψ̄ᵀψ` is invariant under a matrix and its inverse transpose"): for a site–spin substitution over
the cube map `φ` with `ε₁ ε₀ = 1` and `M₁ᵀ M₀ = 1`, if `𝓔` is covariant then so are its local
terms (`map_diagBilin_siteSpin`). -/
theorem IsLatticeCovariant.localInteraction {ρ : V ≃ V} {φ : C ≃ C} {g : D → D}
    {a : (G → ℂ) →ₗ[ℂ] (G → ℂ)} {dom : Set D} {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : IsLatticeCovariant φ.finsetCongr g a dom E) (hcube : ∀ v, cube (ρ v) = φ (cube v))
    {ε₀ ε₁ : V → ℂ} {M₀ M₁ : Matrix s s ℂ}
    (ha : ∀ v β, a (Pi.single (ψ (v, β)) 1) = ∑ γ, (ε₀ v * M₀ β γ) • Pi.single (ψ (ρ v, γ)) 1)
    (hab : ∀ v β, a (Pi.single (ψb (v, β)) 1) = ∑ γ, (ε₁ v * M₁ β γ) • Pi.single (ψb (ρ v, γ)) 1)
    (hε : ∀ v, ε₁ v * ε₀ v = 1) (hM : M₁ᵀ * M₀ = 1) (ν : ℝ) (m : ℂ) :
    IsLatticeCovariant φ.finsetCongr g a dom fun X ζ ↦
      localInteraction cube ψ ψb ν m (fun Y ↦ E Y ζ) X := fun X ζ hζ ↦ by
  have hc : (φ.finsetCongr X).card = X.card := by rw [Equiv.finsetCongr_apply, card_map]
  dsimp only [AbelianGauge.localInteraction]
  rw [map_sub, hE X ζ hζ, hc]
  split_ifs
  · rw [map_smul, map_diagBilin_siteSpin hcube ha hab hε, Matrix.mul_one, hM]
  · rw [map_zero]

end LocalInteraction

section ConnectionPullback

open CubicalCochain

/-- **The oriented pullback undoes the lattice action on the bond fields** (the bridge between
RN1's action `connectionAct g`, `(g B)(l) = ± B(g⁻¹ l)`, and FBM1's oriented cochain pullback along
the lattice isometry of `g`, `AffineSignedPerm.toLatticeIsometry`): read as a `1`-cochain, the
pullback of `g B` along `g` is `B`. FBM1's covariances at the pulled-back connection `φ_g* A`
(`nestedPhaseMap_pullback_blockSymm`,
`blockAverageUnits_blockLiftUnits_nestedPhaseMap_pullback_blockSymm`,
`submatrix_prodCongr_chamberDiracC_expLinkC_pullback`) therefore apply at `A = g B`, where
`φ_g* A = B`. -/
theorem pullback_connectionAct {N : ℕ} (g : AffineSignedPerm (Fin 3))
    (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) :
    pullback (g.toLatticeIsometry (ZMod.torusCast_single N)).toFun
        (g.toLatticeIsometry (ZMod.torusCast_single N)).dirs
        (g.toLatticeIsometry (ZMod.torusCast_single N)).sign
        (fun μ ↦ ZMod.torusCast N (Pi.single μ 1)) 1
        (fun c ↦ connectionAct g B (LatticeLink.equivCubicalCell.symm c)) =
      fun c ↦ B (LatticeLink.equivCubicalCell.symm c) := by
  funext c
  obtain ⟨⟨k, ν⟩, rfl⟩ := CubicalCell.linkEquiv.surjective c
  have hsymm : ∀ (x : Fin 3 → ZMod N) (i : Fin 3),
      LatticeLink.equivCubicalCell.symm (CubicalCell.linkEquiv (x, i)) = ⟨x, i⟩ :=
    fun x i ↦ LatticeLink.equivCubicalCell.symm_apply_eq.2 rfl
  have ho : orientation (R := ℂ) (g.toLatticeIsometry (ZMod.torusCast_single N)).dirs
      (g.toLatticeIsometry (ZMod.torusCast_single N)).sign
      ((CubicalCell.linkEquiv (k, ν)).dirs : Finset (Fin 3)) =
        ((g.right.left (g.right.right ν) : ℤ) : ℂ) := by
    simp [orientation]
    rfl
  have hlink : (linkMap (fun μ ↦ (Pi.single μ 1 : Fin 3 → ZMod N)) (MulAction.toPerm g)
      g.right.right fun i ↦ g.right.left (g.right.right i)) ⟨k, ν⟩ =
      ⟨g • k - (if g.right.left (g.right.right ν) = -1 then
        ZMod.torusCast N (Pi.single (g.right.right ν) 1) else 0), g.right.right ν⟩ := by
    rw [linkMap_apply, edgeLink, ZMod.torusCast_single]
    rcases Int.units_eq_one_or (g.right.left (g.right.right ν)) with h | h <;> simp [h]
  rw [LatticeIsometry.pullback_eq, LatticeIsometry.cellMap_linkEquiv, hsymm, hsymm, ho]
  change ((g.right.left (g.right.right ν) : ℤ) : ℂ) *
      (((g.right.left (g.right.right ν) : ℤ) : ℂ) *
        B ((linkMap (fun μ ↦ (Pi.single μ 1 : Fin 3 → ZMod N)) (MulAction.toPerm g)
          g.right.right fun i ↦ g.right.left (g.right.right i)).symm
          ⟨g • k - (if g.right.left (g.right.right ν) = -1 then
            ZMod.torusCast N (Pi.single (g.right.right ν) 1) else 0), g.right.right ν⟩)) = _
  rw [(Equiv.symm_apply_eq _).2 hlink.symm, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]

/-- **The lattice action on a bond field is the inverse oriented pullback** (as `1`-cochains):
`g B = (φ_g*)⁻¹ B` (`pullback_connectionAct`). -/
theorem connectionAct_eq_pullbackEquiv_symm {N : ℕ} (g : AffineSignedPerm (Fin 3))
    (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) :
    (fun c ↦ connectionAct g B (LatticeLink.equivCubicalCell.symm c)) =
      ((g.toLatticeIsometry (ZMod.torusCast_single N)).pullbackEquiv ℂ 1).symm
        (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) := by
  rw [LinearEquiv.eq_symm_apply, LatticeIsometry.coe_pullbackEquiv]
  exact pullback_connectionAct g B

/-- **The lattice action on the bond fields is an action**: `(g h) B = g (h B)`
(`toLatticeIsometry_mul`, `LatticeIsometry.pullbackEquiv_trans`). -/
theorem connectionAct_mul {N : ℕ} (g h : AffineSignedPerm (Fin 3))
    (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) :
    connectionAct (g * h) B = connectionAct g (connectionAct h B) := by
  have key : (fun c ↦ connectionAct (g * h) B (LatticeLink.equivCubicalCell.symm c)) =
      fun c ↦ connectionAct g (connectionAct h B) (LatticeLink.equivCubicalCell.symm c) := by
    rw [connectionAct_eq_pullbackEquiv_symm (g * h), connectionAct_eq_pullbackEquiv_symm g,
      connectionAct_eq_pullbackEquiv_symm h, AffineSignedPerm.toLatticeIsometry_mul,
      LatticeIsometry.pullbackEquiv_trans]
    rfl
  funext l
  simpa only [Equiv.symm_apply_apply] using congrFun key (LatticeLink.equivCubicalCell l)

/-- The identity acts trivially on the bond fields. -/
theorem connectionAct_one {N : ℕ} (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) :
    connectionAct (1 : AffineSignedPerm (Fin 3)) B = B := by
  funext l
  have hl : (linkMap (fun μ ↦ (Pi.single μ 1 : Fin 3 → ZMod N))
      (MulAction.toPerm (1 : AffineSignedPerm (Fin 3))) (1 : AffineSignedPerm (Fin 3)).right.right
      fun i ↦ (1 : AffineSignedPerm (Fin 3)).right.left
        ((1 : AffineSignedPerm (Fin 3)).right.right i)) l = l := by
    simp [linkMap_apply, edgeLink]
  simp only [connectionAct, LinearMap.coe_mk, AddHom.coe_mk]
  rw [(Equiv.symm_apply_eq _).2 hl.symm]
  simp

/-- **The inverse undoes the lattice action on the connection pairs**: `g⁻¹ (g ζ) = ζ`. -/
theorem connectionPairAct_inv_apply {N : ℕ} (g : AffineSignedPerm (Fin 3))
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)) :
    connectionPairAct g⁻¹ (connectionPairAct g ζ) = ζ := by
  simp only [connectionPairAct, LinearMap.prodMap_apply, ← connectionAct_mul, inv_mul_cancel,
    connectionAct_one]

end ConnectionPullback

section Domain

/-- **The inverse of a block symmetry is a block symmetry** (home: BlockSymmetry):
`(blockSymm s r a)⁻¹ = blockSymm s r⁻¹ (-(r⁻¹ a))`. -/
theorem _root_.AffineSignedPerm.blockSymm_inv {ι : Type*} (s : ℕ) (r : SignedPerm ι)
    (a : ι → ℤ) : (blockSymm s r a)⁻¹ = blockSymm s r⁻¹ (-(r⁻¹ • a)) := by
  have h := translationPart_inv (blockSymm s r a)
  refine SemidirectProduct.ext ?_ rfl
  change Multiplicative.ofAdd (translationPart (blockSymm s r a)⁻¹) = _
  rw [h]
  change Multiplicative.ofAdd (-(r⁻¹ • ((fun _ ↦ ((s / 2 : ℕ) : ℤ)) -
      r • (fun _ ↦ ((s / 2 : ℕ) : ℤ)) + (s : ℤ) • a))) =
    Multiplicative.ofAdd ((fun _ ↦ ((s / 2 : ℕ) : ℤ)) - r⁻¹ • (fun _ ↦ ((s / 2 : ℕ) : ℤ)) +
      (s : ℤ) • -(r⁻¹ • a))
  congr 1
  rw [smul_add, smul_sub, inv_smul_smul, smul_comm r⁻¹ (s : ℤ) a, smul_neg]
  abel

variable {n N M : ℕ} {R θ θ₁ θ₂ θ₃ t₁ t₂ : ℝ}

/-- **The block symmetries preserve the connection domain** at a torus `(ℤ/n N)³` with `M K = N`
(`connectionPairAct_blockSymm_mem_connectionDomain`). -/
theorem connectionPairAct_blockSymm_mem_connectionDomain_of_mul_eq {K : ℕ} [NeZero n]
    [NeZero M] [NeZero K] (hMK : M * K = N) (hn : Odd n) (hM : Odd M) (r : SignedPerm (Fin 3))
    (a : Fin 3 → ℤ) {ζ : (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ)}
    (hζ : ζ ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂) :
    connectionPairAct (blockSymm (n * M) r a) ζ ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂ := by
  subst hMK
  exact connectionPairAct_blockSymm_mem_connectionDomain hn hM r a hζ

/-- **The block symmetries preserve the complement of the connection domain**: `g ζ` lies in
`R̃_k × 𝔛_k` only if `ζ` does (`g⁻¹` is a block symmetry, `AffineSignedPerm.blockSymm_inv`). -/
theorem mem_connectionDomain_of_connectionPairAct_blockSymm_mem {K : ℕ} [NeZero n] [NeZero M]
    [NeZero K] (hMK : M * K = N) (hn : Odd n) (hM : Odd M) (r : SignedPerm (Fin 3))
    (a : Fin 3 → ℤ) {ζ : (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ)}
    (hζ : connectionPairAct (blockSymm (n * M) r a) ζ ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂) :
    ζ ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂ := by
  have h := connectionPairAct_blockSymm_mem_connectionDomain_of_mul_eq hMK hn hM r⁻¹
    (-(r⁻¹ • a)) hζ
  rwa [← AffineSignedPerm.blockSymm_inv, connectionPairAct_inv_apply] at h

end Domain

/-- **A lattice covariance on an invariant domain holds everywhere** for a family `F = E + c`
whose part `E` is covariant on the domain and vanishes off it (an extension by zero), when the
domain contains `0`, `g 0 = 0` and `g ζ ∈ dom` only for `ζ ∈ dom`: off the domain both
`E(φ X; g ζ)` and `E(X; ζ)` vanish, and `c(φ X) = a c(X)` is the covariance at `ζ = 0`. -/
theorem IsLatticeCovariant.univ_of_eq_add {C D G : Type*} [Zero D] {φ : Finset C → Finset C}
    {g : D → D} {a : (G → ℂ) →ₗ[ℂ] (G → ℂ)} {dom : Set D}
    {F E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)} {c : Finset C → ExteriorAlgebra ℂ (G → ℂ)}
    (hF : IsLatticeCovariant φ g a dom F) (hFE : ∀ X ζ, F X ζ = E X ζ + c X)
    (hE : IsLatticeCovariant φ g a dom E) (h0 : (0 : D) ∈ dom) (hg0 : g 0 = 0)
    (hdom : ∀ ζ, g ζ ∈ dom → ζ ∈ dom) (hz : ∀ X, ∀ ζ ∉ dom, E X ζ = 0) :
    IsLatticeCovariant φ g a Set.univ F := by
  intro X ζ _
  by_cases hζ : ζ ∈ dom
  · exact hF X ζ hζ
  · have hgζ : g ζ ∉ dom := fun h ↦ hζ (hdom ζ h)
    have hc : c (φ X) = map a (c X) := by
      have h1 := hF X 0 h0
      have h2 := hE X 0 h0
      rw [hg0] at h1 h2
      rw [hFE, hFE, map_add, h2] at h1
      exact add_left_cancel h1
    rw [hFE, hFE, hz _ _ hgζ, hz X ζ hζ, zero_add, zero_add, hc]

section Chamber

variable {n L M Nu Nc : ℕ} [NeZero n] [NeZero L] [NeZero M] [NeZero Nu] [NeZero Nc]
  [LinearOrder (ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2))] {B₁ : Type*} [Fintype B₁]
  [LinearOrder (FirstLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁)]

omit [NeZero Nu] [LinearOrder (ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2))] in
/-- **The ordinary generators of the step symmetry** (the premises `hcube`, `ha`, `hab`, `hε` of
`IsLatticeCovariant.remainderFamily` and `IsLatticeCovariant.localInteraction` at the chamber
data): for the step symmetry `g = blockSymm (L n M) r a'` (odd `L`, odd `n M`) the chamber sites
move by `chamberSiteAct g` over the cube map `blockSymm L r a'` of the `n M`-cubes. -/
theorem cubeIndex_chamberSiteAct_blockSymm (hMN : M * Nc = Nu) (hL : Odd L) (hnM : Odd (n * M))
    (r : SignedPerm (Fin 3)) (a' : Fin 3 → ℤ) (v : ChamberSite (n * (L * Nu))) :
    cubeIndex (n * M) (L * Nc) (chamberSiteAct (blockSymm (L * n * M) r a') v).1 =
      MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a')
        (cubeIndex (n * M) (L * Nc) v.1) := by
  have hT : n * M * (L * Nc) = n * (L * Nu) := by rw [← hMN]; ring
  rw [chamberSiteAct_apply, show L * n * M = L * (n * M) by ring, blockSymm_mul_eq hnM hL,
    cubeIndex_blockSymm_smul hnM hT r _ v.1, blockSymm_one_fineTranslation]
  rfl

omit [NeZero M] [NeZero Nc] [Fintype B₁] in
/-- **The extension of `𝓔 ∈ K_k^{x,ℂ}` to the first-localization generators is covariant under the
step group** (the lattice clause of `K_k^{x,ℂ}`, eq:rg-activity-symmetries, at the fine
representative of a level-`(k + 1)` symmetry, carried by `firstLatticeSubst_comp_extendByZero_inr`):
for `e > 0`, `S` in the spin group with sign action `r` (`r.right = 1`), odd `L` and `n M`, the
step symmetry `g = blockSymm (L n M) r a'` (RN1's `(S, L a')`) and every action `ρ`, `ε_u` on the
unit legs. -/
theorem isLatticeCovariant_extendByZero_of_mem_chamberActivitySpace (hL : Odd L)
    (hnM : Odd (n * M)) {e ε α κ R₀ : ℝ}
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) →
      connectionDomain (ι := Fin 3) n (L * Nu) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n (L * Nu) M (L * Nc) e ε α κ R₀)
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup)
    (r : SignedPerm (Fin 3)) (hr : r.right = 1)
    (hSr : ∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
      ((r.left μ : ℤ) : ℂ) • chamberGamma μ) (a' : Fin 3 → ℤ) (ρu : B₁ ≃ B₁) (εu : B₁ → ℂ) :
    IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm L r a')).finsetCongr
      (connectionPairAct (blockSymm (L * n * M) r a'))
      (firstLatticeSubst ρu εu (blockSymm (L * n * M) r a')
        (latticeSymmetrySign (n * (L * Nu)) (blockSymm (L * n * M) r a'))
        ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ])
      (connectionDomain n (L * Nu) M R₀ α (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
      (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
        ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) →
          FirstLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁))) (extendFamily _ 𝓔 X ζ)) := by
  have hE := (mem_chamberActivitySpace_iff.1 h𝓔).2.2.2.1 S hS r hr hSr
    ((L : ℤ) • a' + (fun _ ↦ ((L / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L / 2 : ℕ) : ℤ)))
  rw [blockSymm_one_fineTranslation, ← blockSymm_mul_eq hnM hL,
    show L * (n * M) = L * n * M from (mul_assoc L n M).symm] at hE
  exact hE.map_of_comp (firstLatticeSubst_comp_extendByZero_inr ρu εu _ _ _)

/-- **The normalized remainder of `𝓔 ∈ K_k^{x,ℂ}` is covariant under the step group on the
connection domain** (codex rs74 §6: "the extraction subtracts its scalar vacuum and mass forms …
The same subtractions therefore commute with the action"; `IsLatticeCovariant.remainderFamily`):
under the hypotheses of `isLatticeCovariant_extendByZero_of_mem_chamberActivitySpace`, with
`2 (L + 2) ≤ L N_c` (RN1's admissible side), the normalized remainder (small polymers
`d_M(X) ≤ L`, antiperiodic extraction signs `polymerLiftSign`, `polymerLiftSign_blockSymm_mul`)
of the extension of `𝓔` to the first-localization generators is covariant. -/
theorem isLatticeCovariant_remainderFamily_of_mem_chamberActivitySpace (hMN : M * Nc = Nu)
    (hLN : 2 * (L + 2) ≤ L * Nc) (hL : Odd L) (hnM : Odd (n * M)) {e ε α κ R₀ : ℝ} (he : 0 < e)
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) →
      connectionDomain (ι := Fin 3) n (L * Nu) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n (L * Nu) M (L * Nc) e ε α κ R₀)
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup)
    (r : SignedPerm (Fin 3)) (hr : r.right = 1)
    (hSr : ∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
      ((r.left μ : ℤ) : ℂ) • chamberGamma μ) (a' : Fin 3 → ℤ) (ρu : B₁ ≃ B₁) (εu : B₁ → ℂ)
    (ν : ℝ) :
    IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm L r a')).finsetCongr
      (connectionPairAct (blockSymm (L * n * M) r a'))
      (firstLatticeSubst ρu εu (blockSymm (L * n * M) r a')
        (latticeSymmetrySign (n * (L * Nu)) (blockSymm (L * n * M) r a'))
        ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ])
      (connectionDomain n (L * Nu) M R₀ α (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
      (remainderFamily (fun x : ChamberSite (n * (L * Nu)) ↦ cubeIndex (n * M) (L * Nc) x.1)
        (ordinaryGen (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) (smallPolymers (L * Nc) L) ν
        (polymerLiftSign (n * M) (L * Nc)) 0
        (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁))) (extendFamily _ 𝓔 X ζ))) := by
  have h0 : (0 : (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ)) ∈
      connectionDomain (ι := Fin 3) n (L * Nu) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) :=
    zero_mem_connectionDomain n (L * Nu) (connectionThreshold_pos he 1)
      (connectionThreshold_pos he 2) (connectionThreshold_pos he 3) (Real.rpow_pos_of_pos he _)
      (Real.rpow_pos_of_pos he _)
  exact (isLatticeCovariant_extendByZero_of_mem_chamberActivitySpace hL hnM h𝓔 hS r hr hSr a' ρu
    εu).remainderFamily (ρ := chamberSiteAct (blockSymm (L * n * M) r a'))
    (cube := fun x : ChamberSite (n * (L * Nu)) ↦ cubeIndex (n * M) (L * Nc) x.1) h0 (map_zero _)
    (cubeIndex_chamberSiteAct_blockSymm (Nc := Nc) hMN hL hnM r a') (ordinaryGen_injective 0)
    (ordinaryGen_injective 1) ordinaryGen_one_ne_zero
    (fun v β ↦ firstLatticeSubst_ordinaryGen ρu εu _ _ _ 0 v β)
    (fun v β ↦ firstLatticeSubst_ordinaryGen ρu εu _ _ _ 1 v β)
    (fun i y γ h ↦ firstLatticeSubst_row ρu εu _ _ _ 0 i y γ h)
    (fun i y γ h ↦ firstLatticeSubst_row ρu εu _ _ _ 1 i y γ h)
    (fun v ↦ latticeSymmetrySign_mul_self _ _ _)
    (fun X ↦ finsetCongr_toPerm_mem_smallPolymers_iff _ X) ν (polymerLiftSign (n * M) (L * Nc))
    (fun X hX x hx x' hx' ↦ by
      have hX' := mem_smallPolymers.1 hX
      have hsz : size (L * Nc) X ≤ L := by
        unfold size
        exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg L)
          (by rw [ENNReal.ofReal_natCast]; exact hX'.2)
      have h := polymerLiftSign_blockSymm_mul hMN hLN hL hnM r a' hX'.1 hsz
        (mem_filter.1 hx).2 (mem_filter.1 hx').2
      rwa [latticeSymmetrySign_siteCast, latticeSymmetrySign_siteCast] at h)

/-- **The local terms of the first localization are lattice covariant** (the premise `hI` of
`finiteActivity_finsetCongr` at the chamber data, before the extension to the fluctuation
generators; QED3.tex 31a47c5 l.12414–12421 with eq:rgnl-lattice-symmetry l.12249–12260, codex rs74
§6 "the incoming `𝓔` has the required lattice covariance by `𝓔 ∈ K_k^{x,ℂ}`; the extraction
subtracts its scalar vacuum and mass forms … The same subtractions therefore commute with the
action"): for `𝓔 ∈ K_k^{x,ℂ}`, `e > 0`, and an element of the step group `𝔾_k^L` — `S` in the spin
group with sign action `r` (`r.right = 1`), the fine representative `g = blockSymm (L n M) r a'`
of a level-`(k + 1)` translation (odd `L`, odd `n M`, `2 (L + 2) ≤ L N_c`, RN1's admissible side)
— the local terms `I(X) = (R 𝓔')(X) - [|X| = 1] m ⟨ψ̄, ψ⟩_X` of the normalized remainder (small
polymers `d_M(X) ≤ L`, antiperiodic extraction signs) of the extension `𝓔'` of `𝓔` by zero to the
first-localization generators are covariant on the connection domain under
`a_g = firstLatticeSubst ρ ε_u g ε_g ![S⁻¹, Sᵀ]` with the antiperiodic signs `ε_g`, for every
action `ρ`, `ε_u` on the unit legs (the local terms have no unit legs). -/
theorem isLatticeCovariant_localInteraction_of_mem_chamberActivitySpace (hMN : M * Nc = Nu)
    (hLN : 2 * (L + 2) ≤ L * Nc) (hL : Odd L) (hnM : Odd (n * M)) {e ε α κ R₀ : ℝ} (he : 0 < e)
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) →
      connectionDomain (ι := Fin 3) n (L * Nu) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n (L * Nu) M (L * Nc) e ε α κ R₀)
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup)
    (r : SignedPerm (Fin 3)) (hr : r.right = 1)
    (hSr : ∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
      ((r.left μ : ℤ) : ℂ) • chamberGamma μ) (a' : Fin 3 → ℤ) (ρu : B₁ ≃ B₁) (εu : B₁ → ℂ)
    (ν : ℝ) (m : ℂ) :
    IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm L r a')).finsetCongr
      (connectionPairAct (blockSymm (L * n * M) r a'))
      (firstLatticeSubst ρu εu (blockSymm (L * n * M) r a')
        (latticeSymmetrySign (n * (L * Nu)) (blockSymm (L * n * M) r a'))
        ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ])
      (connectionDomain n (L * Nu) M R₀ α (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) fun X ζ ↦
      localInteraction (fun x : ChamberSite (n * (L * Nu)) ↦ cubeIndex (n * M) (L * Nc) x.1)
        (ordinaryGen (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) ν m
        (fun Y ↦ remainderFamily (fun x : ChamberSite (n * (L * Nu)) ↦
            cubeIndex (n * M) (L * Nc) x.1)
          (ordinaryGen (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
          (ordinaryGen (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) (smallPolymers (L * Nc) L) ν
          (polymerLiftSign (n * M) (L * Nc)) 0
          (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
            ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) →
              FirstLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁))) (extendFamily _ 𝓔 X ζ))
          Y ζ) X :=
  (isLatticeCovariant_remainderFamily_of_mem_chamberActivitySpace hMN hLN hL hnM he h𝓔 hS r hr
    hSr a' ρu εu ν).localInteraction
    (cubeIndex_chamberSiteAct_blockSymm (Nc := Nc) hMN hL hnM r a')
    (fun v β ↦ firstLatticeSubst_ordinaryGen ρu εu _ _ _ 0 v β)
    (fun v β ↦ firstLatticeSubst_ordinaryGen ρu εu _ _ _ 1 v β)
    (fun v ↦ latticeSymmetrySign_mul_self _ _ _) (by simp) ν m

/-- **The remainder of the extended chamber activity is covariant on all connection pairs** (the
lattice analogue of `isChargeConjugate_univ_remainderFamily_of_mem_chamberActivitySpace`: the
input of `G₂ = 𝓔^r(X; A + Z, 𝒞; ψ^# + J^# Ψ) - 𝓔^r(X; A, 𝒞)`, whose shifted connection need not
lie in the domain): under the hypotheses of
`isLatticeCovariant_remainderFamily_of_mem_chamberActivitySpace`, the normalized remainder
`𝓔^r = R 𝓔'` of the extension of `𝓔` by zero (off the connection domain, and to the
first-localization generators) satisfies `𝓔^r(g X; g ζ) = a_g 𝓔^r(X; ζ)` for every `ζ`
(`IsLatticeCovariant.univ_of_eq_add`: the block symmetries preserve the complement of the domain,
`mem_connectionDomain_of_connectionPairAct_blockSymm_mem`). -/
theorem isLatticeCovariant_univ_remainderFamily_of_mem_chamberActivitySpace (hMN : M * Nc = Nu)
    (hLN : 2 * (L + 2) ≤ L * Nc) (hL : Odd L) (hnM : Odd (n * M)) {e ε α κ R₀ : ℝ} (he : 0 < e)
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) →
      connectionDomain (ι := Fin 3) n (L * Nu) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n (L * Nu) M (L * Nc) e ε α κ R₀)
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup)
    (r : SignedPerm (Fin 3)) (hr : r.right = 1)
    (hSr : ∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
      ((r.left μ : ℤ) : ℂ) • chamberGamma μ) (a' : Fin 3 → ℤ) (ρu : B₁ ≃ B₁) (εu : B₁ → ℂ)
    (ν : ℝ) :
    IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm L r a')).finsetCongr
      (connectionPairAct (blockSymm (L * n * M) r a'))
      (firstLatticeSubst ρu εu (blockSymm (L * n * M) r a')
        (latticeSymmetrySign (n * (L * Nu)) (blockSymm (L * n * M) r a'))
        ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ]) Set.univ
      (remainderFamily (fun x : ChamberSite (n * (L * Nu)) ↦ cubeIndex (n * M) (L * Nc) x.1)
        (ordinaryGen (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) (smallPolymers (L * Nc) L) ν
        (polymerLiftSign (n * M) (L * Nc)) 0
        (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁))) (extendFamily _ 𝓔 X ζ))) := by
  have h0 : (0 : (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ)) ∈
      connectionDomain (ι := Fin 3) n (L * Nu) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) :=
    zero_mem_connectionDomain n (L * Nu) (connectionThreshold_pos he 1)
      (connectionThreshold_pos he 2) (connectionThreshold_pos he 3) (Real.rpow_pos_of_pos he _)
      (Real.rpow_pos_of_pos he _)
  have hGb : blockSymm (L * n * M) r a' = blockSymm (n * M) r ((L : ℤ) • a' +
      (fun _ ↦ ((L / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L / 2 : ℕ) : ℤ))) := by
    rw [show L * n * M = L * (n * M) by ring]
    exact blockSymm_mul_eq hnM hL r a'
  have hMK : M * (L * Nc) = L * Nu := by rw [← hMN]; ring
  refine (isLatticeCovariant_remainderFamily_of_mem_chamberActivitySpace hMN hLN hL hnM he h𝓔 hS r
    hr hSr a' ρu εu ν).univ_of_eq_add (c := fun X ↦ remainder
      (fun x : ChamberSite (n * (L * Nu)) ↦ cubeIndex (n * M) (L * Nc) x.1)
      (ordinaryGen (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
      (ordinaryGen (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) (smallPolymers (L * Nc) L) ν
      (polymerLiftSign (n * M) (L * Nc)) (fun Y ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap (Sum.inr : ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) →
          FirstLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁))) (extendFamily _ 𝓔 Y 0)) X 0)
    (fun X ζ ↦ ?_) (isLatticeCovariant_extendByZero_of_mem_chamberActivitySpace hL hnM h𝓔 hS r hr
      hSr a' ρu εu) h0 (map_zero _) (fun ζ hζ ↦ ?_)
    (fun X ζ hζ ↦ by rw [extendFamily_apply_of_notMem _ hζ, map_zero])
  · have := remainder_sub_remainder (fun x : ChamberSite (n * (L * Nu)) ↦
        cubeIndex (n * M) (L * Nc) x.1) (ordinaryGen (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
      (ordinaryGen (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) (smallPolymers (L * Nc) L) ν
      (polymerLiftSign (n * M) (L * Nc)) (fun Y ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap (Sum.inr : ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) →
          FirstLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁))) (extendFamily _ 𝓔 Y 0)) X
      (map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
        ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) →
          FirstLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁))) (extendFamily _ 𝓔 X ζ)) 0
    rw [sub_zero] at this
    exact eq_add_of_sub_eq this
  · rw [hGb] at hζ
    exact mem_connectionDomain_of_connectionPairAct_blockSymm_mem hMK (Nat.odd_mul.1 hnM).1
      (Nat.odd_mul.1 hnM).2 r _ hζ

omit [Fintype B₁] in
/-- **The mass term of `G₃` is lattice covariant** (the premise `hy` of the first families at the
chamber data; codex rs74 §6, "the mass form `ψ̄ᵀψ` is invariant under a matrix and its inverse
transpose"): for `S` invertible and the step symmetry `g = blockSymm (L n M) r a'` (odd `L`, odd
`n M`), `y(g X) = a_g y(X)` for `y(X) = -[|X| = 1] m ⟨ψ̄, ψ⟩_X` (`localInteraction` of the zero
family). -/
theorem firstLatticeSubst_localInteraction_zero (hMN : M * Nc = Nu) (hL : Odd L)
    (hnM : Odd (n * M)) (S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ)
    (r : SignedPerm (Fin 3)) (a' : Fin 3 → ℤ) (ρu : B₁ ≃ B₁) (εu : B₁ → ℂ) (ν : ℝ) (m : ℂ)
    (X : Finset (Fin 3 → ZMod (L * Nc))) :
    localInteraction (fun x : ChamberSite (n * (L * Nu)) ↦ cubeIndex (n * M) (L * Nc) x.1)
        (ordinaryGen (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) ν m 0
        ((MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a')).finsetCongr X) =
      map (firstLatticeSubst ρu εu (blockSymm (L * n * M) r a')
          (latticeSymmetrySign (n * (L * Nu)) (blockSymm (L * n * M) r a'))
          ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ])
        (localInteraction (fun x : ChamberSite (n * (L * Nu)) ↦ cubeIndex (n * M) (L * Nc) x.1)
          (ordinaryGen (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
          (ordinaryGen (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) ν m 0 X) := by
  have hZ : IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
      (β := Fin 3 → ZMod (L * Nc)) (blockSymm L r a')).finsetCongr (id : Unit → Unit)
      (firstLatticeSubst (sc := n * M) ρu εu (blockSymm (L * n * M) r a')
        (latticeSymmetrySign (n * (L * Nu)) (blockSymm (L * n * M) r a'))
        ![((S⁻¹ : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ),
          (S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ]) Set.univ
      (fun _ _ ↦ 0) := fun _ _ _ ↦ (map_zero _).symm
  exact hZ.localInteraction (cubeIndex_chamberSiteAct_blockSymm (Nc := Nc) hMN hL hnM r a')
    (fun v β ↦ firstLatticeSubst_ordinaryGen ρu εu _ _ _ 0 v β)
    (fun v β ↦ firstLatticeSubst_ordinaryGen ρu εu _ _ _ 1 v β)
    (fun v ↦ latticeSymmetrySign_mul_self _ _ _) (by simp) ν m X () (Set.mem_univ _)

end Chamber

/-! ### Charge conjugation of the spin group -/

section ChargeConjugation

open Matrix

/-- **Inverse transposes from a charge-conjugation identity**: if `C C' = C' C = 1` and
`C' S C Sᵀ = ε` for a unit `S` and a sign `ε`, then `C' S C = ε (S⁻¹)ᵀ`, `C' S⁻¹ C = ε Sᵀ` and
`C' S⁻¹ C (S⁻¹)ᵀ = ε`. -/
theorem conj_eq_smul_transpose_of_conj_mul_transpose_eq {m : Type*} [Fintype m] [DecidableEq m]
    {C C' : Matrix m m ℂ} (hCC : C * C' = 1) (hC'C : C' * C = 1) {S : (Matrix m m ℂ)ˣ}
    {ε : ℤˣ} (h : C' * (S : Matrix m m ℂ) * C * (S : Matrix m m ℂ)ᵀ = ((ε : ℤ) : ℂ) • 1) :
    C' * (S : Matrix m m ℂ) * C = ((ε : ℤ) : ℂ) • ((S⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ)ᵀ ∧
      C' * ((S⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) * C = ((ε : ℤ) : ℂ) • (S : Matrix m m ℂ)ᵀ ∧
      C' * ((S⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) * C *
        ((S⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ)ᵀ = ((ε : ℤ) : ℂ) • 1 := by
  have hεε : ((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hSS : (S : Matrix m m ℂ)ᵀ * ((S⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ)ᵀ = 1 := by
    rw [← transpose_mul, Units.inv_mul, transpose_one]
  have hXX : C' * ((S⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) * C * (C' * (S : Matrix m m ℂ) * C) =
      1 := by
    calc _ = C' * ((S⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) * (C * C') * (S : Matrix m m ℂ) * C := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hCC, Matrix.mul_one, Matrix.mul_assoc C', Units.inv_mul, Matrix.mul_one, hC'C]
  have h2 : C' * ((S⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) * C =
      ((ε : ℤ) : ℂ) • (S : Matrix m m ℂ)ᵀ := by
    have h1 : C' * ((S⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) * C *
        (C' * (S : Matrix m m ℂ) * C * (S : Matrix m m ℂ)ᵀ) = (S : Matrix m m ℂ)ᵀ := by
      rw [← Matrix.mul_assoc, hXX, Matrix.one_mul]
    rw [h, Matrix.mul_smul, Matrix.mul_one] at h1
    rw [← h1, smul_smul, hεε, one_smul]
  refine ⟨?_, h2, ?_⟩
  · rw [← Matrix.mul_one (C' * (S : Matrix m m ℂ) * C), ← hSS, ← Matrix.mul_assoc, h,
      Matrix.smul_mul, Matrix.one_mul]
  · rw [h2, Matrix.smul_mul, hSS]

/-- The transposes of RN1's gamma matrices: `γ₂ᵀ = -γ₂`, `γ₁ᵀ = γ₁`, `γ₃ᵀ = γ₃`. -/
theorem transpose_chamberGamma (μ : Fin 3) :
    (chamberGamma μ)ᵀ = if μ = 1 then -chamberGamma μ else chamberGamma μ := by
  fin_cases μ <;> ext i j <;> rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;>
    fin_cases j <;> simp [chamberGamma, pauli]

theorem transpose_chamberGammaFive : chamberGammaFiveᵀ = chamberGammaFive := by
  rw [chamberGammaFive, fromBlocks_transpose, transpose_zero, transpose_one]

/-- **RN1's charge conjugation of a gamma generator**: for `𝖢 = i γ₂` (`𝖢⁻¹ = -i γ₂`),
`𝖢⁻¹ γ_μ 𝖢 γ_μᵀ = -1`. -/
theorem chargeConj_mul_chamberGamma_mul_transpose (μ : Fin 3) :
    (-Complex.I • chamberGamma 1) * chamberGamma μ * (Complex.I • chamberGamma 1) *
      (chamberGamma μ)ᵀ = -1 := by
  have hI : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  rw [transpose_chamberGamma]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  split_ifs with h
  · subst h
    rw [Matrix.mul_neg, chamberGamma_mul_self, Matrix.one_mul, chamberGamma_mul_self, hI,
      one_smul]
  · rw [chamberGamma_mul_chamberGamma_of_ne (Ne.symm h), Matrix.neg_mul, Matrix.neg_mul,
      Matrix.mul_assoc (chamberGamma μ), chamberGamma_mul_self, Matrix.mul_one,
      chamberGamma_mul_self, hI, one_smul]

/-- **RN1's charge conjugation of `γ₅`**: `𝖢⁻¹ γ₅ 𝖢 γ₅ᵀ = -1`. -/
theorem chargeConj_mul_chamberGammaFive_mul_transpose :
    (-Complex.I • chamberGamma 1) * chamberGammaFive * (Complex.I • chamberGamma 1) *
      chamberGammaFiveᵀ = -1 := by
  have hI : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  rw [transpose_chamberGammaFive]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [chamberGamma_mul_chamberGammaFive, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.mul_assoc chamberGammaFive, chamberGamma_mul_self, Matrix.mul_one,
    chamberGammaFive_mul_self, hI, one_smul]

/-- **The spin group under charge conjugation** ([RN1, §2.1]; codex rs74 §6, "every spin word `S`
satisfies `(S⁻¹)ᵀ = ±𝖢⁻¹ S 𝖢`"): for `𝖢 = i γ₂` (`𝖢⁻¹ = -i γ₂`) and `S` in the spin group,
`𝖢⁻¹ S 𝖢 Sᵀ = ε` for a sign `ε` (each generator gives `-1`). -/
theorem exists_chargeConj_mul_mul_transpose_eq_of_mem_chamberSpinGroup
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup) :
    ∃ ε : ℤˣ, (-Complex.I • chamberGamma 1) * (S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
      (Complex.I • chamberGamma 1) * (S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ =
        ((ε : ℤ) : ℂ) • 1 := by
  have hI : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  have hI' : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  have hCC : (Complex.I • chamberGamma 1) * (-Complex.I • chamberGamma 1) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI, one_smul, chamberGamma_mul_self]
  have hC'C : (-Complex.I • chamberGamma 1) * (Complex.I • chamberGamma 1) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI', one_smul, chamberGamma_mul_self]
  induction hS using Subgroup.closure_induction with
  | mem T hT =>
    refine ⟨-1, ?_⟩
    rcases hT with ⟨μ, rfl⟩ | hT
    · rw [chargeConj_mul_chamberGamma_mul_transpose μ]
      simp
    · rw [Set.mem_singleton_iff] at hT
      subst hT
      rw [chargeConj_mul_chamberGammaFive_mul_transpose]
      simp
  | one =>
    refine ⟨1, ?_⟩
    rw [Units.val_one, Matrix.mul_one, transpose_one, Matrix.mul_one, hC'C]
    simp
  | mul S T _ _ hS hT =>
    obtain ⟨ε, hε⟩ := hS
    obtain ⟨δ, hδ⟩ := hT
    refine ⟨ε * δ, ?_⟩
    have key : (-Complex.I • chamberGamma 1) *
        ((S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) * (T : Matrix _ _ ℂ)) *
        (Complex.I • chamberGamma 1) * ((T : Matrix _ _ ℂ)ᵀ * (S : Matrix _ _ ℂ)ᵀ) =
        (-Complex.I • chamberGamma 1) * (S : Matrix _ _ ℂ) * (Complex.I • chamberGamma 1) *
          ((-Complex.I • chamberGamma 1) * (T : Matrix _ _ ℂ) * (Complex.I • chamberGamma 1) *
            (T : Matrix _ _ ℂ)ᵀ) * (S : Matrix _ _ ℂ)ᵀ := by
      calc _ = (-Complex.I • chamberGamma 1) * (S : Matrix _ _ ℂ) *
            ((Complex.I • chamberGamma 1) * (-Complex.I • chamberGamma 1)) *
            (T : Matrix _ _ ℂ) * (Complex.I • chamberGamma 1) *
            ((T : Matrix _ _ ℂ)ᵀ * (S : Matrix _ _ ℂ)ᵀ) := by
              rw [hCC, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [Units.val_mul, transpose_mul, key, hδ, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hε, smul_smul]
    congr 1
    push_cast
    ring
  | inv S _ hS =>
    obtain ⟨ε, hε⟩ := hS
    exact ⟨ε, (conj_eq_smul_transpose_of_conj_mul_transpose_eq hCC hC'C hε).2.2⟩

/-- **The barred spin action of the spin group** (the premise of `submatrix_barRow` at RN1's
`𝖢 = i γ₂`): for `S` in the spin group there is a sign `ε` with `𝖢⁻¹ S 𝖢 = ε (S⁻¹)ᵀ` and
`𝖢⁻¹ S⁻¹ 𝖢 = ε Sᵀ`, so the barred rows transform by the inverse transpose `(S⁻¹)ᵀ`, `Sᵀ` of the
spin matrices of `a_g` on the barred generators. -/
theorem exists_chargeConj_conj_eq_of_mem_chamberSpinGroup
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup) :
    ∃ ε : ℤˣ, (-Complex.I • chamberGamma 1) * (S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
        (Complex.I • chamberGamma 1) =
        ((ε : ℤ) : ℂ) • ((S⁻¹ : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ ∧
      (-Complex.I • chamberGamma 1) * ((S⁻¹ : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) * (Complex.I • chamberGamma 1) =
        ((ε : ℤ) : ℂ) • (S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ := by
  have hI : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  have hI' : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  have hCC : (Complex.I • chamberGamma 1) * (-Complex.I • chamberGamma 1) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI, one_smul, chamberGamma_mul_self]
  have hC'C : (-Complex.I • chamberGamma 1) * (Complex.I • chamberGamma 1) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI', one_smul, chamberGamma_mul_self]
  obtain ⟨ε, hε⟩ := exists_chargeConj_mul_mul_transpose_eq_of_mem_chamberSpinGroup hS
  have h := conj_eq_smul_transpose_of_conj_mul_transpose_eq hCC hC'C hε
  exact ⟨ε, h.1, h.2.1⟩

end ChargeConjugation

end AbelianGauge.Extraction
