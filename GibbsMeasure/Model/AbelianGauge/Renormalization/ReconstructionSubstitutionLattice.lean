/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityLattice
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberChargeConjugation
public import GibbsMeasure.Model.ChamberDirac.WeakenedFamiliesLattice

/-!
# The reconstruction substitution under the lattice symmetries

The premise `hsub` of `finiteActivity_finsetCongr` at the chamber data of NLM1's localized
fluctuation activity ([NL1, prop:rgnl-symmetries, eq:rgnl-lattice-symmetry], QED3.tex 31a47c5
l.12249–12260; the substitution covariance eq:rg-step-substitution-covariances; codex rs74 §6
(d3)): RN1's lattice substitution `a_g` of the first-localization generators intertwines the
reconstruction substitutions `sub_{Y,B}` at the antiperiodic fermion connection.

* `monomialSubst_firstGenAct_eq_pairMap`, `legSpinSubst_eq_pairMap`, `firstLatticeSubst_eq_pairMap`:
  `a_g = firstLatticeSubst ρ ε_u g ε M` is the pair substitution `pairMap (Π K₀ᵀ) (Π K₁ᵀ)`,
  `Π` the signed relabelling of the legs, `K_ω = 1 ⊗ M ω` read through `firstLegChart`.
* `substitutionRows_mul_firstLegKronecker`, `firstLegKronecker_mul_substitutionRows`,
  `substitutionRows_mul_diagonal`, `diagonal_mul_substitutionRows`, `submatrix_substitutionRows`:
  the substitution rows on the first-localization legs under the spin matrices, the signs and the
  relabelling of the legs.
* `localSubstitutionMap_comp_firstLatticeSubst`: if the four row families satisfy
  `T (1 ⊗ M ω) diag(ε) = (1 ⊗ M ω) diag(ε_u) T'(ρ ·, g̃ ·)`, the substituted labels move by `ρ`
  and the last bond is covariant, then `sub' ∘ a_g = a_g ∘ sub` on the generators.
* `mul_kronecker_mul_diagonal_eq_of_submatrix_eq`, `submatrix_barRow_of_diagonal`: the row
  identity from the covariance `T'(g_B ·, Φ ·) = diag(ε_B) (1 ⊗ S) T (1 ⊗ S') diag(ε_g)` of the
  rows and of the barred rows `C⁻¹ T C`.
* `unitLabelsOver_blockSymm`, `chamberNeighbor_chamberSiteAct_blockSymm`: the unit labels and the
  last bond under the block symmetries.
* **`reconstructionSubstitutionMap_comp_firstLatticeSubst_blockSymm_add_seam`**: for odd `L`, the
  block symmetry `g = blockSymm (L^k) r a`, `g Y = Y'`, `A = φ_g* A'`, an even spin intertwiner
  `S S' = 1` of `r`, `C C' = 1` and the antiperiodic character `e^{i q α {ν}} = -1`,
  `sub_{Y', A' + A_χ} ∘ a_g = a_g ∘ sub_{Y, A + A_χ}` with
  `a_g = firstLatticeSubst g_B ε_{g_B} g ε_g ![S', c (C' S' C)]` (any scalar `c`; `ε` =
  `latticeSymmetrySign`, the antiperiodic signs): the generator form of `hsub` at the source
  signs (from `submatrix_reconstructionInC_blockSymm_add_seam`,
  `submatrix_reconstructionOutC_blockSymm_add_seam`, at `A` and at `-A` with the seam of `-α`).
* `ExteriorAlgebra.map_prodMap_id_map_prodMap`, `cochain_add_seam_add`,
  **`map_prodMap_reconstructionSubstitutionMap_blockSymm_add_seam`**: the premise `hsub` itself at
  the substitutions of `chamberFiniteActivity` at the pair `(𝒜 + A_χ, 𝒞)` read by `E_k^#` and at the
  moved pair `(g 𝒜 + A_χ, g 𝒞)`, for `a = map (h × a_g)` and any `h` on the fluctuation generators.
* `isLatticeCovariant_univ_localInteraction_of_mem_chamberActivitySpace`: the local terms of the
  normalized remainder of `𝓔 ∈ K_k^{x,ℂ}` are covariant at every connection pair (the input of
  `hI`, at the photon pairs `(𝒜, 𝒞)` that `E_k^#` reads at the antiperiodic character).
* `map_firstLatticeSubst_gaussianForm_fromBlocks` (with `submatrix_diagonal_mul`,
  `submatrix_diagonal_mul_mul_transpose`): `a_g` on the unit bilinears `gaussianForm (D ⊕ 0)` of
  `G₁` — the algebraic step of `hG` for `G₁`.
* `submatrix_diagonal_mul_one_kronecker_transpose_mul_eq`,
  **`map_firstLatticeSubst_gaussianForm_weakenedDiracCell_blockSymm_add_seam`**: `a_g` carries the
  bilinear `⟨Ψ̄, M_k(X, 𝒜 + A_χ) Ψ⟩` of `G₁` at FBM1's source frame to `⟨Ψ̄, M_k(g X, g 𝒜 + A_χ) Ψ⟩`
  for the cube symmetry `g = blockSymm (L^k M) r t`, `a_g = firstLatticeSubst g_B ε_{g_B} g ε
  ![S', M₁]` (`M₁ᵀ = S`): the covariance of `M_k` at the seam-shifted connection
  (`weakenedDiracPrimitive_chamber_pullback_blockSymm_add_seam`), the unit signs cancelling the
  `±1` twist. The photon covariance of the second term of `G₁` (`Z(s')`) is the premise of the
  assembly (`weakenedBasisFluctuation_boxSignedPerm`).
* **`weakenedFirstFamily_zero_finsetCongr_blockSymm_add_seam`**: the premise `hG` of
  `finiteActivity_finsetCongr` for `G₁` itself, `G₁'(g X, σ) = a_g G₁(X, σ ∘ ψ)` at the pairs
  `(𝒜 + A_χ, 𝒞)` and `(g 𝒜 + A_χ, g 𝒞)`, for photon fields with `Z'(s') = g Z(s' ∘ ψ)`.
* `diagonal_firstLeg_eq_fromBlocks`, `shiftBlock_mul_transpose_firstLatticeMatrix`,
  `firstLatticeSubst_comp_pairMap_shiftRows`: `a_g ∘ shift_J = shift_{J'} ∘ a_g` for the sharp
  shifts `J = fromBlocks 0 0 E 0` of `G₂`, `G₃` (rows on the activity legs) under the covariance
  `E (1 ⊗ M_ω) diag(ε_u) = K_act diag(ε ∘ legSite) E'(g̃ ·, ρ ·)` — the algebraic step of `hG` for
  `G₂`, `G₃`.
* `Int.negOnePow_sum`, `exp_mul_intCast_of_exp_eq_neg_one`, `pairTransport_add`,
  `pairTransport_seam_latticeProj`, `pairTransport_seam_smul`,
  **`pairTransport_connectionAct_add_seam`**: at the antiperiodic character the pair transports
  of the seam-shifted connection are covariant up to the antiperiodic signs,
  `U_{g B + A_χ}(g c, g c') = ε_g(c) ε_g(c') U_{B + A_χ}(c, c')` (pairs without a tie).
* `submatrix_holderQuotient_mul`, `two_mul_natAbs_valMinAbs_lt_of_holderPair`,
  `mul_one_kronecker_mul_diagonal_eq_of_eq`, `evalMatrix_transpose_mul_firstLatticeMatrix`,
  `one_kronecker_firstLegChart_mul_fromBlocks_mul`, `conj_shiftBlock_mul_firstLatticeMatrix`,
  `firstLatticeSubst_comp_pairMap_shiftRows_conj`: the evaluated rows `(H, δ_U H)` and the
  conjugated (barred) shift blocks under the lattice substitution.
* **`transpose_evalMatrix_weakenedMeanField_mul_blockSymm_add_seam`**,
  `transpose_evalMatrix_sub_weakenedMeanField_mul_blockSymm_add_seam`,
  **`firstLatticeSubst_comp_pairMap_shiftRows_weakenedSharpShift_blockSymm_add_seam`**: the
  premise `hE` for FBM1's `J_k^#` and `J̄_k^#` at the source frame and the seam-shifted
  connection, and `a_g ∘ shift_{J^#} = shift_{J'^#} ∘ a_g`.
* `ExteriorAlgebra.map_map_eq_of_comp_eq`,
  **`weakenedFirstFamily_one_finsetCongr_blockSymm_add_seam`**,
  **`weakenedFirstFamily_two_finsetCongr_blockSymm_add_seam`**: the premise `hG` for `G₂`, `G₃`
  (reductions: the spin intertwiner, the photon covariance `hZ`, the relabelling `hψ` of the
  fermion cube parameters and the lattice clauses of `𝓔`, `y` at the seam-shifted pairs are
  premises).
* `connectionAct_linkMap`, **`exists_weakenedBasisFluctuation_boxSignedPerm_eq_connectionAct`**,
  `exists_weakenedBasisFluctuation_boxSignedPerm_hZ`: the photon premise `hZ` of `G₁`–`G₃` at the
  source's block-axial basis (simultaneous eigenvectors of the coordinate reflections, adapted to
  NLM1's coordinate sign changes): `Z'(σ_inl) = g Z((σ ∘ ψ)_inl)` with `Z' = Z(·; σ_g z)`.
* `siteSpinMatrix_eq_submatrix`, `diagonal_sumElim_submatrix_sumCongr`,
  `siteSpinMatrix_mul_fromCols_eq`, `pairMap_siteSpinMatrix_comp_pairMap_fromCols`,
  `map_prodMap_fluctuationShift_pairMap_fromCols`: the premise `hshift` for fluctuation fields
  `fromCols 0 E` from the covariance of their evaluated rows, with
  `h = pairMap (siteSpinMatrix ρ ε_u M₀) (siteSpinMatrix ρ ε_u M₁)` on the fluctuation generators.
* `transpose_evalMatrix_mul_blockSymm_add_seam_of_mul_eq`, `mul_eq_diagonal_mul_of_eq`,
  `transpose_evalMatrix_barWeakenedMeanField_eq`,
  `transpose_evalMatrix_weakenedMeanField_mul_weakenedCovariance_blockSymm_add_seam`,
  **`pairMap_siteSpinMatrix_comp_pairMap_weakenedFluctuationField_blockSymm_add_seam`**: FBM1's
  `W_k^# = H_k^# Γ_k`, `W̄_k^# = H̄_k^#` at the source frame and the seam-shifted connection,
  `h ∘ (W^#, W̄^#) = (W'^#, W̄'^#) ∘ a_g` (reduction: the spin intertwiner is a premise).

## References

* [NL1] *Nonlinear renormalization step* (QED3.tex at 31a47c5), prop:rgnl-symmetries.
* [RN1] *Relevant extraction and contraction of local interactions*, §2.2.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm
open scoped Kronecker

namespace AbelianGauge.Extraction

section SpinPair

variable {s : Type*} [Fintype s]

/-- **The spin–bar substitution as a pair substitution**: `legSpinSubst e 1 M` is
`pairMap K₀ᵀ K₁ᵀ`, `K_ω = 1 ⊗ M ω` read through the spin chart `e`. -/
theorem legSpinSubst_eq_pairMap {L Λ : Type*} [Fintype L] [Finite Λ] [DecidableEq Λ]
    (e : L ≃ Λ × s) (M : Fin 2 → Matrix s s ℂ) :
    legSpinSubst e 1 M = pairMap (((1 : Matrix Λ Λ ℂ) ⊗ₖ M 0).submatrix e e)ᵀ
      (((1 : Matrix Λ Λ ℂ) ⊗ₖ M 1).submatrix e e)ᵀ := by
  have hp : ∀ (P Q : Matrix L L ℂ) (v : L ×ₗ Fin 2 → ℂ) (c : Fin 2) (k : L),
      pairMap P Q v (toLex (k, c)) = ∑ j, ![P, Q] c k j * v (toLex (j, c)) := fun P Q v c k ↦ by
    simp only [pairMap, mulVecLin_apply, mulVec, dotProduct, reindex_apply, submatrix_apply,
      blockDiagonal_apply, Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp toLex]
    fin_cases c <;> simp [Fintype.sum_prod_type]
  refine LinearMap.ext fun v ↦ funext fun g ↦ ?_
  obtain ⟨⟨ξ, ω⟩, rfl⟩ := toLex.surjective g
  have h1 : ∀ c : Fin 2, (Equiv.symm (1 : Equiv.Perm (Fin 2))) c = c := fun _ ↦ rfl
  rw [legSpinSubst_apply_eq_sum, hp]
  fin_cases ω <;> simp [transpose_apply, h1]

end SpinPair

section PairMapForm

variable {N sc : ℕ} {s B₁ : Type*} [Fintype s] [DecidableEq s] [Fintype B₁] [DecidableEq B₁]
  [NeZero N] [LinearOrder (FirstLeg N sc s B₁)]

omit [DecidableEq s] [DecidableEq B₁] in
/-- **The relabelling of the first-localization generators as a pair substitution**:
`e_{(ξ, ω)} ↦ f(ξ) e_{(σ ξ, ω)}` is `pairMap Π Π` with `Π = diag(f)(σ⁻¹ ·, ·)`. -/
theorem monomialSubst_firstGenAct_eq_pairMap (ρ : B₁ ≃ B₁) (g : AffineSignedPerm (Fin 3))
    (f : FirstLeg N sc s B₁ → ℂ) :
    monomialSubst (firstGenAct ρ g) (fun j ↦ f (ofLex j).1) =
      pairMap ((diagonal f).submatrix (firstLegAct ρ g).symm id)
        ((diagonal f).submatrix (firstLegAct ρ g).symm id) := by
  have hs : ∀ ξ k : FirstLeg N sc s B₁, (diagonal f).submatrix (firstLegAct ρ g).symm id k ξ =
      if k = firstLegAct ρ g ξ then f ξ else 0 := fun ξ k ↦ by
    rw [submatrix_apply, id_eq, diagonal_apply]
    by_cases h : k = firstLegAct ρ g ξ
    · subst h
      simp
    · have h' : (firstLegAct ρ g).symm k ≠ ξ := fun h' ↦ h (by rw [← h', Equiv.apply_symm_apply])
      simp [h, h']
  refine Module.Basis.ext (Pi.basisFun ℂ (FirstLeg N sc s B₁ ×ₗ Fin 2)) fun j ↦ ?_
  obtain ⟨⟨ξ, c⟩, rfl⟩ := toLex.surjective j
  rw [monomialSubst_basisFun, Pi.basisFun_apply, Pi.basisFun_apply]
  fin_cases c
  · simp only [Fin.zero_eta, Fin.isValue, pairMap_single_zero, hs, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ofLex_toLex]
    rfl
  · simp only [Fin.mk_one, Fin.isValue, pairMap_single_one, hs, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ofLex_toLex]
    rfl

omit [DecidableEq s] in
/-- **RN1's lattice substitution of the first-localization generators as a pair substitution**:
`firstLatticeSubst ρ ε_u g ε M = pairMap (Π K₀ᵀ) (Π K₁ᵀ)`, `Π = diag(λ)(σ⁻¹ ·, ·)` the signed
relabelling of the legs (`σ = firstLegAct ρ g`, `λ = ε_u` on the unit legs and `ε ∘ legSite` on
the chamber legs) and `K_ω = 1 ⊗ M ω` read through `firstLegChart`. -/
theorem firstLatticeSubst_eq_pairMap (ρ : B₁ ≃ B₁) (εu : B₁ → ℂ) (g : AffineSignedPerm (Fin 3))
    (ε : (Fin 3 → ZMod N) → ℂ) (M : Fin 2 → Matrix s s ℂ) :
    firstLatticeSubst ρ εu g ε M = pairMap
      ((diagonal (Sum.elim (fun b : B₁ × s ↦ εu b.1) fun ξ : ActivityLeg N sc s ↦
          ε (legSite ξ))).submatrix (firstLegAct ρ g).symm id *
        (((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
          (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ M 0).submatrix firstLegChart
            firstLegChart)ᵀ)
      ((diagonal (Sum.elim (fun b : B₁ × s ↦ εu b.1) fun ξ : ActivityLeg N sc s ↦
          ε (legSite ξ))).submatrix (firstLegAct ρ g).symm id *
        (((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
          (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ M 1).submatrix firstLegChart
            firstLegChart)ᵀ) := by
  rw [firstLatticeSubst, monomialSubst_firstGenAct_eq_pairMap ρ g
    (Sum.elim (fun b : B₁ × s ↦ εu b.1) fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)),
    legSpinSubst_eq_pairMap, pairMap_comp_pairMap]

end PairMapForm

section RowsAlgebra

variable {N sc : ℕ} {s B₁ : Type*} [Fintype s] [DecidableEq s] [Fintype B₁] [DecidableEq B₁]
  [NeZero N] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))

omit [DecidableEq s] in
/-- **The substitution rows under the spin matrices on the right**:
`R (1 ⊗ M) = rows(T₁ (1 ⊗ M), T₂ (1 ⊗ M))` (the spin factor passes the boundary-pair selection,
which keeps the spin). -/
theorem substitutionRows_mul_firstLegKronecker (M : Matrix s s ℂ)
    (T₁ T₂ : Matrix (B₁ × s) (ChamberSite N × s) ℂ) :
    substitutionRows (sc := sc) p T₁ T₂ *
        ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
          (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ M).submatrix firstLegChart
          firstLegChart =
      substitutionRows p (T₁ * ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ M))
        (T₂ * ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ M)) := by
  rw [submatrix_firstLegChart_one_kronecker, substitutionRows_eq_fromBlocks,
    substitutionRows_eq_fromBlocks, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1
  ext a ξ
  rcases ξ with c | πα
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, kroneckerMap_apply, Matrix.one_apply]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply]

omit [DecidableEq s] in
/-- **The substitution rows under the spin matrices on the left**:
`(1 ⊗ M) R = rows((1 ⊗ M) T₁, (1 ⊗ M) T₂)`. -/
theorem firstLegKronecker_mul_substitutionRows (M : Matrix s s ℂ)
    (T₁ T₂ : Matrix (B₁ × s) (ChamberSite N × s) ℂ) :
    ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
          (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ M).submatrix firstLegChart
          firstLegChart * substitutionRows (sc := sc) p T₁ T₂ =
      substitutionRows p (((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M) * T₁) (((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M) * T₂) := by
  rw [submatrix_firstLegChart_one_kronecker, substitutionRows_eq_fromBlocks,
    substitutionRows_eq_fromBlocks, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]
  congr 1
  ext a ξ
  rcases ξ with c | πα
  · simp [Matrix.mul_apply]
  · simp only [Matrix.mul_apply, of_apply, Sum.elim_inr]
    split_ifs <;> simp

omit [DecidableEq B₁] in
/-- **The substitution rows under the signs of the columns**: for the signs `ε_u` of the unit
legs and `ε ∘ legSite` of the chamber legs, `R diag = rows(T₁ diag(ε), T₂ diag(ε))`. -/
theorem substitutionRows_mul_diagonal [LinearOrder (FirstLeg N sc s B₁)] (εu : B₁ → ℂ)
    (ε : (Fin 3 → ZMod N) → ℂ) (T₁ T₂ : Matrix (B₁ × s) (ChamberSite N × s) ℂ) :
    substitutionRows (sc := sc) p T₁ T₂ * diagonal (Sum.elim (fun b : B₁ × s ↦ εu b.1)
        fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) =
      substitutionRows p (T₁ * diagonal fun v : ChamberSite N × s ↦ ε v.1.1)
        (T₂ * diagonal fun v : ChamberSite N × s ↦ ε v.1.1) := by
  ext j k
  rcases j with a | ξ <;> rcases k with b | c | πα
  · simp [substitutionRows, mul_diagonal]
  · simp [substitutionRows, mul_diagonal, legSite]
  · simp only [substitutionRows, mul_diagonal, of_apply, Sum.elim_inl, Sum.elim_inr, legSite]
    split_ifs <;> simp
  all_goals simp [substitutionRows, mul_diagonal]

/-- **The substitution rows under the signs of the rows**:
`diag R = rows(diag(ε_u) T₁, diag(ε_u) T₂)`. -/
theorem diagonal_mul_substitutionRows [LinearOrder (FirstLeg N sc s B₁)] (εu : B₁ → ℂ)
    (ε : (Fin 3 → ZMod N) → ℂ) (T₁ T₂ : Matrix (B₁ × s) (ChamberSite N × s) ℂ) :
    diagonal (Sum.elim (fun b : B₁ × s ↦ εu b.1) fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) *
        substitutionRows (sc := sc) p T₁ T₂ =
      substitutionRows p (diagonal (fun e : B₁ × s ↦ εu e.1) * T₁)
        (diagonal (fun e : B₁ × s ↦ εu e.1) * T₂) := by
  ext j k
  rcases j with a | ξ <;> rcases k with b | c | πα
  · simp [substitutionRows, diagonal_mul]
  · simp [substitutionRows, diagonal_mul]
  · simp only [substitutionRows, diagonal_mul, of_apply, Sum.elim_inl, Sum.elim_inr]
    split_ifs <;> simp
  all_goals simp [substitutionRows, diagonal_mul]

omit [Fintype s] [DecidableEq s] [Fintype B₁] [DecidableEq B₁] [NeZero N] in
/-- **The substitution rows under the relabelling of the legs**: if the last bond is covariant,
`R'(σ ·, σ ·) = rows(T₁'(ρ ·, g̃ ·), T₂'(ρ ·, g̃ ·))`, `σ = firstLegAct ρ g`. -/
theorem submatrix_substitutionRows (ρ : B₁ ≃ B₁) (g : AffineSignedPerm (Fin 3))
    (hnb : ∀ x, chamberNeighbor p (chamberSiteAct g x) (Fin.last 3) =
      chamberSiteAct g (chamberNeighbor p x (Fin.last 3)))
    (T₁ T₂ : Matrix (B₁ × s) (ChamberSite N × s) ℂ) :
    (substitutionRows (sc := sc) p T₁ T₂).submatrix (firstLegAct ρ g) (firstLegAct ρ g) =
      substitutionRows p
        (T₁.submatrix (ρ.prodCongr (Equiv.refl s)) ((chamberSiteAct g).prodCongr (Equiv.refl s)))
        (T₂.submatrix (ρ.prodCongr (Equiv.refl s))
          ((chamberSiteAct g).prodCongr (Equiv.refl s))) := by
  ext j k
  rcases j with a | ξ <;> rcases k with b | c | πα
  · rfl
  · rfl
  · simp only [submatrix_apply, firstLegAct, legAct, Equiv.sumCongr_apply, Sum.map_inl,
      Sum.map_inr, Equiv.prodCongr_apply, Prod.map, substitutionRows, of_apply, Sum.elim_inl,
      Sum.elim_inr, Equiv.refl_apply, holderPairAct_apply_val, hnb,
      EmbeddingLike.apply_eq_iff_eq]
  all_goals rfl

end RowsAlgebra

section Intertwining

variable {N sc : ℕ} {s B₁ : Type*} [Fintype s] [DecidableEq s] [Fintype B₁] [DecidableEq B₁]
  [NeZero N] [LinearOrder (FirstLeg N sc s B₁)] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))

omit [DecidableEq s] in
/-- **The matrix of `a_g` meets only matching sites** (through `firstLegChart`). -/
theorem firstLatticeMatrix_ne_zero (ρ : B₁ ≃ B₁) (εu : B₁ → ℂ) (g : AffineSignedPerm (Fin 3))
    (ε : (Fin 3 → ZMod N) → ℂ) (M : Matrix s s ℂ) (l j : FirstLeg N sc s B₁)
    (h : ((diagonal (Sum.elim (fun b : B₁ × s ↦ εu b.1) fun ξ : ActivityLeg N sc s ↦
          ε (legSite ξ))).submatrix (firstLegAct ρ g).symm id *
        (((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
          (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ M).submatrix firstLegChart
            firstLegChart)ᵀ) l j ≠ 0) :
    (firstLegChart j).1 = (firstLegChart ((firstLegAct ρ g).symm l)).1 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [submatrix_apply, id_eq, diagonal_apply] at hi
  split_ifs at hi with hil
  · rw [transpose_apply, submatrix_apply, kroneckerMap_apply, Matrix.one_apply] at hi
    split_ifs at hi with hji
    · rw [hji, hil]
    · simp at hi
  · simp at hi

/-- **The signed relabelling on the right**: `X diag(f)(σ⁻¹ ·, ·)ᵀ = (X diag(f))(·, σ⁻¹ ·)`. -/
theorem mul_transpose_submatrix_diagonal {κ κ' : Type*} [Fintype κ] [DecidableEq κ]
    (σ : κ ≃ κ) (f : κ → ℂ) (X : Matrix κ' κ ℂ) :
    X * ((diagonal f).submatrix σ.symm id)ᵀ = (X * diagonal f).submatrix id σ.symm := by
  ext i j
  simp [Matrix.mul_apply, diagonal_apply]

/-- **The signed relabelling on the left**: `diag(f)(σ⁻¹ ·, ·)ᵀ Y = diag(f) Y(σ ·, ·)`. -/
theorem transpose_submatrix_diagonal_mul {κ κ' : Type*} [Fintype κ] [DecidableEq κ]
    (σ : κ ≃ κ) (f : κ → ℂ) (Y : Matrix κ κ' ℂ) :
    ((diagonal f).submatrix σ.symm id)ᵀ * Y = diagonal f * Y.submatrix σ id := by
  ext i k
  simp [Matrix.mul_apply, diagonal_apply, Equiv.eq_symm_apply]

/-- **The rows intertwined by `a_g`** (the premise `hT` of
`ExteriorAlgebra.pairMap_substRows_comp_pairMap` at `P = Π Kᵀ`): if the row families satisfy
`T (1 ⊗ M) diag(ε) = (1 ⊗ M) diag(ε_u) T'(ρ ·, g̃ ·)` and the last bond is covariant, then
`R Pᵀ = Pᵀ R'` for the substitution rows `R`, `R'`. -/
theorem substitutionRows_mul_transpose_firstLatticeMatrix (ρ : B₁ ≃ B₁) (εu : B₁ → ℂ)
    (g : AffineSignedPerm (Fin 3)) (ε : (Fin 3 → ZMod N) → ℂ) (M : Matrix s s ℂ)
    (hnb : ∀ x, chamberNeighbor p (chamberSiteAct g x) (Fin.last 3) =
      chamberSiteAct g (chamberNeighbor p x (Fin.last 3)))
    {T₁ T₂ T₁' T₂' : Matrix (B₁ × s) (ChamberSite N × s) ℂ}
    (hT₁ : T₁ * ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ M) *
        diagonal (fun v : ChamberSite N × s ↦ ε v.1.1) =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M) * diagonal (fun e : B₁ × s ↦ εu e.1) *
        T₁'.submatrix (ρ.prodCongr (Equiv.refl s)) ((chamberSiteAct g).prodCongr (Equiv.refl s)))
    (hT₂ : T₂ * ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ M) *
        diagonal (fun v : ChamberSite N × s ↦ ε v.1.1) =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M) * diagonal (fun e : B₁ × s ↦ εu e.1) *
        T₂'.submatrix (ρ.prodCongr (Equiv.refl s))
          ((chamberSiteAct g).prodCongr (Equiv.refl s))) :
    substitutionRows (sc := sc) p T₁ T₂ *
        ((diagonal (Sum.elim (fun b : B₁ × s ↦ εu b.1) fun ξ : ActivityLeg N sc s ↦
          ε (legSite ξ))).submatrix (firstLegAct ρ g).symm id *
        (((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
          (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ M).submatrix firstLegChart
            firstLegChart)ᵀ)ᵀ =
      ((diagonal (Sum.elim (fun b : B₁ × s ↦ εu b.1) fun ξ : ActivityLeg N sc s ↦
          ε (legSite ξ))).submatrix (firstLegAct ρ g).symm id *
        (((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
          (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ M).submatrix firstLegChart
            firstLegChart)ᵀ)ᵀ * substitutionRows p T₁' T₂' := by
  set K := ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
    (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ M).submatrix firstLegChart firstLegChart
    with hK
  set D := diagonal (Sum.elim (fun b : B₁ × s ↦ εu b.1) fun ξ : ActivityLeg N sc s ↦
    ε (legSite ξ)) with hD
  have key : substitutionRows (sc := sc) p T₁ T₂ * K * D =
      K * (D * (substitutionRows p T₁' T₂').submatrix (firstLegAct ρ g) (firstLegAct ρ g)) := by
    rw [hK, hD, substitutionRows_mul_firstLegKronecker, substitutionRows_mul_diagonal, hT₁, hT₂,
      submatrix_substitutionRows p ρ g hnb, diagonal_mul_substitutionRows p εu ε,
      firstLegKronecker_mul_substitutionRows, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [transpose_mul, transpose_transpose]
  calc substitutionRows (sc := sc) p T₁ T₂ * (K * (D.submatrix (firstLegAct ρ g).symm id)ᵀ)
      = (substitutionRows (sc := sc) p T₁ T₂ * K * D).submatrix id (firstLegAct ρ g).symm := by
        rw [← Matrix.mul_assoc, hD, mul_transpose_submatrix_diagonal]
    _ = K * (D * (substitutionRows p T₁' T₂').submatrix (firstLegAct ρ g) id) := by
        rw [key]
        ext i j
        simp only [submatrix_apply, Matrix.mul_apply, id, Equiv.apply_symm_apply]
    _ = K * (D.submatrix (firstLegAct ρ g).symm id)ᵀ * substitutionRows p T₁' T₂' := by
        rw [Matrix.mul_assoc, hD, transpose_submatrix_diagonal_mul]

/-- **RN1's lattice substitution intertwines the local substitutions** (the generator form of the
premise `hsub` of `finiteActivity_finsetCongr`): if the substituted labels move by `ρ` (with any
spin), the last bond is covariant and the four row families satisfy
`T (1 ⊗ M_ω) diag(ε) = (1 ⊗ M_ω) diag(ε_u) T'(ρ ·, g̃ ·)` on the bar `ω`, then
`sub' ∘ a_g = a_g ∘ sub` for `a_g = firstLatticeSubst ρ ε_u g ε ![M₀, M₁]`
(`ExteriorAlgebra.pairMap_substRows_comp_pairMap` at the pair form
`firstLatticeSubst_eq_pairMap`). -/
theorem localSubstitutionMap_comp_firstLatticeSubst (ρ : B₁ ≃ B₁) (εu : B₁ → ℂ)
    (g : AffineSignedPerm (Fin 3)) (ε : (Fin 3 → ZMod N) → ℂ) (M₀ M₁ : Matrix s s ℂ)
    {U U' : Finset (B₁ × s)} (hU : ∀ b β γ, (b, β) ∈ U ↔ (ρ b, γ) ∈ U')
    (hnb : ∀ x, chamberNeighbor p (chamberSiteAct g x) (Fin.last 3) =
      chamberSiteAct g (chamberNeighbor p x (Fin.last 3)))
    {T₁ T₂ T₁b T₂b T₁' T₂' T₁b' T₂b' : Matrix (B₁ × s) (ChamberSite N × s) ℂ}
    (hT₁ : T₁ * ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ M₀) *
        diagonal (fun v : ChamberSite N × s ↦ ε v.1.1) =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M₀) * diagonal (fun e : B₁ × s ↦ εu e.1) *
        T₁'.submatrix (ρ.prodCongr (Equiv.refl s)) ((chamberSiteAct g).prodCongr (Equiv.refl s)))
    (hT₂ : T₂ * ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ M₀) *
        diagonal (fun v : ChamberSite N × s ↦ ε v.1.1) =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M₀) * diagonal (fun e : B₁ × s ↦ εu e.1) *
        T₂'.submatrix (ρ.prodCongr (Equiv.refl s)) ((chamberSiteAct g).prodCongr (Equiv.refl s)))
    (hT₁b : T₁b * ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ M₁) *
        diagonal (fun v : ChamberSite N × s ↦ ε v.1.1) =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M₁) * diagonal (fun e : B₁ × s ↦ εu e.1) *
        T₁b'.submatrix (ρ.prodCongr (Equiv.refl s)) ((chamberSiteAct g).prodCongr (Equiv.refl s)))
    (hT₂b : T₂b * ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ M₁) *
        diagonal (fun v : ChamberSite N × s ↦ ε v.1.1) =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M₁) * diagonal (fun e : B₁ × s ↦ εu e.1) *
        T₂b'.submatrix (ρ.prodCongr (Equiv.refl s)) ((chamberSiteAct g).prodCongr (Equiv.refl s))) :
    localSubstitutionMap (sc := sc) p U' T₁' T₂' T₁b' T₂b' ∘ₗ
        firstLatticeSubst ρ εu g ε ![M₀, M₁] =
      firstLatticeSubst ρ εu g ε ![M₀, M₁] ∘ₗ localSubstitutionMap p U T₁ T₂ T₁b T₂b := by
  have hP : ∀ (Mω : Matrix s s ℂ) (j l : FirstLeg N sc s B₁),
      ((diagonal (Sum.elim (fun b : B₁ × s ↦ εu b.1) fun ξ : ActivityLeg N sc s ↦
          ε (legSite ξ))).submatrix (firstLegAct ρ g).symm id *
        (((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
          (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ Mω).submatrix firstLegChart
            firstLegChart)ᵀ) l j ≠ 0 →
      (j ∈ U.map Function.Embedding.inl ↔ l ∈ U'.map Function.Embedding.inl) := by
    intro Mω j l h
    have hjl := firstLatticeMatrix_ne_zero ρ εu g ε Mω l j h
    obtain ⟨i, rfl⟩ := (firstLegAct ρ g).surjective l
    rw [Equiv.symm_apply_apply] at hjl
    rcases j with ⟨b, β⟩ | ξ <;> rcases i with ⟨b', β'⟩ | ξ'
    · simp only [firstLegChart_inl, Sum.inl.injEq] at hjl
      subst hjl
      simpa [firstLegAct] using hU b β β'
    · rcases ξ' with ξ' | ξ' <;>
        simp [firstLegChart_inr_inl, firstLegChart_inr_inr, firstLegChart_inl] at hjl
    · rcases ξ with ξ | ξ <;>
        simp [firstLegChart_inr_inl, firstLegChart_inr_inr, firstLegChart_inl] at hjl
    · simp [firstLegAct]
  rw [firstLatticeSubst_eq_pairMap, show (![M₀, M₁] : Fin 2 → Matrix s s ℂ) 0 = M₀ from rfl,
    show (![M₀, M₁] : Fin 2 → Matrix s s ℂ) 1 = M₁ from rfl]
  unfold localSubstitutionMap
  exact pairMap_substRows_comp_pairMap (hP M₀) (hP M₁)
    (fun j _ k ↦ congrFun (congrFun (substitutionRows_mul_transpose_firstLatticeMatrix p ρ εu g ε
      M₀ hnb hT₁ hT₂) j) k)
    (fun j _ k ↦ congrFun (congrFun (substitutionRows_mul_transpose_firstLatticeMatrix p ρ εu g ε
      M₁ hnb hT₁b hT₂b) j) k)


/-- **The signed relabelling on the left**: `diag(f)(σ⁻¹ ·, ·) Y = (diag(f) Y)(σ⁻¹ ·, ·)`. -/
theorem submatrix_diagonal_mul {κ κ' : Type*} [Fintype κ] [DecidableEq κ]
    (σ : κ ≃ κ) (f : κ → ℂ) (Y : Matrix κ κ' ℂ) :
    (diagonal f).submatrix σ.symm id * Y = (diagonal f * Y).submatrix σ.symm id := by
  ext i j
  simp [Matrix.mul_apply, diagonal_apply]

/-- **A conjugation by the signed relabelling**:
`(Π Y Πᵀ)(i, j) = f(σ⁻¹ i) Y(σ⁻¹ i, σ⁻¹ j) f(σ⁻¹ j)` for `Π = diag(f)(σ⁻¹ ·, ·)`. -/
theorem submatrix_diagonal_mul_mul_transpose {κ : Type*} [Fintype κ] [DecidableEq κ]
    (σ : κ ≃ κ) (f : κ → ℂ) (Y : Matrix κ κ ℂ) :
    (diagonal f).submatrix σ.symm id * Y * ((diagonal f).submatrix σ.symm id)ᵀ =
      of fun i j ↦ f (σ.symm i) * Y (σ.symm i) (σ.symm j) * f (σ.symm j) := by
  rw [mul_transpose_submatrix_diagonal, submatrix_diagonal_mul]
  ext i j
  simp [mul_diagonal, diagonal_mul]

/-- **RN1's lattice substitution on a bilinear of the unit generators** (the algebraic step of
the premise `hG` of `finiteActivity_finsetCongr` for NLM1's `G₁`, eq:rgnl-G1, `G₁ = ⟨Ψ̄, M(X, B)
Ψ⟩ - ⟨Ψ̄, M(X, B + Z) Ψ⟩` on the unit labels): `a_g` carries `gaussianForm (D ⊕ 0)` to
`gaussianForm (D' ⊕ 0)`, `D' = (diag(ε_u) (1 ⊗ M₁)ᵀ D (1 ⊗ M₀) diag(ε_u))(ρ⁻¹ ·, ρ⁻¹ ·)`
(`map_pairMap_gaussianForm` at `firstLatticeSubst_eq_pairMap`). Hence `hG` for `G₁` reduces to the
covariance `M(φ X, B')(ρ ·, ρ ·) = diag(ε_u) (1 ⊗ M₁)ᵀ M(X, B) (1 ⊗ M₀) diag(ε_u)` of the local
Dirac primitive, proved at the chamber data in
`map_firstLatticeSubst_gaussianForm_weakenedDiracCell_blockSymm_add_seam`. -/
theorem map_firstLatticeSubst_gaussianForm_fromBlocks (ρ : B₁ ≃ B₁) (εu : B₁ → ℂ)
    (g : AffineSignedPerm (Fin 3)) (ε : (Fin 3 → ZMod N) → ℂ) (M₀ M₁ : Matrix s s ℂ)
    (D : Matrix (B₁ × s) (B₁ × s) ℂ) :
    map (firstLatticeSubst ρ εu g ε ![M₀, M₁])
        (gaussianForm (fromBlocks D 0 0 0 : Matrix (FirstLeg N sc s B₁) (FirstLeg N sc s B₁) ℂ)) =
      gaussianForm (fromBlocks ((diagonal (fun e : B₁ × s ↦ εu e.1) *
          (((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M₁)ᵀ * D * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M₀)) *
          diagonal (fun e : B₁ × s ↦ εu e.1)).submatrix (ρ.symm.prodCongr (Equiv.refl s))
          (ρ.symm.prodCongr (Equiv.refl s))) 0 0 0 :
        Matrix (FirstLeg N sc s B₁) (FirstLeg N sc s B₁) ℂ) := by
  have key : (((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
      (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ M₁).submatrix firstLegChart
        firstLegChart)ᵀ * (fromBlocks D 0 0 0 : Matrix (FirstLeg N sc s B₁) _ ℂ) *
      ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
      (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ M₀).submatrix firstLegChart
        firstLegChart =
      fromBlocks (((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M₁)ᵀ * D * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M₀)) 0 0 0 := by
    rw [submatrix_firstLegChart_one_kronecker, submatrix_firstLegChart_one_kronecker,
      fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, transpose_zero]
  rw [firstLatticeSubst_eq_pairMap, map_pairMap_gaussianForm,
    show (![M₀, M₁] : Fin 2 → Matrix s s ℂ) 0 = M₀ from rfl,
    show (![M₀, M₁] : Fin 2 → Matrix s s ℂ) 1 = M₁ from rfl]
  congr 1
  rw [transpose_mul, transpose_transpose,
    show ∀ (A B C D' E : Matrix (FirstLeg N sc s B₁) (FirstLeg N sc s B₁) ℂ),
      A * B * C * (D' * E) = A * (B * C * D') * E from fun _ _ _ _ _ ↦ by
        simp only [Matrix.mul_assoc],
    key, submatrix_diagonal_mul_mul_transpose]
  ext i j
  rcases i with x | ξ <;> rcases j with y | ξ'
  · simp [firstLegAct, Equiv.prodCongr_symm, mul_diagonal, diagonal_mul]
  all_goals simp [firstLegAct]

end Intertwining

section ShiftIntertwining

variable {N sc : ℕ} {s B₁ : Type*} [Fintype s] [DecidableEq s] [Fintype B₁] [DecidableEq B₁]
  [NeZero N] [LinearOrder (FirstLeg N sc s B₁)]

omit [Fintype s] [Fintype B₁] [NeZero N] in
/-- **The signs of the first-localization legs in blocks**:
`diag(f_u ⊕ f_c) = diag(f_u) ⊕ diag(f_c)`. -/
theorem diagonal_firstLeg_eq_fromBlocks (fu : B₁ × s → ℂ)
    (fc : ActivityLeg N sc s → ℂ) :
    (diagonal (Sum.elim fu fc) : Matrix (FirstLeg N sc s B₁) (FirstLeg N sc s B₁) ℂ) =
      fromBlocks (diagonal fu) 0 0 (diagonal fc) := by
  ext i j
  rcases i with a | ξ <;> rcases j with b | ξ'
  · by_cases h : a = b <;> simp [h]
  · simp
  · simp
  · by_cases h : ξ = ξ' <;> simp [h]

/-- **The shift rows intertwined by `a_g`** (the premise `hT` of
`ExteriorAlgebra.transpose_mul_shiftRows` at `G = (Π Kᵀ)ᵀ`, for the sharp shifts
`J = fromBlocks 0 0 E 0` of NLM1's `G₂`, `G₃`, rows on the activity legs and columns on the unit
labels): if `E (1 ⊗ M) diag(ε_u) = K_act diag(ε ∘ legSite) E'(g̃ ·, ρ ·)`, then `J Pᵀ = Pᵀ J'`. -/
theorem shiftBlock_mul_transpose_firstLatticeMatrix (ρ : B₁ ≃ B₁) (εu : B₁ → ℂ)
    (g : AffineSignedPerm (Fin 3)) (ε : (Fin 3 → ZMod N) → ℂ) (M : Matrix s s ℂ)
    {E E' : Matrix (ActivityLeg N sc s) (B₁ × s) ℂ}
    (hE : E * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M) * diagonal (fun e : B₁ × s ↦ εu e.1) =
      (fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ M) 0 0
          ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ M)) *
        diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) *
        E'.submatrix (legAct g) (ρ.prodCongr (Equiv.refl s))) :
    (fromBlocks 0 0 E 0 : Matrix (FirstLeg N sc s B₁) (FirstLeg N sc s B₁) ℂ) *
        ((diagonal (Sum.elim (fun b : B₁ × s ↦ εu b.1) fun ξ : ActivityLeg N sc s ↦
          ε (legSite ξ))).submatrix (firstLegAct ρ g).symm id *
        (((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
          (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ M).submatrix firstLegChart
            firstLegChart)ᵀ)ᵀ =
      ((diagonal (Sum.elim (fun b : B₁ × s ↦ εu b.1) fun ξ : ActivityLeg N sc s ↦
          ε (legSite ξ))).submatrix (firstLegAct ρ g).symm id *
        (((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
          (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ M).submatrix firstLegChart
            firstLegChart)ᵀ)ᵀ *
        (fromBlocks 0 0 E' 0 : Matrix (FirstLeg N sc s B₁) (FirstLeg N sc s B₁) ℂ) := by
  set K := ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
    (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ M).submatrix firstLegChart firstLegChart
    with hK
  set D := diagonal (Sum.elim (fun b : B₁ × s ↦ εu b.1) fun ξ : ActivityLeg N sc s ↦
    ε (legSite ξ)) with hD
  have hJ' : (fromBlocks 0 0 E' 0 : Matrix (FirstLeg N sc s B₁) (FirstLeg N sc s B₁) ℂ).submatrix
      (firstLegAct ρ g) (firstLegAct ρ g) =
      fromBlocks 0 0 (E'.submatrix (legAct g) (ρ.prodCongr (Equiv.refl s))) 0 := by
    ext i j
    rcases i with a | ξ <;> rcases j with b | ξ' <;> rfl
  have key : (fromBlocks 0 0 E 0 : Matrix (FirstLeg N sc s B₁) (FirstLeg N sc s B₁) ℂ) * K * D =
      K * (D * (fromBlocks 0 0 E' 0 : Matrix (FirstLeg N sc s B₁) (FirstLeg N sc s B₁) ℂ).submatrix
        (firstLegAct ρ g) (firstLegAct ρ g)) := by
    rw [hK, hD, submatrix_firstLegChart_one_kronecker, diagonal_firstLeg_eq_fromBlocks, hJ',
      fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [hE]
    simp only [Matrix.mul_assoc]
  rw [transpose_mul, transpose_transpose]
  calc (fromBlocks 0 0 E 0 : Matrix (FirstLeg N sc s B₁) (FirstLeg N sc s B₁) ℂ) *
        (K * (D.submatrix (firstLegAct ρ g).symm id)ᵀ)
      = ((fromBlocks 0 0 E 0 : Matrix (FirstLeg N sc s B₁) (FirstLeg N sc s B₁) ℂ) * K *
          D).submatrix id (firstLegAct ρ g).symm := by
        rw [← Matrix.mul_assoc, hD, mul_transpose_submatrix_diagonal]
    _ = K * (D * (fromBlocks 0 0 E' 0 :
          Matrix (FirstLeg N sc s B₁) (FirstLeg N sc s B₁) ℂ).submatrix (firstLegAct ρ g) id) := by
        rw [key]
        ext i j
        simp only [submatrix_apply, Matrix.mul_apply, id, Equiv.apply_symm_apply]
    _ = K * (D.submatrix (firstLegAct ρ g).symm id)ᵀ *
          (fromBlocks 0 0 E' 0 : Matrix (FirstLeg N sc s B₁) (FirstLeg N sc s B₁) ℂ) := by
        rw [Matrix.mul_assoc, hD, transpose_submatrix_diagonal_mul]

/-- **RN1's lattice substitution intertwines the sharp shifts** (the algebraic step of the premise
`hG` of `finiteActivity_finsetCongr` for NLM1's `G₂ = 𝓔(X; A + Z, 𝒞; ψ^# + J^# Ψ) - 𝓔(X; A, 𝒞)` and
`G₃`, eq:rgnl-G2, eq:rgnl-G3: the shift `ψ^# ↦ ψ^# + J^# Ψ` is `pairMap (shiftRows U J) (shiftRows U
J̄)` on the activity legs `U`): if the blocks `E`, `Ē` of `J`, `J̄` satisfy
`E (1 ⊗ M_ω) diag(ε_u) = K_act diag(ε ∘ legSite) E'(g̃ ·, ρ ·)`, then
`a_g ∘ shift_J = shift_{J'} ∘ a_g`. FBM1's `J^#`, `J̄^#` satisfy the premises at the chamber data
(`firstLatticeSubst_comp_pairMap_shiftRows_weakenedSharpShift_blockSymm_add_seam`). -/
theorem firstLatticeSubst_comp_pairMap_shiftRows (ρ : B₁ ≃ B₁) (εu : B₁ → ℂ)
    (g : AffineSignedPerm (Fin 3)) (ε : (Fin 3 → ZMod N) → ℂ) (M₀ M₁ : Matrix s s ℂ)
    {E E' Eb Eb' : Matrix (ActivityLeg N sc s) (B₁ × s) ℂ}
    (hE : E * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M₀) * diagonal (fun e : B₁ × s ↦ εu e.1) =
      (fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ M₀) 0 0
          ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ M₀)) *
        diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) *
        E'.submatrix (legAct g) (ρ.prodCongr (Equiv.refl s)))
    (hEb : Eb * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M₁) * diagonal (fun e : B₁ × s ↦ εu e.1) =
      (fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ M₁) 0 0
          ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ M₁)) *
        diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) *
        Eb'.submatrix (legAct g) (ρ.prodCongr (Equiv.refl s))) :
    firstLatticeSubst ρ εu g ε ![M₀, M₁] ∘ₗ
        pairMap (shiftRows activityLegSet (fromBlocks 0 0 E 0 : Matrix (FirstLeg N sc s B₁) _ ℂ))
          (shiftRows activityLegSet (fromBlocks 0 0 Eb 0 : Matrix (FirstLeg N sc s B₁) _ ℂ)) =
      pairMap (shiftRows activityLegSet (fromBlocks 0 0 E' 0 : Matrix (FirstLeg N sc s B₁) _ ℂ))
          (shiftRows activityLegSet (fromBlocks 0 0 Eb' 0 : Matrix (FirstLeg N sc s B₁) _ ℂ)) ∘ₗ
        firstLatticeSubst ρ εu g ε ![M₀, M₁] := by
  have hU : ∀ (Mω : Matrix s s ℂ) (j l : FirstLeg N sc s B₁),
      ((diagonal (Sum.elim (fun b : B₁ × s ↦ εu b.1) fun ξ : ActivityLeg N sc s ↦
          ε (legSite ξ))).submatrix (firstLegAct ρ g).symm id *
        (((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
          (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ Mω).submatrix firstLegChart
            firstLegChart)ᵀ)ᵀ j l ≠ 0 →
      (j ∈ (activityLegSet : Finset (FirstLeg N sc s B₁)) ↔ l ∈ activityLegSet) := by
    intro Mω j l h
    rw [transpose_apply] at h
    have hjl := firstLatticeMatrix_ne_zero ρ εu g ε Mω l j h
    obtain ⟨i, rfl⟩ := (firstLegAct ρ g).surjective l
    rw [Equiv.symm_apply_apply] at hjl
    rcases j with ⟨b, β⟩ | ξ <;> rcases i with ⟨b', β'⟩ | ξ'
    · simp [activityLegSet, firstLegAct]
    · rcases ξ' with ξ' | ξ' <;>
        simp [firstLegChart_inr_inl, firstLegChart_inr_inr, firstLegChart_inl] at hjl
    · rcases ξ with ξ | ξ <;>
        simp [firstLegChart_inr_inl, firstLegChart_inr_inr, firstLegChart_inl] at hjl
    · simp [activityLegSet, firstLegAct]
  rw [firstLatticeSubst_eq_pairMap, show (![M₀, M₁] : Fin 2 → Matrix s s ℂ) 0 = M₀ from rfl,
    show (![M₀, M₁] : Fin 2 → Matrix s s ℂ) 1 = M₁ from rfl, pairMap_comp_pairMap,
    pairMap_comp_pairMap]
  have h0 := transpose_mul_shiftRows (hU M₀) fun j _ k ↦
    congrFun (congrFun (shiftBlock_mul_transpose_firstLatticeMatrix ρ εu g ε M₀ hE) j) k
  have h1 := transpose_mul_shiftRows (hU M₁) fun j _ k ↦
    congrFun (congrFun (shiftBlock_mul_transpose_firstLatticeMatrix ρ εu g ε M₁ hEb) j) k
  rw [transpose_transpose] at h0 h1
  rw [h0, h1]

end ShiftIntertwining

section RowIdentities

variable {s : Type*} [Fintype s] [DecidableEq s]

/-- **The row identity of `localSubstitutionMap_comp_firstLatticeSubst` from a row covariance**:
if `T'(g_B ·, Φ ·) = diag(d) (1 ⊗ S) T (1 ⊗ S') diag(d')`, `S' S = 1`, `ε_u d = 1` and
`M = c S'`, then `T (1 ⊗ M) diag(d') = (1 ⊗ M) diag(ε_u) T'(g_B ·, Φ ·)`. -/
theorem kronecker_mul_diagonal_mul_submatrix_eq {B V : Type*} [Fintype B] [DecidableEq B]
    [Fintype V] [DecidableEq V] {T T' : Matrix (B × s) (V × s) ℂ} {gB : B ≃ B} {Φ : V ≃ V}
    {d εu : B → ℂ} {d' : V → ℂ} {S S' M : Matrix s s ℂ} {c : ℂ} (hSS : S' * S = 1)
    (hM : c • S' = M) (hd : ∀ b, εu b * d b = 1)
    (hT : T'.submatrix (gB.prodCongr (Equiv.refl s)) (Φ.prodCongr (Equiv.refl s)) =
      diagonal (fun e : B × s ↦ d e.1) *
        (((1 : Matrix B B ℂ) ⊗ₖ S) * T * ((1 : Matrix V V ℂ) ⊗ₖ S')) *
        diagonal (fun v : V × s ↦ d' v.1)) :
    T * ((1 : Matrix V V ℂ) ⊗ₖ M) * diagonal (fun v : V × s ↦ d' v.1) =
      ((1 : Matrix B B ℂ) ⊗ₖ M) * diagonal (fun e : B × s ↦ εu e.1) *
        T'.submatrix (gB.prodCongr (Equiv.refl s)) (Φ.prodCongr (Equiv.refl s)) := by
  subst hM
  have hdd : diagonal (fun e : B × s ↦ εu e.1) * diagonal (fun e : B × s ↦ d e.1) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun e ↦ hd e.1)
  have h1 : ((1 : Matrix B B ℂ) ⊗ₖ (c • S')) * ((1 : Matrix B B ℂ) ⊗ₖ S) = c • 1 := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.smul_mul, hSS, kronecker_smul,
      one_kronecker_one]
  rw [hT]
  calc T * ((1 : Matrix V V ℂ) ⊗ₖ (c • S')) * diagonal (fun v : V × s ↦ d' v.1)
      = c • (T * ((1 : Matrix V V ℂ) ⊗ₖ S') * diagonal (fun v : V × s ↦ d' v.1)) := by
        rw [kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
    _ = (((1 : Matrix B B ℂ) ⊗ₖ (c • S')) * ((1 : Matrix B B ℂ) ⊗ₖ S)) * T *
          ((1 : Matrix V V ℂ) ⊗ₖ S') * diagonal (fun v : V × s ↦ d' v.1) := by
        rw [h1, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
    _ = ((1 : Matrix B B ℂ) ⊗ₖ (c • S')) *
          (diagonal (fun e : B × s ↦ εu e.1) * diagonal (fun e : B × s ↦ d e.1)) *
          ((((1 : Matrix B B ℂ) ⊗ₖ S) * T * ((1 : Matrix V V ℂ) ⊗ₖ S')) *
            diagonal (fun v : V × s ↦ d' v.1)) := by
        rw [hdd, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **The barred rows under a row covariance with signs** (`submatrix_barRow` between the sign
diagonals): if `T'(g_B ·, Φ ·) = diag(d) (1 ⊗ S) T (1 ⊗ S') diag(d')` and `C C' = 1`, the barred
rows satisfy `T̄'(g_B ·, Φ ·) = diag(d) (1 ⊗ C' S C) T̄ (1 ⊗ C' S' C) diag(d')`
(`barRow_diagonal_mul_mul_diagonal`). -/
theorem submatrix_barRow_of_diagonal {n : ℕ} {X : Type*} [DecidableEq X] [Fintype X]
    {B : Type*} [Fintype B] [DecidableEq B] {C C' : Matrix s s ℂ} (hCC : C * C' = 1)
    {gB : B ≃ B} {φ : X ≃ X} {R : SignedPerm (Fin (n + 1))} {S S' : Matrix s s ℂ} {d : B → ℂ}
    {d' : X × SignedPerm (Fin (n + 1)) → ℂ}
    {T T' : Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hT : T'.submatrix (gB.prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) =
      diagonal (fun e : B × s ↦ d e.1) * (((1 : Matrix B B ℂ) ⊗ₖ S) * T *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S')) *
        diagonal (fun v : (X × SignedPerm (Fin (n + 1))) × s ↦ d' v.1)) :
    (barRow C C' T').submatrix (gB.prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) =
      diagonal (fun e : B × s ↦ d e.1) * (((1 : Matrix B B ℂ) ⊗ₖ (C' * S * C)) * barRow C C' T *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
          (C' * S' * C))) *
        diagonal (fun v : (X × SignedPerm (Fin (n + 1))) × s ↦ d' v.1) := by
  have hT' : T'.submatrix (gB.prodCongr (Equiv.refl s))
      ((chamberEquiv φ R).prodCongr (Equiv.refl s)) =
      ((1 : Matrix B B ℂ) ⊗ₖ S) * (diagonal (fun e : B × s ↦ d e.1) * T *
        diagonal (fun v : (X × SignedPerm (Fin (n + 1))) × s ↦ d' v.1)) *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') := by
    rw [hT]
    exact (mul_mul_mul_mul_eq_of_commute T (diagonal_mul_kronecker_one d S).symm
      (diagonal_mul_kronecker_one d' S')).symm
  rw [submatrix_barRow hCC hT', barRow_diagonal_mul_mul_diagonal]
  exact mul_mul_mul_mul_eq_of_commute _ (diagonal_mul_kronecker_one d (C' * S * C)).symm
    (diagonal_mul_kronecker_one d' (C' * S' * C))

/-- **The `G₁` conjugation with the antiperiodic signs** (the algebra of `hG` for `G₁`): for
diagonal signs `d d' = 1` constant along the spin, `M₁ᵀ S' = 1` and `S S' = 1`,
`(diag(d) (1 ⊗ M₁)ᵀ [diag(d') (1 ⊗ S') Y(e ·, e ·) (1 ⊗ S) diag(d')] (1 ⊗ S') diag(d))(e⁻¹ ·, e⁻¹ ·)
= Y`. -/
theorem submatrix_diagonal_mul_one_kronecker_transpose_mul_eq {B : Type*} [Fintype B]
    [DecidableEq B] (e : B ≃ B) {d d' : B → ℂ} (hd : ∀ b, d b * d' b = 1) {S S' M₁ : Matrix s s ℂ}
    (hS : S * S' = 1) (hM₁ : M₁ᵀ * S' = 1) (Y : Matrix (B × s) (B × s) ℂ) :
    (diagonal (fun x : B × s ↦ d x.1) * (((1 : Matrix B B ℂ) ⊗ₖ M₁)ᵀ *
        (diagonal (fun x : B × s ↦ d' x.1) * ((1 : Matrix B B ℂ) ⊗ₖ S' *
          Y.submatrix (e.prodCongr (Equiv.refl s)) (e.prodCongr (Equiv.refl s)) *
          (1 : Matrix B B ℂ) ⊗ₖ S) * diagonal (fun x : B × s ↦ d' x.1)) *
        (1 : Matrix B B ℂ) ⊗ₖ S') * diagonal (fun x : B × s ↦ d x.1)).submatrix
        (e.symm.prodCongr (Equiv.refl s)) (e.symm.prodCongr (Equiv.refl s)) = Y := by
  have hT : ((1 : Matrix B B ℂ) ⊗ₖ M₁)ᵀ = (1 : Matrix B B ℂ) ⊗ₖ M₁ᵀ := by
    rw [← kroneckerMap_transpose, transpose_one]
  have hc : ∀ X : Matrix s s ℂ, diagonal (fun x : B × s ↦ d' x.1) * ((1 : Matrix B B ℂ) ⊗ₖ X) =
      ((1 : Matrix B B ℂ) ⊗ₖ X) * diagonal (fun x : B × s ↦ d' x.1) := fun X ↦
    diagonal_mul_one_kronecker (fun _ _ _ ↦ rfl) X
  have h1 : (1 : Matrix B B ℂ) ⊗ₖ M₁ᵀ * (1 : Matrix B B ℂ) ⊗ₖ S' = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hM₁, one_kronecker_one]
  have h2 : (1 : Matrix B B ℂ) ⊗ₖ S * (1 : Matrix B B ℂ) ⊗ₖ S' = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hS, one_kronecker_one]
  have hdd : diagonal (fun x : B × s ↦ d x.1) * diagonal (fun x : B × s ↦ d' x.1) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun x ↦ hd x.1)
  have hd'd : diagonal (fun x : B × s ↦ d' x.1) * diagonal (fun x : B × s ↦ d x.1) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun x ↦ (mul_comm _ _).trans (hd x.1))
  have hD := mul_mul_mul_mul_eq_of_mul_eq (P := diagonal (fun x : B × s ↦ d' x.1))
    (P' := diagonal (fun x : B × s ↦ d' x.1))
    (Y.submatrix (e.prodCongr (Equiv.refl s)) (e.prodCongr (Equiv.refl s))) (hc S') (hc S).symm
  have key : diagonal (fun x : B × s ↦ d x.1) * (((1 : Matrix B B ℂ) ⊗ₖ M₁)ᵀ *
      (diagonal (fun x : B × s ↦ d' x.1) * ((1 : Matrix B B ℂ) ⊗ₖ S' *
        Y.submatrix (e.prodCongr (Equiv.refl s)) (e.prodCongr (Equiv.refl s)) *
        (1 : Matrix B B ℂ) ⊗ₖ S) * diagonal (fun x : B × s ↦ d' x.1)) *
      (1 : Matrix B B ℂ) ⊗ₖ S') * diagonal (fun x : B × s ↦ d x.1) =
      Y.submatrix (e.prodCongr (Equiv.refl s)) (e.prodCongr (Equiv.refl s)) := by
    rw [hT, hD]
    calc _ = diagonal (fun x : B × s ↦ d x.1) * (((1 : Matrix B B ℂ) ⊗ₖ M₁ᵀ *
            (1 : Matrix B B ℂ) ⊗ₖ S') * (diagonal (fun x : B × s ↦ d' x.1) *
            Y.submatrix (e.prodCongr (Equiv.refl s)) (e.prodCongr (Equiv.refl s)) *
            diagonal (fun x : B × s ↦ d' x.1)) * ((1 : Matrix B B ℂ) ⊗ₖ S *
            (1 : Matrix B B ℂ) ⊗ₖ S')) * diagonal (fun x : B × s ↦ d x.1) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal (fun x : B × s ↦ d x.1) * diagonal (fun x : B × s ↦ d' x.1) *
            Y.submatrix (e.prodCongr (Equiv.refl s)) (e.prodCongr (Equiv.refl s)) *
            (diagonal (fun x : B × s ↦ d' x.1) * diagonal (fun x : B × s ↦ d x.1)) := by
          rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hdd, hd'd, Matrix.one_mul, Matrix.mul_one]
  rw [key]
  ext ⟨b, α⟩ ⟨b', β⟩
  simp

end RowIdentities

section Chamber

open EuclideanSpace ZMod CubicalCochain OddCover

/-- **The last bond commutes with a lattice symmetry**: for every affine signed permutation `g`
of the torus, `chamberSiteAct g` maps the neighbour of type `last` to the neighbour of type `last`
(`chamberNeighbor_chamberMap`: `g` is affine with linear part `g.right`). -/
theorem chamberNeighbor_chamberSiteAct {N : ℕ} (g : AffineSignedPerm (Fin 3))
    (x : ChamberSite N) :
    chamberNeighbor (torusCast N) (chamberSiteAct g x) (Fin.last 3) =
      chamberSiteAct g (chamberNeighbor (torusCast N) x (Fin.last 3)) := by
  have hR := signedPerm_toLatticeIsometry g (torusCast_single N)
  exact chamberNeighbor_chamberMap (φ := MulAction.toPerm g) (R := g.right) (fun x v ↦ by
    have h := (g.toLatticeIsometry (torusCast_single N)).toFun_add x v
    rw [hR] at h
    exact h) x (Fin.last 3)

variable {L k N' : ℕ} [NeZero L] [NeZero N'] {s : Type*} [DecidableEq s] [Fintype s]
  {γ : Fin (2 + 1) → Matrix s s ℂ} {w : Fin (2 + 2) → ℝ} {ρ : ℝ}

omit [DecidableEq s] in
/-- **The unit labels over `Y` under the block symmetries** (odd `L`): if `g Y = Y'` for
`g = blockSymm (L^k) r a`, a unit label over `Y` moves by `g_B = blockSymm 1 r a`, with any spin
(`torusCoarse_blockSymm_smul`). -/
theorem mem_unitLabelsOver_blockSymm_iff (hL : Odd L) (r : SignedPerm (Fin 3)) (a : Fin 3 → ℤ)
    {Y Y' : Set (Fin 3 → ZMod (L ^ k * N'))} [DecidablePred (· ∈ Y)] [DecidablePred (· ∈ Y')]
    (hY : ∀ x, blockSymm (L ^ k) r a • x ∈ Y' ↔ x ∈ Y) (b : Fin 3 → ZMod N') (β γ' : s) :
    (b, β) ∈ unitLabelsOver (s := s) Y ↔
      (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 r a) b, γ') ∈
        unitLabelsOver (s := s) Y' := by
  have hc : ∀ x : Fin 3 → ZMod (L ^ k * N'), torusCoarse (L ^ k) N' (blockSymm (L ^ k) r a • x) =
      blockSymm 1 r a • torusCoarse (L ^ k) N' x := torusCoarse_blockSymm_smul hL.pow r a
  simp only [unitLabelsOver, Finset.mem_filter, Finset.mem_univ, true_and, MulAction.toPerm_apply]
  constructor
  · intro hb c' hc'
    have hcoarse : torusCoarse (L ^ k) N' ((blockSymm (L ^ k) r a)⁻¹ • c') = b := by
      have h2 := hc ((blockSymm (L ^ k) r a)⁻¹ • c')
      rw [smul_inv_smul, hc'] at h2
      exact ((smul_left_cancel_iff _).1 h2).symm
    have h3 := (hY _).2 (hb _ hcoarse)
    rwa [smul_inv_smul] at h3
  · intro hb c hc'
    exact (hY c).1 (hb _ (by rw [hc, hc']))

/-- The lattice action on the chamber sites is the chamber lift of the block symmetry. -/
theorem chamberSiteAct_blockSymm_eq_chamberEquiv {N : ℕ} (t : ℕ) (r : SignedPerm (Fin 3))
    (a : Fin 3 → ℤ) :
    chamberSiteAct (N := N) (blockSymm t r a) =
      chamberEquiv (MulAction.toPerm (blockSymm t r a)) r :=
  Equiv.ext fun _ ↦ rfl

/-- **The first reconstruction row in the form of `localSubstitutionMap_comp_firstLatticeSubst`**
(the row hypothesis at `M₀ = S'`, from `submatrix_reconstructionInC_blockSymm_add_seam`). -/
theorem reconstructionInC_mul_kronecker_diagonal_blockSymm_add_seam (hL : Odd L)
    (q η b μ : ℝ) (r : SignedPerm (Fin 3)) (a : Fin 3 → ℤ)
    {α : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1)
    {Y Y' : Set (Fin 3 → ZMod (L ^ k * N'))} [DecidablePred (· ∈ Y)] [DecidablePred (· ∈ Y')]
    (hY : ∀ x, blockSymm (L ^ k) r a • x ∈ Y' ↔ x ∈ Y) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {A A' : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ}
    (hA : pullback
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).toFun
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
      (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1 A' = A) :
    reconstructionInC (torusCast (L ^ k * N')) γ w ρ (torusCoarse (L ^ k) N') Y η b μ
          (expLinkC q (A + fun l ↦ ((seam (n := fun _ ↦ L ^ k * N') α l : ℝ) : ℂ)))
          (nestedPhase (torusCast (L ^ k * N')) q
            (A + fun l ↦ ((seam (n := fun _ ↦ L ^ k * N') α l : ℝ) : ℂ))) *
        ((1 : Matrix (ChamberSite (L ^ k * N')) (ChamberSite (L ^ k * N')) ℂ) ⊗ₖ S') *
        diagonal (fun v : ChamberSite (L ^ k * N') × s ↦
          latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a) v.1.1) =
      ((1 : Matrix (Fin 3 → ZMod N') (Fin 3 → ZMod N') ℂ) ⊗ₖ S') *
        diagonal (fun e : (Fin 3 → ZMod N') × s ↦ latticeSymmetrySign N' (blockSymm 1 r a) e.1) *
        (reconstructionInC (torusCast (L ^ k * N')) γ w ρ (torusCoarse (L ^ k) N') Y' η b μ
          (expLinkC q (A' + fun l ↦ ((seam (n := fun _ ↦ L ^ k * N') α l : ℝ) : ℂ)))
          (nestedPhase (torusCast (L ^ k * N')) q
            (A' + fun l ↦ ((seam (n := fun _ ↦ L ^ k * N') α l : ℝ) : ℂ)))).submatrix
          ((MulAction.toPerm (blockSymm 1 r a)).prodCongr (Equiv.refl s))
          ((chamberSiteAct (blockSymm (L ^ k) r a)).prodCongr (Equiv.refl s)) := by
  have hT := submatrix_reconstructionInC_blockSymm_add_seam (n := 2) hL q η b μ r a hχ hY hS hB hA
  have key := kronecker_mul_diagonal_mul_submatrix_eq (B := Fin (2 + 1) → ZMod N')
    (V := (Fin (2 + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (2 + 1)))
    (mul_eq_one_comm.1 hS) (one_smul ℂ S')
    (fun e ↦ latticeSymmetrySign_mul_self N' (blockSymm 1 r a) e)
    (d' := fun x ↦ latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a) x.1) hT
  rw [chamberSiteAct_blockSymm_eq_chamberEquiv]
  exact key

/-- **The second reconstruction row in the form of `localSubstitutionMap_comp_firstLatticeSubst`**
(the row hypothesis at `M₀ = S'`, from `submatrix_reconstructionOutC_blockSymm_add_seam`). -/
theorem reconstructionOutC_mul_kronecker_diagonal_blockSymm_add_seam (hL : Odd L)
    (q η b h : ℝ) (r : SignedPerm (Fin 3)) (a : Fin 3 → ℤ)
    (α : Set.powersetCard (Fin 3) 1 → ℝ)
    {Y Y' : Set (Fin 3 → ZMod (L ^ k * N'))} [DecidablePred (· ∈ Y)] [DecidablePred (· ∈ Y')]
    (hY : ∀ x, blockSymm (L ^ k) r a • x ∈ Y' ↔ x ∈ Y) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r', bondHopping γ w ρ (r * r') (Fin.last (2 + 1)) =
      S * bondHopping γ w ρ r' (Fin.last (2 + 1)) * S')
    {A A' : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ}
    (hA : pullback
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).toFun
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
      (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1 A' = A) :
    reconstructionOutC (torusCast (L ^ k * N')) γ w ρ (torusCoarse (L ^ k) N') Y η b h
          (nestedPhase (torusCast (L ^ k * N')) q
            (A + fun l ↦ ((seam (n := fun _ ↦ L ^ k * N') α l : ℝ) : ℂ))) *
        ((1 : Matrix (ChamberSite (L ^ k * N')) (ChamberSite (L ^ k * N')) ℂ) ⊗ₖ S') *
        diagonal (fun v : ChamberSite (L ^ k * N') × s ↦
          latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a) v.1.1) =
      ((1 : Matrix (Fin 3 → ZMod N') (Fin 3 → ZMod N') ℂ) ⊗ₖ S') *
        diagonal (fun e : (Fin 3 → ZMod N') × s ↦ latticeSymmetrySign N' (blockSymm 1 r a) e.1) *
        (reconstructionOutC (torusCast (L ^ k * N')) γ w ρ (torusCoarse (L ^ k) N') Y' η b h
          (nestedPhase (torusCast (L ^ k * N')) q
            (A' + fun l ↦ ((seam (n := fun _ ↦ L ^ k * N') α l : ℝ) : ℂ)))).submatrix
          ((MulAction.toPerm (blockSymm 1 r a)).prodCongr (Equiv.refl s))
          ((chamberSiteAct (blockSymm (L ^ k) r a)).prodCongr (Equiv.refl s)) := by
  rw [chamberSiteAct_blockSymm_eq_chamberEquiv]
  exact kronecker_mul_diagonal_mul_submatrix_eq (B := Fin (2 + 1) → ZMod N')
    (V := (Fin (2 + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (2 + 1)))
    (mul_eq_one_comm.1 hS) (one_smul ℂ S')
    (fun e ↦ latticeSymmetrySign_mul_self N' (blockSymm 1 r a) e)
    (d' := fun x ↦ latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a) x.1)
    (submatrix_reconstructionOutC_blockSymm_add_seam hL q η b h r a α hY hB hA)

/-- **The barred first reconstruction row in the form of
`localSubstitutionMap_comp_firstLatticeSubst`** (the barred row hypothesis at `M₁ = c (C' S' C)`;
`submatrix_barRow_of_diagonal` of `submatrix_reconstructionInC_blockSymm_add_seam`). -/
theorem barRow_reconstructionInC_mul_kronecker_diagonal_blockSymm_add_seam (hL : Odd L)
    {C C' : Matrix s s ℂ} (hCC : C * C' = 1) (q η b μ : ℝ) (r : SignedPerm (Fin 3)) (a : Fin 3 → ℤ)
    {α : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1)
    {Y Y' : Set (Fin 3 → ZMod (L ^ k * N'))} [DecidablePred (· ∈ Y)] [DecidablePred (· ∈ Y')]
    (hY : ∀ x, blockSymm (L ^ k) r a • x ∈ Y' ↔ x ∈ Y) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S') (c : ℂ)
    {A A' : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ}
    (hA : pullback
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).toFun
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
      (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1 A' = A) :
    barRow C C' (reconstructionInC (torusCast (L ^ k * N')) γ w ρ (torusCoarse (L ^ k) N') Y η b μ
          (expLinkC q (A + fun l ↦ ((seam (n := fun _ ↦ L ^ k * N') α l : ℝ) : ℂ)))
          (nestedPhase (torusCast (L ^ k * N')) q
            (A + fun l ↦ ((seam (n := fun _ ↦ L ^ k * N') α l : ℝ) : ℂ)))) *
        ((1 : Matrix (ChamberSite (L ^ k * N')) (ChamberSite (L ^ k * N')) ℂ) ⊗ₖ
          (c • (C' * S' * C))) *
        diagonal (fun v : ChamberSite (L ^ k * N') × s ↦
          latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a) v.1.1) =
      ((1 : Matrix (Fin 3 → ZMod N') (Fin 3 → ZMod N') ℂ) ⊗ₖ (c • (C' * S' * C))) *
        diagonal (fun e : (Fin 3 → ZMod N') × s ↦ latticeSymmetrySign N' (blockSymm 1 r a) e.1) *
        (barRow C C' (reconstructionInC (torusCast (L ^ k * N')) γ w ρ (torusCoarse (L ^ k) N') Y'
          η b μ
          (expLinkC q (A' + fun l ↦ ((seam (n := fun _ ↦ L ^ k * N') α l : ℝ) : ℂ)))
          (nestedPhase (torusCast (L ^ k * N')) q
            (A' + fun l ↦ ((seam (n := fun _ ↦ L ^ k * N') α l : ℝ) : ℂ))))).submatrix
          ((MulAction.toPerm (blockSymm 1 r a)).prodCongr (Equiv.refl s))
          ((chamberSiteAct (blockSymm (L ^ k) r a)).prodCongr (Equiv.refl s)) := by
  have hbar : C' * S' * C * (C' * S * C) = 1 := by
    rw [show C' * S' * C * (C' * S * C) = C' * (S' * (C * C') * S) * C by
      simp only [Matrix.mul_assoc], hCC, Matrix.mul_one, mul_eq_one_comm.1 hS, Matrix.mul_one,
      mul_eq_one_comm.1 hCC]
  have hT := submatrix_reconstructionInC_blockSymm_add_seam (n := 2) hL q η b μ r a hχ hY hS hB hA
  have hT' := submatrix_barRow_of_diagonal hCC
    (d := latticeSymmetrySign N' (blockSymm 1 r a))
    (d' := fun x ↦ latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a) x.1) hT
  have key := kronecker_mul_diagonal_mul_submatrix_eq (B := Fin (2 + 1) → ZMod N')
    (V := (Fin (2 + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (2 + 1)))
    (S := C' * S * C) (S' := C' * S' * C) (M := c • (C' * S' * C)) (c := c) hbar rfl
    (fun e ↦ latticeSymmetrySign_mul_self N' (blockSymm 1 r a) e)
    (d' := fun x ↦ latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a) x.1) hT'
  rw [chamberSiteAct_blockSymm_eq_chamberEquiv]
  exact key

/-- **The barred second reconstruction row in the form of
`localSubstitutionMap_comp_firstLatticeSubst`** (the barred row hypothesis at `M₁ = c (C' S' C)`;
`submatrix_barRow_of_diagonal` of `submatrix_reconstructionOutC_blockSymm_add_seam`). -/
theorem barRow_reconstructionOutC_mul_kronecker_diagonal_blockSymm_add_seam (hL : Odd L)
    {C C' : Matrix s s ℂ} (hCC : C * C' = 1) (q η b h : ℝ) (r : SignedPerm (Fin 3)) (a : Fin 3 → ℤ)
    (α : Set.powersetCard (Fin 3) 1 → ℝ)
    {Y Y' : Set (Fin 3 → ZMod (L ^ k * N'))} [DecidablePred (· ∈ Y)] [DecidablePred (· ∈ Y')]
    (hY : ∀ x, blockSymm (L ^ k) r a • x ∈ Y' ↔ x ∈ Y) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r', bondHopping γ w ρ (r * r') (Fin.last (2 + 1)) =
      S * bondHopping γ w ρ r' (Fin.last (2 + 1)) * S') (c : ℂ)
    {A A' : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ}
    (hA : pullback
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).toFun
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
      (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1 A' = A) :
    barRow C C' (reconstructionOutC (torusCast (L ^ k * N')) γ w ρ (torusCoarse (L ^ k) N') Y η b h
          (nestedPhase (torusCast (L ^ k * N')) q
            (A + fun l ↦ ((seam (n := fun _ ↦ L ^ k * N') α l : ℝ) : ℂ)))) *
        ((1 : Matrix (ChamberSite (L ^ k * N')) (ChamberSite (L ^ k * N')) ℂ) ⊗ₖ
          (c • (C' * S' * C))) *
        diagonal (fun v : ChamberSite (L ^ k * N') × s ↦
          latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a) v.1.1) =
      ((1 : Matrix (Fin 3 → ZMod N') (Fin 3 → ZMod N') ℂ) ⊗ₖ (c • (C' * S' * C))) *
        diagonal (fun e : (Fin 3 → ZMod N') × s ↦ latticeSymmetrySign N' (blockSymm 1 r a) e.1) *
        (barRow C C' (reconstructionOutC (torusCast (L ^ k * N')) γ w ρ (torusCoarse (L ^ k) N') Y'
          η b h
          (nestedPhase (torusCast (L ^ k * N')) q
            (A' + fun l ↦ ((seam (n := fun _ ↦ L ^ k * N') α l : ℝ) : ℂ))))).submatrix
          ((MulAction.toPerm (blockSymm 1 r a)).prodCongr (Equiv.refl s))
          ((chamberSiteAct (blockSymm (L ^ k) r a)).prodCongr (Equiv.refl s)) := by
  have hbar : C' * S' * C * (C' * S * C) = 1 := by
    rw [show C' * S' * C * (C' * S * C) = C' * (S' * (C * C') * S) * C by
      simp only [Matrix.mul_assoc], hCC, Matrix.mul_one, mul_eq_one_comm.1 hS, Matrix.mul_one,
      mul_eq_one_comm.1 hCC]
  have hT := submatrix_reconstructionOutC_blockSymm_add_seam (n := 2) hL q η b h r a α hY hB hA
  have hT' := submatrix_barRow_of_diagonal hCC
    (d := latticeSymmetrySign N' (blockSymm 1 r a))
    (d' := fun x ↦ latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a) x.1) hT
  have key := kronecker_mul_diagonal_mul_submatrix_eq (B := Fin (2 + 1) → ZMod N')
    (V := (Fin (2 + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (2 + 1)))
    (S := C' * S * C) (S' := C' * S' * C) (M := c • (C' * S' * C)) (c := c) hbar rfl
    (fun e ↦ latticeSymmetrySign_mul_self N' (blockSymm 1 r a) e)
    (d' := fun x ↦ latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a) x.1) hT'
  rw [chamberSiteAct_blockSymm_eq_chamberEquiv]
  exact key

/-- **`sub_{Y,B}` under the block symmetries at the antiperiodic character** (the generator form
of the premise `hsub` of `finiteActivity_finsetCongr` at the chamber data at the SOURCE signs;
[NL1, eq:rgnl-lattice-symmetry], QED3.tex 31a47c5 l.12249–12260, with
eq:rg-step-substitution-covariances; the rows act on antiperiodic fields, l.9056–9058; codex
rs74 §6 (d3)): for odd `L`, `g = blockSymm (L^k) r a`, `g Y = Y'`, `A = φ_g* A'`, an even spin
intertwiner `S S' = 1` of `r` (`hB`), `C C' = 1` and the antiperiodic character
(`e^{i q α {ν}} = -1`), the reconstruction substitutions at the total fermion connections
`A' + A_χ`, `A + A_χ` (barred rows at `-(A + A_χ) = -A + seam(-α)`) satisfy
`sub_{Y', A' + A_χ} ∘ a_g = a_g ∘ sub_{Y, A + A_χ}` for
`a_g = firstLatticeSubst g_B ε_{g_B} g ε_g ![S', c (C' S' C)]` (any scalar `c`; `ε` the
antiperiodic `latticeSymmetrySign`): `submatrix_reconstructionInC_blockSymm_add_seam`,
`submatrix_reconstructionOutC_blockSymm_add_seam` at `(A, α)` and at `(-A, -α)`. -/
theorem reconstructionSubstitutionMap_comp_firstLatticeSubst_blockSymm_add_seam {sc : ℕ}
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] (hL : Odd L)
    {C C' : Matrix s s ℂ} (hCC : C * C' = 1) (b μ h q : ℝ) (r : SignedPerm (Fin 3))
    (a : Fin 3 → ℤ) {α : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S') (c : ℂ)
    {Y Y' : Set (Fin 3 → ZMod (L ^ k * N'))} [DecidablePred (· ∈ Y)] [DecidablePred (· ∈ Y')]
    (hY : ∀ x, blockSymm (L ^ k) r a • x ∈ Y' ↔ x ∈ Y)
    {A A' : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ}
    (hA : pullback
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).toFun
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
      (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1 A' = A) :
    reconstructionSubstitutionMap (sc := sc) (torusCast (L ^ k * N')) γ w ρ C C' Y' b μ h q
        (A' + fun l ↦ ((seam (n := fun _ ↦ L ^ k * N') α l : ℝ) : ℂ)) ∘ₗ
      firstLatticeSubst (MulAction.toPerm (blockSymm 1 r a))
        (latticeSymmetrySign N' (blockSymm 1 r a)) (blockSymm (L ^ k) r a)
        (latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a)) ![S', c • (C' * S' * C)] =
    firstLatticeSubst (MulAction.toPerm (blockSymm 1 r a))
        (latticeSymmetrySign N' (blockSymm 1 r a)) (blockSymm (L ^ k) r a)
        (latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a)) ![S', c • (C' * S' * C)] ∘ₗ
      reconstructionSubstitutionMap (sc := sc) (torusCast (L ^ k * N')) γ w ρ C C' Y b μ h q
        (A + fun l ↦ ((seam (n := fun _ ↦ L ^ k * N') α l : ℝ) : ℂ)) := by
  have hneg : ∀ X : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ,
      -(X + fun l ↦ ((seam (n := fun _ ↦ L ^ k * N') α l : ℝ) : ℂ)) =
        -X + fun l ↦ ((seam (n := fun _ ↦ L ^ k * N') (-α) l : ℝ) : ℂ) := fun X ↦ by
    funext l
    simp only [Pi.neg_apply, Pi.add_apply, map_neg, Complex.ofReal_neg, neg_add]
  have hχ' : ∀ ν, Complex.exp (Complex.I * q * (-α) (Set.powersetCard.ofSingleton ν)) = -1 :=
    fun ν ↦ by rw [Pi.neg_apply, Complex.ofReal_neg, mul_neg, Complex.exp_neg, hχ, inv_neg, inv_one]
  have hA' : pullback ((blockSymm (L ^ k) r a).toLatticeIsometry
      (torusCast_single (L ^ k * N'))).toFun
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).dirs
      ((blockSymm (L ^ k) r a).toLatticeIsometry (torusCast_single (L ^ k * N'))).sign
      (fun μ ↦ torusCast (L ^ k * N') (Pi.single μ 1)) 1 (-A') = -A := by
    rw [map_neg, hA]
  unfold reconstructionSubstitutionMap
  rw [hneg A, hneg A']
  exact localSubstitutionMap_comp_firstLatticeSubst _ _ _ _ _ _ _
    (fun b' β γ' ↦ mem_unitLabelsOver_blockSymm_iff hL r a hY b' β γ')
    (chamberNeighbor_chamberSiteAct _)
    (reconstructionInC_mul_kronecker_diagonal_blockSymm_add_seam hL q _ b μ r a hχ hY hS hB hA)
    (reconstructionOutC_mul_kronecker_diagonal_blockSymm_add_seam hL q _ b h r a α hY hS
      (fun r' ↦ hB r' _) hA)
    (barRow_reconstructionInC_mul_kronecker_diagonal_blockSymm_add_seam hL hCC q _ b μ r a hχ' hY
      hS hB c hA')
    (barRow_reconstructionOutC_mul_kronecker_diagonal_blockSymm_add_seam hL hCC q _ b h r a (-α)
      hY hS (fun r' ↦ hB r' _) c hA')

end Chamber

end AbelianGauge.Extraction

namespace ExteriorAlgebra

/-- **A substitution commuting with `a` lifts to the product generators** (the passage from the
generator form of `hsub` to the premise of `finiteActivity_finsetCongr`): if `R' ∘ a = a ∘ R`,
then `map (id × R') ∘ map (h × a) = map (h × a) ∘ map (id × R)` on the exterior algebra of
`V × W`, for every `h`. -/
theorem map_prodMap_id_map_prodMap {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (h : V →ₗ[R] V) {a T T' : W →ₗ[R] W}
    (hT : T' ∘ₗ a = a ∘ₗ T) (x : ExteriorAlgebra R (V × W)) :
    map (LinearMap.prodMap LinearMap.id T') (map (LinearMap.prodMap h a) x) =
      map (LinearMap.prodMap h a) (map (LinearMap.prodMap LinearMap.id T) x) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, map_comp_map, map_comp_map,
    LinearMap.prodMap_comp, LinearMap.prodMap_comp, LinearMap.id_comp, LinearMap.comp_id, hT]

end ExteriorAlgebra

namespace AbelianGauge.Extraction

section ChamberActivity

open EuclideanSpace ZMod CubicalCochain OddCover

variable {L k N' : ℕ} [NeZero L] [NeZero N'] {s : Type*} [DecidableEq s] [Fintype s]
  {γ : Fin (2 + 1) → Matrix s s ℂ} {w : Fin (2 + 2) → ℝ} {ρ : ℝ}

omit [NeZero L] [NeZero N'] in
/-- **The rows of `chamberFiniteActivity` at the antiperiodic connection pair**: the substitution
reads the cochain of `ζ.1 + ζ.2` with `ζ = (𝒜 + A_χ, 𝒞)`, `A_χ(l) = seam α (l)` on the links; as
a `1`-cochain this is the cochain of `𝒜 + 𝒞` plus `seam α` (`LatticeLink.equivCubicalCell`). -/
theorem cochain_add_seam_add {α : Set.powersetCard (Fin 3) 1 → ℝ}
    (𝒜 𝒞 : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) :
    (fun c ↦ ((𝒜 + fun l ↦ ((seam (n := fun _ ↦ L ^ k * N') α
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + 𝒞) (LatticeLink.equivCubicalCell.symm c)) =
      (fun c ↦ (𝒜 + 𝒞) (LatticeLink.equivCubicalCell.symm c)) +
        fun l ↦ ((seam (n := fun _ ↦ L ^ k * N') α l : ℝ) : ℂ) := by
  funext c
  simp only [Pi.add_apply, Equiv.apply_symm_apply]
  ring

/-- **The premise `hsub` of `finiteActivity_finsetCongr` at the chamber data at the SOURCE signs**
([NL1, eq:rgnl-lattice-symmetry], QED3.tex 31a47c5 l.12249–12260; the fermion connection of the
rows is `𝒜 + A_χ + 𝒞`, l.948–949, l.9056–9058): for odd `L`, `g = blockSymm (L^k) r a` moving
the polymer labels by `φ₀` (`hcube`), an even spin intertwiner `S S' = 1` of `r`, `C C' = 1` and
the antiperiodic character, the reconstruction substitutions of `chamberFiniteActivity` at the
pair `(𝒜 + A_χ, 𝒞)` and at the moved pair `(g 𝒜 + A_χ, g 𝒞)` satisfy
`sub_{φ₀ Y, (g 𝒜 + A_χ, g 𝒞)} (a x) = a (sub_{Y, (𝒜 + A_χ, 𝒞)} x)` for
`a = map (h × a_g)`, any `h` on the fluctuation generators
(`reconstructionSubstitutionMap_comp_firstLatticeSubst_blockSymm_add_seam`,
`pullback_connectionAct`, `ExteriorAlgebra.map_prodMap_id_map_prodMap`). -/
theorem map_prodMap_reconstructionSubstitutionMap_blockSymm_add_seam {K sc : ℕ}
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] (hL : Odd L)
    {C C' : Matrix s s ℂ} (hCC : C * C' = 1) (b μ h q : ℝ) (r : SignedPerm (Fin 3))
    (a : Fin 3 → ℤ) {α : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S') (c : ℂ)
    (φ₀ : (Fin 3 → ZMod K) ≃ (Fin 3 → ZMod K))
    (hcube : ∀ x : Fin 3 → ZMod (L ^ k * N'),
      cubeIndex sc K (blockSymm (L ^ k) r a • x) = φ₀ (cubeIndex sc K x))
    (hv : ((((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ)))
    (𝒜 𝒞 : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) (Y : Finset (Fin 3 → ZMod K))
    (u : ExteriorAlgebra ℂ ((((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))) :
    map (LinearMap.prodMap LinearMap.id (reconstructionSubstitutionMap (sc := sc)
        (torusCast (L ^ k * N')) γ w ρ C C' {x | cubeIndex sc K x ∈ φ₀.finsetCongr Y} b μ h q
        (fun c ↦ ((connectionAct (blockSymm (L ^ k) r a) 𝒜 + fun l ↦
          ((seam (n := fun _ ↦ L ^ k * N') α (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
          connectionAct (blockSymm (L ^ k) r a) 𝒞) (LatticeLink.equivCubicalCell.symm c))))
      (map (LinearMap.prodMap hv (firstLatticeSubst (MulAction.toPerm (blockSymm 1 r a))
        (latticeSymmetrySign N' (blockSymm 1 r a)) (blockSymm (L ^ k) r a)
        (latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a)) ![S', c • (C' * S' * C)])) u) =
    map (LinearMap.prodMap hv (firstLatticeSubst (MulAction.toPerm (blockSymm 1 r a))
        (latticeSymmetrySign N' (blockSymm 1 r a)) (blockSymm (L ^ k) r a)
        (latticeSymmetrySign (L ^ k * N') (blockSymm (L ^ k) r a)) ![S', c • (C' * S' * C)]))
      (map (LinearMap.prodMap LinearMap.id (reconstructionSubstitutionMap (sc := sc)
        (torusCast (L ^ k * N')) γ w ρ C C' {x | cubeIndex sc K x ∈ Y} b μ h q
        (fun c ↦ ((𝒜 + fun l ↦ ((seam (n := fun _ ↦ L ^ k * N') α
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + 𝒞)
            (LatticeLink.equivCubicalCell.symm c)))) u) := by
  have hY : ∀ x : Fin 3 → ZMod (L ^ k * N'),
      blockSymm (L ^ k) r a • x ∈ {x | cubeIndex sc K x ∈ φ₀.finsetCongr Y} ↔
      x ∈ {x | cubeIndex sc K x ∈ Y} := fun x ↦ by
    change cubeIndex sc K (blockSymm (L ^ k) r a • x) ∈ φ₀.finsetCongr Y ↔ cubeIndex sc K x ∈ Y
    rw [hcube, Equiv.finsetCongr_apply, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  have hconn : (fun c ↦ ((connectionAct (blockSymm (L ^ k) r a) 𝒜 + fun l ↦
      ((seam (n := fun _ ↦ L ^ k * N') α (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
      connectionAct (blockSymm (L ^ k) r a) 𝒞) (LatticeLink.equivCubicalCell.symm c)) =
      (fun c ↦ connectionAct (blockSymm (L ^ k) r a) (𝒜 + 𝒞)
        (LatticeLink.equivCubicalCell.symm c)) +
        fun l ↦ ((seam (n := fun _ ↦ L ^ k * N') α l : ℝ) : ℂ) := by
    rw [cochain_add_seam_add (connectionAct (blockSymm (L ^ k) r a) 𝒜)
      (connectionAct (blockSymm (L ^ k) r a) 𝒞), map_add]
  rw [hconn, cochain_add_seam_add 𝒜 𝒞]
  exact ExteriorAlgebra.map_prodMap_id_map_prodMap hv
    (reconstructionSubstitutionMap_comp_firstLatticeSubst_blockSymm_add_seam hL hCC b μ h q r a hχ
      hS hB c hY (pullback_connectionAct (blockSymm (L ^ k) r a) (𝒜 + 𝒞))) u

end ChamberActivity

end AbelianGauge.Extraction

namespace AbelianGauge.Extraction

section ChamberLocal

open OddCover Polymer

variable {n L M Nu Nc : ℕ} [NeZero n] [NeZero L] [NeZero M] [NeZero Nu] [NeZero Nc]
  [LinearOrder (ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2))] {B₁ : Type*} [Fintype B₁]
  [LinearOrder (FirstLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁)]

/-- **The local terms of the first localization are lattice covariant on all connection pairs**
(the premise `hI` of `finiteActivity_finsetCongr` at the chamber data, before the extension to the
fluctuation generators; QED3.tex 31a47c5 l.12414–12421 with eq:rgnl-lattice-symmetry
l.12249–12260): under the hypotheses of
`isLatticeCovariant_localInteraction_of_mem_chamberActivitySpace`, the local terms of the
normalized remainder are covariant at every connection pair, so also at the photon pairs
`(𝒜, 𝒞)` read by `E_k^#` at the antiperiodic character
(`isLatticeCovariant_univ_remainderFamily_of_mem_chamberActivitySpace`,
`IsLatticeCovariant.localInteraction`). -/
theorem isLatticeCovariant_univ_localInteraction_of_mem_chamberActivitySpace
    (hMN : M * Nc = Nu) (hLN : 2 * (L + 2) ≤ L * Nc) (hL : Odd L) (hnM : Odd (n * M))
    {e ε α κ R₀ : ℝ} (he : 0 < e)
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
        ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ]) Set.univ fun X ζ ↦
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
  (isLatticeCovariant_univ_remainderFamily_of_mem_chamberActivitySpace hMN hLN hL hnM he h𝓔 hS r
    hr hSr a' ρu εu ν).localInteraction
    (cubeIndex_chamberSiteAct_blockSymm (Nc := Nc) hMN hL hnM r a')
    (fun v β ↦ firstLatticeSubst_ordinaryGen ρu εu _ _ _ 0 v β)
    (fun v β ↦ firstLatticeSubst_ordinaryGen ρu εu _ _ _ 1 v β)
    (fun v ↦ latticeSymmetrySign_mul_self _ _ _) (by simp) ν m

end ChamberLocal

end AbelianGauge.Extraction

namespace AbelianGauge.Extraction

section FirstFamilyLattice

open EuclideanSpace ZMod CubicalCochain OddCover

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **`hG` for the bilinears of NLM1's `G₁` at the chamber data** (eq:rgnl-G1, the lattice line of
eq:rgnl-lattice-symmetry for `G₁`, QED3.tex 31a47c5 l.12249–12260; reduction, NOT the source
statement: the spin intertwiner `(S, S')` of `r` (with `M₁ᵀ = S`, e.g. `M₁ = Sᵀ` of RN1's
`a_{g̃}`) is a premise, RN1's spin data; Divergences NLM1-8.1-M′ (d4)): at FBM1's source frame (fine
phases `e^{i q τ_k B}`, coarse transports `e^{i q τ(z', z) B}`), for odd `L`, `M = L^{i+1}`,
`K' ≥ 13`, the cube symmetry `g = blockSymm (L^k M) r t`, the antiperiodic character
`e^{i q α {ν}} = -1` and every bond field `𝒜`, RN1's substitution
`a_g = firstLatticeSubst g_B ε_{g_B} g ε ![S', M₁]` (`g_B = blockSymm L r t''` on the unit blocks,
`ε_{g_B}` its antiperiodic signs, any signs `ε` of the fine sites) carries the bilinear
`⟨Ψ̄, M_k(X, 𝒜 + A_χ) Ψ⟩` of `G₁` to `⟨Ψ̄, M_k(g X, g 𝒜 + A_χ) Ψ⟩`
(`weakenedDiracPrimitive_chamber_pullback_blockSymm_add_seam` at `B = g 𝒜`,
`pullback_connectionAct`, `map_firstLatticeSubst_gaussianForm_fromBlocks`; the unit signs
`ε_{g_B}` cancel the `±1` twist,
`latticeSymmetrySign_blockSymm`). Both terms of `G₁` are of this form (at `𝒜 + 𝒞` and at
`𝒜 + 𝒞 + Z(s')`). -/
theorem map_firstLatticeSubst_gaussianForm_weakenedDiracCell_blockSymm_add_seam
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s (Fin 3 → ZMod
      (L * (L ^ (i + 1) * K'))))] (hL : Odd L) (hK' : 13 ≤ K') (m q : ℝ) (Γ : Matrix s s ℂ) (a b' :
      ℝ)
    (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ) {S S' M₁ : Matrix s s ℂ} (hS : S * S' = 1)
    (hM₁ : M₁ᵀ * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {α : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1)
    (ε : (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) → ℂ)
    (𝒜 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ) (X : Finset (Fin
      3 → ZMod (L * K'))) :
    map (firstLatticeSubst (MulAction.toPerm (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ : Fin 3
    ↦ ((L ^
      i / 2 : ℕ) : ℤ)) - r • (fun _ : Fin 3 ↦ ((L ^ i / 2 : ℕ) : ℤ))))) (latticeSymmetrySign (L *
      (L ^ (i +
      1) * K')) (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ : Fin 3 ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r
      • (fun _ : Fin 3
      ↦ ((L ^ i / 2 : ℕ) : ℤ))))) (blockSymm (L ^ k * L ^ (i + 1)) r t) ε ![S', M₁]) (gaussianForm
      (fromBlocks (weakenedDiracCell (sc := L ^ k * L ^ (i + 1)) γ w ρ (ZMod.torusCast (L ^ k * (L *
      (L ^ (i + 1) * K')))) L (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ (nestedPhaseMap
      (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift) (torusBlockIndex L (L
      ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) *
      K')))) L k (L * (L ^ (i + 1) * K')))) q a b' (L ^ k) (𝒜 + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k
      * (L * (L ^ (i + 1) * K')))) α (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) X) 0 0 0 : Matrix
      (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s (Fin 3 → ZMod (L * (L ^
      (i + 1) * K')))) (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s (Fin 3 →
      ZMod (L * (L ^ (i + 1) * K')))) ℂ)) =
      gaussianForm (fromBlocks (weakenedDiracCell (sc := L ^ k * L ^ (i + 1)) γ w ρ (ZMod.torusCast
        (L ^ k * (L * (L ^ (i + 1) * K')))) L (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^
        k * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) * K')))) q a b' (L ^ k) (connectionAct
        (blockSymm (L ^ k * L ^ (i + 1)) r t) 𝒜 + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^
        (i + 1) * K')))) α (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) ((MulAction.toPerm
        (blockSymm 1 r t)).finsetCongr X)) 0 0 0 : Matrix (FirstLeg (L ^ k * (L * (L ^ (i + 1) *
        K'))) (L ^ k * L ^ (i + 1)) s (Fin 3 → ZMod (L * (L ^ (i + 1) * K')))) (FirstLeg (L ^ k * (L
        * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s (Fin 3 → ZMod (L * (L ^ (i + 1) * K')))) ℂ)
        := by
  have hcub : (fun c ↦ (𝒜 + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) α
    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) = (pullback
    ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L * (L
    ^ (i + 1) * K'))))).toFun ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
    (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs ((blockSymm (L ^ k * L ^ (i +
    1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign (fun
    μ ↦ ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 (fun c ↦ connectionAct
    (blockSymm (L ^ k * L ^ (i + 1)) r t) 𝒜 (LatticeLink.equivCubicalCell.symm c)) + (fun b ↦ ((seam
    (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) α b : ℝ) : ℂ))) := by
    rw [pullback_connectionAct]
    funext c
    simp only [Pi.add_apply, Equiv.apply_symm_apply]
  have hcub' : (fun c ↦ (connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) 𝒜 + (fun l ↦ ((seam (n
    := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) α (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
    (LatticeLink.equivCubicalCell.symm c)) = ((fun c ↦ connectionAct (blockSymm (L ^ k * L ^ (i +
    1)) r t) 𝒜 (LatticeLink.equivCubicalCell.symm c)) + (fun b ↦ ((seam (n := fun _ ↦ (L ^ k * (L *
    (L ^ (i + 1) * K')))) α b : ℝ) : ℂ))) := by
    funext c
    simp only [Pi.add_apply, Equiv.apply_symm_apply]
  unfold weakenedDiracCell
  rw [hcub, hcub']
  have hM := AffineSignedPerm.weakenedDiracPrimitive_chamber_pullback_blockSymm_add_seam (n := 2) γ
      w ρ
    hL hK' (m + ρ / 2 * ∑ i, w i) q Γ a b' r t hS hB hχ cubeNeighbours
    (MulAction.toPerm (blockSymm 1 r t)) (cubeNeighbours_smul (blockSymm 1 r t)) X
    (fun c ↦ connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) 𝒜
        (LatticeLink.equivCubicalCell.symm c))
  rw [hM, map_firstLatticeSubst_gaussianForm_fromBlocks, Equiv.finsetCongr_apply,
    Finset.map_eq_image, Equiv.coe_toEmbedding]
  congr 2
  have hd : ∀ b : Fin 3 → ZMod (L * (L ^ (i + 1) * K')),
      latticeSymmetrySign (L * (L ^ (i + 1) * K')) (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ :
      Fin 3 ↦
          ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ : Fin 3 ↦ ((L ^ i / 2 : ℕ) : ℤ)))) b *
        latticeSymmetrySign (L ^ (i + 1) * K') (blockSymm 1 r (((L ^ i : ℕ) : ℤ) • t + (fun _ : Fin
        3 ↦ ((L
            ^ i / 2 : ℕ) : ℤ)) - r • (fun _ : Fin 3 ↦ ((L ^ i / 2 : ℕ) : ℤ))))
          (torusBlockIndex L (L ^ (i + 1) * K') b) = 1 := fun b ↦ by
    rw [latticeSymmetrySign_blockSymm hL]
    exact latticeSymmetrySign_mul_self _ _ _
  have key := submatrix_diagonal_mul_one_kronecker_transpose_mul_eq
    (MulAction.toPerm (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ : Fin 3 ↦ ((L ^ i / 2 : ℕ) :
    ℤ)) - r •
        (fun _ : Fin 3 ↦ ((L ^ i / 2 : ℕ) : ℤ))))) hd hS hM₁
  exact key _

/-- **`hG` for NLM1's `G₁` at the chamber data** (eq:rgnl-G1, the premise `hG` of
`finiteActivity_finsetCongr` at `i = 0` for the lattice line of eq:rgnl-lattice-symmetry, QED3.tex
31a47c5 l.12249–12260; reduction, NOT the source statement: the spin intertwiner `(S, S')` of `r`
with `M₁ᵀ = S` is a premise, and the photon field is covariant, `hZ`, the premise discharged by
`weakenedBasisFluctuation_boxSignedPerm`; Divergences NLM1-8.1-M′ (d4)): at FBM1's source frame,
for odd `L`, `M = L^{i+1}`, `K' ≥ 13`, the cube symmetry `g = blockSymm (L^k M) r t` and the
antiperiodic character, `G₁'(g X, σ) = a_g G₁(X, σ ∘ ψ)` for the families at `(𝒜 + A_χ, 𝒞)` and at
the moved pair `(g 𝒜 + A_χ, g 𝒞)` with photon fields `Z(s')`, `Z'(s') = g Z(s' ∘ ψ)`
(`map_firstLatticeSubst_gaussianForm_weakenedDiracCell_blockSymm_add_seam` at `𝒜 + 𝒞` and at
`𝒜 + 𝒞 + Z(s')`). -/
theorem weakenedFirstFamily_zero_finsetCongr_blockSymm_add_seam
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s (Fin 3 → ZMod
        (L * (L ^ (i + 1) * K'))))] (hL : Odd L) (hK' : 13 ≤ K') (m q : ℝ) (Γ : Matrix s s ℂ) (a b'
        α : ℝ)
    (V V' : Matrix s s ℂ) (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ) {S S' M₁ : Matrix s s ℂ}
    (hS : S * S' = 1) (hM₁ : M₁ᵀ * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (ε : (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) → ℂ) {Zf Zf' : (((Fin 3 → ZMod (L * K'))
        ⊕ (Fin 3 → ZMod K')) → ℂ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K'))))
        (Fin 3) → ℂ)} (ψ : (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K')))
        ≃ (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))))
    (hZ : ∀ σ : (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))) → ℂ, Zf'
        (fun j ↦ σ (Sum.inl j)) = connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) (Zf (fun j ↦ σ
        (ψ (Sum.inl j)))))
    (𝒜 𝒞 : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ)) (E E' :
        Finset (Fin 3 → ZMod (L * K')) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) *
        K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3)
        → ℂ) → ExteriorAlgebra ℂ ((FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1))
        s (Fin 3 → ZMod (L * (L ^ (i + 1) * K')))) ×ₗ Fin 2 → ℂ))
    (y y' : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ ((FirstLeg (L ^ k * (L * (L ^ (i + 1)
        * K'))) (L ^ k * L ^ (i + 1)) s (Fin 3 → ZMod (L * (L ^ (i + 1) * K')))) ×ₗ Fin 2 → ℂ))
    (X : Finset (Fin 3 → ZMod (L * K'))) (σ : (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin
        3 → ZMod (L * K'))) → ℂ) :
    weakenedFirstFamily (sc := L ^ k * L ^ (i + 1)) γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1)
        * K')))) L (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ (nestedPhaseMap
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift) (torusBlockIndex L
        (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i +
        1) * K')))) L k (L * (L ^ (i + 1) * K')))) q a b' α (L ^ k) V V' Zf' (connectionAct
        (blockSymm (L ^ k * L ^ (i + 1)) r t) 𝒜 + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^
        (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (connectionAct (blockSymm
        (L ^ k * L ^ (i + 1)) r t) 𝒞) E' y' 0 ((MulAction.toPerm (blockSymm 1 r t)).finsetCongr X) σ
        =
      map (firstLatticeSubst (MulAction.toPerm (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L
          ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))) (latticeSymmetrySign (L * (L ^
          (i + 1) * K')) (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r
          • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))) (blockSymm (L ^ k * L ^ (i + 1)) r t) ε ![S', M₁])
          (weakenedFirstFamily (sc := L ^ k * L ^ (i + 1)) γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^
          (i + 1) * K')))) L (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ (nestedPhaseMap
          (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift) (torusBlockIndex L
          (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i
          + 1) * K')))) L k (L * (L ^ (i + 1) * K')))) q a b' α (L ^ k) V V' Zf (𝒜 + (fun l ↦ ((seam
          (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ)
          : ℂ))) 𝒞 E y 0 X (σ ∘ ψ)) := by
  have key := fun 𝒜' ↦ map_firstLatticeSubst_gaussianForm_weakenedDiracCell_blockSymm_add_seam γ w ρ
    hL hK' m q Γ a b' r t hS hM₁ hB hχ ε 𝒜' X
  simp only [weakenedFirstFamily, Matrix.cons_val_zero, Function.comp_apply, map_sub]
  rw [show 𝒜 + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + 𝒞 + Zf (fun j ↦ σ (ψ (Sum.inl j))) = (𝒜 + 𝒞 + Zf
      (fun j ↦ σ (ψ (Sum.inl j)))) + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) *
      K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) by abel,
    show 𝒜 + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + 𝒞 = (𝒜 + 𝒞) + (fun l ↦ ((seam (n := fun _ ↦ (L
        ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) by abel,
        key, key]
  simp only [map_add]
  rw [← hZ, show connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) 𝒜 + (fun l ↦ ((seam (n := fun _
      ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
      connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) 𝒞 + Zf' (fun j ↦ σ (Sum.inl j)) =
      connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) 𝒜 + connectionAct (blockSymm (L ^ k * L ^
      (i + 1)) r t) 𝒞 + Zf' (fun j ↦ σ (Sum.inl j)) + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L
      ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) by abel,
    show connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) 𝒜 + (fun l ↦ ((seam (n := fun _ ↦ (L ^
        k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
        connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) 𝒞 = connectionAct (blockSymm (L ^ k * L
        ^ (i + 1)) r t) 𝒜 + connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) 𝒞 + (fun l ↦ ((seam
        (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) :
        ℂ)) by abel]

end FirstFamilyLattice

section SeamTransport

open OddCover CubicalCochain ZMod

/-- **`negOnePow` of a finite sum** is the product of the `negOnePow`s. -/
theorem _root_.Int.negOnePow_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).negOnePow = ∏ i ∈ s, (f i).negOnePow := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [sum_cons, prod_cons, Int.negOnePow_add, ih]

/-- If `e^x = -1`, then `e^{x d} = (-1)^d` (`Int.negOnePow`) for every integer `d`. -/
theorem exp_mul_intCast_of_exp_eq_neg_one {x : ℂ} (hx : Complex.exp x = -1) (d : ℤ) :
    Complex.exp (x * d) = ((d.negOnePow : ℤˣ) : ℤ) := by
  rw [mul_comm, Complex.exp_int_mul, hx]
  rcases Int.even_or_odd d with h | h
  · rw [h.neg_one_zpow, Int.negOnePow_even _ h]; simp
  · rw [h.neg_one_zpow, Int.negOnePow_odd _ h]; simp

/-- **The transport of the seam connection on the cover** at the antiperiodic character
(`e^{i q α {ν}} = -1`, QED3.tex 31a47c5 l.948–949): for a covering pair with
`2 |z'_μ - z_μ| < K`, `U_{A_χ}(z mod K, z' mod K) = sgn(z') sgn(z)`, the antiperiodic signs
`latticeFermionSign K`. On the cover the seam is the gradient of `Ω(y) = ∑_μ α {μ} ⌊y_μ / K⌋`
(`seam_torusCast_eq_gradient`), so each of the six coordinate-order paths sums to
`Ω(z') - Ω(z)` (`pairTransport_latticeProj`, `contourSumₗ_gradient`). -/
theorem pairTransport_seam_latticeProj {n K : ℕ} [NeZero K] {q : ℝ}
    {α : Set.powersetCard (Fin (n + 1)) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1)
    {z z' : Fin (n + 1) → ℤ} (h : ∀ μ, 2 * |z' μ - z μ| < K) :
    pairTransport q (fun l ↦ ((seam (n := fun _ ↦ K) α (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
        (latticeProj K z) (latticeProj K z') =
      latticeFermionSign K z' * latticeFermionSign K z := by
  rw [pairTransport_latticeProj q _ h, LinearMap.complexExtend_apply]
  have hre : (fun l : LatticeLink (Fin (n + 1) → ℤ) (Fin (n + 1)) ↦
      (((seam (n := fun _ ↦ K) α (LatticeLink.equivCubicalCell (linkLatticeProj K l)) : ℝ) :
        ℂ)).re) = gradient (fun ν ↦ (Pi.single ν 1 : Fin (n + 1) → ℤ))
        (fun y ↦ ∑ μ, α (Set.powersetCard.ofSingleton μ) * ((y μ / (K : ℤ) : ℤ) : ℝ)) := by
    funext l
    rw [Complex.ofReal_re]
    exact seam_torusCast_eq_gradient α l
  have him : (fun l : LatticeLink (Fin (n + 1) → ℤ) (Fin (n + 1)) ↦
      (((seam (n := fun _ ↦ K) α (LatticeLink.equivCubicalCell (linkLatticeProj K l)) : ℝ) :
        ℂ)).im) = 0 := by
    funext l
    simp
  have hend : z + ∑ ν, (z' - z) ν • (Pi.single ν 1 : Fin (n + 1) → ℤ) = z' := by
    funext μ
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hre, him, map_zero, contourSumₗ_gradient, hend, ← Finset.sum_sub_distrib]
  simp only [← mul_sub, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.mul_sum, Complex.exp_sum]
  rw [latticeFermionSign, latticeFermionSign, ← Int.cast_mul, ← Units.val_mul,
    ← Int.negOnePow_add, show ∑ μ, z' μ / (K : ℤ) + ∑ μ, z μ / (K : ℤ) =
      ∑ μ, (z' μ / (K : ℤ) - z μ / (K : ℤ)) + 2 * ∑ μ, z μ / (K : ℤ) by
        rw [Finset.sum_sub_distrib]; ring,
    Int.negOnePow_add, Int.negOnePow_two_mul, mul_one, Int.negOnePow_sum, Units.coe_prod,
    Int.cast_prod]
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  rw [← exp_mul_intCast_of_exp_eq_neg_one (hχ μ)]
  congr 1
  push_cast
  ring

/-- The transport of a sum of link fields is the product of the transports. -/
theorem pairTransport_add {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (q : ℝ)
    (B B' : LatticeLink (ι → ZMod m) ι → ℂ) (c c' : ι → ZMod m) :
    pairTransport q (B + B') c c' = pairTransport q B c c' * pairTransport q B' c c' := by
  rw [pairTransport, pairTransport, pairTransport, map_add, mul_add, Complex.exp_add]

/-- **The seam transport under a lattice symmetry** (antiperiodic character): for a pair without
a tie, `2 |(c' - c)_μ| < K` in the periodic offset, `U_{A_χ}(g c, g c') = ε_g(c) ε_g(c')
U_{A_χ}(c, c')`, `ε_g = latticeSymmetrySign K g` (`pairTransport_seam_latticeProj` at the lifts
`z`, `z + d` and `g z`, `g (z + d)`; `latticeFermionSign_smul_mul`). -/
theorem pairTransport_seam_smul {n K : ℕ} [NeZero K] {q : ℝ}
    {α : Set.powersetCard (Fin (n + 1)) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1)
    (g : AffineSignedPerm (Fin (n + 1))) {c c' : Fin (n + 1) → ZMod K}
    (h : ∀ μ, 2 * (c' μ - c μ).valMinAbs.natAbs < K) :
    pairTransport q (fun l ↦ ((seam (n := fun _ ↦ K) α (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
        (g • c) (g • c') =
      latticeSymmetrySign K g c * latticeSymmetrySign K g c' *
        pairTransport q
          (fun l ↦ ((seam (n := fun _ ↦ K) α (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) c c' := by
  obtain ⟨z, rfl⟩ : ∃ z, latticeProj K z = c := ⟨torusLift c, torusCast_torusLift K c⟩
  obtain ⟨d, hd, rfl⟩ : ∃ d : Fin (n + 1) → ℤ, (∀ μ, 2 * |d μ| < K) ∧
      latticeProj K (z + d) = c' := by
    refine ⟨torusOffset (latticeProj K z) c', fun μ ↦ ?_, ?_⟩
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast h μ
    · funext μ
      simp [latticeProj, torusOffset, ZMod.coe_valMinAbs]
  have hd' : ∀ μ, 2 * |(z + d) μ - z μ| < K := fun μ ↦ by
    simpa only [Pi.add_apply, add_sub_cancel_left] using hd μ
  have hgd : ∀ μ, 2 * |(g • (z + d)) μ - (g • z) μ| < K := fun μ ↦ by
    have e : g • (z + d) - g • z = g.right • d := by
      rw [AffineSignedPerm.smul_def, AffineSignedPerm.smul_def, smul_add]
      abel
    have e' := congrFun e μ
    rw [Pi.sub_apply] at e'
    rw [e', SignedPerm.smul_apply]
    rcases Int.units_eq_one_or (g.right.left μ) with hs | hs
    · simpa [hs] using hd _
    · simpa [hs] using hd _
  have hgc : ∀ x : Fin (n + 1) → ℤ, g • latticeProj K x = latticeProj K (g • x) := fun x ↦
    smul_intCast g x
  rw [hgc, hgc, pairTransport_seam_latticeProj hχ hgd, pairTransport_seam_latticeProj hχ hd',
    ← latticeFermionSign_smul_mul, ← latticeFermionSign_smul_mul]
  linear_combination (-(latticeFermionSign K (g • (z + d)) * latticeFermionSign K (g • z))) *
      latticeFermionSign_mul_self (ι := Fin (n + 1)) K z -
    (latticeFermionSign K (g • (z + d)) * latticeFermionSign K (g • z) *
      latticeFermionSign K z * latticeFermionSign K z) *
      latticeFermionSign_mul_self (ι := Fin (n + 1)) K (z + d)


/-- **The Hölder quotient relabelled along the pairs**: for an equivalence `e` of the pairs and
`φ` of the sites with `fst ∘ e = φ ∘ fst`, `snd ∘ e = φ ∘ snd`,
`(δ_{D, U} A)(e ·, f ·) = δ_{D ∘ e, U ∘ e} A(φ ·, f ·)`. -/
theorem submatrix_holderQuotient_mul {Q V n m s : Type*} [Fintype V] [DecidableEq V] [Fintype s]
    [DecidableEq s] (fst snd : Q → V) (D : Q → ℝ) (U : Q → ℂ) (A : Matrix (V × s) n ℂ)
    (e : Q ≃ Q) (φ : V ≃ V) (f : m → n) (hfst : ∀ x, fst (e x) = φ (fst x))
    (hsnd : ∀ x, snd (e x) = φ (snd x)) :
    (holderQuotient (s := s) fst snd D U * A).submatrix (e.prodCongr (Equiv.refl s)) f =
      holderQuotient (s := s) fst snd (D ∘ e) (U ∘ e) *
        A.submatrix (φ.prodCongr (Equiv.refl s)) f := by
  ext ⟨x, σ⟩ b
  simp only [submatrix_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    holderQuotient_mul_apply, hfst, hsnd, Function.comp_apply]


/-- **The pair transports at the seam-shifted connection are lattice covariant up to the
antiperiodic signs** ([RN1, §2.1–2.2] with QED3.tex 31a47c5 l.948–949): for a pair without a tie,
`U_{g B + A_χ}(g c, g c') = ε_g(c) ε_g(c') U_{B + A_χ}(c, c')` (`pairTransport_connectionAct`,
`pairTransport_seam_smul`). -/
theorem pairTransport_connectionAct_add_seam {N : ℕ} [NeZero N] (q : ℝ)
    (g : AffineSignedPerm (Fin 3)) {α : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1)
    (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) {c c' : Fin 3 → ZMod N}
    (h : ∀ μ, 2 * (c' μ - c μ).valMinAbs.natAbs < N) :
    pairTransport q (connectionAct g B + fun l ↦
        ((seam (n := fun _ ↦ N) α (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) (g • c) (g • c') =
      latticeSymmetrySign N g c * latticeSymmetrySign N g c' * pairTransport q (B + fun l ↦
        ((seam (n := fun _ ↦ N) α (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) c c' := by
  rw [pairTransport_add, pairTransport_add, pairTransport_connectionAct q g B h,
    pairTransport_seam_smul hχ g h]
  ring

/-- A Hölder pair of cube side `s_c` with `2 s_c < N` has no tie in its periodic offset. -/
theorem two_mul_natAbs_valMinAbs_lt_of_holderPair {N sc : ℕ} (hsc : 2 * sc < N)
    (x : HolderPair N sc) (μ : Fin 3) : 2 * (x.1.2.1 μ - x.1.1.1 μ).valMinAbs.natAbs < N := by
  have h1 := ZMod.natAbs_valMinAbs_le_torusSupDist x.1.2.1 x.1.1.1 μ
  rw [ZMod.torusSupDist_comm] at h1
  have h2 := x.2.2
  omega

/-- **The row identity from a covariance with signs**: if
`H = diag(d) (1 ⊗ S') H'' (1 ⊗ S) diag(d')`, `S S' = 1` and `d' ε_u = 1`, then
`H (1 ⊗ S') diag(ε_u) = (1 ⊗ S') diag(d) H''`. -/
theorem mul_one_kronecker_mul_diagonal_eq_of_eq {C B s : Type*} [Fintype C] [DecidableEq C]
    [Fintype B] [DecidableEq B] [Fintype s] [DecidableEq s] {H H'' : Matrix (C × s) (B × s) ℂ}
    {d : C → ℂ} {d' εu : B → ℂ} {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hd : ∀ b, d' b * εu b = 1)
    (hH : H = diagonal (fun v : C × s ↦ d v.1) * ((1 : Matrix C C ℂ) ⊗ₖ S' * H'' *
      (1 : Matrix B B ℂ) ⊗ₖ S) * diagonal (fun e : B × s ↦ d' e.1)) :
    H * ((1 : Matrix B B ℂ) ⊗ₖ S') * diagonal (fun e : B × s ↦ εu e.1) =
      (1 : Matrix C C ℂ) ⊗ₖ S' * diagonal (fun v : C × s ↦ d v.1) * H'' := by
  have h2 : (1 : Matrix B B ℂ) ⊗ₖ S * (1 : Matrix B B ℂ) ⊗ₖ S' = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hS, one_kronecker_one]
  have h3 : diagonal (fun e : B × s ↦ d' e.1) * diagonal (fun e : B × s ↦ εu e.1) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun e ↦ hd e.1)
  rw [hH]
  calc _ = diagonal (fun v : C × s ↦ d v.1) * ((1 : Matrix C C ℂ) ⊗ₖ S' * H'') *
        ((1 : Matrix B B ℂ) ⊗ₖ S * (diagonal (fun e : B × s ↦ d' e.1) *
          (1 : Matrix B B ℂ) ⊗ₖ S') * diagonal (fun e : B × s ↦ εu e.1)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [diagonal_mul_kronecker_one, ← Matrix.mul_assoc ((1 : Matrix B B ℂ) ⊗ₖ S), h2,
          Matrix.one_mul, h3, Matrix.mul_one, ← Matrix.mul_assoc, diagonal_mul_kronecker_one]

end SeamTransport

section SharpChamber

open OddCover CubicalCochain ZMod

variable {N sc : ℕ} [NeZero N] {s B₁ : Type*} [Fintype s] [DecidableEq s] [Fintype B₁]
  [DecidableEq B₁]


/-- **The evaluated rows under the lattice substitution** (the abstract step of the premise
`hE` of `firstLatticeSubst_comp_pairMap_shiftRows` for NLM1's `H_k^#`, QED3.tex 31a47c5
l.11370–11386): if the fields satisfy `H (1 ⊗ M) diag(ε_u) = (1 ⊗ M) diag(ε) H'(g̃ ·, ρ ·)`, the
Hölder weights are invariant and the transports satisfy `U'(g x) = ε(fst x) ε(snd x) U(x)` with
`ε² = 1`, then `(evalMatrix H δ_U)ᵀ (1 ⊗ M) diag(ε_u) = K_act diag(ε ∘ legSite)
(evalMatrix H' δ_{U'})ᵀ(g̃ ·, ρ ·)` (`holderQuotient_mul_one_kronecker`,
`holderQuotient_mul_diagonal_mul`). -/
theorem evalMatrix_transpose_mul_firstLatticeMatrix (ρ : B₁ ≃ B₁) (εu : B₁ → ℂ)
    (g : AffineSignedPerm (Fin 3)) {ε : (Fin 3 → ZMod N) → ℂ} (hε : ∀ x, ε x * ε x = 1)
    (M : Matrix s s ℂ) {H H' : Matrix (ChamberSite N × s) (B₁ × s) ℂ}
    {D : HolderPair N sc → ℝ} {U U' : HolderPair N sc → ℂ}
    (hH : H * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M) * diagonal (fun e : B₁ × s ↦ εu e.1) =
      ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ M) *
        diagonal (fun v : ChamberSite N × s ↦ ε v.1.1) *
        H'.submatrix ((chamberSiteAct g).prodCongr (Equiv.refl s)) (ρ.prodCongr (Equiv.refl s)))
    (hD : ∀ x, D (holderPairAct g x) = D x)
    (hU : ∀ x, U' (holderPairAct g x) = ε x.1.1.1 * ε x.1.2.1 * U x) :
    (evalMatrix H (holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2) D
        U))ᵀ * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M) * diagonal (fun e : B₁ × s ↦ εu e.1) =
      fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ M) 0 0
          ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ M) *
        diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) *
        (evalMatrix H' (holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1)
          (fun x ↦ x.1.2) D U'))ᵀ.submatrix (legAct g) (ρ.prodCongr (Equiv.refl s)) := by
  have hε0 : ∀ x, ε x ≠ 0 := fun x h ↦ by simpa [h] using hε x
  have hleg : (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) =
      Sum.elim (fun v : ChamberSite N × s ↦ ε v.1.1) fun ζ : HolderPair N sc × s ↦
        ε ζ.1.1.1.1 := by
    funext ξ
    rcases ξ with ξ | ξ <;> rfl
  have hδ := submatrix_holderQuotient_mul (s := s) (fun x : HolderPair N sc ↦ x.1.1)
    (fun x ↦ x.1.2) D U' H' (holderPairAct g) (chamberSiteAct g) (ρ.prodCongr (Equiv.refl s))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hUD : holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
      (D ∘ holderPairAct g) (U' ∘ holderPairAct g) =
      holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2) D
        (fun x ↦ U x * ε x.1.2.1 / ε x.1.1.1) := by
    have h1 : D ∘ holderPairAct g = D := funext hD
    have h2 : U' ∘ holderPairAct g = fun x ↦ U x * ε x.1.2.1 / ε x.1.1.1 := by
      funext x
      rw [Function.comp_apply, hU, div_eq_mul_inv, inv_eq_of_mul_eq_one_right (hε _)]
      ring
    rw [h1, h2]
  have hsub : (evalMatrix H' (holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1)
      (fun x ↦ x.1.2) D U'))ᵀ.submatrix (legAct g) (ρ.prodCongr (Equiv.refl s)) =
      fromRows (H'.submatrix ((chamberSiteAct g).prodCongr (Equiv.refl s))
        (ρ.prodCongr (Equiv.refl s)))
        ((holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2) D U' *
          H').submatrix ((holderPairAct g).prodCongr (Equiv.refl s))
          (ρ.prodCongr (Equiv.refl s))) := by
    ext (i | i) j <;> rfl
  rw [hsub, hδ, hUD, evalMatrix, transpose_fromCols, transpose_transpose, transpose_transpose,
    fromRows_mul, fromRows_mul, Matrix.mul_assoc (holderQuotient _ _ _ _), Matrix.mul_assoc
    (holderQuotient _ _ _ _), hH, hleg, ← fromBlocks_diagonal,
    fromBlocks_multiply, fromBlocks_mul_fromRows]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1
  simp only [← Matrix.mul_assoc]
  rw [holderQuotient_mul_one_kronecker]
  simp only [Matrix.mul_assoc]
  exact congrArg _ (holderQuotient_mul_diagonal_mul (s := s) _ _ D U
    (c := fun x : ChamberSite N ↦ ε x.1) (fun x ↦ hε0 x.1) _)

end SharpChamber

section SharpConj

variable {N sc : ℕ} [NeZero N] {s B₁ : Type*} [Fintype s] [DecidableEq s] [Fintype B₁]
  [DecidableEq B₁]

omit [DecidableEq s] in
/-- **The shift blocks of the conjugated sharp shifts**: `(1 ⊗ V') J (1 ⊗ V)` on the
first-localization legs is `fromBlocks 0 0 (K_act(V') E (1 ⊗ V)) 0` for `J = fromBlocks 0 0 E 0`. -/
theorem one_kronecker_firstLegChart_mul_fromBlocks_mul (V V' : Matrix s s ℂ)
    (E : Matrix (ActivityLeg N sc s) (B₁ × s) ℂ) :
    ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
        (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ V').submatrix firstLegChart
        firstLegChart * (fromBlocks 0 0 E 0 : Matrix (FirstLeg N sc s B₁) (FirstLeg N sc s B₁) ℂ) *
      ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
        (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ V).submatrix firstLegChart
        firstLegChart =
      fromBlocks 0 0 (fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ V') 0 0
        ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ V') * E *
          ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V)) 0 := by
  rw [submatrix_firstLegChart_one_kronecker, submatrix_firstLegChart_one_kronecker,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

/-- **The barred shift-block covariance from the unbarred one**: if
`E (1 ⊗ S') diag(ε_u) = K_act(S') diag(ε ∘ legSite) E'(g̃ ·, ρ ·)`, `V V' = 1` and
`M₁ = c (V' S' V)`, the conjugated blocks `K_act(V') E (1 ⊗ V)` satisfy the same identity at
`M₁`. -/
theorem conj_shiftBlock_mul_firstLatticeMatrix (ρ : B₁ ≃ B₁) (εu : B₁ → ℂ)
    (g : AffineSignedPerm (Fin 3)) (ε : (Fin 3 → ZMod N) → ℂ) {S' V V' : Matrix s s ℂ}
    (hV : V * V' = 1) (c : ℂ) {E E' : Matrix (ActivityLeg N sc s) (B₁ × s) ℂ}
    (hE : E * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S') * diagonal (fun e : B₁ × s ↦ εu e.1) =
      fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ S') 0 0
          ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ S') *
        diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) *
        E'.submatrix (legAct g) (ρ.prodCongr (Equiv.refl s))) :
    fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ V') 0 0
        ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ V') * E *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V) * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ (c • (V' * S' * V))) *
        diagonal (fun e : B₁ × s ↦ εu e.1) =
      fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ (c • (V' * S' * V))) 0 0
          ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ (c • (V' * S' * V))) *
        diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) *
        (fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ V') 0 0
          ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ V') * E' *
          ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V)).submatrix (legAct g) (ρ.prodCongr (Equiv.refl s)) := by
  have hK : ∀ X Y : Matrix s s ℂ, (fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ X)
    0 0 ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ X) : Matrix (ActivityLeg N sc s)
    (ActivityLeg N sc s) ℂ) * (fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ Y) 0 0
    ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ Y) : Matrix (ActivityLeg N sc s)
    (ActivityLeg N sc s) ℂ) = (fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ (X *
    Y)) 0 0 ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ (X * Y)) : Matrix (ActivityLeg N
    sc s) (ActivityLeg N sc s) ℂ) := fun X Y ↦ by
    simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      ← mul_kronecker_mul, Matrix.one_mul]
  have hKs : ∀ X : Matrix s s ℂ, (fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ (c •
    X)) 0 0 ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ (c • X)) : Matrix (ActivityLeg N
    sc s) (ActivityLeg N sc s) ℂ) = c • (fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ)
    ⊗ₖ X) 0 0 ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ X) : Matrix (ActivityLeg N sc
    s) (ActivityLeg N sc s) ℂ) := fun X ↦ by
    simp only [kronecker_smul, fromBlocks_smul, smul_zero]
  have hleg : (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) =
      Sum.elim (fun v : ChamberSite N × s ↦ ε v.1.1) fun ζ : HolderPair N sc × s ↦
        ε ζ.1.1.1.1 := by
    funext ξ
    rcases ξ with ξ | ξ <;> rfl
  have hD : ∀ X : Matrix s s ℂ, (fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ X) 0
    0 ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ X) : Matrix (ActivityLeg N sc s)
    (ActivityLeg N sc s) ℂ) * diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) =
      diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) * (fromBlocks ((1 : Matrix (ChamberSite
        N) (ChamberSite N) ℂ) ⊗ₖ X) 0 0 ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ X) :
        Matrix (ActivityLeg N sc s) (ActivityLeg N sc s) ℂ) := fun X ↦ by
    rw [hleg, ← fromBlocks_diagonal]
    simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [diagonal_mul_kronecker_one (fun x : ChamberSite N ↦ ε x.1) X,
      diagonal_mul_kronecker_one (fun x : HolderPair N sc ↦ ε x.1.1.1) X]
  have hKleg : ∀ X : Matrix s s ℂ, ((fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ
    X) 0 0 ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ X) : Matrix (ActivityLeg N sc s)
    (ActivityLeg N sc s) ℂ)).submatrix (legAct g) (legAct g) = (fromBlocks ((1 : Matrix (ChamberSite
    N) (ChamberSite N) ℂ) ⊗ₖ X) 0 0 ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ X) :
    Matrix (ActivityLeg N sc s) (ActivityLeg N sc s) ℂ) := fun X ↦ by
    have h : ((fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ X) 0 0 ((1 : Matrix
      (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ X) : Matrix (ActivityLeg N sc s) (ActivityLeg N sc
      s) ℂ)).submatrix (legAct g) (legAct g) =
        fromBlocks (((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ X).submatrix
          ((chamberSiteAct g).prodCongr (Equiv.refl s))
          ((chamberSiteAct g).prodCongr (Equiv.refl s))) 0 0
          (((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ X).submatrix
          ((holderPairAct g).prodCongr (Equiv.refl s))
          ((holderPairAct g).prodCongr (Equiv.refl s))) := by
      ext (i | i) (j | j) <;> rfl
    rw [h, submatrix_prodCongr_refl_one_kronecker, submatrix_prodCongr_refl_one_kronecker]
  have hsub : ((fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ V') 0 0 ((1 : Matrix
    (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ V') : Matrix (ActivityLeg N sc s) (ActivityLeg N sc s)
    ℂ) * E' * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V)).submatrix (legAct g)
      (ρ.prodCongr (Equiv.refl s)) =
      (fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ V') 0 0 ((1 : Matrix
        (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ V') : Matrix (ActivityLeg N sc s) (ActivityLeg N
        sc s) ℂ) * E'.submatrix (legAct g) (ρ.prodCongr (Equiv.refl s)) *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V) := by
    rw [← submatrix_mul_equiv _ _ _ (ρ.prodCongr (Equiv.refl s)) _,
      ← submatrix_mul_equiv _ _ _ (legAct g) _, submatrix_prodCongr_refl_one_kronecker, hKleg]
  have h1 : ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V) * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ (c • (V' * S' * V))) =
      c • (((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S') * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_smul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul, kronecker_smul]
  have h2 : V' * S' * V * V' = V' * S' := by rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  have key : (fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ (V' * S' * V)) 0 0 ((1 :
    Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ (V' * S' * V)) : Matrix (ActivityLeg N sc s)
    (ActivityLeg N sc s) ℂ) * diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) * (fromBlocks
    ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ V') 0 0 ((1 : Matrix (HolderPair N sc)
    (HolderPair N sc) ℂ) ⊗ₖ V') : Matrix (ActivityLeg N sc s) (ActivityLeg N sc s) ℂ) =
      (fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ V') 0 0 ((1 : Matrix
        (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ V') : Matrix (ActivityLeg N sc s) (ActivityLeg N
        sc s) ℂ) * (fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ S') 0 0 ((1 :
        Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ S') : Matrix (ActivityLeg N sc s)
        (ActivityLeg N sc s) ℂ) * diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) := by
    rw [Matrix.mul_assoc, ← hD V', ← Matrix.mul_assoc, hK, h2, ← hK]
  rw [hsub]
  calc (fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ V') 0 0 ((1 : Matrix
    (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ V') : Matrix (ActivityLeg N sc s) (ActivityLeg N sc s)
    ℂ) * E * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V) * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ (c • (V' * S' * V))) *
        diagonal (fun e : B₁ × s ↦ εu e.1)
      = c • ((fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ V') 0 0 ((1 : Matrix
        (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ V') : Matrix (ActivityLeg N sc s) (ActivityLeg N
        sc s) ℂ) * (E * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S') * diagonal (fun e : B₁ × s ↦ εu e.1)) *
          ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V)) := by
        rw [Matrix.mul_assoc ((fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ V') 0 0
          ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ V') : Matrix (ActivityLeg N sc s)
          (ActivityLeg N sc s) ℂ) * E), h1, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        simp only [Matrix.mul_assoc]
        rw [diagonal_mul_kronecker_one εu V]
    _ = c • (((fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ V') 0 0 ((1 : Matrix
      (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ V') : Matrix (ActivityLeg N sc s) (ActivityLeg N sc
      s) ℂ) * (fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ S') 0 0 ((1 : Matrix
      (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ S') : Matrix (ActivityLeg N sc s) (ActivityLeg N sc
      s) ℂ) * diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ))) *
          E'.submatrix (legAct g) (ρ.prodCongr (Equiv.refl s)) *
          ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ V)) := by
        rw [hE]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← key, hKs, Matrix.smul_mul, Matrix.smul_mul]
        simp only [Matrix.mul_assoc]

/-- **RN1's lattice substitution intertwines a shift and a conjugated shift**: for blocks with
`E (1 ⊗ S') diag(ε_u) = K_act(S') diag(ε ∘ legSite) E'(g̃ ·, ρ ·)` and the same for `E_b`, `E_b'`,
and `V V' = 1`, `a_g = firstLatticeSubst ρ ε_u g ε ![S', c (V' S' V)]` intertwines the pair of
shifts by `fromBlocks 0 0 E 0` and `(1 ⊗ V') fromBlocks 0 0 E_b 0 (1 ⊗ V)` with the moved pair
(`one_kronecker_firstLegChart_mul_fromBlocks_mul`, `conj_shiftBlock_mul_firstLatticeMatrix`,
`firstLatticeSubst_comp_pairMap_shiftRows`). -/
theorem firstLatticeSubst_comp_pairMap_shiftRows_conj [LinearOrder (FirstLeg N sc s B₁)]
    (ρ : B₁ ≃ B₁) (εu : B₁ → ℂ) (g : AffineSignedPerm (Fin 3)) (ε : (Fin 3 → ZMod N) → ℂ)
    {S' V V' : Matrix s s ℂ} (hV : V * V' = 1) (c : ℂ)
    {E E' Eb Eb' : Matrix (ActivityLeg N sc s) (B₁ × s) ℂ}
    (hE : E * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S') * diagonal (fun e : B₁ × s ↦ εu e.1) =
      fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ S') 0 0
          ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ S') *
        diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) *
        E'.submatrix (legAct g) (ρ.prodCongr (Equiv.refl s)))
    (hEb : Eb * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ S') * diagonal (fun e : B₁ × s ↦ εu e.1) =
      fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ S') 0 0
          ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ S') *
        diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) *
        Eb'.submatrix (legAct g) (ρ.prodCongr (Equiv.refl s))) :
    firstLatticeSubst ρ εu g ε ![S', c • (V' * S' * V)] ∘ₗ
        pairMap (shiftRows activityLegSet (fromBlocks 0 0 E 0 : Matrix (FirstLeg N sc s B₁) _ ℂ))
          (shiftRows activityLegSet (((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
            (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ V').submatrix firstLegChart
            firstLegChart * (fromBlocks 0 0 Eb 0 : Matrix (FirstLeg N sc s B₁) _ ℂ) *
            ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
            (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ V).submatrix firstLegChart
            firstLegChart)) =
      pairMap (shiftRows activityLegSet (fromBlocks 0 0 E' 0 : Matrix (FirstLeg N sc s B₁) _ ℂ))
          (shiftRows activityLegSet (((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
            (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ V').submatrix firstLegChart
            firstLegChart * (fromBlocks 0 0 Eb' 0 : Matrix (FirstLeg N sc s B₁) _ ℂ) *
            ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
            (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ V).submatrix firstLegChart
            firstLegChart)) ∘ₗ
        firstLatticeSubst ρ εu g ε ![S', c • (V' * S' * V)] := by
  rw [one_kronecker_firstLegChart_mul_fromBlocks_mul,
    one_kronecker_firstLegChart_mul_fromBlocks_mul]
  exact firstLatticeSubst_comp_pairMap_shiftRows ρ εu g ε S' (c • (V' * S' * V)) hE
    (conj_shiftBlock_mul_firstLatticeMatrix ρ εu g ε hV c hEb)

end SharpConj

section FluctuationShiftLattice

variable {N sc : ℕ} [NeZero N] {s B₁ : Type*} [Fintype s] [DecidableEq s] [Fintype B₁]
  [DecidableEq B₁]

/-- **A site–spin matrix as a relabelled product**: `siteSpinMatrix ρ ε M` is
`(diag(ε) (1 ⊗ M)ᵀ)(ρ⁻¹ ·, ·)`. -/
theorem siteSpinMatrix_eq_submatrix (ρ : B₁ ≃ B₁) (εu : B₁ → ℂ) (M : Matrix s s ℂ) :
    siteSpinMatrix ρ εu M = (diagonal (fun e : B₁ × s ↦ εu e.1) *
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M)ᵀ).submatrix (ρ.symm.prodCongr (Equiv.refl s)) id := by
  ext ⟨y, γ⟩ ⟨x, β⟩
  simp only [siteSpinMatrix, submatrix_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    id_eq, diagonal_mul, transpose_apply, kronecker_apply, Matrix.one_apply]
  by_cases h : y = ρ x
  · subst h
    simp
  · have h' : x ≠ ρ.symm y := fun h' ↦ h (by rw [h', Equiv.apply_symm_apply])
    simp [h, h']

/-- **A relabelled diagonal on a sum in blocks**:
`diag(f ⊕ g)((a ⊕ b)⁻¹ ·, ·) = diag(f)(a⁻¹ ·, ·) ⊕ diag(g)(b⁻¹ ·, ·)`, for any decidable equality on
the sum. -/
theorem diagonal_sumElim_submatrix_sumCongr {α β : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq (α ⊕ β)] (f : α → ℂ) (g : β → ℂ) (a : α ≃ α) (b : β ≃ β) :
    (diagonal (Sum.elim f g)).submatrix (Equiv.sumCongr a b).symm id =
      fromBlocks ((diagonal f).submatrix a.symm id) 0 0 ((diagonal g).submatrix b.symm id) := by
  ext (i | i) (j | j) <;> simp [diagonal_apply]

/-- **The fluctuation fields under the lattice substitution** (the matrix step of the premise
`hshift` of `finiteActivity_finsetCongr` for NLM1's `W_k^#`, `W̄_k^#` = `fromCols 0 E`): if the
evaluated rows satisfy `Eᵀ (1 ⊗ M) diag(ε_u) = K_act(M) diag(ε ∘ legSite) E'ᵀ(g̃ ·, ρ ·)`, then
`P_h fromCols 0 E = fromCols 0 E' (Π Kᵀ)` for the site–spin matrix `P_h = siteSpinMatrix ρ ε_u M`
of the fluctuation generators and the matrix `Π Kᵀ` of `a_g` (`firstLatticeSubst_eq_pairMap`). -/
theorem siteSpinMatrix_mul_fromCols_eq [LinearOrder (FirstLeg N sc s B₁)] (ρ : B₁ ≃ B₁) (εu : B₁ →
  ℂ) (g : AffineSignedPerm (Fin 3))
    (ε : (Fin 3 → ZMod N) → ℂ) (M : Matrix s s ℂ) {E E' : Matrix (B₁ × s) (ActivityLeg N sc s) ℂ}
    (hE : Eᵀ * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M) * diagonal (fun e : B₁ × s ↦ εu e.1) =
      fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ M) 0 0
          ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ M) *
        diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) *
        E'ᵀ.submatrix (legAct g) (ρ.prodCongr (Equiv.refl s))) :
    siteSpinMatrix ρ εu M * (fromCols 0 E : Matrix (B₁ × s) (FirstLeg N sc s B₁) ℂ) =
      (fromCols 0 E' : Matrix (B₁ × s) (FirstLeg N sc s B₁) ℂ) *
        ((diagonal (Sum.elim (fun b : B₁ × s ↦ εu b.1) fun ξ : ActivityLeg N sc s ↦
          ε (legSite ξ))).submatrix (firstLegAct ρ g).symm id *
        (((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
          (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ M).submatrix firstLegChart
            firstLegChart)ᵀ) := by
  have hT := congrArg transpose hE
  rw [transpose_mul, transpose_mul, transpose_mul, transpose_mul, transpose_transpose,
    diagonal_transpose, diagonal_transpose, transpose_submatrix, transpose_transpose] at hT
  unfold firstLegAct
  rw [siteSpinMatrix_eq_submatrix, mul_fromCols, Matrix.mul_zero,
    diagonal_sumElim_submatrix_sumCongr, submatrix_firstLegChart_one_kronecker,
      fromBlocks_transpose,
    transpose_zero, transpose_zero, fromBlocks_multiply, fromCols_mul_fromBlocks]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1
  have hl : (diagonal (fun e : B₁ × s ↦ εu e.1) * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M)ᵀ).submatrix
      (ρ.symm.prodCongr (Equiv.refl s)) id * E = (diagonal (fun e : B₁ × s ↦ εu e.1) *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M)ᵀ * E).submatrix (ρ.symm.prodCongr (Equiv.refl s)) id := by
    ext i j
    simp [Matrix.mul_apply]
  have hd : E' * (diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ))).submatrix
      (legAct g).symm id = E'.submatrix id (legAct g) *
        diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) := by
    ext i j
    rw [Matrix.mul_apply, mul_diagonal, Finset.sum_eq_single ((legAct g) j)]
    · simp
    · intro k _ hk
      have hk' : (legAct g).symm k ≠ j := fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply])
      simp [hk']
    · simp
  have hs : ∀ Y : Matrix (ActivityLeg N sc s) (ActivityLeg N sc s) ℂ,
      (E'.submatrix (ρ.prodCongr (Equiv.refl s)) (legAct g) * Y).submatrix
        (ρ.symm.prodCongr (Equiv.refl s)) id = E'.submatrix id (legAct g) * Y := fun Y ↦ by
    ext ⟨b, β⟩ j
    simp [Matrix.mul_apply]
  rw [hl, Matrix.mul_assoc, hT, hs, ← Matrix.mul_assoc E', hd, Matrix.mul_assoc]

/-- **The fluctuation fields intertwined by the lattice substitutions** (as
`siteSpinMatrix_mul_fromCols_eq` for both bars): `h ∘ pairMap W W̄ = pairMap W' W̄' ∘ a_g`,
`h = pairMap (siteSpinMatrix ρ ε_u M₀) (siteSpinMatrix ρ ε_u M₁)` on the fluctuation generators,
`a_g = firstLatticeSubst ρ ε_u g ε ![M₀, M₁]`. -/
theorem pairMap_siteSpinMatrix_comp_pairMap_fromCols [LinearOrder (FirstLeg N sc s B₁)]
    [LinearOrder (B₁ × s)] (ρ : B₁ ≃ B₁) (εu : B₁ → ℂ) (g : AffineSignedPerm (Fin 3))
    (ε : (Fin 3 → ZMod N) → ℂ) (M₀ M₁ : Matrix s s ℂ)
    {E E' Eb Eb' : Matrix (B₁ × s) (ActivityLeg N sc s) ℂ}
    (hE : Eᵀ * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M₀) * diagonal (fun e : B₁ × s ↦ εu e.1) =
      fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ M₀) 0 0
          ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ M₀) *
        diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) *
        E'ᵀ.submatrix (legAct g) (ρ.prodCongr (Equiv.refl s)))
    (hEb : Ebᵀ * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M₁) * diagonal (fun e : B₁ × s ↦ εu e.1) =
      fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ M₁) 0 0
          ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ M₁) *
        diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) *
        Eb'ᵀ.submatrix (legAct g) (ρ.prodCongr (Equiv.refl s))) :
    pairMap (siteSpinMatrix ρ εu M₀) (siteSpinMatrix ρ εu M₁) ∘ₗ
        pairMap (fromCols 0 E : Matrix (B₁ × s) (FirstLeg N sc s B₁) ℂ)
          (fromCols 0 Eb : Matrix (B₁ × s) (FirstLeg N sc s B₁) ℂ) =
      pairMap (fromCols 0 E' : Matrix (B₁ × s) (FirstLeg N sc s B₁) ℂ)
          (fromCols 0 Eb' : Matrix (B₁ × s) (FirstLeg N sc s B₁) ℂ) ∘ₗ
        firstLatticeSubst ρ εu g ε ![M₀, M₁] := by
  rw [firstLatticeSubst_eq_pairMap, show (![M₀, M₁] : Fin 2 → Matrix s s ℂ) 0 = M₀ from rfl,
    show (![M₀, M₁] : Fin 2 → Matrix s s ℂ) 1 = M₁ from rfl, pairMap_comp_pairMap,
    pairMap_comp_pairMap, siteSpinMatrix_mul_fromCols_eq ρ εu g ε M₀ hE,
    siteSpinMatrix_mul_fromCols_eq ρ εu g ε M₁ hEb]

/-- **The fluctuation shift under the lattice substitutions** (the premise `hshift` of
`finiteActivity_finsetCongr`, abstract form; `map_prodMap_fluctuationShift`): `map (h × a_g)`
carries the shift `ψ^# ↦ ψ^# + W Ψ` to the shift by the moved fields. -/
theorem map_prodMap_fluctuationShift_pairMap_fromCols [LinearOrder (FirstLeg N sc s B₁)]
    [LinearOrder (B₁ × s)] (ρ : B₁ ≃ B₁) (εu : B₁ → ℂ) (g : AffineSignedPerm (Fin 3))
    (ε : (Fin 3 → ZMod N) → ℂ) (M₀ M₁ : Matrix s s ℂ)
    {E E' Eb Eb' : Matrix (B₁ × s) (ActivityLeg N sc s) ℂ}
    (hE : Eᵀ * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M₀) * diagonal (fun e : B₁ × s ↦ εu e.1) =
      fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ M₀) 0 0
          ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ M₀) *
        diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) *
        E'ᵀ.submatrix (legAct g) (ρ.prodCongr (Equiv.refl s)))
    (hEb : Ebᵀ * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M₁) * diagonal (fun e : B₁ × s ↦ εu e.1) =
      fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ M₁) 0 0
          ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ M₁) *
        diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) *
        Eb'ᵀ.submatrix (legAct g) (ρ.prodCongr (Equiv.refl s)))
    (x : ExteriorAlgebra ℂ (((B₁ × s) ×ₗ Fin 2 → ℂ) × (FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ))) :
    map ((pairMap (siteSpinMatrix ρ εu M₀) (siteSpinMatrix ρ εu M₁)).prodMap
        (firstLatticeSubst ρ εu g ε ![M₀, M₁]))
        (fluctuationShift (pairMap (fromCols 0 E : Matrix (B₁ × s) (FirstLeg N sc s B₁) ℂ)
          (fromCols 0 Eb : Matrix (B₁ × s) (FirstLeg N sc s B₁) ℂ)) x) =
      fluctuationShift (pairMap (fromCols 0 E' : Matrix (B₁ × s) (FirstLeg N sc s B₁) ℂ)
          (fromCols 0 Eb' : Matrix (B₁ × s) (FirstLeg N sc s B₁) ℂ))
        (map ((pairMap (siteSpinMatrix ρ εu M₀) (siteSpinMatrix ρ εu M₁)).prodMap
          (firstLatticeSubst ρ εu g ε ![M₀, M₁])) x) :=
  map_prodMap_fluctuationShift (pairMap_siteSpinMatrix_comp_pairMap_fromCols ρ εu g ε M₀ M₁ hE hEb)
    x

end FluctuationShiftLattice

section SharpChamberData

open OddCover CubicalCochain ZMod

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The evaluated rows under the lattice symmetries at the seam-shifted connection, from a row
covariance** (the step of `transpose_evalMatrix_weakenedMeanField_mul_blockSymm_add_seam` after
the covariance of the fields; reduction, NOT the source statement: the row covariance `hR` of the
fields is a premise, discharged for `H_k` and for `H_k Γ_k` at the chamber data): for `K' ≥ 13`,
`g = blockSymm (L^k M) r t`, `M = L^{i+1}`, the antiperiodic character and fields with
`H (1 ⊗ S') diag(ε_{g_B}) = (1 ⊗ S') diag(ε_g) H'(g̃ ·, g_B ·)`, the evaluation matrices at the
Hölder quotients of the transports `U_{B₀ + A_χ}`, `U_{g B₀ + A_χ}` and the weights `d_X^α`
satisfy the premise `hE` (`pairTransport_connectionAct_add_seam`,
`evalMatrix_transpose_mul_firstLatticeMatrix`; the Hölder pairs of side `L^k M` have no tie). -/
theorem transpose_evalMatrix_mul_blockSymm_add_seam_of_mul_eq
    {L k i K' : ℕ} [NeZero L] [NeZero K'] (hK' : 13 ≤ K') (q α : ℝ)
    (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ) {S' : Matrix s s ℂ} {αχ : Set.powersetCard (Fin 3) 1 →
      ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    {H H' : Matrix (ChamberSite (L ^ k * (L * (L ^ (i + 1) * K'))) × s) ((Fin 3 → ZMod (L * (L ^ (i
      + 1) * K'))) × s) ℂ} (hR : H * ((1 : Matrix (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) (Fin 3 →
      ZMod (L * (L ^ (i + 1) * K'))) ℂ) ⊗ₖ S') * diagonal (fun e : (Fin 3 → ZMod (L * (L ^ (i + 1) *
      K'))) × s ↦ latticeSymmetrySign (L * (L ^ (i + 1) * K')) (blockSymm L r (((L ^ i : ℕ) : ℤ) • t
      + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)))) e.1) = (1 : Matrix
      (ChamberSite (L ^ k * (L * (L ^ (i + 1) * K')))) (ChamberSite (L ^ k * (L * (L ^ (i + 1) *
      K')))) ℂ) ⊗ₖ S' * diagonal (fun v : ChamberSite (L ^ k * (L * (L ^ (i + 1) * K'))) × s ↦
      latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K'))) (blockSymm (L ^ k * L ^ (i + 1)) r t)
      v.1.1) * H'.submatrix ((chamberSiteAct (blockSymm (L ^ k * L ^ (i + 1)) r t)).prodCongr
      (Equiv.refl s)) ((MulAction.toPerm (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i /
      2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))).prodCongr (Equiv.refl s))) (B₀ :
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ) :
    (evalMatrix H (holderQuotient (s := s) (fun x : HolderPair (L ^ k * (L * (L ^ (i + 1) * K'))) (L
      ^ k * L ^ (i + 1)) ↦ x.1.1) (fun x ↦ x.1.2) (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 :
      ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α) (fun x ↦ pairTransport q (B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L
      ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) x.1.1.1
      x.1.2.1)))ᵀ * ((1 : Matrix (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) (Fin 3 → ZMod (L * (L ^ (i
      + 1) * K'))) ℂ) ⊗ₖ S') * diagonal (fun e : (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × s ↦
      latticeSymmetrySign (L * (L ^ (i + 1) * K')) (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦
      ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)))) e.1) =
      fromBlocks ((1 : Matrix (ChamberSite (L ^ k * (L * (L ^ (i + 1) * K')))) (ChamberSite (L ^ k *
        (L * (L ^ (i + 1) * K')))) ℂ) ⊗ₖ S') 0 0 ((1 : Matrix (HolderPair (L ^ k * (L * (L ^ (i + 1)
        * K'))) (L ^ k * L ^ (i + 1))) (HolderPair (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^
        (i + 1))) ℂ) ⊗ₖ S') * diagonal (fun ξ : ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^
        k * L ^ (i + 1)) s ↦ latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K'))) (blockSymm (L ^
        k * L ^ (i + 1)) r t) (legSite ξ)) * (evalMatrix H' (holderQuotient (s := s) (fun x :
        HolderPair (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) ↦ x.1.1) (fun x ↦ x.1.2)
        (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α) (fun x ↦
        pairTransport q (connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) B₀ + (fun l ↦ ((seam (n
        := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) :
        ℂ))) x.1.1.1 x.1.2.1)))ᵀ.submatrix (legAct (blockSymm (L ^ k * L ^ (i + 1)) r t))
        ((MulAction.toPerm (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) -
        r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))).prodCongr (Equiv.refl s)) := by
  have hsc : 2 * (L ^ k * L ^ (i + 1)) < (L ^ k * (L * (L ^ (i + 1) * K'))) := by
    have h1 : 0 < (L ^ k * L ^ (i + 1)) := Nat.mul_pos (pow_pos (NeZero.pos L) k)
      (pow_pos (NeZero.pos L) (i + 1))
    have h2 : 2 < L * K' := lt_of_lt_of_le (by norm_num) (le_trans hK' (Nat.le_mul_of_pos_left K'
      (NeZero.pos L)))
    have h3 : 2 * (L ^ k * L ^ (i + 1)) < (L * K') * (L ^ k * L ^ (i + 1)) :=
      Nat.mul_lt_mul_of_pos_right h2 h1
    exact lt_of_lt_of_eq h3 (by ring)
  have hD : ∀ x : HolderPair (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)), (fun x :
    HolderPair (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) ↦ (max (ZMod.torusSupDist
    x.1.1.1 x.1.2.1 : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α) (holderPairAct (blockSymm (L ^ k * L ^ (i + 1))
    r t) x) = (fun x : HolderPair (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) ↦ (max
    (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α) x := fun x ↦
    congrArg (fun d : ℕ ↦ (max (d : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α)
      (AffineSignedPerm.torusSupDist_smul (blockSymm (L ^ k * L ^ (i + 1)) r t) x.1.1.1 x.1.2.1)
  have hU : ∀ x : HolderPair (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)), (fun x :
    HolderPair (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) ↦ pairTransport q
    (connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k *
    (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) x.1.1.1 x.1.2.1)
    (holderPairAct (blockSymm (L ^ k * L ^ (i + 1)) r t) x) = latticeSymmetrySign (L ^ k * (L * (L ^
    (i + 1) * K'))) (blockSymm (L ^ k * L ^ (i + 1)) r t) x.1.1.1 * latticeSymmetrySign (L ^ k * (L
    * (L ^ (i + 1) * K'))) (blockSymm (L ^ k * L ^ (i + 1)) r t) x.1.2.1 * (fun x : HolderPair (L ^
    k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) ↦ pairTransport q (B₀ + (fun l ↦ ((seam (n
    := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
    x.1.1.1 x.1.2.1) x := fun x ↦
    pairTransport_connectionAct_add_seam q (blockSymm (L ^ k * L ^ (i + 1)) r t) hχ B₀
      (two_mul_natAbs_valMinAbs_lt_of_holderPair hsc x)
  have key := evalMatrix_transpose_mul_firstLatticeMatrix (D := (fun x : HolderPair (L ^ k * (L * (L
    ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ((L ^
    k : ℕ) : ℝ)) ^ α)) (U := (fun x : HolderPair (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i
    + 1)) ↦ pairTransport q (B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K'))))
    αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) x.1.1.1 x.1.2.1)) (U' := (fun x : HolderPair (L
    ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) ↦ pairTransport q (connectionAct
    (blockSymm (L ^ k * L ^ (i + 1)) r t) B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i +
    1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) x.1.1.1 x.1.2.1)) (MulAction.toPerm
    (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i /
    2 : ℕ) : ℤ))))) (latticeSymmetrySign (L * (L ^ (i + 1) * K')) (blockSymm L r (((L ^ i : ℕ) : ℤ)
    • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))) (blockSymm (L ^ k
    * L ^ (i + 1)) r t) (latticeSymmetrySign_mul_self _ _) S' hR hD hU
  exact key

/-- **The evaluated rows of `H_k^#` under the lattice symmetries at the seam-shifted connection**
(QED3.tex 31a47c5 l.11370–11386: `H_k^#(s'', B) Φ = (H_k Φ, δ_{α,B} H_k Φ; …)`; reduction, NOT
the source statement: the spin intertwiner `(S, S')` of `r` is a premise, RN1's spin data;
Divergences NLM1-8.1-M′ (d4)): at FBM1's source frame, for odd `L`, `M = L^{i+1}`, `K' ≥ 13`,
`g = blockSymm (L^k M) r t`, `g_B = blockSymm L r t''` and the antiperiodic character, the
evaluation matrix of `H_k(s'', B₀ + A_χ)` and its Hölder quotient at the transports
`U_{B₀ + A_χ}` and the weights `d_X^α` satisfy
`(evalMatrix …)ᵀ (1 ⊗ S') diag(ε_{g_B}) = K_act(S') diag(ε_g ∘ legSite)
(evalMatrix H_k(s'' ∘ σ⁻¹, g B₀ + A_χ) …)ᵀ(g̃ ·, g_B ·)`
(`weakenedMeanField_chamber_pullback_blockSymm_add_seam`, `pairTransport_connectionAct_add_seam`,
`evalMatrix_transpose_mul_firstLatticeMatrix`; the Hölder pairs of side `L^k M` have no tie). -/
theorem transpose_evalMatrix_weakenedMeanField_mul_blockSymm_add_seam
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    (hL : Odd L) (hK' : 13 ≤ K') (m q : ℝ) (Γ : Matrix s s ℂ) (a b' α : ℝ)
    (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (s'' : (Fin 3 → ZMod (L * K')) → ℂ) (B₀ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) *
      K')))) (Fin 3) → ℂ) :
    (evalMatrix (weakenedMeanField γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L (L ^
      k) (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) (m + ρ / 2 * ∑ i, w i) (L ^ k * L ^ (i +
      1)) Γ cubeNeighbours (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap
      (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) * K'))) fun c ↦ (B₀
      + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) a b'
      (expLinkC q fun c ↦ (B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) (expPhaseC
      q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift) fun
      c ↦ (B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) s'')
      (holderQuotient (s := s) (fun x : HolderPair (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^
      (i + 1)) ↦ x.1.1) (fun x ↦ x.1.2) (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 /
      ((L ^ k : ℕ) : ℝ)) ^ α) (fun x ↦ pairTransport q (B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k *
      (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) x.1.1.1 x.1.2.1)))ᵀ
      * ((1 : Matrix (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) (Fin 3 → ZMod (L * (L ^ (i + 1) * K')))
      ℂ) ⊗ₖ S') * diagonal (fun e : (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × s ↦
      latticeSymmetrySign (L * (L ^ (i + 1) * K')) (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦
      ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)))) e.1) =
      fromBlocks ((1 : Matrix (ChamberSite (L ^ k * (L * (L ^ (i + 1) * K')))) (ChamberSite (L ^ k *
        (L * (L ^ (i + 1) * K')))) ℂ) ⊗ₖ S') 0 0 ((1 : Matrix (HolderPair (L ^ k * (L * (L ^ (i + 1)
        * K'))) (L ^ k * L ^ (i + 1))) (HolderPair (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^
        (i + 1))) ℂ) ⊗ₖ S') * diagonal (fun ξ : ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^
        k * L ^ (i + 1)) s ↦ latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K'))) (blockSymm (L ^
        k * L ^ (i + 1)) r t) (legSite ξ)) * (evalMatrix (weakenedMeanField γ w ρ (ZMod.torusCast (L
        ^ k * (L * (L ^ (i + 1) * K')))) L (L ^ k) (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) *
        K'))) (m + ρ / 2 * ∑ i, w i) (L ^ k * L ^ (i + 1)) Γ cubeNeighbours (torusBlockIndex L (L ^
        (i + 1) * K')) (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) *
        K')))) L k (L * (L ^ (i + 1) * K'))) fun c ↦ (connectionAct (blockSymm (L ^ k * L ^ (i + 1))
        r t) B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) a b'
        (expLinkC q fun c ↦ (connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) B₀ + (fun l ↦
        ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l)
        : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) (expPhaseC q (nestedPhaseMap
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift) fun c ↦
        (connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^
        k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
        (LatticeLink.equivCubicalCell.symm c)) (s'' ∘ (MulAction.toPerm (blockSymm 1 r t)).symm))
        (holderQuotient (s := s) (fun x : HolderPair (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^
        (i + 1)) ↦ x.1.1) (fun x ↦ x.1.2) (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 /
        ((L ^ k : ℕ) : ℝ)) ^ α) (fun x ↦ pairTransport q (connectionAct (blockSymm (L ^ k * L ^ (i +
        1)) r t) B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) x.1.1.1 x.1.2.1)))ᵀ.submatrix (legAct
        (blockSymm (L ^ k * L ^ (i + 1)) r t)) ((MulAction.toPerm (blockSymm L r (((L ^ i : ℕ) : ℤ)
        • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))).prodCongr
        (Equiv.refl s)) := by
  have hcub : (fun c ↦ (B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) = pullback
    ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L * (L
    ^ (i + 1) * K'))))).toFun ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
    (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs ((blockSymm (L ^ k * L ^ (i +
    1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign (fun
    μ ↦ ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 (fun c ↦ connectionAct
    (blockSymm (L ^ k * L ^ (i + 1)) r t) B₀ (LatticeLink.equivCubicalCell.symm c)) + (fun b ↦
    ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ b : ℝ) : ℂ)) := by
    rw [pullback_connectionAct]
    funext c
    simp only [Pi.add_apply, Equiv.apply_symm_apply]
  have hcub' : (fun c ↦ (connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) B₀ + (fun l ↦ ((seam (n
    := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
    (LatticeLink.equivCubicalCell.symm c)) = (fun c ↦ connectionAct (blockSymm (L ^ k * L ^ (i + 1))
    r t) B₀ (LatticeLink.equivCubicalCell.symm c)) + (fun b ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L
    ^ (i + 1) * K')))) αχ b : ℝ) : ℂ)) := by
    funext c
    simp only [Pi.add_apply, Equiv.apply_symm_apply]
  have hT := AffineSignedPerm.weakenedMeanField_chamber_pullback_blockSymm_add_seam (n := 2) γ w ρ
    hL hK' (m + ρ / 2 * ∑ i, w i) q Γ a b' r t hS hB hχ cubeNeighbours
    (MulAction.toPerm (blockSymm 1 r t)) (cubeNeighbours_smul (blockSymm 1 r t)) s''
    (fun c ↦ connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) B₀
      (LatticeLink.equivCubicalCell.symm c))
  rw [← hcub, ← hcub'] at hT
  have hd : ∀ e : Fin 3 → ZMod (L * (L ^ (i + 1) * K')), latticeSymmetrySign (L ^ (i + 1) * K')
    (blockSymm 1 r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i /
    2 : ℕ) : ℤ))))
      (torusBlockIndex L (L ^ (i + 1) * K') e) * latticeSymmetrySign (L * (L ^ (i + 1) * K'))
        (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^
        i / 2 : ℕ) : ℤ)))) e = 1 := fun e ↦ by
    rw [mul_comm, latticeSymmetrySign_blockSymm (N' := (L ^ (i + 1) * K')) hL r (((L ^ i : ℕ) : ℤ) •
      t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))) e]
    exact latticeSymmetrySign_mul_self _ _ _
  have hR := mul_one_kronecker_mul_diagonal_eq_of_eq (d := fun x : ChamberSite (L ^ k * (L * (L ^ (i
    + 1) * K'))) ↦ latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K'))) (blockSymm (L ^ k * L ^ (i
    + 1)) r t) x.1) (εu := latticeSymmetrySign (L * (L ^ (i + 1) * K')) (blockSymm L r (((L ^ i : ℕ)
    : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))) hS hd hT
  rw [← chamberSiteAct_blockSymm_eq_chamberEquiv] at hR
  exact transpose_evalMatrix_mul_blockSymm_add_seam_of_mul_eq hK' q α r t hχ hR B₀

/-- **The block of `J_k^#` under the lattice symmetries** (QED3.tex 31a47c5 l.11388:
`J_k^#(s'', B, Z) = H_k^#(s'', B + Z) - H_k^#(s'', B)`; reduction, NOT the source statement, as
`transpose_evalMatrix_weakenedMeanField_mul_blockSymm_add_seam`): the premise `hE` of
`firstLatticeSubst_comp_pairMap_shiftRows` for the block of `J_k^#` at `(B₀' + A_χ, B₀ + A_χ)` and
at the moved pair `(g B₀' + A_χ, g B₀ + A_χ)` with the parameters `s'' ∘ σ⁻¹`. -/
theorem transpose_evalMatrix_sub_weakenedMeanField_mul_blockSymm_add_seam
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    (hL : Odd L) (hK' : 13 ≤ K') (m q : ℝ) (Γ : Matrix s s ℂ) (a b' α : ℝ)
    (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (s'' : (Fin 3 → ZMod (L * K')) → ℂ) (B₀' B₀ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i +
      1) * K')))) (Fin 3) → ℂ) :
    (evalMatrix (weakenedMeanField γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L (L ^
      k) (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) (m + ρ / 2 * ∑ i, w i) (L ^ k * L ^ (i +
      1)) Γ cubeNeighbours (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap
      (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) * K'))) fun c ↦ (B₀'
      + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) a b'
      (expLinkC q fun c ↦ (B₀' + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K'))))
      αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
      ZMod.torusLift) fun c ↦ (B₀' + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) *
      K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c))
      s'') (holderQuotient (s := s) (fun x : HolderPair (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k *
      L ^ (i + 1)) ↦ x.1.1) (fun x ↦ x.1.2) (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1
      / ((L ^ k : ℕ) : ℝ)) ^ α) (fun x ↦ pairTransport q (B₀' + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k
      * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) x.1.1.1 x.1.2.1))
      - evalMatrix (weakenedMeanField γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L (L
      ^ k) (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) (m + ρ / 2 * ∑ i, w i) (L ^ k * L ^ (i
      + 1)) Γ cubeNeighbours (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap
      (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) * K'))) fun c ↦ (B₀
      + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) a b'
      (expLinkC q fun c ↦ (B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) (expPhaseC
      q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift) fun
      c ↦ (B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) s'')
      (holderQuotient (s := s) (fun x : HolderPair (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^
      (i + 1)) ↦ x.1.1) (fun x ↦ x.1.2) (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 /
      ((L ^ k : ℕ) : ℝ)) ^ α) (fun x ↦ pairTransport q (B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k *
      (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) x.1.1.1 x.1.2.1)))ᵀ
      * ((1 : Matrix (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) (Fin 3 → ZMod (L * (L ^ (i + 1) * K')))
      ℂ) ⊗ₖ S') * diagonal (fun e : (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × s ↦
      latticeSymmetrySign (L * (L ^ (i + 1) * K')) (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦
      ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)))) e.1) =
      fromBlocks ((1 : Matrix (ChamberSite (L ^ k * (L * (L ^ (i + 1) * K')))) (ChamberSite (L ^ k *
        (L * (L ^ (i + 1) * K')))) ℂ) ⊗ₖ S') 0 0 ((1 : Matrix (HolderPair (L ^ k * (L * (L ^ (i + 1)
        * K'))) (L ^ k * L ^ (i + 1))) (HolderPair (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^
        (i + 1))) ℂ) ⊗ₖ S') * diagonal (fun ξ : ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^
        k * L ^ (i + 1)) s ↦ latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K'))) (blockSymm (L ^
        k * L ^ (i + 1)) r t) (legSite ξ)) * ((evalMatrix (weakenedMeanField γ w ρ (ZMod.torusCast
        (L ^ k * (L * (L ^ (i + 1) * K')))) L (L ^ k) (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) *
        K'))) (m + ρ / 2 * ∑ i, w i) (L ^ k * L ^ (i + 1)) Γ cubeNeighbours (torusBlockIndex L (L ^
        (i + 1) * K')) (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) *
        K')))) L k (L * (L ^ (i + 1) * K'))) fun c ↦ (connectionAct (blockSymm (L ^ k * L ^ (i + 1))
        r t) B₀' + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) a b'
        (expLinkC q fun c ↦ (connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) B₀' + (fun l ↦
        ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l)
        : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) (expPhaseC q (nestedPhaseMap
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift) fun c ↦
        (connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) B₀' + (fun l ↦ ((seam (n := fun _ ↦ (L
        ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
        (LatticeLink.equivCubicalCell.symm c)) (s'' ∘ (MulAction.toPerm (blockSymm 1 r t)).symm))
        (holderQuotient (s := s) (fun x : HolderPair (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^
        (i + 1)) ↦ x.1.1) (fun x ↦ x.1.2) (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 /
        ((L ^ k : ℕ) : ℝ)) ^ α) (fun x ↦ pairTransport q (connectionAct (blockSymm (L ^ k * L ^ (i +
        1)) r t) B₀' + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) x.1.1.1 x.1.2.1)) - evalMatrix
        (weakenedMeanField γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L (L ^ k)
        (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) (m + ρ / 2 * ∑ i, w i) (L ^ k * L ^ (i +
        1)) Γ cubeNeighbours (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) * K'))) fun c ↦
        (connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^
        k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
        (LatticeLink.equivCubicalCell.symm c)) a b' (expLinkC q fun c ↦ (connectionAct (blockSymm (L
        ^ k * L ^ (i + 1)) r t) B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) *
        K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm
        c)) (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
        ZMod.torusLift) fun c ↦ (connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) B₀ + (fun l ↦
        ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l)
        : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) (s'' ∘ (MulAction.toPerm (blockSymm 1 r
        t)).symm)) (holderQuotient (s := s) (fun x : HolderPair (L ^ k * (L * (L ^ (i + 1) * K')))
        (L ^ k * L ^ (i + 1)) ↦ x.1.1) (fun x ↦ x.1.2) (fun x ↦ (max (ZMod.torusSupDist x.1.1.1
        x.1.2.1 : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α) (fun x ↦ pairTransport q (connectionAct (blockSymm
        (L ^ k * L ^ (i + 1)) r t) B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) *
        K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) x.1.1.1 x.1.2.1)))ᵀ).submatrix
        (legAct (blockSymm (L ^ k * L ^ (i + 1)) r t)) ((MulAction.toPerm (blockSymm L r (((L ^ i :
        ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) :
        ℤ))))).prodCongr (Equiv.refl s)) := by
  rw [transpose_sub, transpose_sub, Matrix.sub_mul, Matrix.sub_mul,
    transpose_evalMatrix_weakenedMeanField_mul_blockSymm_add_seam γ w ρ hL hK' m q Γ a b' α r t hS
      hB
      hχ s'' B₀',
    transpose_evalMatrix_weakenedMeanField_mul_blockSymm_add_seam γ w ρ hL hK' m q Γ a b' α r t hS
      hB
      hχ s'' B₀]
  exact (Matrix.mul_sub _ _ _).symm

/-- **RN1's lattice substitution intertwines the sharp shifts of `G₂`, `G₃`** (eq:rgnl-G2,
eq:rgnl-G3, QED3.tex 31a47c5 l.11541–11548, with `J_k^#` of l.11388 and `J̄_k^#` at
`H̄_k(s'', B) = 𝖢⁻¹ H_k(s'', -B) 𝖢`, l.11384; reduction, NOT the source statement: the spin
intertwiner `(S, S')` of `r` is a premise; Divergences NLM1-8.1-M′ (d4)): at FBM1's source frame,
for odd `L`, `M = L^{i+1}`, `K' ≥ 13`, `g = blockSymm (L^k M) r t`, the antiperiodic character
and `V V' = 1`, `a_g = firstLatticeSubst g_B ε_{g_B} g ε_g ![S', c (V' S' V)]` satisfies
`a_g ∘ shift_{J^#(s''; B₀' + A_χ, B₀ + A_χ)} =
shift_{J^#(s'' ∘ σ⁻¹; g B₀' + A_χ, g B₀ + A_χ)} ∘ a_g` on the generators of the first localization,
for the unbarred and barred shifts
(`transpose_evalMatrix_sub_weakenedMeanField_mul_blockSymm_add_seam` at `(B₀', B₀, α)` and at
`(-B₀', -B₀, -α)`, `barWeakenedSharpShift_eq_mul_mul`, `conj_shiftBlock_mul_firstLatticeMatrix`,
`firstLatticeSubst_comp_pairMap_shiftRows`). -/
theorem firstLatticeSubst_comp_pairMap_shiftRows_weakenedSharpShift_blockSymm_add_seam
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s (Fin 3 → ZMod
      (L * (L ^ (i + 1) * K'))))]
    (hL : Odd L) (hK' : 13 ≤ K') (m q : ℝ) (Γ : Matrix s s ℂ) (a b' α : ℝ)
    (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    {V V' : Matrix s s ℂ} (hV : V * V' = 1) (c : ℂ)
    (s'' : (Fin 3 → ZMod (L * K')) → ℂ) (B₀' B₀ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i +
      1) * K')))) (Fin 3) → ℂ) :
    firstLatticeSubst (MulAction.toPerm (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2
      : ℕ) : ℤ)) - r • (fun _ : Fin 3 ↦ ((L ^ i / 2 : ℕ) : ℤ))))) (latticeSymmetrySign (L * (L ^ (i
      + 1) *
      K')) (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ : Fin 3 ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r •
      (fun _ : Fin 3 ↦
      ((L ^ i / 2 : ℕ) : ℤ))))) (blockSymm (L ^ k * L ^ (i + 1)) r t) (latticeSymmetrySign (L ^ k *
      (L * (L ^ (i + 1) * K'))) (blockSymm (L ^ k * L ^ (i + 1)) r t)) ![S', c • (V' * S' * V)] ∘ₗ
      pairMap (shiftRows activityLegSet (weakenedSharpShift (sc := (L ^ k * L ^ (i + 1))) γ w ρ
      (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L (torusBlockIndex (L ^ k) (L * (L ^ (i +
      1) * K'))) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
      ZMod.torusLift) (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap
      (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) * K')))) q a b' α (L
      ^ k) (B₀' + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L *
      (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) s'')) (shiftRows
      activityLegSet (barWeakenedSharpShift (sc := (L ^ k * L ^ (i + 1))) γ w ρ (ZMod.torusCast (L ^
      k * (L * (L ^ (i + 1) * K')))) L (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ
      (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
      (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k
      * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) * K')))) q a b' α (L ^ k) V V' (B₀' + (fun
      l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell
      l) : ℝ) : ℂ))) (B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) s'')) =
      pairMap (shiftRows activityLegSet (weakenedSharpShift (sc := (L ^ k * L ^ (i + 1))) γ w ρ
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L (torusBlockIndex (L ^ k) (L * (L ^ (i
        + 1) * K'))) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
        ZMod.torusLift) (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) * K')))) q a b' α
        (L ^ k) (connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) B₀' + (fun l ↦ ((seam (n := fun
        _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
        (connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^
        k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (s'' ∘
        (MulAction.toPerm (blockSymm 1 r t)).symm))) (shiftRows activityLegSet
        (barWeakenedSharpShift (sc := (L ^ k * L ^ (i + 1))) γ w ρ (ZMod.torusCast (L ^ k * (L * (L
        ^ (i + 1) * K')))) L (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ (nestedPhaseMap
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift) (torusBlockIndex L
        (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i +
        1) * K')))) L k (L * (L ^ (i + 1) * K')))) q a b' α (L ^ k) V V' (connectionAct (blockSymm
        (L ^ k * L ^ (i + 1)) r t) B₀' + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) *
        K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (connectionAct (blockSymm (L ^ k * L
        ^ (i + 1)) r t) B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (s'' ∘ (MulAction.toPerm (blockSymm 1 r
        t)).symm))) ∘ₗ firstLatticeSubst (MulAction.toPerm (blockSymm L r (((L ^ i : ℕ) : ℤ) • t +
        (fun _ : Fin 3 ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ : Fin 3 ↦ ((L ^ i / 2 : ℕ) : ℤ)))))
        (latticeSymmetrySign (L * (L ^ (i + 1) * K')) (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun
        _ : Fin 3
        ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ : Fin 3 ↦ ((L ^ i / 2 : ℕ) : ℤ))))) (blockSymm (L ^ k
        * L ^ (i
        + 1)) r t) (latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K'))) (blockSymm (L ^ k * L ^
        (i + 1)) r t)) ![S', c • (V' * S' * V)] := by
  have hneg : ∀ X : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ, -(X +
    (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) = -X + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L *
    (L ^ (i + 1) * K')))) (-αχ) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) := fun X ↦ by
    funext l
    simp only [Pi.neg_apply, Pi.add_apply, map_neg, Complex.ofReal_neg, neg_add]
  have hχ' : ∀ ν, Complex.exp (Complex.I * q * (-αχ) (Set.powersetCard.ofSingleton ν)) = -1 :=
    fun ν ↦ by rw [Pi.neg_apply, Complex.ofReal_neg, mul_neg, Complex.exp_neg, hχ, inv_neg, inv_one]
  have hnegm : ∀ X : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ,
    -(connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) X + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k *
    (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) = connectionAct
    (blockSymm (L ^ k * L ^ (i + 1)) r t) (-X) + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i
    + 1) * K')))) (-αχ) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) := fun X ↦ by
    rw [map_neg, hneg]
  rw [barWeakenedSharpShift_eq_mul_mul, barWeakenedSharpShift_eq_mul_mul, hneg, hneg, hnegm, hnegm]
  have hE := transpose_evalMatrix_sub_weakenedMeanField_mul_blockSymm_add_seam γ w ρ hL hK' m q Γ a
    b'
    α r t hS hB hχ s'' B₀' B₀
  have hEb := transpose_evalMatrix_sub_weakenedMeanField_mul_blockSymm_add_seam γ w ρ hL hK' m q Γ a
    b' α r t hS hB hχ' s'' (-B₀') (-B₀)
  exact firstLatticeSubst_comp_pairMap_shiftRows_conj _ _ _ _ hV c hE hEb

/-- **Exterior maps of equal composites**: if `g ∘ f = g' ∘ f'`, then
`map g (map f x) = map g' (map f' x)`. -/
theorem _root_.ExteriorAlgebra.map_map_eq_of_comp_eq {R M N N' P : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    [AddCommGroup P] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P} {f' : M →ₗ[R] N'}
    {g' : N' →ₗ[R] P} (h : g ∘ₗ f = g' ∘ₗ f') (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.map g (ExteriorAlgebra.map f x) =
      ExteriorAlgebra.map g' (ExteriorAlgebra.map f' x) := by
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, h, ← ExteriorAlgebra.map_comp_map,
    AlgHom.comp_apply]

/-- **`hG` for NLM1's `G₂` at the chamber data** (eq:rgnl-G2, QED3.tex 31a47c5 l.11541–11544; the
premise `hG` of `finiteActivity_finsetCongr` at `i = 1` for the lattice line of
eq:rgnl-lattice-symmetry, l.12249–12260; reduction, NOT the source statement: the spin
intertwiner `(S, S')` of `r`, the photon covariance `hZ` (the form of
`weakenedBasisFluctuation_boxSignedPerm`), the relabelling `hψ` of the fermion cube parameters
and the lattice clause `hE` of the activity at the seam-shifted pairs are premises; Divergences
NLM1-8.1-M′ (d4)): at FBM1's source frame, for odd `L`, `M = L^{i+1}`, `K' ≥ 13`,
`g = blockSymm (L^k M) r t`, the antiperiodic character and `V V' = 1`,
`G₂'(g X, σ) = a_g G₂(X, σ ∘ ψ)` for the families at `(𝒜 + A_χ, 𝒞)` and at the moved pair
`(g 𝒜 + A_χ, g 𝒞)`, `a_g = firstLatticeSubst g_B ε_{g_B} g ε_g ![S', c (V' S' V)]`
(`firstLatticeSubst_comp_pairMap_shiftRows_weakenedSharpShift_blockSymm_add_seam`). -/
theorem weakenedFirstFamily_one_finsetCongr_blockSymm_add_seam
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s (Fin 3 → ZMod
      (L * (L ^ (i + 1) * K'))))] (hL : Odd L) (hK' : 13 ≤ K') (m q : ℝ) (Γ : Matrix s s ℂ) (a b' α
      : ℝ)
    {V V' : Matrix s s ℂ} (hV : V * V' = 1) (c : ℂ) (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    {Zf Zf' : ((((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) → ℂ) → (LatticeLink (Fin 3 → ZMod (L ^
      k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ))} (ψ : (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod
      K')) ⊕ (Fin 3 → ZMod (L * K'))) ≃ (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 →
      ZMod (L * K')))) (hZ : ∀ σ : (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L
      * K'))) → ℂ, Zf' (fun j ↦ σ (Sum.inl j)) = connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t)
      (Zf (fun j ↦ σ (ψ (Sum.inl j))))) (hψ : ∀ c, ψ (Sum.inr c) = Sum.inr ((MulAction.toPerm
      (blockSymm 1 r t)) c)) (𝒜 𝒞 : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K'))))
      (Fin 3) → ℂ))
    (X : Finset (Fin 3 → ZMod (L * K'))) {E E' : Finset (Fin 3 → ZMod (L * K')) → (LatticeLink (Fin
      3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k
      * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ) → ExteriorAlgebra ℂ ((FirstLeg (L ^ k * (L * (L ^ (i
      + 1) * K'))) (L ^ k * L ^ (i + 1)) s (Fin 3 → ZMod (L * (L ^ (i + 1) * K')))) ×ₗ Fin 2 → ℂ)}
      (hE : ∀ A C : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ), E'
      ((MulAction.toPerm (blockSymm 1 r t)).finsetCongr X) (connectionAct (blockSymm (L ^ k * L ^ (i
      + 1)) r t) A + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)), connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r
      t) C) = ExteriorAlgebra.map (firstLatticeSubst (sc := (L ^ k * L ^ (i + 1))) (MulAction.toPerm
        (blockSymm L r
        (((L ^ i : ℕ) : ℤ) • t + (fun
      _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))) (latticeSymmetrySign (L *
      (L ^ (i + 1) * K')) (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) -
      r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))) (blockSymm (L ^ k * L ^ (i + 1)) r t)
      (latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K'))) (blockSymm (L ^ k * L ^ (i + 1)) r t))
      ![S', c • (V' * S' * V)]) (E X (A + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) *
      K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)), C))) (y y' : Finset (Fin 3 → ZMod (L *
      K')) → ExteriorAlgebra ℂ ((FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K')))) ×ₗ Fin 2 → ℂ)) (σ : (((Fin 3 → ZMod (L * K')) ⊕ (Fin
      3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))) → ℂ) :
    weakenedFirstFamily (sc := (L ^ k * L ^ (i + 1))) γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i +
      1) * K')))) L (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ (nestedPhaseMap
      (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift) (torusBlockIndex L (L
      ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) *
      K')))) L k (L * (L ^ (i + 1) * K')))) q a b' α (L ^ k) V V' Zf' (connectionAct (blockSymm (L ^
      k * L ^ (i + 1)) r t) 𝒜 + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r
      t) 𝒞) E' y' 1 ((MulAction.toPerm (blockSymm 1 r t)).finsetCongr X) σ =
      ExteriorAlgebra.map (firstLatticeSubst (sc := (L ^ k * L ^ (i + 1))) (MulAction.toPerm
        (blockSymm L r (((L ^ i
        : ℕ) : ℤ) • t + (fun _ ↦ ((L
        ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))) (latticeSymmetrySign (L * (L ^
        (i + 1) * K')) (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r •
        (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))) (blockSymm (L ^ k * L ^ (i + 1)) r t)
        (latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K'))) (blockSymm (L ^ k * L ^ (i + 1)) r
        t)) ![S', c • (V' * S' * V)]) (weakenedFirstFamily (sc := (L ^ k * L ^ (i + 1))) γ w ρ
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L (torusBlockIndex (L ^ k) (L * (L ^ (i
        + 1) * K'))) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
        ZMod.torusLift) (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) * K')))) q a b' α
        (L ^ k) V V' Zf (𝒜 + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) 𝒞 E y 1 X (σ ∘ ψ)) := by
  simp only [weakenedFirstFamily, Matrix.cons_val_one, Matrix.cons_val_zero, Function.comp_apply,
    map_sub]
  have e1 : 𝒜 + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + 𝒞 + Zf (fun j ↦ σ (ψ (Sum.inl j))) = 𝒜 + 𝒞 + Zf
    (fun j ↦ σ (ψ (Sum.inl j))) + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K'))))
    αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) := by abel
  have e2 : 𝒜 + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + 𝒞 = 𝒜 + 𝒞 + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k *
    (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) := by abel
  have m1 : connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) 𝒜 + (fun l ↦ ((seam (n := fun _ ↦ (L
    ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + connectionAct
    (blockSymm (L ^ k * L ^ (i + 1)) r t) 𝒞 + Zf' (fun j ↦ σ (Sum.inl j)) = connectionAct (blockSymm
    (L ^ k * L ^ (i + 1)) r t) (𝒜 + 𝒞 + Zf (fun j ↦ σ (ψ (Sum.inl j)))) + (fun l ↦ ((seam (n := fun
    _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) := by
    rw [hZ, map_add, map_add]
    abel
  have m2 : connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) 𝒜 + (fun l ↦ ((seam (n := fun _ ↦ (L
    ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + connectionAct
    (blockSymm (L ^ k * L ^ (i + 1)) r t) 𝒞 = connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) (𝒜
    + 𝒞) + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) := by
    rw [map_add]
    abel
  have hs : (fun c ↦ σ (Sum.inr c)) = (fun c ↦ σ (ψ (Sum.inr c))) ∘ (MulAction.toPerm (blockSymm 1 r
    t)).symm := by
    funext c
    simp only [Function.comp_apply, hψ, Equiv.apply_symm_apply]
  have hJ := firstLatticeSubst_comp_pairMap_shiftRows_weakenedSharpShift_blockSymm_add_seam γ w ρ hL
    hK' m q Γ a b' α r t hS hB hχ hV c (fun c ↦ σ (ψ (Sum.inr c)))
    (𝒜 + 𝒞 + Zf (fun j ↦ σ (ψ (Sum.inl j)))) (𝒜 + 𝒞)
  have e3 : 𝒜 + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + Zf (fun j ↦ σ (ψ (Sum.inl j))) = 𝒜 + Zf (fun j ↦ σ
    (ψ (Sum.inl j))) + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) := by abel
  have m3 : connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) 𝒜 + (fun l ↦ ((seam (n := fun _ ↦ (L
    ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + Zf' (fun j ↦ σ
    (Sum.inl j)) = connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) (𝒜 + Zf (fun j ↦ σ (ψ
    (Sum.inl j)))) + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) := by
    rw [hZ, map_add]
    abel
  rw [e1, e2, e3, m1, m2, m3, hs, hE, hE, ExteriorAlgebra.map_map_eq_of_comp_eq hJ]

/-- **`hG` for NLM1's `G₃` at the chamber data** (eq:rgnl-G3, QED3.tex 31a47c5 l.11545–11548; the
premise `hG` of `finiteActivity_finsetCongr` at `i = 2`; reduction, NOT the source statement: the
spin intertwiner, `hZ`, `hψ` and the lattice clause `hy` of the counterterm activity are premises;
Divergences NLM1-8.1-M′ (d4)): `G₃'(g X, σ) = a_g G₃(X, σ ∘ ψ)` at the pairs `(𝒜 + A_χ, 𝒞)` and
`(g 𝒜 + A_χ, g 𝒞)`
(`firstLatticeSubst_comp_pairMap_shiftRows_weakenedSharpShift_blockSymm_add_seam`). -/
theorem weakenedFirstFamily_two_finsetCongr_blockSymm_add_seam
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s (Fin 3 → ZMod
      (L * (L ^ (i + 1) * K'))))] (hL : Odd L) (hK' : 13 ≤ K') (m q : ℝ) (Γ : Matrix s s ℂ) (a b' α
      : ℝ)
    {V V' : Matrix s s ℂ} (hV : V * V' = 1) (c : ℂ) (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    {Zf Zf' : ((((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) → ℂ) → (LatticeLink (Fin 3 → ZMod (L ^
      k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ))} (ψ : (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod
      K')) ⊕ (Fin 3 → ZMod (L * K'))) ≃ (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 →
      ZMod (L * K')))) (hZ : ∀ σ : (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L
      * K'))) → ℂ, Zf' (fun j ↦ σ (Sum.inl j)) = connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t)
      (Zf (fun j ↦ σ (ψ (Sum.inl j))))) (hψ : ∀ c, ψ (Sum.inr c) = Sum.inr ((MulAction.toPerm
      (blockSymm 1 r t)) c)) (𝒜 𝒞 : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K'))))
      (Fin 3) → ℂ))
    (E E' : Finset (Fin 3 → ZMod (L * K')) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) *
      K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) →
      ℂ) → ExteriorAlgebra ℂ ((FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K')))) ×ₗ Fin 2 → ℂ)) (X : Finset (Fin 3 → ZMod (L * K')))
      {y y' : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ ((FirstLeg (L ^ k * (L * (L ^ (i +
      1) * K'))) (L ^ k * L ^ (i + 1)) s (Fin 3 → ZMod (L * (L ^ (i + 1) * K')))) ×ₗ Fin 2 → ℂ)} (hy
      : y' ((MulAction.toPerm (blockSymm 1 r t)).finsetCongr X) = ExteriorAlgebra.map
        (firstLatticeSubst
      (sc := (L ^ k * L ^ (i + 1))) (MulAction.toPerm (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _
        ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r
      • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))) (latticeSymmetrySign (L * (L ^ (i + 1) * K')) (blockSymm
      L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) :
      ℤ))))) (blockSymm (L ^ k * L ^ (i + 1)) r t) (latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) *
      K'))) (blockSymm (L ^ k * L ^ (i + 1)) r t)) ![S', c • (V' * S' * V)]) (y X)) (σ : (((Fin 3 →
      ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))) → ℂ) :
    weakenedFirstFamily (sc := (L ^ k * L ^ (i + 1))) γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i +
      1) * K')))) L (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ (nestedPhaseMap
      (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift) (torusBlockIndex L (L
      ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) *
      K')))) L k (L * (L ^ (i + 1) * K')))) q a b' α (L ^ k) V V' Zf' (connectionAct (blockSymm (L ^
      k * L ^ (i + 1)) r t) 𝒜 + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r
      t) 𝒞) E' y' 2 ((MulAction.toPerm (blockSymm 1 r t)).finsetCongr X) σ =
      ExteriorAlgebra.map (firstLatticeSubst (sc := (L ^ k * L ^ (i + 1))) (MulAction.toPerm
        (blockSymm L r (((L ^ i
        : ℕ) : ℤ) • t + (fun _ ↦ ((L
        ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))) (latticeSymmetrySign (L * (L ^
        (i + 1) * K')) (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r •
        (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))) (blockSymm (L ^ k * L ^ (i + 1)) r t)
        (latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K'))) (blockSymm (L ^ k * L ^ (i + 1)) r
        t)) ![S', c • (V' * S' * V)]) (weakenedFirstFamily (sc := (L ^ k * L ^ (i + 1))) γ w ρ
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L (torusBlockIndex (L ^ k) (L * (L ^ (i
        + 1) * K'))) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
        ZMod.torusLift) (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) * K')))) q a b' α
        (L ^ k) V V' Zf (𝒜 + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) 𝒞 E y 2 X (σ ∘ ψ)) := by
  simp only [weakenedFirstFamily, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero, map_sub]
  have e1 : 𝒜 + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + 𝒞 + Zf (fun j ↦ σ (ψ (Sum.inl j))) = 𝒜 + 𝒞 + Zf
    (fun j ↦ σ (ψ (Sum.inl j))) + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K'))))
    αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) := by abel
  have e2 : 𝒜 + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + 𝒞 = 𝒜 + 𝒞 + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k *
    (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) := by abel
  have m1 : connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) 𝒜 + (fun l ↦ ((seam (n := fun _ ↦ (L
    ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + connectionAct
    (blockSymm (L ^ k * L ^ (i + 1)) r t) 𝒞 + Zf' (fun j ↦ σ (Sum.inl j)) = connectionAct (blockSymm
    (L ^ k * L ^ (i + 1)) r t) (𝒜 + 𝒞 + Zf (fun j ↦ σ (ψ (Sum.inl j)))) + (fun l ↦ ((seam (n := fun
    _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) := by
    rw [hZ, map_add, map_add]
    abel
  have m2 : connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) 𝒜 + (fun l ↦ ((seam (n := fun _ ↦ (L
    ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + connectionAct
    (blockSymm (L ^ k * L ^ (i + 1)) r t) 𝒞 = connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) (𝒜
    + 𝒞) + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) := by
    rw [map_add]
    abel
  have hs : (fun c ↦ σ (Sum.inr c)) = (fun c ↦ σ (ψ (Sum.inr c))) ∘ (MulAction.toPerm (blockSymm 1 r
    t)).symm := by
    funext c
    simp only [Function.comp_apply, hψ, Equiv.apply_symm_apply]
  have hJ := firstLatticeSubst_comp_pairMap_shiftRows_weakenedSharpShift_blockSymm_add_seam γ w ρ hL
    hK' m q Γ a b' α r t hS hB hχ hV c (fun c ↦ σ (ψ (Sum.inr c)))
    (𝒜 + 𝒞 + Zf (fun j ↦ σ (ψ (Sum.inl j)))) (𝒜 + 𝒞)
  rw [e1, e2, m1, m2, hs, hy, ExteriorAlgebra.map_map_eq_of_comp_eq hJ]

end SharpChamberData

section WSharp

open OddCover CubicalCochain ZMod

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The product of two covariant families**: if
`H = diag(d) (1 ⊗ S') H'' (1 ⊗ S) diag(d_c)` and `G = diag(d_c) (1 ⊗ S') G'' (1 ⊗ S) diag(d_c)`
with `S S' = 1` and `d_c² = 1`, then `H G = diag(d) (1 ⊗ S') (H'' G'') (1 ⊗ S) diag(d_c)`. -/
theorem mul_eq_diagonal_mul_of_eq {C B : Type*} [Fintype C] [DecidableEq C] [Fintype B]
    [DecidableEq B] {H H'' : Matrix (C × s) (B × s) ℂ} {G G'' : Matrix (B × s) (B × s) ℂ}
    {d : C → ℂ} {dc : B → ℂ} {S S' : Matrix s s ℂ} (hS : S * S' = 1) (hdc : ∀ b, dc b * dc b = 1)
    (hH : H = diagonal (fun v : C × s ↦ d v.1) * ((1 : Matrix C C ℂ) ⊗ₖ S' * H'' *
      (1 : Matrix B B ℂ) ⊗ₖ S) * diagonal (fun e : B × s ↦ dc e.1))
    (hG : G = diagonal (fun e : B × s ↦ dc e.1) * ((1 : Matrix B B ℂ) ⊗ₖ S' * G'' *
      (1 : Matrix B B ℂ) ⊗ₖ S) * diagonal (fun e : B × s ↦ dc e.1)) :
    H * G = diagonal (fun v : C × s ↦ d v.1) * ((1 : Matrix C C ℂ) ⊗ₖ S' * (H'' * G'') *
      (1 : Matrix B B ℂ) ⊗ₖ S) * diagonal (fun e : B × s ↦ dc e.1) := by
  have h1 : diagonal (fun e : B × s ↦ dc e.1) * diagonal (fun e : B × s ↦ dc e.1) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun e ↦ hdc e.1)
  have h2 : (1 : Matrix B B ℂ) ⊗ₖ S * (1 : Matrix B B ℂ) ⊗ₖ S' = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hS, one_kronecker_one]
  rw [hH, hG]
  calc _ = diagonal (fun v : C × s ↦ d v.1) * ((1 : Matrix C C ℂ) ⊗ₖ S' * H'' *
        ((1 : Matrix B B ℂ) ⊗ₖ S * (diagonal (fun e : B × s ↦ dc e.1) *
          diagonal (fun e : B × s ↦ dc e.1)) * (1 : Matrix B B ℂ) ⊗ₖ S') * G'' *
        (1 : Matrix B B ℂ) ⊗ₖ S) * diagonal (fun e : B × s ↦ dc e.1) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [h1, Matrix.mul_one, h2, Matrix.mul_one]
        simp only [Matrix.mul_assoc]

/-- **The barred evaluated rows are the conjugated rows at `-B`** (QED3.tex 31a47c5 l.11384:
`H̄_k(s'', B) = 𝖢⁻¹ H_k(s'', -B) 𝖢`, with the transports `U_{-B}`;
`evalMatrix_one_kronecker_mul_mul`, `expLinkC_neg`, `expPhaseC_neg`):
`(evalMatrix H̄(B) δ_{-B})ᵀ = K_act(V') (evalMatrix H(-B) δ_{-B})ᵀ (1 ⊗ V)`. -/
theorem transpose_evalMatrix_barWeakenedMeanField_eq
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    (m q : ℝ) (Γ : Matrix s s ℂ) (a b' α : ℝ) (V V' : Matrix s s ℂ)
    (t'' : (Fin 3 → ZMod (L * K')) → ℂ) (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) *
      K')))) (Fin 3) → ℂ) :
    (evalMatrix (barWeakenedMeanField γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L (L
      ^ k) (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) (m + ρ / 2 * ∑ i, w i) (L ^ k * L ^ (i
      + 1)) Γ cubeNeighbours (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap
      (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) * K'))) fun c ↦ B
      (LatticeLink.equivCubicalCell.symm c)) a b' (expLinkC q fun c ↦ B
      (LatticeLink.equivCubicalCell.symm c)) (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k *
      (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift) fun c ↦ B (LatticeLink.equivCubicalCell.symm
      c)) V V' t'') (holderQuotient (s := s) (fun x : HolderPair (L ^ k * (L * (L ^ (i + 1) * K')))
      (L ^ k * L ^ (i + 1)) ↦ x.1.1) (fun x ↦ x.1.2) (fun x ↦ (max (ZMod.torusSupDist x.1.1.1
      x.1.2.1 : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α) (fun x ↦ pairTransport q (-B) x.1.1.1 x.1.2.1)))ᵀ =
      fromBlocks ((1 : Matrix (ChamberSite (L ^ k * (L * (L ^ (i + 1) * K')))) (ChamberSite (L ^ k *
      (L * (L ^ (i + 1) * K')))) ℂ) ⊗ₖ V') 0 0 ((1 : Matrix (HolderPair (L ^ k * (L * (L ^ (i + 1) *
      K'))) (L ^ k * L ^ (i + 1))) (HolderPair (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i +
      1))) ℂ) ⊗ₖ V') * (evalMatrix (weakenedMeanField γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i +
      1) * K')))) L (L ^ k) (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) (m + ρ / 2 * ∑ i, w
      i) (L ^ k * L ^ (i + 1)) Γ cubeNeighbours (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q
      (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1)
      * K'))) fun c ↦ (-B) (LatticeLink.equivCubicalCell.symm c)) a b' (expLinkC q fun c ↦ (-B)
      (LatticeLink.equivCubicalCell.symm c)) (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k *
      (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift) fun c ↦ (-B) (LatticeLink.equivCubicalCell.symm
      c)) t'') (holderQuotient (s := s) (fun x : HolderPair (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^
      k * L ^ (i + 1)) ↦ x.1.1) (fun x ↦ x.1.2) (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 :
      ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α) (fun x ↦ pairTransport q (-B) x.1.1.1 x.1.2.1)))ᵀ * ((1 :
      Matrix (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ℂ) ⊗ₖ
      V) := by
  have hz : ∀ A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ,
    expLinkC q (fun c ↦ (-A) (LatticeLink.equivCubicalCell.symm c)) = (expLinkC q fun c ↦ A
    (LatticeLink.equivCubicalCell.symm c))⁻¹ := fun A ↦
    expLinkC_neg q _
  have hψ : ∀ A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ,
    expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
    ZMod.torusLift) (fun c ↦ (-A) (LatticeLink.equivCubicalCell.symm c)) = (expPhaseC q
    (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift) fun c ↦
    A (LatticeLink.equivCubicalCell.symm c))⁻¹ := fun A ↦
    expPhaseC_neg q _ _
  have hψc : ∀ A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ,
    expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k (L * (L
    ^ (i + 1) * K'))) (fun c ↦ (-A) (LatticeLink.equivCubicalCell.symm c)) = (expPhaseC q
    (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) *
    K'))) fun c ↦ A (LatticeLink.equivCubicalCell.symm c))⁻¹ := fun A ↦
    expPhaseC_neg q _ _
  rw [barWeakenedMeanField, hz, hψ, hψc,
    evalMatrix_one_kronecker_mul_mul _ _ (holderQuotient_mul_one_kronecker _ _ _ _ V'),
    transpose_mul, transpose_mul, transpose_transpose, fromBlocks_transpose, transpose_transpose,
    transpose_transpose, transpose_zero, transpose_zero, Matrix.mul_assoc]

/-- **The evaluated rows of `W_k^# = H_k^# Γ_k` under the lattice symmetries at the seam-shifted
connection** (QED3.tex 31a47c5 l.11388–11393; reduction, NOT the source statement: the spin
intertwiner `(S, S')` of `r` is a premise; Divergences NLM1-8.1-M′ (d5)): as
`transpose_evalMatrix_weakenedMeanField_mul_blockSymm_add_seam` for the fields
`H_k(s'', B) Γ_k(s'', B)`, any coarse penalty `b_L = c'`
(`weakenedCovariance_chamber_pullback_blockSymm_add_seam`, `mul_eq_diagonal_mul_of_eq`). -/
theorem transpose_evalMatrix_weakenedMeanField_mul_weakenedCovariance_blockSymm_add_seam
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    (hL : Odd L) (hK' : 13 ≤ K') (m q : ℝ) (Γ : Matrix s s ℂ) (a b' α : ℝ)
    (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (c' : ℝ) (s'' : (Fin 3 → ZMod (L * K')) → ℂ) (B₀ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^
      (i + 1) * K')))) (Fin 3) → ℂ) :
    (evalMatrix (weakenedMeanField γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L (L ^
      k) (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) (m + ρ / 2 * ∑ i, w i) (L ^ k * L ^ (i +
      1)) Γ cubeNeighbours (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap
      (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) * K'))) fun c ↦ (B₀
      + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) a b'
      (expLinkC q fun c ↦ (B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) (expPhaseC
      q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift) fun
      c ↦ (B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) s'' *
      weakenedCovariance γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L (L ^ k)
      (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) (m + ρ / 2 * ∑ i, w i) (L ^ k * L ^ (i +
      1)) Γ cubeNeighbours (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap
      (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) * K'))) fun c ↦ (B₀
      + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) a b' c'
      (expLinkC q fun c ↦ (B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) (expPhaseC
      q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift) fun
      c ↦ (B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) s'')
      (holderQuotient (s := s) (fun x : HolderPair (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^
      (i + 1)) ↦ x.1.1) (fun x ↦ x.1.2) (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 /
      ((L ^ k : ℕ) : ℝ)) ^ α) (fun x ↦ pairTransport q (B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k *
      (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) x.1.1.1 x.1.2.1)))ᵀ
      * ((1 : Matrix (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) (Fin 3 → ZMod (L * (L ^ (i + 1) * K')))
      ℂ) ⊗ₖ S') * diagonal (fun e : (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × s ↦
      latticeSymmetrySign (L * (L ^ (i + 1) * K')) (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦
      ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)))) e.1) =
      fromBlocks ((1 : Matrix (ChamberSite (L ^ k * (L * (L ^ (i + 1) * K')))) (ChamberSite (L ^ k *
        (L * (L ^ (i + 1) * K')))) ℂ) ⊗ₖ S') 0 0 ((1 : Matrix (HolderPair (L ^ k * (L * (L ^ (i + 1)
        * K'))) (L ^ k * L ^ (i + 1))) (HolderPair (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^
        (i + 1))) ℂ) ⊗ₖ S') * diagonal (fun ξ : ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^
        k * L ^ (i + 1)) s ↦ latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K'))) (blockSymm (L ^
        k * L ^ (i + 1)) r t) (legSite ξ)) * (evalMatrix (weakenedMeanField γ w ρ (ZMod.torusCast (L
        ^ k * (L * (L ^ (i + 1) * K')))) L (L ^ k) (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) *
        K'))) (m + ρ / 2 * ∑ i, w i) (L ^ k * L ^ (i + 1)) Γ cubeNeighbours (torusBlockIndex L (L ^
        (i + 1) * K')) (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) *
        K')))) L k (L * (L ^ (i + 1) * K'))) fun c ↦ (connectionAct (blockSymm (L ^ k * L ^ (i + 1))
        r t) B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) a b'
        (expLinkC q fun c ↦ (connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) B₀ + (fun l ↦
        ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l)
        : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) (expPhaseC q (nestedPhaseMap
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift) fun c ↦
        (connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^
        k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
        (LatticeLink.equivCubicalCell.symm c)) (s'' ∘ (MulAction.toPerm (blockSymm 1 r t)).symm) *
        weakenedCovariance γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L (L ^ k)
        (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) (m + ρ / 2 * ∑ i, w i) (L ^ k * L ^ (i +
        1)) Γ cubeNeighbours (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) * K'))) fun c ↦
        (connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^
        k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
        (LatticeLink.equivCubicalCell.symm c)) a b' c' (expLinkC q fun c ↦ (connectionAct (blockSymm
        (L ^ k * L ^ (i + 1)) r t) B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) *
        K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm
        c)) (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
        ZMod.torusLift) fun c ↦ (connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) B₀ + (fun l ↦
        ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l)
        : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) (s'' ∘ (MulAction.toPerm (blockSymm 1 r
        t)).symm)) (holderQuotient (s := s) (fun x : HolderPair (L ^ k * (L * (L ^ (i + 1) * K')))
        (L ^ k * L ^ (i + 1)) ↦ x.1.1) (fun x ↦ x.1.2) (fun x ↦ (max (ZMod.torusSupDist x.1.1.1
        x.1.2.1 : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α) (fun x ↦ pairTransport q (connectionAct (blockSymm
        (L ^ k * L ^ (i + 1)) r t) B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) *
        K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) x.1.1.1 x.1.2.1)))ᵀ.submatrix (legAct
        (blockSymm (L ^ k * L ^ (i + 1)) r t)) ((MulAction.toPerm (blockSymm L r (((L ^ i : ℕ) : ℤ)
        • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))).prodCongr
        (Equiv.refl s)) := by
  have hcub : (fun c ↦ (B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (LatticeLink.equivCubicalCell.symm c)) = pullback
    ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L * (L
    ^ (i + 1) * K'))))).toFun ((blockSymm (L ^ k * L ^ (i + 1)) r t).toLatticeIsometry
    (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).dirs ((blockSymm (L ^ k * L ^ (i +
    1)) r t).toLatticeIsometry (ZMod.torusCast_single (L ^ k * (L * (L ^ (i + 1) * K'))))).sign (fun
    μ ↦ ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))) (Pi.single μ 1)) 1 (fun c ↦ connectionAct
    (blockSymm (L ^ k * L ^ (i + 1)) r t) B₀ (LatticeLink.equivCubicalCell.symm c)) + (fun b ↦
    ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ b : ℝ) : ℂ)) := by
    rw [pullback_connectionAct]
    funext c
    simp only [Pi.add_apply, Equiv.apply_symm_apply]
  have hcub' : (fun c ↦ (connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) B₀ + (fun l ↦ ((seam (n
    := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
    (LatticeLink.equivCubicalCell.symm c)) = (fun c ↦ connectionAct (blockSymm (L ^ k * L ^ (i + 1))
    r t) B₀ (LatticeLink.equivCubicalCell.symm c)) + (fun b ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L
    ^ (i + 1) * K')))) αχ b : ℝ) : ℂ)) := by
    funext c
    simp only [Pi.add_apply, Equiv.apply_symm_apply]
  have hT := AffineSignedPerm.weakenedMeanField_chamber_pullback_blockSymm_add_seam (n := 2) γ w ρ
    hL hK' (m + ρ / 2 * ∑ i, w i) q Γ a b' r t hS hB hχ cubeNeighbours (MulAction.toPerm (blockSymm
    1 r t)) (cubeNeighbours_smul (blockSymm 1 r t)) s'' (fun c ↦ connectionAct (blockSymm (L ^ k * L
    ^ (i + 1)) r t) B₀ (LatticeLink.equivCubicalCell.symm c))
  have hG := AffineSignedPerm.weakenedCovariance_chamber_pullback_blockSymm_add_seam (n := 2) γ w ρ
    hL hK' (m + ρ / 2 * ∑ i, w i) q Γ a b' c' r t hS hB hχ cubeNeighbours (MulAction.toPerm
    (blockSymm 1 r t)) (cubeNeighbours_smul (blockSymm 1 r t)) s'' (fun c ↦ connectionAct (blockSymm
    (L ^ k * L ^ (i + 1)) r t) B₀ (LatticeLink.equivCubicalCell.symm c))
  rw [← hcub, ← hcub'] at hT hG
  have hP := mul_eq_diagonal_mul_of_eq (d := fun x : ChamberSite (L ^ k * (L * (L ^ (i + 1) * K')))
    ↦ latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K'))) (blockSymm (L ^ k * L ^ (i + 1)) r t)
    x.1) (dc := fun e : (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ↦ latticeSymmetrySign (L ^ (i + 1) *
    K') (blockSymm 1 r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^
    i / 2 : ℕ) : ℤ)))) (torusBlockIndex L (L ^ (i + 1) * K') e)) hS (fun e ↦
    latticeSymmetrySign_mul_self _ _ _) hT hG
  rw [submatrix_mul_equiv] at hP
  have hd : ∀ e : (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))), latticeSymmetrySign (L ^ (i + 1) * K')
    (blockSymm 1 r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i /
    2 : ℕ) : ℤ)))) (torusBlockIndex L (L ^ (i + 1) * K') e) * latticeSymmetrySign (L * (L ^ (i + 1)
    * K')) (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦
    ((L ^ i / 2 : ℕ) : ℤ)))) e = 1 := fun e ↦ by
    rw [mul_comm, latticeSymmetrySign_blockSymm (N' := (L ^ (i + 1) * K')) hL r (((L ^ i : ℕ) : ℤ) •
      t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))) e]
    exact latticeSymmetrySign_mul_self _ _ _
  have hR := mul_one_kronecker_mul_diagonal_eq_of_eq (d := fun x : ChamberSite (L ^ k * (L * (L ^ (i
    + 1) * K'))) ↦ latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K'))) (blockSymm (L ^ k * L ^ (i
    + 1)) r t) x.1) (εu := latticeSymmetrySign (L * (L ^ (i + 1) * K')) (blockSymm L r (((L ^ i : ℕ)
    : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))) hS hd hP
  rw [← chamberSiteAct_blockSymm_eq_chamberEquiv] at hR
  exact transpose_evalMatrix_mul_blockSymm_add_seam_of_mul_eq hK' q α r t hχ hR B₀

/-- **The fluctuation fields under the lattice symmetries at the chamber data** (the premise
`hshift` of `finiteActivity_finsetCongr` for the shift `ψ^# ↦ ψ^# + W_k^#(s'', B) Ψ`, QED3.tex
31a47c5 l.11388–11393, `W̄_k^# = H̄_k^#`, through `map_prodMap_fluctuationShift`, for the lattice
line of eq:rgnl-lattice-symmetry, l.12249–12260; reduction, NOT the source statement: the spin
intertwiner `(S, S')` of `r` is a premise; Divergences NLM1-8.1-M′ (d5)): at FBM1's source frame,
for odd `L`, `M = L^{i+1}`, `K' ≥ 13`, `g = blockSymm (L^k M) r t`, the antiperiodic character
and `V V' = 1`, `h ∘ (W^#, W̄^#)(s'', B₀ + A_χ) = (W^#, W̄^#)(s'' ∘ σ⁻¹, g B₀ + A_χ) ∘ a_g` with
`h = pairMap (siteSpinMatrix g_B ε_{g_B} S') (siteSpinMatrix g_B ε_{g_B} (c V' S' V))` on the
fermion fluctuation generators and `a_g = firstLatticeSubst g_B ε_{g_B} g ε_g ![S', c (V' S' V)]`
(`transpose_evalMatrix_weakenedMeanField_mul_weakenedCovariance_blockSymm_add_seam`,
`transpose_evalMatrix_barWeakenedMeanField_eq`, `conj_shiftBlock_mul_firstLatticeMatrix`,
`pairMap_siteSpinMatrix_comp_pairMap_fromCols`). -/
theorem pairMap_siteSpinMatrix_comp_pairMap_weakenedFluctuationField_blockSymm_add_seam
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s (Fin 3 → ZMod
      (L * (L ^ (i + 1) * K'))))] [LinearOrder ((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × s)]
    (hL : Odd L) (hK' : 13 ≤ K') (m q : ℝ) (Γ : Matrix s s ℂ) (a b' α : ℝ)
    (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    {V V' : Matrix s s ℂ} (hV : V * V' = 1) (c : ℂ) (c' : ℝ)
    (s'' : (Fin 3 → ZMod (L * K')) → ℂ) (B₀ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) *
      K')))) (Fin 3) → ℂ) :
    let gB : AffineSignedPerm (Fin 3) := (blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i /
      2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))
    let εu : (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) → ℂ := latticeSymmetrySign (L * (L ^ (i + 1) *
      K')) gB
    let ρu : Equiv.Perm (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) := MulAction.toPerm gB
    pairMap (siteSpinMatrix ρu εu S') (siteSpinMatrix ρu εu (c • (V' * S' * V))) ∘ₗ pairMap
      (weakenedFluctuationField (sc := (L ^ k * L ^ (i + 1))) γ w ρ (ZMod.torusCast (L ^ k * (L * (L
      ^ (i + 1) * K')))) L (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ (nestedPhaseMap
      (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift) (torusBlockIndex L (L
      ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) *
      K')))) L k (L * (L ^ (i + 1) * K')))) q a b' α (L ^ k) c' (B₀ + (fun l ↦ ((seam (n := fun _ ↦
      (L ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) s'')
      (barWeakenedFluctuationField (sc := (L ^ k * L ^ (i + 1))) γ w ρ (ZMod.torusCast (L ^ k * (L *
      (L ^ (i + 1) * K')))) L (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ (nestedPhaseMap
      (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift) (torusBlockIndex L (L
      ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) *
      K')))) L k (L * (L ^ (i + 1) * K')))) q a b' α (L ^ k) V V' (B₀ + (fun l ↦ ((seam (n := fun _
      ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) s'') =
      pairMap (weakenedFluctuationField (sc := (L ^ k * L ^ (i + 1))) γ w ρ (ZMod.torusCast (L ^ k *
        (L * (L ^ (i + 1) * K')))) L (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^
        k * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i + 1) * K')))) q a b' α (L ^ k) c'
        (connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) B₀ + (fun l ↦ ((seam (n := fun _ ↦ (L ^
        k * (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (s'' ∘
        (MulAction.toPerm (blockSymm 1 r t)).symm)) (barWeakenedFluctuationField (sc := (L ^ k * L ^
        (i + 1))) γ w ρ (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L (torusBlockIndex (L ^
        k) (L * (L ^ (i + 1) * K'))) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1)
        * K')))) L k ZMod.torusLift) (torusBlockIndex L (L ^ (i + 1) * K')) (expPhaseC q
        (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k (L * (L ^ (i +
        1) * K')))) q a b' α (L ^ k) V V' (connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) B₀ +
        (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (s'' ∘ (MulAction.toPerm (blockSymm 1 r
        t)).symm)) ∘ₗ firstLatticeSubst (sc := (L ^ k * L ^ (i + 1))) ρu εu (blockSymm (L ^ k * L ^
        (i + 1)) r t) (latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K'))) (blockSymm (L ^ k * L
        ^ (i + 1)) r t)) ![S', c • (V' * S' * V)] := by
  intro gB εu ρu
  have hneg : ∀ X : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ, -(X +
    (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i + 1) * K')))) αχ
    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) = -X + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L *
    (L ^ (i + 1) * K')))) (-αχ) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) := fun X ↦ by
    funext l
    simp only [Pi.neg_apply, Pi.add_apply, map_neg, Complex.ofReal_neg, neg_add]
  have hχ' : ∀ ν, Complex.exp (Complex.I * q * (-αχ) (Set.powersetCard.ofSingleton ν)) = -1 :=
    fun ν ↦ by rw [Pi.neg_apply, Complex.ofReal_neg, mul_neg, Complex.exp_neg, hχ, inv_neg, inv_one]
  have hnegm : ∀ X : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ,
    -(connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) X + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k *
    (L * (L ^ (i + 1) * K')))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) = connectionAct
    (blockSymm (L ^ k * L ^ (i + 1)) r t) (-X) + (fun l ↦ ((seam (n := fun _ ↦ (L ^ k * (L * (L ^ (i
    + 1) * K')))) (-αχ) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) := fun X ↦ by
    rw [map_neg, hneg]
  have hE := transpose_evalMatrix_weakenedMeanField_mul_weakenedCovariance_blockSymm_add_seam γ w ρ
    hL hK' m q Γ a b' α r t hS hB hχ c' s'' B₀
  have hEb₀ := transpose_evalMatrix_weakenedMeanField_mul_blockSymm_add_seam γ w ρ hL hK' m q Γ a b'
    α r t hS hB hχ' s'' (-B₀)
  have hEb := conj_shiftBlock_mul_firstLatticeMatrix _ _ _ _ hV c hEb₀
  rw [← hneg, ← hnegm, ← transpose_evalMatrix_barWeakenedMeanField_eq,
    ← transpose_evalMatrix_barWeakenedMeanField_eq] at hEb
  unfold weakenedFluctuationField barWeakenedFluctuationField
  exact pairMap_siteSpinMatrix_comp_pairMap_fromCols ρu εu _ _ S' (c • (V' * S' * V)) hE hEb

end WSharp

section SourceBasis

open OddCover

/-- **The lattice symmetry of a bond field on a moved link**: `(g B)(g l) = ε B(l)`, `ε` the
orientation sign of the image direction (`connectionAct`, `dir_linkMap`). -/
theorem connectionAct_linkMap {N : ℕ} (g : AffineSignedPerm (Fin 3))
    (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (l : LatticeLink (Fin 3 → ZMod N) (Fin 3)) :
    connectionAct g B (linkMap (fun μ ↦ (Pi.single μ 1 : Fin 3 → ZMod N)) (MulAction.toPerm g)
        g.right.right (fun i ↦ g.right.left (g.right.right i)) l) =
      ((g.right.left (g.right.right l.dir) : ℤ) : ℂ) * B l := by
  simp only [connectionAct, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, dir_linkMap]

variable {n L N M K M' K' : ℕ} [NeZero n] [NeZero L] [NeZero N] [NeZero K] [NeZero K']
  {κ : Type*} [Fintype κ]

/-- **The photon premise `hZ` at the source's block-axial basis** ([MB1, §3.2], QED3.tex 31a47c5
l.5401–5403, 5418–5419: an orthonormal basis of `ker τ` of simultaneous eigenvectors of the three
coordinate reflections, translated to every block; NLM1's lattice symmetries have coordinate sign
changes, l.8625–8626 (`r.right = 1`), and translations preserving the parameter partitions,
l.12249–12251 (`hG`)): for a reflection eigenbasis `b` there are signs `t` such that, with the
box map `σ_g = boxSignedPerm` of the signed basis permutation, `Z(σ'; σ_g z) = g Z(σ' ∘ g_p; z)`
for every box point `z` and all photon parameters `σ'` (`weakenedBasisFluctuation_boxSignedPerm`,
`IsReflectionEigenbasis.exists_signs`, `connectionAct_linkMap`). The source's basis is adapted to
the source's symmetries: no adapted-basis hypothesis enters. The parity hypotheses are those of
`weakenedBasisFluctuation_boxSignedPerm` (at the source: `L` odd, `M` a power of `L`, `ℓ/(LM)` odd,
l.7208–7210; every level `k ≥ 0`, the level-zero family `H_0` included). -/
theorem exists_weakenedBasisFluctuation_boxSignedPerm_eq_connectionAct (hN : M * K = L * N)
    (hN' : M' * K' = N) (hn : Odd n) (hL : Odd L) (hM : Odd M) (hK : Odd K)
    (hM' : Odd M') (hK' : Odd K') {r : SignedPerm (Fin 3)} (hr : r.right = 1) (aH aR : Fin 3 → ℤ)
    (hG : blockSymm M r aH = blockSymm (M' * L) r aR) (k : ℕ)
    {b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b) :
    ∃ t : κ → ℤˣ, ∀ (p₀ : ℝ) (z : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N →
        Set.Icc (-p₀) p₀) (σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ),
      weakenedBasisFluctuation n L M K M' K' k b (fun Υ ↦ (ProbabilityTheory.boxSignedPerm
          (sliceBasisSignedPerm N hL hr ((M' : ℤ) • aR + (fun _ ↦ ((M' / 2 : ℕ) : ℤ)) -
            r • fun _ ↦ ((M' / 2 : ℕ) : ℤ)) t).right
          (fun Υ' ↦ (sliceBasisSignedPerm N hL hr ((M' : ℤ) • aR + (fun _ ↦ ((M' / 2 : ℕ) : ℤ)) -
            r • fun _ ↦ ((M' / 2 : ℕ) : ℤ)) t).left
              ((sliceBasisSignedPerm N hL hr ((M' : ℤ) • aR + (fun _ ↦ ((M' / 2 : ℕ) : ℤ)) -
                r • fun _ ↦ ((M' / 2 : ℕ) : ℤ)) t).right Υ')) p₀ z Υ : ℝ)) σ' =
        connectionAct (blockSymm (n * M) r aH)
          (weakenedBasisFluctuation n L M K M' K' k b (fun Υ ↦ (z Υ : ℝ))
            (fun c ↦ σ' (Sum.map (blockSymm 1 r aH • ·) (blockSymm 1 r aR • ·) c))) := by
  obtain ⟨t, ht⟩ := hb.exists_signs hL r.left
  refine ⟨t, fun p₀ z σ' ↦ funext fun l' ↦ ?_⟩
  obtain ⟨l, rfl⟩ := (linkMap (fun i ↦ (Pi.single i 1 : Fin 3 → ZMod (n * (L * N))))
    (MulAction.toPerm (blockSymm (n * M) r aH)) r.right (fun i ↦ r.left (r.right i))).surjective l'
  exact (weakenedBasisFluctuation_boxSignedPerm hN hN' hn hL hM hK hM' hK' hr aH aR hG k b t ht
    p₀ z σ' l).trans (connectionAct_linkMap (blockSymm (n * M) r aH) _ l).symm

/-- **The photon premise `hZ` in the form of the first families** (as
`exists_weakenedBasisFluctuation_boxSignedPerm_eq_connectionAct`): for a relabelling `ψ` of the
weakening parameters acting on the photon parameters by `g_p = (g_H, g_R)`,
`Z'(σ_inl) = g Z((σ ∘ ψ)_inl)` with `Z = Z(·; z)` and `Z' = Z(·; σ_g z)`. -/
theorem exists_weakenedBasisFluctuation_boxSignedPerm_hZ (hN : M * K = L * N)
    (hN' : M' * K' = N) (hn : Odd n) (hL : Odd L) (hM : Odd M) (hK : Odd K)
    (hM' : Odd M') (hK' : Odd K') {r : SignedPerm (Fin 3)} (hr : r.right = 1) (aH aR : Fin 3 → ℤ)
    (hG : blockSymm M r aH = blockSymm (M' * L) r aR) (k : ℕ)
    {b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b)
    (C : Type*) :
    ∃ t : κ → ℤˣ, ∀ (p₀ : ℝ) (z : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N →
        Set.Icc (-p₀) p₀) (ψ : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ C ≃
          ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ C),
      (∀ j, ψ (Sum.inl j) = Sum.inl (Sum.map (blockSymm 1 r aH • ·) (blockSymm 1 r aR • ·) j)) →
      ∀ σ : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ C → ℂ,
      weakenedBasisFluctuation n L M K M' K' k b (fun Υ ↦ (ProbabilityTheory.boxSignedPerm
          (sliceBasisSignedPerm N hL hr ((M' : ℤ) • aR + (fun _ ↦ ((M' / 2 : ℕ) : ℤ)) -
            r • fun _ ↦ ((M' / 2 : ℕ) : ℤ)) t).right
          (fun Υ' ↦ (sliceBasisSignedPerm N hL hr ((M' : ℤ) • aR + (fun _ ↦ ((M' / 2 : ℕ) : ℤ)) -
            r • fun _ ↦ ((M' / 2 : ℕ) : ℤ)) t).left
              ((sliceBasisSignedPerm N hL hr ((M' : ℤ) • aR + (fun _ ↦ ((M' / 2 : ℕ) : ℤ)) -
                r • fun _ ↦ ((M' / 2 : ℕ) : ℤ)) t).right Υ')) p₀ z Υ : ℝ))
          (fun j ↦ σ (Sum.inl j)) =
        connectionAct (blockSymm (n * M) r aH)
          (weakenedBasisFluctuation n L M K M' K' k b (fun Υ ↦ (z Υ : ℝ))
            (fun j ↦ σ (ψ (Sum.inl j)))) := by
  obtain ⟨t, ht⟩ := exists_weakenedBasisFluctuation_boxSignedPerm_eq_connectionAct hN hN' hn hL
    hM hK hM' hK' hr aH aR hG k hb
  refine ⟨t, fun p₀ z ψ hψ σ ↦ (ht p₀ z _).trans ?_⟩
  have h : (fun c ↦ σ (Sum.inl (Sum.map (blockSymm 1 r aH • ·) (blockSymm 1 r aR • ·) c))) =
      fun j ↦ σ (ψ (Sum.inl j)) := funext fun j ↦ by rw [hψ]
  rw [h]

end SourceBasis

end AbelianGauge.Extraction
