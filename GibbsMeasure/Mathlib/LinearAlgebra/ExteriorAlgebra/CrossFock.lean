/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.HalfSlab
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Insertion
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.SigmaGaussian

/-!
# Fock matrices between two families of crossing modes

On the Grassmann algebra of `κ ×ₗ Fin 2 → R`, a family of crossing modes `M` placed at the
generators `U : M → κ` has the upper generators `crossUpper U (μ, ε) = e (U μ, ε)`, and a family
`M'` placed at `L : M' → κ` has the lower generators `crossLower L (μ, ε) = e (L μ, 1 - ε)`. The
**crossing Fock matrix** of an element `x` is

`𝔑_{U,L}[x]_{I I'} = ∫ β^U_I x ᵗα^L_{I'}`

(`crossFock`), the slab fermion matrix between the crossing modes of the lower level of a slab
(placed at the sites above it) and those of its upper level (placed at the sites below it). For
`M = M'` and `U = L = id` it is `slabFermionMatrix`.

The reflection `Θ x = reverse (pairConj x)` exchanges the upper and lower generators of each
family and conjugates the Berezin integral, so it exchanges the two families and
conjugate-transposes the matrix (`crossFock_reflection`, [LP1] `eq:slab-matrix-adjoint`):

`𝔑_{L,U}[Θ x] = 𝔑_{U,L}[x]ᴴ`, and `𝔑_{L,U}[e^{G(Aᴴ)}] = 𝔑_{U,L}[e^{G(A)}]ᴴ`
(`crossFock_exp_gaussianForm_conjTranspose`).

Under a relabeling `e` of the generators, placing the modes through `e` gives the same matrix
(`crossFock_map_relabel`); under diagonal signs `ψₖ ↦ sₖ ψₖ`, `ψ̄ₖ ↦ sₖ ψ̄ₖ`, `sₖ² = 1`, the
entries pick up the signs of the generators of the modes (`crossFock_map_pairMap_diagonal`,
`crossFock_map_pairMap_of_diag`). The entries depend on the placements only at the modes of the
entry (`crossFock_congr`). Around a cycle of slabs, splitting the crossing weights `c = α β` of
every level between the two adjacent slabs leaves the trace unchanged
(`trace_list_ofFn_prod_sigmaBlock_fockWeight_split`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.2,
  `eq:slab-fermion-matrix`, `eq:slab-matrix-adjoint`.
-/

@[expose] public section

open Module Matrix

namespace ExteriorAlgebra

variable {R : Type*} [CommRing R] {κ : Type*} [LinearOrder κ] {M M' : Type*} [LinearOrder M]
  [LinearOrder M']

/-- The monomial `β^U_I = ∏_{q ∈ I} ι(crossUpper U q)` of the upper generators of the modes `I`
placed at `U`, in increasing order. -/
noncomputable def crossUpMonomial (U : M → κ) (I : Finset (M ×ₗ Fin 2)) :
    ExteriorAlgebra R (κ ×ₗ Fin 2 → R) :=
  (I.sort.map fun q ↦ ι R (crossUpper U q)).prod

/-- The monomial `∏_{q ∈ I} ι(crossLower L q)` of the lower generators of the modes `I` placed at
`L`, in increasing order. -/
noncomputable def crossLoMonomial (L : M → κ) (I : Finset (M ×ₗ Fin 2)) :
    ExteriorAlgebra R (κ ×ₗ Fin 2 → R) :=
  (I.sort.map fun q ↦ ι R (crossLower L q)).prod

variable [Fintype κ]

/-- **The crossing Fock matrix** of an element `x` between the modes `M` placed at `U` (upper
generators) and the modes `M'` placed at `L` (lower generators):
`𝔑_{U,L}[x]_{I I'} = ∫ β^U_I x ᵗα^L_{I'}`. -/
noncomputable def crossFock (U : M → κ) (L : M' → κ) (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    Matrix (Finset (M ×ₗ Fin 2)) (Finset (M' ×ₗ Fin 2)) R :=
  Matrix.of fun I I' ↦ berezin (Pi.basisFun R (κ ×ₗ Fin 2))
    (crossUpMonomial U I * x * CliffordAlgebra.reverse (crossLoMonomial L I'))

theorem crossFock_apply (U : M → κ) (L : M' → κ) (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R))
    (I : Finset (M ×ₗ Fin 2)) (I' : Finset (M' ×ₗ Fin 2)) :
    crossFock U L x I I' = berezin (Pi.basisFun R (κ ×ₗ Fin 2))
      (crossUpMonomial U I * x * CliffordAlgebra.reverse (crossLoMonomial L I')) :=
  rfl

/-- **The crossing Fock matrix depends on the placements only at the modes of its entry.** -/
theorem crossFock_congr {U U₁ : M → κ} {L L₁ : M' → κ}
    (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) {I : Finset (M ×ₗ Fin 2)}
    {I' : Finset (M' ×ₗ Fin 2)} (hU : ∀ q ∈ I, U (ofLex q).1 = U₁ (ofLex q).1)
    (hL : ∀ q ∈ I', L (ofLex q).1 = L₁ (ofLex q).1) :
    crossFock U L x I I' = crossFock U₁ L₁ x I I' := by
  have h1 : crossUpMonomial (R := R) U I = crossUpMonomial U₁ I := by
    unfold crossUpMonomial
    congr 1
    refine List.map_congr_left fun q hq ↦ ?_
    rw [Finset.mem_sort] at hq
    simp only [crossUpper, hU q hq]
  have h2 : crossLoMonomial (R := R) L I' = crossLoMonomial L₁ I' := by
    unfold crossLoMonomial
    congr 1
    refine List.map_congr_left fun q hq ↦ ?_
    rw [Finset.mem_sort] at hq
    simp only [crossLower, hL q hq]
  rw [crossFock_apply, crossFock_apply, h1, h2]

section Relabel

variable {κ' : Type*} [LinearOrder κ']

omit [LinearOrder M] [Fintype κ] in
theorem relabel_crossUpper (e : κ ≃ κ') (U : M → κ) (q : M ×ₗ Fin 2) :
    relabel (R := R) e (crossUpper U q) = crossUpper (e ∘ U) q := by
  simp [crossUpper, relabel_single]

omit [LinearOrder M] [Fintype κ] in
theorem relabel_crossLower (e : κ ≃ κ') (L : M → κ) (q : M ×ₗ Fin 2) :
    relabel (R := R) e (crossLower L q) = crossLower (e ∘ L) q := by
  simp [crossLower, relabel_single]

omit [Fintype κ] in
theorem map_relabel_crossUpMonomial (e : κ ≃ κ') (U : M → κ) (I : Finset (M ×ₗ Fin 2)) :
    map (relabel (R := R) e).toLinearMap (crossUpMonomial U I) = crossUpMonomial (e ∘ U) I := by
  simp only [crossUpMonomial, map_list_prod, List.map_map, Function.comp_def, map_apply_ι,
    LinearEquiv.coe_coe, relabel_crossUpper]

omit [Fintype κ] in
theorem map_relabel_crossLoMonomial (e : κ ≃ κ') (L : M → κ) (I : Finset (M ×ₗ Fin 2)) :
    map (relabel (R := R) e).toLinearMap (crossLoMonomial L I) = crossLoMonomial (e ∘ L) I := by
  simp only [crossLoMonomial, map_list_prod, List.map_map, Function.comp_def, map_apply_ι,
    LinearEquiv.coe_coe, relabel_crossLower]

variable [Fintype κ']

/-- **The crossing Fock matrix under a relabeling of the generators** ([LP1]
`eq:slab-operator-rules`): relabeling the generators of an element along `e` and placing the modes
through `e` gives the same matrix, `𝔑_{e U, e L}[e x] = 𝔑_{U, L}[x]`. No mode sign appears: the
modes keep their order. -/
theorem crossFock_map_relabel (e : κ ≃ κ') (U : M → κ) (L : M' → κ)
    (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    crossFock (e ∘ U) (e ∘ L) (map (relabel (R := R) e).toLinearMap x) = crossFock U L x := by
  ext I I'
  rw [crossFock_apply, crossFock_apply, ← map_relabel_crossUpMonomial,
    ← map_relabel_crossLoMonomial, ← map_reverse, ← map_mul, ← map_mul, berezin_map_relabel]

end Relabel

section Diagonal

/-- The diagonal substitution `ψₖ ↦ sₖ ψₖ`, `ψ̄ₖ ↦ sₖ ψ̄ₖ` on a generator. -/
theorem pairMap_diagonal_single (s : κ → R) (q : κ ×ₗ Fin 2) :
    pairMap (diagonal s) (diagonal s) (Pi.single q 1) = s (ofLex q).1 • Pi.single q 1 := by
  obtain ⟨⟨k, c⟩, rfl⟩ := toLex.surjective q
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  rcases hc with rfl | rfl
  · rw [pairMap_single_zero]
    simp [diagonal_apply, ite_smul]
  · rw [pairMap_single_one]
    simp [diagonal_apply, ite_smul]

theorem map_pairMap_diagonal_crossUpMonomial (s : κ → R) (U : M → κ) (I : Finset (M ×ₗ Fin 2)) :
    map (pairMap (diagonal s) (diagonal s)) (crossUpMonomial U I) =
      (∏ q ∈ I, s (U (ofLex q).1)) • crossUpMonomial U I := by
  have h : ∀ q, ι R (pairMap (diagonal s) (diagonal s) (crossUpper U q)) =
      s (U (ofLex q).1) • ι R (crossUpper U q) := fun q ↦ by
    rw [crossUpper, pairMap_diagonal_single, map_smul]
    simp
  simp only [crossUpMonomial, map_list_prod, List.map_map, Function.comp_def, map_apply_ι, h]
  rw [list_prod_map_smul]
  congr 1
  rw [Finset.prod_eq_multiset_prod, ← Finset.sort_eq I (· ≤ ·), Multiset.map_coe,
    Multiset.prod_coe]

theorem map_pairMap_diagonal_crossLoMonomial (s : κ → R) (L : M → κ) (I : Finset (M ×ₗ Fin 2)) :
    map (pairMap (diagonal s) (diagonal s)) (crossLoMonomial L I) =
      (∏ q ∈ I, s (L (ofLex q).1)) • crossLoMonomial L I := by
  have h : ∀ q, ι R (pairMap (diagonal s) (diagonal s) (crossLower L q)) =
      s (L (ofLex q).1) • ι R (crossLower L q) := fun q ↦ by
    rw [crossLower, pairMap_diagonal_single, map_smul]
    simp
  simp only [crossLoMonomial, map_list_prod, List.map_map, Function.comp_def, map_apply_ι, h]
  rw [list_prod_map_smul]
  congr 1
  rw [Finset.prod_eq_multiset_prod, ← Finset.sort_eq I (· ≤ ·), Multiset.map_coe,
    Multiset.prod_coe]

/-- **The crossing Fock matrix under diagonal signs of the generators**: for `sₖ² = 1`, the
substitution `ψₖ ↦ sₖ ψₖ`, `ψ̄ₖ ↦ sₖ ψ̄ₖ` multiplies the entries by the signs of the generators of
the modes, `𝔑[S x] = s_U 𝔑[x] s_L` (`fockWeight` of the signs); the Berezin integral is unchanged,
`(det S)² = 1`. -/
theorem crossFock_map_pairMap_diagonal [Fintype M] [Fintype M'] {s : κ → R}
    (hs : ∀ k, s k * s k = 1) (U : M → κ)
    (L : M' → κ) (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    crossFock U L (map (pairMap (diagonal s) (diagonal s)) x) =
      fockWeight (fun q ↦ s (U (ofLex q).1)) * crossFock U L x *
        fockWeight (fun q ↦ s (L (ofLex q).1)) := by
  have hU : ∀ I, crossUpMonomial (R := R) U I = (∏ q ∈ I, s (U (ofLex q).1)) •
      map (pairMap (diagonal s) (diagonal s)) (crossUpMonomial U I) := fun I ↦ by
    rw [map_pairMap_diagonal_crossUpMonomial, smul_smul, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun q _ ↦ hs _, one_smul]
  have hL : ∀ I', crossLoMonomial (R := R) L I' = (∏ q ∈ I', s (L (ofLex q).1)) •
      map (pairMap (diagonal s) (diagonal s)) (crossLoMonomial L I') := fun I' ↦ by
    rw [map_pairMap_diagonal_crossLoMonomial, smul_smul, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun q _ ↦ hs _, one_smul]
  have hdet : (diagonal s).det * (diagonal s).det = 1 := by
    rw [det_diagonal, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k _ ↦ hs k
  ext I I'
  simp only [fockWeight, diagonal_mul, mul_diagonal, crossFock_apply]
  conv_lhs => rw [hU I, hL I']
  rw [map_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← map_reverse,
    ← map_mul, ← map_mul, LinearMap.map_smul, LinearMap.map_smul, berezin_map_pairMap, hdet,
    one_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- **The crossing Fock matrix under a diagonal substitution with signs**, for a matrix `S` given
by its entries (no decidability of the generators is fixed by the statement): `S = diag(s)`,
`sₖ² = 1`. -/
theorem crossFock_map_pairMap_of_diag [Fintype M] [Fintype M'] {S : Matrix κ κ R} {s : κ → R}
    (hS : ∀ k k', k ≠ k' → S k k' = 0) (hSs : ∀ k, S k k = s k) (hs : ∀ k, s k * s k = 1)
    (U : M → κ) (L : M' → κ) (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    crossFock U L (map (pairMap S S) x) =
      fockWeight (fun q ↦ s (U (ofLex q).1)) * crossFock U L x *
        fockWeight (fun q ↦ s (L (ofLex q).1)) := by
  obtain rfl : S = diagonal s := by
    ext k k'
    by_cases hk : k = k'
    · subst hk
      rw [hSs, diagonal_apply_eq]
    · rw [hS k k' hk, diagonal_apply_ne _ hk]
  exact crossFock_map_pairMap_diagonal hs U L x

end Diagonal


/-! ### Splitting the crossing weights between adjacent slabs -/

section Split

omit [LinearOrder κ] [Fintype κ] in
/-- The entries of a Fock matrix between diagonal weights, with the closing parity. -/
theorem fockWeight_mul_mul_fockWeight_mul_apply {K K' : Type*} [LinearOrder K]
    [LinearOrder K'] [Fintype K] [Fintype K'] (β : K ×ₗ Fin 2 → R)
    (B : Matrix (Finset (K ×ₗ Fin 2)) (Finset (K' ×ₗ Fin 2)) R) (α : K' ×ₗ Fin 2 → R) (b : Prop)
    [Decidable b] (I : Finset (K ×ₗ Fin 2)) (I' : Finset (K' ×ₗ Fin 2)) :
    (fockWeight β * B * fockWeight α *
        (if b then (fockParity : Matrix (Finset (K' ×ₗ Fin 2)) _ R) else 1)) I I' =
      (∏ q ∈ I, β q) * B I I' * (∏ q ∈ I', α q) * (if b then (-1) ^ I'.card else 1) := by
  split_ifs <;> simp [fockWeight, fockParity, Matrix.mul_diagonal, Matrix.diagonal_mul]

omit [LinearOrder κ] [Fintype κ] in
/-- **Splitting the crossing weights between adjacent slabs leaves the trace unchanged**: around
a cycle of slabs between Fock spaces of changing classes `a i`, if the crossing weights `cᵢ` of
the upper level of the slab `i` split as `α β` of its class, then moving the factor `β` to the
lower end of the next slab gives the same trace,
`tr ∏ᵢ (Bᵢ c_i Pᵢ) = tr ∏ᵢ (β_{a i} Bᵢ α_{a (i+1)} Pᵢ)`, `Pᵢ` the closing parities. This is the
symmetric placement of the crossing weights of [LP1] `eq:slab-kernel`, `√(ω_{I'} ω_I)`. -/
theorem trace_list_ofFn_prod_sigmaBlock_fockWeight_split {O : Type*} [DecidableEq O] [Fintype O]
    {K : O → Type*} [∀ o, LinearOrder (K o)] [∀ o, Fintype (K o)] {N : ℕ} (a : Fin (N + 2) → O)
    (B : (i : Fin (N + 2)) →
      Matrix (Finset (K (a i) ×ₗ Fin 2)) (Finset (K (a (finRotate (N + 2) i)) ×ₗ Fin 2)) R)
    (c : (i : Fin (N + 2)) → K (a (finRotate (N + 2) i)) ×ₗ Fin 2 → R)
    (α β : (o : O) → K o ×ₗ Fin 2 → R)
    (hc : ∀ i, c i = α (a (finRotate (N + 2) i)) * β (a (finRotate (N + 2) i)))
    (b : Fin (N + 2) → Prop) [DecidablePred b] :
    trace (List.ofFn fun i ↦ sigmaBlock (Φ := fun o ↦ Finset (K o ×ₗ Fin 2)) (a i)
        (a (finRotate (N + 2) i)) (B i * fockWeight (c i) *
          (if b i then fockParity else 1))).prod =
      trace (List.ofFn fun i ↦ sigmaBlock (Φ := fun o ↦ Finset (K o ×ₗ Fin 2)) (a i)
        (a (finRotate (N + 2) i)) (fockWeight (β (a i)) * B i *
          fockWeight (α (a (finRotate (N + 2) i))) * (if b i then fockParity else 1))).prod := by
  rw [trace_list_ofFn_prod_sigmaBlock, trace_list_ofFn_prod_sigmaBlock]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have h1 : ∀ i, (B i * fockWeight (c i) * (if b i then fockParity else 1) :
      Matrix (Finset (K (a i) ×ₗ Fin 2)) (Finset (K (a (finRotate (N + 2) i)) ×ₗ Fin 2)) R)
      (I i) (I (finRotate (N + 2) i)) =
      B i (I i) (I (finRotate (N + 2) i)) * ((∏ q ∈ I (finRotate (N + 2) i),
        α (a (finRotate (N + 2) i)) q) * ∏ q ∈ I (finRotate (N + 2) i),
          β (a (finRotate (N + 2) i)) q) * (if b i then (-1) ^ (I (finRotate (N + 2) i)).card
            else 1) := fun i ↦ by
    rw [hc i, ← Finset.prod_mul_distrib]
    split_ifs <;> simp [fockWeight, fockParity, Matrix.mul_diagonal]
  simp only [h1, fockWeight_mul_mul_fockWeight_mul_apply]
  have hrot : ∏ i, ∏ q ∈ I (finRotate (N + 2) i), β (a (finRotate (N + 2) i)) q =
      ∏ i, ∏ q ∈ I i, β (a i) q :=
    Equiv.prod_comp (finRotate (N + 2)) fun i ↦ ∏ q ∈ I i, β (a i) q
  calc ∏ i, B i (I i) (I (finRotate (N + 2) i)) * ((∏ q ∈ I (finRotate (N + 2) i),
          α (a (finRotate (N + 2) i)) q) * ∏ q ∈ I (finRotate (N + 2) i),
            β (a (finRotate (N + 2) i)) q) *
          (if b i then (-1) ^ (I (finRotate (N + 2) i)).card else 1) =
        (∏ i, ∏ q ∈ I (finRotate (N + 2) i), β (a (finRotate (N + 2) i)) q) *
          ∏ i, B i (I i) (I (finRotate (N + 2) i)) * (∏ q ∈ I (finRotate (N + 2) i),
            α (a (finRotate (N + 2) i)) q) *
              (if b i then (-1) ^ (I (finRotate (N + 2) i)).card else 1) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by ring
    _ = _ := by
        rw [hrot, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by ring

end Split

section Star

variable [StarRing R]

omit [Fintype κ] [LinearOrder M] [LinearOrder M'] in
theorem pairConj_crossUpper (U : M → κ) (q : M ×ₗ Fin 2) :
    pairConj (crossUpper U q : κ ×ₗ Fin 2 → R) = crossLower U q := by
  obtain ⟨⟨μ, ε⟩, rfl⟩ := toLex.surjective q
  fin_cases ε <;> simp only [crossUpper, crossLower, pairConj_single] <;> simp

omit [Fintype κ] [LinearOrder M] [LinearOrder M'] in
theorem pairConj_crossLower (L : M → κ) (q : M ×ₗ Fin 2) :
    pairConj (crossLower L q : κ ×ₗ Fin 2 → R) = crossUpper L q := by
  obtain ⟨⟨μ, ε⟩, rfl⟩ := toLex.surjective q
  fin_cases ε <;> simp only [crossUpper, crossLower, pairConj_single] <;> simp

omit [Fintype κ] [LinearOrder M'] in
theorem mapSemilinear_crossUpMonomial (U : M → κ) (I : Finset (M ×ₗ Fin 2)) :
    mapSemilinear pairConj (crossUpMonomial U I : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) =
      crossLoMonomial U I := by
  simp only [crossUpMonomial, crossLoMonomial, map_list_prod, List.map_map, Function.comp_def,
    mapSemilinear_ι, pairConj_crossUpper]

omit [Fintype κ] [LinearOrder M'] in
theorem mapSemilinear_crossLoMonomial (L : M → κ) (I : Finset (M ×ₗ Fin 2)) :
    mapSemilinear pairConj (crossLoMonomial L I : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) =
      crossUpMonomial L I := by
  simp only [crossUpMonomial, crossLoMonomial, map_list_prod, List.map_map, Function.comp_def,
    mapSemilinear_ι, pairConj_crossLower]

/-- **[LP1] `eq:slab-matrix-adjoint` between two families of crossing modes**: the reflection
`Θ x = reverse (pairConj x)` exchanges the families and conjugate-transposes the crossing Fock
matrix, `𝔑_{L,U}[Θ x] = 𝔑_{U,L}[x]ᴴ`. -/
theorem crossFock_reflection (U : M → κ) (L : M' → κ) (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    crossFock L U (CliffordAlgebra.reverse (mapSemilinear pairConj x)) =
      (crossFock U L x)ᴴ := by
  ext I' I
  simp only [conjTranspose_apply, crossFock_apply]
  rw [← berezin_reverse_mapSemilinear_pairConj]
  congr 1
  simp only [map_mul, CliffordAlgebra.reverse.map_mul, mapSemilinear_reverse,
    CliffordAlgebra.reverse_reverse, mapSemilinear_crossUpMonomial,
    mapSemilinear_crossLoMonomial]
  rw [← mul_assoc]

variable [Algebra ℚ R]

/-- **The crossing Fock matrices of the Gaussians of adjoint blocks are adjoint**:
`𝔑_{L,U}[e^{G(Aᴴ)}] = 𝔑_{U,L}[e^{G(A)}]ᴴ`. -/
theorem crossFock_exp_gaussianForm_conjTranspose (U : M → κ) (L : M' → κ)
    (A : Matrix κ κ R) :
    crossFock L U (IsNilpotent.exp (gaussianForm Aᴴ)) =
      (crossFock U L (IsNilpotent.exp (gaussianForm A)))ᴴ := by
  rw [← reverse_mapSemilinear_exp_gaussianForm, crossFock_reflection]

end Star

end ExteriorAlgebra
