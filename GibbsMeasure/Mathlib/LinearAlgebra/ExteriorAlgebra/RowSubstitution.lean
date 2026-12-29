/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Substitution
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The substitution of a set of generators by rows

For a finite set `U` of labels and rows `T : Matrix κ κ R`, `substRows U T` is the matrix, in the
convention of `pairMap` (column `j` is the image of `ψ_j`), of the substitution
`ψ_j ↦ ∑_k T j k ψ_k` for `j ∈ U` that fixes the other generators. With the barred rows `Tb`,
`pairMap (substRows U T) (substRows U Tb)` is the local substitution `sub_{Y,A}` of
[RN1, Theorem B (iii)] ([NL1, eq:rg-step-local-substitution]). There `U` is the set of unit
generators over `Y`, and `T` is the reconstruction rows `T_Y^{(1)}`, `T_Y^{(2)}` into the ordinary
and pair legs.

* `mul_substRows_apply`, `mul_substRows_eq_self`: `E * substRows U T = E` when `E Tᵀ = E` on the
  columns of `U`.
* `pairMap_comp_pairMap_substRows`, `map_pairMap_comp_map_pairMap_substRows`
  ([RN1, Theorem B (iv)]): an evaluation `pairMap E Eb` that the rows recover on `U` is unchanged by
  the substitution, both as a substitution of the generators and as an algebra homomorphism.
* `shiftRows U T`, `mul_shiftRows_eq`, `map_pairMap_comp_map_pairMap_shiftRows`: the shift
  `ψ_j ↦ ψ_j + ∑_k T j k ψ_k` of the generators of `U` (NLM1's `ψ^# ↦ ψ^# + J_k^# Ψ` and
  `ψ^# ↦ ψ^# + W_k^#`), and its evaluation: `E * shiftRows U T = E'` when `E + E Tᵀ = E'` on the
  columns of `U` and `E = E'` off `U`.
* `fluctuationShift f` (NLM1's `ψ^# ↦ ψ^# + W_k^#` on the exterior algebra of `N × M`, the
  fluctuation generators `N` first as in `AbelianGauge.fieldGaussianIntegral`): the algebra map of
  `(w, ψ) ↦ (w + f ψ, ψ)`; on the old generators it is `map (inr + inl ∘ f)`
  (`fluctuationShift_map_inr`).
* `map_inr_add_inl_comp_pairMap_congr`: the shift `ψ ↦ (W ψ, ψ)` of an expression supported on
  the generators `S` (fixed by the projection `pairMap (diagonal 1_S) (diagonal 1_{Sb})`) only reads
  the columns of `W` at `S`. (The block integration of `Renormalization/DensityIdentity` produces
  the fluctuation in the other order; the two are exchanged by `LinearEquiv.prodComm`.)
* `mul_transpose_mul_transpose_apply_eq` (the recovery premise from `T_k H_k = 1`): if the
  evaluation is `E = Φ Mᵀ` and the rows recover `M` on `U` (`(T M) j = M j`, `j ∈ U`), then
  `E Tᵀ = E` on the columns of `U`. For the unit generators the row of `M` is that of the
  identity, so `(T M) j = M j` is `T_k(A) H_k(A) = 1`
  (`AffineSignedPerm.reconstructionInC_add_reconstructionOutC_mul_meanFieldC`).

## References

* [RN1] *Relevant extraction and normalized contraction* (`RNM1.tex` of the paper host),
  Theorem B (iii)–(iv) (`thm:reconstruction`).
* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §3.4
  (eq:rg-step-local-substitution) and §9 (`ev_1 sub_{Y,B} = ev_f`).
-/

@[expose] public section

noncomputable section

open Matrix

namespace ExteriorAlgebra

variable {R : Type*} [CommRing R] {κ κ' : Type*} [DecidableEq κ]

/-- **The matrix of the substitution of the generators of `U` by the rows `T`**: column `j ∈ U` is
the row `T j`, the other columns are those of `1`. -/
def substRows (U : Finset κ) (T : Matrix κ κ R) : Matrix κ κ R :=
  Matrix.of fun k j ↦ if j ∈ U then T j k else (1 : Matrix κ κ R) k j

theorem mul_substRows_apply [Fintype κ] (E : Matrix κ' κ R) (U : Finset κ) (T : Matrix κ κ R)
    (k' : κ') (j : κ) :
    (E * substRows U T) k' j = if j ∈ U then (E * Tᵀ) k' j else E k' j := by
  split_ifs with hj
  · simp [Matrix.mul_apply, substRows, hj]
  · simp [Matrix.mul_apply, substRows, hj, Matrix.one_apply]

/-- **A substitution recovered by the evaluation**: `E * substRows U T = E` if `E Tᵀ = E` on the
columns of `U`. -/
theorem mul_substRows_eq_self [Fintype κ] {E : Matrix κ' κ R} {U : Finset κ} {T : Matrix κ κ R}
    (h : ∀ k', ∀ j ∈ U, (E * Tᵀ) k' j = E k' j) : E * substRows U T = E := by
  ext k' j
  rw [mul_substRows_apply]
  split_ifs with hj
  · exact h k' j hj
  · rfl

/-! ### Shifts of generators -/

/-- **The matrix of the shift of the generators of `U` by the rows `T`**:
`ψ_j ↦ ψ_j + ∑_k T j k ψ_k` for `j ∈ U`, the other generators fixed. -/
def shiftRows (U : Finset κ) (T : Matrix κ κ R) : Matrix κ κ R :=
  Matrix.of fun k j ↦ (1 : Matrix κ κ R) k j + if j ∈ U then T j k else 0

theorem mul_shiftRows_apply [Fintype κ] (E : Matrix κ' κ R) (U : Finset κ) (T : Matrix κ κ R)
    (k' : κ') (j : κ) :
    (E * shiftRows U T) k' j = E k' j + if j ∈ U then (E * Tᵀ) k' j else 0 := by
  split_ifs with hj
  · simp [Matrix.mul_apply, shiftRows, hj, mul_add, Finset.sum_add_distrib, Matrix.one_apply]
  · simp [Matrix.mul_apply, shiftRows, hj, Matrix.one_apply]

/-- **The evaluation of a shift**: `E * shiftRows U T = E'` if `E + E Tᵀ = E'` on the columns of
`U` and `E = E'` on the other columns. -/
theorem mul_shiftRows_eq [Fintype κ] {E E' : Matrix κ' κ R} {U : Finset κ} {T : Matrix κ κ R}
    (h : ∀ k', ∀ j ∈ U, E k' j + (E * Tᵀ) k' j = E' k' j)
    (h' : ∀ k', ∀ j ∉ U, E k' j = E' k' j) : E * shiftRows U T = E' := by
  ext k' j
  rw [mul_shiftRows_apply]
  split_ifs with hj
  · exact h k' j hj
  · rw [add_zero]
    exact h' k' j hj

/-- **The rows of the shift by a difference of evaluations**: on old generators `inl g` and unit
generators `inr v`, `ψ_{inl g} ↦ ψ_{inl g} + ∑_v (P₁ - P₀) v g ψ_{inr v}` (NLM1's
`ψ^# ↦ ψ^# + J_k^# Ψ` with `J_k^# = H_k^#(B + Z) - H_k^#(B)`, in the evaluation matrices
`P₀ = H^#(B)`, `P₁ = H^#(B + Z)`). -/
def diffRows {G V : Type*} (P₀ P₁ : Matrix V G R) : Matrix (G ⊕ V) (G ⊕ V) R :=
  Matrix.of fun j k ↦ match j, k with
    | .inl g, .inr v => (P₁ - P₀) v g
    | _, _ => 0

/-- **The evaluation of the `J^#` shift** ([NL1, §9]: evaluating `ψ^# + J_k^#(1, B, Z) Ψ` at
`Ψ^f` gives `H_k^#(B + Z) Ψ^f`): the evaluation `fromCols P₀ 1` (old generators by `P₀`, unit
generators fixed) after the shift by `diffRows P₀ P₁` is `fromCols P₁ 1`. -/
theorem fromCols_mul_shiftRows_diffRows {G V : Type*} [Fintype G] [Fintype V] [DecidableEq G]
    [DecidableEq V] (P₀ P₁ : Matrix V G R) :
    Matrix.fromCols P₀ (1 : Matrix V V R) *
        shiftRows (Finset.univ.map Function.Embedding.inl) (diffRows P₀ P₁) =
      Matrix.fromCols P₁ 1 := by
  refine mul_shiftRows_eq (fun k' j hj ↦ ?_) (fun k' j hj ↦ ?_)
  · obtain ⟨g, -, rfl⟩ := Finset.mem_map.1 hj
    simp [Matrix.mul_apply, diffRows, Fintype.sum_sum_type, Matrix.one_apply, Matrix.fromCols]
  · rcases j with g | v
    · exact absurd (Finset.mem_map_of_mem _ (Finset.mem_univ g)) hj
    · simp

omit [DecidableEq κ] in
/-- **The recovery premise from `T M = M`** ([RN1, Theorem B (iv)]): for an evaluation
`E = Φ Mᵀ` (`ψ_k ↦ ∑_u M k u Φ_u`), rows with `(T M) j = M j` for `j ∈ U` give `E Tᵀ = E` on the
columns of `U`. -/
theorem mul_transpose_mul_transpose_apply_eq [Fintype κ] {μ : Type*} [Fintype μ]
    (Φ : Matrix κ' μ R) (M : Matrix κ μ R) {U : Finset κ} {T : Matrix κ κ R}
    (hT : ∀ j ∈ U, (T * M) j = M j) (k' : κ') {j : κ} (hj : j ∈ U) :
    (Φ * Mᵀ * Tᵀ) k' j = (Φ * Mᵀ) k' j := by
  rw [Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [hT j hj]

variable [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ']

omit [Fintype κ'] in
/-- **The evaluation of the substitution** ([RN1, Theorem B (iv)]): if the rows recover the
evaluation on `U`, `E Tᵀ = E` and `Eb Tbᵀ = Eb` there, then
`pairMap E Eb ∘ pairMap (substRows U T) (substRows U Tb) = pairMap E Eb`. -/
theorem pairMap_comp_pairMap_substRows [Finite κ'] {E Eb : Matrix κ' κ R} {U : Finset κ}
    {T Tb : Matrix κ κ R} (h : ∀ k', ∀ j ∈ U, (E * Tᵀ) k' j = E k' j)
    (hb : ∀ k', ∀ j ∈ U, (Eb * Tbᵀ) k' j = Eb k' j) :
    pairMap E Eb ∘ₗ pairMap (substRows U T) (substRows U Tb) = pairMap E Eb := by
  rw [pairMap_comp_pairMap, mul_substRows_eq_self h, mul_substRows_eq_self hb]

omit [Fintype κ'] in
/-- **The evaluated substitution** ([NL1, §9]: `ev_1 sub_{Y,B} = ev_f`): the algebra
homomorphisms satisfy `map (pairMap E Eb) ∘ map (pairMap (substRows U T) (substRows U Tb)) =
map (pairMap E Eb)` when the rows recover the evaluation on `U`. -/
theorem map_pairMap_comp_map_pairMap_substRows [Finite κ'] {E Eb : Matrix κ' κ R} {U : Finset κ}
    {T Tb : Matrix κ κ R} (h : ∀ k', ∀ j ∈ U, (E * Tᵀ) k' j = E k' j)
    (hb : ∀ k', ∀ j ∈ U, (Eb * Tbᵀ) k' j = Eb k' j) :
    (map (pairMap E Eb)).comp (map (pairMap (substRows U T) (substRows U Tb))) =
      map (pairMap E Eb) := by
  rw [map_comp_map, pairMap_comp_pairMap_substRows h hb]

omit [Fintype κ'] in
/-- **The evaluated shift** ([NL1, §9]: `ev (ψ^# + W_k^#(1, B)) = ev_1 ψ^#`, and
`ev_f (ψ^# + J_k^#(1, B, Z) Ψ) = H_k^#(B + Z) Ψ^f`): the algebra homomorphisms satisfy
`map (pairMap E Eb) ∘ map (pairMap (shiftRows U T) (shiftRows U Tb)) = map (pairMap E' Eb')` when
the shifted evaluations agree with `E'`, `Eb'`. -/
theorem map_pairMap_comp_map_pairMap_shiftRows [Finite κ'] {E Eb E' Eb' : Matrix κ' κ R}
    {U : Finset κ} {T Tb : Matrix κ κ R} (h : ∀ k', ∀ j ∈ U, E k' j + (E * Tᵀ) k' j = E' k' j)
    (h' : ∀ k', ∀ j ∉ U, E k' j = E' k' j)
    (hb : ∀ k', ∀ j ∈ U, Eb k' j + (Eb * Tbᵀ) k' j = Eb' k' j)
    (hb' : ∀ k', ∀ j ∉ U, Eb k' j = Eb' k' j) :
    (map (pairMap E Eb)).comp (map (pairMap (shiftRows U T) (shiftRows U Tb))) =
      map (pairMap E' Eb') := by
  rw [map_comp_map, pairMap_comp_pairMap, mul_shiftRows_eq h h', mul_shiftRows_eq hb hb']

/-! ### Shifts by a field in a second factor -/

omit [DecidableEq κ] [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ'] in
/-- Rows agreeing on the columns of `S` agree after the projection onto the generators of `S`. -/
theorem mul_diagonal_ite_congr [Fintype κ] [DecidableEq κ] {P P' : Matrix κ' κ R} {S : Finset κ}
    (h : ∀ k, ∀ j ∈ S, P k j = P' k j) :
    P * diagonal (fun j ↦ if j ∈ S then (1 : R) else 0) =
      P' * diagonal (fun j ↦ if j ∈ S then (1 : R) else 0) := by
  ext k j
  simp only [mul_diagonal]
  split_ifs with hj
  · rw [h k j hj]
  · rw [mul_zero, mul_zero]

omit [Fintype κ'] in
/-- **A shift by a field in a second factor only reads the rows of the supported generators**
([NL1, prop:rgnl-finite-locality]: the substitution `ψ^# ↦ ψ^# + W_k^#` of an expression with legs
in `S` only reads the rows of `W_k^#` at `S`): let `y` be supported on the generators `S`, `Sb`,
i.e. fixed by the projection `pairMap (diagonal 1_S) (diagonal 1_{Sb})`. Then its images under
`ψ ↦ (ψ, W ψ)` agree for fields `W`, `W'` (and `Wb`, `Wb'`) which agree on the columns of `S`
(of `Sb`). -/
theorem map_inr_add_inl_comp_pairMap_congr [Finite κ'] {S Sb : Finset κ}
    {y : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)}
    (hy : map (pairMap (diagonal fun j ↦ if j ∈ S then (1 : R) else 0)
      (diagonal fun j ↦ if j ∈ Sb then (1 : R) else 0)) y = y)
    {W W' Wb Wb' : Matrix κ' κ R} (hW : ∀ k, ∀ j ∈ S, W k j = W' k j)
    (hWb : ∀ k, ∀ j ∈ Sb, Wb k j = Wb' k j) :
    map (LinearMap.inr R (κ' ×ₗ Fin 2 → R) _ + LinearMap.inl R _ _ ∘ₗ pairMap W Wb) y =
      map (LinearMap.inr R (κ' ×ₗ Fin 2 → R) _ + LinearMap.inl R _ _ ∘ₗ pairMap W' Wb')
        y := by
  rw [← hy, ← AlgHom.comp_apply, ← AlgHom.comp_apply, map_comp_map, map_comp_map,
    LinearMap.add_comp, LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc,
    pairMap_comp_pairMap, pairMap_comp_pairMap, mul_diagonal_ite_congr hW,
    mul_diagonal_ite_congr hWb]

section FluctuationShift

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **The shift of the old generators by a field in the fluctuation generators** (NLM1's
`ψ^# ↦ ψ^# + W_k^#`): on the exterior algebra of `N × M`, with the fluctuation generators `N`
first (the order of `AbelianGauge.fieldGaussianIntegral`), the algebra map of
`(w, ψ) ↦ (w + f ψ, ψ)`. -/
def fluctuationShift (f : M →ₗ[R] N) : ExteriorAlgebra R (N × M) →ₐ[R] ExteriorAlgebra R (N × M) :=
  map (LinearMap.id + LinearMap.inl R N M ∘ₗ f ∘ₗ LinearMap.snd R N M)

/-- **On the old generators the shift is the substitution `ψ ↦ ψ + f ψ`.** -/
theorem fluctuationShift_map_inr (f : M →ₗ[R] N) (y : ExteriorAlgebra R M) :
    fluctuationShift f (map (LinearMap.inr R N M) y) =
      map (LinearMap.inr R N M + LinearMap.inl R N M ∘ₗ f) y := by
  rw [fluctuationShift, ← AlgHom.comp_apply, map_comp_map, LinearMap.add_comp, LinearMap.id_comp,
    LinearMap.comp_assoc, LinearMap.comp_assoc, LinearMap.snd_comp_inr, LinearMap.comp_id]

/-- **A substitution of the old generators extends to the product** by the identity on the
fluctuation generators: `map (id × f) ∘ map inr = map inr ∘ map f`. -/
theorem map_prodMap_id_map_inr (f : M →ₗ[R] M) (y : ExteriorAlgebra R M) :
    map (LinearMap.prodMap LinearMap.id f) (map (LinearMap.inr R N M) y) =
      map (LinearMap.inr R N M) (map f y) := by
  have h : LinearMap.prodMap (LinearMap.id : N →ₗ[R] N) f ∘ₗ LinearMap.inr R N M =
      LinearMap.inr R N M ∘ₗ f := LinearMap.ext fun x ↦ by simp
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, map_comp_map, map_comp_map, h]

end FluctuationShift

end ExteriorAlgebra
