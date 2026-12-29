/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockCyclic
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CutLocalization

/-!
# Reflection-symmetric transfer traces with matrices at the link cuts

On the block-cyclic generators of `k + 2` slabs (`pairBlocks`: an upper half-slab `(i, 0)` and a
lower half-slab `(i, 1)` for each slab `i`), replace the crossing exponential at the cut inside
the slab `i` (the link plane) by the **cut element** of a matrix,
`∑_{s,t} Lᵢ s t ᵗα_t β_s`, `α` the lower and `β` the upper crossing generators
(`berezin_cutMatrix_mul_cycle`), and keep the diagonal crossing weights `ω'` at the cuts between
the slabs (the site planes; the cut element of a diagonal matrix of subset products is the
crossing exponential, `sum_diagonal_smul_reverse_mul_eq_exp`). If the upper half-slab of the slab
`i` carries the adjoint of the block of the lower half-slab of the slab `i - 1` and the reflection
of its even insertion, and `Lᵢ = (ω^{1/2} Pᵢ Φᵢ ω^{1/2})ᵀ` for parity-preserving matrices `Φᵢ`,
`Pᵢ` the closing parity at one slab `i₀` (the antiperiodic seam) and `1` elsewhere, then

`∫ (∏ⱼ cutⱼ) ∏ⱼ Xⱼ = tr ∏ᵢ (𝔑̂_{i-1}⋆ Φᵢ 𝔑̂ᵢ)`

(`berezin_cutMatrix_pairBlocks_conjTranspose_mul`), `𝔑̂ = ω^{1/2} 𝔑 ω'^{1/2}` the weighted slab
fermion matrices. This is the Grassmann part of [LP1, eq:diag-mixed-trace]: the link-plane
crossings, together with their kernel insertions, form `Ins_c[ω^{1/2} Φ ω^{1/2}]`. For the
diagonal matrices `Φᵢ = fockWeight φᵢ` the cut elements are the crossing exponentials of
`berezin_exp_pairBlocks_conjTranspose_mul` (`sum_diagonal_smul_reverse_mul_eq_exp`).

## Main results

* `berezin_cutMatrix_mul_cycle_eq_trace_slabFermionMatrix`: the cycle with cut matrices as
  `tr ∏ⱼ (𝔑[Xⱼ] Tⱼᵀ Pⱼ)`.
* `commute_fockParity_of_even`: a parity-preserving matrix commutes with the closing parity.
* `exp_gaussianForm_blockMatrix_add_crossMatrix_eq`: the block-cyclic Gaussian in cut form.
* `berezin_cutMatrix_pairBlocks_conjTranspose_mul`: the transfer trace with link-cut matrices.
* `list_ofFn_prod_mul_mul_list_ofFn_prod_eq`: central insertions absorbed into the link cuts.
* `berezin_exp_pairBlocks_mul_cutInsertions`: the block-cyclic Gaussian with local kernel insertions
  read with the true crossing weights at the link cuts is `tr ∏ᵢ (𝔑̂⋆ (Φᵢ ⊗_{Λᵢ} diag φᵢ) 𝔑̂)`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §5.1 eq:slab-slice-determinant, §7.3 (proof of prop:diag-coordinate-insertions),
  eq:diag-mixed-trace.
-/

@[expose] public section

open Matrix

namespace ExteriorAlgebra

variable {R : Type*} [CommRing R] {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- **A parity-preserving matrix commutes with the closing parity** `diag((-1)^{|I|})`. -/
theorem commute_fockParity_of_even {Φ : Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) R}
    (hΦ : ∀ I I', Φ I I' ≠ 0 → Even (I.card + I'.card)) :
    Commute (fockParity : Matrix (Finset (κ ×ₗ Fin 2)) _ R) Φ := by
  ext I I'
  simp only [fockParity, diagonal_mul, mul_diagonal]
  by_cases h : Φ I I' = 0
  · rw [h, mul_zero, zero_mul]
  · have h' := Nat.even_add.1 (hΦ I I' h)
    rcases Nat.even_or_odd I.card with h1 | h1
    · rw [h1.neg_one_pow, (h'.1 h1).neg_one_pow, one_mul, mul_one]
    · rw [h1.neg_one_pow, (Nat.not_even_iff_odd.1 fun h2 ↦ (Nat.not_even_iff_odd.2 h1)
        (h'.2 h2)).neg_one_pow, neg_one_mul, mul_neg_one]

variable {N : ℕ}

/-- **The block-cyclic Gaussian in cut form**: `e^{G(M)} = (∏ⱼ cutⱼ) ∏ⱼ e^{G(Aⱼ)}`, the crossing
exponential of the cut `j` written as the cut element of the diagonal of the subset products of
its crossing weights (`sum_diagonal_smul_reverse_mul_eq_exp`): the input form of
`berezin_cutMatrix_mul_cycle` for the block-cyclic matrices of
`berezin_exp_blockMatrix_add_crossMatrix_mul`. -/
theorem exp_gaussianForm_blockMatrix_add_crossMatrix_eq [Algebra ℚ R]
    (A : Fin (N + 1) → Matrix κ κ R) (c : Fin (N + 1) → κ ×ₗ Fin 2 → R) :
    IsNilpotent.exp (gaussianForm (blockMatrix A + ∑ j, crossMatrix j (c j))) =
      (List.ofFn fun j ↦ ∑ s, ∑ t, (diagonal fun I ↦ ∏ m ∈ I, c j m) s t •
        (CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι R (blockEmb j (loGenerator m))).prod) *
          (s.sort.map fun m ↦
            ι R (blockEmb (finRotate (N + 1) j) (upGenerator m))).prod)).prod *
        (List.ofFn fun j ↦ map (blockEmb j) (IsNilpotent.exp (gaussianForm (A j)))).prod := by
  set Q := fun j ↦ map (blockEmb (R := R) (κ := κ) (N := N) j) (gaussianForm (A j))
  set C := fun j ↦ ∑ m, c j m • (ι R (blockEmb (R := R) j (loGenerator m)) *
    ι R (blockEmb (finRotate (N + 1) j) (upGenerator m)))
  have hA (j) : IsNilpotent (gaussianForm (A j)) :=
    isNilpotent_of_mem_exteriorPower (Pi.basisFun R (κ ×ₗ Fin 2)) two_ne_zero
      (gaussianForm_mem_exteriorPower (A j))
  have hQn (j) : IsNilpotent (Q j) := (hA j).map _
  have hQc (j) (y) : Commute (Q j) y :=
    ((Subalgebra.mem_center_iff.1 (mem_center_of_mem_exteriorPower_two
      (map_mem_exteriorPower _ (gaussianForm_mem_exteriorPower (A j))))) y).symm
  have hCn (j) : IsNilpotent (C j) := isNilpotent_sum_smul_ι_mul_ι _ _ _ _
  have hCc (j) (y) : Commute (C j) y := Commute.sum_left _ _ _ fun m _ ↦ Commute.smul_left
    (show Commute (ι R (blockEmb j (loGenerator m)) *
      ι R (blockEmb (finRotate (N + 1) j) (upGenerator m))) y from
        ((Subalgebra.mem_center_iff.1 (ι_mul_ι_mem_center _ _)) y).symm) _
  rw [gaussianForm_blockMatrix_add_crossMatrix]
  change IsNilpotent.exp (∑ j, Q j + ∑ j, C j) = _
  rw [add_comm (∑ j, Q j), IsNilpotent.exp_add_of_commute (Commute.sum_left _ _ _ fun j _ ↦ hCc j _)
      (Commute.isNilpotent_sum (fun j _ ↦ hCn j) fun i j _ _ ↦ hCc i _)
      (Commute.isNilpotent_sum (fun j _ ↦ hQn j) fun i j _ _ ↦ hQc i _),
    IsNilpotent.exp_sum_eq_prod_ofFn _ hCn fun i j ↦ hCc i _,
    IsNilpotent.exp_sum_eq_prod_ofFn _ hQn fun i j ↦ hQc i _]
  refine congrArg₂ (· * ·) (congrArg List.prod (congrArg List.ofFn (funext fun j ↦ ?_)))
    (congrArg List.prod (congrArg List.ofFn (funext fun j ↦ ?_)))
  · exact (sum_diagonal_smul_reverse_mul_eq_exp (c j) _ _).symm
  · exact (IsNilpotent.map_exp (hA j) _).symm

/-- **The Berezin integral on a cycle with matrices at the cuts, in slab fermion matrices**: for
cut matrices `Tⱼ` with entries only between subsets of equal parity and even block elements `Xⱼ`,
with the lower generators `α` and the upper generators `β` of the crossing modes,
`∫ (∏ⱼ ∑_{s,t} Tⱼ s t ᵗα_t β_s) X₀ ⋯ X_{N+1} = tr ∏ⱼ (𝔑[Xⱼ] Tⱼᵀ Pⱼ)`, `P` the closing parity at
the last cut: the cut-matrix form of `berezin_exp_blockMatrix_add_crossMatrix_mul`. -/
theorem berezin_cutMatrix_mul_cycle_eq_trace_slabFermionMatrix
    (X : Fin (N + 2) → ExteriorAlgebra R (κ ×ₗ Fin 2 → R))
    (hX : ∀ j, X j ∈ CliffordAlgebra.even (0 : QuadraticForm R (κ ×ₗ Fin 2 → R)))
    (T : Fin (N + 2) → Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) R)
    (hT : ∀ j s t, T j s t ≠ 0 → Even (t.card + s.card)) :
    berezin (Pi.basisFun R ((Fin (N + 2) ×ₗ κ) ×ₗ Fin 2))
        ((List.ofFn fun j ↦ ∑ s, ∑ t, T j s t • (CliffordAlgebra.reverse
            ((t.sort.map fun m ↦ ι R (blockEmb j (loGenerator m))).prod) *
          (s.sort.map fun m ↦ ι R (blockEmb (finRotate (N + 2) j) (upGenerator m))).prod)).prod *
          (List.ofFn fun j ↦ map (blockEmb j) (X j)).prod) =
      trace (List.ofFn fun j ↦ slabFermionMatrix (X j) * (T j)ᵀ *
        (if j = Fin.last (N + 1) then fockParity else 1)).prod := by
  refine (berezin_cutMatrix_mul_cycle_eq_trace X hX T hT (fun _ ↦ loGenerator)
    (fun _ ↦ upGenerator)).trans ?_
  refine congrArg trace (congrArg List.prod (congrArg List.ofFn (funext fun j ↦ ?_)))
  rw [Matrix.mul_assoc]
  congr 1
  ext a b
  simp only [transpose_apply, of_apply]
  split_ifs with h
  · rw [fockParity, mul_diagonal, transpose_apply]
    by_cases hb : T j b a = 0
    · rw [hb, mul_zero, zero_mul]
    · have h' := Nat.even_add.1 (hT j b a hb)
      rcases Nat.even_or_odd b.card with h1 | h1
      · rw [h1.neg_one_pow, one_pow, one_mul, mul_one]
      · have h2 : Odd a.card := Nat.not_even_iff_odd.1 fun h2 ↦ (Nat.not_even_iff_odd.2 h1)
          (h'.1 h2)
        rw [h1.neg_one_pow, h2.neg_one_pow, mul_comm]
  · rw [one_mul, mul_one, transpose_apply]

/-- **The reflection-symmetric transfer trace with matrices at the link cuts** ([LP1,
eq:diag-mixed-trace], its Grassmann part): on the block-cyclic generators of `k + 2` slabs, if
the upper half-slab of the slab `i` carries the adjoint of the block of the lower half-slab of
the slab `i - 1` and the reflection `Θ Y = reverse (pairConj Y)` of its even insertion, the cut
inside the slab `i` (the link plane) carries the cut element of `(ω^{1/2} Pᵢ Φᵢ ω^{1/2})ᵀ` for a
parity-preserving matrix `Φᵢ` (`Pᵢ` the closing parity at the seam `i₀`, `1` elsewhere), and the
cuts between the slabs carry the crossing weights `ω' ≥ 0` (any real link weights `ω`), then

`∫ (∏ⱼ cutⱼ) ∏ⱼ Xⱼ = tr ∏ᵢ (𝔑̂[e^{G(B_{i-1})} Y_{i-1}]⋆ Φᵢ 𝔑̂[e^{G(B_i)} Y_i])`,

`𝔑̂ = ω^{1/2} 𝔑 ω'^{1/2}` (`weightedSlabFermionMatrix`). The seam cancels the closing parity,
since the slab fermion matrices of even elements and the matrices `Φᵢ` conserve parity. -/
theorem berezin_cutMatrix_pairBlocks_conjTranspose_mul {k : ℕ} (B : Fin (k + 2) → Matrix κ κ ℂ)
    (Y : Fin (k + 2) → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ))
    (hY : ∀ i, Y i ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)))
    {ω ω' : κ ×ₗ Fin 2 → ℝ} (hω' : ∀ m, 0 ≤ ω' m)
    (Φ : Fin (k + 2) → Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) ℂ)
    (hΦ : ∀ i I I', Φ i I I' ≠ 0 → Even (I.card + I'.card)) (i₀ : Fin (k + 2)) :
    berezin (Pi.basisFun ℂ ((Fin (2 * k + 2 + 2) ×ₗ κ) ×ₗ Fin 2))
        ((List.ofFn fun j ↦ ∑ s, ∑ t, pairBlocks
            (fun i ↦ (fockWeight (fun m ↦ (√(ω m) : ℂ)) *
              ((if i = i₀ then fockParity else 1) * Φ i) * fockWeight (fun m ↦ (√(ω m) : ℂ)))ᵀ)
            (fun _ ↦ fockWeight (fun m ↦ (ω' m : ℂ))) j s t •
          (CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι ℂ (blockEmb j (loGenerator m))).prod) *
            (s.sort.map fun m ↦
              ι ℂ (blockEmb (finRotate (2 * k + 2 + 2) j) (upGenerator m))).prod)).prod *
          (List.ofFn fun j ↦ map (blockEmb j) (pairBlocks
            (fun i ↦ IsNilpotent.exp (gaussianForm (B ((finRotate (k + 2)).symm i))ᴴ) *
              CliffordAlgebra.reverse (mapSemilinear pairConj (Y ((finRotate (k + 2)).symm i))))
            (fun i ↦ IsNilpotent.exp (gaussianForm (B i)) * Y i) j)).prod) =
      trace (List.ofFn fun i ↦ (weightedSlabFermionMatrix ω ω'
          (IsNilpotent.exp (gaussianForm (B ((finRotate (k + 2)).symm i))) *
            Y ((finRotate (k + 2)).symm i)))ᴴ *
        Φ i * weightedSlabFermionMatrix ω ω'
          (IsNilpotent.exp (gaussianForm (B i)) * Y i)).prod := by
  classical
  set P : Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) ℂ := fockParity
  set W' := fockWeight (fun m ↦ (ω' m : ℂ))
  set S := fockWeight (fun m ↦ (√(ω m) : ℂ))
  set S' := fockWeight (fun m ↦ (√(ω' m) : ℂ))
  set r := (finRotate (k + 2)).symm
  set H := fun i ↦ slabFermionMatrix (IsNilpotent.exp (gaussianForm (B i)) * Y i)
  have hHe (i) : IsNilpotent.exp (gaussianForm (B i)) * Y i ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)) :=
    Subalgebra.mul_mem _ (exp_gaussianForm_mem_even _) (hY i)
  have hYu (i) : IsNilpotent.exp (gaussianForm (B (r i))ᴴ) *
      CliffordAlgebra.reverse (mapSemilinear pairConj (Y (r i))) ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)) := by
    refine Subalgebra.mul_mem _ (exp_gaussianForm_mem_even _) ?_
    have h := mapSemilinear_mem_even pairConj (hY (r i))
    rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at h ⊢
    exact (CliffordAlgebra.reverse_mem_evenOdd_iff _).2 h
  have hPH (i) : Commute P (H i) := commute_fockParity_slabFermionMatrix (hHe i)
  have hPHs (i) : Commute P (H i)ᴴ := by
    have h := congrArg conjTranspose (hPH i).eq
    simp only [conjTranspose_mul, P, conjTranspose_fockParity] at h
    exact h.symm
  have hPW (c : κ ×ₗ Fin 2 → ℂ) : Commute P (fockWeight c) := commute_fockParity_fockWeight c
  have hPΦ (i) : Commute P (Φ i) := commute_fockParity_of_even (hΦ i)
  -- the cut matrices
  have hT : ∀ j s t, pairBlocks
      (fun i ↦ (S * ((if i = i₀ then P else 1) * Φ i) * S)ᵀ) (fun _ ↦ W') j s t ≠ 0 →
      Even (t.card + s.card) := by
    intro j s t h
    obtain ⟨⟨i, b⟩, rfl⟩ := (pairIndex k).surjective j
    obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · rw [pairBlocks_zero, transpose_apply] at h
      refine hΦ i t s fun h0 ↦ h ?_
      simp only [S, fockWeight, mul_diagonal, diagonal_mul]
      split_ifs
      · simp only [P, fockParity, diagonal_mul, h0, mul_zero, zero_mul]
      · simp only [Matrix.one_mul, h0, mul_zero, zero_mul]
    · rw [pairBlocks_one] at h
      by_cases hst : s = t
      · subst hst
        exact ⟨s.card, rfl⟩
      · exact absurd (by simp only [W', fockWeight]; exact diagonal_apply_ne _ hst) h
  refine (berezin_cutMatrix_mul_cycle_eq_trace_slabFermionMatrix (N := 2 * k + 2) _
    (pairBlocks_mem (S := (CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)) :
      Set (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)))) hYu hHe) _ hT).trans ?_
  rw [list_ofFn_prod_pairIndex]
  have h0 (i : Fin (k + 2)) : pairIndex k (i, 0) ≠ Fin.last (2 * k + 2 + 1) := by
    rw [← pairIndex_last, Ne, (pairIndex k).injective.eq_iff, Prod.mk.injEq]
    simp
  have h1 (i : Fin (k + 2)) : pairIndex k (i, 1) = Fin.last (2 * k + 2 + 1) ↔
      i = Fin.last (k + 1) := by
    rw [← pairIndex_last, (pairIndex k).injective.eq_iff, Prod.mk.injEq]
    simp
  set Tm := fun i ↦ (H (r i))ᴴ * (S * Φ i * S) * H i
  have hPT (i) : Commute P (Tm i * W') :=
    (((hPHs _).mul_right (((hPW _).mul_right (hPΦ i)).mul_right (hPW _))).mul_right
      (hPH i)).mul_right (hPW _)
  have hpow (b : Prop) [Decidable b] : (if b then P else 1) = P ^ (if b then 1 else 0) := by
    split_ifs <;> simp
  have hW't : W'ᵀ = W' := transpose_fockWeight _
  have hfac (i : Fin (k + 2)) : (H (r i))ᴴ * (S * ((if i = i₀ then P else 1) * Φ i) * S)ᵀᵀ *
      (H i * W'ᵀ * if i = Fin.last (k + 1) then P else 1) =
      P ^ ((if i = i₀ then 1 else 0) + (if i = Fin.last (k + 1) then 1 else 0)) *
        (Tm i * W') := by
    rw [transpose_transpose, hW't, hpow, hpow, pow_add]
    set a := if i = i₀ then 1 else 0
    set b := if i = Fin.last (k + 1) then 1 else 0
    have hSa : Commute S (P ^ a) := ((hPW _).pow_left a).symm
    have hHra : Commute (H (r i))ᴴ (P ^ a) := ((hPHs _).pow_left a).symm
    have hb : Commute (Tm i * W') (P ^ b) := ((hPT i).pow_left b).symm
    calc (H (r i))ᴴ * (S * (P ^ a * Φ i) * S) * (H i * W' * P ^ b)
        = (H (r i))ᴴ * (S * (P ^ a * Φ i) * S) * (H i * W') * P ^ b := by
          simp only [Matrix.mul_assoc]
      _ = P ^ a * (Tm i * W') * P ^ b := by
          simp only [Tm, Matrix.mul_assoc]
          rw [hSa.left_comm, hHra.left_comm]
      _ = _ := by
          rw [Matrix.mul_assoc (P ^ a) (Tm i * W') (P ^ b), hb.eq]
          exact (Matrix.mul_assoc _ _ _).symm
  have h2 : ∑ i : Fin (k + 2), ((if i = i₀ then 1 else 0) +
      (if i = Fin.last (k + 1) then 1 else 0)) = 2 := by
    simp [Finset.sum_add_distrib]
  calc _ = trace (List.ofFn fun i ↦ P ^ ((if i = i₀ then 1 else 0) +
          (if i = Fin.last (k + 1) then 1 else 0)) * (Tm i * W')).prod := by
        refine congrArg trace (congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_)))
        rw [← hfac i]
        simp only [pairBlocks_zero, pairBlocks_one, h0, ↓reduceIte, Matrix.mul_one,
          slabFermionMatrix_exp_gaussianForm_conjTranspose_mul, h1]
        rfl
    _ = trace (List.ofFn fun i ↦ Tm i * W').prod := by
        rw [List.prod_ofFn_pow_mul _ _ hPT, h2, pow_two, fockParity_mul_self, Matrix.one_mul]
    _ = trace (List.ofFn fun i ↦ S' * Tm i * S').prod := by
        rw [trace_list_ofFn_prod_mul_mul, fockWeight_sqrt_mul_self hω']
    _ = _ := by
        refine congrArg trace (congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_)))
        simp only [Tm, H, S, S', r, weightedSlabFermionMatrix, conjTranspose_mul,
          conjTranspose_fockWeight_ofReal, Matrix.mul_assoc]


omit [Fintype κ] in
/-- The seam twist of the inserted matrices is the diagonal of the seam signs:
`(if b then P else 1) = diag(∏_{m ∈ I} (if b then -1 else 1))`. -/
theorem ite_fockParity_eq_diagonal (b : Prop) [Decidable b] :
    (if b then fockParity else 1 : Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) R) =
      diagonal fun I ↦ ∏ _m ∈ I, (if b then -1 else 1 : R) := by
  split_ifs
  · simp [fockParity]
  · simp

/-- `f (pairBlocks u l j) = pairBlocks (f ∘ u) (f ∘ l) j`. -/
theorem apply_pairBlocks {k : ℕ} {X X' : Type*} (f : X → X') (u l : Fin (k + 2) → X)
    (j : Fin (2 * k + 2 + 2)) :
    f (pairBlocks u l j) = pairBlocks (fun i ↦ f (u i)) (fun i ↦ f (l i)) j := by
  obtain ⟨⟨i, b⟩, rfl⟩ := (pairIndex k).surjective j
  obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  · simp only [pairBlocks_zero]
  · simp only [pairBlocks_one]

/-- **Absorbing central insertions into the link cuts**: for central cut factors `fⱼ` and central
insertions `gᵢ` with `gᵢ f_{(i, 0)} = Cᵢ`,
`(∏ⱼ fⱼ) x (∏ᵢ gᵢ) = (∏ⱼ pairBlocks C f_{(·, 1)} j) x`. -/
theorem list_ofFn_prod_mul_mul_list_ofFn_prod_eq {M : Type*} [Monoid M] {k : ℕ}
    (f : Fin (2 * k + 2 + 2) → M) (g C : Fin (k + 2) → M) (x : M)
    (hf : ∀ j y, Commute (f j) y) (hg : ∀ i y, Commute (g i) y)
    (hC : ∀ i, g i * f (pairIndex k (i, 0)) = C i) :
    (List.ofFn f).prod * x * (List.ofFn g).prod =
      (List.ofFn fun j ↦ pairBlocks C (fun i ↦ f (pairIndex k (i, 1))) j).prod * x := by
  have hG : Commute (List.ofFn g).prod x :=
    Commute.list_prod_left _ _ fun z hz ↦ by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hz
      exact hg i x
  rw [mul_assoc, ← hG.eq, ← mul_assoc, list_ofFn_prod_pairIndex f,
    List.prod_ofFn_mul_prod_ofFn_of_commute _ _ fun i y ↦ (hf _ y).mul_left (hf _ y),
    list_ofFn_prod_pairIndex (fun j ↦ pairBlocks C (fun i ↦ f (pairIndex k (i, 1))) j)]
  refine congrArg (· * x) (congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_)))
  rw [pairBlocks_zero, pairBlocks_one, ← hC, ← (hg i _).eq, mul_assoc]

/-- **The transfer trace with local kernel insertions at the link cuts** ([LP1, proof of
prop:diag-coordinate-insertions], the Grassmann part of eq:diag-mixed-trace): on the block-cyclic
Gaussian of `k + 2` slabs (blocks `B_{i-1}ᴴ`, `B_i`; link-plane crossing weights
`±ωₘ φᵢₘ` with the seam sign at `i₀`; site-plane weights `ω' ≥ 0`), insert at the link cut of
each slab `i` a kernel on the local modes `Λᵢ`, read with the true crossing weights: the cut
element of `(ω^{1/2} Pᵢ Φᵢ ω^{1/2})ᵀ`, `Φᵢ` supported on the subsets of `Λᵢ` and parity
preserving, times the factor `e^{S^×(Λᵢ)}` removing the crossing weights on `Λᵢ`. Then

`∫ e^{G(M)} ∏ᵢ Insᵢ = tr ∏ᵢ (𝔑̂_{i-1}⋆ (Φᵢ ⊗_{Λᵢ} diag(∏_{m ∉ Λᵢ} φᵢₘ)) 𝔑̂ᵢ)`,

the localized matrices `fockTensor` with the reordering sign. An empty `Λᵢ` with `Φᵢ = 1` on `∅`
is no insertion. -/
theorem berezin_exp_pairBlocks_mul_cutInsertions {k : ℕ} (B : Fin (k + 2) → Matrix κ κ ℂ)
    {ω ω' : κ ×ₗ Fin 2 → ℝ} (hω : ∀ m, 0 ≤ ω m) (hω' : ∀ m, 0 ≤ ω' m)
    (φ : Fin (k + 2) → κ ×ₗ Fin 2 → ℂ) (i₀ : Fin (k + 2))
    (Λ : Fin (k + 2) → Finset (κ ×ₗ Fin 2))
    (Φ : Fin (k + 2) → Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) ℂ)
    (hΦ : ∀ i s t, Φ i s t ≠ 0 → s ⊆ Λ i ∧ t ⊆ Λ i ∧ Even (t.card + s.card)) :
    berezin (Pi.basisFun ℂ ((Fin (2 * k + 2 + 2) ×ₗ κ) ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm
            (blockMatrix (pairBlocks (fun i ↦ (B ((finRotate (k + 2)).symm i))ᴴ) B) +
              ∑ j, crossMatrix j (pairBlocks
                (fun i m ↦ (if i = i₀ then -1 else 1) * (ω m : ℂ) * φ i m)
                (fun _ m ↦ (ω' m : ℂ)) j))) *
          (List.ofFn fun i ↦ (∑ s, ∑ t, (fockWeight (fun m ↦ (√(ω m) : ℂ)) *
              ((if i = i₀ then fockParity else 1) * Φ i) *
                fockWeight (fun m ↦ (√(ω m) : ℂ)))ᵀ s t •
              (CliffordAlgebra.reverse ((t.sort.map fun m ↦
                ι ℂ (blockEmb (pairIndex k (i, 0)) (loGenerator m))).prod) *
                (s.sort.map fun m ↦ ι ℂ (blockEmb (finRotate (2 * k + 2 + 2) (pairIndex k (i, 0)))
                  (upGenerator m))).prod)) *
            IsNilpotent.exp (-∑ m ∈ Λ i, ((if i = i₀ then -1 else 1) * (ω m : ℂ) * φ i m) •
              (ι ℂ (blockEmb (pairIndex k (i, 0)) (loGenerator m)) *
                ι ℂ (blockEmb (finRotate (2 * k + 2 + 2) (pairIndex k (i, 0)))
                  (upGenerator m))))).prod) =
      trace (List.ofFn fun i ↦ (weightedHalfSlabMatrix ω ω' (B ((finRotate (k + 2)).symm i)))ᴴ *
        fockTensor (Λ i) (Φ i) (diagonal fun I ↦ ∏ m ∈ I, if m ∈ Λ i then 0 else φ i m) *
          weightedHalfSlabMatrix ω ω' (B i)).prod := by
  classical
  -- the cut element of a matrix at the cut `j`
  set cut := fun (j : Fin (2 * k + 2 + 2))
      (T : Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) ℂ) ↦
    ∑ s, ∑ t, T s t • (CliffordAlgebra.reverse ((t.sort.map fun m ↦
      ι ℂ (blockEmb (R := ℂ) j (loGenerator m))).prod) *
      (s.sort.map fun m ↦
        ι ℂ (blockEmb (R := ℂ) (finRotate (2 * k + 2 + 2) j) (upGenerator m))).prod)
  set σ := fun (i : Fin (k + 2)) (_ : κ ×ₗ Fin 2) ↦ (if i = i₀ then -1 else 1 : ℂ)
  set Φ' := fun i ↦ fockTensor (Λ i) (Φ i) (diagonal fun I ↦ ∏ m ∈ I, if m ∈ Λ i then 0 else φ i m)
  set L := fun i ↦ (fockWeight (fun m ↦ (√(ω m) : ℂ)) * ((if i = i₀ then fockParity else 1) *
    Φ' i) * fockWeight (fun m ↦ (√(ω m) : ℂ)))ᵀ
  have hΦe (i) : ∀ s t, Φ i s t ≠ 0 → Even (t.card + s.card) := fun s t h ↦ (hΦ i s t h).2.2
  have hΦ' (i) : ∀ I I', Φ' i I I' ≠ 0 → Even (I.card + I'.card) := by
    intro I I' h
    have h' := even_of_fockTensor_ne_zero (Λ i) (hΦe i) (fun s t h ↦ ?_) h
    · rwa [add_comm]
    · by_cases hst : s = t
      · subst hst
        exact ⟨s.card, rfl⟩
      · exact absurd (diagonal_apply_ne _ hst) h
  -- each insertion times the crossing exponential of its cut is the localized cut element
  have hloc (i : Fin (k + 2)) :
      cut (pairIndex k (i, 0)) (fockWeight (fun m ↦ (√(ω m) : ℂ)) *
          ((if i = i₀ then fockParity else 1) * Φ i) * fockWeight (fun m ↦ (√(ω m) : ℂ)))ᵀ *
        (IsNilpotent.exp (-∑ m ∈ Λ i, ((if i = i₀ then -1 else 1) * (ω m : ℂ) * φ i m) •
          (ι ℂ (blockEmb (pairIndex k (i, 0)) (loGenerator m)) *
            ι ℂ (blockEmb (finRotate (2 * k + 2 + 2) (pairIndex k (i, 0))) (upGenerator m)))) *
        cut (pairIndex k (i, 0)) (diagonal fun I ↦ ∏ m ∈ I,
          (if i = i₀ then -1 else 1) * (ω m : ℂ) * φ i m)) = cut (pairIndex k (i, 0)) (L i) := by
    simp only [cut]
    rw [sum_diagonal_smul_reverse_mul_eq_exp, ite_fockParity_eq_diagonal]
    simp only [L, Φ', ite_fockParity_eq_diagonal]
    exact cutElement_mul_exp_neg_mul_exp_eq (Λ i) (hΦ i) (fun m ↦ (√(ω m) : ℂ)) (σ i) (φ i)
      (fun m ↦ by simp only [σ, ← Complex.ofReal_mul, Real.mul_self_sqrt (hω m)]; ring) _ _
  have hdiag (c : κ ×ₗ Fin 2 → ℂ) :
      ∀ s t, (diagonal fun I ↦ ∏ m ∈ I, c m) s t ≠ 0 → Even (t.card + s.card) := by
    intro s t h
    by_cases hst : s = t
    · subst hst
      exact ⟨s.card, rfl⟩
    · exact absurd (diagonal_apply_ne _ hst) h
  have hLe (i : Fin (k + 2)) : ∀ s t, (fockWeight (fun m ↦ (√(ω m) : ℂ)) *
      ((if i = i₀ then fockParity else 1) * Φ i) * fockWeight (fun m ↦ (√(ω m) : ℂ)))ᵀ s t ≠ 0 →
      Even (t.card + s.card) := by
    intro s t h
    rw [ite_fockParity_eq_diagonal] at h
    simp only [fockWeight, transpose_apply, mul_diagonal, diagonal_mul] at h
    rw [add_comm]
    exact hΦe i t s fun h0 ↦ h (by rw [h0]; ring)
  have hP := berezin_cutMatrix_pairBlocks_conjTranspose_mul (ω := ω) B (fun _ ↦ 1)
    (fun _ ↦ Subalgebra.one_mem _) hω' Φ' hΦ' i₀
  refine Eq.trans ?_ (hP.trans ?_)
  · refine congrArg _ ?_
    rw [exp_gaussianForm_blockMatrix_add_crossMatrix_eq]
    refine Eq.trans (list_ofFn_prod_mul_mul_list_ofFn_prod_eq _ _
      (fun i ↦ cut (pairIndex k (i, 0)) (L i)) _ (fun j y ↦ commute_cutElement (hdiag _) _ _ y)
      (fun i y ↦ (commute_cutElement (hLe i) _ _ y).mul_left (IsNilpotent.commute_exp_left
        (commute_sum_smul_ι_mul_ι _ _ _ _ y).neg_left)) (fun i ↦ ?_)) ?_
    · rw [mul_assoc]
      simp only [pairBlocks_zero]
      exact hloc i
    · refine congrArg₂ (· * ·) (congrArg List.prod (congrArg List.ofFn (funext fun j ↦ ?_)))
        (congrArg List.prod (congrArg List.ofFn (funext fun j ↦ ?_)))
      · obtain ⟨⟨i, b⟩, rfl⟩ := (pairIndex k).surjective j
        obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
        · simp only [pairBlocks_zero]
          rfl
        · simp only [pairBlocks_one]
          rfl
      · obtain ⟨⟨i, b⟩, rfl⟩ := (pairIndex k).surjective j
        obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
        · simp only [pairBlocks_zero, map_one, CliffordAlgebra.reverse.map_one, mul_one]
        · simp only [pairBlocks_one, mul_one]
  · simp only [mul_one]
    rfl

end ExteriorAlgebra
