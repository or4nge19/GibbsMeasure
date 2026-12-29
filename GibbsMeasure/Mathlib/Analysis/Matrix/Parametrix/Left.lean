/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Polymer

/-!
# Left random-walk expansions

A left parametrix `(∑ P) A = 1 - ∑ T` (`Matrix.sum_mul_eq_one_sub`: `P i = h i G i h i`,
`T i = h i G i ⁅A, h i⁆`) gives the **left walk expansion**

  `A⁻¹ = ∑_ω T ωₙ ⋯ T ω₁ P ω₀`  (`Parametrix.walkProdLeft`),

absolutely convergent with `‖A⁻¹‖_w ≤ C / (1 - q)` when `‖∑ |P|‖_w ≤ C` and `‖∑ |T|‖_w ≤ q < 1`
in the row norm of a positive submultiplicative weight
(`Matrix.isUnit_and_hasSum_walkProdLeft_of_weightedRowNorm`). Over a commutative ring it is the
transpose of the right expansion of `Aᵀ` (`Parametrix.transpose_walkProd_transpose`), whose
column norms are the row norms here.

Over any normed ring the left walks of length `n` are dominated entrywise by `(∑ |T|)ⁿ (∑ |P|)`
(`Matrix.sum_norm_walkProdLeft_apply_le`), so their shells have row norm at most `qⁿ C`
(`Matrix.weightedRowNorm_sum_map_norm_walkProdLeft_le`), and the **left polymer kernels**
`S'(Z) = ∑_{supp ω = Z} T ωₙ ⋯ T ω₁ P ω₀` (`Matrix.polymerKernelLeft`, a polymer part
`Parametrix.polymerPart`) add up to the left expansion (`Matrix.sum_polymerKernelLeft`), decay in
the number of cubes (`Matrix.weightedRowNorm_polymerKernelLeft_le`), give the weakened left family
(`Matrix.weightedRowNorm_weakenedSum_polymerKernelLeft_le`), only read the factors of the corners
in `Z` (`Matrix.polymerKernelLeft_congr`), and have their nonzero rows in a nonzero row of some
factor (`Matrix.exists_mem_apply_ne_zero_of_prod_mul_apply_ne_zero`).

## References

* J. Dimock, *The renormalization group according to Balaban I. Small fields*, arXiv:1108.1335,
  §2.4.
* FBM1: *Chamber fermion locality and local integration*, §4.1 (the left parametrix `S'_{y,ω}`).
-/

@[expose] public section

open Finset
open scoped NNReal Matrix

namespace Parametrix

variable {ι 𝒜 : Type*}

/-- The term `T ωₙ * ⋯ * T ω₁ * P ω₀` of a walk `ω = (ω₀, …, ωₙ)` in a left parametrix
expansion. -/
def walkProdLeft [Monoid 𝒜] (P T : ι → 𝒜) {n : ℕ} (ω : Fin (n + 1) → ι) : 𝒜 :=
  (List.ofFn fun k : Fin n ↦ T (ω k.succ)).reverse.prod * P (ω 0)

@[simp]
theorem walkProdLeft_zero [Monoid 𝒜] (P T : ι → 𝒜) (ω : Fin 1 → ι) :
    walkProdLeft P T ω = P (ω 0) := by
  simp [walkProdLeft]

theorem walkProdLeft_cons [Monoid 𝒜] (P T : ι → 𝒜) {n : ℕ} (i : ι) (ω : Fin (n + 1) → ι) :
    walkProdLeft P T (Fin.cons i ω : Fin (n + 2) → ι) = walkProdLeft T T ω * P i := by
  simp only [walkProdLeft, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ, List.reverse_cons,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc]

/-- **A left walk term only reads its factors along the walk.** -/
theorem walkProdLeft_congr [Monoid 𝒜] {P T P' T' : ι → 𝒜} {n : ℕ} {ω : Fin (n + 1) → ι}
    (h : ∀ i, P (ω i) = P' (ω i) ∧ T (ω i) = T' (ω i)) :
    walkProdLeft P T ω = walkProdLeft P' T' ω := by
  unfold walkProdLeft
  rw [(h 0).1, List.ofFn_inj.2 (funext fun k ↦ (h k.succ).2)]

/-- **The left walk terms are the transposes of the right walk terms of the transposes.** -/
theorem transpose_walkProd_transpose {X R : Type*} [Fintype X] [DecidableEq X] [CommSemiring R]
    (P T : ι → Matrix X X R) {n : ℕ} (ω : Fin (n + 1) → ι) :
    (walkProd (fun i ↦ (P i)ᵀ) (fun i ↦ (T i)ᵀ) ω)ᵀ = walkProdLeft P T ω := by
  rw [walkProd, Matrix.transpose_mul, Matrix.transpose_list_prod, Matrix.transpose_transpose,
    walkProdLeft, List.map_ofFn]
  congr 3

end Parametrix

namespace Matrix

open Parametrix

section Shell

variable {ι κ X Y R : Type*}

/-- The rows of a product with a list of factors on the left: a nonzero row `a` of
`(M₁ ⋯ Mₖ) * A` is a nonzero row of `A` or of some `Mᵢ`. -/
theorem exists_mem_apply_ne_zero_of_prod_mul_apply_ne_zero [Fintype X] [Semiring R]
    {A : Matrix X Y R} {l : List (Matrix X X R)} [DecidableEq X] {a : X} {b : Y}
    (h : (l.prod * A) a b ≠ 0) : (∃ d, A a d ≠ 0) ∨ ∃ M ∈ l, ∃ d, M a d ≠ 0 := by
  cases l with
  | nil =>
    rw [List.prod_nil, Matrix.one_mul] at h
    exact Or.inl ⟨b, h⟩
  | cons M l =>
    rw [List.prod_cons, Matrix.mul_assoc, Matrix.mul_apply] at h
    obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact Or.inr ⟨M, List.mem_cons_self, e, left_ne_zero_of_mul he⟩

variable [Fintype ι] [Fintype X] [DecidableEq X] [NormedRing R]

/-- **The left walks of length `n` are dominated entrywise** by `(∑ |T|)ⁿ (∑ |P|)`. -/
theorem sum_norm_walkProdLeft_apply_le (P T : ι → Matrix X X R) (n : ℕ) (x y : X) :
    ∑ ω : Fin (n + 1) → ι, ‖walkProdLeft P T ω x y‖ ≤
      ((∑ i, (T i).map (‖·‖)) ^ n * ∑ i, (P i).map (‖·‖)) x y := by
  induction n generalizing P x y with
  | zero =>
    refine le_of_eq ?_
    rw [pow_zero, Matrix.one_mul, Matrix.sum_apply]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun ω ↦ by simp
  | succ n ih =>
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ ↦ ι)
      (fun p ↦ ‖walkProdLeft P T (Fin.cons p.1 p.2 : Fin (n + 2) → ι) x y‖) _ fun _ ↦ rfl,
      Fintype.sum_prod_type]
    simp_rw [walkProdLeft_cons]
    calc ∑ i, ∑ ω : Fin (n + 1) → ι, ‖(walkProdLeft T T ω * P i) x y‖
        ≤ ∑ i, ∑ ω : Fin (n + 1) → ι, ∑ z, ‖walkProdLeft T T ω x z‖ * ‖P i z y‖ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun ω _ ↦ by
            rw [Matrix.mul_apply]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ ↦ norm_mul_le _ _)
      _ = ∑ i, ∑ z, (∑ ω : Fin (n + 1) → ι, ‖walkProdLeft T T ω x z‖) * ‖P i z y‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ i, ∑ z, ((∑ i, (T i).map (‖·‖)) ^ n * ∑ i, (T i).map (‖·‖)) x z * ‖P i z y‖ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun z _ ↦
            mul_le_mul_of_nonneg_right (ih T x z) (norm_nonneg _)
      _ = ((∑ i, (T i).map (‖·‖)) ^ (n + 1) * ∑ i, (P i).map (‖·‖)) x y := by
          rw [pow_succ]
          conv_rhs => rw [Matrix.mul_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Matrix.sum_apply]
          exact (Finset.mul_sum _ _ _).symm

/-- **The left walks of length `n` contribute at most `qⁿ C`** in a weighted row norm:
`‖∑_{|ω| = n} |T ωₙ ⋯ T ω₁ P ω₀|‖_w ≤ ‖∑ |T|‖_wⁿ ‖∑ |P|‖_w`. -/
theorem weightedRowNorm_sum_map_norm_walkProdLeft_le {w : X → X → ℝ≥0}
    (hw : ∀ x y z, w x z ≤ w x y * w y z) (P T : ι → Matrix X X R) (n : ℕ) :
    weightedRowNorm w (∑ ω : Fin (n + 1) → ι, (walkProdLeft P T ω).map (‖·‖)) ≤
      weightedRowNorm w (∑ i, (T i).map (‖·‖)) ^ n * weightedRowNorm w (∑ i, (P i).map (‖·‖)) :=
  (weightedRowNorm_mono (fun _ _ ↦ le_rfl) fun x y ↦ by
    rw [nnnorm_sum_map_norm_apply, ← NNReal.coe_le_coe, NNReal.coe_sum]
    exact (sum_norm_walkProdLeft_apply_le P T n x y).trans (Real.le_norm_self _)).trans
    (weightedRowNorm_pow_mul_le hw _ _ n)

/-- The shells of a left walk expansion are geometric. -/
theorem weightedRowNorm_sum_map_norm_walkProdLeft_le_mul_pow {w : X → X → ℝ≥0} {C q : ℝ≥0}
    (hw : ∀ x y z, w x z ≤ w x y * w y z) (P T : ι → Matrix X X R)
    (hP : weightedRowNorm w (∑ i, (P i).map (‖·‖)) ≤ C)
    (hT : weightedRowNorm w (∑ i, (T i).map (‖·‖)) ≤ q) (k : ℕ) :
    weightedRowNorm w (∑ c : Fin (k + 1) → ι, (walkProdLeft P T c).map (‖·‖)) ≤ C * q ^ k :=
  (weightedRowNorm_sum_map_norm_walkProdLeft_le hw P T k).trans (by
    rw [mul_comm C]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le hT k) hP)

end Shell

section Polymer

variable {ι κ X R : Type*} [Fintype ι] [Fintype X] [DecidableEq X] [DecidableEq κ]
  [NormedRing R] [NormedSpace ℝ R] [CompleteSpace R] {w : X → X → ℝ≥0} {C q : ℝ≥0}

/-- **The left polymer kernel** `S'(Z) = ∑_{supp ω = Z} T ωₙ ⋯ T ω₁ P ω₀` of a left walk
expansion: the left walks whose support is the set of cubes `Z`. -/
noncomputable def polymerKernelLeft (supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ)
    (P T : ι → Matrix X X R) (Z : Finset κ) : Matrix X X R :=
  polymerPart supp (fun ω ↦ walkProdLeft P T ω.2) Z

/-- **The left polymer kernels add up to the left walk expansion**:
`∑_Z S'(Z) = ∑_ω T ωₙ ⋯ T ω₁ P ω₀`. -/
theorem sum_polymerKernelLeft [Fintype κ] (hw0 : ∀ x y, w x y ≠ 0)
    (hw : ∀ x y z, w x z ≤ w x y * w y z) (supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ)
    (P T : ι → Matrix X X R) (hP : weightedRowNorm w (∑ i, (P i).map (‖·‖)) ≤ C)
    (hT : weightedRowNorm w (∑ i, (T i).map (‖·‖)) ≤ q) (hq : q < 1) :
    ∑ Z, polymerKernelLeft supp P T Z =
      ∑' ω : (k : ℕ) × (Fin (k + 1) → ι), walkProdLeft P T ω.2 :=
  sum_polymerPart (γ := fun k ↦ Fin (k + 1) → ι) (G := fun ω ↦ walkProdLeft P T ω.2) hw0
    (weightedRowNorm_sum_map_norm_walkProdLeft_le_mul_pow hw P T hP hT) hq supp

/-- **Polymer decay of the left polymer kernels**: if every walk of length `k` is supported on at
most `K (k + 1)` cubes and `p ≥ 1` with `p^K q < 1`, then
`‖S'(Z)‖_w ≤ p^K C / ((1 - p^K q) p^{#Z})`. -/
theorem weightedRowNorm_polymerKernelLeft_le (hw0 : ∀ x y, w x y ≠ 0)
    (hw : ∀ x y z, w x z ≤ w x y * w y z) {supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ}
    {K : ℕ} (hsupp : ∀ ω, #(supp ω) ≤ K * (ω.1 + 1)) (P T : ι → Matrix X X R)
    (hP : weightedRowNorm w (∑ i, (P i).map (‖·‖)) ≤ C)
    (hT : weightedRowNorm w (∑ i, (T i).map (‖·‖)) ≤ q) {p : ℝ≥0} (hp : 1 ≤ p)
    (hpq : p ^ K * q < 1) (Z : Finset κ) :
    weightedRowNorm w (polymerKernelLeft supp P T Z) ≤
      p ^ K * (C / (1 - p ^ K * q)) / p ^ #Z :=
  weightedRowNorm_polymerPart_le (γ := fun k ↦ Fin (k + 1) → ι)
    (G := fun ω ↦ walkProdLeft P T ω.2) hw0
    (weightedRowNorm_sum_map_norm_walkProdLeft_le_mul_pow hw P T hP hT) hsupp hp hpq Z

/-- **The weakened left polymer kernels**: if every walk of length `k` is supported on at most
`K (k + 1)` cubes, `‖s c‖ ≤ r` with `r ≥ 1` and `r^K q < 1`, then
`‖∑_Z s^Z S'(Z)‖_w ≤ r^K C / (1 - r^K q)`. -/
theorem weightedRowNorm_weakenedSum_polymerKernelLeft_le [Fintype κ] {𝕜 : Type*}
    [NormedField 𝕜] [NormedSpace 𝕜 R] (hw0 : ∀ x y, w x y ≠ 0)
    (hw : ∀ x y z, w x z ≤ w x y * w y z) {supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ}
    {K : ℕ} (hsupp : ∀ ω, #(supp ω) ≤ K * (ω.1 + 1)) (P T : ι → Matrix X X R)
    (hP : weightedRowNorm w (∑ i, (P i).map (‖·‖)) ≤ C)
    (hT : weightedRowNorm w (∑ i, (T i).map (‖·‖)) ≤ q) {r : ℝ≥0} (hr : 1 ≤ r)
    (hrq : r ^ K * q < 1) {s : κ → 𝕜} (hs : ∀ c, ‖s c‖₊ ≤ r) :
    weightedRowNorm w (weakenedSum (polymerKernelLeft supp P T) s) ≤
      r ^ K * C / (1 - r ^ K * q) :=
  weightedRowNorm_weakenedSum_polymerPart_le (γ := fun k ↦ Fin (k + 1) → ι)
    (G := fun ω ↦ walkProdLeft P T ω.2) hw0
    (weightedRowNorm_sum_map_norm_walkProdLeft_le_mul_pow hw P T hP hT) hsupp hr hrq hs

omit [Fintype ι] [NormedSpace ℝ R] [CompleteSpace R] in
/-- **The left polymer kernel only reads the factors of the cubes it contains.** -/
theorem polymerKernelLeft_congr {supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ}
    {X' : ι → Finset κ} (hX' : ∀ ω i, X' (ω.2 i) ⊆ supp ω) {P T P' T' : ι → Matrix X X R}
    {Z : Finset κ} (h : ∀ i, X' i ⊆ Z → P i = P' i ∧ T i = T' i) :
    polymerKernelLeft supp P T Z = polymerKernelLeft supp P' T' Z :=
  polymerPart_congr fun ω hω ↦ by rw [walkProdLeft_congr fun i ↦ h _ (hω ▸ hX' ω i)]

omit [Fintype ι] [NormedSpace ℝ R] [CompleteSpace R] in
/-- A nonzero entry of a left polymer kernel is a nonzero entry of one of its left walk terms. -/
theorem exists_apply_ne_zero_of_polymerKernelLeft_apply_ne_zero
    {supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ} {P T : ι → Matrix X X R} {Z : Finset κ}
    {a b : X} (h : polymerKernelLeft supp P T Z a b ≠ 0) :
    ∃ ω : (k : ℕ) × (Fin (k + 1) → ι), supp ω = Z ∧ walkProdLeft P T ω.2 a b ≠ 0 :=
  exists_apply_ne_zero_of_polymerPart_apply_ne_zero h

end Polymer

variable {ι X R : Type*} [Fintype ι] [Fintype X] [DecidableEq X] [NormedCommRing R]
  [CompleteSpace R] [IsStablyFiniteRing R] {w : X → X → ℝ≥0} {A : Matrix X X R}
  {P T : ι → Matrix X X R} {C q : ℝ≥0}

/-- **The left random-walk expansion of an inverse**, row form: if `(∑ P) A = 1 - ∑ T` and, for a
positive submultiplicative weight, `‖∑ |P|‖_w ≤ C` and `‖∑ |T|‖_w ≤ q < 1`, then `A` is a unit,
`A⁻¹ = ∑_ω T ωₙ ⋯ T ω₁ P ω₀` over all walks, absolutely convergent, and `‖A⁻¹‖_w ≤ C / (1 - q)`.
-/
theorem isUnit_and_hasSum_walkProdLeft_of_weightedRowNorm (hw0 : ∀ x y, w x y ≠ 0)
    (hw : ∀ x y z, w x z ≤ w x y * w y z) (hSA : (∑ i, P i) * A = 1 - ∑ i, T i)
    (hP : weightedRowNorm w (∑ i, (P i).map (‖·‖)) ≤ C)
    (hT : weightedRowNorm w (∑ i, (T i).map (‖·‖)) ≤ q) (hq : q < 1) :
    IsUnit A ∧
      HasSum (fun ω : (n : ℕ) × (Fin (n + 1) → ι) ↦ walkProdLeft P T ω.2) (Ring.inverse A) ∧
      weightedRowNorm w (Ring.inverse A) ≤ C / (1 - q) := by
  have hAS : Aᵀ * ∑ i, (P i)ᵀ = 1 - ∑ i, (T i)ᵀ := by
    have h := congrArg transpose hSA
    rw [transpose_mul, transpose_sub, transpose_one, transpose_sum, transpose_sum] at h
    exact h
  have hwT0 : ∀ x y, (fun j i ↦ w i j) x y ≠ 0 := fun x y ↦ hw0 y x
  have hwT : ∀ x y z, (fun j i ↦ w i j) x z ≤ (fun j i ↦ w i j) x y * (fun j i ↦ w i j) y z :=
    fun x y z ↦ by simpa only [mul_comm] using hw z y x
  have hmap : ∀ M : ι → Matrix X X R, ∑ i, ((M i)ᵀ).map (‖·‖) = (∑ i, (M i).map (‖·‖))ᵀ :=
    fun M ↦ by rw [transpose_sum]; rfl
  have hP' : weightedColNorm (fun j i ↦ w i j) (∑ i, ((P i)ᵀ).map (‖·‖)) ≤ C := by
    rw [hmap, weightedColNorm_eq_weightedRowNorm_transpose, transpose_transpose]
    exact hP
  have hT' : weightedColNorm (fun j i ↦ w i j) (∑ i, ((T i)ᵀ).map (‖·‖)) ≤ q := by
    rw [hmap, weightedColNorm_eq_weightedRowNorm_transpose, transpose_transpose]
    exact hT
  obtain ⟨hU, hsum, hN⟩ := isUnit_and_hasSum_walkProd_of_weightedColNorm hwT0 hwT hAS hP' hT' hq
  have hUA : IsUnit A := by
    rw [isUnit_iff_isUnit_det] at hU ⊢
    rwa [det_transpose] at hU
  have hinv : Ring.inverse Aᵀ = (Ring.inverse A)ᵀ := by
    rw [← nonsing_inv_eq_ringInverse, ← nonsing_inv_eq_ringInverse, transpose_nonsing_inv]
  refine ⟨hUA, ?_, ?_⟩
  · have h := hsum.matrix_transpose
    rw [hinv, transpose_transpose] at h
    simpa only [transpose_walkProd_transpose] using h
  · rw [hinv, weightedColNorm_eq_weightedRowNorm_transpose, transpose_transpose] at hN
    exact hN

end Matrix
