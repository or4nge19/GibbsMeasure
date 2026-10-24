/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Weakening

/-!
# Polymer kernels of walk expansions

For a walk expansion `D A⁻¹ = ∑_ω D G_ω` (`Matrix.walkProd`) and a **support** map assigning to
each walk `ω` a finite set `supp ω` of cubes `κ` (in the sources `X_ω = ⋃ □_i^{~1}`), the
**polymer kernel** of a set of cubes `Z` collects the walks supported on `Z`,

  `S(Z) = ∑_{supp ω = Z} D G_ω`  (`Matrix.polymerKernel`).

* `Matrix.sum_polymerKernel`: the polymer kernels add up to the expansion,
  `∑_Z S(Z) = ∑_ω D G_ω` (FBM1 (polymer-propagator-sum)), when `‖∑ |D P|‖_{w'} ≤ C` and
  `‖∑ |T|‖_w ≤ q < 1`.
* `Matrix.weightedRowNorm_polymerKernel_le`: **polymer decay**. If every walk of length `k` has
  `#supp ω ≤ K (k + 1)` and `p ≥ 1` with `p^K q < 1`, then
  `‖S(Z)‖_{w'} ≤ p^K C / ((1 - p^K q) p^{#Z})`: the indicator of `supp ω = Z` is at most
  `p^{-#Z} p^{K (k + 1)}` and the walks weighted by `p^{K k}` still converge
  (`Matrix.summable_and_weightedRowNorm_tsum_smul_mul_walkProd_le`). This is FBM1
  (polymer-propagator-bound) with `p = e^{κ'}`; since `d_M(X) ≤ |X|_M - 1`, the decay in the number
  of cubes implies FBM1's decay in `d_M`.

* `Matrix.polymerKernel_congr`: `S(Z)` only reads the factors of the corners `k` whose cubes
  `X'_k` lie in `Z`, when every step of a walk weakens cubes of its support
  (`Parametrix.subset_union_walkSupport`, `Parametrix.walkProd_congr`).
* `Matrix.exists_apply_ne_zero_of_polymerKernel_apply_ne_zero`: a nonzero entry of `S(Z)` is a
  nonzero entry of a walk term supported on `Z`; with
  `Matrix.exists_mem_cons_apply_ne_zero_of_mul_prod_apply_ne_zero` this locates the rows and
  columns of `S(Z)` in the first and last factors.

## References

* FBM1: *Chamber fermion locality and local integration*, §4.1,
  Proposition 4.1 (`prop:weakened-polymer-propagators`).
* J. Dimock, *The renormalization group according to Balaban I. Small fields*, arXiv:1108.1335,
  §2.5.
-/

@[expose] public section

open Finset Parametrix
open scoped NNReal

namespace Parametrix

variable {ι κ 𝒜 : Type*}

/-- Every cube weakened by a step of a walk is in its support `X'_{ω₀} ∪ walkSupport X' ω`. -/
theorem subset_union_walkSupport [DecidableEq κ] (X' : ι → Finset κ) {n : ℕ}
    (ω : Fin (n + 1) → ι) (i : Fin (n + 1)) : X' (ω i) ⊆ X' (ω 0) ∪ walkSupport X' ω := by
  cases i using Fin.cases with
  | zero => exact subset_union_left
  | succ j => exact fun x hx ↦ mem_union_right _ (mem_biUnion.2 ⟨j, mem_univ j, hx⟩)

/-- **A walk term only reads its factors along the walk.** -/
theorem walkProd_congr [Monoid 𝒜] {P T P' T' : ι → 𝒜} {n : ℕ} {ω : Fin (n + 1) → ι}
    (h : ∀ i, P (ω i) = P' (ω i) ∧ T (ω i) = T' (ω i)) : walkProd P T ω = walkProd P' T' ω := by
  unfold walkProd
  rw [(h 0).1]
  congr 2
  exact List.ofFn_inj.2 (funext fun k ↦ (h k.succ).2)

end Parametrix

namespace Matrix

variable {ι κ m n X Y R 𝕜 : Type*}

/-- The rows of a product with a list of factors on the right: a nonzero column `b` of
`A * (M₁ ⋯ Mₖ)` is a nonzero column of `A` or of some `Mᵢ`. -/
theorem exists_mem_cons_apply_ne_zero_of_mul_prod_apply_ne_zero [Fintype X] [Semiring R]
    {A : Matrix Y X R} {l : List (Matrix X X R)} [DecidableEq X] {c : Y} {b : X}
    (h : (A * l.prod) c b ≠ 0) :
    (∃ d, A d b ≠ 0) ∨ ∃ M ∈ l, ∃ d, M d b ≠ 0 := by
  induction l generalizing A with
  | nil =>
    rw [List.prod_nil, Matrix.mul_one] at h
    exact Or.inl ⟨c, h⟩
  | cons M l ih =>
    rw [List.prod_cons, ← Matrix.mul_assoc] at h
    rcases ih h with ⟨d, hd⟩ | ⟨M', hM', d, hd⟩
    · rw [mul_apply] at hd
      obtain ⟨e, -, he⟩ := exists_ne_zero_of_sum_ne_zero hd
      exact Or.inr ⟨M, List.mem_cons_self, e, right_ne_zero_of_mul he⟩
    · exact Or.inr ⟨M', List.mem_cons_of_mem _ hM', d, hd⟩

/-- **A multiple has weighted row norm at most `‖c‖` times.** -/
theorem weightedRowNorm_smul_le [Fintype m] [Fintype n] [NormedField 𝕜]
    [SeminormedAddCommGroup R] [NormedSpace 𝕜 R] (w : m → n → ℝ≥0) (c : 𝕜) (A : Matrix m n R) :
    weightedRowNorm w (c • A) ≤ ‖c‖₊ * weightedRowNorm w A :=
  weightedRowNorm_le_iff.2 fun i ↦ by
    calc ∑ j, w i j * ‖(c • A) i j‖₊ = ‖c‖₊ * ∑ j, w i j * ‖A i j‖₊ := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ ↦ by rw [smul_apply, nnnorm_smul]; ring
      _ ≤ ‖c‖₊ * weightedRowNorm w A :=
          mul_le_mul_of_nonneg_left (sum_le_weightedRowNorm i) zero_le

variable [Fintype ι] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq κ] [NormedRing R]
  [NormedSpace ℝ R] [CompleteSpace R] {w : X → X → ℝ≥0} {w' : Y → X → ℝ≥0} {C q : ℝ≥0}

/-- **The polymer kernel** `S(Z) = ∑_{supp ω = Z} D G_ω` of a walk expansion: the walks whose
support is the set of cubes `Z`. -/
noncomputable def polymerKernel (supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ)
    (D : Matrix Y X R) (P T : ι → Matrix X X R) (Z : Finset κ) : Matrix Y X R :=
  ∑' ω : (k : ℕ) × (Fin (k + 1) → ι), if supp ω = Z then D * walkProd P T ω.2 else 0

/-- The series of a polymer kernel converges absolutely. -/
theorem summable_polymerKernel (hw0' : ∀ y x, w' y x ≠ 0) (hw' : ∀ y x z, w' y z ≤ w' y x * w x z)
    (supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ) (D : Matrix Y X R) (P T : ι → Matrix X X R)
    (hD : weightedRowNorm w' (∑ i, (D * P i).map (‖·‖)) ≤ C)
    (hT : weightedRowNorm w (∑ i, (T i).map (‖·‖)) ≤ q) (hq : q < 1) (Z : Finset κ) :
    Summable fun ω : (k : ℕ) × (Fin (k + 1) → ι) ↦
      if supp ω = Z then D * walkProd P T ω.2 else 0 := by
  have h := (summable_and_weightedRowNorm_tsum_smul_mul_walkProd_le (𝕜 := ℝ) hw0' hw' D P T hD hT
    (ρ := 1) (by simpa using hq) (σ := fun ω ↦ if supp ω = Z then 1 else 0)
    fun ω ↦ by split_ifs <;> simp).1
  refine h.congr fun ω ↦ ?_
  split_ifs <;> simp

/-- **The polymer kernels add up to the walk expansion** (FBM1 (polymer-propagator-sum)):
`∑_Z S(Z) = ∑_ω D G_ω`. -/
theorem sum_polymerKernel [Fintype κ] (hw0' : ∀ y x, w' y x ≠ 0)
    (hw' : ∀ y x z, w' y z ≤ w' y x * w x z)
    (supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ) (D : Matrix Y X R) (P T : ι → Matrix X X R)
    (hD : weightedRowNorm w' (∑ i, (D * P i).map (‖·‖)) ≤ C)
    (hT : weightedRowNorm w (∑ i, (T i).map (‖·‖)) ≤ q) (hq : q < 1) :
    ∑ Z, polymerKernel supp D P T Z =
      ∑' ω : (k : ℕ) × (Fin (k + 1) → ι), D * walkProd P T ω.2 := by
  have h := hasSum_sum (s := (univ : Finset (Finset κ))) fun Z _ ↦
    (summable_polymerKernel hw0' hw' supp D P T hD hT hq Z).hasSum
  have e : (fun ω : (k : ℕ) × (Fin (k + 1) → ι) ↦
      ∑ Z, if supp ω = Z then D * walkProd P T ω.2 else 0) =
        fun ω ↦ D * walkProd P T ω.2 := funext fun ω ↦ by
    rw [sum_ite_eq univ (supp ω), ite_eq_left (mem_univ _)]
  rw [e] at h
  exact h.tsum_eq.symm

/-- **Polymer decay of the polymer kernels** (FBM1 (polymer-propagator-bound)): if every walk of
length `k` is supported on at most `K (k + 1)` cubes and `p ≥ 1` with `p^K q < 1`, then
`‖S(Z)‖_{w'} ≤ p^K C / ((1 - p^K q) p^{#Z})`. -/
theorem weightedRowNorm_polymerKernel_le (hw0' : ∀ y x, w' y x ≠ 0)
    (hw' : ∀ y x z, w' y z ≤ w' y x * w x z) {supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ}
    {K : ℕ} (hsupp : ∀ ω, #(supp ω) ≤ K * (ω.1 + 1)) (D : Matrix Y X R)
    (P T : ι → Matrix X X R) (hD : weightedRowNorm w' (∑ i, (D * P i).map (‖·‖)) ≤ C)
    (hT : weightedRowNorm w (∑ i, (T i).map (‖·‖)) ≤ q) {p : ℝ≥0} (hp : 1 ≤ p)
    (hpq : p ^ K * q < 1) (Z : Finset κ) :
    weightedRowNorm w' (polymerKernel supp D P T Z) ≤
      p ^ K * (C / (1 - p ^ K * q)) / p ^ #Z := by
  have hp0 : (0 : ℝ≥0) < p := zero_lt_one.trans_le hp
  have hq1 : q < 1 := (le_mul_of_one_le_left zero_le (one_le_pow₀ hp)).trans_lt hpq
  set c : ℝ := (p : ℝ) ^ #Z / (p : ℝ) ^ K with hc
  have hcpos : 0 < c := by positivity
  set σ : (k : ℕ) × (Fin (k + 1) → ι) → ℝ := fun ω ↦ if supp ω = Z then c else 0 with hσdef
  have hσ : ∀ ω : (k : ℕ) × (Fin (k + 1) → ι), ‖σ ω‖₊ ≤ (p ^ K) ^ ω.1 := fun ω ↦ by
    rw [hσdef]
    dsimp only
    split_ifs with h
    · rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_of_nonneg hcpos.le, NNReal.coe_pow,
        NNReal.coe_pow, hc, div_le_iff₀ (by positivity), ← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ (by exact_mod_cast hp) (by rw [← h]; nlinarith [hsupp ω])
    · simp
  obtain ⟨-, hN⟩ := summable_and_weightedRowNorm_tsum_smul_mul_walkProd_le hw0' hw' D P T hD hT
    hpq hσ
  have hsum := summable_polymerKernel hw0' hw' supp D P T hD hT hq1 Z
  have e : (∑' ω : (k : ℕ) × (Fin (k + 1) → ι), σ ω • (D * walkProd P T ω.2)) =
      c • polymerKernel supp D P T Z := by
    rw [polymerKernel, ← hsum.tsum_const_smul]
    refine tsum_congr fun ω ↦ ?_
    rw [hσdef]
    dsimp only
    split_ifs <;> simp
  rw [e] at hN
  have h2 : polymerKernel supp D P T Z = c⁻¹ • (c • polymerKernel supp D P T Z) := by
    rw [smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul]
  rw [h2]
  refine (weightedRowNorm_smul_le w' c⁻¹ _).trans ?_
  have hcn : ‖c⁻¹‖₊ = (p ^ K / p ^ #Z : ℝ≥0) := by
    rw [← NNReal.coe_inj, coe_nnnorm, Real.norm_of_nonneg (by positivity), hc, inv_div,
      NNReal.coe_div, NNReal.coe_pow, NNReal.coe_pow]
  rw [hcn, div_mul_eq_mul_div, mul_comm (p ^ K) _]
  exact div_le_div_of_nonneg_right (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hN zero_le) zero_le

omit [Fintype ι] [Fintype Y] [NormedSpace ℝ R] [CompleteSpace R] in
/-- **The polymer kernel only reads the factors of the cubes it contains**: if every step of a
walk weakens cubes of its support, `X' (ω i) ⊆ supp ω`, then `S(Z)` is unchanged by changing
`P k`, `T k` for the corners `k` with `X' k ⊄ Z`. -/
theorem polymerKernel_congr {supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ}
    {X' : ι → Finset κ} (hX' : ∀ ω i, X' (ω.2 i) ⊆ supp ω) (D : Matrix Y X R)
    {P T P' T' : ι → Matrix X X R} {Z : Finset κ}
    (h : ∀ i, X' i ⊆ Z → P i = P' i ∧ T i = T' i) :
    polymerKernel supp D P T Z = polymerKernel supp D P' T' Z := by
  unfold polymerKernel
  refine tsum_congr fun ω ↦ ?_
  split_ifs with hω
  · rw [walkProd_congr fun i ↦ h _ (hω ▸ hX' ω i)]
  · rfl

omit [Fintype ι] [Fintype Y] [NormedSpace ℝ R] [CompleteSpace R] in
/-- A nonzero entry of a polymer kernel is a nonzero entry of one of its walk terms. -/
theorem exists_apply_ne_zero_of_polymerKernel_apply_ne_zero
    {supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ} {D : Matrix Y X R}
    {P T : ι → Matrix X X R} {Z : Finset κ} {a : Y} {b : X}
    (h : polymerKernel supp D P T Z a b ≠ 0) :
    ∃ ω : (k : ℕ) × (Fin (k + 1) → ι), supp ω = Z ∧ (D * walkProd P T ω.2) a b ≠ 0 := by
  by_contra hall
  push Not at hall
  refine h ?_
  unfold polymerKernel
  by_cases hs : Summable fun ω : (k : ℕ) × (Fin (k + 1) → ι) ↦
      if supp ω = Z then D * walkProd P T ω.2 else 0
  · rw [← (Pi.hasSum.1 (Pi.hasSum.1 hs.hasSum a) b).tsum_eq]
    refine (tsum_congr fun ω ↦ ?_).trans tsum_zero
    split_ifs with hω
    · exact hall ω hω
    · rfl
  · rw [tsum_eq_zero_of_not_summable hs]
    rfl

end Matrix
