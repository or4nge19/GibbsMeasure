/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Left
public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscLocalization
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.InducedChain

/-!
# Interpolated terms of weakened sums

The interpolated term `T_P G = Δ_P G (1_{P₀})` (`Localization.interpolate`) only evaluates `G` at
the vertices `1_{P₀} + 1_t`, `t ⊆ P`, whose coordinates vanish outside `P₀ ∪ P`.

* `Localization.interpolate_eq_zero_of_apply_eq_zero`: a family vanishing at every parameter
  point that is zero outside `P₀ ∪ P` has zero interpolated term.
* `Parametrix.weakenedSum_apply_eq_zero`: an entry of the weakened sum `∑_Z s^Z S(Z)` vanishes
  when every piece `S Z` with a nonzero entry there has a cube `c ∈ Z` with `s c = 0`.
* `Parametrix.interpolate_weakenedSum_apply_eq_zero`: hence the interpolated term of an entry of
  a weakened sum vanishes when every piece with a nonzero entry there has a cube outside
  `P₀ ∪ P`, i.e. is not inside the active cubes.

**Component restriction** (FBM1 Proposition 4.1, the locality paragraph: a surviving walk has
its cubes active, and its face-connected support lies in one component of the active cubes):

* `Parametrix.rel_of_walkProd_ne_zero`, `Parametrix.rel_of_walkProdLeft_ne_zero`: if adjacent
  factors of unrelated indices multiply to zero, a nonzero (left) walk term steps between related
  indices.
* `Parametrix.preconnected_induce_union_walkSupport`: then the walk support
  `X ω₀ ∪ walkSupport X ω` is preconnected when every `X i` is and related `X i` meet.
* `Parametrix.weakenedSum_apply_congr`, `Parametrix.weakenedSum_apply_congr_of_preconnected`: an
  entry of a weakened sum only reads the parameters of a set `Y` closed under adjacency to cubes
  with nonzero parameters, when its pieces are connected and meet `Y`;
  `Parametrix.exists_subset_of_weakenedSum_apply_ne_zero`: a nonzero entry then comes from a
  piece inside `Y`.
* `Parametrix.weakenedSum_apply_congr_kernel`: two weakened sums agree at an entry if their pieces
  do wherever one is nonzero on nonvanishing parameters (the connection-locality of the rows);
  `Matrix.mul_apply_congr_of_row`: a product row reads the right factor only at the nonzero
  columns of the left one.
-/

@[expose] public section

noncomputable section

open Finset

namespace Localization

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [Fintype ι] [NormedSpace ℂ E] in
/-- **A family that vanishes off the active parameters has zero interpolated term**: if `G y = 0`
for every `y` that is zero outside `P₀ ∪ P`, then `T_P G = Δ_P G (1_{P₀}) = 0`. -/
theorem interpolate_eq_zero_of_apply_eq_zero (P₀ P : Finset ι) {G : (ι → ℂ) → E}
    (hG : ∀ y : ι → ℂ, (∀ c ∉ P₀ ∪ P, y c = 0) → G y = 0) : interpolate P₀ P G = 0 := by
  unfold interpolate mixedFwdDiff
  refine sum_eq_zero fun t ht ↦ ?_
  rw [hG _ fun c hc ↦ ?_, smul_zero]
  have hcP₀ : c ∉ P₀ := fun h ↦ hc (mem_union_left _ h)
  have hct : c ∉ t := fun h ↦ hc (mem_union_right _ (mem_powerset.1 ht h))
  simp [vertex, hcP₀, Finset.sum_apply, Pi.single_apply, hct]

end Localization

namespace Parametrix

variable {κ m n : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- **An entry of a weakened sum vanishes where the parameters cut every piece**: if each piece
`S Z` with a nonzero `(i, j)` entry has a cube `c ∈ Z` with `s c = 0`, the `(i, j)` entry of
`∑_Z s^Z S(Z)` vanishes. -/
theorem weakenedSum_apply_eq_zero (S : Finset κ → Matrix m n ℂ) (s : κ → ℂ) (i : m) (j : n)
    (h : ∀ Z, S Z i j ≠ 0 → ∃ c ∈ Z, s c = 0) : weakenedSum S s i j = 0 := by
  simp only [weakenedSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine sum_eq_zero fun Z _ ↦ ?_
  by_cases hZ : S Z i j = 0
  · rw [hZ, mul_zero]
  · obtain ⟨c, hc, hs⟩ := h Z hZ
    rw [prod_eq_zero hc hs, zero_mul]

/-- **The interpolated terms of a weakened sum only see the pieces inside the active cubes**: if
each piece `S Z` with a nonzero `(i, j)` entry has a cube outside `P₀ ∪ P`, the interpolated term
`T_P` at the vertex `1_{P₀}` of the `(i, j)` entry vanishes. -/
theorem interpolate_weakenedSum_apply_eq_zero (S : Finset κ → Matrix m n ℂ) (P₀ P : Finset κ)
    (i : m) (j : n) (h : ∀ Z, S Z i j ≠ 0 → ¬ Z ⊆ P₀ ∪ P) :
    Localization.interpolate P₀ P (fun s ↦ weakenedSum S s i j) = 0 :=
  Localization.interpolate_eq_zero_of_apply_eq_zero P₀ P fun y hy ↦
    weakenedSum_apply_eq_zero S y i j fun Z hZ ↦ by
      obtain ⟨c, hcZ, hc⟩ := not_subset.1 (h Z hZ)
      exact ⟨c, hcZ, hy c hc⟩


/-! ### Component restriction -/

section Component

/-- **Nonzero walk terms step between related indices**: if `P k T k' = 0` and `T k T k' = 0`
whenever `k'` is not related to `k`, every nonzero walk term `P ω₀ T ω₁ ⋯ T ωₙ` has
`r ω_j ω_{j+1}` for all `j`. -/
theorem rel_of_walkProd_ne_zero {ι 𝒜 : Type*} [MonoidWithZero 𝒜] (r : ι → ι → Prop)
    {T : ι → 𝒜} (hT : ∀ k k', ¬ r k k' → T k * T k' = 0) :
    ∀ {n : ℕ} {P : ι → 𝒜}, (∀ k k', ¬ r k k' → P k * T k' = 0) → ∀ ω : Fin (n + 1) → ι,
      walkProd P T ω ≠ 0 → ∀ j : Fin n, r (ω j.castSucc) (ω j.succ) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ j ↦ j.elim0
  | succ n ih =>
    intro P hP ω h j
    rw [← Fin.cons_self_tail ω, walkProd_cons] at h
    induction j using Fin.cases with
    | zero =>
      by_contra hr
      rw [Fin.castSucc_zero] at hr
      apply h
      rw [walkProd, ← mul_assoc, show Fin.tail ω 0 = ω (Fin.succ 0) from rfl, hP _ _ hr,
        zero_mul]
    | succ j => exact ih (P := T) hT (Fin.tail ω) (right_ne_zero_of_mul h) j

/-- **Nonzero left walk terms step between related indices**: if `T k' P k = 0` and
`T k' T k = 0` whenever `k'` is not related to `k`, every nonzero left walk term
`T ωₙ ⋯ T ω₁ P ω₀` has `r ω_j ω_{j+1}` for all `j`. -/
theorem rel_of_walkProdLeft_ne_zero {ι 𝒜 : Type*} [MonoidWithZero 𝒜] (r : ι → ι → Prop)
    {T : ι → 𝒜} (hT : ∀ k k', ¬ r k k' → T k' * T k = 0) :
    ∀ {n : ℕ} {P : ι → 𝒜}, (∀ k k', ¬ r k k' → T k' * P k = 0) → ∀ ω : Fin (n + 1) → ι,
      walkProdLeft P T ω ≠ 0 → ∀ j : Fin n, r (ω j.castSucc) (ω j.succ) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ j ↦ j.elim0
  | succ n ih =>
    intro P hP ω h j
    rw [← Fin.cons_self_tail ω, walkProdLeft_cons] at h
    induction j using Fin.cases with
    | zero =>
      by_contra hr
      rw [Fin.castSucc_zero] at hr
      apply h
      rw [walkProdLeft, mul_assoc, show Fin.tail ω 0 = ω (Fin.succ 0) from rfl, hP _ _ hr,
        mul_zero]
    | succ j => exact ih (P := T) hT (Fin.tail ω) (left_ne_zero_of_mul h) j

omit [Fintype κ] in
/-- **The support of a walk stepping between related indices is preconnected** when every `X i`
is and related `X i` meet (FBM1 §4.1: successive neighbourhoods `□_i^{~1}` are joined through
faces). -/
theorem preconnected_induce_union_walkSupport {ι : Type*} {G : SimpleGraph κ}
    {X : ι → Finset κ} (hX : ∀ i, (G.induce (X i : Set κ)).Preconnected) (r : ι → ι → Prop)
    (hr : ∀ i i', r i i' → (X i ∩ X i').Nonempty) {n : ℕ} (ω : Fin (n + 1) → ι)
    (hω : ∀ j : Fin n, r (ω j.castSucc) (ω j.succ)) :
    (G.induce ((X (ω 0) ∪ walkSupport X ω : Finset κ) : Set κ)).Preconnected := by
  have h : ((X (ω 0) ∪ walkSupport X ω : Finset κ) : Set κ) = ⋃ i, (X (ω i) : Set κ) := by
    ext c
    simp [walkSupport, Fin.exists_fin_succ]
  rw [h]
  refine SimpleGraph.preconnected_induce_iUnion_fin _ (fun i ↦ hX _) fun j ↦ ?_
  rw [← Finset.coe_inter, Finset.coe_nonempty]
  exact hr _ _ (hω j)

omit [DecidableEq κ] in
/-- **A nonzero entry of a weakened sum comes from a piece with nonzero parameters.** -/
theorem exists_apply_ne_zero_of_weakenedSum_apply_ne_zero (S : Finset κ → Matrix m n ℂ)
    (s : κ → ℂ) {i : m} {j : n} (h : weakenedSum S s i j ≠ 0) :
    ∃ Z, S Z i j ≠ 0 ∧ ∀ c ∈ Z, s c ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (weakenedSum_apply_eq_zero S s i j hc)

omit [DecidableEq κ] in
/-- **An entry of a weakened sum only reads the parameters of a set containing its live
pieces**: if every piece `S Z` with a nonzero `(i, j)` entry and nonzero parameters under `s` or
under `s'` lies in `Y`, and `s = s'` on `Y`, the `(i, j)` entries of the two weakened sums
agree. -/
theorem weakenedSum_apply_congr (S : Finset κ → Matrix m n ℂ) {s s' : κ → ℂ} {Y : Finset κ}
    (i : m) (j : n) (hY : ∀ Z, S Z i j ≠ 0 → ((∀ c ∈ Z, s c ≠ 0) ∨ ∀ c ∈ Z, s' c ≠ 0) → Z ⊆ Y)
    (hss' : ∀ c ∈ Y, s c = s' c) : weakenedSum S s i j = weakenedSum S s' i j := by
  simp only [weakenedSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun Z _ ↦ ?_
  by_cases hZ : S Z i j = 0
  · rw [hZ, mul_zero, mul_zero]
  by_cases h : (∀ c ∈ Z, s c ≠ 0) ∨ ∀ c ∈ Z, s' c ≠ 0
  · rw [prod_congr rfl fun c hc ↦ hss' c (hY Z hZ h hc)]
  · push Not at h
    obtain ⟨⟨c, hc, hs⟩, c', hc', hs'⟩ := h
    rw [prod_eq_zero hc hs, prod_eq_zero hc' hs']

/-- **Component restriction of a weakened sum** (FBM1 Proposition 4.1, locality): let every
piece with a nonzero `(i, j)` entry be preconnected for a graph `G` on the cubes and meet `Y`, and
let `Y` contain every cube adjacent to it with a nonzero parameter under `s` or `s'` (a union of
components of the active cubes). If `s = s'` on `Y`, the `(i, j)` entries agree. -/
theorem weakenedSum_apply_congr_of_preconnected {G : SimpleGraph κ}
    (S : Finset κ → Matrix m n ℂ) {s s' : κ → ℂ} {Y : Finset κ} (i : m) (j : n)
    (hS : ∀ Z, S Z i j ≠ 0 → (G.induce (Z : Set κ)).Preconnected ∧ (Z ∩ Y).Nonempty)
    (hY : ∀ c ∈ Y, ∀ c', G.Adj c c' → s c' ≠ 0 ∨ s' c' ≠ 0 → c' ∈ Y)
    (hss' : ∀ c ∈ Y, s c = s' c) : weakenedSum S s i j = weakenedSum S s' i j := by
  refine weakenedSum_apply_congr S i j (fun Z hZ hs ↦ ?_) hss'
  obtain ⟨hZc, u, hu⟩ := hS Z hZ
  rw [mem_inter] at hu
  have h := SimpleGraph.subset_of_preconnected_induce hZc (Y := (Y : Set κ))
    (fun a ha b hb hab ↦ hY a ha b hab (hs.imp (fun h ↦ h b hb) fun h ↦ h b hb)) hu.1 hu.2
  exact fun c hc ↦ h hc

/-- **A nonzero entry comes from a piece inside the component**: under the hypotheses of
`weakenedSum_apply_congr_of_preconnected` for `s` alone, a nonzero `(i, j)` entry of the weakened
sum has a piece `S Z`, `Z ⊆ Y`, with a nonzero `(i, j)` entry. -/
theorem exists_subset_of_weakenedSum_apply_ne_zero {G : SimpleGraph κ}
    (S : Finset κ → Matrix m n ℂ) {s : κ → ℂ} {Y : Finset κ} {i : m} {j : n}
    (hS : ∀ Z, S Z i j ≠ 0 → (G.induce (Z : Set κ)).Preconnected ∧ (Z ∩ Y).Nonempty)
    (hY : ∀ c ∈ Y, ∀ c', G.Adj c c' → s c' ≠ 0 → c' ∈ Y) (h : weakenedSum S s i j ≠ 0) :
    ∃ Z ⊆ Y, S Z i j ≠ 0 := by
  obtain ⟨Z, hZ, hs⟩ := exists_apply_ne_zero_of_weakenedSum_apply_ne_zero S s h
  obtain ⟨hZc, u, hu⟩ := hS Z hZ
  rw [mem_inter] at hu
  exact ⟨Z, fun c hcZ ↦ SimpleGraph.subset_of_preconnected_induce hZc (Y := (Y : Set κ))
    (fun a ha b hb hab ↦ hY a ha b hab (hs b hb)) hu.1 hu.2 hcZ, hZ⟩

omit [DecidableEq κ] in
/-- **Two weakened sums agree at an entry** if their pieces agree at that entry wherever one of
them is nonzero and the parameters do not vanish on the piece. -/
theorem weakenedSum_apply_congr_kernel (S S' : Finset κ → Matrix m n ℂ) (s : κ → ℂ) (i : m)
    (j : n) (h : ∀ Z, (S Z i j ≠ 0 ∨ S' Z i j ≠ 0) → (∀ c ∈ Z, s c ≠ 0) → S Z i j = S' Z i j) :
    weakenedSum S s i j = weakenedSum S' s i j := by
  simp only [weakenedSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun Z _ ↦ ?_
  by_cases hs : ∀ c ∈ Z, s c ≠ 0
  · by_cases h0 : S Z i j ≠ 0 ∨ S' Z i j ≠ 0
    · rw [h Z h0 hs]
    · push Not at h0
      rw [h0.1, h0.2]
  · push Not at hs
    obtain ⟨c, hc, hs0⟩ := hs
    rw [prod_eq_zero hc hs0, zero_mul, zero_mul]

end Component

end Parametrix

namespace Matrix

/-- **A product reads the rows of its right factor only at the nonzero columns of the left one.** -/
theorem mul_apply_congr_of_row {l m n R : Type*} [Fintype m] [Semiring R] {A A' : Matrix l m R}
    {B B' : Matrix m n R} {i : l} (hA : ∀ e, A i e = A' i e)
    (hB : ∀ e, A i e ≠ 0 → ∀ j, B e j = B' e j) (j : n) : (A * B) i j = (A' * B') i j := by
  simp only [Matrix.mul_apply]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases he : A i e = 0
  · rw [he, ← hA e, he, zero_mul, zero_mul]
  · rw [hA e, hB e he j]

end Matrix
