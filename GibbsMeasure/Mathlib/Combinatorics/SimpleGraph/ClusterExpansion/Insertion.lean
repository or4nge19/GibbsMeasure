/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Local
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The local cluster sum with one insertion

For activities `w` and an inserted activity `w'` of the polymers of a finite family `Λ`, the
**local cluster sum with one insertion** is
```
E'(Y) = ∑_{n ≥ 1} (1/(n-1)!) ∑_{X ∈ Λⁿ, ⋃ᵢ supp (X i) = Y} φᵀ(X) w'(X 1) ∏_{i ≥ 2} w (X i)
```
(`SimpleGraph.localClusterInsertion`; its order-`n` term, indexed by `n - 1`, is
`SimpleGraph.localClusterInsertionTerm`). This is YM3_main
(ethanwsussman/Yang--Mills-LLM-experiment, `YM3/YM3_main.tex` at `5d883a6`) (II-19-34),
L36366–36375, for the polymers `γ ⊂ R` with
`supp γ = γ` and the inserted activity `𝗓'[𝕍; 𝕎]`; the factor is `1/(n-1)!`, not `1/n!`.

* `localClusterInsertionTerm_self`: inserting the activity itself gives `n` times the local term
  of order `n`;
* `localClusterInsertionTerm_add`, `localClusterInsertionTerm_smul`: linearity in the insertion
  (the termwise form of II-20-54, L36380–36384);
* `hasDerivAt_localClusterTerm`: **the termwise first variation** (the termwise form of
  (II-20-55), L36396–36401): for activities `w ε` with derivative `w'` at `ε₀`, the local term of
  order `n + 1` has derivative the insertion term at `(w ε₀, w')`. The proof symmetrises with
  `clusterCoeff_comp_perm`.
-/

@[expose] public section

noncomputable section

open Finset

namespace SimpleGraph

variable {α B : Type*} [DecidableEq B] (G : SimpleGraph α) (supp : α → Finset B)

/-- **The insertion term of order `n + 1`**: `(n!)⁻¹ ∑_{X ∈ Λ^{n+1}, ⋃ᵢ supp (X i) = Y}
φᵀ(X) w'(X 0) ∏_{i < n} w (X (i + 1))` (YM3_main (II-19-34), the clusters of `n + 1` polymers). -/
def localClusterInsertionTerm {𝔸 : Type*} [CommRing 𝔸] [Algebra ℂ 𝔸] (w w' : α → 𝔸)
    (Λ : Finset α) (Y : Finset B) (n : ℕ) : 𝔸 :=
  (n.factorial : ℂ)⁻¹ • ∑ X ∈ (Fintype.piFinset fun _ : Fin (n + 1) => Λ).filter
    (fun X => Finset.univ.biUnion (fun i => supp (X i)) = Y),
      (G.clusterCoeff X : 𝔸) * (w' (X 0) * ∏ i : Fin n, w (X i.succ))

/-- **The local cluster sum with one insertion** (YM3_main (II-19-34), L36366–36375):
`E'(Y) = ∑_{n ≥ 1} (1/(n-1)!) ∑_{⋃ᵢ supp (X i) = Y} φᵀ(X) w'(X 1) ∏_{i ≥ 2} w (X i)`. -/
def localClusterInsertion {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] (w w' : α → 𝔸)
    (Λ : Finset α) (Y : Finset B) : 𝔸 :=
  ∑' n, G.localClusterInsertionTerm supp w w' Λ Y n

/-- **Inserting the activity itself**: the insertion term of order `n + 1` at `w' = w` is
`n + 1` times the local term of order `n + 1`. -/
theorem localClusterInsertionTerm_self {𝔸 : Type*} [CommRing 𝔸] [Algebra ℂ 𝔸] (w : α → 𝔸)
    (Λ : Finset α) (Y : Finset B) (n : ℕ) :
    G.localClusterInsertionTerm supp w w Λ Y n =
      ((n + 1 : ℕ) : ℂ) • G.localClusterTerm supp w Λ Y (n + 1) := by
  have hX : ∀ X : Fin (n + 1) → α, w (X 0) * ∏ i : Fin n, w (X i.succ) = ∏ i, w (X i) :=
    fun X => (Fin.prod_univ_succ fun i => w (X i)).symm
  unfold localClusterInsertionTerm localClusterTerm
  simp_rw [hX]
  rw [smul_smul]
  congr 1
  have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  have h2 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp

/-- **Additivity in the insertion.** -/
theorem localClusterInsertionTerm_add {𝔸 : Type*} [CommRing 𝔸] [Algebra ℂ 𝔸]
    (w w₁ w₂ : α → 𝔸) (Λ : Finset α) (Y : Finset B) (n : ℕ) :
    G.localClusterInsertionTerm supp w (w₁ + w₂) Λ Y n =
      G.localClusterInsertionTerm supp w w₁ Λ Y n +
        G.localClusterInsertionTerm supp w w₂ Λ Y n := by
  unfold localClusterInsertionTerm
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [Pi.add_apply]
  ring

/-- **Homogeneity in the insertion.** -/
theorem localClusterInsertionTerm_smul {𝔸 : Type*} [CommRing 𝔸] [Algebra ℂ 𝔸]
    (w w' : α → 𝔸) (r : ℂ) (Λ : Finset α) (Y : Finset B) (n : ℕ) :
    G.localClusterInsertionTerm supp w (r • w') Λ Y n =
      r • G.localClusterInsertionTerm supp w w' Λ Y n := by
  unfold localClusterInsertionTerm
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [Pi.smul_apply, Algebra.smul_def]
  ring

/-- **Symmetrisation of a marked cluster sum**: on a set `S` of tuples closed under permutations
of the positions, marking the position `i` or the position `0` gives the same sum. -/
theorem sum_clusterCoeff_mul_prod_erase_mul_eq {n : ℕ} (S : Finset (Fin (n + 1) → α))
    (hS : ∀ X (σ : Equiv.Perm (Fin (n + 1))), X ∈ S → X ∘ σ ∈ S) (v w' : α → ℂ)
    (i : Fin (n + 1)) :
    ∑ X ∈ S, (G.clusterCoeff X : ℂ) * ((∏ j ∈ univ.erase i, v (X j)) * w' (X i)) =
      ∑ X ∈ S, (G.clusterCoeff X : ℂ) * ((∏ j ∈ univ.erase 0, v (X j)) * w' (X 0)) := by
  have hσσ : ∀ k, Equiv.swap 0 i (Equiv.swap 0 i k) = k := Equiv.swap_apply_self 0 i
  refine Finset.sum_nbij' (fun X => X ∘ Equiv.swap 0 i) (fun X => X ∘ Equiv.swap 0 i)
    (fun X hX => hS X _ hX) (fun X hX => hS X _ hX)
    (fun X _ => funext fun k => by simp only [Function.comp_apply, hσσ])
    (fun X _ => funext fun k => by simp only [Function.comp_apply, hσσ]) fun X _ => ?_
  rw [G.clusterCoeff_comp_perm]
  have h0 : (X ∘ Equiv.swap 0 i) 0 = X i := by simp
  rw [h0]
  congr 2
  refine Finset.prod_nbij' (fun j => Equiv.swap 0 i j) (fun j => Equiv.swap 0 i j)
    (fun j hj => ?_) (fun j hj => ?_) (fun j _ => hσσ j) (fun j _ => hσσ j)
    fun j _ => by simp only [Function.comp_apply, hσσ]
  · refine Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 hj).1 ?_, Finset.mem_univ _⟩
    rw [← hσσ j, h, Equiv.swap_apply_left]
  · refine Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 hj).1 ?_, Finset.mem_univ _⟩
    rw [← hσσ j, h, Equiv.swap_apply_right]

/-- **The termwise first variation** (YM3_main (II-20-55), L36396–36401, termwise): if the
activities `w ε` of the polymers of `Λ` have derivative `w'` at `ε₀`, the local term of order
`n + 1` has derivative the insertion term `localClusterInsertionTerm (w ε₀) w'` of order `n + 1`. -/
theorem hasDerivAt_localClusterTerm {w : ℂ → α → ℂ} {w' : α → ℂ} {Λ : Finset α} {ε₀ : ℂ}
    (hw : ∀ x ∈ Λ, HasDerivAt (fun ε => w ε x) (w' x) ε₀) (Y : Finset B) (n : ℕ) :
    HasDerivAt (fun ε => G.localClusterTerm supp (w ε) Λ Y (n + 1))
      (G.localClusterInsertionTerm supp (w ε₀) w' Λ Y n) ε₀ := by
  set S := (Fintype.piFinset fun _ : Fin (n + 1) => Λ).filter
    (fun X => Finset.univ.biUnion (fun i => supp (X i)) = Y) with hS
  have hmem : ∀ X ∈ S, ∀ i, X i ∈ Λ := fun X hX i =>
    Fintype.mem_piFinset.1 (Finset.mem_filter.1 hX).1 i
  have hperm : ∀ X (σ : Equiv.Perm (Fin (n + 1))), X ∈ S → X ∘ σ ∈ S := by
    intro X σ hX
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hX
    refine Finset.mem_filter.2
      ⟨Fintype.mem_piFinset.2 fun k => Fintype.mem_piFinset.1 h1 (σ k), ?_⟩
    rw [← h2]
    ext b
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨k, hk⟩ => ⟨σ k, hk⟩, fun ⟨k, hk⟩ => ⟨σ.symm k, by simpa using hk⟩⟩
  have hprod : ∀ X ∈ S, HasDerivAt (fun ε => ∏ i, w ε (X i))
      (∑ i, (∏ j ∈ univ.erase i, w ε₀ (X j)) * w' (X i)) ε₀ := by
    intro X hX
    have h := HasDerivAt.fun_finsetProd (u := univ) (f := fun i ε => w ε (X i))
      (f' := fun i => w' (X i)) (x := ε₀) (fun i _ => hw _ (hmem X hX i))
    simpa only [smul_eq_mul] using h
  have hsum := (HasDerivAt.fun_sum (u := S)
    (A := fun X ε => (G.clusterCoeff X : ℂ) * ∏ i, w ε (X i))
    fun X hX => (hprod X hX).const_mul (G.clusterCoeff X : ℂ)).const_mul
      (((n + 1).factorial : ℂ)⁻¹)
  refine hsum.congr_deriv ?_
  have herase : ∀ X : Fin (n + 1) → α, (∏ j ∈ univ.erase 0, w ε₀ (X j)) * w' (X 0) =
      w' (X 0) * ∏ j : Fin n, w ε₀ (X j.succ) := by
    intro X
    rw [mul_comm, Fin.univ_succ, Finset.erase_cons, Finset.prod_map]
    rfl
  have hsym := fun i => G.sum_clusterCoeff_mul_prod_erase_mul_eq S hperm (w ε₀) w' i
  have e1 : ∀ X : Fin (n + 1) → α, (G.clusterCoeff X : ℂ) *
      ∑ i, (∏ j ∈ univ.erase i, w ε₀ (X j)) * w' (X i) =
      ∑ i, (G.clusterCoeff X : ℂ) * ((∏ j ∈ univ.erase i, w ε₀ (X j)) * w' (X i)) :=
    fun X => Finset.mul_sum _ _ _
  have hc : ∑ X ∈ S, (G.clusterCoeff X : ℂ) *
      ∑ i, (∏ j ∈ univ.erase i, w ε₀ (X j)) * w' (X i) =
      ((n + 1 : ℕ) : ℂ) * ∑ X ∈ S, (G.clusterCoeff X : ℂ) *
        (w' (X 0) * ∏ j : Fin n, w ε₀ (X j.succ)) := by
    rw [Finset.sum_congr rfl fun X _ => e1 X, Finset.sum_comm,
      Finset.sum_congr rfl fun i _ => hsym i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp_rw [herase]
  rw [hc, localClusterInsertionTerm, smul_eq_mul, ← mul_assoc ((n + 1).factorial : ℂ)⁻¹]
  congr 1
  have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  have h2 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp

end SimpleGraph
