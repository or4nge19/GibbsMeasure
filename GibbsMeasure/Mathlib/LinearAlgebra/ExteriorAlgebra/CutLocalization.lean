/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CutCycle

/-!
# Products of cut elements on disjoint sets of modes

For two families `a, b : K → V` of modes indexed by a linearly ordered finite set `K`, the **cut
element** of a matrix `T` on the subsets of `K` is `∑_{s,t} T s t ᵗa_t b_s`, with the ordered
products `a_t = ∏_{m ∈ t} ι(aₘ)`, `b_s = ∏_{m ∈ s} ι(bₘ)` (the cuts of
`berezin_cutMatrix_mul_cycle`). The cut element of `T` supported on the subsets of `Λ ⊆ K` times
the cut element of `M` supported on the subsets of `Λᶜ` is the cut element of the **Fock tensor
product with the reordering sign** (`fockTensor`, [LP1, "the tensor inclusion with the reordering
sign"]):

`(T ⊗_Λ M) s t = r_Λ(s) r_Λ(t) T (s ∩ Λ) (t ∩ Λ) M (s \ Λ) (t \ Λ)`,

`r_Λ(s) = reorderSign (s ∩ Λ) (s \ Λ)` the sign of merging the ordered products over `s ∩ Λ` and
`s \ Λ` into the ordered product over `s` (`list_prod_sort_mul_list_prod_sort`). In particular a
local insertion on the modes `Λ` times the crossing exponential of the other modes is the cut
element of `T ⊗_Λ diag(∏_{m ∈ s} cₘ)` (`cutElement_mul_exp_eq_cutElement_fockTensor`): the
localization of [LP1, proof of prop:diag-coordinate-insertions], where the factors `e^{S_c^×(Λ)}`
remove the crossing weights on the local modes and the remaining crossings with the insertion
form one inserted matrix.

## Main definitions

* `ExteriorAlgebra.reorderSign s t = ∏_{x ∈ s} (-1)^{#{y ∈ t | y < x}}`.
* `ExteriorAlgebra.fockTensor Λ T M`: `T ⊗_Λ M`.
* `ExteriorAlgebra.invSign e t`, `ExteriorAlgebra.fockMap e T`: the inversion sign of an embedding
  `e : I ↪ K` of the modes on a set, and the relabelled matrix of a matrix on the subsets of `I`.

## Main results

* `ι_mul_list_prod_sort_eq`, `list_prod_sort_mul_list_prod_sort`: ordered products of anticommuting
  generators merge with the reordering sign.
* `reverse_mul_mul_reverse_mul_of_mem_center`, `reverse_mul_mul_reverse_mul_eq`: two cut monomials
  on disjoint sets, the first of even degree.
* `sum_sum_eq_sum_inter_sdiff`: a double sum over pairs supported on `(⊆ Λ, ⊆ Λᶜ)` is a sum over
  the subsets of `K`.
* `fockTensor_transpose`, `fockTensor_diagonal_mul_mul_diagonal`.
* `cutElement_mul_cutElement_eq_cutElement_fockTensor`, `sum_diagonal_smul_reverse_mul_eq_exp`,
  `cutElement_mul_exp_eq_cutElement_fockTensor`, `cutElement_mul_exp_neg_mul_exp_eq` (the insertion
  read with the true crossing weights, its factor `e^{S^×(Λ)}` and the full crossing exponential).
* `fockTensor_diagonal_mul`, `fockTensor_mul_diagonal`, `even_of_fockTensor_ne_zero`,
  `commute_cutElement`, `commute_sum_smul_ι_mul_ι`.
* `list_prod_sort_comp_eq`, `cutElement_comp_eq_cutElement_fockMap`: a cut element in the order of
  the modes `I` (the mode space of a local insertion) is the cut element of the relabelled matrix
  in the order of `K`.
* `fockMap_diagonal_mul_mul_diagonal`, `fockMap_transpose`: the relabelling commutes with diagonal
  weights of the modes and with transposition.
* `map_cutElement`, `map_exp_neg_sum_smul_ι_mul_ι`: a linear map of the generators acts on cut
  elements and crossing exponentials through the modes.
* `reverse_mul_eq_smul_reverse_mul`, `cutSwap`, `cutElement_swap`: exchanging the two sides of a
  cut; `list_prod_sort_smul`, `cutElement_smul`: scaled modes enter as diagonal weights.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §7.3, proof of prop:diag-coordinate-insertions.
-/

@[expose] public section

open Finset Matrix

namespace ExteriorAlgebra

variable {R V K : Type*} [CommRing R] [AddCommGroup V] [Module R V] [LinearOrder K]

/-- **The reordering sign** `∏_{x ∈ s} (-1)^{#{y ∈ t | y < x}}` of two sets of modes: the sign of
merging the ordered products over `s` and over `t` (`list_prod_sort_mul_list_prod_sort`). -/
def reorderSign (s t : Finset K) : R :=
  ∏ x ∈ s, (-1) ^ (t.filter (· < x)).card

/-- **A generator moves into an ordered product with the sign of the elements it passes**:
`ι(b a) b_u = (-1)^{#{y ∈ u | y < a}} b_{u ∪ {a}}`. -/
theorem ι_mul_list_prod_sort_eq (b : K → V) {a : K} {u : Finset K} (ha : a ∉ u) :
    ι R (b a) * (u.sort.map fun m ↦ ι R (b m)).prod =
      (-1 : R) ^ (u.filter (· < a)).card • ((insert a u).sort.map fun m ↦ ι R (b m)).prod := by
  induction u using Finset.induction_on_min with
  | empty => simp
  | insert c u hc ih =>
    have hcu : c ∉ u := fun h ↦ lt_irrefl _ (hc c h)
    have hac : a ≠ c := fun h ↦ ha (h ▸ Finset.mem_insert_self c u)
    have hau : a ∉ u := fun h ↦ ha (Finset.mem_insert_of_mem h)
    rcases lt_or_gt_of_ne hac with h | h
    · have hle : ∀ x ∈ insert c u, a ≤ x := fun x hx ↦ by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact h.le
        · exact (h.trans (hc x hx)).le
      have hf : (insert c u).filter (· < a) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun x hx ↦ not_lt.2 (hle x hx)
      rw [hf, Finset.card_empty, pow_zero, one_smul, Finset.sort_insert (· ≤ ·) hle ha,
        List.map_cons, List.prod_cons]
    · have hf : ((insert c u).filter (· < a)).card = (u.filter (· < a)).card + 1 := by
        simp only [Finset.filter_insert, h, ↓reduceIte]
        exact Finset.card_insert_of_notMem fun hx ↦ hcu (Finset.mem_filter.1 hx).1
      have hle : ∀ x ∈ insert a u, c ≤ x := fun x hx ↦ by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact h.le
        · exact (hc x hx).le
      have hca : c ∉ insert a u := fun hx ↦ by
        rcases Finset.mem_insert.1 hx with h' | h'
        · exact hac h'.symm
        · exact hcu h'
      rw [Finset.insert_comm, Finset.sort_insert (· ≤ ·) hle hca,
        Finset.sort_insert (· ≤ ·) (fun x hx ↦ (hc x hx).le) hcu, List.map_cons, List.prod_cons,
        List.map_cons, List.prod_cons, ← mul_assoc,
        eq_neg_of_add_eq_zero_left (ι_add_mul_swap (R := R) (b a) (b c)), neg_mul, mul_assoc,
        ih hau, hf, pow_succ, mul_smul_comm, mul_neg_one, neg_smul]

/-- **Ordered products over disjoint sets merge with the reordering sign**:
`b_s b_t = reorderSign s t • b_{s ∪ t}`. -/
theorem list_prod_sort_mul_list_prod_sort (b : K → V) {s t : Finset K} (hst : Disjoint s t) :
    (s.sort.map fun m ↦ ι R (b m)).prod * (t.sort.map fun m ↦ ι R (b m)).prod =
      (reorderSign s t : R) • ((s ∪ t).sort.map fun m ↦ ι R (b m)).prod := by
  induction s using Finset.induction_on_min with
  | empty => simp [reorderSign]
  | insert a s ha ih =>
    have has : a ∉ s := fun h ↦ lt_irrefl _ (ha a h)
    have hat : a ∉ t := Finset.disjoint_left.1 hst (Finset.mem_insert_self a s)
    have hst' : Disjoint s t := Finset.disjoint_of_subset_left (Finset.subset_insert a s) hst
    have hast : a ∉ s ∪ t := by
      rw [Finset.mem_union, not_or]
      exact ⟨has, hat⟩
    have hf : (s ∪ t).filter (· < a) = t.filter (· < a) := by
      rw [Finset.filter_union, Finset.filter_eq_empty_iff.2 fun x hx ↦ not_lt.2 (ha x hx).le,
        Finset.empty_union]
    have hr : reorderSign (insert a s) t =
        reorderSign s t * (-1 : R) ^ (t.filter (· < a)).card := by
      rw [reorderSign, reorderSign, Finset.prod_insert has, mul_comm]
    rw [Finset.sort_insert (· ≤ ·) (fun x hx ↦ (ha x hx).le) has, List.map_cons, List.prod_cons,
      mul_assoc, ih hst', mul_smul_comm, ι_mul_list_prod_sort_eq b hast, hf, smul_smul,
      ← Finset.insert_union, hr]

/-- A central cut monomial passes the next reversed monomial:
`(ᵗA₁ B₁) (ᵗA₂ B₂) = ᵗ(A₁ A₂) (B₁ B₂)` when `ᵗA₁ B₁` is central. -/
theorem reverse_mul_mul_reverse_mul_of_mem_center {A₁ A₂ B₁ B₂ : ExteriorAlgebra R V}
    (h : CliffordAlgebra.reverse A₁ * B₁ ∈ Subalgebra.center R (ExteriorAlgebra R V)) :
    CliffordAlgebra.reverse A₁ * B₁ * (CliffordAlgebra.reverse A₂ * B₂) =
      CliffordAlgebra.reverse (A₁ * A₂) * (B₁ * B₂) := by
  rw [CliffordAlgebra.reverse.map_mul, ← mul_assoc (CliffordAlgebra.reverse A₁ * B₁),
    ← Subalgebra.mem_center_iff.1 h (CliffordAlgebra.reverse A₂)]
  simp only [mul_assoc]

/-- **Two cut monomials on disjoint sets**, the first of even degree:
`(ᵗa_{t₁} b_{s₁}) (ᵗa_{t₂} b_{s₂}) = r(t₁, t₂) r(s₁, s₂) ᵗa_{t₁ ∪ t₂} b_{s₁ ∪ s₂}`. -/
theorem reverse_mul_mul_reverse_mul_eq (a b : K → V) {s₁ t₁ s₂ t₂ : Finset K}
    (hs : Disjoint s₁ s₂) (ht : Disjoint t₁ t₂) (h₁ : Even (t₁.card + s₁.card)) :
    CliffordAlgebra.reverse ((t₁.sort.map fun m ↦ ι R (a m)).prod) *
        (s₁.sort.map fun m ↦ ι R (b m)).prod *
        (CliffordAlgebra.reverse ((t₂.sort.map fun m ↦ ι R (a m)).prod) *
          (s₂.sort.map fun m ↦ ι R (b m)).prod) =
      (reorderSign t₁ t₂ * reorderSign s₁ s₂ : R) •
        (CliffordAlgebra.reverse (((t₁ ∪ t₂).sort.map fun m ↦ ι R (a m)).prod) *
          ((s₁ ∪ s₂).sort.map fun m ↦ ι R (b m)).prod) := by
  have hc := reverse_list_prod_mul_list_prod_mem_center (R := R) (t₁.sort.map a) (s₁.sort.map b)
    (by simpa only [List.length_map, Finset.length_sort] using h₁)
  simp only [List.map_map, Function.comp_def] at hc
  rw [reverse_mul_mul_reverse_mul_of_mem_center hc, list_prod_sort_mul_list_prod_sort a ht,
    list_prod_sort_mul_list_prod_sort b hs, map_smul, smul_mul_smul_comm]

/-- **A double sum over the pairs `(⊆ Λ, ⊆ Λᶜ)` is a sum over the subsets**: if `h s₁ s₂ ≠ 0` only
for `s₁ ⊆ Λ` and `s₂` disjoint from `Λ`, then `∑_{s₁, s₂} h s₁ s₂ = ∑_s h (s ∩ Λ) (s \ Λ)`. -/
theorem sum_sum_eq_sum_inter_sdiff {β : Type*} [AddCommMonoid β] [Fintype K] (Λ : Finset K)
    (h : Finset K → Finset K → β) (hh : ∀ s₁ s₂, h s₁ s₂ ≠ 0 → s₁ ⊆ Λ ∧ Disjoint s₂ Λ) :
    ∑ s₁, ∑ s₂, h s₁ s₂ = ∑ s, h (s ∩ Λ) (s \ Λ) := by
  rw [← Finset.sum_product' (f := h)]
  symm
  refine Finset.sum_bij_ne_zero (fun s _ _ ↦ (s ∩ Λ, s \ Λ))
    (fun _ _ _ ↦ Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩) ?_ ?_
    (fun _ _ _ ↦ rfl)
  · intro s _ _ s' _ _ he
    simp only [Prod.mk.injEq] at he
    rw [← Finset.sdiff_union_inter s Λ, ← Finset.sdiff_union_inter s' Λ, he.1, he.2]
  · intro p _ hp
    obtain ⟨h1, h2⟩ := hh p.1 p.2 hp
    have e1 : (p.1 ∪ p.2) ∩ Λ = p.1 := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hx, hxΛ⟩ ↦ hx.resolve_right fun hx2 ↦ Finset.disjoint_left.1 h2 hx2 hxΛ,
        fun hx ↦ ⟨Or.inl hx, h1 hx⟩⟩
    have e2 : (p.1 ∪ p.2) \ Λ = p.2 := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨hx, hxΛ⟩ ↦ hx.resolve_left fun hx1 ↦ hxΛ (h1 hx1),
        fun hx ↦ ⟨Or.inr hx, Finset.disjoint_left.1 h2 hx⟩⟩
    refine ⟨p.1 ∪ p.2, Finset.mem_univ _, ?_, ?_⟩
    · rw [e1, e2]
      exact hp
    · rw [e1, e2]

/-- **The Fock tensor product with the reordering sign** of a matrix `T` on the subsets of `Λ`
and a matrix `M` on the subsets of its complement:
`(T ⊗_Λ M) s t = r_Λ(s) r_Λ(t) T (s ∩ Λ) (t ∩ Λ) M (s \ Λ) (t \ Λ)`, with
`r_Λ(s) = reorderSign (s ∩ Λ) (s \ Λ)` ([LP1, the tensor inclusion with the reordering sign]). -/
def fockTensor (Λ : Finset K) (T M : Matrix (Finset K) (Finset K) R) :
    Matrix (Finset K) (Finset K) R :=
  Matrix.of fun s t ↦ reorderSign (s ∩ Λ) (s \ Λ) * reorderSign (t ∩ Λ) (t \ Λ) *
    (T (s ∩ Λ) (t ∩ Λ) * M (s \ Λ) (t \ Λ))

theorem fockTensor_transpose (Λ : Finset K) (T M : Matrix (Finset K) (Finset K) R) :
    (fockTensor Λ T M)ᵀ = fockTensor Λ Tᵀ Mᵀ := by
  ext s t
  simp only [transpose_apply, fockTensor, of_apply]
  ring

/-- **Diagonal weights of the modes factor through the Fock tensor product**: for
`D = diag(∏_{m ∈ s} dₘ)`, `(D T D) ⊗_Λ (D M D) = D (T ⊗_Λ M) D`. -/
theorem fockTensor_diagonal_mul_mul_diagonal [Fintype K] (Λ : Finset K)
    (T M : Matrix (Finset K) (Finset K) R) (d : K → R) :
    fockTensor Λ (diagonal (fun s ↦ ∏ m ∈ s, d m) * T * diagonal fun s ↦ ∏ m ∈ s, d m)
        (diagonal (fun s ↦ ∏ m ∈ s, d m) * M * diagonal fun s ↦ ∏ m ∈ s, d m) =
      diagonal (fun s ↦ ∏ m ∈ s, d m) * fockTensor Λ T M * diagonal fun s ↦ ∏ m ∈ s, d m := by
  ext s t
  simp only [fockTensor, of_apply, mul_diagonal, diagonal_mul]
  rw [← Finset.prod_inter_mul_prod_sdiff s Λ d, ← Finset.prod_inter_mul_prod_sdiff t Λ d]
  ring

theorem fockTensor_diagonal_mul [Fintype K] (Λ : Finset K) (T M : Matrix (Finset K) (Finset K) R)
    (d : K → R) :
    fockTensor Λ (diagonal (fun s ↦ ∏ m ∈ s, d m) * T) (diagonal (fun s ↦ ∏ m ∈ s, d m) * M) =
      diagonal (fun s ↦ ∏ m ∈ s, d m) * fockTensor Λ T M := by
  ext s t
  simp only [fockTensor, of_apply, diagonal_mul]
  rw [← Finset.prod_inter_mul_prod_sdiff s Λ d]
  ring

theorem fockTensor_mul_diagonal [Fintype K] (Λ : Finset K) (T M : Matrix (Finset K) (Finset K) R)
    (d : K → R) :
    fockTensor Λ (T * diagonal (fun s ↦ ∏ m ∈ s, d m)) (M * diagonal (fun s ↦ ∏ m ∈ s, d m)) =
      fockTensor Λ T M * diagonal (fun s ↦ ∏ m ∈ s, d m) := by
  ext s t
  simp only [fockTensor, of_apply, mul_diagonal]
  rw [← Finset.prod_inter_mul_prod_sdiff t Λ d]
  ring

/-- **The Fock tensor product preserves parity**: if `T` and `M` have entries only between
subsets of equal parity, so has `T ⊗_Λ M`. -/
theorem even_of_fockTensor_ne_zero (Λ : Finset K) {T M : Matrix (Finset K) (Finset K) R}
    (hT : ∀ s t, T s t ≠ 0 → Even (t.card + s.card))
    (hM : ∀ s t, M s t ≠ 0 → Even (t.card + s.card)) {s t : Finset K}
    (h : fockTensor Λ T M s t ≠ 0) : Even (t.card + s.card) := by
  simp only [fockTensor, of_apply] at h
  have h1 := hT _ _ fun h0 ↦ h (by rw [h0]; ring)
  have h2 := hM _ _ fun h0 ↦ h (by rw [h0]; ring)
  rw [← Finset.card_inter_add_card_sdiff t Λ, ← Finset.card_inter_add_card_sdiff s Λ]
  have h3 := h1.add h2
  rwa [show (t ∩ Λ).card + (s ∩ Λ).card + ((t \ Λ).card + (s \ Λ).card) =
    (t ∩ Λ).card + (t \ Λ).card + ((s ∩ Λ).card + (s \ Λ).card) by ring] at h3

/-- **The cut element of a parity-preserving matrix is central.** -/
theorem commute_cutElement {T : Matrix (Finset K) (Finset K) R} [Fintype K]
    (hT : ∀ s t, T s t ≠ 0 → Even (t.card + s.card)) (a b : K → V) (y : ExteriorAlgebra R V) :
    Commute (∑ s, ∑ t, T s t • (CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι R (a m)).prod) *
      (s.sort.map fun m ↦ ι R (b m)).prod)) y := by
  refine Commute.sum_left _ _ _ fun s _ ↦ Commute.sum_left _ _ _ fun t _ ↦ ?_
  by_cases h : T s t = 0
  · rw [h, zero_smul]
    exact Commute.zero_left y
  · have hc := reverse_list_prod_mul_list_prod_mem_center (R := R) (t.sort.map a)
      (s.sort.map b) (by simpa only [List.length_map, Finset.length_sort] using hT s t h)
    simp only [List.map_map, Function.comp_def] at hc
    exact Commute.smul_left ((Subalgebra.mem_center_iff.1 hc y).symm) _

omit [LinearOrder K] in
/-- A finite crossing sum is central. -/
theorem commute_sum_smul_ι_mul_ι (u : Finset K) (c : K → R) (a b : K → V)
    (y : ExteriorAlgebra R V) :
    Commute (∑ m ∈ u, c m • (ι R (a m) * ι R (b m))) y :=
  Commute.sum_left _ _ _ fun m _ ↦
    Commute.smul_left ((Subalgebra.mem_center_iff.1 (ι_mul_ι_mem_center (a m) (b m)) y).symm) _

/-- **The product of the cut elements of matrices on disjoint sets of modes is the cut element of
their Fock tensor product**: for `T` supported on the subsets of `Λ` with entries only between
subsets of equal parity and `M` supported on the subsets of `Λᶜ`,
`(∑ T s t ᵗa_t b_s) (∑ M s t ᵗa_t b_s) = ∑ (T ⊗_Λ M) s t ᵗa_t b_s`. -/
theorem cutElement_mul_cutElement_eq_cutElement_fockTensor [Fintype K] (Λ : Finset K)
    {T M : Matrix (Finset K) (Finset K) R}
    (hT : ∀ s t, T s t ≠ 0 → s ⊆ Λ ∧ t ⊆ Λ ∧ Even (t.card + s.card))
    (hM : ∀ s t, M s t ≠ 0 → Disjoint s Λ ∧ Disjoint t Λ) (a b : K → V) :
    (∑ s, ∑ t, T s t • (CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι R (a m)).prod) *
        (s.sort.map fun m ↦ ι R (b m)).prod)) *
      (∑ s, ∑ t, M s t • (CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι R (a m)).prod) *
        (s.sort.map fun m ↦ ι R (b m)).prod)) =
      ∑ s, ∑ t, fockTensor Λ T M s t • (CliffordAlgebra.reverse
        ((t.sort.map fun m ↦ ι R (a m)).prod) * (s.sort.map fun m ↦ ι R (b m)).prod) := by
  set X := fun s t : Finset K ↦ CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι R (a m)).prod) *
    (s.sort.map fun m ↦ ι R (b m)).prod
  set F := fun s₁ s₂ t₁ t₂ ↦ (T s₁ t₁ * M s₂ t₂) • (X s₁ t₁ * X s₂ t₂)
  have hF (s₁ s₂ t₁ t₂) (hne : F s₁ s₂ t₁ t₂ ≠ 0) : T s₁ t₁ ≠ 0 ∧ M s₂ t₂ ≠ 0 := by
    refine ⟨fun h0 ↦ hne ?_, fun h0 ↦ hne ?_⟩ <;> simp only [F, h0, zero_mul, mul_zero, zero_smul]
  calc (∑ s, ∑ t, T s t • X s t) * (∑ s, ∑ t, M s t • X s t)
      = ∑ s₁, ∑ s₂, ∑ t₁, ∑ t₂, F s₁ s₂ t₁ t₂ := by
        simp only [F, Finset.sum_mul_sum, smul_mul_smul_comm]
    _ = ∑ s, ∑ t₁, ∑ t₂, F (s ∩ Λ) (s \ Λ) t₁ t₂ := by
        refine sum_sum_eq_sum_inter_sdiff Λ _ fun s₁ s₂ hne ↦ ?_
        obtain ⟨t₁, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        obtain ⟨t₂, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        obtain ⟨h1, h2⟩ := hF _ _ _ _ hne
        exact ⟨(hT _ _ h1).1, (hM _ _ h2).1⟩
    _ = ∑ s, ∑ t, F (s ∩ Λ) (s \ Λ) (t ∩ Λ) (t \ Λ) := by
        refine Finset.sum_congr rfl fun s _ ↦ sum_sum_eq_sum_inter_sdiff Λ _ fun t₁ t₂ hne ↦ ?_
        obtain ⟨h1, h2⟩ := hF _ _ _ _ hne
        exact ⟨(hT _ _ h1).2.1, (hM _ _ h2).2⟩
    _ = _ := by
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases h0 : T (s ∩ Λ) (t ∩ Λ) = 0
        · simp only [F, fockTensor, of_apply, h0, zero_mul, mul_zero, zero_smul]
        · have hX := reverse_mul_mul_reverse_mul_eq (R := R) a b (s₁ := s ∩ Λ) (t₁ := t ∩ Λ)
            (s₂ := s \ Λ) (t₂ := t \ Λ) (Finset.disjoint_sdiff_inter s Λ).symm
            (Finset.disjoint_sdiff_inter t Λ).symm (hT _ _ h0).2.2
          rw [Finset.union_comm (t ∩ Λ), Finset.sdiff_union_inter, Finset.union_comm (s ∩ Λ),
            Finset.sdiff_union_inter] at hX
          simp only [F, X, fockTensor, of_apply]
          rw [hX, smul_smul]
          congr 1
          ring

/-- **The cut element of a diagonal matrix of subset products is the crossing exponential**:
`∑_{s,t} diag(∏_{m ∈ s} c m) s t ᵗa_t b_s = exp (∑ₘ cₘ ι(aₘ) ι(bₘ))`. -/
theorem sum_diagonal_smul_reverse_mul_eq_exp [Fintype K] [Algebra ℚ R]
    [Module ℚ (ExteriorAlgebra R V)] (c : K → R) (a b : K → V) :
    ∑ s, ∑ t, (diagonal fun I : Finset K ↦ ∏ m ∈ I, c m) s t •
        (CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι R (a m)).prod) *
          (s.sort.map fun m ↦ ι R (b m)).prod) =
      IsNilpotent.exp (∑ m, c m • (ι R (a m) * ι R (b m))) := by
  rw [exp_sum_smul_ι_mul_ι, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single s (fun t _ ht ↦ by rw [diagonal_apply_ne _ (Ne.symm ht), zero_smul])
    (fun h ↦ absurd (Finset.mem_univ _) h), diagonal_apply_eq]

/-- **Localization of an insertion** ([LP1, proof of prop:diag-coordinate-insertions]): the cut
element of a parity-preserving matrix `T` on the subsets of the local modes `Λ`, times the
crossing exponential of the other modes, is the cut element of `T ⊗_Λ diag(∏_{m ∈ s} cₘ)`. -/
theorem cutElement_mul_exp_eq_cutElement_fockTensor [Fintype K] [Algebra ℚ R]
    [Module ℚ (ExteriorAlgebra R V)] (Λ : Finset K) {T : Matrix (Finset K) (Finset K) R}
    (hT : ∀ s t, T s t ≠ 0 → s ⊆ Λ ∧ t ⊆ Λ ∧ Even (t.card + s.card)) (c : K → R)
    (a b : K → V) :
    (∑ s, ∑ t, T s t • (CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι R (a m)).prod) *
        (s.sort.map fun m ↦ ι R (b m)).prod)) *
      IsNilpotent.exp (∑ m ∈ Λᶜ, c m • (ι R (a m) * ι R (b m))) =
      ∑ s, ∑ t, fockTensor Λ T (diagonal fun I ↦ ∏ m ∈ I, if m ∈ Λ then 0 else c m) s t •
        (CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι R (a m)).prod) *
          (s.sort.map fun m ↦ ι R (b m)).prod) := by
  have he : ∑ m ∈ Λᶜ, c m • (ι R (a m) * ι R (b m)) =
      ∑ m, (if m ∈ Λ then 0 else c m) • (ι R (a m) * ι R (b m)) := by
    rw [← Finset.sum_compl_add_sum Λ, Finset.sum_eq_zero (s := Λ) fun m hm ↦ by
      simp only [hm, ↓reduceIte, zero_smul], add_zero]
    exact Finset.sum_congr rfl fun m hm ↦ by simp only [Finset.mem_compl.1 hm, ↓reduceIte]
  rw [he, ← sum_diagonal_smul_reverse_mul_eq_exp]
  refine cutElement_mul_cutElement_eq_cutElement_fockTensor Λ hT (fun s t h ↦ ?_) a b
  have hst : s = t := by
    by_contra hne
    exact h (diagonal_apply_ne _ hne)
  subst hst
  have hdis : Disjoint s Λ := Finset.disjoint_left.2 fun m hms hmΛ ↦ h (by
    rw [diagonal_apply_eq]
    exact Finset.prod_eq_zero hms (by simp only [hmΛ, ↓reduceIte]))
  exact ⟨hdis, hdis⟩

/-- **Localization of an insertion read with the true crossing weights** ([LP1, proof of
prop:diag-coordinate-insertions]): the crossing weights `cₘ = dₘ² σₘ ζₘ`. An insertion on the
modes `Λ` is the cut element of `(D_d D_σ Φ D_d)ᵀ` times the factor `e^{S^×(Λ)}`, which removes
the crossing weights on the local modes. Times the full crossing exponential, it is the cut
element of `(D_d D_σ (Φ ⊗_Λ diag(∏_{m ∉ Λ} ζₘ)) D_d)ᵀ`, with `D_x = diag(∏_{m ∈ s} xₘ)`. -/
theorem cutElement_mul_exp_neg_mul_exp_eq [Fintype K] [Algebra ℚ R]
    [Module ℚ (ExteriorAlgebra R V)] (Λ : Finset K) {Φ : Matrix (Finset K) (Finset K) R}
    (hΦ : ∀ s t, Φ s t ≠ 0 → s ⊆ Λ ∧ t ⊆ Λ ∧ Even (t.card + s.card)) {c : K → R} (d σ ζ : K → R)
    (hc : ∀ m, c m = d m * d m * σ m * ζ m) (a b : K → V) :
    (∑ s, ∑ t, (diagonal (fun I ↦ ∏ m ∈ I, d m) * (diagonal (fun I ↦ ∏ m ∈ I, σ m) * Φ) *
        diagonal (fun I ↦ ∏ m ∈ I, d m))ᵀ s t •
        (CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι R (a m)).prod) *
          (s.sort.map fun m ↦ ι R (b m)).prod)) *
      (IsNilpotent.exp (-∑ m ∈ Λ, c m • (ι R (a m) * ι R (b m))) *
        IsNilpotent.exp (∑ m, c m • (ι R (a m) * ι R (b m)))) =
      ∑ s, ∑ t, (diagonal (fun I ↦ ∏ m ∈ I, d m) * (diagonal (fun I ↦ ∏ m ∈ I, σ m) *
          fockTensor Λ Φ (diagonal fun I ↦ ∏ m ∈ I, if m ∈ Λ then 0 else ζ m)) *
          diagonal (fun I ↦ ∏ m ∈ I, d m))ᵀ s t •
        (CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι R (a m)).prod) *
          (s.sort.map fun m ↦ ι R (b m)).prod) := by
  have hnil (u : Finset K) : IsNilpotent (∑ m ∈ u, c m • (ι R (a m) * ι R (b m))) :=
    isNilpotent_sum_smul_ι_mul_ι u c a b
  have hexp : IsNilpotent.exp (-∑ m ∈ Λ, c m • (ι R (a m) * ι R (b m))) *
      IsNilpotent.exp (∑ m, c m • (ι R (a m) * ι R (b m))) =
      IsNilpotent.exp (∑ m ∈ Λᶜ, c m • (ι R (a m) * ι R (b m))) := by
    rw [← Finset.sum_add_sum_compl Λ (fun m ↦ c m • (ι R (a m) * ι R (b m))),
      IsNilpotent.exp_add_of_commute (commute_sum_smul_ι_mul_ι _ _ _ _ _) (hnil _) (hnil _),
      ← mul_assoc, IsNilpotent.exp_neg_mul_exp_self (hnil _), one_mul]
  have hT : ∀ s t, (diagonal (fun I ↦ ∏ m ∈ I, d m) * (diagonal (fun I ↦ ∏ m ∈ I, σ m) * Φ) *
      diagonal (fun I ↦ ∏ m ∈ I, d m))ᵀ s t ≠ 0 → s ⊆ Λ ∧ t ⊆ Λ ∧ Even (t.card + s.card) := by
    intro s t h
    simp only [transpose_apply, mul_diagonal, diagonal_mul] at h
    obtain ⟨h1, h2, h3⟩ := hΦ t s fun h0 ↦ h (by rw [h0]; ring)
    exact ⟨h2, h1, by rwa [add_comm]⟩
  have hZ : (diagonal fun I ↦ ∏ m ∈ I, if m ∈ Λ then 0 else c m) =
      diagonal (fun I ↦ ∏ m ∈ I, d m) * (diagonal (fun I ↦ ∏ m ∈ I, σ m) *
        diagonal fun I ↦ ∏ m ∈ I, if m ∈ Λ then 0 else ζ m) * diagonal (fun I ↦ ∏ m ∈ I, d m) := by
    simp only [diagonal_mul_diagonal]
    congr 1
    funext I
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    by_cases hm : m ∈ Λ
    · simp only [hm, ↓reduceIte, mul_zero, zero_mul]
    · simp only [hm, ↓reduceIte, hc]
      ring
  have hZt := congrArg transpose hZ
  rw [diagonal_transpose] at hZt
  have hmat : fockTensor Λ (diagonal (fun I ↦ ∏ m ∈ I, d m) *
      (diagonal (fun I ↦ ∏ m ∈ I, σ m) * Φ) * diagonal (fun I ↦ ∏ m ∈ I, d m))ᵀ
      (diagonal (fun I ↦ ∏ m ∈ I, d m) * (diagonal (fun I ↦ ∏ m ∈ I, σ m) *
        diagonal fun I ↦ ∏ m ∈ I, if m ∈ Λ then 0 else ζ m) * diagonal (fun I ↦ ∏ m ∈ I, d m)) =
      (diagonal (fun I ↦ ∏ m ∈ I, d m) * (diagonal (fun I ↦ ∏ m ∈ I, σ m) *
        fockTensor Λ Φ (diagonal fun I ↦ ∏ m ∈ I, if m ∈ Λ then 0 else ζ m)) *
        diagonal (fun I ↦ ∏ m ∈ I, d m))ᵀ := by
    rw [← fockTensor_diagonal_mul, ← fockTensor_diagonal_mul_mul_diagonal, fockTensor_transpose,
      hZt.symm.trans hZ]
  rw [hexp, cutElement_mul_exp_eq_cutElement_fockTensor Λ hT c a b, hZ, hmat]

/-! ### Relabelling the modes along an embedding -/

section Relabel

variable {I : Type*} [LinearOrder I]

/-- **The inversion sign of an embedding on a set** of modes,
`∏_{x ∈ t} (-1)^{#{y ∈ t | x < y, e y < e x}}`: the sign of reordering the ordered product over
`t` into the ordered product over `e(t)` (`list_prod_sort_comp_eq`). -/
def invSign (e : I ↪ K) (t : Finset I) : R :=
  ∏ x ∈ t, (-1) ^ (t.filter fun y ↦ x < y ∧ e y < e x).card

/-- **An ordered product along an embedding is reordered with the inversion sign**:
`∏_{m ∈ t} ι(b (e m)) = invSign e t • ∏_{y ∈ e(t)} ι(b y)`. -/
theorem list_prod_sort_comp_eq (e : I ↪ K) (b : K → V) (t : Finset I) :
    (t.sort.map fun m ↦ ι R (b (e m))).prod =
      (invSign e t : R) • ((t.map e).sort.map fun y ↦ ι R (b y)).prod := by
  induction t using Finset.induction_on_min with
  | empty => simp [invSign]
  | insert a t ha ih =>
    have has : a ∉ t := fun h ↦ lt_irrefl _ (ha a h)
    have hea : e a ∉ t.map e := fun h ↦ has ((Finset.mem_map' e).1 h)
    have h1 : (insert a t).filter (fun y ↦ a < y ∧ e y < e a) = t.filter fun y ↦ e y < e a := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hy, hlt, hy'⟩
        · exact absurd hlt (lt_irrefl _)
        · exact ⟨hy, hy'⟩
      · rintro ⟨hy, hy'⟩
        exact ⟨Or.inr hy, ha y hy, hy'⟩
    have h2 (x : I) (hx : x ∈ t) : (insert a t).filter (fun y ↦ x < y ∧ e y < e x) =
        t.filter fun y ↦ x < y ∧ e y < e x := by
      rw [Finset.filter_insert]
      simp only [lt_asymm (ha x hx), false_and, ↓reduceIte]
    have h3 : ((t.map e).filter (· < e a)).card = (t.filter fun y ↦ e y < e a).card := by
      simp only [Finset.filter_map, Finset.card_map, Function.comp_def]
    have hr : invSign e (insert a t) =
        (-1 : R) ^ (t.filter fun y ↦ e y < e a).card * invSign e t := by
      rw [invSign, Finset.prod_insert has, h1, invSign]
      exact congrArg _ (Finset.prod_congr rfl fun x hx ↦ by rw [h2 x hx])
    rw [Finset.sort_insert (· ≤ ·) (fun x hx ↦ (ha x hx).le) has, List.map_cons, List.prod_cons,
      ih, mul_smul_comm, ι_mul_list_prod_sort_eq b hea, h3, smul_smul, Finset.map_insert, hr,
      mul_comm ((-1 : R) ^ _)]

/-- **The relabelled matrix** of a matrix `T` on the subsets of `I` along an embedding
`e : I ↪ K`: `fockMap e T (e(s)) (e(t)) = invSign e s · invSign e t · T s t`, and `0` off the
subsets of `e(I)` (`fockMap_map_map`, `fockMap_eq_zero_left`, `fockMap_eq_zero_right`). -/
def fockMap [Fintype I] (e : I ↪ K) (T : Matrix (Finset I) (Finset I) R) :
    Matrix (Finset K) (Finset K) R :=
  Matrix.of fun S U ↦ ∑ s, ∑ t,
    if s.map e = S then (if t.map e = U then invSign e s * invSign e t * T s t else 0) else 0

theorem fockMap_map_map [Fintype I] (e : I ↪ K) (T : Matrix (Finset I) (Finset I) R)
    (s t : Finset I) :
    fockMap e T (s.map e) (t.map e) = invSign e s * invSign e t * T s t := by
  simp only [fockMap, of_apply, (Finset.map_injective e).eq_iff]
  refine (Finset.sum_eq_single_of_mem s (Finset.mem_univ s) fun s' _ hs' ↦
    Finset.sum_eq_zero fun t' _ ↦ ?_).trans ((Finset.sum_eq_single_of_mem t (Finset.mem_univ t)
      fun t' _ ht' ↦ ?_).trans ?_)
  · simp [hs']
  · simp [ht']
  · simp

theorem fockMap_eq_zero_left [Fintype I] (e : I ↪ K) (T : Matrix (Finset I) (Finset I) R)
    {S : Finset K} (hS : ∀ s : Finset I, s.map e ≠ S) (U : Finset K) : fockMap e T S U = 0 :=
  Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ by simp only [hS s, ↓reduceIte]

theorem fockMap_eq_zero_right [Fintype I] (e : I ↪ K) (T : Matrix (Finset I) (Finset I) R)
    (S : Finset K) {U : Finset K} (hU : ∀ t : Finset I, t.map e ≠ U) : fockMap e T S U = 0 :=
  Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ by
    simp only [hU t, ↓reduceIte, ite_self]

/-- **The support of a relabelled matrix**: its nonzero entries are at `(e(s), e(t))` with
`T s t ≠ 0`. -/
theorem exists_of_fockMap_ne_zero [Fintype I] {e : I ↪ K} {T : Matrix (Finset I) (Finset I) R}
    {S U : Finset K} (h : fockMap e T S U ≠ 0) :
    ∃ s t, s.map e = S ∧ t.map e = U ∧ T s t ≠ 0 := by
  by_contra hne
  refine h (Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_)
  split_ifs with h1 h2 <;> first | rfl |
    exact mul_eq_zero_of_right _ (not_ne_iff.1 fun h' ↦ hne ⟨s, t, h1, h2, h'⟩)

/-- **The cut element along an embedding of the modes** is the cut element of the relabelled
matrix: `∑ T s t ᵗ(a ∘ e)_t (b ∘ e)_s = ∑ fockMap e T S U ᵗa_U b_S`. -/
theorem cutElement_comp_eq_cutElement_fockMap [Fintype I] [Fintype K] (e : I ↪ K)
    (T : Matrix (Finset I) (Finset I) R) (a b : K → V) :
    ∑ s, ∑ t, T s t • (CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι R (a (e m))).prod) *
        (s.sort.map fun m ↦ ι R (b (e m))).prod) =
      ∑ S, ∑ U, fockMap e T S U • (CliffordAlgebra.reverse ((U.sort.map fun y ↦ ι R (a y)).prod) *
        (S.sort.map fun y ↦ ι R (b y)).prod) := by
  refine Fintype.sum_of_injective (fun s ↦ s.map e) (Finset.map_injective e) _ _
    (fun S hS ↦ Finset.sum_eq_zero fun U _ ↦ ?_) (fun s ↦ ?_)
  · rw [fockMap_eq_zero_left e T (fun s hs ↦ hS ⟨s, hs⟩), zero_smul]
  · refine Fintype.sum_of_injective (fun t ↦ t.map e) (Finset.map_injective e) _ _
      (fun U hU ↦ by rw [fockMap_eq_zero_right e T _ (fun t ht ↦ hU ⟨t, ht⟩), zero_smul])
      (fun t ↦ ?_)
    rw [fockMap_map_map, list_prod_sort_comp_eq (R := R) e a, list_prod_sort_comp_eq (R := R) e b,
      map_smul, smul_mul_smul_comm, smul_smul]
    congr 1
    ring

/-- **Diagonal weights of the modes commute with the relabelling**: for
`D_d = diag(∏_{m ∈ S} dₘ)`, `fockMap e (D_{d ∘ e} T D_{d' ∘ e}) = D_d (fockMap e T) D_{d'}`. -/
theorem fockMap_diagonal_mul_mul_diagonal [Fintype I] [Fintype K] (e : I ↪ K)
    (T : Matrix (Finset I) (Finset I) R) (d d' : K → R) :
    fockMap e (diagonal (fun s ↦ ∏ m ∈ s, d (e m)) * T * diagonal fun s ↦ ∏ m ∈ s, d' (e m)) =
      diagonal (fun S ↦ ∏ m ∈ S, d m) * fockMap e T * diagonal fun S ↦ ∏ m ∈ S, d' m := by
  ext S U
  simp only [mul_diagonal, diagonal_mul]
  by_cases hS : ∃ s : Finset I, s.map e = S
  · by_cases hU : ∃ t : Finset I, t.map e = U
    · obtain ⟨s, rfl⟩ := hS
      obtain ⟨t, rfl⟩ := hU
      simp only [fockMap_map_map, mul_diagonal, diagonal_mul, Finset.prod_map]
      ring
    · push Not at hU
      rw [fockMap_eq_zero_right e _ _ hU, fockMap_eq_zero_right e _ _ hU, mul_zero, zero_mul]
  · push Not at hS
    rw [fockMap_eq_zero_left e _ hS, fockMap_eq_zero_left e _ hS, mul_zero, zero_mul]

theorem fockMap_transpose [Fintype I] (e : I ↪ K) (T : Matrix (Finset I) (Finset I) R) :
    fockMap e Tᵀ = (fockMap e T)ᵀ := by
  ext S U
  simp only [transpose_apply, fockMap, of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> ring

/-- **A linear map of the generators on a cut element**: `map f` sends the cut element of `T` on
the modes `a, b` to the cut element of `T` on the modes `f ∘ a, f ∘ b`. -/
theorem map_cutElement {V' : Type*} [AddCommGroup V'] [Module R V'] [Fintype I]
    (f : V →ₗ[R] V') (T : Matrix (Finset I) (Finset I) R) (a b : I → V) :
    map f (∑ s, ∑ t, T s t • (CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι R (a m)).prod) *
        (s.sort.map fun m ↦ ι R (b m)).prod)) =
      ∑ s, ∑ t, T s t • (CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι R (f (a m))).prod) *
        (s.sort.map fun m ↦ ι R (f (b m))).prod) := by
  simp only [map_sum, map_smul, map_mul, map_reverse, map_list_prod, List.map_map,
    Function.comp_def, map_apply_ι]

omit [LinearOrder I] in
/-- **A linear map of the generators on a crossing exponential**:
`map f (exp(-∑ cᵢ ι(aᵢ) ι(bᵢ))) = exp(-∑ cᵢ ι(f aᵢ) ι(f bᵢ))`. -/
theorem map_exp_neg_sum_smul_ι_mul_ι {V' : Type*} [AddCommGroup V'] [Module R V']
    [Module ℚ (ExteriorAlgebra R V)] [Module ℚ (ExteriorAlgebra R V')] (f : V →ₗ[R] V')
    (u : Finset I) (c : I → R) (a b : I → V) :
    map f (IsNilpotent.exp (-∑ i ∈ u, c i • (ι R (a i) * ι R (b i)))) =
      IsNilpotent.exp (-∑ i ∈ u, c i • (ι R (f (a i)) * ι R (f (b i)))) := by
  rw [IsNilpotent.map_exp (isNilpotent_sum_smul_ι_mul_ι u c a b).neg]
  simp only [map_neg, map_sum, map_smul, map_mul, map_apply_ι]

omit [AddCommGroup V] [Module R V] in
theorem list_prod_map_sort_eq_prod {M : Type*} [CommMonoid M] (f : K → M) (s : Finset K) :
    ((s.sort (· ≤ ·)).map f).prod = ∏ m ∈ s, f m := by
  rw [Finset.prod_eq_multiset_prod, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]

/-- **An ordered product of scaled generators**:
`∏_{m ∈ s} ι(cₘ aₘ) = (∏_{m ∈ s} cₘ) ∏_{m ∈ s} ι(aₘ)`. -/
theorem list_prod_sort_smul (c : K → R) (a : K → V) (s : Finset K) :
    (s.sort.map fun m ↦ ι R (c m • a m)).prod =
      (∏ m ∈ s, c m) • (s.sort.map fun m ↦ ι R (a m)).prod := by
  have h (l : List K) : (l.map fun m ↦ c m • ι R (a m)).prod =
      (l.map c).prod • (l.map fun m ↦ ι R (a m)).prod := by
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]
  simp only [map_smul]
  rw [h, list_prod_map_sort_eq_prod]

/-- **Exchanging the two sides of a cut monomial**: `ᵗa_t b_s = (-1)^{(|s|+|t|) choose 2} ᵗb_s a_t`,
both sides being `±` the reversal of the product of the `|s| + |t|` generators. -/
theorem reverse_mul_eq_smul_reverse_mul (a b : K → V) (s t : Finset K) :
    CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι R (a m)).prod) *
        (s.sort.map fun m ↦ ι R (b m)).prod =
      (-1 : R) ^ ((s.card + t.card).choose 2) •
        (CliffordAlgebra.reverse ((s.sort.map fun m ↦ ι R (b m)).prod) *
          (t.sort.map fun m ↦ ι R (a m)).prod) := by
  have hl (L : List V) : CliffordAlgebra.reverse (L.map (ι R)).prod =
      (-1 : R) ^ (L.length.choose 2) • (L.map (ι R)).prod := by
    have h := reverse_ιMulti (R := R) (fun i : Fin L.length ↦ L.get i)
    have hL : ιMulti R L.length (fun i : Fin L.length ↦ L.get i) = (L.map (ι R)).prod := by
      rw [ιMulti_apply]
      congr 1
      conv_rhs => rw [← List.ofFn_get L, List.map_ofFn]
      rfl
    rwa [hL] at h
  have ha : (t.sort.map fun m ↦ ι R (a m)) = (t.sort.map a).map (ι R) := by
    rw [List.map_map]; rfl
  have hb : (s.sort.map fun m ↦ ι R (b m)) = (s.sort.map b).map (ι R) := by
    rw [List.map_map]; rfl
  have hz : CliffordAlgebra.reverse ((s.sort.map fun m ↦ ι R (b m)).prod) *
      (t.sort.map fun m ↦ ι R (a m)).prod =
      (((s.sort.map b).reverse ++ t.sort.map a).map (ι R)).prod := by
    rw [hb, ha, CliffordAlgebra.reverse_prod_map_ι, List.map_append, List.prod_append,
      List.map_reverse]
  have hrev : CliffordAlgebra.reverse (CliffordAlgebra.reverse
      ((s.sort.map fun m ↦ ι R (b m)).prod) * (t.sort.map fun m ↦ ι R (a m)).prod) =
      CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι R (a m)).prod) *
        (s.sort.map fun m ↦ ι R (b m)).prod := by
    rw [CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_reverse]
  rw [← hrev, hz, hl]
  simp only [List.length_append, List.length_reverse, List.length_map, Finset.length_sort]

/-- **The swapped cut matrix** `(cutSwap T) s t = (-1)^{(|s| + |t|) choose 2} T t s`: the matrix of
a cut element with the two sides of the cut exchanged (`cutElement_swap`). -/
def cutSwap (T : Matrix (Finset K) (Finset K) R) : Matrix (Finset K) (Finset K) R :=
  Matrix.of fun s t ↦ (-1 : R) ^ ((s.card + t.card).choose 2) * T t s

/-- **Exchanging the sides of a cut element**: the cut element of `T` on the modes `a, b` is the
cut element of `cutSwap T` on the modes `b, a`. -/
theorem cutElement_swap [Fintype K] (T : Matrix (Finset K) (Finset K) R) (a b : K → V) :
    ∑ s, ∑ t, T s t • (CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι R (a m)).prod) *
        (s.sort.map fun m ↦ ι R (b m)).prod) =
      ∑ s, ∑ t, cutSwap T s t • (CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι R (b m)).prod) *
        (s.sort.map fun m ↦ ι R (a m)).prod) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [reverse_mul_eq_smul_reverse_mul, smul_smul, cutSwap, of_apply, add_comm t.card, mul_comm]

/-- **Scaled modes in a cut element**: the scalars of the modes enter the matrix as diagonal
weights, `∑ T s t ᵗ(c a)_t (d b)_s = ∑ (D_d T D_c) s t ᵗa_t b_s`. -/
theorem cutElement_smul [Fintype K] (T : Matrix (Finset K) (Finset K) R) (c d : K → R)
    (a b : K → V) :
    ∑ s, ∑ t, T s t • (CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι R (c m • a m)).prod) *
        (s.sort.map fun m ↦ ι R (d m • b m)).prod) =
      ∑ s, ∑ t, (diagonal (fun I ↦ ∏ m ∈ I, d m) * T * diagonal fun I ↦ ∏ m ∈ I, c m) s t •
        (CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι R (a m)).prod) *
          (s.sort.map fun m ↦ ι R (b m)).prod) := by
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [list_prod_sort_smul, list_prod_sort_smul, map_smul, smul_mul_smul_comm, smul_smul,
    mul_diagonal, diagonal_mul]
  congr 1
  ring

/-- **The inversion sign is a sign**: `invSign e t ² = 1`. -/
theorem invSign_mul_self (e : I ↪ K) (t : Finset I) : (invSign e t : R) * invSign e t = 1 := by
  rw [invSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun x _ ↦ by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

omit [LinearOrder I] in
/-- **The reordering sign is a sign**: `reorderSign s t ² = 1`. -/
theorem reorderSign_mul_self (s t : Finset K) : (reorderSign s t : R) * reorderSign s t = 1 := by
  rw [reorderSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun x _ ↦ by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

omit [LinearOrder I] in
theorem reorderSign_empty_right (s : Finset K) : (reorderSign s ∅ : R) = 1 := by
  simp [reorderSign]

end Relabel

end ExteriorAlgebra
