/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CutLocalization.Diagonal
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CutBlockCyclic

/-!
# Commutation of Fock operators on disjoint modes

The signed Fock tensor factors multiply as tensor factors. An even matrix on one set of
modes acts identically on any disjoint extra set; consequently its localisation commutes
with every operator localised on that extra set. The parity condition cancels the signs
from exchanging the two mode sets. The matrix laws hold over a commutative ring;
the crossing-exponential product law additionally uses rational scalars.
-/

@[expose] public section

open Finset Matrix
namespace ExteriorAlgebra
variable {R K : Type*} [CommRing R] [LinearOrder K]

/-- The reordering sign is multiplicative in a disjoint union of its first argument. -/
theorem reorderSign_union_left {s t : Finset K} (h : Disjoint s t) (u : Finset K) :
    (reorderSign (s ∪ t) u : R) = reorderSign s u * reorderSign t u := by
  simp only [reorderSign, Finset.prod_union h]

/-- The reordering sign is multiplicative in a disjoint union of its second argument. -/
theorem reorderSign_union_right (s : Finset K) {t u : Finset K} (h : Disjoint t u) :
    (reorderSign s (t ∪ u) : R) = reorderSign s t * reorderSign s u := by
  simp only [reorderSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), pow_add]

/-- The reordering sign is the product of the signs of the individual crossings. -/
theorem reorderSign_eq_prod (s t : Finset K) :
    (reorderSign s t : R) = ∏ a ∈ s, ∏ b ∈ t, if b < a then -1 else 1 := by
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [← Finset.prod_filter]
  simp only [Finset.prod_const]

/-- Exchanging two disjoint sets crosses each pair of modes once. -/
theorem reorderSign_mul_swap {s t : Finset K} (h : Disjoint s t) :
    (reorderSign s t : R) * reorderSign t s = (-1) ^ (s.card * t.card) := by
  have ht : (reorderSign t s : R) = ∏ a ∈ s, ∏ b ∈ t,
      if a < b then -1 else 1 := by
    rw [reorderSign_eq_prod]
    exact Finset.prod_comm
  rw [ht, reorderSign_eq_prod]
  calc (∏ a ∈ s, ∏ b ∈ t, if b < a then (-1 : R) else 1) *
        (∏ a ∈ s, ∏ b ∈ t, if a < b then -1 else 1) =
      ∏ a ∈ s, ∏ b ∈ t,
        (if b < a then (-1 : R) else 1) * (if a < b then -1 else 1) := by
          simp only [Finset.prod_mul_distrib]
    _ = ∏ a ∈ s, ∏ _b ∈ t, (-1 : R) := by
      refine Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr rfl fun b hb ↦ ?_
      have hne : a ≠ b := fun he ↦ Finset.disjoint_left.1 h ha (he.symm ▸ hb)
      rcases lt_or_gt_of_ne hne with hab | hab
      · simp [hab, not_lt_of_ge hab.le]
      · simp [hab, not_lt_of_ge hab.le]
    _ = (-1 : R) ^ (s.card * t.card) := by
      simp only [Finset.prod_const, ← pow_mul, Nat.mul_comm]

/-- An even total number of modes cancels the sign from exchanging the two factors. -/
theorem reorderSign_mul_eq_swap_of_even {a b c : Finset K}
    (hab : Disjoint a b) (hac : Disjoint a c) (hbc : Even (b.card + c.card)) :
    (reorderSign a b : R) * reorderSign a c = reorderSign b a * reorderSign c a := by
  have he : (reorderSign a b * reorderSign a c : R) *
      (reorderSign b a * reorderSign c a) = 1 := by
    calc _ = (reorderSign a b * reorderSign b a : R) *
        (reorderSign a c * reorderSign c a) := by ring
      _ = (-1 : R) ^ (a.card * b.card) * (-1 : R) ^ (a.card * c.card) := by
        rw [reorderSign_mul_swap hab, reorderSign_mul_swap hac]
      _ = 1 := by rw [← pow_add, ← Nat.mul_add]; exact (hbc.mul_left a.card).neg_one_pow
  linear_combination
    (reorderSign b a * reorderSign c a : R) * he -
    (reorderSign a b * reorderSign a c * reorderSign c a * reorderSign c a : R) *
      (reorderSign_mul_self (R := R) b a) -
    (reorderSign a b * reorderSign a c : R) * (reorderSign_mul_self (R := R) c a)

/-- Signed Fock tensor products associate when the first two mode sets are disjoint. -/
theorem fockTensor_assoc_of_disjoint {Λ Μ : Finset K} (hΛΜ : Disjoint Λ Μ)
    (T M N : Matrix (Finset K) (Finset K) R) :
    fockTensor (Λ ∪ Μ) (fockTensor Λ T M) N =
      fockTensor Λ T (fockTensor Μ M N) := by
  have ha (s : Finset K) : (s ∩ (Λ ∪ Μ)) ∩ Λ = s ∩ Λ := by
    ext x
    simp only [mem_inter, mem_union]
    tauto
  have hb (s : Finset K) : (s ∩ (Λ ∪ Μ)) \ Λ = s ∩ Μ := by
    ext x
    have hx : x ∈ Λ → x ∉ Μ := fun hΛ hΜ ↦ disjoint_left.1 hΛΜ hΛ hΜ
    simp only [mem_sdiff, mem_inter, mem_union]
    tauto
  have hc (s : Finset K) : (s \ Λ) ∩ Μ = s ∩ Μ := by
    ext x
    have hx : x ∈ Λ → x ∉ Μ := fun hΛ hΜ ↦ disjoint_left.1 hΛΜ hΛ hΜ
    simp only [mem_sdiff, mem_inter]
    tauto
  have hd (s : Finset K) : (s \ Λ) \ Μ = s \ (Λ ∪ Μ) := by
    ext x
    simp only [mem_sdiff, mem_union]
    tauto
  have hu (s : Finset K) : s \ Λ = (s ∩ Μ) ∪ (s \ (Λ ∪ Μ)) := by
    ext x
    have hx : x ∈ Λ → x ∉ Μ := fun hΛ hΜ ↦ disjoint_left.1 hΛΜ hΛ hΜ
    simp only [mem_sdiff, mem_inter, mem_union]
    tauto
  ext s t
  simp only [fockTensor, Matrix.of_apply, ha, hb, hc, hd]
  rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left,
    reorderSign_union_left
      (hΛΜ.mono Finset.inter_subset_right Finset.inter_subset_right),
    reorderSign_union_left
      (hΛΜ.mono Finset.inter_subset_right Finset.inter_subset_right), hu s, hu t,
    reorderSign_union_right _ (Finset.disjoint_sdiff.mono_left
      (Finset.inter_subset_right.trans Finset.subset_union_right)),
    reorderSign_union_right _ (Finset.disjoint_sdiff.mono_left
      (Finset.inter_subset_right.trans Finset.subset_union_right))]
  ring

variable [Fintype K]

/-- The two signed tensor factors multiply to the signed Fock tensor product. -/
theorem fockTensor_one_mul (Λ : Finset K) (T M : Matrix (Finset K) (Finset K) R) :
    fockTensor Λ T 1 * fockTensor Λ 1 M = fockTensor Λ T M := by
  ext s t
  let u := (t ∩ Λ) ∪ (s \ Λ)
  have hu₁ : u ∩ Λ = t ∩ Λ := by ext x; simp [u]; tauto
  have hu₂ : u \ Λ = s \ Λ := by ext x; simp [u]; tauto
  rw [Matrix.mul_apply, Finset.sum_eq_single u]
  · simp only [fockTensor, Matrix.of_apply, hu₁, hu₂, Matrix.one_apply, ite_true, mul_one, one_mul]
    linear_combination
      (reorderSign (s ∩ Λ) (s \ Λ) * reorderSign (t ∩ Λ) (t \ Λ) *
        T (s ∩ Λ) (t ∩ Λ) * M (s \ Λ) (t \ Λ) : R) *
        (reorderSign_mul_self (R := R) (t ∩ Λ) (s \ Λ))
  · intro b _ hb
    by_cases h₁ : s \ Λ = b \ Λ
    · have h₂ : b ∩ Λ ≠ t ∩ Λ := fun h ↦ hb (by
        dsimp [u]
        rw [← h, h₁, Finset.union_comm, Finset.sdiff_union_inter])
      simp only [fockTensor, Matrix.of_apply, Matrix.one_apply_ne h₂,
        zero_mul, mul_zero]
    · simp only [fockTensor, Matrix.of_apply, Matrix.one_apply_ne h₁, mul_zero, zero_mul]
  · simp



/-- The signed tensor factors multiply in either order. -/
theorem one_fockTensor_mul (Λ : Finset K) (T M : Matrix (Finset K) (Finset K) R) :
    fockTensor Λ 1 M * fockTensor Λ T 1 = fockTensor Λ T M := by
  have h := congrArg Matrix.transpose (fockTensor_one_mul Λ Tᵀ Mᵀ)
  simpa only [Matrix.transpose_mul, fockTensor_transpose, Matrix.transpose_transpose,
    Matrix.transpose_one] using h

/-- The two factors of one signed Fock tensor decomposition commute. -/
theorem commute_fockTensor_one (Λ : Finset K) (T M : Matrix (Finset K) (Finset K) R) :
    Commute (fockTensor Λ T 1) (fockTensor Λ 1 M) :=
  (fockTensor_one_mul Λ T M).trans (one_fockTensor_mul Λ T M).symm

omit [Fintype K] in
/-- An even Fock matrix is unchanged by tensoring with an identity on disjoint modes. -/
theorem fockTensor_one_left_of_disjoint {Λ Μ : Finset K} (hΛΜ : Disjoint Λ Μ)
    {U : Matrix (Finset K) (Finset K) R}
    (hU : ∀ s t, U s t ≠ 0 → Even (t.card + s.card)) :
    fockTensor Λ 1 (fockTensor Μ U 1) = fockTensor Μ U 1 := by
  ext s t
  have hsi : (s \ Λ) ∩ Μ = s ∩ Μ := by
    ext x
    have hd : x ∈ Λ → x ∉ Μ := fun hΛ hΜ ↦ Finset.disjoint_left.1 hΛΜ hΛ hΜ
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hti : (t \ Λ) ∩ Μ = t ∩ Μ := by
    ext x
    have hd : x ∈ Λ → x ∉ Μ := fun hΛ hΜ ↦ Finset.disjoint_left.1 hΛΜ hΛ hΜ
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  by_cases hout : s \ Μ = t \ Μ
  · have ha : s ∩ Λ = t ∩ Λ := by
      have he := congrArg (· ∩ Λ) hout
      have hs : (s \ Μ) ∩ Λ = s ∩ Λ := by
        ext x
        have hd : x ∈ Λ → x ∉ Μ := fun hΛ hΜ ↦ Finset.disjoint_left.1 hΛΜ hΛ hΜ
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have ht : (t \ Μ) ∩ Λ = t ∩ Λ := by
        ext x
        have hd : x ∈ Λ → x ∉ Μ := fun hΛ hΜ ↦ Finset.disjoint_left.1 hΛΜ hΛ hΜ
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        tauto
      exact hs.symm.trans (he.trans ht)
    have hc : (s \ Λ) \ Μ = (t \ Λ) \ Μ := by
      have he := congrArg (· \ Λ) hout
      simpa only [_root_.sdiff_sdiff_comm] using he
    have hs₁ : s \ Λ = (s ∩ Μ) ∪ ((s \ Λ) \ Μ) := by
      rw [← hsi, Finset.union_comm, Finset.sdiff_union_inter]
    have ht₁ : t \ Λ = (t ∩ Μ) ∪ ((s \ Λ) \ Μ) := by
      rw [hc, ← hti, Finset.union_comm, Finset.sdiff_union_inter]
    have hs₂ : s \ Μ = (s ∩ Λ) ∪ ((s \ Λ) \ Μ) := by
      ext x
      have hd : x ∈ Λ → x ∉ Μ := fun hΛ hΜ ↦ Finset.disjoint_left.1 hΛΜ hΛ hΜ
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    simp only [fockTensor, Matrix.of_apply, hsi, hti, ← ha, ← hc, ← hout,
      Matrix.one_apply, ite_true, mul_one, one_mul]
    by_cases hzero : U (s ∩ Μ) (t ∩ Μ) = 0
    · simp only [hzero, mul_zero]
    have hbc := hU _ _ hzero
    have hab : Disjoint (s ∩ Λ) (s ∩ Μ) :=
      hΛΜ.mono (Finset.inter_subset_right) (Finset.inter_subset_right)
    have hac : Disjoint (s ∩ Λ) (t ∩ Μ) :=
      hΛΜ.mono (Finset.inter_subset_right) (Finset.inter_subset_right)
    have hbc₁ : Disjoint (s ∩ Μ) ((s \ Λ) \ Μ) :=
      Finset.disjoint_sdiff.mono_left Finset.inter_subset_right
    have hbc₂ : Disjoint (t ∩ Μ) ((s \ Λ) \ Μ) :=
      Finset.disjoint_sdiff.mono_left Finset.inter_subset_right
    have hac₁ : Disjoint (s ∩ Λ) ((s \ Λ) \ Μ) :=
      (Finset.disjoint_sdiff.mono_left Finset.inter_subset_right).mono_right
        Finset.sdiff_subset
    have e₁ := (congrArg (reorderSign (R := R) (s ∩ Λ)) hs₁).trans
      (reorderSign_union_right _ hbc₁)
    have e₂ := (congrArg (reorderSign (R := R) (s ∩ Λ)) ht₁).trans
      (reorderSign_union_right _ hbc₂)
    have e₃ := (congrArg (reorderSign (R := R) (s ∩ Μ)) hs₂).trans
      (reorderSign_union_right _ hac₁)
    have e₄ := (congrArg (reorderSign (R := R) (t ∩ Μ)) hs₂).trans
      (reorderSign_union_right _ hac₁)
    rw [e₁, e₂, e₃, e₄]
    have hswap := reorderSign_mul_eq_swap_of_even (R := R) hab hac
      (by simpa only [Nat.add_comm] using hbc)
    linear_combination
      (reorderSign (s ∩ Λ) (s ∩ Μ) * reorderSign (s ∩ Λ) (t ∩ Μ) *
        reorderSign (s ∩ Μ) ((s \ Λ) \ Μ) * reorderSign (t ∩ Μ) ((s \ Λ) \ Μ) *
        U (s ∩ Μ) (t ∩ Μ) : R) *
          (reorderSign_mul_self (R := R) (s ∩ Λ) ((s \ Λ) \ Μ)) +
      (reorderSign (s ∩ Μ) ((s \ Λ) \ Μ) * reorderSign (t ∩ Μ) ((s \ Λ) \ Μ) *
        U (s ∩ Μ) (t ∩ Μ) : R) * hswap
  · have hne : s ∩ Λ ≠ t ∩ Λ ∨ (s \ Λ) \ Μ ≠ (t \ Λ) \ Μ := by
      by_contra h
      push Not at h
      apply hout
      ext x
      have he₁ := Finset.ext_iff.1 h.1 x
      have he₂ := Finset.ext_iff.1 h.2 x
      have hd : x ∈ Λ → x ∉ Μ := fun hΛ hΜ ↦ Finset.disjoint_left.1 hΛΜ hΛ hΜ
      simp only [Finset.mem_inter, Finset.mem_sdiff] at *
      tauto
    rcases hne with h | h <;>
      simp only [fockTensor, Matrix.of_apply, Matrix.one_apply_ne hout,
        Matrix.one_apply_ne h, mul_zero, zero_mul]

/-- Local operators on disjoint mode sets multiply into the signed tensor on their union.
Evenness of the second coefficient removes the sign of exchanging the two mode sets. -/
theorem fockTensor_mul_of_disjoint {Λ Μ : Finset K} (hΛΜ : Disjoint Λ Μ)
    (T : Matrix (Finset K) (Finset K) R) {U : Matrix (Finset K) (Finset K) R}
    (hU : ∀ s t, U s t ≠ 0 → Even (t.card + s.card)) :
    fockTensor Λ T 1 * fockTensor Μ U 1 =
      fockTensor (Λ ∪ Μ) (fockTensor Λ T U) 1 := by
  rw [← fockTensor_one_left_of_disjoint hΛΜ hU, fockTensor_one_mul,
    ← fockTensor_assoc_of_disjoint hΛΜ]

/-- An even operator on one mode set commutes with every operator on a disjoint mode set. -/
theorem commute_fockTensor_of_disjoint {Λ Μ : Finset K} (hΛΜ : Disjoint Λ Μ)
    (T : Matrix (Finset K) (Finset K) R) {U : Matrix (Finset K) (Finset K) R}
    (hU : ∀ s t, U s t ≠ 0 → Even (t.card + s.card)) :
    Commute (fockTensor Λ T 1) (fockTensor Μ U 1) := by
  have h := commute_fockTensor_one Λ T (fockTensor Μ U 1)
  rwa [fockTensor_one_left_of_disjoint hΛΜ hU] at h

omit [Fintype K] in
/-- Relabelling modes preserves the parity of every nonzero matrix entry. -/
theorem even_of_fockMap_ne_zero {I : Type*} [Fintype I] [LinearOrder I] (e : I ↪ K)
    {T : Matrix (Finset I) (Finset I) R}
    (hT : ∀ s t, T s t ≠ 0 → Even (t.card + s.card)) {s t : Finset K}
    (h : fockMap e T s t ≠ 0) : Even (t.card + s.card) := by
  obtain ⟨a, b, rfl, rfl, hab⟩ := exists_of_fockMap_ne_zero h
  simpa only [Finset.card_map] using hT a b hab

omit [Fintype K] in
/-- A finite signed tensor product of even matrices is even. -/
theorem even_of_fockTensor_foldr_ne_zero {α : Type*} (l : List α) (Λ : α → Finset K)
    (T : α → Matrix (Finset K) (Finset K) R)
    (hT : ∀ i ∈ l, ∀ s t, T i s t ≠ 0 → Even (t.card + s.card))
    {s t : Finset K}
    (h : l.foldr (fun i M ↦ fockTensor (Λ i) (T i) M) 1 s t ≠ 0) :
    Even (t.card + s.card) := by
  classical
  induction l generalizing s t with
  | nil =>
    simp only [List.foldr_nil, Matrix.one_apply] at h
    have hst : s = t := by by_contra hst; exact h (ite_eq_right hst)
    subst t
    exact ⟨s.card, rfl⟩
  | cons i l ih =>
    exact even_of_fockTensor_ne_zero (Λ i) (hT i List.mem_cons_self)
      (fun _ _ h ↦ ih (fun j hj ↦ hT j (List.mem_cons_of_mem i hj)) h) h

/-- Disjoint even local matrices combine into one signed tensor on their union of modes.
The list fixes the multiplication order; the tensor retains all reordering signs. -/
theorem list_prod_fockTensor_eq {α : Type*} [DecidableEq α] (l : List α) (Λ : α → Finset K)
    (T : α → Matrix (Finset K) (Finset K) R)
    (hd : l.Pairwise fun i j ↦ Disjoint (Λ i) (Λ j))
    (hT : ∀ i ∈ l, ∀ s t, T i s t ≠ 0 → Even (t.card + s.card)) :
    (l.map fun i ↦ fockTensor (Λ i) (T i) 1).prod =
      fockTensor (l.toFinset.biUnion Λ)
        (l.foldr (fun i M ↦ fockTensor (Λ i) (T i) M) 1) 1 := by
  induction l with
  | nil =>
    change (1 : Matrix (Finset K) (Finset K) R) = fockTensor ∅ 1 1
    ext s t
    simp only [fockTensor, Matrix.of_apply, Finset.inter_empty, Finset.sdiff_empty,
      reorderSign, Finset.prod_empty, one_mul, Matrix.one_apply, ite_true]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.pairwise_cons.1 hd
    have hu : Disjoint (Λ i) (l.toFinset.biUnion Λ) :=
      (Finset.disjoint_biUnion_right _ _ _).2 fun j hj ↦ hi j (List.mem_toFinset.1 hj)
    rw [List.map_cons, List.prod_cons, ih hl
      (fun j hj ↦ hT j (List.mem_cons_of_mem i hj)),
      fockTensor_mul_of_disjoint hu _ (fun _ _ h ↦
        even_of_fockTensor_foldr_ne_zero l Λ T
          (fun j hj ↦ hT j (List.mem_cons_of_mem i hj)) h)]
    simp only [List.toFinset_cons, Finset.biUnion_insert, List.foldr_cons]

omit [Fintype K] in
/-- A disjoint finite tensor depends on its initial matrix only through the vacuum entry.
Tensoring its coefficient with a complementary matrix replaces that initial matrix. -/
theorem fockTensor_foldr {α : Type*} [DecidableEq α] (l : List α)
    (Λ : α → Finset K) (T : α → Matrix (Finset K) (Finset K) R)
    (hd : l.Pairwise fun i j ↦ Disjoint (Λ i) (Λ j))
    (N M : Matrix (Finset K) (Finset K) R) (hN : N ∅ ∅ = 1) :
    fockTensor (l.toFinset.biUnion Λ)
        (l.foldr (fun i U ↦ fockTensor (Λ i) (T i) U) N) M =
      l.foldr (fun i U ↦ fockTensor (Λ i) (T i) U) M := by
  induction l with
  | nil =>
    ext s t
    simp [fockTensor, reorderSign, hN]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.pairwise_cons.1 hd
    have hu : Disjoint (Λ i) (l.toFinset.biUnion Λ) :=
      (Finset.disjoint_biUnion_right _ _ _).2 fun j hj ↦ hi j (List.mem_toFinset.1 hj)
    simp only [List.toFinset_cons, Finset.biUnion_insert, List.foldr_cons]
    rw [fockTensor_assoc_of_disjoint hu, ih hl]

/-- Local phases and the complementary phase combine into one global mode weight.
The vacuum coefficient includes empty families, and parity retains all tensor signs. -/
theorem fockTensor_foldr_fockWeight {α : Type*} [DecidableEq α] (l : List α)
    (Λ : α → Finset K) (T : α → Matrix (Finset K) (Finset K) R)
    (hd : l.Pairwise fun i j ↦ Disjoint (Λ i) (Λ j))
    (hT : ∀ i ∈ l, ∀ s t, T i s t ≠ 0 → Even (t.card + s.card))
    (θ : K → R) :
    fockTensor (l.toFinset.biUnion Λ)
        (l.foldr (fun i U ↦ fockTensor (Λ i) (T i * fockWeight θ) U)
          (Matrix.single ∅ ∅ 1))
        (fockWeight fun m ↦ if m ∈ l.toFinset.biUnion Λ then 0 else θ m) =
      (l.map fun i ↦ fockTensor (Λ i) (T i) 1).prod * fockWeight θ := by
  have hv : (Matrix.single ∅ ∅ 1 : Matrix (Finset K) (Finset K) R) * fockWeight θ =
      Matrix.single ∅ ∅ 1 := by
    ext s t
    by_cases hs : s = ∅ <;> by_cases ht : t = ∅ <;>
      simp [fockWeight, Matrix.mul_diagonal, Matrix.single, hs, ht, eq_comm]
  have hfold (l : List α) :
      l.foldr (fun i U ↦ fockTensor (Λ i) (T i * fockWeight θ) U)
          (Matrix.single ∅ ∅ 1) =
        l.foldr (fun i U ↦ fockTensor (Λ i) (T i) U) (Matrix.single ∅ ∅ 1) *
          fockWeight θ := by
    induction l with
    | nil => exact hv.symm
    | cons i l ih =>
      simp only [List.foldr_cons, ih]
      exact fockTensor_mul_diagonal _ _ _ _
  have hoff (U : Matrix (Finset K) (Finset K) R) :
      fockTensor (l.toFinset.biUnion Λ) U
          (fockWeight fun m ↦ if m ∈ l.toFinset.biUnion Λ then 0 else θ m) =
        fockTensor (l.toFinset.biUnion Λ) U (fockWeight θ) := by
    have hp (s : Finset K) :
        ∏ m ∈ s \ l.toFinset.biUnion Λ,
          (if m ∈ l.toFinset.biUnion Λ then 0 else θ m) =
            ∏ m ∈ s \ l.toFinset.biUnion Λ, θ m :=
      Finset.prod_congr rfl fun m hm ↦ ite_eq_right (Finset.mem_sdiff.1 hm).2
    ext s t
    simp only [fockTensor, Matrix.of_apply, fockWeight, Matrix.diagonal_apply, hp]
  rw [hoff, hfold]
  have h := fockTensor_mul_diagonal (l.toFinset.biUnion Λ)
    (l.foldr (fun i U ↦ fockTensor (Λ i) (T i) U) (Matrix.single ∅ ∅ 1)) 1 θ
  change fockTensor _ (_ * fockWeight θ) (1 * fockWeight θ) = _ at h
  rw [Matrix.one_mul] at h
  rw [h, fockTensor_foldr l Λ T hd _ 1 (by simp [Matrix.single])]
  have hp := list_prod_fockTensor_eq l Λ T hd hT
  rw [fockTensor_foldr l Λ T hd 1 1 (by simp)] at hp
  rw [hp]
  rfl

section Seam
variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- The antiperiodic sign on the coefficient cancels the signs of the true local phases.
Disjoint even insertions leave one full phase, with the seam removed, on the whole slab. -/
theorem fockTensor_foldr_fockWeight_seam {α : Type*} [DecidableEq α] (l : List α)
    (Λ : α → Finset (κ ×ₗ Fin 2))
    (T : α → Matrix (Finset (κ ×ₗ Fin 2)) (Finset (κ ×ₗ Fin 2)) R)
    (hd : l.Pairwise fun i j ↦ Disjoint (Λ i) (Λ j))
    (hT : ∀ i ∈ l, ∀ s t, T i s t ≠ 0 → Even (t.card + s.card))
    (b : Prop) [Decidable b] (φ : κ ×ₗ Fin 2 → R) :
    let P := if b then fockParity else 1
    let θ := fun m ↦ (if b then -1 else 1) * φ m
    fockTensor (l.toFinset.biUnion Λ)
        (P * l.foldr (fun i U ↦ fockTensor (Λ i) (T i * fockWeight θ) U)
          (Matrix.single ∅ ∅ 1))
        (fockWeight fun m ↦ if m ∈ l.toFinset.biUnion Λ then 0 else φ m) =
      (l.map fun i ↦ fockTensor (Λ i) (T i) 1).prod * fockWeight φ := by
  intro P θ
  have hP : P = fockWeight (fun _ ↦ if b then -1 else 1 : κ ×ₗ Fin 2 → R) :=
    ite_fockParity_eq_diagonal b
  have hmul : P * fockWeight θ = fockWeight φ := by
    rw [hP, fockWeight_mul]
    congr 1
    funext m
    dsimp only [θ, Pi.mul_apply]
    split_ifs <;> ring
  have hmask : P *
      fockWeight (fun m ↦ if m ∈ l.toFinset.biUnion Λ then 0 else θ m) =
        fockWeight (fun m ↦ if m ∈ l.toFinset.biUnion Λ then 0 else φ m) := by
    rw [hP, fockWeight_mul]
    congr 1
    funext m
    dsimp only [θ, Pi.mul_apply]
    split_ifs <;> ring
  have hcomm : Commute P (l.map fun i ↦ fockTensor (Λ i) (T i) 1).prod := by
    apply Commute.list_prod_right
    intro M hM
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hM
    dsimp only [P]
    split_ifs
    · apply commute_fockParity_of_even
      intro s t hst
      simpa only [Nat.add_comm] using (even_of_fockTensor_ne_zero (Λ i) (hT i hi) (fun a a' h ↦ by
        have he : a = a' := by by_contra hn; exact h (Matrix.one_apply_ne hn)
        subst a'
        exact ⟨a.card, rfl⟩) hst)
    · exact Commute.one_left _
  have hdiag := fockTensor_diagonal_mul (l.toFinset.biUnion Λ)
    (l.foldr (fun i U ↦ fockTensor (Λ i) (T i * fockWeight θ) U)
      (Matrix.single ∅ ∅ 1))
    (fockWeight fun m ↦ if m ∈ l.toFinset.biUnion Λ then 0 else θ m)
    (fun _ ↦ if b then -1 else 1)
  change fockTensor _ (fockWeight _ * _) (fockWeight _ * _) = fockWeight _ * _ at hdiag
  rw [← hP, hmask] at hdiag
  rw [hdiag, fockTensor_foldr_fockWeight l Λ T hd hT θ,
    ← Matrix.mul_assoc, hcomm.eq, Matrix.mul_assoc, hmul]

end Seam

omit [Fintype K] in
/-- A finite tensor of supported even matrices, with the vacuum as its empty tensor,
is supported on the union of its modes and preserves parity. -/
theorem fockTensor_foldr_single_support {α : Type*} [DecidableEq α] (l : List α)
    (Λ : α → Finset K) (T : α → Matrix (Finset K) (Finset K) R)
    (hT : ∀ i ∈ l, ∀ s t, T i s t ≠ 0 →
      s ⊆ Λ i ∧ t ⊆ Λ i ∧ Even (t.card + s.card))
    {s t : Finset K}
    (h : l.foldr (fun i M ↦ fockTensor (Λ i) (T i) M)
      (Matrix.single ∅ ∅ 1) s t ≠ 0) :
    s ⊆ l.toFinset.biUnion Λ ∧ t ⊆ l.toFinset.biUnion Λ ∧
      Even (t.card + s.card) := by
  classical
  induction l generalizing s t with
  | nil =>
    have hs : s = ∅ := by
      by_contra hs
      exact h (Matrix.single_apply_of_row_ne (Ne.symm hs) _ _ _)
    have ht : t = ∅ := by
      by_contra ht
      exact h (Matrix.single_apply_of_col_ne _ _ (Ne.symm ht) _)
    subst s
    subst t
    simp
  | cons i l ih =>
    have h₂ : l.foldr (fun j M ↦ fockTensor (Λ j) (T j) M)
        (Matrix.single ∅ ∅ 1) (s \ Λ i) (t \ Λ i) ≠ 0 := by
      intro hz
      apply h
      change reorderSign (s ∩ Λ i) (s \ Λ i) * reorderSign (t ∩ Λ i) (t \ Λ i) *
        (T i (s ∩ Λ i) (t ∩ Λ i) * l.foldr (fun j M ↦ fockTensor (Λ j) (T j) M)
          (Matrix.single ∅ ∅ 1) (s \ Λ i) (t \ Λ i)) = 0
      rw [hz, mul_zero, mul_zero]
    obtain ⟨hs, ht, he⟩ := ih (fun j hj ↦ hT j (List.mem_cons_of_mem i hj)) h₂
    have hu (u : Finset K) (hu : u \ Λ i ⊆ l.toFinset.biUnion Λ) :
        u ⊆ (i :: l).toFinset.biUnion Λ := by
      simp only [List.toFinset_cons, Finset.biUnion_insert]
      intro x hx
      by_cases hi : x ∈ Λ i
      · exact Finset.mem_union_left _ hi
      · exact Finset.mem_union_right _ (hu (Finset.mem_sdiff.2 ⟨hx, hi⟩))
    refine ⟨hu s hs, hu t ht, ?_⟩
    exact even_of_fockTensor_ne_zero (Λ i) (fun a b hab ↦
      (hT i List.mem_cons_self a b hab).2.2) (fun _ _ hne ↦
        (ih (fun j hj ↦ hT j (List.mem_cons_of_mem i hj)) hne).2.2) h

/-- Diagonal mode weights and transposition factor through every finite signed tensor. -/
theorem fockTensor_foldr_diagonal_transpose {α : Type*} (l : List α) (Λ : α → Finset K)
    (T : α → Matrix (Finset K) (Finset K) R) (N : Matrix (Finset K) (Finset K) R)
    (d e : K → R) :
    l.foldr (fun i M ↦ fockTensor (Λ i)
        (diagonal (fun s ↦ ∏ m ∈ s, d m) * T i * diagonal fun s ↦ ∏ m ∈ s, e m)ᵀ M)
      (diagonal (fun s ↦ ∏ m ∈ s, d m) * N * diagonal fun s ↦ ∏ m ∈ s, e m)ᵀ =
      (diagonal (fun s ↦ ∏ m ∈ s, d m) *
        l.foldr (fun i M ↦ fockTensor (Λ i) (T i) M) N *
          diagonal fun s ↦ ∏ m ∈ s, e m)ᵀ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldr_cons, ih, ← fockTensor_transpose]
    rw [fockTensor_mul_diagonal, fockTensor_diagonal_mul]

variable {V : Type*} [AddCommGroup V] [Module R V]

/-- Disjoint cut insertions combine into the signed tensor of their coefficient matrices.
Their crossing corrections remove exactly the union of the local mode sets. -/
theorem list_prod_cutElement_mul_exp_neg {α : Type*} [DecidableEq α] [Algebra ℚ R]
    [Module ℚ (ExteriorAlgebra R V)] (l : List α) (Λ : α → Finset K)
    (T : α → Matrix (Finset K) (Finset K) R)
    (hd : l.Pairwise fun i j ↦ Disjoint (Λ i) (Λ j))
    (hT : ∀ i ∈ l, ∀ s t, T i s t ≠ 0 →
      s ⊆ Λ i ∧ t ⊆ Λ i ∧ Even (t.card + s.card)) (c : K → R) (a b : K → V) :
    (l.map fun i ↦
      (∑ s, ∑ t, T i s t •
        (CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι R (a m)).prod) *
          (s.sort.map fun m ↦ ι R (b m)).prod)) *
        IsNilpotent.exp (-∑ m ∈ Λ i, c m • (ι R (a m) * ι R (b m)))).prod =
      (∑ s, ∑ t, (l.foldr (fun i M ↦ fockTensor (Λ i) (T i) M)
        (Matrix.single ∅ ∅ 1)) s t •
          (CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι R (a m)).prod) *
            (s.sort.map fun m ↦ ι R (b m)).prod)) *
        IsNilpotent.exp (-∑ m ∈ l.toFinset.biUnion Λ,
          c m • (ι R (a m) * ι R (b m))) := by
  let C := fun M : Matrix (Finset K) (Finset K) R ↦
    ∑ s, ∑ t, M s t •
      (CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι R (a m)).prod) *
        (s.sort.map fun m ↦ ι R (b m)).prod)
  let F := fun u : Finset K ↦ ∑ m ∈ u, c m • (ι R (a m) * ι R (b m))
  change (l.map fun i ↦ C (T i) * IsNilpotent.exp (-F (Λ i))).prod =
    C (l.foldr (fun i M ↦ fockTensor (Λ i) (T i) M) (Matrix.single ∅ ∅ 1)) *
      IsNilpotent.exp (-F (l.toFinset.biUnion Λ))
  induction l with
  | nil => simp [C, F, Matrix.single, ite_and]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.pairwise_cons.1 hd
    have hu : Disjoint (Λ i) (l.toFinset.biUnion Λ) :=
      (Finset.disjoint_biUnion_right _ _ _).2 fun j hj ↦ hi j (List.mem_toFinset.1 hj)
    let U := l.foldr (fun j M ↦ fockTensor (Λ j) (T j) M) (Matrix.single ∅ ∅ 1)
    have hU (s t : Finset K) (hne : U s t ≠ 0) :=
      fockTensor_foldr_single_support l Λ T
        (fun j hj ↦ hT j (List.mem_cons_of_mem i hj)) hne
    have hmul : C (T i) * C U = C (fockTensor (Λ i) (T i) U) :=
      cutElement_mul_cutElement_eq_cutElement_fockTensor (Λ i) (hT i List.mem_cons_self)
        (fun s t hne ↦ ⟨hu.symm.mono_left (hU s t hne).1,
          hu.symm.mono_left (hU s t hne).2.1⟩) a b
    have hc : Commute (IsNilpotent.exp (-F (Λ i))) (C U) :=
      (commute_cutElement (fun s t hne ↦ (hU s t hne).2.2) a b _).symm
    have hnil (u : Finset K) : IsNilpotent (F u) :=
      isNilpotent_sum_smul_ι_mul_ι u c a b
    have hexp : IsNilpotent.exp (-F (Λ i)) *
        IsNilpotent.exp (-F (l.toFinset.biUnion Λ)) =
        IsNilpotent.exp (-F (Λ i ∪ l.toFinset.biUnion Λ)) := by
      rw [← IsNilpotent.exp_add_of_commute
        ((commute_sum_smul_ι_mul_ι (Λ i) c a b _).neg_left.neg_right)
        (hnil _).neg (hnil _).neg, ← neg_add]
      exact congrArg (fun x ↦ IsNilpotent.exp (-x)) (Finset.sum_union hu).symm
    rw [List.map_cons, List.prod_cons,
      ih hl (fun j hj ↦ hT j (List.mem_cons_of_mem i hj)), hc.mul_mul_mul_comm,
      hmul, hexp]
    simp only [List.toFinset_cons, Finset.biUnion_insert, List.foldr_cons, U]

end ExteriorAlgebra
