/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Order.Partition.Finpartition
public import GibbsMeasure.Mathlib.Data.Setoid.IncidenceAlgebra
public import GibbsMeasure.Mathlib.Data.Setoid.Partition

/-!
# The Möbius function of the partition lattice and the cumulant transform

The finite partitions of a finset `s`, ordered by refinement, form the partition lattice. This file
computes its Möbius function at the top, `μ(P, ⊤) = (-1) ^ (#P.parts - 1) (#P.parts - 1)!`
(`Finpartition.mu_top`), and inverts sums of products over partitions.

The refinements of `P` are the families of partitions of its parts (`Finpartition.bind`), so a sum
of products over the refinements of `P` factors over the parts (`Finpartition.sum_Iic_prod`).
Möbius inversion on the partition lattice then inverts the transform
`κ ↦ (s ↦ ∑_P ∏_{B ∈ P} κ B)`: its inverse is the **cumulant transform**
`Finpartition.cumulant m s = ∑_P μ(P, ⊤) ∏_{B ∈ P} m B`, and

* `Finpartition.sum_prod_cumulant`: `∑_P ∏_{B ∈ P} cumulant m B = m s` for nonempty `s`;
* `Finpartition.cumulant_eq_of_forall_eq_sum_prod`: any `κ` with `m t = ∑_P ∏_{B ∈ P} κ B` on the
  nonempty `t ⊆ s` agrees with the cumulant transform at `s`;
* `Finpartition.cumulant_eq_zero_of_forall_eq_mul`: the cumulant transform vanishes at `s` when `m`
  is multiplicative across a split of `s` into two nonempty pieces;
* `Finpartition.cumulant_singleton`, `Finpartition.cumulant_pair`: `m {i}` and
  `m {i, j} - m {i} m {j}`;
* `Finpartition.cumulant_congr`, `Finpartition.cumulant_linear`: the cumulant transform at `s`
  depends on `m` on the subsets of `s` only, and is linear in each variable.

The closed form of `μ(P, ⊤)` is read from the Möbius function of the lattice of equivalence
relations (`Setoid.mu_bot_top_eq_partitionMobiusFactor`) through `Setoid.correspondence` and the
order isomorphism `Finpartition.orderIsoSetoid`.

## References

* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions* (1964)
* T. P. Speed, *Cumulants and partition lattices*, Austral. J. Statist. 25 (1983)
-/

@[expose] public section

open Finset
open scoped Nat

namespace IncidenceAlgebra

variable {𝕜 α : Type*}

/-- **Möbius values are unchanged on an order-convex subtype.** -/
theorem mu_subtype_apply [Ring 𝕜] [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    {p : α → Prop} [DecidablePred p] (hp : ∀ ⦃a b x⦄, a ≤ x → x ≤ b → p a → p b → p x)
    (x y : Subtype p) : mu 𝕜 x y = mu 𝕜 (x : α) y := by
  classical
  let mud : IncidenceAlgebra 𝕜 (Subtype p) :=
    { toFun := fun x y ↦ mu 𝕜 (x : α) y
      eq_zero_of_not_le' := fun x y hxy ↦
        apply_eq_zero_of_not_le (𝕜 := 𝕜) (α := α) (Subtype.coe_le_coe.not.2 hxy) (mu 𝕜) }
  have hmud : mud * zeta 𝕜 = 1 := by
    ext x y
    rw [mul_apply]
    calc ∑ z ∈ Finset.Icc x y, mud x z * zeta 𝕜 z y = ∑ z ∈ Finset.Icc x y, mu 𝕜 (x : α) z := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          rw [zeta_of_le (Finset.mem_Icc.mp hz).2, mul_one]
          rfl
      _ = ∑ z ∈ Finset.Icc (x : α) y, mu 𝕜 (x : α) z := by
          rw [← Finset.map_subtype_embedding_Icc p x y hp, Finset.sum_map]
          rfl
      _ = (1 : IncidenceAlgebra 𝕜 (Subtype p)) x y := by
          rw [sum_Icc_mu_right]
          simp [one_apply, Subtype.ext_iff]
  have : mud = mu 𝕜 := by
    calc mud = mud * (zeta 𝕜 * mu 𝕜) := by rw [zeta_mul_mu, mul_one]
      _ = mu 𝕜 := by rw [← mul_assoc, hmud, one_mul]
  rw [← this]
  rfl

end IncidenceAlgebra

namespace Setoid

variable {𝕜 β : Type*}

/-- **The Möbius function of the partition lattice at the top**: `μ(r, ⊤)` is the closed form
`(-1) ^ (k - 1) (k - 1)!` for the number `k` of classes of `r`, since `[r, ⊤]` is the partition
lattice of the quotient by `r`. -/
theorem mu_top_eq_partitionMobiusFactor [CommRing 𝕜] [Fintype β] [DecidableEq β]
    (r : Setoid β) :
    letI : DecidableEq (Setoid β) := Setoid.decidableEq
    letI : LocallyFiniteOrder (Setoid β) := Setoid.locallyFiniteOrder
    letI : Fintype (Quotient r) := quotientFintype r
    IncidenceAlgebra.mu 𝕜 r ⊤ = partitionMobiusFactor 𝕜 (Quotient r) := by
  classical
  let : DecidableEq (Setoid β) := Setoid.decidableEq
  let : DecidableLE (Setoid β) := Setoid.decidableLE
  let : LocallyFiniteOrder (Setoid β) := Setoid.locallyFiniteOrder
  let : Fintype (Quotient r) := quotientFintype r
  let : DecidableEq (Quotient r) := quotientDecidableEq r
  let : DecidableEq (Setoid (Quotient r)) := Setoid.decidableEq
  let : DecidableLE (Setoid (Quotient r)) := Setoid.decidableLE
  let : LocallyFiniteOrder (Setoid (Quotient r)) := Setoid.locallyFiniteOrder
  have hp : ∀ ⦃a b x : Setoid β⦄, a ≤ x → x ≤ b → r ≤ a → r ≤ b → r ≤ x :=
    fun _ _ _ hax _ hra _ ↦ hra.trans hax
  calc IncidenceAlgebra.mu 𝕜 r ⊤
      = IncidenceAlgebra.mu 𝕜 (⟨r, le_rfl⟩ : {t : Setoid β // r ≤ t}) ⟨⊤, le_top⟩ :=
        (IncidenceAlgebra.mu_subtype_apply (𝕜 := 𝕜) hp ⟨r, le_rfl⟩ ⟨⊤, le_top⟩).symm
    _ = IncidenceAlgebra.mu 𝕜 (⊥ : Setoid (Quotient r)) ⊤ := mu_correspondence_self_top.symm
    _ = partitionMobiusFactor 𝕜 (Quotient r) := mu_bot_top_eq_partitionMobiusFactor

end Setoid

namespace Finpartition

variable {ι R : Type*} [DecidableEq ι] {s : Finset ι}

/-! ### The Möbius function at the top -/

/-- **The Möbius function of the partition lattice at the top**:
`μ(P, ⊤) = (-1) ^ (#P.parts - 1) (#P.parts - 1)!`. -/
theorem mu_top [CommRing R] [LocallyFiniteOrder (Finpartition s)] (P : Finpartition s) :
    IncidenceAlgebra.mu R P ⊤ = (-1) ^ (#P.parts - 1) * ((#P.parts - 1)! : R) := by
  classical
  let : DecidableEq (Setoid s) := Setoid.decidableEq
  let : DecidableLE (Setoid s) := Setoid.decidableLE
  let : LocallyFiniteOrder (Setoid s) := Setoid.locallyFiniteOrder
  have h := IncidenceAlgebra.mu_orderIso_apply (𝕜 := R) (orderIsoSetoid s) P ⊤
  rw [OrderIso.map_top, orderIsoSetoid_apply] at h
  rw [← h, Setoid.mu_top_eq_partitionMobiusFactor, Setoid.partitionMobiusFactor,
    ← Nat.card_eq_fintype_card, nat_card_quotient_toSetoid]

/-! ### The cumulant transform -/

/-- **The cumulant transform** of a set function `m`: `∑_P μ(P, ⊤) ∏_{B ∈ P} m B` over the
partitions `P` of `s`, with the Möbius value `μ(P, ⊤) = (-1) ^ (#P.parts - 1) (#P.parts - 1)!`
(`Finpartition.cumulant_eq_sum_mu`). It inverts `κ ↦ (s ↦ ∑_P ∏_{B ∈ P} κ B)` on nonempty
finsets (`Finpartition.sum_prod_cumulant`, `Finpartition.cumulant_eq_of_forall_eq_sum_prod`). -/
def cumulant [CommRing R] (m : Finset ι → R) (s : Finset ι) : R :=
  ∑ P : Finpartition s, (-1) ^ (#P.parts - 1) * ((#P.parts - 1)! : R) * ∏ B ∈ P.parts, m B

variable [CommRing R]

/-- The cumulant transform is the Möbius inversion of the partition lattice at the top. -/
theorem cumulant_eq_sum_mu [LocallyFiniteOrder (Finpartition s)] (m : Finset ι → R) :
    cumulant m s = ∑ P : Finpartition s, IncidenceAlgebra.mu R P ⊤ * ∏ B ∈ P.parts, m B := by
  simp only [cumulant, mu_top]

/-- **Uniqueness**: a set function `κ` whose sums of products over partitions give `m` on the
nonempty subsets of `s` is the cumulant transform of `m` at `s`. -/
theorem cumulant_eq_of_forall_eq_sum_prod {m κ : Finset ι → R} (hs : s.Nonempty)
    (h : ∀ t ⊆ s, t.Nonempty → m t = ∑ P : Finpartition t, ∏ B ∈ P.parts, κ B) :
    κ s = cumulant m s := by
  classical
  let : LocallyFiniteOrder (Finpartition s) := Fintype.toLocallyFiniteOrder
  have hFG (P : Finpartition s) :
      ∏ B ∈ P.parts, m B = ∑ Q ∈ Iic P, ∏ C ∈ Q.parts, κ C := by
    rw [sum_Iic_prod]
    exact prod_congr rfl fun B hB ↦ h B (P.subset hB) (P.nonempty_of_mem_parts hB)
  have hinv := IncidenceAlgebra.moebius_inversion_bot (𝕜 := R)
    (fun P : Finpartition s ↦ ∏ C ∈ P.parts, κ C) (fun P ↦ ∏ B ∈ P.parts, m B) hFG ⊤
  rw [parts_top hs, prod_singleton, Iic_top] at hinv
  rw [hinv, cumulant_eq_sum_mu]

/-- **Existence**: some `κ` has sums of products over partitions equal to `m` on every nonempty
finset of at most `n` elements (defined card by card, the top partition carrying the remainder). -/
theorem exists_forall_eq_sum_prod (m : Finset ι → R) (n : ℕ) :
    ∃ κ : Finset ι → R, ∀ t : Finset ι, t.Nonempty → #t ≤ n →
      m t = ∑ P : Finpartition t, ∏ B ∈ P.parts, κ B := by
  induction n with
  | zero => exact ⟨m, fun t ht h0 ↦ absurd ht.card_pos (by omega)⟩
  | succ n ih =>
    obtain ⟨κ, hκ⟩ := ih
    classical
    let κ' : Finset ι → R := fun t ↦
      if #t = n + 1 then m t - ∑ P ∈ univ.erase (⊤ : Finpartition t), ∏ B ∈ P.parts, κ B
      else κ t
    have hsmall {t : Finset ι} (ht : #t ≤ n) : κ' t = κ t := by
      simp only [κ', show #t ≠ n + 1 by omega, ↓reduceIte]
    refine ⟨κ', fun t ht htn ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le htn with hlt | heq
    · rw [hκ t ht (by omega)]
      exact sum_congr rfl fun P _ ↦ prod_congr rfl fun B hB ↦
        (hsmall ((card_le_card (P.subset hB)).trans (by omega))).symm
    · have hblock (P : Finpartition t) (hP : P ≠ ⊤) :
          ∏ B ∈ P.parts, κ' B = ∏ B ∈ P.parts, κ B :=
        prod_congr rfl fun B hB ↦ hsmall (by have := card_lt_of_mem_parts hP hB; omega)
      rw [← add_sum_erase _ _ (mem_univ (⊤ : Finpartition t)), parts_top ht, prod_singleton,
        sum_congr rfl fun P hP ↦ hblock P (ne_of_mem_erase hP)]
      simp only [κ', heq, ↓reduceIte]
      ring

/-- **The cumulant transform inverts sums of products over partitions**: on a nonempty finset `s`,
`∑_P ∏_{B ∈ P} cumulant m B = m s`. -/
theorem sum_prod_cumulant (m : Finset ι → R) (hs : s.Nonempty) :
    ∑ P : Finpartition s, ∏ B ∈ P.parts, cumulant m B = m s := by
  obtain ⟨κ, hκ⟩ := exists_forall_eq_sum_prod m #s
  have hκ' {t : Finset ι} (hts : t ⊆ s) (ht : t.Nonempty) : κ t = cumulant m t :=
    cumulant_eq_of_forall_eq_sum_prod ht fun u hut hu ↦
      hκ u hu (card_le_card (hut.trans hts))
  rw [hκ s hs le_rfl]
  exact sum_congr rfl fun P _ ↦ prod_congr rfl fun B hB ↦
    (hκ' (P.subset hB) (P.nonempty_of_mem_parts hB)).symm

/-! ### Locality and linearity -/

/-- The cumulant transform at `s` only sees `m` on the subsets of `s`. -/
theorem cumulant_congr {m m' : Finset ι → R} (h : ∀ t ⊆ s, m t = m' t) :
    cumulant m s = cumulant m' s :=
  sum_congr rfl fun P _ ↦ congrArg _ (prod_congr rfl fun B hB ↦ h B (P.subset hB))

/-- **The cumulant transform is linear in each variable**: if `m` is `a m₁ + b m₂` on the subsets
of `s` containing `i ∈ s` and all three agree on the others, then
`cumulant m s = a cumulant m₁ s + b cumulant m₂ s`. Exactly one part of each partition contains
`i`. -/
theorem cumulant_linear {m m₁ m₂ : Finset ι → R} {i : ι} (hi : i ∈ s) (a b : R)
    (h₁ : ∀ t ⊆ s, i ∉ t → m₁ t = m t) (h₂ : ∀ t ⊆ s, i ∉ t → m₂ t = m t)
    (h : ∀ t ⊆ s, i ∈ t → m t = a * m₁ t + b * m₂ t) :
    cumulant m s = a * cumulant m₁ s + b * cumulant m₂ s := by
  have hprod (P : Finpartition s) :
      ∏ B ∈ P.parts, m B = a * ∏ B ∈ P.parts, m₁ B + b * ∏ B ∈ P.parts, m₂ B := by
    have hPi := P.part_mem.2 hi
    have hoff {B : Finset ι} (hB : B ∈ P.parts.erase (P.part i)) : i ∉ B := fun hiB ↦
      (mem_erase.1 hB).1 (P.part_eq_of_mem (mem_erase.1 hB).2 hiB).symm
    have hsub {B : Finset ι} (hB : B ∈ P.parts.erase (P.part i)) : B ⊆ s :=
      P.subset (mem_of_mem_erase hB)
    rw [← mul_prod_erase _ _ hPi, ← mul_prod_erase _ m₁ hPi, ← mul_prod_erase _ m₂ hPi,
      prod_congr rfl fun B hB ↦ h₁ B (hsub hB) (hoff hB),
      prod_congr rfl fun B hB ↦ h₂ B (hsub hB) (hoff hB),
      h _ (P.part_subset i) (P.mem_part hi)]
    ring
  simp only [cumulant, hprod, mul_add, sum_add_distrib, mul_sum]
  exact congrArg₂ _ (sum_congr rfl fun _ _ ↦ by ring) (sum_congr rfl fun _ _ ↦ by ring)

/-! ### Small sets and splittings -/

/-- The cumulant transform of a singleton is the value of `m`. -/
theorem cumulant_singleton (m : Finset ι → R) (i : ι) : cumulant m {i} = m {i} := by
  rw [cumulant, Fintype.sum_eq_single ⊤ fun P hP ↦ absurd (eq_top_of_card_eq_one
    (card_singleton i)) hP, parts_top (singleton_nonempty i), card_singleton, prod_singleton]
  simp

/-- The cumulant transform of a pair: `m {i, j} - m {i} m {j}`. -/
theorem cumulant_pair (m : Finset ι → R) {i j : ι} (hij : i ≠ j) :
    cumulant m {i, j} = m {i, j} - m {i} * m {j} := by
  have hs : #({i, j} : Finset ι) = 2 := card_pair hij
  have hne : (⊤ : Finpartition ({i, j} : Finset ι)) ≠ ⊥ := by
    intro h
    have := congrArg (fun P : Finpartition ({i, j} : Finset ι) ↦ #P.parts) h
    simp only [parts_top (insert_nonempty i {j}), card_singleton, card_bot, hs] at this
    omega
  have huniv : (univ : Finset (Finpartition ({i, j} : Finset ι))) = {⊤, ⊥} := by
    ext P
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact eq_top_or_eq_bot_of_card_eq_two hs
  have hbot : ∏ B ∈ (⊥ : Finpartition ({i, j} : Finset ι)).parts, m B = m {i} * m {j} := by
    rw [parts_bot, prod_map, prod_pair hij]
    rfl
  rw [cumulant, huniv, sum_pair hne, hbot, card_bot, hs, parts_top (insert_nonempty i {j}),
    card_singleton, prod_singleton]
  simp
  ring

/-- **The cumulant transform vanishes across a multiplicative split**: if
`m t = m (t ∩ u) m (t \ u)` for every `t ⊆ s` and `u` cuts `s` into two nonempty pieces, then
`cumulant m s = 0`. -/
theorem cumulant_eq_zero_of_forall_eq_mul {m : Finset ι → R} {u : Finset ι}
    (hsu : (s ∩ u).Nonempty) (hsu' : (s \ u).Nonempty)
    (h : ∀ t ⊆ s, m t = m (t ∩ u) * m (t \ u)) : cumulant m s = 0 := by
  classical
  let κ : Finset ι → R := fun t ↦ if t ⊆ u ∨ Disjoint t u then cumulant m t else 0
  have hsplit : ¬ (s ⊆ u ∨ Disjoint s u) := by
    rintro (h | h)
    · obtain ⟨a, ha⟩ := hsu'
      exact (mem_sdiff.1 ha).2 (h (mem_sdiff.1 ha).1)
    · obtain ⟨a, ha⟩ := hsu
      exact disjoint_left.1 h (mem_inter.1 ha).1 (mem_inter.1 ha).2
  suffices hκ : κ s = cumulant m s by
    rw [← hκ]
    simp only [κ, hsplit, ↓reduceIte]
  refine cumulant_eq_of_forall_eq_sum_prod (hsu.mono inter_subset_left) fun t hts ht ↦ ?_
  by_cases htu : t ⊆ u ∨ Disjoint t u
  · rw [← sum_prod_cumulant m ht]
    refine sum_congr rfl fun P _ ↦ prod_congr rfl fun B hB ↦ ?_
    have hBt := P.subset hB
    have : B ⊆ u ∨ Disjoint B u := htu.imp (hBt.trans ·) (Disjoint.mono_left hBt ·)
    simp only [κ, this, ↓reduceIte]
  · have h₁ : (t ∩ u).Nonempty := by
      rw [← not_disjoint_iff_nonempty_inter]
      exact fun h ↦ htu (.inr h)
    have h₂ : (t \ u).Nonempty := by
      rw [sdiff_nonempty]
      exact fun h ↦ htu (.inl h)
    have hne : t ∩ u ≠ t \ u := fun h ↦ by
      obtain ⟨a, ha⟩ := h₁
      exact (mem_sdiff.1 (h ▸ ha)).2 (mem_inter.1 ha).2
    let P₀ : Finpartition t := ofExistsUnique {t ∩ u, t \ u}
      (by simp [inter_subset_left, sdiff_subset])
      (fun a ha ↦ by
        by_cases hau : a ∈ u
        · refine ⟨t ∩ u, ⟨by simp, mem_inter.2 ⟨ha, hau⟩⟩, ?_⟩
          rintro v ⟨hv, hav⟩
          rcases mem_insert.1 hv with rfl | hv
          · rfl
          · exact absurd hau (mem_sdiff.1 (mem_singleton.1 hv ▸ hav)).2
        · refine ⟨t \ u, ⟨by simp, mem_sdiff.2 ⟨ha, hau⟩⟩, ?_⟩
          rintro v ⟨hv, hav⟩
          rcases mem_insert.1 hv with rfl | hv
          · exact absurd (mem_inter.1 hav).2 hau
          · exact mem_singleton.1 hv)
      (by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h ↦ (h ▸ h₁).ne_empty rfl, fun h ↦ (h ▸ h₂).ne_empty rfl⟩)
    let : LocallyFiniteOrder (Finpartition t) := Fintype.toLocallyFiniteOrder
    have hle {P : Finpartition t} : P ≤ P₀ ↔ ∀ B ∈ P.parts, B ⊆ u ∨ Disjoint B u := by
      constructor
      · intro hP B hB
        obtain ⟨C, hC, hBC⟩ := hP hB
        rcases mem_insert.1 hC with rfl | hC
        · exact .inl (hBC.trans inter_subset_right)
        · rw [mem_singleton.1 hC] at hBC
          exact .inr (sdiff_disjoint.mono_left hBC)
      · intro hP B hB
        rcases hP B hB with hBu | hBu
        · exact ⟨t ∩ u, mem_insert_self _ _, subset_inter (P.subset hB) hBu⟩
        · exact ⟨t \ u, mem_insert_of_mem (mem_singleton_self _),
            subset_sdiff.2 ⟨P.subset hB, hBu⟩⟩
    calc m t = m (t ∩ u) * m (t \ u) := h t hts
      _ = ∏ B ∈ P₀.parts, ∑ Q : Finpartition B, ∏ C ∈ Q.parts, cumulant m C := by
          rw [ofExistsUnique_parts, prod_pair hne, sum_prod_cumulant m h₁,
            sum_prod_cumulant m h₂]
      _ = ∑ Q ∈ Iic P₀, ∏ C ∈ Q.parts, cumulant m C := (sum_Iic_prod P₀ _).symm
      _ = ∑ Q ∈ Iic P₀, ∏ C ∈ Q.parts, κ C := by
          refine sum_congr rfl fun Q hQ ↦ prod_congr rfl fun C hC ↦ ?_
          simp only [κ, hle.1 (mem_Iic.1 hQ) C hC, ↓reduceIte]
      _ = ∑ Q : Finpartition t, ∏ C ∈ Q.parts, κ C := by
          refine sum_subset (subset_univ _) fun Q _ hQ ↦ ?_
          rw [mem_Iic, hle] at hQ
          simp only [not_forall, exists_prop] at hQ
          obtain ⟨C, hC, hCu⟩ := hQ
          exact prod_eq_zero hC (by simp only [κ, hCu, ↓reduceIte])

end Finpartition
