/-
Copyright (c) 2026 AxiomaticX. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Order.Interval.Finset.Basic
public import GibbsMeasure.Mathlib.Order.Interval.Set
public import GibbsMeasure.Mathlib.Order.LocallyFinite.Pi

/-!
# Incidence-algebra bridges

This file records small reusable facts around Mathlib's incidence algebra API.

The main theorem is `IncidenceAlgebra.mu_orderIso_apply`: the Möbius function is invariant under
order isomorphisms.  This is needed for partition-lattice calculations, where intervals in
`Setoid α` are transported to full partition lattices on quotients by `Setoid.correspondence`.

## Tags

incidence algebra, Möbius function, order isomorphism

Ported from ManyBody `ManyBody/ToMathlib/Combinatorics/Enumerative/IncidenceAlgebra.lean`
at `1a9977c0` (module patch `99c9a1fe`).
Adapted to the Mathlib linter set: proof-local instances by `let`/`have`; the `DecidableLE`
arguments absent from the statements of `mu_orderIso_apply`, `eulerChar_orderIso`,
`eulerChar_pi_option`, `eulerChar_pi_congrLeft` and `eulerChar_pi_fintype` are dropped
(`classical` in the proofs).
-/

@[expose] public section


open Finset

namespace OrderIso

/-- A finite closed interval maps to the corresponding closed interval under an order isomorphism.
-/
theorem finset_map_Icc {α β : Type*} [PartialOrder α] [PartialOrder β]
    [LocallyFiniteOrder α] [LocallyFiniteOrder β] (e : α ≃o β) (a b : α) :
    (Finset.Icc a b).map e.toEmbedding = Finset.Icc (e a) (e b) := by
  ext y
  constructor
  · intro hy
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_Icc.mpr
      ⟨e.monotone (Finset.mem_Icc.mp hx).1, e.monotone (Finset.mem_Icc.mp hx).2⟩
  · intro hy
    refine Finset.mem_map.mpr ⟨e.symm y, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      constructor
      · exact (e.le_iff_le).mp (by simpa using (Finset.mem_Icc.mp hy).1)
      · exact (e.le_iff_le).mp (by simpa using (Finset.mem_Icc.mp hy).2)
    · simp

/-- A finite left-closed right-open interval maps to the corresponding interval under an order
isomorphism. -/
theorem finset_map_Ico {α β : Type*} [PartialOrder α] [PartialOrder β]
    [LocallyFiniteOrder α] [LocallyFiniteOrder β] (e : α ≃o β) (a b : α) :
    (Finset.Ico a b).map e.toEmbedding = Finset.Ico (e a) (e b) := by
  ext y
  constructor
  · intro hy
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_Ico.mpr
      ⟨e.monotone (Finset.mem_Ico.mp hx).1, (e.lt_iff_lt).mpr (Finset.mem_Ico.mp hx).2⟩
  · intro hy
    refine Finset.mem_map.mpr ⟨e.symm y, ?_, ?_⟩
    · rw [Finset.mem_Ico]
      constructor
      · exact (e.le_iff_le).mp (by simpa using (Finset.mem_Ico.mp hy).1)
      · exact (e.lt_iff_lt).mp (by simpa using (Finset.mem_Ico.mp hy).2)
    · simp

/-- A finite left-open right-closed interval maps to the corresponding interval under an order
isomorphism. -/
theorem finset_map_Ioc {α β : Type*} [PartialOrder α] [PartialOrder β]
    [LocallyFiniteOrder α] [LocallyFiniteOrder β] (e : α ≃o β) (a b : α) :
    (Finset.Ioc a b).map e.toEmbedding = Finset.Ioc (e a) (e b) := by
  ext y
  constructor
  · intro hy
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_Ioc.mpr
      ⟨(e.lt_iff_lt).mpr (Finset.mem_Ioc.mp hx).1, e.monotone (Finset.mem_Ioc.mp hx).2⟩
  · intro hy
    refine Finset.mem_map.mpr ⟨e.symm y, ?_, ?_⟩
    · rw [Finset.mem_Ioc]
      constructor
      · exact (e.lt_iff_lt).mp (by simpa using (Finset.mem_Ioc.mp hy).1)
      · exact (e.le_iff_le).mp (by simpa using (Finset.mem_Ioc.mp hy).2)
    · simp

/-- A finite open interval maps to the corresponding open interval under an order isomorphism. -/
theorem finset_map_Ioo {α β : Type*} [PartialOrder α] [PartialOrder β]
    [LocallyFiniteOrder α] [LocallyFiniteOrder β] (e : α ≃o β) (a b : α) :
    (Finset.Ioo a b).map e.toEmbedding = Finset.Ioo (e a) (e b) := by
  ext y
  constructor
  · intro hy
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_Ioo.mpr
      ⟨(e.lt_iff_lt).mpr (Finset.mem_Ioo.mp hx).1,
        (e.lt_iff_lt).mpr (Finset.mem_Ioo.mp hx).2⟩
  · intro hy
    refine Finset.mem_map.mpr ⟨e.symm y, ?_, ?_⟩
    · rw [Finset.mem_Ioo]
      constructor
      · exact (e.lt_iff_lt).mp (by simpa using (Finset.mem_Ioo.mp hy).1)
      · exact (e.lt_iff_lt).mp (by simpa using (Finset.mem_Ioo.mp hy).2)
    · simp

end OrderIso

namespace IncidenceAlgebra

universe u v w

variable {𝕜 α β : Type*}

/-- The incidence-algebra Möbius function is invariant under an order isomorphism. -/
theorem mu_orderIso_apply [Ring 𝕜] [PartialOrder α] [PartialOrder β]
    [LocallyFiniteOrder α] [LocallyFiniteOrder β] [DecidableEq α] [DecidableEq β]
    (e : α ≃o β) (a b : α) :
    mu 𝕜 (e a) (e b) = mu 𝕜 a b := by
  classical
  let mud : IncidenceAlgebra 𝕜 α :=
    { toFun := fun a b => mu 𝕜 (e a) (e b)
      eq_zero_of_not_le' := by
        intro a b hab
        exact apply_eq_zero_of_not_le (fun heb => hab ((e.le_iff_le).mp heb)) _ }
  have hmud_mul_zeta : mud * zeta 𝕜 = 1 := by
    ext a b
    rw [mul_apply]
    calc
      ∑ x ∈ Icc a b, mud a x * zeta 𝕜 x b =
          ∑ x ∈ Icc a b, mu 𝕜 (e a) (e x) := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        rw [zeta_of_le (Finset.mem_Icc.mp hx).2, mul_one]
        rfl
      _ = ∑ y ∈ Icc (e a) (e b), mu 𝕜 (e a) y := by
        rw [← e.finset_map_Icc a b]
        simp
      _ = (1 : IncidenceAlgebra 𝕜 α) a b := by
        rw [sum_Icc_mu_right]
        simp [e.injective.eq_iff]
  have hmud_eq : mud = mu 𝕜 := by
    calc
      mud = mud * 1 := by rw [mul_one]
      _ = mud * (zeta 𝕜 * (mu 𝕜 : IncidenceAlgebra 𝕜 α)) := by rw [zeta_mul_mu]
      _ = (mud * zeta 𝕜) * (mu 𝕜 : IncidenceAlgebra 𝕜 α) := by rw [mul_assoc]
      _ = 1 * (mu 𝕜 : IncidenceAlgebra 𝕜 α) := by rw [hmud_mul_zeta]
      _ = mu 𝕜 := by rw [one_mul]
  change mud a b = mu 𝕜 a b
  rw [hmud_eq]

/-- The Euler characteristic of a finite bounded order is invariant under order isomorphism. -/
theorem eulerChar_orderIso [Ring 𝕜] [PartialOrder α] [PartialOrder β]
    [BoundedOrder α] [BoundedOrder β] [LocallyFiniteOrder α] [LocallyFiniteOrder β]
    [DecidableEq α] [DecidableEq β] (e : α ≃o β) :
    eulerChar 𝕜 β = eulerChar 𝕜 α := by
  simpa [eulerChar, e.map_bot, e.map_top] using
    (mu_orderIso_apply (𝕜 := 𝕜) e (⊥ : α) (⊤ : α))

/-- Restricting a locally finite order to a closed interval does not change the Möbius value
between points in that interval. -/
theorem mu_Icc_subtype_apply [Ring 𝕜] [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLE α] {a b : α} (x y : Set.Icc a b) :
    mu 𝕜 x y = mu 𝕜 x.1 y.1 := by
  let mud : IncidenceAlgebra 𝕜 (Set.Icc a b) :=
    { toFun := fun x y => mu 𝕜 x.1 y.1
      eq_zero_of_not_le' := by
        intro x y hxy
        exact apply_eq_zero_of_not_le (𝕜 := 𝕜) (α := α) hxy (mu 𝕜) }
  have hmud_mul_zeta : mud * zeta 𝕜 = 1 := by
    ext x y
    rw [mul_apply]
    calc
      ∑ z ∈ Finset.Icc x y, mud x z * zeta 𝕜 z y =
          ∑ z ∈ Finset.Icc x y, mu 𝕜 x.1 z.1 := by
        refine Finset.sum_congr rfl ?_
        intro z hz
        rw [zeta_of_le (Finset.mem_Icc.mp hz).2, mul_one]
        rfl
      _ = ∑ z ∈ Finset.Icc x.1 y.1, mu 𝕜 x.1 z := by
        rw [← Finset.map_subtype_embedding_Icc (p := fun z : α => z ∈ Set.Icc a b) x y]
        · simp
        · intro a' b' x' hax hxb ha' hb'
          exact ⟨le_trans ha'.1 hax, le_trans hxb hb'.2⟩
      _ = (1 : IncidenceAlgebra 𝕜 (Set.Icc a b)) x y := by
        rw [sum_Icc_mu_right]
        simp [Subtype.ext_iff]
  have hmud_eq : mud = mu 𝕜 := by
    calc
      mud = mud * 1 := by rw [mul_one]
      _ = mud * (zeta 𝕜 * (mu 𝕜 : IncidenceAlgebra 𝕜 (Set.Icc a b))) := by
        rw [zeta_mul_mu]
      _ = (mud * zeta 𝕜) * (mu 𝕜 : IncidenceAlgebra 𝕜 (Set.Icc a b)) := by
        rw [mul_assoc]
      _ = 1 * (mu 𝕜 : IncidenceAlgebra 𝕜 (Set.Icc a b)) := by rw [hmud_mul_zeta]
      _ = mu 𝕜 := by rw [one_mul]
  rw [← hmud_eq]
  rfl

/-- Endpoint form of `IncidenceAlgebra.mu_Icc_subtype_apply`: an ambient Möbius value can be
computed inside the closed interval subtype between its endpoints. -/
theorem mu_eq_mu_Icc_subtype_apply [Ring 𝕜] [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLE α] {a b : α} (h : a ≤ b) :
    mu 𝕜 a b =
      mu 𝕜 (⟨a, le_rfl, h⟩ : Set.Icc a b) (⟨b, h, le_rfl⟩ : Set.Icc a b) := by
  rw [mu_Icc_subtype_apply]

/-- An ambient Möbius value is the Euler characteristic of the closed interval between its
endpoints.  The bounded-order structure on the interval is installed explicitly from `h`, because
`Set.Icc a b` is bounded by `a` and `b` only when the interval is nonempty. -/
theorem mu_eq_eulerChar_Icc [Ring 𝕜] [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLE α] {a b : α} (h : a ≤ b) :
    letI : BoundedOrder (Set.Icc a b) := Set.Icc.boundedOrder h
    mu 𝕜 a b = eulerChar 𝕜 (Set.Icc a b) := by
  let : BoundedOrder (Set.Icc a b) := Set.Icc.boundedOrder h
  rw [eulerChar]
  exact mu_eq_mu_Icc_subtype_apply (𝕜 := 𝕜) h

/-- A bottom-to-endpoint Möbius value is the Euler characteristic of the lower interval below the
endpoint. -/
theorem mu_bot_eq_eulerChar_Iic [Ring 𝕜] [PartialOrder α] [OrderBot α]
    [LocallyFiniteOrder α] [DecidableEq α] [DecidableLE α] (a : α) :
    mu 𝕜 (⊥ : α) a = eulerChar 𝕜 (Set.Iic a) := by
  let : BoundedOrder (Set.Icc (⊥ : α) a) := Set.Icc.boundedOrder bot_le
  calc
    mu 𝕜 (⊥ : α) a = eulerChar 𝕜 (Set.Icc (⊥ : α) a) := by
      exact mu_eq_eulerChar_Icc (𝕜 := 𝕜) (α := α) bot_le
    _ = eulerChar 𝕜 (Set.Iic a) := by
      exact (eulerChar_orderIso (𝕜 := 𝕜) (OrderIso.setIccBotIic a)).symm

/-- Euler characteristics of corresponding nonempty closed intervals are preserved by an order
isomorphism. -/
theorem eulerChar_Icc_orderIso [Ring 𝕜] [PartialOrder α] [PartialOrder β]
    [LocallyFiniteOrder α] [LocallyFiniteOrder β] [DecidableEq α] [DecidableEq β]
    [DecidableLE α] [DecidableLE β] (e : α ≃o β) {a b : α} (h : a ≤ b) :
    letI : BoundedOrder (Set.Icc a b) := Set.Icc.boundedOrder h
    letI : BoundedOrder (Set.Icc (e a) (e b)) := Set.Icc.boundedOrder (e.monotone h)
    eulerChar 𝕜 (Set.Icc (e a) (e b)) = eulerChar 𝕜 (Set.Icc a b) := by
  let : BoundedOrder (Set.Icc a b) := Set.Icc.boundedOrder h
  let : BoundedOrder (Set.Icc (e a) (e b)) := Set.Icc.boundedOrder (e.monotone h)
  calc
    eulerChar 𝕜 (Set.Icc (e a) (e b)) = mu 𝕜 (e a) (e b) := by
      exact (mu_eq_eulerChar_Icc (𝕜 := 𝕜) (e.monotone h)).symm
    _ = mu 𝕜 a b := by
      exact mu_orderIso_apply (𝕜 := 𝕜) e a b
    _ = eulerChar 𝕜 (Set.Icc a b) := by
      exact mu_eq_eulerChar_Icc (𝕜 := 𝕜) h

/-- The Euler characteristic of a subsingleton bounded locally finite order is `1`. -/
theorem eulerChar_eq_one_of_subsingleton [AddCommGroup 𝕜] [One 𝕜] [Preorder α]
    [BoundedOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] [Subsingleton α] :
    eulerChar 𝕜 α = 1 := by
  rw [eulerChar, Subsingleton.elim (⊥ : α) (⊤ : α), mu_self]

/-- The Euler characteristic expanded by the left Möbius recursion at the top endpoint. -/
theorem eulerChar_eq_neg_sum_Ico_of_bot_ne_top [AddCommGroup 𝕜] [One 𝕜] [Preorder α]
    [BoundedOrder α] [LocallyFiniteOrder α] [DecidableEq α] (h : (⊥ : α) ≠ ⊤) :
    eulerChar 𝕜 α = -∑ x ∈ Finset.Ico (⊥ : α) (⊤ : α), mu 𝕜 (⊥ : α) x :=
  mu_eq_neg_sum_Ico_of_ne h

/-- Rearranged form of `IncidenceAlgebra.eulerChar_eq_neg_sum_Ico_of_bot_ne_top`. -/
theorem sum_Ico_mu_bot_eq_neg_eulerChar_of_bot_ne_top [AddCommGroup 𝕜] [One 𝕜]
    [Preorder α] [BoundedOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    (h : (⊥ : α) ≠ ⊤) :
    ∑ x ∈ Finset.Ico (⊥ : α) (⊤ : α), mu 𝕜 (⊥ : α) x = -eulerChar 𝕜 α := by
  rw [eulerChar_eq_neg_sum_Ico_of_bot_ne_top h]
  simp

/-- The endpoint recurrence with the bottom term `mu ⊥ ⊥ = 1` split off. -/
theorem eulerChar_eq_neg_one_add_sum_Ioo_of_bot_ne_top [AddCommGroup 𝕜] [One 𝕜]
    [PartialOrder α] [BoundedOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    (h : (⊥ : α) ≠ ⊤) :
    eulerChar 𝕜 α = -((1 : 𝕜) + ∑ x ∈ Finset.Ioo (⊥ : α) (⊤ : α),
      mu 𝕜 (⊥ : α) x) := by
  have hlt : (⊥ : α) < ⊤ := lt_of_le_of_ne bot_le h
  rw [eulerChar_eq_neg_sum_Ico_of_bot_ne_top h]
  rw [Finset.Ico_eq_cons_Ioo hlt]
  simp

/-- Rearranged proper-interval recurrence for the Euler characteristic. -/
theorem sum_Ioo_mu_bot_eq_neg_eulerChar_sub_one_of_bot_ne_top [AddCommGroup 𝕜] [One 𝕜]
    [PartialOrder α] [BoundedOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    (h : (⊥ : α) ≠ ⊤) :
    ∑ x ∈ Finset.Ioo (⊥ : α) (⊤ : α), mu 𝕜 (⊥ : α) x = -eulerChar 𝕜 α - 1 := by
  rw [eulerChar_eq_neg_one_add_sum_Ioo_of_bot_ne_top h]
  simp [sub_eq_add_neg, add_comm, add_left_comm]

/-- Euler characteristic of an `Option`-indexed dependent product, split into the distinguished
coordinate and the remaining product.  This is the induction step for finite dependent product
formulas. -/
theorem eulerChar_pi_option {ι : Type*} {β : Option ι → Type*} [Ring 𝕜]
    [∀ i, PartialOrder (β i)] [∀ i, BoundedOrder (β i)]
    [LocallyFiniteOrder ((i : Option ι) → β i)]
    [LocallyFiniteOrder (β none)] [LocallyFiniteOrder ((i : ι) → β (some i))]
    [DecidableEq ((i : Option ι) → β i)]
    [DecidableEq (β none)] [DecidableEq ((i : ι) → β (some i))] :
    eulerChar 𝕜 ((i : Option ι) → β i) =
      eulerChar 𝕜 (β none) * eulerChar 𝕜 ((i : ι) → β (some i)) := by
  classical
  rw [← eulerChar_prod (𝕜 := 𝕜) (α := β none) (β := ((i : ι) → β (some i)))]
  exact (eulerChar_orderIso (𝕜 := 𝕜) (Pi.optionOrderIsoProd (β := β))).symm

/-- Reindex a dependent product along an equivalence, preserving Euler characteristic. -/
theorem eulerChar_pi_congrLeft {𝕜 : Type u} {ι κ : Type v} {β : κ → Type w}
    [Ring 𝕜] (e : ι ≃ κ)
    [∀ j, PartialOrder (β j)] [∀ j, BoundedOrder (β j)]
    [LocallyFiniteOrder ((i : ι) → β (e i))]
    [LocallyFiniteOrder ((j : κ) → β j)]
    [DecidableEq ((i : ι) → β (e i))]
    [DecidableEq ((j : κ) → β j)] :
    eulerChar 𝕜 ((j : κ) → β j) = eulerChar 𝕜 ((i : ι) → β (e i)) := by
  exact eulerChar_orderIso (𝕜 := 𝕜) (Pi.orderIsoCongrLeft (β := β) e)

/-- Euler characteristic of a finite dependent product of finite bounded posets.

The product over coordinates is order-independent, so this finite-product form uses a commutative
coefficient ring.  The Pi-type order instances remain opt-in and are installed locally from the
finite factors. -/
theorem eulerChar_pi_fintype {𝕜 : Type u} {ι : Type v} [CommRing 𝕜] [Fintype ι]
    (β : ι → Type w)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    [∀ i, PartialOrder (β i)] [∀ i, BoundedOrder (β i)]
    [∀ i, LocallyFiniteOrder (β i)] :
    letI : LocallyFiniteOrder ((i : ι) → β i) := Pi.locallyFiniteOrder
    letI : DecidableLE ((i : ι) → β i) := Pi.decidableLE
    eulerChar 𝕜 ((i : ι) → β i) = ∏ i, eulerChar 𝕜 (β i) := by
  classical
  let : LocallyFiniteOrder ((i : ι) → β i) := Pi.locallyFiniteOrder
  let : DecidableLE ((i : ι) → β i) := Pi.decidableLE
  revert β
  refine Fintype.induction_empty_option (P := fun ι (_ : Fintype ι) =>
    ∀ (β : ι → Type w), [∀ i, Fintype (β i)] → [∀ i, DecidableEq (β i)] →
      [∀ i, PartialOrder (β i)] → [∀ i, BoundedOrder (β i)] →
      [∀ i, LocallyFiniteOrder (β i)] →
      letI : LocallyFiniteOrder ((i : ι) → β i) := Pi.locallyFiniteOrder
      letI : DecidableLE ((i : ι) → β i) := Pi.decidableLE
      eulerChar 𝕜 ((i : ι) → β i) = ∏ i, eulerChar 𝕜 (β i)) ?equiv ?empty ?option ι
  · intro α γ _ e h β _ _ _ _ _
    let : Fintype α := Fintype.ofEquiv γ e.symm
    let : LocallyFiniteOrder ((i : γ) → β i) := Pi.locallyFiniteOrder
    let : DecidableLE ((i : γ) → β i) := Pi.decidableLE
    let : LocallyFiniteOrder ((i : α) → β (e i)) := Pi.locallyFiniteOrder
    let : DecidableLE ((i : α) → β (e i)) := Pi.decidableLE
    have hleft := h (fun a => β (e a))
    calc
      eulerChar 𝕜 ((i : γ) → β i) = eulerChar 𝕜 ((i : α) → β (e i)) := by
        exact eulerChar_pi_congrLeft (𝕜 := 𝕜) e
      _ = ∏ a, eulerChar 𝕜 (β (e a)) := by
        exact hleft
      _ = ∏ i, eulerChar 𝕜 (β i) := by
        exact Equiv.prod_comp e (fun i => eulerChar 𝕜 (β i))
  · intro β _ _ _ _ _
    let : LocallyFiniteOrder ((i : PEmpty) → β i) := Pi.locallyFiniteOrder
    let : DecidableLE ((i : PEmpty) → β i) := Pi.decidableLE
    have : Subsingleton ((i : PEmpty) → β i) := inferInstance
    rw [eulerChar_eq_one_of_subsingleton (𝕜 := 𝕜) (α := ((i : PEmpty) → β i))]
    simp
  · intro α _ h β _ _ _ _ _
    let : LocallyFiniteOrder ((i : Option α) → β i) := Pi.locallyFiniteOrder
    let : DecidableLE ((i : Option α) → β i) := Pi.decidableLE
    let : LocallyFiniteOrder ((i : α) → β (some i)) := Pi.locallyFiniteOrder
    let : DecidableLE ((i : α) → β (some i)) := Pi.decidableLE
    rw [eulerChar_pi_option (𝕜 := 𝕜) (β := β)]
    rw [h (fun a => β (some a))]
    rw [Fintype.prod_option]

end IncidenceAlgebra
