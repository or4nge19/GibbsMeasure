/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Hodge
import Mathlib.Tactic.Abel

/-!
# Covariant cubical coboundary

A link field transports coefficients from the endpoint of a link to its starting site.
The covariant coboundary replaces forward differences in the cubical Koszul differential
by these transported differences. Cochains take values in an additive commutative group
with a distributive group action; every component is based at the lowest vertex of its cell.

The degree-zero formula is the covariant lattice gradient. Its square compares the two
transports across a plaquette. The trivial field gives the ordinary cubical coboundary.
-/

@[expose] public section

open Finset CubicalCell

namespace CubicalCochain

/-- The forward difference with a distributive transport from each endpoint.
This primitive does not require an order or a finite set of directions. -/
def covariantFwdDiff {X G M : Type*} [Add X] [Group G] [AddCommGroup M]
    [DistribMulAction G M] (a : X) (A : X → G) : (X → M) →+ X → M where
  toFun u x := A x • u (x + a) - u x
  map_zero' := by ext x; simp
  map_add' u v := by ext x; simp [smul_add, add_sub_add_comm]

@[simp]
theorem covariantFwdDiff_apply {X G M : Type*} [Add X] [Group G] [AddCommGroup M]
    [DistribMulAction G M] (a : X) (A : X → G) (u : X → M) (x : X) :
    covariantFwdDiff a A u x = A x • u (x + a) - u x := rfl

/-- The incoming transported difference, adjoint to `covariantFwdDiff` for an invariant pairing.
No commutativity of translations, order, or finite set of directions is needed. -/
def covariantBwdDiff {X G M : Type*} [AddGroup X] [Group G] [AddCommGroup M]
    [DistribMulAction G M] (a : X) (A : X → G) : (X → M) →+ X → M where
  toFun u x := (A (x - a))⁻¹ • u (x - a) - u x
  map_zero' := by ext x; simp
  map_add' u v := by ext x; simp [smul_add, add_sub_add_comm]

@[simp]
theorem covariantBwdDiff_apply {X G M : Type*} [AddGroup X] [Group G] [AddCommGroup M]
    [DistribMulAction G M] (a : X) (A : X → G) (u : X → M) (x : X) :
    covariantBwdDiff a A u x = (A (x - a))⁻¹ • u (x - a) - u x := rfl

variable {X ι G R M : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι]
  [Group G] [AddCommGroup M] [DistribMulAction G M]

/-- The Koszul differential of the transported forward differences. -/
noncomputable def totalCovariantCoboundary (e : ι → X) (A : CubicalCell X ι 1 → G) :
    (X → Finset ι → M) →+ X → Finset ι → M where
  map_zero' := by ext x I; simp [wedge_apply_zsmul]
  toFun U x := ∑ j, wedge j
    (fun I ↦ covariantFwdDiff (e j) (fun x ↦ A (linkEquiv (x, j)))
      (fun x ↦ U x I) x)
  map_add' U V := by
    ext x I
    simp only [Pi.add_apply, Finset.sum_apply, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases h : j ∈ I <;> simp [wedge_apply_zsmul, h, smul_add, add_sub_add_comm]

/-- The signed sum of transported differences over the faces of a cube. -/
theorem totalCovariantCoboundary_apply (e : ι → X) (A : CubicalCell X ι 1 → G)
    (U : X → Finset ι → M) (x : X) (J : Finset ι) :
    totalCovariantCoboundary e A U x J =
      ∑ j ∈ J, (-1 : ℤ) ^ #{i ∈ J | i < j} •
        (A (linkEquiv (x, j)) • U (x + e j) (J.erase j) - U x (J.erase j)) := by
  change (∑ j, wedge j
    (fun I ↦ A (linkEquiv (x, j)) • U (x + e j) I - U x I)) J = _
  rw [Finset.sum_apply, ← sum_filter_add_sum_filter_not univ (· ∈ J)]
  simp only [wedge_apply_zsmul]
  rw [sum_eq_zero fun j hj ↦ ite_eq_right (mem_filter.1 hj).2, add_zero,
    filter_mem_eq_inter, univ_inter]
  exact sum_congr rfl fun j hj ↦ ite_eq_left hj

/-- The covariant differential raises degree by one. -/
theorem totalCovariantCoboundary_apply_of_card_ne {e : ι → X}
    {A : CubicalCell X ι 1 → G} {k : ℕ} {U : X → Finset ι → M}
    (hU : ∀ x I, #I ≠ k → U x I = 0) (x : X) {J : Finset ι} (hJ : #J ≠ k + 1) :
    totalCovariantCoboundary e A U x J = 0 := by
  rw [totalCovariantCoboundary_apply]
  refine sum_eq_zero fun j hj ↦ ?_
  have hne : #(J.erase j) ≠ k := by
    rw [card_erase_of_mem hj]
    have := card_pos.2 ⟨j, hj⟩
    omega
  rw [hU _ _ hne, hU _ _ hne, smul_zero, sub_self, smul_zero]

/-- The covariant coboundary on module-valued cubical cochains. -/
noncomputable def covariantCoboundary (e : ι → X) (A : CubicalCell X ι 1 → G) (k : ℕ) :
    (CubicalCell X ι k → M) →+ CubicalCell X ι (k + 1) → M where
  toFun u c := ∑ j ∈ (c.dirs : Finset ι),
    (-1 : ℤ) ^ #{i ∈ (c.dirs : Finset ι) | i < j} •
      covariantFwdDiff (e j) (fun x ↦ A (linkEquiv (x, j)))
        (fun x ↦ extend k u x ((c.dirs : Finset ι).erase j)) c.site
  map_zero' := by ext c; simp
  map_add' u v := by
    ext c
    simp only [map_add, Pi.add_apply, Finset.sum_add_distrib, covariantFwdDiff_apply,
      smul_add, add_sub_add_comm]

variable {e : ι → X} {A : CubicalCell X ι 1 → G} {k : ℕ}

theorem extend_covariantCoboundary (u : CubicalCell X ι k → M) :
    extend (k + 1) (covariantCoboundary e A k u) =
      totalCovariantCoboundary e A (extend k u) := by
  have h : covariantCoboundary e A k u =
      restrict (k + 1) (totalCovariantCoboundary e A (extend k u)) := by
    ext c
    exact (totalCovariantCoboundary_apply _ _ _ _ _).symm
  rw [h]
  exact extend_restrict fun x _ hJ ↦ totalCovariantCoboundary_apply_of_card_ne
    (fun x _ hI ↦ extend_apply_of_card_ne u x hI) x hJ

omit [Fintype ι] in
/-- The finite-face formula needs no finiteness of the ambient directions. -/
theorem covariantCoboundary_apply (u : CubicalCell X ι k → M)
    (c : CubicalCell X ι (k + 1)) :
    covariantCoboundary e A k u c = ∑ j ∈ (c.dirs : Finset ι),
      (-1 : ℤ) ^ #{i ∈ (c.dirs : Finset ι) | i < j} •
        (A (linkEquiv (c.site, j)) •
          extend k u (c.site + e j) ((c.dirs : Finset ι).erase j) -
          extend k u c.site ((c.dirs : Finset ι).erase j)) := rfl

/-- The trivial field recovers the ordinary coboundary in every degree. -/
@[simp]
theorem totalCovariantCoboundary_one (e : ι → X) :
    totalCovariantCoboundary (G := G) (M := M) e 1 = totalCoboundary e := by
  ext U x I
  simp [totalCovariantCoboundary, totalCoboundary, fwdDiff,
    wedge_apply_zsmul, smul_sub]

omit [Fintype ι] in
@[simp]
theorem covariantCoboundary_one (e : ι → X) (k : ℕ) :
    covariantCoboundary (G := G) (M := M) e 1 k = coboundary e k := by
  ext u c
  simp [covariantCoboundary_apply, coboundary_apply_zsmul]

omit [Fintype ι] in
/-- Degree zero is the transported forward difference along a link. -/
theorem covariantCoboundary_zero_apply (u : CubicalCell X ι 0 → M) (x : X) (j : ι) :
    covariantCoboundary e A 0 u (linkEquiv (x, j)) =
      A (linkEquiv (x, j)) • u (vertexEquiv (x + e j)) - u (vertexEquiv x) := by
  rw [covariantCoboundary_apply, linkEquiv_apply, Set.powersetCard.val_ofCard,
    sum_singleton, erase_singleton, filter_singleton,
    ite_eq_right (lt_irrefl j), card_empty, pow_zero, one_smul,
    extend_apply_of_card_eq _ _ card_empty, extend_apply_of_card_eq _ _ card_empty]
  rfl

omit [Fintype ι] in
/-- Degree one compares the transported values on the four boundary links. -/
theorem covariantCoboundary_one_apply (u : CubicalCell X ι 1 → M) (x : X)
    {i j : ι} (h : i < j) :
    covariantCoboundary e A 1 u (plaquetteEquiv (x, ⟨(i, j), h⟩)) =
      u (linkEquiv (x, i)) + A (linkEquiv (x, i)) • u (linkEquiv (x + e i, j)) -
        A (linkEquiv (x, j)) • u (linkEquiv (x + e j, i)) - u (linkEquiv (x, j)) := by
  have h1 : ({i, j} : Finset ι).erase i = {j} := by
    rw [erase_insert (by simpa using h.ne)]
  have h2 : ({i, j} : Finset ι).erase j = {i} := by
    rw [erase_insert_of_ne h.ne, erase_singleton, insert_empty_eq]
  have c1 : #{a ∈ ({i, j} : Finset ι) | a < i} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨lt_irrefl i, h.not_gt⟩
  have c2 : #{a ∈ ({i, j} : Finset ι) | a < j} = 1 := by
    rw [card_eq_one]
    exact ⟨i, by ext a; simp only [mem_filter, mem_insert, mem_singleton]; grind⟩
  rw [covariantCoboundary_apply, plaquetteEquiv_apply, Set.powersetCard.val_ofCard,
    sum_pair h.ne, h1, h2, c1, c2,
    extend_apply_of_card_eq _ _ (card_singleton j),
    extend_apply_of_card_eq _ _ (card_singleton j),
    extend_apply_of_card_eq _ _ (card_singleton i),
    extend_apply_of_card_eq _ _ (card_singleton i)]
  simp only [pow_zero, pow_one, one_smul, neg_smul, linkEquiv_apply]
  abel

/-- A change of frame conjugates the total covariant differential. -/
theorem totalCovariantCoboundary_gauge (g : X → G) (U : X → Finset ι → M) :
    totalCovariantCoboundary e
      (fun l ↦ g l.site * A l * (g (l.site + e (linkEquiv.symm l).2))⁻¹)
      (fun x I ↦ g x • U x I) =
        fun x I ↦ g x • totalCovariantCoboundary e A U x I := by
  ext x J
  simp only [totalCovariantCoboundary_apply, Equiv.symm_apply_apply]
  simp [mul_smul, smul_sub, smul_sum, smul_comm (g x)]

omit [Fintype ι] in
/-- Gauge covariance on cubical cochains in every degree. -/
theorem covariantCoboundary_gauge (g : X → G) (u : CubicalCell X ι k → M) :
    covariantCoboundary e
      (fun l ↦ g l.site * A l * (g (l.site + e (linkEquiv.symm l).2))⁻¹) k
      (fun c ↦ g c.site • u c) =
        fun c ↦ g c.site • covariantCoboundary e A k u c := by
  ext c
  simp only [covariantCoboundary_apply]
  have h : extend k (fun c ↦ g c.site • u c) =
      fun x I ↦ g x • extend k u x I := by
    ext x I
    by_cases h : #I = k <;> simp [extend_apply, h]
  simp only [h, Equiv.symm_apply_apply]
  simp [mul_smul, smul_sub, smul_sum, smul_comm (g c.site)]

omit [Fintype ι] in
/-- The discrete product rule uses the scalar at the endpoint of the link. -/
theorem covariantCoboundary_smul_zero [Ring R] [Module R M]
    [SMulCommClass G R M] (f : X → R) (u : CubicalCell X ι 0 → M)
    (x : X) (j : ι) :
    covariantCoboundary e A 0 (fun c ↦ f c.site • u c) (linkEquiv (x, j)) =
      f (x + e j) • covariantCoboundary e A 0 u (linkEquiv (x, j)) +
        fwdDiff (e j) f x • u (vertexEquiv x) := by
  simp only [covariantCoboundary_zero_apply, vertexEquiv_apply, fwdDiff,
    smul_comm (A _) (f _), smul_sub, sub_smul]
  abel

omit [Fintype ι] in
/-- The square of the covariant gradient is the difference of the two plaquette transports. -/
theorem covariantCoboundary_covariantCoboundary_zero
    (u : CubicalCell X ι 0 → M) (x : X) {i j : ι} (h : i < j) :
    covariantCoboundary e A 1 (covariantCoboundary e A 0 u)
      (plaquetteEquiv (x, ⟨(i, j), h⟩)) =
      (A (linkEquiv (x, i)) * A (linkEquiv (x + e i, j))) •
        u (vertexEquiv (x + e i + e j)) -
      (A (linkEquiv (x, j)) * A (linkEquiv (x + e j, i))) •
        u (vertexEquiv (x + e i + e j)) := by
  rw [covariantCoboundary_one_apply _ _ h]
  simp only [covariantCoboundary_zero_apply, smul_sub, mul_smul,
    add_right_comm x (e j) (e i)]
  abel

/-- The adjoint transported difference uses inverse transport on incoming links. -/
noncomputable def totalCovariantCodiff (e : ι → X) (A : CubicalCell X ι 1 → G) :
    (X → Finset ι → M) →+ X → Finset ι → M where
  map_zero' := by ext x I; simp [contract_apply_zsmul]
  toFun V x := ∑ j, contract j
    (fun I ↦ covariantBwdDiff (e j) (fun x ↦ A (linkEquiv (x, j)))
      (fun x ↦ V x I) x)
  map_add' U V := by
    ext x I
    simp only [Pi.add_apply, Finset.sum_apply, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases h : j ∈ I <;> simp [contract_apply_zsmul, h, smul_add, add_sub_add_comm]

/-- The covariant codifferential sums inverse transported backward differences. -/
theorem totalCovariantCodiff_apply (e : ι → X) (A : CubicalCell X ι 1 → G)
    (V : X → Finset ι → M) (x : X) (I : Finset ι) :
    totalCovariantCodiff e A V x I = ∑ j ∈ univ.filter (· ∉ I),
      (-1 : ℤ) ^ #{i ∈ I | i < j} •
        ((A (linkEquiv (x - e j, j)))⁻¹ • V (x - e j) (insert j I) - V x (insert j I)) := by
  change (∑ j, contract j
    (fun I ↦ covariantBwdDiff (e j) (fun x ↦ A (linkEquiv (x, j)))
      (fun x ↦ V x I) x)) I = _
  rw [Finset.sum_apply, ← sum_filter_add_sum_filter_not univ (· ∈ I)]
  simp only [contract_apply_zsmul]
  rw [sum_eq_zero fun j hj ↦ ite_eq_left (mem_filter.1 hj).2, zero_add]
  exact sum_congr rfl fun j hj ↦ ite_eq_right (mem_filter.1 hj).2

/-- The incoming differential lowers degree by one. -/
theorem totalCovariantCodiff_apply_of_card_ne {V : X → Finset ι → M}
    (hV : ∀ x J, #J ≠ k + 1 → V x J = 0) (x : X) {I : Finset ι} (hI : #I ≠ k) :
    totalCovariantCodiff e A V x I = 0 := by
  rw [totalCovariantCodiff_apply]
  refine sum_eq_zero fun j hj ↦ ?_
  have hne : #(insert j I) ≠ k + 1 := by
    rw [card_insert_of_notMem (mem_filter.1 hj).2]
    omega
  rw [hV _ _ hne, hV _ _ hne, smul_zero, sub_self, smul_zero]

/-- The covariant codifferential is the degree-lowering part of the incoming difference. -/
noncomputable def covariantCodiff (e : ι → X) (A : CubicalCell X ι 1 → G) (k : ℕ) :
    (CubicalCell X ι (k + 1) → M) →+ CubicalCell X ι k → M :=
  (restrict k).comp ((totalCovariantCodiff e A).comp (extend (k + 1)))

theorem extend_covariantCodiff (v : CubicalCell X ι (k + 1) → M) :
    extend k (covariantCodiff e A k v) =
      totalCovariantCodiff e A (extend (k + 1) v) :=
  extend_restrict fun x _ hI ↦ totalCovariantCodiff_apply_of_card_ne
    (fun x _ hJ ↦ extend_apply_of_card_ne v x hJ) x hI

@[simp]
theorem totalCovariantCodiff_one (e : ι → X) :
    totalCovariantCodiff (G := G) (M := M) e 1 = totalCodiff e := by
  ext U x I
  change (∑ j, contract j
    (fun I ↦ (1 : G)⁻¹ • U (x - e j) I - U x I)) I =
      (∑ j, contract j (fwdDiff (-e j) U x)) I
  simp only [inv_one, one_smul, fwdDiff, ← sub_eq_add_neg]
  congr 1

@[simp]
theorem covariantCodiff_one (e : ι → X) (k : ℕ) :
    covariantCodiff (G := G) (M := M) e 1 k = codiff e k := by
  ext u c
  simp [covariantCodiff, codiff, totalCovariantCodiff_one]

/-- The adjoint of the covariant gradient sums the incoming transported link values. -/
theorem covariantCodiff_zero_apply (v : CubicalCell X ι 1 → M) (x : X) :
    covariantCodiff e A 0 v (vertexEquiv x) =
      ∑ j, ((A (linkEquiv (x - e j, j)))⁻¹ • v (linkEquiv (x - e j, j)) -
        v (linkEquiv (x, j))) := by
  change (∑ j, contract j
    (fun I ↦ (A (linkEquiv (x - e j, j)))⁻¹ •
      extend 1 v (x - e j) I - extend 1 v x I)) ∅ = _
  rw [Finset.sum_apply]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [contract_apply_zsmul, notMem_empty, ite_false, filter_empty, card_empty,
    pow_zero, one_smul, insert_empty_eq]
  rw [extend_apply_of_card_eq _ _ (card_singleton j),
    extend_apply_of_card_eq _ _ (card_singleton j)]
  rfl

/-- The incoming degree-one differential in oriented plaquette coordinates. -/
theorem covariantCodiff_one_apply (v : CubicalCell X ι 2 → M) (x : X) (i : ι) :
    covariantCodiff e A 1 v (linkEquiv (x, i)) = ∑ j,
      if h : j < i then
        (A (linkEquiv (x - e j, j)))⁻¹ • v (plaquetteEquiv (x - e j, ⟨(j, i), h⟩)) -
          v (plaquetteEquiv (x, ⟨(j, i), h⟩))
      else if h : i < j then
        v (plaquetteEquiv (x, ⟨(i, j), h⟩)) -
          (A (linkEquiv (x - e j, j)))⁻¹ • v (plaquetteEquiv (x - e j, ⟨(i, j), h⟩))
      else 0 := by
  change totalCovariantCodiff e A (extend 2 v) x {i} = _
  rw [totalCovariantCodiff_apply, sum_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy j i with h | rfl | h
  · simp only [mem_singleton, h.ne, not_false_eq_true, ite_true, h, h.not_gt,
      filter_singleton, ite_false, card_empty, pow_zero, one_smul]
    rw [extend_apply_of_card_eq _ _ (card_pair h.ne),
      extend_apply_of_card_eq _ _ (card_pair h.ne)]
    rfl
  · simp
  · simp only [mem_singleton, h.ne.symm, not_false_eq_true, ite_true, h, h.not_gt,
      filter_singleton, card_singleton, pow_one, neg_smul, one_smul]
    rw [pair_comm j i, extend_apply_of_card_eq _ _ (card_pair h.ne),
      extend_apply_of_card_eq _ _ (card_pair h.ne)]
    simp only [neg_sub]
    rfl

/-- Summation by parts for total cochains with invariant link transports. -/
theorem sum_totalCovariantCoboundary_bilinear [CommRing R] [Module R M]
    {P : Type*} [AddCommGroup P] [Module R P]
    [Fintype X] (B : M →ₗ[R] M →ₗ[R] P)
    (hB : ∀ (l : CubicalCell X ι 1) (v w : M), B (A l • v) (A l • w) = B v w)
    (U V : X → Finset ι → M) :
    ∑ x, ∑ J, B (totalCovariantCoboundary e A U x J) (V x J) =
      ∑ x, ∑ I, B (U x I) (totalCovariantCodiff e A V x I) := by
  have adj (l : CubicalCell X ι 1) (a b : M) :
      B (A l • a) b = B a ((A l)⁻¹ • b) := by
    simpa using hB l a ((A l)⁻¹ • b)
  have h₁ : ∀ x, ∑ J, B (totalCovariantCoboundary e A U x J) (V x J) =
      ∑ j, (∑ I, B (U (x + e j) I) ((A (linkEquiv (x, j)))⁻¹ •
        contract j (V x) I) -
        ∑ I, B (U x I) (contract j (V x) I)) := fun x ↦ by
    change ∑ J, B ((∑ j, wedge j
      (fun I ↦ A (linkEquiv (x, j)) • U (x + e j) I - U x I)) J) (V x J) = _
    simp only [Finset.sum_apply, map_sum, LinearMap.sum_apply]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_wedge_bilinear, ← sum_sub_distrib]
    simp [adj]
  have h₂ : ∀ x, ∑ I, B (U x I) (totalCovariantCodiff e A V x I) =
      ∑ j, (∑ I, B (U x I) ((A (linkEquiv (x - e j, j)))⁻¹ •
        contract j (V (x - e j)) I) -
        ∑ I, B (U x I) (contract j (V x) I)) := fun x ↦ by
    change ∑ I, B (U x I) ((∑ j, contract j
      (fun I ↦ covariantBwdDiff (e j) (fun x ↦ A (linkEquiv (x, j)))
      (fun x ↦ V x I) x)) I) = _
    simp only [Finset.sum_apply, map_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun I _ ↦ ?_
    by_cases h : j ∈ I <;> simp [contract_apply_zsmul, h, smul_sub, smul_comm ((A _)⁻¹)]
  simp only [h₁, h₂, sum_sub_distrib]
  congr 1
  rw [sum_comm, sum_comm (f := fun x j ↦
    ∑ I, B (U x I) ((A (linkEquiv (x - e j, j)))⁻¹ •
      contract j (V (x - e j)) I))]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← (Equiv.subRight (e j)).sum_comp]
  simp

/-- The incoming covariant differential is adjoint in every degree when transports
preserve the coefficient pairing. -/
theorem sum_covariantCoboundary_bilinear [CommRing R] [Module R M]
    {P : Type*} [AddCommGroup P] [Module R P]
    [Fintype X] (B : M →ₗ[R] M →ₗ[R] P)
    (hB : ∀ (l : CubicalCell X ι 1) (v w : M), B (A l • v) (A l • w) = B v w)
    (u : CubicalCell X ι k → M) (v : CubicalCell X ι (k + 1) → M) :
    ∑ c, B (covariantCoboundary e A k u c) (v c) =
      ∑ c, B (u c) (covariantCodiff e A k v c) := by
  rw [sum_bilinear_eq_sum_extend_bilinear, sum_bilinear_eq_sum_extend_bilinear,
    extend_covariantCoboundary, extend_covariantCodiff,
    sum_totalCovariantCoboundary_bilinear B hB]


section Linear

variable (S : Type*) [Semiring S] [Module S M] [SMulCommClass G S M]

/-- Scalar multiplication commutes with the transported total differential. -/
@[simp]
theorem totalCovariantCoboundary_smul (e : ι → X) (A : CubicalCell X ι 1 → G)
    (r : S) (U : X → Finset ι → M) :
    totalCovariantCoboundary e A (r • U) = r • totalCovariantCoboundary e A U := by
  ext x I
  simp only [totalCovariantCoboundary_apply, Pi.smul_apply, smul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  simp [smul_comm (A _) r, ← smul_sub, smul_comm ((-1 : ℤ) ^ _) r]

/-- The total transported differential as an explicitly scalar-linear map. -/
noncomputable def totalCovariantCoboundaryₗ (e : ι → X) (A : CubicalCell X ι 1 → G) :
    (X → Finset ι → M) →ₗ[S] X → Finset ι → M :=
  { totalCovariantCoboundary e A with map_smul' := totalCovariantCoboundary_smul S e A }

@[simp]
theorem totalCovariantCoboundaryₗ_apply (e : ι → X) (A : CubicalCell X ι 1 → G)
    (U : X → Finset ι → M) :
    totalCovariantCoboundaryₗ S e A U = totalCovariantCoboundary e A U := rfl

/-- Scalar multiplication commutes with the transported total differential. -/
@[simp]
theorem totalCovariantCodiff_smul (e : ι → X) (A : CubicalCell X ι 1 → G)
    (r : S) (U : X → Finset ι → M) :
    totalCovariantCodiff e A (r • U) = r • totalCovariantCodiff e A U := by
  ext x I
  simp only [totalCovariantCodiff_apply, Pi.smul_apply, smul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  simp [smul_comm ((A _)⁻¹) r, ← smul_sub, smul_comm ((-1 : ℤ) ^ _) r]

/-- The total transported differential as an explicitly scalar-linear map. -/
noncomputable def totalCovariantCodiffₗ (e : ι → X) (A : CubicalCell X ι 1 → G) :
    (X → Finset ι → M) →ₗ[S] X → Finset ι → M :=
  { totalCovariantCodiff e A with map_smul' := totalCovariantCodiff_smul S e A }

@[simp]
theorem totalCovariantCodiffₗ_apply (e : ι → X) (A : CubicalCell X ι 1 → G)
    (U : X → Finset ι → M) :
    totalCovariantCodiffₗ S e A U = totalCovariantCodiff e A U := rfl

omit [Fintype ι] in
/-- Scalar multiplication commutes with the covariant differential. -/
@[simp]
theorem covariantCoboundary_smul (r : S) (u : CubicalCell X ι k → M) :
    covariantCoboundary e A k (r • u) = r • covariantCoboundary e A k u := by
  ext c
  simp only [covariantCoboundary_apply, extend_smul, Pi.smul_apply, smul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  simp [smul_comm (A _) r, ← smul_sub, smul_comm ((-1 : ℤ) ^ _) r]

omit [Fintype ι] in
/-- The covariant differential as an explicitly scalar-linear map. -/
noncomputable def covariantCoboundaryₗ (e : ι → X) (A : CubicalCell X ι 1 → G) (k : ℕ) :
    (CubicalCell X ι k → M) →ₗ[S] CubicalCell X ι (k + 1) → M :=
  { covariantCoboundary e A k with map_smul' := covariantCoboundary_smul S }

omit [Fintype ι] in
@[simp]
theorem covariantCoboundaryₗ_apply (u : CubicalCell X ι k → M) :
    covariantCoboundaryₗ S e A k u = covariantCoboundary e A k u := rfl

/-- Scalar multiplication commutes with the covariant differential. -/
@[simp]
theorem covariantCodiff_smul (r : S) (u : CubicalCell X ι (k + 1) → M) :
    covariantCodiff e A k (r • u) = r • covariantCodiff e A k u := by
  change restrict k (totalCovariantCodiff e A (extend (k + 1) (r • u))) = _
  rw [extend_smul, totalCovariantCodiff_smul S, restrict_smul]
  rfl

/-- The covariant differential as an explicitly scalar-linear map. -/
noncomputable def covariantCodiffₗ (e : ι → X) (A : CubicalCell X ι 1 → G) (k : ℕ) :
    (CubicalCell X ι (k + 1) → M) →ₗ[S] CubicalCell X ι k → M :=
  { covariantCodiff e A k with map_smul' := covariantCodiff_smul S }

@[simp]
theorem covariantCodiffₗ_apply (u : CubicalCell X ι (k + 1) → M) :
    covariantCodiffₗ S e A k u = covariantCodiff e A k u := rfl

end Linear

end CubicalCochain
