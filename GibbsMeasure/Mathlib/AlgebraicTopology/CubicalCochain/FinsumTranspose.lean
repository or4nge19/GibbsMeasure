/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.CodiffSupport
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Summation by parts for finitely supported cochains

On a lattice `X` that need not be finite, the adjoint coboundary is the transpose of the
coboundary for finitely supported cochains: for every cochain `u` and every finitely supported
`v`, `∑ᶠ c, (d u) c * v c = ∑ᶠ c, u c * (d* v) c` (`finsum_coboundary_mul`; for a bilinear
pairing `finsum_coboundary_bilinear`, on total cochains `finsum_totalCoboundary_bilinear`). The
finite version `sum_coboundary_mul` asks `X` finite; here the reindexing `x ↦ x + e j` is that of
`finsum`, and the supports are finite: `d* v` has finite support with `v`
(`finite_support_codiff`, from the locality `exists_ne_zero_of_codiff_apply_ne_zero`).

* `finsum_eq_sum_sum_of_site_mem`: a `finsum` over the cells based in a finite set of sites is the
  double sum over the sites and the directions; `finite_setOf_site_mem`,
  `finite_support_of_site_mem`: those cells are finitely many.
-/

@[expose] public section

open Finset Function

namespace CubicalCochain

open CubicalCell

variable {X ι S R : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] [CommRing S]
  [AddCommGroup R] [Module S R]

/-! ### Total cochains -/

/-- **Summation by parts for a finitely supported total cochain**: for every bilinear pairing `B`,
every `U` and every `V` with finitely many nonzero values `V x`,
`∑ᶠ x, ∑_J B (d U x J) (V x J) = ∑ᶠ x, ∑_I B (U x I) (d* V x I)` (no finiteness of `X`). -/
theorem finsum_totalCoboundary_bilinear {N P : Type*} [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module S P] (B : R →ₗ[S] N →ₗ[S] P) (e : ι → X) (U : X → Finset ι → R)
    {V : X → Finset ι → N} (hV : (support V).Finite) :
    ∑ᶠ x, ∑ J, B (totalCoboundary e U x J) (V x J) =
      ∑ᶠ x, ∑ I, B (U x I) (totalCodiff e V x I) := by
  have h₁ : ∀ x, ∑ J, B (totalCoboundary e U x J) (V x J) =
      ∑ j, (∑ I, B (U (x + e j) I) (contract j (V x) I) -
        ∑ I, B (U x I) (contract j (V x) I)) := fun x ↦ by
    simp only [totalCoboundary_apply', Finset.sum_apply, map_sum, LinearMap.sum_apply]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_wedge_bilinear, ← sum_sub_distrib]
    simp [fwdDiff]
  have h₂ : ∀ x, ∑ I, B (U x I) (totalCodiff e V x I) =
      ∑ j, (∑ I, B (U x I) (contract j (V (x - e j)) I) -
        ∑ I, B (U x I) (contract j (V x) I)) := fun x ↦ by
    simp only [totalCodiff_apply', Finset.sum_apply, map_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun I _ ↦ ?_
    simp [fwdDiff, sub_eq_add_neg]
  have hz : ∀ (j : ι) (W : Finset ι → N) (f : Finset ι → R), W = 0 →
      ∑ I, B (f I) (contract j W I) = 0 := fun j W f hW ↦ by
    subst hW
    simp
  have hA : ∀ j, (support fun x ↦ ∑ I, B (U (x + e j) I) (contract j (V x) I)).Finite :=
    fun j ↦ hV.subset fun x hx h ↦ (mem_support.1 hx) (hz j _ _ h)
  have hD : ∀ j, (support fun x ↦ ∑ I, B (U x I) (contract j (V x) I)).Finite :=
    fun j ↦ hV.subset fun x hx h ↦ (mem_support.1 hx) (hz j _ _ h)
  have hC : ∀ j, (support fun x ↦ ∑ I, B (U x I) (contract j (V (x - e j)) I)).Finite :=
    fun j ↦ (hV.preimage sub_left_injective.injOn).subset fun x hx h ↦
      (mem_support.1 hx) (hz j _ _ h)
  simp only [h₁, h₂]
  rw [finsum_sum_comm _ _ fun j _ ↦ ((hA j).union (hD j)).subset (support_sub _ _),
    finsum_sum_comm _ _ fun j _ ↦ ((hC j).union (hD j)).subset (support_sub _ _)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [finsum_sub_distrib (hA j) (hD j), finsum_sub_distrib (hC j) (hD j)]
  congr 1
  rw [← finsum_comp_equiv (Equiv.addRight (e j))
    (f := fun x ↦ ∑ I, B (U x I) (contract j (V (x - e j)) I))]
  simp only [Equiv.coe_addRight, add_sub_cancel_right]

/-! ### Cochains -/

variable {k : ℕ}

omit [AddCommGroup X] [LinearOrder ι] [Fintype ι] in
/-- **A cochain of finite support has a total cochain of finite support.** -/
theorem finite_support_extend {v : CubicalCell X ι k → R} (hv : (support v).Finite) :
    (support (extend k v)).Finite := by
  refine (hv.image CubicalCell.site).subset fun x hx ↦ ?_
  obtain ⟨I, hI⟩ := Function.ne_iff.1 (mem_support.1 hx)
  rw [extend_apply] at hI
  split_ifs at hI with h
  · exact ⟨_, hI, rfl⟩
  · exact absurd rfl hI

omit [AddCommGroup X] [LinearOrder ι] [Fintype ι] in
/-- **The cells based in a finite set of sites are finitely many.** -/
theorem finite_setOf_site_mem [Finite ι] {T : Set X} (hT : T.Finite) :
    {c : CubicalCell X ι k | c.site ∈ T}.Finite :=
  ((hT.prod (Set.finite_univ (α := Set.powersetCard ι k))).preimage
    equivProd.injective.injOn).subset fun _ hc ↦ ⟨hc, Set.mem_univ _⟩

omit [AddCommGroup X] [LinearOrder ι] [Fintype ι] in
/-- **A cochain vanishing off the cells based in a finite set of sites is finitely supported.** -/
theorem finite_support_of_site_mem [Finite ι] {M : Type*} [Zero M] {T : Set X} (hT : T.Finite)
    {g : CubicalCell X ι k → M} (hg : ∀ c, g c ≠ 0 → c.site ∈ T) : (support g).Finite :=
  (finite_setOf_site_mem hT).subset fun c hc ↦ hg c (mem_support.1 hc)

omit [AddCommGroup X] [LinearOrder ι] in
/-- **A `finsum` over the cells based in a finite set of sites** is the double sum over the sites
and the directions. -/
theorem finsum_eq_sum_sum_of_site_mem {M : Type*} [AddCommMonoid M] {T : Finset X}
    {g : CubicalCell X ι k → M} (hg : ∀ c, g c ≠ 0 → c.site ∈ T) :
    ∑ᶠ c, g c = ∑ x ∈ T, ∑ I : Set.powersetCard ι k, g ⟨x, I⟩ := by
  classical
  rw [finsum_eq_sum_of_support_subset g (s := (T ×ˢ (univ : Finset (Set.powersetCard ι k))).map
    equivProd.symm.toEmbedding) fun c hc ↦ ?_, sum_map, sum_product]
  · rfl
  · rw [coe_map, Set.mem_image]
    exact ⟨(c.site, c.dirs), mem_coe.2 (mem_product.2 ⟨hg c (mem_support.1 hc), mem_univ _⟩),
      rfl⟩

/-- **`d*` of a finitely supported cochain is finitely supported** (`d*` is local). -/
theorem finite_support_codiff (e : ι → X) {v : CubicalCell X ι (k + 1) → R}
    (hv : (support v).Finite) : (support (codiff e k v)).Finite := by
  classical
  have hT : ((fun q : CubicalCell X ι (k + 1) × Option ι ↦ q.1.site + q.2.elim 0 e) ''
      (support v ×ˢ Set.univ)).Finite := (hv.prod Set.finite_univ).image _
  refine ((hT.prod (Set.finite_univ (α := Set.powersetCard ι k))).preimage
    equivProd.injective.injOn).subset fun c hc ↦ ?_
  obtain ⟨c', hv', -, hs⟩ := exists_ne_zero_of_codiff_apply_ne_zero (mem_support.1 hc)
  refine ⟨?_, Set.mem_univ _⟩
  rcases hs with hs | ⟨j, -, -, hs⟩
  · exact ⟨(c', none), ⟨hv', Set.mem_univ _⟩, by simp [hs]⟩
  · exact ⟨(c', some j), ⟨hv', Set.mem_univ _⟩, by simp [hs]⟩

omit [AddCommGroup X] [LinearOrder ι] in
/-- **A finitely supported pairing of cochains is that of their extensions**, as a `finsum`. -/
theorem finsum_bilinear_eq_finsum_extend_bilinear {N P : Type*} [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module S P] (B : R →ₗ[S] N →ₗ[S] P) (u : CubicalCell X ι k → R)
    {v : CubicalCell X ι k → N} (hv : (support v).Finite) :
    ∑ᶠ c, B (u c) (v c) = ∑ᶠ x, ∑ I, B (extend k u x I) (extend k v x I) := by
  classical
  have hf : (support fun q : X × Set.powersetCard ι k ↦
      B (u (equivProd.symm q)) (v (equivProd.symm q))).Finite :=
    (hv.preimage equivProd.symm.injective.injOn).subset fun q hq h ↦
      (mem_support.1 hq) (by rw [h, map_zero])
  rw [← finsum_comp_equiv equivProd.symm (f := fun c ↦ B (u c) (v c)), finsum_curry _ hf]
  refine finsum_congr fun x ↦ ?_
  rw [finsum_eq_sum_of_fintype]
  rw [← sum_filter_add_sum_filter_not univ (fun I : Finset ι ↦ #I = k)]
  rw [sum_eq_zero (s := univ.filter fun I : Finset ι ↦ ¬#I = k) fun I hI ↦ by
    rw [extend_apply_of_card_ne _ _ (mem_filter.1 hI).2, map_zero,
      LinearMap.zero_apply], add_zero]
  rw [sum_subtype (p := (· ∈ Set.powersetCard ι k))
    (F := inferInstanceAs (Fintype (Set.powersetCard ι k)))
    (univ.filter fun I : Finset ι ↦ #I = k) (fun I ↦ by simp [Set.powersetCard.mem_iff])]
  simp

/-- **Summation by parts for a finitely supported cochain** (`d*` is the transpose of `d` on
every lattice): for every bilinear pairing `B`, every `u` and every finitely supported `v`,
`∑ᶠ c, B (d u c) (v c) = ∑ᶠ c, B (u c) (d* v c)`. -/
theorem finsum_coboundary_bilinear {N P : Type*} [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module S P] (B : R →ₗ[S] N →ₗ[S] P) (e : ι → X)
    (u : CubicalCell X ι k → R) {v : CubicalCell X ι (k + 1) → N} (hv : (support v).Finite) :
    ∑ᶠ c, B (coboundary e k u c) (v c) = ∑ᶠ c, B (u c) (codiff e k v c) := by
  rw [finsum_bilinear_eq_finsum_extend_bilinear B _ hv,
    finsum_bilinear_eq_finsum_extend_bilinear B _ (finite_support_codiff e hv),
    extend_coboundary, extend_codiff]
  exact finsum_totalCoboundary_bilinear B e _ (finite_support_extend hv)

section

variable {R : Type*} [CommRing R]

/-- **Summation by parts for a finitely supported cochain**:
`∑ᶠ c, (d u) c * v c = ∑ᶠ c, u c * (d* v) c` for every `u` and every finitely supported `v`, on
every lattice. -/
theorem finsum_coboundary_mul (e : ι → X) (u : CubicalCell X ι k → R)
    {v : CubicalCell X ι (k + 1) → R} (hv : (support v).Finite) :
    ∑ᶠ c, coboundary e k u c * v c = ∑ᶠ c, u c * codiff e k v c :=
  finsum_coboundary_bilinear (LinearMap.lsmul R R) e u hv

end

end CubicalCochain
