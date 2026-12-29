/-
Copyright (c) 2026 AxiomaticX. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Order.Hom.Set
public import GibbsMeasure.Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import GibbsMeasure.Mathlib.Data.Setoid.Finite
public import GibbsMeasure.Mathlib.GroupTheory.Perm.Cycle.Setoid
public import GibbsMeasure.Mathlib.Order.Interval.Finset
public import GibbsMeasure.Mathlib.Order.LocallyFinite.Pi

/-!
# Incidence algebra for equivalence-relation intervals

This file connects the finite partition-lattice substrate in `Setoid.Finite` with Mathlib's
incidence-algebra Möbius function.

The main bridge is `Setoid.mu_correspondence_apply`: Möbius values are preserved by
`Setoid.correspondence`, the order isomorphism between the interval of equivalence relations above
`r` and the full equivalence-relation lattice on `Quotient r`.  The endpoint form
`Setoid.mu_correspondence_self_top` is the recurrence-facing shape used to reduce interval Möbius
calculations to quotient partition lattices.

## Tags

setoid, partition lattice, incidence algebra, Möbius function

Ported from ManyBody `ManyBody/ToMathlib/Data/Setoid/IncidenceAlgebra.lean`
at `1a9977c0` (module patch `99c9a1fe`).
Adapted to the Mathlib linter set: proof-local instances by `let`/`have`; the `DecidableLE`,
`DecidableEq` and `Fintype` arguments absent from statements are dropped (`classical`, and a
`Finite (Setoid c)` argument read by `Fintype.ofFinite` in
`eulerChar_lowerInterval_eq_prod_classes`); `Set.orderIsoOfEq` for the deprecated
`OrderIso.setCongr`.
-/

@[expose] public section


namespace Setoid

universe u v

variable {𝕜 α : Type*} {r : Setoid α}

/-- Closed-form factor for the bottom-to-top Möbius value of a finite partition lattice.

For a finite type with `n` elements this is \((-1)^{n-1}(n-1)!\), with natural subtraction making
the empty case equal to `1`. -/
def partitionMobiusFactor (𝕜 : Type*) [CommRing 𝕜] (α : Type*) [Fintype α] : 𝕜 :=
  (-1 : 𝕜) ^ (Fintype.card α - 1) * (Nat.factorial (Fintype.card α - 1) : 𝕜)

@[simp]
theorem partitionMobiusFactor_card_eq_zero [CommRing 𝕜] [Fintype α]
    (hα : Fintype.card α = 0) : partitionMobiusFactor 𝕜 α = 1 := by
  simp [partitionMobiusFactor, hα]

@[simp]
theorem partitionMobiusFactor_card_eq_one [CommRing 𝕜] [Fintype α]
    (hα : Fintype.card α = 1) : partitionMobiusFactor 𝕜 α = 1 := by
  simp [partitionMobiusFactor, hα]

@[simp]
theorem partitionMobiusFactor_of_subsingleton [CommRing 𝕜] [Fintype α] [Subsingleton α] :
    partitionMobiusFactor 𝕜 α = 1 := by
  have hle : Fintype.card α ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  have hcases : Fintype.card α = 0 ∨ Fintype.card α = 1 := by omega
  rcases hcases with h | h
  · exact partitionMobiusFactor_card_eq_zero h
  · exact partitionMobiusFactor_card_eq_one h

/-- The closed-form partition-Möbius factor depends only on cardinality. -/
theorem partitionMobiusFactor_congr_card {β : Type*} [CommRing 𝕜] [Fintype α]
    [Fintype β] (h : Fintype.card α = Fintype.card β) :
    partitionMobiusFactor 𝕜 α = partitionMobiusFactor 𝕜 β := by
  simp [partitionMobiusFactor, h]

/-- Product of closed-form partition-lattice factors over the blocks of a partition. -/
def partitionMobiusBlockFactor (𝕜 : Type*) [CommRing 𝕜] {α : Type*} (r : Setoid α)
    [Fintype r.classes] [∀ c : r.classes, Fintype (c : Set α)] : 𝕜 :=
  ∏ c : r.classes, partitionMobiusFactor 𝕜 (c : Set α)

@[simp]
theorem partitionMobiusBlockFactor_eq_prod [CommRing 𝕜] {r : Setoid α}
    [Fintype r.classes] [∀ c : r.classes, Fintype (c : Set α)] :
    partitionMobiusBlockFactor 𝕜 r =
      ∏ c : r.classes, partitionMobiusFactor 𝕜 (c : Set α) :=
  rfl

/-- The closed-form block factor for a partition, with finite quotient/class instances installed.

This is the summand used when summing over all partitions of a finite type.  It keeps the
instance-heavy `partitionMobiusBlockFactor` expression out of finite-sum statements. -/
noncomputable def partitionMobiusWeight (𝕜 : Type*) [CommRing 𝕜] {α : Type*} [Fintype α]
    (r : Setoid α) : 𝕜 :=
  letI : Fintype (Quotient r) := quotientFintype r
  letI : Fintype r.classes := classesFintype r
  letI (c : r.classes) : Fintype (c : Set α) := by
    classical
    infer_instance
  partitionMobiusBlockFactor 𝕜 r

theorem partitionMobiusWeight_eq_blockFactor [CommRing 𝕜] [Fintype α] (r : Setoid α) :
    partitionMobiusWeight 𝕜 r =
      letI : Fintype (Quotient r) := quotientFintype r
      letI : Fintype r.classes := classesFintype r
      letI (c : r.classes) : Fintype (c : Set α) := by
        classical
        infer_instance
      partitionMobiusBlockFactor 𝕜 r :=
  rfl

/-- The partition-Möbius block weight is the signed sum over independent top cycle-support fibers on
the classes of the partition. -/
theorem sum_prod_intCast_sign_sameCycle_setoid_eq_top_classes_eq_partitionMobiusWeight
    [CommRing 𝕜] [Fintype α] [DecidableEq α] (r : Setoid α) :
    letI : Fintype (Quotient r) := quotientFintype r
    letI : Fintype r.classes := classesFintype r
    letI (c : r.classes) : Fintype (c : Set α) := by
      classical
      infer_instance
    letI (c : r.classes) : DecidableEq (c : Set α) := by
      classical
      infer_instance
    (∑ F : ∀ c : r.classes,
        {τ : Equiv.Perm (c : Set α) // Equiv.Perm.SameCycle.setoid τ = ⊤},
        ∏ c : r.classes, (((Equiv.Perm.sign (F c).1 : ℤ) : 𝕜))) =
      partitionMobiusWeight 𝕜 r := by
  classical
  let : Fintype (Quotient r) := quotientFintype r
  let : Fintype r.classes := classesFintype r
  let (c : r.classes) : Fintype (c : Set α) := by infer_instance
  let (c : r.classes) : DecidableEq (c : Set α) := by infer_instance
  have (c : r.classes) : Nonempty (c : Set α) :=
    Fintype.card_pos_iff.mp (card_class_pos c)
  rw [Equiv.Perm.sum_prod_intCast_sign_sameCycle_setoid_eq_top_eq_prod_neg_one_pow_mul_factorial
    (β := fun c : r.classes => (c : Set α)) (R := 𝕜)]
  rw [partitionMobiusWeight, partitionMobiusBlockFactor]
  rfl

/-- The partition-Möbius block weight is the signed sum over the exact permutation fiber whose
cycle-support setoid is the given partition. -/
theorem sum_intCast_sign_sameCycle_setoid_eq_partitionMobiusWeight
    [CommRing 𝕜] [Fintype α] [DecidableEq α] (r : Setoid α) :
    letI : Fintype (Quotient r) := quotientFintype r
    letI : Fintype r.classes := classesFintype r
    letI (c : r.classes) : Fintype (c : Set α) := by
      classical
      infer_instance
    letI (c : r.classes) : DecidableEq (c : Set α) := by
      classical
      infer_instance
    (∑ σ : {σ : Equiv.Perm α // Equiv.Perm.SameCycle.setoid σ = r},
        (((Equiv.Perm.sign σ.1 : ℤ) : 𝕜))) =
      partitionMobiusWeight 𝕜 r := by
  classical
  let : Fintype (Quotient r) := quotientFintype r
  let : Fintype r.classes := classesFintype r
  let : DecidableEq r.classes := Classical.decEq _
  let (c : r.classes) : Fintype (c : Set α) := by infer_instance
  let (c : r.classes) : DecidableEq (c : Set α) := by infer_instance
  have (c : r.classes) : Nonempty (c : Set α) :=
    Fintype.card_pos_iff.mp (card_class_pos c)
  calc
    (∑ σ : {σ : Equiv.Perm α // Equiv.Perm.SameCycle.setoid σ = r},
        (((Equiv.Perm.sign σ.1 : ℤ) : 𝕜))) =
        ∑ F : ∀ c : r.classes,
          {τ : Equiv.Perm (c : Set α) // Equiv.Perm.SameCycle.setoid τ = ⊤},
          (((Equiv.Perm.sign
            (((Equiv.Perm.sameCycleSetoidEqEquivTopClassPerms r).symm F).1) : ℤ) : 𝕜)) := by
      refine Fintype.sum_equiv (Equiv.Perm.sameCycleSetoidEqEquivTopClassPerms r)
        (fun σ : {σ : Equiv.Perm α // Equiv.Perm.SameCycle.setoid σ = r} =>
          (((Equiv.Perm.sign σ.1 : ℤ) : 𝕜)))
        (fun F : ∀ c : r.classes,
          {τ : Equiv.Perm (c : Set α) // Equiv.Perm.SameCycle.setoid τ = ⊤} =>
          (((Equiv.Perm.sign
            (((Equiv.Perm.sameCycleSetoidEqEquivTopClassPerms r).symm F).1) : ℤ) : 𝕜))) ?_
      intro σ
      simp
    _ = ∑ F : ∀ c : r.classes,
          {τ : Equiv.Perm (c : Set α) // Equiv.Perm.SameCycle.setoid τ = ⊤},
          ∏ c : r.classes, (((Equiv.Perm.sign (F c).1 : ℤ) : 𝕜)) := by
      refine Finset.sum_congr rfl ?_
      intro F _hF
      change (((Equiv.Perm.sign
        (Equiv.Perm.permOfClassPerms r (fun c : r.classes => (F c).1)) : ℤ) : 𝕜)) =
        ∏ c : r.classes, (((Equiv.Perm.sign (F c).1 : ℤ) : 𝕜))
      rw [Equiv.Perm.sign_permOfClassPerms]
      norm_cast
    _ = partitionMobiusWeight 𝕜 r := by
      rw [Equiv.Perm.sum_prod_intCast_sign_sameCycle_setoid_eq_top_eq_prod_neg_one_pow_mul_factorial
        (β := fun c : r.classes => (c : Set α)) (R := 𝕜)]
      rw [partitionMobiusWeight, partitionMobiusBlockFactor]
      rfl

@[simp]
theorem partitionMobiusWeight_bot [CommRing 𝕜] [Fintype α] :
    partitionMobiusWeight 𝕜 (⊥ : Setoid α) = 1 := by
  classical
  rw [partitionMobiusWeight, partitionMobiusBlockFactor]
  refine Finset.prod_eq_one ?_
  intro c _hc
  have : Subsingleton (c : Set α) := by
    refine ⟨?_⟩
    intro x y
    apply Subtype.ext
    rcases c with ⟨c, z, rfl⟩
    simpa using x.2.trans y.2.symm
  exact partitionMobiusFactor_of_subsingleton (𝕜 := 𝕜) (α := (c : Set α))

@[simp]
theorem partitionMobiusWeight_top [CommRing 𝕜] [Fintype α] [Nonempty α] :
    partitionMobiusWeight 𝕜 (⊤ : Setoid α) = partitionMobiusFactor 𝕜 α := by
  classical
  rw [partitionMobiusWeight, partitionMobiusBlockFactor]
  have hcard : Fintype.card (⊤ : Setoid α).classes = 1 :=
    (card_classes_eq_one_iff (r := (⊤ : Setoid α))).mpr rfl
  rcases Fintype.card_eq_one_iff.mp hcard with ⟨c₀, hc₀⟩
  rw [Finset.prod_eq_single c₀]
  · apply partitionMobiusFactor_congr_card
    rcases c₀ with ⟨c, z, rfl⟩
    exact Fintype.card_congr (Equiv.Set.univ α)
  · intro c _hc hne
    exact (hne (hc₀ c)).elim
  · intro hc
    simp at hc

/-- Total weighted partition sum, where each partition contributes the product of closed-form
Möbius factors over its blocks.

The remaining pure combinatorial identity for the partition-lattice closed formula is that this
total is zero on finite types with at least two elements. -/
noncomputable def partitionMobiusTotal (𝕜 : Type*) [CommRing 𝕜] (α : Type*) [Fintype α]
    [DecidableEq α] : 𝕜 :=
  letI : Fintype (Setoid α) := Setoid.instFintype
  letI : DecidableEq (Setoid α) := Setoid.decidableEq
  ∑ r : Setoid α, partitionMobiusWeight 𝕜 r

/-- The total partition-Möbius weight is the signed sum over all permutations, grouped by their
cycle-support setoid. -/
theorem partitionMobiusTotal_eq_sum_intCast_sign
    [CommRing 𝕜] [Fintype α] [DecidableEq α] :
    partitionMobiusTotal 𝕜 α =
      ∑ σ : Equiv.Perm α, (((Equiv.Perm.sign σ : ℤ) : 𝕜)) := by
  classical
  let : Fintype (Setoid α) := Setoid.instFintype
  let : DecidableEq (Setoid α) := Setoid.decidableEq
  calc
    partitionMobiusTotal 𝕜 α =
        ∑ r : Setoid α,
          ∑ σ : {σ : Equiv.Perm α // Equiv.Perm.SameCycle.setoid σ = r},
            (((Equiv.Perm.sign σ.1 : ℤ) : 𝕜)) := by
      rw [partitionMobiusTotal]
      refine Finset.sum_congr rfl ?_
      intro r _hr
      exact (sum_intCast_sign_sameCycle_setoid_eq_partitionMobiusWeight
        (𝕜 := 𝕜) (α := α) r).symm
    _ = ∑ x : Σ r : Setoid α,
          {σ : Equiv.Perm α // Equiv.Perm.SameCycle.setoid σ = r},
          (((Equiv.Perm.sign x.2.1 : ℤ) : 𝕜)) := by
      exact (Fintype.sum_sigma
        (f := fun x : Σ r : Setoid α,
          {σ : Equiv.Perm α // Equiv.Perm.SameCycle.setoid σ = r} =>
          (((Equiv.Perm.sign x.2.1 : ℤ) : 𝕜)))).symm
    _ = ∑ σ : Equiv.Perm α, (((Equiv.Perm.sign σ : ℤ) : 𝕜)) := by
      refine Fintype.sum_equiv
        (Equiv.sigmaFiberEquiv (fun σ : Equiv.Perm α => Equiv.Perm.SameCycle.setoid σ))
        (fun x : Σ r : Setoid α,
            {σ : Equiv.Perm α // Equiv.Perm.SameCycle.setoid σ = r} =>
          (((Equiv.Perm.sign x.2.1 : ℤ) : 𝕜)))
        (fun σ : Equiv.Perm α => (((Equiv.Perm.sign σ : ℤ) : 𝕜))) ?_
      intro x
      rfl

/-- The closed-form partition-Möbius weights sum to zero on any non-subsingleton finite type. -/
theorem partitionMobiusTotal_eq_zero_of_not_subsingleton
    [CommRing 𝕜] [Fintype α] [DecidableEq α] (hα : ¬ Subsingleton α) :
    partitionMobiusTotal 𝕜 α = 0 := by
  rw [partitionMobiusTotal_eq_sum_intCast_sign]
  exact Equiv.Perm.sum_intCast_sign_eq_zero_of_not_subsingleton (α := α) (R := 𝕜) hα

/-- Split the total weighted partition sum into the discrete partition, the proper nontrivial
partitions, and the indiscrete partition. -/
theorem partitionMobiusTotal_eq_bot_add_sum_Ioo_add_top [CommRing 𝕜] [Fintype α]
    [DecidableEq α] (hα : ¬ Subsingleton α) :
    letI : DecidableEq (Setoid α) := Setoid.decidableEq
    letI : DecidableLE (Setoid α) := Setoid.decidableLE
    letI : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
    partitionMobiusTotal 𝕜 α =
      1 + (∑ r ∈ Finset.Ioo (⊥ : Setoid α) ⊤, partitionMobiusWeight 𝕜 r) +
        partitionMobiusFactor 𝕜 α := by
  classical
  let : Fintype (Setoid α) := Setoid.instFintype
  let : DecidableEq (Setoid α) := Setoid.decidableEq
  let : DecidableLE (Setoid α) := Setoid.decidableLE
  let : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
  have hbot_top : (⊥ : Setoid α) ≠ ⊤ := (bot_ne_top_iff_not_subsingleton).mpr hα
  have : Nonempty α := nonempty_of_ne_top hbot_top
  calc
    partitionMobiusTotal 𝕜 α = partitionMobiusWeight 𝕜 (⊥ : Setoid α) +
        (∑ r ∈ Finset.Ioo (⊥ : Setoid α) ⊤, partitionMobiusWeight 𝕜 r) +
        partitionMobiusWeight 𝕜 (⊤ : Setoid α) := by
      simpa [partitionMobiusTotal] using
        (Finset.sum_univ_eq_bot_add_sum_Ioo_add_top
          (f := fun r : Setoid α => partitionMobiusWeight 𝕜 r) hbot_top)
    _ = 1 + (∑ r ∈ Finset.Ioo (⊥ : Setoid α) ⊤, partitionMobiusWeight 𝕜 r) +
        partitionMobiusFactor 𝕜 α := by
      simp

/-- Base case for the closed partition-lattice Möbius formula: a subsingleton type has Euler
characteristic equal to the closed-form factor. -/
theorem eulerChar_setoid_eq_partitionMobiusFactor_of_subsingleton [CommRing 𝕜]
    [Fintype α] [DecidableEq α] [Subsingleton α] :
    letI : DecidableEq (Setoid α) := Setoid.decidableEq
    letI : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
    IncidenceAlgebra.eulerChar 𝕜 (Setoid α) = partitionMobiusFactor 𝕜 α := by
  let : DecidableEq (Setoid α) := Setoid.decidableEq
  let : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
  rw [IncidenceAlgebra.eulerChar_eq_one_of_subsingleton (𝕜 := 𝕜) (α := Setoid α)]
  rw [partitionMobiusFactor_of_subsingleton]

/-- Möbius values are preserved by `Setoid.correspondence`.

The order and decidability assumptions are intentionally explicit.  In finite applications they can
be installed locally using `Setoid.upperIntervalDecidableEq`, `Setoid.upperIntervalDecidableLE`,
and `Setoid.upperIntervalLocallyFiniteOrder`. -/
theorem mu_correspondence_apply [Ring 𝕜]
    [LocallyFiniteOrder {s : Setoid α // r ≤ s}]
    [DecidableEq {s : Setoid α // r ≤ s}]
    [LocallyFiniteOrder (Setoid (Quotient r))] [DecidableEq (Setoid (Quotient r))]
    (x y : {s : Setoid α // r ≤ s}) :
    IncidenceAlgebra.mu 𝕜 (r.correspondence x) (r.correspondence y) =
      IncidenceAlgebra.mu 𝕜 x y := by
  exact IncidenceAlgebra.mu_orderIso_apply r.correspondence x y

/-- `Setoid.mu_correspondence_apply` specialized to explicit relations above the base relation. -/
theorem mu_correspondence_mk_apply [Ring 𝕜]
    [LocallyFiniteOrder {u : Setoid α // r ≤ u}]
    [DecidableEq {u : Setoid α // r ≤ u}]
    [LocallyFiniteOrder (Setoid (Quotient r))] [DecidableEq (Setoid (Quotient r))]
    {s t : Setoid α} (hrs : r ≤ s) (hrt : r ≤ t) :
    IncidenceAlgebra.mu 𝕜 (r.correspondence ⟨s, hrs⟩) (r.correspondence ⟨t, hrt⟩) =
      IncidenceAlgebra.mu 𝕜 (⟨s, hrs⟩ : {u : Setoid α // r ≤ u}) ⟨t, hrt⟩ := by
  exact mu_correspondence_apply (𝕜 := 𝕜) ⟨s, hrs⟩ ⟨t, hrt⟩

/-- Endpoint form of `Setoid.mu_correspondence_apply`: the Möbius value of the full quotient
partition lattice equals the Möbius value of the interval from `r` to `⊤`. -/
theorem mu_correspondence_self_top [Ring 𝕜]
    [LocallyFiniteOrder {s : Setoid α // r ≤ s}]
    [DecidableEq {s : Setoid α // r ≤ s}]
    [LocallyFiniteOrder (Setoid (Quotient r))] [DecidableEq (Setoid (Quotient r))] :
    IncidenceAlgebra.mu 𝕜 (⊥ : Setoid (Quotient r)) ⊤ =
      IncidenceAlgebra.mu 𝕜 (⟨r, le_rfl⟩ : {s : Setoid α // r ≤ s}) ⟨⊤, le_top⟩ := by
  simpa [correspondence_self, correspondence_top] using
    (mu_correspondence_apply (𝕜 := 𝕜) (r := r)
      (⟨r, le_rfl⟩ : {s : Setoid α // r ≤ s}) ⟨⊤, le_top⟩)

/-- Euler characteristics are preserved by `Setoid.correspondence`.

This is the bounded-order form of `Setoid.mu_correspondence_apply`.  In finite applications, the
upper-interval assumptions can be installed with `Setoid.upperIntervalBoundedOrder`,
`Setoid.upperIntervalDecidableEq`, `Setoid.upperIntervalDecidableLE`, and
`Setoid.upperIntervalLocallyFiniteOrder`. -/
theorem eulerChar_correspondence [Ring 𝕜]
    [BoundedOrder {s : Setoid α // r ≤ s}]
    [LocallyFiniteOrder {s : Setoid α // r ≤ s}]
    [DecidableEq {s : Setoid α // r ≤ s}]
    [LocallyFiniteOrder (Setoid (Quotient r))] [DecidableEq (Setoid (Quotient r))] :
    IncidenceAlgebra.eulerChar 𝕜 (Setoid (Quotient r)) =
      IncidenceAlgebra.eulerChar 𝕜 {s : Setoid α // r ≤ s} := by
  exact IncidenceAlgebra.eulerChar_orderIso (𝕜 := 𝕜) r.correspondence

/-- The Euler characteristic of the dependent family of block partition lattices equals the Euler
characteristic of the lower interval below `r`, by `Setoid.lowerIntervalBlockOrderIso`.

The explicit instance assumptions are the finite-use surface installed locally by
`Setoid.lowerIntervalBoundedOrder`, `Setoid.lowerIntervalLocallyFiniteOrder`, and the corresponding
Pi-type instances.  This theorem only transports across the order isomorphism; expanding the
Pi-type Euler characteristic into a finite product is a separate incidence-algebra prerequisite. -/
theorem eulerChar_blockPi_eq_eulerChar_lowerInterval [Ring 𝕜]
    [BoundedOrder {s : Setoid α // s ≤ r}]
    [LocallyFiniteOrder {s : Setoid α // s ≤ r}]
    [DecidableEq {s : Setoid α // s ≤ r}]
    [BoundedOrder (∀ c : r.classes, Setoid (c : Set α))]
    [LocallyFiniteOrder (∀ c : r.classes, Setoid (c : Set α))]
    [DecidableEq (∀ c : r.classes, Setoid (c : Set α))] :
    IncidenceAlgebra.eulerChar 𝕜 (∀ c : r.classes, Setoid (c : Set α)) =
      IncidenceAlgebra.eulerChar 𝕜 {s : Setoid α // s ≤ r} := by
  exact IncidenceAlgebra.eulerChar_orderIso (𝕜 := 𝕜) (lowerIntervalBlockOrderIso r)

/-- Expand the Euler characteristic of the block-product partition lattice as a finite product
over the classes of `r`. -/
theorem eulerChar_blockPi_eq_prod_classes [CommRing 𝕜]
    [Fintype r.classes]
    [∀ c : r.classes, Fintype (Setoid (c : Set α))]
    [∀ c : r.classes, DecidableEq (Setoid (c : Set α))]
    [∀ c : r.classes, LocallyFiniteOrder (Setoid (c : Set α))] :
    letI : LocallyFiniteOrder (∀ c : r.classes, Setoid (c : Set α)) :=
      Pi.locallyFiniteOrder
    letI : DecidableLE (∀ c : r.classes, Setoid (c : Set α)) := Pi.decidableLE
    IncidenceAlgebra.eulerChar 𝕜 (∀ c : r.classes, Setoid (c : Set α)) =
      ∏ c : r.classes, IncidenceAlgebra.eulerChar 𝕜 (Setoid (c : Set α)) := by
  exact IncidenceAlgebra.eulerChar_pi_fintype (𝕜 := 𝕜)
    (β := fun c : r.classes => Setoid (c : Set α))

/-- The Euler characteristic of the lower interval below `r` factors as the product of Euler
characteristics of the partition lattices on the individual classes of `r`. -/
theorem eulerChar_lowerInterval_eq_prod_classes [CommRing 𝕜]
    [BoundedOrder {s : Setoid α // s ≤ r}]
    [LocallyFiniteOrder {s : Setoid α // s ≤ r}]
    [DecidableEq {s : Setoid α // s ≤ r}]
    [Fintype r.classes]
    [∀ c : r.classes, Finite (Setoid (c : Set α))]
    [∀ c : r.classes, DecidableEq (Setoid (c : Set α))]
    [∀ c : r.classes, LocallyFiniteOrder (Setoid (c : Set α))] :
    IncidenceAlgebra.eulerChar 𝕜 {s : Setoid α // s ≤ r} =
      ∏ c : r.classes, IncidenceAlgebra.eulerChar 𝕜 (Setoid (c : Set α)) := by
  let _ (c : r.classes) : Fintype (Setoid (c : Set α)) := Fintype.ofFinite _
  let : LocallyFiniteOrder (∀ c : r.classes, Setoid (c : Set α)) :=
    Pi.locallyFiniteOrder
  let : DecidableLE (∀ c : r.classes, Setoid (c : Set α)) := Pi.decidableLE
  calc
    IncidenceAlgebra.eulerChar 𝕜 {s : Setoid α // s ≤ r} =
        IncidenceAlgebra.eulerChar 𝕜 (∀ c : r.classes, Setoid (c : Set α)) := by
      exact (eulerChar_blockPi_eq_eulerChar_lowerInterval (𝕜 := 𝕜) (r := r)).symm
    _ = ∏ c : r.classes, IncidenceAlgebra.eulerChar 𝕜 (Setoid (c : Set α)) := by
      exact eulerChar_blockPi_eq_prod_classes (𝕜 := 𝕜) (r := r)

/-- Finite-base form of `Setoid.eulerChar_lowerInterval_eq_prod_classes`.

All interval, class, and block-lattice finiteness/decidability instances are installed from
`[Fintype α] [DecidableEq α]`, leaving only the genuine finite-base hypotheses visible. -/
theorem eulerChar_lowerInterval_eq_prod_classes_of_finite [CommRing 𝕜] [Fintype α]
    [DecidableEq α] (r : Setoid α) :
    letI : BoundedOrder {s : Setoid α // s ≤ r} := lowerIntervalBoundedOrder r
    letI : LocallyFiniteOrder {s : Setoid α // s ≤ r} := lowerIntervalLocallyFiniteOrder r
    letI : DecidableEq {s : Setoid α // s ≤ r} := lowerIntervalDecidableEq r
    letI : DecidableLE {s : Setoid α // s ≤ r} := lowerIntervalDecidableLE r
    letI : Fintype (Quotient r) := quotientFintype r
    letI : Fintype r.classes := classesFintype r
    letI (c : r.classes) : Fintype (c : Set α) := by
      classical
      infer_instance
    letI (c : r.classes) : DecidableEq (c : Set α) := by
      classical
      infer_instance
    letI (c : r.classes) : Fintype (Setoid (c : Set α)) := Setoid.instFintype
    letI (c : r.classes) : DecidableEq (Setoid (c : Set α)) := Setoid.decidableEq
    letI (c : r.classes) : LocallyFiniteOrder (Setoid (c : Set α)) :=
      Setoid.locallyFiniteOrder
    letI (c : r.classes) : DecidableLE (Setoid (c : Set α)) := Setoid.decidableLE
    IncidenceAlgebra.eulerChar 𝕜 {s : Setoid α // s ≤ r} =
      ∏ c : r.classes, IncidenceAlgebra.eulerChar 𝕜 (Setoid (c : Set α)) := by
  classical
  let : BoundedOrder {s : Setoid α // s ≤ r} := lowerIntervalBoundedOrder r
  let : LocallyFiniteOrder {s : Setoid α // s ≤ r} := lowerIntervalLocallyFiniteOrder r
  let : DecidableEq {s : Setoid α // s ≤ r} := lowerIntervalDecidableEq r
  let : DecidableLE {s : Setoid α // s ≤ r} := lowerIntervalDecidableLE r
  let : Fintype (Quotient r) := quotientFintype r
  let : Fintype r.classes := classesFintype r
  let (c : r.classes) : Fintype (c : Set α) := by infer_instance
  let (c : r.classes) : DecidableEq (c : Set α) := by infer_instance
  let (c : r.classes) : Fintype (Setoid (c : Set α)) := Setoid.instFintype
  let (c : r.classes) : DecidableEq (Setoid (c : Set α)) := Setoid.decidableEq
  let (c : r.classes) : LocallyFiniteOrder (Setoid (c : Set α)) :=
    Setoid.locallyFiniteOrder
  let (c : r.classes) : DecidableLE (Setoid (c : Set α)) := Setoid.decidableLE
  exact eulerChar_lowerInterval_eq_prod_classes (𝕜 := 𝕜) (r := r)

/-- Finite-base bottom-to-`r` Möbius value as the Euler characteristic of the lower interval below
`r`. -/
theorem mu_bot_eq_eulerChar_lowerInterval_of_finite [Ring 𝕜] [Fintype α] [DecidableEq α]
    (r : Setoid α) :
    letI : DecidableEq (Setoid α) := Setoid.decidableEq
    letI : DecidableLE (Setoid α) := Setoid.decidableLE
    letI : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
    letI : BoundedOrder {s : Setoid α // s ≤ r} := lowerIntervalBoundedOrder r
    letI : LocallyFiniteOrder {s : Setoid α // s ≤ r} := lowerIntervalLocallyFiniteOrder r
    letI : DecidableEq {s : Setoid α // s ≤ r} := lowerIntervalDecidableEq r
    letI : DecidableLE {s : Setoid α // s ≤ r} := lowerIntervalDecidableLE r
    IncidenceAlgebra.mu 𝕜 (⊥ : Setoid α) r =
      IncidenceAlgebra.eulerChar 𝕜 {s : Setoid α // s ≤ r} := by
  classical
  let : DecidableEq (Setoid α) := Setoid.decidableEq
  let : DecidableLE (Setoid α) := Setoid.decidableLE
  let : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
  let : BoundedOrder {s : Setoid α // s ≤ r} := lowerIntervalBoundedOrder r
  let : LocallyFiniteOrder {s : Setoid α // s ≤ r} := lowerIntervalLocallyFiniteOrder r
  let : DecidableEq {s : Setoid α // s ≤ r} := lowerIntervalDecidableEq r
  let : DecidableLE {s : Setoid α // s ≤ r} := lowerIntervalDecidableLE r
  let e : Set.Iic r ≃o {s : Setoid α // s ≤ r} :=
    Set.orderIsoOfEq (Set.Iic r) {s : Setoid α | s ≤ r} (by rfl)
  calc
    IncidenceAlgebra.mu 𝕜 (⊥ : Setoid α) r =
        IncidenceAlgebra.eulerChar 𝕜 (Set.Iic r) := by
      exact IncidenceAlgebra.mu_bot_eq_eulerChar_Iic (𝕜 := 𝕜) (α := Setoid α) r
    _ = IncidenceAlgebra.eulerChar 𝕜 {s : Setoid α // s ≤ r} := by
      exact (IncidenceAlgebra.eulerChar_orderIso (𝕜 := 𝕜) e).symm

/-- Finite-base bottom-to-`r` Möbius value factored over the blocks of `r`.

This is the recurrence-summand normal form for the partition-lattice Möbius calculation. -/
theorem mu_bot_eq_prod_classes_of_finite [CommRing 𝕜] [Fintype α] [DecidableEq α]
    (r : Setoid α) :
    letI : DecidableEq (Setoid α) := Setoid.decidableEq
    letI : DecidableLE (Setoid α) := Setoid.decidableLE
    letI : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
    letI : BoundedOrder {s : Setoid α // s ≤ r} := lowerIntervalBoundedOrder r
    letI : LocallyFiniteOrder {s : Setoid α // s ≤ r} := lowerIntervalLocallyFiniteOrder r
    letI : DecidableEq {s : Setoid α // s ≤ r} := lowerIntervalDecidableEq r
    letI : DecidableLE {s : Setoid α // s ≤ r} := lowerIntervalDecidableLE r
    letI : Fintype (Quotient r) := quotientFintype r
    letI : Fintype r.classes := classesFintype r
    letI (c : r.classes) : Fintype (c : Set α) := by
      classical
      infer_instance
    letI (c : r.classes) : DecidableEq (c : Set α) := by
      classical
      infer_instance
    letI (c : r.classes) : Fintype (Setoid (c : Set α)) := Setoid.instFintype
    letI (c : r.classes) : DecidableEq (Setoid (c : Set α)) := Setoid.decidableEq
    letI (c : r.classes) : LocallyFiniteOrder (Setoid (c : Set α)) :=
      Setoid.locallyFiniteOrder
    letI (c : r.classes) : DecidableLE (Setoid (c : Set α)) := Setoid.decidableLE
    IncidenceAlgebra.mu 𝕜 (⊥ : Setoid α) r =
      ∏ c : r.classes, IncidenceAlgebra.eulerChar 𝕜 (Setoid (c : Set α)) := by
  classical
  let : DecidableEq (Setoid α) := Setoid.decidableEq
  let : DecidableLE (Setoid α) := Setoid.decidableLE
  let : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
  let : BoundedOrder {s : Setoid α // s ≤ r} := lowerIntervalBoundedOrder r
  let : LocallyFiniteOrder {s : Setoid α // s ≤ r} := lowerIntervalLocallyFiniteOrder r
  let : DecidableEq {s : Setoid α // s ≤ r} := lowerIntervalDecidableEq r
  let : DecidableLE {s : Setoid α // s ≤ r} := lowerIntervalDecidableLE r
  let : Fintype (Quotient r) := quotientFintype r
  let : Fintype r.classes := classesFintype r
  let (c : r.classes) : Fintype (c : Set α) := by infer_instance
  let (c : r.classes) : DecidableEq (c : Set α) := by infer_instance
  let (c : r.classes) : Fintype (Setoid (c : Set α)) := Setoid.instFintype
  let (c : r.classes) : DecidableEq (Setoid (c : Set α)) := Setoid.decidableEq
  let (c : r.classes) : LocallyFiniteOrder (Setoid (c : Set α)) :=
    Setoid.locallyFiniteOrder
  let (c : r.classes) : DecidableLE (Setoid (c : Set α)) := Setoid.decidableLE
  calc
    IncidenceAlgebra.mu 𝕜 (⊥ : Setoid α) r =
        IncidenceAlgebra.eulerChar 𝕜 {s : Setoid α // s ≤ r} := by
      exact mu_bot_eq_eulerChar_lowerInterval_of_finite (𝕜 := 𝕜) r
    _ = ∏ c : r.classes, IncidenceAlgebra.eulerChar 𝕜 (Setoid (c : Set α)) := by
      exact eulerChar_lowerInterval_eq_prod_classes_of_finite (𝕜 := 𝕜) r

/-- Direct finite partition-lattice recurrence with the proper-interval summands rewritten to the
closed-form block weights under the smaller-cardinality induction hypothesis.

This is the non-quotient companion to
`Setoid.eulerChar_quotient_eq_neg_one_add_sum_Ioo_partitionMobiusBlockFactor_of_finite`; it aligns
the Euler recurrence with `Setoid.partitionMobiusTotal`. -/
theorem eulerChar_setoid_eq_neg_one_add_sum_Ioo_partitionMobiusWeight_of_finite
    {𝕜 : Type u} {α : Type v} [CommRing 𝕜] [Fintype α] [DecidableEq α]
    (hα : ¬ Subsingleton α) :
    (∀ (β : Type v) [Fintype β] [DecidableEq β],
      Fintype.card β < Fintype.card α →
        letI : DecidableEq (Setoid β) := Setoid.decidableEq
        letI : LocallyFiniteOrder (Setoid β) := Setoid.locallyFiniteOrder
        IncidenceAlgebra.eulerChar 𝕜 (Setoid β) = partitionMobiusFactor 𝕜 β) →
    letI : DecidableEq (Setoid α) := Setoid.decidableEq
    letI : DecidableLE (Setoid α) := Setoid.decidableLE
    letI : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
    IncidenceAlgebra.eulerChar 𝕜 (Setoid α) =
      -((1 : 𝕜) + ∑ r ∈ Finset.Ioo (⊥ : Setoid α) ⊤, partitionMobiusWeight 𝕜 r) := by
  classical
  intro hIH
  let : DecidableEq (Setoid α) := Setoid.decidableEq
  let : DecidableLE (Setoid α) := Setoid.decidableLE
  let : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
  have hbot_top : (⊥ : Setoid α) ≠ ⊤ := (bot_ne_top_iff_not_subsingleton).mpr hα
  rw [IncidenceAlgebra.eulerChar_eq_neg_one_add_sum_Ioo_of_bot_ne_top (𝕜 := 𝕜)
    (α := Setoid α) hbot_top]
  congr 2
  refine Finset.sum_congr rfl ?_
  intro s hs
  let : Fintype (Quotient s) := quotientFintype s
  let : Fintype s.classes := classesFintype s
  let (c : s.classes) : Fintype (c : Set α) := by infer_instance
  let (c : s.classes) : DecidableEq (c : Set α) := by infer_instance
  let (c : s.classes) : Fintype (Setoid (c : Set α)) := Setoid.instFintype
  let (c : s.classes) : DecidableEq (Setoid (c : Set α)) := Setoid.decidableEq
  let (c : s.classes) : LocallyFiniteOrder (Setoid (c : Set α)) :=
    Setoid.locallyFiniteOrder
  let (c : s.classes) : DecidableLE (Setoid (c : Set α)) := Setoid.decidableLE
  rw [mu_bot_eq_prod_classes_of_finite (𝕜 := 𝕜) (α := α) s]
  rw [partitionMobiusWeight, partitionMobiusBlockFactor]
  refine Finset.prod_congr rfl ?_
  intro c _hc
  have hs_top : s ≠ (⊤ : Setoid α) := (Finset.mem_Ioo.mp hs).2.ne
  have hlt : Fintype.card (c : Set α) < Fintype.card α :=
    (card_class_range_of_ne_top (α := α) hs_top c).2
  exact hIH ((c : Set α) : Type v) hlt

/-- Closed partition-lattice Euler characteristic from the smaller-cardinality induction hypothesis
and the pure total weighted partition-sum identity.

The hypothesis `partitionMobiusTotal 𝕜 α = 0` is the remaining finite combinatorial identity:
the signed block-factor weight summed over all partitions of a non-subsingleton finite type
vanishes. -/
theorem eulerChar_setoid_eq_partitionMobiusFactor_of_partitionMobiusTotal_eq_zero
    {𝕜 : Type u} {α : Type v} [CommRing 𝕜] [Fintype α] [DecidableEq α]
    (hα : ¬ Subsingleton α)
    (hIH : ∀ (β : Type v) [Fintype β] [DecidableEq β],
      Fintype.card β < Fintype.card α →
        letI : DecidableEq (Setoid β) := Setoid.decidableEq
        letI : LocallyFiniteOrder (Setoid β) := Setoid.locallyFiniteOrder
        IncidenceAlgebra.eulerChar 𝕜 (Setoid β) = partitionMobiusFactor 𝕜 β)
    (hzero : partitionMobiusTotal 𝕜 α = 0) :
    letI : DecidableEq (Setoid α) := Setoid.decidableEq
    letI : DecidableLE (Setoid α) := Setoid.decidableLE
    letI : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
    IncidenceAlgebra.eulerChar 𝕜 (Setoid α) = partitionMobiusFactor 𝕜 α := by
  classical
  let : Fintype (Setoid α) := Setoid.instFintype
  let : DecidableEq (Setoid α) := Setoid.decidableEq
  let : DecidableLE (Setoid α) := Setoid.decidableLE
  let : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
  have hrec := eulerChar_setoid_eq_neg_one_add_sum_Ioo_partitionMobiusWeight_of_finite
    (𝕜 := 𝕜) (α := α) hα hIH
  rw [hrec]
  have hsplit := partitionMobiusTotal_eq_bot_add_sum_Ioo_add_top (𝕜 := 𝕜) (α := α) hα
  have hsum_zero :
      (1 + (∑ r ∈ Finset.Ioo (⊥ : Setoid α) ⊤, partitionMobiusWeight 𝕜 r) +
          partitionMobiusFactor 𝕜 α) = 0 := by
    rw [← hsplit]
    exact hzero
  exact neg_eq_of_add_eq_zero_right hsum_zero

/-- Closed partition-lattice Euler characteristic for a non-subsingleton finite type, using only the
smaller-cardinality induction hypothesis.  The signed-permutation grouping supplies the total-zero
gate. -/
theorem eulerChar_setoid_eq_partitionMobiusFactor_of_not_subsingleton
    {𝕜 : Type u} {α : Type v} [CommRing 𝕜] [Fintype α] [DecidableEq α]
    (hα : ¬ Subsingleton α)
    (hIH : ∀ (β : Type v) [Fintype β] [DecidableEq β],
      Fintype.card β < Fintype.card α →
        letI : DecidableEq (Setoid β) := Setoid.decidableEq
        letI : LocallyFiniteOrder (Setoid β) := Setoid.locallyFiniteOrder
        IncidenceAlgebra.eulerChar 𝕜 (Setoid β) = partitionMobiusFactor 𝕜 β) :
    letI : DecidableEq (Setoid α) := Setoid.decidableEq
    letI : DecidableLE (Setoid α) := Setoid.decidableLE
    letI : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
    IncidenceAlgebra.eulerChar 𝕜 (Setoid α) = partitionMobiusFactor 𝕜 α :=
  eulerChar_setoid_eq_partitionMobiusFactor_of_partitionMobiusTotal_eq_zero
    (𝕜 := 𝕜) (α := α) hα hIH
    (partitionMobiusTotal_eq_zero_of_not_subsingleton (𝕜 := 𝕜) (α := α) hα)

/-- Closed partition-lattice Euler characteristic for a finite type, assuming the formula for all
strictly smaller finite types. -/
theorem eulerChar_setoid_eq_partitionMobiusFactor_of_finite
    {𝕜 : Type u} {α : Type v} [CommRing 𝕜] [Fintype α] [DecidableEq α]
    (hIH : ∀ (β : Type v) [Fintype β] [DecidableEq β],
      Fintype.card β < Fintype.card α →
        letI : DecidableEq (Setoid β) := Setoid.decidableEq
        letI : LocallyFiniteOrder (Setoid β) := Setoid.locallyFiniteOrder
        IncidenceAlgebra.eulerChar 𝕜 (Setoid β) = partitionMobiusFactor 𝕜 β) :
    letI : DecidableEq (Setoid α) := Setoid.decidableEq
    letI : DecidableLE (Setoid α) := Setoid.decidableLE
    letI : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
    IncidenceAlgebra.eulerChar 𝕜 (Setoid α) = partitionMobiusFactor 𝕜 α := by
  by_cases hα : Subsingleton α
  · have : Subsingleton α := hα
    exact eulerChar_setoid_eq_partitionMobiusFactor_of_subsingleton (𝕜 := 𝕜) (α := α)
  · exact eulerChar_setoid_eq_partitionMobiusFactor_of_not_subsingleton
      (𝕜 := 𝕜) (α := α) hα hIH

/-- Closed partition-lattice Euler characteristic for every finite type. -/
theorem eulerChar_setoid_eq_partitionMobiusFactor
    {𝕜 : Type u} {α : Type v} [CommRing 𝕜] [Fintype α] [DecidableEq α] :
    letI : DecidableEq (Setoid α) := Setoid.decidableEq
    letI : DecidableLE (Setoid α) := Setoid.decidableLE
    letI : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
    IncidenceAlgebra.eulerChar 𝕜 (Setoid α) = partitionMobiusFactor 𝕜 α := by
  classical
  have hmain : ∀ n : ℕ, ∀ (β : Type v) [Fintype β] [DecidableEq β],
      Fintype.card β = n →
        letI : DecidableEq (Setoid β) := Setoid.decidableEq
        letI : DecidableLE (Setoid β) := Setoid.decidableLE
        letI : LocallyFiniteOrder (Setoid β) := Setoid.locallyFiniteOrder
        IncidenceAlgebra.eulerChar 𝕜 (Setoid β) = partitionMobiusFactor 𝕜 β := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro β _ _ hβ
      exact eulerChar_setoid_eq_partitionMobiusFactor_of_finite (𝕜 := 𝕜) (α := β) (by
        intro γ _ _ hγ
        exact ih (Fintype.card γ) (by simpa [hβ] using hγ) γ rfl)
  exact hmain (Fintype.card α) α rfl

/-- A bottom-to-top partition-lattice Möbius value is the Euler characteristic of the full
partition lattice. -/
theorem mu_bot_top_eq_eulerChar_setoid
    {𝕜 : Type u} {α : Type v} [CommRing 𝕜] [Fintype α] [DecidableEq α] :
    letI : DecidableEq (Setoid α) := Setoid.decidableEq
    letI : DecidableLE (Setoid α) := Setoid.decidableLE
    letI : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
    IncidenceAlgebra.mu 𝕜 (⊥ : Setoid α) ⊤ =
      IncidenceAlgebra.eulerChar 𝕜 (Setoid α) := by
  classical
  let : DecidableEq (Setoid α) := Setoid.decidableEq
  let : DecidableLE (Setoid α) := Setoid.decidableLE
  let : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
  calc
    IncidenceAlgebra.mu 𝕜 (⊥ : Setoid α) ⊤ =
        IncidenceAlgebra.eulerChar 𝕜 (Set.Iic (⊤ : Setoid α)) := by
      exact IncidenceAlgebra.mu_bot_eq_eulerChar_Iic (𝕜 := 𝕜) (α := Setoid α) ⊤
    _ = IncidenceAlgebra.eulerChar 𝕜 (Setoid α) := by
      let e : Set.Iic (⊤ : Setoid α) ≃o Setoid α :=
        (Set.orderIsoOfEq (Set.Iic (⊤ : Setoid α)) Set.univ (by ext s; simp)).trans
          OrderIso.Set.univ
      exact (IncidenceAlgebra.eulerChar_orderIso (𝕜 := 𝕜) e).symm

/-- Closed form for the bottom-to-top Möbius value in a finite partition lattice. -/
theorem mu_bot_top_eq_partitionMobiusFactor
    {𝕜 : Type u} {α : Type v} [CommRing 𝕜] [Fintype α] [DecidableEq α] :
    letI : DecidableEq (Setoid α) := Setoid.decidableEq
    letI : DecidableLE (Setoid α) := Setoid.decidableLE
    letI : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
    IncidenceAlgebra.mu 𝕜 (⊥ : Setoid α) ⊤ = partitionMobiusFactor 𝕜 α := by
  rw [mu_bot_top_eq_eulerChar_setoid]
  exact eulerChar_setoid_eq_partitionMobiusFactor (𝕜 := 𝕜) (α := α)

/-- Finite-base upper-interval summand, factored over the quotient-side blocks.

For `s : {t : Setoid α // r ≤ t}`, this rewrites the Möbius summand from `r` to `s` as the
bottom-to-`r.correspondence s` value in the partition lattice on `Quotient r`, then expands it as
the product over the classes of that quotient-side partition. -/
theorem mu_upperInterval_self_eq_prod_quotient_classes_of_finite [CommRing 𝕜]
    [Fintype α] [DecidableEq α] (r : Setoid α) (s : {t : Setoid α // r ≤ t}) :
    let q : Setoid (Quotient r) := r.correspondence s
    letI : DecidableEq (Setoid α) := Setoid.decidableEq
    letI : DecidableLE (Setoid α) := Setoid.decidableLE
    letI : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
    letI : DecidableEq {t : Setoid α // r ≤ t} := upperIntervalDecidableEq r
    letI : DecidableLE {t : Setoid α // r ≤ t} := upperIntervalDecidableLE r
    letI : LocallyFiniteOrder {t : Setoid α // r ≤ t} := upperIntervalLocallyFiniteOrder r
    letI : Fintype (Quotient r) := quotientFintype r
    letI : DecidableEq (Quotient r) := quotientDecidableEq r
    letI : DecidableEq (Setoid (Quotient r)) := Setoid.decidableEq
    letI : DecidableLE (Setoid (Quotient r)) := Setoid.decidableLE
    letI : LocallyFiniteOrder (Setoid (Quotient r)) := Setoid.locallyFiniteOrder
    letI : Fintype (Quotient q) := quotientFintype q
    letI : Fintype q.classes := classesFintype q
    letI (c : q.classes) : Fintype (c : Set (Quotient r)) := by
      classical
      infer_instance
    letI (c : q.classes) : DecidableEq (c : Set (Quotient r)) := by
      classical
      infer_instance
    letI (c : q.classes) : Fintype (Setoid (c : Set (Quotient r))) :=
      Setoid.instFintype
    letI (c : q.classes) : DecidableEq (Setoid (c : Set (Quotient r))) :=
      Setoid.decidableEq
    letI (c : q.classes) : LocallyFiniteOrder (Setoid (c : Set (Quotient r))) :=
      Setoid.locallyFiniteOrder
    letI (c : q.classes) : DecidableLE (Setoid (c : Set (Quotient r))) :=
      Setoid.decidableLE
    IncidenceAlgebra.mu 𝕜 (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) s =
      ∏ c : q.classes, IncidenceAlgebra.eulerChar 𝕜 (Setoid (c : Set (Quotient r))) := by
  classical
  let q : Setoid (Quotient r) := r.correspondence s
  let : DecidableEq (Setoid α) := Setoid.decidableEq
  let : DecidableLE (Setoid α) := Setoid.decidableLE
  let : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
  let : DecidableEq {t : Setoid α // r ≤ t} := upperIntervalDecidableEq r
  let : DecidableLE {t : Setoid α // r ≤ t} := upperIntervalDecidableLE r
  let : LocallyFiniteOrder {t : Setoid α // r ≤ t} := upperIntervalLocallyFiniteOrder r
  let : Fintype (Quotient r) := quotientFintype r
  let : DecidableEq (Quotient r) := quotientDecidableEq r
  let : DecidableEq (Setoid (Quotient r)) := Setoid.decidableEq
  let : DecidableLE (Setoid (Quotient r)) := Setoid.decidableLE
  let : LocallyFiniteOrder (Setoid (Quotient r)) := Setoid.locallyFiniteOrder
  let : Fintype (Quotient q) := quotientFintype q
  let : Fintype q.classes := classesFintype q
  let (c : q.classes) : Fintype (c : Set (Quotient r)) := by infer_instance
  let (c : q.classes) : DecidableEq (c : Set (Quotient r)) := by infer_instance
  let (c : q.classes) : Fintype (Setoid (c : Set (Quotient r))) := Setoid.instFintype
  let (c : q.classes) : DecidableEq (Setoid (c : Set (Quotient r))) :=
    Setoid.decidableEq
  let (c : q.classes) : LocallyFiniteOrder (Setoid (c : Set (Quotient r))) :=
    Setoid.locallyFiniteOrder
  let (c : q.classes) : DecidableLE (Setoid (c : Set (Quotient r))) :=
    Setoid.decidableLE
  calc
    IncidenceAlgebra.mu 𝕜 (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) s =
        IncidenceAlgebra.mu 𝕜
          (r.correspondence (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}))
          (r.correspondence s) := by
      exact (mu_correspondence_apply (𝕜 := 𝕜) (r := r)
        (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) s).symm
    _ = IncidenceAlgebra.mu 𝕜 (⊥ : Setoid (Quotient r)) q := by
      simp [q, correspondence_self]
    _ = ∏ c : q.classes,
        IncidenceAlgebra.eulerChar 𝕜 (Setoid (c : Set (Quotient r))) := by
      exact mu_bot_eq_prod_classes_of_finite (𝕜 := 𝕜) (α := Quotient r) q

/-- A summand in the upper-interval recurrence is the Euler characteristic of the closed interval
from the base relation to that summand. -/
theorem mu_upperInterval_self_eq_eulerChar_Icc [Ring 𝕜]
    [LocallyFiniteOrder {t : Setoid α // r ≤ t}]
    [DecidableEq {t : Setoid α // r ≤ t}] [DecidableLE {t : Setoid α // r ≤ t}]
    (s : {t : Setoid α // r ≤ t}) :
    letI : BoundedOrder (Set.Icc (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) s) :=
      Set.Icc.boundedOrder s.2
    IncidenceAlgebra.mu 𝕜 (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) s =
      IncidenceAlgebra.eulerChar 𝕜
        (Set.Icc (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) s) := by
  exact IncidenceAlgebra.mu_eq_eulerChar_Icc (𝕜 := 𝕜)
    (α := {t : Setoid α // r ≤ t}) s.2

/-- `Setoid.correspondence` preserves Euler characteristics of closed intervals in the upper
interval above `r`. -/
theorem eulerChar_Icc_correspondence_apply [Ring 𝕜]
    [LocallyFiniteOrder {t : Setoid α // r ≤ t}]
    [DecidableEq {t : Setoid α // r ≤ t}] [DecidableLE {t : Setoid α // r ≤ t}]
    [LocallyFiniteOrder (Setoid (Quotient r))] [DecidableEq (Setoid (Quotient r))]
    [DecidableLE (Setoid (Quotient r))]
    {x y : {t : Setoid α // r ≤ t}} (hxy : x ≤ y) :
    letI : BoundedOrder (Set.Icc x y) := Set.Icc.boundedOrder hxy
    letI : BoundedOrder (Set.Icc (r.correspondence x) (r.correspondence y)) :=
      Set.Icc.boundedOrder (r.correspondence.monotone hxy)
    IncidenceAlgebra.eulerChar 𝕜 (Set.Icc (r.correspondence x) (r.correspondence y)) =
      IncidenceAlgebra.eulerChar 𝕜 (Set.Icc x y) := by
  exact IncidenceAlgebra.eulerChar_Icc_orderIso (𝕜 := 𝕜) r.correspondence hxy

/-- A summand in the upper-interval recurrence is also the Euler characteristic of the
corresponding closed interval in the quotient partition lattice. -/
theorem mu_upperInterval_self_eq_eulerChar_correspondence_Icc [Ring 𝕜]
    [LocallyFiniteOrder {t : Setoid α // r ≤ t}]
    [DecidableEq {t : Setoid α // r ≤ t}]
    [LocallyFiniteOrder (Setoid (Quotient r))] [DecidableEq (Setoid (Quotient r))]
    [DecidableLE (Setoid (Quotient r))]
    (s : {t : Setoid α // r ≤ t}) :
    let x : {t : Setoid α // r ≤ t} := ⟨r, le_rfl⟩
    letI : BoundedOrder (Set.Icc (r.correspondence x) (r.correspondence s)) :=
      Set.Icc.boundedOrder (r.correspondence.monotone s.2)
    IncidenceAlgebra.mu 𝕜 x s =
      IncidenceAlgebra.eulerChar 𝕜 (Set.Icc (r.correspondence x) (r.correspondence s)) := by
  classical
  let x : {t : Setoid α // r ≤ t} := ⟨r, le_rfl⟩
  let : BoundedOrder (Set.Icc x s) := Set.Icc.boundedOrder s.2
  let : BoundedOrder (Set.Icc (r.correspondence x) (r.correspondence s)) :=
    Set.Icc.boundedOrder (r.correspondence.monotone s.2)
  calc
    IncidenceAlgebra.mu 𝕜 x s =
        IncidenceAlgebra.eulerChar 𝕜 (Set.Icc x s) := by
      exact mu_upperInterval_self_eq_eulerChar_Icc (𝕜 := 𝕜) (r := r) s
    _ = IncidenceAlgebra.eulerChar 𝕜
        (Set.Icc (r.correspondence x) (r.correspondence s)) := by
      exact (eulerChar_Icc_correspondence_apply (𝕜 := 𝕜) (r := r)
        (x := x) (y := s) s.2).symm

/-- Transport the proper-interval Möbius sum from the quotient partition lattice to the interval of
proper refinements above `r`. -/
theorem sum_Ioo_mu_quotient_bot_eq_sum_Ioo_mu_upperInterval [Ring 𝕜]
    [LocallyFiniteOrder {s : Setoid α // r ≤ s}]
    [DecidableEq {s : Setoid α // r ≤ s}]
    [LocallyFiniteOrder (Setoid (Quotient r))] [DecidableEq (Setoid (Quotient r))] :
    ∑ q ∈ Finset.Ioo (⊥ : Setoid (Quotient r)) (⊤ : Setoid (Quotient r)),
        IncidenceAlgebra.mu 𝕜 (⊥ : Setoid (Quotient r)) q =
      ∑ s ∈ Finset.Ioo (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) ⟨⊤, le_top⟩,
        IncidenceAlgebra.mu 𝕜 (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) s := by
  let x : {t : Setoid α // r ≤ t} := ⟨r, le_rfl⟩
  let y : {t : Setoid α // r ≤ t} := ⟨⊤, le_top⟩
  calc
    ∑ q ∈ Finset.Ioo (⊥ : Setoid (Quotient r)) (⊤ : Setoid (Quotient r)),
        IncidenceAlgebra.mu 𝕜 (⊥ : Setoid (Quotient r)) q
        = ∑ q ∈ Finset.Ioo (r.correspondence x) (r.correspondence y),
            IncidenceAlgebra.mu 𝕜 (r.correspondence x) q := by
          simp [x, y, correspondence_self, correspondence_top]
    _ = ∑ q ∈ (Finset.Ioo x y).map r.correspondence.toEmbedding,
            IncidenceAlgebra.mu 𝕜 (r.correspondence x) q := by
          rw [r.correspondence.finset_map_Ioo]
    _ = ∑ s ∈ Finset.Ioo x y,
            IncidenceAlgebra.mu 𝕜 (r.correspondence x) (r.correspondence s) := by
          simp
    _ = ∑ s ∈ Finset.Ioo x y,
            IncidenceAlgebra.mu 𝕜 x s := by
          refine Finset.sum_congr rfl ?_
          intro s _hs
          exact mu_correspondence_apply (𝕜 := 𝕜) x s
    _ = ∑ s ∈ Finset.Ioo (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) ⟨⊤, le_top⟩,
        IncidenceAlgebra.mu 𝕜 (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) s := rfl

/-- The full partition lattice on `Quotient r` is nontrivial exactly when `r` is not indiscrete. -/
theorem quotient_setoid_bot_ne_top_iff :
    (⊥ : Setoid (Quotient r)) ≠ ⊤ ↔ r ≠ ⊤ := by
  rw [Setoid.bot_ne_top_iff_not_subsingleton]
  exact not_congr (Quotient.subsingleton_iff (s := r))

/-- If `r` is the indiscrete relation, the quotient partition lattice has Euler characteristic `1`.

This is the one-block base case for partition-lattice Möbius recurrences. -/
theorem eulerChar_quotient_eq_one_of_eq_top [AddCommGroup 𝕜] [One 𝕜]
    [LocallyFiniteOrder (Setoid (Quotient r))]
    [DecidableEq (Setoid (Quotient r))] (hr : r = ⊤) :
    IncidenceAlgebra.eulerChar 𝕜 (Setoid (Quotient r)) = 1 := by
  have : Subsingleton (Quotient r) := by
    rw [Quotient.subsingleton_iff]
    exact hr
  exact IncidenceAlgebra.eulerChar_eq_one_of_subsingleton (𝕜 := 𝕜)
    (α := Setoid (Quotient r))

/-- Nontrivial quotient partition lattices expand by the endpoint Möbius recurrence. -/
theorem eulerChar_quotient_eq_neg_sum_Ico_of_ne_top [AddCommGroup 𝕜] [One 𝕜]
    [LocallyFiniteOrder (Setoid (Quotient r))]
    [DecidableEq (Setoid (Quotient r))] (hr : r ≠ ⊤) :
    IncidenceAlgebra.eulerChar 𝕜 (Setoid (Quotient r)) =
      -∑ s ∈ Finset.Ico (⊥ : Setoid (Quotient r)) (⊤ : Setoid (Quotient r)),
        IncidenceAlgebra.mu 𝕜 (⊥ : Setoid (Quotient r)) s := by
  exact IncidenceAlgebra.eulerChar_eq_neg_sum_Ico_of_bot_ne_top
    ((quotient_setoid_bot_ne_top_iff (r := r)).mpr hr)

/-- Nontrivial quotient partition lattices expand over the proper interval after splitting off the
bottom term. -/
theorem eulerChar_quotient_eq_neg_one_add_sum_Ioo_of_ne_top [AddCommGroup 𝕜] [One 𝕜]
    [LocallyFiniteOrder (Setoid (Quotient r))]
    [DecidableEq (Setoid (Quotient r))] (hr : r ≠ ⊤) :
    IncidenceAlgebra.eulerChar 𝕜 (Setoid (Quotient r)) =
      -((1 : 𝕜) + ∑ s ∈ Finset.Ioo (⊥ : Setoid (Quotient r)) (⊤ : Setoid (Quotient r)),
        IncidenceAlgebra.mu 𝕜 (⊥ : Setoid (Quotient r)) s) := by
  exact IncidenceAlgebra.eulerChar_eq_neg_one_add_sum_Ioo_of_bot_ne_top
    ((quotient_setoid_bot_ne_top_iff (r := r)).mpr hr)

/-- Rearranged proper-interval recurrence for nontrivial quotient partition lattices. -/
theorem sum_Ioo_mu_quotient_bot_eq_neg_eulerChar_sub_one_of_ne_top
    [AddCommGroup 𝕜] [One 𝕜]
    [LocallyFiniteOrder (Setoid (Quotient r))]
    [DecidableEq (Setoid (Quotient r))] (hr : r ≠ ⊤) :
    ∑ s ∈ Finset.Ioo (⊥ : Setoid (Quotient r)) (⊤ : Setoid (Quotient r)),
        IncidenceAlgebra.mu 𝕜 (⊥ : Setoid (Quotient r)) s =
      -IncidenceAlgebra.eulerChar 𝕜 (Setoid (Quotient r)) - 1 := by
  exact IncidenceAlgebra.sum_Ioo_mu_bot_eq_neg_eulerChar_sub_one_of_bot_ne_top
    ((quotient_setoid_bot_ne_top_iff (r := r)).mpr hr)

/-- The quotient Euler characteristic recurrence, transported to a sum over proper refinements of
the base relation. -/
theorem eulerChar_quotient_eq_neg_one_add_sum_Ioo_upperInterval_of_ne_top [Ring 𝕜]
    [LocallyFiniteOrder {s : Setoid α // r ≤ s}]
    [DecidableEq {s : Setoid α // r ≤ s}]
    [LocallyFiniteOrder (Setoid (Quotient r))] [DecidableEq (Setoid (Quotient r))] (hr : r ≠ ⊤) :
    IncidenceAlgebra.eulerChar 𝕜 (Setoid (Quotient r)) =
      -((1 : 𝕜) + ∑ s ∈ Finset.Ioo (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) ⟨⊤, le_top⟩,
        IncidenceAlgebra.mu 𝕜 (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) s) := by
  rw [eulerChar_quotient_eq_neg_one_add_sum_Ioo_of_ne_top (𝕜 := 𝕜) (r := r) hr]
  rw [sum_Ioo_mu_quotient_bot_eq_sum_Ioo_mu_upperInterval (𝕜 := 𝕜) (r := r)]

/-- Finite-base quotient Euler recurrence with each upper-interval summand expanded as a product
over the corresponding quotient-side blocks.

This is the recurrence normal form immediately preceding the final finite partition summation
identity for the closed factorial Möbius value. -/
theorem eulerChar_quotient_eq_neg_one_add_sum_Ioo_prod_quotient_classes_of_finite
    [CommRing 𝕜] [Fintype α] [DecidableEq α] (r : Setoid α) (hr : r ≠ ⊤) :
    letI : DecidableEq (Setoid α) := Setoid.decidableEq
    letI : DecidableLE (Setoid α) := Setoid.decidableLE
    letI : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
    letI : DecidableEq {t : Setoid α // r ≤ t} := upperIntervalDecidableEq r
    letI : DecidableLE {t : Setoid α // r ≤ t} := upperIntervalDecidableLE r
    letI : LocallyFiniteOrder {t : Setoid α // r ≤ t} := upperIntervalLocallyFiniteOrder r
    letI : Fintype (Quotient r) := quotientFintype r
    letI : DecidableEq (Quotient r) := quotientDecidableEq r
    letI : DecidableEq (Setoid (Quotient r)) := Setoid.decidableEq
    letI : DecidableLE (Setoid (Quotient r)) := Setoid.decidableLE
    letI : LocallyFiniteOrder (Setoid (Quotient r)) := Setoid.locallyFiniteOrder
    IncidenceAlgebra.eulerChar 𝕜 (Setoid (Quotient r)) =
      -((1 : 𝕜) +
        ∑ s ∈ Finset.Ioo (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) ⟨⊤, le_top⟩,
          let q : Setoid (Quotient r) := r.correspondence s
          letI : Fintype (Quotient q) := quotientFintype q
          letI : Fintype q.classes := classesFintype q
          letI (c : q.classes) : Fintype (c : Set (Quotient r)) := by
            classical
            infer_instance
          letI (c : q.classes) : DecidableEq (c : Set (Quotient r)) := by
            classical
            infer_instance
          letI (c : q.classes) : Fintype (Setoid (c : Set (Quotient r))) :=
            Setoid.instFintype
          letI (c : q.classes) : DecidableEq (Setoid (c : Set (Quotient r))) :=
            Setoid.decidableEq
          letI (c : q.classes) : LocallyFiniteOrder (Setoid (c : Set (Quotient r))) :=
            Setoid.locallyFiniteOrder
          letI (c : q.classes) : DecidableLE (Setoid (c : Set (Quotient r))) :=
            Setoid.decidableLE
          ∏ c : q.classes, IncidenceAlgebra.eulerChar 𝕜 (Setoid (c : Set (Quotient r)))) := by
  classical
  let : DecidableEq (Setoid α) := Setoid.decidableEq
  let : DecidableLE (Setoid α) := Setoid.decidableLE
  let : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
  let : DecidableEq {t : Setoid α // r ≤ t} := upperIntervalDecidableEq r
  let : DecidableLE {t : Setoid α // r ≤ t} := upperIntervalDecidableLE r
  let : LocallyFiniteOrder {t : Setoid α // r ≤ t} := upperIntervalLocallyFiniteOrder r
  let : Fintype (Quotient r) := quotientFintype r
  let : DecidableEq (Quotient r) := quotientDecidableEq r
  let : DecidableEq (Setoid (Quotient r)) := Setoid.decidableEq
  let : DecidableLE (Setoid (Quotient r)) := Setoid.decidableLE
  let : LocallyFiniteOrder (Setoid (Quotient r)) := Setoid.locallyFiniteOrder
  rw [eulerChar_quotient_eq_neg_one_add_sum_Ioo_upperInterval_of_ne_top (𝕜 := 𝕜)
    (r := r) hr]
  congr 2
  refine Finset.sum_congr rfl ?_
  intro s _hs
  exact mu_upperInterval_self_eq_prod_quotient_classes_of_finite (𝕜 := 𝕜) r s

/-- Finite-base quotient Euler recurrence with product summands rewritten to the closed-form block
factors, assuming the closed formula for all strictly smaller finite types in the same universe.

The strict-smaller condition is discharged for every block by
`Setoid.card_quotient_correspondence_class_range_of_mem_upperInterval_Ioo`; this theorem therefore
isolates the remaining finite partition summation identity without assuming it. -/
theorem eulerChar_quotient_eq_neg_one_add_sum_Ioo_partitionMobiusBlockFactor_of_finite
    {𝕜 : Type u} {α : Type v} [CommRing 𝕜] [Fintype α] [DecidableEq α]
    (r : Setoid α) (hr : r ≠ ⊤) :
    letI : Fintype (Quotient r) := quotientFintype r
    (∀ (β : Type v) [Fintype β] [DecidableEq β],
      Fintype.card β < Fintype.card (Quotient r) →
        letI : DecidableEq (Setoid β) := Setoid.decidableEq
        letI : LocallyFiniteOrder (Setoid β) := Setoid.locallyFiniteOrder
        IncidenceAlgebra.eulerChar 𝕜 (Setoid β) = partitionMobiusFactor 𝕜 β) →
    letI : DecidableEq (Setoid α) := Setoid.decidableEq
    letI : DecidableLE (Setoid α) := Setoid.decidableLE
    letI : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
    letI : DecidableEq {t : Setoid α // r ≤ t} := upperIntervalDecidableEq r
    letI : DecidableLE {t : Setoid α // r ≤ t} := upperIntervalDecidableLE r
    letI : LocallyFiniteOrder {t : Setoid α // r ≤ t} := upperIntervalLocallyFiniteOrder r
    letI : DecidableEq (Quotient r) := quotientDecidableEq r
    letI : DecidableEq (Setoid (Quotient r)) := Setoid.decidableEq
    letI : DecidableLE (Setoid (Quotient r)) := Setoid.decidableLE
    letI : LocallyFiniteOrder (Setoid (Quotient r)) := Setoid.locallyFiniteOrder
    IncidenceAlgebra.eulerChar 𝕜 (Setoid (Quotient r)) =
      -((1 : 𝕜) +
        ∑ s ∈ Finset.Ioo (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) ⟨⊤, le_top⟩,
          let q : Setoid (Quotient r) := r.correspondence s
          letI : Fintype (Quotient q) := quotientFintype q
          letI : Fintype q.classes := classesFintype q
          letI (c : q.classes) : Fintype (c : Set (Quotient r)) := by
            classical
            infer_instance
          partitionMobiusBlockFactor 𝕜 q) := by
  classical
  let : Fintype (Quotient r) := quotientFintype r
  intro hIH
  let : DecidableEq (Setoid α) := Setoid.decidableEq
  let : DecidableLE (Setoid α) := Setoid.decidableLE
  let : LocallyFiniteOrder (Setoid α) := Setoid.locallyFiniteOrder
  let : DecidableEq {t : Setoid α // r ≤ t} := upperIntervalDecidableEq r
  let : DecidableLE {t : Setoid α // r ≤ t} := upperIntervalDecidableLE r
  let : LocallyFiniteOrder {t : Setoid α // r ≤ t} := upperIntervalLocallyFiniteOrder r
  let : DecidableEq (Quotient r) := quotientDecidableEq r
  let : DecidableEq (Setoid (Quotient r)) := Setoid.decidableEq
  let : DecidableLE (Setoid (Quotient r)) := Setoid.decidableLE
  let : LocallyFiniteOrder (Setoid (Quotient r)) := Setoid.locallyFiniteOrder
  rw [eulerChar_quotient_eq_neg_one_add_sum_Ioo_prod_quotient_classes_of_finite (𝕜 := 𝕜)
    r hr]
  congr 2
  refine Finset.sum_congr rfl ?_
  intro s hs
  let q : Setoid (Quotient r) := r.correspondence s
  let : Fintype (Quotient q) := quotientFintype q
  let : Fintype q.classes := classesFintype q
  let (c : q.classes) : Fintype (c : Set (Quotient r)) := by infer_instance
  let (c : q.classes) : DecidableEq (c : Set (Quotient r)) := by infer_instance
  let (c : q.classes) : Fintype (Setoid (c : Set (Quotient r))) := Setoid.instFintype
  let (c : q.classes) : DecidableEq (Setoid (c : Set (Quotient r))) :=
    Setoid.decidableEq
  let (c : q.classes) : LocallyFiniteOrder (Setoid (c : Set (Quotient r))) :=
    Setoid.locallyFiniteOrder
  let (c : q.classes) : DecidableLE (Setoid (c : Set (Quotient r))) :=
    Setoid.decidableLE
  dsimp [q, partitionMobiusBlockFactor]
  refine Finset.prod_congr rfl ?_
  intro c _hc
  have hlt : Fintype.card (c : Set (Quotient r)) < Fintype.card (Quotient r) :=
    (card_quotient_correspondence_class_range_of_mem_upperInterval_Ioo (r := r) (s := s) hs c).2
  exact hIH ((c : Set (Quotient r)) : Type v) hlt

/-- Rearranged proper-refinement recurrence for the quotient Euler characteristic. -/
theorem sum_Ioo_mu_upperInterval_eq_neg_eulerChar_quotient_sub_one_of_ne_top [Ring 𝕜]
    [LocallyFiniteOrder {s : Setoid α // r ≤ s}]
    [DecidableEq {s : Setoid α // r ≤ s}]
    [LocallyFiniteOrder (Setoid (Quotient r))] [DecidableEq (Setoid (Quotient r))] (hr : r ≠ ⊤) :
    ∑ s ∈ Finset.Ioo (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) ⟨⊤, le_top⟩,
        IncidenceAlgebra.mu 𝕜 (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) s =
      -IncidenceAlgebra.eulerChar 𝕜 (Setoid (Quotient r)) - 1 := by
  rw [← sum_Ioo_mu_quotient_bot_eq_sum_Ioo_mu_upperInterval (𝕜 := 𝕜) (r := r)]
  exact sum_Ioo_mu_quotient_bot_eq_neg_eulerChar_sub_one_of_ne_top (𝕜 := 𝕜) (r := r) hr

end Setoid
