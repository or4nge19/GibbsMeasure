/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Substitution
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedEven

/-!
# Gaussian Berezin integrals on a cycle of blocks

Let the generators `(j, a, ε)` of the Grassmann algebra on `(Fin (N + 1) ×ₗ κ) ×ₗ Fin 2 → R` be
grouped into `N + 1` consecutive blocks `j`, each a copy of `κ ×ₗ Fin 2` (`blockEmb j`), arranged
on a cycle: the cut `j` lies between the blocks `j` and `j + 1` (`finRotate`), the last cut
between the last block and the first. Consider an exponent which is a sum of quadratic forms
`Q_j` of the blocks and of crossing pairs `c_{j m} ι(α_{j m}) ι(β_{j m})` at the cuts, `α_{j m}`
in the block `j` and `β_{j m}` in the block `j + 1`. Expanding the crossing exponentials into
subsets of the crossing modes (`IsNilpotent.exp_sum_sum`) and factorizing over the blocks
(Berezin–Fubini) gives the **transfer-matrix form of the Berezin integral**
(`berezin_exp_cycle`):

`∫ exp (∑ⱼ Qⱼ + ∑ⱼ ∑ₘ c_{j m} ι(α_{j m}) ι(β_{j m}))
  = ∑_{I} (∏ⱼ ∏_{m ∈ Iⱼ} c_{j m}) (-1)^{|I_last|} ∏ⱼ ∫ β_{I_{j-1}} exp(Qⱼ) ᵗα_{Iⱼ}`,

`β_I = ∏_{m ∈ I} ι(β_m)` and `ᵗα_I` the reversed product of the `ι(α_m)`, in increasing order of
the modes; the sign `(-1)^{|I_last|}` is the closing parity of the cycle. For a block-cyclic
matrix this is the trace formula of the fermion determinant over the Fock spaces of the crossing
modes ([LP] `eq:slab-slice-determinant`).

The same expansion holds with **even insertions** `Xⱼ` in the blocks (`berezin_exp_mul_cycle`):
even elements are central, so the crossing pairs pass through them and each block integral
becomes `∫ β_{I_{j-1}} Xⱼ ᵗα_{Iⱼ}`, the slab fermion matrix of `Xⱼ` ([LP]
`eq:slab-fermion-matrix`, `eq:slab-trace`). The Gaussian form is the case
`Xⱼ = exp(Qⱼ) Yⱼ` (`berezin_exp_add_mul_cycle`), and `Yⱼ = 1` gives `berezin_exp_cycle`.

## Main results

* `berezin_exp_mul_cycle`: the transfer-matrix form with even insertions and the crossing
  exponent alone.
* `berezin_exp_add_mul_cycle`: with block quadratic forms and even insertions.
* `berezin_exp_cycle`: the transfer-matrix form above.
* `berezin_list_prod_ofFn_map_blockEmb`: Berezin–Fubini over `N + 1` blocks, for the ordered
  product of arbitrary elements of the blocks.
* `IsNilpotent.exp_sum_sum`, `IsNilpotent.exp_sum_add_sum_sum`: in a commutative ring, the
  exponential of block terms and square-zero crossing terms is a sum over families of subsets;
  `IsNilpotent.exp_sum_eq_prod_ofFn`: the exponential of commuting nilpotents is the ordered
  product of their exponentials.
* `List.prod_ofFn_mul_mul_eq_smul_prod_ofFn_finRotate`: regrouping an ordered product of central
  factors around a cycle, up to the exchange of the closing pair;
  `reverse_list_prod_mul_list_prod`: that exchange costs `(-1) ^ |I|`.
* `mem_even_of_mem_exteriorPower_two`, `map_mem_even`, `mapSemilinear_mem_even`,
  `exp_mem_even`: elements of degree two are even, and substitutions and the exponential
  preserve evenness.

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4 `eq:slab-fermion-matrix`, `eq:slab-matrix-composition`, `eq:slab-trace`, and §5.1
  `eq:slab-slice-determinant`.
-/

@[expose] public section

open Module

namespace List

variable {M : Type*}

/-- **Regrouping an ordered product of pairs**:
`(f₀ g₀) (f₁ g₁) ⋯ (fₙ gₙ) = f₀ (g₀ f₁) ⋯ (gₙ₋₁ fₙ) gₙ`. -/
theorem prod_ofFn_mul_eq_mul_prod_ofFn_mul_mul [Monoid M] :
    ∀ {n : ℕ} (f g : Fin (n + 1) → M), (ofFn fun j ↦ f j * g j).prod =
      f 0 * (ofFn fun i : Fin n ↦ g i.castSucc * f i.succ).prod * g (Fin.last n)
  | 0, f, g => by simp
  | n + 1, f, g => by
    have h₁ := ofFn_succ' fun j : Fin (n + 2) ↦ f j * g j
    have h₂ := ofFn_succ' fun i : Fin (n + 1) ↦ g i.castSucc * f i.succ
    rw [h₁, h₂, prod_concat, prod_concat,
      prod_ofFn_mul_eq_mul_prod_ofFn_mul_mul (fun j ↦ f j.castSucc) (fun j ↦ g j.castSucc)]
    simp only [Fin.castSucc_zero, Fin.succ_castSucc, Fin.succ_last, mul_assoc]

/-- Scalars factor out of an ordered product. -/
theorem prod_ofFn_smul {S : Type*} [CommSemiring S] [Semiring M] [Algebra S M] :
    ∀ {n : ℕ} (r : Fin n → S) (f : Fin n → M),
      (ofFn fun j ↦ r j • f j).prod = (∏ j, r j) • (ofFn f).prod
  | 0, r, f => by simp
  | n + 1, r, f => by
    rw [ofFn_succ, prod_cons, prod_ofFn_smul, ofFn_succ (f := f), prod_cons,
      Fin.prod_univ_succ, smul_mul_smul_comm]

/-- **Interleaving an ordered product of central factors**: if the `fᵢ` are central,
`(f₀ ⋯ fₙ) (g₀ ⋯ gₙ) = (f₀ g₀) ⋯ (fₙ gₙ)`. -/
theorem prod_ofFn_mul_prod_ofFn_of_commute [Monoid M] :
    ∀ {n : ℕ} (f g : Fin n → M), (∀ i y, Commute (f i) y) →
      (ofFn f).prod * (ofFn g).prod = (ofFn fun i ↦ f i * g i).prod
  | 0, f, g, _ => by simp
  | n + 1, f, g, hf => by
    rw [ofFn_succ, ofFn_succ, ofFn_succ, prod_cons, prod_cons, prod_cons,
      ← prod_ofFn_mul_prod_ofFn_of_commute (fun i ↦ f i.succ) (fun i ↦ g i.succ)
        fun i ↦ hf i.succ]
    have hF : Commute (ofFn fun i : Fin n ↦ f i.succ).prod (g 0) := by
      refine Commute.list_prod_left _ _ fun x hx ↦ ?_
      obtain ⟨i, rfl⟩ := (mem_ofFn' _ _).1 hx
      exact hf _ _
    rw [mul_assoc, ← mul_assoc _ (g 0), hF.eq]
    simp only [mul_assoc]

/-- **An ordered product around a cycle.** Let `pⱼ` and the pairs `aⱼ bⱼ` be central. Then
`∏ⱼ pⱼ (aⱼ bⱼ)` regroups as the ordered product of `b_{j-1} pⱼ aⱼ` (cyclically, `b_{-1} = bₙ`),
up to the exchange `aₙ bₙ = s • bₙ aₙ` of the closing pair. -/
theorem prod_ofFn_mul_mul_eq_smul_prod_ofFn_finRotate {S : Type*} [CommSemiring S] [Semiring M]
    [Algebra S M] {n : ℕ} (p a b : Fin (n + 1) → M) (hp : ∀ j y, Commute (p j) y)
    (hab : ∀ j y, Commute (a j * b j) y) (s : S)
    (hs : a (Fin.last n) * b (Fin.last n) = s • (b (Fin.last n) * a (Fin.last n))) :
    (ofFn fun j ↦ p j * (a j * b j)).prod =
      s • (ofFn fun j ↦ b ((finRotate (n + 1)).symm j) * (p j * a j)).prod := by
  have h₀ : (finRotate (n + 1)).symm 0 = Fin.last n :=
    (Equiv.symm_apply_eq _).2 (finRotate_last (n := n)).symm
  have hsucc (i : Fin n) : (finRotate (n + 1)).symm i.succ = i.castSucc := by
    refine (Equiv.symm_apply_eq _).2 (Fin.ext ?_)
    rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne]
    simp
  rw [prod_ofFn_mul_eq_mul_prod_ofFn_mul_mul (fun j ↦ b ((finRotate (n + 1)).symm j))
    (fun j ↦ p j * a j), ofFn_succ', prod_concat]
  simp only [h₀, hsucc, mul_assoc]
  set P := (ofFn fun i : Fin n ↦ p i.castSucc * (a i.castSucc * b i.castSucc)).prod
  have hP (y : M) : Commute P y := by
    refine Commute.list_prod_left _ _ fun x hx ↦ ?_
    obtain ⟨i, rfl⟩ := (mem_ofFn' _ _).1 hx
    exact (hp _ y).mul_left (hab _ y)
  rw [hs, mul_smul_comm, mul_smul_comm]
  congr 1
  rw [← mul_assoc (b _) P, ← (hP _).eq, mul_assoc P, ← mul_assoc (b _) (p _), ← (hp _ _).eq,
    mul_assoc]

end List

namespace IsNilpotent

/-- **Exponential of commuting nilpotents**: the exponential of a sum of pairwise commuting
nilpotent elements is the ordered product of their exponentials. -/
theorem exp_sum_eq_prod_ofFn {A : Type*} [Ring A] [Module ℚ A] :
    ∀ {n : ℕ} (f : Fin n → A), (∀ i, IsNilpotent (f i)) → (∀ i j, Commute (f i) (f j)) →
      exp (∑ i, f i) = (List.ofFn fun i ↦ exp (f i)).prod
  | 0, f, _, _ => by simp
  | n + 1, f, hn, hc => by
    rw [Fin.sum_univ_succ, exp_add_of_commute (Commute.sum_right _ _ _ fun i _ ↦ hc _ _) (hn 0)
      (Commute.isNilpotent_sum (fun i _ ↦ hn _) fun i j _ _ ↦ hc _ _),
      exp_sum_eq_prod_ofFn (fun i ↦ f i.succ) (fun i ↦ hn _) (fun i j ↦ hc _ _), List.ofFn_succ,
      List.prod_cons]

/-- **Expansion of the exponential of square-zero crossing terms** in a commutative ring:
`exp (∑ᵢ ∑ₖ pᵢₖ) = ∑_I ∏ᵢ ∏_{k ∈ Iᵢ} pᵢₖ`, summed over the families `I` of subsets. -/
theorem exp_sum_sum {B ι K : Type*} [CommRing B] [Module ℚ B] [Fintype ι] [DecidableEq ι]
    [Fintype K] (p : ι → K → B) (hp : ∀ i k, p i k ^ 2 = 0) :
    exp (∑ i, ∑ k, p i k) = ∑ I : ι → Finset K, ∏ i, ∏ k ∈ I i, p i k := by
  have h (i : ι) : exp (∑ k, p i k) = ∑ t : Finset K, ∏ k ∈ t, p i k := by
    rw [exp_sum_eq_sum_powerset _ _ fun k _ ↦ hp i k, Finset.powerset_univ]
  rw [exp_sum _ _ fun i _ ↦ isNilpotent_sum fun k _ ↦ ⟨2, hp i k⟩]
  simp only [h]
  rw [Fintype.prod_sum]

/-- **Expansion of the exponential of block terms and square-zero crossing terms** in a
commutative ring: `exp (∑ᵢ qᵢ + ∑ᵢ ∑ₖ pᵢₖ) = ∑_I ∏ᵢ exp qᵢ ∏_{k ∈ Iᵢ} pᵢₖ`, summed over the
families `I` of subsets. -/
theorem exp_sum_add_sum_sum {B ι K : Type*} [CommRing B] [Module ℚ B] [Fintype ι]
    [DecidableEq ι] [Fintype K] (q : ι → B) (p : ι → K → B) (hq : ∀ i, IsNilpotent (q i))
    (hp : ∀ i k, p i k ^ 2 = 0) :
    exp (∑ i, q i + ∑ i, ∑ k, p i k) = ∑ I : ι → Finset K, ∏ i, (exp (q i) * ∏ k ∈ I i, p i k) := by
  rw [exp_add_of_commute (Commute.all _ _) (isNilpotent_sum fun i _ ↦ hq i)
      (isNilpotent_sum fun i _ ↦ isNilpotent_sum fun k _ ↦ ⟨2, hp i k⟩),
    exp_sum _ _ fun i _ ↦ hq i, exp_sum_sum p hp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ ↦ Finset.prod_mul_distrib.symm

end IsNilpotent

namespace ExteriorAlgebra

section General

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Linear substitution preserves degrees. -/
theorem map_mem_exteriorPower {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) {n : ℕ}
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^n M) : map f x ∈ ⋀[R]^n N := by
  have h : Submodule.map (map f).toLinearMap (⋀[R]^n M) ≤ ⋀[R]^n N := by
    rw [Submodule.map_pow, ι_range_map_map]
    exact pow_le_pow_left' LinearMap.map_le_range n
  exact h (Submodule.mem_map_of_mem hx)

/-- **Exchanging two products of generators**: products of `k` and `l` generators commute up to
the sign `(-1) ^ (k l)`. -/
theorem list_prod_map_ι_mul_list_prod_map_ι (l₁ l₂ : List M) :
    (l₁.map (ι R)).prod * (l₂.map (ι R)).prod =
      ((-1 : R) ^ l₂.length) ^ l₁.length • ((l₂.map (ι R)).prod * (l₁.map (ι R)).prod) := by
  have h (k : ℕ) : (CliffordAlgebra.involute : ExteriorAlgebra R M → ExteriorAlgebra R M)^[k]
      (l₂.map (ι R)).prod = ((-1 : R) ^ l₂.length) ^ k • (l₂.map (ι R)).prod := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, CliffordAlgebra.involute_prod_map_ι,
        smul_smul, pow_succ]
  rw [list_prod_map_ι_mul, h, smul_mul_assoc]

/-- **The closing sign of a reversed pair product**: `ᵗα_I β_I = (-1) ^ |I| β_I ᵗα_I`. -/
theorem reverse_list_prod_mul_list_prod {I : Type*} (l : List I) (a b : I → M) :
    CliffordAlgebra.reverse (l.map fun i ↦ ι R (a i)).prod * (l.map fun i ↦ ι R (b i)).prod =
      (-1 : R) ^ l.length • ((l.map fun i ↦ ι R (b i)).prod *
        CliffordAlgebra.reverse (l.map fun i ↦ ι R (a i)).prod) := by
  have ha : CliffordAlgebra.reverse (l.map fun i ↦ ι R (a i)).prod =
      ((l.map a).reverse.map (ι R)).prod := by
    rw [List.map_reverse, ← CliffordAlgebra.reverse_prod_map_ι, List.map_map]
    rfl
  have hb : (l.map fun i ↦ ι R (b i)) = (l.map b).map (ι R) := by
    rw [List.map_map]
    rfl
  rw [ha, hb, list_prod_map_ι_mul_list_prod_map_ι]
  simp only [List.length_reverse, List.length_map, ← pow_mul]
  rcases Nat.even_or_odd l.length with h | h
  · rw [h.neg_one_pow, (h.mul_right _).neg_one_pow]
  · rw [h.neg_one_pow, (h.mul h).neg_one_pow]

/-- A linear map sending an ordered basis to an ordered basis, up to an order isomorphism of the
indices, preserves Berezin integrals. -/
theorem berezin_map_of_orderIso {I J N : Type*} [Fintype I] [LinearOrder I] [Fintype J]
    [LinearOrder J] [AddCommGroup N] [Module R N] (b : Basis I R M) (b' : Basis J R N)
    (e : I ≃o J) {f : M →ₗ[R] N} (hf : ∀ i, f (b i) = b' (e i)) (x : ExteriorAlgebra R M) :
    berezin b' (map f x) = berezin b x := by
  rw [← berezin_reindex b' e.symm, berezin_map b _ f x]
  have h : f ∘ b = b'.reindex e.symm.toEquiv := by
    funext i
    simp [hf]
  rw [h, Basis.det_self, one_mul]

/-! ### Even elements -/

/-- A pair of generators is even. -/
theorem ι_mul_ι_mem_even (a b : M) :
    ι R a * ι R b ∈ CliffordAlgebra.even (0 : QuadraticForm R M) := by
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule]
  exact CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero _ a b

/-- Elements of degree two are even. -/
theorem mem_even_of_mem_exteriorPower_two {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^2 M) :
    x ∈ CliffordAlgebra.even (0 : QuadraticForm R M) := by
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule]
  exact Submodule.mem_iSup_of_mem (⟨2, rfl⟩ : {n : ℕ // (n : ZMod 2) = 0}) hx

/-- Semilinear substitution preserves evenness. -/
theorem mapSemilinear_mem_even {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N]
    {σ : R →+* S} (f : M →ₛₗ[σ] N) {x : ExteriorAlgebra R M}
    (hx : x ∈ CliffordAlgebra.even (0 : QuadraticForm R M)) :
    mapSemilinear f x ∈ CliffordAlgebra.even (0 : QuadraticForm S N) := by
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at hx
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r =>
    rw [mapSemilinear_algebraMap]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => exact map_add (mapSemilinear f) x y ▸ Subalgebra.add_mem _ hx hy
  | ι_mul_ι_mul m₁ m₂ x _ hx =>
    rw [map_mul, map_mul]
    refine Subalgebra.mul_mem _ ?_ hx
    exact (mapSemilinear_ι f m₁).symm ▸ (mapSemilinear_ι f m₂).symm ▸ ι_mul_ι_mem_even _ _

/-- Linear substitution preserves evenness. -/
theorem map_mem_even {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    {x : ExteriorAlgebra R M} (hx : x ∈ CliffordAlgebra.even (0 : QuadraticForm R M)) :
    map f x ∈ CliffordAlgebra.even (0 : QuadraticForm R N) := by
  have h := mapSemilinear_mem_even f hx
  rwa [mapSemilinear_eq_map] at h

/-- The exponential of an even element is even. -/
theorem exp_mem_even [Algebra ℚ R] [Module ℚ (ExteriorAlgebra R M)] {x : ExteriorAlgebra R M}
    (hx : x ∈ CliffordAlgebra.even (0 : QuadraticForm R M)) :
    IsNilpotent.exp x ∈ CliffordAlgebra.even (0 : QuadraticForm R M) := by
  rw [IsNilpotent.exp]
  refine Subalgebra.sum_mem _ fun i _ ↦ ?_
  rw [← algebraMap_smul R]
  exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hx _) _

end General

variable {R : Type*} [CommRing R] {N : ℕ} {κ : Type*}

/-- **The embedding of the block `j`**: the generators `(a, ε)` of a block go to `(j, a, ε)`,
and the other blocks are extended by zero. -/
def blockEmb [DecidableEq (Fin (N + 1))] (j : Fin (N + 1)) :
    (κ ×ₗ Fin 2 → R) →ₗ[R] ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2 → R) where
  toFun x p := if (ofLex (ofLex p).1).1 = j then x (toLex ((ofLex (ofLex p).1).2, (ofLex p).2))
    else 0
  map_add' x y := by
    ext p
    split_ifs <;> simp_all
  map_smul' r x := by
    ext p
    split_ifs <;> simp_all

theorem blockEmb_single [DecidableEq κ] (j : Fin (N + 1)) (q : κ ×ₗ Fin 2) (r : R) :
    blockEmb (R := R) j (Pi.single q r) =
      Pi.single (toLex (toLex (j, (ofLex q).1), (ofLex q).2)) r := by
  obtain ⟨⟨a, c⟩, rfl⟩ := toLex.surjective q
  ext p
  obtain ⟨⟨s, c'⟩, rfl⟩ := toLex.surjective p
  obtain ⟨⟨j', a'⟩, rfl⟩ := toLex.surjective s
  by_cases h : j' = j
  · subst h
    simp [blockEmb, Pi.single_apply]
  · simp [blockEmb, h]

section Fubini

/-- The generators of a block followed by those of `N + 1` blocks, as the generators of `N + 2`
blocks: `(a, ε) ↦ (0, a, ε)` and `(j, a, ε) ↦ (j + 1, a, ε)`. -/
def blockConsIndex (x : (κ ×ₗ Fin 2) ⊕ₗ ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2)) :
    (Fin (N + 1 + 1) ×ₗ κ) ×ₗ Fin 2 :=
  Sum.elim (fun q ↦ toLex (toLex (0, (ofLex q).1), (ofLex q).2))
    (fun p ↦ toLex (toLex ((ofLex (ofLex p).1).1.succ, (ofLex (ofLex p).1).2), (ofLex p).2))
    (ofLex x)

theorem surjective_blockConsIndex : Function.Surjective (blockConsIndex (N := N) (κ := κ)) := by
  intro p
  obtain ⟨⟨s, e⟩, rfl⟩ := toLex.surjective p
  obtain ⟨⟨j, a⟩, rfl⟩ := toLex.surjective s
  induction j using Fin.cases with
  | zero => exact ⟨toLex (Sum.inl (toLex (a, e))), rfl⟩
  | succ j => exact ⟨toLex (Sum.inr (toLex (toLex (j, a), e))), rfl⟩

variable [LinearOrder κ]

theorem strictMono_blockConsIndex : StrictMono (blockConsIndex (N := N) (κ := κ)) := by
  intro x y h
  obtain ⟨q | p, rfl⟩ := toLex.surjective x <;> obtain ⟨q' | p', rfl⟩ := toLex.surjective y
  · obtain ⟨⟨a, e⟩, rfl⟩ := toLex.surjective q
    obtain ⟨⟨a', e'⟩, rfl⟩ := toLex.surjective q'
    simpa [blockConsIndex, Prod.Lex.toLex_lt_toLex, Sum.Lex.inl_lt_inl_iff] using h
  · obtain ⟨⟨a, e⟩, rfl⟩ := toLex.surjective q
    obtain ⟨⟨s, e'⟩, rfl⟩ := toLex.surjective p'
    obtain ⟨⟨j, a'⟩, rfl⟩ := toLex.surjective s
    simp [blockConsIndex, Prod.Lex.toLex_lt_toLex, Fin.succ_pos]
  · exact absurd h Sum.Lex.not_inr_lt_inl
  · obtain ⟨⟨s, e⟩, rfl⟩ := toLex.surjective p
    obtain ⟨⟨j, a⟩, rfl⟩ := toLex.surjective s
    obtain ⟨⟨s', e'⟩, rfl⟩ := toLex.surjective p'
    obtain ⟨⟨j', a'⟩, rfl⟩ := toLex.surjective s'
    simpa [blockConsIndex, Prod.Lex.toLex_lt_toLex, Sum.Lex.inr_lt_inr_iff] using h

variable [Fintype κ]

/-- The extension by zero of `N + 1` blocks to the blocks `1, …, N + 1` of `N + 2` blocks. -/
noncomputable def blockShift :
    ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2 → R) →ₗ[R] ((Fin (N + 1 + 1) ×ₗ κ) ×ₗ Fin 2 → R) :=
  (Pi.basisFun R _).constr R fun p ↦ Pi.single (blockConsIndex (toLex (Sum.inr p))) 1

theorem blockShift_single (p : (Fin (N + 1) ×ₗ κ) ×ₗ Fin 2) :
    blockShift (R := R) (Pi.single p 1) = Pi.single (blockConsIndex (toLex (Sum.inr p))) 1 := by
  rw [← Pi.basisFun_apply R, blockShift, Basis.constr_basis]

theorem blockShift_comp_blockEmb (j : Fin (N + 1)) :
    blockShift (R := R) (κ := κ) ∘ₗ blockEmb j = blockEmb j.succ := by
  refine (Pi.basisFun R _).ext fun q ↦ ?_
  rw [LinearMap.comp_apply, Pi.basisFun_apply, blockEmb_single, blockShift_single,
    blockEmb_single]
  rfl

/-- **Berezin–Fubini over `N + 1` blocks**: the ordered product of elements of the blocks
integrates to the product of their integrals. -/
theorem berezin_list_prod_ofFn_map_blockEmb : ∀ {N : ℕ}
    (x : Fin (N + 1) → ExteriorAlgebra R (κ ×ₗ Fin 2 → R)),
    berezin (Pi.basisFun R ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2))
        (List.ofFn fun j ↦ map (blockEmb j) (x j)).prod =
      ∏ j, berezin (Pi.basisFun R (κ ×ₗ Fin 2)) (x j)
  | 0, x => by
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_singleton, Fin.prod_univ_one]
    have hmono : StrictMono fun q : κ ×ₗ Fin 2 ↦
        (toLex (toLex ((0 : Fin 1), (ofLex q).1), (ofLex q).2) : (Fin 1 ×ₗ κ) ×ₗ Fin 2) := by
      intro q q' h
      obtain ⟨⟨a, e⟩, rfl⟩ := toLex.surjective q
      obtain ⟨⟨a', e'⟩, rfl⟩ := toLex.surjective q'
      simpa [Prod.Lex.toLex_lt_toLex] using h
    have hsurj : Function.Surjective fun q : κ ×ₗ Fin 2 ↦
        (toLex (toLex ((0 : Fin 1), (ofLex q).1), (ofLex q).2) : (Fin 1 ×ₗ κ) ×ₗ Fin 2) := by
      intro p
      obtain ⟨⟨s, e⟩, rfl⟩ := toLex.surjective p
      obtain ⟨⟨j, a⟩, rfl⟩ := toLex.surjective s
      exact ⟨toLex (a, e), by rw [Subsingleton.elim j 0]; rfl⟩
    refine berezin_map_of_orderIso _ _ (StrictMono.orderIsoOfSurjective _ hmono hsurj)
      (fun q ↦ ?_) (x 0)
    rw [Pi.basisFun_apply, blockEmb_single, StrictMono.coe_orderIsoOfSurjective,
      Pi.basisFun_apply]
  | N + 1, x => by
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
      ← berezin_list_prod_ofFn_map_blockEmb (fun j ↦ x j.succ)]
    have hY : (List.ofFn fun i : Fin (N + 1) ↦ map (blockEmb i.succ) (x i.succ)).prod =
        map blockShift (List.ofFn fun j ↦ map (blockEmb j) (x j.succ)).prod := by
      rw [map_list_prod, List.map_ofFn]
      refine congrArg List.prod (congrArg List.ofFn (funext fun j ↦ ?_))
      rw [Function.comp_apply, ← AlgHom.comp_apply, map_comp_map, blockShift_comp_blockEmb]
    let e := StrictMono.orderIsoOfSurjective _ (strictMono_blockConsIndex (N := N) (κ := κ))
      surjective_blockConsIndex
    rw [hY, ← berezin_reindex _ e.symm]
    refine berezin_map_mul_map _ _ _ (fun q ↦ ?_) (fun p ↦ ?_) _ _
    · rw [Pi.basisFun_apply, blockEmb_single, Basis.reindex_apply, Pi.basisFun_apply]
      rfl
    · rw [Pi.basisFun_apply, blockShift_single, Basis.reindex_apply, Pi.basisFun_apply]
      rfl

end Fubini

variable [Fintype κ] [LinearOrder κ] [Algebra ℚ R]

/-- **The transfer-matrix form of a Berezin integral on a cycle of blocks with even
insertions**: with crossing pairs `c_{j m} ι(α_{j m}) ι(β_{j m})` between the blocks `j` and
`j + 1` (cyclically) and even elements `Xⱼ` of the blocks,
`∫ exp (∑ⱼ ∑ₘ c_{j m} ι(α_{j m}) ι(β_{j m})) X₀ ⋯ X_N =
  ∑_I (∏ⱼ ∏_{m ∈ Iⱼ} c_{j m}) (-1)^{|I_last|} ∏ⱼ ∫ β_{I_{j-1}} Xⱼ ᵗα_{Iⱼ}`. -/
theorem berezin_exp_mul_cycle {K : Type*} [Fintype K] [LinearOrder K]
    (X : Fin (N + 1) → ExteriorAlgebra R (κ ×ₗ Fin 2 → R))
    (hX : ∀ j, X j ∈ CliffordAlgebra.even (0 : QuadraticForm R (κ ×ₗ Fin 2 → R)))
    (c : Fin (N + 1) → K → R) (α β : Fin (N + 1) → K → (κ ×ₗ Fin 2 → R)) :
    berezin (Pi.basisFun R ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2))
        (IsNilpotent.exp (∑ j, ∑ m, c j m • (ι R (blockEmb j (α j m)) *
            ι R (blockEmb (finRotate (N + 1) j) (β j m)))) *
          (List.ofFn fun j ↦ map (blockEmb j) (X j)).prod) =
      ∑ I : Fin (N + 1) → Finset K, (∏ j, ∏ m ∈ I j, c j m) * (-1) ^ (I (Fin.last N)).card *
        ∏ j, berezin (Pi.basisFun R (κ ×ₗ Fin 2))
          (((I ((finRotate (N + 1)).symm j)).sort.map fun m ↦
              ι R (β ((finRotate (N + 1)).symm j) m)).prod *
            X j * CliffordAlgebra.reverse (((I j).sort.map fun m ↦ ι R (α j m)).prod)) := by
  let Z := Subalgebra.center R (ExteriorAlgebra R ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2 → R))
  -- the crossing exponent as a sum of square-zero elements of the centre
  let zP (j : Fin (N + 1)) (m : K) : Z := c j m • ⟨_, ι_mul_ι_mem_center (R := R)
    (blockEmb j (α j m)) (blockEmb (finRotate (N + 1) j) (β j m))⟩
  have hzP (j : Fin (N + 1)) (m : K) : zP j m ^ 2 = 0 := by
    apply Subtype.ext
    simp [zP, pow_two, ι_mul_ι_mul_self]
  have hn : IsNilpotent (∑ j, ∑ m, zP j m) :=
    isNilpotent_sum fun j _ ↦ isNilpotent_sum fun m _ ↦ ⟨2, hzP j m⟩
  have hsum : ∑ j, ∑ m, c j m • (ι R (blockEmb j (α j m)) *
      ι R (blockEmb (finRotate (N + 1) j) (β j m))) =
      ((∑ j, ∑ m, zP j m : Z) : ExteriorAlgebra R ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2 → R)) := by
    simp [zP]
  have hexp : IsNilpotent.exp ((∑ j, ∑ m, zP j m : Z) :
      ExteriorAlgebra R ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2 → R)) =
      ((IsNilpotent.exp (∑ j, ∑ m, zP j m) : Z) :
        ExteriorAlgebra R ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2 → R)) :=
    (IsNilpotent.map_exp hn (Subalgebra.val _)).symm
  have hZ : IsNilpotent.exp (∑ j, ∑ m, zP j m) =
      ∑ I : Fin (N + 1) → Finset K, ∏ j, ∏ m ∈ I j, zP j m :=
    IsNilpotent.exp_sum_sum zP hzP
  -- expansion into subsets of the crossing modes
  rw [hsum, hexp, hZ, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  -- the factors of the term of `I`
  let P (j : Fin (N + 1)) := map (blockEmb j) (X j)
  let A (j : Fin (N + 1)) := CliffordAlgebra.reverse
    (((I j).sort.map fun m ↦ ι R (blockEmb j (α j m))).prod)
  let B (j : Fin (N + 1)) :=
    ((I j).sort.map fun m ↦ ι R (blockEmb (finRotate (N + 1) j) (β j m))).prod
  have hcoe (F : Fin (N + 1) → Z) :
      ((∏ j, F j : Z) : ExteriorAlgebra R ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2 → R)) =
      (List.ofFn fun j ↦ (F j : ExteriorAlgebra R ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2 → R))).prod := by
    rw [← Fin.prod_ofFn, SubmonoidClass.coe_list_prod, List.map_ofFn]
    rfl
  have hF (j : Fin (N + 1)) : ((∏ m ∈ I j, zP j m : Z) :
      ExteriorAlgebra R ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2 → R)) =
      (∏ m ∈ I j, c j m) • (A j * B j) :=
    coe_prod_smul_ι_mul_ι _ _ _ _
  have hPc (j : Fin (N + 1)) (y) : Commute (P j) y :=
    ((Subalgebra.mem_center_iff.1 (even_le_center (map_mem_even _ (hX j)))) y).symm
  have hAB (j : Fin (N + 1)) (y) : Commute (A j * B j) y := by
    have h := list_prod_ι_mul_ι (R := R) (I j).sort (fun m ↦ blockEmb j (α j m))
      (fun m ↦ blockEmb (finRotate (N + 1) j) (β j m))
    simp only [A, B]
    rw [← h]
    refine Commute.list_prod_left _ _ fun z hz ↦ ?_
    obtain ⟨m, _, rfl⟩ := List.mem_map.1 hz
    exact ((Subalgebra.mem_center_iff.1 (ι_mul_ι_mem_center _ _)) y).symm
  have hs : A (Fin.last N) * B (Fin.last N) =
      (-1 : R) ^ (I (Fin.last N)).card • (B (Fin.last N) * A (Fin.last N)) := by
    have h := reverse_list_prod_mul_list_prod (R := R) (I (Fin.last N)).sort
      (fun m ↦ blockEmb (Fin.last N) (α (Fin.last N) m))
      (fun m ↦ blockEmb (finRotate (N + 1) (Fin.last N)) (β (Fin.last N) m))
    rw [Finset.length_sort] at h
    exact h
  have hx : (List.ofFn fun j ↦ B ((finRotate (N + 1)).symm j) * (P j * A j)) =
      List.ofFn fun j ↦ map (blockEmb j)
        (((I ((finRotate (N + 1)).symm j)).sort.map fun m ↦
            ι R (β ((finRotate (N + 1)).symm j) m)).prod *
          X j * CliffordAlgebra.reverse (((I j).sort.map fun m ↦ ι R (α j m)).prod)) := by
    refine congrArg List.ofFn (funext fun j ↦ ?_)
    simp only [P, A, B, map_mul, map_list_prod, List.map_map, Function.comp_def, map_apply_ι,
      map_reverse, Equiv.apply_symm_apply, mul_assoc]
  have hPAB : (List.ofFn fun j ↦ A j * B j * P j) = List.ofFn fun j ↦ P j * (A j * B j) :=
    congrArg List.ofFn (funext fun j ↦ (hAB j (P j)).eq)
  -- regrouping around the cycle and Berezin–Fubini
  rw [hcoe]
  simp only [hF]
  rw [List.prod_ofFn_smul, smul_mul_assoc,
    List.prod_ofFn_mul_prod_ofFn_of_commute (fun j ↦ A j * B j) P hAB, hPAB,
    List.prod_ofFn_mul_mul_eq_smul_prod_ofFn_finRotate P A B hPc hAB _ hs,
    hx, map_smul, map_smul, berezin_list_prod_ofFn_map_blockEmb, smul_eq_mul, smul_eq_mul,
    mul_assoc]

/-- **The transfer-matrix form of a Gaussian Berezin integral on a cycle of blocks with even
insertions**: with block quadratic forms `Qⱼ`, crossing pairs `c_{j m} ι(α_{j m}) ι(β_{j m})`
between the blocks `j` and `j + 1` (cyclically) and even elements `Xⱼ` of the blocks,
`∫ exp (∑ⱼ Qⱼ + ∑ⱼ ∑ₘ c_{j m} ι(α_{j m}) ι(β_{j m})) X₀ ⋯ X_N =
  ∑_I (∏ⱼ ∏_{m ∈ Iⱼ} c_{j m}) (-1)^{|I_last|} ∏ⱼ ∫ β_{I_{j-1}} exp(Qⱼ) Xⱼ ᵗα_{Iⱼ}`. -/
theorem berezin_exp_add_mul_cycle {K : Type*} [Fintype K] [LinearOrder K]
    (Q : Fin (N + 1) → ExteriorAlgebra R (κ ×ₗ Fin 2 → R))
    (hQ : ∀ j, Q j ∈ ⋀[R]^2 (κ ×ₗ Fin 2 → R))
    (X : Fin (N + 1) → ExteriorAlgebra R (κ ×ₗ Fin 2 → R))
    (hX : ∀ j, X j ∈ CliffordAlgebra.even (0 : QuadraticForm R (κ ×ₗ Fin 2 → R)))
    (c : Fin (N + 1) → K → R) (α β : Fin (N + 1) → K → (κ ×ₗ Fin 2 → R)) :
    berezin (Pi.basisFun R ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2))
        (IsNilpotent.exp (∑ j, map (blockEmb j) (Q j) +
          ∑ j, ∑ m, c j m • (ι R (blockEmb j (α j m)) *
            ι R (blockEmb (finRotate (N + 1) j) (β j m)))) *
          (List.ofFn fun j ↦ map (blockEmb j) (X j)).prod) =
      ∑ I : Fin (N + 1) → Finset K, (∏ j, ∏ m ∈ I j, c j m) * (-1) ^ (I (Fin.last N)).card *
        ∏ j, berezin (Pi.basisFun R (κ ×ₗ Fin 2))
          (((I ((finRotate (N + 1)).symm j)).sort.map fun m ↦
              ι R (β ((finRotate (N + 1)).symm j) m)).prod *
            (IsNilpotent.exp (Q j) * X j) *
            CliffordAlgebra.reverse (((I j).sort.map fun m ↦ ι R (α j m)).prod)) := by
  have hQn (j : Fin (N + 1)) : IsNilpotent (Q j) :=
    isNilpotent_of_mem_exteriorPower (Pi.basisFun R (κ ×ₗ Fin 2)) two_ne_zero (hQ j)
  have hQc (j : Fin (N + 1)) (y) : Commute (map (blockEmb j) (Q j)) y :=
    ((Subalgebra.mem_center_iff.1
      (mem_center_of_mem_exteriorPower_two (map_mem_exteriorPower _ (hQ j)))) y).symm
  have hQs : IsNilpotent (∑ j, map (blockEmb j) (Q j)) :=
    Commute.isNilpotent_sum (fun j _ ↦ (hQn j).map _) fun i j _ _ ↦ hQc i _
  have hC : IsNilpotent (∑ j, ∑ m, c j m • (ι R (blockEmb j (α j m)) *
      ι R (blockEmb (finRotate (N + 1) j) (β j m)))) := by
    have h := isNilpotent_sum_smul_ι_mul_ι (R := R) (Finset.univ : Finset (Fin (N + 1) × K))
      (fun p ↦ c p.1 p.2) (fun p ↦ blockEmb p.1 (α p.1 p.2))
      (fun p ↦ blockEmb (finRotate (N + 1) p.1) (β p.1 p.2))
    rw [← Fintype.sum_prod_type']
    exact h
  have hX' (j : Fin (N + 1)) : IsNilpotent.exp (map (blockEmb j) (Q j)) *
      map (blockEmb j) (X j) = map (blockEmb j) (IsNilpotent.exp (Q j) * X j) := by
    rw [map_mul, IsNilpotent.map_exp (hQn j)]
  rw [add_comm (∑ j, map (blockEmb j) (Q j)), IsNilpotent.exp_add_of_commute
      (Commute.sum_right _ _ _ fun j _ ↦ (hQc j _).symm) hC hQs, mul_assoc,
    IsNilpotent.exp_sum_eq_prod_ofFn _ (fun j ↦ (hQn j).map _) (fun i j ↦ hQc i _),
    List.prod_ofFn_mul_prod_ofFn_of_commute _ _
      (fun j y ↦ IsNilpotent.commute_exp_left (hQc j y))]
  simp only [hX']
  exact berezin_exp_mul_cycle _ (fun j ↦ Subalgebra.mul_mem _
    (exp_mem_even (mem_even_of_mem_exteriorPower_two (hQ j))) (hX j)) c α β

/-- **The transfer-matrix form of a Gaussian Berezin integral on a cycle of blocks**: with
block quadratic forms `Qⱼ` and crossing pairs `c_{j m} ι(α_{j m}) ι(β_{j m})` between the
blocks `j` and `j + 1` (cyclically),
`∫ exp (∑ⱼ Qⱼ + ∑ⱼ ∑ₘ c_{j m} ι(α_{j m}) ι(β_{j m})) =
  ∑_I (∏ⱼ ∏_{m ∈ Iⱼ} c_{j m}) (-1)^{|I_last|} ∏ⱼ ∫ β_{I_{j-1}} exp(Qⱼ) ᵗα_{Iⱼ}`. -/
theorem berezin_exp_cycle {K : Type*} [Fintype K] [LinearOrder K]
    (Q : Fin (N + 1) → ExteriorAlgebra R (κ ×ₗ Fin 2 → R))
    (hQ : ∀ j, Q j ∈ ⋀[R]^2 (κ ×ₗ Fin 2 → R)) (c : Fin (N + 1) → K → R)
    (α β : Fin (N + 1) → K → (κ ×ₗ Fin 2 → R)) :
    berezin (Pi.basisFun R ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2))
        (IsNilpotent.exp (∑ j, map (blockEmb j) (Q j) +
          ∑ j, ∑ m, c j m • (ι R (blockEmb j (α j m)) *
            ι R (blockEmb (finRotate (N + 1) j) (β j m))))) =
      ∑ I : Fin (N + 1) → Finset K, (∏ j, ∏ m ∈ I j, c j m) * (-1) ^ (I (Fin.last N)).card *
        ∏ j, berezin (Pi.basisFun R (κ ×ₗ Fin 2))
          (((I ((finRotate (N + 1)).symm j)).sort.map fun m ↦
              ι R (β ((finRotate (N + 1)).symm j) m)).prod *
            IsNilpotent.exp (Q j) *
            CliffordAlgebra.reverse (((I j).sort.map fun m ↦ ι R (α j m)).prod)) := by
  have h := berezin_exp_add_mul_cycle Q hQ (fun _ ↦ 1) (fun _ ↦ Subalgebra.one_mem _) c α β
  simp only [map_one, List.ofFn_const, List.prod_replicate, one_pow, mul_one] at h
  exact h

end ExteriorAlgebra
