/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TreeNorm
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Berezin
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.GroupTheory.Perm.Fin

/-!
# The tree norms of a Grassmann element through its antisymmetric kernels

Let `b` be a basis, indexed by a finite linearly ordered type `I`, of a module over a normed
field of characteristic zero, and write `ψ(i) = ι(b i)`. An element of the Grassmann algebra is
written through kernels as `F = ∑_{p ≥ 1} (p!)⁻¹ ∑_{u : Fin p → I} F_p(u) ψ(u₁) ⋯ ψ(u_p)` with
every `F_p` antisymmetric, `F_p(u ∘ σ) = sgn(σ) F_p(u)`. The coefficient of `F` on the ordered
monomial of a set `S` of size `p` is the kernel at the increasing enumeration of `S`
(`ExteriorAlgebra.basis_repr_sum_kernel`), and for a weight `W` depending on the set
`{u₁, …, u_p}` only the kernel sums of the tree norms are the coefficient formulas:
* `ExteriorAlgebra.sum_kernel_eq_treeSumNorm`:
  `∑_p h^p/(p - 1)! ∑_u ‖F_p(u)‖ W(u) = ∑_S |S| h^{|S|} ‖F_S‖ W(S) = treeSumNorm`;
* `ExteriorAlgebra.sum_kernel_iSup_eq_treeRootNorm`:
  `∑_p h^p/(p - 1)! sup_a ∑_{u, u₁ = a} ‖F_p(u)‖ W(u) = treeRootNorm`, the supremum taken at
  each degree.
The tools: a tuple with distinct entries is the increasing enumeration of its image composed with
a permutation (`Set.powersetCard.exists_comp_perm_eq_of_injective`), so a sum over tuples that
vanishes at tuples with a repeated entry is a sum over sets and permutations
(`Set.powersetCard.sum_eq_sum_sum_perm`); an antisymmetric kernel vanishes at a tuple with a
repeated entry (`Equiv.Perm.eq_zero_of_comp_eq_sign_smul`); and the coefficients of
`∑_u f(u) ψ(u₁) ⋯ ψ(u_p)` are `p!` times the kernel at the increasing enumerations
(`ExteriorAlgebra.basis_repr_sum_smul_ιMulti_comp`).

## References

* J. Feldman, H. Knörrer and E. Trubowitz, *Fermionic functional integrals and the
  renormalization group*, CRM Monograph Series 16, American Mathematical Society (2002).
-/

@[expose] public section

namespace Set.powersetCard

variable {I : Type*} [LinearOrder I] {p : ℕ}

/-- The increasing enumeration of `S`, composed with a permutation, has image `S`. -/
theorem image_comp_perm (S : powersetCard I p) (σ : Equiv.Perm (Fin p)) :
    Finset.univ.image (⇑(ofFinEmbEquiv.symm S) ∘ ⇑σ) = (S : Finset I) := by
  rw [← Finset.image_image, Finset.image_univ_equiv]
  exact Finset.image_orderEmbOfFin_univ (S : Finset I) (card_eq S)

/-- A tuple with distinct entries is the increasing enumeration of a set composed with a
permutation. -/
theorem exists_comp_perm_eq_of_injective {u : Fin p → I} (hu : Function.Injective u) :
    ∃ (S : powersetCard I p) (σ : Equiv.Perm (Fin p)), ⇑(ofFinEmbEquiv.symm S) ∘ ⇑σ = u := by
  have hmono : StrictMono (u ∘ Tuple.sort u) :=
    (Tuple.monotone_sort u).strictMono_of_injective (hu.comp (Tuple.sort u).injective)
  refine ⟨ofFinEmbEquiv (OrderEmbedding.ofStrictMono _ hmono), (Tuple.sort u).symm, ?_⟩
  rw [Equiv.symm_apply_apply]
  funext i
  simp only [Function.comp_apply, OrderEmbedding.coe_ofStrictMono, Equiv.apply_symm_apply]

/-- **A sum over tuples by sets and permutations**: if `g` vanishes at every tuple with a repeated
entry, the sum of `g` over the tuples `Fin p → I` is the sum, over the sets `S` of size `p` and
the permutations `σ`, of `g` at the increasing enumeration of `S` composed with `σ`. -/
theorem sum_eq_sum_sum_perm [Fintype I] {β : Type*} [AddCommMonoid β] (g : (Fin p → I) → β)
    (hg : ∀ u, ¬Function.Injective u → g u = 0) :
    ∑ u, g u =
      ∑ S : powersetCard I p, ∑ σ : Equiv.Perm (Fin p), g (⇑(ofFinEmbEquiv.symm S) ∘ ⇑σ) := by
  have hinj : Set.InjOn (fun x : powersetCard I p × Equiv.Perm (Fin p) ↦
      ⇑(ofFinEmbEquiv.symm x.1) ∘ ⇑x.2)
      ↑(Finset.univ : Finset (powersetCard I p × Equiv.Perm (Fin p))) := by
    rintro ⟨S, σ⟩ - ⟨S', σ'⟩ - h
    have h' : ⇑(ofFinEmbEquiv.symm S) ∘ ⇑σ = ⇑(ofFinEmbEquiv.symm S') ∘ ⇑σ' := h
    have hS : S = S' :=
      Subtype.ext (by rw [← image_comp_perm S σ, ← image_comp_perm S' σ', h'])
    subst hS
    exact Prod.ext rfl (Equiv.ext fun i ↦ (ofFinEmbEquiv.symm S).injective (congrFun h' i))
  have himage : ∑ u ∈ Finset.univ.image (fun x : powersetCard I p × Equiv.Perm (Fin p) ↦
      ⇑(ofFinEmbEquiv.symm x.1) ∘ ⇑x.2), g u =
      ∑ x : powersetCard I p × Equiv.Perm (Fin p), g (⇑(ofFinEmbEquiv.symm x.1) ∘ ⇑x.2) :=
    Finset.sum_image hinj
  rw [← Fintype.sum_prod_type', ← himage]
  refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ hg u fun hu' ↦ hu ?_).symm
  obtain ⟨S, σ, h⟩ := exists_comp_perm_eq_of_injective hu'
  exact Finset.mem_image.2 ⟨(S, σ), Finset.mem_univ _, h⟩

omit [LinearOrder I] in
/-- A sum over the sets of size `n`, as elements of `Set.powersetCard`, is the sum over the
finsets of cardinality `n`. -/
theorem sum_eq_sum_filter_card [Fintype I] {β : Type*} [AddCommMonoid β] (n : ℕ)
    (G : Finset I → β) :
    ∑ S : powersetCard I n, G S = ∑ s ∈ Finset.univ.filter (fun s : Finset I ↦ s.card = n), G s :=
  Finset.sum_bij (fun S _ ↦ (S : Finset I))
    (fun S _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, card_eq S⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun s hs ↦ ⟨⟨s, mem_iff.2 (Finset.mem_filter.1 hs).2⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ rfl

end Set.powersetCard

namespace Equiv.Perm

/-- **An antisymmetric function vanishes at a tuple with a repeated entry**: if
`f (u ∘ σ) = sign σ • f u` for all permutations `σ`, over a field of characteristic zero, then
`f u = 0` whenever `u` is not injective. -/
theorem eq_zero_of_comp_eq_sign_smul {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    [CharZero K] {f : (ι → κ) → K} (hf : ∀ (σ : Perm ι) (u : ι → κ), f (u ∘ σ) = sign σ • f u)
    {u : ι → κ} (hu : ¬Function.Injective u) : f u = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hu
  have hcomp : u ∘ swap i j = u := by
    funext x
    rw [Function.comp_apply]
    by_cases h1 : x = i
    · rw [h1, swap_apply_left]
      exact hij.symm
    · by_cases h2 : x = j
      · rw [h2, swap_apply_right]
        exact hij
      · rw [swap_apply_of_ne_of_ne h1 h2]
  have h := hf (swap i j) u
  rw [hcomp, sign_swap hne, Units.smul_def, Units.val_neg, Units.val_one, neg_smul,
    one_smul] at h
  have h2 : f u + f u = 0 := by
    calc f u + f u = f u + -f u := by rw [← h]
      _ = 0 := add_neg_cancel (f u)
  exact add_self_eq_zero.1 h2

end Equiv.Perm

namespace Set.powersetCard

variable {I : Type*} [Fintype I] [LinearOrder I] {K : Type*} [NormedField K] [CharZero K]

/-- **The kernel sum at one degree**: for an antisymmetric `f` on the tuples `Fin p → I` and a
weight `W` of the image of a tuple,
`∑_u ‖f u‖ W(u₁, …, u_p) = p! ∑_{|S| = p} ‖f(increasing enumeration of S)‖ W(S)`. -/
theorem sum_norm_mul_image_eq {p : ℕ} (f : (Fin p → I) → K)
    (hf : ∀ (σ : Equiv.Perm (Fin p)) (u : Fin p → I), f (u ∘ σ) = Equiv.Perm.sign σ • f u)
    (W : Finset I → ℝ) :
    ∑ u, ‖f u‖ * W (Finset.univ.image u) =
      p.factorial * ∑ S : powersetCard I p, ‖f ⇑(ofFinEmbEquiv.symm S)‖ * W S := by
  rw [sum_eq_sum_sum_perm (fun u ↦ ‖f u‖ * W (Finset.univ.image u)) fun u hu ↦ by
    simp [Equiv.Perm.eq_zero_of_comp_eq_sign_smul hf hu], Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hterm : ∀ σ : Equiv.Perm (Fin p), ‖f (⇑(ofFinEmbEquiv.symm S) ∘ ⇑σ)‖ *
      W (Finset.univ.image (⇑(ofFinEmbEquiv.symm S) ∘ ⇑σ)) =
      ‖f ⇑(ofFinEmbEquiv.symm S)‖ * W S := by
    intro σ
    rw [hf, image_comp_perm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Units.smul_def]
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- **The rooted kernel sum at one degree**: for an antisymmetric `f` on the tuples
`Fin (k + 1) → I`, the sum over the tuples with first entry `a` is
`∑_{u, u₀ = a} ‖f u‖ W(u₀, …, u_k) = k! ∑_{|S| = k + 1, a ∈ S} ‖f(e_S)‖ W(S)`, `e_S` the increasing
enumeration of `S`. -/
theorem sum_filter_norm_mul_image_eq {k : ℕ} (f : (Fin (k + 1) → I) → K)
    (hf : ∀ (σ : Equiv.Perm (Fin (k + 1))) (u : Fin (k + 1) → I),
      f (u ∘ σ) = Equiv.Perm.sign σ • f u)
    (W : Finset I → ℝ) (a : I) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin (k + 1) → I ↦ u 0 = a),
        ‖f u‖ * W (Finset.univ.image u) =
      k.factorial * ∑ S ∈ Finset.univ.filter
        (fun S : powersetCard I (k + 1) ↦ a ∈ (S : Finset I)),
          ‖f ⇑(ofFinEmbEquiv.symm S)‖ * W S := by
  rw [Finset.sum_filter, sum_eq_sum_sum_perm
    (fun u ↦ if u 0 = a then ‖f u‖ * W (Finset.univ.image u) else 0) fun u hu ↦ by
      simp [Equiv.Perm.eq_zero_of_comp_eq_sign_smul hf hu], Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hterm : ∀ σ : Equiv.Perm (Fin (k + 1)),
      (if (⇑(ofFinEmbEquiv.symm S) ∘ ⇑σ) 0 = a then ‖f (⇑(ofFinEmbEquiv.symm S) ∘ ⇑σ)‖ *
        W (Finset.univ.image (⇑(ofFinEmbEquiv.symm S) ∘ ⇑σ)) else 0) =
      if (ofFinEmbEquiv.symm S) (σ 0) = a then ‖f ⇑(ofFinEmbEquiv.symm S)‖ * W S else 0 := by
    intro σ
    rw [hf, image_comp_perm, Function.comp_apply]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Units.smul_def]
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm,
    Fintype.sum_prod_type]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  congr 1
  by_cases ha : a ∈ (S : Finset I)
  · obtain ⟨j₀, hj₀⟩ : ∃ j₀, (ofFinEmbEquiv.symm S) j₀ = a := by
      have hr : a ∈ Set.range ⇑(ofFinEmbEquiv.symm S) := by
        rw [show ⇑(ofFinEmbEquiv.symm S) =
          ⇑(Finset.orderEmbOfFin (S : Finset I) (card_eq S)) from rfl,
          Finset.range_orderEmbOfFin]
        exact ha
      exact hr
    rw [ite_eq_left ha, Finset.sum_eq_single j₀ (fun j _ hj ↦ ite_eq_right fun h ↦ hj
      ((ofFinEmbEquiv.symm S).injective (h.trans hj₀.symm)))
      (fun h ↦ absurd (Finset.mem_univ j₀) h), ite_eq_left hj₀]
  · rw [ite_eq_right ha]
    refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ ha ?_
    rw [← h]
    exact Finset.orderEmbOfFin_mem (S : Finset I) (card_eq S) j

end Set.powersetCard

namespace ExteriorAlgebra

open Set.powersetCard

section Coeff

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype I] [LinearOrder I]

/-- **The coefficients of a kernel sum**: for an antisymmetric `f` on the tuples `Fin p → I`, the
coefficient of `∑_u f(u) ι(b u₁) ⋯ ι(b u_p)` on the ordered monomial of a set `S` of size `p` is
`p!` times `f` at the increasing enumeration of `S`. -/
theorem basis_repr_sum_smul_ιMulti_comp (b : Module.Basis I R M) {p : ℕ} (f : (Fin p → I) → R)
    (hf : ∀ (σ : Equiv.Perm (Fin p)) (u : Fin p → I), f (u ∘ σ) = Equiv.Perm.sign σ • f u)
    (S : Set.powersetCard I p) :
    b.ExteriorAlgebra.repr (∑ u, f u • ιMulti R p (b ∘ u)) S =
      p.factorial * f ⇑(ofFinEmbEquiv.symm S) := by
  have hb : ∀ S' : Set.powersetCard I p,
      ιMulti R p (⇑b ∘ ⇑(ofFinEmbEquiv.symm S')) = b.ExteriorAlgebra S' :=
    fun S' ↦ (basis_apply_powersetCard b S').symm
  have hsum : ∑ u, f u • ιMulti R p (b ∘ u) = ∑ S' : Set.powersetCard I p,
      (p.factorial : R) • (f ⇑(ofFinEmbEquiv.symm S') • b.ExteriorAlgebra S') := by
    rw [sum_eq_sum_sum_perm (fun u ↦ f u • ιMulti R p (b ∘ u)) fun u hu ↦
      (congrArg (f u • ·) ((ιMulti R p).map_eq_zero_of_not_injective (⇑b ∘ u)
        fun h ↦ hu h.of_comp)).trans (smul_zero _)]
    refine Finset.sum_congr rfl fun S' _ ↦ ?_
    have hterm : ∀ σ : Equiv.Perm (Fin p), f (⇑(ofFinEmbEquiv.symm S') ∘ ⇑σ) •
        ιMulti R p (⇑b ∘ (⇑(ofFinEmbEquiv.symm S') ∘ ⇑σ)) =
        f ⇑(ofFinEmbEquiv.symm S') • b.ExteriorAlgebra S' := by
      intro σ
      rw [hf, ← Function.comp_assoc, AlternatingMap.map_perm, hb S']
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Units.smul_def]
    rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul R]
  rw [hsum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single S]
  · rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one]
  · intro S' _ hS'
    rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, ite_eq_right fun h ↦ hS' (Subtype.ext h), smul_zero, smul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ S) h

end Coeff

section Kernel

variable {K M I : Type*} [NormedField K] [CharZero K] [AddCommGroup M] [Module K M] [Fintype I]
  [LinearOrder I]

/-- **The coefficients of an element given by antisymmetric kernels**: if
`F = ∑_{k < |I|} ((k + 1)!)⁻¹ ∑_u f_k(u) ι(b u₀) ⋯ ι(b u_k)` with every `f_k` antisymmetric,
the coefficient of `F` on the ordered monomial of a set `S` of size `k + 1` is `f_k` at the
increasing enumeration of `S`. -/
theorem basis_repr_sum_kernel (b : Module.Basis I K M) (f : ∀ k : ℕ, (Fin (k + 1) → I) → K)
    (hf : ∀ k (σ : Equiv.Perm (Fin (k + 1))) (u : Fin (k + 1) → I),
      f k (u ∘ σ) = Equiv.Perm.sign σ • f k u)
    {F : ExteriorAlgebra K M}
    (hF : F = ∑ k ∈ Finset.range (Fintype.card I), ((k + 1).factorial : K)⁻¹ •
      ∑ u : Fin (k + 1) → I, f k u • ιMulti K (k + 1) (b ∘ u))
    {k : ℕ} (S : Set.powersetCard I (k + 1)) :
    b.ExteriorAlgebra.repr F S = f k ⇑(ofFinEmbEquiv.symm S) := by
  subst hF
  rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single k]
  · rw [map_smul, Finsupp.smul_apply, basis_repr_sum_smul_ιMulti_comp b (f k) (hf k) S,
      smul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))]
  · intro j _ hj
    exact basis_repr_eq_zero_of_mem_exteriorPower b (Submodule.smul_mem _ _ (Submodule.sum_mem _
      fun u _ ↦ Submodule.smul_mem _ _ (ιMulti_range K (j + 1) (Set.mem_range_self _))))
      (by rw [Set.powersetCard.card_eq]; omega)
  · intro hk
    have hcard := Finset.card_le_univ (S : Finset I)
    rw [Set.powersetCard.card_eq] at hcard
    exact absurd (Finset.mem_range.2 (by omega)) hk

/-- **The tree sum norm through the kernels**: if
`F = ∑_{k < |I|} ((k + 1)!)⁻¹ ∑_u f_k(u) ι(b u₀) ⋯ ι(b u_k)` with every `f_k` antisymmetric, then
for a weight `W` of the image of a tuple, writing `p = k + 1` for the degree,
`∑_p h^p/(p - 1)! ∑_u ‖f_{p-1}(u)‖ W(u₀, …, u_{p-1}) = ∑_S |S| h^{|S|} ‖F_S‖ W(S)`. -/
theorem sum_kernel_eq_treeSumNorm (b : Module.Basis I K M)
    (f : ∀ k : ℕ, (Fin (k + 1) → I) → K)
    (hf : ∀ k (σ : Equiv.Perm (Fin (k + 1))) (u : Fin (k + 1) → I),
      f k (u ∘ σ) = Equiv.Perm.sign σ • f k u)
    {F : ExteriorAlgebra K M}
    (hF : F = ∑ k ∈ Finset.range (Fintype.card I), ((k + 1).factorial : K)⁻¹ •
      ∑ u : Fin (k + 1) → I, f k u • ιMulti K (k + 1) (b ∘ u))
    (h : ℝ) (W : Finset I → ℝ) :
    ∑ k ∈ Finset.range (Fintype.card I), h ^ (k + 1) / k.factorial *
        ∑ u : Fin (k + 1) → I, ‖f k u‖ * W (Finset.univ.image u) = treeSumNorm b h W F := by
  have hdeg : ∀ k ∈ Finset.range (Fintype.card I), h ^ (k + 1) / k.factorial *
      ∑ u : Fin (k + 1) → I, ‖f k u‖ * W (Finset.univ.image u) =
      ∑ s ∈ Finset.univ.filter (fun s : Finset I ↦ s.card = k + 1),
        ‖b.ExteriorAlgebra.repr F s‖ * ((s.card : ℝ) * h ^ s.card * W s) := by
    intro k _
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    have hc : h ^ (k + 1) / k.factorial * ((k + 1).factorial : ℝ) =
        ((k + 1 : ℕ) : ℝ) * h ^ (k + 1) := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_left_comm, div_mul_cancel₀ _ hk0]
    rw [Set.powersetCard.sum_norm_mul_image_eq (f k) (hf k) W,
      ← Set.powersetCard.sum_eq_sum_filter_card, ← mul_assoc, hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [basis_repr_sum_kernel b f hf hF S, Set.powersetCard.card_eq]
    ring
  rw [Finset.sum_congr rfl hdeg]
  simp only [treeSumNorm, setWeightedCoeffNorm]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.range (Fintype.card I + 1)) (g := Finset.card)
    fun s _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ s)),
    Finset.sum_range_succ']
  have h0 : ∑ s ∈ Finset.univ.filter (fun s : Finset I ↦ s.card = 0),
      ‖b.ExteriorAlgebra.repr F s‖ * ((s.card : ℝ) * h ^ s.card * W s) = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by
      rw [(Finset.mem_filter.1 hs).2]
      simp
  rw [h0, add_zero]

/-- **The tree root norm through the kernels**: if
`F = ∑_{k < |I|} ((k + 1)!)⁻¹ ∑_u f_k(u) ι(b u₀) ⋯ ι(b u_k)` with every `f_k` antisymmetric, then
for a weight `W` of the image of a tuple, writing `p = k + 1` for the degree,
`∑_p h^p/(p - 1)! sup_a ∑_{u, u₀ = a} ‖f_{p-1}(u)‖ W(u₀, …, u_{p-1})
= ∑_p h^p sup_a ∑_{|S| = p, a ∈ S} ‖F_S‖ W(S)`, the supremum taken at each degree. -/
theorem sum_kernel_iSup_eq_treeRootNorm (b : Module.Basis I K M)
    (f : ∀ k : ℕ, (Fin (k + 1) → I) → K)
    (hf : ∀ k (σ : Equiv.Perm (Fin (k + 1))) (u : Fin (k + 1) → I),
      f k (u ∘ σ) = Equiv.Perm.sign σ • f k u)
    {F : ExteriorAlgebra K M}
    (hF : F = ∑ k ∈ Finset.range (Fintype.card I), ((k + 1).factorial : K)⁻¹ •
      ∑ u : Fin (k + 1) → I, f k u • ιMulti K (k + 1) (b ∘ u))
    (h : ℝ) (W : Finset I → ℝ) :
    ∑ k ∈ Finset.range (Fintype.card I), h ^ (k + 1) / k.factorial *
        ⨆ a : I, ∑ u ∈ Finset.univ.filter (fun u : Fin (k + 1) → I ↦ u 0 = a),
          ‖f k u‖ * W (Finset.univ.image u) = treeRootNorm b h W F := by
  have hdeg : ∀ k ∈ Finset.range (Fintype.card I), h ^ (k + 1) / k.factorial *
      ⨆ a : I, ∑ u ∈ Finset.univ.filter (fun u : Fin (k + 1) → I ↦ u 0 = a),
        ‖f k u‖ * W (Finset.univ.image u) =
      h ^ (k + 1) * ⨆ i : I,
        ∑ s ∈ Finset.univ.filter (fun s : Finset I ↦ s.card = k + 1 ∧ i ∈ s),
          ‖b.ExteriorAlgebra.repr F s‖ * W s := by
    intro k _
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    have hinner : ∀ i : I, ∑ u ∈ Finset.univ.filter (fun u : Fin (k + 1) → I ↦ u 0 = i),
        ‖f k u‖ * W (Finset.univ.image u) = k.factorial *
          ∑ s ∈ Finset.univ.filter (fun s : Finset I ↦ s.card = k + 1 ∧ i ∈ s),
            ‖b.ExteriorAlgebra.repr F s‖ * W s := by
      intro i
      rw [Set.powersetCard.sum_filter_norm_mul_image_eq (f k) (hf k) W i,
        ← Finset.filter_filter, Finset.sum_filter,
        Finset.sum_filter (s := Finset.univ.filter (fun s : Finset I ↦ s.card = k + 1)),
        ← Set.powersetCard.sum_eq_sum_filter_card]
      congr 1
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [basis_repr_sum_kernel b f hf hF S]
    simp_rw [hinner]
    rw [← Real.mul_iSup_of_nonneg (Nat.cast_nonneg _), ← mul_assoc, div_mul_cancel₀ _ hk0]
  rw [Finset.sum_congr rfl hdeg]
  simp only [treeRootNorm]
  rw [Finset.sum_range_succ']
  have h0 : ∀ i : I, ∑ s ∈ Finset.univ.filter (fun s : Finset I ↦ s.card = 0 ∧ i ∈ s),
      ‖b.ExteriorAlgebra.repr F s‖ * W s = 0 := by
    intro i
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    obtain ⟨hs0, his⟩ := (Finset.mem_filter.1 hs).2
    rw [Finset.card_eq_zero] at hs0
    subst hs0
    simp at his
  simp only [h0, Real.iSup_const_zero, mul_zero, add_zero]

end Kernel

end ExteriorAlgebra
