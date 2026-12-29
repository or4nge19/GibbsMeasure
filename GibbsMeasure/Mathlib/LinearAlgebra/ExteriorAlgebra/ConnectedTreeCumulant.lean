/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeCopies
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeExp
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GeneratorSupport
public import GibbsMeasure.Mathlib.Order.Partition.PartitionSumSubset
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Forest.TreeVanishing

/-!
# The connected tree functionals are the cumulants of the Gaussian moments

The Gaussian expectation of an element `x` of the subalgebra of the modes `M` reads the
covariance only on `M × M` (`diagonalGaussianMoment_one_map_pairMap_eq_of_mem_modeSubalgebra`).
For the replicated Gaussian this has two consequences: the block term of a block containing a
replica that carries no factor vanishes (`replicaTreeSum_eq_zero_of_mem_modeSubalgebra`), and the
connected tree expansion holds for every sub-family of the replicas
(`replicaExpectation_prod_eq_sum_finpartition_prod_replicaTreeSum`). By the uniqueness of the
cumulant transform of the partition lattice, the block term is the cumulant (the connected part)
of the moments of the sub-families (`replicaTreeSum_eq_cumulant`).

For `n` copies of the generators with the covariance `G` between any two copies:

* `connectedTree_eq_cumulant`: for even `F_1, …, F_n`, `T_n(F_1, …, F_n)` is the joint cumulant
  of the Gaussian moments `t ↦ ⟨∏_{i ∈ t} F_i⟩_G`, the factors in their order;
* `replicaExpectation_pow_eq_partitionSum` (**the moment identity**): for even `V`,
  `⟨Vⁿ⟩_G = ∑_π ∏_{B ∈ π} T_{#B}(V, …, V)`, the sum over the partitions of `{0, …, n - 1}`;
* `replicaTreeSum_prod_copies_eq_connectedTree`: the block term of the copies of `V` on a block
  `B` of replicas is `T_{#B}(V, …, V)`; it depends on `B` only through its size;
* `replicaExpectation_exp_eq_exp_tsum_connectedTree_of_mem_even`: the exponential formula with
  the moment identity proved, the tree bound being its only hypothesis besides evenness.

Here `⟨·⟩_G` is the replicated expectation with one replica and weight `1`, the normalised
Gaussian of covariance `G` (no invertibility).

## References

* D. C. Brydges and T. Kennedy, *Mayer expansions and the Hamilton–Jacobi equation*,
  J. Stat. Phys. 48 (1987).
* A. Abdesselam and V. Rivasseau, *Trees, forests and jungles: a botanical garden for cluster
  expansions*, arXiv:hep-th/9409094 (1994).

## Searches

The comparison statements on `diagonalGaussianMoment` in this directory concern products
(`diagonalGaussianMoment_mul`, the factorization over disjoint modes) and substitutions with the
same kernel (`diagonalGaussianMoment_one_map_pairMap_eq_of_transpose_mul_eq`); the only locality
statement, `map_pairMap_eqOn_modeSubalgebra`, compares the substitutions on the rows of `M`, not
the Gaussian on `M × M`. No declaration expands a sub-family or identifies a block term with a
cumulant (search for `cumulant` in this directory and in `Forest/`, and for
`replicaTreeSum`, `connectedTree`).
-/

@[expose] public section

open Finset MeasureTheory SimpleGraph Module
open scoped ContDiff Matrix

namespace ExteriorAlgebra

open WeightedEven

section Local

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- **A diagonal substitution that is the identity on the modes `M` fixes their subalgebra.** -/
theorem map_pairMap_diagonal_of_mem_modeSubalgebra {M : Finset κ} {d : κ → ℂ}
    (hd : ∀ a ∈ M, d a = 1) {x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ modeSubalgebra M) :
    map (pairMap (Matrix.diagonal d) (Matrix.diagonal d)) x = x := by
  refine AlgHom.adjoin_le_equalizer (map (pairMap (Matrix.diagonal d) (Matrix.diagonal d)))
    (AlgHom.id ℂ _) ?_ hx
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨⟨t, c⟩, rfl⟩ := toLex.surjective q
  have ht : t ∈ M := mem_pairSupp.1 hq
  simp only [map_apply_ι, AlgHom.id_apply]
  congr 1
  obtain rfl | rfl : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  · rw [pairMap_single_zero, Finset.sum_eq_single t
      (fun k _ hk ↦ by rw [Matrix.diagonal_apply_ne _ hk, zero_smul]) (by simp),
      Matrix.diagonal_apply_eq, hd t ht, one_smul]
  · rw [pairMap_single_one, Finset.sum_eq_single t
      (fun k _ hk ↦ by rw [Matrix.diagonal_apply_ne _ hk, zero_smul]) (by simp),
      Matrix.diagonal_apply_eq, hd t ht, one_smul]

/-- **The Gaussian of a local element reads the covariance on its modes only**: for `x` in the
subalgebra of the modes `M`, the identity Gaussian of `x` after `ψ ↦ C ψ` depends only on the
entries `C a b`, `a, b ∈ M`. The projection on `M` fixes `x`, and the kernel of the composed
substitution is `D C D`, `D` the indicator of `M` (Wick's theorem, no invertibility). -/
theorem diagonalGaussianMoment_one_map_pairMap_eq_of_mem_modeSubalgebra {M : Finset κ}
    {C C' : Matrix κ κ ℂ} (hC : ∀ a ∈ M, ∀ b ∈ M, C a b = C' a b)
    {x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)} (hx : x ∈ modeSubalgebra M) :
    diagonalGaussianMoment (1 : κ → ℂˣ) (map (pairMap Cᵀ 1) x) =
      diagonalGaussianMoment (1 : κ → ℂˣ) (map (pairMap C'ᵀ 1) x) := by
  have hfix := map_pairMap_diagonal_of_mem_modeSubalgebra
    (d := fun a ↦ if a ∈ M then (1 : ℂ) else 0) (fun a ha ↦ by simp [ha]) hx
  rw [← hfix, ← AlgHom.comp_apply, map_comp_map, pairMap_comp_pairMap, ← AlgHom.comp_apply,
    map_comp_map, pairMap_comp_pairMap]
  refine diagonalGaussianMoment_one_map_pairMap_eq_of_transpose_mul_eq _ _ _ _ ?_ x
  ext a b
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.one_mul,
    Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases ha : a ∈ M
  · by_cases hb : b ∈ M
    · rw [hC a ha b hb]
    · simp [hb]
  · simp [ha]

end Local

section Block

variable {κ V : Type*} [Fintype κ] [LinearOrder κ] [DecidableEq V]

/-- **The replicated expectation of a local element reads the weights of its replicas only**: for
`x` in the subalgebra of the modes of the replicas `Y`, `⟨x⟩_{C(ζ)}` depends only on the weights
`ζ` of the pairs inside `Y`. -/
theorem replicaExpectation_congr_of_mem_modeSubalgebra (r : κ → V) (G : Matrix κ κ ℂ)
    {Y : Finset V} {x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ modeSubalgebra (modesOf r Y)) {ζ ζ' : Sym2 V → ℂ}
    (h : ∀ p ∈ Y.sym2, ζ p = ζ' p) :
    replicaExpectation r G x ζ = replicaExpectation r G x ζ' := by
  rw [replicaExpectation, replicaExpectation]
  refine diagonalGaussianMoment_one_map_pairMap_eq_of_mem_modeSubalgebra
    (fun a ha b hb ↦ ?_) hx
  rw [replicaCovariance_apply, replicaCovariance_apply,
    h _ (Finset.mk_mem_sym2_iff.2 ⟨mem_modesOf.1 ha, mem_modesOf.1 hb⟩)]

variable [Fintype V]

/-- **The block term of a block with a replica that carries no factor vanishes**: if `x` lies in
the subalgebra of the modes of the replicas `Y` and the block `B` of at least two replicas
contains a replica `w ∉ Y`, then `replicaTreeSum r G x e B = 0`. -/
theorem replicaTreeSum_eq_zero_of_mem_modeSubalgebra (r : κ → V) (G : Matrix κ κ ℂ)
    {Y : Finset V} {x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ modeSubalgebra (modesOf r Y)) (e : ∀ σ : Finset (Sym2 V), Fin #σ ≃ σ)
    {B : Finset V} {w : V} (hwB : w ∈ B) (hwY : w ∉ Y) (hB : 1 < #B) :
    replicaTreeSum r G x e B = 0 := by
  have hres : ContDiff ℝ ∞ fun s : Sym2 V → ℝ ↦
      fun p ↦ if p ∈ B.sym2 then (s p : ℂ) else 0 :=
    contDiff_pi.2 fun p ↦ by
      by_cases hp : p ∈ B.sym2
      · simp only [hp, ↓reduceIte]
        exact Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℝ) p)
      · simp only [hp, ↓reduceIte]
        exact contDiff_const
  unfold replicaTreeSum
  refine sum_treesOn_setIntegral_iteratedFDeriv_eq_zero (contDiff_replicaExpectation hres r G x)
    (w := w) (fun s s' hss' ↦ ?_) hwB hB e
  refine replicaExpectation_congr_of_mem_modeSubalgebra r G hx fun p hp ↦ ?_
  have hwp : w ∉ p := fun h ↦ hwY (Finset.mem_sym2_iff.1 hp w h)
  simp only [hss' p hwp]

/-- **The connected tree expansion of a sub-family**: for even factors `a v` local to the
replicas `v` and a nonempty set `t` of replicas,
`⟨∏_{v ∈ t} a v⟩_{C(1)} = ∑_π ∏_{B ∈ π} replicaTreeSum r G (∏_{v ∈ B} a v) e B`, the sum over
the partitions `π` of `t`. The expansion of all replicas with the factor `1` outside `t` has
vanishing block terms on the blocks of at least two replicas not inside `t`, and the term `1` on
the singletons outside `t`. -/
theorem replicaExpectation_prod_eq_sum_finpartition_prod_replicaTreeSum (r : κ → V)
    (G : Matrix κ κ ℂ) (a : V → CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)))
    (ha : ∀ v, (a v : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) ∈ modeSubalgebra (modesOf r {v}))
    (e : ∀ σ : Finset (Sym2 V), Fin #σ ≃ σ) {t : Finset V} (ht : t.Nonempty) :
    replicaExpectation r G (↑(∏ v ∈ t, a v)) 1 = ∑ π : Finpartition t,
      ∏ B ∈ π.parts, replicaTreeSum r G (↑(∏ v ∈ B, a v)) e B := by
  obtain ⟨a', ha'⟩ : ∃ a' : V → CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)),
      ∀ v, a' v = if v ∈ t then a v else 1 := ⟨_, fun _ ↦ rfl⟩
  have hprod : ∀ B : Finset V, ∏ v ∈ B, a' v = ∏ v ∈ B ∩ t, a v := fun B ↦ by
    rw [Finset.prod_congr rfl fun v _ ↦ ha' v, Finset.prod_ite_mem]
  have hloc : ∀ v, (a' v : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) ∈
      modeSubalgebra (modesOf r {v}) := fun v ↦ by
    rw [ha' v]
    split_ifs
    · exact ha v
    · rw [OneMemClass.coe_one]
      exact Subalgebra.one_mem _
  have hexp := replicaExpectation_eq_sum_finpartition_prod_replicaTreeSum r G a' hloc e
  rw [hprod univ, Finset.univ_inter] at hexp
  rw [hexp]
  refine (Finpartition.sum_prod_parts_eq_of_subset (Finset.subset_univ t) ht
    (κ := fun B ↦ replicaTreeSum r G (↑(∏ v ∈ B, a' v)) e B) (fun C _ hCt hC ↦ ?_)
    (fun w _ hwt ↦ ?_)).trans
    (Finset.sum_congr rfl fun π _ ↦ Finset.prod_congr rfl fun B hB ↦ ?_)
  · obtain ⟨w, hwC, hwt⟩ := Finset.not_subset.1 hCt
    refine replicaTreeSum_eq_zero_of_mem_modeSubalgebra r G (Y := C ∩ t) ?_ e hwC
      (fun h ↦ hwt (Finset.mem_inter.1 h).2) hC
    rw [hprod C]
    exact coe_prod_even_mem (C ∩ t) fun v hv ↦
      modeSubalgebra_mono (modesOf_mono r (Finset.singleton_subset_iff.2 hv)) (ha v)
  · simp only [Finset.prod_singleton, ha' w, hwt, ↓reduceIte, OneMemClass.coe_one]
    rw [replicaTreeSum_singleton, replicaExpectation_one]
  · simp only [hprod B, Finset.inter_eq_left.2 (π.subset hB)]

/-- **The block term is the cumulant of the moments**: for even factors `a v` local to the
replicas `v` and a nonempty block `B`, `replicaTreeSum r G (∏_{v ∈ B} a v) e B` is the cumulant
transform at `B` of the moments `t ↦ ⟨∏_{v ∈ t} a v⟩_{C(1)}` (the connected part). -/
theorem replicaTreeSum_eq_cumulant (r : κ → V) (G : Matrix κ κ ℂ)
    (a : V → CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)))
    (ha : ∀ v, (a v : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) ∈ modeSubalgebra (modesOf r {v}))
    (e : ∀ σ : Finset (Sym2 V), Fin #σ ≃ σ) {B : Finset V} (hB : B.Nonempty) :
    replicaTreeSum r G (↑(∏ v ∈ B, a v)) e B =
      Finpartition.cumulant (fun t ↦ replicaExpectation r G (↑(∏ v ∈ t, a v)) 1) B :=
  Finpartition.cumulant_eq_of_forall_eq_sum_prod
    (κ := fun C ↦ replicaTreeSum r G (↑(∏ v ∈ C, a v)) e C) hB fun _ _ ht ↦
      replicaExpectation_prod_eq_sum_finpartition_prod_replicaTreeSum r G a ha e ht

end Block

section Even

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- For an even `V`, the ordered product of `V` at the indices in `t` and `1` elsewhere is
`V ^ #t`. -/
theorem list_prod_ofFn_ite_eq_pow {V : ExteriorAlgebra ℂ M}
    (hV : V ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ M)) {n : ℕ} (t : Finset (Fin n)) :
    (List.ofFn fun i ↦ if i ∈ t then V else 1).prod = V ^ #t := by
  calc (List.ofFn fun i ↦ if i ∈ t then V else 1).prod
      = (List.ofFn fun i ↦ ((if i ∈ t then ⟨V, hV⟩ else 1 :
          CliffordAlgebra.even (0 : QuadraticForm ℂ M)) : ExteriorAlgebra ℂ M)).prod := by
        refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
        by_cases hi : i ∈ t <;> simp [hi]
    _ = V ^ #t := by
        rw [← coe_prod_univ_eq_prod_ofFn, Fintype.prod_ite_mem, Finset.prod_const,
          Subalgebra.coe_pow]

end Even

section Copies

variable {X : Type*} [Fintype X] [LinearOrder X]

omit [Fintype X] [LinearOrder X] in
/-- **Sub-products of copies**: for even elements `a i` that are the copies `F_i(Ψ^{(i)})`, the
product over `i ∈ t` is the ordered product of the copies of `F_i` for `i ∈ t` and of `1`
elsewhere. -/
theorem coe_prod_copies_eq_list_prod {n : ℕ} (F : Fin n → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ))
    (a : Fin n → CliffordAlgebra.even (0 : QuadraticForm ℂ ((Fin n ×ₗ X) ×ₗ Fin 2 → ℂ)))
    (ha : ∀ i, (a i : ExteriorAlgebra ℂ ((Fin n ×ₗ X) ×ₗ Fin 2 → ℂ)) =
      map (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X))) (F i))
    (t : Finset (Fin n)) :
    ((∏ i ∈ t, a i : CliffordAlgebra.even _) : ExteriorAlgebra ℂ ((Fin n ×ₗ X) ×ₗ Fin 2 → ℂ)) =
      (List.ofFn fun i ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X))) (if i ∈ t then F i else 1)).prod := by
  rw [← Fintype.prod_ite_mem t a, coe_prod_univ_eq_prod_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
  by_cases hi : i ∈ t
  · simp only [hi, ↓reduceIte, ha i]
  · simp only [hi, ↓reduceIte, OneMemClass.coe_one, map_one]

/-- **The moments of the sub-families of copies**: with all weights `1`, the replicated
expectation of the product of the copies `F_i(Ψ^{(i)})`, `i ∈ t`, is the Gaussian expectation of
the ordered product of the `F_i` for `i ∈ t`. -/
theorem replicaExpectation_prod_copies (G : Matrix X X ℂ) {n : ℕ}
    (F : Fin n → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ))
    (a : Fin n → CliffordAlgebra.even (0 : QuadraticForm ℂ ((Fin n ×ₗ X) ×ₗ Fin 2 → ℂ)))
    (ha : ∀ i, (a i : ExteriorAlgebra ℂ ((Fin n ×ₗ X) ×ₗ Fin 2 → ℂ)) =
      map (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X))) (F i))
    (t : Finset (Fin n)) :
    replicaExpectation (fun b : Fin n ×ₗ X ↦ (ofLex b).1)
        (Matrix.of fun b b' : Fin n ×ₗ X ↦ G (ofLex b).2 (ofLex b').2) (↑(∏ i ∈ t, a i)) 1 =
      replicaExpectation (fun _ : X ↦ ()) G
        (List.ofFn fun i ↦ if i ∈ t then F i else 1).prod 1 := by
  rw [coe_prod_copies_eq_list_prod F a ha t]
  exact replicaExpectation_list_prod_copies G fun i ↦ if i ∈ t then F i else 1

/-- **The connected tree functional is the joint cumulant of the Gaussian moments**: for `n ≥ 1`
and even `F_1, …, F_n`, `T_n(F_1, …, F_n)` is the cumulant transform at `{0, …, n - 1}` of
`t ↦ ⟨∏_{i ∈ t} F_i⟩_G`, the product in the order of the indices. -/
theorem connectedTree_eq_cumulant (G : Matrix X X ℂ) {n : ℕ} (hn : 0 < n)
    (e : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ) (F : Fin n → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ))
    (hF : ∀ i, F i ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (X ×ₗ Fin 2 → ℂ))) :
    connectedTree G e F = Finpartition.cumulant (fun t : Finset (Fin n) ↦
      replicaExpectation (fun _ : X ↦ ()) G (List.ofFn fun i ↦ if i ∈ t then F i else 1).prod 1)
      univ := by
  obtain ⟨a, ha⟩ : ∃ a : Fin n → CliffordAlgebra.even
      (0 : QuadraticForm ℂ ((Fin n ×ₗ X) ×ₗ Fin 2 → ℂ)),
      ∀ i, (a i : ExteriorAlgebra ℂ ((Fin n ×ₗ X) ×ₗ Fin 2 → ℂ)) =
        map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X))) (F i) :=
    ⟨fun i ↦ ⟨map (Function.ExtendByZero.linearMap ℂ ℂ
      (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X))) (F i), map_mem_even _ (hF i)⟩,
      fun _ ↦ rfl⟩
  have hloc : ∀ i, (a i : ExteriorAlgebra ℂ ((Fin n ×ₗ X) ×ₗ Fin 2 → ℂ)) ∈
      modeSubalgebra (modesOf (fun b : Fin n ×ₗ X ↦ (ofLex b).1) {i}) := fun i ↦ by
    rw [ha i]
    exact map_extendByZero_copy_mem_modeSubalgebra i (F i)
  have hall : (List.ofFn fun i ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
      (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X))) (F i)).prod =
      ((∏ i ∈ univ, a i : CliffordAlgebra.even _) :
        ExteriorAlgebra ℂ ((Fin n ×ₗ X) ×ₗ Fin 2 → ℂ)) := by
    rw [coe_prod_copies_eq_list_prod F a ha univ]
    simp only [mem_univ, ↓reduceIte]
  rw [connectedTree, hall, replicaTreeSum_eq_cumulant _ _ a hloc e (B := univ)
    ⟨⟨0, hn⟩, mem_univ _⟩]
  exact Finpartition.cumulant_congr fun t _ ↦ replicaExpectation_prod_copies G F a ha t

/-- **The moment identity**: for even `V`,
`⟨Vⁿ⟩_G = ∑_π ∏_{B ∈ π} T_{#B}(V, …, V)`, the partition sum over the partitions of
`{0, …, n - 1}` of the block weights `m ↦ T_m(V, …, V)`, where `⟨·⟩_G` is the replicated
expectation with one replica and weight `1`. By strong induction on `n`: the moments are the
partition sums of their cumulants, the cumulant at the full block is `T_n` and the cumulants at
the proper blocks are given by the induction hypothesis. -/
theorem replicaExpectation_pow_eq_partitionSum (G : Matrix X X ℂ)
    (e : ∀ n : ℕ, ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ) {V : ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)}
    (hV : V ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (X ×ₗ Fin 2 → ℂ))) (n : ℕ) :
    replicaExpectation (fun _ : X ↦ ()) G (V ^ n) 1 =
      Finpartition.partitionSum (fun m ↦ connectedTree G (e m) fun _ ↦ V) (range n) := by
  rw [Finpartition.partitionSum_range]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, replicaExpectation_one, Finpartition.completeBell_zero]
    have hcum : connectedTree G (e n) (fun _ ↦ V) = Finpartition.cumulant
        (fun t : Finset (Fin n) ↦ replicaExpectation (fun _ : X ↦ ()) G (V ^ #t) 1) univ := by
      rw [connectedTree_eq_cumulant G hn (e n) (fun _ ↦ V) fun _ ↦ hV]
      exact Finpartition.cumulant_congr fun t _ ↦ by
        simp only [list_prod_ofFn_ite_eq_pow hV t]
    have hsum := Finpartition.sum_prod_cumulant
      (fun t : Finset (Fin n) ↦ replicaExpectation (fun _ : X ↦ ()) G (V ^ #t) 1)
      (⟨⟨0, hn⟩, mem_univ _⟩ : (univ : Finset (Fin n)).Nonempty)
    simp only [card_univ, Fintype.card_fin] at hsum
    have hbell : Finpartition.completeBell (fun m ↦ connectedTree G (e m) fun _ ↦ V) n =
        Finpartition.partitionSum (fun m ↦ connectedTree G (e m) fun _ ↦ V)
          (univ : Finset (Fin n)) := by
      rw [Finpartition.partitionSum_eq_completeBell, card_univ, Fintype.card_fin]
    rw [hbell, ← hsum, Finpartition.partitionSum]
    refine sum_congr rfl fun P _ ↦ prod_congr rfl fun B hB ↦ ?_
    by_cases hBu : B = univ
    · rw [hBu, card_univ, Fintype.card_fin, ← hcum]
    · have hlt : #B < n := by
        have h := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨subset_univ B, hBu⟩)
        rwa [card_univ, Fintype.card_fin] at h
      refine (Finpartition.cumulant_eq_of_forall_eq_sum_prod
        (m := fun t : Finset (Fin n) ↦ replicaExpectation (fun _ : X ↦ ()) G (V ^ #t) 1)
        (κ := fun C ↦ connectedTree G (e #C) fun _ ↦ V) (P.nonempty_of_mem_parts hB)
        fun t htB _ ↦ ?_).symm
      rw [ih #t ((card_le_card htB).trans_lt hlt), ← Finpartition.partitionSum_eq_completeBell]
      rfl

/-- **The block term depends only on the size of the block**: for even `V`, the block term on a
nonempty block `B` of `n` replicas of the copies of `V` is `T_{#B}(V, …, V)`, with any
enumerations of the edge sets on either side. -/
theorem replicaTreeSum_prod_copies_eq_connectedTree (G : Matrix X X ℂ) {n : ℕ}
    (e' : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
    (e : ∀ m : ℕ, ∀ σ : Finset (Sym2 (Fin m)), Fin #σ ≃ σ) {V : ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)}
    (hV : V ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (X ×ₗ Fin 2 → ℂ)))
    (a : Fin n → CliffordAlgebra.even (0 : QuadraticForm ℂ ((Fin n ×ₗ X) ×ₗ Fin 2 → ℂ)))
    (ha : ∀ i, (a i : ExteriorAlgebra ℂ ((Fin n ×ₗ X) ×ₗ Fin 2 → ℂ)) =
      map (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X))) V)
    {B : Finset (Fin n)} (hB : B.Nonempty) :
    replicaTreeSum (fun b : Fin n ×ₗ X ↦ (ofLex b).1)
        (Matrix.of fun b b' : Fin n ×ₗ X ↦ G (ofLex b).2 (ofLex b').2) (↑(∏ i ∈ B, a i)) e' B =
      connectedTree G (e #B) fun _ ↦ V := by
  have hloc : ∀ i, (a i : ExteriorAlgebra ℂ ((Fin n ×ₗ X) ×ₗ Fin 2 → ℂ)) ∈
      modeSubalgebra (modesOf (fun b : Fin n ×ₗ X ↦ (ofLex b).1) {i}) := fun i ↦ by
    rw [ha i]
    exact map_extendByZero_copy_mem_modeSubalgebra i V
  rw [replicaTreeSum_eq_cumulant _ _ a hloc e' hB]
  refine (Finpartition.cumulant_eq_of_forall_eq_sum_prod
    (m := fun t ↦ replicaExpectation (fun b : Fin n ×ₗ X ↦ (ofLex b).1)
      (Matrix.of fun b b' : Fin n ×ₗ X ↦ G (ofLex b).2 (ofLex b').2) (↑(∏ i ∈ t, a i)) 1)
    (κ := fun C ↦ connectedTree G (e #C) fun _ ↦ V) hB fun t _ _ ↦ ?_).symm
  rw [replicaExpectation_prod_copies G (fun _ ↦ V) a ha t, list_prod_ofFn_ite_eq_pow hV t,
    replicaExpectation_pow_eq_partitionSum G e hV, Finpartition.partitionSum_range,
    ← Finpartition.partitionSum_eq_completeBell _ t]
  rfl

open Nat in
/-- A reduction: the tree bound `hT` is a hypothesis and is not proved here. `V` is one even
nilpotent element (no parameter, no analyticity in a parameter); the expectation is the
replicated expectation with one replica and weight `1`.
**The exponential formula for the connected tree functionals with the moment identity proved**:
if `‖T_n(V, …, V)‖ ≤ K (n - 2)! a^{n-1}` for `n ≥ 2` with `0 ≤ a < 1`, then
`∫ dμ_G e^V = exp (∑_{n ≥ 1} T_n(V, …, V) / n!)`. -/
theorem replicaExpectation_exp_eq_exp_tsum_connectedTree_of_mem_even (G : Matrix X X ℂ)
    (e : ∀ n : ℕ, ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
    {V : ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)} (hV : IsNilpotent V)
    (hVe : V ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (X ×ₗ Fin 2 → ℂ)))
    {K a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1)
    (hT : ∀ n, 2 ≤ n → ‖connectedTree G (e n) (fun _ ↦ V)‖ ≤ K * (n - 2)! * a ^ (n - 1)) :
    replicaExpectation (fun _ : X ↦ ()) G (IsNilpotent.exp V) 1 =
      Complex.exp (∑' n, connectedTree G (e (n + 1)) (fun _ ↦ V) / (n + 1)!) :=
  replicaExpectation_exp_eq_exp_tsum_connectedTree G e hV
    (replicaExpectation_pow_eq_partitionSum G e hVe) ha0 ha hT

end Copies

end ExteriorAlgebra
