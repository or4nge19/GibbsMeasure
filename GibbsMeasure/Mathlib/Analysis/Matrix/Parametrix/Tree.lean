/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix

/-!
# Tree walks and decorated walk products

`YM3/YM3_main.tex` @5d883a6 (YM3), `prop:local-multiplier-trees` (L30659–30860) and its proof
(L30860–31277). The inverse of a system at a perturbed multiplier is expanded in the resolvent
series of the parametrix walk expansion (`Parametrix.walkProd`); expanding the multiplier in its
own walks gives products along **decorated labels**, and each such product is grouped by a
**tree walk** of cells. This file owns the combinatorial objects; the cells, the overlap relation
and the factors are arguments.

* `Parametrix.TreeWalk α`: a tree walk `ω = (X₀, …, X_m; p)` (L30676–30683) — the cells and the
  parents `p(1), …, p(m)`; its conditions (`p(i) < i`, `X_i° ∩ X_{p(i)}° ≠ ∅`, the depth-first
  order `p(i + 1) ∈ {i, p(i), p²(i), …, 0}`) are `TreeWalk.IsTreeWalk`, its carrier
  `[ω] = ⋃ᵢ Xᵢ^♮` is `TreeWalk.carrier`.
* `Parametrix.DecoratedLabel κ`: `Ξ = (ϖ⁰, ϖ'₁, ϖ¹, …, ϖ'ₙ, ϖⁿ)` with `|ϖ'_l| ≥ 1` (L31161–31163),
  chains of pieces in the shape of the walks of `Parametrix.walkProd`.
* `DecoratedLabel.prod`: `𝔼_Ξ = E_{ϖ⁰} V_{ϖ'₁} E_{ϖ¹} ⋯ V_{ϖ'ₙ} E_{ϖⁿ}` (L31164–31168) for chain
  factors `E` (the source's `E_ϖ = h̃_{κ₀} E_{κ₀} θ_{κ₀} R_{κ₁} ⋯ R_{κ_m}`, L30930–30934, is
  `walkProd`) and vertex factors `V` (`ι 𝕎[𝗃_{ϖ'}]`).
* `DecoratedLabel.treeWalk X X₂ Ξ`: the tree walk `ω(Ξ)` (L31169–31180): the `X^{(2)}`-cells of
  the trunk in order, then the branches `ϖ'ₙ, …, ϖ'₁`, each in reverse order, with their
  `X`-cells; consecutive trunk cells and consecutive branch cells are parent-linked, the first
  cell of branch `l` has the last trunk cell of `ϖ^{l-1}` as parent.
* `DecoratedLabel.treeSum`: the tree terms `O_ω = ∑_{Ξ : ω(Ξ) = ω} F(Ξ)` (L32513–32516,
  eq:dec-direct-projected-tree) as the native `tsum`; absolute convergence is the source's theorem.

Proved: `length_treeWalk`, the source's `|ω(Ξ)| = ∑ m_l + ∑ m'_l + 2n` (L31233); the one-cell walk
is a tree walk (`TreeWalk.isTreeWalk_single`); a label without vertices has product `E_{ϖ⁰}`
(`DecoratedLabel.prod_of_vertices_eq_zero`); the finite expansion
`∑ 𝔼_Ξ = (∑ E) ((∑ V) (∑ E))ⁿ` over the labels with `n` vertices (`DecoratedLabel.sum_prod_mk`).

Not proved here (YM3 Lane B, Divergences row YM3-STEP-PROGRAMME [LOCAL-TREES]): that `ω(Ξ)` is a
tree walk whenever `𝔼_Ξ ≠ 0` (L31187–31201, geometric), the counts (`n_w^m` tree walks,
`4^m` depth-first parent maps, `2^m (27N)^{m+1}` labels per tree, L30738–30752, L31254–31261),
and the absolute convergence that turns `sum_prod_mk` into the resummation of the resolvent series
(L31270–31276).

The fibre sum `treeSum` is `Parametrix.polymerPart` for a tree-valued support; `polymerPart` takes
`Finset`-valued supports with decidable equality.
-/

@[expose] public section

open Finset

namespace Parametrix

/-! ### Tree walks -/

/-- **A tree walk** `ω = (X₀, …, X_m; p)` (YM3 L30676–30683) of cells in `α`: its length `m`, its
cells `X₀, …, X_m` and its parents, `parent i = p(i + 1)`. The source's conditions are
`TreeWalk.IsTreeWalk`. -/
structure TreeWalk (α : Type*) where
  /-- The length `m` of the walk. -/
  length : ℕ
  /-- The cells `X₀, …, X_m`. -/
  cell : Fin (length + 1) → α
  /-- The parents: `parent i = p(i + 1)`. -/
  parent : Fin length → ℕ

namespace TreeWalk

variable {α β : Type*}

/-- The parent map `p` on `ℕ`: `p(i)` for `1 ≤ i ≤ m`, and `0` otherwise. -/
def parentFn (ω : TreeWalk α) (i : ℕ) : ℕ :=
  if h : 0 < i ∧ i ≤ ω.length then ω.parent ⟨i - 1, by omega⟩ else 0

/-- **The tree-walk conditions** (YM3 L30679–30682) for the overlap relation `R` of cells (`R X Y`:
the interiors `X°` and `Y°` meet): `p(i) < i`, `X_i° ∩ X_{p(i)}° ≠ ∅`, and the depth-first order
`p(i + 1) ∈ {i, p(i), p²(i), …, 0}`. -/
def IsTreeWalk (R : α → α → Prop) (ω : TreeWalk α) : Prop :=
  ∀ i : Fin ω.length, ∃ h : ω.parent i < (i : ℕ) + 1,
    R (ω.cell i.succ) (ω.cell ⟨ω.parent i, by have := i.isLt; omega⟩) ∧
      (ω.parent i = 0 ∨ ∃ k, ω.parentFn^[k] (i : ℕ) = ω.parent i)

/-- **The carrier** `[ω] = ⋃ᵢ C(Xᵢ)` (YM3 L30683, with `C X = X^♮`; L32379–32381 with the hull). -/
def carrier (C : α → Set β) (ω : TreeWalk α) : Set β :=
  ⋃ i, C (ω.cell i)

/-- The walk of one cell. -/
def single (X : α) : TreeWalk α :=
  ⟨0, fun _ ↦ X, Fin.elim0⟩

/-- **A one-cell walk is a tree walk** (witness of `IsTreeWalk`). -/
theorem isTreeWalk_single (R : α → α → Prop) (X : α) : (single X).IsTreeWalk R :=
  fun i ↦ i.elim0

theorem carrier_single (C : α → Set β) (X : α) : (single X).carrier C = C X := by
  simp only [carrier, single]
  exact Set.iUnion_const _

end TreeWalk

/-! ### Decorated labels -/

/-- **A decorated label** `Ξ = (ϖ⁰, ϖ'₁, ϖ¹, …, ϖ'ₙ, ϖⁿ)` (YM3 L31161–31163) of chains of pieces in
`κ`: `n` vertices, the trunk chains `ϖ⁰, …, ϖⁿ` and the branch chains `ϖ'₁, …, ϖ'ₙ`. A chain
`⟨m, ϖ⟩` is `(ϖ 0, …, ϖ m)`, of length `m`, as the walks of `walkProd`; a branch `⟨m, ϖ⟩` has the
`m + 2` pieces `ϖ 0, …, ϖ (m + 1)`, so `|ϖ'_l| = m + 1 ≥ 1`. -/
structure DecoratedLabel (κ : Type*) where
  /-- The number `n` of vertices. -/
  vertices : ℕ
  /-- The trunk chains `ϖ⁰, …, ϖⁿ`. -/
  trunk : Fin (vertices + 1) → (m : ℕ) × (Fin (m + 1) → κ)
  /-- The branch chains `ϖ'₁, …, ϖ'ₙ` (`branch l = ϖ'_{l+1}`), each of length at least one. -/
  branch : Fin vertices → (m : ℕ) × (Fin (m + 2) → κ)

namespace DecoratedLabel

variable {κ α 𝒜 : Type*}

/-- The branch `ϖ'_{l+1}` as a chain of length `|ϖ'_{l+1}| ≥ 1`. -/
def branchChain (Ξ : DecoratedLabel κ) (l : Fin Ξ.vertices) : (m : ℕ) × (Fin (m + 1) → κ) :=
  ⟨(Ξ.branch l).1 + 1, (Ξ.branch l).2⟩

/-- **The decorated product** `𝔼_Ξ = E_{ϖ⁰} V_{ϖ'₁} E_{ϖ¹} ⋯ V_{ϖ'ₙ} E_{ϖⁿ}` (YM3 L31164–31168),
for chain factors `E` (the source's `E_ϖ` is `walkProd`, L30930–30934) and vertex factors `V`
(the source's `ι 𝕎[𝗃_{ϖ'}]`). -/
def prod [Monoid 𝒜] (E V : ((m : ℕ) × (Fin (m + 1) → κ)) → 𝒜) (Ξ : DecoratedLabel κ) : 𝒜 :=
  E (Ξ.trunk 0) *
    (List.ofFn fun l : Fin Ξ.vertices ↦ V (Ξ.branchChain l) * E (Ξ.trunk l.succ)).prod

/-- **A label without vertices** is a single chain: `𝔼_Ξ = E_{ϖ⁰}`. -/
theorem prod_of_vertices_eq_zero [Monoid 𝒜] (E V : ((m : ℕ) × (Fin (m + 1) → κ)) → 𝒜)
    (Ξ : DecoratedLabel κ) (h : Ξ.vertices = 0) : Ξ.prod E V = E (Ξ.trunk 0) := by
  rw [prod, List.ofFn_eq_nil_iff.2 h, List.prod_nil, mul_one]

/-- **The decorated products expand the alternating product of sums** (the algebra of the
resummation in YM3 L31270–31276, "Expanding `𝔼₀` and `δ𝗃` in the resolvent series now gives exactly
these decorated products"): for finite families `c` of trunk chains and `c'` of branch chains, the
labels with `n` vertices built from them satisfy `∑ 𝔼_Ξ = (∑ E) ((∑ V) (∑ E))ⁿ`. -/
theorem sum_prod_mk [Semiring 𝒜] {γ γ' : Type*} [Fintype γ] [Fintype γ']
    (c : γ → (m : ℕ) × (Fin (m + 1) → κ)) (c' : γ' → (m : ℕ) × (Fin (m + 2) → κ))
    (E V : ((m : ℕ) × (Fin (m + 1) → κ)) → 𝒜) (n : ℕ) :
    ∑ t : Fin (n + 1) → γ, ∑ b : Fin n → γ', (DecoratedLabel.mk n (c ∘ t) (c' ∘ b)).prod E V =
      (∑ i, E (c i)) * ((∑ i', V ⟨(c' i').1 + 1, (c' i').2⟩) * ∑ i, E (c i)) ^ n := by
  have hx : (∑ i', V ⟨(c' i').1 + 1, (c' i').2⟩) * ∑ i, E (c i) =
      ∑ p : γ' × γ, V ⟨(c' p.1).1 + 1, (c' p.1).2⟩ * E (c p.2) := by
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  rw [hx, Fintype.sum_pow_eq_sum_prod_ofFn, Finset.mul_sum,
    ← Fintype.sum_equiv (Fin.consEquiv fun _ ↦ γ)
      (fun x ↦ ∑ b : Fin n → γ', (DecoratedLabel.mk n (c ∘ Fin.cons x.1 x.2) (c' ∘ b)).prod E V)
      _ fun _ ↦ rfl, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ (fun _ ↦ γ') fun _ ↦ γ).symm _ _
    fun x ↦ by simp [prod, branchChain, Equiv.arrowProdEquivProdArrow]

/-- The number `∑_l (|ϖ^l| + 1)` of trunk cells of `ω(Ξ)`. -/
def trunkCount (Ξ : DecoratedLabel κ) : ℕ :=
  ∑ l, ((Ξ.trunk l).1 + 1)

/-- The position in `ω(Ξ)` of the last cell of the trunk chain `ϖ^l`. -/
def trunkEnd (Ξ : DecoratedLabel κ) (l : Fin (Ξ.vertices + 1)) : ℕ :=
  (∑ l' with l' ≤ l, ((Ξ.trunk l').1 + 1)) - 1

/-- The position in `ω(Ξ)` of the first cell of the branch `ϖ'_{l+1}`: the branches follow the
trunk in the order `ϖ'ₙ, …, ϖ'₁`. -/
def branchStart (Ξ : DecoratedLabel κ) (l : Fin Ξ.vertices) : ℕ :=
  Ξ.trunkCount + ∑ l' with l < l', ((Ξ.branch l').1 + 2)

/-- The cells of `ω(Ξ)` (YM3 L31169–31172): the `X₂`-cells of the trunk pieces in order, then the
`X`-cells of the branches `ϖ'ₙ, …, ϖ'₁`, each in reverse order. -/
def cellList (X X₂ : κ → α) (Ξ : DecoratedLabel κ) : List α :=
  (List.ofFn fun l ↦ List.ofFn fun i ↦ X₂ ((Ξ.trunk l).2 i)).flatten ++
    (List.ofFn fun l ↦ (List.ofFn fun i ↦ X ((Ξ.branch l).2 i)).reverse).reverse.flatten

/-- The parents `p(1), p(2), …` of `ω(Ξ)` (YM3 L31172–31176): a trunk cell has the preceding
trunk cell as parent; the first cell of `ϖ'_{l+1}` has the last trunk cell of `ϖ^l`, the other
branch cells the preceding branch cell. -/
def parentList (Ξ : DecoratedLabel κ) : List ℕ :=
  List.range (Ξ.trunkCount - 1) ++
    (List.ofFn fun l ↦ Ξ.trunkEnd l.castSucc ::
      List.range' (Ξ.branchStart l) ((Ξ.branch l).1 + 1)).reverse.flatten

theorem one_le_trunkCount (Ξ : DecoratedLabel κ) : 1 ≤ Ξ.trunkCount :=
  (Nat.le_add_left 1 _).trans
    (Finset.single_le_sum (f := fun l ↦ (Ξ.trunk l).1 + 1) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ 0))

theorem length_cellList (X X₂ : κ → α) (Ξ : DecoratedLabel κ) :
    (cellList X X₂ Ξ).length = Ξ.trunkCount + ∑ l, ((Ξ.branch l).1 + 2) := by
  simp only [cellList, trunkCount, List.length_append, List.length_flatten, List.map_reverse,
    List.sum_reverse, List.map_ofFn, List.sum_ofFn, Function.comp_def, List.length_reverse,
    List.length_ofFn]

theorem length_parentList (Ξ : DecoratedLabel κ) :
    Ξ.parentList.length + 1 = Ξ.trunkCount + ∑ l, ((Ξ.branch l).1 + 2) := by
  have h := Ξ.one_le_trunkCount
  simp only [parentList, List.length_append, List.length_range, List.length_flatten,
    List.map_reverse, List.sum_reverse, List.map_ofFn, List.sum_ofFn, Function.comp_def,
    List.length_cons, List.length_range', Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- **The tree walk** `ω(Ξ)` of a decorated label (YM3 L31169–31180), for the cell maps `X`
(branch cells, the source's `X(κ)`) and `X₂` (trunk cells, `X^{(2)}(κ)`). That it is a tree walk
when `𝔼_Ξ ≠ 0` is the source's geometric claim (L31187–31201), not part of the definition. -/
def treeWalk (X X₂ : κ → α) (Ξ : DecoratedLabel κ) : TreeWalk α where
  length := Ξ.parentList.length
  cell i := (cellList X X₂ Ξ).get
    (Fin.cast ((length_parentList Ξ).trans (length_cellList X X₂ Ξ).symm) i)
  parent i := Ξ.parentList.get i

/-- **The length of `ω(Ξ)`** (YM3 L31233): `|ω(Ξ)| = ∑_l m_l + ∑_l m'_l + 2n`, `m_l = |ϖ^l|`,
`m'_l = |ϖ'_l|`. -/
theorem length_treeWalk (X X₂ : κ → α) (Ξ : DecoratedLabel κ) :
    (Ξ.treeWalk X X₂).length =
      ∑ l, (Ξ.trunk l).1 + ∑ l, (Ξ.branchChain l).1 + 2 * Ξ.vertices := by
  have h := length_parentList Ξ
  simp only [trunkCount, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one] at h
  simp only [treeWalk, branchChain, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- **The tree terms** `O_ω = ∑_{Ξ : ω(Ξ) = ω} F(Ξ)` (YM3 L32513–32516, eq:dec-direct-projected-tree
L32600–32605), as the native `tsum` over the fibre of `ω(Ξ)`. -/
noncomputable def treeSum {E : Type*} [AddCommMonoid E] [TopologicalSpace E] (X X₂ : κ → α)
    (F : DecoratedLabel κ → E) (ω : TreeWalk α) : E :=
  ∑' Ξ : {Ξ : DecoratedLabel κ // Ξ.treeWalk X X₂ = ω}, F Ξ

end DecoratedLabel

end Parametrix
