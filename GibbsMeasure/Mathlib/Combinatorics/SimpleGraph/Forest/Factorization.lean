/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Forest.Components
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Factorization of the forest integrands over the components

The connected tree expansion `SimpleGraph.eq_sum_finpartition_prod_sum_treesOn` needs the forest
integrands of a smooth `f : (Sym2 V → ℝ) → 𝔸` to factor over the components of the forest. This
file proves it for a **block multiplicative** `f`: there are smooth `g B`, depending only on the
pairs inside `B`, with `f x = ∏_{B ∈ π} g B x` for every partition `π` of `V` and every `x`
vanishing on the pairs crossing `π` (a Gaussian expectation whose interpolated covariance
vanishes between the blocks).

## Main results

* `DependsOn.iteratedFDeriv`, `DependsOn.fderiv`, `DependsOn.fderiv_apply_eq_zero`: the derivatives
  of a function of the coordinates in `S` depend only on those coordinates, and vanish along the
  other coordinates;
* `ContDiff.iteratedFDeriv_eq_of_eq_of_vanishing`: two smooth functions agreeing on a coordinate
  subspace have the same derivatives along it, at its points;
* `iteratedFDeriv_single_prod_of_dependsOn`: the mixed derivative along `D` of a product of
  functions of pairwise disjoint coordinate sets `S k` is the product of the mixed derivatives
  along `D ∩ S k`;
* `MeasureTheory.cubeIntegral_biUnion_prod`: **Fubini over blocks**, the cube integral over a
  disjoint union of a product of functions of the blocks is the product of the cube integrals;
* `Finpartition.pairwiseDisjoint_sym2`, `Finpartition.mk_notMem_sym2_of_mem_of_notMem`: the pairs
  inside the parts of a partition, and the pairs crossing a union of parts;
* `SimpleGraph.dependsOn_forestInterpolation`, `SimpleGraph.forestInterpolation_restrictEdges`
  (on the pairs inside a union of components `B`, the interpolation of `F` is that of the edges
  of `F` inside `B`), `SimpleGraph.forestInterpolation_eq_zero_of_forall_notMem_sym2` (it
  vanishes between the components);
* `SimpleGraph.setIntegral_iteratedFDeriv_forestInterpolation_eq_prod`: for a block
  multiplicative `f`, the forest integrand of `F` is the product over the components `B` of `F`
  of the forest integrands of `g B` for the trees `F|_B`: the hypothesis `hw` of
  `eq_sum_finpartition_prod_sum_treesOn`;
* `SimpleGraph.eq_sum_finpartition_prod_sum_treesOn_of_eq_prod` (**the connected tree expansion
  of a block multiplicative function**):
  `f 1 = ∑_π ∏_{B ∈ π} ∑_{T spanning tree of B} ∫_{[0,1]^T} ∂^T g_B (x^T(h)) dh`.

## References

* [RRM1] *Reference response* (`QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`), proof of
  Proposition `prop:interacting-tree-log`, lines 2915–3062: "different forest components contain
  disjoint generator sets and their even factors commute, so their expectations factor".
* D. Brydges, T. Kennedy, *Mayer expansions and the Hamilton–Jacobi equation*, J. Stat. Phys. 48
  (1987); A. Abdesselam, V. Rivasseau, *Trees, forests and jungles*, LNP 446 (1995).

## Searches

Mathlib `d13f23b7` has `DependsOn` (`Logic/Function/DependsOn.lean`, no derivative lemma),
`iteratedFDeriv_comp_add_right`, `fderiv_comp_add_right`, `DifferentiableAt.lineDeriv_eq_fderiv`,
`ContinuousLinearMap.iteratedFDeriv_comp_right`, `HasFDerivAt.finsetProd`, `contDiff_prod`,
`integral_const_mul_of_integrable`; no derivative of a product of functions of disjoint
coordinates, no block Fubini for a Bochner marginal (`rg "DependsOn" Mathlib/Analysis` is empty).
The carrier has the mixed partials along a coordinate set
(`ContDiff.iteratedFDeriv_single_erase`), `MeasureTheory.cubeIntegral_union` (two disjoint
coordinate sets) and the closure of `DependsOn` under algebra (`Logic/Function/DependsOn.lean`); no
factorization of forest integrands: `rg "componentPartition|DependsOn"` in
`GibbsMeasure/Mathlib/{Combinatorics,Analysis}` finds only `Forest/Components.lean` and the polymer
locality of `ClusterExpansion/Mayer.lean`. No `Finpartition` lemma on `Finset.sym2`
(`rg sym2 Mathlib/Order/Partition` is empty).
-/

@[expose] public section

open Finset Function
open scoped ContDiff

section Derivatives

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The iterated derivatives of a function of the coordinates in `S` depend only on those
coordinates of the base point. -/
theorem DependsOn.iteratedFDeriv {φ : (ι → ℝ) → F} {S : Set ι} (hφ : DependsOn φ S) (n : ℕ) :
    DependsOn (_root_.iteratedFDeriv ℝ n φ) S := by
  intro y y' h
  have h' : (fun z ↦ φ (z + y)) = fun z ↦ φ (z + y') :=
    funext fun z ↦ hφ fun i hi ↦ by simp [h i hi]
  calc _root_.iteratedFDeriv ℝ n φ y = _root_.iteratedFDeriv ℝ n (fun z ↦ φ (z + y)) 0 := by
        rw [iteratedFDeriv_comp_add_right, zero_add]
    _ = _root_.iteratedFDeriv ℝ n (fun z ↦ φ (z + y')) 0 := by rw [h']
    _ = _root_.iteratedFDeriv ℝ n φ y' := by rw [iteratedFDeriv_comp_add_right, zero_add]

/-- The derivative of a function of the coordinates in `S` depends only on those coordinates of
the base point. -/
theorem DependsOn.fderiv {φ : (ι → ℝ) → F} {S : Set ι} (hφ : DependsOn φ S) :
    DependsOn (_root_.fderiv ℝ φ) S := by
  intro y y' h
  have h' : (fun z ↦ φ (z + y)) = fun z ↦ φ (z + y') :=
    funext fun z ↦ hφ fun i hi ↦ by simp [h i hi]
  calc _root_.fderiv ℝ φ y = _root_.fderiv ℝ (fun z ↦ φ (z + y)) 0 := by
        rw [fderiv_comp_add_right, zero_add]
    _ = _root_.fderiv ℝ (fun z ↦ φ (z + y')) 0 := by rw [h']
    _ = _root_.fderiv ℝ φ y' := by rw [fderiv_comp_add_right, zero_add]

/-- A function of the coordinates in `S` has zero derivative along the directions vanishing on
`S`. -/
theorem DependsOn.fderiv_apply_eq_zero {φ : (ι → ℝ) → F} {S : Set ι} (hφ : DependsOn φ S)
    (y : ι → ℝ) {v : ι → ℝ} (hv : ∀ i ∈ S, v i = 0) : _root_.fderiv ℝ φ y v = 0 := by
  by_cases hd : DifferentiableAt ℝ φ y
  · rw [← hd.lineDeriv_eq_fderiv, lineDeriv]
    have : (fun t : ℝ ↦ φ (y + t • v)) = fun _ ↦ φ y :=
      funext fun t ↦ hφ fun i hi ↦ by simp [hv i hi]
    rw [this, deriv_const]
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

/-- **Derivatives along a coordinate subspace.** Two smooth functions agreeing on the subspace of
the points vanishing on `C` have the same derivatives along it, at its points. -/
theorem ContDiff.iteratedFDeriv_eq_of_eq_of_vanishing {f f' : (ι → ℝ) → F}
    (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f') {C : Set ι}
    (h : ∀ x, (∀ i ∈ C, x i = 0) → f x = f' x) {z : ι → ℝ} (hz : ∀ i ∈ C, z i = 0) {n : ℕ}
    {v : Fin n → ι → ℝ} (hv : ∀ l, ∀ i ∈ C, v l i = 0) :
    iteratedFDeriv ℝ n f z v = iteratedFDeriv ℝ n f' z v := by
  classical
  let P : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ if i ∈ C then 0 else ContinuousLinearMap.proj i
  have hP : ∀ x i, P x i = if i ∈ C then 0 else x i := fun x i ↦ by
    by_cases hi : i ∈ C <;> simp [P, hi]
  have hPx : ∀ x : ι → ℝ, (∀ i ∈ C, x i = 0) → P x = x := fun x hx ↦ funext fun i ↦ by
    rw [hP]
    split_ifs with hi
    · exact (hx i hi).symm
    · rfl
  have hcomp : f ∘ P = f' ∘ P := funext fun x ↦ h _ fun i hi ↦ by rw [hP, ite_eq_left hi]
  have key : ∀ g : (ι → ℝ) → F, ContDiff ℝ ∞ g →
      iteratedFDeriv ℝ n g z v = iteratedFDeriv ℝ n (g ∘ P) z v := fun g hg ↦ by
    rw [P.iteratedFDeriv_comp_right hg z (by exact_mod_cast le_top),
      ContinuousMultilinearMap.compContinuousLinearMap_apply, hPx z hz]
    congr 1
    exact funext fun l ↦ (hPx _ (hv l)).symm
  rw [key f hf, hcomp, ← key f' hf']

variable [DecidableEq ι]

/-- Equal coordinate sets give equal mixed derivatives, for a family of enumerations. -/
theorem iteratedFDeriv_single_congr (e : ∀ σ : Finset ι, Fin #σ ≃ σ) {D D' : Finset ι}
    (h : D = D') (φ : (ι → ℝ) → F) (z : ι → ℝ) :
    iteratedFDeriv ℝ #D φ z (fun l ↦ Pi.single (e D l : ι) 1) =
      iteratedFDeriv ℝ #D' φ z (fun l ↦ Pi.single (e D' l : ι) 1) := by
  subst h
  rfl

theorem iteratedFDeriv_single_of_eq_empty (e : ∀ σ : Finset ι, Fin #σ ≃ σ) {D : Finset ι}
    (h : D = ∅) (φ : (ι → ℝ) → F) (z : ι → ℝ) :
    iteratedFDeriv ℝ #D φ z (fun l ↦ Pi.single (e D l : ι) 1) = φ z := by
  subst h
  exact iteratedFDeriv_zero_apply _

variable {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- **The mixed derivative of a product of functions of disjoint coordinates**: if the `g k`,
`k ∈ s`, are smooth functions of pairwise disjoint coordinate sets `S k`, the mixed derivative of
`∏ₖ g k` along a set `D ⊆ ⋃ₖ S k` of coordinates is `∏ₖ ∂^{D ∩ S k} g k`. -/
theorem iteratedFDeriv_single_prod_of_dependsOn {κ : Type*}
    (e : ∀ σ : Finset ι, Fin #σ ≃ σ) (s : Finset κ) {S : κ → Finset ι}
    (hS : (s : Set κ).PairwiseDisjoint S) (g : κ → (ι → ℝ) → 𝔸)
    (hg : ∀ k ∈ s, ContDiff ℝ ∞ (g k)) (hgS : ∀ k ∈ s, DependsOn (g k) (S k : Set ι))
    (D : Finset ι) (hD : D ⊆ s.biUnion S) (z : ι → ℝ) :
    iteratedFDeriv ℝ #D (fun y ↦ ∏ k ∈ s, g k y) z (fun l ↦ Pi.single (e D l : ι) 1) =
      ∏ k ∈ s, iteratedFDeriv ℝ #(D.filter (· ∈ S k)) (g k) z
        (fun l ↦ Pi.single (e (D.filter (· ∈ S k)) l : ι) 1) := by
  classical
  induction D using Finset.strongInduction generalizing g with
  | H D ih =>
  rcases D.eq_empty_or_nonempty with rfl | ⟨ℓ, hℓ⟩
  · rw [iteratedFDeriv_single_of_eq_empty e rfl]
    exact Finset.prod_congr rfl fun k _ ↦
      (iteratedFDeriv_single_of_eq_empty e (Finset.filter_empty _) _ _).symm
  obtain ⟨k₀, hk₀, hℓS⟩ := Finset.mem_biUnion.1 (hD hℓ)
  have hnot : ∀ k ∈ s, k ≠ k₀ → ℓ ∉ S k := fun k hk hne ↦
    Finset.disjoint_right.1 (hS hk hk₀ hne) hℓS
  set φ' : (ι → ℝ) → 𝔸 := fun y ↦ fderiv ℝ (g k₀) y (Pi.single ℓ 1) with hφ'
  set g' : κ → (ι → ℝ) → 𝔸 := update g k₀ φ' with hg'
  have hg'c : ∀ k ∈ s, ContDiff ℝ ∞ (g' k) := fun k hk ↦ by
    by_cases hk' : k = k₀
    · subst hk'
      rw [hg', update_self]
      exact ((hg k hk).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    · rw [hg', update_of_ne hk']
      exact hg k hk
  have hg'S : ∀ k ∈ s, DependsOn (g' k) (S k : Set ι) := fun k hk ↦ by
    by_cases hk' : k = k₀
    · subst hk'
      rw [hg', update_self]
      intro y y' h
      simp only [hφ', (hgS k hk).fderiv h]
    · rw [hg', update_of_ne hk']
      exact hgS k hk
  -- the first derivative hits only the factor of the block of `ℓ`
  have hderiv : (fun y ↦ fderiv ℝ (fun y ↦ ∏ k ∈ s, g k y) y (Pi.single ℓ 1)) =
      fun y ↦ ∏ k ∈ s, g' k y := by
    funext y
    rw [fderiv_finsetProd fun k hk ↦ ((hg k hk).differentiable (by simp)).differentiableAt,
      _root_.sum_apply, Finset.sum_eq_single k₀]
    · rw [smul_apply, smul_eq_mul, ← Finset.mul_prod_erase s _ hk₀, hg',
        update_self, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun k hk ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hk)]
    · intro k hk hne
      rw [smul_apply, (hgS k hk).fderiv_apply_eq_zero y, smul_zero]
      intro i hi
      exact Pi.single_eq_of_ne (fun h ↦ hnot k hk hne (by rw [← h]; exact hi)) _
    · exact fun h ↦ absurd hk₀ h
  have hprod : ContDiff ℝ ∞ fun y ↦ ∏ k ∈ s, g k y := contDiff_prod hg
  rw [← hprod.iteratedFDeriv_single_erase hℓ (D' := D.erase ℓ)
      (fun m ↦ by rw [Finset.mem_erase, and_comm]) (e D) (e (D.erase ℓ)) z, hderiv,
    ih _ (Finset.erase_ssubset hℓ) g' hg'c hg'S ((Finset.erase_subset ℓ D).trans hD)]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  by_cases hk' : k = k₀
  · subst hk'
    simp only [hg', update_self]
    refine (hg k hk).iteratedFDeriv_single_erase (Finset.mem_filter.2 ⟨hℓ, hℓS⟩) (fun m ↦ ?_)
      _ _ z
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  · rw [hg', update_of_ne hk']
    refine iteratedFDeriv_single_congr e ?_ _ z
    ext m
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨-, hm⟩, hmS⟩
      exact ⟨hm, hmS⟩
    · rintro ⟨hm, hmS⟩
      exact ⟨⟨fun h ↦ hnot k hk hk' (h ▸ hmS), hm⟩, hmS⟩

end Derivatives

namespace MeasureTheory

variable {ι : Type*} [DecidableEq ι] {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸]

/-- The cube integral is the set integral over the cube `[0, u]^D`. -/
theorem cubeIntegral_eq_setIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : Finset ι) (u : ℝ) (ψ : (ι → ℝ) → F) (x : ι → ℝ) :
    cubeIntegral D u ψ x = ∫ h in Set.Icc (0 : D → ℝ) (fun _ ↦ u), ψ (updateFinset x D h) := by
  rw [cubeIntegral, pi_restrict_Icc]

/-- The cube integral over the coordinates on which `ψ` depends does not depend on the base
point. -/
theorem cubeIntegral_eq_of_dependsOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Finset ι} {ψ : (ι → ℝ) → F} (hψ : DependsOn ψ (D : Set ι)) (u : ℝ) (x y : ι → ℝ) :
    cubeIntegral D u ψ x = cubeIntegral D u ψ y := by
  simp only [cubeIntegral]
  congr 1
  funext h
  exact hψ fun i hi ↦ by simp [updateFinset, Finset.mem_coe.1 hi]

/-- **Fubini over blocks**: the cube integral over a disjoint union `⋃ₖ T k` of a product of
continuous functions `ψ k` of the coordinates in `T k` is the product of their cube integrals. -/
theorem cubeIntegral_biUnion_prod {κ : Type*} (s : Finset κ)
    {T : κ → Finset ι} (hT : (s : Set κ).PairwiseDisjoint T) {ψ : κ → (ι → ℝ) → 𝔸}
    (hψ : ∀ k ∈ s, DependsOn (ψ k) (T k : Set ι)) (hc : ∀ k ∈ s, Continuous (ψ k)) (u : ℝ)
    (x : ι → ℝ) :
    cubeIntegral (s.biUnion T) u (fun y ↦ ∏ k ∈ s, ψ k y) x =
      ∏ k ∈ s, cubeIntegral (T k) u (ψ k) x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | insert k₀ s hk₀ ih =>
  have hT' : (s : Set κ).PairwiseDisjoint T :=
    hT.subset (by simp only [Finset.coe_insert]; exact Set.subset_insert _ _)
  have hψ' : ∀ k ∈ s, DependsOn (ψ k) (T k : Set ι) := fun k hk ↦
    hψ k (Finset.mem_insert_of_mem hk)
  have hc' : ∀ k ∈ s, Continuous (ψ k) := fun k hk ↦ hc k (Finset.mem_insert_of_mem hk)
  have hdisj : Disjoint (T k₀) (s.biUnion T) := by
    refine (Finset.disjoint_biUnion_right _ _ _).2 fun k hk ↦ ?_
    exact hT (Finset.mem_insert_self k₀ s) (Finset.mem_insert_of_mem hk)
      (fun h ↦ hk₀ (h ▸ hk))
  have hcont : Continuous fun y ↦ ∏ k ∈ insert k₀ s, ψ k y :=
    continuous_finsetProd _ fun k hk ↦ hc k hk
  have hcont' : Continuous fun y ↦ ∏ k ∈ s, ψ k y := continuous_finsetProd _ hc'
  rw [Finset.biUnion_insert, cubeIntegral_union hdisj u _ x
    (integrable_comp_updateFinset hcont _ u x)]
  -- the inner integral over the other blocks
  have hinner : ∀ y, cubeIntegral (s.biUnion T) u (fun y ↦ ∏ k ∈ insert k₀ s, ψ k y) y =
      ψ k₀ y * ∏ k ∈ s, cubeIntegral (T k) u (ψ k) x := by
    intro y
    have h1 : ∀ z, ψ k₀ (updateFinset y (s.biUnion T) z) = ψ k₀ y := fun z ↦
      hψ k₀ (Finset.mem_insert_self k₀ s) fun i hi ↦ by
        have : i ∉ s.biUnion T := Finset.disjoint_left.1 hdisj (Finset.mem_coe.1 hi)
        simp [updateFinset, this]
    have h2 : cubeIntegral (s.biUnion T) u (fun y ↦ ∏ k ∈ insert k₀ s, ψ k y) y =
        ψ k₀ y * cubeIntegral (s.biUnion T) u (fun y ↦ ∏ k ∈ s, ψ k y) y := by
      simp only [cubeIntegral, Finset.prod_insert hk₀, h1]
      exact integral_const_mul_of_integrable (integrable_comp_updateFinset hcont' _ u y)
    rw [h2, ih hT' hψ' hc' y]
    congr 1
    exact Finset.prod_congr rfl fun k hk ↦ cubeIntegral_eq_of_dependsOn (hψ' k hk) u y x
  rw [cubeIntegral_congr (φ₂ := fun y ↦ ψ k₀ y * ∏ k ∈ s, cubeIntegral (T k) u (ψ k) x)
    (fun y ↦ hinner _), Finset.prod_insert hk₀]
  simp only [cubeIntegral]
  exact integral_mul_const_of_integrable
    (integrable_comp_updateFinset (hc k₀ (Finset.mem_insert_self k₀ s)) _ u x)

end MeasureTheory

namespace Finpartition

variable {α : Type*} [DecidableEq α] {s : Finset α} (π : Finpartition s)

/-- The pairs inside distinct parts of a partition are disjoint. -/
theorem pairwiseDisjoint_sym2 : (π.parts : Set (Finset α)).PairwiseDisjoint Finset.sym2 := by
  intro B hB B' hB' hne
  refine Finset.disjoint_left.2 fun p hp hp' ↦ hne ?_
  induction p using Sym2.ind with
  | _ a b =>
  exact π.eq_of_mem_parts hB hB' (Finset.mk_mem_sym2_iff.1 hp).1 (Finset.mk_mem_sym2_iff.1 hp').1

/-- A pair between a union `W` of parts and its complement lies inside no part. -/
theorem mk_notMem_sym2_of_mem_of_notMem {W : Finset α} (hW : ∀ B ∈ π.parts, B ⊆ W ∨ Disjoint B W)
    {v w : α} (hv : v ∈ W) (hw : w ∉ W) : ∀ B ∈ π.parts, s(v, w) ∉ B.sym2 := by
  intro B hB hmem
  obtain ⟨hvB, hwB⟩ := Finset.mk_mem_sym2_iff.1 hmem
  rcases hW B hB with h | h
  · exact hw (h hwB)
  · exact Finset.disjoint_left.1 h hvB hv

end Finpartition

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The forest interpolation `x^K(u)` depends only on the weights of the edges of `K`. -/
theorem dependsOn_forestInterpolation (K : Finset (Sym2 V)) (u : ℝ) :
    DependsOn (fun x ↦ forestInterpolation K x u) (K : Set (Sym2 V)) := by
  intro x y h
  ext p
  induction p using Sym2.ind with
  | _ a b =>
  simp only [forestInterpolation_mk, forestValue]
  split_ifs with hr hne
  · exact Finset.inf'_congr hne rfl fun m hm ↦ h m (mem_separatingEdges.1 hm).1
  · rfl
  · rfl

omit [Fintype V] in
/-- Reachability from a vertex of a set `B` closed under adjacency uses only the edges inside
`B`. -/
theorem reachable_iff_restrictEdges {F : Finset (Sym2 V)} {B : Finset V}
    (hB : ∀ u w, (ofEdges F).Adj u w → u ∈ B → w ∈ B) {a b : V} (ha : a ∈ B) :
    (ofEdges F).Reachable a b ↔ (ofEdges (restrictEdges F B)).Reachable a b :=
  ⟨reachable_restrictEdges hB ha, fun h ↦ h.mono (ofEdges_mono (Finset.filter_subset _ _))⟩

/-- Between two vertices of a set `B` closed under adjacency, the separating edges of `F` are
those of the edges of `F` inside `B`. -/
theorem separatingEdges_restrictEdges {F : Finset (Sym2 V)} {B : Finset V}
    (hB : ∀ u w, (ofEdges F).Adj u w → u ∈ B → w ∈ B) {a b : V} (ha : a ∈ B)
    (hab : (ofEdges F).Reachable a b) :
    separatingEdges (restrictEdges F B) a b = separatingEdges F a b := by
  ext m
  simp only [mem_separatingEdges]
  have hB' : ∀ u w, (ofEdges (F.erase m)).Adj u w → u ∈ B → w ∈ B := fun u w h ↦
    hB u w (ofEdges_mono (Finset.erase_subset m F) h)
  have herase : (restrictEdges F B).erase m = restrictEdges (F.erase m) B :=
    (Finset.filter_erase _ _ _).symm
  rw [herase, ← reachable_iff_restrictEdges hB' ha]
  constructor
  · rintro ⟨hm, hr⟩
    exact ⟨(mem_restrictEdges.1 hm).1, hr⟩
  · rintro ⟨hm, hr⟩
    refine ⟨?_, hr⟩
    by_contra hmT
    refine hr ((reachable_restrictEdges hB ha hab).mono (ofEdges_mono fun l hl ↦ ?_))
    exact Finset.mem_erase.2 ⟨fun h ↦ hmT (h ▸ hl), Finset.filter_subset _ _ hl⟩

/-- **The interpolation inside a union of components**: on the pairs inside a set `B` closed
under adjacency, the forest interpolation of `F` is that of the edges of `F` inside `B`. -/
theorem forestInterpolation_restrictEdges {F : Finset (Sym2 V)} {B : Finset V}
    (hB : ∀ u w, (ofEdges F).Adj u w → u ∈ B → w ∈ B) (x : Sym2 V → ℝ) (u : ℝ) {p : Sym2 V}
    (hp : p ∈ B.sym2) :
    forestInterpolation (restrictEdges F B) x u p = forestInterpolation F x u p := by
  induction p using Sym2.ind with
  | _ a b =>
  have ha : a ∈ B := (Finset.mk_mem_sym2_iff.1 hp).1
  simp only [forestInterpolation_mk, forestValue]
  by_cases hab : (ofEdges F).Reachable a b
  · rw [ite_eq_left hab, ite_eq_left ((reachable_iff_restrictEdges hB ha).1 hab),
      separatingEdges_restrictEdges hB ha hab]
  · rw [ite_eq_right hab, ite_eq_right fun h ↦ hab ((reachable_iff_restrictEdges hB ha).2 h)]

omit [Fintype V] in
/-- A component of `F` is closed under adjacency. -/
theorem adj_mem_of_mem_parts_componentPartition {S : Finset V} {F : Finset (Sym2 V)}
    (hF : F ⊆ pairsIn S) {B : Finset V} (hB : B ∈ (componentPartition S F).parts) :
    ∀ u w, (ofEdges F).Adj u w → u ∈ B → w ∈ B := by
  intro u w h hu
  obtain ⟨huS, hwS⟩ := adj_mem_of_mem_pairsIn hF h
  rw [← (componentPartition S F).part_eq_of_mem hB hu]
  exact mem_part_components_iff.2 ⟨huS, hwS, h.reachable⟩

omit [Fintype V] in
/-- A forest is the union of its edges inside its components. -/
theorem biUnion_parts_restrictEdges {S : Finset V} {F : Finset (Sym2 V)} (hF : F ∈ forestsOn S) :
    (componentPartition S F).parts.biUnion (restrictEdges F) = F := by
  conv_rhs => rw [← biUnion_restrictEdges_components hF]
  ext l
  simp [mem_unionEdges]

/-- **The interpolation vanishes between the components**: at the pairs inside no component of
`F`, the forest interpolation at level `0` vanishes. -/
theorem forestInterpolation_eq_zero_of_forall_notMem_sym2 {F : Finset (Sym2 V)}
    (x : Sym2 V → ℝ) {p : Sym2 V}
    (hp : ∀ B ∈ (componentPartition univ F).parts, p ∉ B.sym2) :
    forestInterpolation F x 0 p = 0 := by
  refine forestInterpolation_of_mem_crossPairs x 0 ?_
  induction p using Sym2.ind with
  | _ a b =>
  rw [mem_crossPairs, reachableSym2_mk]
  intro hab
  have ha := Finset.mem_univ a
  refine hp _ ((componentPartition univ F).part_mem.2 ha) (Finset.mk_mem_sym2_iff.2 ⟨?_, ?_⟩)
  · exact (componentPartition univ F).mem_part ha
  · exact mem_part_components_iff.2 ⟨ha, Finset.mem_univ b, hab⟩

open MeasureTheory Set

variable {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- **The forest integrands of a block multiplicative function factor over the components.** Let
`f` be smooth, with smooth `g B` depending only on the pairs inside `B`, and `f x = ∏_{B ∈ π} g B x`
for every partition `π` of `V` and every `x` vanishing on the pairs crossing `π`. Then for a
forest `F`, the forest integrand `∫_{[0,1]^F} ∂^F f (x^F(h)) dh` is the product over the
components `B` of `F` of the forest integrands `∫_{[0,1]^{F|_B}} ∂^{F|_B} g_B (x^{F|_B}(h)) dh`:
the hypothesis of `eq_sum_finpartition_prod_sum_treesOn`. -/
theorem setIntegral_iteratedFDeriv_forestInterpolation_eq_prod {f : (Sym2 V → ℝ) → 𝔸}
    (hf : ContDiff ℝ ∞ f) {g : Finset V → (Sym2 V → ℝ) → 𝔸} (hg : ∀ B, ContDiff ℝ ∞ (g B))
    (hgB : ∀ B, DependsOn (g B) (B.sym2 : Set (Sym2 V)))
    (hfg : ∀ (π : Finpartition (univ : Finset V)) (x : Sym2 V → ℝ),
      (∀ p, (∀ B ∈ π.parts, p ∉ B.sym2) → x p = 0) → f x = ∏ B ∈ π.parts, g B x)
    (e : ∀ σ : Finset (Sym2 V), Fin #σ ≃ σ) {F : Finset (Sym2 V)} (hF : F ∈ forestsOn univ) :
    ∫ h in Icc (0 : F → ℝ) 1,
        iteratedFDeriv ℝ #F f (forestInterpolation F (updateFinset 0 F h) 0)
          (fun l ↦ Pi.single (e F l : Sym2 V) 1) =
      ∏ B ∈ (componentPartition univ F).parts, ∫ h in Icc (0 : restrictEdges F B → ℝ) 1,
        iteratedFDeriv ℝ #(restrictEdges F B) (g B)
          (forestInterpolation (restrictEdges F B) (updateFinset 0 (restrictEdges F B) h) 0)
          (fun l ↦ Pi.single (e (restrictEdges F B) l : Sym2 V) 1) := by
  set π := componentPartition univ F with hπ
  have hclosed : ∀ B ∈ π.parts, ∀ u w, (ofEdges F).Adj u w → u ∈ B → w ∈ B := fun B hB ↦
    adj_mem_of_mem_parts_componentPartition (mem_forestsOn.1 hF).1 hB
  have hFsub : F ⊆ π.parts.biUnion Finset.sym2 := fun l hl ↦ by
    rw [← biUnion_parts_restrictEdges hF, Finset.mem_biUnion] at hl
    obtain ⟨B, hB, hlB⟩ := hl
    exact Finset.mem_biUnion.2 ⟨B, hB, (Finset.mem_filter.1 hlB).2⟩
  set Ψ : Finset V → (Sym2 V → ℝ) → 𝔸 := fun B y ↦
    iteratedFDeriv ℝ #(restrictEdges F B) (g B) (forestInterpolation (restrictEdges F B) y 0)
      (fun l ↦ Pi.single (e (restrictEdges F B) l : Sym2 V) 1) with hΨ
  -- the integrand factorizes
  have hfac : ∀ y, iteratedFDeriv ℝ #F f (forestInterpolation F y 0)
      (fun l ↦ Pi.single (e F l : Sym2 V) 1) = ∏ B ∈ π.parts, Ψ B y := by
    intro y
    have hz : ∀ p ∈ {p : Sym2 V | ∀ B ∈ π.parts, p ∉ B.sym2},
        forestInterpolation F y 0 p = 0 := fun p hp ↦
      forestInterpolation_eq_zero_of_forall_notMem_sym2 y hp
    have hv : ∀ l, ∀ p ∈ {p : Sym2 V | ∀ B ∈ π.parts, p ∉ B.sym2},
        (Pi.single (e F l : Sym2 V) (1 : ℝ) : Sym2 V → ℝ) p = 0 := by
      intro l p hp
      refine Pi.single_eq_of_ne (fun h ↦ ?_) _
      obtain ⟨B, hB, hlB⟩ := Finset.mem_biUnion.1 (hFsub (e F l).2)
      exact hp B hB (h ▸ hlB)
    rw [(hf).iteratedFDeriv_eq_of_eq_of_vanishing (contDiff_prod fun B _ ↦ hg B) (hfg π) hz hv,
      iteratedFDeriv_single_prod_of_dependsOn e π.parts π.pairwiseDisjoint_sym2 g
        (fun B _ ↦ hg B) (fun B _ ↦ hgB B) F hFsub]
    refine Finset.prod_congr rfl fun B hB ↦ ?_
    have hag : ∀ p ∈ (B.sym2 : Set (Sym2 V)),
        forestInterpolation F y 0 p = forestInterpolation (restrictEdges F B) y 0 p :=
      fun p hp ↦ (forestInterpolation_restrictEdges (hclosed B hB) y 0 hp).symm
    rw [(hgB B).iteratedFDeriv _ hag]
    rfl
  have hΨd : ∀ B ∈ π.parts, DependsOn (Ψ B) (restrictEdges F B : Set (Sym2 V)) :=
    fun B _ y y' h ↦ by simp only [hΨ, dependsOn_forestInterpolation _ _ h]
  have hΨc : ∀ B ∈ π.parts, Continuous (Ψ B) := fun B _ ↦
    continuous_iteratedFDeriv_forestInterpolation (hg B) _ _ _
  have hT : (π.parts : Set (Finset V)).PairwiseDisjoint (restrictEdges F) :=
    π.pairwiseDisjoint_sym2.mono_on fun B _ l hl ↦ (Finset.mem_filter.1 hl).2
  have key := cubeIntegral_biUnion_prod π.parts hT hΨd hΨc 1 0
  rw [biUnion_parts_restrictEdges hF] at key
  rw [cubeIntegral_congr (φ₂ := fun y ↦ iteratedFDeriv ℝ #F f (forestInterpolation F y 0)
    (fun l ↦ Pi.single (e F l : Sym2 V) 1)) (fun y ↦ (hfac _).symm),
    cubeIntegral_eq_setIntegral] at key
  refine key.trans (Finset.prod_congr rfl fun B _ ↦ ?_)
  rw [cubeIntegral_eq_setIntegral]
  rfl

/-- **The connected tree expansion of a block multiplicative function**: for smooth `f` and `g B`,
`g B` depending only on the pairs inside `B`, with `f x = ∏_{B ∈ π} g B x` whenever `x` vanishes
on the pairs crossing the partition `π`,
`f 1 = ∑_π ∏_{B ∈ π} ∑_{T spanning tree of B} ∫_{[0,1]^T} ∂^T g_B (x^T(h)) dh`. -/
theorem eq_sum_finpartition_prod_sum_treesOn_of_eq_prod {f : (Sym2 V → ℝ) → 𝔸}
    (hf : ContDiff ℝ ∞ f) {g : Finset V → (Sym2 V → ℝ) → 𝔸} (hg : ∀ B, ContDiff ℝ ∞ (g B))
    (hgB : ∀ B, DependsOn (g B) (B.sym2 : Set (Sym2 V)))
    (hfg : ∀ (π : Finpartition (univ : Finset V)) (x : Sym2 V → ℝ),
      (∀ p, (∀ B ∈ π.parts, p ∉ B.sym2) → x p = 0) → f x = ∏ B ∈ π.parts, g B x)
    (e : ∀ σ : Finset (Sym2 V), Fin #σ ≃ σ) :
    f 1 = ∑ π : Finpartition (univ : Finset V), ∏ B ∈ π.parts, ∑ T ∈ treesOn B,
      ∫ h in Icc (0 : T → ℝ) 1, iteratedFDeriv ℝ #T (g B)
        (forestInterpolation T (updateFinset 0 T h) 0) (fun l ↦ Pi.single (e T l : Sym2 V) 1) :=
  eq_sum_finpartition_prod_sum_treesOn hf e _ fun _ hF ↦
    setIntegral_iteratedFDeriv_forestInterpolation_eq_prod hf hg hgB hfg e hF

end SimpleGraph
