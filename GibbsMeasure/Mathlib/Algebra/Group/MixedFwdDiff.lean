/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel

/-!
# Mixed forward differences, and Newton's formula on a cube

For steps `h : ι → M` in an additive commutative monoid, a finite set `s` of indices and
`f : M → G` with values in an additive commutative group, the **mixed forward difference**

`mixedFwdDiff h s f y = ∑_{t ⊆ s} (-1) ^ #(s \ t) • f (y + ∑_{i ∈ t} h i)`

is the composite of the commuting forward differences `Δ_[h i]`, `i ∈ s`
(`mixedFwdDiff_insert`); it only sees `f` on the vertices `y + ∑_{i ∈ t} h i` of the cube spanned
by the steps.

* `sum_powerset_mixedFwdDiff` (**Newton's formula** on the cube `{0, 1}^s`):
  `f (y + ∑_{i ∈ s} h i) = ∑_{t ⊆ s} mixedFwdDiff h t f y`;
* `mixedFwdDiff_eq_zero_of_add_eq`: the mixed difference over `s` vanishes if `f` does not change
  along one step `h i`, `i ∈ s`, at the vertices of the cube;
* `mixedFwdDiff_eq_zero_of_not_subset`: it vanishes if `f` only sees the steps in some `Y ⊉ s`;
* `sum_powerset_filter_mixedFwdDiff`: Newton's formula keeps only the `t` with `t ⊆ Y t`, when at
  the vertices of the cube of `t` the function only sees the steps in `Y t`;
* `mixedFwdDiff_insert'`, `fwdDiff_mixedFwdDiff`, `mixedFwdDiff_congr`, `mixedFwdDiff_map`: a new
  step may be taken first, a difference commutes with a mixed difference, only the values at the
  vertices matter, and the steps may be reindexed along an embedding.

This is Bałaban's decoupling expansion (CMP 116 (1.9)–(1.10)). Interpolation parameters `s(Δ)`
are attached to the cubes `Δ` of a family `σ₀`, and the function at `s = 1` is
`∑_{σ ⊆ σ₀}` of its mixed differences over `σ` at `s = 0` (here `M = σ₀ → ℂ`, `h Δ` the unit
vector of `Δ`, `y = 0`). Bałaban writes each term as `∏_{Δ ∈ σ} ∫₀¹ ds(Δ) ∂_{s(Δ)}` at
`s(σᶜ) = 0`, an iterated integral of derivatives that the fundamental theorem of calculus in each
variable turns into the mixed difference (`mixedFwdDiff_eq_setIntegral_iteratedFDeriv` and
`sum_powerset_setIntegral_iteratedFDeriv`, `GibbsMeasure.Mathlib.Analysis.Calculus.MixedFwdDiff`);
the difference needs no differentiability and is the form used here. When at `s(σᶜ) = 0` the
function only depends on the parameters of the component `Y₀(σ)` of the root, the terms with
`σ ⊄ Y₀(σ)` vanish, which is (1.10).
-/

@[expose] public section

open Finset fwdDiff

variable {ι M G : Type*} [DecidableEq ι] [AddCommMonoid M] [AddCommGroup G]

section Def

/-- The **mixed forward difference** of `f` along the steps `h i`, `i ∈ s`:
`∑_{t ⊆ s} (-1) ^ #(s \ t) • f (y + ∑_{i ∈ t} h i)`, the composite of the forward differences
`Δ_[h i]`, `i ∈ s` (`mixedFwdDiff_insert`). -/
def mixedFwdDiff (h : ι → M) (s : Finset ι) (f : M → G) (y : M) : G :=
  ∑ t ∈ s.powerset, (-1 : ℤ) ^ #(s \ t) • f (y + ∑ i ∈ t, h i)

variable (h : ι → M) (f : M → G)

@[simp]
theorem mixedFwdDiff_empty : mixedFwdDiff h ∅ f = f := by
  ext y
  simp [mixedFwdDiff]

/-- Adding a step: `Δ_{insert i s} = Δ_[h i] ∘ Δ_s`. -/
theorem mixedFwdDiff_insert {s : Finset ι} {i : ι} (hi : i ∉ s) :
    mixedFwdDiff h (insert i s) f = Δ_[h i] (mixedFwdDiff h s f) := by
  ext y
  rw [fwdDiff, mixedFwdDiff, sum_powerset_insert hi, mixedFwdDiff, mixedFwdDiff, sub_eq_neg_add,
    ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have hit : i ∉ t := fun h => hi (mem_powerset.1 ht h)
    rw [insert_sdiff_of_notMem _ hit, card_insert_of_notMem fun h => hi (mem_sdiff.1 h).1,
      pow_succ, mul_neg_one, neg_smul]
  · refine sum_congr rfl fun t ht => ?_
    have hit : i ∉ t := fun h => hi (mem_powerset.1 ht h)
    rw [insert_sdiff_insert, sdiff_insert_of_notMem hi, sum_insert hit, ← add_assoc]

theorem mixedFwdDiff_singleton (i : ι) : mixedFwdDiff h {i} f = Δ_[h i] f := by
  rw [← insert_empty_eq, mixedFwdDiff_insert h f (notMem_empty i), mixedFwdDiff_empty]

/-- A forward difference commutes with a mixed difference. -/
theorem fwdDiff_mixedFwdDiff (v : M) (s : Finset ι) :
    Δ_[v] (mixedFwdDiff h s f) = mixedFwdDiff h s (Δ_[v] f) := by
  ext y
  simp only [fwdDiff, mixedFwdDiff, ← sum_sub_distrib, ← smul_sub]
  exact sum_congr rfl fun t _ => by rw [add_right_comm]

/-- Adding a step, taken first: `Δ_{insert i s} f = Δ_s (Δ_[h i] f)`. -/
theorem mixedFwdDiff_insert' {s : Finset ι} {i : ι} (hi : i ∉ s) :
    mixedFwdDiff h (insert i s) f = mixedFwdDiff h s (Δ_[h i] f) := by
  rw [mixedFwdDiff_insert h f hi, fwdDiff_mixedFwdDiff]

/-- The mixed difference only sees `f` at the vertices `y + ∑_{i ∈ t} h i`, `t ⊆ s`. -/
theorem mixedFwdDiff_congr {g : M → G} {s : Finset ι} {y : M}
    (hfg : ∀ t ⊆ s, f (y + ∑ i ∈ t, h i) = g (y + ∑ i ∈ t, h i)) :
    mixedFwdDiff h s f y = mixedFwdDiff h s g y :=
  sum_congr rfl fun t ht => by rw [hfg t (mem_powerset.1 ht)]

/-- Reindexing the steps along an embedding. -/
theorem mixedFwdDiff_map {κ : Type*} [DecidableEq κ] (e : κ ↪ ι) (s : Finset κ) :
    mixedFwdDiff h (s.map e) f = mixedFwdDiff (h ∘ e) s f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [map_insert, mixedFwdDiff_insert h f fun h => hi (by simpa using h), ih,
      mixedFwdDiff_insert _ f hi, Function.comp_apply]

/-- **Newton's formula on the cube** `{0, 1}^s`: the value at the far vertex is the sum of the
mixed differences over all `t ⊆ s` at the base vertex. -/
theorem sum_powerset_mixedFwdDiff (s : Finset ι) (y : M) :
    ∑ t ∈ s.powerset, mixedFwdDiff h t f y = f (y + ∑ i ∈ s, h i) := by
  induction s using Finset.induction_on generalizing y with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_powerset_insert hi, sum_insert hi, ← add_assoc, ← ih (y + h i), ← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    rw [mixedFwdDiff_insert h f fun h => hi (mem_powerset.1 ht h), fwdDiff]
    abel

/-- The mixed difference over `s ∋ i` vanishes if, at the vertices of the cube of `s.erase i`, the
step `h i` does not change `f`. -/
theorem mixedFwdDiff_eq_zero_of_add_eq {s : Finset ι} {i : ι} (hi : i ∈ s) {y : M}
    (hf : ∀ t ⊆ s.erase i, f (y + h i + ∑ j ∈ t, h j) = f (y + ∑ j ∈ t, h j)) :
    mixedFwdDiff h s f y = 0 := by
  rw [← insert_erase hi, mixedFwdDiff_insert h f (notMem_erase i s), fwdDiff, mixedFwdDiff,
    mixedFwdDiff, ← sum_sub_distrib]
  refine sum_eq_zero fun t ht => ?_
  rw [hf t (mem_powerset.1 ht), sub_self]

/-- **Decoupling** (Bałaban, CMP 116 (1.10)): the mixed difference over `s` vanishes when, at the
vertices of its cube, `f` only sees the steps in a set `Y` not containing `s`. -/
theorem mixedFwdDiff_eq_zero_of_not_subset {s Y : Finset ι} (hY : ¬ s ⊆ Y) {y : M}
    (hf : ∀ t ⊆ s, f (y + ∑ j ∈ t, h j) = f (y + ∑ j ∈ t ∩ Y, h j)) :
    mixedFwdDiff h s f y = 0 := by
  obtain ⟨i, his, hiY⟩ := not_subset.1 hY
  refine mixedFwdDiff_eq_zero_of_add_eq h f his fun t ht => ?_
  have hit : i ∉ t := fun h => (notMem_erase i s) (ht h)
  have hts : insert i t ⊆ s := insert_subset his (ht.trans (erase_subset i s))
  rw [add_assoc, ← sum_insert hit, hf _ hts, hf t (ht.trans (erase_subset i s)),
    insert_inter_of_notMem hiY]

/-- **Bałaban's decoupling expansion** (CMP 116 (1.9)–(1.10)): if, at the vertices of the cube of
each `t ⊆ s`, `f` only sees the steps in `Y t`, Newton's formula keeps only the `t` with
`t ⊆ Y t`. For `Y t` the cubes of `t` in the component of the root, these are the `t` whose union
with the root is connected. -/
theorem sum_powerset_filter_mixedFwdDiff (s : Finset ι) (Y : Finset ι → Finset ι) (y : M)
    (hf : ∀ t ⊆ s, ∀ u ⊆ t, f (y + ∑ j ∈ u, h j) = f (y + ∑ j ∈ u ∩ Y t, h j)) :
    ∑ t ∈ s.powerset with t ⊆ Y t, mixedFwdDiff h t f y = f (y + ∑ i ∈ s, h i) := by
  rw [← sum_powerset_mixedFwdDiff h f s y, sum_filter]
  refine sum_congr rfl fun t ht => ?_
  split_ifs with htY
  · rfl
  · exact (mixedFwdDiff_eq_zero_of_not_subset h f htY (hf t (mem_powerset.1 ht))).symm

end Def
