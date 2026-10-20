/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.RandomField.CochainSymmetry
public import GibbsMeasure.Specification.RandomField.Character
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Folded arrays

A finite group `G` acting on configurations on the right (`act (h * g) = act g ∘ act h`, as the
pullbacks of a left action on the lattice do) folds an observable `O` into the array
`fold act O = ∑_g O ∘ act g` (`fold`). This is the folded source of the comparison argument, with
`G` the wall group of a cell structure modulo the periods of an adapted torus.

## Main results

* `fold_act`: the fold is invariant under the group, the hypothesis `hfold` of the normalized
  comparison (`integral_le_integral_tilted_add_log_div`).
* `sum_comp_eq_of_perm`: the same invariance for a family `g` permuted by composition.
* `abs_fold_le`: `|fold act O| ≤ |G| sup |O|`, the bound `M` of the folded source in
  `lintegral_tilted_le_of_chessboard`.
* `fold_eq_add_act`: at a reflection `θ` pairing a half `P` of the group with its complement, the
  fold is `O⁺ + O⁺ ∘ act θ`, the form required by `IsReflectionPositive.tilted`.
* `pushCochain`, `pairing_pushCochain`, `normSq_pushCochain`: the transpose of a signed relabelling
  of cells on finitely supported cochains, an isometry; so the fold of an exponential `e^{⟨β, F⟩}`
  over images of `β` is `e^{⟨β_H, F⟩}` (`exp_sum_pairing`), and when the images have pairwise
  disjoint supports `‖β_H‖² = ∑ ‖images‖²` (`normSq_sum_of_pairwise_disjoint`), the norm used by
  the cross-frame comparison and Gaussian domination.
-/

@[expose] public section

open Finset

namespace RandomField

section Fold

variable {Ω G : Type*} [Group G] [Fintype G]

/-- **The fold** `∑_g O ∘ act g` of an observable over a finite group acting on configurations. -/
def fold (act : G → Ω → Ω) (O : Ω → ℝ) : Ω → ℝ := fun x ↦ ∑ g, O (act g x)

variable {act : G → Ω → Ω} {O : Ω → ℝ}

/-- **The fold is invariant** under a right action of the group. -/
theorem fold_act (hact : ∀ g h x, act g (act h x) = act (h * g) x) (h : G) (x : Ω) :
    fold act O (act h x) = fold act O x := by
  simp only [fold, hact]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ ↦ rfl

omit [Group G] [Fintype G] in
/-- **A family permuted by composition folds invariantly**: if composing with `g j` permutes the
members of the family as seen by `O`, the fold `∑ₗ O ∘ g l` is invariant under every `g j`. This is
the hypothesis `hfold` of `integral_le_integral_tilted_add_log_div`, for the wall elements carrying
the base cell to the cells modulo the periods. -/
theorem sum_comp_eq_of_perm {κ : Type*} [Fintype κ] {g : κ → Ω → Ω} (π : κ → κ ≃ κ)
    (h : ∀ j l x, O (g l (g j x)) = O (g (π j l) x)) (j : κ) (x : Ω) :
    ∑ l, O (g l (g j x)) = ∑ l, O (g l x) := by
  simp only [h j]
  exact Equiv.sum_comp (π j) fun l ↦ O (g l x)

omit [Group G] in
/-- The folded observable is bounded by the order of the group times the bound of `O`. -/
theorem abs_fold_le {c : ℝ} (hO : ∀ x, |O x| ≤ c) (x : Ω) :
    |fold act O x| ≤ Fintype.card G * c := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ g, |O (act g x)| ≤ ∑ _g : G, c := sum_le_sum fun g _ ↦ hO _
    _ = Fintype.card G * c := by simp

/-- **The fold splits at a reflection**: if `θ` pairs a set `P` of group elements with its
complement (`g ∈ P ↔ θ * g ∉ P`), the fold is `O⁺ + O⁺ ∘ act θ`, `O⁺ = ∑_{g ∈ P} O ∘ act g`. -/
theorem fold_eq_add_act (hact : ∀ g h x, act g (act h x) = act (h * g) x) (θ : G)
    (P : Finset G) (hP : ∀ g, g ∈ P ↔ θ * g ∉ P) (x : Ω) :
    fold act O x = ∑ g ∈ P, O (act g x) + ∑ g ∈ P, O (act g (act θ x)) := by
  classical
  rw [fold, ← sum_add_sum_compl P]
  congr 1
  rw [show ∑ g ∈ P, O (act g (act θ x)) = ∑ g ∈ P, O (act (θ * g) x) from
    sum_congr rfl fun g _ ↦ by rw [hact]]
  symm
  refine sum_nbij' (fun g ↦ θ * g) (fun g ↦ θ⁻¹ * g) (fun g hg ↦ ?_) (fun g hg ↦ ?_)
    (fun g _ ↦ by simp) (fun g _ ↦ by simp) (fun g _ ↦ rfl)
  · rw [mem_compl]
    exact (hP g).1 hg
  · rw [mem_compl] at hg
    rw [hP]
    simpa using hg

end Fold

/-! ### Pushing cochains along signed relabellings -/

section Push

variable {S : Type*}

/-- **The transpose of a signed relabelling** `F ↦ (c ↦ ε c F (T c))` on finitely supported
cochains: `∑_{c} single (T c) (ε c β c)`. -/
noncomputable def pushCochain (T : S ≃ S) (ε : S → ℝ) (β : S →₀ ℝ) : S →₀ ℝ :=
  ∑ c ∈ β.support, Finsupp.single (T c) (ε c * β c)

theorem pairing_pushCochain (T : S ≃ S) (ε : S → ℝ) (β : S →₀ ℝ) (F : S → ℝ) :
    pairing (pushCochain T ε β) F = pairing β fun c ↦ ε c * F (T c) := by
  classical
  have hlin : ∀ (s : Finset S) (f : S → S →₀ ℝ),
      pairing (∑ c ∈ s, f c) F = ∑ c ∈ s, pairing (f c) F := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha, pairing_add_left, ih]
  rw [pushCochain, hlin, pairing_apply]
  exact sum_congr rfl fun c _ ↦ by rw [pairing_single]; ring

theorem pushCochain_apply (T : S ≃ S) (ε : S → ℝ) (β : S →₀ ℝ) (c : S) :
    pushCochain T ε β (T c) = ε c * β c := by
  classical
  simp only [pushCochain, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
    T.injective.eq_iff]
  rw [sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, mul_zero]

theorem support_pushCochain_subset (T : S ≃ S) (ε : S → ℝ) (β : S →₀ ℝ) :
    ((pushCochain T ε β).support : Set S) ⊆ T '' β.support := by
  classical
  intro d hd
  have hd' : T (T.symm d) ∈ (pushCochain T ε β).support := by simpa using hd
  rw [Finsupp.mem_support_iff, pushCochain_apply] at hd'
  exact ⟨T.symm d, Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hd'), by simp⟩

/-- **Pushing along a signed relabelling is an isometry** of finitely supported cochains. -/
theorem normSq_pushCochain (T : S ≃ S) (ε : S → ℝ) (hε : ∀ c, ε c = 1 ∨ ε c = -1)
    (β : S →₀ ℝ) : normSq (pushCochain T ε β) = normSq β := by
  classical
  have hsupp : (pushCochain T ε β).support = β.support.map T.toEmbedding := by
    ext d
    simp only [Finsupp.mem_support_iff, mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hd
      refine ⟨T.symm d, ?_, by simp⟩
      have := pushCochain_apply T ε β (T.symm d)
      rw [T.apply_symm_apply] at this
      rw [this] at hd
      exact right_ne_zero_of_mul hd
    · rintro ⟨c, hc, rfl⟩
      rw [pushCochain_apply]
      rcases hε c with h | h <;> simp [h, hc]
  simp only [normSq, Finsupp.sum, hsupp, sum_map, Equiv.coe_toEmbedding, pushCochain_apply]
  refine sum_congr rfl fun c _ ↦ ?_
  rcases hε c with h | h <;> simp [h]

/-- Disjointly supported cochains: the squared norm of the sum is the sum of the squared norms. -/
theorem normSq_add_of_disjoint {β β' : S →₀ ℝ} (h : Disjoint β.support β'.support) :
    normSq (β + β') = normSq β + normSq β' := by
  classical
  simp only [normSq]
  rw [Finsupp.sum_add_index_of_disjoint h]

/-- **The squared norm of a sum of cochains with pairwise disjoint supports** is the sum of the
squared norms. -/
theorem normSq_sum_of_pairwise_disjoint {κ : Type*} (s : Finset κ) (β : κ → S →₀ ℝ)
    (h : (s : Set κ).PairwiseDisjoint fun i ↦ (β i).support) :
    normSq (∑ i ∈ s, β i) = ∑ i ∈ s, normSq (β i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normSq]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, normSq_add_of_disjoint, ih
      (h.subset (by simp [Set.subset_insert]))]
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy hxy
    subst hxy
    obtain ⟨b, hb, hxb⟩ : ∃ b ∈ s, x ∈ (β b).support := by
      by_contra hne
      push Not at hne
      have : (∑ i ∈ s, β i) x = 0 := by
        rw [Finsupp.finsetSum_apply]
        exact sum_eq_zero fun b hb ↦ Finsupp.notMem_support_iff.1 (hne b hb)
      exact (Finsupp.mem_support_iff.1 hy) this
    have hab : a ≠ b := fun hab ↦ ha (hab ▸ hb)
    exact Finset.disjoint_left.1 (h (by simp) (by simp [hb]) hab) hx hxb

/-- **The product of exponentials of pairings is the exponential of the pairing with the sum.** -/
theorem exp_sum_pairing {κ : Type*} (s : Finset κ) (β : κ → S →₀ ℝ) (F : S → ℝ) :
    ∏ i ∈ s, Real.exp (pairing (β i) F) = Real.exp (pairing (∑ i ∈ s, β i) F) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, pairing_add_left, Real.exp_add, ih]

end Push

end RandomField
