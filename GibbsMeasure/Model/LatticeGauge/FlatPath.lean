/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Path
import Mathlib.Tactic.Group

/-!
# Transports of flat gauge fields

A gauge field `U : LatticeLink X ι → G`, `G` any group, is **flat** if every plaquette holonomy
is `1`. On a commutative lattice its transports are then invariant under rearranging the steps
of a path (`pathHolonomy_eq_of_perm_of_flat`): exchanging two adjacent steps changes the
transport by a conjugate of a square holonomy, which is `1`. Consequently the transport along
every word that closes in `ℤ^ι`, i.e. has as many steps forward as backward in each direction,
is `1` (`pathHolonomy_eq_one_of_flat`): rearrange it so that a step meets its reverse, and cancel.
This is the discrete form of the statement that a flat connection has trivial holonomy along
contractible loops, without any condition on the topology of `X` (a torus included): the
hypothesis is on the word, not on the loop in `X`.

This is the exact counterpart of the small-field bound `norm_pathHolonomy_sub_le_of_perm`
(`LatticeGauge.SmallField`), whose proof is followed.

The ends of paths are read in `ℤ^ι`: additive maps commute with path ends (`map_pathEnd`), so on
`ι → R` with the unit steps (`ℤ^ι`, a torus `(ℤ/n)^ι`) a path ends at its start plus the image of
its end in `ℤ^ι` (`pathEnd_single_eq_add`, `pathEnd_single_eq_of_pathEnd_eq`).
-/

@[expose] public section

open Function

namespace LatticeGauge

variable {X ι G : Type*} [Group G] [AddCommGroup X] {e : ι → X} {U : LatticeLink X ι → G}

/-- **Rotating a closed path conjugates its transport.** -/
theorem pathHolonomy_rotate_eq (U : LatticeLink X ι → G) {x : X}
    {w₁ w₂ : List (ι × Bool)} (h : pathEnd e x (w₁ ++ w₂) = x) :
    pathHolonomy e U (pathEnd e x w₁) (w₂ ++ w₁) =
      (pathHolonomy e U x w₁)⁻¹ * pathHolonomy e U x (w₁ ++ w₂) * pathHolonomy e U x w₁ := by
  rw [pathHolonomy_append, pathHolonomy_append, ← pathEnd_append, h]
  group

/-- The `μ`-coordinate of the end of a path in `ℤ^ι` is its start plus the signed number of steps
along `μ`. -/
theorem pathEnd_single_apply [DecidableEq ι] (y : ι → ℤ) (w : List (ι × Bool)) (μ : ι) :
    pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) y w μ =
      y μ + (w.map fun s ↦ if s.1 = μ then (if s.2 then (1 : ℤ) else -1) else 0).sum := by
  induction w generalizing y with
  | nil => simp
  | cons s w ih =>
    rw [pathEnd_cons, ih, List.map_cons, List.sum_cons]
    obtain ⟨ν, c⟩ := s
    by_cases hν : ν = μ
    · subst hν
      cases c <;> simp [stepTarget] <;> ring
    · cases c <;> simp [stepTarget, Ne.symm hν, hν]

/-- **Additive maps commute with path ends**: `f (end of w from x) = end of w from f x` for the
steps `f ∘ e`. -/
theorem map_pathEnd {Y : Type*} [AddCommGroup Y] (f : X →+ Y) (x : X) (w : List (ι × Bool)) :
    f (pathEnd e x w) = pathEnd (f ∘ e) (f x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    rw [pathEnd_cons, pathEnd_cons, ih]
    obtain ⟨μ, _ | _⟩ := s <;> simp [stepTarget]

/-- On `ι → R` with the unit steps, the end of a path is its start plus the image of its end in
`ℤ^ι`: paths are read in `ℤ^ι` (a torus `(ℤ/n)^ι` included). -/
theorem pathEnd_single_eq_add [DecidableEq ι] {R : Type*} [AddCommGroupWithOne R] (x : ι → R)
    (w : List (ι × Bool)) :
    pathEnd (Pi.single · 1) x w =
      x + fun ν ↦ ((pathEnd (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) 0 w ν : ℤ) : R) := by
  have h := map_pathEnd (e := fun μ ↦ (Pi.single μ 1 : ι → ℤ))
    (AddMonoidHom.compLeft (Int.castAddHom R) ι) 0 w
  have he : (AddMonoidHom.compLeft (Int.castAddHom R) ι) ∘ (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) =
      (Pi.single · 1) := by
    funext μ ν
    by_cases h : ν = μ
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  rw [he, map_zero] at h
  have h0 : pathEnd (Pi.single · (1 : R)) (0 : ι → R) w =
      (w.map fun s ↦ if s.2 then (Pi.single s.1 1 : ι → R) else -Pi.single s.1 1).sum := by
    rw [pathEnd_eq_add_sum, zero_add]
  rw [pathEnd_eq_add_sum, ← h0, ← h]
  rfl

/-- Two words with the same end in `ℤ^ι` have the same end on `ι → R` from every start. -/
theorem pathEnd_single_eq_of_pathEnd_eq [DecidableEq ι] {R : Type*} [AddCommGroupWithOne R]
    {w w' : List (ι × Bool)}
    (h : pathEnd (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) 0 w =
      pathEnd (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) 0 w') (x : ι → R) :
    pathEnd (Pi.single · 1) x w = pathEnd (Pi.single · 1) x w' := by
  rw [pathEnd_single_eq_add x w, pathEnd_single_eq_add x w', h]

variable [LinearOrder ι]

/-- A field with trivial plaquette holonomies has trivial square holonomies in every pair of
directions. -/
theorem squareHolonomy_eq_one_of_flat (hU : ∀ p : LatticePlaquette X ι, plaquetteHolonomy e U p = 1)
    (x : X) (μ ν : ι) : squareHolonomy e U x μ ν = 1 := by
  rcases lt_trichotomy μ ν with h | rfl | h
  · exact hU ⟨x, μ, ν, h⟩
  · simp [squareHolonomy]
  · rw [squareHolonomy_swap]
    exact inv_eq_one.mpr (hU ⟨x, ν, μ, h⟩)

/-- **Two steps of a flat field commute.** -/
theorem pathHolonomy_pair_eq_of_flat
    (hU : ∀ p : LatticePlaquette X ι, plaquetteHolonomy e U p = 1) (x : X) (a b : ι × Bool) :
    pathHolonomy e U x [a, b] = pathHolonomy e U x [b, a] := by
  obtain ⟨α, s⟩ := a
  obtain ⟨β, t⟩ := b
  have hsq : ∀ z (μ ν : ι), pathHolonomy e U z [(μ, true), (ν, true), (μ, false), (ν, false)] = 1 :=
    fun z μ ν ↦ by rw [← squareHolonomy_eq_pathHolonomy, squareHolonomy_eq_one_of_flat hU]
  have hloop : pathHolonomy e U x ([(α, s), (β, t)] ++ FreeGroup.invRev [(β, t), (α, s)]) = 1 := by
    have hw : [(α, s), (β, t)] ++ FreeGroup.invRev [(β, t), (α, s)] =
        [(α, s), (β, t), (α, !s), (β, !t)] := by
      simp [FreeGroup.invRev]
    rw [hw]
    cases s <;> cases t <;> simp only [Bool.not_false, Bool.not_true]
    · -- backward, backward: a rotation of the square at `x - e α - e β`
      have h := pathHolonomy_rotate_eq (e := e) U (x := x - e α - e β)
        (w₁ := [(α, true), (β, true)]) (w₂ := [(α, false), (β, false)])
        (by simp [stepTarget]; abel)
      have hz : pathEnd e (x - e α - e β) [(α, true), (β, true)] = x := by
        simp [stepTarget]; abel
      rw [hz] at h
      simp only [List.cons_append, List.nil_append] at h
      rw [h, hsq]
      group
    · have h := pathHolonomy_rotate_eq (e := e) U (x := x - e α)
        (w₁ := [(β, true), (α, true), (β, false)]) (w₂ := [(α, false)])
        (by simp [stepTarget]; abel)
      have hz : pathEnd e (x - e α) [(β, true), (α, true), (β, false)] = x := by
        simp [stepTarget]; abel
      rw [hz] at h
      simp only [List.cons_append, List.nil_append] at h
      rw [h, hsq]
      group
    · have h := pathHolonomy_rotate_eq (e := e) U (x := x - e β)
        (w₁ := [(β, true)]) (w₂ := [(α, true), (β, false), (α, false)])
        (by simp [stepTarget]; abel)
      have hz : pathEnd e (x - e β) [(β, true)] = x := by simp [stepTarget]
      rw [hz] at h
      simp only [List.cons_append, List.nil_append] at h
      rw [h, hsq]
      group
    · exact hsq x α β
  have hend : pathEnd e x [(α, s), (β, t)] = pathEnd e x [(β, t), (α, s)] :=
    pathEnd_eq_of_perm (List.Perm.swap _ _ []) x
  rw [pathHolonomy_append_invRev U hend] at hloop
  exact mul_inv_eq_one.mp hloop

/-- **Moving one step past a word** does not change the transport of a flat field. -/
theorem pathHolonomy_cons_eq_append_of_flat
    (hU : ∀ p : LatticePlaquette X ι, plaquetteHolonomy e U p = 1) (a : ι × Bool)
    (w : List (ι × Bool)) (x : X) :
    pathHolonomy e U x (a :: w) = pathHolonomy e U x (w ++ [a]) := by
  induction w generalizing x with
  | nil => simp
  | cons b w ih =>
    have hend : pathEnd e x [a, b] = pathEnd e x [b, a] :=
      pathEnd_eq_of_perm (List.Perm.swap b a []) x
    have h₁ : pathHolonomy e U x (a :: b :: w) = pathHolonomy e U x (b :: a :: w) := by
      rw [show a :: b :: w = [a, b] ++ w from rfl, show b :: a :: w = [b, a] ++ w from rfl,
        pathHolonomy_append, pathHolonomy_append, ← hend, pathHolonomy_pair_eq_of_flat hU]
    rw [h₁, pathHolonomy_cons U x b (a :: w), ih, ← pathHolonomy_cons]
    rfl

/-- **Rearranging the steps of a path does not change the transport of a flat field.** -/
theorem pathHolonomy_eq_of_perm_of_flat
    (hU : ∀ p : LatticePlaquette X ι, plaquetteHolonomy e U p = 1) {w w' : List (ι × Bool)}
    (h : w.Perm w') (x : X) : pathHolonomy e U x w = pathHolonomy e U x w' := by
  induction w generalizing w' x with
  | nil => rw [← List.Perm.nil_eq h]
  | cons a w ih =>
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (h.subset List.mem_cons_self)
    have hw : w.Perm (l₁ ++ l₂) := (h.trans List.perm_middle).cons_inv
    have hend : pathEnd e x (a :: l₁) = pathEnd e x (l₁ ++ [a]) :=
      pathEnd_eq_of_perm (List.perm_append_comm (l₁ := [a]) (l₂ := l₁)) x
    rw [pathHolonomy_cons U x a w, ih hw, ← pathHolonomy_cons,
      show a :: (l₁ ++ l₂) = (a :: l₁) ++ l₂ from rfl,
      show l₁ ++ a :: l₂ = (l₁ ++ [a]) ++ l₂ by simp, pathHolonomy_append, pathHolonomy_append,
      ← hend, pathHolonomy_cons_eq_append_of_flat hU]

/-- **A flat field has trivial transport along every word that closes in `ℤ^ι`**, i.e. with as
many steps forward as backward in each direction. -/
theorem pathHolonomy_eq_one_of_flat
    (hU : ∀ p : LatticePlaquette X ι, plaquetteHolonomy e U p = 1) {w : List (ι × Bool)}
    (hw : pathEnd (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) 0 w = 0) (x : X) :
    pathHolonomy e U x w = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, w.length = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing w x with
  | _ k ih =>
  rcases w with _ | ⟨⟨μ, b⟩, rest⟩
  · rfl
  -- the reverse of the first step occurs later
  have hmem : (μ, !b) ∈ rest := by
    by_contra hnot
    have hsum := congrFun hw μ
    rw [pathEnd_single_apply, List.map_cons, List.sum_cons] at hsum
    simp only [Pi.zero_apply, zero_add, ite_true] at hsum
    have hterm : ∀ s ∈ rest, (if s.1 = μ then (if s.2 then (1 : ℤ) else -1) else 0) =
        if s.1 = μ then (if b then 1 else -1) else 0 := by
      intro s hs
      obtain ⟨ν, c⟩ := s
      by_cases hν : ν = μ
      · subst hν
        have hc : c = b := by
          by_contra hcb
          exact hnot (by rwa [show (ν, !b) = (ν, c) by cases b <;> cases c <;> simp_all])
        rw [hc]
      · simp [hν]
    rw [List.map_congr_left hterm] at hsum
    have hnp : ∀ l : List ℤ, (∀ y ∈ l, y ≤ 0) → l.sum ≤ 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        have h₁ := hl a List.mem_cons_self
        have h₂ := ih fun y hy ↦ hl y (List.mem_cons_of_mem a hy)
        rw [List.sum_cons]
        omega
    cases b
    · have : (rest.map fun s : ι × Bool ↦
          if s.1 = μ then (if false = true then (1 : ℤ) else -1) else 0).sum ≤ 0 :=
        hnp _ (fun y hy ↦ by
          obtain ⟨s, -, rfl⟩ := List.mem_map.1 hy
          split_ifs <;> simp_all)
      simp at hsum this
      omega
    · have : 0 ≤ (rest.map fun s : ι × Bool ↦
          if s.1 = μ then (if true = true then (1 : ℤ) else -1) else 0).sum :=
        List.sum_nonneg (fun y hy ↦ by
          obtain ⟨s, -, rfl⟩ := List.mem_map.1 hy
          split_ifs <;> simp_all)
      simp at hsum this
      omega
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
  have hperm : ((μ, b) :: (l₁ ++ (μ, !b) :: l₂)).Perm ((μ, b) :: (μ, !b) :: (l₁ ++ l₂)) :=
    List.perm_middle.cons _
  have hc := pathHolonomy_append_cons_cons_not (e := e) U x [] (l₁ ++ l₂) (μ, b)
  simp only [List.nil_append] at hc
  rw [pathHolonomy_eq_of_perm_of_flat hU hperm, hc]
  refine ih (l₁ ++ l₂).length ?_ ?_ x rfl
  · simp only [List.length_cons, List.length_append] at hk ⊢
    omega
  · rw [pathEnd_eq_of_perm hperm, pathEnd_cons, pathEnd_cons] at hw
    rwa [stepTarget_stepTarget_not] at hw

end LatticeGauge
