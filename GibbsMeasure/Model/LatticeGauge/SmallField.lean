/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Renormalization
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Transports along rearranged paths, and small plaquettes in the domain of the block average

Let a gauge field with values in the unitaries of a C⋆-algebra have every plaquette holonomy
within `δ` of `1`. On a commutative lattice, two steps from a site span a square, so exchanging
them changes the transport by a conjugate of a plaquette holonomy or of its inverse: by at most
`δ` (`norm_pathHolonomy_pair_sub_le`, and locally `norm_pathHolonomy_pair_sub_le_of_near`, which
reads only the plaquettes at the four corners below the site; the loop of the two orders is a rotation of the boundary
of the square, `pathHolonomy_rotate`). Moving one step past a word of length `k` costs at most
`k δ` (`norm_pathHolonomy_cons_sub_append_le`), and any rearrangement of a word of length `k`
at most `k² δ` (`norm_pathHolonomy_sub_le_of_perm`): a discrete non-abelian Stokes bound.

**Small plaquettes lie in the domain of the block average.** The loop of the double-contour
average through the site `y + n` of a block of side `L` compares the path `Γ` followed by `L`
steps along `μ` with its rearrangement, `L` steps along `μ` followed by the other contour `Γ'`
(`norm_pathHolonomy_blockLoopWord_sub_one_le`); its length is at most `(d + 1) L`. Hence if
`((d + 1) L)² ε < 1`, every field with plaquette holonomies within `ε` of `1` has all these
loops within `1` of the unit, hence spectrum in the slit plane:
`smallPlaquetteSet e ε ⊆ blockAverageDomain e L y μ`
(`smallPlaquetteSet_subset_blockAverageDomain`, and on the torus
`smallPlaquetteSet_subset_torusBlockAverageDomain`). On these fields the block average and the
renormalization transformation are continuous, by `continuousOn_blockAverage`. Likewise the
contours of one family carry transports within `(d L)² δ` of each other
(`norm_pathHolonomy_sub_le_of_mem_contourFamily`): the family of an averaged contour variable
has small diameter. The distance of a plaquette holonomy to `1` is gauge invariant
(`norm_plaquetteHolonomy_gaugeTransform_sub_one`).
-/

@[expose] public section

open Function Complex Set

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

section Rearrange

variable [AddCommGroup X] {e : ι → X}

/-- **Rotating a closed path conjugates its transport.** -/
theorem pathHolonomy_rotate {G : Type*} [Group G] (U : LatticeLink X ι → G) {x : X}
    {w₁ w₂ : List (ι × Bool)} (h : pathEnd e x (w₁ ++ w₂) = x) :
    pathHolonomy e U (pathEnd e x w₁) (w₂ ++ w₁) =
      (pathHolonomy e U x w₁)⁻¹ * pathHolonomy e U x (w₁ ++ w₂) * pathHolonomy e U x w₁ := by
  rw [pathHolonomy_append, pathHolonomy_append, ← pathEnd_append, h]
  group

omit [AddCommGroup X] in
/-- **The plaquettes are gauge invariant in norm**: `‖U^u(∂p) - 1‖ = ‖U(∂p) - 1‖`, the gauge
transform conjugating the plaquette holonomy by `u` at its base point. -/
theorem norm_plaquetteHolonomy_gaugeTransform_sub_one [AddCommSemigroup X] [LT ι]
    (u : X → unitary A) (U : LatticeLink X ι → unitary A) (p : LatticePlaquette X ι) :
    ‖((plaquetteHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) p :
        unitary A) : A) - 1‖ = ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ := by
  rw [plaquetteHolonomy_gaugeTransform]
  have h := CStarRing.norm_coe_unitary_inv_mul_mul_sub_one (u p.site)⁻¹ (plaquetteHolonomy e U p)
  rwa [inv_inv] at h

variable [LinearOrder ι] {U : LatticeLink X ι → unitary A} {δ : ℝ}

/-- A square holonomy at `x` is within `δ` of `1` if every plaquette holonomy at `x` is. -/
theorem norm_squareHolonomy_sub_one_le_of_site {x : X}
    (hU : ∀ p : LatticePlaquette X ι, p.site = x →
      ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ δ) {α β : ι} (h : α ≠ β) :
    ‖((squareHolonomy e U x α β : unitary A) : A) - 1‖ ≤ δ := by
  rcases h.lt_or_gt with h | h
  · exact hU ⟨x, α, β, h⟩ rfl
  · rw [squareHolonomy_swap e U x β α, CStarRing.norm_coe_unitary_inv_sub_one]
    exact hU ⟨x, β, α, h⟩ rfl

/-- A square holonomy is within `δ` of `1` if every plaquette holonomy is. -/
theorem norm_squareHolonomy_sub_one_le
    (hU : ∀ p : LatticePlaquette X ι, ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ δ)
    (x : X) {α β : ι} (h : α ≠ β) :
    ‖((squareHolonomy e U x α β : unitary A) : A) - 1‖ ≤ δ :=
  norm_squareHolonomy_sub_one_le_of_site (fun p _ ↦ hU p) h

theorem norm_pathHolonomy_rotate_square_sub_one_le {z : X}
    (hU : ∀ p : LatticePlaquette X ι, p.site = z →
      ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ δ)
    {α β : ι} (h : α ≠ β) {w₁ w₂ : List (ι × Bool)}
    (hw : w₁ ++ w₂ = [(α, true), (β, true), (α, false), (β, false)]) :
    ‖((pathHolonomy e U (pathEnd e z w₁) (w₂ ++ w₁) : unitary A) : A) - 1‖ ≤ δ := by
  rw [pathHolonomy_rotate U (by rw [hw, pathEnd_square]),
    CStarRing.norm_coe_unitary_inv_mul_mul_sub_one, hw, ← squareHolonomy_eq_pathHolonomy]
  exact norm_squareHolonomy_sub_one_le_of_site hU h

/-- **Exchanging two steps, locally**: the transport from `x` changes by at most `δ` if the
plaquettes at `x`, `x - e α`, `x - e β` and `x - e α - e β` (`α`, `β` the directions of the
steps) are within `δ` of `1`. -/
theorem norm_pathHolonomy_pair_sub_le_of_near (hδ : 0 ≤ δ) (x : X) (s t : ι × Bool)
    (hU : ∀ p : LatticePlaquette X ι,
      p.site = x ∨ p.site = x - e s.1 ∨ p.site = x - e t.1 ∨ p.site = x - e s.1 - e t.1 →
        ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ δ) :
    ‖((pathHolonomy e U x [s, t] : unitary A) : A) - pathHolonomy e U x [t, s]‖ ≤ δ := by
  obtain ⟨α, a⟩ := s
  obtain ⟨β, b⟩ := t
  by_cases hαβ : α = β
  · subst hαβ
    by_cases hab : a = b
    · subst hab
      simpa using hδ
    · have hb : b = !a := by cases a <;> cases b <;> simp_all
      subst hb
      have h₁ : pathHolonomy e U x [(α, a), (α, !a)] = 1 := by
        rw [pathHolonomy_cons, pathHolonomy_singleton, stepTransport_stepTarget_not, mul_inv_cancel]
      have h₂ : pathHolonomy e U x [(α, !a), (α, a)] = 1 := by
        have h := stepTransport_stepTarget_not (e := e) U x (α, !a)
        simp only [Bool.not_not] at h
        rw [pathHolonomy_cons, pathHolonomy_singleton, h, mul_inv_cancel]
      simpa [h₁, h₂] using hδ
  · rw [CStarRing.norm_coe_unitary_sub, ← pathHolonomy_append_invRev U
      (pathEnd_eq_of_perm (List.Perm.swap (β, b) (α, a) []) x)]
    have hw : [(α, a), (β, b)] ++ FreeGroup.invRev [(β, b), (α, a)] =
        [(α, a), (β, b), (α, !a), (β, !b)] := by
      simp [FreeGroup.invRev]
    rw [hw]
    cases a <;> cases b <;> simp only [Bool.not_false, Bool.not_true]
    · have h := norm_pathHolonomy_rotate_square_sub_one_le (z := x - e α - e β)
        (fun p hp ↦ hU p (Or.inr (Or.inr (Or.inr hp)))) hαβ
        (w₁ := [(α, true), (β, true)]) (w₂ := [(α, false), (β, false)]) rfl
      have hz : pathEnd e (x - e α - e β) [(α, true), (β, true)] = x := by
        simp [stepTarget]
        abel
      simpa [hz] using h
    · have h := norm_pathHolonomy_rotate_square_sub_one_le (z := x - e α)
        (fun p hp ↦ hU p (Or.inr (Or.inl hp))) (Ne.symm hαβ)
        (w₁ := [(β, true), (α, true), (β, false)]) (w₂ := [(α, false)]) rfl
      have hz : pathEnd e (x - e α) [(β, true), (α, true), (β, false)] = x := by
        simp [stepTarget]
        abel
      simpa [hz] using h
    · have h := norm_pathHolonomy_rotate_square_sub_one_le (z := x - e β)
        (fun p hp ↦ hU p (Or.inr (Or.inr (Or.inl hp)))) (Ne.symm hαβ)
        (w₁ := [(β, true)]) (w₂ := [(α, true), (β, false), (α, false)]) rfl
      have hz : pathEnd e (x - e β) [(β, true)] = x := by
        simp [stepTarget]
      simpa [hz] using h
    · have h := norm_pathHolonomy_rotate_square_sub_one_le (z := x)
        (fun p hp ↦ hU p (Or.inl hp)) hαβ
        (w₁ := []) (w₂ := [(α, true), (β, true), (α, false), (β, false)]) rfl
      simpa using h

/-- **Exchanging two steps** changes the transport by at most one plaquette deviation. -/
theorem norm_pathHolonomy_pair_sub_le
    (hU : ∀ p : LatticePlaquette X ι, ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ δ)
    (hδ : 0 ≤ δ) (x : X) (s t : ι × Bool) :
    ‖((pathHolonomy e U x [s, t] : unitary A) : A) - pathHolonomy e U x [t, s]‖ ≤ δ :=
  norm_pathHolonomy_pair_sub_le_of_near hδ x s t fun p _ ↦ hU p

/-- **Moving one step past a word** of length `k` changes the transport by at most `k δ`. -/
theorem norm_pathHolonomy_cons_sub_append_le
    (hU : ∀ p : LatticePlaquette X ι, ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ δ)
    (hδ : 0 ≤ δ) (a : ι × Bool) (w : List (ι × Bool)) (x : X) :
    ‖((pathHolonomy e U x (a :: w) : unitary A) : A) - pathHolonomy e U x (w ++ [a])‖ ≤
      w.length * δ := by
  induction w generalizing x with
  | nil => simp
  | cons b w ih =>
    have h₁ : ‖((pathHolonomy e U x (a :: b :: w) : unitary A) : A) -
        pathHolonomy e U x (b :: a :: w)‖ ≤ δ := by
      have hend : pathEnd e x [a, b] = pathEnd e x [b, a] :=
        pathEnd_eq_of_perm (List.Perm.swap b a []) x
      rw [show a :: b :: w = [a, b] ++ w from rfl, show b :: a :: w = [b, a] ++ w from rfl,
        pathHolonomy_append, pathHolonomy_append, ← hend]
      have h := CStarRing.norm_coe_unitary_mul_mul_sub 1
        (pathHolonomy e U (pathEnd e x [a, b]) w) (pathHolonomy e U x [a, b])
        (pathHolonomy e U x [b, a])
      simp only [one_mul] at h
      rw [h]
      exact norm_pathHolonomy_pair_sub_le hU hδ x a b
    have h₂ : ‖((pathHolonomy e U x (b :: a :: w) : unitary A) : A) -
        pathHolonomy e U x (b :: (w ++ [a]))‖ ≤ w.length * δ := by
      rw [pathHolonomy_cons U x b (a :: w), pathHolonomy_cons U x b (w ++ [a])]
      have h := CStarRing.norm_coe_unitary_mul_mul_sub (stepTransport e U x b) 1
        (pathHolonomy e U (stepTarget e x b) (a :: w))
        (pathHolonomy e U (stepTarget e x b) (w ++ [a]))
      simp only [mul_one] at h
      rw [h]
      exact ih _
    calc ‖((pathHolonomy e U x (a :: b :: w) : unitary A) : A) -
          pathHolonomy e U x (b :: w ++ [a])‖
        ≤ δ + w.length * δ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)
      _ = (b :: w).length * δ := by simp only [List.length_cons]; push_cast; ring

/-- **A discrete non-abelian Stokes bound**: rearranging the steps of a word of length `k`
changes the transport by at most `k² δ`. -/
theorem norm_pathHolonomy_sub_le_of_perm
    (hU : ∀ p : LatticePlaquette X ι, ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ δ)
    (hδ : 0 ≤ δ) {w w' : List (ι × Bool)} (h : w.Perm w') (x : X) :
    ‖((pathHolonomy e U x w : unitary A) : A) - pathHolonomy e U x w'‖ ≤ w.length ^ 2 * δ := by
  induction w generalizing w' x with
  | nil =>
    rw [← List.Perm.nil_eq h]
    simp
  | cons a w ih =>
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (h.subset List.mem_cons_self)
    have hw : w.Perm (l₁ ++ l₂) := (h.trans List.perm_middle).cons_inv
    have h₁ : ‖((pathHolonomy e U x (a :: w) : unitary A) : A) -
        pathHolonomy e U x (a :: (l₁ ++ l₂))‖ ≤ w.length ^ 2 * δ := by
      rw [pathHolonomy_cons U x a w, pathHolonomy_cons U x a (l₁ ++ l₂)]
      have h := CStarRing.norm_coe_unitary_mul_mul_sub (stepTransport e U x a) 1
        (pathHolonomy e U (stepTarget e x a) w) (pathHolonomy e U (stepTarget e x a) (l₁ ++ l₂))
      simp only [mul_one] at h
      rw [h]
      exact ih hw _
    have h₂ : ‖((pathHolonomy e U x (a :: (l₁ ++ l₂)) : unitary A) : A) -
        pathHolonomy e U x (l₁ ++ a :: l₂)‖ ≤ w.length * δ := by
      have hend : pathEnd e x (a :: l₁) = pathEnd e x (l₁ ++ [a]) :=
        pathEnd_eq_of_perm (List.perm_append_comm (l₁ := [a]) (l₂ := l₁)) x
      rw [show a :: (l₁ ++ l₂) = (a :: l₁) ++ l₂ from rfl,
        show l₁ ++ a :: l₂ = (l₁ ++ [a]) ++ l₂ by simp, pathHolonomy_append, pathHolonomy_append,
        ← hend]
      have h := CStarRing.norm_coe_unitary_mul_mul_sub 1
        (pathHolonomy e U (pathEnd e x (a :: l₁)) l₂) (pathHolonomy e U x (a :: l₁))
        (pathHolonomy e U x (l₁ ++ [a]))
      simp only [one_mul] at h
      rw [h]
      have hl : (l₁.length : ℝ) ≤ w.length := by
        have := hw.length_eq
        simp only [List.length_append] at this
        exact_mod_cast (by omega : l₁.length ≤ w.length)
      exact (norm_pathHolonomy_cons_sub_append_le hU hδ a l₁ x).trans
        (mul_le_mul_of_nonneg_right hl hδ)
    calc ‖((pathHolonomy e U x (a :: w) : unitary A) : A) - pathHolonomy e U x (l₁ ++ a :: l₂)‖
        ≤ w.length ^ 2 * δ + w.length * δ :=
          (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)
      _ ≤ (a :: w).length ^ 2 * δ := by
          simp only [List.length_cons]
          push_cast
          nlinarith [hδ, (Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)]

end Rearrange

/-! ### Small plaquettes and the block average -/

section Block

variable [AddCommGroup X] [LinearOrder ι] [Fintype ι] {e : ι → X}
  {U : LatticeLink X ι → unitary A} {δ : ℝ}

theorem perm_of_mem_contourFamily {n : ι → ℤ} {Γ Γ' : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily n) (hΓ' : Γ' ∈ contourFamily n) : Γ.Perm Γ' := by
  obtain ⟨o, ho, ho', rfl⟩ := mem_contourFamily.1 hΓ
  obtain ⟨o', ho₁, ho₁', rfl⟩ := mem_contourFamily.1 hΓ'
  exact List.Perm.flatMap_right _
    ((List.perm_ext_iff_of_nodup ho ho₁).2 fun μ ↦ by simp [ho' μ, ho₁' μ])

/-- The contours of a block of side `L` have at most `d L` steps. -/
theorem length_le_of_mem_contourFamily {L : ℕ} {n : ι → ℤ} (hn : n ∈ blockOffsets L)
    {Γ : List (ι × Bool)} (hΓ : Γ ∈ contourFamily n) : Γ.length ≤ Fintype.card ι * L := by
  obtain ⟨o, ho, ho', rfl⟩ := mem_contourFamily.1 hΓ
  have hp : o.Perm (Finset.univ : Finset ι).toList :=
    (List.perm_ext_iff_of_nodup ho (Finset.nodup_toList _)).2 fun μ ↦ by simp [ho' μ]
  rw [length_axialWord, (hp.map _).sum_eq, Finset.sum_map_toList]
  have hb (μ : ι) : (n μ).natAbs ≤ L := by
    obtain ⟨h₁, h₂⟩ := mem_blockOffsets.1 hn μ
    omega
  calc ∑ μ, (n μ).natAbs ≤ ∑ _μ : ι, L := Finset.sum_le_sum fun μ _ ↦ hb μ
    _ = Fintype.card ι * L := by simp

/-- **The contours of one family carry close transports for small plaquettes**: two contours
of a block of side `L` with the same offset have transports within `(d L)² δ`: the family of an
averaged contour variable has diameter at most `(d L)² δ`, the hypothesis of
`NormedSpace.eventually_unitaryExpBarycenter`. -/
theorem norm_pathHolonomy_sub_le_of_mem_contourFamily
    (hU : ∀ p : LatticePlaquette X ι, ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ δ)
    (hδ : 0 ≤ δ) {L : ℕ} {n : ι → ℤ} (hn : n ∈ blockOffsets L) {Γ Γ' : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily n) (hΓ' : Γ' ∈ contourFamily n) (y : X) :
    ‖((pathHolonomy e U y Γ : unitary A) : A) - pathHolonomy e U y Γ'‖ ≤
      ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ := by
  refine (norm_pathHolonomy_sub_le_of_perm hU hδ (perm_of_mem_contourFamily hΓ hΓ') y).trans ?_
  gcongr
  exact_mod_cast length_le_of_mem_contourFamily hn hΓ

/-- **The loops of the double-contour average are close to `1` for small plaquettes**: the loop
through `y + n` built on the contours `Γ`, `Γ'` is within `(|Γ| + L)² δ` of `1`. -/
theorem norm_pathHolonomy_blockLoopWord_sub_one_le
    (hU : ∀ p : LatticePlaquette X ι, ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ δ)
    (hδ : 0 ≤ δ) {L : ℕ} {μ : ι} {n : ι → ℤ} {Γ Γ' : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily n) (hΓ' : Γ' ∈ contourFamily n) (y : X) :
    ‖((pathHolonomy e U y (blockLoopWord L μ Γ Γ') : unitary A) : A) - 1‖ ≤
      (Γ.length + L) ^ 2 * δ := by
  set R := List.replicate L (μ, true)
  have hperm : (Γ ++ R).Perm (R ++ Γ') :=
    List.perm_append_comm.trans ((perm_of_mem_contourFamily hΓ hΓ').append_left R)
  have hword : blockLoopWord L μ Γ Γ' = (Γ ++ R) ++ FreeGroup.invRev (R ++ Γ') := by
    simp [blockLoopWord, R, FreeGroup.invRev_append]
  rw [hword, pathHolonomy_append_invRev U (pathEnd_eq_of_perm hperm y),
    ← CStarRing.norm_coe_unitary_sub]
  have h := norm_pathHolonomy_sub_le_of_perm hU hδ hperm y
  simpa [R] using h

/-- **Small plaquettes lie in the domain of the block average**: if `((d + 1) L)² ε < 1`, every
field whose plaquette holonomies are within `ε` of `1` has every loop of the double-contour
average on the coarse link from `y` within `1` of the unit. -/
theorem smallPlaquetteSet_subset_blockAverageDomain {ε : ℝ} (hε : 0 < ε) {L : ℕ}
    (hL : (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * ε < 1) (y : X) (μ : ι) :
    smallPlaquetteSet e ε ⊆ blockAverageDomain (A := A) e L y μ := by
  intro U hU n hn Γ hΓ Γ' hΓ'
  apply spectrum_subset_slitPlane_of_norm_sub_one_lt
  have hlen : ((Γ.length + L : ℕ) : ℝ) ≤ ((Fintype.card ι + 1) * L : ℕ) := by
    have := length_le_of_mem_contourFamily hn hΓ
    exact_mod_cast (by nlinarith : Γ.length + L ≤ (Fintype.card ι + 1) * L)
  calc ‖((pathHolonomy e U y (blockLoopWord L μ Γ Γ') : unitary A) : A) - 1‖
      ≤ (Γ.length + L) ^ 2 * ε :=
        norm_pathHolonomy_blockLoopWord_sub_one_le (fun p ↦ (hU p).le) hε.le hΓ hΓ' y
    _ ≤ (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * ε := by
        gcongr
        exact_mod_cast hlen
    _ < 1 := hL

/-- **Small plaquettes lie in the domain of the block-averaging map of the torus.** -/
theorem smallPlaquetteSet_subset_torusBlockAverageDomain {ε : ℝ} (hε : 0 < ε) {L N : ℕ}
    (hL : (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * ε < 1) :
    smallPlaquetteSet (Pi.single · (1 : ZMod (L * N))) ε ⊆
      torusBlockAverageDomain (ι := ι) (A := A) L N :=
  fun _ hU ↦ mem_iInter.2 fun _ ↦ smallPlaquetteSet_subset_blockAverageDomain hε hL _ _ hU

end Block

end LatticeGauge
