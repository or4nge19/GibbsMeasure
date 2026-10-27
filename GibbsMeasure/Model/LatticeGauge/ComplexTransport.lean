/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AveragePlaquette

/-!
# Transports of complexified gauge fields

The analyticity statements of T. Bałaban, CMP 98 (1985), 17, Proposition 4 and CMP 102 (1985),
277, concern complexified configurations: fields with values in the units `Aˣ` of a
C⋆-algebra (for `A = M_n(ℂ)`, the group `GL(n, ℂ) = G^c`), not only in the unitaries. A unit has
no norm `1`, so the estimates of `SmallField.lean` and `AveragePlaquette.lean` for unitary fields
carry factors `K` bounding the norms of the links and of their inverses. This file proves them.

* `norm_pathHolonomy_units_le`: a transport along `w` and its inverse have norm at most `K^{|w|}`.
* `norm_squareHolonomy_units_sub_one_le_of_site`, `norm_pathHolonomy_units_pair_sub_le_of_near`:
  **exchanging two steps** changes the transport by at most `K¹² δ` if the four plaquettes at
  the corner are within `δ` of `1`.
* `norm_pathHolonomy_units_cons_sub_append_le`: **moving one step past a word** `w` changes the
  transport by at most `|w| K^{|w|} δ` if every exchange along the way costs at most `δ`.
* `norm_baseAxial_units_sub_one_le`: **the axial gauge from a site** (Bałaban's gauge
  `V₀ = V^{v₀}` of the proof of Proposition 1, the complex gauge transformations of `G^c`): its
  link `⟨x, μ⟩` is within `|x - y| K^{2|x - y| + 13} δ` of `1` if the plaquettes within
  `|x - y| + 1` of `y` are within `δ` of `1`. For unitary fields (`K = 1`) this is
  `norm_baseAxial_sub_one_le` up to the constant of the exchanges.
-/

@[expose] public section

open Complex

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-! ### Norms of transports -/

section Bounds

variable [AddGroup X] {e : ι → X} {U : LatticeLink X ι → Aˣ} {K : ℝ}

theorem norm_stepTransport_units_le
    (hK : ∀ l, ‖((U l : Aˣ) : A)‖ ≤ K ∧ ‖(((U l)⁻¹ : Aˣ) : A)‖ ≤ K) (x : X) (s : ι × Bool) :
    ‖((stepTransport e U x s : Aˣ) : A)‖ ≤ K ∧
      ‖(((stepTransport e U x s)⁻¹ : Aˣ) : A)‖ ≤ K := by
  obtain ⟨μ, _ | _⟩ := s
  · simp only [stepTransport, Bool.false_eq_true, ↓reduceIte, inv_inv]
    exact (hK _).symm
  · simpa [stepTransport] using hK _

/-- **A transport and its inverse have norm at most `K^{|w|}`** if every link and its inverse have
norm at most `K ≥ 1`. -/
theorem norm_pathHolonomy_units_le (hK1 : 1 ≤ K)
    (hK : ∀ l, ‖((U l : Aˣ) : A)‖ ≤ K ∧ ‖(((U l)⁻¹ : Aˣ) : A)‖ ≤ K) (x : X)
    (w : List (ι × Bool)) :
    ‖((pathHolonomy e U x w : Aˣ) : A)‖ ≤ K ^ w.length ∧
      ‖(((pathHolonomy e U x w)⁻¹ : Aˣ) : A)‖ ≤ K ^ w.length := by
  induction w generalizing x with
  | nil => simpa using norm_one_le_one (A := A)
  | cons s w ih =>
    obtain ⟨h1, h2⟩ := norm_stepTransport_units_le (e := e) hK x s
    obtain ⟨h3, h4⟩ := ih (stepTarget e x s)
    have hKn : 0 ≤ K ^ w.length := pow_nonneg (zero_le_one.trans hK1) _
    rw [pathHolonomy_cons, List.length_cons, pow_succ]
    constructor
    · rw [Units.val_mul]
      calc ‖((stepTransport e U x s : Aˣ) : A) * pathHolonomy e U (stepTarget e x s) w‖
          ≤ ‖((stepTransport e U x s : Aˣ) : A)‖ *
              ‖((pathHolonomy e U (stepTarget e x s) w : Aˣ) : A)‖ := norm_mul_le _ _
        _ ≤ K * K ^ w.length := mul_le_mul h1 h3 (norm_nonneg _) (zero_le_one.trans hK1)
        _ = K ^ w.length * K := mul_comm _ _
    · rw [mul_inv_rev, Units.val_mul]
      calc ‖(((pathHolonomy e U (stepTarget e x s) w)⁻¹ : Aˣ) : A) *
            (((stepTransport e U x s)⁻¹ : Aˣ) : A)‖
          ≤ ‖(((pathHolonomy e U (stepTarget e x s) w)⁻¹ : Aˣ) : A)‖ *
              ‖(((stepTransport e U x s)⁻¹ : Aˣ) : A)‖ := norm_mul_le _ _
        _ ≤ K ^ w.length * K := mul_le_mul h4 h2 (norm_nonneg _) hKn

end Bounds

/-! ### Units near `1` -/

section Units

omit [CStarAlgebra A] in
/-- `‖g - h‖ ≤ ‖g h⁻¹ - 1‖ ‖h‖` for units. -/
theorem norm_units_sub_le [NormedRing A] (g h : Aˣ) :
    ‖(g : A) - h‖ ≤ ‖((g * h⁻¹ : Aˣ) : A) - 1‖ * ‖(h : A)‖ := by
  have e : (g : A) - h = (((g * h⁻¹ : Aˣ) : A) - 1) * h := by
    rw [sub_mul, Units.val_mul, mul_assoc, Units.inv_mul, mul_one, one_mul]
  rw [e]
  exact norm_mul_le _ _

omit [CStarAlgebra A] in
/-- `‖g h⁻¹ - 1‖ ≤ ‖g - h‖ ‖h⁻¹‖` for units. -/
theorem norm_units_mul_inv_sub_one_le [NormedRing A] (g h : Aˣ) :
    ‖((g * h⁻¹ : Aˣ) : A) - 1‖ ≤ ‖(g : A) - h‖ * ‖((h⁻¹ : Aˣ) : A)‖ := by
  have e : ((g * h⁻¹ : Aˣ) : A) - 1 = ((g : A) - h) * ((h⁻¹ : Aˣ) : A) := by
    rw [sub_mul, Units.val_mul, Units.mul_inv]
  rw [e]
  exact norm_mul_le _ _

omit [CStarAlgebra A] in
/-- **Conjugation of a unit near `1`**: `‖g⁻¹ h g - 1‖ ≤ ‖g⁻¹‖ ‖h - 1‖ ‖g‖`. -/
theorem norm_units_conj_sub_one_le [NormedRing A] (g h : Aˣ) :
    ‖((g⁻¹ * h * g : Aˣ) : A) - 1‖ ≤ ‖((g⁻¹ : Aˣ) : A)‖ * ‖(h : A) - 1‖ * ‖(g : A)‖ := by
  have e : ((g⁻¹ * h * g : Aˣ) : A) - 1 = ((g⁻¹ : Aˣ) : A) * ((h : A) - 1) * g := by
    rw [mul_sub, sub_mul, Units.val_mul, Units.val_mul, mul_one, Units.inv_mul]
  rw [e]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

omit [CStarAlgebra A] in
/-- `‖h⁻¹ - 1‖ ≤ ‖h⁻¹‖ ‖h - 1‖`. -/
theorem norm_units_inv_sub_one_le [NormedRing A] (h : Aˣ) :
    ‖((h⁻¹ : Aˣ) : A) - 1‖ ≤ ‖((h⁻¹ : Aˣ) : A)‖ * ‖(h : A) - 1‖ := by
  have e : ((h⁻¹ : Aˣ) : A) - 1 = -(((h⁻¹ : Aˣ) : A) * ((h : A) - 1)) := by
    rw [mul_sub, Units.inv_mul, mul_one, neg_sub]
  rw [e, norm_neg]
  exact norm_mul_le _ _

end Units

/-! ### Exchanging steps -/

section Swap

variable [AddCommGroup X] {e : ι → X} {U : LatticeLink X ι → Aˣ} {K δ : ℝ}

/-- **Moving one step past a word, for complexified fields**: if exchanging the step `a` with
the `k`-th letter of `w`, at the site reached by the first `k` letters, changes the transport by
at most `δ`, and every link and its inverse have norm at most `K ≥ 1`, then moving `a` past `w`
changes the transport by at most `|w| K^{|w|} δ`. -/
theorem norm_pathHolonomy_units_cons_sub_append_le (hK1 : 1 ≤ K)
    (hK : ∀ l, ‖((U l : Aˣ) : A)‖ ≤ K ∧ ‖(((U l)⁻¹ : Aˣ) : A)‖ ≤ K) (hδ : 0 ≤ δ)
    (a : ι × Bool) (w : List (ι × Bool)) (x : X)
    (h : ∀ (k : ℕ) (hk : k < w.length),
      ‖((pathHolonomy e U (pathEnd e x (w.take k)) [a, w[k]] : Aˣ) : A) -
        pathHolonomy e U (pathEnd e x (w.take k)) [w[k], a]‖ ≤ δ) :
    ‖((pathHolonomy e U x (a :: w) : Aˣ) : A) - pathHolonomy e U x (w ++ [a])‖ ≤
      w.length * K ^ w.length * δ := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  induction w generalizing x with
  | nil => simp
  | cons b w ih =>
    have h₁ : ‖((pathHolonomy e U x (a :: b :: w) : Aˣ) : A) -
        pathHolonomy e U x (b :: a :: w)‖ ≤ δ * K ^ w.length := by
      have hend : pathEnd e x [a, b] = pathEnd e x [b, a] :=
        pathEnd_eq_of_perm (List.Perm.swap b a []) x
      rw [show a :: b :: w = [a, b] ++ w from rfl, show b :: a :: w = [b, a] ++ w from rfl,
        pathHolonomy_append, pathHolonomy_append, ← hend, Units.val_mul, Units.val_mul, ← sub_mul]
      have h0 := h 0 (by simp)
      simp only [List.getElem_cons_zero, List.take_zero, pathEnd_nil] at h0
      exact (norm_mul_le _ _).trans (mul_le_mul h0
        (norm_pathHolonomy_units_le (e := e) hK1 hK _ w).1 (norm_nonneg _) hδ)
    have h₂ : ‖((pathHolonomy e U x (b :: a :: w) : Aˣ) : A) -
        pathHolonomy e U x (b :: (w ++ [a]))‖ ≤ K * (w.length * K ^ w.length * δ) := by
      rw [pathHolonomy_cons U x b (a :: w), pathHolonomy_cons U x b (w ++ [a]), Units.val_mul,
        Units.val_mul, ← mul_sub]
      refine (norm_mul_le _ _).trans (mul_le_mul (norm_stepTransport_units_le hK x b).1
        (ih _ fun k hk ↦ ?_) (norm_nonneg _) hK0)
      have hk' := h (k + 1) (by simp [hk])
      simp only [List.getElem_cons_succ, List.take_succ_cons, pathEnd_cons] at hk'
      exact hk'
    have hKw : K ^ w.length ≤ K ^ (w.length + 1) := pow_le_pow_right₀ hK1 (Nat.le_succ _)
    calc ‖((pathHolonomy e U x (a :: b :: w) : Aˣ) : A) -
          pathHolonomy e U x (b :: w ++ [a])‖
        ≤ δ * K ^ w.length + K * (w.length * K ^ w.length * δ) :=
          (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)
      _ ≤ (b :: w).length * K ^ (b :: w).length * δ := by
          simp only [List.length_cons]
          push_cast
          have e₁ : K * (w.length * K ^ w.length * δ) = w.length * K ^ (w.length + 1) * δ := by
            rw [pow_succ]; ring
          rw [e₁]
          nlinarith [mul_le_mul_of_nonneg_right hKw hδ]

variable [LinearOrder ι]

/-- A square holonomy at `x` is within `K⁴ δ` of `1` if every plaquette holonomy at `x` is within
`δ` of `1`. -/
theorem norm_squareHolonomy_units_sub_one_le_of_site (hK1 : 1 ≤ K)
    (hK : ∀ l, ‖((U l : Aˣ) : A)‖ ≤ K ∧ ‖(((U l)⁻¹ : Aˣ) : A)‖ ≤ K) {x : X}
    (hU : ∀ p : LatticePlaquette X ι, p.site = x →
      ‖((plaquetteHolonomy e U p : Aˣ) : A) - 1‖ ≤ δ) (hδ : 0 ≤ δ) {α β : ι} (h : α ≠ β) :
    ‖((squareHolonomy e U x α β : Aˣ) : A) - 1‖ ≤ K ^ 4 * δ := by
  have hK4 : 1 ≤ K ^ 4 := one_le_pow₀ hK1
  rcases h.lt_or_gt with h | h
  · exact (hU ⟨x, α, β, h⟩ rfl).trans (le_mul_of_one_le_left hδ hK4)
  · rw [squareHolonomy_swap e U x β α]
    have hinv : ‖(((squareHolonomy e U x β α)⁻¹ : Aˣ) : A)‖ ≤ K ^ 4 := by
      have h4 := (norm_pathHolonomy_units_le (e := e) hK1 hK x
        [(β, true), (α, true), (β, false), (α, false)]).2
      rw [← squareHolonomy_eq_pathHolonomy] at h4
      simpa using h4
    refine (norm_units_inv_sub_one_le _).trans ?_
    exact mul_le_mul hinv (hU ⟨x, β, α, h⟩ rfl) (norm_nonneg _) (by positivity)

/-- **Rotating a square word**: a cyclic rotation of the boundary of a square has transport within
`K¹⁰ δ` of `1` if the plaquettes at the corner of the square are within `δ` of `1`. -/
theorem norm_pathHolonomy_units_rotate_square_sub_one_le (hK1 : 1 ≤ K)
    (hK : ∀ l, ‖((U l : Aˣ) : A)‖ ≤ K ∧ ‖(((U l)⁻¹ : Aˣ) : A)‖ ≤ K) {z : X}
    (hU : ∀ p : LatticePlaquette X ι, p.site = z →
      ‖((plaquetteHolonomy e U p : Aˣ) : A) - 1‖ ≤ δ) (hδ : 0 ≤ δ)
    {α β : ι} (h : α ≠ β) {w₁ w₂ : List (ι × Bool)} (hlen : w₁.length ≤ 3)
    (hw : w₁ ++ w₂ = [(α, true), (β, true), (α, false), (β, false)]) :
    ‖((pathHolonomy e U (pathEnd e z w₁) (w₂ ++ w₁) : Aˣ) : A) - 1‖ ≤ K ^ 10 * δ := by
  rw [pathHolonomy_rotate U (by rw [hw, pathEnd_square])]
  refine (norm_units_conj_sub_one_le _ _).trans ?_
  have hsq := norm_squareHolonomy_units_sub_one_le_of_site hK1 hK hU hδ h
  rw [squareHolonomy_eq_pathHolonomy, ← hw] at hsq
  obtain ⟨hg, hginv⟩ := norm_pathHolonomy_units_le (e := e) hK1 hK z w₁
  have hK3 : K ^ w₁.length ≤ K ^ 3 := pow_le_pow_right₀ hK1 hlen
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  calc ‖(((pathHolonomy e U z w₁)⁻¹ : Aˣ) : A)‖ *
        ‖((pathHolonomy e U z (w₁ ++ w₂) : Aˣ) : A) - 1‖ *
        ‖((pathHolonomy e U z w₁ : Aˣ) : A)‖
      ≤ K ^ 3 * (K ^ 4 * δ) * K ^ 3 := by
        gcongr
        · exact hginv.trans hK3
        · exact hg.trans hK3
    _ = K ^ 10 * δ := by ring

/-- **Exchanging two steps, locally, for complexified fields**: the transport from `x` changes by
at most `K¹² δ` if the plaquettes at `x`, `x - e α`, `x - e β` and `x - e α - e β` are within `δ`
of `1`. -/
theorem norm_pathHolonomy_units_pair_sub_le_of_near (hK1 : 1 ≤ K)
    (hK : ∀ l, ‖((U l : Aˣ) : A)‖ ≤ K ∧ ‖(((U l)⁻¹ : Aˣ) : A)‖ ≤ K) (hδ : 0 ≤ δ) (x : X)
    (s t : ι × Bool)
    (hU : ∀ p : LatticePlaquette X ι,
      p.site = x ∨ p.site = x - e s.1 ∨ p.site = x - e t.1 ∨ p.site = x - e s.1 - e t.1 →
        ‖((plaquetteHolonomy e U p : Aˣ) : A) - 1‖ ≤ δ) :
    ‖((pathHolonomy e U x [s, t] : Aˣ) : A) - pathHolonomy e U x [t, s]‖ ≤ K ^ 12 * δ := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have h12 : 0 ≤ K ^ 12 * δ := by positivity
  obtain ⟨α, a⟩ := s
  obtain ⟨β, b⟩ := t
  by_cases hαβ : α = β
  · subst hαβ
    by_cases hab : a = b
    · subst hab
      simpa using h12
    · have hb : b = !a := by cases a <;> cases b <;> simp_all
      subst hb
      have h₁ : pathHolonomy e U x [(α, a), (α, !a)] = 1 := by
        rw [pathHolonomy_cons, pathHolonomy_singleton, stepTransport_stepTarget_not, mul_inv_cancel]
      have h₂ : pathHolonomy e U x [(α, !a), (α, a)] = 1 := by
        have h := stepTransport_stepTarget_not (e := e) U x (α, !a)
        simp only [Bool.not_not] at h
        rw [pathHolonomy_cons, pathHolonomy_singleton, h, mul_inv_cancel]
      simpa [h₁, h₂] using h12
  · refine (norm_units_sub_le _ _).trans ?_
    rw [← pathHolonomy_append_invRev U (pathEnd_eq_of_perm (List.Perm.swap (β, b) (α, a) []) x)]
    have hw : [(α, a), (β, b)] ++ FreeGroup.invRev [(β, b), (α, a)] =
        [(α, a), (β, b), (α, !a), (β, !b)] := by
      simp [FreeGroup.invRev]
    rw [hw]
    have hts := (norm_pathHolonomy_units_le (e := e) hK1 hK x [(β, b), (α, a)]).1
    simp only [List.length_cons, List.length_nil] at hts
    have hrot : ‖((pathHolonomy e U x [(α, a), (β, b), (α, !a), (β, !b)] : Aˣ) : A) - 1‖ ≤
        K ^ 10 * δ := by
      cases a <;> cases b <;> simp only [Bool.not_false, Bool.not_true]
      · have h := norm_pathHolonomy_units_rotate_square_sub_one_le hK1 hK (z := x - e α - e β)
          (fun p hp ↦ hU p (Or.inr (Or.inr (Or.inr hp)))) hδ hαβ
          (w₁ := [(α, true), (β, true)]) (w₂ := [(α, false), (β, false)]) (by simp) rfl
        have hz : pathEnd e (x - e α - e β) [(α, true), (β, true)] = x := by
          simp [stepTarget]
          abel
        simpa [hz] using h
      · have h := norm_pathHolonomy_units_rotate_square_sub_one_le hK1 hK (z := x - e α)
          (fun p hp ↦ hU p (Or.inr (Or.inl hp))) hδ (Ne.symm hαβ)
          (w₁ := [(β, true), (α, true), (β, false)]) (w₂ := [(α, false)]) (by simp) rfl
        have hz : pathEnd e (x - e α) [(β, true), (α, true), (β, false)] = x := by
          simp [stepTarget]
          abel
        simpa [hz] using h
      · have h := norm_pathHolonomy_units_rotate_square_sub_one_le hK1 hK (z := x - e β)
          (fun p hp ↦ hU p (Or.inr (Or.inr (Or.inl hp)))) hδ (Ne.symm hαβ)
          (w₁ := [(β, true)]) (w₂ := [(α, true), (β, false), (α, false)]) (by simp) rfl
        have hz : pathEnd e (x - e β) [(β, true)] = x := by
          simp [stepTarget]
        simpa [hz] using h
      · have h := norm_pathHolonomy_units_rotate_square_sub_one_le hK1 hK (z := x)
          (fun p hp ↦ hU p (Or.inl hp)) hδ hαβ
          (w₁ := []) (w₂ := [(α, true), (β, true), (α, false), (β, false)]) (by simp) rfl
        simpa using h
    calc ‖((pathHolonomy e U x [(α, a), (β, b), (α, !a), (β, !b)] : Aˣ) : A) - 1‖ *
          ‖((pathHolonomy e U x [(β, b), (α, a)] : Aˣ) : A)‖
        ≤ K ^ 10 * δ * K ^ 2 := mul_le_mul hrot hts (norm_nonneg _) (by positivity)
      _ = K ^ 12 * δ := by ring

end Swap

/-! ### The axial gauge from a site, for complexified fields -/

section BaseAxial

variable [Fintype ι] [LinearOrder ι] {M : ℕ} [NeZero M] {U : LatticeLink (ι → ZMod M) ι → Aˣ}
  {K δ : ℝ}

/-- **Moving a step past a word near `y`, for complexified fields**: if the plaquettes within
`m + 1` of `y` are within `δ` of `1`, a word `P ++ a :: w` from `y` of length at most `m` changes
its transport by at most `|w| K^{|w| + 12} δ` when `a` is moved to the end of `w`. -/
theorem norm_pathHolonomy_units_move_le_of_near (hK1 : 1 ≤ K)
    (hK : ∀ l, ‖((U l : Aˣ) : A)‖ ≤ K ∧ ‖(((U l)⁻¹ : Aˣ) : A)‖ ≤ K) (hδ : 0 ≤ δ)
    (y : ι → ZMod M) {m : ℝ} (P : List (ι × Bool)) (a : ι × Bool) (w : List (ι × Bool))
    (hP : (P.length : ℝ) + w.length ≤ m)
    (hp : ∀ p : LatticePlaquette (ι → ZMod M) ι, torusDist p.site y ≤ m + 1 →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Aˣ) : A) - 1‖ ≤ δ) :
    ‖((pathHolonomy (Pi.single · 1) U (pathEnd (Pi.single · 1) y P) (a :: w) : Aˣ) : A) -
        pathHolonomy (Pi.single · 1) U (pathEnd (Pi.single · 1) y P) (w ++ [a])‖ ≤
      w.length * K ^ w.length * (K ^ 12 * δ) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  refine norm_pathHolonomy_units_cons_sub_append_le hK1 hK (by positivity) a w _ fun k hk ↦ ?_
  set z := pathEnd (Pi.single · (1 : ZMod M)) (pathEnd (Pi.single · 1) y P) (w.take k)
  have hz : torusDist z y ≤ P.length + k := by
    have h₁ := torusDist_pathEnd_le (pathEnd (Pi.single · (1 : ZMod M)) y P) (w.take k)
    have h₂ := torusDist_pathEnd_le y P
    rw [List.length_take] at h₁
    have h₃ : ((min k w.length : ℕ) : ℝ) ≤ k := by exact_mod_cast min_le_left _ _
    linarith [torusDist_triangle z (pathEnd (Pi.single · (1 : ZMod M)) y P) y]
  have hk' : (P.length : ℝ) + k + 2 ≤ m + 1 := by
    have : (k : ℝ) + 1 ≤ w.length := by exact_mod_cast hk
    linarith
  refine norm_pathHolonomy_units_pair_sub_le_of_near hK1 hK hδ z a w[k] fun p hp' ↦ hp p ?_
  have h₁ := torusDist_sub_single_le z a.1
  have h₂ := torusDist_sub_single_le z (w[k]).1
  have h₃ := torusDist_sub_single_le (z - Pi.single a.1 1) (w[k]).1
  have t₁ := torusDist_triangle (z - Pi.single a.1 1) z y
  have t₂ := torusDist_triangle (z - Pi.single (w[k]).1 1) z y
  have t₃ := torusDist_triangle (z - Pi.single a.1 1 - Pi.single (w[k]).1 1)
    (z - Pi.single a.1 1) y
  beta_reduce at hp'
  rcases hp' with hp' | hp' | hp' | hp' <;> rw [hp'] <;> linarith

omit [Fintype ι] [NeZero M] in
/-- Moving a step at the end of a common prefix. -/
theorem norm_pathHolonomy_units_prefix_sub_le (y : ι → ZMod M) (P w₁ w₂ : List (ι × Bool)) :
    ‖((pathHolonomy (Pi.single · 1) U y (P ++ w₁) : Aˣ) : A) -
        pathHolonomy (Pi.single · 1) U y (P ++ w₂)‖ ≤
      ‖((pathHolonomy (Pi.single · 1) U y P : Aˣ) : A)‖ *
        ‖((pathHolonomy (Pi.single · 1) U (pathEnd (Pi.single · 1) y P) w₁ : Aˣ) : A) -
          pathHolonomy (Pi.single · 1) U (pathEnd (Pi.single · 1) y P) w₂‖ := by
  rw [pathHolonomy_append, pathHolonomy_append, Units.val_mul, Units.val_mul, ← mul_sub]
  exact norm_mul_le _ _

/-- **The links of the axial gauge from `y` are near `1`, for complexified fields**: if every link
and its inverse have norm at most `K ≥ 1`, the plaquettes within `|x - y| + 1` of `y` are within
`δ` of `1`, `|x - y| ≤ R` and the coordinate `μ` of `x` does not reach the seam of the torus,
then the link `⟨x, μ⟩` of `baseAxial U y` is within `R K^{2R + 13} δ` of `1`. -/
theorem norm_baseAxial_units_sub_one_le (hK1 : 1 ≤ K)
    (hK : ∀ l, ‖((U l : Aˣ) : A)‖ ≤ K ∧ ‖(((U l)⁻¹ : Aˣ) : A)‖ ≤ K) (hδ : 0 ≤ δ)
    (y x : ι → ZMod M) (μ : ι) {R : ℕ} (hxR : torusDist x y ≤ R)
    (hp : ∀ p : LatticePlaquette (ι → ZMod M) ι, torusDist p.site y ≤ torusDist x y + 1 →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Aˣ) : A) - 1‖ ≤ δ)
    (hwrap : 2 * ((x μ - y μ).valMinAbs + 1) ≤ M) :
    ‖((baseAxial U y ⟨x, μ⟩ : Aˣ) : A) - 1‖ ≤ R * K ^ (2 * R + 13) * δ := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  set o := (Finset.univ : Finset ι).toList with ho_def
  have ho : o.Nodup := Finset.nodup_toList _
  obtain ⟨o₁, o₂, ho₁₂⟩ := List.append_of_mem (Finset.mem_toList.2 (Finset.mem_univ μ))
  have hμ' : μ ∉ o₁ ++ o₂ := by
    have h := ho
    rw [ho_def, ho₁₂, List.nodup_middle, List.nodup_cons] at h
    exact h.1
  set n := Abelian.torusOffset y x with hn
  have hsplit (m : ι → ℤ) : axialWord o m = axialWord o₁ m ++
      (List.replicate (m μ).natAbs (μ, decide (0 ≤ m μ)) ++ axialWord o₂ m) := by
    rw [ho_def, ho₁₂, axialWord_append]
    simp only [axialWord, List.flatMap_cons]
  have hc₁ : axialWord o₁ (n + Pi.single μ 1) = axialWord o₁ n :=
    axialWord_congr fun κ hκ ↦ by
      have : κ ≠ μ := fun h ↦ hμ' (List.mem_append_left _ (h ▸ hκ))
      simp [Pi.single_eq_of_ne this]
  have hc₂ : axialWord o₂ (n + Pi.single μ 1) = axialWord o₂ n :=
    axialWord_congr fun κ hκ ↦ by
      have : κ ≠ μ := fun h ↦ hμ' (List.mem_append_right _ (h ▸ hκ))
      simp [Pi.single_eq_of_ne this]
  have hn' : Abelian.torusOffset y (x + Pi.single μ 1) = n + Pi.single μ 1 :=
    Abelian.torusOffset_add_single y x μ hwrap
  have hend : pathEnd (Pi.single · 1) y (axialWord o n) = x :=
    Abelian.pathEnd_axialWord_torusOffset y x
  have hlen : ((axialWord o n).length : ℝ) = torusDist x y :=
    Abelian.length_axialWord_torusOffset y x
  set A₁ := axialWord o₁ n
  set A₂ := axialWord o₂ n
  -- the link of the axial gauge
  have hV : baseAxial U y ⟨x, μ⟩ =
      pathHolonomy (Pi.single · 1) U y (axialWord o n ++ [(μ, true)]) *
        (pathHolonomy (Pi.single · 1) U y (axialWord o (n + Pi.single μ 1)))⁻¹ := by
    rw [pathHolonomy_append, hend, pathHolonomy_singleton]
    simp only [baseAxial, gaugeTransform, baseFrame, LatticeLink.target, hn', stepTransport,
      ite_true]
    rfl
  have hm : (axialWord o n).length ≤ R := by
    have : ((axialWord o n).length : ℝ) ≤ R := hlen ▸ hxR
    exact_mod_cast this
  have hKR (j : ℕ) (hj : j ≤ R) : K ^ j ≤ K ^ R := pow_le_pow_right₀ hK1 hj
  rw [hV]
  refine (norm_units_mul_inv_sub_one_le _ _).trans ?_
  rcases le_or_gt 0 (n μ) with hnμ | hnμ
  · set P := A₁ ++ List.replicate (n μ).natAbs (μ, true)
    have hd : decide (0 ≤ n μ) = true := by simpa using hnμ
    have e₀ : axialWord o n = P ++ A₂ := by
      rw [hsplit n, hd, List.append_assoc]
    have e₁ : axialWord o (n + Pi.single μ 1) = P ++ (μ, true) :: A₂ := by
      have hd' : decide (0 ≤ (n + Pi.single μ 1 : ι → ℤ) μ) = true := by simp; omega
      have ha : ((n + Pi.single μ 1 : ι → ℤ) μ).natAbs = (n μ).natAbs + 1 := by simp; omega
      rw [hsplit, hc₁, hc₂, hd', ha, List.replicate_succ']
      simp [P]
    have hPA : (P.length : ℝ) + A₂.length ≤ torusDist x y := by
      rw [← hlen, e₀]
      simp only [List.length_append, Nat.cast_add, le_refl]
    have hPAR : P.length + A₂.length ≤ R := by
      have := hm; rw [e₀, List.length_append] at this; exact this
    -- `g - h = U(P) (U(A₂ ++ [μ]) - U(μ :: A₂))`
    have hgh : ‖((pathHolonomy (Pi.single · 1) U y (axialWord o n ++ [(μ, true)]) : Aˣ) : A) -
        pathHolonomy (Pi.single · 1) U y (axialWord o (n + Pi.single μ 1))‖ ≤
        K ^ P.length * (A₂.length * K ^ A₂.length * (K ^ 12 * δ)) := by
      have e₂ : axialWord o n ++ [(μ, true)] = P ++ (A₂ ++ [(μ, true)]) := by
        rw [e₀, List.append_assoc]
      rw [e₂, e₁]
      refine (norm_pathHolonomy_units_prefix_sub_le y P _ _).trans (mul_le_mul
        (norm_pathHolonomy_units_le (e := (Pi.single · (1 : ZMod M))) hK1 hK y P).1 ?_
        (norm_nonneg _) (by positivity))
      rw [norm_sub_rev]
      exact norm_pathHolonomy_units_move_le_of_near hK1 hK hδ y P (μ, true) A₂ hPA hp
    have hinv := (norm_pathHolonomy_units_le (e := (Pi.single · (1 : ZMod M))) hK1 hK y
      (axialWord o (n + Pi.single μ 1))).2
    rw [e₁] at hinv ⊢
    simp only [List.length_append, List.length_cons] at hinv
    have hA₂R : (A₂.length : ℝ) ≤ R := by exact_mod_cast (Nat.le_add_left _ _).trans hPAR
    calc ‖((pathHolonomy (Pi.single · 1) U y (axialWord o n ++ [(μ, true)]) : Aˣ) : A) -
          pathHolonomy (Pi.single · 1) U y (P ++ (μ, true) :: A₂)‖ *
          ‖(((pathHolonomy (Pi.single · 1) U y (P ++ (μ, true) :: A₂))⁻¹ : Aˣ) : A)‖
        ≤ K ^ P.length * (A₂.length * K ^ A₂.length * (K ^ 12 * δ)) *
            K ^ (P.length + (A₂.length + 1)) := by
          rw [← e₁]
          exact mul_le_mul hgh (e₁ ▸ hinv) (norm_nonneg _) (by positivity)
      _ = A₂.length * (K ^ (P.length + A₂.length) * K ^ (P.length + A₂.length) * K ^ 13) * δ := by
          ring
      _ ≤ R * (K ^ R * K ^ R * K ^ 13) * δ := by
          have hk := hKR _ hPAR
          have h0 : 0 ≤ K ^ (P.length + A₂.length) := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul hA₂R (mul_le_mul_of_nonneg_right
            (mul_le_mul hk hk h0 (by positivity)) (by positivity)) (by positivity)
            (by positivity)) hδ
      _ = R * K ^ (2 * R + 13) * δ := by ring
  · set P := A₁ ++ List.replicate ((n μ).natAbs - 1) (μ, false)
    have hd : decide (0 ≤ n μ) = false := by simpa using hnμ
    have e₀ : axialWord o n = P ++ (μ, false) :: A₂ := by
      have hrep : List.replicate (n μ).natAbs (μ, false) =
          List.replicate ((n μ).natAbs - 1) (μ, false) ++ [(μ, false)] := by
        rw [← List.replicate_succ']
        congr 1
        omega
      rw [hsplit n, hd, hrep]
      simp [P, A₁, A₂]
    have e₁ : axialWord o (n + Pi.single μ 1) = P ++ A₂ := by
      have hr : List.replicate ((n + Pi.single μ 1 : ι → ℤ) μ).natAbs
          (μ, decide (0 ≤ (n + Pi.single μ 1 : ι → ℤ) μ)) =
          List.replicate ((n μ).natAbs - 1) (μ, false) := by
        simp only [Pi.add_apply, Pi.single_eq_same]
        rcases eq_or_lt_of_le (show n μ + 1 ≤ 0 by omega) with h | h
        · rw [h, show (n μ).natAbs - 1 = 0 by omega]
          rfl
        · have hd' : decide (0 ≤ n μ + 1) = false := by simp; omega
          rw [hd', show (n μ + 1).natAbs = (n μ).natAbs - 1 by omega]
      rw [hsplit, hc₁, hc₂, hr]
      simp [P]
    have hPA : (P.length : ℝ) + A₂.length ≤ torusDist x y := by
      rw [← hlen, e₀]
      simp only [List.length_append, List.length_cons]
      push_cast
      linarith
    have hPAR : P.length + A₂.length + 1 ≤ R := by
      have := hm; rw [e₀, List.length_append, List.length_cons] at this; omega
    -- the cancelling pair `[(μ, false), (μ, true)]`
    set z := pathEnd (Pi.single · (1 : ZMod M)) y P
    have hpair (x' : ι → ZMod M) :
        pathHolonomy (Pi.single · 1) U x' [(μ, false), (μ, true)] = 1 := by
      have h := stepTransport_stepTarget_not (e := (Pi.single · (1 : ZMod M))) U x' (μ, false)
      simp only [Bool.not_false] at h
      rw [pathHolonomy_cons, pathHolonomy_singleton, h, mul_inv_cancel]
    have hgh : ‖((pathHolonomy (Pi.single · 1) U y (axialWord o n ++ [(μ, true)]) : Aˣ) : A) -
        pathHolonomy (Pi.single · 1) U y (axialWord o (n + Pi.single μ 1))‖ ≤
        K ^ P.length * (A₂.length * K ^ A₂.length * (K ^ 12 * δ) * K) := by
      have e₂ : pathHolonomy (Pi.single · 1) U y (axialWord o (n + Pi.single μ 1)) =
          pathHolonomy (Pi.single · 1) U y (P ++ ((A₂ ++ [(μ, false)]) ++ [(μ, true)])) := by
        rw [e₁, List.append_assoc A₂, List.singleton_append, pathHolonomy_append U y P,
          pathHolonomy_append U y P, pathHolonomy_append U _ A₂, hpair, mul_one]
      have e₃ : axialWord o n ++ [(μ, true)] = P ++ (((μ, false) :: A₂) ++ [(μ, true)]) := by
        rw [e₀, List.append_assoc]
      rw [e₂, e₃]
      refine (norm_pathHolonomy_units_prefix_sub_le y P _ _).trans ?_
      have hz : pathEnd (Pi.single · (1 : ZMod M)) z ((μ, false) :: A₂) =
          pathEnd (Pi.single · (1 : ZMod M)) z (A₂ ++ [(μ, false)]) :=
        pathEnd_eq_of_perm (List.perm_middle.trans (by simp)).symm z
      rw [pathHolonomy_append U z ((μ, false) :: A₂), pathHolonomy_append U z (A₂ ++ [(μ, false)]),
        ← hz, Units.val_mul, Units.val_mul, ← sub_mul]
      refine mul_le_mul (norm_pathHolonomy_units_le (e := (Pi.single · (1 : ZMod M))) hK1 hK y P).1
        ((norm_mul_le _ _).trans (mul_le_mul
          (norm_pathHolonomy_units_move_le_of_near hK1 hK hδ y P (μ, false) A₂ hPA hp)
          ((norm_pathHolonomy_units_le (e := (Pi.single · (1 : ZMod M))) hK1 hK _
            [(μ, true)]).1.trans_eq (by simp only [List.length_singleton, pow_one]))
          (norm_nonneg _) (by positivity))) (by positivity) (by positivity)
    have hinv := (norm_pathHolonomy_units_le (e := (Pi.single · (1 : ZMod M))) hK1 hK y
      (axialWord o (n + Pi.single μ 1))).2
    rw [e₁] at hinv
    simp only [List.length_append] at hinv
    calc ‖((pathHolonomy (Pi.single · 1) U y (axialWord o n ++ [(μ, true)]) : Aˣ) : A) -
          pathHolonomy (Pi.single · 1) U y (axialWord o (n + Pi.single μ 1))‖ *
          ‖(((pathHolonomy (Pi.single · 1) U y (axialWord o (n + Pi.single μ 1)))⁻¹ : Aˣ) : A)‖
        ≤ K ^ P.length * (A₂.length * K ^ A₂.length * (K ^ 12 * δ) * K) *
            K ^ (P.length + A₂.length) :=
          mul_le_mul hgh (e₁ ▸ hinv) (norm_nonneg _) (by positivity)
      _ = A₂.length * (K ^ (P.length + A₂.length) * K ^ (P.length + A₂.length) * K ^ 13) * δ := by
          ring
      _ ≤ R * (K ^ R * K ^ R * K ^ 13) * δ := by
          have hk := hKR (P.length + A₂.length) (by omega)
          have hA : (A₂.length : ℝ) ≤ R := by exact_mod_cast (by omega : A₂.length ≤ R)
          have h0 : 0 ≤ K ^ (P.length + A₂.length) := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul hA (mul_le_mul_of_nonneg_right
            (mul_le_mul hk hk h0 (by positivity)) (by positivity)) (by positivity)
            (by positivity)) hδ
      _ = R * K ^ (2 * R + 13) * δ := by ring

end BaseAxial

end LatticeGauge
