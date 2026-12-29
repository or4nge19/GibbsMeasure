/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumStep
public import GibbsMeasure.Model.LatticeGauge.RegularTwistJet

/-!
# CMP 99b (3.79) at two backgrounds: the transports and the contour potential

Said first: these are INGREDIENTS of CMP 99b (1985), (3.79) (extract B.md:319–327), not (3.79):
the print's `Q(exp (i B) V) - Q(V) = F₂(B)`, `|F₂(B) B'| ≤ O(1) sup |B| Q'' |B'|`, is about the
whole one-step average; here the two pieces of the carrier's one-step block-sum average
`Q^B(V) = q(V) - D(V̄) Λ(V)` (`stepBlockSumAverage`, a READING of the print's `Q(V)` over the
block average (0.4) of CMP 109) that are polynomial in the links are compared at two backgrounds:
the linearised transports `h_w(V)` and the contour potential `Λ(V)` of CMP 98 (111)–(112). On
Hermitian fields `Y`; no smallness of either background is assumed, and the bounds are LINEAR in the
difference of the two backgrounds on the links read, as (3.79) is linear in `B`.

* `norm_coe_pathHolonomy_sub_le_of_pathLinks`: `‖V₁(w) - V₀(w)‖ ≤ |w| β` if the links of `w` move
  by at most `β`;
* `norm_pathHolonomyDeriv_sub_le_of_pathLinks`: `‖h_w(V₁) Y - h_w(V₀) Y‖ ≤ |w| (|w| + 1) β η` for
  `‖Y‖ ≤ η`;
* `norm_stepContourPotential_sub_le_of_pathLinks`: `‖Λ(V₁) Y (z) - Λ(V₀) Y (z)‖ ≤
  d L (d L + 1) β η` if the links of the contours from the centre of the block of `z` move by at
  most `β`;
* `norm_coe_twistField_sub_le`, `norm_stepContourPotential_twistField_sub_le`: at
  `V₁ = exp (i B) V₀`, `‖V₁(l) - V₀(l)‖ ≤ ‖B(l)‖`, so the contour potential moves by at most
  `d L (d L + 1) η sup_{contours} ‖B‖`: the part of (3.79) carried by `Λ`, linear in `B`.

Not here: the root part `q(V)` (the derivative of the coordinate of the coarse link) and the
averaged link `V̄` at two backgrounds, through which the print's analyticity in `B` enters.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

section Path

variable {X : Type*} [AddGroup X] (e : ι → X)

/-- Said first: a fact of the transports of the carrier, at two backgrounds, with no smallness.

**A transport moves by at most the length times the move of its links**: if every link traversed
by the path `w` from `x` moves by at most `β` from `V₀` to `V₁`, the transport moves by at most
`|w| β`. -/
theorem norm_coe_pathHolonomy_sub_le_of_pathLinks {V₀ V₁ : LatticeLink X ι → unitary A} {β : ℝ}
    {x : X} {w : List (ι × Bool)}
    (h : ∀ l ∈ pathLinks e x w, ‖((V₁ l : unitary A) : A) - V₀ l‖ ≤ β) :
    ‖((pathHolonomy e V₁ x w : unitary A) : A) - pathHolonomy e V₀ x w‖ ≤ w.length * β := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    simp only [pathLinks_cons, List.mem_cons, forall_eq_or_imp] at h
    have h1 : ‖((stepTransport e V₁ x s : unitary A) : A) - stepTransport e V₀ x s‖ ≤ β := by
      obtain ⟨μ, _ | _⟩ := s
      · simp only [stepTransport, stepLink, Bool.false_eq_true, ite_false] at h ⊢
        rw [CStarRing.norm_coe_unitary_inv_sub_inv]
        exact h.1
      · simpa [stepTransport, stepLink] using h.1
    rw [pathHolonomy_cons, pathHolonomy_cons]
    refine (CStarRing.norm_coe_unitary_mul_sub_mul_le _ _ _ _).trans ?_
    have h2 := ih h.2
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Said first: a fact of the linearised transports of the carrier (the right-trivialised
derivatives of the transports, `pathHolonomyDeriv`), at two backgrounds, with no smallness.

**A linearised transport moves by at most `|w| (|w| + 1)` times the move of its links**: if every
link traversed by `w` from `x` moves by at most `β` from `V₀` to `V₁`, then for `‖Y‖ ≤ η`,
`‖h_w(V₁) Y - h_w(V₀) Y‖ ≤ |w| (|w| + 1) β η`. -/
theorem norm_pathHolonomyDeriv_sub_le_of_pathLinks {V₀ V₁ : LatticeLink X ι → unitary A}
    (Y : LatticeLink X ι → selfAdjoint A) {β η : ℝ} (hβ : 0 ≤ β) (hY : ∀ l, ‖Y l‖ ≤ η)
    {x : X} {w : List (ι × Bool)}
    (h : ∀ l ∈ pathLinks e x w, ‖((V₁ l : unitary A) : A) - V₀ l‖ ≤ β) :
    ‖pathHolonomyDeriv V₁ e Y x w - pathHolonomyDeriv V₀ e Y x w‖ ≤
      w.length * (w.length + 1) * β * η := by
  induction w generalizing x with
  | nil => simp [pathHolonomyDeriv]
  | cons s w ih =>
    have hη : 0 ≤ η := (norm_nonneg _).trans (hY ⟨x, s.1⟩)
    have h' := h
    simp only [pathLinks_cons, List.mem_cons, forall_eq_or_imp] at h'
    -- the step
    have hstep : ‖stepTransportDeriv V₁ e Y x s - stepTransportDeriv V₀ e Y x s‖ ≤ 2 * β * η := by
      obtain ⟨μ, _ | _⟩ := s
      · simp only [stepTransportDeriv, stepLink, Bool.false_eq_true, ite_false] at h' ⊢
        rw [neg_sub_neg, norm_sub_rev]
        refine (norm_unitaryConj_sub_unitaryConj_le _ _ _).trans ?_
        rw [CStarRing.norm_coe_unitary_inv_sub_inv]
        have hY' : ‖((Y ⟨x - e μ, μ⟩ : selfAdjoint A) : A)‖ ≤ η := hY _
        have := mul_le_mul h'.1 hY' (norm_nonneg _) hβ
        linarith
      · simp only [stepTransportDeriv, ↓reduceIte, sub_self, norm_zero]
        positivity
    -- the transport of the first step
    have hT : ‖((stepTransport e V₁ x s : unitary A) : A) - stepTransport e V₀ x s‖ ≤ β := by
      have := norm_coe_pathHolonomy_sub_le_of_pathLinks e (x := x) (w := [s]) (by
        intro l hl
        simp only [pathLinks_cons, pathLinks_nil, List.mem_singleton] at hl
        exact hl ▸ h'.1)
      simpa [pathHolonomy] using this
    have hrest := ih h'.2
    have hbound := norm_pathHolonomyDeriv_le V₀ e Y hY (stepTarget e x s) w
    set h₁ := pathHolonomyDeriv V₁ e Y (stepTarget e x s) w
    set h₀ := pathHolonomyDeriv V₀ e Y (stepTarget e x s) w
    have e1 : pathHolonomyDeriv V₁ e Y x (s :: w) - pathHolonomyDeriv V₀ e Y x (s :: w) =
        (stepTransportDeriv V₁ e Y x s - stepTransportDeriv V₀ e Y x s) +
          unitaryConj (stepTransport e V₁ x s) (h₁ - h₀) +
          (unitaryConj (stepTransport e V₁ x s) h₀ - unitaryConj (stepTransport e V₀ x s) h₀) := by
      simp only [pathHolonomyDeriv, h₁, h₀, map_sub]
      abel
    rw [e1]
    have hc := norm_unitaryConj_sub_unitaryConj_le (stepTransport e V₁ x s)
      (stepTransport e V₀ x s) h₀
    have hn : ‖unitaryConj (stepTransport e V₁ x s) (h₁ - h₀)‖ = ‖h₁ - h₀‖ :=
      norm_unitaryConj_apply _ _
    have hmul : 2 * ‖((stepTransport e V₁ x s : unitary A) : A) - stepTransport e V₀ x s‖ * ‖h₀‖ ≤
        2 * β * (w.length * η) := by
      have := mul_le_mul hT hbound (norm_nonneg _) hβ
      nlinarith
    calc ‖(stepTransportDeriv V₁ e Y x s - stepTransportDeriv V₀ e Y x s) +
          unitaryConj (stepTransport e V₁ x s) (h₁ - h₀) +
          (unitaryConj (stepTransport e V₁ x s) h₀ - unitaryConj (stepTransport e V₀ x s) h₀)‖
        ≤ ‖stepTransportDeriv V₁ e Y x s - stepTransportDeriv V₀ e Y x s‖ +
            ‖unitaryConj (stepTransport e V₁ x s) (h₁ - h₀)‖ +
            ‖unitaryConj (stepTransport e V₁ x s) h₀ - unitaryConj (stepTransport e V₀ x s) h₀‖ :=
          norm_add₃_le
      _ ≤ 2 * β * η + w.length * (w.length + 1) * β * η + 2 * β * (w.length * η) := by
          rw [hn]
          exact add_le_add (add_le_add hstep hrest) (hc.trans hmul)
      _ = (s :: w).length * ((s :: w).length + 1) * β * η := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring

end Path

/-- Said first: a fact of the carrier's twisted fields `exp (i B) V`, with no smallness. -/
theorem norm_coe_twistField_sub_le {X : Type*} (V : LatticeLink X ι → unitary A)
    (B : LatticeLink X ι → selfAdjoint A) (l : LatticeLink X ι) :
    ‖((twistField V B l : unitary A) : A) - V l‖ ≤ ‖B l‖ := by
  simp only [twistField, Submonoid.coe_mul]
  rw [← sub_one_mul, CStarRing.norm_mul_coe_unitary]
  exact Unitary.norm_expUnitary_sub_one_le _

section Contour

variable [Fintype ι] [LinearOrder ι] {L M : ℕ} [NeZero L]

/-- Said first: about the carrier's contour potential `stepContourPotential` (CMP 98 (1985), 17,
(111)–(112), over the contours of the carrier's contour choice), on Hermitian fields, at two
backgrounds with no smallness; an INGREDIENT of CMP 99b (3.79), not (3.79).

**The contour potential moves linearly with the background**: if the links of the contours from
the centre of the block of `z` move by at most `β` from `V₀` to `V₁`, then for `‖Y‖ ≤ η`,
`‖Λ(V₁) Y (z) - Λ(V₀) Y (z)‖ ≤ d L (d L + 1) β η`. -/
theorem norm_stepContourPotential_sub_le_of_pathLinks {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) {V₀ V₁ : LatticeLink (ι → ZMod (L * M)) ι → unitary A}
    {Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A} {β η : ℝ} (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hY : ∀ l, ‖Y l‖ ≤ η) (z : ι → ZMod M)
    (hlink : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
      ∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L M z) Γ,
        ‖((V₁ l : unitary A) : A) - V₀ l‖ ≤ β) :
    ‖(stepContourPotential F L M V₁ Y z : A) - (stepContourPotential F L M V₀ Y z : A)‖ ≤
      ((Fintype.card ι * L : ℕ) : ℝ) * (((Fintype.card ι * L : ℕ) : ℝ) + 1) * β * η := by
  set y := torusBlockCenter L M z
  have e : (stepContourPotential F L M V₁ Y z : A) - (stepContourPotential F L M V₀ Y z : A) =
      contourAverage F L fun _ Γ ↦ pathHolonomyDeriv V₁ (Pi.single · 1) Y y Γ -
        pathHolonomyDeriv V₀ (Pi.single · 1) Y y Γ := by
    simp only [stepContourPotential, LinearMap.coe_mk, AddHom.coe_mk]
    rw [contourAverage_sub]
  rw [e]
  refine norm_contourAverage_le hF fun n hn Γ hΓ ↦ ?_
  have hlen : (Γ.length : ℝ) ≤ ((Fintype.card ι * L : ℕ) : ℝ) := by
    exact_mod_cast length_le_of_mem_contourFamily hn ((hF n).2 hΓ)
  refine (norm_pathHolonomyDeriv_sub_le_of_pathLinks (Pi.single · 1) Y hβ hY
    (hlink n hn Γ hΓ)).trans ?_
  have hβη : 0 ≤ β * η := mul_nonneg hβ hη
  have h0 : (0 : ℝ) ≤ Γ.length := Nat.cast_nonneg _
  have hm : (Γ.length : ℝ) * (Γ.length + 1) ≤
      ((Fintype.card ι * L : ℕ) : ℝ) * (((Fintype.card ι * L : ℕ) : ℝ) + 1) :=
    mul_le_mul hlen (by linarith) (by positivity) (h0.trans hlen)
  calc (Γ.length : ℝ) * (Γ.length + 1) * β * η = (Γ.length * (Γ.length + 1)) * (β * η) := by
        ring
    _ ≤ (((Fintype.card ι * L : ℕ) : ℝ) * (((Fintype.card ι * L : ℕ) : ℝ) + 1)) * (β * η) :=
        mul_le_mul_of_nonneg_right hm hβη
    _ = ((Fintype.card ι * L : ℕ) : ℝ) * (((Fintype.card ι * L : ℕ) : ℝ) + 1) * β * η := by
        ring

/-- Said first: about the carrier's contour potential (a READING of CMP 98 (111)–(112)), on
Hermitian fields `B`, `Y`, with no smallness of the background `V`; the part of CMP 99b (3.79)
(extract B.md:319–327) carried by the contour potential, NOT (3.79) (the root part and the averaged
link of the one-step average are not compared here).

**The contour potential of `exp (i B) V` against that of `V`, linear in `B`**: if `‖B‖ ≤ β` on the
links of the contours from the centre of the block of `z`, then for `‖Y‖ ≤ η`,
`‖Λ(exp (i B) V) Y (z) - Λ(V) Y (z)‖ ≤ d L (d L + 1) β η`. -/
theorem norm_stepContourPotential_twistField_sub_le {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (B : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A)
    {Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A} {β η : ℝ} (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hY : ∀ l, ‖Y l‖ ≤ η) (z : ι → ZMod M)
    (hB : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
      ∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L M z) Γ, ‖B l‖ ≤ β) :
    ‖(stepContourPotential F L M (twistField V B) Y z : A) -
        (stepContourPotential F L M V Y z : A)‖ ≤
      ((Fintype.card ι * L : ℕ) : ℝ) * (((Fintype.card ι * L : ℕ) : ℝ) + 1) * β * η :=
  norm_stepContourPotential_sub_le_of_pathLinks hF hβ hη hY z fun n hn Γ hΓ l hl ↦
    (norm_coe_twistField_sub_le V B l).trans (hB n hn Γ hΓ l hl)

end Contour

end LatticeGauge
