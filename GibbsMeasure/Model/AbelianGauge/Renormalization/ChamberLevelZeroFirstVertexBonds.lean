/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFiniteActivity
public import GibbsMeasure.Model.ChamberDirac.ComplexLinkField

/-!
# The first vertex at level zero reads the photon field on the bonds meeting its cube

QED3.tex 31a47c5 prop:rgnl-finite-locality (l.11593, proof l.11602–11692): "At `k = 0` the vertex
... depends on `Z` only on bonds meeting its cube" (l.11681–11683). The level-zero first family
`G₁(s, □) = 𝒱_0(Z(s'), □)` (l.11559–11561) reads the photon field `Z(s')` only through the
last-bond phases of the chamber sites over the cube, and each such phase reads `Z` on a link with
an end at the photon site.

* `AffineSignedPerm.firstVertex_congr_of_bondPhaseC`: the first vertex of a set `S` of chamber
  sites reads the link field only through the last-bond phases at the sites of `S` (the phase at
  `x^{(l)}` is the inverse, `bondPhaseC_chamberNeighbor`);
* `AffineSignedPerm.bondPhaseC_expLinkC_last_congr`: the last-bond phase of `e^{iqA}` at `x` reads
  `A` only on the links with an end at the photon site of `x`;
* `AbelianGauge.levelZeroFirstFamily_congr_of_bonds`: if the photon fields at the photon
  parameters of `t` and `t'` agree on the bonds meeting the cubes of `X`, then
  `G_i(X, t) = G_i(X, t')` for every `i` (the `k = 0` form of the bond step of
  `weakenedFirstFamily_congr_of_weakeningCells_of_ne_one`).

No carrier statement is edited.

## References

* QED3.tex (31a47c5): eq:rg-step-first-vertex (l.10998–11007), the level-zero first families
  (l.11559–11561), prop:rgnl-finite-locality (l.11593–11692).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell LatticeGauge LatticeGauge.Abelian Parametrix

namespace AffineSignedPerm

section Vertex

variable {n : ℕ} {X : Type*} [AddCommGroup X] {s : Type*} [DecidableEq s] [Fintype s]
  (p : (Fin (n + 1) → ℤ) →+ X)

/-- **The first vertex reads the link field only through the last-bond phases of its sites**
(QED3.tex 31a47c5 eq:rg-step-first-vertex l.10998–11007, l.11681–11683): if two complex link
fields give the same last-bond phase at every site of `S`, the first vertices of `S` agree; the
phase at the reversed site `x^{(l)}` is the inverse (`bondPhaseC_chamberNeighbor`). -/
theorem firstVertex_congr_of_bondPhaseC (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ : ℝ) {G : Type*} [LinearOrder G] (ψ ψb χ χb : (X × SignedPerm (Fin (n + 1))) × s → G)
    (ν : ℂ) {z₁ z₂ : CubicalCell X (Fin (n + 1)) 1 → ℂ}
    {S : Finset (X × SignedPerm (Fin (n + 1)))}
    (h : ∀ x ∈ S, bondPhaseC p z₁ x (Fin.last (n + 1)) = bondPhaseC p z₂ x (Fin.last (n + 1))) :
    firstVertex p γ w ρ ψ ψb χ χb ν z₁ S = firstVertex p γ w ρ ψ ψb χ χb ν z₂ S := by
  unfold firstVertex
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  simp only [bondPhaseC_chamberNeighbor, h x hx]

/-- **The last-bond phase of `e^{iqA}` reads `A` on the links at the photon site** (QED3.tex
31a47c5 l.11114–11116, l.11681–11683): if `A₁` and `A₂` agree on every link `(c, ν)` with an end
at the photon site of `x` (`c = x` or `c + e_ν = x`), the last-bond phases of `e^{iqA₁}` and
`e^{iqA₂}` at `x` agree. -/
theorem bondPhaseC_expLinkC_last_congr (q : ℝ) {A₁ A₂ : CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (x : X × SignedPerm (Fin (n + 1)))
    (h : ∀ c ν, (c = x.1 ∨ c + p (Pi.single ν 1) = x.1) →
      A₁ (linkEquiv (c, ν)) = A₂ (linkEquiv (c, ν))) :
    bondPhaseC p (expLinkC q A₁) x (Fin.last (n + 1)) =
      bondPhaseC p (expLinkC q A₂) x (Fin.last (n + 1)) := by
  unfold bondPhaseC
  rw [ite_eq_left rfl, ite_eq_left rfl]
  split_ifs
  · simp only [expLinkC, h x.1 (x.2.right 0) (Or.inl rfl)]
  · simp only [expLinkC, h (x.1 - p (Pi.single (x.2.right 0) 1)) (x.2.right 0)
      (Or.inr (sub_add_cancel _ _))]

end Vertex

end AffineSignedPerm

namespace AbelianGauge

open Extraction

section LevelZeroBonds

variable {N K K' sc : ℕ} [NeZero N] [NeZero K] [NeZero K'] {s : Type*} [DecidableEq s]
  [Fintype s]

omit [NeZero K] [NeZero K'] in
/-- **The level-zero first families read the photon field on the bonds meeting the cubes of `X`**
(QED3.tex 31a47c5 l.11681–11683, "At `k = 0` the vertex ... depends on `Z` only on bonds meeting
its cube"; the families l.11559–11561): if the photon fields `Zf(t ∘ inl)` and `Zf(t' ∘ inl)` agree
on every fine link with an end in an `sc`-cube of `X`, then `G_i(X, t) = G_i(X, t')` for every
`i` (`G₁` is the first vertex of the chamber sites over `X`, `G₂ = G₃ = 0`). The `k = 0` form of
the bond step of `weakenedFirstFamily_congr_of_weakeningCells_of_ne_one`. -/
theorem levelZeroFirstFamily_congr_of_bonds [LinearOrder (ActivityLeg N sc s)]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ q : ℝ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (X : Finset (Fin 3 → ZMod K))
    {t t' : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ}
    (hZ : ∀ l : LatticeLink (Fin 3 → ZMod N) (Fin 3),
      (cubeIndex sc K l.site ∈ X ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ X) →
        Zf (fun i ↦ t (.inl i)) l = Zf (fun i ↦ t' (.inl i)) l) (i : Fin 3) :
    levelZeroFirstFamily (sc := sc) γ w ρ (ZMod.torusCast N) q Zf i X t =
      levelZeroFirstFamily (sc := sc) γ w ρ (ZMod.torusCast N) q Zf i X t' := by
  have hts : ∀ ν : Fin 3, ZMod.torusCast N (Pi.single ν (1 : ℤ)) = Pi.single ν 1 := fun ν ↦ by
    funext j
    rw [ZMod.torusCast_apply]
    by_cases hj : j = ν <;> simp [hj]
  fin_cases i <;> simp only [levelZeroFirstFamily, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val]
  split_ifs
  · refine AffineSignedPerm.firstVertex_congr_of_bondPhaseC _ _ _ _ _ _ _ _ _ fun x hx ↦ ?_
    refine AffineSignedPerm.bondPhaseC_expLinkC_last_congr _ q x fun c ν hc ↦ ?_
    have hx' := (Finset.mem_filter.1 hx).2
    simp only [LatticeLink.equivCubicalCell_symm_linkEquiv]
    refine hZ ⟨c, ν⟩ ?_
    rcases hc with rfl | hc
    · exact Or.inl hx'
    · refine Or.inr ?_
      change cubeIndex sc K (c + Pi.single ν 1) ∈ X
      rw [← hts ν, hc]
      exact hx'
  all_goals rfl

end LevelZeroBonds

end AbelianGauge
