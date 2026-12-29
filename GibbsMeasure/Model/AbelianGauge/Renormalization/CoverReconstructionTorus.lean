/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverReconstructionRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverDeterminantLevel
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationCoverSupported

/-!
# The reconstruction rows of two tori along a common lift, at the levels `k ≥ 1`

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13206–13210 at `k ≥ 1`: on two tori of
sides `L^k N₁ ∣ L^k N₂` (unit tori `N₁ ∣ N₂`, blocks of side `L^k`), the rows `T_Y^{(1)}`,
`T_Y^{(2)}` of `sub_{Y,B}` (`reconstructionInC`, `reconstructionOutC` at the nested phases of
level `k`) at the reductions of one unit label `b̃ ∈ ℤ³` and one site `x̃ ∈ ℤ³` agree, when the two
connections agree on the links based in the blocks of `x̃` and of its type-`3` neighbour `x̃^{(3)}`
(and on the type-`3` bond), the blocks of `x̃`, `x̃^{(3)}` and `b̃` lie in a set of unit labels
on which the reduction to the smaller unit torus is injective ("membership indicators agree by
common-lift separation"), and the memberships of `x̃`, `x̃^{(3)}` in `Y` agree.

* `chamberNeighbor_torusCast`: the neighbours of the reduction of an integer chamber site.
* `torusCoarse_torusCast_eq_iff_of_injOn`: the block relation on two tori.
* `nestedPhase_torusCast_eq_of_block`: the nested phases of level `k` agree
  (`expPhaseC_nestedPhaseMap_torusCast_eq_pow`).
* `reconstructionInC_torusCast_eq`, `reconstructionOutC_torusCast_eq`: the row entries.

These are the seam-free rows; the antiperiodic gauge signs are in `CoverReconstructionSigns`.
Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell LatticeGauge LatticeGauge.Abelian EuclideanSpace
  AbelianGauge AbelianGauge.OddCover

namespace AffineSignedPerm

/-- **The neighbours of the reduction of an integer chamber site** are the reductions of its
neighbours. -/
theorem chamberNeighbor_torusCast {n : ℕ} (M : ℕ) (z : Fin (n + 1) → ℤ)
    (g : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    chamberNeighbor (ZMod.torusCast M) (ZMod.torusCast M z, g) i =
      (ZMod.torusCast M (z + g • translationPart (wallReflection i)),
        g * (wallReflection i).right) := by
  rw [chamberNeighbor, chamberAct, map_add]

variable {L k N₁ N₂ : ℕ} [NeZero L] [NeZero N₁] [NeZero N₂]

/-- **The block relation on two tori** ("membership indicators agree by common-lift separation"):
for unit labels `b̃`, `⌊x̃ / L^k⌋` in a set on which the reduction to `(ℤ/N₁)³` is injective, the
site `x̃` reduces into the block of `b̃` on the torus of side `L^k N₁` iff it does on the torus of
side `L^k N₂`. -/
theorem torusCoarse_torusCast_eq_iff_of_injOn (hN : N₁ ∣ N₂) {Bu : Set (Fin 3 → ℤ)}
    (hBu : Set.InjOn (latticeProj N₁) Bu) {b x : Fin 3 → ℤ} (hb : b ∈ Bu)
    (hx : latticeCoarse (L ^ k) x ∈ Bu) :
    torusCoarse (L ^ k) N₁ (ZMod.torusCast (L ^ k * N₁) x) = ZMod.torusCast N₁ b ↔
      torusCoarse (L ^ k) N₂ (ZMod.torusCast (L ^ k * N₂) x) = ZMod.torusCast N₂ b := by
  have e₁ : torusCoarse (L ^ k) N₁ (ZMod.torusCast (L ^ k * N₁) x) =
      latticeProj N₁ (latticeCoarse (L ^ k) x) := torusCoarse_latticeProj x
  have e₂ : torusCoarse (L ^ k) N₂ (ZMod.torusCast (L ^ k * N₂) x) =
      latticeProj N₂ (latticeCoarse (L ^ k) x) := torusCoarse_latticeProj x
  have c₁ : ZMod.torusCast N₁ b = latticeProj N₁ b := rfl
  have c₂ : ZMod.torusCast N₂ b = latticeProj N₂ b := rfl
  rw [e₁, e₂, c₁, c₂]
  constructor
  · intro h
    rw [hBu hx hb h]
  · intro h
    rw [← torusReduce_latticeProj (ι := Fin 3) hN, h, torusReduce_latticeProj]

/-- **The nested phases of level `k` of two tori agree at the reductions of an integer site**
when the two connections agree on the links based in its block of side `L^k`
(`expPhaseC_nestedPhaseMap_torusCast_eq_pow` at `σ = 1`). -/
theorem nestedPhase_torusCast_eq_of_block (hL : Odd L) (q : ℝ)
    {C₁ : CubicalCell (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) 1 → ℂ}
    {C₂ : CubicalCell (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) 1 → ℂ} (z₀ : Fin 3 → ℤ)
    (hC : ∀ z : Fin 3 → ℤ, blockIndex (L ^ k) z = blockIndex (L ^ k) z₀ → ∀ μ,
      C₁ (linkEquiv (ZMod.torusCast (L ^ k * N₁) z, μ)) =
        C₂ (linkEquiv (ZMod.torusCast (L ^ k * N₂) z, μ))) :
    (nestedPhase (L := L) (k := k) (ZMod.torusCast (L ^ k * N₁)) q C₁
        (ZMod.torusCast (L ^ k * N₁) z₀) : ℂ) =
      nestedPhase (L := L) (k := k) (ZMod.torusCast (L ^ k * N₂)) q C₂
        (ZMod.torusCast (L ^ k * N₂) z₀) :=
  congrArg Units.val (expPhaseC_nestedPhaseMap_torusCast_eq_pow (n := 2) hL
    (dvd_mul_right _ _) (dvd_mul_right _ _) q z₀ hC 1)

omit [NeZero L] [NeZero N₁] [NeZero N₂] in
/-- **The type-`3` bond phase at the neighbour of a reduced site agrees on two tori** when the two
connections agree on the links based at `x̃^{(3)}` and at `x̃^{(3)} - e_μ`. -/
theorem bondPhaseC_expLinkC_torusCast_eq (q : ℝ)
    {C₁ : CubicalCell (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) 1 → ℂ}
    {C₂ : CubicalCell (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) 1 → ℂ} (z₃ : Fin 3 → ℤ)
    (g : SignedPerm (Fin 3))
    (h₀ : ∀ μ, C₁ (linkEquiv (ZMod.torusCast (L ^ k * N₁) z₃, μ)) =
      C₂ (linkEquiv (ZMod.torusCast (L ^ k * N₂) z₃, μ)))
    (h₁ : ∀ μ, C₁ (linkEquiv (ZMod.torusCast (L ^ k * N₁) (z₃ - Pi.single μ 1), μ)) =
      C₂ (linkEquiv (ZMod.torusCast (L ^ k * N₂) (z₃ - Pi.single μ 1), μ))) :
    bondPhaseC (ZMod.torusCast (L ^ k * N₁)) (expLinkC q C₁)
        (ZMod.torusCast (L ^ k * N₁) z₃, g) (Fin.last 3) =
      bondPhaseC (ZMod.torusCast (L ^ k * N₂)) (expLinkC q C₂)
        (ZMod.torusCast (L ^ k * N₂) z₃, g) (Fin.last 3) := by
  simp only [bondPhaseC, ite_true, ← map_sub, expLinkC]
  split_ifs
  · rw [h₀]
  · rw [h₁]

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
  (ρ : ℝ) (Y₁ : Set (Fin 3 → ZMod (L ^ k * N₁))) (Y₂ : Set (Fin 3 → ZMod (L ^ k * N₂)))
  [DecidablePred (· ∈ Y₁)] [DecidablePred (· ∈ Y₂)] (η b μ h q : ℝ)

/-- PREMISES, said first: the connections agree on the links based in a region `R ⊆ ℤ³`
containing the blocks of side `L^k` of `x̃`, of its type-`3` neighbour `x̃^{(3)}` and the points
`x̃^{(3)} - e_μ`; the blocks of `b̃`, `x̃`, `x̃^{(3)}` lie in a set `B_u` of unit labels on which
the reduction to `(ℤ/N₁)³` is injective; the memberships of `x̃`, `x̃^{(3)}` in `Y₁`, `Y₂` agree.
**The first rows of `sub_{Y,B}` of two tori agree along the common lift** (QED3.tex 31a47c5,
proof of thm:rgcov-step-comparison l.13206–13210 at `k ≥ 1`):
`T_{Y₁}^{(1)}(pr b̃, (pr x̃, g)) = T_{Y₂}^{(1)}(pr b̃, (pr x̃, g))` at the nested phases of level
`k` and the link fields `e^{iqC_i}`. -/
theorem reconstructionInC_torusCast_eq (hL : Odd L) (hN : N₁ ∣ N₂)
    {C₁ : CubicalCell (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) 1 → ℂ}
    {C₂ : CubicalCell (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) 1 → ℂ} {R : Set (Fin 3 → ℤ)}
    (hC : ∀ z ∈ R, ∀ μ, C₁ (linkEquiv (ZMod.torusCast (L ^ k * N₁) z, μ)) =
      C₂ (linkEquiv (ZMod.torusCast (L ^ k * N₂) z, μ)))
    {Bu : Set (Fin 3 → ℤ)} (hBu : Set.InjOn (latticeProj N₁) Bu) {bt x : Fin 3 → ℤ}
    (g : SignedPerm (Fin 3)) (hbt : bt ∈ Bu) (hxB : latticeCoarse (L ^ k) x ∈ Bu)
    (hx₃B : latticeCoarse (L ^ k) (x + g • translationPart (wallReflection (Fin.last 3))) ∈ Bu)
    (hxR : ∀ z, blockIndex (L ^ k) z = blockIndex (L ^ k) x → z ∈ R)
    (hx₃R : ∀ z, blockIndex (L ^ k) z =
      blockIndex (L ^ k) (x + g • translationPart (wallReflection (Fin.last 3))) → z ∈ R)
    (hlR : ∀ μ, x + g • translationPart (wallReflection (Fin.last 3)) - Pi.single μ 1 ∈ R)
    (hY : ZMod.torusCast (L ^ k * N₁) x ∈ Y₁ ↔ ZMod.torusCast (L ^ k * N₂) x ∈ Y₂)
    (hY₃ : ZMod.torusCast (L ^ k * N₁)
        (x + g • translationPart (wallReflection (Fin.last 3))) ∈ Y₁ ↔
      ZMod.torusCast (L ^ k * N₂) (x + g • translationPart (wallReflection (Fin.last 3))) ∈ Y₂)
    (α β' : s) :
    reconstructionInC (ZMod.torusCast (L ^ k * N₁)) γ w ρ (torusCoarse (L ^ k) N₁) Y₁ η b μ
        (expLinkC q C₁) (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q C₁)
        (ZMod.torusCast N₁ bt, α) ((ZMod.torusCast (L ^ k * N₁) x, g), β') =
      reconstructionInC (ZMod.torusCast (L ^ k * N₂)) γ w ρ (torusCoarse (L ^ k) N₂) Y₂ η b μ
        (expLinkC q C₂) (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q C₂)
        (ZMod.torusCast N₂ bt, α) ((ZMod.torusCast (L ^ k * N₂) x, g), β') := by
  have hn₁ := chamberNeighbor_torusCast (L ^ k * N₁) x g (Fin.last 3)
  have hn₂ := chamberNeighbor_torusCast (L ^ k * N₂) x g (Fin.last 3)
  have hcard : #{v : (Fin 3 → ZMod (L ^ k * N₁)) × SignedPerm (Fin 3) |
      torusCoarse (L ^ k) N₁ v.1 = ZMod.torusCast N₁ bt} =
      #{v : (Fin 3 → ZMod (L ^ k * N₂)) × SignedPerm (Fin 3) |
        torusCoarse (L ^ k) N₂ v.1 = ZMod.torusCast N₂ bt} := by
    rw [card_filter_torusCoarse_fst_eq, card_filter_torusCoarse_fst_eq]
  have hb := torusCoarse_torusCast_eq_iff_of_injOn (L := L) (k := k) hN hBu hbt hxB
  have hb₃ := torusCoarse_torusCast_eq_iff_of_injOn (L := L) (k := k) hN hBu hbt hx₃B
  have hψ := nestedPhase_torusCast_eq_of_block (N₁ := N₁) (N₂ := N₂) hL q x
    fun z hz ↦ hC z (hxR z hz)
  have hψ₃ := nestedPhase_torusCast_eq_of_block (N₁ := N₁) (N₂ := N₂) hL q
    (x + g • translationPart (wallReflection (Fin.last 3)))
    fun z hz ↦ hC z (hx₃R z hz)
  have hφ₃ := bondPhaseC_expLinkC_torusCast_eq (L := L) (k := k) q
    (x + g • translationPart (wallReflection (Fin.last 3)))
    (g * (wallReflection (Fin.last 3)).right) (hC _ (hx₃R _ rfl)) fun μ ↦ hC _ (hlR μ) μ
  refine reconstructionInC_apply_eq_of_local (n := 2) (ZMod.torusCast (L ^ k * N₁))
    (ZMod.torusCast (L ^ k * N₂)) γ w ρ (torusCoarse (L ^ k) N₁) (torusCoarse (L ^ k) N₂)
    (expLinkC q C₁) (expLinkC q C₂) (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q C₁)
    (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q C₂) Y₁ Y₂ η b μ
    (e₁ := ZMod.torusCast N₁ bt) (e₂ := ZMod.torusCast N₂ bt)
    (x₁ := (ZMod.torusCast (L ^ k * N₁) x, g)) (x₂ := (ZMod.torusCast (L ^ k * N₂) x, g))
    hcard rfl hb (fun _ ↦ hψ) ?_ ?_ (fun _ ↦ hY) ?_ α β'
  · rw [hn₁, hn₂]
    exact hb₃
  · intro _
    rw [hn₁, hn₂]
    dsimp only
    rw [hψ₃, hφ₃]
  · intro _
    rw [hn₁, hn₂]
    exact hY₃

/-- PREMISES, said first: as in `reconstructionInC_torusCast_eq`, for the site `x̃` and its block.
**The second rows of `sub_{Y,B}` of two tori agree along the common lift** (QED3.tex 31a47c5
l.13206–13210 at `k ≥ 1`). -/
theorem reconstructionOutC_torusCast_eq (hL : Odd L) (hN : N₁ ∣ N₂)
    {C₁ : CubicalCell (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) 1 → ℂ}
    {C₂ : CubicalCell (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) 1 → ℂ} {R : Set (Fin 3 → ℤ)}
    (hC : ∀ z ∈ R, ∀ μ, C₁ (linkEquiv (ZMod.torusCast (L ^ k * N₁) z, μ)) =
      C₂ (linkEquiv (ZMod.torusCast (L ^ k * N₂) z, μ)))
    {Bu : Set (Fin 3 → ℤ)} (hBu : Set.InjOn (latticeProj N₁) Bu) {bt x : Fin 3 → ℤ}
    (g : SignedPerm (Fin 3)) (hbt : bt ∈ Bu) (hxB : latticeCoarse (L ^ k) x ∈ Bu)
    (hxR : ∀ z, blockIndex (L ^ k) z = blockIndex (L ^ k) x → z ∈ R)
    (hY₃ : ZMod.torusCast (L ^ k * N₁)
        (x + g • translationPart (wallReflection (Fin.last 3))) ∈ Y₁ ↔
      ZMod.torusCast (L ^ k * N₂) (x + g • translationPart (wallReflection (Fin.last 3))) ∈ Y₂)
    (α β' : s) :
    reconstructionOutC (ZMod.torusCast (L ^ k * N₁)) γ w ρ (torusCoarse (L ^ k) N₁) Y₁ η b h
        (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q C₁)
        (ZMod.torusCast N₁ bt, α) ((ZMod.torusCast (L ^ k * N₁) x, g), β') =
      reconstructionOutC (ZMod.torusCast (L ^ k * N₂)) γ w ρ (torusCoarse (L ^ k) N₂) Y₂ η b h
        (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q C₂)
        (ZMod.torusCast N₂ bt, α) ((ZMod.torusCast (L ^ k * N₂) x, g), β') := by
  have hn₁ := chamberNeighbor_torusCast (L ^ k * N₁) x g (Fin.last 3)
  have hn₂ := chamberNeighbor_torusCast (L ^ k * N₂) x g (Fin.last 3)
  have hcard : #{v : (Fin 3 → ZMod (L ^ k * N₁)) × SignedPerm (Fin 3) |
      torusCoarse (L ^ k) N₁ v.1 = ZMod.torusCast N₁ bt} =
      #{v : (Fin 3 → ZMod (L ^ k * N₂)) × SignedPerm (Fin 3) |
        torusCoarse (L ^ k) N₂ v.1 = ZMod.torusCast N₂ bt} := by
    rw [card_filter_torusCoarse_fst_eq, card_filter_torusCoarse_fst_eq]
  have hb := torusCoarse_torusCast_eq_iff_of_injOn (L := L) (k := k) hN hBu hbt hxB
  have hψ := nestedPhase_torusCast_eq_of_block (N₁ := N₁) (N₂ := N₂) hL q x
    fun z hz ↦ hC z (hxR z hz)
  refine reconstructionOutC_apply_eq_of_local (n := 2) (ZMod.torusCast (L ^ k * N₁))
    (ZMod.torusCast (L ^ k * N₂)) γ w ρ (torusCoarse (L ^ k) N₁) (torusCoarse (L ^ k) N₂)
    (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q C₁)
    (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q C₂) Y₁ Y₂ η b h
    (e₁ := ZMod.torusCast N₁ bt) (e₂ := ZMod.torusCast N₂ bt)
    (x₁ := (ZMod.torusCast (L ^ k * N₁) x, g)) (x₂ := (ZMod.torusCast (L ^ k * N₂) x, g))
    hcard rfl hb (fun _ ↦ hψ) ?_ α β'
  intro _
  rw [hn₁, hn₂]
  exact hY₃

end AffineSignedPerm
