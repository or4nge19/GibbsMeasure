/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroSubvolume
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationRecovery
public import GibbsMeasure.Model.ChamberDirac.LocalDeterminantDomain
public import GibbsMeasure.Model.ChamberDirac.ZeroRowPrinted

/-!
# The blocks of the legs admissible for a polymer, at every level

QED3.tex 31a47c5, proof of prop:interacting-differentiated-norms (l.18551–18559): "For a polymer
`X`, let `X^+` be its unit-site one-neighborhood. Every fine index in an activity supported on `X`
has its position set in `X^+`." At level `k` the activity space of the flow
(`chamberFlowPairSpace`, `chamberRealActivitySpace (L^k) N' M K`) is local in the legs admissible
for `X` (`activityLegs`, generators `ActivityLeg (L^k N') (L^k M) _`), on the fine torus
`(ℤ/L^k N')³` with cubes of `L^k M` fine sites; the positions are the unit blocks
`torusCoarse (L^k) N'` of the sites of a leg. This file proves the geometric half: every site of an
admissible leg has its block within one unit step of a block over `X`, at every level.

* `EuclideanSpace.torusSupDist_torusCoarse_le_one_of_lt`,
  `EuclideanSpace.torusSupDist_torusCoarse_le_one`: points at sup distance less than the block
  side (or at most one) have blocks at sup distance at most one.
* `AbelianGauge.Extraction.exists_torusSupDist_torusCoarse_le_one_of_isActivityLeg`: the level-`k`
  form of `exists_torusSupDist_le_one_of_isActivityLeg`.
* `AbelianGauge.referenceTail_hsupp_activityLegs`: the hypothesis `hsupp` of
  `referenceTail_geometry_coarseTorus` (positions of the supported indices in `X^+`) at the legs
  admissible for `X` and the blocks of their sites.
* `AbelianGauge.referenceTail_hsupp_activityLegs_witness`: witness at non-constant data.

## References

* QED3.tex 31a47c5: l.18551–18559.
-/

@[expose] public section

open Finset LatticeGauge

namespace EuclideanSpace

/-- **Points closer than the block side have blocks at most one step apart**: on `(ℤ/aR)^ι`, if
`d_∞(x, x') < a` then `d_∞(⌊x/a⌋, ⌊x'/a⌋) ≤ 1` (`mul_torusSupDist_torusCoarse_le`). -/
theorem torusSupDist_torusCoarse_le_one_of_lt {ι : Type*} [Fintype ι] {a R : ℕ} [NeZero a]
    [NeZero R] {x x' : ι → ZMod (a * R)} (h : ZMod.torusSupDist x x' < a) :
    ZMod.torusSupDist (torusCoarse a R x) (torusCoarse a R x') ≤ 1 := by
  have h1 := mul_torusSupDist_torusCoarse_le x x'
  have h2 : a * ZMod.torusSupDist (torusCoarse a R x) (torusCoarse a R x') < a * 2 := by
    omega
  exact Nat.lt_succ_iff.1 (lt_of_mul_lt_mul_left h2 (Nat.zero_le a))

/-- **Nearest neighbours have blocks at most one step apart**: on `(ℤ/aR)^ι`, `a ≥ 1`, if
`d_∞(x, x') ≤ 1` then `d_∞(⌊x/a⌋, ⌊x'/a⌋) ≤ 1` (at `a = 1` the blocking is an isometry,
`ZMod.torusSupDist_torusCoarse_of_eq_one`). -/
theorem torusSupDist_torusCoarse_le_one {ι : Type*} [Fintype ι] {a R : ℕ} [NeZero a] [NeZero R]
    {x x' : ι → ZMod (a * R)} (h : ZMod.torusSupDist x x' ≤ 1) :
    ZMod.torusSupDist (torusCoarse a R x) (torusCoarse a R x') ≤ 1 := by
  rcases Nat.lt_or_ge 1 a with ha | ha
  · exact torusSupDist_torusCoarse_le_one_of_lt (lt_of_le_of_lt h ha)
  · have ha1 : a = 1 := le_antisymm ha (Nat.pos_of_ne_zero (NeZero.ne a))
    rw [ZMod.torusSupDist_torusCoarse_of_eq_one ha1]
    exact h

end EuclideanSpace

namespace AbelianGauge.Extraction

/-- **Every site of a leg admissible for `X` has its block within one step of a block over `X`**,
at every level (QED3.tex 31a47c5 l.18555–18559, the positions of a fine index in `X^+`): on the
fine torus `(ℤ/aN')³` with cubes of `a M` fine sites (`K` per side), for a leg `ξ` admissible for
`X` (`IsActivityLeg`) and a site `x` of `ξ` (an ordinary leg, or either point of a Hölder pair),
there is a unit site `y` of `(ℤ/N')³` in a cube of `X` (`cubeIndex M K y ∈ X`) with
`d_∞(⌊x/a⌋, y) ≤ 1` (`exists_torusSupDist_le_one_of_isActivityLeg`, `cubeIndex_torusCoarse`,
`EuclideanSpace.torusSupDist_torusCoarse_le_one`). At `a = L^k` this is level `k`. -/
theorem exists_torusSupDist_torusCoarse_le_one_of_isActivityLeg {a N' M K : ℕ} [NeZero a]
    [NeZero N'] {s : Type*} {p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (a * N'))}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {X : Finset (Fin 3 → ZMod K)}
    {ξ : ActivityLeg (a * N') (a * M) s} (hξ : IsActivityLeg p (a * M) K X ξ)
    {x : ChamberSite (a * N')}
    (hx : (∃ σ, ξ = Sum.inl (x, σ)) ∨ ∃ (r : HolderPair (a * N') (a * M)) (σ : s),
      ξ = Sum.inr (r, σ) ∧ (x = r.1.1 ∨ x = r.1.2)) :
    ∃ y : Fin 3 → ZMod N', cubeIndex M K y ∈ X ∧
      ZMod.torusSupDist (EuclideanSpace.torusCoarse a N' x.1) y ≤ 1 := by
  obtain ⟨y, hyX, hy⟩ := exists_torusSupDist_le_one_of_isActivityLeg hp hξ hx
  refine ⟨EuclideanSpace.torusCoarse a N' y, ?_, EuclideanSpace.torusSupDist_torusCoarse_le_one hy⟩
  rw [cubeIndex_torusCoarse]
  exact hyX

end AbelianGauge.Extraction

namespace AbelianGauge

open Extraction

/-- **`hsupp` of the reference frame's geometry at the legs admissible for `X`** (QED3.tex
31a47c5 l.18555–18559), a THEOREM in the form of the hypothesis `hsupp` of
`referenceTail_geometry_coarseTorus`: on the unit sites `(ℤ/N')³` of the fine torus `(ℤ/aN')³`,
with `X^+ = {y : ∃ y', cubeIndex M K y' ∈ X ∧ d_∞(y, y') ≤ 1}`, for supports made of generators
admissible for `X` (`activityLegs`, the locality of the activity space) and positions that are
blocks `⌊x/a⌋` of sites `x` of the generator's leg: every position of a supported generator lies in
`X^+`. -/
theorem referenceTail_hsupp_activityLegs {a N' M K : ℕ} [NeZero a] [NeZero N'] {s : Type*}
    {p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (a * N'))} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (Xp : Finset (Fin 3 → ZMod K) → Finset (Fin 3 → ZMod N'))
    (hXp : ∀ X, Xp X = univ.filter fun y ↦
      ∃ y', cubeIndex M K y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1)
    (supp : Finset (Fin 3 → ZMod K) → Finset (ActivityLeg (a * N') (a * M) s ×ₗ Fin 2))
    (hsupp : ∀ X, ∀ g ∈ supp X, g ∈ activityLegs p (a * M) K X)
    (pos : ActivityLeg (a * N') (a * M) s ×ₗ Fin 2 → Fin 2 → Fin 3 → ZMod N')
    (hpos : ∀ g k, ∃ x : ChamberSite (a * N'), ((∃ σ, (ofLex g).1 = Sum.inl (x, σ)) ∨
      ∃ (r : HolderPair (a * N') (a * M)) (σ : s), (ofLex g).1 = Sum.inr (r, σ) ∧
        (x = r.1.1 ∨ x = r.1.2)) ∧ pos g k = EuclideanSpace.torusCoarse a N' x.1) :
    ∀ X, ∀ g ∈ supp X, ∀ k, pos g k ∈ Xp X := by
  intro X g hg k
  obtain ⟨x, hx, hpk⟩ := hpos g k
  have hξ : IsActivityLeg p (a * M) K X (ofLex g).1 := hsupp X g hg
  obtain ⟨y, hyX, hy⟩ := exists_torusSupDist_torusCoarse_le_one_of_isActivityLeg hp hξ hx
  rw [hXp, hpk]
  exact mem_filter.2 ⟨mem_univ _, y, hyX, hy⟩

open Classical in
/-- **Witness at non-constant data** for `referenceTail_hsupp_activityLegs`: on the fine torus
`(ℤ/8)³` with blocks of side `a = 2` (unit sites `(ℤ/4)³`), cubes of `M = 2` unit sites (`K = 2`
per side), at every fine site `x`: the supports `{g₀} ∩ activityLegs` of the ordinary leg `g₀` at
`x` and the positions `⌊legSite/2⌋` satisfy the hypotheses, the support of the polymer of the cube
of `x` contains `g₀` (so it is not empty), and every position of every supported generator lies
in `X^+`. -/
theorem referenceTail_hsupp_activityLegs_witness (x : Fin 3 → ZMod (2 * 4)) :
    let p := (Int.castAddHom (ZMod (2 * 4))).compLeft (Fin 3)
    let supp : Finset (Fin 3 → ZMod 2) →
        Finset (ActivityLeg (2 * 4) (2 * 2) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) :=
      fun X ↦ ({toLex (Sum.inl ((x, 1), Sum.inl 0), 0)} : Finset _).filter
        fun g ↦ g ∈ activityLegs p (2 * 2) 2 X
    let pos : ActivityLeg (2 * 4) (2 * 2) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → Fin 2 → Fin 3 → ZMod 4 :=
      fun g _ ↦ EuclideanSpace.torusCoarse 2 4 (legSite (ofLex g).1)
    (toLex (Sum.inl ((x, 1), Sum.inl 0), 0) :
        ActivityLeg (2 * 4) (2 * 2) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ∈ supp {cubeIndex (2 * 2) 2 x} ∧
      ∀ X, ∀ g ∈ supp X, ∀ k, pos g k ∈ (univ.filter fun y : Fin 3 → ZMod 4 ↦
        ∃ y', cubeIndex 2 2 y' ∈ X ∧ ZMod.torusSupDist y y' ≤ 1) := by
  intro p supp pos
  have hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1 := fun μ ↦ by
    funext ν
    by_cases hν : ν = μ
    · subst hν
      simp [p]
    · simp [p, Pi.single_eq_of_ne hν]
  have h1 : (toLex (Sum.inl ((x, 1), Sum.inl 0), 0) :
      ActivityLeg (2 * 4) (2 * 2) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ∈
        activityLegs p (2 * 2) 2 {cubeIndex (2 * 2) 2 x} :=
    mem_singleton_self (cubeIndex (2 * 2) 2 x)
  refine ⟨by simp only [supp, mem_filter, mem_singleton, true_and]; exact h1,
    referenceTail_hsupp_activityLegs hp _ (fun _ ↦ rfl) supp (fun X g hg ↦ by
      simp only [supp, mem_filter] at hg
      exact hg.2) pos (fun g k ↦ ?_)⟩
  rcases h : (ofLex g).1 with ξ | ζ
  · exact ⟨ξ.1, Or.inl ⟨ξ.2, rfl⟩, by simp only [pos, h, legSite, Sum.elim_inl]⟩
  · exact ⟨ζ.1.1.1, Or.inr ⟨ζ.1, ζ.2, rfl, Or.inl rfl⟩,
      by simp only [pos, h, legSite, Sum.elim_inr]⟩

end AbelianGauge

/-- info: 'EuclideanSpace.torusSupDist_torusCoarse_le_one_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanSpace.torusSupDist_torusCoarse_le_one_of_lt

/-- info: 'EuclideanSpace.torusSupDist_torusCoarse_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanSpace.torusSupDist_torusCoarse_le_one

/-- info: 'AbelianGauge.Extraction.exists_torusSupDist_torusCoarse_le_one_of_isActivityLeg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.exists_torusSupDist_torusCoarse_le_one_of_isActivityLeg

/-- info: 'AbelianGauge.referenceTail_hsupp_activityLegs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_hsupp_activityLegs

/-- info: 'AbelianGauge.referenceTail_hsupp_activityLegs_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_hsupp_activityLegs_witness
