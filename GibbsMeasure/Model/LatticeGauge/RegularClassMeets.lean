/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RegularClass

/-!
# The regular class on the plaquettes intersecting the domain

T. Bałaban, CMP 109 (1987) 249, conditions (i)–(iii), (1.11)–(1.14), with the plaquette clauses on
the plaquettes INTERSECTING the domain (§0, p. 250). A READING wherever the print is silent; the
text of the two definitions is the one fixed and certified by review RV117 A3 (coordinator ruling
38 item 2), defined ALONGSIDE `IsRegularDecomposition`, which is not edited.

* `PlaquettesMeetingNearOne`: every plaquette with a corner in `Ξ` has holonomy within `c` of `1`.
* `IsRegularDecompositionMeets`: (1.11) on the plaquettes intersecting `Ξ` for the `G`-valued `U`;
  (1.14) through an EXTENSION `W` of `𝐔` off the links meeting `Ξ`.

The companions ordered before anything counts the class (ruling 38 item 2), here the first three:
* `LatticePlaquette.IsOn.meets`, `PlaquettesMeetingNearOne.plaquettesNearOne`,
  `IsRegularDecompositionMeets.isRegularDecomposition`: the class is SMALLER than the pinned one;
* `IsRegularDecompositionMeets.congr`: locality, the analogue of `mem_regularSet_congr`: the class
  reads the pair on the links meeting `Ξ` only;
* `isRegularDecompositionMeets_toUnits`, `isRegularDecompositionMeets_one`: the real pairs of
  `G`-valued torus fields with small intersecting plaquettes, and the flat pair, are members.
The fourth (the exclusion of the edge pair at every representative) is
`LargeField.exists_wallConnected_mem_balabanSet_not_isRegularDecompositionMeets`, at `w = -1`;
compiled at a general `w`:
`exists_wallConnected_mem_balabanSet_forall_not_isRegularDecompositionMeets`, threshold with
`|ξ|`; met at `‖w − 1‖ = 2`: `exists_wallConnected_forall_not_isRegularDecompositionMeets_of_le`;
about the Lean class.
-/

@[expose] public section

open Complex

namespace LatticeGauge

attribute [local instance 100] LieRing.ofAssociativeRing

variable {X ι A : Type*} [AddCommGroup X] [Fintype ι] [LinearOrder ι] [CStarAlgebra A] (e : ι → X)

omit [Fintype ι] in
/-- **A plaquette lying on `Ξ` meets `Ξ`** (its first link meets `Ξ`, so one of its corners lies in
`Ξ`). -/
theorem LatticePlaquette.IsOn.meets {Ξ : Set X} {p : LatticePlaquette X ι} (hp : p.IsOn e Ξ) :
    p.Meets e Ξ :=
  hp.1.elim Or.inl fun h ↦ Or.inr (Or.inl h)

/-- **The plaquette clause on the plaquettes intersecting `Ξ`** (CMP 109 (1.11), (1.14) read on
the plaquettes intersecting the domain, §0 p. 250; text of review RV117 A3): every plaquette with a
corner in `Ξ` (`LatticePlaquette.Meets`) has holonomy within `c` of `1`. A READING (the faces of
the cubes of `π_j` lie between lattice points, by hand, not compiled). -/
def PlaquettesMeetingNearOne (Ξ : Set X) (c : ℝ) (V : LatticeLink X ι → Aˣ) : Prop :=
  ∀ p : LatticePlaquette X ι, p.Meets e Ξ → ‖((plaquetteHolonomy e V p : Aˣ) : A) - 1‖ < c

omit [Fintype ι] in
/-- **The clause on the intersecting plaquettes implies the clause on the plaquettes lying on
`Ξ`.** -/
theorem PlaquettesMeetingNearOne.plaquettesNearOne {Ξ : Set X} {c : ℝ}
    {V : LatticeLink X ι → Aˣ} (h : PlaquettesMeetingNearOne e Ξ c V) :
    PlaquettesNearOne e Ξ c V :=
  fun p hp ↦ h p (hp.meets e)

/-- **The conditions (i)–(iii) of CMP 109 (1.11)–(1.14) with the plaquette clauses on the
plaquettes INTERSECTING the domain** (T. Bałaban, CMP 109 (1987) 249: §0, p. 250, a union of
cubes stands for the bonds 'which intersect it' and for 'a set of plaquettes, i.e. elementary
squares of the lattice, which intersect it'; §1, '𝐔 is defined at bonds of X', (1.11), (1.14) 'on
X'). A NEW DEFINITION ALONGSIDE `IsRegularDecomposition`, which is not edited (review RV114 F3,
coordinator ruling 34 item 3; text fixed and certified by review RV117 A3). A READING, INFERRED,
wherever the print is silent: it names the plaquettes intersecting `X` and defines `𝐔` at the
bonds intersecting `X` only, so on a plaquette of `X` with a bond that does not intersect `X`
(there is one at every wall of a proper `X`) it defines nothing. (a) 'Intersects' is 'has a corner
in `X`' (`LatticePlaquette.Meets`): the faces of the cubes of `π_j` lie between lattice points (by
hand, not compiled). (b) (1.11) reads a `G`-valued `U` on the torus; `U` is bound by the
existential of the class, so this is the extension reading. (c) (1.14) is read through an
EXTENSION: some `W`, equal to `𝐔` on the bonds of `X` and `G^c`-valued off them, has every
plaquette intersecting `X` within `α₀ ξ²` of `1`; this is the reading of premise (P2) of
`exists_minimalOrbit_and_unique_criticalOrbit_of_torusConfiguration`, and the class reads the pair
on the bonds of `X` only, as the print's does. NOT adopted: (1.14) on the pair's own values off
the bonds of `X`, a smaller class not determined by the restriction to `X`. (d) UNCHANGED and
INFERRED as before: the cube gauge (1.12) on the boxes of side at most `side`, the gradient of
(1.13) on the cells whose three links intersect `X`, the norm. SMALLER than
`IsRegularDecomposition` (a plaquette lying on `Ξ` meets it): a statement with this class as
hypothesis or as domain is implied by the same statement with the pinned class. WHAT IT EXCLUDES:
the edge-contact pair of `exists_wallConnected_mem_balabanSet_not_isAxialContinuation`, at every
representative of its orbit and every decomposition, once `‖w − 1‖ ≥ 2 α₀ ξ² + e^{6 ξ α₁} − 1`
(by hand, review RV117; NOT compiled); compiled at a general `w`:
`exists_wallConnected_mem_balabanSet_forall_not_isRegularDecompositionMeets`, threshold with
`|ξ|`; met at `‖w − 1‖ = 2`: `exists_wallConnected_forall_not_isRegularDecompositionMeets_of_le`;
about the Lean class. NOT SHOWN: that every pair of this class has an axial
continuation (owed: CMP 102b Theorem 1 with Proposition 9 at these data); the tower condition
(iv), kept in its universal form, may still hold by vacuity at some pair. -/
def IsRegularDecompositionMeets (G : Subgroup (unitary A)) (hG : IsClosed (G : Set (unitary A)))
    (Ξ : Set X) (ξ α₀ α₁ γ₀ : ℝ) (side : ℕ) (b : ℝ) (U : LatticeLink X ι → unitary A)
    (A' : LatticeLink X ι → A) (P : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)) : Prop :=
  (∀ l, U l ∈ G) ∧
    (∀ l, l.Meets e Ξ → A' l ∈ Unitary.complexLieAlgebra G hG ∧ P.1 l = twistedField ξ A' U l) ∧
    (PlaquettesMeetingNearOne e Ξ (α₀ * ξ ^ 2) (Unitary.toUnits ∘ U) ∧
      HasCubeGauge e G hG Ξ ξ side b U) ∧
    IsSmallTwist e Ξ ξ α₁ U A' ∧
    (∃ W : LatticeLink X ι → Aˣ,
      (∀ l, ¬ l.Meets e Ξ → W l ∈ Unitary.complexification G hG) ∧
      (∀ l, l.Meets e Ξ → W l = P.1 l) ∧ PlaquettesMeetingNearOne e Ξ (α₀ * ξ ^ 2) W) ∧
    ∀ l, l.Meets e Ξ → P.2 l ∈ Unitary.complexLieAlgebra G hG ∧ ‖P.2 l‖ < γ₀

variable {e} {G : Subgroup (unitary A)} {hG : IsClosed (G : Set (unitary A))} {Ξ : Set X}
  {ξ α₀ α₁ γ₀ : ℝ} {side : ℕ} {b : ℝ}

/-- **Companion 1: the class on the intersecting plaquettes lies in the pinned class**
(`IsRegularDecomposition`, (1.11), (1.14) on the plaquettes lying on `Ξ`): a plaquette lying on
`Ξ` meets `Ξ`, and its holonomy reads the extension `W` on links meeting `Ξ`, where `W = 𝐔`. -/
theorem IsRegularDecompositionMeets.isRegularDecomposition {U : LatticeLink X ι → unitary A}
    {A' : LatticeLink X ι → A} {P : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)}
    (h : IsRegularDecompositionMeets e G hG Ξ ξ α₀ α₁ γ₀ side b U A' P) :
    IsRegularDecomposition e G hG Ξ ξ α₀ α₁ γ₀ side b U A' P := by
  obtain ⟨hU, hdec, ⟨h11, h12⟩, hii, ⟨W, -, hW, h14⟩, hJ⟩ := h
  refine ⟨hU, hdec, ⟨h11.plaquettesNearOne e, h12⟩, hii, fun p hp ↦ ?_, hJ⟩
  rw [← plaquetteHolonomy_congr_of_isOn hW hp]
  exact h14 p (hp.meets e)

/-- **Companion 2: locality** (the analogue of `mem_regularSet_congr`; CMP 109 §1, the terms
depend on `(𝐔, 𝐉)|_X`): two pairs equal on the links meeting `Ξ` have the same decompositions in
the class on the intersecting plaquettes. -/
theorem IsRegularDecompositionMeets.congr {U : LatticeLink X ι → unitary A}
    {A' : LatticeLink X ι → A} {P P' : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)}
    (hPP' : ∀ l, l.Meets e Ξ → P.1 l = P'.1 l ∧ P.2 l = P'.2 l)
    (h : IsRegularDecompositionMeets e G hG Ξ ξ α₀ α₁ γ₀ side b U A' P) :
    IsRegularDecompositionMeets e G hG Ξ ξ α₀ α₁ γ₀ side b U A' P' := by
  obtain ⟨hU, hdec, hi, hii, ⟨W, hWc, hW, h14⟩, hJ⟩ := h
  refine ⟨hU, fun l hl ↦ ⟨(hdec l hl).1, (hPP' l hl).1.symm.trans (hdec l hl).2⟩, hi, hii,
    ⟨W, hWc, fun l hl ↦ (hW l hl).trans (hPP' l hl).1, h14⟩, fun l hl ↦ ?_⟩
  rw [← (hPP' l hl).2]
  exact hJ l hl

/-- **Companion 3: the real pairs are members**: a `G`-valued field `U` on the torus whose
plaquettes intersecting `Ξ` are within `α₀ ξ²` of `1` and which satisfies the cube gauge
condition, with `A′ = 0` and a `𝔤^c`-valued current `|𝐉| < γ₀` on the links meeting `Ξ`, is a
decomposition of the pair `(U, 𝐉)` in the class on the intersecting plaquettes, for every
`α₁ > 0` (the extension is `U` itself). -/
theorem isRegularDecompositionMeets_toUnits {U : LatticeLink X ι → unitary A}
    {J : LatticeLink X ι → A} (hU : ∀ l, U l ∈ G)
    (h11 : PlaquettesMeetingNearOne e Ξ (α₀ * ξ ^ 2) (Unitary.toUnits ∘ U))
    (h12 : HasCubeGauge e G hG Ξ ξ side b U) (hα₁ : 0 < α₁)
    (hJ : ∀ l, l.Meets e Ξ → J l ∈ Unitary.complexLieAlgebra G hG ∧ ‖J l‖ < γ₀) :
    IsRegularDecompositionMeets e G hG Ξ ξ α₀ α₁ γ₀ side b U 0 (Unitary.toUnits ∘ U, J) :=
  ⟨hU, fun l _ ↦ ⟨LieSubalgebra.zero_mem _, by rw [twistedField_zero]⟩, ⟨h11, h12⟩,
    ⟨fun l _ ↦ by simpa using hα₁, fun l ν _ ↦ by simpa using hα₁⟩,
    ⟨Unitary.toUnits ∘ U, fun l _ ↦ Unitary.toUnits_mem_complexification (hU l),
      fun _ _ ↦ rfl, h11⟩, hJ⟩

/-- **Companion 3 at the flat pair**: `(1, 0)` with `U = 1`, `A′ = 0` is a member for all
positive constants. -/
theorem isRegularDecompositionMeets_one (hc : 0 < α₀ * ξ ^ 2) (hα₁ : 0 < α₁) (hγ₀ : 0 < γ₀)
    (hb : 0 < b) :
    IsRegularDecompositionMeets e G hG Ξ ξ α₀ α₁ γ₀ side b 1 0
      (Unitary.toUnits ∘ (1 : LatticeLink X ι → unitary A), 0) := by
  refine isRegularDecompositionMeets_toUnits (fun _ ↦ G.one_mem) (fun p _ ↦ ?_)
    (hasCubeGauge_one e hb) hα₁ fun l _ ↦ ⟨by simp [zero_mem], by simpa using hγ₀⟩
  have h : (Unitary.toUnits ∘ (1 : LatticeLink X ι → unitary A)) = 1 :=
    funext fun _ ↦ map_one _
  simpa [h, plaquetteHolonomy, squareHolonomy] using hc

end LatticeGauge
