/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryTests

/-!
# The canonical axial representative of a minimal orbit and the finite totals

`YM3/YM3_main.tex` @5d883a6, Proposition prop:critical-orbit-gauge (L3239–3250: "Suppose the
minimal orbit exists and condition (I-3-97) holds. For every real reference configuration `U₀` …
`𝒞(𝐁, V) ∩ Ax°(𝐁, U₀) = {U°_𝐁(V; U₀)}`. This defines `U°_𝐁(V; U₀)`; set
`U°_𝐁(V) = U°_𝐁(V; 𝟏)`"), the backgrounds induced by block fields (L3286–3296: for `V ∈ 𝒱_k` and
the constant whole-torus sequence `U_k(V) = U_𝐁(V)`, whose unique absolute tower representative
is `U^ax_𝐁(V) = U°_𝐁(V)`), and the finite totals (II-16-38, L42715–42730).

* `IsOrbitAxial L N K o Ω A V r U₀ U`: `U ∈ 𝒞(𝐁, V; r) ∩ Ax°(𝐁, U₀)` (YM3-HIST's `criticalClass`
  and the free-node axial gauge `IsFreeNodeAxial` on the reduced rows, for the combs of the order
  `o`); `orbitAxialDefined`: exactly one such `U`; `orbitAxialRep`: that `U`, `U°_𝐁(V; U₀)`, on the
  domain, the flat field off it. Witness: over the empty region sequence the domain holds and the
  representative is `1` (`orbitAxialDefined_empty`, `orbitAxialRep_empty`). The representative
  lies in the critical class (`orbitAxialRep_mem_criticalClass`); when the minimal orbit exists it
  is a residual gauge transform of every element of the orbit (`orbitAxialRep_mem_residualOrbit`,
  def:regular-critical L3219–3222), so invariant functions take their common value at it.
* `ConstructionData.blockBackground D o N K j W`: **the canonical axial representative `U_j(W)`**
  of the minimal background orbit of a level-`j` block field (II-16-38, L42726; L3286–3296): `U°_𝐁`
  of the constant whole-torus sequence of depth `j` (`truncatedDomains (fun _ ↦ univ) j`) over the
  induced datum `M_𝐁(Q^{s*}_j W)` (`liftedDatum`, I-3-75; I-3-78 at `Ω = T`) at the radius `ε_v`.
* `restrictPair e Ξ Q`: a pair on the links meeting `Ξ` (`Bd(X)`), extended by the identity and
  zero (the pair part of `restrictTriple`, II-16-16 at `λ = 1`).
* `ConstructionData.finiteTotal D o N K j E g W`: **the total** (II-16-38)
  `𝒫[E](W) = ∑_z ∑_{X ∋ z} E(X, (U_j(W), J^{(j)}(U_j(W)))|_{Bd(X)}, z)`: the real pair `realPair` at
  level `j` (L37305–37307: evaluation at a real configuration is evaluation at `(U, J^{(j)}(U))`,
  the current at spacing `η_j`, no projection), summed over the points `z` of `𝕋^{(j)}` and the
  domains `X` of level `j` containing them (`domainPoints`). Its domain (the minimal orbit exists,
  the representative is defined and every displayed pair lies in the term domains, L42718–42719)
  is stated where it is used.

The source writes `U°` also for the axial representative of Theorem I-58-22 (W118's
`axialCritical`, the critical orbit in the class `𝔘′_k(a_orb)`); the minimal orbit is the
critical class at `ε_v`, and the two agree when the I-58-22 orbit lies in that class
(L43058–43063); that identification is owed with I-58-22.

NOT here (owed, lgt Divergences YM3-STEP-PROGRAMME): Proposition I-3-96 (existence and uniqueness
of the axial representative in a minimal orbit under (I-3-97)); the isometry invariance II-55-67
and the limit II-129-74 of the totals of the regular companion, which give the signed bond law
II-129-77 (`signedBondLaw_regularHessian_of_tendsto`, HessianWard).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-! ### The canonical axial representative of a minimal orbit -/

section Orbit

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

variable (L N K) in
/-- **The defining conditions of `U°_𝐁(V; U₀)`** (prop:critical-orbit-gauge, L3242–3250): `U` is in
the critical class `𝒞(𝐁, V; r)` (`criticalClass`, def:regular-critical L3214–3218) and in the
free-node axial gauge `Ax°(𝐁, U₀)` (`IsFreeNodeAxial` on the reduced rows, Definition I-3-95). -/
def IsOrbitAxial (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (V : (i : Fin (K + 1)) → ↥(reducedRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ)
    (r : ℝ) (U₀ U : LevelField ι n L N K) : Prop :=
  U ∈ criticalClass L N K Ω A V r ∧ IsFreeNodeAxial L N K o Ω (reducedRows L N K Ω) A U₀ U

variable (L N K) in
/-- **The domain of `U°_𝐁(V; U₀)`**: exactly one configuration satisfies the defining conditions
(the source asserts it when the minimal orbit exists and (I-3-97) holds, Proposition I-3-96,
owed). -/
def orbitAxialDefined (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (V : (i : Fin (K + 1)) → ↥(reducedRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ)
    (r : ℝ) (U₀ : LevelField ι n L N K) : Prop :=
  ∃! U, IsOrbitAxial L N K o Ω A V r U₀ U

variable (L N K) in
open Classical in
/-- **The axial representative `U°_𝐁(V; U₀)` of the critical class** (prop:critical-orbit-gauge,
L3245–3247: "`𝒞(𝐁, V) ∩ Ax°(𝐁, U₀) = {U°_𝐁(V; U₀)}`. This defines `U°_𝐁(V; U₀)`"): the unique
configuration satisfying the defining conditions on their domain, the flat field `1` off it. -/
noncomputable def orbitAxialRep (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (V : (i : Fin (K + 1)) → ↥(reducedRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ)
    (r : ℝ) (U₀ : LevelField ι n L N K) : LevelField ι n L N K :=
  if h : orbitAxialDefined L N K o Ω A V r U₀ then h.exists.choose else 1

section Lemmas

variable {o : List ι} {Ω : ℕ → Finset (BareSite ι L N K)}
  {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
  {V : (i : Fin (K + 1)) → ↥(reducedRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ} {r : ℝ}
  {U₀ : LevelField ι n L N K}

/-- **On its domain the representative satisfies the defining conditions.** -/
theorem isOrbitAxial_orbitAxialRep (h : orbitAxialDefined L N K o Ω A V r U₀) :
    IsOrbitAxial L N K o Ω A V r U₀ (orbitAxialRep L N K o Ω A V r U₀) := by
  simp only [orbitAxialRep, h, ↓reduceDIte]
  exact h.exists.choose_spec

/-- **On its domain the representative is the only solution** of the defining conditions. -/
theorem eq_orbitAxialRep (h : orbitAxialDefined L N K o Ω A V r U₀) {U : LevelField ι n L N K}
    (hU : IsOrbitAxial L N K o Ω A V r U₀ U) : U = orbitAxialRep L N K o Ω A V r U₀ :=
  h.unique hU (isOrbitAxial_orbitAxialRep h)

/-- Off its domain the representative is the flat field. -/
theorem orbitAxialRep_of_not (h : ¬ orbitAxialDefined L N K o Ω A V r U₀) :
    orbitAxialRep L N K o Ω A V r U₀ = 1 := by
  simp only [orbitAxialRep, h, ↓reduceDIte]

/-- **The representative lies in the critical class** `𝒞(𝐁, V; r)`. -/
theorem orbitAxialRep_mem_criticalClass (h : orbitAxialDefined L N K o Ω A V r U₀) :
    orbitAxialRep L N K o Ω A V r U₀ ∈ criticalClass L N K Ω A V r :=
  (isOrbitAxial_orbitAxialRep h).1

/-- **The representative is in the minimal orbit** (def:regular-critical, L3219–3224): when the
minimal orbit exists, the representative is a residual gauge transform of every element `U` of the
critical class, in particular of `U_𝐁(V)` (`orbitRep`); a function invariant on the orbit takes its
common value at it. -/
theorem orbitAxialRep_mem_residualOrbit (hmin : IsMinimalOrbit L N K Ω A V r)
    (h : orbitAxialDefined L N K o Ω A V r U₀) {U : LevelField ι n L N K}
    (hU : U ∈ criticalClass L N K Ω A V r) :
    orbitAxialRep L N K o Ω A V r U₀ ∈ residualOrbit L N K Ω U := by
  rw [← hmin.2 U hU]
  exact orbitAxialRep_mem_criticalClass h

end Lemmas

/-- **Witness of the domain**: over a datum of the empty region sequence the critical class is the
flat field (`isMinimalOrbit_empty`), which is in the free-node axial gauge relative to itself, so
`U°_𝐁(V; 𝟏)` is defined (`r > 0`). -/
theorem orbitAxialDefined_empty [Nonempty n] (o : List ι)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (V : (i : Fin (K + 1)) →
      ↥(reducedRows L N K (fun _ ↦ (∅ : Finset (BareSite ι L N K))) i) →
        Matrix.specialUnitaryGroup n ℂ) {r : ℝ} (hr : 0 < r) :
    orbitAxialDefined L N K o (fun _ ↦ ∅) A V r 1 := by
  have hflat : ∀ U ∈ criticalClass L N K (fun _ ↦ (∅ : Finset (BareSite ι L N K))) A V r,
      U = 1 := fun U hU ↦ funext fun b ↦ hU.1 b fun h ↦ Finset.notMem_empty _ h.1
  obtain ⟨U, hU⟩ := (isMinimalOrbit_empty (L := L) (N := N) (K := K) A V hr).1
  have h1 := hflat U hU
  subst h1
  exact ⟨1, ⟨hU, isFreeNodeAxial_self _ _ _ _ _⟩, fun U' hU' ↦ hflat U' hU'.1⟩

/-- **Witness**: over the empty region sequence `U°_𝐁(V) = 1`. -/
theorem orbitAxialRep_empty [Nonempty n] (o : List ι)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (V : (i : Fin (K + 1)) →
      ↥(reducedRows L N K (fun _ ↦ (∅ : Finset (BareSite ι L N K))) i) →
        Matrix.specialUnitaryGroup n ℂ) {r : ℝ} (hr : 0 < r) :
    orbitAxialRep L N K o (fun _ ↦ ∅) A V r 1 = 1 :=
  funext fun b ↦ (orbitAxialRep_mem_criticalClass (orbitAxialDefined_empty o A V hr)).1 b
    fun h ↦ Finset.notMem_empty _ h.1

end Orbit

/-! ### Pairs on the bonds of a domain -/

section Restrict

variable {X ι A : Type*} [AddCommGroup X] [Monoid A] [Zero A]

open Classical in
/-- **A pair on the links meeting `Ξ`** (`(𝐔, 𝐉)|_{Bd(X)}`, II-16-38 with II-16-16 at `λ = 1`,
L37219–37223): the configuration and the current on the links with an end point in `Ξ`, the
identity and zero on the other links (the convention of `restrictTriple`). -/
noncomputable def restrictPair (e : ι → X) (Ξ : Set X)
    (Q : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)) :
    (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A) :=
  (fun l ↦ if l.Meets e Ξ then Q.1 l else 1, fun l ↦ if l.Meets e Ξ then Q.2 l else 0)

/-- **Witness**: on the whole lattice the restriction is the pair itself. -/
theorem restrictPair_univ (e : ι → X) (Q : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)) :
    restrictPair e Set.univ Q = Q := by
  have h (l : LatticeLink X ι) : l.Meets e Set.univ := by
    simp [LatticeLink.Meets]
  refine Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_) <;> simp [restrictPair, h]

end Restrict

/-! ### The finite totals -/

namespace ConstructionData

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) [NeZero D.L]

/-- **The canonical axial representative `U_j(W)` of the minimal background orbit** of a level-`j`
block field `W` (II-16-38, L42726: "Here `U_j(W)` denotes the canonical axial representative";
L3286–3296: `U_k(V) = U_𝐁(V)` for the constant whole-torus sequence, with absolute tower
representative `U°_𝐁(V)`): `U°_𝐁(M_𝐁(Q^{s*}_j W); 𝟏)` (`orbitAxialRep`) for the constant
whole-torus sequence of depth `j` (`truncatedDomains (fun _ ↦ univ) j`), the induced datum
(`liftedDatum`, I-3-75; I-3-78 at `Ω = T`), YM3's one-step maps `stepMean` and the radius `ε_v` of
the minimal orbit (def:regular-critical, L3214–3218). -/
noncomputable def blockBackground (o : List ι) (N K j : ℕ) [NeZero N]
    (W : LevelField ι n D.L N (K - j)) : LevelField ι n D.L N K :=
  orbitAxialRep D.L N K o (truncatedDomains (fun _ ↦ univ) j) (stepMean D N)
    (D.liftedDatum N K (truncatedDomains (fun _ ↦ univ) j) j W) D.εv 1

open Classical in
/-- **The total of a pointed family at a block field** (II-16-38, L42721–42725):
`𝒫[E](W) = ∑_z ∑_{X ∋ z} E(X, (U_j(W), J^{(j)}(U_j(W)))|_{Bd(X)}, z)`, the pair the real pair
(`realPair`, L37305–37307: the current at spacing `η_j = L^{-j}`, no projection) of the canonical
axial representative `U_j(W)` (`blockBackground`) restricted to the links meeting the sites of `X`
(`restrictPair`), the sums over the points `z` of the level-`j` lattice and the domains `X` of
level `j` containing them (`domainPoints`), at the coupling argument `g` of the family. -/
noncomputable def finiteTotal (o : List ι) (N K j : ℕ) [NeZero N]
    [NeZero (cubeCount (towerSize D.L N K) D.M D.L j)] (E : Pointed ι n D.L N K D.M) (g : ℝ)
    (W : LevelField ι n D.L N (K - j)) : ℂ :=
  haveI : NeZero (towerSize D.L N (K - j)) := ⟨(towerSize_pos (K - j)).ne'⟩
  ∑ z : ι → ZMod (towerSize D.L N (K - j)),
    ∑ X ∈ (univ.filter fun X : Region ι D.L N K D.M j ↦ z ∈ domainPoints D.L N K D.M j X),
      E j X z g (restrictPair (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L j X)
        (realPair (towerSize D.L N K) D.L (ContinuousLinearMap.id ℂ (Matrix n n ℂ)) j
          (toUnitaryLevelField (D.blockBackground o N K j W))))

end ConstructionData

end LatticeGauge.LargeField
