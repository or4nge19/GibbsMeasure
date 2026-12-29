/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FrozenExterior
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepCritical

/-!
# The curvature of mixed data

T. Bałaban, CMP 102b (1985) 255, (7), p. 257. The data `V` of the variational problem live on the
mixed lattice `𝔅_k = ⋃_j Λ_j`, a bond of `Λ_j` being a bond of the lattice of spacing `L^j η`. The
regularity assumption of Theorem 1 is `|(∂V)(p′) - 1| < ε₁` for the plaquettes `p′` of every
`Λ_j`. A plaquette `p′` of `Λ_j` may cross the boundary of `Λ_j`; then a bond of `∂p′` outside
`Λ_j` has both end points in `Λ_{j-1}`, and its value is the average `V̄_b` of the finer data.

On the carrier (`MixedField`, `mixedData`, the levels `i = K - j` of the tower):

* `IsMixedPlaquette Ω i p`: the plaquettes of `Λ_{K-i}` at level `i`, those with a corner in
  `Ω_{K-i}` and none in `Ω_{K-i+1}` (CMP 99 (1985) 75, (1.7): a plaquette lies in a domain if a
  corner does);
* `mixedLink Φ i b`: the data `Φ i b` on a retained bond, and on another bond the block average of
  the data of the next finer level (`extendRetained`, the data extended by `1`);
* `mixedHolonomy`, `MixedCurvatureSmall Ω ε₁ Φ`: (7).

The bonds of a plaquette of `Λ_{K-i}` that carry data are the same for the two readings of
CMP 99 (1.5) (site difference or bond difference), since such a plaquette has no corner in
`Ω_{K-i+1}`.

**Compatibility with the averages.** The averages of a finest field are consistent along the
tower: `finestAverage_succ`, `M_i` of the average on level `i + 1` is the average on level `i`
(from `levelAverage_succ_left`, the iterated average with its coarsest step outermost). Hence, when
the read links of the block average on the bonds of `∂p` off the data lie in the retained bonds of
the next level (`IsMixedCone`), the mixed holonomy of the data of `U` is the holonomy of the
average of `U` (`mixedHolonomy_mixedData`), and (7) for `mixedData Ω U` is the curvature bound
of the averages of `U` on the plaquettes of the `Λ_j` (`mixedCurvatureSmall_mixedData_iff`).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ}

/-! ### The averages along the tower -/

section Tower

omit [LinearOrder ι] in
/-- The block average of fields equal across equal levels. -/
theorem heq_torusSpecialUnitaryBlockAverageMap {a a' : ℕ} (h : a = a')
    {U : LevelField ι n L N (a + 1)} {U' : LevelField ι n L N (a' + 1)} (hU : HEq U U') :
    HEq (torusSpecialUnitaryBlockAverageMap L (towerSize L N a) U)
      (torusSpecialUnitaryBlockAverageMap L (towerSize L N a') U') := by
  subst h
  rw [eq_of_heq hU]

omit [LinearOrder ι] in
/-- The iterated average of fields equal across equal levels, for every family of one-step
maps `A` (by default the double-contour average). -/
theorem heq_levelAverage {m m' k k' : ℕ} (hm : m = m') (hk : k = k')
    {U : LevelField ι n L N (m + k)} {U' : LevelField ι n L N (m' + k')} (hU : HEq U U')
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) :
    HEq (fun c ↦ levelAverage L N m k U c A) (fun c ↦ levelAverage L N m' k' U' c A) := by
  subst hm
  subst hk
  rw [eq_of_heq hU]

omit [LinearOrder ι] in
/-- **The iterated average with its coarsest step outermost**: `M^{k+1} = M ∘ M^k`, the last
step from level `m + 1` to level `m`, for every family of one-step maps `A` (by default the
double-contour average). -/
theorem levelAverage_succ_left (m : ℕ)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) :
    ∀ (k : ℕ) (U : LevelField ι n L N (m + (k + 1))) (U' : LevelField ι n L N (m + 1 + k)),
      HEq U U' → (fun c ↦ levelAverage L N m (k + 1) U c A) =
        A m (fun c ↦ levelAverage L N (m + 1) k U' c A)
  | 0, U, U', hU => by
    have h : U = U' := eq_of_heq hU
    subst h
    rfl
  | k + 1, U, U', hU => by
    have hA {a a' : ℕ} (h : a = a') {V : LevelField ι n L N (a + 1)}
        {V' : LevelField ι n L N (a' + 1)} (hV : HEq V V') : HEq (A a V) (A a' V') := by
      subst h
      rw [eq_of_heq hV]
    exact levelAverage_succ_left m A k _ _ (hA (by omega) hU)

omit [LinearOrder ι] in
/-- **The averages of a finest field are consistent along the tower**: below the finest level,
the average on level `i` is the block average of the average on level `i + 1`, for every family
of one-step maps `A` (by default the double-contour average). -/
theorem finestAverage_succ {i : ℕ} (hi : i + 1 ≤ K) (U : LevelField ι n L N K)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) :
    (fun b ↦ finestAverage L N i U b A) =
      A i (fun b ↦ finestAverage L N (i + 1) U b A) := by
  have h1 : i ≤ K := by omega
  unfold finestAverage
  simp only [h1, hi, ↓reduceDIte]
  have hk : K - i = K - (i + 1) + 1 := by omega
  have hK : K = i + (K - (i + 1) + 1) := by omega
  have e : LevelField ι n L N K = LevelField ι n L N (i + (K - (i + 1) + 1)) :=
    congrArg (LevelField ι n L N) hK
  refine (eq_of_heq (heq_levelAverage (L := L) (N := N) (n := n) rfl hk
    ((cast_heq _ U).trans (cast_heq e U).symm) A)).trans ?_
  exact levelAverage_succ_left i A _ _ _ ((cast_heq e U).trans (cast_heq _ U).symm)

variable (L N K) in
/-- **The finest lift of a site of level `i`**: its iterated block centre on the finest level
(`levelCenter`), the point at which a gauge transformation of the finest field acts on the average
of level `i` (`finestAverage_gaugeTransform`). -/
noncomputable def towerLift (i : ℕ) (z : ι → ZMod (towerSize L N i)) :
    ι → ZMod (towerSize L N K) :=
  if h : i ≤ K then
    cast (congrArg (fun a ↦ ι → ZMod (towerSize L N a)) (Nat.add_sub_cancel' h))
      (levelCenter L N i (K - i) z)
  else 0

/-- **The iterated averages by gauge-covariant one-step maps, read through a cast of the level**,
are gauge covariant (`levelAverage_gaugeTransform_of_covariant`). -/
theorem levelAverage_cast_gaugeTransform [NeZero L] [NeZero N]
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n L N (j + 1)),
      A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter L (towerSize L N j)) (A j U)) {i k b : ℕ} (h : i + k = b)
    (u : (ι → ZMod (towerSize L N b)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n L N b) :
    (fun c ↦ levelAverage L N i k (cast (congrArg (LevelField ι n L N) h.symm)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)) c A) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u ∘ fun z ↦ cast (congrArg (fun a ↦ ι → ZMod (towerSize L N a)) h)
          (levelCenter L N i k z))
        (fun c ↦ levelAverage L N i k (cast (congrArg (LevelField ι n L N) h.symm) U) c A) := by
  obtain rfl : ‹DecidableEq ι› = fun a b ↦ LinearOrder.toDecidableEq a b := Subsingleton.elim _ _
  subst h
  exact levelAverage_gaugeTransform_of_covariant hA i k u U

/-- **The averages of a finest field by gauge-covariant one-step maps are gauge covariant**: under
a gauge transformation `u` of the finest field, the average on level `i ≤ K` moves by `u` at the
finest lifts (`towerLift`). -/
theorem finestAverage_gaugeTransform_of_covariant [NeZero L] [NeZero N]
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n L N (j + 1)),
      A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter L (towerSize L N j)) (A j U))
    {i : ℕ} (hi : i ≤ K) (u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n L N K) :
    (fun b ↦ finestAverage L N i
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) b A) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u ∘ towerLift L N K i) (fun b ↦ finestAverage L N i U b A) := by
  unfold finestAverage towerLift
  simp only [hi, ↓reduceDIte]
  exact levelAverage_cast_gaugeTransform hA (Nat.add_sub_cancel' hi) u U

/-- **Gauge covariance of the averages of a finest field** (the double-contour average (0.4):
`finestAverage_gaugeTransform_of_covariant`): under a gauge transformation `u` of the finest
field, the average on level `i` moves by `u` at the finest lifts (`towerLift`). -/
theorem finestAverage_gaugeTransform [NeZero L] [NeZero N] {i : ℕ} (hi : i ≤ K)
    (u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n L N K) :
    finestAverage L N i (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u ∘ towerLift L N K i) (finestAverage L N i U) :=
  finestAverage_gaugeTransform_of_covariant
    (fun _ u U ↦ torusSpecialUnitaryBlockAverageMap_gaugeTransform u U) hi u U

end Tower

/-! ### Mixed plaquettes and their holonomy -/

section Mixed

variable [NeZero L] [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

variable (Ω) in
/-- **The data of a level extended by `1`** off its retained bonds. -/
noncomputable def extendRetained (Φ : MixedField ι n L N K Ω) (i : Fin (K + 1)) :
    LevelField ι n L N i :=
  fun b ↦ if h : b ∈ retainedBonds L N K Ω i then Φ i ⟨b, h⟩ else 1

variable (Ω) in
/-- **The value of the mixed data on a bond** (CMP 102b (1985) (7)): the data `Φ i b` on a
retained bond of level `i`; on another bond, the block average `V̄_b` of the data of level
`i + 1` (extended by `1`, `extendRetained`); `1` at the finest level. -/
noncomputable def mixedLink (Φ : MixedField ι n L N K Ω) (i : Fin (K + 1))
    (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) : Matrix.specialUnitaryGroup n ℂ :=
  if h : b ∈ retainedBonds L N K Ω i then Φ i ⟨b, h⟩
  else if hi : (i : ℕ) + 1 ≤ K then
    torusSpecialUnitaryBlockAverageMap L (towerSize L N i) (extendRetained Ω Φ ⟨i + 1, by omega⟩) b
  else 1

variable (Ω) in
/-- **The plaquettes of `Λ_{K-i}`** at level `i` (CMP 102b (1985) (7); CMP 99 (1985) 75, (1.5),
(1.7)): a corner in `Ω_{K-i}` and, below the coarsest level, none in `Ω_{K-i+1}`. -/
def IsMixedPlaquette (i : Fin (K + 1)) (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι) :
    Prop :=
  (p.site ∈ (Ω (K - i)).image (towerIndex L N K i) ∨
    p.site + Pi.single p.dir1 1 ∈ (Ω (K - i)).image (towerIndex L N K i) ∨
    p.site + Pi.single p.dir2 1 ∈ (Ω (K - i)).image (towerIndex L N K i) ∨
    p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ (Ω (K - i)).image (towerIndex L N K i)) ∧
  ((i : ℕ) = 0 ∨ (p.site ∉ (Ω (K - i + 1)).image (towerIndex L N K i) ∧
    p.site + Pi.single p.dir1 1 ∉ (Ω (K - i + 1)).image (towerIndex L N K i) ∧
    p.site + Pi.single p.dir2 1 ∉ (Ω (K - i + 1)).image (towerIndex L N K i) ∧
    p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∉
      (Ω (K - i + 1)).image (towerIndex L N K i)))

variable (Ω) in
/-- **The holonomy of the mixed data** around a plaquette of level `i`: `(∂V)(p′)` of
CMP 102b (1985) (7). -/
noncomputable def mixedHolonomy (Φ : MixedField ι n L N K Ω) (i : Fin (K + 1))
    (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι) : Matrix.specialUnitaryGroup n ℂ :=
  plaquetteHolonomy (Pi.single · 1) (mixedLink Ω Φ i) p

variable (Ω) in
/-- **The curvature of the mixed data is small** (CMP 102b (1985) (7)): `|(∂V)(p′) - 1| < ε₁` on
the plaquettes of every `Λ_j`. -/
def MixedCurvatureSmall (ε₁ : ℝ) (Φ : MixedField ι n L N K Ω) : Prop :=
  ∀ (i : Fin (K + 1)) (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι),
    IsMixedPlaquette Ω i p →
      ‖((mixedHolonomy Ω Φ i p : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < ε₁

/-! ### Compatibility with the averages of a finest field -/

variable (Ω) in
/-- **The read cone of a bond off the data lies in the data of the next level**: either `b` is
retained at level `i`, or `i` is not the finest level and the links read by the block average on
`b` are retained at level `i + 1`. -/
def IsMixedCone (i : Fin (K + 1)) (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) : Prop :=
  b ∈ retainedBonds L N K Ω i ∨ ∃ hi : (i : ℕ) + 1 ≤ K,
    ∀ l ∈ blockAverageReadLinks L (towerSize L N i) b,
      l ∈ retainedBonds L N K Ω ⟨i + 1, by omega⟩

/-- **The mixed data of a finest field read the averages of the field** on a bond whose read cone
lies in the data. -/
theorem mixedLink_mixedData {U : LevelField ι n L N K} {i : Fin (K + 1)}
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι} (hb : IsMixedCone Ω i b) :
    mixedLink Ω (mixedData Ω U) i b = finestAverage L N i U b := by
  obtain rfl : ‹DecidableEq ι› = fun a b ↦ LinearOrder.toDecidableEq a b := Subsingleton.elim _ _
  unfold mixedLink
  by_cases h : b ∈ retainedBonds L N K Ω i
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    obtain ⟨hi, hcone⟩ := hb.resolve_left h
    rw [dite_eq_left_of_eq_true (eq_true hi)]
    have hext : ∀ l ∈ blockAverageReadLinks L (towerSize L N i) b,
        (extendRetained Ω (mixedData Ω U) ⟨i + 1, by omega⟩ :
          LatticeLink (ι → ZMod (L * towerSize L N i)) ι → Matrix.specialUnitaryGroup n ℂ) l =
        (finestAverage L N (i + 1) U :
          LatticeLink (ι → ZMod (L * towerSize L N i)) ι → Matrix.specialUnitaryGroup n ℂ) l := by
      intro l hl
      have hl' := hcone l hl
      exact dite_eq_left_of_eq_true (eq_true hl')
    exact (torusSpecialUnitaryBlockAverageMap_apply_congr hext).trans
      (congrFun (finestAverage_succ hi U) b).symm

/-- **The mixed holonomy of the data of a finest field is the holonomy of its average** on a
plaquette whose four bonds have their read cones in the data. -/
theorem mixedHolonomy_mixedData {U : LevelField ι n L N K} {i : Fin (K + 1)}
    {p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι}
    (hp : ∀ b ∈ p.links (Pi.single · 1), IsMixedCone Ω i b) :
    mixedHolonomy Ω (mixedData Ω U) i p =
      plaquetteHolonomy (Pi.single · 1) (finestAverage L N i U) p := by
  have hl : ∀ b ∈ p.links (Pi.single · (1 : ZMod (towerSize L N i))),
      mixedLink Ω (mixedData Ω U) i b = finestAverage L N i U b :=
    fun b hb ↦ mixedLink_mixedData (hp b hb)
  simp only [mixedHolonomy, plaquetteHolonomy, squareHolonomy]
  rw [hl _ (by simp [LatticePlaquette.mem_links]), hl _ (by simp [LatticePlaquette.mem_links]),
    hl _ (by simp [LatticePlaquette.mem_links]), hl _ (by simp [LatticePlaquette.mem_links])]

/-- **(7) for the data of a finest field** (`MixedCurvatureSmall` read on `mixedData`): when the
bonds of the plaquettes of the `Λ_j` have their read cones in the data, the mixed data of `U` have
curvature `< ε₁` iff the averages of `U` on every level have plaquette holonomies within `ε₁` of
`1` on the plaquettes of the `Λ_j`. -/
theorem mixedCurvatureSmall_mixedData_iff {U : LevelField ι n L N K} {ε₁ : ℝ}
    (hcone : ∀ (i : Fin (K + 1)) (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι),
      IsMixedPlaquette Ω i p → ∀ b ∈ p.links (Pi.single · 1), IsMixedCone Ω i b) :
    MixedCurvatureSmall Ω ε₁ (mixedData Ω U) ↔
      ∀ (i : Fin (K + 1)) (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι),
        IsMixedPlaquette Ω i p →
          ‖((plaquetteHolonomy (Pi.single · 1) (finestAverage L N i U) p :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < ε₁ := by
  refine forall_congr' fun i ↦ forall_congr' fun p ↦ forall_congr' fun hp ↦ ?_
  rw [mixedHolonomy_mixedData (hcone i p hp)]

/-- **A gauge transformation trivial at the lifted end points of the retained bonds keeps the
mixed data** by gauge-covariant one-step maps. -/
theorem mixedData_gaugeTransform_eq_of_covariant
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n L N (j + 1)),
      A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter L (towerSize L N j)) (A j U))
    (u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n L N K)
    (hu : ∀ (i : Fin (K + 1)) (b : LatticeLink (ι → ZMod (towerSize L N i)) ι),
      b ∈ retainedBonds L N K Ω i →
        u (towerLift L N K i b.site) = 1 ∧
          u (towerLift L N K i (b.target (Pi.single · 1))) = 1) :
    (fun i b ↦ mixedData Ω
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) i b A) =
      fun i b ↦ mixedData Ω U i b A := by
  funext i b
  simp only [mixedData]
  refine (congrFun (finestAverage_gaugeTransform_of_covariant hA (Nat.le_of_lt_succ i.2) u U)
    b.1).trans ?_
  rw [gaugeTransform_apply, Function.comp_apply, Function.comp_apply, (hu i b.1 b.2).1,
    (hu i b.1 b.2).2, one_mul, inv_one, mul_one]

/-- **A gauge transformation fixing the lifted end points of the retained bonds keeps the mixed
data** (RS14 §10.4, `mixedData_gaugeTransform_eq_of_fixesMixedCenters`; the double-contour average
(0.4): `mixedData_gaugeTransform_eq_of_covariant`): if `u` is `1` at the finest lifts of both end
points of every retained bond of every level, `mixedData Ω (u • U)` is `mixedData Ω U`. -/
theorem mixedData_gaugeTransform_eq
    (u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n L N K)
    (hu : ∀ (i : Fin (K + 1)) (b : LatticeLink (ι → ZMod (towerSize L N i)) ι),
      b ∈ retainedBonds L N K Ω i →
        u (towerLift L N K i b.site) = 1 ∧
          u (towerLift L N K i (b.target (Pi.single · 1))) = 1) :
    mixedData Ω (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      mixedData Ω U :=
  mixedData_gaugeTransform_eq_of_covariant
    (fun _ u U ↦ torusSpecialUnitaryBlockAverageMap_gaugeTransform u U) u U hu

end Mixed

end LatticeGauge.LargeField
