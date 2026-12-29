/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalGaussian
public import GibbsMeasure.Model.LatticeGauge.ComplexTowerRegion
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexLocality

/-!
# The new averages of a tower over a level, and the read region of the real coordinate

The torus `(ℤ/L^{a + k} N)^ι` of the tower over `(ℤ/N)^ι` is the finest torus of the tower of
depth `k` over `(ℤ/n_a)^ι`, `n_a = L^a N` (`towerSize_add`), but not definitionally; the fields
of the two are identified through the cast of residues `castLink` (the identity for equal moduli).
Every object of the tower is defined by a downward recursion from the finest level, one step per
level, and one step commutes with the cast (`rule_apply_castLink₂`). Hence the level `a + j` of
the tower of depth `a + k` over `(ℤ/N)^ι` IS the level `j` of the tower of depth `k` over
`(ℤ/n_a)^ι`, for

* the root averages: `levelFieldN_towerSize_castLink`;
* the new averages (CMP 98 (1985), 17, (90)–(91)): `towerNewAverage_towerSize_castLink`, and in
  the units `towerNewAverageUnits_towerSize_castLink`;
* Bałaban's `Q_j(U, ·)` and its continuation: `towerNewCoord_towerSize_castLink`,
  `towerNewCoordC_towerSize_castLink`.

In particular a row of level `a` of the tower `(N, a + k)` is a row of level `0` of the tower
`(n_a, k)`, for every input, with no change of scale.

**The read region of the real coordinate.** The real forms of the locality of the continued chart
(`NewAverageComplexLocality`): `stepNewAverage_apply_congr_of_read` (one step, two backgrounds),
`towerNewAverage_apply_congr`, `towerNewCoord_apply_congr` (a family of links closed under the
reads of one step) and `towerNewCoord_apply_congr_of_towerIndex` (the two end blocks of `c`).
-/

@[expose] public section

open Complex

namespace LatticeGauge

open LargeField

/-- **A two-field rule commutes with the cast along an equality of sides** (the two-field form
of `LargeField.rule_apply_castLink`): for a rule `𝓐` (one map per torus side `M`, from two fields
of `(ℤ/L M)^ι` to the fields of `(ℤ/M)^ι`) and `s = s'`, the map at `s` read on `(ℤ/s')^ι` is the
map at `s'` of the two fields read on `(ℤ/L s')^ι` through `castLink`. -/
theorem rule_apply_castLink₂ {ι G G₀ : Type*} {L s s' : ℕ} (h : s = s')
    (𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → G₀) →
      (LatticeLink (ι → ZMod (L * M)) ι → G) → LatticeLink (ι → ZMod M) ι → G)
    (V₀ : LatticeLink (ι → ZMod (L * s)) ι → G₀) (V : LatticeLink (ι → ZMod (L * s)) ι → G)
    (l : LatticeLink (ι → ZMod s') ι) :
    𝓐 s V₀ V (castLink s' s l) =
      𝓐 s' (fun l' ↦ V₀ (castLink (L * s') (L * s) l'))
        (fun l' ↦ V (castLink (L * s') (L * s) l')) l := by
  subst h
  simp only [castLink_self]

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The root averages of the tower over a level are those of the tower over `N` at the shifted
levels.** The tower of depth `k` over `(ℤ/n_a)^ι`, `n_a = towerSize L N a`, is the tower of depth
`a + k` over `(ℤ/N)^ι` from the level `a` on (`towerSize_add`, not definitionally): for a field `U`
of the finest torus, read through `castLink`, the averaged field of level `j` of the first tower
is the averaged field of level `a + j` of the second, on the cast link; at every `j` (both are `1`
above the finest level). Proof: downward induction on `j`, each level the block average of the
next (`levelFieldN_succ`), which commutes with the cast (`rule_apply_castLink₂`). -/
theorem levelFieldN_towerSize_castLink {L N a k : ℕ}
    (U : LatticeLink (ι → ZMod (towerSize L N (a + k))) ι → unitary A) (j : ℕ)
    (l : LatticeLink (ι → ZMod (towerSize L (towerSize L N a) j)) ι) :
    levelFieldN A L (towerSize L N a) k
        (fun l' ↦ U (castLink (towerSize L (towerSize L N a) k) (towerSize L N (a + k)) l')) j l =
      levelFieldN A L N (a + k) U (a + j)
        (castLink (towerSize L (towerSize L N a) j) (towerSize L N (a + j)) l) := by
  by_cases hjk : j ≤ k
  · induction hjk using Nat.decreasingInduction with
    | self =>
      rw [levelFieldN_self, levelFieldN_self]
    | of_succ j hj ih =>
      rw [levelFieldN_succ _ hj, levelFieldN_succ U (show a + j < a + k by omega)]
      refine Eq.trans ?_ (rule_apply_castLink₂ (towerSize_add L N a j)
        (fun M (_ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) V ↦ torusBlockAverageMap L M V)
        (levelFieldN A L N (a + k) U (a + j + 1)) (levelFieldN A L N (a + k) U (a + j + 1))
        l).symm
      exact congrArg (fun V ↦ torusBlockAverageMap L (towerSize L (towerSize L N a) j) V l)
        (funext fun l' ↦ ih l')
  · rw [levelFieldN, dite_eq_right (by omega), levelFieldN, dite_eq_right (by omega)]

/-- **The new averages of the tower over a level are those of the tower over `N` at the shifted
levels** (CMP 98 (1985), 17, (90)–(91): the new average of level `i` is one step at the root
average of level `i + 1` of the background, applied to the new average of level `i + 1`): for a
background `U` and a field `W` of the finest torus, read through `castLink`, the new average of
level `j` of the tower of depth `k` over `(ℤ/n_a)^ι` is the new average of level `a + j` of the
tower of depth `a + k` over `(ℤ/N)^ι`, on the cast link, at every `j`. The row of level `a` of the
tower `(N, a + k)` is thus the row of level `0` of the tower `(n_a, k)`: the same recursion on the
same tori, with no change of scale. -/
theorem towerNewAverage_towerSize_castLink (F : (ι → ℤ) → Finset (List (ι × Bool)))
    {L N a k : ℕ} (U W : LatticeLink (ι → ZMod (towerSize L N (a + k))) ι → unitary A) (j : ℕ)
    (l : LatticeLink (ι → ZMod (towerSize L (towerSize L N a) j)) ι) :
    towerNewAverage F
        (fun l' ↦ U (castLink (towerSize L (towerSize L N a) k) (towerSize L N (a + k)) l'))
        (fun l' ↦ W (castLink (towerSize L (towerSize L N a) k) (towerSize L N (a + k)) l')) j l =
      towerNewAverage F U W (a + j)
        (castLink (towerSize L (towerSize L N a) j) (towerSize L N (a + j)) l) := by
  by_cases hjk : j ≤ k
  · induction hjk using Nat.decreasingInduction with
    | self =>
      rw [towerNewAverage_of_le F _ _ (i := k) le_rfl,
        towerNewAverage_of_le F U W (i := a + k) le_rfl]
      exact levelFieldN_towerSize_castLink W k l
    | of_succ j hj ih =>
      rw [towerNewAverage_of_lt F _ _ hj,
        towerNewAverage_of_lt F U W (show a + j < a + k by omega)]
      refine Eq.trans ?_ (rule_apply_castLink₂ (towerSize_add L N a j)
        (fun M V₀ V ↦ stepNewAverage F L M V₀ V)
        (levelFieldN A L N (a + k) U (a + j + 1)) (towerNewAverage F U W (a + j + 1)) l).symm
      exact congrArg₂ (fun V₀ V ↦ stepNewAverage F L (towerSize L (towerSize L N a) j) V₀ V l)
        (funext fun l' ↦ levelFieldN_towerSize_castLink U (j + 1) l') (funext fun l' ↦ ih l')
  · rw [towerNewAverage_of_le F _ _ (i := j) (by omega),
      towerNewAverage_of_le F U W (i := a + j) (by omega)]
    exact levelFieldN_towerSize_castLink W j l

/-- **Bałaban's `Q_j(U, ·)` (`towerNewCoord`) of the tower over a level**: for a background `U`
and a self-adjoint field `Y` of the finest torus, read through `castLink`, the coordinate of level
`j` of the tower of depth `k` over `(ℤ/n_a)^ι` is the coordinate of level `a + j` of the tower of
depth `a + k` over `(ℤ/N)^ι`, on the cast link (`towerNewAverage_towerSize_castLink`,
`levelFieldN_towerSize_castLink`). -/
theorem towerNewCoord_towerSize_castLink (F : (ι → ℤ) → Finset (List (ι × Bool)))
    {L N a k : ℕ} (U : LatticeLink (ι → ZMod (towerSize L N (a + k))) ι → unitary A)
    (Y : LatticeLink (ι → ZMod (towerSize L N (a + k))) ι → selfAdjoint A) (j : ℕ)
    (l : LatticeLink (ι → ZMod (towerSize L (towerSize L N a) j)) ι) :
    towerNewCoord F
        (fun l' ↦ U (castLink (towerSize L (towerSize L N a) k) (towerSize L N (a + k)) l')) j
        (fun l' ↦ Y (castLink (towerSize L (towerSize L N a) k) (towerSize L N (a + k)) l')) l =
      towerNewCoord F U (a + j) Y
        (castLink (towerSize L (towerSize L N a) j) (towerSize L N (a + j)) l) := by
  unfold towerNewCoord
  have h := towerNewAverage_towerSize_castLink F U (twistField U Y) j l
  have h' := levelFieldN_towerSize_castLink U j l
  exact congrArg₂ (fun x y ↦ Unitary.argSelfAdjoint (x * y⁻¹)) h h'

/-- Above the finest level the new averages in the units are `1`. -/
theorem towerNewAverageUnits_of_gt (F : (ι → ℤ) → Finset (List (ι × Bool))) {L N K : ℕ}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → Aˣ) {i : ℕ} (hi : K < i) :
    towerNewAverageUnits F U W i = 1 := by
  rw [towerNewAverageUnits, ite_eq_right (by omega), dite_eq_right (by omega)]

/-- **The new averages in the units of the tower over a level** are those of the tower over `N` at
the shifted levels, on the cast link (as `towerNewAverage_towerSize_castLink`, with
`stepNewAverageUnits` in the place of `stepNewAverage`). -/
theorem towerNewAverageUnits_towerSize_castLink (F : (ι → ℤ) → Finset (List (ι × Bool)))
    {L N a k : ℕ} (U : LatticeLink (ι → ZMod (towerSize L N (a + k))) ι → unitary A)
    (W : LatticeLink (ι → ZMod (towerSize L N (a + k))) ι → Aˣ) (j : ℕ)
    (l : LatticeLink (ι → ZMod (towerSize L (towerSize L N a) j)) ι) :
    towerNewAverageUnits F
        (fun l' ↦ U (castLink (towerSize L (towerSize L N a) k) (towerSize L N (a + k)) l'))
        (fun l' ↦ W (castLink (towerSize L (towerSize L N a) k) (towerSize L N (a + k)) l')) j l =
      towerNewAverageUnits F U W (a + j)
        (castLink (towerSize L (towerSize L N a) j) (towerSize L N (a + j)) l) := by
  by_cases hjk : j ≤ k
  · induction hjk using Nat.decreasingInduction with
    | self =>
      rw [towerNewAverageUnits_self, towerNewAverageUnits_self]
    | of_succ j hj ih =>
      rw [towerNewAverageUnits_of_lt F _ _ hj,
        towerNewAverageUnits_of_lt F U W (show a + j < a + k by omega)]
      refine Eq.trans ?_ (rule_apply_castLink₂ (towerSize_add L N a j)
        (fun M V₀ V ↦ stepNewAverageUnits F L M V₀ V)
        (Unitary.toUnits ∘ levelFieldN A L N (a + k) U (a + j + 1))
        (towerNewAverageUnits F U W (a + j + 1)) l).symm
      exact congrArg₂ (fun V₀ V ↦ stepNewAverageUnits F L (towerSize L (towerSize L N a) j) V₀ V l)
        (funext fun l' ↦ congrArg Unitary.toUnits (levelFieldN_towerSize_castLink U (j + 1) l'))
        (funext fun l' ↦ ih l')
  · rw [towerNewAverageUnits_of_gt F _ _ (i := j) (by omega),
      towerNewAverageUnits_of_gt F U W (i := a + j) (by omega)]
    rfl

/-- **The continued chart `towerNewCoordC` of the tower over a level**: for a background `U` and a
complex field `Z` of the finest torus, read through `castLink`, the chart of level `j` of the tower
of depth `k` over `(ℤ/n_a)^ι` is the chart of level `a + j` of the tower of depth `a + k` over
`(ℤ/N)^ι`, on the cast link. -/
theorem towerNewCoordC_towerSize_castLink (F : (ι → ℤ) → Finset (List (ι × Bool)))
    {L N a k : ℕ} (U : LatticeLink (ι → ZMod (towerSize L N (a + k))) ι → unitary A)
    (Z : LatticeLink (ι → ZMod (towerSize L N (a + k))) ι → A) (j : ℕ)
    (l : LatticeLink (ι → ZMod (towerSize L (towerSize L N a) j)) ι) :
    towerNewCoordC F
        (fun l' ↦ U (castLink (towerSize L (towerSize L N a) k) (towerSize L N (a + k)) l')) j
        (fun l' ↦ Z (castLink (towerSize L (towerSize L N a) k) (towerSize L N (a + k)) l')) l =
      towerNewCoordC F U (a + j) Z
        (castLink (towerSize L (towerSize L N a) j) (towerSize L N (a + j)) l) := by
  unfold towerNewCoordC
  have h := towerNewAverageUnits_towerSize_castLink F U (expField Z * (Unitary.toUnits ∘ U)) j l
  have h' := levelFieldN_towerSize_castLink U j l
  exact congrArg₂ (fun (x : Aˣ) (y : unitary A) ↦
    -(I • NormedSpace.localLog ℂ A ((x : A) * ((y⁻¹ : unitary A) : A)))) h h'

/-- **One step of the new averages reads only its links, at two backgrounds** (the unitary form of
`stepNewAverageUnits_apply_congr`): the new average on `c` depends on the field only through the
links of the block average of `c`, and on the background and the field only through the chosen
contours from the centres of the blocks of both end points of `c`. -/
theorem stepNewAverage_apply_congr_of_read (F : (ι → ℤ) → Finset (List (ι × Bool))) {L M : ℕ}
    {V₀ V₀' V V' : LatticeLink (ι → ZMod (L * M)) ι → unitary A} {c : LatticeLink (ι → ZMod M) ι}
    (hV : ∀ l ∈ blockAverageReadLinks L M c, V l = V' l)
    (hrel : ∀ z, (z = c.site ∨ z = c.target (Pi.single · 1)) → ∀ n ∈ blockOffsets L,
      ∀ Γ ∈ F n, ∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L M z) Γ,
        V₀ l = V₀' l ∧ V l = V' l) :
    stepNewAverage F L M V₀ V c = stepNewAverage F L M V₀' V' c := by
  have hθ (z : ι → ZMod M) (hz : z = c.site ∨ z = c.target (Pi.single · 1)) :
      stepNewGauge F L M V₀ V z = stepNewGauge F L M V₀' V' z := by
    have hlog : relativeLogAverage F L (Pi.single · 1) V₀ V (torusBlockCenter L M z) =
        relativeLogAverage F L (Pi.single · 1) V₀' V' (torusBlockCenter L M z) := by
      unfold relativeLogAverage contourAverage
      refine Finset.sum_congr rfl fun n hn ↦ congrArg _ (Finset.sum_congr rfl fun Γ hΓ ↦ ?_)
      dsimp only
      rw [pathHolonomy_congr fun l hl ↦ (hrel z hz n hn Γ hΓ l hl).2,
        pathHolonomy_congr fun l hl ↦ (hrel z hz n hn Γ hΓ l hl).1]
    unfold stepNewGauge
    rw [hlog]
  refine Subtype.ext ?_
  rw [coe_stepNewAverage_apply, coe_stepNewAverage_apply, hθ _ (Or.inl rfl),
    hθ _ (Or.inr rfl), torusBlockAverageMap_apply_congr hV]

/-- **The new averages read only a family of links closed under the reads of one step**, for two
backgrounds and two fields (the unitary form of `towerNewAverageUnits_apply_congr`; the root
averages of the background by `levelFieldN_apply_congr`). -/
theorem towerNewAverage_apply_congr (F : (ι → ℤ) → Finset (List (ι × Bool))) {L N K : ℕ}
    {S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)}
    (hS : ∀ j < K, ∀ c ∈ S j,
      (∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1)) ∧
      ∀ z, (z = c.site ∨ z = c.target (Pi.single · 1)) → ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        ∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L (towerSize L N j) z) Γ,
          l ∈ S (j + 1))
    {U U' W W' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hU : ∀ l ∈ S K, U l = U' l) (hW : ∀ l ∈ S K, W l = W' l) {i : ℕ} (hi : i ≤ K) :
    ∀ c ∈ S i, towerNewAverage F U W i c = towerNewAverage F U' W' i c := by
  induction hi using Nat.decreasingInduction with
  | self =>
    intro c hc
    rw [towerNewAverage_of_le F U W le_rfl, towerNewAverage_of_le F U' W' le_rfl,
      levelFieldN_self, levelFieldN_self]
    exact hW c hc
  | of_succ i hiK ih =>
    intro c hc
    rw [towerNewAverage_of_lt F U W hiK, towerNewAverage_of_lt F U' W' hiK]
    refine stepNewAverage_apply_congr_of_read F (fun l hl ↦ ih l ((hS i hiK c hc).1 l hl))
      fun z hz n hn Γ hΓ l hl ↦ ⟨?_, ih l ((hS i hiK c hc).2 z hz n hn Γ hΓ l hl)⟩
    exact levelFieldN_apply_congr (i := i + 1) (fun j hj c' hc' ↦ (hS j hj c' hc').1) hU
      (by omega) l ((hS i hiK c hc).2 z hz n hn Γ hΓ l hl)

/-- **Bałaban's `Q_j(U, ·)` (`towerNewCoord`) reads only a family of links closed under the reads
of one step**: two backgrounds and two self-adjoint fields equal on the finest links of the family
give the same coordinate on its links of every level `i ≤ K`. -/
theorem towerNewCoord_apply_congr (F : (ι → ℤ) → Finset (List (ι × Bool))) {L N K : ℕ}
    {S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)}
    (hS : ∀ j < K, ∀ c ∈ S j,
      (∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1)) ∧
      ∀ z, (z = c.site ∨ z = c.target (Pi.single · 1)) → ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        ∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L (towerSize L N j) z) Γ,
          l ∈ S (j + 1))
    {U U' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    {Y Y' : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A}
    (hU : ∀ l ∈ S K, U l = U' l) (hY : ∀ l ∈ S K, Y l = Y' l) {i : ℕ} (hi : i ≤ K)
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι} (hc : c ∈ S i) :
    towerNewCoord F U i Y c = towerNewCoord F U' i Y' c := by
  have hW : ∀ l ∈ S K, twistField U Y l = twistField U' Y' l := fun l hl ↦ by
    simp only [twistField, hU l hl, hY l hl]
  unfold towerNewCoord
  rw [towerNewAverage_apply_congr F hS hU hW hi c hc,
    levelFieldN_apply_congr (fun j hj c' hc' ↦ (hS j hj c' hc').1) hU hi c hc]

/-- **The read region of `towerNewCoord`** (the remark after CMP 99a (1.26), "the result is
local"; the real form of `towerNewCoordC_apply_congr_of_towerIndex`): for a contour choice, the
coordinate on a link `c` of level `i ≤ K` depends only on the background and the field on the fine
links whose two end points lie in the union of the blocks of level `i` of the end points of `c`
(`towerBlockPairLinks`, closed under the reads of one step: `towerBlockPairLinks_closed`). -/
theorem towerNewCoord_apply_congr_of_towerIndex {L N : ℕ} [NeZero L] [NeZero N]
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) {K : ℕ}
    {U U' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    {Y Y' : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A} {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (h : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K i l.site = c.site ∨
        towerIndex L N K i l.site = c.target (Pi.single · 1)) →
      (towerIndex L N K i (l.target (Pi.single · 1)) = c.site ∨
        towerIndex L N K i (l.target (Pi.single · 1)) = c.target (Pi.single · 1)) →
      U l = U' l ∧ Y l = Y' l) :
    towerNewCoord F U i Y c = towerNewCoord F U' i Y' c :=
  towerNewCoord_apply_congr F (fun j _ ↦ towerBlockPairLinks_closed F hF c j)
    (fun l hl ↦ (h l hl.2.1 hl.2.2).1) (fun l hl ↦ (h l hl.2.1 hl.2.2).2) hi
    (mem_towerBlockPairLinks_self c)

omit [Fintype ι] [LinearOrder ι] in
/-- **The blocks of the tower over a level are the blocks of the tower over `N`**: for a fine
site `x` of the tower of depth `i + k` over `(ℤ/N)^ι`, read on the finest torus of the tower of
depth `k` over `(ℤ/n_i)^ι` (`castSite`, `towerSize_add`), its site of level `0` there is its site
of level `i` here (`⌊x / L^k⌋` on both sides). -/
theorem towerIndex_castSite_towerSize_add {L N i k : ℕ} [NeZero L] [NeZero N]
    (x : ι → ZMod (towerSize L N (i + k))) :
    towerIndex L (towerSize L N i) k 0
        (castSite ι (towerSize L N (i + k)) (towerSize L (towerSize L N i) k) x) =
      towerIndex L N (i + k) i x := by
  funext μ
  have hlt : (x μ).val < towerSize L (towerSize L N i) k :=
    (ZMod.val_lt (x μ)).trans_eq (towerSize_add L N i k)
  simp only [towerIndex, castSite]
  rw [ZMod.val_cast_eq_val_of_lt hlt, Nat.sub_zero, Nat.add_sub_cancel_left]
  rfl

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.rule_apply_castLink₂' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.rule_apply_castLink₂

/-- info:
'LatticeGauge.levelFieldN_towerSize_castLink' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.levelFieldN_towerSize_castLink

/-- info:
'LatticeGauge.towerNewAverage_towerSize_castLink' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNewAverage_towerSize_castLink

/-- info:
'LatticeGauge.towerNewCoord_towerSize_castLink' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNewCoord_towerSize_castLink

/-- info:
'LatticeGauge.towerNewAverageUnits_of_gt' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNewAverageUnits_of_gt

/-- info:
'LatticeGauge.towerNewAverageUnits_towerSize_castLink' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNewAverageUnits_towerSize_castLink

/-- info:
'LatticeGauge.towerNewCoordC_towerSize_castLink' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNewCoordC_towerSize_castLink

/-- info:
'LatticeGauge.stepNewAverage_apply_congr_of_read' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepNewAverage_apply_congr_of_read

/-- info:
'LatticeGauge.towerNewAverage_apply_congr' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNewAverage_apply_congr

/-- info:
'LatticeGauge.towerNewCoord_apply_congr' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNewCoord_apply_congr

/-- info:
'LatticeGauge.towerNewCoord_apply_congr_of_towerIndex' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNewCoord_apply_congr_of_towerIndex

/-- info:
'LatticeGauge.towerIndex_castSite_towerSize_add' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerIndex_castSite_towerSize_add

end LatticeGauge
