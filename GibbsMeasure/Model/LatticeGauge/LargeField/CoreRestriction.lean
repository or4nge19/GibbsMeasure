/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.AnalyticCore
public import GibbsMeasure.Model.LatticeGauge.LargeField.LieMeanLocality

/-!
# Restriction of the analytic cores between levels

`YM3/YM3_main.tex` @5d883a6 (YM3), Lemma II-16-46, (II-16-48) for the cores (L37224–37262):
for `1 ≤ j ≤ j′`, `X ⊂ Y` and `λ = L^{-(j′-j)}`,
`P ∈ 𝒰°_{j′}(Y; b₀, b₁, c₀) ⇒ ρ_X^{j′→j} P ∈ 𝒰°_j(X; λb₀, λb₁, λ³c₀)`. "For `(p, Z)` in a
lower-level tower condition, the real and complex configurations on `Bd°(Z)` are unchanged. Thus the
averaged data, logarithms, and continued backgrounds are the same. Their required constant is also
unchanged: `(λb₀) L^{-(j-p)} = b₀ L^{-(j′-p)}`."

* `finestComplexAverage_congr`, `finestAverage_congr_of_twoBlock`: the complex average and, for
  two-block-local one-step maps `A`, the real average of a link of level `i` read the finest field
  only on the links with both end points in the blocks of the end points of the link
  (`complexLevelAverage_congr`, `levelAverage_apply_congr_of_twoBlock`).
* `isTowerBackground_congr`: the tower condition reads the fields only on these links of the reduced
  rows.
* `layer_le_of_forall_eq_empty`, `cubeIndex_eq_of_towerIndex_eq`: the rows of a tower truncated
  at depth `m` live on the levels `i` with `K - i ≤ m`, and a block of side `L^{K-i}` lies in one
  cube of every side it divides; `mem_domainSites_of_reducedRows`: the blocks of the rows of the
  core tower of `Z ∈ 𝒟_q` lie in `Z` for `m ≤ q + 1`, `m′ ≥ 1`.
* `restrictTriple_mem_analyticCoreTriple`: **(II-16-48) for the cores**, for two-block-local
  one-step maps `A`; `restrictTriple_mem_analyticCoreTriple_lieMean`: at the carrier's Lie-mean
  maps (`lieMeanExtendedBlockAverageMap`, every threshold `ω`), with no hypothesis on `A`.

The standing condition `m′ ≥ 1` (`M = L^{m′} ≥ M₁ ≥ R₁𝔐 ≥ L²`, L41409) makes the level-`(p-1)`
cubes unions of the blocks of the rows; `𝔬 ≥ 0` is the simple-domain part
(`restrictTriple_mem_simpleDomain`).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

section Averages

variable {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The complex average of a link reads its two blocks** (YM3 L1194–1199): two finest fields equal
on the links with both end points in the blocks of the end points of `c` have the same complex
average on `c`, and one lies in its domain iff the other does (`complexLevelAverage_congr`). -/
theorem finestComplexAverage_congr {i : ℕ} (hi : i ≤ K)
    {W W' : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ}
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (h : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K i l.site = c.site ∨
        towerIndex L N K i l.site = c.site + Pi.single c.dir 1) →
      (towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site ∨
        towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      W l = W' l) :
    finestComplexAverage L N K i W c = finestComplexAverage L N K i W' c ∧
      (finestComplexAverageDefined L N K i W c ↔ finestComplexAverageDefined L N K i W' c) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = i + k := ⟨K - i, by omega⟩
  have key := complexLevelAverage_congr (A := Matrix n n ℂ) (L := L) (N := N) i k
    (U := W) (U' := W') (c := c) fun l hl ↦ h l hl.1 hl.2
  simp only [finestComplexAverage, finestComplexAverageDefined, hi, ↓reduceDIte]
  have gen : ∀ (k' : ℕ), k = k' → ∀ (e : (LatticeLink (ι → ZMod (towerSize L N (i + k))) ι →
      (Matrix n n ℂ)ˣ) = (LatticeLink (ι → ZMod (towerSize L N (i + k'))) ι → (Matrix n n ℂ)ˣ)),
      complexLevelAverage L N i k' (cast e W) c = complexLevelAverage L N i k' (cast e W') c ∧
        (complexLevelAverageDefined (Matrix n n ℂ) L N i k' (cast e W) c ↔
          complexLevelAverageDefined (Matrix n n ℂ) L N i k' (cast e W') c) := by
    rintro k' rfl e
    simpa only [cast_eq] using key
  exact gen (i + k - i) (by omega) _

/-- **The real average of a link reads its two blocks** for two-block-local one-step maps `A` (CMP
109 (iv)): two finest fields equal on the links with both end points in the blocks of the end
points of `c` have the same average on `c` (`levelAverage_apply_congr_of_twoBlock`). -/
theorem finestAverage_congr_of_twoBlock
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    {i : ℕ} (hi : i ≤ K) {U U' : LevelField ι n L N K}
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (h : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K i l.site = c.site ∨
        towerIndex L N K i l.site = c.site + Pi.single c.dir 1) →
      (towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site ∨
        towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      U l = U' l) :
    finestAverage L N i U c A = finestAverage L N i U' c A := by
  obtain ⟨k, rfl⟩ : ∃ k, K = i + k := ⟨K - i, by omega⟩
  have key : levelAverage L N i k U c A = levelAverage L N i k U' c A :=
    levelAverage_apply_congr_of_twoBlock hA i k h
  simp only [finestAverage, hi, ↓reduceDIte]
  have gen : ∀ (k' : ℕ) (hk : i + k = i + k'),
      levelAverage L N i k' (cast (congrArg (LevelField ι n L N) hk) U) c A =
        levelAverage L N i k' (cast (congrArg (LevelField ι n L N) hk) U') c A := by
    intro k' hk
    obtain rfl : k = k' := Nat.add_left_cancel hk
    simpa only [cast_eq] using key
  exact gen (i + k - i) (Nat.add_sub_cancel' hi).symm

/-- **The tower condition reads the blocks of the reduced rows** (II-16-46, proof: "the averaged
data, logarithms, and continued backgrounds are the same"): for two-block-local `A`, two complex
fields and two real fields equal on the links with both end points in the blocks of the end points
of every reduced row satisfy the same tower condition. -/
theorem isTowerBackground_congr {o : List ι}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    {aorb : ℝ} {Ω : ℕ → Finset (BareSite ι L N K)}
    {W W' : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ} {U U' : LevelField ι n L N K}
    {η c₁ c₂ : ℝ} {Y : Set (BareSite ι L N K)}
    (hW : ∀ r : RowIndex (reducedRows L N K Ω), ∀ l : LatticeLink (BareSite ι L N K) ι,
      (towerIndex L N K r.1 l.site = r.2.1.site ∨
        towerIndex L N K r.1 l.site = r.2.1.site + Pi.single r.2.1.dir 1) →
      (towerIndex L N K r.1 (l.site + Pi.single l.dir 1) = r.2.1.site ∨
        towerIndex L N K r.1 (l.site + Pi.single l.dir 1) = r.2.1.site + Pi.single r.2.1.dir 1) →
      W l = W' l ∧ U l = U' l) :
    IsTowerBackground L N K o A aorb Ω W U η c₁ c₂ Y ↔
      IsTowerBackground L N K o A aorb Ω W' U' η c₁ c₂ Y := by
  have hi (r : RowIndex (reducedRows L N K Ω)) : (r.1 : ℕ) ≤ K := Nat.le_of_lt_succ r.1.2
  have hC (r : RowIndex (reducedRows L N K Ω)) :=
    finestComplexAverage_congr (hi r) fun l h₁ h₂ ↦ (hW r l h₁ h₂).1
  have hR (r : RowIndex (reducedRows L N K Ω)) :=
    finestAverage_congr_of_twoBlock hA (hi r) fun l h₁ h₂ ↦ (hW r l h₁ h₂).2
  have e1 : (fun r : RowIndex (reducedRows L N K Ω) ↦ finestAverage L N r.1 U r.2.1 A) =
      fun r ↦ finestAverage L N r.1 U' r.2.1 A := funext hR
  have e3 (r : RowIndex (reducedRows L N K Ω)) :
      towerQuotient L N K A Ω W U r = towerQuotient L N K A Ω W' U' r := by
    simp only [towerQuotient, (hC r).1, hR r]
  have e2 : towerLog L N K A Ω W U = towerLog L N K A Ω W' U' :=
    funext fun r ↦ by simp only [towerLog, e3]
  unfold IsTowerBackground
  rw [e1, e2]
  simp only [e3, fun r ↦ (hC r).2]

end Averages

/-! ### The blocks of the rows of a core tower -/

section Geometry

variable {L N K : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- **The layers of a truncated sequence**: a site of `Ω₀` has layer at most the depth `m` when the
members beyond `m` are empty. -/
theorem layer_le_of_forall_eq_empty {V : Type*} [DecidableEq V] {Ω : ℕ → Finset V} {m k : ℕ}
    (hΩ : ∀ t, m < t → Ω t = ∅) {x : V} (hx : x ∈ Ω 0) : Multiscale.layer k Ω x ≤ m := by
  by_contra hlt
  have hspec : x ∈ Ω (Multiscale.layer k Ω x) :=
    Nat.findGreatest_spec (P := fun j ↦ x ∈ Ω j) (Nat.zero_le k) hx
  rw [hΩ _ (not_le.1 hlt)] at hspec
  exact Finset.notMem_empty x hspec

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- **The blocks lie in the cubes** whose side the block side divides: two fine sites in one block
of level `i` (`towerIndex`) lie in the same cubes of side `s` for `L^{K-i} ∣ s`. -/
theorem cubeIndex_eq_of_towerIndex_eq {i : ℕ} (hi : i ≤ K) {s C : ℕ} (hs : L ^ (K - i) ∣ s)
    {x y : ι → ZMod (towerSize L N K)} (h : towerIndex L N K i x = towerIndex L N K i y) :
    cubeIndex s C x = cubeIndex s C y := by
  funext μ
  have hv := congrArg ZMod.val (congrFun h μ)
  rw [val_towerIndex hi, val_towerIndex hi] at hv
  simp only [cubeIndex, div_eq_div_of_dvd hs hv]

omit [Fintype n] [DecidableEq n] in
/-- **The blocks of the rows of a core tower lie in the domain**: for `Z ∈ 𝒟_q`, the truncated
tower of `Z` at depth `m ≤ q + 1` (`coreTower`) and `m′ ≥ 1`, a fine site in the block of an end
point of a reduced row lies in `Z` (the rows live on levels `i` with `K - i ≤ m`,
`layer_le_of_forall_eq_empty`, and the blocks of side `L^{K-i}` nest in the cubes of side
`M L^q = L^{m′+q}`). -/
theorem mem_domainSites_of_reducedRows {D : ConstructionData ι n} [NeZero D.L] {N K : ℕ}
    [NeZero N] {r : TowerRule} {q : ℕ} {Z : Region ι D.L N K D.M q} {m : ℕ} (hm : m ≤ q + 1)
    (hm' : 1 ≤ D.m') (row : RowIndex (reducedRows D.L N K (coreTower N K D r q Z m)))
    {x : BareSite ι D.L N K}
    (hx : towerIndex D.L N K row.1 x = row.2.1.site ∨
      towerIndex D.L N K row.1 x = row.2.1.site + Pi.single row.2.1.dir 1) :
    x ∈ domainSites (towerSize D.L N K) D.M D.L q Z := by
  classical
  obtain ⟨hret, hs, ht⟩ := mem_reducedRows.1 row.2.2
  have hi : (row.1 : ℕ) ≤ K := Nat.le_of_lt_succ row.1.2
  have hΩ0 (y : BareSite ι D.L N K) (hy : y ∈ coreTower N K D r q Z m 0) :
      y ∈ domainSites (towerSize D.L N K) D.M D.L q Z := by
    simpa [coreTower, truncatedDomains] using hy
  have hΩe (t : ℕ) (ht : m < t) : coreTower N K D r q Z m t = ∅ := by
    simp [coreTower, truncatedDomains, not_le.2 ht]
  have hlev : K - row.1 ≤ m := by
    obtain ⟨hsite, -⟩ := mem_retainedBonds.1 hret
    rcases hsite with h | h <;>
    · simp only [levelSites, Finset.mem_image, Finset.mem_filter] at h
      obtain ⟨y, ⟨hy, hly⟩, -⟩ := h
      rw [← hly]
      exact layer_le_of_forall_eq_empty hΩe hy
  have hdvd : D.L ^ (K - row.1) ∣ D.M * D.L ^ q := by
    rw [ConstructionData.M_eq, ← pow_add]
    exact pow_dvd_pow _ (by omega)
  have key (y : BareSite ι D.L N K) (hy : y ∈ coreTower N K D r q Z m 0)
      (he : towerIndex D.L N K row.1 x = towerIndex D.L N K row.1 y) :
      x ∈ domainSites (towerSize D.L N K) D.M D.L q Z := by
    have hyZ := hΩ0 y hy
    change cubeIndex (D.M * D.L ^ q) _ x ∈ Z
    rw [cubeIndex_eq_of_towerIndex_eq hi hdvd he]
    exact hyZ
  rcases hx with h | h
  · obtain ⟨y, hy, hye⟩ := Finset.mem_image.1 hs
    exact key y hy (h.trans hye.symm)
  · obtain ⟨y, hy, hye⟩ := Finset.mem_image.1 ht
    exact key y hy (h.trans hye.symm)

end Geometry

/-! ### (II-16-48) for the cores -/

section Restriction

omit [Fintype n] [DecidableEq n] in
/-- The spacings of the levels multiply: `η_a η_b = η_{a+b}`. -/
theorem levelSpacing_mul_levelSpacing (L a b : ℕ) :
    levelSpacing L a * levelSpacing L b = levelSpacing L (a + b) := by
  rw [levelSpacing, levelSpacing, levelSpacing, ← mul_inv, ← pow_add]

/-- **Restriction maps the cores into the cores** (YM3 Lemma II-16-46, (II-16-48) for `𝒰°`,
L37224–37262): for `j ≤ j′`, regions `Ξ ⊆ Ξ′` and `λ = L^{-(j′-j)}`,
`P ∈ 𝒰°_{j′}(Y; b₀, b₁, c₀) ⇒ ρ_X^{j′→j} P ∈ 𝒰°_j(X; λb₀, λb₁, λ³c₀)`, for two-block-local one-step
maps `A` (CMP 109 (iv); `restrictTriple_mem_analyticCoreTriple_lieMean` at the Lie-mean maps),
`𝔬 ≥ 0` and `m′ ≥ 1`. The simple-domain part is `restrictTriple_mem_simpleDomain`; for the tower
conditions the fields agree on the blocks of every reduced row (`mem_domainSites_of_reducedRows`),
so the averaged data, logarithms and continued backgrounds are the same
(`isTowerBackground_congr`), and `(λ b₀) L^{-(j-p)} = b₀ L^{-(j′-p)}`. -/
theorem restrictTriple_mem_analyticCoreTriple {D : ConstructionData ι n} [NeZero D.L]
    {oc : List ι} {aorb : ℝ} {N K : ℕ} [NeZero N]
    {A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i}
    (hA : ∀ i (c : LatticeLink (ι → ZMod (towerSize D.L N i)) ι)
      (V V' : LevelField ι n D.L N (i + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize D.L N (i + 1))) ι,
        (torusBlockIndex D.L (towerSize D.L N i) l.site = c.site ∨
          torusBlockIndex D.L (towerSize D.L N i) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex D.L (towerSize D.L N i) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex D.L (towerSize D.L N i) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A i V c = A i V' c)
    (hL : 0 < D.L) (hm' : 1 ≤ D.m') (ho : 0 ≤ D.boxRatio) {j j' : ℕ} (h : j ≤ j')
    {Ξ Ξ' : Set (BareSite ι D.L N K)} (hΞ : Ξ ⊆ Ξ') {b₀ b₁ c₀ : ℝ}
    {P : Triple ι n (BareSite ι D.L N K)}
    (hP : P ∈ analyticCoreTriple D oc aorb N K A j' Ξ' b₀ b₁ c₀) :
    restrictTriple D N K j' j Ξ P ∈ analyticCoreTriple D oc aorb N K A j Ξ
      (levelSpacing D.L (j' - j) * b₀) (levelSpacing D.L (j' - j) * b₁)
      (levelSpacing D.L (j' - j) ^ 3 * c₀) := by
  classical
  refine ⟨restrictTriple_mem_simpleDomain hL ho h hΞ hP.1,
    fun p hp hpj Z hZ hZΞ r m hm hmp W hW ↦ ?_⟩
  have hU (l : LatticeLink (BareSite ι D.L N K) ι) (hl : l.Meets (Pi.single · 1) Ξ) :
      (restrictTriple D N K j' j Ξ P).1 l = P.1 l := by
    simp only [restrictTriple, ite_eq_left hl]
  obtain ⟨W', hW', hWW'⟩ : ∃ W' ∈ ({(triplePair (levelSpacing D.L j') P).1,
      fun l ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (P.1 l))} :
        Set (LatticeLink (BareSite ι D.L N K) ι → (Matrix n n ℂ)ˣ)),
      ∀ l, l.Meets (Pi.single · 1) Ξ → W l = W' l := by
    rcases hW with rfl | rfl
    · exact ⟨_, Or.inl rfl, fun l hl ↦ triplePair_restrictTriple_of_meets h hl⟩
    · exact ⟨_, Or.inr rfl, fun l hl ↦ by simp only [hU l hl]⟩
  have hT := hP.2 p hp (hpj.trans h) Z hZ (hZΞ.trans hΞ) r m hm hmp W' hW'
  have hc : levelSpacing D.L (j' - j) * b₀ * levelSpacing D.L (j - p) =
      b₀ * levelSpacing D.L (j' - p) := by
    rw [mul_comm (levelSpacing D.L (j' - j)) b₀, mul_assoc, levelSpacing_mul_levelSpacing,
      show j' - j + (j - p) = j' - p by omega]
  rw [hc]
  refine (isTowerBackground_congr hA fun row l h₁ h₂ ↦ ?_).2 hT
  have hl : l.Meets (Pi.single · 1) Ξ :=
    Or.inl (hZΞ (mem_domainSites_of_reducedRows (by omega) hm' row h₁))
  exact ⟨hWW' l hl, hU l hl⟩

/-- **(II-16-48) for the cores at the Lie-mean maps** (`lieMeanExtendedBlockAverageMap`, every
threshold `ω`; the two-block locality is `lieMeanExtendedBlockAverageMap_apply_congr`). -/
theorem restrictTriple_mem_analyticCoreTriple_lieMean {D : ConstructionData ι n} [NeZero D.L]
    {oc : List ι} {aorb : ℝ} {N K : ℕ} [NeZero N] (ω : ℝ) (hL : 0 < D.L)
    (hm' : 1 ≤ D.m') (ho : 0 ≤ D.boxRatio) {j j' : ℕ} (h : j ≤ j')
    {Ξ Ξ' : Set (BareSite ι D.L N K)} (hΞ : Ξ ⊆ Ξ') {b₀ b₁ c₀ : ℝ}
    {P : Triple ι n (BareSite ι D.L N K)}
    (hP : P ∈ analyticCoreTriple D oc aorb N K
      (fun i ↦ lieMeanExtendedBlockAverageMap ω D.L (towerSize D.L N i)) j' Ξ' b₀ b₁ c₀) :
    restrictTriple D N K j' j Ξ P ∈ analyticCoreTriple D oc aorb N K
      (fun i ↦ lieMeanExtendedBlockAverageMap ω D.L (towerSize D.L N i)) j Ξ
      (levelSpacing D.L (j' - j) * b₀) (levelSpacing D.L (j' - j) * b₁)
      (levelSpacing D.L (j' - j) ^ 3 * c₀) :=
  restrictTriple_mem_analyticCoreTriple
    (fun i _ _ _ hV ↦ lieMeanExtendedBlockAverageMap_apply_congr (N := towerSize D.L N i) hV)
    hL hm' ho h hΞ hP

end Restriction

end LatticeGauge.LargeField
