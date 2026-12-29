/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainStep
public import GibbsMeasure.Model.LatticeGauge.BlockAverageSupport

/-!
# Locality of the mixed data: the constraint half of the frozen exteriors

The large-field step freezes the variables outside the regions it integrates (research note RS12
leaf J4; CMP 122 (1989) 175, (1.71)–(1.76)). Its constraint half is a locality statement: the
averages of a finest field on a level read the field only on the read cone of the iterated block
average (`levelReadLinks`, RS11 `box_average.md` Corollary 3.2).

* `finestAverage_apply_congr`: two finest fields equal on the read cone of `M^{K-i}` over a set `T`
  of links of level `i` have the same averages on `T`;
* `mixedData_apply_congr`: hence the same mixed data on the retained bonds of level `i` when they
  agree on the read cone of these bonds.

* `finestAverage_self`: the average on the finest level is the field;
* `apply_eq_of_mixedData_eq`: **the data freeze the field outside `Ω 1`** when `Ω 0` is the whole
  torus: two finest fields with the same mixed data agree on every link with both end points
  outside `Ω 1` (CMP 102b (1985) (3) at `j = 0`, `Λ_0 = Ω_0 ∖ Ω_1` as a set of bonds at the finest
  scale; a link from `Λ_0` into `Ω 1` is not data, `retainedBonds`).

The other half is CMP 102b Theorem 1 in the domain form (W94). On the carrier its consumer takes
`Ω 0 = univ` (repair (1) of DOMAIN-ACTION-X, research note RS14 §2.2): then the carrier's problem,
the whole-torus Wilson action with the constraint `mixedData`, is CMP 102b (5)–(6) with `Ω₀` the
torus, and the exterior of `Ω 1` is frozen by the data (`apply_eq_of_mixedData_eq`). For
`Ω 0 ≠ univ` the field outside `Ω 0` is unconstrained and orbit uniqueness of the minimal
configurations is false (RS14 (2.4a): flat fields with different Polyakov loops); the localised
fields of CMP 122 (1989) 175, (1.74) need a fixed exterior instead.
-/

@[expose] public section

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
/-- **The average on a level reads only its cone**: if two finest fields agree on the read cone of
`M^{K-i}` over the links `T` of level `i`, their averages on level `i` agree on `T`. -/
theorem finestAverage_apply_congr {i : ℕ} (hi : i ≤ K)
    {T : Set (LatticeLink (ι → ZMod (towerSize L N i)) ι)} {U U' : LevelField ι n L N K}
    (h : ∀ l ∈ levelReadLinks L N i (K - i) T,
      cast (congrArg (LevelField ι n L N) (Nat.add_sub_cancel' hi).symm) U l =
        cast (congrArg (LevelField ι n L N) (Nat.add_sub_cancel' hi).symm) U' l) :
    ∀ c ∈ T, finestAverage L N i U c = finestAverage L N i U' c := by
  intro c hc
  simp only [finestAverage, hi, ↓reduceDIte]
  exact levelAverage_apply_congr i (K - i) h c hc

/-- **The mixed data on a level read only the cone of the retained bonds**: two finest fields
equal on the read cone of the retained bonds of level `i` have the same mixed data there. -/
theorem mixedData_apply_congr {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (i : Fin (K + 1))
    {U U' : LevelField ι n L N K}
    (h : ∀ l ∈ levelReadLinks L N i (K - i) (retainedBonds L N K Ω i : Set _),
      cast (congrArg (LevelField ι n L N) (Nat.add_sub_cancel' (Nat.le_of_lt_succ i.2)).symm) U l =
        cast (congrArg (LevelField ι n L N) (Nat.add_sub_cancel' (Nat.le_of_lt_succ i.2)).symm)
          U' l) :
    mixedData Ω U i = mixedData Ω U' i := by
  funext b
  exact finestAverage_apply_congr (Nat.le_of_lt_succ i.2) h b.1 b.2

omit [NeZero L] [NeZero N] in
/-- A `0`-fold average through a cast is the field. -/
theorem levelAverage_cast_of_eq_zero {j : ℕ} (hj : j = 0)
    (e : LevelField ι n L N K = LevelField ι n L N (K + j)) (U : LevelField ι n L N K) :
    levelAverage L N K j (cast e U) = U := by
  subst hj
  rfl

omit [NeZero L] [NeZero N] in
/-- **The average on the finest level is the field.** -/
theorem finestAverage_self (U : LevelField ι n L N K) : finestAverage L N K U = U := by
  unfold finestAverage
  simp only [le_refl, ↓reduceDIte]
  exact levelAverage_cast_of_eq_zero (Nat.sub_self K) _ U

omit [NeZero L] [NeZero N] in
/-- **The average on the finest level is the field**, link by link. -/
@[simp]
theorem finestAverage_self_apply (U : LevelField ι n L N K)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : finestAverage L N K U l = U l :=
  congrFun (finestAverage_self U) l

/-- **The data freeze the field outside `Ω 1`** (CMP 102b (1985) (3) at `j = 0`): on a domain
sequence with `Ω 0` the whole torus, a link with both end points outside `Ω 1` is a retained bond
of the finest level, so two finest fields with the same mixed data agree on it. -/
theorem apply_eq_of_mixedData_eq {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (h0 : Ω 0 = Finset.univ) {U U' : LevelField ι n L N K}
    (h : mixedData Ω U = mixedData Ω U') {l : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hl : l.site ∉ Ω 1) (hl' : l.target (Pi.single · 1) ∉ Ω 1) : U l = U' l := by
  have hlayer0 {x : ι → ZMod (towerSize L N K)} (hx : x ∉ Ω 1) : Multiscale.layer K Ω x = 0 :=
    Nat.findGreatest_eq_zero_iff.2 fun j hj hjK hxj ↦
      hx (hΩ.antitone_le (Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 hj)) hjK hxj)
  have hnin {x : ι → ZMod (towerSize L N K)} (hx : x ∉ Ω 1) :
      x ∉ levelInnerSites L N K Ω (Fin.last K) := by
    intro hin
    rw [← towerIndex_self (L := L) (N := N) x] at hin
    have := ((mem_levelInnerSites_towerIndex_iff hΩ le_rfl x).1 hin).2
    rw [hlayer0 hx] at this
    omega
  have hmem : l ∈ retainedBonds L N K Ω (Fin.last K) := by
    rw [mem_retainedBonds]
    refine ⟨Or.inl (Finset.mem_image.2 ⟨l.site, Finset.mem_filter.2
      ⟨h0 ▸ Finset.mem_univ _, by rw [hlayer0 hl]; simp⟩, towerIndex_self _⟩), hnin hl, hnin hl'⟩
  have h' := congrFun (congrFun h (Fin.last K)) ⟨l, hmem⟩
  change finestAverage L N K U l = finestAverage L N K U' l at h'
  rwa [finestAverage_self_apply, finestAverage_self_apply] at h'

end LatticeGauge.LargeField
