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

The other half, that the minimal configurations of mixed data on nested domains depend only on
the data (CMP 102b (1985) Theorem 1 in the domain form), is W94's statement.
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

end LatticeGauge.LargeField
