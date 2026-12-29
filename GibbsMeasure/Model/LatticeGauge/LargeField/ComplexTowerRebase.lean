/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerRebase
public import GibbsMeasure.Model.LatticeGauge.LargeField.ComplexTowerDomain

/-!
# Rebasing the complex tower

The complex tower over `(ℤ/L^a N)^ι` is the complex tower over `(ℤ/N)^ι` from the level `a`, read
through `castLink` (`TowerRebase.lean` for the tower map of a rule):
`complexLevelAverage_towerSize_castLink`, `finestComplexAverage_towerSize_castLink`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}

omit [Fintype ι] [LinearOrder ι] in
/-- A unit-valued field cast along an equality of levels is the field read through `castLink`. -/
theorem cast_levelFieldUnits_apply {L N K₁ K₂ : ℕ} (e : K₁ = K₂)
    {h : (LatticeLink (ι → ZMod (towerSize L N K₁)) ι → (Matrix n n ℂ)ˣ) =
      (LatticeLink (ι → ZMod (towerSize L N K₂)) ι → (Matrix n n ℂ)ˣ)}
    (W : LatticeLink (ι → ZMod (towerSize L N K₁)) ι → (Matrix n n ℂ)ˣ)
    (l : LatticeLink (ι → ZMod (towerSize L N K₂)) ι) :
    cast h W l = W (castLink (towerSize L N K₂) (towerSize L N K₁) l) := by
  subst e
  rw [castLink_self]
  rfl

omit [Fintype n] [DecidableEq n] in
/-- Fields of the levels `m + d`, `m + d'`, `d = d'`, that agree through `castLink` have the same
complex average on the level `m`. -/
theorem complexLevelAverage_congr_castLink {A : Type*} [CStarAlgebra A] {L N m d d' : ℕ}
    (h : d = d') (U : LatticeLink (ι → ZMod (towerSize L N (m + d))) ι → Aˣ)
    (U' : LatticeLink (ι → ZMod (towerSize L N (m + d'))) ι → Aˣ)
    (hU : ∀ l, U l = U' (castLink (towerSize L N (m + d)) (towerSize L N (m + d')) l))
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    complexLevelAverage L N m d U c = complexLevelAverage L N m d' U' c := by
  subst h
  have hUU : U = U' := funext fun l ↦ (hU l).trans (by rw [castLink_self])
  rw [hUU]

omit [Fintype n] [DecidableEq n] in
/-- **The `k`-fold complex average over `(ℤ/L^a N)^ι` is the one over `(ℤ/N)^ι` at the levels
shifted by `a`**, of the field read through `castLink`, on the cast link. -/
theorem complexLevelAverage_towerSize_castLink {A : Type*} [CStarAlgebra A] (N a m : ℕ) :
    ∀ (k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L (towerSize L N a) (m + k))) ι → Aˣ)
      (c : LatticeLink (ι → ZMod (towerSize L (towerSize L N a) m)) ι),
      complexLevelAverage L (towerSize L N a) m k U c =
        complexLevelAverage L N (a + m) k
          (fun l ↦ U (castLink (towerSize L N (a + m + k)) (towerSize L (towerSize L N a) (m + k))
            l))
          (castLink (towerSize L (towerSize L N a) m) (towerSize L N (a + m)) c)
  | 0, U, c => by
    change U c = U (castLink (towerSize L N (a + m)) (towerSize L (towerSize L N a) m)
      (castLink (towerSize L (towerSize L N a) m) (towerSize L N (a + m)) c))
    rw [castLink_castLink (towerSize_add L N a m).symm]
  | k + 1, U, c => by
    have hs : towerSize L (towerSize L N a) (m + k) = towerSize L N (a + m + k) := by
      rw [Nat.add_assoc, towerSize_add L N a (m + k)]
    refine (complexLevelAverage_towerSize_castLink N a m k
      (complexBlockAverage L (towerSize L (towerSize L N a) (m + k)) U) c).trans ?_
    exact congrArg (fun X ↦ complexLevelAverage L N (a + m) k X
      (castLink (towerSize L (towerSize L N a) m) (towerSize L N (a + m)) c))
      (funext fun l ↦ rule_apply_castLink hs (fun M ↦ complexBlockAverage L M) U l)

/-- **The level shift of the complex tower**: for `a + k = K`, the complex average on the level
`j` of the tower of depth `k` over `(ℤ/L^a N)^ι`, of a field read through `castLink`, is the
complex average on the level `a + j` of the tower of depth `K` over `(ℤ/N)^ι`, on the cast link. -/
theorem finestComplexAverage_towerSize_castLink (N a k K : ℕ) (hK : a + k = K)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ) (j : ℕ)
    (l : LatticeLink (ι → ZMod (towerSize L (towerSize L N a) j)) ι) :
    finestComplexAverage L (towerSize L N a) k j
        (fun l ↦ W (castLink (towerSize L (towerSize L N a) k) (towerSize L N K) l)) l =
      finestComplexAverage L N K (a + j) W
        (castLink (towerSize L (towerSize L N a) j) (towerSize L N (a + j)) l) := by
  subst hK
  by_cases hj : j ≤ k
  · have hj' : a + j ≤ a + k := by omega
    simp only [finestComplexAverage, hj, hj', ↓reduceDIte]
    refine (complexLevelAverage_towerSize_castLink N a j (k - j) _ l).trans ?_
    refine complexLevelAverage_congr_castLink (by omega) _ _ (fun l' ↦ ?_) _
    have e1 : towerSize L N (a + j + (k - j)) = towerSize L (towerSize L N a) (j + (k - j)) := by
      rw [Nat.add_assoc, towerSize_add L N a (j + (k - j))]
    have e2 : towerSize L (towerSize L N a) (j + (k - j)) = towerSize L (towerSize L N a) k := by
      rw [Nat.add_sub_cancel' hj]
    have e4 : towerSize L N (a + j + (k - j)) = towerSize L N (a + j + (a + k - (a + j))) :=
      congrArg (towerSize L N) (by omega)
    rw [cast_levelFieldUnits_apply (Nat.add_sub_cancel' hj).symm,
      cast_levelFieldUnits_apply (Nat.add_sub_cancel' hj').symm]
    rw [castLink_trans e1, castLink_trans (e1.trans e2), castLink_trans e4]
  · have hj' : ¬ a + j ≤ a + k := by omega
    simp only [finestComplexAverage, hj, hj', ↓reduceDIte]

end LatticeGauge.LargeField

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.LargeField.cast_levelFieldUnits_apply' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.cast_levelFieldUnits_apply

/-- info:
'LatticeGauge.LargeField.complexLevelAverage_congr_castLink' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.complexLevelAverage_congr_castLink

/-- info:
'LatticeGauge.LargeField.complexLevelAverage_towerSize_castLink' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.complexLevelAverage_towerSize_castLink

/-- info:
'LatticeGauge.LargeField.finestComplexAverage_towerSize_castLink' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.finestComplexAverage_towerSize_castLink
