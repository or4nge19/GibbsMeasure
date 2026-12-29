/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.Complex
public import GibbsMeasure.Model.LatticeGauge.LargeField.Straightening

/-!
# Domains along the native complex-average sequence

One-step domain clauses along a sequence of actual block averages supply the domain
of every iterated complex average. No new tower or domain predicate is introduced.
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N K : ℕ}

/-- One-step domain clauses at every level suffice for every subchain of the native
complex average. The sequence is required to satisfy its actual averaging recursion. -/
theorem complexLevelAverageDefined_of_sequence
    (W : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)
    (hW : ∀ j < K, W j = complexBlockAverage L (towerSize L N j) (W (j + 1)))
    (hdom : ∀ j < K, ∀ c, W (j + 1) ∈ complexBlockAverageDomain A L (towerSize L N j) c)
    (m k : ℕ) (hm : m + k ≤ K) :
    ∀ c, complexLevelAverageDefined A L N m k (W (m + k)) c := by
  induction k with
  | zero => intro c; trivial
  | succ k ih =>
    intro c
    refine (complexLevelAverageDefined_succ m k _ c).2 ⟨?_, ?_⟩
    · intro l _
      exact hdom (m + k) (by omega) l
    · have heq : complexBlockAverage L (towerSize L N (m + k)) (W (m + (k + 1))) =
          W (m + k) := (hW (m + k) (by omega)).symm
      rw [heq]
      exact ih (by omega) c

end LatticeGauge

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

section Finest

variable {ι n : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι]
  {L N K : ℕ}

omit [Fintype ι] [LinearOrder ι] in
/-- The field types of the levels `K` and `i + (K - i)` agree for `i ≤ K`. -/
theorem levelFieldUnits_cast_eq (L N : ℕ) {i K : ℕ} (h : i ≤ K) :
    (LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ) =
      (LatticeLink (ι → ZMod (towerSize L N (i + (K - i)))) ι → (Matrix n n ℂ)ˣ) := by
  rw [Nat.add_sub_cancel' h]

variable (L N K) in
/-- **The complex average on level `i`** of a complex field `W` of the finest level `K` (YM3
L3873–3876: `M'(𝐔) = M^C_{𝐁'}(𝐔)` "uses the complex branch at every step, including when `𝐔` is
real"): the `K - i`-fold iterate of the complex branch (I-3-53) (`complexLevelAverage`) on the
link `b` of level `i`; the identity above the finest level (as the real `finestAverage`). -/
noncomputable def finestComplexAverage (i : ℕ)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) : (Matrix n n ℂ)ˣ :=
  if h : i ≤ K then complexLevelAverage L N i (K - i) (cast (levelFieldUnits_cast_eq L N h) W) b
  else 1

variable (L N K) in
/-- **The domain of the complex average on level `i`** (YM3 L3883: "every average defining
`M'(𝐔)` exists"; the recursive domain L1219–1230): every participating one-step average is taken
on its domain `𝒪'` (`complexLevelAverageDefined`); `True` above the finest level. -/
def finestComplexAverageDefined (i : ℕ)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) : Prop :=
  if h : i ≤ K then
    complexLevelAverageDefined (Matrix n n ℂ) L N i (K - i)
      (cast (levelFieldUnits_cast_eq L N h) W) b
  else True

end Finest

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ}

omit [Fintype n] [DecidableEq n] in
/-- The complex iterate does not see how its height is written. -/
theorem complexLevelAverage_congr_height {A : Type*} [CStarAlgebra A] {m k k' : ℕ} (hk : k = k')
    {U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → Aˣ}
    {U' : LatticeLink (ι → ZMod (towerSize L N (m + k'))) ι → Aˣ} (h : HEq U U') :
    complexLevelAverage L N m k U = complexLevelAverage L N m k' U' := by
  subst hk
  rw [eq_of_heq h]

/-- **The complex average on the finest level is the field.** -/
theorem finestComplexAverage_self {K : ℕ}
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    finestComplexAverage L N K K W b = W b := by
  unfold finestComplexAverage
  simp only [le_refl, ↓reduceDIte]
  rw [complexLevelAverage_congr_height (k := K - K) (k' := 0) (Nat.sub_self K)
    (U := cast (levelFieldUnits_cast_eq L N le_rfl) W) (U' := W) (cast_heq _ _)]
  rfl

/-- **The complex average on level `i` is the complex one-step average of that on level
`i + 1`** (`𝓜^{k+1} = 𝓜 ∘ 𝓜^k`, `complexLevelAverage_succ_left`). -/
theorem finestComplexAverage_succ {K i : ℕ} (hi : i + 1 ≤ K)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ) :
    (fun b ↦ finestComplexAverage L N K i W b) =
      complexBlockAverage L (towerSize L N i) (fun b ↦ finestComplexAverage L N K (i + 1) W b) := by
  have h1 : i ≤ K := by omega
  funext b
  simp only [finestComplexAverage, h1, hi, ↓reduceDIte]
  have e : (LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ) =
      (LatticeLink (ι → ZMod (towerSize L N (i + (K - (i + 1) + 1)))) ι → (Matrix n n ℂ)ˣ) := by
    rw [show i + (K - (i + 1) + 1) = K by omega]
  rw [complexLevelAverage_congr_height (k := K - i) (k' := K - (i + 1) + 1) (by omega)
      (U := cast (levelFieldUnits_cast_eq L N h1) W) (U' := cast e W)
      ((cast_heq _ _).trans (cast_heq _ _).symm),
    complexLevelAverage_succ_left L N i (K - (i + 1)) (cast e W)
      (cast (levelFieldUnits_cast_eq L N hi) W) ((cast_heq _ _).trans (cast_heq _ _).symm)]
  rfl

end LatticeGauge.LargeField
