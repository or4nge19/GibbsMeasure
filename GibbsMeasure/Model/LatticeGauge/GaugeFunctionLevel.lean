/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionTower

/-!
# The averages of gauge transformations between two levels of the tower

T. Bałaban, CMP 98 (1985), Section C, (78)–(80): for a configuration `U₀` the `j`-step average
of a gauge transformation `u` is defined inductively, each step the one-step average (78) at the
averaged background `Ū₀^j` of its level, `(R₀u)‾^{j+1} = (R(Ū₀^j) (R₀u)‾^j)‾`. CMP 99a (1.29)
constrains these averages on the sets `Λ_j` of a domain sequence, one level at a time: this
needs the averages between any two levels of the tower, not only down to the coarsest one
(`iterGaugeTransformAverage`).

* `levelGaugeTransformAverage F L N V i k`: the `k`-step average from level `i + k` to level `i`
  at the backgrounds `V j` of the levels (a family over the levels: Bałaban's `Ū₀^{K-j}` on the
  torus of level `j`), by recursion on `k` as `levelAverage`: the one-step average
  `gaugeTransformAverage` from the finest level `i + k + 1` at the background `V (i + k + 1)`,
  then the `k`-step average. The coarsest step outermost: `levelGaugeTransformAverage_succ_left`.
* `finestGaugeTransformAverage F L N K V i`: from the finest level `K` to the level `i ≤ K` (`1`
  above the finest level), as `LargeField.finestAverage`; the finest level is the gauge
  transformation (`finestGaugeTransformAverage_self`), each level is the one-step average of the
  next at the background of the next (`finestGaugeTransformAverage_succ`), and the trivial gauge
  transformation averages to the trivial one (`finestGaugeTransformAverage_one`).
* **Identification** (`finestGaugeTransformAverage_zero_eq_iterGaugeTransformAverage`): at the
  backgrounds of the averaged fields of a unitary field `U` (`levelField`), the average down to
  level `0` is `iterGaugeTransformAverage A F L N K U`, the object of CMP 98 Proposition 10 on the
  carrier (`exists_iterGaugeTransformAverage_le`).
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {F : (ι → ℤ) → Finset (List (ι × Bool))} {L N : ℕ}

/-! ### Between two levels -/

section Level

variable (F L N) in
/-- **The `k`-step average of gauge transformations from level `i + k` to level `i`** (CMP 98
(79)–(80)) at the backgrounds `V j` of the levels: the one-step average
`gaugeTransformAverage` (CMP 98 (78)) from the finest level at the background `V (i + k + 1)`,
then the `k`-step average. -/
noncomputable def levelGaugeTransformAverage
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ) (i : ℕ) :
    (k : ℕ) → ((ι → ZMod (towerSize L N (i + k))) → Aˣ) → (ι → ZMod (towerSize L N i)) → Aˣ
  | 0 => fun v ↦ v
  | k + 1 => fun v ↦ levelGaugeTransformAverage V i k
      (gaugeTransformAverage F L (towerSize L N (i + k)) (V (i + k + 1)) v)

variable (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)

@[simp]
theorem levelGaugeTransformAverage_zero (i : ℕ)
    (v : (ι → ZMod (towerSize L N (i + 0))) → Aˣ) :
    levelGaugeTransformAverage F L N V i 0 v = v :=
  rfl

theorem levelGaugeTransformAverage_succ (i k : ℕ)
    (v : (ι → ZMod (towerSize L N (i + (k + 1)))) → Aˣ) :
    levelGaugeTransformAverage F L N V i (k + 1) v =
      levelGaugeTransformAverage F L N V i k
        (gaugeTransformAverage F L (towerSize L N (i + k)) (V (i + k + 1)) v) :=
  rfl

/-- **The average of the trivial gauge transformation is trivial** on every level. -/
@[simp]
theorem levelGaugeTransformAverage_one (i : ℕ) :
    ∀ k, levelGaugeTransformAverage F L N V i k 1 = 1
  | 0 => rfl
  | k + 1 => by
    rw [levelGaugeTransformAverage_succ]
    exact (congrArg (levelGaugeTransformAverage F L N V i k)
      (gaugeTransformAverage_one (F := F) (L := L) (N := towerSize L N (i + k))
        (V (i + k + 1)))).trans (levelGaugeTransformAverage_one i k)

/-- The one-step average of gauge transformations equal across equal levels. -/
theorem heq_gaugeTransformAverage {a a' : ℕ} (h : a = a')
    {W : LatticeLink (ι → ZMod (towerSize L N (a + 1))) ι → Aˣ}
    {W' : LatticeLink (ι → ZMod (towerSize L N (a' + 1))) ι → Aˣ} (hW : HEq W W')
    {v : (ι → ZMod (towerSize L N (a + 1))) → Aˣ} {v' : (ι → ZMod (towerSize L N (a' + 1))) → Aˣ}
    (hv : HEq v v') :
    HEq (gaugeTransformAverage F L (towerSize L N a) W v)
      (gaugeTransformAverage F L (towerSize L N a') W' v') := by
  subst h
  rw [eq_of_heq hW, eq_of_heq hv]

/-- The averages of gauge transformations equal across equal levels. -/
theorem heq_levelGaugeTransformAverage {i i' k k' : ℕ} (hi : i = i') (hk : k = k')
    {v : (ι → ZMod (towerSize L N (i + k))) → Aˣ} {v' : (ι → ZMod (towerSize L N (i' + k'))) → Aˣ}
    (hv : HEq v v') :
    HEq (levelGaugeTransformAverage F L N V i k v)
      (levelGaugeTransformAverage F L N V i' k' v') := by
  subst hi
  subst hk
  rw [eq_of_heq hv]

/-- **The coarsest step outermost**: the `k + 1`-step average to level `i` is the one-step average
at the background `V (i + 1)` of the `k`-step average to level `i + 1`. -/
theorem levelGaugeTransformAverage_succ_left (i : ℕ) :
    ∀ (k : ℕ) (v : (ι → ZMod (towerSize L N (i + (k + 1)))) → Aˣ)
      (v' : (ι → ZMod (towerSize L N (i + 1 + k))) → Aˣ), HEq v v' →
      levelGaugeTransformAverage F L N V i (k + 1) v =
        gaugeTransformAverage F L (towerSize L N i) (V (i + 1))
          (levelGaugeTransformAverage F L N V (i + 1) k v')
  | 0, v, v', hv => by
    have h : v = v' := eq_of_heq hv
    subst h
    rfl
  | k + 1, v, v', hv => by
    rw [levelGaugeTransformAverage_succ]
    exact levelGaugeTransformAverage_succ_left i k _ _
      (heq_gaugeTransformAverage (by omega) (congr_arg_heq V (by omega)) hv)

end Level

/-! ### From the finest level -/

section Finest

variable {K : ℕ} (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)

variable (F L N K) in
/-- **The average of a gauge transformation of the finest level `K` on level `i`**: the
`K - i`-step average (`levelGaugeTransformAverage`); `1` above the finest level. -/
noncomputable def finestGaugeTransformAverage (i : ℕ) (v : (ι → ZMod (towerSize L N K)) → Aˣ) :
    (ι → ZMod (towerSize L N i)) → Aˣ :=
  if h : i ≤ K then
    levelGaugeTransformAverage F L N V i (K - i)
      (cast (congrArg (fun a ↦ (ι → ZMod (towerSize L N a)) → Aˣ) (Nat.add_sub_cancel' h).symm) v)
  else 1

theorem finestGaugeTransformAverage_of_le {i : ℕ} (h : i ≤ K)
    (v : (ι → ZMod (towerSize L N K)) → Aˣ) :
    finestGaugeTransformAverage F L N K V i v =
      levelGaugeTransformAverage F L N V i (K - i)
        (cast (congrArg (fun a ↦ (ι → ZMod (towerSize L N a)) → Aˣ)
          (Nat.add_sub_cancel' h).symm) v) := by
  rw [finestGaugeTransformAverage, dite_eq_left_of_eq_true (eq_true h)]

/-- **The average on the finest level is the gauge transformation.** -/
@[simp]
theorem finestGaugeTransformAverage_self (v : (ι → ZMod (towerSize L N K)) → Aˣ) :
    finestGaugeTransformAverage F L N K V K v = v := by
  rw [finestGaugeTransformAverage_of_le V le_rfl]
  exact eq_of_heq (heq_levelGaugeTransformAverage (F := F) V (i := K) (i' := K) (k' := 0) rfl
    (Nat.sub_self K) (v' := v) (cast_heq _ v))

/-- **The trivial gauge transformation averages to the trivial one** on every level. -/
@[simp]
theorem finestGaugeTransformAverage_one (i : ℕ) :
    finestGaugeTransformAverage F L N K V i 1 = 1 := by
  unfold finestGaugeTransformAverage
  split_ifs with h
  · obtain ⟨k, rfl⟩ : ∃ k, K = i + k := ⟨K - i, (Nat.add_sub_cancel' h).symm⟩
    have key : ∀ (k' : ℕ) (hk : i + k = i + k'),
        levelGaugeTransformAverage F L N V i k'
          (cast (congrArg (fun a ↦ (ι → ZMod (towerSize L N a)) → Aˣ) hk)
            (1 : (ι → ZMod (towerSize L N (i + k))) → Aˣ)) = 1 := by
      intro k' hk
      obtain rfl : k = k' := Nat.add_left_cancel hk
      rw [cast_eq]
      exact levelGaugeTransformAverage_one V i k
    exact key _ (Nat.add_sub_cancel' h).symm
  · rfl

/-- **The averages of a gauge transformation are consistent along the tower** (CMP 98 (80)):
below the finest level, the average on level `i` is the one-step average, at the background
`V (i + 1)`, of the average on level `i + 1`. -/
theorem finestGaugeTransformAverage_succ {i : ℕ} (hi : i + 1 ≤ K)
    (v : (ι → ZMod (towerSize L N K)) → Aˣ) :
    finestGaugeTransformAverage F L N K V i v =
      gaugeTransformAverage F L (towerSize L N i) (V (i + 1))
        (finestGaugeTransformAverage F L N K V (i + 1) v) := by
  rw [finestGaugeTransformAverage_of_le V (by omega), finestGaugeTransformAverage_of_le V hi]
  have hk : K - i = K - (i + 1) + 1 := by omega
  have hK : K = i + (K - (i + 1) + 1) := by omega
  have e : ((ι → ZMod (towerSize L N K)) → Aˣ) =
      ((ι → ZMod (towerSize L N (i + (K - (i + 1) + 1)))) → Aˣ) :=
    congrArg (fun a ↦ (ι → ZMod (towerSize L N a)) → Aˣ) hK
  refine (eq_of_heq (heq_levelGaugeTransformAverage V rfl hk
    ((cast_heq _ v).trans (cast_heq e v).symm))).trans ?_
  exact levelGaugeTransformAverage_succ_left V i _ _ _ ((cast_heq e v).trans (cast_heq _ v).symm)

end Finest

/-! ### The identification with the tower of CMP 98 Proposition 10 -/

section Identification

variable [NeZero L] [NeZero N]

/-- **The average down to level `0` is `iterGaugeTransformAverage`** at the backgrounds of the
averaged fields (`levelField`) of a unitary field `U`, in the form with the levels `0 + k`. -/
theorem levelGaugeTransformAverage_zero_eq_iterGaugeTransformAverage :
    ∀ (k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
      (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ),
      (∀ j : Fin (k + 1), V j = Unitary.toUnits ∘ levelField A L N k U j) →
      ∀ (v : (ι → ZMod (towerSize L N k)) → Aˣ) (v' : (ι → ZMod (towerSize L N (0 + k))) → Aˣ),
        HEq v v' →
          levelGaugeTransformAverage F L N V 0 k v' = iterGaugeTransformAverage A F L N k U v
  | 0, U, V, _, v, v', hv => by
    have h : v = v' := eq_of_heq hv
    subst h
    rfl
  | k + 1, U, V, hV, v, v', hv => by
    rw [levelGaugeTransformAverage_succ, iterGaugeTransformAverage_succ]
    refine levelGaugeTransformAverage_zero_eq_iterGaugeTransformAverage k _ V (fun j ↦ ?_) _ _ ?_
    · exact (hV j.castSucc).trans
        (congrArg (Unitary.toUnits ∘ ·) (levelField_succ_castSucc k U j))
    · have hU : V (k + 1) = Unitary.toUnits ∘ U := by
        have h := hV (Fin.last (k + 1))
        rw [levelField_last] at h
        exact h
      refine heq_gaugeTransformAverage (Nat.zero_add k).symm ?_ hv
      exact (heq_of_eq hU.symm).trans (congr_arg_heq V (by omega))

/-- **The average down to level `0` is `iterGaugeTransformAverage`**: at the backgrounds of the
averaged fields of a unitary field `U` on the finest level `K` (`levelField`), the average of a
gauge transformation of the finest level on level `0` is the `K`-step average of CMP 98 (79)–(80)
of the carrier (`iterGaugeTransformAverage`, CMP 98 Proposition 10). -/
theorem finestGaugeTransformAverage_zero_eq_iterGaugeTransformAverage {K : ℕ}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)
    (hV : ∀ j : Fin (K + 1), V j = Unitary.toUnits ∘ levelField A L N K U j)
    (v : (ι → ZMod (towerSize L N K)) → Aˣ) :
    finestGaugeTransformAverage F L N K V 0 v = iterGaugeTransformAverage A F L N K U v := by
  rw [finestGaugeTransformAverage_of_le V (Nat.zero_le K)]
  have e : ((ι → ZMod (towerSize L N K)) → Aˣ) = ((ι → ZMod (towerSize L N (0 + K))) → Aˣ) :=
    congrArg (fun a ↦ (ι → ZMod (towerSize L N a)) → Aˣ) (Nat.zero_add K).symm
  refine (eq_of_heq (heq_levelGaugeTransformAverage V rfl (Nat.sub_zero K)
    ((cast_heq _ v).trans (cast_heq e v).symm))).trans ?_
  exact levelGaugeTransformAverage_zero_eq_iterGaugeTransformAverage K U V hV v _
    (cast_heq e v).symm

end Identification

end LatticeGauge
