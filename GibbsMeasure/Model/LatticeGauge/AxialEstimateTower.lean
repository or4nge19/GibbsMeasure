/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AxialEstimateBackground
public import GibbsMeasure.Model.LatticeGauge.AveragePlaquetteSpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvature

/-!
# The relative axial-gauge estimate down the tower

T. Bałaban, *Spaces of regular gauge field configurations on a lattice and gauge fixing
conditions*, CMP 99 (1985), 75, Lemma 1, (1.24)–(1.25), and its iteration (1.65), p. 88: the
hypothesis (1.66) of the inductive Theorem 4 (the axial-to-Landau chart, CHART-X).

* `norm_sub_le_of_torusSpecialUnitaryRelativeAxial`: **Lemma 1 for `SU(n)` fields** with the
  carrier's special unitary average (`torusSpecialUnitaryBlockAverageMap`). If `W` and `W₀` have
  the same transports along the axial words from the block centres (the axial gauge of
  `V′ = W W₀⁻¹` relative to `W₀`, CMP 99a (1.19), `relativePathHolonomy_eq_one_iff`), their
  plaquettes are within `δ` of `1`, and their averages are within `a` of each other, then `W` and
  `W₀` are within `a + (π + 4) ((d + 1) L)² δ` of each other, link by link. For small plaquettes
  (`n (2 (d + 1) L)² δ < 2`, torus not too small) the special unitary average is the
  double-contour average (`toUnitary_torusSpecialUnitaryBlockAverageMap_of_trace_eq_zero`,
  `trace_torusSpecialUnitaryBlockGenerator_eq_zero_of_near`), and the `U(n)` Lemma 1
  (`norm_sub_one_le_of_torusRelativeAxial`) applies to `V′ = W W₀⁻¹`.
* `IsTowerRelativeAxial`: the relative axial gauge (1.19) on every level of the tower, on the
  whole torus.
* `norm_finestAverage_sub_le_of_isTowerRelativeAxial`: **the iteration (1.65)**. If the averages
  on the coarsest level are within `a`, then on level `i` they are within
  `a + (π + 4) ((d + 1) L)² ∑_{1 ≤ m ≤ i} δ_m`, `δ_m` the plaquette bound on level `m`.
  CMP 99a (1.65) takes `δ_m` of order `α₀ L^{-2(k-m)}`, whose sum is `O(α₀)`: `|Ū′^j - 1| <
  11 d² α₀ + α₁`.

**Scope.** The whole torus (CMP 99a states (1.65) on `Ω_j^{(j)}`). The domain form needs the
locality remark after Lemma 1 (p. 80), proved in `AxialEstimateLocal`
(`norm_sub_le_of_torusSpecialUnitaryRelativeAxial_of_blocks`). The axial gauge is the
single-contour one of CMP 99a (1.15), along `axialWord`; the carrier's `IsDomainStepCritical`
uses the averaged contour variables of CMP 109 (2.2).
-/

@[expose] public section

open Real

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

/-! ### One step -/

section OneStep

variable {L N : ℕ} [NeZero L] [NeZero N] {o : List ι} {δ : ℝ}

/-- **CMP 99a Lemma 1 for `SU(n)` fields**: for `W` in the axial gauge relative to `W₀` along the
axial words of an ordering `o` of all directions, with plaquettes within `δ` of `1` and special
unitary averages within `a`, every link of `W` is within `a + (π + 4) ((d + 1) L)² δ` of the link
of `W₀`, if `n (2 (d + 1) L)² δ < 2` and the torus is not too small. -/
theorem norm_sub_le_of_torusSpecialUnitaryRelativeAxial (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {W₀ W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hW : ∀ x, pathHolonomy (Pi.single · 1) W (torusBlockCenter L N (torusBlockIndex L N x))
        (axialWord o (torusBlockOffset L N x)) =
      pathHolonomy (Pi.single · 1) W₀ (torusBlockCenter L N (torusBlockIndex L N x))
        (axialWord o (torusBlockOffset L N x)))
    (hp₀ : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField W₀) p :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ)
    (hp : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField W) p :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ) (hδ : 0 ≤ δ)
    (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) < 2)
    {a : ℝ} (hM : ∀ c, ‖((torusSpecialUnitaryBlockAverageMap L N W c :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - torusSpecialUnitaryBlockAverageMap L N W₀ c‖
        ≤ a)
    (l : LatticeLink (ι → ZMod (L * N)) ι) :
    ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - W₀ l‖ ≤
      a + (π + 4) * ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) := by
  set V₀ := toUnitaryField W₀ with hV₀
  set V' : LatticeLink (ι → ZMod (L * N)) ι → unitary (Matrix n n ℂ) :=
    fun l ↦ toUnitaryField W l * (toUnitaryField W₀ l)⁻¹ with hV'
  have hVV : V' * V₀ = toUnitaryField W := funext fun l ↦ by simp [hV', hV₀]
  -- the special unitary averages are the double-contour averages
  have havg (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
      (hU : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField U) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ) (c : LatticeLink (ι → ZMod N) ι) :
      (torusBlockAverageMap (A := Matrix n n ℂ) L N (toUnitaryField U) c : Matrix n n ℂ) =
        (torusSpecialUnitaryBlockAverageMap L N U c : Matrix n n ℂ) := by
    rw [← toUnitary_torusSpecialUnitaryBlockAverageMap_of_trace_eq_zero U c
      (trace_torusSpecialUnitaryBlockGenerator_eq_zero_of_near U c hδ hRM (fun p _ ↦ hU p) hn)]
    rfl
  have h := norm_sub_one_le_of_torusRelativeAxial (V₀ := V₀) (V' := V') ho ho'
    (fun x ↦ by
      rw [hVV, hV₀, pathHolonomy_toUnitaryField, pathHolonomy_toUnitaryField, hW x])
    hp₀ (by rw [hVV]; exact hp) hδ (a := a) (fun c ↦ by
      rw [hVV, havg W hp c, hV₀, havg W₀ hp₀ c]
      exact hM c) l
  calc ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - W₀ l‖
      = ‖((toUnitaryField W l : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - toUnitaryField W₀ l‖ :=
        rfl
    _ = ‖((V' l : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ :=
        CStarRing.norm_coe_unitary_sub _ _
    _ ≤ _ := h

end OneStep

/-! ### Down the tower -/

section Tower

variable {L N K : ℕ} [NeZero L] [NeZero N]

variable (L N) in
/-- **The relative axial gauge on every level** (CMP 99a (1.19), on the whole torus): on every
level `i + 1 ≤ K`, the averages of `U` and of the background `U₀` have the same transports along
the axial words of `o` from the block centres; equivalently the relative variables
`Ū′^{i+1} = Ū^{i+1} (Ū₀^{i+1})⁻¹` are in the block axial gauge relative to `Ū₀^{i+1}`
(`relativePathHolonomy_eq_one_iff`). -/
def IsTowerRelativeAxial (o : List ι) (U₀ U : LevelField ι n L N K) : Prop :=
  ∀ i, i < K → ∀ x : ι → ZMod (L * towerSize L N i),
    pathHolonomy (Pi.single · 1) (LargeField.finestAverage L N (i + 1) U)
        (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))
        (axialWord o (torusBlockOffset L (towerSize L N i) x)) =
      pathHolonomy (Pi.single · 1) (LargeField.finestAverage L N (i + 1) U₀)
        (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))
        (axialWord o (torusBlockOffset L (towerSize L N i) x))

omit [NeZero L] [NeZero N] in
/-- Witness: every field is in the relative axial gauge of itself. -/
theorem isTowerRelativeAxial_self (o : List ι) (U : LevelField ι n L N K) :
    IsTowerRelativeAxial L N o U U :=
  fun _ _ _ ↦ rfl

/-- **The iteration (1.65) of CMP 99a**: for `U` in the relative axial gauge of `U₀` on every
level, with plaquettes on level `m` within `δ m` of `1` (both fields), `n (2 (d + 1) L)² δ m < 2`,
the torus not too small, and the coarsest averages within `a`, the averages on level `i ≤ K` are
within `a + (π + 4) ((d + 1) L)² ∑_{1 ≤ m ≤ i} δ m` of each other, link by link. -/
theorem norm_finestAverage_sub_le_of_isTowerRelativeAxial {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {U₀ U : LevelField ι n L N K} (hax : IsTowerRelativeAxial L N o U₀ U)
    {δ : ℕ → ℝ} (hδ : ∀ m, 0 ≤ δ m)
    (hp₀ : ∀ m ≤ K, ∀ p, ‖((plaquetteHolonomy (Pi.single · 1)
      (toUnitaryLevelField (LargeField.finestAverage L N m U₀)) p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ ≤ δ m)
    (hp : ∀ m ≤ K, ∀ p, ‖((plaquetteHolonomy (Pi.single · 1)
      (toUnitaryLevelField (LargeField.finestAverage L N m U)) p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ ≤ δ m)
    (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N)
    (hn : ∀ m, (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ m) < 2)
    {a : ℝ} (ha : ∀ c, ‖((LargeField.finestAverage L N 0 U c : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) - LargeField.finestAverage L N 0 U₀ c‖ ≤ a) :
    ∀ i ≤ K, ∀ l, ‖((LargeField.finestAverage L N i U l : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) - LargeField.finestAverage L N i U₀ l‖ ≤
        a + (π + 4) * ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 *
          ∑ m ∈ Finset.Icc 1 i, δ m) := by
  intro i
  induction i with
  | zero =>
    intro _ l
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero, mul_zero, add_zero]
    exact ha l
  | succ i ih =>
    intro hi l
    have hN : N ≤ towerSize L N i := by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) i)
    have hstep := norm_sub_le_of_torusSpecialUnitaryRelativeAxial (L := L)
      (N := towerSize L N i) (δ := δ (i + 1)) ho ho'
      (W₀ := LargeField.finestAverage L N (i + 1) U₀)
      (W := LargeField.finestAverage L N (i + 1) U) (hax i (by omega)) (hp₀ (i + 1) hi)
      (hp (i + 1) hi) (hδ (i + 1)) (hRM.trans (Nat.mul_le_mul_left L hN)) (hn (i + 1))
      (a := a + (π + 4) * ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 *
        ∑ m ∈ Finset.Icc 1 i, δ m))
      (fun c ↦ by
        rw [← LargeField.finestAverage_succ hi, ← LargeField.finestAverage_succ hi]
        exact ih (by omega) c) l
    refine hstep.trans_eq ?_
    rw [Finset.sum_Icc_succ_top (by omega)]
    ring

end Tower

end LatticeGauge
