/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvature
public import GibbsMeasure.Model.LatticeGauge.TowerStep
public import GibbsMeasure.Model.LatticeGauge.BlockSumStep
public import GibbsMeasure.Model.LatticeGauge.AveragePlaquetteSpecialUnitary
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.DiagonalExp

/-!
# The special unitary data are the unitary averaged fields where the loops are small

T. Bałaban, CMP 102 (1985) 277 (CMP 102b), (3) and (6) (Intro.md:24): the data of the
variational problem of Theorem 1 are the averages `Ū^j` of an `SU(n)` field on the bonds of
`𝔅_k`. On the carrier the leaf's data are `mixedData` (`finestAverage`, iterated
`torusSpecialUnitaryBlockAverageMap`: CMP 109 (0.4) in `SU(n)`, `exp (i Y₀) U(c)` with `Y₀` the
TRACELESS PART of the generator of the double-contour average), while Proposition 3 and the data
clause of the chart of §F (`exists_gaugeTransform_levelFieldN_eq_of_towerNewAverage_eq`) are
stated for the `U(n)` averaged fields `levelFieldN` (CMP 98 (52)–(53), iterated
`torusBlockAverageMap`). The two towers agree link by link wherever the loops they read are small:

* `trace_torusSpecialUnitaryBlockGenerator_eq_zero_of_loops`,
  `toUnitary_torusSpecialUnitaryBlockAverageMap_of_loops`: **one step.** If every loop of the
  double-contour average on `c` is within `2 / n` of `1`, the generator is traceless (the loops
  are special unitary; `Matrix.trace_argSelfAdjoint_eq_zero_of_norm_sub_one_lt`) and the `SU(n)`
  average on `c` is the `U(n)` one. (`trace_torusSpecialUnitaryBlockGenerator_eq_zero_of_near`
  is the form with the plaquettes near the block instead of the loops.)
* `LargeField.toUnitary_finestAverage_eq_levelFieldN`,
  `LargeField.toUnitary_mixedData_eq_levelFieldN`: **the tower, locally.** For a link `b` of level
  `i`, if the loops of the `U(n)` tower are within `2 / n` of `1` on the links `c` of the levels
  `i ≤ j < K` whose two end points lie, on level `i`, at the end points of `b` (the two-block cone
  of `b`, which contains every link that the averages on `b` read: the loops and the straight
  transport of a link stay in its two blocks, `torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord`,
  `torusBlockAverageMap_congr`), then the `SU(n)` average on `b` is the `U(n)` averaged field on
  `b`; on a retained bond this identifies the leaf's datum. The whole-level form is
  `LargeField.toUnitaryLevelField_finestAverage_eq_levelFieldN`.
* Witness: `LargeField.exists_ne_one_forall_norm_pathHolonomy_levelFieldN_sub_one_lt` (a pure
  gauge `U ≠ 1`: every loop of every level is `1`).

**Generality and the properties of the root average used** (review RV81, ruling 1). The
statements are at the carrier's root average, CMP 109 (0.4): the axis-ordered contours
`contourFamily` (one per ordering of the non-zero coordinates) on both sides of the loop, centred
blocks; `levelFieldN`, `torusBlockAverageMap` and `torusSpecialUnitaryBlockAverageMap` are defined
there. The proofs use only: (a) the generator is a real weighted sum of arguments of loop
transports (`blockAverageGenerator_eq_sum`), so that special unitary loops near `1` give a
traceless generator; (b) two-block locality: the loops and the straight transport of a link stay
in its two blocks; (c) the tower geometry (`towerIndex`, `torusBlockCenter`). Not used: the linear
part, analyticity, reality, the axial gauge, the parity of `L`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-! ### One step -/

section OneStep

variable {L N : ℕ}

/-- **The generator of the special unitary average is traceless on small loops**: if every loop
of the double-contour average on `c` (read from the centre of the block of `c.site`) is within
`2 / n` of `1`, the generator on `c` is traceless; the loops are special unitary, so their
arguments are traceless (`Matrix.trace_argSelfAdjoint_eq_zero_of_norm_sub_one_lt`). -/
theorem trace_torusSpecialUnitaryBlockGenerator_eq_zero_of_loops
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod N) ι)
    (h : ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy (Pi.single · 1) (toUnitaryField U) (torusBlockCenter L N c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ <
          2 / Fintype.card n) :
    ((torusSpecialUnitaryBlockGenerator L N U c : selfAdjoint (Matrix n n ℂ)) :
      Matrix n n ℂ).trace = 0 := by
  rw [coe_torusSpecialUnitaryBlockGenerator, blockAverageGenerator_eq_sum, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  rw [Matrix.trace_smul, Matrix.trace_argSelfAdjoint_eq_zero_of_norm_sub_one_lt ?_ (h t ht),
    smul_zero]
  rw [pathHolonomy_toUnitaryField]
  exact (pathHolonomy _ U _ _).2

/-- **On small loops the special unitary average is the double-contour average** (CMP 109 (0.4)
in `SU(n)` and in `U(n)`): if every loop of the average on `c` is within `2 / n` of `1`, then
`M_{SU(n)}(U)_c = M(U)_c` in `U(n)`. -/
theorem toUnitary_torusSpecialUnitaryBlockAverageMap_of_loops
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod N) ι)
    (h : ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy (Pi.single · 1) (toUnitaryField U) (torusBlockCenter L N c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ <
          2 / Fintype.card n) :
    Matrix.specialUnitaryGroup.toUnitary (torusSpecialUnitaryBlockAverageMap L N U c) =
      torusBlockAverageMap (A := Matrix n n ℂ) L N (toUnitaryField U) c :=
  toUnitary_torusSpecialUnitaryBlockAverageMap_of_trace_eq_zero U c
    (trace_torusSpecialUnitaryBlockGenerator_eq_zero_of_loops U c h)

end OneStep

/-! ### Along the tower -/

namespace LargeField

variable {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The special unitary average on a link is the unitary averaged field where the loops of its
cone are small** (CMP 102b (3), (6); CMP 109 (0.4); CMP 98 (52)–(53)): for a finest `SU(n)` field
`U`, a level `i ≤ K` and a link `b` of level `i`, if on every level `i ≤ j < K` every link `c`
whose two end points lie, on level `i`, at the end points of `b` has all the loops of its
double-contour average in the `U(n)` tower (`levelFieldN` of level `j + 1`) within `2 / n` of `1`,
then `toUnitary (Ū^{K-i}_{SU(n)}(U)_b) = Ū^{K-i}(U)_b`. -/
theorem toUnitary_finestAverage_eq_levelFieldN (U : LevelField ι n L N K) {i : ℕ} (hi : i ≤ K)
    (b : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (h : ∀ j, i ≤ j → j < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      (towerIndex L N j i c.site = b.site ∨
        towerIndex L N j i c.site = b.site + Pi.single b.dir 1) →
      (towerIndex L N j i (c.site + Pi.single c.dir 1) = b.site ∨
        towerIndex L N j i (c.site + Pi.single c.dir 1) = b.site + Pi.single b.dir 1) →
      ∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1)
          (levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField U) (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < 2 / Fintype.card n) :
    Matrix.specialUnitaryGroup.toUnitary (finestAverage L N i U b) =
      levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField U) i b := by
  have key : ∀ d j, j + d = K → i ≤ j → ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      (towerIndex L N j i c.site = b.site ∨
        towerIndex L N j i c.site = b.site + Pi.single b.dir 1) →
      (towerIndex L N j i (c.site + Pi.single c.dir 1) = b.site ∨
        towerIndex L N j i (c.site + Pi.single c.dir 1) = b.site + Pi.single b.dir 1) →
      Matrix.specialUnitaryGroup.toUnitary (finestAverage L N j U c) =
        levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField U) j c := by
    intro d
    induction d with
    | zero =>
      intro j hj _ c _ _
      obtain rfl : j = K := by omega
      rw [finestAverage_self_apply, levelFieldN_self]
      rfl
    | succ d ih =>
      intro j hj hij c hc₁ hc₂
      have hjK : j < K := by omega
      set V : LevelField ι n L N (j + 1) := fun l ↦ finestAverage L N (j + 1) U l
      have hsucc : finestAverage L N j U c =
          torusSpecialUnitaryBlockAverageMap L (towerSize L N j) V c :=
        congrFun (finestAverage_succ (i := j) (by omega) U) c
      -- the links read on `c` lie in the cone of `b` on level `j + 1`
      have hcone (x : ι → ZMod (towerSize L N (j + 1)))
          (hx : torusBlockIndex L (towerSize L N j) x ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N j)))) :
          towerIndex L N (j + 1) i x = b.site ∨
            towerIndex L N (j + 1) i x = b.site + Pi.single b.dir 1 := by
        rw [towerIndex_succ_eq_towerIndex_torusBlockIndex hij x]
        rcases Finset.mem_insert.1 hx with hx | hx
        · rw [hx]
          exact hc₁
        · rw [Finset.mem_singleton.1 hx]
          exact hc₂
      have hread (l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι)
          (hl₁ : torusBlockIndex L (towerSize L N j) l.site ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N j))))
          (hl₂ : torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N j)))) :
          toUnitaryField (L := L) (N := towerSize L N j) V l =
            levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField U) (j + 1) l :=
        ih (j + 1) (by omega) (by omega) l (hcone _ hl₁) (hcone _ hl₂)
      rw [hsucc, toUnitary_torusSpecialUnitaryBlockAverageMap_of_loops V c ?_,
        levelFieldN_succ _ hjK]
      · exact torusBlockAverageMap_congr fun l hl₁ hl₂ ↦ hread l hl₁ hl₂
      · intro t ht
        have hloop : pathHolonomy (Pi.single · 1) (toUnitaryField (L := L) (N := towerSize L N j) V)
            (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) =
            pathHolonomy (Pi.single · 1)
              (levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField U) (j + 1))
              (torusBlockCenter L (towerSize L N j) c.site)
              (blockLoopWord L c.dir t.2.1 t.2.2) :=
          pathHolonomy_congr fun l hl ↦ by
            obtain ⟨h₁, h₂⟩ := torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord ht hl
            exact hread l h₁ h₂
        rw [hloop]
        exact h j hij hjK c hc₁ hc₂ t ht
  exact key (K - i) i (by omega) le_rfl b (Or.inl (towerIndex_self _))
    (Or.inr (towerIndex_self _))

/-- **The leaf's datum on a retained bond is the unitary averaged field there** (CMP 102b (3),
(6); `mixedData` with its default one-step map, CMP 109 (0.4)): under the loop hypothesis of
`toUnitary_finestAverage_eq_levelFieldN` on the cone of the bond. -/
theorem toUnitary_mixedData_eq_levelFieldN (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LevelField ι n L N K) (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i))
    (h : ∀ j, (i : ℕ) ≤ j → j < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      (towerIndex L N j i c.site = b.1.site ∨
        towerIndex L N j i c.site = b.1.site + Pi.single b.1.dir 1) →
      (towerIndex L N j i (c.site + Pi.single c.dir 1) = b.1.site ∨
        towerIndex L N j i (c.site + Pi.single c.dir 1) = b.1.site + Pi.single b.1.dir 1) →
      ∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1)
          (levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField U) (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < 2 / Fintype.card n) :
    Matrix.specialUnitaryGroup.toUnitary (mixedData Ω U i b) =
      levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField U) i b.1 :=
  toUnitary_finestAverage_eq_levelFieldN U (Nat.le_of_lt_succ i.2) b.1 h

/-- **The whole level**: if every loop of every level `i ≤ j < K` of the `U(n)` tower is within
`2 / n` of `1`, the `SU(n)` averaged field of level `i` is the `U(n)` one. -/
theorem toUnitaryLevelField_finestAverage_eq_levelFieldN (U : LevelField ι n L N K) {i : ℕ}
    (hi : i ≤ K)
    (h : ∀ j, i ≤ j → j < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      ∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1)
          (levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField U) (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < 2 / Fintype.card n) :
    toUnitaryLevelField (m := i) (fun b ↦ finestAverage L N i U b) =
      levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField U) i :=
  funext fun b ↦ toUnitary_finestAverage_eq_levelFieldN U hi b
    fun j hij hj c _ _ t ht ↦ h j hij hj c t ht

/-- **Witness of the hypotheses of `toUnitary_finestAverage_eq_levelFieldN` at a field `U ≠ 1`**,
for every level, every link and every cone: for two distinct colours `a ≠ a'` and a torus of side
`N ≥ 2`, the pure gauge `U = 1^u` with `u = g` at the origin and `1` elsewhere,
`g = exp (i diag (e_a - e_{a'}))` traceless-generated, hence in `SU(n)`, and `g ≠ 1`: `U` is not
`1` (its link `(0, μ)` is `g`), and every loop of the double-contour average on every link of every
level of its `U(n)` tower is `1` (the averaged fields of a pure gauge are pure gauges,
`levelFieldN_gaugeTransform`, and a closed loop of a pure gauge is `1`), so within `2 / n` of
`1`. -/
theorem exists_ne_one_forall_norm_pathHolonomy_levelFieldN_sub_one_lt {a a' : n} (haa : a ≠ a')
    [Nonempty ι] (hN : 2 ≤ N) :
    ∃ U : LevelField ι n L N K, U ≠ 1 ∧ ∀ j, j < K →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι, ∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1)
          (levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField U) (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < 2 / Fintype.card n := by
  obtain ⟨t₀, htr, -, φ, -, hφ⟩ :=
    Matrix.exists_selfAdjoint_trace_eq_zero_map_expUnitary_sub_one haa
  set g : Matrix.specialUnitaryGroup n ℂ := Matrix.specialUnitaryGroup.expTracelessPart t₀
    with hg
  have hg1 : g ≠ 1 := by
    intro h1
    have hu : Matrix.specialUnitaryGroup.toUnitary g =
        selfAdjoint.expUnitary ((1 : ℝ) • t₀) := by
      rw [one_smul, hg, Matrix.specialUnitaryGroup.toUnitary_expTracelessPart_of_trace_eq_zero htr]
    have h0 := hφ 1
    rw [← hu, h1, map_one] at h0
    have hz : φ (((1 : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1) = 0 := by simp
    rw [hz] at h0
    exact (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne' h0.symm
  set u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ :=
    fun x ↦ if x = 0 then g else 1 with hu
  set U : LevelField ι n L N K :=
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 with hU
  obtain ⟨μ⟩ := ‹Nonempty ι›
  have hm : 1 < towerSize L N K := by
    rw [towerSize_eq]
    exact lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) K))
  have he : (Pi.single μ 1 : ι → ZMod (towerSize L N K)) ≠ 0 := by
    intro h0
    have h1 := congrArg ZMod.val (congrFun h0 μ)
    rw [Pi.single_eq_same, Pi.zero_apply, ZMod.val_one_eq_one_mod, ZMod.val_zero,
      Nat.mod_eq_of_lt hm] at h1
    exact one_ne_zero h1
  refine ⟨U, fun h ↦ hg1 ?_, fun j hj c t ht ↦ ?_⟩
  · have h1 := congrFun h ⟨0, μ⟩
    simpa [hU, hu, gaugeTransform_apply, LatticeLink.target_mk, he] using h1
  · have hT : toUnitaryLevelField U = gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘ u) 1 := by
      funext l
      simp [hU, toUnitaryLevelField, gaugeTransform_apply]
    obtain ⟨-, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
    -- a closed loop of a pure gauge is `1`, on every torus
    have key (m : ℕ) (v : (ι → ZMod m) → unitary (Matrix n n ℂ)) (y : ι → ZMod m) :
        pathHolonomy (Pi.single · 1) (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) v 1) y (blockLoopWord L c.dir t.2.1 t.2.2) = 1 := by
      rw [pathHolonomy_gaugeTransform, pathHolonomy_one, pathEnd_blockLoopWord hΓ hΓ', mul_one,
        mul_inv_cancel]
    have hL : levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField U) (j + 1) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (levelGaugeN (Matrix n n ℂ) L N K (Matrix.specialUnitaryGroup.toUnitary ∘ u) (j + 1))
          1 := by
      rw [hT, levelFieldN_gaugeTransform _ _ (show j + 1 ≤ K by omega), levelFieldN_one]
    have hP : pathHolonomy (Pi.single · 1)
        (levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField U) (j + 1))
        (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) = 1 := by
      rw [hL]
      exact key _ _ _
    rw [hP]
    have h0 : ‖((1 : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ = 0 := by simp
    rw [h0]
    have hc : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
    exact div_pos two_pos hc

end LargeField

end LatticeGauge
