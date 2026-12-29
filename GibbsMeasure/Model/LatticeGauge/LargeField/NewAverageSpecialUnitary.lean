/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NormaliserSpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.CovariantStep

/-!
# The new average of (0.4) at special unitary fields near the flat field

T. Bałaban, CMP 109 (1987) 249, (0.4), and CMP 98 (1985) 17, (63), (89); at the flat background
(`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed. The carrier has two
readings of the double-contour average (0.4): on fields of units, `unitBlockAverage` (the local
logarithm of the loops, analytic; the chart of `stepNewAverageUnits`), and on `SU(n)` fields, the
member `torusSpecialUnitaryBlockAverageMap` of `IsBlockAverage` (the traceless part of the
generator of the intrinsic arguments). They agree near the flat field, with a radius independent
of the torus; so the step built from the class for the member (0.4)
(`exists_isStepChart_torusSpecialUnitaryBlockAverageMap`) IS the carrier's step
`stepNewAverageUnits contourFamily L M 1` on `SU(n)` fields near the flat field.

* `exists_coe_unitBlockAverage_expField_eq_torusSpecialUnitaryBlockAverageMap` — the two readings
  of (0.4) agree at `exp (i Z)`, `Z` Hermitian traceless with `‖Z l‖ ≤ s`, on every torus.
* `exists_coe_stepNewAverageUnits_one_expField_eq` — the carrier's (0.4) step at `exp (i Z)` is the
  normalised member `exp (-ν(c₋)) (0.4)(exp (i Z)) c exp (ν(c₊))`.
* `exists_isStepChart_torusSpecialUnitaryBlockAverageMap_eq_stepNewAverageUnits` — **the (0.4)
  witness identification**: the step of the class theorem at the member (0.4) agrees with
  `stepNewAverageUnits contourFamily L M 1` at `exp (i Z)` on a ball uniform over the tori.
-/

@[expose] public section

open Complex Metric Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section SpecialUnitary

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}

/-- **The two readings of (0.4) agree near the flat field** (CMP 109 (0.4); at the flat background
(`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed): there is `s > 0`,
depending on `d`, `L` and `n` only, such that on every torus, for `Z` Hermitian traceless with
`‖Z l‖ ≤ s` at every link, the block average of `exp (i Z)` in the units (`unitBlockAverage`, local
logarithms of the loops) is the member `torusSpecialUnitaryBlockAverageMap` of `IsBlockAverage` at
`exp (i Z)` (traceless part of the generator of the arguments of the loops): every loop has at most
`2 (d + 1) L` links, so it is near `1`, where the local logarithm is `i` times the argument and is
traceless, so the generator is traceless. -/
theorem exists_coe_unitBlockAverage_expField_eq_torusSpecialUnitaryBlockAverageMap :
    ∃ s > 0, ∀ (M : ℕ) (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
      (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)), (∀ l, ‖Z l‖ ≤ s) →
      ∀ c : LatticeLink (ι → ZMod M) ι,
        ((unitBlockAverage (Pi.single · 1) L (expField Z) (torusBlockCenter L M c.site) c.dir :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
          ((torusSpecialUnitaryBlockAverageMap L M (specialUnitaryField Z hZ htr) c :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) := by
  obtain ⟨ρ₀, hρ₀, -, hr⟩ := exists_ball_localLog_unitary (Matrix n n ℂ)
  obtain ⟨δ, hδ, hlog⟩ := Matrix.exists_localLog_star_eq_neg_of_mem_specialUnitaryGroup (n := n)
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 2 * (Fintype.card ι + 1) * L := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min ρ₀ δ := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact lt_min hρ₀ hδ
  have hερ : ε ≤ ρ₀ := by rw [hε]; exact min_le_left _ _
  have hεδ : ε ≤ δ := by rw [hε]; exact min_le_right _ _
  have hl0 : 0 < Real.log (1 + ε / 2) := Real.log_pos (by linarith)
  have hs0 : 0 < Real.log (1 + ε / 2) / (k + 1) := div_pos hl0 (by linarith)
  refine ⟨Real.log (1 + ε / 2) / (k + 1), hs0, fun M Z hZ htr hZs c ↦ ?_⟩
  have hloop : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (unitaryField Z hZ)
      (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < ε := by
    intro t ht
    rw [coe_pathHolonomy_unitaryField]
    refine (norm_pathHolonomy_expField_sub_one_le (Pi.single · 1) Z _ _ hZs).trans_lt ?_
    have hlen : ((blockLoopWord L c.dir t.2.1 t.2.2).length : ℝ) ≤ k := by
      rw [hk]
      exact_mod_cast length_blockLoopWord_le_of_mem ht c.dir
    have h1 : ((blockLoopWord L c.dir t.2.1 t.2.2).length : ℝ) *
        (Real.log (1 + ε / 2) / (k + 1)) ≤ Real.log (1 + ε / 2) :=
      (mul_le_mul_of_nonneg_right hlen hs0.le).trans (mul_div_add_one_lt_self hk0 hl0).le
    have h2 := Real.exp_le_exp.2 h1
    rw [Real.exp_log (by linarith)] at h2
    linarith
  have harg : ∀ t ∈ loopIndex L, ((Unitary.argSelfAdjoint (pathHolonomy (Pi.single · 1)
      (unitaryField Z hZ) (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2)) :
        selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ).trace = 0 := by
    intro t ht
    have h1 := hloop t ht
    have hSU : ((pathHolonomy (Pi.single · 1) (unitaryField Z hZ) (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) ∈
          Matrix.specialUnitaryGroup n ℂ := by
      rw [coe_pathHolonomy_unitaryField]
      exact coe_pathHolonomy_expField_mem_specialUnitaryGroup _ hZ htr _ _
    obtain ⟨-, h2, -⟩ := hlog _ hSU (h1.trans_le hεδ)
    rw [hr _ (h1.trans_le hερ), Matrix.trace_smul, smul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left Complex.I_ne_zero
  have htoU : toUnitaryField (specialUnitaryField Z hZ htr) = unitaryField Z hZ :=
    funext fun l ↦ toUnitary_specialUnitaryField Z hZ htr l
  have hgen : ((torusSpecialUnitaryBlockGenerator L M (specialUnitaryField Z hZ htr) c :
      selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ).trace = 0 := by
    rw [coe_torusSpecialUnitaryBlockGenerator, blockAverageGenerator_eq_sum, htoU]
    change Matrix.traceLinearMap n ℂ ℂ _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [LinearMap.map_smul_of_tower]
    change loopWeight L t • ((Unitary.argSelfAdjoint _ : selfAdjoint (Matrix n n ℂ)) :
      Matrix n n ℂ).trace = 0
    rw [harg t ht, smul_zero]
  have hmap := congrArg (fun u : unitary (Matrix n n ℂ) ↦ (u : Matrix n n ℂ))
    (toUnitary_torusSpecialUnitaryBlockAverageMap_of_trace_eq_zero
      (specialUnitaryField Z hZ htr) c hgen)
  simp only [Matrix.specialUnitaryGroup.coe_toUnitary] at hmap
  have hU := coe_unitBlockAverage_toUnits (Pi.single · 1) hr L (unitaryField Z hZ)
    (torusBlockCenter L M c.site) c.dir fun t ht ↦ (hloop t ht).trans_le hερ
  rw [toUnits_comp_unitaryField] at hU
  rw [hU]
  refine Eq.trans ?_ hmap.symm
  rw [htoU]
  rfl

/-- **The carrier's (0.4) step at a special unitary field near the flat field is the normalised
member** (CMP 98 (63), (89) with the (0.4) member; at the flat background (`U₀ = 1`), the §F use of
CMP 102b; the regular-background form is owed): with `s` as in
`exists_coe_unitBlockAverage_expField_eq_torusSpecialUnitaryBlockAverageMap`,
`stepNewAverageUnits contourFamily L M 1 (exp (i Z)) c =
exp (-ν(c₋)) (0.4)(exp (i Z)) c exp (ν(c₊))`. -/
theorem exists_coe_stepNewAverageUnits_one_expField_eq :
    ∃ s > 0, ∀ (M : ℕ) (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
      (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)), (∀ l, ‖Z l‖ ≤ s) →
      ∀ c : LatticeLink (ι → ZMod M) ι,
        ((stepNewAverageUnits contourFamily L M 1 (expField Z) c : (Matrix n n ℂ)ˣ) :
          Matrix n n ℂ) =
          NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
              (expField Z) (torusBlockCenter L M c.site)) *
            ((torusSpecialUnitaryBlockAverageMap L M (specialUnitaryField Z hZ htr) c :
              Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
            NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
              (expField Z) (torusBlockCenter L M (c.target (Pi.single · 1)))) := by
  obtain ⟨s, hs, H⟩ :=
    exists_coe_unitBlockAverage_expField_eq_torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n)
      (L := L)
  refine ⟨s, hs, fun M Z hZ htr hZs c ↦ ?_⟩
  simp only [stepNewAverageUnits, Units.val_mul, coe_expUnit, H M Z hZ htr hZs c]

/-- **The (0.4) witness identification** (at the flat background (`U₀ = 1`), the §F use of
CMP 102b; the regular-background form is owed): the step of the class theorem at the member (0.4)
(`exists_isStepChart_torusSpecialUnitaryBlockAverageMap`, `M₀ = 1`) can be taken to agree with the
carrier's (0.4) step `stepNewAverageUnits contourFamily L M 1` at every `SU(n)` field `exp (i Z)`
with `Z` Hermitian traceless and `‖Z‖ < ρ`, `ρ` independent of the torus. -/
theorem exists_isStepChart_torusSpecialUnitaryBlockAverageMap_eq_stepNewAverageUnits [NeZero L] :
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (r B : ℝ),
      IsStepChart L 1 S r B ∧ ∃ ρ > 0, ∀ (M : ℕ) [NeZero M], 1 ≤ M →
        ∀ Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ, fieldStar Z = Z →
          Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι) → ‖Z‖ < ρ →
          S M (expField Z) = stepNewAverageUnits contourFamily L M 1 (expField Z) := by
  obtain ⟨S, r, B, hS, ρ, hρ, hag⟩ :=
    exists_isStepChart_torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n) (L := L)
  obtain ⟨s, hs, H⟩ := exists_coe_stepNewAverageUnits_one_expField_eq (ι := ι) (n := n) (L := L)
  refine ⟨S, r, B, hS, min ρ s, lt_min hρ hs, fun M _ hM Z hZ htr hZn ↦
    funext fun c ↦ Units.ext ?_⟩
  rw [hag M hM Z hZ htr (hZn.trans_le (min_le_left _ _)) c,
    H M Z hZ htr (fun l ↦ (norm_le_pi_norm Z l).trans (hZn.le.trans (min_le_right _ _))) c]

end SpecialUnitary

end LatticeGauge
