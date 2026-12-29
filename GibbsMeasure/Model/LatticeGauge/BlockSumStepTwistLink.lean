/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumStepTwist
public import GibbsMeasure.Model.LatticeGauge.BlockSumCompareLocal
public import GibbsMeasure.Model.LatticeGauge.CoarsePlaquette
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLog
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplex

/-!
# CMP 99b (3.79) at two backgrounds: the averaged link and the coarse gauge direction

Said first: these are INGREDIENTS of CMP 99b (1985), (3.79) (extract B.md:319–327), not (3.79):
in the carrier's one-step block-sum average `Q^B(V) = q(V) - D(V̄) Λ(V)` (`stepBlockSumAverage`, a
READING of the print's `Q(V)` over the block average (0.4) of CMP 109), the averaged link `V̄` and
the coarse gauge direction `D(V̄) Λ(V)` are compared at two backgrounds whose loops of the
double-contour average of the coarse link `c` are within `r` of `1`. The bounds are LINEAR in the
move `β` of the links of the two blocks of `c`; the constants depend on `d`, `L` and the colour
algebra (a READING of "depends only on `d` and `L`", B.md:327) and are chosen before the torus, the
backgrounds, `c`, `β` and the fields. On Hermitian fields. The print obtains (3.79) from the
analyticity of `Q(exp (i B) V)` in `B` and a Cauchy estimate; here the Cauchy estimate enters only
through the local logarithm (`norm_localLog_sub_localLog_le`, a Cauchy estimate on a ball about
`1`), and the exponential is `1`-Lipschitz (`selfAdjoint.lipschitzWith_expUnitary`).

* `exists_norm_argSelfAdjoint_sub_le`: the argument is Lipschitz on the unitaries near `1`;
* `exists_norm_torusBlockAverageMap_sub_le`: `‖V̄₁(c) - V̄₀(c)‖ ≤ C β`;
* `exists_norm_gaugeDirection_stepContourPotential_sub_le`:
  `‖(D(V̄₁) Λ(V₁) Y - D(V̄₀) Λ(V₀) Y)(c)‖ ≤ C β η` for `‖Y‖ ≤ η`.

Not here: the root part `q(V)` (the derivative of the coordinate of `c`) at two backgrounds.
-/

@[expose] public section

open Finset Complex
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

variable (A) in
/-- Said first: a fact of the unitaries of a C⋆-algebra, with constants of the algebra.

**The argument is Lipschitz near `1`**: there are `r > 0` and `C ≥ 0` such that
`‖arg u - arg v‖ ≤ C ‖u - v‖` for the unitaries `u`, `v` within `r` of `1` (through the local
logarithm, holomorphic on a ball about `1`, and its Cauchy estimate). -/
theorem exists_norm_argSelfAdjoint_sub_le : ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
    ∀ u v : unitary A, ‖(u : A) - 1‖ ≤ r → ‖(v : A) - 1‖ ≤ r →
      ‖(Unitary.argSelfAdjoint u : A) - Unitary.argSelfAdjoint v‖ ≤ C * ‖(u : A) - v‖ := by
  obtain ⟨ρ, hρ, han, hlog⟩ := NormedSpace.exists_ball_localLog A
  obtain ⟨ρ₂, hρ₂, -, harg⟩ := exists_ball_localLog_unitary A
  refine ⟨min (ρ / 2) (ρ₂ / 2), 4 / ρ, lt_min (by positivity) (by positivity), by positivity,
    fun u v hu hv ↦ ?_⟩
  have hu1 : ‖(u : A) - 1‖ ≤ ρ / 2 := hu.trans (min_le_left _ _)
  have hv1 : ‖(v : A) - 1‖ ≤ ρ / 2 := hv.trans (min_le_left _ _)
  have hu2 : ‖(u : A) - 1‖ < ρ₂ := hu.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ₂))
  have hv2 : ‖(v : A) - 1‖ < ρ₂ := hv.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ₂))
  have h := norm_localLog_sub_localLog_le hρ han (fun a ha ↦ (hlog a ha).2) hu1 hv1
  rw [harg u hu2, harg v hv2, ← smul_sub, norm_smul, Complex.norm_I, one_mul] at h
  exact h

variable [Fintype ι] [LinearOrder ι]

/-- Said first: about the carrier's averaged link `torusBlockAverageMap` (the block average (0.4)
of CMP 109, a READING of the print's average over CMP 98 (42)), at two backgrounds whose loops of
`c` are within `r` of `1`; constants of `d`, `L` and the colour algebra, chosen before the torus;
an INGREDIENT of CMP 99b (3.79), not (3.79).

**The averaged link moves linearly with the background**: there are `r > 0` and `C ≥ 0` such that
on every torus `(ℤ/LM)^ι`, if the loops of the double-contour average of `c` are within `r` of `1`
at `V₀` and at `V₁`, and the links with both ends in the two blocks of `c` move by at most `β`,
then `‖V̄₁(c) - V̄₀(c)‖ ≤ C β`. -/
theorem exists_norm_torusBlockAverageMap_sub_le (L : ℕ) [NeZero L] :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M]
      (V₀ V₁ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
      {β : ℝ}, 0 ≤ β →
      (∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤ r) →
      (∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) V₁ (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤ r) →
      (∀ l : LatticeLink (ι → ZMod (L * M)) ι,
        torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ‖((V₁ l : unitary A) : A) - V₀ l‖ ≤ β) →
      ‖((torusBlockAverageMap L M V₁ c : unitary A) : A) - torusBlockAverageMap L M V₀ c‖ ≤
        C * β := by
  have hL : 0 < L := NeZero.pos L
  obtain ⟨r, Ca, hr, hCa, harg⟩ := exists_norm_argSelfAdjoint_sub_le A
  set m : ℝ := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  refine ⟨r, Ca * m + L, hr, by positivity, fun M _ V₀ V₁ c β hβ h₀ h₁ hR ↦ ?_⟩
  set y := torusBlockCenter L M c.site with hy
  -- the generators of the two averages
  have hgen : ‖blockAverageGenerator (Pi.single · 1) L V₁ y c.dir -
      blockAverageGenerator (Pi.single · 1) L V₀ y c.dir‖ ≤ Ca * m * β := by
    rw [blockAverageGenerator_eq_sum, blockAverageGenerator_eq_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ t ∈ loopIndex (ι := ι) L,
        ‖loopWeight L t • (Unitary.argSelfAdjoint (pathHolonomy (Pi.single · 1) V₁ y
            (blockLoopWord L c.dir t.2.1 t.2.2)) : A) -
          loopWeight L t • (Unitary.argSelfAdjoint (pathHolonomy (Pi.single · 1) V₀ y
            (blockLoopWord L c.dir t.2.1 t.2.2)) : A)‖ ≤ loopWeight L t * (Ca * m * β) := by
      intro t ht
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (loopWeight_pos hL t)]
      refine mul_le_mul_of_nonneg_left ?_ (loopWeight_pos hL t).le
      refine (harg _ _ (h₁ t ht) (h₀ t ht)).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hCa
      refine (norm_coe_pathHolonomy_sub_le_of_pathLinks (Pi.single · 1) fun l hl ↦
        hR l (torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord ht hl).1
          (torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord ht hl).2).trans ?_
      obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
      have h₁' := length_le_of_mem_contourFamily hn hΓ
      have h₂' := length_le_of_mem_contourFamily hn hΓ'
      have hlen : ((blockLoopWord L c.dir t.2.1 t.2.2).length : ℝ) ≤ m := by
        rw [length_blockLoopWord, hm]
        exact_mod_cast (by nlinarith :
          t.2.1.length + L + t.2.2.length + L ≤ 2 * (Fintype.card ι + 1) * L)
      exact mul_le_mul_of_nonneg_right hlen hβ
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [← Finset.sum_mul, sum_loopWeight hL, one_mul]
  -- the straight transports
  have hP : ‖((pathHolonomy (Pi.single · 1) V₁ y (List.replicate L (c.dir, true)) : unitary A) :
      A) - pathHolonomy (Pi.single · 1) V₀ y (List.replicate L (c.dir, true))‖ ≤ L * β := by
    have h := norm_coe_pathHolonomy_sub_le_of_pathLinks (Pi.single · 1) (V₀ := V₀) (V₁ := V₁)
      (β := β) (x := y) (w := List.replicate L (c.dir, true)) fun l hl ↦
        hR l (torusBlockIndex_mem_of_mem_pathLinks_replicate c.site c.dir hl).1
          (torusBlockIndex_mem_of_mem_pathLinks_replicate c.site c.dir hl).2
    rwa [List.length_replicate] at h
  -- the exponentials
  have hE : ‖((selfAdjoint.expUnitary ⟨_, blockAverageGenerator_mem_selfAdjoint
        (Pi.single · 1) L V₁ y c.dir⟩ : unitary A) : A) -
      (selfAdjoint.expUnitary ⟨_, blockAverageGenerator_mem_selfAdjoint
        (Pi.single · 1) L V₀ y c.dir⟩ : unitary A)‖ ≤ Ca * m * β := by
    have h := selfAdjoint.lipschitzWith_expUnitary.dist_le_mul
      (⟨_, blockAverageGenerator_mem_selfAdjoint (Pi.single · 1) L V₁ y c.dir⟩ : selfAdjoint A)
      ⟨_, blockAverageGenerator_mem_selfAdjoint (Pi.single · 1) L V₀ y c.dir⟩
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm,
      dist_eq_norm] at h
    exact h.trans hgen
  have hsplit := CStarRing.norm_coe_unitary_mul_sub_mul_le
    (selfAdjoint.expUnitary ⟨_, blockAverageGenerator_mem_selfAdjoint
      (Pi.single · 1) L V₁ y c.dir⟩)
    (selfAdjoint.expUnitary ⟨_, blockAverageGenerator_mem_selfAdjoint
      (Pi.single · 1) L V₀ y c.dir⟩)
    (pathHolonomy (Pi.single · 1) V₁ y (List.replicate L (c.dir, true)))
    (pathHolonomy (Pi.single · 1) V₀ y (List.replicate L (c.dir, true)))
  calc ‖((torusBlockAverageMap L M V₁ c : unitary A) : A) - torusBlockAverageMap L M V₀ c‖
      ≤ Ca * m * β + L * β := hsplit.trans (add_le_add hE hP)
    _ = (Ca * m + L) * β := by ring

/-- Said first: about the coarse gauge direction `D(V̄) Λ(V)` of the carrier's one-step block-sum
average (`stepBlockSumAverage`, a READING of the print's `Q(V)` over the block average (0.4) of
CMP 109; `Λ` the contour potential of CMP 98 (111)–(112)), at two backgrounds whose loops of `c`
are within `r` of `1`, on Hermitian fields; constants of `d`, `L` and the colour algebra, chosen
before the torus; the part of CMP 99b (3.79) (extract B.md:319–327) carried by `D(V̄) Λ(V)`, NOT
(3.79) (the root part `q(V)` is not compared here).

**The coarse gauge direction of the contour potential moves linearly with the background**: there
are `r > 0` and `C ≥ 0` such that on every torus `(ℤ/LM)^ι`, if the loops of the double-contour
average of `c` are within `r` of `1` at `V₀` and at `V₁`, and the links with both ends in the two
blocks of `c` move by at most `β`, then for `‖Y‖ ≤ η`,
`‖(D(V̄₁) Λ(V₁) Y)(c) - (D(V̄₀) Λ(V₀) Y)(c)‖ ≤ C β η`. -/
theorem exists_norm_gaugeDirection_stepContourPotential_sub_le (L : ℕ) [NeZero L] :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M]
      (V₀ V₁ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
      {β η : ℝ} (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A), 0 ≤ β → 0 ≤ η →
      (∀ l, ‖Y l‖ ≤ η) →
      (∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤ r) →
      (∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) V₁ (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤ r) →
      (∀ l : LatticeLink (ι → ZMod (L * M)) ι,
        torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ‖((V₁ l : unitary A) : A) - V₀ l‖ ≤ β) →
      ‖(gaugeDirection (Pi.single · 1) (torusBlockAverageMap L M V₁)
            (stepContourPotential contourFamily L M V₁ Y) c : A) -
          (gaugeDirection (Pi.single · 1) (torusBlockAverageMap L M V₀)
            (stepContourPotential contourFamily L M V₀ Y) c : A)‖ ≤ C * β * η := by
  obtain ⟨r, Cb, hr, hCb, hbar⟩ := exists_norm_torusBlockAverageMap_sub_le (ι := ι) (A := A) L
  set dL : ℝ := ((Fintype.card ι * L : ℕ) : ℝ) with hdL
  have hdL0 : 0 ≤ dL := Nat.cast_nonneg _
  refine ⟨r, 2 * (dL * (dL + 1)) + 2 * Cb * dL, hr, by positivity,
    fun M _ V₀ V₁ c β η Y hβ hη hY h₀ h₁ hR ↦ ?_⟩
  -- the contour links of the two blocks lie in the two blocks
  have hax (z : ι → ZMod M) (hz : z ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _)) :
      ∀ n ∈ blockOffsets L, ∀ Γ ∈ contourFamily n,
        ∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L M z) Γ,
          ‖((V₁ l : unitary A) : A) - V₀ l‖ ≤ β := by
    intro n hn Γ hΓ l hl
    obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 hΓ
    obtain ⟨h1, h2⟩ := torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hn) hl
    exact hR l (h1 ▸ hz) (h2 ▸ hz)
  have hΛ₀ := norm_stepContourPotential_sub_le_of_pathLinks isContourChoice_contourFamily
    (V₀ := V₀) (V₁ := V₁) hβ hη hY c.site (hax c.site (by simp))
  have hΛ₁ := norm_stepContourPotential_sub_le_of_pathLinks isContourChoice_contourFamily
    (V₀ := V₀) (V₁ := V₁) hβ hη hY (c.site + Pi.single c.dir 1) (hax _ (by simp))
  rw [← hdL] at hΛ₀ hΛ₁
  have hlam : ‖(stepContourPotential contourFamily L M V₀ Y (c.site + Pi.single c.dir 1) : A)‖ ≤
      dL * η := by
    refine norm_contourAverage_le isContourChoice_contourFamily fun n hn Γ hΓ ↦
      (norm_pathHolonomyDeriv_le _ _ Y hY _ Γ).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hη
    rw [hdL]
    exact_mod_cast length_le_of_mem_contourFamily hn hΓ
  have hW := hbar M V₀ V₁ c hβ h₀ h₁ hR
  -- the decomposition
  set W₁ := torusBlockAverageMap L M V₁ c
  set W₀ := torusBlockAverageMap L M V₀ c
  set a₀ := (stepContourPotential contourFamily L M V₁ Y c.site : A)
  set b₀ := (stepContourPotential contourFamily L M V₀ Y c.site : A)
  set a₁ := (stepContourPotential contourFamily L M V₁ Y (c.site + Pi.single c.dir 1) : A)
  set b₁ := (stepContourPotential contourFamily L M V₀ Y (c.site + Pi.single c.dir 1) : A)
  have hexp : (gaugeDirection (Pi.single · 1) (torusBlockAverageMap L M V₁)
        (stepContourPotential contourFamily L M V₁ Y) c : A) -
      (gaugeDirection (Pi.single · 1) (torusBlockAverageMap L M V₀)
        (stepContourPotential contourFamily L M V₀ Y) c : A) =
      (a₀ - b₀) - (unitaryConj W₁ (a₁ - b₁) + (unitaryConj W₁ b₁ - unitaryConj W₀ b₁)) := by
    rw [coe_gaugeDirection_apply, coe_gaugeDirection_apply, map_sub, unitaryConj_apply,
      unitaryConj_apply, unitaryConj_apply]
    change a₀ - (W₁ : A) * a₁ * star (W₁ : A) - (b₀ - (W₀ : A) * b₁ * star (W₀ : A)) = _
    noncomm_ring
  rw [hexp]
  have hc := norm_unitaryConj_sub_unitaryConj_le W₁ W₀ b₁
  calc ‖(a₀ - b₀) - (unitaryConj W₁ (a₁ - b₁) + (unitaryConj W₁ b₁ - unitaryConj W₀ b₁))‖
      ≤ ‖a₀ - b₀‖ + (‖a₁ - b₁‖ + 2 * ‖(W₁ : A) - W₀‖ * ‖b₁‖) := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        refine (norm_add_le _ _).trans (add_le_add (norm_unitaryConj_apply _ _).le hc)
    _ ≤ dL * (dL + 1) * β * η + (dL * (dL + 1) * β * η + 2 * (Cb * β) * (dL * η)) := by
        gcongr
    _ = (2 * (dL * (dL + 1)) + 2 * Cb * dL) * β * η := by ring

end LatticeGauge
