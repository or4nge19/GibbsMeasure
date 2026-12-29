/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumStep
public import GibbsMeasure.Model.LatticeGauge.BlockSumStepDomination
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowGauge

/-!
# CMP 98 (139) in the frame of one coarse link, from the plaquettes near its block

Said first: the objects are the carrier's one-step block-sum averages
`stepBlockSumAverage contourFamily` over the block average (0.4) of T. Bałaban, CMP 109 (1987), with
the contour family (a READING of the one-step `Q(V₀)` of CMP 98 (1985), 17, (124), which is over
(42)), on HERMITIAN fields; `stepBlockSumConst` and `stepMajorantConst` depend on the colour algebra
("`C₁'` depends on `d` and `L`", extract D.md:269, is PART); the set `R(c)` of the links with both
end points in the two blocks of `c` is the carrier's reading of the bonds of `B(c-) ∪ B(c+)` of
(140). The print states (139) (extract D.md:263) under the plaquette bound of (109) (extract D.md:9,
the plaquettes `p ⊂ Ω'`, with `α₀ ≤ c₃` of Proposition 3, D.md:141); here it is assumed only on the
plaquettes within `2 (d + 1) L + 1` of the centre of the block of `c` (the locality remark after
(53), extract B.md:141, at one step).

The remainder is measured against the TRANSPORTED main term `Q_{V₀} B = Ad(u(y)⁻¹) Q^B(1)
(Ad(u⁻¹) B)` of (125), `u` the axial frame from the centre `y` of the block of `c`, as in
`norm_stepBlockSumAverage_sub_baseFrame_le`, whose hypothesis is the plaquette bound on the whole
torus: the remainder reads plaquettes only, not the links of a gauge. In the frame the links
within `R = 2 (d + 1) L` of `y` are within `R δ` of `1` (`norm_baseAxial_sub_one_le_of_le`); the
coordinates of `c` at the field and in the frame are analytic from the loops of `c` alone
(`norm_pathHolonomy_blockLoopWord_sub_one_le_of_near`, `analyticAt_stepCoord_apply_of_loop`); the
covariance at the one coarse link `c` is `coe_stepBlockSumAverage_gaugeTransform_apply`; the
remainder in the frame is `norm_stepBlockSumAverage_sub_one_le_sum_of_pair_of_loop`.

* `norm_stepBlockSumAverage_sub_baseFrame_le_of_near`: the remainder `Q''(V₀)` of (124), (139);
* `norm_stepBlockSumAverage_le_of_near`: the two inequalities of (139) together;
* `norm_inv_smul_stepBlockSumAverage_le_of_near`: (139) in Bałaban's normalisation,
  `|Q(V₀) B| ≤ Q |B| + C δ Q'' |B|`, `C = stepMajorantConst`: the one-step premise of
  `norm_towerBlockSumAverageNormalized_le_of_step_of_cone` from the plaquettes near one link.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Step

variable {L M : ℕ} [NeZero L] [NeZero M]

/-- Said first: about the carrier's one-step block-sum average (a READING of `Q(V₀)` of CMP 98
(124) over (42)), on Hermitian fields; `stepBlockSumConst` depends on the colour algebra; the
remainder in the support-sum form over `R(c)`. STRONGER in the hypothesis than
`norm_stepBlockSumAverage_sub_baseFrame_le`: the plaquettes within `2 (d + 1) L + 1` of the
centre of the block of `c` only (the locality remark after CMP 98 (53), extract B.md:141).

**CMP 98 (139), the remainder `Q''(V₀)`, from the plaquettes near the block** (extract D.md:263,
with (140), D.md:269): on the torus `(ℤ/LM)^ι`, `L M ≥ 2 (R + 1)`, `R = 2 (d + 1) L`, if the
plaquettes of `V` within `R + 1` of the centre `y` of the block of the coarse link `c` are within
`δ < stepCompareRadius` of `1`, then, `u` the axial frame of `V` from `y`,
`‖Q^B(V) B (c) - Ad(u(y)⁻¹) Q^B(1) (Ad(u⁻¹) B) (c)‖ ≤ C_B (1 + R) δ ∑_{R(c)} ‖B‖`. -/
theorem norm_stepBlockSumAverage_sub_baseFrame_le_of_near
    (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * M)
    {V : LatticeLink (ι → ZMod (L * M)) ι → unitary A} {δ : ℝ} (hδ : 0 ≤ δ)
    (hδρ : δ < stepCompareRadius ι A L) (c : LatticeLink (ι → ZMod M) ι)
    (hV : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      torusDist p.site (torusBlockCenter L M c.site) ≤ 2 * (Fintype.card ι + 1) * L + 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ δ)
    (B : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) :
    ‖(stepBlockSumAverage contourFamily V B c : A) -
        unitaryConj (baseFrame V (torusBlockCenter L M c.site) (torusBlockCenter L M c.site))⁻¹
          (stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
            (frameConjInv (fun x ↦ (baseFrame V (torusBlockCenter L M c.site) x)⁻¹) B) c)‖ ≤
      stepBlockSumConst ι A L * (1 + ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) * δ *
        blockPairSum (torusBlockIndex L M) (fun l ↦ ‖B l‖) c := by
  set y := torusBlockCenter L M c.site with hy
  set u := baseFrame V y with hu
  set V' := baseAxial V y with hV'
  set Y' := frameConjInv (fun x ↦ (u x)⁻¹) B with hY'
  -- the plaquettes of the axial gauge near the centre
  have hV'p : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      torusDist p.site y ≤ 2 * (Fintype.card ι + 1) * L + 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) V' p : unitary A) : A) - 1‖ ≤ δ := fun p hp ↦ by
    rw [hV', baseAxial, norm_plaquetteHolonomy_gaugeTransform_sub_one]
    exact hV p hp
  -- the links of the axial gauge near the centre
  have hV'l : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      torusDist l.site y ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) →
      ‖((V' l : unitary A) : A) - 1‖ ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * δ :=
    fun l hl ↦ norm_baseAxial_sub_one_le_of_le hδ y hRM
      (fun p hp ↦ hV p (by exact_mod_cast hp)) l hl
  -- the loops of `c`, at the field and in the axial gauge
  have hloop := fun t (ht : t ∈ loopIndex L) ↦
    norm_pathHolonomy_blockLoopWord_sub_one_le_of_near hδ y hRM hV c.dir ht
  have hloop' := fun t (ht : t ∈ loopIndex L) ↦
    norm_pathHolonomy_blockLoopWord_sub_one_le_of_near hδ y hRM hV'p c.dir ht
  have hdV := (analyticAt_stepCoord_apply_of_loop V c hδ hδρ hloop).differentiableAt
  have hdV' := (analyticAt_stepCoord_apply_of_loop V' c hδ hδρ hloop').differentiableAt
  -- the covariance at the coarse link `c`
  have hYY : frameConjInv u Y' = B := by
    funext l
    refine Subtype.ext ?_
    rw [coe_frameConjInv_apply, hY', coe_frameConjInv_apply, inv_inv]
    simp only [← Unitary.star_eq_inv, Unitary.coe_star, star_star, ← mul_assoc,
      Unitary.star_mul_self_of_mem (u l.site).2, one_mul]
    rw [mul_assoc, Unitary.star_mul_self_of_mem (u l.site).2, mul_one]
  have hcov := coe_stepBlockSumAverage_gaugeTransform_apply contourFamily u (V := V) (V' := V')
    rfl hdV hdV' Y'
  rw [hYY] at hcov
  have hB : (stepBlockSumAverage contourFamily V B c : A) =
      unitaryConj (u y)⁻¹ (stepBlockSumAverage contourFamily V' Y' c) := by
    rw [hcov, unitaryConj_inv_unitaryConj]
  -- the remainder in the axial gauge, on the two blocks
  have hε : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      ‖((V' l : unitary A) : A) - 1‖ ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * δ :=
    fun l h1 _ ↦ hV'l l ((torusDist_torusBlockCenter_le_of_mem_pair h1).trans (by
      exact_mod_cast (show (Fintype.card ι + 1) * L ≤ 2 * (Fintype.card ι + 1) * L by
        nlinarith)))
  have hrem : ‖(stepBlockSumAverage contourFamily V' Y' c : A) -
      (stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
        Y' c : A)‖ ≤ stepBlockSumConst ι A L * (δ + ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * δ) *
      blockPairSum (torusBlockIndex L M) (fun l ↦ ‖Y' l‖) c :=
    norm_stepBlockSumAverage_sub_one_le_sum_of_pair_of_loop hδ hδρ c hloop' hε Y'
  have hY'n : (fun l ↦ ‖Y' l‖) = fun l ↦ ‖B l‖ := funext fun l ↦ by
    change ‖(Y' l : A)‖ = ‖(B l : A)‖
    rw [hY', coe_frameConjInv_apply, ← unitaryConj_apply, norm_unitaryConj_apply]
  rw [hY'n] at hrem
  rw [hB, ← map_sub, norm_unitaryConj_apply]
  refine hrem.trans (le_of_eq ?_)
  ring

/-- Said first: as `norm_stepBlockSumAverage_sub_baseFrame_le_of_near` (a READING of `Q(V₀)` of
CMP 98 (124) over (42); Hermitian fields; `stepBlockSumConst` of the colour algebra). STRONGER in
the hypothesis than `norm_stepBlockSumAverage_le`: the plaquettes near the block of `c` only.

**CMP 98 (139), the two inequalities together, from the plaquettes near the block** (extract
D.md:263): under the hypotheses of `norm_stepBlockSumAverage_sub_baseFrame_le_of_near`,
`‖Q^B(V) B (c)‖ ≤ torusLineAverage ‖B‖ (c) + C_B (1 + R) δ ∑_{R(c)} ‖B‖`: the main term
`|Q_{V₀} A| ≤ Q |A|` is the flat average of the transported field, whose norms are those of `B`. -/
theorem norm_stepBlockSumAverage_le_of_near
    (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * M)
    {V : LatticeLink (ι → ZMod (L * M)) ι → unitary A} {δ : ℝ} (hδ : 0 ≤ δ)
    (hδρ : δ < stepCompareRadius ι A L) (c : LatticeLink (ι → ZMod M) ι)
    (hV : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      torusDist p.site (torusBlockCenter L M c.site) ≤ 2 * (Fintype.card ι + 1) * L + 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ δ)
    (B : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) :
    ‖(stepBlockSumAverage contourFamily V B c : A)‖ ≤
      Abelian.torusLineAverage L M (fun l ↦ ‖B l‖) c +
        stepBlockSumConst ι A L * (1 + ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) * δ *
          blockPairSum (torusBlockIndex L M) (fun l ↦ ‖B l‖) c := by
  set y := torusBlockCenter L M c.site
  set u := baseFrame V y
  set Y' := frameConjInv (fun x ↦ (u x)⁻¹) B with hY'
  have hY'n : (fun l ↦ ‖Y' l‖) = fun l ↦ ‖B l‖ := funext fun l ↦ by
    change ‖(Y' l : A)‖ = ‖(B l : A)‖
    rw [hY', coe_frameConjInv_apply, ← unitaryConj_apply, norm_unitaryConj_apply]
  have hmain := norm_stepBlockSumAverage_one_le Y' c
  rw [hY'n] at hmain
  refine (norm_le_insert' _ (unitaryConj (u y)⁻¹ (stepBlockSumAverage contourFamily
    (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) Y' c))).trans (add_le_add ?_
      (norm_stepBlockSumAverage_sub_baseFrame_le_of_near hRM hδ hδρ c hV B))
  rw [norm_unitaryConj_apply]
  exact hmain

/-- Said first: as `norm_stepBlockSumAverage_sub_baseFrame_le_of_near` (a READING of `Q(V₀)` of
CMP 98 (124) over (42); Hermitian fields); `stepMajorantConst` depends on `d`, `L` and the colour
algebra (Bałaban's `C₁' L²`). STRONGER in the hypothesis than
`norm_inv_smul_stepBlockSumAverage_le`: the plaquettes near the block of `c` only.

**CMP 98 (139) in Bałaban's normalisation, from the plaquettes near the block** (T. Bałaban,
CMP 98 (1985), 17, (139)–(140), extract D.md:263, :269): under the hypotheses of
`norm_stepBlockSumAverage_sub_baseFrame_le_of_near`, the one-step operator `Q(V₀) = L⁻¹ Q^B(V₀)`
satisfies `|Q(V₀) B| ≤ Q |B| + C δ Q'' |B|` on the coarse link `c`, `Q = L⁻¹ torusLineAverage`,
`(Q'' |B|)_c = L^{-d} ∑_{R(c)} |B|`, `C = stepMajorantConst`. -/
theorem norm_inv_smul_stepBlockSumAverage_le_of_near
    (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * M)
    {V : LatticeLink (ι → ZMod (L * M)) ι → unitary A} {δ : ℝ} (hδ : 0 ≤ δ)
    (hδρ : δ < stepCompareRadius ι A L) (c : LatticeLink (ι → ZMod M) ι)
    (hV : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      torusDist p.site (torusBlockCenter L M c.site) ≤ 2 * (Fintype.card ι + 1) * L + 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ δ)
    (B : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) :
    ‖(L : ℝ)⁻¹ • (stepBlockSumAverage contourFamily V B c : A)‖ ≤
      (L : ℝ)⁻¹ * Abelian.torusLineAverage L M (fun l ↦ ‖B l‖) c + stepMajorantConst ι A L * δ *
        (((L : ℝ) ^ Fintype.card ι)⁻¹ * blockPairSum (torusBlockIndex L M) (fun l ↦ ‖B l‖) c) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hLd : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := pow_pos hL _
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL.le)]
  refine (mul_le_mul_of_nonneg_left (norm_stepBlockSumAverage_le_of_near hRM hδ hδρ c hV B)
    (inv_nonneg.2 hL.le)).trans (le_of_eq ?_)
  unfold stepMajorantConst
  field_simp

end Step

end LatticeGauge
