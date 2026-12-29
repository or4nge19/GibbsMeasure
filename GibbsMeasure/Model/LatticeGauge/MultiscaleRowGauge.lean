/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowChain

/-!
# CMP 99 (3.115), the covariance (3.32) and the gauge-term identity at a row

Said first: about the carrier's block-sum averages `towerBlockSumAverage`, linearised averages
`towerAverageDeriv`, averages of gauge functions `towerGaugeAverage` and contour potentials
`towerContourPotential` over the block average (0.4) of T. Bałaban, CMP 109 (1987), with the
contour family — a READING of CMP 99 (1985), 389, which defines `Q_j(U)`, `Q'_j(U)` over CMP 98
(1985), 17, (42)/(15). Row-local exact statements ((3.114)–(3.115), extract D.md:57–63, the
covariance (3.32), A.md:261, and the gauge-term identity, each at one row of level `j`): the
hypothesis is on
the loops of the CONE of one row only (the links of the levels `t ≥ i` both end points of which
have their site of level `i` among the end points of the row), not the global `TowerLoopsNear`.
Weaker than the global carrier statements in the conclusion (one row) and, for (3.32), in the
contours (contour choices only, for the locality); stronger in the hypothesis. Radii depend on
the colour algebra ("of `d` and `L` only" is PART); no separation of the layers is used.

* `stepAverageDeriv_gaugeDirection_apply`: root covariance of one step at one coarse link, where
  that coordinate alone is differentiable.
* `stepBlockSumAverage_gaugeDirection_apply`, `coe_stepBlockSumAverage_gaugeTransform_apply`: one
  step of (3.115) and of the covariance (3.32) at one coarse link.
* `exists_towerBlockSumAverage_gaugeDirection_apply_of_cone`: **CMP 99 (3.114)–(3.115) at a row**,
  `Q^B_i(U) D(U) ω (c) = D(Ū^i(U)) Q'_i(U) ω (c)`.
* `exists_coe_towerBlockSumAverage_gaugeTransform_apply_of_cone`: **CMP 99 (3.32) for `Q_j(U)` at
  a row**.
* `exists_towerBlockSumAverage_apply_eq_sub_of_cone`: **the gauge-term identity at a row**,
  `Q^B_i(U) Y (c) = Q_i(U) Y (c) - D(Ū^i(U)) Λ_i(U) Y (c)` (the local form of the identity that
  closes R1 at the uniform tower).
* `Multiscale.norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_cone`: the loops of the
  cone of a row of a layer are within `8 (d + 1)² ε₀` of `1` under the fine plaquette bound on a
  ball around the corner of the row (in the place of CMP 99 (3.35)); hence the three identities at a
  row of a layer (`Multiscale.exists_…_of_layer`).
* `exists_norm_towerBlockSumAverageNormalized_sub_frame_le_of_cone`: the frame comparison in
  supremum form (no printed counterpart for the comparison with the flat average) with the loop
  hypothesis on the cone of the row only; the plaquette hypothesis is still the global (52).
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Step

variable {L M : ℕ} [NeZero L] [NeZero M]

/-- Said first: about the carrier's one-step linearised average `stepAverageDeriv` of the block
average (0.4) of CMP 109 (a READING over CMP 98 (1985), 17, (42)). Stronger than
`stepAverageDeriv_gaugeDirection` in the hypothesis: only the coordinate of `c` is assumed
differentiable; weaker in the conclusion: the row `c`.

**Root covariance of one step at one coarse link** (the linear part of CMP 98 (11) at `c`): where
the coordinate of the coarse link `c` is differentiable at `0`,
`q(V) D(V) ω (c) = D(V̄) (ω ∘ centre) (c)`, `V̄` the averaged field. -/
theorem stepAverageDeriv_gaugeDirection_apply (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    {c : LatticeLink (ι → ZMod M) ι} (hV : DifferentiableAt ℝ (fun Y ↦ stepCoord L M V Y c) 0)
    (ω : (ι → ZMod (L * M)) → selfAdjoint A) :
    stepAverageDeriv L M V (gaugeDirection (Pi.single · 1) V ω) c =
      gaugeDirection (Pi.single · 1) (torusBlockAverageMap L M V)
        (ω ∘ torusBlockCenter L M) c := by
  have hD := hasDerivAt_gaugeCoord (Pi.single · (1 : ZMod (L * M))) V ω
  have hγ0 : gaugeCoord (Pi.single · (1 : ZMod (L * M))) V ((0 : ℝ) • ω) = 0 := by
    rw [zero_smul, gaugeCoord_zero]
  have hQ : HasFDerivAt (fun Y ↦ stepCoord L M V Y c)
      (fderiv ℝ (fun Y ↦ stepCoord L M V Y c) 0)
      (gaugeCoord (Pi.single · (1 : ZMod (L * M))) V ((0 : ℝ) • ω)) := by
    rw [hγ0]
    exact hV.hasFDerivAt
  have hcomp := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ)
    (F := LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A)
    (E := selfAdjoint A) (0 : ℝ) hQ hD
  have h₂ := hasDerivAt_pi.1 (hasDerivAt_gaugeCoord (Pi.single · (1 : ZMod M))
    (torusBlockAverageMap L M V) (ω ∘ torusBlockCenter L M)) c
  rw [stepAverageDeriv_apply_eq_fderiv_apply]
  refine hcomp.unique (h₂.congr_of_eventuallyEq ?_)
  filter_upwards [eventually_twistField_gaugeCoord (Pi.single · 1) V ω] with t ht
  simp only [Function.comp_apply, stepCoord]
  rw [ht, torusBlockAverageMap_gaugeTransform]
  rfl

/-- Said first: about the carrier's one-step block-sum average (a READING of CMP 98 (124) over
(42)). Stronger than `stepBlockSumAverage_gaugeDirection` in the hypothesis (the coordinate of `c`
alone); weaker in the conclusion (the row `c`).

**One step of (3.115) at one coarse link** (CMP 99 (3.114)–(3.115) for one step):
`Q^B(V) D(V) ω (c) = D(V̄) Q'(V) ω (c)` where the coordinate of `c` is differentiable. -/
theorem stepBlockSumAverage_gaugeDirection_apply {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    {c : LatticeLink (ι → ZMod M) ι} (hV : DifferentiableAt ℝ (fun Y ↦ stepCoord L M V Y c) 0)
    (ω : (ι → ZMod (L * M)) → selfAdjoint A) :
    stepBlockSumAverage F V (gaugeDirection (Pi.single · 1) V ω) c =
      gaugeDirection (Pi.single · 1) (torusBlockAverageMap L M V)
        (stepGaugeAverage F L M V ω) c := by
  rw [stepBlockSumAverage_apply, Pi.sub_apply, stepAverageDeriv_gaugeDirection_apply V hV ω,
    stepContourPotential_gaugeDirection L M V hF ω, map_sub, Pi.sub_apply, sub_sub_cancel]

/-- Said first: about the carrier's one-step block-sum average (a READING of CMP 98 (124) over
(42)). Stronger than `coe_stepBlockSumAverage_gaugeTransform` in the hypothesis (the coordinates
of `c` alone at `V` and at `u · V`).

**One step of the covariance (3.32) at one coarse link**: where the coordinates of `c` at `V` and
at `V' = u · V` are differentiable, `Q^B(V') Y (c) = Ad(u(y)) Q^B(V) (Ad(u⁻¹) Y) (c)`, `y` the
centre of the block of the site of `c`. -/
theorem coe_stepBlockSumAverage_gaugeTransform_apply
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (u : (ι → ZMod (L * M)) → unitary A)
    {V V' : LatticeLink (ι → ZMod (L * M)) ι → unitary A}
    (hV' : V' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V)
    {c : LatticeLink (ι → ZMod M) ι}
    (hdV : DifferentiableAt ℝ (fun Y ↦ stepCoord L M V Y c) 0)
    (hdV' : DifferentiableAt ℝ (fun Y ↦ stepCoord L M V' Y c) 0)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) :
    (stepBlockSumAverage F V' Y c : A) =
      unitaryConj (u (torusBlockCenter L M c.site))
        (stepBlockSumAverage F V (frameConjInv u Y) c) := by
  subst hV'
  rw [stepBlockSumAverage_apply, stepBlockSumAverage_apply, Pi.sub_apply, Pi.sub_apply,
    AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub, map_sub,
    coe_stepAverageDeriv_gaugeTransform u V c hdV hdV' Y, ← unitaryConj_apply,
    torusBlockAverageMap_gaugeTransform, coe_gaugeDirection_gaugeTransform (Pi.single · 1)
      (u ∘ torusBlockCenter L M) _ (fun z ↦ coe_stepContourPotential_gaugeTransform F u V Y z) c]
  rfl

end Step

section Tower

variable {L : ℕ} [NeZero L]

/-- Said first: about the carrier's averaged fields and one-step linearised averages (a READING
over CMP 98 (42)). The row form, at the averaged fields of the tower, of
`stepAverageDeriv_levelFieldN_gaugeDirection`. -/
theorem stepAverageDeriv_levelFieldN_gaugeDirection_apply {N K : ℕ} [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {t : ℕ} (ht : t < K)
    {c : LatticeLink (ι → ZMod (towerSize L N t)) ι}
    (hV : DifferentiableAt ℝ
      (fun Y ↦ stepCoord L (towerSize L N t) (levelFieldN A L N K U (t + 1)) Y c) 0)
    (ω : (ι → ZMod (towerSize L N (t + 1))) → selfAdjoint A) :
    stepAverageDeriv L (towerSize L N t) (levelFieldN A L N K U (t + 1))
        (gaugeDirection (Pi.single · 1) (levelFieldN A L N K U (t + 1)) ω) c =
      gaugeDirection (Pi.single · 1) (levelFieldN A L N K U t)
        (ω ∘ torusBlockCenter L (towerSize L N t)) c := by
  rw [levelFieldN_succ U ht]
  exact stepAverageDeriv_gaugeDirection_apply _ hV ω

/-- Said first: about the carrier's one-step block-sum averages at the averaged fields (a READING
of CMP 98 (124) over (42)). The row form, at the averaged fields of the tower, of
`stepBlockSumAverage_levelFieldN_gaugeDirection` (one step of CMP 99 (3.115)). -/
theorem stepBlockSumAverage_levelFieldN_gaugeDirection_apply
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) {N K : ℕ} [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {t : ℕ} (ht : t < K)
    {c : LatticeLink (ι → ZMod (towerSize L N t)) ι}
    (hV : DifferentiableAt ℝ
      (fun Y ↦ stepCoord L (towerSize L N t) (levelFieldN A L N K U (t + 1)) Y c) 0)
    (ω : (ι → ZMod (towerSize L N (t + 1))) → selfAdjoint A) :
    stepBlockSumAverage (L := L) (M := towerSize L N t) F (levelFieldN A L N K U (t + 1))
        (gaugeDirection (Pi.single · 1) (levelFieldN A L N K U (t + 1)) ω) c =
      gaugeDirection (Pi.single · 1) (levelFieldN A L N K U t)
        (stepGaugeAverage F L (towerSize L N t) (levelFieldN A L N K U (t + 1)) ω) c := by
  rw [levelFieldN_succ U ht]
  exact stepBlockSumAverage_gaugeDirection_apply hF _ hV ω

/-- Said first: about the carrier's block-sum averages and averages of gauge functions over the
block average (0.4) of CMP 109 — a READING of `Q_j(U)`, `Q'_j(U)` of CMP 99 (1985), 389, which the
print defines over CMP 98 (1985), 17, (42)/(15); on Hermitian fields; the complex extension (CMP 99
A.md:131) is not stated at a row; `r` depends on the colour algebra; as stated `r` is chosen after
`L`. Stronger than `exists_towerBlockSumAverage_gaugeDirection` in the hypothesis (only the loops of
the cone of the row `c`); weaker in the conclusion (the row `c`; contour choices).

**CMP 99 (3.114)–(3.115) at a row**: there is `r > 0` such that on every tower, for every
background `U`, every choice of contours, every level `i ≤ K` and every link `c` of level `i`
whose cone has its loops within `r` of `1`, `Q^B_i(U) D(U) ω (c) = D(Ū^i(U)) Q'_i(U) ω (c)` for
every gauge function `ω`. -/
theorem exists_towerBlockSumAverage_gaugeDirection_apply_of_cone : ∃ r > 0, ∀ (N K : ℕ)
    [NeZero N] (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {F : (ι → ℤ) → Finset (List (ι × Bool))}, IsContourChoice F → ∀ {i : ℕ}, i ≤ K →
    ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    (∀ t, i ≤ t → t < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      towerIndex L N t i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N t i (c'.site + Pi.single c'.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      ∀ τ ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (t + 1))
        (torusBlockCenter L (towerSize L N t) c'.site)
        (blockLoopWord L c'.dir τ.2.1 τ.2.2) : unitary A) : A) - 1‖ < r) →
    ∀ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
      towerBlockSumAverage F U i (gaugeDirection (Pi.single · 1) U ω) c =
        gaugeDirection (Pi.single · 1) (levelFieldN A L N K U i) (towerGaugeAverage F U i ω) c := by
  obtain ⟨r, hr, H⟩ := exists_analyticAt_stepCoord_apply_of_loops (ι := ι) (A := A) (L := L)
  refine ⟨r, hr, fun N K _ U F hF i hiK c hU ω ↦ ?_⟩
  have key : ∀ t, t ≤ K → i ≤ t → ∀ c' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      towerIndex L N t i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N t i (c'.site + Pi.single c'.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerBlockSumAverage F U t (gaugeDirection (Pi.single · 1) U ω) c' =
        gaugeDirection (Pi.single · 1) (levelFieldN A L N K U t)
          (towerGaugeAverage F U t ω) c' := by
    intro t htK
    induction htK using Nat.decreasingInduction with
    | self =>
      intro _ c' _ _
      rw [towerBlockSumAverage_self, towerGaugeAverage_self, levelFieldN_self]
      rfl
    | of_succ t htK ih =>
      intro hit c' h1 h2
      have step (y : ι → ZMod (towerSize L N (t + 1)))
          (hy : torusBlockIndex L (towerSize L N t) y ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _)) :
          towerIndex L N (t + 1) i y ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) := by
        rw [towerIndex_succ_eq_towerIndex_torusBlockIndex hit y]
        rcases Finset.mem_insert.1 hy with hy | hy
        · rw [hy]
          exact h1
        · rw [Finset.mem_singleton.1 hy]
          exact h2
      rw [towerBlockSumAverage_apply_of_lt F U htK]
      refine (stepBlockSumAverage_congr hF fun l hl1 hl2 ↦
        ih (by omega) l (step _ hl1) (step _ hl2)).trans ?_
      rw [stepBlockSumAverage_levelFieldN_gaugeDirection_apply hF U htK
        (H (levelFieldN A L N K U (t + 1)) c' (hU t hit htK c' h1 h2)).differentiableAt,
        towerGaugeAverage_apply_of_lt F U htK]
  exact key i hiK le_rfl c (by rw [towerIndex_self]; simp) (by rw [towerIndex_self]; simp)

/-- Said first: about the carrier's block-sum averages over the block average (0.4) of CMP 109 (a
READING of `Q_j(U)` of CMP 99 (1985), 389, over CMP 98 (42)); on Hermitian fields; the complex
extension (CMP 99 A.md:131) is not stated at a row; `r` depends on the colour algebra; as stated `r`
is chosen after `L`. Stronger than `exists_coe_towerBlockSumAverage_gaugeTransform` in the
hypothesis (only the loops of the cone of the row `c` at `U`); weaker in the conclusion (the row
`c`; contour choices).

**The covariance CMP 99 (3.32) for `Q_j(U)` at a row**: there is `r > 0` such that on every tower,
for every background `U`, every gauge transformation `u`, every choice of contours, every level
`i ≤ K` and every link `c` of level `i` whose cone has its loops within `r` of `1` (at `U`; those of
`u · U` are their conjugates, `norm_pathHolonomy_blockLoopWord_gaugeTransform_sub_one`),
`Q^B_i(u · U) Y (c) = Ad(u_i(z)) Q^B_i(U) (Ad(u⁻¹) Y) (c)`, `z` the site of `c`. -/
theorem exists_coe_towerBlockSumAverage_gaugeTransform_apply_of_cone : ∃ r > 0, ∀ (N K : ℕ)
    [NeZero N] (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (u : (ι → ZMod (towerSize L N K)) → unitary A) {F : (ι → ℤ) → Finset (List (ι × Bool))},
    IsContourChoice F → ∀ {i : ℕ}, i ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    (∀ t, i ≤ t → t < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      towerIndex L N t i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N t i (c'.site + Pi.single c'.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      ∀ τ ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (t + 1))
        (torusBlockCenter L (towerSize L N t) c'.site)
        (blockLoopWord L c'.dir τ.2.1 τ.2.2) : unitary A) : A) - 1‖ < r) →
    ∀ Y : FineField ι A L N K,
      (towerBlockSumAverage F
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) i Y c : A) =
        unitaryConj (levelGaugeN A L N K u i c.site)
          (towerBlockSumAverage F U i (frameConjInv u Y) c) := by
  obtain ⟨r, hr, H⟩ := exists_analyticAt_stepCoord_apply_of_loops (ι := ι) (A := A) (L := L)
  refine ⟨r, hr, fun N K _ U u F hF i hiK c hU Y ↦ ?_⟩
  have key : ∀ t, t ≤ K → i ≤ t → ∀ c' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      towerIndex L N t i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N t i (c'.site + Pi.single c'.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      (towerBlockSumAverage F
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) t Y c' : A) =
        unitaryConj (levelGaugeN A L N K u t c'.site)
          (towerBlockSumAverage F U t (frameConjInv u Y) c') := by
    intro t htK
    induction htK using Nat.decreasingInduction with
    | self =>
      intro _ c' _ _
      rw [towerBlockSumAverage_self, towerBlockSumAverage_self, LinearMap.id_apply,
        LinearMap.id_apply, levelGaugeN_self, coe_frameConjInv_apply, ← unitaryConj_apply,
        ← unitaryConj_mul_apply, mul_inv_cancel, unitaryConj_apply]
      simp
    | of_succ t htK ih =>
      intro hit c' h1 h2
      have step (y : ι → ZMod (towerSize L N (t + 1)))
          (hy : torusBlockIndex L (towerSize L N t) y ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _)) :
          towerIndex L N (t + 1) i y ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) := by
        rw [towerIndex_succ_eq_towerIndex_torusBlockIndex hit y]
        rcases Finset.mem_insert.1 hy with hy | hy
        · rw [hy]
          exact h1
        · rw [Finset.mem_singleton.1 hy]
          exact h2
      have hd : DifferentiableAt ℝ (fun Z ↦ stepCoord L (towerSize L N t)
          (levelFieldN A L N K U (t + 1)) Z c') 0 :=
        (H (levelFieldN A L N K U (t + 1)) c' (hU t hit htK c' h1 h2)).differentiableAt
      have hd' : DifferentiableAt ℝ (fun Z ↦ stepCoord L (towerSize L N t)
          (levelFieldN A L N K (gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) u U) (t + 1)) Z c') 0 :=
        (H _ c' fun τ hτ ↦ by
          rw [levelFieldN_gaugeTransform u U (Nat.succ_le_of_lt htK)]
          exact (norm_pathHolonomy_blockLoopWord_gaugeTransform_sub_one _ _ _ _ hτ).trans_lt
            (hU t hit htK c' h1 h2 τ hτ)).differentiableAt
      have hZ : ∀ l : LatticeLink (ι → ZMod (towerSize L N (t + 1))) ι,
          torusBlockIndex L (towerSize L N t) l.site ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
          torusBlockIndex L (towerSize L N t) (l.site + Pi.single l.dir 1) ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
          frameConjInv (levelGaugeN A L N K u (t + 1)) (towerBlockSumAverage F
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) (t + 1)
              Y) l = towerBlockSumAverage F U (t + 1) (frameConjInv u Y) l := fun l hl1 hl2 ↦ by
        ext
        rw [coe_frameConjInv_apply, ih (by omega) l (step _ hl1) (step _ hl2),
          ← unitaryConj_apply, unitaryConj_inv_unitaryConj]
      have hstep := coe_stepBlockSumAverage_gaugeTransform_apply F (L := L)
        (M := towerSize L N t) (levelGaugeN A L N K u (t + 1))
        (V := levelFieldN A L N K U (t + 1))
        (levelFieldN_gaugeTransform u U (Nat.succ_le_of_lt htK)) hd hd'
        (towerBlockSumAverage F
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) (t + 1) Y)
      rw [towerBlockSumAverage_apply_of_lt _ _ htK, towerBlockSumAverage_apply_of_lt _ _ htK]
      refine hstep.trans ?_
      rw [levelGaugeN_succ u htK c'.site]
      exact congrArg (unitaryConj _) (congrArg Subtype.val (stepBlockSumAverage_congr hF hZ))
  exact key i hiK le_rfl c (by rw [towerIndex_self]; simp) (by rw [towerIndex_self]; simp)

/-- Said first: about the carrier's block-sum averages, linearised averages and contour potentials
over the block average (0.4) of CMP 109 (a READING of the print's `Q_j(U)` over CMP 98 (42); the
identity is the linearisation of CMP 98 (1985), 17, (88)–(89)); on Hermitian fields; the complex
extension (CMP 99 A.md:131) is not stated at a row; `r` depends on the colour algebra; as stated `r`
is chosen after `L`. Stronger than `exists_towerBlockSumAverage_eq_sub` in the hypothesis (only the
loops of the cone of the row `c`); weaker in the conclusion (the row `c`; contour choices).

**The gauge-term identity at a row** (the local form of the identity that closes the difference R1
between the linear part of the chain's average and the twisted average at the uniform tower):
there is `r > 0` such that on every tower, for every background `U`, every choice of contours,
every level `i ≤ K` and every link `c` of level `i` whose cone has its loops within `r` of `1`,
`Q^B_i(U) Y (c) = Q_i(U) Y (c) - D(Ū^i(U)) Λ_i(U) Y (c)` (`Q^R + D̄ Λ` in Bałaban's sign of `D`). -/
theorem exists_towerBlockSumAverage_apply_eq_sub_of_cone : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {F : (ι → ℤ) → Finset (List (ι × Bool))}, IsContourChoice F → ∀ {i : ℕ}, i ≤ K →
    ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    (∀ t, i ≤ t → t < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      towerIndex L N t i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N t i (c'.site + Pi.single c'.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      ∀ τ ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (t + 1))
        (torusBlockCenter L (towerSize L N t) c'.site)
        (blockLoopWord L c'.dir τ.2.1 τ.2.2) : unitary A) : A) - 1‖ < r) →
    ∀ Y : FineField ι A L N K,
      towerBlockSumAverage F U i Y c = towerAverageDeriv U i Y c -
        gaugeDirection (Pi.single · 1) (levelFieldN A L N K U i)
          (towerContourPotential F U i Y) c := by
  obtain ⟨r₁, hr₁, H₁⟩ := exists_towerAverageDeriv_apply_eq_of_rowCone (ι := ι) (A := A)
    (L := L)
  obtain ⟨r₂, hr₂, H₂⟩ := exists_analyticAt_stepCoord_apply_of_loops (ι := ι) (A := A) (L := L)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun N K _ U F hF i hiK c hU Y ↦ ?_⟩
  have hU₁ : ∀ t, i ≤ t → t < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      towerIndex L N t i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N t i (c'.site + Pi.single c'.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      ∀ τ ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (t + 1))
        (torusBlockCenter L (towerSize L N t) c'.site)
        (blockLoopWord L c'.dir τ.2.1 τ.2.2) : unitary A) : A) - 1‖ < r₁ :=
    fun t ht htK c' h1 h2 τ hτ ↦ (hU t ht htK c' h1 h2 τ hτ).trans_le (min_le_left _ _)
  have key : ∀ t, t ≤ K → i ≤ t → ∀ c' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      towerIndex L N t i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N t i (c'.site + Pi.single c'.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerBlockSumAverage F U t Y c' = towerAverageDeriv U t Y c' -
        gaugeDirection (Pi.single · 1) (levelFieldN A L N K U t)
          (towerContourPotential F U t Y) c' := by
    intro t htK
    induction htK using Nat.decreasingInduction with
    | self =>
      intro _ c' _ _
      rw [towerBlockSumAverage_of_le F U le_rfl, towerContourPotential_self, LinearMap.zero_apply,
        map_zero, Pi.zero_apply, sub_zero, ContinuousLinearMap.coe_coe]
    | of_succ t htK ih =>
      intro hit c' h1 h2
      have step (y : ι → ZMod (towerSize L N (t + 1)))
          (hy : torusBlockIndex L (towerSize L N t) y ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _)) :
          towerIndex L N (t + 1) i y ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) := by
        rw [towerIndex_succ_eq_towerIndex_torusBlockIndex hit y]
        rcases Finset.mem_insert.1 hy with hy | hy
        · rw [hy]
          exact h1
        · rw [Finset.mem_singleton.1 hy]
          exact h2
      have hc := H₁ N K U c hU₁ t hit htK c' h1 h2
      have hdiff : DifferentiableAt ℝ (fun Z ↦ stepCoord L (towerSize L N t)
          (levelFieldN A L N K U (t + 1)) Z c') 0 :=
        (H₂ (levelFieldN A L N K U (t + 1)) c' fun τ hτ ↦
          (hU t hit htK c' h1 h2 τ hτ).trans_le (min_le_right _ _)).differentiableAt
      have h0 := stepAverageDeriv_apply_eq_zero (W := levelFieldN A L N K U (t + 1)) (c := c')
        (Y := towerBlockSumAverage F U (t + 1) Y - (towerAverageDeriv U (t + 1) Y -
          gaugeDirection (Pi.single · 1) (levelFieldN A L N K U (t + 1))
            (towerContourPotential F U (t + 1) Y))) fun l hl1 hl2 ↦
        sub_eq_zero.2 (ih (by omega) l (step _ hl1) (step _ hl2))
      rw [stepAverageDeriv_levelFieldN_sub, Pi.sub_apply, sub_eq_zero] at h0
      have h₁ : stepAverageDeriv L (towerSize L N t) (levelFieldN A L N K U (t + 1))
          (towerBlockSumAverage F U (t + 1) Y) c' = towerAverageDeriv U t Y c' -
            gaugeDirection (Pi.single · 1) (levelFieldN A L N K U t)
              (towerContourPotential F U (t + 1) Y ∘ torusBlockCenter L (towerSize L N t)) c' := by
        rw [h0, stepAverageDeriv_levelFieldN_sub, Pi.sub_apply,
          stepAverageDeriv_levelFieldN_gaugeDirection_apply U htK hdiff, ← hc Y]
      rw [towerBlockSumAverage_apply_of_lt F U htK, stepBlockSumAverage_levelFieldN_apply,
        Pi.sub_apply, h₁, towerContourPotential_apply_of_lt F U htK, map_add, Pi.add_apply,
        ← levelFieldN_succ U htK, sub_sub]
  exact key i hiK le_rfl c (by rw [towerIndex_self]; simp) (by rw [towerIndex_self]; simp)

namespace Multiscale

/-- Said first: about the carrier's `levelFieldN` and its double-contour loops (a READING of the
print's averages over CMP 98 (42)); NO PRINTED COUNTERPART as stated; the hypothesis is that of
`exists_levelFieldN_gaugeTransform_sub_one_le_and_plaquette_of_layer` at the corner of the row
(the fine plaquette bound on a ball in the place of CMP 99 (3.35)); the constant does not depend on
the colour algebra or on the depth; no separation of the layers is used.

**The cone of a row of a layer has small loops**: if the fine plaquettes within
`(d + 1) (3 s + 5 L + 2) ℓ(z₀)` of the corner `z₀` of a link `c` of level `i` are within
`ε₀ ℓ(z₀)⁻²` of `1`, `s ≥ d + 1`, and `K - j(z₀) ≤ i`, then every loop of every link of the cone
of `c` (levels `i ≤ t < K`) is within `8 (d + 1)² ε₀` of `1`. -/
theorem norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_cone (hL : 2 ≤ L) {N K : ℕ}
    [NeZero N] (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) {k : ℕ} (hkK : k ≤ K)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    {i : ℕ} (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hji : K - layer k Ω (towerCorner L N K i c.site) ≤ i) {s : ℕ} (hs : Fintype.card ι + 1 ≤ s)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) :
    ∀ t, i ≤ t → t < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      towerIndex L N t i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N t i (c'.site + Pi.single c'.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      ∀ τ ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (t + 1))
        (torusBlockCenter L (towerSize L N t) c'.site)
        (blockLoopWord L c'.dir τ.2.1 τ.2.2) : unitary A) : A) - 1‖ ≤
          8 * (Fintype.card ι + 1) ^ 2 * ε₀ := by
  intro t hit htK c' h1 _ τ hτ
  refine norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_layer hL hN hkK Ω U hε₀ hC
    (towerCorner L N K i c.site) hU (by omega) htK c' ?_ hτ
  have hd := torusDist_towerIndex_towerCorner_le_of_mem hit htK.le c h1
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have e1 : (L : ℝ) ^ (t - i) ≤ (L : ℝ) ^ (t - (K - layer k Ω (towerCorner L N K i c.site))) :=
    pow_le_pow_right₀ hL1 (by omega)
  have e2 : (Fintype.card ι : ℝ) + 1 ≤ s := by exact_mod_cast hs
  have e3 : ((Fintype.card ι : ℝ) + 1) * (L : ℝ) ^ (t - i) ≤
      s * (L : ℝ) ^ (t - (K - layer k Ω (towerCorner L N K i c.site))) :=
    mul_le_mul e2 e1 (by positivity) (by positivity)
  linarith

/-- Said first: as `exists_towerBlockSumAverage_gaugeDirection_apply_of_cone` (a READING of CMP 99
(3.114)–(3.115) over CMP 98 (42)), under the fine plaquette bound on a ball around the corner of the
row in the place of CMP 99 (3.35) (by hand, not compiled: (3.35) implies it for large `M`); `r`
depends on the colour algebra; as stated `r` is chosen after `L`.

**CMP 99 (3.115) at a row of a layer, uniformly in the volume and the depth.** -/
theorem exists_towerBlockSumAverage_gaugeDirection_apply_of_layer (hL : 2 ≤ L) : ∃ r > 0,
    ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {F : (ι → ℤ) → Finset (List (ι × Bool))}, IsContourChoice F → ∀ {i : ℕ}, i ≤ K →
    ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    K - layer k Ω (towerCorner L N K i c.site) ≤ i → ∀ {s : ℕ}, Fintype.card ι + 1 ≤ s →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) →
    ∀ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
      towerBlockSumAverage F U i (gaugeDirection (Pi.single · 1) U ω) c =
        gaugeDirection (Pi.single · 1) (levelFieldN A L N K U i) (towerGaugeAverage F U i ω) c := by
  obtain ⟨r, hr, H⟩ := exists_towerBlockSumAverage_gaugeDirection_apply_of_cone (ι := ι) (A := A)
    (L := L)
  exact ⟨r, hr, fun N K _ hN k hkK Ω U ε₀ hε₀ hC hεr F hF i hiK c hji s hs hU ↦
    H N K U hF hiK c fun t hit htK c' h1 h2 τ hτ ↦
      (norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_cone hL hN hkK Ω U hε₀ hC c hji
        hs hU t hit htK c' h1 h2 τ hτ).trans_lt hεr⟩

/-- Said first: as `exists_coe_towerBlockSumAverage_gaugeTransform_apply_of_cone` (a READING of CMP
99 (3.32) for `Q_j(U)` over CMP 98 (42)), under the fine plaquette bound on a ball around the corner
of the row at `U` in the place of CMP 99 (3.35) (by hand: (3.35) implies it for large `M`); `r`
depends on the colour algebra; as stated `r` is chosen after `L`.

**CMP 99 (3.32) for `Q_j(U)` at a row of a layer, uniformly in the volume and the depth.** -/
theorem exists_coe_towerBlockSumAverage_gaugeTransform_apply_of_layer (hL : 2 ≤ L) : ∃ r > 0,
    ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ (u : (ι → ZMod (towerSize L N K)) → unitary A) {F : (ι → ℤ) → Finset (List (ι × Bool))},
    IsContourChoice F → ∀ {i : ℕ}, i ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    K - layer k Ω (towerCorner L N K i c.site) ≤ i → ∀ {s : ℕ}, Fintype.card ι + 1 ≤ s →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) →
    ∀ Y : FineField ι A L N K,
      (towerBlockSumAverage F
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) i Y c : A) =
        unitaryConj (levelGaugeN A L N K u i c.site)
          (towerBlockSumAverage F U i (frameConjInv u Y) c) := by
  obtain ⟨r, hr, H⟩ := exists_coe_towerBlockSumAverage_gaugeTransform_apply_of_cone (ι := ι)
    (A := A) (L := L)
  exact ⟨r, hr, fun N K _ hN k hkK Ω U ε₀ hε₀ hC hεr u F hF i hiK c hji s hs hU ↦
    H N K U u hF hiK c fun t hit htK c' h1 h2 τ hτ ↦
      (norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_cone hL hN hkK Ω U hε₀ hC c hji
        hs hU t hit htK c' h1 h2 τ hτ).trans_lt hεr⟩

/-- Said first: as `exists_towerBlockSumAverage_apply_eq_sub_of_cone` (a READING of the
linearisation of CMP 98 (88)–(89) over (42)), under the fine plaquette bound on a ball around the
corner of the row in the place of CMP 99 (3.35) (by hand: (3.35) implies it for large `M`); `r`
depends on the colour algebra; as stated `r` is chosen after `L`.

**The gauge-term identity at a row of a layer, uniformly in the volume and the depth.** -/
theorem exists_towerBlockSumAverage_apply_eq_sub_of_layer (hL : 2 ≤ L) : ∃ r > 0,
    ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {F : (ι → ℤ) → Finset (List (ι × Bool))}, IsContourChoice F → ∀ {i : ℕ}, i ≤ K →
    ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    K - layer k Ω (towerCorner L N K i c.site) ≤ i → ∀ {s : ℕ}, Fintype.card ι + 1 ≤ s →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) →
    ∀ Y : FineField ι A L N K,
      towerBlockSumAverage F U i Y c = towerAverageDeriv U i Y c -
        gaugeDirection (Pi.single · 1) (levelFieldN A L N K U i)
          (towerContourPotential F U i Y) c := by
  obtain ⟨r, hr, H⟩ := exists_towerBlockSumAverage_apply_eq_sub_of_cone (ι := ι) (A := A)
    (L := L)
  exact ⟨r, hr, fun N K _ hN k hkK Ω U ε₀ hε₀ hC hεr F hF i hiK c hji s hs hU ↦
    H N K U hF hiK c fun t hit htK c' h1 h2 τ hτ ↦
      (norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_cone hL hN hkK Ω U hε₀ hC c hji
        hs hU t hit htK c' h1 h2 τ hτ).trans_lt hεr⟩

end Multiscale

end Tower

/-! ### The local frame comparison in supremum form (begun; no printed counterpart) -/

section Frame

variable {L : ℕ} [NeZero L]

/-- Said first: about the carrier's normalised block-sum averages
`towerBlockSumAverageNormalized contourFamily` over the block average (0.4) of CMP 109 (a READING of
`Q_j(U)` of CMP 99 (1985), 389, over CMP 98 (42)); NO PRINTED COUNTERPART for the comparison with
the flat average; the telescoping bound is CMP 99 (3.80)–(3.81) at `U = 1`, here in the supremum
form (weaker than the domination (3.81): a supremum bound, steps (a)+(d) of P4 only). The constant
`Θ = blockSumCompareConst` depends on `d`, `L`, the colour algebra, `α₀`, `β` ("of `d` and `L` only"
is PART); as stated `r` is chosen after `L`. Stronger than
`exists_norm_towerBlockSumAverageNormalized_sub_frame_le` in the hypothesis on the loops: only the
loops of the cone of the row `c` (not the global `TowerLoopsNear`). STILL GLOBAL: the plaquette
hypothesis `α₀ η²` on every fine plaquette (52), through the one-step comparison
`norm_stepBlockSumAverage_sub_one_le_of_le`; its local form, with the plaquettes on a ball around
the corner only, is `exists_norm_towerBlockSumAverageNormalized_sub_frame_le_of_cone_of_ball`
(MultiscaleRowCompare).

**The block-sum averages in a local frame, at a row with small cone loops**: there is `r > 0`
such that on every tower, `L ≥ 2`, `2 ((2 d + 3) L + 1) ≤ L N`, for every field whose plaquettes
are within `α₀ η²` of `1`, `η = L^{-K}`, `2 α₀ < stepCompareRadius`, `432 κ² α₀ ≤ 1/3`, every row
`c` of level `i` whose cone has its loops within `r` of `1`, and every gauge `u` in which the
fine links within `(3 d + 2) L (L^{K-i} - 1) / (L - 1)` of the fine corner of `c` are within
`β η` of `1`, `‖Q_j(U) Y (c) - Ad(ū(c))⁻¹ Q_j(1) (Ad(u) Y) (c)‖ ≤ Θ L^{-i} e^Θ sup ‖Y‖`,
`j = K - i`, the supremum over the links of the same ball, uniformly in `N` and `K`. -/
theorem exists_norm_towerBlockSumAverageNormalized_sub_frame_le_of_cone (hL : 2 ≤ L) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ α₀ β : ℝ, 0 ≤ α₀ → 0 ≤ β → 2 * α₀ < stepCompareRadius ι A L →
      432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3 →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ i, i ≤ K → ∀ (c : LatticeLink (ι → ZMod (towerSize L N i)) ι),
      (∀ t, i ≤ t → t < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
        towerIndex L N t i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        towerIndex L N t i (c'.site + Pi.single c'.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ∀ τ ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (t + 1))
          (torusBlockCenter L (towerSize L N t) c'.site)
          (blockLoopWord L c'.dir τ.2.1 τ.2.2) : unitary A) : A) - 1‖ < r) →
      ∀ u : (ι → ZMod (towerSize L N K)) → unitary A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        torusDist l.site (towerCorner L N K i c.site) ≤
          (3 * Fintype.card ι + 2) * L * (((L : ℝ) ^ (K - i) - 1) / (L - 1)) →
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
          unitary A) : A) - 1‖ ≤ β * ((L : ℝ) ^ K)⁻¹) →
      ∀ (Y : FineField ι A L N K) (η : ℝ), 0 ≤ η →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        torusDist l.site (towerCorner L N K i c.site) ≤
          (3 * Fintype.card ι + 2) * L * (((L : ℝ) ^ (K - i) - 1) / (L - 1)) → ‖Y l‖ ≤ η) →
      ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A) -
          unitaryConj (levelGaugeN A L N K u i c.site)⁻¹
            (towerBlockSumAverageNormalized contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i
                (frameConjInv (fun x ↦ (u x)⁻¹) Y) c : A)‖ ≤
        blockSumCompareConst ι A L α₀ β * ((L : ℝ) ^ i)⁻¹ *
          Real.exp (blockSumCompareConst ι A L α₀ β) * η := by
  obtain ⟨r, hr, H⟩ := exists_coe_towerBlockSumAverage_gaugeTransform_apply_of_cone (ι := ι)
    (A := A) (L := L)
  refine ⟨r, hr, fun N K _ hN U α₀ β hα₀ hβ hρ hκ hUp i hi c hUc u hu Y η hη hY ↦ ?_⟩
  set V := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U with hV
  set Y' := frameConjInv (fun x ↦ (u x)⁻¹) Y with hY'
  have hcov := H N K U u isContourChoice_contourFamily hi c hUc Y'
  rw [hY', frameConjInv_frameConjInv_inv] at hcov
  have hP : (towerBlockSumAverageNormalized contourFamily U i Y c : A) =
      unitaryConj (levelGaugeN A L N K u i c.site)⁻¹
        (towerBlockSumAverageNormalized contourFamily V i Y' c : A) := by
    rw [towerBlockSumAverageNormalized_eq_smul, towerBlockSumAverageNormalized_eq_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply,
      selfAdjoint.val_smul, selfAdjoint.val_smul, hcov, map_smul, unitaryConj_inv_unitaryConj]
  rw [hP, ← map_sub, norm_unitaryConj_apply]
  exact norm_towerBlockSumAverageNormalized_sub_one_le_of_near_of_torusDist hL hN hα₀ hβ hρ hκ
    (fun p ↦ by rw [hV, norm_plaquetteHolonomy_gaugeTransform_sub_one]; exact hUp p) hi c hu Y' hη
    (fun l hl ↦ by
      change ‖((frameConjInv (fun x ↦ (u x)⁻¹) Y l : selfAdjoint A) : A)‖ ≤ η
      rw [coe_frameConjInv_apply, inv_inv, ← unitaryConj_apply, norm_unitaryConj_apply]
      exact hY l hl)

end Frame

end LatticeGauge
