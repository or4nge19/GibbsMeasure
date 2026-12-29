/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredChartLink
public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChart
public import GibbsMeasure.Mathlib.Analysis.Analytic.Remainder

/-!
# Normalised one-step charts and their tower

T. Bałaban, *Averaging operations for lattice gauge theories*, CMP 98 (1985) 17, §D, (120)–(157)
(reference [4] of CMP 102 (1985) 277, whose (72) cites its Proposition 5): the `k`-th average is
the composition (127), (150) of one-step maps, and Propositions 4 and 5 are proved by induction
along that composition from properties of ONE step. Here the one step is a variable.

* `IsStepChart L M₀ S r B` — **the one-step hypotheses**, for a map `S M` from the fields in the
  units of the torus `(ℤ/LM)^d` to those of `(ℤ/M)^d`, at the flat background, on every torus
  `M ≥ M₀`, through its logarithmic chart `T M z c = -i log S M (exp (i z)) c`:
  (s1) `T M` is holomorphic and bounded by `B` on the ball of radius `r` of the fine fields (sup
  norm) and `T M 0 = 0` (CMP 98 (121)–(123)); (s1′) on that ball `exp (log S M (exp (i z)) c)` is
  `S M (exp (i z)) c` (a READING of (120)–(121): `log` is a right inverse of `exp` at the values
  of the step; at `z = 0` this is `S M 1 = 1`); (s2) `T M′(0)` is the line sums
  `L^{-d} ∑_{x ∈ B(c₋)} ∑_{t < L} z(x + t e_μ, μ)` (CMP 98 (122), (124)–(125): the linear part is
  `L (Q(V₀) A)_c`, and at `V₀ = 1` every term of (124) but (125) vanishes): the step is
  NORMALISED (the normaliser is part of `S`; for (0.4) it is `stepNewAverageUnits`); (s3)
  `S M W c` depends only on `W` on the double block of `c` (`LargeField.doubleBlockLinks`, the
  variables `A_b`, `b ∈ B(c₋) ∪ B(c₊)`; CMP 98 §D, first paragraph and the text after (109);
  Proposition 4 for the composite), global, for all fields of units: the cut to the cone of a row
  applies it at fields that are not small. The numbers `r`, `B`, `M₀` are parameters; every field
  is a hypothesis on the variable `S`, at the flat background only (`V₀ = 1` in Proposition 3);
  uniformity of `r`, `B` over the tori is part of the hypothesis (for a rule with a finite pattern
  it follows from one germ). `A`-valued fields are the print's `𝔤ᶜ`-valued fields for `G = U(A)`;
  a rule on `SU(n)` fields enters through an extension to fields of units (traceless part ⊕
  central line sums), not built here.
* `stepChart S M z c` — the logarithmic chart `-i log S M (exp (i z)) c` named once, and
  `IsStepChart.apply_expField`: on the ball, `S M (exp (i z)) = exp (i stepChart S M z)`.
* `towerStepUnits S W i` — **the composite** (the recursion of `towerNewAverageUnits`, CMP 98
  (90)–(91), at the flat background): `S` applied level by level from the finest torus.
* `towerStepUnits_stepNewAverageUnits`, `towerNewCoordC_one_eq_towerStepUnits`,
  `structureNewCoordC_one_eq_towerStepUnits` — for the new
  averages built on the root average (0.4) (`stepNewAverageUnits F L M 1`) the composite IS the
  carrier's tower `towerNewAverageUnits F 1`, and the retained rows `structureNewCoordC F 1 R Z`
  are `-i log` of the composite at `exp (i Z)`, for every field `Z`.
* `IsStepChart.norm_fderiv_sub_fderiv_zero_apply_le` — **CMP 98 (148)**, "following easily from
  general properties of the function `C(V₀, A)`": from (s1) and (s3) by Cauchy on the double block,
  `‖(T′(z) − T′(0)) δ (c)‖ ≤ (8 B / r²) s ∑_{l ∈ B(c₋) ∪ B(c₊)} ‖δ l‖` when `‖z l‖ ≤ s ≤ r / 4` on
  the double block of `c` (only there): the print's `C₁″ |A| Q″|δA|` with
  `C₁″ = 8 B L^d / r²` (`Q″` of (140) carries `L^{-d}`).
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-! ### The one-step hypotheses -/

section Bundle

/-- **The one-step hypotheses of CMP 98 Propositions 3–5 for a normalised step, at the flat
background** (§D, (121)–(125); locality: §D, first paragraph, Proposition 4): for every torus
`M ≥ M₀` the logarithmic chart `T M z c = -i log S M (exp (i z)) c` of the step `S M` at the flat
background is holomorphic, bounded by `B` and `0` at `0` on the ball of radius `r` of the fine
fields (s1); on that ball `log` is a right inverse of `exp` at the values of the step (s1′, a
READING of (120)–(121); at `z = 0` this is `S M 1 = 1`); `T M′(0)` is the line sums (s2);
`S M W c` reads `W` only on the double block of `c`, for all fields of units (s3). The numbers
`r`, `B` are parameters, uniform over the tori. -/
structure IsStepChart (L M₀ : ℕ) [NeZero L]
    (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ)
    (r B : ℝ) : Prop where
  /-- The radius is positive. -/
  pos : 0 < r
  /-- (s1) The chart is holomorphic on the ball (CMP 98 (121)–(122)). -/
  analyticOnNhd : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
    AnalyticOnNhd ℂ (fun (z : LatticeLink (ι → ZMod (L * M)) ι → A)
      (c : LatticeLink (ι → ZMod M) ι) ↦ -(I • localLog ℂ A (S M (expField z) c : A))) (ball 0 r)
  /-- (s1) The chart is bounded on the ball (gives (123) by Cauchy). -/
  norm_le : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
    ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
      ‖fun c : LatticeLink (ι → ZMod M) ι ↦ -(I • localLog ℂ A (S M (expField z) c : A))‖ ≤ B
  /-- (s1) The flat field has the flat chart. -/
  map_zero : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
    (fun c : LatticeLink (ι → ZMod M) ι ↦ -(I • localLog ℂ A (S M (expField 0) c : A))) = 0
  /-- (s1′) `log` is a right inverse of `exp` at the values of the step on the ball. -/
  exp_localLog : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
    ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r, ∀ c : LatticeLink (ι → ZMod M) ι,
      NormedSpace.exp (localLog ℂ A (S M (expField z) c : A)) = S M (expField z) c
  /-- (s2) The linear part is the line sums (CMP 98 (122), (124)–(125) at the flat background). -/
  fderiv_zero : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
    ∀ (z : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι),
      fderiv ℂ (fun (w : LatticeLink (ι → ZMod (L * M)) ι → A)
          (c' : LatticeLink (ι → ZMod M) ι) ↦ -(I • localLog ℂ A (S M (expField w) c' : A)))
          0 z c =
        ((L : ℂ) ^ Fintype.card ι)⁻¹ •
          ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
            ∑ t ∈ range L, z ⟨x + t • Pi.single c.dir 1, c.dir⟩
  /-- (s3) Two-block locality, for all fields of units (CMP 98 §D, first paragraph;
  Proposition 4). -/
  congr : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
    ∀ (W W' : LatticeLink (ι → ZMod (L * M)) ι → Aˣ) (c : LatticeLink (ι → ZMod M) ι),
      (∀ l ∈ LargeField.doubleBlockLinks L M c, W l = W' l) → S M W c = S M W' c

omit [Fintype ι] [LinearOrder ι] in
/-- **The logarithmic chart of a step** (CMP 98 (121), the function `C(V₀, A)` at `V₀ = 1`):
`stepChart S M z c = -i log S M (exp (i z)) c`, the chart read by every field of `IsStepChart`
(notation only; the fields are stated with the same expression). -/
noncomputable def stepChart {L : ℕ}
    (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ)
    (M : ℕ) (z : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι) : A :=
  -(I • localLog ℂ A (S M (expField z) c : A))

end Bundle

/-! ### The composite -/

section Tower

variable {L N K : ℕ}
  (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ)

/-- **The composite of the one-step maps along the tower** (CMP 98 (90)–(91), (127), (150) at the
flat background): on a level `i < K` the step `S` of the torus of level `i` applied to the
composite of level `i + 1`; the field itself on the finest level `K`, and `1` above it. -/
noncomputable def towerStepUnits (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → Aˣ) (i : ℕ) :
    LatticeLink (ι → ZMod (towerSize L N i)) ι → Aˣ :=
  if i < K then S (towerSize L N i) (towerStepUnits W (i + 1))
  else if h : i = K then cast (by rw [h]) W else 1
termination_by K - i

omit [Fintype ι] [LinearOrder ι] in
theorem towerStepUnits_of_lt (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → Aˣ) {i : ℕ}
    (hi : i < K) :
    towerStepUnits S W i = S (towerSize L N i) (towerStepUnits S W (i + 1)) := by
  rw [towerStepUnits, ite_eq_left hi]

omit [Fintype ι] [LinearOrder ι] in
/-- **Witness**: on the finest level the composite is the field. -/
@[simp]
theorem towerStepUnits_self (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → Aˣ) :
    towerStepUnits S W K = W := by
  rw [towerStepUnits, ite_eq_right (lt_irrefl K), dite_eq_left rfl]
  rfl

/-- **The composite of the steps of (0.4) is the carrier's tower of new averages** (CMP 98
(90)–(91) at `U = 1`): with `S M = stepNewAverageUnits F L M 1` (the new average of one step at the
flat background, built on the root average of the contours `F`), `towerStepUnits S W i` is
`towerNewAverageUnits F 1 W i` on every level `i ≤ K` (`towerNewAverageUnits_of_lt`,
`levelFieldN_one`). -/
theorem towerStepUnits_stepNewAverageUnits (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → Aˣ) {i : ℕ} (hi : i ≤ K) :
    towerStepUnits (fun M ↦ stepNewAverageUnits F L M 1) W i =
      towerNewAverageUnits F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) W i := by
  induction hi using Nat.decreasingInduction with
  | self => rw [towerStepUnits_self, towerNewAverageUnits_self]
  | of_succ i hiK ih =>
    rw [towerStepUnits_of_lt _ W hiK, towerNewAverageUnits_of_lt F 1 W hiK, ih, levelFieldN_one]
    congr 1
    funext l
    exact (map_one Unitary.toUnits).symm

/-- **The continued chart of (0.4) is the logarithm of the composite** (CMP 98 (121), (127) at
`U = 1`): on every level `i ≤ K` and for every field `Z` of the finest torus,
`towerNewCoordC F 1 i Z c = -i log towerStepUnits S (exp (i Z)) i c` with
`S M = stepNewAverageUnits F L M 1`. -/
theorem towerNewCoordC_one_eq_towerStepUnits (F : (ι → ℤ) → Finset (List (ι × Bool))) {i : ℕ}
    (hi : i ≤ K) (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
    towerNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i Z =
      fun c ↦ -(I • localLog ℂ A
        (towerStepUnits (fun M ↦ stepNewAverageUnits F L M 1) (expField Z) i c : A)) := by
  funext c
  have hU : expField Z * (Unitary.toUnits ∘
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)) = expField Z := by
    funext l
    simp
  simp only [towerNewCoordC, levelFieldN_one, hU,
    towerStepUnits_stepNewAverageUnits F (expField Z) hi]
  simp

/-- **The retained rows of (0.4) are the logarithm of the composite** (CMP 98 (121), (127) at
`U = 1`; CMP 102b (157)): for every field `Z` of the finest torus and every family of rows `R`,
`structureNewCoordC F 1 R Z (j, b) = -i log towerStepUnits S (exp (i Z)) j b` with
`S M = stepNewAverageUnits F L M 1`. So the layered chart of `TowerLayeredChart` is the chart of
the composite of the normalised steps of (0.4). -/
theorem structureNewCoordC_one_eq_towerStepUnits (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
    structureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) R Z =
      fun (j : Fin (K + 1)) (b : R j) ↦ -(I • localLog ℂ A
        (towerStepUnits (fun M ↦ stepNewAverageUnits F L M 1) (expField Z) j b : A)) := by
  funext j b
  simp only [structureNewCoordC, towerNewCoordC_one_eq_towerStepUnits F j.is_le Z]

end Tower

/-! ### The one-step bound (148) -/

namespace IsStepChart

variable {L M₀ : ℕ} [NeZero L]
  {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
  {r B : ℝ}

/-- **On the ball the step is the exponential of its chart** (from (s1′)): for a torus `M ≥ M₀`
and `‖z‖ < r`, `S M (exp (i z)) = exp (i stepChart S M z)`. -/
theorem apply_expField (hS : IsStepChart L M₀ S r B) {M : ℕ} [NeZero M] (hM : M₀ ≤ M)
    {z : LatticeLink (ι → ZMod (L * M)) ι → A} (hz : z ∈ ball 0 r) :
    S M (expField z) = expField (stepChart S M z) := by
  funext c
  refine Units.ext ?_
  rw [coe_expField, stepChart, smul_neg, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
  exact (hS.exp_localLog M hM z hz c).symm

/-- **CMP 98 (148) for a normalised step** ("following easily from general properties of the
function `C(V₀, A)`", journal p. 41): for a link `c` of a torus `M ≥ M₀` and a field `z` with
`‖z l‖ ≤ s ≤ r / 4` on the double block of `c`, the derivative of the chart of `c` at `z` differs
from the line sums by at most `(8 B / r²) s ∑_{l ∈ B(c₋) ∪ B(c₊)} ‖δ l‖` in the direction `δ`.
Proof: by (s3) the chart of `c` is unchanged when `z` is cut to the double block; Cauchy's
estimate `norm_fderiv_sub_fderiv_le_of_ball_zero` on the ball of (s1) for the cut field; the sup of
`δ` on the double block is at most the sum. -/
theorem norm_fderiv_sub_fderiv_zero_apply_le (hS : IsStepChart L M₀ S r B) {M : ℕ} [NeZero M]
    (hM : M₀ ≤ M) (c : LatticeLink (ι → ZMod M) ι) {z : LatticeLink (ι → ZMod (L * M)) ι → A}
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ r / 4)
    (hzs : ∀ l ∈ LargeField.doubleBlockLinks L M c, ‖z l‖ ≤ s)
    (δ : LatticeLink (ι → ZMod (L * M)) ι → A) :
    ‖fderiv ℂ (fun w ↦ -(I • localLog ℂ A (S M (expField w) c : A))) z δ -
        fderiv ℂ (fun w ↦ -(I • localLog ℂ A (S M (expField w) c : A))) 0 δ‖ ≤
      8 * B / r ^ 2 * s * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖δ l‖ := by
  classical
  set D := LargeField.doubleBlockLinks L M c with hD
  set P : (LatticeLink (ι → ZMod (L * M)) ι → A) →L[ℂ] (LatticeLink (ι → ZMod (L * M)) ι → A) :=
    ContinuousLinearMap.pi fun l ↦ if l ∈ D then ContinuousLinearMap.proj l else 0 with hPdef
  have hP (w : LatticeLink (ι → ZMod (L * M)) ι → A) (l : LatticeLink (ι → ZMod (L * M)) ι) :
      P w l = if l ∈ D then w l else 0 := by
    rw [hPdef, ContinuousLinearMap.pi_apply]
    split_ifs <;> rfl
  set G := fun (w : LatticeLink (ι → ZMod (L * M)) ι → A) (c' : LatticeLink (ι → ZMod M) ι) ↦
    -(I • localLog ℂ A (S M (expField w) c' : A)) with hG
  set g := fun w : LatticeLink (ι → ZMod (L * M)) ι → A ↦
    -(I • localLog ℂ A (S M (expField w) c : A)) with hg
  have hgP : g = g ∘ P := by
    funext w
    simp only [hg, Function.comp_apply]
    rw [hS.congr M hM (expField w) (expField (P w)) c fun l hl ↦ ?_]
    change expUnit (I • w l) = expUnit (I • P w l)
    rw [hP, ite_eq_left hl]
  have hr := hS.pos
  have hB : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr (hS.norm_le M hM)
  have hPz : ‖P z‖ ≤ s := (pi_norm_le_iff_of_nonneg hs0).2 fun l ↦ by
    rw [hP]
    split_ifs with h
    · exact hzs l h
    · simpa using hs0
  have hPδ : ‖P δ‖ ≤ ∑ l ∈ D, ‖δ l‖ :=
    (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)).2 fun l ↦ by
      rw [hP]
      split_ifs with h
      · exact single_le_sum (f := fun l ↦ ‖δ l‖) (fun _ _ ↦ norm_nonneg _) h
      · simpa using sum_nonneg fun l _ ↦ norm_nonneg (δ l)
  have hGan := hS.analyticOnNhd M hM
  have hgd (w : LatticeLink (ι → ZMod (L * M)) ι → A) (hw : w ∈ ball 0 r) :
      HasFDerivAt g ((ContinuousLinearMap.proj c).comp (fderiv ℂ G w)) w :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod M) ι ↦ A)
      c).hasFDerivAt.comp w (hGan w hw).differentiableAt.hasFDerivAt
  have hPzb : P z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r :=
    mem_ball_zero_iff.2 (hPz.trans_lt (by linarith))
  have hP0 : P 0 = 0 := _root_.map_zero P
  have hz : fderiv ℂ g z = ((ContinuousLinearMap.proj c).comp (fderiv ℂ G (P z))).comp P := by
    rw [hgP]
    exact ((hgd (P z) hPzb).comp z P.hasFDerivAt).fderiv
  have h0 : fderiv ℂ g 0 = ((ContinuousLinearMap.proj c).comp (fderiv ℂ G 0)).comp P := by
    rw [hgP]
    have h := (hgd (P 0) (by rw [hP0]; exact mem_ball_self hr)).comp 0 P.hasFDerivAt
    rw [hP0] at h
    exact h.fderiv
  have hcs := norm_fderiv_sub_fderiv_le_of_ball_zero hr hGan (hS.norm_le M hM) (x := P z)
    (y := 0) (by linarith) (by rw [norm_zero]; linarith)
  rw [hz, h0]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  calc ‖fderiv ℂ G (P z) (P δ) c - fderiv ℂ G 0 (P δ) c‖
      = ‖(fderiv ℂ G (P z) - fderiv ℂ G 0) (P δ) c‖ := by
        rw [_root_.sub_apply, Pi.sub_apply]
    _ ≤ ‖(fderiv ℂ G (P z) - fderiv ℂ G 0) (P δ)‖ := norm_le_pi_norm _ c
    _ ≤ ‖fderiv ℂ G (P z) - fderiv ℂ G 0‖ * ‖P δ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 8 * B / r ^ 2 * ‖P z - 0‖ * ‖P δ‖ := by gcongr
    _ ≤ 8 * B / r ^ 2 * s * ∑ l ∈ D, ‖δ l‖ := by
        rw [sub_zero]
        gcongr

end IsStepChart

end LatticeGauge
