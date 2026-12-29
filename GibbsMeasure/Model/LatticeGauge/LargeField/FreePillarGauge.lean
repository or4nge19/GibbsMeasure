/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ContourFactor
public import GibbsMeasure.Model.LatticeGauge.LargeField.ComplexTowerBranch
public import GibbsMeasure.Model.LatticeGauge.LargeField.AnalyticCoreTrivial
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepRealitySpecial
public import GibbsMeasure.Model.LatticeGauge.LargeField.OneStepGauge
public import GibbsMeasure.Mathlib.Analysis.Complex.Osgood
public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryCoveredCurvature
public import GibbsMeasure.Model.LatticeGauge.LargeField.AccumulatedTopFactor

/-!
# The gauge of a free pillar

YM3_main.tex @5d883a6: the free-node axial condition of the continuation `Φ(B) = Φ_{𝐁^♭,V₀}(B)`
at complex data (I-93-66, L39793–39795: "At real data this is the axial gauge normalization; both
sides are holomorphic, so the identity extends to complex data"; Definition I-3-95, L2466–2469).

The complex iterates are holomorphic where they are defined, reading the field on their
determining links only (YM3 L1194–1199 with I-3-55's holomorphy):

* `analyticAt_coe_complexBlockAverage_of_readLinks`: the complex branch (I-3-53) along a family
  holomorphic on the read links of `c` only, at a point of `𝒪′_c`;
* `analyticAt_coe_complexLevelAverage_of_determiningLinks`: the `k`-fold complex iterate on `c`
  along a family holomorphic on `𝖣_k(c)` only, where the iterate is defined at `c` (the carrier's
  `analyticAt_coe_complexLevelAverage` asks the iterate defined at every link of the level);
* `analyticAt_coe_finestComplexAverage`: the same for `finestComplexAverage`;
* `analyticAt_coe_pathHolonomy_units_of_pathLinks`: a transport along a family holomorphic on the
  links of its path.

The germ of the chart domain (L38826–38829; YM3-REAL's `𝒪′_c` open along the twist,
`eventually_expUnit_mul_mem_complexBlockAverageDomain`):

* `eventually_expField_mul_mem_complexBlockAverageDomain_iff` and
  `eventually_forall_expField_mul_mem_complexBlockAverageDomain_iff`: `e^{iB} V ∈ 𝒪′_c` for `B`
  near `0` (at one coarse link, at all of them) iff `V ∈ 𝒪′_c`. This discharges the premise `hV` of
  every one-step covariance theorem of `OneStepGauge` by the pointwise membership.

The free-node axial condition of `Φ(B)` at complex `B`:

* `pathHolonomy_finestComplexAverage_eq_one_of_real`: **the real-slice principle**: for a
  continuation `Φ` (`IsBackgroundContinuation`), a comb transport of the complex averages of `Φ(B)`
  that is defined on the whole row ball and equal to `1` at its real points is `1` on the ball
  (the identity theorem along the real lines, `DifferentiableOn.eqOn_of_forall_real_line`, with the
  holomorphy of `Φ` by Osgood's lemma, `DifferentiableOn.analyticAt_of_finiteDimensional`);
* `pathHolonomy_finestComplexAverage_backgroundContinuation_eq_one`: **`Φ(B) ∈ Ax°(𝐁^♭, I)` on a
  free pillar at every complex `B` of the ball**, read with the complex averages (`G = SU(2)`,
  `d ≤ 3`, the construction's one-step maps): at real `B`, `Φ(B) = U°(B)` lies in the free-node
  axial gauge for the real averages (`isFreeNodeAxial_axialCritical`), and the complex and real
  averages agree on the pillar (YM3-C r18's `coe_finestComplexAverage_eq_finestAverage_of_covered`)
  under the stage curvature bound `hsmall` on the pillar. REDUCTION to `hsmall` (at real data) and
  to the definedness `hdef` of the complex averages on the ball; `freePillarAxial_hypotheses_one`:
  their witness at the flat field.

The gauge `u_B` of the coordinates on a free pillar (I-93-66, L39775–39798; I-82-16,
L39659–39664):

* `finestComplexAverage_congr_of_mem_pillar`: the complex averages on a pillar read the field on
  the pillar only;
* `backgroundContinuation_eq_gaugeTransform_extend`: `Φ(B) = W(B)^{u_B}` on the links of `Ω₀`,
  `W(B) = e^{iη𝓗(B)} U₀`, on the bare torus (`innerExtend`, `Function.extend`);
* `norm_extend_backgroundCoordinates_sub_one_le`: `u_B^{±1}` is within `e^{s'} - 1` of `1` for a
  coordinate radius `r` with `r / (1 - r) ≤ e^{s'} - 1`;
* `extend_backgroundCoordinates_levelEmbedN_succ_eq`: **the recursion (I-3-98) for `u_B`** on a
  free pillar at complex `B`, `u_B(x) = u_B(z) 𝓜W(B)(Γ_{z,x})` (the definedness `hdef` above is
  discharged there by `finestComplexAverage_gaugeTransform_of_mem_pillar`);
* `backgroundCoordinates_gauge_eq_nodeFactor_inv_mul`: **the gauge of I-93-66**,
  `u_B(x) = v_q[U₀; η𝓗(B)](y)⁻¹ 𝒯_{W(B)}(x)` on the free pillar, so `Φ(B) = W(B)^{u(B)}` there at
  the source's `u(B)`; `coordinateRadius_hypotheses`: the witness of the radius hypotheses;
* `norm_backgroundCoordinates_gauge_le`: **the bound of (I-93-66)**, `|u_B(x)^{±1}| ≤ e^{c_u h_y}`
  on the free pillar, `c_u = (2 κ_st + d C_Q L)/(L - 1)`, with the top-factor bound of
  `AccumulatedTopFactor` (`norm_nodeFactor_sub_one_le`) under the source's proviso on the base
  curvature of the pillar; `norm_backgroundCoordinates_gauge_mul_norm_inv_lt`: at `c_u h_y ≤ 2/25`,
  `|u_B^{±1}| ≤ e^{2/25}` and `|u_B| |u_B⁻¹| < 6/5`.

The stage curvature at real data (the hypothesis `hsmall` above):
`mem_of_towerIndex_mem_levelSites_layer` (a pillar of `Λ_q` lies in `Ω_q`),
`axialCritical_mem_regularCriticalDomain` (`U° ∈ 𝔘′_k(a_orb)`) and
`norm_plaquetteHolonomy_finestAverage_axialCritical_sub_one_lt` (`hsmall` at every real datum for
`0 < a_orb ≤ c_it`, `2 a_orb ≤ ω_M`); the gauge theorems above take these numeric hypotheses.

At the coordinate radius: `norm_innerExtend_backgroundCoordinates_le` (`|𝓗(B)(l)| ≤ r` on the
domain) discharges the bound `|𝓗(B)| ≤ s` of the theorems above at `s = r`;
`norm_backgroundCoordinates_gauge_le_of_pillar` is the bound `e^{c_u h_y}` at the printed
`h_y = sup_{B^q(y)} ξ_y |𝓗(B)|` (any `s ≥ 0` bounding `|𝓗(B)|` on the pillar), and
`norm_backgroundCoordinates_gauge_mul_norm_inv_lt_of_pillar` gives `e^{2/25}` and `6/5` at the
choice `c_u ξ_y r ≤ 2/25` of the coordinate radius (`coordinateRadius_choice`: all radius
conditions are jointly satisfiable).

NOT here (owed, lgt Divergences YM3-STEP-PROGRAMME, YM3-CRITICAL-BACKGROUND): the coordinates on
the whole ball (`hcoord`: Theorem I-58-22, Lemma I-82-15; CONTINUATION-EXISTENCE). The source's
route to `h_y ≤ B^♯ r_G` through (I-93-61) is not used here.
-/

@[expose] public section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### Local holomorphy of the complex iterates -/

section Holomorphy

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Nontrivial A]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [Fintype ι] [LinearOrder ι] [Nontrivial A] in
/-- **A transport along a family holomorphic on the links of its path is holomorphic**
(`analyticAt_coe_pathHolonomy_units` at the family frozen off the path, `pathHolonomy_congr`). -/
theorem analyticAt_coe_pathHolonomy_units_of_pathLinks {X : Type*} [AddCommGroup X]
    (e : ι → X) (G : E → LatticeLink X ι → Aˣ) {p : E} (x : X) (w : List (ι × Bool))
    (hG : ∀ l ∈ pathLinks e x w, AnalyticAt ℂ (fun q ↦ (G q l : A)) p) :
    AnalyticAt ℂ (fun q ↦ ((pathHolonomy e (G q) x w : Aˣ) : A)) p := by
  classical
  let G' : E → LatticeLink X ι → Aˣ := fun q l ↦ if l ∈ pathLinks e x w then G q l else 1
  have hG' : ∀ l, AnalyticAt ℂ (fun q ↦ (G' q l : A)) p := fun l ↦ by
    by_cases hl : l ∈ pathLinks e x w
    · simpa only [G', hl, ↓reduceIte] using hG l hl
    · simpa only [G', hl, ↓reduceIte] using analyticAt_const
  refine (analyticAt_coe_pathHolonomy_units e hG' x w).congr (Eventually.of_forall fun q ↦ ?_)
  exact congrArg Units.val (pathHolonomy_congr fun l hl ↦ by simp only [G', hl, ↓reduceIte])

variable {L N : ℕ}

/-- **The complex branch is holomorphic along a family holomorphic on its read links** (YM3
I-3-55: the value on `c` depends only on `U|_{P_c}` and is holomorphic there): at a point of
`𝒪′_c` (`analyticAt_coe_complexBlockAverage` at the family frozen off the read links,
`complexBlockAverage_congr_of_readLinks`). -/
theorem analyticAt_coe_complexBlockAverage_of_readLinks
    (G : E → LatticeLink (ι → ZMod (L * N)) ι → Aˣ) {p : E} {c : LatticeLink (ι → ZMod N) ι}
    (hG : ∀ l ∈ blockAverageReadLinks L N c, AnalyticAt ℂ (fun q ↦ (G q l : A)) p)
    (hU : G p ∈ complexBlockAverageDomain A L N c) :
    AnalyticAt ℂ (fun q ↦ ((complexBlockAverage L N (G q) c : Aˣ) : A)) p := by
  classical
  let G' : E → LatticeLink (ι → ZMod (L * N)) ι → Aˣ := fun q l ↦
    if l ∈ blockAverageReadLinks L N c then G q l else G p l
  have hG' : ∀ l, AnalyticAt ℂ (fun q ↦ (G' q l : A)) p := fun l ↦ by
    by_cases hl : l ∈ blockAverageReadLinks L N c
    · simpa only [G', hl, ↓reduceIte] using hG l hl
    · simpa only [G', hl, ↓reduceIte] using analyticAt_const
  have hp : G' p = G p := funext fun l ↦ by
    by_cases hl : l ∈ blockAverageReadLinks L N c <;> simp only [G', hl, ↓reduceIte]
  refine (analyticAt_coe_complexBlockAverage G' hG' (hp ▸ hU)).congr
    (Eventually.of_forall fun q ↦ ?_)
  exact congrArg Units.val (complexBlockAverage_congr_of_readLinks fun l hl ↦ by
    simp only [G', hl, ↓reduceIte])

variable [NeZero L] [NeZero N]

/-- **The `k`-fold complex iterate on a link is holomorphic along a family holomorphic on its
determining links** (YM3 L1194–1199, L1219–1230 with I-3-55's holomorphy at every step): at a point
where the iterate is defined at `c` (`complexLevelAverageDefined`); each step reads the read links
of a link of `𝖣_k(c)`, which lie in `𝖣_{k+1}(c)`
(`mem_determiningLinks_succ_of_mem_blockAverageReadLinks`). -/
theorem analyticAt_coe_complexLevelAverage_of_determiningLinks (m : ℕ) : ∀ (k : ℕ)
    (U : E → LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → Aˣ) {p : E}
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι},
    (∀ l ∈ determiningLinks L N m k c, AnalyticAt ℂ (fun q ↦ (U q l : A)) p) →
    complexLevelAverageDefined A L N m k (U p) c →
    AnalyticAt ℂ (fun q ↦ (complexLevelAverage L N m k (U q) c : A)) p
  | 0, _, _, c, hU, _ => hU c (mem_determiningLinks.2
      ⟨Or.inl (towerIndex_self (k := m) c.site), Or.inr (towerIndex_self (k := m) _)⟩)
  | k + 1, U, _, c, hU, hdef => by
    obtain ⟨h₁, h₂⟩ := (complexLevelAverageDefined_succ m k _ c).1 hdef
    exact analyticAt_coe_complexLevelAverage_of_determiningLinks m k
      (fun q ↦ complexBlockAverage L (towerSize L N (m + k)) (U q))
      (fun l' hl' ↦ analyticAt_coe_complexBlockAverage_of_readLinks U
        (fun l hl ↦ hU l (LargeField.mem_determiningLinks_succ_of_mem_blockAverageReadLinks
          m k hl' hl)) (h₁ l' hl')) h₂

end Holomorphy

namespace LargeField

section FinestHolomorphy

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {L N K : ℕ} [NeZero L] [NeZero N] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The complex average on level `i` is holomorphic** along a family of finest fields with
holomorphic links, at a point where it is defined at the link `c`
(`analyticAt_coe_complexLevelAverage_of_determiningLinks`). -/
theorem analyticAt_coe_finestComplexAverage {i : ℕ}
    (W : E → LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ) {p : E}
    (hW : ∀ l, AnalyticAt ℂ (fun q ↦ (W q l : Matrix n n ℂ)) p)
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hdef : finestComplexAverageDefined L N K i (W p) c) :
    AnalyticAt ℂ (fun q ↦ (finestComplexAverage L N K i (W q) c : Matrix n n ℂ)) p := by
  by_cases hi : i ≤ K
  · obtain ⟨k, rfl⟩ : ∃ k, K = i + k := ⟨K - i, by omega⟩
    simp only [finestComplexAverage, finestComplexAverageDefined, hi, ↓reduceDIte] at hdef ⊢
    have gen : ∀ (k' : ℕ), k = k' → ∀ (e : (LatticeLink (ι → ZMod (towerSize L N (i + k))) ι →
        (Matrix n n ℂ)ˣ) = (LatticeLink (ι → ZMod (towerSize L N (i + k'))) ι →
          (Matrix n n ℂ)ˣ)),
        complexLevelAverageDefined (Matrix n n ℂ) L N i k' (cast e (W p)) c →
        AnalyticAt ℂ (fun q ↦ (complexLevelAverage L N i k' (cast e (W q)) c : Matrix n n ℂ))
          p := by
      rintro k' rfl e hd
      simp only [cast_eq] at hd ⊢
      exact analyticAt_coe_complexLevelAverage_of_determiningLinks i k W (fun l _ ↦ hW l) hd
    exact gen (i + k - i) (by omega) _ hdef
  · simp only [finestComplexAverage, hi, ↓reduceDIte]
    exact analyticAt_const

end FinestHolomorphy

/-! ### The germ of the chart domain -/

section Germ

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- **The germ of the chart domain at one coarse link is the membership of the field** (YM3
L38826–38829): `e^{iB} V ∈ 𝒪′_c` for `B` near `0` iff `V ∈ 𝒪′_c` (YM3-REAL's
`eventually_expUnit_mul_mem_complexBlockAverageDomain`; at `B = 0`, `expField_zero_form_mul`).
It discharges the premise `hV` of `oneStepDerivative_gaugeTransform_apply` and
`pivotCoefficient_gaugeTransform` (OneStepGauge). -/
theorem eventually_expField_mul_mem_complexBlockAverageDomain_iff
    {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {c : LatticeLink (ι → ZMod N) ι} :
    (∀ᶠ B in 𝓝 (0 : Form ι n (ι → ZMod (L * N))),
      expField (fun l ↦ (B l : Matrix n n ℂ)) * V ∈
        complexBlockAverageDomain (Matrix n n ℂ) L N c) ↔
      V ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c := by
  refine ⟨fun h ↦ ?_, fun h ↦ eventually_expUnit_mul_mem_complexBlockAverageDomain V h⟩
  have h0 := h.self_of_nhds
  rwa [expField_zero_form_mul] at h0

/-- **The germ of the chart domain is the membership of the field at every coarse link** (YM3
L38826–38829, L31335–31336): `e^{iB} V ∈ 𝒪′_c` at every coarse link for `B` near `0` iff
`V ∈ 𝒪′_c` at every coarse link (finitely many). It discharges the premise `hV` of
`eventually_oneStepConstraint_gaugeTransform`, `oneStepDerivative_gaugeTransform`,
`pivotInverse_gaugeTransform`, `pivotRightInverse_gaugeTransform`,
`pivotElimination_gaugeTransform`, `oneStepSecondDerivative_gaugeTransform`,
`pivotSecondCorrection_gaugeTransform`, `contourDerivative_gaugeTransform`,
`contourGaugeForm_gaugeTransform` and `fluctuationFormOn_gaugeTransform` (OneStepGauge), and the
germ clause of `stepFieldDefined` (RegionalFormGauge). -/
theorem eventually_forall_expField_mul_mem_complexBlockAverageDomain_iff
    {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} :
    (∀ᶠ B in 𝓝 (0 : Form ι n (ι → ZMod (L * N))), ∀ c,
      expField (fun l ↦ (B l : Matrix n n ℂ)) * V ∈
        complexBlockAverageDomain (Matrix n n ℂ) L N c) ↔
      ∀ c, V ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c := by
  rw [eventually_all]
  exact forall_congr' fun _ ↦ eventually_expField_mul_mem_complexBlockAverageDomain_iff

end Germ

/-! ### The free-node axial condition of `Φ(B)` at complex `B` -/

section RealSlice

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The real-slice principle for the comb transports of `Φ(B)`** (YM3 L39793–39795: "At real
data this is the axial gauge normalization; both sides are holomorphic, so the identity extends to
complex data"): for a continuation `Φ` of the axial critical representative
(`IsBackgroundContinuation`), if the complex averages of `Φ(B)` on level `i` are defined on the
links of a path for every `B` of the row ball, the transport of these averages along the path is
holomorphic on the ball (Osgood's lemma for `Φ`, `analyticAt_coe_finestComplexAverage`); if it is
`1` at the real points of the ball, it is `1` on the ball (the identity theorem along the real line
through the real part of `B`, `DifferentiableOn.eqOn_of_forall_real_line`). -/
theorem pathHolonomy_finestComplexAverage_eq_one_of_real {o : List ι}
    {Ω : ℕ → Finset (BareSite ι L N K)}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} {aorb rG : ℝ}
    {V₀ : RealDatum n (reducedRows L N K Ω)}
    {Φ : RowField n (reducedRows L N K Ω) → LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ}
    (hΦ : IsBackgroundContinuation L N K o Ω A aorb rG V₀ Φ) {i : ℕ}
    (z : ι → ZMod (towerSize L N i)) (w : List (ι × Bool))
    (hdef : ∀ B ∈ Metric.ball (0 : RowField n (reducedRows L N K Ω)) rG,
      ∀ c ∈ pathLinks (Pi.single · 1) z w, finestComplexAverageDefined L N K i (Φ B) c)
    (hreal : ∀ B : RowIndex (reducedRows L N K Ω) → Matrix.tracelessSelfAdjoint n,
      rowFieldOfReal B ∈ Metric.ball (0 : RowField n (reducedRows L N K Ω)) rG →
      pathHolonomy (Pi.single · 1) (finestComplexAverage L N K i (Φ (rowFieldOfReal B))) z w = 1) :
    ∀ B ∈ Metric.ball (0 : RowField n (reducedRows L N K Ω)) rG,
      pathHolonomy (Pi.single · 1) (finestComplexAverage L N K i (Φ B)) z w = 1 := by
  intro B hB
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.complete ℂ _
  have hΦa : ∀ q ∈ Metric.ball (0 : RowField n (reducedRows L N K Ω)) rG,
      ∀ l, AnalyticAt ℂ (fun q ↦ (Φ q l : Matrix n n ℂ)) q := fun q hq l ↦
    ((ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (BareSite ι L N K) ι ↦ Matrix n n ℂ) l).analyticAt _).comp
        (hΦ.1.analyticAt_of_finiteDimensional (Metric.isOpen_ball.mem_nhds hq))
  have hg : DifferentiableOn ℂ (fun q ↦ ((pathHolonomy (Pi.single · 1)
      (finestComplexAverage L N K i (Φ q)) z w : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))
      (Metric.ball 0 rG) := fun q hq ↦
    (analyticAt_coe_pathHolonomy_units_of_pathLinks (Pi.single · 1)
      (fun q ↦ finestComplexAverage L N K i (Φ q)) z w fun c hc ↦
        analyticAt_coe_finestComplexAverage Φ (hΦa q hq) (hdef q hq c hc)).differentiableAt
      |>.differentiableWithinAt
  obtain ⟨X, Y, hXY, hX⟩ := exists_rowFieldOfReal_add_I_smul B
  have hx : rowFieldOfReal X ∈ Metric.ball (0 : RowField n (reducedRows L N K Ω)) rG := by
    rw [mem_ball_zero_iff] at hB ⊢
    exact hX.trans_lt hB
  have hz : rowFieldOfReal X + Complex.I • rowFieldOfReal Y ∈
      Metric.ball (0 : RowField n (reducedRows L N K Ω)) rG := by
    rw [hXY]
    exact hB
  have key := hg.eqOn_of_forall_real_line (differentiableOn_const (1 : Matrix n n ℂ))
    Metric.isOpen_ball (convex_ball 0 rG) hx (fun t ht ↦ by
      rw [rowFieldOfReal_add_ofReal_smul] at ht ⊢
      rw [hreal _ ht, Units.val_one]) hz
  rw [hXY] at key
  exact Units.ext key

end RealSlice

section FreePillar

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The axial critical representative is in the free-node axial gauge** `Ax°(𝐁^♭, I)` (YM3
Theorem I-58-22, L30247–30262): on its domain by its defining conditions
(`isAxialCritical_axialCritical`), off it as the flat field (`isFreeNodeAxial_self`). -/
theorem isFreeNodeAxial_axialCritical {n : Type*} [Fintype n] [DecidableEq n] {L N K : ℕ}
    [NeZero L] [NeZero N] (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) (aorb : ℝ)
    (V : RealDatum n (reducedRows L N K Ω)) :
    IsFreeNodeAxial L N K o Ω (reducedRows L N K Ω) A 1 (axialCritical L N K o Ω A aorb V) := by
  by_cases h : axialCriticalDefined L N K o Ω A aorb V
  · exact (isAxialCritical_axialCritical h).2.2.2
  · rw [axialCritical_of_not h]
    exact isFreeNodeAxial_self o Ω _ A 1

variable (D : ConstructionData ι (Fin 2)) [NeZero D.L] {N K : ℕ} [NeZero N]

/-- **`Φ(B) ∈ Ax°(𝐁^♭, I)` on a free pillar at complex `B`** (YM3 I-93-66, L39793–39795: "At real
data this is the axial gauge normalization; both sides are holomorphic, so the identity extends to
complex data"; Definition I-3-95, L2466–2469, at `U₀ = I`; `G = SU(2)`, `d ≤ 3`, the
construction's one-step maps `stepMean`): for a continuation `Φ` (`IsBackgroundContinuation`) and
a free pillar `B^q(y)` of `𝐁^♭ = reducedRows Ω` (`y ∈ Λ_q`, carrier level `i₀`, no node other
than its top), at every `B` of the row ball and every site `x ≠ z(x)` of a level `j + 1 > i₀` of
the pillar, the transport of the complex averages of `Φ(B)` along the comb `Γ_{z,x}` is `1`
(the complex average of `I` is `I`). REDUCTION to: `hsmall`, at every real `B` of the ball the
real averages of `U°(B)` have every plaquette covered by the pillar in the small-field set of
the step mean (the hypothesis of the branch identification
`coe_finestComplexAverage_eq_finestAverage_of_covered`, L38821–38822 "for real arguments the
complex and real means coincide at each stage"; the tower curvature estimate
`norm_plaquetteHolonomy_finestAverage_sub_one_lt_of_covered` gives it from bare curvature
bounds on the pillar); and `hdef`, the complex averages of `Φ(B)` are defined on the comb links
for every `B` of the ball (the source's choice of `r_G`, L39792–39793: "every contour logarithm
stays in its domain"). Proof: `pathHolonomy_finestComplexAverage_eq_one_of_real`; at real `B`,
`Φ(B) = U°(B)` (`IsBackgroundContinuation`), the comb links lie in the pillar
(`towerIndex_eq_of_mem_pathLinks_axialWord`), the complex averages are the real ones there,
and `U°(B) ∈ Ax°(𝐁^♭, I)` for the real averages (`isFreeNodeAxial_axialCritical`,
`freeBranch_of_mem_pillar`; the real averages of `I` are `I`). -/
theorem pathHolonomy_finestComplexAverage_backgroundContinuation_eq_one
    (hd : Fintype.card ι ≤ 3) {o : List ι} (ho : o.Nodup) {Ω : ℕ → Finset (BareSite ι D.L N K)}
    {aorb rG : ℝ} {V₀ : RealDatum (Fin 2) (reducedRows D.L N K Ω)}
    {Φ : RowField (Fin 2) (reducedRows D.L N K Ω) → LatticeLink (BareSite ι D.L N K) ι →
      (Matrix (Fin 2) (Fin 2) ℂ)ˣ}
    (hΦ : IsBackgroundContinuation D.L N K o Ω (stepMean D N) aorb rG V₀ Φ) {i₀ : ℕ}
    {y : ι → ZMod (towerSize D.L N i₀)} (hy : y ∈ levelSites D.L N K Ω i₀)
    (hfree : ∀ x : BareSite ι D.L N K, towerIndex D.L N K i₀ x = y →
      x ∈ rowNodes D.L N K (reducedRows D.L N K Ω) → x = levelEmbedN D.L N K i₀ y)
    (hsmall : ∀ B : RowIndex (reducedRows D.L N K Ω) → Matrix.tracelessSelfAdjoint (Fin 2),
      rowFieldOfReal B ∈ Metric.ball (0 : RowField (Fin 2) (reducedRows D.L N K Ω)) rG →
      ∀ i, i₀ ≤ i → i + 1 ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize D.L N (i + 1))) ι,
        (∀ y' ∈ p.corners (Pi.single · 1), ∀ x, towerIndex D.L N K (i + 1) x = y' →
          towerIndex D.L N K i₀ x = y) →
        ‖((plaquetteHolonomy (Pi.single · 1) (fun b ↦ finestAverage D.L N (i + 1)
            (axialCritical D.L N K o Ω (stepMean D N) aorb (realRowExp V₀ B)) b (stepMean D N))
              p : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ <
          meanThreshold D.L)
    (hdef : ∀ B ∈ Metric.ball (0 : RowField (Fin 2) (reducedRows D.L N K Ω)) rG,
      ∀ j, i₀ ≤ j → j < K → ∀ x : ι → ZMod (towerSize D.L N (j + 1)),
      towerIndex D.L N (j + 1) i₀ x = y →
      ∀ c ∈ pathLinks (Pi.single · 1)
        (torusBlockCenter D.L (towerSize D.L N j) (torusBlockIndex D.L (towerSize D.L N j) x))
        (axialWord o (torusBlockOffset D.L (towerSize D.L N j) x)),
      finestComplexAverageDefined D.L N K (j + 1) (Φ B) c) :
    ∀ B ∈ Metric.ball (0 : RowField (Fin 2) (reducedRows D.L N K Ω)) rG,
      ∀ j, i₀ ≤ j → j < K → ∀ x : ι → ZMod (towerSize D.L N (j + 1)),
      towerIndex D.L N (j + 1) i₀ x = y →
      x ≠ torusBlockCenter D.L (towerSize D.L N j) (torusBlockIndex D.L (towerSize D.L N j) x) →
      pathHolonomy (Pi.single · 1) (finestComplexAverage D.L N K (j + 1) (Φ B))
        (torusBlockCenter D.L (towerSize D.L N j) (torusBlockIndex D.L (towerSize D.L N j) x))
        (axialWord o (torusBlockOffset D.L (towerSize D.L N j) x)) = 1 := by
  intro B hB j hj hjK x hx hc
  refine pathHolonomy_finestComplexAverage_eq_one_of_real hΦ (i := j + 1)
    (torusBlockCenter D.L (towerSize D.L N j) (torusBlockIndex D.L (towerSize D.L N j) x))
    (axialWord o (torusBlockOffset D.L (towerSize D.L N j) x))
    (fun B hB ↦ hdef B hB j hj hjK x hx) (fun Br hBr ↦ ?_) B hB
  have hax := isFreeNodeAxial_axialCritical o Ω (stepMean D N) aorb (realRowExp V₀ Br) j hjK x
    (freeBranch_of_mem_pillar hj hjK hy hfree hx hc).1
    (freeBranch_of_mem_pillar hj hjK hy hfree hx hc).2
  have hreal := hΦ.2.2 Br hBr
  have hsm := hsmall Br hBr
  obtain ⟨U, hU⟩ : ∃ U, axialCritical D.L N K o Ω (stepMean D N) aorb (realRowExp V₀ Br) = U :=
    ⟨_, rfl⟩
  rw [hU] at hax hreal hsm
  obtain ⟨φ, hφ⟩ : ∃ φ : Matrix.specialUnitaryGroup (Fin 2) ℂ →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
      φ = Unitary.toUnits.comp Matrix.specialUnitaryGroup.toUnitary := ⟨_, rfl⟩
  have hφg : ∀ g, (φ g : Matrix (Fin 2) (Fin 2) ℂ) = g := fun g ↦ by
    rw [hφ]
    exact coe_toUnits_toUnitary g
  have hΦr : Φ (rowFieldOfReal Br) =
      fun l ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U l)) :=
    funext fun l ↦ Units.ext ((hreal l).trans (coe_toUnits_toUnitary (U l)).symm)
  have hbr : ∀ c ∈ pathLinks (Pi.single · 1)
      (torusBlockCenter D.L (towerSize D.L N j) (torusBlockIndex D.L (towerSize D.L N j) x))
      (axialWord o (torusBlockOffset D.L (towerSize D.L N j) x)),
      finestComplexAverage D.L N K (j + 1) (Φ (rowFieldOfReal Br)) c =
        φ (finestAverage D.L N (j + 1) U c (stepMean D N)) := by
    intro c hc'
    obtain ⟨hc₁, hc₂⟩ := towerIndex_eq_of_mem_pathLinks_axialWord ho hj hx hc'
    refine Units.ext ?_
    rw [hΦr]
    refine (coe_finestComplexAverage_eq_finestAverage_of_covered D hd U
      (Z := {x' | towerIndex D.L N K i₀ x' = y}) (i₀ := j + 1)
      (fun i hi hiK p hp ↦ hsm i (by omega) hiK p hp) (K - (j + 1)) (j + 1)
      (by omega) le_rfl c (fun x' hx' ↦ ?_)).trans (hφg _).symm
    change towerIndex D.L N K i₀ x' = y
    rw [← towerIndex_towerIndex (by omega : i₀ ≤ j + 1) (by omega : j + 1 ≤ K) x']
    rcases hx' with h | h <;> rw [h]
    exacts [hc₁, hc₂]
  have h1 : (fun b ↦ finestAverage D.L N (j + 1) (1 : LevelField ι (Fin 2) D.L N K) b
      (stepMean D N)) = 1 := funext fun b ↦ D.finestAverage_stepMean_one (j + 1) b
  refine (pathHolonomy_congr hbr).trans ((map_pathHolonomy _ φ _ _).symm.trans
    ((congrArg φ hax).trans ?_))
  rw [h1]
  exact (congrArg φ (pathHolonomy_one _ _ _)).trans (map_one φ)

/-- **Witness of the analytic hypotheses at the flat field**: the real averages of `U° = I` have
every plaquette in the small-field set of the step mean (`‖I - I‖ = 0 < ω_M`), and the complex
averages of `Φ(B) = I` are defined at every link (`finestComplexAverageDefined_one`). -/
theorem freePillarAxial_hypotheses_one (i : ℕ) :
    (∀ p : LatticePlaquette (ι → ZMod (towerSize D.L N (i + 1))) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun b ↦ finestAverage D.L N (i + 1)
          (1 : LevelField ι (Fin 2) D.L N K) b (stepMean D N)) p :
            Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ <
        meanThreshold D.L) ∧
      ∀ c : LatticeLink (ι → ZMod (towerSize D.L N (i + 1))) ι,
        finestComplexAverageDefined D.L N K (i + 1)
          (1 : LatticeLink (ι → ZMod (towerSize D.L N K)) ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ) c := by
  have h1 : (fun b ↦ finestAverage D.L N (i + 1) (1 : LevelField ι (Fin 2) D.L N K) b
      (stepMean D N)) = 1 := funext fun b ↦ D.finestAverage_stepMean_one (i + 1) b
  refine ⟨fun p ↦ ?_, fun c ↦ finestComplexAverageDefined_one (i + 1) c⟩
  rw [h1]
  simpa [plaquetteHolonomy, squareHolonomy] using
    meanThreshold_pos (Nat.one_le_iff_ne_zero.2 (NeZero.ne D.L))

end FreePillar

/-! ### The gauge `u_B` on a free pillar (I-93-66) -/

section Coordinates

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

/-- **The complex averages on a pillar read the field on the pillar** (YM3 L1194–1199, proof of
I-3-96 L2550–2554): two finest fields equal on the links with both end points in the pillar of a
site `y` of level `i₀` have the same complex average, and the same domain, at every link of a
level `i ≥ i₀` with both end points in the pillar (`finestComplexAverage_congr`). -/
theorem finestComplexAverage_congr_of_mem_pillar {i₀ : ℕ} {y : ι → ZMod (towerSize L N i₀)}
    {W W' : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ}
    (hW : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, towerIndex L N K i₀ l.site = y →
      towerIndex L N K i₀ (l.site + Pi.single l.dir 1) = y → W l = W' l) {i : ℕ} (hi : i₀ ≤ i)
    (hiK : i ≤ K) {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hc₁ : towerIndex L N i i₀ c.site = y)
    (hc₂ : towerIndex L N i i₀ (c.site + Pi.single c.dir 1) = y) :
    finestComplexAverage L N K i W c = finestComplexAverage L N K i W' c ∧
      (finestComplexAverageDefined L N K i W c ↔ finestComplexAverageDefined L N K i W' c) := by
  have e : ∀ v' : ι → ZMod (towerSize L N K), (towerIndex L N K i v' = c.site ∨
      towerIndex L N K i v' = c.site + Pi.single c.dir 1) → towerIndex L N K i₀ v' = y := by
    intro v' hv'
    rw [← towerIndex_towerIndex hi hiK v']
    rcases hv' with hv' | hv' <;> rw [hv']
    exacts [hc₁, hc₂]
  exact finestComplexAverage_congr hiK fun l h₁ h₂ ↦ hW l (e _ h₁) (e _ h₂)

/-- **`Φ(B) = W(B)^{u_B}` on the links of `Ω₀`** (I-82-16, L39659–39664, read on the bare torus;
YM3's `U^u(⟨x, y⟩) = u(x) U u(y)⁻¹`, L511–514): on the domain of the coordinates, at every link with
both end points in `Ω₀`, the continuation is the gauge transform of `W(B) = e^{iη𝓗(B)} U₀`
(`𝓗(B)` extended by zero, `innerExtend`) by `u_B` extended by `1` off `Ω₀` (`Function.extend`)
(`backgroundCoordinates_spec`). -/
theorem backgroundContinuation_eq_gaugeTransform_extend {o : List ι}
    {Ω : ℕ → Finset (BareSite ι L N K)}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} {aorb rG r : ℝ}
    {V₀ : RealDatum n (reducedRows L N K Ω)} {B : RowField n (reducedRows L N K Ω)}
    (h : backgroundCoordinatesDefined L N K o Ω A aorb rG r V₀ B)
    {l : LatticeLink (BareSite ι L N K) ι} (h₁ : l.site ∈ Ω 0)
    (h₂ : l.site + Pi.single l.dir 1 ∈ Ω 0) :
    backgroundContinuation L N K o Ω A aorb rG V₀ B l =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Function.extend Subtype.val (backgroundCoordinates L N K o Ω A aorb rG r V₀ B).2.1 1)
        (expField (fun l ↦ ((((levelSpacing L K : ℝ) : ℂ) • innerExtend n (Pi.single · 1) (Ω 0)
          (backgroundCoordinates L N K o Ω A aorb rG r V₀ B).1) l : Matrix n n ℂ)) *
          axialReference L N K o Ω A aorb V₀) l := by
  have hb : l ∈ innerBonds (Pi.single · 1) (Ω 0) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁, h₂⟩
  have e₁ : Function.extend Subtype.val (backgroundCoordinates L N K o Ω A aorb rG r V₀ B).2.1 1
      l.site = (backgroundCoordinates L N K o Ω A aorb rG r V₀ B).2.1 ⟨l.site, h₁⟩ :=
    Subtype.val_injective.extend_apply _ _ ⟨l.site, h₁⟩
  have e₂ : Function.extend Subtype.val (backgroundCoordinates L N K o Ω A aorb rG r V₀ B).2.1 1
      (LatticeLink.target (Pi.single · 1) l) =
        (backgroundCoordinates L N K o Ω A aorb rG r V₀ B).2.1 ⟨l.site + Pi.single l.dir 1, h₂⟩ :=
    Subtype.val_injective.extend_apply _ _ ⟨_, h₂⟩
  have e₃ : expField (fun l ↦ ((((levelSpacing L K : ℝ) : ℂ) • innerExtend n (Pi.single · 1)
      (Ω 0) (backgroundCoordinates L N K o Ω A aorb rG r V₀ B).1) l : Matrix n n ℂ)) l =
        expUnit (Complex.I • (((levelSpacing L K : ℝ) : ℂ) •
          ((backgroundCoordinates L N K o Ω A aorb rG r V₀ B).1 ⟨l, hb⟩ : Matrix n n ℂ))) := by
    simp only [expField, Pi.smul_apply, innerExtend_apply_of_mem _ _ hb, Submodule.coe_smul]
  refine ((backgroundCoordinates_spec L N K h).1 ⟨l, hb⟩).trans ?_
  rw [gaugeTransform_apply, gaugeTransform_apply, e₁, e₂, Pi.mul_apply, e₃]
  rfl

/-- **`u_B` extended by `1` is within `e^{s'} - 1` of `1`, with its inverse** (the coordinate
ball of Theorem I-58-22, `sup_x |h(x) - I| < r`, `IsBackgroundCoordinates`): if `r < 1` and
`r / (1 - r) ≤ e^{s'} - 1` (`Units.norm_inv_sub_one_le`). -/
theorem norm_extend_backgroundCoordinates_sub_one_le [Nonempty n] {o : List ι}
    {Ω : ℕ → Finset (BareSite ι L N K)}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} {aorb rG r : ℝ}
    {V₀ : RealDatum n (reducedRows L N K Ω)} {B : RowField n (reducedRows L N K Ω)}
    (h : backgroundCoordinatesDefined L N K o Ω A aorb rG r V₀ B) {s' : ℝ} (hs' : 0 ≤ s')
    (hr : r < 1) (hrs : r / (1 - r) ≤ Real.exp s' - 1) (x : BareSite ι L N K) :
    ‖((Function.extend Subtype.val (backgroundCoordinates L N K o Ω A aorb rG r V₀ B).2.1 1 x :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ Real.exp s' - 1 ∧
      ‖(↑(Function.extend Subtype.val (backgroundCoordinates L N K o Ω A aorb rG r V₀ B).2.1 1
        x)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s' - 1 := by
  have h0 : 0 ≤ Real.exp s' - 1 := by
    have := Real.add_one_le_exp s'
    linarith
  by_cases hx : x ∈ Ω 0
  · have e : Function.extend Subtype.val (backgroundCoordinates L N K o Ω A aorb rG r V₀ B).2.1 1
        x = (backgroundCoordinates L N K o Ω A aorb rG r V₀ B).2.1 ⟨x, hx⟩ :=
      Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩
    rw [e]
    have hu := (isBackgroundCoordinates_backgroundCoordinates L N K h).2.1 ⟨x, hx⟩
    have hr0 : 0 ≤ r := (norm_nonneg _).trans hu.le
    have hrr : r ≤ r / (1 - r) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    exact ⟨hu.le.trans (hrr.trans hrs), (Units.norm_inv_sub_one_le _ hu.le hr).trans hrs⟩
  · have e : Function.extend Subtype.val (backgroundCoordinates L N K o Ω A aorb rG r V₀ B).2.1 1
        x = 1 := Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ hx (ha ▸ a.2)
    rw [e]
    simpa using h0

/-- **The canonical potential lies in the coordinate ball at every bond** (the clause `‖𝓗(B)‖ < r`
of `IsBackgroundCoordinates`, read on the bare torus through the zero extension `innerExtend`): on
the domain, `|𝓗(B)(l)| ≤ r` at every link `l`. -/
theorem norm_innerExtend_backgroundCoordinates_le {o : List ι}
    {Ω : ℕ → Finset (BareSite ι L N K)}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} {aorb rG r : ℝ}
    {V₀ : RealDatum n (reducedRows L N K Ω)} {B : RowField n (reducedRows L N K Ω)}
    (h : backgroundCoordinatesDefined L N K o Ω A aorb rG r V₀ B)
    (l : LatticeLink (BareSite ι L N K) ι) :
    ‖innerExtend n (Pi.single · 1) (Ω 0)
      (backgroundCoordinates L N K o Ω A aorb rG r V₀ B).1 l‖ ≤ r := by
  have hA := (isBackgroundCoordinates_backgroundCoordinates L N K h).1
  by_cases hl : l ∈ innerBonds (Pi.single · 1) (Ω 0)
  · rw [innerExtend_apply_of_mem _ _ hl]
    exact (norm_le_pi_norm _ _).trans hA.le
  · rw [innerExtend_apply_of_notMem _ _ hl, norm_zero]
    exact (norm_nonneg _).trans hA.le

end Coordinates

section Regularity

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [LinearOrder ι] in
/-- **The pillar of a site of `Λ_q` lies in `Ω_q`** (YM3 proof of Proposition I-3-96, L2525–2531:
"the bare sites in the cube centered at `x_j ∈ 𝕋^{(j)}` form `B^j(x_j)`", the regions `Ω_j` being
unions of partition cubes of level `j`): for a separated sequence, a bare site whose block of
level `m` is a site of `Λ_{K-m}` lies in `Ω_{K-m}` (a site of the block has layer `K - m`,
`mem_of_towerIndex_eq_of_isSeparatedTower`). -/
theorem mem_of_towerIndex_mem_levelSites_layer {L N K 𝔐 R₁ : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (BareSite ι L N K)} (hΩ : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω)
    {m : ℕ} (hm : m ≤ K) {y : BareSite ι L N K}
    (hy : towerIndex L N K m y ∈ levelSites L N K Ω m) : y ∈ Ω (K - m) := by
  obtain ⟨x₀, hx₀f, hx₀e⟩ := Finset.mem_image.1 hy
  obtain ⟨hx₀0, hx₀l⟩ := Finset.mem_filter.1 hx₀f
  have hx₀ : x₀ ∈ Ω (K - m) := by
    rcases Nat.eq_zero_or_pos (K - m) with h0 | h0
    · rw [h0]
      exact hx₀0
    · exact (Multiscale.mem_iff_le_layer (fun j _ hj ↦ hΩ.1 j hj) h0 (Nat.sub_le K m)).2
        hx₀l.ge
  exact mem_of_towerIndex_eq_of_isSeparatedTower hΩ hm (Nat.sub_le K m) le_rfl hx₀e.symm hx₀

/-- **The axial critical representative lies in `𝔘′_k(a_orb)`** (YM3 Theorem I-58-22,
L30247–30262): on its domain by its defining conditions, off it as the flat field
(`one_mem_regularCriticalDomain`, `a_orb > 0`). -/
theorem axialCritical_mem_regularCriticalDomain {n : Type*} [Fintype n] [DecidableEq n]
    {L N K : ℕ} [NeZero L] [NeZero N] (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) {aorb : ℝ} (haorb : 0 < aorb)
    (V : RealDatum n (reducedRows L N K Ω)) :
    axialCritical L N K o Ω A aorb V ∈ regularCriticalDomain L N K Ω aorb := by
  by_cases h : axialCriticalDefined L N K o Ω A aorb V
  · exact (isAxialCritical_axialCritical h).2.2.1
  · rw [axialCritical_of_not h]
    exact one_mem_regularCriticalDomain Ω haorb

variable (D : ConstructionData ι (Fin 2)) [NeZero D.L] {N K : ℕ} [NeZero N]

/-- **The stage curvature of `U°` on a pillar** (YM3 L39640–39642: "decrease the regularity
threshold … so that the canonical background belongs to the natural regular-pair class"; the
local curvature iteration of the proof of (II-5-41), L34042–34065): for a separated sequence, a
site `y ∈ Λ_q` (carrier level `i₀`) and `0 < a_orb ≤ c_it`, `2 a_orb ≤ ω_M`, the real averages of
the axial critical representative `U° ∈ 𝔘′_k(a_orb)` (`axialCritical_mem_regularCriticalDomain`)
have every plaquette of a level `i + 1 > i₀` covered by the pillar of `y` in the small-field set of
the step mean: the bare plaquettes of the pillar are inner, of layer `≥ q`
(`mem_of_towerIndex_mem_levelSites_layer`), so of curvature `< a_orb L^{-2q}`, and
`norm_plaquetteHolonomy_finestAverage_sub_one_lt_of_covered` (YM3-HIST) gives
`< 2 a_orb L^{2m} L^{-2q} ≤ 2 a_orb` at the level `K - m`. This is the hypothesis `hsmall` of
`pathHolonomy_finestComplexAverage_backgroundContinuation_eq_one` at every real datum. -/
theorem norm_plaquetteHolonomy_finestAverage_axialCritical_sub_one_lt
    (hd : Fintype.card ι = 3) (hL : 2 ≤ D.L) (hN : 3 ≤ N) {𝔐 R₁ : ℕ} {o : List ι}
    {Ω : ℕ → Finset (BareSite ι D.L N K)}
    (hΩ : IsSeparatedTower ι (towerSize D.L N K) D.L 𝔐 R₁ 0 K Ω) {aorb : ℝ} (haorb : 0 < aorb)
    (haorbc : aorb ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (haorbM : 2 * aorb ≤ meanThreshold D.L) (V : RealDatum (Fin 2) (reducedRows D.L N K Ω))
    {i₀ : ℕ} (hi₀ : i₀ ≤ K) {y : ι → ZMod (towerSize D.L N i₀)}
    (hy : y ∈ levelSites D.L N K Ω i₀) :
    ∀ i, i₀ ≤ i → i + 1 ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize D.L N (i + 1))) ι,
      (∀ y' ∈ p.corners (Pi.single · 1), ∀ x, towerIndex D.L N K (i + 1) x = y' →
        towerIndex D.L N K i₀ x = y) →
      ‖((plaquetteHolonomy (Pi.single · 1) (fun b ↦ finestAverage D.L N (i + 1)
          (axialCritical D.L N K o Ω (stepMean D N) aorb V) b (stepMean D N)) p :
            Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ <
        meanThreshold D.L := by
  intro i hi hiK p hp
  have hL1 : (1 : ℝ) ≤ (D.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ D.L))
  have hU := axialCritical_mem_regularCriticalDomain o Ω (stepMean D N) haorb V
  obtain ⟨U, hUe⟩ : ∃ U, axialCritical D.L N K o Ω (stepMean D N) aorb V = U := ⟨_, rfl⟩
  rw [hUe] at hU ⊢
  rw [mem_regularCriticalDomain_iff] at hU
  have halg : ∀ j : ℕ, aorb * levelSpacing D.L K ^ 2 *
      ((D.L : ℝ) ^ j * levelSpacing D.L K)⁻¹ ^ 2 = aorb * ((D.L : ℝ) ^ 2)⁻¹ ^ j := fun j ↦ by
    have hη := (levelSpacing_pos (NeZero.pos D.L) K).ne'
    have hL0 : (D.L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D.L
    field_simp
    rw [one_div, inv_pow, ← pow_mul, ← pow_mul, mul_comm j 2,
      mul_inv_cancel₀ (pow_ne_zero _ hL0)]
  have hbare : ∀ p' : LatticePlaquette (BareSite ι D.L N K) ι,
      p'.corners (Pi.single · 1) ⊆ {x | towerIndex D.L N K i₀ x = y} →
      ‖((plaquetteHolonomy (Pi.single · 1) U p' : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ aorb * ((D.L : ℝ) ^ 2)⁻¹ ^ (K - i₀) := by
    intro p' hp'
    have hsub : p'.corners (Pi.single · 1) ⊆ ↑(Ω 0) := fun x hx ↦
      mem_of_towerIndex_mem_levelSites hΩ hi₀ (by
        rw [show towerIndex D.L N K i₀ x = y from hp' hx]
        exact hy)
    have h1 := hU.1 p' hsub
    have e : plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p' =
        Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) U p') := by
      simp only [toUnitaryLevelField, plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
    rw [e, halg] at h1
    have hlay : K - i₀ ≤ plaquetteLayer (Pi.single · 1) K Ω p' :=
      le_plaquetteLayer_of_mem _ (Nat.sub_le K i₀) (Or.inl (mem_of_towerIndex_mem_levelSites_layer
        hΩ hi₀ (by
          rw [show towerIndex D.L N K i₀ p'.site = y from
            hp' (by rw [corners_eq]; exact Set.mem_insert _ _)]
          exact hy)))
    exact h1.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ hL1) hlay) haorb.le)
  have key := D.norm_plaquetteHolonomy_finestAverage_sub_one_lt_of_covered hd hL hN
    (Nat.sub_le K i₀) U (Z := {x | towerIndex D.L N K i₀ x = y}) haorb haorbc hbare
  obtain ⟨m, hm⟩ : ∃ m, K - m = i + 1 := ⟨K - (i + 1), by omega⟩
  have hmle : m ≤ K - i₀ := by omega
  have h2 := key m hmle
  rw [hm] at h2
  refine (h2 p hp).trans_le ?_
  have h3 : ((D.L : ℝ) ^ 2) ^ m * ((D.L : ℝ) ^ 2)⁻¹ ^ (K - i₀) ≤ 1 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact pow_le_pow_right₀ hL1 hmle
  calc 2 * aorb * ((D.L : ℝ) ^ 2) ^ m * ((D.L : ℝ) ^ 2)⁻¹ ^ (K - i₀)
      = 2 * aorb * (((D.L : ℝ) ^ 2) ^ m * ((D.L : ℝ) ^ 2)⁻¹ ^ (K - i₀)) := by ring
    _ ≤ 2 * aorb * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ meanThreshold D.L := by linarith

end Regularity

section Identification

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (D : ConstructionData ι (Fin 2)) [NeZero D.L]
  {N K : ℕ} [NeZero N]

/-- **The recursion (I-3-98) for the gauge `u_B` on a free pillar** (YM3 I-93-66, L39784–39786
with Proposition I-3-96, L2501–2507, at `U₀ = I` and `U = W(B) = e^{iη𝓗(B)} U₀`; three
directions, `G = SU(2)`, `L ≥ 2`, `N ≥ 3`, a full comb order): on a free pillar `B^q(y)` of
`𝐁^♭` (`y ∈ Λ_q`, carrier level `i₀ < K`) of a separated sequence, at every `B` of the row ball,
`u_B` (extended by `1` off `Ω₀`) satisfies `u_B(x) = u_B(z) 𝓜W(B)(Γ_{z,x})` at every site
`x ≠ z(x)` of a level `j + 1 > i₀` of the pillar. Proof: `Φ(B) ∈ Ax°(𝐁^♭, I)` at complex `B`
(`pathHolonomy_finestComplexAverage_backgroundContinuation_eq_one`; its definedness hypothesis
is discharged on the ball: on the pillar `Φ(B') = W(B')^{u_{B'}}`,
`backgroundContinuation_eq_gaugeTransform_extend`, and the complex averages of `W(B')^{u_{B'}}`
are defined there, `finestComplexAverage_gaugeTransform_of_mem_pillar`); then the covariance
`𝓜(W^u)(Γ_{z,x}) = u(z) 𝓜W(Γ_{z,x}) u(x)⁻¹`
(`pathHolonomy_finestComplexAverage_gaugeTransform_of_mem_pillar`). The stage curvature bound
at real data is `norm_plaquetteHolonomy_finestAverage_axialCritical_sub_one_lt` at a small
regularity threshold (`0 < a_orb ≤ c_it`, `2 a_orb ≤ ω_M`; L39640–39642: "decrease the regularity
threshold"). REDUCTION to: the coordinates on the whole ball (`hcoord`, owed by Theorem I-58-22 /
Lemma I-82-15), the base curvature in the averaging domain on the pillar (`hϖ`, the source's
proviso), `|𝓗(B)| ≤ s` on the pillar with `2 ξ_y s / L < c_plain` (`hH`, `hs`; the source bounds
`𝓗` by (I-93-61), owed) and the coordinate radius `r` small (`r / (1 - r) ≤ e^{s'} - 1`,
`8 s' ≤ r_st`). -/
theorem extend_backgroundCoordinates_levelEmbedN_succ_eq (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    (hL : 2 ≤ D.L) {𝔐 R₁ : ℕ} {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {Ω : ℕ → Finset (BareSite ι D.L N K)}
    (hΩ : IsSeparatedTower ι (towerSize D.L N K) D.L 𝔐 R₁ 0 K Ω) {aorb rG r : ℝ}
    {V₀ : RealDatum (Fin 2) (reducedRows D.L N K Ω)}
    (hΦ : ∃ Φ, IsBackgroundContinuation D.L N K o Ω (stepMean D N) aorb rG V₀ Φ) {i₀ : ℕ}
    (hi₀ : i₀ < K) {y : ι → ZMod (towerSize D.L N i₀)} (hy : y ∈ levelSites D.L N K Ω i₀)
    (hfree : ∀ x : BareSite ι D.L N K, towerIndex D.L N K i₀ x = y →
      x ∈ rowNodes D.L N K (reducedRows D.L N K Ω) → x = levelEmbedN D.L N K i₀ y)
    (haorb : 0 < aorb) (haorbc : aorb ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (haorbM : 2 * aorb ≤ meanThreshold D.L)
    (hcoord : ∀ B ∈ Metric.ball (0 : RowField (Fin 2) (reducedRows D.L N K Ω)) rG,
      backgroundCoordinatesDefined D.L N K o Ω (stepMean D N) aorb rG r V₀ B)
    (hϖ : ∀ i, i₀ < i → i ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize D.L N i)) ι,
      towerIndex D.L N i i₀ c.site = y → towerIndex D.L N i i₀ (c.site + Pi.single c.dir 1) = y →
      ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (D.L ^ (K - i)) c.site)
        (blockBoxHigh (D.L ^ (K - i)) c.site c.dir (D.L ^ (K - i))) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (D.L ^ (K - i)) c.site)
          (blockBoxHigh (D.L ^ (K - i)) c.site c.dir (D.L ^ (K - i))) →
        ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ Matrix.specialUnitaryGroup.toUnitary
          (axialCritical D.L N K o Ω (stepMean D N) aorb V₀ l))
          ⟨ZMod.torusCast (towerSize D.L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          plainAverageCurvatureRadius (Fintype.card ι) D.L / (D.L : ℝ) ^ (2 * (K - i)))
    {s s' : ℝ} (hs0 : 0 ≤ s)
    (hH : ∀ B ∈ Metric.ball (0 : RowField (Fin 2) (reducedRows D.L N K Ω)) rG,
      ∀ l : LatticeLink (BareSite ι D.L N K) ι, towerIndex D.L N K i₀ l.site = y →
        towerIndex D.L N K i₀ (l.site + Pi.single l.dir 1) = y →
        ‖innerExtend (Fin 2) (Pi.single · 1) (Ω 0)
          (backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).1 l‖ ≤ s)
    (hs : 2 * (levelSpacing D.L i₀ * s / D.L) <
      plainAveragePerturbationRadius (Fintype.card ι) D.L)
    (hs' : 0 ≤ s') (hr : r < 1) (hrs : r / (1 - r) ≤ Real.exp s' - 1)
    (hsr : 8 * s' ≤ straighteningRadius (Fintype.card ι) D.L) :
    ∀ B ∈ Metric.ball (0 : RowField (Fin 2) (reducedRows D.L N K Ω)) rG,
      ∀ j, i₀ ≤ j → j < K → ∀ w : ι → ZMod (towerSize D.L N (j + 1)),
      towerIndex D.L N (j + 1) i₀ w = y →
      w ≠ torusBlockCenter D.L (towerSize D.L N j) (torusBlockIndex D.L (towerSize D.L N j) w) →
      Function.extend Subtype.val
          (backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).2.1 1
          (levelEmbedN D.L N K (j + 1) w) =
        Function.extend Subtype.val
            (backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).2.1 1
            (levelEmbedN D.L N K j (torusBlockIndex D.L (towerSize D.L N j) w)) *
          pathHolonomy (Pi.single · 1) (finestComplexAverage D.L N K (j + 1)
            (expField (fun l ↦ ((((levelSpacing D.L K : ℝ) : ℂ) • innerExtend (Fin 2)
              (Pi.single · 1) (Ω 0)
                (backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).1) l :
                  Matrix (Fin 2) (Fin 2) ℂ)) *
              axialReference D.L N K o Ω (stepMean D N) aorb V₀))
            (torusBlockCenter D.L (towerSize D.L N j) (torusBlockIndex D.L (towerSize D.L N j) w))
            (axialWord o (torusBlockOffset D.L (towerSize D.L N j) w)) := by
  intro B hB j hj hjK w hw hc
  have hn : Fintype.card (Fin 2) < 4 := by simp
  have hΦc := isBackgroundContinuation_backgroundContinuation hΦ
  have hpil : ∀ x' : BareSite ι D.L N K, towerIndex D.L N K i₀ x' = y → x' ∈ Ω 0 :=
    fun x' hx' ↦ mem_of_towerIndex_mem_levelSites hΩ hi₀.le (by rw [hx']; exact hy)
  have hg1 : ∀ v : BareSite ι D.L N K → (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
      (Unitary.toUnits ∘ (1 : BareSite ι D.L N K → unitary (Matrix (Fin 2) (Fin 2) ℂ))) * v = v :=
    fun v ↦ funext fun x ↦ by simp
  -- on the pillar, `Φ(B') = W(B')^{u_{B'}}`
  have hbk : ∀ B' ∈ Metric.ball (0 : RowField (Fin 2) (reducedRows D.L N K Ω)) rG,
      ∀ l : LatticeLink (BareSite ι D.L N K) ι, towerIndex D.L N K i₀ l.site = y →
      towerIndex D.L N K i₀ (l.site + Pi.single l.dir 1) = y →
      backgroundContinuation D.L N K o Ω (stepMean D N) aorb rG V₀ B' l =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          ((Unitary.toUnits ∘ (1 : BareSite ι D.L N K → unitary (Matrix (Fin 2) (Fin 2) ℂ))) *
            Function.extend Subtype.val
              (backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B').2.1 1)
          (expField (fun l ↦ ((((levelSpacing D.L K : ℝ) : ℂ) • innerExtend (Fin 2)
            (Pi.single · 1) (Ω 0)
              (backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B').1) l :
                Matrix (Fin 2) (Fin 2) ℂ)) *
            axialReference D.L N K o Ω (stepMean D N) aorb V₀) l := by
    intro B' hB' l h₁ h₂
    rw [hg1]
    exact backgroundContinuation_eq_gaugeTransform_extend (hcoord B' hB') (hpil _ h₁) (hpil _ h₂)
  -- the complex averages of `Φ(B')` are defined on the combs of the pillar
  have hdef : ∀ B' ∈ Metric.ball (0 : RowField (Fin 2) (reducedRows D.L N K Ω)) rG,
      ∀ j, i₀ ≤ j → j < K → ∀ x : ι → ZMod (towerSize D.L N (j + 1)),
      towerIndex D.L N (j + 1) i₀ x = y →
      ∀ c ∈ pathLinks (Pi.single · 1)
        (torusBlockCenter D.L (towerSize D.L N j) (torusBlockIndex D.L (towerSize D.L N j) x))
        (axialWord o (torusBlockOffset D.L (towerSize D.L N j) x)),
      finestComplexAverageDefined D.L N K (j + 1)
        (backgroundContinuation D.L N K o Ω (stepMean D N) aorb rG V₀ B') c := by
    intro B' hB' j hj hjK x hx c hc'
    obtain ⟨hc₁, hc₂⟩ := towerIndex_eq_of_mem_pathLinks_axialWord ho hj hx hc'
    exact (finestComplexAverage_congr_of_mem_pillar (hbk B' hB') (by omega) (by omega) hc₁
      hc₂).2.2 (finestComplexAverage_gaugeTransform_of_mem_pillar hN hd hn hL
        (U := axialReference D.L N K o Ω (stepMean D N) aorb V₀) (fun l ↦ rfl) hs0 hϖ
        (hH B' hB') hs 1 hs'
        (fun x' _ ↦ norm_extend_backgroundCoordinates_sub_one_le (hcoord B' hB') hs' hr hrs x')
        hsr (j + 1) (by omega) (by omega) c hc₁ hc₂).1
  -- the stage curvature of `U°(B')` on the pillar at real data
  have hsmall := fun (B' : RowIndex (reducedRows D.L N K Ω) → Matrix.tracelessSelfAdjoint (Fin 2))
      (_ : rowFieldOfReal B' ∈ Metric.ball (0 : RowField (Fin 2) (reducedRows D.L N K Ω)) rG) ↦
    norm_plaquetteHolonomy_finestAverage_axialCritical_sub_one_lt D hd hL hN (o := o) hΩ haorb
      haorbc haorbM (realRowExp V₀ B') hi₀.le hy
  -- `Φ(B) ∈ Ax°(𝐁^♭, I)` at `B`
  have hone := pathHolonomy_finestComplexAverage_backgroundContinuation_eq_one D (by omega) ho
    hΦc hy hfree hsmall hdef B hB j hj hjK w hw hc
  have hcongr := pathHolonomy_congr (e := (Pi.single · 1))
    (x := torusBlockCenter D.L (towerSize D.L N j) (torusBlockIndex D.L (towerSize D.L N j) w))
    (w := axialWord o (torusBlockOffset D.L (towerSize D.L N j) w)) fun c hc' ↦
      (finestComplexAverage_congr_of_mem_pillar (hbk B hB) (by omega) (by omega)
        (towerIndex_eq_of_mem_pathLinks_axialWord ho hj hw hc').1
        (towerIndex_eq_of_mem_pathLinks_axialWord ho hj hw hc').2).1
  have hcov := pathHolonomy_finestComplexAverage_gaugeTransform_of_mem_pillar hN hd hn hL ho ho'
    (U := axialReference D.L N K o Ω (stepMean D N) aorb V₀) (fun l ↦ rfl) hs0 hϖ (hH B hB) hs 1
    hs' (fun x' _ ↦ norm_extend_backgroundCoordinates_sub_one_le (hcoord B hB) hs' hr hrs x') hsr
    j hj hjK w hw
  have key := (mul_inv_eq_one.1 ((hcov.symm.trans hcongr.symm).trans hone)).symm
  rw [hg1] at key
  exact key

/-- **The gauge of I-93-66 on a free pillar** (YM3 L39784–39786: "The gauge is
`u(B)(x) = v_q[U₀; η𝓗(B)](y)⁻¹ 𝒯_{W(B)}(x)`, where `𝒯` is the product of contour variables along
the ascent from `x` to `y`"; (I-3-99), L2580–2596; I-82-16, L39659–39664): under the hypotheses
of `extend_backgroundCoordinates_levelEmbedN_succ_eq` and `L ≤ R₁ 𝔐`, at every `B` of the row
ball and every site `x` of `Ω₀` in the free pillar of `y`, the gauge `u_B` of the coordinates
(`backgroundCoordinates`) is `v_q[U₀; η𝓗(B)](y)⁻¹ 𝒯_{W(B)}(x)`: `nodeFactor` the accumulated top
factor and `𝒯_{W(B)} = freeAxialGaugeLevel 1 (𝓜W(B))` the ascent product of the complex averages
of `W(B) = e^{iη𝓗(B)} U₀`. With `backgroundContinuation_eq_gaugeTransform_extend` this is the
identity `Φ(B) = W(B)^{u(B)}` of (I-93-66) on the free pillar, at the source's gauge `u(B)`.
Proof: the recursion (`extend_backgroundCoordinates_levelEmbedN_succ_eq`), successive
substitution on the free pillar (`gauge_levelEmbedN_eq_of_recursion_of_mem_levelSites`) and the
node normalisation `u_B(y) v_q(y) = I` (`backgroundCoordinates_spec`). REDUCTION as there; the
bound `|u(B)^{±1}| ≤ e^{c_u h_y}` is `norm_backgroundCoordinates_gauge_le`. -/
theorem backgroundCoordinates_gauge_eq_nodeFactor_inv_mul (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    (hL : 2 ≤ D.L) {𝔐 R₁ : ℕ} {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {Ω : ℕ → Finset (BareSite ι D.L N K)}
    (hΩ : IsSeparatedTower ι (towerSize D.L N K) D.L 𝔐 R₁ 0 K Ω) (hR : D.L ≤ R₁ * 𝔐)
    {aorb rG r : ℝ} {V₀ : RealDatum (Fin 2) (reducedRows D.L N K Ω)}
    (hΦ : ∃ Φ, IsBackgroundContinuation D.L N K o Ω (stepMean D N) aorb rG V₀ Φ) {i₀ : ℕ}
    (hi₀ : i₀ < K) {y : ι → ZMod (towerSize D.L N i₀)} (hy : y ∈ levelSites D.L N K Ω i₀)
    (hfree : ∀ x : BareSite ι D.L N K, towerIndex D.L N K i₀ x = y →
      x ∈ rowNodes D.L N K (reducedRows D.L N K Ω) → x = levelEmbedN D.L N K i₀ y)
    (haorb : 0 < aorb) (haorbc : aorb ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (haorbM : 2 * aorb ≤ meanThreshold D.L)
    (hcoord : ∀ B ∈ Metric.ball (0 : RowField (Fin 2) (reducedRows D.L N K Ω)) rG,
      backgroundCoordinatesDefined D.L N K o Ω (stepMean D N) aorb rG r V₀ B)
    (hϖ : ∀ i, i₀ < i → i ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize D.L N i)) ι,
      towerIndex D.L N i i₀ c.site = y → towerIndex D.L N i i₀ (c.site + Pi.single c.dir 1) = y →
      ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (D.L ^ (K - i)) c.site)
        (blockBoxHigh (D.L ^ (K - i)) c.site c.dir (D.L ^ (K - i))) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (D.L ^ (K - i)) c.site)
          (blockBoxHigh (D.L ^ (K - i)) c.site c.dir (D.L ^ (K - i))) →
        ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ Matrix.specialUnitaryGroup.toUnitary
          (axialCritical D.L N K o Ω (stepMean D N) aorb V₀ l))
          ⟨ZMod.torusCast (towerSize D.L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          plainAverageCurvatureRadius (Fintype.card ι) D.L / (D.L : ℝ) ^ (2 * (K - i)))
    {s s' : ℝ} (hs0 : 0 ≤ s)
    (hH : ∀ B ∈ Metric.ball (0 : RowField (Fin 2) (reducedRows D.L N K Ω)) rG,
      ∀ l : LatticeLink (BareSite ι D.L N K) ι, towerIndex D.L N K i₀ l.site = y →
        towerIndex D.L N K i₀ (l.site + Pi.single l.dir 1) = y →
        ‖innerExtend (Fin 2) (Pi.single · 1) (Ω 0)
          (backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).1 l‖ ≤ s)
    (hs : 2 * (levelSpacing D.L i₀ * s / D.L) <
      plainAveragePerturbationRadius (Fintype.card ι) D.L)
    (hs' : 0 ≤ s') (hr : r < 1) (hrs : r / (1 - r) ≤ Real.exp s' - 1)
    (hsr : 8 * s' ≤ straighteningRadius (Fintype.card ι) D.L) :
    ∀ B ∈ Metric.ball (0 : RowField (Fin 2) (reducedRows D.L N K Ω)) rG,
      ∀ x : ↥(Ω 0), towerIndex D.L N K i₀ x.1 = y →
      (backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).2.1 x =
        (nodeFactor D.L N K Ω (axialReference D.L N K o Ω (stepMean D N) aorb V₀)
          (backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).1
            ⟨⟨i₀, by omega⟩, ⟨y, hy⟩⟩)⁻¹ *
        freeAxialGaugeLevel D.L N K o Ω (reducedRows D.L N K Ω) 1
          (fun i ↦ finestComplexAverage D.L N K i
            (expField (fun l ↦ ((((levelSpacing D.L K : ℝ) : ℂ) • innerExtend (Fin 2)
              (Pi.single · 1) (Ω 0)
                (backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).1) l :
                  Matrix (Fin 2) (Fin 2) ℂ)) *
              axialReference D.L N K o Ω (stepMean D N) aorb V₀)) K x.1 := by
  intro B hB x hx
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hrec := extend_backgroundCoordinates_levelEmbedN_succ_eq D hN hd hL ho ho' hΩ hΦ hi₀ hy
    hfree haorb haorbc haorbM hcoord hϖ hs0 hH hs hs' hr hrs hsr B hB
  have key := gauge_levelEmbedN_eq_of_recursion_of_mem_levelSites o hΩ hL hR 1
    (fun i ↦ finestComplexAverage D.L N K i
      (expField (fun l ↦ ((((levelSpacing D.L K : ℝ) : ℂ) • innerExtend (Fin 2)
        (Pi.single · 1) (Ω 0)
          (backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).1) l :
            Matrix (Fin 2) (Fin 2) ℂ)) *
        axialReference D.L N K o Ω (stepMean D N) aorb V₀))
    (Function.extend Subtype.val
      (backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).2.1 1) hi₀ hy hfree
    (fun j hj hjK w hw hc ↦ by
      have h1 : (pathHolonomy (Pi.single · 1) ((1 : (i : ℕ) →
          LatticeLink (ι → ZMod (towerSize D.L N i)) ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (j + 1))
          (torusBlockCenter D.L (towerSize D.L N j) (torusBlockIndex D.L (towerSize D.L N j) w))
          (axialWord o (torusBlockOffset D.L (towerSize D.L N j) w)))⁻¹ = 1 := by
        rw [inv_eq_one]
        exact pathHolonomy_one _ _ _
      rw [h1, one_mul]
      exact hrec j hj hjK w hw hc)
    K hi₀.le le_rfl x.1 hx
  simp only [freeAxialGaugeLevel_self, Pi.one_apply, inv_one, one_mul, levelEmbedN_self] at key
  have hmem : levelEmbedN D.L N K i₀ y ∈ Ω 0 :=
    mem_of_towerIndex_mem_levelSites hΩ hi₀.le (by rw [towerIndex_levelEmbedN hi₀.le]; exact hy)
  have e₁ : Function.extend Subtype.val
      (backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).2.1 1 x.1 =
        (backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).2.1 x :=
    Subtype.val_injective.extend_apply _ _ x
  have e₂ : Function.extend Subtype.val
      (backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).2.1 1
        (levelEmbedN D.L N K i₀ y) =
        (backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).2.1 ⟨_, hmem⟩ :=
    Subtype.val_injective.extend_apply _ _ ⟨_, hmem⟩
  have hnode := (backgroundCoordinates_spec D.L N K (hcoord B hB)).2.2
    ⟨⟨i₀, by omega⟩, ⟨y, hy⟩⟩ ⟨_, hmem⟩ rfl
  rw [e₁, e₂, eq_inv_of_mul_eq_one_left hnode] at key
  exact key

/-- **The gauge of I-93-66 on a free pillar and its inverse are bounded** (YM3 I-93-66,
L39783–39792: "`|u(B)(x)^{±1}| ≤ e^{c_u h_y}` […] Here `c_u` depends only on `L`. […] At level
`i < q` the logarithm of its contour factor is bounded by `C(L) L^{i+1-q} h_y`, by I-27-78; the
accumulated top factor satisfies the same geometric sum bound. Summing `∑_{i<q} L^{i-q} ≤
(L-1)⁻¹` gives the first bound"): under the hypotheses of
`backgroundCoordinates_gauge_eq_nodeFactor_inv_mul` with its double-block proviso `hϖ` replaced by
the base curvature on the box of the pillar `B^q(y)` within `α L^{-2q}` of `1` (`8 α < c_av`,
`α ≤ a_plain`; the source's proviso "provided the base curvature there is in the averaging
domain", at the tower of height `q = K - i₀` of I-27-78, which gives `hϖ`,
`norm_plaquetteHolonomy_sub_one_le_of_pillarBox`) and
`h_y = ξ_y s < c_av`, at every `B` of the row ball and every site `x` of `Ω₀` in the free pillar
of `y`, `|u_B(x)^{±1}| ≤ e^{c_u h_y}`, `c_u = (2 κ_st + d C_Q L)/(L - 1)` (a constant of `L` at
`d = 3`). Proof: `u_B(x) = v_q[U₀; η𝓗(B)](y)⁻¹ 𝒯_{W(B)}(x)`
(`backgroundCoordinates_gauge_eq_nodeFactor_inv_mul`), the ascent bound
`|𝒯^{±1}| ≤ e^{d C_Q L h_y/(L - 1)}`
(`norm_freeAxialGaugeLevel_finestComplexAverage_le_of_mem_levelSites`) and the top-factor bound
`|v_q^{∓1}| ≤ e^{2 κ_st h_y/(L - 1)}` (`norm_nodeFactor_sub_one_le`, the source's
`∑_{m<q} |Y_m| ≤ 2κ₆/(L-1) ξ_y sup|a|`, L44690–44697). -/
theorem norm_backgroundCoordinates_gauge_le (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    (hL : 2 ≤ D.L) {𝔐 R₁ : ℕ} {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {Ω : ℕ → Finset (BareSite ι D.L N K)}
    (hΩ : IsSeparatedTower ι (towerSize D.L N K) D.L 𝔐 R₁ 0 K Ω) (hR : D.L ≤ R₁ * 𝔐)
    {aorb rG r : ℝ} {V₀ : RealDatum (Fin 2) (reducedRows D.L N K Ω)}
    (hΦ : ∃ Φ, IsBackgroundContinuation D.L N K o Ω (stepMean D N) aorb rG V₀ Φ) {i₀ : ℕ}
    (hi₀ : i₀ < K) {y : ι → ZMod (towerSize D.L N i₀)} (hy : y ∈ levelSites D.L N K Ω i₀)
    (hfree : ∀ x : BareSite ι D.L N K, towerIndex D.L N K i₀ x = y →
      x ∈ rowNodes D.L N K (reducedRows D.L N K Ω) → x = levelEmbedN D.L N K i₀ y)
    (haorb : 0 < aorb) (haorbc : aorb ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (haorbM : 2 * aorb ≤ meanThreshold D.L)
    (hcoord : ∀ B ∈ Metric.ball (0 : RowField (Fin 2) (reducedRows D.L N K Ω)) rG,
      backgroundCoordinatesDefined D.L N K o Ω (stepMean D N) aorb rG r V₀ B)
    {s s' : ℝ} (hs0 : 0 ≤ s)
    (hH : ∀ B ∈ Metric.ball (0 : RowField (Fin 2) (reducedRows D.L N K Ω)) rG,
      ∀ l : LatticeLink (BareSite ι D.L N K) ι, towerIndex D.L N K i₀ l.site = y →
        towerIndex D.L N K i₀ (l.site + Pi.single l.dir 1) = y →
        ‖innerExtend (Fin 2) (Pi.single · 1) (Ω 0)
          (backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).1 l‖ ≤ s)
    (hs : 2 * (levelSpacing D.L i₀ * s / D.L) <
      plainAveragePerturbationRadius (Fintype.card ι) D.L)
    (hs' : 0 ≤ s') (hr : r < 1) (hrs : r / (1 - r) ≤ Real.exp s' - 1)
    (hsr : 8 * s' ≤ straighteningRadius (Fintype.card ι) D.L) {α : ℝ} (hα : 0 ≤ α)
    (hαp : α ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (hαc : 8 * α < flatAveragingRadius (Fintype.card ι) D.L)
    (hϖ' : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (D.L ^ (K - i₀)) y)
        (blockBoxLow (D.L ^ (K - i₀)) y + fun _ ↦ ((D.L ^ (K - i₀) : ℕ) : ℤ) - 1) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (D.L ^ (K - i₀)) y)
          (blockBoxLow (D.L ^ (K - i₀)) y + fun _ ↦ ((D.L ^ (K - i₀) : ℕ) : ℤ) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ Matrix.specialUnitaryGroup.toUnitary
          (axialCritical D.L N K o Ω (stepMean D N) aorb V₀ l))
          ⟨ZMod.torusCast (towerSize D.L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          α / (D.L : ℝ) ^ (2 * (K - i₀)))
    (hsc : levelSpacing D.L i₀ * s < flatAveragingRadius (Fintype.card ι) D.L) :
    ∀ B ∈ Metric.ball (0 : RowField (Fin 2) (reducedRows D.L N K Ω)) rG,
      ∀ x : ↥(Ω 0), towerIndex D.L N K i₀ x.1 = y →
      ‖((backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).2.1 x :
          Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ Real.exp ((2 * straighteningKappa (Fintype.card ι) D.L +
            (Fintype.card ι : ℝ) * plainAverageConstant (Fintype.card ι) D.L * D.L) /
              ((D.L : ℝ) - 1) * (levelSpacing D.L i₀ * s)) ∧
      ‖(↑((backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).2.1 x)⁻¹ :
          Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ Real.exp ((2 * straighteningKappa (Fintype.card ι) D.L +
            (Fintype.card ι : ℝ) * plainAverageConstant (Fintype.card ι) D.L * D.L) /
              ((D.L : ℝ) - 1) * (levelSpacing D.L i₀ * s)) := by
  intro B hB x hx
  have hϖ := norm_plaquetteHolonomy_sub_one_le_of_pillarBox hN hα hαp hϖ'
  have key := backgroundCoordinates_gauge_eq_nodeFactor_inv_mul D hN hd hL ho ho' hΩ hR hΦ hi₀ hy
    hfree haorb haorbc haorbM hcoord hϖ hs0 hH hs hs' hr hrs hsr B hB x hx
  have h0 : 0 ≤ levelSpacing D.L i₀ * s / D.L :=
    div_nonneg (mul_nonneg (levelSpacing_pos (NeZero.pos D.L) i₀).le hs0) (Nat.cast_nonneg _)
  have hT := norm_freeAxialGaugeLevel_finestComplexAverage_le_of_mem_levelSites hN hd
    (by simp) hL hΩ hR ho (U := axialReference D.L N K o Ω (stepMean D N) aorb V₀)
    (fun l ↦ rfl) hs0 hi₀ hy hϖ (hH B hB) (by linarith) K hi₀.le le_rfl x.1 hx
  have hv := norm_nodeFactor_sub_one_le hN hd (by simp) hL
    (U := axialReference D.L N K o Ω (stepMean D N) aorb V₀) (fun l ↦ rfl)
    (backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).1 (by omega) hy hα hαc hϖ'
    hs0 hsc (hH B hB)
  have hv₁ := norm_le_exp_of_norm_sub_one_le hv.1
  have hv₂ := norm_le_exp_of_norm_sub_one_le hv.2
  have he : Real.exp ((2 * straighteningKappa (Fintype.card ι) D.L +
      (Fintype.card ι : ℝ) * plainAverageConstant (Fintype.card ι) D.L * D.L) /
        ((D.L : ℝ) - 1) * (levelSpacing D.L i₀ * s)) =
      Real.exp (2 * straighteningKappa (Fintype.card ι) D.L * (levelSpacing D.L i₀ * s) /
        ((D.L : ℝ) - 1)) * Real.exp ((Fintype.card ι : ℝ) *
          plainAverageConstant (Fintype.card ι) D.L * D.L / ((D.L : ℝ) - 1) *
            (levelSpacing D.L i₀ * s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [key, he]
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul hv₂ hT.1 (norm_nonneg _) (Real.exp_pos _).le)
  · rw [mul_inv_rev, inv_inv, Units.val_mul, mul_comm (Real.exp _)]
    exact (norm_mul_le _ _).trans (mul_le_mul hT.2 hv₁ (norm_nonneg _) (Real.exp_pos _).le)

/-- **The condition number of the gauge of I-93-66** (YM3 L39790–39798: "Choose `r_G` so that
`c_u B^♯ r_G ≤ 2/25` […] In particular, `|u(B)(x)| |u(B)(x)⁻¹| ≤ e^{4/25} < 6/5`, which controls
conjugation of the curvature and current"): under the hypotheses of
`norm_backgroundCoordinates_gauge_le` and `c_u h_y ≤ 2/25` (the source's choice of `r_G`, with
`h_y ≤ B^♯ r_G` by (I-93-61), owed), `|u_B(x)^{±1}| ≤ e^{2/25}` and
`|u_B(x)| |u_B(x)⁻¹| < 6/5` on the free pillar. -/
theorem norm_backgroundCoordinates_gauge_mul_norm_inv_lt (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    (hL : 2 ≤ D.L) {𝔐 R₁ : ℕ} {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {Ω : ℕ → Finset (BareSite ι D.L N K)}
    (hΩ : IsSeparatedTower ι (towerSize D.L N K) D.L 𝔐 R₁ 0 K Ω) (hR : D.L ≤ R₁ * 𝔐)
    {aorb rG r : ℝ} {V₀ : RealDatum (Fin 2) (reducedRows D.L N K Ω)}
    (hΦ : ∃ Φ, IsBackgroundContinuation D.L N K o Ω (stepMean D N) aorb rG V₀ Φ) {i₀ : ℕ}
    (hi₀ : i₀ < K) {y : ι → ZMod (towerSize D.L N i₀)} (hy : y ∈ levelSites D.L N K Ω i₀)
    (hfree : ∀ x : BareSite ι D.L N K, towerIndex D.L N K i₀ x = y →
      x ∈ rowNodes D.L N K (reducedRows D.L N K Ω) → x = levelEmbedN D.L N K i₀ y)
    (haorb : 0 < aorb) (haorbc : aorb ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (haorbM : 2 * aorb ≤ meanThreshold D.L)
    (hcoord : ∀ B ∈ Metric.ball (0 : RowField (Fin 2) (reducedRows D.L N K Ω)) rG,
      backgroundCoordinatesDefined D.L N K o Ω (stepMean D N) aorb rG r V₀ B)
    {s s' : ℝ} (hs0 : 0 ≤ s)
    (hH : ∀ B ∈ Metric.ball (0 : RowField (Fin 2) (reducedRows D.L N K Ω)) rG,
      ∀ l : LatticeLink (BareSite ι D.L N K) ι, towerIndex D.L N K i₀ l.site = y →
        towerIndex D.L N K i₀ (l.site + Pi.single l.dir 1) = y →
        ‖innerExtend (Fin 2) (Pi.single · 1) (Ω 0)
          (backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).1 l‖ ≤ s)
    (hs : 2 * (levelSpacing D.L i₀ * s / D.L) <
      plainAveragePerturbationRadius (Fintype.card ι) D.L)
    (hs' : 0 ≤ s') (hr : r < 1) (hrs : r / (1 - r) ≤ Real.exp s' - 1)
    (hsr : 8 * s' ≤ straighteningRadius (Fintype.card ι) D.L) {α : ℝ} (hα : 0 ≤ α)
    (hαp : α ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (hαc : 8 * α < flatAveragingRadius (Fintype.card ι) D.L)
    (hϖ' : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (D.L ^ (K - i₀)) y)
        (blockBoxLow (D.L ^ (K - i₀)) y + fun _ ↦ ((D.L ^ (K - i₀) : ℕ) : ℤ) - 1) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (D.L ^ (K - i₀)) y)
          (blockBoxLow (D.L ^ (K - i₀)) y + fun _ ↦ ((D.L ^ (K - i₀) : ℕ) : ℤ) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ Matrix.specialUnitaryGroup.toUnitary
          (axialCritical D.L N K o Ω (stepMean D N) aorb V₀ l))
          ⟨ZMod.torusCast (towerSize D.L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          α / (D.L : ℝ) ^ (2 * (K - i₀)))
    (hsc : levelSpacing D.L i₀ * s < flatAveragingRadius (Fintype.card ι) D.L)
    (hcu : (2 * straighteningKappa (Fintype.card ι) D.L +
      (Fintype.card ι : ℝ) * plainAverageConstant (Fintype.card ι) D.L * D.L) /
        ((D.L : ℝ) - 1) * (levelSpacing D.L i₀ * s) ≤ 2 / 25) :
    ∀ B ∈ Metric.ball (0 : RowField (Fin 2) (reducedRows D.L N K Ω)) rG,
      ∀ x : ↥(Ω 0), towerIndex D.L N K i₀ x.1 = y →
      ‖((backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).2.1 x :
          Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ Real.exp (2 / 25) ∧
      ‖(↑((backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).2.1 x)⁻¹ :
          Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ Real.exp (2 / 25) ∧
      ‖((backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).2.1 x :
          Matrix (Fin 2) (Fin 2) ℂ)‖ *
        ‖(↑((backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).2.1 x)⁻¹ :
          Matrix (Fin 2) (Fin 2) ℂ)‖ < 6 / 5 := by
  intro B hB x hx
  have h := norm_backgroundCoordinates_gauge_le D hN hd hL ho ho' hΩ hR hΦ hi₀ hy hfree haorb
    haorbc haorbM hcoord hs0 hH hs hs' hr hrs hsr hα hαp hαc hϖ' hsc B hB x hx
  have he := Real.exp_le_exp.2 hcu
  have h1 := h.1.trans he
  have h2 := h.2.trans he
  have h425 : Real.exp (2 / 25) * Real.exp (2 / 25) < 6 / 5 := by
    rw [← Real.exp_add]
    have h3 := Real.exp_bound_div_one_sub_of_interval (show (0 : ℝ) ≤ 2 / 25 + 2 / 25 by norm_num)
      (show (2 : ℝ) / 25 + 2 / 25 < 1 by norm_num)
    have h4 : 1 / (1 - (2 / 25 + 2 / 25 : ℝ)) < 6 / 5 := by norm_num
    linarith
  exact ⟨h1, h2, (mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le).trans_lt h425⟩

omit [Fintype ι] [LinearOrder ι] in
/-- **Witness of the radius hypotheses** of `extend_backgroundCoordinates_levelEmbedN_succ_eq`
and `backgroundCoordinates_gauge_eq_nodeFactor_inv_mul`: at `s' = r_st / 8 > 0`
(`straighteningRadius_pos`) the coordinate radius `r = 1 - e^{-s'}` has `0 < r < 1` and
`r / (1 - r) = e^{s'} - 1`. -/
theorem coordinateRadius_hypotheses (d L : ℕ) [NeZero L] :
    ∃ s' r : ℝ, 0 < s' ∧ 8 * s' ≤ straighteningRadius d L ∧ 0 < r ∧ r < 1 ∧
      r / (1 - r) ≤ Real.exp s' - 1 := by
  have ha : 0 < straighteningRadius d L / 8 := by
    have := straighteningRadius_pos d L
    positivity
  refine ⟨straighteningRadius d L / 8, 1 - Real.exp (-(straighteningRadius d L / 8)), ha,
    by linarith, ?_, by linarith [Real.exp_pos (-(straighteningRadius d L / 8))], le_of_eq ?_⟩
  · have := Real.exp_lt_exp.2 (neg_lt_zero.2 ha)
    rw [Real.exp_zero] at this
    linarith
  have h1 : 1 - (1 - Real.exp (-(straighteningRadius d L / 8))) =
      Real.exp (-(straighteningRadius d L / 8)) := by ring
  rw [h1, Real.exp_neg, div_inv_eq_mul, sub_mul, one_mul,
    inv_mul_cancel₀ (Real.exp_pos _).ne']

/-- **The bound of (I-93-66) at the printed `h_y`** (YM3 L39775–39792: "On a free pillar of level
`q`, put `h_y = sup_{B^q(y)} ξ_y |𝓗(B)|`. […] `|u(B)(x)^{±1}| ≤ e^{c_u h_y}`"): under the
hypotheses of `norm_backgroundCoordinates_gauge_le` without `hH`, its radius conditions read at the
coordinate radius `r` (`2 ξ_y r / L < c_plain`, `ξ_y r < c_av`), at every `B` of the row ball, every
`s ≥ 0` bounding `|𝓗(B)|` on the links of the pillar (`s = h_y / ξ_y`, the supremum, is one) and
every site `x` of `Ω₀` in the free pillar of `y`, `|u_B(x)^{±1}| ≤ e^{c_u ξ_y s}`. The bound
`|𝓗(B')| ≤ r` on the whole ball, used to identify `u_{B'}`, is the coordinate ball
(`norm_innerExtend_backgroundCoordinates_le`); the source bounds `h_y` by (I-93-61) instead.
REDUCTION to `hcoord` (Theorem I-58-22, owed) under the source's proviso `hϖ'`. -/
theorem norm_backgroundCoordinates_gauge_le_of_pillar (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    (hL : 2 ≤ D.L) {𝔐 R₁ : ℕ} {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {Ω : ℕ → Finset (BareSite ι D.L N K)}
    (hΩ : IsSeparatedTower ι (towerSize D.L N K) D.L 𝔐 R₁ 0 K Ω) (hR : D.L ≤ R₁ * 𝔐)
    {aorb rG r : ℝ} {V₀ : RealDatum (Fin 2) (reducedRows D.L N K Ω)}
    (hΦ : ∃ Φ, IsBackgroundContinuation D.L N K o Ω (stepMean D N) aorb rG V₀ Φ) {i₀ : ℕ}
    (hi₀ : i₀ < K) {y : ι → ZMod (towerSize D.L N i₀)} (hy : y ∈ levelSites D.L N K Ω i₀)
    (hfree : ∀ x : BareSite ι D.L N K, towerIndex D.L N K i₀ x = y →
      x ∈ rowNodes D.L N K (reducedRows D.L N K Ω) → x = levelEmbedN D.L N K i₀ y)
    (haorb : 0 < aorb) (haorbc : aorb ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (haorbM : 2 * aorb ≤ meanThreshold D.L)
    (hcoord : ∀ B ∈ Metric.ball (0 : RowField (Fin 2) (reducedRows D.L N K Ω)) rG,
      backgroundCoordinatesDefined D.L N K o Ω (stepMean D N) aorb rG r V₀ B)
    (hs : 2 * (levelSpacing D.L i₀ * r / D.L) <
      plainAveragePerturbationRadius (Fintype.card ι) D.L)
    {s' : ℝ} (hs' : 0 ≤ s') (hr : r < 1) (hrs : r / (1 - r) ≤ Real.exp s' - 1)
    (hsr : 8 * s' ≤ straighteningRadius (Fintype.card ι) D.L) {α : ℝ} (hα : 0 ≤ α)
    (hαp : α ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (hαc : 8 * α < flatAveragingRadius (Fintype.card ι) D.L)
    (hϖ' : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (D.L ^ (K - i₀)) y)
        (blockBoxLow (D.L ^ (K - i₀)) y + fun _ ↦ ((D.L ^ (K - i₀) : ℕ) : ℤ) - 1) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (D.L ^ (K - i₀)) y)
          (blockBoxLow (D.L ^ (K - i₀)) y + fun _ ↦ ((D.L ^ (K - i₀) : ℕ) : ℤ) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ Matrix.specialUnitaryGroup.toUnitary
          (axialCritical D.L N K o Ω (stepMean D N) aorb V₀ l))
          ⟨ZMod.torusCast (towerSize D.L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          α / (D.L : ℝ) ^ (2 * (K - i₀)))
    (hsc : levelSpacing D.L i₀ * r < flatAveragingRadius (Fintype.card ι) D.L) :
    ∀ B ∈ Metric.ball (0 : RowField (Fin 2) (reducedRows D.L N K Ω)) rG, ∀ s : ℝ, 0 ≤ s →
      (∀ l : LatticeLink (BareSite ι D.L N K) ι, towerIndex D.L N K i₀ l.site = y →
        towerIndex D.L N K i₀ (l.site + Pi.single l.dir 1) = y →
        ‖innerExtend (Fin 2) (Pi.single · 1) (Ω 0)
          (backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).1 l‖ ≤ s) →
      ∀ x : ↥(Ω 0), towerIndex D.L N K i₀ x.1 = y →
      ‖((backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).2.1 x :
          Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ Real.exp ((2 * straighteningKappa (Fintype.card ι) D.L +
            (Fintype.card ι : ℝ) * plainAverageConstant (Fintype.card ι) D.L * D.L) /
              ((D.L : ℝ) - 1) * (levelSpacing D.L i₀ * s)) ∧
      ‖(↑((backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).2.1 x)⁻¹ :
          Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ Real.exp ((2 * straighteningKappa (Fintype.card ι) D.L +
            (Fintype.card ι : ℝ) * plainAverageConstant (Fintype.card ι) D.L * D.L) /
              ((D.L : ℝ) - 1) * (levelSpacing D.L i₀ * s)) := by
  intro B hB s hs0 hHB x hx
  have hr0 : 0 ≤ r :=
    (norm_nonneg _).trans (isBackgroundCoordinates_backgroundCoordinates D.L N K (hcoord B hB)).1.le
  have hH : ∀ B' ∈ Metric.ball (0 : RowField (Fin 2) (reducedRows D.L N K Ω)) rG,
      ∀ l : LatticeLink (BareSite ι D.L N K) ι, towerIndex D.L N K i₀ l.site = y →
        towerIndex D.L N K i₀ (l.site + Pi.single l.dir 1) = y →
        ‖innerExtend (Fin 2) (Pi.single · 1) (Ω 0)
          (backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B').1 l‖ ≤ r :=
    fun B' hB' l _ _ ↦ norm_innerExtend_backgroundCoordinates_le (hcoord B' hB') l
  have hϖ := norm_plaquetteHolonomy_sub_one_le_of_pillarBox hN hα hαp hϖ'
  have key := backgroundCoordinates_gauge_eq_nodeFactor_inv_mul D hN hd hL ho ho' hΩ hR hΦ hi₀ hy
    hfree haorb haorbc haorbM hcoord hϖ hr0 hH hs hs' hr hrs hsr B hB x hx
  have ht0 : 0 ≤ min s r := le_min hs0 hr0
  have hHt : ∀ l : LatticeLink (BareSite ι D.L N K) ι, towerIndex D.L N K i₀ l.site = y →
      towerIndex D.L N K i₀ (l.site + Pi.single l.dir 1) = y →
      ‖innerExtend (Fin 2) (Pi.single · 1) (Ω 0)
        (backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).1 l‖ ≤ min s r :=
    fun l h₁ h₂ ↦ le_min (hHB l h₁ h₂) (hH B hB l h₁ h₂)
  have hξ0 := levelSpacing_nonneg D.L i₀
  have hξt : levelSpacing D.L i₀ * min s r ≤ levelSpacing D.L i₀ * r :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hξ0
  have hξs : levelSpacing D.L i₀ * min s r ≤ levelSpacing D.L i₀ * s :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) hξ0
  have h0 : 0 ≤ levelSpacing D.L i₀ * min s r / D.L :=
    div_nonneg (mul_nonneg hξ0 ht0) (Nat.cast_nonneg _)
  have h1 : levelSpacing D.L i₀ * min s r / D.L ≤ levelSpacing D.L i₀ * r / D.L :=
    div_le_div_of_nonneg_right hξt (Nat.cast_nonneg _)
  have hT := norm_freeAxialGaugeLevel_finestComplexAverage_le_of_mem_levelSites hN hd
    (by simp) hL hΩ hR ho (U := axialReference D.L N K o Ω (stepMean D N) aorb V₀)
    (fun l ↦ rfl) ht0 hi₀ hy hϖ hHt (by linarith) K hi₀.le le_rfl x.1 hx
  have hv := norm_nodeFactor_sub_one_le hN hd (by simp) hL
    (U := axialReference D.L N K o Ω (stepMean D N) aorb V₀) (fun l ↦ rfl)
    (backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).1 (by omega) hy hα hαc hϖ'
    ht0 (hξt.trans_lt hsc) hHt
  have hv₁ := norm_le_exp_of_norm_sub_one_le hv.1
  have hv₂ := norm_le_exp_of_norm_sub_one_le hv.2
  have hL1 : (1 : ℝ) ≤ D.L := by exact_mod_cast (show 1 ≤ D.L by omega)
  have hκ : 0 ≤ straighteningKappa (Fintype.card ι) D.L := by
    unfold straighteningKappa
    exact inv_nonneg.2 (straighteningRadius_pos _ _).le
  have hcu0 : 0 ≤ (2 * straighteningKappa (Fintype.card ι) D.L +
      (Fintype.card ι : ℝ) * plainAverageConstant (Fintype.card ι) D.L * D.L) / ((D.L : ℝ) - 1) :=
    div_nonneg (add_nonneg (mul_nonneg zero_le_two hκ) (mul_nonneg (mul_nonneg
      (Nat.cast_nonneg _) (plainAverageConstant_pos _ _).le) (Nat.cast_nonneg _))) (by linarith)
  have hmono := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hξs hcu0)
  have he : Real.exp ((2 * straighteningKappa (Fintype.card ι) D.L +
      (Fintype.card ι : ℝ) * plainAverageConstant (Fintype.card ι) D.L * D.L) /
        ((D.L : ℝ) - 1) * (levelSpacing D.L i₀ * min s r)) =
      Real.exp (2 * straighteningKappa (Fintype.card ι) D.L *
        (levelSpacing D.L i₀ * min s r) / ((D.L : ℝ) - 1)) *
        Real.exp ((Fintype.card ι : ℝ) * plainAverageConstant (Fintype.card ι) D.L * D.L /
          ((D.L : ℝ) - 1) * (levelSpacing D.L i₀ * min s r)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [key]
  refine ⟨le_trans ?_ hmono, le_trans ?_ hmono⟩ <;> rw [he]
  · rw [Units.val_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul hv₂ hT.1 (norm_nonneg _) (Real.exp_pos _).le)
  · rw [mul_inv_rev, inv_inv, Units.val_mul, mul_comm (Real.exp _)]
    exact (norm_mul_le _ _).trans (mul_le_mul hT.2 hv₁ (norm_nonneg _) (Real.exp_pos _).le)

/-- **The condition number of the gauge of I-93-66 at the coordinate radius** (YM3 L39790–39798:
"Choose `r_G` so that `c_u B^♯ r_G ≤ 2/25` […] In particular, `|u(B)(x)| |u(B)(x)⁻¹| ≤ e^{4/25} <
6/5`"): under the hypotheses of `norm_backgroundCoordinates_gauge_le_of_pillar` and
`c_u ξ_y r ≤ 2/25`, `|u_B(x)^{±1}| ≤ e^{2/25}` and `|u_B(x)| |u_B(x)⁻¹| < 6/5` on the free pillar.
Here `h_y ≤ ξ_y r` by the coordinate ball (`norm_innerExtend_backgroundCoordinates_le`), so the
source's choice of the datum radius becomes the choice `c_u ξ_y r ≤ 2/25` of the coordinate radius
(jointly satisfiable with the other radius conditions, `coordinateRadius_choice`); `hH` and the
source's `h_y ≤ B^♯ r_G` ((I-93-61)) are not needed. REDUCTION to `hcoord` (Theorem I-58-22). -/
theorem norm_backgroundCoordinates_gauge_mul_norm_inv_lt_of_pillar (hN : 3 ≤ N)
    (hd : Fintype.card ι = 3) (hL : 2 ≤ D.L) {𝔐 R₁ : ℕ} {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {Ω : ℕ → Finset (BareSite ι D.L N K)}
    (hΩ : IsSeparatedTower ι (towerSize D.L N K) D.L 𝔐 R₁ 0 K Ω) (hR : D.L ≤ R₁ * 𝔐)
    {aorb rG r : ℝ} {V₀ : RealDatum (Fin 2) (reducedRows D.L N K Ω)}
    (hΦ : ∃ Φ, IsBackgroundContinuation D.L N K o Ω (stepMean D N) aorb rG V₀ Φ) {i₀ : ℕ}
    (hi₀ : i₀ < K) {y : ι → ZMod (towerSize D.L N i₀)} (hy : y ∈ levelSites D.L N K Ω i₀)
    (hfree : ∀ x : BareSite ι D.L N K, towerIndex D.L N K i₀ x = y →
      x ∈ rowNodes D.L N K (reducedRows D.L N K Ω) → x = levelEmbedN D.L N K i₀ y)
    (haorb : 0 < aorb) (haorbc : aorb ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (haorbM : 2 * aorb ≤ meanThreshold D.L)
    (hcoord : ∀ B ∈ Metric.ball (0 : RowField (Fin 2) (reducedRows D.L N K Ω)) rG,
      backgroundCoordinatesDefined D.L N K o Ω (stepMean D N) aorb rG r V₀ B)
    (hs : 2 * (levelSpacing D.L i₀ * r / D.L) <
      plainAveragePerturbationRadius (Fintype.card ι) D.L)
    {s' : ℝ} (hs' : 0 ≤ s') (hr : r < 1) (hrs : r / (1 - r) ≤ Real.exp s' - 1)
    (hsr : 8 * s' ≤ straighteningRadius (Fintype.card ι) D.L) {α : ℝ} (hα : 0 ≤ α)
    (hαp : α ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (hαc : 8 * α < flatAveragingRadius (Fintype.card ι) D.L)
    (hϖ' : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (D.L ^ (K - i₀)) y)
        (blockBoxLow (D.L ^ (K - i₀)) y + fun _ ↦ ((D.L ^ (K - i₀) : ℕ) : ℤ) - 1) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (D.L ^ (K - i₀)) y)
          (blockBoxLow (D.L ^ (K - i₀)) y + fun _ ↦ ((D.L ^ (K - i₀) : ℕ) : ℤ) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ Matrix.specialUnitaryGroup.toUnitary
          (axialCritical D.L N K o Ω (stepMean D N) aorb V₀ l))
          ⟨ZMod.torusCast (towerSize D.L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          α / (D.L : ℝ) ^ (2 * (K - i₀)))
    (hsc : levelSpacing D.L i₀ * r < flatAveragingRadius (Fintype.card ι) D.L)
    (hcu : (2 * straighteningKappa (Fintype.card ι) D.L +
      (Fintype.card ι : ℝ) * plainAverageConstant (Fintype.card ι) D.L * D.L) /
        ((D.L : ℝ) - 1) * (levelSpacing D.L i₀ * r) ≤ 2 / 25) :
    ∀ B ∈ Metric.ball (0 : RowField (Fin 2) (reducedRows D.L N K Ω)) rG,
      ∀ x : ↥(Ω 0), towerIndex D.L N K i₀ x.1 = y →
      ‖((backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).2.1 x :
          Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ Real.exp (2 / 25) ∧
      ‖(↑((backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).2.1 x)⁻¹ :
          Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ Real.exp (2 / 25) ∧
      ‖((backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).2.1 x :
          Matrix (Fin 2) (Fin 2) ℂ)‖ *
        ‖(↑((backgroundCoordinates D.L N K o Ω (stepMean D N) aorb rG r V₀ B).2.1 x)⁻¹ :
          Matrix (Fin 2) (Fin 2) ℂ)‖ < 6 / 5 := by
  intro B hB x hx
  have hr0 : 0 ≤ r :=
    (norm_nonneg _).trans (isBackgroundCoordinates_backgroundCoordinates D.L N K (hcoord B hB)).1.le
  have h := norm_backgroundCoordinates_gauge_le_of_pillar D hN hd hL ho ho' hΩ hR hΦ hi₀ hy hfree
    haorb haorbc haorbM hcoord hs hs' hr hrs hsr hα hαp hαc hϖ' hsc B hB r hr0
    (fun l _ _ ↦ norm_innerExtend_backgroundCoordinates_le (hcoord B hB) l) x hx
  have he := Real.exp_le_exp.2 hcu
  have h1 := h.1.trans he
  have h2 := h.2.trans he
  have h425 : Real.exp (2 / 25) * Real.exp (2 / 25) < 6 / 5 := by
    rw [← Real.exp_add]
    have h3 := Real.exp_bound_div_one_sub_of_interval (show (0 : ℝ) ≤ 2 / 25 + 2 / 25 by norm_num)
      (show (2 : ℝ) / 25 + 2 / 25 < 1 by norm_num)
    have h4 : 1 / (1 - (2 / 25 + 2 / 25 : ℝ)) < 6 / 5 := by norm_num
    linarith
  exact ⟨h1, h2, (mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le).trans_lt h425⟩

omit [Fintype ι] [LinearOrder ι] in
/-- **Witness of the radius conditions at the coordinate radius** of
`norm_backgroundCoordinates_gauge_mul_norm_inv_lt_of_pillar`: for every level spacing `ξ_y` of the
tower (`ξ_y ≤ 1`), there are `s' > 0` and a coordinate radius `r > 0` with `8 s' ≤ r_st`, `r < 1`,
`r / (1 - r) ≤ e^{s'} - 1`, `2 ξ_y r / L < c_plain`, `ξ_y r < c_av` and `c_u ξ_y r ≤ 2/25`. -/
theorem coordinateRadius_choice {d : ℕ} (hd : 0 < d) (L : ℕ) [NeZero L] (i₀ : ℕ) :
    ∃ s' r : ℝ, 0 < s' ∧ 8 * s' ≤ straighteningRadius d L ∧ 0 < r ∧ r < 1 ∧
      r / (1 - r) ≤ Real.exp s' - 1 ∧
      2 * (levelSpacing L i₀ * r / L) < plainAveragePerturbationRadius d L ∧
      levelSpacing L i₀ * r < flatAveragingRadius d L ∧
      (2 * straighteningKappa d L + (d : ℝ) * plainAverageConstant d L * L) / ((L : ℝ) - 1) *
        (levelSpacing L i₀ * r) ≤ 2 / 25 := by
  obtain ⟨s', r₀, hs', hsr, hr₀, hr₁, hrs⟩ := coordinateRadius_hypotheses d L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hκ : 0 ≤ straighteningKappa d L := by
    unfold straighteningKappa
    exact inv_nonneg.2 (straighteningRadius_pos _ _).le
  have hcu0 : 0 ≤ (2 * straighteningKappa d L + (d : ℝ) * plainAverageConstant d L * L) /
      ((L : ℝ) - 1) :=
    div_nonneg (add_nonneg (mul_nonneg zero_le_two hκ) (mul_nonneg (mul_nonneg
      (Nat.cast_nonneg _) (plainAverageConstant_pos _ _).le) (Nat.cast_nonneg _))) (by linarith)
  set c := (2 * straighteningKappa d L + (d : ℝ) * plainAverageConstant d L * L) /
    ((L : ℝ) - 1) with hc
  have hp := plainAveragePerturbationRadius_pos d L
  have hf := flatAveragingRadius_pos hd L
  have hξ0 := levelSpacing_nonneg L i₀
  have hξ1 : levelSpacing L i₀ ≤ 1 := by
    unfold levelSpacing
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  set r := min r₀ (min (plainAveragePerturbationRadius d L / 4)
    (min (flatAveragingRadius d L / 2) (2 / (25 * (c + 1))))) with hr
  have hc1 : 0 < 25 * (c + 1) := by positivity
  have hr0 : 0 < r := lt_min hr₀ (lt_min (by positivity) (lt_min (by positivity)
    (by positivity)))
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hrp : r ≤ plainAveragePerturbationRadius d L / 4 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hrf : r ≤ flatAveragingRadius d L / 2 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hrc : r ≤ 2 / (25 * (c + 1)) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hξr : levelSpacing L i₀ * r ≤ r := mul_le_of_le_one_left hr0.le hξ1
  have hξr0 : 0 ≤ levelSpacing L i₀ * r := mul_nonneg hξ0 hr0.le
  refine ⟨s', r, hs', hsr, hr0, hrr₀.trans_lt hr₁, ?_, ?_, ?_, ?_⟩
  · exact le_trans (div_le_div₀ hr₀.le hrr₀ (by linarith) (by linarith)) hrs
  · have : levelSpacing L i₀ * r / L ≤ levelSpacing L i₀ * r := div_le_self hξr0 hL1
    linarith
  · linarith
  · have h1 : c * (levelSpacing L i₀ * r) ≤ c * r := mul_le_mul_of_nonneg_left hξr hcu0
    have h2 : c * r ≤ c * (2 / (25 * (c + 1))) := mul_le_mul_of_nonneg_left hrc hcu0
    have h3 : c * (2 / (25 * (c + 1))) ≤ 2 / 25 := by
      rw [mul_div_assoc', div_le_div_iff₀ hc1 (by norm_num)]
      nlinarith
    linarith

end Identification

end LargeField

end LatticeGauge
