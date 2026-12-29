/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryMeasures
public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotCoefficient

/-!
# The vacuum constants of the histories and the created cells of a region

`YM3/YM3_main.tex` (upstream `5d883a6`), §vacuum-bounds L59243–59389 and L60875–60888, the
objects read by II-203-9 (iv) (L62891–62905), at the step `k → k + 1` (level-`k` bonds, cells of
`𝒫_{k+1}`, level-`(k + 1)` sites):

* `levelSiteCount k Y`: `#_{k+1}(Y) = #(Y ∩ 𝕋^{(k+1)})` (L59249–59250); `nonpivotBondCount k Y`:
  `B_k(Y)`, the positive nonpivot level-`k` bonds of `Y` (L59355–59357), the bonds with an
  endpoint in `Y` (L59475–59476: "a missing bond of a region is an inner bond of its complement")
  that are not level pivots (`stepBonds`).
* `vacuumBondCoefficient`, `vacuumSiteCoefficient`, `vacuumInnerCoefficient`: `co^b_k`, `co^s_k`,
  `co^i_k` (II-192-10, L59310–59316).
* `normalizerConstant k X b`: `𝗇^{(k+1)}(X, b)` (II-45-8, L59255–59266), the unnormalised normalizer
  term `N^{un}(X, b; P₀)` at the vacuum pair of the actual normalizer
  (`normalizerBond_eq_sub_normalizerConstant`); `pointedNormalizerConstant`: `𝗇^{(k+1)}(X, z)`,
  the vacuum family `vn^{(k+1)}` (L59300–59306).
* `regularVacuum k X z`: `vl^{(k+1)}(X, z) = E^{(k+1)}(X, 𝟏, z)` (L59300–59303), the regular family
  of the prefix `(x₀, …, x_k)` (`regularFinite`) at the vacuum pair; its coupling slot is not read
  (`regularFinite_apply_coupling`).
* `stepVacuumExtensive k Ω Λ`: `𝖭^{(k)}(Ω, Λ)` (II-97-4); `stepVacuumConstant k Ω Λ`:
  `𝖤^{(k)}(Ω, Λ)` (II-97-6, L59364–59371); `labelVacuumConstant h k`: `𝓔_{k,𝒮(h)}` and
  `vacuumConstant k`: `E_{(k)}` (II-97-8, L59379–59389). At the full label `E_{(k)} + 𝓔_{k,𝒮} = 0`
  (`vacuumConstant_add_labelVacuumConstant_of_full`, L59434–59435).
* `createdCountIn h k X`: `n_{k+1}^cr(h; X)`, the created cells of step `k + 1` contained in `X`
  (L60886–60888); `createdCountIn_univ`: on the whole torus it is `n_{k+1}^cr(h)`.

The coefficients `co^b`, `co^i` are the printed `SU(2)` values (`σ_H = (2π²)⁻¹`, `dim 𝔰𝔲(2) = 3`);
`co^s` has `L^d - 1` noncentral sites per block (`d = #ι`, the printed `L³ - 1`), as the gauge
factor `gaugeFactor`. At a pivot `𝗇^{(k+1)}(X(c), b₀(c)) = 6 log L`
(`normalizerConstant_levelPivotLink`, `d = 3`, `SU(2)`). The local families are complex valued as
constructed; the reality of `vl`, of `vn` at the nonpivot bonds and of the constants of II-97-8
(II-45-65, II-192-21) is owed (Divergences YM3-HIST-CONSTANTS).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-! ### The coupling slot of the regular families -/

section Coupling

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Fintype κ]
  [DecidableEq κ]

/-- **A progression of coupling-blind steps is coupling blind**: if no step output reads the
coupling slot of `PointedTerms`, no slot of the prescribed-prefix progression does. -/
theorem prescribedProgression_apply_coupling {L N K M : ℕ}
    (step : (h : ℕ) → ℝ → EarlierArray ι n L N K M h → Pointed ι n L N K M)
    (hstep : ∀ h t old i X z g g' P, step h t old i X z g P = step h t old i X z g' P) :
    ∀ (j : ℕ) (p : Prefix j) (i : ℕ) (X : Region ι L N K M i)
      (z : ι → ZMod (towerSize L N (K - i))) (g g' : ℝ) (P : Pair ι n (BareSite ι L N K)),
      prescribedProgression L step j p i X z g P = prescribedProgression L step j p i X z g' P
  | 0, p, i, X, z, g, g', P => hstep _ _ _ i X z g g' P
  | j + 1, p, i, X, z, g, g', P => by
    by_cases hi : i = j + 2
    · subst hi
      rw [prescribedProgression_succ_last]
      exact hstep _ _ _ _ X z g g' P
    · rw [prescribedProgression_succ_of_ne step j p hi]
      exact prescribedProgression_apply_coupling step hstep j (Fin.init p) i X z g g' P

/-- **The actual step does not read the coupling slot** (L42300–42307: the normalizer is
independent of the couplings, and the descent of the fluctuation sum has no coupling slot). -/
theorem actualStep_apply_coupling (D : ConstructionData ι n)
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (N K k : ℕ) (t : ℝ)
    (old : EarlierArray ι n D.L N K D.M k) (i : ℕ) (X : Region ι D.L N K D.M i)
    (z : ι → ZMod (towerSize D.L N (K - i))) (g g' : ℝ) (P : Pair ι n (BareSite ι D.L N K)) :
    actualStep D β N K k t old i X z g P = actualStep D β N K k t old i X z g' P := by
  by_cases hi : i = k + 1
  · subst hi
    unfold actualStep
    split
    next h =>
      have : NeZero D.L := ⟨h.1⟩
      have : NeZero N := ⟨h.2.1⟩
      have : NeZero (cubeCount (towerSize D.L N K) D.w D.L k) := ⟨h.2.2.1⟩
      have : NeZero (cubeCount (towerSize D.L N K) D.M D.L k) := ⟨h.2.2.2⟩
      rw [realStepOutput_succ, realStepOutput_succ]
      rfl
    next => rfl
  · rw [actualStep_of_ne D β N K k t old hi]
    rfl

/-- **The regular families do not read the coupling slot**: every slot of `regularFinite` is an
actual step output (`actualStep_apply_coupling`). -/
theorem regularFinite_apply_coupling (D : ConstructionData ι n)
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (j : ℕ) (p : Prefix j) (N K i : ℕ)
    (X : Region ι D.L N K D.M i) (z : ι → ZMod (towerSize D.L N (K - i))) (g g' : ℝ)
    (P : Pair ι n (BareSite ι D.L N K)) :
    regularFinite D β j p N K i X z g P = regularFinite D β j p N K i X z g' P := by
  classical
  unfold regularFinite
  split
  · exact prescribedProgression_apply_coupling _
      (fun h t old i X z g g' P ↦ actualStep_apply_coupling D β N K h t old i X z g g' P)
      j p i X z g g' P
  · rfl

end Coupling

/-! ### The pivot value of the normalizer constants -/

section Pivot

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] [DecidableEq n] [NeZero L] [NeZero N] in
/-- **`dim_ℂ 𝔰𝔩(n, ℂ) = n² - 1`**: the traceless matrices are the kernel of the trace, which is
onto (rank–nullity). -/
theorem finrank_tracelessSubmodule [Nonempty n] :
    Module.finrank ℂ (tracelessSubmodule n) = Fintype.card n ^ 2 - 1 := by
  classical
  have hs : Function.Surjective (Matrix.traceLinearMap n ℂ ℂ) := fun c ↦
    ⟨Matrix.diagonal (Pi.single (Classical.arbitrary n) c), by
      simp [Matrix.traceLinearMap_apply, Matrix.trace_diagonal]⟩
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap n ℂ ℂ)
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_self, Module.finrank_matrix,
    Module.finrank_self, mul_one] at h
  rw [tracelessSubmodule, sq, ← h, Nat.add_sub_cancel_left]

/-- **The pivot terms at the vacuum are `6 log L`** (YM3_main.tex II-45-8, L59255–59262: the value
`6 log L` at `b = b₀(c)`; L38548, L38566–38568): at `d = 3`, `G = SU(2)` and odd `L`, the pivot
term of the vacuum pair `P₀ = (𝟏, 0)` is `z_c(P₀) = -Log det (L m_c(𝟏)) = 6 log L`, since
`m_c(𝟏) = L⁻³` (`pivotCoefficient_one`, `pivotLog_smul_one`). -/
theorem pairPivotTerm_vacuum (hL : Odd L) (hι : Fintype.card ι = 3) (hn : Fintype.card n = 2)
    (k : ℕ) (c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι) :
    pairPivotTerm L N K k ((1, 0) : Pair ι n (BareSite ι L N K)) c = 6 * (Real.log L : ℂ) := by
  have hne : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  have hV : Module.finrank ℂ (tracelessSubmodule n) = 3 := by
    rw [finrank_tracelessSubmodule, hn]
    norm_num
  have h1 : complexLevelAverage L N (K - k) k
      (fun l ↦ ((1, 0) : Pair ι n (BareSite ι L N K)).1 (castLink _ _ l)) = 1 :=
    complexLevelAverage_one _ _
  have h2 : stepField L N K k (1 : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι →
      (Matrix n n ℂ)ˣ) = 1 := funext fun _ ↦ rfl
  rw [pairPivotTerm, h1, h2, pivotNormalizerTerm, pivotCoefficient_one hL c, hι,
    ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_one]
  exact pivotLog_smul_one hV (Nat.pos_of_ne_zero (NeZero.ne L))

end Pivot

/-- **The bond coefficient** `co^b_k = log σ_H - (3/2) y_k`, `σ_H = (2π²)⁻¹`, `y_k = log x_k`
(II-192-10, L59310–59316; `σ_H` the Haar normalisation of `SU(2)` in the regional fibre chart,
L62337–62339). -/
noncomputable def vacuumBondCoefficient (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  Real.log (2 * Real.pi ^ 2)⁻¹ - 3 / 2 * Real.log (x k)

/-- **The inner coefficient** `co^i = (3/2) log(2π)` (II-192-10, L59310–59316). -/
noncomputable def vacuumInnerCoefficient : ℝ :=
  3 / 2 * Real.log (2 * Real.pi)

namespace ConstructionData

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Fintype κ]
  [DecidableEq κ] (D : ConstructionData ι n) (x : ℕ → ℝ) (N K : ℕ) [NeZero D.L] [NeZero N]
  (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))

/-! ### Counts -/

/-- **The level count** `#_{k+1}(Y) = #(Y ∩ 𝕋^{(k+1)})` (L59249–59250) of a region `Y` of cells
of `𝒫_{k+1}`: the number of level-`(k + 1)` sites in `Y`. -/
noncomputable def levelSiteCount (k : ℕ) (Y : Set (D.HistoryCell x N K (k + 1))) : ℕ :=
  (D.topCell x N K k ⁻¹' Y).ncard

/-- **The nonpivot bond count** `B_k(Y)` (L59355–59357: "the number of positive nonpivot level-`k`
bonds of `Y`"): the positive level-`k` bonds with an endpoint in `Y` which are not level pivots
(`stepBonds`; a missing bond is an inner bond of the complement, L59475–59476). -/
noncomputable def nonpivotBondCount (k : ℕ) (Y : Set (D.HistoryCell x N K (k + 1))) : ℕ :=
  (D.stepBonds x N K k Y).ncard

/-! ### The extensive coefficients -/

/-- **The site coefficient** `co^s_k = -(L³ - 1) log 𝗓(x_k, ε_k)` (II-192-10): `L^d - 1`
noncentral sites per block (`d = #ι`; the printed `L³ - 1` at `d = 3`), `𝗓` the normaliser of
the gauge factor (`gaugeFixingNormalizer`, I-3-67) at `ε_k = A₀ g_k y_k^{𝔭₀}`
(`smallFieldThreshold`), the constants of `stepGaugeFactor`. -/
noncomputable def vacuumSiteCoefficient (k : ℕ) : ℝ :=
  -(((D.L : ℝ) ^ Fintype.card ι - 1) * Real.log (gaugeFixingNormalizer (x k)⁻¹
    (smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x k))⁻¹) (specialUnitaryHaar n)))

/-- **The extensive vacuum part**
`𝖭^{(k)}(Ω, Λ) = co^b_k B_k(Ω) + co^s_k #_{k+1}(Ω) + co^i_k B_k(Λ)` (II-97-4, L59359–59363) of
regions `Ω ⊇ Λ` of cells of `𝒫_{k+1}`. -/
noncomputable def stepVacuumExtensive (k : ℕ) (Ω Λ : Set (D.HistoryCell x N K (k + 1))) : ℝ :=
  vacuumBondCoefficient x k * D.nonpivotBondCount x N K k Ω +
    D.vacuumSiteCoefficient x k * D.levelSiteCount x N K k Ω +
    vacuumInnerCoefficient * D.nonpivotBondCount x N K k Λ

/-! ### The local vacuum families -/

/-- **The normalizer constants** `𝗇^{(k+1)}(X, b)` (II-45-8, L59255–59266) of the step `k → k + 1`:
`-½ E^N(X; P₀, b)` at the nonpivot bonds with `S_N(b) ⊆ X`, `z_c(P₀)` at `b = b₀(c)`,
`X = X(c)`, and `0` otherwise, i.e. the unnormalised normalizer term `N^{un}(X, b; P₀)`
(`normalizerUnnormalizedOn`) at the vacuum pair `P₀ = (𝟏, 0)` of the actual normalizer
(`normalizerBond`: clearance `r_N`, centre `c_N`, flat gap `(6 C_L)⁻¹`, rate `δ_cv/(4L)`, the
actual forms `normalizerForm` and pivot terms `pairPivotTerm`). -/
noncomputable def normalizerConstant (k : ℕ) (X : Region ι D.L N K D.M (k + 1))
    (b : D.HistoryBond N K k) : ℂ :=
  normalizerUnnormalizedOn D.L N K D.M k D.normalizerClearance
    (normalizerCentre (flatGap D.flatGapConstant) (resolventCoefficientBound ι
      (flatGap D.flatGapConstant) D.Ca (connectedFormRate D.L D.δcv)))
    (normalizerForm D N K β k ((1, 0) : Pair ι n (BareSite ι D.L N K)))
    (pairPivotTerm D.L N K k ((1, 0) : Pair ι n (BareSite ι D.L N K))) X b

/-- **The normalizer bond terms are the normalizer constants subtracted** (II-44-18, II-45-8):
`N(X, b; P) = N^{un}(X, b; P) - 𝗇^{(k+1)}(X, b)`. -/
theorem normalizerBond_eq_sub_normalizerConstant (k : ℕ) (X : Region ι D.L N K D.M (k + 1))
    (b : D.HistoryBond N K k) (P : Pair ι n (BareSite ι D.L N K)) :
    normalizerBond D N K (flatGap D.flatGapConstant) D.Ca (connectedFormRate D.L D.δcv) β k X b P =
      normalizerUnnormalizedOn D.L N K D.M k D.normalizerClearance
        (normalizerCentre (flatGap D.flatGapConstant) (resolventCoefficientBound ι
          (flatGap D.flatGapConstant) D.Ca (connectedFormRate D.L D.δcv)))
        (normalizerForm D N K β k P) (pairPivotTerm D.L N K k P) X b -
      D.normalizerConstant N K β k X b :=
  rfl

/-- **The normalizer constant at a pivot is `6 log L`** (YM3_main.tex II-45-8, L59255–59262,
second case: `𝗇^{(k+1)}(X, b₀(c)) = 6 log L` at `X = X(c)`, the coarse cubes of the end points of
`c`, and `0` at the other regions; II-45-65 "the real pivot value"): at `d = 3`, `G = SU(2)`, odd
`L` and `k < K` (`normalizerUnnormalizedOn_levelPivotLink`, `pairPivotTerm_vacuum`). -/
theorem normalizerConstant_levelPivotLink (hL : Odd D.L) (hι : Fintype.card ι = 3)
    (hn : Fintype.card n = 2) {k : ℕ} (hk : k < K) (X : Region ι D.L N K D.M (k + 1))
    (c : LatticeLink (ι → ZMod (towerSize D.L N (K - (k + 1)))) ι) :
    D.normalizerConstant N K β k X (levelPivotLink D.L N K k c) =
      if X = linkCubes D.L N K D.M (k + 1) c then 6 * (Real.log D.L : ℂ) else 0 := by
  rw [normalizerConstant, normalizerUnnormalizedOn_levelPivotLink hL hk,
    pairPivotTerm_vacuum hL hι hn]

/-- **The pointed normalizer constants** `𝗇^{(k+1)}(X, z) = ∑_b h_z(b) 𝗇^{(k+1)}(X, b)` (II-45-8),
the local vacuum family `vn^{(k+1)}(X, z)` (L59304–59306). -/
noncomputable def pointedNormalizerConstant (k : ℕ) (X : Region ι D.L N K D.M (k + 1))
    (z : ι → ZMod (towerSize D.L N (K - (k + 1)))) : ℂ :=
  tentPointed D.L N K k (D.normalizerConstant N K β k X) z

/-- **The regular vacuum family** `vl^{(k+1)}(X, z) = E^{(k+1)}(X, 𝟏, z)` (L59300–59303): the
regular family of level `k + 1` of the prefix `(x₀, …, x_k)` (`regularFinite`) at the vacuum
pair; the coupling slot `0` is not read (`regularFinite_apply_coupling`). -/
noncomputable def regularVacuum (k : ℕ) (X : Region ι D.L N K D.M (k + 1))
    (z : ι → ZMod (towerSize D.L N (K - (k + 1)))) : ℂ :=
  regularFinite D β k (fun i ↦ x i) N K (k + 1) X z 0 (1, 0)

/-! ### The step, label and accumulated vacuum constants -/

open Classical in
/-- **The step vacuum constant** `𝖤^{(k)}(Ω, Λ)` (II-97-6, L59364–59371):
`𝖭^{(k)}(Ω, Λ) + ∑_{X ∈ 𝒟_{k+1}, X ⊂ Λ} {∑_{z ∈ X ∩ Λ^{∼-1}} vl^{(k+1)}(X, z) +
∑_{z ∈ X} vn^{(k+1)}(X, z)}`, `𝒟_{k+1}` the localisation domains of the cubes of side `M L^{k+1}`
(`IsLocalizationDomain`), `X ⊂ Λ` as sets of bare sites, `z` the level-`(k + 1)` sites of `X`
(`domainPoints`) and `Λ^{∼-1}` taken in `𝒫_{k+1}` (L59251–59252); `𝖭` alone when the torus has no
cube of level `k + 1`. -/
noncomputable def stepVacuumConstant (k : ℕ) (Ω Λ : Set (D.HistoryCell x N K (k + 1))) : ℂ :=
  (D.stepVacuumExtensive x N K k Ω Λ : ℂ) +
    if h : cubeCount (towerSize D.L N K) D.M D.L (k + 1) ≠ 0 then
      haveI : NeZero (cubeCount (towerSize D.L N K) D.M D.L (k + 1)) := ⟨h⟩
      ∑ X ∈ univ.filter fun X : Region ι D.L N K D.M (k + 1) ↦
          IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L (k + 1)) X ∧
            LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) X ⊆
              D.coarseCell x (towerSize D.L N K) (k + 1) ⁻¹' Λ,
        ((∑ z ∈ univ.filter fun z ↦ z ∈ domainPoints D.L N K D.M (k + 1) X ∧
              D.topCell x N K k z ∈ cubeInterior 1 Λ, D.regularVacuum x N K β k X z) +
          ∑ z ∈ univ.filter fun z ↦ z ∈ domainPoints D.L N K D.M (k + 1) X,
            D.pointedNormalizerConstant N K β k X z)
    else 0

/-- **The label vacuum constant** `𝓔_{k,𝒮(h)} = -∑_{j<k} 𝖤^{(j)}(Ω_{j+1}, Λ_{j+1})` (II-97-8,
L59379–59381) of a history, at the regions `Ω_{j+1} = historyDomain h j` and
`Λ_{j+1} = historyRest h j` of its label `𝒮(h)` (`historyLabel`). -/
noncomputable def labelVacuumConstant (h : D.HistoryRecord x N K) (k : ℕ) : ℂ :=
  -∑ j ∈ range k,
    D.stepVacuumConstant x N K β j (D.historyDomain x N K h j) (D.historyRest x N K h j)

/-- **The accumulated vacuum constant** `E_{(k)} = ∑_{j<k} 𝖤^{(j)}(T_ℓ, T_ℓ)` (II-97-8,
L59382–59383; II-203-9 (iv), L62903–62905). -/
noncomputable def vacuumConstant (k : ℕ) : ℂ :=
  ∑ j ∈ range k, D.stepVacuumConstant x N K β j Set.univ Set.univ

/-- **At the full label the vacuum deficits vanish** (L59434–59435: "For the label with
`Ω_n = Λ_n = T_ℓ` every deficit is zero"): `E_{(k)} + 𝓔_{k,𝒮(h)} = 0` when every region of the
label of `h` up to `k` is the whole torus. -/
theorem vacuumConstant_add_labelVacuumConstant_of_full (h : D.HistoryRecord x N K) (k : ℕ)
    (hΩ : ∀ j < k, D.historyDomain x N K h j = Set.univ)
    (hΛ : ∀ j < k, D.historyRest x N K h j = Set.univ) :
    D.vacuumConstant x N K β k + D.labelVacuumConstant x N K β h k = 0 := by
  rw [labelVacuumConstant, vacuumConstant, ← sub_eq_add_neg, sub_eq_zero]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [hΩ j (mem_range.1 hj), hΛ j (mem_range.1 hj)]

/-! ### The created cells of a region -/

/-- **The created cells in a region** `n_{k+1}^cr(h; X)` (L60886–60888: "for a final component `X`
of `Z_k(h)`, let `n_t^cr(h; X)` count those cells of `W_t` contained in `X`"), at `t = k + 1`, for
a set `X` of bare sites: the created cells of the step (`createdCells`) whose bare sites lie in
`X`. -/
noncomputable def createdCountIn (h : D.HistoryRecord x N K) (k : ℕ)
    (X : Set (BareSite ι D.L N K)) : ℕ :=
  {c ∈ D.createdCells x N K h k | D.coarseCell x (towerSize D.L N K) (k + 1) ⁻¹' {c} ⊆ X}.ncard

omit [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
/-- **On the whole torus** `n_{k+1}^cr(h; T_ℓ) = n_{k+1}^cr(h)`. -/
theorem createdCountIn_univ (h : D.HistoryRecord x N K) (k : ℕ) :
    D.createdCountIn x N K h k Set.univ = D.createdCount x N K h k := by
  simp [createdCountIn, createdCount]

end ConstructionData

end LatticeGauge.LargeField
