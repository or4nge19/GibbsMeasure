/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryDomainGeometry
public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryGroupMean
public import GibbsMeasure.Model.LatticeGauge.LargeField.AveragingIteration

/-!
# The domain check of the history measures

`YM3/YM3_main.tex` (upstream `5d883a6`), §history-measure-proof (L34030–34093): "We must first
show that the contour means in that factor exist on the selected history; the density tests
provide this domain check."

* `plaquetteHolonomy_comp_castLink`: a field read through `castLink` between tori of the same
  side has the plaquette variables of the cast plaquette.
* `norm_plaquetteHolonomy_blockField_zero_sub_one_lt`: **(II-5-41) at `j = 0`** (L34036–34044):
  "For `j = 0`, the stronger bound `ε_0` follows directly from the test: a one-bond extension of
  `□` lies in `□^∼`" — if the bare density test of `□` passes, every bare plaquette with a corner
  in `□` has `|∂V_0(p) - 1| < ε_0`.
* `densityPass_of_mem_gaugeSites_succ`, `densityPass_of_mem_gaugeSites_zero`: **the domain
  geometry of the domain check** (L34063–34084): for a site `y ∈ P_t″` of step `t = j + 1`, every
  level-`j` site of its block lies in a test cube of level `j` that passes on the support of
  `𝟏_{h|_j} 𝟏_t^P` — for `t ≥ 2` the block lies in `Λ_{t-1} ⊂ Ω_{t-1}` (eq:history-step-domain
  puts `y` outside the hull of `Λ_{t-1}ᶜ`), whose test cubes were selected and did not fail; for
  `t = 1` it lies in `P_0ᶜ` (eq:history-first-domain), whose bare cubes passed.
* `hasUniqueGroupMean_of_domainCheck`: **the domain check** (L34082–34093): under the source's
  hypothesis `ε_j ≤ c₂^SO` (L33859) and (II-5-41) at the level-`j` density tests, every mean
  `V_j(y, x)` of `𝔊_j(V_j; P_t″)` exists — the plaquettes over the block of `y` have curvature
  `< 2ε_j ≤ ω_M` (`2 c₂^SO ≤ ϖ′_L < ω_M`), and I-3-37 applies
  (`hasUniqueGroupMean_blockContours_of_isPlaquetteBoundOver`). At `j = 0` (II-5-41) is the
  theorem above; for `j ≥ 1` it is the premise `h541`, the curvature bound of a passed density
  test, PROVED in `HistoryOrbitDatum` (`norm_plaquetteHolonomy_blockField_sub_one_lt_two_mul`, at
  `SU(2)`, `d = 3`), whose `forall_hasUniqueGroupMean_of_domainCheck_fin_two` and
  `sum_historyComplexMeasure_eq_fin_two` are the forms without `h541`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

section Cast

variable {ι : Type*} [LinearOrder ι] {G : Type*} [Group G]

/-- **The plaquette variables of a field read through `castLink`** between tori of the same side
are those of the cast plaquette. -/
theorem plaquetteHolonomy_comp_castLink {a b : ℕ} (h : a = b)
    (F : LatticeLink (ι → ZMod b) ι → G) (p : LatticePlaquette (ι → ZMod a) ι) :
    plaquetteHolonomy (Pi.single · 1) (fun l ↦ F (castLink a b l)) p =
      plaquetteHolonomy (Pi.single · 1) F
        ⟨castSite ι a b p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ := by
  subst h
  simp only [castLink_self, castSite_self]

/-- **Two corners of a plaquette are within `4` in the sup distance** (via its site). -/
theorem torusSupDist_le_of_mem_corners [Fintype ι] {m : ℕ} [NeZero m]
    {p : LatticePlaquette (ι → ZMod m) ι} {c c' : ι → ZMod m}
    (hc : c ∈ p.corners (Pi.single · 1)) (hc' : c' ∈ p.corners (Pi.single · 1)) :
    ZMod.torusSupDist c' c ≤ 4 := by
  have hstep (w : ι → ZMod m) (μ : ι) : ZMod.torusSupDist (w + Pi.single μ 1) w ≤ 1 := by
    rw [ZMod.torusSupDist_le_iff]
    intro ν
    by_cases hνμ : ν = μ
    · subst hνμ
      simp only [Pi.add_apply, Pi.single_eq_same, add_sub_cancel_left]
      exact ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq (a := (1 : ZMod m)) (k := 1) (by simp)
    · simp [Pi.single_eq_of_ne hνμ]
  have hsite (d : ι → ZMod m) (hd : d ∈ p.corners (Pi.single · 1)) :
      ZMod.torusSupDist d p.site ≤ 2 := by
    rw [corners_eq] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · simp
    · exact (hstep _ _).trans (by norm_num)
    · exact (hstep _ _).trans (by norm_num)
    · exact (ZMod.torusSupDist_triangle _ (p.site + Pi.single p.dir1 1) _).trans
        (add_le_add (hstep _ _) (hstep _ _))
  calc ZMod.torusSupDist c' c ≤ ZMod.torusSupDist c' p.site + ZMod.torusSupDist p.site c :=
        ZMod.torusSupDist_triangle _ _ _
    _ ≤ 2 + 2 := add_le_add (hsite c' hc') (by rw [ZMod.torusSupDist_comm]; exact hsite c hc)
    _ = 4 := rfl

end Cast

namespace ConstructionData

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) (x : ℕ → ℝ) (N K : ℕ) [NeZero D.L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- The embedding of the sites of the bare level is the identity. -/
theorem levelEmbedN_sub_zero (y : ι → ZMod (towerSize D.L N (K - 0))) :
    levelEmbedN D.L N K (K - 0) y = y := by
  have h := towerIndex_levelEmbedN (L := D.L) (N := N) (Nat.sub_le K 0) y
  have h2 : towerIndex D.L N K (K - 0) (levelEmbedN D.L N K (K - 0) y) =
      levelEmbedN D.L N K (K - 0) y := towerIndex_self _
  exact h2.symm.trans h

/-- **(II-5-41) at `j = 0`** (YM3_main.tex L34036–34044: "For `j = 0`, the stronger bound `ε_0`
follows directly from the test: a one-bond extension of `□` lies in `□^∼`"): if the bare density
test `χ_0(□)` passes at `V_0 = U` (`densityPass` at level `0`: the bare plaquettes in `□^∼` are
within `ε_0` of `1`, L33611), every bare plaquette with a corner in `□` has `|∂V_0(p) - 1| < ε_0`,
`ε_0 = A₀ g_0 y_0^{𝔭₀}` (`smallFieldThreshold`), when the layer cubes of level `0` tile the
torus. -/
theorem norm_plaquetteHolonomy_blockField_zero_sub_one_lt (hD : D.HistoryAdmission)
    (hside : D.M₂ * D.cellLength x 0 * D.L ^ 0 ∣ towerSize D.L N K)
    (q : D.HistoryCube x N K 0) {U : LevelField ι n D.L N K}
    (hU : D.blockField N K 0 U ∈ D.densityPass N K x 0 q)
    (p : LatticePlaquette (ι → ZMod (towerSize D.L N (K - 0))) ι)
    (hp : ∃ c ∈ p.corners (Pi.single · 1),
      c ∈ D.levelSitesOf N K 0 (D.densityCube x (towerSize D.L N K) 0 ⁻¹' {q})) :
    ‖((plaquetteHolonomy (Pi.single · 1) (D.blockField N K 0 U) p :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ <
      smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x 0))⁻¹ := by
  classical
  obtain ⟨c, hc, hcq⟩ := hp
  have hcq' : c ∈ D.densityCube x (towerSize D.L N K) 0 ⁻¹' {q} := by
    have h := hcq
    simp only [levelSitesOf, Set.mem_ofPred_eq] at h
    rwa [D.levelEmbedN_sub_zero N K] at h
  -- the layer side is at least `4`
  have hL : 2 ≤ D.L := by linarith [hD.thirteen_le_L]
  have hlayer : 4 ≤ D.M₂ * D.cellLength x 0 * D.L ^ 0 := by
    rw [M₂_eq, cellLength_eq_pow, pow_zero, mul_one]
    have h1 : 4 ≤ D.L ^ 2 := by nlinarith
    have h2 : 1 ≤ D.L ^ D.m₁' := Nat.one_le_pow _ _ (by omega)
    have h3 : 1 ≤ D.L ^ D.cellExponent x 0 := Nat.one_le_pow _ _ (by omega)
    calc 4 ≤ D.L ^ 2 := h1
      _ ≤ D.L ^ 2 * D.L ^ D.m₁' := Nat.le_mul_of_pos_right _ h2
      _ ≤ D.L ^ 2 * D.L ^ D.m₁' * D.L ^ D.cellExponent x 0 := Nat.le_mul_of_pos_right _ h3
  -- every corner lies in `□^∼`
  have hcorners : p.corners (Pi.single · 1) ⊆
      ↑(D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) 0 1 q)) := by
    intro c' hc'
    simp only [siteFinset, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact D.mem_densityNbhd_of_torusSupDist_le N K x (a := 0) q hside
      ((torusSupDist_le_of_mem_corners hc hc').trans hlayer)
      (D.preimage_densityCube_subset_densityNbhd x (towerSize D.L N K) 0 0 q hcq')
  have hpass : D.maxCurvature N K
      (fun b ↦ D.blockField N K 0 U (castLink (towerSize D.L N K) (towerSize D.L N (K - 0)) b))
      (D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) 0 1 q)) <
        smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x 0))⁻¹ := by
    have h := hU
    rw [densityPass, ite_eq_left rfl] at h
    exact h
  have hV : (fun b : LatticeLink (BareSite ι D.L N K) ι ↦
      D.blockField N K 0 U (castLink (towerSize D.L N K) (towerSize D.L N (K - 0)) b)) =
        D.blockField N K 0 U :=
    funext fun b ↦ congrArg (D.blockField N K 0 U) (castLink_self _ b)
  rw [hV] at hpass
  refine lt_of_le_of_lt ?_ hpass
  unfold maxCurvature
  have hmem : p ∈ univ.filter fun p' : LatticePlaquette (BareSite ι D.L N K) ι ↦
      p'.corners (Pi.single · 1) ⊆
        ↑(D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) 0 1 q)) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hcorners⟩
  have hle := Finset.le_sup (f := fun p' : LatticePlaquette (BareSite ι D.L N K) ι ↦
    ‖((plaquetteHolonomy (Pi.single · 1) (D.blockField N K 0 U) p' :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖₊) hmem
  exact_mod_cast hle

/-! ### The geometry of the domain check -/

/-- **The domain geometry at the first step** (YM3_main.tex L34077–34081: "For `t = 1`,
(eq:history-first-domain) instead puts it in `P_0ᶜ`"): if `z ∈ P_1″` (`gaugeSites`) and the bare
site `e` lies in the block `z`, the bare density cube of `e` is not in `P_0`
(`B(P_1″) = (P_1′^{∼1} ∪ P_0′^{∼2})ᶜ`), so on the support of `𝟏_1^P` its test `χ_0` passes. -/
theorem densityPass_of_mem_gaugeSites_zero (hK : 0 < K) (h : D.HistoryRecord x N K)
    {U : LevelField ι n D.L N K} (hU : U ∈ D.plaquettePartEvent x N K (h.stepPart 0) 0)
    {z : ι → ZMod (towerSize D.L N (K - (0 + 1)))} (hz : z ∈ D.gaugeSites x N K h 0)
    {e : BareSite ι D.L N K} (he : towerIndex D.L N K (K - (0 + 1)) e = z) :
    D.blockField N K 0 U ∈
      D.densityPass N K x 0 (D.densityCube x (towerSize D.L N K) 0 e) := by
  classical
  have hz' : D.topCell x N K 0 z ∈ D.gaugeRegion x N K h 0 := by
    unfold gaugeSites at hz
    exact (Finset.mem_filter.1 hz).2
  have hcell : D.coarseCell x (towerSize D.L N K) (0 + 1) e = D.topCell x N K 0 z := by
    rw [D.coarseCell_eq_topCell_towerIndex x N K hK e, he]
  have hq : D.densityCube x (towerSize D.L N K) 0 e ∉ h.bare := by
    intro hq
    have hP : D.coarseCell x (towerSize D.L N K) (0 + 1) e ∈ D.bareHull x N K h.bare :=
      ⟨e, hq, rfl⟩
    rw [hcell] at hP
    exact hz' (Or.inr (subset_cubeNbhd 2 _ hP))
  have hsel := hU.2
  rw [ite_eq_left rfl] at hsel
  have hres := Set.mem_iInter₂.1 hsel.2 _ ⟨Set.mem_univ _, hq⟩
  unfold barePass at hres
  rw [Set.mem_ofPred_eq] at hres
  exact hres

/-- **The domain geometry at a step `t ≥ 2`** (YM3_main.tex L34063–34077: "every test cube inside
`Ω_j^{∼4}` passes [...] For `t ≥ 2`, (eq:history-step-domain) puts `y` at distance at least `5W_t`
from the hull of `Λ_{t-1}ᶜ`, so the double block lies in `Λ_{t-1} ⊂ Ω_{t-1}^{∼4}`"): if
`z ∈ P_t″` (`gaugeSites` of step `t = j + 2`) and the bare site `e` lies in the block `z`, then
the `𝒫_{t-1}`-cell of `e` lies in `Λ_{t-1} ⊆ Ω_{t-1}`, so the test cube of level `t - 1` of `e`
was selected and did not fail, and on the support of the outcome of step `t - 1` its test
`χ_{t-1}` passes; at the admitted constants and the standing assumption
`M Ř_i ≤ L^{m+K-i}` (eq:history-standing, L33561–33564). -/
theorem densityPass_of_mem_gaugeSites_succ (hD : D.HistoryAdmission) {m : ℕ}
    (hN : N = 2 * D.L ^ m) (hst : ∀ i ≤ K, D.M * D.cellLength x i ≤ D.L ^ (m + K - i))
    {j : ℕ} (hj : j + 1 < K) (h : D.HistoryRecord x N K) {U : LevelField ι n D.L N K}
    (hU : U ∈ D.outcomeEvent x N K h j)
    {z : ι → ZMod (towerSize D.L N (K - (j + 1 + 1)))} (hz : z ∈ D.gaugeSites x N K h (j + 1))
    {e : BareSite ι D.L N K} (he : towerIndex D.L N K (K - (j + 1 + 1)) e = z) :
    D.blockField N K (j + 1) U ∈
      D.densityPass N K x (j + 1) (D.densityCube x (towerSize D.L N K) (j + 1) e) := by
  classical
  have hL : 1 < D.L := by linarith [hD.thirteen_le_L]
  have hz' : D.topCell x N K (j + 1) z ∈ D.gaugeRegion x N K h (j + 1) := by
    simpa [gaugeSites] using hz
  have hcell : D.coarseCell x (towerSize D.L N K) (j + 1 + 1) e = D.topCell x N K (j + 1) z := by
    rw [D.coarseCell_eq_topCell_towerIndex x N K hj e, he]
  -- the `𝒫_{j+1}`-cell of `e` lies in `Λ_{j+1}`, hence in `Ω_{j+1}`
  have hZ : D.coarseCell x (towerSize D.L N K) (j + 1) e ∉ (D.historyRegions x N K h j).2 := by
    intro hmem
    refine hz' (Or.inr (subset_cubeNbhd 5 _ ?_))
    rw [← hcell]
    exact ⟨e, hmem, rfl⟩
  have hΩ : D.coarseCell x (towerSize D.L N K) (j + 1) e ∉ (D.historyRegions x N K h j).1 :=
    fun h1 ↦ hZ (D.historyRegions_fst_subset_snd x N K h j h1)
  -- the refinement of `𝒫_{j+1}` by the test cubes of level `j + 1`
  have hdvd : D.L * D.M₂ ∣ D.M := hD.dvd_M
  have hn : D.L * D.M₂ * D.cellLength x (j + 1) * D.L ^ (j + 1) ∣ towerSize D.L N K :=
    (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right hdvd _) _).trans
      (D.coarseSide_dvd_towerSize x N K hL hN (by omega) (hst (j + 1) (by omega)))
  have href := D.coarseCell_eq_comp_densityCube x hdvd hn
  have hsame {e' : BareSite ι D.L N K}
      (he' : D.densityCube x (towerSize D.L N K) (j + 1) e' =
        D.densityCube x (towerSize D.L N K) (j + 1) e) :
      D.coarseCell x (towerSize D.L N K) (j + 1) e' =
        D.coarseCell x (towerSize D.L N K) (j + 1) e := by
    rw [href]
    simp only [Function.comp_apply, he']
  -- the test cube of `e` was not a failed one
  have hfail : D.densityCube x (towerSize D.L N K) (j + 1) e ∉ (h.outcome j).failedP := by
    intro hq
    have hP : D.coarseCell x (towerSize D.L N K) (j + 1) e ∈
        D.testHull x N K j (h.outcome j).failedP := ⟨e, hq, rfl⟩
    refine hΩ ?_
    rcases j with _ | j
    · exact Or.inl (Or.inr (subset_cubeNbhd 4 _ hP))
    · exact Or.inl (Or.inr (subset_cubeNbhd 4 _ hP))
  -- and it was selected
  have hsel : D.densityCube x (towerSize D.L N K) (j + 1) e ∈ D.selectionP x N K h j := by
    rcases j with _ | j
    · intro e' he'
      have hc := hsame he'
      change D.coarseCell x (towerSize D.L N K) (0 + 1) e' ∉ cubeNbhd 1 (D.bareHull x N K h.bare)
      rw [hc]
      intro h1
      exact hΩ (Or.inr (cubeNbhd_mono_left (by norm_num : 1 ≤ 5) _ h1))
    · intro e' he'
      have hc := hsame he'
      change D.coarseCell x (towerSize D.L N K) (j + 1 + 1) e' ∉
        cubeNbhd 4 (D.incomingCells x N K j (D.historyRegions x N K h j).2)
      rw [hc]
      intro h1
      exact hΩ (Or.inr (cubeNbhd_mono_left (by norm_num : 4 ≤ 8) _ h1))
  exact Set.mem_iInter₂.1 hU.1.1.1.2 _ ⟨hsel, hfail⟩

/-! ### The domain check -/

/-- **The domain check of (II-5-73)** (YM3_main.tex L34082–34093): at step `t = j + 1 ≤ K`, on the
support of `𝟏_{h|_j} 𝟏_t^P(𝗉)`, every averaged contour variable `V_j(y, x)` read by the gauge
factor `𝔊_j(V_j; P_t″)` exists (`HasUniqueGroupMean` of the contour family of every noncentral
site of the blocks of `P_t″`, I-3-48), under the source's hypothesis `ε_j ≤ c₂^SO` of (II-5-73)
(L33859), at `SU(n)`, `#n ≤ 3`, `d = #ι ≤ 3`, the admitted constants and the standing assumption
eq:history-standing (L33561–33564), from (II-5-41) at the passed density tests of level `j`
(`h541`, L34036–34041: "if `χ_j(□) = 1` and `ε_j ≤ c₂^SO`, then `|∂V_j(p) - 1| < 2ε_j` when `p`
has a corner in `□`"; at `j = 0` it is `norm_plaquetteHolonomy_blockField_zero_sub_one_lt` and
`h541` is not read). The plaquettes over the block of `y` then have curvature `< 2ε_j ≤ 2c₂^SO ≤
ϖ′_L < ω_M` (L34082–34093), and I-3-37 gives the means. REDUCTION of the domain check to (II-5-41)
at `j ≥ 1`, which is PROVED at `SU(2)`, `d = 3` in `HistoryOrbitDatum`
(`norm_plaquetteHolonomy_blockField_sub_one_lt_two_mul`). -/
theorem hasUniqueGroupMean_of_domainCheck [Nonempty n] (hn : Fintype.card n < 4)
    (hd : Fintype.card ι ≤ 3) (hD : D.HistoryAdmission) {m : ℕ} (hN : N = 2 * D.L ^ m)
    (hst : ∀ i ≤ K, D.M * D.cellLength x i ≤ D.L ^ (m + K - i)) {j : ℕ} (hj : j < K)
    (hε : smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹ ≤
      iteratedCurvatureRadius (Fintype.card ι) D.L)
    (h541 : 1 ≤ j → ∀ (q : D.HistoryCube x N K j) (U : LevelField ι n D.L N K),
      D.blockField N K j U ∈ D.densityPass N K x j q →
      smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹ ≤
        iteratedCurvatureRadius (Fintype.card ι) D.L →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize D.L N (K - j))) ι,
        (∃ c ∈ p.corners (Pi.single · 1),
          c ∈ D.levelSitesOf N K j (D.densityCube x (towerSize D.L N K) j ⁻¹' {q})) →
        ‖((plaquetteHolonomy (Pi.single · 1) (D.blockField N K j U) p :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ <
          2 * smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹)
    (h : D.HistoryRecord x N K) {U : LevelField ι n D.L N K}
    (hU : U ∈ D.historyEvent x N K h j) (hP : U ∈ D.plaquettePartEvent x N K (h.stepPart j) j)
    {y : ι → ZMod (D.L * towerSize D.L N (K - (j + 1)))}
    (hy : y ∈ noncentralSites D.L (towerSize D.L N (K - (j + 1))) (D.gaugeSites x N K h j)) :
    HasUniqueGroupMean (blockContours D.L (towerSize D.L N (K - (j + 1)))
      (stepField D.L N K j (D.blockField N K j U)) y) := by
  classical
  have hL1 : 1 ≤ D.L := by linarith [hD.thirteen_le_L]
  have hωM : max (2 * smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹) 0 ≤
      meanThreshold D.L := by
    have h1 := two_mul_iteratedCurvatureRadius_le (Fintype.card ι) D.L
    have h2 := oneStepCurvatureRadius_lt_meanThreshold (d := Fintype.card ι) hL1
    have h3 := meanThreshold_pos hL1
    exact max_le (by linarith) h3.le
  have hz : torusBlockIndex D.L (towerSize D.L N (K - (j + 1))) y ∈ D.gaugeSites x N K h j := by
    simp only [noncentralSites, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact hy.1
  refine (hasUniqueGroupMean_blockContours_of_isPlaquetteBoundOver (L := D.L)
    (N := towerSize D.L N (K - (j + 1))) hn hd (le_max_right _ _) hωM ?_).2.1
  intro p hp
  -- the plaquette as a plaquette of the level-`j` torus
  have hab : D.L * towerSize D.L N (K - (j + 1)) = towerSize D.L N (K - j) :=
    (towerSize_sub_eq_mul D.L N hj).symm
  set p' : LatticePlaquette (ι → ZMod (towerSize D.L N (K - j))) ι :=
    ⟨castSite ι _ _ p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ with hp'
  have hhol : ((plaquetteHolonomy (Pi.single · 1)
      (toUnitaryField (stepField D.L N K j (D.blockField N K j U))) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) =
      ((plaquetteHolonomy (Pi.single · 1) (D.blockField N K j U) p' :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) := by
    have h1 : ((plaquetteHolonomy (Pi.single · 1)
        (toUnitaryField (stepField D.L N K j (D.blockField N K j U))) p :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) =
        ((plaquetteHolonomy (Pi.single · 1) (stepField D.L N K j (D.blockField N K j U)) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) := by
      simp only [plaquetteHolonomy, squareHolonomy_eq_pathHolonomy, pathHolonomy_toUnitaryField,
        Matrix.specialUnitaryGroup.coe_toUnitary]
    rw [h1]
    exact congrArg (fun g : Matrix.specialUnitaryGroup n ℂ ↦ (g : Matrix n n ℂ))
      (plaquetteHolonomy_comp_castLink hab (D.blockField N K j U) p)
  rw [hhol]
  -- its site, a level-`j` site of the block of `y`
  have hsite : p'.site ∈ p'.corners (Pi.single · 1) := by
    rw [corners_eq]
    exact Set.mem_insert _ _
  set e : BareSite ι D.L N K := levelEmbedN D.L N K (K - j) p'.site with he_def
  have he : towerIndex D.L N K (K - (j + 1)) e =
      torusBlockIndex D.L (towerSize D.L N (K - (j + 1))) y := by
    have h1 : towerIndex D.L N K (K - j) e = castSite ι _ _ p.site :=
      towerIndex_levelEmbedN (Nat.sub_le K j) _
    rw [D.towerIndex_succ_eq_of_towerIndex_eq_castSite N K hj h1]
    exact hp p.site (by simp)
  have hcorner : ∃ c ∈ p'.corners (Pi.single · 1),
      c ∈ D.levelSitesOf N K j
        (D.densityCube x (towerSize D.L N K) j ⁻¹' {D.densityCube x (towerSize D.L N K) j e}) :=
    ⟨p'.site, hsite, rfl⟩
  rcases j with _ | j
  · -- the first step: the bare test
    have hside : D.M₂ * D.cellLength x 0 * D.L ^ 0 ∣ towerSize D.L N K := by
      have hL : 1 < D.L := by linarith [hD.thirteen_le_L]
      have hM₂ : D.M₂ ∣ D.M := Nat.dvd_trans (Nat.dvd_mul_left _ _) hD.dvd_M
      exact (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right hM₂ _) _).trans
        (D.coarseSide_dvd_towerSize x N K hL hN (Nat.zero_le K) (hst 0 (Nat.zero_le K)))
    have hpass := D.densityPass_of_mem_gaugeSites_zero x N K hj h hP hz he
    have hlt := D.norm_plaquetteHolonomy_blockField_zero_sub_one_lt x N K hD hside _ hpass p'
      hcorner
    have h0 : 0 ≤ ‖((plaquetteHolonomy (Pi.single · 1) (D.blockField N K 0 U) p' :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ := norm_nonneg _
    exact le_max_of_le_left (by linarith)
  · -- a step `t ≥ 2`: the passed tests of level `j + 1` and (II-5-41)
    have hout : U ∈ D.outcomeEvent x N K h j :=
      Set.mem_iInter₂.1 hU j (Finset.mem_range.2 (Nat.lt_succ_self j))
    have hpass := D.densityPass_of_mem_gaugeSites_succ x N K hD hN hst hj h hout hz he
    exact le_max_of_le_left (h541 (by omega) _ U hpass hε p' hcorner).le

/-- **The domain check as the leaf conjunct reads** (YM3_main.tex L34082–34093), at every step
`t = j + 1 ≤ k` of a history: under `ε_j ≤ c₂^SO` for `0 ≤ j < k` (the source's hypothesis of
(II-5-73), L33859) and (II-5-41) at the levels `1 ≤ j < k` (`h541`), every mean of the gauge
factor of the step exists on the support of `𝟏_{h|_j} 𝟏_t^P`. REDUCTION to (II-5-41); without
`h541` at `SU(2)`, `d = 3`: `forall_hasUniqueGroupMean_of_domainCheck_fin_two`. -/
theorem forall_hasUniqueGroupMean_of_domainCheck [Nonempty n] (hn : Fintype.card n < 4)
    (hd : Fintype.card ι ≤ 3) (hD : D.HistoryAdmission) {m : ℕ} (hN : N = 2 * D.L ^ m)
    (hst : ∀ i ≤ K, D.M * D.cellLength x i ≤ D.L ^ (m + K - i)) {k : ℕ} (hk : k ≤ K)
    (hε : ∀ j < k, smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹ ≤
      iteratedCurvatureRadius (Fintype.card ι) D.L)
    (h541 : ∀ j, 1 ≤ j → j < k → ∀ (q : D.HistoryCube x N K j) (U : LevelField ι n D.L N K),
      D.blockField N K j U ∈ D.densityPass N K x j q →
      smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹ ≤
        iteratedCurvatureRadius (Fintype.card ι) D.L →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize D.L N (K - j))) ι,
        (∃ c ∈ p.corners (Pi.single · 1),
          c ∈ D.levelSitesOf N K j (D.densityCube x (towerSize D.L N K) j ⁻¹' {q})) →
        ‖((plaquetteHolonomy (Pi.single · 1) (D.blockField N K j U) p :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ <
          2 * smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹) :
    ∀ j < k, ∀ h : D.HistoryRecord x N K, D.IsHistory x N K (j + 1) h →
      ∀ U ∈ D.historyEvent x N K h j, U ∈ D.plaquettePartEvent x N K (h.stepPart j) j →
      ∀ y ∈ noncentralSites D.L (towerSize D.L N (K - (j + 1))) (D.gaugeSites x N K h j),
        HasUniqueGroupMean (blockContours D.L (towerSize D.L N (K - (j + 1)))
          (stepField D.L N K j (D.blockField N K j U)) y) :=
  fun j hj h _ U hU hP y hy ↦ D.hasUniqueGroupMean_of_domainCheck x N K hn hd hD hN hst
    (by omega) (hε j hj) (fun h1 ↦ h541 j h1 hj) h hU hP hy

end ConstructionData

open Classical in
/-- **(II-5-73) at `SU(2)`, `d ≤ 3`, at the source's hypothesis `ε_j ≤ c₂^SO`, reduced to
(II-5-41)** (YM3_main.tex (II-5-73), L33857–33866: "If `ε_j ≤ c₂^SO` for `0 ≤ j < k` and `ς` is
gauge invariant, then `∑_{h∈ℋ_k} τ_h[ς] = (ℳ^k)_*(ς dU)`"), at the admitted constants and the
standing assumption eq:history-standing on the torus `2L^{m+K}` (L33561–33564): the premise `hE`
is PROVED (`historyEvent_residualGauge_iff_fin_two`), the domain check is PROVED from (II-5-41)
(`forall_hasUniqueGroupMean_of_domainCheck`), whose level-`0` case is PROVED; the only open premise
is `h541`, (II-5-41) at the levels `1 ≤ j < k`. **Reduction** of (II-5-73) to (II-5-41); at
`d = 3` (II-5-41) is PROVED and (II-5-73) holds at the printed hypothesis alone
(`sum_historyComplexMeasure_eq_fin_two`, `HistoryOrbitDatum`). -/
theorem ConstructionData.sum_historyComplexMeasure_eq_of_curvatureBound_fin_two {ι : Type*}
    [Fintype ι] [LinearOrder ι] (D : ConstructionData ι (Fin 2)) (x : ℕ → ℝ) (N K : ℕ)
    [NeZero D.L] [NeZero N] (hd : Fintype.card ι ≤ 3) (hD : D.HistoryAdmission) {m : ℕ}
    (hN : N = 2 * D.L ^ m) (hst : ∀ i ≤ K, D.M * D.cellLength x i ≤ D.L ^ (m + K - i))
    {k : ℕ} (hk : k ≤ K) (hx : ∀ i < k, 1 < x i)
    (hfin : ∀ j ≤ k, {h : D.HistoryRecord x N K | D.IsHistory x N K j h}.Finite)
    (hε : ∀ j < k, smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹ ≤
      iteratedCurvatureRadius (Fintype.card ι) D.L)
    (h541 : ∀ j, 1 ≤ j → j < k → ∀ (q : D.HistoryCube x N K j)
      (U : LevelField ι (Fin 2) D.L N K),
      D.blockField N K j U ∈ D.densityPass N K x j q →
      smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹ ≤
        iteratedCurvatureRadius (Fintype.card ι) D.L →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize D.L N (K - j))) ι,
        (∃ c ∈ p.corners (Pi.single · 1),
          c ∈ D.levelSitesOf N K j (D.densityCube x (towerSize D.L N K) j ⁻¹' {q})) →
        ‖((plaquetteHolonomy (Pi.single · 1) (D.blockField N K j U) p :
            Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ <
          2 * smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹)
    (ς : LevelField ι (Fin 2) D.L N K → ℂ) (hςm : Measurable ς) (hςb : ∃ C, ∀ U, ‖ς U‖ ≤ C)
    (hςu : ∀ (u : BareSite ι D.L N K → Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (U : LevelField ι (Fin 2) D.L N K),
      ς (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = ς U) :
    ∑ h ∈ (hfin k le_rfl).toFinset, D.historyComplexMeasure x N K h k ς =
      ((Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦
        specialUnitaryHaar (Fin 2)).withDensityᵥ ς).map (D.blockField N K k) := by
  have hL : 1 < D.L := by linarith [hD.thirteen_le_L]
  exact D.sum_historyComplexMeasure_eq_of_domainCheck_fin_two x N K hd hD hk hx
    (fun i hi ↦ D.coarseSide_dvd_towerSize x N K hL hN (by omega) (hst (i + 1) (by omega)))
    hfin (D.forall_hasUniqueGroupMean_of_domainCheck x N K (by simp) hd hD hN hst hk hε h541)
    ς hςm hςb hςu

end LatticeGauge.LargeField
