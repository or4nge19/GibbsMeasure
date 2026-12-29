/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryMeasures

/-!
# The strip zones and the local strip background of a history step

`YM3/YM3_main.tex` (upstream `5d883a6`), §history-strip-substitution and
§actual-strip-localization, L44380–44399 (the zones) and L44900–45101 (the local background), at
step `t = k + 1` of a history `h`, on the level-`k` bonds (`HistoryBond N K k`).

* `failedCubeBonds h k`: `𝒩_ℓ = ⋃_{□′⊂R} (□′^{∼2})^{(k)*}` (L44386–44390); the source's
  `𝒩_s = ⋃_{□′⊂Ω_t^{∼-1}∖R} (□′^{∼2})^{(k)*}` is the carrier's `unexploredBonds h k` (`𝔘(R)`,
  L33734–33740, the same set of bonds).
* `stripBonds h k`: `S_t^{pr(k)*}`, `S_t^pr = 𝔖 ∪ R` (`historyStrip`, L44380–44381).
* `cutoffZone`, `plainZone`, `stripZone`: `𝒵_θ = (S_t^{pr(k)*} ∩ 𝒩_ℓ) ∖ 𝒩_s`,
  `𝒵_1 = S_t^{pr(k)*} ∖ (𝒩_s ∪ 𝒩_ℓ)` (II-26-74, L44391–44397), `𝒵 = 𝒵_θ ∪ 𝒵_1`;
  `stripZone_eq` (`𝒵 = S_t^{pr(k)*} ∖ 𝒩_s`), `disjoint_cutoffZone_plainZone` ("disjoint"),
  `disjoint_plainZone` (L44432–44433: "By definition, `𝒵_1 ∩ (𝒩_ℓ ∪ 𝒩_s) = ∅`").
  The carrier's links are the positive bonds, so the zones are their positive parts `𝒵^±`.
* `externalBonds h k`: `𝔛^E`, the nonpivot bonds of the step with no endpoint in `Λ_t`
  (L44079–44081).
* The localization (II-13-5, L44903–44914): `localizationRegion h k` `Ω^loc = Z_t ∩ Λ_k ∩ Ω_0^◇`
  (`Λ_0 = 𝕋`), the parts `localizationPart h k s` `Y_1 = Λ_t`, `Y_2 = Z_k` (`(Ω_0^◇)ᶜ` at `t = 1`)
  of levels `localizationLevel k s` `= t, k` (`previousRest` `Λ_k`, `previousRegion` `Z_k`), the
  enlargements in `M₁`-cubes of their level (`m₁Cube`, `m₁Nbhd`), the collars
  `localizationCollar` `C_s = Y_s^{∼2} ∖ Y_s` and the core
  `localizationCore` `Ω^♮ = Ω^loc ∖ ⋃ C_s` (L44727–44733), the joined sequence `joinedDomains`
  `Ω′_i = (Ω_i ∩ Ω^♮) ∪ ⋃_{l_s ≥ i} (Ω^{[i]} ∩ C_s)` (eq:joined-localization-sequence,
  L44737–44741, `Ω^{[i]}` the `𝔯₂`-tower `cubeTower` of `Ω^loc`) and its datum `joinedDatum`
  (`V_i(c)` on the rows of the completed collared sequence, the induced lift
  `(Q^{s*}_{l_s→i} V_{l_s})(c)` = `liftedDatum` of `V_{l_s} = ℳ^{l_s} U` on the other rows,
  L44738–44745).
* The components (L44912–44914): `localComponent h k z`, the component of `Ω^loc` (a region of
  level-`t` `M₁`-cubes, L44951, L44993–44996) containing `z`; `componentDomains`: `𝐁^𝔬`, the joined
  regions restricted to it; the datum `V^𝔬` is `joinedDatum` on its rows.
* `componentStripBonds`, `stripAnchorSites`: the strip bonds of a component and `Y_S^𝔬`, the
  level-`t` sites of `Ω_t ∩ 𝔬` whose blocks contain an endpoint of one (L45002–45006).
* `IsLocalStripBackground`, `localStripBackgroundDefined`, `localStripBackground h k U b`:
  `V_k^{bg,loc◇}(b)` (II-13-27, L45092–45100) in the source's equivalent form "choose one for
  which `ℳ^k U^𝔬` is axial on `Y_S^𝔬`, and restrict its average to the strip" (L45097–45099),
  `U^𝔬 ∈ 𝒞(𝐁^𝔬, V^𝔬)` at the radius `ε_v`; its domain is the minimal orbit and the uniqueness of
  the restriction ("It is independent of the representative", L45096). Witness:
  `localStripBackgroundDefined_of_localComponent_eq_empty`.

NOT here (owed): the geometric facts `𝔛 = 𝒩_s ⊔ 𝒵`, `𝒵 ⊂ 𝔛_E`, `dist(b, Z^c) ≥ W_t - 1`
(L44399–44433), lem II-13-11 (separation, regularity and the product of the component minimal
orbits), the existence and estimate II-57-64 (Divergences row YM3-HIST-GAPS, item 3).
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

namespace ConstructionData

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) (x : ℕ → ℝ) (N K : ℕ) [NeZero D.L] [NeZero N]

/-! ### The zones -/

/-- **The bonds of the failed test cubes** `𝒩_ℓ = ⋃_{□′⊂R} (□′^{∼2})^{(k)*}` (YM3_main.tex
L44386–44390): the failed bond-cube test cubes are the test cubes of `R`. -/
noncomputable def failedCubeBonds (h : D.HistoryRecord x N K) (k : ℕ) : Set (D.HistoryBond N K k) :=
  ⋃ q ∈ (h.outcome k).failedR, D.testCubeBonds x N K k q

/-- **The strip bonds** `S_t^{pr(k)*}`, `S_t^pr = 𝔖 ∪ R` (YM3_main.tex L44380–44381, II-26-74). -/
noncomputable def stripBonds (h : D.HistoryRecord x N K) (k : ℕ) : Set (D.HistoryBond N K k) :=
  starLinks D.L N K k (D.levelSitesOf N K k (D.historyStrip x N K h k))

/-- **The cutoff zone** `𝒵_θ = (S_t^{pr(k)*} ∩ 𝒩_ℓ) ∖ 𝒩_s` (YM3_main.tex (II-26-74), L44393). -/
noncomputable def cutoffZone (h : D.HistoryRecord x N K) (k : ℕ) : Set (D.HistoryBond N K k) :=
  (D.stripBonds x N K h k ∩ D.failedCubeBonds x N K h k) \ D.unexploredBonds x N K h k

/-- **The plain zone** `𝒵_1 = S_t^{pr(k)*} ∖ (𝒩_s ∪ 𝒩_ℓ)` (YM3_main.tex (II-26-74),
L44395–44396). -/
noncomputable def plainZone (h : D.HistoryRecord x N K) (k : ℕ) : Set (D.HistoryBond N K k) :=
  D.stripBonds x N K h k \ (D.unexploredBonds x N K h k ∪ D.failedCubeBonds x N K h k)

/-- **The zone** `𝒵 = 𝒵_θ ∪ 𝒵_1` (YM3_main.tex L44398–44399). -/
noncomputable def stripZone (h : D.HistoryRecord x N K) (k : ℕ) : Set (D.HistoryBond N K k) :=
  D.cutoffZone x N K h k ∪ D.plainZone x N K h k

omit [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
/-- **The zone is the strip outside the passed test bonds**: `𝒵 = S_t^{pr(k)*} ∖ 𝒩_s`. -/
theorem stripZone_eq (h : D.HistoryRecord x N K) (k : ℕ) :
    D.stripZone x N K h k = D.stripBonds x N K h k \ D.unexploredBonds x N K h k := by
  ext b
  simp only [stripZone, cutoffZone, plainZone, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
  tauto

omit [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
/-- **The two zones are disjoint** (YM3_main.tex L44398). -/
theorem disjoint_cutoffZone_plainZone (h : D.HistoryRecord x N K) (k : ℕ) :
    Disjoint (D.cutoffZone x N K h k) (D.plainZone x N K h k) := by
  rw [Set.disjoint_left]
  rintro b ⟨⟨-, hb⟩, -⟩ ⟨-, hb'⟩
  exact hb' (Or.inr hb)

omit [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
/-- **The plain zone meets no tested bond** (YM3_main.tex L44432–44433: "By definition,
`𝒵_1 ∩ (𝒩_ℓ ∪ 𝒩_s) = ∅`"). -/
theorem disjoint_plainZone (h : D.HistoryRecord x N K) (k : ℕ) :
    Disjoint (D.plainZone x N K h k)
      (D.failedCubeBonds x N K h k ∪ D.unexploredBonds x N K h k) := by
  rw [Set.disjoint_left]
  rintro b ⟨-, hb⟩ hb'
  exact hb (Or.symm hb')

/-- **The external bonds** `𝔛^E` of the step (YM3_main.tex L44079–44081): the nonpivot bonds of
the step (`𝔛 = Ω_t^{(k)*}`, `stepBonds`) with no endpoint in `Λ_t = Z_tᶜ` (`historyRest`). -/
def externalBonds (h : D.HistoryRecord x N K) (k : ℕ) : Set (D.HistoryBond N K k) :=
  {b ∈ D.stepBonds x N K k (D.historyDomain x N K h k) |
    ∀ y ∈ linkEnds b, D.levelCell x N K k y ∉ D.historyRest x N K h k}

/-! ### The localization region, its parts and collars -/

/-- **The `M₁`-cubes of level `l`** of the bare torus: side `M₁ L^l`, `M₁ = L^{m₁'}` (the cubes of
the `𝔯₂`-towers, L2238–2240; "regions of `M₁`-cubes at level `l_s`", L44723–44724). -/
noncomputable def m₁Cube (l : ℕ) :
    BareSite ι D.L N K → ι → ZMod (cubeCount (towerSize D.L N K) (D.L ^ D.m₁') D.L l) :=
  cubeIndex (D.L ^ D.m₁' * D.L ^ l) _

/-- **The enlargement `Y^{∼a}` in the `M₁`-cubes of level `l`** (L44723–44724): the sites whose
cube lies within `a` layers of a cube meeting `Y`. -/
noncomputable def m₁Nbhd (l a : ℕ) (Y : Set (BareSite ι D.L N K)) : Set (BareSite ι D.L N K) :=
  D.m₁Cube N K l ⁻¹' cubeNbhd a (D.m₁Cube N K l '' Y)

/-- **The remaining region `Λ_k` of the previous step** on the bare torus, `Λ_0 = 𝕋` (YM3_main.tex
L44911). -/
noncomputable def previousRest (h : D.HistoryRecord x N K) : ℕ → Set (BareSite ι D.L N K)
  | 0 => Set.univ
  | j + 1 => D.coarseCell x (towerSize D.L N K) (j + 1) ⁻¹' D.historyRest x N K h j

/-- **The localization region** `Ω^loc = Z_t ∩ Λ_k ∩ Ω_0^◇` of step `t = k + 1` (YM3_main.tex
(II-13-5), L44903–44904), on the bare torus. -/
noncomputable def localizationRegion (h : D.HistoryRecord x N K) (k : ℕ) : Set (BareSite ι D.L N K) :=
  D.coarseCell x (towerSize D.L N K) (k + 1) ⁻¹' (D.historyRegions x N K h k).2 ∩
    D.previousRest x N K h k ∩ ↑(D.collaredDomains x N K h k 0)

/-- **The large-field region `Z_k` of the previous step** on the bare torus, and `(Ω_0^◇)ᶜ` at
`t = 1` (YM3_main.tex (II-13-5), L44906–44909). -/
noncomputable def previousRegion (h : D.HistoryRecord x N K) : ℕ → Set (BareSite ι D.L N K)
  | 0 => (↑(D.collaredDomains x N K h 0 0))ᶜ
  | j + 1 => D.coarseCell x (towerSize D.L N K) (j + 1) ⁻¹' (D.historyRegions x N K h j).2

/-- **The parts of the complement of the localization region** (YM3_main.tex (II-13-5),
L44904–44909): `Y_1 = Λ_t` and `Y_2 = Z_k` for `t ≥ 2`, `Y_2 = (Ω_0^◇)ᶜ` for `t = 1`. -/
noncomputable def localizationPart (h : D.HistoryRecord x N K) (k : ℕ) (s : Fin 2) :
    Set (BareSite ι D.L N K) :=
  if s = 0 then D.coarseCell x (towerSize D.L N K) (k + 1) ⁻¹' D.historyRest x N K h k
  else D.previousRegion x N K h k

/-- **The levels of the parts** `l_1 = t`, `l_2 = k` (YM3_main.tex (II-13-5); `l_2 = 0 = k` at
`t = 1`). -/
def localizationLevel (k : ℕ) (s : Fin 2) : ℕ :=
  if s = 0 then k + 1 else k

/-- **The collar** `C_s = Y_s^{∼2} ∖ Y_s` of a part (YM3_main.tex L44727–44731), in the
`M₁`-cubes of its level. -/
noncomputable def localizationCollar (h : D.HistoryRecord x N K) (k : ℕ) (s : Fin 2) :
    Set (BareSite ι D.L N K) :=
  D.m₁Nbhd N K (localizationLevel k s) 2 (D.localizationPart x N K h k s) \
    D.localizationPart x N K h k s

/-- **The core** `Ω^♮ = Ω^loc ∖ ⋃_s C_s` (YM3_main.tex L44731–44732). -/
noncomputable def localizationCore (h : D.HistoryRecord x N K) (k : ℕ) : Set (BareSite ι D.L N K) :=
  D.localizationRegion x N K h k \ ⋃ s, D.localizationCollar x N K h k s

/-- **The joined sequence** `Ω′_i = (Ω_i ∩ Ω^♮) ∪ ⋃_{l_s ≥ i} (Ω^{[i]} ∩ C_s)`
(eq:joined-localization-sequence, YM3_main.tex L44737–44740): `Ω_i` the completed collared
sequence (`collaredDomains`) and `Ω^{[i]}` the `𝔯₂`-tower of `Ω^loc` (`cubeTower`, to depth
`t`). -/
noncomputable def joinedDomains (h : D.HistoryRecord x N K) (k : ℕ) :
    ℕ → Finset (BareSite ι D.L N K) :=
  fun i ↦ D.siteFinset N K
    ((↑(D.collaredDomains x N K h k i) ∩ D.localizationCore x N K h k) ∪
      ⋃ s, {z | i ≤ localizationLevel k s ∧
        z ∈ D.cubeTower N K (k + 1) (D.siteFinset N K (D.localizationRegion x N K h k)) i ∧
          z ∈ D.localizationCollar x N K h k s})

/-! ### The components and the joined datum -/

/-- **The component of the localization region containing `z`** (YM3_main.tex L44912–44914): the
sites of the `M₁`-cubes of level `t` in the component of the cube of `z` among the cubes of
`Ω^loc` (a region of level-`t` `M₁`-cubes, L44951, L44993–44996; empty if `z ∉ Ω^loc`). -/
noncomputable def localComponent (h : D.HistoryRecord x N K) (k : ℕ) (z : BareSite ι D.L N K) :
    Set (BareSite ι D.L N K) :=
  D.m₁Cube N K (k + 1) ⁻¹'
    regionComponent {c | D.m₁Cube N K (k + 1) ⁻¹' {c} ⊆ D.localizationRegion x N K h k}
      (D.m₁Cube N K (k + 1) z)

/-- **The component region sequence** `𝐁^𝔬` (YM3_main.tex L44912–44914): the joined regions
restricted to the component of `z`. -/
noncomputable def componentDomains (h : D.HistoryRecord x N K) (k : ℕ) (z : BareSite ι D.L N K) :
    ℕ → Finset (BareSite ι D.L N K) :=
  fun i ↦ D.joinedDomains x N K h k i ∩ D.siteFinset N K (D.localComponent x N K h k z)

open Classical in
/-- **The joined datum** (eq:joined-localization-sequence, YM3_main.tex L44738–44745) on the rows of
a region sequence `Ω` (the joined sequence or a component of it): on a row of the completed
collared sequence the actual average `V_i(c)`; on another row, a row of the collar `C_s` of the
part of its site, the induced lift `(Q^{s*}_{l_s → i} V_{l_s})(c)` of `V_{l_s} = ℳ^{l_s} U`
(`liftedDatum`, I-3-75). -/
noncomputable def joinedDatum (h : D.HistoryRecord x N K) (k : ℕ)
    (Ω : ℕ → Finset (BareSite ι D.L N K)) (U : LevelField ι n D.L N K) :
    (i : Fin (K + 1)) → ↥(reducedRows D.L N K Ω i) → Matrix.specialUnitaryGroup n ℂ :=
  fun i c ↦
    if c.1 ∈ reducedRows D.L N K (D.collaredDomains x N K h k) i then
      finestAverage D.L N i U c.1 (stepMean D N)
    else if levelEmbedN D.L N K i c.1.site ∈ D.localizationCollar x N K h k 0 then
      D.liftedDatum N K Ω (k + 1) (D.blockField N K (k + 1) U) i
        ⟨c.1, c.2⟩
    else D.liftedDatum N K Ω k (D.blockField N K k U) i ⟨c.1, c.2⟩

/-! ### The local strip background -/

/-- **The strip bonds of a component** `𝔬` (YM3_main.tex L45001–45002: "Every strip bond has both
endpoints in one component"): the strip bonds with both endpoints in `𝔬`. -/
def componentStripBonds (h : D.HistoryRecord x N K) (k : ℕ) (o : Set (BareSite ι D.L N K)) :
    Set (D.HistoryBond N K k) :=
  {b ∈ D.stripBonds x N K h k | ∀ y ∈ linkEnds b, levelEmbedN D.L N K (K - k) y ∈ o}

open Classical in
/-- **The anchor blocks** `Y_S^𝔬` (YM3_main.tex L45002–45004): the level-`t` sites in `Ω_t ∩ 𝔬`
whose blocks contain an endpoint of a strip bond of `𝔬`. -/
noncomputable def stripAnchorSites (h : D.HistoryRecord x N K) (k : ℕ)
    (o : Set (BareSite ι D.L N K)) : Finset (ι → ZMod (towerSize D.L N (K - (k + 1)))) :=
  univ.filter fun y ↦ D.topCell x N K k y ∈ D.historyDomain x N K h k ∧
    levelEmbedN D.L N K (K - (k + 1)) y ∈ o ∧
      ∃ b ∈ D.componentStripBonds x N K h k o, ∃ z ∈ linkEnds b, levelBlock D.L N K k z = y

/-- **The defining condition of the local strip background** (YM3_main.tex (II-13-27),
L45092–45100) on the component `𝔬` of `z`: `W = (ℳ^k U^𝔬)|_{strip bonds of 𝔬}` for an element
`U^𝔬 ∈ 𝒞(𝐁^𝔬, V^𝔬)` (`criticalClass` of `componentDomains` over `joinedDatum`, at `ε_v`) with
`ℳ^k U^𝔬` axial on `Y_S^𝔬` ("Equivalently, choose one for which `ℳ^k U^𝔬` is axial on `Y_S^𝔬`,
and restrict its average to the strip", L45097–45099). -/
def IsLocalStripBackground (h : D.HistoryRecord x N K) (k : ℕ) (z : BareSite ι D.L N K)
    (U : LevelField ι n D.L N K) (W : LevelField ι n D.L N (K - k)) : Prop :=
  ∃ U' ∈ criticalClass D.L N K (D.componentDomains x N K h k z) (stepMean D N)
      (D.joinedDatum x N K h k (D.componentDomains x N K h k z) U) D.εv,
    IsBlockAxial D.L (towerSize D.L N (K - (k + 1)))
        (stepField D.L N K k (D.blockField N K k U'))
        (D.stripAnchorSites x N K h k (D.localComponent x N K h k z)) ∧
      W = (D.componentStripBonds x N K h k (D.localComponent x N K h k z)).mulIndicator
        (D.blockField N K k U')

/-- **The domain of the local strip background** on the component of `z`: the component minimal
orbit exists and the axially normalised restriction is unique ("It is independent of the
representative", L45096). -/
def localStripBackgroundDefined (h : D.HistoryRecord x N K) (k : ℕ) (z : BareSite ι D.L N K)
    (U : LevelField ι n D.L N K) : Prop :=
  IsMinimalOrbit D.L N K (D.componentDomains x N K h k z) (stepMean D N)
      (D.joinedDatum x N K h k (D.componentDomains x N K h k z) U) D.εv ∧
    ∃! W, D.IsLocalStripBackground x N K h k z U W

open Classical in
/-- **The local strip background** `V_k^{bg,loc◇}(b)` (YM3_main.tex (II-13-27), L45092–45100) at a
level-`k` bond, read on the component of its site; the identity off its domain, where no reading
uses it. -/
noncomputable def localStripBackground (h : D.HistoryRecord x N K) (k : ℕ)
    (U : LevelField ι n D.L N K) (b : D.HistoryBond N K k) : Matrix.specialUnitaryGroup n ℂ :=
  if hb : D.localStripBackgroundDefined x N K h k (levelEmbedN D.L N K (K - k) b.site) U then
    hb.2.exists.choose b
  else 1

/-- **The local strip background is the restriction of the axial representative** on its domain,
at a strip bond of the component of its site. -/
theorem isLocalStripBackground_localStripBackground {h : D.HistoryRecord x N K} {k : ℕ}
    {U : LevelField ι n D.L N K} {b : D.HistoryBond N K k}
    (hb : D.localStripBackgroundDefined x N K h k (levelEmbedN D.L N K (K - k) b.site) U) :
    ∃ W, D.IsLocalStripBackground x N K h k (levelEmbedN D.L N K (K - k) b.site) U W ∧
      D.localStripBackground x N K h k U b = W b := by
  refine ⟨hb.2.exists.choose, hb.2.exists.choose_spec, ?_⟩
  rw [localStripBackground, dite_eq_left hb]

/-- **Witness of the domain**: on an empty component (e.g. a site outside `Ω^loc`) the component
sequence is empty, its minimal orbit is the flat field and the restriction is the flat field
(`[Nonempty n]`). -/
theorem localStripBackgroundDefined_of_localComponent_eq_empty [Nonempty n]
    {h : D.HistoryRecord x N K} {k : ℕ} {z : BareSite ι D.L N K}
    (hz : D.localComponent x N K h k z = ∅) (U : LevelField ι n D.L N K) :
    D.localStripBackgroundDefined x N K h k z U := by
  classical
  have hΩ : D.componentDomains x N K h k z = fun _ ↦ ∅ := by
    funext i
    simp only [componentDomains, hz, siteFinset, Set.mem_empty_iff_false, filter_false,
      inter_empty]
  have hS : D.componentStripBonds x N K h k (D.localComponent x N K h k z) = ∅ := by
    rw [hz]
    ext b
    simp only [componentStripBonds, Set.mem_empty_iff_false, imp_false, Set.mem_ofPred_eq,
      iff_false, not_and, not_forall, not_not]
    exact fun _ ↦ ⟨b.site, by simp [linkEnds]⟩
  have hY : D.stripAnchorSites x N K h k (D.localComponent x N K h k z) = ∅ := by
    rw [hz]
    ext y
    simp [stripAnchorSites]
  unfold localStripBackgroundDefined IsLocalStripBackground
  rw [hS, hY]
  generalize D.joinedDatum x N K h k (D.componentDomains x N K h k z) U = V
  revert V
  rw [hΩ]
  intro V
  have hmin := isMinimalOrbit_empty (stepMean D N) V D.εv_pos
  refine ⟨hmin, ⟨1, ?_, ?_⟩⟩
  · obtain ⟨U', hU'⟩ := hmin.1
    exact ⟨U', hU', isBlockAxial_empty _, by rw [Set.mulIndicator_empty]; rfl⟩
  · rintro W ⟨U', -, -, rfl⟩
    rw [Set.mulIndicator_empty]
    rfl

end ConstructionData

end LatticeGauge.LargeField
