/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryTests

/-!
# The backgrounds, the bond tests, the history weights and the history measures

`YM3/YM3_main.tex` (upstream `5d883a6`), §history-decomposition L33612–33844, at step
`t = k + 1` of a history `h` (bare fields `U`, block fields `V_j = ℳ^j U`, `blockField`):

* `IsBlockAxial W P″` (Def I-3-66, L1773–1784): all contour means of the blocks of `P″` are
  defined and equal to `1`.
* `levelSitesOf k S` (`S^{(k)} = S ∩ 𝕋^{(k)}`, L1987–1988) and `levelInnerLinks k S`: the level-`k`
  sites of a set of bare sites (block centres, `levelEmbedN`) and the level-`k` bonds inner to it.
* `testBackground k □′ V_t` (L33612–33622): the axially normalised level-`k` restriction
  `V^bg_{k,□′} = (ℳ^k U)|_{bonds inner to □′^{∼3}}`, `U ∈ U_{t,□′}(V_t)` in block axial gauge on
  `Y_{□′} = (□′^{∼3})^{(t)}`; defined (`testBackgroundDefined`) where the reduced minimal orbit
  exists and the restriction is unique (the source proves uniqueness, L33887–33903).
* `testPPass`, `testQPass` (eq:history-PQ-tests, L33625–33638): `χ^P_t(□′) = χ_t(□′)` and
  `χ^Q_t(□′) = 1{V^bg stably defined, max_{b∈(□′^{∼2})^{(k)*}} |V_k(b) V^bg(b)^{-1} - 1| < 2δ_k}`.
* `collaredDomains h k` (II-10-32, L33685–33694): `Ω_0^◇ = Ω_1^∼ ⊃ Ω_1 ⊃ ⋯ ⊃ Ω_t`;
  `actualDatum`: the restriction of `(V_j)_{j ≤ t}` to its reduced determining set `𝐁_t^◇`;
  `collaredBackground k Ω Y V` (II-10-34, L33698–33707): `V_k^{bg◇} = (ℳ^k U)|_{𝔛₀}`,
  `U ∈ U_t^◇` with `ℳ^k U` in block axial gauge on `Ω_t^{(t)}`, at the collared label `Ω` and the
  domain `Y = Ω_t` of a history (`Ω = collaredDomains h k`, `Y = historyDomain h k`).
* `fluctuationField h k U b` (II-11-8, L33708–33718): `𝒜_k(b) = (1/i) log[V_k(b) V_k^{bg◇}(b)^{-1}]`
  (the principal argument `Unitary.argSelfAdjoint`, the intrinsic logarithm of `SU(2)`,
  `Matrix.specialUnitaryGroup.invOn_argSelfAdjoint_fin_two`) on the stable domain of the
  background, the value `-1` excluded (`fluctuationDefined`).
* `bondPass h k b δ`: the passing set of `1{|𝒜_k(b)| < δ}` (zero at undefined fields): `χ_b` at
  `δ_k`, `χ_b^0` at `δ_k^♭`, `lo(c)` at `θ_c δ_k` on `c^⋆ = (c^{(k)*} ∖ 𝔖^{(k)*}) ∩ 𝔛`
  (`rimStar`, `rimPass`), `χ^{(k)}(□′)` on `(□′^{∼2})^{(k)*}` (`cubeBondPass`), `𝔘(R)`
  (`unexploredBonds`) (L33720–33740).
* `selectorEvent pass 𝒬 P`: the event of `[P; χ]_𝒬` (L33644–33656).
* `outcomeEvent h k`: the event of `𝟏_t(𝗈_t) = 𝟏^P_t 𝟏^Q_t χ^∧(Ξ_t)` (L33821–33823; at `t = 1`
  with the bare selection of `P₀`); `historyEvent h k`: `𝟏_h = ∏_{t ≤ k} 𝟏_t(𝗈_t)` (II-5-14).
* `historyWeight h k U`: `𝔴_h = 𝟏_h 𝔊_h` (II-5-14); `historyMeasure h k`:
  `τ_h = (ℳ^k)_*(𝔴_h e^{-βA_K} dU)` (II-5-15), `β = x₀`, `A_K = ∑_p a_p`
  (`cutoffWilsonAction` at the unit weight, `cutoffWilsonAction_eq_sum_trace`); `historyMass`:
  `t(h) = τ_h(𝒱_k)` (L62590–62591).
* `historyWeight_nonneg_and_le`, `historyGaugeFactor_le` (Prop II-5-46): `0 ≤ 𝔴_h ≤ 𝔊_h ≤
  ∏_t 𝗓^{-(L^d - 1)#P_t″}`; `historyComplexMeasure h k ς`: `τ_h[ς] = (ℳ^k)_*(𝔴_h ς dU)`
  (II-5-15), a complex measure, and `historyComplexMeasure_exp_apply`: `τ_h[e^{-βA_K}] = τ_h` on
  Borel sets at a Borel block map and an integrable density.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-! ### The block axial gauge and the selectors -/

section Axial

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

variable (L N) in
/-- **The block axial gauge on `P″`** (YM3_main.tex Def I-3-66, L1773–1784): all contour means
of the blocks of `P″` are defined and `V(y, x) = 1` for `y ∈ P″`, `x ∈ B(y) ∖ {y}`. -/
def IsBlockAxial (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (P : Finset (ι → ZMod N)) : Prop :=
  ∀ x ∈ noncentralSites L N P,
    HasUniqueGroupMean (blockContours L N W x) ∧ contourVariable L N W x = 1

/-- **Witness**: every field is in block axial gauge on the empty set of blocks. -/
theorem isBlockAxial_empty (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    IsBlockAxial L N W ∅ := by
  intro x hx
  simp [noncentralSites] at hx

end Axial

section Selector

variable {Ω T : Type*}

/-- **The selector event** of `[P; χ]_𝒬 = ∏_{q∈P}(1 - χ(q)) ∏_{q∈𝒬∖P} χ(q)` (YM3_main.tex
L33644–33656): the fields failing the tests of `P` and passing those of `𝒬 ∖ P`, the tests given
by their passing sets. For `P ⊆ 𝒬` it is the carrier's large-field event of the family
`(pass q)_{q ∈ 𝒬}` (`selectorEvent_eq_largeFieldEvent`). -/
def selectorEvent (pass : T → Set Ω) (Q P : Set T) : Set Ω :=
  (⋂ q ∈ P, (pass q)ᶜ) ∩ ⋂ q ∈ Q \ P, pass q

/-- **The selector is the carrier's large-field event** on the selection domain. -/
theorem selectorEvent_eq_largeFieldEvent (pass : T → Set Ω) {Q P : Set T} [Fintype Q]
    (hP : P ⊆ Q) :
    selectorEvent pass Q P = largeFieldEvent (fun q : Q ↦ pass q) (by
      classical
      exact univ.filter fun q : Q ↦ (q : T) ∈ P) := by
  classical
  ext ω
  simp only [selectorEvent, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
    Set.mem_sdiff, mem_largeFieldEvent, Finset.mem_filter, Finset.mem_univ, true_and,
    Subtype.forall]
  constructor
  · rintro ⟨h₁, h₂⟩ q hq
    exact ⟨fun h ↦ by by_contra hqP; exact h (h₂ q ⟨hq, hqP⟩), fun hqP ↦ h₁ q hqP⟩
  · intro h
    exact ⟨fun q hqP ↦ (h q (hP hqP)).2 hqP, fun q ⟨hq, hqP⟩ ↦ by
      by_contra hω; exact hqP ((h q hq).1 hω)⟩

/-- **A selector determines its selection** (L33644–33656; "The elementary failed-set identities"
of the proof of Prop II-5-46, L34002): at a field of `[P; χ]_𝒬` with `P ⊆ 𝒬`, `P` is the set of
the tests of `𝒬` the field fails. -/
theorem eq_setOf_of_mem_selectorEvent {pass : T → Set Ω} {Q P : Set T} {ω : Ω} (hP : P ⊆ Q)
    (h : ω ∈ selectorEvent pass Q P) : P = {q | q ∈ Q ∧ ω ∉ pass q} := by
  ext q
  refine ⟨fun hq ↦ ⟨hP hq, Set.mem_iInter₂.1 h.1 q hq⟩, fun hq ↦ ?_⟩
  by_contra hqP
  exact hq.2 (Set.mem_iInter₂.1 h.2 q ⟨hq.1, hqP⟩)

/-- **Witness**: the failing set of a field is a selection passing its selector. -/
theorem mem_selectorEvent_setOf (pass : T → Set Ω) (Q : Set T) (ω : Ω) :
    ω ∈ selectorEvent pass Q {q | q ∈ Q ∧ ω ∉ pass q} :=
  ⟨Set.mem_iInter₂.2 fun _ hq ↦ hq.2, Set.mem_iInter₂.2 fun _ hq ↦ by
    by_contra h
    exact hq.2 ⟨hq.1, h⟩⟩

end Selector

/-! ### The backgrounds and the tests of a step -/

namespace ConstructionData

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) (x : ℕ → ℝ) (N K : ℕ) [NeZero D.L] [NeZero N]

/-- **The level-`k` sites of a set of bare sites** `S^{(k)} = S ∩ 𝕋^{(k)}` (L1987–1988): the
level-`k` sites whose block centre (`levelEmbedN`) lies in `S`. -/
def levelSitesOf (k : ℕ) (S : Set (BareSite ι D.L N K)) :
    Set (ι → ZMod (towerSize D.L N (K - k))) :=
  {y | levelEmbedN D.L N K (K - k) y ∈ S}

/-- **The level-`k` bonds inner to a set of bare sites**: both endpoints are level-`k` sites of
it. -/
def levelInnerLinks (k : ℕ) (S : Set (BareSite ι D.L N K)) :
    Set (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι) :=
  {b | ∀ y ∈ linkEnds b, y ∈ D.levelSitesOf N K k S}

/-- The level-`t` sites of a set of bare sites, as a finite set (`t = k + 1`). -/
noncomputable def topSiteFinset (k : ℕ) (S : Set (BareSite ι D.L N K)) :
    Finset (ι → ZMod (towerSize D.L N (K - (k + 1)))) := by
  classical
  exact univ.filter (· ∈ D.levelSitesOf N K (k + 1) S)

/-- The `𝔯₂`-tower of `□′^{∼4}` of a test cube of step `t = k + 1`. -/
noncomputable def testTower (k : ℕ) (q : D.HistoryCube x N K (k + 1)) :
    ℕ → Finset (BareSite ι D.L N K) :=
  D.cubeTower N K (k + 1) (D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) (k + 1) 4 q))

/-- **The defining condition of the test background** `V^bg_{k,□′}` (YM3_main.tex L33612–33622):
`W` is the restriction to the level-`k` bonds inner to `□′^{∼3}` of `ℳ^k U` for an element `U` of
the reduced minimal orbit `U_{t,□′}(V_t)` with `ℳ^k U` in block axial gauge on
`Y_{□′} = (□′^{∼3})^{(t)}`. -/
def IsTestBackground (k : ℕ) (q : D.HistoryCube x N K (k + 1))
    (V : LevelField ι n D.L N (K - (k + 1))) (W : LevelField ι n D.L N (K - k)) : Prop :=
  ∃ U ∈ criticalClass D.L N K (D.testTower x N K k q) (stepMean D N)
      (D.liftedDatum N K (D.testTower x N K k q) (k + 1) V) D.εv,
    IsBlockAxial D.L (towerSize D.L N (K - (k + 1))) (stepField D.L N K k (D.blockField N K k U))
      (D.topSiteFinset N K k (D.densityNbhd x (towerSize D.L N K) (k + 1) 3 q)) ∧
    W = (D.levelInnerLinks N K k (D.densityNbhd x (towerSize D.L N K) (k + 1) 3 q)).mulIndicator
      (D.blockField N K k U)

/-- **The domain of the test background**: the reduced minimal orbit exists and the axially
normalised restriction is unique ("When the orbit exists and these means exist for one
representative, this gives a uniquely determined restriction", L33617–33619). -/
def testBackgroundDefined (k : ℕ) (q : D.HistoryCube x N K (k + 1))
    (V : LevelField ι n D.L N (K - (k + 1))) : Prop :=
  IsMinimalOrbit D.L N K (D.testTower x N K k q) (stepMean D N)
      (D.liftedDatum N K (D.testTower x N K k q) (k + 1) V) D.εv ∧
    ∃! W, D.IsTestBackground x N K k q V W

open Classical in
/-- **The test background** `V^bg_{k,□′}(V_t)` (YM3_main.tex L33612–33622); the flat field off its
domain, where no test reads it. -/
noncomputable def testBackground (k : ℕ) (q : D.HistoryCube x N K (k + 1))
    (V : LevelField ι n D.L N (K - (k + 1))) : LevelField ι n D.L N (K - k) :=
  if h : D.testBackgroundDefined x N K k q V then h.2.exists.choose else 1

/-- **The `P`-test** `χ^P_t(□′) = χ_t(□′)` (eq:history-PQ-tests, L33625–33627) at the bare field
`U`, through `V_t = ℳ^t U`. -/
def testPPass (k : ℕ) (q : D.HistoryCube x N K (k + 1)) : Set (LevelField ι n D.L N K) :=
  {U | D.blockField N K (k + 1) U ∈ D.densityPass N K x (k + 1) q}

/-- **The bare density test** `χ_0(□)` of the bare density cubes (L33611, L33672–33673). -/
def barePass (q : D.HistoryCube x N K 0) : Set (LevelField ι n D.L N K) :=
  {U | D.blockField N K 0 U ∈ D.densityPass N K x 0 q}

/-- **The `Q`-test** `χ^Q_t(□′)` (eq:history-PQ-tests, L33628–33638): the background
`V^bg_{k,□′}` is stably defined at `V_t` and `|V_k(b) V^bg_{k,□′}(b)^{-1} - 1| < 2δ_k` on
`(□′^{∼2})^{(k)*}` (`starLinks`). -/
def testQPass (k : ℕ) (q : D.HistoryCube x N K (k + 1)) : Set (LevelField ι n D.L N K) :=
  {U | IsStablyDefinedAt {V | D.testBackgroundDefined x N K k q V} (D.testBackground x N K k q)
      (D.blockField N K (k + 1) U) ∧
    ∀ b ∈ starLinks D.L N K k
        (D.levelSitesOf N K k (D.densityNbhd x (towerSize D.L N K) (k + 1) 2 q)),
      ‖((D.blockField N K k U b *
          (D.testBackground x N K k q (D.blockField N K (k + 1) U) b)⁻¹ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ <
        2 * fluctuationThreshold D.A₀ D.A₁ D.p₀ (Real.sqrt (x k))⁻¹}

/-! ### The collared background and the fluctuation field -/

/-- **The bare sites of the small-field domain** `Ω_{m+1}` of a history. -/
noncomputable def domainSites (h : D.HistoryRecord x N K) (m : ℕ) : Set (BareSite ι D.L N K) :=
  D.coarseCell x (towerSize D.L N K) (m + 1) ⁻¹' D.historyDomain x N K h m

/-- **The completed collared sequence** `Ω_0^◇ = Ω_1^∼ ⊃ Ω_1 ⊃ ⋯ ⊃ Ω_t` of step `t = k + 1`
(YM3_main.tex II-10-32, L33685–33690; the first enlargement in `𝒫_1`), empty beyond `t`. -/
noncomputable def collaredDomains (h : D.HistoryRecord x N K) (k : ℕ) :
    ℕ → Finset (BareSite ι D.L N K)
  | 0 => D.siteFinset N K (D.coarseCell x (towerSize D.L N K) 1 ⁻¹'
      cubeNbhd 1 (D.historyDomain x N K h 0))
  | m + 1 => if m ≤ k then D.siteFinset N K (D.domainSites x N K h m) else ∅

/-- **The actual datum** of a region sequence: the restriction of the block fields
`(V_j)_j = (ℳ^j U)_j` to its reduced rows (L33694: "The datum is the corresponding restriction of
`(V_j)_{j≤t}`"). -/
noncomputable def actualDatum (Ω : ℕ → Finset (BareSite ι D.L N K)) (U : LevelField ι n D.L N K) :
    (i : Fin (K + 1)) → ↥(reducedRows D.L N K Ω i) → Matrix.specialUnitaryGroup n ℂ :=
  fun i b ↦ finestAverage D.L N i U b.1 (stepMean D N)

/-- **The defining condition of the collared background** `V_k^{bg◇}` (YM3_main.tex II-10-34,
L33698–33707) of step `t = k + 1` at the collared label `Ω` (`collaredDomains`, II-10-32) with
small-field domain `Y = Ω_t`: `W = (ℳ^k U)|_{𝔛₀}` for an element `U` of the minimal orbit `U_t^◇` of
the collared datum `V` with `ℳ^k U` in block axial gauge on `Y^{(t)}`; `𝔛₀` the level-`k` bonds
with an endpoint in `Y` (incident bonds, crossing bonds included). A history reads it at
`Ω = collaredDomains h k`, `Y = historyDomain h k` (`relativeBond`). -/
def IsCollaredBackground (k : ℕ) (Ω : ℕ → Finset (BareSite ι D.L N K))
    (Y : Set (D.HistoryCell x N K (k + 1)))
    (V : (i : Fin (K + 1)) → ↥(reducedRows D.L N K Ω i) → Matrix.specialUnitaryGroup n ℂ)
    (W : LevelField ι n D.L N (K - k)) : Prop :=
  ∃ U ∈ criticalClass D.L N K Ω (stepMean D N) V D.εv,
    IsBlockAxial D.L (towerSize D.L N (K - (k + 1))) (stepField D.L N K k (D.blockField N K k U))
      (by classical exact univ.filter fun y ↦ D.topCell x N K k y ∈ Y) ∧
    W = (incidentLinks (D.levelCell x N K k ⁻¹' Y)).mulIndicator (D.blockField N K k U)

/-- **The domain of the collared background**: the minimal orbit exists and the restriction is
unique ("The restriction is independent of the choice of `U`, as proved below", L33706). -/
def collaredBackgroundDefined (k : ℕ) (Ω : ℕ → Finset (BareSite ι D.L N K))
    (Y : Set (D.HistoryCell x N K (k + 1)))
    (V : (i : Fin (K + 1)) → ↥(reducedRows D.L N K Ω i) → Matrix.specialUnitaryGroup n ℂ) :
    Prop :=
  IsMinimalOrbit D.L N K Ω (stepMean D N) V D.εv ∧ ∃! W, D.IsCollaredBackground x N K k Ω Y V W

open Classical in
/-- **The collared background** `V_k^{bg◇}` (YM3_main.tex II-10-34, L33698–33707) at the collared
label `Ω` and the domain `Y`; the flat field off its domain, where no test reads it. -/
noncomputable def collaredBackground (k : ℕ) (Ω : ℕ → Finset (BareSite ι D.L N K))
    (Y : Set (D.HistoryCell x N K (k + 1)))
    (V : (i : Fin (K + 1)) → ↥(reducedRows D.L N K Ω i) → Matrix.specialUnitaryGroup n ℂ) :
    LevelField ι n D.L N (K - k) :=
  if hV : D.collaredBackgroundDefined x N K k Ω Y V then hV.2.exists.choose else 1

/-- The relative bond variable `V_k(b) V_k^{bg◇}(b)^{-1}` of a history, the background at its
collared label `collaredDomains h k` and domain `Ω_t = historyDomain h k`. -/
noncomputable def relativeBond (h : D.HistoryRecord x N K) (k : ℕ) (U : LevelField ι n D.L N K)
    (b : D.HistoryBond N K k) : Matrix.specialUnitaryGroup n ℂ :=
  D.blockField N K k U b *
    (D.collaredBackground x N K k (D.collaredDomains x N K h k) (D.historyDomain x N K h k)
      (D.actualDatum N K (D.collaredDomains x N K h k) U) b)⁻¹

/-- **The domain of the fluctuation field** `𝒜_k(b)` (YM3_main.tex II-11-8, L33712–33718): the
collared background is stably defined at the actual datum and `V_k(b) V_k^{bg◇}(b)^{-1} ≠ -1`. -/
def fluctuationDefined (h : D.HistoryRecord x N K) (k : ℕ) (U : LevelField ι n D.L N K)
    (b : D.HistoryBond N K k) : Prop :=
  IsStablyDefinedAt {V | D.collaredBackgroundDefined x N K k (D.collaredDomains x N K h k)
        (D.historyDomain x N K h k) V}
      (D.collaredBackground x N K k (D.collaredDomains x N K h k) (D.historyDomain x N K h k))
      (D.actualDatum N K (D.collaredDomains x N K h k) U) ∧
    ((D.relativeBond x N K h k U b : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) ≠ -1

/-- **The fluctuation field** `𝒜_k(b) = (1/i) log[V_k(b) V_k^{bg◇}(b)^{-1}]` (YM3_main.tex II-11-8,
L33708–33711): the principal argument (`Unitary.argSelfAdjoint`), the intrinsic logarithm of
`SU(2)` off `-1`; read only on its domain (`fluctuationDefined`). -/
noncomputable def fluctuationField (h : D.HistoryRecord x N K) (k : ℕ) (U : LevelField ι n D.L N K)
    (b : D.HistoryBond N K k) : selfAdjoint (Matrix n n ℂ) :=
  Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary (D.relativeBond x N K h k U b))

/-! ### The bond, rim and bond-cube tests -/

/-- **The passing set of a bond test** `1{|𝒜_k(b)| < δ}` (L33724–33726; value zero at undefined
fields): `χ_b` at `δ_k`, `χ_b^0` at `δ_k^♭`. -/
def bondPass (h : D.HistoryRecord x N K) (k : ℕ) (b : D.HistoryBond N K k) (δ : ℝ) :
    Set (LevelField ι n D.L N K) :=
  {U | D.fluctuationDefined x N K h k U b ∧
    ‖((D.fluctuationField x N K h k U b : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ < δ}

/-- **The strip** `𝔖 = Ω_t ∖ Ω_t^{∼-1}` of step `t = k + 1` (L33720). -/
noncomputable def stepStrip (h : D.HistoryRecord x N K) (k : ℕ) : Set (D.HistoryCell x N K (k + 1)) :=
  D.historyDomain x N K h k \ cubeInterior 1 (D.historyDomain x N K h k)

/-- **The rim bonds of a cube** `c^⋆ = (c^{(k)*} ∖ 𝔖^{(k)*}) ∩ 𝔛` (L33721–33722). -/
noncomputable def rimStar (h : D.HistoryRecord x N K) (k : ℕ) (c : D.HistoryCell x N K (k + 1)) :
    Set (D.HistoryBond N K k) :=
  (starLinks D.L N K k (D.levelCell x N K k ⁻¹' {c}) \
      starLinks D.L N K k (D.levelCell x N K k ⁻¹' D.stepStrip x N K h k)) ∩
    D.stepBonds x N K k (D.historyDomain x N K h k)

/-- **The rim test** `lo(c) = ∏_{b∈c^⋆} 1{|𝒜_k(b)| < θ_c δ_k}` (L33726–33727). -/
noncomputable def rimPass (h : D.HistoryRecord x N K) (k : ℕ) (c : D.HistoryCell x N K (k + 1)) :
    Set (LevelField ι n D.L N K) :=
  ⋂ b ∈ D.rimStar x N K h k c,
    D.bondPass x N K h k b (D.θc * fluctuationThreshold D.A₀ D.A₁ D.p₀ (Real.sqrt (x k))⁻¹)

/-- The bonds `(□′^{∼2})^{(k)*}` of a test cube. -/
noncomputable def testCubeBonds (k : ℕ) (q : D.HistoryCube x N K (k + 1)) : Set (D.HistoryBond N K k) :=
  starLinks D.L N K k (D.levelSitesOf N K k (D.densityNbhd x (towerSize D.L N K) (k + 1) 2 q))

/-- **The bond-cube test** `χ^{(k)}(□′) = ∏_{b∈(□′^{∼2})^{(k)*}} χ_b` (L33732–33733). -/
noncomputable def cubeBondPass (h : D.HistoryRecord x N K) (k : ℕ) (q : D.HistoryCube x N K (k + 1)) :
    Set (LevelField ι n D.L N K) :=
  ⋂ b ∈ D.testCubeBonds x N K k q,
    D.bondPass x N K h k b (fluctuationThreshold D.A₀ D.A₁ D.p₀ (Real.sqrt (x k))⁻¹)

/-- **The bonds of the passed bond-cube tests** `𝔘(R) = ⋃_{□′⊂Rᶜ} (□′^{∼2})^{(k)*}` (L33734–33740),
`Rᶜ` relative to `Ω_t^{∼-1}`: the test cubes in `Ω_t^{∼-1}` outside the failed set. -/
noncomputable def unexploredBonds (h : D.HistoryRecord x N K) (k : ℕ) : Set (D.HistoryBond N K k) :=
  ⋃ q ∈ partitionCellsIn (D.densityCube x (towerSize D.L N K) (k + 1))
      (D.coarseCell x (towerSize D.L N K) (k + 1)) (cubeInterior 1 (D.historyDomain x N K h k)) \
        (h.outcome k).failedR,
    D.testCubeBonds x N K k q

/-! ### The outcome indicators, the weights and the measures -/

/-- **The event of the outcome of a step** `𝟏_t(𝗈_t) = 𝟏^P_t 𝟏^Q_t χ^∧(Ξ_t)` (YM3_main.tex
L33821–33823) at `t = k + 1`: `P_t` selected by the `P`-tests among the test cubes of
`selectionP` (with `P₀` selected by the bare tests among all bare density cubes at `t = 1`,
L33672–33675), `Q_t` by the `Q`-tests among the test cubes in `B(P_t″)^{∼-1}` (L33668–33669), and
the fluctuation factor `χ^∧(Ξ_t)` (II-11-11, `explorationEvent`) of the exploration of the step. -/
noncomputable def outcomeEvent (h : D.HistoryRecord x N K) (k : ℕ) : Set (LevelField ι n D.L N K) :=
  selectorEvent (D.testPPass x N K k) (D.selectionP x N K h k) (h.outcome k).failedP ∩
    (if k = 0 then selectorEvent (D.barePass x N K) Set.univ h.bare else Set.univ) ∩
    selectorEvent (D.testQPass x N K k)
      (partitionCellsIn (D.densityCube x (towerSize D.L N K) (k + 1))
        (D.coarseCell x (towerSize D.L N K) (k + 1)) (cubeInterior 1 (D.gaugeRegion x N K h k)))
      (h.outcome k).failedQ ∩
    explorationEvent (D.cubeBondPass x N K h k) (h.outcome k).failedR
      (fun b ↦ D.bondPass x N K h k b (fluctuationThreshold D.A₀ D.A₁ D.p₀ (Real.sqrt (x k))⁻¹))
      (fun b ↦ D.bondPass x N K h k b (D.collarThreshold (Real.sqrt (x k))⁻¹))
      (D.rimPass x N K h k) (D.unexploredBonds x N K h k)
      (exploredBondSet (D.stepCollar x N K k (D.historyRegions x N K h k).1)
        (D.stepRim x N K k (D.historyRegions x N K h k).1)
        (D.stepHit x N K k (D.historyRegions x N K h k).1) (D.historyRegions x N K h k).1
        (D.testHull x N K k (h.outcome k).failedR) (h.outcome k).bonds (h.outcome k).rims)
      (h.outcome k).bonds
      (exploredRimSet (D.stepCollar x N K k (D.historyRegions x N K h k).1)
        (D.stepRim x N K k (D.historyRegions x N K h k).1)
        (D.stepHit x N K k (D.historyRegions x N K h k).1) (D.historyRegions x N K h k).1
        (D.testHull x N K k (h.outcome k).failedR) (h.outcome k).bonds (h.outcome k).rims)
      (h.outcome k).rims

/-- **The event of a history** `𝟏_h = ∏_{t≤k} 𝟏_t(𝗈_t)` (YM3_main.tex II-5-14, L33831–33833). -/
noncomputable def historyEvent (h : D.HistoryRecord x N K) (k : ℕ) : Set (LevelField ι n D.L N K) :=
  ⋂ j ∈ range k, D.outcomeEvent x N K h j

open Classical in
/-- **The weight of a history** `𝔴_h = 𝟏_h 𝔊_h` (YM3_main.tex II-5-14, L33834–33837). -/
noncomputable def historyWeight (h : D.HistoryRecord x N K) (k : ℕ) (U : LevelField ι n D.L N K) :
    ℝ :=
  (D.historyEvent x N K h k).indicator 1 U * D.historyGaugeFactor x N K h k U

/-- **The Wilson action** `A_K = ∑_p a_p` (YM3_main.tex I-0-4, L478–495): the carrier's
`cutoffWilsonAction` at the unit weight (`a_p = 1 - ½ tr U_p` at `SU(2)`,
`cutoffWilsonAction_eq_sum_trace`). -/
noncomputable def wilsonAction (U : LevelField ι n D.L N K) : ℝ :=
  cutoffWilsonAction D.L N K (fun _ ↦ 1) U

/-- **The history measure** `τ_h = τ_h[e^{-βA_K}] = (ℳ^k)_*(𝔴_h e^{-βA_K} dU)` (YM3_main.tex
II-5-15, L33838–33844), `β = x₀`, `dU` the product Haar probability on the bare bonds, `ℳ^k` the
block field of level `k` (`blockField`). -/
noncomputable def historyMeasure (h : D.HistoryRecord x N K) (k : ℕ) :
    Measure (LevelField ι n D.L N (K - k)) :=
  ((Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦ specialUnitaryHaar n).withDensity
      fun U ↦ ENNReal.ofReal (D.historyWeight x N K h k U *
        Real.exp (-(x 0 * D.wilsonAction N K U)))).map (D.blockField N K k)

/-- **The mass of a history** `t(h) = τ_h(𝒱_k)` (YM3_main.tex L62590–62591, II-203-9 (i)). -/
noncomputable def historyMass (h : D.HistoryRecord x N K) (k : ℕ) : ℝ :=
  (D.historyMeasure x N K h k Set.univ).toReal

/-! ### The bounds of the weights and the measures of a density (Prop II-5-46, II-5-15) -/

/-- **The gauge factor of a history is nonnegative.** -/
theorem historyGaugeFactor_nonneg (h : D.HistoryRecord x N K) (k : ℕ)
    (U : LevelField ι n D.L N K) : 0 ≤ D.historyGaugeFactor x N K h k U :=
  Finset.prod_nonneg fun _ _ ↦ gaugeFactor_nonneg _ _ _ _
    (gaugeFixingNormalizer_specialUnitaryHaar_nonneg _ _)

/-- **`0 ≤ 𝔴_h ≤ 𝔊_h`** (YM3_main.tex Prop II-5-46, L33852–33853): the weight is the indicator
`𝟏_h ∈ {0, 1}` times the nonnegative gauge factor. -/
theorem historyWeight_nonneg_and_le (h : D.HistoryRecord x N K) (k : ℕ)
    (U : LevelField ι n D.L N K) :
    0 ≤ D.historyWeight x N K h k U ∧
      D.historyWeight x N K h k U ≤ D.historyGaugeFactor x N K h k U := by
  classical
  have hG := D.historyGaugeFactor_nonneg x N K h k U
  have h0 : 0 ≤ (D.historyEvent x N K h k).indicator (1 : LevelField ι n D.L N K → ℝ) U :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U
  have h1 : (D.historyEvent x N K h k).indicator (1 : LevelField ι n D.L N K → ℝ) U ≤ 1 :=
    Set.indicator_apply_le' (fun _ ↦ le_rfl) fun _ ↦ zero_le_one
  unfold historyWeight
  exact ⟨mul_nonneg h0 hG, by nlinarith⟩

/-- **`𝔊_h ≤ ∏_{t ≤ k} 𝗓(x_{t-1}, ε_{t-1})^{-(L^d - 1)#P_t″}`** (YM3_main.tex Prop II-5-46,
L33853–33854, printed at `d = 3`) at positive couplings: each noncentral site of a gauge-fixed
block contributes at most `𝗓⁻¹` (`gaugeFactor_le`), and the blocks of `P_t″` have
`(L^d - 1) #P_t″` noncentral sites (`card_noncentralSites`). -/
theorem historyGaugeFactor_le (h : D.HistoryRecord x N K) (k : ℕ) (hx : ∀ j < k, 0 < x j)
    (U : LevelField ι n D.L N K) :
    D.historyGaugeFactor x N K h k U ≤
      ∏ j ∈ range k, (gaugeFixingNormalizer (x j)⁻¹
        (smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹) (specialUnitaryHaar n))⁻¹ ^
          ((D.L ^ Fintype.card ι - 1) * (D.gaugeSites x N K h j).card) :=
  Finset.prod_le_prod₀ (fun _ _ ↦ gaugeFactor_nonneg _ _ _ _
      (gaugeFixingNormalizer_specialUnitaryHaar_nonneg _ _))
    fun j hj ↦ (gaugeFactor_le _ _ (hx j (mem_range.1 hj)) _).trans_eq
      (by rw [card_noncentralSites])

/-- **The history measure of a density** `τ_h[ς] = (ℳ^k)_*(𝔴_h ς dU)` (YM3_main.tex II-5-15,
L33838–33841) of a bounded complex Borel function `ς` on `𝒱_0`: the complex measure of density
`𝔴_h ς` against the product Haar probability (`withDensityᵥ`), pushed forward by `ℳ^k`
(`blockField`). The positive `τ_h = τ_h[e^{-βA_K}]` is `historyMeasure`
(`historyComplexMeasure_exp_apply`). -/
noncomputable def historyComplexMeasure (h : D.HistoryRecord x N K) (k : ℕ)
    (ς : LevelField ι n D.L N K → ℂ) : ComplexMeasure (LevelField ι n D.L N (K - k)) :=
  ((Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦ specialUnitaryHaar n).withDensityᵥ
    fun U ↦ (D.historyWeight x N K h k U : ℂ) * ς U).map (D.blockField N K k)

/-- **`τ_h = τ_h[e^{-βA_K}]`** (II-5-15) on the Borel sets — reduction to a Borel block map and an
integrable density: the complex measure of the density `e^{-βA_K}` is the positive history
measure. The density is integrable at positive couplings (`integrable_historyWeight_mul_exp`,
HistoryBorel); the block map is Borel given Borel one-step means (`measurable_blockField`), whose
Borel property is reduced to the continuity of `𝓜` on `S_c` (I-3-55,
`measurable_stepMean_of_continuousOn`; owed, Divergences YM3-HIST-GEOMETRY, YM3-MEAN-ID). -/
theorem historyComplexMeasure_exp_apply (h : D.HistoryRecord x N K) (k : ℕ)
    (hM : Measurable (D.blockField N K k))
    (hi : Integrable
      (fun U ↦ D.historyWeight x N K h k U * Real.exp (-(x 0 * D.wilsonAction N K U)))
      (Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦ specialUnitaryHaar n))
    {s : Set (LevelField ι n D.L N (K - k))} (hs : MeasurableSet s) :
    D.historyComplexMeasure x N K h k
        (fun U ↦ ((Real.exp (-(x 0 * D.wilsonAction N K U)) : ℝ) : ℂ)) s =
      ((D.historyMeasure x N K h k s).toReal : ℂ) := by
  have hi' : Integrable (fun U ↦ ((D.historyWeight x N K h k U *
      Real.exp (-(x 0 * D.wilsonAction N K U)) : ℝ) : ℂ))
      (Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦ specialUnitaryHaar n) :=
    hi.ofReal
  have hfun : (fun U ↦ (D.historyWeight x N K h k U : ℂ) *
      ((Real.exp (-(x 0 * D.wilsonAction N K U)) : ℝ) : ℂ)) = fun U ↦
      ((D.historyWeight x N K h k U * Real.exp (-(x 0 * D.wilsonAction N K U)) : ℝ) : ℂ) :=
    funext fun _ ↦ (Complex.ofReal_mul _ _).symm
  rw [historyComplexMeasure, hfun, VectorMeasure.map_apply _ hM hs,
    withDensityᵥ_apply hi' (hM hs), historyMeasure, Measure.map_apply hM hs,
    withDensity_apply _ (hM hs),
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun U ↦ mul_nonneg
      (D.historyWeight_nonneg_and_le x N K h k U).1 (Real.exp_pos _).le)
      hi.aestronglyMeasurable.restrict]
  exact integral_ofReal

/-! ### At most one history passes (Prop II-5-46) -/

omit [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
variable {x N K} in
/-- **The regions of a history read only its earlier outcomes**: two records with the same `P₀`
and the same outcomes through step `j + 1` have the same regions of that step. -/
theorem historyRegions_congr {h h' : D.HistoryRecord x N K} (hb : h.bare = h'.bare) :
    ∀ j, (∀ i ≤ j, h.outcome i = h'.outcome i) →
      D.historyRegions x N K h j = D.historyRegions x N K h' j
  | 0, ho => by
    simp only [historyRegions, firstComplement, hb, ho 0 le_rfl]
  | j + 1, ho => by
    have ih := historyRegions_congr hb j fun i hi ↦ ho i (Nat.le_succ_of_le hi)
    simp only [historyRegions]
    rw [ih, ho (j + 1) le_rfl]

omit [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
variable {x N K} in
/-- **The small-field complement of a step reads only the failed `P`- and `Q`-cubes of the step**
(eq:history-first-domain, eq:history-step-domain): besides the earlier outcomes. -/
theorem historyRegions_fst_congr {h h' : D.HistoryRecord x N K} (hb : h.bare = h'.bare) {j : ℕ}
    (ho : ∀ i < j, h.outcome i = h'.outcome i)
    (hP : (h.outcome j).failedP = (h'.outcome j).failedP)
    (hQ : (h.outcome j).failedQ = (h'.outcome j).failedQ) :
    (D.historyRegions x N K h j).1 = (D.historyRegions x N K h' j).1 := by
  cases j with
  | zero => simp only [historyRegions, firstComplement, hb, hP, hQ]
  | succ j =>
    have ih := D.historyRegions_congr hb j fun i hi ↦ ho i (Nat.lt_succ_of_le hi)
    simp only [historyRegions, HistoryStep.complementOf, outcomeStep_hullP, outcomeStep_hullQ, ih,
      hP, hQ]

omit [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
variable {x N K} in
theorem selectionP_congr {h h' : D.HistoryRecord x N K} (hb : h.bare = h'.bare) {j : ℕ}
    (ho : ∀ i < j, h.outcome i = h'.outcome i) :
    D.selectionP x N K h j = D.selectionP x N K h' j := by
  cases j with
  | zero => simp only [selectionP, hb]
  | succ j =>
    simp only [selectionP, D.historyRegions_congr hb j fun i hi ↦ ho i (Nat.lt_succ_of_le hi)]

omit [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
variable {x N K} in
theorem gaugeRegion_congr {h h' : D.HistoryRecord x N K} (hb : h.bare = h'.bare) {j : ℕ}
    (ho : ∀ i < j, h.outcome i = h'.outcome i)
    (hP : (h.outcome j).failedP = (h'.outcome j).failedP) :
    D.gaugeRegion x N K h j = D.gaugeRegion x N K h' j := by
  cases j with
  | zero => simp only [gaugeRegion, hb, hP]
  | succ j =>
    simp only [gaugeRegion, hP, D.historyRegions_congr hb j fun i hi ↦ ho i (Nat.lt_succ_of_le hi)]

omit [Fintype n] [DecidableEq n] in
variable {x N K} in
theorem collaredDomains_congr {h h' : D.HistoryRecord x N K} {k : ℕ}
    (hd : ∀ m ≤ k, D.historyDomain x N K h m = D.historyDomain x N K h' m) :
    D.collaredDomains x N K h k = D.collaredDomains x N K h' k := by
  funext m
  cases m with
  | zero => simp only [collaredDomains, hd 0 (Nat.zero_le k)]
  | succ m =>
    simp only [collaredDomains]
    split_ifs with hm
    · simp only [domainSites, hd m hm]
    · rfl

variable {x N K} in
/-- **The bond tests of a step read the history only through its domains** `Ω_m`, `m ≤ t`. -/
theorem bondPass_congr {h h' : D.HistoryRecord x N K} {k : ℕ}
    (hd : ∀ m ≤ k, D.historyDomain x N K h m = D.historyDomain x N K h' m) :
    D.bondPass x N K h k = D.bondPass x N K h' k := by
  have hc := D.collaredDomains_congr hd
  funext b δ
  unfold bondPass fluctuationDefined fluctuationField relativeBond
  rw [hc, hd k le_rfl]

variable {x N K} in
theorem rimPass_congr {h h' : D.HistoryRecord x N K} {k : ℕ}
    (hd : ∀ m ≤ k, D.historyDomain x N K h m = D.historyDomain x N K h' m) :
    D.rimPass x N K h k = D.rimPass x N K h' k := by
  funext c
  unfold rimPass rimStar stepStrip
  rw [D.bondPass_congr hd, hd k le_rfl]

variable {x N K} in
theorem cubeBondPass_congr {h h' : D.HistoryRecord x N K} {k : ℕ}
    (hd : ∀ m ≤ k, D.historyDomain x N K h m = D.historyDomain x N K h' m) :
    D.cubeBondPass x N K h k = D.cubeBondPass x N K h' k := by
  funext q
  unfold cubeBondPass
  rw [D.bondPass_congr hd]

variable {x N K} in
/-- **The failed bond-cube test cubes are the failing cubes** (proof of Prop II-5-46, L33994–33998:
"Every bond tested by a cube outside `R` has `χ_b = 1` … Thus `R` is precisely the failed cube
set"): at a field passing the outcome of step `t = k + 1` of a history, at `δ_k ≥ 0` (so that
`χ_b^0 ≤ χ_b`, `δ_k^♭ ≤ δ_k`). -/
theorem failedR_eq_of_mem_outcomeEvent {h : D.HistoryRecord x N K} {k : ℕ}
    (hδ : 0 ≤ fluctuationThreshold D.A₀ D.A₁ D.p₀ (Real.sqrt (x k))⁻¹)
    (hR : (h.outcome k).failedR ⊆ partitionCellsIn (D.densityCube x (towerSize D.L N K) (k + 1))
      (D.coarseCell x (towerSize D.L N K) (k + 1)) (cubeInterior 1 (D.historyDomain x N K h k)))
    {U : LevelField ι n D.L N K} (hU : U ∈ D.outcomeEvent x N K h k) :
    (h.outcome k).failedR = {q | q ∈ partitionCellsIn (D.densityCube x (towerSize D.L N K) (k + 1))
      (D.coarseCell x (towerSize D.L N K) (k + 1)) (cubeInterior 1 (D.historyDomain x N K h k)) ∧
        U ∉ D.cubeBondPass x N K h k q} := by
  set ET := exploredBondSet (D.stepCollar x N K k (D.historyRegions x N K h k).1)
    (D.stepRim x N K k (D.historyRegions x N K h k).1)
    (D.stepHit x N K k (D.historyRegions x N K h k).1) (D.historyRegions x N K h k).1
    (D.testHull x N K k (h.outcome k).failedR) (h.outcome k).bonds (h.outcome k).rims
  have hmono : ∀ b, D.bondPass x N K h k b (D.collarThreshold (Real.sqrt (x k))⁻¹) ⊆
      D.bondPass x N K h k b (fluctuationThreshold D.A₀ D.A₁ D.p₀ (Real.sqrt (x k))⁻¹) :=
    fun b V hV ↦ ⟨hV.1, hV.2.trans_le ((D.collarThreshold_le hδ).trans (by linarith))⟩
  obtain ⟨-, hE⟩ := hU
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, -⟩ := hE
  ext q
  constructor
  · intro hq
    exact ⟨hR hq, Set.mem_iInter₂.1 h1 q hq⟩
  · rintro ⟨hqd, hqU⟩
    by_contra hqR
    refine hqU (Set.mem_iInter₂.2 fun b hb ↦ ?_)
    have hbU : b ∈ D.unexploredBonds x N K h k := Set.mem_iUnion₂.2 ⟨q, ⟨hqd, hqR⟩, hb⟩
    by_cases hET : b ∈ ET
    · by_cases hbI : b ∈ (h.outcome k).bonds
      · exact (Set.mem_iInter₂.1 h3 b hbI).1
      · exact hmono b (Set.mem_iInter₂.1 h4 b ⟨hET, hbI⟩)
    · exact Set.mem_iInter₂.1 h2 b ⟨hbU, hET⟩

variable {x N K} in
/-- **One step of the uniqueness of the passing history** (proof of Prop II-5-46, L33994–34003): two
histories of depth `k` with the same `P₀` and the same outcomes before step `j + 1 ≤ k`, passed by
the same field, have the same outcome at step `j + 1`: the selectors determine `P_t` and `Q_t`
(`eq_setOf_of_mem_selectorEvent`), hence `Ω_t`; the cube tests determine `R`
(`failedR_eq_of_mem_outcomeEvent`); the fluctuation factor determines `(I, 𝖱^lo)`
(`eq_exploration_of_mem_explorationEvent`). -/
theorem outcome_eq_of_mem_outcomeEvent {k j : ℕ} (hj : j < k)
    (hδ : 0 ≤ fluctuationThreshold D.A₀ D.A₁ D.p₀ (Real.sqrt (x j))⁻¹)
    [NeZero (cubeCount (towerSize D.L N K) (D.M * D.cellLength x (j + 1)) D.L (j + 1))]
    {h h' : D.HistoryRecord x N K} (hh : D.IsHistory x N K k h) (hh' : D.IsHistory x N K k h')
    (hb : h.bare = h'.bare) (ho : ∀ i < j, h.outcome i = h'.outcome i)
    {U : LevelField ι n D.L N K} (hU : U ∈ D.outcomeEvent x N K h j)
    (hU' : U ∈ D.outcomeEvent x N K h' j) : h.outcome j = h'.outcome j := by
  obtain ⟨hP₁, hQ₁, hR₁, hA₁⟩ := hh.2.2 j hj
  obtain ⟨hP₂, hQ₂, hR₂, hA₂⟩ := hh'.2.2 j hj
  have hRe₁ := D.failedR_eq_of_mem_outcomeEvent hδ hR₁ hU
  have hRe₂ := D.failedR_eq_of_mem_outcomeEvent hδ hR₂ hU'
  obtain ⟨⟨⟨hPe₁, -⟩, hQe₁⟩, hEe₁⟩ := hU
  obtain ⟨⟨⟨hPe₂, -⟩, hQe₂⟩, hEe₂⟩ := hU'
  have hP : (h.outcome j).failedP = (h'.outcome j).failedP := by
    rw [eq_setOf_of_mem_selectorEvent hP₁ hPe₁, eq_setOf_of_mem_selectorEvent hP₂ hPe₂,
      D.selectionP_congr hb ho]
  have hQ : (h.outcome j).failedQ = (h'.outcome j).failedQ := by
    rw [eq_setOf_of_mem_selectorEvent hQ₁ hQe₁, eq_setOf_of_mem_selectorEvent hQ₂ hQe₂,
      D.gaugeRegion_congr hb ho hP]
  have h1 := D.historyRegions_fst_congr hb ho hP hQ
  have hdom : ∀ m ≤ j, D.historyDomain x N K h m = D.historyDomain x N K h' m := by
    intro m hm
    rcases lt_or_eq_of_le hm with hm | rfl
    · unfold historyDomain
      rw [D.historyRegions_congr hb m fun i hi ↦ ho i (by omega)]
    · unfold historyDomain
      rw [h1]
  have hR : (h.outcome j).failedR = (h'.outcome j).failedR := by
    rw [hRe₁, hRe₂, D.cubeBondPass_congr hdom, hdom j le_rfl]
  have hX₁ := eq_exploration_of_mem_explorationEvent _ _ _ _ _ hA₁ hEe₁
  have hX₂ := eq_exploration_of_mem_explorationEvent _ _ _ _ _ hA₂ hEe₂
  have hI : (h.outcome j).bonds = (h'.outcome j).bonds := by
    rw [hX₁.1, hX₂.1, h1, hR, D.bondPass_congr hdom, D.rimPass_congr hdom]
  have hlo : (h.outcome j).rims = (h'.outcome j).rims := by
    rw [hX₁.2, hX₂.2, h1, hR, D.bondPass_congr hdom, D.rimPass_congr hdom]
  exact StepOutcome.ext hP hQ hR hI hlo

variable {x N K} in
/-- **At most one history passes** (YM3_main.tex Prop II-5-46, L33848–33850, the uniqueness half of
`#{h ∈ ℋ_k : 𝟏_h(U) = 1} = 1`; proof L33994–34003): two histories of depth `k` passed by the same
bare field are equal, at `δ_j ≥ 0` (II-1-11; positive under `A₀, A₁ > 0`,
`fluctuationThreshold_pos`) and nonempty coarse tori of cells. The existence half is
`exists_isHistory_mem_historyEvent` and the partition clause `ncard_passedHistories_eq_one`
(HistoryPartition, through eq:history-explored-small). -/
theorem eq_of_isHistory_of_mem_historyEvent {k : ℕ}
    (hδ : ∀ j < k, 0 ≤ fluctuationThreshold D.A₀ D.A₁ D.p₀ (Real.sqrt (x j))⁻¹)
    (hcell : ∀ j < k,
      NeZero (cubeCount (towerSize D.L N K) (D.M * D.cellLength x (j + 1)) D.L (j + 1)))
    {h h' : D.HistoryRecord x N K} (hh : D.IsHistory x N K k h) (hh' : D.IsHistory x N K k h')
    {U : LevelField ι n D.L N K} (hU : U ∈ D.historyEvent x N K h k)
    (hU' : U ∈ D.historyEvent x N K h' k) : h = h' := by
  have hev (g : D.HistoryRecord x N K) (hg : U ∈ D.historyEvent x N K g k) (j : ℕ) (hj : j < k) :
      U ∈ D.outcomeEvent x N K g j :=
    Set.mem_iInter₂.1 hg j (Finset.mem_range.2 hj)
  have hb : h.bare = h'.bare := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hh.1 rfl, hh'.1 rfl]
    · have e (g : D.HistoryRecord x N K) (hg : U ∈ D.historyEvent x N K g k) :
          g.bare = {q | q ∈ Set.univ ∧ U ∉ D.barePass x N K q} := by
        obtain ⟨⟨⟨-, hB⟩, -⟩, -⟩ := hev g hg 0 hk
        rw [ite_eq_left rfl] at hB
        exact eq_setOf_of_mem_selectorEvent (Set.subset_univ _) hB
      rw [e h hU, e h' hU']
  have ho : ∀ j ≤ k, ∀ i < j, h.outcome i = h'.outcome i := by
    intro j
    induction j with
    | zero => intro _ i hi; omega
    | succ j ih =>
      intro hj i hi
      have ih' := ih (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact ih' i hi
      · have := hcell i (by omega)
        exact D.outcome_eq_of_mem_outcomeEvent (by omega) (hδ i (by omega)) hh hh' hb ih'
          (hev h hU i (by omega)) (hev h' hU' i (by omega))
  refine HistoryRecord.ext hb (funext fun j ↦ ?_)
  rcases lt_or_ge j k with hj | hj
  · exact ho (j + 1) hj j (Nat.lt_succ_self j)
  · rw [hh.2.1 j hj, hh'.2.1 j hj]

end ConstructionData

end LatticeGauge.LargeField
