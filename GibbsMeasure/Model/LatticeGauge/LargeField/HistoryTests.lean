/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.InnerLocality
public import GibbsMeasure.Model.LatticeGauge.LargeField.AverageLift
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.IntrinsicLog
public import GibbsMeasure.Model.LatticeGauge.LargeField.FieldStrength

/-!
# The minimal orbit and the cube tests of the history decomposition

`YM3/YM3_main.tex` (upstream `5d883a6`), def:local-regularity (L3094–3117), def:regular-critical
(L3204–3231) and §history-decomposition L33588–33638, on the carrier's region sequences
(`Ω : ℕ → Finset (BareSite ι L N K)`, `Ω j` the bare sites of YM3's `Ω_j`; a tower of depth
`j ≤ K` is the sequence with empty members beyond `j`, `truncatedDomains`).

* `IsStablyDefinedAt dom f x` (L33588–33591): the partial map with domain `dom` and total
  extension `f` is defined and continuous on an open neighbourhood of `x`; its stable domain is
  open and `f` is continuous there (`isOpen_setOf_isStablyDefinedAt`,
  `continuousOn_setOf_isStablyDefinedAt`, as stated at L33589–33590).
* `localRegularSet L N K Ω r`: `𝔘_k(𝐁, r)` (def:local-regularity, eq:regional-regularity):
  `|∂U(p) - 1| < r η_k² 𝖫(p)^{-2}` at the inner bare plaquettes and `|J(U)(b)| < r 𝖫(b)^{-3}` at the
  bonds where the current is defined (`fullLinks`), `J` at spacing `η_k` (the carrier's `current`,
  CMP 109 (1.8), with no projection); in the carrier's unit spacing these are `r L^{-2j}` and
  `r L^{-3j}`, `j` the layer. At `G = SU(2)` the current is the source's `J(U) = D_Uᵀ F_U`,
  `F_U = (∂U - ∂U⁻¹)/(2iξ²)` (I-2-7): `current_toUnitaryLevelField_eq_regionCurlTranspose`, at
  the inner bonds, which are all the full links when `d ≥ 2` (`mem_innerBonds_of_mem_fullLinks`).
* `criticalClass L N K Ω A V r`: `𝒞(𝐁, V; r)` (def:regular-critical, L3214–3218): the critical
  configurations on the inner bare bonds of `Ω₀` (identity elsewhere) of the constraint set
  `C(𝐁^♭, V)` (`reducedCriticalSet`) in `𝔘_k(𝐁, r)`; `residualOrbit`: `{U^u : u ∈ 𝒢^res}` on the
  inner bonds (`InnerLocality`: the extension by the identity of the gauge transforms);
  `IsMinimalOrbit`: `𝒞(𝐁, V)` is nonempty and is the residual orbit of each of its members
  (L3219–3222); `orbitRep`: a member (`U_𝐁(V)`, "any element of this orbit", L3223–3224).
* `ConstructionData.cubeTower D j R`: the `𝔯₂`-tower of a region `R` of bare sites truncated at
  depth `j` (I-3-78, L3298–3300; `ruleTower .two` at `𝔐`, `R₁ = L^{r₁'}`, `M₁ = L^{m₁'}`);
  `liftedDatum`: the datum `M_{𝐁}(Q^{s*}_j V_j)` of a level-`j` field (I-3-75, `gaugeBlockLift`,
  `finestAverage` by `stepMean`); `cubeOrbitDefined`, `cubeOrbitRep`: the reduced minimal orbit
  `U_{j,□}(V_j) = U^♭_{j,D}(V_j)` of the tower of `D = □^{∼4}` at the radius `ε_v` (L33591–33597).
* `ConstructionData.cubeCurvature`: `𝗆_{j,□}(V_j) = max_p |∂U_{j,□}(V_j)(p) - 1|` over the inner
  bare plaquettes of `□^∼` (L33597–33600); `maxCurvature_eq_cubeCurvature`: it does not depend on
  the representative (every member of the orbit has it, the residual gauges conjugating the inner
  plaquettes); `densityPass`: the passing set of the density test `χ_j(□)`
  (eq:history-density-test, L33604–33610), and of the bare test at `j = 0` (L33611).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-! ### Stably defined maps -/

section Stable

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **A stably defined partial map** (YM3_main.tex L33588–33591: "A partial map is stably defined
at a point if it is defined and continuous on an open neighborhood of that point"): the map with
domain `dom` and total extension `f` is defined (`⊆ dom`) and continuous on an open neighbourhood
of `x`. -/
def IsStablyDefinedAt (dom : Set X) (f : X → Y) (x : X) : Prop :=
  ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ O ⊆ dom ∧ ContinuousOn f O

/-- **The stable domain is open** (L33589–33590). -/
theorem isOpen_setOf_isStablyDefinedAt (dom : Set X) (f : X → Y) :
    IsOpen {x | IsStablyDefinedAt dom f x} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨O, hO, hx, hdom, hf⟩
  exact ⟨O, fun y hy ↦ ⟨O, hO, hy, hdom, hf⟩, hO, hx⟩

/-- **The restriction to the stable domain is continuous** (L33590). -/
theorem continuousOn_setOf_isStablyDefinedAt (dom : Set X) (f : X → Y) :
    ContinuousOn f {x | IsStablyDefinedAt dom f x} := by
  rintro x ⟨O, hO, hx, -, hf⟩
  exact ((hf x hx).continuousAt (hO.mem_nhds hx)).continuousWithinAt

theorem setOf_isStablyDefinedAt_subset (dom : Set X) (f : X → Y) :
    {x | IsStablyDefinedAt dom f x} ⊆ dom := by
  rintro x ⟨O, -, hx, hdom, -⟩
  exact hdom hx

/-- **Witness**: a continuous map defined everywhere is stably defined everywhere. -/
theorem isStablyDefinedAt_univ {f : X → Y} (hf : Continuous f) (x : X) :
    IsStablyDefinedAt Set.univ f x :=
  ⟨Set.univ, isOpen_univ, trivial, subset_rfl, hf.continuousOn⟩

end Stable

/-! ### The regularity class and the minimal orbit -/

section Orbit

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}

variable (L N K) in
/-- **The regularity class** `𝔘_k(𝐁, r)` (YM3_main.tex def:local-regularity, L3094–3117,
eq:regional-regularity) of a region sequence `Ω`: `|∂U(p) - 1| < r L^{-2j(p)}` at the inner bare
plaquettes and `|J(U)(b)| < r L^{-3j(b)}` at the bonds where the current is defined (all four
plaquettes inner, `fullLinks`), `j` the layer (`plaquetteLayer`, `linkLayer`) and `J` the
carrier's `current` at unit spacing with no projection; at `G = SU(2)` it is the source's
`J = D_Uᵀ F_U` of (I-2-7) (`current_toUnitaryLevelField_eq_regionCurlTranspose`). In YM3's units
(`η_k = L^{-k}`, `𝖫 = L^{j-k}`, the current at spacing `η_k`) these are the printed
`r η_k² 𝖫(p)^{-2}` and `r 𝖫(b)^{-3}`. -/
def localRegularSet (Ω : ℕ → Finset (BareSite ι L N K)) (r : ℝ) : Set (LevelField ι n L N K) :=
  {U | toUnitaryLevelField U ∈ guardedRegularSet (Pi.single · 1)
    (current (Pi.single · 1) (ContinuousLinearMap.id ℂ (Matrix n n ℂ)) 1) L (fun _ ↦ r)
    (fun _ ↦ r) Ω K {p | p.corners (Pi.single · 1) ⊆ ↑(Ω 0)}
    (fullLinks (Pi.single · 1) ↑(Ω 0))}

/-- **Witness of `𝔘_k(𝐁, r)`: the flat field lies in it** for `r > 0`. -/
theorem one_mem_localRegularSet [NeZero L] (Ω : ℕ → Finset (BareSite ι L N K)) {r : ℝ}
    (hr : 0 < r) : (1 : LevelField ι n L N K) ∈ localRegularSet L N K Ω r := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  simp only [localRegularSet, guardedRegularSet, Set.mem_ofPred_eq, toUnitaryLevelField_one]
  refine ⟨fun p _ ↦ ?_, fun l _ ↦ ?_⟩
  · simp only [plaquetteHolonomy, squareHolonomy, Pi.one_apply, mul_one, inv_one,
      OneMemClass.coe_one, sub_self, norm_zero]
    exact mul_pos hr (pow_pos (levelSpacing_pos hL _) 2)
  · rw [current_one, norm_zero]
    exact mul_pos hr (pow_pos (levelSpacing_pos hL _) 3)

/-- **A full link is inner** when there is a second direction (`d ≥ 2`): the square at its site
spanned by its direction and another one contains it, and its corners lie in the region. -/
theorem mem_innerBonds_of_mem_fullLinks {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    [Nontrivial ι] {e : ι → X} {Y : Finset X} {b : LatticeLink X ι}
    (hb : b ∈ fullLinks e (↑Y : Set X)) : b ∈ innerBonds e Y := by
  obtain ⟨ν, hν⟩ := exists_ne b.dir
  have hp : b ∈ (b.plaquette e ⟨ν, hν⟩ false).links e := by
    unfold LatticeLink.plaquette
    split_ifs
    · exact LatticePlaquette.mem_links.2 (Or.inl rfl)
    · exact LatticePlaquette.mem_links.2 (Or.inr (Or.inr (Or.inr rfl)))
  have hc := hb _ hp
  have h₁ : b.site ∈ (b.plaquette e ⟨ν, hν⟩ false).corners e := ⟨b, hp, Or.inl rfl⟩
  have h₂ : b.site + e b.dir ∈ (b.plaquette e ⟨ν, hν⟩ false).corners e := ⟨b, hp, Or.inr rfl⟩
  simp only [innerBonds, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨Finset.mem_coe.1 (hc h₁), Finset.mem_coe.1 (hc h₂)⟩

variable [NeZero L] [NeZero N]

/-- **The current of `𝔘_k(𝐁, r)` is `J(U) = D_Uᵀ F_U`** (YM3_main.tex (I-2-7), L2895–2898, with
the domain convention L2911–2915): at `G = SU(2)` (`#n = 2`), at an inner bond `b` of `Ω₀` all of
whose plaquettes are inner (`fullLinks`), the current read by `localRegularSet` (unit spacing, no
projection) is the region transpose `regionCurlTranspose` (`D_Uᵀ`, (I-2-5)) of the field strength
`F_U` (`plaquetteFieldStrength`) on the inner plaquettes, of the field in `SL(2, ℂ)`
(`Unitary.toUnits`; `current_toUnits`, `current_eq_regionCurlTranspose`). -/
theorem current_toUnitaryLevelField_eq_regionCurlTranspose (hn : Fintype.card n = 2)
    (Ω : ℕ → Finset (BareSite ι L N K)) (U : LevelField ι n L N K)
    (b : ↥(innerBonds (Pi.single · 1) (Ω 0)))
    (hb : b.1 ∈ fullLinks (Pi.single · 1) (↑(Ω 0) : Set (BareSite ι L N K))) :
    current (Pi.single · 1) (ContinuousLinearMap.id ℂ (Matrix n n ℂ)) 1
        (toUnitaryLevelField U) b.1 =
      (regionCurlTranspose n (Pi.single · 1) (Ω 0) 1 (Unitary.toUnits ∘ toUnitaryLevelField U)
        (fun p ↦ ⟨plaquetteFieldStrength (Pi.single · 1) 1
            (Unitary.toUnits ∘ toUnitaryLevelField U) p.1,
          plaquetteFieldStrength_mem_tracelessSubmodule _ hn
            (fun l ↦ (Matrix.mem_specialUnitaryGroup_iff.1 (U l).2).2) 1 p.1⟩) b :
        Matrix n n ℂ) := by
  rw [← current_toUnits]
  exact current_eq_regionCurlTranspose hn one_ne_zero _
    (fun l ↦ (Matrix.mem_specialUnitaryGroup_iff.1 (U l).2).2) b hb

variable (L N K) in
/-- **The critical class** `𝒞(𝐁, V; r)` (YM3_main.tex def:regular-critical, L3214–3218) of a
region sequence over a reduced datum `V`: the configurations on the inner bare bonds of `Ω₀` (the
identity on the other links) which are critical over `V` (`reducedCriticalSet`: in the constraint
set `C(𝐁^♭, V)` and stationary along its differentiable curves) and lie in `𝔘_k(𝐁, r)`. -/
def criticalClass (Ω : ℕ → Finset (BareSite ι L N K))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (V : (i : Fin (K + 1)) → ↥(reducedRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ)
    (r : ℝ) : Set (LevelField ι n L N K) :=
  {U | (∀ b : LatticeLink (BareSite ι L N K) ι,
      ¬ (b.site ∈ Ω 0 ∧ b.site + Pi.single b.dir 1 ∈ Ω 0) → U b = 1) ∧
    U ∈ reducedCriticalSet L N K Ω A V ∧ U ∈ localRegularSet L N K Ω r}

variable (L N K) in
/-- **The residual orbit** `{U^u : u ∈ 𝒢^res(𝐁^♭)}` (L2064–2066, L3220) of a configuration on the
inner bonds of `Ω₀`: the extensions by the identity of its gauge transforms by the residual
gauges (`InnerLocality`). -/
def residualOrbit (Ω : ℕ → Finset (BareSite ι L N K)) (U : LevelField ι n L N K) :
    Set (LevelField ι n L N K) :=
  {W | ∃ u ∈ residualGaugeGroup L N K (Matrix.specialUnitaryGroup n ℂ) Ω (reducedRows L N K Ω),
    W = (↑(innerBonds (Pi.single · 1) (Ω 0)) :
      Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)}

variable (L N K) in
/-- **The minimal orbit exists** (YM3_main.tex def:regular-critical, L3219–3222: "If
`𝒞(𝐁, V)` is nonempty and `𝒞(𝐁, V) = {U^u : u ∈ 𝒢^res(𝐁)}` for `U ∈ 𝒞(𝐁, V)`, call it the minimal
orbit"), at the radius `r = ε_v`. -/
def IsMinimalOrbit (Ω : ℕ → Finset (BareSite ι L N K))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (V : (i : Fin (K + 1)) → ↥(reducedRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ)
    (r : ℝ) : Prop :=
  (criticalClass L N K Ω A V r).Nonempty ∧
    ∀ U ∈ criticalClass L N K Ω A V r, criticalClass L N K Ω A V r = residualOrbit L N K Ω U

variable (L N K) in
open Classical in
/-- **An element of the minimal orbit** `U_𝐁(V)` (L3223–3224: "Write `U_𝐁(V)` for any element of
this orbit; an invariant function of `U_𝐁(V)` has its common value on the orbit"); the flat field
when the orbit does not exist, where no statement reads it. -/
noncomputable def orbitRep (Ω : ℕ → Finset (BareSite ι L N K))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (V : (i : Fin (K + 1)) → ↥(reducedRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ)
    (r : ℝ) : LevelField ι n L N K :=
  if h : IsMinimalOrbit L N K Ω A V r then h.1.some else 1

theorem orbitRep_mem_criticalClass {Ω : ℕ → Finset (BareSite ι L N K)}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    {V : (i : Fin (K + 1)) → ↥(reducedRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ} {r : ℝ}
    (h : IsMinimalOrbit L N K Ω A V r) :
    orbitRep L N K Ω A V r ∈ criticalClass L N K Ω A V r := by
  simp only [orbitRep, h, ↓reduceDIte]
  exact h.1.some_mem

/-- **Witness of the minimal orbit**: over a datum of the empty region sequence the critical class
is the flat field, the residual orbit of the flat field (`r > 0`). -/
theorem isMinimalOrbit_empty [Nonempty n]
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (V : (i : Fin (K + 1)) →
      ↥(reducedRows L N K (fun _ ↦ (∅ : Finset (BareSite ι L N K))) i) →
        Matrix.specialUnitaryGroup n ℂ) {r : ℝ} (hr : 0 < r) :
    IsMinimalOrbit L N K (fun _ ↦ ∅) A V r := by
  have hV : V = fun (i : Fin (K + 1))
      (b : ↥(reducedRows L N K (fun _ ↦ (∅ : Finset (BareSite ι L N K))) i)) ↦
        finestAverage L N i (1 : LevelField ι n L N K) b.1 A := by
    funext i b
    exact absurd b.2 (Finset.eq_empty_iff_forall_notMem.1 (reducedRows_empty i) b.1)
  have hC : criticalClass L N K (fun _ ↦ ∅) A V r = {1} := by
    ext U
    simp only [criticalClass, Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.notMem_empty,
      false_and, not_false_eq_true, forall_const]
    refine ⟨fun h ↦ funext h.1, ?_⟩
    rintro rfl
    exact ⟨fun _ ↦ rfl, hV ▸ one_mem_reducedCriticalSet _ A, one_mem_localRegularSet _ hr⟩
  refine ⟨hC ▸ Set.singleton_nonempty 1, fun U hU ↦ ?_⟩
  rw [hC] at hU ⊢
  rw [Set.mem_singleton_iff.1 hU]
  ext W
  simp only [Set.mem_singleton_iff, residualOrbit, Set.mem_ofPred_eq]
  have he : (↑(innerBonds (Pi.single · 1) (∅ : Finset (BareSite ι L N K))) :
      Set (LatticeLink (BareSite ι L N K) ι)) = ∅ := by
    ext b; simp [innerBonds]
  rw [he]
  simp only [Set.mulIndicator_empty]
  exact ⟨fun h ↦ ⟨1, one_mem _, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

end Orbit

/-! ### The reduced backgrounds of the cubes and the density tests -/

namespace ConstructionData

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) (N K : ℕ) [NeZero D.L] [NeZero N]

/-- **The `𝔯₂`-tower of a region to depth `j`** (YM3_main.tex I-3-78, L3298–3300: "the full
determining set of its `𝔯₂`-tower"; §"Separated towers", L2217–2245): the tower
`ruleTower .two` of the region `R` of bare sites from the bare level, at the powers
`𝔐 = L^{𝔐'}`, `R₁ = L^{r₁'}`, `M₁ = L^{m₁'}` of the data, with empty members beyond depth `j`. -/
noncomputable def cubeTower (j : ℕ) (R : Finset (BareSite ι D.L N K)) :
    ℕ → Finset (BareSite ι D.L N K) :=
  truncatedDomains (ruleTower .two D.L D.𝔐 (D.L ^ D.r₁') (D.L ^ D.m₁') 0 R) j

/-- **The datum induced by a level-`j` field** `M_𝐁(Q^{s*}_j V_j) = ((ℳ^i(Q^{s*}_j V_j))|_{Γ_i})_i`
(YM3_main.tex (I-3-75), L2048–2054) on the reduced rows of a region sequence: the averages by the
one-step maps `stepMean` of the block lift `Q^{s*}` (`gaugeBlockLift`). -/
noncomputable def liftedDatum (Ω : ℕ → Finset (BareSite ι D.L N K)) (j : ℕ)
    (V : LevelField ι n D.L N (K - j)) :
    (i : Fin (K + 1)) → ↥(reducedRows D.L N K Ω i) → Matrix.specialUnitaryGroup n ℂ :=
  fun i b ↦ finestAverage D.L N i (gaugeBlockLift D.L N K (K - j) V) b.1 (stepMean D N)

/-- **The minimal orbit of a region at a level-`j` field exists** (L33591–33597; def:regular-
critical at the radius `ε_v`): the reduced minimal orbit `U^♭_{j,R}(V_j)` of the `𝔯₂`-tower of
`R`. -/
def cubeOrbitDefined (j : ℕ) (R : Finset (BareSite ι D.L N K))
    (V : LevelField ι n D.L N (K - j)) : Prop :=
  IsMinimalOrbit D.L N K (D.cubeTower N K j R) (stepMean D N)
    (D.liftedDatum N K (D.cubeTower N K j R) j V) D.εv

/-- **The reduced minimal orbit of a region** `U^♭_{j,R}(V_j)` (L33591–33597, I-3-78 reduced):
an element of the minimal orbit of the `𝔯₂`-tower of `R` over the induced datum, at `ε_v`. -/
noncomputable def cubeOrbitRep (j : ℕ) (R : Finset (BareSite ι D.L N K))
    (V : LevelField ι n D.L N (K - j)) : LevelField ι n D.L N K :=
  orbitRep D.L N K (D.cubeTower N K j R) (stepMean D N)
    (D.liftedDatum N K (D.cubeTower N K j R) j V) D.εv

/-- **The largest curvature on a region** `max_p |∂U(p) - 1|` over the bare plaquettes with all
corners in `S`. -/
noncomputable def maxCurvature (U : LevelField ι n D.L N K) (S : Finset (BareSite ι D.L N K)) :
    ℝ := by
  classical
  exact (((univ.filter fun p : LatticePlaquette (BareSite ι D.L N K) ι ↦
      p.corners (Pi.single · 1) ⊆ ↑S).sup fun p ↦
    ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) - 1‖₊ : NNReal) : ℝ)

/-- The bare sites of a set of sites, as a finite set. -/
noncomputable def siteFinset (S : Set (BareSite ι D.L N K)) : Finset (BareSite ι D.L N K) := by
  classical
  exact univ.filter (· ∈ S)

/-- **The curvature of a density cube** `𝗆_{j,□}(V_j)` (YM3_main.tex L33597–33600): the largest
`|∂U_{j,□}(V_j)(p) - 1|` over the inner bare plaquettes of `□^∼`, at the reduced minimal orbit
`U_{j,□}(V_j) = U^♭_{j,D}(V_j)` of the tower of `D = □^{∼4}`. -/
noncomputable def cubeCurvature (x : ℕ → ℝ) (j : ℕ) (q : D.HistoryCube x N K j)
    (V : LevelField ι n D.L N (K - j)) : ℝ :=
  D.maxCurvature N K
    (D.cubeOrbitRep N K j (D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) j 4 q)) V)
    (D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) j 1 q))

/-- **The passing set of the density test** `χ_j(□)` (YM3_main.tex eq:history-density-test,
L33604–33610): for `j ≥ 1` the level-`j` fields at which `𝗆_{j,□}` is stably defined (its domain
the existence of the reduced minimal orbit) and `𝗆_{j,□} < ε_j η_j²`, `η_j = L^{-j}`,
`ε_j = A₀ g_j y_j^{𝔭₀}`; for `j = 0` the bare fields whose plaquettes in `□^∼` are within `ε_0`
of `1` (L33611: "For `j = 0` use the bare plaquettes of `V_0` in `□^∼` and the threshold `ε_0`
directly"). -/
noncomputable def densityPass (x : ℕ → ℝ) (j : ℕ) (q : D.HistoryCube x N K j) :
    Set (LevelField ι n D.L N (K - j)) :=
  if j = 0 then
    {V | D.maxCurvature N K (fun b ↦ V (castLink _ _ b))
      (D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) j 1 q)) <
        smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x 0))⁻¹}
  else
    {V | IsStablyDefinedAt
      {V' | D.cubeOrbitDefined N K j
        (D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) j 4 q)) V'}
      (D.cubeCurvature N K x j q) V ∧
      D.cubeCurvature N K x j q V <
        smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹ * ((D.L : ℝ) ^ j)⁻¹ ^ 2}

/-- **The curvature is constant on a residual orbit** (def:regular-critical L3220–3224: "an
invariant function of `U_𝐁(V)` has its common value on the orbit"): a residual gauge acts on the
plaquettes of the inner bonds of `Ω₀` by conjugation at the base site
(`plaquetteHolonomy_gaugeTransform`), which keeps the distance to `1`
(`norm_coe_specialUnitary_mul_mul_inv_sub_one`); so `max_p |∂W(p) - 1|` over the plaquettes with
corners in `S ⊆ Ω₀` is the same at every member `W` of the residual orbit of `U`. -/
theorem maxCurvature_of_mem_residualOrbit {Ω : ℕ → Finset (BareSite ι D.L N K)}
    {S : Finset (BareSite ι D.L N K)} (hS : S ⊆ Ω 0) {U W : LevelField ι n D.L N K}
    (hW : W ∈ residualOrbit D.L N K Ω U) :
    D.maxCurvature N K W S = D.maxCurvature N K U S := by
  classical
  obtain ⟨u, -, rfl⟩ := hW
  have key (p : LatticePlaquette (BareSite ι D.L N K) ι) (hc : p.corners (Pi.single · 1) ⊆ ↑S) :
      ‖((plaquetteHolonomy (Pi.single · 1) ((↑(innerBonds (Pi.single · 1) (Ω 0)) :
          Set (LatticeLink (BareSite ι D.L N K) ι)).mulIndicator
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)) p :
              Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖₊ =
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖₊ := by
    have hin (l : LatticeLink (BareSite ι D.L N K) ι) (hl : l ∈ p.links (Pi.single · 1)) :
        l ∈ (↑(innerBonds (Pi.single · 1) (Ω 0)) : Set (LatticeLink (BareSite ι D.L N K) ι)) :=
      Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        hS (hc ⟨l, hl, Or.inl rfl⟩), hS (hc ⟨l, hl, Or.inr rfl⟩)⟩)
    rw [plaquetteHolonomy_congr_of_links fun l hl ↦ Set.mulIndicator_of_mem (hin l hl) _,
      plaquetteHolonomy_gaugeTransform]
    exact NNReal.eq (norm_coe_specialUnitary_mul_mul_inv_sub_one _ _)
  unfold maxCurvature
  exact congrArg (fun t : NNReal ↦ (t : ℝ))
    (Finset.sup_congr rfl fun p hp ↦ key p (Finset.mem_filter.1 hp).2)

/-- **On a minimal orbit the curvature does not depend on the representative**: every member of
`𝒞(𝐁, V)` has the curvature of `U_𝐁(V)` (`orbitRep`) on every `S ⊆ Ω₀`. -/
theorem maxCurvature_eq_of_mem_criticalClass {Ω : ℕ → Finset (BareSite ι D.L N K)}
    {A : (j : ℕ) → LevelField ι n D.L N (j + 1) → LevelField ι n D.L N j}
    {V : (i : Fin (K + 1)) → ↥(reducedRows D.L N K Ω i) → Matrix.specialUnitaryGroup n ℂ}
    {r : ℝ} (hmin : IsMinimalOrbit D.L N K Ω A V r) {S : Finset (BareSite ι D.L N K)}
    (hS : S ⊆ Ω 0) {U : LevelField ι n D.L N K} (hU : U ∈ criticalClass D.L N K Ω A V r) :
    D.maxCurvature N K U S = D.maxCurvature N K (orbitRep D.L N K Ω A V r) S := by
  rw [hmin.2 _ (orbitRep_mem_criticalClass hmin)] at hU
  exact D.maxCurvature_of_mem_residualOrbit N K hS hU

/-- **`𝗆_{j,□}` is independent of the orbit representative** (YM3_main.tex L33597–33600): where the
reduced minimal orbit of the tower of `□^{∼4}` exists, every member of it has the curvature
`𝗆_{j,□}(V_j)` on the inner plaquettes of `□^∼` (`□^∼ ⊆ □^{∼4}`, the bottom member of the tower). -/
theorem maxCurvature_eq_cubeCurvature (x : ℕ → ℝ) (j : ℕ) (q : D.HistoryCube x N K j)
    (V : LevelField ι n D.L N (K - j))
    (hV : D.cubeOrbitDefined N K j
      (D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) j 4 q)) V)
    {U : LevelField ι n D.L N K}
    (hU : U ∈ criticalClass D.L N K
      (D.cubeTower N K j (D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) j 4 q)))
      (stepMean D N) (D.liftedDatum N K
        (D.cubeTower N K j (D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) j 4 q))) j V)
      D.εv) :
    D.maxCurvature N K U (D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) j 1 q)) =
      D.cubeCurvature N K x j q V := by
  refine D.maxCurvature_eq_of_mem_criticalClass N K hV (fun y hy ↦ ?_) hU
  simp only [cubeTower, truncatedDomains, Nat.zero_le, ↓reduceIte, ruleTower_zero]
  simp only [siteFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  exact D.densityNbhd_mono x _ j (by norm_num) q hy

end ConstructionData

end LatticeGauge.LargeField
