/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.OneTermPotential
public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundCoordinates
public import GibbsMeasure.Model.LatticeGauge.LargeField.AnalyticCore
public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalGaussian

/-!
# The octet evaluation and the fourth potential

YM3_main.tex (upstream `5d883a6`), §"Inner substitution on an octet" (L40295–40345), the octet
evaluation (II-48-33, L40711–40723) and §"The fourth potential" (II-52-7/9/79/78,
L41085–41166), at height `k`, the step `k → k + 1` and a GIVEN shift family `𝔥`.

* `towerMapsFrom A a`: the one-step maps of the tower over the level torus `(ℤ/L^a N)^ι`, those
  of the tower over `(ℤ/N)^ι` at the levels `a + i` (`towerSize_add`).
* `cubeOctet k q` (`siteOctet_eq_cubeOctet`): the octet `□` of level `k` at the upper corner of
  the level-`(k-1)` cube `q` (L40305–40306); `octetCorner`, `octetCombBase`: its centre `x_□` and
  the level-`k` site `y₀ = x_□ + (e₁ + e₂ + e₃)/2` (L40322–40324), as bare sites.
* `octetTower D N K k q m`: the `𝔯₁` tower of `Z = □^{∼5}` truncated at depth `m`
  (L40306–40309), on the torus of the tower of depth `m` (bare spacing `η_m`).
* `octetRowLog`: `i⁻¹ log M_{𝐁^□_m}(W)` on its reduced rows; `octetPotential`:
  `ℍ_m = 𝓗_{𝐁^□_m, 1}` (I-82-15/16), the canonical potential with the node normalisation of
  I-82-16 (the first coordinate of `backgroundCoordinates`, `backgroundCoordinates_spec`) over the
  trivial datum, where `U₀ = U°(1) = 1` (`axialReference_one`).
* `octetCombGauge`: `g(x) = 𝐔(Γ_{y₀,x})` along the coordinate comb (I-3-90, `axialWord` of the
  combs `oc`); `octetCombField`: `W = 𝐔^g` (L40322–40327). Fields `e^{iηA}` are `expField`.
* `octetCoarsePotential` (`A_{□,k} = ℍ_k(B_V)`, `B_V = i⁻¹ log V`, `V = M_{𝐁^□_k}(W)`),
  `octetInnerPotential` (`A_{□,j} = ℍ_j(Q_{□,j})`, `Q_{□,j} = i⁻¹ log M_{𝐁^□_j}(e^{iη_k A_{□,k}})`),
  `octetInnerTriple` (`(1, A_{□,j}, J^{(j)}(e^{iη_j A_{□,j}}))|_X`) and `octetEvaluation`
  (`E^□(P′)`, II-48-33). PROVED: linearity in `E` (II-49-44, "The map `E ↦ E^□` is linear").
* `oldUnpointedTerm` (`H^{(j)}`, `0` off the slots `1 ≤ j ≤ k`, L41096); `narrowPointedTerm`
  (`∑_{z ∈ X ⊂ □(z)^{∼2}} (E_{X,z}^{□(z)} - E_{X,z}(1))`); `narrowUnpointedTerm`
  (`H^{(j)}(X, ·)^{□(z_X)} - H^{(j)}(X, 1)`).
* `fourthPotentialAt`: `𝕍′[𝔣∘](Y; 𝔲) = ∑_{𝔦 : X_𝔦^↑ ⊂ Y} 𝕍[f_𝔦](Y; 𝔲)` over the four families of
  II-52-79 (II-52-78, L41143–41162); `fourthPotential` at the coordinates `𝒜 = g B` (rs113 §9
  Lane C). Witnesses: `fourthPotentialAt_zero` ("At height zero this rule is zero", L41166),
  `narrowPointedPotential_one`, `narrowUnpointedPotential_one` ("For `k = 1` the second and fourth
  families are empty", L41157), `fourthPotentialAt_of_unpointed_eq_zero` (no unpointed
  members: the third and fourth families vanish), `termDifferencePotential_zero` (`𝕍[0] = 0`).

## The source reading

* Domains: the families range over `𝒟_j` (`IsLocalizationDomain`), pointed members at `z ∈ X`
  ("A pointed family consists of local terms `E(X, ·, z)` for `X ∈ 𝒟_j` and `z ∈ X ∩ 𝕋^{(j)}`",
  L37295–37298; "Unspecified members are zero"). "Evaluation at `𝟏` means evaluation at
  `(𝟏, 0)`" (L37308).
* Towers of depth `m` live on the torus of the tower of depth `m` over `(ℤ/L^{K-m} N)^ι`
  (W118's reading of the step's response, `(L, N′, K) := (L, L^{K-m} N, m)`): its bare spacing is
  `η_m = L^{-m}` in level-`m` units, so `e^{iη_m ℍ_m}` is the source's. The tori agree for
  `m ≤ K` (`towerSize_add`) and are identified by `castSite` / `castLink`.
* `y₀`: in the corner convention of the cube partitions the centre `x_□` of the octet is the upper
  corner of its base cube and `y₀` the level-`k` site whose block starts there, read on the bare
  torus as its block centre (`levelEmbedN`). The comb displacements are the representatives of
  `x - y₀` of least absolute value (`ZMod.valMinAbs`; "`|n_μ| < N_q/2`", L2379–2382).
* The background data — the combs `oc`, the class constant `a_orb`, the one-step real maps `A`
  (`𝓜`), the complex datum radius `r_B` of I-82-15 and the coordinate radius `r` — are parameters
  (as `analyticCore`) until the construction data carry them.

Elsewhere: the locality "depends only on `𝐔` on the inner bonds of `□^{∼5}`" of II-49-44 is
`octetEvaluation_congr` and `v(y₀) = I` of (eq:octet-comb-datum) is `octetCombGauge_octetCombBase`
(OctetLocality); the octet radius system and the parameters (I-93-95), (I-93-101) are OctetRadii.
The clauses of (eq:octet-comb-datum): `M_{𝐁^□_n}(𝐔) = V^v` is
`finestComplexAverage_octetRow_eq_gaugeTransform`, `|V - I| < K_□ M α₀` is
`norm_octetRow_sub_one_lt` (OctetCombAverage), `|v(x)| |v(x)⁻¹| < e^{K_□ M α₁}` is
`norm_inv_mul_norm_octetCombGauge_lt` (OctetCombDatum); the display on the window domain is
`octetCombDatum_of_mem_octetWindowDomain` (OctetCombAverage). Owed (lgt Divergences
YM3-STEP-PROGRAMME, R13-1): that `E^□` is defined on `𝒰°_k(X′; b₀^{oc}, b₁^{oc})` and the bounds
II-49-46/48/49 (prop:inner-substitution).
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator
open NormedSpace

/-! ### The one-step maps of the tower over a level -/

section Maps

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- **The one-step maps of the tower over a level** `(ℤ/L^a N)^ι`: the maps `A (a + i)` of the
tower over `(ℤ/N)^ι`, read through the identification `n_{a+i} = (n_a)_i` of the tori
(`towerSize_add`; `castLink`, the identity for equal moduli). -/
def towerMapsFrom {L N : ℕ} (A : (i : ℕ) → LevelField ι n L N (i + 1) → LevelField ι n L N i)
    (a i : ℕ) (U : LevelField ι n L (towerSize L N a) (i + 1)) :
    LevelField ι n L (towerSize L N a) i :=
  fun b ↦ A (a + i) (fun l ↦ U (castLink _ _ l)) (castLink _ _ b)

end Maps

/-! ### The octet, its tower and its comb -/

section Geometry

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ}

variable (L N K M) in
/-- **The octet of a cube** `q` of level `k - 1` (L40305–40306: "the union of the eight cubes of
`π_{n-1}` meeting a vertex"): the cubes `q + t`, `t ∈ {0, 1}^ι`, meeting its upper corner. -/
def cubeOctet (k : ℕ) (q : Cubes ι L N K M (k - 1)) : Region ι L N K M (k - 1) :=
  (Fintype.piFinset fun _ : ι ↦ ({0, 1} : Finset ℕ)).image fun t ν ↦ q ν + ((t ν : ℕ) : ZMod _)

/-- The octet `□(z)` of a site is the octet of its level-`(k-1)` cube (L41128–41130). -/
theorem siteOctet_eq_cubeOctet (k j : ℕ) (z : ι → ZMod (towerSize L N (K - j))) :
    siteOctet L N K M k j z = cubeOctet L N K M k (octetBaseCube L N K M k j z) :=
  rfl

variable (L N K M) in
/-- **The centre `x_□` of an octet** (L40322): the upper corner of its base cube `q`, the bare
site `(q + 1) M L^{k-1}`. -/
def octetCorner (k : ℕ) (q : Cubes ι L N K M (k - 1)) : BareSite ι L N K :=
  fun ν ↦ ((((q ν).val + 1) * (M * L ^ (k - 1)) : ℕ) : ZMod _)

variable (L N K M) in
/-- **The base of the octet combs** `y₀ = x_□ + (e₁ + e₂ + e₃)/2` (L40322–40324, level-`k` units):
the level-`k` site whose block starts at `x_□` (`towerIndex`), read on the bare torus as its block
centre (`levelEmbedN`). -/
def octetCombBase (k : ℕ) (q : Cubes ι L N K M (k - 1)) : BareSite ι L N K :=
  levelEmbedN L N K (K - k) (towerIndex L N K (K - k) (octetCorner L N K M k q))

end Geometry

section Octet

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

variable (D : ConstructionData ι n) [NeZero D.L]

/-- **The octet tower at depth `m`** (L40306–40309: "its `𝔯₁` tower and its truncations"): the
`𝔯₁` tower (`ruleTower`, cube side `𝔐`, `R₁ = L^{r₁'}`, `M₁ = L^{m₁'}`) of the bare sites of
`Z = □^{∼5}` (`touchRegion` five times), from the bare level, truncated after depth `m`
(`truncatedDomains`), on the torus of the tower of depth `m` over `(ℤ/L^{K-m} N)^ι`. -/
noncomputable def octetTower (N K k : ℕ) [NeZero N] (q : Cubes ι D.L N K D.M (k - 1)) (m : ℕ) :
    ℕ → Finset (BareSite ι D.L (towerSize D.L N (K - m)) m) := by
  classical
  exact truncatedDomains (ruleTower TowerRule.one D.L D.𝔐 (D.L ^ D.r₁') (D.L ^ D.m₁') 0
    (univ.filter fun x ↦ castSite ι _ (towerSize D.L N K) x ∈
      domainSites (towerSize D.L N K) D.M D.L (k - 1)
        ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q)))) m

/-- **The logarithmic datum on the octet rows** `i⁻¹ log M_{𝐁^□_m}(W)` (L40711–40716): on the
reduced rows `𝐁^□_m` of the octet tower at depth `m` (`reducedRows`, every inward bond removed,
L39638–39639), `M` the complex average of `W` (`finestComplexAverage`, the complex branch at every
step) read on the torus of depth `m`, `log` the series at `1` read through the traceless part (as
`towerLog`). It is `B_V = i⁻¹ log V`, `V = M_{𝐁^□_k}(W)`, at `m = k`, and `Q_{□,j}` at `m = j`. -/
noncomputable def octetRowLog (N K k : ℕ) [NeZero N] (q : Cubes ι D.L N K D.M (k - 1)) (m : ℕ)
    (W : LatticeLink (BareSite ι D.L N K) ι → (Matrix n n ℂ)ˣ) :
    RowField n (reducedRows D.L (towerSize D.L N (K - m)) m (octetTower D N K k q m)) :=
  fun r ↦ toTraceless n ((-Complex.I) • seriesLog ℂ
    (finestComplexAverage D.L (towerSize D.L N (K - m)) m r.1 (fun l ↦ W (castLink _ _ l))
      r.2.1 : Matrix n n ℂ))

/-- **The canonical potential of the octet tower** `ℍ_m(B) = 𝓗_{𝐁^□_m, 1}(B)` (I-82-15/16,
L39654–39665; L40711–40716): the canonical potential `𝓗_{𝐁♭,V₀}` of the octet tower at depth `m`
over the trivial datum `V₀ = 1`, the first coordinate of `backgroundCoordinates` (on its domain
`Φ_{𝐁,1}(B) = (e^{iη_m 𝓗(B)} U₀)^{u_B}`, `𝖱_𝗆 Dᵀ 𝓗(B) = 0` and the node normalisation
`u_B(y) v_q[U₀; η𝓗(B)](y) = I`, `backgroundCoordinates_spec`), with the combs `oc`, the one-step
maps of the tower over the level `K - m` (`towerMapsFrom`), the class constant `a_orb`, the datum
radius `r_B` and the coordinate radius `r`; a form on the bare torus, zero off the inner bonds of
`Ω₀` (`innerExtend`, read through `castLink`). -/
noncomputable def octetPotential (oc : List ι) (aorb rB r : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i) (k : ℕ)
    (q : Cubes ι D.L N K D.M (k - 1)) (m : ℕ)
    (B : RowField n (reducedRows D.L (towerSize D.L N (K - m)) m (octetTower D N K k q m))) :
    Form ι n (BareSite ι D.L N K) :=
  fun l ↦ innerExtend n (Pi.single · 1) (octetTower D N K k q m 0)
    (backgroundCoordinates D.L (towerSize D.L N (K - m)) m oc (octetTower D N K k q m)
      (towerMapsFrom A (K - m)) aorb rB r 1 B).1 (castLink _ _ l)

/-- **The comb gauge of an octet** `g(x) = 𝐔(Γ_{y₀,x})` (L40322–40325): the transport of `𝐔` from
the comb base `y₀` (`octetCombBase`) along the coordinate comb `Γ_{y₀,x}` (I-3-90: the coordinates
adjusted in the order of the combs `oc`, `axialWord`) of the displacement `x - y₀` of least
absolute value (`ZMod.valMinAbs`). -/
noncomputable def octetCombGauge (oc : List ι) (N K k : ℕ) (q : Cubes ι D.L N K D.M (k - 1))
    (U : LatticeLink (BareSite ι D.L N K) ι → (Matrix n n ℂ)ˣ) :
    BareSite ι D.L N K → (Matrix n n ℂ)ˣ :=
  fun x ↦ pathHolonomy (Pi.single · 1) U (octetCombBase D.L N K D.M k q)
    (axialWord oc fun μ ↦ (x μ - octetCombBase D.L N K D.M k q μ).valMinAbs)

/-- **The comb-gauged field** `W = 𝐔^g` (L40324–40325), `U^u(⟨x, y⟩) = u(x) U u(y)⁻¹`
(`gaugeTransform`, L511–514). -/
noncomputable def octetCombField (oc : List ι) (N K k : ℕ) (q : Cubes ι D.L N K D.M (k - 1))
    (U : LatticeLink (BareSite ι D.L N K) ι → (Matrix n n ℂ)ˣ) :
    LatticeLink (BareSite ι D.L N K) ι → (Matrix n n ℂ)ˣ :=
  gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
    (octetCombGauge D oc N K k q U) U

/-- **The coarse octet potential** `A_{□,k} = ℍ_k(B_V)`, `B_V = i⁻¹ log V`, `V = M_{𝐁^□_k}(W)`
(L40711–40714), of the comb-gauged field `W` of `𝐔`. -/
noncomputable def octetCoarsePotential (oc : List ι) (aorb rB r : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i) (k : ℕ)
    (q : Cubes ι D.L N K D.M (k - 1))
    (U : LatticeLink (BareSite ι D.L N K) ι → (Matrix n n ℂ)ˣ) : Form ι n (BareSite ι D.L N K) :=
  octetPotential D oc aorb rB r N K A k q k
    (octetRowLog D N K k q k (octetCombField D oc N K k q U))

/-- **The inner octet potential** `A_{□,j} = ℍ_j(Q_{□,j})`,
`Q_{□,j} = i⁻¹ log M_{𝐁^□_j}(e^{iη_k A_{□,k}})` (L40714–40716). -/
noncomputable def octetInnerPotential (oc : List ι) (aorb rB r : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i) (k j : ℕ)
    (q : Cubes ι D.L N K D.M (k - 1))
    (U : LatticeLink (BareSite ι D.L N K) ι → (Matrix n n ℂ)ˣ) : Form ι n (BareSite ι D.L N K) :=
  octetPotential D oc aorb rB r N K A k q j (octetRowLog D N K k q j
    (expField fun l ↦ ((levelSpacing D.L k : ℝ) : ℂ) •
      (octetCoarsePotential D oc aorb rB r N K A k q U l : Matrix n n ℂ)))

/-- **The inner triple of the octet evaluation** `(1, A_{□,j}, J^{(j)}(e^{iη_j A_{□,j}}))|_X`
(II-48-33, L40720–40723): the current `J = D_Uᵀ F_U` (I-2-7; `current`, no projection) of
`e^{iη_j A_{□,j}}` (`expField`) at the spacing `η_j`, read through the traceless part (`F_U` is
traceless on `SL(2, ℂ)` by Cayley–Hamilton, (I-2-6), L2901–2906), restricted to the bonds meeting
`X` (`restrictTriple` at `j' = j`). -/
noncomputable def octetInnerTriple (oc : List ι) (aorb rB r : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i) (k j : ℕ)
    (q : Cubes ι D.L N K D.M (k - 1)) (X : Region ι D.L N K D.M j)
    (U : LatticeLink (BareSite ι D.L N K) ι → (Matrix n n ℂ)ˣ) : Triple ι n (BareSite ι D.L N K) :=
  restrictTriple D N K j j (domainSites (towerSize D.L N K) D.M D.L j X)
    (1, octetInnerPotential D oc aorb rB r N K A k j q U, fun l ↦ toTraceless n
      (current (Pi.single · 1) (ContinuousLinearMap.id ℂ (Matrix n n ℂ)) (levelSpacing D.L j)
        (expField fun l' ↦ ((levelSpacing D.L j : ℝ) : ℂ) •
          (octetInnerPotential D oc aorb rB r N K A k j q U l' : Matrix n n ℂ)) l))

/-- **The octet evaluation** `E^□(P′) = E((1, A_{□,j}, J^{(j)}(e^{iη_j A_{□,j}}))|_X)`,
`𝐔 = 𝐔(P′)` (II-48-33, L40711–40723), of a level-`j` term `E` on `X` (a function of the pair,
II-16-13) at the octet of level `k` with base cube `q`: `E` at the pair of the inner triple at the
spacing `η_j` (`triplePair`). -/
noncomputable def octetEvaluation (oc : List ι) (aorb rB r : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i) (k j : ℕ)
    (q : Cubes ι D.L N K D.M (k - 1)) (X : Region ι D.L N K D.M j)
    (E : Pair ι n (BareSite ι D.L N K) → ℂ) (P' : Pair ι n (BareSite ι D.L N K)) : ℂ :=
  E (triplePair (levelSpacing D.L j) (octetInnerTriple D oc aorb rB r N K A k j q X P'.1))

variable {D}

/-- **The octet evaluation is additive in the term** (II-49-44: "The map `E ↦ E^□` is
linear"). -/
theorem octetEvaluation_add (oc : List ι) (aorb rB r : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i) (k j : ℕ)
    (q : Cubes ι D.L N K D.M (k - 1)) (X : Region ι D.L N K D.M j)
    (E E' : Pair ι n (BareSite ι D.L N K) → ℂ) (P' : Pair ι n (BareSite ι D.L N K)) :
    octetEvaluation D oc aorb rB r N K A k j q X (E + E') P' =
      octetEvaluation D oc aorb rB r N K A k j q X E P' +
        octetEvaluation D oc aorb rB r N K A k j q X E' P' :=
  rfl

/-- **The octet evaluation is homogeneous in the term** (II-49-44). -/
theorem octetEvaluation_smul (oc : List ι) (aorb rB r : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i) (k j : ℕ)
    (q : Cubes ι D.L N K D.M (k - 1)) (X : Region ι D.L N K D.M j) (c : ℂ)
    (E : Pair ι n (BareSite ι D.L N K) → ℂ) (P' : Pair ι n (BareSite ι D.L N K)) :
    octetEvaluation D oc aorb rB r N K A k j q X (c • E) P' =
      c * octetEvaluation D oc aorb rB r N K A k j q X E P' :=
  rfl

end Octet

/-! ### The four families and the fourth potential -/

section Fourth

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- **The old unpointed term** `H^{(j)}(X, ·)` (L41094–41096) of an earlier array of height `k`:
the unpointed family's slot `j` for `1 ≤ j ≤ k` ("Set `H^{(j)} = 0` off its slot"), `0` at the
other levels. -/
def oldUnpointedTerm (D : ConstructionData ι n) (N K k : ℕ)
    (old : EarlierArray ι n D.L N K D.M k) (j : ℕ) (X : Region ι D.L N K D.M j)
    (Q : Pair ι n (BareSite ι D.L N K)) : ℂ :=
  if 1 ≤ j ∧ j ≤ k then old.2.2 j X Q else 0

/-- **The narrow pointed term of a site** (II-52-79, second family, L41147–41149):
`∑_{z ∈ X ⊂ □(z)^{∼2}} (E_{X,z}^{□(z)} - E_{X,z}(𝟏))`, over the domains `X ∈ 𝒟_j` containing `z`
and narrow at `z`, the octet evaluation at the octet `□(z)` of the site (`octetEvaluation` at
`octetBaseCube`), `𝟏` the pair `(𝟏, 0)` (L37308); a local term of level `k` on `X′(z)`. -/
noncomputable def narrowPointedTerm (D : ConstructionData ι n) [NeZero D.L] (oc : List ι)
    (aorb rB r : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i) (k : ℕ)
    (old : EarlierArray ι n D.L N K D.M k) (j : ℕ) (z : ι → ZMod (towerSize D.L N (K - j)))
    (P' : Pair ι n (BareSite ι D.L N K)) : ℂ := by
  classical
  exact ∑ᶠ (X : Region ι D.L N K D.M j)
      (_ : IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L j) X ∧
        z ∈ domainPoints D.L N K D.M j X ∧ IsNarrowAt D.L N K D.M k j z X),
    (octetEvaluation D oc aorb rB r N K A k j (octetBaseCube D.L N K D.M k j z) X
        (oldPointedTerm D N K k old j X z) P' - oldPointedTerm D N K k old j X z (1, 0))

/-- **The narrow unpointed term of a domain** (II-52-79, fourth family, L41151–41152):
`H^{(j)}(X, ·)^{□(z_X)} - H^{(j)}(X, 𝟏)`, the octet evaluation at the octet of the first site
`z_X` (`regionFirstSite`); a local term of level `k` on `X′(z_X)`. -/
noncomputable def narrowUnpointedTerm (D : ConstructionData ι n) [NeZero D.L] (oc : List ι)
    (aorb rB r : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i) (k : ℕ)
    (old : EarlierArray ι n D.L N K D.M k) (j : ℕ) (X : Region ι D.L N K D.M j)
    (P' : Pair ι n (BareSite ι D.L N K)) : ℂ :=
  octetEvaluation D oc aorb rB r N K A k j
      (octetBaseCube D.L N K D.M k j (regionFirstSite D.L N K D.M j X)) X
      (oldUnpointedTerm D N K k old j X) P' - oldUnpointedTerm D N K k old j X (1, 0)

/-- **The narrow pointed part of the fourth potential** (II-52-79 second family, II-52-78): the
sum of `𝕍[f_{(j,z)}](Y; 𝔲)` (`termDifferencePotential` at level `k`, domain `X′(z)`) over the
levels `1 ≤ j < k` and the level-`j` sites `z` with `X′(z)^↑ ⊆ Y`. -/
noncomputable def narrowPointedPotential (D : ConstructionData ι n) [NeZero D.L] (oc : List ι)
    (aorb rB r : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i) (k : ℕ)
    (old : EarlierArray ι n D.L N K D.M k) (𝔥 : ShiftFamily ι n D N K k)
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1)))) : ℂ := by
  classical
  exact ∑ j ∈ Ico 1 k, ∑ z : ι → ZMod (towerSize D.L N (K - j)),
    if liftRegion D.L N K D.M k k (octetDomain D.L N K D.M k j z) ⊆ Y then
      termDifferencePotential D N K k k 𝔥 (octetDomain D.L N K D.M k j z)
        (narrowPointedTerm D oc aorb rB r N K A k old j z) Y P 𝒜
    else 0

/-- **The wide unpointed part of the fourth potential** (II-52-79 third family, II-52-78): the sum
of `𝕍[H^{(j)}(X, ·)](Y; 𝔲)` over the levels `1 ≤ j ≤ k` and the wide domains `X ∈ 𝒟_j` with
`X^↑ ⊆ Y` (a `finsum`, finite when the level-`j` cubes exist). -/
noncomputable def wideUnpointedPotential (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ)
    [NeZero N] (old : EarlierArray ι n D.L N K D.M k) (𝔥 : ShiftFamily ι n D N K k)
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1)))) : ℂ := by
  classical
  exact ∑ j ∈ Icc 1 k, ∑ᶠ (X : Region ι D.L N K D.M j)
      (_ : IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L j) X ∧
        ¬ IsNarrow D.L N K D.M k j X ∧ liftRegion D.L N K D.M j k X ⊆ Y),
    termDifferencePotential D N K k j 𝔥 X (oldUnpointedTerm D N K k old j X) Y P 𝒜

/-- **The narrow unpointed part of the fourth potential** (II-52-79 fourth family, II-52-78): the
sum of `𝕍[f_{(j,X)}](Y; 𝔲)` (level `k`, domain `X′(z_X)`) over the levels `1 ≤ j < k` and the
narrow domains `X ∈ 𝒟_j` with `X′(z_X)^↑ ⊆ Y`. -/
noncomputable def narrowUnpointedPotential (D : ConstructionData ι n) [NeZero D.L] (oc : List ι)
    (aorb rB r : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i) (k : ℕ)
    (old : EarlierArray ι n D.L N K D.M k) (𝔥 : ShiftFamily ι n D N K k)
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1)))) : ℂ := by
  classical
  exact ∑ j ∈ Ico 1 k, ∑ᶠ (X : Region ι D.L N K D.M j)
      (_ : IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L j) X ∧
        IsNarrow D.L N K D.M k j X ∧ liftRegion D.L N K D.M k k
          (octetDomain D.L N K D.M k j (regionFirstSite D.L N K D.M j X)) ⊆ Y),
    termDifferencePotential D N K k k 𝔥
      (octetDomain D.L N K D.M k j (regionFirstSite D.L N K D.M j X))
      (narrowUnpointedTerm D oc aorb rB r N K A k old j X) Y P 𝒜

/-- **The fourth potential** `𝕍′[𝔣∘](Y; 𝔲) = ∑_{𝔦 : X_𝔦^↑ ⊂ Y} 𝕍[f_𝔦](Y; 𝔲)` (II-52-78,
L41159–41162) over the four families of II-52-79 (L41143–41154): the wide pointed terms
`E_{X,z}` (`widePointedPotential`), the narrow pointed octet terms (`narrowPointedPotential`),
the wide unpointed terms `H^{(j)}(X, ·)` (`wideUnpointedPotential`) and the narrow unpointed octet
terms (`narrowUnpointedPotential`), at `𝔲 = (P, 𝒜)` and the shift family `𝔥`. -/
noncomputable def fourthPotentialAt (D : ConstructionData ι n) [NeZero D.L] (oc : List ι)
    (aorb rB r : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i) (k : ℕ)
    (old : EarlierArray ι n D.L N K D.M k) (𝔥 : ShiftFamily ι n D N K k)
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1)))) : ℂ :=
  widePointedPotential D N K k old 𝔥 Y P 𝒜 +
    narrowPointedPotential D oc aorb rB r N K A k old 𝔥 Y P 𝒜 +
    wideUnpointedPotential D N K k old 𝔥 Y P 𝒜 +
    narrowUnpointedPotential D oc aorb rB r N K A k old 𝔥 Y P 𝒜

/-- **The fourth potential in the scalar coordinates** (rs113 §9 Lane C): `𝕍′` at
`𝒜 = g B` (`potentialCoupling`, `g = t^{-1/2}`, L39041) and the nonpivot field of the
coordinates `B` (`coordinateField`, colour basis `b`), as `jacobianPotential`. -/
noncomputable def fourthPotential [Fintype κ] (D : ConstructionData ι n) [NeZero D.L]
    (oc : List ι) (aorb rB r : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i) (k : ℕ) (t : ℝ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (old : EarlierArray ι n D.L N K D.M k) (𝔥 : ShiftFamily ι n D N K k)
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (B : NonpivotCoord κ D N K k Y → ℂ) : ℂ :=
  fourthPotentialAt D oc aorb rB r N K A k old 𝔥 Y P
    (potentialCoupling t • coordinateField D N K k b Y B)

/-- **Witness**: "At height zero this rule is zero" (L41166). -/
theorem fourthPotentialAt_zero (D : ConstructionData ι n) [NeZero D.L] (oc : List ι)
    (aorb rB r : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i)
    (old : EarlierArray ι n D.L N K D.M 0) (𝔥 : ShiftFamily ι n D N K 0)
    (Y : Region ι D.L N K D.M 0) (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (0 + 1)))) :
    fourthPotentialAt D oc aorb rB r N K A 0 old 𝔥 Y P 𝒜 = 0 := by
  simp [fourthPotentialAt, widePointedPotential, narrowPointedPotential,
    wideUnpointedPotential, narrowUnpointedPotential]

/-- **Witness**: "For `k = 1` the second … famil[y is] empty" (L41157). -/
theorem narrowPointedPotential_one (D : ConstructionData ι n) [NeZero D.L] (oc : List ι)
    (aorb rB r : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i)
    (old : EarlierArray ι n D.L N K D.M 1) (𝔥 : ShiftFamily ι n D N K 1)
    (Y : Region ι D.L N K D.M 1) (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (1 + 1)))) :
    narrowPointedPotential D oc aorb rB r N K A 1 old 𝔥 Y P 𝒜 = 0 := by
  simp [narrowPointedPotential]

/-- **Witness**: "For `k = 1` the … fourth famil[y is] empty" (L41157). -/
theorem narrowUnpointedPotential_one (D : ConstructionData ι n) [NeZero D.L] (oc : List ι)
    (aorb rB r : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i)
    (old : EarlierArray ι n D.L N K D.M 1) (𝔥 : ShiftFamily ι n D N K 1)
    (Y : Region ι D.L N K D.M 1) (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (1 + 1)))) :
    narrowUnpointedPotential D oc aorb rB r N K A 1 old 𝔥 Y P 𝒜 = 0 := by
  simp [narrowUnpointedPotential]

/-- **`𝕍[0] = 0`**: the one-term potential of the zero term vanishes. -/
theorem termDifferencePotential_zero (D : ConstructionData ι n) [NeZero D.L] (N K k j : ℕ)
    [NeZero N] (𝔥 : ShiftFamily ι n D N K k) (X : Region ι D.L N K D.M j)
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1)))) :
    termDifferencePotential D N K k j 𝔥 X (fun _ ↦ 0) Y P 𝒜 = 0 := by
  have h := termDifferencePotential_smul D N K k j 𝔥 X 0 (fun _ ↦ 0) Y P 𝒜
  simp only [zero_mul] at h
  exact h

/-- **Without unpointed members the unpointed families vanish** (rs113 §9 Lane C: "For the real
progression the unpointed slot is zero"): if the unpointed families of the array are zero, so are
the third and fourth families. -/
theorem fourthPotentialAt_of_unpointed_eq_zero (D : ConstructionData ι n) [NeZero D.L]
    (oc : List ι) (aorb rB r : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i) (k : ℕ)
    (old : EarlierArray ι n D.L N K D.M k) (hold : old.2.2 = 0) (𝔥 : ShiftFamily ι n D N K k)
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1)))) :
    fourthPotentialAt D oc aorb rB r N K A k old 𝔥 Y P 𝒜 =
      widePointedPotential D N K k old 𝔥 Y P 𝒜 +
        narrowPointedPotential D oc aorb rB r N K A k old 𝔥 Y P 𝒜 := by
  have hH0 (j : ℕ) (X : Region ι D.L N K D.M j) (Q : Pair ι n (BareSite ι D.L N K)) :
      oldUnpointedTerm D N K k old j X Q = 0 := by
    simp [oldUnpointedTerm, hold]
  have hH (j : ℕ) (X : Region ι D.L N K D.M j) :
      oldUnpointedTerm D N K k old j X = fun _ ↦ 0 :=
    funext (hH0 j X)
  have hN (j : ℕ) (X : Region ι D.L N K D.M j) :
      narrowUnpointedTerm D oc aorb rB r N K A k old j X = fun _ ↦ 0 := by
    funext Q
    simp only [narrowUnpointedTerm, octetEvaluation, hH0, sub_self]
  simp only [fourthPotentialAt, wideUnpointedPotential, narrowUnpointedPotential, hH, hN,
    termDifferencePotential_zero, finsum_zero, sum_const_zero, add_zero]

end Fourth

end LatticeGauge.LargeField
