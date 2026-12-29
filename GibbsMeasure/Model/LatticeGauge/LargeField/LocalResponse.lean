/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PieceProjection
public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundCoordinates
public import GibbsMeasure.Model.LatticeGauge.LargeField.InteractionPotential
public import GibbsMeasure.Model.LatticeGauge.CurlAdjointCurl

/-!
# Positions, local regions and the localized response maps

`YM3/YM3_main.tex` @5d883a6 (YM3): the positions of `sec:multiscale-sums` and
`sec:nonlinear-response`, the local regions of prop:decoupled-local-propagators and the localized
maps of `sec:decoupled-response` (L32893–32979), at the YM3 objects of a region sequence `Ω` on
the bare torus `(ℤ/L^K N)^ι`.

* `covariantDifference ξ U ν b`: `∇_ν f(x) = ξ⁻¹ (Ad 𝐔(⟨x, ν⟩) f(x + ξ e_ν) - f(x))` at the
  component `f = A_κ`, `b = ⟨x, κ⟩` (L19254–19262); `plaquetteCurl ξ U p`:
  `D A(p) = ∇_μ A_ν - ∇_ν A_μ` (L30386–30390), `ξ⁻¹` times the covariant exterior derivative
  `covariantExtCurl` (`plaquetteCurl_apply`).
* `sitePosition Ω x`: the top `y ∈ Λ_*` whose cell contains the bare site `x` (its block at the
  level of its layer, L3946–3953); `bondPosition Ω b = y_b`, the top of the initial site
  (L26186–26188); `rowSite Ω c = y_c` (`c₋` if `c₋ ∈ Λ_q`, else `c₊`, L3958–3966) and
  `IsRowOver Ω S c` (`y_c ∈ S`); `plaquettesOver Ω S` (the plaquettes whose base cell is a top of
  `S`, L32975–32977).
* `responseTops 𝔐 Ω t w cs j = Y^j(𝖼)` (L32481–32483), `responseSites Ω w 𝖸 = W = Ω₀ ∩ ⋃ 𝖸`
  (L32457–32459).
* `responseSeminorm Ω U y = 𝗀_y` (L26722–26728), `curlEnergy Ω U S`
  (`η³ ∑_{p ∈ S} ⟨D A(p), D δ(p)⟩`, L32975–32979).
* `localResponseMaps 𝔐 Ω t w 𝖸 P`: the localized maps (L32896–32922) with
  `(Y, Y¹, Y²) = (Y¹(𝖸), Y²(𝖸), Y³(𝖸))`; `localResponseMaps_energy_identity`: reduction of
  eq:response-energy-identity to the margin `N_5(Y) ⊂ Y¹` of its proof (`curlEnergy_comm`,
  `curlEnergy_univ_eq`).

Readings (labelled): (a) the point of a top is its block centre (`levelEmbedN`), and "within sup
distance `j 𝔐 ξ_{n(q)}` from a cube `q`" is the concentric cube `q.widen j` (as the hull `X^⊞`,
`cubeCellHull`); (b) the cells of `Y^j(𝖼)` are the cells `X(κ)`, `X^{(2)}(κ)` of the pieces (the
cells of the walks and trees of prop:local-multiplier-trees, L30700–30716); (c) `W` is the set
of sites of `Ω₀` in cubes of `𝖸` (cube-wise intersection, bare-site convention of `PieceCells`);
(d) `𝒬` is the dimensionless straightened average `rowConstraint` (`ξ_c` times the physical
constraint: "the physical average divides this recursion by `ξ_c`", L26843–26845), `Q = 𝒬'(0)`
row by row (the native `fderiv` at `0` of each row map, so that a row off `Y¹`, where
"`Q, 𝖢, 𝖺` equal zero", L32906–32912, never enters the rows over `Y¹`), `𝖢 = 𝒬 - Q`;
(e) `F'(A)` is the gradient in the bare pairing (`regionActionGradientIn` at the ambient region
`W`, L26736–26739), `F''(0)` the symmetric operator (`pairingOperator`) of the Hessian form of `F`
(`backgroundSystemIn`'s `actionForm` at `W`), `DᵀD` that of the plaquette energy over all
plaquettes (the global `(DA, Dδ)_η`, L33005–33013).

Not here (lgt Divergences YM3-STEP-PROGRAMME [LOCAL-RESPONSE]): that `y_c ∈ Λ_q` (I-3-81), the
local margins (`P(ω) ⊆ 𝖸` ⇒ carrier in `W`, endpoint tops in `Y¹(𝖸)`, L32868–32879, and the
plaquette margin `N_5(Y) ⊂ Y¹` of eq:response-energy-identity, L33012–33015), the averaging-ball
verification (L32923–32946) and the estimates (I-86-50), (I-87-84).
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

/-! ### Covariant differences and the plaquette curl -/

section Difference

variable {X ι n : Type*} [AddCommGroup X] [Fintype n] [DecidableEq n] (e : ι → X)

variable (n) in
/-- **The covariant difference of a bond field** (YM3 L19254–19262):
`∇_ν f(x) = ξ⁻¹ (𝖴_ν(x) f(x + ξ e_ν) - f(x))`, `𝖴_ν(x) = Ad 𝐔(⟨x, x + ξ e_ν⟩)` (`tracelessConj`),
at the component `f = A_κ` of a bond field: the value at `b = ⟨x, κ⟩` reads the translated bond
`⟨x + e_ν, κ⟩` and the connecting bond `⟨x, ν⟩`. -/
noncomputable def covariantDifference (ξ : ℝ) (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (ν : ι)
    (b : LatticeLink X ι) :
    (LatticeLink X ι → tracelessSubmodule n) →ₗ[ℂ] tracelessSubmodule n :=
  ((ξ⁻¹ : ℝ) : ℂ) • (tracelessConj n (U ⟨b.site, ν⟩ : Matrix n n ℂ) ∘ₗ
      LinearMap.proj (φ := fun _ : LatticeLink X ι ↦ tracelessSubmodule n) ⟨b.site + e ν, b.dir⟩ -
    LinearMap.proj (φ := fun _ : LatticeLink X ι ↦ tracelessSubmodule n) b)

variable [LinearOrder ι]

variable (n) in
/-- **The covariant curl of a bond field** `D A(p) = ∇_μ A_ν - ∇_ν A_μ` (YM3 L30386–30390) at
`p = (x; μ, ν)`: `ξ⁻¹ T_p`, `T_p` the covariant exterior derivative `covariantExtCurl` (J9) at the
background `𝐔`, read in the matrices (`plaquetteCurl_apply`). -/
noncomputable def plaquetteCurl (ξ : ℝ) (U : LatticeLink X ι → (Matrix n n ℂ)ˣ)
    (p : LatticePlaquette X ι) :
    (LatticeLink X ι → tracelessSubmodule n) →ₗ[ℂ] Matrix n n ℂ :=
  ((ξ⁻¹ : ℝ) : ℂ) • (LinearMap.proj (φ := fun _ : LatticePlaquette X ι ↦ Matrix n n ℂ) p ∘ₗ
    covariantExtCurl (A := Matrix n n ℂ) e U ∘ₗ
      LinearMap.compLeft (tracelessSubmodule n).subtype (LatticeLink X ι))

/-- **The plaquette curl is `∇_μ A_ν - ∇_ν A_μ`** (YM3 L30388–30390) at `μ = p.dir1`,
`ν = p.dir2`. -/
theorem plaquetteCurl_apply (ξ : ℝ) (U : LatticeLink X ι → (Matrix n n ℂ)ˣ)
    (p : LatticePlaquette X ι) (A : LatticeLink X ι → tracelessSubmodule n) :
    plaquetteCurl n e ξ U p A =
      (covariantDifference n e ξ U p.dir1 ⟨p.site, p.dir2⟩ A : Matrix n n ℂ) -
        covariantDifference n e ξ U p.dir2 ⟨p.site, p.dir1⟩ A := by
  simp only [plaquetteCurl, covariantDifference, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, covariantExtCurl_apply, covariantSquareCurl_apply_smul,
    LinearMap.compLeft_apply, Function.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply,
    Submodule.coe_smul, Submodule.coe_sub, coe_tracelessConj_apply, ConjAct.smulOneHom_units,
    ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, Ring.inverse_unit, Matrix.mul_assoc]
  rw [← smul_sub]
  congr 1
  abel

end Difference

/-! ### Positions -/

section Positions

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]

variable (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))

/-- **The top of a bare site** (YM3 L3946–3953, L26186–26188): the top `y ∈ Λ_*` whose cell
contains `x ∈ Ω₀`, its block at the level `q` of its layer (`Multiscale.layer`; carrier level
`K - q`, YM3's `Λ_q = 𝕋^{(q)} ∩ 𝓛_q`, `levelSites`). -/
noncomputable def sitePosition (x : ↥(Ω 0)) : TopIndex ι L N K Ω :=
  ⟨⟨K - Multiscale.layer K Ω x.1, Nat.lt_succ_of_le (Nat.sub_le K _)⟩,
    towerIndex L N K (K - Multiscale.layer K Ω x.1) x.1,
    mem_image_of_mem _ (mem_filter.2 ⟨x.2,
      (Nat.sub_sub_self (Multiscale.layer_le K Ω x.1)).symm⟩)⟩

/-- **The top of a bare bond** `y_b` (YM3 L26186–26188): "a bare bond lies over the unique
`y ∈ Λ_*` whose cell contains its initial site". -/
noncomputable def bondPosition (b : ↥(innerBonds (Pi.single · 1) (Ω 0))) : TopIndex ι L N K Ω :=
  sitePosition Ω (innerBondStart (Pi.single · 1) b)

open Classical in
/-- **The position of a row** `y_c` (YM3 L3958–3966): `c₋` if `c₋ ∈ Λ_q`, otherwise `c₊`, a site
of the torus of the row (`y_c ∈ Λ_q` is I-3-81). -/
noncomputable def rowSite (c : RowIndex (reducedRows L N K Ω)) : ι → ZMod (towerSize L N c.1) :=
  if c.2.1.site ∈ levelSites L N K Ω c.1 then c.2.1.site else c.2.1.target (Pi.single · 1)

/-- **A row lies over a set of tops** `S` when its position `y_c` is a top of `S`. -/
def IsRowOver (S : Set (TopIndex ι L N K Ω)) (c : RowIndex (reducedRows L N K Ω)) : Prop :=
  ∃ h : rowSite Ω c ∈ levelSites L N K Ω c.1, (⟨c.1, rowSite Ω c, h⟩ : TopIndex ι L N K Ω) ∈ S

/-- **Witness of `IsRowOver`**: a row whose initial point is a top of `S`. -/
theorem isRowOver_of_site_mem {S : Set (TopIndex ι L N K Ω)} {c : RowIndex (reducedRows L N K Ω)}
    (h : c.2.1.site ∈ levelSites L N K Ω c.1) (hS : ⟨c.1, c.2.1.site, h⟩ ∈ S) :
    IsRowOver Ω S c := by
  classical
  have hr : rowSite Ω c = c.2.1.site := by simp only [rowSite, h, ite_true]
  have hm : rowSite Ω c ∈ levelSites L N K Ω c.1 := hr ▸ h
  refine ⟨hm, ?_⟩
  have he : (⟨c.1, rowSite Ω c, hm⟩ : TopIndex ι L N K Ω) = ⟨c.1, c.2.1.site, h⟩ :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext hr))
  exact he ▸ hS

open Classical in
/-- **The plaquettes over a set of tops** (YM3 L32975–32977, "group the inner plaquettes by their
base cells"): the plaquettes whose base site is a site of `Ω₀` with top in `S`. -/
noncomputable def plaquettesOver (S : Set (TopIndex ι L N K Ω)) :
    Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :=
  univ.filter fun p ↦ ∃ x : ↥(Ω 0), x.1 = p.site ∧ sitePosition Ω x ∈ S

end Positions

/-! ### The local regions of the decoupling partition -/

section Regions

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K 𝔐 : ℕ} [NeZero L] [NeZero N]

variable (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (t w : ℕ)

open Classical in
/-- **The local region** `W = Ω₀ ∩ ⋃ 𝖸` (YM3 L32457–32459, "with the cube-wise intersection"):
the sites of `Ω₀` in a cube of `𝖸 ⊆ π[𝗐]` (bare side `𝗐 L^K`, `cubeIndex`). -/
noncomputable def responseSites (Yp : Set (ι → ZMod (cubeCount (towerSize L N K) w L K))) :
    Finset (ι → ZMod (towerSize L N K)) :=
  (Ω 0).filter fun x ↦ cubeIndex (w * L ^ K) (cubeCount (towerSize L N K) w L K) x ∈ Yp

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **Witness**: at `𝖸 = π[𝗐]` the local region is `Ω₀`. -/
theorem responseSites_univ : responseSites Ω w Set.univ = Ω 0 := by
  classical
  simp [responseSites]

variable [NeZero (cubeCount (towerSize L N K) w L K)]

variable (𝔐) in
/-- **The tops near a set of partition cubes** `Y^j(𝖼)` (YM3 L32481–32483): the tops within sup
distance `j 𝔐 ξ_{n(q)}` from a cube `q` of a cell `X` with `𝖯(X) ⊆ 𝖼`; the cells `X(κ)`,
`X^{(2)}(κ)` of the pieces, `𝖯(X)` the cubes of `π[𝗐]` meeting the hull `X^⊞`
(`partitionCubes`), the point of a top its block centre (`levelEmbedN`) and the distance read
as the concentric cube `q.widen j` (readings (a), (b)). -/
def responseTops (cs : Set (ι → ZMod (cubeCount (towerSize L N K) w L K))) (j : ℕ) :
    Set (TopIndex ι L N K Ω) :=
  {y | ∃ κ : CubeLabel ι L N K 𝔐, κ.IsPiece Ω t ∧
    ∃ X ∈ ({pieceCell Ω t κ, pieceCell₂ Ω t κ} : Set (Set (LevelBox ι L N K 𝔐))),
      ↑(partitionCubes L N K w K (cubeCellHull X)) ⊆ cs ∧
        ∃ q ∈ X, levelEmbedN L N K y.1 y.2.1 ∈ (q.widen j).sites}

end Regions

/-! ### The seminorms, the energy and the localized maps -/

section Maps

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K 𝔐 : ℕ} [NeZero L] [NeZero N]
  {n : Type*} [Fintype n] [DecidableEq n]

variable (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))

open Classical in
/-- **The covariant-difference seminorm** `𝗀_y(A) = sup_{b, ν} ξ_y² |(∇^𝐔_ν A)(b)|` (YM3
L26722–26728): `b` over `y`, the translated bond `⟨b₋ + e_ν, dir b⟩` and the connecting bond
`⟨b₋, ν⟩` inner bare bonds of `Ω₀`; the bare spacing `ξ = L^{-K}`, `A` extended by zero. -/
noncomputable def responseSeminorm
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ) (y : TopIndex ι L N K Ω) :
    Seminorm ℂ (↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) :=
  ((univ : Finset (↥(innerBonds (Pi.single · 1) (Ω 0)) × ι)).filter fun bν ↦
      bondPosition Ω bν.1 = y ∧
        (⟨bν.1.1.site + Pi.single bν.2 1, bν.1.1.dir⟩ : LatticeLink _ ι) ∈
          innerBonds (Pi.single · 1) (Ω 0) ∧
        (⟨bν.1.1.site, bν.2⟩ : LatticeLink _ ι) ∈ innerBonds (Pi.single · 1) (Ω 0)).sup
    fun bν ↦ (normSeminorm ℂ (tracelessSubmodule n)).comp
      ((((levelSpacing L y.1 ^ 2 : ℝ)) : ℂ) •
        (covariantDifference n (Pi.single · 1) (levelSpacing L K) U bν.2 bν.1.1 ∘ₗ
          innerExtend n (Pi.single · 1) (Ω 0)))

/-- **The plaquette energy** `η³ ∑_{p ∈ S} ⟨D A(p), D δ(p)⟩` (YM3 L32975–32979, L30386–30390)
of bond fields of `Ω₀` extended by zero, `⟨X, Y⟩ = ½ tr XY` (`colourPairing`), `η = L^{-K}`; at
`S = plaquettesOver Ω Y¹` it is the energy `E = ∑_{y ∈ Y¹} E_y`, at all plaquettes the global
`(DA, Dδ)_η`. -/
noncomputable def curlEnergy (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (S : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι)) :
    LinearMap.BilinForm ℂ (↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) :=
  ∑ p ∈ S, ((levelSpacing L K ^ Fintype.card ι : ℝ) : ℂ) • (colourPairing n).compl₁₂
    (plaquetteCurl n (Pi.single · 1) (levelSpacing L K) U p ∘ₗ innerExtend n (Pi.single · 1) (Ω 0))
    (plaquetteCurl n (Pi.single · 1) (levelSpacing L K) U p ∘ₗ innerExtend n (Pi.single · 1) (Ω 0))

/-- **Witness**: the energy over no plaquette vanishes. -/
@[simp]
theorem curlEnergy_empty (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ) :
    curlEnergy (n := n) Ω U ∅ = 0 := by
  rw [curlEnergy, sum_empty]

/-- **The plaquette energy is symmetric** (`⟨X, Y⟩ = ½ tr XY` is). -/
theorem curlEnergy_comm (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (S : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
    (A δ : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) :
    curlEnergy Ω U S A δ = curlEnergy Ω U S δ A := by
  simp only [curlEnergy, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
    colourPairing_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.trace_mul_comm]

/-- **The plaquettes on which `D δ` vanishes do not contribute** to the energy. -/
theorem curlEnergy_univ_eq (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (S : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
    (A δ : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)
    (hD : ∀ p ∉ S, (plaquetteCurl n (Pi.single · 1) (levelSpacing L K) U p ∘ₗ
      innerExtend n (Pi.single · 1) (Ω 0)) δ = 0) :
    curlEnergy Ω U univ A δ = curlEnergy Ω U S A δ := by
  simp only [curlEnergy, LinearMap.sum_apply]
  symm
  refine Finset.sum_subset (Finset.subset_univ S) fun p _ hp ↦ ?_
  simp only [LinearMap.smul_apply, LinearMap.compl₁₂_apply, hD p hp, map_zero, smul_zero]

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- A cutoff equal to `1` on the support of `δ` does not change the pairing with `δ`. -/
theorem weightedPairing_weightMul_left {α : Type*} [Fintype α] (w : α → ℝ) (c : α → ℂ)
    (X δ : α → tracelessSubmodule n) (h : ∀ a, δ a ≠ 0 → c a = 1) :
    weightedPairing w (weightMul n c X) δ = weightedPairing w X δ := by
  simp only [weightedPairing_apply, weightMul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hδ : δ a = 0
  · simp [hδ]
  · rw [h a hδ, one_smul]

variable (t w : ℕ) [NeZero (cubeCount (towerSize L N K) w L K)]

variable (𝔐) in
open Classical in
/-- **The localized response maps** (YM3 L32896–32922) of the decoupling region `𝖸 ⊆ π[𝗐]` at a
pair `P = (𝐔, 𝐉)`, with `η = ξ = L^{-K}` and `(Y, Y¹, Y²) = (Y¹(𝖸), Y²(𝖸), Y³(𝖸))`
(`responseTops`): on rows over `Y¹` the straightened average `𝒬 = Q + 𝖢` (reading (d)) and
`𝖺 = 1`, `Q, 𝖢, 𝖺` zero on the other rows; `F(A) = η⁻¹ ∑_{p ⊂ W} a_p(e^{iηA} 𝐔)`
(`regionActionIn`, `regionActionGradientIn` at the ambient region `W`, `responseSites`); on
bonds over `Y` `𝒱(A) = F'(A) - F'(0) - F''(0) A`, `Δ' A = F''(0) A - Dᵀ D A` and the current
`𝐉`, zero on the other bonds (reading (e)); the seminorm `𝗀_y` on `Y²`, zero elsewhere; the
energy `E` of L32975–32979 over the plaquettes based in `Y¹`; the row weights `ξ_c⁻¹`, the bare
weights `η³`, the bond positions `y_b`, the top spacings `ξ_y`. -/
noncomputable def localResponseMaps (Yp : Set (ι → ZMod (cubeCount (towerSize L N K) w L K)))
    (P : Pair ι n (BareSite ι L N K)) :
    ResponseMaps n ↥(innerBonds (Pi.single · 1) (Ω 0)) (RowIndex (reducedRows L N K Ω))
      (TopIndex ι L N K Ω) where
  bondWeight _ := levelSpacing L K ^ Fintype.card ι
  rowWeight c := (levelSpacing L c.1)⁻¹
  bondTop := bondPosition Ω
  topSpacing y := levelSpacing L y.1
  seminorm y := if y ∈ responseTops 𝔐 Ω t w Yp 3 then responseSeminorm Ω P.1 y else 0
  mean := weightMul n (fun c ↦ if IsRowOver Ω (responseTops 𝔐 Ω t w Yp 2) c then 1 else 0) ∘ₗ
    LinearMap.pi fun c ↦ (fderiv ℂ (fun A ↦ rowConstraint L N K Ω P.1 A c) 0).toLinearMap
  meanRemainder A := weightMul n (fun c ↦
      if IsRowOver Ω (responseTops 𝔐 Ω t w Yp 2) c then 1 else 0)
    (rowConstraint L N K Ω P.1 A - fun c ↦ fderiv ℂ (fun A ↦ rowConstraint L N K Ω P.1 A c) 0 A)
  actionRemainder A := weightMul n (fun b ↦ if bondPosition Ω b ∈ responseTops 𝔐 Ω t w Yp 1 then
      1 else 0)
    (regionActionGradientIn L N K Ω (responseSites Ω w Yp) P.1 A -
      regionActionGradientIn L N K Ω (responseSites Ω w Yp) P.1 0 -
      pairingOperator (fun _ ↦ levelSpacing L K ^ Fintype.card ι)
        (backgroundSystemIn L N K Ω (responseSites Ω w Yp) P).actionForm A)
  rowCoefficient c := if IsRowOver Ω (responseTops 𝔐 Ω t w Yp 2) c then 1 else 0
  current b := if bondPosition Ω b ∈ responseTops 𝔐 Ω t w Yp 1 then toTraceless n (P.2 b.1) else 0
  energy := curlEnergy Ω P.1 (plaquettesOver Ω (responseTops 𝔐 Ω t w Yp 2))
  actionCorrection := weightMul n (fun b ↦
      if bondPosition Ω b ∈ responseTops 𝔐 Ω t w Yp 1 then 1 else 0) ∘ₗ
    (pairingOperator (fun _ ↦ levelSpacing L K ^ Fintype.card ι)
        (backgroundSystemIn L N K Ω (responseSites Ω w Yp) P).actionForm -
      pairingOperator (fun _ ↦ levelSpacing L K ^ Fintype.card ι) (curlEnergy Ω P.1 univ))
  spacing := levelSpacing L K

variable (𝔐) in
/-- **Reduction of eq:response-energy-identity** (YM3 L33004–33016) at the localized maps to the
margin of its proof, "a plaquette contributes to `(DA, Dδ)_η` only if it has a bond over `Y`. Its
base lies in `N_5(Y) ⊂ Y¹`" (L33012–33015; owed, lgt Divergences YM3-STEP-PROGRAMME
[LOCAL-RESPONSE]), here the hypothesis `hD` (`D δ = 0` at the plaquettes not based in `Y¹`): for
`δ` vanishing off the bonds over `Y` (the source's hypothesis `hδ`),
`(F'(A) - F'(0), δ)_η = E(A, δ) + (Δ'A + 𝒱(A), δ)_η`, with `F'` the gradient at the local region
`W`, `Δ' = F''(0) - DᵀD` and `𝒱(A) = F'(A) - F'(0) - F''(0) A` on the bonds over `Y`. -/
theorem localResponseMaps_energy_identity
    (Yp : Set (ι → ZMod (cubeCount (towerSize L N K) w L K))) (P : Pair ι n (BareSite ι L N K))
    (A δ : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)
    (hδ : ∀ b, δ b ≠ 0 → bondPosition Ω b ∈ responseTops 𝔐 Ω t w Yp 1)
    (hD : ∀ p ∉ plaquettesOver Ω (responseTops 𝔐 Ω t w Yp 2),
      (plaquetteCurl n (Pi.single · 1) (levelSpacing L K) P.1 p ∘ₗ
        innerExtend n (Pi.single · 1) (Ω 0)) δ = 0) :
    weightedPairing (fun _ ↦ levelSpacing L K ^ Fintype.card ι)
        (regionActionGradientIn L N K Ω (responseSites Ω w Yp) P.1 A -
          regionActionGradientIn L N K Ω (responseSites Ω w Yp) P.1 0) δ =
      (localResponseMaps 𝔐 Ω t w Yp P).energy A δ +
        weightedPairing (fun _ ↦ levelSpacing L K ^ Fintype.card ι)
          ((localResponseMaps 𝔐 Ω t w Yp P).actionCorrection A +
            (localResponseMaps 𝔐 Ω t w Yp P).actionRemainder A) δ := by
  classical
  have hw : ∀ b : ↥(innerBonds (Pi.single · 1) (Ω 0)),
      levelSpacing L K ^ Fintype.card ι ≠ 0 :=
    fun _ ↦ pow_ne_zero _ (levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) K).ne'
  have hsum : (localResponseMaps 𝔐 Ω t w Yp P).actionCorrection A +
      (localResponseMaps 𝔐 Ω t w Yp P).actionRemainder A =
      weightMul n (fun b ↦ if bondPosition Ω b ∈ responseTops 𝔐 Ω t w Yp 1 then 1 else 0)
        (regionActionGradientIn L N K Ω (responseSites Ω w Yp) P.1 A -
          regionActionGradientIn L N K Ω (responseSites Ω w Yp) P.1 0 -
          pairingOperator (fun _ ↦ levelSpacing L K ^ Fintype.card ι)
            (curlEnergy Ω P.1 univ) A) := by
    funext b
    simp only [localResponseMaps, LinearMap.comp_apply, Pi.add_apply, weightMul_apply,
      LinearMap.sub_apply, Pi.sub_apply]
    rw [← smul_add]
    congr 1
    abel
  have hc : ∀ b, δ b ≠ 0 →
      (if bondPosition Ω b ∈ responseTops 𝔐 Ω t w Yp 1 then (1 : ℂ) else 0) = 1 :=
    fun b hb ↦ by simp [hδ b hb]
  have key : weightedPairing (fun _ ↦ levelSpacing L K ^ Fintype.card ι)
      (pairingOperator (fun _ ↦ levelSpacing L K ^ Fintype.card ι) (curlEnergy Ω P.1 univ) A) δ =
      curlEnergy Ω P.1 (plaquettesOver Ω (responseTops 𝔐 Ω t w Yp 2)) A δ := by
    rw [weightedPairing_comm _ (pairingOperator _ _ A) δ,
      weightedPairing_pairingOperator hw (curlEnergy Ω P.1 univ) δ A,
      curlEnergy_comm Ω P.1 univ δ A, curlEnergy_univ_eq Ω P.1 _ A δ hD]
    ring
  rw [hsum, weightedPairing_weightMul_left _ _ _ _ hc,
    LinearMap.map_sub₂ _ _ (pairingOperator _ _ A), key]
  change _ = curlEnergy Ω P.1 (plaquettesOver Ω (responseTops 𝔐 Ω t w Yp 2)) A δ + _
  ring

end Maps

end LatticeGauge.LargeField
