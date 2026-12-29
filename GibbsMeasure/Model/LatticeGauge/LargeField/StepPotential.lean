/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.InteractionPotential
public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalGaussian
public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalizedHessian
public import GibbsMeasure.Model.LatticeGauge.LargeField.AnalyticCore
public import GibbsMeasure.Model.LatticeGauge.LargeField.SchwarzExponent

/-!
# The interaction potentials of a step of the tower

The potentials of YM3_main.tex (upstream `5d883a6`), II-41-36/37/40/41 (L39041–39088), at the step
`k → k + 1` of the tower of depth `K`, with the rs113 §9 Lane C inputs `(D, N, K, k, t, Y, P, B)`,
read off the block-field operations of `InteractionPotential` and `PivotChart`:

* `bareField n L k P`: the configuration `𝐔 = e^{i η_{k+1} A′} U` of the pair of a triple
  `P = (U, A′, 𝐉)` (II-16-9, L37126–37129; L38770–38772), the first component of YM3-D's
  `triplePair` at the bare spacing `η_{k+1} = L^{-(k+1)}` (`levelSpacing`).
* `levelBlockField n L N K k P`: the level-`k` block field `V = 𝓜^k 𝐔` (L38770–38772), the complex
  iterate `complexLevelAverage` of `𝐔`; `stepBlockField` its reading on the fine torus of the step
  (`stepField`). Witness: both are `1` at the vacuum triple (`levelBlockField_vacuum`).
* `coordinateField D N K k b Y`: the nonpivot field `B(b) = ∑_a B(b, a) t_a` of the scalar
  coordinates `NonpivotCoord κ D N K k Y`, `t_a` a real colour basis `b` embedded complex-linearly
  (`colourVector`), zero off `𝔛°⟨Y⟩` (rs113 §5.1, §9.1).
* `coarseLinkCubes`: `□(c)`, the level-`k` cubes containing the end points of a coarse bond
  (L39027–39029), equal to `□(b₀(c))` (`coarseLinkCubes_eq_linkCubes`, L39028–39029, for odd
  `L`, `L ∣ M`, `k < K`); `coarseSitesOf Y`: `□^{(k+1)}`, the coarse sites of `Y` when `Y` is
  one cube, and `∅` otherwise (`Ψ^G` is "zero on other domains", L39049–39056;
  `coarseSitesOf_eq_empty`). The bonds with `□(b) = Y` are inner to `Y`
  (`mem_nonpivotInnerLinks_of_linkCubes_eq`), so `coordinateField` reads them.
* `jacobianPotential`, `gaugePotential` (II-41-37, II-41-36; L39059–39069): `𝕍^J` and `𝕍^G` with
  `Γ = {c : □(c) = Y}`, `𝔛 = {b nonpivot : □(b) = Y}`, `S = □^{(k+1)}`; `gaugePotential_eq` is the
  printed `-t 𝓡₃ Ψ^G(Y; P, ·)(B)` in the scalar coordinates.
* `firstStepAction`, `firstStepActionPotential` (II-41-40/41 at `k = 0`; L39080–39088):
  `Ψ^A(Y; P, B) = ∑_{p : X(p) = Y} [a_p(e^{iB′} 𝐔) - a_p(𝐔)]`, `B′` the `pivotCompletion` of `gB`,
  `a_p` the carrier's `weightedWilsonActionC` at `τ = ½ tr` (coordinator ruling R2-8). On
  `SL(2, ℂ)` it is the printed `a_p(W) = 1 - ½ tr ∂W(p)` (L39071,
  `weightedWilsonActionC_halfTrace_eq`). Witness: `firstStepAction_zero`. At two colours it is
  the energy `matrixWilsonEnergyC` of YM3-D's `tentAction`
  (`weightedWilsonActionC_halfTrace_eq_sum_matrixWilsonEnergyC`).

* `IsPairFunction ι n 𝒰 η E`, `pairDescent 𝒰 η E` (II-16-13, L37270–37272): a function of the pair
  on a set of triples, and its descent to the pairs (value at a chosen representative);
  `pairDescent_triplePair`: it reads the function at every triple of `𝒰`; witness
  `isPairFunction_comp`.

The action potential at `k ≥ 1` (II-41-39, L39072–39080) reads the shift `𝔥_Y` of Lane B; it is
owed, not defined here. Off the source domain (`k < K`, the domains of the averages, logarithms and
of the pivot chart) the definitions are total.
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator
open NormedSpace

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-! ### The block field of a triple -/

section BlockField

omit [Fintype ι] [LinearOrder ι] in
variable (n) in
/-- **The bare configuration** `𝐔 = e^{i η_{k+1} A′} U` of a triple `P = (U, A′, 𝐉)` at the step
`k → k + 1` (L38770–38772): the configuration of the pair of the triple (`triplePair`, II-16-9,
L37126–37129) at the bare spacing `η_{k+1} = L^{-(k+1)}` (`levelSpacing`). -/
noncomputable def bareField {X : Type*} [AddCommGroup X] (L k : ℕ) (P : Triple ι n X) :
    LatticeLink X ι → (Matrix n n ℂ)ˣ :=
  (triplePair (levelSpacing L (k + 1)) P).1

omit [Fintype ι] [LinearOrder ι] in
/-- At the vacuum triple `(1, 0, 0)` the bare configuration is `1` (`triplePair_one_zero_zero`). -/
@[simp]
theorem bareField_vacuum {X : Type*} [AddCommGroup X] (L k : ℕ) :
    bareField n L k ((1, 0, 0) : Triple ι n X) = 1 := by
  rw [bareField, triplePair_one_zero_zero]

variable (n) in
/-- **The level-`k` block field** `V = 𝓜^k 𝐔` of a triple (L38770–38772): the `k`-fold complex
iterate `complexLevelAverage` of the bare configuration, from the bare torus `towerSize L N K`
(read through `castLink` on `towerSize L N (K - k + k)`) to the level-`k` torus. -/
noncomputable def levelBlockField (L N K k : ℕ) (P : Triple ι n (BareSite ι L N K)) :
    LatticeLink (ι → ZMod (towerSize L N (K - k))) ι → (Matrix n n ℂ)ˣ :=
  complexLevelAverage L N (K - k) k fun l ↦ bareField n L k P (castLink _ _ l)

variable (n) in
/-- **The block field read on the fine torus of the step** `k → k + 1` (`stepField`). -/
noncomputable def stepBlockField (L N K k : ℕ) (P : Triple ι n (BareSite ι L N K)) :
    LatticeLink (ι → ZMod (L * towerSize L N (K - (k + 1)))) ι → (Matrix n n ℂ)ˣ :=
  stepField L N K k (levelBlockField n L N K k P)

/-- **Witness**: the block field of the vacuum triple is `1` (`complexLevelAverage_one`). -/
theorem levelBlockField_vacuum (L N K k : ℕ) :
    levelBlockField n L N K k ((1, 0, 0) : Triple ι n (BareSite ι L N K)) = 1 := by
  have h : (fun l ↦ bareField n L k ((1, 0, 0) : Triple ι n (BareSite ι L N K))
      (castLink _ _ l)) =
      (1 : LatticeLink (ι → ZMod (towerSize L N (K - k + k))) ι → (Matrix n n ℂ)ˣ) := by
    funext l
    simp
  rw [levelBlockField, h, complexLevelAverage_one]

end BlockField

/-! ### The scalar coordinates and the cube regions -/

section Coordinates

variable [Fintype κ]

/-- **The nonpivot field of the scalar coordinates** (rs113 §5.1, §9.1): `B(b) = ∑_a B(b, a) t_a`
on the inner nonpivot bonds `𝔛°⟨Y⟩` (read through `castLink`), `t_a` the real colour basis `b`
embedded complex-linearly (`colourVector`), and `0` on the other nonpivot bonds of the step. -/
noncomputable def coordinateField (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (Y : Region ι D.L N K D.M k) :
    (NonpivotCoord κ D N K k Y → ℂ) →L[ℂ] NonpivotField ι n D.L (towerSize D.L N (K - (k + 1))) :=
  ContinuousLinearMap.pi fun l ↦
    if h : castLink _ _ l.1 ∈ nonpivotInnerLinks D.L N K D.M k Y then
      ∑ a, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : NonpivotCoord κ D N K k Y ↦ ℂ)
        (⟨_, h⟩, a)).smulRight (colourVector b a)
    else 0

variable {L N K M k : ℕ} [NeZero L] [NeZero N]

variable (L N K M k) in
/-- **The cubes of a coarse bond** `□(c)` (L39027–39029): the level-`k` cubes containing the end
points `c₋`, `c₊` of a level-`(k + 1)` bond, at their block centres (`torusBlockCenter`, read
through `castSite`); `□(c) = □(b₀(c))` is `coarseLinkCubes_eq_linkCubes`. -/
noncomputable def coarseLinkCubes (c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι) :
    Region ι L N K M k :=
  {levelCube L N K M k (castSite ι _ _ (torusBlockCenter L _ c.site)),
    levelCube L N K M k (castSite ι _ _ (torusBlockCenter L _ (c.site + Pi.single c.dir 1)))}

variable (L N K M k) in
/-- **The coarse sites of a single cube** `□^{(k+1)}` (L39049–39056): the level-`(k + 1)` sites
whose block centre lies in the cube, when `Y = {□}` is one level-`k` cube; `∅` for every other
region (`Ψ^G` is set to zero on other domains). -/
noncomputable def coarseSitesOf (Y : Region ι L N K M k) :
    Finset (ι → ZMod (towerSize L N (K - (k + 1)))) :=
  univ.filter fun y ↦ {levelCube L N K M k (castSite ι _ _ (torusBlockCenter L _ y))} = Y

/-- **Witness**: a region that is not a single cube has no coarse sites. -/
theorem coarseSitesOf_eq_empty {Y : Region ι L N K M k} (hY : ∀ q, Y ≠ {q}) :
    coarseSitesOf L N K M k Y = ∅ :=
  filter_false_of_mem fun _ _ h ↦ hY _ h.symm

/-- **`□(c) = □(b₀(c))`** (L39028–39029) for odd `L`, `L ∣ M` (`M = L^{m′}`, `m′ ≥ 1`) and
`k < K`: the pivot starts in the block of `c₋` and ends in the block of `c₊`
(`torusBlockIndex_pivotLink_site`, `torusBlockIndex_pivotLink_end`), and a level-`k` cube is a
union of blocks (`levelCube_castSite_eq_of_torusBlockIndex_eq`). -/
theorem coarseLinkCubes_eq_linkCubes (hL : Odd L) (hLM : L ∣ M) (hk : k < K)
    (c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι) :
    coarseLinkCubes L N K M k c = linkCubes L N K M k (levelPivotLink L N K k c) := by
  have e1 := levelCube_castSite_eq_of_torusBlockIndex_eq (N := N) (k := k) hLM hk
    ((torusBlockIndex_torusBlockCenter c.site).trans (torusBlockIndex_pivotLink_site hL c).1.symm)
  have e2 := levelCube_castSite_eq_of_torusBlockIndex_eq (N := N) (k := k) hLM hk
    ((torusBlockIndex_torusBlockCenter (c.site + Pi.single c.dir 1)).trans
      (torusBlockIndex_pivotLink_end hL c).1.symm)
  simp only [coarseLinkCubes, e1, e2, linkCubes, levelPivotLink_eq_castLink, castLink,
    castSite_add_single hk, pivotLink_dir]

end Coordinates

/-! ### The Jacobian and gauge potentials -/

section Potentials

variable [Fintype κ]

/-- **The Jacobian potential** `𝕍^J(Y; P, B)` (II-41-37, L39059–39066) at the step `k → k + 1` of
the tower: `jacobianPotentialOn` at the step block field of `P`, the coarse bonds with `□(c) = Y`,
the nonpivot bonds with `□(b) = Y` and the coordinate field of `B`. -/
noncomputable def jacobianPotential (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ)
    [NeZero N] (t : ℝ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (B : NonpivotCoord κ D N K k Y → ℂ) : ℂ :=
  jacobianPotentialOn D.L (towerSize D.L N (K - (k + 1))) (stepBlockField n D.L N K k P) t
    (univ.filter fun c ↦ coarseLinkCubes D.L N K D.M k c = Y)
    (univ.filter fun l ↦ linkCubes D.L N K D.M k (castLink _ _ l.1) = Y)
    (coordinateField D N K k b Y B)

/-- **The gauge potential** `𝕍^G(Y; P, B)` (II-41-36, L39067–39069) at the step `k → k + 1` of the
tower: `gaugePotentialOn` at the step block field of `P`, the coarse sites `□^{(k+1)}` of `Y` and
the coordinate field of `B`. -/
noncomputable def gaugePotential (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]
    (t : ℝ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K)) (B : NonpivotCoord κ D N K k Y → ℂ) : ℂ :=
  gaugePotentialOn D.L (towerSize D.L N (K - (k + 1))) (stepBlockField n D.L N K k P) t
    (coarseSitesOf D.L N K D.M k Y) (coordinateField D N K k b Y B)

/-- **The printed form of `𝕍^G`** (II-41-36): `-t 𝓡₃ Ψ^G(Y; P, ·)(B)`, the Taylor remainder taken
in the scalar coordinates `B`. -/
theorem gaugePotential_eq (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]
    (t : ℝ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K)) (B : NonpivotCoord κ D N K k Y → ℂ) :
    gaugePotential D N K k t b Y P B = -(t : ℂ) * taylorRemainderThree (fun B' ↦
      gaugeActionOn D.L (towerSize D.L N (K - (k + 1))) (stepBlockField n D.L N K k P) t
        (coarseSitesOf D.L N K D.M k Y) (coordinateField D N K k b Y B')) B := by
  rw [gaugePotential, gaugePotentialOn, taylorRemainderThree_comp_apply]

end Potentials

/-! ### The action potential of the first step -/

section Action

/-- The image `g • 1` of a unit acting on its algebra is the unit itself. -/
theorem smulOneHom_toHomUnits_comp {X A : Type*} [Monoid A] (W : X → Aˣ) :
    (MonoidHom.smulOneHom : Aˣ →* A).toHomUnits ∘ W = W :=
  funext fun l ↦ Units.ext (by simp [Units.smul_def])

/-- On `SL(2, ℂ)` the inverse has the trace of the matrix (its inverse is the adjugate). -/
theorem trace_inv_eq_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℂ} (h : M.det = 1) :
    M⁻¹.trace = M.trace := by
  rw [Matrix.inv_def, h, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two, Matrix.trace_fin_two,
    Matrix.trace_fin_two]
  simp [add_comm]

/-- **The carrier's `a_p` is the printed `1 - ½ tr ∂W(p)` on `SL(2, ℂ)`** (L39071; coordinator
ruling R2-8): at `τ = ½ tr` on `2 × 2` matrices, if every plaquette holonomy of `e^{iZ} W` has
determinant one, `weightedWilsonActionC` is `∑_p w(p) (1 - ½ tr ∂(e^{iZ} W)(p))`. -/
theorem weightedWilsonActionC_halfTrace_eq {X : Type*} [AddCommGroup X] [Fintype X] (e : ι → X)
    (w : LatticePlaquette X ι → ℂ) (W : LatticeLink X ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (Z : LatticeLink X ι → Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : ∀ p, ((plaquetteHolonomy e (expField Z * W) p : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
      Matrix (Fin 2) (Fin 2) ℂ).det = 1) :
    weightedWilsonActionC e ((1 / 2 : ℂ) • traceCLM (Fin 2)) w W Z =
      ∑ p, w p * (1 - (1 / 2 : ℂ) * ((plaquetteHolonomy e (expField Z * W) p :
        (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ).trace) := by
  rw [weightedWilsonActionC, smulOneHom_toHomUnits_comp]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.coe_units_inv]
  simp only [FunLike.coe_smul, Pi.smul_apply, traceCLM_apply, smul_eq_mul,
    Matrix.trace_one, Fintype.card_fin, trace_inv_eq_of_det_eq_one (hdet p)]
  push_cast
  ring

/-- **The two carrier plaquette energies agree at two colours** (`a_p`, L39071, L2920): the
holomorphic Wilson action `weightedWilsonActionC` at `τ = ½ tr` (`Ψ^A`, coordinator ruling R2-8)
is `∑_p w(p) matrixWilsonEnergyC (∂(e^{iZ} W)(p))`, the energy of YM3-D's tent counterterm `𝔄^t`
(`tentAction`); both are `1 - (tr ∂ + tr ∂⁻¹)/4` on `2 × 2` matrices. -/
theorem weightedWilsonActionC_halfTrace_eq_sum_matrixWilsonEnergyC {X : Type*} [AddCommGroup X]
    [Fintype X] (e : ι → X) (w : LatticePlaquette X ι → ℂ)
    (W : LatticeLink X ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (Z : LatticeLink X ι → Matrix (Fin 2) (Fin 2) ℂ) :
    weightedWilsonActionC e ((1 / 2 : ℂ) • traceCLM (Fin 2)) w W Z =
      ∑ p, w p * matrixWilsonEnergyC (plaquetteHolonomy e (expField Z * W) p) := by
  rw [weightedWilsonActionC, smulOneHom_toHomUnits_comp]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [matrixWilsonEnergyC, FunLike.coe_smul, Pi.smul_apply, traceCLM_apply, smul_eq_mul,
    Matrix.trace_one, Fintype.card_fin]
  push_cast
  ring

variable [Fintype κ]

/-- **The action of the first step** `Ψ^A(Y; P, B)` at `k = 0` (II-41-40, L39080–39085):
`∑_{p : X(p) = Y} [a_p(e^{iB′} 𝐔) - a_p(𝐔)]`, `B′ = gB` on the nonpivot bonds and `β_c(P, gB)` at
the pivots (`pivotCompletion`, read on the bare torus through `castLink`), with
`a_p(W) = τ 1 - (τ W(∂p) + τ W(∂p)⁻¹)/2`, `τ = ½ tr`, the carrier's `weightedWilsonActionC`
(coordinator ruling R2-8; `weightedWilsonActionC_halfTrace_eq` on `SL(2, ℂ)`). -/
noncomputable def firstStepAction (D : ConstructionData ι n) [NeZero D.L] (N K : ℕ) [NeZero N]
    (t : ℝ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (Y : Region ι D.L N K D.M 0)
    (P : Triple ι n (BareSite ι D.L N K)) (B : NonpivotCoord κ D N K 0 Y → ℂ) : ℂ :=
  weightedWilsonActionC (Pi.single · 1) ((1 / 2 : ℂ) • traceCLM n)
      (fun p ↦ if plaquetteCubes D.L N K D.M 0 p = Y then 1 else 0) (bareField n D.L 0 P)
      (fun l ↦ (pivotCompletion D.L _ (stepBlockField n D.L N K 0 P)
        (potentialCoupling t • coordinateField D N K 0 b Y B) (castLink _ _ l) : Matrix n n ℂ)) -
    weightedWilsonActionC (Pi.single · 1) ((1 / 2 : ℂ) • traceCLM n)
      (fun p ↦ if plaquetteCubes D.L N K D.M 0 p = Y then 1 else 0) (bareField n D.L 0 P) 0

/-- **The action potential of the first step** `𝕍^A = -t 𝓡₃ Ψ^A` at `k = 0` (II-41-41, L39088),
the Taylor remainder taken in the scalar coordinates `B`. -/
noncomputable def firstStepActionPotential (D : ConstructionData ι n) [NeZero D.L] (N K : ℕ)
    [NeZero N] (t : ℝ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (Y : Region ι D.L N K D.M 0) (P : Triple ι n (BareSite ι D.L N K))
    (B : NonpivotCoord κ D N K 0 Y → ℂ) : ℂ :=
  -(t : ℂ) * taylorRemainderThree (firstStepAction D N K t b Y P) B

/-- **Witness**: `Ψ^A(Y; P, 0) = 0`. -/
theorem firstStepAction_zero (D : ConstructionData ι n) [NeZero D.L] (N K : ℕ) [NeZero N]
    (t : ℝ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (Y : Region ι D.L N K D.M 0)
    (P : Triple ι n (BareSite ι D.L N K)) : firstStepAction D N K t b Y P 0 = 0 := by
  have h : (fun l ↦ (pivotCompletion D.L _ (stepBlockField n D.L N K 0 P)
      (potentialCoupling t • coordinateField D N K 0 b Y 0) (castLink _ _ l) : Matrix n n ℂ)) =
      (0 : LatticeLink (BareSite ι D.L N K) ι → Matrix n n ℂ) := by
    funext l
    simp [pivotCompletion_zero]
  rw [firstStepAction, h, sub_self]

end Action

/-! ### The pair descent -/

section PairDescent

variable {X : Type*} [AddCommGroup X]

omit [Fintype ι] [LinearOrder ι] in
variable (ι n) in
/-- **A function of the pair** (II-16-13, L37270–37272) on a set `𝒰` of triples at the spacing
`η`: `E P = E P'` whenever two triples of `𝒰` represent the same pair, `𝐩(P) = 𝐩(P')`
(`triplePair η`). -/
def IsPairFunction (𝒰 : Set (Triple ι n X)) (η : ℝ) (E : Triple ι n X → ℂ) : Prop :=
  ∀ P ∈ 𝒰, ∀ P' ∈ 𝒰, triplePair η P = triplePair η P' → E P = E P'

omit [Fintype ι] [LinearOrder ι] in
/-- **Witness**: a function of the pairs read on triples is a function of the pair. -/
theorem isPairFunction_comp (𝒰 : Set (Triple ι n X)) (η : ℝ) (F : Pair ι n X → ℂ) :
    IsPairFunction ι n 𝒰 η (F ∘ triplePair η) :=
  fun _ _ _ _ h ↦ congrArg F h

omit [Fintype ι] [LinearOrder ι] in
open Classical in
/-- **The pair descent** of a function on a set `𝒰` of triples (II-16-13): at a pair represented
by a triple of `𝒰` (`triplePair η`), the value at a chosen representative; `0` at the other pairs
(off the source domain). For a function of the pair it reads the function at every triple of `𝒰`
(`pairDescent_triplePair`): the pointed terms take pairs, the potentials triples. -/
noncomputable def pairDescent (𝒰 : Set (Triple ι n X)) (η : ℝ) (E : Triple ι n X → ℂ)
    (Q : Pair ι n X) : ℂ :=
  if h : ∃ P ∈ 𝒰, triplePair η P = Q then E h.choose else 0

omit [Fintype ι] [LinearOrder ι] in
/-- **The descent of a function of the pair reads the function** on `𝒰` (II-16-13). -/
theorem pairDescent_triplePair {𝒰 : Set (Triple ι n X)} {η : ℝ} {E : Triple ι n X → ℂ}
    (hE : IsPairFunction ι n 𝒰 η E) {P : Triple ι n X} (hP : P ∈ 𝒰) :
    pairDescent 𝒰 η E (triplePair η P) = E P := by
  have h : ∃ P' ∈ 𝒰, triplePair η P' = triplePair η P := ⟨P, hP, rfl⟩
  rw [pairDescent, dite_eq_left_of_eq_true (eq_true h)]
  exact hE _ h.choose_spec.1 _ hP h.choose_spec.2

end PairDescent

end LatticeGauge.LargeField
