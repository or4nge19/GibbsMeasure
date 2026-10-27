/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.InductiveClass
public import GibbsMeasure.Model.LatticeGauge.SpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Tower
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TracelessPart

/-!
# The small-field renormalization step: the statement of CMP 109 Theorem 3

T. Bałaban, *Renormalization group approach to lattice gauge field theories I*, CMP 109 (1987),
(0.17)–(0.20), (1.1)–(1.22), (2.1)–(2.9) and Theorem 3, for the gauge group `G = SU(n)` on the tower
of tori `(ℤ/L^K N)^ι → ⋯ → (ℤ/N)^ι` of `BackgroundField/Tower.lean` (`towerSize`): level `m` is
the torus `(ℤ/L^m N)^ι`, the finest level `K` is Bałaban's `T_ε`, and the effective action after
`k` steps lives on level `K - k`.

**Objects.**
* `LevelField`: `SU(n)`-valued fields on a level; `levelAverage`: the `k`-fold block average `M^k`
  (0.4) from level `m + k` to level `m`, by the carrier's `torusSpecialUnitaryBlockAverageMap`;
  `levelWilsonAction`: the Wilson action (0.2) with the normalised trace
  (`normalizedWilsonEnergy`);
  `levelSmallFieldSet`: the small-field set (1.2) `U_k(ε₀)` at spacing `η = L^{-p}`, with the
  current of the traceless projection (`Matrix.tracelessPartCLM`). The action is `n⁻¹` times the
  plaquette action `∑_p Re Tr (1 - U(∂p))` (`levelWilsonAction_eq`); both are gauge invariant
  (`levelWilsonAction_gaugeTransform`, `gaugeTransform_mem_levelSmallFieldSet_iff`).
* `IsMinimalConfiguration`: (1.1), `U` minimises the action among the regular fields of the fibre
  of `V` (Bałaban's `U_k(V)`, a configuration in the unique regular critical orbit).
* The step (0.19)/(2.1) from level `m + 1` to level `m`: the averaged contour variables
  `U(y, x)` (0.11) (`levelContourVariable`, the carrier's `specialUnitaryContourBarycenter`), the
  density `exp A_k · ∏_x χ(|U(y,x) - 1| < ε₀) e^{-g⁻²(1 - Re tr U(y,x))} · χ_k`
  (`smallFieldStepDensity`), and the new action `A_{k+1} = log (d(T ρ)/dν^{coarse})`
  (`smallFieldStep`, the carrier's `blockTransformAction`; the normalisation `N_k` is the
  additive constant `c` of the theorem). The window `χ_k` (2.9) (`smallFieldWindow`) restricts
  `|(1/i) log (V(b) V^{(k)}(b)⁻¹)| < ε₁` on the links `b ≠ b₀(c)` (`constrainedLink`), around the
  critical configurations `V^{(k)}(W) = M^k(U_{k+1}(W))` in the axial gauge (2.2)–(2.3)
  (`IsStepCritical`: every averaged contour variable of `V^{(k)}(W)` is `1`).
* `IsSmallFieldSequence`: the actions `A_k` of (0.17)–(0.19), given the couplings and the
  critical configurations. **Proved**: they exist and are unique
  (`smallFieldSequence`, `isSmallFieldSequence_smallFieldSequence`,
  `IsSmallFieldSequence.eq`).

**The statement** (`SmallFieldStepTheorem`). There are `κ₀`, `M(κ)`, `ε₀, ε₁, α₀, α₁` (functions of
`M`) and `γ, E₀` (functions of `κ` and `M`) such that for `κ ≥ κ₀`, `M ≥ M(κ)`, every tower and
couplings `0 < g_k ≤ γ` (`k ≤ K`), every choice of critical configurations and the actions
`A_k` of (0.17)–(0.19): there are data `D` in the inductive class (`inductiveClass`, CMP 109
(1.6)–(1.22), on the finest torus with cubes of side `M L^j`) with couplings `g_k`, related by
(0.20) `g_k⁻² = g_{k+1}⁻² + β_{k+1}(g_k)`, such that at almost every coarse field `V` on level
`K - k`, `A_k(V) = A_k^D(U_k(V)) + c_k` for every minimal configuration `U_k(V)` (1.1)–(1.3), and
the right side is real. The groups are `G^c = SL(n, ℂ)` (`specialLinearUnits`), `𝔤^c = 𝔰𝔩(n, ℂ)`
(`tracelessSubmodule`), Haar measure `specialUnitaryHaar` on `SU(n)`; the averaged contour
variables use the barycenter tolerances `r`, `ε` of the carrier.

**What is not Bałaban's statement here.**
* The domains `𝒰_j(X)` of the local terms are a parameter. Bałaban's are the spaces
  `𝒰^c_j(X, α₀, α₁)` of (1.10)–(1.16): the carrier's `regularDomains` (conditions (i)–(iii)) cut
  down by the tower condition (iv), which reads the minimisers `U_n(M′(𝐔))` on the maximal domains
  `Ω_n` of CMP 99 (1985), 75, (1.3)–(1.6) (the minimisers on nested domains are CMP 102b's, not on
  disk) and is owed. With `𝒰 = regularDomains` the statement is
  stronger than Theorem 3 (analyticity and (1.18) on a larger set); it is not claimed.
* The β-functions are data of the class: their definition (1.20)–(1.22) through the vacuum
  polarisation of `E^{(j+1)}` is owed (`InductiveClass.lean`); (0.20) pins `β_{k+1}(g_k)`.
* The Gaussian normalisations `Z^{(j)}` of (1.3)–(1.5) are not separated: the statement uses the
  form (1.6), in which they are part of `E^{(j+1)}` (CMP 109 p. 261).

Theorem 3 itself is proved only by CMP 109 together with CMP 116 (W4.2–W4.7); nothing here assumes
it.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### The groups -/

section Groups

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The complexified Lie algebra `𝔰𝔩(n, ℂ)` of `SU(n)`: the traceless matrices. -/
def tracelessSubmodule : Submodule ℂ (Matrix n n ℂ) :=
  LinearMap.ker (Matrix.traceLinearMap n ℂ ℂ)

/-- The complexification `SL(n, ℂ)` of `SU(n)` in `GL(n, ℂ)`. -/
def specialLinearUnits : Subgroup (Matrix n n ℂ)ˣ :=
  (Matrix.SpecialLinearGroup.toGL (n := n) (R := ℂ)).range

variable {n} in
/-- `𝔰𝔩(n, ℂ)` is closed under the adjoint: `tr x^⋆ = conj (tr x)`. -/
theorem star_mem_tracelessSubmodule {x : Matrix n n ℂ} (hx : x ∈ tracelessSubmodule n) :
    star x ∈ tracelessSubmodule n := by
  simp only [tracelessSubmodule, LinearMap.mem_ker, Matrix.traceLinearMap_apply] at hx ⊢
  rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, hx, star_zero]

variable {n} in
/-- A unit is in `SL(n, ℂ)` iff its determinant is `1`. -/
theorem mem_specialLinearUnits_iff (u : (Matrix n n ℂ)ˣ) :
    u ∈ specialLinearUnits n ↔ (u : Matrix n n ℂ).det = 1 := by
  constructor
  · rintro ⟨A, rfl⟩
    exact A.2
  · intro h
    exact ⟨⟨u, h⟩, Units.ext rfl⟩

/-- `SU(n)` in `U(n)`. -/
noncomputable def specialUnitarySubgroup : Subgroup (unitary (Matrix n n ℂ)) :=
  (Matrix.specialUnitaryGroup.toUnitary (n := n)).range

/-- The Wilson energy `1 - Re tr U` of a plaquette holonomy with the normalised trace `tr 1 = 1`
(CMP 109 (0.2)): `n⁻¹` times the carrier's `wilsonEnergy` of the defining representation
(`normalizedWilsonEnergy_eq`). -/
noncomputable def normalizedWilsonEnergy : unitary (Matrix n n ℂ) → ℝ :=
  fun U ↦ 1 - ((Fintype.card n : ℂ)⁻¹ * (U : Matrix n n ℂ).trace).re

theorem normalizedWilsonEnergy_eq [Nonempty n] (U : unitary (Matrix n n ℂ)) :
    normalizedWilsonEnergy n U = (Fintype.card n : ℝ)⁻¹ *
      wilsonEnergy (ContinuousMonoidHom.id (Matrix.unitaryGroup n ℂ)) U := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : wilsonEnergy (ContinuousMonoidHom.id (Matrix.unitaryGroup n ℂ)) U =
      (Fintype.card n : ℝ) - ((U : Matrix n n ℂ).trace).re := rfl
  have h2 : ((Fintype.card n : ℂ)⁻¹ * (U : Matrix n n ℂ).trace).re =
      (Fintype.card n : ℝ)⁻¹ * ((U : Matrix n n ℂ).trace).re := by
    rw [show (Fintype.card n : ℂ)⁻¹ = (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  rw [h1, normalizedWilsonEnergy, h2]
  field_simp

end Groups

/-! ### Fields on the levels of the tower -/

section Levels

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ}

variable (ι n L N) in
/-- `SU(n)`-valued fields on level `m` of the tower, the torus `(ℤ/L^m N)^ι`. -/
abbrev LevelField (m : ℕ) : Type _ :=
  LatticeLink (ι → ZMod (towerSize L N m)) ι → Matrix.specialUnitaryGroup n ℂ

variable (L N) in
/-- **The `k`-fold block average** `M^k` (CMP 109 (0.4), (1.1)) from level `m + k` to level
`m`. -/
noncomputable def levelAverage (m : ℕ) :
    (k : ℕ) → LevelField ι n L N (m + k) → LevelField ι n L N m
  | 0 => id
  | k + 1 => fun U ↦ levelAverage m k
      (torusSpecialUnitaryBlockAverageMap L (towerSize L N (m + k)) U)

omit [LinearOrder ι] in
@[simp]
theorem levelAverage_zero (m : ℕ) (U : LevelField ι n L N (m + 0)) :
    levelAverage L N m 0 U = U :=
  rfl

omit [LinearOrder ι] in
theorem levelAverage_succ (m k : ℕ) (U : LevelField ι n L N (m + (k + 1))) :
    levelAverage L N m (k + 1) U =
      levelAverage L N m k (torusSpecialUnitaryBlockAverageMap L (towerSize L N (m + k)) U) :=
  rfl

/-- The `SU(n)` field in `U(n)`. -/
noncomputable def toUnitaryLevelField {m : ℕ} (U : LevelField ι n L N m) :
    LatticeLink (ι → ZMod (towerSize L N m)) ι → unitary (Matrix n n ℂ) :=
  fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U l)

variable [NeZero L] [NeZero N]

/-- **The Wilson action** (CMP 109 (0.2), `d = 4`) of a field of a level: the sum over the
plaquettes of `1 - Re tr U(∂p)`, normalised trace. -/
noncomputable def levelWilsonAction {m : ℕ} (U : LevelField ι n L N m) : ℝ :=
  EffectiveActionData.plaquetteAction (normalizedWilsonEnergy n) (toUnitaryLevelField U)

variable (L N) in
/-- **The small-field set** `U_k(ε₀)` (CMP 109 (1.2)) on a level, at spacing `η = L^{-p}`:
`|∂U - 1| < ε₀ η²` and `|J| < ε₀` for the current of the traceless projection. -/
def levelSmallFieldSet (ε₀ : ℝ) (p : ℕ) {m : ℕ} : Set (LevelField ι n L N m) :=
  toUnitaryLevelField ⁻¹'
    smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀ (levelSpacing L p)

/-- **Minimal configurations** (CMP 109 (1.1)): `U` is regular, `M U = V`, and `U` minimises the
action `S` among the regular configurations of the fibre of `V`. -/
def IsMinimalConfiguration {C D : Type*} (S : C → ℝ) (M : C → D) (R : Set C) (V : D) (U : C) :
    Prop :=
  U ∈ R ∧ M U = V ∧ ∀ U' ∈ R, M U' = V → S U ≤ S U'

end Levels

/-! ### The Wilson action and the small-field set of a level -/

section LevelGauge

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- **The Wilson action with the normalised trace** (CMP 109 (0.2)) of a level is `n⁻¹` times the
plaquette action `∑_p Re Tr (1 - U(∂p))`. -/
theorem levelWilsonAction_eq [Nonempty n] {m : ℕ} (U : LevelField ι n L N m) :
    levelWilsonAction U = (Fintype.card n : ℝ)⁻¹ * plaquetteAction (Pi.single · 1)
      (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ) Finset.univ (toUnitaryLevelField U) := by
  rw [levelWilsonAction, EffectiveActionData.plaquetteAction, plaquetteAction, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [normalizedWilsonEnergy_eq]
  congr 1
  have h1 : wilsonEnergy (ContinuousMonoidHom.id (Matrix.unitaryGroup n ℂ))
      (plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p) = (Fintype.card n : ℝ) -
        (((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p : unitary (Matrix n n ℂ)) :
          Matrix n n ℂ).trace).re := rfl
  rw [h1]
  simp [traceCLM, Matrix.trace_sub, Matrix.trace_one]

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- The image in `U(n)` of a gauge transform of a field of a level. -/
theorem toUnitaryLevelField_gaugeTransform {j : ℕ}
    (u : (ι → ZMod (towerSize L N j)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n L N j) :
    toUnitaryLevelField (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Matrix.specialUnitaryGroup.toUnitary ∘ u) (toUnitaryLevelField U) := by
  funext l
  simp [toUnitaryLevelField, gaugeTransform_apply, map_mul, map_inv]

omit [NeZero L] [NeZero N] in
/-- **The small-field set of a level is gauge invariant.** -/
theorem gaugeTransform_mem_levelSmallFieldSet_iff {ε₀ : ℝ} {p j : ℕ}
    (u : (ι → ZMod (towerSize L N j)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n L N j) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ∈
        levelSmallFieldSet L N ε₀ p ↔ U ∈ levelSmallFieldSet L N ε₀ p := by
  simp only [levelSmallFieldSet, Set.mem_preimage, toUnitaryLevelField_gaugeTransform]
  exact gaugeTransform_mem_smallFieldSet_iff Matrix.tracelessPartCLM_unitary_conj _ _

/-- **The Wilson action of a level is gauge invariant.** -/
theorem levelWilsonAction_gaugeTransform {j : ℕ}
    (u : (ι → ZMod (towerSize L N j)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n L N j) :
    levelWilsonAction (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      levelWilsonAction U := by
  simp only [levelWilsonAction, EffectiveActionData.plaquetteAction,
    toUnitaryLevelField_gaugeTransform, plaquetteHolonomy_gaugeTransform]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [normalizedWilsonEnergy, Submonoid.coe_mul, Function.comp_apply]
  rw [Matrix.trace_mul_comm, ← mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel,
    OneMemClass.coe_one, one_mul]

end LevelGauge

/-! ### The small-field step -/

section Step

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

variable (L N) in
/-- **The averaged contour variable** `U(y, x)` (CMP 109 (0.11)) of a field of level `m + 1` at
the site `x`, `y` the centre of the block of `x`: the barycenter of the transports along the
shortest contours from `y` to `x` (the carrier's `specialUnitaryContourBarycenter`, tolerances
`r`, `ε`). -/
noncomputable def levelContourVariable (r ε : ℝ) (m : ℕ) (V : LevelField ι n L N (m + 1))
    (x : ι → ZMod (towerSize L N (m + 1))) : Matrix.specialUnitaryGroup n ℂ :=
  specialUnitaryContourBarycenter (L := L) (N := towerSize L N m) r ε V
    (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x))
    (torusBlockOffset L (towerSize L N m) x)

variable (L N) in
/-- **The density of the small-field step** (CMP 109 (0.19), (2.1)) from level `m + 1`:
`exp A_k(V) ∏_x χ(|V(y, x) - 1| < ε₀) exp (-(1 - Re tr V(y, x)) / g²)` on the window, the product
over the sites `x` which are not block centres. -/
noncomputable def smallFieldStepDensity (r ε g ε₀ : ℝ) (m : ℕ)
    (W : Set (LevelField ι n L N (m + 1))) (A : LevelField ι n L N (m + 1) → EReal)
    (V : LevelField ι n L N (m + 1)) : ℝ≥0∞ :=
  W.indicator (fun V ↦ EReal.exp (A V) * ENNReal.ofReal
    (∏ x ∈ (Finset.univ.image (torusBlockCenter L (towerSize L N m)))ᶜ,
      gaugeFixing (g ^ 2) ε₀ ((levelContourVariable L N r ε m V x :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ))) V

variable (L N) in
/-- **The small-field step** (CMP 109 (0.19), (2.1)): the action `A_{k+1}` on level `m` produced
from the action `A_k` on level `m + 1` with coupling `g` and window `W`: the logarithm of the
density of the renormalization transformation (0.13) of the density of the step with respect to
the product Haar measure (`blockTransformAction`). -/
noncomputable def smallFieldStep (ν : Measure (Matrix.specialUnitaryGroup n ℂ)) (r ε g ε₀ : ℝ)
    (m : ℕ) (W : Set (LevelField ι n L N (m + 1))) (A : LevelField ι n L N (m + 1) → EReal) :
    LevelField ι n L N m → EReal :=
  blockTransformAction ν ν (torusSpecialUnitaryBlockAverageDomain L (towerSize L N m))
    (torusSpecialUnitaryBlockAverageMap L (towerSize L N m))
    (smallFieldStepDensity L N r ε g ε₀ m W A)

variable (L N) in
/-- **The link `b₀(c)`** of level `m + 1` (CMP 109 p. 266) of a link `c` of level `m`: the link of
`c` on the axis of the blocks, from the last site `L c₋ + L - 1` of the block of `c₋` (the centre
moved by `topOffset L = L - ⌊L/2⌋ - 1`) to the first site of the next block. -/
def constrainedLink (m : ℕ) (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι :=
  ⟨torusBlockCenter L (towerSize L N m) c.site +
    Pi.single c.dir ((topOffset L : ℤ) : ZMod (towerSize L N (m + 1))), c.dir⟩

variable (L N) in
/-- **The window** `χ_k` (CMP 109 (2.9)) of the step from level `m + 1`: the fields `V` with
`|(1/i) log (V(b) V^{(k)}(b)⁻¹)| < ε₁` on the links `b ≠ b₀(c)`, `V^{(k)} = crit (M V)` the
critical configuration of the coarse field. -/
def smallFieldWindow (ε₁ : ℝ) (m : ℕ)
    (crit : LevelField ι n L N m → LevelField ι n L N (m + 1)) : Set (LevelField ι n L N (m + 1)) :=
  {V | ∀ b, b ∉ Set.range (constrainedLink L N m) →
    ‖Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary (V b) *
      star (Matrix.specialUnitaryGroup.toUnitary
        (crit (torusSpecialUnitaryBlockAverageMap L (towerSize L N m) V) b)))‖ < ε₁}

variable (L N) in
/-- **The critical configurations** `V^{(k)}(W)` (CMP 109 (2.2)–(2.3)) of the step from level
`m + 1` to level `m`, `k` levels above the finest level `m + 1 + k`: whenever the coarse field
`W` has a minimal configuration `U_{k+1}(W)` (regular at spacing `L^{-(k+1)}`), `crit W` is
`M^k(U_{k+1}(W))` for one of them, in the axial gauge `G = 0`: all its averaged contour
variables are `1`. -/
def IsStepCritical (r ε ε₀ : ℝ) (m k : ℕ)
    (crit : LevelField ι n L N m → LevelField ι n L N (m + 1)) : Prop :=
  ∀ W : LevelField ι n L N m,
    (∃ U, IsMinimalConfiguration levelWilsonAction
      (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
        (levelAverage L N (m + 1) k U))
      (levelSmallFieldSet L N ε₀ (k + 1)) W U) →
    ∃ U, IsMinimalConfiguration levelWilsonAction
      (fun U ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N m)
        (levelAverage L N (m + 1) k U))
      (levelSmallFieldSet L N ε₀ (k + 1)) W U ∧ levelAverage L N (m + 1) k U = crit W ∧
      ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
        levelContourVariable L N r ε m (crit W) x = 1

end Step

/-! ### The sequence of effective actions -/

section Sequence

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

variable (L N) in
/-- **The small-field sequence** (CMP 109 (0.17)–(0.19)) on the tower with finest level `K`: on the
finest level the bare action `A_0 = -g₀⁻² A(U)`; for `m < K` the action on level `m` is the
small-field step of the action on level `m + 1` with coupling `g_k`, `k = K - (m + 1)`, and the
window of `ε₁` around the critical configurations `crit m`. -/
def IsSmallFieldSequence (ν : Measure (Matrix.specialUnitaryGroup n ℂ)) (r ε ε₀ ε₁ : ℝ)
    (g : ℕ → ℝ) (K : ℕ) (crit : (m : ℕ) → LevelField ι n L N m → LevelField ι n L N (m + 1))
    (A : (m : ℕ) → LevelField ι n L N m → EReal) : Prop :=
  (A K = fun U ↦ ((-((g 0 ^ 2)⁻¹ * levelWilsonAction U) : ℝ) : EReal)) ∧
  ∀ m < K, A m = smallFieldStep L N ν r ε (g (K - (m + 1))) ε₀ m
    (smallFieldWindow L N ε₁ m (crit m)) (A (m + 1))

variable (L N) in
/-- **The small-field sequence**, by recursion from the finest level. -/
noncomputable def smallFieldSequence (ν : Measure (Matrix.specialUnitaryGroup n ℂ))
    (r ε ε₀ ε₁ : ℝ) (g : ℕ → ℝ) (K : ℕ)
    (crit : (m : ℕ) → LevelField ι n L N m → LevelField ι n L N (m + 1)) (m : ℕ) :
    LevelField ι n L N m → EReal :=
  if K ≤ m then fun U ↦ ((-((g 0 ^ 2)⁻¹ * levelWilsonAction U) : ℝ) : EReal)
  else smallFieldStep L N ν r ε (g (K - (m + 1))) ε₀ m (smallFieldWindow L N ε₁ m (crit m))
    (smallFieldSequence ν r ε ε₀ ε₁ g K crit (m + 1))
termination_by K - m

/-- **The small-field sequence exists.** -/
theorem isSmallFieldSequence_smallFieldSequence (ν : Measure (Matrix.specialUnitaryGroup n ℂ))
    (r ε ε₀ ε₁ : ℝ) (g : ℕ → ℝ) (K : ℕ)
    (crit : (m : ℕ) → LevelField ι n L N m → LevelField ι n L N (m + 1)) :
    IsSmallFieldSequence L N ν r ε ε₀ ε₁ g K crit
      (smallFieldSequence L N ν r ε ε₀ ε₁ g K crit) := by
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [smallFieldSequence, ite_eq_left le_rfl]
  · rw [smallFieldSequence, ite_eq_right (not_le.2 hm)]

/-- **The small-field sequence is unique**: two sequences with the same couplings and critical
configurations agree on every level up to the finest. -/
theorem IsSmallFieldSequence.eq {ν : Measure (Matrix.specialUnitaryGroup n ℂ)} {r ε ε₀ ε₁ : ℝ}
    {g : ℕ → ℝ} {K : ℕ} {crit : (m : ℕ) → LevelField ι n L N m → LevelField ι n L N (m + 1)}
    {A A' : (m : ℕ) → LevelField ι n L N m → EReal}
    (hA : IsSmallFieldSequence L N ν r ε ε₀ ε₁ g K crit A)
    (hA' : IsSmallFieldSequence L N ν r ε ε₀ ε₁ g K crit A') {m : ℕ} (hm : m ≤ K) :
    A m = A' m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = K - j := ⟨K - m, by omega⟩
  induction j with
  | zero => rw [Nat.sub_zero, hA.1, hA'.1]
  | succ j ih =>
    rcases Nat.lt_or_ge j K with hj | hj
    · have hlt : K - (j + 1) < K := by omega
      have e : K - (j + 1) + 1 = K - j := by omega
      rw [hA.2 _ hlt, hA'.2 _ hlt]
      congr 1
      have := ih (by omega)
      rw [← e] at this
      exact this
    · have e : K - (j + 1) = K - j := by omega
      rw [e]
      exact ih (by omega)

end Sequence

/-! ### The statement of Theorem 3 -/

section Theorem

variable (ι n : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- The normalised Haar measure of `SU(n)`. -/
noncomputable def specialUnitaryHaar : Measure (Matrix.specialUnitaryGroup n ℂ) :=
  Measure.haarMeasure ⊤

variable (L : ℕ)

/-- **Domains of the local terms** for the statement: for the tower over `N` with finest level
`K`, cubes of side `M L^j` and constants `α₀`, `α₁`, a set of pairs for every set of cubes of
every level. -/
abbrev ClassDomains : Type _ :=
  (N K M : ℕ) → ℝ → ℝ → (j : ℕ) → Finset (ι → ZMod (cubeCount (towerSize L N K) M L j)) →
    Set (ConfigPair (ι → ZMod (towerSize L N K)) ι (Matrix n n ℂ))

variable {ι n L}

/-- A field of level `m + (K - m)` as a `U(n)`-valued field of the finest level `K`. -/
noncomputable def toFinest {N K m : ℕ} (hm : m ≤ K) (U : LevelField ι n L N (m + (K - m))) :
    LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ) :=
  toUnitaryLevelField (cast (congrArg (LevelField ι n L N) (Nat.add_sub_cancel' hm)) U)

variable (ι n L) in
/-- **CMP 109 Theorem 3** (the statement; `G = SU(n)`, `d = #ι`, domains `𝒰` of the local terms as a
parameter, see the module documentation). There are `κ₀`, `M(κ)`, `ε₀, ε₁, α₀, α₁` depending on
`M`, and `γ`, `E₀` depending on `κ` and `M`, such that for `κ ≥ κ₀`, `M ≥ M(κ)`, every tower over
`(ℤ/N)^ι` with finest level `K`, couplings `0 < g_k ≤ γ` for `k ≤ K`, critical configurations
(2.2)–(2.3) and the small-field actions `A_k` of (0.17)–(0.19): some data `D` of the inductive
class with the couplings `g_k`, satisfying (0.20), represent every `A_k`, up to an additive
constant, at almost every coarse field `V` through every minimal configuration `U_k(V)`
((0.22), (1.6)), with real values. -/
def SmallFieldStepTheorem [NeZero L] (𝒰 : ClassDomains ι n L) : Prop :=
  ∃ (κ₀ : ℝ) (Mκ : ℝ → ℕ) (ε₀ ε₁ α₀ α₁ : ℕ → ℝ) (γ E₀ : ℝ → ℕ → ℝ) (r ε : ℝ),
    0 < κ₀ ∧ 0 < r ∧ 0 < ε ∧ (∀ M, 0 < ε₀ M ∧ 0 < ε₁ M ∧ 0 < α₀ M ∧ 0 < α₁ M) ∧
    (∀ κ M, 0 < γ κ M) ∧
    ∀ κ ≥ κ₀, ∀ M ≥ Mκ κ, ∀ (N : ℕ) [NeZero N] (K : ℕ) (g : ℕ → ℝ),
      (∀ k ≤ K, 0 < g k ∧ g k ≤ γ κ M) →
      ∀ crit : (m : ℕ) → LevelField ι n L N m → LevelField ι n L N (m + 1),
        (∀ m < K, IsStepCritical L N r ε (ε₀ M) m (K - (m + 1)) (crit m)) →
      ∀ A : (m : ℕ) → LevelField ι n L N m → EReal,
        IsSmallFieldSequence L N (specialUnitaryHaar n) r ε (ε₀ M) (ε₁ M) g K crit A →
      ∃ D ∈ inductiveClass (specialLinearUnits n) (tracelessSubmodule n) (Matrix.tracelessPartCLM n)
          (𝒰 N K M (α₀ M) (α₁ M)) κ (E₀ κ M) (γ κ M) K,
        (∀ k ≤ K, D.coupling k = g k) ∧
        (∀ k < K, (g k ^ 2)⁻¹ = (g (k + 1) ^ 2)⁻¹ + D.beta (k + 1) (g k)) ∧
        ∀ m (hm : m ≤ K), ∃ c : ℝ,
          ∀ᵐ V ∂(Measure.pi fun _ : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
            specialUnitaryHaar n),
            ∀ U : LevelField ι n L N (m + (K - m)),
              IsMinimalConfiguration levelWilsonAction (levelAverage L N m (K - m))
                (levelSmallFieldSet L N (ε₀ M) (K - m)) V U →
              A m V = (((D.action (Matrix.tracelessPartCLM n) (normalizedWilsonEnergy n) (K - m)
                (toFinest hm U)).re + c : ℝ) : EReal) ∧
              (D.action (Matrix.tracelessPartCLM n) (normalizedWilsonEnergy n) (K - m)
                (toFinest hm U)).im = 0

end Theorem

end LatticeGauge
