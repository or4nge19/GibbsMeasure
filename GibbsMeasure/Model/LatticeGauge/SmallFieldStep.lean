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
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryLieAlgebra
public import GibbsMeasure.Model.LatticeGauge.ContourBarycenter.LieMean
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LieMeanUnitary
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LieMeanMeasurable

/-!
# The small-field renormalization step of CMP 109

T. Bałaban, *Renormalization group approach to lattice gauge field theories I*, CMP 109 (1987),
(0.17)–(0.20), (1.1)–(1.22), (2.1)–(2.9) and Theorem 3, for the gauge group `G = SU(n)` on the tower
of tori `(ℤ/L^K N)^ι → ⋯ → (ℤ/N)^ι` of `BackgroundField/Tower.lean` (`towerSize`): level `m` is
the torus `(ℤ/L^m N)^ι`, the finest level `K` is Bałaban's `T_ε`, and the effective action after
`k` steps lives on level `K - k`.

**Objects.**
* `LevelField`: `SU(n)`-valued fields on a level; `levelAverage`: the `k`-fold block average `M^k`
  from level `m + k` to level `m` by given one-step maps, by default the double-contour average
  (0.4), the carrier's `torusSpecialUnitaryBlockAverageMap`;
  `levelWilsonAction`: the Wilson action (0.2) with the normalised trace
  (`normalizedWilsonEnergy`);
  the small-field set (1.2) `U_k(ε₀)` of a level at spacing `η = L^{-p}` is the preimage under
  `toUnitaryLevelField` of the carrier's `smallFieldSet` with the current of the traceless
  projection (`Matrix.tracelessPartCLM`), the regularity class `domainRegularSet` at the full
  domains (`domainRegularSet_univ`). The action is `n⁻¹` times the
  plaquette action `∑_p Re Tr (1 - U(∂p))` (`levelWilsonAction_eq`); both are gauge invariant
  (`levelWilsonAction_gaugeTransform`, `gaugeTransform_mem_preimage_smallFieldSet_iff`).
* `IsMinimalConfiguration`: (1.1), `U` minimises the action among the regular fields of the fibre
  of `V` (Bałaban's `U_k(V)`, a configuration in the unique regular critical orbit).
* The step (0.19)/(2.1) from level `m + 1` to level `m`: the averaged contour variables
  `U(y, x)` (0.11) on the mean (0.10) in `sl(n, ℂ)` (`levelContourVariable`,
  `specialUnitaryContourLieMean`: no tolerance, gauge covariant and Borel on every field,
  `specialUnitaryContourLieMean_gaugeTransform`, `measurable_specialUnitaryContourLieMean`; the
  gauge transformation equal to them off the block centres and `1` at them is
  `LargeField.contourGauge`, the axial gauge (2.3)), the
  density `exp A_k · ∏_x χ(|U(y,x) - 1| < ε₀) e^{-g⁻²(1 - Re tr U(y,x))} · χ_k`
  (`smallFieldStepDensity`), and the new action `A_{k+1} = log (d(T ρ)/dν^{coarse})`
  (`smallFieldStep`, the carrier's `blockTransformAction`; the normalisation `N_k` is the
  additive constant `c` of the theorem). The window `χ_k` (2.9) restricts
  `|(1/i) log (V(b) V^{(k)}(b)⁻¹)| < ε₁` on the links `b ≠ b₀(c)` (`constrainedLink`), around the
  critical configurations `V^{(k)}(W) = M^k(U_{k+1}(W))` in the axial gauge (2.2)–(2.3) (every
  averaged contour variable of `V^{(k)}(W)` is `1`: `LargeField.IsDomainStepCritical` at
  `Ω_j = univ`). The window reads the constructed critical configuration of the whole torus,
  `LargeField.domainStepCritical` at `Ω_j = univ`: it and the sequence of actions
  `IsSmallFieldSequence` (0.17)–(0.19) are in `…LargeField.DomainStep` (`smallFieldWindow`,
  `smallFieldSequence`).

**The statement** is not here. CMP 109 Theorem 3 is stated once, on domain sequences, at
Bałaban's spaces `𝒰^c_j(X, α₀, α₁)` (`LargeField.balabanDomains`) and with the printed constant:
`LargeField.SmallFieldStepOnDomains` (module
`GibbsMeasure.Model.LatticeGauge.LargeField.DomainStepStatement`). This file supplies its
objects: the inductive class is the one of the gauge group `G = SU(n)` (`specialUnitarySubgroup`),
whose `G^c = SL(n, ℂ)` (`specialLinearUnits`: `complexification_specialUnitarySubgroup`) and
`𝔤^c = 𝔰𝔩(n, ℂ)` (`tracelessSubmodule`: `toSubmodule_complexLieAlgebra_specialUnitarySubgroup`),
so that its analyticity and gauge invariance read in `𝔰𝔩(n, ℂ)` and `SL(n, ℂ)`
(`EffectiveActionData.isAnalyticAt_specialUnitarySubgroup_iff`,
`EffectiveActionData.isGaugeInvariantAt_specialUnitarySubgroup_iff`); the Haar probability
`specialUnitaryHaar` of `SU(n)`; the domains `ClassDomains`; the fields `toFinest`.

**What is not Bałaban's statement here.**
* The Gaussian normalisations `Z^{(j)}` of (1.3)–(1.5) are not separated: the class uses the form
  (1.6), in which they are part of `E^{(j+1)}` (CMP 109 p. 261).
* The β-functions are data of the class: their definition (1.20)–(1.22) through the vacuum
  polarisation of `E^{(j+1)}` is owed (`InductiveClass.lean`); (0.20) pins `β_{k+1}(g_k)`.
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
omit [DecidableEq n] in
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

/-- `SU(n)` is closed in `U(n)`. -/
theorem isClosed_specialUnitarySubgroup :
    IsClosed (specialUnitarySubgroup n : Set (unitary (Matrix n n ℂ))) :=
  Matrix.isClosed_range_toUnitary

/-- **`SU(n)^c = SL(n, ℂ)`**: the complexification of `SU(n)` (`Unitary.complexification`) is
`specialLinearUnits` (`Matrix.complexification_range_toUnitary_eq`). -/
theorem complexification_specialUnitarySubgroup :
    Unitary.complexification (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n) =
      specialLinearUnits n :=
  Matrix.complexification_range_toUnitary_eq

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **`𝔰𝔲(n)^c = 𝔰𝔩(n, ℂ)`**: the complexified Lie algebra of `SU(n)`
(`Unitary.complexLieAlgebra`) is `tracelessSubmodule`
(`Matrix.toSubmodule_complexLieAlgebra_range_toUnitary`). -/
theorem toSubmodule_complexLieAlgebra_specialUnitarySubgroup :
    (Unitary.complexLieAlgebra (specialUnitarySubgroup n)
      (isClosed_specialUnitarySubgroup n)).toSubmodule = tracelessSubmodule n :=
  Matrix.toSubmodule_complexLieAlgebra_range_toUnitary

variable {n} in
attribute [local instance 100] LieRing.ofAssociativeRing in
theorem mem_complexLieAlgebra_specialUnitarySubgroup_iff {z : Matrix n n ℂ} :
    z ∈ Unitary.complexLieAlgebra (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n) ↔
      z ∈ tracelessSubmodule n := by
  rw [← toSubmodule_complexLieAlgebra_specialUnitarySubgroup, LieSubalgebra.mem_toSubmodule]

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

/-! ### The class at `SU(n)` -/

section ClassSU

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
  {n' M L : ℕ} [NeZero n'] {D : EffectiveActionData ι (Matrix n n ℂ) n' M L}
  {𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount n' M L j)) →
    Set (ConfigPair (ι → ZMod n') ι (Matrix n n ℂ))} {γ : ℝ} {j : ℕ}

/-- **Analyticity at `SU(n)`** is analyticity in `𝔰𝔩(n, ℂ)`-valued coordinates
(`toSubmodule_complexLieAlgebra_specialUnitarySubgroup`). -/
theorem EffectiveActionData.isAnalyticAt_specialUnitarySubgroup_iff :
    D.IsAnalyticAt (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n) 𝒰 γ j ↔
      ∀ Xc, IsLocalizationDomain _ Xc → ∀ g ∈ Set.Icc (0 : ℝ) γ,
        IsAnalyticOnPairs (tracelessSubmodule n) (D.term j Xc g) (𝒰 j Xc) := by
  rw [EffectiveActionData.IsAnalyticAt, toSubmodule_complexLieAlgebra_specialUnitarySubgroup]

omit [NeZero n'] in
/-- **Gauge invariance at `SU(n)`** is invariance under the `SL(n, ℂ)`-valued gauge
transformations (`complexification_specialUnitarySubgroup`). -/
theorem EffectiveActionData.isGaugeInvariantAt_specialUnitarySubgroup_iff :
    D.IsGaugeInvariantAt (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n) 𝒰 γ j ↔
      ∀ Xc, IsLocalizationDomain _ Xc → ∀ g ∈ Set.Icc (0 : ℝ) γ, ∀ P ∈ 𝒰 j Xc,
        ∀ u : (ι → ZMod n') → (Matrix n n ℂ)ˣ, (∀ x, u x ∈ specialLinearUnits n) →
          D.term j Xc g (pairGaugeTransform (Pi.single · 1) u P) = D.term j Xc g P := by
  rw [EffectiveActionData.IsGaugeInvariantAt, complexification_specialUnitarySubgroup]

end ClassSU

/-! ### Fields on the levels of the tower -/

section Levels

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ}

variable (ι n L N) in
/-- `SU(n)`-valued fields on level `m` of the tower, the torus `(ℤ/L^m N)^ι`. -/
abbrev LevelField (m : ℕ) : Type _ :=
  LatticeLink (ι → ZMod (towerSize L N m)) ι → Matrix.specialUnitaryGroup n ℂ

variable (L N) in
/-- **The `k`-fold block average** `M^k` (CMP 109 (1.1)) from level `m + k` to level `m`, on the
link `c`, by the one-step averaging maps `A j` from level `j + 1` to level `j`. The optional
argument `A` (after the link, so that `levelAverage L N m k U c` is the value on `c`) defaults to
the double-contour average (CMP 109 (0.4), `torusSpecialUnitaryBlockAverageMap`): every statement
that omits it is about that average. -/
noncomputable def levelAverage (m : ℕ) :
    (k : ℕ) → LevelField ι n L N (m + k) → (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) →
      (A : optParam ((j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
        fun j ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N j)) →
      Matrix.specialUnitaryGroup n ℂ
  | 0 => fun U c _ ↦ U c
  | k + 1 => fun U c A ↦ levelAverage m k (A (m + k) U) c A

omit [LinearOrder ι] in
theorem levelAverage_zero (m : ℕ) (U : LevelField ι n L N (m + 0)) :
    levelAverage L N m 0 U = U :=
  rfl

omit [LinearOrder ι] in
/-- The `0`-fold average by any one-step maps is the field, link by link. -/
@[simp]
theorem levelAverage_zero_apply (m : ℕ) (U : LevelField ι n L N (m + 0))
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N j)) :
    levelAverage L N m 0 U c A = U c :=
  rfl

omit [LinearOrder ι] in
/-- One more step of the average by any one-step maps `A`, link by link. -/
theorem levelAverage_succ_apply (m k : ℕ) (U : LevelField ι n L N (m + (k + 1)))
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j ↦ torusSpecialUnitaryBlockAverageMap L (towerSize L N j)) :
    levelAverage L N m (k + 1) U c A = levelAverage L N m k (A (m + k) U) c A :=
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

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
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
theorem gaugeTransform_mem_preimage_smallFieldSet_iff {ε₀ : ℝ} {p j : ℕ}
    (u : (ι → ZMod (towerSize L N j)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n L N j) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ∈
        ((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀ (levelSpacing L p)).preimage
            toUnitaryLevelField) ↔ U ∈ ((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n)
            ε₀ (levelSpacing L p)).preimage toUnitaryLevelField) := by
  simp only [Set.mem_preimage, toUnitaryLevelField_gaugeTransform]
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

/-! ### The averaged contour variable on the mean in `sl(n, ℂ)` -/

section ContourLieMean

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {L N : ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing

omit [Fintype ι] in
/-- **The transports of a special unitary field are special unitary.** -/
theorem coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (x : ι → ZMod (L * N)) (w : List (ι × Bool)) :
    ((pathHolonomy (Pi.single · 1) (toUnitaryField U) x w : unitary (Matrix n n ℂ)) :
      Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ := by
  rw [pathHolonomy_toUnitaryField, Matrix.specialUnitaryGroup.coe_toUnitary]
  exact (pathHolonomy (Pi.single · 1) U x w).2

open Classical in
/-- **The averaged contour variable of a special unitary field on the mean in `sl(n, ℂ)`** (CMP 109
(0.11) on (0.10)): `𝐔(y, y + ∑ q μ e μ)`, the mean `lieExpMean sl(n, ℂ)` of the transports along
the contours of `contourFamily q` from `y` (`contourLieMean`), in `SU(n)` on the whole domain of
the mean (`Matrix.lieExpMean_sl_mem_specialUnitaryGroup`). No chart radius and no contour
tolerance. Off the domain (no barycenter in `sl(n, ℂ)` which is the only one within its radius),
where CMP 109 does not define `𝐔(y, x)`, the axial transport, the fallback of the carrier's
barycenter (`contourBarycenter`); it keeps the gauge covariance on every field
(`specialUnitaryContourLieMean_gaugeTransform`). -/
noncomputable def specialUnitaryContourLieMean
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (y : ι → ZMod (L * N)) (q : ι → ℤ) : Matrix.specialUnitaryGroup n ℂ :=
  if h : (fun Γ : contourFamily q ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ)) ∈
        NormedSpace.lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule then
    ⟨contourLieMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (Pi.single · 1)
        (toUnitaryField U) y q,
      Matrix.lieExpMean_sl_mem_specialUnitaryGroup h fun Γ ↦
        coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup U y Γ⟩
  else pathHolonomy (Pi.single · 1) U y (axialWord (Finset.univ : Finset ι).toList q)

/-- **On the domain of the mean the averaged contour variable is the mean** in `sl(n, ℂ)`. -/
theorem coe_specialUnitaryContourLieMean_of_mem
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    {y : ι → ZMod (L * N)} {q : ι → ℤ}
    (h : (fun Γ : contourFamily q ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ)) ∈
        NormedSpace.lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule) :
    (specialUnitaryContourLieMean U y q : Matrix n n ℂ) =
      contourLieMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (Pi.single · 1)
        (toUnitaryField U) y q := by
  simp only [specialUnitaryContourLieMean, h, ↓reduceDIte]

/-- **Off the domain of the mean the averaged contour variable is the axial transport.** -/
theorem specialUnitaryContourLieMean_of_not_mem
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    {y : ι → ZMod (L * N)} {q : ι → ℤ}
    (h : (fun Γ : contourFamily q ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ)) ∉
        NormedSpace.lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule) :
    specialUnitaryContourLieMean U y q =
      pathHolonomy (Pi.single · 1) U y (axialWord (Finset.univ : Finset ι).toList q) := by
  simp only [specialUnitaryContourLieMean, h, ↓reduceDIte]

/-- **The domain of the mean is gauge invariant** on the contour families
(`contourLieMean_gaugeTransform`, both ways). -/
theorem gaugeTransform_mem_lieExpMeanDomain_iff
    (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (y : ι → ZMod (L * N)) (q : ι → ℤ) :
    (fun Γ : contourFamily q ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)) y Γ :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ)) ∈
        NormedSpace.lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule ↔
      (fun Γ : contourFamily q ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ)) ∈
          NormedSpace.lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule := by
  have key (v : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
      (V : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
      (hV : (fun Γ : contourFamily q ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField V) y Γ :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ)) ∈
          NormedSpace.lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule) :
      (fun Γ : contourFamily q ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v V)) y Γ :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ)) ∈
        NormedSpace.lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule := by
    rw [toUnitaryField_gaugeTransform]
    exact (contourLieMean_gaugeTransform (A := Matrix n n ℂ) (R := ℂ)
      (𝔤 := (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule)
      (fun g Y hY ↦ Matrix.unitary_conj_mem_sl g hY) (Pi.single · 1) _ (toUnitaryField V) y q
        hV).1
  refine ⟨fun h ↦ ?_, key u U⟩
  have h' := key u⁻¹ _ h
  rwa [gaugeTransform_inv_gaugeTransform] at h'

/-- **Gauge covariance of the averaged contour variable on the mean** (CMP 109 (0.6) at (0.11)), on
every field: `𝐔(y, x)(u • U) = u(y) 𝐔(y, x)(U) u(x)⁻¹`, `x = y + ∑ q μ e μ`; on the domain by
`contourLieMean_gaugeTransform`, off it for the axial transport. -/
theorem specialUnitaryContourLieMean_gaugeTransform
    (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (y : ι → ZMod (L * N)) (q : ι → ℤ) :
    specialUnitaryContourLieMean
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) y q =
      u y * specialUnitaryContourLieMean U y q *
        (u (y + ∑ μ, q μ • (Pi.single μ 1 : ι → ZMod (L * N))))⁻¹ := by
  by_cases hD : (fun Γ : contourFamily q ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ)) ∈
        NormedSpace.lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule
  · have hD' := (gaugeTransform_mem_lieExpMeanDomain_iff u U y q).2 hD
    have key := (contourLieMean_gaugeTransform (A := Matrix n n ℂ) (R := ℂ)
      (𝔤 := (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule)
      (fun g Y hY ↦ Matrix.unitary_conj_mem_sl g hY) (Pi.single · 1)
        (Matrix.specialUnitaryGroup.toUnitary ∘ u) (toUnitaryField U) y q hD).2
    refine Subtype.ext ?_
    rw [coe_specialUnitaryContourLieMean_of_mem hD', toUnitaryField_gaugeTransform, key,
      Submonoid.coe_mul, Submonoid.coe_mul, coe_specialUnitaryContourLieMean_of_mem hD]
    rfl
  · have hD' := mt (gaugeTransform_mem_lieExpMeanDomain_iff u U y q).1 hD
    rw [specialUnitaryContourLieMean_of_not_mem hD', specialUnitaryContourLieMean_of_not_mem hD,
      pathHolonomy_gaugeTransform, pathEnd_of_mem_contourFamily (axialWord_mem_contourFamily q)]

/-- **The averaged contour variables of the flat field are `1`**: its contour family is the
constant family `1`, whose mean is `1` (`NormedSpace.lieExpMean_const`). -/
@[simp]
theorem specialUnitaryContourLieMean_one (y : ι → ZMod (L * N)) (q : ι → ℤ) :
    specialUnitaryContourLieMean (1 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.specialUnitaryGroup n ℂ) y q = 1 := by
  have h1 : toUnitaryField (1 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.specialUnitaryGroup n ℂ) = 1 := funext fun _ ↦ map_one _
  have hfam : (fun Γ : contourFamily q ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField
      (1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)) y Γ :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ)) = fun _ ↦ 1 := by
    funext Γ
    rw [h1, pathHolonomy_one, OneMemClass.coe_one]
  have hD := NormedSpace.const_mem_lieExpMeanDomain ℂ (ι := contourFamily q)
    (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (isUnit_one (M := Matrix n n ℂ))
  rw [← hfam] at hD
  refine Subtype.ext ?_
  rw [coe_specialUnitaryContourLieMean_of_mem hD, contourLieMean, hfam,
    NormedSpace.lieExpMean_const ℂ _ isUnit_one, OneMemClass.coe_one]

/-- **The averaged contour variable on the mean is a Borel function of the field**: the contour
family is continuous, the domain of the mean is Borel and the mean is Borel
(`NormedSpace.measurableSet_lieExpMeanDomain`, `NormedSpace.measurable_lieExpMean`). -/
theorem measurable_specialUnitaryContourLieMean (y : ι → ZMod (L * N)) (q : ι → ℤ) :
    Measurable fun U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ ↦
      specialUnitaryContourLieMean U y q := by
  classical
  have : ProperSpace (Matrix n n ℂ) := FiniteDimensional.proper ℂ _
  have h𝔤 : IsClosed ((LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule : Set (Matrix n n ℂ)) :=
    Submodule.closed_of_finiteDimensional _
  set F := fun U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ ↦
    fun Γ : contourFamily q ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) with hF
  have hFm : Measurable F := by
    refine Measurable.of_eval fun Γ ↦ ?_
    simp only [hF, pathHolonomy_toUnitaryField, Matrix.specialUnitaryGroup.coe_toUnitary]
    exact measurable_subtype_coe.comp (measurable_pathHolonomy _ _)
  have hD : MeasurableSet {U | F U ∈
      NormedSpace.lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule} :=
    hFm (NormedSpace.measurableSet_lieExpMeanDomain ℂ h𝔤)
  have hcoe : (fun U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ ↦
      (specialUnitaryContourLieMean U y q : Matrix n n ℂ)) = fun U ↦
      if F U ∈ NormedSpace.lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule then
        NormedSpace.lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (F U)
      else ((pathHolonomy (Pi.single · 1) U y (axialWord (Finset.univ : Finset ι).toList q) :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) := by
    funext U
    split_ifs with h
    · exact coe_specialUnitaryContourLieMean_of_mem h
    · rw [specialUnitaryContourLieMean_of_not_mem h]
  have hm : Measurable fun U : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.specialUnitaryGroup n ℂ ↦ (specialUnitaryContourLieMean U y q : Matrix n n ℂ) := by
    rw [hcoe]
    exact Measurable.ite hD ((NormedSpace.measurable_lieExpMean ℂ h𝔤).comp hFm)
      (measurable_subtype_coe.comp (measurable_pathHolonomy _ _))
  exact hm.subtype_mk


open Filter Topology in
/-- **Near the diagonal the carrier's barycentric variable is the mean in `sl(n, ℂ)`**: for all
small `r` and `ε` and the offsets of a finite set, on every torus, if the transports along the
contours of `contourFamily q` from `y` are within `ε` of each other, the family is in the domain of
the mean and `specialUnitaryContourBarycenter r ε` is `specialUnitaryContourLieMean`: the
barycenter within `r` of a family of determinant `1` is a barycenter in `sl(n, ℂ)`
(`Matrix.eventually_isExpBarycenter_isLieExpBarycenter_sl`), the only one within `r`
(`NormedSpace.eventually_isExpBarycenter_unique`). -/
theorem eventually_specialUnitaryContourBarycenter_eq_lieMean (s : Finset (ι → ℤ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ s, ∀ (N : ℕ)
      (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
      (y : ι → ZMod (L * N)),
      (∀ Γ₁ Γ₂ : contourFamily q, ‖((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ₁ :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
          pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ₂‖ < ε) →
      (fun Γ : contourFamily q ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ)) ∈
          NormedSpace.lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule ∧
      specialUnitaryContourBarycenter r ε U y q = specialUnitaryContourLieMean U y q := by
  refine eventually_eventually_all_finset s fun q _ ↦ ?_
  filter_upwards [NormedSpace.eventually_unitaryExpBarycenter (A := Matrix n n ℂ)
      (ι := contourFamily q),
    Matrix.eventually_isExpBarycenter_isLieExpBarycenter_sl (n := n) (ι := contourFamily q),
    NormedSpace.eventually_isExpBarycenter_unique ℂ (A := Matrix n n ℂ) (ι := contourFamily q)]
    with r hb hsl hun
  filter_upwards [hb] with ε hε N U y hdiam
  set F := fun Γ : contourFamily q ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ :
    unitary (Matrix n n ℂ)) : Matrix n n ℂ) with hF
  obtain ⟨hB, -, -, -⟩ := hε (fun Γ : contourFamily q ↦
    pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ)
    (pathHolonomy (Pi.single · 1) (toUnitaryField U) y
      (axialWord (Finset.univ : Finset ι).toList q)) hdiam
  set B := contourBarycenter r ε (Pi.single · 1) (toUnitaryField U) y q with hBdef
  have hdet (Γ : contourFamily q) : (F Γ).det = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.1
      (coe_pathHolonomy_toUnitaryField_mem_specialUnitaryGroup U y Γ)).2
  have hUu (Γ : contourFamily q) : IsUnit (F Γ) :=
    Unitary.isUnit_coe (U := pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ)
  have h₁ := hsl F B hdet hB
  have hu₁ (W : Matrix n n ℂ) (hW : NormedSpace.IsLieExpBarycenter
      (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule r F W) : W = B :=
    hun F W B hUu hW.isExpBarycenter hB
  have hD : F ∈ NormedSpace.lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule :=
    ⟨r, B, h₁, hu₁⟩
  have hm : contourLieMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (Pi.single · 1)
      (toUnitaryField U) y q = B := NormedSpace.lieExpMean_eq_of_unique h₁ hu₁
  have hSU : ((B : unitary (Matrix n n ℂ)) : Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ := by
    rw [← hm, coe_specialUnitaryContourLieMean_of_mem hD |>.symm]
    exact (specialUnitaryContourLieMean U y q).2
  refine ⟨hD, Subtype.ext ?_⟩
  rw [coe_specialUnitaryContourLieMean_of_mem hD, hm]
  simp only [specialUnitaryContourBarycenter, ← hBdef, hSU, ↓reduceDIte]

end ContourLieMean

/-! ### The contour gauge -/

namespace LargeField

section ContourGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

open Classical in
variable (L N) in
/-- **The contour gauge transformation** of a special unitary field `U` (CMP 109 (2.3)): at a
site `x` which is not a block centre the averaged contour variable `𝐔(y, x)(U)` on the mean in
`sl(n, ℂ)` from the centre `y` of its block (`specialUnitaryContourLieMean`), `1` at the block
centres. -/
noncomputable def contourGauge
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ :=
  fun x ↦ if x ∈ Set.range (torusBlockCenter L N) then 1 else
    specialUnitaryContourLieMean U (torusBlockCenter L N (torusBlockIndex L N x))
      (torusBlockOffset L N x)

omit [NeZero L] in
@[simp]
theorem contourGauge_torusBlockCenter
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) (z : ι → ZMod N) :
    contourGauge L N U (torusBlockCenter L N z) = 1 := by
  simp [contourGauge]

omit [NeZero L] in
theorem contourGauge_of_not_mem
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    {x : ι → ZMod (L * N)} (hx : x ∉ Set.range (torusBlockCenter L N)) :
    contourGauge L N U x = specialUnitaryContourLieMean U
      (torusBlockCenter L N (torusBlockIndex L N x)) (torusBlockOffset L N x) := by
  simp [contourGauge, hx]

end ContourGauge

end LargeField

/-! ### The small-field step -/

section Step

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

variable (L N) in
/-- **The averaged contour variable** `U(y, x)` (CMP 109 (0.11)) of a field of level `m + 1` at
the site `x`, `y` the centre of the block of `x`: the mean (0.10) in `sl(n, ℂ)` of the transports
along the shortest contours from `y` to `x` (`specialUnitaryContourLieMean`), no tolerance. -/
noncomputable def levelContourVariable (m : ℕ) (V : LevelField ι n L N (m + 1))
    (x : ι → ZMod (towerSize L N (m + 1))) : Matrix.specialUnitaryGroup n ℂ :=
  specialUnitaryContourLieMean (L := L) (N := towerSize L N m) V
    (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x))
    (torusBlockOffset L (towerSize L N m) x)

variable (L N) in
/-- **The density of the small-field step** (CMP 109 (0.19), (2.1)) from level `m + 1`:
`exp A_k(V) ∏_x χ(|V(y, x) - 1| < ε₀) exp (-(1 - Re tr V(y, x)) / g²)` on the window, the product
over the sites `x` which are not block centres. -/
noncomputable def smallFieldStepDensity (g ε₀ : ℝ) (m : ℕ)
    (W : Set (LevelField ι n L N (m + 1))) (A : LevelField ι n L N (m + 1) → EReal)
    (V : LevelField ι n L N (m + 1)) : ℝ≥0∞ :=
  W.indicator (fun V ↦ EReal.exp (A V) * ENNReal.ofReal
    (∏ x ∈ (Finset.univ.image (torusBlockCenter L (towerSize L N m)))ᶜ,
      gaugeFixing (g ^ 2) ε₀ ((levelContourVariable L N m V x :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ))) V

variable (L N) in
/-- **The small-field step** (CMP 109 (0.19), (2.1)): the action `A_{k+1}` on level `m` produced
from the action `A_k` on level `m + 1` with coupling `g` and window `W`: the logarithm of the
density of the renormalization transformation (0.13) of the density of the step with respect to
the product Haar measure (`blockTransformAction`), the image under the one-step map `T` of the
density restricted to `Dom`. By default `T` is the double-contour average (0.4) on its domain
(CMP 109 (0.13)); [CA]'s step (1.5:eq-block-average-3) is `T = 𝓜`
(`torusSpecialUnitaryExtendedBlockAverageMap`) on `Dom = univ`, "taken without any restriction on
the integration variables". -/
noncomputable def smallFieldStep (ν : Measure (Matrix.specialUnitaryGroup n ℂ)) (g ε₀ : ℝ)
    (m : ℕ) (W : Set (LevelField ι n L N (m + 1))) (A : LevelField ι n L N (m + 1) → EReal)
    (Dom : Set (LevelField ι n L N (m + 1)) :=
      torusSpecialUnitaryBlockAverageDomain L (towerSize L N m))
    (T : LevelField ι n L N (m + 1) → LevelField ι n L N m :=
      fun U : LevelField ι n L N (m + 1) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N m) U) :
    LevelField ι n L N m → EReal :=
  blockTransformAction ν ν Dom T (smallFieldStepDensity L N g ε₀ m W A)

variable (L N) in
/-- **The link `b₀(c)`** of level `m + 1` (CMP 109 p. 266) of a link `c` of level `m`: the link of
`c` on the axis of the blocks, from the last site `L c₋ + L - 1` of the block of `c₋` (the centre
moved by `topOffset L = L - ⌊L/2⌋ - 1`) to the first site of the next block. -/
def constrainedLink (m : ℕ) (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι :=
  ⟨torusBlockCenter L (towerSize L N m) c.site +
    Pi.single c.dir ((topOffset L : ℤ) : ZMod (towerSize L N (m + 1))), c.dir⟩

end Step

/-! ### The objects of the statement of Theorem 3 -/

section Theorem

variable (ι n : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- The normalised Haar measure of `SU(n)`. -/
noncomputable def specialUnitaryHaar : Measure (Matrix.specialUnitaryGroup n ℂ) :=
  Measure.haarMeasure ⊤

variable (L : ℕ)

/-- **Domains of the local terms** of the class: for the tower over `N` with finest level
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

end Theorem

end LatticeGauge
