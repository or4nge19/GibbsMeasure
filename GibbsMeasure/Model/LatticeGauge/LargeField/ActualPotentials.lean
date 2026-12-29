/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ResponseShift
public import GibbsMeasure.Model.LatticeGauge.LargeField.FourthPotential

/-!
# The potentials at the actual shift

YM3_main.tex (upstream `5d883a6`), II-41-39..42 (L39046–39096) at the actual shift
`𝔥_Y(s; P, 𝒜) = (𝐇(s; B′_Y), j(s; B′_Y))|_{Bd(Y)}` of II-51-35 (L39424–39433, W118's
`responseShift`, a term of `ShiftFamily`):

* `actionPotential`: `𝕍^A` (II-41-39/40/41, `actionPotentialAt`) at `𝔥 = responseShift`;
* `interactionPotential`: `𝕍^int = 𝕍^J + 𝕍^G + τ𝕍^A` (II-41-42, `interactionPotentialAt`),
  `τ = x/t` (L41412) an argument;
* `actualFourthPotential`: `𝕍′` (II-52-78, L41159–41162, `fourthPotential`) at the same shift.

The shift reads the cutoff profile `χ`, the floor `𝔐_†` (`𝔐d`) and the radii `r_X, r_A` of the
decoupled triple (I-88-110), W118's parameters of `responseShift`. PROVED: `𝕍^A(Y; P, 0) = 0`
(`actionPotential_apply_zero`) and `𝕍^int(Y; P, 0) = 𝕍^J(Y; P, 0)`
(`interactionPotential_apply_zero`, L39093–39096); REDUCTION of `𝕍^J(Y; P, 0) = 0`, hence
`𝕍^int(Y; P, 0) = 0`, to `𝖩𝖻_c(P, 0) = 0` (`jacobianPotentialOn_zero_of_pivotJacobian_eq_zero`,
`interactionPotential_apply_zero_of_pivotJacobian_eq_zero`). `𝖩𝖻_c(P, 0) = 0` on the domain of
the complex branch, hence `𝕍^J(Y; P, 0) = 𝕍^int(Y; P, 0) = 0` there, is `pivotJacobian_zero` and
`interactionPotential_apply_eq_zero` (PivotChartAnalytic). OWED: the shift properties of
L39008–39024.
-/

@[expose] public section

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator
open NormedSpace

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Fintype κ]

/-- **The action potential** `𝕍^A(Y; P, B)` (II-41-39/40/41, L39072–39091) at the actual shift
`𝔥_Y` (II-51-35, `responseShift`): `actionPotentialAt` at `𝔥 = responseShift D N K k χ 𝔐d rX rA`
(the printed formula at `k = 0`, the starred rooted difference of the shifted action at `k ≥ 1`). -/
noncomputable def actionPotential (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]
    (χ : ℝ → ℝ) (𝔐d : ℕ) (rX rA t : ℝ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (B : NonpivotCoord κ D N K k Y → ℂ) : ℂ :=
  actionPotentialAt D N K k t b (responseShift D N K k χ 𝔐d rX rA) Y P B

/-- **The interaction potential** `𝕍^int = 𝕍^J + 𝕍^G + τ𝕍^A` (II-41-42, L39089–39090) at the
actual shift (`interactionPotentialAt` at `𝔥 = responseShift`), `τ = x/t` (L41412). -/
noncomputable def interactionPotential (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ)
    [NeZero N] (χ : ℝ → ℝ) (𝔐d : ℕ) (rX rA t : ℝ) (τ : ℂ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K)) (B : NonpivotCoord κ D N K k Y → ℂ) : ℂ :=
  interactionPotentialAt D N K k t τ b (responseShift D N K k χ 𝔐d rX rA) Y P B

/-- **The fourth potential at the actual shift** `𝕍′[𝔣∘](Y; P, gB)` (II-52-78, L41159–41162):
`fourthPotential` at `𝔥 = responseShift D N K k χ 𝔐d rX rA`, with the background data of the octet
evaluations (combs `oc`, `a_orb`, `r_B`, `r`, the one-step maps `A`). -/
noncomputable def actualFourthPotential (D : ConstructionData ι n) [NeZero D.L] (oc : List ι)
    (aorb rB r : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i) (k : ℕ)
    (χ : ℝ → ℝ) (𝔐d : ℕ) (rX rA t : ℝ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (old : EarlierArray ι n D.L N K D.M k) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K)) (B : NonpivotCoord κ D N K k Y → ℂ) : ℂ :=
  fourthPotential D oc aorb rB r N K A k t b old (responseShift D N K k χ 𝔐d rX rA) Y P B

/-- **`𝕍^A(Y; P, 0) = 0`** at the actual shift (L39093–39096). -/
theorem actionPotential_apply_zero (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ)
    [NeZero N] (χ : ℝ → ℝ) (𝔐d : ℕ) (rX rA t : ℝ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K)) :
    actionPotential D N K k χ 𝔐d rX rA t b Y P 0 = 0 :=
  actionPotentialAt_apply_zero D N K k t b _ Y P

/-- **`𝕍^int(Y; P, 0) = 𝕍^J(Y; P, 0)`** at the actual shift (L39093–39096; `𝕍^J(Y; P, 0) = 0` on
the domain of the complex branch is `jacobianPotentialOn_zero`, PivotChartAnalytic). -/
theorem interactionPotential_apply_zero (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ)
    [NeZero N] (χ : ℝ → ℝ) (𝔐d : ℕ) (rX rA t : ℝ) (τ : ℂ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K)) :
    interactionPotential D N K k χ 𝔐d rX rA t τ b Y P 0 = jacobianPotential D N K k t b Y P 0 :=
  interactionPotentialAt_apply_zero D N K k t τ b _ Y P

/-- **Reduction of `𝕍^J(Y; P, 0) = 0`** (L39093–39096) at a block field `V` to `𝖩𝖻_c(P, 0) = 0`:
at `B = 0` the pivot values vanish (`pivotValue_zero`), `σ₁(0) = 1` and every series logarithm is
taken at `1`; so the Jacobian potential vanishes once the pivot Jacobians `𝖩𝖻_c(·, 0)`, the
pivot derivatives of the pivot correction at `0` (II-41-54), vanish on `Γ`; they do on the domain
of the complex branch (`pivotJacobian_zero`, PivotChartAnalytic). -/
theorem jacobianPotentialOn_zero_of_pivotJacobian_eq_zero {L N : ℕ} [NeZero L] [NeZero N]
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (t : ℝ)
    (Γ : Finset (LatticeLink (ι → ZMod N) ι))
    (X : Finset {b : LatticeLink (ι → ZMod (L * N)) ι // b ∉ pivotLinks L N})
    (hJ : ∀ c ∈ Γ, pivotJacobian L N V 0 c = 0) :
    jacobianPotentialOn L N V t Γ X 0 = 0 := by
  have h0 : potentialCoupling t • (0 : NonpivotField ι n L N) = 0 := smul_zero _
  have hc : ∀ c ∈ Γ, LinearMap.trace ℂ (tracelessSubmodule n)
      ((seriesLog ℂ (1 - pivotJacobian L N V 0 c) :
        tracelessSubmodule n →L[ℂ] tracelessSubmodule n) : Module.End ℂ (tracelessSubmodule n)) +
      seriesLog ℂ (sigmaOne (colourPairing n (pivotValue L N V 0 c : Matrix n n ℂ)
        (pivotValue L N V 0 c : Matrix n n ℂ))) = 0 := by
    intro c hc
    have h1 : (1 - pivotJacobian L N V 0 c : tracelessSubmodule n →L[ℂ] tracelessSubmodule n) =
        1 := by
      rw [hJ c hc]
      exact sub_zero (1 : tracelessSubmodule n →L[ℂ] tracelessSubmodule n)
    have hlog : seriesLog ℂ (1 : tracelessSubmodule n →L[ℂ] tracelessSubmodule n) = 0 :=
      seriesLog_one ℂ
    rw [h1, hlog, pivotValue_zero]
    simp [seriesLog_one]
  rw [jacobianPotentialOn, h0, Finset.sum_eq_zero hc]
  simp [seriesLog_one]

/-- **Reduction of `𝕍^int(Y; P, 0) = 0`** (L39093–39096) at the actual shift to `𝖩𝖻_c(P, 0) = 0`
for the coarse bonds `c` with `□(c) = Y` (`jacobianPotentialOn_zero_of_pivotJacobian_eq_zero`;
the vanishing on the domain of the complex branch is `pivotJacobian_zero`, PivotChartAnalytic). -/
theorem interactionPotential_apply_zero_of_pivotJacobian_eq_zero (D : ConstructionData ι n)
    [NeZero D.L] (N K k : ℕ) [NeZero N] (χ : ℝ → ℝ) (𝔐d : ℕ) (rX rA t : ℝ) (τ : ℂ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K))
    (hJ : ∀ c ∈ Finset.univ.filter fun c ↦ coarseLinkCubes D.L N K D.M k c = Y,
      pivotJacobian D.L (towerSize D.L N (K - (k + 1))) (stepBlockField n D.L N K k P) 0 c = 0) :
    interactionPotential D N K k χ 𝔐d rX rA t τ b Y P 0 = 0 := by
  rw [interactionPotential_apply_zero, jacobianPotential, map_zero]
  exact jacobianPotentialOn_zero_of_pivotJacobian_eq_zero _ t _ _ hJ

end LatticeGauge.LargeField
