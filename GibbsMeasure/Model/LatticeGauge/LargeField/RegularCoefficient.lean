/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.RealStep
public import GibbsMeasure.Model.LatticeGauge.CoefficientMoment
public import GibbsMeasure.Model.LatticeGauge.LargeField.ActualPotentials
public import GibbsMeasure.Model.LatticeGauge.LargeField.RegularProgression
public import GibbsMeasure.Model.LatticeGauge.LargeField.PointedCompanion
public import GibbsMeasure.Model.LatticeGauge.LargeField.FreeResponse
public import GibbsMeasure.Model.LatticeGauge.LargeField.AdmissiblePrefix
public import GibbsMeasure.Model.LatticeGauge.LargeField.FirstPassage
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.LieMean
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.PauliTracelessBasis

/-!
# The actual step, the regular coefficient and the canonical run of YM3

`YM3/YM3_main.tex` @5d883a6 (YM3). The actual step (II-53-25, L42298–42307; rs113 (6.7)) on the
real diagonal `t = x` (`τ = 1`, `𝐆_1 = 0`, L43797–43798), the real progression on prescribed
prefixes (eq:real-progression-recursion, L43788–43798; Proposition II-147-20), its companion on
the infinite lattice (L38400–38406, L43813–43821), the localised Hessian and quadratic coefficient
(II-56-15, L42672–42747; eq:real-progression-coefficient, L43824–43832) and the canonical run
(II-146-28, L43926–43933; (III-5-15)), all as DATA (rs113 §§6.4, 7):

* `actualStep … N K k t old`: `E^{(k+1)} = 𝐍^{(k+1)} + 𝐅[𝕍′[𝔤]]` (`realStepOutput`) at the
  CONSTRUCTED shift `𝔥_Y` (`actualShift`, II-51-35) and the fourth potential of the earlier array
  `old` at that shift (`actualFourthPotential`, II-52-78); `0` off the tori with cubes.
* `regularFinite … j p N K`: the real progression `prescribedProgression` of `actualStep` at the
  prefix `p = (x₀, …, x_j)` on the admitted prefixes (`AdmissiblePrefix` at `B♯`, `γ⁻²`, rs113
  (6.9)), `0` elsewhere; slots `1, …, j + 1`.
* `regularCompanion … j p`: its slot `j + 1` on the infinite lattice (`pointedCompanion`).
* `regularHessian … j p`: the localised Hessian (II-56-15, rs113 (7.1), (7.1a)) of the companion at
  the infinite free response `𝖧^{[j+1]}` (`freeResponseInfinite`, II-56-6).
* `regularCoefficient … j p`: at `SU(2)` in three dimensions, the coupling increment
  `∑_u Π((u, 0), (0, 1)) u₀ u₁` (`couplingIncrement`) of the regular Hessian at the Pauli basis
  (rs113 (7.3)), `0` off the admitted prefixes.
* `canonicalRun D β j`: `Renormalization.prefixRun L (regularCoefficient …) β j`, the run
  `x₀ = β`, `x_{j+1} = L⁻¹ x_j - e_j(x₀, …, x_j)` (`canonicalRun_zero`, `canonicalRun_succ`).

The shift is never an argument: it is W118's `responseShift` at the radii of Proposition
I-88-110 (`actualShift`). The coefficient map is never an argument: it is `regularCoefficient`.
The source-fixed choices and existence constants are fields of `ConstructionData`; the response
constants `c_W`, `C_W`, `ε_crit` are its derived definitions (I-86-46,
eq:critical-response-radius). Thus the run takes only `D`, the bare coupling and the level.
The comb order, the cell-sum constant, the decoupled radii, the flat gap and the connected-form
rate are the source formulas below; the Lie-mean threshold `ω_M = meanThreshold L` is in
`StraighteningConstants`. The cutoff's admissibility and the
source's scalar constraints are witnessed in `ConstructionData.nonempty`; this is record
inhabitation, not an analytic admission theorem.

The identification `e_j = 𝖼𝖿(Ê^{(j+1)}[x₀, …, x_j])` (II-56-18, II-129-75), the bound (7.2)
`|e_j| ≤ C_am r_α⁻² E₀ ≤ B♯` and the domain theorems (the regular progression is defined, the
companion is independent of the admitted torus) are owed theorems on these definitions.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Fintype κ]
  [DecidableEq κ]


/-! ### The source-fixed data of the step -/

variable (ι) in
/-- **The comb order** of YM3 (I-3-89/90, L2380–2382: "The comb from `y` to `x` adjusts the
coordinates in the order `3, 2, 1`"): the directions in decreasing order (`axialWord` walks them
in list order); `[2, 1, 0]` at `ι = Fin 3` (`combOrder_fin_three`). -/
def combOrder : List ι :=
  ((Finset.univ : Finset ι).sort (· ≤ ·)).reverse

/-- At `ι = Fin 3` the comb adjusts `e₃`, then `e₂`, then `e₁` (I-3-90). -/
theorem combOrder_fin_three : combOrder (Fin 3) = [2, 1, 0] := by
  rw [combOrder, Fin.sort_univ]
  rfl

/-- **A cutoff profile exists** (L20759–20760): `χ = 1 - θ`, `θ = Real.smoothTransition`, is
smooth, nonincreasing, `1` on `(-∞, 0]` and `0` on `[1, ∞)` (the witness of the admission
condition `IsCutoffProfile` on the cutoff profile of the construction). -/
theorem isCutoffProfile_one_sub_smoothTransition :
    IsCutoffProfile fun t ↦ 1 - Real.smoothTransition t :=
  ⟨contDiff_const.sub Real.smoothTransition.contDiff,
    fun _ _ h ↦ sub_le_sub_left (Real.smoothTransition.monotone h) 1,
    fun _ ht ↦ by simp only [Real.smoothTransition.zero_of_nonpos ht, sub_zero],
    fun _ ht ↦ by simp only [Real.smoothTransition.one_of_one_le ht, sub_self]⟩

/-- **The cell sum constant** `c_S(κ) = 8 L³ (2 + 4/κ)³` (I-13-121, L14009–14011). -/
def cellSumConstant (L : ℕ) (κ : ℝ) : ℝ :=
  8 * (L : ℝ) ^ 3 * (2 + 4 / κ) ^ 3

/-- **The response constant** `b_D = b₀ c_S(δ̊₀/16)` of the decoupled propagators
(prop:decoupled-local-propagators, L32488–32491), `b₀ = 6 L³ B_♯` (L32843–32844; `B_♯` the
constant absorbing the masses and local overlaps, L32812) and `δ̊₀ = δ_reg/4` (L32356). -/
def decoupledBound (L : ℕ) (Bm δreg : ℝ) : ℝ :=
  6 * (L : ℝ) ^ 3 * Bm * cellSumConstant L (δreg / 4 / 16)

/-- **The size** `𝖻̂ = b_D e^{8ϰ}` of the decoupled propagators (L32489) at the parameter radius
`e^ϰ`. -/
def decoupledScale (bD ϰ : ℝ) : ℝ :=
  bD * Real.exp (8 * ϰ)

/-- **The datum radius** `ε_D = min {c_W/(4 b_D²), 1/(8 C_W b_D⁴), ε_crit}` of Proposition
I-88-110 (L33154–33157). -/
def decoupledSmallness (cW CW εcrit bD : ℝ) : ℝ :=
  min (min (cW / (4 * bD ^ 2)) (1 / (8 * CW * bD ^ 4))) εcrit

/-- **The radius** `r_X = c_W 𝖻̂⁻²` of the mean component of the decoupled triple (Proposition
I-88-110, L33160–33162). -/
def decoupledRadiusX (cW bD ϰ : ℝ) : ℝ :=
  cW / decoupledScale bD ϰ ^ 2

/-- **The radius** `r_𝐀 = ε_D b_D e^{-24ϰ}` of the field component of the decoupled triple
(Proposition I-88-110, L33162–33164). -/
def decoupledRadiusA (cW CW εcrit bD ϰ : ℝ) : ℝ :=
  decoupledSmallness cW CW εcrit bD * bD * Real.exp (-(24 * ϰ))

/-- **The flat gap** `γ = (6 C_L)⁻¹` (eq:cv-flat-gap, L31597–31600). -/
def flatGap (CL : ℝ) : ℝ :=
  (6 * CL)⁻¹

/-- **The decay rate** `δ_a = δ_cv/(4L)` of the connected form coefficients (L37838–37839). -/
def connectedFormRate (L : ℕ) (δcv : ℝ) : ℝ :=
  δcv / (4 * L)

/-! ### The actual step at the source data -/

section Step

variable (D : ConstructionData ι n)
  (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))

/-- **The one-step real maps** `𝓜` of the tower over `(ℤ/N)^ι` (I-3-49/50, L1060–1099, at
`ω_M`, I-3-34): the carrier's Lie mean `lieMeanExtendedBlockAverageMap` at `meanThreshold L`
(reading: YM3's three cases (I-3-49) symmetrised average, (I-3-50) double-contour average of
intrinsic logarithms, `U[c]` otherwise, are the three cases of that map; the identification is
W118's YM3-MEAN-ID). -/
noncomputable def stepMean (N i : ℕ) :
    LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i :=
  lieMeanExtendedBlockAverageMap (meanThreshold D.L) D.L (towerSize D.L N i)

/-- **The actual shift** `𝔥_Y(s; P, 𝒜)` (II-51-35, L39425–39433): W118's `responseShift` at the
radii of the unique decoupled triple of Proposition I-88-110 (`r_X = c_W 𝖻̂⁻²`,
`r_𝐀 = ε_D b_D e^{-24ϰ}`, L33160–33164) at the parameter radius `e^ϰ`, `ϰ = κ̄` (L39364–39365),
`b_D = decoupledBound L B_♯ δ_reg`. -/
noncomputable def actualShift [NeZero D.L] (N K k : ℕ) [NeZero N] : ShiftFamily ι n D N K k :=
  responseShift D N K k D.cutoffProfile D.𝔐dagger
    (decoupledRadiusX D.cW (decoupledBound D.L D.propagatorBound D.δreg) D.κbar)
    (decoupledRadiusA D.cW D.CW D.εcrit (decoupledBound D.L D.propagatorBound D.δreg) D.κbar)

/-- **The actual step** `E^{(k+1)} = 𝐍^{(k+1)} + 𝐆_τ + 𝐅[𝕍′[𝔤]]` (II-53-25, L42298–42307; rs113
(6.7)) at `t = x` (`τ = 1`: `𝐆_1 = 0`, `𝕍^q = 0`, L43797–43798), the only evaluation of the step
in the real progression (L43790–43791): `realStepOutput` at the constructed shift `actualShift`
and the fourth potential `𝕍′[𝔤]` of the earlier array `old` at that shift
(`actualFourthPotential`, II-52-78, L41159–41162), with the comb `combOrder`, the maps
`stepMean`, the flat gap `(6 C_L)⁻¹` and the rate `δ_cv/(4L)` of the normalizer. Only the slot
`k + 1` is populated; `0` when `L`, `N` or a cube count of level `k` vanishes (no source torus). -/
noncomputable def actualStep (N K k : ℕ) (t : ℝ) (old : EarlierArray ι n D.L N K D.M k) :
    Pointed ι n D.L N K D.M :=
  if h : D.L ≠ 0 ∧ N ≠ 0 ∧ cubeCount (towerSize D.L N K) D.w D.L k ≠ 0 ∧
      cubeCount (towerSize D.L N K) D.M D.L k ≠ 0 then
    haveI : NeZero D.L := ⟨h.1⟩
    haveI : NeZero N := ⟨h.2.1⟩
    haveI : NeZero (cubeCount (towerSize D.L N K) D.w D.L k) := ⟨h.2.2.1⟩
    haveI : NeZero (cubeCount (towerSize D.L N K) D.M D.L k) := ⟨h.2.2.2⟩
    realStepOutput D (combOrder ι) D.aorb N K (stepMean D N) k t (flatGap D.flatGapConstant) D.Ca
      (connectedFormRate D.L D.δcv) b (actualShift D N K k)
      fun Y P B ↦ fourthPotential D (combOrder ι) D.aorb D.datumRadius D.uniquenessRadius
        N K (stepMean D N) k t b old
        (actualShift D N K k) Y P B
  else 0

/-- **The actual step on a source torus** is the real step at the constructed shift and the
actual fourth potential (II-53-25 at `τ = 1`). -/
theorem actualStep_eq [NeZero D.L] (N K k : ℕ) [NeZero N]
    [NeZero (cubeCount (towerSize D.L N K) D.w D.L k)]
    [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] (t : ℝ)
    (old : EarlierArray ι n D.L N K D.M k) :
    actualStep D b N K k t old =
      realStepOutput D (combOrder ι) D.aorb N K (stepMean D N) k t (flatGap D.flatGapConstant) D.Ca
        (connectedFormRate D.L D.δcv) b (actualShift D N K k)
        fun Y P B ↦ fourthPotential D (combOrder ι) D.aorb D.datumRadius D.uniquenessRadius
          N K (stepMean D N) k t b old (actualShift D N K k) Y P B :=
  dite_eq_left ⟨NeZero.ne _, NeZero.ne _, NeZero.ne _, NeZero.ne _⟩

omit [DecidableEq κ] in
/-- **The fourth potential of the actual step** is YM3-C's `actualFourthPotential` at the source
radii (II-52-78 at the actual shift). -/
theorem fourthPotential_actualShift [NeZero D.L] (N K k : ℕ) [NeZero N] (t : ℝ)
    (old : EarlierArray ι n D.L N K D.M k) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K)) (B : NonpivotCoord κ D N K k Y → ℂ) :
    fourthPotential D (combOrder ι) D.aorb D.datumRadius D.uniquenessRadius
        N K (stepMean D N) k t b old
        (actualShift D N K k) Y P B =
      actualFourthPotential D (combOrder ι) D.aorb D.datumRadius D.uniquenessRadius
        N K (stepMean D N) k D.cutoffProfile D.𝔐dagger
        (decoupledRadiusX D.cW (decoupledBound D.L D.propagatorBound D.δreg) D.κbar)
        (decoupledRadiusA D.cW D.CW D.εcrit (decoupledBound D.L D.propagatorBound D.δreg) D.κbar)
        t b old Y P B :=
  rfl

/-- **The actual step populates only its slot** `k + 1`. -/
theorem actualStep_of_ne (N K k : ℕ) (t : ℝ) (old : EarlierArray ι n D.L N K D.M k) {i : ℕ}
    (hi : i ≠ k + 1) :
    actualStep D b N K k t old i = 0 := by
  unfold actualStep
  split
  next h =>
    have : NeZero D.L := ⟨h.1⟩
    have : NeZero N := ⟨h.2.1⟩
    have : NeZero (cubeCount (towerSize D.L N K) D.w D.L k) := ⟨h.2.2.1⟩
    have : NeZero (cubeCount (towerSize D.L N K) D.M D.L k) := ⟨h.2.2.2⟩
    exact realStepOutput_of_ne _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi
  next => rfl

/-! ### The regular progression, its companion and its Hessian -/

open Classical in
/-- **The regular finite families** `E^{(1)}, …, E^{(j+1)}` of the prefix `p = (x₀, …, x_j)` on the
torus `N`, depth `K` (eq:real-progression-recursion, L43788–43798; Proposition II-147-20; rs113
(6.8), (6.9)): the prescribed-prefix progression of `actualStep` on the admitted prefixes
(`AdmissiblePrefix` at the increment bound `B♯` and the floor `γ⁻²`, L43909–43915), `0`
elsewhere. -/
noncomputable def regularFinite (j : ℕ) (p : Prefix j) (N K : ℕ) : Pointed ι n D.L N K D.M :=
  if AdmissiblePrefix (D.L : ℝ) D.incrementBound (D.γ⁻¹ ^ 2) j p then
    prescribedProgression D.L
      (actualStep D b N K) j p
  else 0

/-- On an admitted prefix the regular families are the real progression of the actual step. -/
theorem regularFinite_of_admissible {j : ℕ} {p : Prefix j}
    (hp : AdmissiblePrefix (D.L : ℝ) D.incrementBound (D.γ⁻¹ ^ 2) j p) (N K : ℕ) :
    regularFinite D b j p N K =
      prescribedProgression D.L
        (actualStep D b N K) j p := by
  classical
  exact ite_eq_left hp

/-- Off the admitted prefixes the regular families vanish. -/
theorem regularFinite_of_not {j : ℕ} {p : Prefix j}
    (hp : ¬AdmissiblePrefix (D.L : ℝ) D.incrementBound (D.γ⁻¹ ^ 2) j p) (N K : ℕ) :
    regularFinite D b j p N K = 0 := by
  classical
  exact ite_eq_right hp

/-- **The first family** (L43790–43796 at `h = 0`): on an admitted `(x₀)`, `E^{(1)}` is the actual
step at `t = x₀` on the empty array. -/
theorem regularFinite_zero {p : Prefix 0}
    (hp : AdmissiblePrefix (D.L : ℝ) D.incrementBound (D.γ⁻¹ ^ 2) 0 p) (N K : ℕ) :
    regularFinite D b 0 p N K =
      actualStep D b N K 0 (p 0)
        (emptyArray ι n D.L N K D.M) := by
  rw [regularFinite_of_admissible D b hp]
  rfl

/-- **The recursion of the regular families** (eq:real-progression-recursion, L43795–43798): on an
admitted prefix `(x₀, …, x_{j+1})`, the family `E^{(j+2)}` is the actual step at `t = x_{j+1}` on
the earlier families of the restricted prefix `(x₀, …, x_j)`, its increments
`b_{i+1} = L⁻¹ x_i - x_{i+1}` and the zero unpointed families. -/
theorem regularFinite_succ_last {j : ℕ} {p : Prefix (j + 1)}
    (hp : AdmissiblePrefix (D.L : ℝ) D.incrementBound (D.γ⁻¹ ^ 2) (j + 1) p) (N K : ℕ) :
    regularFinite D b (j + 1) p N K (j + 2) =
      actualStep D b N K (j + 1)
        (p (Fin.last _))
        (regularFinite D b j (Fin.init p) N K,
          fun l ↦ (D.L : ℝ)⁻¹ * p l.castSucc - p l.succ, 0) (j + 2) := by
  rw [regularFinite_of_admissible D b hp,
    regularFinite_of_admissible D b hp.init,
    prescribedProgression_succ_last]

/-- **The regular companion** `Ê^{(j+1)}[x₀, …, x_j]` (L38400–38406, L43813–43821; rs113 §7.1): the
slot `j + 1` of the regular finite families read on the infinite lattice through the admitted
torus of least side exponent (`pointedCompanion`, halo width `D.haloWidth`, II-15-10). -/
noncomputable def regularCompanion (j : ℕ) (p : Prefix j) :
    Finset (ι → ℤ) → (ι → ℤ) → Pair ι n (ι → ℤ) → ℂ :=
  pointedCompanion D (j + 1) D.haloWidth
    (regularFinite D b j p)

/-- **The localised Hessian of the regular companion** (II-56-15, L42672–42747; rs113 (7.1),
(7.1a)): `Q(X, z, c, c') = (#κ)⁻¹ ∑_a Re D² ê_{X, z - h_M}(0)[𝔥_X(t_a δ_c), 𝔥_X(t_a δ_{c'})]` at
level `j + 1`, with the infinite free response `𝖧^{[j+1]}` (`freeResponseInfinite`, II-56-6) and the
colour basis `b`. -/
noncomputable def regularHessian (j : ℕ) (p : Prefix j) : LocalHessian ι :=
  localizedHessianOfPointed D.L D.M (j + 1)
    (regularCompanion D b j p)
    (freeResponseInfinite D (j + 1)) b

end Step

/-! ### The regular coefficient and the canonical run (`SU(2)`, three dimensions) -/

section Run

open Classical in
/-- **The regular coefficient** `e_j(x₀, …, x_j)` of YM3 (eq:real-progression-coefficient,
L43824–43832; II-146-28, L43926–43933; rs113 (7.3)): on the admitted prefixes, the coupling
increment `∑_u Π((u, 0), (0, 1)) u₀ u₁` (`couplingIncrement`, II-56-15/18 at the axes `0 ≠ 1`) of
the localised Hessian of the regular companion at the Pauli basis (`Matrix.pauliTracelessBasis`,
`½ tr(t_a t_b) = δ_ab`, colour average `1/3`); `0` elsewhere. -/
noncomputable def regularCoefficient (D : ConstructionData (Fin 3) (Fin 2)) (j : ℕ)
    (p : Prefix j) : ℝ :=
  if AdmissiblePrefix (D.L : ℝ) D.incrementBound (D.γ⁻¹ ^ 2) j p then
    couplingIncrement D.M (regularHessian D Matrix.pauliTracelessBasis j p) 0 1
  else 0

/-- Off the admitted prefixes the regular coefficient is `0`. -/
theorem regularCoefficient_of_not (D : ConstructionData (Fin 3) (Fin 2)) {j : ℕ} {p : Prefix j}
    (hp : ¬AdmissiblePrefix (D.L : ℝ) D.incrementBound (D.γ⁻¹ ^ 2) j p) :
    regularCoefficient D j p = 0 := by
  classical
  exact ite_eq_right hp

/-- On the admitted prefixes the regular coefficient is the coupling increment of the regular
Hessian. -/
theorem regularCoefficient_of_admissible (D : ConstructionData (Fin 3) (Fin 2))
    {j : ℕ} {p : Prefix j}
    (hp : AdmissiblePrefix (D.L : ℝ) D.incrementBound (D.γ⁻¹ ^ 2) j p) :
    regularCoefficient D j p =
      couplingIncrement D.M (regularHessian D Matrix.pauliTracelessBasis j p) 0 1 := by
  classical
  exact ite_eq_left hp

/-- On an admitted prefix, translation invariance reconciles the source displacement
with the coefficient of the constructed regular companion. The invariance premise
is an unproved source property here, not a replacement for source admission. -/
theorem regularCoefficient_eq_betaCoefficient_of_translationInvariant
    (D : ConstructionData (Fin 3) (Fin 2)) {j : ℕ} {p : Prefix j}
    (hp : AdmissiblePrefix (D.L : ℝ) D.incrementBound (D.γ⁻¹ ^ 2) j p)
    (htrans : ∀ (x y a : Fin 3 → ℤ) (μ ν : Fin 3),
      hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p)
        ⟨x + a, μ⟩ ⟨y + a, ν⟩ =
      hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p) ⟨x, μ⟩ ⟨y, ν⟩) :
    regularCoefficient D j p = betaCoefficient
      (fun u ↦ hessianKernel D.M (regularHessian D Matrix.pauliTracelessBasis j p)
        ⟨0, 0⟩ ⟨u, 1⟩) 0 1 := by
  rw [regularCoefficient_of_admissible D hp]
  exact couplingIncrement_eq_betaCoefficient_of_translationInvariant _ _ htrans 0 1

/-- **The canonical run** `x_j(β)` of YM3 (II-146-28, L43926–43933; (III-5-15)): the host run
`Renormalization.prefixRun` of the regular coefficient, blocking factor `L`; `x₀ = β`,
`x_{j+1} = L⁻¹ x_j - e_j(x₀, …, x_j)`. Total: no bound on the coefficient, no torus and no shift
is an input. -/
noncomputable def canonicalRun (D : ConstructionData (Fin 3) (Fin 2)) (β : ℝ) (j : ℕ) : ℝ :=
  Renormalization.prefixRun (D.L : ℝ) (regularCoefficient D) β j

/-- The run starts at the bare coupling: `x₀(β) = β`. -/
theorem canonicalRun_zero (D : ConstructionData (Fin 3) (Fin 2)) (β : ℝ) :
    canonicalRun D β 0 = β :=
  Renormalization.prefixRun_zero

/-- **The run recursion** (II-146-28, (III-5-15)): `x_{j+1} = L⁻¹ x_j - e_j(x₀, …, x_j)`. -/
theorem canonicalRun_succ (D : ConstructionData (Fin 3) (Fin 2)) (β : ℝ) (j : ℕ) :
    canonicalRun D β (j + 1) =
      (D.L : ℝ)⁻¹ * canonicalRun D β j -
        regularCoefficient D j (fun i : Fin (j + 1) ↦ canonicalRun D β i) :=
  Renormalization.prefixRun_succ j

end Run

end LatticeGauge.LargeField
