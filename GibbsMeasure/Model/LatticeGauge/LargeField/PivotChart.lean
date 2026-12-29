/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.Complex
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TracelessPart
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SeriesLogTrace
public import GibbsMeasure.Mathlib.Topology.MetricSpace.Contracting.LipschitzOnClosedBall

/-!
# The midpoint pivots of a blocking step

A blocking step from the torus `(ℤ/LN)^ι` (manuscript level `k`, spacing `1`) to `(ℤ/N)^ι`
(level `k + 1`) has its coarse sites at the block centres `L y + ⌊L/2⌋` (`torusBlockCenter`). A
coarse bond `c = ⟨c₋, c₋ + L e_μ⟩` has the **pivot bond** (YM3_main.tex L31312–31318)

`b₀(c) = ⟨c₋ + h e_μ, c₋ + (h + 1) e_μ⟩`, `h = (L - 1)/2`,

the fine bond containing the midpoint of `c`. Positive links are the coordinates
(L31343–31344), so a coarse link `⟨y, μ⟩` has the positive pivot `pivotLink L N ⟨y, μ⟩`, and
"reversal reverses the pivot" is the identity on positive links.

* `pivotLink`: the pivot of a coarse link.
* `torusBlockIndex_pivotLink_site`, `torusBlockIndex_pivotLink_end`: for odd `L`, the pivot starts
  in the block of `c₋` at offset `h e_μ` and ends in the block of `c₊ = c₋ + e_μ` at offset
  `-h e_μ`; with `pivotLink_end` this is the midpoint statement of L31318: the pivot sits at
  distance `h` from both block centres.
* `pivotLink_injective`, `exists_pivotLink_eq_iff`: distinct coarse links have distinct pivots,
  and a fine link is a pivot exactly when its start has offset `h e_μ` in its own direction.
* `pivotLinks`: the pivots of all coarse links (the coordinates removed in `𝔛̌(Θ)`, L31323–31327,
  and the pivot subset of `𝔛₀`, II-44 L38425–38427).

**The one-step chart** (L31341–31357, L38829–38953) at a complex field `V` of the fine torus, the
plain average `𝓜` being the complex branch `complexBlockAverage` (I-3-53):

* `oneStepConstraint` `f_V = Q̃_V`, `oneStepDerivative` `ℓ_V = f_V'(0)`, `oneStepLinearAverage`
  `Q_V = L⁻¹ ℓ_V` (with the printed derivative formula `oneStepLinearAverage_apply`);
* `pivotCoefficient` `m_c(V) = κ_V(c)`, `pivotInverse` `H_V = (L m_c)⁻¹`, `pivotRightInverse` `𝗁_V`,
  `pivotElimination` `𝖢_V` on the nonpivot fields `NonpivotField`;
* `oneStepRemainder` `R_V`, `pivotCorrection` `𝖣_V` (limit of the zero-start iterates
  `pivotCorrectionIterate`), `pivotChart` `ψ^lin_V`, `pivotJacobianCorrection` `𝖭_V`;
* `pivotValue` `β_c` and `pivotJacobian` `𝖩𝖻_c` (II-41-33/34) on the double block
  `doubleBlockLinks` `𝖯_c`.

These are total definitions (native `fderiv`, `Ring.inverse`, `limUnder`), taken componentwise:
`ℓ_V`, `m_c(V)` and `𝖣_V(B₀)(c)` are read from the `c`-component of the chart and of the iterates
(`oneStepDerivative_apply`, `pivotCoefficient_eq_fderiv`), so a coarse bond off the source domain
does not change them at another bond. `pivotCompletion` is the field `B′` of II-41-40 (`𝒜` off
the pivots, `β_c` at `b₀(c)`).

Identities: `oneStepConstraint_congr` (`f_V(B)(c)` reads `B` on `𝖯_c` only),
`pivotLink_notMem_doubleBlockLinks` (`N ≥ 3`), `oneStepDerivative_comp_pivotRightInverse`
(`ℓ_V 𝗁_V = 1`, II-41-50, L38842) and `oneStepLinearAverage_comp_pivotElimination`
(`Q_V 𝖢_V = 0`, L31357), where every `L m_c(V)` is invertible (pointwise at each `c` where
`L m_c(V)` is: `oneStepDerivative_pivotRightInverse_apply`).
`coe_oneStepConstraint_of_det_eq_one`: the traceless part is the identity where the relative
block average `oneStepRatio` has determinant one and lies within `1` of `1` (at most three
colours); for special data on `𝒪'_c` that determinant is one (`det_oneStepRatio_eq_one`,
PivotChartAnalytic). `pivotCorrection_eq_oneStepRemainder`: if `D ↦ R_V(B₀ - 𝗁_V D)` contracts a
closed ball into itself, `𝖣_V(B₀)` is the limit of the iterates and the fixed point
`𝖣 = R_V(B₀ - 𝗁_V 𝖣)`; `oneStepConstraint_pivotChart`: then `f_V(ψ^lin_V B₀) = ℓ_V B₀`
(II-41-53). The contraction II-41-43 at the printed radii, from the hypotheses of II-41-50, is
`pivotCorrection_contraction` (PivotChartAnalytic), and `m_c(1) = L⁻³` (L38548) is
`pivotCoefficient_one` (PivotCoefficient).
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

section Geometry

variable {ι : Type*} [DecidableEq ι]

/-- The offset `h e_μ`, `h = ⌊L/2⌋`, of the start of a pivot from the centre of its block. -/
def pivotOffset (L : ℕ) (μ : ι) : ι → ℤ :=
  Pi.single μ ((L / 2 : ℕ) : ℤ)

theorem pivotOffset_apply (L : ℕ) (μ ν : ι) :
    pivotOffset L μ ν = if ν = μ then ((L / 2 : ℕ) : ℤ) else 0 :=
  Pi.single_apply μ _ ν

/-- **The pivot bond** `b₀(c) = ⟨c₋ + h e_μ, c₋ + (h + 1) e_μ⟩`, `h = (L - 1)/2`, of a coarse link
`c = ⟨c₋, μ⟩` of `(ℤ/N)^ι`, a positive link of the fine torus `(ℤ/LN)^ι` (YM3_main.tex
L31312–31318); `c₋` sits at its block centre `torusBlockCenter L N c₋`. -/
def pivotLink (L N : ℕ) (c : LatticeLink (ι → ZMod N) ι) : LatticeLink (ι → ZMod (L * N)) ι :=
  ⟨torusBlockCenter L N c.site + fun ν ↦ (pivotOffset L c.dir ν : ZMod (L * N)), c.dir⟩

variable {L N : ℕ}

@[simp]
theorem pivotLink_dir (c : LatticeLink (ι → ZMod N) ι) : (pivotLink L N c).dir = c.dir :=
  rfl

theorem pivotLink_site (c : LatticeLink (ι → ZMod N) ι) :
    (pivotLink L N c).site =
      torusBlockCenter L N c.site + fun ν ↦ (pivotOffset L c.dir ν : ZMod (L * N)) :=
  rfl

/-- For odd `L` the pivot offsets lie in the range `[-h, L - h)` of the block chart. -/
theorem pivotOffset_mem (hL : Odd L) (μ ν : ι) :
    -((L / 2 : ℕ) : ℤ) ≤ pivotOffset L μ ν ∧ pivotOffset L μ ν < L - (L / 2 : ℕ) := by
  obtain ⟨k, rfl⟩ := hL
  have hk : (2 * k + 1) / 2 = k := by omega
  unfold pivotOffset
  rw [hk]
  by_cases h : ν = μ
  · subst h
    simp only [Pi.single_eq_same]
    push_cast
    omega
  · simp only [Pi.single_eq_of_ne h]
    push_cast
    omega

variable [NeZero L] [NeZero N]

/-- **The end of the pivot** `c₋ + (h + 1) e_μ` is `c₊ - h e_μ`, `c₊ = c₋ + e_μ` (odd `L`): the
pivot sits at distance `h` from both block centres and has the midpoint of `c` (L31318). The
block centres of adjacent coarse sites differ by `L e_μ` (`torusBlockCenter_add_single`). -/
theorem pivotLink_end (hL : Odd L) (c : LatticeLink (ι → ZMod N) ι) :
    (pivotLink L N c).site + Pi.single c.dir 1 =
      torusBlockCenter L N (c.site + Pi.single c.dir 1) +
        fun ν ↦ ((-pivotOffset L c.dir ν : ℤ) : ZMod (L * N)) := by
  rw [torusBlockCenter_add_single, pivotLink_site]
  obtain ⟨k, rfl⟩ := hL
  have hk : (2 * k + 1) / 2 = k := by omega
  ext ν
  simp only [Pi.add_apply, Pi.smul_apply, pivotOffset, hk]
  by_cases h : ν = c.dir
  · subst h
    simp only [Pi.single_eq_same, nsmul_eq_mul, mul_one]
    push_cast
    ring
  · simp [h]

/-- **The pivot starts in the block of `c₋`**, at offset `h e_μ` (odd `L`; L31312–31318). -/
theorem torusBlockIndex_pivotLink_site (hL : Odd L) (c : LatticeLink (ι → ZMod N) ι) :
    torusBlockIndex L N (pivotLink L N c).site = c.site ∧
      torusBlockOffset L N (pivotLink L N c).site = pivotOffset L c.dir :=
  torusBlockIndex_torusBlockOffset_torusBlockCenter_add c.site (pivotOffset_mem hL c.dir)

/-- **The pivot ends in the block of `c₊ = c₋ + e_μ`**, at offset `-h e_μ` (odd `L`). -/
theorem torusBlockIndex_pivotLink_end (hL : Odd L) (c : LatticeLink (ι → ZMod N) ι) :
    torusBlockIndex L N ((pivotLink L N c).site + Pi.single c.dir 1) =
        c.site + Pi.single c.dir 1 ∧
      torusBlockOffset L N ((pivotLink L N c).site + Pi.single c.dir 1) =
        fun ν ↦ -pivotOffset L c.dir ν := by
  rw [pivotLink_end hL]
  refine torusBlockIndex_torusBlockOffset_torusBlockCenter_add _ fun ν ↦ ?_
  obtain ⟨h₀, h₁⟩ := pivotOffset_mem hL c.dir ν
  have hL0 := NeZero.pos L
  have h₂ : 0 ≤ pivotOffset L c.dir ν := by
    rw [pivotOffset_apply]
    split_ifs <;> omega
  have h₃ : pivotOffset L c.dir ν ≤ ((L / 2 : ℕ) : ℤ) := by
    rw [pivotOffset_apply]
    split_ifs <;> omega
  have h₄ : L / 2 < L := Nat.div_lt_self hL0 one_lt_two
  constructor <;> omega

/-- **Distinct coarse links have distinct pivots** (odd `L`). -/
theorem pivotLink_injective (hL : Odd L) : Function.Injective (pivotLink (ι := ι) L N) := by
  intro c c' h
  have h1 := (torusBlockIndex_pivotLink_site (N := N) hL c).1
  have h2 := (torusBlockIndex_pivotLink_site (N := N) hL c').1
  have hd : (pivotLink L N c).dir = (pivotLink L N c').dir := congrArg LatticeLink.dir h
  rw [h] at h1
  exact LatticeLink.ext (h1.symm.trans h2) hd

/-- **The pivots are the fine links starting at offset `h e_μ` in their own direction** (odd `L`):
the pivot of `⟨y, μ⟩` is the fine link `⟨x, μ⟩` with `x` in the block `y` at offset `h e_μ`. -/
theorem exists_pivotLink_eq_iff (hL : Odd L) (b : LatticeLink (ι → ZMod (L * N)) ι) :
    (∃ c, pivotLink L N c = b) ↔ torusBlockOffset L N b.site = pivotOffset L b.dir := by
  constructor
  · rintro ⟨c, rfl⟩
    exact (torusBlockIndex_pivotLink_site hL c).2
  · intro h
    refine ⟨⟨torusBlockIndex L N b.site, b.dir⟩, LatticeLink.ext ?_ rfl⟩
    have h' := torusBlockCenter_torusBlockIndex_add_torusBlockOffset (L := L) (N := N) b.site
    rw [h] at h'
    exact h'

variable [Fintype ι]

variable (L N) in
/-- **The pivots of all coarse links** of `(ℤ/N)^ι`, a finite set of links of `(ℤ/LN)^ι`
(L31323–31327; II-44, L38425–38427: `𝔛` is the nonpivot subset of the level-`k` bonds). -/
noncomputable def pivotLinks : Finset (LatticeLink (ι → ZMod (L * N)) ι) :=
  univ.image (pivotLink L N)

omit [NeZero L] in
theorem mem_pivotLinks {b : LatticeLink (ι → ZMod (L * N)) ι} :
    b ∈ pivotLinks L N ↔ ∃ c, pivotLink L N c = b := by
  simp [pivotLinks]

/-- **There is one pivot for each coarse link** (odd `L`). -/
theorem card_pivotLinks (hL : Odd L) :
    #(pivotLinks (ι := ι) L N) = Fintype.card (LatticeLink (ι → ZMod N) ι) := by
  rw [pivotLinks, card_image_of_injective _ (pivotLink_injective hL), card_univ]

end Geometry

/-! ### The one-step chart of the plain average -/

section Chart

open scoped Matrix.Norms.L2Operator
open NormedSpace

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}

variable (n) in
/-- The traceless part of a colour matrix as an element of `𝔰𝔩(n, ℂ)` (`tracelessPartCLM`). -/
noncomputable def toTraceless : Matrix n n ℂ →L[ℂ] tracelessSubmodule n :=
  (Matrix.tracelessPartCLM n).codRestrict _ fun a ↦
    LinearMap.mem_ker.2 (Matrix.trace_tracelessPartCLM a)

theorem coe_toTraceless (a : Matrix n n ℂ) :
    (toTraceless n a : Matrix n n ℂ) = Matrix.tracelessPartCLM n a :=
  rfl

variable (L N) in
/-- **The one-step logarithm chart** `f_V(B)(c) = (1/i) log [𝓜(e^{iB} V)(c) 𝓜(V)(c)⁻¹]`
(`Q̃_V`, YM3_main.tex L31347–31349; `f_V`, L38829–38831) of a complex level-`k` field `V` at the
plain average `𝓜` (the complex branch `complexBlockAverage`, L31341, I-27-78), `log` the
logarithmic series. On the source domain the logarithm is traceless; the value is read through
the traceless part (`toTraceless`), which is the identity there. -/
noncomputable def oneStepConstraint (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (B : Form ι n (ι → ZMod (L * N))) : Form ι n (ι → ZMod N) := fun c ↦
  toTraceless n ((-Complex.I) • seriesLog ℂ ((complexBlockAverage L N
      (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l) c *
    (complexBlockAverage L N V c)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))

/-- `f_V(0) = 0` (L38835). -/
@[simp]
theorem oneStepConstraint_zero (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) :
    oneStepConstraint L N V 0 = 0 := by
  funext c
  simp [oneStepConstraint, expUnit_zero]

variable (L N) in
/-- **The relative block average** `W_c(B) = 𝓜(e^{iB} V)(c) 𝓜(V)(c)⁻¹` (L31347–31349, L38829–38831)
whose logarithmic series is the chart `f_V(B)(c)` (`oneStepConstraint_apply`). -/
noncomputable def oneStepRatio (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (B : Form ι n (ι → ZMod (L * N))) (c : LatticeLink (ι → ZMod N) ι) : (Matrix n n ℂ)ˣ :=
  complexBlockAverage L N (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l) c *
    (complexBlockAverage L N V c)⁻¹

theorem oneStepConstraint_apply (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (B : Form ι n (ι → ZMod (L * N))) (c : LatticeLink (ι → ZMod N) ι) :
    oneStepConstraint L N V B c =
      toTraceless n ((-Complex.I) • seriesLog ℂ (oneStepRatio L N V B c : Matrix n n ℂ)) :=
  rfl

/-- **The traceless part is the identity on the source domain** (coordinator ruling R2-2): for at
most three colours, if the relative block average `W = 𝓜(e^{iB} V)(c) 𝓜(V)(c)⁻¹` has determinant
one and `‖W - 1‖ < 1`, the chart is the printed `(1/i) log W` (L31347–31349): `log W` is traceless
(`Matrix.trace_seriesLog_eq_zero_of_det_eq_one`). -/
theorem coe_oneStepConstraint_of_det_eq_one
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (B : Form ι n (ι → ZMod (L * N)))
    (c : LatticeLink (ι → ZMod N) ι) (hW : ‖(oneStepRatio L N V B c : Matrix n n ℂ) - 1‖ < 1)
    (hdet : (oneStepRatio L N V B c : Matrix n n ℂ).det = 1) (hn : Fintype.card n < 4) :
    (oneStepConstraint L N V B c : Matrix n n ℂ) =
      (-Complex.I) • seriesLog ℂ (oneStepRatio L N V B c : Matrix n n ℂ) := by
  rw [oneStepConstraint_apply, coe_toTraceless, Matrix.tracelessPartCLM_of_trace_eq_zero]
  rw [Matrix.trace_smul, Matrix.trace_seriesLog_eq_zero_of_det_eq_one hW hdet hn, smul_zero]

variable [NeZero L] [NeZero N]

variable (L N) in
/-- **The one-step derivative** `ℓ_V = f_V'(0)` (L38835), componentwise: `(ℓ_V B)(c)` is the
native complex derivative at `0` of the `c`-component `B ↦ f_V(B)(c)` of the chart, which reads `B`
on the double block `𝖯_c` only (`oneStepConstraint_congr`). The source's `ℓ_V`, `Q_V` and
`m_c(V) = κ_V(c)` are local (L31343–31351, L38835–38837): whether the chart is differentiable at
another coarse bond does not change `ℓ_V` at `c`. Where `f_V` is differentiable at `0`,
`ℓ_V = f_V'(0)` as a map of the whole torus (`oneStepDerivative_eq_fderiv`). -/
noncomputable def oneStepDerivative (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) :
    Form ι n (ι → ZMod (L * N)) →L[ℂ] Form ι n (ι → ZMod N) :=
  ContinuousLinearMap.pi fun c ↦ fderiv ℂ (fun B ↦ oneStepConstraint L N V B c) 0

omit [NeZero L] [NeZero N] in
theorem oneStepDerivative_apply (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (B : Form ι n (ι → ZMod (L * N))) (c : LatticeLink (ι → ZMod N) ι) :
    oneStepDerivative L N V B c = fderiv ℂ (fun B ↦ oneStepConstraint L N V B c) 0 B :=
  rfl

omit [NeZero L] [NeZero N] in
/-- **`ℓ_V` at one coarse bond**: where the `c`-component of the chart is differentiable at `0`,
its derivative there is the `c`-component of `ℓ_V`. -/
theorem hasFDerivAt_oneStepConstraint_apply
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {c : LatticeLink (ι → ZMod N) ι}
    (h : DifferentiableAt ℂ (fun B ↦ oneStepConstraint L N V B c) 0) :
    HasFDerivAt (fun B ↦ oneStepConstraint L N V B c)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦
        tracelessSubmodule n) c).comp (oneStepDerivative L N V)) 0 :=
  h.hasFDerivAt

/-- Where the chart is differentiable at `0`, `ℓ_V` is its derivative. -/
theorem hasFDerivAt_oneStepConstraint (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (h : DifferentiableAt ℂ (oneStepConstraint L N V) 0) :
    HasFDerivAt (oneStepConstraint L N V) (oneStepDerivative L N V) 0 :=
  hasFDerivAt_pi'.2 fun _ ↦ hasFDerivAt_oneStepConstraint_apply V (differentiableAt_pi.1 h _)

/-- Where the chart is differentiable at `0`, `ℓ_V = f_V'(0)` (L38835). -/
theorem oneStepDerivative_eq_fderiv (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (h : DifferentiableAt ℂ (oneStepConstraint L N V) 0) :
    oneStepDerivative L N V = fderiv ℂ (oneStepConstraint L N V) 0 :=
  (hasFDerivAt_oneStepConstraint V h).fderiv.symm

variable (L N) in
/-- **The one-step linear average** `Q_V = L⁻¹ ℓ_V` (L31343–31346: `ℓ_V = f_V'(0) = L Q_V`). -/
noncomputable def oneStepLinearAverage (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) :
    Form ι n (ι → ZMod (L * N)) →L[ℂ] Form ι n (ι → ZMod N) :=
  (L : ℂ)⁻¹ • oneStepDerivative L N V

/-- **The printed formula of `Q_V`** (L31343–31344): where the `c`-component of the chart is
differentiable at `0`, `Q_V B(c) = L⁻¹ d/dt|₀ f_V(tB)(c)`, i.e.
`(1/(iL)) d/dt|₀ log (𝓜(e^{itB} V)(c) 𝓜(V)(c)⁻¹)`. -/
theorem oneStepLinearAverage_apply (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    {c : LatticeLink (ι → ZMod N) ι}
    (h : DifferentiableAt ℂ (fun B ↦ oneStepConstraint L N V B c) 0)
    (B : Form ι n (ι → ZMod (L * N))) :
    oneStepLinearAverage L N V B c =
      (L : ℂ)⁻¹ • deriv (fun t : ℂ ↦ oneStepConstraint L N V (t • B) c) 0 := by
  have hB : HasDerivAt (fun t : ℂ ↦ t • B) B 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const B
  have h1 : HasFDerivAt (fun B ↦ oneStepConstraint L N V B c)
      (fderiv ℂ (fun B ↦ oneStepConstraint L N V B c) 0) ((0 : ℂ) • B) := by
    rw [zero_smul]
    exact h.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℂ ↦ oneStepConstraint L N V (t • B) c)
      (oneStepDerivative L N V B c) 0 := by
    have h := h1.comp_hasDerivAt (0 : ℂ) hB
    exact h
  rw [h2.deriv]
  rfl

variable (L N) in
/-- **The pivot coefficient** `m_c(V) = κ_V(c) = Q_V(δ_{b₀(c)} ·)(c)` (L31350–31351, L38837): the
coefficient of the pivot coordinate `B(b₀(c))` in `Q_V B(c)`, an endomorphism of `𝔰𝔩(n, ℂ)`. It is
read from the `c`-component of the chart alone (`pivotCoefficient_eq_fderiv`). -/
noncomputable def pivotCoefficient (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (c : LatticeLink (ι → ZMod N) ι) : tracelessSubmodule n →L[ℂ] tracelessSubmodule n :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦
      tracelessSubmodule n) c).comp ((oneStepLinearAverage L N V).comp
    (ContinuousLinearMap.single ℂ (fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦
      tracelessSubmodule n) (pivotLink L N c)))

omit [NeZero L] [NeZero N] in
/-- **The pivot coefficient is local**: `m_c(V) = L⁻¹ (d/dB|₀ f_V(B)(c)) δ_{b₀(c)}`, the derivative
of the `c`-component of the chart in the direction of the pivot coordinate (L31350–31351). -/
theorem pivotCoefficient_eq_fderiv (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (c : LatticeLink (ι → ZMod N) ι) :
    pivotCoefficient L N V c = (L : ℂ)⁻¹ • (fderiv ℂ (fun B ↦ oneStepConstraint L N V B c) 0).comp
      (ContinuousLinearMap.single ℂ (fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦
        tracelessSubmodule n) (pivotLink L N c)) :=
  ContinuousLinearMap.ext fun _ ↦ rfl

variable (L N) in
/-- **The pivot inverse** `H_V = (L m_c(V))⁻¹` (L38838), the native inverse in the ring of
endomorphisms (`0` where `L m_c(V)` is not invertible). -/
noncomputable def pivotInverse (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (c : LatticeLink (ι → ZMod N) ι) : tracelessSubmodule n →L[ℂ] tracelessSubmodule n :=
  Ring.inverse ((L : ℂ) • pivotCoefficient L N V c)

variable (L N) in
/-- **The right inverse** `𝗁_V D = ∑_c (H_V D(c)) δ_{b₀(c)}` of `ℓ_V` (L31355–31357, L38838; the
corrections assemble componentwise over the coarse bonds, L38904–38907): supported on the
pivots. -/
noncomputable def pivotRightInverse (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) :
    Form ι n (ι → ZMod N) →L[ℂ] Form ι n (ι → ZMod (L * N)) :=
  ∑ c, (ContinuousLinearMap.single ℂ (fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦
      tracelessSubmodule n) (pivotLink L N c)).comp ((pivotInverse L N V c).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦
      tracelessSubmodule n) c))

/-- `𝗁_V D` at the pivot of `c` is `H_V D(c)` (odd `L`). -/
theorem pivotRightInverse_apply_pivotLink (hL : Odd L)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (D : Form ι n (ι → ZMod N))
    (c : LatticeLink (ι → ZMod N) ι) :
    pivotRightInverse L N V D (pivotLink L N c) = pivotInverse L N V c (D c) := by
  simp only [pivotRightInverse, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
    ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'
    rw [Pi.single_eq_of_ne]
    exact fun h ↦ hc' (pivotLink_injective hL h.symm)
  · simp

omit [NeZero L] in
/-- `𝗁_V D` vanishes off the pivots. -/
theorem pivotRightInverse_apply_of_notMem
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (D : Form ι n (ι → ZMod N))
    {b : LatticeLink (ι → ZMod (L * N)) ι} (hb : b ∉ pivotLinks L N) :
    pivotRightInverse L N V D b = 0 := by
  simp only [pivotRightInverse, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
  refine Finset.sum_eq_zero fun c _ ↦ Pi.single_eq_of_ne (fun h ↦ hb ?_) _
  exact mem_pivotLinks.2 ⟨c, h.symm⟩

variable (ι n L N) in
/-- The fields on the nonpivot links of the fine torus, the free coordinates of a step
(L31323–31327, L31343–31344). -/
abbrev NonpivotField : Type _ :=
  {b : LatticeLink (ι → ZMod (L * N)) ι // b ∉ pivotLinks L N} → tracelessSubmodule n

variable (ι n L N) in
/-- The extension by zero `B̌ ↦ B̌⁰` of a nonpivot field (L31352–31353). -/
noncomputable def extendNonpivot : NonpivotField ι n L N →L[ℂ] Form ι n (ι → ZMod (L * N)) :=
  ContinuousLinearMap.pi fun b ↦ if h : b ∈ pivotLinks L N then 0 else
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ tracelessSubmodule n) ⟨b, h⟩

variable (L N) in
/-- **The elimination map** `𝖢_V` (L31350–31354): keep the nonpivot coordinates and set
`(𝖢_V B̌)(b₀(c)) = -κ_V(c)⁻¹ (Q_V B̌⁰)(c)`, written `𝖢_V B̌ = B̌⁰ - 𝗁_V ℓ_V B̌⁰`
(`H_V = (L κ_V)⁻¹`, `ℓ_V = L Q_V`). -/
noncomputable def pivotElimination (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) :
    NonpivotField ι n L N →L[ℂ] Form ι n (ι → ZMod (L * N)) :=
  extendNonpivot ι n L N -
    (pivotRightInverse L N V).comp ((oneStepDerivative L N V).comp (extendNonpivot ι n L N))

omit [NeZero L] in
/-- `𝖢_V` keeps the nonpivot coordinates. -/
theorem pivotElimination_apply_nonpivot
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (B : NonpivotField ι n L N)
    (b : {b : LatticeLink (ι → ZMod (L * N)) ι // b ∉ pivotLinks L N}) :
    pivotElimination L N V B b = B b := by
  simp only [pivotElimination, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    Pi.sub_apply, pivotRightInverse_apply_of_notMem V _ b.2, sub_zero]
  simp [extendNonpivot, b.2]

/-- `𝖢_V` at the pivot of `c` is `-H_V (ℓ_V B̌⁰)(c)` (odd `L`). -/
theorem pivotElimination_apply_pivotLink (hL : Odd L)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (B : NonpivotField ι n L N)
    (c : LatticeLink (ι → ZMod N) ι) :
    pivotElimination L N V B (pivotLink L N c) =
      -pivotInverse L N V c (oneStepDerivative L N V (extendNonpivot ι n L N B) c) := by
  have hp : pivotLink L N c ∈ pivotLinks L N := mem_pivotLinks.2 ⟨c, rfl⟩
  simp only [pivotElimination, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    Pi.sub_apply, pivotRightInverse_apply_pivotLink hL]
  simp [extendNonpivot, hp]

end Chart

/-! ### The pivot correction and the pivot chart -/

section PivotCorrection

open scoped Matrix.Norms.L2Operator
open Filter

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

variable (L N) in
/-- **The quadratic remainder** `R_V = f_V - ℓ_V` (L38835). -/
noncomputable def oneStepRemainder (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (B : Form ι n (ι → ZMod (L * N))) : Form ι n (ι → ZMod N) :=
  oneStepConstraint L N V B - oneStepDerivative L N V B

variable (L N) in
/-- **The iterates of the pivot correction** `D₀ = 0`, `D_{n+1} = R_V(B₀ - 𝗁_V D_n)` (the
zero-start iteration of `D = R_V(B₀ - 𝗁_V D)`, L38860–38862, L38886–38888). -/
noncomputable def pivotCorrectionIterate
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (B₀ : Form ι n (ι → ZMod (L * N))) :
    ℕ → Form ι n (ι → ZMod N)
  | 0 => 0
  | m + 1 => oneStepRemainder L N V (B₀ - pivotRightInverse L N V (pivotCorrectionIterate V B₀ m))

variable (L N) in
/-- **The pivot correction** `𝖣_V(B₀)`, the limit of the iterates from zero (L38886–38888), taken
componentwise: `𝖣_V(B₀)(c)` is the limit of the `c`-components, whatever the iterates do at other
coarse bonds. Its convergence on `sup |B₀| < r₃` under the hypotheses of II-41-50 is
`pivotCorrection_bounds` (PivotChartAnalytic). -/
noncomputable def pivotCorrection (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (B₀ : Form ι n (ι → ZMod (L * N))) : Form ι n (ι → ZMod N) := fun c ↦
  limUnder atTop fun m ↦ pivotCorrectionIterate L N V B₀ m c

variable (L N) in
/-- **The pivot chart** `ψ^lin_V(B₀) = B₀ - 𝗁_V 𝖣_V(B₀)` (II-41-53, L38889–38890): the nonpivot
coordinates stay free and `f_V(ψ^lin_V(B₀)) = ℓ_V B₀` under the hypotheses of II-41-50
(`pivotCorrection_bounds`, PivotChartAnalytic). -/
noncomputable def pivotChart (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (B₀ : Form ι n (ι → ZMod (L * N))) : Form ι n (ι → ZMod (L * N)) :=
  B₀ - pivotRightInverse L N V (pivotCorrection L N V B₀)

variable (L N) in
/-- **The pivot Jacobian correction** `𝖭_V(B₀) = H_V ∂_{B₀(b₀(c))} 𝖣_V(B₀)` at the coarse bond
`c` (II-41-54, L38899–38901), the derivative of `𝖣_V(B₀)(c)` in the pivot coordinate. -/
noncomputable def pivotJacobianCorrection
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (B₀ : Form ι n (ι → ZMod (L * N)))
    (c : LatticeLink (ι → ZMod N) ι) : tracelessSubmodule n →L[ℂ] tracelessSubmodule n :=
  (pivotInverse L N V c).comp (fderiv ℂ (fun X : tracelessSubmodule n ↦
    pivotCorrection L N V (Function.update B₀ (pivotLink L N c) X) c) (B₀ (pivotLink L N c)))

omit [NeZero L] in
/-- At `B₀ = 0` every iterate vanishes. -/
@[simp]
theorem pivotCorrectionIterate_zero (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (m : ℕ) : pivotCorrectionIterate L N V 0 m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [pivotCorrectionIterate, ih, oneStepRemainder]

omit [NeZero L] in
/-- **Witness**: `𝖣_V(0) = 0` and `ψ^lin_V(0) = 0`. -/
theorem pivotCorrection_zero (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) :
    pivotCorrection L N V 0 = 0 ∧ pivotChart L N V 0 = 0 := by
  have h : pivotCorrection L N V 0 = 0 := by
    funext c
    unfold pivotCorrection
    simp only [pivotCorrectionIterate_zero, Pi.zero_apply]
    exact tendsto_const_nhds.limUnder_eq
  exact ⟨h, by simp [pivotChart, h]⟩

variable (L N) in
/-- **The double block** `𝖯_c` of a coarse bond `c` (L966–967): the fine links both of whose end
points lie in the blocks `B(c₋) ∪ B(c₊)`. (At `N = towerSize L N' m` it is `determiningLinks`
at `k = 1`.) -/
noncomputable def doubleBlockLinks (c : LatticeLink (ι → ZMod N) ι) :
    Finset (LatticeLink (ι → ZMod (L * N)) ι) := by
  classical
  exact Finset.univ.filter fun b ↦
    (torusBlockIndex L N b.site = c.site ∨
      torusBlockIndex L N b.site = c.site + Pi.single c.dir 1) ∧
    (torusBlockIndex L N (b.site + Pi.single b.dir 1) = c.site ∨
      torusBlockIndex L N (b.site + Pi.single b.dir 1) = c.site + Pi.single c.dir 1)

variable (L N) in
/-- The restriction `𝒜 ↦ 𝒜_c` of a nonpivot field to the nonpivot bonds of `𝖯_c`, extended by
zero (II-41-33, L38948). -/
noncomputable def restrictDoubleBlock (c : LatticeLink (ι → ZMod N) ι) :
    NonpivotField ι n L N →L[ℂ] NonpivotField ι n L N := by
  classical
  exact ContinuousLinearMap.pi fun b ↦ if b.1 ∈ doubleBlockLinks L N c then
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ tracelessSubmodule n) b else 0

variable (L N) in
/-- **The pivot value** `β_c(P, 𝒜) = ψ^lin_V(𝖢_V 𝒜_c)(b₀(c))` (II-41-33/34, L38947–38953), at the
block field `V` of `P`. -/
noncomputable def pivotValue (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (𝒜 : NonpivotField ι n L N) (c : LatticeLink (ι → ZMod N) ι) : tracelessSubmodule n :=
  pivotChart L N V (pivotElimination L N V (restrictDoubleBlock L N c 𝒜)) (pivotLink L N c)

variable (L N) in
/-- **The pivot Jacobian** `𝖩𝖻_c(P, 𝒜) = 𝖭_V(𝖢_V 𝒜_c)` (II-41-33/34, L38947–38953). -/
noncomputable def pivotJacobian (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (𝒜 : NonpivotField ι n L N) (c : LatticeLink (ι → ZMod N) ι) :
    tracelessSubmodule n →L[ℂ] tracelessSubmodule n :=
  pivotJacobianCorrection L N V (pivotElimination L N V (restrictDoubleBlock L N c 𝒜)) c

/-- **Witness**: `β_c(P, 0) = 0`. -/
theorem pivotValue_zero (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (c : LatticeLink (ι → ZMod N) ι) : pivotValue L N V 0 c = 0 := by
  simp [pivotValue, (pivotCorrection_zero V).2]

variable (L N) in
/-- **The pivot completion** `B′` of a nonpivot field (II-41-40, L39084): `𝒜` on the nonpivot bonds
and the pivot value `β_c(P, 𝒜)` at the pivot `b₀(c)` of every coarse bond. -/
noncomputable def pivotCompletion (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (𝒜 : NonpivotField ι n L N) : Form ι n (ι → ZMod (L * N)) :=
  extendNonpivot ι n L N 𝒜 + ∑ c, Pi.single (pivotLink L N c) (pivotValue L N V 𝒜 c)

/-- `B′` is `𝒜` on the nonpivot bonds. -/
theorem pivotCompletion_apply_nonpivot (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (𝒜 : NonpivotField ι n L N)
    (b : {b : LatticeLink (ι → ZMod (L * N)) ι // b ∉ pivotLinks L N}) :
    pivotCompletion L N V 𝒜 b = 𝒜 b := by
  have h0 (c : LatticeLink (ι → ZMod N) ι) :
      (Pi.single (pivotLink L N c) (pivotValue L N V 𝒜 c) : Form ι n (ι → ZMod (L * N))) b.1 =
        0 :=
    Pi.single_eq_of_ne (fun h ↦ b.2 (mem_pivotLinks.2 ⟨c, h.symm⟩)) _
  simp only [pivotCompletion, Pi.add_apply, Finset.sum_apply, h0, Finset.sum_const_zero, add_zero]
  simp [extendNonpivot, b.2]

/-- `B′` at the pivot of `c` is `β_c(P, 𝒜)` (odd `L`). -/
theorem pivotCompletion_apply_pivotLink (hL : Odd L)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (𝒜 : NonpivotField ι n L N)
    (c : LatticeLink (ι → ZMod N) ι) :
    pivotCompletion L N V 𝒜 (pivotLink L N c) = pivotValue L N V 𝒜 c := by
  have hp : pivotLink L N c ∈ pivotLinks L N := mem_pivotLinks.2 ⟨c, rfl⟩
  have hs : (∑ c', (Pi.single (pivotLink L N c') (pivotValue L N V 𝒜 c') :
      Form ι n (ι → ZMod (L * N)))) (pivotLink L N c) = pivotValue L N V 𝒜 c := by
    rw [Finset.sum_apply, Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'
      rw [Pi.single_eq_of_ne]
      exact fun h ↦ hc' (pivotLink_injective hL h.symm)
    · simp
  rw [pivotCompletion, Pi.add_apply, hs]
  simp [extendNonpivot, hp]

/-- **Witness**: `B′ = 0` at `𝒜 = 0`. -/
@[simp]
theorem pivotCompletion_zero (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) :
    pivotCompletion L N V 0 = 0 := by
  simp [pivotCompletion, pivotValue_zero]

end PivotCorrection

/-! ### The identities `ℓ_V 𝗁_V = 1` and `Q_V 𝖢_V = 0` -/

section Identities

open scoped Matrix.Norms.L2Operator

/-- On a torus of side `N ≥ 3`: if `y′` is `y` or `y + e_μ`, and `y′ + e_{μ′}` is `y` or `y + e_μ`,
then `y′ = y` and `μ′ = μ` (a bond with both end points in two adjacent blocks along `μ` starting
in the first is the bond along `μ`). -/
theorem eq_of_mem_link_ends {ι : Type*} [DecidableEq ι] {N : ℕ} (hN : 3 ≤ N)
    {y y' : ι → ZMod N} {μ μ' : ι} (h1 : y' = y ∨ y' = y + Pi.single μ 1)
    (h2 : y' + Pi.single μ' 1 = y ∨ y' + Pi.single μ' 1 = y + Pi.single μ 1) :
    y' = y ∧ μ' = μ := by
  have one : (1 : ZMod N) ≠ 0 := fun h ↦ by
    have h' := (ZMod.natCast_eq_zero_iff 1 N).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd one_pos h'
    omega
  have two : (2 : ZMod N) ≠ 0 := fun h ↦ by
    have h' := (ZMod.natCast_eq_zero_iff 2 N).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd two_pos h'
    omega
  have e1 (ν : ι) : (Pi.single ν (1 : ZMod N) : ι → ZMod N) ≠ 0 := fun h ↦
    one (by simpa using congrFun h ν)
  have e2 (ν ν' : ι) : (Pi.single ν (1 : ZMod N) + Pi.single ν' 1 : ι → ZMod N) ≠ 0 := by
    intro h
    have h' := congrFun h ν
    by_cases hν : ν' = ν
    · subst hν
      exact two (by simpa [one_add_one_eq_two] using h')
    · exact one (by simpa [Pi.single_apply, Ne.symm hν] using h')
  have e3 (ν ν' : ι) (h : (Pi.single ν' (1 : ZMod N) : ι → ZMod N) = Pi.single ν 1) : ν' = ν := by
    by_contra hν
    exact one (by simpa [Pi.single_apply, hν] using congrFun h ν')
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
  · exact absurd (add_eq_left.1 h2) (e1 μ')
  · exact ⟨rfl, e3 μ μ' (add_left_cancel h2)⟩
  · rw [add_assoc] at h2
    exact absurd (add_eq_left.1 h2) (e2 μ μ')
  · exact absurd (add_eq_left.1 h2) (e1 μ')

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

theorem mem_doubleBlockLinks {c : LatticeLink (ι → ZMod N) ι}
    {b : LatticeLink (ι → ZMod (L * N)) ι} :
    b ∈ doubleBlockLinks L N c ↔
      (torusBlockIndex L N b.site = c.site ∨
        torusBlockIndex L N b.site = c.site + Pi.single c.dir 1) ∧
      (torusBlockIndex L N (b.site + Pi.single b.dir 1) = c.site ∨
        torusBlockIndex L N (b.site + Pi.single b.dir 1) = c.site + Pi.single c.dir 1) := by
  simp [doubleBlockLinks]

/-- **On a torus of side `N ≥ 3` the pivot of another coarse bond is not in the double block**
`𝖯_c` (odd `L`): it starts in the block of `c′₋` and ends in the block of `c′₊`. -/
theorem pivotLink_notMem_doubleBlockLinks (hL : Odd L) (hN : 3 ≤ N)
    {c c' : LatticeLink (ι → ZMod N) ι} (h : c' ≠ c) :
    pivotLink L N c' ∉ doubleBlockLinks L N c := by
  intro hmem
  rw [mem_doubleBlockLinks] at hmem
  have e1 := (torusBlockIndex_pivotLink_site (N := N) hL c').1
  have e2 : torusBlockIndex L N ((pivotLink L N c').site + Pi.single (pivotLink L N c').dir 1) =
      c'.site + Pi.single c'.dir 1 := (torusBlockIndex_pivotLink_end hL c').1
  rw [e1, e2] at hmem
  obtain ⟨hs, hd⟩ := eq_of_mem_link_ends hN hmem.1 hmem.2
  exact h (LatticeLink.ext hs hd)

/-- **Locality of the one-step chart**: `f_V(B)(c)` reads `B` only on the double block `𝖯_c` (the
plain average on `c` reads only `𝖯_c`, I-3-55, `complexBlockAverage_congr`). -/
theorem oneStepConstraint_congr (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    {B B' : Form ι n (ι → ZMod (L * N))} {c : LatticeLink (ι → ZMod N) ι}
    (h : ∀ l ∈ doubleBlockLinks L N c, B l = B' l) :
    oneStepConstraint L N V B c = oneStepConstraint L N V B' c := by
  have e : complexBlockAverage L N (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l) c =
      complexBlockAverage L N (fun l ↦ expUnit (Complex.I • (B' l : Matrix n n ℂ)) * V l) c :=
    complexBlockAverage_congr fun l h₁ h₂ ↦ by rw [h l (mem_doubleBlockLinks.2 ⟨h₁, h₂⟩)]
  simp only [oneStepConstraint]
  rw [e]

/-- **`ℓ_V` is local**: `(ℓ_V v)(c) = 0` when `v` vanishes on `𝖯_c`. -/
theorem oneStepDerivative_apply_eq_zero (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    {v : Form ι n (ι → ZMod (L * N))} {c : LatticeLink (ι → ZMod N) ι}
    (hv : ∀ l ∈ doubleBlockLinks L N c, v l = 0) :
    oneStepDerivative L N V v c = 0 := by
  rw [oneStepDerivative_apply]
  by_cases hd : DifferentiableAt ℂ (fun B ↦ oneStepConstraint L N V B c) 0
  · have hB : HasDerivAt (fun t : ℂ ↦ t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
    have h1 : HasFDerivAt (fun B ↦ oneStepConstraint L N V B c)
        (fderiv ℂ (fun B ↦ oneStepConstraint L N V B c) 0) ((0 : ℂ) • v) := by
      rw [zero_smul]
      exact hd.hasFDerivAt
    have h2 : HasDerivAt (fun t : ℂ ↦ oneStepConstraint L N V (t • v) c)
        (fderiv ℂ (fun B ↦ oneStepConstraint L N V B c) 0 v) 0 := by
      have h := h1.comp_hasDerivAt (0 : ℂ) hB
      exact h
    have h3 : (fun t : ℂ ↦ oneStepConstraint L N V (t • v) c) = fun _ ↦ 0 := by
      funext t
      rw [oneStepConstraint_congr V (B' := 0) fun l hl ↦ by simp [hv l hl], oneStepConstraint_zero]
      rfl
    rw [h3] at h2
    exact h2.unique (hasDerivAt_const 0 0)
  · rw [fderiv_zero_of_not_differentiableAt hd, _root_.zero_apply]

omit [NeZero N] in
/-- `L m_c(V) X = (ℓ_V (δ_{b₀(c)} X))(c)` (L38836–38837: `ℓ_V = L Q_V`,
`m_c = Q_V(δ_{b₀(c)} ·)`). -/
theorem smul_pivotCoefficient_apply (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (c : LatticeLink (ι → ZMod N) ι) (X : tracelessSubmodule n) :
    ((L : ℂ) • pivotCoefficient L N V c) X =
      oneStepDerivative L N V (Pi.single (pivotLink L N c) X) c := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  simp only [_root_.smul_apply, pivotCoefficient, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply, oneStepLinearAverage,
    Pi.smul_apply, smul_smul, mul_inv_cancel₀ hL, one_smul]

/-- `(ℓ_V 𝗁_V D)(c) = D(c)` at every coarse bond `c` where `L m_c(V)` is invertible (see
`oneStepDerivative_comp_pivotRightInverse`). -/
theorem oneStepDerivative_pivotRightInverse_apply (hL : Odd L) (hN : 3 ≤ N)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {c : LatticeLink (ι → ZMod N) ι}
    (hm : IsUnit ((L : ℂ) • pivotCoefficient L N V c)) (D : Form ι n (ι → ZMod N)) :
    oneStepDerivative L N V (pivotRightInverse L N V D) c = D c := by
  have hD : pivotRightInverse L N V D = ∑ c', (Pi.single (pivotLink L N c')
      (pivotInverse L N V c' (D c')) : Form ι n (ι → ZMod (L * N))) := by
    simp only [pivotRightInverse, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
      ContinuousLinearMap.proj_apply]
  rw [hD, map_sum, Finset.sum_apply, Finset.sum_eq_single c]
  · rw [← smul_pivotCoefficient_apply, pivotInverse]
    exact congrArg (fun T : tracelessSubmodule n →L[ℂ] tracelessSubmodule n ↦ T (D c))
      (Ring.mul_inverse_cancel _ hm)
  · intro c' _ hc'
    refine oneStepDerivative_apply_eq_zero V fun l hl ↦ Pi.single_eq_of_ne ?_ _
    rintro rfl
    exact pivotLink_notMem_doubleBlockLinks hL hN hc' hl
  · simp

/-- **`ℓ_V 𝗁_V = 1`** (II-41-50, L38842), on a torus of side `N ≥ 3` (for `N = 2` the pivot of the
bond `c₊ → c₋` lies in `𝖯_c`), where every `L m_c(V)` is invertible (the source domain:
`|H_V| ≤ 2L²`, II-41-50). -/
theorem oneStepDerivative_comp_pivotRightInverse (hL : Odd L) (hN : 3 ≤ N)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (hm : ∀ c, IsUnit ((L : ℂ) • pivotCoefficient L N V c)) :
    (oneStepDerivative L N V).comp (pivotRightInverse L N V) = ContinuousLinearMap.id ℂ _ :=
  ContinuousLinearMap.ext fun D ↦ funext fun c ↦
    oneStepDerivative_pivotRightInverse_apply hL hN V (hm c) D

/-- **`Q_V 𝖢_V = 0`** (L31357), under the hypotheses of `ℓ_V 𝗁_V = 1`. -/
theorem oneStepLinearAverage_comp_pivotElimination (hL : Odd L) (hN : 3 ≤ N)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (hm : ∀ c, IsUnit ((L : ℂ) • pivotCoefficient L N V c)) :
    (oneStepLinearAverage L N V).comp (pivotElimination L N V) = 0 := by
  refine ContinuousLinearMap.ext fun B ↦ ?_
  have h : oneStepDerivative L N V (pivotRightInverse L N V
      (oneStepDerivative L N V (extendNonpivot ι n L N B))) =
      oneStepDerivative L N V (extendNonpivot ι n L N B) :=
    funext fun c ↦ oneStepDerivative_pivotRightInverse_apply hL hN V (hm c) _
  simp only [ContinuousLinearMap.comp_apply, oneStepLinearAverage, pivotElimination,
    _root_.sub_apply, _root_.smul_apply, map_sub, h, sub_self, _root_.zero_apply]

end Identities

/-! ### The pivot correction as the fixed point of the source contraction -/

section FixedPoint

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

open scoped Matrix.Norms.L2Operator

omit [NeZero L] in
/-- **The pivot correction is the fixed point of the source contraction** (reduction of
II-41-43, L38870–38879): if `F D = R_V(B₀ - 𝗁_V D)` maps the closed ball `‖D‖ ≤ ρ` into itself
and is `K`-Lipschitz on it with `K < 1` (the source has `ρ = ρ₃` and `K = 1/2` for
`sup |B₀| < r₃`: `pivotCorrection_contraction`, PivotChartAnalytic), the zero-start iterates
converge to `𝖣_V(B₀)`, which lies in the ball and solves `𝖣_V(B₀) = R_V(B₀ - 𝗁_V 𝖣_V(B₀))`. -/
theorem pivotCorrection_eq_oneStepRemainder
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (B₀ : Form ι n (ι → ZMod (L * N)))
    {ρ : ℝ} (hρ : 0 ≤ ρ) {K : NNReal} (hK : K < 1)
    (hmaps : Set.MapsTo (fun D ↦ oneStepRemainder L N V (B₀ - pivotRightInverse L N V D))
      (Metric.closedBall 0 ρ) (Metric.closedBall 0 ρ))
    (hlip : LipschitzOnWith K (fun D ↦ oneStepRemainder L N V (B₀ - pivotRightInverse L N V D))
      (Metric.closedBall 0 ρ)) :
    Filter.Tendsto (pivotCorrectionIterate L N V B₀) Filter.atTop
        (nhds (pivotCorrection L N V B₀)) ∧
      pivotCorrection L N V B₀ ∈ Metric.closedBall 0 ρ ∧
      pivotCorrection L N V B₀ =
        oneStepRemainder L N V (B₀ - pivotRightInverse L N V (pivotCorrection L N V B₀)) := by
  set F := fun D ↦ oneStepRemainder L N V (B₀ - pivotRightInverse L N V D) with hF
  obtain ⟨y, hy, hfix, -, -, hlim⟩ := hlip.exists_unique_isFixedPt_of_mapsTo hK
    Metric.isClosed_closedBall.isComplete hmaps (Metric.mem_closedBall_self hρ)
  have hit : pivotCorrectionIterate L N V B₀ = fun m ↦ F^[m] 0 := by
    funext m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ← ih]; rfl
  have hD : pivotCorrection L N V B₀ = y := by
    funext c
    rw [pivotCorrection, hit]
    exact (tendsto_pi_nhds.1 hlim c).limUnder_eq
  rw [hit, hD]
  exact ⟨hlim, hy, Eq.symm hfix⟩

/-- **The pivot chart solves the constraint** `f_V(ψ^lin_V(B₀)) = ℓ_V B₀` (II-41-53, L38886–38890;
reduction): under the contraction hypotheses of `pivotCorrection_eq_oneStepRemainder` and those of
`ℓ_V 𝗁_V = 1` (odd `L`, `N ≥ 3`, every `L m_c(V)` invertible). -/
theorem oneStepConstraint_pivotChart (hL : Odd L) (hN : 3 ≤ N)
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (hm : ∀ c, IsUnit ((L : ℂ) • pivotCoefficient L N V c)) (B₀ : Form ι n (ι → ZMod (L * N)))
    {ρ : ℝ} (hρ : 0 ≤ ρ) {K : NNReal} (hK : K < 1)
    (hmaps : Set.MapsTo (fun D ↦ oneStepRemainder L N V (B₀ - pivotRightInverse L N V D))
      (Metric.closedBall 0 ρ) (Metric.closedBall 0 ρ))
    (hlip : LipschitzOnWith K (fun D ↦ oneStepRemainder L N V (B₀ - pivotRightInverse L N V D))
      (Metric.closedBall 0 ρ)) :
    oneStepConstraint L N V (pivotChart L N V B₀) = oneStepDerivative L N V B₀ := by
  have hfix := (pivotCorrection_eq_oneStepRemainder V B₀ hρ hK hmaps hlip).2.2
  have h1 : oneStepDerivative L N V (pivotRightInverse L N V (pivotCorrection L N V B₀)) =
      pivotCorrection L N V B₀ :=
    funext fun c ↦ oneStepDerivative_pivotRightInverse_apply hL hN V (hm c) _
  rw [oneStepRemainder, map_sub, h1] at hfix
  rw [pivotChart]
  set D := pivotCorrection L N V B₀
  set a := oneStepConstraint L N V (B₀ - pivotRightInverse L N V D)
  calc a = a - (oneStepDerivative L N V B₀ - D) + (oneStepDerivative L N V B₀ - D) := by abel
    _ = D + (oneStepDerivative L N V B₀ - D) := by rw [← hfix]
    _ = oneStepDerivative L N V B₀ := by abel

end FixedPoint

end LatticeGauge.LargeField
