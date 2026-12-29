/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BalabanRepresentation
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.RegularPair
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Hypercubic
public import GibbsMeasure.Model.LatticeGauge.LargeField.SchwarzExponent
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalPolarization

/-!
# The polarisation kernel of one step through the `SU(N)` background field

The kernel `polarizationKernel` of `BalabanRepresentation.lean` ([CA] (4.2:eq-increment-1),
(4.2:eq-increment-2); CMP 109 (1.20)) is the second variation of a functional `F` of the finest
fields at the minimal configurations of the two-link block field
`exp (i (s δ_{(u,0)} + t δ_{(0,1)}) a₀)`, divided by `⟨a₀, a₀⟩`. For one averaging step
(`p = m + 1`) it is read through the background-field chart of `SU(N)`
(`polarizationKernel_succ_eq_re_polarization`): if `F` is invariant under the gauge
transformations equal to `1` at the block centres on the gauge orbits of the selected backgrounds
near the flat field and has an analytic extension `E` in the logarithmic coordinates near the flat
field, then
`polarizationKernel ε₀ _ F u = Re Π(⟨u, 0⟩, a₀; ⟨0, 1⟩, a₀) / ⟨a₀, a₀⟩`, `Π` the polarisation
tensor of `specialUnitaryChartComp ψ E` (`ψ = specialUnitaryBackgroundField`). With a coefficient
`π` of `Π` (`IsSpecialUnitaryBackgroundFieldChart.exists_isPolarizationKernel`, a polarisation
kernel) it is `Re (π_{01}(u) tr (a₀ a₀)) / ⟨a₀, a₀⟩` (`polarizationKernel_succ_eq_coeff`); for
`N = 2` the coefficient is that of the `U(2)` chart (`polarizationKernel_succ_eq_coeff_of_two`,
`IsSpecialUnitaryBackgroundFieldChart.coeff_eq_of_card_eq_two`): one kernel.

**Inputs.** The minimal configurations of one step near the flat field are the gauge orbit of the
selected background (`eventually_isMinimalConfiguration_levelAverage_one_iff`); the level index
`m + (p - m)` of `atMinimalConfiguration` is read at `p = m + 1` once
(`atMinimalConfiguration_succ`); the two-link field is `expI` of a linear family
(`twoLinkField_eq_expI`, `Matrix.specialUnitaryGroup.expTracelessPart_eq_expI`).

**The level terms of a representation.** The terms `E^{(j)}` read by `couplingKernelOnTorus`
have these properties as soon as they satisfy the conclusions of CMP 109 Theorem 3 that
`IsBalabanRepresentation` reads (analyticity and `SL(N, ℂ)` gauge invariance (1.19) on the
regularity domains with positive constants): the extension is the term sum in logarithmic
coordinates `EffectiveActionData.termSumAtExp` (`Z ↦ E^{(j)}(g, exp (i Z₀), 𝐉(exp (i Z₀)))`, the
holomorphic current `current`), analytic at `0` (`EffectiveActionData.analyticAt_termSumAtExp`),
and the gauge invariance holds on the orbits of the selected backgrounds whose real pairs lie in
the domains (`eventually_termSum_gaugeTransform_selectedBackground`); together
`termSum_gaugeTransform_and_analyticExtension`. Hence at `p = m + 1` the coupling kernel of the
first level is `Re (π_{01}(u) tr (a₀ a₀)) / ⟨a₀, a₀⟩` on any domains containing the flat pair and
the selected backgrounds near the flat field (`couplingKernelOnTorus_one_eq_of_mem`), in particular
on the regularity domains (`couplingKernelOnTorus_one_eq`,
`eventually_isAdmissibleAt_selectedBackground_regularDomains`; for `N = 2` the `U(2)` coefficient,
`couplingKernelOnTorus_one_eq_of_two`). For a representation, on Bałaban's domains, the selected
backgrounds near the flat field are admissible as soon as the regular pairs at smaller radii lie
in the domains (CMP 109 p. 262, `BalabanParameters.RegularPairsInDomains`):
`IsBalabanRepresentation.couplingKernelOnTorus_one_eq`. They are also admissible as soon as the
minimal configurations of one step are (`eventually_isAdmissibleAt_selectedBackground_of_minimal`,
`isAdmissibleAt_of_isMinimalConfiguration_succ`); that the minimal configurations lie in the
domains is a conjunct of `LargeField.SmallFieldStepOnDomains`.

**Witness.** The clause is satisfied by the Wilson action: `EffectiveActionData.wilsonLevelOne`,
whose only level-1 term is the holomorphic Wilson action `∑_p (1 - (tr 𝐔(∂p) + tr 𝐔(∂p)⁻¹) / 2N)`,
is analytic in the twist coordinates, `G^c`-gauge invariant and lattice symmetric on all domains
(`EffectiveActionData.wilsonLevelOne_clause`), and equals the normalised Wilson action at the real
pairs (`EffectiveActionData.termSum_wilsonLevelOne_realPair`). The analyticity is proved in any
C⋆-algebra for an energy `φ(u, u⁻¹)` with `φ` analytic (`analyticAt_pairPlaquetteAction_pairTwist`)
and specialised to `SU(N)` (`analyticAt_pairPlaquetteAction_matrixWilsonEnergyC`).

**Not here.** Several steps (`p - m ≥ 2`: the minimisers `U_k(V)` of CMP 102b, register HT-C),
so the levels `j ≥ 2` of `couplingKernelOnTorus`, the limit of the torus, and the existence of the
coefficient `π` for the level terms (`exists_isPolarizationKernel` reads the gauge invariance near
the flat field in all directions and the lattice symmetries).

**One theorem over the one-step maps.** The one-step statements hold for one-step maps `T` and a
coarse constraint `G` with the hypotheses of `LargeField.eventually_selectedBackground_isMin` at
the level (`polarizationKernel_succ_eq_re_polarization`, `polarizationKernel_succ_eq_coeff`,
`couplingKernelOnTorus_one_eq_of_mem`, `couplingKernelOnTorus_one_eq`,
`eventually_isAdmissibleAt_selectedBackground_of_minimal`,
`IsBalabanRepresentation.couplingKernelOnTorus_one_eq`): at the default (0.4) by
`minimumHypotheses_torusSpecialUnitaryBlockAverageMap`, at [CA]'s map `𝓜`
(`torusSpecialUnitaryExtendedBlockAverageMap`, the symmetrised average (0.12) on the small-field
sets `S_c`) with the constraint (0.12) by `eventually_minimumHypotheses_extendedBlockAverageMap`:
`polarizationKernel_succ_eq_coeff_extendedBlockAverageMap`,
`IsBalabanRepresentation.couplingKernelOnTorus_one_eq_extendedBlockAverageMap`, for one tolerance
pair `(r, ε)` of `𝓜` at every level (uniform in the volume). The `N = 2` statements
(`polarizationKernel_succ_eq_coeff_of_two`, `couplingKernelOnTorus_one_eq_of_two`) are at (0.4)
only: the `U(2)` chart is that of the constraint (0.4).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

/-- The exponential of the traceless part of a Hermitian matrix is `expI` of it. -/
theorem Matrix.specialUnitaryGroup.expTracelessPart_eq_expI {n : Type*} [Fintype n]
    [DecidableEq n] (X : selfAdjoint (Matrix n n ℂ)) :
    Matrix.specialUnitaryGroup.expTracelessPart X =
      Matrix.specialUnitaryGroup.expI (Matrix.tracelessPart n X) :=
  rfl

namespace LatticeGauge

/-! ### The term sums in logarithmic coordinates -/

section TermSumAtExp

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {n' M L : ℕ}

omit [DecidableEq ι] [LinearOrder ι] in
/-- **The current of the traceless projection is traceless**, for unitary and `G^c`-valued
configurations alike. -/
theorem trace_current_tracelessPartCLM {X : Type*} [AddCommGroup X] (e : ι → X) (ξ : ℝ)
    {Γ : Type*} [Group Γ] [MulAction Γ (Matrix n n ℂ)] (V : LatticeLink X ι → Γ)
    (l : LatticeLink X ι) :
    (current e (Matrix.tracelessPartCLM n) ξ V l).trace = 0 := by
  simp [current, Matrix.trace_sum, Matrix.trace_tracelessPartCLM]

omit [LinearOrder ι] in
/-- **The real pair of `exp (i Z)`** (CMP 109 (1.9)): if the units of the unitary configuration
`U` are `exp (i Z)`, its real pair is `(exp (i Z), 𝐉(exp (i Z)))` with the holomorphic current. -/
theorem realPair_eq_expField {A : Type*} [CStarAlgebra A] (proj : A →L[ℂ] A) (j : ℕ)
    {U : LatticeLink (ι → ZMod n') ι → unitary A} {Z : LatticeLink (ι → ZMod n') ι → A}
    (hU : Unitary.toUnits ∘ U = expField Z) :
    realPair n' L proj j U =
      (expField Z, current (Pi.single · 1) proj (levelSpacing L j) (expField Z)) := by
  rw [realPair, ← current_toUnits, hU]

variable (D : EffectiveActionData ι (Matrix n n ℂ) n' M L)

/-- **The term sum of a level in logarithmic coordinates** (CMP 109 (1.7), (1.9), continued to
`G^c`): `Z ↦ E^{(j)}(g, exp (i Z₀), 𝐉(exp (i Z₀)))`, `Z₀` the traceless part of `Z` and `𝐉` the
holomorphic current (`current`) of the traceless projection at spacing `L^{-j}`. At a traceless
field `Z` with `exp (i Z)` unitary it is the term sum at the real pair of `exp (i Z)`
(`termSum_realPair_eq_termSumAtExp`). -/
noncomputable def EffectiveActionData.termSumAtExp (j : ℕ) (g : ℝ)
    (Z : LatticeLink (ι → ZMod n') ι → Matrix n n ℂ) : ℂ :=
  D.termSum j g (expField fun l ↦ Matrix.tracelessPartCLM n (Z l),
    current (Pi.single · 1) (Matrix.tracelessPartCLM n) (levelSpacing L j)
      (expField fun l ↦ Matrix.tracelessPartCLM n (Z l)))

omit [LinearOrder ι] in
/-- **At a traceless field the term sum in logarithmic coordinates is the term sum at the real
pair** of `exp (i Z)` (CMP 109 (1.9)). -/
theorem EffectiveActionData.termSum_realPair_eq_termSumAtExp (j : ℕ) (g : ℝ)
    {U : LatticeLink (ι → ZMod n') ι → unitary (Matrix n n ℂ)}
    {Z : LatticeLink (ι → ZMod n') ι → Matrix n n ℂ} (hU : Unitary.toUnits ∘ U = expField Z)
    (htr : Z ∈ tracelessFields n _) :
    D.termSum j g (realPair n' L (Matrix.tracelessPartCLM n) j U) = D.termSumAtExp j g Z := by
  have hT : (fun l ↦ Matrix.tracelessPartCLM n (Z l)) = Z :=
    funext fun l ↦ Matrix.tracelessPartCLM_of_trace_eq_zero (htr l)
  rw [EffectiveActionData.termSumAtExp, hT, realPair_eq_expField _ _ hU]

omit [LinearOrder ι] in
/-- **The term sum in logarithmic coordinates is analytic at `0`** (CMP 109 (1.9), (3.36)): if
the terms of level `j` are analytic, for the couplings in `[0, γ]`, on domains containing the flat
pair (`IsAnalyticAt` at `G = SU(n)`, `𝔤^c = 𝔰𝔩(n)`), then
`Z ↦ E^{(j)}(g, exp (i Z₀), 𝐉(exp (i Z₀)))` is analytic at `0` for `g ∈ [0, γ]`. -/
theorem EffectiveActionData.analyticAt_termSumAtExp [NeZero n'] {j : ℕ}
    [NeZero (cubeCount n' M L j)]
    {𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount n' M L j)) →
      Set (ConfigPair (ι → ZMod n') ι (Matrix n n ℂ))} {γ g : ℝ}
    (hD : D.IsAnalyticAt (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n) 𝒰 γ j)
    (hg : g ∈ Set.Icc 0 γ) (h1 : ∀ Xc, IsLocalizationDomain _ Xc → flatPair _ _ _ ∈ 𝒰 j Xc) :
    AnalyticAt ℂ (D.termSumAtExp j g) 0 := by
  classical
  rw [EffectiveActionData.isAnalyticAt_specialUnitarySubgroup_iff] at hD
  have hT (a : Matrix n n ℂ) : Matrix.tracelessPartCLM n a ∈ tracelessSubmodule n :=
    LinearMap.mem_ker.2 (Matrix.trace_tracelessPartCLM a)
  set T' : Matrix n n ℂ →L[ℂ] tracelessSubmodule n := (Matrix.tracelessPartCLM n).codRestrict _ hT
  set J : (LatticeLink (ι → ZMod n') ι → Matrix n n ℂ) → LatticeLink (ι → ZMod n') ι →
      Matrix n n ℂ := fun Z ↦ current (Pi.single · 1) (Matrix.tracelessPartCLM n)
        (levelSpacing L j) (expField fun l ↦ Matrix.tracelessPartCLM n (Z l)) with hJ
  -- the twist coordinates of the pair at the flat pair
  have hpair (Z : LatticeLink (ι → ZMod n') ι → Matrix n n ℂ) :
      pairTwist (tracelessSubmodule n) (fun l ↦ T' (Z l), fun l ↦ T' (J Z l))
        (flatPair _ _ _) = (expField fun l ↦ Matrix.tracelessPartCLM n (Z l),
          current (Pi.single · 1) (Matrix.tracelessPartCLM n) (levelSpacing L j)
            (expField fun l ↦ Matrix.tracelessPartCLM n (Z l))) := by
    refine Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_)
    · simp [pairTwist, flatPair, T', expField]
    · simp only [pairTwist, flatPair, zero_add, T', ContinuousLinearMap.coe_codRestrict_apply]
      exact Matrix.tracelessPartCLM_of_trace_eq_zero (trace_current_tracelessPartCLM _ _ _ _)
  have hq : AnalyticAt ℂ (fun Z : LatticeLink (ι → ZMod n') ι → Matrix n n ℂ ↦
      ((fun l ↦ T' (Z l)), (fun l ↦ T' (J Z l)))) 0 := by
    have hp (l : LatticeLink (ι → ZMod n') ι) : AnalyticAt ℂ
        (fun Z : LatticeLink (ι → ZMod n') ι → Matrix n n ℂ ↦ Z l) 0 :=
      (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod n') ι ↦ Matrix n n ℂ) l).analyticAt 0
    have hZ : AnalyticAt ℂ (fun Z : LatticeLink (ι → ZMod n') ι → Matrix n n ℂ ↦
        fun l ↦ Matrix.tracelessPartCLM n (Z l)) 0 :=
      AnalyticAt.pi fun l ↦ ((Matrix.tracelessPartCLM n).analyticAt _).comp (hp l)
    refine AnalyticAt.prod (AnalyticAt.pi fun l ↦ ?_) (AnalyticAt.pi fun l ↦ ?_)
    · exact (T'.analyticAt _).comp (hp l)
    · exact (T'.analyticAt _).comp ((analyticAt_current_expField _ _ _ l _).comp hZ)
  have hq0 : (fun Z : LatticeLink (ι → ZMod n') ι → Matrix n n ℂ ↦
      ((fun l ↦ T' (Z l)), (fun l ↦ T' (J Z l)))) 0 = 0 := by
    have h0 : (expField fun _ : LatticeLink (ι → ZMod n') ι ↦ (0 : Matrix n n ℂ)) = 1 := by
      funext l
      simp [expField]
    refine Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_)
    · simp
    · simp [hJ, h0, current, unitsImPart]
  have hsum (P : ConfigPair (ι → ZMod n') ι (Matrix n n ℂ)) : D.termSum j g P =
      ∑ Xc ∈ Finset.univ.filter (IsLocalizationDomain (cubeCount n' M L j)), D.term j Xc g P :=
    finsum_cond_eq_sum_of_cond_iff _ fun {Xc} _ ↦ by simp
  have heq : D.termSumAtExp j g = fun Z ↦
      ∑ Xc ∈ Finset.univ.filter (IsLocalizationDomain (cubeCount n' M L j)),
        D.term j Xc g (pairTwist (tracelessSubmodule n) (fun l ↦ T' (Z l), fun l ↦ T' (J Z l))
          (flatPair _ _ _)) := by
    funext Z
    rw [EffectiveActionData.termSumAtExp, hsum, hpair]
  rw [heq]
  refine Finset.analyticAt_fun_sum _ fun Xc hX ↦ ?_
  have hX' := (Finset.mem_filter.1 hX).2
  exact (hD Xc hX' g hg _ (h1 Xc hX')).comp_of_eq hq hq0

end TermSumAtExp

/-! ### The Wilson action as a level term: the clause of the representation is satisfiable -/

section WilsonTerm

/-- **The transports `exp (i B) 𝐔` of the twist coordinates and their inverses are analytic** in
the coordinates `(B, K)`, in any C⋆-algebra. -/
theorem analyticAt_coe_pairTwist {X ι A : Type*} [AddCommGroup X] [Fintype X] [Fintype ι]
    [CStarAlgebra A] (𝔤c : Submodule ℂ A) (P : ConfigPair X ι A) (l : LatticeLink X ι)
    (q₀ : (LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c)) :
    AnalyticAt ℂ (fun q ↦ (((pairTwist 𝔤c q P).1 l : Aˣ) : A)) q₀ ∧
      AnalyticAt ℂ (fun q ↦ ((((pairTwist 𝔤c q P).1 l)⁻¹ : Aˣ) : A)) q₀ := by
  let T : ((LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c)) →L[ℂ] A :=
    𝔤c.subtypeL.comp ((ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink X ι ↦ 𝔤c) l).comp
        (ContinuousLinearMap.fst ℂ (LatticeLink X ι → 𝔤c) (LatticeLink X ι → 𝔤c)))
  have hT : AnalyticAt ℂ (fun q : (LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c) ↦
      ((q.1 l : 𝔤c) : A)) q₀ :=
    ContinuousLinearMap.analyticAt (𝕜 := ℂ) T q₀
  have hB : AnalyticAt ℂ (fun q : (LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c) ↦
      Complex.I • ((q.1 l : 𝔤c) : A)) q₀ :=
    hT.fun_const_smul (c := Complex.I)
  have hE : AnalyticAt ℂ (fun q : (LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c) ↦
      NormedSpace.exp (Complex.I • ((q.1 l : 𝔤c) : A))) q₀ :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp hB
  have hE' : AnalyticAt ℂ (fun q : (LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c) ↦
      NormedSpace.exp (-(Complex.I • ((q.1 l : 𝔤c) : A)))) q₀ :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp hB.fun_neg
  refine ⟨?_, ?_⟩
  · simp only [pairTwist, Units.val_mul, coe_expUnit]
    exact hE.fun_mul analyticAt_const
  · simp only [pairTwist, mul_inv_rev, Units.val_mul, coe_expUnit_inv]
    exact analyticAt_const.fun_mul hE'

/-- **The holomorphic plaquette action is analytic in the twist coordinates** at every pair, in
any C⋆-algebra, for an energy `fC(u) = φ(u, u⁻¹)` with `φ` analytic. -/
theorem analyticAt_pairPlaquetteAction_pairTwist {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] [CStarAlgebra A] {n : ℕ} [NeZero n] (𝔤c : Submodule ℂ A) {fC : Aˣ → ℂ}
    {φ : A × A → ℂ} (hφ : ∀ z, AnalyticAt ℂ φ z)
    (hfC : ∀ u, fC u = φ ((u : A), ((u⁻¹ : Aˣ) : A))) (P : ConfigPair (ι → ZMod n) ι A)
    (q₀ : (LatticeLink (ι → ZMod n) ι → 𝔤c) × (LatticeLink (ι → ZMod n) ι → 𝔤c)) :
    AnalyticAt ℂ (fun q ↦ pairPlaquetteAction fC (pairTwist 𝔤c q P).1) q₀ := by
  have h := fun l ↦ analyticAt_coe_pairTwist 𝔤c P l q₀
  unfold pairPlaquetteAction
  refine Finset.analyticAt_fun_sum _ fun p _ ↦ ?_
  have h1 : AnalyticAt ℂ (fun q ↦ ((plaquetteHolonomy (Pi.single · 1) (pairTwist 𝔤c q P).1 p :
      Aˣ) : A)) q₀ := by
    simp only [plaquetteHolonomy, squareHolonomy, Units.val_mul, mul_assoc]
    exact (h _).1.fun_mul ((h _).1.fun_mul ((h _).2.fun_mul (h _).2))
  have h2 : AnalyticAt ℂ (fun q ↦ (((plaquetteHolonomy (Pi.single · 1) (pairTwist 𝔤c q P).1 p)⁻¹ :
      Aˣ) : A)) q₀ := by
    simp only [plaquetteHolonomy, squareHolonomy, mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
    exact (h _).1.fun_mul ((h _).1.fun_mul ((h _).2.fun_mul (h _).2))
  simp only [hfC]
  exact (hφ _).comp (h1.prod h2)

variable {N n' M L : ℕ}

/-- **The holomorphic Wilson energy is a class function** on `GL(N, ℂ)`. -/
theorem matrixWilsonEnergyC_conj (c w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    matrixWilsonEnergyC (c * w * c⁻¹) = matrixWilsonEnergyC w := by
  have h : (c * w * c⁻¹)⁻¹ = c * w⁻¹ * c⁻¹ := by group
  simp only [matrixWilsonEnergyC, h, Units.val_mul, Matrix.trace_units_conj]

/-- **The holomorphic Wilson energy of `SU(N)` is analytic in the twist coordinates**: the
specialisation of `analyticAt_pairPlaquetteAction_pairTwist` to
`fC(u) = 1 - (tr u + tr u⁻¹) / 2N`. -/
theorem analyticAt_pairPlaquetteAction_matrixWilsonEnergyC [NeZero n']
    (𝔤c : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ))
    (P : ConfigPair (Fin 4 → ZMod n') (Fin 4) (Matrix (Fin N) (Fin N) ℂ))
    (q₀ : (LatticeLink (Fin 4 → ZMod n') (Fin 4) → 𝔤c) ×
      (LatticeLink (Fin 4 → ZMod n') (Fin 4) → 𝔤c)) :
    AnalyticAt ℂ (fun q ↦ pairPlaquetteAction matrixWilsonEnergyC (pairTwist 𝔤c q P).1) q₀ :=
  analyticAt_pairPlaquetteAction_pairTwist 𝔤c (φ := fun z ↦ 1 - (Fintype.card (Fin N) : ℂ)⁻¹ *
      (traceCLM (Fin N) z.1 + traceCLM (Fin N) z.2) / 2)
    (fun z ↦ analyticAt_const.fun_sub ((analyticAt_const.fun_mul
      (((traceCLM (Fin N)).comp (ContinuousLinearMap.fst ℂ _ _) +
        (traceCLM (Fin N)).comp (ContinuousLinearMap.snd ℂ _ _)).analyticAt z)).div_const))
    (fun _ ↦ rfl) P q₀

/-- **A single cube is a localisation domain.** -/
theorem isLocalizationDomain_singleton {ι : Type*} [DecidableEq ι] (k : ℕ)
    (c : ι → ZMod k) : IsLocalizationDomain k {c} := by
  unfold IsLocalizationDomain
  rw [Finset.coe_singleton, SimpleGraph.induce_singleton_eq_top]
  exact SimpleGraph.connected_top

open Classical in
variable (N n' M L) in
/-- **The Wilson action as the term of the first level**: effective-action data on `(ℤ/n')⁴`
whose only term is `E^{(1)}({0}, g, 𝐔, 𝐉) = ∑_p (1 - (tr 𝐔(∂p) + tr 𝐔(∂p)⁻¹) / 2N)`, the
holomorphic Wilson action of the whole torus (`pairPlaquetteAction`, `matrixWilsonEnergyC`), with
couplings and β-functions `0`. One localisation domain carries the whole action, so the term is
not local; locality is not read by `IsBalabanRepresentation`. -/
noncomputable def EffectiveActionData.wilsonLevelOne [NeZero n'] :
    EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) n' M L where
  coupling _ := 0
  beta _ _ := 0
  term j Xc _ P := if j = 1 ∧ Xc = {0} then pairPlaquetteAction matrixWilsonEnergyC P.1 else 0

/-- **The term sum of the Wilson level term** is the holomorphic Wilson action. -/
theorem EffectiveActionData.termSum_wilsonLevelOne [NeZero n'] (g : ℝ)
    (P : ConfigPair (Fin 4 → ZMod n') (Fin 4) (Matrix (Fin N) (Fin N) ℂ)) :
    (wilsonLevelOne N n' M L).termSum 1 g P = pairPlaquetteAction matrixWilsonEnergyC P.1 := by
  classical
  unfold EffectiveActionData.termSum
  rw [finsum_eq_single _ ({0} : Finset _) fun Xc hXc ↦ by simp [wilsonLevelOne, hXc],
    finsum_eq_if]
  simp [wilsonLevelOne, isLocalizationDomain_singleton]

/-- **At the real configurations the Wilson level term is the normalised Wilson action**
`∑_p (1 - Re tr U(∂p) / N)`: the witness of `wilsonLevelOne_clause` is not vacuous. -/
theorem EffectiveActionData.termSum_wilsonLevelOne_realPair [NeZero n'] (g : ℝ)
    (proj : Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (U : LatticeLink (Fin 4 → ZMod n') (Fin 4) → unitary (Matrix (Fin N) (Fin N) ℂ)) :
    (wilsonLevelOne N n' M L).termSum 1 g (realPair n' L proj 1 U) =
      (EffectiveActionData.plaquetteAction (normalizedWilsonEnergy (Fin N)) U : ℂ) := by
  rw [termSum_wilsonLevelOne]
  exact pairPlaquetteAction_toUnits matrixWilsonEnergyC_toUnits U

/-- **The Wilson action satisfies the clause of `IsBalabanRepresentation` at level `1`** (the
conclusions of CMP 109 Theorem 3 read there), on all domains: its level-1 term is analytic in the
twist coordinates at every pair, invariant under every `G^c`-valued gauge transformation of pairs
(1.19), and its term sum at the real configurations is invariant under every cubical bijection
(p. 263). With `termSum_wilsonLevelOne_realPair`, the strengthened clause is satisfied by the
Wilson action itself. -/
theorem EffectiveActionData.wilsonLevelOne_clause [NeZero N] [NeZero n']
    (G : Subgroup (unitary (Matrix (Fin N) (Fin N) ℂ)))
    (hG : IsClosed (G : Set (unitary (Matrix (Fin N) (Fin N) ℂ))))
    (proj : Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (𝒰 : (j : ℕ) → Finset (Fin 4 → ZMod (cubeCount n' M L j)) →
      Set (ConfigPair (Fin 4 → ZMod n') (Fin 4) (Matrix (Fin N) (Fin N) ℂ))) (γ : ℝ) :
    (wilsonLevelOne N n' M L).IsAnalyticAt G hG 𝒰 γ 1 ∧
      (wilsonLevelOne N n' M L).IsGaugeInvariantAt G hG 𝒰 γ 1 ∧
      (wilsonLevelOne N n' M L).IsSymmetricAt proj 𝒰 γ 1 := by
  refine ⟨fun Xc _ g _ P _ ↦ ?_, fun Xc _ g _ P _ u _ ↦ ?_, fun φ σ s hφ _ g _ U _ _ ↦ ?_⟩
  · by_cases hX : Xc = {0}
    · refine (analyticAt_pairPlaquetteAction_matrixWilsonEnergyC _ P 0).congr
        (Eventually.of_forall fun q ↦ ?_)
      simp [wilsonLevelOne, hX]
    · refine (analyticAt_const (v := (0 : ℂ))).congr (Eventually.of_forall fun q ↦ ?_)
      simp [wilsonLevelOne, hX]
  · simp only [wilsonLevelOne]
    split_ifs
    · simp only [pairPlaquetteAction, pairGaugeTransform, plaquetteHolonomy_gaugeTransform,
        matrixWilsonEnergyC_conj]
    · rfl
  · have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩⟩
    have hconj (c w : unitary (Matrix (Fin N) (Fin N) ℂ)) :
        normalizedWilsonEnergy (Fin N) (c * w * c⁻¹) = normalizedWilsonEnergy (Fin N) w := by
      rw [normalizedWilsonEnergy_eq, normalizedWilsonEnergy_eq, wilsonEnergy_mul_mul_inv]
    have hinv (w : unitary (Matrix (Fin N) (Fin N) ℂ)) :
        normalizedWilsonEnergy (Fin N) w⁻¹ = normalizedWilsonEnergy (Fin N) w := by
      rw [normalizedWilsonEnergy_eq, normalizedWilsonEnergy_eq, wilsonEnergy_inv]
    rw [termSum_wilsonLevelOne_realPair, termSum_wilsonLevelOne_realPair]
    exact congrArg (fun r : ℝ ↦ (r : ℂ))
      (sum_apply_plaquetteHolonomy_cubicalFieldMap hφ hconj hinv U)

end WilsonTerm

variable {N L : ℕ} [NeZero L]

open Matrix.specialUnitaryGroup

open Classical in
/-- **The minimal configurations of one step** in `atMinimalConfiguration`, read at `p = m + 1`:
the level `m + (p - m)` of the definition is `m + 1`. For any one-step maps `T` (default the
double-contour average (0.4)). -/
theorem atMinimalConfiguration_succ (ε₀ : ℝ) (m : ℕ)
    (F : (LatticeLink (Fin 4 → ZMod (towerSize L 2 (m + 1))) (Fin 4) →
      unitary (Matrix (Fin N) (Fin N) ℂ)) → ℝ) (V : LevelField (Fin 4) (Fin N) L 2 m)
    (T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j :=
      fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L 2 j) U) :
    atMinimalConfiguration ε₀ (Nat.le_succ m) F V T =
      if h : ∃ U : LevelField (Fin 4) (Fin N) L 2 (m + 1),
          IsMinimalConfiguration levelWilsonAction (fun U c ↦ levelAverage L 2 m 1 U c T)
            (((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) ε₀ (levelSpacing L
                1)).preimage toUnitaryLevelField)) V U then
        F (toUnitaryLevelField h.choose) else 0 := by
  have key : ∀ (k : ℕ), k = 1 → ∀ e : m + k = m + 1,
      (if h : ∃ U : LevelField (Fin 4) (Fin N) L 2 (m + k),
          IsMinimalConfiguration levelWilsonAction (fun U c ↦ levelAverage L 2 m k U c T)
            (((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) ε₀ (levelSpacing L
                k)).preimage toUnitaryLevelField)) V U then
        F (toUnitaryLevelField (cast (congrArg (LevelField (Fin 4) (Fin N) L 2) e) h.choose))
      else 0) =
      if h : ∃ U : LevelField (Fin 4) (Fin N) L 2 (m + 1),
          IsMinimalConfiguration levelWilsonAction (fun U c ↦ levelAverage L 2 m 1 U c T)
            (((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) ε₀ (levelSpacing L
                1)).preimage toUnitaryLevelField)) V U then
        F (toUnitaryLevelField h.choose) else 0 := by
    rintro k rfl e
    simp only [cast_eq]
  unfold atMinimalConfiguration toFinest
  exact key _ (by omega) (Nat.add_sub_cancel' (Nat.le_succ m))

omit [NeZero L] in
/-- **The two-link field is the exponential of a linear family**:
`exp (i (s δ_{l₁} + t δ_{l₂}) a₀) = expI (s δ_{l₁} a₀ + t δ_{l₂} a₀)`, `a₀` the traceless part of
`a`. -/
theorem twoLinkField_eq_expI (m : ℕ) (a : selfAdjoint (Matrix (Fin N) (Fin N) ℂ))
    (l₁ l₂ : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4)) (s t : ℝ) :
    twoLinkField (L := L) m a l₁ l₂ s t = fun l ↦
      expI ((s • (Pi.single l₁ (Matrix.tracelessPart (Fin N) a) :
          LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) →
            Matrix.tracelessSelfAdjoint (Fin N)) +
        t • (Pi.single l₂ (Matrix.tracelessPart (Fin N) a) :
          LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) →
            Matrix.tracelessSelfAdjoint (Fin N))) l) := by
  funext l
  simp only [twoLinkField, expTracelessPart_eq_expI, Pi.add_apply, Pi.smul_apply,
    Pi.single_apply]
  congr 1
  split_ifs <;> simp

/-- The inclusion of `𝔰𝔲(n)`-valued fields on a field concentrated on one link. -/
theorem lieIncl_single {n Y : Type*} [Fintype n] [DecidableEq Y] (c : Y)
    (a : Matrix.tracelessSelfAdjoint n) :
    lieIncl n Y (Pi.single c a) = Pi.single c (a : Matrix n n ℂ) := by
  funext l
  by_cases h : l = c
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

variable [NeZero N] {o : List (Fin 4)}

/-- **The Wilson action satisfies the hypotheses on `F`** of
`polarizationKernel_succ_eq_re_polarization`: the normalised Wilson action of the finest level
`F(U) = ∑_p (1 - Re tr U(∂p) / N)` is gauge invariant, and on the special unitary fields
`F(exp (i Z)) = Re E(Z)` for the analytic `E = N⁻¹ wilsonActionC`. -/
theorem wilsonAction_gaugeTransform_and_analyticExtension (m : ℕ) :
    (∀ (u : (Fin 4 → ZMod (L * towerSize L 2 m)) → Matrix.specialUnitaryGroup (Fin N) ℂ)
      (U : LevelField (Fin 4) (Fin N) L 2 (m + 1)),
      (∀ z, u (torusBlockCenter L (towerSize L 2 m) z) = 1) →
      EffectiveActionData.plaquetteAction (normalizedWilsonEnergy (Fin N))
          (toUnitaryLevelField (gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) u U)) =
        EffectiveActionData.plaquetteAction (normalizedWilsonEnergy (Fin N))
          (toUnitaryLevelField U)) ∧
    AnalyticAt ℂ (fun Z : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
      Matrix (Fin N) (Fin N) ℂ ↦ (N : ℂ)⁻¹ * wilsonActionC
        (Γ := unitary (Matrix (Fin N) (Fin N) ℂ)) (Pi.single · 1) (traceCLM (Fin N)) 1 Z)
      0 ∧
    ∀ (Z : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
      (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _),
      EffectiveActionData.plaquetteAction (normalizedWilsonEnergy (Fin N))
          (toUnitaryLevelField (specialUnitaryField Z hZ htr :
            LevelField (Fin 4) (Fin N) L 2 (m + 1))) =
        ((N : ℂ)⁻¹ * wilsonActionC
          (Γ := unitary (Matrix (Fin N) (Fin N) ℂ)) (Pi.single · 1) (traceCLM (Fin N)) 1 Z).re := by
  refine ⟨fun u U _ ↦ levelWilsonAction_gaugeTransform (ι := Fin 4) (n := Fin N) (L := L)
      (N := 2) (j := m + 1) u U,
    analyticAt_const.mul
      (analyticAt_wilsonActionC (Γ := unitary (Matrix (Fin N) (Fin N) ℂ)) _ _ 1 _),
      fun Z hZ htr ↦ ?_⟩
  have h1 := levelWilsonAction_eq (ι := Fin 4) (n := Fin N) (L := L) (N := 2) (m := m + 1)
    (specialUnitaryField Z hZ htr)
  have h2 := plaquetteAction_toUnitaryField_specialUnitaryField (L := L) (N := towerSize L 2 m)
    Z hZ htr
  change levelWilsonAction (specialUnitaryField Z hZ htr :
    LevelField (Fin 4) (Fin N) L 2 (m + 1)) = _
  rw [h1, Fintype.card_fin]
  erw [h2]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]

open scoped ComplexOrder in
/-- **The polarisation kernel of one step through the `SU(N)` background field** (CMP 109 (1.20)
at one averaging step), for one-step maps `T` whose map `T m` at the level and a coarse constraint
`G` have the hypotheses of `LargeField.eventually_selectedBackground_isMin` (at the default (0.4)
`minimumHypotheses_torusSpecialUnitaryBlockAverageMap`; at [CA]'s `𝓜`
`eventually_minimumHypotheses_extendedBlockAverageMap`), `T m` continuous on the competitors of
the small-field set at `ε₀`: for `F` invariant under the gauge transformations equal to `1` at the
block centres on the gauge orbits of the selected backgrounds of `G` near the flat field, with an
analytic extension `E` in the logarithmic coordinates near the flat field
(`F (exp (i Z)) = Re E(Z)` on the Hermitian traceless fields), the kernel at `T` is
`Re Π(⟨u, 0⟩, a₀; ⟨0, 1⟩, a₀) / ⟨a₀, a₀⟩`, `Π` the polarisation tensor of
`specialUnitaryChartComp ψ E`, `ψ` the chart of `G`. -/
theorem polarizationKernel_succ_eq_re_polarization (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (m : ℕ)
    {T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j}
    {G : (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ) →
      LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L (towerSize L 2 m) h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      Z ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4)) →
        G Z ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4)))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4))),
          G Z = b → T m (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
          (hb : fieldStar b = b) (hbtr : b ∈ tracelessFields (Fin N) _), ‖b‖ < s →
          T m (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L (towerSize L 2 m) (toUnitaryField U) c :
            unitary (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ) -
              (T m U c : Matrix (Fin N) (Fin N) ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (Fin 4 → ZMod (L * towerSize L 2 m)) → Matrix.specialUnitaryGroup (Fin N) ℂ,
      (∀ z, u (torusBlockCenter L (towerSize L 2 m) z) = 1) →
        ∀ U, T m (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = T m U)
    (hMc : ContinuousOn (T m) {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        ε₀ * levelSpacing L 1 ^ 2})
    (F : (LatticeLink (Fin 4 → ZMod (towerSize L 2 (m + 1))) (Fin 4) →
      unitary (Matrix (Fin N) (Fin N) ℂ)) → ℝ)
    (hF : ∀ᶠ X in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) →
        Matrix.tracelessSelfAdjoint (Fin N)),
      ∀ u : (Fin 4 → ZMod (L * towerSize L 2 m)) → Matrix.specialUnitaryGroup (Fin N) ℂ,
        (∀ z, u (torusBlockCenter L (towerSize L 2 m) z) = 1) →
        F (toUnitaryLevelField (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) u
            (LargeField.selectedBackground (Fin N) L (towerSize L 2 m) o G X))) =
          F (toUnitaryLevelField (LargeField.selectedBackground (Fin N) L (towerSize L 2 m) o G X)))
    {E : (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
      Matrix (Fin N) (Fin N) ℂ) → ℂ} (hE : AnalyticAt ℂ E 0)
    (hFE : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _),
        F (toUnitaryLevelField (specialUnitaryField Z hZ htr)) = (E Z).re)
    (u : Fin 4 → ZMod (towerSize L 2 m)) :
    polarizationKernel ε₀ (Nat.le_succ m) F u T =
      (polarization (specialUnitaryChartComp
          (specialUnitaryBackgroundField (Fin N) L (towerSize L 2 m) o G) E)
        ⟨u, 0⟩ (Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ)
        ⟨0, 1⟩ (Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ)).re /
        colourNormSq N := by
  have hiff := LargeField.eventually_isMinimalConfiguration_levelAverage_one_iff (L := L)
    (N := 2) (n := Fin N) ho ho' hε₀ m (G := G) (M := T m) hG hGs hGt hGM hMG ha hc hMc
  have hV : ∀ᶠ X in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) →
      Matrix.tracelessSelfAdjoint (Fin N)),
      (∃ U : LevelField (Fin 4) (Fin N) L 2 (m + 1),
        IsMinimalConfiguration levelWilsonAction (fun U c ↦ levelAverage L 2 m 1 U c T)
          (((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) ε₀ (levelSpacing L
              1)).preimage toUnitaryLevelField)) (fun c ↦ expI (X c)) U) →
      ∃ U : LevelField (Fin 4) (Fin N) L 2 (m + 1),
        IsMinimalConfiguration levelWilsonAction (fun U c ↦ levelAverage L 2 m 1 U c T)
          (((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) ε₀ (levelSpacing L
              1)).preimage toUnitaryLevelField)) (fun c ↦ expI (X c)) U ∧
        atMinimalConfiguration ε₀ (Nat.le_succ m) F (fun c ↦ expI (X c)) T =
          F (toUnitaryLevelField U) :=
    Eventually.of_forall fun X h ↦
      ⟨h.choose, h.choose_spec, by rw [atMinimalConfiguration_succ (T := T), dite_eq_left h]⟩
  have key := LargeField.deriv_deriv_eq_re_fderiv_fderiv_of_iff (L := L) (N := towerSize L 2 m)
    (n := Fin N) (o := o) ho ho' (G := G) hG hGs
    (Min := fun X U ↦ IsMinimalConfiguration levelWilsonAction
      (fun U c ↦ levelAverage L 2 m 1 U c T)
      (((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) ε₀ (levelSpacing L
          1)).preimage toUnitaryLevelField)) (fun c ↦ expI (X c)) U) hiff
    (fun U ↦ F (toUnitaryLevelField U)) hF hE hFE hV
    (Pi.single ⟨u, 0⟩ (Matrix.tracelessPart (Fin N) (colourDirection N)))
    (Pi.single ⟨0, 1⟩ (Matrix.tracelessPart (Fin N) (colourDirection N)))
  unfold polarizationKernel
  simp only [twoLinkField_eq_expI]
  rw [key, lieIncl_single, lieIncl_single]
  rfl

open scoped ComplexOrder in
/-- **The polarisation kernel of one step is the coefficient of the `SU(N)` chart**, for `(T, G)`
as in `polarizationKernel_succ_eq_re_polarization`: with `π` a coefficient of the polarisation
tensor of `specialUnitaryChartComp ψ E` on traceless colours (a polarisation kernel,
`IsSpecialUnitaryBackgroundFieldChart.exists_isPolarizationKernel`), `ψ` the chart of `G`,
`polarizationKernel ε₀ _ F u T = Re (π_{01}(u) tr (a₀ a₀)) / ⟨a₀, a₀⟩`. -/
theorem polarizationKernel_succ_eq_coeff (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (m : ℕ)
    {T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j}
    {G : (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ) →
      LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L (towerSize L 2 m) h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      Z ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4)) →
        G Z ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4)))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4))),
          G Z = b → T m (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
          (hb : fieldStar b = b) (hbtr : b ∈ tracelessFields (Fin N) _), ‖b‖ < s →
          T m (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L (towerSize L 2 m) (toUnitaryField U) c :
            unitary (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ) -
              (T m U c : Matrix (Fin N) (Fin N) ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (Fin 4 → ZMod (L * towerSize L 2 m)) → Matrix.specialUnitaryGroup (Fin N) ℂ,
      (∀ z, u (torusBlockCenter L (towerSize L 2 m) z) = 1) →
        ∀ U, T m (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = T m U)
    (hMc : ContinuousOn (T m) {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        ε₀ * levelSpacing L 1 ^ 2})
    (F : (LatticeLink (Fin 4 → ZMod (towerSize L 2 (m + 1))) (Fin 4) →
      unitary (Matrix (Fin N) (Fin N) ℂ)) → ℝ)
    (hF : ∀ᶠ X in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) →
        Matrix.tracelessSelfAdjoint (Fin N)),
      ∀ u : (Fin 4 → ZMod (L * towerSize L 2 m)) → Matrix.specialUnitaryGroup (Fin N) ℂ,
        (∀ z, u (torusBlockCenter L (towerSize L 2 m) z) = 1) →
        F (toUnitaryLevelField (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) u
            (LargeField.selectedBackground (Fin N) L (towerSize L 2 m) o G X))) =
          F (toUnitaryLevelField (LargeField.selectedBackground (Fin N) L (towerSize L 2 m) o G X)))
    {E : (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
      Matrix (Fin N) (Fin N) ℂ) → ℂ} (hE : AnalyticAt ℂ E 0)
    (hFE : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _),
        F (toUnitaryLevelField (specialUnitaryField Z hZ htr)) = (E Z).re)
    {π : (Fin 4 → ZMod (towerSize L 2 m)) → Fin 4 → Fin 4 → ℂ}
    (hπ : ∀ (x x' : Fin 4 → ZMod (towerSize L 2 m)) (μ ν : Fin 4)
      (a b : Matrix (Fin N) (Fin N) ℂ), b.trace = 0 →
      polarization (specialUnitaryChartComp
          (specialUnitaryBackgroundField (Fin N) L (towerSize L 2 m) o G) E) ⟨x, μ⟩ a ⟨x', ν⟩ b =
        π (x - x') μ ν * (a * b).trace)
    (u : Fin 4 → ZMod (towerSize L 2 m)) :
    polarizationKernel ε₀ (Nat.le_succ m) F u T =
      (π u 0 1 * ((Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ) *
        (Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ)).trace).re /
        colourNormSq N := by
  rw [polarizationKernel_succ_eq_re_polarization ho ho' hε₀ m hG hGs hGt hGM hMG ha hc hMc F hF
    hE hFE u, hπ u 0 0 1 _ _ (Matrix.tracelessPart (Fin N) (colourDirection N)).2.2, sub_zero]

open scoped ComplexOrder in
/-- **For `N = 2` the polarisation kernel of one step is the coefficient of the `U(2)` chart**:
one kernel (`IsSpecialUnitaryBackgroundFieldChart.coeff_eq_of_card_eq_two`). -/
theorem polarizationKernel_succ_eq_coeff_of_two (hN : N = 2) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀' : 2 * ((Fintype.card (Fin 4) : ℝ) + 1) ^ 2 * ε₀ < 1) (m : ℕ)
    (F : (LatticeLink (Fin 4 → ZMod (towerSize L 2 (m + 1))) (Fin 4) →
      unitary (Matrix (Fin N) (Fin N) ℂ)) → ℝ)
    (hF : ∀ᶠ X in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) →
        Matrix.tracelessSelfAdjoint (Fin N)),
      ∀ u : (Fin 4 → ZMod (L * towerSize L 2 m)) → Matrix.specialUnitaryGroup (Fin N) ℂ,
        (∀ z, u (torusBlockCenter L (towerSize L 2 m) z) = 1) →
        F (toUnitaryLevelField (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) u
            (LargeField.selectedBackground (Fin N) L (towerSize L 2 m) o
               (coarseLogC L (towerSize L 2 m)) X))) =
          F (toUnitaryLevelField (LargeField.selectedBackground (Fin N) L (towerSize L 2 m) o
             (coarseLogC L (towerSize L 2 m)) X)))
    {E : (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
      Matrix (Fin N) (Fin N) ℂ) → ℂ} (hE : AnalyticAt ℂ E 0)
    (hFE : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _),
        F (toUnitaryLevelField (specialUnitaryField Z hZ htr)) = (E Z).re)
    {ψ : (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ) →
      axialFields (Matrix (Fin N) (Fin N) ℂ) L (towerSize L 2 m) o ×
        StrongDual ℂ (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) →
          Matrix (Fin N) (Fin N) ℂ)}
    (hψ : IsBackgroundFieldChart (Matrix (Fin N) (Fin N) ℂ) L (towerSize L 2 m) o
      (traceCLM (Fin N)) ψ)
    {π π' : (Fin 4 → ZMod (towerSize L 2 m)) → Fin 4 → Fin 4 → ℂ}
    (hπ : ∀ (x x' : Fin 4 → ZMod (towerSize L 2 m)) (μ ν : Fin 4)
      (a b : Matrix (Fin N) (Fin N) ℂ), b.trace = 0 →
      polarization (fun b ↦ E ((ψ b).1 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m))
        (Fin 4) → Matrix (Fin N) (Fin N) ℂ)) ⟨x, μ⟩ a ⟨x', ν⟩ b =
        π (x - x') μ ν * (a * b).trace)
    (hπ' : ∀ (x x' : Fin 4 → ZMod (towerSize L 2 m)) (μ ν : Fin 4)
      (a b : Matrix (Fin N) (Fin N) ℂ), b.trace = 0 →
      polarization (specialUnitaryChartComp
          (specialUnitaryBackgroundField (Fin N) L (towerSize L 2 m) o
            (coarseLogC L (towerSize L 2 m))) E) ⟨x, μ⟩ a ⟨x', ν⟩ b =
        π' (x - x') μ ν * (a * b).trace)
    (u : Fin 4 → ZMod (towerSize L 2 m)) :
    polarizationKernel ε₀ (Nat.le_succ m) F u =
      (π u 0 1 * ((Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ) *
        (Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ)).trace).re /
        colourNormSq N := by
  have hφ := isSpecialUnitaryBackgroundFieldChart_specialUnitaryBackgroundField (n := Fin N)
    (L := L) (N := towerSize L 2 m) ho ho'
      ⟨coarseLogC_zero, analyticAt_coarseLogC_zero, hasDerivAt_coarseLogC_smul_zero⟩
  rw [IsSpecialUnitaryBackgroundFieldChart.coeff_eq_of_card_eq_two (by simp [hN]) hψ hφ hE hπ hπ']
  have hη : 0 < levelSpacing L 1 := by
    have := NeZero.pos L
    unfold levelSpacing
    positivity
  obtain ⟨hG, hGs, hGt, hGM, hMG, ha, hc, hMc⟩ :=
    minimumHypotheses_torusSpecialUnitaryBlockAverageMap (ι := Fin 4) (n := Fin N) (L := L)
      (N := towerSize L 2 m) (by positivity : 0 < ε₀ * levelSpacing L 1 ^ 2)
      (LargeField.competitorBound_of_lt hε₀')
  exact polarizationKernel_succ_eq_coeff ho ho' hε₀ m
    (T := fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L 2 j) U) hG hGs hGt hGM hMG ha hc hMc
    F hF hE hFE hπ' u

/-! ### The level terms of a representation -/

omit [NeZero N] in
/-- **The level terms are invariant on the gauge orbits of the selected backgrounds** (CMP 109
(1.19) at the real pairs (1.9), (1.10)): for terms of level `j` invariant under the
`SL(N, ℂ)`-valued gauge transformations of pairs on domains `𝒰` and a coupling `g ∈ [0, γ]`, if
near the flat field the real pairs of the selected backgrounds `exp (i Z(X))` of level `m + 1`
lie in the domains, the term sum there is unchanged by every `SU(N)`-valued gauge
transformation. -/
theorem eventually_termSum_gaugeTransform_selectedBackground (m j : ℕ) {M : ℕ}
    {G : (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ) →
      LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ}
    {D : EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 (m + 1)) M L}
    {𝒰 : (j : ℕ) → Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 (m + 1)) M L j)) →
      Set (ConfigPair (Fin 4 → ZMod (towerSize L 2 (m + 1))) (Fin 4) (Matrix (Fin N) (Fin N) ℂ))}
    {γ g : ℝ} (hD : D.IsGaugeInvariantAt (specialUnitarySubgroup (Fin N))
        (isClosed_specialUnitarySubgroup _) 𝒰 γ j)
    (hsel : ∀ᶠ X in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) →
        Matrix.tracelessSelfAdjoint (Fin N)),
      IsAdmissibleAt (Matrix.tracelessPartCLM (Fin N)) 𝒰 j (toUnitaryLevelField (m := m + 1)
        (LargeField.selectedBackground (Fin N) L (towerSize L 2 m) o G X)))
    (hg : g ∈ Set.Icc 0 γ) :
    ∀ᶠ X in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) →
        Matrix.tracelessSelfAdjoint (Fin N)),
      ∀ u : (Fin 4 → ZMod (L * towerSize L 2 m)) → Matrix.specialUnitaryGroup (Fin N) ℂ,
        D.termSum j g (realPair (towerSize L 2 (m + 1)) L (Matrix.tracelessPartCLM (Fin N)) j
          (toUnitaryLevelField (gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) u
              (LargeField.selectedBackground (Fin N) L (towerSize L 2 m) o G X)))) =
        D.termSum j g (realPair (towerSize L 2 (m + 1)) L (Matrix.tracelessPartCLM (Fin N)) j
          (toUnitaryLevelField
            (LargeField.selectedBackground (Fin N) L (towerSize L 2 m) o G X))) := by
  filter_upwards [hsel] with X hX u
  have key : realPair (towerSize L 2 (m + 1)) L (Matrix.tracelessPartCLM (Fin N)) j
      (toUnitaryLevelField (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
        (LargeField.selectedBackground (Fin N) L (towerSize L 2 m) o G X))) =
      pairGaugeTransform (Pi.single · 1)
        (Unitary.toUnits ∘ Matrix.specialUnitaryGroup.toUnitary ∘ u)
        (realPair (towerSize L 2 (m + 1)) L (Matrix.tracelessPartCLM (Fin N)) j
          (toUnitaryLevelField
            (LargeField.selectedBackground (Fin N) L (towerSize L 2 m) o G X))) :=
    (congrArg (realPair (towerSize L 2 (m + 1)) L (Matrix.tracelessPartCLM (Fin N)) j)
      (toUnitaryLevelField_gaugeTransform (j := m + 1) u _)).trans
      (realPair_gaugeTransform Matrix.tracelessPartCLM_unitary_conj j _ _)
  rw [key]
  unfold EffectiveActionData.termSum
  refine finsum_congr fun Xc ↦ finsum_congr fun hXc ↦ ?_
  exact hD Xc hXc g hg _ (hX Xc hXc) _ fun x ↦ Unitary.toUnits_mem_complexification ⟨u x, rfl⟩

omit [NeZero N] in
/-- **The selected backgrounds near the flat field lie in the regularity domains** with positive
constants (CMP 109 Lemma 4 without (iv), `expField_mem_regularSet`): their real pairs
`(exp (i Z(X)), 𝐉)` are admissible at every level `j`. -/
theorem eventually_isAdmissibleAt_selectedBackground_regularDomains (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (m j : ℕ) {M : ℕ} {α₀ α₁ bc : ℝ} {side : ℕ → ℕ} (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) (hbc : 0 < bc)
    {G : (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ) →
      LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L (towerSize L 2 m) h) 0) :
    ∀ᶠ X in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) →
        Matrix.tracelessSelfAdjoint (Fin N)),
      IsAdmissibleAt (Matrix.tracelessPartCLM (Fin N))
        (regularDomains (towerSize L 2 (m + 1)) M L (specialUnitarySubgroup (Fin N))
          (isClosed_specialUnitarySubgroup (Fin N)) α₀ α₁ side bc) j
        (toUnitaryLevelField (m := m + 1)
          (LargeField.selectedBackground (Fin N) L (towerSize L 2 m) o G X)) := by
  -- the generator `Z(X)` of the selected background
  set W : (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) →
      Matrix.tracelessSelfAdjoint (Fin N)) →
      LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ :=
    fun X ↦ lieIncl (Fin N) _ (lieProj (Fin N) _
      (chartBackground (Fin N) L (towerSize L 2 m) o G (lieIncl (Fin N) _ X))) with hW
  have hl : Tendsto (lieIncl (Fin N) (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4)))
      (𝓝 0) (𝓝 0) := by
    simpa using
      (lieIncl (Fin N) (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4))).continuous.tendsto 0
  have hW0 : Tendsto W (𝓝 0) (𝓝 0) := by
    have h := (analyticAt_chartBackground (n := Fin N) (L := L) (N := towerSize L 2 m) ho
      ho' hG).continuousAt.tendsto.comp hl
    rw [chartBackground_zero ho ho' hG] at h
    have h' := (((lieIncl (Fin N) _).continuous.comp (lieProj (Fin N) _).continuous).tendsto
      0).comp h
    simpa [Function.comp_def, hW] using h'
  have hsel (X : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) →
      Matrix.tracelessSelfAdjoint (Fin N)) :
      Unitary.toUnits ∘ toUnitaryLevelField (m := m + 1)
        (LargeField.selectedBackground (Fin N) L (towerSize L 2 m) o G X) = expField (W X) :=
    funext fun l ↦ Units.ext (by
      simp only [hW, toUnitaryLevelField, LargeField.selectedBackground, Function.comp_apply,
        Unitary.val_toUnits_apply, Matrix.specialUnitaryGroup.coe_toUnitary,
        Matrix.specialUnitaryGroup.coe_expI]
      exact (coe_expField (A := Matrix (Fin N) (Fin N) ℂ) (W X) l).symm)
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hξ : 0 < levelSpacing L j := inv_pos.2 (pow_pos hL j)
  have hρ : 0 < regularPairRadius (Fintype.card (Fin 4)) ‖Matrix.tracelessPartCLM (Fin N)‖
      (levelSpacing L j) α₀ α₁ α₀ :=
    regularPairRadius_pos (norm_nonneg _) hξ hα₀ hα₁ hα₀
  have hT (a : Matrix (Fin N) (Fin N) ℂ) :
      Matrix.tracelessPartCLM (Fin N) a ∈ tracelessSubmodule (Fin N) :=
    LinearMap.mem_ker.2 (Matrix.trace_tracelessPartCLM a)
  filter_upwards [hW0 (Metric.ball_mem_nhds 0 hρ)] with X hX Xc _
  have hXr : ‖W X‖ < regularPairRadius (Fintype.card (Fin 4)) ‖Matrix.tracelessPartCLM (Fin N)‖
      (levelSpacing L j) α₀ α₁ α₀ := mem_ball_zero_iff.1 hX
  rw [realPair_eq_expField _ _ (hsel X)]
  exact expField_mem_regularSet _ _ (fun l ↦ norm_le_pi_norm (W X) l) (norm_nonneg _)
    (fun l ↦ mem_complexLieAlgebra_specialUnitarySubgroup_iff.2 (LinearMap.mem_ker.2
      (lieProj (Fin N) _ (chartBackground (Fin N) L (towerSize L 2 m) o G
        (lieIncl (Fin N) _ X)) l).2.2))
    (fun a ↦ mem_complexLieAlgebra_specialUnitarySubgroup_iff.2 (hT a)) hξ hbc hXr

omit [NeZero N] in
/-- **The level terms satisfy the hypotheses on `F`** of
`polarizationKernel_succ_eq_re_polarization` (CMP 109 (1.9), (1.19), (3.36)): for terms of level
`j` analytic and `SL(N, ℂ)` gauge invariant on domains `𝒰` containing the flat pair and, near the
flat field, the real pairs of the selected backgrounds (the conclusions of CMP 109 Theorem 3 read
by `IsBalabanRepresentation`), and a coupling `g ∈ [0, γ]`, the real part `F` of the term sum at
the real pairs of level `m + 1` is invariant on the gauge orbits of the selected backgrounds near
the flat field, and `F (exp (i Z)) = Re E(Z)` on the traceless Hermitian fields for the analytic
`E = D.termSumAtExp j g`. -/
theorem termSum_gaugeTransform_and_analyticExtension (m j : ℕ) {M : ℕ}
    {G : (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ) →
      LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ}
    [NeZero (cubeCount (towerSize L 2 (m + 1)) M L j)]
    {D : EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 (m + 1)) M L}
    {𝒰 : (j : ℕ) → Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 (m + 1)) M L j)) →
      Set (ConfigPair (Fin 4 → ZMod (towerSize L 2 (m + 1))) (Fin 4) (Matrix (Fin N) (Fin N) ℂ))}
    {γ g : ℝ} (hDa : D.IsAnalyticAt (specialUnitarySubgroup (Fin N))
        (isClosed_specialUnitarySubgroup _) 𝒰 γ j)
    (hDg : D.IsGaugeInvariantAt (specialUnitarySubgroup (Fin N))
        (isClosed_specialUnitarySubgroup _) 𝒰 γ j)
    (h1 : ∀ Xc, IsLocalizationDomain _ Xc → flatPair _ _ _ ∈ 𝒰 j Xc)
    (hsel : ∀ᶠ X in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) →
        Matrix.tracelessSelfAdjoint (Fin N)),
      IsAdmissibleAt (Matrix.tracelessPartCLM (Fin N)) 𝒰 j (toUnitaryLevelField (m := m + 1)
        (LargeField.selectedBackground (Fin N) L (towerSize L 2 m) o G X)))
    (hg : g ∈ Set.Icc 0 γ) :
    (∀ᶠ X in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) →
        Matrix.tracelessSelfAdjoint (Fin N)),
      ∀ u : (Fin 4 → ZMod (L * towerSize L 2 m)) → Matrix.specialUnitaryGroup (Fin N) ℂ,
        (∀ z, u (torusBlockCenter L (towerSize L 2 m) z) = 1) →
        (D.termSum j g (realPair (towerSize L 2 (m + 1)) L (Matrix.tracelessPartCLM (Fin N)) j
          (toUnitaryLevelField (gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) u
              (LargeField.selectedBackground (Fin N) L (towerSize L 2 m) o G X))))).re =
        (D.termSum j g (realPair (towerSize L 2 (m + 1)) L (Matrix.tracelessPartCLM (Fin N)) j
          (toUnitaryLevelField
            (LargeField.selectedBackground (Fin N) L (towerSize L 2 m) o G X)))).re) ∧
    AnalyticAt ℂ (D.termSumAtExp j g) 0 ∧
    ∀ (Z : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
      (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _),
      (D.termSum j g (realPair (towerSize L 2 (m + 1)) L (Matrix.tracelessPartCLM (Fin N)) j
        (toUnitaryLevelField (specialUnitaryField Z hZ htr :
          LevelField (Fin 4) (Fin N) L 2 (m + 1))))).re = (D.termSumAtExp j g Z).re := by
  refine ⟨(eventually_termSum_gaugeTransform_selectedBackground m j hDg hsel hg).mono
    fun X hX u _ ↦ by rw [hX u], D.analyticAt_termSumAtExp hDa hg h1, fun Z hZ htr ↦ ?_⟩
  have hU : Unitary.toUnits ∘ toUnitaryLevelField (specialUnitaryField Z hZ htr :
      LevelField (Fin 4) (Fin N) L 2 (m + 1)) = expField Z :=
    funext fun l ↦ Units.ext ((coe_specialUnitaryField Z hZ htr l).trans (coe_expField Z l).symm)
  rw [D.termSum_realPair_eq_termSumAtExp j g hU htr]

omit [NeZero N] in
/-- **The coupling kernel of the first level at `p = m + 1`** is the polarisation kernel of one
averaging step of the real part of the level-1 term sum at the coupling `g₀`, for any one-step
maps `T` (default the double-contour average (0.4)). -/
theorem couplingKernelOnTorus_one (ε₀ : ℝ) (m : ℕ) {M : ℕ}
    (D : EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 (m + 1)) M L)
    (u : Fin 4 → ℤ)
    (T : (i : ℕ) → LevelField (Fin 4) (Fin N) L 2 (i + 1) → LevelField (Fin 4) (Fin N) L 2 i :=
      fun i (U : LevelField (Fin 4) (Fin N) L 2 (i + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L 2 i) U) :
    couplingKernelOnTorus ε₀ D 1 u T = polarizationKernel (L := L) ε₀ (Nat.le_succ m) (fun U ↦
        (D.termSum 1 (D.coupling 0)
          (realPair (towerSize L 2 (m + 1)) L (Matrix.tracelessPartCLM (Fin N)) 1 U)).re)
      (fun μ ↦ (u μ : ZMod (towerSize L 2 m))) T := by
  unfold couplingKernelOnTorus
  rw [ite_eq_left ⟨le_rfl, Nat.succ_le_succ (Nat.zero_le m)⟩]

open scoped ComplexOrder in
/-- **The coupling kernel of the first level is the coefficient of the `SU(N)` chart, on any
domains** (CMP 109 (1.20)–(1.21) at one averaging step, `p = m + 1`): for effective-action data
whose level-1 terms are analytic and `SL(N, ℂ)` gauge invariant on domains `𝒰` containing the flat
pair and, near the flat field, the real pairs of the selected backgrounds, at a coupling
`g₀ ∈ [0, γ]`, `couplingKernelOnTorus ε₀ D 1 u` is `Re (π_{01}(u) tr (a₀ a₀)) / ⟨a₀, a₀⟩` for every
coefficient `π` of the polarisation tensor of `specialUnitaryChartComp ψ E` on traceless colours,
`E = D.termSumAtExp 1 g₀` and `ψ = specialUnitaryBackgroundField`. -/
theorem couplingKernelOnTorus_one_eq_of_mem (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (m : ℕ) {M : ℕ}
    [NeZero (cubeCount (towerSize L 2 (m + 1)) M L 1)]
    {D : EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 (m + 1)) M L}
    {𝒰 : (j : ℕ) → Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 (m + 1)) M L j)) →
      Set (ConfigPair (Fin 4 → ZMod (towerSize L 2 (m + 1))) (Fin 4) (Matrix (Fin N) (Fin N) ℂ))}
    {γ : ℝ} (hDa : D.IsAnalyticAt (specialUnitarySubgroup (Fin N))
        (isClosed_specialUnitarySubgroup _) 𝒰 γ 1)
    (hDg : D.IsGaugeInvariantAt (specialUnitarySubgroup (Fin N))
        (isClosed_specialUnitarySubgroup _) 𝒰 γ 1)
    (h1 : ∀ Xc, IsLocalizationDomain _ Xc → flatPair _ _ _ ∈ 𝒰 1 Xc)
    {T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j}
    {G : (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ) →
      LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L (towerSize L 2 m) h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      Z ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4)) →
        G Z ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4)))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4))),
          G Z = b → T m (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
          (hb : fieldStar b = b) (hbtr : b ∈ tracelessFields (Fin N) _), ‖b‖ < s →
          T m (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L (towerSize L 2 m) (toUnitaryField U) c :
            unitary (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ) -
              (T m U c : Matrix (Fin N) (Fin N) ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (Fin 4 → ZMod (L * towerSize L 2 m)) → Matrix.specialUnitaryGroup (Fin N) ℂ,
      (∀ z, u (torusBlockCenter L (towerSize L 2 m) z) = 1) →
        ∀ U, T m (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = T m U)
    (hMc : ContinuousOn (T m) {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        ε₀ * levelSpacing L 1 ^ 2})
    (hsel : ∀ᶠ X in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) →
        Matrix.tracelessSelfAdjoint (Fin N)),
      IsAdmissibleAt (Matrix.tracelessPartCLM (Fin N)) 𝒰 1 (toUnitaryLevelField (m := m + 1)
        (LargeField.selectedBackground (Fin N) L (towerSize L 2 m) o G X)))
    (hg : D.coupling 0 ∈ Set.Icc 0 γ) {π : (Fin 4 → ZMod (towerSize L 2 m)) → Fin 4 → Fin 4 → ℂ}
    (hπ : ∀ (x x' : Fin 4 → ZMod (towerSize L 2 m)) (μ ν : Fin 4)
      (a b : Matrix (Fin N) (Fin N) ℂ), b.trace = 0 →
      polarization (specialUnitaryChartComp
          (specialUnitaryBackgroundField (Fin N) L (towerSize L 2 m) o G)
          (D.termSumAtExp 1 (D.coupling 0))) ⟨x, μ⟩ a ⟨x', ν⟩ b =
        π (x - x') μ ν * (a * b).trace)
    (u : Fin 4 → ℤ) :
    couplingKernelOnTorus ε₀ D 1 u T =
      (π (fun μ ↦ (u μ : ZMod (towerSize L 2 m))) 0 1 *
        ((Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ) *
          (Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ)).trace).re /
        colourNormSq N := by
  obtain ⟨hF, hE, hFE⟩ := termSum_gaugeTransform_and_analyticExtension m 1 hDa hDg h1 hsel hg
  rw [couplingKernelOnTorus_one (T := T)]
  exact polarizationKernel_succ_eq_coeff ho ho' hε₀ m hG hGs hGt hGM hMG ha hc hMc
    (fun U ↦ (D.termSum 1 (D.coupling 0)
      (realPair (towerSize L 2 (m + 1)) L (Matrix.tracelessPartCLM (Fin N)) 1 U)).re) hF hE
    (Eventually.of_forall hFE) hπ _

open scoped ComplexOrder in
/-- **The coupling kernel of the first level is the coefficient of the `SU(N)` chart**
(CMP 109 (1.20)–(1.21) at one averaging step, `p = m + 1`): `couplingKernelOnTorus_one_eq_of_mem`
on the regularity domains with positive constants, which contain the flat pair and the selected
backgrounds near the flat field. -/
theorem couplingKernelOnTorus_one_eq (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (m : ℕ) {M : ℕ}
    [NeZero (cubeCount (towerSize L 2 (m + 1)) M L 1)]
    {D : EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 (m + 1)) M L}
    {α₀ α₁ bc γ : ℝ} {side : ℕ → ℕ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hbc : 0 < bc)
    (hDa : D.IsAnalyticAt (specialUnitarySubgroup (Fin N)) (isClosed_specialUnitarySubgroup _)
      (regularDomains (towerSize L 2 (m + 1)) M L (specialUnitarySubgroup (Fin N))
        (isClosed_specialUnitarySubgroup (Fin N)) α₀ α₁ side bc) γ 1)
    (hDg : D.IsGaugeInvariantAt (specialUnitarySubgroup (Fin N)) (isClosed_specialUnitarySubgroup _)
      (regularDomains (towerSize L 2 (m + 1)) M L (specialUnitarySubgroup (Fin N))
        (isClosed_specialUnitarySubgroup (Fin N)) α₀ α₁ side bc) γ 1)
    {T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j}
    {G : (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ) →
      LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L (towerSize L 2 m) h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      Z ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4)) →
        G Z ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4)))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4))),
          G Z = b → T m (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
          (hb : fieldStar b = b) (hbtr : b ∈ tracelessFields (Fin N) _), ‖b‖ < s →
          T m (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L (towerSize L 2 m) (toUnitaryField U) c :
            unitary (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ) -
              (T m U c : Matrix (Fin N) (Fin N) ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (Fin 4 → ZMod (L * towerSize L 2 m)) → Matrix.specialUnitaryGroup (Fin N) ℂ,
      (∀ z, u (torusBlockCenter L (towerSize L 2 m) z) = 1) →
        ∀ U, T m (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = T m U)
    (hMc : ContinuousOn (T m) {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        ε₀ * levelSpacing L 1 ^ 2})
    (hg : D.coupling 0 ∈ Set.Icc 0 γ) {π : (Fin 4 → ZMod (towerSize L 2 m)) → Fin 4 → Fin 4 → ℂ}
    (hπ : ∀ (x x' : Fin 4 → ZMod (towerSize L 2 m)) (μ ν : Fin 4)
      (a b : Matrix (Fin N) (Fin N) ℂ), b.trace = 0 →
      polarization (specialUnitaryChartComp
          (specialUnitaryBackgroundField (Fin N) L (towerSize L 2 m) o G)
          (D.termSumAtExp 1 (D.coupling 0))) ⟨x, μ⟩ a ⟨x', ν⟩ b =
        π (x - x') μ ν * (a * b).trace)
    (u : Fin 4 → ℤ) :
    couplingKernelOnTorus ε₀ D 1 u T =
      (π (fun μ ↦ (u μ : ZMod (towerSize L 2 m))) 0 1 *
        ((Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ) *
          (Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ)).trace).re /
        colourNormSq N :=
  couplingKernelOnTorus_one_eq_of_mem ho ho' hε₀ m hDa hDg
    (fun Xc _ ↦ flatPair_mem_regularDomains hα₀ hα₁ hbc 1 Xc) hG hGs hGt hGM hMG ha hc hMc
    (eventually_isAdmissibleAt_selectedBackground_regularDomains ho ho' m 1 hα₀ hα₁ hbc hG) hg
    hπ u

open scoped ComplexOrder in
/-- **For `N = 2` the coupling kernel of the first level is the coefficient of the `U(2)` chart**:
one kernel (`IsSpecialUnitaryBackgroundFieldChart.coeff_eq_of_card_eq_two`), under the hypotheses
of `couplingKernelOnTorus_one_eq`. -/
theorem couplingKernelOnTorus_one_eq_of_two (hN : N = 2) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀' : 2 * ((Fintype.card (Fin 4) : ℝ) + 1) ^ 2 * ε₀ < 1) (m : ℕ)
    {M : ℕ} [NeZero (cubeCount (towerSize L 2 (m + 1)) M L 1)]
    {D : EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 (m + 1)) M L}
    {α₀ α₁ bc γ : ℝ} {side : ℕ → ℕ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hbc : 0 < bc)
    (hDa : D.IsAnalyticAt (specialUnitarySubgroup (Fin N)) (isClosed_specialUnitarySubgroup _)
      (regularDomains (towerSize L 2 (m + 1)) M L (specialUnitarySubgroup (Fin N))
        (isClosed_specialUnitarySubgroup (Fin N)) α₀ α₁ side bc) γ 1)
    (hDg : D.IsGaugeInvariantAt (specialUnitarySubgroup (Fin N)) (isClosed_specialUnitarySubgroup _)
      (regularDomains (towerSize L 2 (m + 1)) M L (specialUnitarySubgroup (Fin N))
        (isClosed_specialUnitarySubgroup (Fin N)) α₀ α₁ side bc) γ 1)
    (hg : D.coupling 0 ∈ Set.Icc 0 γ)
    {ψ : (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ) →
      axialFields (Matrix (Fin N) (Fin N) ℂ) L (towerSize L 2 m) o ×
        StrongDual ℂ (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) →
          Matrix (Fin N) (Fin N) ℂ)}
    (hψ : IsBackgroundFieldChart (Matrix (Fin N) (Fin N) ℂ) L (towerSize L 2 m) o
      (traceCLM (Fin N)) ψ)
    {π π' : (Fin 4 → ZMod (towerSize L 2 m)) → Fin 4 → Fin 4 → ℂ}
    (hπ : ∀ (x x' : Fin 4 → ZMod (towerSize L 2 m)) (μ ν : Fin 4)
      (a b : Matrix (Fin N) (Fin N) ℂ), b.trace = 0 →
      polarization (fun b ↦ D.termSumAtExp 1 (D.coupling 0) ((ψ b).1 :
        LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ))
        ⟨x, μ⟩ a ⟨x', ν⟩ b = π (x - x') μ ν * (a * b).trace)
    (hπ' : ∀ (x x' : Fin 4 → ZMod (towerSize L 2 m)) (μ ν : Fin 4)
      (a b : Matrix (Fin N) (Fin N) ℂ), b.trace = 0 →
      polarization (specialUnitaryChartComp
          (specialUnitaryBackgroundField (Fin N) L (towerSize L 2 m) o
            (coarseLogC L (towerSize L 2 m)))
          (D.termSumAtExp 1 (D.coupling 0))) ⟨x, μ⟩ a ⟨x', ν⟩ b =
        π' (x - x') μ ν * (a * b).trace)
    (u : Fin 4 → ℤ) :
    couplingKernelOnTorus ε₀ D 1 u =
      (π (fun μ ↦ (u μ : ZMod (towerSize L 2 m))) 0 1 *
        ((Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ) *
          (Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ)).trace).re /
        colourNormSq N := by
  obtain ⟨hF, hE, hFE⟩ := termSum_gaugeTransform_and_analyticExtension m 1 hDa hDg
    (fun Xc _ ↦ flatPair_mem_regularDomains hα₀ hα₁ hbc 1 Xc)
    (eventually_isAdmissibleAt_selectedBackground_regularDomains ho ho' m 1 hα₀ hα₁ hbc
      (G := coarseLogC L (towerSize L 2 m))
      ⟨coarseLogC_zero, analyticAt_coarseLogC_zero, hasDerivAt_coarseLogC_smul_zero⟩) hg
  rw [couplingKernelOnTorus_one]
  exact polarizationKernel_succ_eq_coeff_of_two hN ho ho' hε₀ hε₀' m (fun U ↦ (D.termSum 1
    (D.coupling 0) (realPair (towerSize L 2 (m + 1)) L (Matrix.tracelessPartCLM (Fin N)) 1
      U)).re) hF hE (Eventually.of_forall hFE) hψ hπ hπ' _

omit [NeZero N] in
/-- **CMP 109 p. 262 at one step, in the indexing of `IsBalabanRepresentation`**: the statement
that the minimal configurations of level `j = 1` on `(ℤ/2L^p)⁴`, `p = m + 1`, are admissible,
read for the minimal configurations of `levelAverage L 2 m 1` (the level `m + (m + 1 - m)` of
the statement is `m + 1`). -/
theorem isAdmissibleAt_of_isMinimalConfiguration_succ {ε₀ : ℝ} {m M : ℕ}
    {𝒰 : (j : ℕ) → Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 (m + 1)) M L j)) →
      Set (ConfigPair (Fin 4 → ZMod (towerSize L 2 (m + 1))) (Fin 4) (Matrix (Fin N) (Fin N) ℂ))}
    (h : ∀ (V : LevelField (Fin 4) (Fin N) L 2 (m + 1 - 1))
      (U : LevelField (Fin 4) (Fin N) L 2 (m + 1 - 1 + (m + 1 - (m + 1 - 1)))),
      IsMinimalConfiguration levelWilsonAction (levelAverage L 2 (m + 1 - 1) (m + 1 - (m + 1 - 1)))
        (((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) ε₀ (levelSpacing L (m + 1
            - (m + 1 - 1)))).preimage toUnitaryLevelField)) V U →
      IsAdmissibleAt (Matrix.tracelessPartCLM (Fin N)) 𝒰 1 (toFinest (Nat.sub_le (m + 1) 1) U))
    (V : LevelField (Fin 4) (Fin N) L 2 m) (U : LevelField (Fin 4) (Fin N) L 2 (m + 1))
    (hU : IsMinimalConfiguration levelWilsonAction (levelAverage L 2 m 1)
      (((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) ε₀ (levelSpacing L
          1)).preimage toUnitaryLevelField)) V U) :
    IsAdmissibleAt (Matrix.tracelessPartCLM (Fin N)) 𝒰 1 (toUnitaryLevelField U) := by
  have key : ∀ k, k = 1 → ∀ e : m + k = m + 1,
      (∀ (V : LevelField (Fin 4) (Fin N) L 2 m) (U : LevelField (Fin 4) (Fin N) L 2 (m + k)),
        IsMinimalConfiguration levelWilsonAction (levelAverage L 2 m k)
          (((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) ε₀ (levelSpacing L
              k)).preimage toUnitaryLevelField)) V U →
        IsAdmissibleAt (Matrix.tracelessPartCLM (Fin N)) 𝒰 1
          (toUnitaryLevelField (cast (congrArg (LevelField (Fin 4) (Fin N) L 2) e) U))) →
      IsAdmissibleAt (Matrix.tracelessPartCLM (Fin N)) 𝒰 1 (toUnitaryLevelField U) := by
    rintro k rfl e hk
    simpa only [cast_eq] using hk V U hU
  unfold toFinest at h
  exact key _ (by omega) (Nat.add_sub_cancel' (Nat.sub_le (m + 1) 1)) h

/-- **The selected backgrounds near the flat field are admissible** when the minimal
configurations of one step are (CMP 109 p. 262 at level `1`), for one-step maps `T` and a coarse
constraint `G` as in `polarizationKernel_succ_eq_re_polarization`: near the flat field the
selected background of `exp (i X)` is a minimal configuration
(`eventually_isMinimalConfiguration_levelAverage_one_iff` with the identity gauge
transformation). -/
theorem eventually_isAdmissibleAt_selectedBackground_of_minimal (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (m : ℕ) {M : ℕ}
    {𝒰 : (j : ℕ) → Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 (m + 1)) M L j)) →
      Set (ConfigPair (Fin 4 → ZMod (towerSize L 2 (m + 1))) (Fin 4) (Matrix (Fin N) (Fin N) ℂ))}
    {T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j}
    {G : (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ) →
      LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L (towerSize L 2 m) h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      Z ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4)) →
        G Z ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4)))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4))),
          G Z = b → T m (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
          (hb : fieldStar b = b) (hbtr : b ∈ tracelessFields (Fin N) _), ‖b‖ < s →
          T m (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L (towerSize L 2 m) (toUnitaryField U) c :
            unitary (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ) -
              (T m U c : Matrix (Fin N) (Fin N) ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (Fin 4 → ZMod (L * towerSize L 2 m)) → Matrix.specialUnitaryGroup (Fin N) ℂ,
      (∀ z, u (torusBlockCenter L (towerSize L 2 m) z) = 1) →
        ∀ U, T m (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = T m U)
    (hMc : ContinuousOn (T m) {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        ε₀ * levelSpacing L 1 ^ 2})
    (h : ∀ (V : LevelField (Fin 4) (Fin N) L 2 m) (U : LevelField (Fin 4) (Fin N) L 2 (m + 1)),
      IsMinimalConfiguration levelWilsonAction (fun U c ↦ levelAverage L 2 m 1 U c T)
        (((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) ε₀ (levelSpacing L
            1)).preimage toUnitaryLevelField)) V U →
      IsAdmissibleAt (Matrix.tracelessPartCLM (Fin N)) 𝒰 1 (toUnitaryLevelField U)) :
    ∀ᶠ X in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) →
        Matrix.tracelessSelfAdjoint (Fin N)),
      IsAdmissibleAt (Matrix.tracelessPartCLM (Fin N)) 𝒰 1 (toUnitaryLevelField (m := m + 1)
        (LargeField.selectedBackground (Fin N) L (towerSize L 2 m) o G X)) := by
  obtain ⟨δ, hδ, hiff⟩ := LargeField.eventually_isMinimalConfiguration_levelAverage_one_iff
    (L := L) (N := 2) (n := Fin N) ho ho' hε₀ m (G := G) (M := T m) hG hGs hGt hGM hMG ha hc hMc
  have hball : ∀ᶠ X in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) →
      Matrix.tracelessSelfAdjoint (Fin N)), ‖X‖ < δ :=
    Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun X hX ↦ by rwa [dist_zero_right] at hX⟩
  filter_upwards [hball] with X hX
  have hmin : IsMinimalConfiguration levelWilsonAction (fun U c ↦ levelAverage L 2 m 1 U c T)
      (((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) ε₀ (levelSpacing L
          1)).preimage toUnitaryLevelField)) (fun c ↦ expI (X c))
      (LargeField.selectedBackground (Fin N) L (towerSize L 2 m) o G X) :=
    (hiff X hX _).2 ⟨1, fun _ ↦ rfl, (gaugeTransform_one _ _ _).symm⟩
  exact h _ _ hmin

/-- **The coupling kernel of the first level of a representation of the Wilson torus** (CMP 109
(1.20)–(1.21) at one averaging step): on the torus `(ℤ/2L^{m+1})⁴` of a level `k ≥ 1` of the
representation whose earlier steps run in Bałaban's regime, with positive constants of
Bałaban's domains, `L ≤ R₁`, `M₁ ≤ M`, `ε₀` below the one-step threshold, and the regular pairs
at smaller radii in Bałaban's domains (CMP 109 p. 262, `RegularPairsInDomains`, owed in lgt
`Challenge` as `regularPairsInDomains`), `couplingKernelOnTorus 𝔭.ε₀ (D (m + 1)) 1 u` is
`Re (π_{01}(u) tr (a₀ a₀)) / ⟨a₀, a₀⟩` for every coefficient `π` of the polarisation tensor of
the level-1 term sum in logarithmic coordinates read through the `SU(N)` chart. -/
theorem IsBalabanRepresentation.couplingKernelOnTorus_one_eq {𝔭 : BalabanParameters}
    {γ g₀ : ℝ} {x : ℕ → ℝ}
    {D : (p : ℕ) → EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 p)
      (L ^ 𝔭.m') L}
    {Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1))}
    {T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j}
    (hR : IsBalabanRepresentation N L 𝔭 γ g₀ x D Dom T) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hε₀ : 0 < 𝔭.ε₀)
    (h𝔭 : 0 < 𝔭.cubeGauge ∧ 0 < 𝔭.α₁ ∧ 0 < 𝔭.α₀) (hr₁ : (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁')
    (hm₁ : 𝔭.m₁' ≤ 𝔭.m') (hγ : 0 < γ) {k m : ℕ} (hk : 1 ≤ k)
    (hreg : ∀ i < k, (γ ^ 2)⁻¹ ≤ x i) (hp : ∀ j ≤ k, 𝔭.volumeFloor L (x j) + j ≤ m + 1)
    (hpairs : 𝔭.RegularPairsInDomains N L (m + 1))
    {G : (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ) →
      LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L (towerSize L 2 m) h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      Z ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4)) →
        G Z ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4)))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields (Fin N) (LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4))),
          G Z = b → T m (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
          (hb : fieldStar b = b) (hbtr : b ∈ tracelessFields (Fin N) _), ‖b‖ < s →
          T m (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
          Matrix.specialUnitaryGroup (Fin N) ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L (towerSize L 2 m) (toUnitaryField U) c :
            unitary (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ) -
              (T m U c : Matrix (Fin N) (Fin N) ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (Fin 4 → ZMod (L * towerSize L 2 m)) → Matrix.specialUnitaryGroup (Fin N) ℂ,
      (∀ z, u (torusBlockCenter L (towerSize L 2 m) z) = 1) →
        ∀ U, T m (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = T m U)
    (hMc : ContinuousOn (T m) {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        𝔭.ε₀ * levelSpacing L 1 ^ 2})
    {π : (Fin 4 → ZMod (towerSize L 2 m)) → Fin 4 → Fin 4 → ℂ}
    (hπ : ∀ (x x' : Fin 4 → ZMod (towerSize L 2 m)) (μ ν : Fin 4)
      (a b : Matrix (Fin N) (Fin N) ℂ), b.trace = 0 →
      polarization (specialUnitaryChartComp
          (specialUnitaryBackgroundField (Fin N) L (towerSize L 2 m) o G)
          ((D (m + 1)).termSumAtExp 1 ((D (m + 1)).coupling 0))) ⟨x, μ⟩ a ⟨x', ν⟩ b =
        π (x - x') μ ν * (a * b).trace)
    (u : Fin 4 → ℤ) :
    couplingKernelOnTorus 𝔭.ε₀ (D (m + 1)) 1 u T =
      (π (fun μ ↦ (u μ : ZMod (towerSize L 2 m))) 0 1 *
        ((Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ) *
          (Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ)).trace).re /
        colourNormSq N := by
  obtain ⟨-, hcoup, -, hcl, -⟩ := hR.2.1 k hreg (m + 1) hp
  obtain ⟨hDa, hDg, -⟩ := hcl 1 le_rfl hk
  obtain ⟨α₀', α₁', h0', h1', hsub⟩ := hpairs
  have h1m : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hb' : 0 < 𝔭.cubeGauge * L * L ^ 𝔭.m' * α₀' :=
    mul_pos (mul_pos (mul_pos h𝔭.1 hL) (pow_pos hL _)) h0'
  have hg : (D (m + 1)).coupling 0 ∈ Set.Icc 0 γ := by
    rw [(hcoup 0 (Nat.zero_le k)).2]
    refine ⟨inv_nonneg.2 (Real.sqrt_nonneg _), ?_⟩
    have h1 : γ⁻¹ ≤ √(x 0) := by
      have h := Real.sqrt_le_sqrt (hreg 0 hk)
      rwa [Real.sqrt_inv, Real.sqrt_sq hγ.le] at h
    simpa using inv_anti₀ (inv_pos.2 hγ) h1
  have : NeZero (cubeCount (towerSize L 2 (m + 1)) (L ^ 𝔭.m') L 1) := by
    have hm : 𝔭.m' + 1 ≤ m + 1 := by
      have := hp 1 hk
      unfold BalabanParameters.volumeFloor at this
      omega
    refine ⟨Nat.pos_iff_ne_zero.1 (Nat.div_pos ?_ (Nat.pos_of_ne_zero (by simp [NeZero.ne L])))⟩
    rw [towerSize_eq, pow_one, ← pow_succ]
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne L)) hm).trans
      (Nat.le_mul_of_pos_right _ (by norm_num))
  exact couplingKernelOnTorus_one_eq_of_mem ho ho' hε₀ m hDa hDg
    (fun Xc _ ↦ 𝔭.flatPair_mem_analyticityDomains (m + 1) 1 hε₀ h𝔭 hr₁ hm₁ Xc)
    hG hGs hGt hGM hMG ha hc hMc
    ((eventually_isAdmissibleAt_selectedBackground_regularDomains (o := o) ho ho' m 1
      (M := L ^ 𝔭.m') (side := fun j ↦ 𝔭.cubeSide * L * L ^ 𝔭.m' * L ^ j) h0' h1' hb' hG).mono
        fun X h Xc hX ↦ hsub 1 h1m Xc (h Xc hX)) hg hπ u

open scoped ComplexOrder in
/-- **The polarisation kernel of one step at [CA]'s extended block average is the coefficient of
the `SU(N)` chart of the constraint (0.12)** ([CA] (4.2:eq-increment-1), (4.2:eq-increment-2) at
one averaging step, `T = 𝓜`, I:L808–842; the instance of `polarizationKernel_succ_eq_coeff` with
`eventually_minimumHypotheses_extendedBlockAverageMap`): for all small tolerances `r`, `ε`, the
same at every threshold `ω` (chosen after the tolerances) and every level `m`, when `κ = ε₀ L⁻²`
satisfies `κ < ω`,
`(d L)² 2 κ < ε` and `((d + 1) L)² 2 κ < 1 / 2`: for `F` invariant on the gauge orbits of the
selected backgrounds of `barycentricCoarseLogC r` near the flat field, with analytic extension `E`,
and `π` a coefficient of the polarisation tensor of the chart functional, the kernel at `𝓜` is
`Re (π_{01}(u) tr (a₀ a₀)) / ⟨a₀, a₀⟩`. One averaging step: NOT the source statement. -/
theorem polarizationKernel_succ_eq_coeff_extendedBlockAverageMap (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (ω : ℝ) (m : ℕ),
      ε₀ * levelSpacing L 1 ^ 2 < ω →
      ((Fintype.card (Fin 4) * L : ℕ) : ℝ) ^ 2 * (2 * (ε₀ * levelSpacing L 1 ^ 2)) < ε →
      (((Fintype.card (Fin 4) + 1) * L : ℕ) : ℝ) ^ 2 * (2 * (ε₀ * levelSpacing L 1 ^ 2)) <
        1 / 2 →
      ∀ F : (LatticeLink (Fin 4 → ZMod (towerSize L 2 (m + 1))) (Fin 4) →
        unitary (Matrix (Fin N) (Fin N) ℂ)) → ℝ,
      (∀ᶠ X in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (towerSize L 2 m)) (Fin 4) →
          Matrix.tracelessSelfAdjoint (Fin N)),
        ∀ u : (Fin 4 → ZMod (L * towerSize L 2 m)) → Matrix.specialUnitaryGroup (Fin N) ℂ,
          (∀ z, u (torusBlockCenter L (towerSize L 2 m) z) = 1) →
          F (toUnitaryLevelField (gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) u
              (LargeField.selectedBackground (Fin N) L (towerSize L 2 m) o
                (barycentricCoarseLogC L (towerSize L 2 m) r) X))) =
            F (toUnitaryLevelField
              (LargeField.selectedBackground (Fin N) L (towerSize L 2 m) o
                (barycentricCoarseLogC L (towerSize L 2 m) r) X))) →
      ∀ E : (LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
        Matrix (Fin N) (Fin N) ℂ) → ℂ, AnalyticAt ℂ E 0 →
      (∀ᶠ Z in 𝓝 (0 : LatticeLink (Fin 4 → ZMod (L * towerSize L 2 m)) (Fin 4) →
          Matrix (Fin N) (Fin N) ℂ),
        ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields (Fin N) _),
          F (toUnitaryLevelField (specialUnitaryField Z hZ htr)) = (E Z).re) →
      ∀ π : (Fin 4 → ZMod (towerSize L 2 m)) → Fin 4 → Fin 4 → ℂ,
      (∀ (x x' : Fin 4 → ZMod (towerSize L 2 m)) (μ ν : Fin 4)
        (a b : Matrix (Fin N) (Fin N) ℂ), b.trace = 0 →
        polarization (specialUnitaryChartComp
            (specialUnitaryBackgroundField (Fin N) L (towerSize L 2 m) o
              (barycentricCoarseLogC L (towerSize L 2 m) r)) E)
          ⟨x, μ⟩ a ⟨x', ν⟩ b = π (x - x') μ ν * (a * b).trace) →
      ∀ u : Fin 4 → ZMod (towerSize L 2 m),
        polarizationKernel ε₀ (Nat.le_succ m) F u
            (fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
          torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L 2 j) U) =
          (π u 0 1 * ((Matrix.tracelessPart (Fin N) (colourDirection N) :
            Matrix (Fin N) (Fin N) ℂ) * (Matrix.tracelessPart (Fin N) (colourDirection N) :
              Matrix (Fin N) (Fin N) ℂ)).trace).re / colourNormSq N := by
  have hη : 0 < levelSpacing L 1 := by
    have := NeZero.pos L
    unfold levelSpacing
    positivity
  have hpos : 0 < ε₀ * levelSpacing L 1 ^ 2 := by positivity
  filter_upwards [eventually_minimumHypotheses_extendedBlockAverageMap (ι := Fin 4) (n := Fin N)
    (L := L)] with r hr
  filter_upwards [hr] with ε hε ω m hκω hκε hκL F hF E hE hFE π hπ u
  obtain ⟨hG, hGs, hGt, hGM, hMG, ha, hc, hMc⟩ := hε ω (towerSize L 2 m) _ hpos hκω hκε hκL
  exact polarizationKernel_succ_eq_coeff ho ho' hε₀ m
    (T := (fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
          torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L 2 j) U))
    hG hGs hGt hGM hMG ha hc hMc F hF hE hFE hπ u

open scoped ComplexOrder in
/-- **The coupling kernel of the first level of a representation at [CA]'s extended block
average** (CMP 109 (1.20)–(1.21) at one averaging step, [CA] (4.2:eq-increment-1..3) at `T = 𝓜`,
I:L808–842; the instance of `IsBalabanRepresentation.couplingKernelOnTorus_one_eq` with
`eventually_minimumHypotheses_extendedBlockAverageMap`): for all small tolerances `r`, `ε` of `𝓜`,
the same at every threshold `ω` (chosen after the tolerances) and every level `m`, for every
representation of the Wilson
torus whose one-step maps are `𝓜` at `(r, ε, ω)` (on any domains), with `κ = 𝔭.ε₀ L⁻²` as in
`polarizationKernel_succ_eq_coeff_extendedBlockAverageMap` and the hypotheses of the generic
theorem, `couplingKernelOnTorus 𝔭.ε₀ (D (m + 1)) 1 u 𝓜` is `Re (π_{01}(u) tr (a₀ a₀)) / ⟨a₀, a₀⟩`
for every coefficient `π` of the polarisation tensor of the level-1 term sum through the `SU(N)`
chart of `barycentricCoarseLogC r`. One averaging step: NOT the source statement. -/
theorem IsBalabanRepresentation.couplingKernelOnTorus_one_eq_extendedBlockAverageMap
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (ω : ℝ) (m : ℕ),
      ∀ (𝔭 : BalabanParameters) (γ g₀ : ℝ) (x : ℕ → ℝ)
        (D : (p : ℕ) → EffectiveActionData (Fin 4) (Matrix (Fin N) (Fin N) ℂ) (towerSize L 2 p)
          (L ^ 𝔭.m') L) (Dom : (j : ℕ) → Set (LevelField (Fin 4) (Fin N) L 2 (j + 1))),
      IsBalabanRepresentation N L 𝔭 γ g₀ x D Dom
        (fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
          torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L 2 j) U) →
      0 < 𝔭.ε₀ → 𝔭.ε₀ * levelSpacing L 1 ^ 2 < ω →
      ((Fintype.card (Fin 4) * L : ℕ) : ℝ) ^ 2 * (2 * (𝔭.ε₀ * levelSpacing L 1 ^ 2)) < ε →
      (((Fintype.card (Fin 4) + 1) * L : ℕ) : ℝ) ^ 2 * (2 * (𝔭.ε₀ * levelSpacing L 1 ^ 2)) <
        1 / 2 →
      (0 < 𝔭.cubeGauge ∧ 0 < 𝔭.α₁ ∧ 0 < 𝔭.α₀) → (L : ℝ) ≤ (L : ℝ) ^ 𝔭.r₁' → 𝔭.m₁' ≤ 𝔭.m' →
      0 < γ → ∀ k : ℕ, 1 ≤ k → (∀ i < k, (γ ^ 2)⁻¹ ≤ x i) →
      (∀ j ≤ k, 𝔭.volumeFloor L (x j) + j ≤ m + 1) → 𝔭.RegularPairsInDomains N L (m + 1) →
      ∀ π : (Fin 4 → ZMod (towerSize L 2 m)) → Fin 4 → Fin 4 → ℂ,
      (∀ (x x' : Fin 4 → ZMod (towerSize L 2 m)) (μ ν : Fin 4)
        (a b : Matrix (Fin N) (Fin N) ℂ), b.trace = 0 →
        polarization (specialUnitaryChartComp
            (specialUnitaryBackgroundField (Fin N) L (towerSize L 2 m) o
              (barycentricCoarseLogC L (towerSize L 2 m) r))
            ((D (m + 1)).termSumAtExp 1 ((D (m + 1)).coupling 0))) ⟨x, μ⟩ a ⟨x', ν⟩ b =
          π (x - x') μ ν * (a * b).trace) →
      ∀ u : Fin 4 → ℤ,
        couplingKernelOnTorus 𝔭.ε₀ (D (m + 1)) 1 u
            (fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
          torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L 2 j) U) =
          (π (fun μ ↦ (u μ : ZMod (towerSize L 2 m))) 0 1 *
          ((Matrix.tracelessPart (Fin N) (colourDirection N) : Matrix (Fin N) (Fin N) ℂ) *
            (Matrix.tracelessPart (Fin N) (colourDirection N) :
              Matrix (Fin N) (Fin N) ℂ)).trace).re / colourNormSq N := by
  filter_upwards [eventually_minimumHypotheses_extendedBlockAverageMap (ι := Fin 4) (n := Fin N)
    (L := L)] with r hr
  filter_upwards [hr] with ε hε ω m 𝔭 γ g₀ x D Dom hR hε₀ hκω hκε hκL h𝔭 hr₁ hm₁ hγ k hk hreg
    hp hpairs π hπ u
  have hη : 0 < levelSpacing L 1 := by
    have := NeZero.pos L
    unfold levelSpacing
    positivity
  obtain ⟨hG, hGs, hGt, hGM, hMG, ha, hc, hMc⟩ := hε ω (towerSize L 2 m) _ (by positivity) hκω hκε
    hκL
  exact hR.couplingKernelOnTorus_one_eq ho ho' hε₀ h𝔭 hr₁ hm₁ hγ hk hreg hp hpairs hG hGs hGt hGM
    hMG ha hc hMc hπ u

end LatticeGauge
