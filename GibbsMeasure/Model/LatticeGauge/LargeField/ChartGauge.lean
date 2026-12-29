/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLevel
public import GibbsMeasure.Model.LatticeGauge.AxialEstimateBarycentric
public import GibbsMeasure.Model.LatticeGauge.LargeField.BalabanDomains

/-!
# The gauge conditions of the axial-to-Landau chart

T. Bałaban, *Spaces of regular gauge field configurations on a lattice and gauge fixing
conditions*, CMP 99 (1985), 75, Sect. B, (1.19)–(1.20) and (1.28)–(1.29): the two gauge
conditions of Theorem 2 (the axial-to-Landau chart), on a domain sequence `Ω` of the finest torus
of level `K` (Bałaban's `Λ_j` on level `K - j`: `levelSites L N K Ω (K - j)`).

* `finestBackground L N U₀ j`: the background of level `j` of a finest `SU(n)` field `U₀`, its
  average `Ū₀^{K-j}` (`finestAverage`) in the units of the matrices: the backgrounds
  `R(Ū₀^j)` of the averages of gauge transformations of CMP 98 (79)–(80).
* `IsAveragedGaugeConstraint F Ω U₀ v`, **the constraints (1.29)**
  `(R₀u)‾^j(y) = 1` for `y ∈ Λ_j`, `j = 0, …, k`: on every level `i ≤ K` the average of `v` at the
  backgrounds of `U₀` (`finestGaugeTransformAverage`, CMP 98 (78)–(80), contours `F`) is `1` on
  the sites of `Λ_{K-i}`. Witness: `v = 1` (`isAveragedGaugeConstraint_one`). Not vacuous: on
  `Λ₀`, the finest level, the constraint is `v = 1` (`IsAveragedGaugeConstraint.apply_eq_one`).
* `IsDomainRelativeAxial r Ω U₀ U`, **the relative axial gauge `Ax_k(𝔅_k, U₀)`** of (1.19)–(1.20)
  with the averaged contour variables of CMP 109 (0.11). Reading (CMP 109 PDF pp. 253–254, 266):
  CMP 109 §0 replaces the single contour variable by the average over the contours `G(y, x)`;
  applied to the relative variables (1.19) this is "`1` is the exponential barycenter within `r`
  of the relative contour variables `W(Γ) W₀(Γ)⁻¹`, `Γ ∈ G(y, x)`", `W = Ū^j`, `W₀ = Ū₀^j`, at
  the sites `x` (not centres) of the blocks of `Ω_{K-m}` on every level `m + 1 ≤ K`, the blocks
  of `IsDomainAxialMinimiser`. Witness: `U = U₀` (`isDomainRelativeAxial_self`). Forced: every
  relative contour variable is within `e^r - 1` of `1`
  (`IsDomainRelativeAxial.norm_relativeContourVariable_sub_one_le`).
* **The absolute case is the gauge (2.2) of CMP 109** (`eventually_isDomainRelativeAxial_one_iff`):
  for all small tolerances `r`, `ε`, uniformly in the torus, at `U₀ = 1` and contour families of
  diameter `< ε`, the relative averaged gauge is the condition of `IsDomainAxialMinimiser`
  (`levelContourVariable = 1`), through the uniqueness of the barycenter
  (`eventually_isExpBarycenter_relativeContourVariable_one_iff`, one level).
* **CMP 99a Lemma 1 in the gauge of the tests**
  (`eventually_norm_sub_one_le_of_specialUnitaryContourLieMean_eq_one`): the barycentric estimate
  of `AxialEstimateBarycentric` with the condition `specialUnitaryContourLieMean = 1`, for all
  small `ε`, through the Stokes diameter bound and the uniqueness of the barycenter (at the
  explicit window `(d L)² δ < 1 / (100 n)`:
  `norm_sub_one_le_of_specialUnitaryContourLieMean_eq_one`, `…LieMeanNondegenerate`).
* **The gauge correction of CMP 98 (89)** (`exists_contourAverage_localLog_relative_eq_zero`):
  CMP 98 averages the relative variables of (1.20) after the relative gauge transformation by
  `g(y) = (R₀,y V₁)‾`; on the averaged relative gauge its exponent, the contour average of the
  logarithms of the relative contour variables, is `0`. So CMP 98's `V̄₁` and CMP 99a's `Ũ′` are one
  object on the gauge slice; on the domain gauge (`IsDomainRelativeAxial`, every offset of a block
  by `IsDomainRelativeAxial.isExpBarycenter_of_mem_blockOffsets`) this is
  `exists_contourAverage_localLog_relative_eq_zero_of_isDomainRelativeAxial`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-! ### The absolute averaged gauge on one level -/

section OneLevel

variable {L : ℕ} [NeZero L]

omit [Fintype ι] [NeZero L] in
/-- **The relative contour variables at the flat background are the contour variables.** -/
theorem relativeContourVariable_one {N : ℕ} [NeZero N]
    (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (x : ι → ZMod (L * N)) (Γ : List (ι × Bool)) :
    relativeContourVariable 1 W x Γ = pathHolonomy (Pi.single · 1) (toUnitaryField W)
      (torusBlockCenter L N (torusBlockIndex L N x)) Γ := by
  have h1 : toUnitaryField (1 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.specialUnitaryGroup n ℂ) = 1 := funext fun _ ↦ map_one _
  simp [relativeContourVariable, h1, pathHolonomy_one]

/-- **The absolute averaged axial gauge of one level is the gauge (2.2)** (CMP 109 (0.11),
(2.2)): for all small `r`, `ε`, uniformly in the torus, if the contour variables of the family
`G(y, x)` are within `ε` of each other, then `1` is an exponential barycenter within `r` of them
iff the averaged contour variable on the mean in `sl(n, ℂ)` (`specialUnitaryContourLieMean`) is
`1`: near the diagonal it is the carrier's barycenter within `r`
(`eventually_specialUnitaryContourBarycenter_eq_lieMean`). -/
theorem eventually_isExpBarycenter_relativeContourVariable_one_iff :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N]
      (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
      (x : ι → ZMod (L * N)),
      (∀ Γ₁ Γ₂ : contourFamily (torusBlockOffset L N x),
        ‖((pathHolonomy (Pi.single · 1) (toUnitaryField W)
          (torusBlockCenter L N (torusBlockIndex L N x)) Γ₁ : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) - pathHolonomy (Pi.single · 1) (toUnitaryField W)
          (torusBlockCenter L N (torusBlockIndex L N x)) Γ₂‖ < ε) →
      (NormedSpace.IsExpBarycenter r
          (fun Γ : contourFamily (torusBlockOffset L N x) ↦
            ((relativeContourVariable 1 W x Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) 1 ↔
        specialUnitaryContourLieMean W (torusBlockCenter L N (torusBlockIndex L N x))
          (torusBlockOffset L N x) = 1) := by
  filter_upwards [eventually_eventually_all_finset (blockOffsets (ι := ι) L) fun q _ ↦
      NormedSpace.eventually_unitaryExpBarycenter (A := Matrix n n ℂ) (ι := contourFamily q),
    eventually_contourBarycenter_mem_range_toUnitary_uniform (n := n) (L := L)
      (blockOffsets (ι := ι) L),
    eventually_specialUnitaryContourBarycenter_eq_lieMean (n := n) (L := L)
      (blockOffsets (ι := ι) L)] with r hbar hsu hlie
  filter_upwards [hbar, hsu, hlie] with ε hbar hsu hlie N _ W x hdiam
  have hoff := torusBlockOffset_mem_blockOffsets (L := L) (N := N) x
  set y := torusBlockCenter L N (torusBlockIndex L N x) with hy
  have hb := hbar _ hoff (fun Γ : contourFamily (torusBlockOffset L N x) ↦
    pathHolonomy (Pi.single · 1) (toUnitaryField W) y Γ)
    (pathHolonomy (Pi.single · 1) (toUnitaryField W) y
      (axialWord (Finset.univ : Finset ι).toList (torusBlockOffset L N x))) hdiam
  have hmem := hsu _ hoff N W y
  simp only [relativeContourVariable_one]
  rw [← (hlie _ hoff N W y hdiam).2]
  -- the averaged contour variable in `SU(n)` is `1` iff it is `1` in `U(n)`
  have hsu1 : specialUnitaryContourBarycenter r ε W y (torusBlockOffset L N x) = 1 ↔
      contourBarycenter r ε (Pi.single · 1) (toUnitaryField W) y (torusBlockOffset L N x) = 1 := by
    rw [← toUnitary_specialUnitaryContourBarycenter_of_mem hmem]
    constructor
    · intro h
      rw [h, map_one]
    · intro h
      exact Subtype.ext (congrArg (fun u : unitary (Matrix n n ℂ) ↦ (u : Matrix n n ℂ)) h)
  rw [hsu1, contourBarycenter]
  constructor
  · intro h
    exact Subtype.ext ((hb.2.1 1 h).symm.trans rfl)
  · intro h
    have h1 := hb.1
    rw [h] at h1
    simpa using h1

/-- **CMP 99a Lemma 1 in the gauge of the fluctuation tests**: CMP 109 (2.2) read on the mean
(0.10) in `sl(n, ℂ)` (`specialUnitaryContourLieMean`, the condition of `levelContourVariable`,
`IsDomainStepCritical` and `IsDomainAxialMinimiser`; the Lie-mean reading, DIFFERENT:
DEF-AVERAGE-BRANCH (a)). For all small `ε`, uniformly in the torus, a special unitary field whose
averaged contour variables on the mean are `1` off the block centres, with plaquettes within `δ`
of `1` (`(d L)² δ < ε`) and averages within `a` of `1`, has every link within
`a + (π + 4) ((d + 1) L)² δ + 16 (d L)² δ` of `1`. The contour families have diameter
`≤ (d L)² δ < ε` (Stokes, `norm_pathHolonomy_sub_le_of_mem_contourFamily`), so the mean is the
barycenter within a small `r` (`eventually_specialUnitaryContourBarycenter_eq_lieMean`) and the
barycentric form `eventually_norm_sub_one_le_of_specialUnitaryContourBarycenter_eq_one` applies.
The threshold `ε` here is not explicit; the explicit form, at `(d L)² δ < 1 / (100 n)`, is
`norm_sub_one_le_of_specialUnitaryContourLieMean_eq_one` (`…LieMeanNondegenerate`). -/
theorem eventually_norm_sub_one_le_of_specialUnitaryContourLieMean_eq_one :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N]
      (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) (δ a : ℝ),
      0 ≤ δ → ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ < ε →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField W) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ) →
      2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N →
      (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) < 2 →
      (∀ x, x ∉ Set.range (torusBlockCenter L N) →
        specialUnitaryContourLieMean W (torusBlockCenter L N (torusBlockIndex L N x))
          (torusBlockOffset L N x) = 1) →
      (∀ c, ‖((torusSpecialUnitaryBlockAverageMap L N W c : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ a) →
      ∀ l, ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
        a + (Real.pi + 4) * ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) +
          16 * (((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ) := by
  obtain ⟨r, hr⟩ := ((eventually_norm_sub_one_le_of_specialUnitaryContourBarycenter_eq_one
    (ι := ι) (n := n) (L := L)).and
    (eventually_specialUnitaryContourBarycenter_eq_lieMean (n := n) (L := L)
      (blockOffsets (ι := ι) L))).exists
  filter_upwards [hr.1, hr.2] with ε hest hlie N _ W δ a hδ hδε hp hRM hn hax hM
  refine hest N W δ a hδ hδε hp hRM hn (fun x hx ↦ ?_) hM
  have hoff := torusBlockOffset_mem_blockOffsets (L := L) (N := N) x
  have hdiam : ∀ Γ₁ Γ₂ : contourFamily (torusBlockOffset L N x),
      ‖((pathHolonomy (Pi.single · 1) (toUnitaryField W)
        (torusBlockCenter L N (torusBlockIndex L N x)) Γ₁ : unitary (Matrix n n ℂ)) :
          Matrix n n ℂ) - pathHolonomy (Pi.single · 1) (toUnitaryField W)
        (torusBlockCenter L N (torusBlockIndex L N x)) Γ₂‖ < ε := fun Γ₁ Γ₂ ↦
    (norm_pathHolonomy_sub_le_of_mem_contourFamily hp hδ hoff Γ₁.2 Γ₂.2 _).trans_lt hδε
  rw [(hlie _ hoff N W _ hdiam).2]
  exact hax x hx

end OneLevel

/-! ### The gauge correction of CMP 98 (89) on the averaged relative gauge -/

section Correction

variable {A : Type*} [CStarAlgebra A] {L : ℕ}

variable (A) in
/-- **The gauge correction of CMP 98 (89) vanishes on the averaged relative axial gauge.**
CMP 98 (89) averages the relative variables `Ũ′ = (U′U₀)‾ Ū₀⁻¹` of CMP 99a (1.20) after the
relative gauge transformation by `g(y) = (R₀,y V₁)‾ = exp (∑ₓ L^{-d} log (R₀,y V₁)(Γ_{y,x}))`
at the two ends of the coarse link (`g(c₋)⁻¹ Ũ′_c R(V̄₀ c) g(c₊)`). With the contour families
of CMP 109 (0.11) the exponent is the `contourAverage` of the logarithms of the relative contour
variables `W(Γ) W₀(Γ)⁻¹`; if `1` is their exponential barycenter within `r ≤ r₀` at every offset
of the block (the averaged relative gauge, `IsDomainRelativeAxial`), the exponent is `0`, so
`g = 1` and the two relative averages are the same object on the gauge slice. -/
theorem exists_forall_contourAverage_localLog_relative_eq_zero :
    ∃ r₀ > 0, ∀ (L : ℕ) {r : ℝ}, r ≤ r₀ →
    ∀ {X : Type*} [AddCommGroup X] (e : ι → X) (W₀ W : LatticeLink X ι → unitary A) (y : X),
      (∀ q ∈ blockOffsets (ι := ι) L, NormedSpace.IsExpBarycenter r
        (fun Γ : contourFamily q ↦
          ((pathHolonomy e W y Γ * (pathHolonomy e W₀ y Γ)⁻¹ : unitary A) : A)) 1) →
      contourAverage contourFamily L (fun _ Γ ↦ NormedSpace.localLog ℂ A
        ((pathHolonomy e W y Γ * (pathHolonomy e W₀ y Γ)⁻¹ : unitary A) : A)) = 0 := by
  obtain ⟨δ, hδ, hδlog⟩ :=
    Metric.eventually_nhds_iff_ball.1 (NormedSpace.localLog_spec ℂ A).2.2.2.1
  refine ⟨δ, hδ, fun L {r} hr X _ e W₀ W y h ↦ ?_⟩
  unfold contourAverage
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  obtain ⟨Xf, hX, hU, hsum⟩ := h q hq
  have hlogeq (Γ : contourFamily q) : NormedSpace.localLog ℂ A
      ((pathHolonomy e W y Γ * (pathHolonomy e W₀ y Γ)⁻¹ : unitary A) : A) = Xf Γ := by
    have h1 := hU Γ
    simp only [mul_one] at h1
    rw [h1]
    exact hδlog _ (mem_ball_zero_iff.2 ((hX Γ).trans_le hr))
  have hs : ∑ Γ ∈ contourFamily q, NormedSpace.localLog ℂ A
      ((pathHolonomy e W y Γ * (pathHolonomy e W₀ y Γ)⁻¹ : unitary A) : A) = 0 := by
    rw [← Finset.sum_coe_sort]
    exact (Finset.sum_congr rfl fun Γ _ ↦ hlogeq Γ).trans hsum
  rw [← Finset.smul_sum, hs, smul_zero, smul_zero]

variable (A L) in
/-- The relative logarithmic correction vanishes when `1` is the exponential barycentre
at every block offset, as in Bałaban, CMP 98 (1985), (89), (105). The radius is independent
of the block factor, by `exists_forall_contourAverage_localLog_relative_eq_zero`.
This compatibility specialization retains the earlier API; the preceding theorem owns
the uniform radius and proof. -/
theorem exists_contourAverage_localLog_relative_eq_zero : ∃ r₀ > 0, ∀ {r : ℝ}, r ≤ r₀ →
    ∀ {X : Type*} [AddCommGroup X] (e : ι → X) (W₀ W : LatticeLink X ι → unitary A) (y : X),
      (∀ q ∈ blockOffsets (ι := ι) L, NormedSpace.IsExpBarycenter r
        (fun Γ : contourFamily q ↦
          ((pathHolonomy e W y Γ * (pathHolonomy e W₀ y Γ)⁻¹ : unitary A) : A)) 1) →
      contourAverage contourFamily L (fun _ Γ ↦ NormedSpace.localLog ℂ A
        ((pathHolonomy e W y Γ * (pathHolonomy e W₀ y Γ)⁻¹ : unitary A) : A)) = 0 := by
  obtain ⟨r₀, hr₀, h⟩ := exists_forall_contourAverage_localLog_relative_eq_zero (ι := ι) A
  exact ⟨r₀, hr₀, h L⟩

end Correction

namespace LargeField

variable {L N K : ℕ} [NeZero L] [NeZero N]

/-! ### The constraints (1.29) -/

section Constraint

variable (L N) in
/-- **The background of level `j`** of a finest `SU(n)` field `U₀`: its average `Ū₀^{K-j}`
(`finestAverage`) in the units of the matrices, the background `R(Ū₀^j)` of the averages of gauge
transformations of CMP 98 (79)–(80). -/
noncomputable def finestBackground (U₀ : LevelField ι n L N K) (j : ℕ) :
    LatticeLink (ι → ZMod (towerSize L N j)) ι → (Matrix n n ℂ)ˣ :=
  fun l ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (finestAverage L N j U₀ l))

variable (F : (ι → ℤ) → Finset (List (ι × Bool)))

/-- **The averaged gauge constraints** (CMP 99a (1.29)): `(R₀u)‾^j(y) = 1` for `y ∈ Λ_j`,
`j = 0, …, k`. On every level `i ≤ K`, the average of the gauge transformation `v` of the finest
level at the backgrounds of `U₀` (`finestGaugeTransformAverage` at `finestBackground`, CMP 98
(78)–(80) along the contours `F`) is `1` at the sites of `Λ_{K-i}` (`levelSites`). -/
def IsAveragedGaugeConstraint (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U₀ : LevelField ι n L N K) (v : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ) : Prop :=
  ∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i,
    finestGaugeTransformAverage F L N K (finestBackground L N U₀) i v y = 1

omit [NeZero L] [NeZero N] in
/-- **Witness**: the trivial gauge transformation satisfies the constraints (1.29). -/
theorem isAveragedGaugeConstraint_one (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U₀ : LevelField ι n L N K) : IsAveragedGaugeConstraint F Ω U₀ 1 := by
  intro i _ y _
  rw [finestGaugeTransformAverage_one]
  rfl

omit [NeZero L] [NeZero N] in
/-- **The constraints (1.29) are not vacuous**: on `Λ₀`, the sites of the finest level, they are
`v = 1`. -/
theorem IsAveragedGaugeConstraint.apply_eq_one {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {U₀ : LevelField ι n L N K} {v : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ}
    (h : IsAveragedGaugeConstraint F Ω U₀ v) {y : ι → ZMod (towerSize L N K)}
    (hy : y ∈ levelSites L N K Ω K) : v y = 1 := by
  have h' := h K le_rfl y hy
  rwa [finestGaugeTransformAverage_self] at h'

end Constraint

/-! ### The relative averaged axial gauge on the domains -/

section Axial

/-- CMP 109 (PDF p. 266) writes the relative variables as the ratio of averaged contour variables,
`Ṽ′(y, x) = (V′V^{(k)})(y, x) (V^{(k)}(y, x))⁻¹`; this definition takes instead `1` as an
exponential barycenter of the relative contour variables `W(Γ) W₀(Γ)⁻¹`; the two agree at the
trivial background `W₀ = 1`, for small tolerances and contour families of small diameter
(`eventually_isDomainRelativeAxial_one_iff`). **The relative axial gauge `Ax_k(𝔅_k, U₀)`** (CMP 99a
(1.19)–(1.20)) with the averaged contour variables of CMP 109 (0.11): on every level `m + 1 ≤ K`, at
the sites `x` (not block centres) of the blocks of `Ω_{K-m}` (`domainCoarseSites`), `1` is an
exponential barycenter within `r` of the relative contour variables `W(Γ) W₀(Γ)⁻¹`, `Γ ∈ G(y, x)`,
of the averages `W = Ū^{K-m-1}`, `W₀ = Ū₀^{K-m-1}` (`relativeContourVariable`). -/
def IsDomainRelativeAxial (r : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U₀ U : LevelField ι n L N K) : Prop :=
  ∀ m < K, ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
    torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
      NormedSpace.IsExpBarycenter r
        (fun Γ : contourFamily (torusBlockOffset L (towerSize L N m) x) ↦
          ((relativeContourVariable (L := L) (N := towerSize L N m) (finestAverage L N (m + 1) U₀)
            (finestAverage L N (m + 1) U) x Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) 1

omit [NeZero L] [NeZero N] in
/-- **Witness**: every field is in the relative averaged axial gauge of itself, for `r > 0`. -/
theorem isDomainRelativeAxial_self {r : ℝ} (hr : 0 < r)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (U : LevelField ι n L N K) :
    IsDomainRelativeAxial r Ω U U := by
  intro m _ x _ _
  refine ⟨fun _ ↦ 0, fun _ ↦ by simpa using hr, fun Γ ↦ ?_, by simp⟩
  simp [relativeContourVariable]

omit [NeZero L] [NeZero N] in
/-- **The relative averaged axial gauge forces the relative contour variables**: each is within
`e^r - 1` of `1`. -/
theorem IsDomainRelativeAxial.norm_relativeContourVariable_sub_one_le {r : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {U₀ U : LevelField ι n L N K}
    (h : IsDomainRelativeAxial r Ω U₀ U) {m : ℕ} (hm : m < K)
    {x : ι → ZMod (L * towerSize L N m)} (hx : x ∉ Set.range (torusBlockCenter L (towerSize L N m)))
    (hxΩ : torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m)
    (Γ : contourFamily (torusBlockOffset L (towerSize L N m) x)) :
    ‖((relativeContourVariable (L := L) (N := towerSize L N m) (finestAverage L N (m + 1) U₀)
      (finestAverage L N (m + 1) U) x Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
        Real.exp r - 1 := by
  obtain ⟨X, hX, hU, -⟩ := h m hm x hx hxΩ
  have hΓ := hU Γ
  dsimp only at hΓ
  rw [hΓ, mul_one]
  refine (NormedSpace.norm_exp_sub_one_le (X Γ)).trans ?_
  gcongr
  exact (hX Γ).le

/-- **The absolute case is the gauge (2.2) of CMP 109**: for all small tolerances `r`, `ε` of
the barycenter, uniformly in the torus, the domains and the field, if the contour families of the
averages of `U` at the sites of the condition have diameter `< ε`, then `U` is in the relative
averaged axial gauge of the flat field iff its averaged contour variables are `1` there (the
condition of `IsDomainAxialMinimiser`). -/
theorem eventually_isDomainRelativeAxial_one_iff :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (N K : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (U : LevelField ι n L N K),
      (∀ m < K, ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
        torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
        ∀ Γ₁ Γ₂ : contourFamily (torusBlockOffset L (towerSize L N m) x),
          ‖((pathHolonomy (Pi.single · 1) (toUnitaryLevelField (finestAverage L N (m + 1) U))
            (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x)) Γ₁ :
              unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
            pathHolonomy (Pi.single · 1) (toUnitaryLevelField (finestAverage L N (m + 1) U))
              (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x)) Γ₂‖
            < ε) →
      (IsDomainRelativeAxial r Ω 1 U ↔
        ∀ m < K, ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
          torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
            levelContourVariable L N m (finestAverage L N (m + 1) U) x = 1) := by
  filter_upwards [eventually_isExpBarycenter_relativeContourVariable_one_iff (ι := ι) (n := n)
    (L := L)] with r hr
  filter_upwards [hr] with ε hε N K _ Ω U hdiam
  have key (m : ℕ) (hm : m < K) (x : ι → ZMod (L * towerSize L N m))
      (hx : x ∉ Set.range (torusBlockCenter L (towerSize L N m)))
      (hxΩ : torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m) :
      NormedSpace.IsExpBarycenter r
        (fun Γ : contourFamily (torusBlockOffset L (towerSize L N m) x) ↦
          ((relativeContourVariable (L := L) (N := towerSize L N m)
            (finestAverage L N (m + 1) (1 : LevelField ι n L N K))
            (finestAverage L N (m + 1) U) x Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) 1 ↔
        levelContourVariable L N m (finestAverage L N (m + 1) U) x = 1 := by
    rw [finestAverage_one]
    exact hε (towerSize L N m) (finestAverage L N (m + 1) U) x (hdiam m hm x hx hxΩ)
  exact ⟨fun h m hm x hx hxΩ ↦ (key m hm x hx hxΩ).1 (h m hm x hx hxΩ),
    fun h m hm x hx hxΩ ↦ (key m hm x hx hxΩ).2 (h m hm x hx hxΩ)⟩

/-- **The averaged relative gauge at every offset of a domain block**: `IsDomainRelativeAxial`
asks for the barycenter at the non-centre sites of the blocks of `Ω_{K-m}`; every offset `q` of a
block is the offset of one of its sites (`torusBlockIndex_torusBlockOffset_torusBlockCenter_add`),
and at the centre the family is the empty contour. So `1` is the barycenter of the relative contour
variables from the block centre at every offset. -/
theorem IsDomainRelativeAxial.isExpBarycenter_of_mem_blockOffsets {r : ℝ} (hr : 0 < r)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {U₀ U : LevelField ι n L N K}
    (h : IsDomainRelativeAxial r Ω U₀ U) {m : ℕ} (hm : m < K)
    {z : ι → ZMod (towerSize L N m)} (hz : z ∈ domainCoarseSites Ω m) {q : ι → ℤ}
    (hq : q ∈ blockOffsets (ι := ι) L) :
    NormedSpace.IsExpBarycenter r (fun Γ : contourFamily q ↦
      ((pathHolonomy (Pi.single · 1) (toUnitaryField (L := L) (N := towerSize L N m)
          (finestAverage L N (m + 1) U)) (torusBlockCenter L (towerSize L N m) z) Γ *
        (pathHolonomy (Pi.single · 1) (toUnitaryField (L := L) (N := towerSize L N m)
          (finestAverage L N (m + 1) U₀)) (torusBlockCenter L (towerSize L N m) z) Γ)⁻¹ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ)) 1 := by
  by_cases hq0 : q = 0
  · subst hq0
    refine ⟨fun _ ↦ 0, fun _ ↦ by simpa using hr, fun Γ ↦ ?_, by simp⟩
    obtain ⟨w, hw⟩ := Γ
    obtain ⟨o, -, -, rfl⟩ := mem_contourFamily.1 hw
    simp [axialWord_zero]
  · obtain ⟨hix, hox⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L)
      (N := towerSize L N m) z (mem_blockOffsets.1 hq)
    set x : ι → ZMod (L * towerSize L N m) :=
      torusBlockCenter L (towerSize L N m) z + fun ν ↦ (q ν : ZMod (L * towerSize L N m))
      with hxdef
    have hx : x ∉ Set.range (torusBlockCenter L (towerSize L N m)) := by
      rintro ⟨z', hz'⟩
      have h' := congrArg (torusBlockOffset L (towerSize L N m)) hz'
      rw [torusBlockOffset_torusBlockCenter, hox] at h'
      exact hq0 h'.symm
    have hb := h m hm x hx (by rw [hix]; exact hz)
    rw [hox] at hb
    simpa only [relativeContourVariable, hix] using hb

end Axial

/-! ### The gauge correction on the domain gauge -/

section DomainCorrection

variable {L : ℕ}

variable (n L) in
/-- **CMP 98 (89) and CMP 99a (1.20) agree on the domain gauge**: for all small `r > 0`, if `U` is
in the averaged relative axial gauge of `U₀` on the domains (`IsDomainRelativeAxial`), the
exponent of the gauge correction `g(y) = (R₀,y V₁)‾` of CMP 98 (89) vanishes at the centre of
every block of every `Ω_{K-m}`, so `g = 1` there and the two relative averages coincide. -/
theorem exists_contourAverage_localLog_relative_eq_zero_of_isDomainRelativeAxial [NeZero L] :
    ∃ r₀ > 0, ∀ {r : ℝ}, 0 < r → r ≤ r₀ → ∀ (N K : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (U₀ U : LevelField ι n L N K),
      IsDomainRelativeAxial r Ω U₀ U → ∀ m < K, ∀ z ∈ domainCoarseSites Ω m,
        contourAverage contourFamily L (fun _ Γ ↦ NormedSpace.localLog ℂ (Matrix n n ℂ)
          ((pathHolonomy (Pi.single · 1) (toUnitaryField (L := L) (N := towerSize L N m)
              (finestAverage L N (m + 1) U)) (torusBlockCenter L (towerSize L N m) z) Γ *
            (pathHolonomy (Pi.single · 1) (toUnitaryField (L := L) (N := towerSize L N m)
              (finestAverage L N (m + 1) U₀)) (torusBlockCenter L (towerSize L N m) z) Γ)⁻¹ :
                unitary (Matrix n n ℂ)) : Matrix n n ℂ)) = 0 := by
  obtain ⟨r₀, hr₀, h⟩ := exists_contourAverage_localLog_relative_eq_zero (ι := ι)
    (Matrix n n ℂ) L
  exact ⟨r₀, hr₀, fun {r} hr hrr₀ N K _ Ω U₀ U hax m hm z hz ↦ h hrr₀ (Pi.single · 1) _ _ _
    fun q hq ↦ hax.isExpBarycenter_of_mem_blockOffsets hr hm hz hq⟩

end DomainCorrection

end LargeField

end LatticeGauge

/-- info:
'LatticeGauge.exists_forall_contourAverage_localLog_relative_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_forall_contourAverage_localLog_relative_eq_zero

/-- info:
'LatticeGauge.exists_contourAverage_localLog_relative_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_contourAverage_localLog_relative_eq_zero
