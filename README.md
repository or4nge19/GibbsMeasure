# Gibbs Measures

[![.github/workflows/push.yml](https://github.com/or4nge19/GibbsMeasure/actions/workflows/push.yml/badge.svg)](https://github.com/or4nge19/GibbsMeasure/actions/workflows/push.yml)
[![Gitpod Ready-to-Code](https://img.shields.io/badge/Gitpod-ready--to--code-blue?logo=gitpod)](https://gitpod.io/#https://github.com/or4nge19/GibbsMeasure)

## The `carrier` branch

This branch is the host of [lgt](https://github.com/or4nge19/lgt)'s Euclidean QFT work. On top of
the Gibbs-measure library it contains:
- lattice gauge theory on tori: the Wilson measure, reflection positivity and chessboard bounds,
  volume transfer;
- Bałaban's renormalization group for SU(N): averaging, background fields, multiscale propagators,
  the small- and large-field steps;
- the QED₃ chamber construction: chamber Dirac operators, Gaussian domination, the RG of the QED₃
  manuscripts.

Lean `v4.34.1`, `module` throughout. No `sorry` and no project axiom. Author of this branch's
additions: Matteo Cipollina.

The purpose of this repository is to *digitise* some mathematical definitions, theorem statements
and theorem proofs. Digitisation, or formalisation, is a process where the source material,
typically a mathematical textbook or a pdf file or website or video, is transformed into definitions
in a target system consisting of a computer implementation of a logical theory (such as set theory
or type theory).

## The source

The definitions, theorems and proofs in this repository are taken from the book [Gibbs Measures and
Phase Transitions](https://doi.org/10.1515/9783110250329) by Hans-Otto Georgii.

The goal is to follow Georgii's four basic questions about the set `G(γ)` of Gibbs measures for a
specification `γ` (Section 1.2): (A) how to construct specifications, (B) when `G(γ)` is non-empty
(Chapter 4), (C) for which `γ` it is a singleton (Chapter 8), and (D) what its structure is when it
is not (Chapters 6, 7 and Parts II–IV). Non-uniqueness is the subject of the book: `|G(Φ)| > 1` is a
phase transition, so there is no global uniqueness theorem to prove.

## The target

The formal system which we are using as a target system is Lean's dependent type theory. Lean is a
project being developed by the [Lean FRO](https://lean-lang.org/fro).

## Content

Chapter 1 is essentially complete: specifications (1.23), Gibbs measures and the DLR equation
(1.24), the independent specification with `G(λ_·) = {λ^S}` (1.25), λ-modifications and
Proposition (1.30). Remark (1.25) is a corollary of a general fact rather than a computation:
a specification with a **free measure** `μ₀` — `γ_Λ(A|η) = μ₀(A)` for `A ∈ 𝓕_Λ`, Georgii's
`λ_Λ(A|η) = λ^S(A)` — has at most one Gibbs probability measure, namely `μ₀`, and has one exactly
when `μ₀` makes `𝓕_Λ` and `𝓕_{Λᶜ}` independent for every finite `Λ`
(`Specification.eq_of_hasFreeMeasure`, `Specification.isGibbsMeasure_iff_indep_of_hasFreeMeasure`).
Remark **(1.28)(2)**: for positive densities the null events of `𝓕_Δ` are those of the reference
kernel, so all Gibbs measures of a λ-specification share them
(`IsGibbsMeasure.lambdaSpecification_null_iff`).

Chapter 2: potentials, Hamiltonians and the Boltzmann pre-modification (2.1)–(2.6); the space `ℬ` of
absolutely summable potentials (2.11)–(2.14) and the Gibbsian specification `γ^Φ` for `Φ ∈ ℬ` (2.9);
the quasilocal algebra (2.20)–(2.23); and Proposition (2.24)(a)(b) with Example (2.25), so `γ^Φ` is
quasilocal for every `Φ ∈ ℬ` — with (2.24)(b) at Georgii's hypotheses: measurable quasilocal
Hamiltonians, not assumed bounded, over a resampling reference specification or a σ-finite
a-priori measure (`Specification/Quasilocality.lean`).

Chapter 4: the topology of local convergence (4.2) with Hausdorffness (4.3)(1) and the
characterisation by local observables (4.3)(2); the necessary condition (4.4), equicontinuity
(4.5) and local equicontinuity (4.6); the cluster-point Proposition (4.9) via the Kolmogorov
extension theorem (ported from
[kolmogorov_extension4](https://github.com/RemyDegenne/kolmogorov_extension4)); compactness of
uniformly dominated sets (4.10) and of the whole space of random fields for a finite state space
(4.11)(2); the existence backbone: Theorem (4.17) (limit and cluster-point forms), Comment (4.18)
(thermodynamic limits of quasilocal specifications are Gibbs measures) and Theorem (4.22); and
**Theorem (4.23)(a)**: over a standard Borel state space, for every `Φ ∈ ℬ` the set `G(Φ)` is
non-empty and compact in the topology of local convergence (via the density bound
`ρ_Λ ≤ e^{2|β|‖Φ‖_Λ}` of (4.14)(1) and closedness of `G(γ)` from (4.17)).

Example (4.11)(1): relative compactness of `G(γ)` for bounded-density modifications of the
independent specification.

**First concrete model**: the nearest-neighbour pair potential on a locally finite graph
(`Potential.nearestNeighbourPair`) and the Ising model over `Bool` spins
(`GibbsMeasure/Model/Ising.lean`) — on any countable locally finite graph, in particular on the
lattice `ℤ^d`, the Ising model has a Gibbs measure at every coupling, external field and inverse
temperature, and its set of Gibbs measures is compact in the topology of local convergence
(`latticeIsingGibbsMeasure_nonempty`, `isCompact_setOf_latticeIsingGibbsMeasure`).

Proposition (4.19): uniform convergence `γ^{Φⁱ} → γ^Φ` of Gibbsian specifications from
convergence of the Hamiltonians, with Georgii's quantitative bound
`‖γ^{Φⁱ}_Λ f − γ^Φ_Λ f‖ ≤ 2‖f‖(e^{|β|‖H^{Φⁱ−Φ}_Λ‖} − 1)`; the general net results
**Theorem (4.12)** and **Corollary (4.13)** (eventually-bounded densities on a set of
eventually-full measure; confinement
boxes `K_ℓ^Δ`, in density and Hamiltonian forms) with the bounded-density Comment (4.14)(1)
derived as a corollary; Example (4.20)(1) **free boundary conditions** (the truncated potential
`Φ^Δ`, the tail estimate `‖H^{Φ^Δ−Φ}_Λ‖ ≤ ∑_{A∩Λ≠∅, A⊄Δ}‖Φ_A‖ → 0`, cluster points of the
free-boundary net are Gibbs, and — since the truncation densities are `Δ`-uniformly bounded —
free-boundary thermodynamic limits exist unconditionally over standard Borel state spaces; the
truncations `Φ^Δ` converge to `Φ` in the topology of `ℬ`);
Theorem (4.23)(b) in per-volume and Georgii's per-site forms; and **Theorem (4.23)(c)–(d)**:
the space `ℬ` of absolutely summable potentials (indexed, as in Georgii, by the nonempty finite
sets: `Φ ∅ = 0`) as a separated seminormed `ℝ`-module (per-site seminorms, `WithSeminorms`
topology, `T1`; for countable `S` metrizable and **complete** — Georgii's (2.11) Fréchet
space — with the measurable locus `BSpace` a closed, hence complete, subspace), the Gibbs correspondence
`𝒢 : ℬ → 𝒫(Ω,𝓕)` has closed graph, and `𝒢⁻¹(F)` is closed for every closed `F` — so
**Theorem (4.23) is complete** (throughout, for a probability a-priori measure: Georgii's
finite-`λ` case, WLOG by his Remark (1.28)(3)).

Remark (4.3)(3): for finite `E` (and countable `S`) the topology of local convergence is
metrizable — indeed `WithLocalConvergence S E` is compact metrizable, hence Polish
(`GibbsMeasure/Topology/Metrizable.lean`).

Example (4.16): a genuine (proper, consistent) specification — a single particle at a uniformly
random site — with **no Gibbs measure**; it is not quasilocal (`not_isQuasilocal_specification`),
so quasilocality cannot be dropped from (4.17)/(4.22).

Chapter 5, §5.1 and §5.2: everything in (5.1)–(5.13), (5.17)(1)–(2), (5.18) and (5.20)(1)–(3) is
formalised; Theorem **(5.19)**, Georgii's counterpart to the general
existence theorem (4.22) — a locally equicontinuous net of Cesàro averages of `I`-invariant
finite-volume distributions has a cluster point in `𝒢_I(γ)` — is
`GibbsMeasure/Specification/InvariantExistence.lean`, and the finite-`E` shift-invariant existence
of (5.17)(1)/(5.20)(1) is now derived from it rather than proved directly. Definition **(5.21)**,
broken symmetries, is `GibbsMeasure/Specification/BrokenSymmetry.lean`, with the two-dimensional
phase transition as an instance in `GibbsMeasure/Model/SymmetryBreaking.lean`: at `β ≥ log 3` the
spin flip is a symmetry of the zero-field specification and is broken, which by Georgii's remark
after (5.21) gives non-uniqueness without going through the two explicit phases. The abelian
branch of Theorem **(5.15)(ii)** and Corollary **(5.16)** — an `I`-invariant specification with
`𝒢(γ)` non-empty and compact and `I` abelian has an `I`-invariant Gibbs measure — is
`GibbsMeasure/Specification/InvariantExistenceGroup.lean`
(`exists_mem_GP_and_forall_measurePreserving_of_commute`), by Følner averaging over the abelian
group (`GibbsMeasure/Mathlib/GroupTheory/Foelner.lean` supplies the Følner sets Mathlib's
`IsFoelner` lacks a producer for). The other branch **(5.15)(i)** is proved in the same file at
the hypothesis its proof actually uses — a *left-invariant probability measure* on the acting
group, `exists_mem_GP_and_forall_measurePreserving_of_invariantWeight` — with the compact-group
case (`..._of_compactGroup`) as the corollary in which Haar measure supplies the weight; neither
needs `𝒢(γ)` compact. The two-subgroup `I₁ ∘ I₀` form of (5.15) is proved in both branches
(`exists_mem_GP_and_forall_measurePreserving_of_commute_of_measurePreserving`,
`exists_isGibbsMeasure_and_forall_map_eq_of_invariantWeight_of_map_eq`), with the
(5.17)(2)-shaped Ising instance (shift- and spin-flip-invariant Gibbs measure at `h = 0`).
Georgii's (ii) is now proved at his own hypotheses — commutativity *modulo* `I₀`
(`τ₁ ∘ τ₂ = τ₂ ∘ τ₁ ∘ τ₀` with `τ₀ ∈ I₀`), `I₀` normalised by `I₁`, and `𝒢_{I₀}(γ)` compact rather
than `𝒢(γ)` (`exists_mem_GP_and_forall_measurePreserving_sup_of_commute_mod_of_measurePreserving`).
Georgii runs a Markov–Kakutani average over `ℤⁿ`; here the generators are adjoined one at a time,
each step a Følner average over the cyclic group `{τ^k}` — whose transport law is `zpow_add`, so
the commutation hypothesis is needed only to keep the previously gained invariance — and the
finite subsets of `I₁` are combined by the finite intersection property in the compact
`𝒢_{I₀}(γ)`. The Følner theorem was generalised in place for it: the composition law is required
only after transporting the starting measure (`map_transAverage_of_transportLaw`), which is what
"homomorphism modulo `I₀`" delivers. In detail: Georgii's
transformation group `T` of configuration space ((5.1),
`GibbsMeasure/Prereqs/Transformation.lean`), its action on potentials ((5.3), `Potential.map`,
with the Hamiltonian/norm/Boltzmann-factor transport of (5.6)(c)), on specifications ((5.4),
(5.5), `Specification.map`, `GibbsMeasure/Specification/Transformation.lean`) and on Gibbs
measures ((5.10), (5.11)); `τ`-invariant specifications ((5.7)); the independent specification
is invariant under `λ`-preserving transformations ((5.6)(a)); the invariant random fields and
the invariant Gibbs measures are `L`-closed ((5.12), (5.13),
`GibbsMeasure/Specification/InvariantFields.lean`); Proposition (5.6)(c) and Corollary (5.9)(b)
at the level of specifications — `γ^{τΦ} = τ(γ^Φ)` for `λ`-preserving `τ`, so a `τ`-invariant
potential has a `τ`-invariant Gibbsian specification (`GibbsMeasure/Potential/GibbsTransformation.lean`);
the Ising specification on `ℤ^d` is shift-invariant, and a unique Ising Gibbs measure is
shift-invariant ((5.11)); Proposition (5.18) (cluster points of averaged Gibbs distributions
are invariant, `GibbsMeasure/Specification/Average.lean`) and Example (5.20)(1) on `ℤ^d`
(`GibbsMeasure/Model/ShiftAverage.lean`): cube-averaged finite-volume Gibbs distributions with a
constant boundary condition cluster at **shift-invariant Gibbs measures**, which therefore exist
for every shift-invariant quasilocal specification over a finite state space — in particular
the Ising model on `ℤ^d` has a shift-invariant Gibbs measure at every coupling, field and
temperature (`exists_latticeIsing_mem_GP_forall_measurePreserving_shift`, Georgii (5.17)(1)); the shift `θ_j` on `ℤ^d`, shift-invariant
potentials and the closed subspace `ℬ_Θ` ((5.2)(1), (5.8)); the Ising potential on `ℤ^d` is
shift-invariant.

Proposition **(5.18)** is proved in Georgii's full generality, with the transformations `τ_α`
varying along the net — the form Example (5.20)(3) needs, since there `τ_N` is the
`Δ_N`-periodic modification of `τ`. Example **(5.17)(2)** adds a *finite* group of site
automorphisms to the shift invariance
(`exists_isGibbsMeasure_shift_and_siteEquiv_invariant`): Georgii's reflection group `R` does not
commute modulo the shifts, so this is branch (i) of (5.15), with the uniform measure on a finite
group as the invariant weight (Mathlib's `uniformOn Set.univ`, shown left invariant); the general fact behind it is that an
additive site bijection conjugates shifts into shifts, `τ_e ∘ θ_j = θ_{ej} ∘ τ_e`. Example
**(5.20)(2)**, free boundary conditions, is
`mem_GP_and_measurePreserving_of_mapClusterPt_truncation`: cluster points of the truncated-potential
net are `I`-invariant Gibbs measures whenever `Φ` is `I`-invariant and the spatial parts of `I`
fix the volumes, because truncation transports (`Potential.map_truncation`) and (5.18) applies
with the one-element family `{Δ_n}`, whose Følner ratio is zero. Example **(5.20)(3)**, periodic
boundary conditions (`GibbsMeasure/Model/PeriodicSymmetry.lean`), needed Georgii's periodic
modification `τ_N` of a *transformation*, `i ↦ π(τ_* π i) + (i − π i)` — a bijection whose
inverse is the periodic modification of `τ⁻¹` — and the identity `σ̃_Δ ∘ τ_N = τ ∘ σ̃_Δ`, from
which the periodic modification of a `τ`-invariant potential is `τ_N`-invariant; then (5.18)
with the varying `τ_N`. The boundary fields are arbitrary, as Georgii says; `I` need only be a
set; the reflection group `R` is replaced by all lattice automorphisms.

Prerequisites filled for Chapter 3 (uniqueness on `ℤ`, Theorem (3.5)), all absent from Mathlib:
the Perron–Frobenius theorem for positive matrices
(`GibbsMeasure/Mathlib/LinearAlgebra/Matrix/PerronFrobenius.lean`, Collatz–Wielandt), Doeblin's
ergodic theorem for positive stochastic matrices (`.../Doeblin.lean`) and Georgii's Theorem
(1.33) — a specification is determined by its singleton kernels
(`GibbsMeasure/Specification/Singleton.lean`).

Two further Mathlib shims: **Pratt's lemma** (dominated convergence against a *varying* `L¹`
bound) and **Scheffé's lemma**
(`GibbsMeasure/Mathlib/MeasureTheory/Integral/DominatedConvergence.lean`), used for (7.12)(c);
and **stochastic domination** of measures — `Measure.StochasticallyLE`, monotone observables
integrate monotonically, and two comparable measures of equal mass agreeing on a generating
family of upper sets are equal
(`GibbsMeasure/Mathlib/MeasureTheory/Order/StochasticDomination.lean`) — together with the form
of **Holley's inequality** in which correlation inequalities are applied to boundary conditions
(`GibbsMeasure/Mathlib/MeasureTheory/Order/Holley.lean`, `sum_indicator_le_of_holley`, built on
Mathlib's `holley` in `Mathlib/Combinatorics/SetFamily/FourFunctions.lean`).

**Theorem (7.26), the extreme decomposition**: over a standard Borel state space, every Gibbs
measure is the barycentre of a unique probability weight on the extreme Gibbs measures, and
`μ ↦ w_μ` is an affine bijection `𝒢(γ) ≃ 𝒫(ex 𝒢(γ))`
(`GibbsMeasure/Specification/ExtremeDecomposition.lean`: `exists_unique_weight_extremePoints`,
`extremeDecomposition`, `bijOn_weightOf`, `weightOf_add_smul`). Its ingredients: Georgii's
`(𝒫, 𝒜)`-kernels and the Dynkin uniqueness of the representing weight, Proposition (7.22)
(`GibbsMeasure/Specification/PAKernel.lean`); the `μ`-independent `(𝒢(γ), 𝒯)`-kernel of
Proposition (7.25), built from Lévy's downward theorem and Mathlib's CDF-to-kernel
disintegration (`GibbsMeasure/Specification/GibbsKernel.lean`); and Theorem (7.7)(a).
Its corollaries (`GibbsMeasure/Specification/ExtremeCorollaries.lean`): **(7.28)** every symmetry
of `γ` commutes with the decomposition (`w_{τ(μ)} = τ(w_μ)`, and `μ` is `τ`-invariant iff `w_μ`
is); **(7.7)(d)/(7.29)** distinct extreme Gibbs measures are mutually singular, and
`|ex 𝒢(γ)| ≥ N` iff `𝒢(γ)` contains `N` linearly independent measures; **(7.30)** for finite `E`
and quasilocal `γ`, `𝒢(γ)` is the closed convex hull of the limiting Gibbs measures `𝒢_lim(γ)`.
Georgii's abstract setting of Remark **(7.13)** is `GibbsMeasure/Specification/Abstract.lean` and
`GibbsMeasure/Specification/AbstractPAKernel.lean`: an `AbstractSpecification` is any consistent
family of proper probability kernels from a decreasing family of sub-σ-algebras, with (7.7)(a)/(b)
and the `(𝒫, 𝓣)`-kernel of (7.25) proved at that level. Its payoff is §7.2–7.3 on exchangeability
(`GibbsMeasure/Specification/HewittSavage.lean`, `GibbsMeasure/Specification/DeFinetti.lean`):
Example **(7.16)**, the exchangeable distributions as the invariant measures of the symmetrisation
kernels; the **Hewitt–Savage zero-one law** of Example (7.16) (`measure_symmetric_eq_zero_or_one`); the
identification `ex 𝒫_I` = i.i.d. product measures, Georgii's equation **(7.17)**
(`mem_extremePoints_exchangeable_iff`) — the
substantial half over an *arbitrary* state space, via a subtraction-free symmetrisation estimate
obtained from group translations alone, with no counting of injections; and **de Finetti's theorem
in the version of Dynkin (7.31)** (`existsUnique_mixing_of_isExchangeable`): over a standard Borel
state space every exchangeable probability measure on `E^ℕ` is `∫ λ^ℕ m(dλ)` for a unique
probability measure `m` on `𝒫(E, ℰ)`, the mixture taken as `Measure.bind`. Mathlib has neither
exchangeability nor de Finetti; the new Mathlib-facing prerequisite is
`Measure.measurable_infinitePi` (`GibbsMeasure/Mathlib/Probability/ProductMeasure.lean`), the
measurability of the infinite product measure in its parameters.

Examples **(7.14)** and **(7.15)** come with them. (7.14) is Kolmogorov's zero-one law: the tail
σ-algebra of `⨂ᵢ αᵢ` is trivial, proved from the cofinite-limsup description of `𝓣` and so with
**no countability assumption on `S`** (`forall_tail_measure_eq_zero_or_one_infinitePi`), together
with Georgii's own route — `𝒢(λ_·) = {λ^S}` and its inhomogeneous form `𝒢(isssdFamily ν) =
{⨂ᵢ νᵢ}` (`G_isssd_eq_singleton`, `G_isssdFamily_eq_singleton`), hence extremality. The general
independence input, `⨂ᵢ μᵢ` makes the coordinates inside a set independent of those outside it
for an arbitrary index type, is `ProbabilityTheory.indep_cylinderEvents_compl_infinitePi`.
(7.15): the stationary Markov chain is extreme in `𝒢(γ_P)` and trivial on `𝓣`
(`stationaryChain_mem_extremePoints_G`, `forall_tail_stationaryChain_eq_zero_or_one`).

Examples **(7.18)** and **(7.19)**, product specifications
(`GibbsMeasure/Specification/ProductSpecification.lean`): on the disjoint union `S₁ ⊕ S₂` of two
site sets, `γ¹ × γ²` is a specification with `γ_Λ(·|ω¹ω²) = γ¹_{Λ∩S₁}(·|ω¹) × γ²_{Λ∩S₂}(·|ω²)`,
products of Gibbs measures are Gibbs, and `ex 𝒢(γ¹ × γ²) = {μ¹ × μ² : μᵏ ∈ ex 𝒢(γᵏ)}` — a
bijection, so `|ex 𝒢|` multiplies and an iterated product prescribes the number of phases. Two
general facts came out of it: properness of a parallel composition of kernels with Fubini for
parallel binds, and the zero-one law for a product measure over a *double* intersection of
σ-algebras (`Measure.prod_apply_eq_zero_or_one_iInf`) — the product of the two tail σ-algebras is
strictly too small to contain the tail of `E^{S₁ ⊕ S₂}`, which is the trap in Georgii's one-line
"it follows from the definition of product σ-algebras".

**Theorem (7.12)**: for an extreme Gibbs measure `μ` the finite-volume distributions
`γ_{Λ_n}(·|ω)` converge to `μ` for `μ`-a.e. `ω` (setwise, and in the topology of local
convergence for finite `E`), so `ex 𝒢(γ) ⊆ 𝒢_lim(γ) ⊆ 𝒢(γ)` (`GibbsMeasure/Specification/LocalLimits.lean`).
**Theorem (7.12)(c)**, the uniform form, is proved too, over an arbitrary measurable state space
(`GibbsMeasure/Specification/UniformLocalLimits.lean`): for a λ-specification `γ = ρ λ` and
`μ ∈ ex 𝒢(γ)`, the convergence `γ_{Λ_n}(·|ω) → μ` holds for `μ`-a.e. `ω` **in total variation on
the events of each finite volume `Δ`**, `sup {|γ_{Λ_n}(A|ω) − μ(A)| : A ∈ 𝓕_Δ} → 0`
(`ae_tendsto_iSup_ofReal_abs_sub`,
`GibbsMeasure.ae_tendsto_iSup_ofReal_abs_sub_of_mem_extremePoints_G`, and
`ae_tendsto_iSup_ofReal_abs_sub_lambdaSpecification` for the λ-specifications of Definition
(1.27)) — Georgii's own argument, run through the densities via Lévy's downward theorem and
Scheffé's lemma.

**Theorem (6.9), the two-dimensional Ising phase transition** — the theorem the book is named
for. Both assertions of the numbered theorem are proved.

*Second assertion* (`GibbsMeasure/Model/PhaseTransition.lean`): for every `β ≥ 8 log 2` the
ferromagnetic Ising model on `ℤ²` with coupling `1` and no external field has two *distinct*
shift-invariant Gibbs measures `μ₊ ≠ μ₋ = τ(μ₊)` (`τ` the spin flip) with
`μ₊(σ₀ = -1) < 1/2 < μ₋(σ₀ = -1)`, hence `|𝒢(βΦ)| > 1`
(`exists_two_shiftInvariant_gibbs` with the explicit threshold,
`nontrivial_GP_isingSpecification_of_large_beta`), and spontaneous magnetisation
`∫ σ₀ dμ₋ < 0 < ∫ σ₀ dμ₊` (`exists_spontaneous_magnetisation`).

*First assertion* (`GibbsMeasure/Model/LowTemperatureLimit.lean`):
`lim_{β→∞} d(𝒢_Θ(βΦ), δ_±) = 0` (`tendsto_localDistSet_shiftInvariantGibbs_dirac`), where `d` is
the metric of Georgii Remark (4.3)(3) for the topology of local convergence — built here as a
genuine `MetricSpace` instance inducing that topology (`localDist`, `localMetricSpace`) — via
`tendsto_r_atTop` and Georgii's estimate `|μ₊(f) − δ₊(f)| ≤ 2‖f‖ |Λ| r(β)`
(`abs_integral_plusPhase_sub_le`).

Its Peierls prerequisites, all topology-free: the contour machinery on `ℤ²` (`GibbsMeasure/Model/Contours.lean`) — plaquette
adjacency of bonds (Georgii's dual bonds sharing a dual vertex), the unique infinite component
of a finite set's complement, and **Lemma (6.14)**: the outer edge boundary of a finite
connected set is connected in the plaquette-adjacency graph, proved by an explicit `ℤ/2`
coboundary argument (Timár's cycle-space step made elementary) instead of Georgii's appeal to
the Jordan curve theorem; and (`GibbsMeasure/Model/PeierlsEstimate.lean`) the Ising
energy–contour identity `H_Λ(ζ) = -(|B_Λ| - 2|B_Λ ∩ B*(ζ)|)`, the flip estimate (6.15) in
edge-boundary form `γ_Λ^{βΦ}(∂D ⊆ B*(·) | ω) ≤ e^{-2β|∂D|}` (for every real `β`), and the
contour counting (6.13).

Georgii's **own** contour count is proved in `GibbsMeasure/Model/SharpContours.lean`: the
degree-two property `n_c(u) = 2` for the outer boundary of a finite connected set — all four
cases, including the one Georgii settles with the Jordan curve theorem, here by a mod-2 argument
with no topology — the resulting circuit structure, and hence `ℓ · 3^{ℓ−1}` circuits of length
`ℓ` through a fixed bond, against the crude `4096^ℓ` for arbitrary plaquette-connected bond
sets. With it, `GibbsMeasure/Model/SharpPhaseTransition.lean` re-derives (6.9) at
**`β ≥ log 3 ≈ 1.099`** instead of `8 log 2 ≈ 5.545`
(`exists_two_shiftInvariant_gibbs_sharp`, `ising_two_dimensional_phase_transition_sharp`), the
two temperature ranges remaining disjoint since `1/4 < log 3`.

**Chapter 8, Dobrushin's uniqueness condition.** Dobrushin's interdependence matrix `C(γ)`
((8.5)) and his condition of weak dependence ((8.6)); the oscillation calculus (8.14)/(8.15),
the estimates (8.16)/(8.17) and Lemma (8.18); the **comparison theorem (8.20)**; and
**Theorem (8.7)** in full: under Dobrushin's condition `|𝒢(γ)| ≤ 1`, and `= 1` over a standard
Borel state space — the existence half coming from Georgii's conditioned specification (8.22) and
the Cauchy argument of (8.23) (`GibbsMeasure/Specification/DobrushinUniqueness.lean`:
`existsUnique_mem_GP_of_isDobrushin_of_standardBorel`). Dobrushin's condition is formalised as
Georgii states it in (8.6) — quasilocality *and* `c(γ) < 1`; his Example (2.27) — now formalised — has `C(γ) ≡ 0`
yet uncountably many Gibbs measures, so the first conjunct is not decorative:
`GibbsMeasure/Specification/GluedFamily.lean` builds Remark (2.26), the specification glued from a
measurable family along a tail-measurable parameter, and `GibbsMeasure/Model/Exchangeable.lean`
gives the Bernoulli instance with `interdep_gammaEx i j = 0`, `not_countable_gibbsMeasures` and
`not_isQuasilocal_gammaEx`, packaged as
`exists_not_countable_gibbsMeasures_of_tsum_interdep_lt_one`. Deleting quasilocality from (8.6)
would therefore make (8.7) false. The criterion **(8.8)** —
`sup_i ∑_{A ∋ i} (|A| − 1) δ(Φ_A) < 2` implies Dobrushin's condition, with Georgii's sharp
constant 2, proved at Georgii's hypotheses: a σ-finite non-zero a-priori measure and a merely
λ-admissible potential, with the self-potential unrestricted
(`Dobrushin.isDobrushin_gibbsSpecificationOfSigmaFiniteAdmissible`; the quasilocality input is
Proposition (2.24)(b) at Georgii's hypotheses — unbounded quasilocal Hamiltonians — in
`GibbsMeasure/Specification/Quasilocality.lean`) — and its instance for the
Ising model, `isDobrushin_isingSpecification`
(`GibbsMeasure/Model/IsingDobrushin.lean`). Together with (6.9) this brackets the critical
temperature of the two-dimensional Ising ferromagnet from both sides: uniqueness at high
temperature, non-uniqueness at low temperature. Griffiths' monotonicity — the GKS inequalities
(`GibbsMeasure/Model/GKSInequalities.lean`: `corr_nonneg`, `corr_mul_corr_le`, `corr_mono`,
`corr_mono_beta`, `plusMagnetisation_mono`) — turns the bracket into a critical inverse
temperature: `β_c := inf {β ≥ 0 : |𝒢(βΦ)| > 1}` is a well-defined real number with
`artanh(1/4) ≤ β_c ≤ log 3`, and **both** halves are unconditional: uniqueness for every
`0 ≤ β < β_c` and
non-uniqueness for every `β_c < β` (`GibbsMeasure/Model/SharpCriticalTemperature.lean`:
`isingBetaC`, `isingBetaC_mem_Icc`, `existsUnique_of_lt_isingBetaC`, `nontrivial_of_isingBetaC_lt`,
`ising_sharp_phase_transition`). What used to be the hypothesis `IsUpperSet isingNonUniqueness` is
now the theorem `isUpperSet_isingNonUniqueness`, because the **Lebowitz–Martin-Löf/Ruelle
equivalence** `|𝒢(βΦ)| > 1 ↔ μ₊^β(σ₀) > 0` — which Georgii cites without proving it — is proved in
`GibbsMeasure/Model/LebowitzMartinLof.lean`
(`nontrivial_GP_ising2D_iff_spontaneousMagnetisation_pos`). Nothing is asserted at `β = β_c`.
Onsager's exact value `β_c = ½ log(1+√2)` is not proved here. Georgii states it in the remarks
after (6.9) without proof, referring to the Bibliographical Notes.

Two different senses of "sharp" occur in these names and should not be conflated. In
`ising_sharp_phase_transition` it means the *dichotomy* is sharp: a single threshold `β_c` with
uniqueness strictly below and non-uniqueness strictly above. In `SharpPhaseTransition.lean` and
`exists_two_shiftInvariant_gibbs_sharp` it means the *Peierls threshold* has been sharpened, from
`8 log 2` to `log 3`, by replacing the `4096^ℓ` contour count with Georgii's `ℓ·3^(ℓ-1)`. **`log 3`
is a sufficient contour-counting threshold, an upper bound for `β_c`, not the critical value.** The
proved bracket is `1/4 ≤ β_c ≤ log 3`; Onsager's `½ log(1+√2) ≈ 0.4407` lies inside it and is not
proved.

That equivalence rests on two new pieces. **Holley's inequality for the Ising ferromagnet**
(`GibbsMeasure/Model/IsingFKG.lean`): the finite-volume distribution is stochastically increasing
in the boundary condition, hence decreasing in the volume under the all-plus condition. It reduces
to submodularity of the Hamiltonian, `H_Λ(η ⊓ ζ) + H_Λ(η ⊔ ζ) ≤ H_Λ(η) + H_Λ(ζ)`, because
`juxt Λ ω ζ ⊓ juxt Λ ω' ξ = juxt Λ ω (ζ ⊓ ξ)` for `ω ≤ ω'` collapses the boundary bonds into the
interior ones. And the **plus state as a genuine monotone limit** — not a compactness cluster point
— with the sandwich `μ₋ ≼ μ ≼ μ₊` for every Gibbs measure (`GibbsMeasure/Model/PlusPhase.lean`:
`plusState`, `tendsto_measure_plusState`, `plusState_mem_GP`, `stochasticallyLE_plusState`). No
coupling theorem is used: two stochastically comparable measures of equal mass that agree on a
generating family of upper sets are equal
(`GibbsMeasure/Mathlib/MeasureTheory/Order/StochasticDomination.lean`), so Strassen's theorem —
absent from Mathlib — is not needed.

**Chapter 8 beyond Dobrushin.** Proposition **(8.38)** is a uniqueness criterion for an *arbitrary*
specification: if some `c > 0` makes every cylinder event `A` admit a volume `Λ` with
`γ_Λ(A|ζ) ≥ c γ_Λ(A|η)` for all boundary conditions, then `|𝒢(γ)| ≤ 1`
(`GibbsMeasure/Specification/OneDimensionalUniqueness.lean`,
`subsingleton_G_of_isUniformlyDominated`). Theorem **(8.39)**, uniqueness in one dimension under
decay of the interaction, is its corollary, at Georgii's own hypotheses: Definition (2.2)
summability rather than absolute summability, any σ-finite non-zero λ-admissible a priori measure,
and both `S = ℤ` and `S = ℕ` — through `HasBoundedBoundary`, an abstraction of "exhausted by
intervals with a bounded number of boundary sites". Georgii's Comments (8.41) come with it, ending
in `subsingleton_G_lambdaSpecification_of_pair_rpow_le`: a shift-invariant pair potential on `ℤ`
with `δ(Φ_{0,n}) ≤ c n^{-p}`, `p > 2`, has at most one Gibbs measure — uniqueness far past the
nearest-neighbour Markov case of (3.5). The second half of (8.39), `|𝒢(Φ)| = 1` rather than
`≤ 1`, follows Georgii's own reduction and is proved at his hypotheses
(`existsUnique_mem_GP_lambdaSpecification_of_iSup_oscSpan_ne_top`). It needs three things that
were missing. §2.4, equivalence of potentials, is `GibbsMeasure/Potential/Equivalence.lean`, with
`isAbsolutelySummable_centre_iff`: the class of `Φ` meets `ℬ` exactly when `∑_{A ∋ i} δ(Φ_A) < ∞`
at every site — the sharp form of Georgii's normalisation `‖Φ_A‖ = δ(Φ_A)/2`. Under (8.40) that
holds for the many-body part, since a volume of at least two sites containing `i` spans `i` or its
predecessor. And the self-energies `Φ_{i}` are absorbed into per-site a priori measures
`λ_i = e^{-β Φ_{i}} λ`, over which (4.23)(a) is re-proved
(`GibbsMeasure/Potential/PerSiteExistence.lean`); their integrability is λ-admissibility at
`Λ = {i}`. Getting there generalised the existence machinery off the homogeneous reference
measure: `Specification.IsResampling` for quasilocality, `Specification.HasFreeMeasure` for local
equicontinuity. The a priori measure is any `λ ∈ 𝓜(E,ℰ)`, as in the book: Georgii's own (4.23)
assumes `λ` finite, and (8.39) reaches the σ-finite case because the measures `e^{-βΦ_{i}}λ` the
reduction produces are themselves finite — which is how it is done here too.

Chapter 4 is complete: Proposition **(4.15)** (a cluster point of a locally equicontinuous
sequence is a subsequential limit, `GibbsMeasure/Topology/Subsequence.lean`) and Example
**(4.20)(2)**, periodic boundary conditions — torus reduction, the periodic continuation
`σ̃_Δ`, `A*`, representatives, the periodic modification `Φ̃^Δ`, and the fact that cluster
points of the periodic finite-volume Gibbs distributions are Gibbs measures for `Φ`
(`GibbsMeasure/Potential/Periodic.lean`; the concrete instantiation is carried out for `S = ℤ`,
the general theory applies verbatim to `ℤ^d` once a torus reduction and anchor are supplied).
**Appendix 4.A** (`GibbsMeasure/Mathlib/MeasureTheory/Measure/CountableCore.lean`,
`SetwiseCompact.lean`, `Topology/CountableCore.lean`, `Specification/InvariantFieldsCoreTopology.lean`):
countable cores (4.A9), their transport (4.A10)(2), Theorem (4.A11) for standard Borel spaces
through a measurable embedding onto a closed subset of the Cantor cube with Prokhorov and the
portmanteau theorem in place of Carathéodory, Corollary (4.A13) with a core of cylinder events
stable under site relabellings, and the compact metrizable `𝒞`-topology (4.A10)(1), coarser than
the local topology, in which `𝓟_Θ` is compact; Georgii's closedness of `𝓟_Θ` needs the core to be
stable under the group, which the shifts satisfy and an arbitrary Borel automorphism does not.

**Theorem (3.5)**: over a finite state space the positive homogeneous Markov specifications on
`ℤ` are exactly the Gibbsian specifications of the homogeneous nearest-neighbour potentials
`-log P` for a positive stochastic matrix `P`, and each has the stationary Markov chain `μ_P` as
its **unique** Gibbs measure — `𝒢(γ_P) = {μ_P}` (`GibbsMeasure/Model/MarkovChain.lean`:
`gibbsMeasure_eq_singleton`, `exists_matrix_eq_markovSpecification`). Corollary **(3.9)** is an
iff over the general homogeneous nearest-neighbour potential `Φ_{i} = φ₁(σ_i)`,
`Φ_{i,i+1} = φ₂(σ_i, σ_{i+1})` (`isPositiveHomogeneousMarkov_iff_exists_homogeneousNNSpecification`),
and Georgii's **(3.13)–(3.19)** come with it: the one-dimensional Ising potential is such a
potential, its determining function is (3.14), the Perron–Frobenius eigenvalue of the associated
matrix is `q_{J,h} = e^{-h}(cosh h + √(e^{-4J} + sinh²h))` (3.16), formula (3.7) produces the
transfer matrix (3.17), so `𝒢(βΦ^{J,h})` is the singleton `{μ_{βJ,βh}}` — **(3.15)**, no phase
transition in one dimension — with stationary distribution (3.18) and magnetisation
`sinh h / √(e^{-4J} + sinh²h)` (3.19). The correspondence `g ↔ P` uses the Perron–Frobenius
theorem and Doeblin's ergodic theorem, both of which had to be built
(`GibbsMeasure/Mathlib/LinearAlgebra/Matrix/`).

**Theorem (2.30), the Gibbs representation theorem** (`GibbsMeasure/Potential/GibbsRepresentation.lean`):
every positive quasilocal pre-modification is Gibbsian for a unique `a`-normalised gas potential,
so the DLR and Hamiltonian frameworks agree — and, when `log ρ_Λ` is bounded, for a unique
`α`-normalised potential for each `α ∈ 𝓟(E)`, its second assertion. The gas potential is built at
an arbitrary reference configuration and the `α`-normalised one is that potential averaged over
the reference configuration, so the second assertion integrates the first. Corollaries **(2.31)**
(finite `E`, counting measure) and **(2.32)** (a Markov premodifier is represented by a
nearest-neighbour potential, `Potential.IsNearestNeighbour`) come with it; (2.32) holds for the
vacuum potential too, with no boundedness hypothesis, which Georgii does not state.

**Chapter 14, ergodicity** (`GibbsMeasure/Specification/Ergodicity.lean`): Georgii's invariant
σ-algebra `𝓘` ((14.2), `MeasurableSpace.invariants` for any group action), Remark (14.3) — a
function is `𝓘`-measurable iff it is invariant, and an a.s.-invariant event has a strictly
invariant companion, its orbit — and **Theorem (14.5)** in full, (a)–(d), for any *countable*
subgroup of the transformation group, as Georgii's footnote licenses: ergodic ⟺ extreme in `𝓟_Θ`,
the density of an absolutely continuous invariant measure is `𝓘`-measurable, `μ ∈ 𝓟_Θ` is
determined by its restriction to `𝓘`, and distinct ergodic measures are singular *on `𝓘`*.
Ergodicity (14.6) is Mathlib's `ErgodicSMul`, not a second definition. Georgii's shift group is
`shiftGroup S E`, an honest `Subgroup`. **Proposition (14.9)**, `𝓘 ⊆ 𝓣` mod `μ` for any group of
transformations that moves every finite volume off itself (hence tail-trivial ⟹ ergodic), rests on
a Borel–Cantelli lemma for an *infimum* of σ-algebras now in the Mathlib layer; **(14.14)**
`𝒢_Θ(γ) = 𝒢(γ) ∩ 𝓟_Θ` and **Theorem (14.15)** follow in Georgii's own order — (c) `𝒢_Θ(γ)` is a
face of `𝓟_Θ`, then (a) `ex 𝒢_Θ(γ) = 𝒢_Θ(γ) ∩ ex 𝓟_Θ` and (b) — with no shift-invariance of `γ`
consumed by any proof (`GibbsMeasure/Specification/ErgodicGibbs.lean`). **Theorem (14.13)** in full (`GibbsMeasure/Specification/ErgodicExamples.lean`): for compact metrizable `E`,
`ex 𝓟_Θ` is a weak `G_δ` whose closure is `𝓟_Θ` on `ℤ^d`, a Poulsen simplex; the Choquet input, that the
extreme points of a compact metrizable subset of a Hausdorff topological module form a `G_δ`, is
`GibbsMeasure/Mathlib/Analysis/Convex/ExtremeGDelta.lean`, with Prokhorov and Lévy–Prokhorov from Mathlib.
**Example (14.16)**
(`GibbsMeasure/Model/Antiferromagnet.lean`) exhibits `ex 𝒢_Θ(γ) \ ex 𝒢(γ) ≠ ∅`: for the
zero-temperature one-dimensional antiferromagnet, built directly as deterministic proper kernels,
the two alternating Dirac measures are extreme in `𝒢(γ)` and their midpoint is extreme in `𝒢_Θ(γ)`
but not in `𝒢(γ)`. Of Appendix 14.A, the
**ergodic maximal inequality (14.A6)** is proved (`GibbsMeasure/Mathlib/Dynamics/Ergodic/MaximalInequality.lean`):
Georgii's `μ(sup_n |R_n f| > c) ≤ 3^d μ(|f|)/c` for increasing cubes in `ℤ^d`, as the instance of
a Tempelman-type inequality over any additive group acting by measure-preserving maps, with the
greedy Vitali selection a corollary of Mathlib's covering lemma. Mathlib has no pointwise ergodic
theorem at all — not even for a single transformation. The **mean ergodic theorems (14.A3)/(14.A5)**
are proved (`GibbsMeasure/Mathlib/Dynamics/Ergodic/MeanErgodic.lean`) for any countable group acting
by measure-preserving maps along any Følner net, in `L²` (no finiteness of `μ`) and `L¹`, by
adapting the strategy of Mathlib's single-operator von Neumann theorem, and the **individual
ergodic theorem (14.A8)** (`Pointwise.lean`) — almost-everywhere convergence of the cube averages
of any integrable `f` to `μ(f | 𝓘)`, as the instance of a Tempelman-type theorem along Følner
sequences satisfying the weak (1,1) maximal inequality, for instance increasing ones with
`|F_n − F_n + F_n| ≤ C|F_n|`, proved from the mean theorem on simple functions and the maximal
inequality by Georgii's `3ε` estimate; the sharp cube form is for cubes `x_n + [0, r_n)^d` with
`r_n → ∞` and `|x_n| ≤ K r_n`, no nesting, and the eccentricity bound is not removable: with
unrestricted centres the maximal inequality fails (an elementary counterexample on `ℤ/M`) and so
does almost sure convergence (Akcoglu–del Junco). **Proposition (14.7)**
(`GibbsMeasure/Specification/ErgodicMixing.lean`): ergodicity ⟺ cube-averaged mixing, whose Dynkin
step is a general "setwise convergence extends from a π-system" lemma Mathlib lacks; **Lemma
(14.19)** (`GibbsMeasure/Mathlib/Probability/Martingale/DominatedBackward.lean`): dominated
convergence for reversed martingales, with an a.e. monotone convergence theorem for conditional
expectations that Mathlib also lacks. **Theorem (14.12)** (`GibbsMeasure/Specification/ErgodicDense.lean`): the ergodic
fields are dense in `𝓟_Θ` — Georgii's periodised product `μ_n` and its shift average `v_n`, for a
countable infinite abelian site group with tilings of vanishing boundary fraction, cubes of `ℤ^d`
the instance; no ergodic theorem is used. **Theorem (14.10)** and **Corollary (14.11)**
(`GibbsMeasure/Specification/InvariantDecomposition.lean`): a `(𝓟_Θ, 𝓘)`-kernel for the shift group
of any countable abelian site group with a regular Følner sequence, built from the individual
ergodic theorem on a countable generating class, and the ergodic decomposition of `𝓟_Θ`; the
extreme-decomposition package is abstracted over any `(P, 𝒜)`-kernel, so (7.26)–(7.30) and (14.10)
are one theorem. **Theorem (14.17)**, **Corollary (14.18)** and **Corollary (14.25)**: the ergodic
decomposition within `𝒢_Θ(γ)`, linear independence counting `ex 𝒢_Θ(γ)`, and `𝒢_Θ(γ)` as the closed
convex hull of its limit points. **Theorem (14.20)** (`GibbsMeasure/Specification/ErgodicGibbsLimits.lean`):
extreme invariant Gibbs measures are a.s. limits of the shift averages of `γ_Λ`, weakly and — for
λ-modifications — in the topology of local convergence, where Georgii's application of (14.19) to
unbounded averages is repaired by truncation; cubes of `ℤ^d` as the instance.

**Chapter 15, first steps** (`GibbsMeasure/Mathlib/InformationTheory/RelativeEntropy.lean`,
`GibbsMeasure/Mathlib/Analysis/Subadditive/Cubes.lean`): Georgii's relative entropy on a
sub-σ-algebra *is* Mathlib's `klDiv` of the trimmed measures and his `ψ` is `klFun`, so §15.1 is
lemmas about `klDiv`: joint convexity, the monotone convergence (15.6) along an increasing sequence
of σ-algebras, and (15.7) as a supremum over finite partitions. Lemma **(15.11)**, Fekete's lemma in
`d` dimensions for translation-invariant box-subadditive functions, is the prerequisite of the
specific entropy (15.12) and the pressure (15.30). **§15.2** (`GibbsMeasure/Specification/SpecificEntropy.lean`):
strong subadditivity **(15.10)** for arbitrary sets of sites, the **specific entropy (15.12)–(15.13)**
as an infimum over boxes with convergence along any boxes with all side lengths → ∞, affine on
`𝓟_Θ` and upper semicontinuous in the topology of local convergence ((15.14)(a)–(b)), with `{h ≥ c}`
compact for standard Borel `E` ((15.14)(c)); **(15.16)–(15.18)**: `h(μ) = −𝓗_{V(0)}(μ | μλ_0)` over the
lexicographic past, the infimum formula, both inequalities of (15.17), and the conditional form with
Georgii's display `μ(σ_0 ∈ · | 𝓕_{V(0)∖0})` as Mathlib's `condExp`; **(15.19)** Shannon's formula for
finite `E`; **(15.20)** an `𝓘 ∩ 𝓣`-measurable `h_0` with `h(μ) = ∫ h_0 dμ` on `𝓟_Θ` and `h(μ) = ∫ h dw_μ`
over the ergodic decomposition, as Georgii states it: the tail measurability needs a second
`(𝓟_Θ, 𝓘)`-kernel, built from the ergodic averages of cylinder indicators, which are tail
measurable, and reassembled by Kolmogorov extension. **§15.3** (`GibbsMeasure/Specification/Pressure.lean`):
the energy density and specific energy (15.22)–(15.24), the boundary estimate (15.25) with an
explicit finite-volume bound, and **Theorem (15.30)(a)**: the pressure `P(Φ)` exists along any boxes
with all side lengths → ∞, for every choice of boundary conditions, with `|P(Φ)| ≤ ‖Φ‖₀`; `P` is
Lipschitz and convex (Georgii (16.1)(a)). **§15.4** (`GibbsMeasure/Specification/VariationalPrinciple.lean`):
(15.28), (15.30)(b), (15.32)–(15.35), **Theorem (15.37)** (a shift-invariant `μ` with vanishing
specific relative entropy against a Gibbs `ν` of a quasilocal `γ` is Gibbs; Georgii's three steps
as three theorems, the third for any site set) and the **variational principle (15.39)**:
`k(μ|Φ) = P(Φ) + μ(f_Φ) − h(μ) ≥ 0` on `𝓟_Θ`, zero exactly on `𝒢_Θ(γ^Φ)` — unconditionally for
standard Borel `E`, where `𝒢_Θ(γ^Φ) ≠ ∅` comes from (4.23) and (5.16) for any countable abelian site
group. **Example (15.40)** (`GibbsMeasure/Model/MarkovChainVariational.lean`) carries this to the
nearest-neighbour potential of a positive stochastic matrix, transported from `ℤ` to `Unit → ℤ`:
the pressure as the logarithm of the Perron root, the specific energy, `k(μ|Φ)` as the integrated
relative entropy of the one-step conditional distribution against the transition row, and
`k(μ|Φ) = 0` exactly at the stationary chain.

**§15.5** (`GibbsMeasure/Specification/LargeDeviations.lean`): the periodic empirical field, its
uniform comparison with the empirical field, and its almost sure convergence under an ergodic
measure, where Georgii states convergence in probability — a stronger mode, but proved along
monotone cubes where he allows any sequence of cubes, so the two statements are incomparable; the large-deviation rate function,
convex with compact level sets, vanishing exactly on the Gibbs measures, and equal to its Legendre
transform, the conjugate being attained at a Gibbs measure. Mathlib has neither large-deviation
theory nor a convex conjugate, so Fenchel–Moreau for a rate function is built model-free in the
Mathlib layer. The Shannon–McMillan theorem in the `L¹` form (15.47) invokes is now in
`GibbsMeasure/Mathlib/Dynamics/Ergodic/ShannonMcMillanBreiman.lean`, for a countable ordered
abelian group along any Følner net, with the `ℤ^d` cube case in `ShannonMcMillanCube.lean`, and
identified with the specific entropy of §15.2 (`𝓀(μ) = h − log|E|`, no ergodicity) in
`Specification/ShannonMcMillan.lean`, which also has Georgii's displayed form of the theorem for a
finite state space. The Choquet barycentre representation (Phelps Prop. 1.2) is in
`GibbsMeasure/Mathlib/Analysis/Convex/Barycenter.lean`, without metrizability. **Proposition
(15.52)** is proved in `Specification/BlockEntropy.lean`: the entropy density of the randomly
shifted independent-block measure is `|Λ|⁻¹𝓗_Λ(γ)`, from the additivity of the relative entropy
over a product of probability measures (`GibbsMeasure/Mathlib/InformationTheory/KullbackLeibler/Pi.lean`,
absent from Mathlib), a tile sandwich and the `|Λ|`-ary form of (15.14); so every shift-invariant
field is a local limit of ergodic ones with converging entropy density. Phelps' Lemma 9.7 is proved
for `[0,∞]`-valued affine lower semicontinuous functionals with no integrability hypothesis
(`GibbsMeasure/Mathlib/Analysis/Convex/BarycenterJensen.lean`), the probability random fields embed
into `𝓕⁰ → ℝ` with `𝓟_Θ` compact convex (`Specification/InvariantFieldsBarycenter.lean`), and
Georgii's (15.54) holds there; for finite `E` his change of topology is unnecessary, the ambient vector space being what was missing. The McMillan
input of (15.47) is proved in the form he uses it, for the independent-block measure of any block law
on any state space, from the `L¹` ergodic theorem (`Specification/BlockMcMillan.lean`), with (4.2),
(15.44) on open sets and the uniform energy identity (`Specification/LargeDeviationsLower.lean`).
Proposition (15.52) holds for an arbitrary box of `ℤ^d`. **The lower bound (15.47)** is proved
(`Specification/LargeDeviationsLower.lean`): the large-deviation lower bound for the periodic
empirical field, uniformly in the boundary condition and for every Gibbs measure, for any state
space and any a priori law, along any cubes with side lengths tending to infinity, since (15.44)
needs only the mean ergodic theorem (14.A5), as Georgii says. **The upper bound (15.46)** is proved for a finite state space
(`Specification/LargeDeviationsUpper.lean`): Steps 1–2 for any state space, Step 3 through (15.54)
with the excess free energy shifted into `[0,∞]` and its concavity derived from the convexity of
the specific entropy, Step 4 the cluster-point argument. So **Theorem (15.45)**, the large-deviation
principle for the periodic empirical field, holds over a finite state space, and over a **standard
Borel** state space with the closed convex hull of `C` on the right, hence with Georgii's closure for
convex `C` (Steps 1, 2 and 4 through the compactness of the sublevel sets of the excess free energy;
`Mathlib/Analysis/Convex/ClosedConvexHullPi.lean`). Georgii's Step 3 for a non-convex `C` over an
infinite state space is not established by his argument: the `𝒞`-topology of Appendix 4.A bounds
the infimum over the `𝒞`-closure of `C`, and his remark that it may be replaced by the closure in the
local topology does not follow from the coincidence of the topologies on the sublevel sets.
Georgii's remark after (15.47),
that both inequalities hold for the **Gibbs distributions with periodic boundary conditions**, is
proved (`Specification/PeriodicBoundaryGibbs.lean`), hence **Corollary (15.48)** in both inequalities
and **Example (15.50)–(15.51)**, the large-deviation asymptotics of the spatial mean of a bounded
observable (`Specification/LargeDeviationsCorollaries.lean`); the finiteness of the rate function
that Georgii asserts without proof is a hypothesis there. **Cramér's formula at `Φ = 0`**: the pressure of a self-potential is `log λ(e^{tf})`, so
(15.51) is the classical Cramér theorem for the i.i.d. field, now over a standard Borel state space.
**(15.57)–(15.58), equivalence of ensembles** (`Specification/EquivalenceOfEnsembles.lean`; not yet
imported from `GibbsMeasure.lean`): the microcanonical distributions are eventually well defined,
their cluster points in the local topology exist and lie in `𝒢_Θ(Φ − t·Ψ)` for the unique `t` given
by the subgradient of the rate function on the minimisers, whose existence on the interior of the
domain is proved (Georgii's citation of Rockafellar) and whose uniqueness comes from the strictly
convex pressure. Open in §15.5: only Georgii's own unproved finiteness of the rate function on
`]a⁻_f, a⁺_f[`, and his Step 3 of (15.46) for non-convex `C` over an infinite state space.

**Chapter 17** (`GibbsMeasure/Specification/ReflectionPositivity.lean`,
`Specification/PeriodicGibbs.lean`): reflection positivity for Georgii's generalised reflection,
expressed with the existing transformation API; the Cauchy–Schwarz (17.8), which is false without
the reflection invariance Georgii uses silently, so it and (17.11) carry that hypothesis; Lemma
(17.9) in root-free form, with Georgii's two passes over the strips run as one inductive argument;
the chessboard estimate (17.11) in every dimension, by induction on the dimension; the
coarse-graining to elementary cubes (17.12)–(17.17); `C`-potentials and the Gibbs distribution
with periodic boundary condition, its reflection positivity (17.21) and the chessboard estimate
for it, the form Chapters 18–19 use; and Lemma (17.26) with complex functions and a finite
measure `m` as stated, its analytic core in
`GibbsMeasure/Mathlib/MeasureTheory/Integral/PiReflectionComplex.lean`; the Heisenberg-type
potentials and Theorem (17.29) (`Specification/HeisenbergPeriodic.lean`) with the sufficiency
halves of Examples (17.30)–(17.32), and the (17.8) erratum as a theorem: symmetry of the form is
reflection invariance, and a reflection-positive non-invariant measure violates Cauchy–Schwarz;
the necessity halves of (17.30)–(17.31) by Georgii's test functions (three errata: his constant is
off by a factor 2, a `sinh` should read `cosh` in a middle display, and his second test function in
(17.31), as our copy prints it, would have to alternate transversally to `k`), and (17.32) in `d = 2`
through the Cauchy kernel.
Not done: the Berg–Maserick converse (17.28)(1), which the book cites without proof.

**Chapter 18, §18.1** (`GibbsMeasure/Model/StarCrossing.lean`, graph theory in
`GibbsMeasure/Mathlib/Combinatorics/SimpleGraph/InfiniteCluster.lean`): infinite clusters and
oceans, with the plane facts Georgii calls clear proved unconditionally on `ℤ²`; the crossing bound
(18.13) and Lemma (18.14) for an arbitrary random set, with no measurability hypothesis, since the
proof is countable subadditivity over `*`-crossings; Poincaré recurrence (18.15) is Mathlib's
conservativity. `Specification/LocalGroundStates.lean` and `PatternPercolation.lean`: the local
ground states (18.1)–(18.2), the pattern sets (18.3), the weight `t(G,Φ)` of (18.8) with Remarks
(18.9), and the key estimate (18.10) for the periodic Gibbs distribution on the torus, Georgii's
proof from the chessboard estimate; (18.9)(2) is proved with Georgii's essential supremum
unfolded, since a transcription through Mathlib's real `essSup`, which returns a junk value where
his is `+∞`, would be false. `Specification/PeriodicGibbsLimits.lean` identifies the torus measure,
pulled back to `ℤ^d`, with the Gibbs distribution of the periodic modification of the `C`-potential
(Example (4.20)(2)), defines `𝒢₀(Φ)` as its cluster points, proves `𝒢₀ ⊆ 𝒢_Θ` and (18.12) for
standard Borel `E`; `Specification/QuasiGibbsian.lean` proves every Gibbs measure of a λ-specification
with positive densities quasi-Gibbsian;
`Model/LowEnergyOceans.lean` has the (18.14) consequences for `μ ∈ 𝒢₀(Φ)`; (18.11) on the torus;
**Lemma (18.16)** in full: Step 1, Poincaré recurrence for quasi-Gibbsian fields
(`Specification/QuasiGibbsian.lean`) giving barriers in all four directions almost surely; the
planar input of Steps 2–3, the two-dimensional crossing lemma by mod-two duality
(`GibbsMeasure/Model/PlanarCrossing.lean`); and Steps 2–4 (`Model/OceanNetwork.lean`), where
Georgii's "clearly this network is an ocean" is replaced by a circuit argument around any site off
the cluster of the origin, the cross centres forming a grid by Poincaré recurrence. Hence
**Theorem (18.17)** and **Corollary (18.18)**, first assertions: `μ(0 ∈ ξ⁰_P(G,·)) ≥ 1 − 4z(t(G,Φ))`
for `μ ∈ 𝒢₀(Φ)`, and `lim_β inf_{𝒢₀(βΦ)} μ(0 ∈ ξ⁰_P(G_ε(Φ),·)) = 1` over a standard Borel state
space. That `{ξ⁰_P ≠ ∅}` is a tail event, which Georgii asserts without proof, is a theorem
(`Model/UniqueInfiniteCluster.lean`): in the plane a set all of whose `*`-islands are finite has at
most one infinite nearest-neighbour cluster, which is false on `ℤ`. Their second assertions
(`Model/LowEnergyOceanPhase.lean`): conditioning a member of `𝒢₀` on that tail event gives a shift-
and reflection-invariant Gibbs measure carrying an ocean almost surely. **Example (18.19)**
(`Model/HeisenbergOceans.lean`): the Heisenberg `C`-potential on the sphere has `m_Φ = −4`, constant
local ground states and `G_ε(Φ)` inside the aligned patterns, so for `β` large a Gibbs measure with
an ocean of nearly aligned adjacent spins exists, while for `3e^{16β}ρ < 1` (`ρ` a uniform cap bound;
Georgii's `3r(β,ε) < 1`) no Gibbs measure has such an ocean, by a chain estimate along self-avoiding
paths. **§18.2** (`Specification/PeriodicGibbsSymmetry.lean`, `Model/DiscreteSymmetryBreaking.lean`):
the group `T_{C,λ}` (18.20)–(18.21), Remark (18.22) (every member of `𝒢₀(Φ)` is invariant under every
symmetry of `Φ`), stable partitions (18.23), the inclusion (18.24), and **Theorem (18.25)** in the
plane: for `4z(t(G_ε(Φ),βΦ)) < 1` there are `N` mutually singular Gibbs measures, each carrying an
ocean of its own pattern almost surely, with Georgii's invariance and transport properties; the count
`N ≤ |ex 𝒢_Θ̃(βΦ)|` is proved for a proper subgroup `Θ̃` of the shifts
(`InvariantDecompositionSubgroup.lean`) and when all `G_n` are `r`-symmetric. **§18.3**: the Ising ferromagnet
and the antiferromagnet in a field (`Model/IsingOceans.lean`), the Gertsik–Dobrushin model in its
four cases (`Model/GertsikDobrushin.lean`), the Potts model (`Model/PottsOceans.lean`) and the
anisotropic Heisenberg ferromagnet (`Model/AnisotropicHeisenbergOceans.lean`) as instances of
(18.25), each with its ground states computed and Georgii's counts of extreme Gibbs measures; also
the anisotropic antiferromagnet in a field (`Model/AnisotropicAntiferroOceans.lean`, where Georgii's
`|h| < 2` is insufficient for `α > 0` and the right hypothesis `h² < 4(1−α²)` is proved with the
counterexample), Shlosman's rotor (`Model/ShlosmanRotorOceans.lean`), double wells with the
confining condition of (17.18)(iv) (`Model/DoubleWellOceans.lean`), and the ground states and stable
partition of Slawny's `□`-model in three dimensions (`Model/SlawnyModel.lean`). Open: 18.3.4 (hard-core
interactions take the value `+∞`), and the conclusion of 18.3.10, which needs §18.1 in dimension 3.
The transverse-field rotor (18.35) (`Model/TransverseFieldRotorOceans.lean`; not yet imported) has its
two staggered tilted ground states computed by an exact sum-of-squares identity in place of Georgii's
Lagrange multipliers, on the unit sphere of any finite-dimensional inner product space with an
orthonormal pair, for `−1 < α ≤ 1`; his hypotheses are sharp and need no erratum, and (18.25) gives
`|ex 𝒢(βΦ)| ≥ 2` with his invariances.

**Chapter 19, §19.1** (`GibbsMeasure/Specification/ResolvingPerturbations.lean`,
`Model/GroundStateRefinement.lean`, `Model/BlumeCapel.lean`): the essential infimum of the cube
interaction on a set, balanced partitions (19.1), the perturbations (19.2), the gap vector (19.3)
with values in the frontier of the nonnegative orthant, resolving potentials (19.4), Comment (19.5)(1)
as a theorem with its explicit homeomorphism, Corollary (19.7) with Georgii's inequality as an
equality, and the Blume–Capel model (19.8) with its resolving self-potential. **Sperner's lemma**
on Kuhn's triangulation and the **Knaster–Kuratowski–Mazurkiewicz lemma (19.12)** are in the Mathlib
layer (`Mathlib/Combinatorics/Sperner.lean`, `Mathlib/Topology/KKM.lean`); Georgii's (19.A1), stated
for the cliques of a graph on the grid, is false for `N ≥ 4`, and the classical statement on the
standard triangulation is what (19.A4) uses. **§19.2** (`Model/SpernerPhaseTransition.lean`):
Propositions (19.13)–(19.15) and **Theorem (19.6)** as Georgii states it, with (4.19) for a
`C`-potential proved through a two-sided kernel domination (`Specification/CubePotentialConvergence.lean`).
**The conclusion of (19.8)**, `|ex 𝒢_Θ(βΦ + βh(β)Φ¹)| ≥ 3`
(`eventually_three_le_encard_extremePoints_blumeCapel`): Theorem (19.6) on `{G_1, G_2}` followed by
(19.7) splitting the second phase along the spin flip. **§19.3.1, Theorem (19.16)**
(`Model/EntropyEnergyConflict.lean`; not yet imported): competing potential wells under Georgii's
assumption (A) and (19.17)–(19.18) give `N+1` mutually singular shift-invariant Gibbs measures at
some `β* ∈ [β₀, β₁]` and field `h*`, with `|ex 𝒢_Θ| ≥ N+1`; since `t` and `t̃` of Comment (18.11) are
incomparable, (19.14) is proved for an arbitrary Peierls weight and applied to `t ∧ t̃`. **§19.3.2**
(`Model/PottsLargeStateSpace.lean`; not yet imported): Lemma (19.24), Lemma (19.25) and Theorem
(19.23). Open: (19.9)–(19.10), Examples (19.19)–(19.20).

**Chapter 20, §20.1** (`GibbsMeasure/Specification/InfraredBound.lean`): the preliminaries of the
infrared bound on the torus — the tail estimate (20.6) for the periodic Gibbs distribution of a
nonnegative-definite Heisenberg coupling from the chessboard estimate, its three consequences for
any measure with that tail, and the lower bound (20.8) with only `λ({0}ᶜ) > 0`, where Georgii
assumes rotation invariance, plus two slips in his proof; the lattice `p`-series and a layer-cake
exponential-moment lemma in the Mathlib layer. Georgii's computation **(17.24)**, the
identification of the Heisenberg torus measure with the Gibbs distribution of the periodic
modification of the potential, is a theorem (`Specification/HeisenbergPeriodicModification.lean`):
the Heisenberg potential is provably not absolutely summable, and (17.23) is exactly the pointwise
convergence of the representative series of Example (4.20)(2), which replaces (2.11) in
`Potential/Periodic.lean`; the diagonal term `½ J_Λ(0)|σ_i|²` is the two-to-one enumeration of the
translates of a site. **(20.5)** (`Specification/TailGluedSpecification.lean`,
`Potential/TailSummable.lean`, `Specification/HeisenbergSpecification.lean`): the gluing device of
(13.18) stated once for all specifications, a potential whose Hamiltonians converge only on a tail
set, and the Gibbsian specification of the unbounded `N`-vector model over the slowly increasing
configurations, with `μ(Ω_*) = 1` on `𝒢(Φ)`. **Lemma (20.6)** as stated, for the embedded periodic
fields with zero boundary condition and their cluster points `𝒢₀(Φ)`, whose members are shift
invariant (`Specification/HeisenbergClusterPoints.lean`), and the Fourier transform (20.9)–(20.10) of
the coupling (`Specification/InfraredBoundFourier.lean`). **Proposition (20.7)** in full: `𝒢₀(Φ) ≠ ∅`
(`Specification/HeisenbergExistence.lean`), Georgii's density bound on `Ω_t` read off (17.24) by
resampling the block, uniformly in the cube, with (4.12) in a measure-domination form; and
`𝒢₀(Φ) ⊆ 𝒢(Φ)` (`Specification/HeisenbergGibbsInclusion.lean`) by (4.19) in an elementary two-kernel
form on `Ω_t` and Georgii's ε-assembly; (20.11) and **(20.12)** (`Specification/InfraredBoundCorrelation.lean`,
`Specification/InfraredBoundTheorem.lean`), the correlation transform being a sum of squares and
Georgii's infrared bound. **§20.2**: Lemma (20.13) (`Specification/GaussianDomination.lean`) as the
predicate `IsGaussianDominating` on the tilted a priori measure, equivalent to Georgii's
`°γ(f(ζ,·)) ≤ 1`, proved for tilted measure equivalent to Lebesgue measure by the chessboard estimate
and then for every finite `λ` with (20.3) by mollification (surface measure on the sphere included);
(20.14) from the sub-Gaussian bound along the ray. **Theorem (20.15)**
(`Specification/SpontaneousMagnetization.lean`; not yet imported; (20.19) still an input).

**Chapter 16** normalises the a priori measure to a probability measure throughout, where Georgii
assumes only that it is finite; the two differ by an additive `log λ(E)` in the pressure and the
specific entropy. **§16.1** (`GibbsMeasure/Specification/TangentFunctional.lean`): Georgii's `ℬ_Θ` as a
Banach space, on which the pressure is convex and `1`-Lipschitz (16.1), and its tangent-functional
theory (16.2)–(16.9) — one-sided directional derivatives, the dense-`G_δ` differentiability theorem
and Mazur's theorem, `f`-bounded and tangent functionals, the attainment criterion, existence of a
tangent functional in every admissible direction by Hahn–Banach, and Bishop–Phelps. None of this
convex analysis was in Mathlib, so it lives in the Mathlib layer
(`GibbsMeasure/Mathlib/Analysis/Convex/TangentFunctional.lean`). Separability of `ℬ_Θ` is a
a theorem for finite `E`, where the potentials with rational values over finitely many translate
classes are dense. **§16.2** (`GibbsMeasure/Specification/PhaseTransition.lean`): local potentials
(16.10) make `μ ↦ −⟨μ,·⟩` injective on `𝓟_Θ`; the Fenchel identity (16.11) comes from separating the
hypograph of the specific entropy, closed because its level sets are compact; and **(16.14)** — that
map carries `𝒢_Θ(Φ)` bijectively onto the tangent functionals of the pressure at `Φ`, so the pressure
is Gateaux differentiable exactly where the shift-invariant Gibbs measure is unique, which for finite
`E` is a dense `G_δ` of potentials. **(16.15)–(16.16)**: for potentials whose Hamiltonian differences are
continuous and an everywhere dense a priori measure, the pressure is affine along a segment exactly
when the endpoints are equivalent, and strictly convex between distinct normalised ones —
which required the converse half of **Theorem (2.34)**, now proved (`GibbsMeasure/Potential/Equivalence.lean`).
**(16.17)**, both derivative formulas: on the Dobrushin region the phase is unique and the pressure
is differentiable with derivative `−⟨μ_Φ, Ψ⟩`, and the second derivative along a direction of finite
(8.36)-norm is the summed covariance of the site energies; along a single line the second
derivative is moreover continuous, `s ↦ P(Φ + sΨ)` being `C²` on `|s| < t₀`
(`contDiffOn_two_pressure_of_mem_dobrushinRegion`, from the `C¹` half of (8.37) with `g = f_Ψ`); the
Fréchet form of Georgii's "twice continuously differentiable" on `ℬ̃_Θ` is not proved. The second derivative is **Corollary (8.37)**, proved in
`GibbsMeasure/Specification/DobrushinDerivatives.lean` for an arbitrary site set without shift
invariance, from **Proposition (8.34)**, the covariance bound by the interdependence series, by
tilting the specification and the comparison theorem; the finite-volume derivative is a tilted
integral and the matrix-series tail algebra lives in the Mathlib layer. Georgii's *continuous*
differentiability in (8.37) is proved along every line of `𝒟`
(`contDiffOn_one_integral_gibbsMeasure_add_smul`: the finite-volume derivative is a combination of
tilted integrals, hence continuous, and the `T₁+T₂+2T₃` estimate makes the convergence uniform on
the segment); the Fréchet form on the Banach space `ℬ̃_Θ` is not established by his proof, whose `T₃`
tail is not uniform over the unit ball, and is not proved. `GibbsMeasure/Model/IsingLargeDeviations.lean`
exhibits the Ising potential as a nonzero element of `ℬ_Θ` lying in the Dobrushin region exactly when
Georgii's norm `|h| + 4d|J|` is below one, where (16.17) reads magnetisation and susceptibility, so these
objects are not vacuous.

**§16.3** (`GibbsMeasure/Specification/OrderParameters.lean`, `Specification/BrokenShiftInvariance.lean`):
discriminating systems (16.18)–(16.20), with Lemma (16.20) for an arbitrary specification and any
countable transformation group moving every finite volume off itself; **Theorem (16.21)** in both
forms for a standard Borel state space, its core stated for any closed convex cone containing the
test potentials, which yields Comments (16.24)(1)–(2) (arbitrarily long range; the ferromagnetic
cone) and Example (16.25)(1) for the lattice gas; the ergodic correlation limit (16.22)–(16.23) as a
Mathlib-layer instance of the mean ergodic theorem. **Lemma (16.28)** and **Theorem (16.30)**, the
existence of potentials with an oscillating shift-invariant Gibbs measure, hence extreme invariant
Gibbs measures that are not extreme and extreme Gibbs measures that are not invariant, for an
arbitrary specification; Georgii's `2ε|Λ₀|‖f‖²` in the proof of (16.30) must read `4ε|Λ₀|‖f‖²`.
Georgii's two descriptions of `ℬ_Θ(f₁,…,f_N)`, the closed span and his three conditions on the
interaction terms, are proved equivalent (`Specification/OrderParameterSpace.lean`), which gives the
pair-potential statements of (16.24)(3) and (16.25)(1); Example (16.31) is in
`Model/AlternatingChain.lean`. The **criterion of (16.24)(3)**
(`isDiscriminating_invariantFieldsOfFiniteEntropy_iff`): single-site observables discriminate `𝓟^λ_Θ`
iff `1, f₁*, …, f_N*` are linearly independent modulo `λ`-null sets, through the conditioned Bernoulli
fields and `σ₀μ ≪ λ` for finite specific entropy; **(16.24)(4)**: the modified potentials are
`α`-normalized and distinct ones non-equivalent by (2.35)(a); the **conclusion of (16.25)(2)** for any
bounded measurable spin not `λ`-a.s. constant. Open: the explicit cone description of `ℬ⁻_Θ(σ₀)` in
(16.25)(2), and (16.26)–(16.27) (Heisenberg order parameter).

**§6.3, Shlosman's random staircases** (`GibbsMeasure/Model/RandomStaircase.lean`): the discrete
Gaussian model on `ℤ²`, its five symmetries, the staircases as ground states, and **(6.25)** — the
contour bound `γ_Λ(|σ_a − ω^z_a| ≥ k | ω^z) ≤ 2r'(β/2)^k`, reusing the anchored-circuit count of the
sharp Peierls estimate. Where Georgii's series converges below one (`β > 2.416`) this beats his
`r(β)^k` by `6^k/2`; below that his bound is truncated at one and ours is the weaker of the two. **(6.21)**: for `β ≥ log 12` every slope gives
a Gibbs measure pinned to its staircase with probability above one half, distinct slopes give
distinct measures, and each differs from its images under the spin translation, the spin
reflection, the shifts along the first coordinate and the reflection `r₁`, so `𝒢(βΦ)` is infinite.
The reflection `r₂` is *not* broken: every `μ_z` is invariant under it, and Georgii breaks it only
through a mixture, which is not formalised. **(6.21)(ii)** as well: each phase is invariant under the
subgroup generated by the vertical shift and the glide `t^{−z}∘θ_{(1,0)}`, the spin and lattice
reflections carry `μ_z` to `μ_{−z}`, and the mean is the staircase itself — which needed Example
(5.20)(1) generalised from the full shift group to any subgroup whose translates are Følner, and
the phase taken as an ultrafilter limit so the choice is equivariant.

**Chapter 9, §9.1** (`GibbsMeasure/Specification/SymmetryInheritance.lean`,
`GibbsMeasure/Model/OneDimensionalSymmetry.lean`): **Proposition (9.1)** — a symmetry `τ` of `γ`
dominated in the sense of (9.2) is a symmetry of every Gibbs measure — for extreme Gibbs measures
by (7.7)(d) alone (`Countable S`), and for all of `𝒢(γ)` through the extreme decomposition;
**Theorem (9.3)**, the localized-symmetry criterion, for the Gibbs specification of a λ-admissible
potential over any σ-finite `λ`, with the energy condition exactly as Georgii states it and his
`Δ ⊆ Λ` never used; **Theorem (9.11)** for pair interactions (9.10) on any locally finite linear
order with predecessors (so `ℤ` and `ℕ`), from the defect bound (9.12), at Georgii's summability
(2.2) rather than absolute summability; **Corollary (9.16)**, non-existence under a dissipative
symmetry; and **Theorem (9.5)**, shift invariance of the Gibbs measures of a shift-invariant pair
potential on `ℤ` from (9.6), by Georgii's cyclic rotation of an interval, with the long-range Ising
interaction (9.8)(1) as the instance. On the way (5.5)/(5.6)/(5.9)(b) are proved over a σ-finite a
priori measure. Comments (9.7) and (9.13), Examples (9.8)(2), (9.15) and (9.17)
(`GibbsMeasure/Model/OneDimensionalSymmetryExamples.lean`) complete the section, with (20.21) as an explicit
hypothesis; the (6.4) input of (9.15) is discharged for every `K ≥ 0` (Griffiths' second inequality
bounds the first-layer magnetisation below by its `K = 0` value, and a cluster point keeps the
bound), the `K = 0` case going through the pullback theory of
`GibbsMeasure/Specification/Pullback.lean` (a potential pulled back along `Prod.fst` has Gibbs
measures projecting onto those of the original). Transport along a bijection of site sets `e : S ≃ S'` — potentials, specifications,
transformations, `𝒢`, `ex 𝒢`, `𝓟_Θ`, `𝒢_Θ`, with `siteEquiv` and `Specification.map` as the `S' = S`
instances — lives in `GibbsMeasure/Potential/Reindex.lean` and `GibbsMeasure/Specification/Reindex.lean`;
`GibbsMeasure/Model/MarkovChainReindex.lean` moves Chapter 3's unique Markov-chain Gibbs measure from `ℤ`
to `Unit → ℤ`, where Chapter 15 is stated.

**Chapter 12, §12.1** (`GibbsMeasure/Model/TreeBoundaryLaw.lean`): transfer families and `γ^Q`
on any locally finite graph, Markov chains on a graph (12.2), boundary laws indexed by oriented
edges (12.10), and **Theorem (12.12)** on trees in both directions — the measure of a boundary law
with the cylinder formula (12.13), Gibbs and Markov, and every Markov chain in `𝒢(γ^Q)` a
boundary-law measure — plus (12.14)–(12.17); Chapter 11's boundary laws are boundary laws on the
Hasse graph of `ℤ` (12.11); (12.3)–(12.5) in full — the conditional independence across a bond
characterises Markov chains, Markov chains on trees are Markov fields, their
marginals on embedded copies of `ℤ` are (10.4)-chains, and a chain with a fixed positive transition
matrix on every bond exists iff the matrix is reversible, in which case it is invariant under the
tree's automorphism group acting by site permutation — uniqueness of boundary laws up to a factor and the full
correspondence (12.17) with completely homogeneous chains, and **Theorem (12.6)** — extreme Gibbs
measures of a Markov specification on a tree are Markov chains — and **Corollary (12.18)**
(`GibbsMeasure/Model/TreeBoundaryLawChains.lean`);
**§12.2** (`GibbsMeasure/Model/IsingCayleyTree.lean`): the Ising model on a Cayley tree as an instance
of that machinery — boundary laws are the solutions of `t = h + dφ_J(t)`, the critical field
`h(J,d) = max_{t≥0}[dφ_J(t) − t]` has a closed form and vanishes exactly when `d tanh J ≤ 1`, the
equation has one, two or three solutions accordingly, and the Gibbs measure is unique in the first
case and not in the others; the tree specification is proved equal to the Gibbsian specification of the Ising potential, so
these are statements about `𝒢(Φ^{J,h})`; the Cayley tree itself is constructed for every degree as
the graph of reduced words, and the phase transition is witnessed at degree three. The alternating
boundary laws on the tree's bipartition give two
distinct Gibbs measures whenever the second iterate of the recursion has a fixed point that the
recursion itself does not — the existence of such a point for `J < −J(d)` and `|h| < ĥ(J,d)` is a theorem (the unique
solution of (12.22) has `(dφ_J'(t))² > 1` by (12.29), so the second iterate minus the identity changes
sign), witnessed on `CT(2)`. On an arc-transitive Cayley tree **`|ex 𝒢(J,h) ∖ ex 𝒢_{I(B)}(J,h)| = ∞`**
((12.31)(b), `infinite_extremePoints_G_sdiff_extremePoints_invariantG`): the inhomogeneous chains are
separated on a sphere of the tree by a Vandermonde system and (7.29) over `ℝ`, while an
`I(B)`-invariant extreme Gibbs measure is a completely homogeneous chain, of which there are at most
three; arc-transitivity, Georgii's unproved uniqueness of `CT(d)`, is a hypothesis discharged on the
reduced-word model (`Mathlib/Combinatorics/SimpleGraph/CayleyTree.lean`, balls and spheres in
`Mathlib/Combinatorics/SimpleGraph/TreeBall.lean`). Open: step 5, the extremality of `μ_#` in
`𝒢_{I(B)}`. Chapter 11's `γ^Q` is the Hasse-graph instance of the tree
specification; the counting-kernel and cylinder calculus lives once, for any site set, in
`GibbsMeasure/Specification/CountingKernel.lean`, with the graph combinatorics under
`GibbsMeasure/Mathlib/Combinatorics/SimpleGraph/`.

**Chapter 13, first steps** (`GibbsMeasure/Model/GaussianField.lean`): a Gauss field *is* Mathlib's
`IsGaussianProcess` for the coordinate process, with the Fourier characterisation (13.2) and (13.3),
and the Gaussian potential (13.11)–(13.12); the `n`-dimensional Gaussian integral and the Gaussian
density measure with its mean and covariance (both absent from Mathlib) are built under
`GibbsMeasure/Mathlib/`, giving λ-admissibility of `βΦ^{J,h}` and **(13.13)** — the finite-volume
Gibbs distribution *is* a Gauss field, the Gaussian with precision `β𝒥_Λ`, proved in Georgii's own
form: the density measure is Gaussian in Mathlib's sense and equals `𝒩(m, (β𝒥_Λ)⁻¹)` — for
finite-range `J`; the tail event
`Ω_J` (13.9), the glued Gaussian specification (13.18) as an instance of the tree's gluing, and the
mean set (13.21) (`GibbsMeasure/Model/GaussianSpecification.lean`). **(13.4)–(13.8)**: `ξ_i = μ(σ_i | 𝒯_i)`, the conditional covariance `Γ`, and Theorem (13.7) with
Georgii's hypotheses (conditional couplings vanish off the neighbourhoods, are positive definite and
satisfy (13.5)); **Lemma (13.10)**: under (i)–(iii) the conditional law of `σ_i` given `𝒯_i` is
`𝒩(ξ_i, J(i,i)⁻¹)`, and for finite row support it is `γ^{J,h}_{i}` (`GibbsMeasure/Model/GaussianSpecification.lean`),
from Gaussian regression, closure under conditioning and `L¹`-limits of Gaussians in the Mathlib layer.
**§13.2** (`GibbsMeasure/Model/GaussianGibbs.lean`): **(13.20)** a Gauss field is a Gibbs measure for
the specification of its own conditional couplings, **(13.22)** as an equivalence — a Gauss field is
Gibbs exactly when its mean lies in the mean set and its covariance inverts the coupling — and
**(13.23)** the translation structure of `𝒢(γ^{J,h})`. **(13.26)–(13.27)**: under Georgii's
summability hypothesis the inverse coupling matrices converge and the Gibbs simplex is nonempty;
the monotonicity behind it is proved as linear algebra, `(A_{ΛΛ})⁻¹ ⪯ (A⁻¹)_{ΛΛ}`, rather than
through Jensen. **§13.3** (`GibbsMeasure/Model/GaussianHomogeneous.lean`, Fourier analysis on the
torus in `GibbsMeasure/Mathlib/Analysis/Fourier/`): the Fourier transform of a homogeneous coupling,
(13.A8) as stated (a nonzero trigonometric polynomial vanishes only on a null set), the spectral
covariances, (13.36) sufficiency, Herglotz (13.A9) with uniqueness, (13.42) without its
shift-invariance clause, the harmonic crystal (13.43) with a nonempty Gibbs simplex for `d ≥ 3`,
and a factor-`2d` erratum in Georgii's displayed transform there; all under finite range, since
(13.22) is built for finite range. **Georgii (13.A7)** — existence and uniqueness of a
centred Gaussian process with prescribed nonnegative-definite covariance — is proved in
`GibbsMeasure/Mathlib/Probability/Distributions/Gaussian/Existence.lean` by Kolmogorov extension
(Mathlib had the projectivity of multivariate Gaussians only inside its Brownian motion files,
specialised to one covariance), and with it the existence half of **(13.26)**.
**(13.A5) and (13.24)–(13.26)** (`Model/GaussianExtreme.lean`, `Mathlib/Probability/Distributions/Gaussian/WeakLimit.lean`,
`Topology/GaussianLocalLimit.lean`): a limit of Gaussian processes in the sense of finite-dimensional
characteristic functions is Gaussian with the limiting means and covariances, so a local limit of
Gauss fields is a Gauss field; every extreme Gibbs measure of `γ^{J,h}` is a Gauss field
`μ_C * δ_m`, its covariance the limit of the inverse coupling matrices, `ex 𝒢(γ^{J,h})` is in
bijection with the mean set `M_{J,h}` and is uncountable (Remark (13.23)(d)), and Theorem (13.26)
holds in both directions. Hence **(13.36) in both directions** and (13.43) with uncountably many
*extreme* Gibbs measures for the harmonic crystal in `d ≥ 3` (`Model/GaussianHomogeneousExtreme.lean`).
**Remark (13.39)** in both parts (`Model/GaussianHomogeneousMeanSet.lean`; not yet imported): a
finitely supported `J ≠ 0` has a non-vanishing moment, which puts `−h μ_n⁻¹ iⁿ` in the mean set, and
for `J(i) ≠ 0` at some `i ≠ 0` the Laurent transform has a root in `(ℂ∖0)^d`
(`Mathlib/Analysis/Complex/MultivariateLaurentRoot.lean`), whose character's real part is a non-zero,
generally unbounded, element of `M_{J,0}`, so `M_{J,h}` is uncountable; the **`𝒢_Θ` clause of
(13.42)** (`Model/GaussianShiftInvariance.lean`: a centred Gauss field is shift-invariant iff its
covariance is homogeneous); the **representation `𝒢(γ^{J,h}) = {μ_C * ν : ν(M_{J,h}) = 1}`**
(`Model/GaussianConvolution.lean`, mixtures of translates are Gibbs and (7.26) transported along the
measurable mean map); and **(13.43) complete**, `𝒢 = ∅` for `d ≤ 2`
(`Model/GaussianHarmonicCrystalLowDim.lean`). **(13.18)** (infinite-range coupling) is
`Model/GaussianInfiniteRange.lean` and **(13.41)** is `Model/GaussianLowDimNonexistence.lean` — both
not yet imported; **(13.40)** is partial in `Model/GaussianHomogeneousUniqueness.lean`. Open: (13.40)
in full, (13.44)–(13.45).

**§9.2, Mermin–Wagner** (`GibbsMeasure/Model/MerminWagner.lean`): **Theorem (9.20)** — for a
pair potential on a site set with a planar norm (ℤ² with the maximum norm the instance), any real
`β`, and a one-parameter group of λ-preserving pure-spin symmetries whose interaction is `C²` in
the group parameter with second derivative dominated by a `J` obeying the decay condition (9.21),
every Gibbs measure is invariant under the whole group — via the spin-wave localized versions,
Lemma (9.28) (a two-sided Taylor bound on the Hamiltonian's partial sums) and Lemma (9.33) (the
Dirichlet energy of the logarithmic profile, with an explicit constant), assembled against (9.3).
**Examples (9.22)–(9.24)** (`GibbsMeasure/Model/MerminWagnerExamples.lean`): the long-range plane rotor
(`p ≥ 4`) and Shlosman's rotator on the circle, the Heisenberg models on `S^{N-1}` with invariance
under all of `SO(N)` (every positive-determinant isometry is a product of plane rotations, Cartan–Dieudonné,
in the Mathlib layer), and **Corollary (9.24)**: a dissipative symmetry group forces `𝒢(βΦ) = ∅`.

**Chapter 10, §10.1** (`GibbsMeasure/Specification/MarkovInt.lean`): Markov specifications and
Markovian densities on `ℤ` (10.2), the chain specification of transition densities (10.3), Markov
chains (10.4) with (10.5) as an equivalence, the two-sided, one-sided, local and global Markov
properties (10.6)–(10.8), (10.10), **Theorem (10.9)** in all three parts, and **Example (10.11)**:
a Markov chain with transition densities is a Gibbs measure for the chain specification; Chapter 3
is the finite-state instance (`GibbsMeasure/Model/MarkovChainInt.lean`). **§10.2**
(`GibbsMeasure/Specification/MarkovIntChains.lean`): the marginal densities and the backward
martingale (10.12)–(10.20), **Theorem (10.21)** — every extreme Gibbs measure of a Markov
specification is a Markov chain, for any state space — and Corollary (10.22). **§10.3**
(`GibbsMeasure/Specification/MarkovIntUniqueness.lean`): irreducibility (10.23), **Theorem (10.25)**
and Proposition (10.26) (shift-invariant Gibbs measures of an irreducible homogeneous Markov
specification are Markov chains), the backward-martingale ergodic theorem (10.30)–(10.34), and
**Theorem (10.35)**: at most one shift-invariant Gibbs measure, every such being extreme. **Examples (10.24)**: a shift-invariant nearest-neighbour potential on `ℤ` with bounded
single-site partition function has irreducible `ρ^Φ` (`GibbsMeasure/Model/MarkovChainInt.lean`), and
the countable-state Markovian modification of an irreducible aperiodic stochastic matrix is
irreducible (`GibbsMeasure/Model/BoundaryLawUniqueness.lean`), through Breiman's eventual
positivity `P^n(x,y) > 0` for large `n`, proved from the period as the gcd of return times in
`GibbsMeasure/Mathlib/Probability/Kernel/CountableMatrix/Recurrence.lean`.

**Chapter 11, first steps** (`GibbsMeasure/Model/BoundaryLaw.lean`,
`GibbsMeasure/Mathlib/Probability/Kernel/CountableMatrix.lean`): sites `ℤ`, a *countable* state
space, counting measure. A positive matrix `Q` with finite powers (11.1) is Mathlib's kernel
`Kernel.ofMatrix Q`, its powers the powers in the monoid `Kernel E E`; Georgii's `γ^Q` is the
λ-specification of counting measure with the bond weights, with (11.2) and (11.3) as theorems and
**Remark (11.4)** — `γ^P = γ^Q` iff `P(x,y) = Q(x,y) r(y)/(q r(x))` — in both directions. A
**boundary law** (11.8) is a pair of families of row and column vectors, and **Theorem (11.9)(a)**:
the probability measure with the cylinder probabilities (11.10), built by Kolmogorov extension, is
a Gibbs measure for `γ^Q`. Chapter 3 is the finite-state instance (`Q = P` stochastic, `ℓ_i = α_P`,
`r_i = 1`). Georgii (1.33) is proved for the λ-specification of any σ-finite a priori measure on
the way. **Theorem (11.9)(b)** (`GibbsMeasure/Model/BoundaryLawUniqueness.lean`): every Markov
chain in `𝒢(γ^Q)` is the measure of a boundary law, with the transition matrices (11.11);
(11.12), **Theorem (11.13)** in both directions — `𝒢_Θ(γ^Q) ≠ ∅` iff `Q` is equivalent to a
positive-recurrent stochastic matrix, and then it is a singleton, via the irreducibility of `γ^Q`'s
densities and (10.35) — **(11.9)(c)**, **(11.14)**, **(11.15)** for every extreme point, **(11.17)**,
and (11.16). The recurrence theory
(11.6)–(11.7) — the convergence parameter `L(Q)`, the recurrence/transience dichotomy, and
Proposition (11.7) in all three parts — is built at the Mathlib layer
(`GibbsMeasure/Mathlib/Probability/Kernel/CountableMatrix/Recurrence.lean`); the first-passage
characterisations are not, since Mathlib has no strong Markov property. **Comment (11.18)(2)** and
**Corollary (11.19)** (`GibbsMeasure/Model/BoundaryLawExamples.lean`): a transfer matrix with
`Q/(uv)` bounded above and below is Gibbsian for the nearest-neighbour potential `−log[Q/(uv)]`,
whose a priori measure is then finite, so Theorem (8.39) gives a unique Gibbs measure, while that
same hypothesis is incompatible with the uniqueness condition of (11.17); for a translation-invariant summable positive `Q` on an infinite countable
group, `𝒢(γ^Q) = ∅`, because the equivalent stochastic matrix inherits homogeneity from (11.7) and
a homogeneous stochastic matrix on an infinite group is never positive recurrent. **§§11.2–11.4**
(`GibbsMeasure/Model/{SpitzerCox,Kalikow,SpitzerBrokenInvariance}.lean`): the Spitzer–Cox
branching-with-immigration matrix, reversible with respect to the unit Poisson weights, whose
two-parameter boundary laws give an *uncountable* Gibbs simplex; Kalikow's example with infinitely
many extreme points but a unique shift-invariant phase, and the closed form of its powers; and
Spitzer's critical branching, where the first-passage decomposition is built in general matrix form
(`GibbsMeasure/Mathlib/Probability/Kernel/CountableMatrix/FirstPassage.lean`) since Mathlib has no
hitting-time API. The Poisson limit theorem in the form Georgii cites — trial count free rather
than equal to the index, with convergence in total variation — is built in
`GibbsMeasure/Mathlib/Probability/Distributions/Poisson/Convergence.lean`, together with a Scheffé
lemma for series and a Tannery lemma for growing sums, none of which Mathlib has. With it,
**(11.46)** is proved in full: the Gibbs simplex is nonempty for every immigration law, and under
Georgii's null recurrence, which is shown to be attainable, no change of measure of `Q` is positive
recurrent (Kac's inequality, in the Mathlib layer), every shift moves the Gibbs measures and there
are infinitely many extreme ones. **(11.31)** is proved in the form `ex 𝒢(γ^Q) = {μ^{u,v}}`, with
the quantitative half of **(11.9)(c)** (the limit formulas for the boundary law of an extreme Gibbs
measure, by the backward martingale theorem along the tails, in `GibbsMeasure/Model/BoundaryLawLimits.lean`)
and the almost-sure limits `U`, `V` by Chebyshev and Borel–Cantelli, and in the form
`μ = ∫ μ^{u,v} m(du,dv)` with `m` the law of `(U,V)`, unique. **(11.33)** in full
(`GibbsMeasure/Model/SpitzerCoxMarkovChains.lean`): the Markov chains in `𝒢(γ^Q)` are the mixtures
`∫∫ e^{uv} μ^{u,v} m₁(du) m₂(dv)`, equivalently `U`, `V` independent under the tilt `e^{−UV}μ`, via
the two-sided Markov property of boundary-law measures; **(11.39)** in full
(`GibbsMeasure/Model/KalikowClassification.lean`): `ex 𝒢 = {μ_Q} ∪ {μ_j}`, the boundary limit `Z`
exists a.s., the decomposition `μ = μ(Z=−∞)μ_Q + ∑_j μ(Z=j)μ_j`, and every Gibbs measure is a
Markov chain with matrix `Q`; and the closing remarks of §11.4 (`θ_j μ^c = μ^{cp^{−2j}}`, `ex 𝒢`
uncountable), including the total-variation estimate Georgii asserts without proof.

**§6.1** (`GibbsMeasure/Model/InhomogeneousIsingChain.lean`): **Theorem (6.4)** in both
directions — under `∑ e^{-2J_n} < ∞` the inhomogeneous Ising chain has exactly the Gibbs measures
`[μ₋, μ₊]`, with `μ₊` the limit of `γ_{Λ_N}(·|ω)` along eventually-positive `ω`; without it the
Gibbs measure is unique ((6.7)(2)); **(6.7)(1)**: `𝒢(βΦ) = [μ₋^β, μ₊^β]`, `μ₊^β(σ_n) → 1` and
`μ_±^β → δ_±` locally as `β → ∞`, every local limit a mixture of the two ground states; **(6.7)(3)**:
`μ_±` are the extreme points, carried by the disjoint tail events `A_±`, and the bond graph of equal
neighbouring spins has a unique infinite component almost surely under every Gibbs measure.

Not yet done: the Fréchet forms of the continuous differentiability in (8.37) and of the twice-continuous
differentiability in (16.17), both proved along every line of `𝒟`; in (12.31)(b) the extremality of
`μ_#` in `𝒢_{I(B)}` (step 5; `Model/TreeMarkovChainMixing.lean`, not yet imported); (13.40) in full
and (13.44)–(13.45); Georgii's closure bound in (15.46) for a non-convex `C` over an infinite state
space; the cone description of `ℬ⁻_Θ(σ₀)` in (16.25)(2) and (16.26)–(16.27); the Berg–Maserick
converse (17.28)(1), cited without proof; 18.3.4 and the conclusion of 18.3.10; (19.9)–(19.10),
Examples (19.19)–(19.20); discharge of (20.19) for nearest-neighbour `J` in (20.15). Several later
results are formalised but not yet imported from `GibbsMeasure.lean` — see the file paths marked
above.

### Code organisation

The Lean code is contained in the directory `GibbsMeasure/`. The subdirectories are:
* `Mathlib`: Material missing from existing Mathlib developments
* `Prereqs`: New developments to be integrated to Mathlib

## What next?

On top of the new developments, there are many basic lemmas needed for this project that are
currently missing from Mathlib.

See the [upstreaming dashboard](https://or4nge19.github.io/GibbsMeasure/upstreaming) for more information.

## Getting the project

To build the Lean files of this project, you need to have a working version of Lean.
See [the installation instructions](https://lean-lang.org/install/).
Alternatively, click on the button below to open an Ona workspace containing the project.

[![Open in Gitpod](https://gitpod.io/button/open-in-gitpod.svg)](https://gitpod.io/#https://github.com/or4nge19/GibbsMeasure)

In either case, run `lake exe cache get` and then `lake build` to build the project.

## Contributing

**This project is open to contribution.**

## Source reference

[G]: https://doi.org/10.1515/9783110250329
