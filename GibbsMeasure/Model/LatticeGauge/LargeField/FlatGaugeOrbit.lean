/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatGreenWeighted
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalChart

/-!
# CMP 102b (123)–(127) at `U = 1`: criticality on the `Q`-fibre by a chart, or by gauge orbits

T. Bałaban, CMP 102 (1985) 277 (CMP 102b; local `reference_docs/balaban1985-3`), E.md:63–99 and
F.md:53, :87–97. With the flat objects of `FlatFibreCriticality` (`𝒬` the line sums of the levels,
`𝒬′` the axial cell sums, `ℛ` the Landau projection, `𝒟` the flat gradient, `Δ₁ = ½ C* C`), the
corrected (165)–(167) at the critical configuration
(`exists_norm_le_max_of_forall_star_dotProduct_eq_zero_of_source`) has one hypothesis besides the
slice and the data bound: **criticality on the `Q`-fibre**, `Δ₁ A + f ⊥ ker 𝒬` with
`Δ₁ A + f` the gradient of `𝔉(A′) = ½ ⟨A′, ∂*∂ A′⟩ + V(A′)` of (157). This file derives it

* **by a chart** (§F, the consumer of (158)): `star_dotProduct_eq_zero_of_isCriticalConfiguration`
  — if `A` is the chart image of a critical configuration of (6) and the chart maps the linear
  fibre into the data fibre, the gradient is orthogonal to `ker 𝒬` (no gauge orbit needed);
* **by gauge orbits** (§E, (123)–(127)): `forall_star_dotProduct_half_curl_add_eq_zero_of_orbit` —
  slice criticality, `𝔉` constant along curves through `A` with tangents `X (𝒫 δ)` in `ker 𝒬`,
  and `‖𝒟 𝒫 δ - X (𝒫 δ)‖ ≤ θ ‖δ‖`, `θ < 1`, give criticality on the fibre, where
  `𝒫 = G′ ℛ 𝒟ᴴ` is **the explicit Landau decomposition at `U = 1`**
  (`averageOn_mulVec_landauGauge_eq_zero_and`): `𝒬′ 𝒫 δ = 0`, `𝒟ᴴ 𝒟 𝒫 δ = ℛ 𝒟ᴴ δ`,
  `ℛ 𝒟ᴴ (δ - 𝒟 𝒫 δ) = 0` (`G′` the Green function of the cell sums at coupling `1`).

Both are REDUCTIONS. Missing (owed, Divergences CMP102b-P4-C4): for the chart, the chart at the
carrier's configurations (CMP 99a Theorem 2 at the cube of §F with (152)–(153), and the
identification of the leaf's data map with the averages that (48) linearises); for the orbits,
the functional `𝔉` of (157) with the nonabelian gauge action and the bound of its orbit tangents
at the critical configuration. Witnesses: `exists_hasFDerivAt_gaugeOrbit_witness` (the linear
model at any geometry with a bond of the levels and any `A`, `φ ≠ 0`),
`nonempty_levelBond_const_univ` and `exists_isCriticalConfiguration_chart_flat_witness` (one-cell
torus, `A ≠ 0`, `φ ≠ 0`).

* `exists_norm_le_max_of_isCriticalConfiguration_of_chart`: **the corrected (165)–(167) for a
  critical configuration of (6) through a chart** — the `A₁` term with the fibre criticality
  derived from Proposition 8's own hypothesis; a REDUCTION to the chart and to (98) only.
-/

@[expose] public section

open Finset Matrix Filter Topology
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

/-- **A real part vanishing on a complex direction and on its multiple by `i` is a vanishing
pairing**: `Re ⟨δ, g⟩ = 0` and `Re ⟨i δ, g⟩ = 0` give `⟨δ, g⟩ = 0`. -/
theorem star_dotProduct_eq_zero_of_re {m : Type*} [Fintype m] {δ g : m → ℂ}
    (h₁ : (star δ ⬝ᵥ g).re = 0) (h₂ : (star (Complex.I • δ) ⬝ᵥ g).re = 0) :
    star δ ⬝ᵥ g = 0 := by
  have h : star (Complex.I • δ) ⬝ᵥ g = -Complex.I * (star δ ⬝ᵥ g) := by
    rw [star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_I]
  rw [h, neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_sub, neg_neg] at h₂
  exact Complex.ext h₁ h₂

/-- **A critical configuration gives a pairing orthogonal to the fibre of a chart** (CMP 102b
F.md:53, :87–97, at the coordinates `A′` of (157)): let `U = Ψ A` be a critical configuration of
`S` in the class `R` with the data `V`, let the chart `Ψ` on the complex vectors map the points of
the affine fibre `{Q x = Q A}` near `A` into `R` and the fibre `M = V`, with `t ↦ j (Ψ (A + t δ))`
differentiable at `0` for `δ ∈ ker Q`, and let `S ∘ Ψ` have at `A` the real derivative
`δ ↦ Re ⟨δ, g⟩`. Then `⟨δ, g⟩ = 0` for every `δ ∈ ker Q`. At `Q = 𝒬` and `g = Δ₁ A + f` this is the
criticality on the `Q`-fibre of `exists_norm_le_max_of_forall_star_dotProduct_eq_zero_of_source`.
Reduction to the chart (owed at the carrier's configurations, Divergences CMP102b-P4-C4). -/
theorem star_dotProduct_eq_zero_of_isCriticalConfiguration {C D E m b : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [Finite m] [Fintype b] {j : C → E} {S : C → ℝ}
    {M : C → D} {R : Set C} {V : D} {U : C} (hU : IsCriticalConfiguration j S M R V U)
    {Ψ : (b → ℂ) → C} {A g : b → ℂ} (hΨ : Ψ A = U) (Q : Matrix m b ℂ)
    (hfib : ∀ᶠ x in 𝓝 A, Q *ᵥ x = Q *ᵥ A → Ψ x ∈ R ∧ M (Ψ x) = V)
    (hj : ∀ δ, Q *ᵥ δ = 0 → DifferentiableAt ℝ (fun t : ℝ ↦ j (Ψ (A + t • δ))) 0)
    {φ : (b → ℂ) →L[ℝ] ℝ} (hS : HasFDerivAt (fun x ↦ S (Ψ x)) φ A)
    (hφ : ∀ δ, φ δ = (star δ ⬝ᵥ g).re) :
    ∀ δ, Q *ᵥ δ = 0 → star δ ⬝ᵥ g = 0 := by
  have := Fintype.ofFinite m
  set T : (b → ℂ) →L[ℝ] (m → ℂ) :=
    LinearMap.toContinuousLinearMap ((Matrix.mulVecLin Q).restrictScalars ℝ) with hT
  have hTx : ∀ x, T x = Q *ᵥ x := fun _ ↦ rfl
  have key := hU.apply_eq_zero_of_chart hΨ T (by simpa only [hTx] using hfib)
    (fun δ hδ ↦ hj δ (by rw [← hTx]; exact hδ)) hS
  intro δ hδ
  refine star_dotProduct_eq_zero_of_re ?_ ?_
  · rw [← hφ]
    exact key δ (by rw [hTx]; exact hδ)
  · rw [← hφ]
    exact key _ (by rw [hTx, mulVec_smul, hδ, smul_zero])

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The flat gauge field. -/
local notation "𝟙" => (1 : LatticeLink (ι → ZMod n) ι →
  unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))

attribute [local instance] instDecidableEqLevelBondRows

section OneGeometry

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {o : List ι}

/-- The flat curl form `½ C* C` on the `1`-forms of the torus. -/
local notation "Δ₁" => Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
  ((covariantCurlMatrix (Pi.single · 1) 𝟙)ᴴ * covariantCurlMatrix (Pi.single · 1) 𝟙))
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)

/-- The flat differences read on the `1`-form coordinates of the torus. -/
local notation "𝒟" => Matrix.submatrix (torusDiffMatrix 𝟙)
  (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
  (Subtype.val : {x : (ι → ZMod n) × κ // Prod.fst x ∈ (univ : Finset (ι → ZMod n))} →
    (ι → ZMod n) × κ)

/-- The flat Landau projection of the axial cell sum. -/
local notation "ℛ₀" => multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1

/-- The axial cell sums `Q′` on the fields of the torus. -/
local notation "𝒬′" => averageOn univ L k Ω (layerCellSumMatrix o L k Ω 𝟙)

/-- The flat line sums read on the `1`-forms of the torus. -/
local notation "𝒬₁" => Matrix.submatrix (levelLineSumMatrix univ o L k Ω 𝟙) id
  (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)

/-- The explicit Landau gauge parameter `𝒫 = G′ ℛ 𝒟ᴴ` (`G′` the Green function of the axial
cell sums at coupling `1`). -/
local notation "𝒫" => (multiscaleOperatorOn univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)⁻¹ *
  ℛ₀ * (𝒟)ᴴ

/-- **The Landau decomposition at `U = 1` by an explicit linear operator** (CMP 102b (124)–(125)
linearised at `A = 0`, E.md:79–85: the solution of the linearised (125) is `λ = G′ ℛ 𝒟ᴴ δ`): for
every `1`-form `δ`, `λ = 𝒫 δ` has vanishing cell sums, `𝒟ᴴ 𝒟 λ = ℛ 𝒟ᴴ δ`, and `δ - 𝒟 λ`
satisfies the Landau condition. With `levelLineSum_mulVec_torusDiff_mulVec_eq_zero`, `δ ∈ ker 𝒬`
gives `δ - 𝒟 λ ∈ ker 𝒬 ∩ ker ℛ 𝒟ᴴ` (the existence form is
`exists_averageOn_mulVec_eq_zero_and_landau_sub_eq_zero`). -/
theorem averageOn_mulVec_landauGauge_eq_zero_and [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (δ : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) :
    𝒬′ *ᵥ (𝒫 *ᵥ δ) = 0 ∧ (𝒟)ᴴ *ᵥ (𝒟 *ᵥ (𝒫 *ᵥ δ)) = ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ δ) ∧
      ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ (δ - 𝒟 *ᵥ (𝒫 *ᵥ δ))) = 0 := by
  have hB := isUnit_multiscaleOperatorOn_layerCellSumMatrix_one (κ := κ) hgeom o
  have hdec := multiscaleOperatorOn_eq_add (U := 𝟙) (Q := layerCellSumMatrix o L k Ω 𝟙) (a := 1)
    hgeom (fun _ _ h ↦ layerCellSumMatrix_apply_ne_zero h) univ (fun _ _ ↦ mem_univ _)
  have hRR : ℛ₀ *ᵥ (ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ δ)) = ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ δ) := by
    rw [mulVec_mulVec, landau_mul_self_one o hgeom]
  obtain ⟨l, hl, hDl⟩ :=
    (landau_mulVec_eq_self_iff_exists_torusDiff o hgeom (ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ δ))).1 hRR
  have hop : multiscaleOperatorOn univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1 *ᵥ l =
      ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ δ) := by
    rw [hdec, add_mulVec, laplacianOn_univ_one_eq_conjTranspose_mul, ← mulVec_mulVec, hDl,
      ← mulVec_mulVec, ← mulVec_mulVec, hl, mulVec_zero, mulVec_zero, add_zero]
  have hPl : 𝒫 *ᵥ δ = l := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hop, mulVec_mulVec,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hB), one_mulVec]
  rw [hPl]
  refine ⟨hl, hDl, ?_⟩
  rw [mulVec_sub, mulVec_sub, hDl, hRR, sub_self]

/-- **CMP 102b (123)–(127) at `U = 1`: criticality on the `Q`-fibre from the Landau slice and the
gauge orbits** (E.md:63–99: "the space (43), (123) can be represented as a union of submanifolds,
each submanifold intersecting the subspace (42), (43) at exactly one point, and contained in an
orbit of the group of gauge transformations. This implies that the functional … is constant on
the submanifolds, and a critical point in the subspace (42), (43) is also a critical point in the
space (43), (123)"). Let `𝔉` have at `A` the real derivative `δ ↦ Re ⟨δ, Δ₁ A + f⟩`, let `A` be
critical on the slice (`⟨δ, Δ₁ A + f⟩ = 0` on `ker 𝒬 ∩ ker ℛ 𝒟ᴴ`), and for every `δ` let `𝔉` be
constant along a curve through `A` with tangent `X (𝒫 δ)` (the gauge orbit of the parameter
`𝒫 δ ∈ N(𝒬′)`), tangent to the fibre (`𝒬 X (𝒫 δ) = 0`) and close to the flat gauge direction:
`‖𝒟 𝒫 δ - X (𝒫 δ)‖ ≤ θ ‖δ‖` with `θ < 1`. Then `Δ₁ A + f ⊥ ker 𝒬`. REDUCTION of (127) to the
gauge orbits of the functional (157) at the critical configuration (owed, Divergences
CMP102b-P4-C4); the transversality of the print's submanifolds is derived here from the explicit
decomposition `averageOn_mulVec_landauGauge_eq_zero_and` by a Neumann series
(`HasFDerivAt.apply_eq_zero_of_slice_of_orbit_of_norm_lt_one`). -/
theorem forall_star_dotProduct_half_curl_add_eq_zero_of_orbit [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) {𝔉 : (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) → ℝ}
    {A f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ}
    {φ : (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) →L[ℝ] ℝ} (h𝔉 : HasFDerivAt 𝔉 φ A)
    (hφ : ∀ δ, φ δ = (star δ ⬝ᵥ (Δ₁ *ᵥ A + f)).re)
    (hslice : ∀ δ, 𝒬₁ *ᵥ δ = 0 → ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ δ) = 0 → star δ ⬝ᵥ (Δ₁ *ᵥ A + f) = 0)
    (X : ({x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ) →L[ℝ]
      (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ))
    (horbit : ∀ δ, ∃ γ : ℝ → BondOn (univ : Finset (ι → ZMod n)) κ → ℂ, γ 0 = A ∧
      HasDerivAt γ (X (𝒫 *ᵥ δ)) 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), 𝔉 (γ t) = 𝔉 A)
    (htan : ∀ δ, 𝒬₁ *ᵥ X (𝒫 *ᵥ δ) = 0) {θ : ℝ} (hθ : θ < 1)
    (hclose : ∀ δ, ‖𝒟 *ᵥ (𝒫 *ᵥ δ) - X (𝒫 *ᵥ δ)‖ ≤ θ * ‖δ‖) :
    ∀ δ, 𝒬₁ *ᵥ δ = 0 → star δ ⬝ᵥ (Δ₁ *ᵥ A + f) = 0 := by
  set T := LinearMap.toContinuousLinearMap ((Matrix.mulVecLin 𝒬₁).restrictScalars ℝ) with hT
  set S := LinearMap.toContinuousLinearMap
    ((Matrix.mulVecLin (ℛ₀ * (𝒟)ᴴ)).restrictScalars ℝ) with hS
  set X₀ := LinearMap.toContinuousLinearMap ((Matrix.mulVecLin 𝒟).restrictScalars ℝ) with hX₀
  set P := LinearMap.toContinuousLinearMap ((Matrix.mulVecLin 𝒫).restrictScalars ℝ) with hP
  have hTx : ∀ x, T x = 𝒬₁ *ᵥ x := fun _ ↦ rfl
  have hSx : ∀ x, S x = ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ x) := fun x ↦ (mulVec_mulVec x _ _).symm
  have hX₀x : ∀ y, X₀ y = 𝒟 *ᵥ y := fun _ ↦ rfl
  have hPx : ∀ x, P x = 𝒫 *ᵥ x := fun _ ↦ rfl
  have hlt : ‖(X₀ - X).comp P‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (le_max_right θ 0) fun x ↦ ?_)
      (max_lt hθ one_pos)
    rw [ContinuousLinearMap.comp_apply, _root_.sub_apply, hX₀x, hPx]
    exact (hclose x).trans (mul_le_mul_of_nonneg_right (le_max_left θ 0) (norm_nonneg x))
  have key := h𝔉.apply_eq_zero_of_slice_of_orbit_of_norm_lt_one T S X₀ X P
    (fun δ hT' hS' ↦ by
      rw [hφ, hslice δ ((hTx δ).symm.trans hT') ((hSx δ).symm.trans hS'), Complex.zero_re])
    (fun x ↦ horbit x) (fun δ hδ ↦ ?_) (fun x ↦ ?_) hlt
  · intro δ hδ
    refine star_dotProduct_eq_zero_of_re ?_ ?_
    · rw [← hφ]
      exact key δ ((hTx δ).trans hδ)
    · rw [← hφ]
      exact key _ (by rw [hTx, mulVec_smul, hδ, smul_zero])
  · obtain ⟨hl, -, hR⟩ := averageOn_mulVec_landauGauge_eq_zero_and hgeom δ
    refine ⟨?_, ?_⟩
    · rw [hTx, hX₀x, hPx, mulVec_sub, (hTx δ).symm.trans hδ,
        levelLineSum_mulVec_torusDiff_mulVec_eq_zero hgeom hl, sub_zero]
    · rw [hSx, hX₀x, hPx]
      exact hR
  · obtain ⟨hl, -, -⟩ := averageOn_mulVec_landauGauge_eq_zero_and hgeom x
    rw [hTx, hX₀x, hPx, mulVec_sub, levelLineSum_mulVec_torusDiff_mulVec_eq_zero hgeom hl,
      htan x, sub_zero]

/-- **Witness of the hypotheses of `forall_star_dotProduct_half_curl_add_eq_zero_of_orbit` and of
`star_dotProduct_eq_zero_of_isCriticalConfiguration` at the flat objects** (the linear model), on
every geometry with a bond `c` of the levels and at every `1`-form `A` (e.g. `A ≠ 0`):
`g = 𝒬ᴴ e_c ≠ 0`, `f = g - Δ₁ A`, `𝔉 = φ = Re ⟨·, g⟩ ≠ 0`, the orbits `t ↦ A + t 𝒟 𝒫 δ` with the
flat tangents (`θ = 0`); `A` is a critical configuration of `𝔉` in the fibre of `𝒬` (coordinates
and chart the identity). -/
theorem exists_hasFDerivAt_gaugeOrbit_witness [Nonempty ι] (hgeom : IsMultiscaleGeometry L k Ω)
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
    (A : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) :
    ∃ (𝔉 : (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) → ℝ)
      (φ : (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) →L[ℝ] ℝ)
      (f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ)
      (X : ({x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ) →L[ℝ]
        (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ)),
      HasFDerivAt 𝔉 φ A ∧ (∀ δ, φ δ = (star δ ⬝ᵥ (Δ₁ *ᵥ A + f)).re) ∧
      (∀ δ, 𝒬₁ *ᵥ δ = 0 → ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ δ) = 0 → star δ ⬝ᵥ (Δ₁ *ᵥ A + f) = 0) ∧
      (∀ δ, ∃ γ : ℝ → BondOn (univ : Finset (ι → ZMod n)) κ → ℂ, γ 0 = A ∧
        HasDerivAt γ (X (𝒫 *ᵥ δ)) 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), 𝔉 (γ t) = 𝔉 A) ∧
      (∀ δ, 𝒬₁ *ᵥ X (𝒫 *ᵥ δ) = 0) ∧ (∀ δ, ‖𝒟 *ᵥ (𝒫 *ᵥ δ) - X (𝒫 *ᵥ δ)‖ ≤ 0 * ‖δ‖) ∧
      IsCriticalConfiguration id 𝔉 (fun x ↦ 𝒬₁ *ᵥ x) Set.univ (𝒬₁ *ᵥ A) A ∧ φ ≠ 0 := by
  set g : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ := (𝒬₁)ᴴ *ᵥ Pi.single c 1 with hg
  have hg0 : g ≠ 0 := by
    intro h0
    have h1 : star (Pi.single c (1 : ℂ)) ᵥ* 𝒬₁ = 0 ᵥ* 𝒬₁ := by
      rw [zero_vecMul, ← conjTranspose_conjTranspose 𝒬₁, ← star_mulVec, ← hg, h0, star_zero]
    have h2 := injective_vecMul_levelLineSumMatrix_submatrix (o := o) (κ := κ) hgeom h1
    have h3 := congrFun h2 c
    simp at h3
  have horth : ∀ δ, 𝒬₁ *ᵥ δ = 0 → star δ ⬝ᵥ g = 0 := fun δ hδ ↦
    Matrix.star_dotProduct_conjTranspose_mulVec_eq_zero hδ _
  set φ : (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (star x ⬝ᵥ g).re
      map_add' := fun x y ↦ by rw [star_add, add_dotProduct, Complex.add_re]
      map_smul' := fun r x ↦ by
        rw [star_smul, smul_dotProduct, RingHom.id_apply, star_trivial, Complex.smul_re,
          smul_eq_mul] } with hφ
  have hφx : ∀ x, φ x = (star x ⬝ᵥ g).re := fun _ ↦ rfl
  set X := LinearMap.toContinuousLinearMap ((Matrix.mulVecLin 𝒟).restrictScalars ℝ) with hX
  have hXx : ∀ y, X y = 𝒟 *ᵥ y := fun _ ↦ rfl
  have hgauge : ∀ δ, 𝒬₁ *ᵥ (𝒟 *ᵥ (𝒫 *ᵥ δ)) = 0 := fun δ ↦
    levelLineSum_mulVec_torusDiff_mulVec_eq_zero hgeom
      (averageOn_mulVec_landauGauge_eq_zero_and hgeom δ).1
  have hfib : ∀ x, 𝒬₁ *ᵥ x = 𝒬₁ *ᵥ A → φ x = φ A := fun x hx ↦ by
    rw [← sub_eq_zero, ← map_sub, hφx, horth _ (by rw [mulVec_sub, hx, sub_self]),
      Complex.zero_re]
  refine ⟨φ, φ, g - Δ₁ *ᵥ A, X, φ.hasFDerivAt, fun δ ↦ by rw [add_sub_cancel, hφx],
    fun δ hδ _ ↦ by rw [add_sub_cancel]; exact horth δ hδ, fun δ ↦ ⟨fun t ↦ A + t • X (𝒫 *ᵥ δ),
      by simp, ?_, Eventually.of_forall fun t ↦ hfib _ ?_⟩, fun δ ↦ by rw [hXx]; exact hgauge δ,
    fun δ ↦ by rw [hXx, sub_self, norm_zero, zero_mul], ⟨Set.mem_univ _, rfl, ?_⟩, ?_⟩
  · simpa only [one_smul] using
      ((hasDerivAt_id' (x := (0 : ℝ))).smul_const (X (𝒫 *ᵥ δ))).const_add A
  · rw [mulVec_add, mulVec_smul, hXx, hgauge, smul_zero, add_zero]
  · intro γ hγ hev _
    refine (hasDerivAt_const (0 : ℝ) (φ A)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with t ht
    exact hfib _ ht.2
  · intro h0
    have h1 : ∀ δ, star δ ⬝ᵥ g = 0 := fun δ ↦ star_dotProduct_eq_zero_of_re
      (by rw [← hφx, h0, _root_.zero_apply])
      (by rw [← hφx, h0, _root_.zero_apply])
    exact hg0 (dotProduct_star_self_eq_zero.1 (h1 g))

end OneGeometry

/-- **The uniform geometry has a bond of the levels**: on the torus with every domain the whole
torus, `(k, blockCorner L k 0, μ)` is a bond of the level `k`. -/
theorem nonempty_levelBond_const_univ [Nonempty ι] {L : ℕ} (hL : 0 < L) (k : ℕ) :
    Nonempty (LevelBond (univ : Finset (ι → ZMod n)) L k (fun _ ↦ univ)) :=
  ⟨⟨((⟨k, Nat.lt_succ_self k⟩, blockCorner L k 0), Classical.arbitrary ι),
    blockCorner_blockCorner hL k 0, fun x _ ↦ (layer_const_univ k x).le,
    fun x _ ↦ (layer_const_univ k x).le, Or.inl (layer_const_univ k _), Or.inl (mem_univ _)⟩⟩

variable (ι) in
/-- **CMP 102b (165)–(167), the `A₁` term, for a critical configuration of (6) through a chart**
(F.md:53, :87–161, at `U = 1`, one colour): the corrected (165)–(167) at the critical configuration
(`exists_norm_le_max_of_forall_star_dotProduct_eq_zero_of_source`) with its criticality on the
`Q`-fibre derived (`star_dotProduct_eq_zero_of_isCriticalConfiguration`) from Proposition 8's own
hypothesis, a critical configuration `U` of the constrained problem (`IsCriticalConfiguration`:
"a critical configuration of (5) in the space (6)", F.md:173), and a chart `Ψ` with `Ψ A = U`
mapping the linear fibre `{𝒬 x = 𝒬 A}` near `A` into the class and the data fibre, with
`t ↦ j (Ψ (A + t δ))` differentiable, `S ∘ Ψ` (the functional `𝔉` of (157)) having at `A` the real
derivative `δ ↦ Re ⟨δ, Δ₁ A + f⟩` (`f = (δV/δA′)(A)`), `A` on the Landau slice and
`|f|_(-3) ≤ F` ((98)). No gauge orbit enters. REDUCTION to the chart and to (98): the chart at the
carrier's configurations (CMP 99a Theorem 2 at the cube of §F with (152)–(153), and the
identification of the leaf's data map with the averages that (48) linearises) and Proposition 4 are
owed (Divergences CMP102b-P4-C4, E2-ROUTE). Witness:
`exists_isCriticalConfiguration_chart_flat_witness`. -/
theorem exists_norm_le_max_of_isCriticalConfiguration_of_chart [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ B₀ B Bp ϱ₀ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B ∧ 0 ≤ Bp ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ (C D E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (j : C → E)
        (S : C → ℝ) (M : C → D) (R : Set C) (V : D) (U : C)
        (Ψ : (BondOn (univ : Finset (ι → ZMod n)) Unit → ℂ) → C)
        (φ : (BondOn (univ : Finset (ι → ZMod n)) Unit → ℂ) →L[ℝ] ℝ)
        (f A A₁ : BondOn (univ : Finset (ι → ZMod n)) Unit → ℂ)
        (Bd : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × Unit → ℂ) (F : ℝ),
        IsCriticalConfiguration j S M R V U → Ψ A = U →
        (∀ᶠ x in 𝓝 A, (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) *ᵥ x =
          (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) *ᵥ A →
          Ψ x ∈ R ∧ M (Ψ x) = V) →
        (∀ δ, (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) *ᵥ δ = 0 →
          DifferentiableAt ℝ (fun t : ℝ ↦ j (Ψ (A + t • δ))) 0) →
        HasFDerivAt (fun x ↦ S (Ψ x)) φ A →
        (∀ δ, φ δ = (star δ ⬝ᵥ (((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)) *ᵥ A + f)).re) →
        (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) *ᵥ A = Bd →
        flatLandauCodiff Unit o L k Ω *ᵥ A = 0 →
        A₁ = A - flatVariationalH Unit o L k Ω *ᵥ Bd →
        (∀ x ν, ‖f ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤ F * (layerScale L k Ω x ^ 3)⁻¹) →
        (∀ x ν, ‖A₁ ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
          max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x)⁻¹) ∧
        (∀ x ν μ, ‖A₁ ⟨((x + Pi.single μ 1, ν), ()), Or.inl (mem_univ _)⟩ -
          A₁ ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
            max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x ^ 2)⁻¹) ∧
        (∀ x ν, ‖(((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) Subtype.val *ᵥ A₁)
            ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
          max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x ^ 3)⁻¹) ∧
        (∀ x ν, ‖((((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) Subtype.val +
            (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)
              (Subtype.val : {x : (ι → ZMod n) × Unit // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                _) *
            ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)
              (Subtype.val : {x : (ι → ZMod n) × Unit // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                _))ᴴ) *ᵥ A₁) ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
          max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x ^ 3)⁻¹) := by 
  obtain ⟨B₀, B, Bp, ϱ₀, hB₀, hB, hBp, H⟩ :=
    exists_norm_le_max_of_forall_star_dotProduct_eq_zero_of_source ι hL
  refine ⟨B₀, B, Bp, ϱ₀, hB₀, hB, hBp, ?_⟩
  intro ϱ hϱ n _ k Ω o hgeom ho ho' hsep C D E _ _ _ j S M R V U Ψ φ f A A₁ Bd F hU hΨ hfib hj
    hS hφ hQA hRA hA₁ hf
  exact H ϱ hϱ n k Ω o hgeom ho ho' hsep f A A₁ Bd F hQA hRA
    (star_dotProduct_eq_zero_of_isCriticalConfiguration hU hΨ _ hfib hj hS hφ) hA₁ hf


/-- **Witness of the hypotheses of `exists_norm_le_max_of_isCriticalConfiguration_of_chart`** on
the one-cell torus `n = L^k` (`8^7 ≤ L^k`, two directions; separated at every `ϱ`): `A = A₀ ≠ 0`
the slice component of the GAP-165 `1`-form (`𝒬 A₀ = 0`, `ℛ 𝒟ᴴ A₀ = 0`, so `Bd = 0` and
`A₁ = A₀`), the action `S = Re ⟨·, 𝒬ᴴ e_c⟩`, `c` a bond of the levels, critical at `A₀` in the fibre
of `𝒬` (`exists_hasFDerivAt_gaugeOrbit_witness`), with derivative `φ ≠ 0`, the chart and the
coordinates the identity, `f = 𝒬ᴴ e_c - Δ₁ A₀` and a finite `F`. -/
theorem exists_isCriticalConfiguration_chart_flat_witness {L : ℕ} (hL : 2 ≤ L) {μ₁ μ₂ : ι}
    (hμ : μ₁ ≠ μ₂) (k : ℕ) (hk : 8 ^ 7 ≤ L ^ k) [NeZero (L ^ k)] {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ∃ (S : (BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → ℂ) → ℝ)
      (φ : (BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → ℂ) →L[ℝ] ℝ)
      (f A : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → ℂ) (F : ℝ),
      IsCriticalConfiguration id S (fun x ↦
        (levelLineSumMatrix univ o L k (fun _ ↦ univ)
          (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _) *ᵥ x) Set.univ
        ((levelLineSumMatrix univ o L k (fun _ ↦ univ)
          (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _) *ᵥ A) A ∧
      (∀ᶠ x in 𝓝 A,
        (levelLineSumMatrix univ o L k (fun _ ↦ univ)
          (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _) *ᵥ x =
        (levelLineSumMatrix univ o L k (fun _ ↦ univ)
          (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _) *ᵥ A →
        id x ∈ (Set.univ : Set (BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → ℂ)) ∧
          (levelLineSumMatrix univ o L k (fun _ ↦ univ)
            (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _) *ᵥ id x =
          (levelLineSumMatrix univ o L k (fun _ ↦ univ)
            (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _) *ᵥ A) ∧
      (∀ δ,
        (levelLineSumMatrix univ o L k (fun _ ↦ univ)
          (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _) *ᵥ δ = 0 →
        DifferentiableAt ℝ (fun t : ℝ ↦ id (id (A + t • δ))) 0) ∧
      HasFDerivAt (fun x ↦ S (id x)) φ A ∧
      (∀ δ, φ δ = (star δ ⬝ᵥ (((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (L ^ k))) (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod (L ^ k))) 1)).submatrix
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _)
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _)) *ᵥ A +
              f)).re) ∧
      (levelLineSumMatrix univ o L k (fun _ ↦ univ)
        (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _) *ᵥ A = 0 ∧
      flatLandauCodiff Unit o L k (fun _ ↦ univ) *ᵥ A = 0 ∧
      (∀ x ν, ‖f ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
        F * (layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (L ^ k)))) x ^ 3)⁻¹) ∧
      A ≠ 0 ∧ φ ≠ 0 := by
  have : Nonempty ι := ⟨μ₁⟩
  have hgeom : IsMultiscaleGeometry L k (fun _ ↦ (univ : Finset (ι → ZMod (L ^ k)))) :=
    isMultiscaleGeometry_const_univ (by omega) dvd_rfl
  obtain ⟨δ, hQδ, ⟨l, hl, hR⟩, hne⟩ :=
    exists_levelLineSum_eq_zero_and_landau_sub_ne_zero_and_ne_zero hL hμ k hk ho ho'
  set A₀ := δ - (torusDiffMatrix (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
    unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix
      (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _)
      (Subtype.val : {x : (ι → ZMod (L ^ k)) × Unit //
        x.1 ∈ (univ : Finset (ι → ZMod (L ^ k)))} → _) *ᵥ l with hA₀
  have hA₀ne : A₀ ≠ 0 := (hne l hR).1
  have hQA₀ : (levelLineSumMatrix univ o L k (fun _ ↦ univ) (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _) *ᵥ A₀ = 0 := by
    rw [hA₀, mulVec_sub, hQδ, levelLineSum_mulVec_torusDiff_mulVec_eq_zero (o := o) hgeom hl,
      sub_zero]
  have hRA₀ : flatLandauCodiff Unit o L k (fun _ ↦ univ) *ᵥ A₀ = 0 := by
    rw [flatLandauCodiff, ← mulVec_mulVec]
    exact hR
  obtain ⟨c⟩ := nonempty_levelBond_const_univ (ι := ι) (n := L ^ k) (by omega : 0 < L) k
  obtain ⟨𝔉, φ, f, _X, h𝔉, hφ, _, _, _, _, hcrit, hφ0⟩ :=
    exists_hasFDerivAt_gaugeOrbit_witness (κ := Unit) (o := o) hgeom (c, ()) A₀
  obtain ⟨F, hF⟩ := exists_forall_norm_euclideanField_le_mul_inv_layerScale_pow (k := k)
    (by omega : 0 < L) (fun _ ↦ (univ : Finset (ι → ZMod (L ^ k)))) 3 f
  refine ⟨𝔉, φ, f, A₀, F, hcrit, Eventually.of_forall fun x hx ↦ ⟨Set.mem_univ _, hx⟩,
    fun _ _ ↦ by fun_prop, h𝔉, hφ, hQA₀, hRA₀, fun x ν ↦ ?_, hA₀ne, hφ0⟩
  have h := hF x ν
  rw [norm_euclideanField_unit] at h
  exact h

end LatticeGauge.Multiscale
