/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCoercive
public import GibbsMeasure.Model.LatticeGauge.GaugeAverageKernel
public import GibbsMeasure.Model.LatticeGauge.TowerStep
public import GibbsMeasure.Mathlib.Analysis.Matrix.WeightedInverse

/-!
# The basic operator `Δ_a` of the `1`-forms and its Green operator at the trivial gauge field

T. Bałaban, CMP 99 (1985), 389, (3.26)–(3.27): on the `1`-forms with Dirichlet conditions on
`Ω₀ᶜ`, `Δ_a↾Ω₀ = Ω₀ (Δ + D R D* + Q* a Q) Ω₀` and `G = (Δ_a↾Ω₀)⁻¹`.

* **The `1`-forms of a domain** (`BondOn S κ`): a set of sites `Ω` also denotes the set of bonds
  with at least one end-point in `Ω` (T. Bałaban, CMP 96 (1984), 223, p. 224), so the coordinates
  of the `1`-forms on `Ω₀ = S` are the links `(x, μ)` with `x ∈ S` or `x + e_μ ∈ S`, and a colour.
  This is the convention of the bonds of the levels (`IsLevelBond`).
* **The operator** (`multiscaleOneFormOperator S L k Ω U Q' Q a`): the compression to
  `BondOn S κ` of `½ Cᴴ C + D R Dᴴ + Qᴴ W Q`, `C` the covariant curl, `D` the covariant
  differences on the fields of `S`, `R` the Landau projection of the averaging `Q'` of the cells
  (`multiscaleLandauProjection`, CMP 99 (3.21)–(3.25)) and `Qᴴ W Q` the averaging energy (3.16)
  of the line sums `Q` on the bonds of the levels (rows `LevelBond S L k Ω × κ`, sum
  normalisation, `W = levelBondWeight`). Bałaban's `Q` is `L^{j(d+1)} Q_j(U)` of (3.15), paired
  with the gauge average `Q'_j(U)` of (3.19); at `U = 1` it is `levelLineSumMatrix`. At `U = 1`
  the curl part is the Hessian `Δ` of the Wilson action, `½ Cᴴ C`; at `U ≠ 1` Bałaban's `Δ(U)`
  adds the bounded term `Δ'(U)` of (3.10), not included here.
* **Positivity and energy** (`posSemidef_multiscaleOneFormOperator`,
  `re_star_dotProduct_multiscaleOneFormOperator_univ_le`): for `a ≥ 0` the operator is positive
  semidefinite at every field `U`, averaging `Q'` and matrix of line sums `Q`, and on the torus
  `Re ⟨v, T v⟩ ≤ ½ ‖C v‖² + ‖Dᴴ v‖² + ∑ W ‖Q v‖²` (the Landau part `‖R Dᴴ v‖² ≤ ‖Dᴴ v‖²`, `R` a
  star projection at every field, `isStarProjection_multiscaleLandauProjection'`).
* **The scalar part does not see the exterior** (research note rs75 (2.4)): if `z` vanishes on the
  links with an end point in `S`, then `Dᴴ z = 0` for the covariant differences `D` on the fields
  of `S` (`conjTranspose_torusDiffMatrix_submatrix_mulVec_eq_zero`), hence `D R Dᴴ z = 0` for
  every `R`, however nonlocal (`torusDiffMatrix_submatrix_mul_mul_conjTranspose_mulVec_eq_zero`),
  at every background.
* **The contained/boundary split of the curl part** (research note rs77 (5.1),
  `conjTranspose_mul_covariantCurlMatrix_submatrix_eq_add`): on `BondOn S κ`,
  `e* Cᴴ C e = e* C_inᴴ C_in e + e* C_bdᴴ C_bd e` with `C_in` the rows on the oriented plaquettes
  with all four corners in `S`, `C_bd` those meeting `S` and not contained in it, and the boundary
  correction positive semidefinite; a row of a plaquette disjoint from `S` vanishes on `BondOn S κ`
  (`covariantCurlMatrix_apply_eq_zero_of_forall_notMem`).
* **The boundary correction vanishes on variations with zero fine data** (research note rs77
  (5.3)): if every site within graph distance `2` of `Sᶜ` has layer `0` (a domain sequence with
  separation `ϱ ≥ 2`, `IsDomainSequence.layer_eq_zero_of_dist_le`), a `1`-form `h` vanishing on
  the bonds of level `0` has `C_bd e h = 0` (`sum_covariantCurlMatrix_mul_eq_zero_of_isLevelBond_
  zero`, the rows read only the links of their plaquette,
  `corners_of_covariantCurlMatrix_apply_ne_zero`), so `T_∂ h = 0`
  (`boundaryCurl_mulVec_eq_zero_of_isLevelBond_zero`) and `⟨h, K_full v⟩ = ⟨h, K_in v⟩` for every
  `v` (`star_dotProduct_multiscaleOneFormOperator_mulVec_eq_of_isLevelBond_zero`). This is a
  statement on the constrained variations only: the unrestricted gradients of the two operators
  differ by `½ T_∂ v`, and `T_∂` is not small (rs77 (5.2)).
* **The Landau projection depends only on the kernel of the averaging**
  (`multiscaleLandauProjection_eq_of_ker`): it is the star projection onto `Δ_U N(Q')`, so two
  averagings with the same kernel, at any couplings, give the same `R`. At `U = 1` the average of
  gauge transformations (`gaugeAverageKernel`, CMP 98 (78)–(80)) is the cell sum
  (`cellKernelMatrix_gaugeAverageKernel_one`).
* **The Hilbert bounds of `G` at `U = 1`** (`exists_inv_multiscaleOneFormOperator_bounds_one`),
  on the torus (`Ω₀ = T_η`, the choice of CMP 96, p. 228), for every averaging `Q'` of the cells
  whose kernel is that of the cell sums, uniformly in the volume, the depth and the domains:
  `⟨f, G f⟩ ≤ K ∑ ℓ² ‖f‖²`, `∑ ℓ⁻² ‖G f‖² ≤ K² ∑ ℓ² ‖f‖²` and `‖C G f‖² ≤ 2 K ∑ ℓ² ‖f‖²`
  (research note rs17 (19.5)–(19.7)), from the coercivity of the flat gauge-fixed form
  (`exists_sum_mul_norm_sq_le_gaugeFixed_one`) and
  `Matrix.re_star_dotProduct_half_gaugeFixed_mulVec`. Instances: the axial cell sum
  (`exists_inv_multiscaleOneFormOperator_layerCellSumMatrix_bounds_one`) and the average of gauge
  transformations (`exists_inv_multiscaleOneFormOperator_gaugeAverageKernel_bounds_one`).
  **Dependence of the constants**: `K` and `ϱ₀` are chosen after `ι`, the colour type `κ`, `L`
  and `a`. They depend on `card κ`, through `multiscaleError` and `greenScaleConst` (with
  `m = card κ`) and the factor `(card κ)⁴`. This is a fixed number for a given gauge group and
  representation (`card κ = N² - 1` for the adjoint of `SU(N)`), so the bounds are uniform in the
  volume, the depth and the domains, as stated. A `κ`-free constant is not claimed.
-/

@[expose] public section

open Finset Matrix RCLike

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-! ### The operator -/

section Operator

/-- **The `1`-form coordinates of a domain `S`** (T. Bałaban, CMP 96 (1984), 223, p. 224: a set of
sites `Ω` also denotes the set of bonds with at least one end-point in `Ω`): the links `(x, μ)`
with `x ∈ S` or `x + e_μ ∈ S`, and a colour. -/
abbrev BondOn (S : Finset (ι → ZMod n)) (κ : Type*) : Type _ :=
  {b : ((ι → ZMod n) × ι) × κ // b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S}

/-- **The basic operator of the `1`-forms with Dirichlet conditions on `Sᶜ`** (T. Bałaban, CMP 99
(1985), 389, (3.26)–(3.27), the curl part `½ Cᴴ C` being the Hessian `Δ` at `U = 1`):
`S (½ Cᴴ C + D R Dᴴ + Qᴴ W Q) S` on `BondOn S κ`, `R` the Landau projection of the averaging `Q'`
of the cells and `Qᴴ W Q` the averaging energy of the line sums `Q` on the bonds of the levels
(sum normalisation; Bałaban's `Q_j(U)` of (3.15) times `L^{j(d+1)}`). -/
noncomputable def multiscaleOneFormOperator (S : Finset (ι → ZMod n)) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) (a : ℝ) :
    Matrix (BondOn S κ) (BondOn S κ) ℂ :=
  ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
      covariantCurlMatrix (Pi.single · 1) U) +
    (torusDiffMatrix U).submatrix id Subtype.val * multiscaleLandauProjection S L k Ω U Q' a *
      ((torusDiffMatrix U).submatrix id Subtype.val)ᴴ +
    Qᴴ * diagonal (fun b : LevelBond S L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) * Q)).submatrix
    Subtype.val Subtype.val

omit [Fintype κ] [DecidableEq κ] in
/-- On the torus every link is a `1`-form coordinate of `univ`. -/
theorem extend_val_bondOn_univ (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    Function.extend (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
      (fun i ↦ v i.1) 0 = v := by
  funext p
  exact Subtype.val_injective.extend_apply (fun i : BondOn univ κ ↦ v i.1) 0
    ⟨p, Or.inl (mem_univ _)⟩

omit [NeZero n] in
/-- The covariant difference on the link `b` reads only the two end points of `b`. -/
theorem torusDiffMatrix_apply_eq_zero
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {b : ((ι → ZMod n) × ι) × κ}
    {y : (ι → ZMod n) × κ} (h₀ : y.1 ≠ b.1.1) (h₁ : y.1 ≠ b.1.1 + Pi.single b.1.2 1) :
    torusDiffMatrix U b y = 0 := by
  have hy : y ≠ (b.1.1, b.2) := fun h ↦ h₀ (by rw [h])
  simp [torusDiffMatrix, covariantDiffMatrix, h₁, hy]

/-- **The adjoint covariant differences on the fields of `S` do not see the exterior** (research
note rs75 (2.4)): at every background, if `z` vanishes on the `1`-form coordinates of `S` (the
links with an end point in `S`, `BondOn S κ`), then `Dᴴ z = 0` for `D` the covariant
differences on the fields supported on `S`. -/
theorem conjTranspose_torusDiffMatrix_submatrix_mulVec_eq_zero (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {z : ((ι → ZMod n) × ι) × κ → ℂ}
    (hz : ∀ b : ((ι → ZMod n) × ι) × κ, (b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S) → z b = 0) :
    ((torusDiffMatrix U).submatrix id
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ *ᵥ z = 0 := by
  funext s
  simp only [mulVec, dotProduct, conjTranspose_apply, submatrix_apply, id, Pi.zero_apply]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hb : b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S
  · rw [hz b hb, mul_zero]
  · obtain ⟨h₀, h₁⟩ := not_or.1 hb
    rw [torusDiffMatrix_apply_eq_zero U (fun h ↦ h₀ (h ▸ s.2)) (fun h ↦ h₁ (h ▸ s.2)),
      star_zero, zero_mul]

/-- **The scalar part of the `1`-form operator annihilates the exterior** (research note rs75
(2.4)): for every matrix `R` on the fields of `S`, however nonlocal (in
`multiscaleOneFormOperator`, the Landau projection `multiscaleLandauProjection`), and every
background, `D R Dᴴ z = 0` when `z` vanishes on the links with an end point in `S`. -/
theorem torusDiffMatrix_submatrix_mul_mul_conjTranspose_mulVec_eq_zero
    (S : Finset (ι → ZMod n)) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)
    {z : ((ι → ZMod n) × ι) × κ → ℂ}
    (hz : ∀ b : ((ι → ZMod n) × ι) × κ, (b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S) → z b = 0) :
    ((torusDiffMatrix U).submatrix id Subtype.val * R *
      ((torusDiffMatrix U).submatrix id Subtype.val)ᴴ) *ᵥ z = 0 := by
  rw [← mulVec_mulVec, conjTranspose_torusDiffMatrix_submatrix_mulVec_eq_zero S U hz, mulVec_zero]

omit [NeZero n] in
/-- **A row of the covariant curl reads only the links of its plaquette**: if no corner of the
oriented plaquette of the row `r` lies in `S`, the row vanishes on the `1`-form coordinates of
`S` (the links with an end point in `S`). -/
theorem covariantCurlMatrix_apply_eq_zero_of_forall_notMem (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {r : ((ι → ZMod n) × (ι × ι)) × κ}
    (hr : r.1.1 ∉ S ∧ r.1.1 + Pi.single r.1.2.1 1 ∉ S ∧ r.1.1 + Pi.single r.1.2.2 1 ∉ S ∧
      r.1.1 + Pi.single r.1.2.1 1 + Pi.single r.1.2.2 1 ∉ S) (b : BondOn S κ) :
    covariantCurlMatrix (Pi.single · 1) U r b.1 = 0 := by
  obtain ⟨⟨x, μ, ν⟩, i⟩ := r
  obtain ⟨⟨⟨y, β⟩, j⟩, hb⟩ := b
  obtain ⟨h0, h1, h2, h3⟩ := hr
  dsimp only at h0 h1 h2 h3 hb ⊢
  have hstep (α : ι) (hα : y ≠ x + Pi.single α 1) (hx : y ≠ x) :
      covariantStep (Pi.single · 1) U α (x, i) (y, j) = 0 := by
    have hne : ((x, i) : (ι → ZMod n) × κ) ≠ (y, j) := fun h ↦ hx (congrArg Prod.fst h).symm
    simp [covariantStep, transportShift, hα, one_apply_ne hne]
  have t1 : β = ν → covariantStep (Pi.single · 1) U μ (x, i) (y, j) = 0 := by
    rintro rfl
    refine hstep μ ?_ ?_ <;> rintro rfl
    · rcases hb with hb | hb
      exacts [h1 hb, h3 hb]
    · rcases hb with hb | hb
      exacts [h0 hb, h2 hb]
  have t2 : β = μ → covariantStep (Pi.single · 1) U ν (x, i) (y, j) = 0 := by
    rintro rfl
    refine hstep ν ?_ ?_ <;> rintro rfl
    · rcases hb with hb | hb
      · exact h2 hb
      · exact h3 (by rwa [add_right_comm] at hb)
    · rcases hb with hb | hb
      exacts [h0 hb, h1 hb]
  simp only [covariantCurlMatrix, of_apply]
  rw [ite_eq_right_iff.2 t1, ite_eq_right_iff.2 t2, sub_zero]

open scoped ComplexOrder in
/-- **The contained/boundary split of the curl part** (research note rs77 (5.1)): on the
`1`-form coordinates of `S` (`BondOn S κ`, zero extension `e`), at every background,
`e* Cᴴ C e = e* C_inᴴ C_in e + e* C_bdᴴ C_bd e`, `C_in` the rows of the covariant curl on the
oriented plaquettes with all four corners in `S` and `C_bd` those on the plaquettes meeting `S`
but not contained in it (the rows of the plaquettes disjoint from `S` vanish on `BondOn S κ`,
`covariantCurlMatrix_apply_eq_zero_of_forall_notMem`), and the boundary correction
`T_∂ = e* C_bdᴴ C_bd e` is positive semidefinite. -/
theorem conjTranspose_mul_covariantCurlMatrix_submatrix_eq_add (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) :
    ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U).submatrix
        (Subtype.val : BondOn S κ → _)
          (Subtype.val : BondOn S κ → _) =
      (((covariantCurlMatrix (Pi.single · 1) U).submatrix
          (Subtype.val : {r : ((ι → ZMod n) × (ι × ι)) × κ //
            r.1.1 ∈ S ∧ r.1.1 + Pi.single r.1.2.1 1 ∈ S ∧ r.1.1 + Pi.single r.1.2.2 1 ∈ S ∧
              r.1.1 + Pi.single r.1.2.1 1 + Pi.single r.1.2.2 1 ∈ S} → _) id)ᴴ *
        (covariantCurlMatrix (Pi.single · 1) U).submatrix Subtype.val id).submatrix
          (Subtype.val : BondOn S κ → _)
          (Subtype.val : BondOn S κ → _) +
      (((covariantCurlMatrix (Pi.single · 1) U).submatrix
          (Subtype.val : {r : ((ι → ZMod n) × (ι × ι)) × κ //
            (r.1.1 ∈ S ∨ r.1.1 + Pi.single r.1.2.1 1 ∈ S ∨ r.1.1 + Pi.single r.1.2.2 1 ∈ S ∨
              r.1.1 + Pi.single r.1.2.1 1 + Pi.single r.1.2.2 1 ∈ S) ∧
              ¬(r.1.1 ∈ S ∧ r.1.1 + Pi.single r.1.2.1 1 ∈ S ∧ r.1.1 + Pi.single r.1.2.2 1 ∈ S ∧
                r.1.1 + Pi.single r.1.2.1 1 + Pi.single r.1.2.2 1 ∈ S)} → _) id)ᴴ *
        (covariantCurlMatrix (Pi.single · 1) U).submatrix Subtype.val id).submatrix
          (Subtype.val : BondOn S κ → _)
          (Subtype.val : BondOn S κ → _) ∧
      ((((covariantCurlMatrix (Pi.single · 1) U).submatrix
          (Subtype.val : {r : ((ι → ZMod n) × (ι × ι)) × κ //
            (r.1.1 ∈ S ∨ r.1.1 + Pi.single r.1.2.1 1 ∈ S ∨ r.1.1 + Pi.single r.1.2.2 1 ∈ S ∨
              r.1.1 + Pi.single r.1.2.1 1 + Pi.single r.1.2.2 1 ∈ S) ∧
              ¬(r.1.1 ∈ S ∧ r.1.1 + Pi.single r.1.2.1 1 ∈ S ∧ r.1.1 + Pi.single r.1.2.2 1 ∈ S ∧
                r.1.1 + Pi.single r.1.2.1 1 + Pi.single r.1.2.2 1 ∈ S)} → _) id)ᴴ *
        (covariantCurlMatrix (Pi.single · 1) U).submatrix Subtype.val id).submatrix
          (Subtype.val : BondOn S κ → _)
          (Subtype.val : BondOn S κ → _)).PosSemidef := by
  refine ⟨?_, (posSemidef_conjTranspose_mul_self _).submatrix _⟩
  ext b b'
  simp only [submatrix_apply, Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, id]
  set C := covariantCurlMatrix (Pi.single · 1 : ι → ι → ZMod n) U
  rw [← Finset.sum_subtype (univ.filter fun r : ((ι → ZMod n) × (ι × ι)) × κ ↦
      r.1.1 ∈ S ∧ r.1.1 + Pi.single r.1.2.1 1 ∈ S ∧ r.1.1 + Pi.single r.1.2.2 1 ∈ S ∧
        r.1.1 + Pi.single r.1.2.1 1 + Pi.single r.1.2.2 1 ∈ S) (by simp)
      (fun r ↦ star (C r b.1) * C r b'.1),
    ← Finset.sum_subtype (univ.filter fun r : ((ι → ZMod n) × (ι × ι)) × κ ↦
      (r.1.1 ∈ S ∨ r.1.1 + Pi.single r.1.2.1 1 ∈ S ∨ r.1.1 + Pi.single r.1.2.2 1 ∈ S ∨
        r.1.1 + Pi.single r.1.2.1 1 + Pi.single r.1.2.2 1 ∈ S) ∧
        ¬(r.1.1 ∈ S ∧ r.1.1 + Pi.single r.1.2.1 1 ∈ S ∧ r.1.1 + Pi.single r.1.2.2 1 ∈ S ∧
          r.1.1 + Pi.single r.1.2.1 1 + Pi.single r.1.2.2 1 ∈ S)) (by simp)
      (fun r ↦ star (C r b.1) * C r b'.1),
    ← Finset.sum_filter_add_sum_filter_not univ (fun r : ((ι → ZMod n) × (ι × ι)) × κ ↦
      r.1.1 ∈ S ∧ r.1.1 + Pi.single r.1.2.1 1 ∈ S ∧ r.1.1 + Pi.single r.1.2.2 1 ∈ S ∧
        r.1.1 + Pi.single r.1.2.1 1 + Pi.single r.1.2.2 1 ∈ S)]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun r : ((ι → ZMod n) × (ι × ι)) × κ ↦
      r.1.1 ∈ S ∨ r.1.1 + Pi.single r.1.2.1 1 ∈ S ∨ r.1.1 + Pi.single r.1.2.2 1 ∈ S ∨
        r.1.1 + Pi.single r.1.2.1 1 + Pi.single r.1.2.2 1 ∈ S), Finset.filter_filter,
    Finset.filter_filter]
  refine (congrArg₂ (· + ·) (Finset.sum_congr (Finset.filter_congr fun r _ ↦ and_comm)
    fun _ _ ↦ rfl) (Finset.sum_eq_zero fun r hr ↦ ?_)).trans (add_zero _)
  obtain ⟨-, hm⟩ := Finset.mem_filter.1 hr
  simp only [not_or] at hm
  rw [show C r b.1 = 0 from covariantCurlMatrix_apply_eq_zero_of_forall_notMem S U hm.2 b,
    star_zero, zero_mul]

/-! ### The boundary correction on the variations with zero fine data (rs77 (5.3)) -/

omit [Fintype ι] [NeZero n] in
/-- **Two corners of a square are at graph distance at most `2`** on the torus. -/
theorem dist_le_two_of_square_corners [Finite ι] (x : ι → ZMod n) (μ ν : ι)
    {q q' : ι → ZMod n}
    (hq : q = x ∨ q = x + Pi.single μ 1 ∨ q = x + Pi.single ν 1 ∨
      q = x + Pi.single μ 1 + Pi.single ν 1)
    (hq' : q' = x ∨ q' = x + Pi.single μ 1 ∨ q' = x + Pi.single ν 1 ∨
      q' = x + Pi.single μ 1 + Pi.single ν 1) :
    (SimpleGraph.addCayley (Set.range fun α : ι ↦ (Pi.single α 1 : ι → ZMod n))).dist q q' ≤
      2 := by
  set G := SimpleGraph.addCayley (Set.range fun α : ι ↦ (Pi.single α 1 : ι → ZMod n))
  have hc : G.Connected := torus_connected
  have d1 (y : ι → ZMod n) (α : ι) : G.dist y (y + Pi.single α 1) ≤ 1 :=
    dist_add_single_le_one y α
  have d1' (y : ι → ZMod n) (α : ι) : G.dist (y + Pi.single α 1) y ≤ 1 := by
    rw [SimpleGraph.dist_comm]
    exact d1 y α
  have t (u v w : ι → ZMod n) (h₁ : G.dist u v ≤ 1) (h₂ : G.dist v w ≤ 1) : G.dist u w ≤ 2 :=
    (hc.dist_triangle (v := v)).trans (by omega)
  have d0 (y : ι → ZMod n) : G.dist y y ≤ 2 := (le_of_eq G.dist_self).trans (Nat.zero_le _)
  have e : x + Pi.single μ 1 + Pi.single ν 1 = x + Pi.single ν 1 + Pi.single μ 1 :=
    add_right_comm _ _ _
  rcases hq with h | h | h | h <;> rcases hq' with h' | h' | h' | h' <;> rw [h, h']
  · exact d0 _
  · exact (d1 x μ).trans one_le_two
  · exact (d1 x ν).trans one_le_two
  · exact t x _ _ (d1 x μ) (d1 _ ν)
  · exact (d1' x μ).trans one_le_two
  · exact d0 _
  · exact t _ x _ (d1' x μ) (d1 x ν)
  · exact (d1 _ ν).trans one_le_two
  · exact (d1' x ν).trans one_le_two
  · exact t _ x _ (d1' x ν) (d1 x μ)
  · exact d0 _
  · rw [e]
    exact (d1 _ μ).trans one_le_two
  · exact t _ (x + Pi.single μ 1) _ (d1' _ ν) (d1' x μ)
  · exact (d1' _ ν).trans one_le_two
  · rw [e]
    exact (d1' _ μ).trans one_le_two
  · exact d0 _

omit [NeZero n] in
/-- **A row of the curl reads only the links of its plaquette**: if the entry of the covariant
curl at the row of the oriented plaquette `(x, μ, ν)` and the link `(y, β)` is nonzero, both end
points `y` and `y + e_β` are corners `x`, `x + e_μ`, `x + e_ν`, `x + e_μ + e_ν` of it. -/
theorem corners_of_covariantCurlMatrix_apply_ne_zero
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {r : ((ι → ZMod n) × (ι × ι)) × κ} {b : ((ι → ZMod n) × ι) × κ}
    (h : covariantCurlMatrix (Pi.single · 1) U r b ≠ 0) :
    (b.1.1 = r.1.1 ∨ b.1.1 = r.1.1 + Pi.single r.1.2.1 1 ∨ b.1.1 = r.1.1 + Pi.single r.1.2.2 1 ∨
      b.1.1 = r.1.1 + Pi.single r.1.2.1 1 + Pi.single r.1.2.2 1) ∧
    (b.1.1 + Pi.single b.1.2 1 = r.1.1 ∨ b.1.1 + Pi.single b.1.2 1 = r.1.1 + Pi.single r.1.2.1 1 ∨
      b.1.1 + Pi.single b.1.2 1 = r.1.1 + Pi.single r.1.2.2 1 ∨
      b.1.1 + Pi.single b.1.2 1 = r.1.1 + Pi.single r.1.2.1 1 + Pi.single r.1.2.2 1) := by
  obtain ⟨⟨x, μ, ν⟩, i⟩ := r
  obtain ⟨⟨y, β⟩, j⟩ := b
  dsimp only at h ⊢
  have hstep (α : ι) (hs : covariantStep (Pi.single · 1) U α (x, i) (y, j) ≠ 0) :
      y = x + Pi.single α 1 ∨ y = x := by
    by_contra hc
    obtain ⟨hα, hx⟩ := not_or.1 hc
    have hne : ((x, i) : (ι → ZMod n) × κ) ≠ (y, j) := fun h ↦ hx (congrArg Prod.fst h).symm
    exact hs (by simp [covariantStep, transportShift, hα, one_apply_ne hne])
  have hcase : (β = ν ∧ covariantStep (Pi.single · 1) U μ (x, i) (y, j) ≠ 0) ∨
      (β = μ ∧ covariantStep (Pi.single · 1) U ν (x, i) (y, j) ≠ 0) := by
    by_contra hc
    simp only [not_or, not_and, not_not] at hc
    simp only [covariantCurlMatrix, of_apply] at h
    exact h (by rw [ite_eq_right_iff.2 hc.1, ite_eq_right_iff.2 hc.2, sub_zero])
  rcases hcase with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
  · rcases hstep μ hs with rfl | rfl
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl))⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  · rcases hstep ν hs with rfl | rfl
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr (add_right_comm _ _ _)))⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩

/-- **The boundary rows vanish on the variations with zero fine data** (research note rs77
(5.3)): if every site within graph distance `2` of a site outside `S` has layer `0` (the
separation of the domains, `IsDomainSequence.layer_eq_zero_of_dist_le`), then a `1`-form `h` on
`S` vanishing on the bonds of level `0` (the retained fine links, `IsLevelBond S L k Ω 0`) has
zero covariant curl `(C e h)(r) = 0` on every oriented plaquette `r` with a corner outside `S`. -/
theorem sum_covariantCurlMatrix_mul_eq_zero_of_isLevelBond_zero (S : Finset (ι → ZMod n))
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hfine : ∀ x ∉ S, ∀ y, (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))).dist x y ≤ 2 → layer k Ω y = 0)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {h : BondOn S κ → ℂ}
    (hh : ∀ b : BondOn S κ, IsLevelBond S L k Ω 0 b.1.1.1 b.1.1.2 → h b = 0)
    {r : ((ι → ZMod n) × (ι × ι)) × κ}
    (hr : ¬(r.1.1 ∈ S ∧ r.1.1 + Pi.single r.1.2.1 1 ∈ S ∧ r.1.1 + Pi.single r.1.2.2 1 ∈ S ∧
      r.1.1 + Pi.single r.1.2.1 1 + Pi.single r.1.2.2 1 ∈ S)) :
    ∑ b : BondOn S κ, covariantCurlMatrix (Pi.single · 1) U r b.1 * h b = 0 := by
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hC : covariantCurlMatrix (Pi.single · 1) U r b.1 = 0
  · rw [hC, zero_mul]
  rw [hh b ?_, mul_zero]
  obtain ⟨h1, h2⟩ := corners_of_covariantCurlMatrix_apply_ne_zero U hC
  obtain ⟨c, hc, hcS⟩ : ∃ c, (c = r.1.1 ∨ c = r.1.1 + Pi.single r.1.2.1 1 ∨
      c = r.1.1 + Pi.single r.1.2.2 1 ∨ c = r.1.1 + Pi.single r.1.2.1 1 + Pi.single r.1.2.2 1) ∧
      c ∉ S := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    exact hr ⟨hcon _ (Or.inl rfl), hcon _ (Or.inr (Or.inl rfl)),
      hcon _ (Or.inr (Or.inr (Or.inl rfl))), hcon _ (Or.inr (Or.inr (Or.inr rfl)))⟩
  have l1 := hfine c hcS _ (dist_le_two_of_square_corners _ _ _ hc h1)
  have l2 := hfine c hcS _ (dist_le_two_of_square_corners _ _ _ hc h2)
  have hbc (x : ι → ZMod n) : blockCorner L 0 x = x := by
    funext μ
    simp [blockCorner]
  unfold IsLevelBond
  refine ⟨hbc _, fun x hx ↦ ?_, fun x hx ↦ ?_, Or.inl l1, ?_⟩
  · rw [hbc] at hx
    subst hx
    exact l1.le
  · rw [hbc, pow_zero, one_smul] at hx
    subst hx
    exact l2.le
  · rw [pow_zero, one_smul]
    exact b.2

/-- **The boundary correction annihilates the variations with zero fine data** (research note
rs77 (5.3)): under the hypotheses of `sum_covariantCurlMatrix_mul_eq_zero_of_isLevelBond_zero`,
`T_∂ h = 0` for the boundary correction `T_∂ = e* C_bdᴴ C_bd e` of
`conjTranspose_mul_covariantCurlMatrix_submatrix_eq_add`. -/
theorem boundaryCurl_mulVec_eq_zero_of_isLevelBond_zero (S : Finset (ι → ZMod n))
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hfine : ∀ x ∉ S, ∀ y, (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))).dist x y ≤ 2 → layer k Ω y = 0)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {h : BondOn S κ → ℂ}
    (hh : ∀ b : BondOn S κ, IsLevelBond S L k Ω 0 b.1.1.1 b.1.1.2 → h b = 0) :
    ((((covariantCurlMatrix (Pi.single · 1) U).submatrix
          (Subtype.val : {r : ((ι → ZMod n) × (ι × ι)) × κ //
            (r.1.1 ∈ S ∨ r.1.1 + Pi.single r.1.2.1 1 ∈ S ∨ r.1.1 + Pi.single r.1.2.2 1 ∈ S ∨
              r.1.1 + Pi.single r.1.2.1 1 + Pi.single r.1.2.2 1 ∈ S) ∧
              ¬(r.1.1 ∈ S ∧ r.1.1 + Pi.single r.1.2.1 1 ∈ S ∧ r.1.1 + Pi.single r.1.2.2 1 ∈ S ∧
                r.1.1 + Pi.single r.1.2.1 1 + Pi.single r.1.2.2 1 ∈ S)} → _) id)ᴴ *
        (covariantCurlMatrix (Pi.single · 1) U).submatrix Subtype.val id).submatrix
          (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _)) *ᵥ h = 0 := by
  funext b
  simp only [mulVec, dotProduct, submatrix_apply, Matrix.mul_apply, conjTranspose_apply, id,
    Finset.sum_mul, Pi.zero_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [sum_covariantCurlMatrix_mul_eq_zero_of_isLevelBond_zero S hfine U hh r.2.2, mul_zero]

/-- **The full and the contained curl operators agree on variations with zero fine data**
(research note rs77 (5.3)): under the hypotheses of
`sum_covariantCurlMatrix_mul_eq_zero_of_isLevelBond_zero` on `h`, for every `v`,
`⟨h, K_full v⟩ = ⟨h, K_in v⟩`, `K_full = multiscaleOneFormOperator` and `K_in` the same
operator with only the curl rows `C_in` of the oriented plaquettes contained in `S`. The identity
is for constrained variations only; the unrestricted gradients differ by `½ T_∂ v`. -/
theorem star_dotProduct_multiscaleOneFormOperator_mulVec_eq_of_isLevelBond_zero
    (S : Finset (ι → ZMod n)) {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hfine : ∀ x ∉ S, ∀ y, (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))).dist x y ≤ 2 → layer k Ω y = 0)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) (a : ℝ)
    {h : BondOn S κ → ℂ}
    (hh : ∀ b : BondOn S κ, IsLevelBond S L k Ω 0 b.1.1.1 b.1.1.2 → h b = 0)
    (v : BondOn S κ → ℂ) :
    star h ⬝ᵥ (multiscaleOneFormOperator S L k Ω U Q' Q a *ᵥ v) =
      star h ⬝ᵥ (((((1 / 2 : ℝ) : ℂ) • (((covariantCurlMatrix (Pi.single · 1) U).submatrix
          (Subtype.val : {r : ((ι → ZMod n) × (ι × ι)) × κ //
            r.1.1 ∈ S ∧ r.1.1 + Pi.single r.1.2.1 1 ∈ S ∧ r.1.1 + Pi.single r.1.2.2 1 ∈ S ∧
              r.1.1 + Pi.single r.1.2.1 1 + Pi.single r.1.2.2 1 ∈ S} → _) id)ᴴ *
          (covariantCurlMatrix (Pi.single · 1) U).submatrix Subtype.val id) +
        (torusDiffMatrix U).submatrix id Subtype.val * multiscaleLandauProjection S L k Ω U Q' a *
          ((torusDiffMatrix U).submatrix id Subtype.val)ᴴ +
        Qᴴ * diagonal (fun b : LevelBond S L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
        Subtype.val Subtype.val) *ᵥ v) := by
  have key (K T : Matrix (BondOn S κ) (BondOn S κ) ℂ) (c : ℂ) (hT : T.IsHermitian)
      (h0 : T *ᵥ h = 0) : star h ⬝ᵥ ((K + c • T) *ᵥ v) = star h ⬝ᵥ (K *ᵥ v) := by
    have hT0 : star h ⬝ᵥ (T *ᵥ v) = 0 := by
      rw [dotProduct_mulVec, ← hT.eq, ← star_mulVec, h0, star_zero, zero_dotProduct]
    rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, hT0, smul_zero, add_zero]
  obtain ⟨hsplit, hpsd⟩ := conjTranspose_mul_covariantCurlMatrix_submatrix_eq_add (κ := κ) S U
  refine Eq.trans ?_ (key _ _ ((1 / 2 : ℝ) : ℂ) hpsd.1
    (boundaryCurl_mulVec_eq_zero_of_isLevelBond_zero S hfine U hh))
  refine congrArg (fun K ↦ star h ⬝ᵥ (K *ᵥ v)) ?_
  unfold multiscaleOneFormOperator
  simp only [submatrix_add, submatrix_smul, Pi.add_apply, Pi.smul_apply]
  rw [hsplit, smul_add]
  abel

/-- **The separation of a domain sequence makes the sites near `Ω₀ᶜ` fine** (CMP 99 (1985) 75,
(1.4) at `j = 0`): a site within graph distance `ϱ` of a site outside `Ω 0` lies in no `Ω j`,
`1 ≤ j ≤ k`, so its layer is `0`. With `2 ≤ ϱ` this is the hypothesis `hfine` of
`star_dotProduct_multiscaleOneFormOperator_mulVec_eq_of_isLevelBond_zero` for `S = Ω 0`. -/
theorem _root_.LatticeGauge.IsDomainSequence.layer_eq_zero_of_dist_le {ι : Type*} [Fintype ι]
    [LinearOrder ι] {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))} (hΩ : IsDomainSequence L N k M ϱ Ω)
    {x : ι → ZMod (towerSize L N k)} (hx : x ∉ Ω 0) {y : ι → ZMod (towerSize L N k)}
    (hy : ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y : ℝ) ≤ ϱ) :
    layer k Ω y = 0 := by
  unfold layer
  refine Nat.findGreatest_eq_zero_iff.2 fun j hj hjk hy1 ↦ ?_
  have h1 := hΩ.separated 0 (lt_of_lt_of_le hj hjk) x hx y (hΩ.antitone_le hj hjk hy1)
  rw [pow_zero, mul_one] at h1
  linarith

open scoped ComplexOrder

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **The operator of the `1`-forms is positive semidefinite** for `a ≥ 0`, at every field `U`,
every averaging `Q'` and every matrix of line sums `Q`. -/
theorem posSemidef_multiscaleOneFormOperator (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) {a : ℝ} (ha : 0 ≤ a) :
    (multiscaleOneFormOperator S L k Ω U Q' Q a).PosSemidef := by
  have hP := isStarProjection_multiscaleLandauProjection' S U Q' a (L := L) (k := k) (Ω := Ω)
  have hR : multiscaleLandauProjection S L k Ω U Q' a =
      (multiscaleLandauProjection S L k Ω U Q' a)ᴴ * multiscaleLandauProjection S L k Ω U Q' a := by
    rw [show (multiscaleLandauProjection S L k Ω U Q' a)ᴴ =
      multiscaleLandauProjection S L k Ω U Q' a from hP.isSelfAdjoint, hP.isIdempotentElem.eq]
  refine PosSemidef.submatrix ?_ _
  refine (((posSemidef_conjTranspose_mul_self _).smul
    (Complex.zero_le_real.2 (by norm_num))).add ?_).add
    ((posSemidef_diagonal_iff.2 fun r ↦ Complex.zero_le_real.2
      (by unfold levelBondWeight; exact div_nonneg ha (by positivity))).conjTranspose_mul_mul_same
        Q)
  rw [hR]
  have := (posSemidef_conjTranspose_mul_self
    (multiscaleLandauProjection S L k Ω U Q' a * ((torusDiffMatrix U).submatrix id Subtype.val)ᴴ))
  simpa [conjTranspose_mul, Matrix.mul_assoc] using this

/-- **The energy of the operator of the `1`-forms of the torus is at most its three parts**:
`Re ⟨v, T v⟩ ≤ ½ ‖C v‖² + ‖Dᴴ v‖² + ∑ W ‖Q v‖²`, at every field, every averaging and every
matrix of line sums (the Landau part `‖R Dᴴ v‖² ≤ ‖Dᴴ v‖²`). -/
theorem re_star_dotProduct_multiscaleOneFormOperator_univ_le
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond univ L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) (a : ℝ)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    RCLike.re (star (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ v i.1) ⬝ᵥ
        (multiscaleOneFormOperator univ L k Ω U Q' Q a *ᵥ fun i ↦ v i.1)) ≤
      1 / 2 * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ v) p‖ ^ 2 +
        ∑ x, ‖((torusDiffMatrix U)ᴴ *ᵥ v) x‖ ^ 2 +
        ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a * ‖(Q *ᵥ v) r‖ ^ 2 := by
  have hP := isStarProjection_multiscaleLandauProjection' univ U Q' a (L := L) (k := k) (Ω := Ω)
  rw [multiscaleOneFormOperator, star_dotProduct_submatrix_mulVec Subtype.val_injective,
    extend_val_bondOn_univ]
  refine (le_of_eq (re_star_dotProduct_half_gaugeFixed_mulVec
    ((torusDiffMatrix U).submatrix id Subtype.val) (covariantCurlMatrix (Pi.single · 1) U) Q
    (fun r : LevelBond univ L k Ω × κ ↦ levelBondWeight (Fintype.card ι) L r.1.1.1.1 a)
    hP.isSelfAdjoint hP.isIdempotentElem.eq v)).trans ?_
  have hR := Matrix.sum_norm_sq_mulVec_le_of_isStarProjection hP
    (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ v)
  have he : ∑ x : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))},
      ‖((((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ v) x)‖ ^ 2 =
        ∑ x, ‖((torusDiffMatrix U)ᴴ *ᵥ v) x‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.subtypeUnivEquiv
      (p := fun x : (ι → ZMod n) × κ ↦ x.1 ∈ (univ : Finset (ι → ZMod n))) fun x ↦ mem_univ x.1)
      _ _ fun x ↦ rfl
  linarith

end Operator

/-! ### The Landau projection depends only on the kernel of the averaging -/

section Landau

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **The Landau projection depends only on the kernel of the averaging**: on a union of cells,
two averagings `Q₁`, `Q₂` reading each cell only on its sites, with `G'` and `Q' G'² Q'*`
invertible and the same kernel, give the same `R`, at any couplings `a₁`, `a₂` (both are the star
projection onto `Δ_U N(Q')`, CMP 99 (3.21)). -/
theorem multiscaleLandauProjection_eq_of_ker (hgeom : IsMultiscaleGeometry L k Ω)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q₁ Q₂ : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a₁ a₂ : ℝ}
    (hsupp₁ : ∀ b y, Q₁ b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hsupp₂ : ∀ b y, Q₂ b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S)
    (hB₁ : IsUnit (multiscaleOperatorOn S L k Ω U Q₁ a₁))
    (hK₁ : IsUnit (cornerGreenSq S L k Ω U Q₁ a₁))
    (hB₂ : IsUnit (multiscaleOperatorOn S L k Ω U Q₂ a₂))
    (hK₂ : IsUnit (cornerGreenSq S L k Ω U Q₂ a₂))
    (hker : ∀ l, averageOn S L k Ω Q₁ *ᵥ l = 0 ↔ averageOn S L k Ω Q₂ *ᵥ l = 0) :
    multiscaleLandauProjection S L k Ω U Q₁ a₁ = multiscaleLandauProjection S L k Ω U Q₂ a₂ := by
  have hP₁ := isStarProjection_multiscaleLandauProjection S hK₁
  have hP₂ := isStarProjection_multiscaleLandauProjection S hK₂
  have hfix : ∀ f, multiscaleLandauProjection S L k Ω U Q₁ a₁ *ᵥ f = f ↔
      multiscaleLandauProjection S L k Ω U Q₂ a₂ *ᵥ f = f := fun f ↦ by
    rw [multiscaleLandauProjection_mulVec_eq_self_iff hgeom hsupp₁ S hS hB₁ hK₁,
      multiscaleLandauProjection_mulVec_eq_self_iff hgeom hsupp₂ S hS hB₂ hK₂]
    exact exists_congr fun l ↦ and_congr_left' (hker l)
  have hmul : ∀ P P' : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S}
      {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ, IsStarProjection P →
      (∀ f, P *ᵥ f = f → P' *ᵥ f = f) → P' * P = P := by
    intro P P' hP h
    refine ext_iff_mulVec.2 fun v ↦ ?_
    rw [← mulVec_mulVec]
    exact h _ (by rw [mulVec_mulVec, hP.isIdempotentElem.eq])
  exact eq_of_isStarProjection_of_mul_eq hP₁ hP₂ (hmul _ _ hP₁ fun f h ↦ (hfix f).1 h)
    (hmul _ _ hP₂ fun f h ↦ (hfix f).2 h)

/-- **The `1`-form operator depends only on the kernel of the averaging**: it reads the averaging
`Q'` of the cells only through the Landau projection (`multiscaleLandauProjection_eq_of_ker`), so
two averagings with the same kernel give the same `T` (rs17's constants for every admissible `Q'`
are those of the cell sums). -/
theorem multiscaleOneFormOperator_eq_of_ker (hgeom : IsMultiscaleGeometry L k Ω)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q₁ Q₂ : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hsupp₁ : ∀ b y, Q₁ b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hsupp₂ : ∀ b y, Q₂ b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S)
    (hB₁ : IsUnit (multiscaleOperatorOn S L k Ω U Q₁ a))
    (hK₁ : IsUnit (cornerGreenSq S L k Ω U Q₁ a))
    (hB₂ : IsUnit (multiscaleOperatorOn S L k Ω U Q₂ a))
    (hK₂ : IsUnit (cornerGreenSq S L k Ω U Q₂ a))
    (hker : ∀ l, averageOn S L k Ω Q₁ *ᵥ l = 0 ↔ averageOn S L k Ω Q₂ *ᵥ l = 0)
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) :
    multiscaleOneFormOperator S L k Ω U Q₁ Q a = multiscaleOneFormOperator S L k Ω U Q₂ Q a := by
  rw [multiscaleOneFormOperator, multiscaleOneFormOperator,
    multiscaleLandauProjection_eq_of_ker hgeom hsupp₁ hsupp₂ S hS hB₁ hK₁ hB₂ hK₂ hker]

end Landau

/-! ### The average of gauge transformations at the trivial gauge field -/

section Average

variable [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
/-- **At `U = 1` the average of gauge transformations is the cell sum**: for every choice of
contours its kernel is `1` (`contourFrame_one`), so its matrix is the axial cell sum of the
trivial field. -/
theorem cellKernelMatrix_gaugeAverageKernel_one {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) (o' : List ι) (k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) :
    cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (𝔼 →L[ℂ] 𝔼))) =
      layerCellSumMatrix o' L k Ω
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (𝔼 →L[ℂ] 𝔼)) := by
  ext r y
  simp [cellKernelMatrix, layerCellSumMatrix, gaugeAverageKernel, contourFrame_one hF,
    layerTransport_one]

end Average

/-! ### The Hilbert bounds of the Green operator at the trivial gauge field -/

section Flat

variable [LinearOrder ι] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {o : List ι} {a : ℝ}

/-- The flat curl. -/
local notation "𝒞" => covariantCurlMatrix (Pi.single · 1)
  (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))

/-- The flat differences read on the gauge functions of the torus. -/
local notation "𝒳" => Matrix.submatrix (torusDiffMatrix
  (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))) id
    (Subtype.val : {x : (ι → ZMod n) × κ // Prod.fst x ∈ (univ : Finset (ι → ZMod n))} →
      (ι → ZMod n) × κ)

/-- The flat Landau projection of the axial cell sum. -/
local notation "ℛ₀" => multiscaleLandauProjection univ L k Ω
  (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (layerCellSumMatrix o L k Ω 1) 1

/-- The flat line sums on the bonds of the levels. -/
local notation "𝒬" => levelLineSumMatrix univ o L k Ω
  (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))

/-- **The flat gauge-fixed operator with half the curl is bounded below** by `(2 (K + 1) ℓ²)⁻¹` and
by `½ ‖C ·‖²`, if the gauge-fixed form is coercive with constant `K`. -/
theorem sum_mul_norm_sq_le_re_half_gaugeFixed_one (hgeom : IsMultiscaleGeometry L k Ω)
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) [Nonempty ι] (ha : 0 ≤ a) {K : ℝ} (hK : 0 ≤ K)
    (hcoer : ∀ A : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A b‖ ^ 2 ≤ K *
        (∑ p, ‖(𝒞 *ᵥ A) p‖ ^ 2 + ∑ x, ‖(ℛ₀ *ᵥ (𝒳ᴴ *ᵥ A)) x‖ ^ 2 +
          lineAverageEnergy univ o L k Ω 1 a A))
    (w : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ b, (2 * (K + 1) * layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖w b‖ ^ 2 ≤
        re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒳 * ℛ₀ * 𝒳ᴴ +
          𝒬ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            𝒬) *ᵥ w)) ∧
      1 / 2 * ∑ p, ‖(𝒞 *ᵥ w) p‖ ^ 2 ≤
        re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒳 * ℛ₀ * 𝒳ᴴ +
          𝒬ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            𝒬) *ᵥ w)) := by
  have hγ₀ : 0 < cellBound (Fintype.card ι) (1 / 2) 1 0 := cellBound_one_pos (ι := ι) one_pos
  have hQ₀ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
      (layerCellSumMatrix o L k Ω 1) 1 (cellBound (Fintype.card ι) (1 / 2) 1 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) zero_le_one
  have hP₀ := isStarProjection_multiscaleLandauProjection univ
    (isUnit_cornerGreenSq_layerCellSumMatrix univ
      (isUnit_multiscaleOperatorOn hgeom zero_le_one hγ₀ hQ₀ univ))
  set M := ((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒳 * ℛ₀ * 𝒳ᴴ +
    𝒬ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
      ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) * 𝒬 with hM
  have hform : re (star w ⬝ᵥ (M *ᵥ w)) = 1 / 2 * ∑ p, ‖(𝒞 *ᵥ w) p‖ ^ 2 +
      ∑ x, ‖(ℛ₀ *ᵥ (𝒳ᴴ *ᵥ w)) x‖ ^ 2 + ∑ b : LevelBond univ L k Ω × κ,
        levelBondWeight (Fintype.card ι) L b.1.1.1.1 a * ‖(𝒬 *ᵥ w) b‖ ^ 2 :=
    re_star_dotProduct_half_gaugeFixed_mulVec 𝒳 𝒞 𝒬
      (fun b ↦ levelBondWeight (Fintype.card ι) L b.1.1.1.1 a) hP₀.isSelfAdjoint
      hP₀.isIdempotentElem.eq w
  rw [hform]
  have hc := hcoer w
  rw [← sum_mul_norm_levelLineSumMatrix_mulVec_sq univ o L k Ω 1 a w] at hc
  have h1 : 0 ≤ ∑ p, ‖(𝒞 *ᵥ w) p‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ x, ‖(ℛ₀ *ᵥ (𝒳ᴴ *ᵥ w)) x‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∑ b : LevelBond univ L k Ω × κ, levelBondWeight (Fintype.card ι) L b.1.1.1.1 a *
      ‖(𝒬 *ᵥ w) b‖ ^ 2 := by
    rw [sum_mul_norm_levelLineSumMatrix_mulVec_sq]
    exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by
      split_ifs
      · exact mul_nonneg (by unfold levelBondWeight; exact div_nonneg ha (by positivity))
          (sq_nonneg _)
      · exact le_rfl
  refine ⟨?_, by linarith⟩
  have hK1 : (0 : ℝ) < 2 * (K + 1) := by positivity
  have hk : (2 * (K + 1))⁻¹ * K ≤ 1 / 2 := by
    rw [inv_mul_le_iff₀ hK1]
    linarith
  calc ∑ b, (2 * (K + 1) * layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖w b‖ ^ 2
      = (2 * (K + 1))⁻¹ * ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖w b‖ ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun b _ ↦ by rw [mul_inv]; ring
    _ ≤ (2 * (K + 1))⁻¹ * (K * (∑ p, ‖(𝒞 *ᵥ w) p‖ ^ 2 + ∑ x, ‖(ℛ₀ *ᵥ (𝒳ᴴ *ᵥ w)) x‖ ^ 2 +
          ∑ b : LevelBond univ L k Ω × κ, levelBondWeight (Fintype.card ι) L b.1.1.1.1 a *
            ‖(𝒬 *ᵥ w) b‖ ^ 2)) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ 1 / 2 * (∑ p, ‖(𝒞 *ᵥ w) p‖ ^ 2 + ∑ x, ‖(ℛ₀ *ᵥ (𝒳ᴴ *ᵥ w)) x‖ ^ 2 +
          ∑ b : LevelBond univ L k Ω × κ, levelBondWeight (Fintype.card ι) L b.1.1.1.1 a *
            ‖(𝒬 *ᵥ w) b‖ ^ 2) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hk (by positivity)
    _ ≤ _ := by linarith

/-- **The Hilbert bounds of the Green operator `G = (Δ_a↾T)⁻¹` at `U = 1` on one multiscale
geometry** (rs17 (19.5)–(19.7)): if the gauge-fixed form is coercive with constant `K`, then for
every averaging `Q'` of the cells (coupling `a > 0`) with `Q' G'² Q'*` invertible and the kernel
of the cell sums, `⟨f, G f⟩ ≤ 2 (K + 1) ∑ ℓ² ‖f‖²`, `∑ ℓ⁻² ‖G f‖² ≤ (2 (K + 1))² ∑ ℓ² ‖f‖²` and
`‖C G f‖² ≤ 4 (K + 1) ∑ ℓ² ‖f‖²`. -/
theorem inv_multiscaleOneFormOperator_bounds_one (hgeom : IsMultiscaleGeometry L k Ω)
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) [Nonempty ι] (ha : 0 < a) {K : ℝ} (hK : 0 ≤ K)
    (hcoer : ∀ A : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A b‖ ^ 2 ≤ K *
        (∑ p, ‖(𝒞 *ᵥ A) p‖ ^ 2 + ∑ x, ‖(ℛ₀ *ᵥ (𝒳ᴴ *ᵥ A)) x‖ ^ 2 +
          lineAverageEnergy univ o L k Ω 1 a A))
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) Q' a γ)
    (hKQ : IsUnit (cornerGreenSq univ L k Ω 1 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0)
    (f : BondOn univ κ → ℂ) :
    re (star f ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω 1 Q' 𝒬 a)⁻¹ *ᵥ f)) ≤
        2 * (K + 1) * ∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2 ∧
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ *
          ‖((multiscaleOneFormOperator univ L k Ω 1 Q' 𝒬 a)⁻¹ *ᵥ f) i‖ ^ 2 ≤
        (2 * (K + 1)) ^ 2 * ∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2 ∧
      ∑ p, ‖(Matrix.submatrix 𝒞 id Subtype.val *ᵥ
          ((multiscaleOneFormOperator univ L k Ω 1 Q' 𝒬 a)⁻¹ *ᵥ f)) p‖ ^ 2 ≤
        4 * (K + 1) * ∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2 := by
  have hL0 : 0 < L := hgeom.one_le
  have hγ₀ : 0 < cellBound (Fintype.card ι) (1 / 2) 1 0 := cellBound_one_pos (ι := ι) one_pos
  have hQ₀ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
      (layerCellSumMatrix o L k Ω 1) 1 (cellBound (Fintype.card ι) (1 / 2) 1 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) zero_le_one
  have hS : ∀ x ∈ (univ : Finset (ι → ZMod n)), layerCorner L k Ω x ∈ univ :=
    fun x _ ↦ mem_univ _
  have hB₀ := isUnit_multiscaleOperatorOn hgeom zero_le_one hγ₀ hQ₀ univ
  have hR := multiscaleLandauProjection_eq_of_ker hgeom hQ.supp hQ₀.supp univ hS
    (isUnit_multiscaleOperatorOn hgeom ha.le hγ hQ univ) hKQ hB₀
    (isUnit_cornerGreenSq_layerCellSumMatrix univ hB₀) hker
  have hdef : multiscaleOneFormOperator univ L k Ω 1 Q' 𝒬 a =
      ((((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒳 * ℛ₀ * 𝒳ᴴ +
        𝒬ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
          𝒬)).submatrix Subtype.val Subtype.val := by
    rw [multiscaleOneFormOperator, hR]
  have hfull := sum_mul_norm_sq_le_re_half_gaugeFixed_one hgeom ho ho' ha.le hK hcoer
  have hΓ : ∀ i : BondOn univ κ, 0 < (2 * (K + 1) * layerScale L k Ω i.1.1.1 ^ 2)⁻¹ := fun i ↦
    inv_pos.2 (mul_pos (by positivity) (pow_pos (layerScale_pos hL0 _) 2))
  have hA : ∀ v : BondOn univ κ → ℂ, ∑ i, (2 * (K + 1) * layerScale L k Ω i.1.1.1 ^ 2)⁻¹ *
      ‖v i‖ ^ 2 ≤ re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω 1 Q' 𝒬 a *ᵥ v)) :=
    fun v ↦ by
      rw [hdef]
      exact sum_mul_norm_sq_le_re_submatrix Subtype.val_injective (fun w ↦ (hfull w).1) v
  have hC : ∀ v : BondOn univ κ → ℂ, 1 / 2 * ∑ p, ‖(Matrix.submatrix 𝒞 id Subtype.val *ᵥ v) p‖ ^ 2 ≤
      re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω 1 Q' 𝒬 a *ᵥ v)) := fun v ↦ by
    rw [hdef, star_dotProduct_submatrix_mulVec Subtype.val_injective,
      submatrix_id_mulVec_eq_mulVec_extend Subtype.val_injective]
    exact (hfull _).2
  have hdual : ∑ i : BondOn univ κ, ‖f i‖ ^ 2 / (2 * (K + 1) * layerScale L k Ω i.1.1.1 ^ 2)⁻¹ =
      2 * (K + 1) * ∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [div_inv_eq_mul]; ring
  have hK1 : (0 : ℝ) < 2 * (K + 1) := by positivity
  refine ⟨hdual ▸ re_star_dotProduct_inv_mulVec_le_of_weighted hΓ hA f, ?_, ?_⟩
  · have h := sum_mul_norm_inv_mulVec_sq_le_of_weighted hΓ hA f
    rw [hdual] at h
    have e : ∑ i : BondOn univ κ, (2 * (K + 1) * layerScale L k Ω i.1.1.1 ^ 2)⁻¹ *
        ‖((multiscaleOneFormOperator univ L k Ω 1 Q' 𝒬 a)⁻¹ *ᵥ f) i‖ ^ 2 =
        (2 * (K + 1))⁻¹ * ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ *
          ‖((multiscaleOneFormOperator univ L k Ω 1 Q' 𝒬 a)⁻¹ *ᵥ f) i‖ ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by rw [mul_inv]; ring
    rw [e, inv_mul_le_iff₀ hK1] at h
    linarith
  · have h := sum_norm_mulVec_inv_mulVec_sq_le_of_weighted hΓ hA hC f
    rw [hdual] at h
    linarith

end Flat

/-! ### Uniform bounds -/

section Uniform

variable [LinearOrder ι]

variable (ι κ) in
/-- **The Hilbert bounds of the Green operator at `U = 1`, uniformly** (rs17 (19.5)–(19.7)): for
`L ≥ 1` and `a > 0` there are `K ≥ 0` and `ϱ₀` such that on every multiscale geometry with
`3 L^k < n` separated by `ϱ ≥ ϱ₀`, for every averaging `Q'` of the cells (coupling `a`) with
`Q' G'² Q'*` invertible and the kernel of the cell sums, `G = (Δ_a↾T)⁻¹` satisfies
`⟨f, G f⟩ ≤ 2 (K + 1) ∑ ℓ² ‖f‖²`, `∑ ℓ⁻² ‖G f‖² ≤ (2 (K + 1))² ∑ ℓ² ‖f‖²` and
`‖C G f‖² ≤ 4 (K + 1) ∑ ℓ² ‖f‖²`. The constant depends on `d`, the number of colours, `L` and
`a` only. -/
theorem exists_inv_multiscaleOneFormOperator_bounds_one [Nonempty ι] [Nonempty κ] {L : ℕ}
    (hL : 1 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K ϱ₀ : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) → 3 * L ^ k < n → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (n)))).dist x y : ℝ)) →
      ∀ (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (γ : ℝ), 0 < γ →
      IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) Q' a γ →
      IsUnit (cornerGreenSq univ L k Ω 1 Q' a) →
      (∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
        averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0) →
      ∀ f : BondOn univ κ → ℂ,
        re (star f ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω 1 Q'
            (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f)) ≤
            2 * (K + 1) * ∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2 ∧
          ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ *
              ‖((multiscaleOneFormOperator univ L k Ω 1 Q'
                (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) i‖ ^ 2 ≤
            (2 * (K + 1)) ^ 2 * ∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2 ∧
          ∑ p, ‖((covariantCurlMatrix (Pi.single · 1)
              (1 : LatticeLink (ι → ZMod (n)) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
                Subtype.val *ᵥ
              ((multiscaleOneFormOperator univ L k Ω 1 Q'
                (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f)) p‖ ^ 2 ≤
            4 * (K + 1) * ∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2 := by
  obtain ⟨K, ϱ₀, hK, H⟩ := exists_sum_mul_norm_sq_le_gaugeFixed_one ι κ hL ha
  exact ⟨K, ϱ₀, hK, fun n _ k Ω o hgeom ho ho' h3 ϱ hϱ hsep Q' γ hγ hQ hKQ hker f ↦
    inv_multiscaleOneFormOperator_bounds_one hgeom ho ho' ha hK
      (H n k Ω o hgeom ho ho' ϱ hϱ hsep) hγ hQ hKQ hker f⟩

variable (ι κ) in
/-- **The Hilbert bounds of the Green operator at `U = 1` for the axial cell sum** (`R` the Landau
projection of `layerCellSumMatrix` at the coupling `a`). -/
theorem exists_inv_multiscaleOneFormOperator_layerCellSumMatrix_bounds_one [Nonempty ι]
    [Nonempty κ] {L : ℕ} (hL : 1 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K ϱ₀ : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) → 3 * L ^ k < n → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (n)))).dist x y : ℝ)) →
      ∀ f : BondOn univ κ → ℂ,
        re (star f ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω 1 (layerCellSumMatrix o L k Ω 1)
            (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f)) ≤
            2 * (K + 1) * ∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2 ∧
          ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ *
              ‖((multiscaleOneFormOperator univ L k Ω 1 (layerCellSumMatrix o L k Ω 1)
                (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) i‖ ^ 2 ≤
            (2 * (K + 1)) ^ 2 * ∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2 ∧
          ∑ p, ‖((covariantCurlMatrix (Pi.single · 1)
              (1 : LatticeLink (ι → ZMod (n)) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
                Subtype.val *ᵥ
              ((multiscaleOneFormOperator univ L k Ω 1 (layerCellSumMatrix o L k Ω 1)
                (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f)) p‖ ^ 2 ≤
            4 * (K + 1) * ∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2 := by
  obtain ⟨K, ϱ₀, hK, H⟩ := exists_inv_multiscaleOneFormOperator_bounds_one ι κ hL ha
  refine ⟨K, ϱ₀, hK, fun n _ k Ω o hgeom ho ho' h3 ϱ hϱ hsep f ↦ ?_⟩
  have hγ : 0 < cellBound (Fintype.card ι) (1 / 2) a 0 := cellBound_one_pos (ι := ι) ha
  have hQ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
      (layerCellSumMatrix o L k Ω 1) a (cellBound (Fintype.card ι) (1 / 2) a 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) ha.le
  exact H n k Ω o hgeom ho ho' h3 ϱ hϱ hsep _ _ hγ hQ
    (isUnit_cornerGreenSq_layerCellSumMatrix univ
      (isUnit_multiscaleOperatorOn hgeom ha.le hγ hQ univ))
    (fun _ ↦ Iff.rfl) f

variable (ι κ) in
/-- **The Hilbert bounds of the Green operator at `U = 1` for the average of gauge
transformations** over any choice of contours (`gaugeAverageKernel`, CMP 98 (78)–(80), on the
finest torus of the tower): at `U = 1` it is the axial cell sum
(`cellKernelMatrix_gaugeAverageKernel_one`). -/
theorem exists_inv_multiscaleOneFormOperator_gaugeAverageKernel_bounds_one [Nonempty ι]
    [Nonempty κ] {L : ℕ} [NeZero L] {a : ℝ} (ha : 0 < a) :
    ∃ K ϱ₀ : ℝ, 0 ≤ K ∧ ∀ (N K' : ℕ) [NeZero N] (k : ℕ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K'))) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F → 3 * L ^ k < towerSize L N K' →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K')))).dist x y : ℝ)) →
      ∀ f : BondOn univ κ → ℂ,
        re (star f ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω 1
            (cellKernelMatrix L k Ω (gaugeAverageKernel L N K' F k Ω 1))
            (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f)) ≤
            2 * (K + 1) * ∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2 ∧
          ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ *
              ‖((multiscaleOneFormOperator univ L k Ω 1
                (cellKernelMatrix L k Ω (gaugeAverageKernel L N K' F k Ω 1))
                (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) i‖ ^ 2 ≤
            (2 * (K + 1)) ^ 2 * ∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2 ∧
          ∑ p, ‖((covariantCurlMatrix (Pi.single · 1)
              (1 : LatticeLink (ι → ZMod (towerSize L N K')) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
                Subtype.val *ᵥ
              ((multiscaleOneFormOperator univ L k Ω 1
                (cellKernelMatrix L k Ω (gaugeAverageKernel L N K' F k Ω 1))
                (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f)) p‖ ^ 2 ≤
            4 * (K + 1) * ∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2 := by
  obtain ⟨K, ϱ₀, hK, H⟩ :=
    exists_inv_multiscaleOneFormOperator_layerCellSumMatrix_bounds_one ι κ
      (Nat.one_le_iff_ne_zero.2 (NeZero.ne L)) ha
  refine ⟨K, ϱ₀, hK, fun N K' _ k Ω o hgeom ho ho' F hF h3 ϱ hϱ hsep f ↦ ?_⟩
  rw [cellKernelMatrix_gaugeAverageKernel_one hF o]
  exact H (towerSize L N K') k Ω o hgeom ho ho' h3 ϱ hϱ hsep f

end Uniform

end LatticeGauge.Multiscale
