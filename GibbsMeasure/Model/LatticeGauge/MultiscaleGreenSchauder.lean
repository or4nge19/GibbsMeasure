/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CovariantLaplacianCommutator
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreen
public import GibbsMeasure.Model.LatticeGauge.MultiscaleConstrainedGreenDecay
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeLandau
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeDefectPointwise

/-!
# The Schauder step for the second covariant differences of the scalar Green function

T. Bałaban, CMP 99 (1985), 389: on the range of the Landau projection, `v = G′ t` solves the
covariant Laplace equation `Δ_c v = t` (the averaging term vanishes on `v`), so every covariant
difference `u = ∇_ν v` solves `(Δ_c + Qᴴ W Q) u = ∇_ν t + [Δ_c, ∇_ν] v + Qᴴ W Q u`, that is
`u = G′ (∇_ν t + [Δ_c, ∇_ν] v + Qᴴ W Q u)`: the second covariant differences `∇_μ ∇_ν v` are the
covariant differences of `G′` on that source.

* `covariantStep_mulVec_inv_multiscaleOperatorW_mulVec_eq`: that identity for
  `G′ = (Dᴴ D + Qᴴ W Q)⁻¹` invertible, every unitary field, every averaging matrix `Q` and all
  weights `W`, under `Dᴴ D G′ t = t`. Exact algebra (`Dᴴ D = ∑_μ ∇_μᴴ ∇_μ`,
  `conjTranspose_covariantDiffMatrix_mul_self`).
* `conjTranspose_torusDiffMatrix_mul_self_mulVec_inv_mulVec_landau`: its premise on the
  range of the Landau projection, `Dᴴ D G′ (R s) = R s` on the whole torus, for every source `s`.
* `norm_euclideanField_covariantLaplacian_comm_le_zpow_of_plaquette`: the commutator source
  `[Δ_c, ∇_ν] w` in the weighted space `Y_{p-1}` for `w ∈ Y_{p+2}` with `∇ w ∈ X_{p+1}`, under
  the two scale conditions on the field.
* `norm_euclideanField_averagingTerm_le_zpow`: the averaging source `Qᴴ W Q u` in `Y_{q-2}` for
  `u ∈ Y_q` (the cell weights `W = a ℓ^{-(d+2)}`).
* `norm_euclideanField_torusDiffMatrix_covariantStep_inv_mulVec_le_of_cells`: the Schauder step
  for a Lipschitz source at one geometry: `t ∈ Y_p` with `∇ t ∈ X_{p-1}` and `Dᴴ D G′ t = t` has
  `∇_μ ∇_ν G′ t ∈ X_p`, from the cell bounds of `G′` and `D G′` (CMP 99 (3.42)), the two scale
  conditions on the field and the three source bounds above. No Hölder norm of `t` is read.
* `norm_euclideanField_torusDiffMatrix_projection_conjTranspose_le_of_cells`: the
  covariant differences of the adjoint gauge defect, `D (R G′ Kᴴ) : X_q → X_{q-2}`, at one
  geometry (the Lipschitz bound of the source `𝒲ᴴ a` of the Schauder step).
* `norm_torusDiffMatrix_projection_conjTranspose_diff_sub_le_of_cells`: the covariant
  differences of the contraction, `D Θ : Y_p → X_{p-1}`, `Θ = 𝒲ᴴ A - 𝒲ᴴ G 𝒲`, at one geometry.
* `norm_euclideanField_mulVec_le_of_eq_add`: `D t = D s + D T` for `t = s + T`, in norms.
* `exists_norm_torusDiffMatrix_covariantStep_inv_cellKernel_le_of_plaquette`:
  its class form for an averaging kernel within `δ` of the axial cell sum, the cell bounds
  discharged by `exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette` and `G′`
  invertible by the cell coercivity: `‖∇_μ ∇_ν G′ t‖ ≤ C (A + A₁) ℓ^p e^{-λ D}` with one
  constant `C` for every geometry, field with `ε ≤ ε₁` and rate `λ ≤ δ′ / 2`.
* `exists_norm_covariantStep_inv_cellKernel_le_flat`: its premises hold together at a flat
  instance (depth `0`, `t = 0`); premise satisfiability only.
* `IsUniformAveragingFrame.exists_norm_torusDiffMatrix_covariantStep_inv_landau_le`: the class
  form on the range of the Landau projection, at every uniformly averaging frame family: for a
  source `s ∈ Y_p` with `∇ s ∈ X_{p-1}` the field `t = R s` has
  `‖∇_μ ∇_ν G′ t‖ ≤ C (A + A₁) ℓ^p e^{-λ D}`; the premise `Dᴴ D G′ t = t` and the bounds of `t`
  are discharged by the frame (cell coercivity, the coarse inverse, `1 - R` on `Y_p`).
* `IsUniformAveragingFrame.exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le`: the
  class form of the covariant differences of the adjoint gauge defect, `D 𝒲ᴴ : X_q → X_{q-2}`, at
  every uniformly averaging frame family (the gradient form of the value class).
* `exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le_contourFrame_const_univ`: its
  premises hold together at the contour frame, the constant domains and the flat field; premise
  satisfiability only.
* `IsUniformAveragingFrame.exists_norm_torusDiffMatrix_gaugeDefect_sub_zpow_le`: the class form of
  `D Θ : Y_p → X_{p-1}` (the gradient form of the value class of `Θ`, the same constants).
* `IsUniformAveragingFrame.exists_norm_torusDiffMatrix_le_of_eq_add_gaugeDefect_sub`: the covariant
  differences of the solutions of `t = s + Θ t`, `‖D t‖_{X_{p-1}} ≤ ‖D s‖_{X_{p-1}} + ‖s‖_{Y_p}`
  at `θ ≤ 1/2`.
* `exists_norm_torusDiffMatrix_gaugeDefect_sub_zpow_le_contourFrame_const_univ`,
  `exists_norm_torusDiffMatrix_le_of_eq_add_gaugeDefect_sub_contourFrame_const_univ`: the premises
  of the two class forms above, except the bound of `G`, hold together at the contour frame, the
  constant domains and the flat field; premise satisfiability only.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

section Identity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The covariant difference of a solution of the covariant Laplace equation through the
multiscale Green function** (T. Bałaban, CMP 99 (1985), 389: the identity of the Schauder step
for the second covariant differences): for `B = Dᴴ D + Qᴴ W Q` invertible and a field `t` with
`Dᴴ D (B⁻¹ t) = t` (on the range of the Landau projection, where `Q B⁻¹ t = 0`), the covariant
difference `u = ∇_ν B⁻¹ t` is `u = B⁻¹ (∇_ν t + [Δ_c, ∇_ν] B⁻¹ t + Qᴴ W Q u)`,
`Δ_c = ∑_μ ∇_μᴴ ∇_μ`. Exact algebra, every unitary field, averaging matrix and weight. -/
theorem covariantStep_mulVec_inv_multiscaleOperatorW_mulVec_eq
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (W : (ι → ZMod n) → ℝ)
    (hB : IsUnit (multiscaleOperatorW U Q W)) (ν : ι) (t : (ι → ZMod n) × κ → ℂ)
    (ht : ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ ((multiscaleOperatorW U Q W)⁻¹ *ᵥ t) =
      t) :
    covariantStep (Pi.single · 1) U ν *ᵥ ((multiscaleOperatorW U Q W)⁻¹ *ᵥ t) =
      (multiscaleOperatorW U Q W)⁻¹ *ᵥ
        (covariantStep (Pi.single · 1) U ν *ᵥ t +
          ((∑ μ, (covariantStep (Pi.single · 1) U μ)ᴴ * covariantStep (Pi.single · 1) U μ) *
              covariantStep (Pi.single · 1) U ν -
            covariantStep (Pi.single · 1) U ν *
              ∑ μ, (covariantStep (Pi.single · 1) U μ)ᴴ * covariantStep (Pi.single · 1) U μ) *ᵥ
            ((multiscaleOperatorW U Q W)⁻¹ *ᵥ t) +
          (Qᴴ * diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) * Q) *ᵥ
            (covariantStep (Pi.single · 1) U ν *ᵥ ((multiscaleOperatorW U Q W)⁻¹ *ᵥ t))) := by
  have hΔ : (torusDiffMatrix U)ᴴ * torusDiffMatrix U =
      ∑ μ, (covariantStep (Pi.single · 1) U μ)ᴴ * covariantStep (Pi.single · 1) U μ :=
    conjTranspose_covariantDiffMatrix_mul_self _ U
  have hBe : multiscaleOperatorW U Q W =
      (∑ μ, (covariantStep (Pi.single · 1) U μ)ᴴ * covariantStep (Pi.single · 1) U μ) +
        Qᴴ * diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) * Q := by
    rw [multiscaleOperatorW, hΔ]
  have key : ∀ (Δ M S : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
      (t' : (ι → ZMod n) × κ → ℂ), IsUnit (Δ + M) → Δ *ᵥ ((Δ + M)⁻¹ *ᵥ t') = t' →
      S *ᵥ ((Δ + M)⁻¹ *ᵥ t') = (Δ + M)⁻¹ *ᵥ (S *ᵥ t' + (Δ * S - S * Δ) *ᵥ ((Δ + M)⁻¹ *ᵥ t') +
        M *ᵥ (S *ᵥ ((Δ + M)⁻¹ *ᵥ t'))) := by
    intro Δ M S t' hBΔ ht'
    have h1 : S *ᵥ t' + (Δ * S - S * Δ) *ᵥ ((Δ + M)⁻¹ *ᵥ t') + M *ᵥ (S *ᵥ ((Δ + M)⁻¹ *ᵥ t')) =
        (Δ + M) *ᵥ (S *ᵥ ((Δ + M)⁻¹ *ᵥ t')) := by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ht', add_mulVec]
      abel
    rw [h1, mulVec_mulVec _ (Δ + M)⁻¹ (Δ + M),
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hBΔ), one_mulVec]
  rw [hΔ] at ht
  rw [hBe] at hB ht ⊢
  exact key _ _ _ t hB ht

/-- **On the range of the Landau projection the multiscale Green function solves the covariant
Laplace equation**, on the whole torus (T. Bałaban, CMP 99 (1985), 389, (3.25)): for every source
`s`, the field `t = R s` (`R` the Landau projection on `univ`, read on the torus) has
`Dᴴ D G′ t = t`, `G′ = (Dᴴ D + Q′ᴴ W Q′)⁻¹`, if the operator and `Q′ G′² Q′ᴴ` are invertible and
the averaging reads each cell only on its sites (the identity
`laplacianOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection` on `univ`, read on the
torus by `inv_multiscaleOperatorOn_univ_mulVec`). -/
theorem conjTranspose_torusDiffMatrix_mul_self_mulVec_inv_mulVec_landau
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hB : IsUnit (multiscaleOperatorOn univ L k Ω U Q a))
    (hK : IsUnit (cornerGreenSq univ L k Ω U Q a))
    (s : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ) :
    ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ
        fun q ↦ (multiscaleLandauProjection univ L k Ω U Q a *ᵥ s) ⟨q, mem_univ _⟩) =
      fun q ↦ (multiscaleLandauProjection univ L k Ω U Q a *ᵥ s) ⟨q, mem_univ _⟩ := by
  classical
  have hΔ := laplacianOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection hgeom hsupp
    univ (fun x _ ↦ mem_univ _) hB hK
  have h1 : laplacianOn univ U *ᵥ ((multiscaleOperatorOn univ L k Ω U Q a)⁻¹ *ᵥ
      (multiscaleLandauProjection univ L k Ω U Q a *ᵥ s)) =
      multiscaleLandauProjection univ L k Ω U Q a *ᵥ s := by
    have h := congrArg (fun M ↦ M *ᵥ s) hΔ
    simpa only [← mulVec_mulVec] using h
  have h2 : (multiscaleOperatorOn univ L k Ω U Q a)⁻¹ *ᵥ
      (multiscaleLandauProjection univ L k Ω U Q a *ᵥ s) =
      fun y ↦ ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ
        fun q ↦ (multiscaleLandauProjection univ L k Ω U Q a *ᵥ s) ⟨q, mem_univ _⟩) y.1 :=
    inv_multiscaleOperatorOn_univ_mulVec U Q a
      (fun q ↦ (multiscaleLandauProjection univ L k Ω U Q a *ᵥ s) ⟨q, mem_univ _⟩)
  have h3 : ∀ w : (ι → ZMod n) × κ → ℂ, laplacianOn univ U *ᵥ (fun y ↦ w y.1) =
      fun y ↦ (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ w) y.1 := fun w ↦ by
    let e : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ≃
        (ι → ZMod n) × κ := Equiv.subtypeUnivEquiv (fun x ↦ mem_univ x.1)
    change (((torusDiffMatrix U)ᴴ * torusDiffMatrix U).submatrix e e) *ᵥ (w ∘ e) = _
    rw [submatrix_mulVec_equiv]
    rfl
  rw [h2, h3 ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ
    fun q ↦ (multiscaleLandauProjection univ L k Ω U Q a *ᵥ s) ⟨q, mem_univ _⟩)] at h1
  funext q
  exact congrFun h1 ⟨q, mem_univ _⟩

end Identity

/-! ### The weighted bounds of the sources of the Schauder step -/

section Sources

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The commutator source in `Y_{p-1}`** (the source `[Δ_c, ∇_ν] v` of the Schauder step for
`v = G′ t`, T. Bałaban, CMP 99 (1985), 389): on the torus `(ℤ/n)^ι` with a multiscale geometry
separated at `ϱ > 1`, for a field `U` with `‖U(∂p) - 1‖ ≤ α ℓ(p)⁻²` and
`‖(D⋆ ∂U)(l)‖ ≤ α ℓ(l)⁻³`, a field `w` with `‖w(y)‖ ≤ A ℓ(y)^{p+2} e^{-λ D(y, c₀)}` and
`‖(∇_μ w)(y)‖ ≤ A' ℓ(y)^{p+1} e^{-λ D(y, c₀)}` at every site and direction has
`‖([Δ_c, ∇_ν] w)(x)‖ ≤ ((α + 2 d α² L⁴) K_{p+2} A + d α L² (K_{p+1} + K_{p+1}²) A')
ℓ(x)^{p-1} e^{-λ D(x, c₀)}`, `K_q = L^{|q|} e^{|q| θ + λ}`, `θ = log L / (ϱ - 1)`, `d = #ι`, for
every integer `p` and rate `λ ≥ 0`: `norm_euclideanField_covariantLaplacian_comm_le_of_plaquette`
with the fields read at `x + e_ν` and `x - e_μ + e_ν` moved to `x` by
`layerScale_zpow_mul_exp_le_of_add_single` (once, twice), and `ℓ⁻¹ ≤ 1` in the quadratic term. -/
theorem norm_euclideanField_covariantLaplacian_comm_le_zpow_of_plaquette
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {α : ℝ} (hα : 0 ≤ α)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p :
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ α / layerScale L k Ω p.site ^ 2)
    (hdiv : ∀ l : LatticeLink (ι → ZMod n) ι,
      ‖plaquetteDivergence (Pi.single · 1) 1 U l‖ ≤ α / layerScale L k Ω l.site ^ 3)
    (p : ℤ) {lam : ℝ} (hlam : 0 ≤ lam) (c₀ : ι → ZMod n) (w : (ι → ZMod n) × κ → ℂ)
    {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hw : ∀ y, ‖euclideanField w y‖ ≤
      A * layerScale L k Ω y ^ (p + 2) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (hdw : ∀ y μ, ‖euclideanField (covariantStep (Pi.single · 1) U μ *ᵥ w) y‖ ≤
      A' * layerScale L k Ω y ^ (p + 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (ν : ι) (x : ι → ZMod n) :
    ‖euclideanField (((∑ μ, (covariantStep (Pi.single · 1) U μ)ᴴ *
          covariantStep (Pi.single · 1) U μ) * covariantStep (Pi.single · 1) U ν -
        covariantStep (Pi.single · 1) U ν * ∑ μ, (covariantStep (Pi.single · 1) U μ)ᴴ *
          covariantStep (Pi.single · 1) U μ) *ᵥ w) x‖ ≤
      ((α + 2 * Fintype.card ι * α ^ 2 * (L : ℝ) ^ 4) *
          ((L : ℝ) ^ (p + 2).natAbs * Real.exp ((p + 2).natAbs * (Real.log L / (ϱ - 1)) + lam)) *
          A +
        Fintype.card ι * α * (L : ℝ) ^ 2 *
          ((L : ℝ) ^ (p + 1).natAbs * Real.exp ((p + 1).natAbs * (Real.log L / (ϱ - 1)) + lam) +
            ((L : ℝ) ^ (p + 1).natAbs *
              Real.exp ((p + 1).natAbs * (Real.log L / (ϱ - 1)) + lam)) ^ 2) * A') *
        layerScale L k Ω x ^ (p - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  have key : ∀ (ℓ Z E K₁ K₂ N₀ : ℝ) (N₁ N₂ : ι → ℝ), 0 < ℓ → 1 ≤ ℓ → 0 ≤ Z → 0 ≤ E →
      0 ≤ K₁ → 0 ≤ K₂ → N₀ ≤ A * (K₂ * (Z * ℓ ^ 3 * E)) →
      (∀ μ, N₁ μ ≤ A' * (K₁ * (Z * ℓ ^ 2 * E))) →
      (∀ μ, N₂ μ ≤ A' * (K₁ * (K₁ * (Z * ℓ ^ 2 * E)))) →
      α / ℓ ^ 3 * N₀ + ∑ μ, (2 * (α * (L : ℝ) ^ 2 / ℓ ^ 2) ^ 2 * N₀ +
          α * (L : ℝ) ^ 2 / ℓ ^ 2 * (N₁ μ + N₂ μ)) ≤
        ((α + 2 * Fintype.card ι * α ^ 2 * (L : ℝ) ^ 4) * K₂ * A +
          Fintype.card ι * α * (L : ℝ) ^ 2 * (K₁ + K₁ ^ 2) * A') * Z * E := by
    intro ℓ Z E K₁ K₂ N₀ N₁ N₂ hℓ hℓ1 hZ hE hK₁ hK₂ h0 h1 h2
    have hT1 : α / ℓ ^ 3 * N₀ ≤ α * A * K₂ * Z * E := by
      calc α / ℓ ^ 3 * N₀ ≤ α / ℓ ^ 3 * (A * (K₂ * (Z * ℓ ^ 3 * E))) :=
            mul_le_mul_of_nonneg_left h0 (div_nonneg hα (pow_nonneg hℓ.le 3))
        _ = α * A * K₂ * Z * E * (ℓ ^ 3 / ℓ ^ 3) := by ring
        _ = α * A * K₂ * Z * E := by rw [div_self (pow_ne_zero 3 hℓ.ne'), mul_one]
    have hT2 : 2 * (α * (L : ℝ) ^ 2 / ℓ ^ 2) ^ 2 * N₀ ≤
        2 * α ^ 2 * (L : ℝ) ^ 4 * A * K₂ * Z * E := by
      have hq : ℓ ^ 3 / ℓ ^ 4 ≤ 1 :=
        (div_le_one (pow_pos hℓ 4)).2 (pow_le_pow_right₀ hℓ1 (by norm_num))
      calc 2 * (α * (L : ℝ) ^ 2 / ℓ ^ 2) ^ 2 * N₀
          ≤ 2 * (α * (L : ℝ) ^ 2 / ℓ ^ 2) ^ 2 * (A * (K₂ * (Z * ℓ ^ 3 * E))) :=
            mul_le_mul_of_nonneg_left h0 (by positivity)
        _ = 2 * α ^ 2 * (L : ℝ) ^ 4 * A * K₂ * Z * E * (ℓ ^ 3 / ℓ ^ 4) := by ring
        _ ≤ 2 * α ^ 2 * (L : ℝ) ^ 4 * A * K₂ * Z * E :=
            mul_le_of_le_one_right (by positivity) hq
    have hT3 : ∀ μ, α * (L : ℝ) ^ 2 / ℓ ^ 2 * (N₁ μ + N₂ μ) ≤
        α * (L : ℝ) ^ 2 * A' * (K₁ + K₁ ^ 2) * Z * E := by
      intro μ
      calc α * (L : ℝ) ^ 2 / ℓ ^ 2 * (N₁ μ + N₂ μ)
          ≤ α * (L : ℝ) ^ 2 / ℓ ^ 2 *
            (A' * (K₁ * (Z * ℓ ^ 2 * E)) + A' * (K₁ * (K₁ * (Z * ℓ ^ 2 * E)))) :=
            mul_le_mul_of_nonneg_left (add_le_add (h1 μ) (h2 μ)) (by positivity)
        _ = α * (L : ℝ) ^ 2 * A' * (K₁ + K₁ ^ 2) * Z * E * (ℓ ^ 2 / ℓ ^ 2) := by ring
        _ = α * (L : ℝ) ^ 2 * A' * (K₁ + K₁ ^ 2) * Z * E := by
            rw [div_self (pow_ne_zero 2 hℓ.ne'), mul_one]
    calc α / ℓ ^ 3 * N₀ + ∑ μ, (2 * (α * (L : ℝ) ^ 2 / ℓ ^ 2) ^ 2 * N₀ +
          α * (L : ℝ) ^ 2 / ℓ ^ 2 * (N₁ μ + N₂ μ))
        ≤ α * A * K₂ * Z * E + ∑ _μ : ι, (2 * α ^ 2 * (L : ℝ) ^ 4 * A * K₂ * Z * E +
          α * (L : ℝ) ^ 2 * A' * (K₁ + K₁ ^ 2) * Z * E) :=
          add_le_add hT1 (sum_le_sum fun μ _ ↦ add_le_add hT2 (hT3 μ))
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  have hL1 : 1 ≤ L := hgeom.one_le
  have hx := layerScale_pos (k := k) (Ω := Ω) hL1 x
  have hZ2 : layerScale L k Ω x ^ (p + 2) =
      layerScale L k Ω x ^ (p - 1) * layerScale L k Ω x ^ 3 := by
    rw [← zpow_natCast, ← zpow_add₀ hx.ne']
    congr 1
    push_cast
    ring
  have hZ1 : layerScale L k Ω x ^ (p + 1) =
      layerScale L k Ω x ^ (p - 1) * layerScale L k Ω x ^ 2 := by
    rw [← zpow_natCast, ← zpow_add₀ hx.ne']
    congr 1
    push_cast
    ring
  have t2 := (layerScale_zpow_mul_exp_le_of_add_single hgeom hϱ hsep (p + 2) hlam c₀ x ν).1
  rw [hZ2] at t2
  have t1 := (layerScale_zpow_mul_exp_le_of_add_single hgeom hϱ hsep (p + 1) hlam c₀ x ν).1
  rw [hZ1] at t1
  refine (norm_euclideanField_covariantLaplacian_comm_le_of_plaquette hgeom hϱ.le hsep hα hU hdiv
    ν w x).trans (key (layerScale L k Ω x) (layerScale L k Ω x ^ (p - 1))
      (Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀))) _ _ _ _ _ hx
      (one_le_layerScale hL1 x) (zpow_nonneg hx.le _) (Real.exp_pos _).le (by positivity)
      (by positivity) ?_ (fun μ ↦ ?_) (fun μ ↦ ?_))
  · exact ((hw _).trans_eq (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left t2 hA)
  · exact ((hdw _ μ).trans_eq (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left t1 hA')
  · have e : x - Pi.single μ 1 + Pi.single ν 1 + Pi.single μ 1 = x + Pi.single ν 1 := by abel
    have h1 := (layerScale_zpow_mul_exp_le_of_add_single hgeom hϱ hsep (p + 1) hlam c₀
      (x - Pi.single μ 1 + Pi.single ν 1) μ).2
    rw [e] at h1
    exact ((hdw _ μ).trans_eq (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_left t1 (by positivity))) hA')

/-- **The averaging source in `Y_{q-2}`** (the source `Qᴴ W Q u` of the Schauder step, T. Bałaban,
CMP 99 (1985), 389, with the cell weights `W = a ℓ^{-(d+2)}` of the multiscale operator): for an
averaging `Q` that reads each cell only on its sites, with entries at most `1`, `a ≥ 0`, and a
field `u` with `‖u(y)‖ ≤ A ℓ(y)^q e^{-λ D(y, c₀)}` at every site,
`‖(Qᴴ W Q u)(x)‖ ≤ a |κ|³ e^{2 λ d} A ℓ(x)^{q-2} e^{-λ D(x, c₀)}`, `d = #ι`, for every integer
`q` and rate `λ ≥ 0`: `norm_averagingTerm_le` with the weight on the cell of `x` moved to `x`
(the scale is constant on a cell, `layerScale_layerCorner`, and the layer distance to the cell
corner differs by at most `d`, `exp_layerDist_layerCorner_le_mul`). -/
theorem norm_euclideanField_averagingTerm_le_zpow (hgeom : IsMultiscaleGeometry L k Ω)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (q : ℤ) {lam : ℝ} (hlam : 0 ≤ lam) (c₀ : ι → ZMod n)
    (u : (ι → ZMod n) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hu : ∀ y, ‖euclideanField u y‖ ≤
      A * layerScale L k Ω y ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (x : ι → ZMod n) :
    ‖euclideanField ((Qᴴ * diagonal (fun b ↦ ((cellWeight L k Ω a b.1 : ℝ) : ℂ)) * Q) *ᵥ u)
        x‖ ≤
      a * (Fintype.card κ : ℝ) ^ 3 * Real.exp (2 * lam * Fintype.card ι) * A *
        layerScale L k Ω x ^ (q - 2) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hx := layerScale_pos (k := k) (Ω := Ω) hL1 x
  have hN : ∀ y, layerCorner L k Ω y = layerCorner L k Ω x → ‖euclideanField u y‖ ≤
      A * layerScale L k Ω x ^ q * (Real.exp (2 * lam * Fintype.card ι) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀))) := by
    intro y hy
    have hℓ : layerScale L k Ω y = layerScale L k Ω x := by
      rw [← layerScale_layerCorner hgeom y, hy, layerScale_layerCorner hgeom x]
    have e1 := (exp_layerDist_layerCorner_le_mul hgeom (-lam) c₀ y).2
    have e2 := (exp_layerDist_layerCorner_le_mul hgeom (-lam) c₀ x).1
    simp only [abs_neg, abs_of_nonneg hlam, neg_mul] at e1 e2
    rw [hy] at e1
    have hE : Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) ≤
        Real.exp (2 * lam * Fintype.card ι) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
      calc Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))
          ≤ Real.exp (lam * Fintype.card ι) * (Real.exp (lam * Fintype.card ι) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀))) :=
            e1.trans (mul_le_mul_of_nonneg_left e2 (Real.exp_pos _).le)
        _ = Real.exp (2 * lam * Fintype.card ι) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
            rw [← mul_assoc, ← Real.exp_add (lam * Fintype.card ι) (lam * Fintype.card ι)]
            congr 2
            ring
    calc ‖euclideanField u y‖
        ≤ A * layerScale L k Ω y ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := hu y
      _ ≤ A * layerScale L k Ω x ^ q * (Real.exp (2 * lam * Fintype.card ι) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀))) := by
          rw [hℓ]
          exact mul_le_mul_of_nonneg_left hE (mul_nonneg hA (zpow_nonneg hx.le _))
  have hq2 : layerScale L k Ω x ^ q =
      layerScale L k Ω x ^ (q - 2) * layerScale L k Ω x ^ 2 := by
    rw [← zpow_natCast, ← zpow_add₀ hx.ne']
    congr 1
    push_cast
    ring
  refine (norm_averagingTerm_le hgeom hsupp hent ha u x hN).trans_eq ?_
  rw [hq2]
  calc _ = a * (Fintype.card κ : ℝ) ^ 3 * Real.exp (2 * lam * Fintype.card ι) * A *
          layerScale L k Ω x ^ (q - 2) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) *
            (layerScale L k Ω x ^ 2 / layerScale L k Ω x ^ 2) := by ring
    _ = _ := by rw [div_self (pow_ne_zero 2 hx.ne'), mul_one]

/-- **The Schauder step for a Lipschitz source, at one geometry: the second covariant
differences of the scalar Green function in `X_p`** (T. Bałaban, CMP 99 (1985), 389; no Hölder
norm of the source is read). Let `G′ = B⁻¹`, `B = Dᴴ D + Qᴴ W Q` the multiscale operator of an
averaging `Q` that reads each cell only on its sites with entries at most `1`, `a ≥ 0`, with the
cell bounds of CMP 99 (3.42) for `G′` and for `D G′` (`B₁ ℓ(x)² e^{-δ' ρ_c(x)} m₀` and
`B₁ ℓ(x) e^{-δ' ρ_c(x)} m₀` for a source on the cell of a corner `c` with `‖f‖ ≤ m₀`), on a
geometry separated at `ϱ > 1` with the rate conditions at `p` and at `p - 1`, and a field with
`‖U(∂p) - 1‖ ≤ α ℓ(p)⁻²` and `‖(D⋆ ∂U)(l)‖ ≤ α ℓ(l)⁻³`. A source `t ∈ Y_p` with `∇ t ∈ X_{p-1}`
(norms `A`, `A₁`) and `Dᴴ D G′ t = t` (on the range of the Landau projection this is
`conjTranspose_torusDiffMatrix_mul_self_mulVec_inv_mulVec_landau`) has
`‖(∇_μ ∇_ν G′ t)(x)‖ ≤ C_G(p - 1) (A₁ + (c + a |κ|³ e^{2 λ d}) C_G(p) A) ℓ(x)^p e^{-λ D(x, c₀)}`,
`C_G(r) = B₁ L^{|r|} e^{(2 λ + b) d} S(d, L, b)`, `c` the constant of
`norm_euclideanField_covariantLaplacian_comm_le_zpow_of_plaquette`. Proof: the identity
`covariantStep_mulVec_inv_multiscaleOperatorW_mulVec_eq`,
`∇_ν G′ t = G′ (∇_ν t + [Δ_c, ∇_ν] G′ t + Qᴴ W Q ∇_ν G′ t)`; the three sources lie in `Y_{p-1}`
(the hypothesis on `∇ t`; the commutator with `G′ t ∈ Y_{p+2}` and `∇ G′ t ∈ X_{p+1}` from the
cell bounds summed over the cells, CMP 96 (1984), Lemma 2.1; the averaging term by
`norm_euclideanField_averagingTerm_le_zpow`); the cell bound of `D G′` summed over the cells maps
`Y_{p-1}` to `X_p`. -/
theorem norm_euclideanField_torusDiffMatrix_covariantStep_inv_mulVec_le_of_cells
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {α : ℝ} (hα : 0 ≤ α)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p :
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ α / layerScale L k Ω p.site ^ 2)
    (hdiv : ∀ l : LatticeLink (ι → ZMod n) ι,
      ‖plaquetteDivergence (Pi.single · 1) 1 U l‖ ≤ α / layerScale L k Ω l.site ^ 3)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (hB : IsUnit (multiscaleOperator L k Ω U Q a)) {B₁ δ' : ℝ}
    (hB₁ : 0 ≤ B₁)
    (hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ x : ι → ZMod n,
      ‖euclideanField ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ f) x‖ ≤
        B₁ * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀)
    (hD : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ (x : ι → ZMod n) (μ : ι),
      ‖euclideanField (torusDiffMatrix U *ᵥ ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ f)) (x, μ)‖ ≤
        B₁ * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀)
    (p : ℤ) {lam b : ℝ} (hlam : 0 ≤ lam) (hb : 0 < b)
    (hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam - b) * (ϱ - 1))
    (hrate₁ : ((p - 1).natAbs : ℝ) * Real.log L ≤ (δ' - lam - b) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1)) (c₀ : ι → ZMod n)
    (t : (ι → ZMod n) × κ → ℂ) {A A₁ : ℝ} (hA : 0 ≤ A) (hA₁ : 0 ≤ A₁)
    (ht : ∀ y, ‖euclideanField t y‖ ≤
      A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (hdt : ∀ y μ, ‖euclideanField (torusDiffMatrix U *ᵥ t) (y, μ)‖ ≤
      A₁ * layerScale L k Ω y ^ (p - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (hΔ : ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ
      ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ t) = t)
    (ν : ι) (x : ι → ZMod n) (μ : ι) :
    ‖euclideanField (torusDiffMatrix U *ᵥ (covariantStep (Pi.single · 1) U ν *ᵥ
        ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ t))) (x, μ)‖ ≤
      B₁ * (L : ℝ) ^ (p - 1).natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L b *
        (A₁ +
          ((α + 2 * Fintype.card ι * α ^ 2 * (L : ℝ) ^ 4) *
              ((L : ℝ) ^ (p + 2).natAbs *
                Real.exp ((p + 2).natAbs * (Real.log L / (ϱ - 1)) + lam)) *
              (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
                layerSumConst (Fintype.card ι) L b * A) +
            Fintype.card ι * α * (L : ℝ) ^ 2 *
              ((L : ℝ) ^ (p + 1).natAbs *
                  Real.exp ((p + 1).natAbs * (Real.log L / (ϱ - 1)) + lam) +
                ((L : ℝ) ^ (p + 1).natAbs *
                  Real.exp ((p + 1).natAbs * (Real.log L / (ϱ - 1)) + lam)) ^ 2) *
              (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
                layerSumConst (Fintype.card ι) L b * A)) +
          a * (Fintype.card κ : ℝ) ^ 3 * Real.exp (2 * lam * Fintype.card ι) *
            (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
              layerSumConst (Fintype.card ι) L b * A)) *
        layerScale L k Ω x ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  have hO : multiscaleOperator L k Ω U Q a = multiscaleOperatorW U Q (cellWeight L k Ω a) := rfl
  rw [hO] at hB hG hD hΔ ⊢
  have hS := layerSumConst_nonneg (Fintype.card ι) L b
  have hbr : ∀ (v : (ι → ZMod n) × κ → ℂ) (y : ι → ZMod n) (μ' : ι),
      euclideanField (torusDiffMatrix U *ᵥ v) (y, μ') =
        euclideanField (covariantStep (Pi.single · 1) U μ' *ᵥ v) y := fun v y μ' ↦
    (euclideanField_torusDiffMatrix_mulVec U v y μ').trans
      (euclideanField_covariantStep_mulVec (Pi.single · 1) U μ' v y).symm
  have hTv : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ m) → ∀ z : ι → ZMod n,
        ‖(euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ
          ((multiscaleOperatorW U Q (cellWeight L k Ω a))⁻¹).mulVecLin) g z‖ ≤
          B₁ * layerScale L k Ω z ^ (2 : ℤ) *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) z)) *
              m := fun c hc g m hgc hgm z ↦ by
    have h := hG c hc g m hgc hgm z
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply, zpow_ofNat] using h
  have hTd : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ m) → ∀ l : (ι → ZMod n) × ι,
        ‖(euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ
          ((multiscaleOperatorW U Q (cellWeight L k Ω a))⁻¹).mulVecLin) g l‖ ≤
          B₁ * layerScale L k Ω l.1 ^ (1 : ℤ) *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
              l.1)) * m := fun c hc g m hgc hgm l ↦ by
    have h := hD c hc g m hgc hgm l.1 l.2
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply, _root_.zpow_one, Prod.mk.eta] using h
  have hCA : 0 ≤ B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L b * A := by positivity
  have hv : ∀ y, ‖euclideanField ((multiscaleOperatorW U Q (cellWeight L k Ω a))⁻¹ *ᵥ t) y‖ ≤
      B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b * A * layerScale L k Ω y ^ (p + 2) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := fun y ↦ by
    have h := norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ
      (euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ
        ((multiscaleOperatorW U Q (cellWeight L k Ω a))⁻¹).mulVecLin)
      (fun z ↦ z) hB₁ hTv p hlam hb hrate hsum c₀ t hA ht y
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply] using h
  have hdv : ∀ y μ', ‖euclideanField (covariantStep (Pi.single · 1) U μ' *ᵥ
      ((multiscaleOperatorW U Q (cellWeight L k Ω a))⁻¹ *ᵥ t)) y‖ ≤
      B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b * A * layerScale L k Ω y ^ (p + 1) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := fun y μ' ↦ by
    have h := norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ
      (euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ
        ((multiscaleOperatorW U Q (cellWeight L k Ω a))⁻¹).mulVecLin)
      Prod.fst hB₁ hTd p hlam hb hrate hsum c₀ t hA ht (y, μ')
    rw [← hbr]
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply] using h
  have hs1 : ∀ y, ‖euclideanField (covariantStep (Pi.single · 1) U ν *ᵥ t) y‖ ≤
      A₁ * layerScale L k Ω y ^ (p - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) :=
    fun y ↦ by
      rw [← hbr]
      exact hdt y ν
  have hs2 := fun y ↦ norm_euclideanField_covariantLaplacian_comm_le_zpow_of_plaquette hgeom hϱ
    hsep hα hU hdiv p hlam c₀ _ hCA hCA hv hdv ν y
  have e3 : p + 1 - 2 = p - 1 := by ring
  have hs3 : ∀ y, ‖euclideanField ((Qᴴ * diagonal (fun b ↦ ((cellWeight L k Ω a b.1 : ℝ) : ℂ)) *
      Q) *ᵥ (covariantStep (Pi.single · 1) U ν *ᵥ
        ((multiscaleOperatorW U Q (cellWeight L k Ω a))⁻¹ *ᵥ t))) y‖ ≤
      a * (Fintype.card κ : ℝ) ^ 3 * Real.exp (2 * lam * Fintype.card ι) *
        (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L b * A) * layerScale L k Ω y ^ (p - 1) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := fun y ↦ by
    have h := norm_euclideanField_averagingTerm_le_zpow hgeom hsupp hent ha (p + 1) hlam c₀ _ hCA
      (fun z ↦ hdv z ν) y
    rw [e3] at h
    exact h
  have hfin : ∀ (S : (ι → ZMod n) × κ → ℂ) (C : ℝ), 0 ≤ C →
      (∀ y, ‖euclideanField S y‖ ≤ C * layerScale L k Ω y ^ (p - 1) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ‖euclideanField (torusDiffMatrix U *ᵥ
          ((multiscaleOperatorW U Q (cellWeight L k Ω a))⁻¹ *ᵥ S)) (x, μ)‖ ≤
        B₁ * (L : ℝ) ^ (p - 1).natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L b * C * layerScale L k Ω x ^ p *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
    intro S C hC hS'
    have h := norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ
      (euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ
        ((multiscaleOperatorW U Q (cellWeight L k Ω a))⁻¹).mulVecLin)
      Prod.fst hB₁ hTd (p - 1) hlam hb hrate₁ hsum c₀ S hC hS' (x, μ)
    have e : p - 1 + 1 = p := by ring
    rw [e] at h
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply] using h
  rw [covariantStep_mulVec_inv_multiscaleOperatorW_mulVec_eq U Q (cellWeight L k Ω a) hB ν t hΔ]
  refine hfin _ _ (by positivity) fun y ↦ ?_
  rw [euclideanField_add, euclideanField_add]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  refine (add_le_add (add_le_add (hs1 y) (hs2 y)) (hs3 y)).trans_eq ?_
  ring

/-- **The covariant differences of the adjoint gauge defect, `D (R G′ Kᴴ) : X_q → X_{q-2}`, at one
geometry** (`𝒲ᴴ = R G′ (H D)ᴴ` of T. Bałaban, CMP 99 (1985), 389, pp. 418–419, at `K = H D`; the
gradient form of `norm_euclideanField_projection_conjTranspose_le_of_cells_adjacent`): for a
nearest-neighbour kernel `K` with the entry shape of
`norm_euclideanField_conjTranspose_mulVec_le_of_entry_adjacent`, a matrix `G′` with the cell
bounds of CMP 99 (3.42) for its values and for its covariant differences `D G′` (one power of `ℓ`
less), and a matrix `R` on the site fields of the whole torus with `D (1 - R) : Y_{q-1} → X_{q-2}`
at the norm `C_P`, a `1`-form with `‖a(x, μ)‖ ≤ A ℓ(x)^q e^{-λ D(x, c₀)}` gives
`‖(D R G′ Kᴴ a)(z, μ)‖ ≤ (1 + C_P) C_G C_K A ℓ(z)^{q-2} e^{-λ D(z, c₀)}`, with the constants `C_G`,
`C_K` of that theorem, at every rate `0 ≤ λ ≤ λ₀` with the rate conditions at `λ₀`. Proof:
`R v = v - (1 - R) v` for `v = G′ Kᴴ a`; `Kᴴ a ∈ Y_{q-3}`, and the cell bounds of `G′` and `D G′`
summed over the cells (CMP 96 (1984), Lemma 2.1) give `v ∈ Y_{q-1}` and `D v ∈ X_{q-2}`. VALUE
norms of `a` only; no sup bound is transposed. -/
theorem norm_euclideanField_torusDiffMatrix_projection_conjTranspose_le_of_cells
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) {B₁ δ' : ℝ} (hB₁ : 0 ≤ B₁)
    (hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ x : ι → ZMod n,
      ‖euclideanField (G' *ᵥ f) x‖ ≤ B₁ * layerScale L k Ω x ^ 2 *
        Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
          m₀)
    (hD : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ (x : ι → ZMod n) (μ : ι),
      ‖euclideanField (torusDiffMatrix U *ᵥ (G' *ᵥ f)) (x, μ)‖ ≤ B₁ * layerScale L k Ω x *
        Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
          m₀)
    (K : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ) {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hK : ∀ j y, layerScale L k Ω j.1.1 * layerScale L k Ω y.1 ^ 2 * ‖K j y‖ ≤
      E₀ * ((if j.1.1 = y.1 then 1 else 0) +
        (if j.1.1 + Pi.single j.1.2 1 = y.1 then 1 else 0)))
    (R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (q : ℤ) {lam lam₀ b CP : ℝ} (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hb : 0 < b)
    (hCP : 0 ≤ CP) (hrate : ((q - 3).natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - b) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1)) (c₀ : ι → ZMod n)
    (hP : ∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ y, ‖euclideanField t y‖ ≤
      A' * layerScale L k Ω y ^ (q - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ y μ, ‖euclideanField (torusDiffMatrix U *ᵥ fun w : (ι → ZMod n) × κ ↦
        ((1 - R) *ᵥ fun z ↦ t z.1) ⟨w, mem_univ _⟩) (y, μ)‖ ≤
          CP * A' * layerScale L k Ω y ^ (q - 2) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (a : ((ι → ZMod n) × ι) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ l : (ι → ZMod n) × ι, ‖euclideanField a l‖ ≤
      A * layerScale L k Ω l.1 ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)))
    (z : ι → ZMod n) (μ : ι) :
    ‖euclideanField (torusDiffMatrix U *ᵥ fun w : (ι → ZMod n) × κ ↦
      (R *ᵥ fun y ↦ (G' *ᵥ (Kᴴ *ᵥ a)) y.1) ⟨w, mem_univ _⟩) (z, μ)‖ ≤
      (1 + CP) * (B₁ * (L : ℝ) ^ (q - 3).natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b) *
        (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (q - 1).natAbs *
          Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam₀)) * A *
        layerScale L k Ω z ^ (q - 2) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) := by
  have hS := layerSumConst_nonneg (Fintype.card ι) L b
  have hK1 := norm_euclideanField_conjTranspose_mulVec_le_of_entry_adjacent hgeom hϱ hsep K hE₀
    hK q hlam c₀ a hA ha
  have hA₁ : 0 ≤ 2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ *
      (L : ℝ) ^ (q - 1).natAbs * Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam) * A :=
    by positivity
  have hTv : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ m) → ∀ x : ι → ZMod n,
        ‖(euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ G'.mulVecLin) g x‖ ≤
          B₁ * layerScale L k Ω x ^ (2 : ℤ) *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m := fun c hc g m hgc hgm x ↦ by
    have h := hG c hc g m hgc hgm x
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply, zpow_ofNat] using h
  have hTd : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ m) → ∀ l : (ι → ZMod n) × ι,
        ‖(euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ
          (torusDiffMatrix U * G').mulVecLin) g l‖ ≤
          B₁ * layerScale L k Ω l.1 ^ (1 : ℤ) *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
              l.1)) * m := fun c hc g m hgc hgm l ↦ by
    have h := hD c hc g m hgc hgm l.1 l.2
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, zpow_one, Prod.mk.eta] using h
  have hrate' : ((q - 3).natAbs : ℝ) * Real.log L ≤ (δ' - lam - b) * (ϱ - 1) :=
    hrate.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hv := norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ
    (euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ G'.mulVecLin) (fun x ↦ x) hB₁ hTv (q - 3) hlam hb
    hrate' hsum c₀ (Kᴴ *ᵥ a) hA₁ hK1
  have hd := norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ
    (euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U * G').mulVecLin)
    Prod.fst hB₁ hTd (q - 3) hlam hb hrate' hsum c₀ (Kᴴ *ᵥ a) hA₁ hK1 (z, μ)
  have e3 : q - 3 + 2 = q - 1 := by ring
  have e2 : q - 3 + 1 = q - 2 := by ring
  rw [e2] at hd
  simp only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
    Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec] at hd
  have hGt : ∀ y, ‖euclideanField (G' *ᵥ (Kᴴ *ᵥ a)) y‖ ≤
      B₁ * (L : ℝ) ^ (q - 3).natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b *
        (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (q - 1).natAbs *
          Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam) * A) *
        layerScale L k Ω y ^ (q - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) :=
    fun y ↦ by
      have h := hv y
      rw [e3] at h
      simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
        Matrix.mulVecLin_apply] using h
  have hPt := hP _ _ hGt z μ
  have ht : (fun w : (ι → ZMod n) × κ ↦ (R *ᵥ fun y ↦ (G' *ᵥ (Kᴴ *ᵥ a)) y.1) ⟨w, mem_univ _⟩) =
      (G' *ᵥ (Kᴴ *ᵥ a)) -
        fun w ↦ ((1 - R) *ᵥ fun y ↦ (G' *ᵥ (Kᴴ *ᵥ a)) y.1) ⟨w, mem_univ _⟩ :=
    funext fun w ↦ by simp only [sub_mulVec, one_mulVec, Pi.sub_apply, sub_sub_cancel]
  have he : ∀ u v : ((ι → ZMod n) × ι) × κ → ℂ,
      euclideanField (u - v) (z, μ) = euclideanField u (z, μ) - euclideanField v (z, μ) :=
    fun u v ↦ by
      ext i
      rfl
  rw [ht, mulVec_sub, he]
  refine ((norm_sub_le _ _).trans (add_le_add hd hPt)).trans ?_
  have hz := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le z
  calc _ = (1 + CP) * (B₁ * (L : ℝ) ^ (q - 3).natAbs *
        Real.exp ((2 * lam + b) * Fintype.card ι) * layerSumConst (Fintype.card ι) L b) *
        (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (q - 1).natAbs *
          Real.exp ((q - 1).natAbs * (Real.log L / (ϱ - 1)) + lam)) * A *
        layerScale L k Ω z ^ (q - 2) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) := by
        ring
    _ ≤ _ := by gcongr

/-- **The covariant differences of the contraction, `D Θ : Y_p → X_{p-1}`, at one geometry**
(`Θ = 𝒲ᴴ A - 𝒲ᴴ G 𝒲` of T. Bałaban, CMP 99 (1985), 389, pp. 418–419, at `K = H D`, with
`𝒲 = K G′ R`, `𝒲ᴴ = R G′ Kᴴ`, `A = D G′ R` and `G` a map of `1`-forms; the gradient form of
`norm_euclideanField_projection_conjTranspose_diff_sub_le_of_cells`): under its hypotheses with
`D` the covariant differences `torusDiffMatrix U`, and `D (1 - R) : Y_p → X_{p-1}` at the norm
`C_P'`, a source with `‖s(y)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}` gives
`‖(D Θ s)(z, μ)‖ ≤ (1 + C_P') C_G(p - 2) C_K (C_G(p) + C_G C_𝒲) (1 + C_P) A ℓ(z)^{p-1}
e^{-λ D(z, c₀)}`, with the constants of that theorem. Proof: `A s ∈ X_{p+1}` by the cell bound of
`D G′` summed over the cells (CMP 96 (1984), Lemma 2.1) and `G 𝒲 s ∈ X_{p+1}` by
`norm_euclideanField_mulVec_mulVec_projection_le_of_cells_of_entry_adjacent` and `G`, then
`norm_euclideanField_torusDiffMatrix_projection_conjTranspose_le_of_cells` at `q = p + 1` on each.
VALUE norms of `s` only. -/
theorem norm_torusDiffMatrix_projection_conjTranspose_diff_sub_le_of_cells
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) {B₁ δ' : ℝ} (hB₁ : 0 ≤ B₁)
    (hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ x : ι → ZMod n,
      ‖euclideanField (G' *ᵥ f) x‖ ≤ B₁ * layerScale L k Ω x ^ 2 *
        Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
          m₀)
    (hD : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ (x : ι → ZMod n) (μ : ι),
      ‖euclideanField (torusDiffMatrix U *ᵥ (G' *ᵥ f)) (x, μ)‖ ≤ B₁ * layerScale L k Ω x *
        Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
          m₀)
    (K : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ) {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hK : ∀ j y, layerScale L k Ω j.1.1 * layerScale L k Ω y.1 ^ 2 * ‖K j y‖ ≤
      E₀ * ((if j.1.1 = y.1 then 1 else 0) +
        (if j.1.1 + Pi.single j.1.2 1 = y.1 then 1 else 0)))
    (R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (p : ℤ) {lam lam₀ b CP CPd : ℝ} (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hb : 0 < b)
    (hCP : 0 ≤ CP) (hCPd : 0 ≤ CPd)
    (hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - b) * (ϱ - 1))
    (hrate₂ : ((p - 2).natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - b) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1)) (c₀ : ι → ZMod n)
    (hP : ∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ y, ‖euclideanField t y‖ ≤
      A' * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ y, ‖euclideanField (fun w : (ι → ZMod n) × κ ↦
        ((1 - R) *ᵥ fun v ↦ t v.1) ⟨w, mem_univ _⟩) y‖ ≤
          CP * A' * layerScale L k Ω y ^ p *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (hPd : ∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ y, ‖euclideanField t y‖ ≤
      A' * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ y μ, ‖euclideanField (torusDiffMatrix U *ᵥ fun w : (ι → ZMod n) × κ ↦
        ((1 - R) *ᵥ fun z ↦ t z.1) ⟨w, mem_univ _⟩) (y, μ)‖ ≤
          CPd * A' * layerScale L k Ω y ^ (p - 1) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (Gop : (((ι → ZMod n) × ι) × κ → ℂ) → (((ι → ZMod n) × ι) × κ → ℂ)) {CG : ℝ} (hCG : 0 ≤ CG)
    (hGop : ∀ (a : ((ι → ZMod n) × ι) × κ → ℂ) (A' : ℝ), 0 ≤ A' →
      (∀ l : (ι → ZMod n) × ι, ‖euclideanField a l‖ ≤
        A' * layerScale L k Ω l.1 ^ (p - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀))) →
      ∀ l : (ι → ZMod n) × ι, ‖euclideanField (Gop a) l‖ ≤
        CG * A' * layerScale L k Ω l.1 ^ (p + 1) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)))
    (s : (ι → ZMod n) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hs : ∀ y, ‖euclideanField s y‖ ≤
      A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (z : ι → ZMod n) (μ : ι) :
    ‖euclideanField (torusDiffMatrix U *ᵥ fun w : (ι → ZMod n) × κ ↦
      (R *ᵥ fun y ↦ (G' *ᵥ (Kᴴ *ᵥ (torusDiffMatrix U *ᵥ (G' *ᵥ fun q : (ι → ZMod n) × κ ↦
        (R *ᵥ fun v ↦ s v.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
      (R *ᵥ fun y ↦ (G' *ᵥ (Kᴴ *ᵥ Gop (K *ᵥ (G' *ᵥ fun q : (ι → ZMod n) × κ ↦
        (R *ᵥ fun v ↦ s v.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩) (z, μ)‖ ≤
      (1 + CPd) * (B₁ * (L : ℝ) ^ (p - 2).natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b) *
        (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
          Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀)) *
        ((B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L b) +
          CG * (2 * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
            Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀) *
            (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
              layerSumConst (Fintype.card ι) L b))) * (1 + CP) * A *
        layerScale L k Ω z ^ (p - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hS := layerSumConst_nonneg (Fintype.card ι) L b
  have hPs := hP s A hs
  have hRs : ∀ y, ‖euclideanField (fun q : (ι → ZMod n) × κ ↦
      (R *ᵥ fun v ↦ s v.1) ⟨q, mem_univ _⟩) y‖ ≤ (1 + CP) * A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := by
    intro y
    have he : euclideanField (fun q : (ι → ZMod n) × κ ↦
        (R *ᵥ fun v ↦ s v.1) ⟨q, mem_univ _⟩) y =
        euclideanField s y - euclideanField (fun q : (ι → ZMod n) × κ ↦
          ((1 - R) *ᵥ fun v ↦ s v.1) ⟨q, mem_univ _⟩) y := by
      ext i
      simp [euclideanField, sub_mulVec, one_mulVec]
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add (hs y) (hPs y)).trans_eq (by ring))
  have hTd : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ m) → ∀ l : (ι → ZMod n) × ι,
        ‖(euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ
          G'.mulVecLin) g l‖ ≤
          B₁ * layerScale L k Ω l.1 ^ (1 : ℤ) *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
              l.1)) * m := fun c hc g m hgc hgm l ↦ by
    have h := hD c hc g m hgc hgm l.1 l.2
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply, _root_.zpow_one, Prod.mk.eta] using h
  have hRA : 0 ≤ (1 + CP) * A := mul_nonneg (by linarith) hA
  have hratel : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam - b) * (ϱ - 1) :=
    hrate.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hd := fun l : (ι → ZMod n) × ι ↦ norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ
    (euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ
      G'.mulVecLin) Prod.fst hB₁ hTd p hlam hb hratel hsum c₀ _ hRA hRs l
  have ha : ∀ l : (ι → ZMod n) × ι, ‖euclideanField (torusDiffMatrix U *ᵥ (G' *ᵥ
      fun q : (ι → ZMod n) × κ ↦ (R *ᵥ fun v ↦ s v.1) ⟨q, mem_univ _⟩)) l‖ ≤
      B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b * ((1 + CP) * A) *
        layerScale L k Ω l.1 ^ (p + 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)) :=
    fun l ↦ by
      have h := hd l
      simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
        Matrix.mulVecLin_apply] using h
  have hAa : 0 ≤ B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L b * ((1 + CP) * A) := by
    positivity
  have hrate3 : ((p + 1 - 3).natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - b) * (ϱ - 1) := by
    have e : p + 1 - 3 = p - 2 := by ring
    rw [e]
    exact hrate₂
  have hPd' : ∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ y, ‖euclideanField t y‖ ≤
      A' * layerScale L k Ω y ^ (p + 1 - 1) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ y μ, ‖euclideanField (torusDiffMatrix U *ᵥ fun w : (ι → ZMod n) × κ ↦
        ((1 - R) *ᵥ fun z ↦ t z.1) ⟨w, mem_univ _⟩) (y, μ)‖ ≤
          CPd * A' * layerScale L k Ω y ^ (p + 1 - 2) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := by
    have e1 : p + 1 - 1 = p := by ring
    have e2 : p + 1 - 2 = p - 1 := by ring
    rw [e1, e2]
    exact hPd
  have h1 := norm_euclideanField_torusDiffMatrix_projection_conjTranspose_le_of_cells hgeom hϱ
    hsep U G' hB₁ hG hD K hE₀ hK R (p + 1) hlam hlam₀ hb hCPd hrate3 hsum c₀ hPd' _ hAa ha z μ
  have hW : ∀ l : (ι → ZMod n) × ι, ‖euclideanField (K *ᵥ (G' *ᵥ fun q : (ι → ZMod n) × κ ↦
      (R *ᵥ fun v ↦ s v.1) ⟨q, mem_univ _⟩)) l‖ ≤
      2 * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
        Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀) *
        (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L b) * (1 + CP) * A *
        layerScale L k Ω l.1 ^ (p - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)) :=
    fun l ↦ norm_euclideanField_mulVec_mulVec_projection_le_of_cells_of_entry_adjacent hgeom hϱ
      hsep G' hB₁ hG K hE₀ hK R p hlam hlam₀ hb hCP hrate hsum c₀ s hA hs hPs l.1 l.2
  have hA' : 0 ≤ 2 * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
      Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀) *
      (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b) * (1 + CP) * A := by
    positivity
  have hGW := hGop _ _ hA' hW
  have hCA : 0 ≤ CG * (2 * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
      Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀) *
      (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b) * (1 + CP) * A) := mul_nonneg hCG hA'
  have h2 := norm_euclideanField_torusDiffMatrix_projection_conjTranspose_le_of_cells hgeom hϱ
    hsep U G' hB₁ hG hD K hE₀ hK R (p + 1) hlam hlam₀ hb hCPd hrate3 hsum c₀ hPd' _ hCA hGW z μ
  have e1 : p + 1 - 3 = p - 2 := by ring
  have e2 : p + 1 - 1 = p := by ring
  have e3 : p + 1 - 2 = p - 1 := by ring
  rw [e1, e2, e3] at h1 h2
  have hsub : ∀ X Y : (ι → ZMod n) × κ → ℂ,
      euclideanField (torusDiffMatrix U *ᵥ fun w ↦ X w - Y w) (z, μ) =
        euclideanField (torusDiffMatrix U *ᵥ X) (z, μ) -
          euclideanField (torusDiffMatrix U *ᵥ Y) (z, μ) :=
    fun X Y ↦ by
      change euclideanField (torusDiffMatrix U *ᵥ (X - Y)) (z, μ) = _
      rw [mulVec_sub]
      ext i
      rfl
  refine (congrArg norm (hsub _ _)).trans_le ((norm_sub_le _ _).trans ?_)
  have hz := layerScale_pos (k := k) (Ω := Ω) hL1 z
  refine (add_le_add h1 h2).trans ?_
  calc _ ≤ (1 + CPd) * (B₁ * (L : ℝ) ^ (p - 2).natAbs *
        Real.exp ((2 * lam₀ + b) * Fintype.card ι) * layerSumConst (Fintype.card ι) L b) *
        (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
          Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀)) *
        (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L b * ((1 + CP) * A)) *
        layerScale L k Ω z ^ (p - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) +
        (1 + CPd) * (B₁ * (L : ℝ) ^ (p - 2).natAbs *
        Real.exp ((2 * lam₀ + b) * Fintype.card ι) * layerSumConst (Fintype.card ι) L b) *
        (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
          Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀)) *
        (CG * (2 * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ p.natAbs *
          Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam₀) *
          (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
            layerSumConst (Fintype.card ι) L b) * (1 + CP) * A)) *
        layerScale L k Ω z ^ (p - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) := by
        gcongr
    _ = _ := by ring

omit [NeZero n] [DecidableEq κ] in
/-- **The covariant differences of a solution of `t = s + T`**: for a matrix `D` from site fields to
`1`-forms (the covariant differences), `t = s + T` gives
`‖(D t)(x)‖ ≤ ‖(D s)(x)‖ + ‖(D T)(x)‖` at every `1`-form label `x` (`D` linear; the step from the
bound of `D Θ` to the covariant differences of the solutions of `t = s + Θ t`). -/
theorem norm_euclideanField_mulVec_le_of_eq_add {X Y : Type*} [Fintype Y]
    (D : Matrix (X × κ) (Y × κ) ℂ) {t s T : Y × κ → ℂ} (hts : t = s + T) (x : X) {a b' : ℝ}
    (hs : ‖euclideanField (D *ᵥ s) x‖ ≤ a) (hT : ‖euclideanField (D *ᵥ T) x‖ ≤ b') :
    ‖euclideanField (D *ᵥ t) x‖ ≤ a + b' := by
  rw [hts, mulVec_add, euclideanField_add]
  exact (norm_add_le _ _).trans (add_le_add hs hT)

end Sources

/-! ### The Schauder step at every geometry -/

section Class

variable (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

/-- **The Schauder step for a Lipschitz source, at every geometry** (the second covariant
differences of the scalar Green function, T. Bałaban, CMP 99 (1985), 389, for an averaging kernel
within `δ` of the axial cell sum; no Hölder norm of the source is read). For every `L ≥ 2`,
`a > 0`, `γ > 0` and integer `p` there are `C ≥ 0`, `δ' > 0`, `ϱ₀ > 1`, `δ₀ > 0`, `ε₁ > 0` and
`ν₀` such that on every torus `(ℤ/n)^ι` with `n ≥ ν₀ L^k`, for every multiscale geometry separated
by `ϱ₀`, every averaging kernel within `δ ≤ δ₀` of the axial cell sum with cell lower bound `γ`,
every gauge field with `‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²` and `‖(D⋆ ∂U)(l)‖ ≤ ε ℓ(l)⁻³`, `ε ≤ ε₁`, every
rate `0 ≤ λ ≤ δ' / 2` and every source `t` with `‖t(y)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}`,
`‖(∇_μ t)(y)‖ ≤ A₁ ℓ(y)^{p-1} e^{-λ D(y, c₀)}` and `Dᴴ D G′ t = t` (on the range of the Landau
projection: `conjTranspose_torusDiffMatrix_mul_self_mulVec_inv_mulVec_landau`),
`‖(∇_μ ∇_ν G′ t)(x)‖ ≤ C (A + A₁) ℓ(x)^p e^{-λ D(x, c₀)}`, `G′` the inverse of the multiscale
operator. The cell bounds of `G′` and `D G′` are those of
`exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette` (at the separation `ϱ₀` of that
theorem, enlarged here for the rate conditions at `p` and `p - 1` at the rate `δ' / 2` with
`b = δ' / 4`); `G′` is invertible by the cell coercivity (`Matrix.PosDef`); then
`norm_euclideanField_torusDiffMatrix_covariantStep_inv_mulVec_le_of_cells`, with its constant
bounded at `λ = δ' / 2`, `ε = ε₁`. -/
theorem exists_norm_torusDiffMatrix_covariantStep_inv_cellKernel_le_of_plaquette
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ)
    (p : ℤ) :
    ∃ C δ' ϱ₀ δ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < δ' ∧ 1 < ϱ₀ ∧ 0 < δ₀ ∧ 0 < ε₁ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω → ν₀ * L ^ k ≤ n →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (δ : ℝ), IsAveragingKernel o L k Ω U M δ → 0 ≤ δ → δ ≤ δ₀ →
      IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a γ →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₁ →
      (∀ pl : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U pl :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      (∀ l : LatticeLink (ι → ZMod n) ι,
        ‖plaquetteDivergence (Pi.single · 1) 1 U l‖ ≤ ε / layerScale L k Ω l.site ^ 3) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ δ' / 2 →
      ∀ (c₀ : ι → ZMod n) (t : (ι → ZMod n) × κ → ℂ) (A A₁ : ℝ), 0 ≤ A → 0 ≤ A₁ →
      (∀ y, ‖euclideanField t y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      (∀ y μ, ‖euclideanField (torusDiffMatrix U *ᵥ t) (y, μ)‖ ≤
        A₁ * layerScale L k Ω y ^ (p - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ
          ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ t) = t →
      ∀ (ν : ι) (x : ι → ZMod n) (μ : ι),
      ‖euclideanField (torusDiffMatrix U *ᵥ (covariantStep (Pi.single · 1) U ν *ᵥ
          ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ t))) (x, μ)‖ ≤
        C * (A + A₁) * layerScale L k Ω x ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x c₀)) := by
  have key : ∀ (A A₁ G1 G1' P1 P1' K2 K2' P2 P2' K1 K1' Cp Cp' e e' Lp E : ℝ), 0 ≤ A → 0 ≤ A₁ →
      0 ≤ G1 → G1 ≤ G1' → 0 ≤ P1 → P1 ≤ P1' → 0 ≤ K2 → K2 ≤ K2' → 0 ≤ P2 → P2 ≤ P2' →
      0 ≤ K1 → K1 ≤ K1' → 0 ≤ Cp → Cp ≤ Cp' → 0 ≤ e → e ≤ e' → 0 ≤ Lp → 0 ≤ E →
      G1 * (A₁ + (P1 * K2 * (Cp * A) + P2 * (K1 + K1 ^ 2) * (Cp * A)) + e * (Cp * A)) * Lp * E ≤
        G1' * (1 + (P1' * K2' + P2' * (K1' + K1' ^ 2) + e') * Cp') * (A + A₁) * Lp * E := by
    intro A A₁ G1 G1' P1 P1' K2 K2' P2 P2' K1 K1' Cp Cp' e e' Lp E hA hA₁ hG1 hG1' hP1 hP1' hK2
      hK2' hP2 hP2' hK1 hK1' hCp hCp' he he' hLp hE
    have hG0 := hG1.trans hG1'
    have hP10 := hP1.trans hP1'
    have hK20 := hK2.trans hK2'
    have hP20 := hP2.trans hP2'
    have hK10 := hK1.trans hK1'
    have hCp0 := hCp.trans hCp'
    have he0 := he.trans he'
    have hZ : (P1 * K2 + P2 * (K1 + K1 ^ 2) + e) * Cp ≤
        (P1' * K2' + P2' * (K1' + K1' ^ 2) + e') * Cp' := by gcongr
    have hZA := mul_le_mul_of_nonneg_right hZ hA
    have hZ0 : 0 ≤ (P1' * K2' + P2' * (K1' + K1' ^ 2) + e') * Cp' := by positivity
    have hA2 : 0 ≤ (P1' * K2' + P2' * (K1' + K1' ^ 2) + e') * Cp' * A₁ := mul_nonneg hZ0 hA₁
    have hm : A₁ + (P1 * K2 * (Cp * A) + P2 * (K1 + K1 ^ 2) * (Cp * A)) + e * (Cp * A) ≤
        (1 + (P1' * K2' + P2' * (K1' + K1' ^ 2) + e') * Cp') * (A + A₁) := by
      linarith
    have hm0 : 0 ≤ A₁ + (P1 * K2 * (Cp * A) + P2 * (K1 + K1 ^ 2) * (Cp * A)) + e * (Cp * A) := by
      positivity
    calc G1 * (A₁ + (P1 * K2 * (Cp * A) + P2 * (K1 + K1 ^ 2) * (Cp * A)) + e * (Cp * A)) * Lp * E
        ≤ G1' * ((1 + (P1' * K2' + P2' * (K1' + K1' ^ 2) + e') * Cp') * (A + A₁)) * Lp * E :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hG1' hm hm0 hG0) hLp)
            hE
      _ = G1' * (1 + (P1' * K2' + P2' * (K1' + K1' ^ 2) + e') * Cp') * (A + A₁) * Lp * E := by
          ring
  obtain ⟨B, δ', ϱ₀, δ₀, ε₁, ν₀, hB, hδ', hδ₀, hε₁, hS1⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette ι κ hL ha hγ
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (p.natAbs + 1 + 4 * Fintype.card ι) * Real.log L := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  obtain ⟨ϱ₁, hϱ₁⟩ : ∃ r : ℝ, r = max ϱ₀ (2 + 4 * Y / δ') := ⟨_, rfl⟩
  have hm : 2 + 4 * Y / δ' ≤ ϱ₁ := by rw [hϱ₁]; exact le_max_right _ _
  have hm₀ : ϱ₀ ≤ ϱ₁ := by rw [hϱ₁]; exact le_max_left _ _
  have h4Y : 0 ≤ 4 * Y / δ' := by positivity
  have hϱ1 : 1 < ϱ₁ := by linarith
  have hbase : Y ≤ δ' / 4 * (ϱ₁ - 1) := by
    calc Y = Y * (δ' / δ') := by rw [div_self hδ'.ne', mul_one]
      _ = δ' / 4 * (4 * Y / δ') := by ring
      _ ≤ δ' / 4 * (ϱ₁ - 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hpY : (p.natAbs : ℝ) * Real.log L ≤ Y := by
    rw [hY]
    exact mul_le_mul_of_nonneg_right (by linarith) hlog
  have hp1Y : ((p - 1).natAbs : ℝ) * Real.log L ≤ Y := by
    have h1 : (p - 1).natAbs ≤ p.natAbs + 1 := by omega
    have h2 : ((p - 1).natAbs : ℝ) ≤ p.natAbs + 1 := by exact_mod_cast h1
    rw [hY]
    exact mul_le_mul_of_nonneg_right (by linarith) hlog
  have hdY : 4 * Fintype.card ι * Real.log L ≤ Y := by
    have h1 : 0 ≤ ((p.natAbs : ℝ) + 1) * Real.log L := by positivity
    rw [hY]
    linarith
  have hsum : 2 * Fintype.card ι * Real.log L ≤ δ' / 4 / 2 * (ϱ₁ - 1) := by linarith
  have hrate : ∀ lam : ℝ, lam ≤ δ' / 2 →
      (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam - δ' / 4) * (ϱ₁ - 1) ∧
      ((p - 1).natAbs : ℝ) * Real.log L ≤ (δ' - lam - δ' / 4) * (ϱ₁ - 1) := by
    intro lam hlam
    have h1 : δ' / 4 * (ϱ₁ - 1) ≤ (δ' - lam - δ' / 4) * (ϱ₁ - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hS := layerSumConst_nonneg (Fintype.card ι) L (δ' / 4)
  obtain ⟨G1, hG1⟩ : ∃ r : ℝ, r = B * (L : ℝ) ^ (p - 1).natAbs *
      Real.exp ((2 * (δ' / 2) + δ' / 4) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ' / 4) := ⟨_, rfl⟩
  obtain ⟨Cp, hCp⟩ : ∃ r : ℝ, r = B * (L : ℝ) ^ p.natAbs *
      Real.exp ((2 * (δ' / 2) + δ' / 4) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ' / 4) := ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ r : ℝ, r = ε₁ + 2 * Fintype.card ι * ε₁ ^ 2 * (L : ℝ) ^ 4 := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ r : ℝ, r = Fintype.card ι * ε₁ * (L : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ r : ℝ, r = (L : ℝ) ^ (p + 2).natAbs *
      Real.exp ((p + 2).natAbs * (Real.log L / (ϱ₁ - 1)) + δ' / 2) := ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ r : ℝ, r = (L : ℝ) ^ (p + 1).natAbs *
      Real.exp ((p + 1).natAbs * (Real.log L / (ϱ₁ - 1)) + δ' / 2) := ⟨_, rfl⟩
  obtain ⟨ea, hea⟩ : ∃ r : ℝ, r = a * (Fintype.card κ : ℝ) ^ 3 *
      Real.exp (2 * (δ' / 2) * Fintype.card ι) := ⟨_, rfl⟩
  have hG10 : 0 ≤ G1 := by rw [hG1]; positivity
  have hCp0 : 0 ≤ Cp := by rw [hCp]; positivity
  have hP10 : 0 ≤ P1 := by rw [hP1]; positivity
  have hP20 : 0 ≤ P2 := by rw [hP2]; positivity
  have hK20 : 0 ≤ K2 := by rw [hK2]; positivity
  have hK10 : 0 ≤ K1 := by rw [hK1]; positivity
  have hea0 : 0 ≤ ea := by rw [hea]; positivity
  refine ⟨G1 * (1 + (P1 * K2 + P2 * (K1 + K1 ^ 2) + ea) * Cp), δ', ϱ₁, δ₀, ε₁, ν₀,
    by positivity, hδ', hϱ1, hδ₀, hε₁, fun n _ k Ω hgeom hn hsep o ho ho' U M δ hM hδ hδδ hQ ε
      hε0 hε hU hdiv lam hlam hlam' c₀ t A A₁ hA hA₁ ht hdt hΔ ν x μ ↦ ?_⟩
  have hsep0 : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hm₀ (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hBu : IsUnit (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a) := by
    open scoped ComplexOrder in
    exact (isHermitian_multiscaleOperator.posDef_of_sum_mul_norm_sq_le
      (Γ := fun b : (ι → ZMod n) × κ ↦ γ / layerScale L k Ω b.1 ^ 2)
      (fun b ↦ div_pos hγ (pow_pos (layerScale_pos hgeom.one_le b.1) 2))
      (sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperator_mulVec hgeom.one_le hgeom.nested
        hgeom.block ha.le hQ.cell)).isUnit
  have hx := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  have hr := hrate lam hlam'
  have h := norm_euclideanField_torusDiffMatrix_covariantStep_inv_mulVec_le_of_cells hgeom hϱ1
    hsep hε0 hU hdiv hQ.supp hQ.norm_apply_le ha.le hBu hB
    (fun c hc f m₀ hf hm' z ↦ (hS1 n k Ω hgeom hn hsep0 o ho ho' U M δ hM hδ hδδ hQ ε hε0 hε hU
      c hc f m₀ hf hm' z).1)
    (fun c hc f m₀ hf hm' z μ' ↦ (hS1 n k Ω hgeom hn hsep0 o ho ho' U M δ hM hδ hδδ hQ ε hε0 hε
      hU c hc f m₀ hf hm' z).2 μ')
    p hlam (b := δ' / 4) (by positivity) hr.1 hr.2 hsum c₀ t hA hA₁ ht hdt hΔ ν x μ
  refine h.trans (key A A₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hA₁ (by positivity) ?_
    (by positivity) ?_ (by positivity) ?_ (by positivity) ?_ (by positivity) ?_ (by positivity) ?_
    (by positivity) ?_ (zpow_nonneg hx.le _) (Real.exp_pos _).le)
  · rw [hG1]
    gcongr
  · rw [hP1]
    gcongr
  · rw [hK2]
    gcongr
  · rw [hP2]
    gcongr
  · rw [hK1]
    gcongr
  · rw [hCp]
    gcongr
  · rw [hea]
    gcongr

/-- **Joint example of the premises of the Schauder step at every geometry**
(`exists_norm_torusDiffMatrix_covariantStep_inv_cellKernel_le_of_plaquette`). Exercises: (i)
PREMISE SATISFIABILITY only. For every `L ≥ 2`, `a > 0` and `p`, with the constants of that theorem
at the cell lower bound `γ = cellBound d (1/2) a 0 > 0` of the flat axial cell sum, every premise
holds together on every torus `(ℤ/n)^ι` with `n ≥ ν₀`, and the theorem is applied there: the
geometry of depth `0` (the cells are the sites, the separation is vacuous), the colour space
`ℂ^1`, the flat field (both scale conditions at `ε = 0`), its axial transports (an averaging kernel
within `0`; `isCellAverage_layerCellSumMatrix_one`), `λ = 0`, `c₀ = x`, and the source `t = 0` with
`A = A₁ = 0`. Nothing is claimed about the conclusion, which reads `0 ≤ 0` here: at depth `0` the
premise `Dᴴ D G′ t = t` forces `t = 0`. Not exercised: a curved field, a coarse geometry, a nonzero
source on the range of the Landau projection. -/
theorem exists_norm_covariantStep_inv_cellKernel_le_flat [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (p : ℤ) :
    ∃ C : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n], ν₀ ≤ n →
      ∀ (ν : ι) (x : ι → ZMod n) (μ : ι),
      ‖euclideanField (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) *ᵥ
        (covariantStep (Pi.single · 1) 1 ν *ᵥ
          ((multiscaleOperator L 0 (fun _ ↦ (univ : Finset (ι → ZMod n))) 1
            (cellKernelMatrix L 0 (fun _ ↦ (univ : Finset (ι → ZMod n)))
              (fun _ y ↦ ((layerTransport (univ : Finset ι).toList L 0
                (fun _ ↦ (univ : Finset (ι → ZMod n))) 1 y :
                  unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) :
                  EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))) a)⁻¹ *ᵥ 0))) (x, μ)‖ ≤
        C * (0 + 0) * layerScale L 0 (fun _ ↦ (univ : Finset (ι → ZMod n))) x ^ p *
          Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) 0 (fun _ ↦ (univ : Finset (ι → ZMod n)))
              x x)) := by
  obtain ⟨C, δ', ϱ₀, δ₀, ε₁, ν₀, hC, hδ', hϱ₀, hδ₀, hε₁, H⟩ :=
    exists_norm_torusDiffMatrix_covariantStep_inv_cellKernel_le_of_plaquette ι Unit hL ha
      (cellBound_one_pos (ι := ι) ha) p
  refine ⟨C, ν₀, hC, fun n _ hn ν x μ ↦ ?_⟩
  have hgeom : IsMultiscaleGeometry L 0 (fun _ ↦ (univ : Finset (ι → ZMod n))) :=
    ⟨by omega, by simp, fun _ _ _ ↦ Finset.Subset.refl _, fun _ _ _ _ y _ _ ↦ mem_univ y⟩
  have hn' : ν₀ * L ^ 0 ≤ n := by simpa using hn
  have hz0 : ∀ y : ι → ZMod n, euclideanField (0 : (ι → ZMod n) × Unit → ℂ) y = 0 := fun y ↦ by
    ext i
    simp [euclideanField]
  have hz1 : ∀ l : (ι → ZMod n) × ι,
      euclideanField (0 : ((ι → ZMod n) × ι) × Unit → ℂ) l = 0 := fun l ↦ by
    ext i
    simp [euclideanField]
  have hdiv0 : ∀ l : LatticeLink (ι → ZMod n) ι, plaquetteDivergence (Pi.single · 1) 1
      (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) l = 0 := fun l ↦ by
    simp [plaquetteDivergence_apply, squareHolonomy]
  exact H n 0 (fun _ ↦ univ) hgeom hn' (fun j _ hjk ↦ absurd hjk (Nat.not_lt_zero j))
    (univ : Finset ι).toList (nodup_toList _) (fun μ' ↦ mem_toList.2 (mem_univ μ')) 1 _ 0
    isAveragingKernel_layerTransport le_rfl hδ₀.le
    (isCellAverage_layerCellSumMatrix_one hgeom ha.le) 0 le_rfl hε₁.le
    (fun pl ↦ by rw [norm_plaquetteHolonomy_one_sub_one]; simp)
    (fun l ↦ by rw [hdiv0 l]; simp) 0 le_rfl (by positivity) x 0 0 0 le_rfl le_rfl
    (fun y ↦ by rw [hz0 y]; simp) (fun y μ' ↦ by rw [mulVec_zero, hz1 (y, μ')]; simp)
    (by rw [mulVec_zero, mulVec_zero]) ν x μ

end Class

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

section Frame

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **The Schauder step on the range of the Landau projection, at every uniformly averaging frame
family** (the second covariant differences of the scalar Green function, T. Bałaban, CMP 99
(1985), 389; no Hölder norm of the source is read). If `Φ` is uniformly averaging at
`(M₀, a, γ, ε₁, ϱ, C₀)` with `γ, ε₁ > 0`, `C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then for `L ≥ 2`,
`a > 0` and every integer `p` there are `C ≥ 0`, `λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀` such that on
every torus with `M₀ ≤ L N`, `ν₀ ≤ N`, for every geometry separated by `ϱ₀`, axial order, contour
choice and field whose plaquettes are within `ε ℓ(p)^{-2}` of `1` (read through `φ`) and whose
represented field `ρ ∘ φ ∘ U` has `‖(D⋆ ∂)(l)‖ ≤ ε ℓ(l)^{-3}`, `ε ≤ ε₂`: for every rate
`0 ≤ λ ≤ λ₀`, corner `c₀` and source `s` with `‖s(y)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}` and
`‖(∇_μ s)(y)‖ ≤ A₁ ℓ(y)^{p-1} e^{-λ D(y, c₀)}`, the field `t = R s` (`R` the Landau projection on
the whole torus, of the represented field and the kernel of `Φ`) has
`‖(∇_μ ∇_ν G′ t)(x)‖ ≤ C (A + A₁) ℓ(x)^p e^{-λ D(x, c₀)}`, `G′` the inverse of the multiscale
operator. Proof: `Dᴴ D G′ t = t` by
`Multiscale.conjTranspose_torusDiffMatrix_mul_self_mulVec_inv_mulVec_landau` (`G′` invertible by
the cell coercivity, `Q′ G′² Q′ᴴ` by
`IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq`);
`t = s - (1 - R) s` has `‖t(y)‖ ≤ (1 + C₂) A ℓ(y)^p e^{-λ D(y, c₀)}` and
`‖(∇_μ t)(y)‖ ≤ (A₁ + C₂ A) ℓ(y)^{p-1} e^{-λ D(y, c₀)}` by
`IsUniformAveragingFrame.exists_norm_one_sub_multiscaleLandauProjection_zpow_le`; then
`Multiscale.exists_norm_torusDiffMatrix_covariantStep_inv_cellKernel_le_of_plaquette` at the
represented field, with the small-field parameter `(Cρ + 1) ε`. -/
theorem IsUniformAveragingFrame.exists_norm_torusDiffMatrix_covariantStep_inv_landau_le [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (p : ℤ) :
    ∃ C lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖plaquetteDivergence (Pi.single · 1) 1 (fun l ↦ ρ (φ (U l))) l‖ ≤
          ε / layerScale L k Ω l.site ^ 3) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (s : (ι → ZMod (towerSize L N K)) × κ → ℂ)
        (A A₁ : ℝ), 0 ≤ A → 0 ≤ A₁ →
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      (∀ y μ, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ s) (y, μ)‖ ≤
        A₁ * layerScale L k Ω y ^ (p - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ (ν : ι) (x : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          (covariantStep (Pi.single · 1) (fun l ↦ ρ (φ (U l))) ν *ᵥ
            ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
              fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                (multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                    fun y ↦ s y.1) ⟨q, mem_univ _⟩))) (x, μ)‖ ≤
        C * (A + A₁) * layerScale L k Ω x ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  obtain ⟨Cs, δ', ϱs, δ₀, εs, νs, hCs, hδ', -, hδ₀, hεs, HS⟩ :=
    exists_norm_torusDiffMatrix_covariantStep_inv_cellKernel_le_of_plaquette ι κ hL ha hγ p
  obtain ⟨C₂, lam₂, ϱ₂, e₂, ν₂, hC₂, hlam₂, he₂, H2⟩ :=
    hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha p
  obtain ⟨B₃, β, ϱ₃, ε₃, -, -, hε₃, hK⟩ :=
    hΦ.exists_isUnit_and_norm_inv_cornerGreenSq hγ hε₁ hC₀ hCρ hρ hL ha
  have hL0 : 0 < L := by omega
  have key : ∀ A A₁ Z E : ℝ, 0 ≤ A → 0 ≤ A₁ → 0 ≤ Z → 0 ≤ E →
      Cs * ((1 + C₂) * A + (A₁ + C₂ * A)) * Z * E ≤ Cs * (1 + 2 * C₂) * (A + A₁) * Z * E := by
    intro A A₁ Z E hA hA₁ hZ hE
    have h1 : (1 + C₂) * A + (A₁ + C₂ * A) ≤ (1 + 2 * C₂) * (A + A₁) := by
      nlinarith [mul_nonneg hC₂ hA₁]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 hCs) hZ) hE).trans_eq (by ring)
  refine ⟨Cs * (1 + 2 * C₂), min (δ' / 2) lam₂, max (max ϱ ϱs) (max ϱ₂ ϱ₃),
    min (min ε₁ e₂) (min ε₃ (min (εs / (Cρ + 1)) (δ₀ / (C₀ + 1)))), max νs ν₂,
    by positivity, lt_min (half_pos hδ') hlam₂, by positivity,
    fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε hU hdiv lam hlam hlamle c₀ s A A₁
      hA hA₁ hs hds ν x μ ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ max (max ϱ ϱs) (max ϱ₂ ϱ₃)) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
  have hεa : ε ≤ ε₁ := hεε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεb : ε ≤ e₂ := hεε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεc : ε ≤ ε₃ := hεε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεd : (Cρ + 1) * ε ≤ εs := (le_div_iff₀' (by positivity)).1
    (hεε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hεe : C₀ * ε ≤ δ₀ :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans
      ((le_div_iff₀' (by positivity)).1
        (hεε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  obtain ⟨hMk, hQ⟩ := hΦ N K k Ω hgeom hkK hM₀
    (hsep' ((le_max_left _ _).trans (le_max_left _ _))) o ho ho' F hF U ε hε hεa hU
  have hνk : νs * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq]
    calc νs * L ^ k ≤ N * L ^ K :=
          Nat.mul_le_mul ((le_max_left _ _).trans hν) (Nat.pow_le_pow_right hL0 hkK)
      _ = L ^ K * N := Nat.mul_comm _ _
  have hUρ : ∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) pl : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          (Cρ + 1) * ε / layerScale L k Ω pl.site ^ 2 := by
    intro pl
    have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) pl =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U pl)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
    have hℓ := pow_pos (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le pl.site) 2
    rw [he]
    calc _ ≤ Cρ * ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ := hρ _
      _ ≤ Cρ * (ε / layerScale L k Ω pl.site ^ 2) := mul_le_mul_of_nonneg_left (hU pl) hCρ
      _ ≤ (Cρ + 1) * ε / layerScale L k Ω pl.site ^ 2 := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (div_nonneg hε hℓ.le)
  have hdiv' : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖plaquetteDivergence (Pi.single · 1) 1 (fun l ↦ ρ (φ (U l))) l‖ ≤
        (Cρ + 1) * ε / layerScale L k Ω l.site ^ 3 := fun l ↦
    (hdiv l).trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left hε
      (le_add_of_nonneg_left hCρ)) (pow_pos (layerScale_pos hgeom.one_le l.site) 3).le)
  have hBu : IsUnit (multiscaleOperatorOn univ L k Ω (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a) := by
    open scoped ComplexOrder in
    exact (posDef_multiscaleOperatorOn_of_isCellAverage hgeom ha.le hγ hQ univ).isUnit
  have hKu := (hK N K k Ω hgeom hkK hM₀ (hsep' ((le_max_right _ _).trans (le_max_right _ _)))
    o ho ho' F hF U ε hε hεc hU univ (fun x _ ↦ mem_univ x)).1
  have hΔ := conjTranspose_torusDiffMatrix_mul_self_mulVec_inv_mulVec_landau hgeom hQ.supp hBu hKu
    (fun y ↦ s y.1)
  have h2 := H2 N K k Ω hgeom hkK hM₀ ((le_max_right _ _).trans hν)
    (hsep' ((le_max_left _ _).trans (le_max_right _ _))) o ho ho' F hF U ε hε hεb hU lam hlam
    (hlamle.trans (min_le_right _ _)) c₀ s A hs
  generalize multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
    (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a = R at hΔ h2 ⊢
  have hP : ∀ q : (ι → ZMod (towerSize L N K)) × κ, (R *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩ =
      s q - ((1 - R) *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩ := fun q ↦ by
    simp only [sub_mulVec, one_mulVec, Pi.sub_apply, sub_sub_cancel]
  refine (HS (towerSize L N K) k Ω hgeom hνk
    (hsep' ((le_max_right _ _).trans (le_max_left _ _))) o ho ho' (fun l ↦ ρ (φ (U l)))
    (fun c z ↦ Φ N K F U (layer k Ω c) z) (C₀ * ε) hMk (by positivity) hεe hQ ((Cρ + 1) * ε)
    (by positivity) hεd hUρ hdiv' lam hlam (hlamle.trans (min_le_left _ _)) c₀
    (fun q ↦ (R *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩) ((1 + C₂) * A) (A₁ + C₂ * A)
    (by positivity) (by positivity) (fun y ↦ ?_) (fun y μ' ↦ ?_) hΔ ν x μ).trans
    (key A A₁ _ _ hA hA₁ (zpow_nonneg (layerScale_pos hgeom.one_le x).le _) (Real.exp_pos _).le)
  · have he : euclideanField (fun q ↦ (R *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩) y =
        euclideanField s y -
          euclideanField (fun q ↦ ((1 - R) *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩) y := by
      ext i
      exact hP (y, i)
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add (hs y) (h2 y).1).trans_eq (by ring))
  · have ht' : (fun q ↦ (R *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩) =
        s - fun q ↦ ((1 - R) *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩ := funext hP
    have he : ∀ u v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        euclideanField (u - v) (y, μ') = euclideanField u (y, μ') - euclideanField v (y, μ') :=
      fun u v ↦ by
        ext i
        rfl
    rw [ht', mulVec_sub, he]
    exact (norm_sub_le _ _).trans ((add_le_add (hds y μ') ((h2 y).2 μ')).trans_eq (by ring))

/-- **The covariant differences of the adjoint gauge defect `D 𝒲ᴴ = D R G′ (H D)ᴴ` in weighted
sup norms, `X_q → X_{q-2}`, at every uniformly averaging frame family of the adjoint
representation** (the gradient form of
`IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_zpow_le`; T. Bałaban, CMP 99 (1985),
389, pp. 418–419; here on the whole torus). Under the same premises, for every integer `q` there
are `C ≥ 0`, `λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀` such that every `1`-form with
`‖a(x, μ)‖ ≤ A ℓ(x)^q e^{-λ D(x, c₀)}` on every link has
`‖(D 𝒲ᴴ a)(z, μ)‖ ≤ C ε_J A ℓ(z)^{q-2} e^{-λ D(z, c₀)}`, `0 ≤ λ ≤ λ₀`. VALUE norms of `a` only; the
columns of `H D` are read entry by entry. Proof: as the value form, with
`Multiscale.norm_euclideanField_torusDiffMatrix_projection_conjTranspose_le_of_cells` in the place
of the value bound, the covariant differences of `G′` from the second conjunct of
`exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette` and those of `1 - R` on `Y_{q-1}`
from the second conjunct of
`IsUniformAveragingFrame.exists_norm_one_sub_multiscaleLandauProjection_zpow_le`. -/
theorem IsUniformAveragingFrame.exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le
    [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (q : ℤ) :
    ∃ C lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (fun l ↦ φ (U l)) l‖ ≤ εJ / layerScale L k Ω l.site ^ 3) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (a' : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (A : ℝ),
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField a' l‖ ≤
        A * layerScale L k Ω l.1 ^ q *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
      ∀ (z : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
        fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                  torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                    a')) y.1) ⟨w, mem_univ _⟩) (z, μ)‖ ≤
        C * εJ * A * layerScale L k Ω z ^ (q - 2) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  classical
  obtain ⟨Cρ, hCρdef⟩ : ∃ Cρ : ℝ, Cρ = 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ :=
    ⟨_, rfl⟩
  have hCρ : 0 ≤ Cρ := by
    rw [hCρdef]
    positivity
  have hρ : ∀ u : unitary B, ‖(selfAdjoint.adjointColour b τ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : B) - 1‖ := fun u ↦ by
    rw [hCρdef]
    exact selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u
  obtain ⟨C₇, lam₇, ϱ₇, ε₇, ν₇, hC₇, hlam₇, hε₇, H7⟩ :=
    hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha (q - 1)
  obtain ⟨B₁, δ', ϱ₁, δ₀, ε₁', ν₁, hB₁, hδ', hδ₀, hε₁', hS1⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ ϱ₀ : ℝ, ϱ₀ = max (max ϱ₇ ϱ₁)
      (max ϱ (2 + (2 * (q - 3).natAbs + 16 * Fintype.card ι) * Real.log L / δ')) := ⟨_, rfl⟩
  obtain ⟨lam₀, hlam₀⟩ : ∃ lam₀ : ℝ, lam₀ = min lam₇ (δ' / 4) := ⟨_, rfl⟩
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1R
  have hϱ₇ϱ₀ : ϱ₇ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hϱ₁ϱ₀ : ϱ₁ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hϱϱ₀ : ϱ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hϱr : 2 + (2 * (q - 3).natAbs + 16 * Fintype.card ι) * Real.log L / δ' ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hX0 : 0 ≤ (2 * (q - 3).natAbs + 16 * Fintype.card ι) * Real.log L / δ' := by positivity
  have hϱ₀1 : 1 < ϱ₀ := by linarith
  have hX : (2 * (q - 3).natAbs + 16 * Fintype.card ι) * Real.log L ≤ (ϱ₀ - 1) * δ' :=
    (div_le_iff₀ hδ').1 (by linarith)
  have hlam₀δ : lam₀ ≤ δ' / 4 := by
    rw [hlam₀]
    exact min_le_right _ _
  have hlam₀₇ : lam₀ ≤ lam₇ := by
    rw [hlam₀]
    exact min_le_left _ _
  have hlam₀0 : 0 < lam₀ := by
    rw [hlam₀]
    exact lt_min hlam₇ (by positivity)
  have hm : 0 ≤ (δ' / 4 - lam₀) * (ϱ₀ - 1) := mul_nonneg (by linarith) (by linarith)
  have hpl : 0 ≤ ((q - 3).natAbs : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hrate : ((q - 3).natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - δ' / 4) * (ϱ₀ - 1) := by
    nlinarith only [hX, hm, hdl]
  have hsum : 2 * Fintype.card ι * Real.log L ≤ δ' / 4 / 2 * (ϱ₀ - 1) := by
    nlinarith only [hX, hpl]
  have hS := layerSumConst_nonneg (Fintype.card ι) L (δ' / 4)
  refine ⟨(1 + C₇) * (B₁ * (L : ℝ) ^ (q - 3).natAbs *
      Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) * layerSumConst (Fintype.card ι) L (δ' / 4)) *
      (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 *
        (2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2) * (L : ℝ) ^ (q - 1).natAbs *
        Real.exp ((q - 1).natAbs * (Real.log L / (ϱ₀ - 1)) + lam₀)), lam₀, ϱ₀,
      min (min ε₁ ε₇) (min (ε₁' / (Cρ + 1)) (δ₀ / (C₀ + 1))), max ν₇ ν₁, by positivity,
      hlam₀0, by positivity, fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε hU
        εJ hεJ hJ lam hlam hlamle c₀ a' A ha' z μ ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ ϱ₀) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
  have hεa : ε ≤ ε₁ := hεε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεb : ε ≤ ε₇ := hεε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεc : Cρ * ε ≤ ε₁' :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans
      ((le_div_iff₀' (by positivity)).1
        (hεε.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hεd : C₀ * ε ≤ δ₀ :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans
      ((le_div_iff₀' (by positivity)).1
        (hεε.trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hL0 : 0 < L := by omega
  obtain ⟨hMk, hQ⟩ := hΦ N K k Ω hgeom hkK hM₀ (hsep' hϱϱ₀) o ho ho' F hF U ε hε hεa hU
  have hνk : ν₁ * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq]
    calc ν₁ * L ^ k ≤ N * L ^ K :=
          Nat.mul_le_mul ((le_max_right ν₇ ν₁).trans hν) (Nat.pow_le_pow_right hL0 hkK)
      _ = L ^ K * N := Nat.mul_comm _ _
  have hUρ : ∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) pl : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          Cρ * ε / layerScale L k Ω pl.site ^ 2 := by
    intro pl
    have he : plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) pl =
        selfAdjoint.adjointColour b τ hτ hb (φ (plaquetteHolonomy (Pi.single · 1) U pl)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ ((selfAdjoint.adjointColour b τ hτ hb).comp φ) _ _).symm
    rw [he]
    calc _ ≤ Cρ * ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ :=
          hρ _
      _ ≤ Cρ * (ε / layerScale L k Ω pl.site ^ 2) := mul_le_mul_of_nonneg_left (hU pl) hCρ
      _ = Cρ * ε / layerScale L k Ω pl.site ^ 2 := by ring
  have hG := hS1 (towerSize L N K) k Ω hgeom hνk (hsep' hϱ₁ϱ₀) o ho ho'
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
    (fun c z ↦ Φ N K F U (layer k Ω c) z) (C₀ * ε) hMk (by positivity) hεd hQ (Cρ * ε)
    (by positivity) hεc hUρ
  have hq : q - 1 - 1 = q - 2 := by ring
  have hP := fun (t : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ) ht y μ' ↦
    ((H7 N K k Ω hgeom hkK hM₀ ((le_max_left ν₇ ν₁).trans hν) (hsep' hϱ₇ϱ₀) o ho ho' F hF U ε hε
      hεb hU lam hlam (hlamle.trans hlam₀₇) c₀ t A' ht y).2 μ').trans_eq (by rw [hq])
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (ha' (z, Classical.arbitrary ι))
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos (layerScale_pos hL0 z) q)
      (Real.exp_pos _))
  have hE₀ : 0 ≤ 2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2 * εJ := by positivity
  have hK := fun j y ↦ layerScale_mul_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le b hτ
    hτs hb proj hproj hgeom hϱ₀1.le hsep hεJ (fun l ↦ φ (U l)) hJ j y
  have hW := norm_euclideanField_torusDiffMatrix_projection_conjTranspose_le_of_cells
    hgeom hϱ₀1 hsep (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
    ((multiscaleOperator L k Ω
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹) hB₁
    (fun c hc f m₀ h1 h2 x ↦ (hG c hc f m₀ h1 h2 x).1)
    (fun c hc f m₀ h1 h2 x μ' ↦ (hG c hc f m₀ h1 h2 x).2 μ')
    (torusHessianMatrix b τ (fun l ↦ φ (U l)) *
      torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) hE₀ hK
    (multiscaleLandauProjection univ L k Ω
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)
    q hlam hlamle (by positivity) hC₇ hrate hsum c₀ hP a' hA ha' z μ
  refine hW.trans_eq ?_
  ring

/-- **Witness of the hypotheses of
`IsUniformAveragingFrame.exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le`, jointly**:
at the contour frames of the tower for the adjoint representation
(`exists_isUniformAveragingFrame_contourFrame`, with the linear bound
`selfAdjoint.norm_adjointColour_sub_one_le_mul_norm`), the constant domains, the flat field
(plaquettes at `1`, current `0`: every `ε_J ≥ 0` is admissible) and every `1`-form in `X_q`, all the
hypotheses hold together, for every depth `k`, ordering `o` and contour family `F`; the conclusion
is stated.
Exercises: (i) premise satisfiability only. At the flat field the background is critical and the
bound is not exercised; the smallness of `ε`, `ε_J` and the separation are regime-dependent. -/
theorem exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le_contourFrame_const_univ
    [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z)) [Nonempty ι] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) (q : ℤ) :
    ∃ (C lam₀ : ℝ) (ν₀ : ℕ), 0 ≤ C ∧ 0 < lam₀ ∧
      ∀ (N : ℕ) [NeZero N], ν₀ ≤ N → ∀ (k : ℕ) (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ εJ : ℝ, 0 ≤ εJ → ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N k)) (a' : ((ι → ZMod (towerSize L N k)) × ι) × κ → ℂ) (A : ℝ),
      (∀ l : (ι → ZMod (towerSize L N k)) × ι, ‖euclideanField a' l‖ ≤
        A * layerScale L k (fun _ ↦ univ) l.1 ^ q *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) l.1 c₀))) →
      ∀ (z : ι → ZMod (towerSize L N k)) (μ : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) *ᵥ
        fun w : (ι → ZMod (towerSize L N k)) × κ ↦
          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
            (cellKernelMatrix L k (fun _ ↦ univ) (fun c z ↦ contourFrame _ L N k F
              (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
              (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
            fun y ↦ ((multiscaleOperator L k (fun _ ↦ univ)
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
              (cellKernelMatrix L k (fun _ ↦ univ) (fun c z ↦ contourFrame _ L N k F
                (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *ᵥ
              ((torusHessianMatrix b τ
                  (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                  ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)))ᴴ *ᵥ a')) y.1)
            ⟨w, mem_univ _⟩) (z, μ)‖ ≤
        C * εJ * A * layerScale L k (fun _ ↦ univ) z ^ (q - 2) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) z c₀)) := by
  have hCρ : (0 : ℝ) ≤ 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ := by positivity
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) (selfAdjoint.adjointColour b τ hτ hb)
      hCρ (fun u ↦ selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u) hL ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C, lam₀, ϱ₀, ε₂, ν₀, hC0, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le b hτ hτs hb proj hproj hγ hε₀
      hC hL ha q
  refine ⟨C, lam₀, ν₀, hC0, hlam₀, fun N _ hN k o ho ho' F hF εJ hεJ lam hlam hlamle c₀ a' A ha'
    z μ ↦ ?_⟩
  have hL1 : 1 ≤ L := by omega
  have hLn : L ^ k ∣ towerSize L N k := ⟨N, towerSize_eq k⟩
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn ϱ₀
  have h1 : (fun l ↦ (MonoidHom.id (unitary B))
      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) = 1 := rfl
  have hJ : ∀ l : LatticeLink (ι → ZMod (towerSize L N k)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k))) proj 1
        (fun l ↦ (MonoidHom.id (unitary B))
          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) l‖ ≤
        εJ / layerScale L k (fun _ ↦ univ) l.site ^ 3 := fun l ↦ by
    rw [h1, current_one, norm_zero]
    exact div_nonneg hεJ (pow_nonneg (layerScale_pos hL1 _).le 3)
  exact H N k k (fun _ ↦ univ) hgeom le_rfl (Nat.zero_le _) hN hsep o ho ho' F hF 1 0 le_rfl
    hε₂.le (fun pl ↦ by simp [plaquetteHolonomy, squareHolonomy]) εJ hεJ hJ lam hlam hlamle c₀ a'
    A ha' z μ

/-- **The covariant differences of the contraction `D Θ`, `Θ = 𝒲ᴴ A - 𝒲ᴴ G 𝒲`, in weighted sup
norms, `Y_p → X_{p-1}`, at every uniformly averaging frame family of the adjoint representation,
for every map `G` of `1`-forms on the bonds with the cell-weighted bounds** (the gradient form of
`IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_zpow_le`; T. Bałaban, CMP 99 (1985), 389,
pp. 418–419; here on the whole torus). REDUCTION on the bound of `G`, as the value form. Under the
same premises, for every integer `p` there are `C₁, C₂ ≥ 0`, `λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀`
(the constants of the value form) such that for every such `G` at a rate `0 ≤ r₀ ≤ λ₀` every
source with `‖s(y)‖ ≤ A ℓ(y)^p e^{-r₀ D(y, c₀)}` has
`‖(D Θ s)(z, μ)‖ ≤ (C₁ ε_J + C₂ ε_J² e^{2 r₀ d} C_G) A ℓ(z)^{p-1} e^{-r₀ D(z, c₀)}`. VALUE norms
of `s` only. Proof: as the value form, with
`Multiscale.norm_torusDiffMatrix_projection_conjTranspose_diff_sub_le_of_cells` in the place of the
value bound, the covariant differences of `G′` from the second conjunct of
`exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette` and those of `1 - R` on `Y_p` from
the second conjunct of
`IsUniformAveragingFrame.exists_norm_one_sub_multiscaleLandauProjection_zpow_le` (the same constant
as its first). -/
theorem IsUniformAveragingFrame.exists_norm_torusDiffMatrix_gaugeDefect_sub_zpow_le
    [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (p : ℤ) :
    ∃ C₁ C₂ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (fun l ↦ φ (U l)) l‖ ≤ εJ / layerScale L k Ω l.site ^ 3) →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (Tm : Matrix (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)
          (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) ℂ) (CG r₀ : ℝ),
      0 ≤ CG → 0 ≤ r₀ → r₀ ≤ lam₀ →
      (∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (B r₁ : ℝ), r₀ ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ f ⟨l', Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
            B * layerScale L k Ω z ^ (p - 1) *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω z) c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ (Tm *ᵥ f) ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
            CG * B * layerScale L k Ω x ^ (p - 1 + 2) *
              Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) c₀))) →
      ∀ (s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ (z : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
        fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
                    ((multiscaleOperator L k Ω
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                      fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                        (multiscaleLandauProjection univ L k Ω
                            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                              fun y ↦ s y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  fun l' ↦ (Tm *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                    ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) *ᵥ
                      ((multiscaleOperator L k Ω
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                        fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                          (multiscaleLandauProjection univ L k Ω
                              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                                fun y ↦ s y.1) ⟨q, mem_univ _⟩)) j.1)
                    ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) (z, μ)‖ ≤
        (C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) * A *
          layerScale L k Ω z ^ (p - 1) *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  classical
  obtain ⟨Cρ, hCρdef⟩ : ∃ Cρ : ℝ, Cρ = 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ :=
    ⟨_, rfl⟩
  have hCρ : 0 ≤ Cρ := by
    rw [hCρdef]
    positivity
  have hρ : ∀ u : unitary B, ‖(selfAdjoint.adjointColour b τ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : B) - 1‖ := fun u ↦ by
    rw [hCρdef]
    exact selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u
  obtain ⟨C₇, lam₇, ϱ₇, ε₇, ν₇, hC₇, hlam₇, hε₇, H7⟩ :=
    hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha p
  obtain ⟨B₁, δ', ϱ₁, δ₀, ε₁', ν₁, hB₁, hδ', hδ₀, hε₁', hS1⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ ϱ₀ : ℝ, ϱ₀ = max (max ϱ₇ ϱ₁)
      (max ϱ (2 + (2 * (p.natAbs + 2) + 16 * Fintype.card ι) * Real.log L / δ')) := ⟨_, rfl⟩
  obtain ⟨lam₀, hlam₀⟩ : ∃ lam₀ : ℝ, lam₀ = min lam₇ (δ' / 4) := ⟨_, rfl⟩
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1R
  have hϱ₇ϱ₀ : ϱ₇ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hϱ₁ϱ₀ : ϱ₁ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hϱϱ₀ : ϱ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hϱr : 2 + (2 * (p.natAbs + 2) + 16 * Fintype.card ι) * Real.log L / δ' ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hX0 : 0 ≤ (2 * (p.natAbs + 2) + 16 * Fintype.card ι) * Real.log L / δ' := by positivity
  have hϱ₀1 : 1 < ϱ₀ := by linarith
  have hX : (2 * (p.natAbs + 2) + 16 * Fintype.card ι) * Real.log L ≤ (ϱ₀ - 1) * δ' :=
    (div_le_iff₀ hδ').1 (by linarith)
  have hlam₀δ : lam₀ ≤ δ' / 4 := by
    rw [hlam₀]
    exact min_le_right _ _
  have hlam₀₇ : lam₀ ≤ lam₇ := by
    rw [hlam₀]
    exact min_le_left _ _
  have hlam₀0 : 0 < lam₀ := by
    rw [hlam₀]
    exact lt_min hlam₇ (by positivity)
  have hm : 0 ≤ (δ' / 4 - lam₀) * (ϱ₀ - 1) := mul_nonneg (by linarith) (by linarith)
  have hpl : 0 ≤ (p.natAbs : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hn : (p - 2).natAbs ≤ p.natAbs + 2 := by omega
  have hn' : ((p - 2).natAbs : ℝ) ≤ p.natAbs + 2 := by exact_mod_cast hn
  have hn2 : ((p - 2).natAbs : ℝ) * Real.log L ≤ (p.natAbs + 2) * Real.log L :=
    mul_le_mul_of_nonneg_right hn' hlog
  have hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - δ' / 4) * (ϱ₀ - 1) := by
    nlinarith only [hX, hm, hdl, hlog]
  have hrate₂ : ((p - 2).natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - δ' / 4) * (ϱ₀ - 1) := by
    nlinarith only [hX, hm, hdl, hlog, hn2]
  have hsum : 2 * Fintype.card ι * Real.log L ≤ δ' / 4 / 2 * (ϱ₀ - 1) := by
    nlinarith only [hX, hpl, hlog]
  have hS := layerSumConst_nonneg (Fintype.card ι) L (δ' / 4)
  refine ⟨(B₁ * (L : ℝ) ^ (p - 2).natAbs * Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ' / 4)) *
      (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 *
        (2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2) * (L : ℝ) ^ p.natAbs *
        Real.exp (p.natAbs * (Real.log L / (ϱ₀ - 1)) + lam₀)) *
      (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ' / 4)) * (1 + C₇) ^ 2,
      (B₁ * (L : ℝ) ^ (p - 2).natAbs * Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ' / 4)) *
      (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 *
        (2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2) * (L : ℝ) ^ p.natAbs *
        Real.exp (p.natAbs * (Real.log L / (ϱ₀ - 1)) + lam₀)) *
      (2 * (Fintype.card κ : ℝ) ^ 2 * (2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2) *
        (L : ℝ) ^ p.natAbs * Real.exp (p.natAbs * (Real.log L / (ϱ₀ - 1)) + lam₀) *
        (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δ' / 4))) * (1 + C₇) ^ 2, lam₀, ϱ₀,
      min (min ε₁ ε₇) (min (ε₁' / (Cρ + 1)) (δ₀ / (C₀ + 1))), max ν₇ ν₁, by positivity,
      by positivity, hlam₀0, by positivity, fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε
        hε hεε hU εJ hεJ hJ c₀ Tm CG r₀ hCG hr₀ hr₀l hT s A hs z μ ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ ϱ₀) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
  have hεa : ε ≤ ε₁ := hεε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεb : ε ≤ ε₇ := hεε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεc : Cρ * ε ≤ ε₁' :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans
      ((le_div_iff₀' (by positivity)).1
        (hεε.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hεd : C₀ * ε ≤ δ₀ :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans
      ((le_div_iff₀' (by positivity)).1
        (hεε.trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hL0 : 0 < L := by omega
  obtain ⟨hMk, hQ⟩ := hΦ N K k Ω hgeom hkK hM₀ (hsep' hϱϱ₀) o ho ho' F hF U ε hε hεa hU
  have hνk : ν₁ * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq]
    calc ν₁ * L ^ k ≤ N * L ^ K :=
          Nat.mul_le_mul ((le_max_right ν₇ ν₁).trans hν) (Nat.pow_le_pow_right hL0 hkK)
      _ = L ^ K * N := Nat.mul_comm _ _
  have hUρ : ∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) pl : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          Cρ * ε / layerScale L k Ω pl.site ^ 2 := by
    intro pl
    have he : plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) pl =
        selfAdjoint.adjointColour b τ hτ hb (φ (plaquetteHolonomy (Pi.single · 1) U pl)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ ((selfAdjoint.adjointColour b τ hτ hb).comp φ) _ _).symm
    rw [he]
    calc _ ≤ Cρ * ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ :=
          hρ _
      _ ≤ Cρ * (ε / layerScale L k Ω pl.site ^ 2) := mul_le_mul_of_nonneg_left (hU pl) hCρ
      _ = Cρ * ε / layerScale L k Ω pl.site ^ 2 := by ring
  have hG := hS1 (towerSize L N K) k Ω hgeom hνk (hsep' hϱ₁ϱ₀) o ho ho'
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
    (fun c z ↦ Φ N K F U (layer k Ω c) z) (C₀ * ε) hMk (by positivity) hεd hQ (Cρ * ε)
    (by positivity) hεc hUρ
  have hP := fun (t : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ) ht y ↦
    (H7 N K k Ω hgeom hkK hM₀ ((le_max_left ν₇ ν₁).trans hν) (hsep' hϱ₇ϱ₀) o ho ho' F hF U ε hε
      hεb hU r₀ hr₀ (hr₀l.trans hlam₀₇) c₀ t A' ht y).1
  have hPd := fun (t : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ) ht y μ' ↦
    (H7 N K k Ω hgeom hkK hM₀ ((le_max_left ν₇ ν₁).trans hν) (hsep' hϱ₇ϱ₀) o ho ho' F hF U ε hε
      hεb hU r₀ hr₀ (hr₀l.trans hlam₀₇) c₀ t A' ht y).2 μ'
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hs z)
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos (layerScale_pos hL0 z) p)
      (Real.exp_pos _))
  have hE₀ : 0 ≤ 2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2 * εJ := by positivity
  have hK := fun j y ↦ layerScale_mul_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le b hτ
    hτs hb proj hproj hgeom hϱ₀1.le hsep hεJ (fun l ↦ φ (U l)) hJ j y
  have hGop : ∀ (a' : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (A' : ℝ), 0 ≤ A' →
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField a' l‖ ≤
        A' * layerScale L k Ω l.1 ^ (p - 1) *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
      ∀ l : (ι → ZMod (towerSize L N K)) × ι,
        ‖euclideanField (fun l' ↦ (Tm *ᵥ
          fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦ a' j.1)
          ⟨l', Or.inl (mem_univ _)⟩) l‖ ≤
        Real.exp ((r₀ + r₀) * Fintype.card ι) * CG * A' * layerScale L k Ω l.1 ^ (p + 1) *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀)) := by
    intro a' A' hA' ha' l
    have h := norm_euclideanField_bondOn_mulVec_le_of_layerCorner hgeom Tm (p - 1) hCG hr₀ c₀
      hT a' hA' le_rfl ha' l.1 l.2
    have e : p - 1 + 2 = p + 1 := by ring
    rw [e] at h
    exact h
  have hΘ := norm_torusDiffMatrix_projection_conjTranspose_diff_sub_le_of_cells
    hgeom hϱ₀1 hsep (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
    ((multiscaleOperator L k Ω
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹) hB₁
    (fun c hc f m₀ h1 h2 x ↦ (hG c hc f m₀ h1 h2 x).1)
    (fun c hc f m₀ h1 h2 x ↦ (hG c hc f m₀ h1 h2 x).2)
    (torusHessianMatrix b τ (fun l ↦ φ (U l)) *
      torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) hE₀ hK
    (multiscaleLandauProjection univ L k Ω
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)
    p hr₀ hr₀l (by positivity) hC₇ hC₇ hrate hrate₂ hsum c₀ hP hPd
    (fun (a' : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
      (l' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
        (Tm *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦ a' j.1)
          ⟨l', Or.inl (mem_univ _)⟩)
    (mul_nonneg (Real.exp_pos _).le hCG) hGop s hA hs z μ
  refine hΘ.trans_eq ?_
  ring

/-- **The covariant differences of the solutions of `t = s + Θ t` in weighted sup norms, at
every uniformly averaging frame family of the adjoint representation** (`Θ = 𝒲ᴴ A - 𝒲ᴴ G 𝒲` with
the objects and the reduction on the bound of `G` of
`IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub`; T. Bałaban, CMP 99
(1985), 389, pp. 418–419; here on the whole torus). There are `C₁, C₂ ≥ 0`, `λ₀ > 0`, `ϱ₀`,
`ε₂ > 0` and `ν₀` such that, if `θ = C₁ ε_J + C₂ ε_J² e^{2 r₀ d} C_G ≤ 1/2`, every solution of
`t = s + Θ t` with `‖s(y)‖ ≤ A ℓ(y)^p e^{-r₀ D(y, c₀)}` and
`‖(D s)(y, μ)‖ ≤ A₁ ℓ(y)^{p-1} e^{-r₀ D(y, c₀)}` has
`‖(D t)(z, μ)‖ ≤ (A₁ + A) ℓ(z)^{p-1} e^{-r₀ D(z, c₀)}`, `D` the covariant differences. An a
priori bound: the existence of `N` is not stated. Proof: `‖t‖ ≤ 2 A` in `Y_p` by the twin,
`D Θ t ∈ X_{p-1}` with `θ' · 2 A` by
`IsUniformAveragingFrame.exists_norm_torusDiffMatrix_gaugeDefect_sub_zpow_le`, and
`D t = D s + D Θ t` (`Multiscale.norm_euclideanField_mulVec_le_of_eq_add`); the constants are
the larger of the two sets, so that `θ' ≤ θ ≤ 1/2`. -/
theorem IsUniformAveragingFrame.exists_norm_torusDiffMatrix_le_of_eq_add_gaugeDefect_sub
    [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (p : ℤ) :
    ∃ C₁ C₂ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (fun l ↦ φ (U l)) l‖ ≤ εJ / layerScale L k Ω l.site ^ 3) →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (Tm : Matrix (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)
          (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) ℂ) (CG r₀ : ℝ),
      0 ≤ CG → 0 ≤ r₀ → r₀ ≤ lam₀ →
      (∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (B r₁ : ℝ), r₀ ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ f ⟨l', Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
            B * layerScale L k Ω z ^ (p - 1) *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω z) c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun l' ↦ (Tm *ᵥ f) ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
            CG * B * layerScale L k Ω x ^ (p - 1 + 2) *
              Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) c₀))) →
      C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) ≤ 1 / 2 →
      ∀ (t s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A A₁ : ℝ),
      t = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
                    ((multiscaleOperator L k Ω
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                      fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                        (multiscaleLandauProjection univ L k Ω
                            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                              fun y ↦ t y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (multiscaleLandauProjection univ L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
              fun y ↦ ((multiscaleOperator L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))))ᴴ *ᵥ
                  fun l' ↦ (Tm *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                    ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
                        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) *ᵥ
                      ((multiscaleOperator L k Ω
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                        fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                          (multiscaleLandauProjection univ L k Ω
                              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                                fun y ↦ t y.1) ⟨q, mem_univ _⟩)) j.1)
                    ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      (∀ (y : ι → ZMod (towerSize L N K)) (μ : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
          s) (y, μ)‖ ≤ A₁ * layerScale L k Ω y ^ (p - 1) *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ (z : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
          t) (z, μ)‖ ≤ (A₁ + A) * layerScale L k Ω z ^ (p - 1) *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  obtain ⟨C₁, C₂, lam₁, ϱ₁, ε₁', ν₁, hC₁, hC₂, hlam₁, hε₁', Hv⟩ :=
    hΦ.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub b hτ hτs hb proj hproj hγ hε₁ hC₀ hL ha p
  obtain ⟨C₃, C₄, lam₂, ϱ₂, ε₂', ν₂, hC₃, hC₄, hlam₂, hε₂', Hg⟩ :=
    hΦ.exists_norm_torusDiffMatrix_gaugeDefect_sub_zpow_le b hτ hτs hb proj hproj hγ hε₁ hC₀ hL ha p
  refine ⟨max C₁ C₃, max C₂ C₄, min lam₁ lam₂, max ϱ₁ ϱ₂, min ε₁' ε₂', max ν₁ ν₂,
    le_max_of_le_left hC₁, le_max_of_le_left hC₂, lt_min hlam₁ hlam₂, lt_min hε₁' hε₂',
    fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε hU εJ hεJ hJ c₀ Tm CG r₀ hCG hr₀
      hr₀l hT hθ t s A A₁ hts hs hds z μ ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ max ϱ₁ ϱ₂) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have hE : 0 ≤ Real.exp ((r₀ + r₀) * Fintype.card ι) * CG := mul_nonneg (Real.exp_pos _).le hCG
  have hθ₁ : C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) ≤ 1 / 2 :=
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hεJ)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        hE)).trans hθ
  have hθ₂ : C₃ * εJ + C₄ * εJ ^ 2 * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) ≤ 1 / 2 :=
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hεJ)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        hE)).trans hθ
  have ht := Hv N K k Ω hgeom hkK hM₀ ((le_max_left _ _).trans hν) (hsep' (le_max_left _ _)) o ho
    ho' F hF U ε hε (hεε.trans (min_le_left _ _)) hU εJ hεJ hJ c₀ Tm CG r₀ hCG hr₀
    (hr₀l.trans (min_le_left _ _)) hT hθ₁ t s A hts hs
  have hL0 : 0 < L := by omega
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hs z)
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos (layerScale_pos hL0 z) p)
      (Real.exp_pos _))
  have hΘt := Hg N K k Ω hgeom hkK hM₀ ((le_max_right _ _).trans hν) (hsep' (le_max_right _ _)) o
    ho ho' F hF U ε hε (hεε.trans (min_le_right _ _)) hU εJ hεJ hJ c₀ Tm CG r₀ hCG hr₀
    (hr₀l.trans (min_le_right _ _)) hT t (2 * A) ht z μ
  refine (norm_euclideanField_mulVec_le_of_eq_add _ hts (z, μ) (hds z μ) hΘt).trans ?_
  have hw : 0 ≤ layerScale L k Ω z ^ (p - 1) *
      Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) :=
    mul_nonneg (zpow_pos (layerScale_pos hL0 z) _).le (Real.exp_pos _).le
  have h2 : (C₃ * εJ + C₄ * εJ ^ 2 * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) * (2 * A) ≤
      A := by
    nlinarith only [hθ₂, hA]
  calc A₁ * layerScale L k Ω z ^ (p - 1) *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) +
      (C₃ * εJ + C₄ * εJ ^ 2 * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) * (2 * A) *
        layerScale L k Ω z ^ (p - 1) *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀))
      = A₁ * (layerScale L k Ω z ^ (p - 1) *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀))) +
      (C₃ * εJ + C₄ * εJ ^ 2 * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) * (2 * A) *
        (layerScale L k Ω z ^ (p - 1) *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀))) := by ring
    _ ≤ A₁ * (layerScale L k Ω z ^ (p - 1) *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀))) +
      A * (layerScale L k Ω z ^ (p - 1) *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right h2 hw)
    _ = (A₁ + A) * layerScale L k Ω z ^ (p - 1) *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by ring

/-- Said first: a WITNESS, with the data of
`exists_norm_gaugeDefect_sub_zpow_le_contourFrame_const_univ` (the contour frames of the tower for
the adjoint representation, the constant domains, the flat field).

**The hypotheses of `IsUniformAveragingFrame.exists_norm_torusDiffMatrix_gaugeDefect_sub_zpow_le`
hold together, except the bound of `G`**: at that data all the hypotheses other than the bound of
`G` hold, for every depth `k`, ordering `o` and contour family `F`; the conclusion is stated for
every `G` with that bound (whose joint witness is
`exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows_contourFrame_const_univ`).

Exercises: (i) premise satisfiability only. At the flat field the background is critical and the
bound is not exercised; the smallness of `ε`, `ε_J` and the separation are regime-dependent. -/
theorem exists_norm_torusDiffMatrix_gaugeDefect_sub_zpow_le_contourFrame_const_univ
    [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z)) [Nonempty ι] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) (p : ℤ) :
    ∃ (C₁ C₂ lam₀ : ℝ) (ν₀ : ℕ), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < lam₀ ∧
      ∀ (N : ℕ) [NeZero N], ν₀ ≤ N → ∀ (k : ℕ) (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ εJ : ℝ, 0 ≤ εJ →
      ∀ (c₀ : ι → ZMod (towerSize L N k))
        (Tm : Matrix (BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ)
          (BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ) ℂ) (CG r₀ : ℝ),
      0 ≤ CG → 0 ≤ r₀ → r₀ ≤ lam₀ →
      (∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ → ℂ) (B r₁ : ℝ), r₀ ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L N k)) (ν : ι),
          ‖euclideanField (fun l' ↦ f ⟨l', Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
            B * layerScale L k (fun _ ↦ univ) z ^ (p - 1) *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ)
                (layerCorner L k (fun _ ↦ univ) z) c₀))) →
        ∀ (x : ι → ZMod (towerSize L N k)) (ν : ι),
          ‖euclideanField (fun l' ↦ (Tm *ᵥ f) ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
            CG * B * layerScale L k (fun _ ↦ univ) x ^ (p - 1 + 2) *
              Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ)
                (layerCorner L k (fun _ ↦ univ) x) c₀))) →
      ∀ (s : (ι → ZMod (towerSize L N k)) × κ → ℂ) (A : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k (fun _ ↦ univ) y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) y c₀))) →
      ∀ (z : ι → ZMod (towerSize L N k)) (μ : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) *ᵥ
        fun w : (ι → ZMod (towerSize L N k)) × κ ↦
          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
            (cellKernelMatrix L k (fun _ ↦ univ)
                (fun c z ↦ contourFrame _ L N k F
                    (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                      (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
              fun y ↦ ((multiscaleOperator L k (fun _ ↦ univ)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                  (cellKernelMatrix L k (fun _ ↦ univ)
                      (fun c z ↦ contourFrame _ L N k F
                          (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                            (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb)))
                              a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ
                      (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                    torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)))ᴴ *ᵥ
                  (torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) *ᵥ
                    ((multiscaleOperator L k (fun _ ↦ univ)
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                            ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                        (cellKernelMatrix L k (fun _ ↦ univ)
                            (fun c z ↦ contourFrame _ L N k F
                                (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                  (layer k (fun _ ↦ univ) c) z
                                    (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *ᵥ
                      fun q : (ι → ZMod (towerSize L N k)) × κ ↦
                        (multiscaleLandauProjection univ L k (fun _ ↦ univ)
                            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                            (cellKernelMatrix L k (fun _ ↦ univ)
                                (fun c z ↦ contourFrame _ L N k F
                                    (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                      (layer k (fun _ ↦ univ) c) z
                                        (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
                              fun y ↦ s y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
            (cellKernelMatrix L k (fun _ ↦ univ)
                (fun c z ↦ contourFrame _ L N k F
                    (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                      (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
              fun y ↦ ((multiscaleOperator L k (fun _ ↦ univ)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                  (cellKernelMatrix L k (fun _ ↦ univ)
                      (fun c z ↦ contourFrame _ L N k F
                          (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                            (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb)))
                              a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ
                      (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                    torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)))ᴴ *ᵥ
                  fun l' ↦ (Tm *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ ↦
                    ((torusHessianMatrix b τ
                          (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                        torusDiffMatrix
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) *ᵥ
                      ((multiscaleOperator L k (fun _ ↦ univ)
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                          (cellKernelMatrix L k (fun _ ↦ univ)
                              (fun c z ↦ contourFrame _ L N k F
                                  (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                    (layer k (fun _ ↦ univ) c) z
                                      (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *ᵥ
                        fun q : (ι → ZMod (towerSize L N k)) × κ ↦
                          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
                              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                                  ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                              (cellKernelMatrix L k (fun _ ↦ univ)
                                  (fun c z ↦ contourFrame _ L N k F
                                      (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                        (layer k (fun _ ↦ univ) c) z
                                          (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
                                fun y ↦ s y.1) ⟨q, mem_univ _⟩)) j.1)
                    ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) (z, μ)‖ ≤
        (C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) * A *
          layerScale L k (fun _ ↦ univ) z ^ (p - 1) *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) z c₀)) := by
  have hCρ : (0 : ℝ) ≤ 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ := by positivity
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) (selfAdjoint.adjointColour b τ hτ hb)
      hCρ (fun u ↦ selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u) hL ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C₁, C₂, lam₀, ϱ₀, ε₂, ν₀, hC₁, hC₂, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_torusDiffMatrix_gaugeDefect_sub_zpow_le b hτ hτs hb proj hproj hγ hε₀ hC hL ha p
  refine ⟨C₁, C₂, lam₀, ν₀, hC₁, hC₂, hlam₀, fun N _ hN k o ho ho' F hF εJ hεJ c₀ Tm CG r₀ hCG
    hr₀ hr₀l hT s A hs z μ ↦ ?_⟩
  have hL1 : 1 ≤ L := by omega
  have hLn : L ^ k ∣ towerSize L N k := ⟨N, towerSize_eq k⟩
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn ϱ₀
  have h1 : (fun l ↦ (MonoidHom.id (unitary B))
      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) = 1 := rfl
  have hJ : ∀ l : LatticeLink (ι → ZMod (towerSize L N k)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k))) proj 1
        (fun l ↦ (MonoidHom.id (unitary B))
          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) l‖ ≤
        εJ / layerScale L k (fun _ ↦ univ) l.site ^ 3 := fun l ↦ by
    rw [h1, current_one, norm_zero]
    exact div_nonneg hεJ (pow_nonneg (layerScale_pos hL1 _).le 3)
  exact H N k k (fun _ ↦ univ) hgeom le_rfl (Nat.zero_le _) hN hsep o ho ho' F hF 1 0 le_rfl
    hε₂.le (fun pl ↦ by simp [plaquetteHolonomy, squareHolonomy]) εJ hεJ hJ c₀ Tm CG r₀ hCG hr₀
    hr₀l hT s A hs z μ

/-- Said first: a WITNESS, with the data of
`exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_contourFrame_const_univ` (the contour frames of
the tower for the adjoint representation, the constant domains, the flat field).

**The hypotheses of
`IsUniformAveragingFrame.exists_norm_torusDiffMatrix_le_of_eq_add_gaugeDefect_sub` hold together,
except the bound of `G`**: at that data all the hypotheses other than the bound of `G` hold, for
every depth `k`, ordering `o` and contour family `F`; the conclusion is stated for every `G` with
that bound (whose joint witness is
`exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows_contourFrame_const_univ`).

Exercises: (i) premise satisfiability only. At the flat field the background is critical and the
bound is not exercised; the smallness of `ε`, `ε_J`, of `θ` and the separation are
regime-dependent. -/
theorem exists_norm_torusDiffMatrix_le_of_eq_add_gaugeDefect_sub_contourFrame_const_univ
    [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z)) [Nonempty ι] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) (p : ℤ) :
    ∃ (C₁ C₂ lam₀ : ℝ) (ν₀ : ℕ), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < lam₀ ∧
      ∀ (N : ℕ) [NeZero N], ν₀ ≤ N → ∀ (k : ℕ) (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ εJ : ℝ, 0 ≤ εJ →
      ∀ (c₀ : ι → ZMod (towerSize L N k))
        (Tm : Matrix (BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ)
          (BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ) ℂ) (CG r₀ : ℝ),
      0 ≤ CG → 0 ≤ r₀ → r₀ ≤ lam₀ →
      (∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ → ℂ) (B r₁ : ℝ), r₀ ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L N k)) (ν : ι),
          ‖euclideanField (fun l' ↦ f ⟨l', Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
            B * layerScale L k (fun _ ↦ univ) z ^ (p - 1) *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ)
                (layerCorner L k (fun _ ↦ univ) z) c₀))) →
        ∀ (x : ι → ZMod (towerSize L N k)) (ν : ι),
          ‖euclideanField (fun l' ↦ (Tm *ᵥ f) ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
            CG * B * layerScale L k (fun _ ↦ univ) x ^ (p - 1 + 2) *
              Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ)
                (layerCorner L k (fun _ ↦ univ) x) c₀))) →
      C₁ * εJ + C₂ * εJ ^ 2 * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG) ≤ 1 / 2 →
      ∀ (t s : (ι → ZMod (towerSize L N k)) × κ → ℂ) (A A₁ : ℝ),
      t = s + (fun w : (ι → ZMod (towerSize L N k)) × κ ↦
          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
            (cellKernelMatrix L k (fun _ ↦ univ)
                (fun c z ↦ contourFrame _ L N k F
                    (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                      (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
              fun y ↦ ((multiscaleOperator L k (fun _ ↦ univ)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                  (cellKernelMatrix L k (fun _ ↦ univ)
                      (fun c z ↦ contourFrame _ L N k F
                          (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                            (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb)))
                              a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ
                      (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                    torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)))ᴴ *ᵥ
                  (torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) *ᵥ
                    ((multiscaleOperator L k (fun _ ↦ univ)
                        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                            ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                        (cellKernelMatrix L k (fun _ ↦ univ)
                            (fun c z ↦ contourFrame _ L N k F
                                (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                  (layer k (fun _ ↦ univ) c) z
                                    (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *ᵥ
                      fun q : (ι → ZMod (towerSize L N k)) × κ ↦
                        (multiscaleLandauProjection univ L k (fun _ ↦ univ)
                            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                            (cellKernelMatrix L k (fun _ ↦ univ)
                                (fun c z ↦ contourFrame _ L N k F
                                    (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                      (layer k (fun _ ↦ univ) c) z
                                        (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
                              fun y ↦ t y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
            (cellKernelMatrix L k (fun _ ↦ univ)
                (fun c z ↦ contourFrame _ L N k F
                    (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                      (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
              fun y ↦ ((multiscaleOperator L k (fun _ ↦ univ)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                  (cellKernelMatrix L k (fun _ ↦ univ)
                      (fun c z ↦ contourFrame _ L N k F
                          (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                            (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb)))
                              a)⁻¹ *ᵥ
                ((torusHessianMatrix b τ
                      (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                    torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)))ᴴ *ᵥ
                  fun l' ↦ (Tm *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ ↦
                    ((torusHessianMatrix b τ
                          (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
                        torusDiffMatrix
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) *ᵥ
                      ((multiscaleOperator L k (fun _ ↦ univ)
                          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                              ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                          (cellKernelMatrix L k (fun _ ↦ univ)
                              (fun c z ↦ contourFrame _ L N k F
                                  (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                    (layer k (fun _ ↦ univ) c) z
                                      (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *ᵥ
                        fun q : (ι → ZMod (towerSize L N k)) × κ ↦
                          (multiscaleLandauProjection univ L k (fun _ ↦ univ)
                              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
                                  ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                              (cellKernelMatrix L k (fun _ ↦ univ)
                                  (fun c z ↦ contourFrame _ L N k F
                                      (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                                        (layer k (fun _ ↦ univ) c) z
                                          (selfAdjoint.adjointColour b τ hτ hb))) a *ᵥ
                                fun y ↦ t y.1) ⟨q, mem_univ _⟩)) j.1)
                    ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k (fun _ ↦ univ) y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) y c₀))) →
      (∀ (y : ι → ZMod (towerSize L N k)) (μ : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) *ᵥ
          s) (y, μ)‖ ≤ A₁ * layerScale L k (fun _ ↦ univ) y ^ (p - 1) *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) y c₀))) →
      ∀ (z : ι → ZMod (towerSize L N k)) (μ : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) *ᵥ
          t) (z, μ)‖ ≤ (A₁ + A) * layerScale L k (fun _ ↦ univ) z ^ (p - 1) *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) z c₀)) := by
  have hCρ : (0 : ℝ) ≤ 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ := by positivity
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) (selfAdjoint.adjointColour b τ hτ hb)
      hCρ (fun u ↦ selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u) hL ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C₁, C₂, lam₀, ϱ₀, ε₂, ν₀, hC₁, hC₂, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_torusDiffMatrix_le_of_eq_add_gaugeDefect_sub b hτ hτs hb proj hproj hγ hε₀ hC hL
      ha p
  refine ⟨C₁, C₂, lam₀, ν₀, hC₁, hC₂, hlam₀, fun N _ hN k o ho ho' F hF εJ hεJ c₀ Tm CG r₀ hCG
    hr₀ hr₀l hT hθ t s A A₁ hts hs hds z μ ↦ ?_⟩
  have hL1 : 1 ≤ L := by omega
  have hLn : L ^ k ∣ towerSize L N k := ⟨N, towerSize_eq k⟩
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn ϱ₀
  have h1 : (fun l ↦ (MonoidHom.id (unitary B))
      ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) = 1 := rfl
  have hJ : ∀ l : LatticeLink (ι → ZMod (towerSize L N k)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k))) proj 1
        (fun l ↦ (MonoidHom.id (unitary B))
          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) l‖ ≤
        εJ / layerScale L k (fun _ ↦ univ) l.site ^ 3 := fun l ↦ by
    rw [h1, current_one, norm_zero]
    exact div_nonneg hεJ (pow_nonneg (layerScale_pos hL1 _).le 3)
  exact H N k k (fun _ ↦ univ) hgeom le_rfl (Nat.zero_le _) hN hsep o ho ho' F hF 1 0 le_rfl
    hε₂.le (fun pl ↦ by simp [plaquetteHolonomy, squareHolonomy]) εJ hεJ hJ c₀ Tm CG r₀ hCG hr₀
    hr₀l hT hθ t s A A₁ hts hs hds z μ

end Frame

end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.covariantStep_mulVec_inv_multiscaleOperatorW_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.covariantStep_mulVec_inv_multiscaleOperatorW_mulVec_eq

/-- info:
'LatticeGauge.Multiscale.conjTranspose_torusDiffMatrix_mul_self_mulVec_inv_mulVec_landau'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.conjTranspose_torusDiffMatrix_mul_self_mulVec_inv_mulVec_landau

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_covariantLaplacian_comm_le_zpow_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_covariantLaplacian_comm_le_zpow_of_plaquette

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_averagingTerm_le_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_averagingTerm_le_zpow

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_torusDiffMatrix_covariantStep_inv_mulVec_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_torusDiffMatrix_covariantStep_inv_mulVec_le_of_cells

/-- info:
'LatticeGauge.Multiscale.exists_norm_torusDiffMatrix_covariantStep_inv_cellKernel_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_torusDiffMatrix_covariantStep_inv_cellKernel_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_norm_covariantStep_inv_cellKernel_le_flat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_covariantStep_inv_cellKernel_le_flat

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_torusDiffMatrix_covariantStep_inv_landau_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_torusDiffMatrix_covariantStep_inv_landau_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_torusDiffMatrix_projection_conjTranspose_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_torusDiffMatrix_projection_conjTranspose_le_of_cells

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le

/-- info:
'LatticeGauge.exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le_contourFrame_const_univ

/-- info:
'LatticeGauge.Multiscale.norm_torusDiffMatrix_projection_conjTranspose_diff_sub_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_torusDiffMatrix_projection_conjTranspose_diff_sub_le_of_cells

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_of_eq_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_of_eq_add

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_torusDiffMatrix_gaugeDefect_sub_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_torusDiffMatrix_gaugeDefect_sub_zpow_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_torusDiffMatrix_le_of_eq_add_gaugeDefect_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_torusDiffMatrix_le_of_eq_add_gaugeDefect_sub

/-- info:
'LatticeGauge.exists_norm_torusDiffMatrix_gaugeDefect_sub_zpow_le_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_torusDiffMatrix_gaugeDefect_sub_zpow_le_contourFrame_const_univ

/-- info:
'LatticeGauge.exists_norm_torusDiffMatrix_le_of_eq_add_gaugeDefect_sub_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_torusDiffMatrix_le_of_eq_add_gaugeDefect_sub_contourFrame_const_univ
