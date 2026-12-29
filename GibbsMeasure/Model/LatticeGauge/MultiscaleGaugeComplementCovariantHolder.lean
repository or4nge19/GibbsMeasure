/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementCovariantHolderGreen

/-!
# The transported Hölder bound of the cut covariant differences of `G`

T. Bałaban, CMP 99 (1985), 389, (3.43), p. 398, first entry, for `G`, the print's formula (below
(3.122), p. 420) at the carrier's averages `Qb`, `Q′`, at a source on one cell.
`inv_gaugeComplementHessian_add_mulVec_eq` writes `G f` through `G₀` (p. 421) as
`w - P t₁ + G₀ s + P t₂`; this file reads the covariant differences of the four terms on the links.
The bounds of `G₀` and of the source `s` are in `MultiscaleGaugeComplementCovariantHolderGreen`, the
witness in `MultiscaleGaugeComplementCovariantHolderWitness`.

* `norm_smul_euclideanField_mulVec_sub_le_of_eq_sub_add_add`: a transported cut difference of a
  matrix image of `u = w - v₁ + v₂ + v₃` splits over the four terms;
* `exists_norm_pathHolonomy_smul_grad_inv_gaugeComplementHessian_of_rows`: the first entry of
  (3.43) for `G` at a source on one cell, for a uniformly averaging frame and rows in the class;
* `exists_norm_pathHolonomy_smul_grad_inv_gaugeComplementHessian_add_sub_le`: the first entry of
  (3.43) for `G` at a source on one cell, at the carrier's torus objects, with no remaining
  analytic premise beyond the stated regime, with the constants chosen before the plaquette
  constant and the current constant (`add_add_add_le_max_mul_of_le`: the four bounds summed).

AGAINST THE PRINT: all links of the torus stand for the domain `Ω₀` with Dirichlet conditions
(pp. 396, 417), a bound on every plaquette for (3.35), and `ε_J ℓ⁻³` bounds the current; the
averages are the carrier's at `contourFamily` (`Qb` the tower block-sum average, a reading of
`Q_j(U)` of (3.15); `Q′` the cell kernel of `gaugeAverageKernel` for the contour of (3.18)–(3.19)),
not identified with the print's; `G`, `G₀` are the print's formulas (pp. 420–421) at these
averages, and nothing here is claimed for the print's averages.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.40), p. 397, (3.43), p. 398, pp. 417–423.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

omit [DecidableEq κ] in
/-- **A transported cut difference of a matrix image splits over the four terms**: for a matrix
`M`, a reindexing `g`, a linear map `S` of the colour space, scalars `z, z'` and points `e, e'`, if
`u = w - v₁ + v₂ + v₃` then `‖S (z' (M (u ∘ g))(e')) - z (M (u ∘ g))(e)‖` is at most the sum of
the same differences of `w`, `v₁`, `v₂`, `v₃` (`norm_smul_euclideanField_sub_le_of_eq_sub_add_add`
after `Matrix.mulVec_add`, `Matrix.mulVec_sub`). -/
theorem norm_smul_euclideanField_mulVec_sub_le_of_eq_sub_add_add {X Y Z : Type*} [Fintype Y]
    (M : Matrix (X × κ) Y ℂ) (g : Y → Z) (S : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (z z' : ℂ) (e e' : X) {u w v₁ v₂ v₃ : Z → ℂ} (hu : u = w - v₁ + v₂ + v₃) :
    ‖S (z' • euclideanField (M *ᵥ fun i ↦ u (g i)) e') -
        z • euclideanField (M *ᵥ fun i ↦ u (g i)) e‖ ≤
      ‖S (z' • euclideanField (M *ᵥ fun i ↦ w (g i)) e') -
          z • euclideanField (M *ᵥ fun i ↦ w (g i)) e‖ +
      ‖S (z' • euclideanField (M *ᵥ fun i ↦ v₁ (g i)) e') -
          z • euclideanField (M *ᵥ fun i ↦ v₁ (g i)) e‖ +
      ‖S (z' • euclideanField (M *ᵥ fun i ↦ v₂ (g i)) e') -
          z • euclideanField (M *ᵥ fun i ↦ v₂ (g i)) e‖ +
      ‖S (z' • euclideanField (M *ᵥ fun i ↦ v₃ (g i)) e') -
          z • euclideanField (M *ᵥ fun i ↦ v₃ (g i)) e‖ := by
  refine norm_smul_euclideanField_sub_le_of_eq_sub_add_add S z z' e e' ?_
  subst hu
  have h : (fun i ↦ (w - v₁ + v₂ + v₃) (g i)) =
      (fun i ↦ w (g i)) - (fun i ↦ v₁ (g i)) + (fun i ↦ v₂ (g i)) + (fun i ↦ v₃ (g i)) := rfl
  rw [h, mulVec_add, mulVec_add, mulVec_sub]

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **The four bounds of the first entry, summed**: for reals with
`n₁ ≤ a₁ Z l₁ w H e_δ`, `n₂ ≤ a_f Z l₁ w ((A₂ ε_J H + A₂ ε_J H) m e_y)`,
`n₃ ≤ a₃ Z l₁ w (A₃ ε_J H m' e_y)`, `n₄ ≤ a_f Z l₁ w ((A₄ ε_J H + A₄ ε_J H) m e_y)`,
`m = m' = 1`, `e_δ ≤ e_c`, `e_y ≤ X e_c`, `ε_J ≤ ε_*` and the signs below:
`n₁ + n₂ + n₃ + n₄ ≤ (max(a₁, 0) + (max(a_f, 0) (2 A₂ ε_*) + max(a₃, 0) (A₃ ε_*) +
max(a_f, 0) (2 A₄ ε_*)) X) H Z l₁ w e_c`. -/
theorem add_add_add_le_max_mul_of_le {n₁ n₂ n₃ n₄ a₁ af a₃ A₂ A₃ A₄ εJ εs H Zs l₁ m m' wb eδ ec
    ey X : ℝ} (h₁ : n₁ ≤ a₁ * Zs * l₁ * wb * H * eδ)
    (h₂ : n₂ ≤ af * Zs * l₁ * wb * ((A₂ * εJ * H + A₂ * εJ * H) * m * ey))
    (h₃ : n₃ ≤ a₃ * Zs * l₁ * wb * (A₃ * εJ * H * m' * ey))
    (h₄ : n₄ ≤ af * Zs * l₁ * wb * ((A₄ * εJ * H + A₄ * εJ * H) * m * ey)) (hm : m = 1)
    (hm' : m' = 1) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃) (hA₄ : 0 ≤ A₄) (hεJ0 : 0 ≤ εJ) (hεJ : εJ ≤ εs)
    (hH : 0 ≤ H) (hZs : 0 ≤ Zs) (hl₁ : 0 ≤ l₁) (hwb : 0 ≤ wb) (heδ0 : 0 ≤ eδ) (heδ : eδ ≤ ec)
    (hey0 : 0 ≤ ey) (hey : ey ≤ X * ec) :
    n₁ + n₂ + n₃ + n₄ ≤ (max a₁ 0 + (max af 0 * (2 * A₂ * εs) + max a₃ 0 * (A₃ * εs) +
      max af 0 * (2 * A₄ * εs)) * X) * H * Zs * l₁ * wb * ec := by
  subst hm hm'
  have hεs : 0 ≤ εs := hεJ0.trans hεJ
  have hb : 0 ≤ Zs * l₁ * wb := mul_nonneg (mul_nonneg hZs hl₁) hwb
  have key : ∀ a V V' : ℝ, 0 ≤ V → V ≤ V' →
      a * Zs * l₁ * wb * V ≤ max a 0 * Zs * l₁ * wb * V' := fun a V V' hV hVV' ↦
    calc a * Zs * l₁ * wb * V = a * (Zs * l₁ * wb * V) := by ring
      _ ≤ max a 0 * (Zs * l₁ * wb * V) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hb hV)
      _ ≤ max a 0 * (Zs * l₁ * wb * V') :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVV' hb) (le_max_right _ _)
      _ = max a 0 * Zs * l₁ * wb * V' := by ring
  have two : ∀ A : ℝ, 0 ≤ A →
      (A * εJ * H + A * εJ * H) * 1 * ey ≤ 2 * A * εs * H * (X * ec) := fun A hA ↦
    calc (A * εJ * H + A * εJ * H) * 1 * ey = 2 * A * H * (εJ * ey) := by ring
      _ ≤ 2 * A * H * (εs * (X * ec)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hεJ hey hey0 hεs)
          (mul_nonneg (mul_nonneg zero_le_two hA) hH)
      _ = 2 * A * εs * H * (X * ec) := by ring
  have pos : ∀ A : ℝ, 0 ≤ A → 0 ≤ (A * εJ * H + A * εJ * H) * 1 * ey := fun A hA ↦
    mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg hA hεJ0) hH)
      (mul_nonneg (mul_nonneg hA hεJ0) hH)) zero_le_one) hey0
  have k₁ : n₁ ≤ max a₁ 0 * Zs * l₁ * wb * (H * ec) :=
    calc n₁ ≤ a₁ * Zs * l₁ * wb * H * eδ := h₁
      _ = a₁ * Zs * l₁ * wb * (H * eδ) := by ring
      _ ≤ max a₁ 0 * Zs * l₁ * wb * (H * ec) :=
        key a₁ _ _ (mul_nonneg hH heδ0) (mul_le_mul_of_nonneg_left heδ hH)
  have k₂ := h₂.trans (key af _ _ (pos A₂ hA₂) (two A₂ hA₂))
  have k₃ : n₃ ≤ max a₃ 0 * Zs * l₁ * wb * (A₃ * εs * H * (X * ec)) :=
    h₃.trans (key a₃ _ _
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hA₃ hεJ0) hH) zero_le_one) hey0)
      (calc A₃ * εJ * H * 1 * ey = A₃ * H * (εJ * ey) := by ring
        _ ≤ A₃ * H * (εs * (X * ec)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hεJ hey hey0 hεs) (mul_nonneg hA₃ hH)
        _ = A₃ * εs * H * (X * ec) := by ring))
  have k₄ := h₄.trans (key af _ _ (pos A₄ hA₄) (two A₄ hA₄))
  calc n₁ + n₂ + n₃ + n₄ ≤ max a₁ 0 * Zs * l₁ * wb * (H * ec) +
      max af 0 * Zs * l₁ * wb * (2 * A₂ * εs * H * (X * ec)) +
      max a₃ 0 * Zs * l₁ * wb * (A₃ * εs * H * (X * ec)) +
      max af 0 * Zs * l₁ * wb * (2 * A₄ * εs * H * (X * ec)) :=
        add_le_add (add_le_add (add_le_add k₁ k₂) k₃) k₄
    _ = (max a₁ 0 + (max af 0 * (2 * A₂ * εs) + max a₃ 0 * (A₃ * εs) +
      max af 0 * (2 * A₄ * εs)) * X) * H * Zs * l₁ * wb * ec := by ring

open scoped Matrix.Norms.L2Operator in
/-- **The first entry of (3.43) (T. Bałaban, CMP 99 (1985), 389, p. 398) for `G`, at a source on one
cell, for a uniformly averaging frame and rows in the class** (`G` the print's formula below
(3.122), p. 420, `(Δ_π + D R Dᴴ + Qbᴴ Wb Qb)⁻¹` on all links of the torus, at the kernel `Q'` of `Φ`
and the rows `Qb`): the constants are chosen before the volume, the depth, the geometry, the
separation, the order, the contour choice, the background and the rows; for every source `f` on the
links based in the cell of a corner `c` with `‖f‖ ≤ H` and `0 ≤ β < 1`, `u = G f` has
`‖T_w (ζ D_μ' u_ν)(x_w) - (ζ D_μ' u_ν)(x)‖ ≤ C(β) H (Z_β + Z) ℓ(y)^{1-β} |w|^β e^{-δ D(r(y), c)}`
(the cutoff `ζ` supported within `R ℓ(y)` of `y`, with the Hölder constant `Z_β` at the scale
`ℓ(y)`). -/
theorem exists_norm_pathHolonomy_smul_grad_inv_gaugeComplementHessian_of_rows
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (R Rq : ℕ) (hRq : 2 ≤ Rq) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ Cβ : ℝ → ℝ, ∃ δ εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 < δ ∧ 0 < εs ∧ 0 < q₀ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ q : ℝ, |q| ≤ q₀ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a Rq q KQ Qb →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ Φ N K F W (layer k Ω c) z) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
      (∀ q, f q ≠ 0 → layerCorner L k Ω q.1.1 = c) →
      ∀ H : ℝ, (∀ l, ‖euclideanField f l‖ ≤ H) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
                ((gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
                  Qbᴴ * Wb * Qb)⁻¹ *ᵥ f) ((s.1, ν), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
                ((gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
                  Qbᴴ * Wb * Qb)⁻¹ *ᵥ f) ((s.1, ν), s.2)) (x, μ')‖ ≤
        Cβ β * H * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω y) c)) := by
  obtain ⟨ϱ5, ε5, q5, ν5, hε5, hq5, H5⟩ :=
    exists_inv_gaugeComplementHessian_add_mulVec_eq_of_plaquette b τ htr hb hL
    ha hΦ hγ hε₁ hC₀ Rq
  obtain ⟨C1, δ1, ε1, ϱ1, qa1, ν1, hδ1, hε1, hqa1, -, H1⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_inv_torusHessian_add_le b τ htr hb hL ha hΦ hγ hε₁
      hC₀ R Rq hRq hKQ
  obtain ⟨Cf, lamf, ϱf, εf, εJf, νf, hlamf, hεf, hεJf, Hf⟩ :=
    exists_norm_pathHolonomy_smul_grad_landau_mulVec_sub_le_of_current b τ htr hb hL ha hΦ hγ hε₁
      hC₀ proj hproj R 1
  obtain ⟨C3, lam3, ε3, ϱ3, qa3, ν3, hlam3, hε3, hqa3, -, H3⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_inv_torusHessian_add_le_zpow b τ htr hb hL ha hΦ
      hγ hε₁ hC₀ R 0 Rq hRq hKQ
  obtain ⟨Ct2, δt, εt, ϱt, qt, νt, hCt2, hδt, hεt, hqt, Ht⟩ :=
    exists_norm_and_grad_gaugeDefect_conjTranspose_inv_torusHessian_add_le b τ htr hb hL ha hΦ hγ
      hε₁ hC₀ proj hproj Rq hRq hKQ
  obtain ⟨μ1, hμ1, Hq1⟩ := exists_rate_norm_and_grad_mulVec_landau_codiff_inv_torusHessian_add_le
    b τ htr hb hL ha hΦ hγ hε₁ hC₀ proj hproj Rq hRq hKQ
  obtain ⟨μs, hμs, Hs⟩ := exists_rate_norm_add_gaugeDefect_landau_codiff_inv_torusHessian_add_le
    b τ htr hb hL ha hΦ hγ hε₁ hC₀ proj hproj Rq hRq hKQ
  obtain ⟨lam, hlam0, hlδ, hlf, hl3, hlt⟩ : ∃ lam : ℝ, 0 < lam ∧ lam ≤ δ1 ∧ lam ≤ lamf ∧
      lam ≤ lam3 ∧ lam ≤ δt :=
    ⟨min (min δ1 lamf) (min lam3 δt), lt_min (lt_min hδ1 hlamf) (lt_min hlam3 hδt),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨μ, hμ, hμ1', hμs', hμl⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ μ1 ∧ μ ≤ μs ∧ μ / 8 / 32 ≤ lam :=
    ⟨min (min μ1 μs) (256 * lam), lt_min (lt_min hμ1 hμs) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), by
      have h := min_le_right (min μ1 μs) (256 * lam)
      linarith only [h]⟩
  obtain ⟨Ct1, ε2, ϱ2, qq2, ν2, hCt1, hε2, hqq2, Hq1'⟩ := Hq1 μ hμ hμ1'
  obtain ⟨Cs, ε4, ϱ4, qq4, ν4, hCs, hε4, hqq4, Hs'⟩ := Hs μ hμ hμs'
  obtain ⟨εs, hεs, h5, h1, hf, hfJ, h3, ht, h2, h4⟩ : ∃ εs : ℝ, 0 < εs ∧ εs ≤ ε5 ∧ εs ≤ ε1 ∧
      εs ≤ εf ∧ εs ≤ εJf ∧ εs ≤ ε3 ∧ εs ≤ εt ∧ εs ≤ ε2 ∧ εs ≤ ε4 :=
    ⟨min (min (min ε5 ε1) (min εf εJf)) (min (min ε3 εt) (min ε2 ε4)),
      lt_min (lt_min (lt_min hε5 hε1) (lt_min hεf hεJf))
        (lt_min (lt_min hε3 hεt) (lt_min hε2 hε4)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨ϱs, g5, g1, gf, g3, gt, g2, g4⟩ : ∃ ϱs : ℝ, ϱ5 ≤ ϱs ∧ ϱ1 ≤ ϱs ∧ ϱf ≤ ϱs ∧ ϱ3 ≤ ϱs ∧
      ϱt ≤ ϱs ∧ ϱ2 ≤ ϱs ∧ ϱ4 ≤ ϱs :=
    ⟨max (max (max ϱ5 ϱ1) (max ϱf ϱ3)) (max (max ϱt ϱ2) ϱ4),
      ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _),
      ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _),
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _),
      ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _),
      ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨νs, m5, m1, mf, m3, mt, m2, m4⟩ : ∃ νs : ℕ, ν5 ≤ νs ∧ ν1 ≤ νs ∧ νf ≤ νs ∧ ν3 ≤ νs ∧
      νt ≤ νs ∧ ν2 ≤ νs ∧ ν4 ≤ νs :=
    ⟨max (max (max ν5 ν1) (max νf ν3)) (max (max νt ν2) ν4),
      ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _),
      ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _),
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _),
      ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _),
      ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨q₀, hq₀, q5', qa1', qa3', qt', qq2', qq4'⟩ : ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ q5 ∧ q₀ ≤ qa1 ∧
      q₀ ≤ qa3 ∧ q₀ ≤ qt ∧ q₀ ≤ qq2 ∧ q₀ ≤ qq4 :=
    ⟨min (min (min q5 qa1) qa3) (min qt (min qq2 qq4)),
      lt_min (lt_min (lt_min hq5 hqa1) hqa3) (lt_min hqt (lt_min hqq2 hqq4)),
      ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _),
      ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)⟩
  refine ⟨fun β ↦ max (C1 β) 0 + (max (Cf β (μ / 8 / 32)) 0 * (2 * Ct1 * εs) +
      max (C3 β) 0 * (Cs * εs) + max (Cf β (μ / 8 / 32)) 0 * (2 * Ct2 * εs)) *
      Real.exp (μ / 8 / 32 * Fintype.card ι),
    μ / 8 / 32, εs, ϱs, q₀, νs, by positivity, hεs, hq₀, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho
      ho' F hF W ε hε0 hε hW εJ hεJ0 hεJ hJ q hq Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ c hc f hfc H hfH
      β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w ↦ ?_⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb := ⟨_, rfl⟩
  have hpl : ∀ ε' : ℝ, εs ≤ ε' → ∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
        ε' / layerScale L k Ω pl.site ^ 2 := fun ε' h pl ↦
    (hW pl).trans (div_le_div_of_nonneg_right (hε.trans h)
      (pow_nonneg (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le pl.site).le 2))
  have Hc := H5 N K (m5.trans hN) k Ω hkK hgeom ϱ (g5.trans hϱ) hsep o ho ho' F hF W (hpl ε5 h5)
    q KQ (hq.trans q5') Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT
  refine Hc.1.elim fun N₀ hN₀ ↦ ?_
  have hH : 0 ≤ H := (norm_nonneg _).trans (hfH ((0 : ι → ZMod (towerSize L N K)), ν))
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (hζZ x)
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le y
  have hδ : 0 ≤ μ / 8 / 32 := by positivity
  have hq1 := Hq1' N K k Ω hgeom hkK (m2.trans hN) ϱ (g2.trans hϱ) hsep o ho ho' F hF W ε hε0
    (hε.trans h2) hW εJ hεJ0 (hεJ.trans h2) hJ q (hq.trans qq2') Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P
    hP T hT N₀ hN₀.1 hN₀.2 c hc f hfc H hfH _ _ rfl rfl
  have hsrc := Hs' N K k Ω hgeom hkK (m4.trans hN) ϱ (g4.trans hϱ) hsep o ho ho' F hF W ε hε0
    (hε.trans h4) hW εJ hεJ0 (hεJ.trans h4) hJ q (hq.trans qq4') Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P
    hP T hT N₀ hN₀.1 hN₀.2 c hc f hfc H hfH _ _ rfl rfl
  have hq2 := Ht N K k Ω hgeom hkK (mt.trans hN) ϱ (gt.trans hϱ) hsep o ho ho' F hF W ε hε0
    (hε.trans ht) hW εJ hεJ0 hJ q (hq.trans qt') Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT
    (μ / 8 / 32) hδ (hμl.trans hlt) c hc f hfc H hfH
  have hsepf : ∀ j, 1 ≤ j → j < k → ∀ x' ∉ Ω j, ∀ y' ∈ Ω (j + 1), ϱf * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x' y' : ℝ) :=
    fun j hj hjk x' hx y' hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right (gf.trans hϱ)
      (pow_nonneg (Nat.cast_nonneg L) j)) (hsep j hj hjk x' hx y' hy)
  have hA1 : 0 ≤ Ct1 * εJ * H := mul_nonneg (mul_nonneg hCt1 hεJ0) hH
  have hA2 : 0 ≤ Ct2 * εJ * H := mul_nonneg (mul_nonneg hCt2 hεJ0) hH
  refine (norm_smul_euclideanField_mulVec_sub_le_of_eq_sub_add_add
    (torusDiffMatrix (fun l ↦ 𝒜 (W l)))
    (fun s : (ι → ZMod (towerSize L N K)) × κ ↦ ((s.1, ν), s.2))
    ((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ 𝒜 (W l)) x w :
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (ζ x)
    (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) (x, μ')
    (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')
    (Hc.2 N₀ hN₀.1 hN₀.2 f _ _ rfl rfl)).trans
    (add_add_add_le_max_mul_of_le ?_ ?_ ?_ ?_
      (show layerScale L k Ω y ^ ((1 : ℤ) - 1) = 1 by rw [sub_self, zpow_zero])
      (zpow_zero (layerScale L k Ω y)) hCt1 hCs hCt2 hεJ0 hεJ hH (add_nonneg hZβ hZ)
      (Real.rpow_nonneg hℓ.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (hμl.trans hlδ)
        (layerDist_nonneg (Nat.cast_nonneg L) _ _))))
      (Real.exp_pos _).le (exp_neg_mul_layerDist_le_mul_layerCorner hgeom hδ y c))
  · exact (H1 N K k Ω hgeom hkK (m1.trans hN) ϱ (g1.trans hϱ) hsep o ho ho' F hF W ε hε0
      (hε.trans h1) hW q (hq.trans qa1') Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ T hT).2 c hc f hfc H hfH β
          hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν
      μ' x w
  · exact Hf N K k Ω hgeom hkK (mf.trans hN) hsepf o ho ho' F hF W ε hε0 (hε.trans hf) hW εJ hεJ0
      (hεJ.trans hfJ) hJ Q' hQ' D hD Rℓ hRℓ P hP (μ / 8 / 32) hδ (hμl.trans hlf) c _
      (Ct1 * εJ * H) (Ct1 * εJ * H) hA1 hA1 hq1.1 hq1.2 β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
  · exact (H3 N K k Ω hgeom hkK (m3.trans hN) ϱ (g3.trans hϱ) hsep o ho ho' F hF W ε hε0
      (hε.trans h3) hW q (hq.trans qa3') Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ T hT).2 (μ / 8 / 32) hδ
          (hμl.trans hl3) c _ (Cs * εJ * H) hsrc
      β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
  · exact Hf N K k Ω hgeom hkK (mf.trans hN) hsepf o ho ho' F hF W ε hε0 (hε.trans hf) hW εJ hεJ0
      (hεJ.trans hfJ) hJ Q' hQ' D hD Rℓ hRℓ P hP (μ / 8 / 32) hδ (hμl.trans hlf) c _
      (Ct2 * εJ * H) (Ct2 * εJ * H) hA2 hA2 hq2.1 hq2.2 β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w

open scoped Matrix.Norms.L2Operator in
/-- **The first entry of (3.43) (p. 398) for `G`, at a source on one cell, at the carrier's torus
objects**, with the constants chosen before the plaquette constant and the current constant: for
`L ≥ 3`, `a > 0` and a radius `R` there are `C(β)`, a rate `δ > 0`, `ε_*`, `ϱ_*` and `ν_*` such
that at every background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²` and current at most `ε_J ℓ⁻³`
(`0 ≤ ε, ε_J ≤ ε_*`), every source `f` on the links based in the cell of a corner `c` with
`‖f‖ ≤ H` and `0 ≤ β < 1`, `u = G f` has
`‖T_w (ζ D_μ' u_ν)(x_w) - (ζ D_μ' u_ν)(x)‖ ≤ C(β) H (Z_β + Z) ℓ(y)^{1-β} |w|^β e^{-δ D(r(y), c)}`.
The averages are those of the module docstring, not the print's; the print's one constant `B₀(β₀)`
for `β ≤ β₀ < 1` is here `C(β)`, finite for every `β < 1`; a link entering the cell of `c` from a
neighbouring cell is not covered. -/
theorem exists_norm_pathHolonomy_smul_grad_inv_gaugeComplementHessian_add_sub_le [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (R : ℕ) :
    ∃ Cβ : ℝ → ℝ, ∃ δ εs ϱs : ℝ, ∃ νs : ℕ, 0 < δ ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
      (∀ q, f q ≠ 0 → layerCorner L k Ω q.1.1 = c) →
      ∀ H : ℝ, (∀ l, ‖euclideanField f l‖ ≤ H) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
                ((gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
                  Qbᴴ * Wb * Qb)⁻¹ *ᵥ f) ((s.1, ν), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
                ((gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
                  Qbᴴ * Wb * Qb)⁻¹ *ᵥ f) ((s.1, ν), s.2)) (x, μ')‖ ≤
        Cβ β * H * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω y) c)) := by
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨KQ, hKQ, HQ⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  have hR : 2 ≤ 2 * (Fintype.card ι + 1) * L := by
    have h1 : 1 ≤ (Fintype.card ι + 1) * L :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne L))
    rw [mul_assoc]
    omega
  obtain ⟨Cβ, δ, εs, ϱs, q₀, νs, hδ, hεs, hq₀, H⟩ :=
    exists_norm_pathHolonomy_smul_grad_inv_gaugeComplementHessian_of_rows b τ htr hb
      (by omega) ha hΦ hγ hε₁ hC proj hproj R (2 * (Fintype.card ι + 1) * L) hR hKQ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨Cβ, δ, min εs α₁, max ϱs ϱ₂, νs + ν₁, hδ, lt_min hεs hα₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεm hW εJ hεJ0 hεJ hJ Qb hQb ↦ ?_⟩
  exact H N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hεm.trans (min_le_left _ _)) hW εJ hεJ0
    (hεJ.trans (min_le_left _ _)) hJ q₀ (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_smul_euclideanField_mulVec_sub_le_of_eq_sub_add_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_smul_euclideanField_mulVec_sub_le_of_eq_sub_add_add

/-- info:
'LatticeGauge.Multiscale.add_add_add_le_max_mul_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.add_add_add_le_max_mul_of_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_inv_gaugeComplementHessian_add_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_inv_gaugeComplementHessian_add_sub_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_inv_gaugeComplementHessian_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_inv_gaugeComplementHessian_of_rows
