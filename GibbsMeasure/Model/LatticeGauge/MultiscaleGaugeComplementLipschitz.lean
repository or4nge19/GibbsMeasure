/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementLipschitzDefect
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementLipschitzGreen

/-!
# The covariant differences of the site fields of the print's `G` at a source on one cell

T. Bałaban, CMP 99 (1985), 389. `inv_gaugeComplementHessian_add_mulVec_eq` writes the print's `G`
(below (3.122), p. 420) at a source `f` as `w - P t₁ + G₀ s + P t₂`, `P = D G′ R`, `w = G₀ f`,
`s₀ = R Dᴴ w`, `r = 𝒲 s₀`, `t₁ = N₀ R Dᴴ G₀ r`, `s = r + 𝒲 t₁` and `t₂ = 𝒲ᴴ w`. The first entry
of (3.43) (p. 398) for `G` reads the covariant differences of `P t₁` and `P t₂`, and the Schauder
step bounds those for site fields `t` with bounded values AND bounded covariant differences. This
file gives the covariant differences of `t₁` and `t₂` from value norms only: `t₁ = Θ₀ (s₀ + t₁)`
and `t₂ = 𝒲ᴴ w`, and `D Θ₀`, `D 𝒲ᴴ` gain one power of the scale less than they lose.
The covariant differences of `Θ₀`, `𝒲ᴴ` and `N₀` are in `MultiscaleGaugeComplementLipschitzDefect`,
the field `w` and the gauge directions in `MultiscaleGaugeComplementLipschitzGreen`. Each class
theorem is followed by its instance at the carrier's objects (an `example`).

* `exists_norm_and_grad_gaugeDefect_conjTranspose_inv_torusHessian_add_le`: the field
  `t₂ = 𝒲ᴴ G₀ f` at a source on one cell, in `Y₁` with covariant differences in `X₀`;
* `exists_rate_norm_and_grad_mulVec_landau_codiff_inv_torusHessian_add_le`: the field
  `t₁ = N₀ R Dᴴ G₀ r` at a source on one cell, in `Y₁` with covariant differences in `X₀`;
* `mul_mul_mul_mul_mul_le_of_le`, `two_mul_mul_mul_le_max_mul`, `mul_mul_add_two_mul_le_max_mul`:
  the arithmetic of the constants.

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions and
the background free outside `Ω₀` (pp. 396, 417), here all links of the torus; the hypotheses on the
background are a bound on every plaquette, in the place of (3.35), and, where a statement carries
it, the bound `ε_J ℓ⁻³` of the current on every link; `L ≥ 3` where stated (the print: `L > 1`); at
a source on one cell the nonzero components of `f` are based in that cell. The averages are the
carrier's, at the contour family of all axial orderings (`contourFamily`): `Qb` is the tower
block-sum average, a READING of `Q_j(U)` of (3.15), and `Q′` is the cell kernel of
`gaugeAverageKernel`, in the place of the single contour of (3.18)–(3.19) (`gaugeAverageKernel` at
one axial word); neither is identified with the print's. Throughout, `G` and `G₀` are the print's
formulas (pp. 420–421) at these averages, and `𝒲`, `Θ₀` are built from them; nothing here is claimed
for the print's averages.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.42)–(3.43), pp. 397–398, (3.111)–(3.132), pp. 417–422.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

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

/-- **The constant of a value bound, enlarged to the larger of two constants**: for `C ≤ C'` and
`V, ε_J, H, ℓ, e ≥ 0`, `C ε_J (V H) ℓ e ≤ C' V ε_J H ℓ e`. -/
theorem mul_mul_mul_mul_mul_le_of_le {C C' V εJ H l e : ℝ} (hC : C ≤ C') (hV : 0 ≤ V)
    (hε : 0 ≤ εJ) (hH : 0 ≤ H) (hl : 0 ≤ l) (he : 0 ≤ e) :
    C * εJ * (V * H) * l * e ≤ C' * V * εJ * H * l * e := by
  calc C * εJ * (V * H) * l * e = C * (V * εJ * H * l * e) := by ring
    _ ≤ C' * (V * εJ * H * l * e) :=
        mul_le_mul_of_nonneg_right hC
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hV hε) hH) hl) he)
    _ = C' * V * εJ * H * l * e := by ring

/-- **The constant of the value of `t₁`**: for `ε_J, H, ℓ, e ≥ 0`,
`2 (a (b ε_J (c H))) ℓ e ≤ max (2 (a (b c))) Y ε_J H ℓ e`. -/
theorem two_mul_mul_mul_le_max_mul {a b c εJ H l e Y : ℝ} (hε : 0 ≤ εJ) (hH : 0 ≤ H)
    (hl : 0 ≤ l) (he : 0 ≤ e) :
    2 * (a * (b * εJ * (c * H))) * l * e ≤ max (2 * (a * (b * c))) Y * εJ * H * l * e := by
  calc 2 * (a * (b * εJ * (c * H))) * l * e = 2 * (a * (b * c)) * (εJ * H * l * e) := by ring
    _ ≤ max (2 * (a * (b * c))) Y * (εJ * H * l * e) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg (mul_nonneg (mul_nonneg hε hH) hl) he)
    _ = max (2 * (a * (b * c))) Y * εJ * H * l * e := by ring

/-- **The constant of the covariant differences of `t₁`**: for `S, a, b, c ≥ 0`,
`0 ≤ ε_J ≤ 1` and `H, ℓ, e ≥ 0`, `S ε_J (a (H K) + 2 (a (b ε_J (c H)))) ℓ e ≤
max Y (S (a K + 2 (a (b c)))) ε_J H ℓ e`. -/
theorem mul_mul_add_two_mul_le_max_mul {S a b c K εJ H l e Y : ℝ} (hS : 0 ≤ S) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hε0 : 0 ≤ εJ) (hε1 : εJ ≤ 1) (hH : 0 ≤ H) (hl : 0 ≤ l)
    (he : 0 ≤ e) :
    S * εJ * (a * (H * K) + 2 * (a * (b * εJ * (c * H)))) * l * e ≤
      max Y (S * (a * K + 2 * (a * (b * c)))) * εJ * H * l * e := by
  have hbc : 0 ≤ b * (c * H) := mul_nonneg hb (mul_nonneg hc hH)
  have h1 : a * (b * εJ * (c * H)) ≤ a * (b * (c * H)) := by
    refine mul_le_mul_of_nonneg_left ?_ ha
    calc b * εJ * (c * H) = b * (c * H) * εJ := by ring
      _ ≤ b * (c * H) * 1 := mul_le_mul_of_nonneg_left hε1 hbc
      _ = b * (c * H) := mul_one _
  calc S * εJ * (a * (H * K) + 2 * (a * (b * εJ * (c * H)))) * l * e ≤
        S * εJ * (a * (H * K) + 2 * (a * (b * (c * H)))) * l * e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 zero_le_two)) (mul_nonneg hS hε0))
          hl) he
    _ = S * (a * K + 2 * (a * (b * c))) * (εJ * H * l * e) := by ring
    _ ≤ max Y (S * (a * K + 2 * (a * (b * c)))) * (εJ * H * l * e) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg (mul_nonneg (mul_nonneg hε0 hH) hl) he)
    _ = max Y (S * (a * K + 2 * (a * (b * c)))) * εJ * H * l * e := by ring

open scoped Matrix.Norms.L2Operator in
/-- **The field `t₂ = 𝒲ᴴ G₀ f` at a source on one cell, in `Y₁` with covariant differences in `X₀`,
for a uniformly averaging frame and rows in the class, at every rate below `δ₀`, with the constants
chosen before the plaquette constant** (the field `t₂` of
`inv_gaugeComplementHessian_add_mulVec_eq`, `𝒲 = Δ P`, `P = D G′ R`, `G₀ = T⁻¹`): for `Φ` uniformly
averaging at `Ad`, `L ≥ 2`, `a > 0`, `R ≥ 2` and `K_Q ≥ 0` there are `C ≥ 0`, `δ₀ > 0`, `ε_* > 0`,
`ϱ_*`, `q₀ > 0` and `ν_*`, bound before the volume, the depth, the geometry, the separation, the
background and the rows, such that for every order, contour choice and `Qb` in `IsLevelBondRows` at
the kernel of `Φ`, `R`, `|q| ≤ q₀` and `K_Q`, at every background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`,
`0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, for every rate `0 ≤ λ ≤ δ₀`, corner `c` and `f`
supported on the links based in the cell of `c` with `‖f‖ ≤ H`:
`‖t₂(z)‖ ≤ C ε_J H ℓ(z) e^{-λ D(z, c)}` and `‖(D t₂)(z, μ')‖ ≤ C ε_J H ℓ(z)⁰ e^{-λ D(z, c)}`. Proof:
`w = T⁻¹ f` in `X₂` (`exists_rate_norm_inv_torusHessian_add_le`), then `𝒲ᴴ : X₂ → Y₁` and
`D 𝒲ᴴ : X₂ → X₀` at `q = 2`
(`IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_zpow_le`,
`IsUniformAveragingFrame.exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le`), read in
the matrix form `(Δ P)ᴴ` (`gaugeDefect_conjTranspose_eq_mul_conjTranspose_mulVec`). -/
theorem exists_norm_and_grad_gaugeDefect_conjTranspose_inv_torusHessian_add_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (R : ℕ) (hR : 2 ≤ R) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ C δ₀ εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < δ₀ ∧ 0 < εs ∧ 0 < q₀ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ q : ℝ, |q| ≤ q₀ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a R q KQ Qb →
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
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ δ₀ →
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
      (∀ q, f q ≠ 0 → layerCorner L k Ω q.1.1 = c) →
      ∀ H : ℝ, (∀ l, ‖euclideanField f l‖ ≤ H) →
      (∀ z : ι → ZMod (towerSize L N K),
        ‖euclideanField (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
            ((torusHessianMatrix b τᵣ W * P)ᴴ *ᵥ (T⁻¹ *ᵥ f)) ⟨q, mem_univ _⟩) z‖ ≤
          C * εJ * H * layerScale L k Ω z ^ (1 : ℤ) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c))) ∧
      ∀ (z : ι → ZMod (towerSize L N K)) (μ' : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦
              ((torusHessianMatrix b τᵣ W * P)ᴴ *ᵥ (T⁻¹ *ᵥ f)) ⟨q, mem_univ _⟩) (z, μ')‖ ≤
          C * εJ * H * layerScale L k Ω z ^ ((1 : ℤ) - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c)) := by
  have hτs : ∀ x : A, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star x)).re =
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  obtain ⟨CV, δV, εV, ϱV, qV, νV, hCV, hδV, hεV, hqV, HV⟩ :=
    exists_rate_norm_inv_torusHessian_add_le b τ htr hb hL ha hΦ hγ hε₁ hC₀ R hR hKQ
  obtain ⟨C1, l1, ϱ1, ε1, ν1, hC1, hl1, hε1, H1⟩ :=
    hΦ.exists_norm_gaugeDefect_conjTranspose_zpow_le b (fun x y ↦ congrArg Complex.re (htr x y))
      hτs hb proj hproj hγ hε₁ hC₀ hL ha 2
  obtain ⟨C2, l2, ϱ2, ε2, ν2, hC2, hl2, hε2, H2⟩ :=
    hΦ.exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le b
      (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₁ hC₀ hL ha 2
  refine ⟨max C1 C2 * CV, min δV (min l1 l2), min εV (min ε1 ε2), max ϱV (max ϱ1 ϱ2), qV,
    max (max νV (max ν1 ν2)) M₀, mul_nonneg (le_max_of_le_left hC1) hCV, lt_min hδV
        (lt_min hl1 hl2),
    lt_min hεV (lt_min hε1 hε2), hqV, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hε
      hW εJ hεJ hJ q hq Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT lam hlam hlamle c hc f hfc H hfH
          ↦
      ?_⟩
  have hH : 0 ≤ H := (norm_nonneg _).trans
    (hfH ((0 : ι → ZMod (towerSize L N K)), Classical.arbitrary ι))
  have hM₀L : M₀ ≤ L * N :=
    ((le_max_right _ _).trans hN).trans (le_mul_of_one_le_left (Nat.zero_le N) (by omega))
  have hw := HV N K k Ω hgeom hkK ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) ϱ
    ((le_max_left _ _).trans hϱ) hsep o ho ho' F hF W ε hε0 (hε.trans (min_le_left _ _)) hW q hq
    Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ T hT lam hlam
    (hlamle.trans (min_le_left _ _)) c hc f hfc H hfH
  have hv := H1 N K k Ω hgeom hkK hM₀L
    (((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hN))
    (fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (((le_max_left _ _).trans (le_max_right _ _)).trans hϱ) (pow_nonneg (Nat.cast_nonneg L) j))
      (hsep j hj hjk x hx y hy)) o ho ho' F hF W ε hε0
    (hε.trans ((min_le_right _ _).trans (min_le_left _ _))) hW εJ hεJ hJ lam hlam
    (hlamle.trans ((min_le_right _ _).trans (min_le_left _ _))) c (T⁻¹ *ᵥ f) (CV * H) hw
  have hg := H2 N K k Ω hgeom hkK hM₀L
    (((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hN))
    (fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (((le_max_right _ _).trans (le_max_right _ _)).trans hϱ) (pow_nonneg (Nat.cast_nonneg L) j))
      (hsep j hj hjk x hx y hy)) o ho ho' F hF W ε hε0
    (hε.trans ((min_le_right _ _).trans (min_le_right _ _))) hW εJ hεJ hJ lam hlam
    (hlamle.trans ((min_le_right _ _).trans (min_le_right _ _))) c (T⁻¹ *ᵥ f) (CV * H) hw
  subst hWb hQ' hD hRℓ
  have hRp := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ
    (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z)) a
  have hbr := gaugeDefect_conjTranspose_eq_mul_conjTranspose_mulVec
    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)
    (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
        (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)
    (multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
        (fun c z ↦ Φ N K F W (layer k Ω c) z)) a) (torusHessianMatrix b τᵣ W)
    (torusDiffMatrix (fun l ↦ 𝒜 (W l))) _ P hRp.isSelfAdjoint isHermitian_multiscaleOperator
    (isHermitian_torusHessianMatrix b τᵣ W) rfl rfl hP (T⁻¹ *ᵥ f)
  have e1 : (2 : ℤ) - 1 = 1 := by norm_num
  have e2 : (2 : ℤ) - 2 = 1 - 1 := by norm_num
  refine ⟨fun z ↦ ?_, fun z μ' ↦ ?_⟩
  · have h := hv z
    rw [e1] at h
    exact (congrArg (fun v : (ι → ZMod (towerSize L N K)) × κ → ℂ ↦ ‖euclideanField v z‖)
      hbr).symm.trans_le (h.trans (mul_mul_mul_mul_mul_le_of_le (le_max_left _ _) hCV hεJ hH
        (zpow_pos (layerScale_pos hgeom.one_le z) _).le (Real.exp_pos _).le))
  · have h := hg z μ'
    rw [e2] at h
    exact (congrArg (fun v : (ι → ZMod (towerSize L N K)) × κ → ℂ ↦
      ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ v) (z, μ')‖) hbr).symm.trans_le
      (h.trans (mul_mul_mul_mul_mul_le_of_le (le_max_right _ _) hCV hεJ hH
        (zpow_pos (layerScale_pos hgeom.one_le z) _).le (Real.exp_pos _).le))

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of
`exists_norm_and_grad_gaugeDefect_conjTranspose_inv_torusHessian_add_le`. -/
example [Nonempty ι]
    [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C δ₀ εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < δ₀ ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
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
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ δ₀ →
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
      (∀ q, f q ≠ 0 → layerCorner L k Ω q.1.1 = c) →
      ∀ H : ℝ, (∀ l, ‖euclideanField f l‖ ≤ H) →
      (∀ z : ι → ZMod (towerSize L N K),
        ‖euclideanField (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
            ((torusHessianMatrix b τᵣ W * P)ᴴ *ᵥ (T⁻¹ *ᵥ f)) ⟨q, mem_univ _⟩) z‖ ≤
          C * εJ * H * layerScale L k Ω z ^ (1 : ℤ) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c))) ∧
      ∀ (z : ι → ZMod (towerSize L N K)) (μ' : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦
              ((torusHessianMatrix b τᵣ W * P)ᴴ *ᵥ (T⁻¹ *ᵥ f)) ⟨q, mem_univ _⟩) (z, μ')‖ ≤
          C * εJ * H * layerScale L k Ω z ^ ((1 : ℤ) - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c)) := by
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
  obtain ⟨C, δ₀, εs, ϱs, q₀, νs, hC0, hδ₀, hεs, hq₀, H⟩ :=
      exists_norm_and_grad_gaugeDefect_conjTranspose_inv_torusHessian_add_le b τ htr
    hb (by omega) ha hΦ hγ hε₁ hC proj hproj (2 * (Fintype.card ι + 1) * L) hR hKQ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨C, δ₀, min εs α₁, max ϱs ϱ₂, νs + ν₁, hC0, hδ₀, lt_min hεs hα₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεm hW εJ hεJ hJ Qb hQb ↦ ?_⟩
  exact H N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hεm.trans (min_le_left _ _)) hW εJ hεJ hJ
        q₀ (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

open scoped Matrix.Norms.L2Operator in
/-- **The field `t₁ = N₀ R Dᴴ G₀ r` at a source on one cell, in `Y₁` with covariant differences in
`X₀`, for a uniformly averaging frame and rows in the class, with the rate and the constants chosen
before the plaquette constant and the current constant** (the field `t₁` of
`inv_gaugeComplementHessian_add_mulVec_eq` at a source `f` on one cell, `w = G₀ f`,
`r = 𝒲 (R Dᴴ w)`): for `Φ` uniformly averaging at `Ad`, `L ≥ 2`, `a > 0`, `R ≥ 2` and `K_Q ≥ 0`
there is `μ₀ > 0` such that for every `0 < μ ≤ μ₀` there are `C ≥ 0`, `ε_* > 0`, `ϱ_*`, `q₀ > 0` and
`ν_*`, bound before the volume, the depth, the geometry, the separation, the background and the
rows, with: for every order, contour choice and `Qb` in `IsLevelBondRows` at the kernel of `Φ`, `R`,
`|q| ≤ q₀` and `K_Q`, at every background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current
at most `ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_*`, for every two-sided `N₀` (its existence is a premise), corner
`c` and `f` supported on the links based in the cell of `c` with `‖f‖ ≤ H`:
`‖t₁(z)‖ ≤ C ε_J H ℓ(z) e^{-(μ/256) D(z, c)}` and
`‖(D t₁)(z, μ')‖ ≤ C ε_J H ℓ(z)⁰ e^{-(μ/256) D(z, c)}`. Proof: `f` in `X₀` with the decay read at
the site (`exp_neg_mul_layerDist_layerCorner_le`, `layerDist_self`); `w = T⁻¹ f` in `X₂`
(`exists_rate_norm_inv_torusHessian_add_le`); `s₀ = R Dᴴ w` and `R Dᴴ T⁻¹ r` in `Y₁`
(`exists_norm_landau_codiff_inv_torusHessian_add_le_zpow` at `q = 0`); `r = 𝒲 s₀` in `X₀`
(`exists_norm_gaugeDefect_landau_conjTranspose_le_of_plaquette` at `m = 1`); the value of `t₁` by
`exists_rate_norm_mulVec_mulVec_le_two_mul_of_sub_mul_eq` at `p = 1`; `R Dᴴ T⁻¹ r = Θ₀ s₀`
(`exists_landau_codiff_inv_mul_gaugeDefect_eq_of_plaquette`) and the covariant differences by
`exists_rate_norm_grad_mulVec_mulVec_le_of_sub_mul_eq` at `p = 1`; `ε_* ≤ 1`. -/
theorem exists_rate_norm_and_grad_mulVec_landau_codiff_inv_torusHessian_add_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (R : ℕ) (hR : 2 ≤ R) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∃ C εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < εs ∧
    0 < q₀ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ q : ℝ, |q| ≤ q₀ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a R q KQ Qb →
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
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      ∀ N₀ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ * T⁻¹ *
          (torusHessianMatrix b τᵣ W * P))) * N₀ = Rℓ →
        N₀ * (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          T⁻¹ * (torusHessianMatrix b τᵣ W * P))) = Rℓ →
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
      (∀ q, f q ≠ 0 → layerCorner L k Ω q.1.1 = c) →
      ∀ H : ℝ, (∀ l, ‖euclideanField f l‖ ≤ H) →
      ∀ w r : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ, w = T⁻¹ *ᵥ f →
        r = (torusHessianMatrix b τᵣ W * P) *ᵥ ((Rℓ * Dᴴ) *ᵥ w) →
        (∀ z : ι → ZMod (towerSize L N K),
          ‖euclideanField (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
              (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r))) ⟨q, mem_univ _⟩) z‖ ≤
            C * εJ * H * layerScale L k Ω z ^ (1 : ℤ) *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c))) ∧
        ∀ (z : ι → ZMod (towerSize L N K)) (μ' : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
              fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r))) ⟨q, mem_univ _⟩) (z, μ')‖ ≤
            C * εJ * H * layerScale L k Ω z ^ ((1 : ℤ) - 1) *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c)) := by
  obtain ⟨CV, δV, εV, ϱV, qV, νV, hCV, hδV, hεV, hqV, HV⟩ :=
    exists_rate_norm_inv_torusHessian_add_le b τ htr hb hL ha hΦ hγ hε₁ hC₀ R hR hKQ
  obtain ⟨Cr, lr, εr, ϱr, νr, hCr, hlr, hεr, Hr⟩ :=
    exists_norm_gaugeDefect_landau_conjTranspose_le_of_plaquette b τ htr hb hL ha hΦ hγ hε₁
      hC₀ proj hproj 1
  obtain ⟨μa, hμa, Ha⟩ := exists_norm_landau_codiff_inv_torusHessian_add_le_zpow b τ htr hb hL ha
    hΦ hγ hε₁ hC₀ 0 (by norm_num) R hR hKQ
  obtain ⟨μ1, hμ1, H1⟩ := exists_rate_norm_mulVec_mulVec_le_two_mul_of_sub_mul_eq b τ htr hb hL ha
    hΦ hγ hε₁ hC₀ proj hproj 1 (by norm_num) R hR hKQ
  obtain ⟨μS, hμS, HS⟩ := exists_rate_norm_grad_mulVec_mulVec_le_of_sub_mul_eq b τ htr hb hL ha
    hΦ hγ hε₁ hC₀ proj hproj 1 (by norm_num) R hR hKQ
  obtain ⟨ϱI, εI, qI, νI, hεI, hqI, HI⟩ := exists_landau_codiff_inv_mul_gaugeDefect_eq_of_plaquette
      b
    τ htr hb hL ha hΦ hγ hε₁ hC₀ R
  refine ⟨min (min μa (min μ1 μS)) (min (256 * δV) (256 * lr)),
    lt_min (lt_min hμa (lt_min hμ1 hμS)) (lt_min (mul_pos (by norm_num) hδV)
      (mul_pos (by norm_num) hlr)),
    fun μ hμ hμμ ↦ ?_⟩
  obtain ⟨Ca, εa, ϱa, qa, νa, hCa, hεa, hqa, Ha'⟩ :=
    Ha μ hμ (hμμ.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨ε1, ϱ1, q1, ν1, hε1, hq1, H1'⟩ :=
    H1 μ hμ (hμμ.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  obtain ⟨CS, εS, ϱS, qS, νS, hCS, hεS, hqS, HS'⟩ :=
    HS μ hμ (hμμ.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hrateV : μ / 8 / 32 ≤ δV := by
    have h := hμμ.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [h]
  have hrateR : μ / 8 / 32 ≤ lr := by
    have h := hμμ.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [h]
  have hrate0 : 0 ≤ μ / 8 / 32 := by positivity
  have hKd : 0 ≤ Real.exp (μ / 8 / 32 * Fintype.card ι) := (Real.exp_pos _).le
  refine ⟨max (2 * (Ca * (Cr * CV))) (CS * (Ca * Real.exp (μ / 8 / 32 * Fintype.card ι) +
      2 * (Ca * (Cr * CV)))), min (min (min εV εr) (min εa ε1)) (min (min εS εI) 1),
    max (max (max ϱV ϱr) (max ϱa ϱ1)) (max ϱS ϱI), min (min qV (min qa q1)) (min qS qI),
    max (max (max νV νr) (max νa ν1)) (max νS νI),
    le_max_of_le_left (mul_nonneg zero_le_two (mul_nonneg hCa (mul_nonneg hCr hCV))),
    lt_min (lt_min (lt_min hεV hεr) (lt_min hεa hε1)) (lt_min (lt_min hεS hεI) one_pos),
    lt_min (lt_min hqV (lt_min hqa hq1)) (lt_min hqS hqI),
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hε hW εJ hεJ0 hεJ hJ q hq Qb hQb Wb
        hWb
      Q' hQ' D hD
      Rℓ hRℓ P hP T hT N₀ h₁ h₂ c hc f hfc H hfH w r hw hr ↦ ?_⟩
  have hεV' : ε ≤ εV := hε.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hεr' : ε ≤ εr := hε.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have hεa' : ε ≤ εa := hε.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hε1' : ε ≤ ε1 := hε.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  have hεS' : ε ≤ εS := hε.trans ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hεI' : ε ≤ εI := hε.trans ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have hJ1 : εJ ≤ ε1 := hεJ.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  have hJS : εJ ≤ εS := hεJ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hJ1' : εJ ≤ 1 := hεJ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hqV' : |q| ≤ qV := hq.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hqa' : |q| ≤ qa := hq.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hq1' : |q| ≤ q1 := hq.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  have hqS' : |q| ≤ qS := hq.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hqI' : |q| ≤ qI := hq.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hϱV : ϱV ≤ ϱ :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hϱ
  have hϱr : ϱr ≤ ϱ :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hϱ
  have hϱa : ϱa ≤ ϱ :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hϱ
  have hϱ1 : ϱ1 ≤ ϱ :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hϱ
  have hϱS : ϱS ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱI : ϱI ≤ ϱ := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  have hνV : νV ≤ N :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
  have hνr : νr ≤ N :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
  have hνa : νa ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
  have hν1 : ν1 ≤ N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
  have hνS : νS ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hνI : νI ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hH : 0 ≤ H := (norm_nonneg _).trans
    (hfH ((0 : ι → ZMod (towerSize L N K)), Classical.arbitrary ι))
  have hf0 : ∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField f l‖ ≤
      H * Real.exp (μ / 8 / 32 * Fintype.card ι) * layerScale L k Ω l.1 ^ (0 : ℤ) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c)) := fun l ↦ by
    by_cases hl : layerCorner L k Ω l.1 = c
    · have h1 := exp_neg_mul_layerDist_layerCorner_le hgeom hrate0 le_rfl l.1 c
      rw [hl, layerDist_self (Nat.cast_nonneg L), mul_zero, neg_zero, Real.exp_zero] at h1
      calc ‖euclideanField f l‖ ≤ H := hfH l
        _ = H * 1 := (mul_one H).symm
        _ ≤ H * (Real.exp (μ / 8 / 32 * Fintype.card ι) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c))) :=
          mul_le_mul_of_nonneg_left h1 hH
        _ = _ := by rw [zpow_zero]; ring
    · have hz : (fun i ↦ f (l, i)) = 0 :=
        funext fun i ↦ Classical.byContradiction fun hi ↦ hl (hfc (l, i) hi)
      have h0 : euclideanField f l = 0 := by
        rw [euclideanField, hz]
        exact WithLp.toLp_zero 2
      rw [h0, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hH hKd)
        (zpow_pos (layerScale_pos hgeom.one_le l.1) _).le) (Real.exp_pos _).le
  have hwb : ∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField w l‖ ≤
      CV * H * layerScale L k Ω l.1 ^ (1 + 1) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c)) := fun l ↦ by
    rw [hw]
    exact (HV N K k Ω hgeom hkK hνV ϱ hϱV hsep o ho ho' F hF W ε hε0 hεV' hW q hqV' Qb hQb Wb hWb Q'
        hQ' D hD Rℓ hRℓ T
      hT (μ / 8 / 32) hrate0 hrateV c hc f hfc H hfH l).trans_eq (by norm_num)
  have hrb : ∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField r l‖ ≤
      Cr * εJ * (CV * H) * layerScale L k Ω l.1 ^ (0 : ℤ) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c)) := fun l ↦ by
    rw [hr]
    exact (Hr N K k Ω hgeom hkK hνr ϱ hϱr hsep o ho ho' F hF W ε hε0 hεr' hW εJ hεJ0 hJ Q' hQ' D hD
        Rℓ hRℓ P hP
      (μ / 8 / 32) hrate0 hrateR c w (CV * H) (mul_nonneg hCV hH) hwb l.1 l.2).trans_eq
      (by norm_num)
  have hs0 : ∀ y : ι → ZMod (towerSize L N K), ‖euclideanField
      (fun q : (ι → ZMod (towerSize L N K)) × κ ↦ (Rℓ *ᵥ (Dᴴ *ᵥ w)) ⟨q, mem_univ _⟩) y‖ ≤
      Ca * (H * Real.exp (μ / 8 / 32 * Fintype.card ι)) * layerScale L k Ω y ^ (1 : ℤ) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c)) := fun y ↦ by
    rw [hw]
    exact (Ha' N K k Ω hgeom hkK hνa ϱ hϱa hsep o ho ho' F hF W ε hε0 hεa' hW q hqa' Qb hQb Wb hWb
        Q' hQ' D hD Rℓ hRℓ T
      hT c f (H * Real.exp (μ / 8 / 32 * Fintype.card ι)) hf0 y).trans_eq (by norm_num)
  have hσ : ∀ y : ι → ZMod (towerSize L N K), ‖euclideanField
      (fun q : (ι → ZMod (towerSize L N K)) × κ ↦ (Rℓ *ᵥ (Dᴴ *ᵥ (T⁻¹ *ᵥ r))) ⟨q, mem_univ _⟩) y‖ ≤
      Ca * (Cr * εJ * (CV * H)) * layerScale L k Ω y ^ (1 : ℤ) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c)) := fun y ↦
    (Ha' N K k Ω hgeom hkK hνa ϱ hϱa hsep o ho ho' F hF W ε hε0 hεa' hW q hqa' Qb hQb Wb hWb Q' hQ'
        D hD Rℓ hRℓ T hT c r
      (Cr * εJ * (CV * H)) hrb y).trans_eq (by norm_num)
  have ht1 := H1' N K k Ω hgeom hkK hν1 ϱ hϱ1 hsep o ho ho' F hF W ε hε0 hε1' hW εJ hεJ0 hJ1 hJ q
      hq1' Qb
    hQb Wb hWb Q'
    hQ' D hD Rℓ hRℓ P hP T hT N₀ h₁ h₂ c (Dᴴ *ᵥ (T⁻¹ *ᵥ r)) (Ca * (Cr * εJ * (CV * H))) hσ
  have hId := HI N K hνI k Ω hkK hgeom ϱ hϱI hsep o ho ho' F hF W
    (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right hεI'
      (pow_nonneg (layerScale_pos hgeom.one_le pl.site).le 2))) q KQ hqI' Qb hQb Wb hWb Q' hQ' D hD
          Rℓ hRℓ
    P hP T hT
  have hxy : Rℓ *ᵥ (Dᴴ *ᵥ (T⁻¹ *ᵥ r)) =
      (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ * T⁻¹ *
        (torusHessianMatrix b τᵣ W * P)) *ᵥ (Rℓ *ᵥ (Dᴴ *ᵥ w)) := by
    rw [← hId, hr]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hgr := HS' N K k Ω hgeom hkK hνS ϱ hϱS hsep o ho ho' F hF W ε hε0 hεS' hW εJ hεJ0 hJS hJ q
      hqS' Qb
    hQb Wb hWb Q'
    hQ' D hD Rℓ hRℓ P hP T hT N₀ h₁ h₂ c (Dᴴ *ᵥ (T⁻¹ *ᵥ r)) (Rℓ *ᵥ (Dᴴ *ᵥ w))
    (Ca * (Cr * εJ * (CV * H))) (Ca * (H * Real.exp (μ / 8 / 32 * Fintype.card ι))) hxy hσ hs0
  have hmv : (Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r) = Rℓ *ᵥ (Dᴴ *ᵥ (T⁻¹ *ᵥ r)) := (mulVec_mulVec _ _ _).symm
  rw [hmv]
  refine ⟨fun z ↦ (ht1 z).trans ?_, fun z μ' ↦ (hgr z μ').trans ?_⟩
  · exact two_mul_mul_mul_le_max_mul hεJ0 hH (zpow_pos (layerScale_pos hgeom.one_le z) _).le
      (Real.exp_pos _).le
  · exact mul_mul_add_two_mul_le_max_mul hCS hCa hCr hCV hεJ0 hJ1' hH
      (zpow_pos (layerScale_pos hgeom.one_le z) _).le (Real.exp_pos _).le

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of
`exists_rate_norm_and_grad_mulVec_landau_codiff_inv_torusHessian_add_le`. -/
example [Nonempty ι]
    [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∃ C εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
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
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      ∀ N₀ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ * T⁻¹ *
          (torusHessianMatrix b τᵣ W * P))) * N₀ = Rℓ →
        N₀ * (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          T⁻¹ * (torusHessianMatrix b τᵣ W * P))) = Rℓ →
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
      (∀ q, f q ≠ 0 → layerCorner L k Ω q.1.1 = c) →
      ∀ H : ℝ, (∀ l, ‖euclideanField f l‖ ≤ H) →
      ∀ w r : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ, w = T⁻¹ *ᵥ f →
        r = (torusHessianMatrix b τᵣ W * P) *ᵥ ((Rℓ * Dᴴ) *ᵥ w) →
        (∀ z : ι → ZMod (towerSize L N K),
          ‖euclideanField (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
              (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r))) ⟨q, mem_univ _⟩) z‖ ≤
            C * εJ * H * layerScale L k Ω z ^ (1 : ℤ) *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c))) ∧
        ∀ (z : ι → ZMod (towerSize L N K)) (μ' : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
              fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r))) ⟨q, mem_univ _⟩) (z, μ')‖ ≤
            C * εJ * H * layerScale L k Ω z ^ ((1 : ℤ) - 1) *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c)) := by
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
  obtain ⟨μ₀, hμ₀, H⟩ := exists_rate_norm_and_grad_mulVec_landau_codiff_inv_torusHessian_add_le b τ
      htr hb
    (by omega) ha hΦ hγ hε₁ hC proj hproj (2 * (Fintype.card ι + 1) * L) hR hKQ
  refine ⟨μ₀, hμ₀, fun μ hμ hμμ ↦ ?_⟩
  obtain ⟨C, εs, ϱs, q₀, νs, hC₀', hεs, hq₀, H'⟩ := H μ hμ hμμ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨C, min εs α₁, max ϱs ϱ₂, νs + ν₁, hC₀', lt_min hεs hα₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεm hW εJ hεJ0 hεJm hJ Qb hQb ↦ ?_⟩
  exact H' N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hεm.trans (min_le_left _ _)) hW εJ hεJ0
    (hεJm.trans (min_le_left _ _)) hJ q₀
    (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.mul_mul_mul_mul_mul_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_mul_mul_mul_mul_le_of_le

/-- info:
'LatticeGauge.Multiscale.two_mul_mul_mul_le_max_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.two_mul_mul_mul_le_max_mul

/-- info:
'LatticeGauge.Multiscale.mul_mul_add_two_mul_le_max_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_mul_add_two_mul_le_max_mul

/-- info:
'LatticeGauge.Multiscale.exists_norm_and_grad_gaugeDefect_conjTranspose_inv_torusHessian_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_and_grad_gaugeDefect_conjTranspose_inv_torusHessian_add_le

/-- info:
'LatticeGauge.Multiscale.exists_rate_norm_and_grad_mulVec_landau_codiff_inv_torusHessian_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_rate_norm_and_grad_mulVec_landau_codiff_inv_torusHessian_add_le
