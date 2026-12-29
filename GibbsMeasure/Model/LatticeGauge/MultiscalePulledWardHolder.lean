/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenSchauderHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledWardGradientZpow

/-!
# The transported Hölder norm of the covariant differences of the gauge directions

T. Bałaban, CMP 99 (1985), 389, (3.133), p. 422: the third entry asks the transported Hölder norm
(3.40) (p. 397) of the covariant differences of the columns of `H`, cut off by a smooth `ζ`
supported in the cube `Δ̃(y)`. The columns of the constrained minimiser of the pulled form are
`H_m e_c + A u - G̃ 𝒲 u` (`exists_eq_add_gaugeDefect_sub_and_mulVec_eq_wardCorrection`), with the
gauge directions `A u = D G′⁻¹ ℛ u` (`ℛ` the Landau projection). This file gives that norm for
the term `A u` at the print's objects: for a field `u ∈ Y_p` with `∇ u ∈ X_{p-1}`, the cut
covariant differences of every component of `A u` have the transported Hölder bound
`C(β, λ) (Z_β + Z) ℓ(y)^{p-β} |w|^β`, from the plaquettes and the current of the background; and
on the solutions of `u = s + Θ u` from the bounds of the source.

* `exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current`: the bound,
  at every rate `λ ≤ λ₀`, uniformly in `ε ≤ ε_*` and `ε_J ≤ ε_J*`;
  `pathHolonomy_smul_grad_inv_landau_sub_le_of_current_curved_witness`: its hypotheses together at a
  curved background, with the conclusion there.
* `exists_norm_pathHolonomy_smul_grad_landau_of_eq_add_gaugeDefect_zpow`: the same on the solutions
  of `u = s + Θ u` (the term `A u` of the columns `H_m e_c + A u - G̃ 𝒲 u`), at every weight `ℓ^p`
  with `|p - 1| ≤ 3`, from `‖s‖ ≤ A' ℓ^p e^{…}` and `‖D s‖ ≤ A₁ ℓ^{p-1} e^{…}`;
  `pathHolonomy_smul_grad_landau_of_eq_add_gaugeDefect_zpow_curved_witness`: its hypotheses on the
  background together at a curved background.
* `exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current_of_le`,
  `exists_norm_pathHolonomy_smul_grad_landau_of_eq_add_gaugeDefect_zpow_of_le`: the two bounds with
  one constant `C(β₀) ≥ 0` for all `0 ≤ β ≤ β₀ < 1` (the print's one constant `B₀(β₀)` of (3.43),
  p. 398); the two forms above are these at `β₀ = β`.

The bounds of the first item and their `_of_le` form are stated for a uniformly averaging frame
family (`IsUniformAveragingFrame`), every axial order and contour choice; the print's objects are
their instance (the examples after each).

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypotheses on the background are the plaquettes, in the
place of (3.35), and the bound `ε_J ℓ⁻³` of the current; the averages are the carrier's reading of
`Q_j(U)` of (3.15). The print bounds `‖ζ ∇H‖_β` through the series (3.130) in the norms of
(3.43)–(3.45) (p. 423); the term `A u` is bounded here through the Schauder identity and the first
entry of (3.43) for `G′`, at a source with bounded covariant differences.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.40)–(3.45), pp. 397–398, (3.116)–(3.133), pp. 418–422.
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

/-- **The transported Hölder bound of the cut covariant differences of the `1`-form
`A u = D G′⁻¹ ℛ u` for a uniformly averaging frame, with one constant for all exponents up to `β₀`**
(the third entry of T. Bałaban, CMP 99 (1985), 389, (3.133), p. 422, for the term `A u` of the
columns, with the one constant `B₀(β₀)` of (3.43), p. 398): for `Φ` uniformly averaging at `Ad`,
`L ≥ 2`, `a > 0`, a projection `π` with `τ (⁅x, y⁆ π z) = τ (⁅x, y⁆ z)`, an observation radius `R`
and every integer `p` there are `C(β, λ) ≥ 0` (`0 ≤ β < 1`), `λ₀ > 0`, `ϱ₀`, `ε_* > 0`, `ε_J* > 0`
and `ν₀`, bound before the volume, the depth, the geometry, the separation, the order, the contour
choice, the background, `β₀` and `β`, such that at every background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`,
`ε ≤ ε_*`, and current `‖J_π(l)‖ ≤ ε_J ℓ(l)⁻³`, `ε_J ≤ ε_J*`, every rate `0 ≤ λ ≤ λ₀` and every
field `u` with `‖u(y)‖ ≤ A₀ ℓ(y)^p e^{-λ D(y, c₀)}` and
`‖(D u)(y, ξ)‖ ≤ A₁ ℓ(y)^{p-1} e^{-λ D(y, c₀)}`, for every `0 ≤ β ≤ β₀ < 1`: `‖T_w (ζ D_{μ'} (A
u)(·, ν))(x_w) - (ζ D_{μ'} (A u)(·, ν))(x)‖ ≤ C(β₀, λ) (Z_β + Z) ℓ(y)^{1-β} |w|^β (A₀ + A₁)
ℓ(y)^{p-1} e^{-λ D(y, c₀)}`. Proof:
`IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_covariantStep_inv_landau_of_le` at
`ε' = ε + C_b (2 ε_J + (2 ‖π‖ + 4) d L⁴ ε²)` (`exists_pos_forall_add_mul_add_mul_sq_le`), the
divergence of the plaquettes by `norm_plaquetteDivergence_adjointColour_le_of_current`. -/
theorem exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current_of_le
    [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (R : ℕ)
    (p : ℤ) :
    ∃ Cf : ℝ → ℝ → ℝ, ∃ lam₀ ϱ₀ εs εJs : ℝ, ∃ ν₀ : ℕ, 0 < lam₀ ∧ 0 < εs ∧ 0 < εJs ∧
    (∀ β lam : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β lam) ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u : (ι → ZMod (towerSize L N K)) × κ → ℂ)
        (A₀ A₁ : ℝ), 0 ≤ A₀ → 0 ≤ A₁ →
      (∀ y, ‖euclideanField u y‖ ≤ A₀ * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      (∀ y ξ, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ u) (y, ξ)‖ ≤
        A₁ * layerScale L k Ω y ^ (p - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ 𝒜 (W l)) x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
            euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
              (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)⁻¹ *ᵥ
                  fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ Φ N K F W (layer k Ω c) z)) a *ᵥ
                      fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2))
            (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
        ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
            (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
              ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                  (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)⁻¹ *ᵥ
                fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                  (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                    (cellKernelMatrix L k Ω
                      (fun c z ↦ Φ N K F W (layer k Ω c) z)) a *ᵥ
                    fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2)) (x, μ')‖ ≤
        Cf β₀ lam * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          ((A₀ + A₁) * layerScale L k Ω y ^ (p - 1) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) := by
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨Cf, lam₀, ϱ₀, ε₂, ν₀, hlam₀, hε₂, hCf, H⟩ :=
    hΦ.exists_norm_pathHolonomy_smul_covariantStep_inv_landau_of_le hγ hε₁ hC₀ hCad hρ hL ha R p
  have hCb : 0 ≤ ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hK : 0 ≤ (2 * ‖proj‖ + 4) * Fintype.card ι * (L : ℝ) ^ 4 := by positivity
  obtain ⟨εs, εJs, hεs, hεJs, HS⟩ := exists_pos_forall_add_mul_add_mul_sq_le hCb hK hε₂
  refine ⟨Cf, lam₀, max ϱ₀ (2 * (L : ℝ)), εs, εJs, max ν₀ M₀, hlam₀, hεs, hεJs, hCf,
    fun N K _ k Ω hgeom hkK hν hsep o ho ho' F hF W ε hε hεε hW εJ hεJ hεJε hJ lam hlam hlamle c₀ u
      A₀ A₁ hA₀ hA₁ hu hdu β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w ↦ ?_⟩
  have hsep₀ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y := fun j hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (Nat.cast_nonneg L) j)) (hsep j hj hjk x hx y hy)
  have hε' := HS ε εJ hε hεε hεJ hεJε
  have hD := fun l ↦ norm_plaquetteDivergence_adjointColour_le_of_current b
    (τ := τᵣ) (fun x y ↦ congrArg Complex.re (htr x y)) hb proj hproj (by omega : 1 ≤ L)
    hgeom.nested hsep (le_max_right _ _) W hε hW hJ l
  have hX : 0 ≤ (∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      (2 * εJ + (2 * ‖proj‖ + 4) * Fintype.card ι * (L : ℝ) ^ 4 * ε ^ 2) := by positivity
  have hM₀L : M₀ ≤ L * N :=
    ((le_max_right _ _).trans hν).trans (le_mul_of_one_le_left (Nat.zero_le N) (by omega))
  have key := H N K k Ω hgeom hkK hM₀L ((le_max_left _ _).trans hν) hsep₀ o ho ho' F hF W _
    (add_nonneg hε hX) hε'
    (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hX)
      (sq_nonneg _)))
    (fun l ↦ (hD l).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left hε)
      (pow_nonneg (layerScale_pos (by omega : 0 < L) _).le 3)))
    lam hlam hlamle c₀ u A₀ A₁ hA₀ hA₁ hu hdu β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ'
    x w
  rw [covariantStep_mulVec_eq_torusDiffMatrix_mulVec] at key
  exact key

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of
`exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current_of_le`. -/
example
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (R : ℕ) (p : ℤ) :
    ∃ Cf : ℝ → ℝ → ℝ, ∃ lam₀ ϱ₀ εs εJs : ℝ, ∃ ν₀ : ℕ, 0 < lam₀ ∧ 0 < εs ∧ 0 < εJs ∧
    (∀ β lam : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β lam) ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u : (ι → ZMod (towerSize L N K)) × κ → ℂ)
        (A₀ A₁ : ℝ), 0 ≤ A₀ → 0 ≤ A₁ →
      (∀ y, ‖euclideanField u y‖ ≤ A₀ * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      (∀ y ξ, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ u) (y, ξ)‖ ≤
        A₁ * layerScale L k Ω y ^ (p - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ 𝒜 (W l)) x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
            euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
              (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                  fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                      fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2))
            (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
        ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
            (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
              ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                  (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                    (cellKernelMatrix L k Ω
                      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                    fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2)) (x, μ')‖ ≤
        Cf β₀ lam * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          ((A₀ + A₁) * layerScale L k Ω y ^ (p - 1) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) := by
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨Cf, lam₀, ϱ₀, εs, εJs, ν₀, h1, h2, h3, h4, H⟩ :=
    exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current_of_le b τ htr hb
      hL ha hΦ hγ hε₁ hC proj hproj R p
  exact ⟨Cf, lam₀, ϱ₀, εs, εJs, ν₀, h1, h2, h3, h4, fun N K _ k Ω hgeom hkK hν hsep ↦
    H N K k Ω hgeom hkK hν hsep univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
      contourFamily isContourChoice_contourFamily⟩

/-- **The transported Hölder bound of the cut covariant differences of the `1`-form
`A u = D G′⁻¹ ℛ u` for a uniformly averaging frame** (the third entry of T. Bałaban, CMP 99 (1985),
389, (3.133), p. 422, for the term `A u` of the columns, at a field `u` with bounded covariant
differences; the cutoff `ζ` supported within `R ℓ(y)` of `y` with its Hölder constant at the scale
`ℓ(y)`): the bound of `exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current_of_le` at
`β₀ = β`, `C(β, λ) (Z_β + Z) ℓ(y)^{1-β} |w|^β (A₀ + A₁) ℓ(y)^{p-1} e^{-λ D(y, c₀)}`. At `p = -1`
(the weight of the solutions of the columns) the factor is `ℓ(y)^{-1-β}`, the weight of (3.133). -/
theorem exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current
    [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (R : ℕ)
    (p : ℤ) :
    ∃ Cf : ℝ → ℝ → ℝ, ∃ lam₀ ϱ₀ εs εJs : ℝ, ∃ ν₀ : ℕ, 0 < lam₀ ∧ 0 < εs ∧ 0 < εJs ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u : (ι → ZMod (towerSize L N K)) × κ → ℂ)
        (A₀ A₁ : ℝ), 0 ≤ A₀ → 0 ≤ A₁ →
      (∀ y, ‖euclideanField u y‖ ≤ A₀ * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      (∀ y ξ, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ u) (y, ξ)‖ ≤
        A₁ * layerScale L k Ω y ^ (p - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ 𝒜 (W l)) x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
            euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
              (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)⁻¹ *ᵥ
                  fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ Φ N K F W (layer k Ω c) z)) a *ᵥ
                      fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2))
            (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
        ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
            (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
              ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                  (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)⁻¹ *ᵥ
                fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                  (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                    (cellKernelMatrix L k Ω
                      (fun c z ↦ Φ N K F W (layer k Ω c) z)) a *ᵥ
                    fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2)) (x, μ')‖ ≤
        Cf β lam * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          ((A₀ + A₁) * layerScale L k Ω y ^ (p - 1) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) := by
  obtain ⟨Cf, lam₀, ϱ₀, εs, εJs, ν₀, h1, h2, h3, -, H⟩ :=
    exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current_of_le b τ htr hb hL ha hΦ hγ
      hε₁ hC₀ proj hproj R p
  exact ⟨Cf, lam₀, ϱ₀, εs, εJs, ν₀, h1, h2, h3, fun N K _ k Ω hgeom hkK hν hsep o ho ho' F hF W ε hε
    hεε hW εJ hεJ hεJε hJ lam hlam hlamle c₀ u A₀ A₁ hA₀ hA₁ hu hdu β hβ0 hβ1 ↦ H N K k Ω hgeom hkK
    hν hsep o ho ho' F hF W ε hε hεε hW εJ hεJ hεJε hJ lam hlam hlamle c₀ u A₀ A₁ hA₀ hA₁ hu hdu β β
    hβ0 le_rfl hβ1⟩

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of `exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current`. -/
example
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (R : ℕ) (p : ℤ) :
    ∃ Cf : ℝ → ℝ → ℝ, ∃ lam₀ ϱ₀ εs εJs : ℝ, ∃ ν₀ : ℕ, 0 < lam₀ ∧ 0 < εs ∧ 0 < εJs ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u : (ι → ZMod (towerSize L N K)) × κ → ℂ)
        (A₀ A₁ : ℝ), 0 ≤ A₀ → 0 ≤ A₁ →
      (∀ y, ‖euclideanField u y‖ ≤ A₀ * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      (∀ y ξ, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ u) (y, ξ)‖ ≤
        A₁ * layerScale L k Ω y ^ (p - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ 𝒜 (W l)) x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
            euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
              (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                  fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                      fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2))
            (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
        ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
            (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
              ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                  (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                    (cellKernelMatrix L k Ω
                      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                    fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2)) (x, μ')‖ ≤
        Cf β lam * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          ((A₀ + A₁) * layerScale L k Ω y ^ (p - 1) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) := by
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨Cf, lam₀, ϱ₀, εs, εJs, ν₀, h1, h2, h3, H⟩ :=
    exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current b τ htr hb hL ha
      hΦ hγ hε₁ hC proj hproj R p
  exact ⟨Cf, lam₀, ϱ₀, εs, εJs, ν₀, h1, h2, h3, fun N K _ k Ω hgeom hkK hν hsep ↦
    H N K k Ω hgeom hkK hν hsep univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
      contourFamily isContourChoice_contourFamily⟩

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_pathHolonomy_smul_grad_landau_of_eq_add_gaugeDefect_zpow` (its
readings of the print).

**The transported Hölder bound of the cut covariant differences of the term `A u` of the Ward
correction on the solutions of `u = s + Θ u` at the print's objects, with one constant `B₀(β₀)` for
all `0 ≤ β ≤ β₀ < 1`** (the form of
`exists_norm_pathHolonomy_smul_grad_landau_of_eq_add_gaugeDefect_zpow` with the one constant of
T. Bałaban, CMP 99 (1985), 389, (3.43), p. 398, in the third entry of (3.133), p. 422, for the term
`A u` of the columns): for `L ≥ 3`, `a > 0`, an observation radius `R` and every integer `p` with
`|p - 1| ≤ 3` there is `μ₀ > 0` such that for every `0 < μ ≤ μ₀` there are a function
`C(β) ≥ 0` (`0 ≤ β < 1`), `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, bound before the volume, the
depth, the geometry, the separation, the background, `β₀` and `β`, such that under the hypotheses of
that theorem, for every `0 ≤ β ≤ β₀ < 1`, its bound holds with `C(β₀)`. Proof: the proof of that
theorem with `exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current_of_le` at `(β₀, β)`;
`C(β) = 3 C(β, μ/256) ≥ 0`. -/
theorem exists_norm_pathHolonomy_smul_grad_landau_of_eq_add_gaugeDefect_zpow_of_le
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (R : ℕ) :
    ∀ p : ℤ, (p - 1).natAbs ≤ 3 →
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ Cf : ℝ → ℝ, ∃ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧ 0 < εJs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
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
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ)
          (A' A₁ : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜
                                  (W l)) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l))
                                      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                          contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦ ((multiscaleLandauProjection univ L k Ω
                (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                    contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        N K))) κ → _)))
                            * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                    contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                ((torusHessianMatrix b τᵣ W
                    * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜
                        (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                            contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L N
                                K)) × κ ↦
                  ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k
                      Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun
                          y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        (∀ (y : ι → ZMod (towerSize L N K)) (ξ : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ s) (y, ξ)‖ ≤
            A₁ * layerScale L k Ω y ^ (p - 1) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
        ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
          0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
          (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
          (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
            layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
        ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ 𝒜 (W l)) x w :
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s' ↦
                (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                    fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                      (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                        (cellKernelMatrix L k Ω
                          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                        fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s'.1, ν), s'.2))
              (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s' ↦
              (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                  fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                      fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s'.1, ν), s'.2)) (x, μ')‖ ≤
          Cf β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
            ((A' + A₁) * layerScale L k Ω y ^ (p - 1) *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) := by
  intro p hp
  have hL2 : 2 ≤ L := by omega
  have hL0 : 0 < L := by omega
  refine (exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub_zpow b τ htr hb (ι := ι) (κ := κ)
    hL ha proj hproj p hp).elim fun μ₁ h₁ ↦ ?_
  refine (exists_rate_norm_grad_le_of_eq_add_gaugeDefect_sub_zpow b τ htr hb (ι := ι) (κ := κ)
    hL ha proj hproj p hp).elim fun μ₂ h₂ ↦ ?_
  have hcbW : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γΦW, εΦW, ϱΦW, hγΦW, hεΦW, hΦW⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcbW
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
        (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hCΦW : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨Cn, lamn, ϱn, εn, εJn, νn, hlamn, hεn, hεJn, hCn, Hn⟩ :=
    exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current_of_le b τ htr hb hL2 ha hΦW
      hγΦW hεΦW hCΦW proj hproj R p
  refine ⟨min (min μ₁ μ₂) (256 * lamn), lt_min (lt_min h₁.1 h₂.1) (mul_pos (by norm_num) hlamn),
    fun μ hμ hμ₀ ↦ ?_⟩
  refine (h₁.2 μ hμ (hμ₀.trans ((min_le_left _ _).trans (min_le_left _ _)))).elim
    fun εs₁ h ↦ h.elim fun ϱs₁ h ↦ h.elim fun νs₁ H₁ ↦ ?_
  refine (h₂.2 μ hμ (hμ₀.trans ((min_le_left _ _).trans (min_le_right _ _)))).elim
    fun εs₂ h ↦ h.elim fun ϱs₂ h ↦ h.elim fun νs₂ H₂ ↦ ?_
  have hr : 0 ≤ μ / 8 / 32 := (div_pos (div_pos hμ (by norm_num)) (by norm_num)).le
  have hrl : μ / 8 / 32 ≤ lamn := by
    linarith only [hμ₀.trans (min_le_right _ _)]
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ → ℝ, ∀ β, Cf β = 3 * Cn β (μ / 8 / 32) := ⟨_, fun _ ↦ rfl⟩
  refine ⟨Cf, min (min εs₁ εs₂) εn, min (min εs₁ εs₂) εJn, max (max ϱs₁ ϱs₂) ϱn,
    max (max νs₁ νs₂) νn, lt_min (lt_min H₁.1 H₂.1) hεn, lt_min (lt_min H₁.1 H₂.1) hεJn,
    fun β hβ0 hβ1 ↦ by rw [hCf]; exact mul_nonneg (by norm_num) (hCn β _ hβ0 hβ1),
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb c₀ u s A' A₁ hu hs
      hds β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w ↦ ?_⟩
  have hN₁ : νs₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN₂ : νs₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNn : νn ≤ N := (le_max_right _ _).trans hN
  have hϱ₁ : ϱs₁ ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ₂ : ϱs₂ ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱn : ϱn ≤ ϱ := (le_max_right _ _).trans hϱ
  have hε₁ : ε ≤ εs₁ := hεs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₂ : ε ≤ εs₂ := hεs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεn' : ε ≤ εn := hεs.trans (min_le_right _ _)
  have hεJ₁ : εJ ≤ εs₁ := hεJs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεJ₂ : εJ ≤ εs₂ := hεJs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεJn' : εJ ≤ εJn := hεJs.trans (min_le_right _ _)
  have hsepn : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱn * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y := fun j hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱn (pow_nonneg (Nat.cast_nonneg L) j))
      (hsep j hj hjk x hx y hy)
  have hA' : 0 ≤ A' := by
    have h1 := (norm_nonneg _).trans (hs c₀)
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos (layerScale_pos hL0 c₀) _)
      (Real.exp_pos _))
  have hA₁ : 0 ≤ A₁ := by
    have h1 := (norm_nonneg _).trans (hds c₀ (Classical.arbitrary ι))
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos (layerScale_pos hL0 c₀) _)
      (Real.exp_pos _))
  have hu₁ := H₁.2 N K k Ω hgeom hkK hN₁ ϱ hϱ₁ hsep W ε hε0 hε₁ hW εJ hεJ hεJ₁ hJ Qb hQb c₀ u s A'
    hu hs
  have hdu := H₂.2 N K k Ω hgeom hkK hN₂ ϱ hϱ₂ hsep W ε hε0 hε₂ hW εJ hεJ hεJ₂ hJ Qb hQb c₀ u s A'
    A₁ hu hs hds
  have h2 : 2 * A' ≤ 2 * A' + 2 * A₁ := le_add_of_nonneg_right (by positivity)
  have key := Hn N K k Ω hgeom hkK hNn hsepn univ.toList (nodup_toList _)
      (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
    isContourChoice_contourFamily W ε hε0 hεn' hW εJ hεJ hεJn' hJ (μ / 8 / 32) hr hrl
    c₀ u (2 * A' + 2 * A₁) (A₁ + A') (by positivity) (by positivity)
    (fun z ↦ (hu₁ z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2
      (zpow_nonneg (layerScale_pos hL0 z).le _)) (Real.exp_pos _).le))
    hdu β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
  refine key.trans_eq ?_
  rw [hCf]
  ring

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35), with the bound `ε_J ℓ⁻³` of the current; `L ≥ 3`; the sources `s` at the weight
`ℓ^p` with covariant differences at `ℓ^{p-1}`; the cutoff and the Hölder quotient as in
`exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current`.

**The transported Hölder bound of the cut covariant differences of the term `A u` of the Ward
correction on the solutions of `u = s + Θ u` at the print's objects** (the third entry of
T. Bałaban, CMP 99 (1985), 389, (3.133), p. 422, for the term `A u`, `A = D G′⁻¹ ℛ`, of the
columns `H_m e_c + A u - G̃ 𝒲 u`; the Hölder form of the first conjunct of
`exists_norm_grad_wardCorrection_hessianCurlDefect_le_zpow`): for `L ≥ 3`, `a > 0`, an observation
radius `R` and every integer `p` with `|p - 1| ≤ 3` there is `μ₀ > 0` such that for every
`0 < μ ≤ μ₀` there are a function `C(β)`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, depending on
`d`, `L`, `a`, `R`, `p`, `μ` and the colour algebra with `b`, `τ`, `π`, bound before the volume,
the depth, the geometry, the separation and the background, such that at every background with
`‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_J*`, every
solution of `u = s + Θ u` with `‖s(y)‖ ≤ A' ℓ(y)^p e^{-(μ/256) D(y, c₀)}` and
`‖(D s)(y, ξ)‖ ≤ A₁ ℓ(y)^{p-1} e^{-(μ/256) D(y, c₀)}` has, for every `0 ≤ β < 1`, observation site
`y`, cutoff `ζ`, directions `ν`, `μ'`, site `x` and word `w`,
`‖T_w (ζ D_{μ'} (A u)(·, ν))(x_w) - (ζ D_{μ'} (A u)(·, ν))(x)‖ ≤
C(β) (Z_β + Z) ℓ(y)^{1-β} |w|^β (A' + A₁) ℓ(y)^{p-1} e^{-(μ/256) D(y, c₀)}`. At `p = -1` the factor
is `ℓ(y)^{-1-β}`, the weight of the third entry of (3.133). Proof: the value
`‖u‖ ≤ 2 A' ℓ^p e^{…}` (`exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub_zpow`) and the
covariant differences `‖D u‖ ≤ (A₁ + A') ℓ^{p-1} e^{…}`
(`exists_rate_norm_grad_le_of_eq_add_gaugeDefect_sub_zpow`) of the solution, read with the norms
`2 A' + 2 A₁` and `A₁ + A'`, in
`exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current` at the rate
`μ/256`; `μ₀ = min(μ₀(u), μ₀(D u), 256 λ₀)`, `C(β) = 3 C(β, μ/256)`. -/
theorem exists_norm_pathHolonomy_smul_grad_landau_of_eq_add_gaugeDefect_zpow
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (R : ℕ) :
    ∀ p : ℤ, (p - 1).natAbs ≤ 3 →
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ Cf : ℝ → ℝ, ∃ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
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
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ)
          (A' A₁ : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜
                                  (W l)) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l))
                                      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                          contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦ ((multiscaleLandauProjection univ L k Ω
                (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                    contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        N K))) κ → _)))
                            * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                    contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                ((torusHessianMatrix b τᵣ W
                    * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜
                        (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                            contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L N
                                K)) × κ ↦
                  ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k
                      Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun
                          y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        (∀ (y : ι → ZMod (towerSize L N K)) (ξ : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ s) (y, ξ)‖ ≤
            A₁ * layerScale L k Ω y ^ (p - 1) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ β : ℝ, 0 ≤ β → β < 1 →
        ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
          0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
          (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
          (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
            layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
        ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ 𝒜 (W l)) x w :
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s' ↦
                (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                    fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                      (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                        (cellKernelMatrix L k Ω
                          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                        fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s'.1, ν), s'.2))
              (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s' ↦
              (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                  fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                      fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s'.1, ν), s'.2)) (x, μ')‖ ≤
          Cf β * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
            ((A' + A₁) * layerScale L k Ω y ^ (p - 1) *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) := by
  intro p hp
  obtain ⟨μ₀, hμ₀, H⟩ :=
    exists_norm_pathHolonomy_smul_grad_landau_of_eq_add_gaugeDefect_zpow_of_le b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj R p hp
  refine ⟨μ₀, hμ₀, fun μ hμ hμμ ↦ ?_⟩
  obtain ⟨Cf, εs, εJs, ϱs, νs, h1, h2, -, H'⟩ := H μ hμ hμμ
  exact ⟨Cf, εs, εJs, ϱs, νs, h1, h2, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ
    hεJs hJ Qb hQb c₀ u s A' A₁ hu hs hds β hβ0 hβ1 ↦ H' N K k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0
    hεs hW εJ hεJ hεJs hJ Qb hQb c₀ u s A' A₁ hu hs hds β β hβ0 le_rfl hβ1⟩

end Regime

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

variable (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- Said first: a WITNESS, at the curved background of `exists_curved_plaquette_current_depth_one`
at the theorem's thresholds `min ε_* ε_J*` (the `2 × 2` matrices, depth `K = k = 1`).

**The hypotheses of
`exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current` hold together at
a curved background, and its conclusion holds there**, for every rate
`0 ≤ λ ≤ λ₀`, every field `u` with the weighted bounds of `u` and `D u`, every `0 ≤ β < 1` and every
cutoff with the support and Hölder hypotheses.

Exercises: (i) premise satisfiability of the theorem, jointly, at one curved background;
(iii) non-degeneracy: the curvature, `ε > 0` and a coarse bond are stated in the same example. Not
(ii). NOT shown: `ε_J > 0`, a nonzero `u`, a nonzero cutoff or a lower bound. -/
theorem pathHolonomy_smul_grad_inv_landau_sub_le_of_current_curved_witness {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (R : ℕ)
    (p : ℤ) :
    ∃ Cf : ℝ → ℝ → ℝ, ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 Ω pl.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L (N + 1) 1)) (u : (ι → ZMod (towerSize L (N + 1) 1)) × κ → ℂ)
        (A₀ A₁ : ℝ), 0 ≤ A₀ → 0 ≤ A₁ →
      (∀ y, ‖euclideanField u y‖ ≤ A₀ * layerScale L 1 Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) →
      (∀ y ξ, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ u) (y, ξ)‖ ≤
        A₁ * layerScale L 1 Ω y ^ (p - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L (N + 1) 1)) (ζ : (ι → ZMod (towerSize L (N + 1) 1)) → ℂ)
        (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L 1 Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L 1 Ω y →
          layerScale L 1 Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L (N + 1) 1)) (w : List (ι × Bool)),
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1)) (fun l ↦ 𝒜 (W l)) x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1)) x w) •
            euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
              (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω
                    (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
                  fun q : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
                    (multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L 1 Ω
                        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a *ᵥ
                      fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2))
            (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1)) x w, μ')) -
        ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
            (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
              ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω
                  (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
                fun q : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
                  (multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l))
                    (cellKernelMatrix L 1 Ω
                      (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a *ᵥ
                    fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2)) (x, μ')‖ ≤
        Cf β lam * (Zβ + Z) * layerScale L 1 Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          ((A₀ + A₁) * layerScale L 1 Ω y ^ (p - 1) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hcbX : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖ := by positivity
  obtain ⟨γΦX, εΦX, ϱΦX, hγΦX, hεΦX, hΦX⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcbX
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
        (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hCΦX : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖) * gaugeAverageConst (Fintype.card ι) *
      (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨Cf, lam₀, ϱ₀, εs, εJs, ν₁, hlam₀, hεs, hεJs, H⟩ :=
    exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current b τ htr hb hL ha hΦX hγΦX hεΦX
      hCΦX proj hproj R p
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs', hJ0, hJs', hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν ν₁ (lt_min hεs hεJs) proj
  refine ⟨Cf, lam₀, hlam₀, ν₁, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ, ?_⟩
  intro lam hlam hlamle c₀ u A₀ A₁ hA₀ hA₁ hu hdu β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
  exact H (ν₁ + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ ν₁) (hsep ϱ₀) univ.toList (nodup_toList _)
      (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε.le
    (hεs'.trans (min_le_left _ _)) hW εJ hJ0 (hJs'.trans (min_le_right _ _)) hJ lam hlam hlamle c₀
    u A₀ A₁ hA₀ hA₁ hu hdu β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w

open scoped Matrix.Norms.L2Operator in
/-- Said first: a WITNESS, at the curved background of `exists_curved_plaquette_current_depth_one`
at the theorem's thresholds `min ε_* ε_J*` (the `2 × 2` matrices, depth `K = k = 1`), at the
theorem's largest rate `μ = μ₀`, at every weight `p` with `|p - 1| ≤ 3`.

**The hypotheses of
`exists_norm_pathHolonomy_smul_grad_landau_of_eq_add_gaugeDefect_zpow` on the
background hold together at a curved background, and its conclusion holds there** for every
solution of `u = s + Θ u` with the weighted bounds of `s` and `D s` at `ℓ^p` and `ℓ^{p-1}`, every
`0 ≤ β < 1` and every cutoff with the support and Hölder hypotheses.

Exercises: (i) premise satisfiability of the theorem's hypotheses on the background and the
objects, jointly, at one curved background; its numeric regime is compiled in its proof; (iii)
non-degeneracy: the curvature, `ε > 0` and a coarse bond are stated in the same example. Not (ii).
NOT shown: `ε_J > 0`, a solution `u`, a nonzero cutoff or a lower bound. -/
theorem pathHolonomy_smul_grad_landau_of_eq_add_gaugeDefect_zpow_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (R : ℕ) (p : ℤ) (hp : (p - 1).natAbs ≤ 3) :
    ∃ μ : ℝ, ∃ Cf : ℝ → ℝ, 0 < μ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 Ω pl.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) (((ι →
        ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ, Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^
        (Fintype.card ι * (r.1.1.1.1 : ℕ)) * LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 -
        r.1.1.1.1)) (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1)) (⟨towerIndex L (N + 1) 1
        (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))) → ∀ (c₀ : ι →
        ZMod (towerSize L (N + 1) 1)) (u s : (ι → ZMod (towerSize L (N + 1) 1)) × κ → ℂ) (A' A₁ :
        ℝ), u = s + (fun w : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦ ((multiscaleLandauProjection
        univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1)
        1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z
        𝒜)) a)⁻¹ *ᵥ ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
        (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z
        𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦ ((multiscaleLandauProjection
        univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1)
        1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩
        - ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z
        ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦
        ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦
        gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ ((torusHessianMatrix b τᵣ
        W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ fun l' ↦ (((1 - constrainedMinimizer
        (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦
        gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a + (hessianCurlDefect b τ htr
        hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id (Subtype.val : BondOn (univ :
        Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) * (Qb.submatrix id (Subtype.val : BondOn
        (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _))) * (multiscaleOneFormOperator
        univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1)
        1 contourFamily 1 Ω W c z 𝒜)) Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val
        Subtype.val)⁻¹) *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ ↦
        ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L 1
        Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1
        contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
        ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦
        gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦ u y.1) ⟨q, mem_univ
        _⟩)) j.1) ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) → (∀ y, ‖euclideanField s y‖ ≤
        A' * layerScale L 1 Ω y ^ p * Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y
        c₀))) → (∀ (y : ι → ZMod (towerSize L (N + 1) 1)) (ξ : ι), ‖euclideanField (torusDiffMatrix
        (fun l ↦ 𝒜 (W l)) *ᵥ s) (y, ξ)‖ ≤ A₁ * layerScale L 1 Ω y ^ (p - 1) * Real.exp (-(μ / 8 / 32
        * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod
        (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) → ∀ β : ℝ, 0 ≤ β → β < 1 → ∀ (y : ι → ZMod
        (towerSize L (N + 1) 1)) (ζ : (ι → ZMod (towerSize L (N + 1) 1)) → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ →
        (∀ z, ‖ζ z‖ ≤ Z) → (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L 1 Ω y) → (∀ z z',
        torusDist z z' ≤ layerScale L 1 Ω y → layerScale L 1 Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist
        z z' ^ β) → ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L (N + 1) 1)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1)) (fun l ↦ 𝒜 (W l)) x w
        : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) : EuclideanSpace ℂ κ →L[ℂ]
        EuclideanSpace ℂ κ) (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1)) x w)
        • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s' ↦ (torusDiffMatrix (fun l ↦ 𝒜
        (W l)) *ᵥ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦
        gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod
        (towerSize L (N + 1) 1)) × κ ↦ (multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z
        𝒜)) a *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s'.1, ν), s'.2)) (pathEnd (Pi.single · 1 : ι → ι
        → ZMod (towerSize L (N + 1) 1)) x w, μ')) - ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜
        (W l)) *ᵥ fun s' ↦ (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ ((multiscaleOperator L 1 Ω (fun l ↦
        𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω
        W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
        (multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦
        gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a *ᵥ fun y ↦ u y.1) ⟨q, mem_univ
        _⟩)) ((s'.1, ν), s'.2)) (x, μ')‖ ≤ Cf β * (Zβ + Z) * layerScale L 1 Ω y ^ (1 - β) *
        (w.length : ℝ) ^ β * ((A' + A₁) * layerScale L 1 Ω y ^ (p - 1) * Real.exp (-(μ / 8 / 32 *
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize
        L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_norm_pathHolonomy_smul_grad_landau_of_eq_add_gaugeDefect_zpow
    b τ htr hb (ι := ι) (κ := κ) hL ha proj hproj R p hp).elim fun μ h ↦ ?_
  refine (h.2 μ h.1 le_rfl).elim fun Cf h' ↦ h'.elim fun εs h' ↦ h'.elim fun εJs h' ↦
    h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs', hJ0, hJs', hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs (lt_min H.1 H.2.1) proj
  exact ⟨μ, Cf, h.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le
      (hεs'.trans (min_le_left _ _)) hW εJ hJ0 (hJs'.trans (min_le_right _ _)) hJ⟩
end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_landau_of_eq_add_gaugeDefect_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_landau_of_eq_add_gaugeDefect_zpow

/-- info:
'LatticeGauge.Multiscale.pathHolonomy_smul_grad_inv_landau_sub_le_of_current_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pathHolonomy_smul_grad_inv_landau_sub_le_of_current_curved_witness

/-- info:
'LatticeGauge.Multiscale.pathHolonomy_smul_grad_landau_of_eq_add_gaugeDefect_zpow_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pathHolonomy_smul_grad_landau_of_eq_add_gaugeDefect_zpow_curved_witness

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current_of_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_landau_of_eq_add_gaugeDefect_zpow_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_landau_of_eq_add_gaugeDefect_zpow_of_le
