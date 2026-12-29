/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleConstrainedCurlDecay
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenSchauder
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledColumnGradient
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerColumn

/-!
# The covariant differences of the terms of the constrained minimiser of the pulled form

T. Bałaban, CMP 99 (1985), 389. The columns of the constrained minimiser of the pulled form are
`H_m e_c + A u - G̃ 𝒲 u` (`exists_eq_add_gaugeDefect_sub_and_mulVec_eq_wardCorrection`,
`A = D G′⁻¹ R`, `u` a solution of `u = s + Θ u`). This file bounds the covariant differences of the
three terms at the print's objects, one power of the scale lower than their values.

* `covariantStep_mulVec_eq_torusDiffMatrix_mulVec`: `(∇_ν v)(x, i) = (D v)((x, ν), i)`.
* `exists_norm_grad_torusDiffMatrix_inv_landau_le_of_plaquette`: the covariant differences of the
  components of `A u = D G′⁻¹ R u`, from the Schauder step on the range of the Landau projection,
  with the bound `‖(D⋆ ∂)(𝒜 ∘ W)‖ ≤ ε ℓ⁻³` of the represented background kept as a hypothesis;
  `grad_torusDiffMatrix_inv_landau_le_flat_witness`: its hypotheses together at the flat field.
* `exists_norm_grad_constrainedGreen_mulVec_hessianCurlDefect_le_zpow`: the covariant differences
  of `G̃ f`, `X_p → X_{p+1}`, at every rate `μ ≤ μ₀`, uniformly in `ε ≤ ε_*`;
  `grad_constrainedGreen_mulVec_hessianCurlDefect_le_zpow_curved_witness`: its hypotheses and
  conclusion together at a curved background.
* `exists_norm_grad_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le`: the covariant
  differences of the density kernel `H_m g`, uniformly in `ε ≤ ε_*`;
  `grad_constrainedMinimizer_mul_mulVec_hessianCurlDefect_curved_witness`: its hypotheses and
  conclusion together at a curved background.

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypothesis on the background is the plaquettes, in the
place of (3.35) (and the bound of `D⋆ ∂` for the second covariant differences); the averages of the
`1`-forms are a READING of `Q_j(U)` of (3.15).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.111)–(3.133), pp. 417–422.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Fields

/-- **The covariant step is the row of the covariant differences in one direction, on fields**:
`(∇_ν v)(x, i) = (D v)((x, ν), i)`, the field form of
`Multiscale.covariantStep_apply_eq_torusDiffMatrix` (exact). -/
theorem covariantStep_mulVec_eq_torusDiffMatrix_mulVec {n : ℕ} [NeZero n]
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (ν : ι) (v : (ι → ZMod n) × κ → ℂ) :
    covariantStep (Pi.single · 1 : ι → ι → ZMod n) U ν *ᵥ v =
      fun s ↦ (torusDiffMatrix U *ᵥ v) ((s.1, ν), s.2) := by
  funext ⟨x, i⟩
  simp only [mulVec, dotProduct, covariantStep_apply_eq_torusDiffMatrix]

end Fields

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

/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417); the background is bounded by its
plaquettes, `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, and by `‖(D⋆ ∂)(𝒜 ∘ W)(l)‖ ≤ ε ℓ(l)⁻³` for the field in the
adjoint representation (KEPT as a hypothesis on the background: `norm_plaquetteDivergence_sub_le`
compares `D⋆ ∂` with the current of the same represented field and the squares of its staples,
not with the current of `W` itself).

**The covariant differences of the `1`-form `A u = D G′⁻¹ R u` at the print's objects** (the
second covariant differences of the multiscale Green function on the range of the Landau
projection, T. Bałaban, CMP 99 (1985), 389, the Schauder step for `∇_μ ∇_ν G′`): for `L ≥ 2`,
`a > 0` and every integer `p` there are `C ≥ 0`, `λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀`, depending on
`d`, `L`, `a`, `p` and the colour algebra with `b`, `τ`, bound before the volume, the depth, the
geometry, the separation and the background, such that at every background as above with
`ε ≤ ε₂`, every rate `0 ≤ λ ≤ λ₀` and every field `u` with `‖u(y)‖ ≤ A₀ ℓ(y)^p e^{-λ D(y, c₀)}`
and `‖(D u)(y, ξ)‖ ≤ A₁ ℓ(y)^{p-1} e^{-λ D(y, c₀)}`: the `ν`-component of `A u` has
`‖D_μ (A u)(·, ν)(x)‖ ≤ C (A₀ + A₁) ℓ(x)^p e^{-λ D(x, c₀)}`. No `R u = u` is needed: `A` carries
`R`. Proof: `IsUniformAveragingFrame.exists_norm_torusDiffMatrix_covariantStep_inv_landau_le` at
the contour frame of the adjoint representation (`exists_isUniformAveragingFrame_contourFrame`,
`φ = id`), and `∇_ν = D(·, ν)` (`covariantStep_mulVec_eq_torusDiffMatrix_mulVec`). -/
theorem exists_norm_grad_torusDiffMatrix_inv_landau_le_of_plaquette [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (p : ℤ) :
    ∃ C lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖plaquetteDivergence (Pi.single · 1) 1 (fun l ↦ 𝒜 (W l)) l‖ ≤
          ε / layerScale L k Ω l.site ^ 3) →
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
      ∀ (ν : ι) (x : ι → ZMod (towerSize L N K)) (μ' : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦
          (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
              fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                  fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2)) (x, μ')‖ ≤
        C * (A₀ + A₁) * layerScale L k Ω x ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C, lam₀, ϱ₀, ε₂, ν₀, hC0, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_torusDiffMatrix_covariantStep_inv_landau_le hγ hε₀ hC hCad hρ hL ha p
  refine ⟨C, lam₀, ϱ₀, ε₂, ν₀, hC0, hlam₀, hε₂, fun N K _ k Ω hgeom hkK hν hsep W ε hε hεε hW
    hdiv lam hlam hlamle c₀ u A₀ A₁ hA₀ hA₁ hu hdu ν x μ' ↦ ?_⟩
  have key := H N K k Ω hgeom hkK (Nat.zero_le _) hν hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily W ε hε hεε hW
    hdiv lam hlam hlamle c₀ u A₀ A₁ hA₀ hA₁ hu hdu ν x μ'
  rw [covariantStep_mulVec_eq_torusDiffMatrix_mulVec] at key
  exact key

/-- Said first: a WITNESS, at the flat field `W = 1`, `ε = 0`, every depth `k` with the constant
domains `Ω j = univ` (the whole torus at every level), every base `N ≥ ν₀`.

**The hypotheses of `exists_norm_grad_torusDiffMatrix_inv_landau_le_of_plaquette` hold together at
the flat field, and its conclusion holds there**: with the theorem's `C` and `λ₀`, on the tower
torus of every base `N ≥ ν₀` and depth `k`, for every rate `0 ≤ λ ≤ λ₀` and every field `u` with
the weighted bounds of `u` and `D u`, the covariant differences of the `ν`-component of
`A u = D G′⁻¹ R u` obey the bound of the theorem. The plaquettes are `1` and `(D⋆ ∂)(𝒜 ∘ 1) = 0`
(`plaquetteDivergence_one`), so both background hypotheses hold at `ε = 0`; the separation is
vacuous for the constant domains.

Exercises: (i) premise satisfiability only, at the flat field; NOT (iii): the background is flat,
and NOT (ii). -/
theorem grad_torusDiffMatrix_inv_landau_le_flat_witness [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (p : ℤ) :
    ∃ C lam₀ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ ∀ (N : ℕ) [NeZero N], ν₀ ≤ N → ∀ k : ℕ,
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N k)) (u : (ι → ZMod (towerSize L N k)) × κ → ℂ)
        (A₀ A₁ : ℝ), 0 ≤ A₀ → 0 ≤ A₁ →
      (∀ y, ‖euclideanField u y‖ ≤ A₀ * layerScale L k (fun _ ↦ univ) y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) y c₀))) →
      (∀ y ξ, ‖euclideanField (torusDiffMatrix
          (fun l ↦ 𝒜 ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A) l)) *ᵥ u)
            (y, ξ)‖ ≤
        A₁ * layerScale L k (fun _ ↦ univ) y ^ (p - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) y c₀))) →
      ∀ (ν : ι) (x : ι → ZMod (towerSize L N k)) (μ' : ι),
      ‖euclideanField (torusDiffMatrix
          (fun l ↦ 𝒜 ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A) l)) *ᵥ fun s ↦
          (torusDiffMatrix
              (fun l ↦ 𝒜 ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A) l)) *ᵥ
            ((multiscaleOperator L k (fun _ ↦ univ)
                (fun l ↦ 𝒜 ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A) l))
                (cellKernelMatrix L k (fun _ ↦ univ) (fun c z ↦ gaugeAverageKernel L N k
                  contourFamily k (fun _ ↦ univ) 1 c z 𝒜)) a)⁻¹ *ᵥ
              fun q : (ι → ZMod (towerSize L N k)) × κ ↦
                (multiscaleLandauProjection univ L k (fun _ ↦ univ)
                    (fun l ↦ 𝒜 ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A) l))
                    (cellKernelMatrix L k (fun _ ↦ univ) (fun c z ↦ gaugeAverageKernel L N k
                      contourFamily k (fun _ ↦ univ) 1 c z 𝒜)) a *ᵥ
                  fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2)) (x, μ')‖ ≤
        C * (A₀ + A₁) * layerScale L k (fun _ ↦ univ) x ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) x c₀)) := by
  obtain ⟨C, lam₀, ϱ₀, ε₂, ν₀, hC0, hlam₀, hε₂, H⟩ :=
    exists_norm_grad_torusDiffMatrix_inv_landau_le_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL
      ha p
  refine ⟨C, lam₀, ν₀, hC0, hlam₀, fun N _ hN k ↦ ?_⟩
  have hL1 : 1 ≤ L := by omega
  have hLn : L ^ k ∣ towerSize L N k := ⟨N, towerSize_eq k⟩
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn ϱ₀
  have h1 : (fun l ↦ 𝒜 ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A) l)) = 1 :=
    funext fun _ ↦ map_one _
  refine H N k k (fun _ ↦ univ) hgeom le_rfl hN hsep 1 0 le_rfl hε₂.le
    (fun pl ↦ by simp [plaquetteHolonomy, squareHolonomy]) (fun l ↦ ?_)
  rw [h1, plaquetteDivergence_one, norm_zero]
  exact div_nonneg le_rfl (pow_nonneg (layerScale_pos hL1 _).le 3)

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35); `L ≥ 3`; the part `E` of the class is `Δ' = Δ - ½ Cᴴ C` (`hessianCurlDefect`).

**The covariant differences of `G̃ f` at the print's objects, at every small enough rate, with the
constant chosen before the plaquette constant** (the gradient form of
`exists_norm_constrainedGreen_mulVec_hessianCurlDefect_le_zpow`, the same `μ₀`, constants and
hypotheses; `G̃ = (1 - H Qb) T⁻¹`, T. Bałaban, CMP 99 (1985), 389, pp. 418–422, `X_p → X_{p+1}` in
the covariant differences, `|p| ≤ 3`): for every source `f` on the bonds with colour vectors
`‖f(z, ν)‖ ≤ B ℓ(z)^p e^{-r₁ D(r(z), c)}`, `r₁ ≥ μ / 256`, the covariant differences of every
component of `G̃ f` have `‖D_μ (G̃ f)(·, ν)(x)‖ ≤ C L^{|p|} B ℓ(x)^{p+1} e^{-(μ/256) D(r(x), c)}`.
Proof: the value form's proof, with the gradient conjunct of
`IsUniformAveragingFrame.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows` (the same
constant) in the place of its value conjunct. -/
theorem exists_norm_grad_constrainedGreen_mulVec_hessianCurlDefect_le_zpow [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ p : ℤ, p.natAbs ≤ 3 → ∀ (c : ι → ZMod (towerSize L N K))
      (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (B r₁ : ℝ),
      μ / 8 / 32 ≤ r₁ →
      (∀ (z : ι → ZMod (towerSize L N K)) (ν₂ : ι),
        ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (z, ν₂)‖ ≤
          B * layerScale L k Ω z ^ p *
            Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω z) c))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ μ' : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s ↦ (((1 - constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qb.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          Qb.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ f)
          ⟨((s.1, ν₁), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        C * (L : ℝ) ^ p.natAbs * B * layerScale L k Ω x ^ (p + 1) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  have hL2 : 2 ≤ L := by omega
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK1, hεK, hK₀', hcg', hcK', hlam', hlamK', -, hεK',
    H⟩ := hΦ.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows hγ hε₀ hC hCad hρ hL2 ha
  obtain ⟨ν, ϱν, hν, hνl, hνK, -, Hν⟩ :=
    exists_rate_forall_log_div_sub_one_le hd hL1 (lt_min hlam hlam') (lt_min hlamK hlamK')
  obtain ⟨cH, CΞ, hcH, hCΞ, α₁, ϱ₂, ν₁', hα₁, HE⟩ :=
    exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL
  have hK4 : 0 < min (4 * K₀)⁻¹ (4 * K₀')⁻¹ :=
    lt_min (inv_pos.2 (by positivity)) (inv_pos.2 (by positivity))
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hκν' := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  obtain ⟨qr, ε₅, hqr, hε₅, HR⟩ := exists_pos_rowsRightInverse_smallness (Fintype.card ι) L
    (2 * (Fintype.card ι + 1) * L) ν (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
  obtain ⟨q₂, ε₃, B₀, hq₂, hq₂r, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH hCΞ hqr
  obtain ⟨KQ, _CΞ', hKQ, -, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₂, ϱ₃, ν₂, hα₂, H7q⟩ := H7 q₂ hq₂
  have hεc : 0 < min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) :=
    lt_min (lt_min (lt_min hεK hεK') hα₁) (lt_min hα₂ (lt_min hε₃ hε₅))
  have hYB : 0 ≤ (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hYB' : 0 ≤ (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K' * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hP : 0 ≤ Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) := by positivity
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := min ((4 * K₀)⁻¹ / 4) ((4 * K₀')⁻¹ / 4))
    (ε₀ := min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)))
    (e₀ := cH * min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) + CΞ * 0)
    (β := 4 * Fintype.card ι * (L : ℝ) ^ 2)
    (C := 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
    (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
        (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K' * layerSumConst (Fintype.card ι) L ν)))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
      2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν
    (lt_min (div_pos (inv_pos.2 (by positivity)) four_pos)
      (div_pos (inv_pos.2 (by positivity)) four_pos))
    hεc.le (add_nonneg (mul_nonneg hcH hεc.le) (mul_nonneg hCΞ le_rfl)) (by positivity) hCad
    hP (by positivity) (by positivity) (by positivity) hκν
  have hR := HR _ hεc.le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨cs, Hcs⟩ := exists_forall_rowsRightInverseEnergy_le (Fintype.card ι) L hCad ha
    hq₂.le (Real.sqrt_nonneg _) (lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hq₂r (Real.sqrt_nonneg _))) hR)
  have hcs : 0 < cs := (Hcs 0 le_rfl hεc.le).2.1.trans_le (Hcs 0 le_rfl hεc.le).2.2
  have hκt := layerSumConst_pos (Fintype.card ι) L (by omega) (half_pos ht0)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι)) * ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) :=
    ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have hy₀0 : 0 < y₀ := by
    rw [hy₀]
    positivity
  have ha₀0 : 0 < a₀ := by
    rw [ha₀]
    positivity
  have hZ : 0 < y₀ ^ 2 * a₀ := by positivity
  have htS : 0 < min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    lt_min (by positivity) (div_pos (by positivity) (by positivity))
  refine ⟨min t (min (δ / 8) (min (ν / 2)
      (4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀)))))),
    lt_min ht0 (lt_min (by positivity) (lt_min (half_pos hν) (by positivity))),
    fun μ hμ hμ₀ ↦ ?_⟩
  have hμt : μ ≤ t := hμ₀.trans (min_le_left _ _)
  have hμδ : μ ≤ δ / 8 := hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμν : μ ≤ ν / 2 :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμS : μ ≤ 4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  have hκμ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  have hκμ8 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8)
  have hκμ16 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 2)
  have hκμ1 := layerSumConst_nonneg (Fintype.card ι) L μ
  obtain ⟨ε₄, B₄, hε₄, hB₄, HS⟩ := exists_pos_bootstrapSmallness_local_le hcp hκμ
    (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg (L : ℝ)) hCad
    (Nat.cast_nonneg (Fintype.card κ)) (Real.sqrt_nonneg (Fintype.card κ)) hcH hCΞ
    (x := μ / 4 * (2 * Fintype.card ι + 2))
    (y := μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) * L + 2 * Fintype.card ι))
  have hLp : 0 ≤ (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| := Real.rpow_nonneg (Nat.cast_nonneg L) _
  obtain ⟨X₀, hX₀d⟩ : ∃ X₀ : ℝ, X₀ = 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
      (1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
        (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
            Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
              Fintype.card ι)) *
            (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
              Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
                Fintype.card ι))) +
          c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * (c_K * layerSumConst (Fintype.card ι) L ν) *
          (c_g * L * layerSumConst (Fintype.card ι) L ν) *
          layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) := ⟨_, rfl⟩
  have hX₀ : 0 ≤ X₀ := by
    rw [hX₀d]
    positivity
  have hQ₀ : 0 ≤ KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
      Fintype.card ι)) := mul_nonneg hKQ (Real.exp_pos _).le
  have hY₀ : 0 ≤ Fintype.card ι * (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) ^
      Fintype.card ι * KQ * (L : ℝ) ^ 2 * Real.exp (μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) :
        ℝ) + 1) * L + Fintype.card ι)) := by
    positivity
  have h2 : 0 ≤ 2 * (Fintype.card ι : ℝ) * layerSumConst (Fintype.card ι) L (μ / 8 / 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hκμ16
  have hκμ32 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 4 / 2)
  have h4 : 0 ≤ 2 * (Fintype.card ι : ℝ) * layerSumConst (Fintype.card ι) L (μ / 8 / 4 / 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hκμ32
  have h64 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 64)
  refine ⟨(X₀ + X₀ * layerSumConst (Fintype.card ι) L (μ / 8) *
      (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι))) * (2 * cs * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (μ / 8 / 2)) *
      (Fintype.card ι * (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) ^ Fintype.card ι *
        KQ * (L : ℝ) ^ 2 * Real.exp (μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) *
          L + Fintype.card ι))) * X₀ * (L : ℝ) ^ 2 *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (μ / 8 / 4 / 2))) *
      layerSumConst (Fintype.card ι) L (μ / 8 / 64),
    min (min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅))) ε₄,
    max (max (max ϱK ϱK') (max ϱν (max ϱ₂ ϱ₃)))
      (max (max (2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L)
          (2 * Fintype.card ι * ((L : ℝ) + 2) + 3))
        (max (max (4 * Fintype.card ι * (L : ℝ)) (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L))
          (max (max (1 + 4 * Fintype.card ι * Real.log L / (t / 2))
              (1 + 16 * Fintype.card ι * Real.log L / μ))
            (max (max (1 + 4 * Fintype.card ι * Real.log L / (μ / 8))
                (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 2)))
              (max (1 + 2 * |1 - (Fintype.card ι : ℝ) / 2| * Real.log L /
                  min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))))
                (max (1 + 2 * 8 * Real.log L / (μ / 4))
                  (max (max (1 + 2 * 8 * Real.log L / (μ / 16))
                      (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 4 / 2)))
                    (max (1 + 2 * 3 * Real.log L / (μ / 8 / 32))
                      (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 64)))))))))),
    max (max ν₀ ν₁') (max ν₂ (12 * L + 16 * Fintype.card ι + 16)), ?_, lt_min hεc hε₄,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs' hW Qb hQb p hp c f B r₁ hr₁ hf x ν₁ μ' ↦ ?_⟩
  · have hcs2 : 0 ≤ 2 * cs * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| :=
      mul_nonneg (mul_nonneg (by norm_num) hcs.le) hLp
    exact mul_nonneg (add_nonneg hX₀ (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hX₀ hκμ8) hQ₀) hcs2)
        (sq_nonneg _)) h2) hY₀) hX₀) (sq_nonneg _)) h4)) h64
  simp only [max_le_iff] at hϱ hN
  obtain ⟨⟨⟨hϱK, hϱK'⟩, hϱν, hϱ₂, hϱ₃⟩, ⟨hϱR, hϱA⟩, ⟨hϱA₂, hϱA₃⟩, ⟨hϱ', hϱμ⟩, ⟨hϱ8, hϱH⟩,
    hϱS, hϱ8θ, ⟨hϱG, hϱGc⟩, hϱ3, hϱ64⟩ := hϱ
  obtain ⟨⟨hN₀, hN₁⟩, hN₂, hN₃⟩ := hN
  have hϱ1 : 1 < ϱ := hϱK1.trans_le hϱK
  have hε' : ε ≤ min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) := hεs'.trans (min_le_left _ _)
  have hεε₄ : ε ≤ ε₄ := hεs'.trans (min_le_right _ _)
  have hεK1 : ε ≤ εK := hε'.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hεK2 : ε ≤ εK' := hε'.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have hεα₁ : ε ≤ α₁ := hε'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεα₂ : ε ≤ α₂ := hε'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεε₃ : ε ≤ ε₃ :=
    hε'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN₃
  have hW2 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₂ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hεα₂ (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₂ ϱ hϱ₃ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW2 Qb hQb
  have He := HE N K k Ω hgeom hkK hN₁ ϱ hϱ₂ hsep W ε hε0 hεα₁ hW (fun _ _ ↦ 0) 0 le_rfl
    (fun c i ↦ by simp) (fun c i ↦ by simp) 0 (by ext p q; simp)
  rw [sub_zero] at He
  obtain ⟨hrl, hrc⟩ := Hν ϱ hϱν
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1 hμ hϱμ
  have hcond8 := counting_le_of_one_add_le (Fintype.card ι) (div_pos hμ (by norm_num)) hϱ8
  have hcH8 := counting_le_of_one_add_le (Fintype.card ι)
    (div_pos (div_pos hμ (by norm_num)) (by norm_num)) hϱH
  have hcond' := counting_le_of_one_add_le (Fintype.card ι) (half_pos ht0) hϱ'
  have hθS := mul_log_div_sub_one_le_half_of_one_add_le htS hϱ1 hϱS
  have h8a : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ (by norm_num)) hϱ1 hϱ8θ).trans_eq
      (by ring)
  have hθG' : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 / 4 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ (by norm_num)) hϱ1 hϱG).trans_eq
      (by ring)
  have hcG' := counting_le_of_one_add_le (Fintype.card ι)
    (div_pos (div_pos (div_pos hμ (by norm_num)) (by norm_num)) (by norm_num)) hϱGc
  have h3θ' : 3 * (Real.log L / (ϱ - 1)) ≤ μ / 8 / 64 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos (div_pos hμ (by norm_num))
      (by norm_num)) hϱ1 hϱ3).trans_eq (by ring)
  have h64' := counting_le_of_one_add_le (Fintype.card ι)
    (div_pos (div_pos hμ (by norm_num)) (by norm_num)) hϱ64
  have hHc := Hcs ε hε0 hε'
  have hst := min_div_four_mul_mul_le_of_le (half_pos ht0).le hHc.2.1 hHc.2.2 hZ
  have hμ8C := (show μ / 8 ≤ min (t / 2 / 2) (Real.exp 1 * (t / 2) /
      (4 * cs * (y₀ ^ 2 * a₀))) / 2 by linarith only [hμS]).trans
    (div_le_div_of_nonneg_right hst (by norm_num))
  have hrH := min_eq_left hμ8C
  have he0 : 0 ≤ cH * ε + CΞ * 0 := add_nonneg (mul_nonneg hcH hε0) (mul_nonneg hCΞ le_rfl)
  have he1 : cH * ε + CΞ * 0 ≤ cH * min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) + CΞ * 0 :=
    add_le_add_left (mul_le_mul_of_nonneg_left hε' hcH) _
  have key := H N K k Ω univ.toList hgeom hkK (Nat.zero_le _) hV.2.2.1 hN₀ (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱK hV.2.2.2 hϱK' (by linarith only [hϱA]) hϱA₂ hϱA₃
    hsep contourFamily isContourChoice_contourFamily W ε hε0 hεK1 hεK2 hW
    (2 * (Fintype.card ι + 1) * L) hϱR ν hν hrc ν hν (hνl.trans (min_le_left _ _))
    (hνK.trans (min_le_left _ _)) hrl (hνl.trans (min_le_right _ _))
    (hνK.trans (min_le_right _ _)) hrc Qb q₂ KQ hq₂.le hKQ Hc.1 Hc.2.1 Hc.2.2.1
    (hessianCurlDefect b τ htr hb W) (cH * ε + CΞ * 0) he0 He.1 He.2
    ((HQ ε 0 hε0 hεε₃ le_rfl hB₀.le).trans (min_le_left _ _))
    ((HQ ε 0 hε0 hεε₃ le_rfl hB₀.le).trans (min_le_right _ _)) t ht0.le ht1 htν
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_right hYB') _)
      (min_le_left _ _) (HB ε _ hε0 hε' he0 he1))
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_left hYB) _)
      (min_le_right _ _) (HB ε _ hε0 hε' he0 he1))
    μ hμ hμt (by linarith only [hμδ]) (by linarith only [hμν]) hθμ hcondμ
    (HS ε 0 hε0 hεε₄ le_rfl hB₄.le) hcond8 _ _ rfl rfl hHc.1 (t / 2) (half_pos ht0)
    (by linarith only []) hcond' _ y₀ a₀ rfl hy₀ ha₀
    (hθS.trans (div_le_div_of_nonneg_right hst (by norm_num))) (le_min h8a (h8a.trans hμ8C))
    (hcH8.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (le_min le_rfl hμ8C) (by norm_num)) (by norm_num))
      (by linarith only [hϱ1])))
    (by rw [hrH]; exact hθG') (by rw [hrH]; exact hcG') (by rw [hrH]; exact h3θ')
    (by rw [hrH]; exact h64')
  have hB0 : 0 ≤ B := by
    have h1 := (norm_nonneg _).trans (hf x ν₁)
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left h1 (Real.exp_pos _))
      (zpow_pos (layerScale_pos (k := k) (Ω := Ω) (by omega) x) _)
  subst hX₀d
  exact le_of_le_of_constrainedGreen_rate_eq (layerSumConst (Fintype.card ι) L) hrH hHc.2.2
    hX₀ hκμ8 hQ₀ hLp (sq_nonneg _) h2 hY₀ h4 (pow_nonneg (Nat.cast_nonneg L) _) h64 hB0
    (zpow_nonneg (layerScale_pos (k := k) (Ω := Ω) (by omega) x).le _)
    ((key.2 p hp c f B r₁
      ((div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans hr₁) hf x ν₁).2.2 μ')

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35); `L ≥ 3`; the part `E` of the class is `Δ' = Δ - ½ Cᴴ C` (`hessianCurlDefect`).

**The covariant differences of the density kernel `H_m g` at the print's objects, with the rate and
the constant chosen before the plaquette constant** (the gradient form of
`exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le`, the same rate `λ₁`, constants
and hypotheses; `H_m = H(T_c⁻¹, Qb) diag(L^{j})`, T. Bałaban, CMP 99 (1985), 389, (3.111),
p. 417): for every `g` living on one coarse bond `u`, every site `x` and directions `ν`, `μ`,
`‖D_μ (H_m g)(·, ν)(x)‖ ≤ C ℓ(x)⁻¹ m_u^{-d} e^{-λ₁ D(r(x), a_u)} ‖g‖`. Proof: the value form's
proof, with the gradient conjunct of
`IsUniformAveragingFrame.exists_norm_constrainedMinimizer_mul_mulVec_le_of_rows` (the same constant
and the factor `ℓ(x)⁻¹`) in the place of its value conjunct. -/
theorem exists_norm_grad_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ lam₁ C : ℝ, 0 < lam₁ ∧ 0 ≤ C ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
      (∀ r, g r ≠ 0 → r.1 = u) → ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ μ' : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qb.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
          ⟨((s.1, ν₁), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        C * ((layerScale L k Ω x)⁻¹ * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) *
          Real.exp (-(lam₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r, ‖g r‖ ^ 2) := by
  have hL2 : 2 ≤ L := by omega
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK1, hεK, hK₀', hcg', hcK', hlam', hlamK', -, hεK',
    H⟩ := hΦ.exists_norm_constrainedMinimizer_mul_mulVec_le_of_rows hγ hε₀ hC hCad hρ hL2 ha
  obtain ⟨ν, ϱν, hν, hνl, hνK, -, Hν⟩ :=
    exists_rate_forall_log_div_sub_one_le hd hL1 (lt_min hlam hlam') (lt_min hlamK hlamK')
  obtain ⟨cH, CΞ, hcH, hCΞ, α₁, ϱ₂, ν₁', hα₁, HE⟩ :=
    exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL
  have hK4 : 0 < min (4 * K₀)⁻¹ (4 * K₀')⁻¹ :=
    lt_min (inv_pos.2 (by positivity)) (inv_pos.2 (by positivity))
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hκν' := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  obtain ⟨qr, ε₅, hqr, hε₅, HR⟩ := exists_pos_rowsRightInverse_smallness (Fintype.card ι) L
    (2 * (Fintype.card ι + 1) * L) ν (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
  obtain ⟨q₂, ε₃, B₀, hq₂, hq₂r, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH hCΞ hqr
  obtain ⟨KQ, _CΞ', hKQ, -, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₂, ϱ₃, ν₂, hα₂, H7q⟩ := H7 q₂ hq₂
  have hεc : 0 < min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) :=
    lt_min (lt_min (lt_min hεK hεK') hα₁) (lt_min hα₂ (lt_min hε₃ hε₅))
  have hYB : 0 ≤ (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hYB' : 0 ≤ (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K' * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hP : 0 ≤ Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) := by positivity
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := min ((4 * K₀)⁻¹ / 4) ((4 * K₀')⁻¹ / 4))
    (ε₀ := min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)))
    (e₀ := cH * min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) + CΞ * 0)
    (β := 4 * Fintype.card ι * (L : ℝ) ^ 2)
    (C := 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
    (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
        (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K' * layerSumConst (Fintype.card ι) L ν)))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
      2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν
    (lt_min (div_pos (inv_pos.2 (by positivity)) four_pos)
      (div_pos (inv_pos.2 (by positivity)) four_pos))
    hεc.le (add_nonneg (mul_nonneg hcH hεc.le) (mul_nonneg hCΞ le_rfl)) (by positivity) hCad
    hP (by positivity) (by positivity) (by positivity) hκν
  have hR := HR _ hεc.le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨cs, Hcs⟩ := exists_forall_rowsRightInverseEnergy_le (Fintype.card ι) L hCad ha
    hq₂.le (Real.sqrt_nonneg _) (lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hq₂r (Real.sqrt_nonneg _))) hR)
  have hcs : 0 < cs := (Hcs 0 le_rfl hεc.le).2.1.trans_le (Hcs 0 le_rfl hεc.le).2.2
  have hκt := layerSumConst_pos (Fintype.card ι) L (by omega) (half_pos ht0)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι)) * ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) :=
    ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have hy₀0 : 0 < y₀ := by
    rw [hy₀]
    positivity
  have ha₀0 : 0 < a₀ := by
    rw [ha₀]
    positivity
  have hZ : 0 < y₀ ^ 2 * a₀ := by positivity
  have htS : 0 < min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    lt_min (by positivity) (div_pos (by positivity) (by positivity))
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ, μ = min t (min (δ / 8) (min (ν / 2)
      (4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀)))))) := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμ_def]
    exact lt_min ht0 (lt_min (by positivity) (lt_min (half_pos hν) (by positivity)))
  have hμt : μ ≤ t := by
    rw [hμ_def]
    exact min_le_left _ _
  have hμδ : μ ≤ δ / 8 := by
    rw [hμ_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hμν : μ ≤ ν / 2 := by
    rw [hμ_def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμS : μ ≤ 4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) := by
    rw [hμ_def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  have hκμ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  have hκμ8 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8)
  have hκμ16 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 2)
  have hκμ1 := layerSumConst_nonneg (Fintype.card ι) L μ
  obtain ⟨ε₄, B₄, hε₄, hB₄, HS⟩ := exists_pos_bootstrapSmallness_local_le hcp hκμ
    (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg (L : ℝ)) hCad
    (Nat.cast_nonneg (Fintype.card κ)) (Real.sqrt_nonneg (Fintype.card κ)) hcH hCΞ
    (x := μ / 4 * (2 * Fintype.card ι + 2))
    (y := μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) * L + 2 * Fintype.card ι))
  have hLp : 0 ≤ (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| := Real.rpow_nonneg (Nat.cast_nonneg L) _
  have hPnn : 0 ≤ 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
      (1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
        (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
            Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
              Fintype.card ι)) *
            (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
              Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
                Fintype.card ι))) +
          c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * (c_K * layerSumConst (Fintype.card ι) L ν) *
          (c_g * L * layerSumConst (Fintype.card ι) L ν) *
          layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
      layerSumConst (Fintype.card ι) L (μ / 8) *
      (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι))) := by
    positivity
  refine ⟨μ / 8 / 4, 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
      (1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
        (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
            Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
              Fintype.card ι)) *
            (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
              Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
                Fintype.card ι))) +
          c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * (c_K * layerSumConst (Fintype.card ι) L ν) *
          (c_g * L * layerSumConst (Fintype.card ι) L ν) *
          layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
      layerSumConst (Fintype.card ι) L (μ / 8) *
      (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι))) *
      (2 * cs * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (μ / 8 / 2)),
    div_pos (div_pos hμ (by norm_num)) (by norm_num),
    mul_nonneg (mul_nonneg (mul_nonneg hPnn (mul_nonneg (mul_nonneg (by norm_num) hcs.le) hLp))
      (sq_nonneg _)) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hκμ16),
    min (min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅))) ε₄,
    max (max (max ϱK ϱK') (max ϱν (max ϱ₂ ϱ₃)))
      (max (max (2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L)
          (2 * Fintype.card ι * ((L : ℝ) + 2) + 3))
        (max (max (4 * Fintype.card ι * (L : ℝ)) (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L))
          (max (max (1 + 4 * Fintype.card ι * Real.log L / (t / 2))
              (1 + 16 * Fintype.card ι * Real.log L / μ))
            (max (max (1 + 4 * Fintype.card ι * Real.log L / (μ / 8))
                (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 2)))
              (max (1 + 2 * |1 - (Fintype.card ι : ℝ) / 2| * Real.log L /
                  min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))))
                (1 + 2 * 8 * Real.log L / (μ / 4))))))),
    max (max ν₀ ν₁') (max ν₂ (12 * L + 16 * Fintype.card ι + 16)), lt_min hεc hε₄,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs' hW Qb hQb u g hg x ν₁ μ' ↦ ?_⟩
  simp only [max_le_iff] at hϱ hN
  obtain ⟨⟨⟨hϱK, hϱK'⟩, hϱν, hϱ₂, hϱ₃⟩, ⟨hϱR, hϱA⟩, ⟨hϱA₂, hϱA₃⟩, ⟨hϱ', hϱμ⟩, ⟨hϱ8, hϱH⟩,
    hϱS, hϱ8θ⟩ := hϱ
  obtain ⟨⟨hN₀, hN₁⟩, hN₂, hN₃⟩ := hN
  have hϱ1 : 1 < ϱ := hϱK1.trans_le hϱK
  have hε' : ε ≤ min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) := hεs'.trans (min_le_left _ _)
  have hεε₄ : ε ≤ ε₄ := hεs'.trans (min_le_right _ _)
  have hεK1 : ε ≤ εK := hε'.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hεK2 : ε ≤ εK' := hε'.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have hεα₁ : ε ≤ α₁ := hε'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεα₂ : ε ≤ α₂ := hε'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεε₃ : ε ≤ ε₃ :=
    hε'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN₃
  have hW2 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₂ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hεα₂ (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₂ ϱ hϱ₃ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW2 Qb hQb
  have He := HE N K k Ω hgeom hkK hN₁ ϱ hϱ₂ hsep W ε hε0 hεα₁ hW (fun _ _ ↦ 0) 0 le_rfl
    (fun c i ↦ by simp) (fun c i ↦ by simp) 0 (by ext p q; simp)
  rw [sub_zero] at He
  obtain ⟨hrl, hrc⟩ := Hν ϱ hϱν
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1 hμ hϱμ
  have hcond8 := counting_le_of_one_add_le (Fintype.card ι) (div_pos hμ (by norm_num)) hϱ8
  have hcH8 := counting_le_of_one_add_le (Fintype.card ι)
    (div_pos (div_pos hμ (by norm_num)) (by norm_num)) hϱH
  have hcond' := counting_le_of_one_add_le (Fintype.card ι) (half_pos ht0) hϱ'
  have hθS := mul_log_div_sub_one_le_half_of_one_add_le htS hϱ1 hϱS
  have h8a : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ (by norm_num)) hϱ1 hϱ8θ).trans_eq
      (by ring)
  have hHc := Hcs ε hε0 hε'
  have hst := min_div_four_mul_mul_le_of_le (half_pos ht0).le hHc.2.1 hHc.2.2 hZ
  have hμ8C := (show μ / 8 ≤ min (t / 2 / 2) (Real.exp 1 * (t / 2) /
      (4 * cs * (y₀ ^ 2 * a₀))) / 2 by linarith only [hμS]).trans
    (div_le_div_of_nonneg_right hst (by norm_num))
  have hrH := min_eq_left hμ8C
  have he0 : 0 ≤ cH * ε + CΞ * 0 := add_nonneg (mul_nonneg hcH hε0) (mul_nonneg hCΞ le_rfl)
  have he1 : cH * ε + CΞ * 0 ≤ cH * min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) + CΞ * 0 :=
    add_le_add_left (mul_le_mul_of_nonneg_left hε' hcH) _
  have key := H N K k Ω univ.toList hgeom hkK (Nat.zero_le _) hV.2.2.1 hN₀ (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱK hV.2.2.2 hϱK' (by linarith only [hϱA]) hϱA₂ hϱA₃
    hsep contourFamily isContourChoice_contourFamily W ε hε0 hεK1 hεK2 hW
    (2 * (Fintype.card ι + 1) * L) hϱR ν hν hrc ν hν (hνl.trans (min_le_left _ _))
    (hνK.trans (min_le_left _ _)) hrl (hνl.trans (min_le_right _ _))
    (hνK.trans (min_le_right _ _)) hrc Qb q₂ KQ hq₂.le hKQ Hc.1 Hc.2.1 Hc.2.2.1
    (hessianCurlDefect b τ htr hb W) (cH * ε + CΞ * 0) he0 He.1 He.2
    ((HQ ε 0 hε0 hεε₃ le_rfl hB₀.le).trans (min_le_left _ _))
    ((HQ ε 0 hε0 hεε₃ le_rfl hB₀.le).trans (min_le_right _ _)) t ht0.le ht1 htν
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_right hYB') _)
      (min_le_left _ _) (HB ε _ hε0 hε' he0 he1))
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_left hYB) _)
      (min_le_right _ _) (HB ε _ hε0 hε' he0 he1))
    μ hμ hμt (by linarith only [hμδ]) (by linarith only [hμν]) hθμ hcondμ
    (HS ε 0 hε0 hεε₄ le_rfl hB₄.le) hcond8 _ _ rfl rfl hHc.1 (t / 2) (half_pos ht0)
    (by linarith only []) hcond' _ y₀ a₀ rfl hy₀ ha₀
    (hθS.trans (div_le_div_of_nonneg_right hst (by norm_num))) (le_min h8a (h8a.trans hμ8C))
    (hcH8.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (le_min le_rfl hμ8C) (by norm_num)) (by norm_num))
      (by linarith only [hϱ1])))
  have hassoc : ∀ {n X l m e s : ℝ}, n ≤ X * l * m * e * s → n ≤ X * (l * m) * e * s :=
    fun h ↦ h.trans_eq (by ring)
  exact le_of_le_of_rate_eq_of_le (layerSumConst (Fintype.card ι) L) hrH hHc.2.2 hPnn hLp
    (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hκμ16)
    (mul_nonneg (inv_nonneg.2 (layerScale_pos (k := k) (Ω := Ω) (by omega) x).le)
      (inv_nonneg.2 (pow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _))) (Real.sqrt_nonneg _)
    (hassoc ((key.2 u g hg x ν₁).2 μ'))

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

/-- Said first: a WITNESS, with the data of
`norm_constrainedGreen_mulVec_hessianCurlDefect_le_zpow_curved_witness` (the `2 × 2` matrices, depth
`K = k = 1`, the curved background of `towerLevelLineSum_rows_of_plaquette_witness` at the theorem's
`ε_*`, the rate `μ = μ₀`).

**The hypotheses of `exists_norm_grad_constrainedGreen_mulVec_hessianCurlDefect_le_zpow` hold
together at a curved background, and its conclusion holds there**, for every `|p| ≤ 3`, every
source and every input rate `r₁ ≥ μ₀ / 256`.

Exercises: (i) premise satisfiability of the theorem, jointly, at one curved background; its
regime-dependent hypotheses are compiled implications inside the theorem; (iii) non-degeneracy:
the curvature and a coarse bond are stated in the same example. Not (ii). NOT shown: a nonzero
`G̃ f` or a lower bound. -/
theorem grad_constrainedGreen_mulVec_hessianCurlDefect_le_zpow_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 ≤ C ∧ ∃ (N : ℕ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      (let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      ∀ p : ℤ, p.natAbs ≤ 3 → ∀ (c : ι → ZMod (towerSize L (N + 1) 1))
        (f : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → ℂ) (B r₁ : ℝ),
        r₀ / 8 / 32 ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L (N + 1) 1)) (ν₂ : ι),
          ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (z, ν₂)‖ ≤
            B * layerScale L 1 Ω z ^ p *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (layerCorner L 1 Ω z) c))) →
        ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν₁ μ' : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun s ↦ (((1 - constrainedMinimizer
            (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
            (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
            Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
            (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ f)
            ⟨((s.1, ν₁), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
          C * (L : ℝ) ^ p.natAbs * B * layerScale L 1 Ω x ^ (p + 1) *
            Real.exp (-(r₀ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (layerCorner L 1 Ω x) c))) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨r₀, hr₀, H⟩ :=
    exists_norm_grad_constrainedGreen_mulVec_hessianCurlDefect_le_zpow b τ htr hb
      (ι := ι) (κ := κ) hL ha
  obtain ⟨C, εs, ϱs, νs, hC, hεs, H'⟩ := H r₀ hr₀ le_rfl
  obtain ⟨Ω, W, -, hgeom, hsep, -, -, hW, -, -, hcurv, hne, -⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν νs hεs one_pos
  refine ⟨r₀, C, hr₀, hC, νs, Ω, W, hcurv, hne, ?_⟩
  intro Qb p hp c f B r₁ hr₁ hf x ν₁ μ'
  exact H' (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W εs hεs.le le_rfl
    hW Qb rfl p hp c f B r₁ hr₁ hf x ν₁ μ'

/-- Said first: a WITNESS, with the data of
`norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_curved_witness` (the `2 × 2` matrices, depth
`K = k = 1`, the curved background of `towerLevelLineSum_rows_of_plaquette_witness` at the theorem's
`ε_*`).

**The hypotheses of `exists_norm_grad_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le` hold
together at a curved background, and its conclusion holds there**, for every `g` living on one
coarse bond.

Exercises: (i) premise satisfiability of the theorem, jointly, at one curved background; its
regime-dependent hypotheses are compiled implications inside the theorem; (iii) non-degeneracy:
the curvature and a coarse bond are stated in the same example. Not (ii). NOT shown: a nonzero
`H_m g` or a lower bound. -/
theorem grad_constrainedMinimizer_mul_mulVec_hessianCurlDefect_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ lam₁ C : ℝ, 0 < lam₁ ∧ 0 ≤ C ∧ ∃ (N : ℕ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      (let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω)
        (g : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ),
        (∀ r, g r ≠ 0 → r.1 = u) → ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν₁ μ' : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun s ↦ ((constrainedMinimizer
            (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
            (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω ×
              κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
            ⟨((s.1, ν₁), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
          C * ((layerScale L 1 Ω x)⁻¹ * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) *
            Real.exp (-(lam₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (layerCorner L 1 Ω x)
              (if layer 1 Ω u.1.1.2 = u.1.1.1 then u.1.1.2
                else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                  (Pi.single u.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))))) *
            √(∑ r, ‖g r‖ ^ 2)) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨lam₁, C, hlam₁, hC, εs, ϱs, νs, hεs, H⟩ :=
    exists_norm_grad_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨Ω, W, -, hgeom, hsep, -, -, hW, -, -, hcurv, hne, -⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν νs hεs one_pos
  refine ⟨lam₁, C, hlam₁, hC, νs, Ω, W, hcurv, hne, ?_⟩
  intro Qb u g hg x ν₁ μ'
  exact H (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W εs hεs.le le_rfl hW
    Qb rfl u g hg x ν₁ μ'

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.covariantStep_mulVec_eq_torusDiffMatrix_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.covariantStep_mulVec_eq_torusDiffMatrix_mulVec

/-- info:
'LatticeGauge.Multiscale.exists_norm_grad_torusDiffMatrix_inv_landau_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_grad_torusDiffMatrix_inv_landau_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.grad_torusDiffMatrix_inv_landau_le_flat_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.grad_torusDiffMatrix_inv_landau_le_flat_witness

/-- info:
'LatticeGauge.Multiscale.exists_norm_grad_constrainedGreen_mulVec_hessianCurlDefect_le_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_grad_constrainedGreen_mulVec_hessianCurlDefect_le_zpow

/-- info:
'LatticeGauge.Multiscale.exists_norm_grad_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_grad_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le

/-- info:
'LatticeGauge.Multiscale.grad_constrainedGreen_mulVec_hessianCurlDefect_le_zpow_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.grad_constrainedGreen_mulVec_hessianCurlDefect_le_zpow_curved_witness

/-- info:
'LatticeGauge.Multiscale.grad_constrainedMinimizer_mul_mulVec_hessianCurlDefect_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.grad_constrainedMinimizer_mul_mulVec_hessianCurlDefect_curved_witness
