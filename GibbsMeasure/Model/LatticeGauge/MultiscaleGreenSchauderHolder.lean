/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenSchauder
public import GibbsMeasure.Model.LatticeGauge.MultiscaleHolderExponentUniform
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledGreen

/-!
# The Schauder step in the transported Hölder norm

T. Bałaban, CMP 99 (1985), 389: on the range of the Landau projection `v = G′ t` solves the
covariant Laplace equation, and every covariant difference of `v` is `∇_ν v = G′ h` for the source
`h = ∇_ν t + [Δ_c, ∇_ν] v + Qᴴ W Q ∇_ν v`
(`covariantStep_mulVec_inv_multiscaleOperatorW_mulVec_eq`).
The source `h` lies in `Y_{p-1}` when `t ∈ Y_p` and `∇ t ∈ X_{p-1}` (the source bounds of
`norm_euclideanField_torusDiffMatrix_covariantStep_inv_mulVec_le_of_cells`). The cut transported
Hölder bound of the covariant gradient of `G′` at the sources of `Y_{p-1}`
(`exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow`, the first entry of (3.43),
p. 398, read at a source spread over all cells) then bounds the cut second covariant differences
`ζ ∇_μ ∇_ν G′ t` in the transported Hölder norm of (3.40) (p. 397), with the factor
`ℓ(y)^{p-β}`. The source `t` is read through its values and its covariant differences only: no
Hölder norm of `t` enters.

* `norm_pathHolonomy_smul_covariantStep_inv_mulVec_sub_le_of_cells`: at one
  geometry, from the cell bounds of `G′` and `D G′` (CMP 99 (3.42)) and a transported Hölder bound
  `K C ℓ(y)^{p-1} e^{-λ D(y, c₀)}` of the cut covariant gradient of `G′` at every source of
  `Y_{p-1}` with norm `C`: the cut second covariant differences of `G′ t` are at most
  `K (A₁ + s A) ℓ(y)^{p-1} e^{-λ D(y, c₀)}`, `s A` the bound of the commutator and averaging
  sources.
* `exists_norm_pathHolonomy_smul_covariantStep_inv_cellKernel_sub_le`: its class
  form for an averaging kernel within `δ` of the axial cell sum, the cell bounds and the Hölder
  bound of `D G′` discharged: `≤ C(β, λ) (Z_β + Z) ℓ(y)^{1-β} |w|^β (A + A₁) ℓ(y)^{p-1}
  e^{-λ D(y, c₀)}`, with one function `C` for every geometry and field with `ε ≤ ε₁`.
* `IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_covariantStep_inv_landau_sub_le`: the
  same on the range of the Landau projection, `t = ℛ s`, at every uniformly averaging frame family,
  for a source `s ∈ Y_p` with `∇ s ∈ X_{p-1}` (the Hölder form of
  `IsUniformAveragingFrame.exists_norm_torusDiffMatrix_covariantStep_inv_landau_le`).
* `exists_norm_pathHolonomy_smul_covariantStep_inv_cellKernel_sub_le_of_le`,
  `IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_covariantStep_inv_landau_of_le`: the same
  two with one constant `C(β₀, λ) ≥ 0` for all `0 ≤ β ≤ β₀ < 1` (as the one constant `B₀(β₀)` of
  (3.43)), from `exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow_of_le`; the two forms
  above are these at `β₀ = β`.

AGAINST THE PRINT, FIRST: CMP 99 states (3.43) (p. 398) for the first covariant differences of
`G′` and (3.45) for `∇ G′ ∇*` at sources with a Hölder norm; the second covariant differences of
`G′` at a source with bounded covariant differences are not a display of the print. Here the
torus, unit spacing, the constant coupling `a`, an averaging kernel within `δ` of the axial cell
sum, and the plaquettes and `D⋆ ∂` of the field in the place of (3.35)-(3.36).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.40)–(3.45), pp. 397–398.
* T. Bałaban, *Propagators and renormalization transformations for lattice gauge theories. I*,
  Comm. Math. Phys. 95 (1984), 17–40.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

section Sources

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The Schauder step in the transported Hölder norm, at one geometry** (the second covariant
differences of the scalar Green function in the norm of T. Bałaban, CMP 99 (1985), 389, (3.40),
p. 397, for a Lipschitz source; no Hölder norm of the source is read). With the hypotheses of
`norm_euclideanField_torusDiffMatrix_covariantStep_inv_mulVec_le_of_cells` but its rate condition
at `p - 1` (`G′ = B⁻¹`, `B = Dᴴ D + Qᴴ W Q`, the cell bounds of CMP 99 (3.42) for `G′` and `D G′`,
`‖U(∂p) - 1‖ ≤ α ℓ(p)⁻²`, `‖(D⋆ ∂U)(l)‖ ≤ α ℓ(l)⁻³`, a source `t ∈ Y_p` with `∇ t ∈ X_{p-1}`
(norms `A`, `A₁`) and `Dᴴ D G′ t = t`), let `x, y` be sites, `w` a word from `x`, `ζ` a scalar,
`μ` a direction and `K` a constant such that every source `S` with
`‖S(z)‖ ≤ C ℓ(z)^{p-1} e^{-λ D(z, c₀)}` has
`‖T_w (ζ D_μ G′ S)(x_w) - (ζ D_μ G′ S)(x)‖ ≤ K C ℓ(y)^{p-1} e^{-λ D(y, c₀)}` (the transported
Hölder bound of the first entry of (3.43), p. 398, at the sources of `Y_{p-1}`). Then for every
direction `ν`, `‖T_w (ζ D_μ ∇_ν G′ t)(x_w) - (ζ D_μ ∇_ν G′ t)(x)‖ ≤
K (A₁ + s A) ℓ(y)^{p-1} e^{-λ D(y, c₀)}`, `s A` the bound of the commutator and averaging
sources in the constant of that theorem. Proof: the identity
`covariantStep_mulVec_inv_multiscaleOperatorW_mulVec_eq`, `∇_ν G′ t = G′ h`; the three summands of
`h` in `Y_{p-1}` as in that theorem (the hypothesis on `∇ t`;
`norm_euclideanField_covariantLaplacian_comm_le_zpow_of_plaquette` with `G′ t ∈ Y_{p+2}`,
`∇ G′ t ∈ X_{p+1}` from the cell bounds summed over the cells;
`norm_euclideanField_averagingTerm_le_zpow`); the hypothesis on `K` at `S = h`. -/
theorem norm_pathHolonomy_smul_covariantStep_inv_mulVec_sub_le_of_cells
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
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1)) (c₀ : ι → ZMod n)
    (t : (ι → ZMod n) × κ → ℂ) {A A₁ : ℝ} (hA : 0 ≤ A) (hA₁ : 0 ≤ A₁)
    (ht : ∀ y, ‖euclideanField t y‖ ≤
      A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (hdt : ∀ y μ, ‖euclideanField (torusDiffMatrix U *ᵥ t) (y, μ)‖ ≤
      A₁ * layerScale L k Ω y ^ (p - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (hΔ : ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ
      ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ t) = t)
    (ν μ : ι) (x y₀ : ι → ZMod n) (w : List (ι × Bool)) (ζ : (ι → ZMod n) → ℂ) {K : ℝ}
    (hH : ∀ (S : (ι → ZMod n) × κ → ℂ) (C : ℝ), 0 ≤ C →
      (∀ z, ‖euclideanField S z‖ ≤
        C * layerScale L k Ω z ^ (p - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀))) →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
            euclideanField (torusDiffMatrix U *ᵥ ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ S))
              (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
        ζ x • euclideanField (torusDiffMatrix U *ᵥ ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ S))
          (x, μ)‖ ≤
        K * C * layerScale L k Ω y₀ ^ (p - 1) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y₀ c₀))) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
          euclideanField (torusDiffMatrix U *ᵥ (covariantStep (Pi.single · 1) U ν *ᵥ
            ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ t)))
            (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
      ζ x • euclideanField (torusDiffMatrix U *ᵥ (covariantStep (Pi.single · 1) U ν *ᵥ
        ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ t))) (x, μ)‖ ≤
      K *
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
        layerScale L k Ω y₀ ^ (p - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y₀ c₀)) := by
  have hO : multiscaleOperator L k Ω U Q a = multiscaleOperatorW U Q (cellWeight L k Ω a) := rfl
  rw [hO] at hB hG hD hΔ hH ⊢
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
  rw [covariantStep_mulVec_inv_multiscaleOperatorW_mulVec_eq U Q (cellWeight L k Ω a) hB ν t hΔ]
  refine hH _ _ (by positivity) fun y ↦ ?_
  rw [euclideanField_add, euclideanField_add]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  refine (add_le_add (add_le_add (hs1 y) (hs2 y)) (hs3 y)).trans_eq ?_
  ring

end Sources
section Class

variable (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

/-- **The Schauder step in the transported Hölder norm at every geometry, with one constant for all
exponents up to `β₀`** (the form of
`exists_norm_pathHolonomy_smul_covariantStep_inv_cellKernel_sub_le` with one constant for
`0 ≤ β ≤ β₀ < 1`, as the constant `B₀(β₀)` of T. Bałaban, CMP 99 (1985), 389, Theorem 3.1, (3.43),
p. 398; AGAINST THE PRINT as there: the second covariant differences of `G′` at a Lipschitz source
are not a display of the print): under the hypotheses of that theorem, with the function
`C(β, λ) ≥ 0` (`0 ≤ β < 1`), the rate, the separation, `δ₀`, `ε₁` and `ν₀` chosen before `β₀` and
`β`, the bound holds for every `0 ≤ β ≤ β₀ < 1` with `C(β₀, λ)`, the cutoff, the scale and the word
read at the exponent `β`. Proof: the proof of that theorem with
`exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow_of_le` at `(β₀, β)`; `C(β, λ) ≥ 0`
from its closed form. -/
theorem exists_norm_pathHolonomy_smul_covariantStep_inv_cellKernel_sub_le_of_le
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ)
    (R : ℕ) (p : ℤ) :
    ∃ Cf : ℝ → ℝ → ℝ, ∃ δ' ϱ₀ δ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < δ' ∧ 1 < ϱ₀ ∧ 0 < δ₀ ∧ 0 < ε₁ ∧
    (∀ β lam : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β lam) ∧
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
      ∀ ε : ℝ, ε ≤ ε₁ →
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
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod n) (ζ : (ι → ZMod n) → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ : ι) (x : ι → ZMod n) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
              euclideanField (torusDiffMatrix U *ᵥ (covariantStep (Pi.single · 1) U ν *ᵥ
                ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ t)))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
          ζ x • euclideanField (torusDiffMatrix U *ᵥ (covariantStep (Pi.single · 1) U ν *ᵥ
            ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ t))) (x, μ)‖ ≤
        Cf β₀ lam * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          ((A + A₁) * layerScale L k Ω y ^ (p - 1) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) := by
  obtain ⟨B, δ', ϱ₀, δ₀, ε₁, ν₀, hB, hδ', hδ₀, hε₁, hS1⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨B₃, δ₃, ϱ₃, δ₃₀, ε₃, ν₃, ε₃₀, hε₃₀, C₃, hC₃, hB₃, hδ₃, hδ₃₀, hε₃, H₃⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow_of_le (ι := ι) (κ := κ) hL ha hγ
      R
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  obtain ⟨δm, hδm⟩ : ∃ r : ℝ, r = min δ' δ₃ := ⟨_, rfl⟩
  have hδm0 : 0 < δm := by rw [hδm]; exact lt_min hδ' hδ₃
  have hδm1 : δm ≤ δ' := by rw [hδm]; exact min_le_left _ _
  have hδm3 : δm ≤ δ₃ := by rw [hδm]; exact min_le_right _ _
  obtain ⟨εo, hεo⟩ : ∃ r : ℝ, r = min ε₁ (min ε₃ (ε₃₀ / (L : ℝ) ^ 2)) := ⟨_, rfl⟩
  have hεo0 : 0 < εo := by rw [hεo]; exact lt_min hε₁ (lt_min hε₃ (div_pos hε₃₀ hL2))
  have hεo1 : εo ≤ ε₁ := by rw [hεo]; exact min_le_left _ _
  have hεo3 : εo ≤ ε₃ := by rw [hεo]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hLεo : (L : ℝ) ^ 2 * εo ≤ ε₃₀ := by
    have h : εo ≤ ε₃₀ / (L : ℝ) ^ 2 := by
      rw [hεo]
      exact (min_le_right _ _).trans (min_le_right _ _)
    calc (L : ℝ) ^ 2 * εo ≤ (L : ℝ) ^ 2 * (ε₃₀ / (L : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h hL2.le
      _ = ε₃₀ := mul_div_cancel₀ _ hL2.ne'
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (p.natAbs + 1 + 4 * Fintype.card ι) * Real.log L := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  obtain ⟨ϱ₁, hϱ₁⟩ : ∃ r : ℝ, r = max (max ϱ₀ ϱ₃)
      (max (2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L)
        (2 + 4 * Y / δm)) := ⟨_, rfl⟩
  have hm : 2 + 4 * Y / δm ≤ ϱ₁ := by
    rw [hϱ₁]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hm₀ : ϱ₀ ≤ ϱ₁ := by
    rw [hϱ₁]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hm₃ : ϱ₃ ≤ ϱ₁ := by
    rw [hϱ₁]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hmR : 2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤
      ϱ₁ := by
    rw [hϱ₁]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have h4Y : 0 ≤ 4 * Y / δm := by positivity
  have hϱ1 : 1 < ϱ₁ := by linarith
  have hbase : Y ≤ δm / 4 * (ϱ₁ - 1) := by
    calc Y = Y * (δm / δm) := by rw [div_self hδm0.ne', mul_one]
      _ = δm / 4 * (4 * Y / δm) := by ring
      _ ≤ δm / 4 * (ϱ₁ - 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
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
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ → ℝ → ℝ, ∀ β lam, Cf β lam =
      ((32 / (1 - β) * ((1 + a * B₃) +
          2 * Fintype.card ι * (1 + C₃ * ((L : ℝ) ^ 2 * εo)) * (B₃ * L) +
          (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C₃ * ((L : ℝ) ^ 2 * εo)) +
            Fintype.card ι * (C₃ * ((L : ℝ) ^ 2 * εo) ^ 2) +
            3 * Fintype.card ι * (C₃ * ((L : ℝ) ^ 2 * εo)) ^ 2) * (B₃ * (L : ℝ) ^ 2)) +
        2 * (C₃ * ((L : ℝ) ^ 2 * εo)) * (B₃ * L) +
        ((C₃ * ((L : ℝ) ^ 2 * εo)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - β)) +
            6 * (1 + 2 * Fintype.card ι)) * (C₃ * ((L : ℝ) ^ 2 * εo)) +
          (Fintype.card ι * (32 / (1 - β)) + 6 * Fintype.card ι) *
            ((L : ℝ) ^ 2 * εo + 12 * (C₃ * ((L : ℝ) ^ 2 * εo)) ^ 2))) * (B₃ * (L : ℝ) ^ 2)) +
        2 * (B₃ * L)) *
        (Real.exp (δ₃ * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
          L + 2 * Fintype.card ι)) * Real.exp (δ₃ * Fintype.card ι)) *
        ((L : ℝ) ^ (p - 1).natAbs * Real.exp ((2 * lam + δ₃ / 4) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δ₃ / 4)) *
        (1 + ((εo + 2 * Fintype.card ι * εo ^ 2 * (L : ℝ) ^ 4) *
              ((L : ℝ) ^ (p + 2).natAbs *
                Real.exp ((p + 2).natAbs * (Real.log L / (ϱ₁ - 1)) + lam)) +
            Fintype.card ι * εo * (L : ℝ) ^ 2 *
              ((L : ℝ) ^ (p + 1).natAbs *
                  Real.exp ((p + 1).natAbs * (Real.log L / (ϱ₁ - 1)) + lam) +
                ((L : ℝ) ^ (p + 1).natAbs *
                  Real.exp ((p + 1).natAbs * (Real.log L / (ϱ₁ - 1)) + lam)) ^ 2) +
            a * (Fintype.card κ : ℝ) ^ 3 * Real.exp (2 * lam * Fintype.card ι)) *
          (B * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + δ' / 4) * Fintype.card ι) *
            layerSumConst (Fintype.card ι) L (δ' / 4))) := ⟨_, fun _ _ ↦ rfl⟩
  refine ⟨Cf, δm, ϱ₁, min δ₀ δ₃₀, εo, max ν₀ ν₃, hδm0, hϱ1, lt_min hδ₀ hδ₃₀, hεo0,
    fun β lam hβ0 hβ1 ↦ ?_,
    fun n _ k Ω hgeom hn hsep o ho ho' U M δ hM hδ hδδ hQ ε hε hU hdiv lam hlam hlam' c₀ t A
      A₁ hA hA₁ ht hdt hΔ β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ x w ↦ ?_⟩
  · have h₃ := layerSumConst_nonneg (Fintype.card ι) L (δ₃ / 4)
    have h' := layerSumConst_nonneg (Fintype.card ι) L (δ' / 4)
    have hC₃' : 0 ≤ C₃ := hC₃
    have h1β : 0 < 1 - β := sub_pos.2 hβ1
    rw [hCf]
    positivity
  have hsep0 : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hm₀ (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hn0 : ν₀ * L ^ k ≤ n := (Nat.mul_le_mul_right _ (le_max_left _ _)).trans hn
  have hn3 : ν₃ * L ^ k ≤ n := (Nat.mul_le_mul_right _ (le_max_right _ _)).trans hn
  have hδ0 : δ ≤ δ₀ := hδδ.trans (min_le_left _ _)
  have hδ3 : δ ≤ δ₃₀ := hδδ.trans (min_le_right _ _)
  have hUo : ∀ pl : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U pl :
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        εo / layerScale L k Ω pl.site ^ 2 := fun pl ↦
    (hU pl).trans (div_le_div_of_nonneg_right hε
      (pow_pos (layerScale_pos hgeom.one_le pl.site) 2).le)
  have hdivo : ∀ l : LatticeLink (ι → ZMod n) ι,
      ‖plaquetteDivergence (Pi.single · 1) 1 U l‖ ≤ εo / layerScale L k Ω l.site ^ 3 := fun l ↦
    (hdiv l).trans (div_le_div_of_nonneg_right hε
      (pow_pos (layerScale_pos hgeom.one_le l.site) 3).le)
  have hBu : IsUnit (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a) := by
    open scoped ComplexOrder in
    exact (isHermitian_multiscaleOperator.posDef_of_sum_mul_norm_sq_le
      (Γ := fun b : (ι → ZMod n) × κ ↦ γ / layerScale L k Ω b.1 ^ 2)
      (fun b ↦ div_pos hγ (pow_pos (layerScale_pos hgeom.one_le b.1) 2))
      (sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperator_mulVec hgeom.one_le hgeom.nested
        hgeom.block ha.le hQ.cell)).isUnit
  have hr1 : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam - δ' / 4) * (ϱ₁ - 1) := by
    have h1 : δm / 4 * (ϱ₁ - 1) ≤ (δ' - lam - δ' / 4) * (ϱ₁ - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hs1 : 2 * Fintype.card ι * Real.log L ≤ δ' / 4 / 2 * (ϱ₁ - 1) := by
    have h1 : δm / 4 / 2 * (ϱ₁ - 1) ≤ δ' / 4 / 2 * (ϱ₁ - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hr3 : ((p - 1).natAbs : ℝ) * Real.log L ≤ (δ₃ - lam - δ₃ / 4) * (ϱ₁ - 1) := by
    have h1 : δm / 4 * (ϱ₁ - 1) ≤ (δ₃ - lam - δ₃ / 4) * (ϱ₁ - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hs3 : 2 * Fintype.card ι * Real.log L ≤ δ₃ / 4 / 2 * (ϱ₁ - 1) := by
    have h1 : δm / 4 / 2 * (ϱ₁ - 1) ≤ δ₃ / 4 / 2 * (ϱ₁ - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have ht' : ∀ z, ‖euclideanField t z‖ ≤ (A + A₁) * layerScale L k Ω z ^ p *
      Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω z c₀)) := fun z ↦
    (ht z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hA₁) (zpow_nonneg (layerScale_pos hgeom.one_le z).le _))
      (Real.exp_pos _).le)
  have hdt' : ∀ z μ', ‖euclideanField (torusDiffMatrix U *ᵥ t) (z, μ')‖ ≤
      (A + A₁) * layerScale L k Ω z ^ (p - 1) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω z c₀)) := fun z μ' ↦
    (hdt z μ').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hA) (zpow_nonneg (layerScale_pos hgeom.one_le z).le _))
      (Real.exp_pos _).le)
  obtain ⟨Kb, hKb⟩ : ∃ r : ℝ, r =
      ((32 / (1 - β₀) * ((1 + a * B₃) +
          2 * Fintype.card ι * (1 + C₃ * ((L : ℝ) ^ 2 * εo)) * (B₃ * L) +
          (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C₃ * ((L : ℝ) ^ 2 * εo)) +
            Fintype.card ι * (C₃ * ((L : ℝ) ^ 2 * εo) ^ 2) +
            3 * Fintype.card ι * (C₃ * ((L : ℝ) ^ 2 * εo)) ^ 2) * (B₃ * (L : ℝ) ^ 2)) +
        2 * (C₃ * ((L : ℝ) ^ 2 * εo)) * (B₃ * L) +
        ((C₃ * ((L : ℝ) ^ 2 * εo)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - β₀)) +
            6 * (1 + 2 * Fintype.card ι)) * (C₃ * ((L : ℝ) ^ 2 * εo)) +
          (Fintype.card ι * (32 / (1 - β₀)) + 6 * Fintype.card ι) *
            ((L : ℝ) ^ 2 * εo + 12 * (C₃ * ((L : ℝ) ^ 2 * εo)) ^ 2))) * (B₃ * (L : ℝ) ^ 2)) +
        2 * (B₃ * L)) *
        (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
        (Real.exp (δ₃ * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
          L + 2 * Fintype.card ι)) * Real.exp (δ₃ * Fintype.card ι)) *
        ((L : ℝ) ^ (p - 1).natAbs * Real.exp ((2 * lam + δ₃ / 4) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δ₃ / 4)) := ⟨_, rfl⟩
  have key := norm_pathHolonomy_smul_covariantStep_inv_mulVec_sub_le_of_cells
    hgeom hϱ1 hsep hεo0.le hUo hdivo hQ.supp hQ.norm_apply_le ha.le hBu hB
    (fun c hc f m₀ hf hm' z ↦ (hS1 n k Ω hgeom hn0 hsep0 o ho ho' U M δ hM hδ hδ0 hQ εo hεo0.le
      hεo1 hUo c hc f m₀ hf hm' z).1)
    (fun c hc f m₀ hf hm' z μ' ↦ (hS1 n k Ω hgeom hn0 hsep0 o ho ho' U M δ hM hδ hδ0 hQ εo
      hεo0.le hεo1 hUo c hc f m₀ hf hm' z).2 μ')
    p hlam (b := δ' / 4) (by positivity) hr1 hs1 c₀ t (A := A + A₁) (A₁ := A + A₁)
    (by positivity) (by positivity) ht' hdt' hΔ ν μ x y w ζ (K := Kb)
    (fun S C hC hS ↦ (H₃ n k Ω ϱ₁ hgeom hn3 hm₃ hmR hsep o ho ho' U M δ hM hδ hδ3 hQ εo
      hεo0.le hεo3 hLεo hUo (p - 1) lam (δ₃ / 4) hlam (by positivity) hr3 hs3 c₀ S C hC hS β₀ β hβ0
      hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ μ x w).trans_eq (by rw [hKb]; ring))
  refine key.trans_eq ?_
  rw [hKb, hCf]
  ring

/-- **The Schauder step in the transported Hölder norm, at every geometry** (the second covariant
differences of the scalar Green function in the norm of T. Bałaban, CMP 99 (1985), 389, (3.40),
p. 397, for an averaging kernel within `δ` of the axial cell sum and a Lipschitz source; no Hölder
norm of the source is read; AGAINST THE PRINT, FIRST: the print states (3.43) (p. 398) for the first
covariant differences of `G′` only; here the torus, unit spacing, the constant coupling `a`, the
plaquettes and `D⋆ ∂` of the field in the place of (3.35)-(3.36)). For every `L ≥ 2`, `a > 0`,
`γ > 0`, observation radius `R` and integer `p` there are a function `C(β, λ)`, a rate `δ' > 0`, a
separation `ϱ₀ > 1`, `δ₀ > 0`, `ε₁ > 0` and `ν₀` such that on every torus `(ℤ/n)^ι` with
`n ≥ ν₀ L^k`, for every multiscale geometry separated by `ϱ₀`, every averaging kernel within
`δ ≤ δ₀` of the axial cell sum with cell lower bound `γ`, every gauge field with
`‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²` and `‖(D⋆ ∂U)(l)‖ ≤ ε ℓ(l)⁻³`, `ε ≤ ε₁`, every rate `0 ≤ λ ≤ δ' / 2`
and every source `t` with `‖t(y)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}`,
`‖(∇_μ t)(y)‖ ≤ A₁ ℓ(y)^{p-1} e^{-λ D(y, c₀)}` and `Dᴴ D G′ t = t` (on the range of the Landau
projection: `conjTranspose_torusDiffMatrix_mul_self_mulVec_inv_mulVec_landau`): for every
`0 ≤ β < 1`, observation site `y`, cutoff `ζ` (`|ζ| ≤ Z`, support within `R ℓ(y)` of `y`, Hölder
constant `Z_β` at the scale `ℓ(y)`), directions `ν`, `μ`, site `x` and word `w`,
`‖T_w (ζ D_μ ∇_ν G′ t)(x_w) - (ζ D_μ ∇_ν G′ t)(x)‖ ≤
C(β, λ) (Z_β + Z) ℓ(y)^{1-β} |w|^β (A + A₁) ℓ(y)^{p-1} e^{-λ D(y, c₀)}`, `G′` the inverse of the
multiscale operator. Proof: the cell bounds of `G′` and `D G′` from
`exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette` and the Hölder bound of `D G′` at
the sources of `Y_{p-1}` from `exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow`, both
at the largest plaquette constant `ε₁` (`δ' = min` of their rates, `b = δ' / 4` in each cell sum,
the separation enlarged for the rate conditions at `p` and `p - 1`), in
`norm_pathHolonomy_smul_covariantStep_inv_mulVec_sub_le_of_cells` with both norms
of the source read as `A + A₁`; `G′` is invertible by the cell coercivity. -/
theorem exists_norm_pathHolonomy_smul_covariantStep_inv_cellKernel_sub_le
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ)
    (R : ℕ) (p : ℤ) :
    ∃ Cf : ℝ → ℝ → ℝ, ∃ δ' ϱ₀ δ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < δ' ∧ 1 < ϱ₀ ∧ 0 < δ₀ ∧ 0 < ε₁ ∧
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
      ∀ ε : ℝ, ε ≤ ε₁ →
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
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod n) (ζ : (ι → ZMod n) → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ : ι) (x : ι → ZMod n) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
              euclideanField (torusDiffMatrix U *ᵥ (covariantStep (Pi.single · 1) U ν *ᵥ
                ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ t)))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
          ζ x • euclideanField (torusDiffMatrix U *ᵥ (covariantStep (Pi.single · 1) U ν *ᵥ
            ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ t))) (x, μ)‖ ≤
        Cf β lam * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          ((A + A₁) * layerScale L k Ω y ^ (p - 1) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) := by
  obtain ⟨Cf, δ', ϱ₀, δ₀, ε₁, ν₀, h1, h2, h3, h4, -, H⟩ :=
    exists_norm_pathHolonomy_smul_covariantStep_inv_cellKernel_sub_le_of_le ι κ hL ha hγ R p
  exact ⟨Cf, δ', ϱ₀, δ₀, ε₁, ν₀, h1, h2, h3, h4, fun n _ k Ω hgeom hn hsep o ho ho' U M δ hM hδ hδδ
    hQ ε hε hU hdiv lam hlam hlam' c₀ t A A₁ hA hA₁ ht hdt hΔ β hβ0 hβ1 ↦ H n k Ω hgeom hn hsep o
    ho ho' U M δ hM hδ hδδ hQ ε hε hU hdiv lam hlam hlam' c₀ t A A₁ hA hA₁ ht hdt hΔ β β hβ0
    le_rfl hβ1⟩

end Class
end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

section Frame

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **The Schauder step in the transported Hölder norm on the range of the Landau projection, at
every uniformly averaging frame family, with one constant for all exponents up to `β₀`** (the form
of `IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_covariantStep_inv_landau_sub_le` with one
constant for `0 ≤ β ≤ β₀ < 1`, as the constant `B₀(β₀)` of T. Bałaban, CMP 99 (1985), 389, (3.43),
p. 398; AGAINST THE PRINT as there): under the hypotheses of that theorem, with the function
`C(β, λ) ≥ 0` (`0 ≤ β < 1`) and the other constants chosen before `β₀` and `β`, the bound holds for
every `0 ≤ β ≤ β₀ < 1` with `C(β₀, λ)`. Proof: the proof of that theorem with
`exists_norm_pathHolonomy_smul_covariantStep_inv_cellKernel_sub_le_of_le` at `(β₀, β)`;
`C(β, λ) = C'(β, λ) (1 + 2 C₂) ≥ 0`. -/
theorem IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_covariantStep_inv_landau_of_le
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (R : ℕ)
    (p : ℤ) :
    ∃ Cf : ℝ → ℝ → ℝ, ∃ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 < lam₀ ∧ 0 < ε₂ ∧
    (∀ β lam : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β lam) ∧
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
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
            (fun l ↦ ρ (φ (U l))) x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
            euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
              (covariantStep (Pi.single · 1) (fun l ↦ ρ (φ (U l))) ν *ᵥ
                ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                  fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                    (multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                        fun y ↦ s y.1) ⟨q, mem_univ _⟩)))
            (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ)) -
        ζ x • euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          (covariantStep (Pi.single · 1) (fun l ↦ ρ (φ (U l))) ν *ᵥ
            ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
              fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                (multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                    fun y ↦ s y.1) ⟨q, mem_univ _⟩))) (x, μ)‖ ≤
        Cf β₀ lam * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          ((A + A₁) * layerScale L k Ω y ^ (p - 1) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) := by
  obtain ⟨Cs, δ', ϱs, δ₀, εs, νs, hδ', -, hδ₀, hεs, hCs, HS⟩ :=
    exists_norm_pathHolonomy_smul_covariantStep_inv_cellKernel_sub_le_of_le ι κ hL ha
      hγ R p
  obtain ⟨C₂, lam₂, ϱ₂, e₂, ν₂, hC₂, hlam₂, he₂, H2⟩ :=
    hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha p
  obtain ⟨B₃, β₃, ϱ₃, ε₃, -, -, hε₃, hK⟩ :=
    hΦ.exists_isUnit_and_norm_inv_cornerGreenSq hγ hε₁ hC₀ hCρ hρ hL ha
  have hL0 : 0 < L := by omega
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ → ℝ → ℝ, ∀ β lam, Cf β lam = Cs β lam * (1 + 2 * C₂) :=
    ⟨_, fun _ _ ↦ rfl⟩
  refine ⟨Cf, min (δ' / 2) lam₂, max (max ϱ ϱs) (max ϱ₂ ϱ₃),
    min (min ε₁ e₂) (min ε₃ (min (εs / (Cρ + 1)) (δ₀ / (C₀ + 1)))), max νs ν₂,
    lt_min (half_pos hδ') hlam₂, by positivity, fun β lam hβ0 hβ1 ↦ by
      rw [hCf]; exact mul_nonneg (hCs β lam hβ0 hβ1) (by positivity),
    fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε hU hdiv lam hlam hlamle c₀ s A A₁
      hA hA₁ hs hds β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ x w ↦ ?_⟩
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
    (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a = Rℓ at hΔ h2 ⊢
  have hP : ∀ q : (ι → ZMod (towerSize L N K)) × κ, (Rℓ *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩ =
      s q - ((1 - Rℓ) *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩ := fun q ↦ by
    simp only [sub_mulVec, one_mulVec, Pi.sub_apply, sub_sub_cancel]
  refine (HS (towerSize L N K) k Ω hgeom hνk
    (hsep' ((le_max_right _ _).trans (le_max_left _ _))) o ho ho' (fun l ↦ ρ (φ (U l)))
    (fun c z ↦ Φ N K F U (layer k Ω c) z) (C₀ * ε) hMk (by positivity) hεe hQ ((Cρ + 1) * ε)
    hεd hUρ hdiv' lam hlam (hlamle.trans (min_le_left _ _)) c₀
    (fun q ↦ (Rℓ *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩) ((1 + C₂) * A + 2 * C₂ * A₁) (A₁ + C₂ * A)
    (by positivity) (by positivity) (fun y ↦ ?_) (fun y μ' ↦ ?_) hΔ β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ
    hZβ hζZ hζy hζβ ν μ x w).trans_eq ?_
  · have he : euclideanField (fun q ↦ (Rℓ *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩) y =
        euclideanField s y -
          euclideanField (fun q ↦ ((1 - Rℓ) *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩) y := by
      ext i
      exact hP (y, i)
    rw [he]
    exact (norm_sub_le _ _).trans (((add_le_add (hs y) (h2 y).1).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (by positivity)) (zpow_nonneg (layerScale_pos hgeom.one_le y).le _))
        (Real.exp_pos _).le))
  · have ht' : (fun q ↦ (Rℓ *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩) =
        s - fun q ↦ ((1 - Rℓ) *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩ := funext hP
    have he : ∀ u v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        euclideanField (u - v) (y, μ') = euclideanField u (y, μ') - euclideanField v (y, μ') :=
      fun u v ↦ by
        ext i
        rfl
    rw [ht', mulVec_sub, he]
    exact (norm_sub_le _ _).trans ((add_le_add (hds y μ') ((h2 y).2 μ')).trans_eq (by ring))
  · rw [hCf]
    ring

/-- **The Schauder step in the transported Hölder norm on the range of the Landau projection, at
every uniformly averaging frame family** (the second covariant differences of the scalar Green
function in the norm of T. Bałaban, CMP 99 (1985), 389, (3.40), p. 397; no Hölder norm of the
source is read; the Hölder form of
`IsUniformAveragingFrame.exists_norm_torusDiffMatrix_covariantStep_inv_landau_le`). If `Φ` is
uniformly averaging at `(M₀, a, γ, ε₁, ϱ, C₀)` with `γ, ε₁ > 0`, `C₀ ≥ 0`, and
`‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then for `L ≥ 2`, `a > 0`, an observation radius `R` and every integer
`p` there are a function `C(β, λ)`, `λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀` such that on every torus
with `M₀ ≤ L N`, `ν₀ ≤ N`, for every geometry separated by `ϱ₀`, axial order, contour choice and
field whose plaquettes are within `ε ℓ(p)⁻²` of `1` (read through `φ`) and whose represented field
`ρ ∘ φ ∘ U` has `‖(D⋆ ∂)(l)‖ ≤ ε ℓ(l)⁻³`, `0 ≤ ε ≤ ε₂`: for every rate `0 ≤ λ ≤ λ₀`, corner `c₀`
and source `s` with `‖s(y)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}` and
`‖(∇_μ s)(y)‖ ≤ A₁ ℓ(y)^{p-1} e^{-λ D(y, c₀)}`, the field `t = ℛ s` (`ℛ` the Landau projection on
the whole torus) has, for every `0 ≤ β < 1`, observation site `y`, cutoff `ζ` (`|ζ| ≤ Z`, support
within `R ℓ(y)` of `y`, Hölder constant `Z_β` at the scale `ℓ(y)`), directions `ν`, `μ`, site `x`
and word `w`, `‖T_w (ζ D_μ ∇_ν G′ t)(x_w) - (ζ D_μ ∇_ν G′ t)(x)‖ ≤
C(β, λ) (Z_β + Z) ℓ(y)^{1-β} |w|^β (A + A₁) ℓ(y)^{p-1} e^{-λ D(y, c₀)}`. Proof: as the pointwise
form, with
`Multiscale.exists_norm_pathHolonomy_smul_covariantStep_inv_cellKernel_sub_le` in
the place of the pointwise Schauder step: `Dᴴ D G′ t = t`
(`Multiscale.conjTranspose_torusDiffMatrix_mul_self_mulVec_inv_mulVec_landau`); `t = s - (1 - ℛ) s`
has `‖t(y)‖ ≤ (1 + C₂) A ℓ(y)^p e^{-λ D(y, c₀)}` and
`‖(∇_μ t)(y)‖ ≤ (A₁ + C₂ A) ℓ(y)^{p-1} e^{-λ D(y, c₀)}`
(`IsUniformAveragingFrame.exists_norm_one_sub_multiscaleLandauProjection_zpow_le`), read with the
norms `(1 + C₂) A + 2 C₂ A₁` and `A₁ + C₂ A` (their sum is `(1 + 2 C₂) (A + A₁)`). -/
theorem IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_covariantStep_inv_landau_sub_le
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (R : ℕ)
    (p : ℤ) :
    ∃ Cf : ℝ → ℝ → ℝ, ∃ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 < lam₀ ∧ 0 < ε₂ ∧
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
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
            (fun l ↦ ρ (φ (U l))) x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
            euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
              (covariantStep (Pi.single · 1) (fun l ↦ ρ (φ (U l))) ν *ᵥ
                ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                  fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                    (multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                        fun y ↦ s y.1) ⟨q, mem_univ _⟩)))
            (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ)) -
        ζ x • euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          (covariantStep (Pi.single · 1) (fun l ↦ ρ (φ (U l))) ν *ᵥ
            ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
              fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                (multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                    fun y ↦ s y.1) ⟨q, mem_univ _⟩))) (x, μ)‖ ≤
        Cf β lam * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          ((A + A₁) * layerScale L k Ω y ^ (p - 1) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) := by
  obtain ⟨Cf, lam₀, ϱ₀, ε₂, ν₀, h1, h2, -, H⟩ :=
    hΦ.exists_norm_pathHolonomy_smul_covariantStep_inv_landau_of_le hγ hε₁ hC₀ hCρ hρ hL ha R p
  exact ⟨Cf, lam₀, ϱ₀, ε₂, ν₀, h1, h2, fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε
    hU hdiv lam hlam hlamle c₀ s A A₁ hA hA₁ hs hds β hβ0 hβ1 ↦ H N K k Ω hgeom hkK hM₀ hν hsep o ho
    ho' F hF U ε hε hεε hU hdiv lam hlam hlamle c₀ s A A₁ hA hA₁ hs hds β β hβ0 le_rfl hβ1⟩

end Frame

end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.norm_pathHolonomy_smul_covariantStep_inv_mulVec_sub_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_pathHolonomy_smul_covariantStep_inv_mulVec_sub_le_of_cells

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantStep_inv_cellKernel_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantStep_inv_cellKernel_sub_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_covariantStep_inv_landau_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_covariantStep_inv_landau_sub_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantStep_inv_cellKernel_sub_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantStep_inv_cellKernel_sub_le_of_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_covariantStep_inv_landau_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_covariantStep_inv_landau_of_le
