/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauGreenColour
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledFormGreenCell
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerGradient

/-!
# The Ward correction at an arbitrary colour

Let `P = D G' R` be the gauge directions of the range of the Landau projection, `𝒦` a
nearest-neighbour matrix from sites to bonds (the Hessian applied to `D`), `𝒲 = 𝒦 G' R` and
`𝒲ᴴ = R G' 𝒦ᴴ`. For a map `G̃` of `1`-forms and a source `s₀`, a solution of
`u = s₀ + 𝒲ᴴ (P u - G̃ 𝒲 u)` is bounded when the entries of `𝒦` are small, and so are `P u` and
`G̃ 𝒲 u`.

* `exists_norm_conjTranspose_inv_landau_le_contourFrame`: `𝒲ᴴ` in the scale-weighted sup norms;
* `exists_norm_wardCorrection_zpow_le_contourFrame`: the solution at every integer weight, with the
  covariant gradients when the gradient of the source is bounded;
* `exists_norm_landau_inv_conjTranspose_torusDiffMatrix_le_cell_contourFrame`: `Pᴴ f = R G' Dᴴ f`
  for a `1`-form `f` on the bonds of one cell.

The bounds use only the weighted bounds of `G̃` and the size of the entries of `𝒦`; the regime of
the constrained Green operator does not enter.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [CStarAlgebra A]

/-- The nearest-neighbour graph of the torus. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ Pi.single μ 1)

/-- **The adjoint gauge defect in the scale-weighted sup norms, at any colour**: `ρ` is a unitary
representation of `unitary A` with `‖ρ(u) - 1‖ ≤ C_ρ ‖u - 1‖`, `L ≥ 2`, `a > 0` and `q` an integer.
There are `C ≥ 0`, `λ₀ > 0`, `ϱ₀`, `ε₂ > 0`, `ν₀`, bound before the volume, the depth, the geometry
and the background, such that at a background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ε ≤ ε₂`, for a matrix
`𝒦` with `ℓ(x) ℓ(y)² ‖𝒦((x, μ), y)‖ ≤ E₀ (1_{y = x} + 1_{y = x + e_μ})` and a `1`-form with
`‖h‖ ≤ A₀ ℓ^q e^{-λ D(·, c₀)}`, `0 ≤ λ ≤ λ₀`, the field `𝒲ᴴ h = R G' 𝒦ᴴ h` is at most
`C E₀ A₀ ℓ^{q-1} e^{-λ D(·, c₀)}` and its covariant gradient at most the same with `ℓ^{q-2}`. -/
theorem exists_norm_conjTranspose_inv_landau_le_contourFrame [Nonempty ι]
    (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary A, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : A) - 1‖) {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (q : ℤ) :
    ∃ C lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j < (𝕋).dist x y) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
    ∀ (𝒦 : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
      (E₀ : ℝ), 0 ≤ E₀ →
      (∀ j y, layerScale L k Ω j.1.1 * layerScale L k Ω y.1 ^ 2 * ‖𝒦 j y‖ ≤
        E₀ * ((if j.1.1 = y.1 then 1 else 0) +
          (if j.1.1 + Pi.single j.1.2 1 = y.1 then 1 else 0))) →
    ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ → ∀ (c₀ : ι → ZMod (towerSize L N K))
      (h : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (A₀ : ℝ), 0 ≤ A₀ →
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField h l‖ ≤
        A₀ * layerScale L k Ω l.1 ^ q *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀))) →
    let G' := (multiscaleOperator L k Ω (fun l ↦ ρ (W l)) (cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ)) a)⁻¹
    let R := multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (W l)) (cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ)) a
    ∀ x : ι → ZMod (towerSize L N K),
      ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (R *ᵥ fun y ↦ (G' *ᵥ (𝒦ᴴ *ᵥ h)) y.1) ⟨w, mem_univ _⟩) x‖ ≤
        C * E₀ * A₀ * layerScale L k Ω x ^ (q - 1) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (W l)) *ᵥ
          fun w : (ι → ZMod (towerSize L N K)) × κ ↦
            (R *ᵥ fun y ↦ (G' *ᵥ (𝒦ᴴ *ᵥ h)) y.1) ⟨w, mem_univ _⟩) (x, μ)‖ ≤
        C * E₀ * A₀ * layerScale L k Ω x ^ (q - 2) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  obtain ⟨C₃, lam₃, ϱ₃, ε₃, ν₃, hC₃, hlam₃, hε₃, H₃⟩ :=
    exists_norm_inv_multiscaleOperator_landau_zpow_le_contourFrame (ι := ι) ρ hCρ hρ hL ha (q - 3)
  have hL0 : 0 < L := by omega
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ ϱ₀ : ℝ, ϱ₀ = max ϱ₃ 2 := ⟨_, rfl⟩
  have hϱ₀' := hϱ₀.ge
  simp only [max_le_iff] at hϱ₀'
  have hϱ1 : 1 < ϱ₀ := by linarith [hϱ₀'.2]
  have hθ : 0 ≤ Real.log L / (ϱ₀ - 1) := div_nonneg (Real.log_nonneg hL1R) (by linarith)
  obtain ⟨kH, hkHd⟩ : ∃ kH : ℝ, kH = 2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 *
      (L : ℝ) ^ (q - 1).natAbs *
        Real.exp ((q - 1).natAbs * (Real.log L / (ϱ₀ - 1)) + lam₃) := ⟨_, rfl⟩
  have hkH : 0 ≤ kH := by rw [hkHd]; positivity
  refine ⟨C₃ * kH, lam₃, ϱ₀, ε₃, ν₃, by positivity, hlam₃, hε₃, fun N K _ k Ω hgeom hkK hν hsep W ε
    hε hεε hW 𝒦 E₀ hE₀ hK lam hlam hlamle c₀ h A₀ hA₀ hh ↦ ?_⟩
  intro G' R x
  have h1 := norm_euclideanField_conjTranspose_mulVec_le_of_entry_adjacent hgeom hϱ1 hsep 𝒦 hE₀
    hK q hlam c₀ h hA₀ hh
  have h2 : ∀ y, ‖euclideanField (𝒦ᴴ *ᵥ h) y‖ ≤ kH * E₀ * A₀ * layerScale L k Ω y ^ (q - 3) *
      Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := fun y ↦ by
    refine (h1 y).trans ?_
    have h4 : Real.exp ((q - 1).natAbs * (Real.log L / (ϱ₀ - 1)) + lam) ≤
        Real.exp ((q - 1).natAbs * (Real.log L / (ϱ₀ - 1)) + lam₃) := by gcongr
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (zpow_nonneg (layerScale_pos hL0 y).le _)) (Real.exp_pos _).le
    calc _ ≤ 2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (q - 1).natAbs *
          Real.exp ((q - 1).natAbs * (Real.log L / (ϱ₀ - 1)) + lam₃) * A₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity)) hA₀
      _ = _ := by rw [hkHd]; ring
  obtain ⟨h5, h6⟩ := H₃ N K k Ω hgeom hkK hν (fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hϱ₀'.1 (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)) W ε hε hεε hW lam hlam hlamle c₀ _ _ h2 _ (Or.inr rfl) x
  exact ⟨h5.trans_eq (by rw [show q - 3 + 2 = q - 1 by ring]; ring),
    fun μ ↦ (h6 μ).trans_eq (by rw [show q - 3 + 1 = q - 2 by ring]; ring)⟩

/-- **The Ward correction in the scale-weighted sup norms, at any colour and every integer weight
`p`**: `ρ` is a unitary representation of `unitary A` with `‖ρ(u) - 1‖ ≤ C_ρ ‖u - 1‖`, `L ≥ 2`,
`a > 0`. There is `λ₀ > 0` such that for `C_G ≥ 0` there are `C ≥ 0`, `ϱ₀`, `ε₂ > 0`, `e₂ > 0`,
`ν₀`, bound before the volume, the depth, the geometry and the background, with the following
property at a background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²` and `‖D⋆ ∂(ρ ∘ W)‖ ≤ ε ℓ⁻³`, `ε ≤ ε₂`.
Let `𝒦` be a matrix whose entries satisfy
`ℓ(x) ℓ(y)² ‖𝒦((x, μ), y)‖ ≤ E₀ (1_{y = x} + 1_{y = x + e_μ})`, `E₀ ≤ e₂`, and let `G̃` send
`1`-forms of size `B ℓ^{p-1} e^{-λ D(·, c₀)}` to `1`-forms of size `C_G B ℓ^{p+1} e^{-λ D(·, c₀)}`
with covariant gradients of size `C_G B ℓ^p e^{-λ D(·, c₀)}`, `0 ≤ λ ≤ λ₀`. If
`‖s₀‖ ≤ S ℓ^p e^{-λ D(·, c₀)}` and `u = s₀ + (𝒲ᴴ P u - 𝒲ᴴ G̃ 𝒲 u)`, then `P u` and `G̃ 𝒲 u` are
together at most `C S ℓ^{p+1} e^{-λ D(·, c₀)}`; if moreover `‖D s₀‖ ≤ S ℓ^{p-1} e^{-λ D(·, c₀)}`,
their covariant gradients are at most `C S ℓ^p e^{-λ D(·, c₀)}`. -/
theorem exists_norm_wardCorrection_zpow_le_contourFrame [Nonempty ι]
    (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary A, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : A) - 1‖) {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (p : ℤ) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ CG : ℝ, 0 ≤ CG →
    ∃ C ϱ₀ ε₂ e₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < ε₂ ∧ 0 < e₂ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j < (𝕋).dist x y) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖plaquetteDivergence (Pi.single · 1) 1 (fun l ↦ ρ (W l)) l‖ ≤
          ε / layerScale L k Ω l.site ^ 3) →
    ∀ (𝒦 : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
      (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ e₂ →
      (∀ j y, layerScale L k Ω j.1.1 * layerScale L k Ω y.1 ^ 2 * ‖𝒦 j y‖ ≤
        E₀ * ((if j.1.1 = y.1 then 1 else 0) +
          (if j.1.1 + Pi.single j.1.2 1 = y.1 then 1 else 0))) →
    ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ → ∀ (c₀ : ι → ZMod (towerSize L N K))
      (Gt : Matrix (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)
        (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) ℂ),
      (∀ (f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (B : ℝ), 0 ≤ B →
        (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField f l‖ ≤
          B * layerScale L k Ω l.1 ^ (p - 1) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun b' ↦ (Gt *ᵥ fun j ↦ f j.1) ⟨b', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
            CG * B * layerScale L k Ω x ^ (p + 1) *
              Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) ∧
          ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (W l)) *ᵥ fun s ↦
              (Gt *ᵥ fun j ↦ f j.1) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
            CG * B * layerScale L k Ω x ^ p *
              Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀))) →
    ∀ (s₀ : (ι → ZMod (towerSize L N K)) × κ → ℂ) (S : ℝ), 0 ≤ S →
      (∀ y, ‖euclideanField s₀ y‖ ≤ S * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
    let G' := (multiscaleOperator L k Ω (fun l ↦ ρ (W l)) (cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ)) a)⁻¹
    let R := multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (W l)) (cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ)) a
    let D := torusDiffMatrix (fun l ↦ ρ (W l))
    ∀ u : (ι → ZMod (towerSize L N K)) × κ → ℂ,
      u = s₀ +
        (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (R *ᵥ fun y ↦ (G' *ᵥ (𝒦ᴴ *ᵥ (D *ᵥ (G' *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦
              (R *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (R *ᵥ fun y ↦ (G' *ᵥ (𝒦ᴴ *ᵥ fun l' ↦
            (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              (𝒦 *ᵥ (G' *ᵥ fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                (R *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1) ⟨l', Or.inl (mem_univ _)⟩)) y.1)
            ⟨w, mem_univ _⟩) →
      (∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField (D *ᵥ (G' *ᵥ fun q : (ι → ZMod (towerSize L N K)) × κ ↦
            (R *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) (x, ν)‖ +
          ‖euclideanField (fun l' ↦
            (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              (𝒦 *ᵥ (G' *ᵥ fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                (R *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1) ⟨l', Or.inl (mem_univ _)⟩)
            (x, ν)‖ ≤ C * S * layerScale L k Ω x ^ (p + 1) *
              Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀))) ∧
      ((∀ y ξ, ‖euclideanField (D *ᵥ s₀) (y, ξ)‖ ≤ S * layerScale L k Ω y ^ (p - 1) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν μ' : ι),
        ‖euclideanField (D *ᵥ fun s ↦
            (D *ᵥ (G' *ᵥ fun q : (ι → ZMod (towerSize L N K)) × κ ↦
              (R *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2)) (x, μ')‖ +
          ‖euclideanField (D *ᵥ fun s ↦
            (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              (𝒦 *ᵥ (G' *ᵥ fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                (R *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
          C * S * layerScale L k Ω x ^ p *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀))) := by
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ hL ha
  have hC₀ : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C₁, lam₁, ϱ₁, ε₁', ν₁, hC₁, hlam₁, hε₁', H₁⟩ :=
    exists_norm_inv_multiscaleOperator_landau_zpow_le_contourFrame (ι := ι) ρ hCρ hρ hL ha p
  obtain ⟨C₃, lam₃, ϱ₃, ε₃, ν₃, hC₃, hlam₃, hε₃, H₃⟩ :=
    exists_norm_conjTranspose_inv_landau_le_contourFrame (ι := ι) ρ hCρ hρ hL ha (p + 1)
  obtain ⟨CS, lamS, ϱS, εS, νS, hCS, hlamS, hεS, HS⟩ :=
    hΦ.exists_norm_torusDiffMatrix_covariantStep_inv_landau_le hγ hε₁ hC₀ hCρ hρ hL ha p
  have hL0 : 0 < L := by omega
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ ϱ₀ : ℝ, ϱ₀ = max (max ϱ₁ ϱ₃) (max ϱS 2) := ⟨_, rfl⟩
  have hϱ₀' := hϱ₀.ge
  simp only [max_le_iff] at hϱ₀'
  obtain ⟨⟨hϱ₁, hϱ₃⟩, hϱS, hϱ2⟩ := hϱ₀'
  have hϱ1 : 1 < ϱ₀ := by linarith
  have hθ : 0 ≤ Real.log L / (ϱ₀ - 1) := div_nonneg (Real.log_nonneg hL1R) (by linarith)
  obtain ⟨lam₀, hlam₀⟩ : ∃ lam₀ : ℝ, lam₀ = min (min lam₁ lam₃) lamS := ⟨_, rfl⟩
  have hlam₀' := hlam₀.le
  simp only [le_min_iff] at hlam₀'
  obtain ⟨⟨hl₁, hl₃⟩, hlS⟩ := hlam₀'
  -- the constant of the matrix `𝒦`
  obtain ⟨kW, hkWd⟩ : ∃ kW : ℝ, kW = 2 * (Fintype.card κ : ℝ) ^ 2 * (L : ℝ) ^ (p + 2 - 2).natAbs *
      Real.exp ((p + 2 - 2).natAbs * (Real.log L / (ϱ₀ - 1)) + lam₀) := ⟨_, rfl⟩
  have hkW : 0 ≤ kW := by rw [hkWd]; positivity
  refine ⟨lam₀, by rw [hlam₀]; exact lt_min (lt_min hlam₁ hlam₃) hlamS, fun CG hCG ↦ ?_⟩
  obtain ⟨cT, hcT⟩ : ∃ cT : ℝ, cT = C₃ * (C₁ * (1 + CG * kW)) := ⟨_, rfl⟩
  have hcT0 : 0 ≤ cT := by rw [hcT]; positivity
  refine ⟨2 * (C₁ * (1 + CG * kW)) + 4 * CS, ϱ₀, min (min ε₁' ε₃) εS,
    min 1 (1 / (2 * (cT + 1))), max (max ν₁ ν₃) νS, by positivity,
    lt_min (lt_min hε₁' hε₃) hεS, by positivity, fun N K _ k Ω hgeom hkK hν hsep W ε hε hεε
      hW hdiv 𝒦 E₀ hE₀ hE₀e hK lam hlam hlamle c₀ Gt hGt s₀ S hS hs ↦ ?_⟩
  simp only [max_le_iff] at hν
  simp only [le_min_iff] at hεε hE₀e
  obtain ⟨hE1, hE2⟩ := hE₀e
  have hsep' {r : ℝ} (hr : r ≤ ϱ₀) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
  have hcTE : cT * E₀ ≤ 1 / 2 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * (cT + 1))).1 hE2
    nlinarith
  have hz : ∀ (q : ℤ) x, 0 ≤ layerScale L k Ω x ^ q := fun q x ↦
    zpow_nonneg (layerScale_pos hL0 x).le q
  have he : ∀ x, 0 ≤ Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := fun x ↦
    (Real.exp_pos _).le
  intro G' R D u hu
  -- `G' R` on `Y_p`, `𝒲` and `G̃ 𝒲`
  obtain ⟨GR, hGRd⟩ : ∃ GR : ((ι → ZMod (towerSize L N K)) × κ → ℂ) →
      (ι → ZMod (towerSize L N K)) × κ → ℂ, GR = fun u ↦ G' *ᵥ fun q ↦
        (R *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩ := ⟨_, rfl⟩
  obtain ⟨GW, hGWd⟩ : ∃ GW : ((ι → ZMod (towerSize L N K)) × κ → ℂ) →
      ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ, GW = fun u l' ↦
        (Gt *ᵥ fun j ↦ (𝒦 *ᵥ GR u) j.1) ⟨l', Or.inl (mem_univ _)⟩ := ⟨_, rfl⟩
  obtain ⟨WH, hWHd⟩ : ∃ WH : (((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) →
      (ι → ZMod (towerSize L N K)) × κ → ℂ, WH = fun v w ↦
        (R *ᵥ fun y ↦ (G' *ᵥ (𝒦ᴴ *ᵥ v)) y.1) ⟨w, mem_univ _⟩ := ⟨_, rfl⟩
  have hu' : u = s₀ + (WH (D *ᵥ GR u) - WH (GW u)) := by
    subst hWHd hGWd hGRd
    exact hu
  have F1 : ∀ (v : (ι → ZMod (towerSize L N K)) × κ → ℂ) (M : ℝ), 0 ≤ M →
      (∀ y, ‖euclideanField v y‖ ≤ M * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      (∀ x ν, ‖euclideanField (D *ᵥ GR v) (x, ν)‖ ≤ C₁ * M * layerScale L k Ω x ^ (p + 1) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀))) ∧
      ∀ x ν, ‖euclideanField (GW v) (x, ν)‖ ≤ CG * (kW * E₀ * (C₁ * M)) *
          layerScale L k Ω x ^ (p + 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) ∧
        ∀ μ', ‖euclideanField (D *ᵥ fun s ↦ GW v ((s.1, ν), s.2)) (x, μ')‖ ≤
          CG * (kW * E₀ * (C₁ * M)) * layerScale L k Ω x ^ p *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
    intro v M hM hv
    have h1 := H₁ N K k Ω hgeom hkK hν.1.1 (hsep' hϱ₁) W ε hε hεε.1.1 hW lam hlam
      (hlamle.trans hl₁) c₀ v M hv (GR v) (Or.inl (by rw [hGRd]))
    have h2 : ∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField (𝒦 *ᵥ GR v) l‖ ≤
        kW * E₀ * (C₁ * M) * layerScale L k Ω l.1 ^ (p - 1) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω l.1 c₀)) := fun l ↦ by
      have h3 := norm_euclideanField_mulVec_le_of_entry_adjacent hgeom hϱ1 hsep 𝒦 hE₀ hK (p + 2)
        hlam c₀ (GR v) (mul_nonneg hC₁ hM) (fun y ↦ (h1 y).1) l.1 l.2
      rw [show p + 2 - 3 = p - 1 by ring] at h3
      refine h3.trans ?_
      have h4 : Real.exp ((p + 2 - 2).natAbs * (Real.log L / (ϱ₀ - 1)) + lam) ≤
          Real.exp ((p + 2 - 2).natAbs * (Real.log L / (ϱ₀ - 1)) + lam₀) := by gcongr
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hz _ _)) (he _)
      calc _ ≤ 2 * (Fintype.card κ : ℝ) ^ 2 * E₀ * (L : ℝ) ^ (p + 2 - 2).natAbs *
            Real.exp ((p + 2 - 2).natAbs * (Real.log L / (ϱ₀ - 1)) + lam₀) * (C₁ * M) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity))
              (mul_nonneg hC₁ hM)
        _ = _ := by rw [hkWd]; ring
    refine ⟨fun x ν ↦ (h1 x).2 ν, fun x ν ↦ ?_⟩
    rw [hGWd]
    exact hGt _ _ (by positivity) h2 x ν
  -- `𝒲ᴴ` on `X_{p+1}`
  have F2 : ∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (M : ℝ), 0 ≤ M →
      (∀ x ν, ‖euclideanField v (x, ν)‖ ≤ M * layerScale L k Ω x ^ (p + 1) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀))) → ∀ x,
      ‖euclideanField (WH v) x‖ ≤ C₃ * E₀ * M * layerScale L k Ω x ^ p *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) ∧
      ∀ μ, ‖euclideanField (D *ᵥ WH v) (x, μ)‖ ≤ C₃ * E₀ * M *
        layerScale L k Ω x ^ (p - 1) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
    intro v M hM hv x
    have h1 := H₃ N K k Ω hgeom hkK hν.1.2 (hsep' hϱ₃) W ε hε hεε.1.2 hW 𝒦 E₀ hE₀ hK lam hlam
      (hlamle.trans hl₃) c₀ v M hM (fun l ↦ hv l.1 l.2) x
    rw [show p + 1 - 1 = p by ring, show p + 1 - 2 = p - 1 by ring] at h1
    rw [hWHd]
    exact h1
  -- the contraction, value and gradient
  have F3 : ∀ (v : (ι → ZMod (towerSize L N K)) × κ → ℂ) (M : ℝ), 0 ≤ M →
      (∀ y, ‖euclideanField v y‖ ≤ M * (layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))) → ∀ x,
      ‖euclideanField (WH (D *ᵥ GR v) - WH (GW v)) x‖ ≤ 1 / 2 * M *
        (layerScale L k Ω x ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀))) ∧
      ∀ μ, ‖euclideanField (D *ᵥ (WH (D *ᵥ GR v) - WH (GW v))) (x, μ)‖ ≤ 1 / 2 * M *
        (layerScale L k Ω x ^ (p - 1) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀))) := by
    intro v M hM hv x
    obtain ⟨h1, h2⟩ := F1 v M hM fun y ↦ (hv y).trans_eq (mul_assoc _ _ _).symm
    obtain ⟨h3, h4⟩ := F2 _ _ (by positivity) h1 x
    obtain ⟨h5, h6⟩ := F2 _ _ (by positivity) (fun x ν ↦ (h2 x ν).1) x
    have key : ∀ Z : ℝ, 0 ≤ Z → C₃ * E₀ * (C₁ * M) * Z +
        C₃ * E₀ * (CG * (kW * E₀ * (C₁ * M))) * Z ≤ 1 / 2 * M * Z := by
      intro Z hZ
      have h7 : C₃ * E₀ * (CG * (kW * E₀ * (C₁ * M))) ≤
          C₃ * E₀ * (CG * (kW * 1 * (C₁ * M))) := by gcongr
      have h8 : cT * E₀ * M ≤ 1 / 2 * M := mul_le_mul_of_nonneg_right hcTE hM
      have h9 : C₃ * E₀ * (C₁ * M) + C₃ * E₀ * (CG * (kW * 1 * (C₁ * M))) =
          cT * E₀ * M := by rw [hcT]; ring
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) hZ
    rw [euclideanField_sub, mulVec_sub]
    refine ⟨?_, fun μ ↦ ?_⟩
    · refine (norm_sub_le _ _).trans ((add_le_add h3 h5).trans ?_)
      rw [mul_assoc _ (layerScale L k Ω x ^ p), mul_assoc _ (layerScale L k Ω x ^ p)]
      exact key _ (mul_nonneg (hz _ _) (he _))
    · rw [euclideanField_sub]
      refine (norm_sub_le _ _).trans ((add_le_add (h4 μ) (h6 μ)).trans ?_)
      rw [mul_assoc _ (layerScale L k Ω x ^ (p - 1)), mul_assoc _ (layerScale L k Ω x ^ (p - 1))]
      exact key _ (mul_nonneg (hz _ _) (he _))
  -- the solution
  have hu₁ : ∀ y, ‖euclideanField u y‖ ≤ 2 * S * (layerScale L k Ω y ^ p *
      Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) := fun y ↦ by
    have h1 := norm_euclideanField_le_div_of_eq_add_of_contract
      (fun y ↦ layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
      (fun y ↦ mul_pos (zpow_pos (layerScale_pos hL0 y) _) (Real.exp_pos _))
      (fun v ↦ WH (D *ᵥ GR v) - WH (GW v)) (θ := 1 / 2) (by norm_num)
      (fun v M hM hv x ↦ (F3 v M hM hv x).1) hu'
      (fun x ↦ (hs x).trans_eq (mul_assoc _ _ _)) y
    exact h1.trans_eq (by ring)
  obtain ⟨h1, h2⟩ := F1 u (2 * S) (by positivity) fun y ↦ (hu₁ y).trans_eq (mul_assoc _ _ _).symm
  have hkey : CG * (kW * E₀ * (C₁ * (2 * S))) ≤ CG * (kW * 1 * (C₁ * (2 * S))) := by gcongr
  have h3 : 0 ≤ CS * S := mul_nonneg hCS hS
  have h4 : 0 ≤ C₁ * (2 * S) := by positivity
  refine ⟨fun x ν ↦ ?_, fun hs' x ν μ' ↦ ?_⟩
  · subst hGWd hGRd
    refine (add_le_add (h1 x ν) (h2 x ν).1).trans ?_
    rw [← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hz _ _)) (he x)
    calc _ ≤ C₁ * (2 * S) + CG * (kW * 1 * (C₁ * (2 * S))) := add_le_add le_rfl hkey
      _ ≤ C₁ * (2 * S) + CG * (kW * 1 * (C₁ * (2 * S))) + 4 * (CS * S) := by linarith
      _ = _ := by ring
  · have hu₂ : ∀ y ξ, ‖euclideanField (D *ᵥ u) (y, ξ)‖ ≤ 2 * S * layerScale L k Ω y ^ (p - 1) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := fun y ξ ↦ by
      have h2 := (F3 u (2 * S) (by positivity) hu₁ y).2 ξ
      rw [hu', mulVec_add, euclideanField_add]
      exact (norm_add_le _ _).trans ((add_le_add (hs' y ξ) h2).trans_eq (by ring))
    have h5 := HS N K k Ω hgeom hkK (Nat.zero_le _) hν.2 (hsep' hϱS) univ.toList (nodup_toList _)
      (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily W ε hε hεε.2
      hW hdiv lam hlam (hlamle.trans hlS) c₀ u (2 * S) (2 * S) (by positivity) (by positivity)
      (fun y ↦ (hu₁ y).trans_eq (mul_assoc _ _ _).symm) hu₂ ν x μ'
    rw [covariantStep_mulVec_eq_torusDiffMatrix_mulVec] at h5
    subst hGWd hGRd
    refine (add_le_add h5 ((h2 x ν).2 μ')).trans ?_
    rw [← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hz _ _)) (he x)
    calc _ ≤ CS * (2 * S + 2 * S) + CG * (kW * 1 * (C₁ * (2 * S))) := add_le_add le_rfl hkey
      _ ≤ CS * (2 * S + 2 * S) + CG * (kW * 1 * (C₁ * (2 * S))) + C₁ * (2 * S) := by linarith
      _ = _ := by ring

/-- **`Pᴴ f = R G' Dᴴ f` for a `1`-form on the bonds of one cell, at any colour**: `ρ` is a unitary
representation of `unitary A` with `‖ρ(u) - 1‖ ≤ C_ρ ‖u - 1‖`, `L ≥ 2`, `a > 0`. There are `C ≥ 0`,
`λ₀ > 0`, `ϱ₀`, `ε₂ > 0`, `ν₀`, bound before the volume, the depth, the geometry and the background,
such that at a background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ε ≤ ε₂`, a `1`-form `f` with `‖f‖ ≤ m`
which vanishes off the bonds based in the cell of the corner `c₀` has
`‖(R G' Dᴴ f)(x)‖ ≤ C m ℓ(x) e^{-λ D(x, c₀)}`, `0 ≤ λ ≤ λ₀`. No difference of `f` is read. -/
theorem exists_norm_landau_inv_conjTranspose_torusDiffMatrix_le_cell_contourFrame [Nonempty ι]
    (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary A, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : A) - 1‖) {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j < (𝕋).dist x y) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
    ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
    ∀ c₀ : ι → ZMod (towerSize L N K), layerCorner L k Ω c₀ = c₀ →
    ∀ (f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (m : ℝ), 0 ≤ m →
      (∀ e, f e ≠ 0 → layerCorner L k Ω e.1.1 = c₀) → (∀ l, ‖euclideanField f l‖ ≤ m) →
    let G' := (multiscaleOperator L k Ω (fun l ↦ ρ (W l)) (cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ)) a)⁻¹
    let R := multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (W l)) (cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ)) a
    ∀ x : ι → ZMod (towerSize L N K),
      ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (R *ᵥ fun y ↦ (G' *ᵥ ((torusDiffMatrix (fun l ↦ ρ (W l)))ᴴ *ᵥ f)) y.1)
            ⟨w, mem_univ _⟩) x‖ ≤
        C * m * layerScale L k Ω x * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ hL ha
  have hC₀ : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨B, δ, ϱ₂, hB, hδ, H⟩ :=
    exists_norm_euclideanField_inv_multiscaleOperatorW_conjTranspose_le_cell ι κ L ha.le le_rfl hγ
  obtain ⟨C₇, lam₇, ϱ₇, ε₇, ν₇, hC₇, hlam₇, hε₇, H7⟩ :=
    hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha 1
  have hL0 : 0 < L := by omega
  refine ⟨(1 + C₇) * (B * Real.exp (min δ lam₇ * Fintype.card ι)), min δ lam₇,
    max ϱ₁ (max ϱ₂ ϱ₇), min ε₁ ε₇, ν₇, by positivity, lt_min hδ hlam₇, lt_min hε₁ hε₇,
    fun N K _ k Ω hgeom hkK hν hsep W ε hε hεε hW lam hlam hlamle c₀ hc₀ f m hm hfc hfm ↦ ?_⟩
  simp only [le_min_iff] at hεε
  have hsep' {r : ℝ} (hr : r ≤ max ϱ₁ (max ϱ₂ ϱ₇)) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
  have hQ := (hΦ N K k Ω hgeom hkK (Nat.zero_le _) (hsep' (le_max_left _ _)) univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily
    W ε hε hεε.1 hW).2
  intro G' R x
  have hv : ∀ y, ‖euclideanField (G' *ᵥ ((torusDiffMatrix (fun l ↦ ρ (W l)))ᴴ *ᵥ f)) y‖ ≤
      B * Real.exp (min δ lam₇ * Fintype.card ι) * m * layerScale L k Ω y ^ (1 : ℤ) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := fun y ↦ by
    have hy := layerScale_pos (k := k) (Ω := Ω) hL0 y
    have h0 := H (towerSize L N K) k Ω _ hgeom
      ((le_max_left ϱ₂ ϱ₇).trans (le_max_right ϱ₁ _)) hsep (fun l ↦ ρ (W l)) _ hQ
      (cellWeight L k Ω a) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) c₀ hc₀ f m hm hfc hfm y
    have he := exp_neg_mul_layerDist_layerCorner_le hgeom hlam (hlamle.trans (min_le_left _ _)) y c₀
    refine h0.trans ?_
    calc _ ≤ B * layerScale L k Ω y * (Real.exp (min δ lam₇ * Fintype.card ι) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) * m := by
          gcongr
          exact he.trans (by gcongr)
      _ = _ := by rw [zpow_one]; ring
  have h1 := (H7 N K k Ω hgeom hkK (Nat.zero_le _) hν
    (hsep' ((le_max_right ϱ₂ ϱ₇).trans (le_max_right ϱ₁ _))) univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily W ε hε hεε.2 hW
    lam hlam (hlamle.trans (min_le_right _ _)) c₀ _ _ hv x).1
  refine ((norm_euclideanField_mulVec_le_add_one_sub R _ x).trans (add_le_add (hv x) h1)).trans_eq
    ?_
  rw [zpow_one]
  ring

end LatticeGauge.Multiscale
