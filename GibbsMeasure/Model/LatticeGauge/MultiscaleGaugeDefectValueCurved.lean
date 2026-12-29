/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeDefectPointwise
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowCovarianceCurved

/-!
# The value clauses of the Green operators at the Hessian: the inputs in weighted sup norms

T. Bałaban, CMP 99 (1985), 389, (3.126), (3.129)–(3.133), pp. 420–422. At the Hessian `Δ` of the
action (the part `E = Δ'` of the class of rows) the Ward defect of the gauge directions is the
local kernel `𝒲 = (H D) G′ R` (`H` the Hessian matrix, `D` the covariant differences, `G′` the
multiscale Green function of the averages of the gauge functions, `R` the Landau projection,
(3.116)–(3.120), pp. 418–419), and the values of the constrained Green operator and of the
constrained minimiser of the pulled form read the weighted sup norms of the site fields only.
This file supplies the inputs of those value bounds.

* `norm_euclideanField_torusDiffMatrix_mulVec_projection_le_of_cells`: `D G′ R : Y_p → X_{p+1}`
  at one geometry, from the cell bound of `D G′` (CMP 99 (3.42)) summed over the cells (CMP 96
  (1984), Lemma 2.1) and a bound of `1 - R` on `Y_p`.
* `IsUniformAveragingFrame.exists_norm_torusDiff_inv_landau_zpow_le`: its class form for every
  uniformly averaging frame family and every representation with `‖ρ u - 1‖ ≤ C_ρ ‖u - 1‖`, one
  constant for every geometry, field with small plaquettes and rate `λ ≤ λ₀`;
  `exists_norm_torusDiff_inv_landau_zpow_le_contourFrame_const_univ`: its hypotheses hold
  jointly at the contour frames, the constant domains and the flat field.
* `IsUniformAveragingFrame.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub`: for every map
  `G` of `1`-forms with the cell-weighted bounds of the Green function of the `1`-forms (REDUCTION
  on that bound), the a priori solution of `t = s + Θ t`, `Θ = 𝒲ᴴ A - 𝒲ᴴ G 𝒲`, and the two terms
  `A t`, `G 𝒲 t` of the correction `(A - G 𝒲) t`, `A = D G′ R`, in `Y_p` and `X_{p+1}`: the
  correction of the constrained Green operator and of the constrained minimiser of the pulled
  form on the range of `R`;
  `exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub_contourFrame_const_univ`: its
  hypotheses other than the bound of `G` hold jointly at the contour frames, the constant domains
  and the flat field.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

section Gradient

/-- **`D G′ R : Y_p → X_{p+1}`, at one geometry** (the covariant differences of the multiscale
Green function on the range of the Landau projection, T. Bałaban, CMP 99 (1985), 389, (3.25),
(3.42); here on the whole torus, the print's operators being on a domain with Dirichlet
conditions, p. 417): for a matrix `G′` on the site fields whose covariant differences have the
cell bound of CMP 99 (3.42) (`‖(D G′ f)(x, μ)‖ ≤ B₁ ℓ(x) e^{-δ' ρ_c(x)} m₀` for `f` on the cell of
a corner `c` with `‖f‖ ≤ m₀`), a matrix `R` on the site fields of the whole torus with
`‖((1 - R) s)(y)‖ ≤ C_P A ℓ(y)^p e^{-λ D(y, c₀)}` for the source `s`, and `0 ≤ λ ≤ λ₀` with the
rate condition at `λ₀`: a source with `‖s(y)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}` gives
`‖(D G′ R s)(x, μ)‖ ≤ B₁ L^{|p|} e^{(2λ₀ + b) d} S(d, L, b) (1 + C_P) A ℓ(x)^{p+1} e^{-λ D(x, c₀)}`
(CMP 96 (1984), Lemma 2.1, through `norm_apply_le_of_forall_cell_zpow` at the position of the
link). VALUE norms of the source only. -/
theorem norm_euclideanField_torusDiffMatrix_mulVec_projection_le_of_cells [DecidableEq κ]
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) {B₁ δ' : ℝ} (hB₁ : 0 ≤ B₁)
    (hD : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ (x : ι → ZMod n) (μ : ι),
      ‖euclideanField (torusDiffMatrix U *ᵥ (G' *ᵥ f)) (x, μ)‖ ≤ B₁ * layerScale L k Ω x *
        Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
          m₀)
    (R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (p : ℤ) {lam lam₀ b CP : ℝ} (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hb : 0 < b)
    (hCP : 0 ≤ CP) (hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - b) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1))
    (c₀ : ι → ZMod n) (s : (ι → ZMod n) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hs : ∀ y, ‖euclideanField s y‖ ≤
      A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (hP : ∀ y, ‖euclideanField (fun q : (ι → ZMod n) × κ ↦
      ((1 - R) *ᵥ fun z ↦ s z.1) ⟨q, mem_univ _⟩) y‖ ≤
        CP * A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (x : ι → ZMod n) (μ : ι) :
    ‖euclideanField (torusDiffMatrix U *ᵥ (G' *ᵥ fun q : (ι → ZMod n) × κ ↦
      (R *ᵥ fun z ↦ s z.1) ⟨q, mem_univ _⟩)) (x, μ)‖ ≤
      B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b * (1 + CP) * A *
        layerScale L k Ω x ^ (p + 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  have hRs : ∀ y, ‖euclideanField (fun q : (ι → ZMod n) × κ ↦
      (R *ᵥ fun z ↦ s z.1) ⟨q, mem_univ _⟩) y‖ ≤ (1 + CP) * A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := by
    intro y
    have he : euclideanField (fun q : (ι → ZMod n) × κ ↦
        (R *ᵥ fun z ↦ s z.1) ⟨q, mem_univ _⟩) y =
        euclideanField s y - euclideanField (fun q : (ι → ZMod n) × κ ↦
          ((1 - R) *ᵥ fun z ↦ s z.1) ⟨q, mem_univ _⟩) y := by
      ext i
      simp [euclideanField, sub_mulVec, one_mulVec]
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add (hs y) (hP y)).trans_eq (by ring))
  have hrate' : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam - b) * (ϱ - 1) :=
    hrate.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hA' : 0 ≤ (1 + CP) * A := mul_nonneg (by linarith) hA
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
  have h := norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ
    (euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ
      G'.mulVecLin) Prod.fst hB₁ hTd p hlam hb hrate' hsum c₀ _ hA' hRs (x, μ)
  have hv : ‖euclideanField (torusDiffMatrix U *ᵥ (G' *ᵥ fun q : (ι → ZMod n) × κ ↦
      (R *ᵥ fun z ↦ s z.1) ⟨q, mem_univ _⟩)) (x, μ)‖ ≤
      B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b * ((1 + CP) * A) * layerScale L k Ω x ^ (p + 1) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply] using h
  have hS := layerSumConst_nonneg (Fintype.card ι) L b
  have hx := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  calc _ ≤ B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b * ((1 + CP) * A) * layerScale L k Ω x ^ (p + 1) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := hv
    _ ≤ B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b * ((1 + CP) * A) * layerScale L k Ω x ^ (p + 1) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
        gcongr
    _ = _ := by ring

end Gradient

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

section GradientFrame

/-- **`D G′ R : Y_p → X_{p+1}` at every uniformly averaging frame family** (the covariant
differences of the multiscale Green function of the frame kernel on the range of the Landau
projection, T. Bałaban, CMP 99 (1985), 389, (3.25), (3.42); here on the whole torus, the print's
operators being on a domain with Dirichlet conditions, p. 417). If `Φ` is uniformly averaging for
`(φ, ρ)` at `(M₀, a, γ, ε₁, ϱ, C₀)` with `γ, ε₁ > 0`, `C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ C_ρ ‖u - 1‖`, then
for `L ≥ 2`, `a > 0` and every integer `p` there are `C ≥ 0`, `λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀`
such that on every torus with `M₀ ≤ L N`, `ν₀ ≤ N`, for every geometry separated by `ϱ₀`, contour
choice and field whose plaquettes are within `ε ℓ(p)^{-2}` of `1` (read through `φ`), `ε ≤ ε₂`:
for every rate `0 ≤ λ ≤ λ₀`, corner `c₀` and source `s` with `‖s(y)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}`,
`‖(D G′ R s)(x, μ)‖ ≤ C A ℓ(x)^{p+1} e^{-λ D(x, c₀)}`, `G′` the inverse of the multiscale operator
of the represented field `ρ ∘ φ ∘ U` and the kernel of `Φ`, `R` its Landau projection. VALUE norms
of the source only. Proof: the cell bound of `D G′`
(`Multiscale.exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette`), the class bound of
`1 - R` (`IsUniformAveragingFrame.exists_norm_one_sub_multiscaleLandauProjection_zpow_le`) and
`Multiscale.norm_euclideanField_torusDiffMatrix_mulVec_projection_le_of_cells`. -/
theorem IsUniformAveragingFrame.exists_norm_torusDiff_inv_landau_zpow_le [NeZero L]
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
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
        ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
          fun q : (ι → ZMod (towerSize L N K)) × κ ↦
            (multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                fun y ↦ s y.1) ⟨q, mem_univ _⟩)) (x, μ)‖ ≤
        C * A * layerScale L k Ω x ^ (p + 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  classical
  obtain ⟨C₇, lam₇, ϱ₇, ε₇, ν₇, hC₇, hlam₇, hε₇, H7⟩ :=
    hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha p
  obtain ⟨B₁, δ', ϱ₁, δ₀, ε₁', ν₁, hB₁, hδ', hδ₀, hε₁', hS1⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ ϱ₀ : ℝ, ϱ₀ = max (max ϱ₇ ϱ₁)
      (max ϱ (2 + (2 * p.natAbs + 16 * Fintype.card ι) * Real.log L / δ')) := ⟨_, rfl⟩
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
  have hϱr : 2 + (2 * p.natAbs + 16 * Fintype.card ι) * Real.log L / δ' ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hX0 : 0 ≤ (2 * p.natAbs + 16 * Fintype.card ι) * Real.log L / δ' := by positivity
  have hϱ₀1 : 1 < ϱ₀ := by linarith
  have hX : (2 * p.natAbs + 16 * Fintype.card ι) * Real.log L ≤ (ϱ₀ - 1) * δ' :=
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
  have hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - δ' / 4) * (ϱ₀ - 1) := by
    nlinarith only [hX, hm, hdl]
  have hsum : 2 * Fintype.card ι * Real.log L ≤ δ' / 4 / 2 * (ϱ₀ - 1) := by
    nlinarith only [hX, hpl]
  have hS := layerSumConst_nonneg (Fintype.card ι) L (δ' / 4)
  refine ⟨B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L (δ' / 4) * (1 + C₇), lam₀, ϱ₀,
      min (min ε₁ ε₇) (min (ε₁' / (Cρ + 1)) (δ₀ / (C₀ + 1))), max ν₇ ν₁, by positivity,
      hlam₀0, by positivity, fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε hU
        lam hlam hlamle c₀ s A hs x μ ↦ ?_⟩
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
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) pl : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          Cρ * ε / layerScale L k Ω pl.site ^ 2 := by
    intro pl
    have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) pl =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U pl)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
    rw [he]
    calc _ ≤ Cρ * ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ :=
          hρ _
      _ ≤ Cρ * (ε / layerScale L k Ω pl.site ^ 2) := mul_le_mul_of_nonneg_left (hU pl) hCρ
      _ = Cρ * ε / layerScale L k Ω pl.site ^ 2 := by ring
  have hG := hS1 (towerSize L N K) k Ω hgeom hνk (hsep' hϱ₁ϱ₀) o ho ho'
    (fun l ↦ ρ (φ (U l))) (fun c z ↦ Φ N K F U (layer k Ω c) z) (C₀ * ε) hMk (by positivity)
    hεd hQ (Cρ * ε) (by positivity) hεc hUρ
  have hP := fun y ↦ (H7 N K k Ω hgeom hkK hM₀ ((le_max_left ν₇ ν₁).trans hν) (hsep' hϱ₇ϱ₀) o
    ho ho' F hF U ε hε hεb hU lam hlam (hlamle.trans hlam₀₇) c₀ s A hs y).1
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hs x)
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos (layerScale_pos hL0 x) p)
      (Real.exp_pos _))
  have hW := Multiscale.norm_euclideanField_torusDiffMatrix_mulVec_projection_le_of_cells hgeom
    hϱ₀1 hsep (fun l ↦ ρ (φ (U l))) ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹) hB₁
    (fun c hc f m₀ h1 h2 x μ ↦ (hG c hc f m₀ h1 h2 x).2 μ)
    (multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)
    p hlam hlamle (by positivity) hC₇ hrate hsum c₀ s hA hs hP x μ
  refine hW.trans_eq ?_
  ring

/-- **Witness of the hypotheses of
`IsUniformAveragingFrame.exists_norm_torusDiff_inv_landau_zpow_le`, jointly**: at the contour
frames of the tower for a representation with `‖ρ u - 1‖ ≤ C_ρ ‖u - 1‖`
(`exists_isUniformAveragingFrame_contourFrame`), the constant domains, the flat field (plaquettes
at `1`) and every source in `Y_p`, all the hypotheses hold together, for every depth `k`,
ordering `o` and contour family `F`; the conclusion is stated.
Exercises: (i) premise satisfiability only; the smallness of `ε` and the separation are
regime-dependent. -/
theorem exists_norm_torusDiff_inv_landau_zpow_le_contourFrame_const_univ [NeZero L]
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) {Cρ : ℝ}
    (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (p : ℤ) :
    ∃ (C lam₀ : ℝ) (ν₀ : ℕ), 0 ≤ C ∧ 0 < lam₀ ∧
      ∀ (N : ℕ) [NeZero N], ν₀ ≤ N → ∀ (k : ℕ) (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N k)) (s : (ι → ZMod (towerSize L N k)) × κ → ℂ) (A : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k (fun _ ↦ univ) y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) y c₀))) →
      ∀ (x : ι → ZMod (towerSize L N k)) (μ : ι),
      ‖euclideanField (torusDiffMatrix
          (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)) *ᵥ
        ((multiscaleOperator L k (fun _ ↦ univ)
            (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
            (cellKernelMatrix L k (fun _ ↦ univ) (fun c z ↦ contourFrame _ L N k F
              (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
              (layer k (fun _ ↦ univ) c) z ρ)) a)⁻¹ *ᵥ
          fun q : (ι → ZMod (towerSize L N k)) × κ ↦
            (multiscaleLandauProjection univ L k (fun _ ↦ univ)
              (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
              (cellKernelMatrix L k (fun _ ↦ univ) (fun c z ↦ contourFrame _ L N k F
                (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                (layer k (fun _ ↦ univ) c) z ρ)) a *ᵥ
                fun y ↦ s y.1) ⟨q, mem_univ _⟩)) (x, μ)‖ ≤
        C * A * layerScale L k (fun _ ↦ univ) x ^ (p + 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) x c₀)) := by
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ hL ha
  have hC : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C, lam₀, ϱ₀, ε₂, ν₀, hC0, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_torusDiff_inv_landau_zpow_le hγ hε₀ hC hCρ hρ hL ha p
  refine ⟨C, lam₀, ν₀, hC0, hlam₀, fun N _ hN k o ho ho' F hF lam hlam hlamle c₀ s A hs x
    μ ↦ ?_⟩
  have hL1 : 1 ≤ L := by omega
  have hLn : L ^ k ∣ towerSize L N k := ⟨N, towerSize_eq k⟩
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn ϱ₀
  exact H N k k (fun _ ↦ univ) hgeom le_rfl (Nat.zero_le _) hN hsep o ho ho' F hF 1 0 le_rfl
    hε₂.le (fun pl ↦ by simp [plaquetteHolonomy, squareHolonomy]) lam hlam hlamle c₀ s A hs x μ

end GradientFrame

section Correction

/-- **The correction `(A - G 𝒲) t` of the Green operators on the a priori solution of
`t = s + Θ t`, in weighted sup norms, at every uniformly averaging frame family of the adjoint
representation** (`A = D G′ R`, `𝒲 = H D G′ R`, `Θ = 𝒲ᴴ A - 𝒲ᴴ G 𝒲` with the objects and the
reduction on the bound of `G` of `IsUniformAveragingFrame.exists_norm_gaugeDefect_sub_zpow_le`;
T. Bałaban, CMP 99 (1985), 389, (3.116)–(3.120), (3.126), pp. 418–420; here on the whole torus).
REDUCTION on the bound of `G` (a matrix on `BondOn univ κ` sending the cell-weighted `X_{p-1}` at
every rate `r₁ ≥ r₀` to the cell-weighted `X_{p+1}` at the rate `r₀` with the norm `C_G`: the form
of the conclusions of
`IsUniformAveragingFrame.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows` for the Green
function of the `1`-forms and for its constrained form `G̃`). Under the premises of
`IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub`, for every integer `p`
there are `C₁, C₂, C₃, C₄ ≥ 0`, `λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀` such that, if
`C₁ ε_J + C₂ ε_J² e^{2 r₀ d} C_G ≤ 1/2`, `0 ≤ r₀ ≤ λ₀`, every solution of `t = s + Θ t` with
`‖s(y)‖ ≤ A ℓ(y)^p e^{-r₀ D(y, c₀)}` has `‖t(z)‖ ≤ 2 A ℓ(z)^p e^{-r₀ D(z, c₀)}`,
`‖(A t)(x, ν)‖ ≤ C₃ (2 A) ℓ(x)^{p+1} e^{-r₀ D(x, c₀)}` and
`‖(G 𝒲 t)(x, ν)‖ ≤ e^{2 r₀ d} C_G C₄ ε_J (2 A) ℓ(x)^{p+1} e^{-r₀ D(x, c₀)}`. These are the two
terms of the correction `(A - G̃ 𝒲) N` of the constrained Green operator and of the constrained
minimiser of the pulled form (`Matrix.constrainedGreen_ker_inf_ker_eq_sub_of_wardDefect`,
`Matrix.constrainedMinimizer_inv_conjTranspose_mul_mul_add_eq_of_wardDefect`) on the range of `R`.
VALUE norms only. Proof: the a priori bound
(`IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub`), the class bound of
`A` (`IsUniformAveragingFrame.exists_norm_torusDiff_inv_landau_zpow_le`), the class bound of `𝒲`
(`IsUniformAveragingFrame.exists_norm_gaugeDefect_zpow_le`) and the bound of `G` in the site
weights (`Multiscale.norm_euclideanField_bondOn_mulVec_le_of_layerCorner`). -/
theorem IsUniformAveragingFrame.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub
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
    ∃ C₁ C₂ C₃ C₄ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 < lam₀ ∧
      0 < ε₂ ∧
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
      ∀ (t s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A : ℝ),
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
      (∀ z : ι → ZMod (towerSize L N K),
        ‖euclideanField t z‖ ≤ 2 * A * layerScale L k Ω z ^ p *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀))) ∧
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField (torusDiffMatrix
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) *ᵥ
          ((multiscaleOperator L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦
              (multiscaleLandauProjection univ L k Ω
                (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                  fun y ↦ t y.1) ⟨q, mem_univ _⟩)) (x, ν)‖ ≤
          C₃ * (2 * A) * layerScale L k Ω x ^ (p + 1) *
            Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) ∧
        ‖euclideanField (fun l' ↦ (Tm *ᵥ
            fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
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
            ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
          Real.exp ((r₀ + r₀) * Fintype.card ι) * CG * (C₄ * εJ * (2 * A)) *
            layerScale L k Ω x ^ (p - 1 + 2) *
            Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  obtain ⟨C₁, C₂, lam₁, ϱ₁, ε₂₁, ν₁, hC₁, hC₂, hlam₁, hε₂₁, H1⟩ :=
    hΦ.exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub b hτ hτs hb proj hproj hγ hε₁ hC₀ hL
      ha p
  obtain ⟨C₄, lam₄, ϱ₄, ε₄, ν₄, hC₄, hlam₄, hε₄, H4⟩ :=
    hΦ.exists_norm_gaugeDefect_zpow_le b hτ hτs hb proj hproj hγ hε₁ hC₀ hL ha p
  obtain ⟨Cρ, hCρdef⟩ : ∃ Cρ : ℝ, Cρ = 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ :=
    ⟨_, rfl⟩
  have hCρ : 0 ≤ Cρ := by
    rw [hCρdef]
    positivity
  have hρ : ∀ u : unitary B, ‖(selfAdjoint.adjointColour b τ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : B) - 1‖ := fun u ↦ by
    rw [hCρdef]
    exact selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u
  obtain ⟨C₃, lam₃, ϱ₃, ε₃, ν₃, hC₃, hlam₃, hε₃, H3⟩ :=
    hΦ.exists_norm_torusDiff_inv_landau_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha p
  refine ⟨C₁, C₂, C₃, C₄, min lam₁ (min lam₃ lam₄), max ϱ₁ (max ϱ₃ ϱ₄),
    min ε₂₁ (min ε₃ ε₄), max ν₁ (max ν₃ ν₄), hC₁, hC₂, hC₃, hC₄,
    lt_min hlam₁ (lt_min hlam₃ hlam₄), lt_min hε₂₁ (lt_min hε₃ hε₄),
    fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε hU εJ hεJ hJ c₀ Tm CG r₀ hCG
      hr₀ hr₀l hT hθ t s A hts hs ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ max ϱ₁ (max ϱ₃ ϱ₄)) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have hϱ₁ : ϱ₁ ≤ max ϱ₁ (max ϱ₃ ϱ₄) := le_max_left _ _
  have hϱ₃ : ϱ₃ ≤ max ϱ₁ (max ϱ₃ ϱ₄) := (le_max_left _ _).trans (le_max_right _ _)
  have hϱ₄ : ϱ₄ ≤ max ϱ₁ (max ϱ₃ ϱ₄) := (le_max_right _ _).trans (le_max_right _ _)
  have hν₁ : ν₁ ≤ N := (le_max_left _ _).trans hν
  have hν₃ : ν₃ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hν
  have hν₄ : ν₄ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hν
  have hε₁' : ε ≤ ε₂₁ := hεε.trans (min_le_left _ _)
  have hε₃' : ε ≤ ε₃ := hεε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₄' : ε ≤ ε₄ := hεε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr₁ : r₀ ≤ lam₁ := hr₀l.trans (min_le_left _ _)
  have hr₃ : r₀ ≤ lam₃ := hr₀l.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₄ : r₀ ≤ lam₄ := hr₀l.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hL0 : 0 < L := by omega
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hs c₀)
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos (layerScale_pos hL0 c₀) p)
      (Real.exp_pos _))
  have ht := fun z ↦ H1 N K k Ω hgeom hkK hM₀ hν₁ (hsep' hϱ₁) o ho ho' F hF U ε hε hε₁' hU εJ
    hεJ hJ c₀ Tm CG r₀ hCG hr₀ hr₁ hT hθ t s A hts hs z
  refine ⟨ht, fun x ν ↦ ⟨H3 N K k Ω hgeom hkK hM₀ hν₃ (hsep' hϱ₃) o ho ho' F hF U ε hε hε₃' hU
    r₀ hr₀ hr₃ c₀ t (2 * A) ht x ν, ?_⟩⟩
  have hW : ∀ l : (ι → ZMod (towerSize L N K)) × ι,
      ‖euclideanField ((torusHessianMatrix b τ (fun l ↦ φ (U l)) *
          torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))) *ᵥ
        ((multiscaleOperator L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
          fun q : (ι → ZMod (towerSize L N K)) × κ ↦
            (multiscaleLandauProjection univ L k Ω
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                fun y ↦ t y.1) ⟨q, mem_univ _⟩)) l‖ ≤
        C₄ * εJ * (2 * A) * layerScale L k Ω l.1 ^ (p - 1) *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀)) := fun l ↦
    H4 N K k Ω hgeom hkK hM₀ hν₄ (hsep' hϱ₄) o ho ho' F hF U ε hε hε₄' hU εJ hεJ hJ r₀ hr₀ hr₄
      c₀ t (2 * A) ht l.1 l.2
  exact norm_euclideanField_bondOn_mulVec_le_of_layerCorner hgeom Tm (p - 1) hCG hr₀ c₀ hT _
    (by positivity) le_rfl hW x ν

/-- **Witness of the hypotheses of
`IsUniformAveragingFrame.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub`, jointly,
except the bound of `G`**: at the contour frames of the tower for the adjoint representation
(`exists_isUniformAveragingFrame_contourFrame`, with the linear bound
`selfAdjoint.norm_adjointColour_sub_one_le_mul_norm`), the constant domains and the flat field
(plaquettes at `1`, current `0`: every `ε_J ≥ 0` is admissible), all the hypotheses other than the
bound of `G` hold together, for every depth `k`, ordering `o` and contour family `F`; the
conclusion is stated for every `G` with that bound. The bound of `G` is the conclusion of
`IsUniformAveragingFrame.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows`, whose joint
witness is `exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows_contourFrame_const_univ`.
Exercises: (i) premise satisfiability only. At the flat field the background is critical and the
bound is not exercised; the smallness of `ε`, `ε_J`, of `θ` and the separation are
regime-dependent. -/
theorem exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub_contourFrame_const_univ
    [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z)) [Nonempty ι] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) (p : ℤ) :
    ∃ (C₁ C₂ C₃ C₄ lam₀ : ℝ) (ν₀ : ℕ), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 < lam₀ ∧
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
      let U₁ : LatticeLink (ι → ZMod (towerSize L N k)) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :=
        fun l ↦ selfAdjoint.adjointColour b τ hτ hb
          ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l)
      let Q₁ := cellKernelMatrix L k (fun _ ↦ univ) (fun c z ↦ contourFrame _ L N k F
        (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
        (layer k (fun _ ↦ univ) c) z (selfAdjoint.adjointColour b τ hτ hb))
      let G₁ := (multiscaleOperator L k (fun _ ↦ univ) U₁ Q₁ a)⁻¹
      let R₁ := multiscaleLandauProjection univ L k (fun _ ↦ univ) U₁ Q₁ a
      let K₁ := torusHessianMatrix b τ
        (fun l ↦ (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l) *
          torusDiffMatrix U₁
      ∀ (t s : (ι → ZMod (towerSize L N k)) × κ → ℂ) (A : ℝ),
      t = s + (fun w : (ι → ZMod (towerSize L N k)) × κ ↦
          (R₁ *ᵥ fun y ↦ (G₁ *ᵥ (K₁ᴴ *ᵥ (torusDiffMatrix U₁ *ᵥ (G₁ *ᵥ
            fun q : (ι → ZMod (towerSize L N k)) × κ ↦
              (R₁ *ᵥ fun y ↦ t y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (R₁ *ᵥ fun y ↦ (G₁ *ᵥ (K₁ᴴ *ᵥ fun l' ↦ (Tm *ᵥ
            fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ ↦
              (K₁ *ᵥ (G₁ *ᵥ fun q : (ι → ZMod (towerSize L N k)) × κ ↦
                (R₁ *ᵥ fun y ↦ t y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k (fun _ ↦ univ) y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) y c₀))) →
      (∀ z : ι → ZMod (towerSize L N k),
        ‖euclideanField t z‖ ≤ 2 * A * layerScale L k (fun _ ↦ univ) z ^ p *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) z c₀))) ∧
      ∀ (x : ι → ZMod (towerSize L N k)) (ν : ι),
        ‖euclideanField (torusDiffMatrix U₁ *ᵥ (G₁ *ᵥ fun q : (ι → ZMod (towerSize L N k)) × κ ↦
            (R₁ *ᵥ fun y ↦ t y.1) ⟨q, mem_univ _⟩)) (x, ν)‖ ≤
          C₃ * (2 * A) * layerScale L k (fun _ ↦ univ) x ^ (p + 1) *
            Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) x c₀)) ∧
        ‖euclideanField (fun l' ↦ (Tm *ᵥ
            fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ ↦
              (K₁ *ᵥ (G₁ *ᵥ fun q : (ι → ZMod (towerSize L N k)) × κ ↦
                (R₁ *ᵥ fun y ↦ t y.1) ⟨q, mem_univ _⟩)) j.1)
            ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
          Real.exp ((r₀ + r₀) * Fintype.card ι) * CG * (C₄ * εJ * (2 * A)) *
            layerScale L k (fun _ ↦ univ) x ^ (p - 1 + 2) *
            Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ) x c₀)) := by
  have hCρ : (0 : ℝ) ≤ 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ := by positivity
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) (selfAdjoint.adjointColour b τ hτ hb)
      hCρ (fun u ↦ selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u) hL ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C₁, C₂, C₃, C₄, lam₀, ϱ₀, ε₂, ν₀, hC₁, hC₂, hC₃, hC₄, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub b hτ hτs hb proj hproj hγ hε₀ hC
      hL ha p
  refine ⟨C₁, C₂, C₃, C₄, lam₀, ν₀, hC₁, hC₂, hC₃, hC₄, hlam₀, fun N _ hN k o ho ho' F hF εJ hεJ
    c₀ Tm CG r₀ hCG hr₀ hr₀l hT hθ ↦ ?_⟩
  intro U₁ Q₁ G₁ R₁ K₁ t s A hts hs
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
    hr₀l hT hθ t s A hts hs

end Correction

end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_torusDiffMatrix_mulVec_projection_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_torusDiffMatrix_mulVec_projection_le_of_cells

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_torusDiff_inv_landau_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_torusDiff_inv_landau_zpow_le

/-- info:
'LatticeGauge.exists_norm_torusDiff_inv_landau_zpow_le_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_torusDiff_inv_landau_zpow_le_contourFrame_const_univ

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub

/-- info:
'LatticeGauge.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub_contourFrame_const_univ
