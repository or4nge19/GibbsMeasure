/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletGaugeDefectSupWitness
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletGaugeDefectContraction

/-!
# Curved witnesses of the contraction with Dirichlet conditions on a domain

The hypotheses of the class bounds of the first term `𝒲_Sᴴ A_S` and of the contraction
`Θ_S = 𝒲_Sᴴ A_S - 𝒲_Sᴴ G 𝒲_S` with Dirichlet conditions hold together on a domain `S ≠ univ` at
the datum of `exists_curved_domain_datum`: `2 × 2` matrices with the adjoint representation, the
contour frames, the depth-one geometry whose `Ω₁` is the block of side `L` of the origin, a centred
box `S` far from `Ω₁`, a curved background with a nonzero current, `Ξ = 1` and, for `Θ_S`, `G = 1`
(and, for the a priori bound of `t = s + Θ_S t`, `Ξ = η · 1` with a small `η` and a small current).

## Main statements

* `norm_euclideanField_extend_one_mulVec_le_of_layerCorner`: `G = 1` has the cell-weighted bound.
* `norm_extend_gaugeDefect_on_conjTranspose_diff_le_domain_current_witness`: the joint witness
  of `𝒲_Sᴴ A_S`.
* `norm_extend_gaugeDefect_on_sub_zpow_le_domain_current_witness`: that of `Θ_S`.
* `norm_le_two_mul_of_eq_add_gaugeDefect_on_sub_domain_current_witness`: that of the a priori
  bound for `t = s + Θ_S t`, at `Ξ = η · 1` and a small current.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

section Identity

variable {n : ℕ} [NeZero n]

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The identity on the `1`-forms of `S` in the cell-weighted form**: it sends the cell-weighted
`X_p` at a rate `r₁ ≥ r₀` to the cell-weighted `X_{p+2}` at the rate `r₀` with the norm `1`
(`ℓ ≥ 1`, `D ≥ 0`). -/
theorem norm_euclideanField_extend_one_mulVec_le_of_layerCorner {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hL : 1 ≤ L) (S : Finset (ι → ZMod n)) (p : ℤ) {r₀ : ℝ}
    (c : ι → ZMod n) (f : BondOn S κ → ℂ) (B r₁ : ℝ) (hr : r₀ ≤ r₁)
    (hf : ∀ (z : ι → ZMod n) (ν : ι), ‖euclideanField
      (Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) f 0) (z, ν)‖ ≤
        B * layerScale L k Ω z ^ p *
          Real.exp (-(r₁ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField (Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        ((1 : Matrix (BondOn S κ) (BondOn S κ) ℂ) *ᵥ f) 0) (x, ν)‖ ≤
      1 * B * layerScale L k Ω x ^ (p + 2) *
        Real.exp (-(r₀ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  rw [one_mulVec]
  have h := hf x ν
  have hℓ := one_le_layerScale (k := k) (Ω := Ω) hL x
  have hℓp : 0 < layerScale L k Ω x ^ p := zpow_pos (by linarith) p
  have hB : 0 ≤ B := by
    have h1 := (norm_nonneg _).trans h
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos hℓp (Real.exp_pos _))
  have hD := layerDist_nonneg (G := 𝕋) (k := k) (Ω := Ω) (Nat.cast_nonneg L)
    (layerCorner L k Ω x) c
  have hz : layerScale L k Ω x ^ p ≤ layerScale L k Ω x ^ (p + 2) :=
    zpow_le_zpow_right₀ hℓ (by omega)
  have he : Real.exp (-(r₁ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) ≤
      Real.exp (-(r₀ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hr hD))
  calc _ ≤ B * layerScale L k Ω x ^ p *
        Real.exp (-(r₁ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := h
    _ ≤ B * layerScale L k Ω x ^ (p + 2) *
        Real.exp (-(r₀ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by gcongr
    _ = _ := by ring

end Identity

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

/-- **The joint witness of the first term `𝒲_Sᴴ A_S` of the contraction with Dirichlet conditions
on a domain `S ≠ univ` at a current-carrying curved background**: the hypotheses of
`IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_conjTranspose_diff_zpow_le` (radius
`r = 1`) hold together at the datum of `exists_curved_domain_datum` with the Hermitian `Ξ = 1`,
`e = L²`, and its conclusion is stated for every ordering, contour choice, rate and source.

Exercises: (i) premise satisfiability, jointly; (iii) `S ≠ univ` with `Ω₁` nonempty and inside `S`,
the curvature at every plaquette of the `(μ₀, ν₀)` planes, `ε > 0`, `ε_J > 0`, the current nonzero
at every link along `μ₀`, `Ξ` Hermitian with `Ξ ≠ 0` and `e > 0` are stated in the same example.
Not (ii). NOT shown: a nonzero left-hand side or a lower bound; a `Ξ` other than the identity. -/
theorem norm_extend_gaugeDefect_on_conjTranspose_diff_le_domain_current_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) :
    ∃ (C CΞ lam₀ ϱ₀ : ℝ) (N : ℕ) (S : Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)) := fun j ↦
        if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ
      0 ≤ C ∧ 0 ≤ CΞ ∧ 0 < lam₀ ∧ 0 < ε ∧ 0 < εJ ∧ IsMultiscaleGeometry L 1 Ω ∧
      (Ω 1).Nonempty ∧ Ω 1 ⊆ S ∧ S ≠ univ ∧
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist x y) ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω pl.site ^ 2) ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (∀ x, current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
        ⟨x, μ₀⟩ ≠ 0) ∧
      (1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ).IsHermitian ∧
      (1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ) ≠ 0 ∧
      (∀ (v : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ → ℂ)
          (x : (ι → ZMod (towerSize L (N + 1) 1)) × ι),
        ‖euclideanField ((1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ) *ᵥ v) x‖ ≤
          (L : ℝ) ^ 2 / layerScale L 1 Ω x.1 ^ 2 *
            ⨆ y : {y : (ι → ZMod (towerSize L (N + 1) 1)) × ι // ((SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist
                y.1 x.1 : ℝ) ≤ 1 * layerScale L 1 Ω x.1}, ‖euclideanField v y.1‖) ∧
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L (N + 1) 1))
        (s : (ι → ZMod (towerSize L (N + 1) 1)) × κ → ℂ) (A : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L 1 Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) →
      ∀ z : ι → ZMod (towerSize L (N + 1) 1),
      ‖euclideanField (Function.extend
        (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _)
        (multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
            (layer 1 Ω c) z 𝒜)) a *ᵥ
          ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
                (layer 1 Ω c) z 𝒜)) a)⁻¹ *ᵥ
            (((torusHessianMatrix b τᵣ W - 1).submatrix
                (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
              (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                (Subtype.val : BondOn S κ → _)
                (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
              ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                (Subtype.val : BondOn S κ → _)
                (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _) *ᵥ
                ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
                    (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
                      (layer 1 Ω c) z 𝒜)) a)⁻¹ *ᵥ
                  (multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
                    (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
                      (layer 1 Ω c) z 𝒜)) a *ᵥ
                    fun y : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} ↦
                      s y.1)))))) 0) z‖ ≤
        (C * εJ + CΞ * (L : ℝ) ^ 2) * A * layerScale L 1 Ω z ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω z c₀)) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL0 : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hτs : ∀ x : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)
      (star x)).re = ((PositiveContinuousLinearMap.ofClass τ :
        Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  have hCρ : (0 : ℝ) ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖ := by positivity
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCρ
    (fun u ↦ selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb u) hL ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖) * gaugeAverageConst (Fintype.card ι) *
        (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C, CΞ, lam₀, ϱ₀, ε₂, ν₁, hC0, hCΞ, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_extend_gaugeDefect_on_conjTranspose_diff_zpow_le b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₀ hC hL ha zero_le_one p
  obtain ⟨N, S, W, ε, εJ, hνN, hε, hεε, hεJ, hgeom, hne, hΩS, hSne, hsepS, hU, hcurv, hJ, hcur⟩ :=
    exists_curved_domain_datum b τ hb (L := L) hμν proj hproj ϱ₀ hε₂ ν₁
  have hℓ : ∀ (Ω' : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (x : ι → ZMod (towerSize L (N + 1) 1)), layerScale L 1 Ω' x ^ 2 ≤ (L : ℝ) ^ 2 :=
    fun Ω' x ↦ pow_le_pow_left₀ (layerScale_pos hL0 x).le
      ((pow_le_pow_right₀ hL1R (layer_le 1 Ω' x)).trans_eq (pow_one _)) 2
  exact ⟨C, CΞ, lam₀, ϱ₀, N, S, W, ε, εJ, hC0, hCΞ, hlam₀, hε, hεJ, hgeom, hne, hΩS, hSne,
    hsepS, hU, hcurv, hJ, hcur, isHermitian_one, one_ne_zero,
    norm_euclideanField_one_mulVec_le_iSup hL0 zero_le_one (hℓ _),
    fun o ho ho' F hF lam hlam hlamle c₀ s A hs z ↦ H (N + 1) 1 1 _ hgeom le_rfl
      (Nat.zero_le _) hνN (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) S hsepS o ho ho'
      F hF W ε hε.le hεε hU εJ hεJ.le hJ 1 ((L : ℝ) ^ 2) isHermitian_one (pow_pos hLpos 2).le
      (norm_euclideanField_one_mulVec_le_iSup hL0 zero_le_one (hℓ _)) lam hlam hlamle c₀ s A
      hs z⟩

/-- **The joint witness of the contraction `Θ_S = 𝒲_Sᴴ A_S - 𝒲_Sᴴ G 𝒲_S` with Dirichlet conditions
on a domain `S ≠ univ` at a current-carrying curved background, with `G = 1`**: the hypotheses of
`IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_sub_zpow_le` (radius `r = 1`) hold
together at the datum of `exists_curved_domain_datum` with the Hermitian `Ξ = 1`, `e = L²` and the
identity `G = 1` on the `1`-forms of `S`, which has the cell-weighted bound with `C_G = 1` at every
rate (`norm_euclideanField_extend_one_mulVec_le_of_layerCorner`); its conclusion is stated for every
ordering, contour choice, rate and source.

Exercises: (i) premise satisfiability, jointly, including the named bound of `G`; (iii) `S ≠ univ`
with `Ω₁` nonempty and inside `S`, the curvature at every plaquette of the `(μ₀, ν₀)` planes,
`ε > 0`, `ε_J > 0`, the current nonzero at every link along `μ₀`, `Ξ ≠ 0`, `e > 0` and `G ≠ 0` are
stated in the same example. Not (ii). NOT shown: a nonzero left-hand side or a lower bound; a `G`
with the decay of a Green function. -/
theorem norm_extend_gaugeDefect_on_sub_zpow_le_domain_current_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) :
    ∃ (C₁ C₁Ξ C₂ C₂Ξ lam₀ ϱ₀ : ℝ) (N : ℕ) (S : Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)) := fun j ↦
        if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ
      0 ≤ C₁ ∧ 0 ≤ C₁Ξ ∧ 0 ≤ C₂ ∧ 0 ≤ C₂Ξ ∧ 0 < lam₀ ∧ 0 < ε ∧ 0 < εJ ∧ IsMultiscaleGeometry L 1 Ω ∧
      (Ω 1).Nonempty ∧ Ω 1 ⊆ S ∧ S ≠ univ ∧
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist x y) ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω pl.site ^ 2) ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (∀ x, current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
        ⟨x, μ₀⟩ ≠ 0) ∧
      (1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ).IsHermitian ∧
      (1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ) ≠ 0 ∧
      (∀ (v : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ → ℂ)
          (x : (ι → ZMod (towerSize L (N + 1) 1)) × ι),
        ‖euclideanField ((1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ) *ᵥ v) x‖ ≤
          (L : ℝ) ^ 2 / layerScale L 1 Ω x.1 ^ 2 *
            ⨆ y : {y : (ι → ZMod (towerSize L (N + 1) 1)) × ι // ((SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist
                y.1 x.1 : ℝ) ≤ 1 * layerScale L 1 Ω x.1}, ‖euclideanField v y.1‖) ∧
      (1 : Matrix (BondOn S κ) (BondOn S κ) ℂ) ≠ 0 ∧
      (∀ r₀ : ℝ, 0 ≤ r₀ → ∀ (c₀ : ι → ZMod (towerSize L (N + 1) 1)) (f : BondOn S κ → ℂ)
        (B r₁ : ℝ), r₀ ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L (N + 1) 1)) (ν : ι), ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) f 0) (z, ν)‖ ≤
            B * layerScale L 1 Ω z ^ (p - 1) *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
                (layerCorner L 1 Ω z) c₀))) →
        ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν : ι), ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          ((1 : Matrix (BondOn S κ) (BondOn S κ) ℂ) *ᵥ f) 0) (x, ν)‖ ≤
            1 * B * layerScale L 1 Ω x ^ (p - 1 + 2) *
              Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
                (layerCorner L 1 Ω x) c₀))) ∧
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ r₀ : ℝ, 0 ≤ r₀ → r₀ ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L (N + 1) 1))
        (s : (ι → ZMod (towerSize L (N + 1) 1)) × κ → ℂ) (A : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L 1 Ω y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) →
      ∀ z : ι → ZMod (towerSize L (N + 1) 1),
      ‖euclideanField (Function.extend
        (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _)
        (multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
              (layer 1 Ω c) z 𝒜)) a *ᵥ
            ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
                  (layer 1 Ω c) z 𝒜)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τᵣ W - 1).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _) *ᵥ
                  ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
                        (layer 1 Ω c) z 𝒜)) a)⁻¹ *ᵥ
                    (multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
                        (layer 1 Ω c) z 𝒜)) a *ᵥ
                      fun y : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} ↦
                        s y.1))))) -
          multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
              (layer 1 Ω c) z 𝒜)) a *ᵥ
            ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
                  (layer 1 Ω c) z 𝒜)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τᵣ W - 1).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                ((1 : Matrix (BondOn S κ) (BondOn S κ) ℂ) *ᵥ
                  (((torusHessianMatrix b τᵣ W - 1).submatrix
                      (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                    (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                      (Subtype.val : BondOn S κ → _)
                      (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} →
                        _)) *ᵥ
                    ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
                        (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
                          (layer 1 Ω c) z 𝒜)) a)⁻¹ *ᵥ
                      (multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
                        (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
                          (layer 1 Ω c) z 𝒜)) a *ᵥ
                        fun y : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} ↦
                          s y.1)))))))
          0) z‖ ≤
        (C₁ * εJ + C₁Ξ * (L : ℝ) ^ 2) *
          (1 + (C₂ * εJ + C₂Ξ * (L : ℝ) ^ 2) * (Real.exp ((r₀ + r₀) * Fintype.card ι) * 1)) * A *
          layerScale L 1 Ω z ^ p *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω z c₀)) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL0 : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hτs : ∀ x : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)
      (star x)).re = ((PositiveContinuousLinearMap.ofClass τ :
        Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  have hCρ : (0 : ℝ) ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖ := by positivity
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCρ
    (fun u ↦ selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb u) hL ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖) * gaugeAverageConst (Fintype.card ι) *
        (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C₁, C₁Ξ, C₂, C₂Ξ, lam₀, ϱ₀, ε₂, ν₁, hC₁, hC₁Ξ, hC₂, hC₂Ξ, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_extend_gaugeDefect_on_sub_zpow_le b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₀ hC hL ha zero_le_one p
  obtain ⟨N, S, W, ε, εJ, hνN, hε, hεε, hεJ, hgeom, hne, hΩS, hSne, hsepS, hU, hcurv, hJ, hcur⟩ :=
    exists_curved_domain_datum b τ hb (L := L) hμν proj hproj ϱ₀ hε₂ ν₁
  have hℓ : ∀ (Ω' : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (x : ι → ZMod (towerSize L (N + 1) 1)), layerScale L 1 Ω' x ^ 2 ≤ (L : ℝ) ^ 2 :=
    fun Ω' x ↦ pow_le_pow_left₀ (layerScale_pos hL0 x).le
      ((pow_le_pow_right₀ hL1R (layer_le 1 Ω' x)).trans_eq (pow_one _)) 2
  have hL1 : 1 ≤ L := by omega
  have hBS : Nonempty (BondOn S κ) := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨i⟩ := (inferInstance : Nonempty κ)
    exact ⟨⟨((y, μ₀), i), Or.inl (hΩS hy)⟩⟩
  exact ⟨C₁, C₁Ξ, C₂, C₂Ξ, lam₀, ϱ₀, N, S, W, ε, εJ, hC₁, hC₁Ξ, hC₂, hC₂Ξ, hlam₀, hε, hεJ, hgeom,
    hne, hΩS, hSne, hsepS, hU, hcurv, hJ, hcur, isHermitian_one, one_ne_zero,
    norm_euclideanField_one_mulVec_le_iSup hL0 zero_le_one (hℓ _), one_ne_zero,
    fun r₀ _ c₀ f B r₁ hr hf x ν ↦ norm_euclideanField_extend_one_mulVec_le_of_layerCorner hL1 S
      (p - 1) c₀ f B r₁ hr hf x ν,
    fun o ho ho' F hF r₀ hr₀ hr₀l c₀ s A hs z ↦ H (N + 1) 1 1 _ hgeom le_rfl
      (Nat.zero_le _) hνN (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) S hsepS o ho ho'
      F hF W ε hε.le hεε hU εJ hεJ.le hJ 1 ((L : ℝ) ^ 2) isHermitian_one (pow_pos hLpos 2).le
      (norm_euclideanField_one_mulVec_le_iSup hL0 zero_le_one (hℓ _)) c₀ 1 1 r₀ zero_le_one hr₀
      hr₀l (fun f B r₁ hr hf x ν ↦ norm_euclideanField_extend_one_mulVec_le_of_layerCorner hL1 S
        (p - 1) c₀ f B r₁ hr hf x ν) s A hs z⟩

/-- **The joint witness of the a priori bound for `t = s + Θ_S t` with Dirichlet conditions on a
domain `S ≠ univ` at a current-carrying curved background, with `G = 1` and `Ξ = η`**: the
hypotheses of `IsUniformAveragingFrame.exists_norm_le_two_mul_of_eq_add_extend_gaugeDefect_on_sub`
(radius `r = 1`) hold together at the datum of `exists_curved_domain_datum_current_le` with the
Hermitian `Ξ = η · 1`, `η > 0`, `e = η L²`, the identity `G = 1` on the `1`-forms of `S` and the
current small enough for `θ ≤ 1/2` at every rate `0 ≤ r₀ ≤ λ₀`; its conclusion is stated for every
ordering, contour choice, rate, source and solution.

Exercises: (i) premise satisfiability, jointly, including the named bound of `G` and `θ ≤ 1/2`
(regime-dependent: met by the smallness of `ε_J` and `η`); (iii) `S ≠ univ` with `Ω₁` nonempty and
inside `S`, the curvature at every plaquette of the `(μ₀, ν₀)` planes, `ε > 0`, `ε_J > 0`, the
current nonzero at every link along `μ₀`, `Ξ ≠ 0`, `e > 0` and `G ≠ 0` are stated in the same
example. Not (ii). NOT shown: a solution `t ≠ 0`; the existence of `(1 - Θ_S)⁻¹`. -/
theorem norm_le_two_mul_of_eq_add_gaugeDefect_on_sub_domain_current_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) :
    ∃ (C₁ C₁Ξ C₂ C₂Ξ lam₀ ϱ₀ η : ℝ) (N : ℕ) (S : Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)) := fun j ↦
        if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ
      0 ≤ C₁ ∧ 0 ≤ C₁Ξ ∧ 0 ≤ C₂ ∧ 0 ≤ C₂Ξ ∧ 0 < lam₀ ∧ 0 < η ∧ 0 < ε ∧ 0 < εJ ∧
      IsMultiscaleGeometry L 1 Ω ∧
      (Ω 1).Nonempty ∧ Ω 1 ⊆ S ∧ S ≠ univ ∧
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist x y) ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω pl.site ^ 2) ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (∀ x, current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
        ⟨x, μ₀⟩ ≠ 0) ∧
      ((η : ℂ) • (1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ)).IsHermitian ∧
      (η : ℂ) • (1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ) ≠ 0 ∧
      (∀ (v : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ → ℂ)
          (x : (ι → ZMod (towerSize L (N + 1) 1)) × ι),
        ‖euclideanField (((η : ℂ) • (1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ)) *ᵥ v) x‖ ≤
          η * (L : ℝ) ^ 2 / layerScale L 1 Ω x.1 ^ 2 *
            ⨆ y : {y : (ι → ZMod (towerSize L (N + 1) 1)) × ι // ((SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist
                y.1 x.1 : ℝ) ≤ 1 * layerScale L 1 Ω x.1}, ‖euclideanField v y.1‖) ∧
      (1 : Matrix (BondOn S κ) (BondOn S κ) ℂ) ≠ 0 ∧
      (∀ r₀ : ℝ, 0 ≤ r₀ → ∀ (c₀ : ι → ZMod (towerSize L (N + 1) 1)) (f : BondOn S κ → ℂ)
        (B r₁ : ℝ), r₀ ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L (N + 1) 1)) (ν : ι), ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) f 0) (z, ν)‖ ≤
            B * layerScale L 1 Ω z ^ (p - 1) *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
                (layerCorner L 1 Ω z) c₀))) →
        ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν : ι), ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          ((1 : Matrix (BondOn S κ) (BondOn S κ) ℂ) *ᵥ f) 0) (x, ν)‖ ≤
            1 * B * layerScale L 1 Ω x ^ (p - 1 + 2) *
              Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
                (layerCorner L 1 Ω x) c₀))) ∧
      (∀ r₀ : ℝ, 0 ≤ r₀ → r₀ ≤ lam₀ →
        (C₁ * εJ + C₁Ξ * (η * (L : ℝ) ^ 2)) * (1 + (C₂ * εJ + C₂Ξ * (η * (L : ℝ) ^ 2)) *
          (Real.exp ((r₀ + r₀) * Fintype.card ι) * 1)) ≤ 1 / 2) ∧
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ r₀ : ℝ, 0 ≤ r₀ → r₀ ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L (N + 1) 1))
        (t s : (ι → ZMod (towerSize L (N + 1) 1)) × κ → ℂ) (A : ℝ),
      t = s + Function.extend
        (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _)
        (multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
              (layer 1 Ω c) z 𝒜)) a *ᵥ
            ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
                  (layer 1 Ω c) z 𝒜)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τᵣ W - (η : ℂ) • 1).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _) *ᵥ
                  ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
                        (layer 1 Ω c) z 𝒜)) a)⁻¹ *ᵥ
                    (multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
                        (layer 1 Ω c) z 𝒜)) a *ᵥ
                      fun y : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} ↦
                        t y.1))))) -
          multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
              (layer 1 Ω c) z 𝒜)) a *ᵥ
            ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
                  (layer 1 Ω c) z 𝒜)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τᵣ W - (η : ℂ) • 1).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                ((1 : Matrix (BondOn S κ) (BondOn S κ) ℂ) *ᵥ
                  (((torusHessianMatrix b τᵣ W - (η : ℂ) • 1).submatrix
                      (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                    (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                      (Subtype.val : BondOn S κ → _)
                      (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} →
                        _)) *ᵥ
                    ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
                        (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
                          (layer 1 Ω c) z 𝒜)) a)⁻¹ *ᵥ
                      (multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
                        (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
                          (layer 1 Ω c) z 𝒜)) a *ᵥ
                        fun y : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} ↦
                          t y.1)))))))
          0 →
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L 1 Ω y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) →
      ∀ z : ι → ZMod (towerSize L (N + 1) 1),
      ‖euclideanField t z‖ ≤ 2 * A * layerScale L 1 Ω z ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω z c₀)) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL0 : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hτs : ∀ x : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)
      (star x)).re = ((PositiveContinuousLinearMap.ofClass τ :
        Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  have hCρ : (0 : ℝ) ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖ := by positivity
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCρ
    (fun u ↦ selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb u) hL ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖) * gaugeAverageConst (Fintype.card ι) *
        (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C₁, C₁Ξ, C₂, C₂Ξ, lam₀, ϱ₀, ε₂, ν₁, hC₁, hC₁Ξ, hC₂, hC₂Ξ, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_le_two_mul_of_eq_add_extend_gaugeDefect_on_sub b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₀ hC hL ha zero_le_one p
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.exp ((lam₀ + lam₀) * Fintype.card ι) := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 1 + (C₂ + C₂Ξ) * M := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    rw [hM]
    exact Real.exp_pos _
  have hK₂1 : 1 ≤ K₂ := by
    have h := mul_nonneg (add_nonneg hC₂ hC₂Ξ) hM0.le
    rw [hK₂]
    linarith
  have hK₂0 : 0 < K₂ := by linarith
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = 1 / (4 * (C₁ + C₁Ξ + 1) * K₂) := ⟨_, rfl⟩
  have ht₀0 : 0 < t₀ := by
    rw [ht₀]
    have : 0 < C₁ + C₁Ξ + 1 := by linarith
    positivity
  have ht₀1 : t₀ ≤ 1 := by
    have h4 : 1 ≤ 4 * (C₁ + C₁Ξ + 1) * K₂ :=
      one_le_mul_of_one_le_of_one_le (by linarith) hK₂1
    rw [ht₀, div_le_one (by linarith)]
    exact h4
  obtain ⟨N, S, W, ε, εJ, hνN, hε, hεε, hεJ, hgeom, hne, hΩS, hSne, hsepS, hU, hcurv, hJ, hcur,
      hεJt⟩ :=
    exists_curved_domain_datum_current_le b τ hb (L := L) hμν proj hproj ϱ₀
      (lt_min hε₂ (div_pos ht₀0 hLpos)) ν₁
  have hεε' : ε ≤ ε₂ := hεε.trans (min_le_left _ _)
  have hεJ' : εJ ≤ t₀ := hεJt.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _)
    hLpos.le).trans_eq (div_mul_cancel₀ t₀ hLpos.ne'))
  have he : t₀ / (L : ℝ) ^ 2 * (L : ℝ) ^ 2 = t₀ := div_mul_cancel₀ t₀ (pow_pos hLpos 2).ne'
  have hη : 0 < t₀ / (L : ℝ) ^ 2 := div_pos ht₀0 (pow_pos hLpos 2)
  have hθ : ∀ r₀ : ℝ, r₀ ≤ lam₀ →
      (C₁ * εJ + C₁Ξ * (t₀ / (L : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
        (1 + (C₂ * εJ + C₂Ξ * (t₀ / (L : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
          (Real.exp ((r₀ + r₀) * Fintype.card ι) * 1)) ≤ 1 / 2 := by
    intro r₀ hr₀
    rw [he, mul_one]
    have hm : Real.exp ((r₀ + r₀) * Fintype.card ι) ≤ M := by
      rw [hM]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    have hm0 := Real.exp_pos ((r₀ + r₀) * Fintype.card ι)
    have hX : C₁ * εJ + C₁Ξ * t₀ ≤ (C₁ + C₁Ξ) * t₀ :=
      (add_le_add (mul_le_mul_of_nonneg_left hεJ' hC₁) le_rfl).trans_eq (by ring)
    have hY : C₂ * εJ + C₂Ξ * t₀ ≤ C₂ + C₂Ξ :=
      (add_le_add (mul_le_mul_of_nonneg_left (hεJ'.trans ht₀1) hC₂)
        (mul_le_mul_of_nonneg_left ht₀1 hC₂Ξ)).trans_eq (by ring)
    have h1 : 1 + (C₂ * εJ + C₂Ξ * t₀) * Real.exp ((r₀ + r₀) * Fintype.card ι) ≤ K₂ := by
      rw [hK₂]
      exact add_le_add le_rfl (mul_le_mul hY hm hm0.le (add_nonneg hC₂ hC₂Ξ))
    have hX0 : 0 ≤ C₁ * εJ + C₁Ξ * t₀ :=
      add_nonneg (mul_nonneg hC₁ hεJ.le) (mul_nonneg hC₁Ξ ht₀0.le)
    have hY0 : 0 ≤ 1 + (C₂ * εJ + C₂Ξ * t₀) * Real.exp ((r₀ + r₀) * Fintype.card ι) :=
      add_nonneg zero_le_one (mul_nonneg (add_nonneg (mul_nonneg hC₂ hεJ.le)
        (mul_nonneg hC₂Ξ ht₀0.le)) hm0.le)
    refine (mul_le_mul hX h1 hY0 (mul_nonneg (add_nonneg hC₁ hC₁Ξ) ht₀0.le)).trans ?_
    rw [ht₀, mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [hK₂0, hC₁, hC₁Ξ]
  have hℓ : ∀ (Ω' : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (x : ι → ZMod (towerSize L (N + 1) 1)), layerScale L 1 Ω' x ^ 2 ≤ (L : ℝ) ^ 2 :=
    fun Ω' x ↦ pow_le_pow_left₀ (layerScale_pos hL0 x).le
      ((pow_le_pow_right₀ hL1R (layer_le 1 Ω' x)).trans_eq (pow_one _)) 2
  have hL1 : 1 ≤ L := by omega
  have hBS : Nonempty (BondOn S κ) := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨i⟩ := (inferInstance : Nonempty κ)
    exact ⟨⟨((y, μ₀), i), Or.inl (hΩS hy)⟩⟩
  have hΞh : (((t₀ / (L : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix
      (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
      (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ)).IsHermitian :=
    isHermitian_one.smul (Complex.conj_ofReal (t₀ / (L : ℝ) ^ 2))
  exact ⟨C₁, C₁Ξ, C₂, C₂Ξ, lam₀, ϱ₀, t₀ / (L : ℝ) ^ 2, N, S, W, ε, εJ, hC₁, hC₁Ξ, hC₂, hC₂Ξ,
    hlam₀, hη, hε, hεJ, hgeom, hne, hΩS, hSne, hsepS, hU, hcurv, hJ, hcur, hΞh,
    smul_ne_zero (Complex.ofReal_ne_zero.2 hη.ne') one_ne_zero,
    norm_euclideanField_smul_one_mulVec_le_iSup hL0 zero_le_one hη.le (hℓ _), one_ne_zero,
    fun r₀ _ c₀ f B r₁ hr hf x ν ↦ norm_euclideanField_extend_one_mulVec_le_of_layerCorner hL1 S
      (p - 1) c₀ f B r₁ hr hf x ν,
    fun r₀ _ hr₀l ↦ hθ r₀ hr₀l,
    fun o ho ho' F hF r₀ hr₀ hr₀l c₀ t s A hts hs z ↦ H (N + 1) 1 1 _ hgeom le_rfl
      (Nat.zero_le _) hνN (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) S hsepS o ho ho'
      F hF W ε hε.le hεε' hU εJ hεJ.le hJ _ (t₀ / (L : ℝ) ^ 2 * (L : ℝ) ^ 2) hΞh
      (mul_nonneg hη.le (pow_pos hLpos 2).le)
      (norm_euclideanField_smul_one_mulVec_le_iSup hL0 zero_le_one hη.le (hℓ _)) c₀ 1 1 r₀
      zero_le_one hr₀ hr₀l (fun f B r₁ hr hf x ν ↦
        norm_euclideanField_extend_one_mulVec_le_of_layerCorner hL1 S (p - 1) c₀ f B r₁ hr hf
          x ν) (hθ r₀ hr₀l) t s A hts hs z⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_extend_gaugeDefect_on_conjTranspose_diff_le_domain_current_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_extend_gaugeDefect_on_conjTranspose_diff_le_domain_current_witness

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_extend_one_mulVec_le_of_layerCorner'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_extend_one_mulVec_le_of_layerCorner

/-- info:
'LatticeGauge.Multiscale.norm_extend_gaugeDefect_on_sub_zpow_le_domain_current_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_extend_gaugeDefect_on_sub_zpow_le_domain_current_witness

/-- info:
'LatticeGauge.Multiscale.norm_le_two_mul_of_eq_add_gaugeDefect_on_sub_domain_current_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_le_two_mul_of_eq_add_gaugeDefect_on_sub_domain_current_witness
