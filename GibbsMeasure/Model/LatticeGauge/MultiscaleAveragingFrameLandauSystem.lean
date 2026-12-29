/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameLandauMinimizer

/-!
# The inhomogeneous Landau system in weighted sup norms, at a frame kernel

T. Bałaban, CMP 99 (1985), 75, (1.91)–(1.98), with CMP 99 (1985), 389, Section 3: on the whole
torus, for the multiscale Green function `G′`, the averaging `Q′` of an averaging frame, the Landau
projection `R` and the right inverse `H′ = G′² Q′* K⁻¹`, the system `R Δ_U λ = f`, `Q′ λ = X` with
`R f = f` has exactly one solution (`existsUnique_multiscaleLandauSystem`), and

  `sup ‖λ‖ + sup ℓ ‖D_U λ‖ ≤ C (sup ℓ² ‖f‖ + sup ℓ^{-d} ‖X‖)`,

with `C` uniform in the volume, the depth, the domains, the contour choice and the small field (sum
normalisation of the coarse data). The proof bounds the three terms of the solution formula
`λ = G′ f + H′ X + G′ R Q′* V X` (`multiscaleLandauSystem_eq_iff`): `G′` on `ℓ⁻²`-weighted fields,
`H′` (`exists_norm_multiscaleLandauMinimizer_mulVec_le`) and `R = 1 - P` on `ℓ⁻²`-weighted fields
(`exists_norm_one_sub_multiscaleLandauProjection_zpow_le`).

## Main statements

* `Multiscale.norm_multiscaleLandauSystem_le_of_bounds`: the bound of every solution from bounds of
  `G′`, `P` and `H′` at fixed data;
* `IsUniformAveragingFrame.exists_norm_inv_multiscaleOperator_mulVec_le`: `G′ : Y_{-(m+2)} → Y_{-m}`
  and `D_U G′ : Y_{-(m+2)} → X_{-(m+1)}`, uniformly, at every uniformly averaging frame family;
* `IsUniformAveragingFrame.exists_norm_multiscaleLandauSystem_le`: existence, uniqueness and the
  uniform bound of the solution;
* `exists_norm_multiscaleLandauSystem_contourFrame_le`: the contour frames of the tower.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **The solution of the inhomogeneous Landau system from three bounds** (T. Bałaban, CMP 99
(1985), 73, (1.91)–(1.98), solution formula of `multiscaleLandauSystem_eq_iff`). On the whole torus,
if `G′ : Y_{-2} → E` with constant `C_G` (`hG`), `P = 1 - R : Y_{-2} → Y_{-2}` with constant `C_P`
(`hP`) and `‖H′ X‖ ≤ C_H r`, `ℓ ‖D_U H′ X‖ ≤ C_H r` (`hH`), then every solution of
`R Δ_U λ = f`, `Q′ λ = X` with `R f = f`, `ℓ² ‖f‖ ≤ s` and `‖X(j)‖ ≤ r ℓ_j^d` has
`‖λ(x)‖ ≤ C (s + r)` and `ℓ(x) ‖(D_U λ)(x, μ)‖ ≤ C (s + r)`,
`C = C_G + C_H + C_G (1 + C_P) |κ|² a`. -/
theorem norm_multiscaleLandauSystem_le_of_bounds (hgeom : IsMultiscaleGeometry L k Ω)
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    (hB : IsUnit (multiscaleOperatorOn univ L k Ω U Q a))
    (hK : IsUnit (cornerGreenSq univ L k Ω U Q a)) {CG CP CH : ℝ} (hCG : 0 ≤ CG) (hCP : 0 ≤ CP)
    (hCH : 0 ≤ CH)
    (hG : ∀ (g : (ι → ZMod n) × κ → ℂ) (s : ℝ), 0 ≤ s →
      (∀ y, layerScale L k Ω y ^ 2 * ‖euclideanField g y‖ ≤ s) → ∀ x : ι → ZMod n,
        ‖euclideanField ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ g) x‖ ≤ CG * s ∧
        ∀ μ : ι, layerScale L k Ω x * ‖euclideanField (torusDiffMatrix U *ᵥ
          ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ g)) (x, μ)‖ ≤ CG * s)
    (hP : ∀ (g : (ι → ZMod n) × κ → ℂ) (A : ℝ),
      (∀ y, layerScale L k Ω y ^ 2 * ‖euclideanField g y‖ ≤ A) → ∀ x : ι → ZMod n,
        layerScale L k Ω x ^ 2 * ‖euclideanField (fun q : (ι → ZMod n) × κ ↦
          ((1 - multiscaleLandauProjection univ L k Ω U Q a) *ᵥ fun y ↦ g y.1)
            ⟨q, mem_univ _⟩) x‖ ≤ CP * A)
    (f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ)
    (hf : multiscaleLandauProjection univ L k Ω U Q a *ᵥ f = f) {s : ℝ} (hs : 0 ≤ s)
    (hfs : ∀ y, layerScale L k Ω y ^ 2 *
      ‖euclideanField (fun q : (ι → ZMod n) × κ ↦ f ⟨q, mem_univ _⟩) y‖ ≤ s)
    (X : CornerIndex L k Ω univ κ → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hX : ∀ j, ‖X j‖ ≤ r * layerScale L k Ω j.1.1 ^ Fintype.card ι)
    (hH : ∀ x : ι → ZMod n, ‖euclideanField (fun q : (ι → ZMod n) × κ ↦
        (multiscaleLandauMinimizer univ L k Ω U Q a *ᵥ X) ⟨q, mem_univ _⟩) x‖ ≤ CH * r ∧
      ∀ μ : ι, layerScale L k Ω x * ‖euclideanField (torusDiffMatrix U *ᵥ
        fun q : (ι → ZMod n) × κ ↦ (multiscaleLandauMinimizer univ L k Ω U Q a *ᵥ X)
          ⟨q, mem_univ _⟩) (x, μ)‖ ≤ CH * r)
    (l : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ)
    (hl₁ : multiscaleLandauProjection univ L k Ω U Q a *ᵥ (laplacianOn univ U *ᵥ l) = f)
    (hl₂ : averageOn univ L k Ω Q *ᵥ l = X) (x : ι → ZMod n) :
    ‖euclideanField (fun q : (ι → ZMod n) × κ ↦ l ⟨q, mem_univ _⟩) x‖ ≤
        (CG + CH + CG * (1 + CP) * ((Fintype.card κ : ℝ) ^ 2 * a)) * (s + r) ∧
      ∀ μ : ι, layerScale L k Ω x * ‖euclideanField (torusDiffMatrix U *ᵥ
        fun q : (ι → ZMod n) × κ ↦ l ⟨q, mem_univ _⟩) (x, μ)‖ ≤
        (CG + CH + CG * (1 + CP) * ((Fintype.card κ : ℝ) ^ 2 * a)) * (s + r) := by
  classical
  have hL0 : 0 < L := hgeom.one_le
  have hsub : ∀ (u v : (ι → ZMod n) × κ → ℂ) (y : ι → ZMod n),
      euclideanField (u - v) y = euclideanField u y - euclideanField v y := fun u v y ↦ by
    have h := congrFun (map_sub (euclideanFieldLinearMap (ι → ZMod n) κ) u v) y
    simpa only [euclideanFieldLinearMap_apply, Pi.sub_apply] using h
  have hadd₁ : ∀ (u v : (ι → ZMod n) × κ → ℂ) (y : ι → ZMod n),
      euclideanField (u + v) y = euclideanField u y + euclideanField v y := fun u v y ↦ by
    have h := congrFun (map_add (euclideanFieldLinearMap (ι → ZMod n) κ) u v) y
    simpa only [euclideanFieldLinearMap_apply, Pi.add_apply] using h
  have hadd₂ : ∀ (u v : ((ι → ZMod n) × ι) × κ → ℂ) (y : (ι → ZMod n) × ι),
      euclideanField (u + v) y = euclideanField u y + euclideanField v y := fun u v y ↦ by
    have h := congrFun (map_add (euclideanFieldLinearMap ((ι → ZMod n) × ι) κ) u v) y
    simpa only [euclideanFieldLinearMap_apply, Pi.add_apply] using h
  have hl := (multiscaleLandauSystem_eq_iff univ hgeom hsupp (fun x _ ↦ mem_univ _) hB hK f hf X
    l).1 ⟨hl₁, hl₂⟩
  have hgA : ∀ y, layerScale L k Ω y ^ 2 * ‖euclideanField (fun q : (ι → ZMod n) × κ ↦
      ((averageOn univ L k Ω Q)ᴴ *ᵥ (cornerWeight univ L k Ω a *ᵥ X)) ⟨q, mem_univ _⟩) y‖ ≤
        (Fintype.card κ : ℝ) ^ 2 * a * r :=
    fun y ↦ norm_averageOn_conjTranspose_cornerWeight_mulVec_le hgeom hsupp hent ha X hr hX y
  have hRg : multiscaleLandauProjection univ L k Ω U Q a *ᵥ
      ((averageOn univ L k Ω Q)ᴴ *ᵥ (cornerWeight univ L k Ω a *ᵥ X)) =
      (averageOn univ L k Ω Q)ᴴ *ᵥ (cornerWeight univ L k Ω a *ᵥ X) -
        (1 - multiscaleLandauProjection univ L k Ω U Q a) *ᵥ
          ((averageOn univ L k Ω Q)ᴴ *ᵥ (cornerWeight univ L k Ω a *ᵥ X)) := by
    rw [sub_mulVec, one_mulVec, sub_sub_cancel]
  have hRgA : ∀ y, layerScale L k Ω y ^ 2 * ‖euclideanField (fun q : (ι → ZMod n) × κ ↦
      (multiscaleLandauProjection univ L k Ω U Q a *ᵥ
        ((averageOn univ L k Ω Q)ᴴ *ᵥ (cornerWeight univ L k Ω a *ᵥ X))) ⟨q, mem_univ _⟩) y‖ ≤
        (1 + CP) * ((Fintype.card κ : ℝ) ^ 2 * a * r) := fun y ↦ by
    have e : (fun q : (ι → ZMod n) × κ ↦ (multiscaleLandauProjection univ L k Ω U Q a *ᵥ
        ((averageOn univ L k Ω Q)ᴴ *ᵥ (cornerWeight univ L k Ω a *ᵥ X))) ⟨q, mem_univ _⟩) =
        (fun q : (ι → ZMod n) × κ ↦
          ((averageOn univ L k Ω Q)ᴴ *ᵥ (cornerWeight univ L k Ω a *ᵥ X)) ⟨q, mem_univ _⟩) -
        (fun q : (ι → ZMod n) × κ ↦ ((1 - multiscaleLandauProjection univ L k Ω U Q a) *ᵥ
          fun z ↦ (fun q' : (ι → ZMod n) × κ ↦
            ((averageOn univ L k Ω Q)ᴴ *ᵥ (cornerWeight univ L k Ω a *ᵥ X))
              ⟨q', mem_univ _⟩) z.1) ⟨q, mem_univ _⟩) :=
      (congrArg (fun v : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ ↦
        fun q : (ι → ZMod n) × κ ↦ v ⟨q, mem_univ _⟩) hRg).trans rfl
    have hPg := hP _ _ hgA y
    rw [e, hsub]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _)
      (pow_nonneg (layerScale_pos hL0 y).le 2)).trans ?_
    rw [mul_add]
    refine (add_le_add (hgA y) hPg).trans (le_of_eq ?_)
    ring
  have hCa : 0 ≤ (1 + CP) * ((Fintype.card κ : ℝ) ^ 2 * a * r) := by positivity
  have hT1 := hG _ s hs hfs x
  have hT3 := hG _ _ hCa hRgA x
  have hT2 := hH x
  have e1 : (multiscaleOperatorOn univ L k Ω U Q a)⁻¹ *ᵥ f = fun y ↦
      ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦ f ⟨q, mem_univ _⟩) y.1 :=
    inv_multiscaleOperatorOn_univ_mulVec U Q a fun q ↦ f ⟨q, mem_univ _⟩
  have e3 : (multiscaleOperatorOn univ L k Ω U Q a)⁻¹ *ᵥ (multiscaleLandauProjection univ L k Ω U
      Q a *ᵥ ((averageOn univ L k Ω Q)ᴴ *ᵥ (cornerWeight univ L k Ω a *ᵥ X))) = fun y ↦
      ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
        (multiscaleLandauProjection univ L k Ω U Q a *ᵥ
          ((averageOn univ L k Ω Q)ᴴ *ᵥ (cornerWeight univ L k Ω a *ᵥ X))) ⟨q, mem_univ _⟩) y.1 :=
    inv_multiscaleOperatorOn_univ_mulVec U Q a fun q ↦
      (multiscaleLandauProjection univ L k Ω U Q a *ᵥ
        ((averageOn univ L k Ω Q)ᴴ *ᵥ (cornerWeight univ L k Ω a *ᵥ X))) ⟨q, mem_univ _⟩
  have hl' : l = (fun y ↦ ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ
        fun q : (ι → ZMod n) × κ ↦ f ⟨q, mem_univ _⟩) y.1) +
      multiscaleLandauMinimizer univ L k Ω U Q a *ᵥ X +
      (fun y ↦ ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
        (multiscaleLandauProjection univ L k Ω U Q a *ᵥ
          ((averageOn univ L k Ω Q)ᴴ *ᵥ (cornerWeight univ L k Ω a *ᵥ X)))
            ⟨q, mem_univ _⟩) y.1) := by
    rw [hl, e1, e3]
  have eL : (fun q : (ι → ZMod n) × κ ↦ l ⟨q, mem_univ _⟩) =
      ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦ f ⟨q, mem_univ _⟩) +
      (fun q : (ι → ZMod n) × κ ↦
        (multiscaleLandauMinimizer univ L k Ω U Q a *ᵥ X) ⟨q, mem_univ _⟩) +
      ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
        (multiscaleLandauProjection univ L k Ω U Q a *ᵥ
          ((averageOn univ L k Ω Q)ᴴ *ᵥ (cornerWeight univ L k Ω a *ᵥ X))) ⟨q, mem_univ _⟩) :=
    (congrArg (fun v : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ ↦
      fun q : (ι → ZMod n) × κ ↦ v ⟨q, mem_univ _⟩) hl').trans rfl
  have hfin : CG * s + CH * r + CG * ((1 + CP) * ((Fintype.card κ : ℝ) ^ 2 * a * r)) ≤
      (CG + CH + CG * (1 + CP) * ((Fintype.card κ : ℝ) ^ 2 * a)) * (s + r) := by
    have h1 := mul_nonneg hCG hr
    have h2 := mul_nonneg hCH hs
    have h3 : 0 ≤ CG * (1 + CP) * ((Fintype.card κ : ℝ) ^ 2 * a) * s := by positivity
    linarith
  refine ⟨?_, fun μ ↦ ?_⟩
  · rw [eL, hadd₁, hadd₁]
    exact (norm_add₃_le).trans ((add_le_add (add_le_add hT1.1 hT2.1) hT3.1).trans hfin)
  · rw [eL, mulVec_add, mulVec_add, hadd₂, hadd₂]
    refine (mul_le_mul_of_nonneg_left (norm_add₃_le)
      (layerScale_pos hL0 x).le).trans ?_
    rw [mul_add, mul_add]
    exact (add_le_add (add_le_add (hT1.2 μ) (hT2.2 μ)) (hT3.2 μ)).trans hfin

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **The multiscale Green function in weighted sup norms at every uniformly averaging frame
family** (T. Bałaban, CMP 99 (1985), 389, (3.42), summed over the cells). Under the hypotheses of
`IsUniformAveragingFrame.exists_norm_multiscaleLandauMinimizer_mulVec_le`, for every `m` there are
`C`, `ϱ₀`, `ε₂ > 0`, `ν₀` such that a source with `ℓ(y)^{m+2} ‖f(y)‖ ≤ s` has
`ℓ(x)^m ‖(G′ f)(x)‖ ≤ C s` and `ℓ(x)^{m+1} ‖(D_U G′ f)(x, μ)‖ ≤ C s` (colour-vector norms), with
`G′` on the whole torus for the represented field and the kernel of `Φ`. Inputs:
`Multiscale.exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette`,
`Multiscale.norm_inv_multiscaleOperator_mulVec_le_of_cell`. -/
theorem IsUniformAveragingFrame.exists_norm_inv_multiscaleOperator_mulVec_le [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (m : ℕ) :
    ∃ C ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < ε₂ ∧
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
      ∀ (f : (ι → ZMod (towerSize L N K)) × κ → ℂ) (s : ℝ), 0 ≤ s →
      (∀ y, layerScale L k Ω y ^ (m + 2) * ‖euclideanField f y‖ ≤ s) →
      ∀ x : ι → ZMod (towerSize L N K),
      layerScale L k Ω x ^ m * ‖euclideanField ((multiscaleOperator L k Ω
          (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z))
            a)⁻¹ *ᵥ f) x‖ ≤ C * s ∧
      ∀ μ : ι, layerScale L k Ω x ^ (m + 1) * ‖euclideanField
        (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ ((multiscaleOperator L k Ω
          (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z))
            a)⁻¹ *ᵥ f)) (x, μ)‖ ≤ C * s := by
  classical
  obtain ⟨B₁, δ', ϱ₁, δ₀, ε₁', ν₀, hB₁, hδ', hδ₀, hε₁', hS1⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette ι κ hL ha hγ
  have hL0 : 0 < L := by omega
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hml : 0 ≤ ((m + 2 : ℕ) : ℝ) * Real.log L := by positivity
  have hT : 0 ≤ (4 * ((m + 2 : ℕ) : ℝ) + 8 * Fintype.card ι) * Real.log L := by positivity
  have hTδ : 0 ≤ (4 * ((m + 2 : ℕ) : ℝ) + 8 * Fintype.card ι) * Real.log L / δ' :=
    div_nonneg hT hδ'.le
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ ϱ₀ : ℝ, ϱ₀ = max (max ϱ ϱ₁)
      (2 + (4 * ((m + 2 : ℕ) : ℝ) + 8 * Fintype.card ι) * Real.log L / δ') := ⟨_, rfl⟩
  have hϱϱ₀ : ϱ ≤ ϱ₀ := by rw [hϱ₀]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hϱ₁ϱ₀ : ϱ₁ ≤ ϱ₀ := by rw [hϱ₀]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hϱ₀' : 2 + (4 * ((m + 2 : ℕ) : ℝ) + 8 * Fintype.card ι) * Real.log L / δ' ≤ ϱ₀ := by
    rw [hϱ₀]; exact le_max_right _ _
  have hϱ₀1 : 1 < ϱ₀ := by linarith
  have h' : (4 * ((m + 2 : ℕ) : ℝ) + 8 * Fintype.card ι) * Real.log L ≤ (ϱ₀ - 1) * δ' :=
    (div_le_iff₀ hδ').1 (by linarith)
  have hq : ((m + 2 : ℕ) : ℝ) * Real.log L ≤ δ' / 2 * (ϱ₀ - 1) := by linarith
  have hsum : 2 * Fintype.card ι * Real.log L ≤ δ' / 2 / 2 * (ϱ₀ - 1) := by linarith
  have hS' : 0 ≤ layerSumConst (Fintype.card ι) L (δ' / 2) := layerSumConst_nonneg _ _ _
  refine ⟨B₁ * (L : ℝ) ^ (m + 2) * Real.exp (δ' / 2 * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L (δ' / 2), ϱ₀,
      min ε₁ (min (ε₁' / (Cρ + 1)) (δ₀ / (C₀ + 1))), ν₀, by positivity, by positivity,
      fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε hU f s hs hf x ↦ ?_⟩
  have hsep' {t : ℝ} (ht : t ≤ ϱ₀) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have hεa : ε ≤ ε₁ := hεε.trans (min_le_left _ _)
  have hεc : Cρ * ε ≤ ε₁' :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans
      ((le_div_iff₀' (by positivity)).1
        (hεε.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hεd : C₀ * ε ≤ δ₀ :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans
      ((le_div_iff₀' (by positivity)).1
        (hεε.trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨hMk, hQ⟩ := hΦ N K k Ω hgeom hkK hM₀ (hsep' hϱϱ₀) o ho ho' F hF U ε hε hεa hU
  have hνk : ν₀ * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq]
    calc ν₀ * L ^ k ≤ N * L ^ K := Nat.mul_le_mul hν (Nat.pow_le_pow_right hL0 hkK)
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
    calc _ ≤ Cρ * ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ := hρ _
      _ ≤ Cρ * (ε / layerScale L k Ω pl.site ^ 2) := mul_le_mul_of_nonneg_left (hU pl) hCρ
      _ = Cρ * ε / layerScale L k Ω pl.site ^ 2 := by ring
  have hG := hS1 (towerSize L N K) k Ω hgeom hνk (hsep' hϱ₁ϱ₀) o ho ho' (fun l ↦ ρ (φ (U l)))
    (fun c z ↦ Φ N K F U (layer k Ω c) z) (C₀ * ε) hMk (by positivity) hεd hQ (Cρ * ε)
    (by positivity) hεc hUρ
  exact norm_inv_multiscaleOperator_mulVec_le_of_cell hgeom hsep hϱ₀1 hB₁ hδ' hG m hq hsum f hs hf
    x

/-- **The inhomogeneous Landau system with uniform sup bounds at every uniformly averaging frame
family** (T. Bałaban, CMP 99 (1985), 75, (1.91)–(1.98) with the bounds of CMP 99 (1985), 389,
Section 3). Under the hypotheses of
`IsUniformAveragingFrame.exists_norm_multiscaleLandauMinimizer_mulVec_le` there are `C ≥ 0`, `ϱ₀`,
`ε₂ > 0` and `ν₀` such that on every torus with `M₀ ≤ L N`, `ν₀ ≤ N`, for every geometry separated
by `ϱ₀`, contour choice and field with plaquettes within `ε ℓ(p)^{-2}` of `1`, `ε ≤ ε₂`, and for
every source `f = R f` with `ℓ² ‖f‖ ≤ s` and coarse datum `‖X(j)‖ ≤ r ℓ_j^d` (sum normalisation),
the system `R Δ_U λ = f`, `Q′ λ = X` on the whole torus has exactly one solution, and every solution
has `‖λ(x)‖ ≤ C (s + r)` and `ℓ(x) ‖(D_U λ)(x, μ)‖ ≤ C (s + r)` (colour-vector norms). -/
theorem IsUniformAveragingFrame.exists_norm_multiscaleLandauSystem_le [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ C ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < ε₂ ∧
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
      ∀ (f : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ),
      multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ f = f →
      ∀ s : ℝ, 0 ≤ s → (∀ y, layerScale L k Ω y ^ 2 *
        ‖euclideanField (fun q : (ι → ZMod (towerSize L N K)) × κ ↦ f ⟨q, mem_univ _⟩) y‖ ≤ s) →
      ∀ (X : CornerIndex L k Ω univ κ → ℂ) (r : ℝ), 0 ≤ r →
      (∀ j, ‖X j‖ ≤ r * layerScale L k Ω j.1.1 ^ Fintype.card ι) →
      (∃! v : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ,
        multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
          (laplacianOn univ (fun l ↦ ρ (φ (U l))) *ᵥ v) = f ∧
        averageOn univ L k Ω
          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) *ᵥ v = X) ∧
      ∀ v : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ,
        multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
          (laplacianOn univ (fun l ↦ ρ (φ (U l))) *ᵥ v) = f →
        averageOn univ L k Ω
          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) *ᵥ v = X →
        ∀ x : ι → ZMod (towerSize L N K),
        ‖euclideanField (fun q : (ι → ZMod (towerSize L N K)) × κ ↦ v ⟨q, mem_univ _⟩) x‖ ≤
            C * (s + r) ∧
          ∀ μ : ι, layerScale L k Ω x * ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦ v ⟨q, mem_univ _⟩) (x, μ)‖ ≤
            C * (s + r) := by
  classical
  obtain ⟨CG, ϱG, εG, νG, hCG, hεG, HG⟩ :=
    hΦ.exists_norm_inv_multiscaleOperator_mulVec_le hγ hε₁ hC₀ hCρ hρ hL ha 0
  obtain ⟨CH, ϱH, εH, νH, hCH, hεH, HH⟩ :=
    hΦ.exists_norm_multiscaleLandauMinimizer_mulVec_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨CP, lamP, ϱP, εP, νP, hCP, hlamP, hεP, HP⟩ :=
    hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha (-2)
  obtain ⟨B₃, βK, ϱ₃, ε₃, hB₃, hβK, hε₃, hK⟩ :=
    hΦ.exists_isUnit_and_norm_inv_cornerGreenSq hγ hε₁ hC₀ hCρ hρ hL ha
  have hL0 : 0 < L := by omega
  refine ⟨CG + CH + CG * (1 + CP) * ((Fintype.card κ : ℝ) ^ 2 * a),
    max (max ϱ ϱ₃) (max ϱG (max ϱH ϱP)), min (min ε₁ ε₃) (min εG (min εH εP)),
    max νG (max νH νP), by positivity, by positivity,
    fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε hU f hf s hs hfs X r hr hX ↦ ?_⟩
  have hsep' {t : ℝ} (ht : t ≤ max (max ϱ ϱ₃) (max ϱG (max ϱH ϱP))) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have h1 : ϱ ≤ max (max ϱ ϱ₃) (max ϱG (max ϱH ϱP)) := (le_max_left _ _).trans (le_max_left _ _)
  have h3 : ϱ₃ ≤ max (max ϱ ϱ₃) (max ϱG (max ϱH ϱP)) := (le_max_right _ _).trans (le_max_left _ _)
  have hG' : ϱG ≤ max (max ϱ ϱ₃) (max ϱG (max ϱH ϱP)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hH' : ϱH ≤ max (max ϱ ϱ₃) (max ϱG (max ϱH ϱP)) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hP' : ϱP ≤ max (max ϱ ϱ₃) (max ϱG (max ϱH ϱP)) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have e1 : ε ≤ ε₁ := hεε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e3 : ε ≤ ε₃ := hεε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have eG : ε ≤ εG := hεε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have eH : ε ≤ εH :=
    hεε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have eP : ε ≤ εP :=
    hεε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have nG : νG ≤ N := (le_max_left _ _).trans hν
  have nH : νH ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hν
  have nP : νP ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hν
  obtain ⟨-, hQ⟩ := hΦ N K k Ω hgeom hkK hM₀ (hsep' h1) o ho ho' F hF U ε hε e1 hU
  have hKu := (hK N K k Ω hgeom hkK hM₀ (hsep' h3) o ho ho' F hF U ε hε e3 hU univ
    (fun x _ ↦ mem_univ x)).1
  have hBu := isUnit_multiscaleOperatorOn hgeom ha.le hγ hQ univ
  have hGc : ∀ (g : (ι → ZMod (towerSize L N K)) × κ → ℂ) (t : ℝ), 0 ≤ t →
      (∀ y, layerScale L k Ω y ^ 2 * ‖euclideanField g y‖ ≤ t) → ∀ x,
        ‖euclideanField ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ g) x‖ ≤
          CG * t ∧
        ∀ μ : ι, layerScale L k Ω x * ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ g)) (x, μ)‖ ≤
              CG * t :=
    fun g t ht hgt x ↦ by
      have h := HG N K k Ω hgeom hkK hM₀ nG (hsep' hG') o ho ho' F hF U ε hε eG hU g t ht hgt x
      exact ⟨by simpa only [pow_zero, one_mul] using h.1,
        fun μ ↦ by simpa only [Nat.zero_add 1, pow_one] using h.2 μ⟩
  have hPc : ∀ (g : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A : ℝ),
      (∀ y, layerScale L k Ω y ^ 2 * ‖euclideanField g y‖ ≤ A) → ∀ x,
        layerScale L k Ω x ^ 2 * ‖euclideanField
          (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
            ((1 - multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a) *ᵥ
              fun y ↦ g y.1) ⟨q, mem_univ _⟩) x‖ ≤ CP * A := fun g A hgA x ↦ by
    have hsrc : ∀ y, ‖euclideanField g y‖ ≤ A * layerScale L k Ω y ^ (-2 : ℤ) *
        Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y x)) := fun y ↦ by
      have hℓ := layerScale_pos (k := k) (Ω := Ω) hL0 y
      rw [zero_mul, neg_zero, Real.exp_zero, mul_one, _root_.zpow_neg, zpow_ofNat,
        ← div_eq_mul_inv, le_div_iff₀ (pow_pos hℓ 2), mul_comm]
      exact hgA y
    have h := (HP N K k Ω hgeom hkK hM₀ nP (hsep' hP') o ho ho' F hF U ε hε eP hU 0 le_rfl
      hlamP.le x g A hsrc x).1
    have hℓ := layerScale_pos (k := k) (Ω := Ω) hL0 x
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one, _root_.zpow_neg, zpow_ofNat,
      ← div_eq_mul_inv, le_div_iff₀ (pow_pos hℓ 2)] at h
    exact (mul_comm _ _).trans_le h
  refine ⟨existsUnique_multiscaleLandauSystem univ hgeom hQ.supp (fun x _ ↦ mem_univ _) hBu hKu f
    hf X, fun l hl₁ hl₂ x ↦ ?_⟩
  have hHc : ∀ x : ι → ZMod (towerSize L N K), ‖euclideanField
      (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
        (multiscaleLandauMinimizer univ L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ X)
          ⟨q, mem_univ _⟩) x‖ ≤ CH * r ∧
      ∀ μ : ι, layerScale L k Ω x * ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
        fun q : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauMinimizer univ L k Ω (fun l ↦ ρ (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ X)
            ⟨q, mem_univ _⟩) (x, μ)‖ ≤ CH * r := fun x ↦ by
    have h := HH N K k Ω hgeom hkK hM₀ nH (hsep' hH') o ho ho' F hF U ε hε eH hU X r hr hX x
    exact ⟨h.2.1, h.2.2.1⟩
  exact norm_multiscaleLandauSystem_le_of_bounds hgeom ha.le hQ.supp hQ.norm_apply_le hBu hKu hCG
    hCP hCH hGc hPc f hf hs hfs X hr hX hHc l hl₁ hl₂ x

/-- **The inhomogeneous Landau system with uniform sup bounds at the contour frames of the tower**
(the (0.4) instance of `IsUniformAveragingFrame.exists_norm_multiscaleLandauSystem_le`: the kernel
`contourFrame` of `levelFieldN`, i.e. `gaugeAverageKernel … ρ`, uniformly averaging by
`exists_isUniformAveragingFrame_contourFrame`, with `M₀ = 0`). This is the uniform inverse bound of
the linear system of T. Bałaban, CMP 99 (1985), 75, (1.91)–(1.98), at a contour family: for
`R f = f`, `ℓ² ‖f‖ ≤ s` and `‖X(j)‖ ≤ r ℓ_j^d`, the system `R Δ_U λ = f`, `Q′ λ = X` has exactly
one solution, with `‖λ‖ ≤ C (s + r)` and `ℓ ‖D_U λ‖ ≤ C (s + r)`.
Exercises: (i) premise satisfiability of the frame premises of the general theorem (all of them
come from `exists_isUniformAveragingFrame_contourFrame` here); the premise on `ρ` holds for the
colour representation of `SU(n)` (`Matrix.norm_tracelessAdjointColour_sub_one_le_mul_norm`). -/
theorem exists_norm_multiscaleLandauSystem_contourFrame_le
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) {Cρ : ℝ}
    (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U pl : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ (f : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ),
      multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (U l))
        (cellKernelMatrix L k Ω (fun c z ↦ contourFrame _ L N K F U (layer k Ω c) z ρ)) a *ᵥ f = f →
      ∀ s : ℝ, 0 ≤ s → (∀ y, layerScale L k Ω y ^ 2 *
        ‖euclideanField (fun q : (ι → ZMod (towerSize L N K)) × κ ↦ f ⟨q, mem_univ _⟩) y‖ ≤ s) →
      ∀ (X : CornerIndex L k Ω univ κ → ℂ) (r : ℝ), 0 ≤ r →
      (∀ j, ‖X j‖ ≤ r * layerScale L k Ω j.1.1 ^ Fintype.card ι) →
      (∃! v : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ,
        multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (U l))
          (cellKernelMatrix L k Ω (fun c z ↦ contourFrame _ L N K F U (layer k Ω c) z ρ)) a *ᵥ
          (laplacianOn univ (fun l ↦ ρ (U l)) *ᵥ v) = f ∧
        averageOn univ L k Ω
          (cellKernelMatrix L k Ω (fun c z ↦ contourFrame _ L N K F U (layer k Ω c) z ρ)) *ᵥ v =
            X) ∧
      ∀ v : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ,
        multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (U l))
          (cellKernelMatrix L k Ω (fun c z ↦ contourFrame _ L N K F U (layer k Ω c) z ρ)) a *ᵥ
          (laplacianOn univ (fun l ↦ ρ (U l)) *ᵥ v) = f →
        averageOn univ L k Ω
          (cellKernelMatrix L k Ω (fun c z ↦ contourFrame _ L N K F U (layer k Ω c) z ρ)) *ᵥ v = X →
        ∀ x : ι → ZMod (towerSize L N K),
        ‖euclideanField (fun q : (ι → ZMod (towerSize L N K)) × κ ↦ v ⟨q, mem_univ _⟩) x‖ ≤
            C * (s + r) ∧
          ∀ μ : ι, layerScale L k Ω x * ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (U l)) *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦ v ⟨q, mem_univ _⟩) (x, μ)‖ ≤
            C * (s + r) := by
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ
    hL ha
  obtain ⟨C, ϱ₀, ε₂, ν₀, hC, hε₂, H⟩ :=
    hΦ.exists_norm_multiscaleLandauSystem_le hγ hε₁ (by positivity) hCρ hρ hL ha
  exact ⟨C, ϱ₀, ε₂, ν₀, hC, hε₂,
    fun N K _ k Ω hgeom hkK hν hsep o ho ho' F hF U ε hε hεε hU ↦
      H N K k Ω hgeom hkK (Nat.zero_le _) hν hsep o ho ho' F hF U ε hε hεε hU⟩

end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.norm_multiscaleLandauSystem_le_of_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_multiscaleLandauSystem_le_of_bounds

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_inv_multiscaleOperator_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsUniformAveragingFrame.exists_norm_inv_multiscaleOperator_mulVec_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_multiscaleLandauSystem_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsUniformAveragingFrame.exists_norm_multiscaleLandauSystem_le

/-- info:
'LatticeGauge.exists_norm_multiscaleLandauSystem_contourFrame_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_multiscaleLandauSystem_contourFrame_le
