/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementCodiff
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledWardHolder

/-!
# The covariant differences of `Θ₀`, `𝒲ᴴ` and `N₀`

T. Bałaban, CMP 99 (1985), 389. For the print's `G` (below (3.122), p. 420) at a source `f`,
`t₁ = Θ₀ (s₀ + t₁)` and `t₂ = 𝒲ᴴ w` (`MultiscaleGaugeComplementLipschitz`); this file gives the
covariant differences of `Θ₀`, `𝒲ᴴ` and of the solution operator `N₀` from value norms:
`D Θ₀`, `D 𝒲ᴴ` gain one power of the scale less than they lose.

* `Matrix.mul_inv_eq_conjTranspose_sub_of_mul_eq_add`: `B T⁻¹ = Aᴴ - (F A)ᴴ T⁻¹` when
  `T A = F A + Bᴴ` and `Tᴴ = T`;
* `Matrix.mul_conjTranspose_mul_inv_mul_eq_of_landau`: at the Landau data,
  `R Dᴴ T⁻¹ (F P) = Pᴴ (F P) - (F P)ᴴ T⁻¹ (F P) = Θ₀`, `P = D g R`;
* `Matrix.mulVec_mulVec_eq_mulVec_add_of_sub_mul_eq`: for a two-sided `N` of `R - Θ` and
  `R x = Θ y`, `N (R x) = Θ (y + N (R x))`;
* `exists_landau_codiff_inv_mul_gaugeDefect_eq_of_plaquette`: `R Dᴴ G₀ 𝒲 = Θ₀` for a uniformly
  averaging frame and rows in the class, so that `t₁ = Θ₀ (s₀ + t₁)`;
* `exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le_of_plaquette`:
  `D 𝒲ᴴ : X_q → X_{q-2}` at the carrier's objects;
* `exists_norm_torusDiffMatrix_gaugeDefect_inv_sub_zpow_le`: `D Θ₀ : Y_p → X_{p-1}` for a uniformly
  averaging frame and rows in the class, `G₀` the Green operator `(G⁻¹(Qb) + Δ')⁻¹` of the `1`-forms
  on the bonds (each class theorem is followed by its instance at the carrier's objects, an
  `example`);
  `add_mul_pow_two_mul_mul_mul_le_of_le_one`: the arithmetic of its constant.
* `exists_rate_norm_grad_mulVec_mulVec_le_of_sub_mul_eq`: the covariant differences of `N₀` on the
  range of `R`, at a source in the range of `Θ₀`, with the rate and the constants chosen before the
  plaquette constant and the current constant.

The readings against the print (domain, hypotheses on the background, averages) are those
of `MultiscaleGaugeComplementLipschitz` (AGAINST THE PRINT there).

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

/-- **The gauge block of the Green operator against the Ward identity with a defect**: for `T`
invertible with `Tᴴ = T` and `T A = F A + Bᴴ`, `B T⁻¹ = Aᴴ - (F A)ᴴ T⁻¹` (the adjoint of
`T⁻¹ Bᴴ = A - T⁻¹ (F A)`). -/
theorem _root_.Matrix.mul_inv_eq_conjTranspose_sub_of_mul_eq_add {σ ρ 𝕜 : Type*} [Fintype σ]
    [DecidableEq σ] [CommRing 𝕜] [StarRing 𝕜] {T F : Matrix σ σ 𝕜} {A : Matrix σ ρ 𝕜}
    {B : Matrix ρ σ 𝕜} (hT : IsUnit T.det) (hTh : Tᴴ = T) (hTA : T * A = F * A + Bᴴ) :
    B * T⁻¹ = Aᴴ - (F * A)ᴴ * T⁻¹ := by
  have hGB : T⁻¹ * Bᴴ = A - T⁻¹ * (F * A) := by
    have hB : Bᴴ = T * A - F * A := by rw [hTA, add_sub_cancel_left]
    rw [hB, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hT, Matrix.one_mul]
  have h := congrArg Matrix.conjTranspose hGB
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_nonsing_inv, hTh, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_nonsing_inv, hTh] at h

/-- **The gauge block of the Green operator at the Landau data is the defect `Θ₀`**: for the Landau
data `(D, Q', a', g, R)` (`(Dᴴ D + Q'ᴴ a' Q') g = 1`, `Q' g R = 0`, `R` a Hermitian projection),
a constraint `Q` killing the gauge directions of `ker Q'`, `T = F + D R Dᴴ + Qᴴ W Q` invertible
with `Tᴴ = T`, and `P = D g R`: `R Dᴴ T⁻¹ (F P) = Pᴴ (F P) - (F P)ᴴ T⁻¹ (F P)`, the operator `Θ₀`
of `Matrix.PosDef.inv_pullbackGaugeForm_eq_of_landau`. Proof: `T P = F P + D R`
(`Matrix.add_conjTranspose_mul_add_mul_mul_eq` at `B = R Dᴴ`) and
`Matrix.mul_inv_eq_conjTranspose_sub_of_mul_eq_add`. -/
theorem _root_.Matrix.mul_conjTranspose_mul_inv_mul_eq_of_landau {σ ρ ς χ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] [Fintype ς] [Fintype χ] [RCLike 𝕜]
    {D : Matrix σ ρ 𝕜} {Q' : Matrix ς ρ 𝕜} {a' : Matrix ς ς 𝕜} {g R : Matrix ρ ρ 𝕜}
    {Q : Matrix χ σ 𝕜} (hg : (Dᴴ * D + Q'ᴴ * a' * Q') * g = 1) (hQ'gR : Q' * g * R = 0)
    (hRR : R * R = R) (hRh : Rᴴ = R) (hQD : ∀ v, Q' *ᵥ v = 0 → Q *ᵥ (D *ᵥ v) = 0)
    {F T : Matrix σ σ 𝕜} {W : Matrix χ χ 𝕜} (hTF : T = F + D * R * Dᴴ + Qᴴ * W * Q)
    (hT : IsUnit T.det) (hTh : Tᴴ = T) :
    R * Dᴴ * T⁻¹ * (F * (D * g * R)) =
      (D * g * R)ᴴ * (F * (D * g * R)) - (F * (D * g * R))ᴴ * T⁻¹ * (F * (D * g * R)) := by
  have hBA : R * Dᴴ * (D * g * R) = R := by
    have e : R * Dᴴ * (D * g * R) = R * (Dᴴ * D * g * R) := by simp only [Matrix.mul_assoc]
    rw [e, Matrix.conjTranspose_mul_mul_mul_eq_of_landau hg hQ'gR, hRR]
  have hQA : Q * (D * g * R) = 0 := Matrix.mul_mul_mul_eq_zero_of_forall_mulVec hQ'gR hQD
  have hRB : R * (R * Dᴴ) = R * Dᴴ := by rw [← Matrix.mul_assoc, hRR]
  have hBB : (R * Dᴴ)ᴴ * (R * Dᴴ) = D * R * Dᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hRh, ← Matrix.mul_assoc,
      Matrix.mul_assoc D R R, hRR]
  have hTA : T * (D * g * R) = F * (D * g * R) + (R * Dᴴ)ᴴ := by
    rw [hTF, ← hBB]
    exact Matrix.add_conjTranspose_mul_add_mul_mul_eq W hBA hQA hRB hRh
  rw [Matrix.mul_inv_eq_conjTranspose_sub_of_mul_eq_add hT hTh hTA, Matrix.sub_mul]

/-- **The solution operator on the range of an idempotent, at a source in the range of `Θ`**: for
`R R = R`, `N` with `(R - Θ) N = R` and `N (R - Θ) = R`, and `R x = Θ y`,
`N (R x) = Θ (y + N (R x))`. Proof: `N (R x) = R x + Θ (N (R x))`
(`Matrix.mulVec_mulVec_eq_add_mulVec_of_sub_mul_eq`). -/
theorem _root_.Matrix.mulVec_mulVec_eq_mulVec_add_of_sub_mul_eq {σ 𝕜 : Type*} [Fintype σ]
    [Ring 𝕜] {R Θ N : Matrix σ σ 𝕜} (hRR : R * R = R) (h₁ : (R - Θ) * N = R)
    (h₂ : N * (R - Θ) = R) {x y : σ → 𝕜} (hxy : R *ᵥ x = Θ *ᵥ y) :
    N *ᵥ (R *ᵥ x) = Θ *ᵥ (y + N *ᵥ (R *ᵥ x)) := by
  have h := Matrix.mulVec_mulVec_eq_add_mulVec_of_sub_mul_eq hRR h₁ h₂ x
  rw [Matrix.mulVec_add, ← hxy]
  exact h

/-- **The constant of `D Θ₀` is linear in the current**: for `0 ≤ ε_J ≤ 1`, `C₂, X ≥ 0` and
`A, ℓ, e ≥ 0`, `(C₁ ε_J + C₂ ε_J² X) A ℓ e ≤ (C₁ + C₂ X) ε_J A ℓ e`. -/
theorem add_mul_pow_two_mul_mul_mul_le_of_le_one {C₁ C₂ X εJ A ℓ e : ℝ} (hC₂ : 0 ≤ C₂)
    (hX : 0 ≤ X) (hε0 : 0 ≤ εJ) (hε1 : εJ ≤ 1) (hA : 0 ≤ A) (hℓ : 0 ≤ ℓ) (he : 0 ≤ e) :
    (C₁ * εJ + C₂ * εJ ^ 2 * X) * A * ℓ * e ≤ (C₁ + C₂ * X) * εJ * A * ℓ * e := by
  have hsq : εJ ^ 2 ≤ εJ := pow_le_of_le_one hε0 hε1 two_ne_zero
  have h1 : C₂ * εJ ^ 2 * X ≤ C₂ * εJ * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC₂) hX
  have hm : C₁ * εJ + C₂ * εJ ^ 2 * X ≤ (C₁ + C₂ * X) * εJ :=
    calc C₁ * εJ + C₂ * εJ ^ 2 * X ≤ C₁ * εJ + C₂ * εJ * X := add_le_add le_rfl h1
      _ = (C₁ + C₂ * X) * εJ := by ring
  calc (C₁ * εJ + C₂ * εJ ^ 2 * X) * A * ℓ * e =
        (C₁ * εJ + C₂ * εJ ^ 2 * X) * (A * ℓ * e) := by ring
    _ ≤ (C₁ + C₂ * X) * εJ * (A * ℓ * e) :=
        mul_le_mul_of_nonneg_right hm (mul_nonneg (mul_nonneg hA hℓ) he)
    _ = (C₁ + C₂ * X) * εJ * A * ℓ * e := by ring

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

/-- **The landau-codifferential identity `R Dᴴ T⁻¹ 𝒲 = Pᴴ 𝒲 - 𝒲ᴴ T⁻¹ 𝒲` for a uniformly averaging
frame and rows in the class** (`𝒲 = Δ P`, `P = D G′ R`, `T = Δ + D R Dᴴ + Qbᴴ Wb Qb` on all links of
the torus; the identity through which the print's `G` is read from `G₀`, T. Bałaban, CMP 99 (1985),
389, below (3.122), p. 420): for `Φ` uniformly averaging at `Ad`, `L ≥ 2`, `a > 0` and a radius `R`
there are `ϱ₀`, `ε_* > 0`, `q₀ > 0` and `ν₀` such that in the regime of
`IsUniformAveragingFrame.exists_gaugeComplementHessian_premises_of_rows`, with `Q'` the kernel of
`Φ` and `Qb` in `IsLevelBondRows` at `R`, `|q| ≤ q₀` and any `K_Q`, the identity holds. Proof: the
premises of that theorem and `Matrix.mul_conjTranspose_mul_inv_mul_eq_of_landau`. -/
theorem exists_landau_codiff_inv_mul_gaugeDefect_eq_of_plaquette [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (R : ℕ) :
    ∃ ϱ₀ εs q₀ : ℝ, ∃ ν₀ : ℕ, 0 < εs ∧ 0 < q₀ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          εs / layerScale L k Ω p.site ^ 2) →
      ∀ (q KQ : ℝ), |q| ≤ q₀ →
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
      (Rℓ * Dᴴ) * T⁻¹ * (torusHessianMatrix b τᵣ W * P) =
        Pᴴ * (torusHessianMatrix b τᵣ W * P) -
          (torusHessianMatrix b τᵣ W * P)ᴴ * T⁻¹ * (torusHessianMatrix b τᵣ W * P) := by
  obtain ⟨ϱ₀, εs, q₀, ν₀, hεs, hq₀, H⟩ :=
    hΦ.exists_gaugeComplementHessian_premises_of_rows b τ htr hb hL ha hγ hε₁ hC₀ R
  refine ⟨ϱ₀, εs, q₀, ν₀, hεs, hq₀, fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep o ho ho' F hF W hW q KQ hq
    Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT ↦ ?_⟩
  obtain ⟨hB, hK, hQD, HT⟩ := H N K hN k Ω hkK hgeom ϱ hϱ hsep o ho ho' F hF W hW q KQ hq Qb hQb
  subst hWb hQ' hD hRℓ hP
  obtain ⟨hTd, -⟩ := HT T hT
  have hsupp : ∀ c y, cellKernelMatrix L k Ω
      (fun c z ↦ Φ N K F W (layer k Ω c) z) c y ≠ 0 →
        layerCorner L k Ω y.1 = c.1 := fun c y h ↦ cellKernelMatrix_apply_ne_zero h
  have hRp := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ
    (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
      (fun c z ↦ Φ N K F W (layer k Ω c) z)) a
  exact Matrix.mul_conjTranspose_mul_inv_mul_eq_of_landau
    (conjTranspose_mul_add_mul_inv_multiscaleOperatorOn_eq_one hgeom hsupp univ
      (fun _ _ ↦ mem_univ _) hB)
    (averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection univ
      (fun l ↦ 𝒜 (W l)) _ a hK)
    hRp.isIdempotentElem.eq hRp.isSelfAdjoint hQD hT ((isUnit_iff_isUnit_det T).1 hTd.isUnit)
    hTd.isHermitian.eq

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of `exists_landau_codiff_inv_mul_gaugeDefect_eq_of_plaquette`. -/
example [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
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
      (Rℓ * Dᴴ) * T⁻¹ * (torusHessianMatrix b τᵣ W * P) =
        Pᴴ * (torusHessianMatrix b τᵣ W * P) -
          (torusHessianMatrix b τᵣ W * P)ᴴ * T⁻¹ * (torusHessianMatrix b τᵣ W * P) := by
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
  obtain ⟨ϱ₀, εs, q₀, ν₀, hεs, hq₀, H⟩ := exists_landau_codiff_inv_mul_gaugeDefect_eq_of_plaquette b
      τ htr hb
    (by omega) ha hΦ hγ hε₁ hC (2 * (Fintype.card ι + 1) * L)
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨max ϱ₀ ϱ₂, min εs α₁, ν₀ + ν₁, lt_min hεs hα₁,
    fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb ↦ ?_⟩
  exact H N K (by omega) k Ω hkK hgeom ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W
    (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))) q₀ KQ
    (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) Qb
      hQb)

open scoped Matrix.Norms.L2Operator in
/-- Said first: the averages are the carrier's, at the contour family of all axial orderings
(`Qb` the tower block-sum average, a READING of `Q_j(U)` of (3.15), T. Bałaban, CMP 99 (1985),
389; `Q′` the cell kernel of `gaugeAverageKernel`, not the single contour of (3.18)–(3.19));
all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417); the hypotheses on the background
are the plaquettes and the current, as in the class of the frame; `L ≥ 3`; VALUE norms of the
source only.

**The covariant differences of the adjoint gauge defect `D 𝒲ᴴ = D R G′ (H D)ᴴ` in weighted sup
norms, `X_q → X_{q-2}`, at the carrier's objects, with the constants chosen before the plaquette
constant** (`H` the Hessian matrix at `W`, `D` the covariant differences at `𝒜 ∘ W`, `G′` the
multiscale Green function of the contour averages, `R` the Landau projection; T. Bałaban, CMP 99
(1985), 389, pp. 418–419): for `L ≥ 3`, `a > 0` and every integer `q` there are `C ≥ 0`,
`λ₀ > 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, bound before the volume, the depth, the geometry, the
separation and the background, such that in the regime there every `1`-form with
`‖s(x, μ)‖ ≤ A ℓ(x)^q e^{-λ D(x, c₀)}` on every link has
`‖(D 𝒲ᴴ s)(z, μ)‖ ≤ C ε_J A ℓ(z)^{q-2} e^{-λ D(z, c₀)}`, `0 ≤ λ ≤ λ₀`. Proof:
`IsUniformAveragingFrame.exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le` at the
contour frame of the adjoint representation, as
`exists_norm_gaugeDefect_conjTranspose_zpow_le_of_plaquette`. -/
theorem exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le_of_plaquette [Nonempty ι]
    [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (p : ℤ) :
    ∃ C lam₀ εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (s : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (A' : ℝ),
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField s l‖ ≤
        A' * layerScale L k Ω l.1 ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
      ∀ (z : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
      (cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
            fun y ↦ ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l))
      (cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
              ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ s)) y.1)
            ⟨w, mem_univ _⟩) (z, μ)‖ ≤
        C * εJ * A' * layerScale L k Ω z ^ (p - 2) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  have hL2 : 2 ≤ L := by omega
  have hτs : ∀ x : A, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star x)).re =
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C, lam₀, ϱ₀, ε₂, ν₀, hC0, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le
      b (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb
      proj hproj hγ hε₀ hC hL2 ha p
  refine ⟨C, lam₀, ε₂, ϱ₀, ν₀, hC0, hlam₀, hε₂, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW
    εJ hεJ hJ lam hlam hlamle c₀ s A' hs z μ ↦ ?_⟩
  exact H N K k Ω hgeom hkK (Nat.zero_le _) hN
    (fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱ
      (pow_nonneg (Nat.cast_nonneg L) j)) (hsep j hj hjk x hx y hy))
    univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
    isContourChoice_contourFamily W ε hε0 hε hW εJ hεJ hJ lam hlam hlamle c₀ s A' hs z μ

open scoped Matrix.Norms.L2Operator in
/-- **The covariant differences of the defect `Θ₀ = Pᴴ 𝒲 - 𝒲ᴴ G₀ 𝒲` in weighted sup norms,
`Y_p → X_{p-1}`, for a uniformly averaging frame and rows in the class, with the rate and the
constants chosen before the plaquette constant and the current constant** (`G₀ = T_c⁻¹`,
`T_c = G⁻¹(Qb) + Δ'` on the bonds, the print's `G₀` of p. 421; `Θ₀` in the functional form of
`exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_inv_sub`): for `Φ` uniformly averaging at `Ad`,
`L ≥ 2`, `a > 0`, `|p - 1| ≤ 3`, `R ≥ 2` and `K_Q ≥ 0` there is `μ₀ > 0` such that for every rate
`0 < μ ≤ μ₀` there are `C ≥ 0`, `ε_* > 0`, `ϱ_*`, `q₀ > 0` and `ν_*`, bound before the volume, the
depth, the geometry, the separation, the background and the rows, such that for every order, contour
choice and `Qb` in `IsLevelBondRows` at the kernel of `Φ`, `R`, `|q| ≤ q₀` and `K_Q`, at every
background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²` and current at most `ε_J ℓ⁻³`, `0 ≤ ε, ε_J ≤ ε_*`, every
site field with `‖s(y)‖ ≤ A ℓ(y)^p e^{-(μ/256) D(y, c₀)}` has
`‖(D Θ₀ s)(z, μ')‖ ≤ C ε_J A ℓ(z)^{p-1} e^{-(μ/256) D(z, c₀)}`. Proof:
`IsUniformAveragingFrame.exists_norm_torusDiffMatrix_gaugeDefect_sub_zpow_le` at `Φ`, with the bound
of `T_c⁻¹ : X_{p-1} → X_{p+1}` of `exists_norm_inv_hessianCurlDefect_mulVec_le_zpow` at the rate
`μ / 256` in the place of its premise on `G`; `μ₀ = min(μ₀(T_c⁻¹), 256 λ₀)`, `ε_* ≤ 1` and
`C = C₁ + C₂ e^{(μ/128) d} C_G` (`add_mul_pow_two_mul_mul_mul_le_of_le_one`). -/
theorem exists_norm_torusDiffMatrix_gaugeDefect_inv_sub_zpow_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) (hp : (p - 1).natAbs ≤ 3) (R : ℕ) (hR : 2 ≤ R) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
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
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ),
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ (z : ι → ZMod (towerSize L N K)) (μ' : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
        fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ Φ N K F W (layer k Ω c) z)) a *ᵥ fun y ↦
            ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)⁻¹ *ᵥ
              ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
                (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                      (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)⁻¹ *ᵥ
                    fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                      (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                        (cellKernelMatrix L k Ω
                          (fun c z ↦ Φ N K F W (layer k Ω c) z)) a *ᵥ
                        fun y ↦ s y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ Φ N K F W (layer k Ω c) z)) a *ᵥ fun y ↦
            ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)⁻¹ *ᵥ
              ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
                fun l' ↦ ((multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                    (cellKernelMatrix L k Ω
                      (fun c z ↦ Φ N K F W (layer k Ω c) z)) Qb a +
                    (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ
                  fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                    ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ
                      ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                          (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)⁻¹ *ᵥ
                        fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                          (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                            (cellKernelMatrix L k Ω
                              (fun c z ↦ Φ N K F W (layer k Ω c) z)) a *ᵥ
                            fun y ↦ s y.1) ⟨q, mem_univ _⟩)) j.1)
                  ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) (z, μ')‖ ≤
        C * εJ * A' * layerScale L k Ω z ^ (p - 1) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  have hτs : ∀ x : A, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star x)).re =
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  obtain ⟨C₁, C₂, lam₀, ϱ₀, ε₂, ν₀, hC₁, hC₂, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_torusDiffMatrix_gaugeDefect_sub_zpow_le
      b (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₁ hC₀ hL ha p
  obtain ⟨μ₁, hμ₁, H9⟩ := exists_norm_inv_hessianCurlDefect_mulVec_le_zpow b τ htr hb hL ha hΦ hγ
    hε₁ hC₀ R hR hKQ
  refine ⟨min μ₁ (256 * lam₀), lt_min hμ₁ (by positivity), fun μ hμ hμμ ↦ ?_⟩
  obtain ⟨C9, ε9, ϱ9, q9, ν9, hC9, hε9, hq9, H9'⟩ := H9 μ hμ (hμμ.trans (min_le_left _ _))
  have hr : μ / 8 / 32 ≤ lam₀ := by
    have h := hμμ.trans (min_le_right _ _)
    linarith only [h]
  have hr0 : 0 ≤ μ / 8 / 32 := by positivity
  have hCG : 0 ≤ C9 * (L : ℝ) ^ (p - 1).natAbs := by positivity
  have hX : 0 ≤ Real.exp ((μ / 8 / 32 + μ / 8 / 32) * Fintype.card ι) *
      (C9 * (L : ℝ) ^ (p - 1).natAbs) := mul_nonneg (Real.exp_pos _).le hCG
  refine ⟨C₁ + C₂ * (Real.exp ((μ / 8 / 32 + μ / 8 / 32) * Fintype.card ι) *
      (C9 * (L : ℝ) ^ (p - 1).natAbs)), min (min ε₂ ε9) 1, max ϱ₀ ϱ9, q9, max (max ν₀ ν9) M₀,
    add_nonneg hC₁ (mul_nonneg hC₂ hX), lt_min (lt_min hε₂ hε9) one_pos, hq9,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hε hW εJ hεJ0 hεJ hJ q hq Qb hQb c₀
      s A' hs z μ' ↦ ?_⟩
  have hsep₀ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y :=
    fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans hϱ) (pow_nonneg (Nat.cast_nonneg L) j)) (hsep j hj hjk x hx y hy)
  have hTm := fun (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (B r₁ : ℝ)
      (hr₁ : μ / 8 / 32 ≤ r₁) hf x ν ↦
    (H9' N K k Ω hgeom hkK ((le_max_right _ _).trans ((le_max_left _ _).trans hN)) ϱ
      ((le_max_right _ _).trans hϱ) hsep o ho ho' F hF W ε hε0
      (hε.trans ((min_le_left _ _).trans (min_le_right _ _))) hW q hq Qb hQb (p - 1) hp c₀ f B r₁
      hr₁ hf x ν).1
  have hM₀L : M₀ ≤ L * N :=
    ((le_max_right _ _).trans hN).trans (le_mul_of_one_le_left (Nat.zero_le N) (by omega))
  have key := H N K k Ω hgeom hkK hM₀L ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
    hsep₀ o ho ho' F hF W ε hε0 (hε.trans ((min_le_left _ _).trans (min_le_left _ _)))
    hW εJ hεJ0 hJ c₀ _ (C9 * (L : ℝ) ^ (p - 1).natAbs) (μ / 8 / 32) hCG hr0 hr hTm s A' hs z μ'
  have hA' : 0 ≤ A' := by
    have h := (norm_nonneg _).trans (hs 0)
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left h (Real.exp_pos _))
      (zpow_pos (layerScale_pos hgeom.one_le 0) p)
  exact key.trans (add_mul_pow_two_mul_mul_mul_le_of_le_one hC₂ hX hεJ0
    (hεJ.trans (min_le_right _ _)) hA' (zpow_pos (layerScale_pos hgeom.one_le z) _).le
    (Real.exp_pos _).le)

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of `exists_norm_torusDiffMatrix_gaugeDefect_inv_sub_zpow_le`. -/
example [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) (hp : (p - 1).natAbs ≤ 3) :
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
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ),
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ (z : ι → ZMod (towerSize L N K)) (μ' : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
        fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ fun y ↦
            ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
              ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
                (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                    fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                      (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                        (cellKernelMatrix L k Ω
                          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                        fun y ↦ s y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ fun y ↦
            ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
              ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
                fun l' ↦ ((multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                    (cellKernelMatrix L k Ω
                      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                    (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ
                  fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                    ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ
                      ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                        fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                          (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                            (cellKernelMatrix L k Ω
                              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                            fun y ↦ s y.1) ⟨q, mem_univ _⟩)) j.1)
                  ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) (z, μ')‖ ≤
        C * εJ * A' * layerScale L k Ω z ^ (p - 1) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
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
  obtain ⟨μ₀, hμ₀, H⟩ := exists_norm_torusDiffMatrix_gaugeDefect_inv_sub_zpow_le b τ htr hb
    (by omega) ha hΦ hγ hε₁ hC proj hproj p hp (2 * (Fintype.card ι + 1) * L) hR hKQ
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

open scoped Matrix.Norms.L2Operator in
/-- **The covariant differences of `N₀` on the range of `R`, at a source in the range of `Θ₀`, for a
uniformly averaging frame and rows in the class, with the rate and the constants chosen before the
plaquette constant and the current constant**: for `Φ` uniformly averaging at `Ad`, `L ≥ 2`,
`a > 0`, `|p - 1| ≤ 3`, `R ≥ 2` and `K_Q ≥ 0` there is `μ₀ > 0` such that for every rate
`0 < μ ≤ μ₀` there are `C ≥ 0`, `ε_* > 0`, `ϱ_*`, `q₀ > 0` and `ν_*`, bound before the volume, the
depth, the geometry, the separation, the background and the rows, such that for every order, contour
choice and `Qb` in `IsLevelBondRows` at the kernel of `Φ`, `R`, `|q| ≤ q₀` and `K_Q`, in the regime
and with the objects of `exists_rate_norm_mulVec_mulVec_le_two_mul_of_sub_mul_eq` and every
two-sided `N₀` (its existence is a premise), for site fields `x`, `y` with `R x = Θ₀ y`,
`‖(R x)(z)‖ ≤ A ℓ(z)^p e^{-(μ/256) D(z, c₀)}` and `‖y(z)‖ ≤ A_y ℓ(z)^p e^{-(μ/256) D(z, c₀)}` at
every site: `‖(D N₀ R x)(z, μ')‖ ≤ C ε_J (A_y + 2 A) ℓ(z)^{p-1} e^{-(μ/256) D(z, c₀)}`. At `p = 1`,
`x = Dᴴ G₀ r` and `y = R Dᴴ w` (`exists_landau_codiff_inv_mul_gaugeDefect_eq_of_plaquette`) this is
the covariant difference of the field `t₁` of `inv_gaugeComplementHessian_add_mulVec_eq` in `X₀`,
from value norms only. Proof: `N₀ R x = Θ₀ (y + N₀ R x)`
(`Matrix.mulVec_mulVec_eq_mulVec_add_of_sub_mul_eq`), read on the sites in the functional form of
`Θ₀` (`gaugeDefect_sub_eq_submatrix_mulVec`; `T_c = G⁻¹(Qb) + Δ'` on the bonds is `T` read on the
bonds); `‖N₀ R x‖ ≤ 2 A` by `exists_rate_norm_mulVec_mulVec_le_two_mul_of_sub_mul_eq`; and
`exists_norm_torusDiffMatrix_gaugeDefect_inv_sub_zpow_le` at `y + N₀ R x`. -/
theorem exists_rate_norm_grad_mulVec_mulVec_le_of_sub_mul_eq [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) (hp : (p - 1).natAbs ≤ 3) (R : ℕ) (hR : 2 ≤ R) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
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
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (x y : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ) (A' Ay : ℝ),
        Rℓ *ᵥ x = (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ * T⁻¹ *
          (torusHessianMatrix b τᵣ W * P)) *ᵥ y →
        (∀ z, ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
            (Rℓ *ᵥ x) ⟨w, mem_univ _⟩) z‖ ≤ A' * layerScale L k Ω z ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀))) →
        (∀ z, ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
            y ⟨w, mem_univ _⟩) z‖ ≤ Ay * layerScale L k Ω z ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀))) →
        ∀ (z : ι → ZMod (towerSize L N K)) (μ' : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
              fun w : (ι → ZMod (towerSize L N K)) × κ ↦ (N₀ *ᵥ (Rℓ *ᵥ x)) ⟨w, mem_univ _⟩)
              (z, μ')‖ ≤
            C * εJ * (Ay + 2 * A') * layerScale L k Ω z ^ (p - 1) *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  obtain ⟨μ₁, hμ₁, H1⟩ := exists_rate_norm_mulVec_mulVec_le_two_mul_of_sub_mul_eq b τ htr hb hL ha
    hΦ hγ hε₁ hC₀ proj hproj p hp R hR hKQ
  obtain ⟨μ₂, hμ₂, H2⟩ := exists_norm_torusDiffMatrix_gaugeDefect_inv_sub_zpow_le b τ htr hb hL ha
    hΦ hγ hε₁ hC₀ proj hproj p hp R hR hKQ
  refine ⟨min μ₁ μ₂, lt_min hμ₁ hμ₂, fun μ hμ hμμ ↦ ?_⟩
  obtain ⟨ε1, ϱ1, q1, ν1, hε1, hq1, H1'⟩ := H1 μ hμ (hμμ.trans (min_le_left _ _))
  obtain ⟨C, ε2, ϱ2, q2, ν2, hC, hε2, hq2, H2'⟩ := H2 μ hμ (hμμ.trans (min_le_right _ _))
  refine ⟨C, min ε1 ε2, max ϱ1 ϱ2, min q1 q2, max ν1 ν2, hC, lt_min hε1 hε2, lt_min hq1 hq2,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hε hW εJ hεJ0 hεJ hJ q hq Qb hQb Wb
      hWb Q' hQ' D hD Rℓ hRℓ P hP T hT N₀ h₁ h₂ c₀ x y A' Ay hxy hx hy z μ' ↦ ?_⟩
  have hu := H1' N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ ((le_max_left _ _).trans hϱ)
    hsep o ho ho' F hF W ε hε0 (hε.trans (min_le_left _ _)) hW εJ hεJ0 (hεJ.trans (min_le_left _ _))
    hJ q (hq.trans (min_le_left _ _)) Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT N₀ h₁ h₂ c₀ x A' hx
  have hs : ∀ z, ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
      (y + N₀ *ᵥ (Rℓ *ᵥ x)) ⟨w, mem_univ _⟩) z‖ ≤ (Ay + 2 * A') * layerScale L k Ω z ^ p *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := fun z ↦ by
    have e : euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
        (y + N₀ *ᵥ (Rℓ *ᵥ x)) ⟨w, mem_univ _⟩) z =
        euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦ y ⟨w, mem_univ _⟩) z +
          euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
            (N₀ *ᵥ (Rℓ *ᵥ x)) ⟨w, mem_univ _⟩) z := rfl
    rw [e]
    exact (norm_add_le _ _).trans ((add_le_add (hy z) (hu z)).trans_eq (by ring))
  have key := H2' N K k Ω hgeom hkK ((le_max_right _ _).trans hN) ϱ ((le_max_right _ _).trans hϱ)
    hsep o ho ho' F hF W ε hε0 (hε.trans (min_le_right _ _)) hW εJ hεJ0
    (hεJ.trans (min_le_right _ _)) hJ q (hq.trans (min_le_right _ _)) Qb hQb c₀ _ (Ay + 2 * A') hs z
    μ'
  subst hWb hQ' hD hRℓ
  have hTc : multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z))
      Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val =
      T.submatrix Subtype.val Subtype.val := by
    rw [hT]
    exact multiscaleOneFormOperator_add_submatrix_eq L k Ω (fun l ↦ 𝒜 (W l)) _ Qb a
      (torusHessianMatrix b τᵣ W)
  let e : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ≃
      ((ι → ZMod (towerSize L N K)) × ι) × κ :=
    Equiv.subtypeUnivEquiv fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      (Or.inl (mem_univ q.1.1) : q.1.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K))) ∨
        q.1.1 + Pi.single q.1.2 1 ∈ (univ : Finset (ι → ZMod (towerSize L N K))))
  have hinv : (T.submatrix Subtype.val Subtype.val)⁻¹ = T⁻¹.submatrix Subtype.val Subtype.val :=
    inv_submatrix_equiv T e e
  have hGl : (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z))
      Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹.submatrix
        (fun l : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩)
        (fun l : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) = T⁻¹ := by
    rw [hTc, hinv]
    ext i j
    rfl
  have hRp := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ
    (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z)) a
  have hm := Matrix.mulVec_mulVec_eq_mulVec_add_of_sub_mul_eq hRp.isIdempotentElem h₁ h₂ hxy
  have hΘ := gaugeDefect_sub_eq_submatrix_mulVec
    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)
    (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
        (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)
    (multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
        (fun c z ↦ Φ N K F W (layer k Ω c) z)) a) (torusHessianMatrix b τᵣ W)
    (torusDiffMatrix (fun l ↦ 𝒜 (W l))) _ P
    (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z))
      Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
    hRp.isSelfAdjoint isHermitian_multiscaleOperator (isHermitian_torusHessianMatrix b τᵣ W) rfl
    rfl hP (fun w : (ι → ZMod (towerSize L N K)) × κ ↦ (y + N₀ *ᵥ
      (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
        (fun c z ↦ Φ N K F W (layer k Ω c) z)) a *ᵥ x)) ⟨w, mem_univ _⟩)
  rw [hGl] at hΘ
  have hsub : ∀ (M : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ)
      (v : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ),
      M.submatrix (fun w : (ι → ZMod (towerSize L N K)) × κ ↦ ⟨w, mem_univ _⟩)
          (fun w : (ι → ZMod (towerSize L N K)) × κ ↦ ⟨w, mem_univ _⟩) *ᵥ
          (fun w : (ι → ZMod (towerSize L N K)) × κ ↦ v ⟨w, mem_univ _⟩) =
        fun w : (ι → ZMod (towerSize L N K)) × κ ↦ (M *ᵥ v) ⟨w, mem_univ _⟩ :=
    fun M v ↦ submatrix_mulVec_equiv M (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
      v ⟨w, mem_univ _⟩) (fun w : (ι → ZMod (towerSize L N K)) × κ ↦ ⟨w, mem_univ _⟩)
      (Equiv.subtypeUnivEquiv fun v : (ι → ZMod (towerSize L N K)) × κ ↦ mem_univ v.1).symm
  have hfun := ((congrArg (fun (v : {x : (ι → ZMod (towerSize L N K)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ)
      (w : (ι → ZMod (towerSize L N K)) × κ) ↦ v ⟨w, mem_univ _⟩) hm).trans
    (hsub _ _).symm).trans hΘ.symm
  exact (congrArg (fun v : (ι → ZMod (towerSize L N K)) × κ → ℂ ↦
    ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ v) (z, μ')‖) hfun).trans_le key

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of `exists_rate_norm_grad_mulVec_mulVec_le_of_sub_mul_eq`. -/
example [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) (hp : (p - 1).natAbs ≤ 3) :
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
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (x y : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ) (A' Ay : ℝ),
        Rℓ *ᵥ x = (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ * T⁻¹ *
          (torusHessianMatrix b τᵣ W * P)) *ᵥ y →
        (∀ z, ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
            (Rℓ *ᵥ x) ⟨w, mem_univ _⟩) z‖ ≤ A' * layerScale L k Ω z ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀))) →
        (∀ z, ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
            y ⟨w, mem_univ _⟩) z‖ ≤ Ay * layerScale L k Ω z ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀))) →
        ∀ (z : ι → ZMod (towerSize L N K)) (μ' : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
              fun w : (ι → ZMod (towerSize L N K)) × κ ↦ (N₀ *ᵥ (Rℓ *ᵥ x)) ⟨w, mem_univ _⟩)
              (z, μ')‖ ≤
            C * εJ * (Ay + 2 * A') * layerScale L k Ω z ^ (p - 1) *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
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
  obtain ⟨μ₀, hμ₀, H⟩ := exists_rate_norm_grad_mulVec_mulVec_le_of_sub_mul_eq b τ htr hb
    (by omega) ha hΦ hγ hε₁ hC proj hproj p hp (2 * (Fintype.card ι + 1) * L) hR hKQ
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
'Matrix.mul_inv_eq_conjTranspose_sub_of_mul_eq_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_inv_eq_conjTranspose_sub_of_mul_eq_add

/-- info:
'Matrix.mul_conjTranspose_mul_inv_mul_eq_of_landau'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_conjTranspose_mul_inv_mul_eq_of_landau

/-- info:
'Matrix.mulVec_mulVec_eq_mulVec_add_of_sub_mul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mulVec_mulVec_eq_mulVec_add_of_sub_mul_eq

/-- info:
'LatticeGauge.Multiscale.add_mul_pow_two_mul_mul_mul_le_of_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.add_mul_pow_two_mul_mul_mul_le_of_le_one

/-- info:
'LatticeGauge.Multiscale.exists_landau_codiff_inv_mul_gaugeDefect_eq_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_landau_codiff_inv_mul_gaugeDefect_eq_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_torusDiffMatrix_gaugeDefect_conjTranspose_zpow_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_norm_torusDiffMatrix_gaugeDefect_inv_sub_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_torusDiffMatrix_gaugeDefect_inv_sub_zpow_le

/-- info:
'LatticeGauge.Multiscale.exists_rate_norm_grad_mulVec_mulVec_le_of_sub_mul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_rate_norm_grad_mulVec_mulVec_le_of_sub_mul_eq
