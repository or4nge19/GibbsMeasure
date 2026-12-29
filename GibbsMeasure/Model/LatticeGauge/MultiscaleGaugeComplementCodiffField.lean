/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementCodiffLandau

/-!
# The fields `t₁` and `s` of `G` in weighted sup norms

T. Bałaban, CMP 99 (1985), 389. From the operator bounds of `MultiscaleGaugeComplementCodiffLandau`,
this file bounds the fields `t₁ = N₀ (R Dᴴ G₀ r)` and `s = r + 𝒲 t₁` of the print's `G` (below
(3.122), p. 420) in the scale-weighted sup norms. Each class theorem is followed by its instance at
the carrier's objects (an `example`).

* `exists_norm_mulVec_landau_codiff_inv_torusHessian_add_le`: `t₁ = N₀ (R Dᴴ G₀ r)`,
  `X₋₁ → Y₀`;
* `gaugeDefect_eq_mul_mulVec`: the functional form of `𝒲` is the matrix `Δ P`;
* `exists_norm_add_gaugeDefect_landau_codiff_le`: `s = r + 𝒲 t₁`, `X₋₁ → X₋₁`
  (`add_le_one_add_mul_mul_mul_of_le`: its constant).

The readings against the print (domain, hypotheses on the background, averages) are those
of `MultiscaleGaugeComplementCodiff` (AGAINST THE PRINT there).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.42)–(3.49), pp. 397–399, (3.111)–(3.132), pp. 417–422.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- **The functional form of the gauge defect `𝒲 = Δ D Δ′ₐ⁻¹ R` on a field of the sites of `univ` is
the matrix `Δ P`, `P = D_univ (Δ′ₐ_univ)⁻¹ R`** (the companion of
`gaugeDefect_conjTranspose_eq_submatrix_mulVec` for `𝒲` itself; the two forms of the defect of the
pulled form of T. Bałaban, CMP 99 (1985), 389, pp. 418–420, on the whole torus): with `D_univ`,
`Δ′ₐ_univ` the restrictions of `D`, `Δ′ₐ` to the sites of `univ`, for every field `t` on the sites
of `univ`, `(Δ D) (Δ′ₐ⁻¹ (R t))`, with `R t` read on the sites, is `(Δ P) t`. Proof: `(Δ′ₐ_univ)⁻¹`
is the restriction of `Δ′ₐ⁻¹` (`Matrix.inv_submatrix_equiv`) and each reading through the subtype is
a reindexing (`Matrix.submatrix_mulVec_equiv`). Here `Δ′ₐ` is the matrix `G'` of the statement; its
inverse is the operator that the print calls `G′` (p. 394, under (3.25)). -/
theorem gaugeDefect_eq_mul_mulVec {n : ℕ} [NeZero n]
    (Rl Gon : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Hs : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (D : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (Ds P : Matrix (((ι → ZMod n) × ι) × κ)
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (hDs : Ds = D.submatrix id Subtype.val) (hGon : Gon = G'.submatrix Subtype.val Subtype.val)
    (hP : P = Ds * Gon⁻¹ * Rl)
    (t : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ) :
    (Hs * D) *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ t) ⟨q, mem_univ _⟩) =
      (Hs * P) *ᵥ t := by
  have hinv : Gon⁻¹ = G'⁻¹.submatrix Subtype.val Subtype.val := by
    rw [hGon]
    exact inv_submatrix_equiv G' (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
      (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
  have hG1 : Gon⁻¹ *ᵥ (Rl *ᵥ t) =
      fun y ↦ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ t) ⟨q, mem_univ _⟩) y.1 := by
    rw [hinv]
    exact submatrix_mulVec_equiv G'⁻¹ (Rl *ᵥ t) Subtype.val
      (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
  have hD1 : Ds *ᵥ (Gon⁻¹ *ᵥ (Rl *ᵥ t)) =
      D *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ t) ⟨q, mem_univ _⟩) := by
    rw [hDs, hG1]
    exact submatrix_mulVec_equiv D _ id
      (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
  rw [hP]
  refine (mulVec_mulVec _ Hs D).symm.trans ?_
  rw [← hD1]
  simp only [mulVec_mulVec, Matrix.mul_assoc]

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

open scoped Matrix.Norms.L2Operator in
/-- **The field `t₁ = N₀ (R Dᴴ G₀ r)` for a uniformly averaging frame and rows in the class,
`X₋₁ → Y₀`, at every small enough rate, with the constants chosen before the plaquette constant and
the current constant** (`N₀` every two-sided inverse of `R - Θ₀` on the range of `R`; the field
`N₀ (R Dᴴ (T⁻¹ r))` of `inv_gaugeComplementHessian_add_mulVec_eq`, T. Bałaban, CMP 99 (1985), 389,
below (3.122), p. 420): for `Φ` uniformly averaging at `Ad`, `L ≥ 2`, `a > 0`, `R ≥ 2` and `K_Q ≥ 0`
there is `μ₀ > 0` such that for every `0 < μ ≤ μ₀` there are `C ≥ 0`, `ε_* > 0`, `ϱ_*`, `q₀ > 0` and
`ν_*`, bound before the volume, the depth, the geometry, the separation, the background and the
rows, with: for every order, contour choice and `Qb` in `IsLevelBondRows` at the kernel of `Φ`, `R`,
`|q| ≤ q₀` and `K_Q`, at every background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current
at most `ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_*`, for every two-sided `N₀`, every `1`-form with
`‖r(x, ν)‖ ≤ B ℓ(x)⁻¹ e^{-(μ/256) D(x, c₀)}` has
`‖(N₀ R Dᴴ T⁻¹ r)(z)‖ ≤ C B ℓ(z)⁰ e^{-(μ/256) D(z, c₀)}`. Proof:
`exists_norm_landau_codiff_inv_torusHessian_add_le_zpow` at `q = -1` and
`exists_rate_norm_mulVec_mulVec_le_two_mul_of_sub_mul_eq` at `p = 0`, at the smaller of the two
largest rates. -/
theorem exists_norm_mulVec_landau_codiff_inv_torusHessian_add_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (R : ℕ) (hR : 2 ≤ R) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < εs ∧ 0 < q₀ ∧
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
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (r : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (B : ℝ),
        (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField r l‖ ≤
          B * layerScale L k Ω l.1 ^ (-1 : ℤ) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
        ∀ z : ι → ZMod (towerSize L N K),
        ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
            (N₀ *ᵥ (Rℓ *ᵥ (Dᴴ *ᵥ (T⁻¹ *ᵥ r)))) ⟨w, mem_univ _⟩) z‖ ≤
          C * B * layerScale L k Ω z ^ (0 : ℤ) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  obtain ⟨μb, hμb, Hb⟩ := exists_norm_landau_codiff_inv_torusHessian_add_le_zpow b τ htr hb hL
    ha hΦ hγ hε₁ hC₀ (-1) (by decide) R hR hKQ
  obtain ⟨μ1, hμ1, H1⟩ := exists_rate_norm_mulVec_mulVec_le_two_mul_of_sub_mul_eq b τ htr hb hL ha
    hΦ hγ hε₁ hC₀ proj hproj 0 (by decide) R hR hKQ
  refine ⟨min μb μ1, lt_min hμb hμ1, fun μ hμ hμμ ↦ ?_⟩
  obtain ⟨Cb, εb, ϱb, qb, νb, hCb, hεb, hqb, Hb'⟩ := Hb μ hμ (hμμ.trans (min_le_left _ _))
  obtain ⟨ε1, ϱ1, q1, ν1, hε1, hq1, H1'⟩ := H1 μ hμ (hμμ.trans (min_le_right _ _))
  refine ⟨2 * Cb, min εb ε1, max ϱb ϱ1, min qb q1, max νb ν1, by positivity, lt_min hεb hε1,
    lt_min hqb hq1, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hε hW εJ hεJ0 hεJ hJ
      q hq Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT N₀ h₁ h₂ c₀ r B hr z ↦ ?_⟩
  have hbB := Hb' N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ
    ((le_max_left _ _).trans hϱ) hsep o ho ho' F hF W ε hε0 (hε.trans (min_le_left _ _)) hW q
    (hq.trans (min_le_left _ _)) Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ T hT c₀ r B hr
  have hs : ∀ y : ι → ZMod (towerSize L N K),
      ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          (Rℓ *ᵥ (Dᴴ *ᵥ (T⁻¹ *ᵥ r))) ⟨w, mem_univ _⟩) y‖ ≤
        Cb * B * layerScale L k Ω y ^ (0 : ℤ) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀)) :=
    fun y ↦ (hbB y).trans_eq (by norm_num)
  have h := H1' N K k Ω hgeom hkK ((le_max_right _ _).trans hN) ϱ ((le_max_right _ _).trans hϱ)
    hsep o ho ho' F hF W ε hε0 (hε.trans (min_le_right _ _)) hW εJ hεJ0
    (hεJ.trans (min_le_right _ _)) hJ q (hq.trans (min_le_right _ _)) Qb hQb Wb hWb Q' hQ' D hD Rℓ
        hRℓ P hP T hT N₀ h₁ h₂ c₀ (Dᴴ *ᵥ (T⁻¹ *ᵥ r)) (Cb * B) hs z
  exact h.trans_eq (by ring)

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of `exists_norm_mulVec_landau_codiff_inv_torusHessian_add_le`. -/
example [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < εs ∧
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
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (r : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (B : ℝ),
        (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField r l‖ ≤
          B * layerScale L k Ω l.1 ^ (-1 : ℤ) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
        ∀ z : ι → ZMod (towerSize L N K),
        ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
            (N₀ *ᵥ (Rℓ *ᵥ (Dᴴ *ᵥ (T⁻¹ *ᵥ r)))) ⟨w, mem_univ _⟩) z‖ ≤
          C * B * layerScale L k Ω z ^ (0 : ℤ) *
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
  obtain ⟨μ₀, hμ₀, H⟩ := exists_norm_mulVec_landau_codiff_inv_torusHessian_add_le b τ htr hb
    (by omega) ha hΦ hγ hε₁ hC proj hproj (2 * (Fintype.card ι + 1) * L) hR hKQ
  refine ⟨μ₀, hμ₀, fun μ hμ hμμ ↦ ?_⟩
  obtain ⟨C, εs, ϱs, q₀, νs, hC₀', hεs, hq₀, H'⟩ := H μ hμ hμμ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨C, min εs α₁, max ϱs ϱ₂, νs + ν₁, hC₀', lt_min hεs hα₁, fun N K _ k Ω hgeom hkK hN ϱ hϱ
      hsep W ε hε0 hεm hW εJ hεJ0 hεJm hJ Qb hQb ↦ ?_⟩
  exact H' N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hεm.trans (min_le_left _ _)) hW εJ hεJ0
    (hεJm.trans (min_le_left _ _)) hJ q₀
    (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

/-- **A field and its correction of relative size `C_W ε_J C`, at `ε_J ≤ ε_*`**: for reals with
`n₁ ≤ B l e`, `n₂ ≤ C_W ε_J (C B) l e`, `0 ≤ n₁`, `l, e > 0`, `C_W, C ≥ 0` and `ε_J ≤ ε_*`,
`n₁ + n₂ ≤ (1 + C_W ε_* C) B l e` (`B ≥ 0` from `0 ≤ n₁ ≤ B l e`). -/
theorem add_le_one_add_mul_mul_mul_of_le {n₁ n₂ B l e CW εJ εs C : ℝ} (h₁ : n₁ ≤ B * l * e)
    (h₂ : n₂ ≤ CW * εJ * (C * B) * l * e) (hn₁ : 0 ≤ n₁) (hl : 0 < l) (he : 0 < e)
    (hCW : 0 ≤ CW) (hC : 0 ≤ C) (hεJ : εJ ≤ εs) : n₁ + n₂ ≤ (1 + CW * εs * C) * B * l * e := by
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left (hn₁.trans h₁) he) hl
  calc n₁ + n₂ ≤ B * l * e + CW * εJ * (C * B) * l * e := add_le_add h₁ h₂
    _ = (1 + CW * εJ * C) * B * l * e := by ring
    _ ≤ (1 + CW * εs * C) * B * l * e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεJ hCW) hC))
        hB) hl.le) he.le

open scoped Matrix.Norms.L2Operator in
/-- **The field `s = r + 𝒲 N₀ R Dᴴ G₀ r` for a uniformly averaging frame and rows in the class,
`X₋₁ → X₋₁`, at every small enough rate, with the constants chosen before the plaquette constant and
the current constant** (the source of the term `G₀ s` of `inv_gaugeComplementHessian_add_mulVec_eq`,
T. Bałaban, CMP 99 (1985), 389, below (3.122), p. 420; `𝒲 = Δ P`, `P = D G′ R`, `N₀` every two-sided
inverse of `R - Θ₀` on the range of `R`): for `Φ` uniformly averaging at `Ad`, `L ≥ 2`, `a > 0`,
`R ≥ 2` and `K_Q ≥ 0` there is `μ₀ > 0` such that for every `0 < μ ≤ μ₀` there are `C ≥ 0`,
`ε_* > 0`, `ϱ_*`, `q₀ > 0` and `ν_*`, bound before the volume, the depth, the geometry, the
separation, the background and the rows, with: for every order, contour choice and `Qb` in
`IsLevelBondRows` at the kernel of `Φ`, `R`, `|q| ≤ q₀` and `K_Q`, at every background with
`‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_*`, for every
two-sided `N₀`, every `1`-form with `‖r(x, ν)‖ ≤ B ℓ(x)⁻¹ e^{-(μ/256) D(x, c₀)}` has
`‖(r + 𝒲 N₀ R Dᴴ T⁻¹ r)(x, ν)‖ ≤ C B ℓ(x)⁻¹ e^{-(μ/256) D(x, c₀)}`. Proof: `t₁ = N₀ R Dᴴ T⁻¹ r` in
`Y₀` (`exists_norm_mulVec_landau_codiff_inv_torusHessian_add_le`), `𝒲 : Y₀ → X₋₁`
(`IsUniformAveragingFrame.exists_norm_gaugeDefect_zpow_le` at `p = 0`, read on `Δ P` by
`gaugeDefect_eq_mul_mulVec`), at the smaller of the two largest rates; `C = 1 + C_W ε_* C₁`
(`add_le_one_add_mul_mul_mul_of_le`). -/
theorem exists_norm_add_gaugeDefect_landau_codiff_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (R : ℕ) (hR : 2 ≤ R) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < εs ∧ 0 < q₀ ∧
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
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (r : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (B : ℝ),
        (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField r l‖ ≤
          B * layerScale L k Ω l.1 ^ (-1 : ℤ) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
        ∀ (z : ι → ZMod (towerSize L N K)) (μ' : ι),
        ‖euclideanField (r + (torusHessianMatrix b τᵣ W * P) *ᵥ
            (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r)))) (z, μ')‖ ≤
          C * B * layerScale L k Ω z ^ (-1 : ℤ) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  have hτs : ∀ x : A, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star x)).re =
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  obtain ⟨μ1, hμ1, H1⟩ := exists_norm_mulVec_landau_codiff_inv_torusHessian_add_le b τ htr hb hL ha
    hΦ hγ hε₁ hC₀ proj hproj R hR hKQ
  obtain ⟨CW, lamW, ϱW, εW, νW, hCW, hlamW, hεW, HW⟩ :=
    hΦ.exists_norm_gaugeDefect_zpow_le b (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj
      hproj hγ hε₁ hC₀ hL ha 0
  refine ⟨min μ1 (256 * lamW), lt_min hμ1 (by positivity), fun μ hμ hμμ ↦ ?_⟩
  obtain ⟨C1, ε1, ϱ1, q1, ν1, hC1, hε1, hq1, H1'⟩ := H1 μ hμ (hμμ.trans (min_le_left _ _))
  refine ⟨1 + CW * min ε1 εW * C1, min ε1 εW, max ϱ1 ϱW, q1, max (max ν1 νW) M₀,
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg hCW (le_min hε1.le hεW.le)) hC1),
    lt_min hε1 hεW, hq1, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hε hW εJ hεJ0
      hεJ hJ q hq Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT N₀ h₁ h₂ c₀ r B hr z μ' ↦ ?_⟩
  have ht := H1' N K k Ω hgeom hkK ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) ϱ
    ((le_max_left _ _).trans hϱ) hsep o ho ho' F hF W ε hε0 (hε.trans (min_le_left _ _)) hW εJ
    hεJ0 (hεJ.trans (min_le_left _ _)) hJ q hq Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT N₀ h₁ h₂
        c₀ r B hr
  have hlam : μ / 8 / 32 ≤ lamW := by
    have h := hμμ.trans (min_le_right _ _)
    linarith only [h]
  subst hQ' hRℓ
  have hWt := HW N K k Ω hgeom hkK (((le_max_right _ _).trans hN).trans
      (le_mul_of_one_le_left (Nat.zero_le N) (by omega)))
    ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
    (fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans hϱ) (pow_nonneg (Nat.cast_nonneg L) j)) (hsep j hj hjk x hx y hy))
    o ho ho' F hF W ε hε0 (hε.trans (min_le_right _ _)) hW εJ hεJ0 hJ (μ / 8 / 32) (by positivity)
        hlam c₀ _
    (C1 * B) ht z μ'
  have hbr := gaugeDefect_eq_mul_mulVec
    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
      (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)
    (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
      (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)
    (multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
      (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)
    (torusHessianMatrix b τᵣ W) (torusDiffMatrix (fun l ↦ 𝒜 (W l))) D P hD rfl hP
    (N₀ *ᵥ (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
      (fun c z ↦ Φ N K F W (layer k Ω c) z)) a *ᵥ (Dᴴ *ᵥ (T⁻¹ *ᵥ r))))
  have h₁' : ‖euclideanField r (z, μ')‖ ≤ B * layerScale L k Ω z ^ (-1 : ℤ) *
      Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := hr (z, μ')
  have h₂' := hWt.trans_eq (by rw [zero_sub])
  rw [← mulVec_mulVec (T⁻¹ *ᵥ r) _ Dᴴ, euclideanField_add, ← hbr]
  exact (norm_add_le _ _).trans (add_le_one_add_mul_mul_mul_of_le h₁' h₂' (norm_nonneg _)
    (_root_.zpow_pos (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le z) _) (Real.exp_pos _) hCW
    hC1 hεJ)

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of `exists_norm_add_gaugeDefect_landau_codiff_le`. -/
example [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < εs ∧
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
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (r : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (B : ℝ),
        (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField r l‖ ≤
          B * layerScale L k Ω l.1 ^ (-1 : ℤ) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
        ∀ (z : ι → ZMod (towerSize L N K)) (μ' : ι),
        ‖euclideanField (r + (torusHessianMatrix b τᵣ W * P) *ᵥ
            (N₀ *ᵥ ((Rℓ * Dᴴ) *ᵥ (T⁻¹ *ᵥ r)))) (z, μ')‖ ≤
          C * B * layerScale L k Ω z ^ (-1 : ℤ) *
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
  obtain ⟨μ₀, hμ₀, H⟩ := exists_norm_add_gaugeDefect_landau_codiff_le b τ htr hb
    (by omega) ha hΦ hγ hε₁ hC proj hproj (2 * (Fintype.card ι + 1) * L) hR hKQ
  refine ⟨μ₀, hμ₀, fun μ hμ hμμ ↦ ?_⟩
  obtain ⟨C, εs, ϱs, q₀, νs, hC₀', hεs, hq₀, H'⟩ := H μ hμ hμμ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨C, min εs α₁, max ϱs ϱ₂, νs + ν₁, hC₀', lt_min hεs hα₁, fun N K _ k Ω hgeom hkK hN ϱ hϱ
      hsep W ε hε0 hεm hW εJ hεJ0 hεJm hJ Qb hQb ↦ ?_⟩
  exact H' N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hεm.trans (min_le_left _ _)) hW εJ hεJ0
    (hεJm.trans (min_le_left _ _)) hJ q₀
    (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_mulVec_landau_codiff_inv_torusHessian_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_mulVec_landau_codiff_inv_torusHessian_add_le

/-- info:
'LatticeGauge.Multiscale.gaugeDefect_eq_mul_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.gaugeDefect_eq_mul_mulVec

/-- info:
'LatticeGauge.Multiscale.add_le_one_add_mul_mul_mul_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.add_le_one_add_mul_mul_mul_of_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_add_gaugeDefect_landau_codiff_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_add_gaugeDefect_landau_codiff_le
