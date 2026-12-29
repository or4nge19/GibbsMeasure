/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ConstrainedMinimizerLaplacian

/-!
# The splitting of the Hessian plus the gauge term

T. Bałaban, CMP 102 (1985), 277, (133)–(135), p. 298: `Δ + D R D* = (D*D + D D*) + (Δ' - D P D*)`,
`P = 1 - R`, and `D*D + D D*` acts on each component as the covariant Laplacian `Δ_U` plus a
curvature term `𝒦` of order zero. All links of the torus stand in the place of `Ω₀`, at unit
spacing; `D*D` on `1`-forms is `½ Cᴴ C`; `R` is the Landau projection of an averaging `Q'`; `𝒦` is
the commutator `curvatureTerm` (its entrywise form through the holonomies is not stated).

## Main results

* `half_curl_add_add_torusDiff_landau_mulVec_apply`: the components of the splitting, any `E`.
* `torusHessianMatrix_add_torusDiff_landau_mulVec_apply`: (134)–(135) at the Hessian.
* `norm_euclideanField_curvatureTerm_le_of_zpow`: `𝒦` from the weight `p` to `p - 2`.
* `exists_norm_covariantLaplacian_le_of_hessian_landau_mulVec_eq`: a reduction of the step from
  (133) to `|Δ_{U₀} A₀|_{(-3)} ≤ O(1) C₁ B₃ ε₁`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

/-! ### The splitting on the torus -/

section Splitting

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The splitting (134) of CMP 102 with any matrix `E` in the place of `Δ'`: for every unitary
field `U`, averaging `Q'` and coupling `a`,
`(½ Cᴴ C + E) + X R Xᴴ = (½ Cᴴ C + D Dᴴ) + (E - X (1 - R) Xᴴ)`, since `X Xᴴ = D Dᴴ`. -/
theorem half_curl_add_add_torusDiff_landau_eq
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    (E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) :
    ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
        covariantCurlMatrix (Pi.single · 1) U) + E +
      (torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) *
        multiscaleLandauProjection univ L k Ω U Q' a *
        ((torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ))ᴴ =
    ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
        covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
      (E - (torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) *
        (1 - multiscaleLandauProjection univ L k Ω U Q' a) *
        ((torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ))ᴴ) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, submatrix_val_univ_mul_conjTranspose]
  abel

/-- The components of the splitting with any `E`: `(((½ Cᴴ C + E) + X R Xᴴ) v)((x, ν), i)` is
`(Dᴴ D v_ν)(x, i) + (𝒦 v)_ν(x, i) + ((E - X (1 - R) Xᴴ) v)((x, ν), i)`, by the Weitzenböck
formula `half_curl_add_diff_mulVec_apply`. -/
theorem half_curl_add_add_torusDiff_landau_mulVec_apply
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    (E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι) (i : κ) :
    ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
        covariantCurlMatrix (Pi.single · 1) U) + E +
      (torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) *
        multiscaleLandauProjection univ L k Ω U Q' a *
        ((torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ))ᴴ) *ᵥ v) ((x, ν), i) =
      (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ fun r ↦ v ((r.1, ν), r.2)) (x, i) +
        curvatureTerm (Pi.single · 1) U (fun μ r ↦ v ((r.1, μ), r.2)) ν (x, i) +
        ((E - (torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ) *
          (1 - multiscaleLandauProjection univ L k Ω U Q' a) *
          ((torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ))ᴴ) *ᵥ v) ((x, ν), i) := by
  rw [half_curl_add_add_torusDiff_landau_eq, add_mulVec, Pi.add_apply,
    half_curl_add_diff_mulVec_apply]

end Splitting

/-! ### The curvature term in the weighted norms -/

section Curvature

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- The curvature term from the weight `p` to `p - 2` (one geometry): on a geometry separated at
`ϱ > 1`, if the plaquettes of `U` are within `κ₀ ℓ(p)⁻²` of `1` and
`‖u(y, μ)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}`, then
`‖(𝒦 u)_ν(x)‖ ≤ d c_p c_{p-2} κ₀ A ℓ(x)^{p-2} e^{-λ D(x, c₀)}`, `c_q = L^{|q|} e^{|q| θ + λ}`,
`θ = log L / (ϱ - 1)`. -/
theorem norm_euclideanField_curvatureTerm_le_of_zpow (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ pl : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U pl :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        κ₀ / layerScale L k Ω pl.site ^ 2)
    (p : ℤ) {lam A : ℝ} (hlam : 0 ≤ lam) (hA : 0 ≤ A) (c₀ : ι → ZMod n)
    (u : ((ι → ZMod n) × ι) × κ → ℂ)
    (hu : ∀ (y : ι → ZMod n) (μ : ι), ‖euclideanField u (y, μ)‖ ≤
      A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField (curvatureTerm (Pi.single · 1) U (fun μ r ↦ u ((r.1, μ), r.2)) ν) x‖ ≤
      Fintype.card ι *
        ((L : ℝ) ^ p.natAbs * Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam)) *
        ((L : ℝ) ^ (p - 2).natAbs * Real.exp ((p - 2).natAbs * (Real.log L / (ϱ - 1)) + lam)) *
        κ₀ * A * layerScale L k Ω x ^ (p - 2) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hterm : ∀ μ : ι,
      ‖((squareHolonomy (Pi.single · 1) U (x - Pi.single μ 1) μ ν :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ *
        ‖euclideanField (fun r : (ι → ZMod n) × κ ↦ u ((r.1, μ), r.2))
          (x + Pi.single ν 1 - Pi.single μ 1)‖ ≤
      ((L : ℝ) ^ p.natAbs * Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam)) *
        ((L : ℝ) ^ (p - 2).natAbs * Real.exp ((p - 2).natAbs * (Real.log L / (ϱ - 1)) + lam)) *
        κ₀ * A * layerScale L k Ω x ^ (p - 2) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
    intro μ
    have hℓ := layerScale_pos (k := k) (Ω := Ω) hL1 (x - Pi.single μ 1)
    have hsq : ‖((squareHolonomy (Pi.single · 1) U (x - Pi.single μ 1) μ ν :
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        κ₀ / layerScale L k Ω (x - Pi.single μ 1) ^ 2 := by
      by_cases hμν : μ = ν
      · have h0 : squareHolonomy (Pi.single · 1) U (x - Pi.single μ 1) μ ν = 1 := by
          rw [hμν]
          simp [squareHolonomy]
        rw [h0]
        simpa using div_nonneg hκ₀ (sq_nonneg (layerScale L k Ω (x - Pi.single μ 1)))
      · exact norm_squareHolonomy_sub_one_le_of_site (fun pl hpl ↦ by rw [← hpl]; exact hU pl) hμν
    have hz : x + Pi.single ν 1 - Pi.single μ 1 = x - Pi.single μ 1 + Pi.single ν 1 := by abel
    have h2 := (layerScale_zpow_mul_exp_le_of_add_single hgeom hϱ hsep p hlam c₀
      (x - Pi.single μ 1) ν).1
    rw [← hz] at h2
    have hv : ‖euclideanField (fun r : (ι → ZMod n) × κ ↦ u ((r.1, μ), r.2))
        (x + Pi.single ν 1 - Pi.single μ 1)‖ ≤
        A * ((L : ℝ) ^ p.natAbs * Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam) *
          (layerScale L k Ω (x - Pi.single μ 1) ^ p *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (x - Pi.single μ 1) c₀)))) := by
      calc ‖euclideanField (fun r : (ι → ZMod n) × κ ↦ u ((r.1, μ), r.2))
            (x + Pi.single ν 1 - Pi.single μ 1)‖
          = ‖euclideanField u (x + Pi.single ν 1 - Pi.single μ 1, μ)‖ := rfl
        _ ≤ A * layerScale L k Ω (x + Pi.single ν 1 - Pi.single μ 1) ^ p *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (x + Pi.single ν 1 - Pi.single μ 1) c₀)) :=
          hu _ μ
        _ = A * (layerScale L k Ω (x + Pi.single ν 1 - Pi.single μ 1) ^ p *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (x + Pi.single ν 1 - Pi.single μ 1) c₀))) :=
          mul_assoc _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hA
    have h3 := (layerScale_zpow_mul_exp_le_of_add_single hgeom hϱ hsep (p - 2) hlam c₀
      (x - Pi.single μ 1) μ).2
    rw [sub_add_cancel] at h3
    have hzp : layerScale L k Ω (x - Pi.single μ 1) ^ (p - 2) =
        layerScale L k Ω (x - Pi.single μ 1) ^ p / layerScale L k Ω (x - Pi.single μ 1) ^ 2 := by
      rw [zpow_sub₀ hℓ.ne', zpow_two, sq]
    have hc : 0 ≤ (L : ℝ) ^ p.natAbs * Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam) *
        κ₀ * A :=
      mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hL0 _) (Real.exp_pos _).le) hκ₀) hA
    calc _ ≤ κ₀ / layerScale L k Ω (x - Pi.single μ 1) ^ 2 *
          (A * ((L : ℝ) ^ p.natAbs * Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam) *
            (layerScale L k Ω (x - Pi.single μ 1) ^ p *
              Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (x - Pi.single μ 1) c₀))))) :=
          mul_le_mul hsq hv (norm_nonneg _) (div_nonneg hκ₀ (sq_nonneg _))
      _ = (L : ℝ) ^ p.natAbs * Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam) * κ₀ * A *
          (layerScale L k Ω (x - Pi.single μ 1) ^ (p - 2) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (x - Pi.single μ 1) c₀))) := by
          rw [hzp]
          ring
      _ ≤ (L : ℝ) ^ p.natAbs * Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam) * κ₀ * A *
          ((L : ℝ) ^ (p - 2).natAbs *
            Real.exp ((p - 2).natAbs * (Real.log L / (ϱ - 1)) + lam) *
            (layerScale L k Ω x ^ (p - 2) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)))) :=
          mul_le_mul_of_nonneg_left h3 hc
      _ = _ := by ring
  refine (norm_euclideanField_curvatureTerm_le (Pi.single · 1) U
    (fun μ r ↦ u ((r.1, μ), r.2)) ν x).trans
    ((sum_le_sum fun μ _ ↦ hterm μ).trans (le_of_eq ?_))
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

end Curvature

/-! ### At the print's objects -/

section PrintObjects

open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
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

/-- (134) of CMP 102 at the Hessian: `Δ + D R D* = (D*D + D D*) + (Δ' - D P D*)`, `Δ` the
Hessian matrix of the action at `W` (`torusHessianMatrix`), `U = Ad W`, `Δ' = Δ - ½ Cᴴ C`
(`hessianCurlDefect`; T. Bałaban, CMP 99 (1985), 389, (3.10)) and `P = 1 - R`. -/
theorem torusHessianMatrix_add_torusDiff_landau_eq (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) :
    torusHessianMatrix b τᵣ W +
      (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) *
        multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *
        ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ))ᴴ =
    ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l))) +
        torusDiffMatrix (fun l ↦ 𝒜 (W l)) * (torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ +
      (hessianCurlDefect b τ htr hb W - (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) *
        (1 - multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a) *
        ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ))ᴴ) := by
  have hH : torusHessianMatrix b τᵣ W =
      ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l))) +
        hessianCurlDefect b τ htr hb W :=
    (add_sub_cancel _ _).symm
  rw [hH]
  exact half_curl_add_add_torusDiff_landau_eq _ Q' a _

/-- (134)–(135) of CMP 102 at the Hessian: the component `ν` of `(Δ + D R D*) v` is
`(Δ_U v_ν)(x) + (𝒦 v)_ν(x) + ((Δ' - D P D*) v)_ν(x)`, `Δ_U = Dᴴ D` at `U = Ad W`. -/
theorem torusHessianMatrix_add_torusDiff_landau_mulVec_apply (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι) (i : κ) :
    ((torusHessianMatrix b τᵣ W +
      (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) *
        multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *
        ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ))ᴴ) *ᵥ v) ((x, ν), i) =
      (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ
          fun r ↦ v ((r.1, ν), r.2)) (x, i) +
        curvatureTerm (Pi.single · 1) (fun l ↦ 𝒜 (W l)) (fun μ r ↦ v ((r.1, μ), r.2)) ν (x, i) +
        ((hessianCurlDefect b τ htr hb W - (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ) *
          (1 - multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a) *
          ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ))ᴴ) *ᵥ v) ((x, ν), i) := by
  have hH : torusHessianMatrix b τᵣ W =
      ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l))) +
        hessianCurlDefect b τ htr hb W :=
    (add_sub_cancel _ _).symm
  rw [hH]
  exact half_curl_add_add_torusDiff_landau_mulVec_apply _ Q' a _ v x ν i


/-- If `(Δ + D R D*) v = F` ((133)), then for every site `x` and direction `ν`,
`‖(Δ_U v_ν)(x)‖ ≤ ‖F(x, ν)‖ + ‖(𝒦 v)_ν(x)‖ + ‖(Δ' v)(x, ν)‖ + ‖(D P D* v)(x, ν)‖`. -/
theorem norm_covariantLaplacian_le_of_hessian_landau_mulVec_eq (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    {v F : ((ι → ZMod n) × ι) × κ → ℂ}
    (hEq : (torusHessianMatrix b τᵣ W +
      (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) *
        multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *
        ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ))ᴴ) *ᵥ v = F)
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ
        fun r ↦ v ((r.1, ν), r.2)) x‖ ≤
      ‖euclideanField F (x, ν)‖ +
        ‖euclideanField (curvatureTerm (Pi.single · 1) (fun l ↦ 𝒜 (W l))
          (fun μ r ↦ v ((r.1, μ), r.2)) ν) x‖ +
        ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ v) (x, ν)‖ +
        ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ) *
          (1 - multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a) *
          ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ))ᴴ) *ᵥ v) (x, ν)‖ := by
  have hid : euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
      torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun r ↦ v ((r.1, ν), r.2)) x =
      euclideanField F (x, ν) -
        euclideanField (curvatureTerm (Pi.single · 1) (fun l ↦ 𝒜 (W l))
          (fun μ r ↦ v ((r.1, μ), r.2)) ν) x -
        euclideanField (hessianCurlDefect b τ htr hb W *ᵥ v) (x, ν) +
        euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ) *
          (1 - multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a) *
          ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ))ᴴ) *ᵥ v) (x, ν) := by
    ext i
    have h := torusHessianMatrix_add_torusDiff_landau_mulVec_apply b τ htr hb L k Ω W Q' a v x ν i
    rw [hEq, sub_mulVec, Pi.sub_apply] at h
    simp only [euclideanField, PiLp.toLp_apply, PiLp.sub_apply, PiLp.add_apply]
    linear_combination -h
  rw [hid]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)

/-- One geometry, with the bound of `D P D*` as a hypothesis: on a geometry separated at
`ϱ ≥ 4 L`, at plaquettes within `ε ℓ(p)⁻²` of `1` (`0 ≤ ε ≤ ε₁`), if `(Δ + D R D*) v = F` and
`F`, `v`, `D P D* v` are bounded by `B ℓ⁻³`, `B ℓ⁻¹`, `C_P B ℓ⁻³` with decay `e^{-λ D(·, c₀)}`,
`0 ≤ λ ≤ λ₁`, then `‖(Δ_U v_ν)(x)‖ ≤ (1 + K₁ + K₂ + C_P) B ℓ(x)⁻³ e^{-λ D(x, c₀)}`, `K₁` the
constant of `𝒦` and `K₂` that of `Δ'`. -/
theorem norm_covariantLaplacian_le_of_hessian_landau_mulVec_eq_of_decay {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (W : LatticeLink (ι → ZMod n) ι → unitary A) {ε ε₁ : ℝ} (hε : 0 ≤ ε) (hεε₁ : ε ≤ ε₁)
    (hW : ∀ pl : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
        ε / layerScale L k Ω pl.site ^ 2)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) {lam lam₁ B CP : ℝ}
    (hlam : 0 ≤ lam) (hlam₁ : lam ≤ lam₁) (hB : 0 ≤ B) (c₀ : ι → ZMod n)
    {v F : ((ι → ZMod n) × ι) × κ → ℂ}
    (hEq : (torusHessianMatrix b τᵣ W +
      (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) *
        multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *
        ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ))ᴴ) *ᵥ v = F)
    (hF : ∀ y : (ι → ZMod n) × ι, ‖euclideanField F y‖ ≤
      B * layerScale L k Ω y.1 ^ (-3 : ℤ) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y.1 c₀)))
    (hv : ∀ y : (ι → ZMod n) × ι, ‖euclideanField v y‖ ≤
      B * layerScale L k Ω y.1 ^ (-1 : ℤ) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y.1 c₀)))
    (x : ι → ZMod n) (ν : ι)
    (hP : ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) *
        (1 - multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a) *
        ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ))ᴴ) *ᵥ v) (x, ν)‖ ≤
      CP * B * layerScale L k Ω x ^ (-3 : ℤ) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x c₀))) :
    ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
        torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun r ↦ v ((r.1, ν), r.2)) x‖ ≤
      (1 + Fintype.card ι * ((L : ℝ) * Real.exp (Real.log L + lam₁)) *
          ((L : ℝ) ^ 3 * Real.exp (3 * Real.log L + lam₁)) *
          ((4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * ε₁) +
        4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * ε₁ *
          (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
            2 ^ Fintype.card ι))) * ((L : ℝ) * Real.exp (2 * L * (Real.log L + lam₁))) +
        CP) * B * layerScale L k Ω x ^ (-3 : ℤ) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x c₀)) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hϱ1 : 1 < ϱ := by linarith only [hϱ, hL1R]
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1R
  have hθ : Real.log L / (ϱ - 1) ≤ Real.log L := div_le_self hlog (by linarith only [hϱ, hL1R])
  have hε₁ : 0 ≤ ε₁ := hε.trans hεε₁
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hℓE : 0 ≤ B * layerScale L k Ω x ^ (-3 : ℤ) *
      Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x c₀)) :=
    mul_nonneg (mul_nonneg hB (zpow_nonneg (layerScale_pos (by omega) x).le _))
      (Real.exp_pos _).le
  have hℓ3 : layerScale L k Ω x ^ ((-1 : ℤ) - 2) = layerScale L k Ω x ^ (-3 : ℤ) := by
    norm_num
  have e1 : (-1 : ℤ).natAbs = 1 := by decide
  have h1 := norm_covariantLaplacian_le_of_hessian_landau_mulVec_eq b τ htr hb L k Ω W Q' a hEq x ν
  have hFx : ‖euclideanField F (x, ν)‖ ≤ B * layerScale L k Ω x ^ (-3 : ℤ) *
      Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x c₀)) := hF (x, ν)
  have hU : ∀ pl : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ 𝒜 (W l)) pl :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * ε / layerScale L k Ω pl.site ^ 2 :=
    fun pl ↦ norm_plaquetteHolonomy_adjointColour_comp_sub_one_le b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb hW pl
  have hK0 := norm_euclideanField_curvatureTerm_le_of_zpow hgeom hϱ1 hsep (mul_nonneg hcb hε) hU
    (-1) hlam hB c₀ v (fun y μ ↦ hv (y, μ)) x ν
  rw [hℓ3] at hK0
  have hc1 : (L : ℝ) ^ (-1 : ℤ).natAbs *
      Real.exp (((-1 : ℤ).natAbs : ℝ) * (Real.log L / (ϱ - 1)) + lam) ≤
      (L : ℝ) * Real.exp (Real.log L + lam₁) := by
    rw [e1, pow_one, Nat.cast_one, one_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (add_le_add hθ hlam₁)) hL0
  have hc3 : (L : ℝ) ^ ((-1 : ℤ) - 2).natAbs *
      Real.exp ((((-1 : ℤ) - 2).natAbs : ℝ) * (Real.log L / (ϱ - 1)) + lam) ≤
      (L : ℝ) ^ 3 * Real.exp (3 * Real.log L + lam₁) := by
    have e3 : ((-1 : ℤ) - 2).natAbs = 3 := by decide
    rw [e3, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (add_le_add
      (mul_le_mul_of_nonneg_left hθ (by norm_num)) hlam₁)) (pow_nonneg hL0 3)
  have hmK := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hc1
      (Nat.cast_nonneg (Fintype.card ι))) hc3
      (mul_nonneg (pow_nonneg hL0 _) (Real.exp_pos _).le)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hL0 (Real.exp_pos _).le)))
    (mul_le_mul_of_nonneg_left hεε₁ hcb) (mul_nonneg hcb hε)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hL0 (Real.exp_pos _).le))
      (mul_nonneg (pow_nonneg hL0 _) (Real.exp_pos _).le))
  have hK := hK0.trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right hmK hℓE))
  have hD0 : ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ v) (x, ν)‖ ≤
      4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * ε *
        (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
          2 ^ Fintype.card ι))) *
        ((L : ℝ) ^ (-1 : ℤ).natAbs *
          Real.exp (2 * L * ((-1 : ℤ).natAbs * Real.log L + lam))) * B *
        layerScale L k Ω x ^ ((-1 : ℤ) - 2) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x c₀)) :=
    norm_euclideanField_hessianCurlDefect_mulVec_le_of_decay b τ htr hb hgeom hϱ hsep W hε hW
      (-1) hlam hB c₀ v hv (x, ν)
  rw [hℓ3] at hD0
  have hcD : (L : ℝ) ^ (-1 : ℤ).natAbs *
      Real.exp (2 * L * ((-1 : ℤ).natAbs * Real.log L + lam)) ≤
      (L : ℝ) * Real.exp (2 * L * (Real.log L + lam₁)) := by
    rw [e1, pow_one, Nat.cast_one, one_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (add_le_add_right hlam₁ _) (by positivity))) hL0
  have hP0 : (0 : ℝ) ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) := by
    positivity
  have hPκ : (0 : ℝ) ≤ Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
      2 ^ Fintype.card ι)) := by
    positivity
  have hmD := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεε₁ hP0) hPκ)
    hcD (mul_nonneg (pow_nonneg hL0 _) (Real.exp_pos _).le)
    (mul_nonneg (mul_nonneg hP0 hε₁) hPκ)
  have hD := hD0.trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right hmD hℓE))
  refine h1.trans ((add_le_add (add_le_add (add_le_add hFx hK) hD) hP).trans (le_of_eq ?_))
  ring

/-- A REDUCTION of the step from (133) to `|Δ_{U₀} A₀|_{(-3)} ≤ O(1) C₁ B₃ ε₁` (CMP 102, p. 298)
to the equation (133) and the weighted bounds of its right-hand side and of `A₀`, which are
hypotheses here; the averages (3.15) are the carrier's tower block-sum averages and the regularity
(14) is read at the plaquettes, `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`. For `L ≥ 2`, `a > 0` there are `C`,
`λ₀`, `ε_*`, `ϱ_*`, `ν_*`, fixed before the volume, the depth, the geometry and the background,
such that `(Δ + D R D*) v = F` with `F`, `v`, `D_U v` bounded by `B ℓ⁻³`, `B ℓ⁻¹`, `B ℓ⁻²` (decay
`e^{-λ D(·, c₀)}`, `λ ≤ λ₀`, `ε ≤ ε_*`) gives `‖(Δ_U v_ν)(x)‖ ≤ C B ℓ(x)⁻³ e^{-λ D(x, c₀)}`. -/
theorem exists_norm_covariantLaplacian_le_of_hessian_landau_mulVec_eq [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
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
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (v F : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ),
      (torusHessianMatrix b τᵣ W +
        (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {z : (ι → ZMod (towerSize L N K)) × κ //
              z.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} →
              (ι → ZMod (towerSize L N K)) × κ) *
          multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *
          ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {z : (ι → ZMod (towerSize L N K)) × κ //
              z.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} →
              (ι → ZMod (towerSize L N K)) × κ))ᴴ) *ᵥ v = F →
      ∀ B : ℝ, 0 ≤ B →
      (∀ y : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField F y‖ ≤
        B * layerScale L k Ω y.1 ^ (-3 : ℤ) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y.1 c₀))) →
      (∀ y : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField v y‖ ≤
        B * layerScale L k Ω y.1 ^ (-1 : ℤ) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y.1 c₀))) →
      (∀ (y : ι → ZMod (towerSize L N K)) (ν μ : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦ v ((s.1, ν), s.2))
          (y, μ)‖ ≤ B * layerScale L k Ω y ^ (-2 : ℤ) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
            torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun r ↦ v ((r.1, ν), r.2)) x‖ ≤
          C * B * layerScale L k Ω x ^ (-3 : ℤ) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  obtain ⟨C₂, lam₀, εs, ϱs, νs, hC₂, hlam₀, hεs, HP⟩ :=
    exists_norm_torusDiff_one_sub_landau_conjTranspose_mulVec_le_of_grad b τ htr hb
      (ι := ι) (κ := κ) hL ha (-2)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hP0 : (0 : ℝ) ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) := by
    positivity
  have hPκ : (0 : ℝ) ≤ Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
      2 ^ Fintype.card ι)) := by
    positivity
  have hK₁ : 0 ≤ Fintype.card ι * ((L : ℝ) * Real.exp (Real.log L + lam₀)) *
      ((L : ℝ) ^ 3 * Real.exp (3 * Real.log L + lam₀)) *
      ((4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * εs) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hL0 (Real.exp_pos _).le))
      (mul_nonneg (pow_nonneg hL0 _) (Real.exp_pos _).le)) (mul_nonneg hcb hεs.le)
  have hK₂ : 0 ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * εs *
      (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))) * ((L : ℝ) * Real.exp (2 * L * (Real.log L + lam₀))) :=
    mul_nonneg (mul_nonneg (mul_nonneg hP0 hεs.le) hPκ) (mul_nonneg hL0 (Real.exp_pos _).le)
  refine ⟨1 + Fintype.card ι * ((L : ℝ) * Real.exp (Real.log L + lam₀)) *
      ((L : ℝ) ^ 3 * Real.exp (3 * Real.log L + lam₀)) *
      ((4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * εs) +
    4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * εs *
      (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))) * ((L : ℝ) * Real.exp (2 * L * (Real.log L + lam₀))) + C₂,
    lam₀, εs, max ϱs (4 * L), νs,
    add_nonneg (add_nonneg (add_nonneg zero_le_one hK₁) hK₂) hC₂, hlam₀, hεs,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW lam hlam hlamle c₀ v F hEq B hB hF hv hDv
      x ν ↦ ?_⟩
  have hP := HP N K k Ω hgeom hkK hN ϱ ((le_max_left _ _).trans hϱ) hsep W ε hε0 hε hW lam hlam
    hlamle c₀ v B hB hDv x ν
  rw [show ((-2 : ℤ) - 1) = -3 by norm_num] at hP
  exact norm_covariantLaplacian_le_of_hessian_landau_mulVec_eq_of_decay b τ htr hb hgeom
    ((le_max_right _ _).trans hϱ) hsep W hε0 hε hW _ a hlam hlamle hB c₀ hEq hF hv x ν hP

end PrintObjects

end LatticeGauge.Multiscale

/-- info: 'LatticeGauge.Multiscale.half_curl_add_add_torusDiff_landau_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.half_curl_add_add_torusDiff_landau_eq

/-- info: 'LatticeGauge.Multiscale.half_curl_add_add_torusDiff_landau_mulVec_apply' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.half_curl_add_add_torusDiff_landau_mulVec_apply

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_curvatureTerm_le_of_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_curvatureTerm_le_of_zpow

/-- info: 'LatticeGauge.Multiscale.torusHessianMatrix_add_torusDiff_landau_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.torusHessianMatrix_add_torusDiff_landau_eq

/-- info: 'LatticeGauge.Multiscale.torusHessianMatrix_add_torusDiff_landau_mulVec_apply' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.torusHessianMatrix_add_torusDiff_landau_mulVec_apply

/-- info:
'LatticeGauge.Multiscale.norm_covariantLaplacian_le_of_hessian_landau_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_covariantLaplacian_le_of_hessian_landau_mulVec_eq

/-- info:
'LatticeGauge.Multiscale.norm_covariantLaplacian_le_of_hessian_landau_mulVec_eq_of_decay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_covariantLaplacian_le_of_hessian_landau_mulVec_eq_of_decay

/-- info:
'LatticeGauge.Multiscale.exists_norm_covariantLaplacian_le_of_hessian_landau_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_covariantLaplacian_le_of_hessian_landau_mulVec_eq
