/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeDefectPointwise
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenGradientHolder

/-!
# Divergences, cut transported differences and cell sums for the pulled Green operator

On the torus `(ℤ/n)^ι` the adjoint `Dᴴ` of the covariant difference (the covariant divergence of a
`1`-form `w`) reads, at a site `x`, the incoming transported value `U(x - e_μ, μ)* w(x - e_μ, μ)`
minus the outgoing value `w(x, μ)` of each direction
(`euclideanField_conjTranspose_covariantDiffMatrix_mulVec`). Each of these differences is the
covariant difference of the component `w_μ(y) = w(y, μ)` along the link `(x - e_μ, μ)`,
transported back by a unitary. Hence the divergence is bounded by the covariant differences of the
components, and no value of `w` enters.

* `norm_euclideanField_conjTranspose_torusDiffMatrix_mulVec_le_sum`:
  `‖(Dᴴ w)(x)‖ ≤ ∑_μ ‖(D w_μ)(x - e_μ, μ)‖` for every unitary gauge field.
* `norm_euclideanField_conjTranspose_torusDiffMatrix_le_of_covariantDiff`: on a multiscale
  geometry separated at `ϱ > 1`, if `‖(D w_μ)(x, μ)‖ ≤ A ℓ(x)^p e^{-λ D(x, c₀)}` for every site
  and direction, then `‖(Dᴴ w)(y)‖ ≤ d L^{|p|} e^{|p| θ + λ} A ℓ(y)^p e^{-λ D(y, c₀)}`,
  `θ = log L / (ϱ - 1)`, `d = |ι|`, for every integer `p`
  (`layerScale_zpow_mul_exp_le_of_add_single`).
* `norm_projection_conjTranspose_torusDiffMatrix_le_of_covariantDiff`: the
  same for `R Dᴴ w`, with the factor `1 + C_P`, for a matrix `R` on the site fields of the whole
  torus with `1 - R : Y_p → Y_p` at the norm `C_P` (the form of the bounds of the complement of
  the Landau projection, `norm_one_sub_multiscaleLandauProjection_zpow_le`).

At `p = 0` the premise is the weight of the covariant differences of `G r` for the Green operator
`G` of the `1`-forms and a source `r` of `X₋₁`: the class bounds
`IsUniformAveragingFrame.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows` at `p = -1`
give the values of `G r` with `ℓ^1` and its covariant differences with `ℓ^0`, in the cell-corner
weights; their conversion to the site weights and the composition are not stated here.

* `norm_apply_smul_sub_le_of_forall_cell_zpow`: a cut transported difference
  `P (ζ(x') V f (x')) - ζ(x) V f (x)` of a linear map `V` with cell bounds `K e^{-δ ρ_c(y)} m₀`
  has, at a source of `Y_p`, the bound
  `K L^{|p|} e^{(2λ + b) d} S(d, L, b) A ℓ(y)^p e^{-λ D(y, c₀)}`
  (`norm_apply_le_of_forall_cell_zpow` at one point).
* `exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow`: the transported Hölder bound of
  the cut covariant gradient of the scalar Green operator at a cell kernel
  (`exists_norm_pathHolonomy_smul_covariantDiff_inv_multiscaleOperator_sub_le`) at the sources of
  `Y_p`, with the factor `ℓ(y)^{p+1-β}` (the derivative-source inputs `A t` of the pulled Green
  operator at `p = 0`).
* `exists_norm_pathHolonomy_smul_covariantDiff_inv_projection_sub_le_zpow`: the same for the
  gauge directions `D G′ R t` at the sources `t` of `Y_p`, for a matrix `R` with `1 - R : Y_p → Y_p`
  (the terms `A t` of the pulled Green operator, `A = D G′ R`), with the factor `1 + C_P`.
* `norm_pathHolonomy_apply_sub_le_length_mul`: `‖T_w v(x_w) - v(x)‖ ≤ |w| D` when every covariant
  difference of `v` is at most `D`.
* `norm_pathHolonomy_smul_sub_le_of_le_of_covariantDiff`: the transported Hölder bound
  `(Z_β + Z) (2 V / s + D) s^{1-β} |w|^β` of a cut field `ζ v` from the values `V` of `v` on the
  support of `ζ` and its covariant differences `D` (the terms `G r` of the pulled Green operator
  with `r` in `X₋₁`, whose values have weight `1` and covariant differences weight `0`).
* `norm_pathHolonomy_apply_sub_le_length_mul_of_torusDist_le`,
  `norm_pathHolonomy_smul_sub_le_of_le_of_covariantDiff_of_torusDist_le`: the same with the
  covariant differences bounded only near the start of the path, resp. near the support of `ζ`
  (a decay of the differences away from the observation site is kept).

An `example` at the end gives the premises of
`exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow` jointly at a curved background at its
own constants (depth `1`, `p = 0`, `λ = 0`), and of
`exists_norm_pathHolonomy_smul_covariantDiff_inv_projection_sub_le_zpow` at `R = 1`; another
gives the premises of
`norm_projection_conjTranspose_torusDiffMatrix_le_of_covariantDiff` jointly for every gauge field
on the torus of side `L` with the geometry of depth `1` (premise satisfiability only).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-! ### The divergence from the covariant differences -/

section Divergence

/-- **The covariant divergence of a `1`-form is bounded by the covariant differences of its
components**: for every unitary gauge field `U` on the torus and every `1`-form `w`,
`‖(Dᴴ w)(x)‖ ≤ ∑_μ ‖(D w_μ)(x - e_μ, μ)‖`, `w_μ(y) = w(y, μ)`. The term of the direction `μ` in
`euclideanField_conjTranspose_covariantDiffMatrix_mulVec` is
`U(x - e_μ, μ)* w(x - e_μ, μ) - w(x, μ) = -U(x - e_μ, μ)* (D w_μ)(x - e_μ, μ)`, and the adjoint of
a unitary has norm at most `1`. -/
theorem norm_euclideanField_conjTranspose_torusDiffMatrix_mulVec_le_sum
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) :
    ‖euclideanField ((torusDiffMatrix U)ᴴ *ᵥ w) x‖ ≤
      ∑ μ, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ w ((s.1, μ), s.2))
        (x - Pi.single μ 1, μ)‖ := by
  rw [euclideanField_conjTranspose_covariantDiffMatrix_mulVec]
  refine (norm_sum_le _ _).trans (sum_le_sum fun μ _ ↦ ?_)
  rw [euclideanField_covariantDiffMatrix_mulVec, sub_add_cancel]
  have e1 : euclideanField (fun s : (ι → ZMod n) × κ ↦ w ((s.1, μ), s.2)) x =
      euclideanField w (x, μ) := rfl
  have e2 : euclideanField (fun s : (ι → ZMod n) × κ ↦ w ((s.1, μ), s.2)) (x - Pi.single μ 1) =
      euclideanField w (x - Pi.single μ 1, μ) := rfl
  rw [e1, e2]
  set V := (U ⟨x - Pi.single μ 1, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) with hV
  have hVV : star V * V = 1 := Unitary.star_mul_self_of_mem (U ⟨x - Pi.single μ 1, μ⟩).2
  have hb : star V (V (euclideanField w (x, μ))) = euclideanField w (x, μ) := by
    have h := DFunLike.congr_fun hVV (euclideanField w (x, μ))
    exact h
  have heq : star V (euclideanField w (x - Pi.single μ 1, μ)) - euclideanField w (x, μ) =
      -(star V (V (euclideanField w (x, μ)) - euclideanField w (x - Pi.single μ 1, μ))) := by
    rw [map_sub, hb]
    abel
  have hs1 : ‖star V‖ ≤ 1 := by
    refine (_root_.norm_star V).le.trans ?_
    rcases subsingleton_or_nontrivial (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) with hA | hA
    · rw [Subsingleton.elim V 0, norm_zero]
      exact zero_le_one
    · exact (CStarRing.norm_coe_unitary (U ⟨x - Pi.single μ 1, μ⟩)).le
  rw [heq, norm_neg]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hs1)

/-- **The covariant divergence in the weighted sup norms, from the covariant differences**: on a
multiscale geometry separated at `ϱ > 1`, for every unitary gauge field `U`, integer `p`, rate
`λ ≥ 0`, corner `c₀` and `A ≥ 0`, a `1`-form `w` whose components have the covariant differences
`‖(D w_μ)(x, μ)‖ ≤ A ℓ(x)^p e^{-λ D(x, c₀)}` at every site `x` and direction `μ` has
`‖(Dᴴ w)(y)‖ ≤ d L^{|p|} e^{|p| θ + λ} A ℓ(y)^p e^{-λ D(y, c₀)}`, `θ = log L / (ϱ - 1)`,
`d = |ι|`: `norm_euclideanField_conjTranspose_torusDiffMatrix_mulVec_le_sum` and the weight at the
two ends of the link `(y - e_μ, μ)` (`layerScale_zpow_mul_exp_le_of_add_single`). No value of `w`
enters. -/
theorem norm_euclideanField_conjTranspose_torusDiffMatrix_le_of_covariantDiff
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (w : ((ι → ZMod n) × ι) × κ → ℂ) (p : ℤ) {lam A : ℝ} (hlam : 0 ≤ lam) (hA : 0 ≤ A)
    (c₀ : ι → ZMod n)
    (hw : ∀ (x : ι → ZMod n) (μ : ι),
      ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ w ((s.1, μ), s.2)) (x, μ)‖ ≤
        A * layerScale L k Ω x ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)))
    (y : ι → ZMod n) :
    ‖euclideanField ((torusDiffMatrix U)ᴴ *ᵥ w) y‖ ≤
      Fintype.card ι * ((L : ℝ) ^ p.natAbs *
        Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam)) * A *
        layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := by
  refine (norm_euclideanField_conjTranspose_torusDiffMatrix_mulVec_le_sum U w y).trans ?_
  have hterm : ∀ μ : ι,
      ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ w ((s.1, μ), s.2))
        (y - Pi.single μ 1, μ)‖ ≤
      ((L : ℝ) ^ p.natAbs * Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam)) * A *
        layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := fun μ ↦ by
    have h2 := (layerScale_zpow_mul_exp_le_of_add_single hgeom hϱ hsep p hlam c₀
      (y - Pi.single μ 1) μ).2
    rw [sub_add_cancel] at h2
    calc _ ≤ A * layerScale L k Ω (y - Pi.single μ 1) ^ p *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (y - Pi.single μ 1) c₀)) := hw _ μ
      _ = A * (layerScale L k Ω (y - Pi.single μ 1) ^ p *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (y - Pi.single μ 1) c₀))) := by ring
      _ ≤ A * ((L : ℝ) ^ p.natAbs * Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam) *
          (layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))) :=
        mul_le_mul_of_nonneg_left h2 hA
      _ = _ := by ring
  refine (sum_le_sum fun μ _ ↦ hterm μ).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **A projected covariant divergence in the weighted sup norms, from the covariant
differences**: under the hypotheses of
`norm_euclideanField_conjTranspose_torusDiffMatrix_le_of_covariantDiff`, for a matrix `R`
on the site fields of the whole torus such that `1 - R` sends every field with
`‖t(y)‖ ≤ A' ℓ(y)^p e^{-λ D(y, c₀)}` to one with the bound `C_P A' ℓ(y)^p e^{-λ D(y, c₀)}`
(`1 - R : Y_p → Y_p` at the norm `C_P`), the field `R Dᴴ w` has
`‖(R Dᴴ w)(y)‖ ≤ (1 + C_P) d L^{|p|} e^{|p| θ + λ} A ℓ(y)^p e^{-λ D(y, c₀)}`, by
`R v = v - (1 - R) v`. -/
theorem norm_projection_conjTranspose_torusDiffMatrix_le_of_covariantDiff
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (w : ((ι → ZMod n) × ι) × κ → ℂ) (p : ℤ) {lam A : ℝ} (hlam : 0 ≤ lam) (hA : 0 ≤ A)
    (c₀ : ι → ZMod n)
    (hw : ∀ (x : ι → ZMod n) (μ : ι),
      ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ w ((s.1, μ), s.2)) (x, μ)‖ ≤
        A * layerScale L k Ω x ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)))
    (R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ) {CP : ℝ}
    (hP : ∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ y, ‖euclideanField t y‖ ≤
      A' * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) →
      ∀ y, ‖euclideanField (fun q : (ι → ZMod n) × κ ↦
        ((1 - R) *ᵥ fun v ↦ t v.1) ⟨q, mem_univ _⟩) y‖ ≤
          CP * A' * layerScale L k Ω y ^ p *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (y : ι → ZMod n) :
    ‖euclideanField (fun q : (ι → ZMod n) × κ ↦
      (R *ᵥ fun v ↦ ((torusDiffMatrix U)ᴴ *ᵥ w) v.1) ⟨q, mem_univ _⟩) y‖ ≤
      (1 + CP) * (Fintype.card ι * ((L : ℝ) ^ p.natAbs *
        Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam)) * A) *
        layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := by
  have hdiv := norm_euclideanField_conjTranspose_torusDiffMatrix_le_of_covariantDiff
    hgeom hϱ hsep U w p hlam hA c₀ hw
  have hdiv' : ∀ z, ‖euclideanField ((torusDiffMatrix U)ᴴ *ᵥ w) z‖ ≤
      (Fintype.card ι * ((L : ℝ) ^ p.natAbs *
        Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam)) * A) *
        layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) :=
    fun z ↦ (hdiv z).trans_eq (by ring)
  have he : euclideanField (fun q : (ι → ZMod n) × κ ↦
      (R *ᵥ fun v ↦ ((torusDiffMatrix U)ᴴ *ᵥ w) v.1) ⟨q, mem_univ _⟩) y =
      euclideanField ((torusDiffMatrix U)ᴴ *ᵥ w) y - euclideanField (fun q : (ι → ZMod n) × κ ↦
        ((1 - R) *ᵥ fun v ↦ ((torusDiffMatrix U)ᴴ *ᵥ w) v.1) ⟨q, mem_univ _⟩) y := by
    ext i
    simp [euclideanField, sub_mulVec, one_mulVec]
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add (hdiv' y) (hP _ _ hdiv' y)).trans_eq (by ring))

end Divergence

/-! ### Cut transported differences from local to global sources -/

section Holder

omit [DecidableEq κ] in
/-- **Cell bounds of a cut transported difference give its bound at weighted global sources**
(the cell summation of T. Bałaban, CMP 96 (1984), Lemma 2.1, read on one difference): let `V` be
a linear map from the site fields to the fields of colour vectors (for instance a component of the
covariant gradient of a Green operator), `P` a linear map of the colour space (for instance the
transport along a word), `ζ` a scalar cutoff and `x, x', y` sites. If every source `f` supported
on the cell of a corner `c`, with colour vectors of norm at most `m₀`, has
`‖P (ζ(x') V f (x')) - ζ(x) V f (x)‖ ≤ K e^{-δ ρ_c(y)} m₀` (`ρ_c` the layer distance to the cell),
then for every integer `p`, rate `λ ≥ 0` and `b > 0` with `|p| log L ≤ (δ - λ - b)(ϱ - 1)` and
`2 d log L ≤ (b / 2)(ϱ - 1)`, a source with `‖t(z)‖ ≤ A ℓ(z)^p e^{-λ D(z, c₀)}` has
`‖P (ζ(x') V t (x')) - ζ(x) V t (x)‖ ≤
K L^{|p|} e^{(2λ + b) d} S(d, L, b) A ℓ(y)^p e^{-λ D(y, c₀)}`:
`norm_apply_le_of_forall_cell_zpow` for the linear map `f ↦ P (ζ(x') V f (x')) - ζ(x) V f (x)`
into the fields on one point, placed at `y`. -/
theorem norm_apply_smul_sub_le_of_forall_cell_zpow (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (hϱ1 : 1 < ϱ)
    (V : ((ι → ZMod n) × κ → ℂ) →ₗ[ℂ] ((ι → ZMod n) → EuclideanSpace ℂ κ))
    (P : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (ζ : (ι → ZMod n) → ℂ)
    (x x' y : ι → ZMod n) {K δ : ℝ} (hK : 0 ≤ K)
    (hcell : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ q, f q ≠ 0 → layerCorner L k Ω q.1 = c) →
      (∀ q, ‖euclideanField f q‖ ≤ m₀) →
        ‖P (ζ x' • V f x') - ζ x • V f x‖ ≤
          K * Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
            y)) * m₀)
    (p : ℤ) {lam b : ℝ} (hlam : 0 ≤ lam) (hb : 0 < b)
    (hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ - lam - b) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1))
    (c₀ : ι → ZMod n) (t : (ι → ZMod n) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (ht : ∀ q, ‖euclideanField t q‖ ≤
      A * layerScale L k Ω q ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω q c₀))) :
    ‖P (ζ x' • V t x') - ζ x • V t x‖ ≤
      K * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b * A * layerScale L k Ω y ^ p *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := by
  let T : ((ι → ZMod n) × κ → ℂ) →ₗ[ℂ] (Unit → EuclideanSpace ℂ κ) :=
    { toFun := fun f _ ↦ P (ζ x' • V f x') - ζ x • V f x
      map_add' := fun f g ↦ by
        funext _
        simp only [map_add, Pi.add_apply, smul_add]
        abel
      map_smul' := fun r f ↦ by
        funext _
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_comm (ζ x') r,
          smul_comm (ζ x) r, smul_sub] }
  have hT : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ q, f q ≠ 0 → layerCorner L k Ω q.1 = c) →
      (∀ q, ‖euclideanField f q‖ ≤ m₀) → ∀ z : Unit,
        ‖T f z‖ ≤ K * layerScale L k Ω ((fun _ : Unit ↦ y) z) ^ (0 : ℤ) *
          Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
            ((fun _ : Unit ↦ y) z))) * m₀ := fun c hc f m₀ hf hm z ↦ by
    rw [zpow_zero, mul_one]
    exact hcell c hc f m₀ hf hm
  have h := norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ1 T (fun _ ↦ y) hK hT p hlam hb hrate
    hsum c₀ t hA ht ()
  rw [add_zero] at h
  exact h

end Holder

/-! ### The covariant gradient of the scalar Green operator at sources of `Y_p` -/

section GradientHolder

/-- **The transported Hölder bound of the cut covariant gradient of the scalar Green operator at a
cell kernel, at the sources of `Y_p`** (REDUCTION, to the premises of
`exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette`, of the first entry of (3.43) of
T. Bałaban, CMP 99 (1985), 389, Theorem 3.1, read at a source spread over all cells; AGAINST THE
PRINT, FIRST: Theorem 3.1 (p. 397) states (3.43) (p. 398) for a source `λ` on one cell, with the
factor `e^{-δ₀ d(y, y')} |λ|`, for `G′(U)` with Dirichlet conditions on the boundary of `Ω₀` under
(3.35); here the setting of
`exists_norm_pathHolonomy_smul_covariantDiff_inv_multiscaleOperator_sub_le` (the torus, the constant
coupling `a`, an averaging kernel, the plaquettes only) and the cell sum of T. Bałaban, CMP 96
(1984), Lemma 2.1, at integer weights): with the constants of
`exists_norm_pathHolonomy_smul_covariantDiff_inv_multiscaleOperator_sub_le` chosen first, for every
integer `p`, rate `λ ≥ 0` and `b > 0` with `|p| log L ≤ (δ' - λ - b)(ϱ - 1)` and
`2 d log L ≤ (b / 2)(ϱ - 1)`, every source `f` with `‖f(z)‖ ≤ A ℓ(z)^p e^{-λ D(z, c₀)}` gives, for
`v = G′ f`, every `0 ≤ β < 1`, observation site `y`, cutoff `ζ` as there, site `x`, word `w` and
direction `μ`: `‖T_w (ζ D_μ v)(x_w) - (ζ D_μ v)(x)‖ ≤ K₁ (Z_β + Z) ℓ(y)^{1-β} |w|^β e e^{δ' d}
L^{|p|} e^{(2λ + b) d} S(d, L, b) A ℓ(y)^p e^{-λ D(y, c₀)}`,
`K₁` the constant of the cell form at a source of norm `1`. The weight `ℓ(y)^p` is that of the
source at the observation site: at `p = 0` a bounded source gives the scale `ℓ(y)^{1-β}` of the
cell form. Proof: the cell form for each cell (its decay from the corner of `y` converted to the
layer distance of the cell, `infLayerDist_cellSites_le`), summed by
`norm_apply_smul_sub_le_of_forall_cell_zpow`. -/
theorem exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) (R : ℕ) :
    ∃ B δ' ϱ₀ δ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, ∃ ε₀ > 0, ∃ C ≥ 0, 0 ≤ B ∧ 0 < δ' ∧ 0 < δ₀ ∧ 0 < ε₁ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω → ν₀ * L ^ k ≤ n → ϱ₀ ≤ ϱ →
      2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
        (M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼) (δ : ℝ),
        IsAveragingKernel o L k Ω U M δ → 0 ≤ δ → δ ≤ δ₀ →
        IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a γ →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₁ → (L : ℝ) ^ 2 * ε ≤ ε₀ →
        (∀ p : LatticePlaquette (ι → ZMod n) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      ∀ (p : ℤ) (lam b : ℝ), 0 ≤ lam → 0 < b →
        (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam - b) * (ϱ - 1) →
        2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1) →
      ∀ (c₀ : ι → ZMod n) (f : (ι → ZMod n) × κ → ℂ) (A : ℝ), 0 ≤ A →
        (∀ q, ‖euclideanField f q‖ ≤ A * layerScale L k Ω q ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω q c₀))) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod n) (ζ : (ι → ZMod n) → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (μ : ι) (x : ι → ZMod n) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
              euclideanField (torusDiffMatrix U *ᵥ
                ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
          ζ x • euclideanField (torusDiffMatrix U *ᵥ
            ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f)) (x, μ)‖ ≤
        ((32 / (1 - β) * ((1 + a * B) +
            2 * Fintype.card ι * (1 + C * ((L : ℝ) ^ 2 * ε)) * (B * L) +
            (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * ε)) +
              Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε) ^ 2) +
              3 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε)) ^ 2) * (B * (L : ℝ) ^ 2)) +
          2 * (C * ((L : ℝ) ^ 2 * ε)) * (B * L) +
          ((C * ((L : ℝ) ^ 2 * ε)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - β)) +
              6 * (1 + 2 * Fintype.card ι)) * (C * ((L : ℝ) ^ 2 * ε)) +
            (Fintype.card ι * (32 / (1 - β)) + 6 * Fintype.card ι) *
              ((L : ℝ) ^ 2 * ε + 12 * (C * ((L : ℝ) ^ 2 * ε)) ^ 2))) * (B * (L : ℝ) ^ 2)) +
          2 * (B * L)) *
          (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (Real.exp (δ' * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
            L + 2 * Fintype.card ι)) * Real.exp (δ' * Fintype.card ι)) *
          ((L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
            layerSumConst (Fintype.card ι) L b * A * layerScale L k Ω y ^ p *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) := by
  obtain ⟨B, δ', ϱ₀, δ₀, ε₁, ν₀, ε₀, hε₀, C, hC, hB, hδ', hδ₀, hε₁, H⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_inv_multiscaleOperator_sub_le (ι := ι) (κ := κ)
      hL ha hγ R
  refine ⟨B, δ', ϱ₀, δ₀, ε₁, ν₀, ε₀, hε₀, C, hC, hB, hδ', hδ₀, hε₁, fun n _ k Ω ϱ hgeom hn hϱ₀
    hϱR hsep o ho ho' U M δ hM hδ hδδ hQ ε hε0 hε hLε hU p lam b hlam hb hrate hsum c₀ f A hA hf
    β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ μ x w ↦ ?_⟩
  have hS := H n k Ω ϱ hgeom hn hϱ₀ hϱR hsep o ho ho' U M δ hM hδ hδδ hQ ε hε0 hε hLε hU
  have hr : 0 < Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) :=
    Nat.mul_pos Fintype.card_pos (by omega)
  have hr' : (1 : ℝ) ≤ ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) :=
    Nat.one_le_cast.2 hr
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hϱ1 : 1 < ϱ := by
    have h4 : (2 : ℝ) * 1 * 2 ≤
        2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L := by
      gcongr
    linarith
  have hconv : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c),
      Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c)) ≤
        Real.exp (δ' * Fintype.card ι) *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) y)) := by
    intro c hc
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have h1 := infLayerDist_cellSites_le hc y
    have h2 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 y (layerCorner L k Ω y) c
    have h3 := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block y
    rw [layerDist_comm hL0] at h3
    have h5 : infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) y ≤
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c + Fintype.card ι := by
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hδ'.le
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hc₁ : layerCorner L k Ω (layerCorner L k Ω y) = layerCorner L k Ω y :=
    layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block y
  have hz : ∀ q : ι → ZMod n, ‖euclideanField (0 : (ι → ZMod n) × κ → ℂ) q‖ ≤ 1 := fun q ↦ by
    have e : euclideanField (0 : (ι → ZMod n) × κ → ℂ) q = 0 := by
      ext i
      simp [euclideanField]
    rw [e, norm_zero]
    exact zero_le_one
  have h0 := hS (layerCorner L k Ω y) hc₁ 0 1 (fun q hq ↦ absurd rfl hq) hz β hβ0 hβ1 y ζ Z Zβ
    hZβ hζZ hζy hζβ μ x w
  have hX : 0 ≤ ((32 / (1 - β) * ((1 + a * B) +
            2 * Fintype.card ι * (1 + C * ((L : ℝ) ^ 2 * ε)) * (B * L) +
            (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * ε)) +
              Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε) ^ 2) +
              3 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε)) ^ 2) * (B * (L : ℝ) ^ 2)) +
          2 * (C * ((L : ℝ) ^ 2 * ε)) * (B * L) +
          ((C * ((L : ℝ) ^ 2 * ε)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - β)) +
              6 * (1 + 2 * Fintype.card ι)) * (C * ((L : ℝ) ^ 2 * ε)) +
            (Fintype.card ι * (32 / (1 - β)) + 6 * Fintype.card ι) *
              ((L : ℝ) ^ 2 * ε + 12 * (C * ((L : ℝ) ^ 2 * ε)) ^ 2))) * (B * (L : ℝ) ^ 2)) +
          2 * (B * L)) *
      (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β := by
    refine (mul_nonneg_iff_of_pos_right (mul_pos (Real.exp_pos (δ' *
      (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
        L + 2 * Fintype.card ι)))
      (Real.exp_pos (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω (layerCorner L k Ω y) (layerCorner L k Ω y)))))).1 ?_
    refine ((norm_nonneg _).trans h0).trans_eq ?_
    ring
  have hK0 : 0 ≤ ((32 / (1 - β) * ((1 + a * B) +
            2 * Fintype.card ι * (1 + C * ((L : ℝ) ^ 2 * ε)) * (B * L) +
            (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * ε)) +
              Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε) ^ 2) +
              3 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε)) ^ 2) * (B * (L : ℝ) ^ 2)) +
          2 * (C * ((L : ℝ) ^ 2 * ε)) * (B * L) +
          ((C * ((L : ℝ) ^ 2 * ε)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - β)) +
              6 * (1 + 2 * Fintype.card ι)) * (C * ((L : ℝ) ^ 2 * ε)) +
            (Fintype.card ι * (32 / (1 - β)) + 6 * Fintype.card ι) *
              ((L : ℝ) ^ 2 * ε + 12 * (C * ((L : ℝ) ^ 2 * ε)) ^ 2))) * (B * (L : ℝ) ^ 2)) +
          2 * (B * L)) *
          (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (Real.exp (δ' * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
            L + 2 * Fintype.card ι)) * Real.exp (δ' * Fintype.card ι)) :=
    mul_nonneg hX (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hcell : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ q, g q ≠ 0 → layerCorner L k Ω q.1 = c) →
      (∀ q, ‖euclideanField g q‖ ≤ m₀) →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) • euclideanField (torusDiffMatrix U *ᵥ
              ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ g))
              ((pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w), μ)) -
          ζ x • euclideanField (torusDiffMatrix U *ᵥ
            ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ g)) (x, μ)‖ ≤
          (((32 / (1 - β) * ((1 + a * B) +
            2 * Fintype.card ι * (1 + C * ((L : ℝ) ^ 2 * ε)) * (B * L) +
            (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * ε)) +
              Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε) ^ 2) +
              3 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε)) ^ 2) * (B * (L : ℝ) ^ 2)) +
          2 * (C * ((L : ℝ) ^ 2 * ε)) * (B * L) +
          ((C * ((L : ℝ) ^ 2 * ε)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - β)) +
              6 * (1 + 2 * Fintype.card ι)) * (C * ((L : ℝ) ^ 2 * ε)) +
            (Fintype.card ι * (32 / (1 - β)) + 6 * Fintype.card ι) *
              ((L : ℝ) ^ 2 * ε + 12 * (C * ((L : ℝ) ^ 2 * ε)) ^ 2))) * (B * (L : ℝ) ^ 2)) +
          2 * (B * L)) *
          (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (Real.exp (δ' * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
            L + 2 * Fintype.card ι)) * Real.exp (δ' * Fintype.card ι))) *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) y)) *
              m₀ := by
    intro c hc g m₀ hg hm
    have h := hS c hc g m₀ hg hm β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ μ x w
    have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hm 0)
    have hXm : 0 ≤ ((32 / (1 - β) * ((1 + a * B) +
            2 * Fintype.card ι * (1 + C * ((L : ℝ) ^ 2 * ε)) * (B * L) +
            (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * ε)) +
              Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε) ^ 2) +
              3 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε)) ^ 2) * (B * (L : ℝ) ^ 2)) +
          2 * (C * ((L : ℝ) ^ 2 * ε)) * (B * L) +
          ((C * ((L : ℝ) ^ 2 * ε)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - β)) +
              6 * (1 + 2 * Fintype.card ι)) * (C * ((L : ℝ) ^ 2 * ε)) +
            (Fintype.card ι * (32 / (1 - β)) + 6 * Fintype.card ι) *
              ((L : ℝ) ^ 2 * ε + 12 * (C * ((L : ℝ) ^ 2 * ε)) ^ 2))) * (B * (L : ℝ) ^ 2)) +
          2 * (B * L)) *
        (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          Real.exp (δ' * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
            L + 2 * Fintype.card ι)) * m₀ :=
      mul_nonneg (mul_nonneg hX (Real.exp_pos _).le) hm0
    refine h.trans ?_
    calc _ = (((32 / (1 - β) * ((1 + a * B) +
            2 * Fintype.card ι * (1 + C * ((L : ℝ) ^ 2 * ε)) * (B * L) +
            (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * ε)) +
              Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε) ^ 2) +
              3 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε)) ^ 2) * (B * (L : ℝ) ^ 2)) +
          2 * (C * ((L : ℝ) ^ 2 * ε)) * (B * L) +
          ((C * ((L : ℝ) ^ 2 * ε)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - β)) +
              6 * (1 + 2 * Fintype.card ι)) * (C * ((L : ℝ) ^ 2 * ε)) +
            (Fintype.card ι * (32 / (1 - β)) + 6 * Fintype.card ι) *
              ((L : ℝ) ^ 2 * ε + 12 * (C * ((L : ℝ) ^ 2 * ε)) ^ 2))) * (B * (L : ℝ) ^ 2)) +
          2 * (B * L)) *
          (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          Real.exp (δ' * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
            L + 2 * Fintype.card ι)) * m₀) *
          Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c)) := by ring
      _ ≤ (((32 / (1 - β) * ((1 + a * B) +
            2 * Fintype.card ι * (1 + C * ((L : ℝ) ^ 2 * ε)) * (B * L) +
            (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * ε)) +
              Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε) ^ 2) +
              3 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε)) ^ 2) * (B * (L : ℝ) ^ 2)) +
          2 * (C * ((L : ℝ) ^ 2 * ε)) * (B * L) +
          ((C * ((L : ℝ) ^ 2 * ε)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - β)) +
              6 * (1 + 2 * Fintype.card ι)) * (C * ((L : ℝ) ^ 2 * ε)) +
            (Fintype.card ι * (32 / (1 - β)) + 6 * Fintype.card ι) *
              ((L : ℝ) ^ 2 * ε + 12 * (C * ((L : ℝ) ^ 2 * ε)) ^ 2))) * (B * (L : ℝ) ^ 2)) +
          2 * (B * L)) *
          (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          Real.exp (δ' * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
            L + 2 * Fintype.card ι)) * m₀) *
          (Real.exp (δ' * Fintype.card ι) *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) y))) :=
        mul_le_mul_of_nonneg_left (hconv c hc) hXm
      _ = _ := by ring
  have key := norm_apply_smul_sub_le_of_forall_cell_zpow hgeom hsep hϱ1
    ((LinearMap.funLeft ℂ 𝔼 (fun z : ι → ZMod n ↦ (z, μ))) ∘ₗ
      euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ
        ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹).mulVecLin)
    ((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
    ζ x (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) y hK0 hcell p hlam hb hrate hsum c₀ f hA hf
  refine key.trans_eq ?_
  ring

/-- **The transported Hölder bound of the cut gauge directions `D G′ R t` at the sources of `Y_p`**
(REDUCTION, to the premises of `exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow` and
the bound of `1 - R` on `Y_p`, of the first entry of (3.43) of T. Bałaban, CMP 99 (1985), 389,
Theorem 3.1, read at the projected source `R t`; AGAINST THE PRINT, FIRST: as
`exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow`; the gauge function of the print
is `G′ R D*` (p. 395), so `G′` meets `R t`, not `t`, and `G′` and `R` are not commuted): with
the constants of `exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow` chosen first, for
every matrix `R` on the site fields of the whole torus such that `1 - R` sends every field of
`Y_p` (bound `A'`) to one with the bound `C_P A'` (the form of
`norm_one_sub_multiscaleLandauProjection_zpow_le` at the Landau projection), and every `t` with
`‖t(z)‖ ≤ A ℓ(z)^p e^{-λ D(z, c₀)}`, the field `P t`, `P = D G′ R` read on the whole torus (the
carrier's gauge directions at `R` the Landau projection), has the bound of that theorem with `A`
replaced by `(1 + C_P) A`, for every `0 ≤ β < 1`, observation site `y`, cutoff `ζ`, site `x`,
word `w` and direction `μ`. At `p = 0` these are the terms `A t` of the pulled Green operator
with `t` bounded. Proof: `R t = t - (1 - R) t` is a source of `Y_p` with the constant
`(1 + C_P) A`, and `D G′` read on the whole torus is `D G′` on the sites
(`inv_multiscaleOperatorOn_univ_mulVec`). -/
theorem exists_norm_pathHolonomy_smul_covariantDiff_inv_projection_sub_le_zpow [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) (R : ℕ) :
    ∃ B δ' ϱ₀ δ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, ∃ ε₀ > 0, ∃ C ≥ 0, 0 ≤ B ∧ 0 < δ' ∧ 0 < δ₀ ∧ 0 < ε₁ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω → ν₀ * L ^ k ≤ n → ϱ₀ ≤ ϱ →
      2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
        (M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼) (δ : ℝ),
        IsAveragingKernel o L k Ω U M δ → 0 ≤ δ → δ ≤ δ₀ →
        IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a γ →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₁ → (L : ℝ) ^ 2 * ε ≤ ε₀ →
        (∀ p : LatticePlaquette (ι → ZMod n) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      ∀ (p : ℤ) (lam b : ℝ), 0 ≤ lam → 0 < b →
        (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam - b) * (ϱ - 1) →
        2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1) →
      ∀ (c₀ : ι → ZMod n) (Rm : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
          {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ) (CP : ℝ), 0 ≤ CP →
        (∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ q, ‖euclideanField t q‖ ≤
            A' * layerScale L k Ω q ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω q c₀))) →
          ∀ q, ‖euclideanField (fun q' : (ι → ZMod n) × κ ↦
            ((1 - Rm) *ᵥ fun v ↦ t v.1) ⟨q', mem_univ _⟩) q‖ ≤
              CP * A' * layerScale L k Ω q ^ p * Real.exp (-(lam * layerDist
                (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
                  (L : ℝ) k Ω q c₀))) →
      ∀ (s : (ι → ZMod n) × κ → ℂ) (A : ℝ), 0 ≤ A →
        (∀ q, ‖euclideanField s q‖ ≤ A * layerScale L k Ω q ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω q c₀))) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod n) (ζ : (ι → ZMod n) → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (μ : ι) (x : ι → ZMod n) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
              euclideanField (((torusDiffMatrix U).submatrix id (Subtype.val :
                  {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                    (ι → ZMod n) × κ) *
                (multiscaleOperatorOn univ L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ * Rm) *ᵥ
                  fun v ↦ s v.1)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
          ζ x • euclideanField (((torusDiffMatrix U).submatrix id (Subtype.val :
              {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ) *
            (multiscaleOperatorOn univ L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ * Rm) *ᵥ
              fun v ↦ s v.1) (x, μ)‖ ≤
        ((32 / (1 - β) * ((1 + a * B) +
            2 * Fintype.card ι * (1 + C * ((L : ℝ) ^ 2 * ε)) * (B * L) +
            (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * ε)) +
              Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε) ^ 2) +
              3 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε)) ^ 2) * (B * (L : ℝ) ^ 2)) +
          2 * (C * ((L : ℝ) ^ 2 * ε)) * (B * L) +
          ((C * ((L : ℝ) ^ 2 * ε)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - β)) +
              6 * (1 + 2 * Fintype.card ι)) * (C * ((L : ℝ) ^ 2 * ε)) +
            (Fintype.card ι * (32 / (1 - β)) + 6 * Fintype.card ι) *
              ((L : ℝ) ^ 2 * ε + 12 * (C * ((L : ℝ) ^ 2 * ε)) ^ 2))) * (B * (L : ℝ) ^ 2)) +
          2 * (B * L)) *
          (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (Real.exp (δ' * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
            L + 2 * Fintype.card ι)) * Real.exp (δ' * Fintype.card ι)) *
          ((L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
            layerSumConst (Fintype.card ι) L b * ((1 + CP) * A) * layerScale L k Ω y ^ p *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) := by
  obtain ⟨B, δ', ϱ₀, δ₀, ε₁, ν₀, ε₀, hε₀, C, hC, hB, hδ', hδ₀, hε₁, H⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow (ι := ι) (κ := κ) hL ha hγ R
  refine ⟨B, δ', ϱ₀, δ₀, ε₁, ν₀, ε₀, hε₀, C, hC, hB, hδ', hδ₀, hε₁, fun n _ k Ω ϱ hgeom hn hϱ₀
    hϱR hsep o ho ho' U M δ hM hδ hδδ hQ ε hε0 hε hLε hU p lam b hlam hb hrate hsum c₀ Rm CP hCP
    hP s A hA hs β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ μ x w ↦ ?_⟩
  have hRs : ∀ q, ‖euclideanField (fun q' : (ι → ZMod n) × κ ↦
      (Rm *ᵥ fun v ↦ s v.1) ⟨q', mem_univ _⟩) q‖ ≤ (1 + CP) * A * layerScale L k Ω q ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω q c₀)) := by
    intro q
    have he : euclideanField (fun q' : (ι → ZMod n) × κ ↦
        (Rm *ᵥ fun v ↦ s v.1) ⟨q', mem_univ _⟩) q =
        euclideanField s q - euclideanField (fun q' : (ι → ZMod n) × κ ↦
          ((1 - Rm) *ᵥ fun v ↦ s v.1) ⟨q', mem_univ _⟩) q := by
      ext i
      simp [euclideanField, sub_mulVec, one_mulVec]
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add (hs q) (hP s A hs q)).trans_eq (by ring))
  have hfield : ∀ g : (ι → ZMod n) × κ → ℂ, (Rm *ᵥ fun v ↦ s v.1) = (fun y ↦ g y.1) →
      ((torusDiffMatrix U).submatrix id (Subtype.val :
          {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → (ι → ZMod n) × κ) *
        (multiscaleOperatorOn univ L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ * Rm) *ᵥ
          (fun v ↦ s v.1) =
        torusDiffMatrix U *ᵥ
          ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ g) := by
    intro g hg
    rw [← mulVec_mulVec, ← mulVec_mulVec, hg, inv_multiscaleOperatorOn_univ_mulVec]
    ext i
    simp only [mulVec, dotProduct, submatrix_apply, id]
    exact Fintype.sum_equiv
      (Equiv.subtypeUnivEquiv (fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)) _ _ fun _ ↦ rfl
  rw [hfield (fun q' : (ι → ZMod n) × κ ↦ (Rm *ᵥ fun v ↦ s v.1) ⟨q', mem_univ _⟩) rfl]
  have hA' : 0 ≤ (1 + CP) * A := mul_nonneg (by linarith) hA
  exact H n k Ω ϱ hgeom hn hϱ₀ hϱR hsep o ho ho' U M δ hM hδ hδδ hQ ε hε0 hε hLε hU p lam b hlam
    hb hrate hsum c₀ _ ((1 + CP) * A) hA' hRs β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ μ x w

end GradientHolder

/-! ### Transported differences from covariant differences -/

section Telescope

omit [Fintype ι] [NeZero n] [DecidableEq κ] in
/-- **A transported difference is at most the length of the word times the covariant
differences**: for every unitary gauge field `U` on the torus and every field `v` of colour vectors
with `‖U(z, μ) v(z + e_μ) - v(z)‖ ≤ D` at every link, `‖T_w v(x_w) - v(x)‖ ≤ |w| D` for every site
`x` and word `w` (`T_w` the transport along `w`, `x_w` its end): each step is the covariant
difference of its link, transported back by a unitary for a backward step. -/
theorem norm_pathHolonomy_apply_sub_le_length_mul
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : (ι → ZMod n) → 𝔼) {D : ℝ}
    (hD : ∀ (z : ι → ZMod n) (μ : ι),
      ‖(U ⟨z, μ⟩ : 𝔼 →L[ℂ] 𝔼) (v (z + Pi.single μ 1)) - v z‖ ≤ D)
    (x : ι → ZMod n) (w : List (ι × Bool)) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼) (v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) - v x‖ ≤
      w.length * D := by
  have hunit : ∀ (V : unitary (𝔼 →L[ℂ] 𝔼)) (u : 𝔼), ‖(V : 𝔼 →L[ℂ] 𝔼) u‖ ≤ ‖u‖ := by
    intro V u
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rcases subsingleton_or_nontrivial (𝔼 →L[ℂ] 𝔼) with hA | hA
    · rw [Subsingleton.elim (V : 𝔼 →L[ℂ] 𝔼) 0, norm_zero]
      exact zero_le_one
    · exact (CStarRing.norm_coe_unitary V).le
  have hstep : ∀ (z : ι → ZMod n) (s : ι × Bool),
      ‖((stepTransport (Pi.single · 1 : ι → ι → ZMod n) U z s : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼) (v (stepTarget (Pi.single · 1 : ι → ι → ZMod n) z s)) - v z‖ ≤ D := by
    intro z s
    obtain ⟨μ, _ | _⟩ := s
    · simp only [stepTransport, stepTarget, Bool.false_eq_true, ↓reduceIte]
      have h := hD (z - Pi.single μ 1) μ
      rw [sub_add_cancel] at h
      have hb : (((U ⟨z - Pi.single μ 1, μ⟩)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          ((U ⟨z - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) (v z)) = v z := by
        have h0 : (((U ⟨z - Pi.single μ 1, μ⟩)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) *
            (U ⟨z - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) = 1 := by
          rw [← Unitary.star_eq_inv, Unitary.coe_star]
          exact Unitary.star_mul_self_of_mem (U ⟨z - Pi.single μ 1, μ⟩).2
        exact DFunLike.congr_fun h0 (v z)
      have e : (((U ⟨z - Pi.single μ 1, μ⟩)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (v (z - Pi.single μ 1)) - v z =
          -((((U ⟨z - Pi.single μ 1, μ⟩)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
            ((U ⟨z - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) (v z) - v (z - Pi.single μ 1))) := by
        rw [map_sub, hb]
        abel
      rw [e, norm_neg]
      exact (hunit _ _).trans h
    · simp only [stepTransport, stepTarget, ↓reduceIte]
      exact hD z μ
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [pathHolonomy_cons, pathEnd_cons, Submonoid.coe_mul, List.length_cons]
    have e : ((stepTransport (Pi.single · 1 : ι → ι → ZMod n) U x s : unitary (𝔼 →L[ℂ] 𝔼)) *
          (pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U
            (stepTarget (Pi.single · 1 : ι → ι → ZMod n) x s) w : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼)
        (v (pathEnd (Pi.single · 1 : ι → ι → ZMod n)
          (stepTarget (Pi.single · 1 : ι → ι → ZMod n) x s) w)) - v x =
        ((stepTransport (Pi.single · 1 : ι → ι → ZMod n) U x s : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼)
          (((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U
            (stepTarget (Pi.single · 1 : ι → ι → ZMod n) x s) w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) (v (pathEnd (Pi.single · 1 : ι → ι → ZMod n)
              (stepTarget (Pi.single · 1 : ι → ι → ZMod n) x s) w)) -
            v (stepTarget (Pi.single · 1 : ι → ι → ZMod n) x s)) +
        (((stepTransport (Pi.single · 1 : ι → ι → ZMod n) U x s : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼) (v (stepTarget (Pi.single · 1 : ι → ι → ZMod n) x s)) - v x) := by
      rw [map_sub, mul_apply_eq_comp]
      abel
    rw [e]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ w.length * D + D := add_le_add ((hunit _ _).trans (ih _)) (hstep x s)
      _ = ((w.length + 1 : ℕ) : ℝ) * D := by push_cast; ring

omit [DecidableEq κ] in
/-- **The transported Hölder bound of a cut field from its values and covariant differences**:
for every unitary gauge field `U`, field `v` of colour vectors with covariant differences
`‖U(z, μ) v(z + e_μ) - v(z)‖ ≤ D` at every link and values `‖v(z)‖ ≤ V` where `ζ(z) ≠ 0`, every
scalar cutoff `ζ` with `‖ζ‖ ≤ Z` and `s^β ‖ζ(z') - ζ(z)‖ ≤ Z_β d(z, z')^β` whenever
`d(z, z') ≤ s` (`s > 0`, `0 ≤ β ≤ 1`), every site `x` and word `w`:
`‖T_w (ζ v)(x_w) - (ζ v)(x)‖ ≤ (Z_β + Z) (2 V / s + D) s^{1-β} |w|^β`. For `|w| ≥ s` the two values
(`s ≤ s^{1-β} |w|^β`); for `|w| < s` the transported difference
(`norm_pathHolonomy_apply_sub_le_length_mul`, `|w| ≤ s^{1-β} |w|^β`) and the difference of the
cutoff at the end where it does not vanish. At `V = V₀ s` and `D` of order `1` (a field with
values of weight `1` and covariant differences of weight `0` read at the scale `s = ℓ(y)`) this is
the scale `ℓ(y)^{1-β}` of the second entry of T. Bałaban, CMP 99 (1985), 389, (3.43) (p. 398). -/
theorem norm_pathHolonomy_smul_sub_le_of_le_of_covariantDiff
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : (ι → ZMod n) → 𝔼)
    (ζ : (ι → ZMod n) → ℂ) {s β V D Z Zβ : ℝ} (hs : 0 < s) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hV : 0 ≤ V) (hD0 : 0 ≤ D) (hZβ : 0 ≤ Zβ)
    (hD : ∀ (z : ι → ZMod n) (μ : ι),
      ‖(U ⟨z, μ⟩ : 𝔼 →L[ℂ] 𝔼) (v (z + Pi.single μ 1)) - v z‖ ≤ D)
    (hv : ∀ z, ζ z ≠ 0 → ‖v z‖ ≤ V) (hζZ : ∀ z, ‖ζ z‖ ≤ Z)
    (hζβ : ∀ z z', torusDist z z' ≤ s → s ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β)
    (x : ι → ZMod n) (w : List (ι × Bool)) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼) (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
          v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) - ζ x • v x‖ ≤
      (Zβ + Z) * (2 * V / s + D) * s ^ (1 - β) * (w.length : ℝ) ^ β := by
  have htel := norm_pathHolonomy_apply_sub_le_length_mul U v hD x w
  set T := ((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
    𝔼 →L[ℂ] 𝔼) with hT
  set x' := pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w with hx'
  have hunit : ∀ u : 𝔼, ‖T u‖ ≤ ‖u‖ := by
    intro u
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rcases subsingleton_or_nontrivial (𝔼 →L[ℂ] 𝔼) with hA | hA
    · rw [Subsingleton.elim T 0, norm_zero]
      exact zero_le_one
    · exact (CStarRing.norm_coe_unitary (pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w)).le
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (hζZ x)
  have hlen : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  have hsβ : 0 < s ^ (1 - β) := Real.rpow_pos_of_pos hs _
  have hwβ : 0 ≤ (w.length : ℝ) ^ β := Real.rpow_nonneg hlen _
  have hQ : 0 ≤ s ^ (1 - β) * (w.length : ℝ) ^ β := mul_nonneg hsβ.le hwβ
  have hVs : 0 ≤ V / s := div_nonneg hV hs.le
  have hsβ' : s ^ (1 - β) * s ^ β = s := by
    rw [← Real.rpow_add hs, sub_add_cancel, Real.rpow_one]
  have hR : (Zβ + Z) * (2 * V / s + D) * s ^ (1 - β) * (w.length : ℝ) ^ β =
      (Zβ + Z) * (2 * (V / s) + D) * (s ^ (1 - β) * (w.length : ℝ) ^ β) := by ring
  rw [hR]
  have hcut : ∀ z, ‖ζ z • v z‖ ≤ Z * V := fun z ↦ by
    by_cases hz : ζ z = 0
    · rw [hz, zero_smul, norm_zero]
      exact mul_nonneg hZ hV
    · rw [norm_smul]
      exact mul_le_mul (hζZ z) (hv z hz) (norm_nonneg _) hZ
  by_cases hws : s ≤ (w.length : ℝ)
  · have h1 : ‖T (ζ x' • v x') - ζ x • v x‖ ≤ 2 * (Z * V) := by
      have ha := (hunit _).trans (hcut x')
      have hb := hcut x
      calc _ ≤ ‖T (ζ x' • v x')‖ + ‖ζ x • v x‖ := norm_sub_le _ _
        _ ≤ Z * V + Z * V := add_le_add ha hb
        _ = 2 * (Z * V) := by ring
    have h2 : s ≤ s ^ (1 - β) * (w.length : ℝ) ^ β := by
      calc s = s ^ (1 - β) * s ^ β := hsβ'.symm
        _ ≤ s ^ (1 - β) * (w.length : ℝ) ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le hws hβ0) hsβ.le
    have e : 2 * (Z * V) = Z * (2 * (V / s)) * s := by
      calc 2 * (Z * V) = Z * (2 * V) * (s / s) := by rw [div_self hs.ne', mul_one]; ring
        _ = Z * (2 * (V / s)) * s := by ring
    have h3 : Z * (2 * (V / s)) ≤ (Zβ + Z) * (2 * (V / s) + D) :=
      mul_le_mul (le_add_of_nonneg_left hZβ) (le_add_of_nonneg_right hD0)
        (mul_nonneg zero_le_two hVs) (add_nonneg hZβ hZ)
    calc _ ≤ 2 * (Z * V) := h1
      _ = Z * (2 * (V / s)) * s := e
      _ ≤ (Zβ + Z) * (2 * (V / s) + D) * (s ^ (1 - β) * (w.length : ℝ) ^ β) :=
        mul_le_mul h3 h2 hs.le (mul_nonneg (add_nonneg hZβ hZ)
          (add_nonneg (mul_nonneg zero_le_two hVs) hD0))
  · replace hws : (w.length : ℝ) < s := not_le.1 hws
    have hdist : torusDist x x' ≤ w.length := by
      rw [torusDist_comm]
      exact torusDist_pathEnd_le x w
    have hd0 : 0 ≤ torusDist x x' := by
      unfold torusDist
      positivity
    have hfrac : (w.length : ℝ) ^ β / s ^ β = s ^ (1 - β) * (w.length : ℝ) ^ β / s := by
      rw [div_eq_div_iff (Real.rpow_pos_of_pos hs β).ne' hs.ne']
      calc (w.length : ℝ) ^ β * s = (w.length : ℝ) ^ β * (s ^ (1 - β) * s ^ β) := by rw [hsβ']
        _ = s ^ (1 - β) * (w.length : ℝ) ^ β * s ^ β := by ring
    have hζd : ‖ζ x' - ζ x‖ ≤ Zβ * ((s ^ (1 - β) * (w.length : ℝ) ^ β) / s) := by
      have h := hζβ x x' (hdist.trans hws.le)
      rw [← hfrac, mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hs β)]
      calc ‖ζ x' - ζ x‖ * s ^ β = s ^ β * ‖ζ x' - ζ x‖ := mul_comm _ _
        _ ≤ Zβ * torusDist x x' ^ β := h
        _ ≤ Zβ * (w.length : ℝ) ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd0 hdist hβ0) hZβ
    have hwl : (w.length : ℝ) ≤ s ^ (1 - β) * (w.length : ℝ) ^ β := by
      rcases eq_or_lt_of_le hlen with h0 | hpos
      · rw [← h0]
        exact mul_nonneg hsβ.le (Real.rpow_nonneg le_rfl _)
      · calc (w.length : ℝ) = (w.length : ℝ) ^ (1 - β) * (w.length : ℝ) ^ β :=
            (by rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one])
          _ ≤ s ^ (1 - β) * (w.length : ℝ) ^ β :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hlen hws.le (sub_nonneg.2 hβ1)) hwβ
    have hfin : Z * ((w.length : ℝ) * D) +
        Zβ * ((s ^ (1 - β) * (w.length : ℝ) ^ β) / s) * V ≤
        (Zβ + Z) * (2 * (V / s) + D) * (s ^ (1 - β) * (w.length : ℝ) ^ β) := by
      have h1 : Z * ((w.length : ℝ) * D) ≤ Z * ((s ^ (1 - β) * (w.length : ℝ) ^ β) * D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwl hD0) hZ
      have h2 : (Zβ + Z) * (2 * (V / s) + D) * (s ^ (1 - β) * (w.length : ℝ) ^ β) -
          (Z * ((s ^ (1 - β) * (w.length : ℝ) ^ β) * D) +
            Zβ * ((s ^ (1 - β) * (w.length : ℝ) ^ β) / s) * V) =
          Zβ * (V / s) * (s ^ (1 - β) * (w.length : ℝ) ^ β) +
            Zβ * D * (s ^ (1 - β) * (w.length : ℝ) ^ β) +
            2 * Z * (V / s) * (s ^ (1 - β) * (w.length : ℝ) ^ β) := by
        ring
      have h3 : 0 ≤ Zβ * (V / s) * (s ^ (1 - β) * (w.length : ℝ) ^ β) +
          Zβ * D * (s ^ (1 - β) * (w.length : ℝ) ^ β) +
          2 * Z * (V / s) * (s ^ (1 - β) * (w.length : ℝ) ^ β) :=
        add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hZβ hVs) hQ)
          (mul_nonneg (mul_nonneg hZβ hD0) hQ))
          (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hZ) hVs) hQ)
      linarith
    have hζd0 : 0 ≤ Zβ * ((s ^ (1 - β) * (w.length : ℝ) ^ β) / s) :=
      mul_nonneg hZβ (div_nonneg hQ hs.le)
    by_cases hx0 : ζ x = 0
    · have e : T (ζ x' • v x') - ζ x • v x = (ζ x' - ζ x) • T (v x') := by
        rw [hx0, zero_smul, sub_zero, sub_zero, map_smul]
      rw [e, norm_smul]
      by_cases hx'0 : ζ x' = 0
      · rw [hx'0, hx0, sub_self, norm_zero, zero_mul]
        exact mul_nonneg (mul_nonneg (add_nonneg hZβ hZ)
          (add_nonneg (mul_nonneg zero_le_two hVs) hD0)) hQ
      · calc ‖ζ x' - ζ x‖ * ‖T (v x')‖ ≤ Zβ * ((s ^ (1 - β) * (w.length : ℝ) ^ β) / s) * V :=
            mul_le_mul hζd ((hunit _).trans (hv x' hx'0)) (norm_nonneg _) hζd0
          _ ≤ Z * ((w.length : ℝ) * D) + Zβ * ((s ^ (1 - β) * (w.length : ℝ) ^ β) / s) * V :=
            le_add_of_nonneg_left (mul_nonneg hZ (mul_nonneg hlen hD0))
          _ ≤ _ := hfin
    · have e : T (ζ x' • v x') - ζ x • v x = ζ x' • (T (v x') - v x) + (ζ x' - ζ x) • v x := by
        rw [map_smul, smul_sub, sub_smul]
        abel
      rw [e]
      calc _ ≤ ‖ζ x' • (T (v x') - v x)‖ + ‖(ζ x' - ζ x) • v x‖ := norm_add_le _ _
        _ = ‖ζ x'‖ * ‖T (v x') - v x‖ + ‖ζ x' - ζ x‖ * ‖v x‖ := by rw [norm_smul, norm_smul]
        _ ≤ Z * ((w.length : ℝ) * D) + Zβ * ((s ^ (1 - β) * (w.length : ℝ) ^ β) / s) * V :=
          add_le_add (mul_le_mul (hζZ _) htel (norm_nonneg _) hZ)
            (mul_le_mul hζd (hv x hx0) (norm_nonneg _) hζd0)
        _ ≤ _ := hfin

omit [DecidableEq κ] in
/-- **A transported difference from the covariant differences along the path**: as
`norm_pathHolonomy_apply_sub_le_length_mul`, with the bound `D` of the covariant differences
`‖U(z, μ) v(z + e_μ) - v(z)‖` assumed only at the links based within distance `|w|` of `x`, which
are all the links the path from `x` along `w` uses: `‖T_w v(x_w) - v(x)‖ ≤ |w| D`. -/
theorem norm_pathHolonomy_apply_sub_le_length_mul_of_torusDist_le
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : (ι → ZMod n) → 𝔼) {D : ℝ}
    (x : ι → ZMod n) (w : List (ι × Bool))
    (hD : ∀ (z : ι → ZMod n) (μ : ι), torusDist x z ≤ w.length →
      ‖(U ⟨z, μ⟩ : 𝔼 →L[ℂ] 𝔼) (v (z + Pi.single μ 1)) - v z‖ ≤ D) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼) (v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) - v x‖ ≤
      w.length * D := by
  have hunit : ∀ (V : unitary (𝔼 →L[ℂ] 𝔼)) (u : 𝔼), ‖(V : 𝔼 →L[ℂ] 𝔼) u‖ ≤ ‖u‖ := by
    intro V u
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rcases subsingleton_or_nontrivial (𝔼 →L[ℂ] 𝔼) with hA | hA
    · rw [Subsingleton.elim (V : 𝔼 →L[ℂ] 𝔼) 0, norm_zero]
      exact zero_le_one
    · exact (CStarRing.norm_coe_unitary V).le
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    have hstep : ‖((stepTransport (Pi.single · 1 : ι → ι → ZMod n) U x s :
          unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (v (stepTarget (Pi.single · 1 : ι → ι → ZMod n) x s)) - v x‖ ≤ D := by
      obtain ⟨μ, _ | _⟩ := s
      · simp only [stepTransport, stepTarget, Bool.false_eq_true, ↓reduceIte]
        have hdist : torusDist x (x - Pi.single μ 1) ≤
            ((((μ, false) :: w : List (ι × Bool))).length : ℝ) := by
          have h1 := Abelian.torusDist_stepTarget_le (M := n) x (μ, false)
          simp only [stepTarget, Bool.false_eq_true, ↓reduceIte] at h1
          rw [torusDist_comm, List.length_cons]
          push_cast
          linarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)]
        have h := hD (x - Pi.single μ 1) μ hdist
        rw [sub_add_cancel] at h
        have hb : (((U ⟨x - Pi.single μ 1, μ⟩)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
            ((U ⟨x - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) (v x)) = v x := by
          have h0 : (((U ⟨x - Pi.single μ 1, μ⟩)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) *
              (U ⟨x - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) = 1 := by
            rw [← Unitary.star_eq_inv, Unitary.coe_star]
            exact Unitary.star_mul_self_of_mem (U ⟨x - Pi.single μ 1, μ⟩).2
          exact DFunLike.congr_fun h0 (v x)
        have e : (((U ⟨x - Pi.single μ 1, μ⟩)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
            (v (x - Pi.single μ 1)) - v x =
            -((((U ⟨x - Pi.single μ 1, μ⟩)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
              ((U ⟨x - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) (v x) - v (x - Pi.single μ 1))) := by
          rw [map_sub, hb]
          abel
        rw [e, norm_neg]
        exact (hunit _ _).trans h
      · simp only [stepTransport, stepTarget, ↓reduceIte]
        exact hD x μ (by rw [torusDist_self]; positivity)
    have hD' : ∀ (z : ι → ZMod n) (μ : ι),
        torusDist (stepTarget (Pi.single · 1 : ι → ι → ZMod n) x s) z ≤ w.length →
        ‖(U ⟨z, μ⟩ : 𝔼 →L[ℂ] 𝔼) (v (z + Pi.single μ 1)) - v z‖ ≤ D := by
      intro z μ hz
      refine hD z μ ?_
      have h1 := Abelian.torusDist_stepTarget_le (M := n) x s
      rw [torusDist_comm] at h1
      calc torusDist x z ≤ torusDist x (stepTarget (Pi.single · 1 : ι → ι → ZMod n) x s) +
            torusDist (stepTarget (Pi.single · 1 : ι → ι → ZMod n) x s) z :=
            torusDist_triangle _ _ _
        _ ≤ 1 + w.length := add_le_add h1 hz
        _ = ((s :: w : List (ι × Bool)).length : ℝ) := by
            rw [List.length_cons]
            push_cast
            ring
    rw [pathHolonomy_cons, pathEnd_cons, Submonoid.coe_mul, List.length_cons]
    have e : ((stepTransport (Pi.single · 1 : ι → ι → ZMod n) U x s : unitary (𝔼 →L[ℂ] 𝔼)) *
          (pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U
            (stepTarget (Pi.single · 1 : ι → ι → ZMod n) x s) w : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼)
        (v (pathEnd (Pi.single · 1 : ι → ι → ZMod n)
          (stepTarget (Pi.single · 1 : ι → ι → ZMod n) x s) w)) - v x =
        ((stepTransport (Pi.single · 1 : ι → ι → ZMod n) U x s : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼)
          (((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U
            (stepTarget (Pi.single · 1 : ι → ι → ZMod n) x s) w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) (v (pathEnd (Pi.single · 1 : ι → ι → ZMod n)
              (stepTarget (Pi.single · 1 : ι → ι → ZMod n) x s) w)) -
            v (stepTarget (Pi.single · 1 : ι → ι → ZMod n) x s)) +
        (((stepTransport (Pi.single · 1 : ι → ι → ZMod n) U x s : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼) (v (stepTarget (Pi.single · 1 : ι → ι → ZMod n) x s)) - v x) := by
      rw [map_sub, mul_apply_eq_comp]
      abel
    rw [e]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ w.length * D + D := add_le_add ((hunit _ _).trans (ih _ hD')) hstep
      _ = ((w.length + 1 : ℕ) : ℝ) * D := by push_cast; ring

omit [DecidableEq κ] in
/-- **The transported Hölder bound of a cut field from its values and the covariant differences
near the support of the cutoff**: as `norm_pathHolonomy_smul_sub_le_of_le_of_covariantDiff`, for a
cutoff `ζ` supported within `R` of a site `y`, with the bound `D` of the covariant differences
assumed only at the links based within `R + s` of `y`:
`‖T_w (ζ v)(x_w) - (ζ v)(x)‖ ≤ (Z_β + Z) (2 V / s + D) s^{1-β} |w|^β`. The transported difference is
used only for `|w| < s` and `ζ(x) ≠ 0`, where the path stays within `R + s` of `y`
(`norm_pathHolonomy_apply_sub_le_length_mul_of_torusDist_le`). A decay of the covariant
differences away from `y` is kept in `D`. -/
theorem norm_pathHolonomy_smul_sub_le_of_le_of_covariantDiff_of_torusDist_le
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : (ι → ZMod n) → 𝔼)
    (ζ : (ι → ZMod n) → ℂ) (y : ι → ZMod n) {s β V D Z Zβ R : ℝ} (hs : 0 < s)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hV : 0 ≤ V) (hD0 : 0 ≤ D) (hZβ : 0 ≤ Zβ)
    (hζy : ∀ z, ζ z ≠ 0 → torusDist y z ≤ R)
    (hD : ∀ (z : ι → ZMod n) (μ : ι), torusDist y z ≤ R + s →
      ‖(U ⟨z, μ⟩ : 𝔼 →L[ℂ] 𝔼) (v (z + Pi.single μ 1)) - v z‖ ≤ D)
    (hv : ∀ z, ζ z ≠ 0 → ‖v z‖ ≤ V) (hζZ : ∀ z, ‖ζ z‖ ≤ Z)
    (hζβ : ∀ z z', torusDist z z' ≤ s → s ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β)
    (x : ι → ZMod n) (w : List (ι × Bool)) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼) (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
          v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) - ζ x • v x‖ ≤
      (Zβ + Z) * (2 * V / s + D) * s ^ (1 - β) * (w.length : ℝ) ^ β := by
  have htel : ζ x ≠ 0 → (w.length : ℝ) < s →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼) (v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) - v x‖ ≤
        w.length * D := fun hx hws ↦
    norm_pathHolonomy_apply_sub_le_length_mul_of_torusDist_le U v x w fun z μ hz ↦
      hD z μ ((torusDist_triangle y x z).trans (add_le_add (hζy x hx) (hz.trans hws.le)))
  set T := ((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
    𝔼 →L[ℂ] 𝔼) with hT
  set x' := pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w with hx'
  have hunit : ∀ u : 𝔼, ‖T u‖ ≤ ‖u‖ := by
    intro u
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rcases subsingleton_or_nontrivial (𝔼 →L[ℂ] 𝔼) with hA | hA
    · rw [Subsingleton.elim T 0, norm_zero]
      exact zero_le_one
    · exact (CStarRing.norm_coe_unitary (pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w)).le
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (hζZ x)
  have hlen : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  have hsβ : 0 < s ^ (1 - β) := Real.rpow_pos_of_pos hs _
  have hwβ : 0 ≤ (w.length : ℝ) ^ β := Real.rpow_nonneg hlen _
  have hQ : 0 ≤ s ^ (1 - β) * (w.length : ℝ) ^ β := mul_nonneg hsβ.le hwβ
  have hVs : 0 ≤ V / s := div_nonneg hV hs.le
  have hsβ' : s ^ (1 - β) * s ^ β = s := by
    rw [← Real.rpow_add hs, sub_add_cancel, Real.rpow_one]
  have hR : (Zβ + Z) * (2 * V / s + D) * s ^ (1 - β) * (w.length : ℝ) ^ β =
      (Zβ + Z) * (2 * (V / s) + D) * (s ^ (1 - β) * (w.length : ℝ) ^ β) := by ring
  rw [hR]
  have hcut : ∀ z, ‖ζ z • v z‖ ≤ Z * V := fun z ↦ by
    by_cases hz : ζ z = 0
    · rw [hz, zero_smul, norm_zero]
      exact mul_nonneg hZ hV
    · rw [norm_smul]
      exact mul_le_mul (hζZ z) (hv z hz) (norm_nonneg _) hZ
  by_cases hws : s ≤ (w.length : ℝ)
  · have h1 : ‖T (ζ x' • v x') - ζ x • v x‖ ≤ 2 * (Z * V) := by
      have ha := (hunit _).trans (hcut x')
      have hb := hcut x
      calc _ ≤ ‖T (ζ x' • v x')‖ + ‖ζ x • v x‖ := norm_sub_le _ _
        _ ≤ Z * V + Z * V := add_le_add ha hb
        _ = 2 * (Z * V) := by ring
    have h2 : s ≤ s ^ (1 - β) * (w.length : ℝ) ^ β := by
      calc s = s ^ (1 - β) * s ^ β := hsβ'.symm
        _ ≤ s ^ (1 - β) * (w.length : ℝ) ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le hws hβ0) hsβ.le
    have e : 2 * (Z * V) = Z * (2 * (V / s)) * s := by
      calc 2 * (Z * V) = Z * (2 * V) * (s / s) := by rw [div_self hs.ne', mul_one]; ring
        _ = Z * (2 * (V / s)) * s := by ring
    have h3 : Z * (2 * (V / s)) ≤ (Zβ + Z) * (2 * (V / s) + D) :=
      mul_le_mul (le_add_of_nonneg_left hZβ) (le_add_of_nonneg_right hD0)
        (mul_nonneg zero_le_two hVs) (add_nonneg hZβ hZ)
    calc _ ≤ 2 * (Z * V) := h1
      _ = Z * (2 * (V / s)) * s := e
      _ ≤ (Zβ + Z) * (2 * (V / s) + D) * (s ^ (1 - β) * (w.length : ℝ) ^ β) :=
        mul_le_mul h3 h2 hs.le (mul_nonneg (add_nonneg hZβ hZ)
          (add_nonneg (mul_nonneg zero_le_two hVs) hD0))
  · replace hws : (w.length : ℝ) < s := not_le.1 hws
    have hdist : torusDist x x' ≤ w.length := by
      rw [torusDist_comm]
      exact torusDist_pathEnd_le x w
    have hd0 : 0 ≤ torusDist x x' := by
      unfold torusDist
      positivity
    have hfrac : (w.length : ℝ) ^ β / s ^ β = s ^ (1 - β) * (w.length : ℝ) ^ β / s := by
      rw [div_eq_div_iff (Real.rpow_pos_of_pos hs β).ne' hs.ne']
      calc (w.length : ℝ) ^ β * s = (w.length : ℝ) ^ β * (s ^ (1 - β) * s ^ β) := by rw [hsβ']
        _ = s ^ (1 - β) * (w.length : ℝ) ^ β * s ^ β := by ring
    have hζd : ‖ζ x' - ζ x‖ ≤ Zβ * ((s ^ (1 - β) * (w.length : ℝ) ^ β) / s) := by
      have h := hζβ x x' (hdist.trans hws.le)
      rw [← hfrac, mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hs β)]
      calc ‖ζ x' - ζ x‖ * s ^ β = s ^ β * ‖ζ x' - ζ x‖ := mul_comm _ _
        _ ≤ Zβ * torusDist x x' ^ β := h
        _ ≤ Zβ * (w.length : ℝ) ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd0 hdist hβ0) hZβ
    have hwl : (w.length : ℝ) ≤ s ^ (1 - β) * (w.length : ℝ) ^ β := by
      rcases eq_or_lt_of_le hlen with h0 | hpos
      · rw [← h0]
        exact mul_nonneg hsβ.le (Real.rpow_nonneg le_rfl _)
      · calc (w.length : ℝ) = (w.length : ℝ) ^ (1 - β) * (w.length : ℝ) ^ β :=
            (by rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one])
          _ ≤ s ^ (1 - β) * (w.length : ℝ) ^ β :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hlen hws.le (sub_nonneg.2 hβ1)) hwβ
    have hfin : Z * ((w.length : ℝ) * D) +
        Zβ * ((s ^ (1 - β) * (w.length : ℝ) ^ β) / s) * V ≤
        (Zβ + Z) * (2 * (V / s) + D) * (s ^ (1 - β) * (w.length : ℝ) ^ β) := by
      have h1 : Z * ((w.length : ℝ) * D) ≤ Z * ((s ^ (1 - β) * (w.length : ℝ) ^ β) * D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwl hD0) hZ
      have h2 : (Zβ + Z) * (2 * (V / s) + D) * (s ^ (1 - β) * (w.length : ℝ) ^ β) -
          (Z * ((s ^ (1 - β) * (w.length : ℝ) ^ β) * D) +
            Zβ * ((s ^ (1 - β) * (w.length : ℝ) ^ β) / s) * V) =
          Zβ * (V / s) * (s ^ (1 - β) * (w.length : ℝ) ^ β) +
            Zβ * D * (s ^ (1 - β) * (w.length : ℝ) ^ β) +
            2 * Z * (V / s) * (s ^ (1 - β) * (w.length : ℝ) ^ β) := by
        ring
      have h3 : 0 ≤ Zβ * (V / s) * (s ^ (1 - β) * (w.length : ℝ) ^ β) +
          Zβ * D * (s ^ (1 - β) * (w.length : ℝ) ^ β) +
          2 * Z * (V / s) * (s ^ (1 - β) * (w.length : ℝ) ^ β) :=
        add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hZβ hVs) hQ)
          (mul_nonneg (mul_nonneg hZβ hD0) hQ))
          (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hZ) hVs) hQ)
      linarith
    have hζd0 : 0 ≤ Zβ * ((s ^ (1 - β) * (w.length : ℝ) ^ β) / s) :=
      mul_nonneg hZβ (div_nonneg hQ hs.le)
    by_cases hx0 : ζ x = 0
    · have e : T (ζ x' • v x') - ζ x • v x = (ζ x' - ζ x) • T (v x') := by
        rw [hx0, zero_smul, sub_zero, sub_zero, map_smul]
      rw [e, norm_smul]
      by_cases hx'0 : ζ x' = 0
      · rw [hx'0, hx0, sub_self, norm_zero, zero_mul]
        exact mul_nonneg (mul_nonneg (add_nonneg hZβ hZ)
          (add_nonneg (mul_nonneg zero_le_two hVs) hD0)) hQ
      · calc ‖ζ x' - ζ x‖ * ‖T (v x')‖ ≤ Zβ * ((s ^ (1 - β) * (w.length : ℝ) ^ β) / s) * V :=
            mul_le_mul hζd ((hunit _).trans (hv x' hx'0)) (norm_nonneg _) hζd0
          _ ≤ Z * ((w.length : ℝ) * D) + Zβ * ((s ^ (1 - β) * (w.length : ℝ) ^ β) / s) * V :=
            le_add_of_nonneg_left (mul_nonneg hZ (mul_nonneg hlen hD0))
          _ ≤ _ := hfin
    · have e : T (ζ x' • v x') - ζ x • v x = ζ x' • (T (v x') - v x) + (ζ x' - ζ x) • v x := by
        rw [map_smul, smul_sub, sub_smul]
        abel
      rw [e]
      calc _ ≤ ‖ζ x' • (T (v x') - v x)‖ + ‖(ζ x' - ζ x) • v x‖ := norm_add_le _ _
        _ = ‖ζ x'‖ * ‖T (v x') - v x‖ + ‖ζ x' - ζ x‖ * ‖v x‖ := by rw [norm_smul, norm_smul]
        _ ≤ Z * ((w.length : ℝ) * D) + Zβ * ((s ^ (1 - β) * (w.length : ℝ) ^ β) / s) * V :=
          add_le_add (mul_le_mul (hζZ _) (htel hx0 hws) (norm_nonneg _) hZ)
            (mul_le_mul hζd (hv x hx0) (norm_nonneg _) hζd0)
        _ ≤ _ := hfin

end Telescope

/-! ### A joint witness -/

section Witness

/-- **Joint witness of `norm_projection_conjTranspose_torusDiffMatrix_le_of_covariantDiff`**: on
the torus `(ℤ/L)^ι` with the geometry of depth `1` whose domains are the whole torus
(`isMultiscaleGeometry_const_univ`; the separation is vacuous at depth `1`), for EVERY unitary
gauge field `U` and every `1`-form `w`, at `p = 0`, `λ = 0`, `ϱ = 2`, `c₀ = 0`, `R = 1` (`C_P = 0`)
and `A = ∑_x ∑_μ ‖(D w_μ)(x, μ)‖`, the premise on the covariant differences and the premise on
`1 - R` hold together, and the conclusion of the theorem holds.
Exercises: (i) PREMISE SATISFIABILITY of every premise together, for every gauge field (curved
fields included) and every `1`-form. Not (ii): at `R = 1` and constant weights the conclusion is
the elementary sum bound. Not (iii): `R = 1` and the constant scales are degenerate data; the
regime of the leaf (`R` the Landau projection, non-constant scales) is not exercised here. -/
example [Nonempty ι] {L : ℕ} [NeZero L] (hL : 1 ≤ L)
    (U : LatticeLink (ι → ZMod L) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (w : ((ι → ZMod L) × ι) × κ → ℂ) :
    (∀ (x : ι → ZMod L) (μ : ι),
      ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ w ((s.1, μ), s.2)) (x, μ)‖ ≤
        (∑ x', ∑ μ', ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ w ((s.1, μ'), s.2))
          (x', μ')‖) * layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod L))) x ^ (0 : ℤ) *
          Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod L))) (L : ℝ) 1 (fun _ ↦ (univ : Finset (ι → ZMod L))) x
              0))) ∧
    (∀ (t : (ι → ZMod L) × κ → ℂ) (A' : ℝ) (y : ι → ZMod L),
      ‖euclideanField (fun q : (ι → ZMod L) × κ ↦
        ((1 - (1 : Matrix {x : (ι → ZMod L) × κ // x.1 ∈ (univ : Finset (ι → ZMod L))}
          {x : (ι → ZMod L) × κ // x.1 ∈ (univ : Finset (ι → ZMod L))} ℂ)) *ᵥ
            fun v ↦ t v.1) ⟨q, mem_univ _⟩) y‖ ≤
        0 * A' * layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod L))) y ^ (0 : ℤ) *
          Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod L))) (L : ℝ) 1 (fun _ ↦ (univ : Finset (ι → ZMod L))) y
              0))) ∧
    ∀ y : ι → ZMod L,
      ‖euclideanField (fun q : (ι → ZMod L) × κ ↦
        ((1 : Matrix {x : (ι → ZMod L) × κ // x.1 ∈ (univ : Finset (ι → ZMod L))}
          {x : (ι → ZMod L) × κ // x.1 ∈ (univ : Finset (ι → ZMod L))} ℂ) *ᵥ
            fun v ↦ ((torusDiffMatrix U)ᴴ *ᵥ w) v.1) ⟨q, mem_univ _⟩) y‖ ≤
        (1 + 0) * (Fintype.card ι * ((L : ℝ) ^ (0 : ℤ).natAbs *
          Real.exp ((0 : ℤ).natAbs * (Real.log L / (2 - 1)) + 0)) *
          (∑ x', ∑ μ', ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ w ((s.1, μ'), s.2))
            (x', μ')‖)) *
          layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod L))) y ^ (0 : ℤ) *
          Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod L))) (L : ℝ) 1 (fun _ ↦ (univ : Finset (ι → ZMod L))) y
              0)) := by
  have hgeom : IsMultiscaleGeometry L 1 (fun _ ↦ (univ : Finset (ι → ZMod L))) :=
    isMultiscaleGeometry_const_univ hL (by rw [pow_one])
  have hA : 0 ≤ ∑ x', ∑ μ', ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ w ((s.1, μ'), s.2))
      (x', μ')‖ := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _
  have hw : ∀ (x : ι → ZMod L) (μ : ι),
      ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ w ((s.1, μ), s.2)) (x, μ)‖ ≤
        (∑ x', ∑ μ', ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ w ((s.1, μ'), s.2))
          (x', μ')‖) * layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod L))) x ^ (0 : ℤ) *
          Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod L))) (L : ℝ) 1 (fun _ ↦ (univ : Finset (ι → ZMod L))) x
              0)) := by
    intro x μ
    rw [zpow_zero, zero_mul, neg_zero, Real.exp_zero, mul_one, mul_one]
    exact (single_le_sum (f := fun μ' ↦ ‖euclideanField (torusDiffMatrix U *ᵥ
      fun s ↦ w ((s.1, μ'), s.2)) (x, μ')‖) (fun _ _ ↦ norm_nonneg _) (mem_univ μ)).trans
      (single_le_sum (f := fun x' ↦ ∑ μ', ‖euclideanField (torusDiffMatrix U *ᵥ
        fun s ↦ w ((s.1, μ'), s.2)) (x', μ')‖) (fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)
        (mem_univ x))
  have hP : ∀ (t : (ι → ZMod L) × κ → ℂ) (A' : ℝ) (y : ι → ZMod L),
      ‖euclideanField (fun q : (ι → ZMod L) × κ ↦
        ((1 - (1 : Matrix {x : (ι → ZMod L) × κ // x.1 ∈ (univ : Finset (ι → ZMod L))}
          {x : (ι → ZMod L) × κ // x.1 ∈ (univ : Finset (ι → ZMod L))} ℂ)) *ᵥ
            fun v ↦ t v.1) ⟨q, mem_univ _⟩) y‖ ≤
        0 * A' * layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod L))) y ^ (0 : ℤ) *
          Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod L))) (L : ℝ) 1 (fun _ ↦ (univ : Finset (ι → ZMod L))) y
              0)) := by
    intro t A' y
    have e : euclideanField (fun q : (ι → ZMod L) × κ ↦
        ((1 - (1 : Matrix {x : (ι → ZMod L) × κ // x.1 ∈ (univ : Finset (ι → ZMod L))}
          {x : (ι → ZMod L) × κ // x.1 ∈ (univ : Finset (ι → ZMod L))} ℂ)) *ᵥ
            fun v ↦ t v.1) ⟨q, mem_univ _⟩) y = 0 := by
      ext i
      simp [euclideanField]
    rw [e, norm_zero, zero_mul, zero_mul, zero_mul]
  refine ⟨hw, hP, fun y ↦ ?_⟩
  exact norm_projection_conjTranspose_torusDiffMatrix_le_of_covariantDiff hgeom (ϱ := 2)
    (by norm_num) (fun j hj hj1 ↦ absurd hj1 (by omega)) U w 0 le_rfl hA 0 hw 1
    (fun t A' _ y ↦ hP t A' y) y

/-- **The premises of `exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow` hold jointly at
a curved background, at the theorem's own constants**: for `L ≥ 2`, `a > 0`, two directions
`μ₁ < μ₂`, the cell lower bound `γ = cellBound d (1/2) a 0 / 2 > 0` (`cellBound_one_pos`) and an
observation radius `R`, the constants `B`, `δ'`, `ϱ₀`, `δ₀`, `ε₁`, `ν₀`, `ε₀`, `C` of the theorem
(its conclusion at `γ` is the first conjunct, which ties them to it) admit: the torus `(ℤ/n)^ι`,
`n = L m`, of side at least `ν₀ L`; the constant domains `Ω_j = univ` at depth `1` (the separation
premise is vacuous at depth `1`); `ϱ = max (max ϱ₀ (2 r_* L)) (1 + 8 d log L / δ')`; the field of
one flux quantum in the plane `(μ₁, μ₂)` with every plaquette within `ε ℓ(p)⁻²` of `1`; the axial
transports as the kernel (`δ = 0`) with the cell lower bound `γ`; the weight `p = 0`, the rate
`λ = 0` and `b = δ' / 2`, for which both rate conditions hold at this `ϱ`; the corner `c` of the
origin and the source `f` equal to `1` at `c` in every colour, a source of `Y₀` with the constant
`A = ∑ ‖f‖`; and the cutoff `ζ₀` equal to `1` at `c` and `0` elsewhere, at `y = c`, `Z = 1`,
`Z_β = ℓ(c)^β` for every `β ≥ 0`. Every premise holds there together; the plaquette at the origin
in the plane `(μ₁, μ₂)` is not `1`, `f ≠ 0` and `ζ₀ ≠ 0`.
Exercises: (i) premise satisfiability, jointly, at the theorem's constants, with every
regime-dependent premise (`ε ≤ ε₁`, `L² ε ≤ ε₀`, `ν₀ L ≤ n`, `ϱ₀ ≤ ϱ`, the two rate conditions,
the cell lower bound `γ`) met by choices made after the constants; (iii) non-degeneracy: the
background is curved, the source and the cutoff are nonzero, all stated in the same example. Not
(ii). Depth `1` with one domain, `p = 0` and `λ = 0` are the simplest regime, not the leaf's. -/
example [Nonempty ι] [Nonempty κ] {μ₁ μ₂ : ι} (hμ : μ₁ < μ₂) {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) (R : ℕ) :
    ∃ B δ' ϱ₀ δ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, ∃ ε₀ > 0, ∃ C ≥ 0, 0 ≤ B ∧ 0 < δ' ∧ 0 < δ₀ ∧ 0 < ε₁ ∧
      (∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω → ν₀ * L ^ k ≤ n → ϱ₀ ≤ ϱ →
      2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
        (M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼) (δ : ℝ),
        IsAveragingKernel o L k Ω U M δ → 0 ≤ δ → δ ≤ δ₀ →
        IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a
          (cellBound (Fintype.card ι) (1 / 2) a 0 / 2) →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₁ → (L : ℝ) ^ 2 * ε ≤ ε₀ →
        (∀ p : LatticePlaquette (ι → ZMod n) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      ∀ (p : ℤ) (lam b : ℝ), 0 ≤ lam → 0 < b →
        (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam - b) * (ϱ - 1) →
        2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1) →
      ∀ (c₀ : ι → ZMod n) (f : (ι → ZMod n) × κ → ℂ) (A : ℝ), 0 ≤ A →
        (∀ q, ‖euclideanField f q‖ ≤ A * layerScale L k Ω q ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω q c₀))) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod n) (ζ : (ι → ZMod n) → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (μ : ι) (x : ι → ZMod n) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
              euclideanField (torusDiffMatrix U *ᵥ
                ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
          ζ x • euclideanField (torusDiffMatrix U *ᵥ
            ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f)) (x, μ)‖ ≤
        ((32 / (1 - β) * ((1 + a * B) +
            2 * Fintype.card ι * (1 + C * ((L : ℝ) ^ 2 * ε)) * (B * L) +
            (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * ε)) +
              Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε) ^ 2) +
              3 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε)) ^ 2) * (B * (L : ℝ) ^ 2)) +
          2 * (C * ((L : ℝ) ^ 2 * ε)) * (B * L) +
          ((C * ((L : ℝ) ^ 2 * ε)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - β)) +
              6 * (1 + 2 * Fintype.card ι)) * (C * ((L : ℝ) ^ 2 * ε)) +
            (Fintype.card ι * (32 / (1 - β)) + 6 * Fintype.card ι) *
              ((L : ℝ) ^ 2 * ε + 12 * (C * ((L : ℝ) ^ 2 * ε)) ^ 2))) * (B * (L : ℝ) ^ 2)) +
          2 * (B * L)) *
          (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (Real.exp (δ' * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
            L + 2 * Fintype.card ι)) * Real.exp (δ' * Fintype.card ι)) *
          ((L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
            layerSumConst (Fintype.card ι) L b * A * layerScale L k Ω y ^ p *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀)))) ∧
      ∃ (n : ℕ) (_ : NeZero n) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ)
        (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
        (M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼) (ε : ℝ) (c : ι → ZMod n)
        (f : (ι → ZMod n) × κ → ℂ) (ζ₀ : (ι → ZMod n) → ℂ),
      IsMultiscaleGeometry L 1 Ω ∧ ν₀ * L ^ 1 ≤ n ∧ ϱ₀ ≤ ϱ ∧
      2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ ∧
      (∀ j, 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) ∧
      (univ : Finset ι).toList.Nodup ∧ (∀ μ, μ ∈ (univ : Finset ι).toList) ∧
      IsAveragingKernel (univ : Finset ι).toList L 1 Ω U M 0 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ δ₀ ∧
      IsCellAverage L 1 Ω U (cellKernelMatrix L 1 Ω M) a
        (cellBound (Fintype.card ι) (1 / 2) a 0 / 2) ∧
      0 ≤ ε ∧ ε ≤ ε₁ ∧ (L : ℝ) ^ 2 * ε ≤ ε₀ ∧
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          ε / layerScale L 1 Ω p.site ^ 2) ∧
      ((0 : ℤ).natAbs : ℝ) * Real.log L ≤ (δ' - 0 - δ' / 2) * (ϱ - 1) ∧
      2 * Fintype.card ι * Real.log L ≤ δ' / 2 / 2 * (ϱ - 1) ∧
      (0 : ℝ) ≤ ∑ z, ‖euclideanField f z‖ ∧
      (∀ q, ‖euclideanField f q‖ ≤ (∑ z, ‖euclideanField f z‖) * layerScale L 1 Ω q ^ (0 : ℤ) *
        Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) 1 Ω q c))) ∧
      (∀ z, ‖ζ₀ z‖ ≤ 1) ∧ (∀ z, ζ₀ z ≠ 0 → torusDist c z ≤ R * layerScale L 1 Ω c) ∧
      (∀ β : ℝ, 0 ≤ β → ∀ z z', torusDist z z' ≤ layerScale L 1 Ω c →
        layerScale L 1 Ω c ^ β * ‖ζ₀ z' - ζ₀ z‖ ≤ layerScale L 1 Ω c ^ β * torusDist z z' ^ β) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₁, μ₂, hμ⟩ ≠ 1 ∧ f ≠ 0 ∧ ζ₀ ≠ 0 := by
  have hL0 : 0 < L := by omega
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL0
  have hcb0 := cellBound_one_pos (ι := ι) ha
  obtain ⟨B, δ', ϱ₀, δ₀, ε₁, ν₀, ε₀, hε₀, C, hC, hB, hδ', hδ₀, hε₁, HB⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow (ι := ι) (κ := κ)
      hL ha (half_pos hcb0) R
  -- the smallness of the field
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (min ε₁ (ε₀ / (L : ℝ) ^ 2))
      (min 1 (cellBound (Fintype.card ι) (1 / 2) a 0 /
        (2 * ((Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 + 1)))) := ⟨_, rfl⟩
  have hD : 0 ≤ (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 := by positivity
  have hε0 : 0 < ε := by
    rw [hεdef]
    exact lt_min (lt_min hε₁ (div_pos hε₀ (pow_pos hLp 2)))
      (lt_min one_pos (div_pos hcb0 (by positivity)))
  have hεε₁ : ε ≤ ε₁ := by
    rw [hεdef]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hεε₀ : ε ≤ ε₀ / (L : ℝ) ^ 2 := by
    rw [hεdef]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hε1 : ε ≤ 1 := by
    rw [hεdef]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hεc : ε ≤ cellBound (Fintype.card ι) (1 / 2) a 0 /
      (2 * ((Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 + 1)) := by
    rw [hεdef]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hLε : (L : ℝ) ^ 2 * ε ≤ ε₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ (pow_pos hLp 2)).1 hεε₀
  have hcbε : cellBound (Fintype.card ι) (1 / 2) a 0 / 2 ≤
      cellBound (Fintype.card ι) (1 / 2) a ((L : ℝ) ^ 2 * ε) := by
    have e : cellBound (Fintype.card ι) (1 / 2) a ((L : ℝ) ^ 2 * ε) =
        cellBound (Fintype.card ι) (1 / 2) a 0 -
          (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 * ε * ε := by
      unfold cellBound
      ring
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) <
      2 * ((Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 + 1))).1 hεc
    have h2 : (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 * ε * ε ≤
        (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 * ε :=
      mul_le_of_le_one_right (mul_nonneg hD hε0.le) hε1
    rw [e]
    linarith
  -- the torus
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * Real.pi / ε + ν₀ + 2)
  have hpi : 0 ≤ 4 * Real.pi / ε := div_nonneg (by positivity) hε0.le
  have hmν : ν₀ + 2 ≤ m := by
    have h : (ν₀ : ℝ) + 2 < m := by linarith
    exact_mod_cast h.le
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have : NeZero (L * m) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hM3 : 3 ≤ L * m := (show 3 ≤ 2 * 2 by norm_num).trans (Nat.mul_le_mul hL (by omega))
  have hεm : 4 * Real.pi < ε * m := by
    have h : 4 * Real.pi / ε < m := by linarith
    have h' := (div_lt_iff₀ hε0).1 h
    linarith
  have hκ : 4 * Real.pi * ((L : ℝ) ^ 1) ^ 2 ≤ ε * ((L * m : ℕ) : ℝ) ^ 2 := by
    have e : ((L * m : ℕ) : ℝ) = (L : ℝ) * m := by push_cast; ring
    rw [e, pow_one]
    have h1 : ε * (m : ℝ) ≤ ε * ((m : ℝ) * m) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hm1) hε0.le
    have h2 : 4 * Real.pi ≤ ε * ((m : ℝ) * m) := by linarith
    calc 4 * Real.pi * (L : ℝ) ^ 2 ≤ ε * ((m : ℝ) * m) * (L : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ε * ((L : ℝ) * m) ^ 2 := by ring
  have hn : ν₀ * L ^ 1 ≤ L * m := by
    rw [pow_one, mul_comm]
    exact Nat.mul_le_mul le_rfl (by omega)
  -- the geometry, the field, the kernel
  set Ω : ℕ → Finset (ι → ZMod (L * m)) := fun _ ↦ univ with hΩ
  have hgeom : IsMultiscaleGeometry L 1 Ω :=
    (isMultiscaleGeometry_const_univ_and_separated (ι := ι) (n := L * m) (L := L) (k := 1)
      (by omega) (by rw [pow_one]; exact dvd_mul_right L m) 0).1
  obtain ⟨U, hU, hne⟩ := exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one
    (ι := ι) (κ := κ) (M := L * m) hM3 hμ (L := L) (k := 1) (by omega) Ω hκ
  have hM : IsAveragingKernel (univ : Finset ι).toList L 1 Ω U
      (fun _ x ↦ ((layerTransport (univ : Finset ι).toList L 1 Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼)) 0 :=
    isAveragingKernel_layerTransport
  have hUc : ∀ c', layerCorner L 1 Ω c' = c' → ∀ p : LatticePlaquette (ι → ZMod (L * m)) ι,
      p.InCornerBox c' (L ^ layer 1 Ω c') →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        (L : ℝ) ^ 2 * ε / layerScale L 1 Ω c' ^ 2 := by
    intro c' _ p _
    have hℓp := one_le_layerScale (k := 1) (Ω := Ω) (by omega : 1 ≤ L) p.site
    have hℓc0 := layerScale_pos (k := 1) (Ω := Ω) hL0 c'
    have hℓc : layerScale L 1 Ω c' ≤ L := by
      unfold layerScale
      calc (L : ℝ) ^ layer 1 Ω c' ≤ (L : ℝ) ^ 1 := pow_le_pow_right₀ hL1 (layer_le 1 Ω c')
        _ = L := pow_one _
    have hsq := pow_le_pow_left₀ hℓc0.le hℓc 2
    calc _ ≤ ε / layerScale L 1 Ω p.site ^ 2 := hU p
      _ ≤ ε := div_le_self hε0.le (one_le_pow₀ hℓp)
      _ ≤ (L : ℝ) ^ 2 * ε / layerScale L 1 Ω c' ^ 2 := by
          rw [le_div_iff₀ (pow_pos hℓc0 2)]
          nlinarith
  have hQ : IsCellAverage L 1 Ω U (cellKernelMatrix L 1 Ω
      (fun _ x ↦ ((layerTransport (univ : Finset ι).toList L 1 Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼))) a (cellBound (Fintype.card ι) (1 / 2) a 0 / 2) :=
    (isCellAverage_layerCellSumMatrix hgeom (Finset.nodup_toList _)
      (fun μ ↦ Finset.mem_toList.2 (mem_univ μ)) (mul_nonneg (by positivity) hε0.le) hUc
      (θ := 1 / 2) (by norm_num) (by norm_num) ha.le).mono hcbε
  -- the corner and the source
  obtain ⟨c, hcdef⟩ : ∃ c : ι → ZMod (L * m), c = layerCorner L 1 Ω 0 := ⟨_, rfl⟩
  have hc : layerCorner L 1 Ω c = c := by
    rw [hcdef]
    exact layerCorner_layerCorner hL0 hgeom.nested hgeom.block 0
  obtain ⟨f, hfdef⟩ : ∃ f : (ι → ZMod (L * m)) × κ → ℂ, f = fun y ↦ if y.1 = c then 1 else 0 :=
    ⟨_, rfl⟩
  have hf : ∀ y, f y ≠ 0 → layerCorner L 1 Ω y.1 = c := by
    intro y hy
    by_cases h : y.1 = c
    · rw [h, hc]
    · exact absurd (by simp [hfdef, h]) hy
  have hf0 : f ≠ 0 := by
    intro h
    have h1 := congrFun h (c, Classical.arbitrary κ)
    rw [hfdef] at h1
    simp at h1
  have hm : ∀ y, ‖euclideanField f y‖ ≤ ∑ z, ‖euclideanField f z‖ := fun y ↦
    single_le_sum (f := fun z ↦ ‖euclideanField f z‖) (fun _ _ ↦ norm_nonneg _) (mem_univ y)
  -- the cutoff
  obtain ⟨ζ₀, hζdef⟩ : ∃ ζ₀ : (ι → ZMod (L * m)) → ℂ, ζ₀ = fun z ↦ if z = c then 1 else 0 :=
    ⟨_, rfl⟩
  have hℓc := layerScale_pos (k := 1) (Ω := Ω) hL0 c
  have hζ1 : ∀ z, ‖ζ₀ z‖ ≤ 1 := by
    intro z
    by_cases h : z = c <;> simp [hζdef, h]
  have hζs : ∀ z, ζ₀ z ≠ 0 → torusDist c z ≤ R * layerScale L 1 Ω c := by
    intro z hz
    by_cases h : z = c
    · rw [h, torusDist_self]
      exact mul_nonneg (Nat.cast_nonneg R) hℓc.le
    · exact absurd (by simp [hζdef, h]) hz
  have hd1 : ∀ z z' : ι → ZMod (L * m), z ≠ z' → 1 ≤ torusDist z z' := by
    intro z z' h
    obtain ⟨ν, hν⟩ := Function.ne_iff.1 h
    have h0 : (z ν - z' ν).valMinAbs ≠ 0 := by
      rw [Ne, ZMod.valMinAbs_eq_zero]
      exact sub_ne_zero.2 hν
    have h1 : (1 : ℝ) ≤ ((z ν - z' ν).valMinAbs.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.2 h0
    exact h1.trans (single_le_sum (f := fun ν ↦ ((z ν - z' ν).valMinAbs.natAbs : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ ν))
  have hζβ0 : ∀ β : ℝ, 0 ≤ β → ∀ z z', torusDist z z' ≤ layerScale L 1 Ω c →
      layerScale L 1 Ω c ^ β * ‖ζ₀ z' - ζ₀ z‖ ≤ layerScale L 1 Ω c ^ β * torusDist z z' ^ β := by
    intro β hβ z z' _
    by_cases h : z = z'
    · rw [h, sub_self, norm_zero, mul_zero, torusDist_self]
      exact mul_nonneg (Real.rpow_nonneg hℓc.le β) (Real.rpow_nonneg le_rfl β)
    · have h1 : ‖ζ₀ z' - ζ₀ z‖ ≤ 1 := by
        by_cases h2 : z' = c <;> by_cases h3 : z = c <;> simp [hζdef, h2, h3]
      have h2 : (1 : ℝ) ≤ torusDist z z' ^ β := Real.one_le_rpow (hd1 z z' h) hβ
      exact mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_nonneg hℓc.le β)
  have hζ0 : ζ₀ ≠ 0 := by
    intro h
    have h1 := congrFun h c
    rw [hζdef] at h1
    simp at h1
  -- the separation scale and the two rate conditions at `p = 0`, `λ = 0`, `b = δ' / 2`
  obtain ⟨ϱ, hϱdef⟩ : ∃ ϱ : ℝ, ϱ = max (max ϱ₀
      (2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L))
      (1 + 8 * Fintype.card ι * Real.log L / δ') := ⟨_, rfl⟩
  have hϱ₀ : ϱ₀ ≤ ϱ := by
    rw [hϱdef]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hϱR : 2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ := by
    rw [hϱdef]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hϱb : 1 + 8 * Fintype.card ι * Real.log L / δ' ≤ ϱ := by
    rw [hϱdef]
    exact le_max_right _ _
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hq : 0 ≤ 8 * Fintype.card ι * Real.log L / δ' :=
    div_nonneg (mul_nonneg (by positivity) hlog) hδ'.le
  have hrate1 : ((0 : ℤ).natAbs : ℝ) * Real.log L ≤ (δ' - 0 - δ' / 2) * (ϱ - 1) := by
    rw [Int.natAbs_zero, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by linarith) (by linarith)
  have hrate2 : 2 * Fintype.card ι * Real.log L ≤ δ' / 2 / 2 * (ϱ - 1) := by
    have hX : δ' / 2 / 2 * (8 * Fintype.card ι * Real.log L / δ') =
        2 * Fintype.card ι * Real.log L := by
      have h1 : δ' / 2 / 2 * (8 * Fintype.card ι * Real.log L / δ') =
          2 * Fintype.card ι * Real.log L * (δ' / δ') := by ring
      rw [h1, div_self hδ'.ne', mul_one]
    rw [← hX]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hsrc : ∀ q, ‖euclideanField f q‖ ≤ (∑ z, ‖euclideanField f z‖) *
      layerScale L 1 Ω q ^ (0 : ℤ) * Real.exp (-(0 * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (L * m)))) (L : ℝ) 1 Ω q c)) := by
    intro q
    rw [zpow_zero, zero_mul, neg_zero, Real.exp_zero, mul_one, mul_one]
    exact hm q
  exact ⟨B, δ', ϱ₀, δ₀, ε₁, ν₀, ε₀, hε₀, C, hC, hB, hδ', hδ₀, hε₁, HB, L * m, inferInstance, Ω,
    ϱ, U, fun _ x ↦ ((layerTransport (univ : Finset ι).toList L 1 Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) :
      𝔼 →L[ℂ] 𝔼), ε, c, f, ζ₀, hgeom, hn, hϱ₀, hϱR, fun j hj hj1 ↦ absurd hj1 (by omega),
    Finset.nodup_toList _, fun μ ↦ Finset.mem_toList.2 (mem_univ μ), hM, le_rfl, hδ₀.le, hQ,
    hε0.le, hεε₁, hLε, hU, hrate1, hrate2, sum_nonneg fun _ _ ↦ norm_nonneg _, hsrc, hζ1, hζs,
    hζβ0, hne, hf0, hζ0⟩

/-- **The premises of `exists_norm_pathHolonomy_smul_covariantDiff_inv_projection_sub_le_zpow` hold
jointly at a curved background, at the theorem's own constants, with `R = 1`**: the data of the
previous example (depth `1`, the field of one flux quantum, the axial transports, `p = 0`, `λ = 0`,
`b = δ' / 2`, `ϱ = max (max ϱ₀ (2 r_* L)) (1 + 8 d log L / δ')`, the source `s` equal to `1` at the
corner `c` of the origin in every colour with `A = ∑ ‖s‖`, the cutoff `ζ₀`), with the theorem's
conclusion at `γ = cellBound d (1/2) a 0 / 2` as the first conjunct (which ties the constants to
it), the matrix `R = 1` on the site fields and `C_P = 0`: every premise holds there together; the
plaquette at the origin in the plane `(μ₁, μ₂)` is not `1`, `s ≠ 0` and `ζ₀ ≠ 0`.
Exercises: (i) premise satisfiability, jointly, at the theorem's constants, the regime-dependent
premises met by choices made after the constants; (iii) non-degeneracy of the background, the
source and the cutoff, stated. Not (ii). NOT exercised: `R` the Landau projection (here `R = 1`,
so `1 - R = 0` and `C_P = 0`); depth `1` is the simplest geometry, not the leaf's. -/
example [Nonempty ι] [Nonempty κ] {μ₁ μ₂ : ι} (hμ : μ₁ < μ₂) {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) (R : ℕ) :
    ∃ B δ' ϱ₀ δ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, ∃ ε₀ > 0, ∃ C ≥ 0, 0 ≤ B ∧ 0 < δ' ∧ 0 < δ₀ ∧ 0 < ε₁ ∧
      (∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω → ν₀ * L ^ k ≤ n → ϱ₀ ≤ ϱ →
      2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
        (M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼) (δ : ℝ),
        IsAveragingKernel o L k Ω U M δ → 0 ≤ δ → δ ≤ δ₀ →
        IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a
          (cellBound (Fintype.card ι) (1 / 2) a 0 / 2) →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₁ → (L : ℝ) ^ 2 * ε ≤ ε₀ →
        (∀ p : LatticePlaquette (ι → ZMod n) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      ∀ (p : ℤ) (lam b : ℝ), 0 ≤ lam → 0 < b →
        (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam - b) * (ϱ - 1) →
        2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1) →
      ∀ (c₀ : ι → ZMod n) (Rm : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
          {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ) (CP : ℝ), 0 ≤ CP →
        (∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ q, ‖euclideanField t q‖ ≤
            A' * layerScale L k Ω q ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω q c₀))) →
          ∀ q, ‖euclideanField (fun q' : (ι → ZMod n) × κ ↦
            ((1 - Rm) *ᵥ fun v ↦ t v.1) ⟨q', mem_univ _⟩) q‖ ≤
              CP * A' * layerScale L k Ω q ^ p * Real.exp (-(lam * layerDist
                (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
                  (L : ℝ) k Ω q c₀))) →
      ∀ (s : (ι → ZMod n) × κ → ℂ) (A : ℝ), 0 ≤ A →
        (∀ q, ‖euclideanField s q‖ ≤ A * layerScale L k Ω q ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω q c₀))) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod n) (ζ : (ι → ZMod n) → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (μ : ι) (x : ι → ZMod n) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
              euclideanField (((torusDiffMatrix U).submatrix id (Subtype.val :
                  {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                    (ι → ZMod n) × κ) *
                (multiscaleOperatorOn univ L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ * Rm) *ᵥ
                  fun v ↦ s v.1)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
          ζ x • euclideanField (((torusDiffMatrix U).submatrix id (Subtype.val :
              {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ) *
            (multiscaleOperatorOn univ L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ * Rm) *ᵥ
              fun v ↦ s v.1) (x, μ)‖ ≤
        ((32 / (1 - β) * ((1 + a * B) +
            2 * Fintype.card ι * (1 + C * ((L : ℝ) ^ 2 * ε)) * (B * L) +
            (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * ε)) +
              Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε) ^ 2) +
              3 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε)) ^ 2) * (B * (L : ℝ) ^ 2)) +
          2 * (C * ((L : ℝ) ^ 2 * ε)) * (B * L) +
          ((C * ((L : ℝ) ^ 2 * ε)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - β)) +
              6 * (1 + 2 * Fintype.card ι)) * (C * ((L : ℝ) ^ 2 * ε)) +
            (Fintype.card ι * (32 / (1 - β)) + 6 * Fintype.card ι) *
              ((L : ℝ) ^ 2 * ε + 12 * (C * ((L : ℝ) ^ 2 * ε)) ^ 2))) * (B * (L : ℝ) ^ 2)) +
          2 * (B * L)) *
          (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (Real.exp (δ' * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
            L + 2 * Fintype.card ι)) * Real.exp (δ' * Fintype.card ι)) *
          ((L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
            layerSumConst (Fintype.card ι) L b * ((1 + CP) * A) * layerScale L k Ω y ^ p *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀)))) ∧
      ∃ (n : ℕ) (_ : NeZero n) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ)
        (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
        (M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼) (ε : ℝ) (c : ι → ZMod n)
        (Rm : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
          {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
        (f : (ι → ZMod n) × κ → ℂ) (ζ₀ : (ι → ZMod n) → ℂ),
      IsMultiscaleGeometry L 1 Ω ∧ ν₀ * L ^ 1 ≤ n ∧ ϱ₀ ≤ ϱ ∧
      2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ ∧
      (∀ j, 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) ∧
      (univ : Finset ι).toList.Nodup ∧ (∀ μ, μ ∈ (univ : Finset ι).toList) ∧
      IsAveragingKernel (univ : Finset ι).toList L 1 Ω U M 0 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ δ₀ ∧
      IsCellAverage L 1 Ω U (cellKernelMatrix L 1 Ω M) a
        (cellBound (Fintype.card ι) (1 / 2) a 0 / 2) ∧
      0 ≤ ε ∧ ε ≤ ε₁ ∧ (L : ℝ) ^ 2 * ε ≤ ε₀ ∧
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          ε / layerScale L 1 Ω p.site ^ 2) ∧
      ((0 : ℤ).natAbs : ℝ) * Real.log L ≤ (δ' - 0 - δ' / 2) * (ϱ - 1) ∧
      2 * Fintype.card ι * Real.log L ≤ δ' / 2 / 2 * (ϱ - 1) ∧
      Rm = 1 ∧ (0 : ℝ) ≤ 0 ∧
      (∀ (t : (ι → ZMod n) × κ → ℂ) (A' : ℝ), (∀ q, ‖euclideanField t q‖ ≤
          A' * layerScale L 1 Ω q ^ (0 : ℤ) * Real.exp (-(0 * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) 1 Ω q c))) →
        ∀ q, ‖euclideanField (fun q' : (ι → ZMod n) × κ ↦
          ((1 - Rm) *ᵥ fun v ↦ t v.1) ⟨q', mem_univ _⟩) q‖ ≤
            0 * A' * layerScale L 1 Ω q ^ (0 : ℤ) * Real.exp (-(0 * layerDist
              (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
                (L : ℝ) 1 Ω q c))) ∧
      (0 : ℝ) ≤ ∑ z, ‖euclideanField f z‖ ∧
      (∀ q, ‖euclideanField f q‖ ≤ (∑ z, ‖euclideanField f z‖) * layerScale L 1 Ω q ^ (0 : ℤ) *
        Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) 1 Ω q c))) ∧
      (∀ z, ‖ζ₀ z‖ ≤ 1) ∧ (∀ z, ζ₀ z ≠ 0 → torusDist c z ≤ R * layerScale L 1 Ω c) ∧
      (∀ β : ℝ, 0 ≤ β → ∀ z z', torusDist z z' ≤ layerScale L 1 Ω c →
        layerScale L 1 Ω c ^ β * ‖ζ₀ z' - ζ₀ z‖ ≤ layerScale L 1 Ω c ^ β * torusDist z z' ^ β) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₁, μ₂, hμ⟩ ≠ 1 ∧ f ≠ 0 ∧ ζ₀ ≠ 0 := by
  have hL0 : 0 < L := by omega
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL0
  have hcb0 := cellBound_one_pos (ι := ι) ha
  obtain ⟨B, δ', ϱ₀, δ₀, ε₁, ν₀, ε₀, hε₀, C, hC, hB, hδ', hδ₀, hε₁, HB⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_inv_projection_sub_le_zpow (ι := ι) (κ := κ)
      hL ha (half_pos hcb0) R
  -- the smallness of the field
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (min ε₁ (ε₀ / (L : ℝ) ^ 2))
      (min 1 (cellBound (Fintype.card ι) (1 / 2) a 0 /
        (2 * ((Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 + 1)))) := ⟨_, rfl⟩
  have hD : 0 ≤ (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 := by positivity
  have hε0 : 0 < ε := by
    rw [hεdef]
    exact lt_min (lt_min hε₁ (div_pos hε₀ (pow_pos hLp 2)))
      (lt_min one_pos (div_pos hcb0 (by positivity)))
  have hεε₁ : ε ≤ ε₁ := by
    rw [hεdef]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hεε₀ : ε ≤ ε₀ / (L : ℝ) ^ 2 := by
    rw [hεdef]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hε1 : ε ≤ 1 := by
    rw [hεdef]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hεc : ε ≤ cellBound (Fintype.card ι) (1 / 2) a 0 /
      (2 * ((Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 + 1)) := by
    rw [hεdef]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hLε : (L : ℝ) ^ 2 * ε ≤ ε₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ (pow_pos hLp 2)).1 hεε₀
  have hcbε : cellBound (Fintype.card ι) (1 / 2) a 0 / 2 ≤
      cellBound (Fintype.card ι) (1 / 2) a ((L : ℝ) ^ 2 * ε) := by
    have e : cellBound (Fintype.card ι) (1 / 2) a ((L : ℝ) ^ 2 * ε) =
        cellBound (Fintype.card ι) (1 / 2) a 0 -
          (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 * ε * ε := by
      unfold cellBound
      ring
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) <
      2 * ((Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 + 1))).1 hεc
    have h2 : (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 * ε * ε ≤
        (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 * ε :=
      mul_le_of_le_one_right (mul_nonneg hD hε0.le) hε1
    rw [e]
    linarith
  -- the torus
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * Real.pi / ε + ν₀ + 2)
  have hpi : 0 ≤ 4 * Real.pi / ε := div_nonneg (by positivity) hε0.le
  have hmν : ν₀ + 2 ≤ m := by
    have h : (ν₀ : ℝ) + 2 < m := by linarith
    exact_mod_cast h.le
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have : NeZero (L * m) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hM3 : 3 ≤ L * m := (show 3 ≤ 2 * 2 by norm_num).trans (Nat.mul_le_mul hL (by omega))
  have hεm : 4 * Real.pi < ε * m := by
    have h : 4 * Real.pi / ε < m := by linarith
    have h' := (div_lt_iff₀ hε0).1 h
    linarith
  have hκ : 4 * Real.pi * ((L : ℝ) ^ 1) ^ 2 ≤ ε * ((L * m : ℕ) : ℝ) ^ 2 := by
    have e : ((L * m : ℕ) : ℝ) = (L : ℝ) * m := by push_cast; ring
    rw [e, pow_one]
    have h1 : ε * (m : ℝ) ≤ ε * ((m : ℝ) * m) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hm1) hε0.le
    have h2 : 4 * Real.pi ≤ ε * ((m : ℝ) * m) := by linarith
    calc 4 * Real.pi * (L : ℝ) ^ 2 ≤ ε * ((m : ℝ) * m) * (L : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ε * ((L : ℝ) * m) ^ 2 := by ring
  have hn : ν₀ * L ^ 1 ≤ L * m := by
    rw [pow_one, mul_comm]
    exact Nat.mul_le_mul le_rfl (by omega)
  -- the geometry, the field, the kernel
  set Ω : ℕ → Finset (ι → ZMod (L * m)) := fun _ ↦ univ with hΩ
  have hgeom : IsMultiscaleGeometry L 1 Ω :=
    (isMultiscaleGeometry_const_univ_and_separated (ι := ι) (n := L * m) (L := L) (k := 1)
      (by omega) (by rw [pow_one]; exact dvd_mul_right L m) 0).1
  obtain ⟨U, hU, hne⟩ := exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one
    (ι := ι) (κ := κ) (M := L * m) hM3 hμ (L := L) (k := 1) (by omega) Ω hκ
  have hM : IsAveragingKernel (univ : Finset ι).toList L 1 Ω U
      (fun _ x ↦ ((layerTransport (univ : Finset ι).toList L 1 Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼)) 0 :=
    isAveragingKernel_layerTransport
  have hUc : ∀ c', layerCorner L 1 Ω c' = c' → ∀ p : LatticePlaquette (ι → ZMod (L * m)) ι,
      p.InCornerBox c' (L ^ layer 1 Ω c') →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        (L : ℝ) ^ 2 * ε / layerScale L 1 Ω c' ^ 2 := by
    intro c' _ p _
    have hℓp := one_le_layerScale (k := 1) (Ω := Ω) (by omega : 1 ≤ L) p.site
    have hℓc0 := layerScale_pos (k := 1) (Ω := Ω) hL0 c'
    have hℓc : layerScale L 1 Ω c' ≤ L := by
      unfold layerScale
      calc (L : ℝ) ^ layer 1 Ω c' ≤ (L : ℝ) ^ 1 := pow_le_pow_right₀ hL1 (layer_le 1 Ω c')
        _ = L := pow_one _
    have hsq := pow_le_pow_left₀ hℓc0.le hℓc 2
    calc _ ≤ ε / layerScale L 1 Ω p.site ^ 2 := hU p
      _ ≤ ε := div_le_self hε0.le (one_le_pow₀ hℓp)
      _ ≤ (L : ℝ) ^ 2 * ε / layerScale L 1 Ω c' ^ 2 := by
          rw [le_div_iff₀ (pow_pos hℓc0 2)]
          nlinarith
  have hQ : IsCellAverage L 1 Ω U (cellKernelMatrix L 1 Ω
      (fun _ x ↦ ((layerTransport (univ : Finset ι).toList L 1 Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼))) a (cellBound (Fintype.card ι) (1 / 2) a 0 / 2) :=
    (isCellAverage_layerCellSumMatrix hgeom (Finset.nodup_toList _)
      (fun μ ↦ Finset.mem_toList.2 (mem_univ μ)) (mul_nonneg (by positivity) hε0.le) hUc
      (θ := 1 / 2) (by norm_num) (by norm_num) ha.le).mono hcbε
  -- the corner and the source
  obtain ⟨c, hcdef⟩ : ∃ c : ι → ZMod (L * m), c = layerCorner L 1 Ω 0 := ⟨_, rfl⟩
  have hc : layerCorner L 1 Ω c = c := by
    rw [hcdef]
    exact layerCorner_layerCorner hL0 hgeom.nested hgeom.block 0
  obtain ⟨f, hfdef⟩ : ∃ f : (ι → ZMod (L * m)) × κ → ℂ, f = fun y ↦ if y.1 = c then 1 else 0 :=
    ⟨_, rfl⟩
  have hf : ∀ y, f y ≠ 0 → layerCorner L 1 Ω y.1 = c := by
    intro y hy
    by_cases h : y.1 = c
    · rw [h, hc]
    · exact absurd (by simp [hfdef, h]) hy
  have hf0 : f ≠ 0 := by
    intro h
    have h1 := congrFun h (c, Classical.arbitrary κ)
    rw [hfdef] at h1
    simp at h1
  have hm : ∀ y, ‖euclideanField f y‖ ≤ ∑ z, ‖euclideanField f z‖ := fun y ↦
    single_le_sum (f := fun z ↦ ‖euclideanField f z‖) (fun _ _ ↦ norm_nonneg _) (mem_univ y)
  -- the cutoff
  obtain ⟨ζ₀, hζdef⟩ : ∃ ζ₀ : (ι → ZMod (L * m)) → ℂ, ζ₀ = fun z ↦ if z = c then 1 else 0 :=
    ⟨_, rfl⟩
  have hℓc := layerScale_pos (k := 1) (Ω := Ω) hL0 c
  have hζ1 : ∀ z, ‖ζ₀ z‖ ≤ 1 := by
    intro z
    by_cases h : z = c <;> simp [hζdef, h]
  have hζs : ∀ z, ζ₀ z ≠ 0 → torusDist c z ≤ R * layerScale L 1 Ω c := by
    intro z hz
    by_cases h : z = c
    · rw [h, torusDist_self]
      exact mul_nonneg (Nat.cast_nonneg R) hℓc.le
    · exact absurd (by simp [hζdef, h]) hz
  have hd1 : ∀ z z' : ι → ZMod (L * m), z ≠ z' → 1 ≤ torusDist z z' := by
    intro z z' h
    obtain ⟨ν, hν⟩ := Function.ne_iff.1 h
    have h0 : (z ν - z' ν).valMinAbs ≠ 0 := by
      rw [Ne, ZMod.valMinAbs_eq_zero]
      exact sub_ne_zero.2 hν
    have h1 : (1 : ℝ) ≤ ((z ν - z' ν).valMinAbs.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.2 h0
    exact h1.trans (single_le_sum (f := fun ν ↦ ((z ν - z' ν).valMinAbs.natAbs : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ ν))
  have hζβ0 : ∀ β : ℝ, 0 ≤ β → ∀ z z', torusDist z z' ≤ layerScale L 1 Ω c →
      layerScale L 1 Ω c ^ β * ‖ζ₀ z' - ζ₀ z‖ ≤ layerScale L 1 Ω c ^ β * torusDist z z' ^ β := by
    intro β hβ z z' _
    by_cases h : z = z'
    · rw [h, sub_self, norm_zero, mul_zero, torusDist_self]
      exact mul_nonneg (Real.rpow_nonneg hℓc.le β) (Real.rpow_nonneg le_rfl β)
    · have h1 : ‖ζ₀ z' - ζ₀ z‖ ≤ 1 := by
        by_cases h2 : z' = c <;> by_cases h3 : z = c <;> simp [hζdef, h2, h3]
      have h2 : (1 : ℝ) ≤ torusDist z z' ^ β := Real.one_le_rpow (hd1 z z' h) hβ
      exact mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_nonneg hℓc.le β)
  have hζ0 : ζ₀ ≠ 0 := by
    intro h
    have h1 := congrFun h c
    rw [hζdef] at h1
    simp at h1
  -- the separation scale and the two rate conditions at `p = 0`, `λ = 0`, `b = δ' / 2`
  obtain ⟨ϱ, hϱdef⟩ : ∃ ϱ : ℝ, ϱ = max (max ϱ₀
      (2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L))
      (1 + 8 * Fintype.card ι * Real.log L / δ') := ⟨_, rfl⟩
  have hϱ₀ : ϱ₀ ≤ ϱ := by
    rw [hϱdef]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hϱR : 2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ := by
    rw [hϱdef]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hϱb : 1 + 8 * Fintype.card ι * Real.log L / δ' ≤ ϱ := by
    rw [hϱdef]
    exact le_max_right _ _
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hq : 0 ≤ 8 * Fintype.card ι * Real.log L / δ' :=
    div_nonneg (mul_nonneg (by positivity) hlog) hδ'.le
  have hrate1 : ((0 : ℤ).natAbs : ℝ) * Real.log L ≤ (δ' - 0 - δ' / 2) * (ϱ - 1) := by
    rw [Int.natAbs_zero, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by linarith) (by linarith)
  have hrate2 : 2 * Fintype.card ι * Real.log L ≤ δ' / 2 / 2 * (ϱ - 1) := by
    have hX : δ' / 2 / 2 * (8 * Fintype.card ι * Real.log L / δ') =
        2 * Fintype.card ι * Real.log L := by
      have h1 : δ' / 2 / 2 * (8 * Fintype.card ι * Real.log L / δ') =
          2 * Fintype.card ι * Real.log L * (δ' / δ') := by ring
      rw [h1, div_self hδ'.ne', mul_one]
    rw [← hX]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hsrc : ∀ q, ‖euclideanField f q‖ ≤ (∑ z, ‖euclideanField f z‖) *
      layerScale L 1 Ω q ^ (0 : ℤ) * Real.exp (-(0 * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (L * m)))) (L : ℝ) 1 Ω q c)) := by
    intro q
    rw [zpow_zero, zero_mul, neg_zero, Real.exp_zero, mul_one, mul_one]
    exact hm q
  -- the matrix `R = 1`
  obtain ⟨Rm, hRm⟩ : ∃ Rm : Matrix
      {x : (ι → ZMod (L * m)) × κ // x.1 ∈ (univ : Finset (ι → ZMod (L * m)))}
      {x : (ι → ZMod (L * m)) × κ // x.1 ∈ (univ : Finset (ι → ZMod (L * m)))} ℂ, Rm = 1 :=
    ⟨_, rfl⟩
  have hP1 : ∀ (t : (ι → ZMod (L * m)) × κ → ℂ) (A' : ℝ), (∀ q, ‖euclideanField t q‖ ≤
      A' * layerScale L 1 Ω q ^ (0 : ℤ) * Real.exp (-(0 * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (L * m)))) (L : ℝ) 1 Ω q c))) →
      ∀ q, ‖euclideanField (fun q' : (ι → ZMod (L * m)) × κ ↦
        ((1 - Rm) *ᵥ fun v ↦ t v.1) ⟨q', mem_univ _⟩) q‖ ≤
          0 * A' * layerScale L 1 Ω q ^ (0 : ℤ) * Real.exp (-(0 * layerDist
            (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (L * m))))
              (L : ℝ) 1 Ω q c)) := by
    intro t A' _ q
    have e : euclideanField (fun q' : (ι → ZMod (L * m)) × κ ↦
        ((1 - Rm) *ᵥ fun v ↦ t v.1) ⟨q', mem_univ _⟩) q = 0 := by
      ext i
      simp [euclideanField, hRm]
    rw [e, norm_zero, zero_mul, zero_mul, zero_mul]
  exact ⟨B, δ', ϱ₀, δ₀, ε₁, ν₀, ε₀, hε₀, C, hC, hB, hδ', hδ₀, hε₁, HB, L * m, inferInstance, Ω,
    ϱ, U, fun _ x ↦ ((layerTransport (univ : Finset ι).toList L 1 Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) :
      𝔼 →L[ℂ] 𝔼), ε, c, Rm, f, ζ₀, hgeom, hn, hϱ₀, hϱR, fun j hj hj1 ↦ absurd hj1 (by omega),
    Finset.nodup_toList _, fun μ ↦ Finset.mem_toList.2 (mem_univ μ), hM, le_rfl, hδ₀.le, hQ,
    hε0.le, hεε₁, hLε, hU, hrate1, hrate2, hRm, le_rfl, hP1, sum_nonneg fun _ _ ↦ norm_nonneg _,
    hsrc, hζ1, hζs, hζβ0, hne, hf0, hζ0⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_conjTranspose_torusDiffMatrix_mulVec_le_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_conjTranspose_torusDiffMatrix_mulVec_le_sum

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_conjTranspose_torusDiffMatrix_le_of_covariantDiff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_conjTranspose_torusDiffMatrix_le_of_covariantDiff

/-- info:
'LatticeGauge.Multiscale.norm_projection_conjTranspose_torusDiffMatrix_le_of_covariantDiff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_projection_conjTranspose_torusDiffMatrix_le_of_covariantDiff

/-- info:
'LatticeGauge.Multiscale.norm_apply_smul_sub_le_of_forall_cell_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_apply_smul_sub_le_of_forall_cell_zpow

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_inv_projection_sub_le_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_inv_projection_sub_le_zpow

/-- info:
'LatticeGauge.Multiscale.norm_pathHolonomy_apply_sub_le_length_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_pathHolonomy_apply_sub_le_length_mul

/-- info:
'LatticeGauge.Multiscale.norm_pathHolonomy_smul_sub_le_of_le_of_covariantDiff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_pathHolonomy_smul_sub_le_of_le_of_covariantDiff

/-- info:
'LatticeGauge.Multiscale.norm_pathHolonomy_apply_sub_le_length_mul_of_torusDist_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_pathHolonomy_apply_sub_le_length_mul_of_torusDist_le

/-- info:
'LatticeGauge.Multiscale.norm_pathHolonomy_smul_sub_le_of_le_of_covariantDiff_of_torusDist_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_pathHolonomy_smul_sub_le_of_le_of_covariantDiff_of_torusDist_le
