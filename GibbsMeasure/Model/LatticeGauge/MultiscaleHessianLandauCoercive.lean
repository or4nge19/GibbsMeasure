/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementCurl

/-!
# The print's `Δ_a` at the Hessian of the action, bounded below; the line sums at `U = 1` onto

T. Bałaban, CMP 99 (1985), 389: the operator `Δ_a = Δ + D R D* + Q* a Q` of (3.111), p. 417,
with `Δ` the Hessian of the action ((3.7), (3.10), (3.12), pp. 391–392), `R` the Landau projection
of the averaging `Q'` of the gauge functions ((3.18)–(3.25), pp. 393–394) and `Q` the averages of
the `1`-forms on the bonds of the levels ((3.15)–(3.16), p. 393); `G₀ = Δ_a⁻¹`, p. 421. Here on all
links of the torus, at the colour field `Ad U` in the coordinates of a basis `b` orthonormal for
the real part of a positive tracial `τ`, with the print's averages read as the carrier's
(`gaugeAverageKernel`, the tower block-sum averages `towerBlockSumAverage`).

* `exists_sum_mul_norm_sq_le_re_torusHessianMatrix_add_towerLevelLineSum`: `Δ_a` is bounded
  below in the scale norm, `∑ ℓ⁻² ‖v‖² ≤ 2 K₃ Re ⟨v, Δ_a v⟩`, at every background with
  small plaquettes, the constants first: the lower bound of `½ Cᴴ C + D R Dᴴ + Qᴴ W Q`
  (`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum`) and the
  form bound of `Δ - ½ Cᴴ C` (`norm_star_dotProduct_hessianCurlDefect_mulVec_le_sum_norm_sq`);
* `posDef_of_sum_mul_norm_sq_le_re_submatrix_bondOn_univ`: such a lower bound on the `1`-forms of
  the torus makes the Hermitian matrix on all links positive definite;
* `towerLevelLineSum_one_mulVec`: at `U = 1` the matrix of the averages on the bonds of the levels
  is the carrier's line-sum matrix `levelLineSumMatrix`
  (`toMatrix_towerBlockSumAverage_one_mulVec_levelBond`, on complex vectors);
* `surjective_levelLineSumMatrix_one`: the line-sum matrix at `U = 1` is onto
  (`surjective_levelLineSum_one`).

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions on
`Ω₀ᶜ` (p. 417), here all links of the torus; the hypothesis on the background is the plaquettes
only, in the place of (3.35); the averages of the `1`-forms are a READING of `Q_j(U)` of (3.15); the
adjoint representation acts on `selfAdjoint A`. NO PRINTED COUNTERPART for the quantitative bound:
Theorem 3.11 (p. 416) of the print states that `Δ_a` is positive definite, without a constant.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.15)–(3.25), pp. 393–394, (3.111), p. 417, Theorem 3.11, p. 416.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

open Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

omit [DecidableEq κ] in
/-- **A lower bound on the `1`-forms of the torus makes the matrix on all links positive
definite**: if `M` is Hermitian, `C > 0`, `ℓ > 0` and `∑ ℓ⁻² ‖v‖² ≤ C Re ⟨v, M↾ v⟩` for every `v`
on the `1`-form coordinates of the torus (`BondOn univ κ`, every link), then `M` is positive
definite: a vector on the links is the extension of its restriction (`extend_val_bondOn_univ`). -/
theorem posDef_of_sum_mul_norm_sq_le_re_submatrix_bondOn_univ {n : ℕ} [NeZero n]
    {M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} (hM : M.IsHermitian)
    {ℓ : (ι → ZMod n) → ℝ} (hℓ : ∀ x, 0 < ℓ x) {C : ℝ} (hC : 0 < C)
    (h : ∀ v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      ∑ i, (ℓ i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        C * RCLike.re (star v ⬝ᵥ (M.submatrix Subtype.val Subtype.val *ᵥ v))) :
    M.PosDef := by
  refine hM.posDef_of_sum_mul_norm_sq_le (Γ := fun x ↦ (C * ℓ x.1.1 ^ 2)⁻¹)
    (fun x ↦ inv_pos.2 (mul_pos hC (pow_pos (hℓ _) 2))) fun v ↦ ?_
  have hinj : Function.Injective (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) :=
    Subtype.val_injective
  have hw := h fun i ↦ v i.1
  rw [star_dotProduct_submatrix_mulVec hinj M, extend_val_bondOn_univ] at hw
  have hs : ∑ i : BondOn (univ : Finset (ι → ZMod n)) κ, (ℓ i.1.1.1 ^ 2)⁻¹ * ‖v i.1‖ ^ 2 =
      ∑ x, (ℓ x.1.1 ^ 2)⁻¹ * ‖v x‖ ^ 2 := by
    have e := sum_mul_norm_sq_extend hinj (fun x ↦ (ℓ x.1.1 ^ 2)⁻¹) (fun i ↦ v i.1)
    rw [extend_val_bondOn_univ] at e
    exact e.symm
  rw [hs] at hw
  have e : ∑ x, (C * ℓ x.1.1 ^ 2)⁻¹ * ‖v x‖ ^ 2 =
      C⁻¹ * ∑ x, (ℓ x.1.1 ^ 2)⁻¹ * ‖v x‖ ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_inv]
    ring
  rw [e]
  calc C⁻¹ * ∑ x, (ℓ x.1.1 ^ 2)⁻¹ * ‖v x‖ ^ 2 ≤
        C⁻¹ * (C * RCLike.re (star v ⬝ᵥ (M *ᵥ v))) :=
        mul_le_mul_of_nonneg_left hw (inv_nonneg.2 hC.le)
    _ = RCLike.re (star v ⬝ᵥ (M *ᵥ v)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]

/-- **At the trivial field the averages on the bonds of the levels are the carrier's line sums**
(T. Bałaban, CMP 99 (1985), 389, (3.15)–(3.16), p. 393; the averages are a READING of `Q_j(U)` of
(3.15), the carrier's tower block-sum averages): if `Q` has the entries `L^{dj}` times those of
`Q^B_{K-j}(1)` in the coordinates `levelBasis b` on the row of the bond `(j, y, μ)`, then
`Q v = levelLineSumMatrix univ o L k Ω 1 v` for every complex `v` on the links and every order `o`
of the directions: `toMatrix_towerBlockSumAverage_one_mulVec_levelBond` on the real and the
imaginary parts of `v`. -/
theorem towerLevelLineSum_one_mulVec {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (o : List ι) {L N K : ℕ} [NeZero L] [NeZero N]
    {k : ℕ} (hk : k ≤ K) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    {Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ}
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
        (towerBlockSumAverage contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
            ℝ) : ℂ)))
    (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) :
    Q *ᵥ v = levelLineSumMatrix univ o L k Ω 1 *ᵥ v := by
  have hreal : ∀ X : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℝ,
      Q *ᵥ (fun p ↦ ((X p : ℝ) : ℂ)) =
        levelLineSumMatrix univ o L k Ω 1 *ᵥ (fun p ↦ ((X p : ℝ) : ℂ)) := by
    intro X
    funext r
    let X' : levelCoordIndex ι κ L N K → ℝ := fun q ↦ X ((q.1.site, q.1.dir), q.2)
    let Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A :=
      (levelBasis b K).equivFun.symm X'
    have hY : ∀ q, (levelBasis b K).repr Y q = X' q := fun q ↦ by
      rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    have hYp : (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ((b.repr (Y ⟨p.1.1, p.1.2⟩) p.2 : ℝ) : ℂ)) = fun p ↦ ((X p : ℝ) : ℂ) := by
      funext p
      rw [← levelBasis_repr_apply b Y (⟨p.1.1, p.1.2⟩, p.2), hY]
    have h1 := towerLevelLineSum_mulVec b 1 Q hQ Y r
    rw [hYp] at h1
    rw [h1]
    have h2 := toMatrix_towerBlockSumAverage_one_mulVec_levelBond b o hk Ω univ X' r.1 r.2
    have hX'X : X' = ⇑((levelBasis b K).repr Y) := funext fun q ↦ (hY q).symm
    rw [hX'X] at h2
    simp only [LinearMap.toMatrix_mulVec_repr, levelBasis_repr_apply] at h2
    rw [hYp] at h2
    exact h2
  have hv : v = (fun p ↦ (((v p).re : ℝ) : ℂ)) + Complex.I • (fun p ↦ (((v p).im : ℝ) : ℂ)) := by
    funext p
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    exact (Complex.re_add_im (v p)).symm
  rw [hv, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, hreal, hreal]

/-- **The line sums at the trivial field are onto** (the line sums of T. Bałaban, CMP 99 (1985),
389, (3.16), p. 393, at `U = 1`; the print does not state their surjectivity): for every
multiscale geometry, every domain `S` and every order `o` of the directions, every datum on the
bonds of the levels and the colours is `levelLineSumMatrix S o L k Ω 1 v` for some `1`-form `v`
(`surjective_levelLineSum_one`, colour by colour). -/
theorem surjective_levelLineSumMatrix_one {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    (S : Finset (ι → ZMod n)) (o : List ι) :
    Function.Surjective (levelLineSumMatrix (κ := κ) S o L k Ω 1).mulVec := by
  intro γ
  obtain ⟨v, hv⟩ := surjective_levelLineSum_one (κ := κ) (S := S) (o := o) hgeom
    (fun r ↦ WithLp.toLp 2 fun a ↦ γ (r, a))
  refine ⟨v, funext fun r ↦ ?_⟩
  rw [levelLineSumMatrix_mulVec]
  have h := congrFun hv r.1
  simp only at h
  rw [h]

section Hessian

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

/-- Said first: the print's operator is on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`
(T. Bałaban, CMP 99 (1985), 389, p. 417), here all links of the torus; `Δ` is the Hessian matrix
of the action at `U` (`torusHessianMatrix` at the real part of a positive tracial `τ`, `b`
orthonormal for it); the averaging `Q'` of the gauge functions is the print's (3.18)–(3.19),
p. 393, read as the carrier's `gaugeAverageKernel` of a contour family `F`; the averages `Q` of
the `1`-forms are a READING of `Q_j(U)` of (3.15), given by their entries; the plaquettes only, in
the place of (3.35); the volume hypotheses and `L ≥ 3`. NO PRINTED COUNTERPART: Theorem 3.11,
p. 416, of the print is qualitative.

**The print's `Δ_a = Δ + D R D* + Q* a Q` ((3.111), p. 417) at the Hessian of the action is
bounded below in the scale norm, uniformly**: for `L ≥ 3` and `a > 0` there are `K₃ > 0`, `ϱ₀`
and `ε₁ > 0`, bound after `b`, `τ`, `L`, `a` and before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`, `Q`
and `v`, such that on every multiscale geometry of depth `k ≤ K` of the tower torus separated by
`ϱ ≥ ϱ₀`, for every contour family, at every `U` with `‖U(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²` and for every `v`
on the `1`-forms of the torus, `∑ ℓ⁻² ‖v‖² ≤ 2 K₃ Re ⟨v, Δ_a v⟩`. The proof:
`Δ_a = (½ Cᴴ C + D R Dᴴ + Qᴴ W Q) + Δ'`, `Δ' = Δ - ½ Cᴴ C` ((3.10), p. 392); the first part has
`∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, · v⟩`
(`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum`); the
form of `Δ'` is at most `8 (d - 1) L² ε₁ ∑ ℓ⁻² ‖v‖²`
(`norm_star_dotProduct_hessianCurlDefect_mulVec_le_sum_norm_sq`, `ϱ₀ ≥ 4 L`); it is absorbed for
`ε₁ ≤ (2 K₃ (8 (d - 1) L² + 1))⁻¹`. -/
theorem exists_sum_mul_norm_sq_le_re_torusHessianMatrix_add_towerLevelLineSum
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ ϱ₀ ε₁ : ℝ, 0 < K₃ ∧ 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          2 * K₃ * RCLike.re (star v ⬝ᵥ ((torusHessianMatrix b τᵣ U +
              (torusDiffMatrix (fun l ↦ 𝒜 (U l))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                    x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
                multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜))
                  a *
                ((torusDiffMatrix (fun l ↦ 𝒜 (U l))).submatrix id Subtype.val)ᴴ +
              Qᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
                ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
              Subtype.val Subtype.val *ᵥ v)) := by
  obtain ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, H⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum
      (ι := ι) (κ := κ) hL b (τ := τᵣ) (fun x y ↦ congrArg Complex.re (htr x y)) hb ha
  have hd : (0 : ℝ) ≤ 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 := by positivity
  have hε₂ : 0 < (2 * K₃ * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹ :=
    inv_pos.2 (mul_pos (mul_pos two_pos hK₃) (by positivity))
  have hc : 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
      min ε₁ (2 * K₃ * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹ ≤
        (2 * K₃)⁻¹ := by
    have h1 : 0 < 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1 := by linarith
    calc 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
          min ε₁ (2 * K₃ * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹ ≤
        (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1) *
          (2 * K₃ * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹ :=
          mul_le_mul (by linarith) (min_le_right _ _) (le_min hε₁.le hε₂.le) h1.le
      _ = (2 * K₃)⁻¹ := by
        rw [mul_inv (2 * K₃), mul_comm, mul_assoc, inv_mul_cancel₀ h1.ne', mul_one]
  refine ⟨K₃, max ϱ₀ (4 * (L : ℝ)),
    min ε₁ (2 * K₃ * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹, hK₃,
    lt_min hε₁ hε₂, fun N K _ hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U hU Q hQ v ↦ ?_⟩
  have hU₁ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hU p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  have h0 := H N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ ((le_max_left _ _).trans hϱ) hsep F hF U
    hU₁ Q hQ v
  have hE := norm_star_dotProduct_submatrix_bondOn_mulVec_le_of_torus univ
    (hessianCurlDefect b τ htr hb U) (layerScale L k Ω)
    (norm_star_dotProduct_hessianCurlDefect_mulVec_le_sum_norm_sq L k Ω b τ htr hb U
      (le_min hε₁.le hε₂.le) (by omega) hgeom.nested hsep ((le_max_right _ _).trans hϱ) hU) v
  have e : (torusHessianMatrix b τᵣ U +
        (torusDiffMatrix (fun l ↦ 𝒜 (U l))).submatrix id
            (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
              x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
          multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜)) a *
          ((torusDiffMatrix (fun l ↦ 𝒜 (U l))).submatrix id Subtype.val)ᴴ +
        Qᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
        Subtype.val Subtype.val =
      multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (U l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z 𝒜)) Q a +
        (hessianCurlDefect b τ htr hb U).submatrix Subtype.val Subtype.val := by
    ext i j
    simp only [multiscaleOneFormOperator, hessianCurlDefect, Matrix.add_apply,
      Matrix.sub_apply, submatrix_apply]
    ring
  rw [e, add_mulVec, dotProduct_add, map_add]
  have h3 : -((2 * K₃)⁻¹ * ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2) ≤
      RCLike.re (star v ⬝ᵥ ((hessianCurlDefect b τ htr hb U).submatrix Subtype.val
        Subtype.val *ᵥ v)) :=
    (neg_le_neg (hE.trans (mul_le_mul_of_nonneg_right hc
      (sum_nonneg fun i _ ↦ by positivity)))).trans
      (abs_le.1 (RCLike.abs_re_le_norm _)).1
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 2 * K₃)
  rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ (mul_pos two_pos hK₃).ne', one_mul] at h4
  rw [mul_add]
  linarith

end Hessian

end LatticeGauge.Multiscale

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Multiscale.posDef_of_sum_mul_norm_sq_le_re_submatrix_bondOn_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.posDef_of_sum_mul_norm_sq_le_re_submatrix_bondOn_univ

/-- info:
'LatticeGauge.Multiscale.towerLevelLineSum_one_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.towerLevelLineSum_one_mulVec

/-- info:
'LatticeGauge.Multiscale.surjective_levelLineSumMatrix_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.surjective_levelLineSumMatrix_one

/-- info:
'LatticeGauge.Multiscale.exists_sum_mul_norm_sq_le_re_torusHessianMatrix_add_towerLevelLineSum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_sum_mul_norm_sq_le_re_torusHessianMatrix_add_towerLevelLineSum
