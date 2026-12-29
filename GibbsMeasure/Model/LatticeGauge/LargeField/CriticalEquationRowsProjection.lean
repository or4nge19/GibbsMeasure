/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalFibreProjection
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalFibreMinimizer
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsMinimalOrbit

/-!
# The right-hand side of (133) and the bound (136) at the print's objects

T. Bałaban, CMP 102 (1985), 277, (129)–(136), pp. 297–298, at `η = 1`, on all links of the torus:
`Δ_a = Δ + D R D⋆ + Q⋆ a Q`, `H₀ = G Q⋆ (Q G Q⋆)⁻¹` (129), `P₀ = 1 - H₀ Q` (131). The operator of
record `S (½ Cᴴ C + D R Dᴴ + Qᴴ W Q) S + S Δ' S` on the `1`-form coordinates is `Δ_a`, so its
constrained minimiser is `H₀`; with the rows of the averages this bounds `P₀ᴴ` for `|·|_{(-3)}`.

## Main results

* `constrainedMinimizer_oneFormOperator_normalized_mulVec_eq`: the print's
  `H₀ B` at `B = m^{-d} v` is `H₀ v` in the sum normalisation.
* `exists_norm_constrainedMinimizer_mulVec_le_of_plaquette`: the columns of `H₀`.
* `exists_norm_conjTranspose_one_sub_mulVec_le_of_plaquette`:
  `|P₀ᴴ f|_{(-3)} ≤ C₀ |f|_{(-3)}`.
* `exists_norm_covariantLaplacian_le_of_critical_of_plaquette`: (136) for every solution of (128)
  bounded in (115) whose source is bounded in `|·|_{(-3)}`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The separation conditions of `norm_euclideanField_conjTranspose_one_sub_mul_mulVec_le` at the
rate `ν = λ / 2` follow from `ϱ ≥ 2 + 2 (R + 1) L + 8 (d + 3) l / λ`. -/
theorem projection_rate_conditions_of_two_add_le {d lam l R L ϱ : ℝ} (hd : 0 ≤ d)
    (hlam : 0 < lam) (hl : 0 ≤ l) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hϱ : 2 + 2 * (R + 1) * L + 8 * (d + 3) * (l / lam) ≤ ϱ) :
    1 < ϱ ∧ 2 * (R + 1) * L ≤ ϱ ∧ lam / 2 + (d + 3) * (l / (ϱ - 1)) ≤ lam ∧
      2 * d * l ≤ lam / 2 / 2 * (ϱ - 1) ∧ 2 + 2 * l / lam ≤ ϱ ∧
      2 * d * l ≤ 3 * (lam / 2) / 2 * (ϱ - 1) := by
  have hθ : 0 ≤ l / lam := div_nonneg hl hlam.le
  have hA : 0 ≤ 2 * (R + 1) * L := by positivity
  have hB : 0 ≤ 8 * (d + 3) * (l / lam) := by positivity
  have hϱ1 : 1 < ϱ := by linarith only [hϱ, hA, hB]
  have hpos : 0 < ϱ - 1 := sub_pos.2 hϱ1
  have h1 : 8 * (d + 3) * (l / lam) ≤ ϱ - 1 := by linarith only [hϱ, hA]
  have h2 : lam * (8 * (d + 3) * (l / lam)) = 8 * (d + 3) * (l / lam * lam) := by ring
  rw [div_mul_cancel₀ l hlam.ne'] at h2
  have hkey : 8 * (d + 3) * l ≤ lam * (ϱ - 1) :=
    h2.symm.trans_le (mul_le_mul_of_nonneg_left h1 hlam.le)
  have hdl : 0 ≤ d * l := mul_nonneg hd hl
  have hdθ : 0 ≤ d * (l / lam) := mul_nonneg hd hθ
  refine ⟨hϱ1, by linarith only [hϱ, hB], ?_, by linarith only [hkey, hdl, hl], ?_,
    by linarith only [hkey, hdl, hl]⟩
  · have h3 : (d + 3) * (l / (ϱ - 1)) ≤ lam / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hpos]
      linarith only [hkey, hdl, hl]
    linarith only [h3]
  · rw [mul_div_assoc]
    linarith only [hϱ, hA, hθ, hdθ]

/-- For nonnegative reals, `C₁ (C₀ B_f + B_x + (C_v + C_g) β) t + C₂ t β` is at most
`(C₁ (C₀ + 1 + C_v + C_g) + C₂) (B_f + B_x + β) t`: the constant of (136) from its inputs. -/
theorem mul_add_mul_le_mul_add_add_of_nonneg {C₀ C₁ C₂ Cv Cg Bf Bx β t : ℝ} (h₀ : 0 ≤ C₀)
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hv : 0 ≤ Cv) (hg : 0 ≤ Cg) (hf : 0 ≤ Bf) (hx : 0 ≤ Bx)
    (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    C₁ * (C₀ * Bf + Bx + (Cv + Cg) * β) * t + C₂ * t * β ≤
      (C₁ * (C₀ + 1 + Cv + Cg) + C₂) * (Bf + Bx + β) * t := by
  have h : (C₁ * (C₀ + 1 + Cv + Cg) + C₂) * (Bf + Bx + β) * t -
      (C₁ * (C₀ * Bf + Bx + (Cv + Cg) * β) * t + C₂ * t * β) =
      t * (C₁ * ((1 + Cv + Cg) * Bf + (C₀ + Cv + Cg) * Bx + (C₀ + 1) * β) + C₂ * (Bf + Bx)) := by
    ring
  have h' : 0 ≤
      t * (C₁ * ((1 + Cv + Cg) * Bf + (C₀ + Cv + Cg) * Bx + (C₀ + 1) * β) + C₂ * (Bf + Bx)) := by
    positivity
  linarith only [h, h']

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

include htr hb in
/-- **The constrained minimiser of the operator of record is that of `Δ_a`**: for every `w` on the
coarse bonds, the field of `(H(Tₛ⁻¹, Qbₛ) m) w`, `Tₛ` the operator of record at `E = Δ'` on the
`1`-form coordinates of the torus, is `H(Δ_a⁻¹, Qb) (m w)`, `Δ_a = Δ + D R Dᴴ + Qbᴴ W Qb`
(`multiscaleOneFormOperator_add_submatrix_eq`, `Matrix.constrainedMinimizer_submatrix_equiv_left`).
-/
theorem constrainedMinimizer_oneFormOperator_mul_diagonal_mulVec_eq {n : ℕ}
    [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Qb : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (a : ℝ) (w : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) :
    (fun b' : ((ι → ZMod n) × ι) × κ ↦ ((constrainedMinimizer
        (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l)) Q' Qb a +
          (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
        (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ w) ⟨b', Or.inl (mem_univ _)⟩) =
      constrainedMinimizer (torusHessianMatrix b τᵣ W +
          (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val *
            multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *
            ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ +
          Qbᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qb)⁻¹ Qb *ᵥ
        fun r ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ) * w r := by
  have hall : ∀ b' : ((ι → ZMod n) × ι) × κ, b'.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
      b'.1.1 + Pi.single b'.1.2 1 ∈ (univ : Finset (ι → ZMod n)) := fun _ ↦ Or.inl (mem_univ _)
  have hop : multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l)) Q' Qb a +
      (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val =
      (torusHessianMatrix b τᵣ W +
          (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val *
            multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *
            ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ +
          Qbᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qb).submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) Subtype.val :=
    multiscaleOneFormOperator_add_submatrix_eq L k Ω (fun l ↦ 𝒜 (W l)) Q' Qb a
      (torusHessianMatrix b τᵣ W)
  have hinv : ∀ M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      (M.submatrix (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) Subtype.val)⁻¹ =
        M⁻¹.submatrix Subtype.val Subtype.val :=
    fun M ↦ inv_submatrix_equiv M (Equiv.subtypeUnivEquiv hall) (Equiv.subtypeUnivEquiv hall)
  have hcm : ∀ (G : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
      (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ),
      constrainedMinimizer (G.submatrix Subtype.val Subtype.val)
          (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) =
        (constrainedMinimizer G Q).submatrix Subtype.val id :=
    fun G Q ↦ Matrix.constrainedMinimizer_submatrix_equiv_left G Q (Equiv.subtypeUnivEquiv hall)
  rw [hop, hinv, hcm]
  funext b'
  rw [← mulVec_mulVec]
  have hd : diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *ᵥ w =
      fun r ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ) * w r :=
    funext fun r ↦ mulVec_diagonal _ _ r
  rw [hd]
  rfl


include htr hb in
/-- **The print's `H₀ B` in the sum normalisation** (T. Bałaban, CMP 102 (1985), 277, (129), p. 297:
`H₀ B = G Q* (Q G Q*)⁻¹ (L^j η)⁻¹ B` at `η = 1`, `Qp` the print's averages): the field of
`H(Tₛ⁻¹, Qpₛ) m⁻¹ B` at `B = m^{-d} v` is `H(Δ_a⁻¹, Qb) v`
(`constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq`). -/
theorem constrainedMinimizer_oneFormOperator_normalized_mulVec_eq [Nonempty ι]
    {L N K k : ℕ} [NeZero L] [NeZero N] (hkK : k ≤ K)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {Qb Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ}
    (hQb : Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
        (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
            ℝ) : ℂ))))
    (hQp : Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b K)
      (levelBasis b (K - r.1.1.1.1))
        (towerBlockSumAverageNormalized contourFamily W (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
            ℝ) : ℂ)))
    (Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
    (a : ℝ) (v : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) :
    (fun b' : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ((constrainedMinimizer
        (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l)) Q' Qb a +
          (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
        (Qp.submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
          ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ
        fun r ↦ (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) * v r)
        ⟨b', Or.inl (mem_univ _)⟩) =
      constrainedMinimizer (torusHessianMatrix b τᵣ W +
          (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val *
            multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *
            ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ +
          Qbᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qb)⁻¹ Qb *ᵥ v := by
  rw [constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq b hkK W hQb hQp,
    constrainedMinimizer_oneFormOperator_mul_diagonal_mulVec_eq b τ htr hb W Q' Qb a]
  refine congrArg (Matrix.mulVec _) (funext fun r ↦ ?_)
  have hm : ((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ Fintype.card ι ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L)))
  change (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ) *
      (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) *
        ((((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) * v r)) = v r
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    mul_pow_sub_one Fintype.card_ne_zero, mul_inv_cancel₀ hm, Complex.ofReal_one, one_mul]

include htr hb in
/-- **The columns of `H₀ = H(Δ_a⁻¹, Qb)`** (T. Bałaban, CMP 102 (1985), 277, (129), p. 297, with
the value part of CMP 99 (1985), 389, (3.133), p. 422; the readings of
`exists_mulVec_one_sub_constrainedMinimizer_eq_neg_of_plaquette`): there are a rate `λ > 0`,
`C ≥ 0` and then thresholds, chosen before the volume, such that for every `g` living on one
coarse bond `u`: `‖(H₀ g)(x, ν)‖ ≤ C m_u^{-d-1} e^{-λ D(r(x), a_u)} ‖g‖`. Proof:
`exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le` at `m⁻¹ g`. -/
theorem exists_norm_constrainedMinimizer_mulVec_le_of_plaquette [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ lam C : ℝ, 0 < lam ∧ 0 ≤ C ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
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
    ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
      (∀ r, g r ≠ 0 → r.1 = u) → ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ : ι),
      ‖euclideanField (Matrix.constrainedMinimizer
          (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ g) (x, ν₁)‖ ≤
        C * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r, ‖g r‖ ^ 2) := by
  obtain ⟨lam, C, hlam, hC, εs, ϱs, νs, hεs, H⟩ :=
    exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le b τ htr hb (ι := ι)
      (κ := κ) hL ha
  refine ⟨lam, C, hlam, hC, εs, ϱs, νs, hεs, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW
    Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ u g hg x ν₁ ↦ ?_⟩
  subst hWb hQ' hD hRℓ
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hg' : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ) * g r ≠ 0 → r.1 = u :=
    fun r hr ↦ hg r (right_ne_zero_of_mul hr)
  have h := H N K k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb u _ hg' x ν₁
  have hmg : (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ) *
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ) * g r)) = g := by
    funext r
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero _ hL0.ne'),
      Complex.ofReal_one, one_mul]
  have e := (constrainedMinimizer_oneFormOperator_mul_diagonal_mulVec_eq b τ htr hb W
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a
    (fun r ↦ ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ) * g r)).trans
      (congrArg (Matrix.mulVec _) hmg)
  have hm : (0 : ℝ) < (L : ℝ) ^ (u.1.1.1 : ℕ) := pow_pos hL0 _
  have hnorm : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      ‖((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ) * g r‖ ^ 2 =
        (((L : ℝ) ^ (u.1.1.1 : ℕ))⁻¹) ^ 2 * ‖g r‖ ^ 2 := fun r ↦ by
    by_cases h0 : g r = 0
    · rw [h0, mul_zero, _root_.norm_zero]
      ring
    · rw [hg r h0, norm_mul, Complex.norm_of_nonneg (inv_nonneg.2 hm.le), mul_pow]
  have hsum : √(∑ r, ‖((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ) * g r‖ ^ 2) =
      ((L : ℝ) ^ (u.1.1.1 : ℕ))⁻¹ * √(∑ r, ‖g r‖ ^ 2) := by
    rw [Finset.sum_congr rfl fun r _ ↦ hnorm r, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (inv_nonneg.2 hm.le)]
  rw [hsum] at h
  refine (congrArg (fun F ↦ ‖euclideanField F (x, ν₁)‖) e.symm).trans_le (h.trans_eq ?_)
  generalize (L : ℝ) ^ (u.1.1.1 : ℕ) = m at hm ⊢
  rw [pow_succ, _root_.mul_inv]
  ring

include htr hb in
/-- **`P₀ᴴ` is bounded for `|·|_{(-3)}` at the print's objects** (T. Bałaban, CMP 102 (1985), 277,
(131)–(133), p. 297: the operator of the right-hand side of (133); the readings of
`exists_mulVec_one_sub_constrainedMinimizer_eq_neg_of_plaquette`): there are `C₀ ≥ 0` and then
thresholds, chosen before the volume, such that at every background with plaquettes within
`ε₁ ℓ(p)⁻²` of `1`, for `Δ_a = Δ + D R Dᴴ + Qbᴴ Wb Qb`, `H₀ = constrainedMinimizer Δ_a⁻¹ Qb` and
`P₀ = 1 - H₀ Qb`: `|f|_{(-3)} ≤ B` implies `|P₀ᴴ f|_{(-3)} ≤ C₀ B`. Proof:
`norm_euclideanField_conjTranspose_one_sub_mul_mulVec_le` with the columns of
`exists_norm_constrainedMinimizer_mulVec_le_of_plaquette` and the rows (1), (3) of
`exists_towerLevelLineSum_rows_of_plaquette`. -/
theorem exists_norm_conjTranspose_one_sub_mulVec_le_of_plaquette
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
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
      ∀ (f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (Bf : ℝ), 0 ≤ Bf →
      (∀ y : (ι → ZMod (towerSize L N K)) × ι,
        ‖euclideanField f y‖ ≤ Bf * (layerScale L k Ω y.1 ^ 3)⁻¹) →
      ∀ (z : ι → ZMod (towerSize L N K)) (μ : ι),
        ‖euclideanField ((1 - Matrix.constrainedMinimizer
          (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb * Qb)ᴴ *ᵥ f) (z, μ)‖ ≤
          C₀ * Bf * (layerScale L k Ω z ^ 3)⁻¹ := by
  obtain ⟨lam, CH, hlam, hCH, εs, ϱs, νs, hεs, HH⟩ :=
    exists_norm_constrainedMinimizer_mulVec_le_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨KQ, _CΞ, hKQ, -, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, H7q⟩ := H7 1 one_pos
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hs1 := layerSumConst_nonneg (Fintype.card ι) L (3 * (lam / 2))
  have hs2 := layerSumConst_nonneg (Fintype.card ι) L (lam / 2)
  refine ⟨1 + KQ * Real.exp (3 * lam * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
      Fintype.card ι)) * (L * Real.exp (lam / 2 * Fintype.card ι)) ^ 3 *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (3 * (lam / 2))) *
      (√(Fintype.card κ : ℝ) * (Fintype.card ι * CH *
        ((L : ℝ) ^ (Fintype.card ι + 3) * layerSumConst (Fintype.card ι) L (lam / 2)))),
    by positivity,
    max (max ϱs ϱ₂) (2 + 2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L +
      8 * ((Fintype.card ι : ℝ) + 3) * (Real.log L / lam)),
    min εs α₁, max νs ν₁, lt_min hεs hα₁,
    fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ f Bf hBf hf z μ ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  obtain ⟨hϱ1, hR, hνa, hcond, hϱl, hcond'⟩ := projection_rate_conditions_of_two_add_le
    (Nat.cast_nonneg (Fintype.card ι)) hlam hlog (Nat.cast_nonneg _) (Nat.cast_nonneg L) hϱ.2
  have hWα : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN.2 ϱ hϱ.1.2 hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hWα Qb hQb
  exact norm_euclideanField_conjTranspose_one_sub_mul_mulVec_le hgeom hϱ1 hsep
    (R := 2 * (Fintype.card ι + 1) * L) hR Qb hKQ Hc.1 Hc.2.2.1 hlam (half_pos hlam) hνa hcond
    hϱl hcond' _ hCH
    (fun u g hg x ν₁' ↦ HH N K k Ω hgeom hkK hN.1 ϱ hϱ.1.1 hsep W (min εs α₁)
      (lt_min hεs hα₁).le (min_le_left _ _) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ u g hg x ν₁')
    f hBf hf z μ

include htr hb in
/-- **A reduction of (136) at the print's objects** (T. Bałaban, CMP 102 (1985), 277, (128)–(136),
pp. 297–298; the readings of `exists_mulVec_one_sub_constrainedMinimizer_eq_neg_of_plaquette`):
there are `C₃ ≥ 0` and then thresholds, chosen before the volume, such that at every background
with plaquettes within `ε₁ ℓ(p)⁻²` of `1`: if `x` solves (128) on `ker Qb` with the source `f`,
`|f|_{(-3)} ≤ B_f`, `|x|_{(-1)}, |∇ x|_{(-2)} ≤ B_x` and the datum `B = m^{-d} Qb x` (the print's
`L^j η Q A′₁` at `η = 1`) has `|B| ≤ β`, then `|Δ_{U₀} x|_{(-3)} ≤ C₃ (B_f + B_x + β)`. The
print's (136) is this at its critical `A′₁`, where (128), the bound of `f` by (28), (3.137), (97)
and the bounds (115) are the premises. Proof:
(133) for `A₀ = P₀ x`, the bound of `P₀ᴴ` on `|·|_{(-3)}`
(`exists_norm_conjTranspose_one_sub_mulVec_le_of_plaquette`), the bounds of
`H₀ B` and `exists_norm_covariantLaplacian_add_constrainedMinimizer_le` at `λ = 0`. -/
theorem exists_norm_covariantLaplacian_le_of_critical_of_plaquette
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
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
      ∀ f x : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        (∀ δ, Qb *ᵥ δ = 0 → star δ ⬝ᵥ ((torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb) *ᵥ
          x + f) = 0) →
      ∀ Bf Bx β : ℝ, 0 ≤ Bf → 0 ≤ Bx → 0 ≤ β →
      (∀ y : (ι → ZMod (towerSize L N K)) × ι,
        ‖euclideanField f y‖ ≤ Bf * (layerScale L k Ω y.1 ^ 3)⁻¹) →
      (∀ y : (ι → ZMod (towerSize L N K)) × ι,
        ‖euclideanField x y‖ ≤ Bx * (layerScale L k Ω y.1)⁻¹) →
      (∀ (y : ι → ZMod (towerSize L N K)) (ν μ : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦ x ((s.1, ν), s.2)) (y, μ)‖ ≤
          Bx * (layerScale L k Ω y ^ 2)⁻¹) →
      (∀ u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        √(∑ i, ‖(((((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) *
          (Qb *ᵥ x) (u, i)‖ ^ 2) ≤ β) →
      ∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
            torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦ x ((s.1, ν), s.2)) z‖ ≤
          C₃ * (Bf + Bx + β) * (layerScale L k Ω z ^ 3)⁻¹ := by
  obtain ⟨C₀, hC₀, ϱa, εa, νa, hεa, HP⟩ :=
    exists_norm_conjTranspose_one_sub_mulVec_le_of_plaquette b τ htr hb
      (ι := ι) (κ := κ) hL ha
  obtain ⟨ϱb, εb, νb, hεb, HM⟩ :=
    exists_mulVec_one_sub_constrainedMinimizer_eq_neg_of_plaquette b τ htr hb (ι := ι) (κ := κ)
      hL ha
  obtain ⟨C₁, C₂, lam₀, εc, ϱc, νc, hC₁, hC₂, hlam₀, hεc, H136⟩ :=
    exists_norm_covariantLaplacian_add_constrainedMinimizer_le b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨Cv, hCv, εv, ϱv, νv, hεv, HV⟩ :=
    exists_norm_constrainedMinimizer_normalized_le_of_sup b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨Cg, hCg, εg, ϱg, νg, hεg, HG⟩ :=
    exists_norm_grad_constrainedMinimizer_normalized_le_of_sup b τ htr hb (ι := ι) (κ := κ) hL ha
  have hε : 0 < min (min εa εb) (min εc (min εv εg)) :=
    lt_min (lt_min hεa hεb) (lt_min hεc (lt_min hεv hεg))
  have hεle := le_refl (min (min εa εb) (min εc (min εv εg)))
  simp only [le_min_iff] at hεle
  refine ⟨C₁ * (C₀ + 1 + Cv + Cg) + C₂, by positivity,
    max (max ϱa ϱb) (max ϱc (max ϱv ϱg)), min (min εa εb) (min εc (min εv εg)),
    max (max νa νb) (max νc (max νv νg)), hε, fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb
      Wb hWb Q' hQ' D hD Rℓ hRℓ f x hfx Bf Bx β hBf hBx hβ0 hf hx hDx hβ z ν ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  have hWa : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        εa / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hεle.1.1 (sq_nonneg _))
  have hWb' : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        εb / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hεle.1.2 (sq_nonneg _))
  obtain ⟨-, hA⟩ := HM N K hN.1.2 k Ω hkK hgeom ϱ hϱ.1.2 hsep W hWb' Qb hQb Wb hWb Q' hQ' D hD
    Rℓ hRℓ f x hfx
  have hPf := HP N K hN.1.1 k Ω hkK hgeom ϱ hϱ.1.1 hsep W hWa Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ f
    Bf hBf hf
  obtain ⟨v, hv⟩ : ∃ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ, v = (1 -
      Matrix.constrainedMinimizer (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
        Qb) *ᵥ x := ⟨_, rfl⟩
  obtain ⟨Hx, hHx⟩ : ∃ Hx : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ, Hx =
      Matrix.constrainedMinimizer (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
        (Qb *ᵥ x) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ, F = -((1 -
      Matrix.constrainedMinimizer (torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
        Qb)ᴴ *ᵥ f) := ⟨_, rfl⟩
  have hvx : v = x - Hx := by rw [hv, hHx, sub_mulVec, one_mulVec, mulVec_mulVec]
  rw [← hv, ← hF] at hA
  have hsub : ∀ (u w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
      (y : (ι → ZMod (towerSize L N K)) × ι),
      euclideanField (u - w) y = euclideanField u y - euclideanField w y := fun _ _ _ ↦ by
    ext i
    rfl
  have hneg : ∀ (u : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
      (y : (ι → ZMod (towerSize L N K)) × ι),
      euclideanField (-u) y = -euclideanField u y := fun _ _ ↦ by
    ext i
    rfl
  have hFb : ∀ y : (ι → ZMod (towerSize L N K)) × ι,
      ‖euclideanField F y‖ ≤ C₀ * Bf * (layerScale L k Ω y.1 ^ 3)⁻¹ := fun y ↦ by
    rw [hF, hneg, norm_neg]
    exact hPf y.1 y.2
  subst hWb hQ' hD hRℓ
  have hbr := (constrainedMinimizer_oneFormOperator_normalized_mulVec_eq b τ htr hb
    hkK W hQb rfl (cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a (Qb *ᵥ x)).trans hHx.symm
  have hℓ : ∀ y : ι → ZMod (towerSize L N K), 0 < layerScale L k Ω y := fun y ↦
    layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) y
  have hVb := HV N K k Ω hgeom hkK hN.2.2.1 ϱ hϱ.2.2.1 hsep W _ hε.le hεle.2.2.1 hW Qb hQb _ rfl
    (fun r ↦ (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) * (Qb *ᵥ x) r) β hβ0 hβ
  have hGb := HG N K k Ω hgeom hkK hN.2.2.2 ϱ hϱ.2.2.2 hsep W _ hε.le hεle.2.2.2 hW Qb hQb _ rfl
    (fun r ↦ (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) * (Qb *ᵥ x) r) β hβ0 hβ
  have hHv : ∀ (x' : ι → ZMod (towerSize L N K)) (ν₁ : ι),
      ‖euclideanField Hx (x', ν₁)‖ ≤ Cv * (layerScale L k Ω x')⁻¹ * β := fun x' ν₁ ↦
    (congrArg (fun V : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ ↦
      ‖euclideanField V (x', ν₁)‖) hbr).symm.trans_le (hVb x' ν₁)
  have hHg : ∀ (y : ι → ZMod (towerSize L N K)) (ν' μ : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦ Hx ((s.1, ν'), s.2)) (y, μ)‖ ≤
        Cg * (layerScale L k Ω y ^ 2)⁻¹ * β := fun y ν' μ ↦
    (congrArg (fun V : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ ↦
      ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦ V ((s.1, ν'), s.2))
        (y, μ)‖) hbr).symm.trans_le (hGb y ν' μ)
  have hBv : 0 ≤ C₀ * Bf + Bx + (Cv + Cg) * β := by positivity
  have hB1 : C₀ * Bf ≤ C₀ * Bf + Bx + (Cv + Cg) * β := by
    have := mul_nonneg (add_nonneg hCv hCg) hβ0
    linarith only [this, hBx]
  have hB2 : Bx + Cv * β ≤ C₀ * Bf + Bx + (Cv + Cg) * β := by
    have h1 := mul_nonneg hC₀ hBf
    have h2 := mul_nonneg hCg hβ0
    linarith only [h1, h2]
  have hB3 : Bx + Cg * β ≤ C₀ * Bf + Bx + (Cv + Cg) * β := by
    have h1 := mul_nonneg hC₀ hBf
    have h2 := mul_nonneg hCv hβ0
    linarith only [h1, h2]
  have hF' : ∀ y : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField F y‖ ≤
      (C₀ * Bf + Bx + (Cv + Cg) * β) * layerScale L k Ω y.1 ^ (-3 : ℤ) *
        Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y.1 z)) := fun y ↦ by
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one, _root_.zpow_neg, _root_.zpow_ofNat]
    exact (hFb y).trans (mul_le_mul_of_nonneg_right hB1 (inv_nonneg.2 (pow_nonneg (hℓ y.1).le 3)))
  have hv' : ∀ y : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField v y‖ ≤
      (C₀ * Bf + Bx + (Cv + Cg) * β) * layerScale L k Ω y.1 ^ (-1 : ℤ) *
        Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y.1 z)) := fun y ↦ by
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one, _root_.zpow_neg_one, hvx, hsub]
    exact (norm_sub_le _ _).trans (((add_le_add (hx y) (hHv y.1 y.2)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hB2 (inv_nonneg.2 (hℓ y.1).le)))
  have hDv' : ∀ (y : ι → ZMod (towerSize L N K)) (ν' μ : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦ v ((s.1, ν'), s.2)) (y, μ)‖ ≤
        (C₀ * Bf + Bx + (Cv + Cg) * β) * layerScale L k Ω y ^ (-2 : ℤ) *
          Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z)) := fun y ν' μ ↦ by
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one, _root_.zpow_neg, _root_.zpow_ofNat]
    have e1 : (fun s : (ι → ZMod (towerSize L N K)) × κ ↦ v ((s.1, ν'), s.2)) =
        (fun s ↦ x ((s.1, ν'), s.2)) - fun s ↦ Hx ((s.1, ν'), s.2) := by
      subst hvx
      rfl
    rw [e1, mulVec_sub, hsub]
    exact (norm_sub_le _ _).trans (((add_le_add (hDx y ν' μ) (hHg y ν' μ)).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_right hB3 (inv_nonneg.2 (pow_nonneg (hℓ y).le 2))))
  have h := H136 N K k Ω hgeom hkK hN.2.1 ϱ hϱ.2.1 hsep W _ hε.le hεle.2.1 hW Qb hQb _ rfl 0
    le_rfl hlam₀.le z v F hA (C₀ * Bf + Bx + (Cv + Cg) * β) hBv hF' hv' hDv'
    (fun r ↦ (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) * (Qb *ᵥ x) r) β hβ0 hβ
    z ν
  have hx' := (congrArg (fun V : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ ↦ v + V) hbr).trans
    (show v + Hx = x by rw [hvx, sub_add_cancel])
  refine (congrArg (fun V : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ ↦ ‖euclideanField
    (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ
      fun s ↦ V ((s.1, ν), s.2)) z‖) hx').symm.trans_le (h.trans ?_)
  rw [zero_mul, neg_zero, Real.exp_zero, mul_one, _root_.zpow_neg, _root_.zpow_ofNat]
  exact mul_add_mul_le_mul_add_add_of_nonneg hC₀ hC₁ hC₂ hCv hCg hBf hBx hβ0
    (inv_nonneg.2 (pow_nonneg (hℓ z).le 3))

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.projection_rate_conditions_of_two_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.projection_rate_conditions_of_two_add_le

/-- info:
'LatticeGauge.Multiscale.mul_add_mul_le_mul_add_add_of_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_add_mul_le_mul_add_add_of_nonneg

/-- info:
'LatticeGauge.Multiscale.constrainedMinimizer_oneFormOperator_mul_diagonal_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.constrainedMinimizer_oneFormOperator_mul_diagonal_mulVec_eq

/-- info:
'LatticeGauge.Multiscale.constrainedMinimizer_oneFormOperator_normalized_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.constrainedMinimizer_oneFormOperator_normalized_mulVec_eq

/-- info:
'LatticeGauge.Multiscale.exists_norm_constrainedMinimizer_mulVec_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_constrainedMinimizer_mulVec_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_norm_conjTranspose_one_sub_mulVec_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_conjTranspose_one_sub_mulVec_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_norm_covariantLaplacian_le_of_critical_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_covariantLaplacian_le_of_critical_of_plaquette
