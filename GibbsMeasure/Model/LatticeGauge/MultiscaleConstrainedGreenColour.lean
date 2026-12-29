/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerValue

/-!
# The constrained Green operator at an arbitrary colour, with its regime discharged

`IsUniformAveragingFrame.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows` bounds the
Green operator `G = T⁻¹` and the constrained Green operator `G̃ = (1 - H Q) G` under a list of
numeric conditions. Here these conditions are discharged once, at the contour frame of any unitary
colour `ρ` with `‖ρ(u) - 1‖ ≤ C_ρ ‖u - 1‖`, for every matrix `Q` of rows close to the covariant line
sums and every Hermitian part `E` of size `c_H ε`.

* `exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows_contourFrame`;
* `posDef_and_isUnit_multiscaleOneFormOperator_add_of_posDef`: positivity of `H + D R Dᴴ + Qᴴ w Q`
  and invertibility of its constraint covariance, read on the bonds of the torus.

The colour of a subspace and the adjoint colour of all self-adjoint elements are both instances;
only the rows and the Hermitian part have to be supplied at the colour in question.
-/

@[expose] public section

open Finset Matrix
open scoped Real

namespace LatticeGauge.Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [CStarAlgebra A]

attribute [local instance] instDecidableEqLevelBondRows

/-- The first summand of a constant keeps the bound: the arithmetic step for `T⁻¹`, beside
`le_of_le_of_constrainedGreen_rate_eq` for the constrained operator. -/
theorem le_add_mul_of_le_rate {n X Z Lq m B l e : ℝ} (hZ : 0 ≤ Z) (hm : 0 ≤ m) (hLq : 0 ≤ Lq)
    (hB : 0 ≤ B) (hl : 0 ≤ l) (he : 0 ≤ e) (h : n ≤ X * Lq * m * B * l * e) :
    n ≤ (X + Z) * m * Lq * B * l * e := by
  have h0 : 0 ≤ Z * m * Lq * B * l * e := by positivity
  linarith only [h, h0]

open scoped ComplexOrder in
/-- The operator `G⁻¹(Q) + H - ½ Cᴴ C` on the bonds of the torus is `H + D R Dᴴ + Qᴴ w Q`: it is
positive definite, with invertible constraint covariance `Q T⁻¹ Qᴴ`, once the latter is. -/
theorem posDef_and_isUnit_multiscaleOneFormOperator_add_of_posDef {n : ℕ} [NeZero n] (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (H T' : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hT' : T' = H + (torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) *
        multiscaleLandauProjection univ L k Ω U Q' a *
        ((torusDiffMatrix U).submatrix id Subtype.val)ᴴ +
      Qᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q)
    (hpd : T'.PosDef) (hu : IsUnit (Q * T'⁻¹ * Qᴴ).det) :
    let T := multiscaleOneFormOperator univ L k Ω U Q' Q a +
      (H - ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
        covariantCurlMatrix (Pi.single · 1) U)).submatrix Subtype.val Subtype.val
    let Q₁ := Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
    T.PosDef ∧ IsUnit (Q₁ * T⁻¹ * Q₁ᴴ).det := by
  intro T Q₁
  let e : BondOn (univ : Finset (ι → ZMod n)) κ ≃ ((ι → ZMod n) × ι) × κ :=
    Equiv.subtypeUnivEquiv fun _ ↦ Or.inl (mem_univ _)
  have hT : T = T'.submatrix e e := by
    rw [hT']
    ext i j
    simp only [T, e, multiscaleOneFormOperator, Matrix.add_apply, Matrix.sub_apply,
      submatrix_apply, Equiv.subtypeUnivEquiv_apply]
    ring
  refine ⟨hT ▸ hpd.submatrix e.injective, ?_⟩
  have hQT : Q₁ * T⁻¹ * Q₁ᴴ = Q * T'⁻¹ * Qᴴ := by
    rw [hT, inv_submatrix_equiv, show Q₁ = Q.submatrix id e from rfl, conjTranspose_submatrix,
      submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]
  rwa [hQT]

open scoped Matrix.Norms.L2Operator in
/-- **The Green operator and the constrained Green operator in the scale-weighted norms, at any
colour and every small rate**: `ρ` is a unitary representation of `unitary A` with
`‖ρ(u) - 1‖ ≤ C_ρ ‖u - 1‖`, `L ≥ 2` and `a > 0`. There are `q > 0` and `μ₀ > 0` such that for
`0 < μ ≤ μ₀` and `K_Q ≥ 0` there are `C ≥ 0`, `ε_* > 0`, `ϱ_*`, `ν_*`, all bound before the volume,
the depth, the geometry and the background, with the following property at every background with
`‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`. Let `Q` be a matrix whose rows are local at the distance
`R L^{j(c)}`, `R = 2 (d + 1) L`, compared with the covariant line sums at `ρ(W)` up to a unitary
with the parameter `q`, and of blocks at most `K_Q L^{j(c)}`; let `E` be Hermitian with
`‖(E v)(x)‖ ≤ c_H ε ℓ(x)⁻² sup_{dist(x', x) ≤ R ℓ(x)} ‖v(x')‖`. Then `T = G⁻¹(Q) + E` is invertible,
and for a source `‖f(z)‖ ≤ B ℓ(z)^p e^{-r₁ D(r(z), c)}`, `|p| ≤ 3`, `r₁ ≥ μ/256`, the fields `T⁻¹ f`
and `G̃ f` are at most `C L^{|p|} B ℓ(x)^{p+2} e^{-(μ/256) D(r(x), c)}` and their covariant
gradients at most the same with `ℓ(x)^{p+1}`. -/
theorem exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows_contourFrame [Nonempty ι]
    [Nonempty κ] (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary A, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : A) - 1‖) {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {cH : ℝ}
    (hcH : 0 ≤ cH) :
    ∃ q μ₀ : ℝ, 0 < q ∧ 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∀ KQ : ℝ, 0 ≤ KQ →
    ∃ C εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < εs ∧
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
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) <
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ Q (c, i) (x, i')) = 0) →
      (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        ∃ V : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        ∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
          ‖WithLp.toLp 2 (fun i ↦ (Q *ᵥ v) (c, i)) -
            (V : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ univ.toList L k Ω
                (fun l ↦ ρ (W l)) *ᵥ v) (c, i)))‖ ^ 2 ≤
            q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
              ∑ x ∈ univ.filter (fun x : (ι → ZMod (towerSize L N K)) × ι ↦
                ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) ≤
                    ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
                ‖euclideanField v x‖ ^ 2) →
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (x, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ)) →
    ∀ E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ, E.IsHermitian →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (E *ᵥ v) x‖ ≤ cH * ε / layerScale L k Ω x.1 ^ 2 *
          ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι // ((SimpleGraph.addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 x.1 : ℝ) ≤
              ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * layerScale L k Ω x.1},
            ‖euclideanField v b'.1‖) →
    let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (W l))
        (cellKernelMatrix L k Ω
          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ)) Q a +
      E.submatrix Subtype.val Subtype.val
    let Q₁ := Q.submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)
    IsUnit T ∧
    ∀ p : ℤ, p.natAbs ≤ 3 → ∀ (c : ι → ZMod (towerSize L N K))
      (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (B r₁ : ℝ),
      μ / 8 / 32 ≤ r₁ →
      (∀ (z : ι → ZMod (towerSize L N K)) (ν₂ : ι),
        ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (z, ν₂)‖ ≤
          B * layerScale L k Ω z ^ p *
            Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω z) c))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ : ι),
      ∀ g ∈ ({T⁻¹ *ᵥ f, ((1 - constrainedMinimizer T⁻¹ Q₁ * Q₁) * T⁻¹) *ᵥ f} : Set _),
        ‖euclideanField (fun b' ↦ g ⟨b', Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
          C * (L : ℝ) ^ p.natAbs * B * layerScale L k Ω x ^ (p + 2) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (layerCorner L k Ω x) c)) ∧
        ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (W l)) *ᵥ
            fun s ↦ g ⟨((s.1, ν₁), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
          C * (L : ℝ) ^ p.natAbs * B * layerScale L k Ω x ^ (p + 1) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (layerCorner L k Ω x) c)) := by
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ hL ha
  have hC : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK1, hεK, hK₀', hcg', hcK', hlam', hlamK', -, hεK',
    H⟩ := hΦ.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows hγ hε₀ hC hCρ hρ hL ha
  obtain ⟨ν, ϱν, hν, hνl, hνK, -, Hν⟩ :=
    exists_rate_forall_log_div_sub_one_le hd hL1 (lt_min hlam hlam') (lt_min hlamK hlamK')
  have hK4 : 0 < min (4 * K₀)⁻¹ (4 * K₀')⁻¹ :=
    lt_min (inv_pos.2 (by positivity)) (inv_pos.2 (by positivity))
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hκν' := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  obtain ⟨qr, ε₅, hqr, hε₅, HR⟩ := exists_pos_rowsRightInverse_smallness (Fintype.card ι) L
    (2 * (Fintype.card ι + 1) * L) ν Cρ
  obtain ⟨q₂, ε₃, B₀, hq₂, hq₂r, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH le_rfl hqr
  have hεc : 0 < min (min εK εK') (min ε₃ ε₅) :=
    lt_min (lt_min hεK hεK') (lt_min hε₃ hε₅)
  have hYB : 0 ≤ (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hYB' : 0 ≤ (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K' * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hP : 0 ≤ Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) := by positivity
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := min ((4 * K₀)⁻¹ / 4) ((4 * K₀')⁻¹ / 4))
    (ε₀ := min (min εK εK') (min ε₃ ε₅))
    (e₀ := cH * min (min εK εK') (min ε₃ ε₅) + 0 * 0)
    (β := 4 * Fintype.card ι * (L : ℝ) ^ 2)
    (C := Cρ)
    (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
        (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K' * layerSumConst (Fintype.card ι) L ν)))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
      2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν
    (lt_min (div_pos (inv_pos.2 (by positivity)) four_pos)
      (div_pos (inv_pos.2 (by positivity)) four_pos))
    hεc.le (add_nonneg (mul_nonneg hcH hεc.le) (mul_nonneg le_rfl le_rfl)) (by positivity) hCρ
    hP (by positivity) (by positivity) (by positivity) hκν
  have hR := HR _ hεc.le
    ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨cs, Hcs⟩ := exists_forall_rowsRightInverseEnergy_le (Fintype.card ι) L hCρ ha
    hq₂.le (Real.sqrt_nonneg _) (lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hq₂r (Real.sqrt_nonneg _))) hR)
  have hcs : 0 < cs := (Hcs 0 le_rfl hεc.le).2.1.trans_le (Hcs 0 le_rfl hεc.le).2.2
  have hκt := layerSumConst_pos (Fintype.card ι) L (by omega) (half_pos ht0)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι)) * ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) :=
    ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have hy₀0 : 0 < y₀ := by
    rw [hy₀]
    positivity
  have ha₀0 : 0 < a₀ := by
    rw [ha₀]
    positivity
  have hZ : 0 < y₀ ^ 2 * a₀ := by positivity
  have htS : 0 < min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    lt_min (by positivity) (div_pos (by positivity) (by positivity))
  refine ⟨q₂, min t (min (δ / 8) (min (ν / 2)
      (4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀)))))),
    hq₂, lt_min ht0 (lt_min (by positivity) (lt_min (half_pos hν) (by positivity))),
    fun μ hμ hμ₀ KQ hKQ ↦ ?_⟩
  have hμt : μ ≤ t := hμ₀.trans (min_le_left _ _)
  have hμδ : μ ≤ δ / 8 := hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμν : μ ≤ ν / 2 :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμS : μ ≤ 4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  have hκμ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  have hκμ8 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8)
  have hκμ16 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 2)
  have hκμ1 := layerSumConst_nonneg (Fintype.card ι) L μ
  obtain ⟨ε₄, B₄, hε₄, hB₄, HS⟩ := exists_pos_bootstrapSmallness_local_le hcp hκμ
    (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg (L : ℝ)) hCρ
    (Nat.cast_nonneg (Fintype.card κ)) (Real.sqrt_nonneg (Fintype.card κ)) hcH le_rfl
    (x := μ / 4 * (2 * Fintype.card ι + 2))
    (y := μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) * L + 2 * Fintype.card ι))
  have hLp : 0 ≤ (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| := Real.rpow_nonneg (Nat.cast_nonneg L) _
  obtain ⟨X₀, hX₀d⟩ : ∃ X₀ : ℝ, X₀ = 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
      (1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
        (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
            Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
              Fintype.card ι)) *
            (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
              Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
                Fintype.card ι))) +
          c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * (c_K * layerSumConst (Fintype.card ι) L ν) *
          (c_g * L * layerSumConst (Fintype.card ι) L ν) *
          layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) := ⟨_, rfl⟩
  have hX₀ : 0 ≤ X₀ := by
    rw [hX₀d]
    positivity
  have hQ₀ : 0 ≤ KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
      Fintype.card ι)) := mul_nonneg hKQ (Real.exp_pos _).le
  have hY₀ : 0 ≤ Fintype.card ι * (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) ^
      Fintype.card ι * KQ * (L : ℝ) ^ 2 * Real.exp (μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) :
        ℝ) + 1) * L + Fintype.card ι)) := by
    positivity
  have h2 : 0 ≤ 2 * (Fintype.card ι : ℝ) * layerSumConst (Fintype.card ι) L (μ / 8 / 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hκμ16
  have hκμ32 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 4 / 2)
  have h4 : 0 ≤ 2 * (Fintype.card ι : ℝ) * layerSumConst (Fintype.card ι) L (μ / 8 / 4 / 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hκμ32
  have h64 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 64)
  have hcs2 : 0 ≤ 2 * cs * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| :=
    mul_nonneg (mul_nonneg (by norm_num) hcs.le) hLp
  have hZ₀ : 0 ≤ X₀ * layerSumConst (Fintype.card ι) L (μ / 8) *
      (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι))) * (2 * cs * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (μ / 8 / 2)) *
      (Fintype.card ι * (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) ^ Fintype.card ι *
        KQ * (L : ℝ) ^ 2 * Real.exp (μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) *
          L + Fintype.card ι))) * X₀ * (L : ℝ) ^ 2 *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (μ / 8 / 4 / 2)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg hX₀ hκμ8) hQ₀) hcs2) (sq_nonneg _)) h2) hY₀) hX₀) (sq_nonneg _)) h4
  refine ⟨(X₀ + X₀ * layerSumConst (Fintype.card ι) L (μ / 8) *
      (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι))) * (2 * cs * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (μ / 8 / 2)) *
      (Fintype.card ι * (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) ^ Fintype.card ι *
        KQ * (L : ℝ) ^ 2 * Real.exp (μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) *
          L + Fintype.card ι))) * X₀ * (L : ℝ) ^ 2 *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (μ / 8 / 4 / 2))) *
      layerSumConst (Fintype.card ι) L (μ / 8 / 64),
    min (min (min εK εK') (min ε₃ ε₅)) ε₄,
    max (max (max ϱK ϱK') ϱν)
      (max (max (2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L)
          (2 * Fintype.card ι * ((L : ℝ) + 2) + 3))
        (max (max (4 * Fintype.card ι * (L : ℝ)) (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L))
          (max (max (1 + 4 * Fintype.card ι * Real.log L / (t / 2))
              (1 + 16 * Fintype.card ι * Real.log L / μ))
            (max (max (1 + 4 * Fintype.card ι * Real.log L / (μ / 8))
                (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 2)))
              (max (1 + 2 * |1 - (Fintype.card ι : ℝ) / 2| * Real.log L /
                  min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))))
                (max (1 + 2 * 8 * Real.log L / (μ / 4))
                  (max (max (1 + 2 * 8 * Real.log L / (μ / 16))
                      (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 4 / 2)))
                    (max (1 + 2 * 3 * Real.log L / (μ / 8 / 32))
                      (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 64)))))))))),
    max ν₀ (12 * L + 16 * Fintype.card ι + 16), ?_, lt_min hεc hε₄,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs' hW Q hQ1 hQ2 hQ3 E hE hE' ↦ ?_⟩
  · exact mul_nonneg (add_nonneg hX₀ hZ₀) h64
  simp only [max_le_iff] at hϱ hN
  obtain ⟨⟨⟨hϱK, hϱK'⟩, hϱν⟩, ⟨hϱR, hϱA⟩, ⟨hϱA₂, hϱA₃⟩, ⟨hϱ', hϱμ⟩, ⟨hϱ8, hϱH⟩,
    hϱS, hϱ8θ, ⟨hϱG, hϱGc⟩, hϱ3, hϱ64⟩ := hϱ
  obtain ⟨hN₀, hN₃⟩ := hN
  have hϱ1 : 1 < ϱ := hϱK1.trans_le hϱK
  have hε' : ε ≤ min (min εK εK') (min ε₃ ε₅) := hεs'.trans (min_le_left _ _)
  have hεε₄ : ε ≤ ε₄ := hεs'.trans (min_le_right _ _)
  have hεK1 : ε ≤ εK := hε'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεK2 : ε ≤ εK' := hε'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεε₃ : ε ≤ ε₃ := hε'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN₃
  obtain ⟨hrl, hrc⟩ := Hν ϱ hϱν
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1 hμ hϱμ
  have hcond8 := counting_le_of_one_add_le (Fintype.card ι) (div_pos hμ (by norm_num)) hϱ8
  have hcH8 := counting_le_of_one_add_le (Fintype.card ι)
    (div_pos (div_pos hμ (by norm_num)) (by norm_num)) hϱH
  have hcond' := counting_le_of_one_add_le (Fintype.card ι) (half_pos ht0) hϱ'
  have hθS := mul_log_div_sub_one_le_half_of_one_add_le htS hϱ1 hϱS
  have h8a : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ (by norm_num)) hϱ1 hϱ8θ).trans_eq
      (by ring)
  have hθG' : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 / 4 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ (by norm_num)) hϱ1 hϱG).trans_eq
      (by ring)
  have hcG' := counting_le_of_one_add_le (Fintype.card ι)
    (div_pos (div_pos (div_pos hμ (by norm_num)) (by norm_num)) (by norm_num)) hϱGc
  have h3θ' : 3 * (Real.log L / (ϱ - 1)) ≤ μ / 8 / 64 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos (div_pos hμ (by norm_num))
      (by norm_num)) hϱ1 hϱ3).trans_eq (by ring)
  have h64' := counting_le_of_one_add_le (Fintype.card ι)
    (div_pos (div_pos hμ (by norm_num)) (by norm_num)) hϱ64
  have hHc := Hcs ε hε0 hε'
  have hst := min_div_four_mul_mul_le_of_le (half_pos ht0).le hHc.2.1 hHc.2.2 hZ
  have hμ8C := (show μ / 8 ≤ min (t / 2 / 2) (Real.exp 1 * (t / 2) /
      (4 * cs * (y₀ ^ 2 * a₀))) / 2 by linarith only [hμS]).trans
    (div_le_div_of_nonneg_right hst (by norm_num))
  have hrH := min_eq_left hμ8C
  have he0 : 0 ≤ cH * ε + 0 * 0 := add_nonneg (mul_nonneg hcH hε0) (mul_nonneg le_rfl le_rfl)
  have he1 : cH * ε + 0 * 0 ≤ cH * min (min εK εK') (min ε₃ ε₅) + 0 * 0 :=
    add_le_add_left (mul_le_mul_of_nonneg_left hε' hcH) _
  have key := H N K k Ω univ.toList hgeom hkK (Nat.zero_le _) hV.2.2.1 hN₀ (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱK hV.2.2.2 hϱK' (by linarith only [hϱA]) hϱA₂ hϱA₃
    hsep contourFamily isContourChoice_contourFamily W ε hε0 hεK1 hεK2 hW
    (2 * (Fintype.card ι + 1) * L) hϱR ν hν hrc ν hν (hνl.trans (min_le_left _ _))
    (hνK.trans (min_le_left _ _)) hrl (hνl.trans (min_le_right _ _))
    (hνK.trans (min_le_right _ _)) hrc Q q₂ KQ hq₂.le hKQ hQ1 hQ2 hQ3 E
    (cH * ε + 0 * 0) he0 hE (by simpa only [zero_mul, add_zero] using hE')
    ((HQ ε 0 hε0 hεε₃ le_rfl hB₀.le).trans (min_le_left _ _))
    ((HQ ε 0 hε0 hεε₃ le_rfl hB₀.le).trans (min_le_right _ _)) t ht0.le ht1 htν
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_right hYB') _)
      (min_le_left _ _) (HB ε _ hε0 hε' he0 he1))
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_left hYB) _)
      (min_le_right _ _) (HB ε _ hε0 hε' he0 he1))
    μ hμ hμt (by linarith only [hμδ]) (by linarith only [hμν]) hθμ hcondμ
    (HS ε 0 hε0 hεε₄ le_rfl hB₄.le) hcond8 _ _ rfl rfl hHc.1 (t / 2) (half_pos ht0)
    (by linarith only []) hcond' _ y₀ a₀ rfl hy₀ ha₀
    (hθS.trans (div_le_div_of_nonneg_right hst (by norm_num))) (le_min h8a (h8a.trans hμ8C))
    (hcH8.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (le_min le_rfl hμ8C) (by norm_num)) (by norm_num))
      (by linarith only [hϱ1])))
    (by rw [hrH]; exact hθG') (by rw [hrH]; exact hcG') (by rw [hrH]; exact h3θ')
    (by rw [hrH]; exact h64')
  subst hX₀d
  refine ⟨key.1, fun p hp c f B r₁ hr₁ hf x ν₁ g hg ↦ ?_⟩
  have hB0 : 0 ≤ B := nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hf x ν₁)) (Real.exp_pos _))
      (zpow_pos (layerScale_pos (k := k) (Ω := Ω) (by omega) x) _)
  have hl : ∀ p : ℤ, 0 ≤ layerScale L k Ω x ^ p := fun p ↦
    zpow_nonneg (layerScale_pos (k := k) (Ω := Ω) (by omega) x).le p
  have hLq : 0 ≤ (L : ℝ) ^ p.natAbs := pow_nonneg (Nat.cast_nonneg L) _
  obtain ⟨⟨k₁, k₂⟩, k₃, k₄⟩ := key.2 p hp c f B r₁
    ((div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans hr₁) hf x ν₁
  rcases hg with rfl | rfl
  · rw [hrH] at k₁ k₂
    exact ⟨le_add_mul_of_le_rate hZ₀ h64 hLq hB0 (hl _) (Real.exp_pos _).le k₁,
      fun μ' ↦ le_add_mul_of_le_rate hZ₀ h64 hLq hB0 (hl _) (Real.exp_pos _).le (k₂ μ')⟩
  · exact ⟨le_of_le_of_constrainedGreen_rate_eq (layerSumConst (Fintype.card ι) L) hrH hHc.2.2
        hX₀ hκμ8 hQ₀ hLp (sq_nonneg _) h2 hY₀ h4 hLq h64 hB0 (hl _) k₃,
      fun μ' ↦ le_of_le_of_constrainedGreen_rate_eq (layerSumConst (Fintype.card ι) L) hrH
        hHc.2.2 hX₀ hκμ8 hQ₀ hLp (sq_nonneg _) h2 hY₀ h4 hLq h64 hB0 (hl _) (k₄ μ')⟩

end LatticeGauge.Multiscale
