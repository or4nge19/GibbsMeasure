/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormOperatorRows
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFramePointwise
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameSecondDifference
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCovarianceBackground

/-!
# The Green operator of the `1`-forms for a class of rows

For a uniformly averaging frame family (`IsUniformAveragingFrame`) on the tower torus with the bonds
of the levels, let the rows `Q` read only the ball of radius `R m_c` of their corners, be close,
row by row, to unitary images of the covariant line sums `Q(U)`,
`‖(Q v)_c - W_c (Q(U) v)_c‖² ≤ q² m_c^{d+2} ∑_{dist(b, y_c) ≤ R m_c} ‖v_b‖²`, and have colour
blocks at most `K_Q m_c`, and let `E` be Hermitian in the sup form
`‖(E v)(b)‖ ≤ e ℓ(b)⁻² sup_{dist(b', b) ≤ R ℓ(b)} ‖v(b')‖`.

* `IsUniformAveragingFrame.exists_pointwise_inv_add_le_of_rows`: the operator
  `T = G⁻¹(Q) + E` of the `1`-forms is invertible and `T⁻¹` has the value and covariant gradient
  bounds of T. Bałaban, CMP 99 (1985), 389, (3.42), entries 1 and 2, p. 397, with decay from the
  corner of the support of the datum: the frame theorem
  `IsUniformAveragingFrame.exists_pointwise_inv_add_le_local` at the rows `Q`, the averaged part
  `0` and the local part `E`, every premise on the rows and on `E` discharged from the hypotheses
  above; `exists_pointwise_inv_add_le_of_rows_contourFrame_const_univ`: its hypotheses hold
  jointly at the print's frame, the constant domains, the trivial field, `Q(1)` and `E = 0`.
* `IsUniformAveragingFrame.exists_blockNorm_inv_lineCovariance_add_le_of_rows`: the blocks of the
  inverse of the normalised coarse covariance `Ĉ = W₁^{1/2} Q (G⁻¹ + E)⁻¹ Q* W₁^{1/2}` decay
  exponentially in the layer distance of the anchors (CMP 99 (3.132), p. 422, in normalised
  coordinates): `Multiscale.blockNorm_inv_lineCovariance_multiscaleOneFormOperator_add_le` with its
  premises discharged from the hypotheses above and the right inverse of the rows, through
  `Multiscale.re_star_dotProduct_multiscaleOneFormOperator_add_le_two_mul` (the energy with `E`
  from the energy without it),
  `Multiscale.blockSchurNorm_scale_inv_mul_scale_inv_le_of_blockNorm_le` (the block Schur norm of
  a scaled matrix from the decay of its blocks) and
  `Multiscale.blockSchurNorm_scale_submatrix_scale_le_of_rows` (the normalised rows on the
  `1`-forms of the torus);
  `exists_blockNorm_inv_lineCovariance_add_le_of_rows_contourFrame_const_univ`: its hypotheses hold
  jointly at the print's frame, the constant domains, the trivial field, `Q(1)` and `E = 0`.
* `IsUniformAveragingFrame.exists_blockNorm_scale_inv_lineCovariance_scale_le_of_rows`: the coarse
  kernel `m (Q (G⁻¹ + E)⁻¹ Q*)⁻¹ m` in the print's weights of (3.132), `m_{c₁}⁻² m_{c₂}^{-d}`, with
  decay in the layer distance of the anchors
  (`Multiscale.blockNorm_scale_mul_inv_mul_scale_le_ratio` after the theorem above);
  `exists_blockNorm_scale_inv_lineCovariance_scale_le_of_rows_contourFrame_const_univ`: its
  hypotheses hold jointly at the same data.
* `IsUniformAveragingFrame.exists_blockSchurNorm_constrainedMinimizer_add_le_of_rows`: `Ĉ` is
  invertible and the constrained minimiser `H = (G⁻¹ + E)⁻¹ Q* (Q (G⁻¹ + E)⁻¹ Q*)⁻¹` (the print's
  `H` of (3.126)) has `𝒩_{σ'}(S⁻¹ H W₁^{-1/2}) ≤ a₀ y₀ 4 d c κ_{σ'}`, the first bound of (3.133) in
  the block
  Schur algebra (`Multiscale.blockSchurNorm_constrainedMinimizer_multiscaleOneFormOperator_add_le`);
  `exists_blockSchurNorm_constrainedMinimizer_add_le_of_rows_contourFrame_const_univ`: its
  hypotheses hold jointly at the same data.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

attribute [local instance] instDecidableEqLevelBondRows

open scoped Matrix.Norms.L2Operator in
/-- **The first two inequalities of CMP 99b (3.42) for every uniformly averaging frame family, a
class of rows and a Hermitian local part in the sup form** (REDUCTION of T. Bałaban, CMP 99 (1985),
389, (3.42), entries 1 and 2, p. 397, to the hypotheses on the rows `Q` and on `E` below and the
regime; everything else proved; AGAINST THE PRINT, FIRST: Theorem 3.3, p. 399, states (3.42) for
`G` on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`, here the torus; the plaquettes only, in
the place of (3.35)): the frame theorem `IsUniformAveragingFrame.exists_pointwise_inv_add_le_local`
at the matrix of the `1`-form averages `Q`, the averaged part `0` (whose row-to-cell bound holds
with `v_E = 0`) and the local part `E`. For rows `Q` that read the ball of radius `R m_c` of their
corners, are close to unitary images of the covariant line sums (`q₂`) and have colour blocks at
most `K_Q m_c`, and a Hermitian `E` in the sup form of radius `R` and constant `e`, its premises
are discharged: the block Schur norm of `S E S`, `e₀ = L √#κ e e^{2 ν (R L + 2 d)} κ_ν`
(`Multiscale.blockSchurNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup`); the range
`R_l = R L + 2 d` and the row sums `√#κ L² e` of the local part
(`Multiscale.layerDist_layerCorner_le_of_norm_euclideanField_mulVec_le_iSup`,
`Multiscale.sum_norm_apply_mul_layerScale_sq_le_of_norm_euclideanField_mulVec_le_iSup`); the mass
of the rows `m_Q = y²`, `y = √(2 a (1 + q₂² L²)) e^{(ν + σ) R_D} (1 + 2 d) κ_σ`
(`Multiscale.blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows`); the lower bound at
`K₃ = 4 K₀` (`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_of_iSup`); the row-to-cell
bound of the mass term,
`v_Q = √a K_Q √(L^{d+2}) √(2 a (1 + q₂² L²)) e^{2 μ R_D} 2 d κ_σ e^{σ R_D}`, `R_D = (R + 1) L + d`
(`Multiscale.norm_euclideanField_scale_mass_scale_mulVec_le_of_rows`). The constants
`K₀, c_p, δ, c_g, c_K, λ, λ_K, ϱ_K, ε_K, ν₀` are chosen before the volume, the geometry, the contour
family, the field, the rows and `E`; the conclusion is that of the frame theorem (`IsUnit T`, the
value bound `ℓ(x)² e^{-(μ/4) D}` and the covariant gradient bound `ℓ(x) e^{-(μ/4) D}`, times
`2 c_p κ_{μ/4} F₀ M₀`) with `F₀` at `K₃ = 4 K₀`, `v_Q` above and `v_E = 0`. Regime-dependent
premises: the separation `ϱ`, the counting conditions, the smallness of `ε`, `q₂` and `e`, the
budget at `t`, the rate conditions at `μ` and the smallness of the bootstrap. -/
theorem IsUniformAveragingFrame.exists_pointwise_inv_add_le_of_rows [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ K₀ c_p δ c_g c_K lam lamK ϱK εK : ℝ, ∃ ν₀ : ℕ, 0 < K₀ ∧ 0 ≤ c_p ∧ 0 < δ ∧ 0 ≤ c_g ∧
    0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (o : List ι), IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N →
      4 * L ^ k ≤ towerSize L N K → ν₀ ≤ N → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱK ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ R : ℕ, 2 * ((R : ℝ) + 1) * L ≤ ϱ → ∀ σ : ℝ, 0 < σ →
      2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      ∀ (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (q₂ KQ : ℝ), 0 ≤ KQ →
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) →
          (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0) →
      (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        ∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
          ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : EuclideanSpace ℂ κ) -
              ((Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
                EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 fun i ↦
                (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l))) *ᵥ v) (c, i))‖ ^ 2 ≤
            q₂ ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
              ∑ b ∈ univ.filter (fun b : (ι → ZMod (towerSize L N K)) × ι ↦
                ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) ≤
                  (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2) →
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (b, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ)) →
      ∀ (E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), 0 ≤ e → E.IsHermitian →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (E *ᵥ v) b‖ ≤ e / layerScale L k Ω b.1 ^ 2 *
          ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι //
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 b.1 : ℝ) ≤
              (R : ℝ) * layerScale L k Ω b.1}, ‖euclideanField v b'.1‖) →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * e ≤ (4 * K₀)⁻¹ →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ)) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * e * Real.exp (2 * ν * ((R : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀)⁻¹ / 4 →
      ∀ μ : ℝ, 0 < μ → μ ≤ t → 8 * μ ≤ δ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * e) *
            Real.exp (μ / 4 * ((R : ℝ) * L + 2 * Fintype.card ι))) ≤ 1 / 2 →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) Q a +
        E.submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ *
          Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * (((R : ℝ) + 1) * L + Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
                Real.exp (σ * (((R : ℝ) + 1) * L + Fintype.card ι))) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω x ^ 2 *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω x *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  obtain ⟨c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, h0, h1, h2, h3, h4, h5, h6, h7, H⟩ :=
    hΦ.exists_pointwise_inv_add_le_local hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨K₀, ϱ₀, ε₂, hK₀, hε₂, H8⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_of_iSup hΦ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, max ϱK ϱ₀, min εK ε₂, ν₀, hK₀, h0, h1, h2, h3, h4, h5,
    lt_max_of_lt_left h6, lt_min h7 hε₂, fun N K _ k Ω o hgeom hkK hM' h4L hN ho ho' ϱ hϱ hsep
      F hF U ε hε hεε hU R hR σ hσ hcond ν hν hνl hνK hθ hcondν Q q₂ KQ hKQ hB1 hB2a hB2b E e
      he hH hE1 hβe t ht ht1 htν hbud μ hμ hμt hμδ hμν hθμ hcondμ hsmall ↦ ?_⟩
  have hϱK' : ϱK ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ₀' : ϱ₀ ≤ ϱ := (le_max_right _ _).trans hϱ
  have hϱ1 : 1 < ϱ := h6.trans_le hϱK'
  have hϱR : 2 * (R : ℝ) * L ≤ ϱ := by
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    linarith
  have hκσ := layerSumConst_nonneg (Fintype.card ι) L σ
  have hE := blockSchurNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup hgeom hϱ1
    hsep (Nat.cast_nonneg R) hϱR he hν hcondν E hH hE1
  have hQd := blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows o hgeom hϱ1 hsep hR
    hσ hcond hν.le (fun l ↦ ρ (φ (U l))) ha.le Q hB1 hB2a
  have hvQ : 0 ≤ √a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
      √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp (2 * μ * (((R : ℝ) + 1) * L + Fintype.card ι)) *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L + Fintype.card ι))) := by positivity
  have key := H N K k Ω hgeom hkK hM' hN ϱ hϱK' hsep o ho ho' F hF U ε hε
    (hεε.trans (min_le_left _ _)) hU ν hν hνl hνK hθ hcondν (4 * K₀) _ _ t (by positivity) ht ht1
    htν hbud 0 E (by rw [zero_add]; exact hE) ((R : ℝ) * L + 2 * Fintype.card ι)
    (√(Fintype.card κ) * (L : ℝ) ^ 2 * e) (by positivity)
    (fun b b' h ↦ layerDist_layerCorner_le_of_norm_euclideanField_mulVec_le_iSup hgeom hsep
      (Nat.cast_nonneg R) hϱR E hE1 b b' h)
    (fun b ↦ sum_norm_apply_mul_layerScale_sq_le_of_norm_euclideanField_mulVec_le_iSup
      hgeom.one_le hgeom.nested hsep (Nat.cast_nonneg R) hϱR he E hE1 b) Q hQd
    (fun v ↦ by
      rw [zero_add]
      exact H8 N K k Ω o hgeom hkK hM' h4L ho ho' ϱ hϱ₀' hsep F hF U ε hε
        (hεε.trans (min_le_right _ _)) hU R hR σ hσ hcond Q q₂ hB2a E e he hH hE1 hβe v)
    _ 0 μ hvQ le_rfl hμ hμt hμδ hμν hθμ hcondμ hsmall
    (fun w x ν' ↦ norm_euclideanField_scale_mass_scale_mulVec_le_of_rows o hgeom hϱ1 hsep hR hσ
      hcond (fun l ↦ ρ (φ (U l))) ha.le hKQ hμ.le Q hB1 hB2a hB2b w x ν')
    (fun w x ν' ↦ by
      have h0 : euclideanField (0 : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x, ν') = 0 := by
        rw [euclideanField]
        exact WithLp.toLp_zero 2
      simp only [mul_zero, zero_mul, zero_mulVec, h0, norm_zero, le_refl])
  rw [zero_add, add_zero] at key
  exact key

/-- **Witness of the hypotheses of `IsUniformAveragingFrame.exists_pointwise_inv_add_le_of_rows`,
jointly**: for the frame family of the print's average in a representation `ρ`
(`exists_isUniformAveragingFrame_contourFrame`, the group `unitary B` itself), on the tower torus
of side `N L^k` for every `N ≥ ν₀` with `N ≥ 4` (`ν₀` the theorem's) with the constant domains
`Ω j = univ` (`isMultiscaleGeometry_const_univ_and_separated`), at the trivial gauge field with
`ε = 0`, the rows `Q = Q(1)` (`levelLineSumMatrix_block_eq_zero_of_lt_dist` at `R = d + 1`,
`W_c = 1`, `q₂ = 0`, `norm_levelLineSumMatrix_block_le` at `K_Q = 1`), `E = 0`, `e = 0`, the rate
`σ = ν` of `Multiscale.exists_rate_of_one_add_le` at `1 + 16 d log L / min λ λ_K`, the budget rate
`t = min (min (1/2) (ν/2)) ((4 K₀)⁻¹ / (4 C₁))` (`conjugationBudget_le_of_le`), `μ = min t (δ/8)`
and the separation `ϱ = max ϱ_K (max (1 + 16 d log L / min λ λ_K) (max (1 + 16 d log L / μ)
(2 (d + 2) L)))` (`Multiscale.bootstrap_rate_conditions_of_one_add_le`), all the hypotheses hold
together, for every depth `k`, ordering `o` and contour family `F`; the conclusion's first conjunct
is stated.
Exercises: (i) premise satisfiability only. The smallness of `q₂`, `e`, `ε`, `t` and `μ` and the
size of `ϱ` are regime-dependent. -/
theorem exists_pointwise_inv_add_le_of_rows_contourFrame_const_univ
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) {Cρ : ℝ}
    (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ν₀ : ℕ, ∀ (N : ℕ) [NeZero N], ν₀ ≤ N → 4 ≤ N → ∀ (k : ℕ) (o : List ι), o.Nodup →
      (∀ μ, μ ∈ o) → ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      IsUnit (multiscaleOneFormOperator univ L k (fun _ ↦ univ)
          (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
          (cellKernelMatrix L k (fun _ ↦ univ) (fun c x ↦ contourFrame _ L N k F
            (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
            (layer k (fun _ ↦ univ) c) x ρ))
          (levelLineSumMatrix univ o L k (fun _ ↦ univ)
            (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) a +
        (0 : Matrix (((ι → ZMod (towerSize L N k)) × ι) × κ)
          (((ι → ZMod (towerSize L N k)) × ι) × κ) ℂ).submatrix Subtype.val Subtype.val) := by
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ hL ha
  have hC : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, hK₀, -, hδ, -, hcK, hlam, hlamK, -, hεK,
    H⟩ := hΦ.exists_pointwise_inv_add_le_of_rows hγ hε₀ hC hCρ hρ hL ha
  refine ⟨ν₀, fun N _ hN h4 k o ho ho' F hF ↦ ?_⟩
  have hL1 : 1 ≤ L := by omega
  have hLn : L ^ k ∣ towerSize L N k := ⟨N, towerSize_eq k⟩
  have h4L : 4 * L ^ k ≤ towerSize L N k := by
    rw [towerSize_eq]
    exact (Nat.mul_comm 4 (L ^ k)).le.trans (Nat.mul_le_mul_left _ h4)
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hd' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hd
  have hL1' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hlog : 0 < Real.log L := Real.log_pos hL1'
  have hm : 0 < min lam lamK := lt_min hlam hlamK
  obtain ⟨ν, hν, hνl, hνK, hθ₂, hcond₂⟩ := Multiscale.exists_rate_of_one_add_le hd hL1' hlam
    hlamK (ϱ := 1 + 16 * Fintype.card ι * Real.log L / min lam lamK) le_rfl
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hK4 : (0 : ℝ) < (4 * K₀)⁻¹ := inv_pos.2 (by positivity)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = Real.exp (2 * Fintype.card ι * ν) *
      (2 * Fintype.card ι + 2 / ν) := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℝ, m₁ = (√(2 * a * (1 + (0 : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((ν + ν) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν) := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]
    positivity
  have hm₁0 : 0 ≤ m₁ := by
    rw [hm₁]
    positivity
  have hC1 : 0 < 2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
      (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹) := by positivity
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = min (min (1 / 2) (ν / 2)) ((4 * K₀)⁻¹ /
      (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
        (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹)))) := ⟨_, rfl⟩
  have ht : 0 < t := by
    rw [ht_def]
    exact lt_min (lt_min (by norm_num) (half_pos hν)) (div_pos hK4 (by positivity))
  have ht1 : t ≤ 1 / 2 := by
    rw [ht_def]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have htν : t ≤ ν / 2 := by
    rw [ht_def]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have htB : t ≤ (4 * K₀)⁻¹ / (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 +
      4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹))) := by
    rw [ht_def]
    exact min_le_right _ _
  have he₀ : (L : ℝ) * √(Fintype.card κ) * 0 *
      Real.exp (2 * ν * ((((Fintype.card ι + 1 : ℕ) : ℝ)) * L + 2 * Fintype.card ι)) *
        layerSumConst (Fintype.card ι) L ν ≤ (4 * K₀)⁻¹ := by
    rw [mul_zero, zero_mul, zero_mul]
    exact hK4.le
  have hbud := conjugationBudget_le_of_le (Nat.cast_nonneg (Fintype.card ι))
    (sq_nonneg (L : ℝ)) hCρ hc₁0 le_rfl he₀ ht.le (ht1.trans (by norm_num)) hC1 htB
  rw [hc₁, hm₁] at hbud
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ, μ = min t (δ / 8) := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμ_def]
    exact lt_min ht (by positivity)
  have hμt : μ ≤ t := by
    rw [hμ_def]
    exact min_le_left _ _
  have hμ8 : μ ≤ δ / 8 := by
    rw [hμ_def]
    exact min_le_right _ _
  obtain ⟨ϱ, hϱ_def⟩ : ∃ ϱ : ℝ, ϱ = max ϱK (max (1 + 16 * Fintype.card ι * Real.log L /
      min lam lamK) (max (1 + 16 * Fintype.card ι * Real.log L / μ)
        (2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L))) := ⟨_, rfl⟩
  have hϱK' : ϱK ≤ ϱ := by
    rw [hϱ_def]
    exact le_max_left _ _
  have hϱ₂ : 1 + 16 * Fintype.card ι * Real.log L / min lam lamK ≤ ϱ := by
    rw [hϱ_def]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hϱμ : 1 + 16 * Fintype.card ι * Real.log L / μ ≤ ϱ := by
    rw [hϱ_def]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hϱR : 2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L ≤ ϱ := by
    rw [hϱ_def]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hϱ₂1 : 0 < 16 * (Fintype.card ι : ℝ) * Real.log L / min lam lamK :=
    div_pos (by positivity) hm
  have hθ : Real.log L / (ϱ - 1) ≤ ν :=
    (div_le_div_of_nonneg_left hlog.le (by linarith) (by linarith)).trans hθ₂
  have hcondν : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) :=
    hcond₂.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1' hμ hϱμ
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn ϱ
  have h0 : ∀ b : (ι → ZMod (towerSize L N k)) × ι,
      euclideanField (0 : ((ι → ZMod (towerSize L N k)) × ι) × κ → ℂ) b = 0 := fun b ↦ by
    rw [euclideanField]
    exact WithLp.toLp_zero 2
  exact (H N k k (fun _ ↦ univ) o hgeom le_rfl (Nat.zero_le _) h4L hN ho ho' ϱ hϱK' hsep F hF 1
    0 le_rfl hεK.le (fun p ↦ by simp [plaquetteHolonomy, squareHolonomy]) (Fintype.card ι + 1)
    hϱR ν hν hcondν ν hν hνl hνK hθ hcondν
    (levelLineSumMatrix univ o L k (fun _ ↦ univ)
      (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) 0 1
    zero_le_one
    (fun c b h ↦ levelLineSumMatrix_block_eq_zero_of_lt_dist o hgeom _ c b (by
      push_cast at h
      exact h))
    (fun c ↦ ⟨1, fun w ↦ by simp⟩) (fun c b ↦ norm_levelLineSumMatrix_block_le o _ c b) 0 0
    le_rfl isHermitian_zero
    (fun w b ↦ by
      rw [zero_mulVec, h0 b, norm_zero]
      exact mul_nonneg (div_nonneg le_rfl (sq_nonneg _))
        (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
    (by simpa using hK4.le) t ht.le ht1 htν hbud μ hμ hμt (by linarith) (by linarith) hθμ hcondμ
    (by norm_num)).1

/-- **The energy of the operator of the `1`-forms with a part `E`, from the energy without it**:
on the `1`-forms `BondOn univ κ` of the torus, if `∑ ℓ⁻² ‖v‖² ≤ K Re ⟨v, T v⟩` for every `v`
(`K > 0`, `T` the operator of the `1`-forms with the kernel `Q'` and the rows `Q`), the form of
`E` has `‖⟨w, E w⟩‖ ≤ β ∑ ℓ⁻² ‖w‖²` on the `1`-form coordinates (`β ≥ 0`) and `K β ≤ 1`, then
`Re ⟨v, (T + E) v⟩ ≤ 2 Re ⟨v, T v⟩` for every `v`, `E` compressed to `BondOn univ κ`:
`Re ⟨v, E v⟩ ≤ β ∑ ℓ⁻² ‖v‖² ≤ K β Re ⟨v, T v⟩ ≤ Re ⟨v, T v⟩` (`star_dotProduct_submatrix_mulVec`,
`extend_val_bondOn_univ`). -/
theorem Multiscale.re_star_dotProduct_multiscaleOneFormOperator_add_le_two_mul {n : ℕ} [NeZero n]
    {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (a : ℝ) {K β : ℝ} (hK : 0 < K) (hβ : 0 ≤ β) (hKβ : K * β ≤ 1)
    (hmodel : ∀ v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        K * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω U Q' Q a *ᵥ v)))
    (E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hE : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      ‖star w ⬝ᵥ (E *ᵥ w)‖ ≤ β * ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2)
    (v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) :
    RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U Q' Q a +
        E.submatrix Subtype.val Subtype.val) *ᵥ v)) ≤
      2 * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω U Q' Q a *ᵥ v)) := by
  obtain ⟨w, hw⟩ : ∃ w : ((ι → ZMod n) × ι) × κ → ℂ,
      w = fun p ↦ v ⟨p, Or.inl (mem_univ _)⟩ := ⟨_, rfl⟩
  have hv : v = fun i ↦ w i.1 := by
    rw [hw]
  have hbij : Function.Bijective
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) :=
    ⟨Subtype.val_injective, fun p ↦ ⟨⟨p, Or.inl (mem_univ _)⟩, rfl⟩⟩
  have hS : ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 =
      ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2 := by
    rw [hv]
    exact Fintype.sum_bijective _ hbij _ _ fun _ ↦ rfl
  have hEv : star v ⬝ᵥ (E.submatrix Subtype.val Subtype.val *ᵥ v) = star w ⬝ᵥ (E *ᵥ w) := by
    rw [hv, star_dotProduct_submatrix_mulVec Subtype.val_injective, extend_val_bondOn_univ]
  have hsplit : RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U Q' Q a +
      E.submatrix Subtype.val Subtype.val) *ᵥ v)) =
      RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω U Q' Q a *ᵥ v)) +
        RCLike.re (star v ⬝ᵥ (E.submatrix Subtype.val Subtype.val *ᵥ v)) := by
    rw [add_mulVec, dotProduct_add, map_add]
  have h1 := hmodel v
  rw [hS] at h1
  have h2 : RCLike.re (star v ⬝ᵥ (E.submatrix Subtype.val Subtype.val *ᵥ v)) ≤
      β * ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2 := by
    rw [hEv]
    exact (RCLike.re_le_norm _).trans (hE w)
  have hS0 : 0 ≤ ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2 :=
    sum_nonneg fun p _ ↦ mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (sq_nonneg _)
  have hA : 0 ≤ RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω U Q' Q a *ᵥ v)) :=
    (mul_nonneg_iff_of_pos_left hK).1 (hS0.trans h1)
  have p1 := mul_le_mul_of_nonneg_left h1 hβ
  have p2 := mul_le_mul_of_nonneg_right hKβ hA
  rw [hsplit]
  linarith

open scoped Matrix.Norms.L2Operator in
/-- **The block Schur norm of a scaled matrix from the decay of its blocks between corners**: on a
multiscale geometry separated at `ϱ > 1`, for a matrix `M` on the `1`-forms `BondOn univ κ` whose
scaled form `S⁻¹ M S⁻¹` (`S = diag ℓ`, blocks the cells of the base sites) has blocks
`|S⁻¹ M S⁻¹|(y, z) ≤ c e^{-r D(y, z)}` for every corner `z`, `c ≥ 0`, `r ≥ 2 ν`, `ν > 0` and the
counting condition at `ν`, the block Schur norm at the rate `ν` of `S⁻¹ M S⁻¹` is at most
`c κ_ν` (`Multiscale.blockSchurNorm_expWeight_layerDist_le`; the scale written `(ℓ : ℂ)⁻¹`). -/
theorem Multiscale.blockSchurNorm_scale_inv_mul_scale_inv_le_of_blockNorm_le {n : ℕ} [NeZero n]
    {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    {ν r c : ℝ} (hν : 0 < ν) (hr : 2 * ν ≤ r)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1)) (hc : 0 ≤ c)
    (M : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn (univ : Finset (ι → ZMod n)) κ) ℂ)
    (hM : ∀ y z : ι → ZMod n, layerCorner L k Ω z = z →
      blockNorm (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
        (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
        (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * M *
          diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
        c * Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y z))) :
    (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹) * M *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹)) : ℝ) ≤
      c * layerSumConst (Fintype.card ι) L ν := by
  simp only [← Complex.ofReal_inv]
  exact blockSchurNorm_expWeight_layerDist_le hgeom hϱ hsep hν hr hcond hc
    (fun i ↦ layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block _)
    (fun i ↦ layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block _)
    (fun y y' _ hy' ↦ hM y y' hy')

open scoped Matrix.Norms.L2Operator in
/-- **The normalised form of a class of rows on the `1`-forms of the torus, at unit coupling**:
under the hypotheses of `Multiscale.blockSchurNorm_scale_mul_scale_le_of_rows` (rows reading the
ball of radius `R m_c` of their corners, close to unitary images of the covariant line sums at
`q`), the block Schur norm at rate `ν` of `W₁^{1/2} Q S` restricted to the columns
`BondOn univ κ` (rows labelled by their bond with the pseudometric of the anchors, columns by the
corners of their cells, `W₁` the weights `(L^j)^{-(d+4)}`) is at most
`√(2 (1 + q² L²)) e^{(ν + σ) R_D} (1 + 2 d) κ_σ`, `R_D = (R + 1) L + d`: that theorem at `a = 1`
and `l2_blockSchurNorm_submatrix_le`. -/
theorem Multiscale.blockSchurNorm_scale_submatrix_scale_le_of_rows {n : ℕ} [NeZero n] {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (o : List ι) (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {R : ℕ} (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ) {σ : ℝ} (hσ : 0 < σ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1)) {ν : ℝ} (hν : 0 ≤ ν)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {q : ℝ}
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hB1 : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (b : (ι → ZMod n) × ι),
      (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist b.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0)
    (hB2a : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      ∃ W : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      ∀ v : ((ι → ZMod n) × ι) × κ → ℂ,
        ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : EuclideanSpace ℂ κ) -
            (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 fun i ↦ (levelLineSumMatrix univ o L k Ω U *ᵥ v) (c, i))‖ ^ 2 ≤
          q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
            ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
              ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod n))).dist b.1 c.1.1.2 : ℝ) ≤
                (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2) :
    (blockSchurNorm (expWeight ν fun u v :
        (ι → ZMod n) ⊕ LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
            if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
            if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond (univ : Finset (ι → ZMod n)) L k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        (Sum.inl (layerCorner L k Ω i.1.1.1) :
          (ι → ZMod n) ⊕ LevelBond (univ : Finset (ι → ZMod n)) L k Ω))
      (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ))) : ℝ) ≤
      √(2 * (1 + q ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ) := by
  have hY := (l2_blockSchurNorm_submatrix_le (e := id)
    (e' := (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))
    Function.injective_id Subtype.val_injective _
    (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond (univ : Finset (ι → ZMod n)) L k Ω))
    (fun b : ((ι → ZMod n) × ι) × κ ↦
      (Sum.inl (layerCorner L k Ω b.1.1) :
        (ι → ZMod n) ⊕ LevelBond (univ : Finset (ι → ZMod n)) L k Ω))
    (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) * Q *
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)))).trans
    (blockSchurNorm_scale_mul_scale_le_of_rows o hgeom hϱ hsep hR hσ hcond hν U zero_le_one Q hB1
      hB2a)
  have hsub : (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) * Q *
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
        id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) =
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)) := by
    ext r i
    simp only [submatrix_apply, id, mul_diagonal, diagonal_mul]
  have h21 : (2 : ℝ) * 1 = 2 := mul_one 2
  rw [hsub, h21] at hY
  exact hY

open scoped Matrix.Norms.L2Operator in
/-- **Statement 5 for every uniformly averaging frame family, a class of rows and a Hermitian part
in the sup form: the blocks of the inverse of the normalised coarse covariance decay** (REDUCTION
of T. Bałaban, CMP 99 (1985), 389, (3.132), p. 422, in the normalised coarse coordinates
`Ĉ = W₁^{1/2} Q (G⁻¹ + E)⁻¹ Q* W₁^{1/2}`, `W₁ = (L^j)^{-(d+4)}`, to the hypotheses on the rows `Q`
and on `E` below and the regime; everything else proved; AGAINST THE PRINT, FIRST: the torus in
the place of the domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ` (p. 417); the plaquettes only; the
print gives no proof of (3.132) at a background, p. 422; the print's weights are not derived
here): `Multiscale.blockNorm_inv_lineCovariance_multiscaleOneFormOperator_add_le` at the colour
field of a background, the kernel of the frame, the rows `Q` and `E`. Its premises are discharged:
the lower bound at `C = 4 K₀`
(`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_of_iSup`); the block Schur norm
`a₀ = 2 (4 K₀) e^{2 d t} κ_{ν'}` of `S⁻¹ (G⁻¹ + E)⁻¹ S⁻¹` at a rate `ν' ≤ t/2` (the decay of
`IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_lineMass` with the mass of the
rows `Multiscale.blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows` and the part `E`
`Multiscale.blockSchurNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup`, and
`Multiscale.blockSchurNorm_scale_inv_mul_scale_inv_le_of_blockNorm_le`); a right inverse `T` of the
rows with the energy `c = 2 c_A`
(`Multiscale.exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_rows` at the plaquette
constant `C_ρ ε` of the colour field, `c_A` its constant, and
`Multiscale.re_star_dotProduct_multiscaleOneFormOperator_add_le_two_mul` for the part `E`); the
normalised rows `y₀ = √(2 (1 + q₂² L²)) e^{(ν' + σ) R_D} (1 + 2 d) κ_σ`, `R_D = (R + 1) L + d`
(`Multiscale.blockSchurNorm_scale_submatrix_scale_le_of_rows`). Conclusion: the blocks of `Ĉ⁻¹`
between the coarse bonds `c₁`, `c₂` are at most `2 c e^{-t_C D(r(c₁), r(c₂))}`,
`t_C = min (ν' / 2) (e ν' / (4 c y₀² a₀))`, `r` the anchor of a coarse bond. The constants
`K₀, c_g, c_K, λ, λ_K, ϱ_K, ε_K` are chosen before the volume, the geometry, the contour family,
the field, the rows and `E`; regime-dependent premises: the separation, the counting conditions,
the smallness of `ε`, `q₂` and `e`, the budget at `t`, `δ₁ + δ₂ < 1` and the volume
`12 L^{k+1} + 2 ≤ N L^K`. -/
theorem IsUniformAveragingFrame.exists_blockNorm_inv_lineCovariance_add_le_of_rows [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ K₀ c_g c_K lam lamK ϱK εK : ℝ, 0 < K₀ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧
      1 < ϱK ∧ 0 < εK ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (o : List ι), IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N →
      12 * L ^ (k + 1) + 2 ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱK ≤ ϱ →
      2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ → 4 * Fintype.card ι * L ≤ ϱ →
      2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ R : ℕ, 2 * ((R : ℝ) + 1) * L ≤ ϱ → ∀ σ : ℝ, 0 < σ →
      2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      ∀ (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (q₂ : ℝ), 0 ≤ q₂ →
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) →
          (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0) →
      (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        ∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
          ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : EuclideanSpace ℂ κ) -
              ((Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
                EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 fun i ↦
                (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l))) *ᵥ v) (c, i))‖ ^ 2 ≤
            q₂ ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
              ∑ b ∈ univ.filter (fun b : (ι → ZMod (towerSize L N K)) × ι ↦
                ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) ≤
                  (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2) →
      ∀ (E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), 0 ≤ e → E.IsHermitian →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (E *ᵥ v) b‖ ≤ e / layerScale L k Ω b.1 ^ 2 *
          ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι //
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 b.1 : ℝ) ≤
              (R : ℝ) * layerScale L k Ω b.1}, ‖euclideanField v b'.1‖) →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * e ≤ (4 * K₀)⁻¹ →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ)) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * e * Real.exp (2 * ν * ((R : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀)⁻¹ / 4 →
      ∀ δ₁ δ₂ : ℝ, δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)))) →
      δ₂ = q₂ * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) → δ₁ + δ₂ < 1 →
      ∀ ν' : ℝ, 0 < ν' → 2 * ν' ≤ t → 2 * Fintype.card ι * Real.log L ≤ ν' / 2 * (ϱ - 1) →
      ∀ c y₀ a₀ : ℝ,
      c = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) →
      y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν' + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ) →
      a₀ = 2 * (4 * K₀) * Real.exp (2 * Fintype.card ι * t) *
        layerSumConst (Fintype.card ι) L ν' →
      ∀ c₁ c₂ : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        blockNorm Prod.fst Prod.fst
          (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
            (Q.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _) *
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l)))
                (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) Q a +
                E.submatrix Subtype.val Subtype.val)⁻¹ *
              (Q.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ c₁ c₂ ≤
          2 * c * Real.exp (-(min (ν' / 2) (Real.exp 1 * ν' / (4 * c * (y₀ ^ 2 * a₀))) *
            layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (if layer k Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
                else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L N K)))
              (if layer k Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
                else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) •
                  (Pi.single c₂.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  obtain ⟨K₀, ϱ₀, ε₂, hK₀, hε₂, H8⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_of_iSup hΦ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨c_g, c_K, lam, lamK, ϱK, εK, hcg, hcK, hlam, hlamK, hϱK, hεK, H6⟩ :=
    hΦ.exists_isUnit_and_blockNorm_inv_add_le_of_lineMass hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨K₀, c_g, c_K, lam, lamK, max ϱK ϱ₀, min εK ε₂, hK₀, hcg, hcK, hlam, hlamK,
    lt_max_of_lt_left hϱK, lt_min hεK hε₂, fun N K _ k Ω o hgeom hkK hM' hn ho ho' ϱ hϱ hϱA
      hϱA₂ hϱA₃ hsep F hF U ε hε hεε hU R hR σ hσ hcond ν hν hνl hνK hθ hcondν Q q₂ hq₂ hB1 hB2a
      E e he hH hE1 hβe t ht ht1 htν hbud δ₁ δ₂ hδ₁ hδ₂ hδ ν' hν' hν't hcond' c y₀ a₀ hc hy₀ ha₀
      c₁ c₂ ↦ ?_⟩
  have hϱK' : ϱK ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ₀' : ϱ₀ ≤ ϱ := (le_max_right _ _).trans hϱ
  have hϱ1 : 1 < ϱ := hϱK.trans_le hϱK'
  have hϱR : 2 * (R : ℝ) * L ≤ ϱ := by
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    linarith
  have h4L : 4 * L ^ k ≤ towerSize L N K := by
    have := Nat.pow_le_pow_right (show 0 < L by omega) (Nat.le_add_right k 1)
    omega
  have hκσ := layerSumConst_nonneg (Fintype.card ι) L σ
  -- the lower bound with `E` (`h3`) and without it (`hmodel`)
  have h3 := H8 N K k Ω o hgeom hkK hM' h4L ho ho' ϱ hϱ₀' hsep F hF U ε hε
    (hεε.trans (min_le_right _ _)) hU R hR σ hσ hcond Q q₂ hB2a E e he hH hE1 hβe
  have h0 : ∀ b : (ι → ZMod (towerSize L N K)) × ι,
      euclideanField (0 : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) b = 0 := fun b ↦ by
    rw [euclideanField]
    exact WithLp.toLp_zero 2
  have hβ0 : 0 ≤ (L : ℝ) * √(Fintype.card κ) * e := by positivity
  have hβ4 : (L : ℝ) * √(Fintype.card κ) * e ≤ (4 * K₀)⁻¹ :=
    le_trans (le_add_of_nonneg_left (by positivity)) hβe
  have hKβ : 4 * K₀ * ((L : ℝ) * √(Fintype.card κ) * e) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hβ4 (by positivity : (0 : ℝ) ≤ 4 * K₀)
    rwa [mul_inv_cancel₀ (by positivity : (4 * K₀ : ℝ) ≠ 0)] at h
  have hmodel : ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        4 * K₀ * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω
          (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x))
          Q a *ᵥ v)) := fun v ↦ by
    have h := H8 N K k Ω o hgeom hkK hM' h4L ho ho' ϱ hϱ₀' hsep F hF U ε hε
      (hεε.trans (min_le_right _ _)) hU R hR σ hσ hcond Q q₂ hB2a 0 0 le_rfl isHermitian_zero
      (fun w b ↦ by
        rw [zero_mulVec, h0 b, norm_zero]
        exact mul_nonneg (div_nonneg le_rfl (sq_nonneg _))
          (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
      (le_trans (by rw [mul_zero, add_zero]; exact le_add_of_nonneg_right hβ0) hβe) v
    simp only [submatrix_zero, Pi.zero_apply, add_zero] at h
    exact h
  -- the coarse inverse: `hA` at the rate `ν'`
  have hE := blockSchurNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup hgeom hϱ1
    hsep (Nat.cast_nonneg R) hϱR he hν hcondν E hH hE1
  have hQd := blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows o hgeom hϱ1 hsep hR
    hσ hcond hν.le (fun l ↦ ρ (φ (U l))) ha.le Q hB1 hB2a
  have H6' := (H6 N K k Ω hgeom hkK hM' ϱ hϱK' hsep o ho ho' F hF U ε hε
    (hεε.trans (min_le_left _ _)) hU ν hν hνl hνK hθ hcondν (4 * K₀) _ _ t (by positivity) ht
    ht1 htν hbud E hE Q hQd h3).2
  have hA := (Multiscale.blockSchurNorm_scale_inv_mul_scale_inv_le_of_blockNorm_le hgeom hϱ1 hsep
    hν' hν't hcond' (by positivity) _ H6').trans_eq ha₀.symm
  -- the right inverse of the rows and its energy
  have hU' : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ε / layerScale L k Ω p.site ^ 2 := by
    intro p
    have he' : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U p)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
    rw [he', mul_div_assoc]
    exact (hρ _).trans (mul_le_mul_of_nonneg_left (hU p) hCρ)
  have hδpos : 0 < 1 - (δ₁ + δ₂) := by linarith
  have hdpos : 0 < Fintype.card ι := Fintype.card_pos
  have hcpos : 0 < c := by
    rw [hc]
    exact mul_pos two_pos (mul_pos (by positivity) (pow_pos (inv_pos.2 hδpos) 2))
  refine (exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_rows ho ho' hgeom hϱA hϱA₂ hϱA₃
    hsep (fun l ↦ ρ (φ (U l))) (mul_nonneg hCρ hε) hU' hn
    (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) Q ha.le R hR hσ hcond hq₂ hB2a
    hδ₁ hδ₂ hδ).elim fun T hT ↦ ?_
  have hEn : ∀ y : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ,
      RCLike.re (star (T *ᵥ y) ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) Q a +
        E.submatrix Subtype.val Subtype.val) *ᵥ (T *ᵥ y))) ≤
        c * ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 * ‖y r‖ ^ 2 := fun y ↦ by
    have h1 := Multiscale.re_star_dotProduct_multiscaleOneFormOperator_add_le_two_mul
      (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) Q a
      (by positivity : (0 : ℝ) < 4 * K₀) hβ0 hKβ hmodel E
      (fun w ↦ norm_star_dotProduct_mulVec_le_of_norm_euclideanField_mulVec_le_iSup hgeom.one_le
        hgeom.nested hsep (Nat.cast_nonneg R) hϱR he E hH hE1 w) (T *ᵥ y)
    have hsum : ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖y q‖ ^ 2 =
        ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 * ‖y r‖ ^ 2 :=
      sum_congr rfl fun r _ ↦ by rw [levelBondWeight, one_div]
    refine (h1.trans (mul_le_mul_of_nonneg_left (hT.2 y) zero_le_two)).trans_eq ?_
    rw [hsum, hc]
    exact (mul_assoc _ _ _).symm
  have hY := (Multiscale.blockSchurNorm_scale_submatrix_scale_le_of_rows o hgeom hϱ1 hsep hR hσ
    hcond hν'.le (fun l ↦ ρ (φ (U l))) Q hB1 hB2a).trans_eq hy₀.symm
  exact Multiscale.blockNorm_inv_lineCovariance_multiscaleOneFormOperator_add_le h3 hA hgeom
    (by positivity) ha.le hH hT.1 hcpos hEn hν' hY c₁ c₂

open scoped Matrix.Norms.L2Operator in
/-- **Witness of the hypotheses of
`IsUniformAveragingFrame.exists_blockNorm_inv_lineCovariance_add_le_of_rows`, jointly**: for the
frame family of the print's average in a representation `ρ`
(`exists_isUniformAveragingFrame_contourFrame`, the group `unitary B` itself), on the tower torus
of side `N L^k` for every `N ≥ 12 L + 2` with the constant domains `Ω j = univ`
(`isMultiscaleGeometry_const_univ_and_separated`), at the trivial gauge field with `ε = 0`, the
rows `Q = Q(1)` (`levelLineSumMatrix_block_eq_zero_of_lt_dist` at `R = d + 1`, `W_c = 1`,
`q₂ = 0`), `E = 0`, `e = 0` (so `δ₁ = δ₂ = 0`), the rate `σ = ν` of
`Multiscale.exists_rate_of_one_add_le`, the budget rate `t` of `conjugationBudget_le_of_le`, the
rate `ν' = t / 2` and a separation `ϱ` above `ϱ_K`, `1 + 16 d log L / min λ λ_K`,
`1 + 16 d log L / (4 ν')`, `2 (d + 2) L`, `2 d (L + 2) + 3`, `4 d L` and `2 d (6 L + 1) L`, all the
hypotheses hold together, for every depth `k`, ordering `o` and contour family `F`; the
conclusion is stated with its constants hidden.
Exercises: (i) premise satisfiability only; nothing is claimed about the conclusion. The
smallness of `q₂`, `e`, `ε`, `t`, the size of `ϱ` and of the volume are regime-dependent. -/
theorem exists_blockNorm_inv_lineCovariance_add_le_of_rows_contourFrame_const_univ
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) {Cρ : ℝ}
    (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∀ (N : ℕ) [NeZero N], 12 * L + 2 ≤ N → ∀ (k : ℕ) (o : List ι), o.Nodup →
      (∀ μ, μ ∈ o) → ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∃ C r : ℝ, ∀ c₁ c₂ : LevelBond (univ : Finset (ι → ZMod (towerSize L N k))) L k
          (fun _ ↦ univ),
        blockNorm Prod.fst Prod.fst
          (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N k))) L k
              (fun _ ↦ univ) × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
            ((levelLineSumMatrix univ o L k (fun _ ↦ univ)
              (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                l))).submatrix
                id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ → _) *
              (multiscaleOneFormOperator univ L k (fun _ ↦ univ)
                (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                (cellKernelMatrix L k (fun _ ↦ univ) (fun c x ↦ contourFrame _ L N k F
                  (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                  (layer k (fun _ ↦ univ) c) x ρ))
                (levelLineSumMatrix univ o L k (fun _ ↦ univ)
                  (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) a +
                (0 : Matrix (((ι → ZMod (towerSize L N k)) × ι) × κ)
                  (((ι → ZMod (towerSize L N k)) × ι) × κ) ℂ).submatrix Subtype.val
                    Subtype.val)⁻¹ *
              ((levelLineSumMatrix univ o L k (fun _ ↦ univ)
                (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                  l))).submatrix
                  id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ → _))ᴴ) *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N k))) L k
              (fun _ ↦ univ) × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ c₁ c₂ ≤
          C * Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ)
              (if layer k (fun _ ↦ univ) c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
                else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L N k)))
              (if layer k (fun _ ↦ univ) c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
                else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) •
                  (Pi.single c₂.1.2 1 : ι → ZMod (towerSize L N k))))) := by
  intro N _ hN k o ho ho' F hF
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ hL ha
  have hC : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_g, c_K, lam, lamK, ϱK, εK, hK₀, -, hcK, hlam, hlamK, -, hεK, H⟩ :=
    hΦ.exists_blockNorm_inv_lineCovariance_add_le_of_rows hγ hε₀ hC hCρ hρ hL ha
  have hL1 : 1 ≤ L := by omega
  have hLn : L ^ k ∣ towerSize L N k := ⟨N, towerSize_eq k⟩
  have hn : 12 * L ^ (k + 1) + 2 ≤ towerSize L N k := by
    have h1 : 1 ≤ L ^ k := Nat.one_le_pow _ _ (by omega)
    have h2 := Nat.mul_le_mul_left (L ^ k) hN
    rw [towerSize_eq, pow_succ]
    nlinarith
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hd' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hd
  have hL1' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hlog : 0 < Real.log L := Real.log_pos hL1'
  have hm : 0 < min lam lamK := lt_min hlam hlamK
  obtain ⟨ν, hν, hνl, hνK, hθ₂, hcond₂⟩ := Multiscale.exists_rate_of_one_add_le hd hL1' hlam
    hlamK (ϱ := 1 + 16 * Fintype.card ι * Real.log L / min lam lamK) le_rfl
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hK4 : (0 : ℝ) < (4 * K₀)⁻¹ := inv_pos.2 (by positivity)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = Real.exp (2 * Fintype.card ι * ν) *
      (2 * Fintype.card ι + 2 / ν) := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℝ, m₁ = (√(2 * a * (1 + (0 : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((ν + ν) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν) := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]
    positivity
  have hm₁0 : 0 ≤ m₁ := by
    rw [hm₁]
    positivity
  have hC1 : 0 < 2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
      (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹) := by positivity
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = min (min (1 / 2) (ν / 2)) ((4 * K₀)⁻¹ /
      (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
        (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹)))) := ⟨_, rfl⟩
  have ht : 0 < t := by
    rw [ht_def]
    exact lt_min (lt_min (by norm_num) (half_pos hν)) (div_pos hK4 (by positivity))
  have ht1 : t ≤ 1 / 2 := by
    rw [ht_def]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have htν : t ≤ ν / 2 := by
    rw [ht_def]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have htB : t ≤ (4 * K₀)⁻¹ / (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 +
      4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹))) := by
    rw [ht_def]
    exact min_le_right _ _
  have he₀ : (L : ℝ) * √(Fintype.card κ) * 0 *
      Real.exp (2 * ν * ((((Fintype.card ι + 1 : ℕ) : ℝ)) * L + 2 * Fintype.card ι)) *
        layerSumConst (Fintype.card ι) L ν ≤ (4 * K₀)⁻¹ := by
    rw [mul_zero, zero_mul, zero_mul]
    exact hK4.le
  have hbud := conjugationBudget_le_of_le (Nat.cast_nonneg (Fintype.card ι))
    (sq_nonneg (L : ℝ)) hCρ hc₁0 le_rfl he₀ ht.le (ht1.trans (by norm_num)) hC1 htB
  rw [hc₁, hm₁] at hbud
  have hν' : 0 < t / 2 := half_pos ht
  have h4ν' : 0 < 4 * (t / 2) := by positivity
  obtain ⟨ϱ, hϱ_def⟩ : ∃ ϱ : ℝ, ϱ = max ϱK (max (1 + 16 * Fintype.card ι * Real.log L /
      min lam lamK) (max (1 + 16 * Fintype.card ι * Real.log L / (4 * (t / 2)))
        (max (2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L)
          (max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3)
            (max (4 * Fintype.card ι * (L : ℝ))
              (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)))))) := ⟨_, rfl⟩
  have hϱK' : ϱK ≤ ϱ := by
    rw [hϱ_def]
    exact le_max_left _ _
  have hϱ₂ : 1 + 16 * Fintype.card ι * Real.log L / min lam lamK ≤ ϱ := by
    rw [hϱ_def]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hϱμ : 1 + 16 * Fintype.card ι * Real.log L / (4 * (t / 2)) ≤ ϱ := by
    rw [hϱ_def]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hϱR : 2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L ≤ ϱ := by
    rw [hϱ_def]
    exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have hϱ5 : 2 * Fintype.card ι * ((L : ℝ) + 2) + 3 ≤ ϱ := by
    rw [hϱ_def]
    exact ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  have hϱA₂ : 4 * Fintype.card ι * (L : ℝ) ≤ ϱ := by
    rw [hϱ_def]
    exact (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hϱA₃ : 2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ := by
    rw [hϱ_def]
    exact (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hϱA : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ := by linarith
  have hϱ₂1 : 0 < 16 * (Fintype.card ι : ℝ) * Real.log L / min lam lamK :=
    div_pos (by positivity) hm
  have hθ : Real.log L / (ϱ - 1) ≤ ν :=
    (div_le_div_of_nonneg_left hlog.le (by linarith) (by linarith)).trans hθ₂
  have hcondν : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) :=
    hcond₂.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hcond' : 2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) := by
    have h := (Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1' h4ν' hϱμ).2
    have e4 : 4 * (t / 2) / 4 / 2 = t / 2 / 2 := by ring
    rwa [e4] at h
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn ϱ
  have h0 : ∀ b : (ι → ZMod (towerSize L N k)) × ι,
      euclideanField (0 : ((ι → ZMod (towerSize L N k)) × ι) × κ → ℂ) b = 0 := fun b ↦ by
    rw [euclideanField]
    exact WithLp.toLp_zero 2
  have key := H N k k (fun _ ↦ univ) o hgeom le_rfl (Nat.zero_le _) hn ho ho' ϱ hϱK' hϱA hϱA₂
    hϱA₃ hsep F hF 1 0 le_rfl hεK.le (fun p ↦ by simp [plaquetteHolonomy, squareHolonomy])
    (Fintype.card ι + 1) hϱR ν hν hcondν ν hν hνl hνK hθ hcondν
    (levelLineSumMatrix univ o L k (fun _ ↦ univ)
      (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) 0 le_rfl
    (fun c b h ↦ levelLineSumMatrix_block_eq_zero_of_lt_dist o hgeom _ c b (by
      push_cast at h
      exact h))
    (fun c ↦ ⟨1, fun w ↦ by simp⟩) 0 0 le_rfl isHermitian_zero
    (fun w b ↦ by
      rw [zero_mulVec, h0 b, norm_zero]
      exact mul_nonneg (div_nonneg le_rfl (sq_nonneg _))
        (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
    (by simpa using hK4.le) t ht.le ht1 htν hbud _ _ rfl rfl (by norm_num) (t / 2) hν'
    (by linarith) hcond' _ _ _ rfl rfl rfl
  exact ⟨_, _, fun c₁ c₂ ↦ key c₁ c₂⟩

open scoped Matrix.Norms.L2Operator in
/-- **The coarse kernel of the inverse of the operator of the `1`-forms, for every uniformly
averaging frame family, a class of rows and a Hermitian part in the sup form** (REDUCTION of T.
Bałaban, CMP 99 (1985), 389, (3.132), p. 422, for the operator `G⁻¹ + E` with the class rows, to
the hypotheses on the rows `Q` and on `E` below and the regime; everything else proved; AGAINST THE
PRINT, FIRST: the torus in the place of the domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`
(p. 417); the plaquettes only; the print gives no proof of (3.132) at a background, p. 422): with
the hypotheses and constants of
`IsUniformAveragingFrame.exists_blockNorm_inv_lineCovariance_add_le_of_rows` and the separation
`|1 - d/2| θ ≤ t_C / 2`, `θ = log L / (ϱ - 1)`, `t_C = min (ν' / 2) (e ν' / (4 c y₀² a₀))`, the
colour blocks of the kernel `m (Q (G⁻¹ + E)⁻¹ Q*)⁻¹ m` (`m = L^{lev}` on the coarse bonds) are at
most `2 c L^{|1 - d/2|} m_{c₁}⁻² m_{c₂}^{-d} e^{-(t_C/2) D(r(c₁), r(c₂))}`, `r` the anchor of a
coarse bond: the decay of the blocks of `Ĉ⁻¹` of that theorem and
`Multiscale.blockNorm_scale_mul_inv_mul_scale_le_ratio`; the anchors have the scale of their
bond (`Multiscale.layer_anchor_of_isLevelBond`). These are the print's weights
`(L^j)^{-2} (L^{j'})^{-d}` of (3.132). -/
theorem IsUniformAveragingFrame.exists_blockNorm_scale_inv_lineCovariance_scale_le_of_rows
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ K₀ c_g c_K lam lamK ϱK εK : ℝ, 0 < K₀ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧
      1 < ϱK ∧ 0 < εK ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (o : List ι), IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N →
      12 * L ^ (k + 1) + 2 ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱK ≤ ϱ →
      2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ → 4 * Fintype.card ι * L ≤ ϱ →
      2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ R : ℕ, 2 * ((R : ℝ) + 1) * L ≤ ϱ → ∀ σ : ℝ, 0 < σ →
      2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      ∀ (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (q₂ : ℝ), 0 ≤ q₂ →
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) →
          (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0) →
      (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        ∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
          ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : EuclideanSpace ℂ κ) -
              ((Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
                EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 fun i ↦
                (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l))) *ᵥ v) (c, i))‖ ^ 2 ≤
            q₂ ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
              ∑ b ∈ univ.filter (fun b : (ι → ZMod (towerSize L N K)) × ι ↦
                ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) ≤
                  (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2) →
      ∀ (E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), 0 ≤ e → E.IsHermitian →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (E *ᵥ v) b‖ ≤ e / layerScale L k Ω b.1 ^ 2 *
          ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι //
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 b.1 : ℝ) ≤
              (R : ℝ) * layerScale L k Ω b.1}, ‖euclideanField v b'.1‖) →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * e ≤ (4 * K₀)⁻¹ →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ)) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * e * Real.exp (2 * ν * ((R : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀)⁻¹ / 4 →
      ∀ δ₁ δ₂ : ℝ, δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)))) →
      δ₂ = q₂ * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) → δ₁ + δ₂ < 1 →
      ∀ ν' : ℝ, 0 < ν' → 2 * ν' ≤ t → 2 * Fintype.card ι * Real.log L ≤ ν' / 2 * (ϱ - 1) →
      ∀ c y₀ a₀ : ℝ,
      c = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) →
      y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν' + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ) →
      a₀ = 2 * (4 * K₀) * Real.exp (2 * Fintype.card ι * t) *
        layerSumConst (Fintype.card ι) L ν' →
      |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤
        min (ν' / 2) (Real.exp 1 * ν' / (4 * c * (y₀ ^ 2 * a₀))) / 2 →
      ∀ c₁ c₂ : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        blockNorm Prod.fst Prod.fst
          (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *
            (Q.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _) *
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l)))
                (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) Q a +
                E.submatrix Subtype.val Subtype.val)⁻¹ *
              (Q.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ)⁻¹ *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) c₁ c₂ ≤
          2 * c * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| * (((L : ℝ) ^ (c₁.1.1.1 : ℕ)) ^ 2)⁻¹ *
            (((L : ℝ) ^ (c₂.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(min (ν' / 2) (Real.exp 1 * ν' / (4 * c * (y₀ ^ 2 * a₀))) / 2 *
              layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (if layer k Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
                  else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
                    (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L N K)))
                (if layer k Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
                  else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) •
                    (Pi.single c₂.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  obtain ⟨K₀, c_g, c_K, lam, lamK, ϱK, εK, hK₀, hcg, hcK, hlam, hlamK, hϱK, hεK, H⟩ :=
    hΦ.exists_blockNorm_inv_lineCovariance_add_le_of_rows hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨K₀, c_g, c_K, lam, lamK, ϱK, εK, hK₀, hcg, hcK, hlam, hlamK, hϱK, hεK,
    fun N K _ k Ω o hgeom hkK hM' hn ho ho' ϱ hϱ hϱA hϱA₂ hϱA₃ hsep F hF U ε hε hεε hU R hR σ hσ
      hcond ν hν hνl hνK hθ hcondν Q q₂ hq₂ hB1 hB2a E e he hH hE1 hβe t ht ht1 htν hbud δ₁ δ₂
      hδ₁ hδ₂ hδ ν' hν' hν't hcond' c y₀ a₀ hc hy₀ ha₀ hθC c₁ c₂ ↦ ?_⟩
  have hdec := H N K k Ω o hgeom hkK hM' hn ho ho' ϱ hϱ hϱA hϱA₂ hϱA₃ hsep F hF U ε hε hεε hU R
    hR σ hσ hcond ν hν hνl hνK hθ hcondν Q q₂ hq₂ hB1 hB2a E e he hH hE1 hβe t ht ht1 htν hbud δ₁
    δ₂ hδ₁ hδ₂ hδ ν' hν' hν't hcond' c y₀ a₀ hc hy₀ ha₀
  have hϱ1 : 1 < ϱ := hϱK.trans_le hϱ
  exact blockNorm_scale_mul_inv_mul_scale_le_ratio hgeom hϱ1 hsep _
    (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ↦
      if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
      else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K)))
    (fun c₀ ↦ by
      simp only [layerScale]
      rw [(layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 c₀.1.1.1.2) c₀.2).1])
    hθC hdec c₁ c₂

open scoped Matrix.Norms.L2Operator in
/-- **Witness of the hypotheses of
`IsUniformAveragingFrame.exists_blockNorm_scale_inv_lineCovariance_scale_le_of_rows`, jointly**: at
the data of `exists_blockNorm_inv_lineCovariance_add_le_of_rows_contourFrame_const_univ` (the
frame of the print's average, `N ≥ 12 L + 2`, the constant domains, the trivial field with
`ε = 0`, `Q(1)` at `R = d + 1`, `q₂ = 0`, `E = 0`, `e = 0`, `δ₁ = δ₂ = 0`, `σ = ν`, the budget rate
`t`, `ν' = t / 2`) with the constants `c`, `y₀`, `a₀` of the theorem (positive) and a separation `ϱ`
also above `1 + (|1 - d/2| + 1) log L / (t_C / 2)`, all the hypotheses hold together, the
separation condition `|1 - d/2| θ ≤ t_C / 2` included, for every depth `k`, ordering `o` and
contour family `F`; the conclusion is stated with its constants hidden.
Exercises: (i) premise satisfiability only; nothing is claimed about the conclusion. The
smallness of `q₂`, `e`, `ε`, `t`, the size of `ϱ` and of the volume are regime-dependent. -/
theorem exists_blockNorm_scale_inv_lineCovariance_scale_le_of_rows_contourFrame_const_univ
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) {Cρ : ℝ}
    (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∀ (N : ℕ) [NeZero N], 12 * L + 2 ≤ N → ∀ (k : ℕ) (o : List ι), o.Nodup →
      (∀ μ, μ ∈ o) → ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∃ C r : ℝ, ∀ c₁ c₂ : LevelBond (univ : Finset (ι → ZMod (towerSize L N k))) L k
          (fun _ ↦ univ),
        blockNorm Prod.fst Prod.fst
          (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N k))) L k
              (fun _ ↦ univ) × κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *
            ((levelLineSumMatrix univ o L k (fun _ ↦ univ)
              (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                l))).submatrix
                id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ → _) *
              (multiscaleOneFormOperator univ L k (fun _ ↦ univ)
                (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                (cellKernelMatrix L k (fun _ ↦ univ) (fun c x ↦ contourFrame _ L N k F
                  (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                  (layer k (fun _ ↦ univ) c) x ρ))
                (levelLineSumMatrix univ o L k (fun _ ↦ univ)
                  (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) a +
                (0 : Matrix (((ι → ZMod (towerSize L N k)) × ι) × κ)
                  (((ι → ZMod (towerSize L N k)) × ι) × κ) ℂ).submatrix Subtype.val
                    Subtype.val)⁻¹ *
              ((levelLineSumMatrix univ o L k (fun _ ↦ univ)
                (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                  l))).submatrix
                  id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ →
                    _))ᴴ)⁻¹ *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N k))) L k
              (fun _ ↦ univ) × κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) c₁ c₂ ≤
          C * (((L : ℝ) ^ (c₁.1.1.1 : ℕ)) ^ 2)⁻¹ *
            (((L : ℝ) ^ (c₂.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (fun _ ↦ univ)
              (if layer k (fun _ ↦ univ) c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
                else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L N k)))
              (if layer k (fun _ ↦ univ) c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
                else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) •
                  (Pi.single c₂.1.2 1 : ι → ZMod (towerSize L N k))))) := by
  intro N _ hN k o ho ho' F hF
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ hL ha
  have hC : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_g, c_K, lam, lamK, ϱK, εK, hK₀, -, hcK, hlam, hlamK, -, hεK, H⟩ :=
    hΦ.exists_blockNorm_scale_inv_lineCovariance_scale_le_of_rows hγ hε₀ hC hCρ hρ hL ha
  have hL1 : 1 ≤ L := by omega
  have hLn : L ^ k ∣ towerSize L N k := ⟨N, towerSize_eq k⟩
  have hn : 12 * L ^ (k + 1) + 2 ≤ towerSize L N k := by
    have h1 : 1 ≤ L ^ k := Nat.one_le_pow _ _ (by omega)
    have h2 := Nat.mul_le_mul_left (L ^ k) hN
    rw [towerSize_eq, pow_succ]
    nlinarith
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hd' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hd
  have hL1' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hlog : 0 < Real.log L := Real.log_pos hL1'
  have hm : 0 < min lam lamK := lt_min hlam hlamK
  obtain ⟨ν, hν, hνl, hνK, hθ₂, hcond₂⟩ := Multiscale.exists_rate_of_one_add_le hd hL1' hlam
    hlamK (ϱ := 1 + 16 * Fintype.card ι * Real.log L / min lam lamK) le_rfl
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hK4 : (0 : ℝ) < (4 * K₀)⁻¹ := inv_pos.2 (by positivity)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = Real.exp (2 * Fintype.card ι * ν) *
      (2 * Fintype.card ι + 2 / ν) := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℝ, m₁ = (√(2 * a * (1 + (0 : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((ν + ν) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν) := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]
    positivity
  have hm₁0 : 0 ≤ m₁ := by
    rw [hm₁]
    positivity
  have hC1 : 0 < 2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
      (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹) := by positivity
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = min (min (1 / 2) (ν / 2)) ((4 * K₀)⁻¹ /
      (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
        (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹)))) := ⟨_, rfl⟩
  have ht : 0 < t := by
    rw [ht_def]
    exact lt_min (lt_min (by norm_num) (half_pos hν)) (div_pos hK4 (by positivity))
  have ht1 : t ≤ 1 / 2 := by
    rw [ht_def]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have htν : t ≤ ν / 2 := by
    rw [ht_def]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have htB : t ≤ (4 * K₀)⁻¹ / (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 +
      4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹))) := by
    rw [ht_def]
    exact min_le_right _ _
  have he₀ : (L : ℝ) * √(Fintype.card κ) * 0 *
      Real.exp (2 * ν * ((((Fintype.card ι + 1 : ℕ) : ℝ)) * L + 2 * Fintype.card ι)) *
        layerSumConst (Fintype.card ι) L ν ≤ (4 * K₀)⁻¹ := by
    rw [mul_zero, zero_mul, zero_mul]
    exact hK4.le
  have hbud := conjugationBudget_le_of_le (Nat.cast_nonneg (Fintype.card ι))
    (sq_nonneg (L : ℝ)) hCρ hc₁0 le_rfl he₀ ht.le (ht1.trans (by norm_num)) hC1 htB
  rw [hc₁, hm₁] at hbud
  have hν' : 0 < t / 2 := half_pos ht
  have h4ν' : 0 < 4 * (t / 2) := by positivity
  have hdpos : 0 < Fintype.card ι := Fintype.card_pos
  have hκνpos := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  have hκν'pos := layerSumConst_pos (Fintype.card ι) L (by omega) hν'
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁ : ℝ, δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * 0)) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * 0)))) := ⟨_, rfl⟩
  obtain ⟨δ₂, hδ₂⟩ : ∃ δ₂ : ℝ, δ₂ = 0 * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) := ⟨_, rfl⟩
  have hδ : δ₁ + δ₂ < 1 := by
    rw [hδ₁, hδ₂]
    norm_num
  have hδpos : 0 < 1 - (δ₁ + δ₂) := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * 0)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    exact mul_pos two_pos (mul_pos (by positivity) (pow_pos (inv_pos.2 hδpos) 2))
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + (0 : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) := ⟨_, rfl⟩
  have hy₀pos : 0 < y₀ := by
    rw [hy₀]
    positivity
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 2 * (4 * K₀) * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have ha₀pos : 0 < a₀ := by
    rw [ha₀]
    positivity
  obtain ⟨tC, htC⟩ : ∃ tC : ℝ,
      tC = min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * c * (y₀ ^ 2 * a₀))) := ⟨_, rfl⟩
  have htCpos : 0 < tC := by
    rw [htC]
    exact lt_min (by positivity) (by positivity)
  obtain ⟨ϱ', hϱ'_def⟩ : ∃ ϱ : ℝ, ϱ = max ϱK (max (1 + 16 * Fintype.card ι * Real.log L /
      min lam lamK) (max (1 + 16 * Fintype.card ι * Real.log L / (4 * (t / 2)))
        (max (2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L)
          (max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3)
            (max (4 * Fintype.card ι * (L : ℝ))
              (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)))))) := ⟨_, rfl⟩
  obtain ⟨ϱ, hϱ_def⟩ : ∃ ϱ : ℝ, ϱ = max ϱ'
      (1 + (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L / (tC / 2)) := ⟨_, rfl⟩
  have hϱ' : ϱ' ≤ ϱ := by
    rw [hϱ_def]
    exact le_max_left _ _
  have hϱθ : 1 + (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L / (tC / 2) ≤ ϱ := by
    rw [hϱ_def]
    exact le_max_right _ _
  have hϱK' : ϱK ≤ ϱ := by
    rw [hϱ'_def] at hϱ'
    exact (le_max_left _ _).trans hϱ'
  have hϱ₂ : 1 + 16 * Fintype.card ι * Real.log L / min lam lamK ≤ ϱ := by
    rw [hϱ'_def] at hϱ'
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ'
  have hϱμ : 1 + 16 * Fintype.card ι * Real.log L / (4 * (t / 2)) ≤ ϱ := by
    rw [hϱ'_def] at hϱ'
    exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ'
  have hϱR : 2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L ≤ ϱ := by
    rw [hϱ'_def] at hϱ'
    exact ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hϱ'
  have hϱ5 : 2 * Fintype.card ι * ((L : ℝ) + 2) + 3 ≤ ϱ := by
    rw [hϱ'_def] at hϱ'
    exact (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ'
  have hϱA₂ : 4 * Fintype.card ι * (L : ℝ) ≤ ϱ := by
    rw [hϱ'_def] at hϱ'
    exact ((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ'
  have hϱA₃ : 2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ := by
    rw [hϱ'_def] at hϱ'
    exact ((((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ'
  have hϱA : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ := by linarith
  have hϱ₂1 : 0 < 16 * (Fintype.card ι : ℝ) * Real.log L / min lam lamK :=
    div_pos (by positivity) hm
  have hθ : Real.log L / (ϱ - 1) ≤ ν :=
    (div_le_div_of_nonneg_left hlog.le (by linarith) (by linarith)).trans hθ₂
  have hcondν : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) :=
    hcond₂.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hcond' : 2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) := by
    have h := (Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1' h4ν' hϱμ).2
    have e4 : 4 * (t / 2) / 4 / 2 = t / 2 / 2 := by ring
    rwa [e4] at h
  have hθC : |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤ tC / 2 := by
    have hx : 0 ≤ |1 - (Fintype.card ι : ℝ) / 2| := abs_nonneg _
    have hs : 0 < tC / 2 := half_pos htCpos
    have hq : 0 < (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L / (tC / 2) := by positivity
    have hϱ1 : 0 < ϱ - 1 := by linarith
    have h1 : (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L ≤ tC / 2 * (ϱ - 1) := by
      have h2 := (div_le_iff₀ hs).1 (show (|1 - (Fintype.card ι : ℝ) / 2| + 1) * Real.log L /
        (tC / 2) ≤ ϱ - 1 by linarith)
      linarith
    rw [mul_div_assoc', div_le_iff₀ hϱ1]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hlog.le).trans h1
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn ϱ
  have h0 : ∀ b : (ι → ZMod (towerSize L N k)) × ι,
      euclideanField (0 : ((ι → ZMod (towerSize L N k)) × ι) × κ → ℂ) b = 0 := fun b ↦ by
    rw [euclideanField]
    exact WithLp.toLp_zero 2
  rw [htC] at hθC
  have key := H N k k (fun _ ↦ univ) o hgeom le_rfl (Nat.zero_le _) hn ho ho' ϱ hϱK' hϱA hϱA₂
    hϱA₃ hsep F hF 1 0 le_rfl hεK.le (fun p ↦ by simp [plaquetteHolonomy, squareHolonomy])
    (Fintype.card ι + 1) hϱR ν hν hcondν ν hν hνl hνK hθ hcondν
    (levelLineSumMatrix univ o L k (fun _ ↦ univ)
      (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) 0 le_rfl
    (fun c b h ↦ levelLineSumMatrix_block_eq_zero_of_lt_dist o hgeom _ c b (by
      push_cast at h
      exact h))
    (fun c ↦ ⟨1, fun w ↦ by simp⟩) 0 0 le_rfl isHermitian_zero
    (fun w b ↦ by
      rw [zero_mulVec, h0 b, norm_zero]
      exact mul_nonneg (div_nonneg le_rfl (sq_nonneg _))
        (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
    (by simpa using hK4.le) t ht.le ht1 htν hbud δ₁ δ₂ hδ₁ hδ₂ hδ (t / 2) hν'
    (by linarith) hcond' c y₀ a₀ hc hy₀ ha₀ hθC
  exact ⟨_, _, fun c₁ c₂ ↦ key c₁ c₂⟩

open scoped Matrix.Norms.L2Operator in
/-- **Statement 6 for every uniformly averaging frame family, a class of rows and a Hermitian part
in the sup form: the first bound of CMP 99 (3.133) in the block Schur algebra** (REDUCTION of the
first bound of T. Bałaban, CMP 99 (1985), 389, (3.133), p. 422, to the hypotheses on the rows `Q`
and on `E` below and the regime; everything else proved; AGAINST THE PRINT, FIRST: the torus in
the place of the domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ` (p. 417); the plaquettes only; the
print states (3.133) pointwise and gives no proof of (3.132), p. 422): with the hypotheses and
constants of `IsUniformAveragingFrame.exists_blockNorm_inv_lineCovariance_add_le_of_rows` and a
rate `σ' > 0` with `2 σ' ≤ t_C = min (ν' / 2) (e ν' / (4 c y₀² a₀))` and the counting condition at
`σ'`: `Ĉ = W₁^{1/2} Q (G⁻¹ + E)⁻¹ Q* W₁^{1/2}` is invertible and the constrained minimiser
`H = (G⁻¹ + E)⁻¹ Q* (Q (G⁻¹ + E)⁻¹ Q*)⁻¹` (the print's `H` of (3.126)) has
`𝒩_{σ'}(S⁻¹ H W₁^{-1/2}) ≤ a₀ y₀ 4 d c κ_{σ'}`: the first and third conjuncts of
`Multiscale.blockSchurNorm_constrainedMinimizer_multiscaleOneFormOperator_add_le`, with the
premises discharged as in that theorem. -/
theorem IsUniformAveragingFrame.exists_blockSchurNorm_constrainedMinimizer_add_le_of_rows [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ K₀ c_g c_K lam lamK ϱK εK : ℝ, 0 < K₀ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧
      1 < ϱK ∧ 0 < εK ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (o : List ι), IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N →
      12 * L ^ (k + 1) + 2 ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱK ≤ ϱ →
      2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ → 4 * Fintype.card ι * L ≤ ϱ →
      2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ R : ℕ, 2 * ((R : ℝ) + 1) * L ≤ ϱ → ∀ σ : ℝ, 0 < σ →
      2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      ∀ (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (q₂ : ℝ), 0 ≤ q₂ →
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) →
          (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0) →
      (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        ∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
          ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : EuclideanSpace ℂ κ) -
              ((Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
                EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 fun i ↦
                (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l))) *ᵥ v) (c, i))‖ ^ 2 ≤
            q₂ ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
              ∑ b ∈ univ.filter (fun b : (ι → ZMod (towerSize L N K)) × ι ↦
                ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) ≤
                  (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2) →
      ∀ (E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), 0 ≤ e → E.IsHermitian →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (E *ᵥ v) b‖ ≤ e / layerScale L k Ω b.1 ^ 2 *
          ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι //
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 b.1 : ℝ) ≤
              (R : ℝ) * layerScale L k Ω b.1}, ‖euclideanField v b'.1‖) →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * e ≤ (4 * K₀)⁻¹ →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ)) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * e * Real.exp (2 * ν * ((R : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀)⁻¹ / 4 →
      ∀ δ₁ δ₂ : ℝ, δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)))) →
      δ₂ = q₂ * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) → δ₁ + δ₂ < 1 →
      ∀ ν' : ℝ, 0 < ν' → 2 * ν' ≤ t → 2 * Fintype.card ι * Real.log L ≤ ν' / 2 * (ϱ - 1) →
      ∀ c y₀ a₀ : ℝ,
      c = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) →
      y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν' + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ) →
      a₀ = 2 * (4 * K₀) * Real.exp (2 * Fintype.card ι * t) *
        layerSumConst (Fintype.card ι) L ν' →
      ∀ σ' : ℝ, 0 < σ' → 2 * σ' ≤ min (ν' / 2) (Real.exp 1 * ν' / (4 * c * (y₀ ^ 2 * a₀))) →
      2 * Fintype.card ι * Real.log L ≤ σ' / 2 * (ϱ - 1) →
      IsUnit (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          (Q.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _) *
            (multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l)))
              (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) Q a +
              E.submatrix Subtype.val Subtype.val)⁻¹ *
            (Q.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ))) ∧
      (blockSchurNorm (expWeight σ' fun u v : (ι → ZMod (towerSize L N K)) ⊕
          LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ↦
          layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (Sum.elim id (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ↦
              if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))) u)
            (Sum.elim id (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ↦
              if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))) v))
        (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
          (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod (towerSize L N K)) ⊕
            LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω))
        (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
          (Sum.inr r.1 : (ι → ZMod (towerSize L N K)) ⊕
            LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω))
        (diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
            ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹) *
          constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l)))
              (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) Q a +
              E.submatrix Subtype.val Subtype.val)⁻¹
            (Q.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)⁻¹)) : ℝ) ≤
        a₀ * y₀ * (4 * Fintype.card ι * c * layerSumConst (Fintype.card ι) L σ') := by
  obtain ⟨K₀, ϱ₀, ε₂, hK₀, hε₂, H8⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_of_iSup hΦ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨c_g, c_K, lam, lamK, ϱK, εK, hcg, hcK, hlam, hlamK, hϱK, hεK, H6⟩ :=
    hΦ.exists_isUnit_and_blockNorm_inv_add_le_of_lineMass hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨K₀, c_g, c_K, lam, lamK, max ϱK ϱ₀, min εK ε₂, hK₀, hcg, hcK, hlam, hlamK,
    lt_max_of_lt_left hϱK, lt_min hεK hε₂, fun N K _ k Ω o hgeom hkK hM' hn ho ho' ϱ hϱ hϱA
      hϱA₂ hϱA₃ hsep F hF U ε hε hεε hU R hR σ hσ hcond ν hν hνl hνK hθ hcondν Q q₂ hq₂ hB1 hB2a
      E e he hH hE1 hβe t ht ht1 htν hbud δ₁ δ₂ hδ₁ hδ₂ hδ ν' hν' hν't hcond' c y₀ a₀ hc hy₀ ha₀
      σ' hσ' hσ't hcondσ' ↦ ?_⟩
  have hϱK' : ϱK ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ₀' : ϱ₀ ≤ ϱ := (le_max_right _ _).trans hϱ
  have hϱ1 : 1 < ϱ := hϱK.trans_le hϱK'
  have hϱR : 2 * (R : ℝ) * L ≤ ϱ := by
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    linarith
  have h4L : 4 * L ^ k ≤ towerSize L N K := by
    have := Nat.pow_le_pow_right (show 0 < L by omega) (Nat.le_add_right k 1)
    omega
  have hκσ := layerSumConst_nonneg (Fintype.card ι) L σ
  -- the lower bound with `E` (`h3`) and without it (`hmodel`)
  have h3 := H8 N K k Ω o hgeom hkK hM' h4L ho ho' ϱ hϱ₀' hsep F hF U ε hε
    (hεε.trans (min_le_right _ _)) hU R hR σ hσ hcond Q q₂ hB2a E e he hH hE1 hβe
  have h0 : ∀ b : (ι → ZMod (towerSize L N K)) × ι,
      euclideanField (0 : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) b = 0 := fun b ↦ by
    rw [euclideanField]
    exact WithLp.toLp_zero 2
  have hβ0 : 0 ≤ (L : ℝ) * √(Fintype.card κ) * e := by positivity
  have hβ4 : (L : ℝ) * √(Fintype.card κ) * e ≤ (4 * K₀)⁻¹ :=
    le_trans (le_add_of_nonneg_left (by positivity)) hβe
  have hKβ : 4 * K₀ * ((L : ℝ) * √(Fintype.card κ) * e) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hβ4 (by positivity : (0 : ℝ) ≤ 4 * K₀)
    rwa [mul_inv_cancel₀ (by positivity : (4 * K₀ : ℝ) ≠ 0)] at h
  have hmodel : ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        4 * K₀ * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω
          (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x))
          Q a *ᵥ v)) := fun v ↦ by
    have h := H8 N K k Ω o hgeom hkK hM' h4L ho ho' ϱ hϱ₀' hsep F hF U ε hε
      (hεε.trans (min_le_right _ _)) hU R hR σ hσ hcond Q q₂ hB2a 0 0 le_rfl isHermitian_zero
      (fun w b ↦ by
        rw [zero_mulVec, h0 b, norm_zero]
        exact mul_nonneg (div_nonneg le_rfl (sq_nonneg _))
          (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
      (le_trans (by rw [mul_zero, add_zero]; exact le_add_of_nonneg_right hβ0) hβe) v
    simp only [submatrix_zero, Pi.zero_apply, add_zero] at h
    exact h
  -- the coarse inverse: `hA` at the rate `ν'`
  have hE := blockSchurNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup hgeom hϱ1
    hsep (Nat.cast_nonneg R) hϱR he hν hcondν E hH hE1
  have hQd := blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows o hgeom hϱ1 hsep hR
    hσ hcond hν.le (fun l ↦ ρ (φ (U l))) ha.le Q hB1 hB2a
  have H6' := (H6 N K k Ω hgeom hkK hM' ϱ hϱK' hsep o ho ho' F hF U ε hε
    (hεε.trans (min_le_left _ _)) hU ν hν hνl hνK hθ hcondν (4 * K₀) _ _ t (by positivity) ht
    ht1 htν hbud E hE Q hQd h3).2
  have hA := (Multiscale.blockSchurNorm_scale_inv_mul_scale_inv_le_of_blockNorm_le hgeom hϱ1 hsep
    hν' hν't hcond' (by positivity) _ H6').trans_eq ha₀.symm
  -- the right inverse of the rows and its energy
  have hU' : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ε / layerScale L k Ω p.site ^ 2 := by
    intro p
    have he' : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U p)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
    rw [he', mul_div_assoc]
    exact (hρ _).trans (mul_le_mul_of_nonneg_left (hU p) hCρ)
  have hδpos : 0 < 1 - (δ₁ + δ₂) := by linarith
  have hdpos : 0 < Fintype.card ι := Fintype.card_pos
  have hcpos : 0 < c := by
    rw [hc]
    exact mul_pos two_pos (mul_pos (by positivity) (pow_pos (inv_pos.2 hδpos) 2))
  refine (exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_rows ho ho' hgeom hϱA hϱA₂ hϱA₃
    hsep (fun l ↦ ρ (φ (U l))) (mul_nonneg hCρ hε) hU' hn
    (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) Q ha.le R hR hσ hcond hq₂ hB2a
    hδ₁ hδ₂ hδ).elim fun T hT ↦ ?_
  have hEn : ∀ y : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ,
      RCLike.re (star (T *ᵥ y) ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) Q a +
        E.submatrix Subtype.val Subtype.val) *ᵥ (T *ᵥ y))) ≤
        c * ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 * ‖y r‖ ^ 2 := fun y ↦ by
    have h1 := Multiscale.re_star_dotProduct_multiscaleOneFormOperator_add_le_two_mul
      (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) Q a
      (by positivity : (0 : ℝ) < 4 * K₀) hβ0 hKβ hmodel E
      (fun w ↦ norm_star_dotProduct_mulVec_le_of_norm_euclideanField_mulVec_le_iSup hgeom.one_le
        hgeom.nested hsep (Nat.cast_nonneg R) hϱR he E hH hE1 w) (T *ᵥ y)
    have hsum : ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖y q‖ ^ 2 =
        ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 * ‖y r‖ ^ 2 :=
      sum_congr rfl fun r _ ↦ by rw [levelBondWeight, one_div]
    refine (h1.trans (mul_le_mul_of_nonneg_left (hT.2 y) zero_le_two)).trans_eq ?_
    rw [hsum, hc]
    exact (mul_assoc _ _ _).symm
  have hY := (Multiscale.blockSchurNorm_scale_submatrix_scale_le_of_rows o hgeom hϱ1 hsep hR hσ
    hcond hν'.le (fun l ↦ ρ (φ (U l))) Q hB1 hB2a).trans_eq hy₀.symm
  have h6 := Multiscale.blockSchurNorm_constrainedMinimizer_multiscaleOneFormOperator_add_le h3 hA
    hgeom (by positivity) ha.le hH hT.1 hcpos hEn hν' hY hϱ1 hsep hσ' hσ't hcondσ'
  exact ⟨h6.1, h6.2.2⟩

open scoped Matrix.Norms.L2Operator in
/-- **Witness of the hypotheses of
`IsUniformAveragingFrame.exists_blockSchurNorm_constrainedMinimizer_add_le_of_rows`, jointly**: at
the data of `exists_blockNorm_scale_inv_lineCovariance_scale_le_of_rows_contourFrame_const_univ`
(the frame of the print's average, `N ≥ 12 L + 2`, the constant domains, the trivial field with
`ε = 0`, `Q(1)` at `R = d + 1`, `q₂ = 0`, `E = 0`, `e = 0`, `δ₁ = δ₂ = 0`, `σ = ν`, the budget rate
`t`, `ν' = t / 2`, the constants `c`, `y₀`, `a₀` of the theorem) with `σ' = t_C / 2` and a
separation `ϱ` also above `1 + 16 d log L / (4 σ')`, all the hypotheses hold together, for every
depth `k`, ordering `o` and contour family `F`; the conclusion's first conjunct is stated.
Exercises: (i) premise satisfiability only. The smallness of `q₂`, `e`, `ε`, `t`, the size of `ϱ`
and of the volume are regime-dependent. -/
theorem exists_blockSchurNorm_constrainedMinimizer_add_le_of_rows_contourFrame_const_univ
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) {Cρ : ℝ}
    (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∀ (N : ℕ) [NeZero N], 12 * L + 2 ≤ N → ∀ (k : ℕ) (o : List ι), o.Nodup →
      (∀ μ, μ ∈ o) → ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      IsUnit
          (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N k))) L k
              (fun _ ↦ univ) × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
            ((levelLineSumMatrix univ o L k (fun _ ↦ univ)
              (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                l))).submatrix
                id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ → _) *
              (multiscaleOneFormOperator univ L k (fun _ ↦ univ)
                (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))
                (cellKernelMatrix L k (fun _ ↦ univ) (fun c x ↦ contourFrame _ L N k F
                  (1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                  (layer k (fun _ ↦ univ) c) x ρ))
                (levelLineSumMatrix univ o L k (fun _ ↦ univ)
                  (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) a +
                (0 : Matrix (((ι → ZMod (towerSize L N k)) × ι) × κ)
                  (((ι → ZMod (towerSize L N k)) × ι) × κ) ℂ).submatrix Subtype.val
                    Subtype.val)⁻¹ *
              ((levelLineSumMatrix univ o L k (fun _ ↦ univ)
                (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B)
                  l))).submatrix
                  id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N k))) κ → _))ᴴ) *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N k))) L k
              (fun _ ↦ univ) × κ ↦
              ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ))) := by
  intro N _ hN k o ho ho' F hF
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ hL ha
  have hC : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_g, c_K, lam, lamK, ϱK, εK, hK₀, -, hcK, hlam, hlamK, -, hεK, H⟩ :=
    hΦ.exists_blockSchurNorm_constrainedMinimizer_add_le_of_rows hγ hε₀ hC hCρ hρ hL ha
  have hL1 : 1 ≤ L := by omega
  have hLn : L ^ k ∣ towerSize L N k := ⟨N, towerSize_eq k⟩
  have hn : 12 * L ^ (k + 1) + 2 ≤ towerSize L N k := by
    have h1 : 1 ≤ L ^ k := Nat.one_le_pow _ _ (by omega)
    have h2 := Nat.mul_le_mul_left (L ^ k) hN
    rw [towerSize_eq, pow_succ]
    nlinarith
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hd' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hd
  have hL1' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hlog : 0 < Real.log L := Real.log_pos hL1'
  have hm : 0 < min lam lamK := lt_min hlam hlamK
  obtain ⟨ν, hν, hνl, hνK, hθ₂, hcond₂⟩ := Multiscale.exists_rate_of_one_add_le hd hL1' hlam
    hlamK (ϱ := 1 + 16 * Fintype.card ι * Real.log L / min lam lamK) le_rfl
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hK4 : (0 : ℝ) < (4 * K₀)⁻¹ := inv_pos.2 (by positivity)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = Real.exp (2 * Fintype.card ι * ν) *
      (2 * Fintype.card ι + 2 / ν) := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℝ, m₁ = (√(2 * a * (1 + (0 : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((ν + ν) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν) := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]
    positivity
  have hm₁0 : 0 ≤ m₁ := by
    rw [hm₁]
    positivity
  have hC1 : 0 < 2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
      (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹) := by positivity
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = min (min (1 / 2) (ν / 2)) ((4 * K₀)⁻¹ /
      (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 + 4 * Fintype.card ι * (L : ℝ) ^ 2 *
        (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹)))) := ⟨_, rfl⟩
  have ht : 0 < t := by
    rw [ht_def]
    exact lt_min (lt_min (by norm_num) (half_pos hν)) (div_pos hK4 (by positivity))
  have ht1 : t ≤ 1 / 2 := by
    rw [ht_def]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have htν : t ≤ ν / 2 := by
    rw [ht_def]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have htB : t ≤ (4 * K₀)⁻¹ / (4 * (2 * (Fintype.card ι : ℝ) * Real.exp 1 +
      4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * 0) + c₁ * (m₁ + (4 * K₀)⁻¹))) := by
    rw [ht_def]
    exact min_le_right _ _
  have he₀ : (L : ℝ) * √(Fintype.card κ) * 0 *
      Real.exp (2 * ν * ((((Fintype.card ι + 1 : ℕ) : ℝ)) * L + 2 * Fintype.card ι)) *
        layerSumConst (Fintype.card ι) L ν ≤ (4 * K₀)⁻¹ := by
    rw [mul_zero, zero_mul, zero_mul]
    exact hK4.le
  have hbud := conjugationBudget_le_of_le (Nat.cast_nonneg (Fintype.card ι))
    (sq_nonneg (L : ℝ)) hCρ hc₁0 le_rfl he₀ ht.le (ht1.trans (by norm_num)) hC1 htB
  rw [hc₁, hm₁] at hbud
  have hν' : 0 < t / 2 := half_pos ht
  have h4ν' : 0 < 4 * (t / 2) := by positivity
  have hdpos : 0 < Fintype.card ι := Fintype.card_pos
  have hκνpos := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  have hκν'pos := layerSumConst_pos (Fintype.card ι) L (by omega) hν'
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁ : ℝ, δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * 0)) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * 0)))) := ⟨_, rfl⟩
  obtain ⟨δ₂, hδ₂⟩ : ∃ δ₂ : ℝ, δ₂ = 0 * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) := ⟨_, rfl⟩
  have hδ : δ₁ + δ₂ < 1 := by
    rw [hδ₁, hδ₂]
    norm_num
  have hδpos : 0 < 1 - (δ₁ + δ₂) := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * 0)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    exact mul_pos two_pos (mul_pos (by positivity) (pow_pos (inv_pos.2 hδpos) 2))
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + (0 : ℝ) ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) := ⟨_, rfl⟩
  have hy₀pos : 0 < y₀ := by
    rw [hy₀]
    positivity
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 2 * (4 * K₀) * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have ha₀pos : 0 < a₀ := by
    rw [ha₀]
    positivity
  obtain ⟨tC, htC⟩ : ∃ tC : ℝ,
      tC = min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * c * (y₀ ^ 2 * a₀))) := ⟨_, rfl⟩
  have htCpos : 0 < tC := by
    rw [htC]
    exact lt_min (by positivity) (by positivity)
  obtain ⟨ϱ', hϱ'_def⟩ : ∃ ϱ : ℝ, ϱ = max ϱK (max (1 + 16 * Fintype.card ι * Real.log L /
      min lam lamK) (max (1 + 16 * Fintype.card ι * Real.log L / (4 * (t / 2)))
        (max (2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L)
          (max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3)
            (max (4 * Fintype.card ι * (L : ℝ))
              (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)))))) := ⟨_, rfl⟩
  obtain ⟨ϱ, hϱ_def⟩ : ∃ ϱ : ℝ, ϱ = max ϱ'
      (1 + 16 * Fintype.card ι * Real.log L / (4 * (tC / 2))) := ⟨_, rfl⟩
  have hϱ' : ϱ' ≤ ϱ := by
    rw [hϱ_def]
    exact le_max_left _ _
  have hϱσ : 1 + 16 * Fintype.card ι * Real.log L / (4 * (tC / 2)) ≤ ϱ := by
    rw [hϱ_def]
    exact le_max_right _ _
  have hϱK' : ϱK ≤ ϱ := by
    rw [hϱ'_def] at hϱ'
    exact (le_max_left _ _).trans hϱ'
  have hϱ₂ : 1 + 16 * Fintype.card ι * Real.log L / min lam lamK ≤ ϱ := by
    rw [hϱ'_def] at hϱ'
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ'
  have hϱμ : 1 + 16 * Fintype.card ι * Real.log L / (4 * (t / 2)) ≤ ϱ := by
    rw [hϱ'_def] at hϱ'
    exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ'
  have hϱR : 2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L ≤ ϱ := by
    rw [hϱ'_def] at hϱ'
    exact ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hϱ'
  have hϱ5 : 2 * Fintype.card ι * ((L : ℝ) + 2) + 3 ≤ ϱ := by
    rw [hϱ'_def] at hϱ'
    exact (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ'
  have hϱA₂ : 4 * Fintype.card ι * (L : ℝ) ≤ ϱ := by
    rw [hϱ'_def] at hϱ'
    exact ((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ'
  have hϱA₃ : 2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ := by
    rw [hϱ'_def] at hϱ'
    exact ((((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ'
  have hϱA : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ := by linarith
  have hϱ₂1 : 0 < 16 * (Fintype.card ι : ℝ) * Real.log L / min lam lamK :=
    div_pos (by positivity) hm
  have hθ : Real.log L / (ϱ - 1) ≤ ν :=
    (div_le_div_of_nonneg_left hlog.le (by linarith) (by linarith)).trans hθ₂
  have hcondν : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) :=
    hcond₂.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hcond' : 2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) := by
    have h := (Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1' h4ν' hϱμ).2
    have e4 : 4 * (t / 2) / 4 / 2 = t / 2 / 2 := by ring
    rwa [e4] at h
  have hσ't : 2 * (tC / 2) ≤ min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * c * (y₀ ^ 2 * a₀))) := by
    rw [← htC]
    linarith
  have hcondσ' : 2 * Fintype.card ι * Real.log L ≤ tC / 2 / 2 * (ϱ - 1) := by
    have h := (Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1'
      (by positivity : (0 : ℝ) < 4 * (tC / 2)) hϱσ).2
    have e4 : 4 * (tC / 2) / 4 / 2 = tC / 2 / 2 := by ring
    rwa [e4] at h
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn ϱ
  have h0 : ∀ b : (ι → ZMod (towerSize L N k)) × ι,
      euclideanField (0 : ((ι → ZMod (towerSize L N k)) × ι) × κ → ℂ) b = 0 := fun b ↦ by
    rw [euclideanField]
    exact WithLp.toLp_zero 2
  have key := H N k k (fun _ ↦ univ) o hgeom le_rfl (Nat.zero_le _) hn ho ho' ϱ hϱK' hϱA hϱA₂
    hϱA₃ hsep F hF 1 0 le_rfl hεK.le (fun p ↦ by simp [plaquetteHolonomy, squareHolonomy])
    (Fintype.card ι + 1) hϱR ν hν hcondν ν hν hνl hνK hθ hcondν
    (levelLineSumMatrix univ o L k (fun _ ↦ univ)
      (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary B) l))) 0 le_rfl
    (fun c b h ↦ levelLineSumMatrix_block_eq_zero_of_lt_dist o hgeom _ c b (by
      push_cast at h
      exact h))
    (fun c ↦ ⟨1, fun w ↦ by simp⟩) 0 0 le_rfl isHermitian_zero
    (fun w b ↦ by
      rw [zero_mulVec, h0 b, norm_zero]
      exact mul_nonneg (div_nonneg le_rfl (sq_nonneg _))
        (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
    (by simpa using hK4.le) t ht.le ht1 htν hbud δ₁ δ₂ hδ₁ hδ₂ hδ (t / 2) hν'
    (by linarith) hcond' c y₀ a₀ hc hy₀ ha₀ (tC / 2) (half_pos htCpos) hσ't hcondσ'
  exact key.1

end LatticeGauge

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_pointwise_inv_add_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsUniformAveragingFrame.exists_pointwise_inv_add_le_of_rows

/-- info:
'LatticeGauge.exists_pointwise_inv_add_le_of_rows_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_pointwise_inv_add_le_of_rows_contourFrame_const_univ

/-- info:
'LatticeGauge.Multiscale.re_star_dotProduct_multiscaleOneFormOperator_add_le_two_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.re_star_dotProduct_multiscaleOneFormOperator_add_le_two_mul

/-- info:
'LatticeGauge.Multiscale.blockSchurNorm_scale_inv_mul_scale_inv_le_of_blockNorm_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.blockSchurNorm_scale_inv_mul_scale_inv_le_of_blockNorm_le

/-- info:
'LatticeGauge.Multiscale.blockSchurNorm_scale_submatrix_scale_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.blockSchurNorm_scale_submatrix_scale_le_of_rows

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_blockNorm_inv_lineCovariance_add_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_blockNorm_inv_lineCovariance_add_le_of_rows

/-- info:
'LatticeGauge.exists_blockNorm_inv_lineCovariance_add_le_of_rows_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_blockNorm_inv_lineCovariance_add_le_of_rows_contourFrame_const_univ

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_blockNorm_scale_inv_lineCovariance_scale_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_blockNorm_scale_inv_lineCovariance_scale_le_of_rows

/-- info:
'LatticeGauge.exists_blockNorm_scale_inv_lineCovariance_scale_le_of_rows_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_blockNorm_scale_inv_lineCovariance_scale_le_of_rows_contourFrame_const_univ

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_blockSchurNorm_constrainedMinimizer_add_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_blockSchurNorm_constrainedMinimizer_add_le_of_rows

/-- info:
'LatticeGauge.exists_blockSchurNorm_constrainedMinimizer_add_le_of_rows_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_blockSchurNorm_constrainedMinimizer_add_le_of_rows_contourFrame_const_univ
