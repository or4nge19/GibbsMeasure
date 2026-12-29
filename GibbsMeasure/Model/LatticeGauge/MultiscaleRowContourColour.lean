/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumOverlapSharp
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowContourInstance
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowLevelBondColour

/-!
# The rows of the block-sum averages at `L ≥ 2`, compared by a colour

The rows of `MultiscaleRowContourInstance` for every `L ≥ 2`: the coefficient `4` of the overlap
step takes the place of `3`, at a smaller plaquette constant. The unitary of the comparison (2) is
the adjoint colour of an element of `unitary A`, and the kernel form of the gauge covariance (4)
needs no invertibility.

* `exists_norm_towerBlockSumAverageNormalized_single_le_of_isLevelBond_of_coeff`: the entry bound
  with a coefficient `ρ`;
* `exists_towerLevelLineSum_rows_adjointColour`: the six properties of the rows.
-/

@[expose] public section

open Finset Matrix
open scoped Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The entry bound of a row on one link, every `L ≥ 2`**: as
`exists_norm_towerBlockSumAverageNormalized_single_le_of_isLevelBond`, with the coefficient `ρ` of
`exists_norm_towerBlockSumAverageNormalized_le_of_isLevelBond_of_coeff` in the place of `3`. -/
theorem exists_norm_towerBlockSumAverageNormalized_single_le_of_isLevelBond_of_coeff
    {A : Type*} [CStarAlgebra A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) : ∃ r > 0,
    ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ},
    (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) →
    (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₁ : ℝ}, 0 ≤ ε₁ →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2) →
    ∀ {ε₀ : ℝ}, (L : ℝ) ^ 2 * ε₁ ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 2 * Fintype.card ι + 3 ≤ s → 2 * (s + 1) ≤ N →
    (((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1) * L ≤ ϱ → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    ∀ {ρ : ℝ}, 0 ≤ ρ →
    (2 - (L : ℝ)⁻¹) * ρ + 1 + 2 * ρ * (Fintype.card ι * E) * (L : ℝ)⁻¹ ≤ ρ * L →
    ∀ {j : ℕ}, j ≤ K → ∀ {S : Finset (ι → ZMod (towerSize L N K))}
    {y : ι → ZMod (towerSize L N K)} {μ : ι}, IsLevelBond S L k Ω j y μ →
    ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (e : selfAdjoint A),
      (L : ℝ) ^ (Fintype.card ι * j) *
          ‖(towerBlockSumAverageNormalized contourFamily U (K - j) (Pi.single l e)
            ⟨towerIndex L N K (K - j) y, μ⟩ : A)‖ ≤ (1 + ρ * E) * ‖e‖ := by
  obtain ⟨r, hr, H⟩ :=
    exists_norm_towerBlockSumAverageNormalized_le_of_isLevelBond_of_coeff (ι := ι) (A := A) hL
  refine ⟨r, hr, fun N K _ hN k Ω ϱ hΩ hsep U ε₁ hε₁ hU ε₀ hε hC hρ hεr s hs hsN hϱ E hE ρ hρ0
    hcoef j hjK S y μ hb l e ↦ ?_⟩
  have h := H N K hN hΩ hsep U hε₁ hU hε hC hρ hεr hs hsN hϱ hE hρ0 hcoef hjK hb
    (Pi.single l e : FineField ι A L N K)
  have hε₀ : 0 ≤ ε₀ := (mul_nonneg (by positivity) hε₁).trans hε
  have hE0 : 0 ≤ E := le_trans (mul_nonneg (mul_nonneg (mul_nonneg
    (stepBlockSumConst_nonneg (ι := ι) (A := A) L) (by positivity)) hε₀) (by positivity)) hE
  have hP : (0 : ℝ) < (L : ℝ) ^ (Fintype.card ι * j) :=
    pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hline := towerLineMajorant_le_towerPairMajorant (Nat.sub_le K j)
    (f := fun l' ↦ ‖(Pi.single l e : FineField ι A L N K) l'‖) (fun _ ↦ norm_nonneg _)
    (⟨towerIndex L N K (K - j) y, μ⟩ : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι)
  rw [Nat.sub_sub_self hjK, towerCorner_towerIndex_of_blockCorner (Nat.sub_le K j)
    (by rw [Nat.sub_sub_self hjK]; exact hb.1)] at hline
  have hpair : blockPairSum (towerIndex L N K (K - j))
      (fun l' ↦ ‖(Pi.single l e : FineField ι A L N K) l'‖)
      ⟨towerIndex L N K (K - j) y, μ⟩ ≤ ‖e‖ := by
    refine (blockPairSum_norm_single_le (towerIndex L N K (K - j)) l e _).trans ?_
    split_ifs
    exacts [le_rfl, norm_nonneg _]
  have hpair' := mul_le_mul_of_nonneg_left hpair (inv_nonneg.2 hP.le)
  have h1 := h.trans (add_le_add (hline.trans hpair')
    (mul_le_mul_of_nonneg_left hpair' (mul_nonneg hρ0 hE0)))
  refine (mul_le_mul_of_nonneg_left h1 hP.le).trans (le_of_eq ?_)
  rw [← one_add_mul, mul_left_comm, mul_inv_cancel_left₀ hP.ne']

variable {A κ : Type*} [Fintype κ] [DecidableEq κ] [CStarAlgebra A]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

open scoped Matrix.Norms.L2Operator in
/-- **The rows of the averages at small plaquettes, every `L ≥ 2`, compared by a colour**: there
are `K_Q, C_Ξ ≥ 0` and, for every `q > 0`, constants `α₁ > 0`, `ϱ₂`, `ν₁`, all bound before the
volume, the depth, the geometry and the background, such that the matrix `Q` of the block-sum
averages on the bonds of the levels satisfies:
(1) the colour block of `Q` at `(c, x)` is `0` beyond the distance `R L^{j(c)}`, `R = 2 (d + 1) L`;
(2) for every bond `c` there is `u : unitary A` with
`‖(Q v)_c - Ad(u) (Q^m v)_c‖² ≤ q² (L^{j(c)})^{d+2} ∑_{dist(x, y_c) ≤ R L^{j(c)}} ‖v(x)‖²`, `Q^m`
the covariant line sums;
(3) every colour block on the row of `c` has norm at most `K_Q L^{j(c)}`;
(4) `Q₁ D w = 0` for every `w` whose cell averages vanish;
(5), (6) the matrix of the second jets of the rows at a multiplier of size
`B_φ L^{d j(c)} / L^{4 j(c)}` is bounded by `C_Ξ B_φ ℓ(x)⁻²` and is Hermitian for a real
multiplier. -/
theorem exists_towerLevelLineSum_rows_adjointColour [Nonempty ι] [FiniteDimensional ℂ A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ KQ CΞ : ℝ, 0 ≤ KQ ∧ 0 ≤ CΞ ∧ ∀ q : ℝ, 0 < q → ∃ α₁ ϱ₂ : ℝ, ∃ ν₁ : ℕ, 0 < α₁ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₁ ≤ N →
    ∀ ϱ : ℝ, ϱ₂ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α₁ / layerScale L k Ω p.site ^ 2) →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) <
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ Q (c, i) (x, i')) = 0) ∧
      (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        ∃ u : unitary A, ∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
          ‖WithLp.toLp 2 (fun i ↦ (Q *ᵥ v) (c, i)) -
            (selfAdjoint.adjointColour b τ hτ hb u : 𝔼 →L[ℂ] 𝔼)
              (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω
                (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)) *ᵥ v) (c, i)))‖ ^ 2 ≤
            q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
              ∑ x ∈ univ.filter (fun x : (ι → ZMod (towerSize L N K)) × ι ↦
                ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) ≤
                    ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
                ‖euclideanField v x‖ ^ 2) ∧
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (x, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ)) ∧
      (∀ w : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ,
        averageOn univ L k Ω (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
          contourFamily k Ω W c z (selfAdjoint.adjointColour b τ hτ hb))) *ᵥ w = 0 →
        Q.submatrix id (Subtype.val :
            BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _) *ᵥ
          ((torusDiffMatrix (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (W e))).submatrix
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)
            Subtype.val *ᵥ w) = 0) ∧
      (∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
        0 ≤ Bφ → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) →
        ∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : (ι → ZMod (towerSize L N K)) × ι),
          ‖euclideanField ((Matrix.of fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
              fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
                (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                  0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                    ℝ) : ℂ)) *ᵥ v) x‖ ≤
            CΞ * Bφ / layerScale L k Ω x.1 ^ 2 *
              ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι // ((SimpleGraph.addCayley (Set.range
                fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 x.1 : ℝ) ≤
                  ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * layerScale L k Ω x.1},
                ‖euclideanField v b'.1‖) ∧
      ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ,
        (∀ c i, star (φm c i) = φm c i) →
          (Matrix.of fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
              fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
                (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                  0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                    ℝ) : ℂ)).IsHermitian := by
  obtain ⟨r₃, hr₃, H3⟩ :=
    exists_mulVec_torusDiffMatrix_eq_zero_of_gaugeAverage_eq_zero_of_plaquette
      (ι := ι) (A := A) (κ := κ) hL b hτ hb
  obtain ⟨χ₁, hχ₁, r₁, hr₁, H1⟩ :=
    exists_norm_sq_towerBlockSumAverage_sub_adjointColour_levelLineSum_le (ι := ι) (A := A)
      (κ := κ) hL b hτ hb
  obtain ⟨r₂, hr₂, H2⟩ :=
    exists_norm_towerBlockSumAverageNormalized_single_le_of_isLevelBond_of_coeff (ι := ι)
      (A := A) hL
  obtain ⟨α₅, hα₅, CΞ, hCΞ, ν₅, H5⟩ :=
    exists_norm_euclideanField_towerNewCoordHessian_mulVec_le (ι := ι) (A := A) b hL
  obtain ⟨α₆, hα₆, ν₆, H6⟩ := exists_isHermitian_towerNewCoordHessian (ι := ι) (A := A) b hL
  obtain ⟨χ, hχ, Hχ⟩ := exists_norm_sq_le_sum_repr_sq b
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hnb : 0 ≤ ∑ a, ‖b a‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨Fintype.card κ * (χ * 2 * ∑ a, ‖b a‖), CΞ, by positivity, hCΞ, fun q hq ↦ ?_⟩
  -- the transport constant of the frame at the scale `s = 8 d + 6`
  obtain ⟨cs, hcs⟩ : ∃ cs : ℝ, cs = 2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) +
      2 * (4 * π * (Fintype.card ι + 1) ^ 2) := ⟨_, rfl⟩
  have hcs0 : 0 ≤ cs := by rw [hcs]; positivity
  obtain ⟨ε₀, hε₀, h1, h2, h3, -, h5⟩ :=
    exists_pos_rowCompare_smallness (ι := ι) A L (lt_min (lt_min hr₁ hr₂) hr₃)
      (f := fun ε ↦ max (2 * (2 * (Fintype.card κ *
        (χ₁ * (blockSumCompareConst ι A L ε (cs * ε) *
          Real.exp (blockSumCompareConst ι A L ε (cs * ε))) * ∑ a', ‖b a'‖) *
        (2 * χ₁ * (1 + 4 * (stepBlockSumConst ι A L * (2 + cs) * ε *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹))) * ∑ a', ‖b a'‖)) +
        2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * (cs * ε))) ^ 2))
        (q ^ 2 * (4 * (Fintype.card ι * (stepBlockSumConst ι A L * (2 + cs) * ε *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹))))))
      (Continuous.max (by unfold blockSumCompareConst; fun_prop) (by fun_prop))
      (by simp [blockSumCompareConst]) (c := q ^ 2) (by positivity)
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = stepBlockSumConst ι A L * (2 + cs) * ε₀ *
      ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hEdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg (stepBlockSumConst_nonneg L) (by positivity))
      hε₀.le) (by positivity)
  rw [← hEdef, max_lt_iff] at h5
  have hdE : (Fintype.card ι : ℝ) * E ≤ 1 / 4 := by
    have := (mul_lt_iff_lt_one_right (by positivity : 0 < q ^ 2)).1 h5.2
    linarith only [this]
  have hcoef := two_sub_inv_mul_four_add_one_add_le_of_two_le hL2 hdE
  have hLL : (0 : ℝ) ≤ (L : ℝ) * ((L : ℝ) - 1) := mul_nonneg hL0.le (by linarith)
  have hB0 : 0 ≤ blockSumCompareConst ι A L ε₀ (cs * ε₀) := by
    unfold blockSumCompareConst
    exact div_nonneg (mul_nonneg (stepBlockSumConst_nonneg L) (add_nonneg (add_nonneg
      (by positivity) (by positivity)) (div_nonneg (by positivity) hLL))) hLL
  obtain ⟨C₁, hC₁def⟩ : ∃ C₁ : ℝ, C₁ = 2 * (Fintype.card κ *
      (χ₁ * (blockSumCompareConst ι A L ε₀ (cs * ε₀) *
        Real.exp (blockSumCompareConst ι A L ε₀ (cs * ε₀))) * ∑ a', ‖b a'‖) *
      (2 * χ₁ * (1 + 4 * E) * ∑ a', ‖b a'‖)) +
    2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
      ((Fintype.card ι + 1) * (cs * ε₀))) ^ 2 := ⟨_, rfl⟩
  have hC₁ : 0 ≤ C₁ := by
    rw [hC₁def]
    refine add_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg hχ₁.le (mul_nonneg hB0 (Real.exp_pos _).le)) hnb))
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hχ₁.le) (by linarith)) hnb)))
      (mul_nonneg zero_le_two (sq_nonneg _))
  have hqC : 2 * C₁ ≤ q ^ 2 := by
    rw [hC₁def]
    exact h5.1.le
  have h14 : 1 + 4 * E ≤ 2 := by
    linarith only [(le_mul_of_one_le_left hE0 hd1).trans hdE]
  subst hcs
  have hα₁ : 0 < min (min α₅ α₆) (ε₀ / (L : ℝ) ^ 2) :=
    lt_min (lt_min hα₅ hα₆) (div_pos hε₀ (by positivity))
  refine ⟨min (min α₅ α₆) (ε₀ / (L : ℝ) ^ 2),
    max ((((Fintype.card ι : ℝ) + 1) * (3 * ((8 * Fintype.card ι + 6 : ℕ) : ℝ) +
      5 * L + 2) + 1) * L) (2 * ((Fintype.card ι : ℝ) + 2) * L),
    max (max ν₅ ν₆) (2 * ((2 * Fintype.card ι + 3) * L + 1) + 2 * (8 * Fintype.card ι + 6 + 1)),
    hα₁, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' W hW Q hQ ↦ ?_⟩
  -- the volume
  have hN5 : ν₅ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN6 : ν₆ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNb : 2 * ((2 * Fintype.card ι + 3) * L + 1) + 2 * (8 * Fintype.card ι + 6 + 1) ≤ N :=
    (le_max_right _ _).trans hN
  have hN1 : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N :=
    (by omega : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ N).trans
      (Nat.le_mul_of_pos_left N (by omega))
  have hN2 : 2 * (8 * Fintype.card ι + 6 + 1) ≤ N := by omega
  -- the separation
  have hϱQ := (le_max_left _ _).trans hϱ
  have hϱE : 2 * ((Fintype.card ι : ℝ) + 2) * L ≤ ϱ := (le_max_right _ _).trans hϱ
  -- the plaquettes
  have hα0 : (0 : ℝ) ≤ min (min α₅ α₆) (ε₀ / (L : ℝ) ^ 2) := hα₁.le
  have hε : (L : ℝ) ^ 2 * min (min α₅ α₆) (ε₀ / (L : ℝ) ^ 2) ≤ ε₀ :=
    (le_div_iff₀' (by positivity)).1 (min_le_right _ _)
  have hr12 := h3.trans_le (min_le_left (min r₁ r₂) r₃)
  have hRc : ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) = 2 * ((Fintype.card ι : ℝ) + 1) * L := by
    push_cast
    ring
  have hR1 : (Fintype.card ι : ℝ) + 1 ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := by
    rw [hRc]
    nlinarith only [hL2, hd1]
  refine ⟨fun c x hx ↦ towerLevelLineSum_block_eq_zero_of_lt_dist b hkK W hQ hR1 c x hx,
    fun c ↦ ?_, fun c x ↦ ?_, ?_, fun φm Bφ hBφ hφ v x ↦ ?_, fun φm hreal ↦ ?_⟩
  · have hj : (c.1.1.1 : ℕ) ≤ K := (Nat.lt_succ_iff.1 c.1.1.1.2).trans hkK
    obtain ⟨u, hu⟩ := H1 N K hN1 hgeom.nested hsep W hα0 hW hε h1.le h2
      (hr12.trans_le (min_le_left _ _)) (s := 8 * Fintype.card ι + 6) le_rfl hN2 hϱQ (E := E)
      hEdef.ge (by norm_num) hcoef hj c.2 ho ho'
    rw [← hC₁def] at hu
    refine ⟨u, fun v ↦ (norm_sq_towerLevelLineSum_row_sub_le_of_real b hkK W
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)) o hQ c hC₁ hR1
      (selfAdjoint.adjointColour b τ hτ hb u) hu v).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqC (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · have hj : (c.1.1.1 : ℕ) ≤ K := (Nat.lt_succ_iff.1 c.1.1.1.2).trans hkK
    exact norm_towerLevelLineSum_block_le_of_single b hχ.le (fun z ↦ (Hχ z).2) hkK W hQ c
      (B := 2) zero_le_two (fun l e ↦ (H2 N K hN1 hgeom.nested hsep W hα0 hW hε h1.le h2
        (hr12.trans_le (min_le_right _ _)) (s := 8 * Fintype.card ι + 6) (by omega) hN2 hϱQ
        (E := E) hEdef.ge (by norm_num) hcoef hj c.2 l e).trans
          (mul_le_mul_of_nonneg_right h14 (norm_nonneg _))) x
  · exact H3 N K hN1 hkK hgeom hsep W hα0 hW hε h1.le (h3.trans_le (min_le_right _ _))
      (s := 8 * Fintype.card ι + 6) (by omega) hϱQ (fun x _ ↦ mem_univ _) hQ
  · rw [hRc]
    exact H5 N K hN5 hkK hgeom.nested hϱE hsep W _ hα0
      ((min_le_left _ _).trans (min_le_left _ _)) hW φm Bφ hBφ hφ v x
  · have h0 : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) + 2) * L := by positivity
    exact H6 N K hN6 hkK hgeom.nested (by linarith only [h0, hϱE]) hsep W _ hα0
      ((min_le_left _ _).trans (min_le_right _ _)) hW φm hreal

end LatticeGauge.Multiscale
