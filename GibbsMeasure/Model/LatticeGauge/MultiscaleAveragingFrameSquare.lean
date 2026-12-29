/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameBound
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameParametrix
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCornerParametrixSquare

/-!
# The inverse of the coarse operator of a uniformly averaging frame family

The block-spin theorems of `MultiscaleCornerParametrixSquare.lean` (T. Bałaban, CMP 99 (1985),
389, Theorem 3.9 and (3.95)–(3.96)), restated for every uniformly averaging frame family
(`IsUniformAveragingFrame`); the carrier statements on `gaugeAverageKernel` are derived at the
(0.4) instance (`example`s against `type_of%`).

* `IsUniformAveragingFrame.exists_isUnit_weightedRowNorm_ringInverse_cornerGreenSq_le`: the global
  coarse operator `K = Q'G'²Q'*` is invertible and `K⁻¹` is bounded in the weighted row norms
  `w_t` (`ℓ(y)^{(d+4)/2} / ℓ(x)^{(d+4)/2} e^{t ρ(x, y)}`) for `0 ≤ t ≤ t₀`;
* `IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_mul_cutoff_chartInverse_le`: the `w_t`
  bound of the cutoff sum `∑_β |X β h_β C_β h_β|` against the local inverses of the patches;
* `IsUniformAveragingFrame.exists_weightedRowNorm_sum_mul_cutoff_chartInverse_le`: the same bound
  for the sum `∑_β X β h_β C_β h_β` itself;
* `Multiscale.lie_cutoffDiagonal_multiscaleOperator_frame_eq_of_layer_eq`: the defect `⁅χ, Δ'_a⁆` of
  a cutoff, for the kernel of any frame read at the layer, reads two geometries alike where their
  layers agree on the support of `χ`;
* `Multiscale.weightedRowNorm_exp_lie_chartInverse_frame_le_of_layer_eq`: a bound of the defect of a
  local propagator of such a kernel bounds it in the weights of a larger geometry;
* `IsUniformAveragingFrame.exists_weightedRowNorm_exp_coverBump_pieces_le`: the three pieces of the
  change of domain at a cube (the global and local propagators and the defect of the bump);
* `IsUniformAveragingFrame.exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le`: the change of
  domain of `G'²` at a cube, on the sites;
* `IsUniformAveragingFrame.exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le`: the rows of
  the second sum of (3.95) at a cube;
* `IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_cornerGreenSq_sub_le`: the second sum of
  (3.95), majorant form, is at most `c (X / M + e^{-r (2M / (5L) - 2)})`;
* `IsUniformAveragingFrame.exists_weightedRowNorm_sum_cutoff_cornerGreenSq_sub_le`: **the second sum
  of (3.95)** is at most `c (X / M + e^{-r (2M / (5L) - 2)})`;
* `IsUniformAveragingFrame.exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq`:
  `‖R‖ < 1/2` in `w_t`, `K` invertible and the series (3.96) `K⁻¹ = ∑_n C₀ Rⁿ`
  (Theorem 3.9);
* `IsUniformAveragingFrame.exists_weightedRowNorm_ringInverse_cornerGreenSq_le`:
  `‖K⁻¹‖_{w_t} ≤ 2 c₀` from the series;
* `IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cornerGreenSq_le_mul_exp_add`: the walk
  expansion `K⁻¹ = ∑_ω walkProd P T ω` with its bounds (CMP 99 (3.96)–(3.99));
* `IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cornerGreenSq`: the walk series (3.98) with
  the bound (3.99) in the carrier's weaker form (`1/2` per step).
-/

@[expose] public section

open Finset

namespace LatticeGauge

open Multiscale Abelian

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **The global coarse operator of a uniformly averaging frame family is invertible with a
weighted bound on its inverse** (the abstract form of
`Multiscale.exists_isUnit_and_weightedRowNorm_ringInverse_cornerGreenSq_le`): if `Φ` is uniformly
averaging at `(M', a, γ, ε₁, ϱ₁, C₀)` with `γ, ε₁ > 0`, `C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`,
then for `L ≥ 2`, `a > 0` there are `c ≥ 0`, `t₀ > 0`, a separation `ϱc` and `ε₂ > 0` such that on
every torus with `M' ≤ L N`, for every geometry separated by `ϱ ≥ ϱc`, contour choice and field
with plaquettes within `ε ℓ(p)^{-2}` of `1` (read through `φ`), `ε ≤ ε₂`, the coarse operator `K`
of the kernel of `Φ` at the represented field `ρ ∘ φ ∘ U` is invertible and, for `0 ≤ t ≤ t₀`,
both the symmetric weighted row sums of `K⁻¹` and its `w_t` weighted row norm are at most `c`. The
carrier's proof, with `IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq`. -/
theorem IsUniformAveragingFrame.exists_isUnit_weightedRowNorm_ringInverse_cornerGreenSq_le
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
    ∃ c t₀ ϱc ε₂ : ℝ, 0 ≤ c ∧ 0 < t₀ ∧ 0 < ε₂ ∧
    ∀ (N k : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω → M' ≤ L * N → ϱc ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      let Q := cellKernelMatrix L k Ω (fun c x ↦ Φ N k F U (layer k Ω c) x)
      IsUnit (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ t₀ → ∀ x : CornerIndex L k Ω univ κ,
        ∑ y : CornerIndex L k Ω univ κ,
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1) *
          ‖Ring.inverse (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a) x y‖ ≤ c) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
        (weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
          (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
            Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
            Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
          (Ring.inverse (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a)) : ℝ) ≤ c) := by
  obtain ⟨B₀, β, ϱ₀, ε₂, hB, hβ, hε₂, H⟩ :=
    hΦ.exists_isUnit_and_norm_inv_cornerGreenSq hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨ϱS, hϱS⟩ : ∃ ϱS : ℝ,
      ϱS = 2 + 4 * ((Fintype.card ι : ℝ) * Real.log L) / (β / 2) + 0 := ⟨_, rfl⟩
  have hc : 0 ≤ B₀ * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (β / 2)) :=
    mul_nonneg hB (mul_nonneg (Nat.cast_nonneg _) (layerSumConst_nonneg _ _ _))
  refine ⟨B₀ * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (β / 2)), β / 2,
    max ϱ₀ ϱS, ε₂, hc, half_pos hβ, hε₂,
    fun N k _ Ω ϱ hgeom hM' hϱ hsep F hF U ε hε hεε hU ↦ ?_⟩
  intro Q
  have hL0 : 0 < L := NeZero.pos L
  have hL1 : 1 ≤ L := by omega
  obtain ⟨o, ho, ho'⟩ : ∃ o : List ι, o.Nodup ∧ ∀ μ, μ ∈ o :=
    ⟨(univ : Finset ι).toList, Finset.nodup_toList _, fun μ ↦ Finset.mem_toList.2 (mem_univ μ)⟩
  have hsep0 : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y :=
    fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans hϱ) (by positivity)) (hsep j hj hjk x hx y hy)
  have hH := H N k k Ω hgeom le_rfl hM' hsep0 o ho ho' F hF U ε hε hεε hU univ
    (fun x _ ↦ mem_univ x)
  have hϱSS : ϱS ≤ ϱ := (le_max_right _ _).trans hϱ
  have hϱS1 : 1 < ϱS := by
    have hY : 0 ≤ 4 * ((Fintype.card ι : ℝ) * Real.log L) / (β / 2) := by
      have : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
      positivity
    rw [hϱS]
    linarith only [hY]
  have hs : ∀ x : CornerIndex L k Ω univ κ,
      1 ≤ Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) := fun x ↦
    Real.one_le_sqrt.2 (one_le_pow₀ (one_le_layerScale hL1 _))
  have hsym : ∀ t : ℝ, 0 ≤ t → t ≤ β / 2 → ∀ x : CornerIndex L k Ω univ κ,
      ∑ y : CornerIndex L k Ω univ κ,
        Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
        Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) *
        Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1) *
        ‖Ring.inverse (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a) x y‖ ≤
      B₀ * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (β / 2)) := by
    intro t ht htt x
    have hsum := sum_cornerIndex_exp_le (κ := κ) hgeom hϱS1
      (fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱSS
        (by positivity)) (hsep j hj hjk x hx y hy)) (half_pos hβ)
      (two_mul_mul_le_div_two_mul_sub_one (half_pos hβ) le_rfl hϱS) univ x.1.1
    refine le_trans (Finset.sum_le_sum fun y _ ↦ ?_)
      (le_trans (le_of_eq (Finset.mul_sum _ _ _).symm) (mul_le_mul_of_nonneg_left hsum hB))
    · have h2 := hH.2 x y
      rw [Matrix.nonsing_inv_eq_ringInverse] at h2
      have hρ := layerDist_nonneg (Nat.cast_nonneg L) (G := addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (k := k) (Ω := Ω) x.1.1 y.1.1
      have hexp : Real.exp (-(β * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1) ≤
          Real.exp (-(β / 2 * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_right htt hρ
        linarith
      calc Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
            Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) *
            Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1) *
            ‖Ring.inverse (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a) x y‖
          = ‖Ring.inverse (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a) x y‖ *
              (Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
                Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4))) *
              Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1) := by
            ring
        _ ≤ B₀ * Real.exp (-(β * layerDist (addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)) *
              Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ ≤ B₀ * Real.exp (-(β / 2 * layerDist (addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hexp hB
  refine ⟨hH.1, hsym, fun t ht htt ↦ ?_⟩
  have hrow : weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
      (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
        Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
        Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
      (Ring.inverse (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a)) ≤
      (B₀ * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (β / 2))).toNNReal := by
    refine weightedRowNorm_le_iff.2 fun x ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal _ hc]
    refine le_trans (Finset.sum_le_sum fun y _ ↦ ?_) (hsym t ht htt x)
    rw [NNReal.coe_mul, coe_nnnorm, Real.coe_toNNReal _ (mul_nonneg (div_nonneg
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.exp_pos _).le)]
    have hsx := hs x
    have hsy : 0 ≤ Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) := Real.sqrt_nonneg _
    have hdiv : Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
        Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) ≤
        Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hsx) hsy) (by linarith : (0 : ℝ) ≤
        Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) + 1)]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (t *
      layerDist (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k))))
        (L : ℝ) k Ω x.1.1 y.1.1)).le) (norm_nonneg (Ring.inverse
          (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a) x y))
    linarith
  have := NNReal.coe_le_coe.2 hrow
  rwa [Real.coe_toNNReal _ hc] at this

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **The cutoff sum against the local inverses, for every uniformly averaging frame family** (T.
Bałaban, CMP 99 (1985), 389, (3.95)–(3.96); the abstract form of
`Multiscale.exists_weightedRowNorm_sum_map_norm_mul_coverCutoff_chartInverse_le`): if `Φ` is
uniformly averaging at `(Ng, a, γ, ε₁, ϱ₁, C₀)` with `γ, ε₁ > 0`, `C₀ ≥ 0`, and
`‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then there are `B₀ ≥ 0`, a rate `b > 0`, a separation `ϱc` and `ε₂ > 0`
such that, under the hypotheses of the carrier statement and `Ng ≤ L N`, for every family `X β`
whose rows are bounded by `η` against the decay weights on the supports of the cutoffs, the `w_t`
weighted row norm of `∑_β |X β h_β C_β h_β|` (`C_β` the inverse of the local coarse operator of
the patch `Ωl β`, read along the chart `π β`, for the kernel of `Φ`) is at most
`3 · 2^d B₀ η |κ| layerSumConst`. The carrier's proof, with
`IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le`. -/
theorem IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_mul_cutoff_chartInverse_le
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Ng : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L Ng φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ B₀ b ϱc ε₂ : ℝ, 0 ≤ B₀ ∧ 0 < b ∧ 0 < ε₂ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → Ng ≤ L * N → 5 ≤ M → M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱc ≤ ϱ → ϱc ≤ 2 * A → ϱc ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β)
      (fun c x ↦ Φ N k F U (layer k (Ωl β) c) x)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l))) (Ql β) a
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    ∀ τ : ℝ, 0 < τ → τ ≤ b →
      2 * Fintype.card ι * Real.log L ≤ τ / 2 / 2 * (ϱ - 1) →
    ∀ (η : ℝ) (X : D → Matrix (CornerIndex L k Ω univ κ) (CornerIndex L k Ω univ κ) ℂ), 0 ≤ η →
      (∀ β (x : CornerIndex L k Ω univ κ), ∑ z : CornerIndex L k Ω univ κ,
        (if h β z ≠ 0 then Real.exp (τ * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 z.1.1) /
          (Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
            Real.sqrt (layerScale L k Ω z.1.1 ^ (Fintype.card ι + 4))) else 0) *
        ‖X β x z‖ ≤ η) →
    ∀ t : ℝ, 0 ≤ t → t ≤ τ / 2 →
    (weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
        (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
      (∑ β, (X β * cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)).map
        (‖·‖)) : ℝ) ≤
      ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) *
        (B₀ * η * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (τ / 2))) := by
  obtain ⟨B₀, b, ϱB, εB, hB, hb, hεB, HB⟩ :=
    hΦ.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le hγ hε₁ hC₀ hCρ hρ hL ha
  have hL1 : 1 ≤ L := by omega
  have hLR1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  refine ⟨B₀, b, ϱB, εB, hB, hb, hεB,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hNg hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hmarg F hF
      U ε hε hεε hU D hD Ωl hΩl π hπ ↦ ?_⟩
  subst hD
  intro Ql K' h τ hτ0 hτb hcond η X hη hX t ht htt
  have hL0 : 0 < L := NeZero.pos L
  have hM : 0 < M := by omega
  have hgeom := hΩ.isMultiscaleGeometry
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hϱ0 : (0 : ℝ) ≤ ϱ := le_trans (by positivity) hϱ13.le
  have hϱ8 : (8 * Fintype.card ι * M : ℝ) ≤ ϱ * L := by
    have h1 : (0 : ℝ) ≤ Fintype.card ι * M := by positivity
    have h2 : (Fintype.card ι * M : ℝ) ≤ Fintype.card ι * M * L := le_mul_of_one_le_right h1 hLR1
    have h4 : ϱ ≤ ϱ * L := le_mul_of_one_le_right hϱ0 hLR1
    linarith only [h1, h2, h4, hϱ13]
  have hϱ1 : 1 < ϱ := by
    have hιR : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have h13 : (1 : ℝ) ≤ 13 * Fintype.card ι * M * L := by
      have h1 : (1 : ℝ) ≤ 13 * Fintype.card ι :=
        one_le_mul_of_one_le_of_one_le (by norm_num) hιR
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hMR) hLR1
    exact lt_of_le_of_lt h13 hϱ13
  have hDm : ∀ β : ↥((range (k + 1) ×ˢ univ).filter
      (fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1)),
      β.1.1 ≤ k ∧ β.1.2 ∈ coverCentres L N k M Ω β.1.1 := fun β ↦ by
    have hβ := β.2
    simp only [mem_filter, mem_product, mem_range, mem_univ, and_true] at hβ
    exact ⟨Nat.lt_succ_iff.1 hβ.1, hβ.2⟩
  have hΩl' : ∀ β, Ωl β = fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n) :=
    fun β ↦ funext (hΩl β)
  have hπ' : ∀ β y x, π β y = some x ↔ x.1 = y.1 := fun β y x ↦ by
    rw [hπ β]
    exact ofInjOn_val_trans_symm_eq_some_iff
  have hbox : ∀ β (z : ι → ZMod (towerSize L N k)), z ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) →
      layer k (Ωl β) z = layer k Ω z ∧ z ∈ Ωl β 0 := fun β z hz ↦ by
    have hr₀ : 5 * (M * L ^ β.1.1) ≤ patchRadius L M A β.1.1 0 := by
      simp only [patchRadius, Nat.zero_le, ↓reduceIte]
      omega
    have hm0 := hmarg _ (hDm β).1
    refine ⟨?_, ?_⟩
    · rw [hΩl' β]
      exact hΩ.layer_inter_patchBox_eq_of_mem_coverCentres hM hϱ8 (hDm β).2 hm0
        (torusBox_sub_subset (by omega) (by omega) _ hz)
    · rw [hΩl β 0, h0]
      exact mem_inter.2 ⟨mem_univ _, torusBox_sub_subset (by omega) (by omega) _ hz⟩
  have hcut : ∀ (β : ↥((range (k + 1) ×ˢ univ).filter
        (fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1)))
      (z : ι → ZMod (towerSize L N k)),
      coverCutoff L N k M Ω β.1.1 β.1.2 z ≠ 0 → z ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) :=
    fun β z hz ↦ by
      have hr₀ : 5 * (M * L ^ β.1.1) ≤ patchRadius L M A β.1.1 0 := by
        simp only [patchRadius, Nat.zero_le, ↓reduceIte]
        omega
      have hm0 := hmarg _ (hDm β).1
      have hm : 0 < M * L ^ β.1.1 := Nat.mul_pos hM (pow_pos hL0 _)
      have hb : coverBump (M * L ^ β.1.1) β.1.2 z ≠ 0 := fun hb ↦ hz (by
        rw [coverCutoff, hb, zero_div])
      exact torusBox_sub_subset (by omega) (by omega) _ (mem_torusBox_of_coverBump_ne_zero hm hb)
  -- the scales and the distance on the corners
  have hs : ∀ x : CornerIndex L k Ω univ κ,
      0 < Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) := fun x ↦
    Real.sqrt_pos.2 (pow_pos (layerScale_pos hL0 _) _)
  have hreach : ∀ u v : ι → ZMod (towerSize L N k), (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).Reachable u v := fun u v ↦
    (torus_connected (ι := ι) (n := towerSize L N k)).preconnected u v
  -- Theorem 3.2 for the localized sequences, read in the global scales on the cube
  have HC : ∀ β (z y : CornerIndex L k Ω univ κ), h β z ≠ 0 → h β y ≠ 0 →
      ‖chartInverse (π β) (K' β) z y‖ ≤
        B₀ / (Real.sqrt (layerScale L k Ω z.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4))) *
        Real.exp (-(b * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω z.1.1 y.1.1)) := by
    intro β z y hz hy
    have hloc := (HB N k M M₀ A ϱ Ω hΩ h0 hNg hϱ hA hM'
      hM₀N hM₀M hM₀A β.1.1 β.1.2 (mem_coverCentres.1 (hDm β).2).1 (hmarg _ (hDm β).1) F hF U
      ε hε hεε hU (Ωl β) (funext (hΩl β))).2
    have hz2 := hcut β _ hz
    have hy2 := hcut β _ hy
    have hlz : layerCorner L k (Ωl β) z.1.1 = z.1.1 := by
      rw [layerCorner, (hbox β _ hz2).1]
      exact z.2.1
    have hly : layerCorner L k (Ωl β) y.1.1 = y.1.1 := by
      rw [layerCorner, (hbox β _ hy2).1]
      exact y.2.1
    have hpz : π β ⟨z.1, hlz, (hbox β _ hz2).2⟩ = some z := (hπ' β _ z).2 rfl
    have hpy : π β ⟨y.1, hly, (hbox β _ hy2).2⟩ = some y := (hπ' β _ y).2 rfl
    rw [chartInverse_apply_of_eq_some (π β) (K' β) hpz hpy]
    have h1 : ‖Ring.inverse (K' β) ⟨z.1, hlz, (hbox β _ hz2).2⟩ ⟨y.1, hly, (hbox β _ hy2).2⟩‖ *
        (Real.sqrt (layerScale L k (Ωl β) z.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k (Ωl β) y.1.1 ^ (Fintype.card ι + 4))) ≤
        B₀ * Real.exp (-(b * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) z.1.1 y.1.1)) := by
      have h2 := hloc ⟨z.1, hlz, (hbox β _ hz2).2⟩ ⟨y.1, hly, (hbox β _ hy2).2⟩
      rw [Matrix.nonsing_inv_eq_ringInverse] at h2
      exact h2
    have hsz : layerScale L k (Ωl β) z.1.1 = layerScale L k Ω z.1.1 := by
      simp only [layerScale, (hbox β _ hz2).1]
    have hsy : layerScale L k (Ωl β) y.1.1 = layerScale L k Ω y.1.1 := by
      simp only [layerScale, (hbox β _ hy2).1]
    rw [hsz, hsy] at h1
    have hρ : layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω z.1.1 y.1.1 ≤
        layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) z.1.1 y.1.1 :=
      layerDist_le_layerDist_of_subset hLR1
        (fun n ↦ by rw [hΩl β n]; exact inter_subset_left) (hreach _ _)
    have hexp : Real.exp (-(b * layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) z.1.1 y.1.1)) ≤
        Real.exp (-(b * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω z.1.1 y.1.1)) :=
      Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_left hρ hb.le; linarith)
    have hzy := mul_pos (hs z) (hs y)
    rw [div_mul_eq_mul_div, le_div_iff₀ hzy]
    exact h1.trans (mul_le_mul_of_nonneg_left hexp hB)
  -- the overlap of the cover and the cutoffs
  have hcount : ∀ z : CornerIndex L k Ω univ κ, #(univ.filter fun β ↦ h β z ≠ 0) ≤
      3 * 2 ^ Fintype.card ι := fun z ↦ by
    obtain ⟨s, hs, hzero⟩ := hΩ.exists_card_le_coverCutoff_eq_zero hM5 hMN hϱ13 hML h0 z.1.1
    refine (card_le_card fun β hβ ↦ ?_).trans hs
    by_contra hβs
    exact (mem_filter.1 hβ).2 (hzero β hβs z.1.1 (Or.inl rfl))
  have hf : ∀ β z, |h β z| ≤ 1 := fun β z ↦
    (hΩ.sum_coverCutoff_sq_coe hM hMN hN h0 z.1.1).2 β
  -- the sums over the corners
  have hS : ∀ x : CornerIndex L k Ω univ κ, ∑ y : CornerIndex L k Ω univ κ,
      Real.exp (-((τ - t) * layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)) ≤
      (Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (τ / 2) := fun x ↦ by
    refine le_trans (Finset.sum_le_sum fun y _ ↦ Real.exp_le_exp.2 ?_)
      (sum_cornerIndex_exp_le hgeom hϱ1 (fun j hj hjk x hx y hy ↦
        hΩ.separated_of_one_le j hj hjk x hx y hy) (half_pos hτ0) hcond univ x.1.1)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [htt])
      (layerDist_nonneg (Nat.cast_nonneg L) _ _))
  have key := weightedRowNorm_sum_map_norm_mul_cutoffDiagonal_mul_mul_le
    (ρ := fun x y : CornerIndex L k Ω univ κ ↦ layerDist (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)
    (fun x y ↦ layerDist_nonneg (Nat.cast_nonneg L) _ _)
    (fun x y z ↦ layerDist_triangle torus_connected (Nat.cast_nonneg L) _ _ _)
    (s := fun x : CornerIndex L k Ω univ κ ↦
      Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4))) hs ht
    (by linarith only [htt, hτ0])
    (fun x y ↦ (Real.coe_toNNReal _ (mul_nonneg (div_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)) (Real.exp_pos _).le)).le)
    X (fun β ↦ chartInverse (π β) (K' β)) h hη hB
    (mul_nonneg (Nat.cast_nonneg _) (layerSumConst_nonneg (Fintype.card ι) L (τ / 2))) hτb hX HC
    hf hcount hS
  exact key

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **The sums `∑_□ X_□ h_□ C_□ h_□` of (3.95) from row bounds of the pieces, for every uniformly
averaging frame family** (T. Bałaban, CMP 99 (1985), 389, (3.95)–(3.97), p. 411–412; the abstract
form of `Multiscale.exists_weightedRowNorm_sum_mul_coverCutoff_chartInverse_le`, weaker than the
print as that statement: the plaquette class in the place of (3.35)): if `Φ` is uniformly
averaging at `(Ng, a, γ, ε₁, ϱ₁, C₀)` with `γ, ε₁ > 0`, `C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`,
then for `L ≥ 2`, `a > 0` there are `B₀ ≥ 0`, a rate `b > 0`, a separation `ϱc` and `ε₂ > 0` such
that, under the hypotheses of the carrier statement and `Ng ≤ L N`, for every family `X β` whose
rows are bounded by `η` against the decay weights on the supports of the cutoffs,
`‖∑_β X β h_β C_β h_β‖_{w_t} ≤ 3 · 2^d B₀ η |κ| S(τ / 2)` for `0 ≤ t ≤ τ / 2` (`C_β` the inverse
of the local coarse operator of the kernel of `Φ` on the patch `Ωl β` at the represented field
`ρ ∘ φ ∘ U`, read along the chart `π β`). The carrier's proof, from the majorant form
`IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_mul_cutoff_chartInverse_le` with
`Matrix.weightedRowNorm_sum_le_sum_map_norm`. -/
theorem IsUniformAveragingFrame.exists_weightedRowNorm_sum_mul_cutoff_chartInverse_le
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Ng : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L Ng φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ B₀ b ϱc ε₂ : ℝ, 0 ≤ B₀ ∧ 0 < b ∧ 0 < ε₂ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → Ng ≤ L * N → 5 ≤ M → M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱc ≤ ϱ → ϱc ≤ 2 * A → ϱc ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β)
      (fun c x ↦ Φ N k F U (layer k (Ωl β) c) x)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l))) (Ql β) a
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    ∀ τ : ℝ, 0 < τ → τ ≤ b →
      2 * Fintype.card ι * Real.log L ≤ τ / 2 / 2 * (ϱ - 1) →
    ∀ (η : ℝ) (X : D → Matrix (CornerIndex L k Ω univ κ) (CornerIndex L k Ω univ κ) ℂ), 0 ≤ η →
      (∀ β (x : CornerIndex L k Ω univ κ), ∑ z : CornerIndex L k Ω univ κ,
        (if h β z ≠ 0 then Real.exp (τ * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 z.1.1) /
          (Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
            Real.sqrt (layerScale L k Ω z.1.1 ^ (Fintype.card ι + 4))) else 0) *
        ‖X β x z‖ ≤ η) →
    ∀ t : ℝ, 0 ≤ t → t ≤ τ / 2 →
    (weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
        (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
      (∑ β, X β * cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)) : ℝ) ≤
      ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) *
        (B₀ * η * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (τ / 2))) := by
  obtain ⟨B₀, b, ϱc, ε₂, hB, hb, hε₂, H⟩ :=
    hΦ.exists_weightedRowNorm_sum_norm_mul_cutoff_chartInverse_le hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨B₀, b, ϱc, ε₂, hB, hb, hε₂,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hNg hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hmarg F hF
      U ε hε hεε hU D hD Ωl hΩl π hπ ↦ ?_⟩
  intro Ql K' h τ hτ0 hτb hcond η X hη hX t ht htt
  exact (NNReal.coe_le_coe.2 (weightedRowNorm_sum_le_sum_map_norm _)).trans
    (H N k M M₀ A ϱ Ω hΩ h0 hNg hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hmarg F hF U ε hε
      hεε hU D hD Ωl hΩl π hπ τ hτ0 hτb hcond η X hη hX t ht htt)

open Matrix in
/-- **The defect of a cutoff reads two geometries alike where their layers agree, for a frame kernel
read at the layer** (the generic form of
`Multiscale.lie_cutoffDiagonal_multiscaleOperator_eq_of_layer_eq`): for every frame `Φ` and every
unitary field `U`, if the layers of `Ω` and `Ω'` agree where `χ ≠ 0`, then
`⁅χ, Δ'_a(Ω)⁆ = ⁅χ, Δ'_a(Ω')⁆` for the kernels `fun b z ↦ Φ (layer k Ω b) z` (the rows on the
support agree, `Multiscale.multiscaleOperator_frame_apply_eq_of_layer_eq`; the columns by
Hermiticity; `Matrix.lie_cutoffDiagonal_eq_of_apply_eq`). -/
theorem Multiscale.lie_cutoffDiagonal_multiscaleOperator_frame_eq_of_layer_eq
    {N K k : ℕ} [NeZero L] [NeZero N] {Ω Ω' : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hgeom : IsMultiscaleGeometry L k Ω) (hgeom' : IsMultiscaleGeometry L k Ω')
    (Φ : ℕ → (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (a : ℝ)
    {χ : (ι → ZMod (towerSize L N K)) → ℝ} (hlay : ∀ x, χ x ≠ 0 → layer k Ω x = layer k Ω' x) :
    ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ χ x.1),
        multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a⁆ =
      ⁅cutoffDiagonal (fun x : (ι → ZMod (towerSize L N K)) × κ ↦ χ x.1),
        multiscaleOperator L k Ω' U
          (cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z)) a⁆ := by
  have hrow : ∀ x y : (ι → ZMod (towerSize L N K)) × κ, χ x.1 ≠ 0 →
      multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a
        x y = multiscaleOperator L k Ω' U
          (cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z)) a x y :=
    fun x y hx ↦ Multiscale.multiscaleOperator_frame_apply_eq_of_layer_eq hgeom hgeom' Φ U a
      (hlay x.1 hx) y
  refine lie_cutoffDiagonal_eq_of_apply_eq hrow fun x y hy ↦ ?_
  have hH : (multiscaleOperator L k Ω U
      (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a).IsHermitian :=
    isHermitian_multiscaleOperator
  have hH' : (multiscaleOperator L k Ω' U
      (cellKernelMatrix L k Ω' (fun b z ↦ Φ (layer k Ω' b) z)) a).IsHermitian :=
    isHermitian_multiscaleOperator
  exact (hH.apply x y).symm.trans ((congrArg star (hrow y x hy)).trans (hH'.apply x y))

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **The defect of a local propagator in the weights of a larger geometry, for a frame kernel read
at the layer** (the generic form of
`Multiscale.weightedRowNorm_exp_lie_chartInverse_le_of_layer_eq`):
for every frame `Φ` and every unitary field `U`, if `Ω'_m ⊆ Ω_m` and the layers of `Ω'` and `Ω`
agree on the support of `χ` and its bond neighbours, a bound of `⁅χ, Δ'_a(Ω')⁆ G_{Ω'} χ` in the
weight `(ℓ'(x) / ℓ'(y))² e^{t ρ'(x, y)}` bounds `⁅χ, Δ⁆ (chartInverse σ Δ_{Ω'}) χ` on the sites of
the torus in the weight `(ℓ(x) / ℓ(y))² e^{t ρ(x, y)}` of `Ω`, for the kernels
`fun b z ↦ Φ (layer k Ω b) z`. The carrier's proof, with
`Multiscale.lie_cutoffDiagonal_multiscaleOperator_frame_eq_of_layer_eq`. -/
theorem Multiscale.weightedRowNorm_exp_lie_chartInverse_frame_le_of_layer_eq {N K k : ℕ}
    [NeZero L] [NeZero N] {Ω Ωc : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hgeom : IsMultiscaleGeometry L k Ω) (hgeom' : IsMultiscaleGeometry L k Ωc)
    (hsub : ∀ m, Ωc m ⊆ Ω m)
    (Φ : ℕ → (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (a : ℝ) {t B : ℝ} (ht : 0 ≤ t)
    {χ : (ι → ZMod (towerSize L N K)) → ℝ}
    (hlay : ∀ x, χ x ≠ 0 → layer k Ωc x = layer k Ω x ∧ ∀ μ,
      layer k Ωc (x + Pi.single μ 1) = layer k Ω (x + Pi.single μ 1) ∧
      layer k Ωc (x - Pi.single μ 1) = layer k Ω (x - Pi.single μ 1))
    (σ : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ Ωc 0} ≃.
      {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))})
    (hσ : σ = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
      (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm)
    (h : (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N K)) × κ ↦
        (⟨(layerScale L k Ωc r.1 / layerScale L k Ωc y.1) ^ 2 * Real.exp (t * layerDist
          (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))))
          (L : ℝ) k Ωc r.1 y.1), mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0))
        (⁅cutoffDiagonal (fun z : (ι → ZMod (towerSize L N K)) × κ ↦ χ z.1),
            multiscaleOperator L k Ωc U (cellKernelMatrix L k Ωc
              (fun b z ↦ Φ (layer k Ωc b) z)) a⁆ *
          chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ Ωc 0} → _) univ Subtype.val_injective.injOn)
            ((multiscaleOperator L k Ωc U (cellKernelMatrix L k Ωc
              (fun b z ↦ Φ (layer k Ωc b) z)) a).submatrix Subtype.val Subtype.val) *
          cutoffDiagonal (fun z : (ι → ZMod (towerSize L N K)) × κ ↦ χ z.1)) : ℝ) ≤ B) :
    (weightedRowNorm (fun u v : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ↦
        (⟨(layerScale L k Ω u.1.1 / layerScale L k Ω v.1.1) ^ 2 * Real.exp (t * layerDist
          (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))))
          (L : ℝ) k Ω u.1.1 v.1.1), mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0))
        (⁅cutoffDiagonal (fun x : {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ↦ χ x.1.1),
            multiscaleOperatorOn univ L k Ω U
              (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a⁆ *
          chartInverse σ (multiscaleOperatorOn (Ωc 0) L k Ωc U
            (cellKernelMatrix L k Ωc (fun b z ↦ Φ (layer k Ωc b) z)) a) *
          cutoffDiagonal (fun x : {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ↦ χ x.1.1)) : ℝ) ≤ B := by
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hρ : ∀ x y : ι → ZMod (towerSize L N K), layerDist (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x y ≤
      layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ωc x y := fun x y ↦
    layerDist_le_layerDist_of_subset (k := k) hLR hsub (torus_connected.preconnected x y)
  have hDg := weightedRowNorm_lie_cutoffDiagonal_mul_mul_exp_le_of_layer_eq hgeom hgeom' U
    (fun b z ↦ Φ (layer k Ωc b) z) a hlay hρ ht (chartInverse (ofInjOn
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ Ωc 0} → _) univ
      Subtype.val_injective.injOn) (multiscaleOperatorOn (Ωc 0) L k Ωc U
        (cellKernelMatrix L k Ωc (fun b z ↦ Φ (layer k Ωc b) z)) a))
  have hcomm := Multiscale.lie_cutoffDiagonal_multiscaleOperator_frame_eq_of_layer_eq (κ := κ)
    hgeom hgeom' Φ U a (χ := χ) fun x hx ↦ (hlay x hx).1.symm
  have hiff : ∀ (x : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ Ωc 0})
      (y : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}),
      ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ Ωc 0} → _) univ
        Subtype.val_injective.injOn x = some y.1 ↔ σ x = some y := fun x y ↦ by
    rw [hσ, ofInjOn_val_trans_symm_eq_some_iff, ofInjOn_eq_some_iff]
    exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨mem_univ _, h.symm⟩⟩
  have hGt := submatrix_chartInverse_eq_of_eq_some_iff _ σ Subtype.val hiff
    (multiscaleOperatorOn (Ωc 0) L k Ωc U
      (cellKernelMatrix L k Ωc (fun b z ↦ Φ (layer k Ωc b) z)) a)
  obtain ⟨e, he⟩ : ∃ e : {x : (ι → ZMod (towerSize L N K)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ≃ (ι → ZMod (towerSize L N K)) × κ,
      ⇑e = Subtype.val := ⟨Equiv.subtypeUnivEquiv fun x ↦ mem_univ x.1, rfl⟩
  have hT := submatrix_lie_cutoffDiagonal_mul_mul e
    (fun z : (ι → ZMod (towerSize L N K)) × κ ↦ χ z.1)
    (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a)
    (chartInverse (ofInjOn
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ Ωc 0} → _) univ
      Subtype.val_injective.injOn) (multiscaleOperatorOn (Ωc 0) L k Ωc U
        (cellKernelMatrix L k Ωc (fun b z ↦ Φ (layer k Ωc b) z)) a))
  rw [he, hGt] at hT
  refine le_trans (le_of_eq (congrArg (fun Z ↦ (weightedRowNorm (fun u v :
      {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ↦
      (⟨(layerScale L k Ω u.1.1 / layerScale L k Ω v.1.1) ^ 2 * Real.exp (t * layerDist
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))))
        (L : ℝ) k Ω u.1.1 v.1.1), mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0))
      Z : ℝ)) hT).symm) ?_
  refine le_trans (NNReal.coe_le_coe.2 (weightedRowNorm_submatrix_le (w := fun r y :
      (ι → ZMod (towerSize L N K)) × κ ↦
      (⟨(layerScale L k Ω r.1 / layerScale L k Ω y.1) ^ 2 * Real.exp (t * layerDist
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))))
        (L : ℝ) k Ω r.1 y.1), mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0)) _
      Subtype.val Subtype.val_injective)) ?_
  rw [hcomm]
  exact (NNReal.coe_le_coe.2 hDg).trans h

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **The three pieces of the change of domain at a cube of the print, for every uniformly averaging
frame family** (T. Bałaban, CMP 99 (1985), 389, (3.42) and (3.89) read for the step of p. 412; the
abstract form of `Multiscale.exists_weightedRowNorm_exp_coverBump_pieces_le`, weaker than Theorem
3.9 as that statement: the plaquette class in the place of (3.35), `0 < k`, `ν₁ L^k ≤ L^k N`): if
`Φ` is uniformly averaging at `(Ng, a, γ, ε₁, ϱ₁, C₀)` with `γ, ε₁ > 0`, `C₀ ≥ 0`, and
`‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then for `L ≥ 2`, `a > 0` there are `B₁, B₂ ≥ 0`, `C₁ > 0`, `C₂ ≥ 0`,
`t₀ > 0`, a separation `ϱc`, `ε₂ > 0` and `ν₁` such that, under the hypotheses of the carrier
statement and `Ng ≤ L N`, for the global and local operators `Δ`, `Δ_□` of the kernel of `Φ` at
the represented field `ρ ∘ φ ∘ U` the bounds of the carrier statement hold. The carrier's proof:
the family's averaging error `C₀ ε` in the place of `gaugeAverageConst d L² ε`, and the local gauge
`exists_local_gauge_of_norm_plaquette_le` of the represented field at the plaquette size `Cρ ε`
(its plaquettes are `ρ (φ (U(∂p)))`, `map_pathHolonomy`). -/
theorem IsUniformAveragingFrame.exists_weightedRowNorm_exp_coverBump_pieces_le
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Ng : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L Ng φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ B₁ B₂ C₁ C₂ t₀ ϱc ε₂ : ℝ, ∃ ν₁ : ℕ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 < C₁ ∧ 0 ≤ C₂ ∧ 0 < t₀ ∧
      0 < ε₂ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → Ng ≤ L * N → 0 < k → 3 ≤ M →
      13 * Fintype.card ι * M * L < ϱ → ϱc ≤ ϱ → ϱc ≤ 2 * A → ϱc ≤ M → M₀ ∣ N → M₀ * L ∣ M →
      M₀ ∣ A → ν₁ * L ^ k ≤ towerSize L N k →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (j : ℕ), j ≤ k → 2 * patchRadius L M A j 0 ≤ towerSize L N k →
      ∀ c ∈ coverCentres L N k M Ω j,
      ∀ (Ωc : ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ n, Ωc n = Ω n ∩
        torusBox (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A j n)) →
      ∀ (σ : {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωc 0} ≃.
        {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}),
      σ = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm →
    let Δ := multiscaleOperatorOn univ L k Ω (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z)) a
    let Δl := multiscaleOperatorOn (Ωc 0) L k Ωc (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ωc (fun b z ↦ Φ N k F U (layer k Ωc b) z)) a
    let χ := fun x : {x : (ι → ZMod (towerSize L N k)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦ coverBump (6 * (M * L ^ j)) c x.1.1
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
    (weightedRowNorm (fun u v : {x : (ι → ZMod (towerSize L N k)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦
        (⟨(layerScale L k Ω v.1.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω u.1.1 v.1.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (Ring.inverse Δ) : ℝ) ≤ B₁ * Real.sqrt (Fintype.card κ) ∧
    (weightedRowNorm (fun u v : {x : (ι → ZMod (towerSize L N k)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦
        (⟨(layerScale L k Ω v.1.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω u.1.1 v.1.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (chartInverse σ Δl) : ℝ) ≤ B₁ * Real.sqrt (Fintype.card κ) ∧
    (weightedRowNorm (fun u v : {x : (ι → ZMod (towerSize L N k)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦
        (⟨(layerScale L k Ω u.1.1 / layerScale L k Ω v.1.1) ^ 2 * Real.exp (t * layerDist
          (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k))))
          (L : ℝ) k Ω u.1.1 v.1.1), mul_nonneg (sq_nonneg _) (Real.exp_pos _).le⟩ : ℝ≥0))
        (⁅cutoffDiagonal χ, Δ⁆ * chartInverse σ Δl * cutoffDiagonal χ) : ℝ) ≤
      (Fintype.card ι * (1 + (L : ℝ) ^ 2) * (C₁ * L / M) +
        Fintype.card ι * C₂ * (L : ℝ) ^ 2 / (M : ℝ) ^ 2 +
        a * (Fintype.card ι * (C₁ * L / M))) * (B₂ * Real.sqrt (Fintype.card κ)) := by
  have hL1 : 1 ≤ L := by omega
  obtain ⟨εg, hεg, Cg, hCg, ϱg, νg, Hg⟩ := exists_local_gauge_of_norm_plaquette_le ι
    (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) hL1 (3 * comparisonRadius (Fintype.card ι) L)
  obtain ⟨B₁, t₁, ϱa, α₁, hB₁, ht₁, hα₁, h₁⟩ :=
    exists_weightedRowNorm_exp_chartInverse_multiscaleOperator_le (ι := ι) (κ := κ) hL ha hγ
  obtain ⟨B₂, t₂, ϱb, α₂, hB₂, ht₂, -, hα₂, h₂⟩ :=
    exists_weightedRowNorm_exp_lie_cutoffDiagonal_chartInverse_le (ι := ι) (κ := κ) hL ha hγ
  obtain ⟨C₁, C₂, hC₁, hC₂, hcut⟩ := exists_coverBump_cutoff_bounds (ι := ι)
  refine ⟨B₁, B₂, C₁, C₂, min t₁ t₂, max (max ϱa ϱb) (max ϱ₁ ϱg),
    min ε₁ (min (εg / (Cρ + 1)) (min α₁ α₂ / (Cg * Cρ + C₀ + 1))),
    νg, hB₁, hB₂, hC₁, hC₂, lt_min ht₁ ht₂,
    lt_min hε₁ (lt_min (div_pos hεg (by positivity)) (div_pos (lt_min hα₁ hα₂) (by positivity))),
    fun N k M M₀ A _ ϱ Ω hΩ h0 hNg hk hM3 hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hν F hF U ε hε hεε hU
      j hjk hmarg c hc Ωc hΩc σ hσ ↦ ?_⟩
  intro Δ Δl χ t ht htt
  have hL0 : 0 < L := by omega
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hM : 0 < M := by omega
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hgeom := hΩ.isMultiscaleGeometry
  have hΩc' : Ωc = fun n ↦ Ω n ∩ torusBox (c - fun _ ↦
      (patchRadius L M A j n : ZMod (towerSize L N k))) (2 * patchRadius L M A j n) :=
    funext hΩc
  have hgrid := (mem_coverCentres.1 hc).1
  have hDS : IsDomainSequence L N k M₀ (min ϱ (min (2 * A) M)) Ωc := by
    rw [hΩc']
    exact isDomainSequence_inter_patchBox hΩ hM₀N hM₀M hM₀A hgrid hmarg
  have hgeoml := hDS.isMultiscaleGeometry
  have hsub : ∀ n, Ωc n ⊆ Ω n := fun n ↦ by
    rw [hΩc n]
    exact inter_subset_left
  have hmin : max (max ϱa ϱb) (max ϱ₁ ϱg) ≤ min ϱ (min (2 * A) M) := le_min hϱ (le_min hA hM')
  have hϱ0 : (0 : ℝ) ≤ ϱ := le_trans (by positivity) hϱ13.le
  have hϱ8 : (8 * Fintype.card ι * M : ℝ) ≤ ϱ * L := by
    have h1 : (0 : ℝ) ≤ Fintype.card ι * M := by positivity
    have h2 : (Fintype.card ι * M : ℝ) ≤ Fintype.card ι * M * L := le_mul_of_one_le_right h1 hLR
    have h4 : ϱ ≤ ϱ * L := le_mul_of_one_le_right hϱ0 hLR
    linarith only [h1, h2, h4, hϱ13]
  have hsepg : ∀ ϱ', ϱ' ≤ max (max ϱa ϱb) (max ϱ₁ ϱg) → ∀ j', 1 ≤ j' → j' < k →
      ∀ x ∉ Ω j', ∀ y ∈ Ω (j' + 1), ϱ' * (L : ℝ) ^ j' < (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y :=
    fun ϱ' h' j' hj hjk' x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right (h'.trans hϱ)
      (by positivity)) (hΩ.separated_of_one_le j' hj hjk' x hx y hy)
  have hsepl : ∀ ϱ', ϱ' ≤ max (max ϱa ϱb) (max ϱ₁ ϱg) → ∀ j', 1 ≤ j' → j' < k →
      ∀ x ∉ Ωc j', ∀ y ∈ Ωc (j' + 1), ϱ' * (L : ℝ) ^ j' < (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y :=
    fun ϱ' h' j' hj hjk' x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right (h'.trans hmin)
      (by positivity)) (hDS.separated_of_one_le j' hj hjk' x hx y hy)
  have hdir : ∀ ϱ', ϱ' ≤ max (max ϱa ϱb) (max ϱ₁ ϱg) → ∀ x ∉ Ωc 0, ∀ y ∈ Ωc 1,
      ϱ' < (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y := fun ϱ' h' x hx y hy ↦ by
    have h := hDS.separated 0 hk x hx y hy
    simp only [pow_zero, mul_one] at h
    exact lt_of_le_of_lt (h'.trans hmin) h
  have hUl : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
      ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
        ε / layerScale L k Ωc p.site ^ 2 := fun p ↦
    (hU p).trans (div_le_div_of_nonneg_left hε (pow_pos (layerScale_pos hL0 _) 2)
      (pow_le_pow_left₀ (layerScale_pos hL0 _).le (pow_le_pow_right₀ hLR
        (Nat.findGreatest_mono_left (fun n hn ↦ hsub n hn) k)) 2))
  obtain ⟨o, ho, ho'⟩ : ∃ o : List ι, o.Nodup ∧ ∀ μ, μ ∈ o :=
    ⟨(univ : Finset ι).toList, Finset.nodup_toList _, fun μ ↦ Finset.mem_toList.2 (mem_univ μ)⟩
  have hεc' : ε ≤ ε₁ := hεε.trans (min_le_left _ _)
  have hεg0 : ε ≤ εg / (Cρ + 1) := hεε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hCε : 0 ≤ Cρ * ε := mul_nonneg hCρ hε
  have hεg' : Cρ * ε ≤ εg := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < Cρ + 1)).1 hεg0
    linarith only [h1, hε]
  have hεα : ε ≤ min α₁ α₂ / (Cg * Cρ + C₀ + 1) :=
    hεε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hαδ : Cg * (Cρ * ε) + C₀ * ε ≤ min α₁ α₂ := by
    have hpos : (0 : ℝ) < Cg * Cρ + C₀ + 1 := by positivity
    have h1 := (le_div_iff₀ hpos).1 hεα
    linarith only [h1, hε]
  have hhol : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
      plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U p)) := fun p ↦ by
    rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
    exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
  have hUV : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ε / layerScale L k Ω p.site ^ 2 := fun p ↦ by
    rw [hhol p, mul_div_assoc]
    exact (hρ _).trans (mul_le_mul_of_nonneg_left (hU p) hCρ)
  have hUlV : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ε / layerScale L k Ωc p.site ^ 2 := fun p ↦ by
    rw [hhol p, mul_div_assoc]
    exact (hρ _).trans (mul_le_mul_of_nonneg_left (hUl p) hCρ)
  have hϱaX : ϱa ≤ max (max ϱa ϱb) (max ϱ₁ ϱg) := (le_max_left _ _).trans (le_max_left _ _)
  have hϱbX : ϱb ≤ max (max ϱa ϱb) (max ϱ₁ ϱg) := (le_max_right _ _).trans (le_max_left _ _)
  have hϱcX : ϱ₁ ≤ max (max ϱa ϱb) (max ϱ₁ ϱg) := (le_max_left _ _).trans (le_max_right _ _)
  have hϱgX : ϱg ≤ max (max ϱa ϱb) (max ϱ₁ ϱg) := (le_max_right _ _).trans (le_max_right _ _)
  have hQg := hΦ N k k Ω hgeom le_rfl hNg (hsepg ϱ₁ hϱcX) o ho ho' F hF U ε hε hεc' hU
  have hQl := hΦ N k k Ωc hgeoml le_rfl hNg (hsepl ϱ₁ hϱcX) o ho ho' F hF U ε hε hεc' hUl
  have hδ : 0 ≤ C₀ * ε := mul_nonneg hC₀ hε
  -- the global propagator
  have hG : (weightedRowNorm (fun u v : {x : (ι → ZMod (towerSize L N k)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦
        (⟨(layerScale L k Ω v.1.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω u.1.1 v.1.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
      (Ring.inverse (multiscaleOperatorOn univ L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z)) a)) : ℝ) ≤
      B₁ * Real.sqrt (Fintype.card κ) := by
    have hG0 : (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N k)) × κ ↦
        (⟨(layerScale L k Ω y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω r.1 y.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω
            (fun b z ↦ Φ N k F U (layer k Ω b) z)) a).submatrix Subtype.val Subtype.val)) : ℝ) ≤
        B₁ * Real.sqrt (Fintype.card κ) :=
      h₁ (towerSize L N k) k Ω hgeom (hsepg ϱa hϱaX) univ
        (fun x hx ↦ absurd (mem_univ x) hx) o ho ho' (fun l ↦ ρ (φ (U l))) _ _ hQg.1 hδ hQg.2
        (Cg * (Cρ * ε)) (mul_nonneg hCg hCε) (hαδ.trans (min_le_left _ _)) (fun x _ ↦ by
          obtain ⟨g, hg1, hg2⟩ := Hg (towerSize L N k) k Ω hgeom.nested (hsepg ϱg hϱgX) hν
            (fun l ↦ ρ (φ (U l))) (Cρ * ε) hCε hεg' hUV x
          exact ⟨g, fun l hl ↦ hg1 l hl, fun z hz ↦ hg2 z hz⟩) t ht
        (htt.trans (min_le_left _ _))
    generalize cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z) = Q at hG0 ⊢
    exact weightedRowNorm_exp_ringInverse_multiscaleOperatorOn_univ_le (fun l ↦ ρ (φ (U l))) Q a
      t _ hG0
  -- the local propagator, read in the global weights
  have hGe : (weightedRowNorm (fun u v : {x : (ι → ZMod (towerSize L N k)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦
        (⟨(layerScale L k Ω v.1.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω u.1.1 v.1.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
      (chartInverse σ (multiscaleOperatorOn (Ωc 0) L k Ωc (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ωc (fun b z ↦ Φ N k F U (layer k Ωc b) z)) a)) : ℝ) ≤
      B₁ * Real.sqrt (Fintype.card κ) := by
    have hGe0 : (weightedRowNorm (fun r y : (ι → ZMod (towerSize L N k)) × κ ↦
        (⟨(layerScale L k Ωc y.1 ^ 2)⁻¹ * Real.exp (t * layerDist (addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ωc r.1 y.1),
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ Ωc 0} → _) univ Subtype.val_injective.injOn)
          ((multiscaleOperator L k Ωc (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ωc
            (fun b z ↦ Φ N k F U (layer k Ωc b) z)) a).submatrix Subtype.val Subtype.val)) : ℝ) ≤
        B₁ * Real.sqrt (Fintype.card κ) :=
      h₁ (towerSize L N k) k Ωc hgeoml (hsepl ϱa hϱaX) (Ωc 0) (hdir ϱa hϱaX) o ho
        ho' (fun l ↦ ρ (φ (U l))) _ _ hQl.1 hδ hQl.2 (Cg * (Cρ * ε)) (mul_nonneg hCg hCε)
        (hαδ.trans (min_le_left _ _))
        (fun x _ ↦ by
          obtain ⟨g, hg1, hg2⟩ := Hg (towerSize L N k) k Ωc hgeoml.nested (hsepl ϱg hϱgX) hν
            (fun l ↦ ρ (φ (U l))) (Cρ * ε) hCε hεg' hUlV x
          exact ⟨g, fun l hl ↦ hg1 l hl, fun z hz ↦ hg2 z hz⟩) t ht
        (htt.trans (min_le_left _ _))
    generalize cellKernelMatrix L k Ωc (fun b z ↦ Φ N k F U (layer k Ωc b) z) = Q at hGe0 ⊢
    exact weightedRowNorm_exp_chartInverse_le_of_subset hL1 hsub (fun l ↦ ρ (φ (U l))) Q a ht σ hσ
      hGe0
  -- the defect, by (3.89) at the localized sequence with the bump bounds
  have hr₀ : 5 * (M * L ^ j) ≤ patchRadius L M A j 0 := by
    simp only [patchRadius, Nat.zero_le, ↓reduceIte]
    omega
  have hm3 : 3 ≤ M * L ^ j := le_trans hM3 (Nat.le_mul_of_pos_right M (pow_pos hL0 _))
  have hn36 : 36 * (M * L ^ j) + 20 ≤ 5 * towerSize L N k := by omega
  have hcb := hcut hΩ hM hϱ13 h0 hjk hc hn36 Ωc hgeoml hsub
  have hlayc : ∀ x, coverBump (6 * (M * L ^ j)) c x ≠ 0 → layer k Ωc x = layer k Ω x ∧ ∀ μ,
      layer k Ωc (x + Pi.single μ 1) = layer k Ω (x + Pi.single μ 1) ∧
      layer k Ωc (x - Pi.single μ 1) = layer k Ω (x - Pi.single μ 1) := by
    rw [hΩc']
    exact fun x hx ↦ hΩ.layer_inter_patchBox_eq_of_coverBump_ne_zero hM3 hϱ8 hc hmarg hx
  have hD := Multiscale.weightedRowNorm_exp_lie_chartInverse_frame_le_of_layer_eq hgeom hgeoml hsub
    (Φ N k F U) (fun l ↦ ρ (φ (U l))) a ht hlayc σ hσ (h₂ (towerSize L N k) k Ωc hgeoml
      (hsepl ϱb hϱbX) (Ωc 0) (hdir ϱb hϱbX) o ho ho' (fun l ↦ ρ (φ (U l))) _ _ hQl.1 hδ hQl.2
      (Cg * (Cρ * ε)) (mul_nonneg hCg hCε) (hαδ.trans (min_le_right _ _))
      (fun x _ ↦ by
        obtain ⟨g, hg1, hg2⟩ := Hg (towerSize L N k) k Ωc hgeoml.nested (hsepl ϱg hϱgX) hν
          (fun l ↦ ρ (φ (U l))) (Cρ * ε) hCε hεg' hUlV x
        exact ⟨g, fun l hl ↦ hg1 l hl, fun z hz ↦ hg2 z hz⟩) t ht
      (htt.trans (min_le_right _ _))
      (fun z ↦ coverBump (6 * (M * L ^ j)) c z) (C₁ * L / M)
      (Fintype.card ι * C₂ * (L : ℝ) ^ 2 / (M : ℝ) ^ 2) (Fintype.card ι * (C₁ * L / M))
      (fun x ↦ by
        rw [abs_of_nonneg (coverBump_nonneg _ _ _)]
        exact coverBump_le_one _ _ _) hcb.1 hcb.2.1 hcb.2.2)
  exact ⟨hG, hGe, hD⟩

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **The change of domain of `G'²` at a cube of the print, on the sites, for every uniformly
averaging frame family** (T. Bałaban, CMP 99 (1985), 389, the second sum of (3.95), p. 411; the
abstract form of `Multiscale.exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le`, weaker than
Theorem 3.9 as that statement): if `Φ` is uniformly averaging at `(Ng, a, γ, ε₁, ϱ₁, C₀)` with
`γ, ε₁ > 0`, `C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then for `L ≥ 2`, `a > 0` there are
`B₀, X ≥ 0`, `t₀ > 0`, a separation `ϱc`, `ε₂ > 0` and `ν₁` such that, under the hypotheses of the
carrier statement and `Ng ≤ L N`, for `G = Δ⁻¹` and `Gₑ = chartInverse σ Δ_□` of the kernel of
`Φ` at the represented field `ρ ∘ φ ∘ U`:
`∑_y (L ℓ(x) ℓ(y))⁻² e^{t ρ(x, y)} |(Z (G² - Gₑ²) Y)(x, y)|
≤ 2 B₀² (X / M + e^{-2 t₀ (2M / (5L) - 2)})`. The carrier's proof, with
`IsUniformAveragingFrame.exists_weightedRowNorm_exp_coverBump_pieces_le` and
`IsUniformAveragingFrame.exists_ringInverse_mul_coverBump_sq_sub_eq`. -/
theorem IsUniformAveragingFrame.exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Ng : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L Ng φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ B₀ X t₀ ϱc ε₂ : ℝ, ∃ ν₁ : ℕ, 0 ≤ B₀ ∧ 0 ≤ X ∧ 0 < t₀ ∧ 0 < ε₂ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → Ng ≤ L * N → 0 < k → 3 ≤ M →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ → ϱc ≤ ϱ →
      ϱc ≤ 2 * A → ϱc ≤ M → M₀ ∣ N → M₀ * L ∣ M →
      M₀ ∣ A → ν₁ * L ^ k ≤ towerSize L N k →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (j : ℕ), j ≤ k → 2 * patchRadius L M A j 0 ≤ towerSize L N k →
      ∀ c ∈ coverCentres L N k M Ω j,
      ∀ (Ωc : ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ n, Ωc n = Ω n ∩
        torusBox (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A j n)) →
      ∀ (σ : {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωc 0} ≃.
        {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}),
      σ = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm →
    let Δ := multiscaleOperatorOn univ L k Ω (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z)) a
    let Δl := multiscaleOperatorOn (Ωc 0) L k Ωc (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ωc (fun b z ↦ Φ N k F U (layer k Ωc b) z)) a
    let r := fun u : {x : (ι → ZMod (towerSize L N k)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦
      if layerCorner L k Ω u.1.1 ∈ torusBox (c - fun _ ↦ ((2 * (M * L ^ j) : ℕ) :
        ZMod (towerSize L N k))) (2 * (2 * (M * L ^ j))) then (1 : ℝ) else 0
    let s := fun v : {x : (ι → ZMod (towerSize L N k)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦
      if coverCutoff L N k M Ω j c (layerCorner L k Ω v.1.1) ≠ 0 then (1 : ℝ) else 0
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
    (weightedRowNorm (fun u y : {x : (ι → ZMod (towerSize L N k)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦
        (⟨((L : ℝ) ^ 2 * layerScale L k Ω u.1.1 ^ 2 * layerScale L k Ω y.1.1 ^ 2)⁻¹ *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω u.1.1 y.1.1),
          mul_nonneg (inv_nonneg.2 (by positivity)) (Real.exp_pos _).le⟩ : ℝ≥0))
        (cutoffDiagonal r * (Ring.inverse Δ * Ring.inverse Δ -
          chartInverse σ Δl * chartInverse σ Δl) * cutoffDiagonal s) : ℝ) ≤
      2 * B₀ * B₀ * (X / M + Real.exp (-(2 * t₀ * (2 * (M : ℝ) / (5 * L) - 2)))) := by
  obtain ⟨B₁, B₂, C₁, C₂, t₃, ϱ₃, ε₃, ν₃, hB₁, hB₂, hC₁, hC₂, ht₃, hε₃, H3⟩ :=
    hΦ.exists_weightedRowNorm_exp_coverBump_pieces_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨ϱ₄, ε₄, hε₄, H4⟩ := hΦ.exists_ringInverse_mul_coverBump_sq_sub_eq hγ hε₁ hL ha
  have hB₂m : 0 ≤ B₂ * Real.sqrt (Fintype.card κ) := mul_nonneg hB₂ (Real.sqrt_nonneg _)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (Fintype.card ι * (1 + (L : ℝ) ^ 2) * (C₁ * L) +
      Fintype.card ι * C₂ * (L : ℝ) ^ 2 + a * (Fintype.card ι * (C₁ * L))) *
      (B₂ * Real.sqrt (Fintype.card κ)) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  refine ⟨B₁ * Real.sqrt (Fintype.card κ), X, t₃ / 4,
    max (max ϱ₃ ϱ₄) (8 * Real.log L / t₃ + 2), min ε₃ ε₄, ν₃,
    mul_nonneg hB₁ (Real.sqrt_nonneg _), hX0, by positivity, lt_min hε₃ hε₄,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hNg hk hM3 hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hν F hF U ε hε hεε
      hU j hjk hmarg c hc Ωc hΩc σ hσ ↦ ?_⟩
  intro Δ Δl r s t ht htt
  have hL0 : 0 < L := by omega
  have hL1 : 1 ≤ L := by omega
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hM : 0 < M := by omega
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hgeom := hΩ.isMultiscaleGeometry
  have hϱ3 : ϱ₃ ≤ max (max ϱ₃ ϱ₄) (8 * Real.log L / t₃ + 2) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hϱ4 : ϱ₄ ≤ max (max ϱ₃ ϱ₄) (8 * Real.log L / t₃ + 2) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hϱθ : 8 * Real.log L / t₃ + 2 ≤ ϱ := (le_max_right _ _).trans hϱ
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hLR
  have hϱ1 : 1 < ϱ := by
    have : 0 ≤ 8 * Real.log L / t₃ := by positivity
    linarith
  -- the three pieces at the rate `t₃` and the one-piece identity
  have hP := H3 N k M M₀ A ϱ Ω hΩ h0 hNg hk hM3 hϱ13 (hϱ3.trans hϱ) (hϱ3.trans hA) (hϱ3.trans hM')
    hM₀N hM₀M hM₀A hν F hF U ε hε (hεε.trans (min_le_left _ _)) hU j hjk hmarg c hc Ωc hΩc σ hσ
    t₃ ht₃.le le_rfl
  have hT4 := (H4 N k M M₀ A ϱ Ω hΩ h0 hNg hM hϱ13 (hϱ4.trans hϱ) (hϱ4.trans hA) (hϱ4.trans hM')
    hM₀N hM₀M hM₀A F hF U ε hε (hεε.trans (min_le_right _ _)) hU j hjk hmarg c hc Ωc hΩc σ
    hσ).2.2
  -- the comparison of scales (Lemma 2.1) with `θ = log L / (ϱ - 1) ≤ t₃ / 8`
  have hθ0 : 0 ≤ Real.log L / (ϱ - 1) := div_nonneg hlog (by linarith)
  have hθ : Real.log L / (ϱ - 1) ≤ t₃ / 8 := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : 8 * Real.log L / t₃ ≤ ϱ - 2 := by linarith
    rw [div_le_iff₀ ht₃] at h1
    nlinarith
  have hscale : ∀ u v : {x : (ι → ZMod (towerSize L N k)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))},
      layerScale L k Ω v.1.1 ≤ (L : ℝ) * layerScale L k Ω u.1.1 *
        Real.exp (Real.log L / (ϱ - 1) * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω u.1.1 v.1.1) :=
    fun u v ↦ layerScale_le_mul_exp_layerDist hL1 hϱ1 hgeom.nested hΩ.separated_of_one_le
      u.1.1 v.1.1
  have hLM : 5 * L ≤ 2 * M := by
    have : L ≤ Fintype.card ι * L := Nat.le_mul_of_pos_left L Fintype.card_pos
    omega
  have hcj := (mem_coverCentres.1 hc)
  have hjc : c ∈ coverCentres L N k M Ω j := hc
  have key := Matrix.weightedRowNorm_mul_mul_sub_mul_mul_le_of_scale
    (ℓ := fun u : {x : (ι → ZMod (towerSize L N k)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦ layerScale L k Ω u.1.1)
    (fun u ↦ layerScale_pos hL0 _)
    (ρ := fun u v : {x : (ι → ZMod (towerSize L N k)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦ layerDist (addCayley (Set.range
        fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω u.1.1 v.1.1)
    (fun u v ↦ layerDist_nonneg (Nat.cast_nonneg L) _ _)
    (fun u v w ↦ layerDist_triangle torus_connected (Nat.cast_nonneg L) _ _ _)
    (q := L) (t₁ := t₃) (τ := t₃ / 2) (Dsep := 2 * (M : ℝ) / (5 * L) - 2) hθ0 ht
    (by positivity) (by linarith) hscale
    (G := Ring.inverse Δ) (Ge := chartInverse σ Δl)
    (D := ⁅cutoffDiagonal (fun x : {x : (ι → ZMod (towerSize L N k)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦
        coverBump (6 * (M * L ^ j)) c x.1.1), Δ⁆ * chartInverse σ Δl *
      cutoffDiagonal (fun x : {x : (ι → ZMod (towerSize L N k)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦
        coverBump (6 * (M * L ^ j)) c x.1.1))
    (f := fun x : {x : (ι → ZMod (towerSize L N k)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦
        coverBump (6 * (M * L ^ j)) c x.1.1) (r := r)
    (s := s) (fun u ↦ ⟨coverBump_nonneg _ _ _, coverBump_le_one _ _ _⟩)
    (fun u ↦ by simp only [r]; split_ifs <;> norm_num)
    (fun v ↦ by simp only [s]; split_ifs <;> norm_num)
    (fun u hu ↦ hΩ.coverBump_eq_one_of_layerCorner_mem_torusBox hM hϱ13 h0 hjk hjc hLM
      (by by_contra hn; exact hu (by simp only [r]; exact ite_eq_right hn)))
    (fun v hv ↦ hΩ.coverBump_eq_one_of_coverCutoff_layerCorner_ne_zero hM hϱ13 h0 hjk hjc hLM
      (by by_contra hn; exact hv (by simp only [s]; exact ite_eq_right (not_not.2 hn))))
    (fun u v hu hv ↦ hΩ.two_mul_div_sub_two_le_layerDist_of_coverBump_ne_one hM hϱ13 h0 hjk hjc
      (by by_contra hn; exact hu (by simp only [r]; exact ite_eq_right hn)) hv)
    (hT4.trans (by simp only [Matrix.mul_assoc]; rfl)) hP.1 hP.2.1 hP.2.2
  refine key.trans ?_
  have hM2 : (Fintype.card ι * C₂ * (L : ℝ) ^ 2 / (M : ℝ) ^ 2) ≤
      Fintype.card ι * C₂ * (L : ℝ) ^ 2 / M :=
    div_le_div_of_nonneg_left (by positivity) hM0 (le_self_pow₀ hMR (by norm_num))
  have hεX : (Fintype.card ι * (1 + (L : ℝ) ^ 2) * (C₁ * L / M) +
      Fintype.card ι * C₂ * (L : ℝ) ^ 2 / (M : ℝ) ^ 2 +
      a * (Fintype.card ι * (C₁ * L / M))) * (B₂ * Real.sqrt (Fintype.card κ)) ≤ X / M := by
    calc _ ≤ (Fintype.card ι * (1 + (L : ℝ) ^ 2) * (C₁ * L / M) +
          Fintype.card ι * C₂ * (L : ℝ) ^ 2 / M +
          a * (Fintype.card ι * (C₁ * L / M))) * (B₂ * Real.sqrt (Fintype.card κ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hB₂m
      _ = X / M := by rw [hX]; ring
  have he : t₃ / 2 * (2 * (M : ℝ) / (5 * L) - 2) =
      2 * (t₃ / 4) * (2 * (M : ℝ) / (5 * L) - 2) := by ring
  rw [he]
  have hBB : 0 ≤ 2 * (B₁ * Real.sqrt (Fintype.card κ)) * (B₁ * Real.sqrt (Fintype.card κ)) :=
    by positivity
  exact mul_le_mul_of_nonneg_left (add_le_add_left hεX _) hBB

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **The rows of the second sum of (3.95) at a cube, for every uniformly averaging frame family**
(T. Bałaban, CMP 99 (1985), 389, the second sum of (3.95), p. 411; the abstract form of
`Multiscale.exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le`, weaker than Theorem 3.9
as that statement): if `Φ` is uniformly averaging at `(Ng, a, γ, ε₁, ϱ₁, C₀)` with `γ, ε₁ > 0`,
`C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then for `L ≥ 2`, `a > 0` there are `B₀, X ≥ 0`, `r > 0`,
`t₀ > 0`, a separation `ϱc`, `ε₂ > 0` and `ν₁` such that, under the hypotheses of the carrier
statement and `Ng ≤ L N`, the weighted rows of `□̃ (K - Q G_□² Q*)` on the support of the cutoff,
for the kernel of `Φ` at the represented field `ρ ∘ φ ∘ U`, are at most
`B₀ (X / M + e^{-r (2M / (5L) - 2)})`. The carrier's proof, with
`IsUniformAveragingFrame.exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le` and the
family's cell averages. -/
theorem IsUniformAveragingFrame.exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Ng : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L Ng φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ B₀ X r t₀ ϱc ε₂ : ℝ, ∃ ν₁ : ℕ, 0 ≤ B₀ ∧ 0 ≤ X ∧ 0 < r ∧ 0 < t₀ ∧ 0 < ε₂ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → Ng ≤ L * N → 0 < k → 3 ≤ M →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ → ϱc ≤ ϱ →
      ϱc ≤ 2 * A → ϱc ≤ M → M₀ ∣ N → M₀ * L ∣ M →
      M₀ ∣ A → ν₁ * L ^ k ≤ towerSize L N k →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (j : ℕ), j ≤ k → 2 * patchRadius L M A j 0 ≤ towerSize L N k →
      ∀ c ∈ coverCentres L N k M Ω j,
      ∀ (Ωc : ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ n, Ωc n = Ω n ∩
        torusBox (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A j n)) →
      ∀ (σ : {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωc 0} ≃.
        {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}),
      σ = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm →
    let Q := cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z)
    let Δl := multiscaleOperatorOn (Ωc 0) L k Ωc (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ωc (fun b z ↦ Φ N k F U (layer k Ωc b) z)) a
    let h := fun x : CornerIndex L k Ω univ κ ↦ coverCutoff L N k M Ω j c x.1.1
    let e := fun x : CornerIndex L k Ω univ κ ↦ if x.1.1 ∈ torusBox (c - fun _ ↦
      ((2 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ j))) then
      (1 : ℝ) else 0
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ → ∀ x : CornerIndex L k Ω univ κ,
    ∑ z : CornerIndex L k Ω univ κ, (if h z ≠ 0 then Real.exp (t * layerDist (addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω
          x.1.1 z.1.1) /
        (Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω z.1.1 ^ (Fintype.card ι + 4))) else 0) *
      ‖(cutoffDiagonal e * (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a -
        averageOn univ L k Ω Q * (chartInverse σ Δl * chartInverse σ Δl) *
        (averageOn univ L k Ω Q)ᴴ)) x z‖ ≤
      B₀ * (X / M + Real.exp (-(r * (2 * (M : ℝ) / (5 * L) - 2)))) := by
  obtain ⟨Bp, X, tp, ϱp, εp, νp, hBp, hX, htp, hεp, H⟩ :=
    hΦ.exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le hγ hε₁ hC₀ hCρ hρ hL ha
  have hL1 : 1 ≤ L := by omega
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨(Fintype.card κ : ℝ) ^ 2 * ((L : ℝ) ^ 2 * (L : ℝ) ^ Fintype.card ι *
      Real.exp (2 * Fintype.card ι * tp)) * (2 * Bp * Bp), X, 2 * tp, tp / 2,
    max (max ϱp (1 + 2 * Fintype.card ι * Real.log L / tp)) ϱ₁, min εp ε₁, νp,
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg zero_le_two hBp) hBp), hX,
    by positivity, by positivity, lt_min hεp hε₁,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hNg hk hM3 hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hν F hF U ε hε hεε
      hU j hjk hmarg c hc Ωc hΩc σ hσ ↦ ?_⟩
  dsimp only
  intro t ht htt x
  have hϱp : ϱp ≤ max (max ϱp (1 + 2 * Fintype.card ι * Real.log L / tp)) ϱ₁ :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hP := H N k M M₀ A ϱ Ω hΩ h0 hNg hk hM3 hML hϱ13 (hϱp.trans hϱ) (hϱp.trans hA)
    (hϱp.trans hM') hM₀N hM₀M hM₀A hν F hF U ε hε (hεε.trans (min_le_left _ _)) hU j hjk hmarg
    c hc Ωc hΩc σ hσ tp htp.le le_rfl
  have hgeom := hΩ.isMultiscaleGeometry
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have h13 : (1 : ℝ) ≤ 13 * Fintype.card ι * M * L :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hd1) hM1) hLR
  have hϱ1 : 1 < ϱ := by linarith only [h13, hϱ13]
  have hϱd : 1 + 2 * Fintype.card ι * Real.log L / tp ≤ ϱ :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hdθ : (Fintype.card ι : ℝ) * (Real.log L / (ϱ - 1)) ≤ tp / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith only [hϱ1])]
    have h1 : 2 * Fintype.card ι * Real.log L / tp ≤ ϱ - 1 := by linarith only [hϱd]
    rw [div_le_iff₀ htp] at h1
    linarith only [h1]
  have htt' : t + Fintype.card ι * (Real.log L / (ϱ - 1)) ≤ tp := by
    linarith only [htt, hdθ]
  have hη : 0 ≤ 2 * Bp * Bp * (X / M + Real.exp (-(2 * tp * (2 * (M : ℝ) / (5 * L) - 2)))) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hBp) hBp)
      (add_nonneg (div_nonneg hX (by positivity)) (Real.exp_pos _).le)
  -- the averaging of the gauge average kernels (`IsCellAverage`), then the kernels as variables
  have hsepc : ∀ j', 1 ≤ j' → j' < k → ∀ x ∉ Ω j', ∀ y ∈ Ω (j' + 1), ϱ₁ * (L : ℝ) ^ j' <
      (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y :=
    fun j' hj hjk' x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans hϱ) (by positivity)) (hΩ.separated_of_one_le j' hj hjk' x hx y hy)
  obtain ⟨o, ho, ho'⟩ : ∃ o : List ι, o.Nodup ∧ ∀ μ, μ ∈ o :=
    ⟨(univ : Finset ι).toList, Finset.nodup_toList _, fun μ ↦ Finset.mem_toList.2 (mem_univ μ)⟩
  have hQg := (hΦ N k k Ω hgeom le_rfl hNg hsepc o ho ho' F hF U ε hε
    (hεε.trans (min_le_right _ _)) hU).2
  have hsupp0 := hQg.supp
  have hent0 := hQg.norm_apply_le
  -- the local propagator, then the averaging, as variables (one kernel at a time)
  generalize chartInverse σ (multiscaleOperatorOn (Ωc 0) L k Ωc (fun l ↦ ρ (φ (U l)))
    (cellKernelMatrix L k Ωc (fun b z ↦ Φ N k F U (layer k Ωc b) z)) a) = G0 at hP ⊢
  generalize cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z) = Q0
    at hP hsupp0 hent0 ⊢
  exact (sum_ite_exp_mul_norm_cutoffDiagonal_mul_cornerGreenSq_sub_le hgeom hϱ1
    hΩ.separated_of_one_le hsupp0 hent0 (fun l ↦ ρ (φ (U l))) a (G0 * G0)
    (torusBox (c - fun _ ↦ ((2 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
      (2 * (2 * (M * L ^ j)))) (coverCutoff L N k M Ω j c) ht htt' hη hP x).trans
    (le_of_eq (by ring))

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **The second sum of (3.95) is small, majorant form, for every uniformly averaging frame family**
(T. Bałaban, CMP 99 (1985), 389, the second sum of (3.95), p. 411; the abstract form of
`Multiscale.exists_weightedRowNorm_sum_map_norm_cornerGreenSq_sub_le`, weaker than Theorem 3.9 as
that statement): if `Φ` is uniformly averaging at `(Ng, a, γ, ε₁, ϱ₁, C₀)` with `γ, ε₁ > 0`,
`C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then for `L ≥ 2`, `a > 0` there are `c₁, X ≥ 0`, rates
`r₁, t₀ > 0`, a separation `ϱc`, `ε₂ > 0` and `ν₁` such that, under the hypotheses of the carrier
statement and `Ng ≤ L N`, the `w_t` weighted row norm of the majorant
`∑_□ |□̃ (K - Kᵍ_□) h_□ C_□ h_□|` for the kernel of `Φ` at the represented field `ρ ∘ φ ∘ U` is
at most `c₁ (X / M + e^{-r₁ (2M / (5L) - 2)})`. The carrier's proof, with
`IsUniformAveragingFrame.exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le` and
`IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_mul_cutoff_chartInverse_le`. -/
theorem IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_cornerGreenSq_sub_le
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Ng : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L Ng φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ c₁ X r₁ t₀ ϱc ε₂ : ℝ, ∃ ν₁ : ℕ, 0 ≤ c₁ ∧ 0 ≤ X ∧ 0 < r₁ ∧ 0 < t₀ ∧ 0 < ε₂ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → Ng ≤ L * N → 0 < k → 5 ≤ M →
      M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱc ≤ ϱ → ϱc ≤ 2 * A → ϱc ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      ν₁ * L ^ k ≤ towerSize L N k →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
      ∀ (σ : ∀ β, {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωl β 0} ≃.
        {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}),
      (∀ β, σ β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Q := cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z)
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β)
      (fun b z ↦ Φ N k F U (layer k (Ωl β) b) z)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l))) (Ql β) a
    let Kg := fun β : D ↦ averageOn univ L k Ω Q *
      (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l)))
          (Ql β) a) *
        chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l)))
          (Ql β) a)) *
      (averageOn univ L k Ω Q)ᴴ
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
    (weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
        (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
      (∑ β, (cutoffDiagonal (e β) * (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a - Kg β) *
        cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)).map (‖·‖)) :
        ℝ) ≤
      c₁ * (X / M + Real.exp (-(r₁ * (2 * (M : ℝ) / (5 * L) - 2)))) := by
  obtain ⟨B₁, X, r, t₁, ϱ₁b, ε₁b, ν₁, hB₁, hX, hr, ht₁, hε₁b, H1⟩ :=
    hΦ.exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨B₀, b, ϱG, εG, hB, hb, hεG, HG⟩ :=
    hΦ.exists_weightedRowNorm_sum_norm_mul_cutoff_chartInverse_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min t₁ b := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; exact lt_min ht₁ hb
  have hτ1 : τ ≤ t₁ := by rw [hτ]; exact min_le_left _ _
  have hτb : τ ≤ b := by rw [hτ]; exact min_le_right _ _
  obtain ⟨ϱS, hϱS⟩ : ∃ ϱS : ℝ,
      ϱS = 2 + 4 * ((Fintype.card ι : ℝ) * Real.log L) / (τ / 2) + 0 := ⟨_, rfl⟩
  have hc₁ : 0 ≤ ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) *
      (B₀ * B₁ * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (τ / 2))) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hB hB₁)
      (mul_nonneg (Nat.cast_nonneg _) (layerSumConst_nonneg _ _ _)))
  refine ⟨((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) *
      (B₀ * B₁ * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (τ / 2))), X, r, τ / 2,
    max (max ϱ₁b ϱG) ϱS, min ε₁b εG, ν₁, hc₁, hX, hr, half_pos hτ0, lt_min hε₁b hεG,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hNg hk hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hν hmarg F
      hF U ε hε hεε hU D hD Ωl hΩl π hπ σ hσ ↦ ?_⟩
  subst hD
  intro Q Ql K' Kg h e t ht htt
  have hϱb : ϱ₁b ≤ max (max ϱ₁b ϱG) ϱS := (le_max_left _ _).trans (le_max_left _ _)
  have hϱG : ϱG ≤ max (max ϱ₁b ϱG) ϱS := (le_max_right _ _).trans (le_max_left _ _)
  have hϱSS : ϱS ≤ ϱ := (le_max_right _ _).trans hϱ
  have hcond : 2 * Fintype.card ι * Real.log L ≤ τ / 2 / 2 * (ϱ - 1) :=
    (two_mul_mul_le_div_two_mul_sub_one (half_pos hτ0) le_rfl hϱS).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hϱSS]) (by positivity))
  have hDm : ∀ β : ↥((range (k + 1) ×ˢ univ).filter
      (fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1)),
      β.1.1 ≤ k ∧ β.1.2 ∈ coverCentres L N k M Ω β.1.1 := fun β ↦ by
    have hβ := β.2
    simp only [mem_filter, mem_product, mem_range, mem_univ, and_true] at hβ
    exact ⟨Nat.lt_succ_iff.1 hβ.1, hβ.2⟩
  have hη : 0 ≤ B₁ * (X / M + Real.exp (-(r * (2 * (M : ℝ) / (5 * L) - 2)))) := by positivity
  -- the rows of the pieces: the change of domain at each cube
  have key := HG N k M M₀ A ϱ Ω hΩ h0 hNg hM5 hMN hN hML hϱ13 (hϱG.trans hϱ) (hϱG.trans hA)
    (hϱG.trans hM') hM₀N hM₀M hM₀A hmarg F hF U ε hε (hεε.trans (min_le_right _ _)) hU _ rfl Ωl
    hΩl π hπ τ hτ0 hτb hcond _
    (fun β ↦ cutoffDiagonal (e β) * (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a - Kg β))
    hη
    (fun β x ↦ H1 N k M M₀ A ϱ Ω hΩ h0 hNg hk (by omega) hML hϱ13 (hϱb.trans hϱ) (hϱb.trans hA)
      (hϱb.trans hM') hM₀N hM₀M hM₀A hν F hF U ε hε (hεε.trans (min_le_left _ _)) hU β.1.1
      (hDm β).1 (hmarg _ (hDm β).1) β.1.2 (hDm β).2 (Ωl β) (hΩl β) (σ β) (hσ β) τ hτ0.le
      (by linarith only [hτ1]) x) t ht htt
  refine key.trans (le_of_eq ?_)
  ring

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **The second sum of (3.95) is small, for every uniformly averaging frame family** (T. Bałaban,
CMP 99 (1985), 389, the second sum of (3.95), p. 411; the abstract form of
`Multiscale.exists_weightedRowNorm_sum_cutoffDiagonal_cornerGreenSq_sub_le`, weaker than Theorem
3.9 as that statement): if `Φ` is uniformly averaging at `(Ng, a, γ, ε₁, ϱ₁, C₀)` with
`γ, ε₁ > 0`, `C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then for `L ≥ 2`, `a > 0` there are
`c₁, X ≥ 0`, rates `r₁, t₀ > 0`, a separation `ϱc`, `ε₂ > 0` and `ν₁` such that, under the
hypotheses of the carrier statement and `Ng ≤ L N`,
`‖∑_□ □̃ (K - Kᵍ_□) h_□ C_□ h_□‖_{w_t} ≤ c₁ (X / M + e^{-r₁ (2M / (5L) - 2)})` for the kernel of
`Φ` at the represented field `ρ ∘ φ ∘ U`. The carrier's proof, from the majorant form
`IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_cornerGreenSq_sub_le` with
`Matrix.weightedRowNorm_sum_le_sum_map_norm`. -/
theorem IsUniformAveragingFrame.exists_weightedRowNorm_sum_cutoff_cornerGreenSq_sub_le
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Ng : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L Ng φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ c₁ X r₁ t₀ ϱc ε₂ : ℝ, ∃ ν₁ : ℕ, 0 ≤ c₁ ∧ 0 ≤ X ∧ 0 < r₁ ∧ 0 < t₀ ∧ 0 < ε₂ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → Ng ≤ L * N → 0 < k → 5 ≤ M →
      M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱc ≤ ϱ → ϱc ≤ 2 * A → ϱc ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      ν₁ * L ^ k ≤ towerSize L N k →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
      ∀ (σ : ∀ β, {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωl β 0} ≃.
        {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}),
      (∀ β, σ β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Q := cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z)
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β)
      (fun b z ↦ Φ N k F U (layer k (Ωl β) b) z)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l))) (Ql β) a
    let Kg := fun β : D ↦ averageOn univ L k Ω Q *
      (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l)))
          (Ql β) a) *
        chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l)))
          (Ql β) a)) *
      (averageOn univ L k Ω Q)ᴴ
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
    (weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
        (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
      (∑ β, cutoffDiagonal (e β) * (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a - Kg β) *
        cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)) : ℝ) ≤
      c₁ * (X / M + Real.exp (-(r₁ * (2 * (M : ℝ) / (5 * L) - 2)))) := by
  obtain ⟨c₁, X, r₁, t₀, ϱc, ε₂, ν₁, hc₁, hX, hr₁, ht₀, hε₂, H⟩ :=
    hΦ.exists_weightedRowNorm_sum_norm_cornerGreenSq_sub_le hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨c₁, X, r₁, t₀, ϱc, ε₂, ν₁, hc₁, hX, hr₁, ht₀, hε₂,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hNg hk hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hν hmarg F
      hF U ε hε hεε hU D hD Ωl hΩl π hπ σ hσ ↦ ?_⟩
  intro Q Ql K' Kg h e t ht htt
  exact (NNReal.coe_le_coe.2 (weightedRowNorm_sum_le_sum_map_norm _)).trans
    (H N k M M₀ A ϱ Ω hΩ h0 hNg hk hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hν hmarg F hF U ε
      hε hεε hU D hD Ωl hΩl π hπ σ hσ t ht htt)

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **`‖R‖ < 1` and the series (3.96), for every uniformly averaging frame family** (T. Bałaban, CMP
99 (1985), 389, Theorem 3.9, (3.95)–(3.96); the abstract form of
`Multiscale.exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq`, weaker than the print
as that statement): if `Φ` is uniformly averaging at `(Ng, a, γ, ε₁, ϱ₁, C₀)` with `γ, ε₁ > 0`,
`C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then for `L ≥ 2`, `a > 0` there are `t₀ > 0`, a separation
`ϱc`, `ε₂ > 0`, `ν₁` and `M₁` such that, under the hypotheses of the carrier statement and
`Ng ≤ L N`, for the coarse operator `K` of the kernel of `Φ` at the represented field
`ρ ∘ φ ∘ U` and the remainder `R` of (3.95): `‖R‖_{w_t} < 1/2` for `0 ≤ t ≤ t₀`, `K` is
invertible and `K⁻¹ = ∑_n C₀ Rⁿ`. The carrier's proof, with the frame forms of the three sums of
(3.95), of (3.95) itself and of
`Multiscale.exists_isUnit_and_weightedRowNorm_ringInverse_cornerGreenSq_le`. -/
theorem IsUniformAveragingFrame.exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Ng : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L Ng φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ (t₀ ϱc ε₂ : ℝ) (ν₁ M₁ : ℕ), 0 < t₀ ∧ 0 < ε₂ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → Ng ≤ L * N → 0 < k → M₁ ≤ M →
      M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱc ≤ ϱ → ϱc ≤ 2 * A → ϱc ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      ν₁ * L ^ k ≤ towerSize L N k →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
      ∀ (σ : ∀ β, {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωl β 0} ≃.
        {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}),
      (∀ β, σ β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Q := cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z)
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β)
      (fun b z ↦ Φ N k F U (layer k (Ωl β) b) z)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l))) (Ql β) a
    let Kg := fun β : D ↦ averageOn univ L k Ω Q *
      (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l)))
          (Ql β) a) *
        chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l)))
          (Ql β) a)) *
      (averageOn univ L k Ω Q)ᴴ
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    let h' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦
      coverCutoff L N k M Ω β.1.1 β.1.2 y.1.1
    let e' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
      fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1)))
      then (1 : ℝ) else 0
    let R := -(∑ β, (1 - cutoffDiagonal (e β)) *
          cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ∑ β, cutoffDiagonal (e β) * (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a - Kg β) *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ∑ β, ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ))
    (∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      (weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
        (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
        R : ℝ) < 1 / 2) ∧
    IsUnit (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a) ∧
    HasSum (fun n : ℕ ↦ (∑ β, cutoffDiagonal (h β) * chartInverse (π β) (K' β) *
      cutoffDiagonal (h β)) * R ^ n)
      (Ring.inverse (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a)) := by
  obtain ⟨c₁, r₁, t₁, ϱa, εa, hc₁, hr₁, ht₁, hεa, Hs⟩ :=
    hΦ.exists_weightedRowNorm_sum_one_sub_mul_cutoff_chartInverse_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨c₂, X, r₂, t₂, ϱb, εb, ν₁, hc₂, hX, hr₂, ht₂, hεb, Hp⟩ :=
    hΦ.exists_weightedRowNorm_sum_cutoff_cornerGreenSq_sub_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨c₃, t₃, ϱc, εc, hc₃, ht₃, hεc, Hc⟩ :=
    hΦ.exists_weightedRowNorm_sum_lie_cutoff_chartInverse_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨ϱd, εd, hεd, Hd⟩ :=
    hΦ.exists_cornerGreenSq_mul_sum_cutoff_chartInverse_eq hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨cG, tG, ϱe, εe, -, -, hεe, He⟩ :=
    hΦ.exists_isUnit_weightedRowNorm_ringInverse_cornerGreenSq_le hγ hε₁ hC₀ hCρ hρ hL ha
  have hL0 : 0 < L := NeZero.pos L
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL0
  obtain ⟨M₁, hM₁⟩ := exists_forall_ge_mul_exp_add_lt_half (c₁ := c₁) (c₂ := c₂) (X := X)
    (c₃ := c₃) hr₁ hr₂ hLR
  refine ⟨min (min t₁ t₂) t₃, max (max (max ϱa ϱb) (max ϱc ϱd)) ϱe,
    min (min (min εa εb) (min εc εd)) εe, ν₁, max M₁ 5, lt_min (lt_min ht₁ ht₂) ht₃,
    lt_min (lt_min (lt_min hεa hεb) (lt_min hεc hεd)) hεe,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hNg hk hMM hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hν hmarg F
      hF U ε hε hεε hU D hD Ωl hΩl π hπ σ hσ ↦ ?_⟩
  intro Q Ql K' Kg h e h' e' R
  have hM5 : 5 ≤ M := (le_max_right _ _).trans hMM
  have hM1 : M₁ ≤ M := (le_max_left _ _).trans hMM
  have hϱ₀ : max (max ϱa ϱb) (max ϱc ϱd) ≤ max (max (max ϱa ϱb) (max ϱc ϱd)) ϱe :=
    le_max_left _ _
  have hϱa : ϱa ≤ max (max (max ϱa ϱb) (max ϱc ϱd)) ϱe :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ₀
  have hϱb : ϱb ≤ max (max (max ϱa ϱb) (max ϱc ϱd)) ϱe :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ₀
  have hϱc : ϱc ≤ max (max (max ϱa ϱb) (max ϱc ϱd)) ϱe :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ₀
  have hϱd : ϱd ≤ max (max (max ϱa ϱb) (max ϱc ϱd)) ϱe :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ₀
  have hϱe : ϱe ≤ max (max (max ϱa ϱb) (max ϱc ϱd)) ϱe := le_max_right _ _
  have hε₀ : ε ≤ min (min εa εb) (min εc εd) := hεε.trans (min_le_left _ _)
  have hεa' : ε ≤ εa := hε₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεb' : ε ≤ εb := hε₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεc' : ε ≤ εc := hε₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεd' : ε ≤ εd := hε₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεe' : ε ≤ εe := hεε.trans (min_le_right _ _)
  have hLR1 : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have hϱ0 : (0 : ℝ) ≤ ϱ := le_trans (by positivity) hϱ13.le
  have hϱ8 : (8 * Fintype.card ι * M : ℝ) ≤ ϱ * L := by
    have h1 : (0 : ℝ) ≤ Fintype.card ι * M := by positivity
    have h2 : (Fintype.card ι * M : ℝ) ≤ Fintype.card ι * M * L := le_mul_of_one_le_right h1 hLR1
    have h4 : ϱ ≤ ϱ * L := le_mul_of_one_le_right hϱ0 hLR1
    linarith only [h1, h2, h4, hϱ13]
  -- the three sums at every rate `0 ≤ t ≤ t₀`
  have hR : ∀ t : ℝ, 0 ≤ t → t ≤ min (min t₁ t₂) t₃ →
      (weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
        (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
        R : ℝ) < 1 / 2 := by
    intro t ht htt
    have h1 := Hs N k M M₀ A ϱ Ω hΩ h0 hNg hM5 hMN hN hML hϱ13 (hϱa.trans hϱ) (hϱa.trans hA)
      (hϱa.trans hM') hM₀N hM₀M hM₀A hmarg F hF U ε hε hεa' hU D hD Ωl hΩl π hπ t ht
      (htt.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 := Hp N k M M₀ A ϱ Ω hΩ h0 hNg hk hM5 hMN hN hML hϱ13 (hϱb.trans hϱ) (hϱb.trans hA)
      (hϱb.trans hM') hM₀N hM₀M hM₀A hν hmarg F hF U ε hε hεb' hU D hD Ωl hΩl π hπ σ hσ t ht
      (htt.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have h3 := Hc N k M M₀ A ϱ Ω hΩ h0 hNg hM5 hMN hN hML hϱ13 (hϱc.trans hϱ) (hϱc.trans hA)
      (hϱc.trans hM') hM₀N hM₀M hM₀A hmarg F hF U ε hε hεc' hU D hD Ωl hΩl π hπ t ht
      (htt.trans (min_le_right _ _))
    have hgen : ∀ (w : CornerIndex L k Ω univ κ → CornerIndex L k Ω univ κ → ℝ≥0)
        (A₁ A₂ A₃ : Matrix (CornerIndex L k Ω univ κ) (CornerIndex L k Ω univ κ) ℂ),
        (weightedRowNorm w (-(A₁ + A₂ + A₃)) : ℝ) ≤
          weightedRowNorm w A₁ + weightedRowNorm w A₂ + weightedRowNorm w A₃ :=
      fun w A₁ A₂ A₃ ↦ by
        rw [weightedRowNorm_neg]
        exact_mod_cast weightedRowNorm_add_le.trans (add_le_add weightedRowNorm_add_le le_rfl)
    refine lt_of_le_of_lt ((hgen _ _ _ _).trans (add_le_add (add_le_add h1 h2) h3)) ?_
    have := hM₁ M hM1
    linarith only [this]
  -- summability at the rate `0`
  have hs : ∀ x : CornerIndex L k Ω univ κ,
      0 < Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) := fun x ↦
    Real.sqrt_pos.2 (pow_pos (layerScale_pos hL0 _) _)
  have hw0 : ∀ x y : CornerIndex L k Ω univ κ,
      (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (0 * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal ≠
        0 := fun x y ↦
    (Real.toNNReal_pos.2 (mul_pos (div_pos (hs y) (hs x)) (Real.exp_pos _))).ne'
  have hwm : ∀ x y z : CornerIndex L k Ω univ κ,
      (Real.sqrt (layerScale L k Ω z.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (0 * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 z.1.1)).toNNReal ≤
      (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (0 * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal *
      (Real.sqrt (layerScale L k Ω z.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (0 * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω y.1.1 z.1.1)).toNNReal :=
      fun x y z ↦ toNNReal_div_mul_exp_le_mul (hs x) (hs y) (hs z).le le_rfl
        (layerDist_triangle torus_connected (Nat.cast_nonneg L) _ _ _)
  have hsumR : Summable (R ^ ·) := summable_pow_of_weightedRowNorm_lt_one hw0 hwm
    (by
      have := hR 0 le_rfl (le_min (le_min ht₁.le ht₂.le) ht₃.le)
      exact_mod_cast this.trans (by norm_num : (1 / 2 : ℝ) < 1))
  -- (3.95) and the Neumann series
  have hid := (Hd N k M M₀ A ϱ Ω hΩ h0 hNg (by omega) hMN hN hϱ8 (hϱd.trans hϱ)
    (hϱd.trans hA)
 (hϱd.trans hM') hM₀N hM₀M hM₀A hmarg F hF U ε hε hεd' hU D hD Ωl hΩl π hπ σ hσ).2
  have has : cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a * ∑ β, cutoffDiagonal (h β) *
      chartInverse (π β) (K' β) * cutoffDiagonal (h β) = 1 - R := by
    refine hid.trans ?_
    simp only [R, Q, Ql, K', Kg, h, e, h', e', sub_neg_eq_add]
    abel
  -- the inverse from Theorem 3.2 of the carrier
  have hK : IsUnit (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a) :=
    (He N k Ω ϱ hΩ.isMultiscaleGeometry hNg (hϱe.trans hϱ)
      (fun j hj hjk x hx y hy ↦ hΩ.separated_of_one_le j hj hjk x hx y hy) F hF U ε hε hεe'
      hU).1
  exact ⟨hR, hK, hsumR.hasSum_mul_pow_ringInverse has⟩

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **The inverse of the coarse operator from the series (3.96), for every uniformly averaging frame
family** (T. Bałaban, CMP 99 (1985), 389, Theorem 3.9; the abstract form of
`Multiscale.exists_weightedRowNorm_ringInverse_cornerGreenSq_le`, weaker than the print as that
statement): if `Φ` is uniformly averaging at `(Ng, a, γ, ε₁, ϱ₁, C₀)` with `γ, ε₁ > 0`, `C₀ ≥ 0`,
and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then for `L ≥ 2`, `a > 0` there are `c₀ ≥ 0`, `t₀ > 0`, a
separation `ϱc`, `ε₂ > 0`, `ν₁` and `M₁` such that, under the hypotheses of the carrier statement
and `Ng ≤ L N`, for the coarse operator `K` of the kernel of `Φ` at the represented field
`ρ ∘ φ ∘ U`: `‖C₀‖_{w_t} ≤ c₀`, `‖C₀ Rⁿ‖_{w_t} ≤ c₀ 2⁻ⁿ` and `‖K⁻¹‖_{w_t} ≤ 2 c₀` (the statement's
`let C₀` is the parametrix `∑_□ h_□ C_□ h_□` of the print, not the family's error constant). The
carrier's proof, with the frame forms of Theorem 3.9, of the cutoff sums and of
`Multiscale.exists_isUnit_and_weightedRowNorm_ringInverse_cornerGreenSq_le`. -/
theorem IsUniformAveragingFrame.exists_weightedRowNorm_ringInverse_cornerGreenSq_le
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Ng : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L Ng φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ (c₀ t₀ ϱc ε₂ : ℝ) (ν₁ M₁ : ℕ), 0 ≤ c₀ ∧ 0 < t₀ ∧ 0 < ε₂ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → Ng ≤ L * N → 0 < k → M₁ ≤ M →
      M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱc ≤ ϱ → ϱc ≤ 2 * A → ϱc ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      ν₁ * L ^ k ≤ towerSize L N k →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
      ∀ (σ : ∀ β, {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωl β 0} ≃.
        {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}),
      (∀ β, σ β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Q := cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z)
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β)
      (fun b z ↦ Φ N k F U (layer k (Ωl β) b) z)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l))) (Ql β) a
    let Kg := fun β : D ↦ averageOn univ L k Ω Q *
      (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l)))
          (Ql β) a) *
        chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l)))
          (Ql β) a)) *
      (averageOn univ L k Ω Q)ᴴ
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    let h' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦
      coverCutoff L N k M Ω β.1.1 β.1.2 y.1.1
    let e' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
      fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1)))
      then (1 : ℝ) else 0
    let R := -(∑ β, (1 - cutoffDiagonal (e β)) *
          cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ∑ β, cutoffDiagonal (e β) * (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a - Kg β) *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ∑ β, ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ))
    let C₀ := ∑ β, cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)
    let w := fun (t : ℝ) (x y : CornerIndex L k Ω univ κ) ↦
      (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
        Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
        Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      (weightedRowNorm (w t) C₀ : ℝ) ≤ c₀ ∧
      (∀ n : ℕ, (weightedRowNorm (w t) (C₀ * R ^ n) : ℝ) ≤ c₀ * (1 / 2) ^ n) ∧
      (weightedRowNorm (w t) (Ring.inverse (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a)) :
        ℝ) ≤ 2 * c₀ := by
  obtain ⟨t₃, ϱ₃, ε₃, ν₁, M₁, ht₃, hε₃, H3⟩ :=
    hΦ.exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨B₀, b, ϱG, εG, hB, hb, hεG, HG⟩ :=
    hΦ.exists_weightedRowNorm_sum_mul_cutoff_chartInverse_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨cG, tG, ϱe, εe, hcG, htG, hεe, He⟩ :=
    hΦ.exists_isUnit_weightedRowNorm_ringInverse_cornerGreenSq_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨ϱS, hϱS⟩ : ∃ ϱS : ℝ,
      ϱS = 2 + 4 * ((Fintype.card ι : ℝ) * Real.log L) / (b / 2) + 0 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by omega
  have hc₀ : 0 ≤ ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) *
      (B₀ * 1 * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (b / 2))) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hB zero_le_one)
      (mul_nonneg (Nat.cast_nonneg _) (layerSumConst_nonneg _ _ _)))
  refine ⟨max (((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) *
      (B₀ * 1 * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (b / 2)))) cG,
    min (min t₃ (b / 2)) tG, max (max (max ϱ₃ ϱG) ϱS) ϱe, min (min ε₃ εG) εe, ν₁, max M₁ 5,
    le_max_of_le_left hc₀, lt_min (lt_min ht₃ (half_pos hb)) htG,
    lt_min (lt_min hε₃ hεG) hεe,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hNg hk hMM hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hν hmarg F
      hF U ε hε hεε hU D hD Ωl hΩl π hπ σ hσ ↦ ?_⟩
  intro Q Ql K' Kg h e h' e' R C₀ w t ht htt
  have hL0 : 0 < L := NeZero.pos L
  have hM5 : 5 ≤ M := (le_max_right _ _).trans hMM
  have hM1 : M₁ ≤ M := (le_max_left _ _).trans hMM
  have hϱ₀ : max (max ϱ₃ ϱG) ϱS ≤ max (max (max ϱ₃ ϱG) ϱS) ϱe := le_max_left _ _
  have hϱ3 : ϱ₃ ≤ max (max (max ϱ₃ ϱG) ϱS) ϱe :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ₀
  have hϱG : ϱG ≤ max (max (max ϱ₃ ϱG) ϱS) ϱe :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ₀
  have hϱSS : ϱS ≤ ϱ := ((le_max_right _ _).trans hϱ₀).trans hϱ
  have hϱe : ϱe ≤ ϱ := (le_max_right _ _).trans hϱ
  have hε₀ : ε ≤ min ε₃ εG := hεε.trans (min_le_left _ _)
  have ht₀ : t ≤ min t₃ (b / 2) := htt.trans (min_le_left _ _)
  have hcond : 2 * Fintype.card ι * Real.log L ≤ b / 2 / 2 * (ϱ - 1) :=
    (two_mul_mul_le_div_two_mul_sub_one (half_pos hb) le_rfl hϱS).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hϱSS]) (by positivity))
  have hs : ∀ x : CornerIndex L k Ω univ κ,
      0 < Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) := fun x ↦
    Real.sqrt_pos.2 (pow_pos (layerScale_pos hL0 _) _)
  -- the identity as a piece: `C₀` in the weight `w_t`
  have hX1 : ∀ (β : D) (x : CornerIndex L k Ω univ κ), ∑ z : CornerIndex L k Ω univ κ,
      (if h β z ≠ 0 then Real.exp (b * layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 z.1.1) /
        (Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω z.1.1 ^ (Fintype.card ι + 4))) else 0) *
      ‖(1 : Matrix (CornerIndex L k Ω univ κ) (CornerIndex L k Ω univ κ) ℂ) x z‖ ≤ 1 := by
    intro β x
    rw [Finset.sum_eq_single x (fun z _ hz ↦ by rw [one_apply_ne' hz, norm_zero, mul_zero])
      (fun hx ↦ absurd (mem_univ x) hx), one_apply_eq, norm_one, mul_one]
    split_ifs
    · rw [layerDist_self (Nat.cast_nonneg L), mul_zero, Real.exp_zero]
      have h1 : (1 : ℝ) ≤ Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) :=
        Real.one_le_sqrt.2 (one_le_pow₀ (one_le_layerScale hL1 _))
      exact (div_le_one (mul_pos (hs x) (hs x))).2 (one_le_mul_of_one_le_of_one_le h1 h1)
    · exact zero_le_one
  have hC := HG N k M M₀ A ϱ Ω hΩ h0 hNg hM5 hMN hN hML hϱ13 (hϱG.trans hϱ) (hϱG.trans hA)
    (hϱG.trans hM') hM₀N hM₀M hM₀A hmarg F hF U ε hε (hε₀.trans (min_le_right _ _)) hU D hD Ωl
    hΩl π hπ b hb le_rfl hcond 1 (fun _ ↦ 1) zero_le_one hX1 t ht
    (ht₀.trans (min_le_right _ _))
  have hC0 : (weightedRowNorm (w t) C₀ : ℝ) ≤ ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) *
      (B₀ * 1 * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (b / 2))) := by
    have e1 : C₀ = ∑ β, (1 : Matrix (CornerIndex L k Ω univ κ) (CornerIndex L k Ω univ κ) ℂ) *
        cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) := by
      simp only [C₀, Matrix.one_mul]
    rw [e1]
    exact hC
  -- the remainder and the weight at the rate `t`
  have H3' := H3 N k M M₀ A ϱ Ω hΩ h0 hNg hk hM1 hMN hN hML hϱ13 (hϱ3.trans hϱ) (hϱ3.trans hA)
    (hϱ3.trans hM') hM₀N hM₀M hM₀A hν hmarg F hF U ε hε (hε₀.trans (min_le_left _ _)) hU D hD
    Ωl hΩl π hπ σ hσ
  have hRt : (weightedRowNorm (w t) R : ℝ) < 1 / 2 := H3'.1 t ht (ht₀.trans (min_le_left _ _))
  have hwm : ∀ x y z : CornerIndex L k Ω univ κ, w t x z ≤ w t x y * w t y z := fun x y z ↦
    toNNReal_div_mul_exp_le_mul (hs x) (hs y) (hs z).le ht
      (layerDist_triangle torus_connected (Nat.cast_nonneg L) _ _ _)
  refine ⟨hC0.trans (le_max_left _ _), fun n ↦ ?_, ?_⟩
  · -- the terms of the series
    have h1 := weightedRowNorm_mul_pow_le hwm C₀ R n
    calc (weightedRowNorm (w t) (C₀ * R ^ n) : ℝ) ≤
          weightedRowNorm (w t) C₀ * (weightedRowNorm (w t) R : ℝ) ^ n := by exact_mod_cast h1
      _ ≤ _ := mul_le_mul hC0 (pow_le_pow_left₀ (NNReal.coe_nonneg _) hRt.le n)
          (pow_nonneg (NNReal.coe_nonneg _) n) hc₀
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by norm_num) n)
  · -- the inverse, from Theorem 3.2 of the carrier
    have hK := (He N k Ω ϱ hΩ.isMultiscaleGeometry hNg hϱe
      (fun j hj hjk x hx y hy ↦ hΩ.separated_of_one_le j hj hjk x hx y hy) F hF U ε hε
      (hεε.trans (min_le_right _ _)) hU).2.2 t ht (htt.trans (min_le_right _ _))
    refine hK.trans ?_
    have h1 := le_max_right (((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) *
      (B₀ * 1 * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (b / 2)))) cG
    have h2 := hc₀.trans (le_max_left _ cG)
    linarith only [h1, h2]

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **The walk expansion of the series (3.96) with its bound, for every uniformly averaging frame
family** (T. Bałaban, CMP 99 (1985), 389, (3.96)–(3.99); the abstract form of
`Multiscale.exists_isUnit_and_hasSum_walkProd_cornerGreenSq_le_mul_exp_add`, weaker than the print
as that statement): if `Φ` is uniformly averaging at `(Ng, a, γ, ε₁, ϱ₁, C₀)` with `γ, ε₁ > 0`,
`C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then for `L ≥ 2`, `a > 0` there are the constants of the
carrier statement such that, under its hypotheses and `Ng ≤ L N`, for the coarse operator `K` of
the kernel of `Φ` at the represented field `ρ ∘ φ ∘ U`: `q < 1/2`, `K` is invertible,
`K⁻¹ = ∑_ω walkProd P T ω` over the walks of cubes, and the `w_t` bounds `c₀` on `∑ |P|`, `q` on
`∑ |T|` and `c₀ qⁿ` on the walks of length `n` hold. The carrier's proof, with the frame forms of
the majorant sums of (3.95), of (3.95) itself and of the cutoff sums. -/
theorem IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cornerGreenSq_le_mul_exp_add
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Ng : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L Ng φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ (c₀ t₀ ϱc ε₂ c₁ r₁ c₂ X r₂ c₃ : ℝ) (ν₁ M₁ : ℕ), 0 ≤ c₀ ∧ 0 < t₀ ∧ 0 < ε₂ ∧ 0 ≤ c₁ ∧
    0 < r₁ ∧ 0 ≤ c₂ ∧ 0 ≤ X ∧ 0 < r₂ ∧ 0 ≤ c₃ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → Ng ≤ L * N → 0 < k → M₁ ≤ M →
      M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱc ≤ ϱ → ϱc ≤ 2 * A → ϱc ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      ν₁ * L ^ k ≤ towerSize L N k →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
      ∀ (σ : ∀ β, {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωl β 0} ≃.
        {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}),
      (∀ β, σ β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Q := cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z)
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β)
      (fun b z ↦ Φ N k F U (layer k (Ωl β) b) z)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l))) (Ql β) a
    let Kg := fun β : D ↦ averageOn univ L k Ω Q *
      (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l)))
          (Ql β) a) *
        chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l)))
          (Ql β) a)) *
      (averageOn univ L k Ω Q)ᴴ
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    let h' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦
      coverCutoff L N k M Ω β.1.1 β.1.2 y.1.1
    let e' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
      fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1)))
      then (1 : ℝ) else 0
    let P := fun β : D ↦ cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)
    let T := fun β : D ↦ -((1 - cutoffDiagonal (e β)) *
          cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        cutoffDiagonal (e β) * (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a - Kg β) *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ))
    let w := fun (t : ℝ) (x y : CornerIndex L k Ω univ κ) ↦
      (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
        Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
        Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal
    let q := c₁ * Real.exp (-(r₁ * (((M : ℝ) - 1) / L))) +
      c₂ * (X / M + Real.exp (-(r₂ * (2 * (M : ℝ) / (5 * L) - 2)))) + c₃ * (L : ℝ) ^ 2 / M
    q < 1 / 2 ∧ IsUnit (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a) ∧
    HasSum (fun ω : (n : ℕ) × (Fin (n + 1) → D) ↦ walkProd P T ω.2)
      (Ring.inverse (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a)) ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      (weightedRowNorm (w t) (∑ β, (P β).map (‖·‖)) : ℝ) ≤ c₀ ∧
      (weightedRowNorm (w t) (∑ β, (T β).map (‖·‖)) : ℝ) ≤ q ∧
      ∀ n : ℕ, (weightedRowNorm (w t) (∑ ω : Fin (n + 1) → D, (walkProd P T ω).map (‖·‖)) :
        ℝ) ≤ c₀ * q ^ n := by
  obtain ⟨c₁, r₁, t₁, ϱa, εa, hc₁, hr₁, ht₁, hεa, Hs⟩ :=
    hΦ.exists_weightedRowNorm_sum_norm_one_sub_mul_chartInverse_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨c₂, X, r₂, t₂, ϱb, εb, ν₁, hc₂, hX, hr₂, ht₂, hεb, Hp⟩ :=
    hΦ.exists_weightedRowNorm_sum_norm_cornerGreenSq_sub_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨c₃, t₃, ϱc, εc, hc₃, ht₃, hεc, Hc⟩ :=
    hΦ.exists_weightedRowNorm_sum_norm_lie_cutoff_chartInverse_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨ϱd, εd, hεd, Hd⟩ :=
    hΦ.exists_cornerGreenSq_mul_sum_cutoff_chartInverse_eq hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨B₀, b, ϱG, εG, hB, hb, hεG, HG⟩ :=
    hΦ.exists_weightedRowNorm_sum_norm_mul_cutoff_chartInverse_le hγ hε₁ hC₀ hCρ hρ hL ha
  have hL0 : 0 < L := NeZero.pos L
  have hL1 : 1 ≤ L := by omega
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL0
  obtain ⟨M₁, hM₁⟩ := exists_forall_ge_mul_exp_add_lt_half (c₁ := c₁) (c₂ := c₂) (X := X)
    (c₃ := c₃) hr₁ hr₂ hLR
  obtain ⟨ϱS, hϱS⟩ : ∃ ϱS : ℝ,
      ϱS = 2 + 4 * ((Fintype.card ι : ℝ) * Real.log L) / (b / 2) + 0 := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀d⟩ : ∃ c₀ : ℝ, c₀ = ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) *
      (B₀ * 1 * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (b / 2))) := ⟨_, rfl⟩
  have hc₀ : 0 ≤ c₀ := by
    rw [hc₀d]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hB zero_le_one)
      (mul_nonneg (Nat.cast_nonneg _) (layerSumConst_nonneg _ _ _)))
  obtain ⟨t₀, ht₀d⟩ : ∃ t₀ : ℝ, t₀ = min (min (min t₁ t₂) t₃) (b / 2) := ⟨_, rfl⟩
  obtain ⟨ϱ₁, hϱ₁d⟩ : ∃ ϱ₁ : ℝ, ϱ₁ = max (max (max ϱa ϱb) (max ϱc ϱd)) (max ϱG ϱS) :=
    ⟨_, rfl⟩
  obtain ⟨ε₁, hε₁d⟩ : ∃ ε₁ : ℝ, ε₁ = min (min (min εa εb) (min εc εd)) εG := ⟨_, rfl⟩
  have ht₀0 : 0 < t₀ := by
    rw [ht₀d]
    exact lt_min (lt_min (lt_min ht₁ ht₂) ht₃) (half_pos hb)
  have hε₁0 : 0 < ε₁ := by
    rw [hε₁d]
    exact lt_min (lt_min (lt_min hεa hεb) (lt_min hεc hεd)) hεG
  refine ⟨c₀, t₀, ϱ₁, ε₁, c₁, r₁, c₂, X, r₂, c₃, ν₁, max M₁ 5, hc₀, ht₀0, hε₁0, hc₁, hr₁, hc₂,
    hX, hr₂, hc₃,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hNg hk hMM hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hν hmarg F
      hF U ε hε hεε hU D hD Ωl hΩl π hπ σ hσ ↦ ?_⟩
  intro Q Ql K' Kg h e h' e' P T w q
  have hM5 : 5 ≤ M := (le_max_right _ _).trans hMM
  have hM1 : M₁ ≤ M := (le_max_left _ _).trans hMM
  -- the regime constants
  have ht₀1 : t₀ ≤ t₁ := by
    rw [ht₀d]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht₀2 : t₀ ≤ t₂ := by
    rw [ht₀d]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht₀3 : t₀ ≤ t₃ := by
    rw [ht₀d]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have ht₀b : t₀ ≤ b / 2 := by
    rw [ht₀d]
    exact min_le_right _ _
  have hϱa : ϱa ≤ ϱ₁ := by
    rw [hϱ₁d]
    exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hϱb : ϱb ≤ ϱ₁ := by
    rw [hϱ₁d]
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hϱc : ϱc ≤ ϱ₁ := by
    rw [hϱ₁d]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hϱd : ϱd ≤ ϱ₁ := by
    rw [hϱ₁d]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hϱG : ϱG ≤ ϱ₁ := by
    rw [hϱ₁d]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hϱSS : ϱS ≤ ϱ := by
    refine le_trans ?_ hϱ
    rw [hϱ₁d]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hεa' : ε ≤ εa := hεε.trans (by
    rw [hε₁d]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hεb' : ε ≤ εb := hεε.trans (by
    rw [hε₁d]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hεc' : ε ≤ εc := hεε.trans (by
    rw [hε₁d]
    exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεd' : ε ≤ εd := hεε.trans (by
    rw [hε₁d]
    exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hεG' : ε ≤ εG := hεε.trans (by
    rw [hε₁d]
    exact min_le_right _ _)
  have hLR1 : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have hϱ0 : (0 : ℝ) ≤ ϱ := le_trans (by positivity) hϱ13.le
  have hϱ8 : (8 * Fintype.card ι * M : ℝ) ≤ ϱ * L := by
    have h1 : (0 : ℝ) ≤ Fintype.card ι * M := by positivity
    have h2 : (Fintype.card ι * M : ℝ) ≤ Fintype.card ι * M * L := le_mul_of_one_le_right h1 hLR1
    have h4 : ϱ ≤ ϱ * L := le_mul_of_one_le_right hϱ0 hLR1
    linarith only [h1, h2, h4, hϱ13]
  have hcond : 2 * Fintype.card ι * Real.log L ≤ b / 2 / 2 * (ϱ - 1) :=
    (two_mul_mul_le_div_two_mul_sub_one (half_pos hb) le_rfl hϱS).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hϱSS]) (by positivity))
  have hs : ∀ x : CornerIndex L k Ω univ κ,
      0 < Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) := fun x ↦
    Real.sqrt_pos.2 (pow_pos (layerScale_pos hL0 _) _)
  have hX1 : ∀ (β : D) (x : CornerIndex L k Ω univ κ), ∑ z : CornerIndex L k Ω univ κ,
      (if h β z ≠ 0 then Real.exp (b * layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 z.1.1) /
        (Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω z.1.1 ^ (Fintype.card ι + 4))) else 0) *
      ‖(1 : Matrix (CornerIndex L k Ω univ κ) (CornerIndex L k Ω univ κ) ℂ) x z‖ ≤ 1 := by
    intro β x
    rw [Finset.sum_eq_single x (fun z _ hz ↦ by rw [one_apply_ne' hz, norm_zero, mul_zero])
      (fun hx ↦ absurd (mem_univ x) hx), one_apply_eq, norm_one, mul_one]
    split_ifs
    · rw [layerDist_self (Nat.cast_nonneg L), mul_zero, Real.exp_zero]
      have h1 : (1 : ℝ) ≤ Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) :=
        Real.one_le_sqrt.2 (one_le_pow₀ (one_le_layerScale hL1 _))
      exact (div_le_one (mul_pos (hs x) (hs x))).2 (one_le_mul_of_one_le_of_one_le h1 h1)
    · exact zero_le_one
  -- the majorant of `P`: `C₀` at the identity pieces
  have hPt : ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      (weightedRowNorm (w t) (∑ β, (P β).map (‖·‖)) : ℝ) ≤ c₀ := by
    intro t ht htt
    have hC := HG N k M M₀ A ϱ Ω hΩ h0 hNg hM5 hMN hN hML hϱ13 (hϱG.trans hϱ) (hϱG.trans hA)
      (hϱG.trans hM') hM₀N hM₀M hM₀A hmarg F hF U ε hε hεG' hU D hD Ωl hΩl π hπ b hb le_rfl
      hcond 1 (fun _ ↦ 1) zero_le_one hX1 t ht (htt.trans ht₀b)
    have e1 : ∑ β, (P β).map (‖·‖) = ∑ β, ((1 : Matrix (CornerIndex L k Ω univ κ)
        (CornerIndex L k Ω univ κ) ℂ) * cutoffDiagonal (h β) * chartInverse (π β) (K' β) *
          cutoffDiagonal (h β)).map (‖·‖) := by
      simp only [P, Matrix.one_mul]
    rw [e1]
    exact hC.trans (le_of_eq hc₀d.symm)
  -- the majorant of `T`: the three sums of (3.95) in majorant form
  have hgen : ∀ (w₀ : CornerIndex L k Ω univ κ → CornerIndex L k Ω univ κ → ℝ≥0)
      (A₁ A₂ A₃ : D → Matrix (CornerIndex L k Ω univ κ) (CornerIndex L k Ω univ κ) ℂ),
      (weightedRowNorm w₀ (∑ β, (-(A₁ β + A₂ β + A₃ β)).map (‖·‖)) : ℝ) ≤
        weightedRowNorm w₀ (∑ β, (A₁ β).map (‖·‖)) + weightedRowNorm w₀ (∑ β, (A₂ β).map (‖·‖)) +
          weightedRowNorm w₀ (∑ β, (A₃ β).map (‖·‖)) := fun w₀ A₁ A₂ A₃ ↦ by
    have e1 : ∑ β, (-(A₁ β + A₂ β + A₃ β)).map (‖·‖) = ∑ β, (A₁ β + A₂ β + A₃ β).map (‖·‖) :=
      Finset.sum_congr rfl fun β _ ↦ by
        ext x y
        simp only [map_apply, Matrix.neg_apply, norm_neg]
    rw [e1]
    exact_mod_cast (weightedRowNorm_sum_map_norm_add_le (fun β ↦ A₁ β + A₂ β) A₃).trans
      (add_le_add (weightedRowNorm_sum_map_norm_add_le A₁ A₂) le_rfl)
  have hqh : q < 1 / 2 := hM₁ M hM1
  have hTt : ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      (weightedRowNorm (w t) (∑ β, (T β).map (‖·‖)) : ℝ) ≤ q := by
    intro t ht htt
    have h1 := Hs N k M M₀ A ϱ Ω hΩ h0 hNg hM5 hMN hN hML hϱ13 (hϱa.trans hϱ) (hϱa.trans hA)
      (hϱa.trans hM') hM₀N hM₀M hM₀A hmarg F hF U ε hε hεa' hU D hD Ωl hΩl π hπ t ht
      (htt.trans ht₀1)
    have h2 := Hp N k M M₀ A ϱ Ω hΩ h0 hNg hk hM5 hMN hN hML hϱ13 (hϱb.trans hϱ) (hϱb.trans hA)
      (hϱb.trans hM') hM₀N hM₀M hM₀A hν hmarg F hF U ε hε hεb' hU D hD Ωl hΩl π hπ σ hσ t ht
      (htt.trans ht₀2)
    have h3 := Hc N k M M₀ A ϱ Ω hΩ h0 hNg hM5 hMN hN hML hϱ13 (hϱc.trans hϱ) (hϱc.trans hA)
      (hϱc.trans hM') hM₀N hM₀M hM₀A hmarg F hF U ε hε hεc' hU D hD Ωl hΩl π hπ t ht
      (htt.trans ht₀3)
    exact (hgen _ _ _ _).trans (add_le_add (add_le_add h1 h2) h3)
  -- (3.95): `K ∑ P = 1 - ∑ T`
  have hid := (Hd N k M M₀ A ϱ Ω hΩ h0 hNg (by omega) hMN hN hϱ8 (hϱd.trans hϱ)
    (hϱd.trans hA)
 (hϱd.trans hM') hM₀N hM₀M hM₀A hmarg F hF U ε hε hεd' hU D hD Ωl hΩl π hπ σ hσ).2
  have has : cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a * ∑ β, P β = 1 - ∑ β, T β := by
    refine hid.trans ?_
    simp only [T, Q, Ql, K', Kg, h, e, h', e', Finset.sum_neg_distrib, Finset.sum_add_distrib,
      sub_neg_eq_add]
    abel
  -- the weights
  have hwm : ∀ t : ℝ, 0 ≤ t → ∀ x y z : CornerIndex L k Ω univ κ,
      w t x z ≤ w t x y * w t y z := fun t ht x y z ↦
    toNNReal_div_mul_exp_le_mul (hs x) (hs y) (hs z).le ht
      (layerDist_triangle torus_connected (Nat.cast_nonneg L) _ _ _)
  have hw0 : ∀ x y : CornerIndex L k Ω univ κ, w 0 x y ≠ 0 := fun x y ↦
    (Real.toNNReal_pos.2 (mul_pos (div_pos (hs y) (hs x)) (Real.exp_pos _))).ne'
  -- the walk expansion
  have hq : weightedRowNorm (w 0) (∑ β, (T β).map (‖·‖)) < 1 := by
    have := hTt 0 le_rfl ht₀0.le
    exact_mod_cast (this.trans_lt hqh).trans (by norm_num : (1 / 2 : ℝ) < 1)
  have hwalk := isUnit_and_hasSum_walkProd_of_weightedRowNorm hw0 (hwm 0 le_rfl) has le_rfl
    le_rfl hq
  refine ⟨hqh, hwalk.1, hwalk.2.1, fun t ht htt ↦ ⟨hPt t ht htt, hTt t ht htt, fun n ↦ ?_⟩⟩
  have h1 := weightedRowNorm_sum_map_norm_walkProd_le (hwm t ht) P T n
  have hP' := hPt t ht htt
  have hT' := hTt t ht htt
  calc (weightedRowNorm (w t) (∑ ω : Fin (n + 1) → D, (walkProd P T ω).map (‖·‖)) : ℝ)
      ≤ weightedRowNorm (w t) (∑ β, (P β).map (‖·‖)) *
          (weightedRowNorm (w t) (∑ β, (T β).map (‖·‖)) : ℝ) ^ n := by exact_mod_cast h1
    _ ≤ c₀ * q ^ n := mul_le_mul hP' (pow_le_pow_left₀ (NNReal.coe_nonneg _) hT' n)
        (pow_nonneg (NNReal.coe_nonneg _) n) hc₀

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **The walk series (3.98) and the bound (3.99), in the weaker forms of the carrier, for every
uniformly averaging frame family** (T. Bałaban, CMP 99 (1985), 389, (3.98)–(3.99); the abstract
form of `Multiscale.exists_isUnit_and_hasSum_walkProd_cornerGreenSq`): if `Φ` is uniformly
averaging at `(Ng, a, γ, ε₁, ϱ₁, C₀)` with `γ, ε₁ > 0`, `C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`,
then for `L ≥ 2`, `a > 0` there are `c₀ ≥ 0`, `t₀ > 0`, a separation `ϱc`, `ε₂ > 0`, `ν₁` and
`M₁` such that, under the hypotheses of the carrier statement and `Ng ≤ L N`, for the coarse
operator `K` of the kernel of `Φ` at the represented field `ρ ∘ φ ∘ U`: `K` is invertible,
`K⁻¹ = ∑_ω walkProd P T ω`, and in `w_t` the bounds `c₀` on `∑ |P|`, `1/2` on `∑ |T|` and
`c₀ 2⁻ⁿ` on the walks of length `n` hold. From
`IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cornerGreenSq_le_mul_exp_add`. -/
theorem IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cornerGreenSq
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Ng : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L Ng φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ (c₀ t₀ ϱc ε₂ : ℝ) (ν₁ M₁ : ℕ), 0 ≤ c₀ ∧ 0 < t₀ ∧ 0 < ε₂ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → Ng ≤ L * N → 0 < k → M₁ ≤ M →
      M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱc ≤ ϱ → ϱc ≤ 2 * A → ϱc ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      ν₁ * L ^ k ≤ towerSize L N k →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
      ∀ (σ : ∀ β, {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωl β 0} ≃.
        {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}),
      (∀ β, σ β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Q := cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z)
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β)
      (fun b z ↦ Φ N k F U (layer k (Ωl β) b) z)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l))) (Ql β) a
    let Kg := fun β : D ↦ averageOn univ L k Ω Q *
      (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l)))
          (Ql β) a) *
        chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l)))
          (Ql β) a)) *
      (averageOn univ L k Ω Q)ᴴ
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    let h' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦
      coverCutoff L N k M Ω β.1.1 β.1.2 y.1.1
    let e' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
      fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1)))
      then (1 : ℝ) else 0
    let P := fun β : D ↦ cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)
    let T := fun β : D ↦ -((1 - cutoffDiagonal (e β)) *
          cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        cutoffDiagonal (e β) * (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a - Kg β) *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ))
    let w := fun (t : ℝ) (x y : CornerIndex L k Ω univ κ) ↦
      (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
        Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
        Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal
    IsUnit (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a) ∧
    HasSum (fun ω : (n : ℕ) × (Fin (n + 1) → D) ↦ walkProd P T ω.2)
      (Ring.inverse (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a)) ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      (weightedRowNorm (w t) (∑ β, (P β).map (‖·‖)) : ℝ) ≤ c₀ ∧
      (weightedRowNorm (w t) (∑ β, (T β).map (‖·‖)) : ℝ) < 1 / 2 ∧
      ∀ n : ℕ, (weightedRowNorm (w t) (∑ ω : Fin (n + 1) → D, (walkProd P T ω).map (‖·‖)) :
        ℝ) ≤ c₀ * (1 / 2) ^ n := by
  obtain ⟨c₀', t₀, ϱc, ε₂, c₁, r₁, c₂, X, r₂, c₃, ν₁, M₁, hc₀', ht₀, hε₂, -, -, -, -, -, -, H⟩ :=
    hΦ.exists_isUnit_hasSum_walkProd_cornerGreenSq_le_mul_exp_add hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨c₀', t₀, ϱc, ε₂, ν₁, M₁, hc₀', ht₀, hε₂,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hNg hk hMM hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hν hmarg F
      hF U ε hε hεε hU D hD Ωl hΩl π hπ σ hσ ↦ ?_⟩
  intro Q Ql K' Kg h e h' e' P T w
  obtain ⟨hq, hu, hs, hb⟩ := H N k M M₀ A ϱ Ω hΩ h0 hNg hk hMM hMN hN hML hϱ13 hϱ hA hM' hM₀N
    hM₀M hM₀A hν hmarg F hF U ε hε hεε hU D hD Ωl hΩl π hπ σ hσ
  refine ⟨hu, hs, fun t ht htt ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hb t ht htt
  exact ⟨h1, h2.trans_lt hq, fun n ↦ (h3 n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ((NNReal.coe_nonneg _).trans h2) hq.le n) hc₀')⟩

/-- The carrier's `Multiscale.exists_isUnit_and_weightedRowNorm_ringInverse_cornerGreenSq_le` (its
statement verbatim, by `type_of%`) at the (0.4) instance. -/
example :
    type_of% @Multiscale.exists_isUnit_and_weightedRowNorm_ringInverse_cornerGreenSq_le := by
  intro ι _ _ κ _ _ _ L _ hL a ha
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  have hC₀ : (0 : ℝ) ≤ 1 * gaugeAverageConst (Fintype.card ι) * L ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (by unfold gaugeAverageConst; positivity)) (by positivity)
  obtain ⟨c, t₀, ϱc, ε₂, h0, h1, h2, H⟩ :=
    hΦ.exists_isUnit_weightedRowNorm_ringInverse_cornerGreenSq_le hγ hε₁ hC₀ zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  exact ⟨c, t₀, ϱc, ε₂, h0, h1, h2, fun N k _ Ω ϱ hgeom hϱ hsep F hF U ε hε hεε hU ↦
    H N k Ω ϱ hgeom (Nat.zero_le _) hϱ hsep F hF U ε hε hεε hU⟩

/-- The carrier's `Multiscale.exists_weightedRowNorm_sum_map_norm_mul_coverCutoff_chartInverse_le`
(its statement verbatim, by `type_of%`) at the (0.4) instance. -/
example :
    type_of% @Multiscale.exists_weightedRowNorm_sum_map_norm_mul_coverCutoff_chartInverse_le := by
  intro ι _ _ κ _ _ _ L _ hL a ha
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  have hC₀ : (0 : ℝ) ≤ 1 * gaugeAverageConst (Fintype.card ι) * L ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (by unfold gaugeAverageConst; positivity)) (by positivity)
  obtain ⟨B₀, b, ϱc, ε₂, h0, h1, h2, H⟩ :=
    hΦ.exists_weightedRowNorm_sum_norm_mul_cutoff_chartInverse_le hγ hε₁ hC₀ zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  exact ⟨B₀, b, ϱc, ε₂, h0, h1, h2, fun N k M M₀ A _ ϱ Ω hΩ h0 ↦ H N k M M₀ A ϱ Ω hΩ h0
    (Nat.zero_le _)⟩

/-- The carrier's `Multiscale.exists_weightedRowNorm_sum_mul_coverCutoff_chartInverse_le` (its
statement verbatim, by `type_of%`) at the (0.4) instance. -/
example : type_of% @Multiscale.exists_weightedRowNorm_sum_mul_coverCutoff_chartInverse_le := by
  intro ι _ _ κ _ _ _ L _ hL a ha
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  have hC₀ : (0 : ℝ) ≤ 1 * gaugeAverageConst (Fintype.card ι) * L ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (by unfold gaugeAverageConst; positivity)) (by positivity)
  obtain ⟨B₀, b, ϱc, ε₂, h0, h1, h2, H⟩ :=
    hΦ.exists_weightedRowNorm_sum_mul_cutoff_chartInverse_le hγ hε₁ hC₀ zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  exact ⟨B₀, b, ϱc, ε₂, h0, h1, h2, fun N k M M₀ A _ ϱ Ω hΩ h0 ↦ H N k M M₀ A ϱ Ω hΩ h0
    (Nat.zero_le _)⟩

/-- The carrier's `Multiscale.lie_cutoffDiagonal_multiscaleOperator_eq_of_layer_eq` (its statement
verbatim, by `type_of%`) at the frame `contourFrame` of the (0.4) instance. -/
example : type_of% @Multiscale.lie_cutoffDiagonal_multiscaleOperator_eq_of_layer_eq := by
  intro ι _ _ κ _ _ L N K k _ _ Ω Ω' hgeom hgeom' F U a χ hlay
  have h := Multiscale.lie_cutoffDiagonal_multiscaleOperator_frame_eq_of_layer_eq hgeom hgeom'
    (fun j z ↦ contourFrame (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) L N K F U j z) U a hlay
  exact h

/-- The carrier's `Multiscale.weightedRowNorm_exp_lie_chartInverse_le_of_layer_eq` (its statement
verbatim, by `type_of%`) at the frame `contourFrame` of the (0.4) instance. -/
example : type_of% @Multiscale.weightedRowNorm_exp_lie_chartInverse_le_of_layer_eq := by
  intro ι _ _ κ _ _ L N K k _ _ Ω Ωc hgeom hgeom' hsub F U a t B ht χ hlay σ hσ h
  have h' := Multiscale.weightedRowNorm_exp_lie_chartInverse_frame_le_of_layer_eq hgeom hgeom' hsub
    (fun j z ↦ contourFrame (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) L N K F U j z) U a
    (B := B) ht hlay σ hσ
  exact h' h

/-- The carrier's `Multiscale.exists_weightedRowNorm_exp_coverBump_pieces_le` (its statement
verbatim, by `type_of%`) at the (0.4) instance. -/
example : type_of% @Multiscale.exists_weightedRowNorm_exp_coverBump_pieces_le := by
  intro ι _ _ κ _ _ _ L _ hL a ha
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  have hC₀ : (0 : ℝ) ≤ 1 * gaugeAverageConst (Fintype.card ι) * L ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (by unfold gaugeAverageConst; positivity)) (by positivity)
  obtain ⟨B₁, B₂, C₁, C₂, t₀, ϱc, ε₂, ν₁, h0, h1, h2, h3, h4, h5, H⟩ :=
    hΦ.exists_weightedRowNorm_exp_coverBump_pieces_le hγ hε₁ hC₀ zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  exact ⟨B₁, B₂, C₁, C₂, t₀, ϱc, ε₂, ν₁, h0, h1, h2, h3, h4, h5,
    fun N k M M₀ A _ ϱ Ω hΩ h0 ↦ H N k M M₀ A ϱ Ω hΩ h0 (Nat.zero_le _)⟩

/-- The carrier's `Multiscale.exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le` (its
statement verbatim, by `type_of%`) at the (0.4) instance. -/
example : type_of% @Multiscale.exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le := by
  intro ι _ _ κ _ _ _ L _ hL a ha
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  have hC₀ : (0 : ℝ) ≤ 1 * gaugeAverageConst (Fintype.card ι) * L ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (by unfold gaugeAverageConst; positivity)) (by positivity)
  obtain ⟨B₀, X, t₀, ϱc, ε₂, ν₁, h0, h1, h2, h3, H⟩ :=
    hΦ.exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le hγ hε₁ hC₀ zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  exact ⟨B₀, X, t₀, ϱc, ε₂, ν₁, h0, h1, h2, h3, fun N k M M₀ A _ ϱ Ω hΩ h0 ↦ H N k M M₀ A ϱ Ω hΩ h0
    (Nat.zero_le _)⟩

/-- The carrier's `Multiscale.exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le` (its
statement verbatim, by `type_of%`) at the (0.4) instance. -/
example : type_of% @Multiscale.exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le := by
  intro ι _ _ κ _ _ _ L _ hL a ha
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  have hC₀ : (0 : ℝ) ≤ 1 * gaugeAverageConst (Fintype.card ι) * L ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (by unfold gaugeAverageConst; positivity)) (by positivity)
  obtain ⟨B₀, X, r, t₀, ϱc, ε₂, ν₁, h0, h1, h2, h3, h4, H⟩ :=
    hΦ.exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le hγ hε₁ hC₀ zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  exact ⟨B₀, X, r, t₀, ϱc, ε₂, ν₁, h0, h1, h2, h3, h4,
    fun N k M M₀ A _ ϱ Ω hΩ h0 ↦ H N k M M₀ A ϱ Ω hΩ h0 (Nat.zero_le _)⟩

/-- The carrier's `Multiscale.exists_weightedRowNorm_sum_map_norm_cornerGreenSq_sub_le` (its
statement verbatim, by `type_of%`) at the (0.4) instance. -/
example : type_of% @Multiscale.exists_weightedRowNorm_sum_map_norm_cornerGreenSq_sub_le := by
  intro ι _ _ κ _ _ _ L _ hL a ha
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  have hC₀ : (0 : ℝ) ≤ 1 * gaugeAverageConst (Fintype.card ι) * L ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (by unfold gaugeAverageConst; positivity)) (by positivity)
  obtain ⟨c₁, X, r₁, t₀, ϱc, ε₂, ν₁, h0, h1, h2, h3, h4, H⟩ :=
    hΦ.exists_weightedRowNorm_sum_norm_cornerGreenSq_sub_le hγ hε₁ hC₀ zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  exact ⟨c₁, X, r₁, t₀, ϱc, ε₂, ν₁, h0, h1, h2, h3, h4,
    fun N k M M₀ A _ ϱ Ω hΩ h0 ↦ H N k M M₀ A ϱ Ω hΩ h0 (Nat.zero_le _)⟩

/-- The carrier's `Multiscale.exists_weightedRowNorm_sum_cutoffDiagonal_cornerGreenSq_sub_le` (its
statement verbatim, by `type_of%`) at the (0.4) instance. -/
example : type_of% @Multiscale.exists_weightedRowNorm_sum_cutoffDiagonal_cornerGreenSq_sub_le := by
  intro ι _ _ κ _ _ _ L _ hL a ha
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  have hC₀ : (0 : ℝ) ≤ 1 * gaugeAverageConst (Fintype.card ι) * L ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (by unfold gaugeAverageConst; positivity)) (by positivity)
  obtain ⟨c₁, X, r₁, t₀, ϱc, ε₂, ν₁, h0, h1, h2, h3, h4, H⟩ :=
    hΦ.exists_weightedRowNorm_sum_cutoff_cornerGreenSq_sub_le hγ hε₁ hC₀ zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  exact ⟨c₁, X, r₁, t₀, ϱc, ε₂, ν₁, h0, h1, h2, h3, h4,
    fun N k M M₀ A _ ϱ Ω hΩ h0 ↦ H N k M M₀ A ϱ Ω hΩ h0 (Nat.zero_le _)⟩

/-- The carrier's `Multiscale.exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq` (its
statement verbatim, by `type_of%`) at the (0.4) instance. -/
example : type_of% @Multiscale.exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq := by
  intro ι _ _ κ _ _ _ L _ hL a ha
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  have hC₀ : (0 : ℝ) ≤ 1 * gaugeAverageConst (Fintype.card ι) * L ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (by unfold gaugeAverageConst; positivity)) (by positivity)
  obtain ⟨t₀, ϱc, ε₂, ν₁, M₁, h0, h1, H⟩ :=
    hΦ.exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq hγ hε₁ hC₀ zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  exact ⟨t₀, ϱc, ε₂, ν₁, M₁, h0, h1, fun N k M M₀ A _ ϱ Ω hΩ h0 ↦ H N k M M₀ A ϱ Ω hΩ h0
    (Nat.zero_le _)⟩

/-- The carrier's `Multiscale.exists_weightedRowNorm_ringInverse_cornerGreenSq_le` (its statement
verbatim, by `type_of%`) at the (0.4) instance. -/
example : type_of% @Multiscale.exists_weightedRowNorm_ringInverse_cornerGreenSq_le := by
  intro ι _ _ κ _ _ _ L _ hL a ha
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  have hC₀ : (0 : ℝ) ≤ 1 * gaugeAverageConst (Fintype.card ι) * L ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (by unfold gaugeAverageConst; positivity)) (by positivity)
  obtain ⟨c₀, t₀, ϱc, ε₂, ν₁, M₁, h0, h1, h2, H⟩ :=
    hΦ.exists_weightedRowNorm_ringInverse_cornerGreenSq_le hγ hε₁ hC₀ zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  exact ⟨c₀, t₀, ϱc, ε₂, ν₁, M₁, h0, h1, h2, fun N k M M₀ A _ ϱ Ω hΩ h0 ↦ H N k M M₀ A ϱ Ω hΩ h0
    (Nat.zero_le _)⟩

/-- The carrier's `Multiscale.exists_isUnit_and_hasSum_walkProd_cornerGreenSq_le_mul_exp_add` (its
statement verbatim, by `type_of%`) at the (0.4) instance. -/
example : type_of% @Multiscale.exists_isUnit_and_hasSum_walkProd_cornerGreenSq_le_mul_exp_add := by
  intro ι _ _ κ _ _ _ L _ hL a ha
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  have hC₀ : (0 : ℝ) ≤ 1 * gaugeAverageConst (Fintype.card ι) * L ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (by unfold gaugeAverageConst; positivity)) (by positivity)
  obtain ⟨c₀, t₀, ϱc, ε₂, c₁, r₁, c₂, X, r₂, c₃, ν₁, M₁, h0, h1, h2, h3, h4, h5, h6, h7, h8, H⟩ :=
    hΦ.exists_isUnit_hasSum_walkProd_cornerGreenSq_le_mul_exp_add hγ hε₁ hC₀ zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  exact ⟨c₀, t₀, ϱc, ε₂, c₁, r₁, c₂, X, r₂, c₃, ν₁, M₁, h0, h1, h2, h3, h4, h5, h6, h7, h8,
    fun N k M M₀ A _ ϱ Ω hΩ h0 ↦ H N k M M₀ A ϱ Ω hΩ h0 (Nat.zero_le _)⟩

/-- The carrier's `Multiscale.exists_isUnit_and_hasSum_walkProd_cornerGreenSq` (its statement
verbatim, by `type_of%`) at the (0.4) instance. -/
example : type_of% @Multiscale.exists_isUnit_and_hasSum_walkProd_cornerGreenSq := by
  intro ι _ _ κ _ _ _ L _ hL a ha
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  have hC₀ : (0 : ℝ) ≤ 1 * gaugeAverageConst (Fintype.card ι) * L ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (by unfold gaugeAverageConst; positivity)) (by positivity)
  obtain ⟨c₀, t₀, ϱc, ε₂, ν₁, M₁, h0, h1, h2, H⟩ :=
    hΦ.exists_isUnit_hasSum_walkProd_cornerGreenSq hγ hε₁ hC₀ zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  exact ⟨c₀, t₀, ϱc, ε₂, ν₁, M₁, h0, h1, h2, fun N k M M₀ A _ ϱ Ω hΩ h0 ↦ H N k M M₀ A ϱ Ω hΩ h0
    (Nat.zero_le _)⟩

end LatticeGauge

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_isUnit_weightedRowNorm_ringInverse_cornerGreenSq_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_isUnit_weightedRowNorm_ringInverse_cornerGreenSq_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_mul_cutoff_chartInverse_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_mul_cutoff_chartInverse_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_sum_mul_cutoff_chartInverse_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_sum_mul_cutoff_chartInverse_le

/-- info:
'LatticeGauge.Multiscale.lie_cutoffDiagonal_multiscaleOperator_frame_eq_of_layer_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.lie_cutoffDiagonal_multiscaleOperator_frame_eq_of_layer_eq

/-- info:
'LatticeGauge.Multiscale.weightedRowNorm_exp_lie_chartInverse_frame_le_of_layer_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.weightedRowNorm_exp_lie_chartInverse_frame_le_of_layer_eq

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_exp_coverBump_pieces_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_exp_coverBump_pieces_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_cutoffDiagonal_mul_sq_sub_mul_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_sum_ite_mul_norm_cutoffDiagonal_cornerGreenSq_sub_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_cornerGreenSq_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_cornerGreenSq_sub_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_sum_cutoff_cornerGreenSq_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_sum_cutoff_cornerGreenSq_sub_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_lt_and_isUnit_and_hasSum_cornerGreenSq

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_ringInverse_cornerGreenSq_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_ringInverse_cornerGreenSq_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cornerGreenSq_le_mul_exp_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cornerGreenSq_le_mul_exp_add

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cornerGreenSq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_isUnit_hasSum_walkProd_cornerGreenSq
