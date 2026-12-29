/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementInverseWitness
public import GibbsMeasure.Model.LatticeGauge.BlockSumStepRightInverse
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowGreenPointwise
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerCurved
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerGradient
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledGreen

/-!
# The rows of the print's averages are independent at a curved background

T. Bałaban, CMP 102 (1985), 277, (129), p. 297: `H₀ B = G Q* (Q G Q*)⁻¹ (L^j η)⁻¹ B` is the
minimum of the quadratic form `½ ⟨A', Δ_a A'⟩` on the constraint `(L^j η) Q A' = B`, with
`G = Δ_a⁻¹` and `Δ_a = Δ + D R D* + Q* a Q` (T. Bałaban, CMP 99 (1985), 389, (3.111), p. 417).
The formula needs `Q G Q*` invertible, i.e. the rows of the averages `Q` linearly independent.
The averages are the carrier's block-sum averages along the tower (`towerBlockSumAverage`, a
READING of `Q_j(U)` of CMP 99 (3.15)).

* `stepBlockSumAverage_stepFaceInverse_of_isUnit`: `Q^B(W) r_W B = B` for one step, on the rows
  where the diagonal blocks `D_c` are invertible, at every background;
* `towerBlockSumAverage_towerFaceInverse_of_rows`: the face right inverse along the tower
  `J_i = r_{K-1} ∘ ⋯ ∘ r_i` (`towerFaceInverse`) is a right inverse of the block-sum average
  `Q^B_i(U)` on the rows where the diagonal blocks `D_c` of every level are invertible:
  `Q^B(W) r_W = 1` at each step (`stepBlockSumAverage_apply`,
  `stepAverageDeriv_stepFaceInverse_of_isUnit`, `stepContourPotential_stepFaceInverse`), composed
  along the tower. No differentiability and no hypothesis off the rows is used.
* `blockCorner_eq_of_towerIndex_eq`, `blockCorner_eq_add_of_towerIndex_eq_add`: a fine site with
  the site of level `K - j` of a block corner `y`, or of its neighbour along `μ`, lies in the block
  of `y`, or of `y + L^j e_μ`;
* `towerBlockSumAverage_towerFaceInverse_apply_eq_zero_of_lt`: the rows of the bonds of a level
  `i` (CMP 99 (3.16)) do not read `J_{K-m}` of data on the bonds of a level `m > i`: its links have
  an end of layer `m`, the rows read links with both ends of layers at most `i`;
* `surjective_towerBlockSumAverage_levelBond`: at a background whose diagonal blocks are invertible
  at every level, the averages on the bonds of the levels are onto, by a triangular construction
  in the levels;
* `injective_vecMul_towerLevelLineSum_of_isUnit`: the same for the matrix `Qb` of the averages on
  the bonds of the levels in the coordinates of a basis: its rows are independent;
* `exists_isUnit_stepFaceBlock_levelFieldN`,
  `exists_injective_vecMul_towerLevelLineSum_of_plaquette`: the diagonal blocks of every level are
  invertible, hence the rows of `Qb` independent, at every background whose plaquettes are within
  `κ₁ L^{-2K}` of `1`, `κ₁` depending on `d`, `L`, `A` only.

* `exists_isLeast_constrainedMinimizer_gaugeComplementHessian_of_plaquette`: **CMP 102 (129) at
  the print's objects** (each a READING, as in
  `exists_gaugeComplementHessian_premises_of_plaquette`): at every background with plaquettes
  within `ε₁ L^{-2K}` of `1`, `Δ_a` is positive definite, the rows of `Qb` are independent,
  `Qb (1 - H₀ Qb) = 0` ((131)), `H₀ B'` is the unique minimiser of `⟨x, Δ_a x⟩` on `{Qb x = B'}`
  with the value `⟨B', (Qb G Qb*)⁻¹ B'⟩` ((129)), and `⟨δ, Δ_a H₀ B'⟩ = 0` for `Qb δ = 0` (the
  sentence after (130));
* `exists_injective_vecMul_towerLevelLineSum_of_layerScale`,
  `exists_isLeast_constrainedMinimizer_gaugeComplementHessian_of_layerScale`: the same at the
  LAYERED plaquette bound `ε₁ ℓ(p)⁻²` (the layered form of CMP 99 (3.35), the plaquettes only),
  for a separated geometry and `N ≥ ν₀`: the rows of `Qb` are independent because `Qb` has a
  right inverse (`exists_towerLevelLineSum_mul_eq_one_of_plaquette`), and (129), (131) hold;
  `constrainedMinimizer_gaugeComplementHessian_layerScale_curved_witness`: at a curved background
  of every depth (constant domains);
* `constrainedMinimizer_gaugeComplementHessian_witness`: THE JOINT WITNESS at the `2 × 2` matrices,
  depth one, the block of the origin, a background equal to `g ≠ 1` on the link `(0, μ₀)` (inside
  the first block of the bond `(1, 0, μ₀)`) and to `1` elsewhere, its plaquette at the origin `g`.

* `IsUniformAveragingFrame.exists_laplacian_inv_add_le_of_rows`: entries 1, 2 and 4 of CMP 99
  (3.42) (value, covariant gradient and `Δ_U G`) for the operator `G⁻¹(Q) + E` of a class of
  rows and a Hermitian local part in the sup form (REDUCTION to the hypotheses on the rows and on
  `E` and the regime; the print states entry 4 for `G₀` only, pp. 421–422);
  `exists_laplacian_inv_add_le_of_rows_contourFrame_const_univ`: its hypotheses hold jointly at
  the print's frame, the constant domains, the trivial field, `Q(1)` and `E = 0`.

* `norm_euclideanField_rowMean_conjTranspose_mulVec_le`, `norm_le_of_cells_of_bondOn`,
  `norm_le_of_constrainedMinimizer_mul_mulVec_of_rowBounds`,
  `norm_euclideanField_componentwiseLaplacian_mulVec_le_of_decay`: at one geometry, the columns of
  `Q_meanᴴ` for a class of rows, the cell summation of any additive read-out, the convolution with
  the blocks of the coarse inverse for any rows, and the covariant Laplacian of each component from
  `Δ₁(U)` and the value (the Weitzenböck formula);
* `norm_componentwiseLaplacian_constrainedMinimizer_mul_mulVec_le`: **the localised kernel of CMP
  102 (130) at one geometry** (REDUCTION to the cell bounds of `T⁻¹`, entries 1 and 4 of CMP 99
  (3.42), and the blocks of the coarse inverse, CMP 99 (3.132); in the density normalisation
  `H m`): the covariant Laplacian of each component of `H m g` has the weight `ℓ(x)⁻² m_c^{-d}`
  and decays in the layer distance to the anchor of `c`.
* `exists_norm_laplacian_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le`: **CMP 102 (130)
  at the print's objects, with the rate and the constant chosen before the volume**: the previous
  item at the outputs of the class theorems for `T⁻¹` (entries 1 and 4 of CMP 99 (3.42)) and for
  the blocks of the coarse inverse (CMP 99 (3.132)) at the contour frame of the adjoint
  representation, `E = Δ'` and plaquettes within `ε ℓ(p)⁻²` of `1`, in the density normalisation
  `H m` with the weights `ℓ(x)⁻² m_u^{-d}` (not converted to the print's
  `(L^j η)^{-3} (L^{j'} η)^{-d}`);
  `laplacian_constrainedMinimizer_hessianCurlDefect_curved_witness`: its hypotheses jointly at a
  curved background of depth one; `le_mul_mul_mul_mul_of_le`, `add_mul_mul_mul_le_of_le`,
  `le_of_le_of_componentwiseLaplacian_rate_eq`: the arithmetic of its constant.

* `norm_euclideanField_conjTranspose_torusDiffMatrix_mulVec_le_of_grad`,
  `submatrix_mul_mul_conjTranspose_submatrix_mulVec`,
  `exists_norm_torusDiff_one_sub_landau_conjTranspose_mulVec_le_of_grad`: the bounded operator
  `D P D*` (`P = 1 - R`) of CMP 102 (134), (140) at the print's objects, from the covariant
  differences of the components in `X_p` to `X_{p-1}`, every integer `p`, the constants chosen
  before the volume (the print bounds its kernel and reads the value; the carrier's weighted
  bounds of `P D*` are stated for `X_{m+1}`, `m ∈ ℕ`);
* `norm_euclideanField_hessianCurlDefect_mulVec_le_of_decay`: `Δ' : X_p → ε X_{p-2}` at one
  geometry, with an explicit constant (the sup form of `Δ'` and the local layers);
* `exists_norm_torusDiff_one_sub_landau_conjTranspose_constrainedMinimizer_le`,
  `exists_norm_hessianCurlDefect_constrainedMinimizer_le`: `D P D* (H m g)` and `Δ' (H m g)` at
  the weights `ℓ(x)⁻² m_u^{-d} e^{-λ D(r(x), a_u)}` of (130), the second with the factor `ε`
  (`|Δ' H B|_(-3) ≤ O(ε₁) |B|`, CMP 102 after (139)); print-uniform;
  `forceWeights_constrainedMinimizer_curved_witness`: both at one curved background;
* `exists_norm_laplacian_constrainedMinimizer_le_inv_layerScale_pow_three`: (130) with the fine
  weight `ℓ(x)⁻³` of the print's `|·|_(-3)` and the coarse factor `m_u^{1-d}`, at half the rate
  (a conversion of the weights only);
* `eq_diagonal_mul_of_towerBlockSumAverage_normalized`,
  `constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq`: the carrier's averages `Qb` are
  `diag((L^j)^{d+1})` times the print's `Q_j(U)` (`towerBlockSumAverageNormalized`, CMP 99
  (3.13)–(3.15)), and the print's `H₀ B = G Q* (Q G Q*)⁻¹ (L^j η)⁻¹ B` of (129) at `η = 1` is the
  carrier's `H (m g)` at `g = m^{d-1} B`;
* `exists_norm_laplacian_constrainedMinimizer_normalized_le_pow_three`: (130) at
  the print's normalisation of `H₀`, `‖D_Uᴴ D_U (H₀ B)(x)‖ ≤ C ℓ(x)⁻³ e^{-λ D(r(x), a_u)} ‖B‖`
  for `B` on one coarse bond, print-uniform.
* `inv_layerScale_sq_mul_exp_neg_layerDist_le` (one geometry): `ℓ(x)⁻² e^{-λ D(r(x), a)} ≤
  L e^{λ d / 2} ℓ(x)⁻³ ℓ(a) e^{-(λ / 2) D(r(x), a)}` at the separation `ϱ ≥ 2 + 2 log L / λ`;
* `exists_norm_torusDiff_one_sub_landau_constrainedMinimizer_normalized_le`: `D P D*` on `H₀` at the
  print's normalisation and the weights of the kernel form of (130),
  `‖(D P D* (H₀ B))(x, μ)‖ ≤ C ℓ(x)⁻³ e^{-λ D(r(x), a_u)} ‖B‖` for `B` on one coarse bond,
  print-uniform.
* `exists_norm_hessianCurlDefect_constrainedMinimizer_normalized_le`: `Δ'` on `H₀` at the same
  normalisation and weights, with the factor `ε`,
  `‖(Δ' (H₀ B))(x, μ)‖ ≤ C ε ℓ(x)⁻³ e^{-λ D(r(x), a_u)} ‖B‖`, print-uniform.
* `exists_norm_constrainedMinimizer_normalized_le`,
  `exists_norm_grad_constrainedMinimizer_normalized_le`: the value and the covariant differences
  of the print's `H₀ B` (CMP 99 (3.133) with the factor `(L^{j'} η)⁻¹` of the variational
  problems), `‖(H₀ B)(x, ν)‖ ≤ C m_u⁻¹ e^{-λ D(r(x), a_u)} ‖B‖` and
  `‖D_μ (H₀ B)(·, ν)(x)‖ ≤ C ℓ(x)⁻¹ m_u⁻¹ e^{-λ D(r(x), a_u)} ‖B‖` for `B` on one coarse bond,
  print-uniform.
* `normalized_constrainedMinimizer_value_grad_curved_witness`: the hypotheses of the last two
  items hold together at a curved background of `2 × 2` unitaries (depth `1`), with both bounds.
* `normalized_constrainedMinimizer_curved_witness`: the hypotheses of the last three items hold
  together at a curved background of `2 × 2` unitaries (depth `1`), and the three bounds hold there.

NARROWER THAN THE PRINT, FIRST: the plaquette bounds of `exists_isUnit_stepFaceBlock_levelFieldN`,
`exists_injective_vecMul_towerLevelLineSum_of_plaquette` and
`exists_isLeast_constrainedMinimizer_gaugeComplementHessian_of_plaquette` are uniform at the scale
of the coarsest level, in the place of the layered bound on the print's backgrounds (CMP 99
(3.35)) (the layered forms: the `_of_layerScale` items); the torus in the place of the domain `Ω₀`
with Dirichlet conditions (CMP 99, p. 417).

## References

* T. Bałaban, *Variational problem and background fields for lattice gauge theories*, Comm.
  Math. Phys. 102 (1985), 277–309, (129)–(131), pp. 297–298.
* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.15), p. 393, (3.42), p. 397, (3.111), p. 417, pp. 421–422.
* T. Bałaban, *Averaging operations for lattice gauge theories*, Comm. Math. Phys. 98 (1985),
  17–51.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

section Tower

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] [Nonempty ι] {L N K : ℕ}
  [NeZero L] [NeZero N]

/-- **The face right inverse is a right inverse of the block-sum step on the rows where the
diagonal blocks are invertible** (the row form of `stepBlockSumAverage_stepFaceInverse`; the step
`Q^B(W) = q(W) - D(W̄) Λ(W)` of T. Bałaban, CMP 99 (1985), 389, (3.15)): on a coarse torus of side
`M ≥ 3`, at every background `W` and for every contour choice, if `D_c` is invertible on every
coarse link `c` where `B c ≠ 0`, then `Q^B(W) r_W B = B`. -/
theorem stepBlockSumAverage_stepFaceInverse_of_isUnit {M : ℕ} [NeZero M] (hM3 : 3 ≤ M)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (W : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (B : LatticeLink (ι → ZMod M) ι → selfAdjoint A)
    (hB : ∀ c, B c ≠ 0 → IsUnit (stepFaceBlock L M W c)) :
    stepBlockSumAverage F W (stepFaceInverse L M W B) = B := by
  rw [stepBlockSumAverage_apply, stepAverageDeriv_stepFaceInverse_of_isUnit hM3 hB,
    stepContourPotential_stepFaceInverse (by omega : 2 ≤ M) hF, map_zero, sub_zero]

/-- **The face right inverse along the tower is a right inverse of the block-sum averages** on
the rows where the diagonal blocks are invertible (T. Bałaban, CMP 99 (1985), 389, (3.15): the
block-sum average `Q^B_i(U) = Q^B(Ū^{i+1}) ∘ Q^B_{i+1}(U)`): for row sets `S ℓ` such that
`S (ℓ + 1)` contains every link of level `ℓ + 1` whose block and direction give a member of `S ℓ`
(the support of the face right inverse, `stepFaceInverse_apply_eq_zero`), if the diagonal block
`D_c` of the averaged field `Ū^{ℓ+1}(U)` is invertible for every `c ∈ S ℓ` and every level
`ℓ < K`, then `Q^B_i(U) (J_i B) = B` for every `B` supported in `S i`, on a tower with `N ≥ 3`, at
every background and for every contour choice. Each step is `Q^B(W) r_W B = q(W) r_W B -
D(W̄) Λ(W) r_W B = B - 0`: `q(W) r_W B = B` where `D_c` is invertible
(`stepAverageDeriv_stepFaceInverse_of_isUnit`) and `Λ(W)` does not read the face links
(`stepContourPotential_stepFaceInverse`). -/
theorem towerBlockSumAverage_towerFaceInverse_of_rows (hN3 : 3 ≤ N)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι))
    (hS : ∀ ℓ < K, ∀ l : LatticeLink (ι → ZMod (towerSize L N (ℓ + 1))) ι,
      (⟨torusBlockIndex L (towerSize L N ℓ) l.site, l.dir⟩ :
        LatticeLink (ι → ZMod (towerSize L N ℓ)) ι) ∈ S ℓ → l ∈ S (ℓ + 1))
    (hU : ∀ ℓ < K, ∀ c ∈ S ℓ,
      IsUnit (stepFaceBlock L (towerSize L N ℓ) (levelFieldN A L N K U (ℓ + 1)) c))
    {i : ℕ} (hi : i ≤ K) (B : LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A)
    (hB : ∀ c ∉ S i, B c = 0) :
    towerBlockSumAverage F U i (towerFaceInverse L N K U i B) = B := by
  induction hi using Nat.decreasingInduction with
  | self => rw [towerFaceInverse_self, towerBlockSumAverage_self, LinearMap.id_apply]
  | of_succ i hiK ih =>
    have h3 : 3 ≤ towerSize L N i := hN3.trans (le_towerSize i)
    have hX := ih (stepFaceInverse L (towerSize L N i) (levelFieldN A L N K U (i + 1)) B)
      fun l hl ↦ stepFaceInverse_apply_eq_zero _ (hB _ fun h ↦ hl (hS i hiK l h))
    rw [towerFaceInverse_of_lt U hiK, towerBlockSumAverage_apply_of_lt F U hiK]
    refine (congrArg (stepBlockSumAverage (L := L) (M := towerSize L N i) F
      (levelFieldN A L N K U (i + 1))) hX).trans ?_
    exact stepBlockSumAverage_stepFaceInverse_of_isUnit h3 hF _ B fun c hc ↦
      hU i hiK c (by_contra fun h ↦ hc (hB c h))

end Tower

end LatticeGauge

namespace LatticeGauge.Multiscale

section Levels

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] [Nonempty ι] {L N K : ℕ}
  [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] [Nonempty ι] in
/-- **The block of a fine site from its site of a level**: for `j ≤ K` and a corner `y` of a block
of side `L^j`, a fine site whose site of level `K - j` is that of `y` lies in the block of `y`. -/
theorem blockCorner_eq_of_towerIndex_eq {j : ℕ} (hjK : j ≤ K)
    {y x : ι → ZMod (towerSize L N K)} (hy : blockCorner L j y = y)
    (h : towerIndex L N K (K - j) x = towerIndex L N K (K - j) y) : blockCorner L j x = y := by
  have hKj : K - (K - j) = j := Nat.sub_sub_self hjK
  have hbc : ∀ z : ι → ZMod (towerSize L N K),
      blockCorner L j z = towerCorner L N K (K - j) (towerIndex L N K (K - j) z) := fun z ↦ by
    rw [← blockCorner_eq_towerCorner_towerIndex (Nat.sub_le K j), hKj]
  rw [hbc, h, ← hbc, hy]

omit [Fintype ι] [Nonempty ι] in
/-- **The next block of a fine site from its site of a level**: for `j ≤ K` and a corner `y` of a
block of side `L^j`, a fine site whose site of level `K - j` is the neighbour along `μ` of that of
`y` lies in the block of `y + L^j e_μ`. -/
theorem blockCorner_eq_add_of_towerIndex_eq_add {j : ℕ} (hjK : j ≤ K)
    {y x : ι → ZMod (towerSize L N K)} (hy : blockCorner L j y = y) (μ : ι)
    (h : towerIndex L N K (K - j) x = towerIndex L N K (K - j) y + Pi.single μ 1) :
    blockCorner L j x = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod (towerSize L N K)) := by
  have hi : K - j ≤ K := Nat.sub_le K j
  have hKj : K - (K - j) = j := Nat.sub_sub_self hjK
  have hbc : ∀ z : ι → ZMod (towerSize L N K),
      blockCorner L j z = towerCorner L N K (K - j) (towerIndex L N K (K - j) z) := fun z ↦ by
    rw [← blockCorner_eq_towerCorner_towerIndex hi, hKj]
  have e := towerCorner_add_nsmul_single hi (towerIndex L N K (K - j) y) μ 1
  rw [one_nsmul, one_mul, hKj] at e
  rw [hbc, h, e, ← hbc, hy]

/-- **A row of a smaller level does not read the face right inverse of a level** (the bonds `Λ_j`
of the levels, T. Bałaban, CMP 99 (1985), 389, (3.16)): on a multiscale geometry of depth
`k ≤ K`, for levels `i < m ≤ k`, a bond `(i, y, μ)` of the levels and data `B` of level `K - m`
vanishing off the coarse links of the bonds of level `m`, the row of `(i, y, μ)` of
`Q^B_{K-i}(U)` vanishes on `J_{K-m} B`, at every background and for every contour choice.
`J_{K-m} B` lives on the fine links from the block of a bond of level `m` to the next block along
it (`towerFaceInverse_apply_eq_zero`), and one end of such a link has layer `m`
(`layer_of_blockCorner_eq_of_isLevelBond`); the row reads only the fine links with both ends in
its two blocks (`towerBlockSumAverage_apply_congr_of_towerIndex`), whose sites have layers at most
`i`. -/
theorem towerBlockSumAverage_towerFaceInverse_apply_eq_zero_of_lt
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω)
    (hkK : k ≤ K) {S : Finset (ι → ZMod (towerSize L N K))} {i m : ℕ} (him : i < m)
    (hmk : m ≤ k) {y : ι → ZMod (towerSize L N K)} {μ : ι} (hb : IsLevelBond S L k Ω i y μ)
    (B : LatticeLink (ι → ZMod (towerSize L N (K - m))) ι → selfAdjoint A)
    (hB : ∀ c, B c ≠ 0 → ∃ y' μ', IsLevelBond S L k Ω m y' μ' ∧
      c = ⟨towerIndex L N K (K - m) y', μ'⟩) :
    towerBlockSumAverage F U (K - i) (towerFaceInverse L N K U (K - m) B)
      ⟨towerIndex L N K (K - i) y, μ⟩ = 0 := by
  have hmK : m ≤ K := hmk.trans hkK
  have hiK : i ≤ K := him.le.trans hmK
  have hlow : ∀ x, towerIndex L N K (K - i) x ∈ ({towerIndex L N K (K - i) y,
      towerIndex L N K (K - i) y + Pi.single μ 1} : Finset _) → layer k Ω x ≤ i := fun x hx ↦ by
    rcases mem_insert.1 hx with e | e
    · exact hb.2.1 x (blockCorner_eq_of_towerIndex_eq hiK hb.1 e)
    · exact hb.2.2.1 x (blockCorner_eq_add_of_towerIndex_eq_add hiK hb.1 μ (mem_singleton.1 e))
  have h0 := towerBlockSumAverage_apply_congr_of_towerIndex hF U (Nat.sub_le K i)
    (⟨towerIndex L N K (K - i) y, μ⟩ : LatticeLink (ι → ZMod (towerSize L N (K - i))) ι)
    (Y := towerFaceInverse L N K U (K - m) B) (Y' := 0) fun l h1 h2 ↦ by
      refine towerFaceInverse_apply_eq_zero U (Nat.sub_le K m) fun hcross ↦ ?_
      by_contra hne
      obtain ⟨y', μ', hb', hc⟩ := hB _ hne
      have hs : towerIndex L N K (K - m) l.site = towerIndex L N K (K - m) y' :=
        congrArg LatticeLink.site hc
      have hd : l.dir = μ' := congrArg LatticeLink.dir hc
      by_cases hl : layer k Ω y' = m
      · have hz := layer_of_blockCorner_eq_of_isLevelBond hgeom hmk hb' (z := l.site)
          (by rw [ite_eq_left hl]; exact blockCorner_eq_of_towerIndex_eq hmK hb'.1 hs)
        have hle := hlow l.site h1
        omega
      · have hz := layer_of_blockCorner_eq_of_isLevelBond hgeom hmk hb'
          (z := l.site + Pi.single l.dir 1) (by
            rw [ite_eq_right hl, ← hd]
            exact blockCorner_eq_add_of_towerIndex_eq_add hmK hb'.1 l.dir
              (hcross.trans (congrArg (· + Pi.single l.dir 1) hs)))
        have hle := hlow _ h2
        omega
  rw [h0, map_zero, Pi.zero_apply]

attribute [local instance] instDecidableEqLevelBondRows

/-- **The print's averages on the bonds of the levels are onto at a background where the diagonal
blocks are invertible** (the bonds `Λ_j` of T. Bałaban, CMP 99 (1985), 389, (3.16); the averages
`Q_j(U)` of (3.15) read as the carrier's block-sum averages `Q^B_{K-j}(U)`): on a multiscale
geometry of depth `k ≤ K` of a tower with `N ≥ 3`, at every background `U` whose diagonal blocks
`D_c` are invertible at every level, and for every contour choice, every datum `D` on the bonds of
the levels is `r = (j, y, μ) ↦ Q^B_{K-j}(U) Y (⟨y⟩_{K-j}, μ)` for some fine field `Y`. The proof
is triangular in the levels: the datum of the level `m` is lifted by `J_{K-m}` on the coarse links
of its bonds (`towerBlockSumAverage_towerFaceInverse_of_rows`), which the rows of the smaller
levels do not read (`towerBlockSumAverage_towerFaceInverse_apply_eq_zero_of_lt`). -/
theorem surjective_towerBlockSumAverage_levelBond (hN3 : 3 ≤ N)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω)
    (hkK : k ≤ K) (S : Finset (ι → ZMod (towerSize L N K)))
    (hU : ∀ ℓ < K, ∀ c,
      IsUnit (stepFaceBlock L (towerSize L N ℓ) (levelFieldN A L N K U (ℓ + 1)) c)) :
    Function.Surjective fun (Y : FineField ι A L N K) (r : LevelBond S L k Ω) ↦
      towerBlockSumAverage F U (K - r.1.1.1) Y
        ⟨towerIndex L N K (K - r.1.1.1) r.1.1.2, r.1.2⟩ := by
  classical
  intro D
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : FineField ι A L N K → LevelBond S L k Ω → selfAdjoint A, ∀ Y r,
      Φ Y r = towerBlockSumAverage F U (K - r.1.1.1) Y
        ⟨towerIndex L N K (K - r.1.1.1) r.1.1.2, r.1.2⟩ := ⟨_, fun _ _ ↦ rfl⟩
  have hadd : ∀ Y Z r, Φ (Y + Z) r = Φ Y r + Φ Z r := fun Y Z r ↦ by
    rw [hΦ, hΦ, hΦ, map_add, Pi.add_apply]
  have hlev : ∀ m ≤ K, ∀ (B : LatticeLink (ι → ZMod (towerSize L N (K - m))) ι → selfAdjoint A)
      (j : ℕ), j = m → ∀ (y : ι → ZMod (towerSize L N K)) (μ : ι),
      towerBlockSumAverage F U (K - j) (towerFaceInverse L N K U (K - m) B)
        ⟨towerIndex L N K (K - j) y, μ⟩ = B ⟨towerIndex L N K (K - m) y, μ⟩ := by
    rintro m - B j rfl y μ
    rw [LatticeGauge.towerBlockSumAverage_towerFaceInverse_of_rows hN3 hF U (fun _ ↦ Set.univ)
      (fun _ _ _ _ ↦ Set.mem_univ _) (fun ℓ hℓ c _ ↦ hU ℓ hℓ c) (Nat.sub_le K j) B
      (fun c hc ↦ absurd (Set.mem_univ c) hc)]
  have key : ∀ m, m ≤ k + 1 → ∃ Y : FineField ι A L N K, ∀ r : LevelBond S L k Ω,
      (r.1.1.1 : ℕ) < m → Φ Y r = D r := by
    intro m
    induction m with
    | zero => exact fun _ ↦ ⟨0, fun r hr ↦ absurd hr (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨Y, hY⟩ := ih (by omega)
      have hmk : m ≤ k := by omega
      have hmK : m ≤ K := hmk.trans hkK
      obtain ⟨B, hBc⟩ : ∃ B : LatticeLink (ι → ZMod (towerSize L N (K - m))) ι → selfAdjoint A,
          ∀ c, B c = ∑ r ∈ univ.filter (fun r : LevelBond S L k Ω ↦ (r.1.1.1 : ℕ) = m ∧
            (⟨towerIndex L N K (K - m) r.1.1.2, r.1.2⟩ : LatticeLink _ ι) = c), (D r - Φ Y r) :=
        ⟨_, fun _ ↦ rfl⟩
      have hB : ∀ c, B c ≠ 0 → ∃ y' μ', IsLevelBond S L k Ω m y' μ' ∧
          c = ⟨towerIndex L N K (K - m) y', μ'⟩ := fun c hc ↦ by
        rw [hBc] at hc
        obtain ⟨r, hr, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
        obtain ⟨hrm, hrc⟩ := (mem_filter.1 hr).2
        have h2 := r.2
        rw [hrm] at h2
        exact ⟨r.1.1.2, r.1.2, h2, hrc.symm⟩
      have hBr : ∀ r : LevelBond S L k Ω, (r.1.1.1 : ℕ) = m →
          B ⟨towerIndex L N K (K - m) r.1.1.2, r.1.2⟩ = D r - Φ Y r := fun r hr ↦ by
        rw [hBc]
        refine Finset.sum_eq_single r (fun r' hr' hne ↦ absurd ?_ hne)
          (fun h ↦ absurd (mem_filter.2 ⟨mem_univ r, hr, rfl⟩) h)
        obtain ⟨hrm', hrc'⟩ := (mem_filter.1 hr').2
        have hs : towerIndex L N K (K - m) r'.1.1.2 = towerIndex L N K (K - m) r.1.1.2 :=
          congrArg LatticeLink.site hrc'
        have hd : r'.1.2 = r.1.2 := congrArg LatticeLink.dir hrc'
        have hc' : blockCorner L m r'.1.1.2 = r'.1.1.2 := by
          have h2 := r'.2.1
          rwa [hrm'] at h2
        have hc : blockCorner L m r.1.1.2 = r.1.1.2 := by
          have h2 := r.2.1
          rwa [hr] at h2
        have hy : r'.1.1.2 = r.1.1.2 := hc'.symm.trans (blockCorner_eq_of_towerIndex_eq hmK hc hs)
        exact Subtype.ext (Prod.ext (Prod.ext (Fin.ext (hrm'.trans hr.symm)) hy) hd)
      refine ⟨Y + towerFaceInverse L N K U (K - m) B, fun r hr ↦ ?_⟩
      rw [hadd]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hlt | heq
      · rw [hY r hlt, hΦ, towerBlockSumAverage_towerFaceInverse_apply_eq_zero_of_lt hF U hgeom hkK
          hlt hmk r.2 B hB, add_zero]
      · rw [hΦ (towerFaceInverse L N K U (K - m) B), hlev m hmK B _ heq, hBr r heq]
        abel
  obtain ⟨Y, hY⟩ := key (k + 1) le_rfl
  exact ⟨Y, funext fun r ↦ (hΦ Y r).symm.trans (hY r r.1.1.1.2)⟩

/-- **The rows of the print's averages on the bonds of the levels are independent at a background
where the diagonal blocks are invertible** (the matrix `Q` of T. Bałaban, CMP 99 (1985), 389,
(3.16), whose `Q G Q*` is inverted in (3.126), p. 420, and in CMP 102 (1985), 277, (129), p. 297):
on a multiscale geometry of depth `k ≤ K` of a tower with `N ≥ 3`, at every background `U` whose
diagonal blocks `D_c` are invertible at every level, for `Qb` the matrix with the entries `L^{dj}`
times those of `Q^B_{K-j}(U)` in the coordinates `levelBasis b` on the row of the bond `(j, y, μ)`
(the averages of `exists_gaugeComplementHessian_premises_of_plaquette`), `v ↦ v Qb` is injective:
`Qb` is onto (`surjective_towerBlockSumAverage_levelBond` on the real and the imaginary parts,
read by `towerLevelLineSum_mulVec`). -/
theorem injective_vecMul_towerLevelLineSum_of_isUnit {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (hN3 : 3 ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω)
    (hkK : k ≤ K)
    (hU : ∀ ℓ < K, ∀ c,
      IsUnit (stepFaceBlock L (towerSize L N ℓ) (levelFieldN A L N K U (ℓ + 1)) c))
    (Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQb : Qb = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
        (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
            ℝ) : ℂ))) :
    Function.Injective Qb.vecMul := by
  have hΦ := surjective_towerBlockSumAverage_levelBond hN3
    (isContourChoice_contourFamily (ι := ι)) U hgeom hkK univ hU
  have hsurj : Function.Surjective Qb.mulVec := fun γ ↦ by
    obtain ⟨Yre, hre⟩ := hΦ fun r ↦ b.equivFun.symm fun a ↦
      ((L : ℝ) ^ (Fintype.card ι * (r.1.1.1 : ℕ)))⁻¹ * (γ (r, a)).re
    obtain ⟨Yim, him⟩ := hΦ fun r ↦ b.equivFun.symm fun a ↦
      ((L : ℝ) ^ (Fintype.card ι * (r.1.1.1 : ℕ)))⁻¹ * (γ (r, a)).im
    refine ⟨(fun p ↦ ((b.repr (Yre ⟨p.1.1, p.1.2⟩) p.2 : ℝ) : ℂ)) +
      Complex.I • (fun p ↦ ((b.repr (Yim ⟨p.1.1, p.1.2⟩) p.2 : ℝ) : ℂ)), funext fun r ↦ ?_⟩
    have e1 := congrFun hre r.1
    have e2 := congrFun him r.1
    dsimp only at e1 e2
    have hL0 : ((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ))) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, towerLevelLineSum_mulVec b U Qb hQb
      Yre r, towerLevelLineSum_mulVec b U Qb hQb Yim r, e1, e2, ← Module.Basis.equivFun_apply,
      ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      mul_inv_cancel_left₀ hL0, mul_inv_cancel_left₀ hL0, smul_eq_mul, mul_comm Complex.I]
    exact Complex.re_add_im (γ r)
  intro v w hvw
  funext r
  obtain ⟨x, hx⟩ := hsurj (Pi.single r 1)
  have h := congrArg (· ⬝ᵥ x) hvw
  simp only at h
  rw [← dotProduct_mulVec, ← dotProduct_mulVec, hx, dotProduct_single, dotProduct_single,
    mul_one, mul_one] at h
  exact h


end Levels

section Regime

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] [Nonempty ι] {L : ℕ}
  [NeZero L]

attribute [local instance] instDecidableEqLevelBondRows
/-- **The diagonal blocks of every level are invertible at a background with small plaquettes**
(T. Bałaban, CMP 98 (1985), 17, the bound (52) on the fine field and Proposition 2, (51), along
the tower): for `L ≥ 2` there is `κ₁ > 0`, depending on `d`, `L` and `A` only, such that on every
tower with `2 ((2 d + 3) L + 1) ≤ L N` and `2 R < L N` (`R = stepFrameRadius`), at every `U` whose
plaquettes are within `κ₁ L^{-2K}` of `1`, the diagonal block `D_c` of the averaged field
`Ū^{ℓ+1}(U)` is invertible at every coarse link `c` of every level `ℓ < K`: the plaquettes of every
level are within `2 κ₁` of `1` (`norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul`), and
`isUnit_and_norm_ringInverse_stepFaceBlock_le`. -/
theorem exists_isUnit_stepFaceBlock_levelFieldN (hL : 2 ≤ L) :
    ∃ κ₁ > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      2 * stepFrameRadius ι L < L * N →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        κ₁ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ ℓ < K, ∀ c,
        IsUnit (stepFaceBlock L (towerSize L N ℓ) (levelFieldN A L N K U (ℓ + 1)) c) := by
  have hρ := stepCompareRadius_pos (ι := ι) (A := A) L
  have hC := stepOntoConst_nonneg (ι := ι) (A := A) L
  set c₀ : ℝ := 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  refine ⟨min (stepCompareRadius ι A L / 4) (min (1 / (4 * (stepOntoConst ι A L + 1)))
      (1 / (3 * c₀))), lt_min (by positivity) (lt_min (by positivity) (by positivity)),
    fun N K _ hN hNR U hU ℓ hℓ c ↦ ?_⟩
  set κ₁ := min (stepCompareRadius ι A L / 4) (min (1 / (4 * (stepOntoConst ι A L + 1)))
      (1 / (3 * c₀))) with hκ₁
  have hκ0 : 0 ≤ κ₁ := le_min (by positivity) (le_min (by positivity) (by positivity))
  have hκρ : κ₁ ≤ stepCompareRadius ι A L / 4 := min_le_left _ _
  have hκC : κ₁ * (4 * (stepOntoConst ι A L + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hκ3 : κ₁ * (3 * c₀) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have h432 : c₀ * κ₁ ≤ 1 / 3 := by linarith only [hκ3]
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  obtain ⟨hN', hN3⟩ := stepFrameRadius_lt_towerSize (ι := ι) hNR ℓ
  have hpl : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (ℓ + 1))) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (ℓ + 1)) p : unitary A) : A) -
        1‖ ≤ 2 * κ₁ := fun p ↦ by
    refine (norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul hL hN hκ0 h432 hU
      (by omega : ℓ + 1 ≤ K) p).trans ?_
    have h1 : (L : ℝ) ^ (K - (ℓ + 1)) * ((L : ℝ) ^ K)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact pow_le_pow_right₀ hLR (Nat.sub_le K (ℓ + 1))
    have h2 : 0 ≤ (L : ℝ) ^ (K - (ℓ + 1)) * ((L : ℝ) ^ K)⁻¹ := by positivity
    have h3 : ((L : ℝ) ^ (K - (ℓ + 1)) * ((L : ℝ) ^ K)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ h2 h1
    have h4 : 0 ≤ 2 * κ₁ := by positivity
    calc 2 * κ₁ * ((L : ℝ) ^ (K - (ℓ + 1)) * ((L : ℝ) ^ K)⁻¹) ^ 2 ≤ 2 * κ₁ * 1 :=
          mul_le_mul_of_nonneg_left h3 h4
      _ = 2 * κ₁ := mul_one _
  have h2ρ : 2 * κ₁ < stepCompareRadius ι A L := by linarith only [hκρ, hρ]
  have hθ : stepOntoConst ι A L * (2 * κ₁) < 1 := by
    nlinarith only [hκC, hC, hκ0]
  exact (isUnit_and_norm_ringInverse_stepFaceBlock_le hN' hN3 _ c (by positivity) h2ρ
    (fun p _ ↦ hpl p) hθ).1

/-- NARROWER THAN THE PRINT, FIRST: the plaquette bound `κ₁ L^{-2K}` on the fine field is uniform
at the scale of the coarsest level of the tower, in the place of the layered bound on the print's
backgrounds (T. Bałaban, CMP 99 (1985), 389, (3.35)); the averages are a READING of `Q_j(U)` of
(3.15).

**The rows of the print's averages on the bonds of the levels are independent at every
background with small plaquettes** (the invertibility of `Q G Q*` used in CMP 99 (3.126), p. 420,
and in CMP 102 (1985), 277, (129), p. 297, for every positive definite `G⁻¹`): for `L ≥ 2` and a
basis `b` there is `κ₁ > 0`, depending on `d`, `L` and `A` only, such that on every tower with
`2 ((2 d + 3) L + 1) ≤ L N` and `2 R < L N` (`R = stepFrameRadius`), on every multiscale geometry
of depth `k ≤ K`, at every `U` whose plaquettes are within `κ₁ L^{-2K}` of `1`, the matrix `Qb` of
the averages on the bonds of the levels has `v ↦ v Qb` injective
(`exists_isUnit_stepFaceBlock_levelFieldN`, `injective_vecMul_towerLevelLineSum_of_isUnit`). -/
theorem exists_injective_vecMul_towerLevelLineSum_of_plaquette {κ : Type*} [Fintype κ]
    [DecidableEq κ] (hL : 2 ≤ L) (b : Module.Basis κ ℝ (selfAdjoint A)) :
    ∃ κ₁ > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      2 * stepFrameRadius ι L < L * N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        κ₁ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Qb = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      Function.Injective Qb.vecMul := by
  obtain ⟨κ₁, hκ₁, H⟩ := exists_isUnit_stepFaceBlock_levelFieldN (ι := ι) (A := A) hL
  exact ⟨κ₁, hκ₁, fun N K _ hN hNR k Ω hkK hgeom U hU Qb hQb ↦
    injective_vecMul_towerLevelLineSum_of_isUnit b (stepFrameRadius_lt_towerSize hNR 0).2 U
      hgeom hkK (H N K hN hNR U hU) Qb hQb⟩


end Regime

section Minimiser

open scoped ComplexOrder

variable {ι A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Fintype ι]
  [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

attribute [local instance] instDecidableEqLevelBondRows

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb
/-- Said first: the print's operators are on a domain `Ω₀` with Dirichlet conditions (T. Bałaban,
CMP 99 (1985), 389, p. 417), here all links of the torus; `Δ` is the Hessian matrix of the action
at the real part of a positive tracial `τ` (`torusHessianMatrix`), `R` the Landau projection of the
print's averaging of the gauge functions and `Qb` the print's averages on the bonds of the levels,
each a READING as in `exists_gaugeComplementHessian_premises_of_plaquette`; the print's constraint
`(L^j η) Q_j A' = B` (T. Bałaban, CMP 102 (1985), 277, p. 297) is read as `Qb A' = B'`, the rows
of `Qb` carrying the carrier's normalisation `L^{dj} Q^B_{K-j}`; every `a > 0` (the print:
`a = 1`). NARROWER THAN THE PRINT: the plaquettes within `ε₁ L^{-2K}` of `1`, uniformly, in the
place of the print's backgrounds (CMP 99 (3.35)); the volume hypotheses and `L ≥ 3`.

**CMP 102 (129) at the print's objects: the constrained minimiser of the form of `Δ_a`**: for
`L ≥ 3` and `a > 0` there are `ϱ₀` and `ε₁ > 0`, bound after `b`, `τ`, `L`, `a` and before `N`,
`K`, `k`, `Ω`, `ϱ`, `W`, `Qb` and `T`, such that on every multiscale geometry of depth `k ≤ K` of
the tower torus separated by `ϱ ≥ ϱ₀`, at every background `W` with plaquettes within
`ε₁ L^{-2K}` of `1`, for `T = Δ_a = Δ + D R D* + Qb* Wb Qb` (CMP 99 (3.111), p. 417, `Wb` the
weights `a L^{-(d+4) j}`), `G = T⁻¹` and `H₀ = G Qb* (Qb G Qb*)⁻¹`: `T` is positive definite, the
rows of `Qb` are independent, `P₀ = 1 - H₀ Qb` has `Qb P₀ = 0` (CMP 102 (131)), and for every
datum `B'` on the bonds of the levels `Qb H₀ B' = B'`, the least value of `⟨x, T x⟩` on
`{x | Qb x = B'}` is `⟨B', (Qb G Qb*)⁻¹ B'⟩`, attained at `H₀ B'` only (CMP 102 (129)), and
`⟨δ, T H₀ B'⟩ = 0` whenever `Qb δ = 0` (CMP 102, the sentence after (130)). The proofs:
`exists_gaugeComplementHessian_premises_of_plaquette` (positivity),
`exists_injective_vecMul_towerLevelLineSum_of_plaquette` (independence),
`Matrix.PosDef.isLeast_dotProduct_mulVec_image`, `Matrix.PosDef.dotProduct_mulVec_eq_iff`,
`Matrix.mul_constrainedMinimizer_inv`. -/
theorem exists_isLeast_constrainedMinimizer_gaugeComplementHessian_of_plaquette [Nonempty ι]
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ ε₁ : ℝ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      2 * stepFrameRadius ι L < L * N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₁ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Qb = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W +
        (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
              x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
          multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *
          ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ +
        Qbᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qb →
      T.PosDef ∧ Function.Injective Qb.vecMul ∧
        Qb * (1 - constrainedMinimizer T⁻¹ Qb * Qb) = 0 ∧
        ∀ B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ,
          Qb *ᵥ (constrainedMinimizer T⁻¹ Qb *ᵥ B) = B ∧
          IsLeast ((fun x ↦ star x ⬝ᵥ T *ᵥ x) '' {x | Qb *ᵥ x = B})
            (star B ⬝ᵥ (Qb * T⁻¹ * Qbᴴ)⁻¹ *ᵥ B) ∧
          (∀ x, Qb *ᵥ x = B → star x ⬝ᵥ T *ᵥ x = star B ⬝ᵥ (Qb * T⁻¹ * Qbᴴ)⁻¹ *ᵥ B →
            x = constrainedMinimizer T⁻¹ Qb *ᵥ B) ∧
          ∀ δ, Qb *ᵥ δ = 0 → star δ ⬝ᵥ T *ᵥ (constrainedMinimizer T⁻¹ Qb *ᵥ B) = 0 := by
  obtain ⟨ϱ₀, ε, hε, H⟩ := exists_gaugeComplementHessian_premises_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  obtain ⟨κ₁, hκ₁, HQ⟩ := exists_injective_vecMul_towerLevelLineSum_of_plaquette (ι := ι)
    (A := A) (by omega : 2 ≤ L) b
  refine ⟨ϱ₀, min ε κ₁, lt_min hε hκ₁, fun N K _ hN hN2 hNR k Ω hkK hgeom h4L ϱ hϱ hsep W hW Qb
    hQb T hT ↦ ?_⟩
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hWl : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        ε / layerScale L k Ω p.site ^ 2 := fun p ↦ by
    have hls0 : 0 < layerScale L k Ω p.site := layerScale_pos (by omega) _
    have hls : layerScale L k Ω p.site ≤ (L : ℝ) ^ K := by
      unfold layerScale
      exact pow_le_pow_right₀ hLR ((layer_le _ _ _).trans hkK)
    have hinv : ((L : ℝ) ^ K)⁻¹ ≤ (layerScale L k Ω p.site)⁻¹ :=
      (inv_le_inv₀ (by positivity) hls0).2 hls
    have h2 : (((L : ℝ) ^ K)⁻¹) ^ 2 ≤ ((layerScale L k Ω p.site)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv 2
    refine (hW p).trans ?_
    calc min ε κ₁ * (((L : ℝ) ^ K)⁻¹) ^ 2 ≤ ε * ((layerScale L k Ω p.site)⁻¹) ^ 2 :=
          mul_le_mul (min_le_left _ _) h2 (by positivity) hε.le
      _ = ε / layerScale L k Ω p.site ^ 2 := by rw [inv_pow, div_eq_mul_inv]
  have hWg : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        κ₁ * (((L : ℝ) ^ K)⁻¹) ^ 2 := fun p ↦
    (hW p).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  have hTpd : T.PosDef := by
    rw [hT]
    exact (H N K hN hN2 k Ω hkK hgeom h4L ϱ hϱ hsep W hWl Qb hQb).2.2.2
  have hinj := HQ N K hN hNR k Ω hkK hgeom W hWg Qb hQb
  have hS := hTpd.isUnit_det_mul_inv_mul_conjTranspose hinj
  have hTu : IsUnit T.det := hTpd.isUnit.map detMonoidHom
  refine ⟨hTpd, hinj, mul_one_sub_constrainedMinimizer_mul hS, fun B ↦
    ⟨mulVec_constrainedMinimizer_mulVec hS B, hTpd.isLeast_dotProduct_mulVec_image hinj B,
      fun x hx h ↦ (hTpd.dotProduct_mulVec_eq_iff hinj hx).1 h, fun δ hδ ↦ ?_⟩⟩
  rw [mulVec_mulVec, mul_constrainedMinimizer_inv hTu, ← mulVec_mulVec, dotProduct_mulVec,
    ← star_mulVec, hδ, star_zero, zero_dotProduct]

include htr hb in
/-- Said first: as `exists_injective_vecMul_towerLevelLineSum_of_plaquette` (the averages a READING
of `Q_j(U)` of T. Bałaban, CMP 99 (1985), 389, (3.15); the rows on all links of the torus), with
the plaquettes within `ε₁ ℓ(p)⁻²` of `1`, `ℓ(p)` the scale of the layer of `p` (the layered form
of CMP 99 (3.35), the plaquettes only), in the place of the uniform `κ₁ L^{-2K}`. The price of the
layered bound: a separated geometry (`ϱ ≥ ϱ₀`), `N ≥ ν₀`, `L ≥ 3`, and `b` orthonormal for the real
part of a positive trace `τ` (the binders of the adjoint colour representation, which the proof
reads).

**The rows of the print's averages on the bonds of the levels are independent at every background
with a layered plaquette bound**: for `L ≥ 3` there are `ϱ₀`, `ε₁ > 0` and `ν₀`, depending on `d`,
`L` and the colour algebra with `b`, `τ`, bound before the volume, the depth, the geometry, the
separation and the background, such that on every multiscale geometry of depth `k ≤ K` of the
tower torus with `N ≥ ν₀`, separated at `ϱ ≥ ϱ₀`, at every `W` with `‖W(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²`, the
matrix `Qb` of the averages on the bonds of the levels has `v ↦ v Qb` injective: `Qb` read on all
links has a right inverse (`exists_towerLevelLineSum_mul_eq_one_of_plaquette`), and
`Matrix.injective_vecMul_of_mul_eq_one`. -/
theorem exists_injective_vecMul_towerLevelLineSum_of_layerScale [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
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
      Function.Injective Qb.vecMul := by
  obtain ⟨ϱ₀, ε₁, ν₀, hε₁, H⟩ := exists_towerLevelLineSum_mul_eq_one_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL
  refine ⟨ϱ₀, ε₁, ν₀, hε₁, fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb ↦ ?_⟩
  obtain ⟨Tr, hTr⟩ := H N K hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb
  have hinj0 := Matrix.injective_vecMul_of_mul_eq_one hTr
  exact fun x y hxy ↦ hinj0 (funext fun j ↦ by
    simpa only [vecMul, dotProduct, submatrix_apply, id] using congrFun hxy j.1)

/-- Said first: as `exists_isLeast_constrainedMinimizer_gaugeComplementHessian_of_plaquette` (the
print's operators on a domain `Ω₀` with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389,
p. 417, here all links of the torus; `Δ`, `R` and `Qb` READINGS as there; the constraint of CMP 102
(1985), 277, p. 297, read as `Qb A' = B'`; every `a > 0`; `L ≥ 3`), with the plaquettes within
`ε₁ ℓ(p)⁻²` of `1`, `ℓ(p)` the scale of the layer of `p` (the layered form of CMP 99 (3.35), the
plaquettes only), in the place of the uniform `ε₁ L^{-2K}`, and the volume hypotheses replaced by
`N ≥ ν₀`.

**CMP 102 (129) at the print's objects at the layered plaquette bound**: for `L ≥ 3` and `a > 0`
there are `ϱ₀`, `ε₁ > 0` and `ν₀`, bound after `b`, `τ`, `L`, `a` and before `N`, `K`, `k`, `Ω`,
`ϱ`, `W`, `Qb` and `T`, such that on every multiscale geometry of depth `k ≤ K` of the tower torus
with `N ≥ ν₀`, separated by `ϱ ≥ ϱ₀`, at every background `W` with `‖W(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²`,
for `T = Δ_a = Δ + D R D* + Qb* Wb Qb` (CMP 99 (3.111), p. 417), `G = T⁻¹` and
`H₀ = G Qb* (Qb G Qb*)⁻¹`: `T` is positive definite, the rows of `Qb` are independent,
`Qb (1 - H₀ Qb) = 0` (CMP 102 (131)), and for every datum `B'` on the bonds of the levels
`Qb H₀ B' = B'`, the least value of `⟨x, T x⟩` on `{x | Qb x = B'}` is `⟨B', (Qb G Qb*)⁻¹ B'⟩`,
attained at `H₀ B'` only (CMP 102 (129)), and `⟨δ, T H₀ B'⟩ = 0` whenever `Qb δ = 0`. The proofs:
`exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette` (positivity),
`exists_injective_vecMul_towerLevelLineSum_of_layerScale` (independence),
`Matrix.PosDef.isLeast_dotProduct_mulVec_image`, `Matrix.PosDef.dotProduct_mulVec_eq_iff`,
`Matrix.mul_constrainedMinimizer_inv`. -/
theorem exists_isLeast_constrainedMinimizer_gaugeComplementHessian_of_layerScale
    [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Qb = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W +
        (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
              x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
          multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *
          ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ +
        Qbᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qb →
      T.PosDef ∧ Function.Injective Qb.vecMul ∧
        Qb * (1 - constrainedMinimizer T⁻¹ Qb * Qb) = 0 ∧
        ∀ B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ,
          Qb *ᵥ (constrainedMinimizer T⁻¹ Qb *ᵥ B) = B ∧
          IsLeast ((fun x ↦ star x ⬝ᵥ T *ᵥ x) '' {x | Qb *ᵥ x = B})
            (star B ⬝ᵥ (Qb * T⁻¹ * Qbᴴ)⁻¹ *ᵥ B) ∧
          (∀ x, Qb *ᵥ x = B → star x ⬝ᵥ T *ᵥ x = star B ⬝ᵥ (Qb * T⁻¹ * Qbᴴ)⁻¹ *ᵥ B →
            x = constrainedMinimizer T⁻¹ Qb *ᵥ B) ∧
          ∀ δ, Qb *ᵥ δ = 0 → star δ ⬝ᵥ T *ᵥ (constrainedMinimizer T⁻¹ Qb *ᵥ B) = 0 := by
  obtain ⟨ϱR, εR, νR, hεR, HR⟩ := exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette
    b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨ϱS, εS, νS, hεS, HS⟩ := exists_injective_vecMul_towerLevelLineSum_of_layerScale b τ htr
    hb (ι := ι) (κ := κ) hL
  refine ⟨max ϱR ϱS, min εR εS, max νR νS, lt_min hεR hεS,
    fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb T hT ↦ ?_⟩
  have hTpd : T.PosDef := ((HR N K ((le_max_left _ _).trans hN) k Ω hkK hgeom ϱ
    ((le_max_left _ _).trans hϱ) hsep W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))) Qb
    hQb).2.2.2 T hT).1
  have hinj := HS N K ((le_max_right _ _).trans hN) k Ω hkK hgeom ϱ
    ((le_max_right _ _).trans hϱ) hsep W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) Qb hQb
  have hS := hTpd.isUnit_det_mul_inv_mul_conjTranspose hinj
  have hTu : IsUnit T.det := hTpd.isUnit.map detMonoidHom
  refine ⟨hTpd, hinj, mul_one_sub_constrainedMinimizer_mul hS, fun B ↦
    ⟨mulVec_constrainedMinimizer_mulVec hS B, hTpd.isLeast_dotProduct_mulVec_image hinj B,
      fun x hx h ↦ (hTpd.dotProduct_mulVec_eq_iff hinj hx).1 h, fun δ hδ ↦ ?_⟩⟩
  rw [mulVec_mulVec, mul_constrainedMinimizer_inv hTu, ← mulVec_mulVec, dotProduct_mulVec,
    ← star_mulVec, hδ, star_zero, zero_dotProduct]

end Minimiser

section Witness

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

attribute [local instance] instDecidableEqLevelBondRows

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb
/-- Said first: a WITNESS. The colour algebra is that of the complex `2 × 2` matrices (the `L²`
operator norm, the matrix order), `b` orthonormal for the real part of a positive tracial `τ` (an
instance: `Matrix.hermitianBasis` and `Matrix.tracePositiveLinearMap`,
`reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul`); the tower has depth `K = k = 1`, the
geometry is the block of side `L` of the origin, `a = 1` (the print's constant); all links of the
torus in the place of a domain with Dirichlet conditions (T. Bałaban, CMP 99 (1985), 389, p. 417).

**The constrained minimiser of CMP 102 (129) at a curved background whose curved link lies in the
first block of a bond of the level one**: for `L ≥ 3`, directions `μ₀ < ν₀` and `N` with the
volume hypotheses there is a background `W`, equal to a unitary `g ≠ 1` near `1` on the link
`(0, μ₀)` and to `1` on every other link, such that in the same example: the plaquette of `W` at
the origin in the plane `(μ₀, ν₀)` is `g ≠ 1`; both ends of the link `(0, μ₀)` lie in the block of
the origin, the first block of the bond `(1, 0, μ₀)` of the level one; the geometry is a
multiscale geometry; `T = Δ_a` is positive definite, the rows of the averages `Qb` are
independent, and for every datum `B'` the least value of `⟨x, T x⟩` on `{x | Qb x = B'}` is
`⟨B', (Qb T⁻¹ Qb*)⁻¹ B'⟩`, with `⟨δ, T H₀ B'⟩ = 0` whenever `Qb δ = 0`
(`exists_isLeast_constrainedMinimizer_gaugeComplementHessian_of_plaquette` at the plaquette bound
of `W`).

Exercises: (i) premise satisfiability of
`exists_isLeast_constrainedMinimizer_gaugeComplementHessian_of_plaquette`, hence of
`injective_vecMul_towerLevelLineSum_of_isUnit` through `exists_isUnit_stepFaceBlock_levelFieldN`,
jointly at one background, with the regime-dependent premise (the plaquette bound) compiled as an
implication of the size of `g - 1`; (iii) non-degeneracy: the background is curved, its plaquette
at the origin is not `1`, stated in the same example, and the curved link lies in the first block
of the bond `(1, 0, μ₀)`, whose row of `Qb` reads only links with both ends in its two blocks
(`towerBlockSumAverage_apply_congr_of_towerIndex`). Not (ii). NOT shown: that the entries of `Qb`
at `W` differ from those at `1`; depth above one; `R ≠ 0`. -/
theorem constrainedMinimizer_gaugeComplementHessian_witness [Nonempty κ] {L N : ℕ} [NeZero L]
    [NeZero N] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    (hN2 : 2 * (8 * Fintype.card ι + 6 + 1) ≤ N) (hNR : 2 * stepFrameRadius ι L < L * N) :
    let Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)) := fun j ↦ if j = 1 then univ.filter
      (fun x : ι → ZMod (towerSize L N 1) ↦ blockCorner L 1 x = 0) else univ
    ∃ W : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ),
      let Q' := cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L N 1 contourFamily 1 Ω W c z 𝒜)
      let D := (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
        (Subtype.val : {x : (ι → ZMod (towerSize L N 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N 1)))} → _)
      let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L N 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L N 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
                ℝ) : ℂ))
      let T := torusHessianMatrix b τᵣ W + D * multiscaleLandauProjection univ L 1 Ω
          (fun l ↦ 𝒜 (W l)) Q' 1 * Dᴴ +
        Qbᴴ * diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 : ℝ) : ℂ)) * Qb
      plaquetteHolonomy (Pi.single · 1) W ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L N 1)) ι, l ≠ ⟨0, μ₀⟩ → W l = 1) ∧
      blockCorner L 1 (0 : ι → ZMod (towerSize L N 1)) = 0 ∧
      blockCorner L 1 (Pi.single μ₀ 1 : ι → ZMod (towerSize L N 1)) = 0 ∧
      IsLevelBond (univ : Finset (ι → ZMod (towerSize L N 1))) L 1 Ω 1 0 μ₀ ∧
      IsMultiscaleGeometry L 1 Ω ∧ T.PosDef ∧ Function.Injective Qb.vecMul ∧
      ∀ B : LevelBond (univ : Finset (ι → ZMod (towerSize L N 1))) L 1 Ω × κ → ℂ,
        IsLeast ((fun x ↦ star x ⬝ᵥ T *ᵥ x) '' {x | Qb *ᵥ x = B})
          (star B ⬝ᵥ (Qb * T⁻¹ * Qbᴴ)⁻¹ *ᵥ B) ∧
        ∀ δ, Qb *ᵥ δ = 0 → star δ ⬝ᵥ T *ᵥ (constrainedMinimizer T⁻¹ Qb *ᵥ B) = 0 := by
  intro Ω
  have : Nonempty ι := ⟨μ₀⟩
  have hn : towerSize L N 1 = L * N := by rw [towerSize_eq, pow_one]
  have hL1 : 1 ≤ L := by omega
  have hLN : 1 < L * N := lt_of_lt_of_le (by omega : 1 < L) (Nat.le_mul_of_pos_right L (by omega))
  have hLn : L ∣ towerSize L N 1 := by
    rw [hn]
    exact dvd_mul_right L N
  have hgeom : IsMultiscaleGeometry L 1 Ω := isMultiscaleGeometry_blockOfOrigin hL1 hLn
  have h1T : (1 : ZMod (towerSize L N 1)) ≠ 0 := by
    intro h
    have e := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, hn, Nat.mod_eq_of_lt hLN] at e
    exact one_ne_zero e
  obtain ⟨ϱ₀, ε, hε, H⟩ :=
    exists_isLeast_constrainedMinimizer_gaugeComplementHessian_of_plaquette b τ htr hb
      (ι := ι) (κ := κ) hL one_pos
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  obtain ⟨g, g', hg, -, hgh⟩ := exists_unitary_fin_two_mul_ne (r := ε / (4 * (L : ℝ) ^ 2))
    (div_pos hε (by positivity))
  have hg1 : g ≠ 1 := fun h1 ↦ hgh (by rw [h1, one_mul, mul_one])
  obtain ⟨W, hW⟩ : ∃ W : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
      unitary (Matrix (Fin 2) (Fin 2) ℂ), W = fun l ↦
        if l = (⟨0, μ₀⟩ : LatticeLink (ι → ZMod (towerSize L N 1)) ι) then g else 1 :=
    ⟨_, rfl⟩
  have hWl : ∀ l, ‖((W l : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
      ε / (4 * (L : ℝ) ^ 2) := fun l ↦ by
    by_cases hl : l = ⟨0, μ₀⟩
    · simp only [hW, ite_eq_left hl]
      exact hg
    · simp only [hW, ite_eq_right hl, OneMemClass.coe_one, sub_self, norm_zero]
      exact div_nonneg hε.le (by positivity)
  have hpl : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε * (((L : ℝ) ^ 1)⁻¹) ^ 2 := fun p ↦ by
    refine (norm_plaquetteHolonomy_sub_one_le_four_mul _ W hWl p).trans (le_of_eq ?_)
    calc 4 * (ε / (4 * (L : ℝ) ^ 2)) = ε / (L : ℝ) ^ 2 := by
          rw [← mul_div_assoc, mul_div_mul_left _ _ (four_ne_zero : (4 : ℝ) ≠ 0)]
      _ = ε * (((L : ℝ) ^ 1)⁻¹) ^ 2 := by rw [pow_one, inv_pow, div_eq_mul_inv]
  have h4L : 4 * L ^ 1 ≤ towerSize L N 1 := by
    rw [hn, pow_one, mul_comm 4 L]
    exact Nat.mul_le_mul_left L (by omega)
  have Hc := H N 1 hN hN2 hNR 1 Ω le_rfl hgeom h4L ϱ₀ le_rfl
    (fun j h1 h2 ↦ absurd h2 (by omega)) W hpl _ rfl _ rfl
  have hc0 : blockCorner L 1 (0 : ι → ZMod (towerSize L N 1)) = 0 := by
    funext ν
    simp only [blockCorner, Pi.zero_apply, ZMod.val_zero, Nat.zero_div, zero_mul, Nat.cast_zero]
  have hc1 : blockCorner L 1 (Pi.single μ₀ 1 : ι → ZMod (towerSize L N 1)) = 0 := by
    funext ν
    have hv : ((Pi.single μ₀ 1 : ι → ZMod (towerSize L N 1)) ν).val < L ^ 1 := by
      by_cases h : ν = μ₀
      · subst h
        rw [Pi.single_eq_same, ZMod.val_one_eq_one_mod, pow_one]
        exact (Nat.mod_le 1 _).trans_lt (by omega)
      · rw [Pi.single_eq_of_ne h, ZMod.val_zero]
        exact pow_pos (by omega) 1
    simp only [blockCorner, Pi.zero_apply]
    rw [Nat.div_eq_of_lt hv, zero_mul, Nat.cast_zero]
  have hmem : (0 : ι → ZMod (towerSize L N 1)) ∈ Ω 1 := by
    change (0 : ι → ZMod (towerSize L N 1)) ∈
      univ.filter (fun x : ι → ZMod (towerSize L N 1) ↦ blockCorner L 1 x = 0)
    exact mem_filter.2 ⟨mem_univ _, hc0⟩
  have hlay : layer 1 Ω (0 : ι → ZMod (towerSize L N 1)) = 1 :=
    Nat.findGreatest_eq_iff.2 ⟨le_rfl, fun _ ↦ hmem, fun n h1 h2 ↦ absurd h2 (by omega)⟩
  have hlev : IsLevelBond (univ : Finset (ι → ZMod (towerSize L N 1))) L 1 Ω 1 0 μ₀ :=
    ⟨hc0, fun x _ ↦ layer_le _ _ _, fun x _ ↦ layer_le _ _ _, Or.inl hlay, Or.inl (mem_univ _)⟩
  have hcurv : plaquetteHolonomy (Pi.single · 1) W ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 := by
    rw [hW, plaquetteHolonomy_ite_link_eq h1T hμν 0 g]
    exact hg1
  refine ⟨W, ?_⟩
  intro Q' D Qb T
  exact ⟨hcurv, fun l hl ↦ by simp only [hW, ite_eq_right hl], hc0, hc1, hlev, hgeom, Hc.1,
    Hc.2.1, fun B ↦ ⟨(Hc.2.2.2 B).2.1, (Hc.2.2.2 B).2.2.2⟩⟩


/-- Said first: a WITNESS, at the colour algebra of the complex `2 × 2` matrices with `b`, `τ`
orthonormal for the real part of a positive trace; depth `K = k` for every `k`, every domain the
whole torus, `a = 1`; the print's averages at the contour family read as the carrier's (T. Bałaban,
CMP 99 (1985), 389, (3.15)); all links of the torus in the place of a domain with Dirichlet
conditions (p. 417).

**CMP 102 (129) at the layered plaquette bound, at a curved background**: for `L ≥ 3`,
directions `μ₀ < ν₀` and every depth `k` there are a base `N + 1` and a background `W` of `2 × 2`
unitaries whose plaquette in the plane `(μ₀, ν₀)` is not `1` at any site, such that in the same
example `T = Δ_a` is positive definite, the rows of `Qb` are independent, and for every datum `B'`
`Qb H₀ B' = B'` and the least value of `⟨x, T x⟩` on `{x | Qb x = B'}` is
`⟨B', (Qb T⁻¹ Qb*)⁻¹ B'⟩`
(`exists_isLeast_constrainedMinimizer_gaugeComplementHessian_of_layerScale` at `N = ν₀` and the
field of `exists_const_plaquetteHolonomy_le_and_ne` at `η = ε₁ L^{-2k}`).

Exercises: (i) premise satisfiability of the theorem, jointly, at one curved background, with the
regime-dependent premise (the layered plaquette bound) compiled from the size of the field and
`layer_const_univ`; (iii) non-degeneracy: the curvature at every site of the plane `(μ₀, ν₀)` is
stated in the same example. Not (ii). NOT shown: a geometry with several layers (the domains are
constant, so the layered bound is the uniform one at the scale `L^k`). -/
theorem constrainedMinimizer_gaugeComplementHessian_layerScale_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) (k : ℕ) :
    ∃ (N : ℕ) (W : LatticeLink (ι → ZMod (towerSize L (N + 1) k)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) k)) := fun _ ↦ univ
      let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) k))) L k Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) k)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b k) (levelBasis b (k - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (k - r.1.1.1.1))
              (⟨towerIndex L (N + 1) k (k - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      let T : Matrix (((ι → ZMod (towerSize L (N + 1) k)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) k)) × ι) × κ) ℂ :=
        torusHessianMatrix b τᵣ W +
          (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) k)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) k)))} → _) *
            multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) k contourFamily k Ω W c z 𝒜)) 1 *
            ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ +
          Qbᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 : ℝ) : ℂ)) * Qb
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      T.PosDef ∧ Function.Injective Qb.vecMul ∧
      ∀ B : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) k))) L k Ω × κ → ℂ,
        Qb *ᵥ (constrainedMinimizer T⁻¹ Qb *ᵥ B) = B ∧
        IsLeast ((fun x ↦ star x ⬝ᵥ T *ᵥ x) '' {x | Qb *ᵥ x = B})
          (star B ⬝ᵥ (Qb * T⁻¹ * Qbᴴ)⁻¹ *ᵥ B) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨ϱ₀, ε₁, ν₀, hε₁, H⟩ :=
    exists_isLeast_constrainedMinimizer_gaugeComplementHessian_of_layerScale b τ htr hb
      (ι := ι) (κ := κ) hL one_pos
  have hls : ∀ x, layerScale L k
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (ν₀ + 1) k)))) x = (L : ℝ) ^ k :=
    fun x ↦ by
      unfold layerScale
      rw [layer_const_univ]
  obtain ⟨W, h1, -, h3⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (X := ι → ZMod (towerSize L (ν₀ + 1) k)) (Pi.single · 1) hμν
    (η := ε₁ / ((L : ℝ) ^ k) ^ 2)
    (div_pos hε₁ (pow_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) 2))
  have hgeom : IsMultiscaleGeometry L k
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (ν₀ + 1) k)))) :=
    isMultiscaleGeometry_const_univ (Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
      ⟨ν₀ + 1, towerSize_eq k⟩
  refine ⟨ν₀, W, ?_⟩
  intro Ω Qb T
  have Hc := H (ν₀ + 1) k (Nat.le_succ ν₀) k (fun _ ↦ univ) le_rfl hgeom ϱ₀ le_rfl
    (fun _ _ _ x hx ↦ absurd (mem_univ x) hx) W (fun p ↦ by rw [hls]; exact h1 p) Qb rfl T rfl
  exact ⟨h3, Hc.1, Hc.2.1, fun B ↦ ⟨(Hc.2.2.2 B).1, (Hc.2.2.2 B).2.1⟩⟩

end Witness

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

section LaplacianRows

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

attribute [local instance] instDecidableEqLevelBondRows

open scoped Matrix.Norms.L2Operator in
/-- **The value, covariant gradient and `Δ_U G` inequalities of CMP 99b (3.42) (entries 1, 2 and
4) for every uniformly averaging frame family, a class of rows and a Hermitian local part in the
sup form** (REDUCTION of T. Bałaban, CMP 99 (1985), 389, (3.42), entries 1, 2 and 4, p. 397, to
the hypotheses on the rows `Q` and on `E` below and the regime; everything else proved; AGAINST
THE PRINT, FIRST: Theorem 3.3, p. 399, states (3.42) for `G` on a domain `Ω₀` with Dirichlet
conditions on `Ω₀ᶜ`, here the torus; the plaquettes only, in the place of (3.35); the print
states the fourth entry for `G₀ = (Δ + D R D* + Q* a Q)⁻¹` (pp. 421–422) and not for `G`, `G₁`
(Theorem 3.12, p. 423); here it is stated for every Hermitian `E` in the sup form: at
`E = Δ - ½ Cᴴ C` (`hessianCurlDefect`) and the print's averages the operator `T` is the print's
`Δ_a = G₀⁻¹` of (3.111), p. 417, and at every other `E` the statement goes beyond the print):
the frame theorem `IsUniformAveragingFrame.exists_laplacian_inv_add_le_local` at the rows `Q`, the
averaged part `0` and the local part `E`, every premise discharged from the hypotheses on `Q` and
`E` as in `IsUniformAveragingFrame.exists_pointwise_inv_add_le_of_rows` (the same constants, the
same hypotheses, the same regime). The third bound is
`‖(Δ₁(U) T⁻¹ f)(x, ν')‖ ≤ F₄ M₀ e^{-(μ/4) D(r(x), c)}`, `Δ₁(U) = ½ curlᴴ curl + D Dᴴ` at
`ρ ∘ φ ∘ U`, with no scale factor, `F₄` the constant of the frame theorem at `v_E = 0`, the row
sums `√#κ L² e` and the range `R L + 2 d` of the local part. Regime-dependent premises: those of
`IsUniformAveragingFrame.exists_pointwise_inv_add_le_of_rows`. -/
theorem IsUniformAveragingFrame.exists_laplacian_inv_add_le_of_rows [NeZero L]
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
      let F₄ : ℝ := 1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ *
          Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * (((R : ℝ) + 1) * L + Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
                Real.exp (σ * (((R : ℝ) + 1) * L + Fintype.card ι))) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) +
        Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * e) *
          Real.exp (μ / 4 * ((R : ℝ) * L + 2 * Fintype.card ι)) *
          (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀)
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
      (∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (F₀ * M₀) *
          layerScale L k Ω x *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c))) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ (φ (U l))))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ (φ (U l)))) +
          torusDiffMatrix (fun l ↦ ρ (φ (U l))) * (torusDiffMatrix (fun l ↦ ρ (φ (U l))))ᴴ) *ᵥ
          fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        F₄ * M₀ * Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  obtain ⟨c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, h0, h1, h2, h3, h4, h5, h6, h7, H⟩ :=
    hΦ.exists_laplacian_inv_add_le_local hγ hε₁ hC₀ hCρ hρ hL ha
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
/-- **Witness of the hypotheses of `IsUniformAveragingFrame.exists_laplacian_inv_add_le_of_rows`,
jointly**: at the data of `exists_pointwise_inv_add_le_of_rows_contourFrame_const_univ` (the frame
family of the print's average in a representation `ρ`, the tower torus of side `N L^k` for every
`N ≥ ν₀` with `N ≥ 4`, the constant domains `Ω j = univ`, the trivial gauge field with `ε = 0`,
the rows `Q = Q(1)` at `R = d + 1`, `W_c = 1`, `q₂ = 0`, `K_Q = 1`, `E = 0`, `e = 0`, and the same
rates, budget rate and separation; the two theorems have the same hypotheses) all the hypotheses
hold together, for every depth `k`, ordering `o` and contour family `F`; the conclusion's first
conjunct is stated.
Exercises: (i) premise satisfiability only. The smallness of `q₂`, `e`, `ε`, `t` and `μ` and the
size of `ϱ` are regime-dependent. -/
theorem exists_laplacian_inv_add_le_of_rows_contourFrame_const_univ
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
    H⟩ := hΦ.exists_laplacian_inv_add_le_of_rows hγ hε₀ hC hCρ hρ hL ha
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

end LaplacianRows

end LatticeGauge

namespace LatticeGauge.Multiscale

section LaplacianDensity

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

attribute [local instance] instDecidableEqLevelBondRows

/-- **The colour vectors of a column of `Q_meanᴴ` for a class of rows decay from the anchor**
(one geometry; the source of the cell summation of the density endpoints of `G Q_meanᴴ`): on a
multiscale geometry with `2 (R + 1) L ≤ ϱ`, if the rows `u` of `Q` read only the bonds within
graph distance `R m_u` of their corners and have colour blocks at most `K_Q m_u`, `m_u = L^{j(u)}`,
`Q_mean = m^{-d-1} Q`, then for every rate `r ≥ 0` and every `g` living on one coarse bond `u` the
colour vector of `Q_meanᴴ g` at `(z, ν)` has norm at most
`K_Q e^{r R_D} m_u^{-d} ‖g‖ e^{-r D(r(z), a_u)}`, `R_D = (R + 1) L + d`, `a_u` the anchor of `u`
(`norm_euclideanField_conjTranspose_mulVec_le_of_block`,
`layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le`). -/
theorem norm_euclideanField_rowMean_conjTranspose_mulVec_le (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {R : ℕ} (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    {KQ : ℝ} (hKQ : 0 ≤ KQ)
    (hB1 : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (b : (ι → ZMod n) × ι),
      (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((𝕋).dist b.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0)
    (hB2b : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (b : (ι → ZMod n) × ι),
      ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (b, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ))
    {r : ℝ} (hr : 0 ≤ r) (u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    {g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ} (hg : ∀ r', g r' ≠ 0 → r'.1 = u)
    (z : ι → ZMod n) (ν : ι) :
    ‖euclideanField (fun b ↦ ((((diagonal (fun r' : LevelBond univ L k Ω × κ ↦
        (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) * Q).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ) *ᵥ g)
        ⟨b, Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
      KQ * Real.exp (r * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * √(∑ r', ‖g r'‖ ^ 2) *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z)
          (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
            else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hm : (0 : ℝ) < (L : ℝ) ^ (u.1.1.1 : ℕ) := pow_pos (by exact_mod_cast hL1) _
  have hG0 : 0 ≤ √(∑ r', ‖g r'‖ ^ 2) := Real.sqrt_nonneg _
  -- the mean-volume normalisation on one coarse bond
  have hdg : diagonal (fun r' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *ᵥ g =
      (((((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ) • g := by
    funext r'
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hr' : g r' = 0
    · simp [hr']
    · rw [hg r' hr']
  have hQm : ∀ q : (ι → ZMod n) × ι,
      euclideanField ((diagonal (fun r' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) * Q)ᴴ *ᵥ g) q =
      (((((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ) •
        euclideanField (Qᴴ *ᵥ g) q := by
    intro q
    rw [conjTranspose_lineMean_eq, ← mulVec_mulVec, hdg, mulVec_smul]
    ext i
    simp [euclideanField]
  -- the column of `Qᴴ` on the ball of the row
  have hcol : ∀ q : (ι → ZMod n) × ι, ‖euclideanField (Qᴴ *ᵥ g) q‖ ≤
      KQ * (L : ℝ) ^ (u.1.1.1 : ℕ) * Real.exp (r * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω q.1)
          (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
            else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
        √(∑ r', ‖g r'‖ ^ 2) := by
    intro q
    have hpos : 0 ≤ KQ * (L : ℝ) ^ (u.1.1.1 : ℕ) := mul_nonneg hKQ hm.le
    by_cases hq : (R : ℝ) * (L : ℝ) ^ (u.1.1.1 : ℕ) < ((𝕋).dist q.1 u.1.1.2 : ℝ)
    · have h0 := norm_euclideanField_conjTranspose_mulVec_le_of_block Q u hg q (K := 0)
        (le_of_eq (by rw [hB1 u q hq, _root_.norm_zero]))
      rw [zero_mul] at h0
      exact h0.trans (mul_nonneg (mul_nonneg (mul_nonneg hpos (Real.exp_pos _).le)
        (Real.exp_pos _).le) hG0)
    · have hgeo := (layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le hgeom hsep hR u
        (not_lt.1 hq)).2
      rw [layerDist_comm hL0] at hgeo
      have h1 := norm_euclideanField_conjTranspose_mulVec_le_of_block Q u hg q (hB2b u q)
      have he : 1 ≤ Real.exp (r * (((R : ℝ) + 1) * L + Fintype.card ι)) *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω q.1)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have := mul_le_mul_of_nonneg_left hgeo hr
        linarith
      calc ‖euclideanField (Qᴴ *ᵥ g) q‖
          ≤ KQ * (L : ℝ) ^ (u.1.1.1 : ℕ) * √(∑ r', ‖g r'‖ ^ 2) := h1
        _ ≤ KQ * (L : ℝ) ^ (u.1.1.1 : ℕ) * √(∑ r', ‖g r'‖ ^ 2) *
            (Real.exp (r * (((R : ℝ) + 1) * L + Fintype.card ι)) *
              Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω q.1)
                (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
                  else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n))))) :=
          le_mul_of_one_le_right (mul_nonneg hpos hG0) he
        _ = _ := by ring
  -- the source of the cell summation
  have hkey : (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ *
      (L : ℝ) ^ (u.1.1.1 : ℕ) = (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ := by
    rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hm.ne', mul_one]
  change ‖euclideanField ((diagonal (fun r' : LevelBond univ L k Ω × κ ↦
      (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) * Q)ᴴ *ᵥ g)
    (z, ν)‖ ≤ _
  rw [hQm (z, ν), norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hcol (z, ν)) (by positivity)).trans_eq ?_
  calc (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ *
        (KQ * (L : ℝ) ^ (u.1.1.1 : ℕ) * Real.exp (r * (((R : ℝ) + 1) * L + Fintype.card ι)) *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
          √(∑ r', ‖g r'‖ ^ 2))
      = KQ * Real.exp (r * (((R : ℝ) + 1) * L + Fintype.card ι)) *
          ((((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ *
            (L : ℝ) ^ (u.1.1.1 : ℕ)) * √(∑ r', ‖g r'‖ ^ 2) *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) := by
        ring
    _ = _ := by rw [hkey]

omit [DecidableEq κ] in
/-- **The cell summation of an additive read-out of the `1`-forms** (one geometry; the step from
the sources of one cell to a source decaying from a corner, for any read-out): if an additive map
`Φ` of the colour `1`-forms of the torus has `‖Φ f‖ ≤ C M₀ w e^{-δ D(y, c')}` on every `f` living
on the cell of a corner `c'` with colour vectors of norm at most `M₀`, then
`‖Φ f‖ ≤ C K w A e^{-s D(y, c)}` on every `f` whose colour vectors are at most
`A e^{-r D(r(z), c)}`, for every output rate `0 ≤ s ≤ r` with
`∑_{corners c'} e^{-(δ - s) D(y, c')} ≤ K` (`norm_le_of_cells` on the colour fields of the
sites). -/
theorem norm_le_of_cells_of_bondOn (hgeom : IsMultiscaleGeometry L k Ω) {V : Type*}
    [NormedAddCommGroup V] (Φ : (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) → V)
    (hΦ : ∀ f₁ f₂, Φ (f₁ + f₂) = Φ f₁ + Φ f₂) {C w δ : ℝ} (hC : 0 ≤ C) (hw : 0 ≤ w)
    {y : ι → ZMod n}
    (hA : ∀ c' : ι → ZMod n, layerCorner L k Ω c' = c' →
      ∀ f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c') → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ‖Φ f‖ ≤ C * M₀ * w * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y c')))
    {r s K : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hκ : ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦ layerCorner L k Ω c' = c'),
      Real.exp (-((δ - s) * layerDist 𝕋 (L : ℝ) k Ω y c')) ≤ K)
    (c : ι → ZMod n) (f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) {A : ℝ}
    (hf : ∀ (z : ι → ZMod n) (ν : ι),
      ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
        A * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (hA0 : 0 ≤ A) :
    ‖Φ f‖ ≤ C * K * w * A * Real.exp (-(s * layerDist 𝕋 (L : ℝ) k Ω y c)) := by
  let W : ((ι → ZMod n) → ι → 𝔼) → BondOn (univ : Finset (ι → ZMod n)) κ → ℂ :=
    fun g i ↦ g i.1.1.1 i.1.1.2 i.1.2
  have hWadd : ∀ g h : (ι → ZMod n) → ι → 𝔼, W (g + h) = W g + W h :=
    fun g h ↦ funext fun _ ↦ rfl
  let Ψ : ((ι → ZMod n) → ι → 𝔼) →+ V := AddMonoidHom.mk' (fun g ↦ Φ (W g))
    (fun g h ↦ by rw [hWadd]; exact hΦ _ _)
  have hK : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) → ι → 𝔼) (M : ℝ),
      (∀ z, g z ≠ 0 → layerCorner L k Ω z = c') → (∀ z, ‖g z‖ ≤ M) →
      ‖Ψ g‖ ≤ C * w * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y c')) * M := by
    intro c' hc' g M hg hgM
    have hsupp : ∀ i, W g i ≠ 0 → layerCorner L k Ω i.1.1.1 = c' := fun i hi ↦
      hg i.1.1.1 fun h0 ↦ hi (by
        change g i.1.1.1 i.1.1.2 i.1.2 = 0
        rw [h0]
        simp)
    have hbd : ∀ q : (ι → ZMod n) × ι,
        ‖euclideanField (fun b ↦ W g ⟨b, Or.inl (mem_univ _)⟩) q‖ ≤ M := by
      intro q
      have he : euclideanField (fun b ↦ W g ⟨b, Or.inl (mem_univ _)⟩) q = g q.1 q.2 := by
        ext i
        rfl
      rw [he]
      exact (norm_le_pi_norm (g q.1) q.2).trans (hgM q.1)
    have h1 : ‖Φ (W g)‖ ≤ C * M * w * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y c')) :=
      hA c' hc' (W g) hsupp M hbd
    exact h1.trans_eq (by ring)
  let F : (ι → ZMod n) → ι → 𝔼 := fun z ν ↦
    euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (z, ν)
  have hWF : W F = f := funext fun _ ↦ rfl
  have hF : ∀ z, ‖F z‖ ≤
      A * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := fun z ↦
    (pi_norm_le_iff_of_nonneg (mul_nonneg hA0 (Real.exp_pos _).le)).2 fun ν ↦ hf z ν
  have hval := norm_le_of_cells hgeom Ψ hw hC hK hs hsr hκ c hF
  have hΨ : Ψ F = Φ f := by
    change Φ (W F) = Φ f
    rw [hWF]
  rw [hΨ] at hval
  exact hval
/-- **Reduction of an additive read-out of the density kernel of the constrained minimiser for any
rows to that of `G Q_meanᴴ` and the blocks of the coarse inverse** (one geometry; the convolution
of `norm_le_of_constrainedMinimizer_mul_mulVec_of_bounds` with the line sums replaced by any matrix
`Q` of averages on the bonds of the levels): for any `G` on the bonds, `Q_mean = m^{-d-1} Q`,
`m_c = L^{j(c)}` and an additive read-out `Φ` of the bond fields, if
`‖Φ(G Q_meanᴴ g')‖ ≤ A w m_u^{-d} e^{-δ D(y, a_u)} ‖g'‖` for every `g'` living on one coarse bond
`u` and the colour blocks of `m (Q G Qᴴ)⁻¹ m` are at most
`B m_c⁻² m_{c'}^{-d} e^{-ρ D(a_c, a_{c'})}`,
then under `8 θ ≤ r = min δ ρ` and the counting condition at `r/2` the density kernel `H m` of
`H = G Qᴴ (Q G Qᴴ)⁻¹` obeys `‖Φ(H m g)‖ ≤ A B L² (2 d κ_{r/2}) w ℓ(y)⁻² m_c^{-d}
e^{-(r/4) D(y, a_c)} ‖g‖` (`constrainedMinimizer_mul_diagonal_eq` and
`norm_le_of_density_mulVec_inv_lineCovariance`). -/
theorem norm_le_of_constrainedMinimizer_mul_mulVec_of_rowBounds
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    {V : Type*}
    [SeminormedAddCommGroup V] (Φ : (((ι → ZMod n) × ι) × κ → ℂ) → V)
    (hΦ : ∀ v₁ v₂, Φ (v₁ + v₂) = Φ v₁ + Φ v₂) {A B δ ρ w : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : 0 ≤ w) (hδ : 0 < δ) (hρ : 0 < ρ) (hθ : 8 * (Real.log L / (ϱ - 1)) ≤ min δ ρ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ min δ ρ / 2 / 2 * (ϱ - 1)) (y : ι → ZMod n)
    (hG : ∀ c (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ),
      (∀ r, g r ≠ 0 → r.1 = c) →
      ‖Φ (fun b ↦ ((G * ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
          (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
            Q).submatrix id Subtype.val)ᴴ) *ᵥ g)
          ⟨b, Or.inl (mem_univ _)⟩)‖ ≤
        A * w * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
          √(∑ r, ‖g r‖ ^ 2))
    (hC : ∀ c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      blockNorm Prod.fst Prod.fst
        (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *
          (Q.submatrix id Subtype.val * G *
            (Q.submatrix id Subtype.val)ᴴ)⁻¹ *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) c c' ≤
        B * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ * (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(ρ * layerDist 𝕋 (L : ℝ) k Ω
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
            (if layer k Ω c'.1.1.2 = c'.1.1.1 then c'.1.1.2
              else c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n)))))
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    {g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ} (hg : ∀ r, g r ≠ 0 → r.1 = c) :
    ‖Φ (fun b ↦ ((constrainedMinimizer G
        (Q.submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩)‖ ≤
      A * B * (L : ℝ) ^ 2 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (min δ ρ / 2)) * w *
        (layerScale L k Ω y ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(min δ ρ / 4 * layerDist 𝕋 (L : ℝ) k Ω y
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2) := by
  have hL : 0 < L := hgeom.one_le
  have hm : ∀ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ,
      (L : ℝ) ^ (r.1.1.1.1 : ℕ) ≠ 0 := fun r ↦ (pow_pos (by exact_mod_cast hL) _).ne'
  set M := G * ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
    (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
      Q).submatrix id Subtype.val)ᴴ with hM
  have hsub : (diagonal (fun r : LevelBond univ L k Ω × κ ↦
      (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
        Q).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) =
      diagonal (fun r : LevelBond univ L k Ω × κ ↦
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
        Q.submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) := by
    rw [submatrix_mul _ _ _ _ _ Function.bijective_id, submatrix_id_id]
  have hv := constrainedMinimizer_mul_diagonal_eq G
    (Q.submatrix id Subtype.val) _ hm (Fintype.card ι)
  rw [← hsub, ← hM] at hv
  rw [hv, ← mulVec_mulVec g (M * _), ← mulVec_mulVec _ M]
  have hadd : ∀ g₁ g₂ : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      Φ (fun b ↦ (M *ᵥ (g₁ + g₂)) ⟨b, Or.inl (mem_univ _)⟩) =
        Φ (fun b ↦ (M *ᵥ g₁) ⟨b, Or.inl (mem_univ _)⟩) +
          Φ (fun b ↦ (M *ᵥ g₂) ⟨b, Or.inl (mem_univ _)⟩) := by
    intro g₁ g₂
    have he : (fun b ↦ (M *ᵥ (g₁ + g₂)) ⟨b, Or.inl (mem_univ _)⟩) =
        (fun b ↦ (M *ᵥ g₁) ⟨b, Or.inl (mem_univ _)⟩) +
          fun b ↦ (M *ᵥ g₂) ⟨b, Or.inl (mem_univ _)⟩ := by
      funext b
      simp [mulVec_add]
    rw [he, hΦ]
  have hrs : ∀ u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      layerScale L k Ω (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
        else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)) =
        (L : ℝ) ^ (u.1.1.1 : ℕ) := fun u ↦ by
    rw [layerScale, (layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2).1]
  have hrc := fun u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
    layerCorner_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2
  have hfib := card_filter_anchor_eq_le (S := (univ : Finset (ι → ZMod n))) hgeom
  exact norm_le_of_density_mulVec_inv_lineCovariance hgeom hϱ hsep
    (fun g' ↦ Φ (fun b ↦ (M *ᵥ g') ⟨b, Or.inl (mem_univ _)⟩)) hadd _ hrs hrc hfib hA hB hw hδ hρ
    hθ hcond y hG _ hC c hg
/-- **The covariant Laplacian of each component from `Δ₁(U)` and the value** (one geometry; the
Weitzenböck formula `half_curl_add_diff_mulVec_apply` read at a decaying field): on a geometry
whose layers grow by at most one per step, if the plaquettes of `U` are within `κ₀ ℓ(p)⁻²` of `1`,
a field `u` has `‖u(z, μ)‖ ≤ N ℓ(z)² e^{-r D(r(z), c)}` and
`‖(Δ₁(U) u)(z, μ)‖ ≤ F e^{-r D(r(z), c)}`, `Δ₁(U) = ½ curlᴴ curl + D Dᴴ`, then the covariant
Laplacian `D_Uᴴ D_U` of each component has
`‖(D_Uᴴ D_U u_ν)(x)‖ ≤ (F + d L² κ₀ e^{r (2 d + 2)} N) e^{-r D(r(x), c)}`, with no scale factor
(`norm_euclideanField_curvature_mulVec_le_of_decay` for `Δ₁(U) - ⊕_ν D_Uᴴ D_U`). -/
theorem norm_euclideanField_componentwiseLaplacian_mulVec_le_of_decay
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {r : ℝ} (hr : 0 ≤ r) {c : ι → ZMod n} {u : ((ι → ZMod n) × ι) × κ → ℂ} {N F : ℝ}
    (hN : 0 ≤ N)
    (hu : ∀ z μ, ‖euclideanField u (z, μ)‖ ≤ N * layerScale L k Ω z ^ 2 *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (hΔ : ∀ z μ, ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
        ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
        torusDiffMatrix U * (torusDiffMatrix U)ᴴ) *ᵥ u) (z, μ)‖ ≤
      F * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
        ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ u)
        (x, ν)‖ ≤
      (F + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) * N) *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  have hK := norm_euclideanField_curvature_mulVec_le_of_decay hgeom hadj hκ₀ hU hr hN hu x ν
  rw [← sub_sub_cancel (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
      covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ)
    (of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
      ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0),
    sub_mulVec, euclideanField_sub]
  exact (norm_sub_le _ _).trans ((add_le_add (hΔ x ν) hK).trans_eq (by ring))
/-- Said first: a REDUCTION at one geometry, in the carrier's normalisation of the density kernel
`H m`, `m_c = L^{j(c)}` (as the value bound
`IsUniformAveragingFrame.exists_norm_constrainedMinimizer_mul_mulVec_le_of_rows`), not the print's
normalisation `(L^{j}η)⁻¹` of `H₀` in (129); the premises named first are the cell bounds of `T⁻¹`
(entries 1 and 4 of CMP 99 (3.42): the conclusion of
`IsUniformAveragingFrame.exists_laplacian_inv_add_le_of_rows` at a class of rows) and the blocks of
the coarse inverse (CMP 99 (3.132) in the print's weights: the conclusion of
`IsUniformAveragingFrame.exists_blockNorm_scale_inv_lineCovariance_scale_le_of_rows`).

**The covariant Laplacian of the density kernel of the constrained minimiser decays with the
weight `ℓ⁻²`** (the localised kernel of T. Bałaban, CMP 102 (1985), 277, (130), p. 298,
`|(Δ_{U₀} H₀)(x, y')| ≤ B₀ (L^jη)^{-3} (L^{j'}η)^{-d} e^{-δ₀ d(y, y')}`, at one geometry): on a
multiscale geometry separated at `ϱ > 1` whose layers grow by at most one per step, for a field
`U` with plaquettes within `κ₀ ℓ(p)⁻²` of `1` (no smallness), rows `Q` reading the ball of radius
`R m_c` of their corners with colour blocks at most `K_Q m_c`, `2 (R + 1) L ≤ ϱ`, if `T⁻¹` sends
every source on the cell of a corner `c'` with colour vectors at most `M₀` to a field with value
at most `C_v M₀ ℓ(z)² e^{-δ D(r(z), c')}` and `Δ₁(U)` at most `C₁ M₀ e^{-δ D(r(z), c')}`
(`Δ₁(U) = ½ curlᴴ curl + D Dᴴ`), and the colour blocks of `m (Q T⁻¹ Qᴴ)⁻¹ m` are at most
`B m_c⁻² m_{c'}^{-d} e^{-ρ D(a_c, a_{c'})}`, then for every rate `s > 0` with
`∑_{corners c'} e^{-(δ - s) D(y, c')} ≤ K` at every `y`, `8 θ ≤ min s ρ` and the counting
condition at `min s ρ / 2`, the covariant Laplacian `D_Uᴴ D_U` of the component `ν` of `H m g`,
`H = T⁻¹ Qᴴ (Q T⁻¹ Qᴴ)⁻¹`, `g` living on one coarse bond `c`, has at `x` the bound
`C₄ K K_Q e^{s R_D} B L² (2 d κ_{min s ρ / 2}) ℓ(x)⁻² m_c^{-d} e^{-(min s ρ / 4) D(r(x), a_c)} ‖g‖`,
`C₄ = C₁ + d L² κ₀ e^{δ (2 d + 2)} C_v`, `R_D = (R + 1) L + d`, `a_c` the anchor of `c`. Proof:
on each cell `D_Uᴴ D_U = Δ₁(U) - 𝒦(U)` with the curvature term bounded by the value
(`norm_euclideanField_componentwiseLaplacian_mulVec_le_of_decay`); the cell summation on the
columns of `Q_meanᴴ` (`norm_le_of_cells_of_bondOn`,
`norm_euclideanField_rowMean_conjTranspose_mulVec_le`); the convolution with the blocks of the
coarse inverse (`norm_le_of_constrainedMinimizer_mul_mulVec_of_rowBounds`). -/
theorem norm_componentwiseLaplacian_constrainedMinimizer_mul_mulVec_le
    [Nonempty ι] (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (T : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn (univ : Finset (ι → ZMod n)) κ)
      ℂ) {Cv C₁ δ : ℝ} (hCv : 0 ≤ Cv) (hC₁ : 0 ≤ C₁) (hδ : 0 ≤ δ)
    (hT : ∀ c' : ι → ZMod n, layerCorner L k Ω c' = c' →
      ∀ f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c') → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (z : ι → ZMod n) (μ : ι),
      ‖euclideanField (fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (z, μ)‖ ≤
        Cv * M₀ * layerScale L k Ω z ^ 2 *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c')) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ) *ᵥ
          fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (z, μ)‖ ≤
        C₁ * M₀ * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c')))
    {R : ℕ} (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    {KQ : ℝ} (hKQ : 0 ≤ KQ)
    (hB1 : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (b : (ι → ZMod n) × ι),
      (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((𝕋).dist b.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0)
    (hB2b : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (b : (ι → ZMod n) × ι),
      ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (b, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ))
    {s K B ρ : ℝ} (hs : 0 < s) (hB : 0 ≤ B) (hρ : 0 < ρ)
    (hκ : ∀ y : ι → ZMod n,
      ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦ layerCorner L k Ω c' = c'),
        Real.exp (-((δ - s) * layerDist 𝕋 (L : ℝ) k Ω y c')) ≤ K)
    (hθ : 8 * (Real.log L / (ϱ - 1)) ≤ min s ρ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ min s ρ / 2 / 2 * (ϱ - 1))
    (hC : ∀ c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      blockNorm Prod.fst Prod.fst
        ((diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *
          ((Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) * T⁻¹ *
            (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ)⁻¹ *
          (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)))) c c' ≤
        B * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ * (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(ρ * layerDist 𝕋 (L : ℝ) k Ω
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
            (if layer k Ω c'.1.1.2 = c'.1.1.1 then c'.1.1.2
              else c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n)))))
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    {g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ} (hg : ∀ r, g r ≠ 0 → r.1 = c)
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
          ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ
        fun b ↦ ((constrainedMinimizer T⁻¹
          (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
          (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)))) *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
      (C₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (δ * (2 * Fintype.card ι + 2)) * Cv) *
        K * (KQ * Real.exp (s * (((R : ℝ) + 1) * L + Fintype.card ι))) * B * (L : ℝ) ^ 2 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (min s ρ / 2)) *
        (layerScale L k Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(min s ρ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2) := by
  have hK0 : 0 ≤ K := (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans (hκ x)
  have hC₄ : 0 ≤ (C₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ *
      Real.exp (δ * (2 * Fintype.card ι + 2)) * Cv) := by positivity
  -- the covariant Laplacian of `T⁻¹` on the sources of one cell
  have hcell : ∀ c' : ι → ZMod n, layerCorner L k Ω c' = c' →
      ∀ f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c') → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ‖euclideanField ((of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
            ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ
          fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        (C₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ *
          Real.exp (δ * (2 * Fintype.card ι + 2)) * Cv) * M₀ * 1 *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) := by
    intro c' hc' f hf M₀ hM
    have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM (0, Classical.arbitrary ι))
    have h := norm_euclideanField_componentwiseLaplacian_mulVec_le_of_decay hgeom hadj hκ₀ hU hδ
      (mul_nonneg hCv hM0) (fun z μ ↦ (hT c' hc' f hf M₀ hM z μ).1)
      (fun z μ ↦ (hT c' hc' f hf M₀ hM z μ).2) x ν
    exact h.trans_eq (by ring)
  have H := norm_le_of_constrainedMinimizer_mul_mulVec_of_rowBounds hgeom hϱ hsep T⁻¹ Q
    (fun v ↦ euclideanField ((of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
          ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ v)
      (x, ν))
    (fun v₁ v₂ ↦ by rw [mulVec_add, euclideanField_add])
    (A := (C₁ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ *
      Real.exp (δ * (2 * Fintype.card ι + 2)) * Cv) * K *
      (KQ * Real.exp (s * (((R : ℝ) + 1) * L + Fintype.card ι))))
    (w := 1) (by positivity) hB zero_le_one hs hρ hθ hcond (layerCorner L k Ω x)
    (fun c₀ g₀ hg₀ ↦ by
      rw [← mulVec_mulVec]
      refine (norm_le_of_cells_of_bondOn hgeom
        (fun f ↦ euclideanField ((of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
            ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ
          fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν))
        (fun f₁ f₂ ↦ by
          have e : (fun b : ((ι → ZMod n) × ι) × κ ↦ (T⁻¹ *ᵥ (f₁ + f₂)) ⟨b, Or.inl (mem_univ _)⟩) =
              (fun b : ((ι → ZMod n) × ι) × κ ↦ (T⁻¹ *ᵥ f₁) ⟨b, Or.inl (mem_univ _)⟩) +
                fun b : ((ι → ZMod n) × ι) × κ ↦ (T⁻¹ *ᵥ f₂) ⟨b, Or.inl (mem_univ _)⟩ := by
            rw [mulVec_add]
            rfl
          rw [e, mulVec_add, euclideanField_add])
        hC₄ zero_le_one hcell hs.le le_rfl (hκ (layerCorner L k Ω x)) _ _
        (norm_euclideanField_rowMean_conjTranspose_mulVec_le hgeom hsep hR Q hKQ hB1 hB2b hs.le
          c₀ hg₀)
        (by positivity)).trans_eq ?_
      ring)
    hC c hg
  rw [layerScale_layerCorner hgeom x] at H
  exact H.trans_eq (by ring)

end LaplacianDensity

section LaplacianRate

/-- **Regrouping a product bound**: `n ≤ a (F M) l E` gives `n ≤ a F M l E` (the value bound of the
cell inequalities of `T⁻¹` read with the constant `a F` in front of the size `M` of the source). -/
theorem le_mul_mul_mul_mul_of_le {n a F M l E : ℝ} (h : n ≤ a * (F * M) * l * E) :
    n ≤ a * F * M * l * E := by
  rwa [mul_assoc a F M]

/-- **A constant affine in a parameter is monotone in it**: for `k, s, Y, P ≥ 0` and `e ≤ e'`,
`Z + k (s e) Y P ≤ Z + k (s e') Y P` (the constant of the bound of `Δ₁(U) T⁻¹` is affine in the
constant `e` of the local part, with nonnegative slope). -/
theorem add_mul_mul_mul_le_of_le {Z k s e e' Y P : ℝ} (hk : 0 ≤ k) (hs : 0 ≤ s) (hY : 0 ≤ Y)
    (hP : 0 ≤ P) (he : e ≤ e') : Z + k * (s * e) * Y * P ≤ Z + k * (s * e') * Y * P :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hs) hk) hY) hP)

/-- **The constant of the covariant Laplacian of the density kernel at the rate `μ / 8`, a larger
cell constant and the energy `c ≤ c_*`**: a bound
`n ≤ (C₁ + X) K K_q (2 c L_p) L₂ (δ κ(r/2)) ℓ m e^{-(r/4) D} s` with `r = μ / 8`, `C₁ ≤ C₁*` and
`0 ≤ c ≤ c_*` gives the same bound at `C₁*`, `c_*` and the rate `μ / 8` (the shape of the bound of
`norm_componentwiseLaplacian_constrainedMinimizer_mul_mulVec_le`, `c` the energy constant of the
coarse covariance, `r` its rate, `C₁` the constant of `Δ₁(U) T⁻¹`). -/
theorem le_of_le_of_componentwiseLaplacian_rate_eq (κf : ℝ → ℝ)
    {n C₁ C₁s X K Kq c cs Lp L₂ dd r μ l md D s : ℝ} (hr : r = μ / 8) (hC₁ : C₁ ≤ C₁s)
    (hc : c ≤ cs) (hCX : 0 ≤ C₁ + X) (hK : 0 ≤ K) (hKq : 0 ≤ Kq) (hc0 : 0 ≤ c) (hLp : 0 ≤ Lp)
    (hL₂ : 0 ≤ L₂) (hdd : 0 ≤ dd * κf (μ / 8 / 2)) (hl : 0 ≤ l) (hmd : 0 ≤ md) (hs : 0 ≤ s)
    (h : n ≤ (C₁ + X) * K * Kq * (2 * c * Lp) * L₂ * (dd * κf (r / 2)) * l * md *
      Real.exp (-(r / 4 * D)) * s) :
    n ≤ (C₁s + X) * K * Kq * (2 * cs * Lp) * L₂ * (dd * κf (μ / 8 / 2)) * l * md *
      Real.exp (-(μ / 8 / 4 * D)) * s := by
  subst hr
  have hA : (C₁ + X) * K * Kq * (2 * c * Lp) ≤ (C₁s + X) * K * Kq * (2 * cs * Lp) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (add_le_add hC₁ le_rfl) hK) hKq)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) hLp)
      (mul_nonneg (mul_nonneg (by norm_num) hc0) hLp)
      (mul_nonneg (mul_nonneg (hCX.trans (add_le_add hC₁ le_rfl)) hK) hKq)
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA hL₂) hdd) hl) hmd) (Real.exp_pos _).le) hs)

end LaplacianRate

section LaplacianRegime

open scoped ComplexOrder Real

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

attribute [local instance] instDecidableEqLevelBondRows

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35); `L ≥ 3`; the part `E` of the class is `Δ' = Δ - ½ Cᴴ C` (`hessianCurlDefect`),
so that the operator is `Δ_a` of (3.111), p. 417. The print states the localised kernel (130) of
T. Bałaban, CMP 102 (1985), 277, p. 298, for `H₀` with the weights `(L^j η)^{-3} (L^{j'} η)^{-d}`;
here the covariant Laplacian `D_Uᴴ D_U` acts on each component of the density kernel `H m`
(`m = L^{j}`, the carrier's normalisation) with the weights `ℓ(x)⁻² m_u^{-d}`, not converted to
the print's.

**The covariant Laplacian of the density kernel of the constrained minimiser at the print's
averages, the Hessian and small plaquettes, with the rate and the constant chosen before the
volume**: for `L ≥ 3` and `a > 0` there are a rate `λ₂ > 0`, `C ≥ 0`, `ε_* > 0`, `ϱ_*` and
`ν_*`, depending on `d`, `L`, `a` and the colour algebra with `b`, `τ`, bound before the volume,
the depth, the geometry, the separation and the background, such that for every `g` living on one
coarse bond `u`: `‖(D_Uᴴ D_U (H m g))(x, ν)‖ ≤ C ℓ(x)⁻² m_u^{-d} e^{-λ₂ D(r(x), a_u)} ‖g‖` on each
component `ν`, `H = constrainedMinimizer T⁻¹ Qb`, `m_u = L^{j(u)}`, `a_u` the anchor of `u`.
Proof: `norm_componentwiseLaplacian_constrainedMinimizer_mul_mulVec_le` at the outputs of the class
theorems `IsUniformAveragingFrame.exists_laplacian_inv_add_le_of_rows` (the cell bounds of `T⁻¹`
and of `Δ₁(U) T⁻¹`) and
`IsUniformAveragingFrame.exists_blockNorm_scale_inv_lineCovariance_scale_le_of_rows` (the blocks
of `m (Qb T⁻¹ Qbᴴ)⁻¹ m`) at the contour frame of the adjoint representation, with the regime of
`exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le` (one decay rate `t` for the two
budgets, `μ ≤ 4 t_*`, the coarse rate at least `μ / 8`); the plaquettes of the adjoint
field are within `C_ad ε_* ℓ(p)⁻²` of `1`; the constant of `Δ₁(U) T⁻¹`, affine in the constant
`c_H ε` of `Δ'`, is taken at `ε_*`; `λ₂ = μ / 32`. -/
theorem exists_norm_laplacian_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ lam₁ C : ℝ, 0 < lam₁ ∧ 0 ≤ C ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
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
    ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
      (∀ r, g r ≠ 0 → r.1 = u) → ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ : ι),
      ‖euclideanField ((of fun z z' : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          if z.1.2 = z'.1.2 then ((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
            torusDiffMatrix (fun l ↦ 𝒜 (W l))) (z.1.1, z.2) (z'.1.1, z'.2) else 0) *ᵥ
        fun b' ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qb.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
          ⟨b', Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
        C * (layerScale L k Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(lam₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r, ‖g r‖ ^ 2) := by
  have hL2 : 2 ≤ L := by omega
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK1,
    hεK, H⟩ := hΦ.exists_laplacian_inv_add_le_of_rows hγ hε₀ hC hCad hρ hL2 ha
  obtain ⟨K₀', c_g', c_K', lam', lamK', ϱK', εK', hK₀', hcg', hcK', hlam', hlamK', -, hεK', H3⟩ :=
    hΦ.exists_blockNorm_scale_inv_lineCovariance_scale_le_of_rows hγ hε₀ hC hCad hρ hL2 ha
  obtain ⟨ν, ϱν, hν, hνl, hνK, -, Hν⟩ :=
    exists_rate_forall_log_div_sub_one_le hd hL1 (lt_min hlam hlam') (lt_min hlamK hlamK')
  obtain ⟨cH, CΞ, hcH, hCΞ, α₁, ϱ₂, ν₁', hα₁, HE⟩ :=
    exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL
  have hK4 : 0 < min (4 * K₀)⁻¹ (4 * K₀')⁻¹ :=
    lt_min (inv_pos.2 (by positivity)) (inv_pos.2 (by positivity))
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hκν' := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  obtain ⟨qr, ε₅, hqr, hε₅, HR⟩ := exists_pos_rowsRightInverse_smallness (Fintype.card ι) L
    (2 * (Fintype.card ι + 1) * L) ν (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
  obtain ⟨q₂, ε₃, B₀, hq₂, hq₂r, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH hCΞ hqr
  obtain ⟨KQ, _CΞ', hKQ, -, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₂, ϱ₃, ν₂, hα₂, H7q⟩ := H7 q₂ hq₂
  have hεc : 0 < min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) :=
    lt_min (lt_min (lt_min hεK hεK') hα₁) (lt_min hα₂ (lt_min hε₃ hε₅))
  have hYB : 0 ≤ (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hYB' : 0 ≤ (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K' * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hP : 0 ≤ Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) := by positivity
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := min ((4 * K₀)⁻¹ / 4) ((4 * K₀')⁻¹ / 4))
    (ε₀ := min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)))
    (e₀ := cH * min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) + CΞ * 0)
    (β := 4 * Fintype.card ι * (L : ℝ) ^ 2)
    (C := 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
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
    hεc.le (add_nonneg (mul_nonneg hcH hεc.le) (mul_nonneg hCΞ le_rfl)) (by positivity) hCad
    hP (by positivity) (by positivity) (by positivity) hκν
  have hR := HR _ hεc.le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨cs, Hcs⟩ := exists_forall_rowsRightInverseEnergy_le (Fintype.card ι) L hCad ha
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
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ, μ = min t (min (δ / 8) (min (ν / 2)
      (4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀)))))) := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμ_def]
    exact lt_min ht0 (lt_min (by positivity) (lt_min (half_pos hν) (by positivity)))
  have hμt : μ ≤ t := by
    rw [hμ_def]
    exact min_le_left _ _
  have hμδ : μ ≤ δ / 8 := by
    rw [hμ_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hμν : μ ≤ ν / 2 := by
    rw [hμ_def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμS : μ ≤ 4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) := by
    rw [hμ_def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  have hκμ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  have hκμ8 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8)
  have hκμ16 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 2)
  have hκμ1 := layerSumConst_nonneg (Fintype.card ι) L μ
  obtain ⟨ε₄, B₄, hε₄, hB₄, HS⟩ := exists_pos_bootstrapSmallness_local_le hcp hκμ
    (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg (L : ℝ)) hCad
    (Nat.cast_nonneg (Fintype.card κ)) (Real.sqrt_nonneg (Fintype.card κ)) hcH hCΞ
    (x := μ / 4 * (2 * Fintype.card ι + 2))
    (y := μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) * L + 2 * Fintype.card ι))
  have hLp : 0 ≤ (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| := Real.rpow_nonneg (Nat.cast_nonneg L) _
  have hF0 : 0 ≤ (1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
                Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
                Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
                  Fintype.card ι))) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) :=
    by positivity
  have hF4b : 0 ≤ 1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
                Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
                Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
                  Fintype.card ι))) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) :=
    by positivity
  have hPp : 0 ≤ 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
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
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcp) hκμ) hF0
  have hes : 0 ≤ cH * min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) + CΞ * 0 :=
    add_nonneg (mul_nonneg hcH hεc.le) (mul_nonneg hCΞ le_rfl)
  refine ⟨μ / 8 / 4, (1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
                Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
                Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
                  Fintype.card ι))) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) +
        Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 *
          (cH * min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) + CΞ * 0)) *
          Real.exp (μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) * L +
            2 * Fintype.card ι)) *
          (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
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
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)))) +
        Fintype.card ι * (L : ℝ) ^ 2 * ((4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
          min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅))) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) *
        (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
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
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))))) *
      layerSumConst (Fintype.card ι) L (μ / 8) *
      (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι))) *
      (2 * cs * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (μ / 8 / 2)),
    div_pos (div_pos hμ (by norm_num)) (by norm_num),
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (add_nonneg (add_nonneg hF4b (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) hes)) (Real.exp_pos _).le) hPp))
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
          (mul_nonneg hCad hεc.le)) (Real.exp_pos _).le) hPp)) hκμ8)
      (mul_nonneg hKQ (Real.exp_pos _).le)) (mul_nonneg (mul_nonneg (by norm_num) hcs.le) hLp))
      (sq_nonneg _)) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hκμ16),
    min (min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅))) ε₄,
    max (max (max ϱK ϱK') (max ϱν (max ϱ₂ ϱ₃)))
      (max (max (2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L)
          (2 * Fintype.card ι * ((L : ℝ) + 2) + 3))
        (max (max (4 * Fintype.card ι * (L : ℝ)) (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L))
          (max (max (1 + 4 * Fintype.card ι * Real.log L / (t / 2))
              (1 + 16 * Fintype.card ι * Real.log L / μ))
            (max (max (1 + 4 * Fintype.card ι * Real.log L / (μ / 8))
                (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 2)))
              (max (1 + 2 * |1 - (Fintype.card ι : ℝ) / 2| * Real.log L /
                  min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))))
                (1 + 2 * 8 * Real.log L / (μ / 4))))))),
    max (max ν₀ ν₁') (max ν₂ (12 * L + 16 * Fintype.card ι + 16)), lt_min hεc hε₄,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs' hW Qb hQb u g hg x ν₁ ↦ ?_⟩
  simp only [max_le_iff] at hϱ hN
  obtain ⟨⟨⟨hϱK, hϱK'⟩, hϱν, hϱ₂, hϱ₃⟩, ⟨hϱR, hϱA⟩, ⟨hϱA₂, hϱA₃⟩, ⟨hϱ', hϱμ⟩, ⟨hϱ8, hϱH⟩,
    hϱS, hϱ8θ⟩ := hϱ
  obtain ⟨⟨hN₀, hN₁⟩, hN₂, hN₃⟩ := hN
  have hϱ1 : 1 < ϱ := hϱK1.trans_le hϱK
  have hε' : ε ≤ min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) := hεs'.trans (min_le_left _ _)
  have hεε₄ : ε ≤ ε₄ := hεs'.trans (min_le_right _ _)
  have hεK1 : ε ≤ εK := hε'.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hεK2 : ε ≤ εK' := hε'.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have hεα₁ : ε ≤ α₁ := hε'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεα₂ : ε ≤ α₂ := hε'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεε₃ : ε ≤ ε₃ :=
    hε'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN₃
  have hW2 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₂ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hεα₂ (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₂ ϱ hϱ₃ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW2 Qb hQb
  have He := HE N K k Ω hgeom hkK hN₁ ϱ hϱ₂ hsep W ε hε0 hεα₁ hW (fun _ _ ↦ 0) 0 le_rfl
    (fun c i ↦ by simp) (fun c i ↦ by simp) 0 (by ext p q; simp)
  rw [sub_zero] at He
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
  have hHc := Hcs ε hε0 hε'
  have hst := min_div_four_mul_mul_le_of_le (half_pos ht0).le hHc.2.1 hHc.2.2 hZ
  have hμ8C := (show μ / 8 ≤ min (t / 2 / 2) (Real.exp 1 * (t / 2) /
      (4 * cs * (y₀ ^ 2 * a₀))) / 2 by linarith only [hμS]).trans
    (div_le_div_of_nonneg_right hst (by norm_num))
  have hrH := min_eq_left hμ8C
  have he0 : 0 ≤ cH * ε + CΞ * 0 := add_nonneg (mul_nonneg hcH hε0) (mul_nonneg hCΞ le_rfl)
  have he1 : cH * ε + CΞ * 0 ≤ cH * min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) + CΞ * 0 :=
    add_le_add_left (mul_le_mul_of_nonneg_left hε' hcH) _
  have hadj : ∀ (z : ι → ZMod (towerSize L N K)) (μ' : ι),
      layer k Ω (z + Pi.single μ' 1) ≤ layer k Ω z + 1 := fun z μ' ↦
    layer_add_single_le hgeom hsep hϱ1.le z μ'
  have hU' : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ 𝒜 (W l)) p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
          min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) / layerScale L k Ω p.site ^ 2 := by
    intro p
    have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ 𝒜 (W l)) p =
        𝒜 (plaquetteHolonomy (Pi.single · 1) W p) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ 𝒜 _ _).symm
    rw [he]
    exact ((hρ _).trans (mul_le_mul_of_nonneg_left ((hW p).trans
      (div_le_div_of_nonneg_right hε' (sq_nonneg _))) hCad)).trans_eq (mul_div_assoc _ _ _).symm
  have h1 := H N K k Ω univ.toList hgeom hkK (Nat.zero_le _) hV.2.2.1 hN₀ (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱK hsep contourFamily isContourChoice_contourFamily W
    ε hε0 hεK1 hW (2 * (Fintype.card ι + 1) * L) hϱR ν hν hrc ν hν
    (hνl.trans (min_le_left _ _)) (hνK.trans (min_le_left _ _)) hrl hrc Qb q₂ KQ hKQ Hc.1
    Hc.2.1 Hc.2.2.1 (hessianCurlDefect b τ htr hb W) (cH * ε + CΞ * 0) he0 He.1 He.2
    ((HQ ε 0 hε0 hεε₃ le_rfl hB₀.le).trans (min_le_left _ _)) t ht0.le ht1 htν
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_right hYB') _)
      (min_le_left _ _) (HB ε _ hε0 hε' he0 he1))
    μ hμ hμt (by linarith only [hμδ]) (by linarith only [hμν]) hθμ hcondμ
    (HS ε 0 hε0 hεε₄ le_rfl hB₄.le)
  have h3 := H3 N K k Ω univ.toList hgeom hkK (Nat.zero_le _) hV.2.2.2 (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱK' (by linarith only [hϱA]) hϱA₂ hϱA₃ hsep
    contourFamily isContourChoice_contourFamily W ε hε0 hεK2 hW (2 * (Fintype.card ι + 1) * L)
    hϱR ν hν hrc ν hν (hνl.trans (min_le_right _ _)) (hνK.trans (min_le_right _ _)) hrl hrc Qb
    q₂ hq₂.le Hc.1 Hc.2.1 (hessianCurlDefect b τ htr hb W) (cH * ε + CΞ * 0) he0 He.1 He.2
    ((HQ ε 0 hε0 hεε₃ le_rfl hB₀.le).trans (min_le_right _ _)) t ht0.le ht1 htν
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_left hYB) _)
      (min_le_right _ _) (HB ε _ hε0 hε' he0 he1))
    _ _ rfl rfl hHc.1 (t / 2) (half_pos ht0) (by linarith only []) hcond' _ y₀ a₀ rfl hy₀ ha₀
    (hθS.trans (div_le_div_of_nonneg_right hst (by norm_num)))
  have key := norm_componentwiseLaplacian_constrainedMinimizer_mul_mulVec_le hgeom hϱ1 hsep hadj
    (U := fun l ↦ 𝒜 (W l)) (mul_nonneg hCad hεc.le) hU' _ hPp
    (add_nonneg hF4b (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) he0)) (Real.exp_pos _).le) hPp))
    (div_pos hμ (by norm_num)).le
    (fun c' hc' f hf M₀ hM₀ z μ' ↦ ⟨le_mul_mul_mul_mul_of_le (h1.2 c' hc' f hf M₀ hM₀ z μ').1,
      (h1.2 c' hc' f hf M₀ hM₀ z μ').2.2⟩)
    hϱR Qb hKQ Hc.1 Hc.2.2.1 (s := μ / 8) (div_pos hμ (by norm_num))
    (mul_nonneg (mul_nonneg (by norm_num) hHc.2.1.le) hLp)
    ((div_pos hμ (by norm_num)).trans_le hμ8C)
    (fun y ↦ sum_exp_neg_layerDist_corner_le hgeom hϱ1 hsep (div_pos hμ (by norm_num))
      (by linarith only [hμ]) hcond8 y)
    (le_min h8a (h8a.trans hμ8C))
    (hcH8.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (le_min le_rfl hμ8C) (by norm_num)) (by norm_num))
      (by linarith only [hϱ1])))
    h3 u hg x ν₁
  exact le_of_le_of_componentwiseLaplacian_rate_eq (layerSumConst (Fintype.card ι) L) hrH
    (add_mul_mul_mul_le_of_le (Nat.cast_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
      (Real.exp_pos _).le hPp he1) hHc.2.2
    (add_nonneg (add_nonneg hF4b (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) he0)) (Real.exp_pos _).le) hPp))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        (mul_nonneg hCad hεc.le)) (Real.exp_pos _).le) hPp))
    hκμ8 (mul_nonneg hKQ (Real.exp_pos _).le) hHc.2.1.le hLp
    (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hκμ16)
    (inv_nonneg.2 (sq_nonneg _)) (inv_nonneg.2 (pow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _))
    (Real.sqrt_nonneg _) key

end LaplacianRegime

section LaplacianWitness

open scoped ComplexOrder Real Matrix.Norms.L2Operator MatrixOrder

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

attribute [local instance] instDecidableEqLevelBondRows

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- Said first: a WITNESS, at the colour algebra of the complex `2 × 2` matrices with `b`, `τ`
orthonormal for the real part of a positive trace; depth `K = k = 1`, every domain the whole torus;
the data of `towerLevelLineSum_rows_of_plaquette_witness` at the theorem's `ε_*`.

**The hypotheses of `exists_norm_laplacian_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le`
hold together at a curved background, and its conclusion holds there**: for `L ≥ 3`, directions
`μ₀ < ν₀` and `a > 0`, with the theorem's rate `λ₂ > 0` and `C`, there are a base `N + 1`, a
geometry `Ω` with a coarse bond, and a background `W` of `2 × 2` unitaries whose plaquette in the
plane `(μ₀, ν₀)` is not `1` at any site, such that the bound of the covariant Laplacian of each
component of the density kernel of the constrained minimiser holds for every `g` living on one
coarse bond. The theorem is applied at `N = ν_*`, `ϱ = ϱ_*` and `ε = ε_*`.

Exercises: (i) premise satisfiability of the theorem, jointly, at one curved background; its
regime-dependent hypotheses (the budgets, the rates, the separation and counting conditions, the
smallness of the bootstrap, the plaquettes of the adjoint field) are compiled implications inside
the theorem; (iii) non-degeneracy: the curvature and a coarse bond are stated in the same example.
Not (ii). NOT shown: `Δ' ≠ 0` at this background, or a lower bound of `D_Uᴴ D_U (H m g)`. -/
theorem laplacian_constrainedMinimizer_hessianCurlDefect_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ lam₁ C : ℝ, 0 < lam₁ ∧ 0 ≤ C ∧ ∃ (N : ℕ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      (let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω)
        (g : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ),
        (∀ r, g r ≠ 0 → r.1 = u) → ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν₁ : ι),
        ‖euclideanField ((of fun z z' : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
            if z.1.2 = z'.1.2 then ((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
              torusDiffMatrix (fun l ↦ 𝒜 (W l))) (z.1.1, z.2) (z'.1.1, z'.2) else 0) *ᵥ
          fun b' ↦ ((constrainedMinimizer
            (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
            (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω ×
              κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
            ⟨b', Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
          C * (layerScale L 1 Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(lam₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (layerCorner L 1 Ω x)
              (if layer 1 Ω u.1.1.2 = u.1.1.1 then u.1.1.2
                else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                  (Pi.single u.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))))) *
            √(∑ r, ‖g r‖ ^ 2)) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨lam₁, C, hlam₁, hC, εs, ϱs, νs, hεs, H⟩ :=
    exists_norm_laplacian_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le b τ htr hb
      (ι := ι) (κ := κ) hL ha
  obtain ⟨Ω, W, -, hgeom, hsep, -, -, hW, -, -, hcurv, hne, -⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν νs hεs one_pos
  refine ⟨lam₁, C, hlam₁, hC, νs, Ω, W, hcurv, hne, ?_⟩
  intro Qb u g hg x ν₁
  exact H (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W εs hεs.le le_rfl hW
    Qb rfl u g hg x ν₁

end LaplacianWitness

section ForceGeometry

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The covariant divergence of a `1`-form from the covariant differences of its components,
in the weighted norms** (one geometry): on a multiscale geometry separated at `ϱ > 1`, for every
unitary field `U`, integer `p`, rate `λ ≥ 0` and centre `c₀`, if the covariant differences of the
components of `w` satisfy `‖(D_U w_ν)(y, μ)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}`, then
`‖(D_Uᴴ w)(x)‖ ≤ d L^{|p|} e^{|p| θ + λ} A ℓ(x)^p e^{-λ D(x, c₀)}`, `θ = log L / (ϱ - 1)`.
Proof: `norm_euclideanField_conjTranspose_torusDiffMatrix_le_of_covariantDiff`, whose premise
reads only the difference of each component `w_μ` along its own direction `μ`. -/
theorem norm_euclideanField_conjTranspose_torusDiffMatrix_mulVec_le_of_grad
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (p : ℤ) {lam A : ℝ} (hlam : 0 ≤ lam)
    (hA : 0 ≤ A) (c₀ : ι → ZMod n) (w : ((ι → ZMod n) × ι) × κ → ℂ)
    (hw : ∀ (y : ι → ZMod n) (ν μ : ι),
      ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ w ((s.1, ν), s.2)) (y, μ)‖ ≤
        A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (x : ι → ZMod n) :
    ‖euclideanField ((torusDiffMatrix U)ᴴ *ᵥ w) x‖ ≤
      Fintype.card ι * ((L : ℝ) ^ p.natAbs *
        Real.exp (p.natAbs * (Real.log L / (ϱ - 1)) + lam)) * A * layerScale L k Ω x ^ p *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) :=
  norm_euclideanField_conjTranspose_torusDiffMatrix_le_of_covariantDiff hgeom hϱ hsep U w p hlam
    hA c₀ (fun y μ ↦ hw y μ μ) x

/-- **`D' P D'ᴴ` read through the subtype of all indices**: for a subtype holding every index,
`(D' P D'ᴴ) J = D (P (Dᴴ J ∘ val))` extended from the subtype, `D'` the matrix `D` read on the
columns of the subtype (`submatrix_id_val_mulVec`, `conjTranspose_submatrix`). -/
theorem submatrix_mul_mul_conjTranspose_submatrix_mulVec {α β : Type*} [Fintype α] [Fintype β]
    {q : β → Prop} [Fintype (Subtype q)] (hq : ∀ y, q y) (D : Matrix α β ℂ)
    (P : Matrix (Subtype q) (Subtype q) ℂ) (J : α → ℂ) :
    (D.submatrix id Subtype.val * P * (D.submatrix id Subtype.val)ᴴ) *ᵥ J =
      D *ᵥ fun y ↦ (P *ᵥ fun z ↦ (Dᴴ *ᵥ J) z.1) ⟨y, hq y⟩ := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, submatrix_id_val_mulVec hq, conjTranspose_submatrix]
  rfl

/-- **The weight `ℓ(x)⁻²` with decay from the corner of `x`, as `ℓ(x)⁻³ ℓ(a)` at half the rate**
(one geometry): on a multiscale geometry separated at `ϱ ≥ 2 + 2 log L / λ`, `λ > 0`, for all
sites `a` and `x`, `ℓ(x)⁻² e^{-λ D(r(x), a)} ≤ L e^{λ d / 2} ℓ(x)⁻³ ℓ(a) e^{-(λ / 2) D(r(x), a)}`,
`r(x)` the corner of the block of `x`. Proof: `ℓ(x) ≤ L ℓ(a) e^{θ D(a, x)}`
(`layerScale_le_mul_exp_layerDist`) with `θ = log L / (ϱ - 1) ≤ λ / 2`, and
`D(a, x) ≤ D(r(x), a) + d` (`layerDist_layerCorner_le`, `layerDist_triangle`). -/
theorem inv_layerScale_sq_mul_exp_neg_layerDist_le (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {lam : ℝ} (hlam : 0 < lam) (hϱ : 2 + 2 * Real.log L / lam ≤ ϱ) (a x : ι → ZMod n) :
    (layerScale L k Ω x ^ 2)⁻¹ *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) a)) ≤
      L * Real.exp (lam / 2 * Fintype.card ι) * (layerScale L k Ω x ^ 3)⁻¹ *
        layerScale L k Ω a *
        Real.exp (-(lam / 2 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) a)) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hL0 : (0 : ℝ) ≤ L := by linarith only [hL1]
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hq : 0 ≤ 2 * Real.log L / lam := div_nonneg (by linarith only [hlog]) hlam.le
  have hϱ1 : 1 < ϱ := by linarith only [hϱ, hq]
  have hθ : Real.log L / (ϱ - 1) ≤ lam / 2 := by
    rw [div_le_iff₀ (by linarith only [hϱ1])]
    have h1 : 2 * Real.log L / lam ≤ ϱ - 2 := by linarith only [hϱ]
    have h2 := (div_le_iff₀ hlam).1 h1
    linarith only [h2, hlam]
  have hsc := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ1 hgeom.nested hsep a x
  have hDc := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block x
  have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 a (layerCorner L k Ω x) x
  have hcomm := layerDist_comm (G := 𝕋) (k := k) (Ω := Ω) hL0 a (layerCorner L k Ω x)
  have hD0 := layerDist_nonneg (G := 𝕋) (k := k) (Ω := Ω) hL0 a x
  have hE : Real.exp (Real.log L / (ϱ - 1) * layerDist 𝕋 (L : ℝ) k Ω a x) ≤
      Real.exp (lam / 2 * Fintype.card ι) *
        Real.exp (lam / 2 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) a) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : layerDist 𝕋 (L : ℝ) k Ω a x ≤
        layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) a + Fintype.card ι := by
      linarith only [htri, hcomm, hDc]
    have h2 := mul_le_mul hθ h1 hD0 (half_pos hlam).le
    linarith only [h2]
  have hℓ0 := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  have hℓa := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le a
  have e1 : (layerScale L k Ω x ^ 2)⁻¹ = (layerScale L k Ω x ^ 3)⁻¹ * layerScale L k Ω x := by
    rw [show layerScale L k Ω x ^ 3 = layerScale L k Ω x ^ 2 * layerScale L k Ω x by ring,
      mul_inv, mul_assoc, inv_mul_cancel₀ hℓ0.ne', mul_one]
  have hl3 : 0 ≤ (layerScale L k Ω x ^ 3)⁻¹ := inv_nonneg.2 (pow_nonneg hℓ0.le 3)
  have hsc' : layerScale L k Ω x ≤ L * layerScale L k Ω a *
      (Real.exp (lam / 2 * Fintype.card ι) *
        Real.exp (lam / 2 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) a)) :=
    hsc.trans (mul_le_mul_of_nonneg_left hE (mul_nonneg hL0 hℓa.le))
  have hx : ∀ s : ℝ, Real.exp (lam / 2 * s) * Real.exp (-(lam * s)) =
      Real.exp (-(lam / 2 * s)) := fun s ↦ by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e1, ← hx]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsc' hl3)
    (Real.exp_pos _).le).trans (le_of_eq ?_)
  ring

end ForceGeometry

section ForceWeights

open scoped ComplexOrder Real

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

attribute [local instance] instDecidableEqLevelBondRows

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35); `L ≥ 2`. The print bounds the KERNEL of `D P D*` (the fourth entry of (3.49),
p. 399) and reads the value of the field it acts on; here the weighted operator bound reads the
covariant differences of the components of the field (the carrier's weighted bounds of `P D*`
are stated for `X_{m+1}`, `m ∈ ℕ`).

**`D P D*` at the print's objects, from the covariant differences in `X_p` to `X_{p-1}`, with the
constants chosen before the plaquette constant** (`P = 1 - R`, `R` the Landau projection (3.25)
of the averages at `Ad W`; the operator `D P D*` of T. Bałaban, CMP 102 (1985), 277, (134),
(140), p. 298): for `L ≥ 2`, `a > 0` and every integer `p` there are `C ≥ 0`, `λ₀ > 0`,
`ε_* > 0`, `ϱ_*` and `ν_*`, bound before the volume, the depth, the geometry, the separation and
the background, such that at every background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, for
every rate `0 ≤ λ ≤ λ₀`, centre `c₀` and `1`-form `J` whose components have covariant differences
`‖(D_U J_ν)(y, μ)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}`:
`‖(D P D* J)(x, μ)‖ ≤ C A ℓ(x)^{p-1} e^{-λ D(x, c₀)}`. Proof:
`norm_euclideanField_conjTranspose_torusDiffMatrix_mulVec_le_of_grad` (`D* J ∈ Y_p`, the scale
factor `e^{|p| log L / (ϱ - 1)} ≤ L^{|p|}` at `ϱ ≥ 2`), then
`IsUniformAveragingFrame.exists_norm_one_sub_multiscaleLandauProjection_zpow_le` at the contour
frame of the adjoint representation (`D_U P : Y_p → X_{p-1}`) and
`submatrix_mul_mul_conjTranspose_submatrix_mulVec`. -/
theorem exists_norm_torusDiff_one_sub_landau_conjTranspose_mulVec_le_of_grad [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (p : ℤ) :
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
        (J : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (A' : ℝ), 0 ≤ A' →
      (∀ (y : ι → ZMod (towerSize L N K)) (ν μ : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦ J ((s.1, ν), s.2))
          (y, μ)‖ ≤ A' * layerScale L k Ω y ^ p *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
        ‖euclideanField ((((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {z : (ι → ZMod (towerSize L N K)) × κ // z.1 ∈ univ} → _)) *
          (1 - multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *
          ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {z : (ι → ZMod (towerSize L N K)) × κ // z.1 ∈ univ} → _))ᴴ) *ᵥ J)
          (x, μ)‖ ≤
        C * A' * layerScale L k Ω x ^ (p - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C, lam₀, ϱ₀, ε₂, ν₀, hC0, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₀ hC hCad hρ hL ha p
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hP : 0 ≤ (Fintype.card ι : ℝ) * ((L : ℝ) ^ p.natAbs *
      Real.exp (p.natAbs * Real.log L + lam₀)) := by positivity
  refine ⟨C * ((Fintype.card ι : ℝ) * ((L : ℝ) ^ p.natAbs *
      Real.exp (p.natAbs * Real.log L + lam₀))), lam₀, ε₂, max ϱ₀ 2, ν₀, mul_nonneg hC0 hP,
    hlam₀, hε₂, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW lam hlam hlamle c₀ J A' hA'
      hJ x μ ↦ ?_⟩
  have hϱ2 : 2 ≤ ϱ := (le_max_right _ _).trans hϱ
  have hϱ1 : 1 < ϱ := by linarith only [hϱ2]
  have hsep0 : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans hϱ) (pow_nonneg hL0 j)) (hsep j hj hjk x hx y hy)
  have hθ : (p.natAbs : ℝ) * (Real.log L / (ϱ - 1)) + lam ≤ p.natAbs * Real.log L + lam₀ := by
    have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
    have h1 : Real.log L / (ϱ - 1) ≤ Real.log L := div_le_self hlog (by linarith only [hϱ2])
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg p.natAbs)
    linarith only [h2, hlamle]
  have hs : ∀ y, ‖euclideanField ((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ J) y‖ ≤
      (Fintype.card ι : ℝ) * ((L : ℝ) ^ p.natAbs *
        Real.exp (p.natAbs * Real.log L + lam₀)) * A' * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀)) := fun y ↦ by
    refine (norm_euclideanField_conjTranspose_torusDiffMatrix_mulVec_le_of_grad hgeom hϱ1 hsep
      (fun l ↦ 𝒜 (W l)) p hlam hA' c₀ J hJ y).trans ?_
    have hℓ : 0 ≤ layerScale L k Ω y ^ p :=
      zpow_nonneg (layerScale_pos (k := k) (Ω := Ω) (by omega) y).le p
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 hθ) (pow_nonneg hL0 _)) (Nat.cast_nonneg _)) hA') hℓ)
      (Real.exp_pos _).le
  have hg := (H N K k Ω hgeom hkK (Nat.zero_le _) hN hsep0 univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily W ε hε0 hε
    hW lam hlam hlamle c₀ _ _ hs x).2 μ
  rw [submatrix_mul_mul_conjTranspose_submatrix_mulVec (fun _ ↦ mem_univ _)]
  refine hg.trans (le_of_eq ?_)
  ring

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_laplacian_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le`
(the print's averages read as the carrier's; all links of the torus; the plaquettes only; `L ≥ 3`;
`E = Δ'`; the density normalisation `H m`, `m = L^{j}`, with the weights `ℓ(x)⁻² m_u^{-d}`, not
converted to the print's).

**`D P D*` on the density kernel of the constrained minimiser at the weights of (130), with the
rate and the constant chosen before the volume** (the bounded operator `D P D*` of T. Bałaban,
CMP 102 (1985), 277, (134), p. 298, acting on `H₀`, at the weights of (130)): for `L ≥ 3` and
`a > 0` there are a rate `λ > 0`, `C ≥ 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a`
and the colour algebra with `b`, `τ`, bound before the volume, the depth, the geometry, the
separation and the background, such that for every `g` living on one coarse bond `u`:
`‖(D P D* (H m g))(x, μ)‖ ≤ C ℓ(x)⁻² m_u^{-d} e^{-λ D(r(x), a_u)} ‖g‖`,
`H = constrainedMinimizer T⁻¹ Qb`, `P = 1 - R`. Proof:
`exists_norm_grad_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le` (the covariant
differences of the components of `H m g` in `X₋₁` at the rate `λ₁`, read from the site with
`exp_neg_mul_layerDist_layerCorner_le`) and
`exists_norm_torusDiff_one_sub_landau_conjTranspose_mulVec_le_of_grad` at `p = -1`, at the rate
`λ = min λ₁ λ₀`; the decay read back at the corner by `exp_layerDist_layerCorner_le_mul`. -/
theorem exists_norm_torusDiff_one_sub_landau_conjTranspose_constrainedMinimizer_le [Nonempty ι]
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
    ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
      (∀ r, g r ≠ 0 → r.1 = u) → ∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField ((((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {z : (ι → ZMod (towerSize L N K)) × κ // z.1 ∈ univ} → _)) *
          (1 - multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *
          ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {z : (ι → ZMod (towerSize L N K)) × κ // z.1 ∈ univ} → _))ᴴ) *ᵥ
        fun b' ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qb.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
          ⟨b', Or.inl (mem_univ _)⟩) (x, μ)‖ ≤
        C * (layerScale L k Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r, ‖g r‖ ^ 2) := by
  obtain ⟨lam₁, C₁, hlam₁, hC₁, εs₁, ϱs₁, νs₁, hεs₁, H1⟩ :=
    exists_norm_grad_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨C₂, lam₀, εs₂, ϱs₂, νs₂, hC₂, hlam₀, hεs₂, H2⟩ :=
    exists_norm_torusDiff_one_sub_landau_conjTranspose_mulVec_le_of_grad b τ htr hb (ι := ι)
      (κ := κ) (by omega : 2 ≤ L) ha (-1)
  have hlam : 0 < min lam₁ lam₀ := lt_min hlam₁ hlam₀
  have he : 0 ≤ Real.exp (min lam₁ lam₀ * Fintype.card ι) := (Real.exp_pos _).le
  refine ⟨min lam₁ lam₀, C₂ * C₁ * Real.exp (min lam₁ lam₀ * Fintype.card ι) *
      Real.exp (min lam₁ lam₀ * Fintype.card ι), hlam, mul_nonneg (mul_nonneg (mul_nonneg hC₂ hC₁)
        he) he, min εs₁ εs₂, max ϱs₁ ϱs₂, max νs₁ νs₂, lt_min hεs₁ hεs₂,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb u g hg x μ ↦ ?_⟩
  have h1 := fun (y : ι → ZMod (towerSize L N K)) (ν μ' : ι) ↦
    H1 N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ ((le_max_left _ _).trans hϱ) hsep W ε
      hε0 (hε.trans (min_le_left _ _)) hW Qb hQb u g hg y ν μ'
  generalize constrainedMinimizer
      (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω
          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
        (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
      (Qb.submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) = Hm at h1 ⊢
  generalize (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
      else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))) =
    au at h1 ⊢
  have hm : 0 ≤ (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ := by positivity
  have hsq : 0 ≤ √(∑ r, ‖g r‖ ^ 2) := Real.sqrt_nonneg _
  have hA' : 0 ≤ C₁ * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
      Real.exp (min lam₁ lam₀ * Fintype.card ι) * √(∑ r, ‖g r‖ ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₁ hm) he) hsq
  have hgrad : ∀ (y : ι → ZMod (towerSize L N K)) (ν μ' : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
        fun s ↦ (Hm *ᵥ g) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (y, μ')‖ ≤
      C₁ * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (min lam₁ lam₀ * Fintype.card ι) * √(∑ r, ‖g r‖ ^ 2) *
        layerScale L k Ω y ^ (-1 : ℤ) *
        Real.exp (-(min lam₁ lam₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y au)) := by
    intro y ν μ'
    have hc := exp_neg_mul_layerDist_layerCorner_le hgeom hlam.le (min_le_left lam₁ lam₀) y au
    have hy : 0 ≤ C₁ * ((layerScale L k Ω y)⁻¹ *
        (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) :=
      mul_nonneg hC₁ (mul_nonneg (inv_nonneg.2 (layerScale_pos (by omega) y).le) hm)
    refine (h1 y ν μ').trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hy)
      hsq).trans (le_of_eq ?_))
    rw [_root_.zpow_neg_one]
    ring
  have hD := H2 N K k Ω hgeom hkK ((le_max_right _ _).trans hN) ϱ ((le_max_right _ _).trans hϱ)
    hsep W ε hε0 (hε.trans (min_le_right _ _)) hW (min lam₁ lam₀) hlam.le (min_le_right _ _) au
    (fun b' ↦ (Hm *ᵥ g) ⟨b', Or.inl (mem_univ _)⟩) _ hA' hgrad x μ
  have hcx := (exp_layerDist_layerCorner_le_mul hgeom (-min lam₁ lam₀) au x).2
  rw [abs_neg, abs_of_nonneg hlam.le, neg_mul, neg_mul] at hcx
  have hℓ : layerScale L k Ω x ^ ((-1 : ℤ) - 1) = (layerScale L k Ω x ^ 2)⁻¹ := by
    rw [show ((-1 : ℤ) - 1) = -2 by norm_num, _root_.zpow_neg, zpow_two, sq]
  rw [hℓ] at hD
  have hx : 0 ≤ C₂ * (C₁ * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
      Real.exp (min lam₁ lam₀ * Fintype.card ι) * √(∑ r, ‖g r‖ ^ 2)) *
        (layerScale L k Ω x ^ 2)⁻¹ :=
    mul_nonneg (mul_nonneg hC₂ hA') (inv_nonneg.2 (pow_nonneg (layerScale_pos (by omega) x).le 2))
  refine hD.trans ((mul_le_mul_of_nonneg_left hcx hx).trans (le_of_eq ?_))
  ring

/-- **`Δ'` from `X_p` to `ε X_{p-2}`** (one geometry; the bounded local operator `Δ'` of
T. Bałaban, CMP 99 (1985), 389, (3.10), with the bound (3.69) read at the plaquettes, in the
weighted norms): on a multiscale geometry separated at `ϱ ≥ 4 L`, at a background whose
plaquettes are within `ε ℓ(p)⁻²` of `1`, for every integer `p`, rate `λ ≥ 0` and centre `c₀`, a
field with `‖v(y)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}` has
`‖(Δ' v)(x)‖ ≤ e_* ε L^{|p|} e^{2 L (|p| log L + λ)} A ℓ(x)^{p-2} e^{-λ D(x, c₀)}`,
`e_* = 4 (d - 1) L² (1 + L²) · #κ · d · e 4^d 2^d`. Proof: the sup form
`norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette` at `R = 2`; a link within
graph distance `2 ℓ(x)` of `x` is within layer distance `2 L` (`local_layers_radius`), so its
scale costs `L^{|p|} e^{2 L |p| log L}` (`layerScale_zpow_le_mul_exp_layerDist`) and its decay
`e^{2 L λ}` (`layerDist_triangle`). -/
theorem norm_euclideanField_hessianCurlDefect_mulVec_le_of_decay {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (W : LatticeLink (ι → ZMod n) ι → unitary A) {ε : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ pl : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
        ε / layerScale L k Ω pl.site ^ 2)
    (p : ℤ) {lam A' : ℝ} (hlam : 0 ≤ lam) (hA' : 0 ≤ A') (c₀ : ι → ZMod n)
    (v : ((ι → ZMod n) × ι) × κ → ℂ)
    (hv : ∀ y : (ι → ZMod n) × ι, ‖euclideanField v y‖ ≤ A' * layerScale L k Ω y.1 ^ p *
      Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y.1 c₀)))
    (x : (ι → ZMod n) × ι) :
    ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ v) x‖ ≤
      4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * ε *
        (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
          2 ^ Fintype.card ι))) *
        ((L : ℝ) ^ p.natAbs * Real.exp (2 * L * (p.natAbs * Real.log L + lam))) * A' *
        layerScale L k Ω x.1 ^ (p - 2) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x.1 c₀)) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hL4 : (4 : ℝ) ≤ 4 * L := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    linarith only [this]
  have hϱ1 : 1 < ϱ := by linarith only [hϱ, hL4]
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  have hθ : Real.log L / (ϱ - 1) ≤ Real.log L := div_le_self hlog (by linarith only [hϱ, hL4])
  have hθ0 : 0 ≤ Real.log L / (ϱ - 1) := div_nonneg hlog (by linarith only [hϱ1])
  have hℓx := layerScale_pos (k := k) (Ω := Ω) hL1 x.1
  have hsup := norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette L k Ω b τ htr hb
    W (R := 2) hε hL1 hgeom.nested hsep hϱ le_rfl hW v x
  have hbd : ∀ y : {y : (ι → ZMod n) × ι // ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))).dist y.1 x.1 : ℝ) ≤ 2 * layerScale L k Ω x.1},
      ‖euclideanField v y.1‖ ≤ ((L : ℝ) ^ p.natAbs *
        Real.exp (2 * L * (p.natAbs * Real.log L + lam))) * A' * layerScale L k Ω x.1 ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x.1 c₀)) := by
    rintro ⟨y, hy⟩
    have htd : torusDist x.1 y.1 ≤ 2 * (L : ℝ) ^ layer k Ω x.1 := by
      rw [torusDist_eq_dist, SimpleGraph.dist_comm]
      exact hy
    obtain ⟨-, -, hD⟩ := local_layers_radius hL1 hgeom.nested hsep (r₀ := 2) zero_le_two
      (by linarith only [hϱ]) htd
    have hD0 := layerDist_nonneg (G := SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (k := k) (Ω := Ω) hL0 x.1 y.1
    have hs := layerScale_zpow_le_mul_exp_layerDist hgeom hϱ1 hsep p x.1 y.1
    have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 x.1 y.1 c₀
    have hpθ : (p.natAbs : ℝ) * (Real.log L / (ϱ - 1)) *
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x.1 y.1 ≤
        2 * L * (p.natAbs * Real.log L) := by
      have h1 : (p.natAbs : ℝ) * (Real.log L / (ϱ - 1)) ≤ p.natAbs * Real.log L :=
        mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg _)
      have h2 := mul_le_mul h1 hD hD0 (mul_nonneg (Nat.cast_nonneg _) hlog)
      linarith only [h2]
    have hℓ : layerScale L k Ω y.1 ^ p ≤ (L : ℝ) ^ p.natAbs * layerScale L k Ω x.1 ^ p *
        Real.exp (2 * L * (p.natAbs * Real.log L)) :=
      hs.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hpθ)
        (mul_nonneg (pow_nonneg hL0 _) (zpow_nonneg hℓx.le p)))
    have he : Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y.1 c₀)) ≤
        Real.exp (2 * L * lam) * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
          (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x.1 c₀)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h2 := mul_le_mul_of_nonneg_left htri hlam
      have h3 := mul_le_mul_of_nonneg_left hD hlam
      linarith only [h2, h3]
    refine (hv y).trans ?_
    calc A' * layerScale L k Ω y.1 ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y.1 c₀))
        ≤ A' * ((L : ℝ) ^ p.natAbs * layerScale L k Ω x.1 ^ p *
            Real.exp (2 * L * (p.natAbs * Real.log L))) *
          (Real.exp (2 * L * lam) * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x.1 c₀))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hℓ hA') he (Real.exp_pos _).le
            (mul_nonneg hA' (mul_nonneg (mul_nonneg (pow_nonneg hL0 _) (zpow_nonneg hℓx.le p))
              (Real.exp_pos _).le))
      _ = _ := by
        rw [mul_add, Real.exp_add]
        ring
  have hne : Nonempty {y : (ι → ZMod n) × ι // ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))).dist y.1 x.1 : ℝ) ≤ 2 * layerScale L k Ω x.1} :=
    ⟨⟨x, by rw [SimpleGraph.dist_self, Nat.cast_zero]; exact mul_nonneg zero_le_two hℓx.le⟩⟩
  have hc : 0 ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * ε *
      (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))) / layerScale L k Ω x.1 ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (by positivity) hε) (by positivity)) (by positivity)
  refine hsup.trans ((mul_le_mul_of_nonneg_left (ciSup_le hbd) hc).trans (le_of_eq ?_))
  rw [zpow_sub₀ hℓx.ne', zpow_two]
  ring

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_laplacian_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le`
(the print's averages read as the carrier's; all links of the torus; the plaquettes only; `L ≥ 3`;
`E = Δ'`; the density normalisation `H m`, `m = L^{j}`, with the weights `ℓ(x)⁻² m_u^{-d}`, not
converted to the print's).

**`Δ'` on the density kernel of the constrained minimiser at the weights of (130), with the factor
`ε` and the constant chosen before the volume** (the bounded local operator `Δ'` of T. Bałaban,
CMP 102 (1985), 277, (134), p. 298, acting on `H₀`, `|Δ' H B|_(-3) ≤ O(ε₁) |B|` after (139),
at the weights of (130)): for `L ≥ 3` and `a > 0` there are a rate `λ > 0`, `C ≥ 0`, `ε_* > 0`,
`ϱ_*` and `ν_*`, depending on `d`, `L`, `a` and the colour algebra with `b`, `τ`, bound before
the volume, the depth, the geometry, the separation and the background, such that at every
background with plaquettes within `ε ℓ(p)⁻²` of `1`, `0 ≤ ε ≤ ε_*`, for every `g` living on one
coarse bond `u`: `‖(Δ' (H m g))(x, μ)‖ ≤ C ε ℓ(x)⁻² m_u^{-d} e^{-λ D(r(x), a_u)} ‖g‖`,
`H = constrainedMinimizer T⁻¹ Qb`. Proof: the value bound
`exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le` (read from the site with
`exp_neg_mul_layerDist_layerCorner_le`), then
`norm_euclideanField_hessianCurlDefect_mulVec_le_of_decay` at `p = 0` and `ϱ ≥ 4 L`; the decay
read back at the corner by
`exp_layerDist_layerCorner_le_mul`. -/
theorem exists_norm_hessianCurlDefect_constrainedMinimizer_le [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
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
    ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
      (∀ r, g r ≠ 0 → r.1 = u) → ∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ
        fun b' ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qb.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
          ⟨b', Or.inl (mem_univ _)⟩) (x, μ)‖ ≤
        C * ε * (layerScale L k Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r, ‖g r‖ ^ 2) := by
  obtain ⟨lam₁, C₁, hlam₁, hC₁, εs₁, ϱs₁, νs₁, hεs₁, H1⟩ :=
    exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le b τ htr hb (ι := ι)
      (κ := κ) hL ha
  have he : 0 ≤ Real.exp (lam₁ * Fintype.card ι) := (Real.exp_pos _).le
  have he₀ : 0 ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) := by
    positivity
  have hF : 0 ≤ (Fintype.card κ : ℝ) * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
      2 ^ Fintype.card ι)) := by positivity
  have hK0 : 0 ≤ (L : ℝ) ^ (0 : ℤ).natAbs *
      Real.exp (2 * L * ((0 : ℤ).natAbs * Real.log L + lam₁)) := by positivity
  refine ⟨lam₁, 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
      ((Fintype.card κ : ℝ) * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))) * ((L : ℝ) ^ (0 : ℤ).natAbs *
      Real.exp (2 * L * ((0 : ℤ).natAbs * Real.log L + lam₁))) * C₁ *
      Real.exp (lam₁ * Fintype.card ι) * Real.exp (lam₁ * Fintype.card ι), hlam₁,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg he₀ hF) hK0) hC₁) he) he,
    εs₁, max ϱs₁ (4 * L), νs₁, hεs₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb u g hg x μ ↦ ?_⟩
  have h1 := fun (z : ι → ZMod (towerSize L N K)) (ν : ι) ↦
    H1 N K k Ω hgeom hkK hN ϱ ((le_max_left _ _).trans hϱ) hsep W ε hε0 hε hW Qb hQb u g hg z ν
  generalize constrainedMinimizer
      (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω
          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
        (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
      (Qb.submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) = Hm at h1 ⊢
  generalize (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
      else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))) =
    au at h1 ⊢
  have hm : 0 ≤ (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ := by positivity
  have hsq : 0 ≤ √(∑ r, ‖g r‖ ^ 2) := Real.sqrt_nonneg _
  have hA' : 0 ≤ C₁ * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
      Real.exp (lam₁ * Fintype.card ι) * √(∑ r, ‖g r‖ ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₁ hm) he) hsq
  have hv : ∀ y : (ι → ZMod (towerSize L N K)) × ι,
      ‖euclideanField (fun b' ↦ (Hm *ᵥ g) ⟨b', Or.inl (mem_univ _)⟩) y‖ ≤
      C₁ * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (lam₁ * Fintype.card ι) * √(∑ r, ‖g r‖ ^ 2) *
        layerScale L k Ω y.1 ^ (0 : ℤ) *
        Real.exp (-(lam₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y.1 au)) := by
    intro y
    have hc := exp_neg_mul_layerDist_layerCorner_le hgeom hlam₁.le le_rfl y.1 au
    refine (h1 y.1 y.2).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
      (mul_nonneg hC₁ hm)) hsq).trans (le_of_eq ?_))
    rw [zpow_zero]
    ring
  have h4L : 4 * (L : ℝ) ≤ ϱ := (le_max_right _ _).trans hϱ
  have hD := norm_euclideanField_hessianCurlDefect_mulVec_le_of_decay b τ htr hb hgeom h4L hsep
    W hε0 hW 0 hlam₁.le hA' au _ hv (x, μ)
  have hcx := (exp_layerDist_layerCorner_le_mul hgeom (-lam₁) au x).2
  rw [abs_neg, abs_of_nonneg hlam₁.le, neg_mul, neg_mul] at hcx
  have hℓ : layerScale L k Ω x ^ ((0 : ℤ) - 2) = (layerScale L k Ω x ^ 2)⁻¹ := by
    rw [show ((0 : ℤ) - 2) = -2 by norm_num, _root_.zpow_neg, zpow_two, sq]
  rw [hℓ] at hD
  have hx : 0 ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * ε *
      (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))) * ((L : ℝ) ^ (0 : ℤ).natAbs *
      Real.exp (2 * L * ((0 : ℤ).natAbs * Real.log L + lam₁))) *
      (C₁ * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (lam₁ * Fintype.card ι) * √(∑ r, ‖g r‖ ^ 2)) *
      (layerScale L k Ω x ^ 2)⁻¹ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg he₀ hε0) hF) hK0) hA')
      (inv_nonneg.2 (pow_nonneg (layerScale_pos (by omega) x).le 2))
  refine hD.trans ((mul_le_mul_of_nonneg_left hcx hx).trans (le_of_eq ?_))
  ring

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_laplacian_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le`
(the print's averages read as the carrier's; all links of the torus; the plaquettes only; `L ≥ 3`;
`E = Δ'`; the density normalisation `H m`, `m = L^{j}`). The identification of `g` with the
print's `B` (the normalisation `(L^{j'}η)⁻¹` of `H₀` in (129) and of `Qb` against `Q_j(U)`) is
NOT proved here; this theorem converts the weights only (the identification:
`constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq`; the print's normalisation:
`exists_norm_laplacian_constrainedMinimizer_normalized_le_pow_three`).

**CMP 102 (130) with the fine weight `ℓ(x)⁻³` of the print's norm `|·|_(-3)`, at half the rate**
(T. Bałaban, CMP 102 (1985), 277, (130), p. 298: the weight `(L^j η)^{-3}` at the fine site): for
`L ≥ 3` and `a > 0` there are a rate `λ > 0`, `C ≥ 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, depending on
`d`, `L`, `a` and the colour algebra with `b`, `τ`, bound before the volume, the depth, the
geometry, the separation and the background, such that for every `g` living on one coarse bond
`u`: `‖(D_Uᴴ D_U (H m g))(x, ν)‖ ≤ C ℓ(x)⁻³ m_u^{1-d} e^{-λ D(r(x), a_u)} ‖g‖`. Proof: the weights
`ℓ(x)⁻² m_u^{-d}` of `exists_norm_laplacian_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le`
at the rate `λ₂`, and `ℓ(x) ≤ L m_u e^{θ D(a_u, x)}` (`layerScale_le_mul_exp_layerDist`,
`m_u = ℓ(a_u)` by `layer_anchor_of_isLevelBond`), `D(a_u, x) ≤ D(r(x), a_u) + d`
(`layerDist_layerCorner_le`) and `θ = log L / (ϱ - 1) ≤ λ₂ / 2` at
`ϱ ≥ 2 + 2 log L / λ₂`: `λ = λ₂ / 2`, `C = C₂ L e^{λ d}`. -/
theorem exists_norm_laplacian_constrainedMinimizer_le_inv_layerScale_pow_three [Nonempty ι]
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
    ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
      (∀ r, g r ≠ 0 → r.1 = u) → ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ : ι),
      ‖euclideanField ((of fun z z' : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          if z.1.2 = z'.1.2 then ((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
            torusDiffMatrix (fun l ↦ 𝒜 (W l))) (z.1.1, z.2) (z'.1.1, z'.2) else 0) *ᵥ
        fun b' ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qb.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
          ⟨b', Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
        C * (layerScale L k Ω x ^ 3)⁻¹ * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          (L : ℝ) ^ (u.1.1.1 : ℕ) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r, ‖g r‖ ^ 2) := by
  obtain ⟨lam₂, C, hlam₂, hC, εs, ϱs, νs, hεs, H⟩ :=
    exists_norm_laplacian_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le b τ htr hb
      (ι := ι) (κ := κ) hL ha
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) ≤ L := by linarith only [hL1]
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  refine ⟨lam₂ / 2, C * L * Real.exp (lam₂ / 2 * Fintype.card ι), half_pos hlam₂,
    mul_nonneg (mul_nonneg hC hL0) (Real.exp_pos _).le, εs, max ϱs (2 + 2 * Real.log L / lam₂),
    νs, hεs, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb u g hg x ν₁ ↦ ?_⟩
  have hϱ2 : 2 + 2 * Real.log L / lam₂ ≤ ϱ := (le_max_right _ _).trans hϱ
  have hq : 0 ≤ 2 * Real.log L / lam₂ := div_nonneg (by linarith only [hlog]) hlam₂.le
  have hϱ1 : 1 < ϱ := by linarith only [hϱ2, hq]
  have hθ : Real.log L / (ϱ - 1) ≤ lam₂ / 2 := by
    rw [div_le_iff₀ (by linarith only [hϱ1])]
    have h1 : 2 * Real.log L / lam₂ ≤ ϱ - 2 := by linarith only [hϱ2]
    have h2 := (div_le_iff₀ hlam₂).1 h1
    linarith only [h2, hlam₂]
  have hθ0 : 0 ≤ Real.log L / (ϱ - 1) := div_nonneg hlog (by linarith only [hϱ1])
  have h := H N K k Ω hgeom hkK hN ϱ ((le_max_left _ _).trans hϱ) hsep W ε hε0 hε hW Qb hQb u g
    hg x ν₁
  have hℓa : layerScale L k Ω (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
      else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))) =
      (L : ℝ) ^ (u.1.1.1 : ℕ) := by
    rw [layerScale, (layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2).1]
  generalize (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
      else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))) =
    au at h hℓa ⊢
  refine h.trans ?_
  have hsc := layerScale_le_mul_exp_layerDist (by omega : 1 ≤ L) hϱ1 hgeom.nested hsep au x
  rw [hℓa] at hsc
  have hDc := layerDist_layerCorner_le (by omega : 1 ≤ L) hgeom.nested hgeom.block x
  have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 au (layerCorner L k Ω x) x
  have hcomm := layerDist_comm (G := SimpleGraph.addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (k := k) (Ω := Ω) hL0 au (layerCorner L k Ω x)
  have hD0 := layerDist_nonneg (G := SimpleGraph.addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (k := k) (Ω := Ω) hL0 au x
  have hE : Real.exp (Real.log L / (ϱ - 1) * layerDist (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω au x) ≤
      Real.exp (lam₂ / 2 * Fintype.card ι) * Real.exp (lam₂ / 2 * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
          (layerCorner L k Ω x) au) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω au x ≤
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) au +
          Fintype.card ι := by
      linarith only [htri, hcomm, hDc]
    have h2 := mul_le_mul hθ h1 hD0 (half_pos hlam₂).le
    linarith only [h2]
  have hℓ0 := layerScale_pos (k := k) (Ω := Ω) (by omega : 0 < L) x
  have e1 : (layerScale L k Ω x ^ 2)⁻¹ = (layerScale L k Ω x ^ 3)⁻¹ * layerScale L k Ω x := by
    rw [show layerScale L k Ω x ^ 3 = layerScale L k Ω x ^ 2 * layerScale L k Ω x by ring,
      mul_inv, mul_assoc, inv_mul_cancel₀ hℓ0.ne', mul_one]
  have hl3 : 0 ≤ (layerScale L k Ω x ^ 3)⁻¹ := inv_nonneg.2 (pow_nonneg hℓ0.le 3)
  have hsc' : layerScale L k Ω x ≤ L * (L : ℝ) ^ (u.1.1.1 : ℕ) *
      (Real.exp (lam₂ / 2 * Fintype.card ι) * Real.exp (lam₂ / 2 * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) au)) :=
    hsc.trans (mul_le_mul_of_nonneg_left hE (mul_nonneg hL0 (pow_nonneg hL0 _)))
  have key : (layerScale L k Ω x ^ 2)⁻¹ * Real.exp (-(lam₂ * layerDist (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
        (layerCorner L k Ω x) au)) ≤
      L * Real.exp (lam₂ / 2 * Fintype.card ι) * (layerScale L k Ω x ^ 3)⁻¹ *
        (L : ℝ) ^ (u.1.1.1 : ℕ) * Real.exp (-(lam₂ / 2 * layerDist (SimpleGraph.addCayley
          (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) au)) := by
    have hx : ∀ s : ℝ, Real.exp (lam₂ / 2 * s) * Real.exp (-(lam₂ * s)) =
        Real.exp (-(lam₂ / 2 * s)) := fun s ↦ by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e1, ← hx]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsc' hl3)
      (Real.exp_pos _).le).trans (le_of_eq ?_)
    ring
  have hsq : 0 ≤ √(∑ r, ‖g r‖ ^ 2) := Real.sqrt_nonneg _
  have hm : 0 ≤ (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ := by positivity
  calc C * (layerScale L k Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(lam₂ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) au)) *
        √(∑ r, ‖g r‖ ^ 2)
      = C * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * √(∑ r, ‖g r‖ ^ 2) *
        ((layerScale L k Ω x ^ 2)⁻¹ * Real.exp (-(lam₂ * layerDist (SimpleGraph.addCayley
          (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) au))) := by ring
    _ ≤ C * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * √(∑ r, ‖g r‖ ^ 2) *
        (L * Real.exp (lam₂ / 2 * Fintype.card ι) * (layerScale L k Ω x ^ 3)⁻¹ *
          (L : ℝ) ^ (u.1.1.1 : ℕ) * Real.exp (-(lam₂ / 2 * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (layerCorner L k Ω x) au))) :=
        mul_le_mul_of_nonneg_left key (mul_nonneg (mul_nonneg hC hm) hsq)
    _ = _ := by ring

end ForceWeights

section ForceWitness

open scoped ComplexOrder Real Matrix.Norms.L2Operator MatrixOrder

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

attribute [local instance] instDecidableEqLevelBondRows

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- Said first: a WITNESS, at the colour algebra of the complex `2 × 2` matrices with `b`, `τ`
orthonormal for the real part of a positive trace; depth `K = k = 1`, every domain the whole torus;
the data of `towerLevelLineSum_rows_of_plaquette_witness` at the smaller of the two theorems'
`ε_*`.

**The hypotheses of `exists_norm_torusDiff_one_sub_landau_conjTranspose_constrainedMinimizer_le`
and `exists_norm_hessianCurlDefect_constrainedMinimizer_le` hold together at one curved background,
and both conclusions hold there**: for `L ≥ 3`, directions `μ₀ < ν₀` and `a > 0`, with the two
theorems' rates and constants, there are a base `N + 1`, a geometry `Ω` with a coarse bond, a
plaquette constant `ε > 0` and a background `W` of `2 × 2` unitaries whose plaquettes are within
`ε ℓ(p)⁻²` of `1` and whose plaquette in the plane `(μ₀, ν₀)` is not `1` at any site, such that
`D P D*` and `Δ'` of the density kernel of the constrained minimiser obey the bounds at the weights
of (130) for every `g` living on one coarse bond. The theorems are applied at `N = max ν_*`,
`ϱ = max ϱ_*` and `ε = min ε_*`.

Exercises: (i) premise satisfiability of the two theorems, jointly, at one curved background;
their regime-dependent hypotheses (the budgets, the rates, the separation and counting conditions,
the smallness of the bootstrap, the plaquettes of the adjoint field) are compiled implications
inside the theorems; (iii) non-degeneracy: the curvature, the plaquette constant and a coarse bond
are stated in the same example. Not (ii). NOT shown: `Δ' ≠ 0` or `D P D* ≠ 0` at this
background, or a lower bound of either side. -/
theorem forceWeights_constrainedMinimizer_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ lamP CP lamE CE : ℝ, 0 < lamP ∧ 0 ≤ CP ∧ 0 < lamE ∧ 0 ≤ CE ∧ ∃ (N : ℕ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε : ℝ), 0 < ε ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
      (let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω)
        (g : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ),
        (∀ r, g r ≠ 0 → r.1 = u) → ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (μ : ι),
        ‖euclideanField ((((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
              (Subtype.val : {z : (ι → ZMod (towerSize L (N + 1) 1)) × κ // z.1 ∈ univ} → _)) *
            (1 - multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a) *
            ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
              (Subtype.val : {z : (ι → ZMod (towerSize L (N + 1) 1)) × κ // z.1 ∈ univ} → _))ᴴ)
            *ᵥ fun b' ↦ ((constrainedMinimizer
            (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
            (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω ×
              κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
            ⟨b', Or.inl (mem_univ _)⟩) (x, μ)‖ ≤
          CP * (layerScale L 1 Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(lamP * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (layerCorner L 1 Ω x)
              (if layer 1 Ω u.1.1.2 = u.1.1.1 then u.1.1.2
                else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                  (Pi.single u.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))))) *
            √(∑ r, ‖g r‖ ^ 2) ∧
        ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ
          fun b' ↦ ((constrainedMinimizer
            (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
            (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω ×
              κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
            ⟨b', Or.inl (mem_univ _)⟩) (x, μ)‖ ≤
          CE * ε * (layerScale L 1 Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(lamE * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (layerCorner L 1 Ω x)
              (if layer 1 Ω u.1.1.2 = u.1.1.1 then u.1.1.2
                else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                  (Pi.single u.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))))) *
            √(∑ r, ‖g r‖ ^ 2)) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨lamP, CP, hlamP, hCP, εP, ϱP, νP, hεP, HP⟩ :=
    exists_norm_torusDiff_one_sub_landau_conjTranspose_constrainedMinimizer_le b τ htr hb
      (ι := ι) (κ := κ) hL ha
  obtain ⟨lamE, CE, hlamE, hCE, εE, ϱE, νE, hεE, HE⟩ :=
    exists_norm_hessianCurlDefect_constrainedMinimizer_le b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨Ω, W, -, hgeom, hsep, -, -, hW, -, -, hcurv, hne, -⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν (max νP νE)
      (lt_min hεP hεE) one_pos
  refine ⟨lamP, CP, lamE, CE, hlamP, hCP, hlamE, hCE, max νP νE, Ω, W, min εP εE,
    lt_min hεP hεE, hcurv, hne, hW, ?_⟩
  intro Qb u g hg x μ
  exact ⟨HP (max νP νE + 1) 1 1 Ω hgeom le_rfl ((le_max_left _ _).trans (Nat.le_succ _))
      (max ϱP ϱE) (le_max_left _ _) (hsep _) W (min εP εE) (lt_min hεP hεE).le
      (min_le_left _ _) hW Qb rfl u g hg x μ,
    HE (max νP νE + 1) 1 1 Ω hgeom le_rfl ((le_max_right _ _).trans (Nat.le_succ _))
      (max ϱP ϱE) (le_max_right _ _) (hsep _) W (min εP εE) (lt_min hεP hεE).le
      (min_le_right _ _) hW Qb rfl u g hg x μ⟩

end ForceWitness

section PrintNormalisation

open scoped ComplexOrder Real

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

attribute [local instance] instDecidableEqLevelBondRows

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

omit [PartialOrder A] [StarOrderedRing A] in
/-- **The carrier's averages on the bonds of the levels are the print's `Q_j(U)`, rescaled**
(T. Bałaban, CMP 99 (1985), 389, (3.13)–(3.15): Bałaban's `Q_j(U)` is
`towerBlockSumAverageNormalized`, `L^{-j}` times the block-sum average `Q^B` after `j`
blockings, at `η = 1`): if the rows of `Qb` on the bonds of level `j ≤ k ≤ K` are
`L^{d j} Q^B` and those of `Qp` are `Q_j(U)`, in the coordinates of `levelBasis b`, then
`Qb = diag((L^j)^{d+1}) Qp` (`towerBlockSumAverageNormalized_eq_smul`). -/
theorem eq_diagonal_mul_of_towerBlockSumAverage_normalized {L N K k : ℕ} [NeZero L] [NeZero N]
    (hkK : k ≤ K) {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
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
            ℝ) : ℂ))) :
    Qb = diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1) : ℝ) : ℂ)) * Qp := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  subst hQb hQp
  ext r p
  have hj : K - (K - (r.1.1.1.1 : ℕ)) = r.1.1.1.1 :=
    Nat.sub_sub_self ((Nat.lt_succ_iff.1 r.1.1.1.1.is_lt).trans hkK)
  have hx : ((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ≠ 0 := pow_ne_zero _ hL0
  simp only [diagonal_mul, of_apply, towerBlockSumAverageNormalized_eq_smul, map_smul,
    Matrix.smul_apply, smul_eq_mul, hj]
  rw [pow_mul', ← Complex.ofReal_mul, pow_succ, mul_assoc, mul_inv_cancel_left₀ hx]

omit [PartialOrder A] [StarOrderedRing A] in
/-- **The print's `H₀` of (129) is the carrier's `H` at the rescaled datum** (T. Bałaban,
CMP 102 (1985), 277, (129), p. 297: `H₀ B = G Q* (Q G Q*)⁻¹ (L^j η)⁻¹ B`, at `η = 1`, with the
print's averages `Qp = Q_j(U)` of `eq_diagonal_mul_of_towerBlockSumAverage_normalized`; a
diagonal scalar product on the coarse bonds cancels in `G Q* (Q G Q*)⁻¹`): for every matrix `G`
on the bonds and every datum `B`, `G Qpᴴ (Qp G Qpᴴ)⁻¹ (m⁻¹ B) = H (m g)` with
`H = G Qbᴴ (Qb G Qbᴴ)⁻¹`, `m = L^j` on the bonds of level `j` and `g = m^{d-1} B`
(`Matrix.constrainedMinimizer_mul_left` at `diag(m^{d+1})`). -/
theorem constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq [Nonempty ι]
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
    (G : Matrix (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)
      (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) ℂ)
    (B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) :
    (constrainedMinimizer G
        (Qp.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ →
          _)) *
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B =
    (constrainedMinimizer G
        (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ →
          _)) *
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
      fun r ↦ ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hd : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
  have hS : Qb.submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _) =
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1) : ℝ) : ℂ)) *
        Qp.submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _) := by
    rw [eq_diagonal_mul_of_towerBlockSumAverage_normalized b hkK W hQb hQp]
    ext r p
    simp only [submatrix_apply, id_eq, diagonal_mul]
  have hdet : IsUnit (diagonal
      (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1) : ℝ) : ℂ))).det := by
    rw [det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun r _ ↦ Complex.ofReal_ne_zero.2 (pow_ne_zero _ (pow_ne_zero _ hL0))
  have hinv : (diagonal
      (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1) : ℝ) : ℂ)))⁻¹ =
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun r ↦ ?_)
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hL0)),
      Complex.ofReal_one]
  have hv : (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r) =
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ)) *ᵥ B := by
    ext r
    rw [mulVec_diagonal]
  rw [hS, constrainedMinimizer_mul_left hdet, hinv, hv, mulVec_mulVec, Matrix.mul_assoc,
    Matrix.mul_assoc, diagonal_mul_diagonal, diagonal_mul_diagonal]
  refine congrArg (fun v ↦ (constrainedMinimizer G (Qp.submatrix id
    (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) * diagonal v) *ᵥ
      B) (funext fun r ↦ ?_)
  have hx : ((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ≠ 0 := pow_ne_zero _ hL0
  have key : ((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ =
      (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ *
        ((L : ℝ) ^ (r.1.1.1.1 : ℕ) * ((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1)) := by
    rw [mul_pow_sub_one hd, pow_succ, _root_.mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hx), mul_one]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← key]

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_laplacian_constrainedMinimizer_le_inv_layerScale_pow_three` (the
print's averages read as the carrier's tower averages; all links of the torus; the plaquettes
only; `L ≥ 3`; `E = Δ'`; the operator `T` of record with its averaging mass `Qbᴴ W Qb`).

**CMP 102 (130) at the print's normalisation of `H₀`** (T. Bałaban, CMP 102 (1985), 277, (129),
(130), pp. 297–298: `H₀ B = G Q* (Q G Q*)⁻¹ (L^j η)⁻¹ B`, at `η = 1`, with the print's averages
`Q = Q_j(U)` (`towerBlockSumAverageNormalized`, CMP 99 (3.13)–(3.15))): for `L ≥ 3` and `a > 0`
there are a rate `λ > 0`, `C ≥ 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a` and the
colour algebra with `b`, `τ`, bound before the volume, the depth, the geometry, the separation and
the background, such that for every datum `B` living on one coarse bond `u`:
`‖(D_Uᴴ D_U (H₀ B))(x, ν)‖ ≤ C ℓ(x)⁻³ e^{-λ D(r(x), a_u)} ‖B‖`, `H₀ = G Qpᴴ (Qp G Qpᴴ)⁻¹ m⁻¹`,
`m = L^j`. In the print's measure `(L^{j'} η)^d` on the coarse bonds this is the form of the
kernel bound (130), `B₀ (L^j η)⁻³ (L^{j'} η)^{-d}`, with the decay in the layer distance from the
corner `r(x)` of `x` to the anchor `a_u` of `u`. Proof:
`constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq` (`H₀ B = H (m g)`,
`g = m^{d-1} B`), `exists_norm_laplacian_constrainedMinimizer_le_inv_layerScale_pow_three` at `g`,
and `m_u^{1-d} ‖g‖ = ‖B‖`. -/
theorem exists_norm_laplacian_constrainedMinimizer_normalized_le_pow_three
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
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
    ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b K)
        (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
      (∀ r, B r ≠ 0 → r.1 = u) → ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ : ι),
      ‖euclideanField ((of fun z z' : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          if z.1.2 = z'.1.2 then ((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
            torusDiffMatrix (fun l ↦ 𝒜 (W l))) (z.1.1, z.2) (z'.1.1, z'.2) else 0) *ᵥ
        fun b' ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qp.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
          ⟨b', Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
        C * (layerScale L k Ω x ^ 3)⁻¹ *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r, ‖B r‖ ^ 2) := by
  obtain ⟨lam, C, hlam, hC, εs, ϱs, νs, hεs, H⟩ :=
    exists_norm_laplacian_constrainedMinimizer_le_inv_layerScale_pow_three b τ htr hb
      (ι := ι) (κ := κ) hL ha
  have key : ∀ C' ℓ m E S : ℝ, m ≠ 0 →
      C' * ℓ * (m ^ Fintype.card ι)⁻¹ * m * E * (m ^ (Fintype.card ι - 1) * S) =
        C' * ℓ * E * S := fun C' ℓ m E S hm ↦ by
    have h1 : (m ^ Fintype.card ι)⁻¹ * (m * m ^ (Fintype.card ι - 1)) = 1 := by
      rw [mul_pow_sub_one Fintype.card_ne_zero, inv_mul_cancel₀ (pow_ne_zero _ hm)]
    calc C' * ℓ * (m ^ Fintype.card ι)⁻¹ * m * E * (m ^ (Fintype.card ι - 1) * S) =
          C' * ℓ * E * S * ((m ^ Fintype.card ι)⁻¹ * (m * m ^ (Fintype.card ι - 1))) := by ring
      _ = C' * ℓ * E * S := by rw [h1, mul_one]
  refine ⟨lam, C, hlam, hC, εs, ϱs, νs, hεs, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW
    Qb hQb Qp hQp u B hB x ν₁ ↦ ?_⟩
  rw [constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq b hkK W hQb hQp]
  have hg : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r ≠ 0 → r.1 = u :=
    fun r hr ↦ hB r (right_ne_zero_of_mul hr)
  refine (H N K k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb u _ hg x ν₁).trans
    (le_of_eq ?_)
  have hm : (0 : ℝ) < (L : ℝ) ^ (u.1.1.1 : ℕ) := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hnorm : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      ‖((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r‖ ^ 2 =
        (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι - 1)) ^ 2 * ‖B r‖ ^ 2 := fun r ↦ by
    by_cases h : B r = 0
    · rw [h, mul_zero, _root_.norm_zero]
      ring
    · rw [hB r h, norm_mul, Complex.norm_of_nonneg (pow_nonneg hm.le _), mul_pow]
  have hsum : √(∑ r, ‖((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) *
      B r‖ ^ 2) = ((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) * √(∑ r, ‖B r‖ ^ 2) := by
    rw [Finset.sum_congr rfl fun r _ ↦ hnorm r, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (pow_nonneg hm.le _)]
  rw [hsum]
  exact key C _ _ _ _ hm.ne'

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_laplacian_constrainedMinimizer_normalized_le_pow_three` (the print's
averages read as the carrier's tower averages; all links of the torus; the plaquettes only;
`L ≥ 3`; `E = Δ'`; the operator `T` of record with its averaging mass `Qbᴴ W Qb`). The print bounds
the kernel of `D P D*` (T. Bałaban, CMP 99 (1985), 389, (3.49)) and reads the value of the field;
here the bound reads the covariant differences of `H₀ B`, as in
`exists_norm_torusDiff_one_sub_landau_conjTranspose_constrainedMinimizer_le`.

**`D P D*` on `H₀` at the print's normalisation and the weights of the kernel form of (130)** (the
bounded operator `D P D*`, `P = 1 - R`, of T. Bałaban, CMP 102 (1985), 277, (134), p. 298, acting
on `H₀ B = G Q* (Q G Q*)⁻¹ (L^j η)⁻¹ B` of (129), p. 297, at `η = 1`, with the weights
`(L^j η)⁻³ (L^{j'} η)^{-d}` of (130)): for `L ≥ 3` and `a > 0` there are a rate `λ > 0`, `C ≥ 0`,
`ε_* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a` and the colour algebra with `b`, `τ`, bound
before the volume, the depth, the geometry, the separation and the background, such that for every
datum `B` living on one coarse bond `u`:
`‖(D P D* (H₀ B))(x, μ)‖ ≤ C ℓ(x)⁻³ e^{-λ D(r(x), a_u)} ‖B‖`, `H₀ = G Qpᴴ (Qp G Qpᴴ)⁻¹ m⁻¹`,
`m = L^j`. Proof:
`constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq` (`H₀ B = H (m g)`,
`g = m^{d-1} B`), `exists_norm_torusDiff_one_sub_landau_conjTranspose_constrainedMinimizer_le` at
`g` (the weights `ℓ(x)⁻² m_u^{-d}` at the rate `λ₂`), `inv_layerScale_sq_mul_exp_neg_layerDist_le`
at `ϱ ≥ 2 + 2 log L / λ₂` with `ℓ(a_u) = m_u` (`layer_anchor_of_isLevelBond`), and
`m_u^{-d} m_u m_u^{d-1} ‖B‖ = ‖B‖`: `λ = λ₂ / 2`, `C = C₂ L e^{λ d}`. -/
theorem exists_norm_torusDiff_one_sub_landau_constrainedMinimizer_normalized_le
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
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
    ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b K)
        (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
      (∀ r, B r ≠ 0 → r.1 = u) → ∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField ((((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {z : (ι → ZMod (towerSize L N K)) × κ // z.1 ∈ univ} → _)) *
          (1 - multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *
          ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {z : (ι → ZMod (towerSize L N K)) × κ // z.1 ∈ univ} → _))ᴴ) *ᵥ
        fun b' ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qp.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
          ⟨b', Or.inl (mem_univ _)⟩) (x, μ)‖ ≤
        C * (layerScale L k Ω x ^ 3)⁻¹ *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r, ‖B r‖ ^ 2) := by
  obtain ⟨lam₂, C, hlam₂, hC, εs, ϱs, νs, hεs, H⟩ :=
    exists_norm_torusDiff_one_sub_landau_conjTranspose_constrainedMinimizer_le b τ htr hb
      (ι := ι) (κ := κ) hL ha
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have key : ∀ ℓ2 ℓ3 E₂ E₁ m S : ℝ, 0 < m → 0 ≤ S →
      ℓ2 * E₂ ≤ L * Real.exp (lam₂ / 2 * Fintype.card ι) * ℓ3 * m * E₁ →
      C * ℓ2 * (m ^ Fintype.card ι)⁻¹ * E₂ * (m ^ (Fintype.card ι - 1) * S) ≤
        C * L * Real.exp (lam₂ / 2 * Fintype.card ι) * ℓ3 * E₁ * S :=
    fun ℓ2 ℓ3 E₂ E₁ m S hm hS hk ↦ by
      have h1 : (m ^ Fintype.card ι)⁻¹ * (m * m ^ (Fintype.card ι - 1)) = 1 := by
        rw [mul_pow_sub_one Fintype.card_ne_zero, inv_mul_cancel₀ (pow_ne_zero _ hm.ne')]
      have hP : 0 ≤ C * (m ^ Fintype.card ι)⁻¹ * m ^ (Fintype.card ι - 1) * S :=
        mul_nonneg (mul_nonneg (mul_nonneg hC (inv_nonneg.2 (pow_nonneg hm.le _)))
          (pow_nonneg hm.le _)) hS
      calc C * ℓ2 * (m ^ Fintype.card ι)⁻¹ * E₂ * (m ^ (Fintype.card ι - 1) * S)
          = C * (m ^ Fintype.card ι)⁻¹ * m ^ (Fintype.card ι - 1) * S * (ℓ2 * E₂) := by ring
        _ ≤ C * (m ^ Fintype.card ι)⁻¹ * m ^ (Fintype.card ι - 1) * S *
            (L * Real.exp (lam₂ / 2 * Fintype.card ι) * ℓ3 * m * E₁) :=
            mul_le_mul_of_nonneg_left hk hP
        _ = C * L * Real.exp (lam₂ / 2 * Fintype.card ι) * ℓ3 * E₁ * S *
            ((m ^ Fintype.card ι)⁻¹ * (m * m ^ (Fintype.card ι - 1))) := by ring
        _ = C * L * Real.exp (lam₂ / 2 * Fintype.card ι) * ℓ3 * E₁ * S := by rw [h1, mul_one]
  refine ⟨lam₂ / 2, C * L * Real.exp (lam₂ / 2 * Fintype.card ι), half_pos hlam₂,
    mul_nonneg (mul_nonneg hC hL0) (Real.exp_pos _).le, εs, max ϱs (2 + 2 * Real.log L / lam₂),
    νs, hεs, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb Qp hQp u B hB x μ ↦ ?_⟩
  rw [constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq b hkK W hQb hQp]
  have hg : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r ≠ 0 → r.1 = u :=
    fun r hr ↦ hB r (right_ne_zero_of_mul hr)
  have h := H N K k Ω hgeom hkK hN ϱ ((le_max_left _ _).trans hϱ) hsep W ε hε0 hε hW Qb hQb u _
    hg x μ
  have hm : (0 : ℝ) < (L : ℝ) ^ (u.1.1.1 : ℕ) := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hnorm : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      ‖((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r‖ ^ 2 =
        (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι - 1)) ^ 2 * ‖B r‖ ^ 2 := fun r ↦ by
    by_cases h0 : B r = 0
    · rw [h0, mul_zero, _root_.norm_zero]
      ring
    · rw [hB r h0, norm_mul, Complex.norm_of_nonneg (pow_nonneg hm.le _), mul_pow]
  have hsum : √(∑ r, ‖((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) *
      B r‖ ^ 2) = ((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) * √(∑ r, ‖B r‖ ^ 2) := by
    rw [Finset.sum_congr rfl fun r _ ↦ hnorm r, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (pow_nonneg hm.le _)]
  rw [hsum] at h
  have hℓa : layerScale L k Ω (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
      else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))) =
      (L : ℝ) ^ (u.1.1.1 : ℕ) := by
    rw [layerScale, (layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2).1]
  have hkey := inv_layerScale_sq_mul_exp_neg_layerDist_le hgeom hsep hlam₂
    ((le_max_right _ _).trans hϱ) (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
      else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))) x
  rw [hℓa] at hkey
  exact h.trans (key _ _ _ _ _ _ hm (Real.sqrt_nonneg _) hkey)

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_laplacian_constrainedMinimizer_normalized_le_pow_three` (the print's
averages read as the carrier's tower averages; all links of the torus; the plaquettes only;
`L ≥ 3`; `E = Δ'`; the operator `T` of record with its averaging mass `Qbᴴ W Qb`); `Δ'` is the
carrier's `hessianCurlDefect`, `H - ½ Cᴴ C` (T. Bałaban, CMP 99 (1985), 389, (3.10)), with the
bound (3.69) read at the plaquettes.

**`Δ'` on `H₀` at the print's normalisation and the weights of the kernel form of (130), with the
factor `ε`** (the bounded local operator `Δ'` of T. Bałaban, CMP 102 (1985), 277, (134), p. 298,
acting on `H₀ B = G Q* (Q G Q*)⁻¹ (L^j η)⁻¹ B` of (129), p. 297, at `η = 1`; the form of the bound
`|Δ' H B|_(-3) ≤ O(ε₁) |B|` that the print states for `H` after (139), p. 299, here for `H₀`): for
`L ≥ 3` and `a > 0` there are a rate `λ > 0`, `C ≥ 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, depending on
`d`, `L`, `a` and the colour algebra with `b`, `τ`, bound before the volume, the depth, the
geometry, the separation and the background, such that at every background with plaquettes within
`ε ℓ(p)⁻²` of `1`, `0 ≤ ε ≤ ε_*`, for every datum `B` living on one coarse bond `u`:
`‖(Δ' (H₀ B))(x, μ)‖ ≤ C ε ℓ(x)⁻³ e^{-λ D(r(x), a_u)} ‖B‖`, `H₀ = G Qpᴴ (Qp G Qpᴴ)⁻¹ m⁻¹`,
`m = L^j`. Proof: `constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq`
(`H₀ B = H (m g)`, `g = m^{d-1} B`), `exists_norm_hessianCurlDefect_constrainedMinimizer_le` at `g`
(the weights `ε ℓ(x)⁻² m_u^{-d}` at the rate `λ₂`), `inv_layerScale_sq_mul_exp_neg_layerDist_le`
at `ϱ ≥ 2 + 2 log L / λ₂` with `ℓ(a_u) = m_u`, and `m_u^{-d} m_u m_u^{d-1} ‖B‖ = ‖B‖`:
`λ = λ₂ / 2`, `C = C₂ L e^{λ d}`. -/
theorem exists_norm_hessianCurlDefect_constrainedMinimizer_normalized_le
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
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
    ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b K)
        (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
      (∀ r, B r ≠ 0 → r.1 = u) → ∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ
        fun b' ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qp.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
          ⟨b', Or.inl (mem_univ _)⟩) (x, μ)‖ ≤
        C * ε * (layerScale L k Ω x ^ 3)⁻¹ *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r, ‖B r‖ ^ 2) := by
  obtain ⟨lam₂, C, hlam₂, hC, εs, ϱs, νs, hεs, H⟩ :=
    exists_norm_hessianCurlDefect_constrainedMinimizer_le b τ htr hb (ι := ι) (κ := κ) hL ha
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have key : ∀ ε ℓ2 ℓ3 E₂ E₁ m S : ℝ, 0 ≤ ε → 0 < m → 0 ≤ S →
      ℓ2 * E₂ ≤ L * Real.exp (lam₂ / 2 * Fintype.card ι) * ℓ3 * m * E₁ →
      C * ε * ℓ2 * (m ^ Fintype.card ι)⁻¹ * E₂ * (m ^ (Fintype.card ι - 1) * S) ≤
        C * L * Real.exp (lam₂ / 2 * Fintype.card ι) * ε * ℓ3 * E₁ * S :=
    fun ε ℓ2 ℓ3 E₂ E₁ m S hε hm hS hk ↦ by
      have h1 : (m ^ Fintype.card ι)⁻¹ * (m * m ^ (Fintype.card ι - 1)) = 1 := by
        rw [mul_pow_sub_one Fintype.card_ne_zero, inv_mul_cancel₀ (pow_ne_zero _ hm.ne')]
      have hP : 0 ≤ C * ε * (m ^ Fintype.card ι)⁻¹ * m ^ (Fintype.card ι - 1) * S :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hε)
          (inv_nonneg.2 (pow_nonneg hm.le _))) (pow_nonneg hm.le _)) hS
      calc C * ε * ℓ2 * (m ^ Fintype.card ι)⁻¹ * E₂ * (m ^ (Fintype.card ι - 1) * S)
          = C * ε * (m ^ Fintype.card ι)⁻¹ * m ^ (Fintype.card ι - 1) * S * (ℓ2 * E₂) := by
            ring
        _ ≤ C * ε * (m ^ Fintype.card ι)⁻¹ * m ^ (Fintype.card ι - 1) * S *
            (L * Real.exp (lam₂ / 2 * Fintype.card ι) * ℓ3 * m * E₁) :=
            mul_le_mul_of_nonneg_left hk hP
        _ = C * L * Real.exp (lam₂ / 2 * Fintype.card ι) * ε * ℓ3 * E₁ * S *
            ((m ^ Fintype.card ι)⁻¹ * (m * m ^ (Fintype.card ι - 1))) := by ring
        _ = C * L * Real.exp (lam₂ / 2 * Fintype.card ι) * ε * ℓ3 * E₁ * S := by
            rw [h1, mul_one]
  refine ⟨lam₂ / 2, C * L * Real.exp (lam₂ / 2 * Fintype.card ι), half_pos hlam₂,
    mul_nonneg (mul_nonneg hC hL0) (Real.exp_pos _).le, εs, max ϱs (2 + 2 * Real.log L / lam₂),
    νs, hεs, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb Qp hQp u B hB x μ ↦ ?_⟩
  rw [constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq b hkK W hQb hQp]
  have hg : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r ≠ 0 → r.1 = u :=
    fun r hr ↦ hB r (right_ne_zero_of_mul hr)
  have h := H N K k Ω hgeom hkK hN ϱ ((le_max_left _ _).trans hϱ) hsep W ε hε0 hε hW Qb hQb u _
    hg x μ
  have hm : (0 : ℝ) < (L : ℝ) ^ (u.1.1.1 : ℕ) := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hnorm : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      ‖((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r‖ ^ 2 =
        (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι - 1)) ^ 2 * ‖B r‖ ^ 2 := fun r ↦ by
    by_cases h0 : B r = 0
    · rw [h0, mul_zero, _root_.norm_zero]
      ring
    · rw [hB r h0, norm_mul, Complex.norm_of_nonneg (pow_nonneg hm.le _), mul_pow]
  have hsum : √(∑ r, ‖((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) *
      B r‖ ^ 2) = ((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) * √(∑ r, ‖B r‖ ^ 2) := by
    rw [Finset.sum_congr rfl fun r _ ↦ hnorm r, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (pow_nonneg hm.le _)]
  rw [hsum] at h
  have hℓa : layerScale L k Ω (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
      else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))) =
      (L : ℝ) ^ (u.1.1.1 : ℕ) := by
    rw [layerScale, (layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2).1]
  have hkey := inv_layerScale_sq_mul_exp_neg_layerDist_le hgeom hsep hlam₂
    ((le_max_right _ _).trans hϱ) (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
      else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))) x
  rw [hℓa] at hkey
  exact h.trans (key _ _ _ _ _ _ _ hε0 hm (Real.sqrt_nonneg _) hkey)

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le` (the print's
averages read as the carrier's tower averages; all links of the torus; the plaquettes only;
`L ≥ 3`; `E = Δ'`; the operator `T` of record with its averaging mass `Qbᴴ W Qb`).

**The value of the print's `H₀`: CMP 99 (3.133) with the factor `(L^{j'} η)⁻¹`** (T. Bałaban,
CMP 102 (1985), 277, p. 297: `H₀ B = G Q* (Q G Q*)⁻¹ (L^j η)⁻¹ B` of (129) "satisfies the bound
(3.133)" of T. Bałaban, CMP 99 (1985), 389, p. 422, which for the operator solving the variational
problems carries "an additional factor `(L^j η)⁻¹`, or `(L^{j'} η)⁻¹`"; at `η = 1`): for `L ≥ 3`
and `a > 0` there are a rate `λ > 0`, `C ≥ 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`,
`a` and the colour algebra with `b`, `τ`, bound before the volume, the depth, the geometry, the
separation and the background, such that for every datum `B` living on one coarse bond `u`:
`‖(H₀ B)(x, ν)‖ ≤ C m_u⁻¹ e^{-λ D(r(x), a_u)} ‖B‖`, `H₀ = G Qpᴴ (Qp G Qpᴴ)⁻¹ m⁻¹`, `m = L^j`; in
the print's measure `(L^{j'} η)^d` on the coarse bonds this is the kernel bound
`O(1) (L^{j'} η)^{-1-d} e^{-δ d(y, y')}`. Proof:
`constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq` (`H₀ B = H (m g)`,
`g = m^{d-1} B`), `exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le` at `g` and
`m_u^{-d} m_u^{d-1} = m_u⁻¹`. -/
theorem exists_norm_constrainedMinimizer_normalized_le
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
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
    ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b K)
        (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
      (∀ r, B r ≠ 0 → r.1 = u) → ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ : ι),
      ‖euclideanField (fun b' ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qp.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
          ⟨b', Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
        C * ((L : ℝ) ^ (u.1.1.1 : ℕ))⁻¹ *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r, ‖B r‖ ^ 2) := by
  obtain ⟨lam, C, hlam, hC, εs, ϱs, νs, hεs, H⟩ :=
    exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le b τ htr hb (ι := ι)
      (κ := κ) hL ha
  have key : ∀ C' m E S : ℝ, m ≠ 0 →
      C' * (m ^ Fintype.card ι)⁻¹ * E * (m ^ (Fintype.card ι - 1) * S) = C' * m⁻¹ * E * S :=
    fun C' m E S hm ↦ by
      rw [← mul_pow_sub_one Fintype.card_ne_zero m, mul_inv]
      calc C' * (m⁻¹ * (m ^ (Fintype.card ι - 1))⁻¹) * E * (m ^ (Fintype.card ι - 1) * S)
          = C' * m⁻¹ * E * S * ((m ^ (Fintype.card ι - 1))⁻¹ * m ^ (Fintype.card ι - 1)) := by
            ring
        _ = C' * m⁻¹ * E * S := by rw [inv_mul_cancel₀ (pow_ne_zero _ hm), mul_one]
  refine ⟨lam, C, hlam, hC, εs, ϱs, νs, hεs,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb Qp hQp u B hB x ν₁ ↦ ?_⟩
  rw [constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq b hkK W hQb hQp]
  have hg : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r ≠ 0 → r.1 = u :=
    fun r hr ↦ hB r (right_ne_zero_of_mul hr)
  have h := H N K k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb u _ hg x ν₁
  have hm : (0 : ℝ) < (L : ℝ) ^ (u.1.1.1 : ℕ) := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hnorm : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      ‖((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r‖ ^ 2 =
        (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι - 1)) ^ 2 * ‖B r‖ ^ 2 := fun r ↦ by
    by_cases h0 : B r = 0
    · rw [h0, mul_zero, _root_.norm_zero]
      ring
    · rw [hB r h0, norm_mul, Complex.norm_of_nonneg (pow_nonneg hm.le _), mul_pow]
  have hsum : √(∑ r, ‖((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) *
      B r‖ ^ 2) = ((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) * √(∑ r, ‖B r‖ ^ 2) := by
    rw [Finset.sum_congr rfl fun r _ ↦ hnorm r, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (pow_nonneg hm.le _)]
  rw [hsum] at h
  exact h.trans (le_of_eq (key _ _ _ _ hm.ne'))

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_grad_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le` (the
print's averages read as the carrier's tower averages; all links of the torus; the plaquettes only;
`L ≥ 3`; `E = Δ'`; the operator `T` of record with its averaging mass `Qbᴴ W Qb`).

**The covariant differences of the print's `H₀`: CMP 99 (3.133) with the factor `(L^{j'} η)⁻¹`**
(T. Bałaban, CMP 102 (1985), 277, p. 297, and CMP 99 (1985), 389, (3.133), p. 422, as in
`exists_norm_constrainedMinimizer_normalized_le`, the first-difference part, at `η = 1`): for
`L ≥ 3` and `a > 0` there are a rate `λ > 0`, `C ≥ 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, depending on
`d`, `L`, `a` and the colour algebra with `b`, `τ`, bound before the volume, the depth, the
geometry, the separation and the background, such that for every datum `B` living on one coarse
bond `u`, every site `x` and directions `ν`, `μ`:
`‖D_μ (H₀ B)(·, ν)(x)‖ ≤ C ℓ(x)⁻¹ m_u⁻¹ e^{-λ D(r(x), a_u)} ‖B‖`, `H₀ = G Qpᴴ (Qp G Qpᴴ)⁻¹ m⁻¹`,
`m = L^j`. Proof: `constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq`,
`exists_norm_grad_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le` at `g = m^{d-1} B` and
`m_u^{-d} m_u^{d-1} = m_u⁻¹`. -/
theorem exists_norm_grad_constrainedMinimizer_normalized_le
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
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
    ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b K)
        (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
      (∀ r, B r ≠ 0 → r.1 = u) → ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ μ' : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qp.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
          ⟨((s.1, ν₁), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        C * ((layerScale L k Ω x)⁻¹ * ((L : ℝ) ^ (u.1.1.1 : ℕ))⁻¹) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r, ‖B r‖ ^ 2) := by
  obtain ⟨lam, C, hlam, hC, εs, ϱs, νs, hεs, H⟩ :=
    exists_norm_grad_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le b τ htr hb (ι := ι)
      (κ := κ) hL ha
  have key : ∀ C' l m E S : ℝ, m ≠ 0 →
      C' * (l * (m ^ Fintype.card ι)⁻¹) * E * (m ^ (Fintype.card ι - 1) * S) =
        C' * (l * m⁻¹) * E * S :=
    fun C' l m E S hm ↦ by
      rw [← mul_pow_sub_one Fintype.card_ne_zero m, mul_inv]
      calc C' * (l * (m⁻¹ * (m ^ (Fintype.card ι - 1))⁻¹)) * E *
            (m ^ (Fintype.card ι - 1) * S)
          = C' * (l * m⁻¹) * E * S *
            ((m ^ (Fintype.card ι - 1))⁻¹ * m ^ (Fintype.card ι - 1)) := by ring
        _ = C' * (l * m⁻¹) * E * S := by rw [inv_mul_cancel₀ (pow_ne_zero _ hm), mul_one]
  refine ⟨lam, C, hlam, hC, εs, ϱs, νs, hεs,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb Qp hQp u B hB x ν₁ μ' ↦ ?_⟩
  rw [constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq b hkK W hQb hQp]
  have hg : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r ≠ 0 → r.1 = u :=
    fun r hr ↦ hB r (right_ne_zero_of_mul hr)
  have h := H N K k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb u _ hg x ν₁ μ'
  have hm : (0 : ℝ) < (L : ℝ) ^ (u.1.1.1 : ℕ) := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hnorm : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      ‖((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r‖ ^ 2 =
        (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι - 1)) ^ 2 * ‖B r‖ ^ 2 := fun r ↦ by
    by_cases h0 : B r = 0
    · rw [h0, mul_zero, _root_.norm_zero]
      ring
    · rw [hB r h0, norm_mul, Complex.norm_of_nonneg (pow_nonneg hm.le _), mul_pow]
  have hsum : √(∑ r, ‖((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) *
      B r‖ ^ 2) = ((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) * √(∑ r, ‖B r‖ ^ 2) := by
    rw [Finset.sum_congr rfl fun r _ ↦ hnorm r, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (pow_nonneg hm.le _)]
  rw [hsum] at h
  exact h.trans (le_of_eq (key _ _ _ _ _ hm.ne'))

end PrintNormalisation

section PrintWitness

open scoped ComplexOrder Real Matrix.Norms.L2Operator MatrixOrder

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

attribute [local instance] instDecidableEqLevelBondRows

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- Said first: a WITNESS, at the colour algebra of the complex `2 × 2` matrices with `b`, `τ`
orthonormal for the real part of a positive trace; depth `K = k = 1`, every domain the whole torus;
the data of `towerLevelLineSum_rows_of_plaquette_witness` at the smallest of the three theorems'
`ε_*`.

**The hypotheses of `exists_norm_laplacian_constrainedMinimizer_normalized_le_pow_three`,
`exists_norm_torusDiff_one_sub_landau_constrainedMinimizer_normalized_le` and
`exists_norm_hessianCurlDefect_constrainedMinimizer_normalized_le` hold together at one curved
background, and the three conclusions hold there**: for `L ≥ 3`, directions `μ₀ < ν₀` and `a > 0`,
with the three theorems' rates and constants, there are a base `N + 1`, a geometry `Ω` with a coarse
bond, a plaquette constant `ε > 0` and a background `W` of `2 × 2` unitaries whose plaquettes are
within `ε ℓ(p)⁻²` of `1` and whose plaquette in the plane `(μ₀, ν₀)` is not `1` at any site, such
that `Δ_U`, `D P D*` and `Δ'` of the print's `H₀ B` obey the bounds of the kernel form of (130) for
every datum `B` living on one coarse bond. The theorems are applied at `N = max ν_*`,
`ϱ = max ϱ_*` and `ε = min ε_*`.

Exercises: (i) premise satisfiability of the three theorems, jointly, at one curved background;
their regime-dependent hypotheses (the budgets, the rates, the separation and counting conditions,
the smallness of the bootstrap, the plaquettes of the adjoint field) are compiled implications
inside the theorems; (iii) non-degeneracy: the curvature, the plaquette constant and a coarse bond
are stated in the same example. Not (ii). NOT shown: `Δ_U H₀ B ≠ 0`, `D P D* H₀ B ≠ 0` or
`Δ' H₀ B ≠ 0` at this background, or a lower bound of any side. -/
theorem normalized_constrainedMinimizer_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ lamL CL lamP CP lamE CE : ℝ, 0 < lamL ∧ 0 ≤ CL ∧ 0 < lamP ∧ 0 ≤ CP ∧ 0 < lamE ∧ 0 ≤ CE ∧
      ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε : ℝ), 0 < ε ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
      (let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      let Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverageNormalized contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)
      ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω)
        (B : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ),
        (∀ r, B r ≠ 0 → r.1 = u) → ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (μ : ι),
        ‖euclideanField ((of fun z z' : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
            if z.1.2 = z'.1.2 then ((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
              torusDiffMatrix (fun l ↦ 𝒜 (W l))) (z.1.1, z.2) (z'.1.1, z'.2) else 0) *ᵥ
          fun b' ↦ ((constrainedMinimizer
            (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
            (Qp.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω ×
              κ ↦ ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
            ⟨b', Or.inl (mem_univ _)⟩) (x, μ)‖ ≤
          CL * (layerScale L 1 Ω x ^ 3)⁻¹ *
            Real.exp (-(lamL * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (layerCorner L 1 Ω x)
              (if layer 1 Ω u.1.1.2 = u.1.1.1 then u.1.1.2
                else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                  (Pi.single u.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))))) *
            √(∑ r, ‖B r‖ ^ 2) ∧
        ‖euclideanField ((((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
              (Subtype.val : {z : (ι → ZMod (towerSize L (N + 1) 1)) × κ // z.1 ∈ univ} → _)) *
            (1 - multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a) *
            ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
              (Subtype.val : {z : (ι → ZMod (towerSize L (N + 1) 1)) × κ // z.1 ∈ univ} → _))ᴴ)
            *ᵥ fun b' ↦ ((constrainedMinimizer
            (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
            (Qp.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω ×
              κ ↦ ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
            ⟨b', Or.inl (mem_univ _)⟩) (x, μ)‖ ≤
          CP * (layerScale L 1 Ω x ^ 3)⁻¹ *
            Real.exp (-(lamP * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (layerCorner L 1 Ω x)
              (if layer 1 Ω u.1.1.2 = u.1.1.1 then u.1.1.2
                else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                  (Pi.single u.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))))) *
            √(∑ r, ‖B r‖ ^ 2) ∧
        ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ
          fun b' ↦ ((constrainedMinimizer
            (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
            (Qp.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω ×
              κ ↦ ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
            ⟨b', Or.inl (mem_univ _)⟩) (x, μ)‖ ≤
          CE * ε * (layerScale L 1 Ω x ^ 3)⁻¹ *
            Real.exp (-(lamE * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (layerCorner L 1 Ω x)
              (if layer 1 Ω u.1.1.2 = u.1.1.1 then u.1.1.2
                else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                  (Pi.single u.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))))) *
            √(∑ r, ‖B r‖ ^ 2)) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨lamL, CL, hlamL, hCL, εL, ϱL, νL, hεL, HL⟩ :=
    exists_norm_laplacian_constrainedMinimizer_normalized_le_pow_three b τ htr hb
      (ι := ι) (κ := κ) hL ha
  obtain ⟨lamP, CP, hlamP, hCP, εP, ϱP, νP, hεP, HP⟩ :=
    exists_norm_torusDiff_one_sub_landau_constrainedMinimizer_normalized_le b τ htr hb
      (ι := ι) (κ := κ) hL ha
  obtain ⟨lamE, CE, hlamE, hCE, εE, ϱE, νE, hεE, HE⟩ :=
    exists_norm_hessianCurlDefect_constrainedMinimizer_normalized_le b τ htr hb
      (ι := ι) (κ := κ) hL ha
  have hε : 0 < min εL (min εP εE) := lt_min hεL (lt_min hεP hεE)
  obtain ⟨Ω, W, -, hgeom, hsep, -, -, hW, -, -, hcurv, hne, -⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν (max νL (max νP νE)) hε
      one_pos
  refine ⟨lamL, CL, lamP, CP, lamE, CE, hlamL, hCL, hlamP, hCP, hlamE, hCE, max νL (max νP νE), Ω,
    W, min εL (min εP εE), hε, hcurv, hne, hW, ?_⟩
  intro Qb Qp u B hB x μ
  have hN : max νL (max νP νE) ≤ max νL (max νP νE) + 1 := Nat.le_succ _
  exact ⟨HL (max νL (max νP νE) + 1) 1 1 Ω hgeom le_rfl ((le_max_left _ _).trans hN)
      (max ϱL (max ϱP ϱE)) (le_max_left _ _) (hsep _) W (min εL (min εP εE)) hε.le
      (min_le_left _ _) hW Qb rfl Qp rfl u B hB x μ,
    HP (max νL (max νP νE) + 1) 1 1 Ω hgeom le_rfl
      (((le_max_left _ _).trans (le_max_right _ _)).trans hN)
      (max ϱL (max ϱP ϱE)) ((le_max_left _ _).trans (le_max_right _ _)) (hsep _) W
      (min εL (min εP εE)) hε.le ((min_le_right _ _).trans (min_le_left _ _)) hW Qb rfl Qp rfl
      u B hB x μ,
    HE (max νL (max νP νE) + 1) 1 1 Ω hgeom le_rfl
      (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
      (max ϱL (max ϱP ϱE)) ((le_max_right _ _).trans (le_max_right _ _)) (hsep _) W
      (min εL (min εP εE)) hε.le ((min_le_right _ _).trans (min_le_right _ _)) hW Qb rfl Qp rfl
      u B hB x μ⟩

/-- Said first: a WITNESS, at the colour algebra of the complex `2 × 2` matrices with `b`, `τ`
orthonormal for the real part of a positive trace; depth `K = k = 1`, every domain the whole torus;
the data of `towerLevelLineSum_rows_of_plaquette_witness` at the smaller of the two theorems' `ε_*`.

**The hypotheses of `exists_norm_constrainedMinimizer_normalized_le` and
`exists_norm_grad_constrainedMinimizer_normalized_le` hold together at one curved background, and
both conclusions hold there**: for `L ≥ 3`, directions `μ₀ < ν₀` and `a > 0`, with the two
theorems' rates and constants, there are a base `N + 1`, a geometry `Ω` with a coarse bond, a
plaquette constant `ε > 0` and a background `W` of `2 × 2` unitaries whose plaquettes are within
`ε ℓ(p)⁻²` of `1` and whose plaquette in the plane `(μ₀, ν₀)` is not `1` at any site, such that the
value and the covariant differences of the print's `H₀ B` obey the bounds of CMP 99 (3.133) with the
factor `(L^{j'} η)⁻¹` for every datum `B` living on one coarse bond.

Exercises: (i) premise satisfiability of the two theorems, jointly, at one curved background;
their regime-dependent hypotheses are compiled implications inside the theorems; (iii)
non-degeneracy: the curvature, the plaquette constant and a coarse bond are stated in the same
example. Not (ii). NOT shown: `H₀ B ≠ 0` at this background, or a lower bound of either side. -/
theorem normalized_constrainedMinimizer_value_grad_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ lamV CV lamG CG : ℝ, 0 < lamV ∧ 0 ≤ CV ∧ 0 < lamG ∧ 0 ≤ CG ∧
      ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε : ℝ), 0 < ε ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
      (let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      let Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverageNormalized contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)
      ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω)
        (B : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ),
        (∀ r, B r ≠ 0 → r.1 = u) → ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν₁ μ' : ι),
        ‖euclideanField (fun b' ↦ ((constrainedMinimizer
            (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
            (Qp.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω ×
              κ ↦ ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
            ⟨b', Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
          CV * ((L : ℝ) ^ (u.1.1.1 : ℕ))⁻¹ *
            Real.exp (-(lamV * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (layerCorner L 1 Ω x)
              (if layer 1 Ω u.1.1.2 = u.1.1.1 then u.1.1.2
                else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                  (Pi.single u.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))))) *
            √(∑ r, ‖B r‖ ^ 2) ∧
        ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun s ↦ ((constrainedMinimizer
            (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
            (Qp.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω ×
              κ ↦ ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
            ⟨((s.1, ν₁), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
          CG * ((layerScale L 1 Ω x)⁻¹ * ((L : ℝ) ^ (u.1.1.1 : ℕ))⁻¹) *
            Real.exp (-(lamG * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (layerCorner L 1 Ω x)
              (if layer 1 Ω u.1.1.2 = u.1.1.1 then u.1.1.2
                else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                  (Pi.single u.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))))) *
            √(∑ r, ‖B r‖ ^ 2)) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨lamV, CV, hlamV, hCV, εV, ϱV, νV, hεV, HV⟩ :=
    exists_norm_constrainedMinimizer_normalized_le b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨lamG, CG, hlamG, hCG, εG, ϱG, νG, hεG, HG⟩ :=
    exists_norm_grad_constrainedMinimizer_normalized_le b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨Ω, W, -, hgeom, hsep, -, -, hW, -, -, hcurv, hne, -⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν (max νV νG)
      (lt_min hεV hεG) one_pos
  refine ⟨lamV, CV, lamG, CG, hlamV, hCV, hlamG, hCG, max νV νG, Ω, W, min εV εG,
    lt_min hεV hεG, hcurv, hne, hW, ?_⟩
  intro Qb Qp u B hB x ν₁ μ'
  exact ⟨HV (max νV νG + 1) 1 1 Ω hgeom le_rfl ((le_max_left _ _).trans (Nat.le_succ _))
      (max ϱV ϱG) (le_max_left _ _) (hsep _) W (min εV εG) (lt_min hεV hεG).le
      (min_le_left _ _) hW Qb rfl Qp rfl u B hB x ν₁,
    HG (max νV νG + 1) 1 1 Ω hgeom le_rfl ((le_max_right _ _).trans (Nat.le_succ _))
      (max ϱV ϱG) (le_max_right _ _) (hsep _) W (min εV εG) (lt_min hεV hεG).le
      (min_le_right _ _) hW Qb rfl Qp rfl u B hB x ν₁ μ'⟩

end PrintWitness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.towerBlockSumAverage_towerFaceInverse_of_rows' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerBlockSumAverage_towerFaceInverse_of_rows

/-- info:
'LatticeGauge.stepBlockSumAverage_stepFaceInverse_of_isUnit' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepBlockSumAverage_stepFaceInverse_of_isUnit

/-- info:
'LatticeGauge.Multiscale.blockCorner_eq_of_towerIndex_eq' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.blockCorner_eq_of_towerIndex_eq

/-- info:
'LatticeGauge.Multiscale.blockCorner_eq_add_of_towerIndex_eq_add' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.blockCorner_eq_add_of_towerIndex_eq_add

/-- info:
'LatticeGauge.Multiscale.towerBlockSumAverage_towerFaceInverse_apply_eq_zero_of_lt' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.towerBlockSumAverage_towerFaceInverse_apply_eq_zero_of_lt

/-- info:
'LatticeGauge.Multiscale.surjective_towerBlockSumAverage_levelBond' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.surjective_towerBlockSumAverage_levelBond

/-- info:
'LatticeGauge.Multiscale.injective_vecMul_towerLevelLineSum_of_isUnit' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.injective_vecMul_towerLevelLineSum_of_isUnit

/-- info:
'LatticeGauge.Multiscale.exists_isUnit_stepFaceBlock_levelFieldN' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_isUnit_stepFaceBlock_levelFieldN

/-- info:
'LatticeGauge.Multiscale.exists_injective_vecMul_towerLevelLineSum_of_plaquette' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_injective_vecMul_towerLevelLineSum_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_isLeast_constrainedMinimizer_gaugeComplementHessian_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_isLeast_constrainedMinimizer_gaugeComplementHessian_of_plaquette

/-- info:
'LatticeGauge.Multiscale.constrainedMinimizer_gaugeComplementHessian_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.constrainedMinimizer_gaugeComplementHessian_witness

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_laplacian_inv_add_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_laplacian_inv_add_le_of_rows

/-- info:
'LatticeGauge.exists_laplacian_inv_add_le_of_rows_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_laplacian_inv_add_le_of_rows_contourFrame_const_univ

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_rowMean_conjTranspose_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_rowMean_conjTranspose_mulVec_le

/-- info:
'LatticeGauge.Multiscale.norm_le_of_cells_of_bondOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_le_of_cells_of_bondOn

/-- info:
'LatticeGauge.Multiscale.norm_le_of_constrainedMinimizer_mul_mulVec_of_rowBounds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_le_of_constrainedMinimizer_mul_mulVec_of_rowBounds

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_componentwiseLaplacian_mulVec_le_of_decay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_componentwiseLaplacian_mulVec_le_of_decay

/-- info:
'LatticeGauge.Multiscale.norm_componentwiseLaplacian_constrainedMinimizer_mul_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_componentwiseLaplacian_constrainedMinimizer_mul_mulVec_le

/-- info:
'LatticeGauge.Multiscale.le_mul_mul_mul_mul_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.le_mul_mul_mul_mul_of_le

/-- info:
'LatticeGauge.Multiscale.add_mul_mul_mul_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.add_mul_mul_mul_le_of_le

/-- info:
'LatticeGauge.Multiscale.le_of_le_of_componentwiseLaplacian_rate_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.le_of_le_of_componentwiseLaplacian_rate_eq

/-- info:
'LatticeGauge.Multiscale.exists_norm_laplacian_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_laplacian_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le

/-- info:
'LatticeGauge.Multiscale.laplacian_constrainedMinimizer_hessianCurlDefect_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.laplacian_constrainedMinimizer_hessianCurlDefect_curved_witness

/-- info:
'LatticeGauge.Multiscale.exists_injective_vecMul_towerLevelLineSum_of_layerScale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_injective_vecMul_towerLevelLineSum_of_layerScale

/-- info:
'LatticeGauge.Multiscale.exists_isLeast_constrainedMinimizer_gaugeComplementHessian_of_layerScale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_isLeast_constrainedMinimizer_gaugeComplementHessian_of_layerScale

/-- info:
'LatticeGauge.Multiscale.constrainedMinimizer_gaugeComplementHessian_layerScale_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.constrainedMinimizer_gaugeComplementHessian_layerScale_curved_witness

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_conjTranspose_torusDiffMatrix_mulVec_le_of_grad'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_conjTranspose_torusDiffMatrix_mulVec_le_of_grad

/-- info:
'LatticeGauge.Multiscale.submatrix_mul_mul_conjTranspose_submatrix_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.submatrix_mul_mul_conjTranspose_submatrix_mulVec

/-- info:
'LatticeGauge.Multiscale.exists_norm_torusDiff_one_sub_landau_conjTranspose_mulVec_le_of_grad'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_torusDiff_one_sub_landau_conjTranspose_mulVec_le_of_grad

/-- info:
'LatticeGauge.Multiscale.exists_norm_torusDiff_one_sub_landau_conjTranspose_constrainedMinimizer_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_torusDiff_one_sub_landau_conjTranspose_constrainedMinimizer_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_hessianCurlDefect_mulVec_le_of_decay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_hessianCurlDefect_mulVec_le_of_decay

/-- info:
'LatticeGauge.Multiscale.exists_norm_hessianCurlDefect_constrainedMinimizer_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_hessianCurlDefect_constrainedMinimizer_le

/-- info:
'LatticeGauge.Multiscale.forceWeights_constrainedMinimizer_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.forceWeights_constrainedMinimizer_curved_witness

/-- info:
'LatticeGauge.Multiscale.exists_norm_laplacian_constrainedMinimizer_le_inv_layerScale_pow_three'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_laplacian_constrainedMinimizer_le_inv_layerScale_pow_three

/-- info:
'LatticeGauge.Multiscale.eq_diagonal_mul_of_towerBlockSumAverage_normalized'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.eq_diagonal_mul_of_towerBlockSumAverage_normalized

/-- info:
'LatticeGauge.Multiscale.constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq

/-- info:
'LatticeGauge.Multiscale.exists_norm_laplacian_constrainedMinimizer_normalized_le_pow_three'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_laplacian_constrainedMinimizer_normalized_le_pow_three

/-- info:
'LatticeGauge.Multiscale.inv_layerScale_sq_mul_exp_neg_layerDist_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.inv_layerScale_sq_mul_exp_neg_layerDist_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_torusDiff_one_sub_landau_constrainedMinimizer_normalized_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_torusDiff_one_sub_landau_constrainedMinimizer_normalized_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_hessianCurlDefect_constrainedMinimizer_normalized_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_hessianCurlDefect_constrainedMinimizer_normalized_le

/-- info:
'LatticeGauge.Multiscale.normalized_constrainedMinimizer_curved_witness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.normalized_constrainedMinimizer_curved_witness

/-- info:
'LatticeGauge.Multiscale.exists_norm_constrainedMinimizer_normalized_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_constrainedMinimizer_normalized_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_grad_constrainedMinimizer_normalized_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_grad_constrainedMinimizer_normalized_le

/-- info:
'LatticeGauge.Multiscale.normalized_constrainedMinimizer_value_grad_curved_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.normalized_constrainedMinimizer_value_grad_curved_witness
