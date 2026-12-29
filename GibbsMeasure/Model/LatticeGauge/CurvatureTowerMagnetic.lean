/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerTranslation
public import GibbsMeasure.Model.LatticeGauge.TowerTranslation
public import GibbsMeasure.Model.LatticeGauge.TowerLineLift
public import GibbsMeasure.Model.LatticeGauge.TowerGaugeCovariance
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.DiagonalPeriod
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.SaddleDeterminant
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticTorusCovariant
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerSplit
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticTorusBlock

/-!
# The Lagrangian of the tower at the constant curvature backgrounds under magnetic translations

Under link quantization the translates of the backgrounds
`U_s = curvatureBackground L N K t₀ θ c s` are their gauge transforms by the abelian gauge
functions `g_u(x) = exp (-i s θ(ũ, x̃) t₀)` (`fieldShift_curvatureBackground`). Combined with the
translation invariance (`towerLagrangian_fieldShift`) and the gauge covariance of the Lagrangian
with zero multipliers, this gives its invariance under the magnetic translations
`Y ↦ Ad(g_u⁻¹) Y(· + u)` of the fluctuations:

* `towerLagrangian_gaugeTransform`: **gauge covariance of the Lagrangian with zero
  multipliers**, at every background and every set of plaquettes, for a cyclic `τ`;
* `towerLagrangian_curvatureBackground_frameConjInv_fieldShift`: **the Lagrangian over all
  plaquettes at `U_s` is invariant under the magnetic translations**;
* `exists_continuousLinearEquiv_frameConjInv_fieldShift`,
  `fderiv_fderiv_towerLagrangian_curvatureBackground_frameConjInv_fieldShift`: the magnetic
  translations are continuous linear equivalences, hence **the Hessian form at `U_s`, whose
  matrix is `towerHessianMatrix`, is invariant under them**, with no regularity hypothesis;
* `exists_noncentral_isLinkQuantizedAlong_intPhase`: the hypothesis of link quantization holds,
  with integral link fluxes that need not vanish, along a generator of
  `Matrix (Fin 2) (Fin 2) ℂ` that is not central.
* `toMatrix_frameConjInv_mul_gaussianStepMatrix_curvatureBackground`,
  `toMatrix_frameConjInv_mul_towerConstraint_curvatureBackground`: **the step matrices and the
  composed constraint at `U_s` under the magnetic translations**: with the row and the column
  translated and the row rotated by the frames of the coarser level, they are themselves with
  the column rotated by the frames of the finer level, `Φ (q translated) = q Φ`
  (`TowerGaugeCovariance`, `TowerTranslation`); no differentiability and no smallness of the
  curvature is asked.
* `towerHessianMatrix_gaugeTransform`,
  `towerHessianMatrix_curvatureBackground_submatrix_linkTranslate`: **the matrix form of the
  invariance of the Hessian**: for a cyclic `τ`, the Hessian matrix `H` with zero multipliers
  satisfies `H(u · U) = Φ(u)ᵀ H(U) Φ(u)` at every background and for every set of plaquettes,
  `Φ(u)` the matrix of `frameConjInv u` in the basis `levelBasis b K`; hence, for a cyclic `τ`
  and under link quantization, `H(U_s)` over all plaquettes, with zero multipliers and both
  indices translated by `u`, is `Φ(g_u)ᵀ H(U_s) Φ(g_u)`, for every translation `u` of the finest
  torus. The matrices `Φ` are block diagonal over the links and orthogonal in a basis
  orthonormal for a cyclic functional
  (`transpose_toMatrix_frameConjInv_mul_self`, `TowerGaugeCovariance`).
* `fromBlocks_towerHessianMatrix_add_gaugeTransform`,
  `fromBlocks_towerHessianMatrix_add_curvatureBackground_submatrix`: **the saddle matrix**
  `Σ = [[A + σ_totᵀ σ_tot, Q_kᵀ], [-Q_k, 0]]` of the tower (`A` the Hessian matrix with zero
  multipliers) **is gauge covariant**: for a cyclic `τ`, a basis `b` orthonormal for `τ` and
  `k ≤ K`, at every background and for every set of plaquettes
  `Σ(u · U) = diag(P₀, P₁)ᵀ Σ(U) diag(P₀, P₁)` with the orthogonal matrices `P₀ = Φ_K(u)`,
  `P₁ = Φ_{K-k}(u)` of the frame rotations; hence, for a cyclic `τ`, a basis `b` orthonormal for
  `τ`, `k ≤ K` and under link quantization, **the saddle matrix at `U_s`** over all plaquettes
  **is invariant under the magnetic translations** of the levels `i ≤ K - k`: with its indices
  translated it is `diag(P₀, P₁)ᵀ Σ(U_s) diag(P₀, P₁)` (the composed slice:
  `transpose_towerSlice_mul_self_gaugeTransform`, `TowerGaugeCovariance`).
* `sum_toMatrix_frameConjInv_expUnitary_smul_mul_apply`,
  `of_mul_map_transpose_toMatrix_frameConjInv_expUnitary_smul`: **the charge sectors of the
  frame rotations**: on `Matrix n n ℂ`, for `t₀` the diagonal matrix of a real vector `d`, any
  real basis `b` of the Hermitian matrices and the gauge function `g(x) = exp (i φ(x) t₀)` of a
  level, the matrix `Φ` of the frame rotation satisfies
  `∑_p Φ (l, p) (l', q) (b p)_jk = δ_{l l'} exp (-i φ(x) (d_j - d_k)) (b q)_jk`; for a cyclic `τ`
  and `b` orthonormal for `τ`, with `E` the complex matrix of the entries of the basis on the
  links, `E Φᵀ = diag (exp (i φ(x) (d_j - d_k))) E`: the entry `(j, k)` carries the charge
  `d_j - d_k` (`Matrix.sum_toMatrix_unitaryConjLinear_expUnitary_smul_mul_apply`).
* `fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_submatrix`: **the
  saddle matrix at `U_s` in the coordinates of the entries**: under the hypotheses of the
  invariance above and for `t₀` diagonal, `E Σ^u Eᴴ = W (E Σ Eᴴ) Wᴴ` with
  `E = diag (E_K, E_{K-k})` and `W` the diagonal matrix of the phases
  `exp (-i s θ(ũ, x̃) (d_j - d_k))` at `(l, (j, k))`: the
  block between two charge sectors `q`, `q'` is multiplied by the phase of `q` at the row and
  of `-q'` at the column.
* `isTorusQuantized_smul_of_isLinkQuantizedAlong`: link quantization of `θ` along `t₀ = diag d`
  on `(ℤ/M)^ι` gives the torus quantization (`MagneticKernel.IsTorusQuantized`) of the scalar
  form `(d_j - d_k) θ` of every charge: the phases of the charge sectors descend to the torus.
* `of_mul_map_towerHessianMatrix_curvatureBackground_submatrix`,
  `of_entries_submatrix_linkTranslate`,
  `submatrix_of_mul_map_towerHessianMatrix_curvatureBackground`: **the
  Hessian matrix at `U_s` in the coordinates of the entries**: for `A = Matrix n n ℂ`,
  `t₀ = diag d`, a cyclic `τ`, a basis `b` orthonormal for `τ` and `s θ` link quantized along `t₀`
  on the finest torus, with `H` the Hessian matrix with zero multipliers over all plaquettes, for
  EVERY translation `u` of the finest torus: `E H^u Eᴴ = W (E H Eᴴ) Wᴴ` with the phases
  `exp (-i s θ(ũ, x̃) (d_j - d_k))`; the matrix `E` of the entries commutes with the translations
  of the links (no hypothesis), so that `Ξ = E H Eᴴ` with both indices translated by `u` is
  `W Ξ Wᴴ`.
* `isMagneticCovariant_of_mul_map_towerHessianMatrix_curvatureBackground`: **the Hessian at `U_s`
  is magnetically covariant in each charge sector**: under the same hypotheses
  (`A = Matrix n n ℂ`, `t₀ = diag d`, `τ` cyclic, `b` orthonormal for `τ`, link quantization of
  `s θ` along `t₀` on the finest torus, zero multipliers, all plaquettes), the block of `E H Eᴴ`
  on the pairs of charge `q = d_j - d_k`, a matrix on the sites of the finest torus with the
  fibre of the directions and of those pairs, is `MagneticKernel.IsMagneticCovariant` for the
  form `-(q s θ).flip` (`MagneticKernel.IsTorusQuantized.isMagneticCovariant_neg_flip_iff`).
* `submatrix_fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground`: **the saddle matrix
  in the coordinates of the entries is twisted covariant**: for `A = Matrix n n ℂ`, `t₀ = diag d`,
  `τ` cyclic, `b` orthonormal for `τ`, link quantization of `s θ` along `t₀` on the finest torus,
  zero multipliers, all plaquettes, `k ≤ K` and a translation of a level `i ≤ K - k`,
  `Ξ = E Σ Eᴴ` with its indices translated by that translation is `W Ξ Wᴴ`.
* `fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_const`,
  `fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_eq_zero`: **the blocks of the
  saddle matrix between different charges vanish**: for `A = Matrix n n ℂ`, `t₀ = diag d`, `τ`
  cyclic, `b` orthonormal for `τ`, zero multipliers, all plaquettes and `k ≤ K` (no link
  quantization is asked), the constant gauge transformations `exp (i r t₀)` fix `U_s`
  (`gaugeTransform_const_of_commute`, `CurvatureTowerSplit`), so `Ξ = E Σ Eᴴ` satisfies
  `Ξ = W_r Ξ W_rᴴ` with the constant phases `exp (i r (d_j - d_k))` for every real `r`; at
  `r = π / (q - q')` this makes the entry of `Ξ` at two indices of different charges `q ≠ q'`
  vanish.
* `of_entries_conjTranspose_mul_eq_one`,
  `det_fromBlocks_towerHessianMatrix_add_curvatureBackground`:
  **the determinant per charge sector**: for a basis `b` orthonormal for `re tr` the matrix `E` of
  the entries on the links of a level is unitary
  (`Matrix.conjTranspose_entries_mul_entries_eq_one`,
  `Matrix.entries_mul_conjTranspose_entries_eq_one`, `HermitianCoordinates`); hence for
  `A = Matrix n n ℂ`, `t₀ = diag d`, `τ = re tr`, zero multipliers, all plaquettes and `k ≤ K` (no
  link quantization), `det Σ = det (E Σ Eᴴ)` is the product over the charges `q` of the
  determinants of the diagonal blocks of `E Σ Eᴴ` on the indices of charge `q`; for
  `τ = α re tr`, `α > 0` (the print's `½ re tr`), `det Σ = α ^ m ∏_q det (E Σ Eᴴ)_{q q}`
  (`det_fromBlocks_towerHessianMatrix_add_curvatureBackground_of_smul_reTrace`).
* `toTorus_smul_torusLift_eq_levelShift`, `piBlockEquiv_symm_add_levelShift`,
  `toTorus_smul_torusLift_add_eq_piBlockEquiv`, `toTorus_smul_torusLift_add_levelEmbedN`: **the
  chart of the blocks of side `L^k` over the torus of the level `K - k`**, for `k ≤ K` (the
  third statement asks no condition on `k`), through any ring
  isomorphism `e : ℤ/(L^k L^{K-k} N) ≅ ℤ/(L^K N)`: the site `e (L^k z + r)` is the class of
  `L^k z̃ + r̃`, a translation `w` of the level `K - k` acts on it as `levelShift` of `w`, and the
  embedded sites of the level `K - k` are the classes of `L^k z̃ + c̃`, `c` the embedded site of
  `0`.
* `isMagneticCovariant_blockChart_fromBlocks_curvatureBackground`: **the charge sector blocks of
  the saddle matrix are magnetically covariant on the torus of the multipliers**: for
  `A = Matrix n n ℂ`, `t₀ = diag d`, `τ` cyclic, `b` orthonormal for `τ`, link quantization of
  `s θ` along `t₀` on the finest torus, zero multipliers, all plaquettes and `k ≤ K`, the block of
  `E Σ Eᴴ` on the fields and multipliers of one charge `q`, indexed on the torus of the level
  `K - k` through the chart above (fibre: the fields `(r, μ)` and the multipliers `μ` of charge
  `q`), in the diagonal gauge of the offsets, is `MagneticKernel.IsMagneticCovariant` for the form
  `L^{2k} (-(q s θ).flip)` (`MagneticKernel.IsTorusQuantized.isMagneticCovariant_offset`).

* `bijOn_blockChart_charge`,
  `det_toSquareBlock_fromBlocks_curvatureBackground_eq_det_magneticPeriodize`: **the determinant
  of a charge sector block reduced to one cell of the magnetic translations**: the chart above is
  a bijection onto the indices of one charge, so, under the hypotheses of the previous item, the
  diagonal block of `E Σ Eᴴ` of the charge `q₀ = d p₀.1 - d p₀.2` (a factor of `det Σ`) has the
  determinant of `T_{N'}(Z)`, `N' = L^{K-k} N`, the magnetic periodization for
  `L^{2k} (-(q₀ s θ).flip)` of the finitely supported kernel `Z` with values in the matrices on
  one cell (the fields of one block, the multipliers, the pairs of charge `q₀`)
  (`MagneticKernel.IsMagneticCovariant.det_toSquareBlock_eq`).
* `det_toSquareBlock_fromBlocks_curvatureBackground_eq_det_magneticPeriodize_valMinAbs`: **the
  same determinant at the centred column**: the column of the sector block unwrapped at the
  centred representatives `v_a = (u a).valMinAbs`, `|v_a| ≤ N' / 2`
  (`MagneticKernel.IsMagneticCovariant.det_toSquareBlock_eq_of_section`,
  `MagneticKernel.toTorus_valMinAbs`), where a column carried by a box `|v_a| ≤ R`, `2 R < N'`, is
  the kernel itself (`MagneticKernel.torusFold_eq_apply_valMinAbs`).

The power form of that determinant, `exp (Λ + W) ^ (N' ^ |ι|)` with `|W| ≤ |F| e^{-ε N'} Y`
(`MagneticKernel.TwistedL1.det_torusHom_eq` at `x₀ = 1`), is not stated in this file: it needs
the elements `(1 - t) 1 + t X`, `t ∈ [0, 1]`, of the centred column `X` in a weighted twisted
algebra `TwistedL1 (expL1 ε)` to be units with `‖((1 - t) 1 + t X)⁻¹ (X - 1)‖ ≤ Y`, and it is
proved with that segment as a conclusion in
`exists_det_toSquareBlock_curvatureBackground_eq_exp_pow_centred` (`SectorPowerForm`).
`MagneticKernel.HasTwistedJet.exists_isUnit_segment_one_of_reindex_eq_fromBlocks` gives that
premise in the regime of small fluxes `|q₀ s L^{2k}| ≤ s₀` from a jet of the column in `s` and a
flat symbol that is, at every momentum, the saddle-point matrix of an accretive corner whose
augmented form is strictly accretive and of a surjective constraint. The range of the sector column
is proved in `TowerMatrixLocality`: `R = 1` in the chart at every background
(`eq_zero_or_eq_one_or_eq_neg_one_of_fromBlocks_blockChart_ne_zero`), and the centred column
vanishes off the box `|v_a| ≤ 1` (`abs_le_one_of_mapDomain_valMinAbs_blockChart_ne_zero`, the
hypothesis of `MagneticKernel.torusFold_eq_apply_valMinAbs` at `R = 1`, `N' ≥ 3`). At a pulled-back
background the centred sector column does not depend on the side
(`exists_mapDomain_valMinAbs_blockChart_torusReduce_uniform`, `TowerMatrixCover`), and its flat
symbol at `s = 0` is `exists_reindex_symbT_mapDomain_valMinAbs_blockChart_one_eq_fromBlocks`
(`FlatSectorColumn`, for `τ = re tr`). Its jet in `s` is taken on the column `h(s)` of the centred
frame on a fixed side, which equals the sector column at every quantized flux near `0`
(`eventually_mapDomain_valMinAbs_blockChart_curvatureBackground_eq_centred`), with order zero
carrying the flat saddle symbol
(`exists_hasTwistedJet_mapDomain_valMinAbs_blockChart_centred_saddle`,
`exists_hasTwistedJet_centred_column_saddle_of_smul_reTrace`; `SectorColumnFrame`).
Examples with a cyclic `τ`, a noncentral generator and a nonflat background
together are `exists_noncentral_nonflat_towerLagrangian_curvatureBackground` and, with an
orthonormal basis, for the saddle matrix,
`exists_noncentral_nonflat_fromBlocks_curvatureBackground` (`CurvatureTowerMagneticWitness`).

## References

* J. Zak, *Magnetic translation group*, Phys. Rev. 134 (1964), A1602–A1606.
-/

@[expose] public section

namespace LatticeGauge

/-! ### The Lagrangian and its Hessian form under the magnetic translations -/

section Magnetic

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N K : ℕ} [NeZero L]
  [NeZero N]

/-- **The Lagrangian with zero multipliers is gauge covariant**: for a cyclic `τ`, at the gauge
transform `g · U` of the background it is the Lagrangian at `U` of the fluctuation rotated by
the inverse frames, `Y(l) ↦ g(x)⁻¹ Y(l) g(x)` (`twistField_gaugeTransform`,
`plaquetteAction_gaugeTransform_of_trace`). -/
theorem towerLagrangian_gaugeTransform (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (m : ℕ)
    (g : (ι → ZMod (towerSize L N K)) → unitary A) (Y : FineField ι A L N K) :
    towerLagrangian τ P
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U) m 0 Y =
      towerLagrangian τ P U m 0 (frameConjInv g Y) := by
  simp only [towerLagrangian, Pi.zero_apply, _root_.zero_apply, Finset.sum_const_zero, sub_zero,
    twistField_gaugeTransform, plaquetteAction_gaugeTransform_of_trace _ τ hτ]


/-- **The Lagrangian at the constant curvature backgrounds is invariant under the magnetic
translations**: for a cyclic `τ`, if `s θ` is link quantized along `t₀` on the finest torus, the
Lagrangian with zero multipliers over all plaquettes at `U_s` has the same value at `Y` and at
the fluctuation translated by `u` and rotated by the inverse frames of the gauge function
`g_u(x) = exp (-i s θ(ũ, x̃) t₀)` of `fieldShift_curvatureBackground`:
`Λ_s(Ad(g_u⁻¹) Y(· + u)) = Λ_s(Y)` (`towerLagrangian_fieldShift`,
`towerLagrangian_gaugeTransform`). -/
theorem towerLagrangian_curvatureBackground_frameConjInv_fieldShift (τ : A →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) {t₀ : selfAdjoint A} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ}
    {s : ℝ} (hq : IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀) (c : ι → ℝ) (m : ℕ)
    (u : ι → ZMod (towerSize L N K)) (Y : FineField ι A L N K) :
    towerLagrangian τ Finset.univ (curvatureBackground L N K t₀ θ c s) m 0
        (frameConjInv (fun x ↦ selfAdjoint.expUnitary
          ((s * -θ (ZMod.torusLift u) (ZMod.torusLift x)) • t₀)) (fieldShift u Y)) =
      towerLagrangian τ Finset.univ (curvatureBackground L N K t₀ θ c s) m 0 Y :=
  (towerLagrangian_gaugeTransform τ hτ Finset.univ _ m _ (fieldShift u Y)).symm.trans
    ((congrArg (fun W ↦ towerLagrangian τ Finset.univ W m 0 (fieldShift u Y))
      (fieldShift_curvatureBackground hq c u).symm).trans
        (towerLagrangian_fieldShift τ _ m u Y))


omit [Fintype ι] [LinearOrder ι] in
/-- **Translating and rotating by frames is a continuous linear equivalence** of the fields on
the links: there is a continuous linear equivalence with the values `Y ↦ Ad(g⁻¹) Y(· + t)`
(`exists_continuousLinearEquiv_fieldShift`, `frameConjInv_inv_frameConjInv`,
`frameConjInv_frameConjInv_inv`). -/
theorem exists_continuousLinearEquiv_frameConjInv_fieldShift {X : Type*} [AddCommGroup X]
    (g : X → unitary A) (t : X) :
    ∃ T : (LatticeLink X ι → selfAdjoint A) ≃L[ℝ] (LatticeLink X ι → selfAdjoint A),
      ∀ Y, T Y = frameConjInv g (fieldShift t Y) := by
  obtain ⟨S, hS, -⟩ := exists_continuousLinearEquiv_fieldShift (ι := ι) ℝ (selfAdjoint A) t
  refine ⟨S.trans (ContinuousLinearEquiv.equivOfInverse (frameConjInv g)
    (frameConjInv fun x ↦ (g x)⁻¹) (frameConjInv_inv_frameConjInv g)
    (frameConjInv_frameConjInv_inv g)), fun Y ↦ ?_⟩
  rw [ContinuousLinearEquiv.trans_apply, hS]
  rfl


/-- **The Hessian form at the constant curvature backgrounds is invariant under the magnetic
translations**: for a cyclic `τ`, if `s θ` is link quantized along `t₀` on the finest torus, the
second derivative at `0` of the Lagrangian with zero multipliers over all plaquettes at `U_s`
(the form whose matrix in `levelBasis b K` is `towerHessianMatrix b τ Finset.univ U_s m 0`) has
the same value at `(B₁, B₂)` and at the pair translated by `u` and rotated by the inverse frames
of `g_u(x) = exp (-i s θ(ũ, x̃) t₀)`. No regularity is asked
(`towerLagrangian_curvatureBackground_frameConjInv_fieldShift`,
`fderiv_fderiv_comp_equiv_of_eventuallyEq`). -/
theorem fderiv_fderiv_towerLagrangian_curvatureBackground_frameConjInv_fieldShift
    (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) {t₀ : selfAdjoint A}
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {s : ℝ}
    (hq : IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀) (c : ι → ℝ) (m : ℕ)
    (u : ι → ZMod (towerSize L N K)) (B₁ B₂ : FineField ι A L N K) :
    fderiv ℝ (fderiv ℝ
        (towerLagrangian τ Finset.univ (curvatureBackground L N K t₀ θ c s) m 0)) 0
        (frameConjInv (fun x ↦ selfAdjoint.expUnitary
          ((s * -θ (ZMod.torusLift u) (ZMod.torusLift x)) • t₀)) (fieldShift u B₁))
        (frameConjInv (fun x ↦ selfAdjoint.expUnitary
          ((s * -θ (ZMod.torusLift u) (ZMod.torusLift x)) • t₀)) (fieldShift u B₂)) =
      fderiv ℝ (fderiv ℝ
        (towerLagrangian τ Finset.univ (curvatureBackground L N K t₀ θ c s) m 0)) 0 B₁ B₂ := by
  obtain ⟨T, hT⟩ := exists_continuousLinearEquiv_frameConjInv_fieldShift (ι := ι)
    (fun x : ι → ZMod (towerSize L N K) ↦ selfAdjoint.expUnitary
      ((s * -θ (ZMod.torusLift u) (ZMod.torusLift x)) • t₀)) u
  have hev : towerLagrangian τ Finset.univ (curvatureBackground L N K t₀ θ c s) m 0 ∘ T
      =ᶠ[nhds 0] ContinuousLinearEquiv.refl ℝ ℝ ∘
        towerLagrangian τ Finset.univ (curvatureBackground L N K t₀ θ c s) m 0 :=
    Filter.Eventually.of_forall fun Y ↦ by
      rw [Function.comp_apply, hT]
      exact towerLagrangian_curvatureBackground_frameConjInv_fieldShift τ hτ hq c m u Y
  have key := fderiv_fderiv_comp_equiv_of_eventuallyEq (𝕜 := ℝ)
    (E₀ := FineField ι A L N K) (E₁ := FineField ι A L N K) (F₀ := ℝ) (F₁ := ℝ) T
    (ContinuousLinearEquiv.refl ℝ ℝ) hev B₁ B₂
  rw [map_zero, hT, hT] at key
  exact key

end Magnetic

/-! ### The step matrices and the composed constraint under the magnetic translations -/

section MagneticMatrix

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The step matrices at the constant curvature backgrounds under the magnetic translations**:
if `s θ` is link quantized along `t₀` on the finest torus, then for a step `j < K` and a
translation `v` of a level `i ≤ K - (j + 1)`, with `g` the gauge function
`x ↦ exp (-i s θ(ũ, x̃) t₀)` of the translation `u = L^{K-i} v` of the finest torus
(`fieldShift_curvatureBackground`) and `Φ_n(g)` the matrices of the frame rotations
`frameConjInv (levelGaugeN g n)` of the levels, the step matrix `q_j(U_s)` with the row
translated by `L^{K-(j+1)-i} v` and the column by `L^{K-j-i} v` satisfies
`Φ_{K-(j+1)}(g) (q_j(U_s) translated) = q_j(U_s) Φ_{K-j}(g)` (`gaussianStepMatrix_fieldShift`,
`toMatrix_frameConjInv_mul_gaussianStepMatrix_gaugeTransform`). No differentiability and no
smallness of the curvature is asked. -/
theorem toMatrix_frameConjInv_mul_gaussianStepMatrix_curvatureBackground
    (b : Module.Basis κ ℝ (selfAdjoint A)) {t₀ : selfAdjoint A} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ}
    {s : ℝ} (hq : IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀) (c : ι → ℝ) {i : ℕ}
    (v : ι → ZMod (towerSize L N i)) {j : ℕ} (hj : j < K) (hi : i ≤ K - (j + 1)) :
    ∀ g : (ι → ZMod (towerSize L N K)) → unitary A,
      g = (fun x ↦ selfAdjoint.expUnitary
        ((s * -θ (ZMod.torusLift (levelShift L N i K v)) (ZMod.torusLift x)) • t₀)) →
      LinearMap.toMatrix (levelBasis b (K - (j + 1))) (levelBasis b (K - (j + 1)))
          (frameConjInv (levelGaugeN A L N K g (K - (j + 1)))).toLinearMap *
        (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s) j).submatrix
          ((linkTranslate (levelShift L N i (K - (j + 1)) v)).prodCongr (Equiv.refl κ))
          ((linkTranslate (levelShift L N i (K - j) v)).prodCongr (Equiv.refl κ)) =
      gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s) j *
        LinearMap.toMatrix (levelBasis b (K - j)) (levelBasis b (K - j))
          (frameConjInv (levelGaugeN A L N K g (K - j))).toLinearMap := by
  intro g hg
  have h6a : gaussianStepMatrix b
      (fieldShift (levelShift L N i K v) (curvatureBackground L N K t₀ θ c s)) j =
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s) j).submatrix
        ((linkTranslate (levelShift L N i (K - (j + 1)) v)).prodCongr (Equiv.refl κ))
        ((linkTranslate (levelShift L N i (K - j) v)).prodCongr (Equiv.refl κ)) :=
    Matrix.ext fun x y ↦ gaussianStepMatrix_fieldShift b _ v hj hi x.1 x.2 y.1 y.2
  rw [← h6a, fieldShift_curvatureBackground hq c (levelShift L N i K v), ← hg]
  exact toMatrix_frameConjInv_mul_gaussianStepMatrix_gaugeTransform b g _ hj

/-- **The composed constraint at the constant curvature backgrounds under the magnetic
translations**: if `s θ` is link quantized along `t₀` on the finest torus, then for `k ≤ K` and
a translation `v` of a level `i ≤ K - k`, with `g` the gauge function
`x ↦ exp (-i s θ(ũ, x̃) t₀)` of the translation `u = L^{K-i} v` of the finest torus and `Φ_n(g)`
the matrices of the frame rotations of the levels, the composed constraint `Q_k(U_s)` with the
row translated by `L^{K-k-i} v` and the column by `L^{K-i} v` satisfies
`Φ_{K-k}(g) (Q_k(U_s) translated) = Q_k(U_s) Φ_K(g)`
(`towerConstraint_gaussianStepMatrix_fieldShift`,
`toMatrix_frameConjInv_mul_towerConstraint_gaugeTransform`). -/
theorem toMatrix_frameConjInv_mul_towerConstraint_curvatureBackground
    (b : Module.Basis κ ℝ (selfAdjoint A)) {t₀ : selfAdjoint A} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ}
    {s : ℝ} (hq : IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀) (c : ι → ℝ) {i : ℕ}
    (v : ι → ZMod (towerSize L N i)) {k : ℕ} (hk : k ≤ K) (hi : i ≤ K - k) :
    ∀ g : (ι → ZMod (towerSize L N K)) → unitary A,
      g = (fun x ↦ selfAdjoint.expUnitary
        ((s * -θ (ZMod.torusLift (levelShift L N i K v)) (ZMod.torusLift x)) • t₀)) →
      LinearMap.toMatrix (levelBasis b (K - k)) (levelBasis b (K - k))
          (frameConjInv (levelGaugeN A L N K g (K - k))).toLinearMap *
        (Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) k).submatrix
          ((linkTranslate (levelShift L N i (K - k) v)).prodCongr (Equiv.refl κ))
          ((linkTranslate (levelShift L N i (K - 0) v)).prodCongr (Equiv.refl κ)) =
      Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) k *
        LinearMap.toMatrix (levelBasis b (K - 0)) (levelBasis b (K - 0))
          (frameConjInv (levelGaugeN A L N K g (K - 0))).toLinearMap := by
  intro g hg
  have h6a : Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b
        (fieldShift (levelShift L N i K v) (curvatureBackground L N K t₀ θ c s))) k =
      (Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) k).submatrix
        ((linkTranslate (levelShift L N i (K - k) v)).prodCongr (Equiv.refl κ))
        ((linkTranslate (levelShift L N i (K - 0) v)).prodCongr (Equiv.refl κ)) :=
    Matrix.ext fun x y ↦
      towerConstraint_gaussianStepMatrix_fieldShift b _ v hk hi x.1 x.2 y.1 y.2
  rw [← h6a, fieldShift_curvatureBackground hq c (levelShift L N i K v), ← hg]
  exact toMatrix_frameConjInv_mul_towerConstraint_gaugeTransform b g _ hk

end MagneticMatrix

/-! ### The Hessian matrix at a gauge transform and under the magnetic translations -/

section GaugeHessian

open Matrix

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The Hessian matrix of the plaquette action is gauge covariant**: for a cyclic `τ`, every
set of plaquettes, every background `U` and every gauge function `u`, the Hessian matrix with
zero multipliers at `u · U` is `Φᵀ H(U) Φ`, `Φ` the matrix of the frame rotation
`frameConjInv u` in the basis `levelBasis b K`. No regularity is asked: the two Lagrangians
differ by the linear equivalence `Y ↦ Ad(u⁻¹) Y` (`towerLagrangian_gaugeTransform`,
`fderiv_fderiv_comp_equiv_of_eventuallyEq`, `LinearMap.toMatrix₂_compl₁₂`). -/
theorem towerHessianMatrix_gaugeTransform (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (m : ℕ)
    (u : (ι → ZMod (towerSize L N K)) → unitary A) :
    towerHessianMatrix b τ P
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) m 0 =
      (LinearMap.toMatrix (levelBasis b K) (levelBasis b K) (frameConjInv u).toLinearMap)ᵀ *
        towerHessianMatrix b τ P U m 0 *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b K) (frameConjInv u).toLinearMap := by
  obtain ⟨F, hF⟩ : ∃ F : FineField ι A L N K ≃L[ℝ] FineField ι A L N K,
      ∀ Z, F Z = frameConjInv u Z :=
    ⟨ContinuousLinearEquiv.equivOfInverse (frameConjInv u) (frameConjInv fun x ↦ (u x)⁻¹)
      (frameConjInv_inv_frameConjInv u) (frameConjInv_frameConjInv_inv u), fun _ ↦ rfl⟩
  have hev : towerLagrangian τ P U m 0 ∘ F =ᶠ[nhds 0] ContinuousLinearEquiv.refl ℝ ℝ ∘
      towerLagrangian τ P
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) m 0 :=
    Filter.Eventually.of_forall fun Y ↦ by
      rw [Function.comp_apply, hF]
      exact (towerLagrangian_gaugeTransform τ hτ P U m u Y).symm
  obtain ⟨β, hβ⟩ : ∃ β : FineField ι A L N K →ₗ[ℝ] FineField ι A L N K →ₗ[ℝ] ℝ,
      ∀ x y, β x y = fderiv ℝ (fderiv ℝ (towerLagrangian τ P U m 0)) 0 x y :=
    ⟨ContinuousLinearMap.coeLM ℝ ∘ₗ
      (fderiv ℝ (fderiv ℝ (towerLagrangian τ P U m 0)) 0).toLinearMap, fun _ _ ↦ rfl⟩
  have h₁ : towerHessianMatrix b τ P U m 0 =
      LinearMap.toMatrix₂ (levelBasis b K) (levelBasis b K) β := by
    ext i j
    rw [LinearMap.toMatrix₂_apply, hβ]
    rfl
  have h₂ : towerHessianMatrix b τ P
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) m 0 =
      LinearMap.toMatrix₂ (levelBasis b K) (levelBasis b K)
        (β.compl₁₂ (frameConjInv u).toLinearMap (frameConjInv u).toLinearMap) := by
    ext i j
    have h := fderiv_fderiv_comp_equiv_of_eventuallyEq (𝕜 := ℝ) (E₀ := FineField ι A L N K)
      (E₁ := FineField ι A L N K) (F₀ := ℝ) (F₁ := ℝ) F (ContinuousLinearEquiv.refl ℝ ℝ) hev
      (levelBasis b K i) (levelBasis b K j)
    rw [map_zero, hF, hF] at h
    rw [LinearMap.toMatrix₂_apply, LinearMap.compl₁₂_apply, hβ]
    exact h.symm
  rw [h₂, h₁]
  exact LinearMap.toMatrix₂_compl₁₂ (levelBasis b K) (levelBasis b K) (levelBasis b K)
    (levelBasis b K) β _ _

/-- **The Hessian matrix at the constant curvature backgrounds under the magnetic translations**:
for a cyclic `τ`, if `s θ` is link quantized along `t₀` on the finest torus, then for every
translation `u` of the finest torus, with `g` the gauge function `x ↦ exp (-i s θ(ũ, x̃) t₀)` of
`fieldShift_curvatureBackground` and `Φ(g)` the matrix of the frame rotation `frameConjInv g` in
the basis `levelBasis b K`, the Hessian matrix with zero multipliers over all plaquettes at `U_s`
with both indices translated by `u` is `Φ(g)ᵀ H(U_s) Φ(g)` (`towerHessianMatrix_fieldShift`,
`towerHessianMatrix_gaugeTransform`). No regularity and no smallness of the curvature is
asked. -/
theorem towerHessianMatrix_curvatureBackground_submatrix_linkTranslate
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {t₀ : selfAdjoint A} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {s : ℝ}
    (hq : IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀) (c : ι → ℝ) (m : ℕ)
    (u : ι → ZMod (towerSize L N K)) :
    ∀ g : (ι → ZMod (towerSize L N K)) → unitary A,
      g = (fun x ↦ selfAdjoint.expUnitary
        ((s * -θ (ZMod.torusLift u) (ZMod.torusLift x)) • t₀)) →
      (towerHessianMatrix b τ Finset.univ (curvatureBackground L N K t₀ θ c s) m 0).submatrix
          ((linkTranslate u).prodCongr (Equiv.refl κ))
          ((linkTranslate u).prodCongr (Equiv.refl κ)) =
        (LinearMap.toMatrix (levelBasis b K) (levelBasis b K) (frameConjInv g).toLinearMap)ᵀ *
          towerHessianMatrix b τ Finset.univ (curvatureBackground L N K t₀ θ c s) m 0 *
          LinearMap.toMatrix (levelBasis b K) (levelBasis b K) (frameConjInv g).toLinearMap := by
  intro g hg
  have h6a : towerHessianMatrix b τ Finset.univ
      (fieldShift u (curvatureBackground L N K t₀ θ c s)) m 0 =
      (towerHessianMatrix b τ Finset.univ (curvatureBackground L N K t₀ θ c s) m 0).submatrix
        ((linkTranslate u).prodCongr (Equiv.refl κ))
        ((linkTranslate u).prodCongr (Equiv.refl κ)) :=
    Matrix.ext fun x y ↦ towerHessianMatrix_fieldShift b τ _ m u x.1 y.1 x.2 y.2
  rw [← h6a, fieldShift_curvatureBackground hq c u, ← hg]
  exact towerHessianMatrix_gaugeTransform b τ hτ Finset.univ _ m g

/-! ### The saddle matrix at a gauge transform and under the magnetic translations -/

/-- **The saddle matrix of the tower is gauge covariant**: for a cyclic `τ`, a basis `b`
orthonormal for `τ`, every set of plaquettes, every background `U`, every gauge function `u` of
the finest torus and `k ≤ K`, the saddle matrix `[[A + σ_totᵀ σ_tot, Q_kᵀ], [-Q_k, 0]]` of the
Hessian of the plaquette action with zero multipliers, the composed axial slice and the composed
constraint at `u · U` is the saddle matrix at `U` in the coordinates rotated by the frames: with
`P₀ = Φ_K(u)` and `P₁ = Φ_{K-k}(u)` the matrices of the frame rotations of the finest level and
of the level `K - k`, both orthogonal, `Σ(u · U) = diag(P₀, P₁)ᵀ Σ(U) diag(P₀, P₁)`
(`towerHessianMatrix_gaugeTransform`, `transpose_towerSlice_mul_self_gaugeTransform`,
`toMatrix_frameConjInv_mul_towerConstraint_gaugeTransform`,
`Matrix.transpose_fromBlocks_mul_fromBlocks_transpose_neg_zero_mul`). No hypothesis on the
background is asked. -/
theorem fromBlocks_towerHessianMatrix_add_gaugeTransform {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι)) (o : List ι)
    (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {k : ℕ} (hk : k ≤ K) :
    ∀ U', U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U →
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b U) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
      (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ Q', Q' = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b U') k →
    ∀ S', S' = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b U') (levelAxialSlice ι κ L N K o k 0)
      (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ P₀, P₀ = LinearMap.toMatrix (levelBasis b (K - 0)) (levelBasis b (K - 0))
      (frameConjInv (levelGaugeN A L N K u (K - 0))).toLinearMap →
    ∀ P₁, P₁ = LinearMap.toMatrix (levelBasis b (K - k)) (levelBasis b (K - k))
      (frameConjInv (levelGaugeN A L N K u (K - k))).toLinearMap →
    P₀ᵀ * P₀ = 1 ∧ P₁ᵀ * P₁ = 1 ∧
      Matrix.fromBlocks (towerHessianMatrix b τ P U' k 0 + S'ᵀ * S') Q'ᵀ (-Q') 0 =
        (Matrix.fromBlocks P₀ 0 0 P₁)ᵀ *
          Matrix.fromBlocks (towerHessianMatrix b τ P U k 0 + Sᵀ * S) Qᵀ (-Q) 0 *
          Matrix.fromBlocks P₀ 0 0 P₁ := by
  intro U' hU' Q hQ S hS Q' hQ' S' hS' P₀ hP₀ P₁ hP₁
  subst hU'
  have h₀ : P₀ᵀ * P₀ = 1 := by
    rw [hP₀]
    exact transpose_toMatrix_frameConjInv_mul_self hτ hb (K - 0) _
  have h₁ : P₁ᵀ * P₁ = 1 := by
    rw [hP₁]
    exact transpose_toMatrix_frameConjInv_mul_self hτ hb (K - k) _
  have eu : levelGaugeN A L N K u (K - 0) = u := levelGaugeN_self u
  have hH : towerHessianMatrix b τ P
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) k 0 =
      P₀ᵀ * towerHessianMatrix b τ P U k 0 * P₀ := by
    rw [hP₀, eu]
    exact towerHessianMatrix_gaugeTransform b τ hτ P U k u
  have hSS : S'ᵀ * S' = P₀ᵀ * (Sᵀ * S) * P₀ := by
    rw [hP₀]
    exact transpose_towerSlice_mul_self_gaugeTransform hτ hb o u U hk S hS S' hS'
  have hQ₁ : P₁ * Q' = Q * P₀ := by
    rw [hP₁, hP₀, hQ', hQ]
    exact toMatrix_frameConjInv_mul_towerConstraint_gaugeTransform b u U hk
  have hQeq : Q' = P₁ᵀ * Q * P₀ := by
    rw [Matrix.mul_assoc, ← hQ₁, ← Matrix.mul_assoc, h₁, Matrix.one_mul]
  refine ⟨h₀, h₁, ?_⟩
  have hB := Matrix.transpose_fromBlocks_mul_fromBlocks_transpose_neg_zero_mul
    (towerHessianMatrix b τ P U k 0 + Sᵀ * S) Q P₀ P₁
  rw [Matrix.mul_add, Matrix.add_mul] at hB
  rw [hH, hSS, hQeq]
  exact hB.symm

/-- **The saddle matrix at the constant curvature backgrounds under the magnetic translations**:
for a cyclic `τ`, a basis `b` orthonormal for `τ`, if `s θ` is link quantized along `t₀` on the
finest torus, then for `k ≤ K` and a translation `v` of a level `i ≤ K - k`, with `g` the gauge
function `x ↦ exp (-i s θ(ũ, x̃) t₀)` of the translation `u = L^{K-i} v` of the finest torus and
`P₀ = Φ_K(g)`, `P₁ = Φ_{K-k}(g)` the matrices of the frame rotations of the finest level and of
the level `K - k`, both orthogonal, the saddle matrix `Σ = [[A + σ_totᵀ σ_tot, Q_kᵀ], [-Q_k, 0]]`
at `U_s` with the field indices translated by `L^{K-i} v` and the multiplier indices by
`L^{K-k-i} v` is `diag(P₀, P₁)ᵀ Σ diag(P₀, P₁)`: the saddle matrix at `U_s` is invariant under
the magnetic translations, which are orthogonal maps
(`fromBlocks_towerHessianMatrix_add_fieldShift`, `fieldShift_curvatureBackground`,
`fromBlocks_towerHessianMatrix_add_gaugeTransform`). No regularity and no smallness of the
curvature is asked. -/
theorem fromBlocks_towerHessianMatrix_add_curvatureBackground_submatrix {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (o : List ι)
    {t₀ : selfAdjoint A} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {s : ℝ}
    (hq : IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀) (c : ι → ℝ) {i k : ℕ}
    (hk : k ≤ K) (hi : i ≤ K - k) (v : ι → ZMod (towerSize L N i)) :
    ∀ g : (ι → ZMod (towerSize L N K)) → unitary A,
      g = (fun x ↦ selfAdjoint.expUnitary
        ((s * -θ (ZMod.torusLift (levelShift L N i K v)) (ZMod.torusLift x)) • t₀)) →
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ P₀, P₀ = LinearMap.toMatrix (levelBasis b (K - 0)) (levelBasis b (K - 0))
      (frameConjInv (levelGaugeN A L N K g (K - 0))).toLinearMap →
    ∀ P₁, P₁ = LinearMap.toMatrix (levelBasis b (K - k)) (levelBasis b (K - k))
      (frameConjInv (levelGaugeN A L N K g (K - k))).toLinearMap →
    P₀ᵀ * P₀ = 1 ∧ P₁ᵀ * P₁ = 1 ∧
      (Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
          (curvatureBackground L N K t₀ θ c s) k 0 + Sᵀ * S) Qᵀ (-Q) 0).submatrix
        (Equiv.sumCongr ((linkTranslate (levelShift L N i (K - 0) v)).prodCongr (Equiv.refl κ))
          ((linkTranslate (levelShift L N i (K - k) v)).prodCongr (Equiv.refl κ)))
        (Equiv.sumCongr ((linkTranslate (levelShift L N i (K - 0) v)).prodCongr (Equiv.refl κ))
          ((linkTranslate (levelShift L N i (K - k) v)).prodCongr (Equiv.refl κ))) =
        (Matrix.fromBlocks P₀ 0 0 P₁)ᵀ *
          Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
            (curvatureBackground L N K t₀ θ c s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 *
          Matrix.fromBlocks P₀ 0 0 P₁ := by
  intro g hg Q hQ S hS P₀ hP₀ P₁ hP₁
  have e := fieldShift_curvatureBackground hq c (levelShift L N i K v)
  rw [← hg] at e
  have h6a := fromBlocks_towerHessianMatrix_add_fieldShift b τ o
    (curvatureBackground L N K t₀ θ c s) hk hi v _ rfl Q hQ S hS _ rfl _ rfl
  have hm := fromBlocks_towerHessianMatrix_add_gaugeTransform hτ hb Finset.univ o g
    (curvatureBackground L N K t₀ θ c s) hk _ rfl Q hQ S hS _ rfl _ rfl P₀ hP₀ P₁ hP₁
  refine ⟨hm.1, hm.2.1, ?_⟩
  rw [e] at h6a
  exact h6a.symm.trans hm.2.2

end GaugeHessian

/-! ### Link quantization along a diagonal generator and the charges -/

section ChargeQuantization

open Matrix
open scoped Matrix.Norms.L2Operator

/-- **Link quantization along a diagonal generator is torus quantization of every charge**: if
`t₀` is the diagonal matrix of a real vector `d` and the form `θ` is link quantized along `t₀` on
`(ℤ/M)^ι`, then for every pair `(j, k)` the scalar phase of the form `(d_j - d_k) θ` is
quantized on `(ℤ/M)^ι` (`MagneticKernel.IsTorusQuantized`): the phases of the charge sectors
descend to the torus (`Matrix.expUnitary_smul_eq_one_iff_of_coe_eq_diagonal`,
`MagneticKernel.phase_eq_one_iff`). -/
theorem isTorusQuantized_smul_of_isLinkQuantizedAlong {ι n : Type*} [Fintype n] [DecidableEq n]
    {M : ℕ} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {t₀ : selfAdjoint (Matrix n n ℂ)} {d : n → ℝ}
    (ht : (t₀ : Matrix n n ℂ) = diagonal fun k ↦ (d k : ℂ))
    (hq : IsLinkQuantizedAlong M θ t₀) (j k : n) :
    MagneticKernel.IsTorusQuantized M ((d j - d k) • θ) := by
  have key : ∀ r : ℝ, selfAdjoint.expUnitary (r • t₀) = 1 →
      ∃ z : ℤ, (d j - d k) * r = 2 * Real.pi * z := by
    intro r hr
    have h := (Matrix.expUnitary_smul_eq_one_iff_of_coe_eq_diagonal ht r).1 hr
    obtain ⟨a, ha⟩ := h j
    obtain ⟨b, hb⟩ := h k
    refine ⟨a - b, ?_⟩
    push_cast
    linear_combination ha - hb
  intro v w
  constructor
  · rw [MagneticKernel.phase_eq_one_iff, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply,
      smul_eq_mul]
    exact key _ (hq w v).2
  · rw [MagneticKernel.phase_eq_one_iff, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply,
      smul_eq_mul]
    exact key _ (hq w v).1

end ChargeQuantization

/-! ### The chart of the blocks of side `L^k` over the torus of the level `K - k` -/

section ChartLevels

variable {ι : Type*} {L N : ℕ}

/-- **A translation of level `K - k`, magnified by `L^k`, is the translation of the finest
torus**: `L^k w̃` reduced modulo `L^K N` is `levelShift L N (K - k) K w`, for `k ≤ K`. -/
theorem toTorus_smul_torusLift_eq_levelShift {K k : ℕ} (hk : k ≤ K)
    (w : ι → ZMod (towerSize L N (K - k))) :
    MagneticKernel.toTorus (towerSize L N K) (((L ^ k : ℕ) : ℤ) • ZMod.torusLift w) =
      levelShift L N (K - k) K w := by
  funext μ
  simp only [MagneticKernel.toTorus, levelShift, Pi.smul_apply, smul_eq_mul,
    ZMod.torusLift_apply, Nat.sub_sub_self hk]
  push_cast
  ring

/-- **The chart of the blocks under the translations of the coarse torus**: for `k ≤ K` and a
ring isomorphism `e : ℤ/(L^k L^{K-k} N) ≅ ℤ/(L^K N)`, the site `e (L^k z + r)` of the chart of
the blocks (`ZMod.piBlockEquiv`) translated by `w` on the torus of the level `K - k` is the site
translated by `levelShift L N (K - k) K w` on the finest torus (`ZMod.piBlockEquiv_symm_add`). -/
theorem piBlockEquiv_symm_add_levelShift [NeZero L] [NeZero N] {K k : ℕ} (hk : k ≤ K)
    (e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)))
    (z w : ι → ZMod (towerSize L N (K - k))) (r : ι → ZMod (L ^ k)) :
    (fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm (z + w, r) a)) =
      (fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm (z, r) a)) +
        levelShift L N (K - k) (K - 0) w := by
  funext a
  simp only [ZMod.piBlockEquiv_symm_add, Pi.add_apply, map_add, map_natCast, levelShift,
    show K - 0 - (K - k) = k by omega]

/-- **The sites of the chart of the blocks on the representatives**: through a ring isomorphism
`e : ℤ/(L^k L^{K-k} N) ≅ ℤ/(L^K N)`, the site `e (L^k z + r)` of the chart of the blocks is
the class of `L^k z̃ + r̃` (`MagneticKernel.toTorus_smul_torusLift_add`, `map_intCast`). -/
theorem toTorus_smul_torusLift_add_eq_piBlockEquiv [NeZero L] [NeZero N] {K k : ℕ}
    (e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)))
    (z : ι → ZMod (towerSize L N (K - k))) (r : ι → ZMod (L ^ k)) :
    MagneticKernel.toTorus (towerSize L N (K - 0))
        (((L ^ k : ℕ) : ℤ) • ZMod.torusLift z + ZMod.torusLift r) =
      fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm (z, r) a) := by
  rw [← MagneticKernel.toTorus_smul_torusLift_add]
  funext a
  simp only [MagneticKernel.toTorus, map_intCast]

/-- **The embedded sites of the level `K - k` in the chart of the blocks**: for `k ≤ K`, the site
`z` of the level `K - k` embeds in the finest torus as the class of `L^k z̃ + c̃`, `c` the
embedded site of `0` (the iterated block centre) (`levelEmbedN_add_levelShift`,
`toTorus_smul_torusLift_eq_levelShift`). -/
theorem toTorus_smul_torusLift_add_levelEmbedN [NeZero L] [NeZero N] {K k : ℕ} (hk : k ≤ K)
    (z : ι → ZMod (towerSize L N (K - k))) :
    MagneticKernel.toTorus (towerSize L N K) (((L ^ k : ℕ) : ℤ) • ZMod.torusLift z +
      ZMod.torusLift (levelEmbedN L N K (K - k) 0)) = levelEmbedN L N K (K - k) z := by
  have hs : levelShift L N (K - k) (K - k) z = z := funext fun μ ↦ by simp [levelShift]
  have h := levelEmbedN_add_levelShift (L := L) (N := N) (le_refl (K - k)) (Nat.sub_le K k) 0 z
  rw [hs, zero_add] at h
  rw [h, MagneticKernel.toTorus_add, toTorus_smul_torusLift_eq_levelShift hk,
    MagneticKernel.toTorus_torusLift, add_comm]

end ChartLevels

/-! ### The charge sectors: the frame rotations and the saddle matrix in the entry coordinates -/

section Charges

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Fintype κ]
  [DecidableEq κ] {L N : ℕ} [NeZero L] [NeZero N]

/-- **The frame rotation of an abelian gauge function along a diagonal generator is diagonal in
the coordinates of the entries**: for a real basis `b` of the Hermitian matrices, `t₀` the
diagonal matrix of a real vector `d` and the gauge function `g(x) = exp (i φ(x) t₀)` of a level
`m`, the matrix `Φ` of `frameConjInv g` in the basis `levelBasis b m` satisfies
`∑_p Φ (l, p) (l', q) (b p)_jk = δ_{l l'} exp (-i φ(x) (d_j - d_k)) (b q)_jk`, `x` the initial
site of `l`: the entry `(j, k)` at a link carries the charge `d_j - d_k`
(`toMatrix_frameConjInv_eq_reindex_blockDiagonal`,
`Matrix.sum_toMatrix_unitaryConjLinear_expUnitary_smul_mul_apply`, `expUnitary_inv`). -/
theorem sum_toMatrix_frameConjInv_expUnitary_smul_mul_apply
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {t₀ : selfAdjoint (Matrix n n ℂ)}
    {d : n → ℝ} (ht : (t₀ : Matrix n n ℂ) = diagonal fun k ↦ (d k : ℂ)) (m : ℕ)
    (φ : (ι → ZMod (towerSize L N m)) → ℝ)
    (l l' : LatticeLink (ι → ZMod (towerSize L N m)) ι) (q : κ) (j k : n) :
    ∑ p, ((LinearMap.toMatrix (levelBasis b m) (levelBasis b m)
        (frameConjInv fun x ↦ selfAdjoint.expUnitary (φ x • t₀)).toLinearMap (l, p) (l', q) :
          ℝ) : ℂ) * (b p : Matrix n n ℂ) j k =
      if l = l' then
        Complex.exp (Complex.I * ((-φ l.site * (d j - d k) : ℝ) : ℂ)) * (b q : Matrix n n ℂ) j k
      else 0 := by
  have hΦ : ∀ p, LinearMap.toMatrix (levelBasis b m) (levelBasis b m)
      (frameConjInv fun x ↦ selfAdjoint.expUnitary (φ x • t₀)).toLinearMap (l, p) (l', q) =
      if l = l' then LinearMap.toMatrix b b (selfAdjoint.unitaryConjLinear
        (selfAdjoint.expUnitary (φ l.site • t₀))⁻¹) p q else 0 := fun p ↦ by
    rw [toMatrix_frameConjInv_eq_reindex_blockDiagonal]
    rfl
  by_cases h : l = l'
  · subst h
    have e : (selfAdjoint.expUnitary (φ l.site • t₀))⁻¹ =
        selfAdjoint.expUnitary ((-φ l.site) • t₀) := by rw [expUnitary_inv, neg_smul]
    rw [ite_eq_left rfl,
      ← sum_toMatrix_unitaryConjLinear_expUnitary_smul_mul_apply b ht (-φ l.site) q j k]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hΦ p, ite_eq_left rfl, e]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [hΦ p, ite_eq_right h, Complex.ofReal_zero, zero_mul]

/-- **The transposed frame rotation of an abelian gauge function along a diagonal generator, in
the coordinates of the entries, matrix form**: for a cyclic `τ`, a basis `b` of the Hermitian
matrices orthonormal for `τ`, `t₀` the diagonal matrix of a real vector `d` and the gauge
function `g(x) = exp (i φ(x) t₀)` of a level `m`, let `E` be the complex matrix of the entries of
the basis on the links, `E (l, (j, k)) (l', p) = δ_{l l'} (b p)_jk`, and `Φ` the matrix of
`frameConjInv g` in `levelBasis b m`. Then `E Φᵀ = diag (exp (i φ(x) (d_j - d_k))) E`, `x` the
initial site of the link: the transposed rotation is diagonal in the coordinates of the entries,
with the charges `d_j - d_k` (`transpose_toMatrix_frameConjInv`, `expUnitary_inv`,
`sum_toMatrix_frameConjInv_expUnitary_smul_mul_apply`). -/
theorem of_mul_map_transpose_toMatrix_frameConjInv_expUnitary_smul
    {τ : Matrix n n ℂ →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))}
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0)
    {t₀ : selfAdjoint (Matrix n n ℂ)} {d : n → ℝ}
    (ht : (t₀ : Matrix n n ℂ) = diagonal fun k ↦ (d k : ℂ)) (m : ℕ)
    (φ : (ι → ZMod (towerSize L N m)) → ℝ) :
    (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N m)) ι × (n × n))
        (y : levelCoordIndex ι κ L N m) ↦
        if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) *
      (LinearMap.toMatrix (levelBasis b m) (levelBasis b m)
        (frameConjInv fun x ↦ selfAdjoint.expUnitary (φ x • t₀)).toLinearMap)ᵀ.map
          (algebraMap ℝ ℂ) =
      Matrix.diagonal (fun x : LatticeLink (ι → ZMod (towerSize L N m)) ι × (n × n) ↦
        Complex.exp (Complex.I * ((φ x.1.site * (d x.2.1 - d x.2.2) : ℝ) : ℂ))) *
      Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N m)) ι × (n × n))
        (y : levelCoordIndex ι κ L N m) ↦
        if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0 := by
  have hg : (fun x ↦ (selfAdjoint.expUnitary (φ x • t₀))⁻¹) =
      fun x ↦ selfAdjoint.expUnitary (-φ x • t₀) :=
    funext fun x ↦ by rw [expUnitary_inv, neg_smul]
  rw [transpose_toMatrix_frameConjInv hτ hb, hg]
  ext ⟨l, j, k⟩ ⟨l', q⟩
  have h := sum_toMatrix_frameConjInv_expUnitary_smul_mul_apply b ht m (fun z ↦ -φ z) l l' q j k
  simp only [neg_neg] at h
  rw [Matrix.diagonal_mul, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single l]
  · simp only [Matrix.of_apply, Matrix.map_apply, Complex.coe_algebraMap, ↓reduceIte]
    rw [mul_ite, mul_zero, ← h]
    exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  · intro l₁ _ hl
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    simp only [Matrix.of_apply, show ¬l = l₁ from fun h' ↦ hl h'.symm, ↓reduceIte, zero_mul]
  · exact fun h' ↦ absurd (Finset.mem_univ l) h'

/-- **The saddle matrix at the constant curvature backgrounds in the coordinates of the entries:
the charge sectors**. Let `A = Matrix n n ℂ`, `t₀` the diagonal matrix of a real vector `d`, `τ`
cyclic, `b` orthonormal for `τ`, `s θ` link quantized along `t₀` on the finest torus, `k ≤ K`
and `v` a translation of a level `i ≤ K - k`, `u = L^{K-i} v`. Let `E = diag (E₀, E₁)` be the
complex matrix of the entries of the basis on the links of the finest level and of the level
`K - k`, `E (l, (j, k)) (l', p) = δ_{l l'} (b p)_jk`, and `Σ` the saddle matrix
`[[A + σ_totᵀ σ_tot, Q_kᵀ], [-Q_k, 0]]` at `U_s`. Then the saddle matrix with its indices
translated satisfies `E Σ^u Eᴴ = W (E Σ Eᴴ) Wᴴ`, `W = diag (diag w₀, diag w₁)` the diagonal
matrix of the phases `w (l, (j, k)) = exp (-i s θ(ũ, x̃) (d_j - d_k))`, `x` the initial site of
`l` embedded in the
finest torus: in the coordinates of the entries the magnetic translations act by the phases of
the charges `d_j - d_k`, so the block of `E Σ Eᴴ` between two charge sectors `q`, `q'` is
multiplied by the phase of `q` at the row and of `-q'` at the column
(`fromBlocks_towerHessianMatrix_add_curvatureBackground_submatrix`,
`of_mul_map_transpose_toMatrix_frameConjInv_expUnitary_smul`,
`Matrix.mul_map_mul_conjTranspose_of_eq_transpose_mul_mul`). -/
theorem fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_submatrix
    {K : ℕ} {τ : Matrix n n ℂ →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))}
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0) (o : List ι)
    {t₀ : selfAdjoint (Matrix n n ℂ)} {d : n → ℝ}
    (ht : (t₀ : Matrix n n ℂ) = diagonal fun k ↦ (d k : ℂ))
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {s : ℝ}
    (hq : IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀) (c : ι → ℝ) {i k : ℕ}
    (hk : k ≤ K) (hi : i ≤ K - k) (v : ι → ZMod (towerSize L N i)) :
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
      (curvatureBackground L N K t₀ θ c s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ w₀, w₀ = (fun x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ↦
      Complex.exp (Complex.I * ((s * -θ (ZMod.torusLift (levelShift L N i K v))
        (ZMod.torusLift (levelEmbedN L N K (K - 0) x.1.site)) *
          (d x.2.1 - d x.2.2) : ℝ) : ℂ))) →
    ∀ w₁, w₁ = (fun x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n) ↦
      Complex.exp (Complex.I * ((s * -θ (ZMod.torusLift (levelShift L N i K v))
        (ZMod.torusLift (levelEmbedN L N K (K - k) x.1.site)) *
          (d x.2.1 - d x.2.2) : ℝ) : ℂ))) →
    Matrix.fromBlocks E₀ 0 0 E₁ * (R.submatrix
        (Equiv.sumCongr ((linkTranslate (levelShift L N i (K - 0) v)).prodCongr (Equiv.refl κ))
          ((linkTranslate (levelShift L N i (K - k) v)).prodCongr (Equiv.refl κ)))
        (Equiv.sumCongr ((linkTranslate (levelShift L N i (K - 0) v)).prodCongr (Equiv.refl κ))
          ((linkTranslate (levelShift L N i (K - k) v)).prodCongr (Equiv.refl κ)))).map
        (algebraMap ℝ ℂ) * (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ =
      Matrix.fromBlocks (Matrix.diagonal w₀) 0 0 (Matrix.diagonal w₁) *
        (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) *
        (Matrix.fromBlocks (Matrix.diagonal w₀) 0 0 (Matrix.diagonal w₁))ᴴ := by
  intro Q hQ S hS R hR E₀ hE₀ E₁ hE₁ w₀ hw₀ w₁ hw₁
  have hG : ∀ m, m ≤ K → levelGaugeN (Matrix n n ℂ) L N K (fun x ↦ selfAdjoint.expUnitary
      ((s * -θ (ZMod.torusLift (levelShift L N i K v)) (ZMod.torusLift x)) • t₀)) m =
      fun x ↦ selfAdjoint.expUnitary ((s * -θ (ZMod.torusLift (levelShift L N i K v))
        (ZMod.torusLift (levelEmbedN L N K m x))) • t₀) :=
    fun m hm ↦ funext fun x ↦ levelGaugeN_eq _ hm x
  have hS' := (fromBlocks_towerHessianMatrix_add_curvatureBackground_submatrix hτ hb o hq c hk
    hi v _ rfl Q hQ S hS _ rfl _ rfl).2.2
  rw [hG (K - 0) (Nat.sub_le K 0), hG (K - k) (Nat.sub_le K k)] at hS'
  have h₀ := of_mul_map_transpose_toMatrix_frameConjInv_expUnitary_smul hτ hb ht (K - 0)
    (fun x ↦ s * -θ (ZMod.torusLift (levelShift L N i K v))
      (ZMod.torusLift (levelEmbedN L N K (K - 0) x)))
  have h₁ := of_mul_map_transpose_toMatrix_frameConjInv_expUnitary_smul hτ hb ht (K - k)
    (fun x ↦ s * -θ (ZMod.torusLift (levelShift L N i K v))
      (ZMod.torusLift (levelEmbedN L N K (K - k) x)))
  beta_reduce at h₀ h₁
  subst hR hE₀ hE₁ hw₀ hw₁
  refine Matrix.mul_map_mul_conjTranspose_of_eq_transpose_mul_mul hS' ?_
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.map_zero _ (map_zero (algebraMap ℝ ℂ)),
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h₀, h₁]

/-- **The Hessian matrix at the constant curvature backgrounds in the coordinates of the entries:
the charge sectors**. Let `A = Matrix n n ℂ`, `t₀` the diagonal matrix of a real vector `d`, `τ`
cyclic, `b` orthonormal for `τ` and `s θ` link quantized along `t₀` on the finest torus. For
EVERY translation `u` of the finest torus, with `E` the complex matrix of the entries of the
basis on the links, `E (l, (j, k)) (l', p) = δ_{l l'} (b p)_jk`, and `H` the Hessian matrix with
zero multipliers over all plaquettes at `U_s`, the Hessian matrix with both indices translated
by `u` satisfies `E H^u Eᴴ = W (E H Eᴴ) Wᴴ`, `W` the diagonal matrix of the phases
`w (l, (j, k)) = exp (-i s θ(ũ, x̃) (d_j - d_k))`, `x` the initial site of `l`
(`towerHessianMatrix_curvatureBackground_submatrix_linkTranslate`,
`of_mul_map_transpose_toMatrix_frameConjInv_expUnitary_smul`,
`Matrix.mul_map_mul_conjTranspose_of_eq_transpose_mul_mul`). -/
theorem of_mul_map_towerHessianMatrix_curvatureBackground_submatrix
    {K : ℕ} {τ : Matrix n n ℂ →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))}
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0)
    {t₀ : selfAdjoint (Matrix n n ℂ)} {d : n → ℝ}
    (ht : (t₀ : Matrix n n ℂ) = diagonal fun k ↦ (d k : ℂ))
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {s : ℝ}
    (hq : IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀) (c : ι → ℝ) (m : ℕ)
    (u : ι → ZMod (towerSize L N K)) :
    ∀ H, H = towerHessianMatrix b τ Finset.univ (curvatureBackground L N K t₀ θ c s) m 0 →
    ∀ E, E = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N K)) ι × (n × n))
      (y : levelCoordIndex ι κ L N K) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ w, w = (fun x : LatticeLink (ι → ZMod (towerSize L N K)) ι × (n × n) ↦
      Complex.exp (Complex.I * ((s * -θ (ZMod.torusLift u) (ZMod.torusLift x.1.site) *
        (d x.2.1 - d x.2.2) : ℝ) : ℂ))) →
    E * (H.submatrix ((linkTranslate u).prodCongr (Equiv.refl κ))
        ((linkTranslate u).prodCongr (Equiv.refl κ))).map (algebraMap ℝ ℂ) * Eᴴ =
      Matrix.diagonal w * (E * H.map (algebraMap ℝ ℂ) * Eᴴ) * (Matrix.diagonal w)ᴴ := by
  intro H hH E hE w hw
  have hS := towerHessianMatrix_curvatureBackground_submatrix_linkTranslate b τ hτ hq c m u _ rfl
  have h₀ := of_mul_map_transpose_toMatrix_frameConjInv_expUnitary_smul hτ hb ht K
    (fun x : ι → ZMod (towerSize L N K) ↦ s * -θ (ZMod.torusLift u) (ZMod.torusLift x))
  beta_reduce at h₀
  subst hH hE hw
  exact Matrix.mul_map_mul_conjTranspose_of_eq_transpose_mul_mul hS h₀

omit [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] [NeZero L] [NeZero N] in
/-- **The matrix of the entries of the basis on the links commutes with the translations of the
links**: reindexed by the translation `u` of the links on both sides (and the identity on the
pairs and on the basis index), the matrix `E (l, (j, k)) (l', p) = δ_{l l'} (b p)_jk` of a level
is itself. -/
theorem of_entries_submatrix_linkTranslate (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ)))
    (m : ℕ) (u : ι → ZMod (towerSize L N m)) :
    (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N m)) ι × (n × n))
        (y : levelCoordIndex ι κ L N m) ↦
        if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0).submatrix
        ((linkTranslate u).prodCongr (Equiv.refl (n × n)))
        ((linkTranslate u).prodCongr (Equiv.refl κ)) =
      Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N m)) ι × (n × n))
        (y : levelCoordIndex ι κ L N m) ↦
        if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0 := by
  ext ⟨l, j, k⟩ ⟨l', q⟩
  change (if linkTranslate u l = linkTranslate u l' then (b q : Matrix n n ℂ) j k else 0) =
    if l = l' then (b q : Matrix n n ℂ) j k else 0
  exact if_congr (linkTranslate u).apply_eq_iff_eq rfl rfl

/-- **The Hessian matrix at the constant curvature backgrounds in the coordinates of the entries
is twisted covariant under every translation**: under the hypotheses of
`of_mul_map_towerHessianMatrix_curvatureBackground_submatrix`, the complex matrix `Ξ = E H Eᴴ`
of the Hessian in the coordinates of the entries, with both indices translated by `u`, is
`W Ξ Wᴴ`: `Ξ (l + u, (j, k)) (l' + u, (j', k')) = w (l, (j, k)) Ξ (l, (j, k)) (l', (j', k'))
star (w (l', (j', k')))` with the phases `w (l, (j, k)) = exp (-i s θ(ũ, x̃) (d_j - d_k))`
(`of_entries_submatrix_linkTranslate`, `Matrix.submatrix_mul_equiv`). -/
theorem submatrix_of_mul_map_towerHessianMatrix_curvatureBackground
    {K : ℕ} {τ : Matrix n n ℂ →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))}
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0)
    {t₀ : selfAdjoint (Matrix n n ℂ)} {d : n → ℝ}
    (ht : (t₀ : Matrix n n ℂ) = diagonal fun k ↦ (d k : ℂ))
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {s : ℝ}
    (hq : IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀) (c : ι → ℝ) (m : ℕ)
    (u : ι → ZMod (towerSize L N K)) :
    ∀ H, H = towerHessianMatrix b τ Finset.univ (curvatureBackground L N K t₀ θ c s) m 0 →
    ∀ E, E = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N K)) ι × (n × n))
      (y : levelCoordIndex ι κ L N K) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ w, w = (fun x : LatticeLink (ι → ZMod (towerSize L N K)) ι × (n × n) ↦
      Complex.exp (Complex.I * ((s * -θ (ZMod.torusLift u) (ZMod.torusLift x.1.site) *
        (d x.2.1 - d x.2.2) : ℝ) : ℂ))) →
    (E * H.map (algebraMap ℝ ℂ) * Eᴴ).submatrix
        ((linkTranslate u).prodCongr (Equiv.refl (n × n)))
        ((linkTranslate u).prodCongr (Equiv.refl (n × n))) =
      Matrix.diagonal w * (E * H.map (algebraMap ℝ ℂ) * Eᴴ) * (Matrix.diagonal w)ᴴ := by
  intro H hH E hE w hw
  have h5 := of_mul_map_towerHessianMatrix_curvatureBackground_submatrix hτ hb ht hq c m u H hH
    E hE w hw
  have hN := of_entries_submatrix_linkTranslate b K u
  rw [← hE] at hN
  rw [← h5, ← Matrix.submatrix_mul_equiv (E * H.map (algebraMap ℝ ℂ)) Eᴴ _
      ((linkTranslate u).prodCongr (Equiv.refl κ)) _,
    ← Matrix.submatrix_mul_equiv E (H.map (algebraMap ℝ ℂ)) _
      ((linkTranslate u).prodCongr (Equiv.refl κ)) _,
    ← Matrix.conjTranspose_submatrix, Matrix.submatrix_map, hN]

/-- **The Hessian matrix at the constant curvature backgrounds is magnetically covariant in each
charge sector**. Let `A = Matrix n n ℂ`, `t₀` the diagonal matrix of a real vector `d`, `τ`
cyclic, `b` orthonormal for `τ`, `s θ` link quantized along `t₀` on the finest torus, and
`Ξ = E H Eᴴ` the Hessian matrix with zero multipliers over all plaquettes at `U_s` in the
coordinates of the entries. For a pair `p₀` with the charge `q = d p₀.1 - d p₀.2`, the block of
`Ξ` on the pairs of charge `q`, read as a matrix on the sites of the finest torus with the fibre
of the directions and of those pairs, is magnetically covariant
(`MagneticKernel.IsMagneticCovariant`) for the form `-(q s θ).flip`, `(v, w) ↦ -q s θ(w, v)`
(`submatrix_of_mul_map_towerHessianMatrix_curvatureBackground`,
`isTorusQuantized_smul_of_isLinkQuantizedAlong`,
`MagneticKernel.IsTorusQuantized.isMagneticCovariant_neg_flip_iff`). -/
theorem isMagneticCovariant_of_mul_map_towerHessianMatrix_curvatureBackground
    {K : ℕ} {τ : Matrix n n ℂ →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))}
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0)
    {t₀ : selfAdjoint (Matrix n n ℂ)} {d : n → ℝ}
    (ht : (t₀ : Matrix n n ℂ) = diagonal fun k ↦ (d k : ℂ))
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {s : ℝ}
    (hq : IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀) (c : ι → ℝ) (m : ℕ)
    (p₀ : n × n) :
    ∀ H, H = towerHessianMatrix b τ Finset.univ (curvatureBackground L N K t₀ θ c s) m 0 →
    ∀ E, E = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N K)) ι × (n × n))
      (y : levelCoordIndex ι κ L N K) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    MagneticKernel.IsMagneticCovariant (towerSize L N K)
      (-((d p₀.1 - d p₀.2) • (s • θ)).flip)
      (Matrix.of fun (x y : (ι → ZMod (towerSize L N K)) ×
          (ι × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ↦
        (E * H.map (algebraMap ℝ ℂ) * Eᴴ) (⟨x.1, x.2.1⟩, x.2.2.1) (⟨y.1, y.2.1⟩, y.2.2.1)) := by
  intro H hH E hE
  have hQ := isTorusQuantized_smul_of_isLinkQuantizedAlong ht hq p₀.1 p₀.2
  rw [hQ.isMagneticCovariant_neg_flip_iff]
  rintro x y u ⟨μ, p, hp⟩ ⟨ν, q, hq'⟩
  have h6 := congrFun (congrFun (submatrix_of_mul_map_towerHessianMatrix_curvatureBackground hτ
    hb ht hq c m u H hH E hE _ rfl) (⟨x, μ⟩, p)) (⟨y, ν⟩, q)
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul] at h6
  have h6' : (E * H.map (algebraMap ℝ ℂ) * Eᴴ) (⟨x + u, μ⟩, p) (⟨y + u, ν⟩, q) =
      Complex.exp (Complex.I * ((s * -θ (ZMod.torusLift u) (ZMod.torusLift x) *
        (d p.1 - d p.2) : ℝ) : ℂ)) *
        (E * H.map (algebraMap ℝ ℂ) * Eᴴ) (⟨x, μ⟩, p) (⟨y, ν⟩, q) *
        star (Complex.exp (Complex.I * ((s * -θ (ZMod.torusLift u) (ZMod.torusLift y) *
          (d q.1 - d q.2) : ℝ) : ℂ))) := h6
  have e1 : ∀ z : ι → ZMod (towerSize L N K), MagneticKernel.torusPhase (towerSize L N K)
      ((d p₀.1 - d p₀.2) • (s • θ)) u z = Complex.exp ((((d p₀.1 - d p₀.2) *
        (s * θ (ZMod.torusLift u) (ZMod.torusLift z)) : ℝ) : ℂ) * Complex.I) := fun z ↦ by
    rw [MagneticKernel.torusPhase, MagneticKernel.phase, AddMonoidHom.smul_apply,
      AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, smul_eq_mul,
      smul_eq_mul]
  have hstar : ∀ a : ℝ, star (Complex.exp (Complex.I * (a : ℂ))) =
      Complex.exp (-Complex.I * (a : ℂ)) := fun a ↦ by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  change MagneticKernel.torusPhase (towerSize L N K) ((d p₀.1 - d p₀.2) • (s • θ)) u x *
      (E * H.map (algebraMap ℝ ℂ) * Eᴴ) (⟨x + u, μ⟩, p) (⟨y + u, ν⟩, q) =
    MagneticKernel.torusPhase (towerSize L N K) ((d p₀.1 - d p₀.2) • (s • θ)) u y *
      (E * H.map (algebraMap ℝ ℂ) * Eᴴ) (⟨x, μ⟩, p) (⟨y, ν⟩, q)
  rw [h6', e1 x, e1 y, hp, hq', hstar]
  generalize (E * H.map (algebraMap ℝ ℂ) * Eᴴ) (⟨x, μ⟩, p) (⟨y, ν⟩, q) = z
  have hx : Complex.exp ((((d p₀.1 - d p₀.2) *
      (s * θ (ZMod.torusLift u) (ZMod.torusLift x)) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (Complex.I * ((s * -θ (ZMod.torusLift u) (ZMod.torusLift x) *
        (d p₀.1 - d p₀.2) : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  have hy : Complex.exp (-Complex.I * ((s * -θ (ZMod.torusLift u) (ZMod.torusLift y) *
      (d p₀.1 - d p₀.2) : ℝ) : ℂ)) = Complex.exp ((((d p₀.1 - d p₀.2) *
        (s * θ (ZMod.torusLift u) (ZMod.torusLift y)) : ℝ) : ℂ) * Complex.I) := by
    congr 1
    push_cast
    ring
  rw [hy, ← mul_assoc, ← mul_assoc, hx, one_mul, mul_comm]

/-- **The saddle matrix at the constant curvature backgrounds in the coordinates of the entries
is twisted covariant under the magnetic translations**: under the hypotheses of
`fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_submatrix`, the complex matrix
`Ξ = E Σ Eᴴ` of the saddle matrix in the coordinates of the entries, with its field indices
translated by `L^{K-i} v` and its multiplier indices by `L^{K-k-i} v`, is `W Ξ Wᴴ`, `W` the
diagonal matrix of the phases `exp (-i s θ(ũ, x̃) (d_j - d_k))`: the entry coordinates commute
with the translations of the links (`of_entries_submatrix_linkTranslate`,
`Matrix.submatrix_mul_equiv`). -/
theorem submatrix_fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground
    {K : ℕ} {τ : Matrix n n ℂ →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))}
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0) (o : List ι)
    {t₀ : selfAdjoint (Matrix n n ℂ)} {d : n → ℝ}
    (ht : (t₀ : Matrix n n ℂ) = diagonal fun k ↦ (d k : ℂ))
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {s : ℝ}
    (hq : IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀) (c : ι → ℝ) {i k : ℕ}
    (hk : k ≤ K) (hi : i ≤ K - k) (v : ι → ZMod (towerSize L N i)) :
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
      (curvatureBackground L N K t₀ θ c s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ w₀, w₀ = (fun x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ↦
      Complex.exp (Complex.I * ((s * -θ (ZMod.torusLift (levelShift L N i K v))
        (ZMod.torusLift (levelEmbedN L N K (K - 0) x.1.site)) *
          (d x.2.1 - d x.2.2) : ℝ) : ℂ))) →
    ∀ w₁, w₁ = (fun x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n) ↦
      Complex.exp (Complex.I * ((s * -θ (ZMod.torusLift (levelShift L N i K v))
        (ZMod.torusLift (levelEmbedN L N K (K - k) x.1.site)) *
          (d x.2.1 - d x.2.2) : ℝ) : ℂ))) →
    (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).submatrix
        (Equiv.sumCongr
          ((linkTranslate (levelShift L N i (K - 0) v)).prodCongr (Equiv.refl (n × n)))
          ((linkTranslate (levelShift L N i (K - k) v)).prodCongr (Equiv.refl (n × n))))
        (Equiv.sumCongr
          ((linkTranslate (levelShift L N i (K - 0) v)).prodCongr (Equiv.refl (n × n)))
          ((linkTranslate (levelShift L N i (K - k) v)).prodCongr (Equiv.refl (n × n)))) =
      Matrix.fromBlocks (Matrix.diagonal w₀) 0 0 (Matrix.diagonal w₁) *
        (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) *
        (Matrix.fromBlocks (Matrix.diagonal w₀) 0 0 (Matrix.diagonal w₁))ᴴ := by
  intro Q hQ S hS R hR E₀ hE₀ E₁ hE₁ w₀ hw₀ w₁ hw₁
  have h5 := fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_submatrix hτ hb o ht
    hq c hk hi v Q hQ S hS R hR E₀ hE₀ E₁ hE₁ w₀ hw₀ w₁ hw₁
  have hN₀ := of_entries_submatrix_linkTranslate b (K - 0) (levelShift L N i (K - 0) v)
  have hN₁ := of_entries_submatrix_linkTranslate b (K - k) (levelShift L N i (K - k) v)
  rw [← hE₀] at hN₀
  rw [← hE₁] at hN₁
  have hN : (Matrix.fromBlocks E₀ 0 0 E₁).submatrix
      (Equiv.sumCongr
        ((linkTranslate (levelShift L N i (K - 0) v)).prodCongr (Equiv.refl (n × n)))
        ((linkTranslate (levelShift L N i (K - k) v)).prodCongr (Equiv.refl (n × n))))
      (Equiv.sumCongr ((linkTranslate (levelShift L N i (K - 0) v)).prodCongr (Equiv.refl κ))
        ((linkTranslate (levelShift L N i (K - k) v)).prodCongr (Equiv.refl κ))) =
      Matrix.fromBlocks E₀ 0 0 E₁ := by
    conv_rhs => rw [← hN₀, ← hN₁]
    ext (a | a) (b | b) <;> rfl
  rw [← h5, ← Matrix.submatrix_mul_equiv (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ))
      (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ _
      (Equiv.sumCongr ((linkTranslate (levelShift L N i (K - 0) v)).prodCongr (Equiv.refl κ))
        ((linkTranslate (levelShift L N i (K - k) v)).prodCongr (Equiv.refl κ))) _,
    ← Matrix.submatrix_mul_equiv (Matrix.fromBlocks E₀ 0 0 E₁) (R.map (algebraMap ℝ ℂ)) _
      (Equiv.sumCongr ((linkTranslate (levelShift L N i (K - 0) v)).prodCongr (Equiv.refl κ))
        ((linkTranslate (levelShift L N i (K - k) v)).prodCongr (Equiv.refl κ))) _,
    ← Matrix.conjTranspose_submatrix, Matrix.submatrix_map, hN]

/-- **The saddle matrix at the constant curvature backgrounds in the coordinates of the entries
under the constant gauge transformations**: under the hypotheses of
`fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_submatrix` without the link
quantization, for every real `r` the constant gauge transformation `exp (i r t₀)` fixes `U_s`, so
`Ξ = E Σ Eᴴ` satisfies `Ξ = W_r Ξ W_rᴴ` with the constant phases `exp (i r (d_j - d_k))` at
`(l, (j, k))` (`gaugeTransform_const_of_commute`,
`fromBlocks_towerHessianMatrix_add_gaugeTransform`, `levelGaugeN_const`,
`of_mul_map_transpose_toMatrix_frameConjInv_expUnitary_smul`). -/
theorem fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_const
    {K : ℕ} {τ : Matrix n n ℂ →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))}
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0) (o : List ι)
    {t₀ : selfAdjoint (Matrix n n ℂ)} {d : n → ℝ}
    (ht : (t₀ : Matrix n n ℂ) = diagonal fun k ↦ (d k : ℂ))
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s : ℝ) {k : ℕ} (hk : k ≤ K) (r : ℝ) :
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
      (curvatureBackground L N K t₀ θ c s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ w₀, w₀ = (fun x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ↦
      Complex.exp (Complex.I * ((r * (d x.2.1 - d x.2.2) : ℝ) : ℂ))) →
    ∀ w₁, w₁ = (fun x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n) ↦
      Complex.exp (Complex.I * ((r * (d x.2.1 - d x.2.2) : ℝ) : ℂ))) →
    Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) * (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ =
      Matrix.fromBlocks (Matrix.diagonal w₀) 0 0 (Matrix.diagonal w₁) *
        (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) *
        (Matrix.fromBlocks (Matrix.diagonal w₀) 0 0 (Matrix.diagonal w₁))ᴴ := by
  intro Q hQ S hS R hR E₀ hE₀ E₁ hE₁ w₀ hw₀ w₁ hw₁
  have hU : curvatureBackground L N K t₀ θ c s = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (fun _ ↦ selfAdjoint.expUnitary (r • t₀))
      (curvatureBackground L N K t₀ θ c s) := by
    refine (gaugeTransform_const_of_commute fun l ↦ ?_).symm
    change Commute (selfAdjoint.expUnitary (r • t₀)) (selfAdjoint.expUnitary
      (torusCurvatureField (towerSize L N K) (s • θ) (s • c) 0 l • t₀))
    exact Commute.expUnitary (by
      simp only [selfAdjoint.val_smul]
      exact ((Commute.refl _).smul_left _).smul_right _)
  have hm := (fromBlocks_towerHessianMatrix_add_gaugeTransform hτ hb Finset.univ o
    (fun _ : ι → ZMod (towerSize L N K) ↦ selfAdjoint.expUnitary (r • t₀))
    (curvatureBackground L N K t₀ θ c s) hk _ hU
    Q hQ S hS Q hQ S hS _ rfl _ rfl).2.2
  rw [levelGaugeN_const _ (Nat.sub_le K 0), levelGaugeN_const _ (Nat.sub_le K k)] at hm
  have h₀ := of_mul_map_transpose_toMatrix_frameConjInv_expUnitary_smul hτ hb ht (K - 0)
    (fun _ : ι → ZMod (towerSize L N (K - 0)) ↦ r)
  have h₁ := of_mul_map_transpose_toMatrix_frameConjInv_expUnitary_smul hτ hb ht (K - k)
    (fun _ : ι → ZMod (towerSize L N (K - k)) ↦ r)
  beta_reduce at h₀ h₁
  rw [← hR] at hm
  subst hR hE₀ hE₁ hw₀ hw₁
  refine Matrix.mul_map_mul_conjTranspose_of_eq_transpose_mul_mul hm ?_
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.map_zero _ (map_zero (algebraMap ℝ ℂ)),
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h₀, h₁]

/-- **The blocks of the saddle matrix between different charges vanish**: under the hypotheses
of `fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_const`, the entry of
`Ξ = E Σ Eᴴ` at two indices whose charges `d_j - d_k` differ is `0`: at
`r = π / (q - q')` the phase `exp (i r (q - q'))` of the constant gauge transformation is `-1`. -/
theorem fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_eq_zero
    {K : ℕ} {τ : Matrix n n ℂ →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))}
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0) (o : List ι)
    {t₀ : selfAdjoint (Matrix n n ℂ)} {d : n → ℝ}
    (ht : (t₀ : Matrix n n ℂ) = diagonal fun k ↦ (d k : ℂ))
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s : ℝ) {k : ℕ} (hk : k ≤ K) :
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
      (curvatureBackground L N K t₀ θ c s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ q, q = Sum.elim (fun x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ↦
      d x.2.1 - d x.2.2) (fun x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n) ↦
      d x.2.1 - d x.2.2) →
    ∀ α β, q α ≠ q β →
      (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) * (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ)
        α β = 0 := by
  intro Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq α β hαβ
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r * (q α - q β) = Real.pi :=
    ⟨Real.pi / (q α - q β), div_mul_cancel₀ _ (sub_ne_zero.2 hαβ)⟩
  have h := fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_const hτ hb o ht θ c s
    hk r Q hQ S hS R hR E₀ hE₀ E₁ hE₁ _ rfl _ rfl
  have hw : ∀ γ, Sum.elim
      (fun x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ↦
        Complex.exp (Complex.I * ((r * (d x.2.1 - d x.2.2) : ℝ) : ℂ)))
      (fun x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n) ↦
        Complex.exp (Complex.I * ((r * (d x.2.1 - d x.2.2) : ℝ) : ℂ))) γ =
      Complex.exp (Complex.I * ((r * q γ : ℝ) : ℂ)) := by
    subst hq
    rintro (x | x) <;> rfl
  have he := congrFun (congrFun h α) β
  let _ : DecidableEq (LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
      LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n)) := instDecidableEqSum
  rw [Matrix.fromBlocks_diagonal, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Pi.star_apply, hw, hw] at he
  have hprod : Complex.exp (Complex.I * ((r * q α : ℝ) : ℂ)) *
      star (Complex.exp (Complex.I * ((r * q β : ℝ) : ℂ))) = -1 := by
    have hr' : (r : ℂ) * ((q α : ℂ) - q β) = Real.pi := by exact_mod_cast hr
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    linear_combination Complex.I * hr'
  linear_combination (1 / 2 : ℂ) * he + (1 / 2 : ℂ) *
    (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) * (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ)
      α β * hprod

open scoped Kronecker in
/-- **The matrix of the entries of the basis on the links of a level is unitary**: for a basis
`b` of the Hermitian matrices orthonormal for `re tr`, the matrix
`E (l, (j, k)) (l', p) = δ_{l l'} (b p)_jk` of a level satisfies `Eᴴ E = 1` and `E Eᴴ = 1`: it is
`1 ⊗ E_b` (`Matrix.conjTranspose_entries_mul_entries_eq_one`,
`Matrix.entries_mul_conjTranspose_entries_eq_one`). -/
theorem of_entries_conjTranspose_mul_eq_one (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ)))
    (hb : ∀ p q, (trace ((b p : Matrix n n ℂ) * (b q : Matrix n n ℂ))).re =
      if p = q then 1 else 0) (m : ℕ) :
    ∀ E, E = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N m)) ι × (n × n))
      (y : levelCoordIndex ι κ L N m) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    Eᴴ * E = 1 ∧ E * Eᴴ = 1 := by
  intro E hE
  have hK : E = (1 : Matrix (LatticeLink (ι → ZMod (towerSize L N m)) ι)
      (LatticeLink (ι → ZMod (towerSize L N m)) ι) ℂ) ⊗ₖ
      Matrix.of (fun (x : n × n) (p : κ) ↦ (b p : Matrix n n ℂ) x.1 x.2) := by
    subst hE
    ext ⟨l, x⟩ ⟨l', p⟩
    simp only [Matrix.kronecker_apply, Matrix.one_apply, Matrix.of_apply]
    split_ifs <;> simp
  have h₁ := Matrix.conjTranspose_entries_mul_entries_eq_one (⇑b) hb
  have h₂ := Matrix.entries_mul_conjTranspose_entries_eq_one b hb
  rw [hK, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  constructor
  · rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, h₁, Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, h₂, Matrix.one_kronecker_one]

/-- **The determinant of the saddle matrix at the constant curvature backgrounds is the product
of the determinants of its charge sectors, for every positive multiple of `re tr`**: for
`A = Matrix n n ℂ`, `t₀ = diag d`, `τ = α re tr` with `α > 0` (YM4's Wilson convention
`1 - ½ Re tr U_p` is `α = ½`), a basis `b` orthonormal for `τ`, zero multipliers, all plaquettes
and `k ≤ K` (no link quantization), with `E = diag (E₀, E₁)` the matrix of the entries of the
basis on the links of the levels `K` and `K - k` and `q` the charge `d_j - d_k` of an index
`(l, (j, k))`: `det Σ = α ^ m ∏_q det (E Σ Eᴴ)_{q q}`, `m` the number of coordinates of `Σ`.
The basis `√α b` is orthonormal for `re tr`, so `√α E` is unitary
(`of_entries_conjTranspose_mul_eq_one`): `E (α Eᴴ) = (α Eᴴ) E = 1`, and
`det (E Σ Eᴴ) = det (Σ Eᴴ E) = α^{-m} det Σ` (`Matrix.det_comm'`); the product over the charges is
`Matrix.BlockTriangular.det` with
`fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_eq_zero`. It holds for every
decidable equality on the sum of the two index types of the entry coordinates. -/
theorem det_fromBlocks_towerHessianMatrix_add_curvatureBackground_of_smul_reTrace
    {K : ℕ} {τ : Matrix n n ℂ →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α) (hτ : ∀ x, τ x = α * (trace x).re)
    {b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))}
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0) (o : List ι)
    {t₀ : selfAdjoint (Matrix n n ℂ)} {d : n → ℝ}
    (ht : (t₀ : Matrix n n ℂ) = diagonal fun k ↦ (d k : ℂ))
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s : ℝ) {k : ℕ} (hk : k ≤ K)
    [DecidableEq (LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
      LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))] :
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
      (curvatureBackground L N K t₀ θ c s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ q, q = Sum.elim (fun x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ↦
      d x.2.1 - d x.2.2) (fun x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n) ↦
      d x.2.1 - d x.2.2) →
    (R.det : ℂ) = (α : ℂ) ^ Fintype.card (levelCoordIndex ι κ L N (K - 0) ⊕
        levelCoordIndex ι κ L N (K - k)) * ∏ a ∈ Finset.univ.image q,
      ((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q a).det := by
  intro Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq
  let _ : DecidableEq (levelCoordIndex ι κ L N (K - 0) ⊕ levelCoordIndex ι κ L N (K - k)) :=
    instDecidableEqSum
  have hτ' : ∀ x y : Matrix n n ℂ, τ (x * y) = τ (y * x) := fun x y ↦ by
    rw [hτ, hτ, Matrix.trace_mul_comm]
  have hu : IsUnit (Real.sqrt α) := (Real.sqrt_pos.2 hα).ne'.isUnit
  have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα.le
  have hb' : ∀ p p', (trace (((b.isUnitSMul fun _ ↦ hu) p : Matrix n n ℂ) *
      ((b.isUnitSMul fun _ ↦ hu) p' : Matrix n n ℂ))).re = if p = p' then 1 else 0 :=
    fun p p' ↦ by
      rw [Module.Basis.isUnitSMul_apply, Module.Basis.isUnitSMul_apply, selfAdjoint.val_smul,
        selfAdjoint.val_smul, smul_mul_smul_comm, Matrix.trace_smul, Complex.smul_re,
        smul_eq_mul, hsq, ← hτ, hb]
  have hE : ∀ (m : ℕ) (E : Matrix (LatticeLink (ι → ZMod (towerSize L N m)) ι × (n × n))
      (levelCoordIndex ι κ L N m) ℂ), E = (Matrix.of fun
        (x : LatticeLink (ι → ZMod (towerSize L N m)) ι × (n × n))
        (y : levelCoordIndex ι κ L N m) ↦
        if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
      (α : ℂ) • (Eᴴ * E) = 1 ∧ (α : ℂ) • (E * Eᴴ) = 1 := by
    intro m E hE'
    have h := of_entries_conjTranspose_mul_eq_one (b.isUnitSMul fun _ ↦ hu) hb' m
      (((Real.sqrt α : ℝ) : ℂ) • E) (by
        subst hE'
        ext x y
        simp only [Matrix.of_apply, Matrix.smul_apply, Module.Basis.isUnitSMul_apply,
          selfAdjoint.val_smul, smul_eq_mul]
        split_ifs <;> simp [Complex.real_smul])
    have hc : (α : ℂ) = ((Real.sqrt α : ℝ) : ℂ) * ((Real.sqrt α : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hsq]
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul] at h
    rw [← hc] at h
    exact h
  have h₀ := hE (K - 0) E₀ hE₀
  have h₁ := hE (K - k) E₁ hE₁
  have hEE : ((α : ℂ) • (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) * Matrix.fromBlocks E₀ 0 0 E₁ = 1 := by
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_smul, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, smul_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.smul_mul, h₀.1, h₁.1]
    convert Matrix.fromBlocks_one
  have hEE' : Matrix.fromBlocks E₀ 0 0 E₁ * ((α : ℂ) • (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) = 1 := by
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_smul, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, smul_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.mul_smul, h₀.2, h₁.2]
    convert Matrix.fromBlocks_one
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα.ne'
  have hdet : (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
      (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).det = ((α : ℂ)⁻¹) ^ Fintype.card
        (levelCoordIndex ι κ L N (K - 0) ⊕ levelCoordIndex ι κ L N (K - k)) * (R.det : ℂ) := by
    have hinv : (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ * Matrix.fromBlocks E₀ 0 0 E₁ =
        (α : ℂ)⁻¹ • 1 := by
      calc (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ * Matrix.fromBlocks E₀ 0 0 E₁
          = (α : ℂ)⁻¹ • ((α : ℂ) • ((Matrix.fromBlocks E₀ 0 0 E₁)ᴴ *
            Matrix.fromBlocks E₀ 0 0 E₁)) := (inv_smul_smul₀ hα0 _).symm
        _ = (α : ℂ)⁻¹ • 1 := by rw [← Matrix.smul_mul, hEE]
    have hm : R.map (algebraMap ℝ ℂ) * (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ *
        Matrix.fromBlocks E₀ 0 0 E₁ = (α : ℂ)⁻¹ • R.map (algebraMap ℝ ℂ) := by
      rw [Matrix.mul_assoc, hinv, Matrix.mul_smul, Matrix.mul_one]
    rw [Matrix.mul_assoc, Matrix.det_comm' hEE' hEE, hm, Matrix.det_smul]
    exact congrArg _ (RingHom.map_det (algebraMap ℝ ℂ) R).symm
  have hprod : (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
      (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).det = ∏ a ∈ Finset.univ.image q,
        ((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q a).det :=
    Matrix.BlockTriangular.det fun x y hlt ↦
      fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_eq_zero hτ' hb o ht θ c s hk
        Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq x y hlt.ne'
  rw [← hprod, hdet, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hα0, one_pow, one_mul]

/-- **The determinant of the saddle matrix at the constant curvature backgrounds is the product
of the determinants of its charge sectors**: for `A = Matrix n n ℂ`, `t₀ = diag d`, `τ = re tr`,
a basis `b` orthonormal for `τ`, zero multipliers, all plaquettes and `k ≤ K` (no link
quantization), with `E = diag (E₀, E₁)` the matrix of the entries of the basis on the links of
the levels `K` and `K - k`, unitary (`of_entries_conjTranspose_mul_eq_one`), and `q` the charge
`d_j - d_k` of an index `(l, (j, k))`: `det Σ = ∏_q det (E Σ Eᴴ)_{q q}`, the product over the
charges of the determinants of the diagonal blocks of `E Σ Eᴴ` (`Matrix.det_comm'`,
`fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_eq_zero`,
`Matrix.BlockTriangular.det`); it is the case `α = 1` of
`det_fromBlocks_towerHessianMatrix_add_curvatureBackground_of_smul_reTrace`. It holds for every
decidable equality on the sum of the two index types of the entry coordinates: at a general `n`
instance search does not find the structural one (`instDecidableEqSum`, to be supplied by name),
which exceeds its size bound. -/
theorem det_fromBlocks_towerHessianMatrix_add_curvatureBackground
    {K : ℕ} {τ : Matrix n n ℂ →L[ℝ] ℝ} (hτ : ∀ x, τ x = (trace x).re)
    {b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))}
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0) (o : List ι)
    {t₀ : selfAdjoint (Matrix n n ℂ)} {d : n → ℝ}
    (ht : (t₀ : Matrix n n ℂ) = diagonal fun k ↦ (d k : ℂ))
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s : ℝ) {k : ℕ} (hk : k ≤ K)
    [DecidableEq (LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
      LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))] :
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
      (curvatureBackground L N K t₀ θ c s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ q, q = Sum.elim (fun x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ↦
      d x.2.1 - d x.2.2) (fun x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n) ↦
      d x.2.1 - d x.2.2) →
    (R.det : ℂ) = ∏ a ∈ Finset.univ.image q,
      ((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q a).det := by
  intro Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq
  rw [det_fromBlocks_towerHessianMatrix_add_curvatureBackground_of_smul_reTrace one_pos
    (fun x ↦ (hτ x).trans (one_mul _).symm) hb o ht θ c s hk Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq,
    Complex.ofReal_one, one_pow, one_mul]

/-- **The charge sector blocks of the saddle matrix at the constant curvature backgrounds are
magnetically covariant on the torus of the multipliers, in the chart of the blocks**. Let
`A = Matrix n n ℂ`, `t₀ = diag d`, `τ` cyclic, `b` orthonormal for `τ`, `s θ` link quantized
along `t₀` on the finest torus, `k ≤ K`, and `Ξ = E Σ Eᴴ` the saddle matrix (zero multipliers,
all plaquettes) in the coordinates of the entries; let `e : ℤ/(L^k N') ≅ ℤ/(L^K N)`,
`N' = L^{K-k} N`, be any ring isomorphism (it identifies the finest torus with the fine torus of
the chart of the blocks of side `L^k` over the torus `(ℤ/N')^ι` of the multipliers). For the
charge `q = d p₀.1 - d p₀.2`, index the fields by `(z, (r, μ), p)`, the link in the direction `μ`
at the site `e (L^k z + r)`, and the multipliers by `(z, μ, p)`, `p` a pair of charge `q`; the
fields have the offsets `r̃` and the multipliers the offset `c̃`, `c` the embedded site of `0`
(`ρ`). Then the block of `Ξ` on these indices, in the diagonal gauge
`e^{-i q s θ(L^k z̃, ρ)}`, is `MagneticKernel.IsMagneticCovariant` on `(ℤ/N')^ι` for the form
`L^{2k} (-(q s θ).flip)` (`submatrix_fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground`
at the level `K - k`, `MagneticKernel.IsTorusQuantized.isMagneticCovariant_offset`). The fields
and the multipliers share one fibre. -/
theorem isMagneticCovariant_blockChart_fromBlocks_curvatureBackground
    {K : ℕ} {τ : Matrix n n ℂ →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))}
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0) (o : List ι)
    {t₀ : selfAdjoint (Matrix n n ℂ)} {d : n → ℝ}
    (ht : (t₀ : Matrix n n ℂ) = diagonal fun k ↦ (d k : ℂ))
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {s : ℝ}
    (hq : IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀) (c : ι → ℝ) {k : ℕ}
    (hk : k ≤ K) (p₀ : n × n) :
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
      (curvatureBackground L N K t₀ θ c s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
    ∀ ρ, ρ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
        (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N K (K - k) 0)) g.1) →
    ∀ x, x = (fun α : (ι → ZMod (towerSize L N (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
              LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    MagneticKernel.IsMagneticCovariant (towerSize L N (K - k))
      ((((L ^ k : ℕ) : ℝ) ^ 2) • -((d p₀.1 - d p₀.2) • (s • θ)).flip)
      (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ↦
        (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ α.2)
          (((L ^ k : ℕ) : ℤ) • ZMod.torusLift α.1))⁻¹ *
        (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) * (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ)
          (x α) (x β) *
        MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ β.2)
          (((L ^ k : ℕ) : ℤ) • ZMod.torusLift β.1)) := by
  intro Q hQ S hS R hR E₀ hE₀ E₁ hE₁ e ρ hρ x hx
  have key : ∀ (ψ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (W Y Y' : ι → ℤ) (m : ℂ),
      (MagneticKernel.phase ψ W Y)⁻¹ * m * star ((MagneticKernel.phase ψ W Y')⁻¹) =
        MagneticKernel.phase (-ψ.flip) (Y - Y') W * m := by
    intro ψ W Y Y' m
    have hadd := MagneticKernel.phase_add_right ψ W (Y - Y') Y'
    rw [sub_add_cancel] at hadd
    have hB : MagneticKernel.phase ψ W Y' ≠ 0 := fun h0 ↦ by
      have hn := MagneticKernel.norm_phase ψ W Y'
      rw [h0, _root_.norm_zero] at hn
      exact zero_ne_one hn
    have hstar : star ((MagneticKernel.phase ψ W Y')⁻¹) = MagneticKernel.phase ψ W Y' := by
      rw [star_inv₀, MagneticKernel.phase, Complex.star_def, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_neg]
      congr 1
      ring
    rw [MagneticKernel.phase_neg_flip, hstar, hadd]
    generalize MagneticKernel.phase ψ W (Y - Y') = A
    generalize MagneticKernel.phase ψ W Y' = B at hB ⊢
    rw [mul_inv]
    calc A⁻¹ * B⁻¹ * m * B = A⁻¹ * m * (B⁻¹ * B) := by ring
      _ = A⁻¹ * m := by rw [inv_mul_cancel₀ hB, mul_one]
  have hsize : towerSize L N K = L ^ k * towerSize L N (K - k) := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
  have hQ0 := isTorusQuantized_smul_of_isLinkQuantizedAlong ht hq p₀.1 p₀.2
  have hQ1 : MagneticKernel.IsTorusQuantized (L ^ k * towerSize L N (K - k))
      (-((d p₀.1 - d p₀.2) • (s • θ)).flip) := hsize ▸ hQ0.neg_flip
  refine hQ1.isMagneticCovariant_offset ρ ρ (M := Matrix.of fun α β ↦
    (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) * (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ)
      (x α) (x β)) ?_
  intro w z z' f f'
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) → ℂ,
      w₀ = fun y ↦ Complex.exp (Complex.I * ((s * -θ (ZMod.torusLift
        (levelShift L N (K - k) K w)) (ZMod.torusLift (levelEmbedN L N K (K - 0) y.1.site)) *
          (d y.2.1 - d y.2.2) : ℝ) : ℂ)) := ⟨_, rfl⟩
  obtain ⟨w₁, hw₁⟩ : ∃ w₁ : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n) → ℂ,
      w₁ = fun y ↦ Complex.exp (Complex.I * ((s * -θ (ZMod.torusLift
        (levelShift L N (K - k) K w)) (ZMod.torusLift (levelEmbedN L N K (K - k) y.1.site)) *
          (d y.2.1 - d y.2.2) : ℝ) : ℂ)) := ⟨_, rfl⟩
  have h5 := submatrix_fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground hτ hb o ht hq
    c hk le_rfl w Q hQ S hS R hR E₀ hE₀ E₁ hE₁ w₀ hw₀ w₁ hw₁
  have hph : ∀ u X : ι → ℤ,
      Complex.exp (Complex.I * ((s * -θ u X * (d p₀.1 - d p₀.2) : ℝ) : ℂ)) =
        (MagneticKernel.phase ((d p₀.1 - d p₀.2) • (s • θ)) u X)⁻¹ := fun u X ↦ by
    rw [MagneticKernel.phase, ← Complex.exp_neg]
    congr 1
    simp only [AddMonoidHom.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hU : MagneticKernel.toTorus (towerSize L N K) (((L ^ k : ℕ) : ℤ) • ZMod.torusLift w) =
      MagneticKernel.toTorus (towerSize L N K) (ZMod.torusLift (levelShift L N (K - k) K w)) :=
    (toTorus_smul_torusLift_eq_levelShift hk w).trans (MagneticKernel.toTorus_torusLift _).symm
  have hE : ∀ y : ι → ZMod (towerSize L N (K - 0)), levelEmbedN L N K (K - 0) y = y :=
    fun y ↦ congrFun (levelEmbedN_self_eq_id (L := L) (N := N) (K := K)) y
  have hw : ∀ (y : ι → ZMod (towerSize L N (K - k))) (g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
      {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}), Sum.elim w₀ w₁ (x (y, g)) =
      (MagneticKernel.phase ((d p₀.1 - d p₀.2) • (s • θ))
        (((L ^ k : ℕ) : ℤ) • ZMod.torusLift w) (((L ^ k : ℕ) : ℤ) • ZMod.torusLift y + ρ g))⁻¹ := by
    rintro y ⟨(⟨r, μ⟩ | μ), p⟩
    · subst hx hρ hw₀
      simp only [Sum.elim_inl]
      rw [hE, p.2, hph]
      congr 1
      exact hQ0.phase_eq hU ((toTorus_smul_torusLift_add_eq_piBlockEquiv e y r).trans
        (MagneticKernel.toTorus_torusLift _).symm)
    · subst hx hρ hw₁
      simp only [Sum.elim_inr]
      rw [p.2, hph]
      congr 1
      exact hQ0.phase_eq hU ((toTorus_smul_torusLift_add_levelEmbedN hk y).trans
        (MagneticKernel.toTorus_torusLift _).symm)
  have hls : levelShift L N (K - k) (K - k) w = w := funext fun μ ↦ by simp [levelShift]
  have hσ : ∀ (y : ι → ZMod (towerSize L N (K - k))) (g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
      {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}),
      (Equiv.sumCongr
        ((linkTranslate (levelShift L N (K - k) (K - 0) w)).prodCongr (Equiv.refl (n × n)))
        ((linkTranslate (levelShift L N (K - k) (K - k) w)).prodCongr (Equiv.refl (n × n))))
        (x (y, g)) = x (y + w, g) := by
    rintro y ⟨(⟨r, μ⟩ | μ), p⟩ <;> subst hx
    · simp only [Sum.elim_inl, Equiv.sumCongr_apply, Sum.map_inl, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.refl_apply]
      rw [piBlockEquiv_symm_add_levelShift hk e y w r]
      rfl
    · simp only [Sum.elim_inr, Equiv.sumCongr_apply, Sum.map_inr, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.refl_apply]
      rw [hls]
      rfl
  let _ : DecidableEq (LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
      LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n)) := instDecidableEqSum
  have hentry := congrFun (congrFun h5 (x (z, f))) (x (z', f'))
  rw [Matrix.submatrix_apply, hσ, hσ, Matrix.fromBlocks_diagonal, Matrix.diagonal_conjTranspose,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply, hw, hw] at hentry
  simp only [Matrix.of_apply]
  rw [hentry]
  have hY : ((L ^ k : ℕ) : ℤ) • (ZMod.torusLift z - ZMod.torusLift z') + (ρ f - ρ f') =
      (((L ^ k : ℕ) : ℤ) • ZMod.torusLift z + ρ f) -
        (((L ^ k : ℕ) : ℤ) • ZMod.torusLift z' + ρ f') := by
    rw [smul_sub]
    abel
  rw [hY]
  exact key _ _ _ _ _

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- **The chart of the blocks reaches every index of one charge exactly once**: for `k ≤ K`, any
ring isomorphism `e : ℤ/(L^k N') ≅ ℤ/(L^K N)`, `N' = L^{K-k} N`, and a pair `p₀`, the chart `x`
of `isMagneticCovariant_blockChart_fromBlocks_curvatureBackground` (the field `(z, (r, μ), p)` at
the link in the direction `μ` at the site `e (L^k z + r)` of the finest torus, the multiplier
`(z, μ, p)` at the link in the direction `μ` at the site `z` of the level `K - k`, `p` a pair of
the charge `q₀ = d p₀.1 - d p₀.2`) maps the torus of the level `K - k` times the fibre of one
cell bijectively onto the indices of the entry coordinates of charge `q₀`. -/
theorem bijOn_blockChart_charge {K k : ℕ} {d : n → ℝ} (p₀ : n × n)
    (e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0))) :
    ∀ q, q = Sum.elim (fun x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ↦
      d x.2.1 - d x.2.2) (fun x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n) ↦
      d x.2.1 - d x.2.2) →
    ∀ x, x = (fun α : (ι → ZMod (towerSize L N (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
              LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    Set.BijOn x Set.univ {α | q α = d p₀.1 - d p₀.2} := by
  intro q hq x hx
  subst hq hx
  refine Set.BijOn.mk ?_ ?_ ?_
  · rintro ⟨z, (⟨r, μ⟩ | μ), p⟩ -
    · exact p.2
    · exact p.2
  · rintro ⟨z, (⟨r, μ⟩ | μ), p⟩ - ⟨z', (⟨r', μ'⟩ | μ'), p'⟩ - h
    · simp only [Sum.elim_inl, Sum.inl.injEq, Prod.mk.injEq, LatticeLink.mk.injEq] at h
      have hs : (ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm (z, r) =
          (ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm (z', r') :=
        funext fun a ↦ e.injective (congrFun h.1.1 a)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((ZMod.piBlockEquiv _ _ ι).symm.injective hs)
      obtain rfl := h.1.2
      obtain rfl := Subtype.ext h.2
      rfl
    · simp at h
    · simp at h
    · simp only [Sum.elim_inr, Sum.inr.injEq, Prod.mk.injEq, LatticeLink.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, hp⟩ := h
      obtain rfl := Subtype.ext hp
      rfl
  · rintro (⟨⟨y, μ⟩, p⟩ | ⟨⟨z, μ⟩, p⟩) hα
    · refine ⟨(((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι) (fun a ↦ e.symm (y a))).1,
        (Sum.inl (((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι)
          (fun a ↦ e.symm (y a))).2, μ), ⟨p, hα⟩)), trivial, ?_⟩
      simp only [Sum.elim_inl, Prod.mk.eta, Equiv.symm_apply_apply, RingEquiv.apply_symm_apply]
    · exact ⟨(z, (Sum.inr μ, ⟨p, hα⟩)), trivial, rfl⟩

/-- **The determinant of a charge sector block of the saddle matrix is the determinant of a
magnetic periodization of a kernel with values in the matrices on one cell**. Let
`A = Matrix n n ℂ`, `t₀ = diag d`, `τ` cyclic, `b` orthonormal for `τ`, `s θ` link quantized
along `t₀` on the finest torus, `k ≤ K`, `Ξ = E Σ Eᴴ` the saddle matrix (zero multipliers, all
plaquettes) in the coordinates of the entries, `q` the charge of an entry index, and
`e : ℤ/(L^k N') ≅ ℤ/(L^K N)`, `N' = L^{K-k} N`, any ring isomorphism. Let `M` be the block of
`Ξ` on the indices of the charge `q₀ = d p₀.1 - d p₀.2` in the chart of the blocks of side `L^k`
and in the diagonal gauge of the offsets, as in
`isMagneticCovariant_blockChart_fromBlocks_curvatureBackground`: a matrix on `(ℤ/N')^ι` whose
fibre is one cell of the magnetic translations (the fields `(r, μ)` of one block, the
multipliers `μ`, the pairs of charge `q₀`). Then the diagonal block of `Ξ` of charge `q₀` (a
factor of `det Σ` in `det_fromBlocks_towerHessianMatrix_add_curvatureBackground`) has the
determinant of `T_{N'}(Z)`, the magnetic periodization for the form `L^{2k} (-(q₀ s θ).flip)` of
the finitely supported kernel `Z` on `ℤ^ι` with the value `M (u, ·) (0, ·)` at the lift of `u`
(`bijOn_blockChart_charge`, `MagneticKernel.IsMagneticCovariant.det_toSquareBlock_eq`). It
holds for every decidable equality on the entry indices and on the fibre of the chart: at a
general `n` instance search finds the one on the fibre (`instDecidableEqProd`) but not the one on
the entry indices (a sum), which exceeds its size bound. -/
theorem det_toSquareBlock_fromBlocks_curvatureBackground_eq_det_magneticPeriodize
    {K : ℕ} {τ : Matrix n n ℂ →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))}
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0) (o : List ι)
    {t₀ : selfAdjoint (Matrix n n ℂ)} {d : n → ℝ}
    (ht : (t₀ : Matrix n n ℂ) = diagonal fun k ↦ (d k : ℂ))
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {s : ℝ}
    (hq : IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀) (c : ι → ℝ) {k : ℕ}
    (hk : k ≤ K) (p₀ : n × n)
    [DecidableEq (LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
      LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))]
    [DecidableEq ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
      {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})] :
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
      (curvatureBackground L N K t₀ θ c s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ q, q = Sum.elim (fun x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ↦
      d x.2.1 - d x.2.2) (fun x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n) ↦
      d x.2.1 - d x.2.2) →
    ∀ e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
    ∀ ρ, ρ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
        (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N K (K - k) 0)) g.1) →
    ∀ x, x = (fun α : (ι → ZMod (towerSize L N (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
              LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ M, M = (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ↦
        (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ α.2)
          (((L ^ k : ℕ) : ℤ) • ZMod.torusLift α.1))⁻¹ *
        (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) * (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ)
          (x α) (x β) *
        MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ β.2)
          (((L ^ k : ℕ) : ℤ) • ZMod.torusLift β.1)) →
    ((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q (d p₀.1 - d p₀.2)).det =
      (MagneticKernel.magneticPeriodize (towerSize L N (K - k))
        ((((L ^ k : ℕ) : ℝ) ^ 2) • -((d p₀.1 - d p₀.2) • (s • θ)).flip)
        ⇑(Finsupp.mapDomain ZMod.torusLift (Finsupp.equivFunOnFinite.symm fun u ↦
          Matrix.of fun i j ↦ M (u, i) (0, j)))).det := by
  intro Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq' e ρ hρ x hx M hM
  subst hM
  exact MagneticKernel.IsMagneticCovariant.det_toSquareBlock_eq (b := q)
    (hx := bijOn_blockChart_charge p₀ e q hq' x hx)
    (φ := fun α ↦ MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ α.2)
      (((L ^ k : ℕ) : ℤ) • ZMod.torusLift α.1))
    (hφ := fun α ↦ norm_ne_zero_iff.1 (by rw [MagneticKernel.norm_phase]; exact one_ne_zero))
    (hMφ := rfl)
    (hM := isMagneticCovariant_blockChart_fromBlocks_curvatureBackground hτ hb o ht hq c hk p₀
      Q hQ S hS R hR E₀ hE₀ E₁ hE₁ e ρ hρ x hx)

/-- **The determinant of a charge sector block of the saddle matrix is the determinant of a
magnetic periodization of the column unwrapped at the centred representatives**. Under the
hypotheses of `det_toSquareBlock_fromBlocks_curvatureBackground_eq_det_magneticPeriodize`, the
diagonal block of `Ξ = E Σ Eᴴ` of charge `q₀ = d p₀.1 - d p₀.2` has the determinant of `T_{N'}(Z)`,
`N' = L^{K-k} N`, for the form `L^{2k} (-(q₀ s θ).flip)` and the finitely supported kernel `Z` on
`ℤ^ι` with the value `M (u, ·) (0, ·)` at the CENTRED representative `v_a = (u a).valMinAbs` of
`u`, `|v_a| ≤ N' / 2` (`ZMod.natAbs_valMinAbs_le`) (`MagneticKernel.toTorus_valMinAbs`,
`MagneticKernel.IsMagneticCovariant.det_toSquareBlock_eq_of_section`). At this section a column
carried by a box `|v_a| ≤ R` with `2 R < N'` is the kernel itself
(`MagneticKernel.torusFold_eq_apply_valMinAbs`), whereas at the lift `ZMod.torusLift` (values in
`[0, N')^ι`) the entries at the negative neighbours sit at the distance `N' - 1` from `0`.
It holds for every decidable equality on the entry indices and on the fibre of the chart. -/
theorem det_toSquareBlock_fromBlocks_curvatureBackground_eq_det_magneticPeriodize_valMinAbs
    {K : ℕ} {τ : Matrix n n ℂ →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))}
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0) (o : List ι)
    {t₀ : selfAdjoint (Matrix n n ℂ)} {d : n → ℝ}
    (ht : (t₀ : Matrix n n ℂ) = diagonal fun k ↦ (d k : ℂ))
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {s : ℝ}
    (hq : IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀) (c : ι → ℝ) {k : ℕ}
    (hk : k ≤ K) (p₀ : n × n)
    [DecidableEq (LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
      LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))]
    [DecidableEq ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
      {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})] :
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
      (curvatureBackground L N K t₀ θ c s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ q, q = Sum.elim (fun x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ↦
      d x.2.1 - d x.2.2) (fun x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n) ↦
      d x.2.1 - d x.2.2) →
    ∀ e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
    ∀ ρ, ρ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
        (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N K (K - k) 0)) g.1) →
    ∀ x, x = (fun α : (ι → ZMod (towerSize L N (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
              LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ M, M = (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ↦
        (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ α.2)
          (((L ^ k : ℕ) : ℤ) • ZMod.torusLift α.1))⁻¹ *
        (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) * (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ)
          (x α) (x β) *
        MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ β.2)
          (((L ^ k : ℕ) : ℤ) • ZMod.torusLift β.1)) →
    ((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q (d p₀.1 - d p₀.2)).det =
      (MagneticKernel.magneticPeriodize (towerSize L N (K - k))
        ((((L ^ k : ℕ) : ℝ) ^ 2) • -((d p₀.1 - d p₀.2) • (s • θ)).flip)
        ⇑(Finsupp.mapDomain (fun (u : ι → ZMod (towerSize L N (K - k))) (a : ι) ↦ (u a).valMinAbs)
          (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ M (u, i) (0, j)))).det := by
  intro Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq' e ρ hρ x hx M hM
  subst hM
  exact MagneticKernel.IsMagneticCovariant.det_toSquareBlock_eq_of_section (b := q)
    (hx := bijOn_blockChart_charge p₀ e q hq' x hx)
    (φ := fun α ↦ MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ α.2)
      (((L ^ k : ℕ) : ℤ) • ZMod.torusLift α.1))
    (hφ := fun α ↦ norm_ne_zero_iff.1 (by rw [MagneticKernel.norm_phase]; exact one_ne_zero))
    (hMφ := rfl)
    (hM := isMagneticCovariant_blockChart_fromBlocks_curvatureBackground hτ hb o ht hq c hk p₀
      Q hQ S hS R hR E₀ hE₀ E₁ hE₁ e ρ hρ x hx)
    (hs := MagneticKernel.toTorus_valMinAbs)

end Charges

/-! ### Link quantization at a noncentral generator -/

section Witness

open Matrix
open scoped Matrix.Norms.L2Operator

/-- **Link quantization at a noncentral generator**: on `Matrix (Fin 2) (Fin 2) ℂ` there is a
self-adjoint `t₀` (in the proof, the diagonal matrix `diag (1, -1)`) that does not commute with
the matrix unit `E₀₁` and along which, for every `M` and every integer matrix `k`, the integral
link fluxes `Θ_{ab} = 2π k_{ab} / M` are link quantized on `(ℤ/M)^ι`: the hypothesis of
`fieldShift_curvatureBackground` holds at a generator that is not central
(`Matrix.expUnitary_two_pi_smul_eq_one_of_coe_eq_diagonal`,
`isLinkQuantizedAlong_smul_intPhase`). -/
theorem exists_noncentral_isLinkQuantizedAlong_intPhase {ι : Type*} [Fintype ι] :
    ∃ t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 0, 0] ≠
        !![0, 1; 0, 0] * (t₀ : Matrix (Fin 2) (Fin 2) ℂ) ∧
      ∀ (M : ℕ) [NeZero M] (k : ι → ι → ℤ), IsLinkQuantizedAlong M
        ((1 : ℝ) • MagneticKernel.intPhase fun a b ↦ k a b * (2 * Real.pi) / (M : ℝ)) t₀ := by
  have hH : (diagonal fun k : Fin 2 ↦ (((![(1 : ℤ), -1] k : ℤ) : ℝ) : ℂ)).IsHermitian := by
    refine isHermitian_diagonal_of_self_adjoint _ ?_
    funext k
    simp
  refine ⟨⟨diagonal fun k : Fin 2 ↦ (((![(1 : ℤ), -1] k : ℤ) : ℝ) : ℂ), hH⟩, ?_,
    fun M _ k ↦ ?_⟩
  · intro h
    have h01 : ((diagonal (fun k : Fin 2 ↦ (((![(1 : ℤ), -1] k : ℤ) : ℝ) : ℂ)) *
        !![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 = ((!![0, 1; 0, 0] *
          diagonal (fun k : Fin 2 ↦ (((![(1 : ℤ), -1] k : ℤ) : ℝ) : ℂ)) :
            Matrix (Fin 2) (Fin 2) ℂ)) 0 1 :=
      congrFun (congrFun h 0) 1
    rw [diagonal_mul, mul_diagonal] at h01
    norm_num at h01
  · have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
    exact isLinkQuantizedAlong_smul_intPhase M k (fun a b ↦ by field_simp)
      (Matrix.expUnitary_two_pi_smul_eq_one_of_coe_eq_diagonal (d := ![(1 : ℤ), -1]) rfl)

end Witness

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.towerLagrangian_gaugeTransform' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerLagrangian_gaugeTransform

/-- info:
'LatticeGauge.towerLagrangian_curvatureBackground_frameConjInv_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerLagrangian_curvatureBackground_frameConjInv_fieldShift

/-- info:
'LatticeGauge.exists_continuousLinearEquiv_frameConjInv_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_continuousLinearEquiv_frameConjInv_fieldShift

/-- info:
'LatticeGauge.fderiv_fderiv_towerLagrangian_curvatureBackground_frameConjInv_fieldShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fderiv_fderiv_towerLagrangian_curvatureBackground_frameConjInv_fieldShift

/-- info:
'LatticeGauge.exists_noncentral_isLinkQuantizedAlong_intPhase' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_noncentral_isLinkQuantizedAlong_intPhase

/-- info:
'LatticeGauge.toMatrix_frameConjInv_mul_gaussianStepMatrix_curvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toMatrix_frameConjInv_mul_gaussianStepMatrix_curvatureBackground

/-- info:
'LatticeGauge.toMatrix_frameConjInv_mul_towerConstraint_curvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toMatrix_frameConjInv_mul_towerConstraint_curvatureBackground

/-- info:
'LatticeGauge.towerHessianMatrix_gaugeTransform' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerHessianMatrix_gaugeTransform

/-- info:
'LatticeGauge.towerHessianMatrix_curvatureBackground_submatrix_linkTranslate' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerHessianMatrix_curvatureBackground_submatrix_linkTranslate

/-- info:
'LatticeGauge.fromBlocks_towerHessianMatrix_add_gaugeTransform' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fromBlocks_towerHessianMatrix_add_gaugeTransform

/-- info:
'LatticeGauge.fromBlocks_towerHessianMatrix_add_curvatureBackground_submatrix' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fromBlocks_towerHessianMatrix_add_curvatureBackground_submatrix

/-- info:
'LatticeGauge.sum_toMatrix_frameConjInv_expUnitary_smul_mul_apply' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sum_toMatrix_frameConjInv_expUnitary_smul_mul_apply

/-- info:
'LatticeGauge.of_mul_map_transpose_toMatrix_frameConjInv_expUnitary_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.of_mul_map_transpose_toMatrix_frameConjInv_expUnitary_smul

/-- info:
'LatticeGauge.fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_submatrix' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_submatrix

/-- info:
'LatticeGauge.isTorusQuantized_smul_of_isLinkQuantizedAlong' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isTorusQuantized_smul_of_isLinkQuantizedAlong

/-- info:
'LatticeGauge.of_mul_map_towerHessianMatrix_curvatureBackground_submatrix' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.of_mul_map_towerHessianMatrix_curvatureBackground_submatrix

/-- info:
'LatticeGauge.of_entries_submatrix_linkTranslate' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.of_entries_submatrix_linkTranslate

/-- info:
'LatticeGauge.submatrix_of_mul_map_towerHessianMatrix_curvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.submatrix_of_mul_map_towerHessianMatrix_curvatureBackground

/-- info:
'LatticeGauge.isMagneticCovariant_of_mul_map_towerHessianMatrix_curvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isMagneticCovariant_of_mul_map_towerHessianMatrix_curvatureBackground

/-- info:
'LatticeGauge.submatrix_fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.submatrix_fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground

/-- info:
'LatticeGauge.fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_const' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_const

/-- info:
'LatticeGauge.fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_eq_zero

/-- info:
'LatticeGauge.of_entries_conjTranspose_mul_eq_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.of_entries_conjTranspose_mul_eq_one

/-- info:
'LatticeGauge.det_fromBlocks_towerHessianMatrix_add_curvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.det_fromBlocks_towerHessianMatrix_add_curvatureBackground

/-- info:
'LatticeGauge.det_fromBlocks_towerHessianMatrix_add_curvatureBackground_of_smul_reTrace' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.det_fromBlocks_towerHessianMatrix_add_curvatureBackground_of_smul_reTrace

/-- info:
'LatticeGauge.toTorus_smul_torusLift_eq_levelShift' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toTorus_smul_torusLift_eq_levelShift

/-- info:
'LatticeGauge.piBlockEquiv_symm_add_levelShift' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.piBlockEquiv_symm_add_levelShift

/-- info:
'LatticeGauge.toTorus_smul_torusLift_add_eq_piBlockEquiv' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toTorus_smul_torusLift_add_eq_piBlockEquiv

/-- info:
'LatticeGauge.toTorus_smul_torusLift_add_levelEmbedN' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toTorus_smul_torusLift_add_levelEmbedN

/-- info:
'LatticeGauge.isMagneticCovariant_blockChart_fromBlocks_curvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isMagneticCovariant_blockChart_fromBlocks_curvatureBackground

/-- info:
'LatticeGauge.bijOn_blockChart_charge' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.bijOn_blockChart_charge

/-- info:
'LatticeGauge.det_toSquareBlock_fromBlocks_curvatureBackground_eq_det_magneticPeriodize' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.det_toSquareBlock_fromBlocks_curvatureBackground_eq_det_magneticPeriodize

/-- info:
'LatticeGauge.det_toSquareBlock_fromBlocks_curvatureBackground_eq_det_magneticPeriodize_valMinAbs'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.det_toSquareBlock_fromBlocks_curvatureBackground_eq_det_magneticPeriodize_valMinAbs
