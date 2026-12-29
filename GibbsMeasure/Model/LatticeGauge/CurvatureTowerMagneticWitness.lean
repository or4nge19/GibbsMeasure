/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerMagnetic
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerSaddle
public import GibbsMeasure.Model.LatticeGauge.TowerTorusCover
public import GibbsMeasure.Model.LatticeGauge.TowerMatrixCover

/-!
# Nonflat link quantized constant curvature backgrounds in the regime of the tower theorems

The tower theorems at the constant curvature backgrounds
`U_s = curvatureBackground L N K t₀ θ c s` (`posDef_towerHessianMatrix_add_curvatureBackground`,
`towerLogNormaliser_eq_sub_log_det_fromBlocks_curvatureBackground`) ask of the background:
`2 R < L N`, `R = stepFrameRadius`; flux quantization of `s θ` along `t₀` on the finest torus;
curvatures `|θ(e_μ, e_ν) - θ(e_ν, e_μ)| ≤ Θ`; `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`. The twisted covariance
`fieldShift_curvatureBackground` and the invariance of the Lagrangian under the magnetic
translations ask link quantization. This file shows that these hypotheses hold together at
nonflat backgrounds, for every depth `K`:

* `nonflat_isLinkQuantizedAlong_curvatureBackground`: for a generator `t₀` of minimal period
  `2π`, every `κ₀ > 0`, every `K` and **every `N ≥ N₀(K) = 2 R + ⌈2π ‖t₀‖ L^K / κ₀⌉ + 2`**, the
  background of curvature `s = 2π / (L^K N)` in a coordinate plane is link quantized, satisfies
  the hypotheses above and has a plaquette holonomy `≠ 1`. The size `N₀(K)` is written in the
  statement; it grows like `L^K / κ₀`. No lower bound on the sizes at which such backgrounds
  exist is proved here.
* `exists_noncentral_nonflat_towerLagrangian_curvatureBackground`: **one example with the
  hypotheses on the background together**: on `Matrix (Fin 2) (Fin 2) ℂ` with the cyclic
  functional `re tr` and a generator that is not central, the nonflat link quantized backgrounds
  above satisfy these hypotheses and the conclusions of the invariance of the Lagrangian and of
  its Hessian form under the magnetic translations. The hypotheses of the tower theorems that
  are not on the background (`2 ≤ L`, a basis orthonormal for the functional) are not exhibited
  there.
* `exists_noncentral_towerLagrangian_curvatureBackground_two_three_one`: the same generator and
  functional on the small torus `(ℤ/6)²` (`L = 2`, `N = 3`, `K = 1`, outside the range
  `N ≥ N₀(K)`): link quantization of one flux quantum, a form that is not symmetric, both
  conclusions, and a frame of a magnetic translation that does not commute with the matrix unit
  `E₀₁`, so that this magnetic translation is not the plain translation.
* `exists_noncentral_nonflat_fromBlocks_curvatureBackground`: **one example with the hypotheses
  of the saddle matrix under the magnetic translations together**: the same generator,
  functional and backgrounds with the basis `Matrix.hermitianBasis`, orthonormal for `re tr`:
  link quantization, a plaquette holonomy `≠ 1`, and the conclusion of
  `fromBlocks_towerHessianMatrix_add_curvatureBackground_submatrix` for every `k ≤ K` and every
  translation of a level `i ≤ K - k`.
* `exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground`: **one example with the
  hypotheses of the charge sector statements together**: `t₀ = diag d` with the nonzero charge
  `d 0 - d 1 = 2`, the cyclic functional `re tr`, the basis `Matrix.hermitianBasis` orthonormal
  for it, and for every `N ≥ N₀(K)` link quantization and a plaquette holonomy `≠ 1` (the
  hypotheses of `fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_submatrix`,
  `CurvatureTowerMagnetic`; its conclusion is not restated).
* `exists_diagonal_nonflat_curvatureBackground_torusReduce`: at the same data the premise of
  `lineField_torusCurvatureField_torusReduce` (`TowerTorusCover`) holds, so for every multiple `m N`
  of the side the background of side `m N` at the flux `2π / L^K N` is the pullback of the nonflat
  background of side `N` along the reduction of the finest tori.
* `exists_diagonal_nonflat_stepAverageDeriv_torusReduce`: at the same data, for every radius `r`
  and every `N ≥ N₀(K)` (with `κ₀` depending on `r`), the loops of every level are within `r` of
  `1`, and at every multiple `m N` of the side, every level `n < K` and every coarse link the
  premises of `exists_stepAverageDeriv_comp_torusReduce_of_loops`,
  `stepAverageDeriv_comp_torusReduce` and `stepAverageDeriv_single_comp_torusReduce`
  (`TowerTorusCover`) hold together, with the level field of the side `m N` the pullback.
* `exists_diagonal_nonflat_mapDomain_valMinAbs_torusReduce`: at the same data, for every radius
  `r` and every `N ≥ 3` with `N ≥ N₀(K)`, the loops of every level are within `r` of `1`, the sides
  of the levels are at least `3`, the phase form of every charge is quantized on the finest torus,
  and the backgrounds of the multiples `m N` are the pullbacks: the regime-dependent premises of
  `exists_mapDomain_valMinAbs_blockChart_torusReduce_uniform` (`TowerMatrixCover`).
* `exists_diagonal_nonflat_mapDomain_valMinAbs_blockChart_eq`: the joint example: with the radius
  of `exists_mapDomain_valMinAbs_blockChart_torusReduce_uniform` fixed first, at the same data the
  centred column of the charge sector block at the side `m N` equals the one at the side `N`.
* `coe_expUnitary_smul_neg_intPhase_mul_ne_mul_of_three_le`: at `t₀ = diag (1, -1)` and every
  tower with `N ≥ 3`, the frame of the magnetic translation by `e₀` at `e₁` of the background of
  curvature `2π / (L^K N)` in the plane `(0, 1)` of `ι = Fin 2` does not commute with `E₀₁`: at
  these data, in the regime `N ≥ N₀(K)`, the magnetic translations are not the plain
  translations.
* `exists_diagonal_nonflat_isMagneticCovariant_curvatureBackground`,
  `exists_diagonal_nonflat_fromBlocks_mul_map_curvatureBackground` (after review RV306): at the
  data of the example above, with the nonflat backgrounds (and, in the second, the link
  quantization) stated, the conclusions of the per-sector covariance of the Hessian block and of
  the twisted law of the saddle matrix in the coordinates of the entries, restated.
* `exists_diagonal_nonflat_det_fromBlocks_curvatureBackground`: at the same data, for every
  `k ≤ K`, the conclusions of the vanishing of the blocks of the saddle matrix between different
  charges and of the factorisation of `det Σ` over the charge sectors, restated.
* `exists_diagonal_nonflat_isMagneticCovariant_blockChart`: at the same data, for every `k ≤ K`,
  a ring isomorphism of the finest torus onto the fine torus of the chart of the blocks exists,
  and for every such isomorphism the conclusion of the magnetic covariance of the charge sector
  blocks of the saddle matrix on the torus of the multipliers, restated at the pair `(0, 1)`.
* `exists_diagonal_nonflat_det_toSquareBlock_blockChart`: at the same data, with link
  quantization and nonflatness stated, for every `k ≤ K` and every ring isomorphism of the chart,
  at the pair `(0, 1)` of charge `2`: the determinant of the diagonal block of `E Σ Eᴴ` of
  charge `2` is that of the magnetic periodization of the unwrapped column of its chart, restated.
* `exists_diagonal_nonflat_det_toSquareBlock_blockChart_valMinAbs`: the same determinant at the
  column unwrapped at the centred representatives
  (`det_toSquareBlock_fromBlocks_curvatureBackground_eq_det_magneticPeriodize_valMinAbs`),
  restated.

The backgrounds of `exists_nonflat_curvatureBackground` (curvature `2π / (L^K N)²`, a size `N₀`
independent of `K`) are flux quantized and are not link quantized:
`not_isLinkQuantizedAlong_two_pi_div_sq_smul_intPhase_planeCurvature` (on a torus of side
`M ≥ 2`, `s θ(M e_a, e_b) = 2π / M` is not a period of `r ↦ exp (i r)`).

## References

* G. 't Hooft, *A property of electric and magnetic flux in non-Abelian gauge theories*,
  Nuclear Phys. B 153 (1979), 141–160: constant curvature fields on the torus.
-/

@[expose] public section

namespace LatticeGauge

section Witness

open scoped Matrix.Norms.L2Operator

/-- **A nonflat link quantized background in the regime of the tower theorems, for every depth**:
let `t₀` generate a one-parameter group of minimal period `2π` (`exp (2πi t₀) = 1` and
`exp (i r t₀) ≠ 1` for `0 < r < 2π`). For every radius `κ₀ > 0`, every depth `K` and every
`N ≥ N₀(K) = 2 R + ⌈2π ‖t₀‖ L^K / κ₀⌉ + 2`, `R = stepFrameRadius`, the background of curvature
`s = 2π / (L^K N)` in the plane `(a, b)` (`θ = intPhase E_{ab}`, the Landau gauge, `Θ = 1`)
along `t₀` is **link quantized** on the finest torus (the hypothesis of
`fieldShift_curvatureBackground`), hence flux quantized, satisfies `2 R < L N` and
`κ = |s| Θ ‖t₀‖ L^{2K} = 2π ‖t₀‖ L^K / N ≤ κ₀` (the hypotheses of the tower theorems at the
constant curvature backgrounds), and has a plaquette holonomy `≠ 1`. The size `N₀(K)` grows
like `L^K / κ₀`: the curvature here is `2π / M`, `M = L^K N`, against `2π / M²` for the flux
quantized backgrounds of `exists_nonflat_curvatureBackground`, whose `N₀` does not depend on
`K`. That no smaller nonzero curvature is link quantized is not proved here. -/
theorem nonflat_isLinkQuantizedAlong_curvatureBackground {ι A : Type*} [Fintype ι]
    [LinearOrder ι] [CStarAlgebra A] (L : ℕ) [NeZero L] {a b : ι} (hab : a < b)
    {t₀ : selfAdjoint A} (ht₀ : selfAdjoint.expUnitary ((2 * Real.pi) • t₀) = 1)
    (hmin : ∀ r : ℝ, 0 < r → r < 2 * Real.pi → selfAdjoint.expUnitary (r • t₀) ≠ 1)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (K N : ℕ) [NeZero N]
    (hN : 2 * stepFrameRadius ι L + ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₀⌉₊ + 2 ≤ N) :
    2 * stepFrameRadius ι L < L * N ∧
      IsLinkQuantizedAlong (towerSize L N K) ((2 * Real.pi / (towerSize L N K : ℝ)) •
        MagneticKernel.intPhase (planeCurvature a b)) t₀ ∧
      IsFluxQuantizedAlong (towerSize L N K) ((2 * Real.pi / (towerSize L N K : ℝ)) •
        MagneticKernel.intPhase (planeCurvature a b)) t₀ ∧
      (∀ μ ν : ι, |MagneticKernel.intPhase (planeCurvature a b) (Pi.single μ 1) (Pi.single ν 1) -
        MagneticKernel.intPhase (planeCurvature a b) (Pi.single ν 1) (Pi.single μ 1)| ≤ 1) ∧
      |2 * Real.pi / (towerSize L N K : ℝ)| * 1 * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ ∧
      ∀ c : ι → ℝ, plaquetteHolonomy (Pi.single · 1)
        (curvatureBackground L N K t₀ (MagneticKernel.intPhase (planeCurvature a b)) c
          (2 * Real.pi / (towerSize L N K : ℝ))) ⟨0, a, b, hab⟩ ≠ 1 := by
  have hL1 : 1 ≤ L := NeZero.one_le
  have hN2 : 2 ≤ N := by omega
  have hNR : 2 * stepFrameRadius ι L < L * N := by nlinarith
  set M := towerSize L N K with hMdef
  have hMN : N ≤ M := by
    rw [hMdef, towerSize_eq]
    exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) K)
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hM0 : (M : ℝ) ≠ 0 := hM.ne'
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hN2.trans hMN
  set s : ℝ := 2 * Real.pi / (M : ℝ) with hs
  have hs0 : 0 < s := by positivity
  have hs2 : s < 2 * Real.pi := by
    rw [hs, div_lt_iff₀ hM]
    nlinarith [Real.pi_pos]
  have hk : ∀ μ ν : ι, (M : ℝ) * (s * planeCurvature a b μ ν) =
      ((if μ = a ∧ ν = b then 1 else 0 : ℤ) : ℝ) * (2 * Real.pi) := by
    intro μ ν
    have e : (M : ℝ) * s = 2 * Real.pi := by
      rw [hs]
      field_simp
    rw [← mul_assoc, e]
    simp only [planeCurvature]
    split_ifs <;> simp
  have hlink : IsLinkQuantizedAlong M (s • MagneticKernel.intPhase (planeCurvature a b)) t₀ :=
    isLinkQuantizedAlong_smul_intPhase M (fun μ ν ↦ if μ = a ∧ ν = b then 1 else 0) hk ht₀
  refine ⟨hNR, hlink, hlink.isFluxQuantizedAlong, fun μ ν ↦ ?_, ?_, fun c ↦ ?_⟩
  · rw [intPhase_single_single, intPhase_single_single]
    simp only [planeCurvature]
    split_ifs <;> norm_num
  · rw [abs_of_pos hs0, mul_one, hs, hMdef, towerSize_eq]
    have hLK : (0 : ℝ) < (L : ℝ) ^ K := by positivity
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have e : 2 * Real.pi / (((L ^ K * N : ℕ) : ℝ)) * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 =
        2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / (N : ℝ) := by
      push_cast
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_eq_div_iff (mul_pos hLK hN0).ne' hN0.ne']
      ring
    rw [e]
    have hceil : 2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₀ ≤ N := by
      have h1 := Nat.le_ceil (2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₀)
      have h' : (⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₀⌉₊ : ℝ) ≤ N := by
        exact_mod_cast (by omega : ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₀⌉₊ ≤ N)
      linarith
    rw [div_le_iff₀ hN0]
    rw [div_le_iff₀ hκ₀] at hceil
    linarith
  · rw [curvatureBackground,
      plaquetteHolonomy_lineField_torusCurvatureField hlink.isFluxQuantizedAlong]
    simp only [AddMonoidHom.smul_apply, smul_eq_mul, intPhase_single_single, planeCurvature]
    have hba : ¬ (b = a ∧ a = b) := fun h ↦ (ne_of_lt hab) h.2
    simp only [and_self, ite_true, hba, ite_false, mul_one, mul_zero, sub_zero]
    exact hmin s hs0 hs2

/-- **Joint example of the hypotheses of the magnetic invariance and of the hypotheses on the
background of the tower theorems, at a noncentral generator and a nonflat background** (the
other hypotheses of the tower theorems, `2 ≤ L` and a basis orthonormal for the functional, are
not exhibited): on `Matrix (Fin 2) (Fin 2) ℂ` with the cyclic
functional `re tr` (`reTrace`, `reTrace_mul_comm`) there is a self-adjoint `t₀` (in the proof,
`diag (1, -1)`) that does not commute with the matrix unit `E₀₁` such that, for every `κ₀ > 0`,
every depth `K` and every `N ≥ 2 R + ⌈2π ‖t₀‖ L^K / κ₀⌉ + 2`, the background `U_s` of curvature
`s = 2π / (L^K N)` in the plane `(a, b)` along `t₀` satisfies together: `2 R < L N`; link
quantization and flux quantization on the finest torus; curvatures at most `1`;
`|s| ‖t₀‖ L^{2K} ≤ κ₀`; a plaquette holonomy `≠ 1`; and the conclusions of
`towerLagrangian_curvatureBackground_frameConjInv_fieldShift` and of
`fderiv_fderiv_towerLagrangian_curvatureBackground_frameConjInv_fieldShift` at `τ = re tr`
(`nonflat_isLinkQuantizedAlong_curvatureBackground`,
`Matrix.expUnitary_smul_eq_one_iff_of_coe_eq_diagonal`). -/
theorem exists_noncentral_nonflat_towerLagrangian_curvatureBackground {ι : Type*} [Fintype ι]
    [LinearOrder ι] (L : ℕ) [NeZero L] {a b : ι} (hab : a < b) :
    ∃ t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 0, 0] ≠
        !![0, 1; 0, 0] * (t₀ : Matrix (Fin 2) (Fin 2) ℂ) ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → ∀ (K N : ℕ) [NeZero N],
        2 * stepFrameRadius ι L + ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₀⌉₊ + 2 ≤ N →
        ∀ θ, θ = MagneticKernel.intPhase (planeCurvature a b) →
        ∀ s : ℝ, s = 2 * Real.pi / (towerSize L N K : ℝ) →
        2 * stepFrameRadius ι L < L * N ∧
        IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀ ∧
        IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ ∧
        (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ 1) ∧
        |s| * 1 * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ ∧
        (∀ c : ι → ℝ, plaquetteHolonomy (Pi.single · 1)
          (curvatureBackground L N K t₀ θ c s) ⟨0, a, b, hab⟩ ≠ 1) ∧
        ∀ (c : ι → ℝ) (m : ℕ) (u : ι → ZMod (towerSize L N K)),
          (∀ Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L N K,
            towerLagrangian (reTrace (Fin 2)) Finset.univ (curvatureBackground L N K t₀ θ c s)
                m 0 (frameConjInv (fun x ↦ selfAdjoint.expUnitary
                  ((s * -θ (ZMod.torusLift u) (ZMod.torusLift x)) • t₀)) (fieldShift u Y)) =
              towerLagrangian (reTrace (Fin 2)) Finset.univ (curvatureBackground L N K t₀ θ c s)
                m 0 Y) ∧
          ∀ B₁ B₂ : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L N K,
            fderiv ℝ (fderiv ℝ (towerLagrangian (reTrace (Fin 2)) Finset.univ
                (curvatureBackground L N K t₀ θ c s) m 0)) 0
                (frameConjInv (fun x ↦ selfAdjoint.expUnitary
                  ((s * -θ (ZMod.torusLift u) (ZMod.torusLift x)) • t₀)) (fieldShift u B₁))
                (frameConjInv (fun x ↦ selfAdjoint.expUnitary
                  ((s * -θ (ZMod.torusLift u) (ZMod.torusLift x)) • t₀)) (fieldShift u B₂)) =
              fderiv ℝ (fderiv ℝ (towerLagrangian (reTrace (Fin 2)) Finset.univ
                (curvatureBackground L N K t₀ θ c s) m 0)) 0 B₁ B₂ := by
  have hH : (Matrix.diagonal fun k : Fin 2 ↦ (((![(1 : ℤ), -1] k : ℤ) : ℝ) : ℂ)).IsHermitian := by
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    funext k
    simp
  obtain ⟨t₀, ht⟩ : ∃ t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal fun k : Fin 2 ↦ (((![(1 : ℤ), -1] k : ℤ) : ℝ) : ℂ) := ⟨⟨_, hH⟩, rfl⟩
  have hper : selfAdjoint.expUnitary ((2 * Real.pi) • t₀) = 1 :=
    Matrix.expUnitary_two_pi_smul_eq_one_of_coe_eq_diagonal (d := ![(1 : ℤ), -1]) ht
  have hmin : ∀ r : ℝ, 0 < r → r < 2 * Real.pi → selfAdjoint.expUnitary (r • t₀) ≠ 1 := by
    intro r hr0 hr2 h
    obtain ⟨m, hm⟩ := (Matrix.expUnitary_smul_eq_one_iff_of_coe_eq_diagonal
      (d := fun k : Fin 2 ↦ ((![(1 : ℤ), -1] k : ℤ) : ℝ)) ht r).1 h 0
    have hm' : r = m * (2 * Real.pi) := by simpa using hm
    have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
    have hm0 : 0 < m := by
      by_contra hle
      have h1 : (m : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hle
      have h2 := mul_nonpos_of_nonpos_of_nonneg h1 h2π.le
      linarith
    have hm1 : m < 1 := by
      by_contra hge
      have h1 : (1 : ℝ) ≤ m := by exact_mod_cast not_lt.1 hge
      have h2 := mul_le_mul_of_nonneg_right h1 h2π.le
      linarith
    omega
  refine ⟨t₀, fun h ↦ ?_, fun {κ₀} hκ₀ K N _ hN θ hθ s hs ↦ ?_⟩
  · rw [ht] at h
    have h01 := congrFun (congrFun h 0) 1
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h01
    norm_num at h01
  · subst hθ hs
    have hw := nonflat_isLinkQuantizedAlong_curvatureBackground L hab hper hmin hκ₀ K N hN
    exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2, fun c m u ↦
      ⟨fun Y ↦ towerLagrangian_curvatureBackground_frameConjInv_fieldShift (reTrace (Fin 2))
        reTrace_mul_comm hw.2.1 c m u Y,
      fun B₁ B₂ ↦ fderiv_fderiv_towerLagrangian_curvatureBackground_frameConjInv_fieldShift
        (reTrace (Fin 2)) reTrace_mul_comm hw.2.1 c m u B₁ B₂⟩⟩

/-- **Joint example of the magnetic invariance on a small torus**: on
`Matrix (Fin 2) (Fin 2) ℂ` there is a self-adjoint `t₀` (in the
proof, `diag (1, -1)`) that does not commute with the matrix unit `E₀₁` such that, with the
cyclic functional `re tr`, on the tower `L = 2`, `N = 3`, `K = 1` (the finest torus `(ℤ/6)²`),
at `s = 1` and the form `θ` of one flux quantum `2π / 6` through the plane `(0, 1)`: `θ` is
link quantized along `t₀`; `θ(e₀, e₁) - θ(e₁, e₀) ≠ 0`; the conclusions of
`towerLagrangian_curvatureBackground_frameConjInv_fieldShift` and of
`fderiv_fderiv_towerLagrangian_curvatureBackground_frameConjInv_fieldShift` hold; and the
frame `g_u(x) = exp (-i θ(ũ, x̃) t₀)` of the magnetic translation by `u = e₀` at `x = e₁` does
not commute with `E₀₁`, so that this magnetic translation is not the plain translation. This
torus is outside the range `N ≥ N₀(K)` of `nonflat_isLinkQuantizedAlong_curvatureBackground`. -/
theorem exists_noncentral_towerLagrangian_curvatureBackground_two_three_one :
    ∃ t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 0, 0] ≠
        !![0, 1; 0, 0] * (t₀ : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (∀ x y : Matrix (Fin 2) (Fin 2) ℂ, reTrace (Fin 2) (x * y) = reTrace (Fin 2) (y * x)) ∧
      ∀ θ : (Fin 2 → ℤ) →+ (Fin 2 → ℤ) →+ ℝ, θ = MagneticKernel.intPhase (fun a b : Fin 2 ↦
          ((if a = 0 ∧ b = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) * (2 * Real.pi) /
            (towerSize 2 3 1 : ℝ)) →
        IsLinkQuantizedAlong (towerSize 2 3 1) ((1 : ℝ) • θ) t₀ ∧
        θ (Pi.single 0 1) (Pi.single 1 1) - θ (Pi.single 1 1) (Pi.single 0 1) ≠ 0 ∧
        (∀ (c : Fin 2 → ℝ) (m : ℕ) (u : Fin 2 → ZMod (towerSize 2 3 1))
          (Y : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 3 1),
          towerLagrangian (reTrace (Fin 2)) Finset.univ (curvatureBackground 2 3 1 t₀ θ c 1) m 0
              (frameConjInv (fun x ↦ selfAdjoint.expUnitary
                ((1 * -θ (ZMod.torusLift u) (ZMod.torusLift x)) • t₀)) (fieldShift u Y)) =
            towerLagrangian (reTrace (Fin 2)) Finset.univ (curvatureBackground 2 3 1 t₀ θ c 1)
              m 0 Y) ∧
        (∀ (c : Fin 2 → ℝ) (m : ℕ) (u : Fin 2 → ZMod (towerSize 2 3 1))
          (B₁ B₂ : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 3 1),
          fderiv ℝ (fderiv ℝ (towerLagrangian (reTrace (Fin 2)) Finset.univ
              (curvatureBackground 2 3 1 t₀ θ c 1) m 0)) 0
              (frameConjInv (fun x ↦ selfAdjoint.expUnitary
                ((1 * -θ (ZMod.torusLift u) (ZMod.torusLift x)) • t₀)) (fieldShift u B₁))
              (frameConjInv (fun x ↦ selfAdjoint.expUnitary
                ((1 * -θ (ZMod.torusLift u) (ZMod.torusLift x)) • t₀)) (fieldShift u B₂)) =
            fderiv ℝ (fderiv ℝ (towerLagrangian (reTrace (Fin 2)) Finset.univ
              (curvatureBackground 2 3 1 t₀ θ c 1) m 0)) 0 B₁ B₂) ∧
        ∃ u x : Fin 2 → ZMod (towerSize 2 3 1),
          ((selfAdjoint.expUnitary ((1 * -θ (ZMod.torusLift u) (ZMod.torusLift x)) • t₀) :
              unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 0, 0] ≠
            !![0, 1; 0, 0] * ((selfAdjoint.expUnitary
              ((1 * -θ (ZMod.torusLift u) (ZMod.torusLift x)) • t₀) :
              unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hH : (Matrix.diagonal fun k : Fin 2 ↦ (((![(1 : ℤ), -1] k : ℤ) : ℝ) : ℂ)).IsHermitian := by
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    funext k
    simp
  obtain ⟨t₀, ht⟩ : ∃ t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal fun k : Fin 2 ↦ (((![(1 : ℤ), -1] k : ℤ) : ℝ) : ℂ) := ⟨⟨_, hH⟩, rfl⟩
  have hper : selfAdjoint.expUnitary ((2 * Real.pi) • t₀) = 1 :=
    Matrix.expUnitary_two_pi_smul_eq_one_of_coe_eq_diagonal (d := ![(1 : ℤ), -1]) ht
  refine ⟨t₀, fun h ↦ ?_, reTrace_mul_comm, fun θ hθ ↦ ?_⟩
  · rw [ht] at h
    have h01 := congrFun (congrFun h 0) 1
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h01
    norm_num at h01
  · subst hθ
    have hM : (towerSize 2 3 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
    have hlink : IsLinkQuantizedAlong (towerSize 2 3 1) ((1 : ℝ) • MagneticKernel.intPhase
        (fun a b : Fin 2 ↦ ((if a = 0 ∧ b = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) * (2 * Real.pi) /
          (towerSize 2 3 1 : ℝ))) t₀ :=
      isLinkQuantizedAlong_smul_intPhase _ (fun a b : Fin 2 ↦ if a = 0 ∧ b = 1 then 1 else 0)
        (fun a b ↦ by field_simp) hper
    refine ⟨hlink, ?_, fun c m u Y ↦ towerLagrangian_curvatureBackground_frameConjInv_fieldShift
      _ reTrace_mul_comm hlink c m u Y, fun c m u B₁ B₂ ↦
      fderiv_fderiv_towerLagrangian_curvatureBackground_frameConjInv_fieldShift _
        reTrace_mul_comm hlink c m u B₁ B₂, ?_⟩
    · simp only [MagneticKernel.intPhase_apply, Fin.sum_univ_two, Pi.single_apply]
      norm_num [towerSize]
    · refine ⟨(Pi.single 0 1 : Fin 2 → ZMod (towerSize 2 3 1)),
        (Pi.single 1 1 : Fin 2 → ZMod (towerSize 2 3 1)), ?_⟩
      have hl0 : ZMod.torusLift (Pi.single 0 1 : Fin 2 → ZMod (towerSize 2 3 1)) = ![1, 0] := by
        funext i
        fin_cases i <;> rfl
      have hl1 : ZMod.torusLift (Pi.single 1 1 : Fin 2 → ZMod (towerSize 2 3 1)) = ![0, 1] := by
        funext i
        fin_cases i <;> rfl
      have hθ : MagneticKernel.intPhase (fun a b : Fin 2 ↦
          ((if a = 0 ∧ b = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) * (2 * Real.pi) /
            (towerSize 2 3 1 : ℝ)) ![1, 0] ![0, 1] = Real.pi / 3 := by
        simp only [MagneticKernel.intPhase_apply, Fin.sum_univ_two]
        norm_num [towerSize]
        ring
      rw [hl0, hl1, hθ, Matrix.coe_expUnitary_smul_of_coe_eq_diagonal
        (d := fun k : Fin 2 ↦ ((![(1 : ℤ), -1] k : ℤ) : ℝ)) ht]
      intro h
      have h01 := congrFun (congrFun h 0) 1
      have hE : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 1 := rfl
      have hv0 : ((![(1 : ℤ), -1] 0 : ℤ) : ℝ) = 1 := by simp
      have hv1 : ((![(1 : ℤ), -1] 1 : ℤ) : ℝ) = -1 := by simp
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, hE, mul_one, one_mul, hv0, hv1] at h01
      have hxy := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by simp; linarith [Real.pi_pos])
        (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])
        (by simp; linarith [Real.pi_pos]) h01
      have him := congrArg Complex.im hxy
      simp at him
      linarith [Real.pi_pos]

/-- **Joint example of the hypotheses of the saddle matrix under the magnetic translations, at a
noncentral generator, a nonflat background and an orthonormal basis**: on
`Matrix (Fin 2) (Fin 2) ℂ` with the cyclic functional `re tr` (`reTrace`, `reTrace_mul_comm`)
and the basis `b = Matrix.hermitianBasis` of the Hermitian matrices, orthonormal for `re tr`
(`reTrace_hermitianBasis_mul`), there is a self-adjoint `t₀` that does not commute with the
matrix unit `E₀₁` such that, for every `κ₀ > 0`, every depth `K` and every
`N ≥ 2 R + ⌈2π ‖t₀‖ L^K / κ₀⌉ + 2`, the background `U_s` of curvature `s = 2π / (L^K N)` in the
plane `(a, b)` along `t₀` is link quantized on the finest torus, has a plaquette holonomy `≠ 1`,
and satisfies the conclusion of `fromBlocks_towerHessianMatrix_add_curvatureBackground_submatrix`
for every `k ≤ K` and every translation of a level `i ≤ K - k`: all the hypotheses of that
statement hold together (`exists_noncentral_nonflat_towerLagrangian_curvatureBackground`). The
hypothesis `2 ≤ L` of the tower theorems is not used and not exhibited. -/
theorem exists_noncentral_nonflat_fromBlocks_curvatureBackground {ι : Type*}
    [Fintype ι] [LinearOrder ι] (L : ℕ) [NeZero L] {a b : ι} (hab : a < b) :
    ∃ t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 0, 0] ≠
        !![0, 1; 0, 0] * (t₀ : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (∀ x y : Matrix (Fin 2) (Fin 2) ℂ, reTrace (Fin 2) (x * y) = reTrace (Fin 2) (y * x)) ∧
      ∀ β : Module.Basis (Fin 2 × Fin 2) ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
        β = Matrix.hermitianBasis →
      (∀ p q, reTrace (Fin 2) ((β p : Matrix (Fin 2) (Fin 2) ℂ) * β q) =
        if p = q then 1 else 0) ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → ∀ (K N : ℕ) [NeZero N],
        2 * stepFrameRadius ι L + ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₀⌉₊ + 2 ≤ N →
        ∀ θ, θ = MagneticKernel.intPhase (planeCurvature a b) →
        ∀ s : ℝ, s = 2 * Real.pi / (towerSize L N K : ℝ) →
        IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀ ∧
        (∀ c : ι → ℝ, plaquetteHolonomy (Pi.single · 1)
          (curvatureBackground L N K t₀ θ c s) ⟨0, a, b, hab⟩ ≠ 1) ∧
        ∀ (c : ι → ℝ) (o : List ι) (i k : ℕ), k ≤ K → i ≤ K - k →
          ∀ (v : ι → ZMod (towerSize L N i))
            (g : (ι → ZMod (towerSize L N K)) → unitary (Matrix (Fin 2) (Fin 2) ℂ)),
          g = (fun x ↦ selfAdjoint.expUnitary
            ((s * -θ (ZMod.torusLift (levelShift L N i K v)) (ZMod.torusLift x)) • t₀)) →
          ∀ Q, Q = Matrix.towerConstraint
            (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N (K - j))
            (gaussianStepMatrix β (curvatureBackground L N K t₀ θ c s)) k →
          ∀ S, S = Matrix.towerSlice
            (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N (K - j))
            (gaussianStepMatrix β (curvatureBackground L N K t₀ θ c s))
            (levelAxialSlice ι (Fin 2 × Fin 2) L N K o k 0)
            (fun j ↦ levelAxialSlice ι (Fin 2 × Fin 2) L N K o k (j + 1)) k →
          ∀ P₀, P₀ = LinearMap.toMatrix (levelBasis β (K - 0)) (levelBasis β (K - 0))
            (frameConjInv (levelGaugeN (Matrix (Fin 2) (Fin 2) ℂ) L N K g (K - 0))).toLinearMap →
          ∀ P₁, P₁ = LinearMap.toMatrix (levelBasis β (K - k)) (levelBasis β (K - k))
            (frameConjInv (levelGaugeN (Matrix (Fin 2) (Fin 2) ℂ) L N K g (K - k))).toLinearMap →
          P₀.transpose * P₀ = 1 ∧ P₁.transpose * P₁ = 1 ∧
            (Matrix.fromBlocks (towerHessianMatrix β (reTrace (Fin 2)) Finset.univ
                (curvatureBackground L N K t₀ θ c s) k 0 + S.transpose * S)
              Q.transpose (-Q) 0).submatrix
              (Equiv.sumCongr
                ((linkTranslate (levelShift L N i (K - 0) v)).prodCongr
                  (Equiv.refl (Fin 2 × Fin 2)))
                ((linkTranslate (levelShift L N i (K - k) v)).prodCongr
                  (Equiv.refl (Fin 2 × Fin 2))))
              (Equiv.sumCongr
                ((linkTranslate (levelShift L N i (K - 0) v)).prodCongr
                  (Equiv.refl (Fin 2 × Fin 2)))
                ((linkTranslate (levelShift L N i (K - k) v)).prodCongr
                  (Equiv.refl (Fin 2 × Fin 2)))) =
            (Matrix.fromBlocks P₀ 0 0 P₁).transpose *
              Matrix.fromBlocks (towerHessianMatrix β (reTrace (Fin 2)) Finset.univ
                (curvatureBackground L N K t₀ θ c s) k 0 + S.transpose * S)
                Q.transpose (-Q) 0 *
              Matrix.fromBlocks P₀ 0 0 P₁ := by
  obtain ⟨t₀, hnc, H⟩ := exists_noncentral_nonflat_towerLagrangian_curvatureBackground L hab
  refine ⟨t₀, hnc, reTrace_mul_comm, fun β hβ ↦ ?_⟩
  subst hβ
  refine ⟨reTrace_hermitianBasis_mul (Fin 2), fun {κ₀} hκ₀ K N _ hN θ hθ s hs ↦ ?_⟩
  have h := H hκ₀ K N hN θ hθ s hs
  exact ⟨h.2.1, h.2.2.2.2.2.1, fun c o i k hk hi v ↦
    fromBlocks_towerHessianMatrix_add_curvatureBackground_submatrix reTrace_mul_comm
      (reTrace_hermitianBasis_mul (Fin 2)) o h.2.1 c hk hi v⟩

/-- **The flux quantized nonflat backgrounds of curvature `2π / M²` are not link quantized**: on
a torus of side `M ≥ 2` the form `s θ` with `s = 2π / M²` and `θ` the Landau gauge of the plane
`(a, b)` (the backgrounds of `exists_nonflat_curvatureBackground`, `M = L^K N`, `t₀ = 1`) is not
link quantized along the generator `1`: `s θ(M e_a, e_b) = 2π / M` is not a period of
`r ↦ exp (i r)` (`intPhase_single_single`, `selfAdjoint.expUnitary_smul_one_ne_one`). -/
theorem not_isLinkQuantizedAlong_two_pi_div_sq_smul_intPhase_planeCurvature {ι A : Type*}
    [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Nontrivial A] {M : ℕ} (hM : 2 ≤ M) {a b : ι} :
    ¬ IsLinkQuantizedAlong M
      ((2 * Real.pi / (M : ℝ) ^ 2) • MagneticKernel.intPhase (planeCurvature a b))
      (1 : selfAdjoint A) := by
  intro h
  have h1 := (h (Pi.single a 1) (Pi.single b 1)).1
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have e : ((2 * Real.pi / (M : ℝ) ^ 2) • MagneticKernel.intPhase (planeCurvature a b))
      ((M : ℤ) • Pi.single a 1) (Pi.single b 1) = 2 * Real.pi / M := by
    rw [AddMonoidHom.smul_apply, map_zsmul, AddMonoidHom.smul_apply, AddMonoidHom.zsmul_apply,
      intPhase_single_single]
    simp only [planeCurvature, and_self, ite_true, smul_eq_mul, zsmul_eq_mul, Int.cast_natCast,
      mul_one]
    field_simp
  rw [e] at h1
  refine selfAdjoint.expUnitary_smul_one_ne_one (A := A) ?_ ?_ h1
  · positivity
  · rw [abs_of_pos (by positivity)]
    rw [div_lt_iff₀ hM0]
    have h2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith [Real.pi_pos]

/-- **The frames of the magnetic translations of the link quantized backgrounds are not
central**: on `Matrix (Fin 2) (Fin 2) ℂ` with `t₀ = diag (1, -1)`, for every tower with `N ≥ 3`
(in particular every `N ≥ N₀(K)`), the frame `g_u(x) = exp (-i s θ(ũ, x̃) t₀)` of the magnetic
translation by `u = e₀` at `x = e₁` of the background of curvature `s = 2π / (L^K N)` in the
plane `(0, 1)` of `ι = Fin 2` does not commute with the matrix unit `E₀₁`: at the generator
`diag (1, -1)`, `ι = Fin 2` and the plane `(0, 1)` the magnetic translations are not the plain
translations. It is stated at these data and is not tied to the generator of
`exists_noncentral_nonflat_towerLagrangian_curvatureBackground`, which that statement keeps
existential
(`Matrix.coe_expUnitary_smul_of_coe_eq_diagonal`, `Complex.exp_inj_of_neg_pi_lt_of_le_pi`). -/
theorem coe_expUnitary_smul_neg_intPhase_mul_ne_mul_of_three_le (L N K : ℕ) [NeZero L]
    [NeZero N] (hN : 3 ≤ N) {t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)}
    (ht : (t₀ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal fun k : Fin 2 ↦ (((![(1 : ℤ), -1] k : ℤ) : ℝ) : ℂ)) :
    ((selfAdjoint.expUnitary ((2 * Real.pi / (towerSize L N K : ℝ) *
        -MagneticKernel.intPhase (planeCurvature (0 : Fin 2) 1)
          (ZMod.torusLift (Pi.single 0 1 : Fin 2 → ZMod (towerSize L N K)))
          (ZMod.torusLift (Pi.single 1 1 : Fin 2 → ZMod (towerSize L N K)))) • t₀) :
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 0, 0] ≠
      !![0, 1; 0, 0] * ((selfAdjoint.expUnitary ((2 * Real.pi / (towerSize L N K : ℝ) *
        -MagneticKernel.intPhase (planeCurvature (0 : Fin 2) 1)
          (ZMod.torusLift (Pi.single 0 1 : Fin 2 → ZMod (towerSize L N K)))
          (ZMod.torusLift (Pi.single 1 1 : Fin 2 → ZMod (towerSize L N K)))) • t₀) :
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hMN : N ≤ towerSize L N K := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) K)
  have hM1 : towerSize L N K ≠ 1 := by omega
  have hM3 : (3 : ℝ) ≤ (towerSize L N K : ℝ) := by exact_mod_cast hN.trans hMN
  have hM : (0 : ℝ) < (towerSize L N K : ℝ) := by linarith
  have h1 : ∀ i : Fin 2,
      ZMod.torusLift (Pi.single i 1 : Fin 2 → ZMod (towerSize L N K)) = Pi.single i 1 := by
    intro i
    funext j
    rw [ZMod.torusLift_apply]
    by_cases hij : j = i
    · subst hij
      simp only [Pi.single_eq_same, ZMod.val_one'' hM1, Nat.cast_one]
    · simp [hij]
  rw [h1, h1, intPhase_single_single]
  have hp : planeCurvature (0 : Fin 2) 1 0 1 = 1 := by simp [planeCurvature]
  rw [hp, Matrix.coe_expUnitary_smul_of_coe_eq_diagonal
    (d := fun k : Fin 2 ↦ ((![(1 : ℤ), -1] k : ℤ) : ℝ)) ht]
  intro h
  have h01 := congrFun (congrFun h 0) 1
  have hE : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 1 := rfl
  have hv0 : ((![(1 : ℤ), -1] 0 : ℤ) : ℝ) = 1 := by simp
  have hv1 : ((![(1 : ℤ), -1] 1 : ℤ) : ℝ) = -1 := by simp
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, hE, mul_one, one_mul, hv0, hv1] at h01
  have hs0 : 0 < 2 * Real.pi / (towerSize L N K : ℝ) := div_pos (by positivity) hM
  have hsπ : 2 * Real.pi / (towerSize L N K : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hM]
    nlinarith [Real.pi_pos]
  have hxy := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by simp; linarith) (by simp; linarith)
    (by simp; linarith) (by simp; linarith) h01
  have him := congrArg Complex.im hxy
  simp at him
  linarith

/-- **Joint example of the hypotheses of the charge sector statements**: on
`Matrix (Fin 2) (Fin 2) ℂ` with the cyclic functional `re tr` and the basis
`Matrix.hermitianBasis`, orthonormal for `re tr`, there are a self-adjoint `t₀` and a real
vector `d` with `t₀ = diag d` and the nonzero charge `d 0 - d 1 = 2` such that, for every
`κ₀ > 0`, every depth `K` and every `N ≥ 2 R + ⌈2π ‖t₀‖ L^K / κ₀⌉ + 2`, the form `s θ` of
curvature `s = 2π / (L^K N)` in the plane `(a, b)` is link quantized along `t₀` on the finest
torus and the background has a plaquette holonomy `≠ 1`: the hypotheses of
`fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_submatrix` and of
`of_mul_map_transpose_toMatrix_frameConjInv_expUnitary_smul` on the algebra, the functional, the
basis, the generator and the background hold together (its conditions `k ≤ K`, `i ≤ K - k` hold
at `k = 0`, `i = 0`). The conclusions of those statements are not restated here. -/
theorem exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground {ι : Type*}
    [Fintype ι] [LinearOrder ι] (L : ℕ) [NeZero L] {a b : ι} (hab : a < b) :
    ∃ (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (d : Fin 2 → ℝ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun k ↦ (d k : ℂ)) ∧
      d 0 - d 1 = 2 ∧
      (∀ x y : Matrix (Fin 2) (Fin 2) ℂ, reTrace (Fin 2) (x * y) = reTrace (Fin 2) (y * x)) ∧
      (∀ p q : Fin 2 × Fin 2, reTrace (Fin 2)
        ((Matrix.hermitianBasis p : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.hermitianBasis q) =
          if p = q then 1 else 0) ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → ∀ (K N : ℕ) [NeZero N],
        2 * stepFrameRadius ι L + ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₀⌉₊ + 2 ≤ N →
        IsLinkQuantizedAlong (towerSize L N K) ((2 * Real.pi / (towerSize L N K : ℝ)) •
          MagneticKernel.intPhase (planeCurvature a b)) t₀ ∧
        ∀ c : ι → ℝ, plaquetteHolonomy (Pi.single · 1)
          (curvatureBackground L N K t₀ (MagneticKernel.intPhase (planeCurvature a b)) c
            (2 * Real.pi / (towerSize L N K : ℝ))) ⟨0, a, b, hab⟩ ≠ 1 := by
  have hH : (Matrix.diagonal fun k : Fin 2 ↦ (((![(1 : ℤ), -1] k : ℤ) : ℝ) : ℂ)).IsHermitian := by
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    funext k
    simp
  obtain ⟨t₀, ht⟩ : ∃ t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal fun k : Fin 2 ↦ (((![(1 : ℤ), -1] k : ℤ) : ℝ) : ℂ) := ⟨⟨_, hH⟩, rfl⟩
  have hper : selfAdjoint.expUnitary ((2 * Real.pi) • t₀) = 1 :=
    Matrix.expUnitary_two_pi_smul_eq_one_of_coe_eq_diagonal (d := ![(1 : ℤ), -1]) ht
  have hmin : ∀ r : ℝ, 0 < r → r < 2 * Real.pi → selfAdjoint.expUnitary (r • t₀) ≠ 1 := by
    intro r hr0 hr2 h
    obtain ⟨m, hm⟩ := (Matrix.expUnitary_smul_eq_one_iff_of_coe_eq_diagonal
      (d := fun k : Fin 2 ↦ ((![(1 : ℤ), -1] k : ℤ) : ℝ)) ht r).1 h 0
    have hm' : r = m * (2 * Real.pi) := by simpa using hm
    have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
    have hm0 : 0 < m := by
      by_contra hle
      have h1 : (m : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hle
      have h2 := mul_nonpos_of_nonpos_of_nonneg h1 h2π.le
      linarith
    have hm1 : m < 1 := by
      by_contra hge
      have h1 : (1 : ℝ) ≤ m := by exact_mod_cast not_lt.1 hge
      have h2 := mul_le_mul_of_nonneg_right h1 h2π.le
      linarith
    omega
  have hv0 : ((![(1 : ℤ), -1] 0 : ℤ) : ℝ) = 1 := by simp
  have hv1 : ((![(1 : ℤ), -1] 1 : ℤ) : ℝ) = -1 := by simp
  refine ⟨t₀, fun k : Fin 2 ↦ ((![(1 : ℤ), -1] k : ℤ) : ℝ), ht, ?_, reTrace_mul_comm,
    reTrace_hermitianBasis_mul (Fin 2), fun {κ₀} hκ₀ K N _ hN ↦ ?_⟩
  · change ((![(1 : ℤ), -1] 0 : ℤ) : ℝ) - ((![(1 : ℤ), -1] 1 : ℤ) : ℝ) = 2
    rw [hv0, hv1]
    norm_num
  · have hw := nonflat_isLinkQuantizedAlong_curvatureBackground L hab hper hmin hκ₀ K N hN
    exact ⟨hw.2.1, hw.2.2.2.2.2⟩

/-- **A nonflat background of the cover comparison**: at the nonflat link quantized constant
curvature background of `exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground`
(`t₀ = diag d`, `d 0 - d 1 = 2`, flux `s = 2π / L^K N` along the plane `(a, b)`, nonflat plaquette
at the origin), the premise of `lineField_torusCurvatureField_torusReduce` holds, so for every
multiple `m N` of the side the background of side `m N` at the same flux is the pullback of the
background of side `N` along the reduction of the finest tori. -/
theorem exists_diagonal_nonflat_curvatureBackground_torusReduce {ι : Type*} [Fintype ι]
    [LinearOrder ι] (L : ℕ) [NeZero L] {a b : ι} (hab : a < b) :
    ∃ (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (d : Fin 2 → ℝ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun k ↦ (d k : ℂ)) ∧ d 0 - d 1 = 2 ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → ∀ (K N : ℕ) [NeZero N],
        2 * stepFrameRadius ι L + ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₀⌉₊ + 2 ≤ N →
        (∀ c : ι → ℝ, plaquetteHolonomy (Pi.single · 1)
          (curvatureBackground L N K t₀ (MagneticKernel.intPhase (planeCurvature a b)) c
            (2 * Real.pi / (towerSize L N K : ℝ))) ⟨0, a, b, hab⟩ ≠ 1) ∧
        ∀ (m : ℕ) [NeZero m] (c : ι → ℝ) (l : LatticeLink (ι → ZMod (towerSize L (m * N) K)) ι),
          curvatureBackground L (m * N) K t₀ (MagneticKernel.intPhase (planeCurvature a b)) c
              (2 * Real.pi / (towerSize L N K : ℝ)) l =
            curvatureBackground L N K t₀ (MagneticKernel.intPhase (planeCurvature a b)) c
              (2 * Real.pi / (towerSize L N K : ℝ))
              ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize (Dvd.intro_left m rfl) K) l.site,
                l.dir⟩ := by
  obtain ⟨t₀, d, ht, hd, -, -, h⟩ :=
    exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground L hab
  refine ⟨t₀, d, ht, hd, fun {κ₀} hκ₀ K N _ hN ↦ ⟨(h hκ₀ K N hN).2, fun m _ c l ↦ ?_⟩⟩
  simp only [curvatureBackground]
  exact (lineField_torusCurvatureField_torusReduce
    (towerSize_dvd_towerSize (Dvd.intro_left m rfl) K) (h hκ₀ K N hN).1
    ((2 * Real.pi / (towerSize L N K : ℝ)) • c) l).symm

/-- **Joint example of the regime premises of the linearised average under the cover**: at the
data of `exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground` (`t₀ = diag d`,
`d 0 - d 1 = 2`), for every radius `r > 0` there is `κ₀ > 0` such that for every depth `K`, every
`N ≥ N₀(K) = 2 R + ⌈2π ‖t₀‖ L^K / κ₀⌉ + 2` and every twist `c`, the nonflat link quantized
background `U` of curvature `s = 2π / (L^K N)` in the plane `(a, b)` has the loops of every level
within `r` of `1` (`TowerLoopsNear`), and for every multiple `m N` of the side, every level
`n < K` and every coarse link `c'` of the level `n` over `(ℤ/mN)^ι`: the reduced coarse side is at
least `2`; the level field of `n + 1` of the background of side `m N` at the same flux is the
pullback of that of `U`; the loops at the reduced link are within `r` of `1` (the premise of
`exists_stepAverageDeriv_comp_torusReduce_of_loops`); and the coordinate of `c'` at the
pulled-back level field is differentiable at `0` (the premise `hd` of
`stepAverageDeriv_comp_torusReduce` and `stepAverageDeriv_single_comp_torusReduce`). The radius
`r` is arbitrary, so the premises hold together for the radius of every statement that asks for
loops near `1` (`exists_towerLoopsNear_curvatureBackground`,
`exists_analyticAt_stepCoord_apply_of_loops`). -/
theorem exists_diagonal_nonflat_stepAverageDeriv_torusReduce {ι : Type*} [Fintype ι]
    [LinearOrder ι] (L : ℕ) [NeZero L] {a b : ι} (hab : a < b) :
    ∃ (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (d : Fin 2 → ℝ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun k ↦ (d k : ℂ)) ∧ d 0 - d 1 = 2 ∧
      ∀ {r : ℝ}, 0 < r → ∃ κ₀ > 0, ∀ (K N : ℕ) [NeZero N],
        2 * stepFrameRadius ι L + ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₀⌉₊ + 2 ≤ N →
        ∀ θ, θ = MagneticKernel.intPhase (planeCurvature a b) →
        ∀ s : ℝ, s = 2 * Real.pi / (towerSize L N K : ℝ) → ∀ c : ι → ℝ,
        ∀ U, U = curvatureBackground L N K t₀ θ c s →
        plaquetteHolonomy (Pi.single · 1) U ⟨0, a, b, hab⟩ ≠ 1 ∧
        TowerLoopsNear (Matrix (Fin 2) (Fin 2) ℂ) L N K r U ∧
        ∀ (m : ℕ) [NeZero m] (n : ℕ), n < K → 2 ≤ towerSize L N n ∧
          levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L (m * N) K
              (curvatureBackground L (m * N) K t₀ θ c s) (n + 1) =
            (fun l ↦ levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U (n + 1)
              ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize (Dvd.intro_left m rfl) (n + 1))
                l.site, l.dir⟩) ∧
          ∀ c' : LatticeLink (ι → ZMod (towerSize L (m * N) n)) ι,
            (∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1)
                (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U (n + 1))
                (torusBlockCenter L (towerSize L N n) (Abelian.torusReduce ι
                  (towerSize_dvd_towerSize (Dvd.intro_left m rfl) n) c'.site))
                (blockLoopWord L c'.dir t.2.1 t.2.2) : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
                  Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < r) ∧
            DifferentiableAt ℝ (fun Y ↦ stepCoord L (towerSize L (m * N) n)
              (fun l ↦ levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U (n + 1)
                ⟨Abelian.torusReduce ι (mul_dvd_mul_left L
                  (towerSize_dvd_towerSize (Dvd.intro_left m rfl) n)) l.site, l.dir⟩) Y c') 0 := by
  obtain ⟨t₀, d, ht, hd, -, -, hW⟩ :=
    exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground L hab
  refine ⟨t₀, d, ht, hd, fun {r} hr ↦ ?_⟩
  obtain ⟨ra, hra, Ha⟩ := exists_analyticAt_stepCoord_apply_of_loops (ι := ι)
    (A := Matrix (Fin 2) (Fin 2) ℂ) (L := L)
  have : Nonempty ι := ⟨a⟩
  obtain ⟨κ₁, hκ₁, H₁⟩ := exists_towerLoopsNear_curvatureBackground (ι := ι)
    (A := Matrix (Fin 2) (Fin 2) ℂ) L hr
  obtain ⟨κ₂, hκ₂, H₂⟩ := exists_towerLoopsNear_curvatureBackground (ι := ι)
    (A := Matrix (Fin 2) (Fin 2) ℂ) L hra
  have hκ₀ : 0 < min κ₁ κ₂ := lt_min hκ₁ hκ₂
  refine ⟨min κ₁ κ₂, hκ₀, fun K N _ hN θ hθ s hs c U hU ↦ ?_⟩
  have hq := (hW hκ₀ K N hN).1
  rw [← hθ, ← hs] at hq
  have hN2 : 2 ≤ N := by omega
  have hΘ : ∀ μ ν : ι,
      |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ 1 := by
    intro μ ν
    rw [hθ, intPhase_single_single, intPhase_single_single]
    simp only [planeCurvature]
    split_ifs <;> norm_num
  have hκ : |s| * 1 * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ min κ₁ κ₂ := by
    have hLK : (0 : ℝ) < (L : ℝ) ^ K := pow_pos (by exact_mod_cast NeZero.pos L) K
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hs0 : 0 < s := by
      rw [hs]
      exact div_pos Real.two_pi_pos (by exact_mod_cast NeZero.pos (towerSize L N K))
    rw [abs_of_pos hs0, mul_one, hs, towerSize_eq]
    have e : 2 * Real.pi / (((L ^ K * N : ℕ) : ℝ)) * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 =
        2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / (N : ℝ) := by
      push_cast
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_eq_div_iff (mul_pos hLK hN0).ne' hN0.ne']
      ring
    rw [e]
    have hceil : 2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / min κ₁ κ₂ ≤ N := by
      have h1 := Nat.le_ceil (2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / min κ₁ κ₂)
      have h' : (⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / min κ₁ κ₂⌉₊ : ℝ) ≤ N := by
        exact_mod_cast (by omega : ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / min κ₁ κ₂⌉₊ ≤ N)
      linarith
    rw [div_le_iff₀ hN0]
    rw [div_le_iff₀ hκ₀] at hceil
    linarith
  have hL₁ : TowerLoopsNear (Matrix (Fin 2) (Fin 2) ℂ) L N K r U := by
    rw [hU]
    exact H₁ N K t₀ θ c s 1 hq.isFluxQuantizedAlong hΘ (hκ.trans (min_le_left _ _))
  have hL₂ : TowerLoopsNear (Matrix (Fin 2) (Fin 2) ℂ) L N K ra U := by
    rw [hU]
    exact H₂ N K t₀ θ c s 1 hq.isFluxQuantizedAlong hΘ (hκ.trans (min_le_right _ _))
  refine ⟨?_, hL₁, fun m _ n hn ↦ ⟨?_, ?_, fun c' ↦ ⟨fun t ht ↦ hL₁ n hn
    ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize (Dvd.intro_left m rfl) n) c'.site, c'.dir⟩
    t ht, ?_⟩⟩⟩
  · rw [hU, hθ, hs]
    exact (hW hκ₀ K N hN).2 c
  · rw [towerSize_eq]
    exact hN2.trans (Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) n))
  · have hb : curvatureBackground L (m * N) K t₀ θ c s = fun l ↦ U
        ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize (Dvd.intro_left m rfl) K) l.site,
          l.dir⟩ := by
      funext l
      rw [hU]
      simp only [curvatureBackground]
      exact (lineField_torusCurvatureField_torusReduce
        (towerSize_dvd_towerSize (Dvd.intro_left m rfl) K) hq (s • c) l).symm
    rw [hb]
    exact levelFieldN_comp_torusReduce (Dvd.intro_left m rfl) U (n + 1)
  · refine (Ha (fun l ↦ levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U (n + 1)
        ⟨Abelian.torusReduce ι (mul_dvd_mul_left L
          (towerSize_dvd_towerSize (Dvd.intro_left m rfl) n)) l.site, l.dir⟩) c'
      fun t ht ↦ ?_).differentiableAt
    have e1 := pathHolonomy_comp_map (Abelian.torusReduce ι
      (mul_dvd_mul_left L (towerSize_dvd_towerSize (Dvd.intro_left m rfl) n)))
      (Abelian.torusReduce_single _) (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) L N K U (n + 1))
      (torusBlockCenter L (towerSize L (m * N) n) c'.site) (blockLoopWord L c'.dir t.2.1 t.2.2)
    rw [Abelian.torusReduce_torusBlockCenter
      (towerSize_dvd_towerSize (Dvd.intro_left m rfl) n)] at e1
    exact (congrArg (fun z : unitary (Matrix (Fin 2) (Fin 2) ℂ) ↦
      ‖(z : Matrix (Fin 2) (Fin 2) ℂ) - 1‖) e1).trans_lt (hL₂ n hn
      ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize (Dvd.intro_left m rfl) n) c'.site, c'.dir⟩
      t ht)

/-- **The regime-dependent premises of
`exists_mapDomain_valMinAbs_blockChart_torusReduce_uniform` at nonflat data**: at
the data of `exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground` (`t₀ = diag d`,
`d 0 - d 1 = 2`), for every radius `r > 0` there is `κ₀ > 0` such that for every depth `K`, every
`N ≥ 3` with `N ≥ N₀(K) = 2 R + ⌈2π ‖t₀‖ L^K / κ₀⌉ + 2` and every twist `c`, the nonflat
background `U` of curvature `s = 2π / (L^K N)` in the plane `(a, b)` has the loops of every level
within `r` of `1`, the sides `L^{K-k} N` of the levels are at least `3`, the phase forms
`-((d j - d k) s θ).flip` of every charge are quantized on the finest torus, and for every
multiple `m N` the background of side `m N` at the same flux is the pullback of `U`: the
regime-dependent premises (loops near `1`, quantization) hold together at nonflat data. Their
composition with the theorem, whose radius does not depend on the flux, is
`exists_diagonal_nonflat_mapDomain_valMinAbs_blockChart_eq`. -/
theorem exists_diagonal_nonflat_mapDomain_valMinAbs_torusReduce {ι : Type*} [Fintype ι]
    [LinearOrder ι] (L : ℕ) [NeZero L] {a b : ι} (hab : a < b) :
    ∃ (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (d : Fin 2 → ℝ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun k ↦ (d k : ℂ)) ∧ d 0 - d 1 = 2 ∧
      ∀ {r : ℝ}, 0 < r → ∃ κ₀ > 0, ∀ (K N : ℕ) [NeZero N], 3 ≤ N →
        2 * stepFrameRadius ι L + ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₀⌉₊ + 2 ≤ N →
        ∀ θ, θ = MagneticKernel.intPhase (planeCurvature a b) →
        ∀ s : ℝ, s = 2 * Real.pi / (towerSize L N K : ℝ) → ∀ c : ι → ℝ,
        ∀ U, U = curvatureBackground L N K t₀ θ c s →
        plaquetteHolonomy (Pi.single · 1) U ⟨0, a, b, hab⟩ ≠ 1 ∧
        TowerLoopsNear (Matrix (Fin 2) (Fin 2) ℂ) L N K r U ∧
        (∀ k ≤ K, 3 ≤ towerSize L N (K - k)) ∧
        (∀ p₀ : Fin 2 × Fin 2, MagneticKernel.IsTorusQuantized (towerSize L N K)
          (-((d p₀.1 - d p₀.2) • (s • θ)).flip)) ∧
        ∀ (m : ℕ) [NeZero m], curvatureBackground L (m * N) K t₀ θ c s = fun l ↦
          U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize (Dvd.intro_left m rfl) K) l.site,
            l.dir⟩ := by
  obtain ⟨t₀, d, ht, hd, -, -, hW⟩ :=
    exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground L hab
  refine ⟨t₀, d, ht, hd, fun {r} hr ↦ ?_⟩
  have : Nonempty ι := ⟨a⟩
  obtain ⟨κ₁, hκ₁, H₁⟩ := exists_towerLoopsNear_curvatureBackground (ι := ι)
    (A := Matrix (Fin 2) (Fin 2) ℂ) L hr
  refine ⟨κ₁, hκ₁, fun K N _ hN3 hN θ hθ s hs c U hU ↦ ?_⟩
  have hq := (hW hκ₁ K N hN).1
  rw [← hθ, ← hs] at hq
  have hΘ : ∀ μ ν : ι,
      |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ 1 := by
    intro μ ν
    rw [hθ, intPhase_single_single, intPhase_single_single]
    simp only [planeCurvature]
    split_ifs <;> norm_num
  have hκ : |s| * 1 * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₁ := by
    have hLK : (0 : ℝ) < (L : ℝ) ^ K := pow_pos (by exact_mod_cast NeZero.pos L) K
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hs0 : 0 < s := by
      rw [hs]
      exact div_pos Real.two_pi_pos (by exact_mod_cast NeZero.pos (towerSize L N K))
    rw [abs_of_pos hs0, mul_one, hs, towerSize_eq]
    have e : 2 * Real.pi / (((L ^ K * N : ℕ) : ℝ)) * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 =
        2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / (N : ℝ) := by
      push_cast
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_eq_div_iff (mul_pos hLK hN0).ne' hN0.ne']
      ring
    rw [e]
    have hceil : 2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₁ ≤ N := by
      have h1 := Nat.le_ceil (2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₁)
      have h' : (⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₁⌉₊ : ℝ) ≤ N := by
        exact_mod_cast (by omega : ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₁⌉₊ ≤ N)
      linarith
    rw [div_le_iff₀ hN0]
    rw [div_le_iff₀ hκ₁] at hceil
    linarith
  refine ⟨?_, ?_, fun k _ ↦ ?_, fun p₀ ↦ ?_, fun m _ ↦ ?_⟩
  · rw [hU, hθ, hs]
    exact (hW hκ₁ K N hN).2 c
  · rw [hU]
    exact H₁ N K t₀ θ c s 1 hq.isFluxQuantizedAlong hΘ hκ
  · rw [towerSize_eq]
    exact hN3.trans (Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) _))
  · exact (isTorusQuantized_smul_of_isLinkQuantizedAlong ht hq p₀.1 p₀.2).neg_flip
  · funext l
    rw [hU]
    simp only [curvatureBackground]
    exact (lineField_torusCurvatureField_torusReduce
      (towerSize_dvd_towerSize (Dvd.intro_left m rfl) K) hq (s • c) l).symm

open scoped _root_.Matrix in
/-- **Joint example of (f2) at nonflat data**: at the data of
`exists_diagonal_nonflat_mapDomain_valMinAbs_torusReduce` (`t₀ = diag d`, `d 0 - d 1 = 2`,
`τ = re tr` cyclic, `hermitianBasis` orthonormal) there is `κ₀ > 0` such that for every depth `K`,
every `N ≥ 3` with `N ≥ N₀(K) = 2 R + ⌈2π ‖t₀‖ L^K / κ₀⌉ + 2` and every twist `c`, the nonflat
background `U` of curvature `s = 2π / (L^K N)` in the plane `(μ, ν)` has a plaquette holonomy `≠ 1`
and, for every multiple `m N` of the side, every `k ≤ K` and every pair `p₀`, the centred column of
the charge sector block at the background of side `m N` at the same flux equals the one at `U`: the
radius of `exists_mapDomain_valMinAbs_blockChart_torusReduce_uniform` is fixed first, `κ₀` is chosen
for it, and the premises of that theorem then hold together at every such `N`. -/
theorem exists_diagonal_nonflat_mapDomain_valMinAbs_blockChart_eq {ι : Type*} [Fintype ι]
    [LinearOrder ι] (L : ℕ) [NeZero L] {μ ν : ι} (hμν : μ < ν) (o : List ι) :
    ∃ (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (d : Fin 2 → ℝ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun k ↦ (d k : ℂ)) ∧ d 0 - d 1 = 2 ∧
      (∀ x y : Matrix (Fin 2) (Fin 2) ℂ, reTrace (Fin 2) (x * y) = reTrace (Fin 2) (y * x)) ∧
      (∀ p q : Fin 2 × Fin 2, reTrace (Fin 2)
        ((Matrix.hermitianBasis p : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.hermitianBasis q) =
          if p = q then 1 else 0) ∧
      ∃ κ₀ > 0, ∀ (K N : ℕ) [NeZero N], 3 ≤ N →
        2 * stepFrameRadius ι L + ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₀⌉₊ + 2 ≤ N →
        ∀ θ, θ = MagneticKernel.intPhase (planeCurvature μ ν) →
        ∀ s : ℝ, s = 2 * Real.pi / (towerSize L N K : ℝ) → ∀ c : ι → ℝ,
        ∀ U, U = curvatureBackground L N K t₀ θ c s →
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ, ν, hμν⟩ ≠ 1 ∧
        ∀ (m : ℕ) [NeZero m] {k : ℕ}, k ≤ K → ∀ p₀ : Fin 2 × Fin 2,
      ∀ Q₁, Q₁ = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N (K - j))
        (gaussianStepMatrix Matrix.hermitianBasis U) k →
      ∀ S₁, S₁ = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N (K - j))
        (gaussianStepMatrix Matrix.hermitianBasis U) (levelAxialSlice ι (Fin 2 × Fin 2) L N K o k 0)
        (fun j ↦ levelAxialSlice ι (Fin 2 × Fin 2) L N K o k (j + 1)) k →
      ∀ R₁, R₁ = Matrix.fromBlocks (towerHessianMatrix Matrix.hermitianBasis (reTrace (Fin 2))
        Finset.univ U k 0 + S₁ᵀ * S₁) Q₁ᵀ
        (-Q₁) 0 →
      ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 ×
        Fin 2))
        (y : levelCoordIndex ι (Fin 2 × Fin 2) L N (K - 0)) ↦
        if x.1 = y.1 then (Matrix.hermitianBasis y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else
          0) →
      ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 ×
        Fin 2))
        (y : levelCoordIndex ι (Fin 2 × Fin 2) L N (K - k)) ↦
        if x.1 = y.1 then (Matrix.hermitianBasis y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else
          0) →
      ∀ e₁ : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
      ∀ ρ₁, ρ₁ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
        Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
          (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N K (K - k) 0)) g.1) →
      ∀ x₁, x₁ = (fun α : (ι → ZMod (towerSize L N (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
        Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
            (Sum.inl (⟨fun a ↦ e₁ ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
              (α.1, f.1) a), f.2⟩, α.2.2.1) :
              LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2) ⊕
                LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2)))
          (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
      ∀ X₁, X₁ = (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
            ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d
              p₀.2})) ↦
          (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₁ α.2)
            (((L ^ k : ℕ) : ℤ) • ZMod.torusLift α.1))⁻¹ *
          (Matrix.fromBlocks E₀ 0 0 E₁ * R₁.map (algebraMap ℝ ℂ) *
            (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) (x₁ α) (x₁ β) *
          MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₁ β.2)
            (((L ^ k : ℕ) : ℤ) • ZMod.torusLift β.1)) →
      ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L (m * N) (K
        - j))
        (gaussianStepMatrix Matrix.hermitianBasis
          (curvatureBackground L (m * N) K t₀ θ c s)) k →
      ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L (m * N) (K - j))
        (gaussianStepMatrix Matrix.hermitianBasis
          (curvatureBackground L (m * N) K t₀ θ c s))
        (levelAxialSlice ι (Fin 2 × Fin 2) L (m * N) K o k 0) (fun j ↦ levelAxialSlice ι (Fin 2 ×
          Fin 2) L (m * N) K o k (j + 1)) k →
      ∀ R, R = Matrix.fromBlocks (towerHessianMatrix Matrix.hermitianBasis (reTrace (Fin 2))
        Finset.univ
          (curvatureBackground L (m * N) K t₀ θ c s) k 0 +
          Sᵀ * S) Qᵀ (-Q) 0 →
      ∀ F₀, F₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L (m * N) (K - 0))) ι × (Fin
        2 × Fin 2))
        (y : levelCoordIndex ι (Fin 2 × Fin 2) L (m * N) (K - 0)) ↦
        if x.1 = y.1 then (Matrix.hermitianBasis y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else
          0) →
      ∀ F₁, F₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L (m * N) (K - k))) ι × (Fin
        2 × Fin 2))
        (y : levelCoordIndex ι (Fin 2 × Fin 2) L (m * N) (K - k)) ↦
        if x.1 = y.1 then (Matrix.hermitianBasis y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else
          0) →
      ∀ e : ZMod (L ^ k * towerSize L (m * N) (K - k)) ≃+* ZMod (towerSize L (m * N) (K - 0)),
      ∀ ρ, ρ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
        Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
          (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L (m * N) K (K - k) 0)) g.1) →
      ∀ x, x = (fun α : (ι → ZMod (towerSize L (m * N) (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
        Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
            (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L (m * N) (K - k)) ι).symm
              (α.1, f.1) a), f.2⟩, α.2.2.1) :
              LatticeLink (ι → ZMod (towerSize L (m * N) (K - 0))) ι × (Fin 2 × Fin 2) ⊕
                LatticeLink (ι → ZMod (towerSize L (m * N) (K - k))) ι × (Fin 2 × Fin 2)))
          (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
      ∀ X, X = (Matrix.of fun (α β : (ι → ZMod (towerSize L (m * N) (K - k))) ×
            ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d
              p₀.2})) ↦
          (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ α.2)
            (((L ^ k : ℕ) : ℤ) • ZMod.torusLift α.1))⁻¹ *
          (Matrix.fromBlocks F₀ 0 0 F₁ * R.map (algebraMap ℝ ℂ) *
            (Matrix.fromBlocks F₀ 0 0 F₁)ᴴ) (x α) (x β) *
          MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ β.2)
            (((L ^ k : ℕ) : ℤ) • ZMod.torusLift β.1)) →
      Finsupp.mapDomain (fun (u : ι → ZMod (towerSize L (m * N) (K - k))) (a : ι) ↦ (u a).valMinAbs)
          (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X (u, i) (0, j)) =
        Finsupp.mapDomain (fun (u : ι → ZMod (towerSize L N (K - k))) (a : ι) ↦ (u a).valMinAbs)
          (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X₁ (u, i) (0, j)) := by
  obtain ⟨-, -, -, -, hτ, hb, -⟩ :=
    exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground L hμν
  obtain ⟨t₀, d, ht, hd, hW⟩ := exists_diagonal_nonflat_mapDomain_valMinAbs_torusReduce L hμν
  obtain ⟨r, hr, H⟩ := exists_mapDomain_valMinAbs_blockChart_torusReduce_uniform (L := L)
    (κ := Fin 2 × Fin 2) Matrix.hermitianBasis hτ o
  obtain ⟨κ₀, hκ₀, H₀⟩ := hW hr
  refine ⟨t₀, d, ht, hd, hτ, hb, κ₀, hκ₀, fun K N _ hN3 hN θ hθ s hs c U hU ↦ ?_⟩
  obtain ⟨hhol, hloops, hsides, hquant, hpull⟩ := H₀ K N hN3 hN θ hθ s hs c U hU
  refine ⟨hhol, fun m _ k hk p₀ Q₁ hQ₁ S₁ hS₁ R₁ hR₁ E₀ hE₀ E₁ hE₁ e₁ ρ₁ hρ₁ x₁ hx₁ X₁ hX₁
    Q hQ S hS R hR F₀ hF₀ F₁ hF₁ e ρ hρ x hx X hX ↦ ?_⟩
  rw [hpull m] at hQ hS hR
  exact H d θ s p₀ (Dvd.intro_left m rfl) U hloops hk (hsides k hk) (hquant p₀) Q₁ hQ₁ S₁ hS₁ R₁
    hR₁ E₀ hE₀ E₁ hE₁ e₁ ρ₁ hρ₁ x₁ hx₁ X₁ hX₁ Q hQ S hS R hR F₀ hF₀ F₁ hF₁ e ρ hρ x hx X hX

end Witness

/-! ### The conclusions of the charge sector statements at one generator -/

section WitnessCharges

open scoped _root_.Matrix Matrix.Norms.L2Operator

/-- **Joint example restating the conclusion of the per-sector covariance of the Hessian
block**: at the data of `exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground`
(`Matrix (Fin 2) (Fin 2) ℂ`, `re tr`, `Matrix.hermitianBasis`, `t₀ = diag d` with
`d 0 - d 1 = 2`, `N ≥ N₀(K)`), the background is nonflat and the block of `E H Eᴴ` on the pairs
of the charge `d 0 - d 1` of the pair `(0, 1)` is magnetically covariant for the form
`-((d 0 - d 1) s θ).flip`: the conclusion of
`isMagneticCovariant_of_mul_map_towerHessianMatrix_curvatureBackground` (`CurvatureTowerMagnetic`)
at every depth `m` and twist `c`. -/
theorem exists_diagonal_nonflat_isMagneticCovariant_curvatureBackground {ι : Type*} [Fintype ι]
    [LinearOrder ι] (L : ℕ) [NeZero L] {a b : ι}
    (hab : a < b) :
    ∃ (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (d : Fin 2 → ℝ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun k ↦ (d k : ℂ)) ∧ d 0 - d 1 = 2 ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → ∀ (K N : ℕ) [NeZero N],
        2 * stepFrameRadius ι L + ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₀⌉₊ + 2 ≤ N →
        ∀ θ, θ = MagneticKernel.intPhase (planeCurvature a b) →
        ∀ s : ℝ, s = 2 * Real.pi / (towerSize L N K : ℝ) →
        (∀ c : ι → ℝ, plaquetteHolonomy (Pi.single · 1)
          (curvatureBackground L N K t₀ θ c s) ⟨0, a, b, hab⟩ ≠ 1) ∧
        ∀ (c : ι → ℝ) (m : ℕ),
        ∀ H, H = towerHessianMatrix Matrix.hermitianBasis (reTrace (Fin 2)) Finset.univ
          (curvatureBackground L N K t₀ θ c s) m 0 →
        ∀ E, E = (Matrix.of fun
          (x : LatticeLink (ι → ZMod (towerSize L N K)) ι × (Fin 2 × Fin 2))
          (y : levelCoordIndex ι (Fin 2 × Fin 2) L N K) ↦
          if x.1 = y.1 then (Matrix.hermitianBasis y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2
          else 0) →
        MagneticKernel.IsMagneticCovariant (towerSize L N K) (-((d 0 - d 1) • (s • θ)).flip)
          (Matrix.of fun (x y : (ι → ZMod (towerSize L N K)) ×
              (ι × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d 0 - d 1})) ↦
            (E * H.map (algebraMap ℝ ℂ) * Eᴴ) (⟨x.1, x.2.1⟩, x.2.2.1)
              (⟨y.1, y.2.1⟩, y.2.2.1)) := by
  obtain ⟨t₀, d, ht, hd, hτ, hb, h⟩ :=
    exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground L hab
  refine ⟨t₀, d, ht, hd, fun {κ₀} hκ₀ K N _ hN θ hθ s hs ↦ ?_⟩
  subst hθ hs
  exact ⟨(h hκ₀ K N hN).2, fun c m ↦
    isMagneticCovariant_of_mul_map_towerHessianMatrix_curvatureBackground reTrace_mul_comm hb ht
      (h hκ₀ K N hN).1 c m ((0 : Fin 2), (1 : Fin 2))⟩

/-- **Joint example restating the conclusion of the twisted law of the saddle matrix in the
coordinates of the entries**: at the data of
`exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground`, the form `s θ` is link
quantized along `t₀` on the finest torus, the backgrounds are nonflat, and for every `k ≤ K`,
every level `i ≤ K - k` and every translation `v` of that level, the conclusion of
`fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_submatrix`
(`CurvatureTowerMagnetic`) holds. -/
theorem exists_diagonal_nonflat_fromBlocks_mul_map_curvatureBackground {ι : Type*} [Fintype ι]
    [LinearOrder ι] (L : ℕ) [NeZero L] {a b : ι}
    (hab : a < b) (o : List ι) :
    ∃ (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (d : Fin 2 → ℝ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun k ↦ (d k : ℂ)) ∧ d 0 - d 1 = 2 ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → ∀ (K N : ℕ) [NeZero N],
        2 * stepFrameRadius ι L + ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₀⌉₊ + 2 ≤ N →
        ∀ θ, θ = MagneticKernel.intPhase (planeCurvature a b) →
        ∀ s : ℝ, s = 2 * Real.pi / (towerSize L N K : ℝ) →
        IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀ ∧
        (∀ c : ι → ℝ, plaquetteHolonomy (Pi.single · 1)
          (curvatureBackground L N K t₀ θ c s) ⟨0, a, b, hab⟩ ≠ 1) ∧
        ∀ (c : ι → ℝ) {i k : ℕ}, k ≤ K → i ≤ K - k → ∀ v : ι → ZMod (towerSize L N i),
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N (K - j))
      (gaussianStepMatrix Matrix.hermitianBasis (curvatureBackground L N K t₀ θ c s)) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N (K - j))
      (gaussianStepMatrix Matrix.hermitianBasis (curvatureBackground L N K t₀ θ c s))
      (levelAxialSlice ι (Fin 2 × Fin 2) L N K o k 0)
      (fun j ↦ levelAxialSlice ι (Fin 2 × Fin 2) L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix Matrix.hermitianBasis (reTrace (Fin 2))
      Finset.univ (curvatureBackground L N K t₀ θ c s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun
      (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2))
      (y : levelCoordIndex ι (Fin 2 × Fin 2) L N (K - 0)) ↦
      if x.1 = y.1 then (Matrix.hermitianBasis y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2
      else 0) →
    ∀ E₁, E₁ = (Matrix.of fun
      (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2))
      (y : levelCoordIndex ι (Fin 2 × Fin 2) L N (K - k)) ↦
      if x.1 = y.1 then (Matrix.hermitianBasis y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2
      else 0) →
    ∀ w₀, w₀ = (fun x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2) ↦
      Complex.exp (Complex.I * ((s * -θ (ZMod.torusLift (levelShift L N i K v))
        (ZMod.torusLift (levelEmbedN L N K (K - 0) x.1.site)) *
          (d x.2.1 - d x.2.2) : ℝ) : ℂ))) →
    ∀ w₁, w₁ = (fun x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2) ↦
      Complex.exp (Complex.I * ((s * -θ (ZMod.torusLift (levelShift L N i K v))
        (ZMod.torusLift (levelEmbedN L N K (K - k) x.1.site)) *
          (d x.2.1 - d x.2.2) : ℝ) : ℂ))) →
    Matrix.fromBlocks E₀ 0 0 E₁ * (R.submatrix
        (Equiv.sumCongr ((linkTranslate (levelShift L N i (K - 0) v)).prodCongr
            (Equiv.refl (Fin 2 × Fin 2)))
          ((linkTranslate (levelShift L N i (K - k) v)).prodCongr (Equiv.refl (Fin 2 × Fin 2))))
        (Equiv.sumCongr ((linkTranslate (levelShift L N i (K - 0) v)).prodCongr
            (Equiv.refl (Fin 2 × Fin 2)))
          ((linkTranslate (levelShift L N i (K - k) v)).prodCongr
            (Equiv.refl (Fin 2 × Fin 2))))).map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ =
      Matrix.fromBlocks (Matrix.diagonal w₀) 0 0 (Matrix.diagonal w₁) *
        (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) *
        (Matrix.fromBlocks (Matrix.diagonal w₀) 0 0 (Matrix.diagonal w₁))ᴴ := by
  obtain ⟨t₀, d, ht, hd, hτ, hb, h⟩ :=
    exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground L hab
  refine ⟨t₀, d, ht, hd, fun {κ₀} hκ₀ K N _ hN θ hθ s hs ↦ ?_⟩
  subst hθ hs
  exact ⟨(h hκ₀ K N hN).1, (h hκ₀ K N hN).2, fun c i k hk hi v ↦
    fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_submatrix reTrace_mul_comm
      hb o ht (h hκ₀ K N hN).1 c hk hi v⟩

/-- **Joint example restating the conclusions of the charge sector statements of the saddle
matrix**: at the data of `exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground`
(`Matrix (Fin 2) (Fin 2) ℂ`, `re tr`, `Matrix.hermitianBasis`, `t₀ = diag d` with
`d 0 - d 1 = 2`, `N ≥ N₀(K)`, nonflat backgrounds), for every twist `c`, every list `o` and
every `k ≤ K`, the entries of `E Σ Eᴴ` between different charges vanish
(`fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_eq_zero`) and `det Σ` is the
product over the charges of the determinants of the diagonal blocks of `E Σ Eᴴ`
(`det_fromBlocks_towerHessianMatrix_add_curvatureBackground`). Since `d 0 - d 1 = 2`, the pairs
`(0, 1)`, `(1, 0)`, `(0, 0)` carry the different charges `2`, `-2`, `0`. The determinant is
stated for every decidable equality on the sum of the two index types of the entry
coordinates. -/
theorem exists_diagonal_nonflat_det_fromBlocks_curvatureBackground {ι : Type*} [Fintype ι]
    [LinearOrder ι] (L : ℕ) [NeZero L] {a b : ι} (hab : a < b) :
    ∃ (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (d : Fin 2 → ℝ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun k ↦ (d k : ℂ)) ∧ d 0 - d 1 = 2 ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → ∀ (K N : ℕ) [NeZero N],
        2 * stepFrameRadius ι L + ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₀⌉₊ + 2 ≤ N →
        ∀ θ, θ = MagneticKernel.intPhase (planeCurvature a b) →
        ∀ s : ℝ, s = 2 * Real.pi / (towerSize L N K : ℝ) →
        IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀ ∧
        (∀ c : ι → ℝ, plaquetteHolonomy (Pi.single · 1)
          (curvatureBackground L N K t₀ θ c s) ⟨0, a, b, hab⟩ ≠ 1) ∧
        ∀ (c : ι → ℝ) (o : List ι) {k : ℕ}, k ≤ K →
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N (K - j))
      (gaussianStepMatrix Matrix.hermitianBasis (curvatureBackground L N K t₀ θ c s)) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N (K - j))
      (gaussianStepMatrix Matrix.hermitianBasis (curvatureBackground L N K t₀ θ c s))
      (levelAxialSlice ι (Fin 2 × Fin 2) L N K o k 0)
      (fun j ↦ levelAxialSlice ι (Fin 2 × Fin 2) L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix Matrix.hermitianBasis (reTrace (Fin 2))
      Finset.univ (curvatureBackground L N K t₀ θ c s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun
      (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2))
      (y : levelCoordIndex ι (Fin 2 × Fin 2) L N (K - 0)) ↦
      if x.1 = y.1 then (Matrix.hermitianBasis y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2
      else 0) →
    ∀ E₁, E₁ = (Matrix.of fun
      (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2))
      (y : levelCoordIndex ι (Fin 2 × Fin 2) L N (K - k)) ↦
      if x.1 = y.1 then (Matrix.hermitianBasis y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2
      else 0) →
    ∀ q, q = Sum.elim
      (fun x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2) ↦
        d x.2.1 - d x.2.2)
      (fun x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2) ↦
        d x.2.1 - d x.2.2) →
    ∀ [DecidableEq (LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2) ⊕
      LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2))],
    (∀ α β, q α ≠ q β →
      (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) * (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ)
        α β = 0) ∧
    (R.det : ℂ) = ∏ a ∈ Finset.univ.image q,
      ((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q a).det := by
  obtain ⟨t₀, d, ht, hd, hτ, hb, h⟩ :=
    exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground L hab
  refine ⟨t₀, d, ht, hd, fun {κ₀} hκ₀ K N _ hN θ hθ s hs ↦ ?_⟩
  subst hθ hs
  refine ⟨(h hκ₀ K N hN).1, (h hκ₀ K N hN).2,
    fun c o k hk Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq _ ↦ ⟨?_, ?_⟩⟩
  · exact fromBlocks_mul_map_towerHessianMatrix_add_curvatureBackground_eq_zero hτ hb o ht _ c _
      hk Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq
  · have key := det_fromBlocks_towerHessianMatrix_add_curvatureBackground
      (τ := reTrace (Fin 2)) (fun x ↦ reTrace_apply x) hb o ht _ c _ hk Q hQ S hS R hR E₀ hE₀ E₁
      hE₁ q hq
    convert key using 3

/-- **Joint example restating the conclusion of the magnetic covariance of the charge sector
blocks of the saddle matrix**: at the data of
`exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground` (`Matrix (Fin 2) (Fin 2) ℂ`,
`re tr`, `Matrix.hermitianBasis`, `t₀ = diag d` with `d 0 - d 1 = 2`, `N ≥ N₀(K)`, link quantized
nonflat backgrounds), for every `k ≤ K` a ring isomorphism
`ℤ/(L^k L^{K-k} N) ≅ ℤ/(L^K N)` exists (`ZMod.ringEquivCongr`), and for every such isomorphism
the conclusion of `isMagneticCovariant_blockChart_fromBlocks_curvatureBackground`
(`CurvatureTowerMagnetic`) holds at the pair `(0, 1)` of charge `2`. -/
theorem exists_diagonal_nonflat_isMagneticCovariant_blockChart {ι : Type*}
    [Fintype ι] [LinearOrder ι] (L : ℕ) [NeZero L] {a b : ι} (hab : a < b) :
    ∃ (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (d : Fin 2 → ℝ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun k ↦ (d k : ℂ)) ∧ d 0 - d 1 = 2 ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → ∀ (K N : ℕ) [NeZero N],
        2 * stepFrameRadius ι L + ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₀⌉₊ + 2 ≤ N →
        ∀ θ, θ = MagneticKernel.intPhase (planeCurvature a b) →
        ∀ s : ℝ, s = 2 * Real.pi / (towerSize L N K : ℝ) →
        (∀ c : ι → ℝ, plaquetteHolonomy (Pi.single · 1)
          (curvatureBackground L N K t₀ θ c s) ⟨0, a, b, hab⟩ ≠ 1) ∧
        ∀ (c : ι → ℝ) (o : List ι) {k : ℕ}, k ≤ K →
    Nonempty (ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0))) ∧
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N (K - j))
      (gaussianStepMatrix Matrix.hermitianBasis (curvatureBackground L N K t₀ θ c s)) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N (K - j))
      (gaussianStepMatrix Matrix.hermitianBasis (curvatureBackground L N K t₀ θ c s))
      (levelAxialSlice ι (Fin 2 × Fin 2) L N K o k 0)
      (fun j ↦ levelAxialSlice ι (Fin 2 × Fin 2) L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix Matrix.hermitianBasis (reTrace (Fin 2))
      Finset.univ (curvatureBackground L N K t₀ θ c s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun
      (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2))
      (y : levelCoordIndex ι (Fin 2 × Fin 2) L N (K - 0)) ↦
      if x.1 = y.1 then (Matrix.hermitianBasis y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2
      else 0) →
    ∀ E₁, E₁ = (Matrix.of fun
      (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2))
      (y : levelCoordIndex ι (Fin 2 × Fin 2) L N (K - k)) ↦
      if x.1 = y.1 then (Matrix.hermitianBasis y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2
      else 0) →
    ∀ e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
    ∀ ρ, ρ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d 0 - d 1} ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
        (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N K (K - k) 0)) g.1) →
    ∀ x, x = (fun α : (ι → ZMod (towerSize L N (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d 0 - d 1}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2) ⊕
              LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    MagneticKernel.IsMagneticCovariant (towerSize L N (K - k))
      ((((L ^ k : ℕ) : ℝ) ^ 2) • -((d 0 - d 1) • (s • θ)).flip)
      (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d 0 - d 1})) ↦
        (MagneticKernel.phase (-((d 0 - d 1) • (s • θ)).flip) (ρ α.2)
          (((L ^ k : ℕ) : ℤ) • ZMod.torusLift α.1))⁻¹ *
        (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) * (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ)
          (x α) (x β) *
        MagneticKernel.phase (-((d 0 - d 1) • (s • θ)).flip) (ρ β.2)
          (((L ^ k : ℕ) : ℤ) • ZMod.torusLift β.1)) := by
  obtain ⟨t₀, d, ht, hd, hτ, hb, h⟩ :=
    exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground L hab
  refine ⟨t₀, d, ht, hd, fun {κ₀} hκ₀ K N _ hN θ hθ s hs ↦ ?_⟩
  subst hθ hs
  refine ⟨(h hκ₀ K N hN).2, fun c o k hk ↦ ⟨⟨ZMod.ringEquivCongr ?_⟩, ?_⟩⟩
  · rw [towerSize_eq, towerSize_eq, Nat.sub_zero, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
  · exact isMagneticCovariant_blockChart_fromBlocks_curvatureBackground hτ hb o ht
      (h hκ₀ K N hN).1 c hk ((0 : Fin 2), (1 : Fin 2))

/-- **Joint example restating the conclusions of the determinant of a charge sector block
reduced to one cell**: at the data of
`exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground` (`Matrix (Fin 2) (Fin 2) ℂ`,
`re tr`, `Matrix.hermitianBasis`, `t₀ = diag d` with `d 0 - d 1 = 2`, `N ≥ N₀(K)`), the form
`s θ` is link quantized along `t₀` on the finest torus, the backgrounds are nonflat, and for
every `k ≤ K` a ring isomorphism `ℤ/(L^k L^{K-k} N) ≅ ℤ/(L^K N)` exists; for every such
isomorphism, at the pair `(0, 1)` of charge `2`, the diagonal block of `E Σ Eᴴ` of charge `2` has
the determinant of the magnetic periodization of the unwrapped column of its chart
(`det_toSquareBlock_fromBlocks_curvatureBackground_eq_det_magneticPeriodize`). The conclusion is
stated for every decidable equality on the entry indices and on the fibre of the chart, as in the
statement restated. -/
theorem exists_diagonal_nonflat_det_toSquareBlock_blockChart {ι : Type*}
    [Fintype ι] [LinearOrder ι] (L : ℕ) [NeZero L] {a b : ι} (hab : a < b) :
    ∃ (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (d : Fin 2 → ℝ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun k ↦ (d k : ℂ)) ∧ d 0 - d 1 = 2 ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → ∀ (K N : ℕ) [NeZero N],
        2 * stepFrameRadius ι L + ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₀⌉₊ + 2 ≤ N →
        ∀ θ, θ = MagneticKernel.intPhase (planeCurvature a b) →
        ∀ s : ℝ, s = 2 * Real.pi / (towerSize L N K : ℝ) →
        IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀ ∧
        (∀ c : ι → ℝ, plaquetteHolonomy (Pi.single · 1)
          (curvatureBackground L N K t₀ θ c s) ⟨0, a, b, hab⟩ ≠ 1) ∧
        ∀ (c : ι → ℝ) (o : List ι) {k : ℕ}, k ≤ K →
    Nonempty (ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0))) ∧
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N (K - j))
      (gaussianStepMatrix Matrix.hermitianBasis (curvatureBackground L N K t₀ θ c s)) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N (K - j))
      (gaussianStepMatrix Matrix.hermitianBasis (curvatureBackground L N K t₀ θ c s))
      (levelAxialSlice ι (Fin 2 × Fin 2) L N K o k 0)
      (fun j ↦ levelAxialSlice ι (Fin 2 × Fin 2) L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix Matrix.hermitianBasis (reTrace (Fin 2))
      Finset.univ (curvatureBackground L N K t₀ θ c s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun
      (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2))
      (y : levelCoordIndex ι (Fin 2 × Fin 2) L N (K - 0)) ↦
      if x.1 = y.1 then (Matrix.hermitianBasis y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2
      else 0) →
    ∀ E₁, E₁ = (Matrix.of fun
      (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2))
      (y : levelCoordIndex ι (Fin 2 × Fin 2) L N (K - k)) ↦
      if x.1 = y.1 then (Matrix.hermitianBasis y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2
      else 0) →
    ∀ q, q = Sum.elim
      (fun x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2) ↦
        d x.2.1 - d x.2.2)
      (fun x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2) ↦
        d x.2.1 - d x.2.2) →
    ∀ [DecidableEq (LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2) ⊕
      LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2))],
    ∀ [DecidableEq ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
      {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d 0 - d 1})],
    ∀ e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
    ∀ ρ, ρ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d 0 - d 1} ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
        (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N K (K - k) 0)) g.1) →
    ∀ x, x = (fun α : (ι → ZMod (towerSize L N (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d 0 - d 1}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2) ⊕
              LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ M, M = (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d 0 - d 1})) ↦
        (MagneticKernel.phase (-((d 0 - d 1) • (s • θ)).flip) (ρ α.2)
          (((L ^ k : ℕ) : ℤ) • ZMod.torusLift α.1))⁻¹ *
        (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) * (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ)
          (x α) (x β) *
        MagneticKernel.phase (-((d 0 - d 1) • (s • θ)).flip) (ρ β.2)
          (((L ^ k : ℕ) : ℤ) • ZMod.torusLift β.1)) →
    ((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q (d 0 - d 1)).det =
      (MagneticKernel.magneticPeriodize (towerSize L N (K - k))
        ((((L ^ k : ℕ) : ℝ) ^ 2) • -((d 0 - d 1) • (s • θ)).flip)
        ⇑(Finsupp.mapDomain ZMod.torusLift (Finsupp.equivFunOnFinite.symm fun u ↦
          Matrix.of fun i j ↦ M (u, i) (0, j)))).det := by
  obtain ⟨t₀, d, ht, hd, hτ, hb, h⟩ :=
    exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground L hab
  refine ⟨t₀, d, ht, hd, fun {κ₀} hκ₀ K N _ hN θ hθ s hs ↦ ?_⟩
  subst hθ hs
  refine ⟨(h hκ₀ K N hN).1, (h hκ₀ K N hN).2, fun c o k hk ↦ ⟨⟨ZMod.ringEquivCongr ?_⟩, ?_⟩⟩
  · rw [towerSize_eq, towerSize_eq, Nat.sub_zero, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
  · intro Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq _ _ e ρ hρ x hx M hM
    have key := det_toSquareBlock_fromBlocks_curvatureBackground_eq_det_magneticPeriodize
      hτ hb o ht (h hκ₀ K N hN).1 c hk ((0 : Fin 2), (1 : Fin 2)) Q hQ S hS R hR E₀ hE₀ E₁
      hE₁ q hq e ρ hρ x hx M hM
    convert key using 3

/-- **Joint example restating the conclusions at the centred column**: at the data of
`exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground` (`Matrix (Fin 2) (Fin 2) ℂ`,
`re tr`, `Matrix.hermitianBasis`, `t₀ = diag d` with `d 0 - d 1 = 2`, `N ≥ N₀(K)`), the form
`s θ` is link quantized along `t₀` on the finest torus, the backgrounds are nonflat, and for
every `k ≤ K` a ring isomorphism `ℤ/(L^k L^{K-k} N) ≅ ℤ/(L^K N)` exists; for every such
isomorphism, at the pair `(0, 1)` of charge `2`, the diagonal block of `E Σ Eᴴ` of charge `2` has
the determinant of the magnetic periodization of the column of its chart unwrapped at the
centred representatives
(`det_toSquareBlock_fromBlocks_curvatureBackground_eq_det_magneticPeriodize_valMinAbs`). The
conclusion is stated for every decidable equality on the entry indices and on the fibre of the
chart, as in the statement restated. -/
theorem exists_diagonal_nonflat_det_toSquareBlock_blockChart_valMinAbs {ι : Type*}
    [Fintype ι] [LinearOrder ι] (L : ℕ) [NeZero L] {a b : ι} (hab : a < b) :
    ∃ (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (d : Fin 2 → ℝ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun k ↦ (d k : ℂ)) ∧ d 0 - d 1 = 2 ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → ∀ (K N : ℕ) [NeZero N],
        2 * stepFrameRadius ι L + ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₀⌉₊ + 2 ≤ N →
        ∀ θ, θ = MagneticKernel.intPhase (planeCurvature a b) →
        ∀ s : ℝ, s = 2 * Real.pi / (towerSize L N K : ℝ) →
        IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀ ∧
        (∀ c : ι → ℝ, plaquetteHolonomy (Pi.single · 1)
          (curvatureBackground L N K t₀ θ c s) ⟨0, a, b, hab⟩ ≠ 1) ∧
        ∀ (c : ι → ℝ) (o : List ι) {k : ℕ}, k ≤ K →
    Nonempty (ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0))) ∧
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N (K - j))
      (gaussianStepMatrix Matrix.hermitianBasis (curvatureBackground L N K t₀ θ c s)) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N (K - j))
      (gaussianStepMatrix Matrix.hermitianBasis (curvatureBackground L N K t₀ θ c s))
      (levelAxialSlice ι (Fin 2 × Fin 2) L N K o k 0)
      (fun j ↦ levelAxialSlice ι (Fin 2 × Fin 2) L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix Matrix.hermitianBasis (reTrace (Fin 2))
      Finset.univ (curvatureBackground L N K t₀ θ c s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun
      (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2))
      (y : levelCoordIndex ι (Fin 2 × Fin 2) L N (K - 0)) ↦
      if x.1 = y.1 then (Matrix.hermitianBasis y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2
      else 0) →
    ∀ E₁, E₁ = (Matrix.of fun
      (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2))
      (y : levelCoordIndex ι (Fin 2 × Fin 2) L N (K - k)) ↦
      if x.1 = y.1 then (Matrix.hermitianBasis y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2
      else 0) →
    ∀ q, q = Sum.elim
      (fun x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2) ↦
        d x.2.1 - d x.2.2)
      (fun x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2) ↦
        d x.2.1 - d x.2.2) →
    ∀ [DecidableEq (LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2) ⊕
      LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2))],
    ∀ [DecidableEq ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
      {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d 0 - d 1})],
    ∀ e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
    ∀ ρ, ρ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d 0 - d 1} ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
        (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N K (K - k) 0)) g.1) →
    ∀ x, x = (fun α : (ι → ZMod (towerSize L N (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d 0 - d 1}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2) ⊕
              LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ M, M = (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d 0 - d 1})) ↦
        (MagneticKernel.phase (-((d 0 - d 1) • (s • θ)).flip) (ρ α.2)
          (((L ^ k : ℕ) : ℤ) • ZMod.torusLift α.1))⁻¹ *
        (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) * (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ)
          (x α) (x β) *
        MagneticKernel.phase (-((d 0 - d 1) • (s • θ)).flip) (ρ β.2)
          (((L ^ k : ℕ) : ℤ) • ZMod.torusLift β.1)) →
    ((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q (d 0 - d 1)).det =
      (MagneticKernel.magneticPeriodize (towerSize L N (K - k))
        ((((L ^ k : ℕ) : ℝ) ^ 2) • -((d 0 - d 1) • (s • θ)).flip)
        ⇑(Finsupp.mapDomain (fun (u : ι → ZMod (towerSize L N (K - k))) (a : ι) ↦ (u a).valMinAbs)
          (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ M (u, i) (0, j)))).det := by
  obtain ⟨t₀, d, ht, hd, hτ, hb, h⟩ :=
    exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground L hab
  refine ⟨t₀, d, ht, hd, fun {κ₀} hκ₀ K N _ hN θ hθ s hs ↦ ?_⟩
  subst hθ hs
  refine ⟨(h hκ₀ K N hN).1, (h hκ₀ K N hN).2, fun c o k hk ↦ ⟨⟨ZMod.ringEquivCongr ?_⟩, ?_⟩⟩
  · rw [towerSize_eq, towerSize_eq, Nat.sub_zero, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
  · intro Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq _ _ e ρ hρ x hx M hM
    have key :=
      det_toSquareBlock_fromBlocks_curvatureBackground_eq_det_magneticPeriodize_valMinAbs
      hτ hb o ht (h hκ₀ K N hN).1 c hk ((0 : Fin 2), (1 : Fin 2)) Q hQ S hS R hR E₀ hE₀ E₁
      hE₁ q hq e ρ hρ x hx M hM
    convert key using 3

end WitnessCharges

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.nonflat_isLinkQuantizedAlong_curvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.nonflat_isLinkQuantizedAlong_curvatureBackground

/-- info:
'LatticeGauge.exists_noncentral_nonflat_towerLagrangian_curvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_noncentral_nonflat_towerLagrangian_curvatureBackground

/-- info:
'LatticeGauge.exists_noncentral_towerLagrangian_curvatureBackground_two_three_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_noncentral_towerLagrangian_curvatureBackground_two_three_one

/-- info:
'LatticeGauge.exists_noncentral_nonflat_fromBlocks_curvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_noncentral_nonflat_fromBlocks_curvatureBackground

/-- info:
'LatticeGauge.not_isLinkQuantizedAlong_two_pi_div_sq_smul_intPhase_planeCurvature' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.not_isLinkQuantizedAlong_two_pi_div_sq_smul_intPhase_planeCurvature

/-- info:
'LatticeGauge.coe_expUnitary_smul_neg_intPhase_mul_ne_mul_of_three_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.coe_expUnitary_smul_neg_intPhase_mul_ne_mul_of_three_le

/-- info:
'LatticeGauge.exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground

/-- info:
'LatticeGauge.exists_diagonal_nonflat_isMagneticCovariant_curvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_diagonal_nonflat_isMagneticCovariant_curvatureBackground

/-- info:
'LatticeGauge.exists_diagonal_nonflat_fromBlocks_mul_map_curvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_diagonal_nonflat_fromBlocks_mul_map_curvatureBackground

/-- info:
'LatticeGauge.exists_diagonal_nonflat_det_fromBlocks_curvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_diagonal_nonflat_det_fromBlocks_curvatureBackground

/-- info:
'LatticeGauge.exists_diagonal_nonflat_isMagneticCovariant_blockChart' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_diagonal_nonflat_isMagneticCovariant_blockChart

/-- info:
'LatticeGauge.exists_diagonal_nonflat_det_toSquareBlock_blockChart' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_diagonal_nonflat_det_toSquareBlock_blockChart

/-- info:
'LatticeGauge.exists_diagonal_nonflat_det_toSquareBlock_blockChart_valMinAbs' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_diagonal_nonflat_det_toSquareBlock_blockChart_valMinAbs

/-- info:
'LatticeGauge.exists_diagonal_nonflat_curvatureBackground_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_diagonal_nonflat_curvatureBackground_torusReduce

/-- info:
'LatticeGauge.exists_diagonal_nonflat_stepAverageDeriv_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_diagonal_nonflat_stepAverageDeriv_torusReduce

/-- info:
'LatticeGauge.exists_diagonal_nonflat_mapDomain_valMinAbs_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_diagonal_nonflat_mapDomain_valMinAbs_torusReduce

/-- info:
'LatticeGauge.exists_diagonal_nonflat_mapDomain_valMinAbs_blockChart_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_diagonal_nonflat_mapDomain_valMinAbs_blockChart_eq
