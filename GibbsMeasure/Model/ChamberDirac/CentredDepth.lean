/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CentredCharacter

/-!
# FBM1's centred objects at depth `k₀`

FBM1 and QED3 centre their blocks and `M`-cubes (QED3.tex 31a47c5 l.6884–6887, l.7210–7211); the
carrier's are cornered. `ChamberDirac/CentredTransport` transports the level-zero objects and the
fine block maps at every depth along `g = blockSymm 1 1 ⌊sc/2⌋` (`x ↦ x + ⌊sc/2⌋`) and its chamber
lift `Φ`, and `ChamberDirac/CentredCharacter` the domains. This file transports the depth-`k` coarse
objects: the coarse transports `τ A(z', z)` and the coarse mean `P_L` (FBM1.tex l.1488–1500), the
blocked operator `F_∞` and the coarse determinant `δZ_k`, the polymer propagators and the local
determinant terms `Ẽ_k` (DEF-W111-CHAR (a3), items 1–4), and restates FBM1 Proposition 6.1 at depth
`k₀` on these objects.

## Main results

* `LatticeGauge.dvd_odd_div_pow_of_mul_pow_dvd`: the depth-`k` hypotheses `L L^k ∣ sc`,
  `sc / (L L^k)` odd give `M = sc / L^k` odd, `L ∣ M`, `M / L` odd.
* `AffineSignedPerm.coarseTransportMap_translate_half`: the carrier's coarse transport at the
  coarse site `z + ⌊M/2⌋` (`M = sc / L^k`) is the contour average of `g* A` between FBM1's centred
  centres `L^{k+1} ⌊(z̃ + ⌊L/2⌋) / L⌋` and `L^k z̃`.
* `AffineSignedPerm.submatrix_blockMeanUnits_coarseTransportMap_translate_half`: the carrier's
  `P_L(A)` relabelled by `· + ⌊M/2⌋` is FBM1's coarse mean over the centred `L`-blocks of the
  coarse lattice with the centred transports of `g* A`.
* `AffineSignedPerm.submatrix_blockedChamberDiracC_translate`: the blocked operator under a
  translation, with the block maps and the coarse mean relabelled.
* `Matrix.det_add_smul_sub_mul_inv_mul_smul_submatrix`: the coarse determinant
  `det (b + c P - 𝒬 F⁻¹ (a b²) 𝒬♯)` does not see relabellings of the coarse and fine indices.
* `AffineSignedPerm.coarseDetC_translate_half`: FBM1's `δZ_k` on the centred objects at `g* A` is
  the carrier's `coarseDetC` at `A`.
* `AffineSignedPerm.submatrix_perturbedPolymerKernel_translate_half`: the carrier's polymer
  propagator relabelled by `Φ` is the polymer propagator of FBM1's centred cutoffs and charts.
* `AffineSignedPerm.localDeterminantC_translate_half`: FBM1's `Ẽ_k` on the centred objects at
  `g* A` is the carrier's `localDeterminantC` at `A`.
* `AffineSignedPerm.trace_localDeterminant_integrand_submatrix`: the integrand of the local
  determinant term does not see relabellings of the coarse and fine indices.
* `AffineSignedPerm.centred_levelZeroOperator_zero_connection`,
  `AffineSignedPerm.submatrix_levelZeroDiracAt_zero_connection`,
  `AffineSignedPerm.centred_blockedChamberDiracC_zero_connection`,
  `AffineSignedPerm.submatrix_blockedChamberDiracC_zero_connection`: the operators of the centred
  finals at the zero connection (explicit, and the propagators' operators relabelled by `Φ`) are
  the zero-field operators of `IsZeroRowConstant` at FBM1's centred translates `t j = ⌊L^j/2⌋`;
  `AffineSignedPerm.IsZeroRowConstant.centred_levelZero_zero_connection`,
  `AffineSignedPerm.IsZeroRowConstant.centred_pos_level_zero_connection`: eq:zero-row-bounds at
  the centred finals' operators at `C = 0`;
  `AffineSignedPerm.IsZeroRowConstant.centred_levelZero_seam_connection`,
  `AffineSignedPerm.IsZeroRowConstant.centred_pos_level_seam_connection`: eq:zero-row-bounds at
  the centred finals' operators at every boundary character `B_χ = g* (seam α)`, from the
  zero-row constant at the cornered blocks (the operators relabelled by `Φ` are the conjunct's at
  `t = 0`, and `N_γ`, `N_γ^ker` are invariant under the relabelling);
  `Matrix.holderQuotient_eq_submatrix_comp`: the Hölder quotient under a relabelling of the sites.
* `AffineSignedPerm.depth_centred_expansion_add_seam_of_cornered`: the carrier's depth-`k₀`
  conjuncts at given constants give the same conjuncts on FBM1's centred objects.
* `AffineSignedPerm.exists_chargeCeiling_centred_expansion_add_seam_forall_level`: FBM1
  Proposition 6.1 at level zero and at every depth `k₀ ≥ 1`, every boundary character, one tuple
  of constants, on the centred objects, for `B` in the source's `G̃_k` on the centred cubes and
  the seam `B_χ = g* (seam α)`: convergence, invertibility of `F^c_∞` (depth `k₀`), the first
  identity, the corrected quotient, the bounds, analyticity and propagator row bounds, locality on
  the centred cubes, evenness, reality, gauge invariance and step covariance (DEF-W111-CHAR (a)).

Home (later): `coarseTransportMap_translate_half` next to `coarseTransportMap`
(`ChamberDirac/CoarseTransport`); `submatrix_blockMeanUnits_coarseTransportMap_translate_half`
next to `blockMeanUnits_coarseTransportMap_pullback_blockSymm`
(`ChamberDirac/LocalInverseCovariance`); `submatrix_blockedChamberDiracC_translate` next to
`submatrix_prodCongr_blockedChamberDiracC_eq_mul_mul` (`ChamberDirac/LatticeCovariance`);
`det_add_smul_sub_mul_inv_mul_smul_submatrix` next to `coarseDetC` (`ChamberDirac/NestedPhase`);
`dvd_odd_div_pow_of_mul_pow_dvd` next to `odd_div_pow_of_le` (`ChamberDirac/CentredTransport`);
`submatrix_perturbedPolymerKernel_translate_half` next to
`submatrix_levelZeroPolymerKernel_translate_half` (`ChamberDirac/CentredTransport`);
`localDeterminantC_translate_half` next to `localDeterminantC_pullback_blockSymm` and
`trace_localDeterminant_integrand_submatrix` next to `localDeterminant_submatrix`
(`ChamberDirac/LocalInverseCovariance`).

## References

* FBM1: *Chamber fermion locality and local integration* (QED3/OLD/Submanuscripts), §1, §3.3.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell CubicalCochain EuclideanSpace LatticeGauge Parametrix
open LatticeGauge.Abelian ZMod Complex
open scoped Kronecker

namespace Matrix

/-- **The coarse determinant does not see relabellings**: for `P(e_B ·, e_B ·) = P_c`,
`𝒬(e_B ·, e ·) = 𝒬_c`, `𝒬♯(e ·, e_B ·) = 𝒬♯_c` and `F(e ·, e ·) = F_c`,
`det (b + c P_c - 𝒬_c F_c⁻¹ (t 𝒬♯_c)) = det (b + c P - 𝒬 F⁻¹ (t 𝒬♯))`. -/
theorem det_add_smul_sub_mul_inv_mul_smul_submatrix {V B : Type*} [Fintype V] [DecidableEq V]
    [Fintype B] [DecidableEq B] (e : V ≃ V) (eB : B ≃ B) (b c t : ℂ) {P Pc : Matrix B B ℂ}
    {Q Qc : Matrix B V ℂ} {Q' Qc' : Matrix V B ℂ} {F Fc : Matrix V V ℂ}
    (hP : P.submatrix eB eB = Pc) (hQ : Q.submatrix eB e = Qc) (hQ' : Q'.submatrix e eB = Qc')
    (hF : F.submatrix e e = Fc) :
    (b • 1 + c • Pc - Qc * Fc⁻¹ * (t • Qc')).det = (b • 1 + c • P - Q * F⁻¹ * (t • Q')).det := by
  subst hP hQ hQ' hF
  have hmul : Q.submatrix eB e * F⁻¹.submatrix e e * (t • Q'.submatrix e eB) =
      (Q * F⁻¹ * (t • Q')).submatrix eB eB := by
    rw [show t • Q'.submatrix e eB = (t • Q').submatrix e eB from rfl, submatrix_mul_equiv,
      submatrix_mul_equiv]
  have hX : (b • 1 + c • P - Q * F⁻¹ * (t • Q')).submatrix eB eB =
      b • 1 + c • P.submatrix eB eB - Q.submatrix eB e * F⁻¹.submatrix e e *
        (t • Q'.submatrix e eB) := by
    rw [hmul]
    ext i j
    simp only [submatrix_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [inv_submatrix_equiv, ← hX, det_submatrix_equiv_self]

/-- **The Hölder quotient under a relabelling of the sites**: `δ_{fst, snd}` is
`δ_{Φ ∘ fst, Φ ∘ snd}` read at the relabelled columns `(Φ ·, ·)` (home:
`Mathlib/Analysis/Matrix/HolderQuotient`, next to `Matrix.holderQuotient`). -/
theorem holderQuotient_eq_submatrix_comp {Q V s 𝕜 R : Type*} [DecidableEq V] [DecidableEq s]
    [RCLike 𝕜] [HolderPhase R s 𝕜] (Φ : V ≃ V) (fst snd : Q → V) (D : Q → ℝ) (U : Q → R) :
    holderQuotient (s := s) fst snd D U =
      (holderQuotient (s := s) (Φ ∘ fst) (Φ ∘ snd) D U).submatrix id
        (Φ.prodCongr (Equiv.refl s)) := by
  ext q b
  simp only [holderQuotient, of_apply, submatrix_apply, id, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_apply, Function.comp_apply, Φ.injective.eq_iff, Prod.ext_iff]

end Matrix

namespace LatticeGauge

/-- For `L L^k ∣ s` with `s / (L L^k)` odd and `L` odd, `M = s / L^k` is odd, `L ∣ M` and `M / L`
is odd (the coarse form of the hypotheses at depth `k`). -/
theorem dvd_odd_div_pow_of_mul_pow_dvd {L k s : ℕ} (hL : Odd L) (hdvd : L * L ^ k ∣ s)
    (hodd : Odd (s / (L * L ^ k))) :
    L ∣ s / L ^ k ∧ Odd (s / L ^ k / L) ∧ Odd (s / L ^ k) := by
  obtain ⟨m, rfl⟩ := hdvd
  have hLk : 0 < L ^ k := pow_pos hL.pos k
  rw [Nat.mul_div_cancel_left m (Nat.mul_pos hL.pos hLk)] at hodd
  rw [show L * L ^ k * m = L ^ k * (L * m) by ring, Nat.mul_div_cancel_left _ hLk,
    Nat.mul_div_cancel_left m hL.pos]
  exact ⟨dvd_mul_right L m, hodd, hL.mul hodd⟩

end LatticeGauge

namespace AffineSignedPerm

open LatticeGauge.Abelian ZMod EuclideanSpace

variable {n : ℕ}

section CoarseDepth

/-- **FBM1's coarse transports on the centred blocks are the carrier's, translated**
(DEF-W111-CHAR (a3), the coarse phases; FBM1.tex l.1488–1494, `τ A(z', z)`): at depth `k` on the
fine torus `(ℤ/L^k L N')^(n+1)` with coarse sites `(ℤ/L N')^(n+1)`, for odd `L`, `L L^k ∣ sc` with
`sc / (L L^k)` odd, `M = sc / L^k` and `g = blockSymm 1 1 ⌊sc/2⌋`, the carrier's transport at the
coarse site `z + ⌊M/2⌋` is the contour average of `g* A` from the centre
`L^{k+1} ⌊(z̃ + ⌊L/2⌋) / L⌋` of FBM1's centred `L^{k+1}`-block of `z` to the centre `L^k z̃` of
its centred `L^k`-block (`z̃ = torusLift z`; `LatticeGauge.blockCenter_blockIndex_add_half` on
the coarse lattice, `LatticeGauge.Abelian.contourSumₗ_fieldAct`). -/
theorem coarseTransportMap_translate_half {L N' k sc : ℕ} [NeZero L] [NeZero N'] (hL : Odd L)
    (hdvd : L * L ^ k ∣ sc) (hodd : Odd (sc / (L * L ^ k)))
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ)
    (z : Fin (n + 1) → ZMod (L * N')) :
    (contourSumₗ (fun ν : Fin (n + 1) ↦ torusCast (L ^ k * (L * N')) (Pi.single ν 1))
        (torusCast (L ^ k * (L * N')) (((L ^ (k + 1) : ℕ) : ℤ) •
          blockIndex L (torusLift z + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
        (((L ^ k : ℕ) : ℤ) • torusLift z - ((L ^ (k + 1) : ℕ) : ℤ) •
          blockIndex L (torusLift z + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
        (latticeLinkField (pullback
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single (L ^ k * (L * N')))).toFun
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single (L ^ k * (L * N')))).dirs
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single (L ^ k * (L * N')))).sign
          (fun μ ↦ torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1 A)) =
      coarseTransportMap (torusCast (L ^ k * (L * N'))) L k (L * N') A
        (z + fun _ ↦ (((sc / L ^ k / 2 : ℕ) : ℤ) : ZMod (L * N'))) := by
  set g := blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ) with hg
  set ψ := g.toLatticeIsometry (torusCast_single (L ^ k * (L * N'))) with hψ
  obtain ⟨m, hm⟩ := hdvd
  have hLk : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hm' : sc / (L * L ^ k) = m := by
    rw [hm, Nat.mul_div_cancel_left m (Nat.mul_pos (NeZero.pos L) hLk)]
  rw [hm'] at hodd
  have hM : sc / L ^ k = L * m := by
    rw [hm, show L * L ^ k * m = L ^ k * (L * m) by ring, Nat.mul_div_cancel_left _ hLk]
  have hMd : L ∣ sc / L ^ k := ⟨m, hM⟩
  have hMo : Odd (sc / L ^ k / L) := by rwa [hM, Nat.mul_div_cancel_left m (NeZero.pos L)]
  have hsc2 : sc / 2 = L ^ k * (sc / L ^ k / 2) + L ^ k / 2 := by
    have hMo' : Odd (sc / L ^ k) := by rw [hM]; exact hL.mul hodd
    have hscM : sc = L ^ k * (sc / L ^ k) := by rw [hM, hm]; ring
    generalize sc / L ^ k = M' at hMo' hscM ⊢
    rw [hscM]
    obtain ⟨a, ha⟩ := (hL.pow : Odd (L ^ k))
    obtain ⟨b', rfl⟩ := hMo'
    rw [ha, show (2 * a + 1) * (2 * b' + 1) = 2 * ((2 * a + 1) * b' + a) + 1 by ring,
      show (2 * b' + 1) / 2 = b' by omega, show (2 * a + 1) / 2 = a by omega]
    generalize (2 * a + 1) * b' = K
    omega
  set y := torusLift z with hy
  have hi : blockCenter (L ^ k) (y + fun _ ↦ ((sc / L ^ k / 2 : ℕ) : ℤ)) =
      ((L ^ k : ℕ) : ℤ) • y + fun _ ↦ ((sc / 2 : ℕ) : ℤ) := by
    funext μ
    simp only [blockCenter, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsc2]
    push_cast
    ring
  have hii : blockCenter (L ^ (k + 1)) (blockIndex L (y + fun _ ↦ ((sc / L ^ k / 2 : ℕ) : ℤ))) =
      ((L ^ (k + 1) : ℕ) : ℤ) • blockIndex L (y + fun _ ↦ ((L / 2 : ℕ) : ℤ)) +
        fun _ ↦ ((sc / 2 : ℕ) : ℤ) := by
    rw [blockCenter_pow_succ hL k, blockCenter_blockIndex_add_half hL hMd hMo y]
    funext μ
    simp only [blockCenter, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsc2]
    push_cast
    ring
  obtain ⟨W, hW⟩ : ∃ W : Fin (n + 1) → ℤ, y + (fun _ ↦ ((sc / L ^ k / 2 : ℕ) : ℤ)) =
      torusLift (z + fun _ ↦ (((sc / L ^ k / 2 : ℕ) : ℤ) : ZMod (L * N'))) +
        ((L : ℤ) * N') • W := by
    have hc : torusCast (L * N') (y + fun _ ↦ ((sc / L ^ k / 2 : ℕ) : ℤ)) =
        z + fun _ ↦ (((sc / L ^ k / 2 : ℕ) : ℤ) : ZMod (L * N')) := by
      rw [map_add, hy, torusCast_torusLift]
      rfl
    have h := eq_torusLift_torusCast_add_smul (L * N') (y + fun _ ↦ ((sc / L ^ k / 2 : ℕ) : ℤ))
    rw [hc] at h
    refine ⟨fun i ↦ ((y + fun _ ↦ ((sc / L ^ k / 2 : ℕ) : ℤ) : Fin (n + 1) → ℤ) i) /
      ((L * N' : ℕ) : ℤ), h.trans ?_⟩
    rw [Nat.cast_mul]
  have hper : ∀ u : Fin (n + 1) → ℤ,
      torusCast (L ^ k * (L * N')) (blockCenter (L ^ (k + 1)) (blockIndex L
        (u + ((L : ℤ) * N') • W))) =
        torusCast (L ^ k * (L * N')) (blockCenter (L ^ (k + 1)) (blockIndex L u)) ∧
      blockCenter (L ^ k) (u + ((L : ℤ) * N') • W) -
          blockCenter (L ^ (k + 1)) (blockIndex L (u + ((L : ℤ) * N') • W)) =
        blockCenter (L ^ k) u - blockCenter (L ^ (k + 1)) (blockIndex L u) := fun u ↦ by
    have hT : ((L ^ (k + 1) : ℕ) : ℤ) * N' = ((L ^ k * (L * N') : ℕ) : ℤ) := by
      push_cast
      ring
    have hT' : ((L ^ k : ℕ) : ℤ) * ((L : ℤ) * N') = ((L ^ k * (L * N') : ℕ) : ℤ) := by
      push_cast
      ring
    rw [blockIndex_add_mul_smul (NeZero.pos L), blockCenter_add_smul, blockCenter_add_smul, hT,
      hT']
    refine ⟨?_, by abel⟩
    rw [map_add, torusCast_smul_self, add_zero]
  have hφ : ∀ x, ψ.toEquiv x = x + torusCast (L ^ k * (L * N')) (fun _ ↦ ((sc / 2 : ℕ) : ℤ)) :=
    fun x ↦ by
      change g • x = _
      rw [hg, blockSymm_one_one_smul]
      rfl
  have hstep : ∀ x i, ψ.toEquiv (x + torusCast (L ^ k * (L * N')) (Pi.single i 1)) =
      ψ.toEquiv x + ((ψ.sign i : ℤˣ) : ℤ) •
        torusCast (L ^ k * (L * N')) (Pi.single (ψ.dirs i) 1) := fun x i ↦ ψ.map_add_step x i
  have hmain : ∀ f : ℂ →ₗ[ℝ] ℝ,
      contourSumₗ (fun ν : Fin (n + 1) ↦ torusCast (L ^ k * (L * N')) (Pi.single ν 1))
        (torusCast (L ^ k * (L * N')) (((L ^ (k + 1) : ℕ) : ℤ) •
          blockIndex L (y + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
        (((L ^ k : ℕ) : ℤ) • y - ((L ^ (k + 1) : ℕ) : ℤ) •
          blockIndex L (y + fun _ ↦ ((L / 2 : ℕ) : ℤ)))
        (fun l ↦ f (latticeLinkField (pullback ψ.toFun ψ.dirs ψ.sign
          (fun μ ↦ torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1 A) l)) =
      contourSumₗ (fun ν : Fin (n + 1) ↦ torusCast (L ^ k * (L * N')) (Pi.single ν 1))
        (torusCast (L ^ k * (L * N')) (blockCenter (L ^ (k + 1)) (blockIndex L
          (torusLift (z + fun _ ↦ (((sc / L ^ k / 2 : ℕ) : ℤ) : ZMod (L * N')))))))
        (blockCenter (L ^ k) (torusLift (z + fun _ ↦ (((sc / L ^ k / 2 : ℕ) : ℤ) :
            ZMod (L * N')))) -
          blockCenter (L ^ (k + 1)) (blockIndex L
            (torusLift (z + fun _ ↦ (((sc / L ^ k / 2 : ℕ) : ℤ) : ZMod (L * N'))))))
        (fun l ↦ f (latticeLinkField A l)) := fun f ↦ by
    rw [← (hper _).1, ← (hper _).2, ← hW, hi, hii, add_sub_add_right_eq_sub, map_add, ← hφ,
      ← fieldAct_latticeLinkField_pullback ψ f A]
    have h := contourSumₗ_fieldAct hstep (fun l ↦ f (latticeLinkField (pullback ψ.toFun ψ.dirs
      ψ.sign (fun μ ↦ torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1 A) l))
      (torusCast (L ^ k * (L * N')) (((L ^ (k + 1) : ℕ) : ℤ) •
        blockIndex L (y + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
      (((L ^ k : ℕ) : ℤ) • y - ((L ^ (k + 1) : ℕ) : ℤ) •
        blockIndex L (y + fun _ ↦ ((L / 2 : ℕ) : ℤ)))
    have hn : (fun ν ↦ ((ψ.sign (ψ.dirs.symm ν) : ℤˣ) : ℤ) *
        ((((L ^ k : ℕ) : ℤ) • y - ((L ^ (k + 1) : ℕ) : ℤ) •
          blockIndex L (y + fun _ ↦ ((L / 2 : ℕ) : ℤ)) : Fin (n + 1) → ℤ) (ψ.dirs.symm ν))) =
        ((L ^ k : ℕ) : ℤ) • y - ((L ^ (k + 1) : ℕ) : ℤ) •
          blockIndex L (y + fun _ ↦ ((L / 2 : ℕ) : ℤ)) := funext fun ν ↦ by
      change ((1 : ℤˣ) : ℤ) * _ = _
      rw [Units.val_one, _root_.one_mul]
      rfl
    rw [hn] at h
    exact h.symm
  rw [coarseTransportMap_apply]
  apply Complex.ext
  · rw [LinearMap.re_complexExtend, LinearMap.re_complexExtend]
    exact hmain Complex.reLm
  · rw [LinearMap.im_complexExtend, LinearMap.im_complexExtend]
    exact hmain Complex.imLm

variable {s : Type*} [DecidableEq s]

/-- **FBM1's coarse mean `P_L` on the centred blocks is the carrier's, translated**
(DEF-W111-CHAR (a3), the coarse mean; FBM1.tex l.1488–1500): at depth `k`, for odd `L`,
`L L^k ∣ sc` with `sc / (L L^k)` odd, `M = sc / L^k` and `g = blockSymm 1 1 ⌊sc/2⌋`, the
carrier's `P_L(A)` (blocks `torusCoarse L N'` of the coarse lattice, transports
`e^{i q τ A(z', z)}`) relabelled by `g_B = (· + ⌊M/2⌋)` is the block mean over FBM1's centred
`L`-blocks `{z : |z - L w|_∞ < L/2}` of the coarse lattice (labels `torusCoarse L N' (z + ⌊L/2⌋)`)
with the centred transports of `g* A` (`coarseTransportMap_translate_half`,
`EuclideanSpace.torusCoarse_add_half`). -/
theorem submatrix_blockMeanUnits_coarseTransportMap_translate_half {L N' k sc : ℕ} [NeZero L]
    [NeZero N'] (hL : Odd L) (hdvd : L * L ^ k ∣ sc) (hodd : Odd (sc / (L * L ^ k))) (q : ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    (blockMeanUnits (s := s) (torusCoarse L N') (expPhaseC q
        (coarseTransportMap (torusCast (L ^ k * (L * N'))) L k (L * N')) A)).submatrix
        ((Equiv.addRight fun _ : Fin (n + 1) ↦
          (((sc / L ^ k / 2 : ℕ) : ℤ) : ZMod (L * N'))).prodCongr (Equiv.refl s))
        ((Equiv.addRight fun _ : Fin (n + 1) ↦
          (((sc / L ^ k / 2 : ℕ) : ℤ) : ZMod (L * N'))).prodCongr (Equiv.refl s)) =
      blockMeanUnits (s := s)
        (fun z : Fin (n + 1) → ZMod (L * N') ↦
          torusCoarse L N' (z + fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
        (expPhaseC q (fun
            (D : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ)
            (z : Fin (n + 1) → ZMod (L * N')) ↦
            (contourSumₗ (fun ν : Fin (n + 1) ↦ torusCast (L ^ k * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ k * (L * N')) (((L ^ (k + 1) : ℕ) : ℤ) •
                blockIndex L (torusLift z + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
              (((L ^ k : ℕ) : ℤ) • torusLift z - ((L ^ (k + 1) : ℕ) : ℤ) •
                blockIndex L (torusLift z + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D))
          (pullback
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L ^ k * (L * N')))).toFun
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L ^ k * (L * N')))).dirs
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L ^ k * (L * N')))).sign
            (fun μ ↦ torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1 A)) := by
  obtain ⟨hMd, hMo, -⟩ := LatticeGauge.dvd_odd_div_pow_of_mul_pow_dvd hL hdvd hodd
  rw [submatrix_blockMeanUnits, blockMeanUnits_congr_of_iff (β := fun z :
      Fin (n + 1) → ZMod (L * N') ↦
        torusCoarse L N' (z + fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
      (fun z z' ↦ by
        simp only [Function.comp_apply, Equiv.coe_addRight]
        rw [torusCoarse_add_half hL hMd hMo, torusCoarse_add_half hL hMd hMo, add_left_inj])]
  congr 1
  funext z
  refine Units.ext ?_
  simp only [Function.comp_apply, Equiv.coe_addRight, coe_expPhaseC]
  rw [← coarseTransportMap_translate_half hL hdvd hodd A z]

variable [Fintype s]

/-- **The blocked operator under a translation, block maps relabelled** (`S = S' = 1` in
`submatrix_prodCongr_blockedChamberDiracC_eq_mul_mul`): for `g = blockSymm 1 1 a`
(`x ↦ x + a`) with chamber lift `Φ` and a relabelling `g_B` of the blocks, if
`𝒬(g_B ·, Φ ·) = 𝒬_c`, `𝒬♯(Φ ·, g_B ·) = 𝒬♯_c` and `P(g_B ·, g_B ·) = P_c`, the blocked operator
`𝒟_{e^{iqA}} + ∑ c_a Q_a(1 ⊗ Γ, 𝒬♯ 𝒬, 𝒬♯ P 𝒬)` at `(Φ ·, Φ ·)` is the blocked operator of
`e^{i q g* A}` with `𝒬_c`, `𝒬♯_c`, `P_c`. -/
theorem submatrix_blockedChamberDiracC_translate {N : ℕ} [NeZero N] {B : Type*} [Fintype B]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M q : ℝ)
    (a : Fin (n + 1) → ℤ) (Γ : Matrix s s ℂ) (gB : B ≃ B)
    {Q Qc : Matrix (B × s) (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {Q' Qc' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B × s) ℂ}
    {P Pc : Matrix (B × s) (B × s) ℂ}
    (hQ : Q.submatrix (gB.prodCongr (Equiv.refl s))
      ((chamberEquiv (MulAction.toPerm (blockSymm 1 1 a)) 1).prodCongr (Equiv.refl s)) = Qc)
    (hQ' : Q'.submatrix
      ((chamberEquiv (MulAction.toPerm (blockSymm 1 1 a)) 1).prodCongr (Equiv.refl s))
      (gB.prodCongr (Equiv.refl s)) = Qc')
    (hP : P.submatrix (gB.prodCongr (Equiv.refl s)) (gB.prodCongr (Equiv.refl s)) = Pc)
    (c : Bool × Bool → ℂ) (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) :
    (blockedChamberDiracC γ w ρ (torusCast N) M (expLinkC q A) (1 ⊗ₖ Γ) (Q' * Q) (Q' * P * Q)
        c).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm 1 1 a)) 1).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm 1 1 a)) 1).prodCongr (Equiv.refl s)) =
      blockedChamberDiracC γ w ρ (torusCast N) M
        (expLinkC q (pullback ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).toFun
          ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).dirs
          ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).sign
          (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A)) (1 ⊗ₖ Γ) (Qc' * Qc) (Qc' * Pc * Qc) c := by
  have hp := torusCast_single (ι := Fin (n + 1)) N
  have hRr := signedPerm_toLatticeIsometry (blockSymm 1 1 a) hp
  have hφ : ∀ x v, MulAction.toPerm (blockSymm 1 1 a) (x + torusCast N v) =
      MulAction.toPerm (blockSymm 1 1 a) x + torusCast N ((1 : SignedPerm (Fin (n + 1))) • v) :=
    fun x v ↦ by
      have h := ((blockSymm 1 1 a).toLatticeIsometry hp).toFun_add x v
      rw [hRr] at h
      exact h
  have hz : ∀ x i, bondPhaseC (torusCast N) (expLinkC q A)
      (chamberMap (MulAction.toPerm (blockSymm 1 1 a)) 1 x) i =
      bondPhaseC (torusCast N) (expLinkC q (pullback
          ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).toFun
          ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).dirs
          ((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).sign
          (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A)) x i := fun x i ↦ by
    have h := bondPhaseC_expLinkC_pullback ((blockSymm 1 1 a).toLatticeIsometry hp) q A x i
    rw [hRr] at h
    exact h
  have h := submatrix_prodCongr_blockedChamberDiracC_eq_mul_mul (γ := γ) (w := w) (ρ := ρ) M hφ hz
    (S := (1 : Matrix s s ℂ)) (S' := 1) (Matrix.one_mul 1)
    (fun r' i ↦ by rw [_root_.one_mul, Matrix.one_mul, Matrix.mul_one]) (1 ⊗ₖ Γ) (Q' * Q)
    (Q' * P * Q) c
  simp only [one_kronecker_one, Matrix.one_mul, Matrix.mul_one] at h
  have hΓ : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm 1 1 a)) 1).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm 1 1 a)) 1).prodCongr (Equiv.refl s)) =
      (1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ := by
    rw [show ((chamberEquiv (MulAction.toPerm (blockSymm 1 1 a)) 1).prodCongr
        (Equiv.refl s) : _ → _) =
        Prod.map (chamberEquiv (MulAction.toPerm (blockSymm 1 1 a)) 1) id from rfl,
      ← kroneckerMap_submatrix_submatrix, submatrix_one_equiv, submatrix_id_id]
  rw [h, hΓ, ← hQ, ← hQ', ← hP]
  simp only [submatrix_mul_equiv]

/-- **FBM1's coarse determinant `δZ_k` on the centred objects is the carrier's** (DEF-W111-CHAR
(a3), item 3; FBM1.tex l.1488–1500): at depth `k` on the fine torus `(ℤ/L^k L N')^(n+1)`, for odd
`L`, `L L^k ∣ sc` with `sc / (L L^k)` odd, `g = blockSymm 1 1 ⌊sc/2⌋` and `B = g* A`, the
determinant of FBM1's coarse operator `b + c P^c_L(B) - a b² 𝒬^c(B) F^c_∞(B)⁻¹ 𝒬♯^c(B)` on the
centred objects (`𝒬^c`, `𝒬♯^c`: block maps of the centred `L^k`-blocks with the centred phases
`ψ^c = e^{i q τ^c_k B}`; `P^c_L(B)`: block mean over the centred `L`-blocks of the coarse lattice
with the centred transports; `F^c_∞(B)`: blocked operator of `e^{i q B}` with these means and
coefficients `a b`) is the carrier's `coarseDetC` at `A` with `P₀ = P_L(A)`
(`submatrix_blockAverageUnits_translate_half`, `submatrix_blockLiftUnits_translate_half`,
`submatrix_blockMeanUnits_coarseTransportMap_translate_half`,
`submatrix_blockedChamberDiracC_translate`, `Matrix.det_add_smul_sub_mul_inv_mul_smul_submatrix`).
-/
theorem coarseDetC_translate_half {L N' k sc : ℕ} [NeZero L] [NeZero N'] (hL : Odd L)
    (hdvd : L * L ^ k ∣ sc) (hodd : Odd (sc / (L * L ^ k)))
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (Γ : Matrix s s ℂ)
    (b c a q : ℝ) (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    let B : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ := pullback
      ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
        (torusCast_single (L ^ k * (L * N')))).toFun
      ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
        (torusCast_single (L ^ k * (L * N')))).dirs
      ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
        (torusCast_single (L ^ k * (L * N')))).sign
      (fun μ ↦ torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1 A
    let βc : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1)) →
        Fin (n + 1) → ZMod (L * N') := fun v ↦ torusCoarse (L ^ k) (L * N')
      (v.1 + fun _ ↦ (((L ^ k / 2 : ℕ) : ℤ) : ZMod (L ^ k * (L * N'))))
    let ψc : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1)) → ℂˣ :=
      expPhaseC q (fun
          (D : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ)
          (v : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1))) ↦
          (∑ j ∈ range k, contourSumₗ
            (fun ν : Fin (n + 1) ↦ torusCast (L ^ k * (L * N')) (Pi.single ν 1))
            (torusCast (L ^ k * (L * N')) (((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
              (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ))))
            (((L ^ j : ℕ) : ℤ) • blockIndex (L ^ j)
                (torusLift v.1 + fun _ ↦ ((L ^ j / 2 : ℕ) : ℤ)) -
              ((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
                (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ)))).complexExtend
            (latticeLinkField D)) B
    let Pc : Matrix ((Fin (n + 1) → ZMod (L * N')) × s) ((Fin (n + 1) → ZMod (L * N')) × s) ℂ :=
      blockMeanUnits (fun z : Fin (n + 1) → ZMod (L * N') ↦
          torusCoarse L N' (z + fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
        (expPhaseC q (fun
            (D : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ)
            (z : Fin (n + 1) → ZMod (L * N')) ↦
            (contourSumₗ (fun ν : Fin (n + 1) ↦ torusCast (L ^ k * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ k * (L * N')) (((L ^ (k + 1) : ℕ) : ℤ) •
                blockIndex L (torusLift z + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
              (((L ^ k : ℕ) : ℤ) • torusLift z - ((L ^ (k + 1) : ℕ) : ℤ) •
                blockIndex L (torusLift z + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D)) B)
    ((b : ℂ) • 1 + (c : ℂ) • Pc - blockAverageUnits βc ψc *
        (blockedChamberDiracC γ w ρ (torusCast (L ^ k * (L * N'))) M (expLinkC q B) (1 ⊗ₖ Γ)
          (blockLiftUnits βc ψc * blockAverageUnits βc ψc)
          (blockLiftUnits βc ψc * Pc * blockAverageUnits βc ψc)
          (fun _ ↦ ((a * b : ℝ) : ℂ)))⁻¹ *
        (((a * b ^ 2 : ℝ) : ℂ) • blockLiftUnits βc ψc)).det =
      coarseDetC γ w ρ (torusCast (L ^ k * (L * N'))) M (torusCoarse (L ^ k) (L * N')) Γ
        (blockMeanUnits (torusCoarse L N') (expPhaseC q
          (coarseTransportMap (torusCast (L ^ k * (L * N'))) L k (L * N')) A))
        b c a q L k torusLift A := by
  intro B βc ψc Pc
  obtain ⟨-, -, hko⟩ := LatticeGauge.dvd_odd_div_pow_of_mul_pow_dvd hL hdvd hodd
  have hks : L ^ k ∣ sc := (dvd_mul_left (L ^ k) L).trans hdvd
  have hQ := submatrix_blockAverageUnits_translate_half (s := s) hL hks hko q A
  have hQ' := submatrix_blockLiftUnits_translate_half (s := s) hL hks hko q A
  have hP := submatrix_blockMeanUnits_coarseTransportMap_translate_half (s := s) hL hdvd hodd q A
  rw [coarseDetC]
  exact Matrix.det_add_smul_sub_mul_inv_mul_smul_submatrix _ _ _ _ _ hP hQ hQ'
    (submatrix_blockedChamberDiracC_translate γ w ρ M q _ Γ _ hQ hQ' hP _ A)

/-- **FBM1's polymer propagators along the centred cubes are the carrier's, translated**
(DEF-W111-CHAR (a3), the propagators; the form of `submatrix_levelZeroPolymerKernel_translate_half`
for the polymer propagator `perturbedPolymerKernel` of a perturbation `F'` at depth `k`): with
`g = blockSymm 1 1 ⌊sc/2⌋` and chamber lift `Φ`, the carrier's `S'(Z)` at `(Φ ·, Φ ·)` is the
polymer propagator of the same walks whose pieces and defects are built from FBM1's centred
cutoffs (product cutoffs centred at `z_□ = sc k`, `submatrix_cutoffMatrix_translate_half`), the
charts `π_k ∘ Φ⁻¹` (based at `z_□`, `chartSite_eq_blockSymm_smul_half`), the local operators of
the data read along these charts (the carrier's local operators: they read `F'` and `R` along the
chart) and the operator `F'(Φ ·, Φ ·)`. -/
theorem submatrix_perturbedPolymerKernel_translate_half {N K L ℓ₁ J sc : ℕ} [NeZero N]
    [NeZero K] [NeZero L] [NeZero ℓ₁]
    (R : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ') :
    (perturbedPolymerKernel L ℓ₁ J sc R F' X' Z).submatrix
        ((chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s)) =
      polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
          X' (ω.2 0) ∪ walkSupport X' ω.2) 1
        (fun k ↦ (diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            ((∏ μ : Fin (n + 1), cosCutoff
              ((circleDist (a.1.1 μ - cubeCorner sc N (k μ)) : ℝ) / sc) : ℝ) : ℂ)) *
          chartInverse ((cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).trans
            ((chamberEquiv (MulAction.toPerm
              (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr
                (Equiv.refl s)).symm.toPEquiv)
            (perturbedLocalOperator L ℓ₁ J sc R F' k) *
          (diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            ((∏ μ : Fin (n + 1), cosCutoff
              ((circleDist (a.1.1 μ - cubeCorner sc N (k μ)) : ℝ) / sc) : ℝ) : ℂ)))
        (fun k ↦ ⁅(diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            ((∏ μ : Fin (n + 1), cosCutoff
              ((circleDist (a.1.1 μ - cubeCorner sc N (k μ)) : ℝ) / sc) : ℝ) : ℂ)),
            F'.submatrix ((chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s))
              ((chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s))⁆ *
          chartInverse ((cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).trans
            ((chamberEquiv (MulAction.toPerm
              (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr
                (Equiv.refl s)).symm.toPEquiv)
            (perturbedLocalOperator L ℓ₁ J sc R F' k) *
          (diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            ((∏ μ : Fin (n + 1), cosCutoff
              ((circleDist (a.1.1 μ - cubeCorner sc N (k μ)) : ℝ) / sc) : ℝ) : ℂ))) Z := by
  set Φ : (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ≃
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :=
    (chamberEquiv (MulAction.toPerm
      (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s)
    with hΦ
  rw [perturbedPolymerKernel, submatrix_polymerKernel]
  refine congrArg₂ (fun P T ↦ polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) →
      (Fin (n + 1) → ZMod K)) ↦ X' (ω.2 0) ∪ walkSupport X' ω.2) 1 P T Z)
    (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · rw [perturbedParametrixPiece, ← submatrix_mul_equiv _ _ _ Φ _,
      ← submatrix_mul_equiv _ _ _ Φ _, hΦ, submatrix_cutoffMatrix_translate_half,
      submatrix_chartInverse_trans_symm]
  · rw [perturbedParametrixDefect, ← submatrix_mul_equiv _ _ _ Φ _,
      ← submatrix_mul_equiv _ _ _ Φ _, submatrix_lie, hΦ, submatrix_cutoffMatrix_translate_half,
      submatrix_chartInverse_trans_symm]

/-- **FBM1's local determinant term `Ẽ_k` on the centred objects is the carrier's**
(DEF-W111-CHAR (a3), item 4): at depth `k`, for odd `L`, `L L^k ∣ sc` with `sc / (L L^k)` odd and
`g = blockSymm 1 1 ⌊sc/2⌋` with chamber lift `Φ`, FBM1's `Ẽ^c(Z, C)` is the local determinant
term (`localDeterminant`, involution `1 ⊗ Γ`) of the centred coarse mean `P^c_L(C)`, the centred
block maps `𝒬^c(C)`, `𝒬♯^c(C)` and the propagator of the centred pieces at `C`, written as the
carrier's `S_y(Z)` at `(g*)⁻¹ C` relabelled by `Φ`
(`submatrix_perturbedPolymerKernel_translate_half` identifies it with the polymer propagator of
FBM1's centred cutoffs and charts and the operator `F_y(Φ ·, Φ ·)`, which is the centred blocked
operator by `submatrix_blockedChamberDiracC_translate`). Then `Ẽ^c(Z, g* A) = Ẽ(Z, A)`, the
carrier's `localDeterminantC` with `P = P_L(A)` (`localDeterminant_submatrix`). -/
theorem localDeterminantC_translate_half {L N' K k sc : ℕ} [NeZero L] [NeZero N']
    [NeZero K] (hL : Odd L) (hdvd : L * L ^ k ∣ sc) (hodd : Odd (sc / (L * L ^ k)))
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (Γ : Matrix s s ℂ)
    (b bL q : ℝ) {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    localDeterminant (1 ⊗ₖ Γ)
      (blockMeanUnits (s := s)
        (fun z : Fin (n + 1) → ZMod (L * N') ↦
          torusCoarse L N' (z + fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
        (expPhaseC q (fun
            (D : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ)
            (z : Fin (n + 1) → ZMod (L * N')) ↦
            (contourSumₗ (fun ν : Fin (n + 1) ↦ torusCast (L ^ k * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ k * (L * N')) (((L ^ (k + 1) : ℕ) : ℤ) •
                blockIndex L (torusLift z + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
              (((L ^ k : ℕ) : ℤ) • torusLift z - ((L ^ (k + 1) : ℕ) : ℤ) •
                blockIndex L (torusLift z + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D))
          (pullback
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L ^ k * (L * N')))).toFun
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L ^ k * (L * N')))).dirs
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L ^ k * (L * N')))).sign
            (fun μ ↦ torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1 A)))
      b bL (((L ^ k : ℕ) : ℝ)⁻¹ * b ^ 2)
      (blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
          torusCoarse (L ^ k) (L * N')
            (v.1 + fun _ ↦ (((L ^ k / 2 : ℕ) : ℤ) : ZMod (L ^ k * (L * N')))))
        (expPhaseC q (fun
            (D : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ)
            (v : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1))) ↦
            (∑ j ∈ range k, contourSumₗ
              (fun ν : Fin (n + 1) ↦ torusCast (L ^ k * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ k * (L * N')) (((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
                (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ))))
              (((L ^ j : ℕ) : ℤ) • blockIndex (L ^ j)
                  (torusLift v.1 + fun _ ↦ ((L ^ j / 2 : ℕ) : ℤ)) -
                ((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
                  (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D))
          (pullback
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L ^ k * (L * N')))).toFun
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L ^ k * (L * N')))).dirs
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L ^ k * (L * N')))).sign
            (fun μ ↦ torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1 A)))
      (blockLiftUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
          torusCoarse (L ^ k) (L * N')
            (v.1 + fun _ ↦ (((L ^ k / 2 : ℕ) : ℤ) : ZMod (L ^ k * (L * N')))))
        (expPhaseC q (fun
            (D : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ)
            (v : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1))) ↦
            (∑ j ∈ range k, contourSumₗ
              (fun ν : Fin (n + 1) ↦ torusCast (L ^ k * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ k * (L * N')) (((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
                (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ))))
              (((L ^ j : ℕ) : ℤ) • blockIndex (L ^ j)
                  (torusLift v.1 + fun _ ↦ ((L ^ j / 2 : ℕ) : ℤ)) -
                ((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
                  (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D))
          (pullback
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L ^ k * (L * N')))).toFun
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L ^ k * (L * N')))).dirs
            ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L ^ k * (L * N')))).sign
            (fun μ ↦ torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1 A)))
      (fun y ↦ (blockedPropagatorC γ w ρ (torusCast (L ^ k * (L * N'))) L (L ^ k) M sc Γ
          ((L ^ k : ℕ) : ℝ)⁻¹ b bL (expLinkC q
            ((((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
              (torusCast_single (L ^ k * (L * N')))).pullbackEquiv ℂ 1).symm
              (pullback
                ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                  (torusCast_single (L ^ k * (L * N')))).toFun
                ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                  (torusCast_single (L ^ k * (L * N')))).dirs
                ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                  (torusCast_single (L ^ k * (L * N')))).sign
                (fun μ ↦ torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1 A)))
          (blockAverageUnits
            (fun v : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse (L ^ k) (L * N') v.1)
            (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * (L * N'))) L k torusLift)
              ((((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                (torusCast_single (L ^ k * (L * N')))).pullbackEquiv ℂ 1).symm
                (pullback
                  ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                    (torusCast_single (L ^ k * (L * N')))).toFun
                  ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                    (torusCast_single (L ^ k * (L * N')))).dirs
                  ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                    (torusCast_single (L ^ k * (L * N')))).sign
                  (fun μ ↦ torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1 A))))
          (blockLiftUnits
            (fun v : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse (L ^ k) (L * N') v.1)
            (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * (L * N'))) L k torusLift)
              ((((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                (torusCast_single (L ^ k * (L * N')))).pullbackEquiv ℂ 1).symm
                (pullback
                  ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                    (torusCast_single (L ^ k * (L * N')))).toFun
                  ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                    (torusCast_single (L ^ k * (L * N')))).dirs
                  ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                    (torusCast_single (L ^ k * (L * N')))).sign
                  (fun μ ↦ torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1 A))))
          (blockMeanUnits (torusCoarse L N') (expPhaseC q
            (coarseTransportMap (torusCast (L ^ k * (L * N'))) L k (L * N'))
              ((((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                (torusCast_single (L ^ k * (L * N')))).pullbackEquiv ℂ 1).symm
                (pullback
                  ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                    (torusCast_single (L ^ k * (L * N')))).toFun
                  ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                    (torusCast_single (L ^ k * (L * N')))).dirs
                  ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
                    (torusCast_single (L ^ k * (L * N')))).sign
                  (fun μ ↦ torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1 A))))
          X' Z y).submatrix
          ((chamberEquiv (MulAction.toPerm
            (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s))
          ((chamberEquiv (MulAction.toPerm
            (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr
              (Equiv.refl s))) =
      localDeterminantC γ w ρ (torusCast (L ^ k * (L * N'))) (torusCoarse (L ^ k) (L * N')) L
        (L ^ k) M sc Γ b bL q k torusLift (1 ⊗ₖ Γ)
        (blockMeanUnits (torusCoarse L N') (expPhaseC q
          (coarseTransportMap (torusCast (L ^ k * (L * N'))) L k (L * N')) A)) X' Z A := by
  obtain ⟨-, -, hko⟩ := LatticeGauge.dvd_odd_div_pow_of_mul_pow_dvd hL hdvd hodd
  have hks : L ^ k ∣ sc := (dvd_mul_left (L ^ k) L).trans hdvd
  have hsymm : ((((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
        (torusCast_single (L ^ k * (L * N')))).pullbackEquiv ℂ 1).symm
        (pullback
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single (L ^ k * (L * N')))).toFun
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single (L ^ k * (L * N')))).dirs
          ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
            (torusCast_single (L ^ k * (L * N')))).sign
          (fun μ ↦ torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1 A)) = A :=
    LinearEquiv.symm_apply_apply _ A
  have hΓc : ((1 : Matrix (Fin (n + 1) → ZMod (L * N')) (Fin (n + 1) → ZMod (L * N')) ℂ) ⊗ₖ
      Γ).submatrix ((Equiv.addRight fun _ : Fin (n + 1) ↦
        (((sc / L ^ k / 2 : ℕ) : ℤ) : ZMod (L * N'))).prodCongr (Equiv.refl s))
      ((Equiv.addRight fun _ : Fin (n + 1) ↦
        (((sc / L ^ k / 2 : ℕ) : ℤ) : ZMod (L * N'))).prodCongr (Equiv.refl s)) =
      (1 : Matrix (Fin (n + 1) → ZMod (L * N')) (Fin (n + 1) → ZMod (L * N')) ℂ) ⊗ₖ Γ := by
    rw [show ((Equiv.addRight fun _ : Fin (n + 1) ↦
        (((sc / L ^ k / 2 : ℕ) : ℤ) : ZMod (L * N'))).prodCongr (Equiv.refl s) : _ → _) =
        Prod.map (Equiv.addRight fun _ : Fin (n + 1) ↦
          (((sc / L ^ k / 2 : ℕ) : ℤ) : ZMod (L * N'))) id from rfl,
      ← kroneckerMap_submatrix_submatrix, submatrix_one_equiv, submatrix_id_id]
  rw [hsymm]
  conv_rhs => rw [localDeterminantC, ← localDeterminant_submatrix _ _ _ _ _ _ _ _
    ((Equiv.addRight fun _ : Fin (n + 1) ↦
      (((sc / L ^ k / 2 : ℕ) : ℤ) : ZMod (L * N'))).prodCongr (Equiv.refl s))
    ((chamberEquiv (MulAction.toPerm
            (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s))]
  rw [hΓc, submatrix_blockMeanUnits_coarseTransportMap_translate_half hL hdvd hodd q A,
    submatrix_blockAverageUnits_translate_half hL hks hko q A,
    submatrix_blockLiftUnits_translate_half hL hks hko q A]

/-! ### The centred operators of FBM1 Propositions 6.1–6.2 at the zero connection -/

omit [Fintype s] in
/-- **FBM1's centred level-zero operator at the zero connection is the zero-field operator of
`IsZeroRowConstant` at FBM1's centred translates `t j = ⌊L^j/2⌋`** (QED3.tex 31a47c5
eq:blocked-zero-operator l.6903–6908 at `k = 0`, centred blocks l.6884–6887): the
`F₀^c(C) + i y γ₅` of the centred FBM1 Propositions 6.1–6.2 (`F₀c` of
`exists_chargeCeiling_centred_expansion_add_seam_forall_level` and
`exists_chargeCeiling_centred_norm_symmetrizedTerm_add_sub_le_forall_level`: centred `L`-blocks
`torusCoarse L N' (· + ⌊L/2⌋)` and centred phases) is at `C = 0` the operator
`D_1 + b_L Π_L(1) + i y γ₅` of `IsZeroRowConstant` at `t = fun j ↦ L ^ j / 2` (unit blocks
translated by `t 0 = ⌊L^0/2⌋`, `L`-blocks by `t 1 = ⌊L^1/2⌋`): link field and phases one. -/
theorem centred_levelZeroOperator_zero_connection (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) (L N' : ℕ) [NeZero L] [NeZero N'] (M q : ℝ)
    (Γ : Matrix s s ℂ) (bL y : ℝ) :
    chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ w ρ M (expLinkC q 0) +
        (bL : ℂ) • blockMeanUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1 +
              fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
          (expPhaseC q (fun
              (D : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ)
              (v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1))) ↦
              (contourSumₗ
              (fun ν : Fin (n + 1) ↦ torusCast (L ^ 0 * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ 0 * (L * N'))
                ((L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
              (torusLift v.1 -
                (L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D)) 0) +
        ((y : ℂ) * I) • (1 ⊗ₖ Γ) =
      chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ w ρ M 1 + (bL : ℂ) • blockMeanUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N')
                (v.1 + fun _ ↦ (((L ^ 0 / 2 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N')))) +
              fun _ ↦ (((L ^ 1 / 2 : ℕ) : ℤ) : ZMod (L * N')))) 1 +
        ((y : ℂ) * I) • (1 ⊗ₖ Γ) := by
  have h0 : L ^ 0 / 2 = 0 := by norm_num
  rw [expLinkC_zero, expPhaseC_eq_one_of_eq_zero q (funext fun _ ↦ map_zero _), h0, pow_one]
  simp only [Nat.cast_zero, Int.cast_zero, ← Pi.zero_def, add_zero, Circle.coe_one, ← Pi.one_def]

omit [Fintype s] in
/-- **The relabelled cornered level-zero operator at the zero connection is the zero-field operator
of `IsZeroRowConstant` at FBM1's centred translates** (QED3.tex 31a47c5 eq:blocked-zero-operator
l.6903–6908 at `k = 0`, centred blocks l.6884–6887): the level-zero operator `F_y` of the centred
propagators `S^c_y(Z, C)` of the centred FBM1 Propositions 6.1–6.2 (`Kc`: the carrier's
`levelZeroPolymerKernel` at `(g*)⁻¹ C`, `g = blockSymm 1 1 ⌊sc/2⌋`, relabelled by the chamber lift
`Φ` of `g`) is, at `C = 0` and relabelled by `Φ`, the operator `D_1 + b_L Π_L(1) + i y γ₅` of
`IsZeroRowConstant` at `t = fun j ↦ L ^ j / 2` (`submatrix_levelZeroOperator_translate_half`,
`submatrix_prodCongr_one_kronecker`, `centred_levelZeroOperator_zero_connection`). -/
theorem submatrix_levelZeroDiracAt_zero_connection [Finite s] (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) {L N' sc : ℕ} [NeZero L] [NeZero N'] (hL : Odd L)
    (hdvd : L ∣ sc) (hodd : Odd (sc / L)) (M q : ℝ) (Γ : Matrix s s ℂ) (bL y : ℝ) :
    let ψ := (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
      (torusCast_single (L ^ 0 * (L * N')))
    (levelZeroDiracAt (torusCast (L ^ 0 * (L * N'))) γ w ρ M
        (expLinkC q ((ψ.pullbackEquiv ℂ 1).symm 0)) Γ
        (blockMeanUnits
          (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
          (expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
            ((ψ.pullbackEquiv ℂ 1).symm 0))) bL y).submatrix
        ((chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s)) =
      chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ w ρ M 1 + (bL : ℂ) • blockMeanUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N')
                (v.1 + fun _ ↦ (((L ^ 0 / 2 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N')))) +
              fun _ ↦ (((L ^ 1 / 2 : ℕ) : ℤ) : ZMod (L * N')))) 1 +
        ((y : ℂ) * I) • (1 ⊗ₖ Γ) := by
  intro ψ
  have hz : pullback
      ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
        (torusCast_single (L ^ 0 * (L * N')))).toFun
      ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
        (torusCast_single (L ^ 0 * (L * N')))).dirs
      ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
        (torusCast_single (L ^ 0 * (L * N')))).sign
      (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1
      (0 : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ) = 0 :=
    (ψ.pullbackEquiv ℂ 1).map_zero
  simp only [ψ, LinearEquiv.map_zero]
  rw [levelZeroDiracAt, submatrix_add, Pi.add_apply, Pi.add_apply,
    submatrix_levelZeroOperator_translate_half hL hdvd hodd γ w ρ M q (bL : ℂ) 0,
    submatrix_smul, Pi.smul_apply, Pi.smul_apply, submatrix_prodCongr_one_kronecker]
  rw [hz]
  exact centred_levelZeroOperator_zero_connection γ w ρ L N' M q Γ bL y

/-- **FBM1's centred blocked operator at the zero connection is the zero-field operator of
`IsZeroRowConstant` at FBM1's centred translates** (QED3.tex 31a47c5 eq:blocked-zero-operator
l.6903–6908 at `k ≥ 1`, centred blocks l.6884–6887): at every depth `k` and penalty coefficients
`c`, the blocked operator on the centred objects — the `F^c_∞(C)` (`Fc`, `c = a b_k` constant) of
the centred FBM1 Propositions 6.1–6.2: block maps of the centred `L^k`-blocks with the centred
phases `ψ^c = e^{i q τ^c_k C}`, coarse mean `P^c_L(C)` over the centred `L`-blocks with the centred
transports — is at `C = 0` the operator `F c` of `IsZeroRowConstant` at `t = fun j ↦ L ^ j / 2`:
link field and phases one. -/
theorem centred_blockedChamberDiracC_zero_connection (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) (L N' k : ℕ) [NeZero L] [NeZero N'] (M q : ℝ)
    (Γ : Matrix s s ℂ) (c : Bool × Bool → ℂ) :
    let βc : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1)) →
        Fin (n + 1) → ZMod (L * N') := fun v ↦ torusCoarse (L ^ k) (L * N')
      (v.1 + fun _ ↦ (((L ^ k / 2 : ℕ) : ℤ) : ZMod (L ^ k * (L * N'))))
    let ψc : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1)) → ℂˣ :=
      expPhaseC q (fun
          (D : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ)
          (v : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1))) ↦
          (∑ j ∈ range k, contourSumₗ
            (fun ν : Fin (n + 1) ↦ torusCast (L ^ k * (L * N')) (Pi.single ν 1))
            (torusCast (L ^ k * (L * N')) (((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
              (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ))))
            (((L ^ j : ℕ) : ℤ) • blockIndex (L ^ j)
                (torusLift v.1 + fun _ ↦ ((L ^ j / 2 : ℕ) : ℤ)) -
              ((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
                (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ)))).complexExtend
            (latticeLinkField D)) 0
    let Pc : Matrix ((Fin (n + 1) → ZMod (L * N')) × s) ((Fin (n + 1) → ZMod (L * N')) × s) ℂ :=
      blockMeanUnits (fun z : Fin (n + 1) → ZMod (L * N') ↦
          torusCoarse L N' (z + fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
        (expPhaseC q (fun
            (D : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ)
            (z : Fin (n + 1) → ZMod (L * N')) ↦
            (contourSumₗ (fun ν : Fin (n + 1) ↦ torusCast (L ^ k * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ k * (L * N')) (((L ^ (k + 1) : ℕ) : ℤ) •
                blockIndex L (torusLift z + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
              (((L ^ k : ℕ) : ℤ) • torusLift z - ((L ^ (k + 1) : ℕ) : ℤ) •
                blockIndex L (torusLift z + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D)) 0)
    blockedChamberDiracC γ w ρ (torusCast (L ^ k * (L * N'))) M (expLinkC q 0) (1 ⊗ₖ Γ)
        (blockLiftUnits βc ψc * blockAverageUnits βc ψc)
        (blockLiftUnits βc ψc * Pc * blockAverageUnits βc ψc) c =
      blockedChamberDiracC γ w ρ (torusCast (L ^ k * (L * N'))) M 1 (1 ⊗ₖ Γ)
        (blockLiftUnits (s := s) βc 1 * blockAverageUnits βc 1)
        (blockLiftUnits (s := s) βc 1 * blockMeanUnits (fun z : Fin (n + 1) → ZMod (L * N') ↦
            torusCoarse L N' (z + fun _ ↦ (((L ^ 1 / 2 : ℕ) : ℤ) : ZMod (L * N')))) 1 *
          blockAverageUnits βc 1) c := by
  intro βc ψc Pc
  have hψ : ψc = 1 := by
    refine expPhaseC_eq_one_of_eq_zero q (funext fun _ ↦ ?_)
    exact map_zero _
  have hP : Pc = blockMeanUnits (fun z : Fin (n + 1) → ZMod (L * N') ↦
      torusCoarse L N' (z + fun _ ↦ (((L ^ 1 / 2 : ℕ) : ℤ) : ZMod (L * N')))) 1 := by
    rw [pow_one]
    refine congrArg (blockMeanUnits (s := s) fun z : Fin (n + 1) → ZMod (L * N') ↦
      torusCoarse L N' (z + fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N')))) ?_
    refine expPhaseC_eq_one_of_eq_zero q (funext fun _ ↦ ?_)
    exact map_zero _
  rw [hψ, hP, expLinkC_zero]
  simp only [Circle.coe_one, ← Pi.one_def]

/-- **The relabelled cornered blocked operator at the zero connection is the zero-field operator
of `IsZeroRowConstant` at FBM1's centred translates** (QED3.tex 31a47c5 eq:blocked-zero-operator
l.6903–6908 at `k ≥ 1`, centred blocks l.6884–6887): at depth `k`, for odd `L`, `L L^k ∣ sc` with
`sc / (L L^k)` odd, `g = blockSymm 1 1 ⌊sc/2⌋` and its chamber lift `Φ`, the operator `F_y` of the
centred propagators `S^c_y(Z, C)` of the centred FBM1 Propositions 6.1–6.2 (`Gc`: the carrier's
`blockedPropagatorC` at `(g*)⁻¹ C` relabelled by `Φ`; its operator is the blocked operator below at
`c = blockPenaltyCoeffs ℓ₁⁻¹ b_k b_L y`) is, at `C = 0` and relabelled by `Φ`, the operator `F c` of
`IsZeroRowConstant` at `t = fun j ↦ L ^ j / 2` (`submatrix_blockedChamberDiracC_translate`,
`submatrix_blockAverageUnits_translate_half`, `submatrix_blockLiftUnits_translate_half`,
`submatrix_blockMeanUnits_coarseTransportMap_translate_half`,
`centred_blockedChamberDiracC_zero_connection`). -/
theorem submatrix_blockedChamberDiracC_zero_connection (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) {L N' k sc : ℕ} [NeZero L] [NeZero N'] (hL : Odd L)
    (hdvd : L * L ^ k ∣ sc) (hodd : Odd (sc / (L * L ^ k))) (M q : ℝ) (Γ : Matrix s s ℂ)
    (c : Bool × Bool → ℂ) :
    let ψ := (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
      (torusCast_single (L ^ k * (L * N')))
    let βc : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1)) →
        Fin (n + 1) → ZMod (L * N') := fun v ↦ torusCoarse (L ^ k) (L * N')
      (v.1 + fun _ ↦ (((L ^ k / 2 : ℕ) : ℤ) : ZMod (L ^ k * (L * N'))))
    (blockedChamberDiracC γ w ρ (torusCast (L ^ k * (L * N'))) M
        (expLinkC q ((ψ.pullbackEquiv ℂ 1).symm 0)) (1 ⊗ₖ Γ)
        (blockLiftUnits
            (fun v : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
              torusCoarse (L ^ k) (L * N') v.1)
            (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * (L * N'))) L k torusLift)
              ((ψ.pullbackEquiv ℂ 1).symm 0)) *
          blockAverageUnits
            (fun v : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
              torusCoarse (L ^ k) (L * N') v.1)
            (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * (L * N'))) L k torusLift)
              ((ψ.pullbackEquiv ℂ 1).symm 0)))
        (blockLiftUnits
            (fun v : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
              torusCoarse (L ^ k) (L * N') v.1)
            (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * (L * N'))) L k torusLift)
              ((ψ.pullbackEquiv ℂ 1).symm 0)) *
          blockMeanUnits (torusCoarse L N')
            (expPhaseC q (coarseTransportMap (torusCast (L ^ k * (L * N'))) L k (L * N'))
              ((ψ.pullbackEquiv ℂ 1).symm 0)) *
          blockAverageUnits
            (fun v : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
              torusCoarse (L ^ k) (L * N') v.1)
            (expPhaseC q (nestedPhaseMap (torusCast (L ^ k * (L * N'))) L k torusLift)
              ((ψ.pullbackEquiv ℂ 1).symm 0))) c).submatrix
        ((chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl s)) =
      blockedChamberDiracC γ w ρ (torusCast (L ^ k * (L * N'))) M 1 (1 ⊗ₖ Γ)
        (blockLiftUnits (s := s) βc 1 * blockAverageUnits βc 1)
        (blockLiftUnits (s := s) βc 1 * blockMeanUnits (fun z : Fin (n + 1) → ZMod (L * N') ↦
            torusCoarse L N' (z + fun _ ↦ (((L ^ 1 / 2 : ℕ) : ℤ) : ZMod (L * N')))) 1 *
          blockAverageUnits βc 1) c := by
  intro ψ βc
  obtain ⟨-, -, hko⟩ := LatticeGauge.dvd_odd_div_pow_of_mul_pow_dvd hL hdvd hodd
  have hks : L ^ k ∣ sc := (dvd_mul_left (L ^ k) L).trans hdvd
  have hz : pullback
      ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
        (torusCast_single (L ^ k * (L * N')))).toFun
      ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
        (torusCast_single (L ^ k * (L * N')))).dirs
      ((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
        (torusCast_single (L ^ k * (L * N')))).sign
      (fun μ ↦ torusCast (L ^ k * (L * N')) (Pi.single μ 1)) 1
      (0 : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ) = 0 :=
    (ψ.pullbackEquiv ℂ 1).map_zero
  have hQ := submatrix_blockAverageUnits_translate_half (n := n) (s := s) (N' := N') hL hks hko
    q 0
  have hQ' := submatrix_blockLiftUnits_translate_half (n := n) (s := s) (N' := N') hL hks hko
    q 0
  have hP := submatrix_blockMeanUnits_coarseTransportMap_translate_half (n := n) (s := s) (N' := N')
    hL hdvd hodd q 0
  simp only [ψ, LinearEquiv.map_zero]
  rw [submatrix_blockedChamberDiracC_translate γ w ρ M q _ Γ _ hQ hQ' hP c 0, hz]
  exact centred_blockedChamberDiracC_zero_connection γ w ρ L N' k M q Γ c

/-- **FBM1's eq:zero-row-bounds at level zero, at the operators of the centred FBM1
Propositions 6.1–6.2 at the zero connection** (QED3.tex 31a47c5 eq:zero-row-bounds l.7146–7161 at
`k = 0`, `w_0(y) = (1 + |y|)⁻¹`, and the kernel row norm `N_γ^ker` of l.7158–7161 of the kernel
`48 F⁻¹` of the chamber measure, l.6450–6452): if `γd`, `a'`
are a zero-row constant on FBM1's centred blocks (the conjunct
`∀ t, IsZeroRowConstant ρ L αh γd a' t` at `t = fun j ↦ L ^ j / 2` of
`exists_chargeCeiling_centred_expansion_add_seam_forall_level` and
`exists_chargeCeiling_centred_norm_symmetrizedTerm_add_sub_le_forall_level`), then the centred
`F₀^c(0) + i y γ₅` of those statements (`F₀c` at `C = 0`, any charge `e`) is invertible and its
inverse satisfies `N_γ ≤ a' (1 + |y|)⁻¹` and `N_γ^ker(48 F⁻¹) ≤ a' (1 + |y|)⁻¹` over FBM1's
centred unit blocks (`centred_levelZeroOperator_zero_connection`, the conjunct at the periodic
character `IsZeroRowConstant.periodic_levelZero`). -/
theorem IsZeroRowConstant.centred_levelZero_zero_connection {ρ : ℝ} {L : ℕ} [NeZero L]
    {αh γd a' : ℝ} (h : IsZeroRowConstant ρ L αh γd a' (fun j ↦ L ^ j / 2)) (N' : ℕ) [NeZero N']
    {m : ℝ} (hm : 0 ≤ m) (e y : ℝ) :
    let β : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) → Fin 3 → ZMod (L * N') :=
      fun v ↦ torusCoarse (L ^ 0) (L * N')
        (v.1 + fun _ ↦ (((L ^ 0 / 2 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N'))))
    let F : Matrix
        (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
        (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
      chamberDiracC (torusCast (L ^ 0 * (L * N'))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          (expLinkC e 0) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1 +
              fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
          (expPhaseC e (fun (D : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ)
              (v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ↦ (contourSumₗ
              (fun ν : Fin 3 ↦ torusCast (L ^ 0 * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ 0 * (L * N'))
                ((L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
              (torusLift v.1 -
                (L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D)) 0) +
        ((y : ℂ) * I) • (1 ⊗ₖ fromBlocks 0 1 1 0)
    IsUnit F ∧
      (letI := Matrix.piEuclideanOpNormedAddCommGroup (𝕜 := ℂ)
          (m := (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
          (n := (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
          (s := Fin 2 ⊕ Fin 2) (s' := Fin 2 ⊕ Fin 2);
        (weightedRowNorm (expWeight γd fun z z' : Fin 3 → ZMod (L * N') ↦
            (ZMod.torusSupDist z z' : ℝ))
          (of (blockNorm
            (fun x : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2) ↦ β x.1)
            (fun x : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2) ↦ β x.1) F⁻¹)) : ℝ)) ≤ a' * (1 + |y|)⁻¹ ∧
      (letI : NormedAddCommGroup (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :=
          Matrix.instL2OpNormedAddCommGroup;
        letI := Matrix.normedAddCommGroup
          (m := (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
          (n := (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
          (α := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ);
        (weightedRowNorm (expWeight γd fun z z' : Fin 3 → ZMod (L * N') ↦
            (ZMod.torusSupDist z z' : ℝ))
          (of (blockNorm β β ((Matrix.comp _ _ (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).symm
            ((48 : ℂ) • F⁻¹)))) : ℝ)) ≤ a' * (1 + |y|)⁻¹ := by
  intro β F
  have hF : F = _ := centred_levelZeroOperator_zero_connection
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ L N'
    (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) e (fromBlocks 0 1 1 0)
    (L : ℝ)⁻¹ y
  clear_value F
  subst hF
  exact h.periodic_levelZero ρ N' m hm y

/-- **FBM1's eq:zero-row-bounds at every depth `k₀ ≥ 1`, at the operators of the centred FBM1
Propositions 6.1–6.2 at the zero connection** (QED3.tex 31a47c5 eq:zero-row-bounds l.7146–7161,
`w_k = 1`, both bounds, `y ∈ ℝ` and `y = ∞`): if `γd`, `a'` are a zero-row constant on FBM1's
centred blocks (the conjunct `∀ t, IsZeroRowConstant ρ L αh γd a' t` of the centred finals at
`t = fun j ↦ L ^ j / 2`), then for every penalty coefficient
`c = blockPenaltyCoeffs ℓ₁⁻¹ b_k b_L y` and `c = ℓ₁⁻¹ b_k` (`y = ∞`) the centred blocked operator
`F^c(0)` of those statements (`Fc` at `C = 0` with `c` in place of `ℓ₁⁻¹ b_k`, any charge `e`:
centred block maps, centred phases and coarse mean) is invertible, `N_γ(ℓ₁⁻¹ F^c(0)⁻¹) ≤ a'` and
`N_γ(ℓ₁⁻¹ δ_{α,0} F^c(0)⁻¹) ≤ a'` for every family of pairs with `d_X ≤ 1`, over FBM1's centred
unit blocks
(`centred_blockedChamberDiracC_zero_connection`, the conjunct at the periodic character
`IsZeroRowConstant.periodic_pos_level`; the propagators' operators relabelled are the same,
`submatrix_blockedChamberDiracC_zero_connection`). -/
theorem IsZeroRowConstant.centred_pos_level_zero_connection {ρ : ℝ} {L : ℕ} [NeZero L]
    {αh γd a' : ℝ} (h : IsZeroRowConstant ρ L αh γd a' (fun j ↦ L ^ j / 2)) (N' k₀ : ℕ)
    [NeZero N'] (hk₀ : 1 ≤ k₀) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / (L ^ k₀ : ℕ)) (e : ℝ) :
    let β₁ : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) → Fin 3 → ZMod (L * N') :=
      fun v ↦ torusCoarse (L ^ k₀) (L * N')
        (v.1 + fun _ ↦ (((L ^ k₀ / 2 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N'))))
    let ψc : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) → ℂˣ :=
      expPhaseC e (fun (D : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ)
          (v : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ↦
          (∑ j ∈ range k₀, contourSumₗ
            (fun ν : Fin 3 ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single ν 1))
            (torusCast (L ^ k₀ * (L * N')) (((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
              (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ))))
            (((L ^ j : ℕ) : ℤ) • blockIndex (L ^ j)
                (torusLift v.1 + fun _ ↦ ((L ^ j / 2 : ℕ) : ℤ)) -
              ((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
                (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ)))).complexExtend
            (latticeLinkField D)) 0
    let Pc : Matrix ((Fin 3 → ZMod (L * N')) × (Fin 2 ⊕ Fin 2))
        ((Fin 3 → ZMod (L * N')) × (Fin 2 ⊕ Fin 2)) ℂ :=
      blockMeanUnits (fun z : Fin 3 → ZMod (L * N') ↦
          torusCoarse L N' (z + fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
        (expPhaseC e (fun (D : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ)
            (z : Fin 3 → ZMod (L * N')) ↦
            (contourSumₗ (fun ν : Fin 3 ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ k₀ * (L * N')) (((L ^ (k₀ + 1) : ℕ) : ℤ) •
                blockIndex L (torusLift z + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
              (((L ^ k₀ : ℕ) : ℤ) • torusLift z - ((L ^ (k₀ + 1) : ℕ) : ℤ) •
                blockIndex L (torusLift z + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D)) 0)
    let F : (Bool × Bool → ℂ) → Matrix
        (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
        (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun c ↦ blockedChamberDiracC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
        (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e 0)
        (1 ⊗ₖ fromBlocks 0 1 1 0)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2) β₁ ψc * blockAverageUnits β₁ ψc)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2) β₁ ψc * Pc * blockAverageUnits β₁ ψc) c
    let P : (Bool × Bool → ℂ) → Prop := fun c ↦ IsUnit (F c) ∧
      (letI := Matrix.piEuclideanOpNormedAddCommGroup (𝕜 := ℂ)
          (m := (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3))
          (n := (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3))
          (s := Fin 2 ⊕ Fin 2) (s' := Fin 2 ⊕ Fin 2);
        (weightedRowNorm (expWeight γd fun z z' : Fin 3 → ZMod (L * N') ↦
            (ZMod.torusSupDist z z' : ℝ))
          (of (blockNorm
            (fun x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2) ↦ β₁ x.1)
            (fun x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2) ↦ β₁ x.1) (((L ^ k₀ : ℕ) : ℝ)⁻¹ • (F c)⁻¹))) : ℝ)) ≤ a' ∧
      ∀ (Q : Type) [Fintype Q]
        (fst snd : Q → (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)),
        (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ L ^ k₀) →
        (letI := Matrix.piEuclideanOpNormedAddCommGroup (𝕜 := ℂ) (m := Q)
            (n := (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3))
            (s := Fin 2 ⊕ Fin 2) (s' := Fin 2 ⊕ Fin 2);
          (weightedRowNorm (expWeight γd fun z z' : Fin 3 → ZMod (L * N') ↦
              (ZMod.torusSupDist z z' : ℝ))
            (of (blockNorm (fun r : Q × (Fin 2 ⊕ Fin 2) ↦ β₁ (fst r.1))
              (fun x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
                (Fin 2 ⊕ Fin 2) ↦ β₁ x.1)
              (((L ^ k₀ : ℕ) : ℝ)⁻¹ • (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2) fst snd
                (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / (L ^ k₀ : ℕ)) ^ αh)
                (1 : Q → ℂ) * (F c)⁻¹)))) : ℝ)) ≤ a'
    (∀ y : ℝ, P (blockPenaltyCoeffs ((L ^ k₀ : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ y)) ∧
      P fun _ ↦ ((((L ^ k₀ : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k₀ : ℝ) : ℂ) := by
  intro β₁ ψc Pc F P
  have hF : F = _ := funext fun c ↦ centred_blockedChamberDiracC_zero_connection
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ L N' k₀
    (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) e (fromBlocks 0 1 1 0) c
  clear_value F
  subst hF
  exact h.periodic_pos_level ρ N' k₀ hk₀ m hm0 hm1

/-- **FBM1's eq:zero-row-bounds at level zero, at the operators of the centred FBM1
Propositions 6.1–6.2 at the boundary character** (QED3.tex 31a47c5 eq:zero-row-bounds l.7146–7161
at `k = 0`, `w_0(y) = (1 + |y|)⁻¹`, the kernel row norm `N_γ^ker` of l.7158–7161 of the kernel
`48 F⁻¹` of the chamber measure, l.6450–6452, at the unitary
characters of l.6427–6430): if `γd`, `a'` are a zero-row constant at the carrier's cornered blocks
(`IsZeroRowConstant` at `t = 0`, an instance of the conjunct `∀ t, IsZeroRowConstant ρ L αh γd a' t`
of the centred finals), then for odd `L`, `L ∣ sc` with `sc / L` odd, every charge `e` and every
`α`, the centred `F₀^c(B_χ) + i y γ₅` of those statements at the seam connection on the centred
fundamental domain `B_χ = g* (seam α)` (`g = blockSymm 1 1 ⌊sc/2⌋`; the centred `L`-blocks, the
centred phases of `B_χ`) is invertible and its inverse satisfies `N_γ ≤ a' (1 + |y|)⁻¹` and
`N_γ^ker(48 F⁻¹) ≤ a' (1 + |y|)⁻¹` over FBM1's centred unit blocks. Proof: relabelled by the
chamber lift `Φ` of `g` this operator is the carrier's cornered `F₀(seam α) + i y γ₅`
(`submatrix_levelZeroOperator_translate_half`, `submatrix_prodCongr_one_kronecker`), which is the
conjunct's operator at `t = 0` and the character `e • α` (`levelZeroDiracAt_seam_connection`), and
`N_γ` and the entry row norm (homogeneous: `Matrix.weightedRowNorm_blockNorm_comp_symm_smul`) do
not see the relabelling (`Φ` translates the unit blocks by `⌊sc/2⌋`,
`torusCoarse_blockSymm_one_one_smul_half`, and the sup distance is translation invariant:
`Matrix.weightedRowNorm_blockNorm_piEuclidean_submatrix_prodCongr`,
`Matrix.weightedRowNorm_blockNorm_comp_symm_submatrix_prodCongr`). At `α = 0` this is
`IsZeroRowConstant.centred_levelZero_zero_connection` with the hypothesis at `t = 0`. -/
theorem IsZeroRowConstant.centred_levelZero_seam_connection {ρ : ℝ} {L : ℕ} [NeZero L]
    {αh γd a' : ℝ} (h : IsZeroRowConstant ρ L αh γd a' fun _ ↦ 0) (N' : ℕ) [NeZero N']
    {sc : ℕ} (hL : Odd L) (hdvd : L ∣ sc) (hodd : Odd (sc / L)) {m : ℝ} (hm : 0 ≤ m)
    (e y : ℝ) (α : Set.powersetCard (Fin 3) 1 → ℝ) :
    let β : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) → Fin 3 → ZMod (L * N') :=
      fun v ↦ torusCoarse (L ^ 0) (L * N')
        (v.1 + fun _ ↦ (((L ^ 0 / 2 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N'))))
    let ψ := (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
      (torusCast_single (L ^ 0 * (L * N')))
    let Bχ : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ :=
      pullback ψ.toFun ψ.dirs ψ.sign (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1
        fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)
    let F : Matrix
        (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
        (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
      chamberDiracC (torusCast (L ^ 0 * (L * N'))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          (expLinkC e Bχ) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1 +
              fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
          (expPhaseC e (fun (D : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ)
              (v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ↦ (contourSumₗ
              (fun ν : Fin 3 ↦ torusCast (L ^ 0 * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ 0 * (L * N'))
                ((L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
              (torusLift v.1 -
                (L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D)) Bχ) +
        ((y : ℂ) * I) • (1 ⊗ₖ fromBlocks 0 1 1 0)
    IsUnit F ∧
      (letI := Matrix.piEuclideanOpNormedAddCommGroup (𝕜 := ℂ)
          (m := (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
          (n := (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
          (s := Fin 2 ⊕ Fin 2) (s' := Fin 2 ⊕ Fin 2);
        (weightedRowNorm (expWeight γd fun z z' : Fin 3 → ZMod (L * N') ↦
            (ZMod.torusSupDist z z' : ℝ))
          (of (blockNorm
            (fun x : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2) ↦ β x.1)
            (fun x : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2) ↦ β x.1) F⁻¹)) : ℝ)) ≤ a' * (1 + |y|)⁻¹ ∧
      (letI : NormedAddCommGroup (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :=
          Matrix.instL2OpNormedAddCommGroup;
        letI := Matrix.normedAddCommGroup
          (m := (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
          (n := (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
          (α := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ);
        (weightedRowNorm (expWeight γd fun z z' : Fin 3 → ZMod (L * N') ↦
            (ZMod.torusSupDist z z' : ℝ))
          (of (blockNorm β β ((Matrix.comp _ _ (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).symm
            ((48 : ℂ) • F⁻¹)))) : ℝ)) ≤ a' * (1 + |y|)⁻¹ := by
  intro β ψ Bχ F
  have h1 := submatrix_levelZeroOperator_translate_half (n := 2) (s := Fin 2 ⊕ Fin 2) (N' := N')
    hL hdvd hodd (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
    (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) e (((L : ℝ)⁻¹ : ℝ) : ℂ)
    (fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ))
  have h2 := levelZeroDiracAt_seam_connection (n := 2) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
    ![6, 6 * √2, 6 * √2, 6] ρ L N' (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) e
    (fromBlocks 0 1 1 0) (L : ℝ)⁻¹ y α
  have h3 := submatrix_prodCongr_one_kronecker (n := 2)
    (MulAction.toPerm (β := Fin 3 → ZMod (L ^ 0 * (L * N')))
      (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1
    (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
  have hF : F = (levelZeroDiracAt (torusCast (L ^ 0 * (L * N')))
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
      (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
      (expLinkC e fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ))
      (fromBlocks 0 1 1 0)
      (blockMeanUnits
        (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
          torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
        (expPhaseC e (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
          fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ))) (L : ℝ)⁻¹ y).submatrix
      ((chamberEquiv (MulAction.toPerm
        (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl _))
      ((chamberEquiv (MulAction.toPerm
        (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl _)) := by
    rw [levelZeroDiracAt, submatrix_add, Pi.add_apply, Pi.add_apply, submatrix_smul, Pi.smul_apply,
      Pi.smul_apply, h3, h1]
  rw [h2] at hF
  have H := h.1 N' m hm y (e • α)
  have hodd0 : Odd (sc / L ^ 0) := by
    rw [pow_zero, Nat.div_one, ← Nat.mul_div_cancel' hdvd]
    exact hL.mul hodd
  have hp : ∀ a : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3),
      torusCoarse (L ^ 0) (L * N') ((chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1 a).1 +
          fun _ ↦ (((0 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N')))) =
        Equiv.addRight (fun _ ↦ (((sc / L ^ 0 / 2 : ℕ) : ℤ) : ZMod (L * N'))) (β a) := fun a ↦ by
    simp only [Nat.cast_zero, Int.cast_zero, ← Pi.zero_def, add_zero, Equiv.coe_addRight]
    exact torusCoarse_blockSymm_one_one_smul_half (n := 2) hL (one_dvd _) hodd0 a.1
  have hw : ∀ z z' : Fin 3 → ZMod (L * N'),
      expWeight γd (fun z z' : Fin 3 → ZMod (L * N') ↦ (ZMod.torusSupDist z z' : ℝ))
        (Equiv.addRight (fun _ ↦ (((sc / L ^ 0 / 2 : ℕ) : ℤ) : ZMod (L * N'))) z)
        (Equiv.addRight (fun _ ↦ (((sc / L ^ 0 / 2 : ℕ) : ℤ) : ZMod (L * N'))) z') =
      expWeight γd (fun z z' : Fin 3 → ZMod (L * N') ↦ (ZMod.torusSupDist z z' : ℝ)) z z' :=
    fun z z' ↦ NNReal.eq (by
      rw [coe_expWeight, coe_expWeight, Equiv.coe_addRight, ZMod.torusSupDist_add_right])
  rw [hF]
  refine ⟨(Matrix.isUnit_submatrix_equiv _ _).2 H.1, ?_, ?_⟩
  · rw [Matrix.inv_submatrix_equiv]
    refine (congrArg NNReal.toReal
      (Matrix.weightedRowNorm_blockNorm_piEuclidean_submatrix_prodCongr (s := Fin 2 ⊕ Fin 2)
        (s' := Fin 2 ⊕ Fin 2) _ _ hw (chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1) (chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1)
        (p := fun v ↦ torusCoarse (L ^ 0) (L * N')
          (v.1 + fun _ ↦ (((0 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N')))))
        (q := fun v ↦ torusCoarse (L ^ 0) (L * N')
          (v.1 + fun _ ↦ (((0 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N')))))
        (p' := β) (q' := β) hp hp _)).trans_le ?_
    exact H.2.1
  · rw [Matrix.inv_submatrix_equiv]
    refine (congrArg NNReal.toReal
      (Matrix.weightedRowNorm_blockNorm_comp_symm_smul _ _ _ (48 : ℂ) _)).trans_le ?_
    refine (congrArg (fun r ↦ ((‖(48 : ℂ)‖₊ * r : NNReal) : ℝ))
      (Matrix.weightedRowNorm_blockNorm_comp_symm_submatrix_prodCongr (s := Fin 2 ⊕ Fin 2)
        (s' := Fin 2 ⊕ Fin 2) _ _ hw (chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1) (chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1)
        (p := fun v ↦ torusCoarse (L ^ 0) (L * N')
          (v.1 + fun _ ↦ (((0 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N')))))
        (q := fun v ↦ torusCoarse (L ^ 0) (L * N')
          (v.1 + fun _ ↦ (((0 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N')))))
        (p' := β) (q' := β) hp hp _)).trans_le ?_
    exact (congrArg NNReal.toReal
      (Matrix.weightedRowNorm_blockNorm_comp_symm_smul _ _ _ (48 : ℂ) _)).symm.trans_le H.2.2

/-- **FBM1's eq:zero-row-bounds at every depth `k₀ ≥ 1`, at the operators of the centred FBM1
Propositions 6.1–6.2 at the boundary character** (QED3.tex 31a47c5 eq:zero-row-bounds
l.7146–7161, `w_k = 1`, both bounds, `y ∈ ℝ` and `y = ∞`, at the unitary characters of
l.6427–6430): if `γd`, `a'` are a zero-row constant at the carrier's cornered blocks
(`IsZeroRowConstant` at `t = 0`, an instance of the conjunct of the centred finals), then for odd
`L`, `L L^{k₀} ∣ sc` with `sc / (L L^{k₀})` odd, every charge `e`, every `α`, and the penalty
coefficients `c = blockPenaltyCoeffs ℓ₁⁻¹ b_k b_L y` and `c = ℓ₁⁻¹ b_k` (`y = ∞`), the centred
blocked operator `F^c(B_χ)` of those statements (`B_χ = g* (seam α)`, `g = blockSymm 1 1 ⌊sc/2⌋`;
centred block maps with the centred phases of `B_χ`, the centred coarse mean with the centred
transports of `B_χ`) is invertible, `N_γ(ℓ₁⁻¹ F^c(B_χ)⁻¹) ≤ a'` and
`N_γ(ℓ₁⁻¹ δ_{α,0} F^c(B_χ)⁻¹) ≤ a'` for every family of pairs with `d_X ≤ 1` over FBM1's centred
unit blocks, the Hölder quotient carrying the seam transport of `B_χ`
(`e^{i ∑_μ e α_μ ⌊(x̂_μ + d_μ)/R⌋}`, `x̂` the representative of the first site translated by
`⌊sc/2⌋`, `d` the shortest displacement to the second). Proof:
relabelled by the chamber lift `Φ` of `g` this operator is the carrier's cornered blocked operator
at `seam α` (`submatrix_blockedChamberDiracC_translate`,
`submatrix_blockAverageUnits_translate_half`, `submatrix_blockLiftUnits_translate_half`,
`submatrix_blockMeanUnits_coarseTransportMap_translate_half`), which is the conjunct's operator at
`t = 0` and the character `e • α` (`blockedChamberDiracC_seam_connection`); the pairs relabelled
by `Φ` have the same scales and transports (`Matrix.holderQuotient_eq_submatrix_comp`,
`ZMod.torusSupDist_add_right`), and `N_γ` does not see the relabelling
(`Matrix.weightedRowNorm_blockNorm_piEuclidean_submatrix_prodCongr`). -/
theorem IsZeroRowConstant.centred_pos_level_seam_connection {ρ : ℝ} {L : ℕ} [NeZero L]
    {αh γd a' : ℝ} (h : IsZeroRowConstant ρ L αh γd a' fun _ ↦ 0) (N' k₀ : ℕ) [NeZero N']
    (hk₀ : 1 ≤ k₀) {sc : ℕ} (hL : Odd L) (hdvd : L * L ^ k₀ ∣ sc)
    (hodd : Odd (sc / (L * L ^ k₀))) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / (L ^ k₀ : ℕ))
    (e : ℝ) (α : Set.powersetCard (Fin 3) 1 → ℝ) :
    let ψ := (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
      (torusCast_single (L ^ k₀ * (L * N')))
    let Bχ : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ :=
      pullback ψ.toFun ψ.dirs ψ.sign (fun μ ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single μ 1)) 1
        fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ)
    let β₁ : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) → Fin 3 → ZMod (L * N') :=
      fun v ↦ torusCoarse (L ^ k₀) (L * N')
        (v.1 + fun _ ↦ (((L ^ k₀ / 2 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N'))))
    let ψc : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) → ℂˣ :=
      expPhaseC e (fun (D : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ)
          (v : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ↦
          (∑ j ∈ range k₀, contourSumₗ
            (fun ν : Fin 3 ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single ν 1))
            (torusCast (L ^ k₀ * (L * N')) (((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
              (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ))))
            (((L ^ j : ℕ) : ℤ) • blockIndex (L ^ j)
                (torusLift v.1 + fun _ ↦ ((L ^ j / 2 : ℕ) : ℤ)) -
              ((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
                (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ)))).complexExtend
            (latticeLinkField D)) Bχ
    let Pc : Matrix ((Fin 3 → ZMod (L * N')) × (Fin 2 ⊕ Fin 2))
        ((Fin 3 → ZMod (L * N')) × (Fin 2 ⊕ Fin 2)) ℂ :=
      blockMeanUnits (fun z : Fin 3 → ZMod (L * N') ↦
          torusCoarse L N' (z + fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
        (expPhaseC e (fun (D : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ)
            (z : Fin 3 → ZMod (L * N')) ↦
            (contourSumₗ (fun ν : Fin 3 ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ k₀ * (L * N')) (((L ^ (k₀ + 1) : ℕ) : ℤ) •
                blockIndex L (torusLift z + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
              (((L ^ k₀ : ℕ) : ℤ) • torusLift z - ((L ^ (k₀ + 1) : ℕ) : ℤ) •
                blockIndex L (torusLift z + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D)) Bχ)
    let F : (Bool × Bool → ℂ) → Matrix
        (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
        (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun c ↦ blockedChamberDiracC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
        (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e Bχ)
        (1 ⊗ₖ fromBlocks 0 1 1 0)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2) β₁ ψc * blockAverageUnits β₁ ψc)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2) β₁ ψc * Pc * blockAverageUnits β₁ ψc) c
    let P : (Bool × Bool → ℂ) → Prop := fun c ↦ IsUnit (F c) ∧
      (letI := Matrix.piEuclideanOpNormedAddCommGroup (𝕜 := ℂ)
          (m := (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3))
          (n := (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3))
          (s := Fin 2 ⊕ Fin 2) (s' := Fin 2 ⊕ Fin 2);
        (weightedRowNorm (expWeight γd fun z z' : Fin 3 → ZMod (L * N') ↦
            (ZMod.torusSupDist z z' : ℝ))
          (of (blockNorm
            (fun x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2) ↦ β₁ x.1)
            (fun x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2) ↦ β₁ x.1) (((L ^ k₀ : ℕ) : ℝ)⁻¹ • (F c)⁻¹))) : ℝ)) ≤ a' ∧
      ∀ (Q : Type) [Fintype Q]
        (fst snd : Q → (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)),
        (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ L ^ k₀) →
        (letI := Matrix.piEuclideanOpNormedAddCommGroup (𝕜 := ℂ) (m := Q)
            (n := (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3))
            (s := Fin 2 ⊕ Fin 2) (s' := Fin 2 ⊕ Fin 2);
          (weightedRowNorm (expWeight γd fun z z' : Fin 3 → ZMod (L * N') ↦
              (ZMod.torusSupDist z z' : ℝ))
            (of (blockNorm (fun r : Q × (Fin 2 ⊕ Fin 2) ↦ β₁ (fst r.1))
              (fun x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
                (Fin 2 ⊕ Fin 2) ↦ β₁ x.1)
              (((L ^ k₀ : ℕ) : ℝ)⁻¹ • (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2) fst snd
                (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / (L ^ k₀ : ℕ)) ^ αh)
                (fun q ↦ (Circle.exp (∑ μ, (e • α) (Set.powersetCard.ofSingleton μ) *
                  ((((((fst q).1 μ +
                    (((sc / 2 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))).val : ℤ) +
                    ((snd q).1 μ - (fst q).1 μ).valMinAbs) /
                      ((L ^ k₀ * (L * N') : ℕ) : ℤ) : ℤ) : ℝ)) : ℂ)) * (F c)⁻¹)))) : ℝ)) ≤ a'
    (∀ y : ℝ, P (blockPenaltyCoeffs ((L ^ k₀ : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ y)) ∧
      P fun _ ↦ ((((L ^ k₀ : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k₀ : ℝ) : ℂ) := by
  intro ψ Bχ β₁ ψc Pc F P
  obtain ⟨-, -, hko⟩ := LatticeGauge.dvd_odd_div_pow_of_mul_pow_dvd hL hdvd hodd
  have hks : L ^ k₀ ∣ sc := (dvd_mul_left (L ^ k₀) L).trans hdvd
  have hQ := submatrix_blockAverageUnits_translate_half (n := 2) (s := Fin 2 ⊕ Fin 2) (N' := N')
    hL hks hko e (fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ))
  have hQ' := submatrix_blockLiftUnits_translate_half (n := 2) (s := Fin 2 ⊕ Fin 2) (N' := N')
    hL hks hko e (fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ))
  have hP := submatrix_blockMeanUnits_coarseTransportMap_translate_half (n := 2)
    (s := Fin 2 ⊕ Fin 2) (N' := N') hL hdvd hodd e
    (fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ))
  have hT : ∀ c, _ := fun c ↦ submatrix_blockedChamberDiracC_translate
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
    (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) e _ (fromBlocks 0 1 1 0) _ hQ hQ'
    hP c (fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ))
  have hS : ∀ c, _ := fun c ↦ blockedChamberDiracC_seam_connection (n := 2)
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ L N' k₀
    (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) e (fromBlocks 0 1 1 0) c α
  have hsite : ∀ a : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3),
      (chamberEquiv (MulAction.toPerm
        (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1 a).1 =
        a.1 + fun _ ↦ (((sc / 2 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N'))) := fun a ↦ by
    rw [chamberEquiv_apply, chamberMap, MulAction.toPerm_apply, blockSymm_one_one_smul]
  have hp : ∀ a : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3),
      torusCoarse (L ^ k₀) (L * N') ((chamberEquiv (MulAction.toPerm
          (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1 a).1 +
          fun _ ↦ (((0 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))) =
        Equiv.addRight (fun _ ↦ (((sc / L ^ k₀ / 2 : ℕ) : ℤ) : ZMod (L * N'))) (β₁ a) :=
    fun a ↦ by
      simp only [Nat.cast_zero, Int.cast_zero, ← Pi.zero_def, add_zero, Equiv.coe_addRight]
      exact torusCoarse_blockSymm_one_one_smul_half (n := 2) hL hks hko a.1
  have hw : ∀ z z' : Fin 3 → ZMod (L * N'),
      expWeight γd (fun z z' : Fin 3 → ZMod (L * N') ↦ (ZMod.torusSupDist z z' : ℝ))
        (Equiv.addRight (fun _ ↦ (((sc / L ^ k₀ / 2 : ℕ) : ℤ) : ZMod (L * N'))) z)
        (Equiv.addRight (fun _ ↦ (((sc / L ^ k₀ / 2 : ℕ) : ℤ) : ZMod (L * N'))) z') =
      expWeight γd (fun z z' : Fin 3 → ZMod (L * N') ↦ (ZMod.torusSupDist z z' : ℝ)) z z' :=
    fun z z' ↦ NNReal.eq (by
      rw [coe_expWeight, coe_expWeight, Equiv.coe_addRight, ZMod.torusSupDist_add_right])
  have hs : ∀ (r : ℝ) (Y : Matrix
      (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
      (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ),
      r • Y.submatrix
          ((chamberEquiv (MulAction.toPerm
            (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl _))
          ((chamberEquiv (MulAction.toPerm
            (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl _)) =
        (r • Y).submatrix
          ((chamberEquiv (MulAction.toPerm
            (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl _))
          ((chamberEquiv (MulAction.toPerm
            (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl _)) :=
    fun r Y ↦ by
      ext; rfl
  have key : ∀ (c : Bool × Bool → ℂ) (X : Matrix
      (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
      (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ),
      IsUnit X →
      (letI := Matrix.piEuclideanOpNormedAddCommGroup (𝕜 := ℂ)
          (m := (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3))
          (n := (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3))
          (s := Fin 2 ⊕ Fin 2) (s' := Fin 2 ⊕ Fin 2);
        (weightedRowNorm (expWeight γd fun z z' : Fin 3 → ZMod (L * N') ↦
            (ZMod.torusSupDist z z' : ℝ))
          (of (blockNorm
            (fun x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2) ↦ torusCoarse (L ^ k₀) (L * N')
                (x.1.1 + fun _ ↦ (((0 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))))
            (fun x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2) ↦ torusCoarse (L ^ k₀) (L * N')
                (x.1.1 + fun _ ↦ (((0 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))))
            (((L ^ k₀ : ℕ) : ℝ)⁻¹ • X⁻¹))) : ℝ)) ≤ a' →
      (∀ (Q : Type) [Fintype Q]
        (fst snd : Q → (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)),
        (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ L ^ k₀) →
        (letI := Matrix.piEuclideanOpNormedAddCommGroup (𝕜 := ℂ) (m := Q)
            (n := (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3))
            (s := Fin 2 ⊕ Fin 2) (s' := Fin 2 ⊕ Fin 2);
          (weightedRowNorm (expWeight γd fun z z' : Fin 3 → ZMod (L * N') ↦
              (ZMod.torusSupDist z z' : ℝ))
            (of (blockNorm (fun r : Q × (Fin 2 ⊕ Fin 2) ↦ torusCoarse (L ^ k₀) (L * N')
                ((fst r.1).1 + fun _ ↦ (((0 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))))
              (fun x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
                (Fin 2 ⊕ Fin 2) ↦ torusCoarse (L ^ k₀) (L * N')
                  (x.1.1 + fun _ ↦ (((0 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))))
              (((L ^ k₀ : ℕ) : ℝ)⁻¹ • (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2) fst snd
                (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / (L ^ k₀ : ℕ)) ^ αh)
                (fun q ↦ (Circle.exp (∑ μ, (e • α) (Set.powersetCard.ofSingleton μ) *
                  ((((((fst q).1 μ +
                    (((0 + L ^ k₀ * 0 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))).val : ℤ) +
                    ((snd q).1 μ - (fst q).1 μ).valMinAbs) /
                      ((L ^ k₀ * (L * N') : ℕ) : ℤ) : ℤ) : ℝ)) : ℂ)) * X⁻¹)))) : ℝ)) ≤ a') →
      X.submatrix
          ((chamberEquiv (MulAction.toPerm
            (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl _))
          ((chamberEquiv (MulAction.toPerm
            (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl _)) =
        F c → P c := by
    intro c X hU hN hH hX
    refine ⟨?_, ?_, fun Q _ fst snd hd ↦ ?_⟩
    · rw [← hX]
      exact (Matrix.isUnit_submatrix_equiv _ _).2 hU
    · rw [← hX, Matrix.inv_submatrix_equiv, hs]
      refine (congrArg NNReal.toReal
        (Matrix.weightedRowNorm_blockNorm_piEuclidean_submatrix_prodCongr (s := Fin 2 ⊕ Fin 2)
          (s' := Fin 2 ⊕ Fin 2) _ _ hw
          (chamberEquiv (MulAction.toPerm (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1)
          (chamberEquiv (MulAction.toPerm (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1)
          (p := fun v ↦ torusCoarse (L ^ k₀) (L * N')
            (v.1 + fun _ ↦ (((0 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))))
          (q := fun v ↦ torusCoarse (L ^ k₀) (L * N')
            (v.1 + fun _ ↦ (((0 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))))
          (p' := β₁) (q' := β₁) hp hp _)).trans_le ?_
      exact hN
    · have hd' : ∀ q, ZMod.torusSupDist
          ((chamberEquiv (MulAction.toPerm
            (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1 ∘ fst) q).1
          ((chamberEquiv (MulAction.toPerm
            (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1 ∘ snd) q).1 ≤ L ^ k₀ :=
        fun q ↦ by
          rw [Function.comp_apply, Function.comp_apply, hsite, hsite,
            ZMod.torusSupDist_add_right]
          exact hd q
      have hD : (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 /
            (L ^ k₀ : ℕ)) ^ αh) = fun q ↦ (max (ZMod.torusSupDist
              ((chamberEquiv (MulAction.toPerm
                (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1 ∘ fst) q).1
              ((chamberEquiv (MulAction.toPerm
                (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1 ∘ snd) q).1 : ℝ) 1 /
            (L ^ k₀ : ℕ)) ^ αh := funext fun q ↦ by
        rw [Function.comp_apply, Function.comp_apply, hsite, hsite,
          ZMod.torusSupDist_add_right]
      have hU' : (fun q ↦ (Circle.exp (∑ μ, (e • α) (Set.powersetCard.ofSingleton μ) *
            ((((((fst q).1 μ + (((sc / 2 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))).val : ℤ) +
              ((snd q).1 μ - (fst q).1 μ).valMinAbs) /
                ((L ^ k₀ * (L * N') : ℕ) : ℤ) : ℤ) : ℝ)) : ℂ)) =
          fun q ↦ (Circle.exp (∑ μ, (e • α) (Set.powersetCard.ofSingleton μ) *
            (((((((chamberEquiv (MulAction.toPerm
                (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1 ∘ fst) q).1 μ +
              (((0 + L ^ k₀ * 0 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))).val : ℤ) +
              (((chamberEquiv (MulAction.toPerm
                  (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1 ∘ snd) q).1 μ -
                ((chamberEquiv (MulAction.toPerm
                  (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1 ∘ fst) q).1
                    μ).valMinAbs) /
                ((L ^ k₀ * (L * N') : ℕ) : ℤ) : ℤ) : ℝ)) : ℂ) := funext fun q ↦ by
        simp only [Function.comp_apply, hsite, Pi.add_apply, add_sub_add_right_eq_sub, mul_zero,
          add_zero, Nat.cast_zero, Int.cast_zero]
      have hs' : ∀ (r : ℝ) (Y : Matrix (Q × (Fin 2 ⊕ Fin 2))
          (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ),
          r • Y.submatrix id
            ((chamberEquiv (MulAction.toPerm
              (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl _)) =
          (r • Y).submatrix ((Equiv.refl Q).prodCongr (Equiv.refl _))
            ((chamberEquiv (MulAction.toPerm
              (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl _)) :=
        fun r Y ↦ by
          ext; rfl
      rw [← hX, Matrix.inv_submatrix_equiv, Matrix.holderQuotient_eq_submatrix_comp
          (chamberEquiv (MulAction.toPerm (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1)
          fst snd,
        Matrix.submatrix_mul_equiv, hs', hD, hU']
      refine (congrArg NNReal.toReal
        (Matrix.weightedRowNorm_blockNorm_piEuclidean_submatrix_prodCongr (s := Fin 2 ⊕ Fin 2)
          (s' := Fin 2 ⊕ Fin 2) _ _ hw (Equiv.refl Q)
          (chamberEquiv (MulAction.toPerm (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1)
          (p := fun q ↦ torusCoarse (L ^ k₀) (L * N') (((chamberEquiv (MulAction.toPerm
            (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1 ∘ fst) q).1 +
              fun _ ↦ (((0 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))))
          (q := fun v ↦ torusCoarse (L ^ k₀) (L * N')
            (v.1 + fun _ ↦ (((0 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))))
          (p' := fun q ↦ β₁ (fst q)) (q' := β₁) (fun a ↦ hp (fst a)) hp _)).trans_le ?_
      exact hH Q _ _ hd'
  have H := h.2 N' k₀ hk₀ m hm0 hm1 (e • α)
  refine ⟨fun y ↦ ?_, ?_⟩
  · obtain ⟨hU, hN, hH⟩ := H.1 y
    have hS0 : _ = _ := hS (blockPenaltyCoeffs ((L ^ k₀ : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k₀)
      (L : ℝ)⁻¹ y)
    exact key _ _ hU hN hH ((congrArg (fun Y ↦ Y.submatrix
      ((chamberEquiv (MulAction.toPerm
        (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl _))
      ((chamberEquiv (MulAction.toPerm
        (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl _)))
      hS0).symm.trans (hT _))
  · obtain ⟨hU, hN, hH⟩ := H.2
    have hS0 : _ = _ := hS fun _ ↦ ((((L ^ k₀ : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k₀ : ℝ) : ℂ)
    exact key _ _ hU hN hH ((congrArg (fun Y ↦ Y.submatrix
      ((chamberEquiv (MulAction.toPerm
        (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl _))
      ((chamberEquiv (MulAction.toPerm
        (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ))) 1).prodCongr (Equiv.refl _)))
      hS0).symm.trans (hT _))

end CoarseDepth


/-- **The integrand of the local determinant term does not see relabellings** of the coarse and
the fine indices (the pointwise form of `localDeterminant_submatrix`):
`Tr [S 𝓑_y 𝒬 G 𝒬♯ 𝓑_y]` is unchanged when `S`, `P`, `𝒬`, `G`, `𝒬♯` are relabelled by `e` on the
coarse and `f` on the fine indices. -/
theorem trace_localDeterminant_integrand_submatrix {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] (S P : Matrix ι ι ℂ) (b c y : ℝ) (Q : Matrix ι V ℂ) (Q' : Matrix V ι ℂ)
    (G : Matrix V V ℂ) (e : ι ≃ ι) (f : V ≃ V) :
    (S.submatrix e e * (coarsePenaltyInverse (S.submatrix e e) (P.submatrix e e) b c y *
      Q.submatrix e f * G.submatrix f f * Q'.submatrix f e *
        coarsePenaltyInverse (S.submatrix e e) (P.submatrix e e) b c y)).trace =
      (S * (coarsePenaltyInverse S P b c y * Q * G * Q' *
        coarsePenaltyInverse S P b c y)).trace := by
  classical
  have hW : (e.toPEquiv.toMatrix : Matrix ι ι ℂ) * e.symm.toPEquiv.toMatrix = 1 := by
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm,
      Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
  have hW' : (e.symm.toPEquiv.toMatrix : Matrix ι ι ℂ) * e.toPEquiv.toMatrix = 1 := by
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self,
      Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
  have hU : (f.symm.toPEquiv.toMatrix : Matrix V V ℂ) * f.toPEquiv.toMatrix = 1 := by
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self,
      Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
  have h := trace_localDeterminant_integrand_conj_conj S P b c y Q Q' G hU hW hW'
  simp only [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Equiv.symm_symm,
    submatrix_submatrix, Function.comp_id, Function.id_comp] at h
  exact h

/-! ### Depth `k₀`: Proposition 6.1 on the centred objects -/

section AllLevelsDepth

open SimpleGraph AbelianGauge.Extraction

/-- **Transport of the carrier's depth-`k₀` conjuncts to FBM1's centred objects** (the depth step
of `exists_chargeCeiling_centred_expansion_add_seam_forall_level`; a reduction, NOT a source
statement): if the depth conjunct of
`exists_chargeCeiling_localDeterminantExpansion_add_seam_forall_level` holds on the cornered
objects at the constants `γd, a', κ, κw, ē₀, M₀, C_F, C_P^ph, γ_w`, then at the same constants,
for `B` in the source's `G̃_{k₀}` on the centred cubes and `T = B + B_χ`, FBM1's centred `δZ^c`,
`F^c_∞`, `S^c_y`, `Ẽ^c` and `E^{d,c}` satisfy all the conjuncts: convergence of the integrand `Ic`,
invertibility of `F^c_∞(T)`, the first identity, the corrected quotient, the bounds, analyticity
and the row bounds summed over a centred `L^{k₀}`-block, locality on the centred cubes,
evenness, reality, gauge invariance and step covariance. Proof: `(g*)⁻¹ B` is in the carrier's
domain (`isLocallyGaugeBounded_pullbackEquiv_symm_translate_half_pow`); the centred objects at
`g* C` are the carrier's at `C` relabelled (`coarseDetC_translate_half`,
`localDeterminantC_translate_half`, `trace_localDeterminant_integrand_submatrix`,
`submatrix_blockedChamberDiracC_translate`, `torusCoarse_blockSymm_one_one_smul_half`), and the
step symmetries are the carrier's conjugated (`blockSymm_mul_blockSymm_one_one_half`). -/
theorem depth_centred_expansion_add_seam_of_cornered (ρ : ℝ) (L : ℕ) [NeZero L] (hL : Odd L)
    {ε γd a' κ κw ē₀ M₀ CF CPph γw : ℝ}
    (H : (∀ (N' k₀ : ℕ) [NeZero N'], 1 ≤ k₀ → ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
        ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
        Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
        4 * (L * L ^ k₀) < sc → M₀ ≤ ((sc / L ^ k₀ : ℕ) : ℝ) →
        L * (sc / L ^ k₀) ∣ L * N' → Odd ((L * N') / (L * (sc / L ^ k₀))) →
        13 ≤ (L * N') / (L * (sc / L ^ k₀)) →
        ∀ e : ℝ, 0 < e → e ≤ ē₀ →
        ∀ A : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ,
        IsLocallyGaugeBounded (L ^ k₀) (L * N') (sc / L ^ k₀) ((5 * (sc / L ^ k₀) : ℕ) : ℝ)
          (e ^ (-1 + ε)) (fun l ↦ A (LatticeLink.equivCubicalCell l)) →
        ∀ α : Set.powersetCard (Fin 3) 1 → ℝ,
        let Aχ : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ :=
          fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ)
        let T : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ := A + Aχ
        let Et : Finset (Fin 3 → ZMod K) →
            (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun Z B ↦
          localDeterminantC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
            (torusCast (L ^ k₀ * (L * N'))) (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc (fromBlocks 0 1 1 0)
            (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ e k₀ torusLift (1 ⊗ₖ fromBlocks 0 1 1 0)
            (blockMeanUnits (torusCoarse L N') (expPhaseC e
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
            (fun k ↦ cubeNeighbours k) Z B
        let δZ : (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun B ↦
          coarseDetC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
            (torusCast (L ^ k₀ * (L * N'))) (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] :
              Fin 4 → ℝ) i) (torusCoarse (L ^ k₀) (L * N')) (fromBlocks 0 1 1 0)
            (blockMeanUnits (torusCoarse L N') (expPhaseC e
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
            (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ ((L ^ k₀ : ℕ) : ℝ)⁻¹ e L k₀ torusLift B
        let Pk : Finset (Finset (Fin 3 → ZMod K)) := univ.filter fun X ↦
          ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected
        (∀ Z : Finset (Fin 3 → ZMod K), MeasureTheory.IntegrableOn
          (localDeterminantIntegrandC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
            (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc (fromBlocks 0 1 1 0)
            (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ e k₀ torusLift (1 ⊗ₖ fromBlocks 0 1 1 0)
            (blockMeanUnits (torusCoarse L N') (expPhaseC e
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) T))
            (fun k ↦ cubeNeighbours k) Z T) (Set.Ioi 0)) ∧
        IsUnit (blockedChamberDiracC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
            (expLinkC e T) (1 ⊗ₖ fromBlocks 0 1 1 0)
            (blockLiftUnits (fun v : _ × SignedPerm (Fin 3) ↦ torusCoarse (L ^ k₀) (L * N') v.1)
              (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) T) *
                blockAverageUnits (fun v : _ × SignedPerm (Fin 3) ↦
                  torusCoarse (L ^ k₀) (L * N') v.1)
                  (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) T))
            (blockLiftUnits (fun v : _ × SignedPerm (Fin 3) ↦ torusCoarse (L ^ k₀) (L * N') v.1)
              (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) T) *
                blockMeanUnits (torusCoarse L N') (expPhaseC e
                  (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) T) *
                blockAverageUnits (fun v : _ × SignedPerm (Fin 3) ↦
                  torusCoarse (L ^ k₀) (L * N') v.1)
                  (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) T))
            (fun _ ↦ ((((L ^ k₀ : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k₀ : ℝ) : ℂ))).det ∧
        δZ T = Complex.exp (((4 * ((1 - ((L : ℝ) ^ 3)⁻¹) * Real.log (blockPenaltyCoeff L k₀) +
            ((L : ℝ) ^ 3)⁻¹ * Real.log (blockPenaltyCoeff L k₀ + (L : ℝ)⁻¹)) *
              ((L * N' : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) + ∑ Z ∈ Pk, Et Z T) ∧
        δZ T / δZ Aχ =
          Complex.exp (∑ Z ∈ Pk, (symmetrizedTerm (Et Z) T - symmetrizedTerm (Et Z) Aχ)) ∧
        (∀ X : Finset (Fin 3 → ZMod K),
          ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
          ‖Et X T‖ ≤
            16 * 54 * (64 * (72 ^ 54 / 36) * max CF
              (max (116 * CPph * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (402 * (1 / 54 : ℝ)))
                (4 * Real.exp (2 * γw) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
              max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
                (2 + 58 * Real.exp 1 + Real.exp 1) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
              Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
          ‖symmetrizedTerm (Et X) T‖ ≤
            16 * 54 * (64 * (72 ^ 54 / 36) * max CF
              (max (116 * CPph * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (402 * (1 / 54 : ℝ)))
                (4 * Real.exp (2 * γw) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
              max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
                (2 + 58 * Real.exp 1 + Real.exp 1) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
              Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
          AnalyticAt ℂ (Et X) T ∧ AnalyticAt ℂ (symmetrizedTerm (Et X)) T ∧
          (γw ≤ γd → ∀ (y : ℝ)
            (x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (z' : Fin 3 → ZMod (L * N')),
            ((L ^ k₀ : ℕ) : ℝ)⁻¹ * ∑ x' ∈ univ.filter
                (fun x' : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
                  (Fin 2 ⊕ Fin 2) ↦ torusCoarse (L ^ k₀) (L * N') x'.1.1 = z'),
              ‖blockedPropagatorAtC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
                ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
                (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
                (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc (fromBlocks 0 1 1 0)
                (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ e k₀ torusLift
                (blockMeanUnits (torusCoarse L N') (expPhaseC e
                  (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) T))
                (fun k ↦ cubeNeighbours k) X T y x x'‖ ≤
              32 * a' * Real.exp (27 * κw) *
              Real.exp (-(γw * ZMod.torusSupDist (torusCoarse (L ^ k₀) (L * N') x.1.1) z') -
                κw * AbelianGauge.Polymer.size K X))) ∧
        (∀ (Z : Finset (Fin 3 → ZMod K))
          (B B' : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
          (∀ x μ, cubeIndex sc K x ∈ Z → B' (linkEquiv (x, μ)) = B (linkEquiv (x, μ))) →
          Et Z B' = Et Z B ∧ symmetrizedTerm (Et Z) B' = symmetrizedTerm (Et Z) B) ∧
        (∀ (Z : Finset (Fin 3 → ZMod K))
          (B : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
          symmetrizedTerm (Et Z) (-B) = symmetrizedTerm (Et Z) B ∧
            starRingEnd ℂ (symmetrizedTerm (Et Z) (star B)) = symmetrizedTerm (Et Z) B) ∧
        (∀ (Z : Finset (Fin 3 → ZMod K)) (lam : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) → ℝ)
          (B B' : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
          (∀ l, B' l = B l - ((lam ((linkEquiv.symm l).1 +
            torusCast (L ^ k₀ * (L * N')) (Pi.single (linkEquiv.symm l).2 1)) -
              lam (linkEquiv.symm l).1 : ℝ) : ℂ)) →
          symmetrizedTerm (Et Z) B' = symmetrizedTerm (Et Z) B) ∧
        ∀ (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ) (Z : Finset (Fin 3 → ZMod K))
          (B : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
          symmetrizedTerm (Et Z)
            (pullback ((blockSymm sc r t).toLatticeIsometry
                (torusCast_single (L ^ k₀ * (L * N')))).toFun
              ((blockSymm sc r t).toLatticeIsometry (torusCast_single (L ^ k₀ * (L * N')))).dirs
              ((blockSymm sc r t).toLatticeIsometry (torusCast_single (L ^ k₀ * (L * N')))).sign
              (fun μ ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single μ 1)) 1 B) =
            symmetrizedTerm (Et (Z.image (MulAction.toPerm (blockSymm 1 r t)))) B)) :
      ∀ (N' k₀ : ℕ) [NeZero N'], 1 ≤ k₀ → ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
      Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
      4 * (L * L ^ k₀) < sc → M₀ ≤ ((sc / L ^ k₀ : ℕ) : ℝ) →
      L * (sc / L ^ k₀) ∣ L * N' → Odd ((L * N') / (L * (sc / L ^ k₀))) →
      13 ≤ (L * N') / (L * (sc / L ^ k₀)) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ B : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ,
      (∃ A₀ A₁ : LatticeLink (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) → ℂ,
        (fun l ↦ B (LatticeLink.equivCubicalCell l)) = A₀ + A₁ ∧ (∀ l, (A₀ l).im = 0) ∧
        (∀ l, ((L ^ k₀ : ℕ) : ℝ) * ‖A₁ l‖ < e ^ (-1 + ε)) ∧ ∀ c : Fin 3 → ZMod K,
          ∃ lam : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) → ℝ,
          ∀ (y : Fin 3 → ZMod (L ^ k₀ * (L * N'))) (μ : Fin 3),
            ‖fun σ ↦ (y σ - ((sc * (c σ).val : ℕ) : ZMod (L ^ k₀ * (L * N')))).valMinAbs‖ <
              11 * (sc : ℝ) / 2 →
            ‖fun σ ↦ ((y + Pi.single μ 1 : Fin 3 → ZMod (L ^ k₀ * (L * N'))) σ -
              ((sc * (c σ).val : ℕ) : ZMod (L ^ k₀ * (L * N')))).valMinAbs‖ <
              11 * (sc : ℝ) / 2 →
            ((L ^ k₀ : ℕ) : ℝ) * ‖A₀ ⟨y, μ⟩ - (gradient (Pi.single · 1) lam ⟨y, μ⟩ : ℂ)‖ <
              e ^ (-1 + ε)) →
      ∀ α : Set.powersetCard (Fin 3) 1 → ℝ,
      let ψ := (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
        (torusCast_single (L ^ k₀ * (L * N')))
      let Φ : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ≃
          ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) :=
        (chamberEquiv (MulAction.toPerm (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)))
          1).prodCongr (Equiv.refl (Fin 2 ⊕ Fin 2))
      let Bχ : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ :=
        pullback ψ.toFun ψ.dirs ψ.sign (fun μ ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single μ 1)) 1
          fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ)
      let βc : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) → Fin 3 → ZMod (L * N') :=
        fun v ↦ torusCoarse (L ^ k₀) (L * N')
          (v.1 + fun _ ↦ (((L ^ k₀ / 2 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N'))))
      let ψc : (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) →
          (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) → ℂˣ := fun C ↦
        expPhaseC e (fun (D : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ)
            (v : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ↦
            (∑ j ∈ range k₀, contourSumₗ
              (fun ν : Fin 3 ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ k₀ * (L * N')) (((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
                (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ))))
              (((L ^ j : ℕ) : ℤ) • blockIndex (L ^ j)
                  (torusLift v.1 + fun _ ↦ ((L ^ j / 2 : ℕ) : ℤ)) -
                ((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
                  (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D)) C
      let Pc : (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) →
          Matrix ((Fin 3 → ZMod (L * N')) × (Fin 2 ⊕ Fin 2))
            ((Fin 3 → ZMod (L * N')) × (Fin 2 ⊕ Fin 2)) ℂ := fun C ↦
        blockMeanUnits (fun z : Fin 3 → ZMod (L * N') ↦
            torusCoarse L N' (z + fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
          (expPhaseC e (fun
              (D : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ)
              (z : Fin 3 → ZMod (L * N')) ↦
              (contourSumₗ (fun ν : Fin 3 ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single ν 1))
                (torusCast (L ^ k₀ * (L * N')) (((L ^ (k₀ + 1) : ℕ) : ℤ) •
                  blockIndex L (torusLift z + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
                (((L ^ k₀ : ℕ) : ℤ) • torusLift z - ((L ^ (k₀ + 1) : ℕ) : ℤ) •
                  blockIndex L (torusLift z + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
                (latticeLinkField D)) C)
      let Fc : (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) →
          Matrix (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
        fun C ↦
        blockedChamberDiracC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
          (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e C)
          (1 ⊗ₖ fromBlocks 0 1 1 0)
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) βc (ψc C) *
            blockAverageUnits (s := Fin 2 ⊕ Fin 2) βc (ψc C))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) βc (ψc C) * Pc C *
            blockAverageUnits (s := Fin 2 ⊕ Fin 2) βc (ψc C))
          (fun _ ↦ ((((L ^ k₀ : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k₀ : ℝ) : ℂ))
      let δZc : (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun C ↦
        (((blockPenaltyCoeff L k₀ : ℝ) : ℂ) • 1 + (((L : ℝ)⁻¹ : ℝ) : ℂ) • Pc C -
          blockAverageUnits (s := Fin 2 ⊕ Fin 2) βc (ψc C) * (Fc C)⁻¹ *
          (((((L ^ k₀ : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k₀ ^ 2 : ℝ) : ℂ) •
            blockLiftUnits (s := Fin 2 ⊕ Fin 2) βc (ψc C))).det
      let Gc : Finset (Fin 3 → ZMod K) →
          (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) → ℝ →
          Matrix (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
        fun Z C y ↦
        (blockedPropagatorC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N'))) L (L ^ k₀)
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc
              (fromBlocks 0 1 1 0) ((L ^ k₀ : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹
              (expLinkC e ((ψ.pullbackEquiv ℂ 1).symm C))
              (blockAverageUnits
                (fun v : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) ↦
                  torusCoarse (L ^ k₀) (L * N') v.1)
                (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift)
                  ((ψ.pullbackEquiv ℂ 1).symm C)))
              (blockLiftUnits
                (fun v : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) ↦
                  torusCoarse (L ^ k₀) (L * N') v.1)
                (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift)
                  ((ψ.pullbackEquiv ℂ 1).symm C)))
              (blockMeanUnits (torusCoarse L N') (expPhaseC e
                (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N'))
                  ((ψ.pullbackEquiv ℂ 1).symm C)))
          (fun k ↦ cubeNeighbours k) Z y).submatrix Φ Φ
      let Sc : Matrix ((Fin 3 → ZMod (L * N')) × (Fin 2 ⊕ Fin 2))
          ((Fin 3 → ZMod (L * N')) × (Fin 2 ⊕ Fin 2)) ℂ := 1 ⊗ₖ fromBlocks 0 1 1 0
      let Ic : Finset (Fin 3 → ZMod K) →
          (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) → ℝ → ℂ := fun Z C y ↦
        (Sc * (coarsePenaltyInverse Sc (Pc C) (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ y *
          blockAverageUnits (s := Fin 2 ⊕ Fin 2) βc (ψc C) * Gc Z C y *
          blockLiftUnits (s := Fin 2 ⊕ Fin 2) βc (ψc C) *
          coarsePenaltyInverse Sc (Pc C) (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ y)).trace
      let Et : Finset (Fin 3 → ZMod K) →
          (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun Z C ↦
        localDeterminant Sc (Pc C) (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹
          (((L ^ k₀ : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k₀ ^ 2)
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2) βc (ψc C))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) βc (ψc C)) (Gc Z C)
      let Pk : Finset (Finset (Fin 3 → ZMod K)) := univ.filter fun X ↦
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected
      (∀ Z : Finset (Fin 3 → ZMod K), MeasureTheory.IntegrableOn (Ic Z (B + Bχ)) (Set.Ioi 0)) ∧
      IsUnit (Fc (B + Bχ)).det ∧
      δZc (B + Bχ) = Complex.exp (((4 * ((1 - ((L : ℝ) ^ 3)⁻¹) *
          Real.log (blockPenaltyCoeff L k₀) + ((L : ℝ) ^ 3)⁻¹ *
            Real.log (blockPenaltyCoeff L k₀ + (L : ℝ)⁻¹)) *
              ((L * N' : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) + ∑ Z ∈ Pk, Et Z (B + Bχ)) ∧
      δZc (B + Bχ) / δZc Bχ =
        Complex.exp (∑ Z ∈ Pk, (symmetrizedTerm (Et Z) (B + Bχ) - symmetrizedTerm (Et Z) Bχ)) ∧
      (∀ X : Finset (Fin 3 → ZMod K),
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
        ‖Et X (B + Bχ)‖ ≤
          16 * 54 * (64 * (72 ^ 54 / 36) * max CF
            (max (116 * CPph * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (402 * (1 / 54 : ℝ)))
              (4 * Real.exp (2 * γw) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
            max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
              (2 + 58 * Real.exp 1 + Real.exp 1) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
            Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
        ‖symmetrizedTerm (Et X) (B + Bχ)‖ ≤
          16 * 54 * (64 * (72 ^ 54 / 36) * max CF
            (max (116 * CPph * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (402 * (1 / 54 : ℝ)))
              (4 * Real.exp (2 * γw) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
            max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
              (2 + 58 * Real.exp 1 + Real.exp 1) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
            Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
        AnalyticAt ℂ (Et X) (B + Bχ) ∧ AnalyticAt ℂ (symmetrizedTerm (Et X)) (B + Bχ) ∧
        (γw ≤ γd → ∀ (y : ℝ)
          (x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
          (z' : Fin 3 → ZMod (L * N')),
          ((L ^ k₀ : ℕ) : ℝ)⁻¹ * ∑ x' ∈ univ.filter
              (fun x' : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
                (Fin 2 ⊕ Fin 2) ↦ βc x'.1 = z'), ‖Gc X (B + Bχ) y x x'‖ ≤
            32 * a' * Real.exp (27 * κw) *
            Real.exp (-(γw * ZMod.torusSupDist (βc x.1) z') -
              κw * AbelianGauge.Polymer.size K X))) ∧
      (∀ (Z : Finset (Fin 3 → ZMod K))
        (D D' : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
        (∀ x μ,
          cubeIndex sc K (x + fun _ ↦ (((sc / 2 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))) ∈ Z →
          D' (linkEquiv (x, μ)) = D (linkEquiv (x, μ))) →
        Et Z D' = Et Z D ∧ symmetrizedTerm (Et Z) D' = symmetrizedTerm (Et Z) D) ∧
      (∀ (Z : Finset (Fin 3 → ZMod K))
        (D : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
        symmetrizedTerm (Et Z) (-D) = symmetrizedTerm (Et Z) D ∧
          starRingEnd ℂ (symmetrizedTerm (Et Z) (star D)) = symmetrizedTerm (Et Z) D) ∧
      (∀ (Z : Finset (Fin 3 → ZMod K)) (lam : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) → ℝ)
        (D D' : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
        (∀ l, D' l = D l - ((lam ((linkEquiv.symm l).1 +
          torusCast (L ^ k₀ * (L * N')) (Pi.single (linkEquiv.symm l).2 1)) -
            lam (linkEquiv.symm l).1 : ℝ) : ℂ)) →
        symmetrizedTerm (Et Z) D' = symmetrizedTerm (Et Z) D) ∧
      ∀ (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ) (Z : Finset (Fin 3 → ZMod K))
        (D : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
        symmetrizedTerm (Et Z)
          (pullback ((blockSymm 1 r ((sc : ℤ) • t)).toLatticeIsometry
              (torusCast_single (L ^ k₀ * (L * N')))).toFun
            ((blockSymm 1 r ((sc : ℤ) • t)).toLatticeIsometry
              (torusCast_single (L ^ k₀ * (L * N')))).dirs
            ((blockSymm 1 r ((sc : ℤ) • t)).toLatticeIsometry
              (torusCast_single (L ^ k₀ * (L * N')))).sign
            (fun μ ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single μ 1)) 1 D) =
          symmetrizedTerm (Et (Z.image (MulAction.toPerm (blockSymm 1 r t)))) D := by
  intro N' k₀ _ hk₀ m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM hLM hoddLM h13 e he he₀ B hB α ψ Φ Bχ
    βc ψc Pc Fc δZc Gc Sc Ic Et Pk
  have hMo := (LatticeGauge.dvd_odd_div_pow_of_mul_pow_dvd hL hdvd hodd).2.2
  have hks : L ^ k₀ ∣ sc := (dvd_mul_left (L ^ k₀) L).trans hdvd
  have hscM : sc = L ^ k₀ * (sc / L ^ k₀) := (Nat.mul_div_cancel' hks).symm
  have hsc' : Odd sc := by
    rw [hscM]
    exact hL.pow.mul hMo
  have hA := isLocallyGaugeBounded_pullbackEquiv_symm_translate_half_pow hNK hscM hsc' hB
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, -, c₈, c₉⟩ := H N' k₀ hk₀
    m hm0 hm1 sc K hNK hdvd hodd hN3 hsc hM hLM hoddLM h13 e he he₀
    ((ψ.pullbackEquiv ℂ 1).symm B) hA α
  have hTs : (ψ.pullbackEquiv ℂ 1).symm (B + Bχ) = (ψ.pullbackEquiv ℂ 1).symm B +
      fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ) := by
    rw [map_add]
    exact congrArg₂ (· + ·) rfl ((ψ.pullbackEquiv ℂ 1).symm_apply_apply _)
  rw [← hTs] at c₅
  have hT : B + Bχ = pullback ψ.toFun ψ.dirs ψ.sign
      (fun μ ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single μ 1)) 1
      ((ψ.pullbackEquiv ℂ 1).symm B +
        fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ)) := by
    rw [map_add]
    exact congrArg₂ (· + ·) ((ψ.pullbackEquiv ℂ 1).apply_symm_apply B).symm rfl
  have hχ : Bχ = pullback ψ.toFun ψ.dirs ψ.sign
      (fun μ ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single μ 1)) 1
      (fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ)) := rfl
  have hQ := fun (C : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) ↦
    submatrix_blockAverageUnits_translate_half (s := Fin 2 ⊕ Fin 2) hL hks hMo e C
  have hQ' := fun (C : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) ↦
    submatrix_blockLiftUnits_translate_half (s := Fin 2 ⊕ Fin 2) hL hks hMo e C
  have hP := fun (C : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) ↦
    submatrix_blockMeanUnits_coarseTransportMap_translate_half (s := Fin 2 ⊕ Fin 2) hL hdvd hodd
      e C
  have hΓc : ((1 : Matrix (Fin 3 → ZMod (L * N')) (Fin 3 → ZMod (L * N')) ℂ) ⊗ₖ
      (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix
      ((Equiv.addRight fun _ : Fin 3 ↦
        (((sc / L ^ k₀ / 2 : ℕ) : ℤ) : ZMod (L * N'))).prodCongr (Equiv.refl (Fin 2 ⊕ Fin 2)))
      ((Equiv.addRight fun _ : Fin 3 ↦
        (((sc / L ^ k₀ / 2 : ℕ) : ℤ) : ZMod (L * N'))).prodCongr (Equiv.refl (Fin 2 ⊕ Fin 2))) =
      (1 : Matrix (Fin 3 → ZMod (L * N')) (Fin 3 → ZMod (L * N')) ℂ) ⊗ₖ
        (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
    rw [show ((Equiv.addRight fun _ : Fin 3 ↦
        (((sc / L ^ k₀ / 2 : ℕ) : ℤ) : ZMod (L * N'))).prodCongr (Equiv.refl (Fin 2 ⊕ Fin 2)) :
          _ → _) = Prod.map (Equiv.addRight fun _ : Fin 3 ↦
          (((sc / L ^ k₀ / 2 : ℕ) : ℤ) : ZMod (L * N'))) id from rfl,
      ← kroneckerMap_submatrix_submatrix, submatrix_one_equiv, submatrix_id_id]
  have hI : ∀ Z (C : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) (y : ℝ),
      Ic Z (pullback ψ.toFun ψ.dirs ψ.sign
      (fun μ ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single μ 1)) 1 C) y =
      localDeterminantIntegrandC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
        (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
        (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc (fromBlocks 0 1 1 0)
        (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ e k₀ torusLift (1 ⊗ₖ fromBlocks 0 1 1 0)
        (blockMeanUnits (torusCoarse L N') (expPhaseC e
          (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) C))
        (fun k ↦ cubeNeighbours k) Z C y := fun Z C y ↦ by
    have hsymm : (ψ.pullbackEquiv ℂ 1).symm (pullback ψ.toFun ψ.dirs ψ.sign
        (fun μ ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single μ 1)) 1 C) = C :=
      LinearEquiv.symm_apply_apply _ C
    conv_rhs => rw [localDeterminantIntegrandC, ← trace_localDeterminant_integrand_submatrix _ _ _
      _ y _ _ _ ((Equiv.addRight fun _ : Fin 3 ↦
        (((sc / L ^ k₀ / 2 : ℕ) : ℤ) : ZMod (L * N'))).prodCongr (Equiv.refl (Fin 2 ⊕ Fin 2))) Φ]
    rw [hΓc, hP C, hQ C, hQ' C]
    simp only [Ic, Gc, hsymm]
    rfl
  have hFc : ∀ (C : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
      (Fc (pullback ψ.toFun ψ.dirs ψ.sign
      (fun μ ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single μ 1)) 1 C)).det = _ := fun C ↦
    (congrArg Matrix.det (submatrix_blockedChamberDiracC_translate _ _ ρ _ e _ _ _
      (hQ C) (hQ' C) (hP C) _ C).symm).trans (det_submatrix_equiv_self _ _)
  have k1 : ∀ C, δZc (pullback ψ.toFun ψ.dirs ψ.sign
      (fun μ ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single μ 1)) 1 C) = _ := fun C ↦
    coarseDetC_translate_half hL hdvd hodd _ _ ρ _ _ _ _ _ e C
  have k2 : ∀ Z C, Et Z (pullback ψ.toFun ψ.dirs ψ.sign
      (fun μ ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single μ 1)) 1 C) = _ := fun Z C ↦
    localDeterminantC_translate_half hL hdvd hodd _ _ ρ _ _ _ _ e _ Z C
  have k3 : ∀ Z C, symmetrizedTerm (Et Z) (pullback ψ.toFun ψ.dirs ψ.sign
      (fun μ ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single μ 1)) 1 C) = _ := fun Z C ↦
    symmetrizedTerm_comp_eq (fun D ↦ map_neg _ D) (fun D ↦ (star_pullback _ _ _ _ _ D).symm)
      (k2 Z) C
  have k2' : ∀ Z D, Et Z D = _ := fun Z D ↦
    (congrArg (Et Z) ((ψ.pullbackEquiv ℂ 1).apply_symm_apply D)).symm.trans (k2 Z _)
  have k3' : ∀ Z D, symmetrizedTerm (Et Z) D = _ := fun Z D ↦
    (congrArg (symmetrizedTerm (Et Z)) ((ψ.pullbackEquiv ℂ 1).apply_symm_apply D)).symm.trans
      (k3 Z _)
  refine ⟨fun Z ↦ ?_, ?_, ?_, ?_, fun X hX ↦ ?_, fun Z D D' hDD' ↦ ?_,
    fun Z D ↦ ⟨symmetrizedTerm_neg _ _, conj_symmetrizedTerm_star _ _⟩,
    fun Z lam D D' hDD' ↦ ?_, fun r t Z D ↦ ?_⟩
  · rw [hT]
    exact (c₁ Z).congr_fun (fun y _ ↦ (hI Z _ y).symm) measurableSet_Ioi
  · rw [hT, hFc]
    exact c₂
  · rw [hT, k1]
    simp only [k2]
    exact c₃
  · rw [hT, hχ, k1, k1]
    simp only [k3]
    exact c₄
  · obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := c₅ X hX
    refine ⟨(congrArg norm (k2' X (B + Bχ))).trans_le b₁,
      (congrArg norm (k3' X (B + Bχ))).trans_le b₂,
      analyticAt_of_forall_eq_comp_linearEquiv (ψ.pullbackEquiv ℂ 1).symm b₃ (k2' X),
      analyticAt_of_forall_eq_comp_linearEquiv (ψ.pullbackEquiv ℂ 1).symm b₄ (k3' X),
      fun hγ y x z' ↦ ?_⟩
    have hβ : ∀ v : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2), torusCoarse (L ^ k₀) (L * N') (Φ v).1.1 =
          βc v.1 + fun _ ↦ (((sc / L ^ k₀ / 2 : ℕ) : ℤ) : ZMod (L * N')) := fun v ↦
      torusCoarse_blockSymm_one_one_smul_half hL hks hMo v.1.1
    have h := b₅ hγ y (Φ x) (z' + fun _ ↦ (((sc / L ^ k₀ / 2 : ℕ) : ℤ) : ZMod (L * N')))
    rw [hβ, ZMod.torusSupDist_add_right] at h
    refine le_of_eq_of_le (congrArg (((L ^ k₀ : ℕ) : ℝ)⁻¹ * ·) ?_) h
    exact Finset.sum_equiv Φ (fun v ↦ by simp only [mem_filter, mem_univ, true_and, hβ,
      add_left_inj]) fun v _ ↦ rfl
  · have hloc : ∀ x μ, cubeIndex sc K x ∈ Z →
        (ψ.pullbackEquiv ℂ 1).symm D' (linkEquiv (x, μ)) =
          (ψ.pullbackEquiv ℂ 1).symm D (linkEquiv (x, μ)) := fun x μ hx ↦
      (pullbackEquiv_symm_blockSymm_one_one_linkEquiv _ D' x μ).trans
        ((hDD' _ μ (by rwa [sub_add_cancel])).trans
          (pullbackEquiv_symm_blockSymm_one_one_linkEquiv _ D x μ).symm)
    obtain ⟨h1, h2⟩ := c₆ Z _ _ hloc
    exact ⟨(k2' Z D').trans (h1.trans (k2' Z D).symm), (k3' Z D').trans (h2.trans (k3' Z D).symm)⟩
  · refine (k3' Z D').trans (Eq.trans ?_ (k3' Z D).symm)
    refine c₈ Z (fun y ↦ lam (y - fun _ ↦ (((sc / 2 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N'))))) _ _
      fun l ↦ ?_
    obtain ⟨⟨x, μ⟩, rfl⟩ := linkEquiv.surjective l
    refine (pullbackEquiv_symm_blockSymm_one_one_linkEquiv _ D' x μ).trans
      ((hDD' _).trans (congrArg₂ (· - ·)
        (pullbackEquiv_symm_blockSymm_one_one_linkEquiv _ D x μ).symm ?_))
    simp only [Equiv.symm_apply_apply, add_sub_right_comm]
  · refine (k3' Z _).trans (Eq.trans ?_ (k3' _ D).symm)
    exact (congrArg (symmetrizedTerm (_)) (pullbackEquiv_symm_toLatticeIsometry_of_mul_eq
      (torusCast_single (L ^ k₀ * (L * N'))) (blockSymm_mul_blockSymm_one_one_half sc r t)
        D)).trans (c₉ r t Z _)

/-- **Reduction of FBM1 Proposition 6.1 at every level and every boundary character on FBM1's
centred objects** (QED3.tex 31a47c5 `prop:local-determinant-expansion` l.8280–8296 at the characters
of l.6428–6431; NOT the source statement: a CORRECTED theorem after a counterexample, Divergences
QED3-CHAR-EVENNESS, in which at a non-real character the local term `E^d`, its parity variable and
the quotient change together (the total-connection term, see below), not the quotient alone;
FBM1's data at level zero and at every depth `k₀ ≥ 1`, one tuple of constants for all levels and
characters; the constant `a'` satisfies FBM1's eq:zero-row-bounds (l.7146–7161, both bounds, at
the rate `γd`, `N_γ` in the Euclidean spinor norm of l.7783, and at `k = 0` also in `N_γ^ker` of
the kernel `48 F⁻¹` of the chamber measure, l.7158–7161, l.6450–6452) at
the zero-field operators over the blocks translated by every `t` (the carrier's
cornered blocks `t = 0`, FBM1's centred unit and `L`-blocks `t j = ⌊L^j/2⌋`), at every unitary
character (the seam link field on the boundaries of the centred blocks, the means
at phase one, the seam transports in `δ_{α,0}`: `IsZeroRowConstant`, `exists_isZeroRowConstant`),
and `γd`, `a'` are FBM1's PRINTED `γ = ½ min(γ_5', a_z)`, `a' = max(C_5, C_00) ∑_n e^{-γ|n|_∞}`
(l.7150–7154) at exported constants of eq:zero-blocked-holder and eq:level-zero-kernel at every
translate (`IsZeroBlockedHolderConstant`, `IsLevelZeroKernelConstant`; l.7150 enlarges `C_5`,
`C_00`; uniform in the character, l.6427–6430, l.6956, l.7058), for SOME such constants, not for
every admissible quadruple (Divergences DEF-W111-SCALE (13)). At every character and charge `e`
these zero-field
operators are this statement's operators at `C = B_χ`: `F₀c(B_χ) + i y γ₅` and `Fc(B_χ)` (any
penalty coefficients) relabelled by `Φ` are the conjunct's operators at `t = 0` and the character
`e • α` (`submatrix_levelZeroOperator_translate_half`, `submatrix_blockedChamberDiracC_translate`,
`levelZeroDiracAt_seam_connection`, `blockedChamberDiracC_seam_connection`), and so are the
operators of the propagators `Kc`, `Gc` at `B_χ`, which read `(g*)⁻¹ B_χ = seam α`
(`coe_pullbackEquiv`); the conjunct gives eq:zero-row-bounds at these operators over FBM1's centred
blocks, the Hölder quotient carrying the seam transport of `B_χ`
(`IsZeroRowConstant.centred_levelZero_seam_connection`,
`IsZeroRowConstant.centred_pos_level_seam_connection`; `N_γ` and `N_γ^ker` do not see the
relabelling; at `C = 0`, which is `B_χ` at `α = 0`, also
`IsZeroRowConstant.centred_levelZero_zero_connection`,
`IsZeroRowConstant.centred_pos_level_zero_connection` at the centred translates). The Hölder
exponent `0 < α_h < 1` of l.6944 is fixed, and the threshold is FBM1's `M ≥ M_F(a', C_V, κ_w)`
(`fermionThreshold`, eq:constants-M l.20907–20918, printed `C_V = 2 e (42 + 6 b)` at `b = 1`,
l.7167; FBM1's `κ' = κ_w + κ₀ ≥ κ_w`). The correction (Divergences QED3-CHAR-EVENNESS: Codex
rs97, RV9, RV9b; scope RV21 F2): the source's `E^d` (l.8268–8272) is the four-term average at the
FIXED character, `¼ [Ẽ(X, B + B_χ) + Ẽ(X, -B + B_χ) + conj Ẽ(X, B̄ + B_χ) + conj Ẽ(X, -B̄ + B_χ)]`,
even in `B` by its definition (l.8294–8295); `E^{d,c}(X, T) = symmetrizedTerm Ẽ^c(X, ·) T` here
averages over the TOTAL connection `T = B + B_χ` (`-T = -B - B_χ`), so its parity
`E^{d,c}(X, -T) = E^{d,c}(X, T)` relates `(χ, B)` to `(χ⁻¹, -B)` and is NOT evenness in `B` at
fixed `χ`, and the quotient is normalized at `B_χ`. The two terms agree at the real characters
`χ_ν = ±1` (`symmetrizedTerm_localDeterminantZero_add_seam`,
`symmetrizedTerm_localDeterminantC_add_seam`) and differ at the non-real ones; the printed
fixed-character quotient (eq:local-determinant-quotient l.8291–8292 at the characters of
l.6428–6431) is false at a non-real character (it would make `δZ_χ` even in `B`; refuted on FBM1's
admissible tori), while the definitional evenness of the source's `E^d` is true. The
boundary character `χ_ν = e^{i e α {ν}}` is the seam connection on the centred fundamental domain
`B_χ = g* (seam α)`, `g = blockSymm 1 1 ⌊sc/2⌋` (`x ↦ x + ⌊sc/2⌋`) with chamber lift `Φ`;
`T = B + B_χ` for `B` in the source's domain `G̃_k` on the centred `M`-cubes (l.7206–7219 with
`e^{-1+ε}`, in the unit-lattice variables at depth `k₀`).

Level zero (`sc = M`): FBM1's centred `F₀^c(C) = D_{e^{i e C}} + m + L⁻¹ Π^c_L(C)` (centred
`L`-blocks, centred phases), `δZ^c = det F₀^c`, the propagator `S^c_y(Z, C)` of the centred
pieces and `Ẽ^c(Z, C)` the level-zero term. Depth `k₀ ≥ 1` (`sc = L^{k₀} M`): FBM1's centred
`δZ^c(C) = det (b + L⁻¹ P^c_L(C) - a b² 𝒬^c(C) F^c_∞(C)⁻¹ 𝒬♯^c(C))` (`b = b_{k₀}`, `a = L^{-k₀}`,
centred block maps, coarse mean and blocked operator) and
`Ẽ^c(Z, C) = -i a b² ∫₀^∞ Tr [γ₅ 𝓑_y 𝒬^c S^c_y(Z, C) 𝒬♯^c 𝓑_y] dy` (l.8259–8261). At both levels:
the integrals of `Ẽ^c(Z, T)` converge (and `F^c_∞(T)` is invertible at depth `k₀`); the first
identity `δZ^c(T) = exp (c n + ∑_X Ẽ^c(X, T))` (`c n = 0` at level zero); the corrected quotient
`δZ^c(T) / δZ^c(B_χ) = exp (∑_X (E^{d,c}(X, T) - E^{d,c}(X, B_χ)))`,
`E^{d,c}(X, ·) = symmetrizedTerm Ẽ^c(X, ·)`; for connected `X` the bounds of `Ẽ^c(X, T)` and
`E^{d,c}(X, T)` at the carrier's constant, their analyticity at `T`, and the propagator row bounds
(in the sup distance of the chamber sites at level zero, summed over a centred `L^{k₀}`-block at
depth `k₀`); locality of `Ẽ^c(Z, ·)` and `E^{d,c}(Z, ·)` in the links based in the centred cubes of
`Z` (`cubeIndex sc K (x + ⌊sc/2⌋)`); evenness of `E^{d,c}` in the total connection `T` (not in
`B` at fixed `χ`) and its reality; gauge invariance of
`E^{d,c}`; covariance of `E^{d,c}` under the step symmetries `x ↦ r x + sc t` of the centred cubes,
`E^{d,c}(Z, (r · + sc t)* C) = E^{d,c}((r · + t) Z, C)` for every signed permutation `r` and
`t ∈ ℤ³` (this contains the source's step group, sign changes and translations in `L M ℤ³`,
l.7592–7599). Proof: `(g*)⁻¹ B` is in the carrier's domain
(`isLocallyGaugeBounded_pullbackEquiv_symm_translate_half`,
`isLocallyGaugeBounded_pullbackEquiv_symm_translate_half_pow`), so the cornered statement
`exists_chargeCeiling_localDeterminantExpansion_add_seam_forall_level` applies at `(g*)⁻¹ B`; the
centred objects at `g* C` are the carrier's at `C` relabelled
(`localDeterminantZero_levelZeroOperator_pullback_translate_half`,
`submatrix_levelZeroOperator_translate_half`, `coarseDetC_translate_half`,
`localDeterminantC_translate_half`, `trace_localDeterminant_integrand_submatrix`,
`submatrix_blockedChamberDiracC_translate`, `torusCoarse_blockSymm_one_one_smul_half`,
`symmetrizedTerm_comp_eq`), `(g*)⁻¹` reads the links translated back
(`pullbackEquiv_symm_blockSymm_one_one_linkEquiv`), and the step symmetries are the carrier's
conjugated (`blockSymm_mul_blockSymm_one_one_half`,
`pullbackEquiv_symm_toLatticeIsometry_of_mul_eq`). -/
theorem exists_chargeCeiling_centred_expansion_add_seam_forall_level (ρ : ℝ) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ} (hε : 0 < ε) {αh : ℝ}
    (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ γ₅ > 0, ∃ C₅ ≥ 1, ∃ az > 0, ∃ C₀₀ ≥ 1, (∀ t : ℕ → ℕ,
      IsZeroBlockedHolderConstant ρ L αh γ₅ C₅ t ∧ IsLevelZeroKernelConstant ρ L az C₀₀ t) ∧
      ∃ γd : ℝ, γd = min γ₅ az / 2 ∧
      ∃ a' : ℝ, a' = max C₅ C₀₀ * ∑' n : Fin 3 → ℤ, Real.exp (-(γd * ‖n‖)) ∧ 0 < γd ∧ 0 ≤ a' ∧
      (∀ t : ℕ → ℕ, IsZeroRowConstant ρ L αh γd a' t) ∧
      ∀ κ : ℝ, 0 ≤ κ → ∀ κw : ℝ, κ + 2 ≤ κw →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ CF CPph γw : ℝ, 0 ≤ γw →
      32 * a' * Real.exp (27 * κw) ≤ CF →
      (∀ (N' : ℕ) [NeZero N'], ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * N') → L ∣ sc → Odd (sc / L) →
      3 * sc + L ≤ L ^ 0 * (L * N') → 4 * L < sc →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' κw ≤ (sc : ℝ) →
      L * sc ∣ L * N' → Odd ((L * N') / (L * sc)) → 13 ≤ (L * N') / (L * sc) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ B : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ,
      (∃ A₀ A₁ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ,
        (fun l ↦ B (LatticeLink.equivCubicalCell l)) = A₀ + A₁ ∧ (∀ l, (A₀ l).im = 0) ∧
        (∀ l, ‖A₁ l‖ < e ^ (-1 + ε)) ∧ ∀ k : Fin 3 → ZMod K,
          ∃ lam : (Fin 3 → ZMod (L ^ 0 * (L * N'))) → ℝ,
          ∀ (y : Fin 3 → ZMod (L ^ 0 * (L * N'))) (μ : Fin 3),
            ‖fun σ ↦ (y σ - ((sc * (k σ).val : ℕ) : ZMod (L ^ 0 * (L * N')))).valMinAbs‖ <
              11 * (sc : ℝ) / 2 →
            ‖fun σ ↦ ((y + Pi.single μ 1 : Fin 3 → ZMod (L ^ 0 * (L * N'))) σ -
              ((sc * (k σ).val : ℕ) : ZMod (L ^ 0 * (L * N')))).valMinAbs‖ < 11 * (sc : ℝ) / 2 →
            ‖A₀ ⟨y, μ⟩ - (gradient (Pi.single · 1) lam ⟨y, μ⟩ : ℂ)‖ < e ^ (-1 + ε)) →
      ∀ α : Set.powersetCard (Fin 3) 1 → ℝ,
      let ψ := (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
        (torusCast_single (L ^ 0 * (L * N')))
      let Φ : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ≃
          ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) :=
        (chamberEquiv (MulAction.toPerm (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)))
          1).prodCongr (Equiv.refl (Fin 2 ⊕ Fin 2))
      let Bχ : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ :=
        pullback ψ.toFun ψ.dirs ψ.sign (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1
          fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)
      let F₀c : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) →
          Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
        fun C ↦ chamberDiracC (torusCast (L ^ 0 * (L * N')))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          (expLinkC e C) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1 +
              fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
          (expPhaseC e (fun (D : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ)
              (v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ↦ (contourSumₗ
              (fun ν : Fin 3 ↦ torusCast (L ^ 0 * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ 0 * (L * N'))
                ((L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
              (torusLift v.1 -
                (L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D)) C)
      let Kc : Finset (Fin 3 → ZMod K) → ℝ →
          (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) →
          Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
        fun Z y C ↦ (levelZeroPolymerKernel (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ 0 * (L * N')))
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
            (L : ℝ)⁻¹ sc (expLinkC e ((ψ.pullbackEquiv ℂ 1).symm C))
            (expPhaseC e (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
              ((ψ.pullbackEquiv ℂ 1).symm C))
            (fun k ↦ cubeNeighbours k) Z y).submatrix Φ Φ
      let Et : Finset (Fin 3 → ZMod K) →
          (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun Z C ↦
        localDeterminantZero (F₀c C) (1 ⊗ₖ fromBlocks 0 1 1 0) (fun y ↦ Kc Z y C)
      let Pk : Finset (Finset (Fin 3 → ZMod K)) := univ.filter fun X ↦
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected
      (∀ Z : Finset (Fin 3 → ZMod K), MeasureTheory.IntegrableOn (fun y : ℝ ↦ (y : ℂ)⁻¹ *
          (F₀c (B + Bχ) * Kc Z y (B + Bχ)).trace) (Set.Ioi 1) ∧
        IntervalIntegrable (fun y : ℝ ↦ (((1 : Matrix
            ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3))
            ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ℂ) ⊗ₖ
              (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)) *
          Kc Z y (B + Bχ)).trace) MeasureTheory.volume 0 1) ∧
      (F₀c (B + Bχ)).det = Complex.exp (∑ Z ∈ Pk, Et Z (B + Bχ)) ∧
      (F₀c (B + Bχ)).det / (F₀c Bχ).det =
        Complex.exp (∑ Z ∈ Pk, (symmetrizedTerm (Et Z) (B + Bχ) - symmetrizedTerm (Et Z) Bχ)) ∧
      (∀ X : Finset (Fin 3 → ZMod K),
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
        ‖Et X (B + Bχ)‖ ≤
          16 * 54 * (64 * (72 ^ 54 / 36) * max CF
            (max (116 * CPph * (sc : ℝ) ^ (402 * (1 / 54 : ℝ)))
              (4 * Real.exp (2 * γw) * (sc : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
            max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
              (2 + 58 * Real.exp 1 + Real.exp 1) * (sc : ℝ) ^ 3 *
            Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
        ‖symmetrizedTerm (Et X) (B + Bχ)‖ ≤
          16 * 54 * (64 * (72 ^ 54 / 36) * max CF
            (max (116 * CPph * (sc : ℝ) ^ (402 * (1 / 54 : ℝ)))
              (4 * Real.exp (2 * γw) * (sc : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
            max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
              (2 + 58 * Real.exp 1 + Real.exp 1) * (sc : ℝ) ^ 3 *
            Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
        AnalyticAt ℂ (Et X) (B + Bχ) ∧ AnalyticAt ℂ (symmetrizedTerm (Et X)) (B + Bχ) ∧
        (γw ≤ γd → ∀ (y : ℝ)
          (v : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
          (v' : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)),
          ∑ j : Fin 2 ⊕ Fin 2, ‖Kc X y (B + Bχ) v (v', j)‖ ≤
            32 * a' * Real.exp (27 * κw) * (1 + |y|)⁻¹ *
            Real.exp (-(γw * ZMod.torusSupDist v.1.1 v'.1) -
              κw * AbelianGauge.Polymer.size K X))) ∧
      (∀ (Z : Finset (Fin 3 → ZMod K))
        (D D' : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
        (∀ x μ, cubeIndex sc K (x + fun _ ↦ (((sc / 2 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N')))) ∈ Z →
          D' (linkEquiv (x, μ)) = D (linkEquiv (x, μ))) →
        Et Z D' = Et Z D ∧ symmetrizedTerm (Et Z) D' = symmetrizedTerm (Et Z) D) ∧
      (∀ (Z : Finset (Fin 3 → ZMod K))
        (D : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
        symmetrizedTerm (Et Z) (-D) = symmetrizedTerm (Et Z) D ∧
          starRingEnd ℂ (symmetrizedTerm (Et Z) (star D)) = symmetrizedTerm (Et Z) D) ∧
      (∀ (Z : Finset (Fin 3 → ZMod K)) (lam : (Fin 3 → ZMod (L ^ 0 * (L * N'))) → ℝ)
        (D D' : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
        (∀ l, D' l = D l - ((lam ((linkEquiv.symm l).1 +
          torusCast (L ^ 0 * (L * N')) (Pi.single (linkEquiv.symm l).2 1)) -
            lam (linkEquiv.symm l).1 : ℝ) : ℂ)) →
        symmetrizedTerm (Et Z) D' = symmetrizedTerm (Et Z) D) ∧
      ∀ (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ) (Z : Finset (Fin 3 → ZMod K))
        (D : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
        symmetrizedTerm (Et Z)
          (pullback ((blockSymm 1 r ((sc : ℤ) • t)).toLatticeIsometry
              (torusCast_single (L ^ 0 * (L * N')))).toFun
            ((blockSymm 1 r ((sc : ℤ) • t)).toLatticeIsometry
              (torusCast_single (L ^ 0 * (L * N')))).dirs
            ((blockSymm 1 r ((sc : ℤ) • t)).toLatticeIsometry
              (torusCast_single (L ^ 0 * (L * N')))).sign
            (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 D) =
          symmetrizedTerm (Et (Z.image (MulAction.toPerm (blockSymm 1 r t)))) D) ∧
      (∀ (N' k₀ : ℕ) [NeZero N'], 1 ≤ k₀ → ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
      Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
      4 * (L * L ^ k₀) < sc →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' κw ≤ ((sc / L ^ k₀ : ℕ) : ℝ) →
      L * (sc / L ^ k₀) ∣ L * N' → Odd ((L * N') / (L * (sc / L ^ k₀))) →
      13 ≤ (L * N') / (L * (sc / L ^ k₀)) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ B : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ,
      (∃ A₀ A₁ : LatticeLink (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) → ℂ,
        (fun l ↦ B (LatticeLink.equivCubicalCell l)) = A₀ + A₁ ∧ (∀ l, (A₀ l).im = 0) ∧
        (∀ l, ((L ^ k₀ : ℕ) : ℝ) * ‖A₁ l‖ < e ^ (-1 + ε)) ∧ ∀ c : Fin 3 → ZMod K,
          ∃ lam : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) → ℝ,
          ∀ (y : Fin 3 → ZMod (L ^ k₀ * (L * N'))) (μ : Fin 3),
            ‖fun σ ↦ (y σ - ((sc * (c σ).val : ℕ) : ZMod (L ^ k₀ * (L * N')))).valMinAbs‖ <
              11 * (sc : ℝ) / 2 →
            ‖fun σ ↦ ((y + Pi.single μ 1 : Fin 3 → ZMod (L ^ k₀ * (L * N'))) σ -
              ((sc * (c σ).val : ℕ) : ZMod (L ^ k₀ * (L * N')))).valMinAbs‖ <
              11 * (sc : ℝ) / 2 →
            ((L ^ k₀ : ℕ) : ℝ) * ‖A₀ ⟨y, μ⟩ - (gradient (Pi.single · 1) lam ⟨y, μ⟩ : ℂ)‖ <
              e ^ (-1 + ε)) →
      ∀ α : Set.powersetCard (Fin 3) 1 → ℝ,
      let ψ := (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
        (torusCast_single (L ^ k₀ * (L * N')))
      let Φ : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ≃
          ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) :=
        (chamberEquiv (MulAction.toPerm (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)))
          1).prodCongr (Equiv.refl (Fin 2 ⊕ Fin 2))
      let Bχ : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ :=
        pullback ψ.toFun ψ.dirs ψ.sign (fun μ ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single μ 1)) 1
          fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ)
      let βc : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) → Fin 3 → ZMod (L * N') :=
        fun v ↦ torusCoarse (L ^ k₀) (L * N')
          (v.1 + fun _ ↦ (((L ^ k₀ / 2 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N'))))
      let ψc : (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) →
          (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) → ℂˣ := fun C ↦
        expPhaseC e (fun (D : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ)
            (v : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ↦
            (∑ j ∈ range k₀, contourSumₗ
              (fun ν : Fin 3 ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single ν 1))
              (torusCast (L ^ k₀ * (L * N')) (((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
                (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ))))
              (((L ^ j : ℕ) : ℤ) • blockIndex (L ^ j)
                  (torusLift v.1 + fun _ ↦ ((L ^ j / 2 : ℕ) : ℤ)) -
                ((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
                  (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ)))).complexExtend
              (latticeLinkField D)) C
      let Pc : (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) →
          Matrix ((Fin 3 → ZMod (L * N')) × (Fin 2 ⊕ Fin 2))
            ((Fin 3 → ZMod (L * N')) × (Fin 2 ⊕ Fin 2)) ℂ := fun C ↦
        blockMeanUnits (fun z : Fin 3 → ZMod (L * N') ↦
            torusCoarse L N' (z + fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
          (expPhaseC e (fun
              (D : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ)
              (z : Fin 3 → ZMod (L * N')) ↦
              (contourSumₗ (fun ν : Fin 3 ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single ν 1))
                (torusCast (L ^ k₀ * (L * N')) (((L ^ (k₀ + 1) : ℕ) : ℤ) •
                  blockIndex L (torusLift z + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
                (((L ^ k₀ : ℕ) : ℤ) • torusLift z - ((L ^ (k₀ + 1) : ℕ) : ℤ) •
                  blockIndex L (torusLift z + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
                (latticeLinkField D)) C)
      let Fc : (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) →
          Matrix (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
        fun C ↦
        blockedChamberDiracC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
          (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (expLinkC e C)
          (1 ⊗ₖ fromBlocks 0 1 1 0)
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) βc (ψc C) *
            blockAverageUnits (s := Fin 2 ⊕ Fin 2) βc (ψc C))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) βc (ψc C) * Pc C *
            blockAverageUnits (s := Fin 2 ⊕ Fin 2) βc (ψc C))
          (fun _ ↦ ((((L ^ k₀ : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k₀ : ℝ) : ℂ))
      let δZc : (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun C ↦
        (((blockPenaltyCoeff L k₀ : ℝ) : ℂ) • 1 + (((L : ℝ)⁻¹ : ℝ) : ℂ) • Pc C -
          blockAverageUnits (s := Fin 2 ⊕ Fin 2) βc (ψc C) * (Fc C)⁻¹ *
          (((((L ^ k₀ : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k₀ ^ 2 : ℝ) : ℂ) •
            blockLiftUnits (s := Fin 2 ⊕ Fin 2) βc (ψc C))).det
      let Gc : Finset (Fin 3 → ZMod K) →
          (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) → ℝ →
          Matrix (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
            (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
        fun Z C y ↦
        (blockedPropagatorC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N'))) L (L ^ k₀)
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc
              (fromBlocks 0 1 1 0) ((L ^ k₀ : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹
              (expLinkC e ((ψ.pullbackEquiv ℂ 1).symm C))
              (blockAverageUnits
                (fun v : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) ↦
                  torusCoarse (L ^ k₀) (L * N') v.1)
                (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift)
                  ((ψ.pullbackEquiv ℂ 1).symm C)))
              (blockLiftUnits
                (fun v : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) ↦
                  torusCoarse (L ^ k₀) (L * N') v.1)
                (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift)
                  ((ψ.pullbackEquiv ℂ 1).symm C)))
              (blockMeanUnits (torusCoarse L N') (expPhaseC e
                (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N'))
                  ((ψ.pullbackEquiv ℂ 1).symm C)))
          (fun k ↦ cubeNeighbours k) Z y).submatrix Φ Φ
      let Sc : Matrix ((Fin 3 → ZMod (L * N')) × (Fin 2 ⊕ Fin 2))
          ((Fin 3 → ZMod (L * N')) × (Fin 2 ⊕ Fin 2)) ℂ := 1 ⊗ₖ fromBlocks 0 1 1 0
      let Ic : Finset (Fin 3 → ZMod K) →
          (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) → ℝ → ℂ := fun Z C y ↦
        (Sc * (coarsePenaltyInverse Sc (Pc C) (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ y *
          blockAverageUnits (s := Fin 2 ⊕ Fin 2) βc (ψc C) * Gc Z C y *
          blockLiftUnits (s := Fin 2 ⊕ Fin 2) βc (ψc C) *
          coarsePenaltyInverse Sc (Pc C) (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ y)).trace
      let Et : Finset (Fin 3 → ZMod K) →
          (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun Z C ↦
        localDeterminant Sc (Pc C) (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹
          (((L ^ k₀ : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k₀ ^ 2)
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2) βc (ψc C))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) βc (ψc C)) (Gc Z C)
      let Pk : Finset (Finset (Fin 3 → ZMod K)) := univ.filter fun X ↦
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected
      (∀ Z : Finset (Fin 3 → ZMod K), MeasureTheory.IntegrableOn (Ic Z (B + Bχ)) (Set.Ioi 0)) ∧
      IsUnit (Fc (B + Bχ)).det ∧
      δZc (B + Bχ) = Complex.exp (((4 * ((1 - ((L : ℝ) ^ 3)⁻¹) *
          Real.log (blockPenaltyCoeff L k₀) + ((L : ℝ) ^ 3)⁻¹ *
            Real.log (blockPenaltyCoeff L k₀ + (L : ℝ)⁻¹)) *
              ((L * N' : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) + ∑ Z ∈ Pk, Et Z (B + Bχ)) ∧
      δZc (B + Bχ) / δZc Bχ =
        Complex.exp (∑ Z ∈ Pk, (symmetrizedTerm (Et Z) (B + Bχ) - symmetrizedTerm (Et Z) Bχ)) ∧
      (∀ X : Finset (Fin 3 → ZMod K),
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
        ‖Et X (B + Bχ)‖ ≤
          16 * 54 * (64 * (72 ^ 54 / 36) * max CF
            (max (116 * CPph * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (402 * (1 / 54 : ℝ)))
              (4 * Real.exp (2 * γw) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
            max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
              (2 + 58 * Real.exp 1 + Real.exp 1) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
            Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
        ‖symmetrizedTerm (Et X) (B + Bχ)‖ ≤
          16 * 54 * (64 * (72 ^ 54 / 36) * max CF
            (max (116 * CPph * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (402 * (1 / 54 : ℝ)))
              (4 * Real.exp (2 * γw) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
            max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
              (2 + 58 * Real.exp 1 + Real.exp 1) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
            Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
        AnalyticAt ℂ (Et X) (B + Bχ) ∧ AnalyticAt ℂ (symmetrizedTerm (Et X)) (B + Bχ) ∧
        (γw ≤ γd → ∀ (y : ℝ)
          (x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
          (z' : Fin 3 → ZMod (L * N')),
          ((L ^ k₀ : ℕ) : ℝ)⁻¹ * ∑ x' ∈ univ.filter
              (fun x' : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
                (Fin 2 ⊕ Fin 2) ↦ βc x'.1 = z'), ‖Gc X (B + Bχ) y x x'‖ ≤
            32 * a' * Real.exp (27 * κw) *
            Real.exp (-(γw * ZMod.torusSupDist (βc x.1) z') -
              κw * AbelianGauge.Polymer.size K X))) ∧
      (∀ (Z : Finset (Fin 3 → ZMod K))
        (D D' : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
        (∀ x μ,
          cubeIndex sc K (x + fun _ ↦ (((sc / 2 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))) ∈ Z →
          D' (linkEquiv (x, μ)) = D (linkEquiv (x, μ))) →
        Et Z D' = Et Z D ∧ symmetrizedTerm (Et Z) D' = symmetrizedTerm (Et Z) D) ∧
      (∀ (Z : Finset (Fin 3 → ZMod K))
        (D : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
        symmetrizedTerm (Et Z) (-D) = symmetrizedTerm (Et Z) D ∧
          starRingEnd ℂ (symmetrizedTerm (Et Z) (star D)) = symmetrizedTerm (Et Z) D) ∧
      (∀ (Z : Finset (Fin 3 → ZMod K)) (lam : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) → ℝ)
        (D D' : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
        (∀ l, D' l = D l - ((lam ((linkEquiv.symm l).1 +
          torusCast (L ^ k₀ * (L * N')) (Pi.single (linkEquiv.symm l).2 1)) -
            lam (linkEquiv.symm l).1 : ℝ) : ℂ)) →
        symmetrizedTerm (Et Z) D' = symmetrizedTerm (Et Z) D) ∧
      ∀ (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ) (Z : Finset (Fin 3 → ZMod K))
        (D : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
        symmetrizedTerm (Et Z)
          (pullback ((blockSymm 1 r ((sc : ℤ) • t)).toLatticeIsometry
              (torusCast_single (L ^ k₀ * (L * N')))).toFun
            ((blockSymm 1 r ((sc : ℤ) • t)).toLatticeIsometry
              (torusCast_single (L ^ k₀ * (L * N')))).dirs
            ((blockSymm 1 r ((sc : ℤ) • t)).toLatticeIsometry
              (torusCast_single (L ^ k₀ * (L * N')))).sign
            (fun μ ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single μ 1)) 1 D) =
          symmetrizedTerm (Et (Z.image (MulAction.toPerm (blockSymm 1 r t)))) D) := by
  obtain ⟨γ₅, hγ₅, C₅, hC₅, az, haz, C₀₀, hC₀₀, hZP, γd, hγd', a', ha'', hγd, ha', Z, H⟩ :=
    exists_chargeCeiling_localDeterminantExpansion_add_seam_forall_level ρ hρ hρ1 L hL hL1 hε
      hαh0 hαh1
  refine ⟨γ₅, hγ₅, C₅, hC₅, az, haz, C₀₀, hC₀₀, hZP, γd, hγd', a', ha'', hγd, ha', Z,
    fun κ hκ κw hκw ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ κw hκw
  exact ⟨ē₀, hē₀, fun CF CPph γw hγw hCF ↦
    ⟨levelZero_centred_expansion_add_seam_of_cornered ρ L hL (H CF CPph γw hγw hCF).1,
      depth_centred_expansion_add_seam_of_cornered ρ L hL (H CF CPph γw hγw hCF).2⟩⟩

end AllLevelsDepth

end AffineSignedPerm
