/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroCovarianceLatticeSeam
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFluctuationFieldReality

/-!
# The level-zero fluctuation shift under the lattice symmetries

The premise `hshift` of `finiteActivity_finsetCongr` for the level-zero finite activity
(`levelZeroFiniteActivity`, the shift `ψ^# ↦ ψ^# + W_0^#(s'', B)`, QED3.tex 31a47c5
l.11388–11393 at `k = 0`), for the lattice line of [NL1, prop:rgnl-symmetries]
(eq:rgnl-lattice-symmetry, l.12258–12259; proof l.12302–12318: "Transported endpoints give
covariance of the Hölder quotients, hence of `J_k^# Ψ, W_k^#`"), at the step data and at the
antiperiodic fermion connection `B + A_χ` (`e^{i q α {ν}} = -1`, l.948–949). At `k = 0` the old
generators are the activity legs (no unit labels `Ψ`, no first-localization legs), so RN1's
lattice substitution is `chamberLatticeSubst g ε_g ![S', M₁]` itself; the barred field
`W̄_0^# = H_0^#` is spin-scalar, so the barred spin matrix `M₁` is free (RN1's `(S⁻¹)ᵀ` is an
instance; no relation `(S⁻¹)ᵀ = ±𝖢⁻¹ S 𝖢` is used).

* `Extraction.monomialSubst_genAct_eq_pairMap`, `Extraction.chamberLatticeSubst_eq_pairMap`:
  RN1's `a_g` on the activity legs is the pair substitution `pairMap (Π K₀ᵀ) (Π K₁ᵀ)`, `Π` the
  signed relabelling of the legs, `K_ω = 1 ⊗ M ω` read through `activityLegChart`.
* `Extraction.siteSpinMatrix_mul_eq_of_transpose_mul`,
  `Extraction.pairMap_siteSpinMatrix_comp_pairMap_of_transpose_mul`: from the covariance of the
  evaluated rows, `h ∘ pairMap E Ē = pairMap E' Ē' ∘ a_g` with
  `h = pairMap (siteSpinMatrix ρ ε_u M₀) (siteSpinMatrix ρ ε_u M₁)` on the fluctuation generators.
* `levelZeroDiagonal_mul_levelZeroCovariance_mul_eq_connectionAct_add_seam`: the row identity
  `(H_0 Γ_0)(t ∘ g_K; B + A_χ) (1 ⊗ S') diag(ε_g) =
  (1 ⊗ S') diag(ε_g) (H_0 Γ_0)(t; g B + A_χ)(g̃ ·, g̃ ·)`.
* `transpose_levelZeroFluctuationField_mul_blockSymm_add_seam`,
  `transpose_barLevelZeroFluctuationField_mul_blockSymm_add_seam`: the evaluated rows `W_0^#`,
  `W̄_0^#` (the Hölder quotients at the transports `U_{±(B + A_χ)}`, covariant up to the signs,
  `pairTransport_connectionAct_add_seam`; the weights `d_X^α` invariant).
* `pairMap_siteSpinMatrix_comp_pairMap_levelZeroFluctuationField_blockSymm_add_seam`,
  `map_prodMap_fluctuationShift_levelZeroFluctuationField_blockSymm_add_seam`: the shift identity
  `hshift` in the `k = 0` shape.

## References

* [NL1] *Nonlinear renormalization step* (QED3.tex at 31a47c5), prop:rgnl-symmetries.
* [RN1] *Relevant extraction and contraction of local interactions*, §2.2.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  CubicalCochain Parametrix ChamberDirac AffineSignedPerm EuclideanSpace
open scoped Kronecker

namespace AbelianGauge.Extraction

section PairMapForm

variable {N sc : ℕ} {s : Type*} [Fintype s] [DecidableEq s] [NeZero N]
  [LinearOrder (ActivityLeg N sc s)]

/-- **The relabelling of the activity legs as a pair substitution**:
`e_{(ξ, ω)} ↦ f(ξ) e_{(g ξ, ω)}` is `pairMap Π Π` with `Π = diag(f)(g⁻¹ ·, ·)`. -/
theorem monomialSubst_genAct_eq_pairMap (g : AffineSignedPerm (Fin 3))
    (f : ActivityLeg N sc s → ℂ) :
    monomialSubst (genAct g) (fun j ↦ f (ofLex j).1) =
      pairMap ((diagonal f).submatrix (legAct g).symm id)
        ((diagonal f).submatrix (legAct g).symm id) := by
  have hs : ∀ ξ k : ActivityLeg N sc s, (diagonal f).submatrix (legAct g).symm id k ξ =
      if k = legAct g ξ then f ξ else 0 := fun ξ k ↦ by
    rw [submatrix_apply, id_eq, diagonal_apply]
    by_cases h : k = legAct g ξ
    · subst h
      simp
    · have h' : (legAct g).symm k ≠ ξ := fun h' ↦ h (by rw [← h', Equiv.apply_symm_apply])
      simp [h, h']
  refine Module.Basis.ext (Pi.basisFun ℂ (ActivityLeg N sc s ×ₗ Fin 2)) fun j ↦ ?_
  obtain ⟨⟨ξ, c⟩, rfl⟩ := toLex.surjective j
  rw [monomialSubst_basisFun, Pi.basisFun_apply, Pi.basisFun_apply]
  fin_cases c
  · simp only [Fin.zero_eta, Fin.isValue, pairMap_single_zero, hs, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ofLex_toLex]
    rfl
  · simp only [Fin.mk_one, Fin.isValue, pairMap_single_one, hs, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ofLex_toLex]
    rfl

/-- **RN1's lattice substitution of the activity legs as a pair substitution**:
`chamberLatticeSubst g ε M = pairMap (Π K₀ᵀ) (Π K₁ᵀ)`, `Π = diag(ε ∘ legSite)(g⁻¹ ·, ·)` the signed
relabelling of the legs and `K_ω = 1 ⊗ M ω` read through `activityLegChart`
(`monomialSubst_genAct_eq_pairMap`, `legSpinSubst_eq_pairMap`). -/
theorem chamberLatticeSubst_eq_pairMap (g : AffineSignedPerm (Fin 3)) (ε : (Fin 3 → ZMod N) → ℂ)
    (M : Fin 2 → Matrix s s ℂ) :
    chamberLatticeSubst g ε M = pairMap
      ((diagonal fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)).submatrix (legAct g).symm id *
        (((1 : Matrix (ChamberSite N ⊕ HolderPair N sc) (ChamberSite N ⊕ HolderPair N sc) ℂ) ⊗ₖ
          M 0).submatrix activityLegChart activityLegChart)ᵀ)
      ((diagonal fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)).submatrix (legAct g).symm id *
        (((1 : Matrix (ChamberSite N ⊕ HolderPair N sc) (ChamberSite N ⊕ HolderPair N sc) ℂ) ⊗ₖ
          M 1).submatrix activityLegChart activityLegChart)ᵀ) := by
  rw [chamberLatticeSubst, monomialSubst_genAct_eq_pairMap g fun ξ ↦ ε (legSite ξ),
    legSpinSubst_eq_pairMap, pairMap_comp_pairMap]

end PairMapForm

section SiteSpin

variable {N sc : ℕ} [NeZero N] {s B₁ : Type*} [Fintype s] [DecidableEq s] [Fintype B₁]
  [DecidableEq B₁]

/-- **The fluctuation fields under the lattice substitution of the activity legs** (the `k = 0`
form of `siteSpinMatrix_mul_fromCols_eq`: no unit legs): if the evaluated rows satisfy
`Eᵀ (1 ⊗ M) diag(ε_u) = K_act(M) diag(ε ∘ legSite) E'ᵀ(g̃ ·, ρ ·)`, then
`P_h E = E' (Π Kᵀ)` for the site–spin matrix `P_h = siteSpinMatrix ρ ε_u M` of the fluctuation
generators and the matrix `Π Kᵀ` of `a_g` (`chamberLatticeSubst_eq_pairMap`). -/
theorem siteSpinMatrix_mul_eq_of_transpose_mul (ρ : B₁ ≃ B₁) (εu : B₁ → ℂ)
    (g : AffineSignedPerm (Fin 3)) (ε : (Fin 3 → ZMod N) → ℂ) (M : Matrix s s ℂ)
    {E E' : Matrix (B₁ × s) (ActivityLeg N sc s) ℂ}
    (hE : Eᵀ * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M) * diagonal (fun e : B₁ × s ↦ εu e.1) =
      fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ M) 0 0
          ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ M) *
        diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) *
        E'ᵀ.submatrix (legAct g) (ρ.prodCongr (Equiv.refl s))) :
    siteSpinMatrix ρ εu M * E =
      E' * ((diagonal fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)).submatrix (legAct g).symm id *
        (((1 : Matrix (ChamberSite N ⊕ HolderPair N sc) (ChamberSite N ⊕ HolderPair N sc) ℂ) ⊗ₖ
          M).submatrix activityLegChart activityLegChart)ᵀ) := by
  have hT := congrArg transpose hE
  rw [transpose_mul, transpose_mul, transpose_mul, transpose_mul, transpose_transpose,
    diagonal_transpose, diagonal_transpose, transpose_submatrix, transpose_transpose] at hT
  rw [siteSpinMatrix_eq_submatrix, submatrix_activityLegChart_one_kronecker]
  have hl : (diagonal (fun e : B₁ × s ↦ εu e.1) * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M)ᵀ).submatrix
      (ρ.symm.prodCongr (Equiv.refl s)) id * E = (diagonal (fun e : B₁ × s ↦ εu e.1) *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M)ᵀ * E).submatrix (ρ.symm.prodCongr (Equiv.refl s)) id := by
    ext i j
    simp [Matrix.mul_apply]
  have hd : E' * (diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ))).submatrix
      (legAct g).symm id = E'.submatrix id (legAct g) *
        diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) := by
    ext i j
    rw [Matrix.mul_apply, mul_diagonal, Finset.sum_eq_single ((legAct g) j)]
    · simp
    · intro k _ hk
      have hk' : (legAct g).symm k ≠ j := fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply])
      simp [hk']
    · simp
  have hs : ∀ Y : Matrix (ActivityLeg N sc s) (ActivityLeg N sc s) ℂ,
      (E'.submatrix (ρ.prodCongr (Equiv.refl s)) (legAct g) * Y).submatrix
        (ρ.symm.prodCongr (Equiv.refl s)) id = E'.submatrix id (legAct g) * Y := fun Y ↦ by
    ext ⟨b, β⟩ j
    simp [Matrix.mul_apply]
  rw [hl, Matrix.mul_assoc, hT, hs, ← Matrix.mul_assoc E', hd, Matrix.mul_assoc]

/-- **The fluctuation fields intertwined by the lattice substitutions of the activity legs** (as
`siteSpinMatrix_mul_eq_of_transpose_mul` for both bars): `h ∘ pairMap E Ē = pairMap E' Ē' ∘ a_g`,
`h = pairMap (siteSpinMatrix ρ ε_u M₀) (siteSpinMatrix ρ ε_u M₁)` on the fluctuation generators,
`a_g = chamberLatticeSubst g ε ![M₀, M₁]`. -/
theorem pairMap_siteSpinMatrix_comp_pairMap_of_transpose_mul [LinearOrder (ActivityLeg N sc s)]
    [LinearOrder (B₁ × s)] (ρ : B₁ ≃ B₁) (εu : B₁ → ℂ) (g : AffineSignedPerm (Fin 3))
    (ε : (Fin 3 → ZMod N) → ℂ) (M₀ M₁ : Matrix s s ℂ)
    {E E' Eb Eb' : Matrix (B₁ × s) (ActivityLeg N sc s) ℂ}
    (hE : Eᵀ * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M₀) * diagonal (fun e : B₁ × s ↦ εu e.1) =
      fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ M₀) 0 0
          ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ M₀) *
        diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) *
        E'ᵀ.submatrix (legAct g) (ρ.prodCongr (Equiv.refl s)))
    (hEb : Ebᵀ * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ M₁) * diagonal (fun e : B₁ × s ↦ εu e.1) =
      fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ M₁) 0 0
          ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ M₁) *
        diagonal (fun ξ : ActivityLeg N sc s ↦ ε (legSite ξ)) *
        Eb'ᵀ.submatrix (legAct g) (ρ.prodCongr (Equiv.refl s))) :
    pairMap (siteSpinMatrix ρ εu M₀) (siteSpinMatrix ρ εu M₁) ∘ₗ pairMap E Eb =
      pairMap E' Eb' ∘ₗ chamberLatticeSubst g ε ![M₀, M₁] := by
  rw [chamberLatticeSubst_eq_pairMap, show (![M₀, M₁] : Fin 2 → Matrix s s ℂ) 0 = M₀ from rfl,
    show (![M₀, M₁] : Fin 2 → Matrix s s ℂ) 1 = M₁ from rfl, pairMap_comp_pairMap,
    pairMap_comp_pairMap, siteSpinMatrix_mul_eq_of_transpose_mul ρ εu g ε M₀ hE,
    siteSpinMatrix_mul_eq_of_transpose_mul ρ εu g ε M₁ hEb]

end SiteSpin

end AbelianGauge.Extraction

namespace AbelianGauge

open Extraction OddCover ZMod

section LevelZeroShift

variable {L N' K sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s]

omit [NeZero L] [NeZero N'] [NeZero K] in
/-- **The Hölder pairs of FBM1's window have no tie**: `s / L` odd (so `s ≥ 1`) and
`3 s + L ≤ L^0 L N'` give `2 s < L^0 L N'`. -/
theorem two_mul_lt_levelZeroTorus_of_window (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N')) : 2 * sc < L ^ 0 * (L * N') := by
  have h1 : 0 < sc / L := hodd.pos
  have h2 : 0 < sc := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h1
  omega

/-- **The row identity of `H_0 Γ_0` at the moved seam-shifted connection** (the premise `hH` of
`evalMatrix_transpose_mul_firstLatticeMatrix` at `k = 0`: the columns are the chamber modes, which
move with `g̃`): in the setting of
`submatrix_levelZeroDiagonal_mul_levelZeroCovariance_connectionAct_add_seam`,
`(H_0 Γ_0)(t ∘ g_K; B + A_χ) (1 ⊗ S') diag(ε_g) =
(1 ⊗ S') diag(ε_g) (H_0 Γ_0)(t; g B + A_χ)(g̃ ·, g̃ ·)` (`ε_g² = 1`, `S' S = 1`). -/
theorem levelZeroDiagonal_mul_levelZeroCovariance_mul_eq_connectionAct_add_seam (hL : Odd L)
    (hNK : sc * K = L ^ 0 * (L * N')) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N')) {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ}
    (M q : ℝ) (r : SignedPerm (Fin 3)) (b : Fin 3 → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (Γ : Matrix s s ℂ) (bL : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (Bl : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
    (t : (Fin 3 → ZMod K) → ℂ) :
    (levelZeroDiagonal (s := s) sc K L (t ∘ MulAction.toPerm (blockSymm 1 r b)) *
        levelZeroCovariance γ w ρ (torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L M Γ bL sc
          (expLinkC q fun c ↦ (Bl + fun l ↦
            ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
              (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) :
              LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
            (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift) fun c ↦
            (Bl + fun l ↦
              ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
                (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) :
                LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
              (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours
          (t ∘ MulAction.toPerm (blockSymm 1 r b))) *
        ((1 : Matrix (ChamberSite (L ^ 0 * (L * N'))) (ChamberSite (L ^ 0 * (L * N'))) ℂ) ⊗ₖ S') *
        diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦
          latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) a.1.1) =
      ((1 : Matrix (ChamberSite (L ^ 0 * (L * N'))) (ChamberSite (L ^ 0 * (L * N'))) ℂ) ⊗ₖ S') *
        diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦
          latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) a.1.1) *
        (levelZeroDiagonal (s := s) sc K L t *
          levelZeroCovariance γ w ρ (torusCast _)
            (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L M Γ bL sc
            (expLinkC q fun c ↦ (connectionAct (blockSymm sc r b) Bl + fun l ↦
              ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
                (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) :
                LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
              (LatticeLink.equivCubicalCell.symm c))
            (expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift) fun c ↦
              (connectionAct (blockSymm sc r b) Bl + fun l ↦
                ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
                  (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) :
                  LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
                (LatticeLink.equivCubicalCell.symm c))
            cubeNeighbours t).submatrix
          ((chamberSiteAct (blockSymm sc r b)).prodCongr (Equiv.refl s))
          ((chamberSiteAct (blockSymm sc r b)).prodCongr (Equiv.refl s)) := by
  have hDD : diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦
        latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) a.1.1) *
      diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦
        latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) a.1.1) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun a ↦ latticeSymmetrySign_mul_self _ _ _)
  have hSS : ((1 : Matrix (ChamberSite (L ^ 0 * (L * N'))) (ChamberSite (L ^ 0 * (L * N'))) ℂ) ⊗ₖ
        S') * ((1 : Matrix (ChamberSite (L ^ 0 * (L * N'))) (ChamberSite (L ^ 0 * (L * N'))) ℂ) ⊗ₖ
        S) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, mul_eq_one_comm.1 hS, one_kronecker_one]
  rw [submatrix_levelZeroDiagonal_mul_levelZeroCovariance_connectionAct_add_seam hL hNK hdvd hodd
    hN3 M q r b hS hB Γ bL hχ Bl t]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc ((1 : Matrix (ChamberSite (L ^ 0 * (L * N')))
    (ChamberSite (L ^ 0 * (L * N'))) ℂ) ⊗ₖ S') (diagonal _) (diagonal _), hDD, Matrix.mul_one, hSS,
    Matrix.one_mul]

omit [NeZero K] in
/-- **The negated pair transports at the seam-shifted connection are lattice covariant up to the
antiperiodic signs** (the transports `U_{-(B + A_χ)}` of the barred rows, QED3.tex 31a47c5 l.11384;
`-(g B + A_χ) = g(-B) + A_{-χ}` and `-α_χ` is antiperiodic; `pairTransport_connectionAct_add_seam`):
for a pair without a tie, `U_{-(g B + A_χ)}(g c, g c') = ε_g(c) ε_g(c') U_{-(B + A_χ)}(c, c')`. -/
theorem pairTransport_neg_connectionAct_add_seam (q : ℝ) (g : AffineSignedPerm (Fin 3))
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (Bl : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
    {c c' : Fin 3 → ZMod (L ^ 0 * (L * N'))}
    (h : ∀ μ, 2 * (c' μ - c μ).valMinAbs.natAbs < L ^ 0 * (L * N')) :
    pairTransport q (-(connectionAct g Bl + fun l ↦
        ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) (g • c) (g • c') =
      latticeSymmetrySign (L ^ 0 * (L * N')) g c * latticeSymmetrySign (L ^ 0 * (L * N')) g c' *
        pairTransport q (-(Bl + fun l ↦
          ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
            (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) c c' := by
  have hneg : ∀ X : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ,
      -(X + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) =
      -X + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) (-αχ)
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) := fun X ↦ by
    funext l
    simp only [Pi.neg_apply, Pi.add_apply, map_neg, Complex.ofReal_neg, neg_add]
  have hχ' : ∀ ν, Complex.exp (Complex.I * q * (-αχ) (Set.powersetCard.ofSingleton ν)) = -1 :=
    fun ν ↦ by rw [Pi.neg_apply, Complex.ofReal_neg, mul_neg, Complex.exp_neg, hχ, inv_neg, inv_one]
  rw [hneg, hneg, ← map_neg]
  exact pairTransport_connectionAct_add_seam q g hχ' (-Bl) h

/-- **The evaluated rows of `W_0^#` under the lattice symmetries at the seam-shifted connection**
(the premise `hE` of `pairMap_siteSpinMatrix_comp_pairMap_of_transpose_mul` for FBM1's
`W_0^# = H_0^# Γ_0`, QED3.tex 31a47c5 l.11388–11393 at `k = 0`; NL1's "transported endpoints give
covariance of the Hölder quotients", l.12310–12311): at the step data, for odd `L`, `L ∣ s`,
`s / L` odd, `s K = L^0 L N'`, FBM1's window, a spin intertwiner `S S' = 1` of the hopping blocks,
`g = blockSymm s r b`, its chamber lift `g̃` and the antiperiodic character,
`W_0^#(t ∘ g_K; B + A_χ)ᵀ (1 ⊗ S') diag(ε_g) =
K_act(S') diag(ε_g ∘ legSite) W_0^#(t; g B + A_χ)ᵀ(g̃ ·, g̃ ·)`
(`levelZeroDiagonal_mul_levelZeroCovariance_mul_eq_connectionAct_add_seam`,
`pairTransport_connectionAct_add_seam`, `evalMatrix_transpose_mul_firstLatticeMatrix`; the
weights `d_X^α` are invariant, `torusSupDist_smul`). -/
theorem transpose_levelZeroFluctuationField_mul_blockSymm_add_seam (hL : Odd L)
    (hNK : sc * K = L ^ 0 * (L * N')) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N')) {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ}
    (m q α : ℝ) (r : SignedPerm (Fin 3)) (b : Fin 3 → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (Γ : Matrix s s ℂ) (bL : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (Bl : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
    (t : (Fin 3 → ZMod K) → ℂ) :
    (levelZeroFluctuationField (sc := sc) γ w ρ (torusCast _)
        (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
        (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift) q α L
        (Bl + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
        (t ∘ MulAction.toPerm (blockSymm 1 r b)))ᵀ *
        ((1 : Matrix (ChamberSite (L ^ 0 * (L * N'))) (ChamberSite (L ^ 0 * (L * N'))) ℂ) ⊗ₖ S') *
        diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦
          latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) a.1.1) =
      fromBlocks
          ((1 : Matrix (ChamberSite (L ^ 0 * (L * N'))) (ChamberSite (L ^ 0 * (L * N'))) ℂ) ⊗ₖ S')
          0 0 ((1 : Matrix (HolderPair (L ^ 0 * (L * N')) sc)
            (HolderPair (L ^ 0 * (L * N')) sc) ℂ) ⊗ₖ S') *
        diagonal (fun ξ : ActivityLeg (L ^ 0 * (L * N')) sc s ↦
          latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) (legSite ξ)) *
        (levelZeroFluctuationField (sc := sc) γ w ρ (torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
          (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift) q α L
          (connectionAct (blockSymm sc r b) Bl + fun l ↦
            ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
              (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) t)ᵀ.submatrix
          (legAct (blockSymm sc r b))
          ((chamberSiteAct (blockSymm sc r b)).prodCongr (Equiv.refl s)) := by
  have hsc := two_mul_lt_levelZeroTorus_of_window hodd hN3
  unfold levelZeroFluctuationField
  exact evalMatrix_transpose_mul_firstLatticeMatrix (chamberSiteAct (blockSymm sc r b))
    (fun x ↦ latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) x.1) (blockSymm sc r b)
    (latticeSymmetrySign_mul_self _ _) S'
    (levelZeroDiagonal_mul_levelZeroCovariance_mul_eq_connectionAct_add_seam hL hNK hdvd hodd hN3
      _ q r b hS hB Γ bL hχ Bl t)
    (fun x ↦ congrArg (fun d : ℕ ↦ (max (d : ℝ) 1) ^ α)
      (AffineSignedPerm.torusSupDist_smul (blockSymm sc r b) x.1.1.1 x.1.2.1))
    (fun x ↦ pairTransport_connectionAct_add_seam q (blockSymm sc r b) hχ Bl
      (two_mul_natAbs_valMinAbs_lt_of_holderPair hsc x))

/-- **The evaluated rows of `W̄_0^#` under the lattice symmetries at the seam-shifted connection**
(the premise `hEb` for FBM1's `W̄_0^# = H̄_0^#`, QED3.tex 31a47c5 l.11384–11393 at `k = 0`: the rows
of `H_0` and the transports `U_{-(B + A_χ)}`): `H_0` is diagonal, spin-scalar and moves with the
cubes, so EVERY barred spin matrix `M₁` is an intertwiner:
`W̄_0^#(t ∘ g_K; B + A_χ)ᵀ (1 ⊗ M₁) diag(ε_g) =
K_act(M₁) diag(ε_g ∘ legSite) W̄_0^#(t; g B + A_χ)ᵀ(g̃ ·, g̃ ·)`
(`submatrix_levelZeroDiagonal_blockSymm_smul`, `levelZeroDiagonal_mul_one_kronecker`,
`pairTransport_neg_connectionAct_add_seam`, `evalMatrix_transpose_mul_firstLatticeMatrix`). -/
theorem transpose_barLevelZeroFluctuationField_mul_blockSymm_add_seam (hL : Odd L)
    (hNK : sc * K = L ^ 0 * (L * N')) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N')) (q α : ℝ) (r : SignedPerm (Fin 3))
    (b : Fin 3 → ℤ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (M₁ : Matrix s s ℂ) (Bl : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
    (t : (Fin 3 → ZMod K) → ℂ) :
    (barLevelZeroFluctuationField (s := s) (sc := sc) q α L
        (Bl + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
        (t ∘ MulAction.toPerm (blockSymm 1 r b)))ᵀ *
        ((1 : Matrix (ChamberSite (L ^ 0 * (L * N'))) (ChamberSite (L ^ 0 * (L * N'))) ℂ) ⊗ₖ M₁) *
        diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦
          latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) a.1.1) =
      fromBlocks
          ((1 : Matrix (ChamberSite (L ^ 0 * (L * N'))) (ChamberSite (L ^ 0 * (L * N'))) ℂ) ⊗ₖ M₁)
          0 0 ((1 : Matrix (HolderPair (L ^ 0 * (L * N')) sc)
            (HolderPair (L ^ 0 * (L * N')) sc) ℂ) ⊗ₖ M₁) *
        diagonal (fun ξ : ActivityLeg (L ^ 0 * (L * N')) sc s ↦
          latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) (legSite ξ)) *
        (barLevelZeroFluctuationField (s := s) (sc := sc) q α L
          (connectionAct (blockSymm sc r b) Bl + fun l ↦
            ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
              (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) t)ᵀ.submatrix
          (legAct (blockSymm sc r b))
          ((chamberSiteAct (blockSymm sc r b)).prodCongr (Equiv.refl s)) := by
  have hsc := two_mul_lt_levelZeroTorus_of_window hodd hN3
  have hsco : Odd sc := Nat.mul_div_cancel' hdvd ▸ hL.mul hodd
  have : NeZero sc := ⟨hsco.pos.ne'⟩
  have hc : levelZeroDiagonal (N := L ^ 0 * (L * N')) (s := s) sc K L
        (t ∘ MulAction.toPerm (blockSymm 1 r b)) *
      diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦
        latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) a.1.1) =
      diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦
        latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) a.1.1) *
        levelZeroDiagonal (N := L ^ 0 * (L * N')) (s := s) sc K L
          (t ∘ MulAction.toPerm (blockSymm 1 r b)) := by
    rw [levelZeroDiagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun a ↦ mul_comm _ _)
  have hH : levelZeroDiagonal (N := L ^ 0 * (L * N')) (s := s) sc K L
        (t ∘ MulAction.toPerm (blockSymm 1 r b)) *
        ((1 : Matrix (ChamberSite (L ^ 0 * (L * N'))) (ChamberSite (L ^ 0 * (L * N'))) ℂ) ⊗ₖ M₁) *
        diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦
          latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) a.1.1) =
      ((1 : Matrix (ChamberSite (L ^ 0 * (L * N'))) (ChamberSite (L ^ 0 * (L * N'))) ℂ) ⊗ₖ M₁) *
        diagonal (fun a : ChamberSite (L ^ 0 * (L * N')) × s ↦
          latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) a.1.1) *
        (levelZeroDiagonal (N := L ^ 0 * (L * N')) (s := s) sc K L t).submatrix
          ((chamberSiteAct (blockSymm sc r b)).prodCongr (Equiv.refl s))
          ((chamberSiteAct (blockSymm sc r b)).prodCongr (Equiv.refl s)) := by
    rw [chamberSiteAct_blockSymm_eq_chamberEquiv,
      submatrix_levelZeroDiagonal_blockSymm_smul hsco hNK, levelZeroDiagonal_mul_one_kronecker,
      Matrix.mul_assoc, hc, ← Matrix.mul_assoc]
  unfold barLevelZeroFluctuationField
  exact evalMatrix_transpose_mul_firstLatticeMatrix (chamberSiteAct (blockSymm sc r b))
    (fun x ↦ latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) x.1) (blockSymm sc r b)
    (latticeSymmetrySign_mul_self _ _) M₁ hH
    (fun x ↦ congrArg (fun d : ℕ ↦ (max (d : ℝ) 1) ^ α)
      (AffineSignedPerm.torusSupDist_smul (blockSymm sc r b) x.1.1.1 x.1.2.1))
    (fun x ↦ pairTransport_neg_connectionAct_add_seam q (blockSymm sc r b) hχ Bl
      (two_mul_natAbs_valMinAbs_lt_of_holderPair hsc x))

/-- **The level-zero fluctuation fields intertwined by RN1's lattice substitution** (the lattice
line of the shift `ψ^# ↦ ψ^# + W_0^#(s'', B)`, QED3.tex 31a47c5 l.11388–11393, at `k = 0`; NL1's
eq:rgnl-lattice-symmetry, proof l.12309–12312): at the step data, for odd `L`, `L ∣ s`, `s / L` odd,
`s K = L^0 L N'`, FBM1's window, a spin intertwiner `S S' = 1` of the hopping blocks (no condition
on `Γ`), ANY barred spin matrix `M₁`, `g = blockSymm s r b`, its chamber lift `g̃`,
`g_K = blockSymm 1 r b` on the cubes and the antiperiodic character,
`h ∘ (W_0^#, W̄_0^#)(t ∘ g_K; B + A_χ) = (W_0^#, W̄_0^#)(t; g B + A_χ) ∘ a_g` with
`h = pairMap (siteSpinMatrix g̃ ε_g S') (siteSpinMatrix g̃ ε_g M₁)` on the fluctuation generators
and `a_g = chamberLatticeSubst g ε_g ![S', M₁]` on the activity legs (RN1's `a_g̃` at
`(S', M₁) = (S⁻¹, Sᵀ)`). -/
theorem pairMap_siteSpinMatrix_comp_pairMap_levelZeroFluctuationField_blockSymm_add_seam
    [LinearOrder (ActivityLeg (L ^ 0 * (L * N')) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * N')) × s)] (hL : Odd L)
    (hNK : sc * K = L ^ 0 * (L * N')) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N')) {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ}
    (m q α : ℝ) (r : SignedPerm (Fin 3)) (b : Fin 3 → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (Γ : Matrix s s ℂ) (bL : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (M₁ : Matrix s s ℂ) (Bl : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
    (t : (Fin 3 → ZMod K) → ℂ) :
    pairMap (siteSpinMatrix (chamberSiteAct (blockSymm sc r b))
        (fun x ↦ latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) x.1) S')
        (siteSpinMatrix (chamberSiteAct (blockSymm sc r b))
          (fun x ↦ latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) x.1) M₁) ∘ₗ
      pairMap (levelZeroFluctuationField (sc := sc) γ w ρ (torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
          (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift) q α L
          (Bl + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
            (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
          (t ∘ MulAction.toPerm (blockSymm 1 r b)))
        (barLevelZeroFluctuationField (s := s) (sc := sc) q α L
          (Bl + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
            (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
          (t ∘ MulAction.toPerm (blockSymm 1 r b))) =
    pairMap (levelZeroFluctuationField (sc := sc) γ w ρ (torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
          (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift) q α L
          (connectionAct (blockSymm sc r b) Bl + fun l ↦
            ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
              (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) t)
        (barLevelZeroFluctuationField (s := s) (sc := sc) q α L
          (connectionAct (blockSymm sc r b) Bl + fun l ↦
            ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
              (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) t) ∘ₗ
      chamberLatticeSubst (blockSymm sc r b)
        (latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b)) ![S', M₁] :=
  pairMap_siteSpinMatrix_comp_pairMap_of_transpose_mul _ _ _ _ S' M₁
    (transpose_levelZeroFluctuationField_mul_blockSymm_add_seam hL hNK hdvd hodd hN3 m q α r b hS
      hB Γ bL hχ Bl t)
    (transpose_barLevelZeroFluctuationField_mul_blockSymm_add_seam hL hNK hdvd hodd hN3 q α r b hχ
      M₁ Bl t)

/-- **The premise `hshift` of `finiteActivity_finsetCongr` for the level-zero finite activity**
(the shift `ψ^# ↦ ψ^# + W_0^#(s'', B)` of `levelZeroFiniteActivity`, QED3.tex 31a47c5
l.11388–11393, on the lattice line of eq:rgnl-lattice-symmetry, l.12258–12259, at `k = 0`;
`map_prodMap_fluctuationShift`): `h × a_g` carries the shift at `B + A_χ` and the parameters
`t ∘ g_K` to the shift at `g B + A_χ` and `t`, in the setting of
`pairMap_siteSpinMatrix_comp_pairMap_levelZeroFluctuationField_blockSymm_add_seam`. -/
theorem map_prodMap_fluctuationShift_levelZeroFluctuationField_blockSymm_add_seam
    [LinearOrder (ActivityLeg (L ^ 0 * (L * N')) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * N')) × s)] (hL : Odd L)
    (hNK : sc * K = L ^ 0 * (L * N')) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N')) {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ}
    (m q α : ℝ) (r : SignedPerm (Fin 3)) (b : Fin 3 → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (Γ : Matrix s s ℂ) (bL : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (M₁ : Matrix s s ℂ) (Bl : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
    (t : (Fin 3 → ZMod K) → ℂ)
    (x : ExteriorAlgebra ℂ (((ChamberSite (L ^ 0 * (L * N')) × s) ×ₗ Fin 2 → ℂ) ×
      (ActivityLeg (L ^ 0 * (L * N')) sc s ×ₗ Fin 2 → ℂ))) :
    map ((pairMap (siteSpinMatrix (chamberSiteAct (blockSymm sc r b))
        (fun x ↦ latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) x.1) S')
        (siteSpinMatrix (chamberSiteAct (blockSymm sc r b))
          (fun x ↦ latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) x.1) M₁)).prodMap
        (chamberLatticeSubst (blockSymm sc r b)
          (latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b)) ![S', M₁]))
      (fluctuationShift (pairMap (levelZeroFluctuationField (sc := sc) γ w ρ (torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
          (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift) q α L
          (Bl + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
            (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
          (t ∘ MulAction.toPerm (blockSymm 1 r b)))
        (barLevelZeroFluctuationField (s := s) (sc := sc) q α L
          (Bl + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
            (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
          (t ∘ MulAction.toPerm (blockSymm 1 r b)))) x) =
    fluctuationShift (pairMap (levelZeroFluctuationField (sc := sc) γ w ρ (torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
          (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift) q α L
          (connectionAct (blockSymm sc r b) Bl + fun l ↦
            ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
              (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) t)
        (barLevelZeroFluctuationField (s := s) (sc := sc) q α L
          (connectionAct (blockSymm sc r b) Bl + fun l ↦
            ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
              (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) t))
      (map ((pairMap (siteSpinMatrix (chamberSiteAct (blockSymm sc r b))
        (fun x ↦ latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) x.1) S')
        (siteSpinMatrix (chamberSiteAct (blockSymm sc r b))
          (fun x ↦ latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) x.1) M₁)).prodMap
        (chamberLatticeSubst (blockSymm sc r b)
          (latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b)) ![S', M₁])) x) :=
  map_prodMap_fluctuationShift
    (pairMap_siteSpinMatrix_comp_pairMap_levelZeroFluctuationField_blockSymm_add_seam hL hNK hdvd
      hodd hN3 m q α r b hS hB Γ bL hχ M₁ Bl t) x

end LevelZeroShift

end AbelianGauge
