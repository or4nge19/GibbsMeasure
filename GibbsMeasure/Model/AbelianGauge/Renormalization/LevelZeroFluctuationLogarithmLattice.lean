/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFiniteActivityLattice

/-!
# The level-zero connected logarithm `E_0^#` under the lattice symmetries

The lattice line of [NL1, prop:rgnl-symmetries] (eq:rgnl-lattice-symmetry, QED3.tex 31a47c5
l.12258–12259: `a_g̃ E_k^#(g̃Y; g̃A, g̃𝒞) = E_k^#(Y; A, 𝒞)`; proof l.12302–12318: "The photon box
measure is invariant. The preceding commutation rules through both localizations, integration
and the connected series prove eq:rgnl-lattice-symmetry") at `k = 0`, for NLM1's `E_0^#`
(`levelZeroFluctuationLogarithm`) at the step data and the antiperiodic fermion connection
(`e^{iqα{ν}} = -1`, l.948–949).

* `isLatticeCovariant_fluctuationActivity_liftContinuous_pairMap_const`: the connected logarithm
  of lifted local terms at a constant Gaussian weight `c` (the level-zero mode measure `1/48`,
  l.10990–10992) is lattice covariant under a contragredient pair substitution `Q Pᵀ = 1` (it
  fixes `c ⟨ψ̄, ψ⟩`), an invertible substitution of the old generators, a measure-preserving map of
  the box and an automorphism of the cube graph (the case `c = 1` is
  `isLatticeCovariant_fluctuationActivity_liftContinuous_pairMap`).
* `Extraction.det_chamberLatticeSubst_ne_zero`: RN1's `a_g = chamberLatticeSubst g ε M` is
  invertible for nonzero signs and invertible spin matrices.
* `isLatticeCovariant_levelZeroFluctuationLogarithm`: **eq:rgnl-lattice-symmetry for `E_0^#`**
  under the level-one block symmetries `g = blockSymm (L L^0 M) r a` acting on the level-zero torus
  (NL1's `(S, a) ↦ (S, a/L)`, l.12580; the polymers move by `blockSymm L r a`) with the
  seam-conjugated action `ζ ↦ (g (ζ.1 - A_χ) + A_χ, g ζ.2)` on all connection pairs.
* `isLatticeCovariant_levelZeroFluctuationLogarithm_add_seam`: the same read at the seam-shifted
  pair `(𝒜 + A_χ, 𝒞)` of `E_0^*`: covariance under `connectionPairAct g` (the input of the
  reblocking to `E_0^*`).

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5).
* [RN1] *Relevant extraction and contraction of local interactions*, §2.2.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

section LatticeLiftConst

open ExteriorAlgebra ExteriorAlgebra.WeightedEven MeasureTheory Extraction

variable {κ G Lb T D : Type*} [Fintype κ] [LinearOrder κ] [Fintype G] [LinearOrder G]
  (w : G → ℝ) (wW : ℝ) [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ G))]
  {Ω : Lb → Type*} [∀ l, TopologicalSpace (Ω l)] [Fact (∀ j, 0 < w j)] [Fintype Lb]
  [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
  [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l))
  [∀ l, IsProbabilityMeasure (μ l)] {n : ℕ} [Fintype T]

/-- **The lattice motions of `E^#` at a constant Gaussian weight** (home: beside
`isLatticeCovariant_fluctuationActivity_liftContinuous_pairMap`, its case `c = 1`; [NL1,
eq:rgnl-lattice-symmetry], QED3.tex 31a47c5 l.12314–12318, at the level-zero Gaussian of mode
measure `1/48`, l.10990–10992): for the fluctuation Gaussian `∑ₜ c ψ̄ₜ ψₜ` of a constant unit `c`,
a contragredient pair substitution `P`, `Q` (`Q Pᵀ = 1`, which fixes `c ⟨ψ̄, ψ⟩` and has
determinant one), an invertible substitution `a` of the old generators, a measure-preserving
homeomorphism `σ` of the box, an automorphism `φ` of the cube graph preserving the gas `Λ` and a
bijection `τ` of the local terms carrying their supports by `φ`: if
`F(gD ζ; τ t, σ Φ) = (pairMap P Q × a)_* F(ζ; t, Φ)` on `dom`, then `E^#` of the continuous lifts is
lattice covariant (`isLatticeCovariant_fluctuationActivity_liftContinuous`,
`map_pairMap_gaussianForm`). -/
theorem isLatticeCovariant_fluctuationActivity_liftContinuous_pairMap_const (c : ℂˣ)
    (P Q : Matrix κ κ ℂ) (hPQ : Q * P.transpose = 1) (a : (G → ℂ) →ₗ[ℂ] (G → ℂ))
    (ha : LinearMap.det a ≠ 0) (σ : (∀ l, Ω l) ≃ₜ (∀ l, Ω l))
    (hσ : MeasurePreserving σ (Measure.pi μ) (Measure.pi μ))
    (φ : SimpleGraph.cubeWallGraph (Fin 3) (ZMod n) ≃g SimpleGraph.cubeWallGraph (Fin 3) (ZMod n))
    (τ : T ≃ T) (sup : T → Finset (Fin 3 → ZMod n))
    (hs : ∀ t, sup (τ t) = φ.toEquiv.finsetCongr (sup t)) (gD : D → D) (dom : Set D)
    (F : D → T → (∀ l, Ω l) → ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)))
    (hF : ∀ ζ ∈ dom, ∀ t Φ, F (gD ζ) (τ t) (σ Φ) =
      ExteriorAlgebra.map ((pairMap P Q).prodMap a) (F ζ t Φ))
    (Λ : Finset (Finset (Fin 3 → ZMod n))) (hΛ : ∀ X, φ.toEquiv.finsetCongr X ∈ Λ ↔ X ∈ Λ) :
    IsLatticeCovariant φ.toEquiv.finsetCongr gD a dom
      (fluctuationActivity (Pi.basisFun ℂ G) w wW (fun _ ↦ c) μ sup
        (fun ζ t ↦ liftContinuous _ _ (F ζ t)) Λ) := by
  have hdet : LinearMap.det (pairMap P Q) = 1 := det_pairMap_of_mul_transpose hPQ
  have hh : ExteriorAlgebra.map (pairMap P Q) (gaussianForm (Matrix.diagonal fun t : κ ↦
      (((fun _ ↦ c) : κ → ℂˣ) t : ℂ))) =
      gaussianForm (Matrix.diagonal fun t : κ ↦ (((fun _ ↦ c) : κ → ℂˣ) t : ℂ)) := by
    have h1 : (Matrix.diagonal fun t : κ ↦ (((fun _ ↦ c) : κ → ℂˣ) t : ℂ)) =
        (c : ℂ) • (1 : Matrix κ κ ℂ) := (Matrix.smul_one_eq_diagonal _).symm
    rw [h1, map_pairMap_gaussianForm, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPQ]
  exact isLatticeCovariant_fluctuationActivity_liftContinuous w wW (fun _ ↦ c) μ
    ((pairMap P Q).equivOfDetNeZero (by rw [hdet]; exact one_ne_zero)) hh hdet
    (a.equivOfDetNeZero ha) σ hσ φ τ sup hs gD dom F hF Λ hΛ

end LatticeLiftConst

end AbelianGauge

namespace AbelianGauge.Extraction

section ChamberLatticeSubstDet

open Matrix ExteriorAlgebra
open scoped Kronecker

/-- **A signed relabelling times an invertible matrix is invertible** (home: Mathlib staging,
`Matrix/Determinant`): `det (diag(d)(σ ·, ·) Kᵀ) = sign σ · ∏ d · det K ≠ 0` for nonzero `d` and
`det K` a unit; stated at one `DecidableEq` instance, so that it applies by `convert` where the
determinant and the diagonal were elaborated at different instances. -/
theorem det_submatrix_diagonal_mul_transpose_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (σ : κ ≃ κ) {d : κ → ℂ} (hd : ∀ i, d i ≠ 0) {K : Matrix κ κ ℂ} (hK : IsUnit K.det) :
    ((diagonal d).submatrix σ id * Kᵀ).det ≠ 0 := by
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_permute, Matrix.det_diagonal]
  exact mul_ne_zero (mul_ne_zero (by simp) (Finset.prod_ne_zero_iff.2 fun i _ ↦ hd i))
    hK.ne_zero

variable {N sc : ℕ} {s : Type*} [Fintype s] [DecidableEq s] [NeZero N]
  [LinearOrder (ActivityLeg N sc s)]

/-- **RN1's substitution `a_g` of the activity legs is invertible** (home: `ChamberLattice`, after
`chamberLatticeSubst`; the `k = 0` form of `det_firstLatticeSubst_ne_zero`): for nonzero signs `ε`
and invertible spin matrices, `det (chamberLatticeSubst g ε M) ≠ 0`
(`chamberLatticeSubst_eq_pairMap`, `det_pairMap`: a signed relabelling times `1 ⊗ M ω`, whose
inverse is `1 ⊗ (M ω)⁻¹`; `det_submatrix_diagonal_mul_transpose_ne_zero`). -/
theorem det_chamberLatticeSubst_ne_zero (g : AffineSignedPerm (Fin 3))
    {ε : (Fin 3 → ZMod N) → ℂ} (hε : ∀ x, ε x ≠ 0) {M : Fin 2 → Matrix s s ℂ}
    (hM : ∀ ω, (M ω).det ≠ 0) :
    LinearMap.det (chamberLatticeSubst (sc := sc) g ε M) ≠ 0 := by
  have hK : ∀ ω, IsUnit ((((1 : Matrix (ChamberSite N ⊕ HolderPair N sc)
      (ChamberSite N ⊕ HolderPair N sc) ℂ) ⊗ₖ M ω).submatrix activityLegChart
        activityLegChart : Matrix (ActivityLeg N sc s) (ActivityLeg N sc s) ℂ)).det := fun ω ↦ by
    refine Matrix.isUnit_det_of_right_inverse (B := ((1 : Matrix (ChamberSite N ⊕
      HolderPair N sc) (ChamberSite N ⊕ HolderPair N sc) ℂ) ⊗ₖ (M ω)⁻¹).submatrix
        activityLegChart activityLegChart) ?_
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hM ω))]
    exact one_kronecker_one_submatrix_eq_one activityLegChart
  rw [chamberLatticeSubst_eq_pairMap, det_pairMap]
  refine mul_ne_zero ?_ ?_
  · convert det_submatrix_diagonal_mul_transpose_ne_zero (legAct g).symm
      (fun ξ ↦ hε (legSite ξ)) (hK 0)
  · convert det_submatrix_diagonal_mul_transpose_ne_zero (legAct g).symm
      (fun ξ ↦ hε (legSite ξ)) (hK 1)

end ChamberLatticeSubstDet

end AbelianGauge.Extraction

namespace AbelianGauge

open Finset Function Matrix LatticeGauge LatticeGauge.Abelian CubicalCell Parametrix ChamberDirac
  AffineSignedPerm EuclideanSpace Extraction OddCover

section LevelZeroLogarithm

variable {L M K K' : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s]

/-- **eq:rgnl-lattice-symmetry for the level-zero connected logarithm `E_0^#`** (QED3.tex 31a47c5
l.12258–12259, proof l.12302–12318, at `k = 0`), at the step data (FBM1's cubes of side `L^0 M` on
`(ℤ/L^0 L M K')³`, `M K = L M K'`, `L K' = K`, odd `L, M, K, K'`, FBM1's window), for a coordinate
sign change `r` (`r.right = 1`), every translation `a` of the level-one cubes, the source's
reflection eigenbasis `b`, a spin intertwiner `S S' = 1` of the hopping blocks (no condition on
`Γ`), the antiperiodic character and polymer families invariant under `blockSymm L r a`: with
`g = blockSymm (L L^0 M) r a` (the level-one symmetry `(S, a)` on the level-zero torus, NL1's
`(S, a) ↦ (S, a/L)`, l.12580), the polymers moved by `blockSymm L r a`, the seam-conjugated action
`gD ζ = (g (ζ.1 - A_χ) + A_χ, g ζ.2)` on the connection pairs and
`a_g = chamberLatticeSubst g ε_g ![S', Sᵀ]`,
`E_0^#(φ X; gD ζ) = a_g E_0^#(X; ζ)` on all pairs. The local terms are carried to each other by
`h × a_g` at the box map of the signed basis permutation
(`exists_levelZeroFiniteActivity_boxSignedPerm`), `h = pairMap (ε S' ·) (ε Sᵀ ·)` fixes the
Gaussian `48⁻¹ ⟨ψ̄, ψ⟩` with determinant one (`siteSpinMatrix_mul_transpose`), the box map
preserves the box law (`measurePreserving_boxSignedPerm`), `a_g` is invertible
(`det_chamberLatticeSubst_ne_zero`), and
`isLatticeCovariant_fluctuationActivity_liftContinuous_pairMap_const` applies. -/
theorem isLatticeCovariant_levelZeroFluctuationLogarithm
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)]
    (hN : M * K = L * (M * K')) (hT : L * K' = K) (hL : Odd L) (hM : Odd M) (hK : Odd K)
    (hK' : Odd K') (hdvd : L ∣ L ^ 0 * M) (hodd : Odd (L ^ 0 * M / L))
    (hN3 : 3 * (L ^ 0 * M) + L ≤ L ^ 0 * (L * (M * K')))
    {r : SignedPerm (Fin 3)} (hr : r.right = 1) (a : Fin 3 → ℤ) {κb : Type*} [Fintype κb]
    {b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b)
    {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ} (m q α : ℝ) {S S' : Matrix s s ℂ}
    (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (Γ : Matrix s s ℂ) (bL : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (m' : ℂ) {𝒳 𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒳 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr X ∈
      𝒳 ↔ X ∈ 𝒳)
    (h𝒴 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr X ∈
      𝒴 ↔ X ∈ 𝒴)
    (hΛ : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr X ∈
      Λ ↔ X ∈ Λ) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))] :
    IsLatticeCovariant
      (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr
      (fun ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ↦
        (connectionAct (blockSymm (L * (L ^ 0 * M)) r a) (ζ.1 - fun l ↦
          ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
            (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + fun l ↦
          ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
            (LatticeLink.equivCubicalCell l) : ℝ) : ℂ),
          connectionAct (blockSymm (L * (L ^ 0 * M)) r a) ζ.2))
      (chamberLatticeSubst (blockSymm (L * (L ^ 0 * M)) r a)
        (latticeSymmetrySign (L ^ 0 * (L * (M * K'))) (blockSymm (L * (L ^ 0 * M)) r a))
        ![S', Sᵀ]) Set.univ
      (levelZeroFluctuationLogarithm γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α m' 𝒳 b p₀ wl 𝒴 Λ) := by
  obtain ⟨t, ht⟩ := exists_levelZeroFiniteActivity_boxSignedPerm hN hT hL hM hK hK' hdvd hodd
    hN3 hr a hb m q α hS hB Γ bL hχ m' h𝒳
  let π := sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • a + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
    r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t
  have hσb := ProbabilityTheory.measurePreserving_boxSignedPerm (Fact.out : 0 < p₀) π.right
    (fun Υ' ↦ π.left (π.right Υ'))
  have hεne : ∀ x, latticeSymmetrySign (L ^ 0 * (L * (M * K')))
      (blockSymm (L * (L ^ 0 * M)) r a) x ≠ 0 := fun x h ↦ by
    have h1 := latticeSymmetrySign_mul_self (L ^ 0 * (L * (M * K')))
      (blockSymm (L * (L ^ 0 * M)) r a) x
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  have hS'd : S'.det ≠ 0 := fun h ↦ by
    have h1 := congrArg Matrix.det hS
    rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hSd : (Sᵀ).det ≠ 0 := fun h ↦ by
    have h1 := congrArg Matrix.det hS
    rw [Matrix.det_mul, ← Matrix.det_transpose S, h, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hdetA := det_chamberLatticeSubst_ne_zero (sc := L ^ 0 * M)
    (blockSymm (L * (L ^ 0 * M)) r a) hεne (M := ![S', Sᵀ]) fun ω ↦ by
      fin_cases ω
      · exact hS'd
      · exact hSd
  have hPQ := siteSpinMatrix_mul_transpose (chamberSiteAct (blockSymm (L * (L ^ 0 * M)) r a))
    (ε₀ := fun x ↦ latticeSymmetrySign (L ^ 0 * (L * (M * K')))
      (blockSymm (L * (L ^ 0 * M)) r a) x.1)
    (ε₁ := fun x ↦ latticeSymmetrySign (L ^ 0 * (L * (M * K')))
      (blockSymm (L * (L ^ 0 * M)) r a) x.1)
    (fun v ↦ latticeSymmetrySign_mul_self _ _ v.1) (M₀ := S') (M₁ := Sᵀ)
    (by rw [Matrix.transpose_transpose, hS])
  let φg : SimpleGraph.cubeWallGraph (Fin 3) (ZMod K) ≃g
      SimpleGraph.cubeWallGraph (Fin 3) (ZMod K) :=
    ⟨MulAction.toPerm (blockSymm L r a), fun {x y} ↦ cubeWallGraph_adj_smul (blockSymm L r a) x y⟩
  let τ : 𝒴 ≃ 𝒴 := Equiv.subtypeEquiv
    (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr
    fun X ↦ (h𝒴 X).symm
  refine isLatticeCovariant_fluctuationActivity_liftContinuous_pairMap_const wl (Real.sqrt 48)
    (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      ProbabilityTheory.boxGaussian p₀) (Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
    (siteSpinMatrix (chamberSiteAct (blockSymm (L * (L ^ 0 * M)) r a))
      (fun x ↦ latticeSymmetrySign (L ^ 0 * (L * (M * K'))) (blockSymm (L * (L ^ 0 * M)) r a) x.1)
      S')
    (siteSpinMatrix (chamberSiteAct (blockSymm (L * (L ^ 0 * M)) r a))
      (fun x ↦ latticeSymmetrySign (L ^ 0 * (L * (M * K'))) (blockSymm (L * (L ^ 0 * M)) r a) x.1)
      Sᵀ) (by convert hPQ) _ hdetA _ hσb φg τ Subtype.val (fun _ ↦ rfl) _ Set.univ
    (fun ζ Y z ↦ levelZeroFiniteActivity (sc := L ^ 0 * M) γ w ρ (ZMod.torusCast _)
      (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
      (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L m'
      (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y)
    (fun ζ _ Y z ↦ ?_) Λ hΛ
  refine ht p₀ z (ζ.1 - (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + ζ.2) ζ _ (by abel) ?_ Y
  simp only [map_add, map_sub]
  abel

/-- **`E_0^#` at the seam-shifted pair under the lattice symmetries** (the input `hE` of the
reblocking to `E_0^*`, QED3.tex 31a47c5 l.12580 with eq:rgnl-lattice-symmetry l.12258–12259 at
`k = 0`): under the data of `isLatticeCovariant_levelZeroFluctuationLogarithm`, the family
`(X, ζ) ↦ E_0^#(X; ζ.1 + A_χ, ζ.2)` read by `E_0^*` (`levelZeroScaledCorrection`) is covariant
under `connectionPairAct g`, `g = blockSymm (L L^0 M) r a`, on all pairs:
`g (𝒜 + A_χ - A_χ) + A_χ = g 𝒜 + A_χ`. -/
theorem isLatticeCovariant_levelZeroFluctuationLogarithm_add_seam
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)]
    (hN : M * K = L * (M * K')) (hT : L * K' = K) (hL : Odd L) (hM : Odd M) (hK : Odd K)
    (hK' : Odd K') (hdvd : L ∣ L ^ 0 * M) (hodd : Odd (L ^ 0 * M / L))
    (hN3 : 3 * (L ^ 0 * M) + L ≤ L ^ 0 * (L * (M * K')))
    {r : SignedPerm (Fin 3)} (hr : r.right = 1) (a : Fin 3 → ℤ) {κb : Type*} [Fintype κb]
    {b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b)
    {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ} (m q α : ℝ) {S S' : Matrix s s ℂ}
    (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (Γ : Matrix s s ℂ) (bL : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (m' : ℂ) {𝒳 𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒳 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr X ∈
      𝒳 ↔ X ∈ 𝒳)
    (h𝒴 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr X ∈
      𝒴 ↔ X ∈ 𝒴)
    (hΛ : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr X ∈
      Λ ↔ X ∈ Λ) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))] :
    IsLatticeCovariant
      (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr
      (connectionPairAct (blockSymm (L * (L ^ 0 * M)) r a))
      (chamberLatticeSubst (blockSymm (L * (L ^ 0 * M)) r a)
        (latticeSymmetrySign (L ^ 0 * (L * (M * K'))) (blockSymm (L * (L ^ 0 * M)) r a))
        ![S', Sᵀ]) Set.univ
      (fun X ζ ↦ levelZeroFluctuationLogarithm γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α m' 𝒳 b p₀ wl 𝒴 Λ X
        (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)) := fun X ζ _ ↦ by
  have key := isLatticeCovariant_levelZeroFluctuationLogarithm hN hT hL hM hK hK' hdvd hodd hN3
    hr a hb m q α hS hB Γ bL hχ m' h𝒳 h𝒴 hΛ p₀ wl X
    (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2) (Set.mem_univ _)
  beta_reduce at key
  rw [add_sub_cancel_right] at key
  exact key

end LevelZeroLogarithm

end AbelianGauge
