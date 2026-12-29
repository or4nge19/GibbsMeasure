/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LinkLinearCombination
public import GibbsMeasure.Model.LatticeGauge.BackgroundHessianOperator
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.SpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormGreen
public import GibbsMeasure.Model.LatticeGauge.LandauGauge
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.AdjointColour

/-!
# The Hessian matrix at a background and its part beyond the curl

T. Bałaban, CMP 99 (1985), 389. The source's operators are on the `1`-forms of a domain `Ω₀` with
Dirichlet conditions on its complement (p. 417); here every object is on all links of the torus
`(ℤ/n)^ι`, the torus being the first domain, at unit spacing, and the averaging `Q'` of the gauge
functions is a binder.

* `torusHessianMatrix b τ W`: the matrix of the Hessian operator `backgroundHessianOp` of the
  plaquette action over all plaquettes at the background `W`, in the coordinates
  `linkLinearCombination` of a basis `b` of `selfAdjoint A` on all links, indexed by the links
  `(x, μ)` and the colours, entries in `ℂ`: the operator `Δ(U)` of (3.7), (3.10), (3.12),
  pp. 391–392. Its entries are second derivatives of the action (`torusHessianMatrix_apply`); it
  is Hermitian (`isHermitian_torusHessianMatrix`).
* the terms, for a positive tracial functional `τ` and `b` orthonormal for its real part, at the
  colour field `U = Ad W` (`selfAdjoint.adjointColour`), with `H` the Hessian matrix at the real
  part of `τ`, `C` the covariant curl (`covariantCurlMatrix`) and the gauge complement
  `𝖲 = 1 - D 𝖵` of (3.119), p. 419 (`A ↦ A - D G' R D* A`), `D` the covariant differences on the
  fields of the torus and `𝖵 = G' R D*` the gauge function `multiscaleLandauGauge` of the
  operator `multiscaleOneFormOperator` (its `G'`, `R` and `D`, the same `Q'`):
  `Δ_π = 𝖲ᴴ H 𝖲` (`gaugeComplementHessian`, (3.119)); `Δ' = H - ½ Cᴴ C` (`hessianCurlDefect`,
  (3.10), p. 392); `Δ'_π = H - Δ_π` (`hessianGaugeDefect`); `E = Δ_π - ½ Cᴴ C`
  (`hessianCurlCorrection`), with `E = Δ' - Δ'_π` (`hessianCurlCorrection_eq_sub`).

The trace is one: the real part of `τ` is that of the action, of the orthonormality of `b` and of
the colour field. In the source `Δ'_π` is the current form (3.120), p. 419; that it agrees with
`H - Δ_π` is (3.117) and is not stated here. In the source `Δ_a = Δ + D R D* + Q* a Q` holds the
full `Δ` ((3.111), p. 417; p. 421); `Δ'` is announced as a small perturbation of `D*D` (p. 392).
In the source `G⁻¹ = Δ_π + D R D* + Q* a Q` ((3.122), p. 420). The objects are the source's only
at the source's averages (3.15), (3.19) and with the torus as first domain.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder InnerProductSpace

namespace LatticeGauge

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n]

/-- Matrix of the second variation on the directions `δ_l b_i` for plaquettes in `P`.
The family may span a proper subspace and need not be independent. -/
noncomputable def torusHessianMatrixOfFamily (b : κ → selfAdjoint A) (τ : A →L[ℝ] ℝ)
    (P : Finset (LatticePlaquette (ι → ZMod n) ι)) (W : LatticeLink (ι → ZMod n) ι → unitary A) :
    Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ :=
  (((Matrix.toEuclideanCLM (n := ↥(univ : Finset (LatticeLink (ι → ZMod n) ι)) × κ)
      (𝕜 := ℝ)).symm
    (backgroundHessianOp (Pi.single · 1) W τ P (linkLinearCombination b univ))).submatrix
    (fun p : ((ι → ZMod n) × ι) × κ ↦ (⟨⟨p.1.1, p.1.2⟩, mem_univ _⟩, p.2))
    (fun p : ((ι → ZMod n) × ι) × κ ↦ (⟨⟨p.1.1, p.1.2⟩, mem_univ _⟩, p.2))).map
    (algebraMap ℝ ℂ)

/-- **The Hessian matrix of the plaquette action at the background `W` on the torus** (T. Bałaban,
CMP 99 (1985), 389, (3.7), (3.10), (3.12), pp. 391–392: the operator `Δ(U)` at unit spacing; the
source's operator is on a domain with Dirichlet conditions, p. 417, here all links of the torus).
No new datum: the matrix of `backgroundHessianOp` over all plaquettes in the coordinates `δ_l b_c`
of all links. Its entries are the second derivatives at `0` of `Y ↦ ∑_p τ (1 - U_p (exp (i Y) W))`
in those directions (`torusHessianMatrix_apply`). At `n = towerSize L N K` it is
`towerHessianMatrix b τ univ W m 0`, reindexed and cast
(`torusHessianMatrix_eq_map_submatrix_towerHessianMatrix`). Real symmetric for every real
functional and every basis; it is the matrix of `Δ(U)` for the trace pairing only when `b` is
orthonormal for the same `τ`. -/
noncomputable def torusHessianMatrix (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (W : LatticeLink (ι → ZMod n) ι → unitary A) :
    Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ :=
  torusHessianMatrixOfFamily b τ univ W

/-- Testing the Hessian on two single links gives the mixed second variation. -/
theorem torusHessianMatrixOfFamily_apply (b : κ → selfAdjoint A) (τ : A →L[ℝ] ℝ)
    (P : Finset (LatticePlaquette (ι → ZMod n) ι))
    (W : LatticeLink (ι → ZMod n) ι → unitary A) (p q : ((ι → ZMod n) × ι) × κ) :
    torusHessianMatrixOfFamily b τ P W p q =
      ((fderiv ℝ (fderiv ℝ fun Z : LatticeLink (ι → ZMod n) ι → selfAdjoint A ↦
        plaquetteAction (Pi.single · 1) τ P (twistField W Z)) 0
          (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2)) : ℝ) : ℂ) := by
  have hF : AnalyticAt ℝ (fun Z : LatticeLink (ι → ZMod n) ι → selfAdjoint A ↦
      plaquetteAction (Pi.single · 1) τ P (twistField W Z)) 0 :=
    analyticAt_plaquetteAction_twistField (Pi.single · 1) τ P W 0
  have hd : DifferentiableAt ℝ (fderiv ℝ fun u ↦ plaquetteAction (Pi.single · 1) τ P
      (twistField W (linkLinearCombination b
        (univ : Finset (LatticeLink (ι → ZMod n) ι)) u))) 0 :=
    ((contDiffAt_plaquetteAction_twistField_comp (Pi.single · 1) W τ P
      (linkLinearCombination b (univ : Finset (LatticeLink (ι → ZMod n) ι))) 0
        (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomp (u v : EuclideanSpace ℝ (↥(univ : Finset (LatticeLink (ι → ZMod n) ι)) × κ)) :
      fderiv ℝ (fderiv ℝ fun u ↦ plaquetteAction (Pi.single · 1) τ P
        (twistField W (linkLinearCombination b
          (univ : Finset (LatticeLink (ι → ZMod n) ι)) u))) 0 u v =
      fderiv ℝ (fderiv ℝ fun Z : LatticeLink (ι → ZMod n) ι → selfAdjoint A ↦
        plaquetteAction (Pi.single · 1) τ P (twistField W Z)) 0
          (linkLinearCombination b (univ : Finset (LatticeLink (ι → ZMod n) ι)) u)
          (linkLinearCombination b (univ : Finset (LatticeLink (ι → ZMod n) ι)) v) := by
    have h := fderiv_fderiv_comp_continuousLinearMap_apply (𝕜 := ℝ)
      (f := fun Z : LatticeLink (ι → ZMod n) ι → selfAdjoint A ↦
        plaquetteAction (Pi.single · 1) τ P (twistField W Z))
      (linkLinearCombination b (univ : Finset (LatticeLink (ι → ZMod n) ι))) (x := 0)
      (Filter.Eventually.of_forall fun Z ↦
        (analyticAt_plaquetteAction_twistField (Pi.single · 1) τ P W Z).differentiableAt)
      (by rw [map_zero]; exact hF.fderiv.differentiableAt) u v
    rw [map_zero] at h
    exact h
  have key (T : EuclideanSpace ℝ (↥(univ : Finset (LatticeLink (ι → ZMod n) ι)) × κ) →L[ℝ]
      EuclideanSpace ℝ (↥(univ : Finset (LatticeLink (ι → ZMod n) ι)) × κ))
      (a c : ↥(univ : Finset (LatticeLink (ι → ZMod n) ι)) × κ) :
      ((Matrix.toEuclideanCLM (n := ↥(univ : Finset (LatticeLink (ι → ZMod n) ι)) × κ)
        (𝕜 := ℝ)).symm T) a c =
        ⟪T (WithLp.toLp 2 (Pi.single c 1)), WithLp.toLp 2 (Pi.single a 1)⟫_ℝ := by
    conv_rhs => rw [← StarAlgEquiv.apply_symm_apply
      (Matrix.toEuclideanCLM (n := ↥(univ : Finset (LatticeLink (ι → ZMod n) ι)) × κ) (𝕜 := ℝ)) T]
    rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, star_trivial,
      single_one_dotProduct, mulVec_single_one]
    rfl
  have hentry (la : LatticeLink (ι → ZMod n) ι) (ha : la ∈ (univ : Finset _)) (ca : κ)
      (lc : LatticeLink (ι → ZMod n) ι) (hc : lc ∈ (univ : Finset _)) (cc : κ) :
      ((Matrix.toEuclideanCLM (n := ↥(univ : Finset (LatticeLink (ι → ZMod n) ι)) × κ)
        (𝕜 := ℝ)).symm (backgroundHessianOp (Pi.single · 1) W τ P
          (linkLinearCombination b univ))) (⟨la, ha⟩, ca) (⟨lc, hc⟩, cc) =
        fderiv ℝ (fderiv ℝ fun Z : LatticeLink (ι → ZMod n) ι → selfAdjoint A ↦
          plaquetteAction (Pi.single · 1) τ P (twistField W Z)) 0
            (Pi.single lc (b cc)) (Pi.single la (b ca)) := by
    rw [key, ← linkLinearCombination_toLp_single b univ lc hc cc,
      ← linkLinearCombination_toLp_single b univ la ha ca, ← hcomp]
    exact inner_fderiv_gradient_apply hd _ _
  have hsymm := hF.contDiffAt.isSymmSndFDerivAt_of_omega
  rw [torusHessianMatrixOfFamily, Matrix.map_apply, Matrix.submatrix_apply]
  exact congrArg (algebraMap ℝ ℂ) ((hentry ⟨p.1.1, p.1.2⟩ (mem_univ _) p.2 ⟨q.1.1, q.1.2⟩
    (mem_univ _) q.2).trans (hsymm _ _))

/-- **The entries of the Hessian matrix are second derivatives of the action** (the source's
operator is on a domain with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417; here
all links of the torus): the entry at `(p, q)` is the second derivative at `0` of
`Y ↦ ∑_p τ (1 - U_p (exp (i Y) W))` in the directions `δ_{l_p} b_{c_p}` and `δ_{l_q} b_{c_q}`,
for every real functional `τ` and every basis `b`. -/
theorem torusHessianMatrix_apply (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (W : LatticeLink (ι → ZMod n) ι → unitary A) (p q : ((ι → ZMod n) × ι) × κ) :
    torusHessianMatrix b τ W p q =
      ((fderiv ℝ (fderiv ℝ fun Z : LatticeLink (ι → ZMod n) ι → selfAdjoint A ↦
        plaquetteAction (Pi.single · 1) τ univ (twistField W Z)) 0
          (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2)) : ℝ) : ℂ) :=
  torusHessianMatrixOfFamily_apply b τ univ W p q

/-- Symmetry of the real second variation survives restriction to any family. -/
theorem isHermitian_torusHessianMatrixOfFamily (b : κ → selfAdjoint A) (τ : A →L[ℝ] ℝ)
    (P : Finset (LatticePlaquette (ι → ZMod n) ι))
    (W : LatticeLink (ι → ZMod n) ι → unitary A) :
    (torusHessianMatrixOfFamily b τ P W).IsHermitian := by
  unfold torusHessianMatrixOfFamily
  refine IsHermitian.map (IsHermitian.submatrix ?_ _) _ fun x ↦ by simp
  rw [← isSymmetric_toEuclideanLin_iff, ← coe_toEuclideanCLM_eq_toEuclideanLin,
    StarAlgEquiv.apply_symm_apply]
  exact isSymmetric_backgroundHessianOp (Pi.single · 1) W τ P
    (linkLinearCombination b univ)

/-- **The Hessian matrix is Hermitian** (the source's operator is on a domain with Dirichlet
conditions, T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the torus): it is the matrix
of the symmetric operator `backgroundHessianOp` (`isSymmetric_backgroundHessianOp`) in an
orthonormal basis, with real entries. -/
theorem isHermitian_torusHessianMatrix (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (W : LatticeLink (ι → ZMod n) ι → unitary A) : (torusHessianMatrix b τ W).IsHermitian :=
  isHermitian_torusHessianMatrixOfFamily b τ univ W

namespace Multiscale

variable [PartialOrder A] [StarOrderedRing A] (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

variable (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)
  (W : LatticeLink (ι → ZMod n) ι → unitary A)
  (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W =>
  fun l ↦ selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)

/-- **`Δ_π`, the Hessian on the gauge complement** (T. Bałaban, CMP 99 (1985), 389, (3.119),
p. 419: `⟨A, Δ_π A⟩ = ⟨A - D G' R D* A, Δ (A - D G' R D* A)⟩`; the source's operator is on a
domain with Dirichlet conditions, p. 417, here all links of the torus): `𝖲ᴴ H 𝖲` at the colour
field `Ad W`, `𝖲 = 1 - D 𝖵`, `𝖵 = multiscaleLandauGauge univ L k Ω (Ad W) Q' a` and `H` the
Hessian matrix at the real part of `τ`. At `S = univ` only. Where `G'` or `Q' G'² Q'*` is not
invertible it is the formula with Mathlib's matrix inverse; the two properties of the source
(p. 419) are `…_eq_of_landau` and `…_torusDiff_eq_zero`, the second under invertibility. -/
noncomputable abbrev gaugeComplementHessian :
    Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ :=
  (1 - (torusDiffMatrix (𝒰 W)).submatrix id Subtype.val *
      multiscaleLandauGauge univ L k Ω (𝒰 W) Q' a)ᴴ * torusHessianMatrix b τᵣ W *
    (1 - (torusDiffMatrix (𝒰 W)).submatrix id Subtype.val *
      multiscaleLandauGauge univ L k Ω (𝒰 W) Q' a)

/-- **`Δ'`, the Hessian beyond the curl** (T. Bałaban, CMP 99 (1985), 389, (3.10), p. 392:
`Δ = D*D + Δ'`; the source's operator is on a domain with Dirichlet conditions, p. 417, here all
links of the torus): `H - ½ Cᴴ C`, `C` the covariant curl at the colour field `Ad W`. Its form on
the coordinates of fields is exact (`star_dotProduct_hessianCurlDefect_mulVec`) and vanishes at
flat holonomies; as a matrix that is not stated here, and no non-zero value is stated. -/
noncomputable abbrev hessianCurlDefect :
    Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ :=
  torusHessianMatrix b τᵣ W - ((1 / 2 : ℝ) : ℂ) •
    ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ * covariantCurlMatrix (Pi.single · 1) (𝒰 W))

/-- **`Δ'_π`, the Hessian off the gauge complement** (T. Bałaban, CMP 99 (1985), 389, (3.120),
p. 419: `⟨A, Δ_π A⟩ = ⟨A, Δ A⟩ - ⟨A, Δ'_π A⟩`; the source's operator is on a domain with
Dirichlet conditions, p. 417, here all links of the torus): `H - Δ_π`. No statement here shows it
zero or non-zero at any background. In the source it is the current form (3.120), hence zero
where the current vanishes; that is (3.117) and is not stated here. -/
noncomputable abbrev hessianGaugeDefect :
    Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ :=
  torusHessianMatrix b τᵣ W - gaugeComplementHessian L k Ω b τ htr hb W Q' a

/-- **The part of the gauge-invariant Hessian beyond the curl** `E = 𝖲ᴴ H 𝖲 - ½ Cᴴ C` (the
source's operator is on a domain with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389,
p. 417; here all links and colours of the torus, at unit spacing, at the colour field `Ad W`). In
the source it is `Δ' - Δ'_π` (`Δ = D*D + Δ'`, (3.10), p. 392; (3.119)–(3.120), p. 419;
`hessianCurlCorrection_eq_sub`). In the source `Δ_a = Δ + D R D* + Q* a Q` holds the full `Δ`
((3.111), p. 417; p. 421); `Δ'` is announced as a small perturbation of `D*D` (p. 392). It is the
source's object only at the source's averages (3.15), (3.19) and with the torus as first domain;
the trace is the real part of `τ`, that of the action and of the orthonormality of `b`. Not
stated here: `E = 0` at a flat background as a matrix; a value that is not zero; a block bound. -/
noncomputable abbrev hessianCurlCorrection :
    Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ :=
  gaugeComplementHessian L k Ω b τ htr hb W Q' a - ((1 / 2 : ℝ) : ℂ) •
    ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ * covariantCurlMatrix (Pi.single · 1) (𝒰 W))

/-- **`E = Δ' - Δ'_π`**: the splitting of the part beyond the curl into the Hessian defect of the
curl and the part off the gauge complement (T. Bałaban, CMP 99 (1985), 389, (3.10), p. 392,
(3.120), p. 419; the source's operator is on a domain with Dirichlet conditions, p. 417, here all
links of the torus). -/
theorem hessianCurlCorrection_eq_sub :
    hessianCurlCorrection L k Ω b τ htr hb W Q' a =
      hessianCurlDefect b τ htr hb W - hessianGaugeDefect L k Ω b τ htr hb W Q' a :=
  (sub_sub_sub_cancel_left _ _ _).symm

end Multiscale

end LatticeGauge
