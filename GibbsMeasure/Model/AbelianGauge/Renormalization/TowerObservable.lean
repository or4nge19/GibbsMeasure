/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FineWeight
public import GibbsMeasure.Model.ChamberDirac.DeterminantBound
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerDensity
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerShift
public import GibbsMeasure.Mathlib.Data.ZMod.TorusLift

/-!
# The small-field observables of the photon tower with the fine weight

[TP1, thm:term-density] (eq:term-Borel-observable) for the fine weight `w_N` of
[TP1, eq:term-fine-weight] (`fineWeight`) on the photon tower of `Abelian/LineTower` in three
dimensions `ι = Fin (n + 1)`:

  `ν^{θ,a}(1_𝔊 Φ(A_*, ζ)) = ∫ dm_*(A) χ_*(A) ∫ ∏_{j<k} (1_{Box_j}(ζ_j) dμ_I(ζ_j)) Φ(A, ζ)
    w_N(A_0^↓(A + c_θ, ζ) + a)`

(`setIntegral_towerGood_fineWeight_eq`, Lemma qcm:terminal-coordinate-observable of
QED3_supplement.tex; at `Φ = Φ(A)` the inner integral is `Φ(A) Y(A + c_θ)`,
`Y(A) = ∫ ∏_{j<k} (1_{Box_j}(ζ_j) dμ_I(ζ_j)) w_N(A_0^↓(A, ζ) + a)`), with `ν^{θ,a}` the measure
`w_N(A(F) + H_θ + a) dγ_N(F)` of the transverse fine potential `A(F)` (`towerTransversePotential`,
the potential of `F` orthogonal to the closed fields, `LatticeGauge.Abelian.transversePart`), the
harmonic twist `H_θ = L^{-k} c_θ` in lattice units and `Y` the right side of
[TP1, eq:term-iterated-density] (`towerFineDensity`). The proof is [TP1]'s:

* the tower field `A_0^↓(A_*, ζ)` has mean zero, `A_*` being transverse
  (`dirMean_towerTerminalRoot_mulVec`, `dirMean_towerField`); its difference from `A(F)` is closed
  with mean zero, hence a gradient ([TP1, eq:term-unit-Hodge]);
* the closed terminal shift `A_0^↓(A_* + c_θ, ζ) = A_0^↓(A_*, ζ) + H_θ + ∇λ`
  (`exists_towerField_add_dirConst_eq`) and the gauge invariance of `w_N`
  (`fineWeight_add_gradient`) give the harmonic shift identity
  `w_N(A(F) + H_θ + a) = w_N(A_0^↓(A_* + c_θ, ζ) + a)` (`fineWeight_transversePart_towerField`);
* the basis coordinates of the curvature of `A_0^↓(S_* ξ, E z)` are `z`
  (`towerBasisCoord_towerCoordOf_curl_towerFieldOfBasis`), so that `Φ(A_*, ζ)` is a function of
  the curvature;
* the change of variables and Fubini of `setIntegral_towerGood_eq`; the fine weight is continuous
  and bounded on the real fields plus `a` (`continuous_fineWeight`, `exists_norm_fineWeight_le`, the
  determinant bound by the entries, [TP1, eq:term-finite-density-bound] in the form
  `|det| ≤ (#)! Cᴺ`).

The identification of `Y` with the terminal function `Y_*^x(A; 𝒞_*)` of [TP1, eq:term-Y-density]
is [TP1, eq:term-iterated-density], the iterate of the integrated block step [NL1, (9)]; it is not
part of this file.

## References

* [TP1] *Terminal measure and pressure* (`TPM1.tex` of the paper host), §3.1–3.2, Theorem B
  `thm:term-density`.
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory LatticeGauge LatticeGauge.Abelian
  AffineSignedPerm CubicalCell

namespace AbelianGauge

/-! ### Bounds and continuity of the fine weight -/

section Bounds

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ)

omit [AddCommGroup X] [DecidableEq X] [Fintype X] in
/-- The link phases are continuous in the connection. -/
theorem continuous_linkPhaseC_apply (q : ℝ) (b : CubicalCell X (Fin (n + 1)) 1) :
    Continuous fun B : LatticeLink X (Fin (n + 1)) → ℂ ↦ linkPhaseC q B b :=
  Complex.continuous_exp.comp (continuous_const.mul (continuous_apply _))

/-- **The fine weight is continuous** in the connection. -/
theorem continuous_fineWeight (εv q M m : ℝ) : Continuous (fineWeight p γ w ρ εv q M m) := by
  have hbond : ∀ x i, Continuous fun B : LatticeLink X (Fin (n + 1)) → ℂ ↦
      bondPhaseC p (linkPhaseC q B) x i := by
    intro x i
    unfold bondPhaseC
    split_ifs
    · exact continuous_linkPhaseC_apply q _
    · exact (continuous_linkPhaseC_apply q _).inv₀ fun B ↦ Complex.exp_ne_zero _
    · exact continuous_const
  have hD : Continuous fun B : LatticeLink X (Fin (n + 1)) → ℂ ↦
      chamberDiracC p γ w ρ (M + m) (linkPhaseC q B) := by
    refine continuous_matrix fun a b ↦ ?_
    simp only [chamberDiracC_apply]
    refine continuous_const.sub (continuous_finsetSum _ fun i _ ↦ ?_)
    split_ifs
    · exact (hbond _ _).mul continuous_const
    · exact continuous_const
  exact (continuous_const.mul hD.matrix_det).div_const _

omit [AddCommGroup X] [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s] in
/-- **The link phases of a real field plus `a` are bounded**, with their inverses, by
`exp (|q| ∑ ‖a‖)`. -/
theorem norm_linkPhaseC_le (q : ℝ) [Fintype X] (B₀ : LatticeLink X (Fin (n + 1)) → ℝ)
    (a : LatticeLink X (Fin (n + 1)) → ℂ) (b : CubicalCell X (Fin (n + 1)) 1) :
    ‖linkPhaseC q ((fun l ↦ (B₀ l : ℂ)) + a) b‖ ≤ Real.exp (|q| * ∑ l, ‖a l‖) ∧
      ‖(linkPhaseC q ((fun l ↦ (B₀ l : ℂ)) + a) b)⁻¹‖ ≤ Real.exp (|q| * ∑ l, ‖a l‖) := by
  set l := LatticeLink.equivCubicalCell.symm b
  have hre : (Complex.I * q * ((B₀ l : ℂ) + a l)).re = -(q * (a l).im) := by
    simp [Complex.mul_re, Complex.mul_im]
  have hal : |q * (a l).im| ≤ |q| * ∑ l, ‖a l‖ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
      (single_le_sum (f := fun l ↦ ‖a l‖) (fun _ _ ↦ norm_nonneg _) (mem_univ l)))
      (abs_nonneg _)
  have h1 := neg_abs_le (q * (a l).im)
  have h2 := le_abs_self (q * (a l).im)
  simp only [linkPhaseC, Pi.add_apply]
  refine ⟨?_, ?_⟩
  · rw [Complex.norm_exp, hre]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [← Complex.exp_neg, Complex.norm_exp, Complex.neg_re, hre, neg_neg]
    exact Real.exp_le_exp.2 (by linarith)

/-- **The fine weight is bounded on the real fields plus a fixed `a`**
([TP1, eq:term-finite-density-bound]). -/
theorem exists_norm_fineWeight_le (εv q M m : ℝ) (a : LatticeLink X (Fin (n + 1)) → ℂ) :
    ∃ C, ∀ B₀ : LatticeLink X (Fin (n + 1)) → ℝ,
      ‖fineWeight p γ w ρ εv q M m ((fun l ↦ (B₀ l : ℂ)) + a)‖ ≤ C := by
  set R := Real.exp (|q| * ∑ l, ‖a l‖)
  have hR : 1 ≤ R := Real.one_le_exp (by positivity)
  set Cd := |M + m| + R * hoppingMass γ w ρ
  set c := Fintype.card ((X × SignedPerm (Fin (n + 1))) × s)
  refine ⟨Real.exp (-(εv * Fintype.card X)) * (c.factorial * Cd ^ c) /
    ‖det (chamberDiracC p γ w ρ M 1)‖, fun B₀ ↦ ?_⟩
  rw [fineWeight, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    (norm_nonneg _)
  exact norm_det_le_of_norm_apply_le fun i j ↦
    norm_chamberDiracC_apply_le p γ w ρ (M + m) hR (norm_linkPhaseC_le q B₀ a) i j

end Bounds

/-! ### The transverse potential of a curvature -/

section Transverse

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

variable (ι L) in
/-- **The transverse fine potential** `A(F)` of a curvature `F` ([TP1, §3.2]): the potential of
`F` orthogonal to the closed fields, here the transverse part of the slice potential
`A_0^↓(T* F)`; for an exact `F` it is the transverse part of every potential of `F`
(`towerTransversePotential_eq`), and it is linear and continuous in `F`. -/
def towerTransversePotential (k N : ℕ) [NeZero N]
    (F : EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (towerSize L N k)) ι)) :
    LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ :=
  transversePart (towerOfCoord ι L k N (towerCoordOf ι L k N F).ofLp)

/-- **The transverse potential of an exact curvature is the transverse part of any of its
potentials.** -/
theorem towerTransversePotential_eq (hL : Odd L) (k N : ℕ) [NeZero N]
    (A₀ : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) :
    towerTransversePotential ι L k N (WithLp.toLp 2 (Abelian.curl (Pi.single · 1) A₀)) =
      transversePart A₀ := by
  have hF : WithLp.toLp 2 (Abelian.curl (Pi.single · 1) A₀) ∈
      exactCurvatureSpace ι (towerSize L N k) :=
    ⟨Abelian.curl (Pi.single · 1) A₀, ⟨A₀, rfl⟩, rfl⟩
  have h := towerCurvature_towerCoordOf k N hL hF
  have h2 : Abelian.curl (Pi.single · 1) (towerOfCoord ι L k N
      (towerCoordOf ι L k N (WithLp.toLp 2 (Abelian.curl (Pi.single · 1) A₀))).ofLp) =
      Abelian.curl (Pi.single · 1) A₀ :=
    congrArg WithLp.ofLp h
  exact transversePart_eq_of_curl_eq h2

theorem continuous_towerOfCoord (k N : ℕ) [NeZero N] :
    Continuous (towerOfCoord ι L k N) :=
  LinearMap.continuous_of_finiteDimensional (towerOfCoordₗ (ι := ι) (L := L) k N)

theorem continuous_towerTransversePotential (k N : ℕ) [NeZero N] :
    Continuous (towerTransversePotential ι L k N) :=
  continuous_transversePart.comp ((continuous_towerOfCoord k N).comp
    ((PiLp.continuous_ofLp 2 _).comp (continuous_towerCoordOf k N)))

/-- **The fluctuation coordinates of the tower curvature are the box variables**
([TP1, §3.1], the coordinates `(A_*, ζ)` of [QEDConstruction, Proposition 22.1]): for a terminal
field `S_* ξ` in the range of the terminal root and basis coordinates `z`, the basis coordinates
`Eᵀ (T* F)` of `F = curl A_0^↓(S_* ξ, E z)` are `z`. -/
theorem towerBasisCoord_towerCoordOf_curl_towerFieldOfBasis (hL : Odd L) {κ : Type*}
    [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (k N : ℕ) [NeZero N]
    (ξ : LatticeLink (ι → ZMod N) ι → ℝ) (z : TowerBasisIndex ι L κ N k → ℝ) :
    towerBasisCoord ι L b k N (fun x ↦ towerCoordOf ι L k N
      (WithLp.toLp 2 (Abelian.curl (Pi.single · 1) (towerFieldOfBasis ι L b k N
        (towerTerminalRoot ι L N k *ᵥ ξ) z))) (.inr x)) = z := by
  have h := towerCurvature_toLp_towerCoordOfPair (ι := ι) (L := L) k N ξ
    (towerFluctOfBasis ι L b k N z)
  rw [towerFieldOfBasis, ← h, towerCoordOf_towerCurvature k N hL]
  have hfl : (fun x ↦ towerCoordProjectionCLM ι L k N
      (WithLp.toLp 2 (towerCoordOfPair k N ξ (towerFluctOfBasis ι L b k N z))) (.inr x)) =
      fun l : TowerFluctCoord ι L N k ↦ (sliceProjection ι L (towerSize L N l.1) *ᵥ
        fun l' : LatticeLink (ι → ZMod (L * towerSize L N l.1)) ι ↦
          towerFluctOfBasis ι L b k N z ⟨l.1, l'⟩) l.2 := by
    funext ⟨i, l⟩
    rfl
  rw [hfl, towerBasisCoord_sliceProjection b hL, towerBasisCoord_towerFluctOfBasis]

end Transverse

/-! ### The harmonic shift identity and the small-field observables -/

section Observable

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The harmonic shift identity** ([TP1], proof of thm:term-density): for a terminal field `A`
of mean zero, `w_N(A(F) + H_θ + a) = w_N(A_0^↓(A + c_θ, ζ) + a)`, `F = curl A_0^↓(A, ζ)` and
`H_θ = L^{-k} c_θ`. -/
theorem fineWeight_transversePart_towerField (hL : Odd L) (k N : ℕ) [NeZero N]
    (A : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ) (hA : dirMean A = 0)
    (ζ : TowerFluct (Fin (n + 1)) L N k) (c : Fin (n + 1) → ℝ) (εv q M m : ℝ)
    (a : LatticeLink (Fin (n + 1) → ZMod (towerSize L N k)) (Fin (n + 1)) → ℂ) :
    fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
        ((fun l ↦ ((transversePart (towerField (Fin (n + 1)) L k N A ζ) l +
          ((L : ℝ) ^ k)⁻¹ * c l.dir : ℝ) : ℂ)) + a) =
      fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
        ((fun l ↦ (towerField (Fin (n + 1)) L k N (A + fun l ↦ c l.dir) ζ l : ℂ)) + a) := by
  obtain ⟨φ, hφ⟩ := exists_transversePart_eq (towerField (Fin (n + 1)) L k N A ζ)
  have hT : dirMean (towerField (Fin (n + 1)) L k N A ζ) = 0 := by
    rw [dirMean_towerField hL, hA, smul_zero]
  obtain ⟨χ, hχ⟩ := exists_towerField_add_dirConst_eq hL k N A c ζ
  rw [hχ]
  generalize towerField (Fin (n + 1)) L k N A ζ = T at hT hφ ⊢
  have key : (fun l ↦ (((T + (fun l : LatticeLink (Fin (n + 1) → ZMod (towerSize L N k))
      (Fin (n + 1)) ↦ ((L : ℝ) ^ k)⁻¹ * c l.dir) +
      gradient (Pi.single · 1) χ) l : ℝ) : ℂ)) + a =
      ((fun l ↦ ((transversePart T l + ((L : ℝ) ^ k)⁻¹ * c l.dir : ℝ) : ℂ)) + a) +
        fun l ↦ (gradient (fun ν ↦ ZMod.torusCast (towerSize L N k) (Pi.single ν 1)) (φ + χ) l :
          ℂ) := by
    rw [show (fun ν : Fin (n + 1) ↦ ZMod.torusCast (towerSize L N k) (Pi.single ν 1)) =
        (Pi.single · 1) from funext fun ν ↦ ZMod.torusCast_single _ ν, hφ, hT]
    funext l
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, map_add]
    push_cast
    ring
  rw [key, fineWeight_add_gradient]

variable {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin (n + 1)) L))

variable (L) in
/-- **The iterated box density** `Y(A) = ∫ ∏_{j<k} (1_{Box_j} dμ_I) w_N(A_0^↓(A, ζ) + a)`
([TP1, eq:term-iterated-density], right side), in the basis coordinates of the tower. -/
def towerFineDensity (k N : ℕ) [NeZero N] (qb : Fin k → ℝ) (εv q M m : ℝ)
    (a : LatticeLink (Fin (n + 1) → ZMod (towerSize L N k)) (Fin (n + 1)) → ℂ)
    (A : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ) : ℂ :=
  ∫ z in towerBox (Fin (n + 1)) L (κ := κ) k N qb,
    fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
      ((fun l ↦ (towerFieldOfBasis (Fin (n + 1)) L b k N A z l : ℂ)) + a)
    ∂(Measure.pi fun _ ↦ gaussianReal 0 1)

/-- **Observables of all terminal coordinates with the fine weight** (Lemma
qcm:terminal-coordinate-observable of QED3_supplement.tex l.8832–8848; [TP1,
eq:term-Borel-observable]): for a bounded measurable `Φ` of the terminal field and of the basis
coordinates `ζ` of the fluctuations,
`∫_𝔊 Φ(A_*, ζ) w_N(A(F) + H_θ + a) dγ_N(F) =
  ∫_{|curl A| ≤ t} ∫_{∏ Box_j} Φ(A, ζ) w_N(A_0^↓(A + c_θ, ζ) + a) dμ_I(ζ) dm_*(A)`,
with the transverse potential `A(F)`, the harmonic twist `H_θ = L^{-k} c_θ` and the basis
coordinates `ζ(F) = Eᵀ (T* F)` of the curvature. At an observable of `A_*` alone the inner
integral is `Φ(A) Y(A + c_θ)`, `Y = towerFineDensity`. -/
theorem setIntegral_towerGood_fineWeight_eq (hL : Odd L) (k N : ℕ) [NeZero N] (qb : Fin k → ℝ)
    (t : ℝ) (Φ : (LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ) →
      (TowerBasisIndex (Fin (n + 1)) L κ N k → ℝ) → ℂ)
    (hΦ : Measurable (Function.uncurry Φ)) {CΦ : ℝ} (hΦC : ∀ A z, ‖Φ A z‖ ≤ CΦ)
    (εv q M m : ℝ) (a : LatticeLink (Fin (n + 1) → ZMod (towerSize L N k)) (Fin (n + 1)) → ℂ)
    (c : Fin (n + 1) → ℝ) :
    ∫ F in towerGood (Fin (n + 1)) L b k N qb t,
        Φ (towerTerminalField (Fin (n + 1)) L k N (towerCoordOf (Fin (n + 1)) L k N F))
          (towerBasisCoord (Fin (n + 1)) L b k N
            fun x ↦ towerCoordOf (Fin (n + 1)) L k N F (.inr x)) *
          fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
            ((fun l ↦ ((towerTransversePotential (Fin (n + 1)) L k N F l +
              ((L : ℝ) ^ k)⁻¹ * c l.dir : ℝ) : ℂ)) + a)
        ∂((stdGaussian (exactCurvatureSpace (Fin (n + 1)) (towerSize L N k))).map
          (exactCurvatureSpace (Fin (n + 1)) (towerSize L N k)).subtypeL) =
      ∫ A in terminalSmall (Fin (n + 1)) N t,
        ∫ z in towerBox (Fin (n + 1)) L k N qb,
          Φ A z * fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
            ((fun l ↦ (towerFieldOfBasis (Fin (n + 1)) L b k N (A + fun l ↦ c l.dir) z l : ℂ)) +
              a)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)
        ∂(towerTerminalLaw (Fin (n + 1)) L k N) := by
  set H : LatticeLink (Fin (n + 1) → ZMod (towerSize L N k)) (Fin (n + 1)) → ℝ :=
    fun l ↦ ((L : ℝ) ^ k)⁻¹ * c l.dir
  set ζF : EuclideanSpace ℝ (LatticePlaquette (Fin (n + 1) → ZMod (towerSize L N k))
      (Fin (n + 1))) → TowerBasisIndex (Fin (n + 1)) L κ N k → ℝ :=
    fun F ↦ towerBasisCoord (Fin (n + 1)) L b k N
      fun x ↦ towerCoordOf (Fin (n + 1)) L k N F (.inr x)
  set g : (LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ) →
      EuclideanSpace ℝ (LatticePlaquette (Fin (n + 1) → ZMod (towerSize L N k)) (Fin (n + 1))) →
        ℂ := fun A F ↦ Φ A (ζF F) * fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
          ((fun l ↦ ((towerTransversePotential (Fin (n + 1)) L k N F l + H l : ℝ) : ℂ)) + a)
  have hB : Continuous fun F : EuclideanSpace ℝ
      (LatticePlaquette (Fin (n + 1) → ZMod (towerSize L N k)) (Fin (n + 1))) ↦
        (fun l ↦ ((towerTransversePotential (Fin (n + 1)) L k N F l + H l : ℝ) : ℂ)) + a :=
    (continuous_pi fun l ↦ Complex.continuous_ofReal.comp
      (((continuous_apply l).comp (continuous_towerTransversePotential k N)).add
        continuous_const)).add continuous_const
  have hζ : Continuous ζF := (continuous_towerBasisCoord b k N).comp
    (continuous_pi fun x ↦ (PiLp.continuous_apply 2 _ _).comp (continuous_towerCoordOf k N))
  have hg : Measurable (Function.uncurry g) :=
    (hΦ.comp (measurable_fst.prodMk (hζ.measurable.comp measurable_snd))).mul
      (((continuous_fineWeight _ γ w ρ εv q M m).comp hB).measurable.comp measurable_snd)
  obtain ⟨CW, hCW⟩ := exists_norm_fineWeight_le (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m a
  have hCΦ : 0 ≤ CΦ := (norm_nonneg _).trans (hΦC 0 0)
  have hgC : ∀ A F, ‖g A F‖ ≤ CΦ * CW := fun A F ↦ by
    rw [norm_mul]
    exact mul_le_mul (hΦC A _) (hCW fun l ↦ towerTransversePotential (Fin (n + 1)) L k N F l +
      H l) (norm_nonneg _) hCΦ
  have hY : ∀ A, dirMean A = 0 →
      A ∈ Set.range (fun ξ ↦ towerTerminalRoot (Fin (n + 1)) L N k *ᵥ ξ) →
      towerBoxIntegral (Fin (n + 1)) L b k N qb g A =
        ∫ z in towerBox (Fin (n + 1)) L k N qb,
          Φ A z * fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
            ((fun l ↦ (towerFieldOfBasis (Fin (n + 1)) L b k N (A + fun l ↦ c l.dir) z l : ℂ)) +
              a)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
    rintro A hA ⟨ξ, rfl⟩
    rw [towerBoxIntegral]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [g, ζF]
    rw [towerBasisCoord_towerCoordOf_curl_towerFieldOfBasis hL b k N ξ z]
    congr 1
    rw [towerTransversePotential_eq hL]
    exact fineWeight_transversePart_towerField γ w ρ hL k N _ hA
      (fun i l ↦ towerFluctOfBasis (Fin (n + 1)) L b k N z ⟨i, l⟩) c εv q M m a
  have hdm : Continuous fun A : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ ↦
      dirMean A := by
    refine continuous_pi fun μ ↦ ?_
    simp only [dirMean]
    exact continuous_const.mul (continuous_finsetSum _ fun z _ ↦ continuous_apply _)
  have hmeas : MeasurableSet {A : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ |
      dirMean A = 0} :=
    (isClosed_eq hdm continuous_const).measurableSet
  have hran : MeasurableSet
      (Set.range fun ξ ↦ towerTerminalRoot (Fin (n + 1)) L N k *ᵥ ξ) := by
    have hset : (Set.range fun ξ ↦ towerTerminalRoot (Fin (n + 1)) L N k *ᵥ ξ) =
        (LinearMap.range (Matrix.mulVecLin (towerTerminalRoot (Fin (n + 1)) L N k)) : Set _) := by
      ext A
      simp
    rw [hset]
    exact (Submodule.closed_of_finiteDimensional _).measurableSet
  have hae : ∀ᵐ A ∂(towerTerminalLaw (Fin (n + 1)) L k N), dirMean A = 0 ∧
      A ∈ Set.range (fun ξ ↦ towerTerminalRoot (Fin (n + 1)) L N k *ᵥ ξ) := by
    rw [towerTerminalLaw_eq k N hL]
    exact (ae_map_iff (p := fun A ↦ dirMean A = 0 ∧
        A ∈ Set.range (fun ξ ↦ towerTerminalRoot (Fin (n + 1)) L N k *ᵥ ξ))
      (continuous_towerTerminalField k N).aemeasurable (hmeas.inter hran)).2
      (ae_of_all _ fun x ↦ ⟨dirMean_towerTerminalRoot_mulVec k _, _, rfl⟩)
  refine (setIntegral_towerGood_eq b hL k N qb t g hg hgC).trans ?_
  exact setIntegral_congr_ae (isClosed_terminalSmall (ι := Fin (n + 1)) N t).measurableSet
    (hae.mono fun A hA _ ↦ hY A hA.1 hA.2)

end Observable

end AbelianGauge

/-! ### Axiom guards -/

/-- info: 'AbelianGauge.towerBasisCoord_towerCoordOf_curl_towerFieldOfBasis'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerBasisCoord_towerCoordOf_curl_towerFieldOfBasis

/-- info: 'AbelianGauge.setIntegral_towerGood_fineWeight_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.setIntegral_towerGood_fineWeight_eq
