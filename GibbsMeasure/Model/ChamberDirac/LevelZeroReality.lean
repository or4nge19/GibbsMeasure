/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LevelZeroTranspose
public import GibbsMeasure.Model.ChamberDirac.WeakenedReality

/-!
# Complex and spin conjugation of the level-zero covariance

The reality identity of NLM1's fermion kernels (QED3.tex 31a47c5, proof of prop:rgnl-symmetries,
l.12364–12372: "Transform `s ↦ s̄`, … `(A, 𝒞) ↦ (-Ā, -𝒞̄)`. The fermion identities are …
`conj Γ_k(s̄'', -B̄) = ϰ⁻¹ Γ_k(s'', B) ϰ`") at the first level `k = 0`, where `Γ_0` is the
level-zero covariance `S_0^{sy}(s, A)` of eq:local-level-zero-families (l.7757–7767,
`levelZeroCovariance`): the weakened sum of the symmetrized polymer propagators of the level-zero
operator
`F_y(A) = D_A + b_L Π_L + i y γ₅` at `y = 0`. The entrywise conjugation is a continuous ring
automorphism of the matrices; it fixes the real objects of the walk expansion (cutoffs, charts,
`b_L`) and carries the complex data to their conjugates (`i y Γ ↦ i y (-Γ̄)`); the spin
conjugation by `1 ⊗ V` (`V V' = 1`) acts on the spin matrices only, since the block means, the
cutoffs and the charts act on the sites. This is the level-zero form of
`ChamberDirac/WeakenedReality` (`k ≥ 1`).

* `map_conj_levelZeroDiracAt`, `map_conj_levelZeroReference`, `map_conj_levelZeroLocalOperator`,
  `map_conj_levelZeroLocalOperatorLeft`, `map_conj_levelZeroPiece`, `map_conj_levelZeroDefect`,
  `map_conj_levelZeroPieceLeft`, `map_conj_levelZeroDefectLeft`,
  `map_conj_levelZeroPolymerKernel`, `map_conj_levelZeroPolymerKernelLeft`,
  `map_conj_levelZeroPolymerKernelSym`, `map_conj_levelZeroCovariance`: the conjugate of each
  family is the family of the conjugate spin matrices `γ̄_μ`, `-Γ̄` at the conjugate data
  `z̄`, `φ̄_L` (and parameters `t̄`).
* `spinConj_levelZeroDiracAt`, `toMatrix_cornerChart_mul_one_kronecker`,
  `one_kronecker_mul_toMatrix_symm_cornerChart`, `chartInverse_cornerChart_conj_one_kronecker`,
  `spinConj_levelZeroReference`, `spinConj_levelZeroLocalOperator`, `spinConj_levelZeroPiece`,
  `spinConj_levelZeroDefect`, `spinConj_levelZeroPolymerKernel`,
  `spinConj_levelZeroPolymerKernelLeft` (from the right one through
  `levelZeroPolymerKernelLeft_eq_transpose`), `spinConj_levelZeroPolymerKernelSym`,
  `spinConj_levelZeroCovariance`: for `V V' = 1`, the families of `V γ_μ V'`, `V Γ V'` are the
  conjugates `(1 ⊗ V) (·) (1 ⊗ V')` of the families of `γ_μ`, `Γ` (the charge-conjugation
  identity of l.12392–12394 at `k = 0` needs the same chain at `V = 𝖢`).
* `exists_units_coe_eq_starRingEnd`: the conjugate phases exist (witness of the data hypotheses).
* `spinConj_map_conj_levelZeroCovariance`: for a reality matrix `W` (`W W' = 1`,
  `W γ̄_μ W' = γ_μ`, `W Γ̄ W' = -Γ`, the properties of RN1's `ϰ = γ₅ 𝖢`, `chamberReality_spec`),
  `(1 ⊗ W) conj Γ_0(t; z, φ_L) (1 ⊗ W') = Γ_0(t̄; z̄, φ̄_L)` — reduction of the printed identity
  `conj Γ_0(s̄'', -B̄) = ϰ⁻¹ Γ_0(s'', B) ϰ` to the data maps (at the source data, the conjugate data
  of `-B̄` are those of `B`: `expLinkC_neg_star`, `coe_expPhaseC_neg_star`).

## References

* QED3.tex (31a47c5): NLM1 prop:rgnl-symmetries, proof (l.12356–12386); FBM1
  eq:local-level-zero-families (l.7757–7767); RN1 §2.1 (`ϰ`, l.8530–8537).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix ChamberDirac
open scoped Kronecker

namespace AffineSignedPerm

section Operator

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (q : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

omit [Fintype X] [Fintype s] in
/-- **The conjugate of the level-zero operator**: `conj F_y(γ, Γ; z, P) = F_y(γ̄, -Γ̄; z̄, P̄)`
(`map_conj_chamberDiracC`; `b_L`, `y` real and `conj (i y) = i y · (-1)`). -/
theorem map_conj_levelZeroDiracAt (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (Γ : Matrix s s ℂ)
    (P : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (bL y : ℝ) :
    (levelZeroDiracAt q γ w ρ M z Γ P bL y).map (starRingEnd ℂ) =
      levelZeroDiracAt q (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ M (fun l ↦ starRingEnd ℂ (z l))
        (-Γ.map (starRingEnd ℂ)) (P.map (starRingEnd ℂ)) bL y := by
  rw [levelZeroDiracAt, levelZeroDiracAt, Matrix.map_add _ (map_add _),
    Matrix.map_add _ (map_add _), map_conj_chamberDiracC, map_conj_ofReal_smul]
  congr 1
  ext a b
  simp only [Matrix.map_apply, Matrix.smul_apply, kroneckerMap_apply, Matrix.neg_apply,
    smul_eq_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, Matrix.one_apply]
  split_ifs <;> simp

/-- **Spin conjugation of the level-zero operator**: for `V V' = 1` and a mean `P` commuting with
`1 ⊗ V`, `(1 ⊗ V) F_y(γ, Γ; z, P) (1 ⊗ V') = F_y(V γ V', V Γ V'; z, P)`
(`hoppingMatrix_id_mul_chamberDiracC_mul`). -/
theorem spinConj_levelZeroDiracAt {V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (Γ : Matrix s s ℂ)
    {P : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hP : ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
      P = P * ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V))
    (bL y : ℝ) :
    ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        levelZeroDiracAt q γ w ρ M z Γ P bL y *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') =
      levelZeroDiracAt q (fun μ ↦ V * γ μ * V') w ρ M z (V * Γ * V') P bL y := by
  have hU : ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') =
        1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hV, one_kronecker_one]
  rw [levelZeroDiracAt, levelZeroDiracAt, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.add_mul]
  congr 1
  · congr 1
    · rw [← hoppingMatrix_id_const_eq_kronecker V, ← hoppingMatrix_id_const_eq_kronecker V']
      exact hoppingMatrix_id_mul_chamberDiracC_mul w ρ q M γ z hV
    · rw [Matrix.mul_smul, Matrix.smul_mul, hP, Matrix.mul_assoc, hU, Matrix.mul_one]
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul]

end Operator

section Chart

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {N K : ℕ} [NeZero N] (a : ℕ)
  [NeZero a] (J sc : ℕ)

/-- **The chart acts on the sites only**, at every block side `a` (the `a = L ℓ₁` case is
`toMatrix_cornerChart_mul_kronecker_one`). -/
theorem toMatrix_cornerChart_mul_one_kronecker (k : Fin (n + 1) → ZMod K) (V₀ : Matrix s s ℂ) :
    ((cornerChart (s := s) (N := N) a J sc k).toMatrix : Matrix _ _ ℂ) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V₀) =
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V₀) *
        (cornerChart (s := s) (N := N) a J sc k).toMatrix :=
  toMatrix_chartPEquiv_mul_kronecker_one V₀

/-- The restriction along the chart intertwines the spin matrices `1 ⊗ V`, at every block side
`a` (the `a = L ℓ₁` case is `kronecker_one_mul_toMatrix_symm_cornerChart`). -/
theorem one_kronecker_mul_toMatrix_symm_cornerChart (k : Fin (n + 1) → ZMod K)
    (V₀ : Matrix s s ℂ) :
    ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V₀) *
        ((cornerChart (s := s) (N := N) a J sc k).symm.toMatrix : Matrix _ _ ℂ) =
      (cornerChart (s := s) (N := N) a J sc k).symm.toMatrix *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V₀) :=
  kronecker_one_mul_toMatrix_symm_chartPEquiv V₀

/-- **Spin conjugation of a local inverse on the chart**, at every block side `a` (the
`a = L ℓ₁` case is `chartInverse_cornerChart_spinConj`). -/
theorem chartInverse_cornerChart_conj_one_kronecker {V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (k : Fin (n + 1) → ZMod K)
    (A : Matrix (((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s) ℂ) :
    chartInverse (cornerChart (s := s) (N := N) a J sc k)
        (((1 : Matrix ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
          A * ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1)))
            ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V')) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        chartInverse (cornerChart (s := s) (N := N) a J sc k) A *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') := by
  have h2 : ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') =
        1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hV, one_kronecker_one]
  unfold chartInverse
  rw [Matrix.ringInverse_mul_mul_of_mul_eq_one h2]
  simp only [← Matrix.mul_assoc]
  rw [← one_kronecker_mul_toMatrix_symm_cornerChart, Matrix.mul_assoc _ _ (PEquiv.toMatrix _),
    ← toMatrix_cornerChart_mul_one_kronecker]
  simp only [← Matrix.mul_assoc]

end Chart

section Walk

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {N K : ℕ} [NeZero N] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B : Type*}
  [DecidableEq B] (β : (Fin (n + 1) → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (M : ℝ) (Γ : Matrix s s ℂ)
  (bL : ℝ) (J sc : ℕ) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
  {u₂ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
  {φ₂ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ} {V V' : Matrix s s ℂ}

/-! ### Complex conjugation -/

omit [DecidableEq s] [Fintype s] [NeZero N] in
/-- **The conjugate data exist** (witness of the hypotheses `hφ` of the conjugation chain): every
family of units `φ_L` has a family of units `φ₂` with `φ₂ = φ̄_L` (`Units.map` of the
conjugation); with `u₂ = ū`, `t₂ = t̄` and RN1's `ϰ = W = W'` (`chamberReality_spec`) all
hypotheses of `spinConj_map_conj_levelZeroCovariance` hold together. -/
theorem exists_units_coe_eq_starRingEnd :
    ∃ φ₂ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ,
      ∀ v, (φ₂ v : ℂ) = starRingEnd ℂ (φL v) :=
  ⟨fun v ↦ Units.map (starRingEnd ℂ).toMonoidHom (φL v), fun _ ↦ rfl⟩

omit [NeZero N] [Fintype s] in
/-- **The conjugate of the reference of a corner** is the reference of the conjugate data. -/
theorem map_conj_levelZeroReference (hu : ∀ l, u₂ l = starRingEnd ℂ (u l))
    (hφ : ∀ v, (φ₂ v : ℂ) = starRingEnd ℂ (φL v)) (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    (levelZeroReference γ w ρ ℓ M Γ bL J sc u φL y k).map (starRingEnd ℂ) =
      levelZeroReference (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ ℓ M (-Γ.map (starRingEnd ℂ))
        bL J sc u₂ φ₂ y k := by
  have hu' : (fun l ↦ starRingEnd ℂ (u l)) = u₂ := funext fun l ↦ (hu l).symm
  have hb : (blockMeanUnits (s := s)
      (fun v : (Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1)) ↦
        fun ν ↦ (v.1 ν).val / ℓ)
      (fun v ↦ φL (chartSite (ZMod.torusCast N) ℓ J sc k (chartFold ℓ J v.1), v.2))).map
        (starRingEnd ℂ) = blockMeanUnits
      (fun v : (Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1)) ↦
        fun ν ↦ (v.1 ν).val / ℓ)
      (fun v ↦ φ₂ (chartSite (ZMod.torusCast N) ℓ J sc k (chartFold ℓ J v.1), v.2)) :=
    map_conj_blockMeanUnits _ _ _ fun v ↦
      hφ (chartSite (ZMod.torusCast N) ℓ J sc k (chartFold ℓ J v.1), v.2)
  rw [levelZeroReference, levelZeroReference, map_conj_levelZeroDiracAt,
    map_conj_chartFoldLinkField, hu', hb]

/-- **The conjugate of the right local operator** is the local operator of the conjugate data. -/
theorem map_conj_levelZeroLocalOperator (hu : ∀ l, u₂ l = starRingEnd ℂ (u l))
    (hφ : ∀ v, (φ₂ v : ℂ) = starRingEnd ℂ (φL v)) (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    (levelZeroLocalOperator γ w ρ p β ℓ M Γ bL J sc u φL y k).map (starRingEnd ℂ) =
      levelZeroLocalOperator (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ p β ℓ M
        (-Γ.map (starRingEnd ℂ)) bL J sc u₂ φ₂ y k := by
  have hu' : (fun l ↦ starRingEnd ℂ (u l)) = u₂ := funext fun l ↦ (hu l).symm
  rw [levelZeroLocalOperator, levelZeroLocalOperator, map_conj_localOfRef, Matrix.map_mul,
    Matrix.map_mul, map_conj_toMatrix, map_conj_toMatrix, map_conj_levelZeroDiracAt, hu',
    map_conj_blockMeanUnits _ φL φ₂ hφ, map_conj_levelZeroReference γ w ρ ℓ M Γ bL J sc u φL hu hφ]

/-- **The conjugate of the left local operator** is the left local operator of the conjugate
data. -/
theorem map_conj_levelZeroLocalOperatorLeft (hu : ∀ l, u₂ l = starRingEnd ℂ (u l))
    (hφ : ∀ v, (φ₂ v : ℂ) = starRingEnd ℂ (φL v)) (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    (levelZeroLocalOperatorLeft γ w ρ p β ℓ M Γ bL J sc u φL y k).map (starRingEnd ℂ) =
      levelZeroLocalOperatorLeft (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ p β ℓ M
        (-Γ.map (starRingEnd ℂ)) bL J sc u₂ φ₂ y k := by
  have hu' : (fun l ↦ starRingEnd ℂ (u l)) = u₂ := funext fun l ↦ (hu l).symm
  rw [levelZeroLocalOperatorLeft, levelZeroLocalOperatorLeft, map_conj_localOfRefCol,
    Matrix.map_mul, Matrix.map_mul, map_conj_toMatrix, map_conj_toMatrix,
    map_conj_levelZeroDiracAt, hu', map_conj_blockMeanUnits _ φL φ₂ hφ,
    map_conj_levelZeroReference γ w ρ ℓ M Γ bL J sc u φL hu hφ]

/-- **The conjugate of a right piece** is the piece of the conjugate data. -/
theorem map_conj_levelZeroPiece (hu : ∀ l, u₂ l = starRingEnd ℂ (u l))
    (hφ : ∀ v, (φ₂ v : ℂ) = starRingEnd ℂ (φL v)) (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    (levelZeroPiece γ w ρ p β ℓ M Γ bL sc u φL y k).map (starRingEnd ℂ) =
      levelZeroPiece (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ p β ℓ M (-Γ.map (starRingEnd ℂ))
        bL sc u₂ φ₂ y k := by
  rw [levelZeroPiece, levelZeroPiece, Matrix.map_mul, Matrix.map_mul, map_conj_cutoffMatrix,
    map_conj_chartInverse, map_conj_levelZeroLocalOperator γ w ρ p β ℓ M Γ bL _ sc u φL hu hφ]

/-- **The conjugate of a right defect** is the defect of the conjugate data. -/
theorem map_conj_levelZeroDefect (hu : ∀ l, u₂ l = starRingEnd ℂ (u l))
    (hφ : ∀ v, (φ₂ v : ℂ) = starRingEnd ℂ (φL v)) (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    (levelZeroDefect γ w ρ p β ℓ M Γ bL sc u φL y k).map (starRingEnd ℂ) =
      levelZeroDefect (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ p β ℓ M (-Γ.map (starRingEnd ℂ))
        bL sc u₂ φ₂ y k := by
  have hu' : (fun l ↦ starRingEnd ℂ (u l)) = u₂ := funext fun l ↦ (hu l).symm
  rw [levelZeroDefect, levelZeroDefect, Matrix.map_mul, Matrix.map_mul, map_conj_lie,
    map_conj_cutoffMatrix, map_conj_levelZeroDiracAt, hu', map_conj_blockMeanUnits _ φL φ₂ hφ,
    map_conj_chartInverse, map_conj_levelZeroLocalOperator γ w ρ p β ℓ M Γ bL _ sc u φL hu hφ]

/-- **The conjugate of a left piece** is the left piece of the conjugate data. -/
theorem map_conj_levelZeroPieceLeft (hu : ∀ l, u₂ l = starRingEnd ℂ (u l))
    (hφ : ∀ v, (φ₂ v : ℂ) = starRingEnd ℂ (φL v)) (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    (levelZeroPieceLeft γ w ρ p β ℓ M Γ bL sc u φL y k).map (starRingEnd ℂ) =
      levelZeroPieceLeft (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ p β ℓ M
        (-Γ.map (starRingEnd ℂ)) bL sc u₂ φ₂ y k := by
  rw [levelZeroPieceLeft, levelZeroPieceLeft, Matrix.map_mul, Matrix.map_mul,
    map_conj_cutoffMatrix, map_conj_chartInverse,
    map_conj_levelZeroLocalOperatorLeft γ w ρ p β ℓ M Γ bL _ sc u φL hu hφ]

/-- **The conjugate of a left defect** is the left defect of the conjugate data. -/
theorem map_conj_levelZeroDefectLeft (hu : ∀ l, u₂ l = starRingEnd ℂ (u l))
    (hφ : ∀ v, (φ₂ v : ℂ) = starRingEnd ℂ (φL v)) (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    (levelZeroDefectLeft γ w ρ p β ℓ M Γ bL sc u φL y k).map (starRingEnd ℂ) =
      levelZeroDefectLeft (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ p β ℓ M
        (-Γ.map (starRingEnd ℂ)) bL sc u₂ φ₂ y k := by
  have hu' : (fun l ↦ starRingEnd ℂ (u l)) = u₂ := funext fun l ↦ (hu l).symm
  rw [levelZeroDefectLeft, levelZeroDefectLeft, Matrix.map_mul, Matrix.map_mul, map_conj_lie,
    map_conj_cutoffMatrix, map_conj_chartInverse,
    map_conj_levelZeroLocalOperatorLeft γ w ρ p β ℓ M Γ bL _ sc u φL hu hφ,
    map_conj_levelZeroDiracAt, hu', map_conj_blockMeanUnits _ φL φ₂ hφ]

/-! ### Spin conjugation -/

omit [NeZero N] in
/-- **Spin conjugation of the reference of a corner**: for `V V' = 1`,
`(1 ⊗ V) F_y^W(γ, Γ) (1 ⊗ V') = F_y^W(V γ V', V Γ V')` (the block means act on the sites,
`kronecker_one_mul_blockMeanUnits`). -/
theorem spinConj_levelZeroReference (hV : V * V' = 1) (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        levelZeroReference γ w ρ ℓ M Γ bL J sc u φL y k *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') =
      levelZeroReference (fun μ ↦ V * γ μ * V') w ρ ℓ M (V * Γ * V') bL J sc u φL y k := by
  rw [levelZeroReference, levelZeroReference]
  exact spinConj_levelZeroDiracAt _ _ _ _ _ hV _ _ (kronecker_one_mul_blockMeanUnits _ _ V) _ _

/-- **Spin conjugation of the right local operator**: for `V V' = 1`, the local operator of
`V γ V'`, `V Γ V'` is `(1 ⊗ V) (·) (1 ⊗ V')` of the local operator, on the auxiliary torus (the
chart and the rows of the chart act on the sites, `toMatrix_cornerChart_mul_one_kronecker`,
`mem_chartRows`). -/
theorem spinConj_levelZeroLocalOperator (hV : V * V' = 1) (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    levelZeroLocalOperator (fun μ ↦ V * γ μ * V') w ρ p β ℓ M (V * Γ * V') bL J sc u φL y k =
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        levelZeroLocalOperator γ w ρ p β ℓ M Γ bL J sc u φL y k *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') := by
  have ht : ∀ F : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ,
      ((cornerChart (s := s) (N := N) ℓ J sc k).toMatrix : Matrix _ _ ℂ) *
        (((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) * F *
          ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
            ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V')) *
        (cornerChart (s := s) (N := N) ℓ J sc k).symm.toMatrix =
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        ((cornerChart (s := s) (N := N) ℓ J sc k).toMatrix * F *
          (cornerChart (s := s) (N := N) ℓ J sc k).symm.toMatrix) *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') := fun F ↦ by
    simp only [← Matrix.mul_assoc]
    rw [toMatrix_cornerChart_mul_one_kronecker, Matrix.mul_assoc _ _ (PEquiv.toMatrix _),
      one_kronecker_mul_toMatrix_symm_cornerChart]
    simp only [← Matrix.mul_assoc]
  rw [levelZeroLocalOperator, levelZeroLocalOperator,
    ← spinConj_levelZeroDiracAt _ _ _ _ _ hV _ _ (kronecker_one_mul_blockMeanUnits _ _ V) _ _,
    ← spinConj_levelZeroReference γ w ρ ℓ M Γ bL J sc u φL hV, ht,
    Matrix.kronecker_one_mul_localOfRef_mul]
  intro x x' hxx
  simp only [mem_chartRows, hxx]

/-- **Spin conjugation of a right piece**: for `V V' = 1`, the piece of `V γ V'`, `V Γ V'` is
`(1 ⊗ V) (·) (1 ⊗ V')` of the piece (the cutoffs act on the sites,
`kronecker_one_mul_cutoffMatrix`). -/
theorem spinConj_levelZeroPiece (hV : V * V' = 1) (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    levelZeroPiece (fun μ ↦ V * γ μ * V') w ρ p β ℓ M (V * Γ * V') bL sc u φL y k =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        levelZeroPiece γ w ρ p β ℓ M Γ bL sc u φL y k *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') := by
  have hV' : V' * V = 1 := mul_eq_one_comm.1 hV
  have h1 : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hV', one_kronecker_one]
  have h2 : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hV, one_kronecker_one]
  have hh : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
      cutoffMatrix (s := s) (N := N) sc k *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') =
        cutoffMatrix sc k := by
    rw [kronecker_one_mul_cutoffMatrix, Matrix.mul_assoc, h2, Matrix.mul_one]
  rw [levelZeroPiece, levelZeroPiece,
    spinConj_levelZeroLocalOperator γ w ρ p β ℓ M Γ bL _ sc u φL hV,
    chartInverse_cornerChart_conj_one_kronecker ℓ _ sc hV]
  conv_lhs => rw [← hh]
  rw [conj_mul_conj h1, conj_mul_conj h1]

/-- **Spin conjugation of a right defect**: for `V V' = 1`, the defect of `V γ V'`, `V Γ V'` is
`(1 ⊗ V) (·) (1 ⊗ V')` of the defect. -/
theorem spinConj_levelZeroDefect (hV : V * V' = 1) (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    levelZeroDefect (fun μ ↦ V * γ μ * V') w ρ p β ℓ M (V * Γ * V') bL sc u φL y k =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        levelZeroDefect γ w ρ p β ℓ M Γ bL sc u φL y k *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') := by
  have hV' : V' * V = 1 := mul_eq_one_comm.1 hV
  have h1 : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hV', one_kronecker_one]
  have h2 : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hV, one_kronecker_one]
  have hh : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
      cutoffMatrix (s := s) (N := N) sc k *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') =
        cutoffMatrix sc k := by
    rw [kronecker_one_mul_cutoffMatrix, Matrix.mul_assoc, h2, Matrix.mul_one]
  rw [levelZeroDefect, levelZeroDefect,
    spinConj_levelZeroLocalOperator γ w ρ p β ℓ M Γ bL _ sc u φL hV,
    chartInverse_cornerChart_conj_one_kronecker ℓ _ sc hV,
    ← spinConj_levelZeroDiracAt p γ w ρ M hV u Γ (P := blockMeanUnits (fun v ↦ β v.1) φL)
      (kronecker_one_mul_blockMeanUnits _ φL V) bL y]
  conv_lhs => rw [← hh]
  rw [Ring.lie_def, conj_mul_conj h1, conj_mul_conj h1, ← Matrix.sub_mul, ← Matrix.mul_sub,
    ← Ring.lie_def, conj_mul_conj h1, conj_mul_conj h1]

variable [NeZero K] {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')

/-- **The conjugate of the right polymer propagator** is the propagator of the conjugate
data. -/
theorem map_conj_levelZeroPolymerKernel (hu : ∀ l, u₂ l = starRingEnd ℂ (u l))
    (hφ : ∀ v, (φ₂ v : ℂ) = starRingEnd ℂ (φL v)) (Z : Finset κ') (y : ℝ) :
    (levelZeroPolymerKernel γ w ρ p β ℓ M Γ bL sc u φL X' Z y).map (starRingEnd ℂ) =
      levelZeroPolymerKernel (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ p β ℓ M
        (-Γ.map (starRingEnd ℂ)) bL sc u₂ φ₂ X' Z y := by
  have hP : (fun k : Fin (n + 1) → ZMod K ↦
      (levelZeroPiece γ w ρ p β ℓ M Γ bL sc u φL y k).map (starRingEnd ℂ)) =
      levelZeroPiece (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ p β ℓ M (-Γ.map (starRingEnd ℂ))
        bL sc u₂ φ₂ y :=
    funext fun k ↦ map_conj_levelZeroPiece γ w ρ p β ℓ M Γ bL sc u φL hu hφ y k
  have hT : (fun k : Fin (n + 1) → ZMod K ↦
      (levelZeroDefect γ w ρ p β ℓ M Γ bL sc u φL y k).map (starRingEnd ℂ)) =
      levelZeroDefect (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ p β ℓ M (-Γ.map (starRingEnd ℂ))
        bL sc u₂ φ₂ y :=
    funext fun k ↦ map_conj_levelZeroDefect γ w ρ p β ℓ M Γ bL sc u φL hu hφ y k
  rw [levelZeroPolymerKernel, levelZeroPolymerKernel, map_conj_polymerKernel,
    Matrix.map_one _ (map_zero _) (map_one _), hP, hT]

/-- **The conjugate of the left polymer propagator** is the left propagator of the conjugate
data. -/
theorem map_conj_levelZeroPolymerKernelLeft (hu : ∀ l, u₂ l = starRingEnd ℂ (u l))
    (hφ : ∀ v, (φ₂ v : ℂ) = starRingEnd ℂ (φL v)) (Z : Finset κ') (y : ℝ) :
    (levelZeroPolymerKernelLeft γ w ρ p β ℓ M Γ bL sc u φL X' Z y).map (starRingEnd ℂ) =
      levelZeroPolymerKernelLeft (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ p β ℓ M
        (-Γ.map (starRingEnd ℂ)) bL sc u₂ φ₂ X' Z y := by
  have hP : (fun k : Fin (n + 1) → ZMod K ↦
      (levelZeroPieceLeft γ w ρ p β ℓ M Γ bL sc u φL y k).map (starRingEnd ℂ)) =
      levelZeroPieceLeft (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ p β ℓ M
        (-Γ.map (starRingEnd ℂ)) bL sc u₂ φ₂ y :=
    funext fun k ↦ map_conj_levelZeroPieceLeft γ w ρ p β ℓ M Γ bL sc u φL hu hφ y k
  have hT : (fun k : Fin (n + 1) → ZMod K ↦
      (levelZeroDefectLeft γ w ρ p β ℓ M Γ bL sc u φL y k).map (starRingEnd ℂ)) =
      levelZeroDefectLeft (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ p β ℓ M
        (-Γ.map (starRingEnd ℂ)) bL sc u₂ φ₂ y :=
    funext fun k ↦ map_conj_levelZeroDefectLeft γ w ρ p β ℓ M Γ bL sc u φL hu hφ y k
  rw [levelZeroPolymerKernelLeft, levelZeroPolymerKernelLeft, map_conj_polymerKernelLeft, hP, hT]

/-- **The conjugate of the symmetrized polymer propagator** is the symmetrized propagator of the
conjugate data. -/
theorem map_conj_levelZeroPolymerKernelSym (hu : ∀ l, u₂ l = starRingEnd ℂ (u l))
    (hφ : ∀ v, (φ₂ v : ℂ) = starRingEnd ℂ (φL v)) (Z : Finset κ') (y : ℝ) :
    (levelZeroPolymerKernelSym γ w ρ p β ℓ M Γ bL sc u φL X' Z y).map (starRingEnd ℂ) =
      levelZeroPolymerKernelSym (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ p β ℓ M
        (-Γ.map (starRingEnd ℂ)) bL sc u₂ φ₂ X' Z y := by
  have hs : ∀ A B : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ,
      ((1 / 2 : ℂ) • (A + B)).map (starRingEnd ℂ) =
        (1 / 2 : ℂ) • (A.map (starRingEnd ℂ) + B.map (starRingEnd ℂ)) := fun A B ↦ by
    ext i j
    simp only [map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul, map_add,
      map_div₀, map_one, map_ofNat]
  rw [levelZeroPolymerKernelSym, levelZeroPolymerKernelSym, hs,
    map_conj_levelZeroPolymerKernel γ w ρ p β ℓ M Γ bL sc u φL X' hu hφ,
    map_conj_levelZeroPolymerKernelLeft γ w ρ p β ℓ M Γ bL sc u φL X' hu hφ]

/-- **The conjugate of the level-zero covariance** `Γ_0(t; z, φ_L)` is the covariance of the
conjugate spin matrices `γ̄_μ`, `-Γ̄` at the conjugate data and parameters. -/
theorem map_conj_levelZeroCovariance [Fintype κ'] (hu : ∀ l, u₂ l = starRingEnd ℂ (u l))
    (hφ : ∀ v, (φ₂ v : ℂ) = starRingEnd ℂ (φL v)) (t : κ' → ℂ) {t₂ : κ' → ℂ}
    (ht : ∀ c, t₂ c = starRingEnd ℂ (t c)) :
    (levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u φL X' t).map (starRingEnd ℂ) =
      levelZeroCovariance (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ p β ℓ M
        (-Γ.map (starRingEnd ℂ)) bL sc u₂ φ₂ X' t₂ := by
  have hK : (fun Z ↦ (levelZeroPolymerKernelSym γ w ρ p β ℓ M Γ bL sc u φL X' Z 0).map
      (starRingEnd ℂ)) = fun Z ↦ levelZeroPolymerKernelSym (fun μ ↦ (γ μ).map (starRingEnd ℂ))
        w ρ p β ℓ M (-Γ.map (starRingEnd ℂ)) bL sc u₂ φ₂ X' Z 0 :=
    funext fun Z ↦ map_conj_levelZeroPolymerKernelSym γ w ρ p β ℓ M Γ bL sc u φL X' hu hφ Z 0
  have ht' : (fun c ↦ starRingEnd ℂ (t c)) = t₂ := funext fun c ↦ (ht c).symm
  rw [levelZeroCovariance, levelZeroCovariance, map_conj_weakenedSum, hK, ht']

/-- **Spin conjugation of the right polymer propagator**: for `V V' = 1`,
`S_{0,y}(Z; V γ V', V Γ V') = (1 ⊗ V) S_{0,y}(Z; γ, Γ) (1 ⊗ V')` (`polymerKernel_conj`). -/
theorem spinConj_levelZeroPolymerKernel (hV : V * V' = 1) (Z : Finset κ') (y : ℝ) :
    levelZeroPolymerKernel (fun μ ↦ V * γ μ * V') w ρ p β ℓ M (V * Γ * V') bL sc u φL X' Z y =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        levelZeroPolymerKernel γ w ρ p β ℓ M Γ bL sc u φL X' Z y *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') := by
  have hV' : V' * V = 1 := mul_eq_one_comm.1 hV
  have h1 : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hV', one_kronecker_one]
  have h2 : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hV, one_kronecker_one]
  have hP : levelZeroPiece (fun μ ↦ V * γ μ * V') w ρ p β ℓ M (V * Γ * V') bL sc u φL y =
      fun k : Fin (n + 1) → ZMod K ↦
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        levelZeroPiece γ w ρ p β ℓ M Γ bL sc u φL y k *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') :=
    funext fun k ↦ spinConj_levelZeroPiece γ w ρ p β ℓ M Γ bL sc u φL hV y k
  have hT : levelZeroDefect (fun μ ↦ V * γ μ * V') w ρ p β ℓ M (V * Γ * V') bL sc u φL y =
      fun k : Fin (n + 1) → ZMod K ↦
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        levelZeroDefect γ w ρ p β ℓ M Γ bL sc u φL y k *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') :=
    funext fun k ↦ spinConj_levelZeroDefect γ w ρ p β ℓ M Γ bL sc u φL hV y k
  rw [levelZeroPolymerKernel, levelZeroPolymerKernel, hP, hT]
  exact polymerKernel_conj h1 h2 _ _ _ Z

/-- **Spin conjugation of the left polymer propagator**: for `V V' = 1`,
`S'_{0,y}(Z; V γ V', V Γ V') = (1 ⊗ V) S'_{0,y}(Z; γ, Γ) (1 ⊗ V')`, from the right propagator at
the transposed data (`levelZeroPolymerKernelLeft_eq_transpose`, with `V'ᵀ Vᵀ = 1`). -/
theorem spinConj_levelZeroPolymerKernelLeft (hV : V * V' = 1) (Z : Finset κ') (y : ℝ) :
    levelZeroPolymerKernelLeft (fun μ ↦ V * γ μ * V') w ρ p β ℓ M (V * Γ * V') bL sc u φL X' Z
        y =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        levelZeroPolymerKernelLeft γ w ρ p β ℓ M Γ bL sc u φL X' Z y *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') := by
  have hVt : V'ᵀ * Vᵀ = 1 := by rw [← transpose_mul, hV, transpose_one]
  have key : levelZeroPolymerKernel (fun μ ↦ -(V * γ μ * V')ᵀ) w ρ p β ℓ M (V * Γ * V')ᵀ bL sc
      u⁻¹ (fun v ↦ (φL v)⁻¹) X' Z y =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V'ᵀ) *
        levelZeroPolymerKernel (fun μ ↦ -(γ μ)ᵀ) w ρ p β ℓ M Γᵀ bL sc u⁻¹ (fun v ↦ (φL v)⁻¹) X'
          Z y *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Vᵀ) := by
    rw [← spinConj_levelZeroPolymerKernel _ w ρ p β ℓ M _ bL sc u⁻¹ _ X' hVt Z y]
    congr 1
    · funext μ
      simp only [transpose_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    · simp only [transpose_mul, Matrix.mul_assoc]
  rw [levelZeroPolymerKernelLeft_eq_transpose, levelZeroPolymerKernelLeft_eq_transpose, key]
  simp only [transpose_mul, transpose_one_kronecker, transpose_transpose, Matrix.mul_assoc]

/-- **Spin conjugation of the symmetrized polymer propagator.** -/
theorem spinConj_levelZeroPolymerKernelSym (hV : V * V' = 1) (Z : Finset κ') (y : ℝ) :
    levelZeroPolymerKernelSym (fun μ ↦ V * γ μ * V') w ρ p β ℓ M (V * Γ * V') bL sc u φL X' Z y =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        levelZeroPolymerKernelSym γ w ρ p β ℓ M Γ bL sc u φL X' Z y *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') := by
  rw [levelZeroPolymerKernelSym, levelZeroPolymerKernelSym,
    spinConj_levelZeroPolymerKernel γ w ρ p β ℓ M Γ bL sc u φL X' hV,
    spinConj_levelZeroPolymerKernelLeft γ w ρ p β ℓ M Γ bL sc u φL X' hV, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]

/-- **Spin conjugation of the level-zero covariance**: for `V V' = 1`,
`Γ_0(t; V γ V', V Γ V') = (1 ⊗ V) Γ_0(t; γ, Γ) (1 ⊗ V')` (`weakenedSum_mul_mul`). -/
theorem spinConj_levelZeroCovariance [Fintype κ'] (hV : V * V' = 1) (t : κ' → ℂ) :
    levelZeroCovariance (fun μ ↦ V * γ μ * V') w ρ p β ℓ M (V * Γ * V') bL sc u φL X' t =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u φL X' t *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') := by
  rw [levelZeroCovariance, levelZeroCovariance, ← weakenedSum_mul_mul]
  congr 1
  funext Z
  exact spinConj_levelZeroPolymerKernelSym γ w ρ p β ℓ M Γ bL sc u φL X' hV Z 0

/-- **The reality identity of the level-zero covariance** (reduction of NLM1's
`conj Γ_k(s̄'', -B̄) = ϰ⁻¹ Γ_k(s'', B) ϰ`, QED3.tex 31a47c5 l.12371–12372, at `k = 0`, to the data
maps; NOT the printed identity, whose chamber instance needs the conjugate data of `-B̄`,
`expLinkC_neg_star`, `coe_expPhaseC_neg_star`): for a reality matrix `ϰ = W` (`W W' = 1`,
`W γ̄_μ W' = γ_μ`, `W Γ̄ W' = -Γ`, the properties of RN1's `ϰ = γ₅ 𝖢`, `chamberReality_spec`) and
conjugate data `z₂ = z̄`, `φ₂ = φ̄_L`, `t₂ = t̄`,
`(1 ⊗ W) conj Γ_0(t; z, φ_L) (1 ⊗ W') = Γ_0(t₂; z₂, φ₂)` (`map_conj_levelZeroCovariance`,
`spinConj_levelZeroCovariance`). -/
theorem spinConj_map_conj_levelZeroCovariance [Fintype κ'] {W W' : Matrix s s ℂ}
    (hW : W * W' = 1) (hγ : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓ : W * Γ.map (starRingEnd ℂ) * W' = -Γ) (hu : ∀ l, u₂ l = starRingEnd ℂ (u l))
    (hφ : ∀ v, (φ₂ v : ℂ) = starRingEnd ℂ (φL v)) (t : κ' → ℂ) {t₂ : κ' → ℂ}
    (ht : ∀ c, t₂ c = starRingEnd ℂ (t c)) :
    ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ W) *
        (levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u φL X' t).map (starRingEnd ℂ) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ W') =
      levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u₂ φ₂ X' t₂ := by
  have hγ' : (fun μ ↦ W * (γ μ).map (starRingEnd ℂ) * W') = γ := funext hγ
  have hΓ' : W * -Γ.map (starRingEnd ℂ) * W' = Γ := by
    rw [Matrix.mul_neg, Matrix.neg_mul, hΓ, neg_neg]
  rw [map_conj_levelZeroCovariance γ w ρ p β ℓ M Γ bL sc u φL X' hu hφ t ht,
    ← spinConj_levelZeroCovariance _ w ρ p β ℓ M _ bL sc u₂ φ₂ X' hW t₂, hγ', hΓ']

end Walk

end AffineSignedPerm
