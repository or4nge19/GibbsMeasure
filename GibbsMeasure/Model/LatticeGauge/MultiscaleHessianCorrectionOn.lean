/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianCorrectionForm

/-!
# The Hessian of the action of a set of plaquettes and its part beyond the curl

The action of a domain is the sum over its plaquettes (T. Bałaban, CMP 102 (1985), 277, (5)); its
operators see the configuration on those plaquettes only (CMP 99 (1985), 389, p. 394). For a set
`P` of plaquettes: `torusHessianMatrixOn` (the Hessian matrix of `∑_{p ∈ P}`),
`covariantCurlMatrixOn` (the curl on the squares of `P`) and `Multiscale.hessianCurlDefectOn`
(`Δ'_P = H_P - ½ C_Pᴴ C_P`), each equal at `P = univ` to the object of the torus.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder InnerProductSpace

namespace LatticeGauge

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n]

/-- **The Hessian matrix of the action of the plaquettes of `P`** at `W`: the matrix of
`backgroundHessianOp` over `P` in the coordinates `δ_l b_c` of all links. -/
noncomputable def torusHessianMatrixOn (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (P : Finset (LatticePlaquette (ι → ZMod n) ι)) (W : LatticeLink (ι → ZMod n) ι → unitary A) :
    Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ :=
  torusHessianMatrixOfFamily b τ P W

/-- At `P = univ` the Hessian matrix of `P` is the Hessian matrix of the torus. -/
theorem torusHessianMatrixOn_univ (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (W : LatticeLink (ι → ZMod n) ι → unitary A) :
    torusHessianMatrixOn b τ univ W = torusHessianMatrix b τ W :=
  rfl

/-- Reindexing the real form on an arbitrary plaquette set. -/
theorem dotProduct_submatrix_toEuclideanCLM_symm_backgroundHessianOp_mulVec_on (τ : A →L[ℝ] ℝ)
    (W : LatticeLink (ι → ZMod n) ι → unitary A) (b : Module.Basis κ ℝ (selfAdjoint A))
    (P : Finset (LatticePlaquette (ι → ZMod n) ι)) {s : Finset (LatticeLink (ι → ZMod n) ι)}
    (φ : EuclideanSpace ℝ (s × κ) →L[ℝ] (LatticeLink (ι → ZMod n) ι → selfAdjoint A))
    (hs : ∀ l, l ∈ s) (hφ : ∀ u l, φ u l = ∑ i, u (⟨l, hs l⟩, i) • b i)
    (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) :
    (fun r : ((ι → ZMod n) × ι) × κ ↦ b.repr (Y ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
      (((Matrix.toEuclideanCLM (n := s × κ) (𝕜 := ℝ)).symm
        (backgroundHessianOp (Pi.single · 1) W τ P φ)).submatrix
          (fun p : ((ι → ZMod n) × ι) × κ ↦ (⟨⟨p.1.1, p.1.2⟩, hs _⟩, p.2))
          (fun p : ((ι → ZMod n) × ι) × κ ↦ (⟨⟨p.1.1, p.1.2⟩, hs _⟩, p.2)) *ᵥ
        fun r ↦ b.repr (Y ⟨r.1.1, r.1.2⟩) r.2) =
      backgroundHessian (Pi.single · 1) W τ P Y := by
  rw [dotProduct_submatrix_backgroundHessianOp τ W P φ hs]
  congr 1
  funext l
  rw [hφ]
  exact b.sum_repr (Y l)

/-- The form on coefficients in a basis at an arbitrary plaquette set. -/
theorem star_dotProduct_torusHessianMatrixOn_mulVec (b : Module.Basis κ ℝ (selfAdjoint A))
    (τ : A →L[ℝ] ℝ) (P : Finset (LatticePlaquette (ι → ZMod n) ι))
    (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) :
    star (fun r : ((ι → ZMod n) × ι) × κ ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ⬝ᵥ
      (torusHessianMatrixOn b τ P W *ᵥ fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) =
      ((backgroundHessian (Pi.single · 1) W τ P Y : ℝ) : ℂ) := by
  unfold torusHessianMatrixOn
  rw [star_dotProduct_torusHessianMatrixOfFamily_mulVec]
  simp only [b.sum_repr]

namespace Multiscale

section Curl

variable {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]

/-- **The covariant curl on the squares of `P`**: the rows of `covariantCurlMatrix` at the
oriented plaquettes whose square lies in `P`, the other rows `0`. -/
noncomputable def covariantCurlMatrixOn (e : ι → X) (P : Finset (LatticePlaquette X ι))
    (U : LatticeLink X ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
    Matrix ((X × (ι × ι)) × κ) ((X × ι) × κ) ℂ :=
  of fun r b ↦ symmPlaquette (fun p ↦ if p ∈ P then (1 : ℂ) else 0) r.1.1 r.1.2.1 r.1.2.2 *
    covariantCurlMatrix e U r b

/-- At `P = univ` the curl on the squares of `P` is the covariant curl. -/
theorem covariantCurlMatrixOn_univ (e : ι → X)
    (U : LatticeLink X ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
    covariantCurlMatrixOn e univ U = covariantCurlMatrix e U := by
  ext ⟨⟨x, μ, ν⟩, i⟩ b
  simp only [covariantCurlMatrixOn, of_apply, symmPlaquette, mem_univ, ↓reduceIte]
  split_ifs with h h'
  · exact one_mul _
  · exact one_mul _
  · obtain rfl : μ = ν := le_antisymm (not_lt.1 h') (not_lt.1 h)
    rw [zero_mul]
    simp [covariantCurlMatrix]

end Curl

variable [PartialOrder A] [StarOrderedRing A] (b : Module.Basis κ ℝ (selfAdjoint A))
  (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)
  (W : LatticeLink (ι → ZMod n) ι → unitary A)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W =>
  fun l ↦ selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)

/-- **`Δ'_P = H_P - ½ C_Pᴴ C_P`** at the colour field `Ad W`: for `P` the plaquettes of a domain,
the `Δ'` of T. Bałaban, CMP 99 (1985), 389, (3.10), of the action of the domain. -/
noncomputable abbrev hessianCurlDefectOn (P : Finset (LatticePlaquette (ι → ZMod n) ι)) :
    Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ :=
  torusHessianMatrixOn b τᵣ P W - ((1 / 2 : ℝ) : ℂ) •
    ((covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W))ᴴ *
      covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W))

/-- At `P = univ`, `Δ'_P` is `Δ'`. -/
theorem hessianCurlDefectOn_univ :
    hessianCurlDefectOn b τ htr hb W univ = hessianCurlDefect b τ htr hb W := by
  rw [hessianCurlDefectOn, torusHessianMatrixOn_univ, covariantCurlMatrixOn_univ]

end Multiscale

/-- info:
'LatticeGauge.torusHessianMatrixOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.torusHessianMatrixOn

/-- info:
'LatticeGauge.torusHessianMatrixOn_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.torusHessianMatrixOn_univ

/-- info:
'LatticeGauge.dotProduct_submatrix_toEuclideanCLM_symm_backgroundHessianOp_mulVec_on'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.dotProduct_submatrix_toEuclideanCLM_symm_backgroundHessianOp_mulVec_on

/-- info:
'LatticeGauge.star_dotProduct_torusHessianMatrixOn_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.star_dotProduct_torusHessianMatrixOn_mulVec

/-- info:
'LatticeGauge.Multiscale.covariantCurlMatrixOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.covariantCurlMatrixOn

/-- info:
'LatticeGauge.Multiscale.covariantCurlMatrixOn_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.covariantCurlMatrixOn_univ

/-- info:
'LatticeGauge.Multiscale.hessianCurlDefectOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.hessianCurlDefectOn

/-- info:
'LatticeGauge.Multiscale.hessianCurlDefectOn_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.hessianCurlDefectOn_univ

end LatticeGauge
