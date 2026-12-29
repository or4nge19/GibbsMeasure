/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SpatialBlock
public import GibbsMeasure.Model.AbelianGauge.PlaneChainFold
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.HalfSlabConjugate

/-!
# Spin frames of the actual spatial half-slab

The original spatial block in a unitary eigenframe is the block of the conjugated family
on the same slab indices. Its weighted boundary coefficients retain the original action,
spatial background and crossing weights. The doubled Pauli specialization keeps the
cut/crossing phase. `integral_mixedTrace_pauli` is the enlarged-space mixed trace.
It retains all half-slab occupations; the source uses crossing modes only
(:1682–1686,2314–2320,2349–2354). Restriction to those boundary occupations and
compression of the cyclic trace are proved in `SliceMixedTraceBoundary` by
`integral_mixedTrace_pauli_boundary`.
The source family at `QED3/QED3.tex` (31a47c5):742–746 is
```tex
\[
 \gamma_\mu=\diag(\sigma_\mu,-\sigma_\mu),\qquad
 \gamma_v=\sum_\mu v_\mu\gamma_\mu.
\]
```
The source chooses orthonormal crossing eigenbases at :1190–1199; the existing doubled
Hadamard unitary supplies such a basis, as witnessed in the named Pauli specializations.
-/

@[expose] public section

noncomputable section

open Matrix CubicalCell CubicalCochain AffineSignedPerm ExteriorAlgebra
open scoped Kronecker

namespace AbelianGauge
variable {T Y s : Type*} [AddCommGroup T] [AddCommGroup Y]
  [DecidableEq T] [DecidableEq Y] [Fintype Y] [Fintype s] [DecidableEq s]
  {n : ℕ} (τ : T) (e' : Fin n → Y)

/-- Spin conjugation of the actual spatial block on the existing slab indices.
This holds for every time group and spatial field, without a Clifford premise. -/
theorem spatialBlock_conj (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ mass : ℝ)
    (v : CubicalCell Y (Fin n) 1 → Circle) (V : unitaryGroup s ℂ) :
    let U := ((1 : Matrix (SlabLabel n Y) _ ℂ) ⊗ₖ (V : Matrix s s ℂ)).submatrix
      (slabLabel (s := s) (n := n) (Y := Y))
      (slabLabel (s := s) (n := n) (Y := Y))
    spatialBlock τ e' (fun μ ↦ star (V : Matrix s s ℂ) * γ μ * (V : Matrix s s ℂ))
      w ρ mass v = star U * spatialBlock τ e' γ w ρ mass v * U := by
  intro U
  refine (spatialBlock_eq τ (0 : Unit) e' _ w ρ mass v).trans ?_
  refine Eq.trans ?_ (congrArg (fun A ↦ star U * A * U)
    (spatialBlock_eq τ (0 : Unit) e' γ w ρ mass v).symm)
  let A := chamberDirac (timeHom (0 : Unit) e') γ w ρ mass (extendSpatial v)
  let B := (spatialBlock (0 : Unit) e' γ w ρ mass v).submatrix
    (slabLabel (s := s) (n := n) (Y := Y)).symm
    (slabLabel (s := s) (n := n) (Y := Y)).symm
  have hB (a b : SlabLabel n Y × s) :
      B a b = A (lowerChamber 0 a.1, a.2) (lowerChamber 0 b.1, b.2) := by
    simp only [B, spatialBlock, lowerBlock, submatrix_apply, Equiv.apply_symm_apply, A]
  have hsmall : star U * spatialBlock (0 : Unit) e' γ w ρ mass v * U =
      ((1 : Matrix (SlabLabel n Y) _ ℂ) ⊗ₖ star (V : Matrix s s ℂ) * B *
        ((1 : Matrix (SlabLabel n Y) _ ℂ) ⊗ₖ (V : Matrix s s ℂ))).submatrix
          slabLabel slabLabel := by
    have he : spatialBlock (0 : Unit) e' γ w ρ mass v =
        B.submatrix slabLabel slabLabel := by
      ext a b
      simp only [B, submatrix_apply, Equiv.symm_apply_apply]
    rw [he]
    change (Uᴴ * B.submatrix slabLabel slabLabel * U) = _
    dsimp only [U]
    rw [conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one,
      ← star_eq_conjTranspose, submatrix_mul_equiv, submatrix_mul_equiv]
  rw [hsmall]
  ext a b
  simp only [spatialBlock, lowerBlock, chamberDirac_conj, submatrix_apply]
  rw [one_kronecker_mul_mul_one_kronecker_apply,
    one_kronecker_mul_mul_one_kronecker_apply]
  have hBB : B.submatrix (Prod.mk (slabLabel a).1) (Prod.mk (slabLabel b).1) =
      A.submatrix (Prod.mk (lowerChamber (0 : Unit) (slabLabel a).1))
        (Prod.mk (lowerChamber (0 : Unit) (slabLabel b).1)) := by
    ext α β
    exact hB ((slabLabel a).1, α) ((slabLabel b).1, β)
  rw [hBB]

omit [AddCommGroup Y] in
/-- Restricting a unitary spin frame through the existing slab enumeration is unitary. -/
theorem slabLabel_kronecker_mem_unitary (V : unitaryGroup s ℂ) :
    ((1 : Matrix (SlabLabel n Y) _ ℂ) ⊗ₖ (V : Matrix s s ℂ)).submatrix
      (slabLabel (s := s) (n := n) (Y := Y))
      (slabLabel (s := s) (n := n) (Y := Y)) ∈ unitaryGroup (SlabIndex s n Y) ℂ := by
  have h := kronecker_mem_unitary
    (show (1 : Matrix (SlabLabel n Y) _ ℂ) ∈ unitary _ from one_mem _) V.property
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix,
    submatrix_mul_equiv, ← star_eq_conjTranspose, h.2, submatrix_one_equiv]

/-- Both weighted boundary monomials of the actual spatial action rotate together.
The spatial background, link field and both crossing weights are retained. -/
theorem slabMatrix_conj_apply {r : ℝ} (γ : Fin (n + 1) → Matrix s s ℂ)
    (V : unitaryGroup s ℂ) (w : Fin (n + 2) → ℝ) (ρ mass : ℝ) (ev : s → ℝ)
    (bgs : CubicalCell Y (Fin n) 1 → Circle) (c : Configuration e' r 1)
    (I I' : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
    let U := ((1 : Matrix (SlabLabel n Y) _ ℂ) ⊗ₖ (V : Matrix s s ℂ)).submatrix
      (slabLabel (s := s) (n := n) (Y := Y))
      (slabLabel (s := s) (n := n) (Y := Y))
    slabMatrix τ e' (fun μ ↦ star (V : Matrix s s ℂ) * γ μ * (V : Matrix s s ℂ))
      w ρ mass ev bgs c I I' =
      (∏ z ∈ I, (√(linkWeight w ρ ev z) : ℂ)) *
        berezin (Pi.basisFun ℂ (SlabIndex s n Y ×ₗ Fin 2))
          (ExteriorAlgebra.map (pairMap (star U)ᵀ U) (upMonomial I) *
            IsNilpotent.exp (gaussianForm
              (spatialBlock τ e' γ w ρ mass (bgs * linkField c))) *
            CliffordAlgebra.reverse (ExteriorAlgebra.map (pairMap (star U)ᵀ U) (loMonomial I'))) *
        (∏ z ∈ I', (√(siteWeight w ρ ev z) : ℂ)) := by
  intro U
  let W : unitaryGroup (SlabIndex s n Y) ℂ :=
    ⟨U, slabLabel_kronecker_mem_unitary V⟩
  rw [slabMatrix, spatialBlock_conj]
  exact weightedHalfSlabMatrix_conj_apply W _ _ _ I I'

/-- The source doubled Pauli block in its Hadamard eigenvectors equals the block
of the diagonal-time family. The original family is `QED3/QED3.tex` (31a47c5):742–746;
its crossing eigenvectors are chosen at :1190–1199. No frame premise is assumed. -/
theorem spatialBlock_pauliFrame (e' : Fin 2 → Y) (w : Fin 4 → ℝ) (ρ mass : ℝ)
    (v : CubicalCell Y (Fin 2) 1 → Circle) :
    let U := ((1 : Matrix (SlabLabel 2 Y) _ ℂ) ⊗ₖ
      (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) _ ℂ)).submatrix
        (slabLabel (s := Fin 2 ⊕ Fin 2) (n := 2) (Y := Y))
        (slabLabel (s := Fin 2 ⊕ Fin 2) (n := 2) (Y := Y))
    spatialBlock τ e' (fun μ ↦ fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ))
      w ρ mass v = star U *
        spatialBlock τ e' (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          w ρ mass v * U := by
  simpa only [← fromBlocks_pauliFrame_eq] using
    spatialBlock_conj τ e' (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
      w ρ mass v hadamardUnitaryDouble

/-- The Pauli eigenframe coefficients on all half-slab occupations, including the phase
`i ev`, equal the existing padded diagonal-family slab matrix. The original spatial
background and action are retained. The family and eigenvectors are from
`QED3/QED3.tex` (31a47c5):742–746,1190–1199. This identity keeps the enlarged index
set; identifying the source boundary matrix (:2314–2320) requires restriction to
link-crossing rows and site-crossing columns. -/
theorem conjTranspose_fockWeight_mul_slabMatrix_pauliFrame_apply
    (e' : Fin 2 → Y) {r : ℝ} (w : Fin 4 → ℝ) (ρ mass : ℝ)
    (bgs : CubicalCell Y (Fin 2) 1 → Circle) (c : Configuration e' r 1)
    (I I' : Finset (SlabIndex (Fin 2 ⊕ Fin 2) 2 Y ×ₗ Fin 2)) :
    let ev : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim
      (fun i ↦ if i = 0 then 1 else -1) (fun i ↦ if i = 0 then -1 else 1)
    let d := fun z : SlabIndex (Fin 2 ⊕ Fin 2) 2 Y ×ₗ Fin 2 ↦
      Complex.I * (ev (slabLabel (ofLex z).1).2 : ℂ)
    let U := ((1 : Matrix (SlabLabel 2 Y) _ ℂ) ⊗ₖ
      (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) _ ℂ)).submatrix
        (slabLabel (s := Fin 2 ⊕ Fin 2) (n := 2) (Y := Y))
        (slabLabel (s := Fin 2 ⊕ Fin 2) (n := 2) (Y := Y))
    ((fockWeight d)ᴴ * slabMatrix τ e'
      (fun μ ↦ fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)) w ρ mass ev bgs c) I I' =
      star (∏ z ∈ I, d z) *
        ((∏ z ∈ I, (√(linkWeight w ρ ev z) : ℂ)) *
          berezin (Pi.basisFun ℂ (SlabIndex (Fin 2 ⊕ Fin 2) 2 Y ×ₗ Fin 2))
            (ExteriorAlgebra.map (pairMap (star U)ᵀ U) (upMonomial I) *
              IsNilpotent.exp (gaussianForm
                (spatialBlock τ e' (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
                  w ρ mass (bgs * linkField c))) *
              CliffordAlgebra.reverse (ExteriorAlgebra.map (pairMap (star U)ᵀ U) (loMonomial I'))) *
          (∏ z ∈ I', (√(siteWeight w ρ ev z) : ℂ))) := by
  intro ev d U
  have h := slabMatrix_conj_apply τ e'
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) hadamardUnitaryDouble
      w ρ mass ev bgs c I I'
  simp only [← fromBlocks_pauliFrame_eq] at h
  refine Eq.trans ?_ (congrArg (star (∏ z ∈ I, d z) * ·) h)
  rw [conjTranspose_fockWeight]
  simp only [fockWeight, diagonal_mul, Pi.star_apply, star_prod]

end AbelianGauge

namespace AbelianGauge

variable {n : ℕ} {X s : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  [Fintype s] [DecidableEq s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]

/-- A unitary spin substitution transports the original action and every insertion
together before either Maxwell or Berezin integration. The link field is arbitrary. -/
theorem berezin_chamberDirac_conj_mul
    (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
    (V : unitaryGroup s ℂ) (w : Fin (n + 2) → ℝ) (ρ mass : ℝ)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (G : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm
      (chamberDirac p (fun μ ↦ star (V : Matrix s s ℂ) * γ μ * (V : Matrix s s ℂ))
        w ρ mass u)) * ExteriorAlgebra.map (pairMap
          ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ (V : Matrix s s ℂ))ᵀ
          ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ star (V : Matrix s s ℂ))) G) =
      berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm
        (chamberDirac p γ w ρ mass u)) * G) := by
  have hP := map_pairMap_gaussianForm
    ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ (V : Matrix s s ℂ))ᵀ
    ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ star (V : Matrix s s ℂ))
    (chamberDirac p γ w ρ mass u)
  rw [transpose_transpose, ← chamberDirac_conj p γ w ρ mass u V] at hP
  have hdet : det ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ
      (V : Matrix s s ℂ))ᵀ * det ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ
        star (V : Matrix s s ℂ)) = 1 := by
    rw [det_transpose, mul_comm, ← det_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Unitary.coe_star_mul_self, one_kronecker_one, det_one]
  rw [← hP, ← IsNilpotent.map_exp (isNilpotent_gaussianForm _), ← map_mul,
    berezin_map_pairMap]
  convert one_mul _ using 2
  convert hdet

end AbelianGauge
