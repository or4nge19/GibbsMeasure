/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceSpinFrame
public import GibbsMeasure.Model.AbelianGauge.SliceMagneticBasis
public import GibbsMeasure.Model.AbelianGauge.SliceCrossingBasis
public import GibbsMeasure.Model.SlabDiracInsertion
public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.ProdCount.Embedding

/-!
# Crossing support and magnetic compression of the half-slab amplitude

The existing half-slab matrix has only link-crossing rows and site-crossing columns.
Finite-subset inclusions of these native crossing-mode subtypes give isometric
inclusions of the existing product L² spaces. The phase-corrected magnetic multiplier
is the extension by zero of its rectangular boundary submatrix, whose Pauli coefficients
retain the original spatial action and both crossing weights.

These are ingredients for the boundary spaces of `QED3/QED3.tex`
(31a47c5):1682–1686,2314–2320,2349–2354,2373–2378. They do not identify the cyclic trace.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain AffineSignedPerm ExteriorAlgebra
open scoped ENNReal Kronecker

namespace AbelianGauge

variable {T Y s : Type*} [AddCommGroup T] [AddCommGroup Y]
  [DecidableEq T] [DecidableEq Y] [Fintype Y] [Fintype s] [DecidableEq s]
  {n : ℕ} (τ : T) (e' : Fin n → Y) {r : ℝ}
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ mass : ℝ)
  (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
  (c : Configuration e' r 1)

omit [AddCommGroup Y] [DecidableEq Y] [DecidableEq s] in
/-- Inclusion of occupations of the modes crossing a specified coordinate boundary.
The domain is the existing finite-subset type on the crossing-mode subtype. -/
def slabBoundaryOccupationEmbedding (j : Fin (n + 1)) :
    Finset {z : SlabIndex s n Y ×ₗ Fin 2 //
      (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = j} ↪
        Finset (SlabIndex s n Y ×ₗ Fin 2) :=
  (Finset.mapEmbedding (Function.Embedding.subtype _)).toEmbedding

omit [AddCommGroup Y] [DecidableEq Y] [DecidableEq s] in
/-- Included occupations are exactly the finite sets consisting of crossing modes. -/
theorem mem_range_slabBoundaryOccupationEmbedding (j : Fin (n + 1))
    (I : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
    I ∈ Set.range (slabBoundaryOccupationEmbedding (s := s) (Y := Y) j) ↔
      ∀ z ∈ I, (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = j := by
  constructor
  · rintro ⟨J, rfl⟩
    exact (Equiv.finsetSubtypeComm _ J).property
  · intro hI
    refine ⟨(Equiv.finsetSubtypeComm _).symm ⟨I, hI⟩, ?_⟩
    exact congrArg Subtype.val ((Equiv.finsetSubtypeComm _).apply_symm_apply ⟨I, hI⟩)

/-- Any occupation containing a non-link-crossing mode has a zero half-slab row. -/
theorem slabMatrix_eq_zero_of_not_link_crossing
    {I : Finset (SlabIndex s n Y ×ₗ Fin 2)}
    (I' : Finset (SlabIndex s n Y ×ₗ Fin 2)) {z : SlabIndex s n Y ×ₗ Fin 2}
    (hz : z ∈ I) (hzc : (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 ≠ 0) :
    slabMatrix τ e' γ w ρ mass ev bgs c I I' = 0 := by
  have hw : linkWeight w ρ ev z = 0 := by
    unfold linkWeight
    exact ite_eq_right hzc
  have hp : (∏ z ∈ I, (√(linkWeight w ρ ev z) : ℂ)) = 0 :=
    Finset.prod_eq_zero hz (by rw [hw, Real.sqrt_zero, Complex.ofReal_zero])
  simp only [slabMatrix, weightedHalfSlabMatrix, weightedSlabFermionMatrix,
    fockWeight, Matrix.diagonal_mul, Matrix.mul_diagonal, hp, zero_mul]

/-- Any occupation containing a non-site-crossing mode has a zero half-slab column. -/
theorem slabMatrix_eq_zero_of_not_site_crossing
    (I : Finset (SlabIndex s n Y ×ₗ Fin 2))
    {I' : Finset (SlabIndex s n Y ×ₗ Fin 2)} {z : SlabIndex s n Y ×ₗ Fin 2}
    (hz : z ∈ I') (hzc : (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 ≠ Fin.last n) :
    slabMatrix τ e' γ w ρ mass ev bgs c I I' = 0 := by
  have hw : siteWeight w ρ ev z = 0 := by
    unfold siteWeight
    exact ite_eq_right hzc
  have hp : (∏ z ∈ I', (√(siteWeight w ρ ev z) : ℂ)) = 0 :=
    Finset.prod_eq_zero hz (by rw [hw, Real.sqrt_zero, Complex.ofReal_zero])
  simp only [slabMatrix, weightedHalfSlabMatrix, weightedSlabFermionMatrix,
    fockWeight, Matrix.diagonal_mul, Matrix.mul_diagonal, hp, mul_zero]

open Classical in
/-- The link-crossing occupation projection acts as the identity on the half-slab rows. -/
theorem diagonal_link_support_mul_slabMatrix :
    (diagonal fun I : Finset (SlabIndex s n Y ×ₗ Fin 2) ↦
      if ∀ z ∈ I, (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = 0 then (1 : ℂ) else 0) *
        slabMatrix τ e' γ w ρ mass ev bgs c =
      slabMatrix τ e' γ w ρ mass ev bgs c := by
  ext I I'
  rw [Matrix.diagonal_mul]
  split_ifs with hI
  · exact one_mul _
  · simp only [not_forall] at hI
    obtain ⟨z, hz, hzc⟩ := hI
    rw [zero_mul, slabMatrix_eq_zero_of_not_link_crossing τ e' γ w ρ mass ev bgs c I' hz hzc]

open Classical in
/-- The site-crossing occupation projection acts as the identity on the half-slab columns. -/
theorem slabMatrix_mul_diagonal_site_support :
    slabMatrix τ e' γ w ρ mass ev bgs c *
      (diagonal fun I : Finset (SlabIndex s n Y ×ₗ Fin 2) ↦
        if ∀ z ∈ I, (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = Fin.last n then
          (1 : ℂ) else 0) = slabMatrix τ e' γ w ρ mass ev bgs c := by
  ext I I'
  rw [Matrix.mul_diagonal]
  split_ifs with hI
  · exact mul_one _
  · simp only [not_forall] at hI
    obtain ⟨z, hz, hzc⟩ := hI
    rw [mul_zero, slabMatrix_eq_zero_of_not_site_crossing τ e' γ w ρ mass ev bgs c I hz hzc]

/-- Occupation phases preserve the zero rows outside the actual link boundary. -/
theorem fockWeight_slabMatrix_eq_zero_of_not_mem_link_boundary
    (d : SlabIndex s n Y ×ₗ Fin 2 → ℂ)
    (I I' : Finset (SlabIndex s n Y ×ₗ Fin 2))
    (hI : I ∉ Set.range (slabBoundaryOccupationEmbedding (s := s) (Y := Y) 0)) :
    ((fockWeight d)ᴴ * slabMatrix τ e' γ w ρ mass ev bgs c) I I' = 0 := by
  classical
  rw [mem_range_slabBoundaryOccupationEmbedding] at hI
  simp only [not_forall] at hI
  obtain ⟨z, hz, hzc⟩ := hI
  rw [conjTranspose_fockWeight, fockWeight, Matrix.diagonal_mul,
    slabMatrix_eq_zero_of_not_link_crossing τ e' γ w ρ mass ev bgs c I' hz hzc, mul_zero]

/-- Occupation phases preserve the zero columns outside the actual site boundary. -/
theorem fockWeight_slabMatrix_eq_zero_of_not_mem_site_boundary
    (d : SlabIndex s n Y ×ₗ Fin 2 → ℂ)
    (I I' : Finset (SlabIndex s n Y ×ₗ Fin 2))
    (hI' : I' ∉ Set.range
      (slabBoundaryOccupationEmbedding (s := s) (Y := Y) (Fin.last n))) :
    ((fockWeight d)ᴴ * slabMatrix τ e' γ w ρ mass ev bgs c) I I' = 0 := by
  classical
  rw [mem_range_slabBoundaryOccupationEmbedding] at hI'
  simp only [not_forall] at hI'
  obtain ⟨z, hz, hzc⟩ := hI'
  rw [conjTranspose_fockWeight, fockWeight, Matrix.diagonal_mul,
    slabMatrix_eq_zero_of_not_site_crossing τ e' γ w ρ mass ev bgs c I hz hzc, mul_zero]

section Magnetic

variable {X ι I J K L : Type*} [AddCommGroup X] [Fintype X]
  [LinearOrder ι] [Fintype ι] {e : ι → X} {k : ℕ}
  [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
  [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J]
  [MeasurableSpace K] [MeasurableSingletonClass K] [Fintype K]
  [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L]

/-- Restricting both magnetic fibres gives the actual rectangular boundary amplitude,
with the same magnetic Gaussian and quotient measure. -/
theorem adjoint_fibreEmbedding_comp_sliceMagneticOp_comp (hr : 0 < r)
    (embI : K ↪ I) (embJ : L ↪ J) (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C) :
    ContinuousLinearMap.adjoint (Lp.fibreEmbedding embI) ∘L
      sliceMagneticOp hr b hN hNC ∘L Lp.fibreEmbedding embJ =
        sliceMagneticOp hr b (fun i j ↦ hN (embI i) (embJ j))
          (fun c i j ↦ hNC c (embI i) (embJ j)) := by
  have := sigmaFinite_volume_configuration (e := e) (k := k + 1) hr
  exact Lp.adjoint_fibreEmbedding_comp_fibreMatrixMul_comp embI embJ
    (fun c ↦ Matrix.of (magneticWeight e r k b N c)) (memLp_top_magneticWeight b hN hNC)

/-- A magnetic multiplier supported on boundary rows and columns is the zero extension
of its rectangular boundary multiplier. No flux sector or measure factor is removed. -/
theorem fibreEmbedding_comp_sliceMagneticOp_comp_adjoint (hr : 0 < r)
    (embI : K ↪ I) (embJ : L ↪ J) (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C)
    (hrows : ∀ c i j, i ∉ Set.range embI → N c i j = 0)
    (hcols : ∀ c i j, j ∉ Set.range embJ → N c i j = 0) :
    Lp.fibreEmbedding embI ∘L
      sliceMagneticOp hr b (fun i j ↦ hN (embI i) (embJ j))
        (fun c i j ↦ hNC c (embI i) (embJ j)) ∘L
          ContinuousLinearMap.adjoint (Lp.fibreEmbedding embJ) =
            sliceMagneticOp hr b hN hNC := by
  have := sigmaFinite_volume_configuration (e := e) (k := k + 1) hr
  apply Lp.fibreEmbedding_comp_fibreMatrixMul_comp_adjoint embI embJ
    (fun c ↦ Matrix.of (magneticWeight e r k b N c)) (memLp_top_magneticWeight b hN hNC)
  · exact fun i j ↦ ae_of_all _ fun c hi ↦ by
      simp only [Matrix.of_apply, magneticWeight, hrows c i j hi, mul_zero]
  · exact fun i j ↦ ae_of_all _ fun c hj ↦ by
      simp only [Matrix.of_apply, magneticWeight, hcols c i j hj, mul_zero]

end Magnetic

section BoundaryMagnetic

variable [MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2))]
  [MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2))]
  [∀ j : Fin (n + 1), MeasurableSpace (Finset {z : SlabIndex s n Y ×ₗ Fin 2 //
    (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = j})]
  [∀ j : Fin (n + 1), MeasurableSingletonClass (Finset {z : SlabIndex s n Y ×ₗ Fin 2 //
    (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = j})]

/-- The actual phase-corrected half-slab magnetic multiplier is the extension by zero
of its link-crossing by site-crossing submatrix. The amplitude, its measurability and
the bound are constructed from `slabMatrix`; no support or operator identity is assumed. -/
theorem exists_slabMatrix_boundary_magneticOp (hr : 0 < r)
    (d : SlabIndex s n Y ×ₗ Fin 2 → ℂ) (hd : ∀ z, d z ∈ unitary ℂ) :
    let N := fun c : Configuration e' r (0 + 1) ↦
      (fockWeight d)ᴴ * slabMatrix τ e' γ w ρ mass ev bgs c
    let C := (exists_norm_slabMatrix_le (r := r) τ e' γ w ρ mass ev bgs).choose
    let embL := slabBoundaryOccupationEmbedding (s := s) (Y := Y) (0 : Fin (n + 1))
    let embS := slabBoundaryOccupationEmbedding (s := s) (Y := Y) (Fin.last n)
    ∃ (hN : ∀ i j, Measurable fun c ↦ N c i j)
      (hNC : ∀ c i j, ‖N c i j‖ ≤ C),
      ∀ b : CubicalCell Y (Fin n) (0 + 1 + 1) → ℝ,
        sliceMagneticOp hr b hN hNC =
          Lp.fibreEmbedding embL ∘L
            sliceMagneticOp hr b (fun i j ↦ hN (embL i) (embS j))
              (fun c i j ↦ hNC c (embL i) (embS j)) ∘L
                ContinuousLinearMap.adjoint (Lp.fibreEmbedding embS) := by
  intro N C embL embS
  have hNbase : ∀ i j, Measurable fun c : Configuration e' r (0 + 1) ↦
      slabMatrix τ e' γ w ρ mass ev bgs c i j :=
    measurable_slabMatrix_apply τ e' γ w ρ mass ev bgs
  have hNCbase := (exists_norm_slabMatrix_le (r := r) τ e' γ w ρ mass ev bgs).choose_spec
  have hex := exists_sliceMagneticOp_fockWeight_mul hr hNbase hNCbase
    (star d) (fun z ↦ Unitary.star_mem (hd z))
  dsimp only at hex
  rw [← conjTranspose_fockWeight] at hex
  obtain ⟨hN, hNC, -⟩ := hex
  refine ⟨hN, hNC, fun b ↦ ?_⟩
  exact (fibreEmbedding_comp_sliceMagneticOp_comp_adjoint hr embL embS b hN hNC
    (fun c i j hi ↦ fockWeight_slabMatrix_eq_zero_of_not_mem_link_boundary
      τ e' γ w ρ mass ev bgs c d i j hi)
    (fun c i j hj ↦ fockWeight_slabMatrix_eq_zero_of_not_mem_site_boundary
      τ e' γ w ρ mass ev bgs c d i j hj)).symm

end BoundaryMagnetic

section PauliMagnetic

local notation "spin" => (Fin 2 ⊕ Fin 2)

/-- The rectangular crossing amplitude has the original Pauli spatial action and
the constructed inverse-frame boundary monomials, including both weights and `i ev`.
Only the occupation indices are restricted; the half-slab Grassmann integral is unchanged. -/
theorem slabMatrix_boundary_pauli_apply (e₂ : Fin 2 → Y) (w₂ : Fin 4 → ℝ)
    (bgs₂ : CubicalCell Y (Fin 2) 1 → Circle) (c₂ : Configuration e₂ r 1)
    (I : Finset {z : SlabIndex spin 2 Y ×ₗ Fin 2 //
      (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = 0})
    (I' : Finset {z : SlabIndex spin 2 Y ×ₗ Fin 2 //
      (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = Fin.last 2}) :
    let ev₂ : spin → ℝ := Sum.elim
      (fun i ↦ if i = 0 then 1 else -1) (fun i ↦ if i = 0 then -1 else 1)
    let d := fun z : SlabIndex spin 2 Y ×ₗ Fin 2 ↦
      Complex.I * (ev₂ (slabLabel (ofLex z).1).2 : ℂ)
    let U := ((1 : Matrix (SlabLabel 2 Y) _ ℂ) ⊗ₖ
      (hadamardUnitaryDouble : Matrix spin spin ℂ)).submatrix
        (slabLabel (s := spin) (n := 2) (Y := Y))
        (slabLabel (s := spin) (n := 2) (Y := Y))
    let embL := slabBoundaryOccupationEmbedding (s := spin) (Y := Y) (0 : Fin 3)
    let embS := slabBoundaryOccupationEmbedding (s := spin) (Y := Y) (Fin.last 2)
    (((fockWeight d)ᴴ * slabMatrix τ e₂
      (fun μ ↦ fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)) w₂ ρ mass ev₂ bgs₂ c₂).submatrix
        embL embS) I I' =
      star (∏ z ∈ embL I, d z) *
        ((∏ z ∈ embL I, (√(linkWeight w₂ ρ ev₂ z) : ℂ)) *
          berezin (Pi.basisFun ℂ (SlabIndex spin 2 Y ×ₗ Fin 2))
            (ExteriorAlgebra.map (pairMap (star U)ᵀ U) (upMonomial (embL I)) *
              IsNilpotent.exp (gaussianForm
                (spatialBlock τ e₂ (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
                  w₂ ρ mass (bgs₂ * linkField c₂))) *
              CliffordAlgebra.reverse
                (ExteriorAlgebra.map (pairMap (star U)ᵀ U) (loMonomial (embS I')))) *
        (∏ z ∈ embS I', (√(siteWeight w₂ ρ ev₂ z) : ℂ))) := by
  intro ev₂ d U embL embS
  exact conjTranspose_fockWeight_mul_slabMatrix_pauliFrame_apply
    τ e₂ w₂ ρ mass bgs₂ c₂ (embL I) (embS I')

variable [MeasurableSpace (Finset (SlabIndex spin 2 Y ×ₗ Fin 2))]
  [MeasurableSingletonClass (Finset (SlabIndex spin 2 Y ×ₗ Fin 2))]
  [∀ j : Fin 3, MeasurableSpace (Finset {z : SlabIndex spin 2 Y ×ₗ Fin 2 //
    (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = j})]
  [∀ j : Fin 3, MeasurableSingletonClass (Finset {z : SlabIndex spin 2 Y ×ₗ Fin 2 //
    (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = j})]

/-- Magnetic compression for the constructed doubled Pauli eigenframe and its actual
`i ev` occupation phase. This identifies the rectangular magnetic multiplier only;
the electric, insertion and cyclic trace identifications are separate obligations. -/
theorem exists_slabMatrix_boundary_magneticOp_pauli (e₂ : Fin 2 → Y)
    (w₂ : Fin 4 → ℝ) (bgs₂ : CubicalCell Y (Fin 2) 1 → Circle) (hr : 0 < r) :
    let γ₂ : Fin 3 → Matrix spin spin ℂ :=
      fun μ ↦ fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)
    let ev₂ : spin → ℝ := Sum.elim
      (fun i ↦ if i = 0 then 1 else -1) (fun i ↦ if i = 0 then -1 else 1)
    let d := fun z : SlabIndex spin 2 Y ×ₗ Fin 2 ↦
      Complex.I * (ev₂ (slabLabel (ofLex z).1).2 : ℂ)
    let N := fun c : Configuration e₂ r (0 + 1) ↦
      (fockWeight d)ᴴ * slabMatrix τ e₂ γ₂ w₂ ρ mass ev₂ bgs₂ c
    let C := (exists_norm_slabMatrix_le (r := r) τ e₂ γ₂ w₂ ρ mass ev₂ bgs₂).choose
    let embL := slabBoundaryOccupationEmbedding (s := spin) (Y := Y) (0 : Fin 3)
    let embS := slabBoundaryOccupationEmbedding (s := spin) (Y := Y) (Fin.last 2)
    ∃ (hN : ∀ i j, Measurable fun c ↦ N c i j)
      (hNC : ∀ c i j, ‖N c i j‖ ≤ C),
      ∀ b : CubicalCell Y (Fin 2) (0 + 1 + 1) → ℝ,
        sliceMagneticOp hr b hN hNC =
          Lp.fibreEmbedding embL ∘L
            sliceMagneticOp hr b (fun i j ↦ hN (embL i) (embS j))
              (fun c i j ↦ hNC c (embL i) (embS j)) ∘L
                ContinuousLinearMap.adjoint (Lp.fibreEmbedding embS) := by
  intro γ₂ ev₂ d N C embL embS
  have hev₂ : ∀ σ, ev₂ σ ^ 2 = 1 := by
    rintro (i | i) <;> fin_cases i <;> norm_num [ev₂]
  exact exists_slabMatrix_boundary_magneticOp τ e₂ γ₂ w₂ ρ mass ev₂ bgs₂ hr d
    (fun _ ↦ crossingPhase_mem_unitary hev₂ _)

end PauliMagnetic

end AbelianGauge
