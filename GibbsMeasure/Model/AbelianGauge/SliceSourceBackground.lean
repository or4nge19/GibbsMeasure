/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceSourceProduct
public import GibbsMeasure.Model.AbelianGauge.SlicePhaseTransport
public import GibbsMeasure.Model.AbelianGauge.SliceInsertionSector
public import GibbsMeasure.Model.AbelianGauge.SliceMagneticBasis
public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.ProdCount.Composition
public import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# Background transport of the source half-slab matrices

The flat boundary configuration transports the actual half-slab matrix and its magnetic
weight by the same slice translation used for the local insertions. Boundary phase changes
are expressed in the original Berezin coefficients, retaining both crossing weights.
Matrix-field pullbacks transport the magnetic multipliers and both factors of the sandwich.
The printed mixed and variance traces remain the C10-MT obligation.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm Complex

namespace AbelianGauge

variable {T Y spin : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T]
  [DecidableEq Y] [Fintype Y] [Fintype spin] [DecidableEq spin] {n : ℕ}
  (τ : T) (e' : Fin n → Y) {r : ℝ}

omit [DecidableEq Y] [Fintype Y] in
/-- The spatial link field of the source background is the link field of every slice.
This retains the boundary character, including spatial seams. -/
theorem linkField_configurationSlice_eq_of_slabBackground
    {bgs : CubicalCell Y (Fin n) 1 → Circle} {t₀ : T}
    {β₀ : Configuration (timeSteps τ e') r 1}
    (hbg : linkField β₀ = slabBackground bgs t₀) (t : T) :
    linkField (configurationSlice τ e' r 1 t β₀) = bgs := by
  funext b
  obtain ⟨⟨y, i⟩, rfl⟩ := linkEquiv.surjective b
  exact (linkField_spatialCell (τ := τ) (e' := e') β₀ t (linkEquiv (y, i))).symm.trans
      ((congrFun hbg (spatialCell t (linkEquiv (y, i)))).trans (by
        rw [spatialCell_linkEquiv, slabBackground_linkEquiv_succ]))

/-- The actual half-slab matrix in a boundary sector equals the trivial-background
half-slab matrix at the translated configuration. No spatial character is removed. -/
theorem slabMatrix_eq_add_configurationSlice
    (γ : Fin (n + 1) → Matrix spin spin ℂ) (w : Fin (n + 2) → ℝ)
    (ρ mass : ℝ) (ev : spin → ℝ)
    {bgs : CubicalCell Y (Fin n) 1 → Circle} {t₀ : T}
    {β₀ : Configuration (timeSteps τ e') r 1}
    (hbg : linkField β₀ = slabBackground bgs t₀) (t : T)
    (c : Configuration e' r (0 + 1)) :
    slabMatrix τ e' γ w ρ mass ev bgs c =
      slabMatrix τ e' γ w ρ mass ev 1 (c + configurationSlice τ e' r 1 t β₀) := by
  have hlinks := linkField_configurationSlice_eq_of_slabBackground τ e' hbg t
  have hfields : bgs * linkField c =
      1 * linkField (c + configurationSlice τ e' r 1 t β₀) := by
    rw [one_mul]
    exact (mul_comm bgs (linkField c)).trans
      ((congrArg (fun f ↦ linkField c * f) hlinks).symm.trans
        (linkField_add c (configurationSlice τ e' r 1 t β₀)).symm)
  exact congrArg (fun f ↦ weightedHalfSlabMatrix (linkWeight w ρ ev) (siteWeight w ρ ev)
    (spatialBlock τ e' γ w ρ mass f)) hfields

/-- Flatness preserves the magnetic Gaussian in the same transport of the actual
half-slab matrix. The curvature character and boundary sector remain explicit. -/
theorem magneticWeight_slabMatrix_eq_add_configurationSlice
    (γ : Fin (n + 1) → Matrix spin spin ℂ) (w : Fin (n + 2) → ℝ)
    (ρ mass : ℝ) (ev : spin → ℝ)
    {bgs : CubicalCell Y (Fin n) 1 → Circle} {t₀ : T}
    {β₀ : Configuration (timeSteps τ e') r 1}
    (hflat : fieldStrength (timeSteps τ e') r 1 β₀ = 0)
    (hbg : linkField β₀ = slabBackground bgs t₀) (t : T)
    (b : CubicalCell Y (Fin n) 2 → ℝ) (c : Configuration e' r (0 + 1)) :
    magneticWeight e' r 0 b (slabMatrix τ e' γ w ρ mass ev bgs) c =
      magneticWeight e' r 0 b (slabMatrix τ e' γ w ρ mass ev 1)
        (c + configurationSlice τ e' r 1 t β₀) := by
  have hF : fieldStrength e' r 1 (configurationSlice τ e' r 1 t β₀) = 0 := by
    rw [fieldStrength_configurationSlice, hflat]
    rfl
  have hN := slabMatrix_eq_add_configurationSlice τ e' γ w ρ mass ev hbg t c
  funext i i'
  simp only [magneticWeight, map_add, hF, add_zero]
  exact congrArg (fun Z : Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2))
    (Finset (SlabIndex spin n Y ×ₗ Fin 2)) ℂ ↦
      (Real.exp (-(∑ σ, (fieldStrength e' r 1 c σ + b σ) ^ 2) / 4) : ℂ) * Z i i') hN

/-- Boundary phases transport the actual source half-slab matrix, with its spatial
background and both original crossing weights, by its Berezin boundary monomials. -/
theorem fockWeight_mul_slabMatrix_mul_conjTranspose
    (γ : Fin (n + 1) → Matrix spin spin ℂ) (w : Fin (n + 2) → ℝ)
    (ρ mass : ℝ) (ev : spin → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (d d' : SlabIndex spin n Y ×ₗ Fin 2 → ℂ) (c : Configuration e' r (0 + 1)) :
    fockWeight d * slabMatrix τ e' γ w ρ mass ev bgs c * (fockWeight d')ᴴ =
      fockWeight (fun m ↦ (√(linkWeight w ρ ev m) : ℂ)) *
        (Matrix.of fun I I' ↦ berezin (Pi.basisFun ℂ (SlabIndex spin n Y ×ₗ Fin 2))
          (((∏ m ∈ I, d m) • upMonomial I) *
            IsNilpotent.exp (gaussianForm
              (spatialBlock τ e' γ w ρ mass (bgs * linkField c))) *
            CliffordAlgebra.reverse ((star (∏ m ∈ I', d' m)) • loMonomial I'))) *
        fockWeight (fun m ↦ (√(siteWeight w ρ ev m) : ℂ)) :=
  fockWeight_mul_weightedSlabFermionMatrix_mul_conjTranspose d d'
    (linkWeight w ρ ev) (siteWeight w ρ ev) _

omit [Fintype spin] [DecidableEq spin] [DecidableEq Y] [Fintype Y] in
/-- A flat slab background has the same spatial configuration at every time.
The native phases-and-curvature injectivity theorem retains all flux information. -/
theorem configurationSlice_eq_of_flat_slabBackground (hr : r ≠ 0)
    {bgs : CubicalCell Y (Fin n) 1 → Circle} {t₀ : T}
    {β₀ : Configuration (timeSteps τ e') r 1}
    (hflat : fieldStrength (timeSteps τ e') r 1 β₀ = 0)
    (hbg : linkField β₀ = slabBackground bgs t₀) (s t : T) :
    configurationSlice τ e' r 1 s β₀ = configurationSlice τ e' r 1 t β₀ := by
  apply injective_phase_prod_fieldStrength hr
  refine Prod.ext ?_ ?_
  · funext b
    apply AddCircle.injective_toCircle hr
    exact (congrFun (linkField_configurationSlice_eq_of_slabBackground τ e' hbg s) b).trans
      (congrFun (linkField_configurationSlice_eq_of_slabBackground τ e' hbg t) b).symm
  · simp only [AddMonoidHom.prod_apply, fieldStrength_configurationSlice, hflat]
    rfl


open scoped Classical in
/-- The actual magnetic multiplier in every boundary sector is the translated multiplier
with trivial spatial background. Both uniform amplitude bounds are constructed, and the
identity holds at every time and for every real magnetic shift. -/
theorem exists_sliceMagneticOp_slabBackground_eq (hr : 0 < r)
    (γ : Fin (n + 1) → Matrix spin spin ℂ) (w : Fin (n + 2) → ℝ)
    (ρ mass : ℝ) (ev : spin → ℝ)
    {bgs : CubicalCell Y (Fin n) 1 → Circle} {t₀ : T}
    {β₀ : Configuration (timeSteps τ e') r 1}
    (hflat : fieldStrength (timeSteps τ e') r 1 β₀ = 0)
    (hbg : linkField β₀ = slabBackground bgs t₀)
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))] :
    let N : Configuration e' r (0 + 1) →
      Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2))
        (Finset (SlabIndex spin n Y ×ₗ Fin 2)) ℂ := slabMatrix τ e' γ w ρ mass ev bgs
    let N₀ : Configuration e' r (0 + 1) →
      Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2))
        (Finset (SlabIndex spin n Y ×ₗ Fin 2)) ℂ := slabMatrix τ e' γ w ρ mass ev 1
    ∃ (C C₀ : ℝ) (hN : ∀ i j, Measurable fun c ↦ N c i j)
      (hNC : ∀ c i j, ‖N c i j‖ ≤ C)
      (hN₀ : ∀ i j, Measurable fun c ↦ N₀ c i j)
      (hNC₀ : ∀ c i j, ‖N₀ c i j‖ ≤ C₀),
      ∀ (t : T) (b : CubicalCell Y (Fin n) 2 → ℝ),
      let η : Configuration e' r (0 + 1) := configurationSlice τ e' r (0 + 1) t β₀
      sliceMagneticOp (e := e') (N := N) (k := 0) hr b hN hNC =
        (sliceTranslation (e := e') (k := 0 + 1)
          (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr η).val ∘L
          sliceMagneticOp (e := e') (N := N₀) (k := 0) hr b hN₀ hNC₀ ∘L
          (sliceTranslation (e := e') (k := 0 + 1)
          (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr (-η)).val := by
  classical
  intro N N₀
  refine (exists_norm_slabMatrix_le τ e' (r := r) γ w ρ mass ev bgs).elim fun C hNC ↦ ?_
  refine (exists_norm_slabMatrix_le τ e' (r := r) γ w ρ mass ev 1).elim fun C₀ hNC₀ ↦ ?_
  have hN := measurable_slabMatrix_apply τ e' (r := r) γ w ρ mass ev bgs
  have hN₀ := measurable_slabMatrix_apply τ e' (r := r) γ w ρ mass ev 1
  refine ⟨C, C₀, hN, hNC, hN₀, hNC₀, fun t b ↦ ?_⟩
  intro η
  have := sigmaFinite_volume_configuration (e := e') (k := 0 + 1) hr
  let H := Lp ℂ 2 (sliceMeasure e' r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2)))
  let V : H →L[ℂ] H := (sliceTranslation (e := e') (k := 0 + 1) _ hr η).val
  let W : H →L[ℂ] H := (sliceTranslation (e := e') (k := 0 + 1) _ hr (-η)).val
  let M : H →L[ℂ] H := sliceMagneticOp (k := 0) hr b hN hNC
  let M₀ : H →L[ℂ] H := sliceMagneticOp (k := 0) hr b hN₀ hNC₀
  let m := fun c ↦ Matrix.of (magneticWeight e' r 0 b N₀ c)
  have hm := memLp_top_magneticWeight b hN₀ hNC₀
  have hfield (c) : Matrix.of (magneticWeight e' r 0 b N c) = m (c + η) :=
    congrArg Matrix.of
      (magneticWeight_slabMatrix_eq_add_configurationSlice τ e' γ w ρ mass ev hflat hbg t b c)
  have hmul : M = Lp.fibreMatrixMul volume (fun c ↦ m (c + η))
      (fun i j ↦ (hm i j).comp_measurePreserving (measurePreserving_add_right hr η)) :=
    Lp.fibreMatrixMul_congr _ _ (memLp_top_magneticWeight b hN hNC) _
      (fun i j ↦ ae_of_all _ fun c ↦ congrArg (fun Z ↦ Z i j) (hfield c))
  have hp := Lp.fibreMatrixMul_compMeasurePreserving (measurePreserving_add_right hr η) m hm
  change V ∘L M₀ = _ at hp
  have htransport : V ∘L M₀ = M ∘L V :=
    hp.trans (congrArg (fun Z : H →L[ℂ] H ↦ Z ∘L V) hmul.symm)
  have hVW : V ∘L W = 1 := by
    have hzero := congrArg
      (fun y : Configuration e' r (0 + 1) ↦
        (sliceTranslation (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr y).val)
      (add_neg_cancel η)
    have hone := congrArg Subtype.val
      (sliceTranslation_zero (e := e') (k := 0 + 1)
        (I := Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr)
    exact (sliceTranslation_comp hr η (-η)).trans (hzero.trans hone)
  have heq := congrArg (fun Z : H →L[ℂ] H ↦ Z ∘L W) htransport
  have hend : (M ∘L V) ∘L W = M :=
    (ContinuousLinearMap.comp_assoc M V W).trans
      ((congrArg (fun Z : H →L[ℂ] H ↦ M ∘L Z) hVW).trans (mul_one M))
  exact (heq.trans hend).symm.trans (ContinuousLinearMap.comp_assoc V M₀ W)



open scoped Classical in
/-- Both actual magnetic factors transport by one conjugation on the site-plane space.
This is the background step toward `QED3/QED3.tex` (31a47c5):3169–3184;
the complete Maxwell/Berezin identity remains owed in C10-MT. -/
theorem exists_sliceInsertionSandwich_slabBackground_eq (hr : 0 < r)
    (γ : Fin (n + 1) → Matrix spin spin ℂ) (w : Fin (n + 2) → ℝ)
    (ρ mass : ℝ) (ev : spin → ℝ)
    {bgs : CubicalCell Y (Fin n) 1 → Circle} {t₀ : T}
    {β₀ : Configuration (timeSteps τ e') r 1}
    (hflat : fieldStrength (timeSteps τ e') r 1 β₀ = 0)
    (hbg : linkField β₀ = slabBackground bgs t₀)
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))] :
    let N : Configuration e' r (0 + 1) →
      Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2))
        (Finset (SlabIndex spin n Y ×ₗ Fin 2)) ℂ := slabMatrix τ e' γ w ρ mass ev bgs
    let N₀ : Configuration e' r (0 + 1) →
      Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2))
        (Finset (SlabIndex spin n Y ×ₗ Fin 2)) ℂ := slabMatrix τ e' γ w ρ mass ev 1
    ∃ (C C₀ : ℝ) (hN : ∀ i j, Measurable fun c ↦ N c i j)
      (hNC : ∀ c i j, ‖N c i j‖ ≤ C)
      (hN₀ : ∀ i j, Measurable fun c ↦ N₀ c i j)
      (hNC₀ : ∀ c i j, ‖N₀ c i j‖ ≤ C₀),
      ∀ (t : T) (b b' : CubicalCell Y (Fin n) 2 → ℝ),
      let η : Configuration e' r (0 + 1) := configurationSlice τ e' r (0 + 1) t β₀
      let H := Lp ℂ 2 (sliceMeasure e' r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2)))
      ∀ (A : H →L[ℂ] H),
      sliceInsertionSandwich (e := e') (N := N) (k := 0) hr b b' hN hNC η A =
        (sliceTranslation (e := e') (k := 0 + 1)
          (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr η).val ∘L
          (sliceMagneticOpStar (e := e') (N := N₀) (k := 0) hr b' hN₀ hNC₀ ∘L A ∘L
            sliceMagneticOp (e := e') (N := N₀) (k := 0) hr b hN₀ hNC₀) ∘L
          (sliceTranslation (e := e') (k := 0 + 1)
            (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr (-η)).val := by
  classical
  intro N N₀
  refine (exists_sliceMagneticOp_slabBackground_eq τ e' hr γ w ρ mass ev hflat hbg).elim
    fun C hC ↦ hC.elim fun C₀ hC ↦ ?_
  refine hC.elim fun hN hC ↦ hC.elim fun hNC hC ↦ ?_
  refine hC.elim fun hN₀ hC ↦ hC.elim fun hNC₀ hmag ↦ ?_
  refine ⟨C, C₀, hN, hNC, hN₀, hNC₀, fun t b b' ↦ ?_⟩
  intro η H A
  let V : H →L[ℂ] H := (sliceTranslation _ hr η).val
  let W : H →L[ℂ] H := (sliceTranslation _ hr (-η)).val
  let Cg := Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) (sliceTranslation _ hr η)
  have hW : ContinuousLinearMap.adjoint V = W := adjoint_sliceTranslation hr η
  have hc (v : H →L[ℂ] H) : Cg v = V ∘L v ∘L W :=
    congrArg (fun Z : H →L[ℂ] H ↦ V ∘L v ∘L Z) hW
  have hm (b) : Cg (sliceMagneticOp (k := 0) hr b hN₀ hNC₀) =
      sliceMagneticOp (k := 0) hr b hN hNC :=
    (hc _).trans (hmag t b).symm
  have hs (b) : Cg (sliceMagneticOpStar (k := 0) hr b hN₀ hNC₀) =
      sliceMagneticOpStar (k := 0) hr b hN hNC :=
    (congrArg Cg (adjoint_sliceMagneticOp hr b hN₀ hNC₀).symm).trans
      ((map_star Cg _).trans
        ((congrArg star (hm b)).trans (adjoint_sliceMagneticOp hr b hN hNC)))
  have hprod := hc (sliceMagneticOpStar (k := 0) hr b' hN₀ hNC₀ ∘L A ∘L
    sliceMagneticOp (k := 0) hr b hN₀ hNC₀)
  simp only [← ContinuousLinearMap.mul_def, map_mul, hs, hm] at hprod
  exact (congrArg (fun Z : H →L[ℂ] H ↦
    sliceMagneticOpStar (k := 0) hr b' hN hNC ∘L Z ∘L
      sliceMagneticOp (k := 0) hr b hN hNC) (hc A).symm).trans hprod


open scoped Classical in
/-- Every source spatial boundary sector constructs a flat seam, its common spatial slice,
and the actual magnetic sandwich transport. No background configuration or amplitude bound
is assumed. This is a background instance for `QED3/QED3.tex` (31a47c5):3169–3184;
the integral identity remains owed in C10-MT. -/
theorem exists_flat_slabBackground_sandwich_eq
    {T spin : Type*} [AddCommGroup T] [DecidableEq T] [Fintype spin] [DecidableEq spin]
    (τ : T) (m : Fin 2 → ℕ) [∀ i, NeZero (m i)] {r : ℝ} (hr : 0 < r) (t₀ : T)
    (χ : Set.powersetCard (Fin 2) 1 → ℤ)
    (γ : Fin 3 → Matrix spin spin ℂ) (w : Fin 4 → ℝ) (ρ mass : ℝ) (ev : spin → ℝ)
    [MeasurableSpace (Finset (SlabIndex spin 2 (∀ i, ZMod (m i)) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin 2 (∀ i, ZMod (m i)) ×ₗ Fin 2))] :
    ∃ β₀ : Configuration (timeSteps τ (torusSteps m)) r 1,
      fieldStrength (timeSteps τ (torusSteps m)) r 1 β₀ = 0 ∧
      linkField β₀ = slabBackground (cubicBackground m χ) t₀ ∧
      (∀ s t, configurationSlice τ (torusSteps m) r 1 s β₀ =
        configurationSlice τ (torusSteps m) r 1 t β₀) ∧
    let N : Configuration (torusSteps m) r (0 + 1) →
      Matrix (Finset (SlabIndex spin 2 (∀ i, ZMod (m i)) ×ₗ Fin 2))
        (Finset (SlabIndex spin 2 (∀ i, ZMod (m i)) ×ₗ Fin 2)) ℂ :=
          slabMatrix τ (torusSteps m) γ w ρ mass ev (cubicBackground m χ)
    let N₀ : Configuration (torusSteps m) r (0 + 1) →
      Matrix (Finset (SlabIndex spin 2 (∀ i, ZMod (m i)) ×ₗ Fin 2))
        (Finset (SlabIndex spin 2 (∀ i, ZMod (m i)) ×ₗ Fin 2)) ℂ :=
          slabMatrix τ (torusSteps m) γ w ρ mass ev 1
    ∃ (C C₀ : ℝ) (hN : ∀ i j, Measurable fun c ↦ N c i j)
      (hNC : ∀ c i j, ‖N c i j‖ ≤ C)
      (hN₀ : ∀ i j, Measurable fun c ↦ N₀ c i j)
      (hNC₀ : ∀ c i j, ‖N₀ c i j‖ ≤ C₀),
      ∀ (t : T) (b b' : CubicalCell (∀ i, ZMod (m i)) (Fin 2) 2 → ℝ),
      let η : Configuration (torusSteps m) r (0 + 1) :=
        configurationSlice τ (torusSteps m) r (0 + 1) t β₀
      let H := Lp ℂ 2 (sliceMeasure (torusSteps m) r (0 + 1)
        (Finset (SlabIndex spin 2 (∀ i, ZMod (m i)) ×ₗ Fin 2)))
      ∀ (A : H →L[ℂ] H),
      sliceInsertionSandwich (e := (torusSteps m)) (N := N) (k := 0) hr b b' hN hNC η A =
        (sliceTranslation (e := (torusSteps m)) (k := 0 + 1)
          (Finset (SlabIndex spin 2 (∀ i, ZMod (m i)) ×ₗ Fin 2)) hr η).val ∘L
          (sliceMagneticOpStar (e := (torusSteps m)) (N := N₀) (k := 0) hr b' hN₀ hNC₀ ∘L A ∘L
            sliceMagneticOp (e := (torusSteps m)) (N := N₀) (k := 0) hr b hN₀ hNC₀) ∘L
          (sliceTranslation (e := (torusSteps m)) (k := 0 + 1)
            (Finset (SlabIndex spin 2 (∀ i, ZMod (m i)) ×ₗ Fin 2)) hr (-η)).val := by
  refine (exists_linkField_eq_slabBackground_cubicBackground τ m hr.ne' t₀ χ).imp
    fun β₀ hβ₀ ↦ ?_
  rcases hβ₀ with ⟨hflat, hbg⟩
  exact ⟨hflat, hbg,
    fun s t ↦ configurationSlice_eq_of_flat_slabBackground τ (torusSteps m)
      hr.ne' hflat hbg s t,
    exists_sliceInsertionSandwich_slabBackground_eq τ (torusSteps m)
      hr γ w ρ mass ev hflat hbg⟩

end AbelianGauge
