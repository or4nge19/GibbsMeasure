/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceBoundaryTrace

/-!
# Cyclic traces on the slab crossing spaces

The existing crossing-mode subtypes and finite-subset occupations carry the
rectangular Gaussian transfers and the unchanged ordered cyclic trace. The magnetic
matrix and local insertion restrictions are constructed from the slab data.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain ContinuousLinearMap RandomField Matrix
  ExteriorAlgebra AffineSignedPerm
open scoped ENNReal InnerProductSpace

namespace AbelianGauge

/-- Cyclic compression for the actual slab matrix and local Weyl insertions on the
link-crossing modes. The Gaussian root transfers on the rectangular link/site
spaces are Hilbert–Schmidt, and the original ordered trace is unchanged. This
supplies the boundary-space step toward the source mixed trace, not its integral. -/
theorem exists_slab_boundary_cycle_trace
    {T Y spin α : Type*} [AddCommGroup T] [AddCommGroup Y]
    [DecidableEq T] [DecidableEq Y] [Fintype Y] [Fintype spin] [DecidableEq spin]
    {d n : ℕ} [DecidableEq (CubicalCell Y (Fin d) (0 + 1))]
    (τ : T) (e : Fin d → Y) {r q : ℝ} (hr : 0 < r)
    (γ : Fin (d + 1) → Matrix spin spin ℂ) (w : Fin (d + 2) → ℝ)
    (ρ mass : ℝ) (ev : spin → ℝ) (hev : ∀ σ, ev σ ^ 2 = 1)
    (bgs : CubicalCell Y (Fin d) 1 → Circle)
    [MeasurableSpace (Finset (SlabIndex spin d Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin d Y ×ₗ Fin 2))]
    [∀ j : Fin (d + 1), MeasurableSpace (Finset {z : SlabIndex spin d Y ×ₗ Fin 2 //
      (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = j})]
    [∀ j : Fin (d + 1), MeasurableSingletonClass (Finset {z : SlabIndex spin d Y ×ₗ Fin 2 //
      (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = j})]
    (J S : α → Type*) [∀ a, Fintype (J a)] [∀ a, Fintype (S a)]
    [∀ a, LinearOrder (J a × Fin 2 × spin)]
    (φ : (Fin d → ℤ) → Y) (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (s : ∀ a, S a → CubicalCell (Fin d → ℤ) (Fin d) (0 + 1))
    (hs : ∀ a, Function.Injective fun σ ↦
      (⟨φ (s a σ).site, (s a σ).dirs⟩ : CubicalCell Y (Fin d) (0 + 1)))
    (hrq : r * q = 2 * Real.pi) (cl : ∀ a, J a ↪ SlabLabel d Y)
    (hc : ∀ a j, (cl a j).2.1.right⁻¹ 0 = 0)
    (site : ∀ a, J a × Fin 2 × spin → CubicalCell (Fin d → ℤ) (Fin d) 0)
    (charge : ∀ a, J a × Fin 2 × spin → ℤ)
    (x : ∀ a, Lp (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S a))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S a))))
    (hx : ∀ a, x a ∈ localWeylAlgebra 0 q (site a) (charge a) (s a))
    (l : Fin (n + 2) → List α)
    (δ : Fin (n + 2) → ∀ a, EuclideanSpace ℝ (S a))
    (mask : Fin (n + 2) → Finset (CubicalCell Y (Fin d) (0 + 1)))
    (βE : Fin (n + 2) → CubicalCell Y (Fin d) (0 + 1) → ℝ)
    (βM : Fin (n + 2) → CubicalCell Y (Fin d) (0 + 1 + 1) →₀ ℝ)
    {η θ ν : Type*}
    (vI : HilbertBasis η ℂ (Lp ℂ 2 (sliceMeasure e r (0 + 1)
      (Finset (SlabIndex spin d Y ×ₗ Fin 2)))))
    (vL : HilbertBasis θ ℂ (Lp ℂ 2 (sliceMeasure e r (0 + 1)
      (Finset {z : SlabIndex spin d Y ×ₗ Fin 2 //
        (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = 0}))))
    (vS : HilbertBasis ν ℂ (Lp ℂ 2 (sliceMeasure e r (0 + 1)
      (Finset {z : SlabIndex spin d Y ×ₗ Fin 2 //
        (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = Fin.last d})))) :
    let Modes := SlabIndex spin d Y ×ₗ Fin 2
    let PL := fun z : Modes ↦ (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = 0
    let PS := fun z : Modes ↦ (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = Fin.last d
    let I := Finset Modes
    let JL := Finset {z // PL z}
    let JS := Finset {z // PS z}
    let embL := slabBoundaryOccupationEmbedding (s := spin) (Y := Y) (0 : Fin (d + 1))
    let embS := slabBoundaryOccupationEmbedding (s := spin) (Y := Y) (Fin.last d)
    let emb := fun a ↦ Function.Embedding.codRestrict {z | PL z}
      (revLinkModeEmb (s := spin) (cl a)) (revLinkModeEmb_mem_link_boundary (cl a) (hc a))
    let phase := fun z : Modes ↦ Complex.I * (ev (slabLabel (ofLex z).1).2 : ℂ)
    let N := fun c : Configuration e r (0 + 1) ↦
      (ExteriorAlgebra.fockWeight phase)ᴴ * slabMatrix τ e γ w ρ mass ev bgs c
    let C := (exists_norm_slabMatrix_le (r := r) τ e γ w ρ mass ev bgs).choose
    ∃ (hN : ∀ i j, Measurable fun c ↦ N c i j) (hNC : ∀ c i j, ‖N c i j‖ ≤ C),
    let HI := ↥(Lp ℂ 2 (sliceMeasure e r (0 + 1) I))
    let HL := ↥(Lp ℂ 2 (sliceMeasure e r (0 + 1) JL))
    let HS := ↥(Lp ℂ 2 (sliceMeasure e r (0 + 1) JS))
    let A := fun j ↦ ((l j).map fun a ↦ sliceRealisation (k := 0) e Modes hr φ (s a)
      (revLinkModeEmb (s := spin) (cl a)) q
      (Lp.weyl (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin))) (δ j a) * x a *
        Lp.weyl (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin))) (-δ j a))).prod
    let a := fun j ↦ ((l j).map fun a ↦ sliceRealisation (k := 0) e {z // PL z} hr φ (s a)
      (emb a) q (Lp.weyl (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin))) (δ j a) * x a *
        Lp.weyl (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin))) (-δ j a))).prod
    let B := fun j ↦ Matrix.diagonal fun b ↦ if b ∈ mask j then (1 / 4 : ℝ) else 1 / 2
    let ξ := fun j ↦ WithLp.toLp 2 fun b ↦ -(2 * Real.pi)⁻¹ * βE j b
    let rootAll : Fin (n + 2) → HI →L[ℂ] HI := fun j ↦
      sliceGaussianRoot hr (B j) (ξ j) (slabCharge spin)
    let rootLink : Fin (n + 2) → HL →L[ℂ] HL := fun j ↦
      sliceGaussianRoot hr (B j) (ξ j) (slabCharge spin ∘ embL)
    let MI : HI →L[ℂ] HI := sliceMagneticOp hr 0 hN hNC
    let ML : HS →L[ℂ] HL := sliceMagneticOp hr 0
      (fun i j ↦ hN (embL i) (embS j)) (fun c i j ↦ hNC c (embL i) (embS j))
    let UI := fun j : Fin (n + 2) ↦ Lp.mulOfMemLpTop 2 (sliceMeasure e r (0 + 1) I)
      (fun p ↦ char (βM j) (fieldStrength e r (0 + 1) p.1))
      (memLp_top_char_fieldStrength (βM j) _)
    let US := fun j : Fin (n + 2) ↦ Lp.mulOfMemLpTop 2 (sliceMeasure e r (0 + 1) JS)
      (fun p ↦ char (βM j) (fieldStrength e r (0 + 1) p.1))
      (memLp_top_char_fieldStrength (βM j) _)
    let WI : Fin (n + 2) → HI →L[ℂ] HI := fun j ↦
      rootAll j ∘L A j ∘L rootAll j ∘L MI ∘L UI j ∘L adjoint MI
    let WL : Fin (n + 2) → HL →L[ℂ] HL := fun j ↦
      rootLink j ∘L a j ∘L rootLink j ∘L ML ∘L US j ∘L adjoint ML
    (∀ j, ∑' i, ‖(rootLink j ∘L ML) (vS i)‖ₑ ^ 2 ≠ ∞) ∧
      (∀ j, ∑' i, ‖WL j (vL i)‖ₑ ^ 2 ≠ ∞) ∧
      (∑' i, ⟪vI i, (List.ofFn WI).prod (vI i)⟫_ℂ) =
        ∑' i, ⟪vL i, (List.ofFn WL).prod (vL i)⟫_ℂ := by
  intro Modes PL PS I JL JS embL embS emb phase N C
  have hex := exists_slabMatrix_boundary_magneticOp τ e γ w ρ mass ev bgs hr phase
    (fun _ ↦ crossingPhase_mem_unitary hev _)
  refine hex.elim fun hN hex ↦ hex.elim fun hNC _ ↦ ?_
  refine ⟨hN, hNC, ?_⟩
  intro HI HL HS A a B ξ rootAll rootLink MI ML UI US WI WL
  have hB (j) : (B j).PosDef := Matrix.posDef_diagonal_iff.2 fun b ↦ by
    split_ifs <;> norm_num
  have hA (j) : A j ∘L Lp.fibreEmbedding embL = Lp.fibreEmbedding embL ∘L a j :=
    list_prod_sliceRealisation_conj_comp_boundary J S hr hφ s hs hrq cl hc site charge x hx
      (δ j) (l j)
  exact tsum_inner_gaussian_boundary_cycle (k := 0) hr embL embS (slabCharge spin)
    B hB ξ 0 hN hNC
    (fun c i j hi ↦ fockWeight_slabMatrix_eq_zero_of_not_mem_link_boundary
      τ e γ w ρ mass ev bgs c phase i j hi)
    (fun c i j hj ↦ fockWeight_slabMatrix_eq_zero_of_not_mem_site_boundary
      τ e γ w ρ mass ev bgs c phase i j hj)
    βM A a hA vI vL vS

end AbelianGauge
