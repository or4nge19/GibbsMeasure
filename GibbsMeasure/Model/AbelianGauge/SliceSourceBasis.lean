/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceBoundaryBasis
public import GibbsMeasure.Model.AbelianGauge.SliceMagneticBasis

/-!
# Crossing bases for the source insertion product

The actual slab matrix and the original local Weyl operators are transported together
through both magnetic factors and the entire ordered product. The construction retains
every spatial background and slice translate. The printed trace displays remain C10-MT.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm
  BoundedContinuousFunction

namespace AbelianGauge

/-- The actual half-slab matrix and the ordered original local operators admit the same
crossing basis conversion. Both magnetic factors and every background translate remain. -/
theorem exists_sliceInsertionSandwich_slabMatrix_crossing_prod
    {T Y spin α : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T]
    [DecidableEq Y] [Fintype Y] [Fintype spin] [DecidableEq spin]
    {n : ℕ} {J S : α → Type*} [∀ i, Fintype (J i)] [∀ i, Fintype (S i)]
    [∀ i, LinearOrder (J i × Fin 2 × spin)]
    (τ : T) (e' : Fin n → Y) {r q : ℝ} (hr : 0 < r) (hrq : r * q = 2 * Real.pi)
    (γ : Fin (n + 1) → Matrix spin spin ℂ) (w : Fin (n + 2) → ℝ)
    (ρ mass : ℝ) (ev : spin → ℝ) (hev : ∀ σ, ev σ ^ 2 = 1)
    (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (cl : ∀ i, J i ↪ SlabLabel n Y) (yJ : ∀ i, J i → Fin n → ℤ)
    (L : ∀ i, S i → (Fin n → ℤ) × Fin n)
    (hL : ∀ i, Function.Injective fun σ ↦ (linkEquiv
      (Fintype.linearCombination ℤ e' (L i σ).1, (L i σ).2) : CubicalCell Y (Fin n) 1))
    (x : ∀ i, Lp (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S i))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S i))))
    (hx : ∀ i, x i ∈ localWeylAlgebra 0 q
      (fun m : J i × Fin 2 × spin ↦ vertexEquiv (yJ i m.1)) modeCharge
      (fun σ ↦ linkEquiv (L i σ))) (l : List α)
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))] :
    let N := slabMatrix τ e' γ w ρ mass ev bgs
    let d := fun m : SlabIndex spin n Y ×ₗ Fin 2 ↦
      Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ)
    let N' := fun c : Configuration e' r (0 + 1) ↦ (fockWeight d)ᴴ * N c
    let hN := measurable_slabMatrix_apply τ e' γ w ρ mass ev bgs
    ∃ (C : ℝ) (hNC : ∀ c i j, ‖N c i j‖ ≤ C)
      (hN' : ∀ i j, Measurable fun c ↦ N' c i j)
      (hNC' : ∀ c i j, ‖N' c i j‖ ≤ C),
      ∀ (β : ∀ i, EuclideanSpace ℝ (S i))
        (η : Configuration e' r (0 + 1)) (b b' : CubicalCell Y (Fin n) 2 → ℝ),
      let U := fun i ↦ Lp.fourierMultiplierStarAlgHom
        (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin)))
        (const (EuclideanSpace ℝ (S i)) (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (fockWeight fun m : J i × Fin 2 × spin ↦ Complex.I * (ev m.2.2 : ℂ))))
      let R := fun i (z : Lp (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin))) 2
          (volume : Measure (EuclideanSpace ℝ (S i))) →L[ℂ]
        Lp (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin))) 2
          (volume : Measure (EuclideanSpace ℝ (S i)))) ↦
        sliceRealisation (k := 0) e' (SlabIndex spin n Y ×ₗ Fin 2) hr
        (Fintype.linearCombination ℤ e') (fun σ ↦ linkEquiv (L i σ))
        (revLinkModeEmb (cl i)) q
          (Lp.weyl (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin))) (β i) * z *
            Lp.weyl (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin))) (-β i))
      sliceInsertionSandwich (k := 0) hr b b' hN hNC η
          (l.map fun i ↦ R i (U i * x i * star (U i))).prod =
        sliceInsertionSandwich (k := 0) hr b b' hN' hNC' η
          (l.map fun i ↦ R i (x i)).prod := by
  intro N d N' hN
  have hd : ∀ m, d m ∈ unitary ℂ := fun m ↦ crossingPhase_mem_unitary hev _
  have hφ (v : Fin n → ℤ) (i : Fin n) :
      Fintype.linearCombination ℤ e' (v + Pi.single i 1) =
        Fintype.linearCombination ℤ e' v + e' i := by simp [map_add]
  have heq (i : α) : d ∘ revLinkModeEmb (cl i) =
      fun m : J i × Fin 2 × spin ↦ Complex.I * (ev m.2.2 : ℂ) := by
    funext m
    simp only [Function.comp_apply, d, revLinkModeEmb, Function.Embedding.coeFn_mk,
      ofLex_toLex, Equiv.apply_symm_apply]
  refine (exists_norm_slabMatrix_le (r := r) τ e' γ w ρ mass ev bgs).elim fun C hNC ↦ ?_
  obtain ⟨hN', hNC', hsand⟩ := exists_sliceInsertionSandwich_conj_fockWeight
    (k := 0) hr hN hNC d hd
  refine ⟨C, hNC, hN', hNC', fun β η b b' ↦ ?_⟩
  intro U R
  have hp := list_prod_sliceRealisation_conj_global_fockWeight (k := 0) hr
    (Fintype.linearCombination ℤ e') hφ hrq (fun i σ ↦ linkEquiv (L i σ)) hL
    (fun i ↦ revLinkModeEmb (cl i))
    (fun i m ↦ vertexEquiv (yJ i m.1)) (fun _ ↦ modeCharge) d hd x hx β l
  simp only [heq] at hp
  exact (congrArg (sliceInsertionSandwich (k := 0) hr b b' hN hNC η) hp).trans
    (hsand b b' η (l.map fun i ↦ R i (x i)).prod)

end AbelianGauge
