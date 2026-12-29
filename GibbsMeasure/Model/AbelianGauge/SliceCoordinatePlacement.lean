/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceCoordinateEstimate
public import GibbsMeasure.Model.AbelianGauge.SlicePlacement

/-!
# Slice estimates from geometric placements

The quotient crossing embeddings, disjoint link supports, flux plaquette and
slab support conditions of the analytic estimate are constructed from the native
placement of real cubes and the covering supports. The local Weyl operators may
be different at each placement. Identifying them with translates and reflections
of one source operator, and identifying the covering functional with the cyclic
representatives used here, remain separate P5 requirements.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm Complex
  BoundedContinuousFunction RandomField
open scoped ENNReal InnerProductSpace Kronecker Pointwise

namespace AbelianGauge
local notation "spin" => (Fin 2 ⊕ Fin 2)

variable
    {T α : Type*} [AddCommGroup T] [DecidableEq T] [Fintype T] [Fintype α]
    (τ : T) (m : Fin 2 → ℕ) [∀ i, NeZero (m i)] {r q : ℝ} [Fact (0 < r)]
    (hrq : r * q = 2 * Real.pi) (t₀ : T) {steps : ℕ}
    (e : Fin (steps + 2) ≃ T) (he : ∀ i, e (finRotate (steps + 2) i) + τ = e i)
    (χ : Set.powersetCard (Fin 2) 1 → ℤ)
    (w : Fin 4 → ℝ) (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last 3))
    (ρ mass : ℝ) (hρ : |ρ| ≤ 1)
    [LinearOrder (((T × (∀ i, ZMod (m i))) × SignedPerm (Fin 3)) × spin)]
    {J S : α → Type*} [∀ a, Fintype (J a)] [∀ a, Fintype (S a)]
    [∀ a, DecidableEq (S a)] [∀ a, LinearOrder (J a × Fin 2 × spin)]
    (s : α → ℤ) (primed : α → Prop) [DecidablePred primed]
    (c : ∀ a, J a ↪ SlabLabel 2 (Fin 2 → ℤ))
    (hc : ∀ a j, (c a j).2.1.right⁻¹ 0 = 0)
    (L : ∀ a, S a → (Fin 2 → ℤ) × Fin 2)
    (hL : ∀ a, Function.Injective fun σ ↦
      (linkEquiv (L a σ) : CubicalCell (Fin 2 → ℤ) (Fin 2) 1))
    (z : Fin 3 → ℝ) (radius : ℝ) (g : α → AffineSignedPerm (Fin 3))
    (hp : IsPlacement (timeHom τ (torusSteps m)).ker (cube z radius) g)
    (hs : ∀ a, |(s a : ℝ) - (g a • z) 0| ≤ radius)
    (hJ : ∀ a j, vertexEquiv (Fin.cons (s a) (c a j).1) ∈ cellsIn (g a • cube z radius) 0)
    (hS : ∀ a σ, linkEquiv (Fin.cons (s a) (L a σ).1, (L a σ).2.succ) ∈
      cellsIn (g a • cube z radius) 1)
    (x : ∀ a, Lp (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S a))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S a))))
    (hx : ∀ a, x a ∈ localWeylAlgebra 0 q
      (fun v : J a × Fin 2 × spin ↦ vertexEquiv (c a v.1).1) modeCharge
      (fun σ ↦ linkEquiv (L a σ)))
    (β : CubicalCell (T × (∀ i : Fin 2, ZMod (m i))) (Fin 3) 2 → ℝ)
    [MeasurableSpace (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2))]
    [MeasurableSingletonClass
      (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2))]
    [∀ j : Fin 3, MeasurableSpace (Finset
      {z : SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2 //
        (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = j})]
    [∀ j : Fin 3, MeasurableSingletonClass (Finset
      {z : SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2 //
        (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = j})]

include τ m hrq t₀ e he χ w hw0 hwl ρ mass hρ
  s primed c hc L hL z radius g hp hs hJ hS x hx β

/-- The analytic Pauli estimate with every torus embedding and support premise
constructed from a geometric placement. This is an ingredient for
`QED3.tex` (31a47c5):3084–3115, not the transport identity for the placed `G_X`. -/
theorem norm_integral_mixedTrace_pauli_boundary_of_placement_le :
    let timeOf := fun a ↦ s a • τ
    let yJ := fun a j ↦ (c a j).1
    let embedding := hp.embedsDisjointly.exists_spatial_slabLabel_embeddings s c
      (fun a j ↦ vertexEquiv_mem_cellsIn_iff.1 (hJ a j))
    let cl := embedding.choose
    let ev : spin → ℝ := Sum.elim
      (fun i ↦ if i = 0 then 1 else -1) (fun i ↦ if i = 0 then -1 else 1)
    let t' := fun time ↦ ((e.symm 0).val : ℤ) - (e.symm time).val
    let l := fun time ↦ (Finset.univ : Finset {a // timeOf a = time}).toList.map Subtype.val
    let t := fun a ↦ if primed a then (1 / 8 : ℝ) else 1 / 4
    let hr : 0 < r := Fact.out
    let εspin : spin → ℤˣ := fun σ ↦ if ev σ = 1 then 1 else -1
    let hq : q ≠ 0 := by
      intro h
      exact (mul_ne_zero two_ne_zero Real.pi_ne_zero) (hrq.symm.trans (by rw [h, mul_zero]))
    let background := exists_linkField_eq_slabBackground_cubicBackground
      (T := T) (n := 1) (r := r) τ m hr.ne' t₀ χ
    let β₀ : Configuration (timeSteps τ (torusSteps m)) r 1 := background.choose
    let ht : ∀ a, 0 < t a := by
      intro a
      dsimp [t]
      split_ifs <;> norm_num
    let family := exists_regularizedKernels_localWeylFamily
      (J := J) (S := S) (n := 2) (q := q) hq yJ L t ht x hx
    let kr := family.choose
    ‖∫ c : Configuration (timeSteps τ (torusSteps m)) r 1,
      (Real.exp (-(∑ σ, fieldStrength (timeSteps τ (torusSteps m)) r 1 c σ ^ 2) / 2) : ℂ) *
        Complex.exp ((∑ σ, β σ *
          fieldStrength (timeSteps τ (torusSteps m)) r 1 c σ : ℝ) * Complex.I) *
        berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm
          (chamberDirac (timeHom τ (torusSteps m))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ mass
            (slabBackground (cubicBackground m χ) t₀ * linkField c))) *
          (List.ofFn fun i ↦ ((l (e i)).map fun a ↦ liftRead (timeHom τ (torusSteps m))
            (latticeInsKernel (timeHom τ (torusSteps m)) (fun j ↦ lowerChamber (e i) (cl a j))
              (fun _ ↦ Fin.last 3)
              (hadamardUnitaryDouble : Matrix spin spin ℂ) εspin w ρ q
                (t' (e i)) (L a) (yJ a) (kr a))
                (c + β₀)).prod).prod)‖ ≤
      (2 : ℝ) ^ ((∑ a ∈ Finset.univ.filter primed, Fintype.card (S a) : ℕ) / 2 : ℝ) *
        (∏ a, ‖x a‖) *
          ∫ c, photonFermionWeight (r := r) (timeHom τ (torusSteps m)) pauli w ρ mass
            (slabBackground (cubicBackground m χ) t₀) c := by
  intro timeOf yJ embedding cl ev t' l t hr εspin hq background β₀ ht family kr
  let lo := fun a (i : Fin 2) ↦ 2 * ⌈(g a • z) i.succ - radius⌉ - 1
  let hi := fun a (i : Fin 2) ↦ 2 * ⌊(g a • z) i.succ + radius⌋ + 1
  have hemb : ∀ a j, cl a j =
      (Fintype.linearCombination ℤ (torusSteps m) (yJ a j), (c a j).2) :=
    embedding.choose_spec.1
  have hnormal : ∀ a j, (cl a j).2.1.right⁻¹ 0 = 0 := by
    intro a j
    exact (congrArg (fun c : SlabLabel 2 (∀ i, ZMod (m i)) ↦ c.2.1.right⁻¹ 0)
      (hemb a j)).trans (hc a j)
  have hcl : ∀ a j, (cl a j).1 =
      Fintype.linearCombination ℤ (torusSteps m) (yJ a j) :=
    fun a j ↦ congrArg Prod.fst (hemb a j)
  have hdcl : ∀ a b, timeOf a = timeOf b → a ≠ b → ∀ j k, cl a j ≠ cl b k :=
    embedding.choose_spec.2
  have hfull (a) (σ : S a) :
      (⟨Fin.cons (s a) (linkEquiv (L a σ)).site,
        succDirs (linkEquiv (L a σ)).dirs⟩ :
        CubicalCell (Fin 3 → ℤ) (Fin 3) 1) ∈ cellsIn (g a • cube z radius) 1 := by
    convert hS a σ using 1
    apply CubicalCell.ext rfl
    apply Subtype.ext
    simp
  have hquot : ∀ a, Function.Injective fun σ ↦ (linkEquiv
      (Fintype.linearCombination ℤ (torusSteps m) (L a σ).1, (L a σ).2) :
        CubicalCell (∀ i, ZMod (m i)) (Fin 2) 1) := by
    intro a σ υ hσυ
    exact hL a (hp.embedsDisjointly.eq_of_spatial_cell_map_eq
      (hfull a σ) (hfull a υ) rfl hσυ).2.2
  have hdL : ∀ a b, timeOf a = timeOf b → a ≠ b → ∀ σ υ,
      (linkEquiv (Fintype.linearCombination ℤ (torusSteps m) (L a σ).1, (L a σ).2) :
        CubicalCell (∀ i, ZMod (m i)) (Fin 2) 1) ≠
      linkEquiv (Fintype.linearCombination ℤ (torusSteps m) (L b υ).1, (L b υ).2) := by
    intro a b hab hne σ υ hσυ
    exact hne (hp.embedsDisjointly.eq_of_spatial_cell_map_eq
      (hfull a σ) (hfull b υ) hab hσυ).1
  have hfree : ∀ time, ∃ σ₀ : CubicalCell (∀ i, ZMod (m i)) (Fin 2) 2,
      ∀ a, timeOf a = time → ∀ σ ∈ boxCells coordFrame (lo a) (hi a) 2,
        (⟨Fintype.linearCombination ℤ (torusSteps m) σ.site, σ.dirs⟩ :
          CubicalCell (∀ i, ZMod (m i)) (Fin 2) 2) ≠ σ₀ := by
    obtain ⟨σ₀, hσ₀⟩ := hp.exists_free_spatial_boxCells_cube τ (torusSteps m) e he s hs
    exact fun _ ↦ ⟨σ₀, fun a _ ↦ hσ₀ a⟩
  have hlinks (a) (σ : S a) :
      linkEquiv (L a σ) ∈ boxCells coordFrame (lo a) (hi a) 1 := by
    have hmem := hfull a σ
    rw [smul_cube_eq] at hmem
    have hspace := (cons_mem_cellsIn_cube_iff.1 hmem).2
    rw [cellsIn_cube_eq_boxCells] at hspace
    exact hspace
  have hmodes (a) (j : J a) :
      vertexEquiv (yJ a j) ∈ boxCells coordFrame (lo a) (hi a) 0 := by
    have hpoint := vertexEquiv_mem_cellsIn_iff.1 (hJ a j)
    rw [smul_cube_eq] at hpoint
    have hmode : vertexEquiv (yJ a j) ∈ cellsIn (cube (Fin.tail (g a • z)) radius) 0 :=
      vertexEquiv_mem_cellsIn_iff.2 fun i ↦ hpoint i.succ
    rw [cellsIn_cube_eq_boxCells] at hmode
    exact hmode
  exact norm_integral_mixedTrace_pauli_boundary_le τ m hrq t₀ e he χ w hw0 hwl ρ mass hρ
    timeOf primed cl hnormal hdcl yJ hcl L hquot hdL lo hi hfree x hx β
    ⟨fun time a σ ↦ link_mem_slab_box_of_mem (hlinks a σ) (t' time),
      fun _ a j ↦ temporal_link_mem_boxCells_coordFrame_iff.2 (hmodes a j)⟩

end AbelianGauge
