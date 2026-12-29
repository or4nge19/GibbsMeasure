/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Algebra.Group.Fin.Rotate
public import GibbsMeasure.Model.AbelianGauge.SliceRegularizedFamily
public import GibbsMeasure.Model.AbelianGauge.SliceDisjointIntegral
public import GibbsMeasure.Model.AbelianGauge.SliceInsertionSector

/-!
# The mixed insertion integral as a transfer trace

The cyclic chart constructs the time coordinates. One Gaussian presentation is chosen
for the whole local Weyl family. Each cell outside the insertion supports constructs
its sector lift.
The resulting transfer trace retains every configuration sector and the lower magnetic
character. This is an integral endpoint for the reduction of
`QED3/QED3.tex` (31a47c5):3169–3184; the operator identification remains C10-MT.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm Complex
  BoundedContinuousFunction RandomField
open scoped ENNReal InnerProductSpace

namespace AbelianGauge

variable
    {T spin α : Type*} [AddCommGroup T] [DecidableEq T] [Fintype T]
    [Fintype spin] [DecidableEq spin] [Fintype α]
    (τ : T) (m : Fin 2 → ℕ) [∀ i, NeZero (m i)] {r q : ℝ} [Fact (0 < r)]
    (hrq : r * q = 2 * Real.pi) (t₀ : T) {steps : ℕ}
    (e : Fin (steps + 2) ≃ T) (he : ∀ i, e (finRotate (steps + 2) i) + τ = e i)
    (χ : Set.powersetCard (Fin 2) 1 → ℤ)
    (γ : Fin 3 → Matrix spin spin ℂ) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (w : Fin 4 → ℝ) (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last 3))
    (ρ mass : ℝ) (hρ : |ρ| ≤ 1) (ev : spin → ℝ)
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    [LinearOrder (((T × (∀ i, ZMod (m i))) × SignedPerm (Fin 3)) × spin)]
    {J S : α → Type*} [∀ a, Fintype (J a)] [∀ a, Fintype (S a)]
    [∀ a, DecidableEq (S a)]
    [∀ a, LinearOrder (J a × Fin 2 × spin)]
    (timeOf : α → T) (primed : α → Prop) [DecidablePred primed]
    (cl : ∀ a, J a ↪ SlabLabel 2 (∀ i : Fin 2, ZMod (m i)))
    (hc : ∀ a j, (cl a j).2.1.right⁻¹ 0 = 0)
    (hdcl : ∀ a b, timeOf a = timeOf b → a ≠ b → ∀ x y, cl a x ≠ cl b y)
    (yJ : ∀ a, J a → Fin 2 → ℤ)
    (hcl : ∀ a j, (cl a j).1 = Fintype.linearCombination ℤ (torusSteps m) (yJ a j))
    (L : ∀ a, S a → (Fin 2 → ℤ) × Fin 2)
    (hL : ∀ a, Function.Injective fun σ ↦ (linkEquiv
      (Fintype.linearCombination ℤ (torusSteps m) (L a σ).1, (L a σ).2) :
        CubicalCell (∀ i : Fin 2, ZMod (m i)) (Fin 2) 1))
    (hdL : ∀ a b, timeOf a = timeOf b → a ≠ b → ∀ σ υ,
      (linkEquiv (Fintype.linearCombination ℤ (torusSteps m) (L a σ).1, (L a σ).2) :
        CubicalCell (∀ i : Fin 2, ZMod (m i)) (Fin 2) 1) ≠
      linkEquiv (Fintype.linearCombination ℤ (torusSteps m) (L b υ).1, (L b υ).2))
    (lo hi : α → Fin 2 → ℤ)
    (hfree : ∀ time, ∃ σ₀ : CubicalCell (∀ i, ZMod (m i)) (Fin 2) 2,
      ∀ a, timeOf a = time → ∀ σ ∈ boxCells coordFrame (lo a) (hi a) 2,
        (⟨Fintype.linearCombination ℤ (torusSteps m) σ.site, σ.dirs⟩ :
          CubicalCell (∀ i, ZMod (m i)) (Fin 2) 2) ≠ σ₀)
    (x : ∀ a, Lp (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S a))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S a))))
    (hx : ∀ a, x a ∈ localWeylAlgebra 0 q
      (fun v : J a × Fin 2 × spin ↦ vertexEquiv (yJ a v.1)) modeCharge
      (fun σ ↦ linkEquiv (L a σ)))
    (β : CubicalCell (T × (∀ i : Fin 2, ZMod (m i))) (Fin 3) 2 → ℝ)
    [MeasurableSpace (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2))]
    [MeasurableSingletonClass
      (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2))]
    {κ : Type*} [Countable κ] (v : HilbertBasis κ ℂ (Lp ℂ 2
      (sliceMeasure (torusSteps m) r (0 + 1)
        (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2)))))

include τ m hrq t₀ e he χ γ hγ hγγ w hw0 hwl ρ mass hρ ev hγ0 hev
  timeOf primed cl hc hdcl yJ hcl L hL hdL lo hi hfree x hx β v

/-- The actual Maxwell/Berezin integral equals the trace of its constructed transfers.
The regularized kernels, time coordinates and sector lifts are constructed from the
local Weyl elements and cyclic chart. This is an endpoint of the C10-MT reduction,
not the printed square-root operator identity. -/
theorem integral_mixedTrace_eq_transferTrace :
    let t' := fun time ↦ ((e.symm 0).val : ℤ) - (e.symm time).val
    let Y := ∀ i : Fin 2, ZMod (m i)
    let l := fun time ↦ (Finset.univ : Finset {a // timeOf a = time}).toList.map Subtype.val
    let t := fun a ↦ if primed a then (1 / 8 : ℝ) else 1 / 4
    let Nbg : Configuration (torusSteps m) r (0 + 1) →
        Matrix (Finset (SlabIndex spin 2 Y ×ₗ Fin 2))
          (Finset (SlabIndex spin 2 Y ×ₗ Fin 2)) ℂ :=
      slabMatrix τ (torusSteps m) γ w ρ mass ev (cubicBackground m χ)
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
    let H := ↥(Lp ℂ 2 (sliceMeasure (torusSteps m) r (0 + 1)
      (Finset (SlabIndex spin 2 Y ×ₗ Fin 2))))
    let Op := H →L[ℂ] H
    let σ₀ := fun time ↦ Classical.choose (hfree time)
    let sec := fun a ↦ cellSection m (by simp : Fintype.card (Fin 2) = 1 + 1) (σ₀ (timeOf a))
    let hsec := fun a ↦ periods_cellSection (by simp : Fintype.card (Fin 2) = 1 + 1)
      (σ₀ (timeOf a))
    let Ā := fun time a c ↦ sectorRep r (sec a) (hsec a)
      (c + configurationSlice τ (torusSteps m) r (0 + 1) time β₀)
    let h := fun time (p : Configuration (torusSteps m) r (0 + 1) ×
        (CubicalCell Y (Fin 2) 0 → ℝ))
        (i i' : Finset (SlabIndex spin 2 Y ×ₗ Fin 2))
        (E : CubicalCell Y (Fin 2) (0 + 1) → ℝ) ↦
      (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) *
        cexp ((∑ σ, temporalSlice time β σ * E σ : ℝ) * I) *
        (((l time).map fun a ↦ insStepMatrix (r := r) (torusSteps m) spin ev
          (cl a) (L a) (kr a) (Ā time a p.1)
          (fun z ↦ (AddCircle.equivIco r 0 ((p.2 z : AddCircle r) +
            temporalPhase τ (torusSteps m) r time β₀ z) : ℝ)) 0 E).prod *
            fockWeight (slabModePhase spin fun z ↦ (p.2 z : AddCircle r))) i i'
    let Ψ := fun time z ξ z' ↦ Matrix.of fun i i' ↦
      cfibreDensity (torusSteps m) r (0 + 1) (h time (z, ξ) i i')
        (z' - z - realShift (torusSteps m) r (0 + 1) (coboundary (torusSteps m) 0 ξ))
    let ν := Measure.pi fun _ : CubicalCell Y (Fin 2) 0 ↦ boxMeasure₁ r
    let Dchar : T → Op := fun time ↦ transferOp
      (Z := Configuration (torusSteps m) r (0 + 1)) ν volume
      (sliceInsIntegrand (torusSteps m) r Nbg 0 0 fun z ξ z' ↦
        cexp ((∑ σ, spatialSlice time β σ *
          fieldStrength (torusSteps m) r (0 + 1) z σ : ℝ) * I) • Ψ time z ξ z')
    (∀ time a σ,
        let low := Fin.cons (2 * t' time - 1) (lo a)
        let high := Fin.cons (2 * t' time + 3) (hi a)
        linkEquiv (Fin.cons (t' time + 1) (L a σ).1, (L a σ).2.succ) ∈
          boxCells coordFrame low high 1 ∧
      linkEquiv (Fin.cons (t' time) (L a σ).1, (L a σ).2.succ) ∈
          boxCells coordFrame low high 1 ∧
      linkEquiv (Fin.cons (t' time) (L a σ).1, 0) ∈ boxCells coordFrame low high 1 ∧
      linkEquiv (Fin.cons (t' time) ((L a σ).1 + Pi.single (L a σ).2 1), 0) ∈
          boxCells coordFrame low high 1) →
      (∀ time a j, linkEquiv (Fin.cons (t' time) (yJ a j), 0) ∈
      boxCells coordFrame (Fin.cons (2 * t' time - 1) (lo a))
        (Fin.cons (2 * t' time + 3) (hi a)) 1) →
    ∫ c : Configuration (timeSteps τ (torusSteps m)) r 1,
      (Real.exp (-(∑ σ, fieldStrength (timeSteps τ (torusSteps m)) r 1 c σ ^ 2) / 2) : ℂ) *
        Complex.exp ((∑ σ, β σ *
          fieldStrength (timeSteps τ (torusSteps m)) r 1 c σ : ℝ) * Complex.I) *
        berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm
          (chamberDirac (timeHom τ (torusSteps m)) γ w ρ mass
            (slabBackground (cubicBackground m χ) t₀ * linkField c))) *
          (List.ofFn fun i ↦ ((l (e i)).map fun a ↦ liftRead (timeHom τ (torusSteps m))
            (latticeInsKernel (timeHom τ (torusSteps m)) (fun j ↦ lowerChamber (e i) (cl a j))
              (fun _ ↦ Fin.last 3) 1 εspin w ρ q (t' (e i)) (L a) (yJ a) (kr a))
                (c + β₀)).prod).prod) =
      ∑' j, ⟪v j, (List.ofFn fun i ↦ Dchar (e i)).prod (v j)⟫_ℂ
 := by
  intro t' Y l t Nbg hr εspin hq background β₀ ht family kr H Op
    σ₀ sec hsec Ā h Ψ ν Dchar hS hJ
  let φ := Fintype.linearCombination ℤ (torusSteps m)
  let links := fun a σ ↦ (linkEquiv (φ (L a σ).1, (L a σ).2) :
    CubicalCell Y (Fin 2) (0 + 1))
  have ht' : ∀ time, t' time • τ = time := Equiv.zsmul_coordinates_of_finRotate e he
  let bounds := family.choose_spec.2
  let C := bounds.choose
  let ε := bounds.choose_spec.choose
  have hε := bounds.choose_spec.choose_spec.1
  have hkb := bounds.choose_spec.choose_spec.2.1
  have hkm := bounds.choose_spec.choose_spec.2.2.1
  have hparity := bounds.choose_spec.choose_spec.2.2.2.1
  have hcov := bounds.choose_spec.choose_spec.2.2.2.2
  have hflat : fieldStrength (timeSteps τ (torusSteps m)) r 1 β₀ = 0 :=
    background.choose_spec.1
  have hbg : linkField β₀ = slabBackground (cubicBackground m χ) t₀ :=
    background.choose_spec.2
  have hεspin : ∀ σ, ((εspin σ : ℤ) : ℝ) = ev σ := by
    intro σ
    rcases hev σ with h | h <;> norm_num [εspin, h]
  let Hlocal := fun (_ : T) a ↦
    (fun σ : CubicalCell (Fin 2 → ℤ) (Fin 2) 2 ↦
      (⟨φ σ.site, σ.dirs⟩ : CubicalCell Y (Fin 2) 2)) ''
        (boxCells coordFrame (lo a) (hi a) 2 : Set _)
  have hfreea (time : T) (a : α) : σ₀ (timeOf a) ∉ Hlocal time a := by
    rintro ⟨σ, hσ, heq⟩
    exact Classical.choose_spec (hfree (timeOf a)) a rfl σ hσ heq
  have hlift (time : T) (a : α) :=
    sectorRep_cellSection_add_configurationSlice_isLift hr.ne' hflat time
      (σ₀ (timeOf a)) (hfreea time a)
  have hdcl' (time : T) : (l time).Pairwise fun a b ↦ ∀ x y, cl a x ≠ cl b y := by
    dsimp [l]
    apply List.pairwise_map.2
    exact (Finset.nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab ↦
      hdcl a.val b.val (a.property.trans b.property.symm) (fun h ↦ hab (Subtype.ext h))
  have hdL' (time : T) : (l time).Pairwise fun a b ↦ ∀ σ υ, links a σ ≠ links b υ := by
    dsimp [l]
    apply List.pairwise_map.2
    exact (Finset.nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab ↦
      hdL a.val b.val (a.property.trans b.property.symm) (fun h ↦ hab (Subtype.ext h))
  have hlo' (time : T) (a : α) :
      (Fin.cons (2 * t' time - 1) (lo a) : Fin 3 → ℤ) 0 = 2 * t' time - 1 := rfl
  have hhi' (time : T) (a : α) :
      (Fin.cons (2 * t' time + 3) (hi a) : Fin 3 → ℤ) 0 = 2 * t' time + 3 := rfl
  have hH' (time : T) (a : α) (σ : CubicalCell (Fin 2 → ℤ) (Fin 2) 2)
      (hσ : σ ∈ boxCells coordFrame
        (fun i ↦ (Fin.cons (2 * t' time - 1) (lo a) : Fin 3 → ℤ) i.succ)
        (fun i ↦ (Fin.cons (2 * t' time + 3) (hi a) : Fin 3 → ℤ) i.succ) 2) :
      (⟨φ σ.site, σ.dirs⟩ : CubicalCell Y (Fin 2) 2) ∈ Hlocal time a := by
    have hσ' : σ ∈ boxCells coordFrame (lo a) (hi a) 2 := by
      simpa only [Fin.cons_succ] using hσ
    exact ⟨σ, hσ', rfl⟩
  with_reducible_and_instances
    have endpoint := integral_exp_mul_berezin_list_prod_liftRead_eq_trace τ (torusSteps m)
      e he hγ hγγ hγ0 hev hw0 hwl hρ mass (cubicBackground m χ) t₀ hrq hεspin
      (β₀ := β₀) hflat hbg
      l cl hc hdcl' yJ hcl L hL hdL' kr hparity hcov hkm hε hkb t' ht'
      (lo := fun time a ↦ Fin.cons (2 * t' time - 1) (lo a))
      (hi := fun time a ↦ Fin.cons (2 * t' time + 3) (hi a))
      hlo' hhi' (H := Hlocal) hH' hS hJ
      (Ā := Ā) (fun time a ↦ (hlift time a).1) (fun time a ↦ (hlift time a).2.1)
      (fun time a ↦ (hlift time a).2.2) β v
  with_reducible_and_instances
    exact endpoint

end AbelianGauge
