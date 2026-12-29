/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceHeatOperator
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Data.List.NodupEquivFin

/-!
# Finite normal forms in whole slice transfer operators

Finite local sums expand inside the ordered product before its single periodisation.
Strict Gaussian bounds justify each periodised sum and temporal integral. Separate
local lifts, crossing matrices and both magnetic multipliers are retained. The complete
source trace and the crossing-basis identification remain owed in C10-MT.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm Complex
open scoped RealInnerProductSpace ENNReal

universe u

namespace AbelianGauge

open scoped Classical in
/-- The once-periodised ordered product preserves finite local normal forms. Every tuple
is absolutely summable by the strict local Gaussian bounds; the temporal phase occurs once. -/
theorem cfibreDensity_exp_mul_list_prod_insStepMatrix_sum
    {n : ℕ} {Y spin α : Type*} [AddCommGroup Y] [Fintype Y]
    [Fintype spin] [Fintype α] {e' : Fin n → Y} {r : ℝ}
    {J S κ : α → Type*} [∀ j, Fintype (J j)] [∀ j, Fintype (S j)]
    [∀ j, Fintype (κ j)] [∀ j, LinearOrder (J j × Fin 2 × spin)]
    (hr : 0 < r) {ev : spin → ℝ} (hev : ∀ σ, |ev σ| ≤ 1)
    (l : List α) (hl : l.Perm Finset.univ.toList)
    (cl : ∀ j, J j ↪ SlabLabel n Y) (L : ∀ j, S j → (Fin n → ℤ) × Fin n)
    (hL : ∀ j, Function.Injective fun σ ↦
      (linkEquiv (Fintype.linearCombination ℤ e' (L j σ).1, (L j σ).2) :
        CubicalCell Y (Fin n) 1))
    (hd : l.Pairwise fun i j ↦ ∀ σ τ,
      (linkEquiv (Fintype.linearCombination ℤ e' (L i σ).1, (L i σ).2) :
        CubicalCell Y (Fin n) 1) ≠
      linkEquiv (Fintype.linearCombination ℤ e' (L j τ).1, (L j τ).2))
    (k : ∀ j, κ j → (S j → ℝ) → (S j → ℝ) →
      Matrix (Finset (J j × Fin 2 × spin)) (Finset (J j × Fin 2 × spin)) ℂ)
    {C : ∀ j, κ j → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hk : ∀ j z A' A a b, ‖k j z A' A a b‖ ≤
      C j z * Real.exp (-(ε * ∑ σ, (A' σ - A σ) ^ 2)))
    (A : α → CubicalCell Y (Fin n) 1 → ℝ)
    (ā : α → CubicalCell Y (Fin n) 0 → ℝ)
    (θ : CubicalCell Y (Fin n) 0 → AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    (a b : Finset (SlabIndex spin n Y ×ₗ Fin 2)) :
    let h := fun (K : ∀ j, (S j → ℝ) → (S j → ℝ) →
        Matrix (Finset (J j × Fin 2 × spin)) (Finset (J j × Fin 2 × spin)) ℂ)
      (E : CubicalCell Y (Fin n) 1 → ℝ) ↦
      (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) * cexp ((∑ σ, β σ * E σ : ℝ) * I) *
        ((l.map fun j ↦ insStepMatrix (r := r) e' spin ev (cl j) (L j) (K j)
          (A j) (ā j) 0 E).prod * fockWeight (slabModePhase spin θ)) a b
    cfibreDensity e' r 1 (h fun j x y ↦ ∑ z, k j z x y) =
      fun c ↦ ∑ z : ∀ j, κ j, cfibreDensity e' r 1 (h fun j ↦ k j (z j)) c := by
  classical
  intro h
  let e := List.Nodup.getEquivOfForallMemList l
    (hl.nodup_iff.mpr (Finset.nodup_toList _)) (fun j ↦ hl.mem_iff.mpr (by simp))
  have hprod (E) :
      (l.map fun j ↦ insStepMatrix (r := r) e' spin ev (cl j) (L j)
        (fun x y ↦ ∑ z, k j z x y) (A j) (ā j) 0 E).prod =
      ∑ z : ∀ j, κ j, (l.map fun j ↦ insStepMatrix (r := r) e' spin ev (cl j) (L j)
        (k j (z j)) (A j) (ā j) 0 E).prod := by
    simp_rw [insStepMatrix_finsetSum]
    have heq (f : α → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2))
        (Finset (SlabIndex spin n Y ×ₗ Fin 2)) ℂ) :
        List.ofFn (fun i ↦ f (e i)) = l.map f := by
      change List.ofFn (f ∘ l.get) = _
      rw [← List.map_ofFn, List.ofFn_get]
    have hm := ((MultilinearMap.mkPiAlgebraFin ℂ l.length
      (Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2))
        (Finset (SlabIndex spin n Y ×ₗ Fin 2)) ℂ)).domDomCongr e).map_sum
      (fun j z ↦ insStepMatrix (r := r) e' spin ev (cl j) (L j)
        (k j z) (A j) (ā j) 0 E)
    change (List.ofFn (fun i ↦ ∑ z, insStepMatrix (r := r) e' spin ev
      (cl (e i)) (L (e i)) (k (e i) z) (A (e i)) (ā (e i)) 0 E)).prod =
      ∑ z : ∀ j, κ j, (List.ofFn (fun i ↦ insStepMatrix (r := r) e' spin ev
        (cl (e i)) (L (e i)) (k (e i) (z (e i))) (A (e i)) (ā (e i)) 0 E)).prod at hm
    refine (congrArg List.prod (heq fun j ↦ ∑ z,
      insStepMatrix (r := r) e' spin ev (cl j) (L j) (k j z)
        (A j) (ā j) 0 E)).symm.trans (hm.trans ?_)
    exact Finset.sum_congr rfl fun z _ ↦ congrArg List.prod
      (heq fun j ↦ insStepMatrix (r := r) e' spin ev (cl j) (L j) (k j (z j))
        (A j) (ā j) 0 E)
  have hh : h (fun j x y ↦ ∑ z, k j z x y) =
      fun E ↦ ∑ z : ∀ j, κ j, h (fun j ↦ k j (z j)) E := by
    funext E
    simp only [h, hprod, Matrix.sum_mul, Matrix.sum_apply, Finset.mul_sum]
  rw [hh]
  exact cfibreDensity_finsetSum hr.ne' Finset.univ _ fun z _ c ↦ by
    obtain ⟨D, -, hη, hb⟩ := exists_norm_exp_mul_list_prod_insStepMatrix_apply_le
      e' hev l cl L hL hd hε (fun j ↦ hk j (z j)) β
    refine fibreDensity_ne_top_of_le_exp_neg_mul hr (C := D) hη (fun E ↦ ?_) c
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb A ā θ E a b)

/-- The actual transfer operator of full finite local normal forms is the ordered product
of their electric operators between both magnetic weights, with one complementary heat,
one gauge projection and the exact gauge-volume and Gaussian factors. Separate genuine
local lifts suffice. This is the finite normal-form step of C10-MT, before identifying
the source crossing basis and taking the printed mixed trace. -/
theorem transferOp_sliceInsIntegrand_list_prod_sum_regularizedKernel
    {n : ℕ} {Y spin α : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    [Fintype spin] [Fintype α] {J κ : α → Type*} {S : α → Type u}
    [∀ j, Fintype (J j)] [∀ j, Fintype (κ j)] [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    [∀ j, LinearOrder (J j × Fin 2 × spin)] {S' : Type u} [Fintype S'] [DecidableEq S']
    {r q : ℝ} [Fact (0 < r)] (e' : Fin n → Y) (hrq : r * q = 2 * Real.pi)
    (l : List α) (hl : l.Perm Finset.univ.toList)
    {ev : spin → ℝ} (hev : ∀ σ, |ev σ| ≤ 1) (cl : ∀ j, J j ↪ SlabLabel n Y)
    (yJ : ∀ j, J j → Fin n → ℤ)
    (hcl : ∀ j x, (cl j x).1 = Fintype.linearCombination ℤ e' (yJ j x))
    (L : ∀ j, S j → (Fin n → ℤ) × Fin n)
    (s' : S' → CubicalCell (Fin n → ℤ) (Fin n) 1)
    (hg : Function.Bijective (Sum.elim
      (fun σ : Sigma S ↦ (linkEquiv
        (Fintype.linearCombination ℤ e' (L σ.1 σ.2).1, (L σ.1 σ.2).2) :
          CubicalCell Y (Fin n) 1))
      fun σ ↦ ⟨Fintype.linearCombination ℤ e' (s' σ).site, (s' σ).dirs⟩))
    (t : α → ℝ) (ht : ∀ j, 0 < t j)
    (Q : ∀ j, κ j → Matrix (S j) (S j) ℝ) (hQ : ∀ j z, (Q j z).PosSemidef)
    (lam : ∀ j, κ j → S j → ℂ)
    (a : ∀ j, κ j → ℂ) (δ : ∀ j, κ j → EuclideanSpace ℝ (S j))
    (hδ : ∀ j z, HasIntegerCharge 0 q (fun σ ↦ linkEquiv (L j σ)) (δ j z))
    (M : ∀ j, κ j → Matrix (Finset (J j × Fin 2 × spin)) (Finset (J j × Fin 2 × spin)) ℂ)
    (hM : ∀ j z, Matrix.toEuclideanCLM (𝕜 := ℂ) (M j z) ∈ gaugeGrading
      (fockGauge q (fun m : J j × Fin 2 × spin ↦ vertexEquiv (yJ j m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L j σ)).toAddMonoidHom (δ j z))
    (lo hi : α → Fin n → ℤ)
    (hs : ∀ j σ, linkEquiv (L j σ) ∈ boxCells coordFrame (lo j) (hi j) 1)
    (Ā : α → Configuration e' r (0 + 1) → CubicalCell Y (Fin n) 1 → ℝ)
    (η : Configuration e' r (0 + 1))
    (hĀ : ∀ j c, IsLiftOn (Fintype.linearCombination ℤ e') (c + η)
      (boxCells coordFrame (lo j) (hi j) 1) (boxCells coordFrame (lo j) (hi j) 2)
      (fun b ↦ Ā j c ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩))
    (bph : CubicalCell Y (Fin n) 0 → AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    {Kout : Type*} [Fintype Kout] [MeasurableSpace Kout] [MeasurableSingletonClass Kout]
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    (N : Configuration e' r (0 + 1) → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Kout ℂ)
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {CN : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ CN)
    (b b' : CubicalCell Y (Fin n) 2 → ℝ) :
    letI : DecidableEq α := Classical.decEq α
    let φ := Fintype.linearCombination ℤ e'
    let s := fun j (σ : S j) ↦ linkEquiv (L j σ)
    let k := fun j z (x y : S j → ℝ) ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (Lp.regularizedKernel (t j) (Q j z) (lam j z) (a j z) (δ j z)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (M j z)) (WithLp.toLp 2 x) (WithLp.toLp 2 y))
    let h := fun (K : ∀ j, (S j → ℝ) → (S j → ℝ) →
        Matrix (Finset (J j × Fin 2 × spin)) (Finset (J j × Fin 2 × spin)) ℂ)
      (p : Configuration e' r 1 × (CubicalCell Y (Fin n) 0 → ℝ))
      (i i' : Finset (SlabIndex spin n Y ×ₗ Fin 2)) (E : CubicalCell Y (Fin n) 1 → ℝ) ↦
      (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) * cexp ((∑ σ, β σ * E σ : ℝ) * I) *
        ((l.map fun j ↦ insStepMatrix (r := r) e' spin ev (cl j) (L j) (K j)
          (Ā j p.1) (fun v ↦ (AddCircle.equivIco r 0 ((p.2 v : AddCircle r) + bph v) : ℝ))
          0 E).prod * fockWeight (slabModePhase spin fun v ↦ (p.2 v : AddCircle r))) i i'
    let z₀ : ℂ := ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) *
      ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ)
    let H := ↥(Lp ℂ 2 (sliceMeasure e' r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2))))
    let A : ∀ j, κ j → H →L[ℂ] H := fun j z ↦ cexp ((inner ℝ (δ j z) (linkRead 1 (s j) fun b ↦
        coboundary e' 0 (fun v ↦ (AddCircle.equivIco r 0 (bph v) : ℝ))
          ⟨φ b.site, b.dirs⟩) : ℝ) * I) •
      (slicePhase (k := 0) e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Fact.out φ (s j) (δ j z) *
        Lp.fibreMatrix (μ := (volume : Measure (Configuration e' r (0 + 1))))
          (fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb (cl j))
            (fockWeight (fun m : J j × Fin 2 × spin ↦ I * (ev m.2.2 : ℂ)) *
              M j z * fockWeight (fun m : J j × Fin 2 × spin ↦ -I * (ev m.2.2 : ℂ)))) *
        Lp.twistedOp volume (Lp.regularizedDensity (t j) (Q j z) (lam j z) (a j z) (δ j z))
          (sliceElectric (k := 0 + 1) e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Fact.out
            (linkExtension φ (s j)))
          (-(2 * Real.pi)⁻¹ • linkRead 1 (s j) fun b ↦ β ⟨φ b.site, b.dirs⟩))
    let T' : H →L[ℂ] H := Lp.twistedOp volume
      (fun v : EuclideanSpace ℝ S' ↦
        Matrix.gaussianKernel ((1 / 2 : ℝ) • (1 : Matrix S' S' ℝ)) 0 (-v).ofLp)
      (sliceElectric (k := 0 + 1) e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Fact.out
        (linkExtension φ s'))
      (-(2 * Real.pi)⁻¹ • linkRead 1 s' fun b ↦ β ⟨φ b.site, b.dirs⟩)
    transferOp (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
      (volume : Measure (Configuration e' r (0 + 1)))
      (sliceInsIntegrand e' r N b b' fun x ξ x' ↦ Matrix.of fun i i' ↦
        cfibreDensity e' r 1 (h (fun j x y ↦ ∑ z, k j z x y) (x, ξ) i i')
          (x' - x - realShift e' r 1 (coboundary e' 0 ξ))) =
      z₀ • sliceInsertionSandwich (k := 0) Fact.out b b' hN hNC η
        (((l.map fun j ↦ ∑ z, A j z).prod ∘L T') ∘L
          sliceGaugeProjection e' r 0 (Finset (SlabIndex spin n Y ×ₗ Fin 2))
            Fact.out (slabCharge spin)) := by
  intro φ s k h z₀ H A T'
  let : DecidableEq α := Classical.decEq α
  have hr : 0 < r := Fact.out
  have hL (j : α) : Function.Injective fun σ ↦
      (linkEquiv (φ (L j σ).1, (L j σ).2) : CubicalCell Y (Fin n) 1) := by
    intro x y hxy
    have hσ := Sum.inl_injective (hg.injective (a₁ := Sum.inl ⟨j, x⟩)
      (a₂ := Sum.inl ⟨j, y⟩) hxy)
    exact eq_of_heq (Sigma.mk.inj_iff.mp hσ).2
  have hd : l.Pairwise fun i j ↦ ∀ σ τ,
      (linkEquiv (φ (L i σ).1, (L i σ).2) : CubicalCell Y (Fin n) 1) ≠
        linkEquiv (φ (L j τ).1, (L j τ).2) := by
    refine (hl.nodup_iff.mpr (Finset.nodup_toList _)).pairwise_of_forall_ne ?_
    intro i _ j _ hij σ τ heq
    exact hij (congrArg Sigma.fst (Sum.inl_injective
      (hg.injective (a₁ := Sum.inl ⟨i, σ⟩) (a₂ := Sum.inl ⟨j, τ⟩) heq)))
  choose C ε hε hb using fun j z ↦
    Lp.exists_norm_regularizedKernel_entry_le (ht j) (hQ j z)
      (lam j z) (a j z) (δ j z) (M j z)
  let ε₀ := Finset.univ.inf' Finset.univ_nonempty
    (fun j : Option (Sigma κ) ↦ j.elim 1 (fun j ↦ ε j.1 j.2))
  have hε₀ : 0 < ε₀ := by
    rw [Finset.lt_inf'_iff]
    intro j _
    cases j with
    | none => exact zero_lt_one
    | some j => exact hε j.1 j.2
  have hkb (j : α) (z : κ j) (x y : S j → ℝ) (i i') : ‖k j z x y i i'‖ ≤
      max (C j z) 0 * Real.exp (-(ε₀ * ∑ σ, (x σ - y σ) ^ 2)) := by
    refine (hb j z (WithLp.toLp 2 x) (WithLp.toLp 2 y) i i').trans ?_
    refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (le_max_right _ _)
    exact neg_le_neg (mul_le_mul_of_nonneg_right
      (Finset.inf'_le (fun j : Option (Sigma κ) ↦ j.elim 1 (fun j ↦ ε j.1 j.2))
        (Finset.mem_univ (some (⟨j, z⟩ : Sigma κ))))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  let Ψ := fun (z : ∀ j, κ j) (x : Configuration e' r (0 + 1)) ξ x' ↦
    Matrix.of fun i i' ↦ cfibreDensity e' r 1 (h (fun j ↦ k j (z j)) (x, ξ) i i')
      (x' - x - realShift e' r 1 (coboundary e' 0 ξ))
  let g := fun z ↦ sliceInsIntegrand e' r N b b' (Ψ z)
  have hslab : (sliceInsIntegrand e' r N b b' fun x ξ x' ↦ Matrix.of fun i i' ↦
      cfibreDensity e' r 1 (h (fun j x y ↦ ∑ z, k j z x y) (x, ξ) i i')
        (x' - x - realShift e' r 1 (coboundary e' 0 ξ))) =
      fun x ξ x' ↦ ∑ z, g z x ξ x' := by
    have hp : (fun x ξ x' ↦ Matrix.of fun i i' ↦ cfibreDensity e' r 1
        (h (fun j x y ↦ ∑ z, k j z x y) (x, ξ) i i')
          (x' - x - realShift e' r 1 (coboundary e' 0 ξ))) =
        fun x ξ x' ↦ ∑ z, Ψ z x ξ x' := by
      funext x ξ x'
      ext i i'
      simp only [Matrix.of_apply, Matrix.sum_apply]
      exact congrFun (cfibreDensity_exp_mul_list_prod_insStepMatrix_sum hr hev l hl
        cl L hL hd k hε₀ hkb (fun j ↦ Ā j x)
        (fun _ v ↦ (AddCircle.equivIco r 0 ((ξ v : AddCircle r) + bph v) : ℝ))
        (fun v ↦ (ξ v : AddCircle r)) β i i') _
    funext x ξ x'
    rw [hp]
    exact sliceInsIntegrand_finsetSum Finset.univ N b b' Ψ x ξ x'
  have hkm (j : α) (z : κ j) (i i') :
      Measurable (Function.uncurry fun x y ↦ k j z x y i i') := by
    have he := (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (n := Finset (J j × Fin 2 × spin))).symm.toAlgEquiv.toLinearMap
        |>.continuous_of_finiteDimensional
    have hxy : Continuous fun p : (S j → ℝ) × (S j → ℝ) ↦
        (WithLp.toLp 2 p.1, WithLp.toLp 2 p.2) := by fun_prop
    exact ((continuous_apply i').comp ((continuous_apply i).comp
      (he.comp ((Lp.continuous_regularizedKernel (t j) (Q j z) (lam j z) (a j z) (δ j z)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (M j z))).comp hxy)))).measurable
  have hint (z : ∀ j, κ j) (x x' : Configuration e' r (0 + 1)) (a a' : Kout) :
      Integrable (fun ξ ↦ g z x ξ x' a a')
        (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) := by
    obtain ⟨D, -, hη, hbound⟩ := exists_norm_exp_mul_list_prod_insStepMatrix_apply_le
      e' hev l cl L hL hd hε₀ (fun j ↦ hkb j (z j)) β
    have hdom p i i' E : ‖h (fun j ↦ k j (z j)) p i i' E‖ ≤
        D * Real.exp (-(min ε₀ (1 / 2) * ∑ σ, E σ ^ 2)) :=
      hbound (fun j ↦ Ā j p.1)
        (fun _ v ↦ (AddCircle.equivIco r 0 ((p.2 v : AddCircle r) + bph v) : ℝ))
        (fun v ↦ (p.2 v : AddCircle r)) E i i'
    have hh (i i') : Measurable (Function.uncurry fun
        (p : Configuration e' r 1 × (CubicalCell Y (Fin n) 0 → ℝ)) E ↦
          h (fun j ↦ k j (z j)) (x, p.2) i i' E) := by
      have hθ : Measurable fun z : (Configuration e' r 1 ×
          (CubicalCell Y (Fin n) 0 → ℝ)) × (CubicalCell Y (Fin n) 1 → ℝ) ↦
          fun v ↦ (z.1.2 v : AddCircle r) :=
        measurable_pi_iff.2 fun v ↦ AddCircle.measurable_mk'.comp
          ((measurable_pi_apply v).comp (measurable_snd.comp measurable_fst))
      have hm := measurable_list_prod_insStepMatrix_apply e' l ev cl L
        (fun j ↦ hkm j (z j)) (fun j ↦ measurable_const (a := Ā j x))
        (fun _ ↦ measurable_pi_iff.2 fun v ↦ measurable_subtype_coe.comp
          ((AddCircle.measurableEquivIco r 0).measurable.comp
            (((measurable_pi_apply v).comp hθ).add_const (bph v)))) hθ measurable_snd i i'
      have hg : Measurable fun E : CubicalCell Y (Fin n) 1 → ℝ ↦
          (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) * cexp ((∑ σ, β σ * E σ : ℝ) * I) :=
        by fun_prop
      exact (hg.comp measurable_snd).mul hm
    have hi (i i') := integrable_cfibreDensity_sub_realShift_of_le hr (hh i i') hη
      (fun p E ↦ hdom (x, p.2) i i' E) x x'
    simp only [g, sliceInsIntegrand, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply]
    exact integrable_finsetSum Finset.univ fun i' _ ↦
      (integrable_finsetSum Finset.univ fun i _ ↦ (hi i i').const_mul _).mul_const _
  have hmem (z : ∀ j, κ j) : MemLp (transferKernel
      (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) (g z)) 2
      ((sliceMeasure e' r (0 + 1) Kout).prod (sliceMeasure e' r (0 + 1) Kout)) := by
    have hraw := hasL2Kernel_sliceInsIntegrand_list_prod_regularizedKernel
      e' hrq l hl hev cl yJ hcl
      L s' hg t ht (fun j ↦ Q j (z j)) (fun j ↦ hQ j (z j))
      (fun j ↦ lam j (z j)) (fun j ↦ a j (z j)) (fun j ↦ δ j (z j))
      (fun j ↦ hδ j (z j)) (fun j ↦ M j (z j)) (fun j ↦ hM j (z j))
      lo hi hs Ā η hĀ bph β N hN hNC b b'
    exact hraw.1
  refine (congrArg (fun G : Configuration e' r (0 + 1) →
    (CubicalCell Y (Fin n) 0 → ℝ) → Configuration e' r (0 + 1) → Matrix Kout Kout ℂ ↦
      transferOp (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
        (volume : Measure (Configuration e' r (0 + 1))) G) hslab).trans ?_
  refine (transferOp_finsetSum
    (ζ := (volume : Measure (Configuration e' r (0 + 1)))) Finset.univ g
    (fun z _ ↦ hint z) hmem).trans ?_
  let P : H →L[ℂ] H := sliceGaugeProjection e' r 0 (Finset (SlabIndex spin n Y ×ₗ Fin 2))
    Fact.out (slabCharge spin)
  let ph := fun j z ↦ cexp ((inner ℝ (δ j z) (linkRead 1 (s j) fun b ↦
    coboundary e' 0 (fun v ↦ (AddCircle.equivIco r 0 (bph v) : ℝ))
      ⟨φ b.site, b.dirs⟩) : ℝ) * I)
  let B : ∀ j, κ j → H →L[ℂ] H := fun j z ↦
    slicePhase (k := 0) e' (Finset (SlabIndex spin n Y ×ₗ Fin 2))
    Fact.out φ (s j) (δ j z) * Lp.fibreMatrix (μ :=
      (volume : Measure (Configuration e' r (0 + 1))))
        (fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb (cl j))
          (fockWeight (fun m : J j × Fin 2 × spin ↦ I * (ev m.2.2 : ℂ)) * M j z *
            fockWeight (fun m : J j × Fin 2 × spin ↦ -I * (ev m.2.2 : ℂ)))) *
      Lp.twistedOp volume (Lp.regularizedDensity (t j) (Q j z) (lam j z) (a j z) (δ j z))
        (sliceElectric (k := 0 + 1) e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Fact.out
          (linkExtension φ (s j)))
        (-(2 * Real.pi)⁻¹ • linkRead 1 (s j) fun b ↦ β ⟨φ b.site, b.dirs⟩)
  have hscale (z : ∀ j, κ j) : (l.map fun j ↦ A j (z j)).prod =
      (∏ j, ph j (z j)) • (l.map fun j ↦ B j (z j)).prod := by
    have hprod (l' : List α) : (l'.map fun j ↦ A j (z j)).prod =
        (l'.map fun j ↦ ph j (z j)).prod • (l'.map fun j ↦ B j (z j)).prod := by
      induction l' with
      | nil => simp only [List.map_nil, List.prod_nil, one_smul]
      | cons j l' ih =>
        simpa only [List.map_cons, List.prod_cons, A, B, ph, smul_mul_smul_comm] using
          congrArg (fun T ↦ A j (z j) * T) ih
    exact (hprod l).trans (congrArg (fun c ↦ c • (l.map fun j ↦ B j (z j)).prod)
      ((hl.map (fun j ↦ ph j (z j))).prod_eq.trans (by simp)))
  have htuple (z : ∀ j, κ j) : transferOp
      (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
      (volume : Measure (Configuration e' r (0 + 1))) (g z) =
      z₀ • sliceInsertionSandwich (k := 0) Fact.out b b' hN hNC η
        (((l.map fun j ↦ A j (z j)).prod ∘L T') ∘L P) := by
    have htup := transferOp_sliceInsIntegrand_list_prod_regularizedKernel_eq_list_prod
      e' hrq l hl hev cl yJ hcl L s' hg t ht (fun j ↦ Q j (z j)) (fun j ↦ hQ j (z j))
      (fun j ↦ lam j (z j)) (fun j ↦ a j (z j)) (fun j ↦ δ j (z j))
      (fun j ↦ hδ j (z j)) (fun j ↦ M j (z j)) (fun j ↦ hM j (z j))
      lo hi hs Ā η hĀ bph β N hN hNC b b'
    change transferOp (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
      (volume : Measure (Configuration e' r (0 + 1))) (g z) = _ at htup
    refine htup.trans ?_
    change (z₀ * ∏ j, ph j (z j)) • sliceInsertionSandwich (k := 0)
      Fact.out b b' hN hNC η (((l.map fun j ↦ B j (z j)).prod ∘L T') ∘L P) = _
    have heq := congrArg (fun D : H →L[ℂ] H ↦
      z₀ • sliceInsertionSandwich (k := 0) Fact.out b b' hN hNC η ((D ∘L T') ∘L P))
      (hscale z)
    have hlin : z₀ • sliceInsertionSandwich (k := 0) Fact.out b b' hN hNC η
        ((((∏ j, ph j (z j)) • (l.map fun j ↦ B j (z j)).prod) ∘L T') ∘L P) =
        (z₀ * ∏ j, ph j (z j)) • sliceInsertionSandwich (k := 0) Fact.out b b' hN hNC η
          (((l.map fun j ↦ B j (z j)).prod ∘L T') ∘L P) := by
      simp only [ContinuousLinearMap.smul_comp, sliceInsertionSandwich_smul, smul_smul]
    exact hlin.symm.trans heq.symm
  refine (Finset.sum_congr rfl fun z _ ↦ htuple z).trans ?_
  let enum := List.Nodup.getEquivOfForallMemList l
    (hl.nodup_iff.mpr (Finset.nodup_toList _)) (fun j ↦ hl.mem_iff.mpr (by simp))
  have hprod : (l.map fun j ↦ ∑ z, A j z).prod =
      ∑ z : ∀ j, κ j, (l.map fun j ↦ A j (z j)).prod := by
    have heq (f : α → Lp ℂ 2 (sliceMeasure e' r (0 + 1)
        (Finset (SlabIndex spin n Y ×ₗ Fin 2))) →L[ℂ]
          Lp ℂ 2 (sliceMeasure e' r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2)))) :
        List.ofFn (fun i ↦ f (enum i)) = l.map f := by
      change List.ofFn (f ∘ l.get) = _
      rw [← List.map_ofFn, List.ofFn_get]
    have hm := ((MultilinearMap.mkPiAlgebraFin ℂ l.length _).domDomCongr enum).map_sum A
    exact (congrArg List.prod (heq fun j ↦ ∑ z, A j z)).symm.trans
      (hm.trans (Finset.sum_congr rfl fun z _ ↦ congrArg List.prod (heq fun j ↦ A j (z j))))
  have heq := congrArg (fun D : H →L[ℂ] H ↦
    z₀ • sliceInsertionSandwich (k := 0) Fact.out b b' hN hNC η ((D ∘L T') ∘L P)) hprod
  have hlin : z₀ • sliceInsertionSandwich (k := 0) Fact.out b b' hN hNC η
      (((∑ z : ∀ j, κ j, (l.map fun j ↦ A j (z j)).prod) ∘L T') ∘L P) =
      ∑ z : ∀ j, κ j, z₀ • sliceInsertionSandwich (k := 0) Fact.out b b' hN hNC η
        (((l.map fun j ↦ A j (z j)).prod ∘L T') ∘L P) := by
    simp only [ContinuousLinearMap.finsetSum_comp, sliceInsertionSandwich_finsetSum,
      Finset.smul_sum]
  exact hlin.symm.trans heq.symm

end AbelianGauge
