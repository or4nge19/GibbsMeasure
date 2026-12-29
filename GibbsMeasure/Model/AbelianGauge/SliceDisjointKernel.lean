/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceDisjoint

/-!
# Gaussian bounds for disjoint slice insertions

Removing the electric densities on disjoint local link families leaves heat on their
complement with one full-slab normalisation. The unperiodised ordered product has strict
Gaussian decay in every electric variable. Local lifts are allowed to differ between boxes.
The common quotient heat sandwich and the printed trace remain owed in C10-MT.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm

namespace AbelianGauge

open scoped Classical in
/-- Cancelling the electric densities of a finite disjoint family leaves one complementary
heat kernel and one full-slab Gaussian normalisation, including for an empty family. -/
theorem exp_mul_prod_inv_prod_gaussianPDFReal_eq_kernel_compl
    {X ι α S' : Type*} [Fintype X] [Fintype ι] [Fintype α] [Fintype S']
    {S : α → Type*} [∀ a, Fintype (S a)] {k : ℕ}
    (s : ∀ a, S a → CubicalCell X ι k) (s' : S' → CubicalCell X ι k)
    (hs : Function.Bijective (Sum.elim (fun σ : Sigma S ↦ s σ.1 σ.2) s'))
    (E : CubicalCell X ι k → ℝ) :
    (Real.exp (-(∑ b, E b ^ 2) / 2) : ℂ) *
        ∏ a, (((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (E (s a σ)))⁻¹ : ℝ) : ℂ) =
      ((√(2 * Real.pi) ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ) *
        Matrix.gaussianKernel ((1 / 2 : ℝ) • (1 : Matrix S' S' ℝ)) 0
          (fun σ ↦ E (s' σ)) := by
  simpa only [Fintype.prod_sigma, ← Finset.prod_inv_distrib, Complex.ofReal_prod] using
    exp_mul_inv_prod_gaussianPDFReal_eq_kernel_compl (fun σ : Sigma S ↦ s σ.1 σ.2) s' hs E

/-- There are two spatial links per site. Thus the full-slab Gaussian normalisations
multiply to the exact power of `2π` in the three-dimensional mixed trace. -/
theorem prod_sqrt_two_pi_pow_card_spatialLinks {T Y : Type*} [Fintype T] [Fintype Y] :
    (∏ _j : T, √(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin 2) 1)) =
      (2 * Real.pi) ^ Fintype.card (T × Y) := by
  have h : √(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin 2) 1) =
      (2 * Real.pi) ^ Fintype.card Y := by
    rw [card_eq_mul_choose, Fintype.card_fin, Nat.choose_one_right,
      Nat.mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_prod, ← pow_mul]
  rw [Nat.mul_comm]

variable {n : ℕ} {Y spin α : Type*} [AddCommGroup Y] [Fintype Y] [Fintype spin]
  {r : ℝ} (e' : Fin n → Y)

/-- Before the slab heat is included, the inverse local Gaussian changes the kernel decay
exponent by exactly `1 / 2`. No injectivity or sign condition on that exponent is needed. -/
theorem exists_norm_insStepMatrix_apply_le {ev : spin → ℝ} (hev : ∀ σ, |ev σ| ≤ 1)
    {J S : Type*} [Fintype J] [Fintype S] [LinearOrder (J × Fin 2 × spin)]
    (cl : J ↪ SlabLabel n Y) (L : S → (Fin n → ℤ) × Fin n)
    {k : (S → ℝ) → (S → ℝ) →
      Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ}
    {C ε : ℝ}
    (hk : ∀ A' A a b, ‖k A' A a b‖ ≤ C * Real.exp (-(ε * ∑ σ, (A' σ - A σ) ^ 2))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ A ā (θ : CubicalCell Y (Fin n) 0 → AddCircle r) E a b,
      ‖insStepMatrix e' spin ev cl L k A ā θ E a b‖ ≤ D * Real.exp
        ((1 / 2 - ε) * ∑ σ,
          E (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2)) ^ 2) := by
  let ℓ : S → CubicalCell Y (Fin n) 1 := fun σ ↦
    linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2)
  let N : ℝ := Fintype.card (Finset (J × Fin 2 × spin))
  let c : ℝ := √(2 * Real.pi) ^ Fintype.card S
  refine ⟨c * (N * N * max C 0), by positivity, fun A ā θ E a b ↦ ?_⟩
  have hg : (∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (E (ℓ σ)))⁻¹ =
      c * Real.exp ((∑ σ, E (ℓ σ) ^ 2) / 2) := by
    rw [← Finset.prod_inv_distrib, Finset.prod_congr rfl fun σ _ ↦
      inv_gaussianPDFReal_zero_one _, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Finset.sum_div, Real.exp_sum]
  have hK a b : ‖k (fun σ ↦ (A + coboundary e' 0 ā + E) (ℓ σ))
      (fun σ ↦ (A + coboundary e' 0 ā) (ℓ σ)) a b‖ ≤
        max C 0 * Real.exp (-(ε * ∑ σ, E (ℓ σ) ^ 2)) := by
    refine (hk _ _ a b).trans ?_
    simp only [Pi.add_apply, add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  rw [insStepMatrix, Matrix.smul_apply, smul_eq_mul, norm_mul,
    Complex.norm_of_nonneg (inv_nonneg.2 (Finset.prod_nonneg fun _ _ ↦
      ProbabilityTheory.gaussianPDFReal_nonneg _ _ _))]
  refine (mul_le_mul_of_nonneg_left
    ((norm_linkInsMatrix_apply_le hev cl _ (fun m ↦ (norm_slabModePhase θ m).le) a b).trans
      (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hK a b))
    (inv_nonneg.2 (Finset.prod_nonneg fun _ _ ↦
      ProbabilityTheory.gaussianPDFReal_nonneg _ _ _))).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hg]
  change c * Real.exp ((∑ σ, E (ℓ σ) ^ 2) / 2) *
    (N * (N * (max C 0 * Real.exp (-(ε * ∑ σ, E (ℓ σ) ^ 2))))) = _
  rw [show (1 / 2 - ε) * ∑ σ, E (ℓ σ) ^ 2 =
      (∑ σ, E (ℓ σ) ^ 2) / 2 + -(ε * ∑ σ, E (ℓ σ) ^ 2) by ring, Real.exp_add]
  ring

/-- The actual ordered slab product is measurable for separate measurable local lifts.
The temporal phase is placed once, on the right of the complete product. -/
theorem measurable_list_prod_insStepMatrix_apply
    {Ω : Type*} [MeasurableSpace Ω] {J S : α → Type*}
    [∀ i, Fintype (J i)] [∀ i, Fintype (S i)]
    [∀ i, LinearOrder (J i × Fin 2 × spin)]
    (l : List α) (ev : spin → ℝ) (cl : ∀ i, J i ↪ SlabLabel n Y)
    (L : ∀ i, S i → (Fin n → ℤ) × Fin n)
    {k : ∀ i, (S i → ℝ) → (S i → ℝ) →
      Matrix (Finset (J i × Fin 2 × spin)) (Finset (J i × Fin 2 × spin)) ℂ}
    (hk : ∀ i a b, Measurable (Function.uncurry fun A' A ↦ k i A' A a b))
    {A : α → Ω → CubicalCell Y (Fin n) 1 → ℝ} (hA : ∀ i, Measurable (A i))
    {ā : α → Ω → CubicalCell Y (Fin n) 0 → ℝ} (hā : ∀ i, Measurable (ā i))
    {θ : Ω → CubicalCell Y (Fin n) 0 → AddCircle r} (hθ : Measurable θ)
    {E : Ω → CubicalCell Y (Fin n) 1 → ℝ} (hE : Measurable E)
    (a b : Finset (SlabIndex spin n Y ×ₗ Fin 2)) :
    Measurable fun x ↦
      ((l.map fun i ↦ insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i)
        (A i x) (ā i x) 0 (E x)).prod * fockWeight (slabModePhase spin (θ x))) a b := by
  classical
  induction l generalizing a b with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_mul, fockWeight, Matrix.diagonal_apply]
    split_ifs
    · exact Finset.measurable_prod _ fun m _ ↦ (measurable_slabModePhase m).comp hθ
    · exact measurable_const
  | cons i l ih =>
    have hm : Measurable fun x ↦ ∑ z,
        insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i)
          (A i x) (ā i x) 0 (E x) a z *
        ((l.map fun j ↦ insStepMatrix (r := r) e' spin ev (cl j) (L j) (k j)
          (A j x) (ā j x) 0 (E x)).prod * fockWeight (slabModePhase spin (θ x))) z b :=
      Finset.measurable_sum _ fun z _ ↦
        (measurable_insStepMatrix_apply (r := r) e' ev (cl i) (L i) (hk i)
          (hA i) (hā i) measurable_const hE a z).mul (ih z b)
    convert hm using 1
    funext x
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, Matrix.mul_apply]

/-- Disjoint local links give strict Gaussian decay for the whole ordered slab product.
There is one electric Gaussian, one character and one temporal phase. Each local kernel
may be evaluated at its own lift; the empty slab is included. -/
theorem exists_norm_exp_mul_list_prod_insStepMatrix_apply_le
    {J S : α → Type*} [∀ i, Fintype (J i)] [∀ i, Fintype (S i)]
    [∀ i, LinearOrder (J i × Fin 2 × spin)]
    {ev : spin → ℝ} (hev : ∀ σ, |ev σ| ≤ 1)
    (l : List α) (cl : ∀ i, J i ↪ SlabLabel n Y)
    (L : ∀ i, S i → (Fin n → ℤ) × Fin n)
    (hL : ∀ i, Function.Injective fun σ ↦
      (linkEquiv (Fintype.linearCombination ℤ e' (L i σ).1, (L i σ).2) :
        CubicalCell Y (Fin n) 1))
    (hd : l.Pairwise fun i j ↦ ∀ σ τ,
      (linkEquiv (Fintype.linearCombination ℤ e' (L i σ).1, (L i σ).2) :
        CubicalCell Y (Fin n) 1) ≠
      linkEquiv (Fintype.linearCombination ℤ e' (L j τ).1, (L j τ).2))
    {k : ∀ i, (S i → ℝ) → (S i → ℝ) →
      Matrix (Finset (J i × Fin 2 × spin)) (Finset (J i × Fin 2 × spin)) ℂ}
    {C : α → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hk : ∀ i A' A a b, ‖k i A' A a b‖ ≤
      C i * Real.exp (-(ε * ∑ σ, (A' σ - A σ) ^ 2)))
    (β : CubicalCell Y (Fin n) 1 → ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ 0 < min ε (1 / 2) ∧
      ∀ (A : α → CubicalCell Y (Fin n) 1 → ℝ)
        (ā : α → CubicalCell Y (Fin n) 0 → ℝ)
        (θ : CubicalCell Y (Fin n) 0 → AddCircle r) E a b,
      ‖(Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) *
        Complex.exp ((∑ σ, β σ * E σ : ℝ) * Complex.I) *
        ((l.map fun i ↦ insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i)
          (A i) (ā i) 0 E).prod * fockWeight (slabModePhase spin θ)) a b‖ ≤
        D * Real.exp (-(min ε (1 / 2) * ∑ σ, E σ ^ 2)) := by
  classical
  let ℓ : ∀ i, S i → CubicalCell Y (Fin n) 1 := fun i σ ↦
    linkEquiv (Fintype.linearCombination ℤ e' (L i σ).1, (L i σ).2)
  let c : ℝ := 1 / 2 - min ε (1 / 2)
  have hc : 0 ≤ c := sub_nonneg.2 (min_le_right _ _)
  have hcε : 1 / 2 - ε ≤ c := sub_le_sub_left (min_le_left _ _) _
  choose D hD hstep using fun i ↦ exists_norm_insStepMatrix_apply_le
    (r := r) e' hev (cl i) (L i) (hk i)
  have hprod (l : List α) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ (A : α → CubicalCell Y (Fin n) 1 → ℝ)
        (ā : α → CubicalCell Y (Fin n) 0 → ℝ)
        (θ : CubicalCell Y (Fin n) 0 → AddCircle r) E a b,
      ‖((l.map fun i ↦ insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i)
        (A i) (ā i) 0 E).prod * fockWeight (slabModePhase spin θ)) a b‖ ≤
        B * Real.exp (c * (l.map fun i ↦ ∑ σ, E (ℓ i σ) ^ 2).sum) := by
    induction l with
    | nil =>
      refine ⟨1, zero_le_one, fun A ā θ E a b ↦ ?_⟩
      simp only [List.map_nil, List.prod_nil, List.sum_nil,
        mul_zero, Real.exp_zero, one_mul, fockWeight, Matrix.diagonal_apply]
      split_ifs
      · rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun m _ ↦
          (norm_slabModePhase θ m).le
      · simp
    | cons i l ih =>
      obtain ⟨B, hB, hbound⟩ := ih
      let N : ℝ := Fintype.card (Finset (SlabIndex spin n Y ×ₗ Fin 2))
      refine ⟨N * D i * B,
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hD i)) hB, fun A ā θ E a b ↦ ?_⟩
      have hi a z : ‖insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i)
          (A i) (ā i) 0 E a z‖ ≤ D i * Real.exp (c * ∑ σ, E (ℓ i σ) ^ 2) :=
        (hstep i _ _ _ _ a z).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hcε
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) (hD i))
      calc _ ≤ ∑ z, ‖insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i)
            (A i) (ā i) 0 E a z *
          ((l.map fun j ↦ insStepMatrix (r := r) e' spin ev (cl j) (L j) (k j)
            (A j) (ā j) 0 E).prod * fockWeight (slabModePhase spin θ)) z b‖ := by
              rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, Matrix.mul_apply]
              exact norm_sum_le _ _
        _ ≤ ∑ _z : Finset (SlabIndex spin n Y ×ₗ Fin 2),
            (D i * Real.exp (c * ∑ σ, E (ℓ i σ) ^ 2)) *
              (B * Real.exp (c * (l.map fun j ↦ ∑ σ, E (ℓ j σ) ^ 2).sum)) :=
          Finset.sum_le_sum fun z _ ↦ (norm_mul _ _).le.trans
            (mul_le_mul (hi a z) (hbound A ā θ E z b) (norm_nonneg _)
              (mul_nonneg (hD i) (Real.exp_pos _).le))
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            List.map_cons, List.sum_cons, mul_add, Real.exp_add]
          dsimp only [N]
          ring
  obtain ⟨B, hB, hbound⟩ := hprod l
  refine ⟨B, hB, lt_min hε (by norm_num), fun A ā θ E a b ↦ ?_⟩
  have hsub : (l.map fun i ↦ ∑ σ, E (ℓ i σ) ^ 2).sum ≤ ∑ b, E b ^ 2 := by
    let u : (Σ i : Fin l.length, S (l.get i)) → CubicalCell Y (Fin n) 1 :=
      fun p ↦ ℓ (l.get p.1) p.2
    have hu : Function.Injective u := by
      rintro ⟨i, σ⟩ ⟨j, τ⟩ hij
      by_cases heq : i = j
      · subst j
        exact congrArg (Sigma.mk i) (hL _ hij)
      · rcases lt_or_gt_of_ne heq with h | h
        · exact False.elim ((hd.rel_get_of_lt h) σ τ hij)
        · exact False.elim ((hd.rel_get_of_lt h) τ σ hij.symm)
    have hsum : (l.map fun i ↦ ∑ σ, E (ℓ i σ) ^ 2).sum = ∑ p, E (u p) ^ 2 := by
      rw [Fintype.sum_sigma, ← Fin.sum_ofFn]
      exact congrArg List.sum (List.ofFn_getElem_eq_map l
        (fun i ↦ ∑ σ, E (ℓ i σ) ^ 2)).symm
    rw [hsum, show ∑ p, E (u p) ^ 2 = ∑ b ∈ Finset.univ.map ⟨u, hu⟩, E b ^ 2 by
      rw [Finset.sum_map]; rfl]
    exact Finset.sum_le_univ_sum_of_nonneg fun b ↦ sq_nonneg _
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (hbound A ā θ E a b) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB
  calc -(∑ σ, E σ ^ 2) / 2 + c * (l.map fun i ↦ ∑ σ, E (ℓ i σ) ^ 2).sum
      ≤ -(∑ σ, E σ ^ 2) / 2 + c * ∑ σ, E σ ^ 2 :=
        add_le_add_right (mul_le_mul_of_nonneg_left hsub hc) _
    _ = _ := by dsimp only [c]; ring

/-- The whole disjoint insertion product, periodised once and placed between the magnetic
weights, has a square-integrable slab kernel. No product of separately periodised slabs is
used, and the lifts remain local to each insertion. -/
theorem memLp_transferKernel_sliceInsIntegrand_list_prod [Fact (0 < r)]
    {J S : α → Type*} [∀ i, Fintype (J i)] [∀ i, Fintype (S i)]
    [∀ i, LinearOrder (J i × Fin 2 × spin)]
    {Kout : Type*} [Finite Kout] [MeasurableSpace Kout] [MeasurableSingletonClass Kout]
    {ev : spin → ℝ} (hev : ∀ σ, |ev σ| ≤ 1)
    (l : List α) (cl : ∀ i, J i ↪ SlabLabel n Y)
    (L : ∀ i, S i → (Fin n → ℤ) × Fin n)
    (hL : ∀ i, Function.Injective fun σ ↦
      (linkEquiv (Fintype.linearCombination ℤ e' (L i σ).1, (L i σ).2) :
        CubicalCell Y (Fin n) 1))
    (hd : l.Pairwise fun i j ↦ ∀ σ τ,
      (linkEquiv (Fintype.linearCombination ℤ e' (L i σ).1, (L i σ).2) :
        CubicalCell Y (Fin n) 1) ≠
      linkEquiv (Fintype.linearCombination ℤ e' (L j τ).1, (L j τ).2))
    {k : ∀ i, (S i → ℝ) → (S i → ℝ) →
      Matrix (Finset (J i × Fin 2 × spin)) (Finset (J i × Fin 2 × spin)) ℂ}
    (hkm : ∀ i a b, Measurable (Function.uncurry fun A' A ↦ k i A' A a b))
    {C : α → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hk : ∀ i A' A a b, ‖k i A' A a b‖ ≤
      C i * Real.exp (-(ε * ∑ σ, (A' σ - A σ) ^ 2)))
    {Ā : α → Configuration e' r 1 → CubicalCell Y (Fin n) 1 → ℝ}
    (hĀ : ∀ i, Measurable (Ā i))
    (bph : CubicalCell Y (Fin n) 0 → AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    {N : Configuration e' r 1 → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Kout ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {CN : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ CN) (b b' : CubicalCell Y (Fin n) 2 → ℝ) :
    let h := fun (p : Configuration e' r 1 × (CubicalCell Y (Fin n) 0 → ℝ))
      (a b : Finset (SlabIndex spin n Y ×ₗ Fin 2)) (E : CubicalCell Y (Fin n) 1 → ℝ) ↦
      (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) *
        Complex.exp ((∑ σ, β σ * E σ : ℝ) * Complex.I) *
        ((l.map fun i ↦ insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i)
          (Ā i p.1) (fun v ↦ (AddCircle.equivIco r 0 ((p.2 v : AddCircle r) + bph v) : ℝ))
          0 E).prod * fockWeight (slabModePhase spin fun v ↦ (p.2 v : AddCircle r))) a b
    MemLp (transferKernel (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
      (sliceInsIntegrand e' r N b b' fun x ξ x' ↦ Matrix.of fun a b ↦
        cfibreDensity e' r 1 (h (x, ξ) a b)
          (x' - x - realShift e' r 1 (coboundary e' 0 ξ)))) 2
      ((sliceMeasure e' r 1 Kout).prod (sliceMeasure e' r 1 Kout)) := by
  intro h
  have hr : 0 < r := Fact.out
  obtain ⟨D, -, hη, hbound⟩ :=
    exists_norm_exp_mul_list_prod_insStepMatrix_apply_le e' hev l cl L hL hd hε hk β
  have hdom p a b E : ‖h p a b E‖ ≤
      D * Real.exp (-(min ε (1 / 2) * ∑ σ, E σ ^ 2)) :=
    hbound (fun i ↦ Ā i p.1)
      (fun _ v ↦ (AddCircle.equivIco r 0 ((p.2 v : AddCircle r) + bph v) : ℝ))
      (fun v ↦ (p.2 v : AddCircle r)) E a b
  have hh a b : Measurable (Function.uncurry fun p E ↦ h p a b E) := by
    have hθ : Measurable fun z : (Configuration e' r 1 ×
        (CubicalCell Y (Fin n) 0 → ℝ)) × (CubicalCell Y (Fin n) 1 → ℝ) ↦
        fun v ↦ (z.1.2 v : AddCircle r) :=
      measurable_pi_iff.2 fun v ↦ AddCircle.measurable_mk'.comp
        ((measurable_pi_apply v).comp (measurable_snd.comp measurable_fst))
    have hm := measurable_list_prod_insStepMatrix_apply e' l ev cl L hkm
      (fun i ↦ (hĀ i).comp (measurable_fst.comp measurable_fst))
      (fun _ ↦ measurable_pi_iff.2 fun v ↦ measurable_subtype_coe.comp
        ((AddCircle.measurableEquivIco r 0).measurable.comp
          (((measurable_pi_apply v).comp hθ).add_const (bph v)))) hθ measurable_snd a b
    have hg : Measurable fun E : CubicalCell Y (Fin n) 1 → ℝ ↦
        (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) *
          Complex.exp ((∑ σ, β σ * E σ : ℝ) * Complex.I) := by fun_prop
    exact (hg.comp measurable_snd).mul hm
  have hm := measurable_sliceInsIntegrand_cfibreDensity_apply hr hN b b'
    (h := h) hh hη hdom
  have h2 := lintegral_transferAbsKernel_sliceInsIntegrand_cfibreDensity_sq_ne_top
    hr hNC b b' (h := h) hη hdom
  exact memLp_transferKernel (ν := Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
    (ζ := (volume : Measure (Configuration e' r 1))) hm h2

end AbelianGauge
