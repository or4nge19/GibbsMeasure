/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceInsertionRealisation
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CutLocalization.Disjoint
public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylAlgebra.Commute

/-!
# Local Weyl operators on disjoint supports

Even Fock matrices on disjoint mode sets commute under the existing signed localisation.
Restriction to one link family annihilates extension from a disjoint family, so the
corresponding normal-form Weyl terms commute on the enlarged space. These are the local
product laws used in the C10-MT calculation. Enlarged local Weyl elements and their quotient
slice realisations commute on disjoint supports. A complete step-matrix product has one
temporal gauge factor and one gauge average. The complete slab trace remains owed there.
-/

@[expose] public section

noncomputable section

open MeasureTheory ExteriorAlgebra BoundedContinuousFunction CubicalCell

namespace AffineSignedPerm

/-- Disjoint crossing labels give disjoint supports in the actual link-plane mode embedding. -/
theorem disjoint_revLinkModeEmb {n : ℕ} {Y spin J₁ J₂ : Type*}
    [Fintype Y] [Fintype spin] [Fintype J₁] [Fintype J₂]
    (cl₁ : J₁ ↪ SlabLabel n Y) (cl₂ : J₂ ↪ SlabLabel n Y)
    (hd : ∀ i j, cl₁ i ≠ cl₂ j) :
    Disjoint (Finset.univ.map (revLinkModeEmb (s := spin) cl₁))
      (Finset.univ.map (revLinkModeEmb (s := spin) cl₂)) := by
  classical
  refine Finset.disjoint_left.2 fun m hm hn ↦ ?_
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hm
  obtain ⟨b, _, hab⟩ := Finset.mem_map.1 hn
  apply hd a.1 b.1
  have he := congrArg (fun m : SlabIndex spin n Y ×ₗ Fin 2 ↦
    (slabLabel (s := spin) (n := n) (Y := Y) (ofLex m).1).1) hab
  simpa only [revLinkModeEmb, Function.Embedding.coeFn_mk, ofLex_toLex,
    Equiv.apply_symm_apply] using he.symm

end AffineSignedPerm

namespace AbelianGauge

section Fock
variable {K Λ₁ Λ₂ : Type*} [LinearOrder K] [Fintype K] [LinearOrder Λ₁] [Fintype Λ₁]
  [LinearOrder Λ₂] [Fintype Λ₂]

/-- An even local Fock matrix commutes with every matrix on disjoint modes. -/
theorem commute_fockLocalisation_of_disjoint (emb₁ : Λ₁ ↪ K) (emb₂ : Λ₂ ↪ K)
    (hd : Disjoint (Finset.univ.map emb₁) (Finset.univ.map emb₂))
    (M : Matrix (Finset Λ₁) (Finset Λ₁) ℂ) {N : Matrix (Finset Λ₂) (Finset Λ₂) ℂ}
    (hN : ∀ s t, N s t ≠ 0 → Even (t.card + s.card)) :
    Commute (fockLocalisation K emb₁ M) (fockLocalisation K emb₂ N) :=
  commute_fockTensor_of_disjoint hd (fockMap emb₁ M)
    (fun _ _ h ↦ even_of_fockMap_ne_zero emb₂ hN h)

/-- The product of disjoint local Fock matrices is their signed tensor on the union of modes. -/
theorem fockLocalisation_mul_of_disjoint (emb₁ : Λ₁ ↪ K) (emb₂ : Λ₂ ↪ K)
    (hd : Disjoint (Finset.univ.map emb₁) (Finset.univ.map emb₂))
    (M : Matrix (Finset Λ₁) (Finset Λ₁) ℂ) {N : Matrix (Finset Λ₂) (Finset Λ₂) ℂ}
    (hN : ∀ s t, N s t ≠ 0 → Even (t.card + s.card)) :
    fockLocalisation K emb₁ M * fockLocalisation K emb₂ N =
      fockTensor (Finset.univ.map emb₁ ∪ Finset.univ.map emb₂)
        (fockTensor (Finset.univ.map emb₁) (fockMap emb₁ M) (fockMap emb₂ N)) 1 :=
  fockTensor_mul_of_disjoint hd (fockMap emb₁ M)
    (fun _ _ h ↦ even_of_fockMap_ne_zero emb₂ hN h)

end Fock

section SlabProduct
open AffineSignedPerm
variable {n : ℕ} {Y spin α : Type*} [AddCommGroup Y] [Fintype Y] [Fintype spin]
  [DecidableEq α] {r : ℝ}
  {J S : α → Type*} [∀ i, Fintype (J i)] [∀ i, Fintype (S i)]
  [∀ i, LinearOrder (J i × Fin 2 × spin)] (e' : Fin n → Y)

/-- The actual insertion step matrices on disjoint crossing modes combine into one signed
Fock tensor. All inverse electric Gaussian densities are retained, and the temporal phase
is applied once on the complete slab. This is the pointwise product calculation for C10-MT;
the quotient operator identification and printed trace are separate obligations. -/
theorem list_prod_insStepMatrix (l : List α) (ev : spin → ℝ)
    (cl : ∀ i, J i ↪ SlabLabel n Y)
    (hd : l.Pairwise fun i j ↦ ∀ a b, cl i a ≠ cl j b)
    (L : ∀ i, S i → (Fin n → ℤ) × Fin n)
    (k : ∀ i, (S i → ℝ) → (S i → ℝ) →
      Matrix (Finset (J i × Fin 2 × spin)) (Finset (J i × Fin 2 × spin)) ℂ)
    (hk : ∀ i ∈ l, ∀ A' A s t, k i A' A s t ≠ 0 → Even (t.card + s.card))
    (A : α → CubicalCell Y (Fin n) 1 → ℝ) (ā : CubicalCell Y (Fin n) 0 → ℝ)
    (θ : CubicalCell Y (Fin n) 0 → AddCircle r) (E : CubicalCell Y (Fin n) 1 → ℝ) :
    let emb := fun i ↦ revLinkModeEmb (s := spin) (cl i)
    let Λ := fun i ↦ Finset.univ.map (emb i)
    let K := fun i ↦ k i
      (fun σ ↦ (A i + CubicalCochain.coboundary e' 0 ā + E)
        (linkEquiv (Fintype.linearCombination ℤ e' (L i σ).1, (L i σ).2)))
      (fun σ ↦ (A i + CubicalCochain.coboundary e' 0 ā)
        (linkEquiv (Fintype.linearCombination ℤ e' (L i σ).1, (L i σ).2)))
    let T := fun i ↦ fockMap (emb i)
      (fockWeight (fun m : J i × Fin 2 × spin ↦ Complex.I * (ev m.2.2 : ℂ)) * K i *
        fockWeight (fun m : J i × Fin 2 × spin ↦ -Complex.I * (ev m.2.2 : ℂ)))
    let g := fun i ↦ (((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1
      (E (linkEquiv (Fintype.linearCombination ℤ e' (L i σ).1, (L i σ).2))))⁻¹ : ℝ) : ℂ)
    (l.map fun i ↦ insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i) (A i) ā 0 E).prod *
        fockWeight (slabModePhase spin θ) =
      (l.map g).prod •
        (fockTensor (l.toFinset.biUnion Λ)
          (l.foldr (fun i M ↦ fockTensor (Λ i) (T i) M) 1) 1 *
            fockWeight (slabModePhase spin θ)) := by
  intro emb Λ K T g
  have hphase : slabModePhase spin (0 : CubicalCell Y (Fin n) 0 → AddCircle r) =
      fun _ ↦ 1 := by
    funext m
    simp [slabModePhase]
  have hstep (i : α) :
      insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i) (A i) ā 0 E =
        g i • fockTensor (Λ i) (T i) 1 := by
    change g i • linkInsMatrix ev (cl i) (K i) (slabModePhase spin 0) = _
    have h := linkInsMatrix_eq_fockLocalisation_mul_fockWeight
      (n := n) (Y := Y) (spin := spin) (J := J i) ev (cl i) (K i)
      (slabModePhase spin (0 : CubicalCell Y (Fin n) 0 → AddCircle r))
    simp only [hphase, fockWeight_one, Matrix.mul_one] at h
    rw [hphase]
    dsimp only [fockLocalisation] at h
    dsimp only [Λ, T, emb]
    exact congrArg (fun M : Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2))
      (Finset (SlabIndex spin n Y ×ₗ Fin 2)) ℂ ↦ g i • M) h
  have heven (i : α) (hi : i ∈ l) (s t) (hne : T i s t ≠ 0) :
      Even (t.card + s.card) := by
    apply even_of_fockMap_ne_zero (emb i) (fun a b hab ↦ ?_) hne
    have hKab : K i a b ≠ 0 := by
      intro hzero
      apply hab
      simp only [fockWeight, Matrix.diagonal_mul, Matrix.mul_diagonal, hzero,
        mul_zero, zero_mul]
    exact hk i hi _ _ a b hKab
  have hdisj : l.Pairwise fun i j ↦ Disjoint (Λ i) (Λ j) :=
    hd.imp fun h ↦ disjoint_revLinkModeEmb _ _ h
  have hprod : (l.map fun i ↦
      insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i) (A i) ā 0 E).prod =
      (l.map g).prod • (l.map fun i ↦ fockTensor (Λ i) (T i) 1).prod := by
    clear heven hdisj hd hk
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [hstep, ih, smul_mul_smul_comm]
  rw [hprod, smul_mul_assoc, list_prod_fockTensor_eq l Λ T hdisj heven]

omit [DecidableEq α] in
/-- A whole slab product has one temporal gauge factor, independently of the number of
local insertions, each evaluated at its own spatial lift. No disjointness is needed. -/
theorem list_prod_insStepMatrix_add (l : List α) (ev : spin → ℝ)
    {q : ℝ} (hrq : r * q = 2 * Real.pi)
    (cl : ∀ i, J i ↪ SlabLabel n Y) (yJ : ∀ i, J i → Fin n → ℤ)
    (hcl : ∀ i j, (cl i j).1 = Fintype.linearCombination ℤ e' (yJ i j))
    (L : ∀ i, S i → (Fin n → ℤ) × Fin n)
    (k : ∀ i, (S i → ℝ) → (S i → ℝ) →
      Matrix (Finset (J i × Fin 2 × spin)) (Finset (J i × Fin 2 × spin)) ℂ)
    (hk : ∀ i A' A a, k i (A' + linkGradient (L i) a) (A + linkGradient (L i) a) *
      fockWeight (modePhase q (siteEval (yJ i)) a) =
        fockWeight (modePhase q (siteEval (yJ i)) a) * k i A' A)
    (A : α → CubicalCell Y (Fin n) 1 → ℝ) (ā a : CubicalCell Y (Fin n) 0 → ℝ)
    (θ : CubicalCell Y (Fin n) 0 → AddCircle r) (E : CubicalCell Y (Fin n) 1 → ℝ) :
    (l.map fun i ↦ insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i)
        (A i) (ā + a) 0 E).prod *
        fockWeight (slabModePhase spin (θ + fun v ↦ (a v : AddCircle r))) =
      fockWeight (slabModePhase spin fun v ↦ (a v : AddCircle r)) *
        ((l.map fun i ↦ insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i)
          (A i) ā 0 E).prod * fockWeight (slabModePhase spin θ)) := by
  have hzero : slabModePhase spin (0 : CubicalCell Y (Fin n) 0 → AddCircle r) =
      fun _ ↦ 1 := by
    funext m
    simp [slabModePhase]
  have hphase (i : α) (ā : CubicalCell Y (Fin n) 0 → ℝ)
      (θ : CubicalCell Y (Fin n) 0 → AddCircle r) :
      insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i) (A i) ā θ E =
        insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i) (A i) ā 0 E *
          fockWeight (slabModePhase spin θ) := by
    unfold insStepMatrix
    rw [linkInsMatrix_eq_fockLocalisation_mul_fockWeight,
      linkInsMatrix_eq_fockLocalisation_mul_fockWeight, hzero,
      fockWeight_one, Matrix.mul_one, smul_mul_assoc]
  have hstep (i : α) :
      insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i) (A i) (ā + a) 0 E *
          fockWeight (slabModePhase spin fun v ↦ (a v : AddCircle r)) =
        fockWeight (slabModePhase spin fun v ↦ (a v : AddCircle r)) *
          insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i) (A i) ā 0 E := by
    rw [← hphase]
    simpa only [zero_add] using insStepMatrix_add e' ev hrq (cl i) (yJ i) (hcl i)
      (L i) (hk i) (A i) ā a 0 E
  have hprod (l : List α) :
      (l.map fun i ↦ insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i)
          (A i) (ā + a) 0 E).prod *
          fockWeight (slabModePhase spin fun v ↦ (a v : AddCircle r)) =
        fockWeight (slabModePhase spin fun v ↦ (a v : AddCircle r)) *
          (l.map fun i ↦ insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i)
            (A i) ā 0 E).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hstep, Matrix.mul_assoc]
  rw [slabModePhase_add, mul_comm (slabModePhase spin θ), ← fockWeight_mul,
    ← Matrix.mul_assoc, hprod, Matrix.mul_assoc]

omit [DecidableEq α] in
/-- A complete insertion product with separate local lifts is periodised and gauge-averaged
once on a slab.
The full temporal phase gives the row charge, and the gauge volume occurs once. -/
theorem integral_cfibreDensity_list_prod_insStepMatrix_eq_gaugeAverage [Fact (0 < r)]
    [DecidableEq Y] (l : List α) (ev : spin → ℝ) {q : ℝ}
    (hrq : r * q = 2 * Real.pi) (cl : ∀ i, J i ↪ SlabLabel n Y)
    (yJ : ∀ i, J i → Fin n → ℤ)
    (hcl : ∀ i j, (cl i j).1 = Fintype.linearCombination ℤ e' (yJ i j))
    (L : ∀ i, S i → (Fin n → ℤ) × Fin n)
    (k : ∀ i, (S i → ℝ) → (S i → ℝ) →
      Matrix (Finset (J i × Fin 2 × spin)) (Finset (J i × Fin 2 × spin)) ℂ)
    (hk : ∀ i A' A a, k i (A' + linkGradient (L i) a) (A + linkGradient (L i) a) *
      fockWeight (modePhase q (siteEval (yJ i)) a) =
        fockWeight (modePhase q (siteEval (yJ i)) a) * k i A' A)
    (G : (CubicalCell Y (Fin n) 1 → ℝ) → ℂ) (A : α → CubicalCell Y (Fin n) 1 → ℝ)
    (b : CubicalCell Y (Fin n) 0 → AddCircle r) (x : Configuration e' r 1)
    (s t : Finset (SlabIndex spin n Y ×ₗ Fin 2)) :
    ∫ ξ, cfibreDensity e' r 1 (fun E ↦ G E *
        ((l.map fun i ↦ insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i) (A i)
          (fun v ↦ (AddCircle.equivIco r 0 ((ξ v : AddCircle r) + b v) : ℝ)) 0 E).prod *
            fockWeight (slabModePhase spin fun v ↦ (ξ v : AddCircle r))) s t)
        (x - realShift e' r 1 (CubicalCochain.coboundary e' 0 ξ))
        ∂(Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) =
      ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) *
        gaugeAverage e' r 0 (slabCharge spin s) (cfibreDensity e' r 1 fun E ↦ G E *
          (l.map fun i ↦ insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i) (A i)
            (fun v ↦ (AddCircle.equivIco r 0 (b v) : ℝ)) 0 E).prod s t) x := by
  have hr : 0 < r := Fact.out
  have hpos : (0 : ℝ) < r ^ Fintype.card (CubicalCell Y (Fin n) 0) := pow_pos hr _
  have hstep (ξ : CubicalCell Y (Fin n) 0 → ℝ) (E : CubicalCell Y (Fin n) 1 → ℝ) :
      ((l.map fun i ↦ insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i) (A i)
        (fun v ↦ (AddCircle.equivIco r 0 ((ξ v : AddCircle r) + b v) : ℝ)) 0 E).prod *
          fockWeight (slabModePhase spin fun v ↦ (ξ v : AddCircle r))) s t =
        gaugeCharacter r (slabCharge spin s) ξ *
          (l.map fun i ↦ insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i) (A i)
            (fun v ↦ (AddCircle.equivIco r 0 (b v) : ℝ)) 0 E).prod s t := by
    let ā : CubicalCell Y (Fin n) 0 → ℝ := fun v ↦ (AddCircle.equivIco r 0 (b v) : ℝ)
    let a : CubicalCell Y (Fin n) 0 → ℝ := fun v ↦
      (AddCircle.equivIco r 0 ((ξ v : AddCircle r) + b v) : ℝ) - ā v
    have h1 : (fun v ↦ (AddCircle.equivIco r 0 ((ξ v : AddCircle r) + b v) : ℝ)) = ā + a := by
      funext v
      simp only [a, Pi.add_apply, add_sub_cancel]
    have h2 : (fun v ↦ (a v : AddCircle r)) = fun v ↦ (ξ v : AddCircle r) := by
      funext v
      simp only [a, ā, AddCircle.coe_sub, AddCircle.coe_equivIco, add_sub_cancel_right]
    have hz : slabModePhase spin (0 : CubicalCell Y (Fin n) 0 → AddCircle r) =
        fun _ ↦ 1 := by funext m; simp [slabModePhase]
    have hp := list_prod_insStepMatrix_add e' l ev hrq cl yJ hcl L k hk A ā a 0 E
    simp only [zero_add, hz, fockWeight_one, Matrix.mul_one, h2] at hp
    rw [h1, hp, fockWeight, Matrix.diagonal_mul,
      prod_slabModePhase_eq_phaseCharacter, phaseCharacter_coe]
  have hfun (ξ : CubicalCell Y (Fin n) 0 → ℝ) :
      cfibreDensity e' r 1 (fun E ↦ G E *
          ((l.map fun i ↦ insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i) (A i)
            (fun v ↦ (AddCircle.equivIco r 0 ((ξ v : AddCircle r) + b v) : ℝ)) 0 E).prod *
              fockWeight (slabModePhase spin fun v ↦ (ξ v : AddCircle r))) s t)
          (x - realShift e' r 1 (CubicalCochain.coboundary e' 0 ξ)) =
        gaugeCharacter r (slabCharge spin s) ξ * cfibreDensity e' r 1 (fun E ↦ G E *
          (l.map fun i ↦ insStepMatrix (r := r) e' spin ev (cl i) (L i) (k i) (A i)
            (fun v ↦ (AddCircle.equivIco r 0 (b v) : ℝ)) 0 E).prod s t)
          (x - realShift e' r 1 (CubicalCochain.coboundary e' 0 ξ)) := by
    rw [← cfibreDensity_const_mul hr.ne']
    congr 1
    funext E
    rw [hstep, mul_left_comm]
  rw [integral_congr_ae (ae_of_all _ hfun), gaugeAverage, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_mul,
    volume_pi, Measure.restrict_pi_pi]

end SlabProduct

section DisjointLinks
variable {S₁ S₂ S₀ : Type*} [Fintype S₁] [Fintype S₂] [Fintype S₀]
  (ι₁ : S₁ ↪ S₀) (ι₂ : S₂ ↪ S₀)

/-- Restricting an extension from a disjoint link family gives zero. -/
theorem linkRestriction_linkInclusion_of_disjoint (hd : ∀ i j, ι₁ i ≠ ι₂ j)
    (v : EuclideanSpace ℝ S₂) : linkRestriction ι₁ (linkInclusion ι₂ v) = 0 := by
  ext i
  change linkInclusion ι₂ v (ι₁ i) = 0
  exact linkInclusion_apply_of_notMem ι₂ v (fun ⟨j, hj⟩ ↦ hd i j hj.symm)

variable {K Λ₁ Λ₂ : Type*} [LinearOrder K] [Fintype K] [LinearOrder Λ₁] [Fintype Λ₁]
  [LinearOrder Λ₂] [Fintype Λ₂]

/-- Disjoint link and mode supports make the enlarged normal-form Weyl terms commute.
Only the second coefficient needs to be even. No Gaussian condition is needed for this law. -/
theorem commute_localNormalForm_of_disjoint (emb₁ : Λ₁ ↪ K) (emb₂ : Λ₂ ↪ K)
    (hlinks : ∀ i j, ι₁ i ≠ ι₂ j)
    (hmodes : Disjoint (Finset.univ.map emb₁) (Finset.univ.map emb₂))
    (δ : EuclideanSpace ℝ S₁) (δ' : EuclideanSpace ℝ S₂)
    (g : EuclideanSpace ℝ S₁ →ᵇ ℂ) (g' : EuclideanSpace ℝ S₂ →ᵇ ℂ)
    (M : Matrix (Finset Λ₁) (Finset Λ₁) ℂ) {N : Matrix (Finset Λ₂) (Finset Λ₂) ℂ}
    (hN : ∀ s t, N s t ≠ 0 → Even (t.card + s.card)) :
    Commute
      ((Lp.weylPair (EuclideanSpace ℝ S₀)
        (EuclideanSpace ℂ (Finset K))).W (linkInclusion ι₁ δ) * (Lp.weylPair (EuclideanSpace ℝ S₀)
        (EuclideanSpace ℂ (Finset K))).M
        (g.compContinuous ⟨linkRestriction ι₁, (linkRestriction ι₁).continuous⟩ •
          const (EuclideanSpace ℝ S₀)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (fockLocalisation K emb₁ M))))
      ((Lp.weylPair (EuclideanSpace ℝ S₀)
        (EuclideanSpace ℂ (Finset K))).W (linkInclusion ι₂ δ') * (Lp.weylPair (EuclideanSpace ℝ S₀)
        (EuclideanSpace ℂ (Finset K))).M
        (g'.compContinuous ⟨linkRestriction ι₂, (linkRestriction ι₂).continuous⟩ •
          const (EuclideanSpace ℝ S₀)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (fockLocalisation K emb₂ N)))) := by
  have hc := (commute_fockLocalisation_of_disjoint emb₁ emb₂ hmodes M hN).map
    (Matrix.toEuclideanCLM (𝕜 := ℂ))
  apply (Lp.weylPair (EuclideanSpace ℝ S₀)
        (EuclideanSpace ℂ (Finset K))).commute_W_mul_M
  · ext1 ξ
    change g (linkRestriction ι₁ (ξ + linkInclusion ι₂ δ')) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (fockLocalisation K emb₁ M) =
      g (linkRestriction ι₁ ξ) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (fockLocalisation K emb₁ M)
    rw [map_add, linkRestriction_linkInclusion_of_disjoint ι₁ ι₂ hlinks, add_zero]
  · ext1 ξ
    change g' (linkRestriction ι₂ (ξ + linkInclusion ι₁ δ)) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (fockLocalisation K emb₂ N) =
      g' (linkRestriction ι₂ ξ) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (fockLocalisation K emb₂ N)
    rw [map_add, linkRestriction_linkInclusion_of_disjoint ι₂ ι₁
      (fun i j ↦ (hlinks j i).symm), add_zero]
  · change _ = _
    ext1 ξ
    simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply]
    change (g (linkRestriction ι₁ ξ) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (fockLocalisation K emb₁ M)) *
      (g' (linkRestriction ι₂ ξ) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (fockLocalisation K emb₂ N)) =
      (g' (linkRestriction ι₂ ξ) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (fockLocalisation K emb₂ N)) *
      (g (linkRestriction ι₁ ξ) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (fockLocalisation K emb₁ M))
    rw [smul_mul_smul_comm, smul_mul_smul_comm, hc.eq,
      mul_comm (g (linkRestriction ι₁ ξ)) (g' (linkRestriction ι₂ ξ))]

end DisjointLinks

section EnlargedLocal
variable {n : ℕ} {J₁ J₂ spin S₁ S₂ S₀ K : Type*}
  [Fintype J₁] [Fintype J₂] [Fintype spin] [Fintype S₁] [Fintype S₂] [Fintype S₀]
  [LinearOrder (J₁ × Fin 2 × spin)] [LinearOrder (J₂ × Fin 2 × spin)]
  [LinearOrder K] [Fintype K] {q : ℝ}
  {y₁ : J₁ → Fin n → ℤ} {y₂ : J₂ → Fin n → ℤ}
  {L₁ : S₁ → (Fin n → ℤ) × Fin n} {L₂ : S₂ → (Fin n → ℤ) × Fin n}
  {s₀ : S₀ → CubicalCell (Fin n → ℤ) (Fin n) (0 + 1)}

/-- An enlarged local Weyl operator commutes with a normal form on disjoint links and modes.
The local operator's gauge grading supplies the evenness of its Fock coefficients. -/
theorem commute_localNormalForm_weylEnlargement (hs₀ : Function.Injective s₀) (hq : 0 < q)
    (ι₁ : S₁ ↪ S₀) (ι₂ : S₂ ↪ S₀)
    (h₂ : ∀ σ, s₀ (ι₂ σ) = linkEquiv (L₂ σ))
    (emb₁ : (J₁ × Fin 2 × spin) ↪ K) (emb₂ : (J₂ × Fin 2 × spin) ↪ K)
    (hlinks : ∀ i j, ι₁ i ≠ ι₂ j)
    (hmodes : Disjoint (Finset.univ.map emb₁) (Finset.univ.map emb₂))
    (δ : EuclideanSpace ℝ S₁) (g : EuclideanSpace ℝ S₁ →ᵇ ℂ)
    (M : Matrix (Finset (J₁ × Fin 2 × spin)) (Finset (J₁ × Fin 2 × spin)) ℂ)
    {y : Lp (EuclideanSpace ℂ (Finset (J₂ × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ S₂)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J₂ × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ S₂))}
    (hy : y ∈ localWeylAlgebra 0 q
      (fun m : J₂ × Fin 2 × spin ↦ vertexEquiv (y₂ m.1)) modeCharge
      (fun σ ↦ linkEquiv (L₂ σ))) :
    Commute ((Lp.weylPair (EuclideanSpace ℝ S₀)
        (EuclideanSpace ℂ (Finset K))).W (linkInclusion ι₁ δ) * (Lp.weylPair (EuclideanSpace ℝ S₀)
        (EuclideanSpace ℂ (Finset K))).M
      (g.compContinuous ⟨linkRestriction ι₁, (linkRestriction ι₁).continuous⟩ •
        const (EuclideanSpace ℝ S₀) (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (fockLocalisation K emb₁ M))))
      (weylEnlargement 0 q (fun σ ↦ linkEquiv (L₂ σ)) ι₂ emb₂ y) := by
  generalize hA : (Lp.weylPair (EuclideanSpace ℝ S₀)
    (EuclideanSpace ℂ (Finset K))).W (linkInclusion ι₁ δ) *
      (Lp.weylPair (EuclideanSpace ℝ S₀) (EuclideanSpace ℂ (Finset K))).M
        (g.compContinuous ⟨linkRestriction ι₁, (linkRestriction ι₁).continuous⟩ •
          const (EuclideanSpace ℝ S₀) (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (fockLocalisation K emb₁ M))) = A
  refine WeylPair.subalgebra_induction
    (Lp.weylPair (EuclideanSpace ℝ S₂) (EuclideanSpace ℂ (Finset (J₂ × Fin 2 × spin))))
    (p := fun y ↦ Commute A
      (weylEnlargement 0 q (fun σ ↦ linkEquiv (L₂ σ)) ι₂ emb₂ y))
    (fun δ' g' Υ' hg' hΥ' hδ₀' ↦ ?_)
    (fun y hy z hz ihy ihz ↦ ?_) (fun a y hy ih ↦ ?_) hy
  · let N := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm Υ'
    have hδ' : HasIntegerCharge 0 q (fun σ ↦ linkEquiv (L₂ σ)) δ' := by
      by_cases h0 : Υ' = 0
      · rw [hδ₀' h0]
        exact fun l ↦ ⟨0, by simp⟩
      · exact hasIntegerCharge_of_mem_gaugeGrading (k := 0)
          (s := fun σ ↦ linkEquiv (L₂ σ)) (δ := δ') (Υ := Υ') q
          (fun m : J₂ × Fin 2 × spin ↦ vertexEquiv (y₂ m.1)) modeCharge hΥ' h0
    have he := weylEnlargement_W_mul_M (k := 0)
      (s := fun σ ↦ linkEquiv (L₂ σ)) (s' := s₀) (δ := δ') (g := g')
      hs₀ hq ι₂ h₂ emb₂ hg' hδ' N
    simp only [N, StarAlgEquiv.apply_symm_apply] at he
    have hN (C D : Finset (J₂ × Fin 2 × spin)) (h : N C D ≠ 0) :
        Even (D.card + C.card) := by
      simpa only [Nat.add_comm] using even_of_mem_gaugeGrading_modeCharge
        (n := n) (J := J₂) (spin := spin) (S := S₂) (yJ := y₂) (L := L₂) (δ := δ')
        hq.ne' hΥ' C D h
    have hc := commute_localNormalForm_of_disjoint (N := N)
      ι₁ ι₂ emb₁ emb₂ hlinks hmodes δ δ' g g' M hN
    subst A
    exact (congrArg (Commute _) he).mpr hc
  · exact (congrArg (Commute A)
      (weylEnlargement_add
        (site := fun m : J₂ × Fin 2 × spin ↦ vertexEquiv (y₂ m.1))
        (c := modeCharge) hs₀ hq ι₂ h₂ emb₂ hy hz)).mpr (ihy.add_right ihz)
  · exact (congrArg (Commute A)
      (weylEnlargement_smul
        (site := fun m : J₂ × Fin 2 × spin ↦ vertexEquiv (y₂ m.1))
        (c := modeCharge) hs₀ hq ι₂ h₂ emb₂ a hy)).mpr (ih.smul_right a)

/-- Arbitrary local Weyl operators commute after enlargement onto disjoint links and modes.
The parity of the Fock coefficients follows from their gauge grades. -/
theorem commute_weylEnlargement (hs₀ : Function.Injective s₀) (hq : 0 < q)
    (ι₁ : S₁ ↪ S₀) (ι₂ : S₂ ↪ S₀)
    (h₁ : ∀ σ, s₀ (ι₁ σ) = linkEquiv (L₁ σ))
    (h₂ : ∀ σ, s₀ (ι₂ σ) = linkEquiv (L₂ σ))
    (emb₁ : (J₁ × Fin 2 × spin) ↪ K) (emb₂ : (J₂ × Fin 2 × spin) ↪ K)
    (hlinks : ∀ i j, ι₁ i ≠ ι₂ j)
    (hmodes : Disjoint (Finset.univ.map emb₁) (Finset.univ.map emb₂))
    {x : Lp (EuclideanSpace ℂ (Finset (J₁ × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ S₁)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J₁ × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ S₁))}
    {y : Lp (EuclideanSpace ℂ (Finset (J₂ × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ S₂)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J₂ × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ S₂))}
    (hx : x ∈ localWeylAlgebra 0 q
      (fun m : J₁ × Fin 2 × spin ↦ vertexEquiv (y₁ m.1)) modeCharge
      (fun σ ↦ linkEquiv (L₁ σ)))
    (hy : y ∈ localWeylAlgebra 0 q
      (fun m : J₂ × Fin 2 × spin ↦ vertexEquiv (y₂ m.1)) modeCharge
      (fun σ ↦ linkEquiv (L₂ σ))) :
    Commute (weylEnlargement 0 q (fun σ ↦ linkEquiv (L₁ σ)) ι₁ emb₁ x)
      (weylEnlargement 0 q (fun σ ↦ linkEquiv (L₂ σ)) ι₂ emb₂ y) := by
  refine (WeylPair.subalgebra_induction
    (Lp.weylPair (EuclideanSpace ℝ S₁) (EuclideanSpace ℂ (Finset (J₁ × Fin 2 × spin))))
    (p := fun x ↦ ∀ y, y ∈ localWeylAlgebra 0 q
      (fun m : J₂ × Fin 2 × spin ↦ vertexEquiv (y₂ m.1)) modeCharge
      (fun σ ↦ linkEquiv (L₂ σ)) → Commute
        (weylEnlargement 0 q (fun σ ↦ linkEquiv (L₁ σ)) ι₁ emb₁ x)
        (weylEnlargement 0 q (fun σ ↦ linkEquiv (L₂ σ)) ι₂ emb₂ y))
    (fun δ g Υ hg hΥ hδ₀ y hy ↦ ?_)
    (fun x hx z hz ihx ihz y hy ↦ ?_)
    (fun a x hx ih y hy ↦ ?_) hx) y hy
  · let M := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm Υ
    have hδ : HasIntegerCharge 0 q (fun σ ↦ linkEquiv (L₁ σ)) δ := by
      by_cases h0 : Υ = 0
      · rw [hδ₀ h0]
        exact fun l ↦ ⟨0, by simp⟩
      · exact hasIntegerCharge_of_mem_gaugeGrading (k := 0)
          (s := fun σ ↦ linkEquiv (L₁ σ)) (δ := δ) (Υ := Υ) q
          (fun m : J₁ × Fin 2 × spin ↦ vertexEquiv (y₁ m.1)) modeCharge hΥ h0
    have he := weylEnlargement_W_mul_M (k := 0)
      (s := fun σ ↦ linkEquiv (L₁ σ)) (s' := s₀) (δ := δ) (g := g)
      hs₀ hq ι₁ h₁ emb₁ hg hδ M
    simp only [M, StarAlgEquiv.apply_symm_apply] at he
    have hc := commute_localNormalForm_weylEnlargement hs₀ hq ι₁ ι₂ h₂ emb₁ emb₂
      hlinks hmodes δ g M hy
    exact (congrArg (fun T ↦ Commute T
      (weylEnlargement 0 q (fun σ ↦ linkEquiv (L₂ σ)) ι₂ emb₂ y)) he).mpr hc
  · exact (congrArg (fun T ↦ Commute T
      (weylEnlargement 0 q (fun σ ↦ linkEquiv (L₂ σ)) ι₂ emb₂ y))
      (weylEnlargement_add
        (site := fun m : J₁ × Fin 2 × spin ↦ vertexEquiv (y₁ m.1))
        (c := modeCharge) hs₀ hq ι₁ h₁ emb₁ hx hz)).mpr
        ((ihx y hy).add_left (ihz y hy))
  · exact (congrArg (fun T ↦ Commute T
      (weylEnlargement 0 q (fun σ ↦ linkEquiv (L₂ σ)) ι₂ emb₂ y))
      (weylEnlargement_smul
        (site := fun m : J₁ × Fin 2 × spin ↦ vertexEquiv (y₁ m.1))
        (c := modeCharge) hs₀ hq ι₁ h₁ emb₁ a hx)).mpr ((ih y hy).smul_left a)

variable {X : Type*} [AddCommGroup X] [Fintype X] {e : Fin n → X} {r : ℝ}
  {φ : (Fin n → ℤ) → X} [MeasurableSpace (Finset K)]
  [MeasurableSingletonClass (Finset K)]

omit [Fintype S₀] in
/-- Disjoint local Weyl elements commute in the actual quotient slice realisation.
The shared gauge grading is constructed from the two disjoint mode embeddings. -/
theorem commute_sliceRealisation_of_disjoint [Finite S₀] (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs₀ : Function.Injective fun σ ↦
      (⟨φ (s₀ σ).site, (s₀ σ).dirs⟩ : CubicalCell X (Fin n) (0 + 1)))
    (hrq : r * q = 2 * Real.pi)
    (ι₁ : S₁ ↪ S₀) (ι₂ : S₂ ↪ S₀)
    (h₁ : ∀ σ, s₀ (ι₁ σ) = linkEquiv (L₁ σ))
    (h₂ : ∀ σ, s₀ (ι₂ σ) = linkEquiv (L₂ σ))
    (emb₁ : (J₁ × Fin 2 × spin) ↪ K) (emb₂ : (J₂ × Fin 2 × spin) ↪ K)
    (hlinks : ∀ i j, ι₁ i ≠ ι₂ j)
    (hmodes : Disjoint (Finset.univ.map emb₁) (Finset.univ.map emb₂))
    {x : Lp (EuclideanSpace ℂ (Finset (J₁ × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ S₁)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J₁ × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ S₁))}
    {y : Lp (EuclideanSpace ℂ (Finset (J₂ × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ S₂)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J₂ × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ S₂))}
    (hx : x ∈ localWeylAlgebra 0 q
      (fun m : J₁ × Fin 2 × spin ↦ vertexEquiv (y₁ m.1)) modeCharge
      (fun σ ↦ linkEquiv (L₁ σ)))
    (hy : y ∈ localWeylAlgebra 0 q
      (fun m : J₂ × Fin 2 × spin ↦ vertexEquiv (y₂ m.1)) modeCharge
      (fun σ ↦ linkEquiv (L₂ σ))) :
    Commute
      (sliceRealisation (k := 0) e K hr φ (fun σ ↦ linkEquiv (L₁ σ)) emb₁ q x)
      (sliceRealisation (k := 0) e K hr φ (fun σ ↦ linkEquiv (L₂ σ)) emb₂ q y) := by
  classical
  let := Fintype.ofFinite S₀
  have hq : 0 < q := pos_of_mul_pos_right (hrq.symm ▸ Real.two_pi_pos) hr.le
  have hs : Function.Injective s₀ := fun a b hab ↦
    hs₀ (congrArg (fun z : CubicalCell (Fin n → ℤ) (Fin n) (0 + 1) ↦
      (⟨φ z.site, z.dirs⟩ : CubicalCell X (Fin n) (0 + 1))) hab)
  have hm (a : J₁ × Fin 2 × spin) (b : J₂ × Fin 2 × spin) : emb₁ a ≠ emb₂ b := by
    intro hab
    exact Finset.disjoint_left.1 hmodes
      (Finset.mem_map.2 ⟨a, Finset.mem_univ _, rfl⟩)
      (Finset.mem_map.2 ⟨b, Finset.mem_univ _, hab.symm⟩)
  have hi := emb₁.injective.sumElim emb₂.injective hm
  let sites : K → CubicalCell (Fin n → ℤ) (Fin n) 0 := Function.extend (Sum.elim emb₁ emb₂)
    (Sum.elim (fun m : J₁ × Fin 2 × spin ↦ vertexEquiv (y₁ m.1))
      (fun m : J₂ × Fin 2 × spin ↦ vertexEquiv (y₂ m.1))) (fun _ ↦ vertexEquiv 0)
  let charges : K → ℤ := Function.extend (Sum.elim emb₁ emb₂)
    (Sum.elim (modeCharge (J := J₁) (s := spin)) (modeCharge (J := J₂) (s := spin)))
    (fun _ ↦ 0)
  have hsite₁ (m : J₁ × Fin 2 × spin) : sites (emb₁ m) = vertexEquiv (y₁ m.1) :=
    hi.extend_apply _ _ (Sum.inl m)
  have hsite₂ (m : J₂ × Fin 2 × spin) : sites (emb₂ m) = vertexEquiv (y₂ m.1) :=
    hi.extend_apply _ _ (Sum.inr m)
  have hcharge₁ (m : J₁ × Fin 2 × spin) : charges (emb₁ m) = modeCharge m :=
    hi.extend_apply _ _ (Sum.inl m)
  have hcharge₂ (m : J₂ × Fin 2 × spin) : charges (emb₂ m) = modeCharge m :=
    hi.extend_apply _ _ (Sum.inr m)
  have hx' := weylEnlargement_mem (site'' := sites) (c'' := charges)
    hs hq ι₁ h₁ emb₁ hsite₁ hcharge₁ hx
  have hy' := weylEnlargement_mem (site'' := sites) (c'' := charges)
    hs hq ι₂ h₂ emb₂ hsite₂ hcharge₂ hy
  have hc := commute_weylEnlargement hs hq ι₁ ι₂ h₁ h₂ emb₁ emb₂ hlinks hmodes hx hy
  have he := congrArg (sliceRealisation (k := 0) e K hr φ s₀
    (Function.Embedding.refl K) q) hc.eq
  rw [sliceRealisation_mul _ hr hφ hs₀ hrq hx' hy',
    sliceRealisation_mul _ hr hφ hs₀ hrq hy' hx',
    sliceRealisation_weylEnlargement hr hφ hs₀ hrq ι₁ h₁ emb₁ hx,
    sliceRealisation_weylEnlargement hr hφ hs₀ hrq ι₂ h₂ emb₂ hy] at he
  exact he

end EnlargedLocal

end AbelianGauge
