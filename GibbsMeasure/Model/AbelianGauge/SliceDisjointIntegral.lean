/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceDisjointTrace
public import GibbsMeasure.Model.AbelianGauge.SliceDisjointKernel

/-!
# Maxwell integrals of disjoint kernel insertions

Every slab may carry any finite disjoint family, including the empty family. Unfolding
retains each local lift, one temporal phase, all flux sectors, and the magnetic character
of the lower slice. The printed operator traces remain the C10-MT obligation.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain AffineSignedPerm ExteriorAlgebra
open scoped InnerProductSpace

namespace AbelianGauge

variable {T Y α spin : Type*} [AddCommGroup T] [AddCommGroup Y]
  [DecidableEq T] [DecidableEq Y] [Fintype T] [Fintype Y]
  [Fintype spin] [DecidableEq spin] {n : ℕ} (τ : T) (e' : Fin n → Y) {r : ℝ}

/-- Disjoint chamber insertions in a configuration give the slab transfer weight.
The temporal seam is included in the local potentials, and one full temporal phase
remains on each slab. The scalar retains every inverse local electric density. -/
theorem berezin_mul_list_prod_chamberInsKernel_eq_sliceInsTransferWeight {k : ℕ}
    (e : Fin (k + 2) ≃ T) (he : ∀ i, e (finRotate (k + 2) i) + τ = e i)
    {γ : Fin (n + 1) → Matrix spin spin ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    {ev : spin → ℝ} (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ))
    (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1)))
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    (c : Configuration (timeSteps τ e') r 1)
    [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × spin)]
    {q : ℝ} (hrq : r * q = 2 * Real.pi)
    {ε : spin → ℤˣ} (hε : ∀ σ, ((ε σ : ℤ) : ℝ) = ev σ)
    {J S P : α → Type*} [∀ a, Fintype (J a)] [∀ a, Fintype (S a)]
    [∀ a, LinearOrder (J a × Fin 2 × spin)] [∀ a, AddCommGroup (P a)]
    (l : Fin (k + 2) → List α) (cl : ∀ a, J a ↪ SlabLabel n Y)
    (hc : ∀ a j, (cl a j).2.1.right⁻¹ 0 = 0)
    (hd : ∀ i, (l i).Pairwise fun a b ↦ ∀ x y, cl a x ≠ cl b y)
    (t : ∀ a, P a →+ (J a → ℝ)) (d : ∀ a, P a →+ (S a → ℝ))
    (kr : ∀ a, (S a → ℝ) → (S a → ℝ) →
      Matrix (Finset (J a × Fin 2 × spin)) (Finset (J a × Fin 2 × spin)) ℂ)
    (hkr : ∀ a A' A I I', kr a A' A I I' ≠ 0 → Even (I'.card + I.card))
    (A' A : Fin (k + 2) → ∀ a, S a → ℝ) (z : Fin (k + 2) → ∀ a, P a)
    (ha : ∀ i a j, ((t a (z i a) j : ℝ) : AddCircle r) =
      temporalPhase τ e' r (e i) c (vertexEquiv (cl a j).1) +
        if e i = t₀ then ((r / 2 : ℝ) : AddCircle r) else 0) :
    let emb := fun a ↦ revLinkModeEmb (s := spin) (cl a)
    let Λ := fun a ↦ Finset.univ.map (emb a)
    let K := fun i a ↦
      fockWeight (fun m ↦ Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ)) *
        fockMap (emb a) (kr a (A' i a) (A i a + d a (z i a))) *
        fockWeight (fun m ↦ -Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ))
    berezin (Pi.basisFun ℂ _)
        (IsNilpotent.exp (gaussianForm (chamberDirac (timeHom τ e') γ w ρ M
          (slabBackground bgs t₀ * linkField c))) *
          (List.ofFn fun i ↦ ((l i).map fun a ↦ chamberInsKernel (timeHom τ e')
            (fun j ↦ lowerChamber (e i) (cl a j)) (fun _ ↦ Fin.last (n + 1))
              1 ε w ρ q (t a) (d a) (kr a) (A' i a) (A i a) (z i a)).prod).prod) =
      (∏ i, ((l i).map fun a ↦ (((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1
        (A' i a σ - A i a σ - d a (z i a) σ))⁻¹ : ℝ) : ℂ)).prod) *
        sliceInsTransferWeight τ e' r e (slabMatrix τ e' γ w ρ M ev bgs)
          (fun t ↦ configurationSlice τ e' r 1 t c) fun i ↦
            ((l i).map fun a ↦ fockTensor (Λ a) (K i a) 1).prod *
              fockWeight (slabModePhase spin (temporalPhase τ e' r (e i) c)) := by
  intro emb Λ K
  set u := slabBackground bgs t₀ * linkField c
  have hr : r ≠ 0 := by
    rintro rfl
    simp only [zero_mul] at hrq
    exact Real.pi_ne_zero (by linarith only [hrq])
  have hqr : 2 * Real.pi / r = q := by
    apply (div_eq_iff hr).2
    linarith only [hrq]
  have hφ (i : Fin (k + 2)) (m : SlabIndex spin n Y ×ₗ Fin 2) :
      linkPhase u (e i) m =
        (if i = e.symm t₀ then -1 else 1) *
          slabModePhase spin (temporalPhase τ e' r (e i) c) m := by
    simp only [u, linkPhase_slabBackground_mul, linkPhase_linkField, ← e.eq_symm_apply]
  have hexp (x : ℝ) : ((AddCircle.toCircle (x : AddCircle r) : Circle) : ℂ) =
      Complex.exp (Complex.I * ((q * x : ℝ) : ℂ)) := by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, hqr]
    push_cast
    ring_nf
  have hu (i : Fin (k + 2)) (a : α) (j : J a) :
      ((bondPhase (timeHom τ e') u (lowerChamber (e i) (cl a j)) (Fin.last (n + 1)) :
        Circle) : ℂ) = Complex.exp (Complex.I * ((q * t a (z i a) j : ℝ) : ℂ)) := by
    rw [bondPhase_lowerChamber_last τ e' u (e i) (hc a j), ← hexp, ha i a j, AddCircle.toCircle_add]
    simp only [u, Pi.mul_apply, slabBackground_linkEquiv_zero, linkField_linkEquiv_zero]
    split_ifs with h
    · push_cast
      rw [hexp, show q * (r / 2) = Real.pi by linear_combination hrq / 2, mul_comm Complex.I,
        Complex.exp_pi_mul_I]
      ring
    · simp
  have hB (t' : T) : lowerBlock τ e' γ w ρ M u t' =
      spatialBlock τ e' γ w ρ M (bgs * linkField (configurationSlice τ e' r 1 t' c)) := by
    rw [lowerBlock_eq_spatialBlock]
    congr 1
    funext b
    obtain ⟨⟨y, j⟩, rfl⟩ := linkEquiv.surjective b
    simp only [u, Pi.mul_apply, spatialCell_linkEquiv, slabBackground_linkEquiv_succ,
      ← linkField_spatialCell]
  have hτ (i : Fin (k + 2)) : e ((finRotate (k + 2)).symm i) = e i + τ := by
    have := he ((finRotate (k + 2)).symm i)
    rwa [Equiv.apply_symm_apply, eq_comm] at this
  refine (berezin_exp_gaussianForm_chamberDirac_mul_list_prod_chamberInsKernel_eq_trace
    τ e e' u γ w ρ M he hγ hγγ hγ0 hev hw0 hwl hρ
    (fun i ↦ slabModePhase spin (temporalPhase τ e' r (e i) c)) (e.symm t₀) hφ hε
    l cl hc hd q t d kr hkr A' A z hu).trans ?_
  dsimp only [sliceInsTransferWeight]
  refine congrArg _ (congrArg trace (congrArg List.prod (congrArg List.ofFn
    (funext fun i ↦ ?_))))
  rw [hB, hB, hτ]
  simp only [slabMatrix, K, Λ, emb, Matrix.mul_assoc]


omit [DecidableEq Y] [DecidableEq spin] in
/-- With zero temporal phase, the insertion step is its inverse electric density times
one localized crossing matrix. The temporal phase may then be applied once per slab. -/
theorem insStepMatrix_zero_eq_smul_fockTensor
    {J S : Type*} [Fintype J] [Fintype S] [LinearOrder (J × Fin 2 × spin)]
    (ev : spin → ℝ) (cl : J ↪ SlabLabel n Y) (L : S → (Fin n → ℤ) × Fin n)
    (kr : (S → ℝ) → (S → ℝ) →
      Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ)
    (A : CubicalCell Y (Fin n) 1 → ℝ) (ā : CubicalCell Y (Fin n) 0 → ℝ)
    (E : CubicalCell Y (Fin n) 1 → ℝ) :
    let Λ := Finset.univ.map (revLinkModeEmb (s := spin) cl)
    let K := kr
      (fun σ ↦ (A + coboundary e' 0 ā + E)
        (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2)))
      (fun σ ↦ (A + coboundary e' 0 ā)
        (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2)))
    insStepMatrix (r := r) e' spin ev cl L kr A ā 0 E =
      (((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1
        (E (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2))))⁻¹ : ℝ) : ℂ) •
        fockTensor Λ
          (fockWeight (fun m ↦ Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ)) *
            fockMap (revLinkModeEmb cl) K *
            fockWeight (fun m ↦ -Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ))) 1 := by
  intro Λ K
  have hzero : slabModePhase spin (0 : CubicalCell Y (Fin n) 0 → AddCircle r) =
      fun _ ↦ 1 := by
    funext m
    simp [slabModePhase]
  change _ • linkInsMatrix ev cl K (slabModePhase spin 0) = _
  apply congrArg (fun M : Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2))
    (Finset (SlabIndex spin n Y ×ₗ Fin 2)) ℂ ↦
      (((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1
        (E (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2))))⁻¹ : ℝ) : ℂ) • M)
  simp only [linkInsMatrix, hzero, fockWeight_one, Matrix.mul_one]
  ext s t
  have hp : ∏ m ∈ s \ Λ, (if m ∈ Λ then (0 : ℂ) else 1) = 1 :=
    Finset.prod_eq_one fun m hm ↦ ite_eq_right (Finset.mem_sdiff.1 hm).2
  dsimp only [Λ] at hp ⊢
  simp only [fockTensor, Matrix.of_apply, fockWeight, Matrix.diagonal_apply,
    Matrix.one_apply, hp]

/-- The Maxwell/Berezin integral of arbitrary disjoint families is their unfolded path
integral. This is the integral step toward the printed mixed trace (C10-MT); the operator
identification and its normalization are separate. No slab is required to be empty. -/
theorem integral_exp_mul_berezin_list_prod_liftRead_eq_integral [Fact (0 < r)] {k : ℕ}
    (e : Fin (k + 2) ≃ T) (he : ∀ i, e (finRotate (k + 2) i) + τ = e i)
    {γ : Fin (n + 1) → Matrix spin spin ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    {ev : spin → ℝ} (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ))
    (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1)))
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × spin)]
    {q : ℝ} (hrq : r * q = 2 * Real.pi)
    {ε : spin → ℤˣ} (hε : ∀ σ, ((ε σ : ℤ) : ℝ) = ev σ)
    {β₀ : Configuration (timeSteps τ e') r 1}
    (hβ₀ : fieldStrength (timeSteps τ e') r 1 β₀ = 0)
    (hβ₀s : linkField β₀ = slabBackground bgs t₀)
    {J S : α → Type*} [∀ a, Fintype (J a)] [∀ a, Fintype (S a)]
    [∀ a, LinearOrder (J a × Fin 2 × spin)]
    (l : T → List α) (cl : ∀ a, J a ↪ SlabLabel n Y)
    (hc : ∀ a j, (cl a j).2.1.right⁻¹ 0 = 0)
    (hdcl : ∀ t, (l t).Pairwise fun a b ↦ ∀ x y, cl a x ≠ cl b y)
    (yJ : ∀ a, J a → Fin n → ℤ)
    (hcl : ∀ a j, (cl a j).1 = Fintype.linearCombination ℤ e' (yJ a j))
    (L : ∀ a, S a → (Fin n → ℤ) × Fin n)
    (hL : ∀ a, Function.Injective fun σ ↦
      (linkEquiv (Fintype.linearCombination ℤ e' (L a σ).1, (L a σ).2) :
        CubicalCell Y (Fin n) 1))
    (hdL : ∀ t, (l t).Pairwise fun a b ↦ ∀ σ υ,
      (linkEquiv (Fintype.linearCombination ℤ e' (L a σ).1, (L a σ).2) :
        CubicalCell Y (Fin n) 1) ≠
      linkEquiv (Fintype.linearCombination ℤ e' (L b υ).1, (L b υ).2))
    (kr : ∀ a, (S a → ℝ) → (S a → ℝ) →
      Matrix (Finset (J a × Fin 2 × spin)) (Finset (J a × Fin 2 × spin)) ℂ)
    (hkr : ∀ a A' A I I', kr a A' A I I' ≠ 0 → Even (I'.card + I.card))
    (hk : ∀ a A' A z, kr a (A' + linkGradient (L a) z) (A + linkGradient (L a) z) *
      fockWeight (modePhase q (siteEval (yJ a)) z) =
        fockWeight (modePhase q (siteEval (yJ a)) z) * kr a A' A)
    (hkm : ∀ a i j, Measurable (Function.uncurry fun A' A ↦ kr a A' A i j))
    {C : α → ℝ} {ε' : ℝ} (hε' : 0 < ε')
    (hkb : ∀ a A' A i j, ‖kr a A' A i j‖ ≤
      C a * Real.exp (-(ε' * ∑ σ, (A' σ - A σ) ^ 2)))
    (t' : T → ℤ) (ht' : ∀ t, t' t • τ = t) {lo hi : T → α → Fin (n + 1) → ℤ}
    (hlo : ∀ t a, lo t a 0 = 2 * t' t - 1) (hhi : ∀ t a, hi t a 0 = 2 * t' t + 3)
    {H : T → α → Set (CubicalCell Y (Fin n) 2)}
    (hH : ∀ t a, ∀ σ ∈ boxCells coordFrame
      (fun i ↦ lo t a i.succ) (fun i ↦ hi t a i.succ) 2,
      (⟨Fintype.linearCombination ℤ e' σ.site, σ.dirs⟩ : CubicalCell Y (Fin n) 2) ∈ H t a)
    (hS : ∀ t a σ, linkEquiv (Fin.cons (t' t + 1) (L a σ).1, (L a σ).2.succ) ∈
        boxCells coordFrame (lo t a) (hi t a) 1 ∧
      linkEquiv (Fin.cons (t' t) (L a σ).1, (L a σ).2.succ) ∈
        boxCells coordFrame (lo t a) (hi t a) 1 ∧
      linkEquiv (Fin.cons (t' t) (L a σ).1, 0) ∈ boxCells coordFrame (lo t a) (hi t a) 1 ∧
      linkEquiv (Fin.cons (t' t) ((L a σ).1 + Pi.single (L a σ).2 1), 0) ∈
        boxCells coordFrame (lo t a) (hi t a) 1)
    (hJ : ∀ t a j, linkEquiv (Fin.cons (t' t) (yJ a j), 0) ∈
      boxCells coordFrame (lo t a) (hi t a) 1)
    {Ā : T → α → Configuration e' r 1 → CubicalCell Y (Fin n) 1 → ℝ}
    (hĀm : ∀ t a, Measurable (Ā t a))
    (hĀ : ∀ t a x b, (Ā t a x b : AddCircle r) =
      phase e' r 1 (x + configurationSlice τ e' r 1 t β₀) b)
    (hĀF : ∀ t a x, ∀ σ ∈ H t a,
      coboundary e' 1 (Ā t a x) σ = fieldStrength e' r 1 x σ)
    (β : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ) :
    let h := fun t (p : Configuration e' r 1 × (CubicalCell Y (Fin n) 0 → ℝ))
      (i j : Finset (SlabIndex spin n Y ×ₗ Fin 2)) (E : CubicalCell Y (Fin n) 1 → ℝ) ↦
      (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) *
        Complex.exp ((∑ σ, temporalSlice t β σ * E σ : ℝ) * Complex.I) *
        (((l t).map fun a ↦ insStepMatrix (r := r) e' spin ev (cl a) (L a) (kr a)
          (Ā t a p.1)
          (fun v ↦ (AddCircle.equivIco r 0 ((p.2 v : AddCircle r) +
            temporalPhase τ e' r t β₀ v) : ℝ)) 0 E).prod *
            fockWeight (slabModePhase spin fun v ↦ (p.2 v : AddCircle r))) i j
    ∫ c : Configuration (timeSteps τ e') r 1,
      (Real.exp (-(∑ σ, fieldStrength (timeSteps τ e') r 1 c σ ^ 2) / 2) : ℂ) *
        Complex.exp ((∑ σ, β σ * fieldStrength (timeSteps τ e') r 1 c σ : ℝ) * Complex.I) *
        berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm
          (chamberDirac (timeHom τ e') γ w ρ M (slabBackground bgs t₀ * linkField c))) *
          (List.ofFn fun i ↦ ((l (e i)).map fun a ↦ liftRead (timeHom τ e')
            (latticeInsKernel (timeHom τ e') (fun j ↦ lowerChamber (e i) (cl a j))
              (fun _ ↦ Fin.last (n + 1)) 1 ε w ρ q (t' (e i)) (L a) (yJ a) (kr a))
                (c + β₀)).prod).prod) =
      ∫ p, ((∏ t, Real.exp (-(∑ σ, fieldStrength e' r 1 (p.1 t) σ ^ 2) / 2) : ℝ) : ℂ) *
        sliceInsTransferWeight τ e' r e (slabMatrix τ e' γ w ρ M ev bgs) p.1 fun i ↦
          Complex.exp ((∑ σ, spatialSlice (e i) β σ *
            fieldStrength e' r 1 (p.1 (e i)) σ : ℝ) * Complex.I) •
            Matrix.of fun a b ↦ cfibreDensity e' r 1
              (h (e i) (p.1 (e i), fun v ↦ p.2 (e i, v)) a b)
              (p.1 (e i + τ) - p.1 (e i) -
                realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (e i, v)))
        ∂((Measure.pi fun _ : T ↦ (volume : Measure (Configuration e' r 1))).prod
          (Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)) := by
  intro h
  have hr : 0 < r := Fact.out
  let lift : T → (CubicalCell Y (Fin n) 0 → AddCircle r) → CubicalCell Y (Fin n) 0 → ℝ :=
    fun t θ v ↦ (AddCircle.equivIco r 0 (θ v + temporalPhase τ e' r t β₀ v) : ℝ)
  let u : T → Configuration e' r 1 → ℂ := fun t x ↦
    Complex.exp ((∑ σ, spatialSlice t β σ * fieldStrength e' r 1 x σ : ℝ) * Complex.I)
  let χ : T → (CubicalCell Y (Fin n) 1 → ℝ) → ℂ := fun t E ↦
    Complex.exp ((∑ b, temporalSlice t β b * E b : ℝ) * Complex.I)
  let Φ := fun t (z : (Configuration e' r 1 × Configuration e' r 1) ×
      (CubicalCell Y (Fin n) 0 → AddCircle r)) (E : CubicalCell Y (Fin n) 1 → ℝ) ↦
    (u t z.1.1 * χ t E) •
      (((l t).map fun a ↦ insStepMatrix (r := r) e' spin ev (cl a) (L a) (kr a)
        (Ā t a z.1.1) (lift t z.2) 0 E).prod * fockWeight (slabModePhase spin z.2))
  have h0s (t : T) : spatialSlice t (0 : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ) = 0 := rfl
  have h0t (t : T) : temporalSlice t (0 : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ) = 0 := rfl
  have hev1 (σ : spin) : |ev σ| ≤ 1 := by rcases hev σ with h | h <;> simp [h]
  choose D hD hη hbound using fun t ↦
    exists_norm_exp_mul_list_prod_insStepMatrix_apply_le e' hev1 (l t) cl L hL (hdL t)
      hε' hkb (temporalSlice t β)
  obtain ⟨CN, hCN⟩ := exists_norm_slabMatrix_le τ e' (r := r) γ w ρ M ev bgs
  have hΦm (t : T) (a b) : Measurable (Function.uncurry fun z E ↦ Φ t z E a b) := by
    have hu : Measurable fun p : ((Configuration e' r 1 × Configuration e' r 1) ×
        (CubicalCell Y (Fin n) 0 → AddCircle r)) × (CubicalCell Y (Fin n) 1 → ℝ) ↦
          u t p.1.1.1 :=
      Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (Finset.measurable_sum _
        fun σ _ ↦ measurable_const.mul ((measurable_pi_apply σ).comp
          (measurable_fieldStrength.comp (measurable_fst.comp (measurable_fst.comp
            measurable_fst)))))).mul_const _)
    have hχ : Measurable fun p : ((Configuration e' r 1 × Configuration e' r 1) ×
        (CubicalCell Y (Fin n) 0 → AddCircle r)) × (CubicalCell Y (Fin n) 1 → ℝ) ↦ χ t p.2 :=
      (by fun_prop : Continuous fun E : CubicalCell Y (Fin n) 1 → ℝ ↦
        Complex.exp ((∑ b, temporalSlice t β b * E b : ℝ) * Complex.I)).measurable.comp
          measurable_snd
    exact (hu.mul hχ).mul (measurable_list_prod_insStepMatrix_apply e' (l t) ev cl L hkm
      (fun a ↦ (hĀm t a).comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
      (fun _ ↦ measurable_pi_iff.2 fun v ↦ measurable_subtype_coe.comp
        ((AddCircle.measurableEquivIco r 0).measurable.comp
          (((measurable_pi_apply v).comp (measurable_snd.comp measurable_fst)).add_const _)))
      (measurable_snd.comp measurable_fst) measurable_snd a b)
  let modes := Finset (SlabIndex spin n Y ×ₗ Fin 2)
  have hdom (t : T) (z : (Configuration e' r 1 × Configuration e' r 1) ×
      (CubicalCell Y (Fin n) 0 → AddCircle r)) (E : CubicalCell Y (Fin n) 1 → ℝ) :
      ∑ a, ∑ b, ‖(Real.exp (-(∑ υ, (E υ + temporalSlice t
        (0 : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ) υ) ^ 2) / 2) : ℂ) * Φ t z E a b‖ ≤
        ((Fintype.card modes : ℝ) ^ 2 * ∑ t, D t) *
          Real.exp (-(min ε' (1 / 2) * ∑ b, E b ^ 2)) := by
    have hb a b := hbound t (fun a ↦ Ā t a z.1.1) (fun _ ↦ lift t z.2) z.2 E a b
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at hb
    simp only [Φ, u, χ, h0t, Pi.zero_apply, add_zero, Matrix.smul_apply, smul_eq_mul,
      norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_one]
    calc
      _ ≤ ∑ _a : modes, ∑ _b : modes,
          D t * Real.exp (-(min ε' (1 / 2) * ∑ b, E b ^ 2)) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hb a b
      _ = (Fintype.card modes : ℝ) ^ 2 * D t *
          Real.exp (-(min ε' (1 / 2) * ∑ b, E b ^ 2)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        gcongr
        exact Finset.single_le_sum (fun t _ ↦ hD t) (Finset.mem_univ t)
  have key := integral_exp_mul_sliceInsTransferWeight_eq_integral_of_le (τ := τ) hr e
    (fun I I' ↦ measurable_slabMatrix_apply τ e' γ w ρ M ev bgs I I') hCN 0 hΦm
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun t _ ↦ hD t))
    (by positivity : (0 : ℝ) < min ε' (1 / 2)) hdom
  simp only [Φ, u, χ, lift, h0s, h0t, Pi.zero_apply, add_zero] at key
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_))
    (key.trans (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)))
  swap
  · refine congrArg (_ * ·) (congrArg _ (funext fun i ↦ ?_))
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← cfibreDensity_const_mul hr.ne']
    congr 1
    funext E
    dsimp only [h]
    ring
  beta_reduce
  rw [sliceInsTransferWeight_smul, mul_assoc]
  refine congrArg (_ * ·) (congrArg₂ (· * ·) ?_ ?_)
  · rw [cexp_sum_mul_fieldStrength_eq_prod τ e' β c, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm
  let Ā₀ := fun i a ↦ Ā (e i) a (configurationSlice τ e' r 1 (e i) c)
  let ā₀ := fun i ↦ lift (e i) (temporalPhase τ e' r (e i) c)
  let E := fun i ↦ temporalSlice (e i) (fieldStrength (timeSteps τ e') r 1 c)
  let A' := fun i a σ ↦ (Ā₀ i a + coboundary e' 0 (ā₀ i) + E i)
    (linkEquiv (Fintype.linearCombination ℤ e' (L a σ).1, (L a σ).2))
  let A := fun i a σ ↦ Ā₀ i a
    (linkEquiv (Fintype.linearCombination ℤ e' (L a σ).1, (L a σ).2))
  let z := fun i (_ : α) y ↦ ā₀ i (vertexEquiv (Fintype.linearCombination ℤ e' y))
  have hā (i : Fin (k + 2)) (v : CubicalCell Y (Fin n) 0) :
      (ā₀ i v : AddCircle r) = temporalPhase τ e' r (t' (e i) • τ) (c + β₀) v := by
    rw [ht']
    simp only [ā₀, lift, AddCircle.coe_equivIco, temporalPhase, temporalSlice, map_add,
      Pi.add_apply]
  have hins (i : Fin (k + 2)) (a : α) :
      liftRead (timeHom τ e') (latticeInsKernel (timeHom τ e')
        (fun j ↦ lowerChamber (e i) (cl a j)) (fun _ ↦ Fin.last (n + 1)) 1 ε w ρ q
          (t' (e i)) (L a) (yJ a) (kr a)) (c + β₀) =
      chamberInsKernel (timeHom τ e') (fun j ↦ lowerChamber (e i) (cl a j))
        (fun _ ↦ Fin.last (n + 1)) 1 ε w ρ q (siteEval (yJ a)) (linkGradient (L a))
          (kr a) (A' i a) (A i a) (z i a) := by
    have h := liftRead_latticeInsKernel_eq (p := timeHom τ e')
      (x := fun j ↦ lowerChamber (e i) (cl a j)) (b := fun _ ↦ Fin.last (n + 1)) hr.ne' 1 ε
      w ρ hrq (t' (e i)) (L a) (yJ a) (hk a) c β₀ hβ₀ (Ā₀ := Ā₀ i a) (ā₀ := ā₀ i)
      (fun b ↦ by rw [ht', map_add]; exact hĀ (e i) a _ b) (hā i)
      (fun σ hσ ↦ by rw [ht']; exact hĀF (e i) a _ σ hσ)
      (hlo (e i) a) (hhi (e i) a) (hH (e i) a) (hS (e i) a) (hJ (e i) a)
    rwa [ht'] at h
  have ha (i : Fin (k + 2)) (a : α) (j : J a) :
      ((siteEval (yJ a) (z i a) j : ℝ) : AddCircle r) =
        temporalPhase τ e' r (e i) c (vertexEquiv (cl a j).1) +
          if e i = t₀ then ((r / 2 : ℝ) : AddCircle r) else 0 := by
    have h := coe_siteEval_eq_temporalPhase_add τ e' hr.ne' hβ₀s c (t' (e i))
      (hā i) (yJ a) (cl a) (hcl a) j
    rwa [ht'] at h
  simp only [hins]
  refine (berezin_mul_list_prod_chamberInsKernel_eq_sliceInsTransferWeight τ e' e he
    hγ hγγ hγ0 hev hw0 hwl hρ M bgs t₀ c hrq hε (fun i ↦ l (e i)) cl hc
    (fun i ↦ hdcl (e i)) (fun a ↦ siteEval (yJ a)) (fun a ↦ linkGradient (L a))
    kr hkr A' A z ha).trans ?_
  let g := fun i a ↦ (((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1
    (A' i a σ - A i a σ - linkGradient (L a) (z i a) σ))⁻¹ : ℝ) : ℂ)
  let Λ := fun a ↦ Finset.univ.map (revLinkModeEmb (s := spin) (cl a))
  let K := fun i a ↦
    fockWeight (fun m ↦ Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ)) *
      fockMap (revLinkModeEmb (cl a)) (kr a (A' i a) (A i a + linkGradient (L a) (z i a))) *
      fockWeight (fun m ↦ -Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ))
  change (∏ i, ((l (e i)).map (g i)).prod) *
    sliceInsTransferWeight τ e' r e (slabMatrix τ e' γ w ρ M ev bgs)
      (fun t ↦ configurationSlice τ e' r 1 t c)
      (fun i ↦ ((l (e i)).map fun a ↦ fockTensor (Λ a) (K i a) 1).prod *
        fockWeight (slabModePhase spin (temporalPhase τ e' r (e i) c))) = _
  rw [← sliceInsTransferWeight_smul]
  refine congrArg _ (funext fun i ↦ ?_)
  have hstep (a : α) :
      insStepMatrix (r := r) e' spin ev (cl a) (L a) (kr a)
        (Ā₀ i a) (ā₀ i) 0 (E i) = g i a • fockTensor (Λ a) (K i a) 1 := by
    rw [insStepMatrix_zero_eq_smul_fockTensor]
    dsimp only [g, K, A', A, z]
    simp only [linkGradient_eq_coboundary, Pi.add_apply]
    congr 2
    refine congrArg (·⁻¹) (Finset.prod_congr rfl fun σ _ ↦ congrArg _ ?_)
    ring
  have hprod (ls : List α) :
      (ls.map fun a ↦ g i a • fockTensor (Λ a) (K i a) 1).prod =
        (ls.map (g i)).prod • (ls.map fun a ↦ fockTensor (Λ a) (K i a) 1).prod := by
    induction ls with
    | nil => simp
    | cons a ls ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]
  change _ =
    ((l (e i)).map fun a ↦ insStepMatrix (r := r) e' spin ev (cl a) (L a) (kr a)
      (Ā₀ i a) (ā₀ i) 0 (E i)).prod *
      fockWeight (slabModePhase spin (temporalPhase τ e' r (e i) c))
  simp_rw [hstep]
  rw [hprod, smul_mul_assoc]

/-- The actual Maxwell/Berezin integral for arbitrary disjoint products is the trace
of their once-periodised transfer operators. This is a reduction toward C10-MT, with all
measurability and Gaussian integrability proved, not the printed root identification. -/
theorem integral_exp_mul_berezin_list_prod_liftRead_eq_trace [Fact (0 < r)] {k : ℕ}
    (e : Fin (k + 2) ≃ T) (he : ∀ i, e (finRotate (k + 2) i) + τ = e i)
    {γ : Fin (n + 1) → Matrix spin spin ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    {ev : spin → ℝ} (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ))
    (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1)))
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × spin)]
    {q : ℝ} (hrq : r * q = 2 * Real.pi)
    {ε : spin → ℤˣ} (hε : ∀ σ, ((ε σ : ℤ) : ℝ) = ev σ)
    {β₀ : Configuration (timeSteps τ e') r 1}
    (hβ₀ : fieldStrength (timeSteps τ e') r 1 β₀ = 0)
    (hβ₀s : linkField β₀ = slabBackground bgs t₀)
    {J S : α → Type*} [∀ a, Fintype (J a)] [∀ a, Fintype (S a)]
    [∀ a, LinearOrder (J a × Fin 2 × spin)]
    (l : T → List α) (cl : ∀ a, J a ↪ SlabLabel n Y)
    (hc : ∀ a j, (cl a j).2.1.right⁻¹ 0 = 0)
    (hdcl : ∀ t, (l t).Pairwise fun a b ↦ ∀ x y, cl a x ≠ cl b y)
    (yJ : ∀ a, J a → Fin n → ℤ)
    (hcl : ∀ a j, (cl a j).1 = Fintype.linearCombination ℤ e' (yJ a j))
    (L : ∀ a, S a → (Fin n → ℤ) × Fin n)
    (hL : ∀ a, Function.Injective fun σ ↦
      (linkEquiv (Fintype.linearCombination ℤ e' (L a σ).1, (L a σ).2) :
        CubicalCell Y (Fin n) 1))
    (hdL : ∀ t, (l t).Pairwise fun a b ↦ ∀ σ υ,
      (linkEquiv (Fintype.linearCombination ℤ e' (L a σ).1, (L a σ).2) :
        CubicalCell Y (Fin n) 1) ≠
      linkEquiv (Fintype.linearCombination ℤ e' (L b υ).1, (L b υ).2))
    (kr : ∀ a, (S a → ℝ) → (S a → ℝ) →
      Matrix (Finset (J a × Fin 2 × spin)) (Finset (J a × Fin 2 × spin)) ℂ)
    (hkr : ∀ a A' A I I', kr a A' A I I' ≠ 0 → Even (I'.card + I.card))
    (hk : ∀ a A' A z, kr a (A' + linkGradient (L a) z) (A + linkGradient (L a) z) *
      fockWeight (modePhase q (siteEval (yJ a)) z) =
        fockWeight (modePhase q (siteEval (yJ a)) z) * kr a A' A)
    (hkm : ∀ a i j, Measurable (Function.uncurry fun A' A ↦ kr a A' A i j))
    {C : α → ℝ} {ε' : ℝ} (hε' : 0 < ε')
    (hkb : ∀ a A' A i j, ‖kr a A' A i j‖ ≤
      C a * Real.exp (-(ε' * ∑ σ, (A' σ - A σ) ^ 2)))
    (t' : T → ℤ) (ht' : ∀ t, t' t • τ = t) {lo hi : T → α → Fin (n + 1) → ℤ}
    (hlo : ∀ t a, lo t a 0 = 2 * t' t - 1) (hhi : ∀ t a, hi t a 0 = 2 * t' t + 3)
    {H : T → α → Set (CubicalCell Y (Fin n) 2)}
    (hH : ∀ t a, ∀ σ ∈ boxCells coordFrame
      (fun i ↦ lo t a i.succ) (fun i ↦ hi t a i.succ) 2,
      (⟨Fintype.linearCombination ℤ e' σ.site, σ.dirs⟩ : CubicalCell Y (Fin n) 2) ∈ H t a)
    (hS : ∀ t a σ, linkEquiv (Fin.cons (t' t + 1) (L a σ).1, (L a σ).2.succ) ∈
        boxCells coordFrame (lo t a) (hi t a) 1 ∧
      linkEquiv (Fin.cons (t' t) (L a σ).1, (L a σ).2.succ) ∈
        boxCells coordFrame (lo t a) (hi t a) 1 ∧
      linkEquiv (Fin.cons (t' t) (L a σ).1, 0) ∈ boxCells coordFrame (lo t a) (hi t a) 1 ∧
      linkEquiv (Fin.cons (t' t) ((L a σ).1 + Pi.single (L a σ).2 1), 0) ∈
        boxCells coordFrame (lo t a) (hi t a) 1)
    (hJ : ∀ t a j, linkEquiv (Fin.cons (t' t) (yJ a j), 0) ∈
      boxCells coordFrame (lo t a) (hi t a) 1)
    {Ā : T → α → Configuration e' r (0 + 1) → CubicalCell Y (Fin n) 1 → ℝ}
    (hĀm : ∀ t a, Measurable (Ā t a))
    (hĀ : ∀ t a x b, (Ā t a x b : AddCircle r) =
      phase e' r (0 + 1) (x + configurationSlice τ e' r (0 + 1) t β₀) b)
    (hĀF : ∀ t a x, ∀ σ ∈ H t a,
      coboundary e' 1 (Ā t a x) σ = fieldStrength e' r (0 + 1) x σ)
    (β : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ)
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    {ι : Type*} [Countable ι]
    (B : HilbertBasis ι ℂ (Lp ℂ 2
      (sliceMeasure e' r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2))))) :
    let h := fun t (p : Configuration e' r (0 + 1) × (CubicalCell Y (Fin n) 0 → ℝ))
      (i j : Finset (SlabIndex spin n Y ×ₗ Fin 2)) (E : CubicalCell Y (Fin n) 1 → ℝ) ↦
      (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) *
        Complex.exp ((∑ σ, temporalSlice t β σ * E σ : ℝ) * Complex.I) *
        (((l t).map fun a ↦ insStepMatrix (r := r) e' spin ev (cl a) (L a) (kr a)
          (Ā t a p.1)
          (fun v ↦ (AddCircle.equivIco r 0 ((p.2 v : AddCircle r) +
            temporalPhase τ e' r t β₀ v) : ℝ)) 0 E).prod *
            fockWeight (slabModePhase spin fun v ↦ (p.2 v : AddCircle r))) i j
    ∫ c : Configuration (timeSteps τ e') r 1,
      (Real.exp (-(∑ σ, fieldStrength (timeSteps τ e') r 1 c σ ^ 2) / 2) : ℂ) *
        Complex.exp ((∑ σ, β σ * fieldStrength (timeSteps τ e') r 1 c σ : ℝ) * Complex.I) *
        berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm
          (chamberDirac (timeHom τ e') γ w ρ M (slabBackground bgs t₀ * linkField c))) *
          (List.ofFn fun i ↦ ((l (e i)).map fun a ↦ liftRead (timeHom τ e')
            (latticeInsKernel (timeHom τ e') (fun j ↦ lowerChamber (e i) (cl a j))
              (fun _ ↦ Fin.last (n + 1)) 1 ε w ρ q (t' (e i)) (L a) (yJ a) (kr a))
                (c + β₀)).prod).prod) =
      ∑' j, ⟪B j, (List.ofFn fun i ↦ transferOp
        (Z := Configuration e' r (0 + 1))
        (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) volume
        (sliceInsIntegrand e' r (slabMatrix τ e' γ w ρ M ev bgs) 0 0 fun x ξ x' ↦
          Complex.exp ((∑ σ, spatialSlice (e i) β σ *
            fieldStrength e' r (0 + 1) x σ : ℝ) * Complex.I) •
            Matrix.of fun a b ↦ cfibreDensity e' r (0 + 1) (h (e i) (x, ξ) a b)
              (x' - x - realShift e' r (0 + 1) (coboundary e' 0 ξ)))).prod (B j)⟫_ℂ := by
  intro h
  have hr : 0 < r := Fact.out
  have hev1 (σ : spin) : |ev σ| ≤ 1 := by rcases hev σ with h | h <;> simp [h]
  obtain ⟨CN, hCN⟩ := exists_norm_slabMatrix_le τ e' (r := r) γ w ρ M ev bgs
  let u : T → Configuration e' r (0 + 1) → ℂ := fun t x ↦
    Complex.exp ((∑ σ, spatialSlice t β σ * fieldStrength e' r (0 + 1) x σ : ℝ) * Complex.I)
  let h' := fun t (p : Configuration e' r (0 + 1) × (CubicalCell Y (Fin n) 0 → ℝ)) a b E ↦
    u t p.1 * h t p a b E
  have hΨ (t : T) (x : Configuration e' r (0 + 1)) (ξ : CubicalCell Y (Fin n) 0 → ℝ)
      (x' : Configuration e' r (0 + 1)) :
      Complex.exp ((∑ σ, spatialSlice t β σ * fieldStrength e' r (0 + 1) x σ : ℝ) * Complex.I) •
          (Matrix.of fun a b ↦ cfibreDensity e' r (0 + 1) (h t (x, ξ) a b)
            (x' - x - realShift e' r (0 + 1) (coboundary e' 0 ξ))) =
        Matrix.of fun a b ↦ cfibreDensity e' r (0 + 1) (h' t (x, ξ) a b)
          (x' - x - realShift e' r (0 + 1) (coboundary e' 0 ξ)) := by
    ext a b
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, h', u]
    rw [cfibreDensity_const_mul hr.ne']
  have hh (t : T) (a b) : Measurable (Function.uncurry fun p E ↦ h' t p a b E) := by
    have hθ : Measurable fun z : (Configuration e' r (0 + 1) ×
        (CubicalCell Y (Fin n) 0 → ℝ)) × (CubicalCell Y (Fin n) 1 → ℝ) ↦
        fun v ↦ (z.1.2 v : AddCircle r) :=
      measurable_pi_iff.2 fun v ↦ AddCircle.measurable_mk'.comp
        ((measurable_pi_apply v).comp (measurable_snd.comp measurable_fst))
    have hu : Measurable fun z : (Configuration e' r (0 + 1) ×
        (CubicalCell Y (Fin n) 0 → ℝ)) × (CubicalCell Y (Fin n) 1 → ℝ) ↦ u t z.1.1 :=
      Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (Finset.measurable_sum _
        fun σ _ ↦ measurable_const.mul ((measurable_pi_apply σ).comp
          (measurable_fieldStrength.comp (measurable_fst.comp measurable_fst))))).mul_const _)
    have hm := measurable_list_prod_insStepMatrix_apply e' (l t) ev cl L hkm
      (ā := fun _ z ↦ fun v ↦ (AddCircle.equivIco r 0
        ((z.1.2 v : AddCircle r) + temporalPhase τ e' r t β₀ v) : ℝ))
      (fun a ↦ (hĀm t a).comp (measurable_fst.comp measurable_fst))
      (fun _ ↦ measurable_pi_iff.2 fun v ↦ measurable_subtype_coe.comp
        ((AddCircle.measurableEquivIco r 0).measurable.comp
          (((measurable_pi_apply v).comp hθ).add_const _))) hθ measurable_snd a b
    have hg : Measurable fun E : CubicalCell Y (Fin n) 1 → ℝ ↦
        (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) *
          Complex.exp ((∑ σ, temporalSlice t β σ * E σ : ℝ) * Complex.I) := by fun_prop
    exact hu.mul ((hg.comp measurable_snd).mul hm)
  choose D hD hη hbound using fun t ↦
    exists_norm_exp_mul_list_prod_insStepMatrix_apply_le e' hev1 (l t) cl L hL (hdL t)
      hε' hkb (temporalSlice t β)
  have hdom t p a b E : ‖h' t p a b E‖ ≤
      D t * Real.exp (-(min ε' (1 / 2) * ∑ σ, E σ ^ 2)) := by
    have hb := hbound t (fun a ↦ Ā t a p.1)
      (fun _ v ↦ (AddCircle.equivIco r 0 ((p.2 v : AddCircle r) +
        temporalPhase τ e' r t β₀ v) : ℝ))
      (fun v ↦ (p.2 v : AddCircle r)) E a b
    simpa only [h', u, h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] using hb
  rw [integral_exp_mul_berezin_list_prod_liftRead_eq_integral τ e' e he hγ hγγ hγ0 hev
    hw0 hwl hρ M bgs t₀ hrq hε hβ₀ hβ₀s l cl hc hdcl yJ hcl L hL hdL kr hkr hk hkm
    hε' hkb t' ht' hlo hhi hH hS hJ hĀm hĀ hĀF β]
  have key := tsum_inner_list_prod_transferOp_sliceInsIntegrand_eq hr e he
    (slabMatrix τ e' γ w ρ M ev bgs) 0
    (fun t x ξ x' ↦ Matrix.of fun a b ↦ cfibreDensity e' r (0 + 1) (h' t (x, ξ) a b)
      (x' - x - realShift e' r (0 + 1) (coboundary e' 0 ξ)))
    (fun t ↦ measurable_sliceInsIntegrand_cfibreDensity_apply hr
      (measurable_slabMatrix_apply τ e' γ w ρ M ev bgs) _ _ (h := h' t) (hh t)
      (hη t) (hdom t))
    (fun t ↦ lintegral_transferAbsKernel_sliceInsIntegrand_cfibreDensity_sq_ne_top
      hr hCN _ _ (h := h' t) (hη t) (hdom t)) B
  have h0s (t : T) : spatialSlice t (0 : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ) = 0 := rfl
  simp only [h0s, Pi.zero_apply, add_zero] at key
  simp only [hΨ]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)) key.symm
  refine congrArg (_ * ·) (congrArg _ (funext fun i ↦ ?_))
  exact hΨ (e i) (p.1 (e i)) (fun v ↦ p.2 (e i, v)) (p.1 (e i + τ))

end AbelianGauge
