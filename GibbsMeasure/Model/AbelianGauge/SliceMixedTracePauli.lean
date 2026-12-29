/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceMixedTrace
public import GibbsMeasure.Model.AbelianGauge.SliceGaussianRoot
public import GibbsMeasure.Model.AbelianGauge.SliceSpinFrame
public import GibbsMeasure.Model.AbelianGauge.CrossingSpinFrame

/-!
# The enlarged-space mixed trace in the original doubled Pauli frame

The spin substitution transports the actual lifted insertion product and Berezin action
at the same Maxwell configuration. It retains the original local Weyl elements, their
single regularized kernel family, all background and curvature characters, and every
occupation and trace coordinate. `conjTranspose_fockWeight_mul_slabMatrix_pauliFrame_apply`
identifies the same magnetic half-slab matrix in these crossing eigenvectors.

The trace uses all half-slab occupation labels, with zero crossing weights away from
the link and site boundaries. The named corollary `integral_mixedTrace_pauli_boundary`
in `SliceMixedTraceBoundary` compresses it to the manuscript crossing-mode space `H^l`:
`QED3/QED3.tex` (31a47c5):1682–1686,2314–2320,2349–2354.
For four spins in two spatial dimensions there are 192 occupation generators per
vertex here, versus 64 at either source boundary. Boundary embeddings and operator,
square-root and trace compression are supplied by that corollary.
-/

@[expose] public section

noncomputable section
open Matrix MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm Complex
  BoundedContinuousFunction RandomField
open scoped ENNReal InnerProductSpace Kronecker
namespace AbelianGauge
local notation "spin" => (Fin 2 ⊕ Fin 2)

variable
    {T α : Type*} [AddCommGroup T] [DecidableEq T] [Fintype T]
    [Fintype α]
    (τ : T) (m : Fin 2 → ℕ) [∀ i, NeZero (m i)] {r q : ℝ} [Fact (0 < r)]
    (hrq : r * q = 2 * Real.pi) (t₀ : T) {steps : ℕ}
    (e : Fin (steps + 2) ≃ T) (he : ∀ i, e (finRotate (steps + 2) i) + τ = e i)
    (χ : Set.powersetCard (Fin 2) 1 → ℤ)
    (w : Fin 4 → ℝ) (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last 3))
    (ρ mass : ℝ) (hρ : |ρ| ≤ 1)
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

include τ m hrq t₀ e he χ w hw0 hwl ρ mass hρ
  timeOf primed cl hc hdcl yJ hcl L hL hdL lo hi hfree x hx β v

/-- Enlarged-space mixed trace at the original doubled Pauli family, with its constructed
crossing eigenframe and no diagonal-frame premise. This is an ingredient toward
`eq:diag-mixed-trace`, not the source display: `QED3/QED3.tex` (31a47c5):3169–3184.
The gamma matrices and eigenvectors are :742–746,1190–1199. The scalar, electric
variance and operator order agree with that display, but this trace retains every
half-slab occupation. The source uses only crossing modes (:1682–1686) and distinct
site/link boundary spaces (:2314–2320,2349–2354). In two spatial dimensions with four
spins, these have 64 generators per vertex; the present space has 192. Zero crossing
weights give a padded half-slab matrix. `integral_mixedTrace_pauli_boundary` in
`SliceMixedTraceBoundary` supplies its operator, square-root and cyclic trace compression. -/
theorem integral_mixedTrace_pauli :
    let γ : Fin 3 → Matrix spin spin ℂ :=
      fun μ ↦ fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)
    let ev : spin → ℝ := Sum.elim
      (fun i ↦ if i = 0 then 1 else -1) (fun i ↦ if i = 0 then -1 else 1)
    let hev : ∀ σ, ev σ = 1 ∨ ev σ = -1 := by
      rintro (i | i) <;> fin_cases i <;> simp [ev]
    let t' := fun time ↦ ((e.symm 0).val : ℤ) - (e.symm time).val
    let Y := ∀ i : Fin 2, ZMod (m i)
    let φ := Fintype.linearCombination ℤ (torusSteps m)
    let links := fun a σ ↦ (linkEquiv (φ (L a σ).1, (L a σ).2) :
      CubicalCell Y (Fin 2) (0 + 1))
    let l := fun time ↦ (Finset.univ : Finset {a // timeOf a = time}).toList.map Subtype.val
    let t := fun a ↦ if primed a then (1 / 8 : ℝ) else 1 / 4
    let Sprim := fun time ↦ Finset.univ.filter fun b ↦
      ∃ a, timeOf a = time ∧ primed a ∧ ∃ σ, links a σ = b
    let d := fun z : SlabIndex spin 2 Y ×ₗ Fin 2 ↦
      I * (ev (slabLabel (ofLex z).1).2 : ℂ)
    let Nbase : Configuration (torusSteps m) r (0 + 1) →
        Matrix (Finset (SlabIndex spin 2 Y ×ₗ Fin 2))
          (Finset (SlabIndex spin 2 Y ×ₗ Fin 2)) ℂ :=
      slabMatrix τ (torusSteps m) γ w ρ mass ev 1
    let N₀ := fun c : Configuration (torusSteps m) r (0 + 1) ↦
      (fockWeight d)ᴴ * Nbase c
    let hr : 0 < r := Fact.out
    let hev2 : ∀ σ, ev σ ^ 2 = 1 := by
      intro σ
      rcases hev σ with h | h <;> rw [h] <;> norm_num
    let εspin : spin → ℤˣ := fun σ ↦ if ev σ = 1 then 1 else -1
    let hq : q ≠ 0 := by
      intro h
      exact (mul_ne_zero two_ne_zero Real.pi_ne_zero) (hrq.symm.trans (by rw [h, mul_zero]))
    let background := exists_linkField_eq_slabBackground_cubicBackground
      (T := T) (n := 1) (r := r) τ m hr.ne' t₀ χ
    let β₀ : Configuration (timeSteps τ (torusSteps m)) r 1 := background.choose
    let hd : ∀ z, d z ∈ unitary ℂ := fun _ ↦ crossingPhase_mem_unitary hev2 _
    let hNbase : ∀ i j, Measurable fun c : Configuration (torusSteps m) r (0 + 1) ↦
        Nbase c i j := by
      with_reducible_and_instances
        exact measurable_slabMatrix_apply (r := r) τ (torusSteps m) γ w ρ mass ev 1
    let hNCbase := (exists_norm_slabMatrix_le (r := r) τ (torusSteps m)
      γ w ρ mass ev 1).choose_spec
    let hN₀ : ∀ i j, Measurable fun c ↦ N₀ c i j := by
      intro i j
      simp only [N₀, conjTranspose_fockWeight]
      simp only [fockWeight, Matrix.diagonal_mul]
      exact (hNbase i j).const_mul _
    let hNC₀ : ∀ c i j, ‖N₀ c i j‖ ≤
        (exists_norm_slabMatrix_le (r := r) τ (torusSteps m) γ w ρ mass ev 1).choose := by
      intro c i j
      have hprod : ‖∏ z ∈ i, star (d z)‖ = 1 := by
        rw [norm_prod]
        simp only [norm_star, CStarRing.norm_of_mem_unitary (hd _), Finset.prod_const_one]
      simp only [N₀, conjTranspose_fockWeight]
      simpa only [fockWeight, Matrix.diagonal_mul, Pi.star_apply, norm_mul,
        hprod, one_mul] using hNCbase c i j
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
    let adj : Op → Op := by
      with_reducible_and_instances exact fun A : Op ↦ ContinuousLinearMap.adjoint A
    let M₀ : Op := sliceMagneticOp (k := 0) Fact.out 0 hN₀ hNC₀
    let R := fun time a (z :
      Lp (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin))) 2
          (volume : Measure (EuclideanSpace ℝ (S a))) →L[ℂ]
        Lp (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin))) 2
          (volume : Measure (EuclideanSpace ℝ (S a)))) ↦
      show Op from sliceRealisation (k := 0) (torusSteps m)
      (SlabIndex spin 2 Y ×ₗ Fin 2) Fact.out φ (fun σ ↦ linkEquiv (L a σ))
      (revLinkModeEmb (cl a)) q
      (Lp.weyl (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin)))
        (linkRead 1 (fun σ ↦ linkEquiv (L a σ)) fun b ↦ temporalSlice time β ⟨φ b.site, b.dirs⟩) *
        z * Lp.weyl (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin)))
          (-linkRead 1 (fun σ ↦ linkEquiv (L a σ)) fun b ↦
            temporalSlice time β ⟨φ b.site, b.dirs⟩))
    let covariance' := fun time ↦ Matrix.diagonal fun b ↦
      if b ∈ Sprim time then (1 / 4 : ℝ) else 1 / 2
    let root : T → Op := fun time ↦ sliceGaussianRoot Fact.out (covariance' time)
      (WithLp.toLp 2 fun b ↦ -(2 * Real.pi)⁻¹ * temporalSlice time β b)
      (slabCharge spin)
    let B : T → Op := fun time ↦ ((l time).map fun a ↦ R time a (x a)).prod
    let U : T → Op := fun time ↦ Lp.mulOfMemLpTop 2
      (sliceMeasure (torusSteps m) r (0 + 1) (Finset (SlabIndex spin 2 Y ×ₗ Fin 2)))
      (fun p ↦ char (Finsupp.equivFunOnFinite.symm (spatialSlice time β))
        (fieldStrength (torusSteps m) r (0 + 1) p.1))
      (memLp_top_char_fieldStrength _ _)
    let SourceSupport : Prop :=
      (∀ time a σ,
        let low := Fin.cons (2 * t' time - 1) (lo a)
        let high := Fin.cons (2 * t' time + 3) (hi a)
        linkEquiv (Fin.cons (t' time + 1) (L a σ).1, (L a σ).2.succ) ∈
          boxCells coordFrame low high 1 ∧
      linkEquiv (Fin.cons (t' time) (L a σ).1, (L a σ).2.succ) ∈
          boxCells coordFrame low high 1 ∧
      linkEquiv (Fin.cons (t' time) (L a σ).1, 0) ∈ boxCells coordFrame low high 1 ∧
      linkEquiv (Fin.cons (t' time) ((L a σ).1 + Pi.single (L a σ).2 1), 0) ∈
          boxCells coordFrame low high 1) ∧
      (∀ time a j, linkEquiv (Fin.cons (t' time) (yJ a j), 0) ∈
      boxCells coordFrame (Fin.cons (2 * t' time - 1) (lo a))
        (Fin.cons (2 * t' time + 3) (hi a)) 1)
    SourceSupport →
    ∫ c : Configuration (timeSteps τ (torusSteps m)) r 1,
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
                (c + β₀)).prod).prod) =
      (((2 * Real.pi) ^ Fintype.card (T × Y) : ℝ) : ℂ) *
        ∑' j, ⟪v j, (List.ofFn fun i ↦
          root (e i) ∘L B (e i) ∘L root (e i) ∘L M₀ ∘L U (e i) ∘L
            adj M₀).prod (v j)⟫_ℂ := by
  intro γ ev hev t' Y φ links l t Sprim d Nbase N₀ hr hev2 εspin hq
    background β₀ hd hNbase hNCbase hN₀ hNC₀ ht family kr H Op adj M₀ R
    covariance' root B U SourceSupport hsupport
  have hγ : ∀ μ, (γ μ).IsHermitian := fun μ ↦
    (isHermitian_pauliFrame μ).fromBlocks (by simp) (isHermitian_pauliFrame μ).neg
  have hγγ := fromBlocks_neg_anticomm pauliFrame_mul_add_pauliFrame_mul
  have hγ0 : γ 0 = diagonal (fun σ ↦ (ev σ : ℂ)) := by
    dsimp only [γ]
    rw [pauliFrame_zero]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [pauli, ev]
  have base := integral_mixedTrace τ m hrq t₀ e he χ γ hγ hγγ w hw0 hwl
    ρ mass hρ ev hγ0 hev timeOf primed cl hc hdcl yJ hcl L hL hdL lo hi hfree x hx β v
  have baseSupport := base hsupport
  refine Eq.trans ?_ baseSupport
  refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
  refine congrArg (fun z : ℂ ↦
    (Real.exp (-(∑ σ, fieldStrength (timeSteps τ (torusSteps m)) r 1 c σ ^ 2) / 2) : ℂ) *
      Complex.exp ((∑ σ, β σ *
        fieldStrength (timeSteps τ (torusSteps m)) r 1 c σ : ℝ) * Complex.I) * z) ?_
  have h := berezin_chamberDirac_conj_mul
    (timeHom τ (torusSteps m)) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
    hadamardUnitaryDouble w ρ mass
    (slabBackground (cubicBackground m χ) t₀ * linkField c)
    ((List.ofFn fun i ↦ ((l (e i)).map fun a ↦ liftRead (timeHom τ (torusSteps m))
      (latticeInsKernel (timeHom τ (torusSteps m)) (fun j ↦ lowerChamber (e i) (cl a j))
        (fun _ ↦ Fin.last 3) (hadamardUnitaryDouble : Matrix spin spin ℂ)
        εspin w ρ q (t' (e i)) (L a) (yJ a) (kr a)) (c + β₀)).prod).prod)
  have hΓ : (fun μ : Fin 3 ↦
      star (hadamardUnitaryDouble : Matrix spin spin ℂ) *
        fromBlocks (pauli μ) 0 0 (-pauli μ) *
        (hadamardUnitaryDouble : Matrix spin spin ℂ)) = γ := by
    funext μ
    exact (fromBlocks_pauliFrame_eq μ).symm
  rw [hΓ] at h
  simp only [map_list_prod, List.map_ofFn, List.map_map, Function.comp_def,
    map_liftRead_latticeInsKernel_eigenframe] at h
  exact h.symm

end AbelianGauge
