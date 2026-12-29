/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Algebra.Group.Fin.Rotate
public import GibbsMeasure.Model.AbelianGauge.SliceRegularizedFamily
public import GibbsMeasure.Model.AbelianGauge.SliceSourceTransferSqrt
public import GibbsMeasure.Model.AbelianGauge.SliceSourceCrossingBackground
public import GibbsMeasure.Model.AbelianGauge.SliceMixedTraceActive
public import GibbsMeasure.Model.AbelianGauge.SlicePrimedMaskHeat
public import GibbsMeasure.Model.AbelianGauge.SliceMixedTraceCharacter
public import GibbsMeasure.Model.AbelianGauge.SliceMixedTraceIntegral
public import GibbsMeasure.Model.AbelianGauge.SliceVarianceTransfer
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.Conjugate

/-!
# The mixed Maxwell/Berezin trace in a diagonal spin frame

The actual configuration integral equals the mixed transfer trace, with one global
Gaussian presentation of the original local Weyl elements. The explicit primed variance
mask, every flux sector, lower magnetic character, common trivial-background crossing
matrix and exact Fourier normalization are retained.

This is a diagonal-frame ingredient, NOT the source statement
`eq:diag-mixed-trace` in `QED3/QED3.tex` (31a47c5):3169–3184.
The premise `hγ0` requires a diagonal time matrix and the insertion uses spectral
matrix `V = 1`. The source fixes `γμ = diag(σμ, -σμ)` at :742–746;
its time matrix has entry 1 at `(Sum.inl 0, Sum.inl 1)` and cannot satisfy `hγ0`.
Its crossing modes use the eigenvectors at :1190–1199. The enlarged-space Pauli identity
`integral_mixedTrace_pauli` in `SliceMixedTracePauli` transports the insertion and
half-slab matrix on the same full occupation space. The source
crossing-mode boundary trace (:1682–1686,2314–2320,2349–2354) is proved by
`integral_mixedTrace_pauli_boundary` in `SliceMixedTraceBoundary`.
The active transfer is `mixedTrace_activeTransfer`; the primed mask follows from
`list_prod_sliceRealisation_primed_heat_comp_twistedOp`. The lower character and common
crossing matrix are `mixedTrace_lowerCharacterComposition` and
`exists_sliceInsertionSandwich_slabBackground_conj_fockWeight_eq`.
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

/-- A diagonal-frame ingredient, NOT the source statement `eq:diag-mixed-trace`
in `QED3/QED3.tex` (31a47c5):3169–3184. The premise `hγ0` and spectral matrix `V = 1`
exclude the source's doubled Pauli time matrix (:742–746), whose
`(Sum.inl 0, Sum.inl 1)` entry is 1, and its eigenvectors (:1190–1199).
The enlarged-space Pauli identity `integral_mixedTrace_pauli` in `SliceMixedTracePauli`
transports insertions and the half-slab matrix on the same full occupation space.
The source crossing-mode boundary trace (:1682–1686,2314–2320,2349–2354) is proved by
`integral_mixedTrace_pauli_boundary` in `SliceMixedTraceBoundary`.
One global Gaussian presentation is used in
the actual Maxwell/Berezin integral and every active slab. Only the original geometric
support conditions remain: the active transfer and primed-mask covariance are proved.
All flux sectors, the gauge-volume factor and the exact Fourier scalar are retained.

Verbatim source display and its operators:
```tex
\begin{equation}\label{eq:diag-mixed-trace}
 Z_T\left[\varphi_\beta\prod_aG_a\right]
 =(2\pi)^{|T|}\operatorname{Tr}_{H^l}
  \prod_{j=n_1-1,\ldots,0}
  \left(K_{\beta_j,S_j}^{1/2}B_jK_{\beta_j,S_j}^{1/2}
                         M_0u_jM_0^*\right),
\end{equation}
where
\[
 B_j=\prod_{a:j_a=j}(\alpha_{\beta_j}X_a)_\Xi,\qquad
 K_{\beta,S}=r_q^v
     e^{-|E-\beta|^2/2+|E-\beta|_S^2/4}P_G.
\]
``` -/
theorem integral_mixedTrace :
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
    letI : Algebra ℝ (Op) := Algebra.restrictScalars ℝ ℂ _
    letI : Module ℝ (Op) :=
      (Algebra.restrictScalars ℝ ℂ (Op)).toModule
    letI : IsScalarTower ℝ (Op) (Op) :=
      IsScalarTower.right (R := ℝ) (A := (Op))
    letI : SMulCommClass ℝ (Op) (Op) :=
      IsScalarTower.to_smulCommClass (R := ℝ) (A := (Op)) (M := (Op))
    let sqrt : Op → Op := by
      with_reducible_and_instances exact fun A : Op ↦ CFC.sqrt A
    let adj : Op → Op := by
      with_reducible_and_instances exact fun A : Op ↦ ContinuousLinearMap.adjoint A
    let M₀ : Op := sliceMagneticOp (k := 0) Fact.out 0 hN₀ hNC₀
    let P : Op := sliceGaugeProjection (torusSteps m) r 0
      (Finset (SlabIndex spin 2 Y ×ₗ Fin 2)) Fact.out (slabCharge spin)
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
    let G : T → Op := fun time ↦ Lp.twistedOp volume
      (fun z : EuclideanSpace ℝ (CubicalCell Y (Fin 2) (0 + 1)) ↦
        Matrix.gaussianKernel (covariance' time) 0 z.ofLp)
      (sliceElectric (k := 0 + 1) (torusSteps m) (Finset (SlabIndex spin 2 Y ×ₗ Fin 2))
        Fact.out (WithLp.linearEquiv 2 ℝ (CubicalCell Y (Fin 2) (0 + 1) → ℝ)).toLinearMap)
      (WithLp.toLp 2 fun b ↦ -(2 * Real.pi)⁻¹ * temporalSlice time β b)
    let K : T → Op := fun time ↦
      ((r ^ Fintype.card (CubicalCell Y (Fin 2) 0) : ℝ) : ℂ) • (G time ∘L P)
    let root : T → Op := fun time ↦ sqrt (K time)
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
          (chamberDirac (timeHom τ (torusSteps m)) γ w ρ mass
            (slabBackground (cubicBackground m χ) t₀ * linkField c))) *
          (List.ofFn fun i ↦ ((l (e i)).map fun a ↦ liftRead (timeHom τ (torusSteps m))
            (latticeInsKernel (timeHom τ (torusSteps m)) (fun j ↦ lowerChamber (e i) (cl a j))
              (fun _ ↦ Fin.last 3) 1 εspin w ρ q (t' (e i)) (L a) (yJ a) (kr a))
                (c + β₀)).prod).prod) =
      (((2 * Real.pi) ^ Fintype.card (T × Y) : ℝ) : ℂ) *
        ∑' j, ⟪v j, (List.ofFn fun i ↦
          root (e i) ∘L B (e i) ∘L root (e i) ∘L M₀ ∘L U (e i) ∘L
            adj M₀).prod (v j)⟫_ℂ
 := by
  intro t' Y φ links l t Sprim d Nbase N₀ hr hev2 εspin hq background β₀ hd hNbase hNCbase
    hN₀ hNC₀ ht family kr H Op sqrt adj M₀ P R covariance' G K root
    B U SourceSupport hsupport
  let Compl := fun time ↦ {b : CubicalCell Y (Fin 2) (0 + 1) |
    ¬ ∃ a, timeOf a = time ∧ ∃ σ, links a σ = b}
  let Scompl := fun time ↦ {b : CubicalCell Y (Fin 2) (0 + 1) // b ∈ Compl time}
  let sCompl : ∀ time, Scompl time → CubicalCell (Fin 2 → ℤ) (Fin 2) 1 :=
    fun _ b ↦ ⟨fun i ↦ (b.val.site i).val, b.val.dirs⟩
  let Tcompl : T → Op := fun time ↦ Lp.twistedOp volume
    (fun z : EuclideanSpace ℝ (Scompl time) ↦
      Matrix.gaussianKernel ((1 / 2 : ℝ) • (1 : Matrix (Scompl time) (Scompl time) ℝ))
        0 (-z).ofLp)
    (sliceElectric (k := 0 + 1) (torusSteps m) (Finset (SlabIndex spin 2 Y ×ₗ Fin 2))
      Fact.out (linkExtension φ (sCompl time)))
    (-(2 * Real.pi)⁻¹ • linkRead 1 (sCompl time) fun b ↦ temporalSlice time β ⟨φ b.site, b.dirs⟩)
  let heat := fun a ↦ Lp.fourierMultiplierStarAlgHom
    (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin)))
    (Lp.heatSymbol (V := EuclideanSpace ℝ (S a))
      (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin))) (2 * t a)
      (mul_pos two_pos (ht a)).le)
  let Kprod : T → Op := fun time ↦
    ((r ^ Fintype.card (CubicalCell Y (Fin 2) 0) : ℝ) : ℂ) •
      (((((l time).map fun a ↦ R time a (heat a)).prod) * Tcompl time) ∘L P)
  let η := configurationSlice τ (torusSteps m) r (0 + 1) t₀ β₀
  let V := sliceTranslationEquiv (e := torusSteps m) (k := 0 + 1)
    (Finset (SlabIndex spin 2 Y ×ₗ Fin 2)) Fact.out η
  let conj : Op → Op := by
    with_reducible_and_instances exact fun A : Op ↦ V.conjStarAlgEquiv A
  let σ₀ := fun time ↦ Classical.choose (hfree time)
  let sec := fun a ↦ cellSection m (by simp : Fintype.card (Fin 2) = 1 + 1) (σ₀ (timeOf a))
  let hsec := fun a ↦ periods_cellSection (by simp : Fintype.card (Fin 2) = 1 + 1)
    (σ₀ (timeOf a))
  let Ā := fun time a c ↦ sectorRep r (sec a) (hsec a)
    (c + configurationSlice τ (torusSteps m) r (0 + 1) time β₀)
  let Nbg : Configuration (torusSteps m) r (0 + 1) →
      Matrix (Finset (SlabIndex spin 2 Y ×ₗ Fin 2))
        (Finset (SlabIndex spin 2 Y ×ₗ Fin 2)) ℂ :=
    slabMatrix τ (torusSteps m) γ w ρ mass ev (cubicBackground m χ)
  let Nbg' := fun c : Configuration (torusSteps m) r (0 + 1) ↦ (fockWeight d)ᴴ * Nbg c
  let hNbg : ∀ i j, Measurable fun c : Configuration (torusSteps m) r (0 + 1) ↦
      Nbg c i j := by
    with_reducible_and_instances
      exact measurable_slabMatrix_apply (r := r) τ (torusSteps m)
        γ w ρ mass ev (cubicBackground m χ)
  let hNCbg := (exists_norm_slabMatrix_le (r := r) τ (torusSteps m)
    γ w ρ mass ev (cubicBackground m χ)).choose_spec
  let hNbg' : ∀ i j, Measurable fun c ↦ Nbg' c i j := by
    intro i j
    simp only [Nbg', conjTranspose_fockWeight]
    simp only [fockWeight, Matrix.diagonal_mul]
    exact (hNbg i j).const_mul _
  let hNCbg' : ∀ c i j, ‖Nbg' c i j‖ ≤
      (exists_norm_slabMatrix_le (r := r) τ (torusSteps m)
        γ w ρ mass ev (cubicBackground m χ)).choose := by
    intro c i j
    have hprod : ‖∏ z ∈ i, star (d z)‖ = 1 := by
      rw [norm_prod]
      simp only [norm_star, CStarRing.norm_of_mem_unitary (hd _), Finset.prod_const_one]
    simp only [Nbg', conjTranspose_fockWeight]
    simpa only [fockWeight, Matrix.diagonal_mul, Pi.star_apply, norm_mul,
      hprod, one_mul] using hNCbg c i j
  let rootProd : T → Op := fun time ↦ sqrt (Kprod time)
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
  let D : T → Op := fun time ↦ transferOp
    (Z := Configuration (torusSteps m) r (0 + 1)) ν volume
    (sliceInsIntegrand (torusSteps m) r Nbg 0 0 (Ψ time))
  let Dchar : T → Op := fun time ↦ transferOp
    (Z := Configuration (torusSteps m) r (0 + 1)) ν volume
    (sliceInsIntegrand (torusSteps m) r Nbg 0 0 fun z ξ z' ↦
      cexp ((∑ σ, spatialSlice time β σ *
        fieldStrength (torusSteps m) r (0 + 1) z σ : ℝ) * I) • Ψ time z ξ z')
  let zSigma : ℂ := ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin 2) (0 + 1)) : ℝ) : ℂ)
  with_reducible_and_instances
    have hcross := exists_sliceInsertionSandwich_slabBackground_conj_fockWeight_eq
      τ (torusSteps m) hr γ w ρ mass ev background.choose_spec.1 background.choose_spec.2 d hd
  refine hcross.elim fun hNbgCross hcross ↦ hcross.elim fun hNCbgCross hcross ↦ ?_
  refine hcross.elim fun hNbaseCross hcross ↦ hcross.elim fun hNCbaseCross hcross ↦ ?_
  have hcommon (A : Op) :
      sliceInsertionSandwich (e := torusSteps m) (N := Nbg') (k := 0) Fact.out 0 0
        hNbg' hNCbg' η A = conj (adj M₀ ∘L A ∘L M₀) := by
    with_reducible_and_instances
      exact hcross t₀ 0 0 A
  with_reducible_and_instances
    have hlower := mixedTrace_lowerCharacterComposition τ m hrq t₀ χ γ w ρ mass ev hev
      timeOf primed cl yJ L hL hdL lo hi hfree x hx β
  rcases hsupport with ⟨hS, hJ⟩
  have hs : ∀ a σ, linkEquiv (L a σ) ∈ boxCells coordFrame (lo a) (hi a) 1 := by
    intro a σ
    have hσ := (hS 0 a σ).1
    change linkEquiv ((L a σ).1, (L a σ).2) ∈ boxCells coordFrame (lo a) (hi a) 1
    rw [mem_boxCells_coordFrame_iff] at hσ ⊢
    intro i
    simpa only [linkEquiv_apply, Set.powersetCard.val_ofCard, Finset.mem_singleton,
      Fin.cons_succ, Fin.succ_inj] using hσ i.succ
  with_reducible_and_instances
    have hactive := mixedTrace_activeTransfer τ m hrq t₀ χ γ w ρ mass ev hev
      timeOf primed cl hdcl yJ hcl L hL hdL lo hi hfree x hx β hs
  have hK (time : T) : Kprod time = K time := by
    with_reducible_and_instances
      have key := list_prod_sliceRealisation_primed_heat_comp_twistedOp
        (T := T) (α := α) (K := SlabIndex spin 2 Y ×ₗ Fin 2)
        (Λ := fun a ↦ J a × Fin 2 × spin) (S := S) m
        (fun a ↦ revLinkModeEmb (s := spin) (cl a)) hr hrq timeOf primed L hL hdL time
        (temporalSlice time β)
      exact congrArg (fun A : Op ↦
        ((r ^ Fintype.card (CubicalCell Y (Fin 2) 0) : ℝ) : ℂ) • (A ∘L P)) key
  have hroot (time : T) : rootProd time = root time :=
    congrArg sqrt (hK time)
  let siteLetter : T → Op := fun time ↦
    adj M₀ ∘L (root time ∘L B time ∘L root time) ∘L M₀
  have scale (z : ℂ) (A B : Op) : (z • A) ∘L B = z • (A ∘L B) := by
    exact ContinuousLinearMap.smul_comp z A B
  have move {𝓐 : Type _} (mul : 𝓐 → 𝓐 → 𝓐) (scale c : 𝓐 → 𝓐)
      (D Dc X A U : 𝓐) (hD : D = scale X) (hX : X = c A)
      (hDc : Dc = mul D U) (hscale : mul (scale X) U = scale (mul X U))
      (hU : mul (c A) U = c (mul A U)) : Dc = scale (c (mul A U)) := by
    rw [hDc, hD, hscale, hX, hU]
  have slab (time : T) : Dchar time = zSigma • conj
      (siteLetter time ∘L U time) := by
    let X : Op := sliceInsertionSandwich (e := torusSteps m) (N := Nbg') (k := 0) hr 0 0
      hNbg' hNCbg' η (root time ∘L B time ∘L root time)
    have hbracket := congrArg (fun A : Op ↦
      sliceInsertionSandwich (e := torusSteps m) (N := Nbg') (k := 0) hr 0 0
        hNbg' hNCbg' η (A ∘L B time ∘L A)) (hroot time)
    have hid := (hactive time).trans (congrArg (fun A : Op ↦ zSigma • A) hbracket)
    have hscale := scale zSigma X (U time)
    with_reducible_and_instances
      exact move (𝓐 := Op) (fun A B : Op ↦ A ∘L B) (fun A : Op ↦ zSigma • A)
        (fun A : Op ↦ conj A) (D time) (Dchar time) X
        (siteLetter time)
        (U time) hid (hcommon (root time ∘L B time ∘L root time))
        (hlower time).1 hscale ((hlower time).2 _)
  -- Normalize instance parents without expanding the kernel and adjoint operators.
  with_reducible_and_instances
    have htrace := ContinuousLinearMap.tsum_inner_prod_smul_conj v V zSigma
      (List.ofFn fun i : Fin (steps + 2) ↦ e i)
      (fun time ↦ siteLetter time ∘L U time) Dchar (fun time _ ↦ slab time)
    simp only [List.map_ofFn, List.length_ofFn, Function.comp_def] at htrace
  with_reducible_and_instances
    have endpoint := integral_mixedTrace_eq_transferTrace τ m hrq t₀ e he χ γ hγ hγγ
      w hw0 hwl ρ mass hρ ev hγ0 hev timeOf primed cl hc hdcl yJ hcl L hL hdL lo hi
      hfree x hx β (HilbertBasis.ofRepr (V.symm.trans v.repr)) hS hJ
  with_reducible_and_instances
    have cycle := exists_sqrt_slab_variance_transfer_cycle_bound
      τ (torusSteps m) hr γ w ρ mass ev hev2 1
      (m := steps + 2) (by omega) (fun j ↦ Sprim (e j))
      (fun j ↦ temporalSlice (e j) β) v
    obtain ⟨hN₀', hNC₀', hcycle⟩ := cycle
    have cut := hcycle.2.2 (fun j ↦ B (e j)) (fun j ↦ U (e j)) (by omega)
  have hcut :
      (∑' i, ⟪v i, (List.ofFn fun j : Fin (steps + 2) ↦
        siteLetter (e j) ∘L U (e j)).prod (v i)⟫_ℂ) =
        ∑' i, ⟪v i, (List.ofFn fun j : Fin (steps + 2) ↦
          root (e j) ∘L B (e j) ∘L root (e j) ∘L M₀ ∘L U (e j) ∘L
            adj M₀).prod (v i)⟫_ℂ := by
    with_reducible_and_instances
      simpa only [siteLetter, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_assoc] using cut
  have hz : zSigma ^ (steps + 2) = ((2 * Real.pi) ^ Fintype.card (T × Y) : ℝ) := by
    have h := prod_sqrt_two_pi_pow_card_spatialLinks (T := T) (Y := Y)
    rw [Finset.prod_const, Finset.card_univ] at h
    have hcard : Fintype.card T = steps + 2 := by
      simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm
    simpa only [zSigma, ← Complex.ofReal_pow, hcard] using congrArg Complex.ofReal h
  with_reducible_and_instances
    have hnormal := congrArg₂ (fun a b : ℂ ↦ a * b) hz hcut
    have hrest := htrace.trans hnormal
    have hb (j : κ) : (HilbertBasis.ofRepr (V.symm.trans v.repr)) j = V (v j) :=
      HilbertBasis.ofRepr_symm_trans_apply v V j
    simp only [hb] at endpoint
    dsimp only [Dchar, Ψ, h, ν, Nbg] at hrest
    refine endpoint.trans ?_
    convert hrest using 1

end AbelianGauge
