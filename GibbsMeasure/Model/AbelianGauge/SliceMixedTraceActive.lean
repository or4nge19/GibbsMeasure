/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceGaussianReindex
public import GibbsMeasure.Model.AbelianGauge.SliceActivePartition
public import GibbsMeasure.Model.AbelianGauge.SliceRegularizedFamily
public import GibbsMeasure.Model.AbelianGauge.SliceSourceTransferSqrt

/-!
# The active source transfer from one global kernel family

The original Gaussian family is restricted to each active time subtype. Its constructed
complement and local sector representatives give the normalized square-root transfer.
This proves an operator identification used by the C10-MT reduction; the source trace
in `QED3/QED3.tex` (31a47c5):3169–3184 remains a separate statement.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm Complex
  BoundedContinuousFunction RandomField
open scoped ENNReal InnerProductSpace

universe u

namespace AbelianGauge
/-- Reindexing commutes with the Gaussian operator at the frequency obtained by
reading a real cochain on the links, with any real normalization. -/
theorem twistedOp_gaussianKernel_linkRead_equiv
    {X ι I S S' : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Finite I]
    [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
    {e : ι → X} {r : ℝ} {k : ℕ} (hr : 0 < r)
    (φ : (ι → ℤ) → X) (s : S' → CubicalCell (ι → ℤ) ι k)
    (f : S ≃ S') {t : ℝ} (ht : 0 < t) (a : ℝ) (A : CubicalCell (ι → ℤ) ι k → ℝ) :
    Lp.twistedOp volume
      (fun v : EuclideanSpace ℝ S' ↦ Matrix.gaussianKernel (t • 1) 0 (-v).ofLp)
      (sliceElectric e I hr (linkExtension φ s)) (a • linkRead k s A) =
    Lp.twistedOp volume
      (fun v : EuclideanSpace ℝ S ↦ Matrix.gaussianKernel (t • 1) 0 (-v).ofLp)
      (sliceElectric e I hr (linkExtension φ (s ∘ f))) (a • linkRead k (s ∘ f) A) :=
  twistedOp_gaussianKernel_linkExtension_equiv (I := I) (e := e) hr φ s f ht (a • linkRead k s A)


variable
    {T spin α : Type*} [AddCommGroup T] [DecidableEq T]
    [Fintype spin] [DecidableEq spin] [Fintype α]
    (τ : T) (m : Fin 2 → ℕ) [∀ i, NeZero (m i)] {r q : ℝ} [Fact (0 < r)]
    (hrq : r * q = 2 * Real.pi) (t₀ : T)
    (χ : Set.powersetCard (Fin 2) 1 → ℤ)
    (γ : Fin 3 → Matrix spin spin ℂ) (w : Fin 4 → ℝ)
    (ρ mass : ℝ) (ev : spin → ℝ) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {J : α → Type*} {S : α → Type u} [∀ a, Fintype (J a)] [∀ a, Fintype (S a)]
    [∀ a, DecidableEq (S a)]
    [∀ a, LinearOrder (J a × Fin 2 × spin)]
    (timeOf : α → T) (primed : α → Prop) [DecidablePred primed]
    (cl : ∀ a, J a ↪ SlabLabel 2 (∀ i : Fin 2, ZMod (m i)))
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

include τ m hrq t₀ χ γ w ρ mass ev hev timeOf primed cl hdcl yJ hcl L hL hdL
  lo hi hfree x hx β

/-- The same globally chosen source kernels give every active transfer, including empty
steps, with the constructed complementary heat and the exact Fourier scalar. -/
theorem mixedTrace_activeTransfer
    (hs : ∀ a σ, linkEquiv (L a σ) ∈ boxCells coordFrame (lo a) (hi a) 1) :
    let Y := ∀ i : Fin 2, ZMod (m i)
    let φ := Fintype.linearCombination ℤ (torusSteps m)
    let links := fun a σ ↦ (linkEquiv (φ (L a σ).1, (L a σ).2) :
      CubicalCell Y (Fin 2) (0 + 1))
    let l := fun time ↦ (Finset.univ : Finset {a // timeOf a = time}).toList.map Subtype.val
    let t := fun a ↦ if primed a then (1 / 8 : ℝ) else 1 / 4
    let Compl := fun time ↦ {b : CubicalCell Y (Fin 2) (0 + 1) |
      ¬ ∃ a, timeOf a = time ∧ ∃ σ, links a σ = b}
    let d := fun z : SlabIndex spin 2 Y ×ₗ Fin 2 ↦
      I * (ev (slabLabel (ofLex z).1).2 : ℂ)
    let Nbg : Configuration (torusSteps m) r (0 + 1) →
        Matrix (Finset (SlabIndex spin 2 Y ×ₗ Fin 2))
          (Finset (SlabIndex spin 2 Y ×ₗ Fin 2)) ℂ :=
      slabMatrix τ (torusSteps m) γ w ρ mass ev (cubicBackground m χ)
    let Nbg' := fun c : Configuration (torusSteps m) r (0 + 1) ↦ (fockWeight d)ᴴ * Nbg c
    let hr : 0 < r := Fact.out
    let hev2 : ∀ σ, ev σ ^ 2 = 1 := by
      intro σ
      rcases hev σ with h | h <;> rw [h] <;> norm_num
    let hq : q ≠ 0 := by
      intro h
      exact (mul_ne_zero two_ne_zero Real.pi_ne_zero) (hrq.symm.trans (by rw [h, mul_zero]))
    let background := exists_linkField_eq_slabBackground_cubicBackground
      (T := T) (n := 1) (r := r) τ m hr.ne' t₀ χ
    let β₀ : Configuration (timeSteps τ (torusSteps m)) r 1 := background.choose
    let hd : ∀ z, d z ∈ unitary ℂ := fun _ ↦ crossingPhase_mem_unitary hev2 _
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
    let η := configurationSlice τ (torusSteps m) r (0 + 1) t₀ β₀
    let σ₀ := fun time ↦ Classical.choose (hfree time)
    let sec := fun a ↦ cellSection m (by simp : Fintype.card (Fin 2) = 1 + 1) (σ₀ (timeOf a))
    let hsec := fun a ↦ periods_cellSection (by simp : Fintype.card (Fin 2) = 1 + 1)
      (σ₀ (timeOf a))
    let Ā := fun time a c ↦ sectorRep r (sec a) (hsec a)
      (c + configurationSlice τ (torusSteps m) r (0 + 1) time β₀)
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
    let rootProd : T → Op := fun time ↦ sqrt (Kprod time)
    let B : T → Op := fun time ↦ ((l time).map fun a ↦ R time a (x a)).prod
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
    let zSigma : ℂ := ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin 2) (0 + 1)) : ℝ) : ℂ)
    ∀ time, D time = zSigma •
      sliceInsertionSandwich (e := torusSteps m) (N := Nbg') (k := 0) Fact.out 0 0
        hNbg' hNCbg' η (rootProd time ∘L B time ∘L rootProd time) := by
  intro Y φ links l t Compl d Nbg Nbg' hr hev2 hq background β₀ hd
    hNbg hNCbg hNbg' hNCbg' ht family kr H Op sqrt η σ₀ sec hsec Ā P R Scompl
    sCompl Tcompl heat Kprod rootProd B h Ψ ν D zSigma
  classical
  refine family.choose_spec.1.elim fun count data ↦ ?_
  refine data.elim fun δ data ↦ ?_
  refine data.elim fun Q data ↦ ?_
  refine data.elim fun lam data ↦ ?_
  refine data.elim fun c data ↦ ?_
  refine data.elim fun M data ↦ ?_
  refine data.elim fun u data ↦ ?_
  rcases data with ⟨hQ, hδ, hM, hu, heqx, hkr⟩
  intro time
  let active := {a // timeOf a = time}
  let la : List active := Finset.univ.toList
  have hdcl' : la.Pairwise fun a b ↦ ∀ j k, cl a.val j ≠ cl b.val k :=
    (Finset.nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab ↦
      hdcl a.val b.val (a.property.trans b.property.symm) (fun h ↦ hab (Subtype.ext h))
  have hg := bijective_sum_elim_activeLinkCompl m timeOf L hL hdL time
  let LiftCompl := ULift.{u} (Scompl time)
  let f : LiftCompl ≃ Scompl time := Equiv.ulift
  let sLift := sCompl time ∘ f
  have hgLift : Function.Bijective (Sum.elim
      (fun σ : Sigma (fun a : active ↦ S a.val) ↦ links σ.1.val σ.2)
      fun b : LiftCompl ↦ (⟨φ (sLift b).site, (sLift b).dirs⟩ :
        CubicalCell Y (Fin 2) 1)) :=
    by
      have hb := hg.comp (Equiv.sumCongr
        (Equiv.refl (Sigma fun a : active ↦ S a.val)) f).bijective
      refine Eq.mp (congrArg Function.Bijective ?_) hb
      funext i
      cases i <;> rfl
  have hTcompl := twistedOp_gaussianKernel_linkRead_equiv
    (X := Y) (ι := Fin 2) (S := LiftCompl) (S' := Scompl time)
    (k := 0 + 1) (r := r) (e := torusSteps m) (I := Finset (SlabIndex spin 2 Y ×ₗ Fin 2))
    hr φ (sCompl time) f (by norm_num : (0 : ℝ) < 1 / 2)
    (-(2 * Real.pi)⁻¹) (fun b ↦ temporalSlice time β ⟨φ b.site, b.dirs⟩)

  have hηtime : configurationSlice τ (torusSteps m) r (0 + 1) time β₀ = η :=
    configurationSlice_eq_of_flat_slabBackground τ (torusSteps m) hr.ne'
      background.choose_spec.1 background.choose_spec.2 time t₀
  have hĀ : ∀ (a : active) z, IsLiftOn φ (z + η)
      (boxCells coordFrame (lo a.val) (hi a.val) 1)
      (boxCells coordFrame (lo a.val) (hi a.val) 2)
      (fun b ↦ Ā time a.val z ⟨φ b.site, b.dirs⟩) := by
    intro a z
    rw [← hηtime]
    exact isLiftOn_sectorRep_cellSection (by simp : Fintype.card (Fin 2) = 1 + 1)
      (σ₀ (timeOf a.val)) (Classical.choose_spec (hfree (timeOf a.val)) a.val rfl)
      (z + configurationSlice τ (torusSteps m) r (0 + 1) time β₀)
  have key := transferOp_eq_sqrt_crossing_of_sum
    (n := 2) (Y := Y) (spin := spin) (α := active)
    (J := fun a : active ↦ J a.val) (S := fun a : active ↦ S a.val)
    (S' := LiftCompl) (r := r) (q := q) (ev := ev) (e' := torusSteps m)
    (hrq := hrq) (l := la) (hl := List.Perm.refl _)
    (hev := hev2) (cl := fun a : active ↦ cl a.val) (hdcl := hdcl')
    (yJ := fun a : active ↦ yJ a.val) (hcl := fun a ↦ hcl a.val)
    (L := fun a : active ↦ L a.val) (s' := sLift) (hg := hgLift)
    (t := fun a : active ↦ t a.val) (ht := fun a ↦ ht a.val)
    (x := fun a : active ↦ x a.val) (hx := fun a ↦ hx a.val)
    (lo := fun a : active ↦ lo a.val) (hi := fun a : active ↦ hi a.val)
    (hs := fun a ↦ hs a.val) (Ā := fun a : active ↦ Ā time a.val)
    (η := η) (hĀ := hĀ) (bph := if time = t₀ then ((r / 2 : ℝ) : AddCircle r) else 0)
    (β := temporalSlice time β) (N := Nbg) (hN := hNbg) (hNC := hNCbg)
    (b := 0) (b' := 0)
    (count := fun a : active ↦ count a.val) (δ := fun a : active ↦ δ a.val)
    (Q := fun a : active ↦ Q a.val) (lam := fun a : active ↦ lam a.val)
    (a := fun a : active ↦ c a.val) (M := fun a : active ↦ M a.val)
    (u := fun a : active ↦ u a.val) (hQ := fun a ↦ hQ a.val)
    (hδ := fun a ↦ hδ a.val) (hM := fun a ↦ hM a.val)
    (hu := fun a ↦ hu a.val) (heqx := fun a ↦ heqx a.val)
  refine key.elim fun hN' key ↦ key.elim fun hNC' key ↦ ?_
  have hphase (v : CubicalCell Y (Fin 2) 0) :
      temporalPhase τ (torusSteps m) r time β₀ v =
        if time = t₀ then ((r / 2 : ℝ) : AddCircle r) else 0 :=
    temporalPhase_eq_of_linkField_eq_slabBackground τ (torusSteps m)
      hr.ne' background.choose_spec.2 time v
  have hfamily : kr = _ := funext fun a ↦ funext fun v ↦ funext fun w ↦ hkr a v w
  have hop : rootProd time * B time * rootProd time =
      rootProd time ∘L B time ∘L rootProd time := rfl
  refine Eq.trans ?_ (congrArg (fun A : Op ↦ zSigma •
    sliceInsertionSandwich (e := torusSteps m) (N := Nbg') (k := 0) Fact.out 0 0
      hNbg' hNCbg' η A) hop)
  simp only [D, Ψ, h, hphase, rootProd, sqrt, Kprod, Tcompl, B, l, List.map_map,
    Function.comp_def, hTcompl, hfamily]
  have htransfer := key.2.2
  dsimp only [ν, zSigma, P, R, heat, φ]
  dsimp only [la, sLift, Function.comp_def] at htransfer
  with_reducible_and_instances simpa only [Nat.zero_add] using htransfer

end AbelianGauge

/-- info: 'AbelianGauge.twistedOp_gaussianKernel_linkRead_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.twistedOp_gaussianKernel_linkRead_equiv
