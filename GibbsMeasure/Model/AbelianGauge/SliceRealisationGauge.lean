/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceInsertionKernel
public import GibbsMeasure.Model.AbelianGauge.SliceRealisationCommute

/-!
# Gauge invariance of local slice realisations

The local coefficient's Fock grade cancels the Weyl phase under the actual slab gauge
unitary. Averaging gives commutation with the slab-charge projection.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain Complex AffineSignedPerm ExteriorAlgebra
open scoped InnerProductSpace RealInnerProductSpace

namespace AbelianGauge

/-- Every integrable electric function commutes with each actual gauge unitary. -/
theorem twistedOp_sliceElectric_comp_sliceGaugeUnitary
    {X ι K V : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Fintype K] [DecidableEq K]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {e : ι → X} {r : ℝ} {k : ℕ} (hr : 0 < r)
    (L : V →ₗ[ℝ] CubicalCell X ι (k + 1) → ℝ)
    (ζ : K → CubicalCell X ι k → ℤ)
    {ν : Measure V} {h : V → ℂ} (hh : Integrable h ν) (ξ : V)
    (a : CubicalCell X ι k → ℝ) :
    Commute (Lp.twistedOp ν h (sliceElectric e K hr L) ξ)
      (sliceGaugeUnitary e r k K hr ζ a) := by
  let τ (y : Configuration e r (k + 1)) :
      Lp ℂ 2 (sliceMeasure e r (k + 1) K) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r (k + 1) K) := (sliceTranslation K hr y).val
  refine Lp.twistedOp_comp_eq_comp_twistedOp hh (norm_sliceElectric_le hr)
    (stronglyMeasurable_inner_sliceElectric hr) (fun v ↦ ?_) ξ
  have hD : Commute (τ (realShift e r (k + 1) (L v)))
      (Lp.fibreMatrix (Matrix.diagonal fun i ↦ gaugeCharacter r (ζ i) a)) :=
    sliceTranslation_comp_fibreMatrix hr _ _
  have hτ : Commute (τ (realShift e r (k + 1) (L v)))
      (τ (-realShift e r (k + 1) (coboundary e k a))) :=
    (sliceTranslation_comp hr _ _).trans
      ((congrArg τ (add_comm _ _)).trans (sliceTranslation_comp hr _ _).symm)
  exact hD.mul_right hτ

variable {n : ℕ} {Y J spin S : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
  [Fintype J] [Fintype spin] [Fintype S] [LinearOrder (J × Fin 2 × spin)]
  {e : Fin n → Y} {r q : ℝ}
  [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
  [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]

/-- The Fock coefficient's gauge grade cancels the translated Weyl phase on the slab. -/
theorem slicePhase_fockLocalisation_comp_sliceGaugeUnitary
    (hr : 0 < r) (hrq : r * q = 2 * Real.pi)
    (cl : J ↪ SlabLabel n Y) (yJ : J → Fin n → ℤ)
    (hcl : ∀ j, (cl j).1 = Fintype.linearCombination ℤ e (yJ j))
    (L : S → (Fin n → ℤ) × Fin n) {δ : EuclideanSpace ℝ S}
    (hδ : HasIntegerCharge 0 q (fun σ ↦ linkEquiv (L σ)) δ)
    {M : Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ}
    (hM : Matrix.toEuclideanCLM (𝕜 := ℂ) M ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom δ)
    (a : CubicalCell Y (Fin n) 0 → ℝ) :
    Commute (sliceGaugeUnitary e r 0 (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr
      (slabCharge spin) a)
      (slicePhase (k := 0) e (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr
        (Fintype.linearCombination ℤ e) (fun σ ↦ linkEquiv (L σ)) δ *
        Lp.fibreMatrix (fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2)
          (revLinkModeEmb cl) M)) := by
  let H := Lp ℂ 2 (sliceMeasure e r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2)))
  let W : H →L[ℂ] H := slicePhase (k := 0) e (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr
    (Fintype.linearCombination ℤ e) (fun σ ↦ linkEquiv (L σ)) δ
  let U := fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb cl) M
  let F : H →L[ℂ] H := Lp.fibreMatrix U
  let D : H →L[ℂ] H := Lp.fibreMatrix (Matrix.diagonal fun i ↦
    gaugeCharacter r (slabCharge spin i) a)
  let A : H →L[ℂ] H := (sliceTranslation (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr
    (-realShift e r (0 + 1) (coboundary e 0 a))).val
  let p : ℝ := inner ℝ δ (linkRead 1 (fun σ ↦ linkEquiv (L σ))
    fun b ↦ coboundary e 0 a ⟨Fintype.linearCombination ℤ e b.site, b.dirs⟩)
  have hp : p = inner ℝ δ (WithLp.toLp 2 (linkGradient L
      fun y ↦ a (vertexEquiv (Fintype.linearCombination ℤ e y)))) := by
    have hd : linkRead 1 (fun σ ↦ linkEquiv (L σ))
        (fun b ↦ coboundary e 0 a ⟨Fintype.linearCombination ℤ e b.site, b.dirs⟩) =
          WithLp.toLp 2 (linkGradient L
            fun y ↦ a (vertexEquiv (Fintype.linearCombination ℤ e y))) := by
      ext σ
      exact (congrFun (linkGradient_eq_coboundary (e' := e) L a) σ).symm
    exact congrArg (inner ℝ δ) hd
  change Commute (D * A) (W * F)
  have hDF : D * F = cexp ((p : ℂ) * I) • (F * D) := by
    change Lp.fibreMatrix (Matrix.diagonal fun i ↦ gaugeCharacter r (slabCharge spin i) a) ∘L
      Lp.fibreMatrix U = cexp ((p : ℂ) * I) • (Lp.fibreMatrix U ∘L
        Lp.fibreMatrix (Matrix.diagonal fun i ↦ gaugeCharacter r (slabCharge spin i) a))
    rw [← Lp.fibreMatrix_mul, ← Lp.fibreMatrix_mul]
    have hm : (Matrix.diagonal fun i ↦ gaugeCharacter r (slabCharge spin i) a) * U =
        cexp ((p : ℂ) * I) • (U * Matrix.diagonal fun i ↦
          gaugeCharacter r (slabCharge spin i) a) := by
      ext i j
      simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
        smul_eq_mul, hp] using fockLocalisation_entry_gaugeCharacter hrq cl yJ hcl L hM a i j
    rw [hm]
    simp only [Lp.fibreMatrix, Matrix.smul_apply, Finset.smul_sum, smul_smul, smul_eq_mul]
  have hAW : A * W = cexp (-(p : ℂ) * I) • (W * A) := by
    have hφ (v : Fin n → ℤ) (i : Fin n) :
        Fintype.linearCombination ℤ e (v + Pi.single i 1) =
          Fintype.linearCombination ℤ e v + e i := by simp [map_add]
    have h := sliceElectric_comp_slicePhase_linkRead (I :=
      Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr hφ hrq hδ
      (LinearMap.toSpanSingleton ℝ (CubicalCell Y (Fin n) 1 → ℝ)
        (-coboundary e 0 a)) (1 : ℝ)
    simp only [LinearMap.toSpanSingleton_apply, one_smul, sliceElectric, map_neg] at h
    change A * W = cexp ((inner ℝ δ (linkRead 1 (fun σ ↦ linkEquiv (L σ))
      (-(fun b ↦ coboundary e 0 a ⟨Fintype.linearCombination ℤ e b.site, b.dirs⟩))) : ℂ) * I) •
        (W * A) at h
    simpa only [map_neg, inner_neg_right, ofReal_neg] using h
  have hDW : D * W = W * D := slicePhase_comp_fibreMatrix (k := 0) hr δ _ |>.symm
  have hAF : A * F = F * A := sliceTranslation_comp_fibreMatrix hr _ U
  have hc : cexp (-(p : ℂ) * I) * cexp ((p : ℂ) * I) = 1 := by
    rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  calc
    (D * A) * (W * F) = D * (A * W) * F := by simp only [mul_assoc]
    _ = D * (cexp (-(p : ℂ) * I) • (W * A)) * F :=
      congrArg (fun Z : H →L[ℂ] H ↦ D * Z * F) hAW
    _ = cexp (-(p : ℂ) * I) • ((D * W) * (A * F)) := by
      simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = cexp (-(p : ℂ) * I) • ((W * D) * (F * A)) :=
      congrArg₂ (fun Z Z' : H →L[ℂ] H ↦ cexp (-(p : ℂ) * I) • (Z * Z')) hDW hAF
    _ = cexp (-(p : ℂ) * I) • (W * (D * F) * A) := by simp only [mul_assoc]
    _ = cexp (-(p : ℂ) * I) • (W * (cexp ((p : ℂ) * I) • (F * D)) * A) :=
      congrArg (fun Z : H →L[ℂ] H ↦ cexp (-(p : ℂ) * I) • (W * Z * A)) hDF
    _ = (W * F) * (D * A) := by
      simp only [mul_smul_comm, smul_mul_assoc, smul_smul, hc, one_smul, mul_assoc]

/-- Every original local Weyl element, with arbitrary modulation, commutes with the
actual slab gauge unitary. Its graded presentation is constructed from algebra membership. -/
theorem sliceRealisation_conj_comp_sliceGaugeUnitary
    (hr : 0 < r) (hrq : r * q = 2 * Real.pi)
    (cl : J ↪ SlabLabel n Y) (yJ : J → Fin n → ℤ)
    (hcl : ∀ j, (cl j).1 = Fintype.linearCombination ℤ e (yJ j))
    (L : S → (Fin n → ℤ) × Fin n)
    (hs : Function.Injective fun σ ↦ (linkEquiv
      (Fintype.linearCombination ℤ e (L σ).1, (L σ).2) : CubicalCell Y (Fin n) 1))
    {x : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge
      (fun σ ↦ linkEquiv (L σ)))
    (β : EuclideanSpace ℝ S) (a : CubicalCell Y (Fin n) 0 → ℝ) :
    Commute (sliceGaugeUnitary e r 0 (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr
      (slabCharge spin) a)
      (sliceRealisation (k := 0) e (SlabIndex spin n Y ×ₗ Fin 2) hr
        (Fintype.linearCombination ℤ e) (fun σ ↦ linkEquiv (L σ)) (revLinkModeEmb cl) q
        (Lp.weyl (EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) β * x *
          Lp.weyl (EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) (-β))) := by
  obtain ⟨m, δ₀, ν, h, Υ, hν, hh, hΥ, hx⟩ := Lp.exists_eq_weylPresentation hx
  let : DecidableEq (EuclideanSpace ℂ (Finset (J × Fin 2 × spin)) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) := Classical.decEq _
  let δ := fun j ↦ if Υ j = 0 then 0 else δ₀ j
  let M := fun j ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Υ j)
  have hδ (j) : HasIntegerCharge 0 q (fun σ ↦ linkEquiv (L σ)) (δ j) := by
    dsimp only [δ]
    split_ifs with h0
    · exact fun l ↦ ⟨0, by simp⟩
    · exact hasIntegerCharge_of_mem_gaugeGrading q _ _ (hΥ j) h0
  have hM (j) : Matrix.toEuclideanCLM (𝕜 := ℂ) (M j) ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom (δ j) := by
    simp only [M, StarAlgEquiv.apply_symm_apply]
    dsimp only [δ]
    split_ifs with h0
    · rw [h0]
      exact zero_mem _
    · exact hΥ j
  have heqx : x = Lp.weylPresentation (EuclideanSpace ℂ (Finset (J × Fin 2 × spin)))
      δ ν h (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (M j)) := by
    rw [hx]
    simp only [Lp.weylPresentation, M, StarAlgEquiv.apply_symm_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [δ]
    split_ifs with h0
    · rw [h0, show BoundedContinuousFunction.const (EuclideanSpace ℝ S)
        (0 : EuclideanSpace ℂ (Finset (J × Fin 2 × spin)) →L[ℂ]
          EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) = 0 from rfl,
        Lp.mulL_zero, mul_zero, mul_zero]
    · rfl
  have hφ (v : Fin n → ℤ) (i : Fin n) :
      Fintype.linearCombination ℤ e (v + Pi.single i 1) =
        Fintype.linearCombination ℤ e v + e i := by simp [map_add]
  rw [heqx, sliceRealisation_conj_eq (revLinkModeEmb cl) hr hφ hs hrq hh hδ M β,
    Lp.weylFibre]
  refine Commute.sum_right _ _ _ fun j _ ↦ ?_
  let H := ↥(Lp ℂ 2 (sliceMeasure e r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2))))
  let W : H →L[ℂ] H := slicePhase (k := 0) e (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr
    (Fintype.linearCombination ℤ e) (fun σ ↦ linkEquiv (L σ)) (δ j)
  let E : H →L[ℂ] H := Lp.twistedOp (ν j) (h j)
    (sliceElectric e (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr
      (linkExtension (Fintype.linearCombination ℤ e) (fun σ ↦ linkEquiv (L σ))))
    (-(2 * Real.pi)⁻¹ • β)
  let F : H →L[ℂ] H := Lp.fibreMatrix
    (fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb cl) (M j))
  let G : H →L[ℂ] H := sliceGaugeUnitary e r 0
    (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr (slabCharge spin) a
  have hWF : Commute G (W * F) :=
    slicePhase_fockLocalisation_comp_sliceGaugeUnitary hr hrq cl yJ hcl L (hδ j) (hM j) a
  have hE : Commute G E := (twistedOp_sliceElectric_comp_sliceGaugeUnitary hr _ _
    (hh j) (-(2 * Real.pi)⁻¹ • β) a).symm
  have hEF : E * F = F * E := twistedOp_sliceElectric_comp_fibreMatrix hr (hh j) _ _
  have heq : W * E * F = (W * F) * E :=
    (mul_assoc W E F).trans ((congrArg (W * ·) hEF).trans (mul_assoc W F E).symm)
  change G * (W * E * F) = (W * E * F) * G
  exact (congrArg (G * ·) heq).trans
    ((hWF.mul_right hE).eq.trans (congrArg (· * G) heq).symm)

/-- Every original modulated local Weyl element commutes with the actual slab-charge
gauge projection, by averaging its derived gauge-unitary commutation. -/
theorem sliceRealisation_conj_comp_sliceGaugeProjection
    (hr : 0 < r) (hrq : r * q = 2 * Real.pi)
    (cl : J ↪ SlabLabel n Y) (yJ : J → Fin n → ℤ)
    (hcl : ∀ j, (cl j).1 = Fintype.linearCombination ℤ e (yJ j))
    (L : S → (Fin n → ℤ) × Fin n)
    (hs : Function.Injective fun σ ↦ (linkEquiv
      (Fintype.linearCombination ℤ e (L σ).1, (L σ).2) : CubicalCell Y (Fin n) 1))
    {x : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge
      (fun σ ↦ linkEquiv (L σ)))
    (β : EuclideanSpace ℝ S) :
    Commute
      (sliceRealisation (k := 0) e (SlabIndex spin n Y ×ₗ Fin 2) hr
        (Fintype.linearCombination ℤ e) (fun σ ↦ linkEquiv (L σ)) (revLinkModeEmb cl) q
        (Lp.weyl (EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) β * x *
          Lp.weyl (EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) (-β)))
      (sliceGaugeProjection e r 0 (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr
        (slabCharge spin)) := by
  let H := ↥(Lp ℂ 2 (sliceMeasure e r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2))))
  let T : H →L[ℂ] H := sliceRealisation (k := 0) e (SlabIndex spin n Y ×ₗ Fin 2) hr
    (Fintype.linearCombination ℤ e) (fun σ ↦ linkEquiv (L σ)) (revLinkModeEmb cl) q
    (Lp.weyl (EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) β * x *
      Lp.weyl (EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) (-β))
  let P : H →L[ℂ] H := sliceGaugeProjection e r 0
    (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr (slabCharge spin)
  let U := sliceGaugeUnitary e r 0 (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr
    (slabCharge spin)
  have hU (a) : Commute (U a) T :=
    sliceRealisation_conj_comp_sliceGaugeUnitary hr hrq cl yJ hcl L hs hx β a
  change T ∘L P = P ∘L T
  ext f : 1
  refine ext_inner_left ℂ fun v ↦ ?_
  let c : ℂ := (((r ^ Fintype.card (CubicalCell Y (Fin n) 0))⁻¹ : ℝ) : ℂ)
  change ⟪v, T (P f)⟫_ℂ = ⟪v, P (T f)⟫_ℂ
  calc
    ⟪v, T (P f)⟫_ℂ = ⟪ContinuousLinearMap.adjoint T v, P f⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left T (P f) v).symm
    _ = c * ∫ a in Set.univ.pi fun _ : CubicalCell Y (Fin n) 0 ↦ Set.Ico (0 : ℝ) r,
        ⟪ContinuousLinearMap.adjoint T v, U a f⟫_ℂ :=
      inner_sliceGaugeProjection hr (slabCharge spin) _ _
    _ = c * ∫ a in Set.univ.pi fun _ : CubicalCell Y (Fin n) 0 ↦ Set.Ico (0 : ℝ) r,
        ⟪v, U a (T f)⟫_ℂ := by
      apply congrArg (c * ·)
      exact integral_congr_ae (ae_of_all _ fun a ↦
        (ContinuousLinearMap.adjoint_inner_left T (U a f) v).trans
          (congrArg (fun Z : H →L[ℂ] H ↦ ⟪v, Z f⟫_ℂ) (hU a).eq.symm))
    _ = ⟪v, P (T f)⟫_ℂ := (inner_sliceGaugeProjection hr (slabCharge spin) _ _).symm

/-- The ordered product of the original modulated local Weyl elements commutes with
the actual slab-charge projection, for arbitrary local real characters and ordering. -/
theorem list_prod_sliceRealisation_conj_comp_sliceGaugeProjection
    {n : ℕ} {Y spin α : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    [Fintype spin] {J S : α → Type*} [∀ j, Fintype (J j)] [∀ j, Fintype (S j)]
    [∀ j, LinearOrder (J j × Fin 2 × spin)]
    {e : Fin n → Y} {r q : ℝ}
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    (hr : 0 < r) (hrq : r * q = 2 * Real.pi)
    (cl : ∀ j, J j ↪ SlabLabel n Y) (yJ : ∀ j, J j → Fin n → ℤ)
    (hcl : ∀ j z, (cl j z).1 = Fintype.linearCombination ℤ e (yJ j z))
    (L : ∀ j, S j → (Fin n → ℤ) × Fin n)
    (hs : ∀ j, Function.Injective fun σ ↦ (linkEquiv
      (Fintype.linearCombination ℤ e (L j σ).1, (L j σ).2) : CubicalCell Y (Fin n) 1))
    {x : ∀ j, Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S j))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S j)))}
    (hx : ∀ j, x j ∈ localWeylAlgebra 0 q
      (fun m : J j × Fin 2 × spin ↦ vertexEquiv (yJ j m.1)) modeCharge
      (fun σ ↦ linkEquiv (L j σ)))
    (β : ∀ j, EuclideanSpace ℝ (S j)) (l : List α) :
    Commute (l.map fun j ↦
      sliceRealisation (k := 0) e (SlabIndex spin n Y ×ₗ Fin 2) hr
        (Fintype.linearCombination ℤ e) (fun σ ↦ linkEquiv (L j σ)) (revLinkModeEmb (cl j)) q
        (Lp.weyl (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) (β j) * x j *
          Lp.weyl (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) (-β j))).prod
      (sliceGaugeProjection e r 0 (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr
        (slabCharge spin)) := by
  refine Commute.list_prod_left _ _ fun A hA ↦ ?_
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hA
  exact sliceRealisation_conj_comp_sliceGaugeProjection hr hrq (cl j) (yJ j) (hcl j)
    (L j) (hs j) (hx j) (β j)

end AbelianGauge
