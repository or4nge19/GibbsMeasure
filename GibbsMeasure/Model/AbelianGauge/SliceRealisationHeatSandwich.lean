/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceRealisationGauge
public import GibbsMeasure.Model.AbelianGauge.SliceRealisationHeatSqrt

/-!
# Normalized heat sandwiches of original local slice operators

The complete electric transfer is a sandwich by two native CFC square roots. Gauge
commutation and complementary heat commutation are derived for the original local factors.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain Complex AffineSignedPerm ExteriorAlgebra

universe u

namespace AbelianGauge

/-- Reflected Gaussian electric kernels form the heat semigroup, with arbitrary real
Fourier character. The reflection matches the local-realisation Fourier convention. -/
theorem twistedOp_sliceElectric_gaussianKernel_neg_smul_one_add
    {X ι I S : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Finite I]
    [Fintype S] [DecidableEq S] {e : ι → X} {r : ℝ} {k : ℕ}
    (hr : 0 < r) (L : EuclideanSpace ℝ S →ₗ[ℝ] CubicalCell X ι k → ℝ)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (ξ : EuclideanSpace ℝ S) :
    Lp.twistedOp volume (fun w : EuclideanSpace ℝ S ↦
        Matrix.gaussianKernel (u • 1) 0 (-w).ofLp) (sliceElectric e I hr L) ξ *
      Lp.twistedOp volume (fun w : EuclideanSpace ℝ S ↦
        Matrix.gaussianKernel (v • 1) 0 (-w).ofLp) (sliceElectric e I hr L) ξ =
      Lp.twistedOp volume (fun w : EuclideanSpace ℝ S ↦
        Matrix.gaussianKernel ((u + v) • 1) 0 (-w).ofLp) (sliceElectric e I hr L) ξ := by
  have hneg (t : ℝ) : (fun w : EuclideanSpace ℝ S ↦
      Matrix.gaussianKernel (t • 1) 0 (-w).ofLp) =
      fun w : EuclideanSpace ℝ S ↦ Matrix.gaussianKernel (t • 1) 0 w.ofLp := by
    funext w
    simpa only [neg_zero, WithLp.ofLp_neg] using
      Matrix.gaussianKernel_neg_neg (t • 1) (0 : S → ℂ) w.ofLp
  have h := Lp.twistedOp_gaussianKernel_add (sliceElectric_add (e := e) (I := I) (L := L) hr)
    (norm_sliceElectric_le hr) (stronglyMeasurable_inner_sliceElectric hr)
    (Matrix.PosDef.one.smul hu) (Matrix.PosDef.one.smul hv) (0 : S → ℂ) 0 ξ
  have hparam : u • (1 : Matrix S S ℝ) + v • 1 = (u + v) • 1 := (add_smul _ _ _).symm
  simpa only [hneg, hparam, add_zero, ContinuousLinearMap.mul_def] using h.symm

/-- The complete electric transfer of the original local operators is a sandwich by
two normalized CFC roots. Each root carries exactly the gauge-volume square root. -/
theorem sqrt_list_prod_sliceRealisation_conj_heat_sandwich
    {n : ℕ} {Y spin α : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    [Fintype spin] [Fintype α] {J : α → Type*} {S : α → Type u}
    [∀ j, Fintype (J j)] [∀ j, Fintype (S j)]
    [∀ j, LinearOrder (J j × Fin 2 × spin)]
    {S' : Type u} [Fintype S'] [DecidableEq S'] {e : Fin n → Y} {r q : ℝ}
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    (hr : 0 < r) (hrq : r * q = 2 * Real.pi)
    (cl : ∀ j, J j ↪ SlabLabel n Y) (yJ : ∀ j, J j → Fin n → ℤ)
    (hcl : ∀ j z, (cl j z).1 = Fintype.linearCombination ℤ e (yJ j z))
    (L : ∀ j, S j → (Fin n → ℤ) × Fin n)
    (s' : S' → CubicalCell (Fin n → ℤ) (Fin n) 1)
    (hg : Function.Bijective (Sum.elim
      (fun σ : Sigma S ↦ (linkEquiv
        (Fintype.linearCombination ℤ e (L σ.1 σ.2).1, (L σ.1 σ.2).2) :
          CubicalCell Y (Fin n) 1))
      fun σ ↦ ⟨Fintype.linearCombination ℤ e (s' σ).site, (s' σ).dirs⟩))
    {x : ∀ j, Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S j))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S j)))}
    (hx : ∀ j, x j ∈ localWeylAlgebra 0 q
      (fun m : J j × Fin 2 × spin ↦ vertexEquiv (yJ j m.1)) modeCharge
      (fun σ ↦ linkEquiv (L j σ)))
    (β : ∀ j, EuclideanSpace ℝ (S j)) (β' : EuclideanSpace ℝ S')
    (l : List α) (hl : l.Perm Finset.univ.toList)
    (t : α → ℝ) (ht : ∀ j, 0 < t j) {t' : ℝ} (ht' : 0 < t') :
    let H := ↥(Lp ℂ 2 (sliceMeasure e r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2))))
    letI : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
    letI : Module ℝ (H →L[ℂ] H) :=
      (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
    letI : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
    letI : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
    let R := fun j z ↦ sliceRealisation (k := 0) e (SlabIndex spin n Y ×ₗ Fin 2) hr
      (Fintype.linearCombination ℤ e) (fun σ ↦ linkEquiv (L j σ)) (revLinkModeEmb (cl j)) q
      (Lp.weyl (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) (β j) * z *
        Lp.weyl (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) (-β j))
    let F := fun (u : α → ℝ) (hu : ∀ j, 0 < u j) ↦ (l.map fun j ↦ R j
      (Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin)))
        (Lp.heatSymbol (V := EuclideanSpace ℝ (S j))
          (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) (u j) (hu j).le))).prod
    let E := fun v : ℝ ↦ Lp.twistedOp volume (fun w : EuclideanSpace ℝ S' ↦
      Matrix.gaussianKernel (v • 1) 0 (-w).ofLp)
      (sliceElectric (k := 0 + 1) e (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr
        (linkExtension (Fintype.linearCombination ℤ e) s')) (-(2 * Real.pi)⁻¹ • β')
    let B : H →L[ℂ] H := (l.map fun j ↦ R j (x j)).prod
    let P : H →L[ℂ] H := sliceGaugeProjection e r 0
      (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr (slabCharge spin)
    let c : ℂ := ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ)
    let d : ℂ := ((r ^ ((Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) / 2) : ℝ) : ℂ)
    let K : H →L[ℂ] H := c • ((F (fun j ↦ 2 * t j)
      (fun j ↦ mul_pos two_pos (ht j)) * E (2 * t')) ∘L P)
    CFC.sqrt K = d • ((F t ht * E t') ∘L P) ∧
      CFC.sqrt K * B * CFC.sqrt K = c • (((F t ht * B * F t ht) * E (2 * t')) ∘L P) := by
  intro H R F E B P c d K
  let : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
  let : Module ℝ (H →L[ℂ] H) :=
    (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
  let : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
  let : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
  let φ := Fintype.linearCombination ℤ e
  let s := fun j σ ↦ linkEquiv (L j σ)
  have hφ (v : Fin n → ℤ) (i : Fin n) : φ (v + Pi.single i 1) = φ v + e i := by
    simp [φ, map_add]
  have hs (j : α) : Function.Injective fun σ ↦
      (⟨φ (s j σ).site, (s j σ).dirs⟩ : CubicalCell Y (Fin n) 1) := by
    intro v w hvw
    have he := Sum.inl_injective (hg.injective (a₁ := Sum.inl ⟨j, v⟩)
      (a₂ := Sum.inl ⟨j, w⟩) hvw)
    exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
  have hd (j σ σ') : (⟨φ (s j σ).site, (s j σ).dirs⟩ : CubicalCell Y (Fin n) 1) ≠
      ⟨φ (s' σ').site, (s' σ').dirs⟩ := by
    intro h
    exact Sum.inl_ne_inr (hg.injective (a₁ := Sum.inl ⟨j, σ⟩) (a₂ := Sum.inr σ') h)
  have hroot : CFC.sqrt K = d • ((F t ht * E t') ∘L P) := by
    have h := sqrt_normalized_list_prod_sliceRealisation_conj_heat_comp_twistedOp
      (fun j ↦ revLinkModeEmb (cl j)) hr φ hφ hrq s s' hg l hl
      (fun j ↦ 2 * t j) (fun j ↦ mul_pos two_pos (ht j)) (mul_pos two_pos ht')
      β β' (slabCharge spin)
    have hhalf (v : ℝ) : 2 * v / 2 = v := by ring
    simpa only [hhalf] using h
  refine ⟨hroot, ?_⟩
  let heat := fun j ↦ Lp.fourierMultiplierStarAlgHom
    (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin)))
    (Lp.heatSymbol (V := EuclideanSpace ℝ (S j))
      (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) (t j) (ht j).le)
  have hheat (j) : heat j ∈ localWeylAlgebra 0 q
      (fun m : J j × Fin 2 × spin ↦ vertexEquiv (yJ j m.1)) modeCharge (s j) :=
    fourierMultiplier_heatSymbol_mem_localWeylAlgebra q _ _ (ht j).le
  have hint := (EuclideanSpace.integrable_gaussianKernel
    (Matrix.PosDef.one.smul ht') (0 : S' → ℂ)).comp_neg
  have hBP : Commute B P := list_prod_sliceRealisation_conj_comp_sliceGaugeProjection
    hr hrq cl yJ hcl L hs hx β l
  have hFP : Commute (F t ht) P := list_prod_sliceRealisation_conj_comp_sliceGaugeProjection
    hr hrq cl yJ hcl L hs hheat β l
  have hBE : Commute B (E t') :=
    list_prod_sliceRealisation_conj_comp_twistedOp_of_disjoint
      (fun j ↦ revLinkModeEmb (cl j)) hr φ hφ s hs hrq hx s' hd hint
      (-(2 * Real.pi)⁻¹ • β') β l
  have hFE : Commute (F t ht) (E t') :=
    list_prod_sliceRealisation_conj_comp_twistedOp_of_disjoint
      (fun j ↦ revLinkModeEmb (cl j)) hr φ hφ s hs hrq hheat s' hd hint
      (-(2 * Real.pi)⁻¹ • β') β l
  have hEP : Commute (E t') P := twistedOp_sliceElectric_comp_sliceGaugeProjection
    hr (linkExtension φ s') (slabCharge spin) hint (-(2 * Real.pi)⁻¹ • β')
  have hPP : P * P = P := isIdempotentElem_sliceGaugeProjection hr (slabCharge spin)
  have hEE : E t' * E t' = E (2 * t') := by
    have htwo : t' + t' = 2 * t' := (two_mul t').symm
    simpa only [htwo] using twistedOp_sliceElectric_gaussianKernel_neg_smul_one_add
      (e := e) (k := 0 + 1) (I := Finset (SlabIndex spin n Y ×ₗ Fin 2))
      hr (linkExtension φ s') ht' ht'
      (-(2 * Real.pi)⁻¹ • β')
  have halg (f e p b : H →L[ℂ] H)
      (hpb : Commute p b) (hpf : Commute p f) (hpe : Commute p e)
      (heb : Commute e b) (hef : Commute e f) (hpp : p * p = p) :
      (f * e * p) * b * (f * e * p) = (f * b * f) * (e * e) * p := by
    calc
      (f * e * p) * b * (f * e * p) = f * e * (p * b) * f * e * p := by
        simp only [mul_assoc]
      _ = f * e * (b * p) * f * e * p :=
        congrArg (fun Z : H →L[ℂ] H ↦ f * e * Z * f * e * p) hpb.eq
      _ = f * (e * b) * (p * f) * e * p := by simp only [mul_assoc]
      _ = f * (b * e) * (f * p) * e * p :=
        congrArg₂ (fun U V : H →L[ℂ] H ↦ f * U * V * e * p) heb.eq hpf.eq
      _ = f * b * (e * f) * (p * e) * p := by simp only [mul_assoc]
      _ = f * b * (f * e) * (e * p) * p :=
        congrArg₂ (fun U V : H →L[ℂ] H ↦ f * b * U * V * p) hef.eq hpe.eq
      _ = (f * b * f) * (e * e) * (p * p) := by simp only [mul_assoc]
      _ = (f * b * f) * (e * e) * p :=
        congrArg (fun Z : H →L[ℂ] H ↦ (f * b * f) * (e * e) * Z) hpp
  have hprod : ((F t ht * E t') * P) * B * ((F t ht * E t') * P) =
      (F t ht * B * F t ht) * E (2 * t') * P :=
    (halg (F t ht) (E t') P B hBP.symm hFP.symm hEP.symm hBE.symm hFE.symm hPP).trans
      (congrArg (fun Z : H →L[ℂ] H ↦ (F t ht * B * F t ht) * Z * P) hEE)
  have hdd : d * d = c := by
    dsimp [d, c]
    rw [← Complex.ofReal_mul, ← Real.rpow_add hr, add_halves, Real.rpow_natCast]
  exact (congrArg₂ (fun U V : H →L[ℂ] H ↦ U * B * V) hroot hroot).trans (by
    simp only [ContinuousLinearMap.mul_def] at hprod ⊢
    simpa only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_smul,
      hdd] using congrArg (fun Z : H →L[ℂ] H ↦ (d * d) • Z) hprod)

/-- The complementary quarter-time instance used by the source transfer: local
parameters double in K, the complement has time 1/2, and its root has time 1/4. -/
theorem sqrt_list_prod_sliceRealisation_conj_heat_sandwich_quarter
    {n : ℕ} {Y spin α : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    [Fintype spin] [Fintype α] {J : α → Type*} {S : α → Type u}
    [∀ j, Fintype (J j)] [∀ j, Fintype (S j)]
    [∀ j, LinearOrder (J j × Fin 2 × spin)]
    {S' : Type u} [Fintype S'] [DecidableEq S'] {e : Fin n → Y} {r q : ℝ}
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    (hr : 0 < r) (hrq : r * q = 2 * Real.pi)
    (cl : ∀ j, J j ↪ SlabLabel n Y) (yJ : ∀ j, J j → Fin n → ℤ)
    (hcl : ∀ j z, (cl j z).1 = Fintype.linearCombination ℤ e (yJ j z))
    (L : ∀ j, S j → (Fin n → ℤ) × Fin n)
    (s' : S' → CubicalCell (Fin n → ℤ) (Fin n) 1)
    (hg : Function.Bijective (Sum.elim
      (fun σ : Sigma S ↦ (linkEquiv
        (Fintype.linearCombination ℤ e (L σ.1 σ.2).1, (L σ.1 σ.2).2) :
          CubicalCell Y (Fin n) 1))
      fun σ ↦ ⟨Fintype.linearCombination ℤ e (s' σ).site, (s' σ).dirs⟩))
    {x : ∀ j, Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S j))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S j)))}
    (hx : ∀ j, x j ∈ localWeylAlgebra 0 q
      (fun m : J j × Fin 2 × spin ↦ vertexEquiv (yJ j m.1)) modeCharge
      (fun σ ↦ linkEquiv (L j σ)))
    (β : ∀ j, EuclideanSpace ℝ (S j)) (β' : EuclideanSpace ℝ S')
    (l : List α) (hl : l.Perm Finset.univ.toList)
    (t : α → ℝ) (ht : ∀ j, 0 < t j) :
    let H := ↥(Lp ℂ 2 (sliceMeasure e r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2))))
    letI : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
    letI : Module ℝ (H →L[ℂ] H) :=
      (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
    letI : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
    letI : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
    let R := fun j z ↦ sliceRealisation (k := 0) e (SlabIndex spin n Y ×ₗ Fin 2) hr
      (Fintype.linearCombination ℤ e) (fun σ ↦ linkEquiv (L j σ)) (revLinkModeEmb (cl j)) q
      (Lp.weyl (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) (β j) * z *
        Lp.weyl (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) (-β j))
    let F := fun (u : α → ℝ) (hu : ∀ j, 0 < u j) ↦ (l.map fun j ↦ R j
      (Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin)))
        (Lp.heatSymbol (V := EuclideanSpace ℝ (S j))
          (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) (u j) (hu j).le))).prod
    let E := fun v : ℝ ↦ Lp.twistedOp volume (fun w : EuclideanSpace ℝ S' ↦
      Matrix.gaussianKernel (v • 1) 0 (-w).ofLp)
      (sliceElectric (k := 0 + 1) e (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr
        (linkExtension (Fintype.linearCombination ℤ e) s')) (-(2 * Real.pi)⁻¹ • β')
    let B : H →L[ℂ] H := (l.map fun j ↦ R j (x j)).prod
    let P : H →L[ℂ] H := sliceGaugeProjection e r 0
      (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr (slabCharge spin)
    let c : ℂ := ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ)
    let d : ℂ := ((r ^ ((Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) / 2) : ℝ) : ℂ)
    let K : H →L[ℂ] H := c • ((F (fun j ↦ 2 * t j)
      (fun j ↦ mul_pos two_pos (ht j)) * E (1 / 2)) ∘L P)
    CFC.sqrt K = d • ((F t ht * E (1 / 4)) ∘L P) ∧
      CFC.sqrt K * B * CFC.sqrt K = c • (((F t ht * B * F t ht) * E (1 / 2)) ∘L P) := by
  intro H R F E B P c d K
  let : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
  let : Module ℝ (H →L[ℂ] H) :=
    (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
  let : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
  let : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
  have h := sqrt_list_prod_sliceRealisation_conj_heat_sandwich hr hrq cl yJ hcl L s' hg hx
    β β' l hl t ht (t' := (1 / 4 : ℝ)) (by norm_num)
  have hhalf : (2 : ℝ) * (1 / 4) = 1 / 2 := by norm_num
  simpa only [hhalf] using h

end AbelianGauge
