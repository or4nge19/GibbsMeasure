/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracTorus
public import GibbsMeasure.Mathlib.Analysis.Distribution.VertexField

/-!
# Constant fibre maps and the torus vertex

A continuous linear map `K : F →L[ℂ] G` of the fibres acts on `L²(ℝ^ι; F)` pointwise
(`ContinuousLinearMap.compLpL`) and on `ℓ²(ℤ^ι; F)` on each momentum (`lp.diagonal`), and the
box Fourier transform `ι` (`EuclideanSpace.boxFourier`) intertwines the two actions:

* `EuclideanSpace.boxCoeff_comp`: `c_n(K ∘ f) = K c_n(f)`;
* `EuclideanSpace.boxFourier_comp_compLpL`: `ι_G ∘ K = diag K ∘ ι_F`;
* `ContinuousLinearMap.adjoint_compLpL`: the adjoint of `K` acting pointwise on `L²` is `K†`
  acting pointwise;
* `EuclideanSpace.adjoint_boxFourier_comp_diagonal`: `ι_F† ∘ diag K† = K† ∘ ι_G†`;
* `MeasureTheory.Lp.compLpL_comp_mulL_comp_compLpL`: `L† ∘ A ∘ L` acting pointwise is the
  multiplication by the field `x ↦ L† A(x) L`;
* `MeasureTheory.Lp.diagonal_comp_diracTorusVertex_comp_diagonal`: for `L : F' →L[ℂ] F` and a
  bounded continuous operator field `A`, `diag L† ∘ V^R[A] ∘ diag L = V^R[L† A L]` for the torus
  vertex `V^R = ι A ι†` (`MeasureTheory.Lp.diracTorusVertex`);
* `SchwartzMap.vertexField_conj`: `L† (iγ·a) L = i(L† γ L)·a` for the vertex field `iγ·a`
  (`SchwartzMap.vertexField`).

In [QED3], proof of `prop:response-fourth`, `L` is the isometric constant-label injection
`J : ℂ⁴ → V` of the light sector, and these identities put `J* V_0 J = iγ·a^R` on the common
Fourier space `ℋ_R = ℓ²(𝒫_R; V)`.

## References

* [QED3] `QED3/QED3.tex` (upstream 31a47c5), proof of `prop:response-fourth`, L16030–16033.
-/

@[expose] public section

open MeasureTheory Real Module Filter Set
open scoped RealInnerProductSpace ComplexInnerProductSpace SchwartzMap ENNReal
  BoundedContinuousFunction

noncomputable section

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- **The pointwise action of a fibre map on `L²` has the pointwise adjoint**:
`(K ∘ ·)† = K† ∘ ·`. -/
theorem ContinuousLinearMap.adjoint_compLpL [CompleteSpace F] [CompleteSpace G] {α : Type*}
    [MeasurableSpace α] {μ : Measure α} (K : F →L[ℂ] G) :
    ContinuousLinearMap.adjoint (K.compLpL 2 μ) =
      (ContinuousLinearMap.adjoint K).compLpL 2 μ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff ((ContinuousLinearMap.adjoint K).compLpL 2 μ)
    (K.compLpL 2 μ)).2 fun f g ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.adjoint K).coeFn_compLpL (p := 2) (μ := μ) f,
    K.coeFn_compLpL (p := 2) (μ := μ) g] with x hf hg
  rw [hf, hg, ContinuousLinearMap.adjoint_inner_left]

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]

/-- **A fibre map commutes with the box Fourier coefficients**: `c_n(K ∘ f) = K c_n(f)`. -/
theorem boxCoeff_comp [CompleteSpace F] [CompleteSpace G] (R : ℝ) (θ c : ι → ℝ) (K : F →L[ℂ] G)
    {f : EuclideanSpace ℝ ι → F} (hf : MemLp f 2) (n : ι → ℤ) :
    boxCoeff R θ c (fun x ↦ K (f x)) n = K (boxCoeff R θ c f n) := by
  rw [boxCoeff, boxCoeff, map_smul,
    ← K.integral_comp_comm (integrableOn_boxIco_fourierChar_smul hf c R _)]
  simp only [map_smul]

/-- **The box Fourier transform intertwines a fibre map**: `ι_G ∘ K = diag K ∘ ι_F`. -/
theorem boxFourier_comp_compLpL [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] {R : ℝ}
    (hR : 0 < R) (θ c : ι → ℝ) (K : F →L[ℂ] G) :
    boxFourier (F := G) hR θ c ∘L K.compLpL 2 volume =
      lp.diagonal (fun _ ↦ K) (fun _ : ι → ℤ ↦ le_rfl) ∘L boxFourier hR θ c := by
  refine ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun n ↦ ?_)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, lp.diagonal_apply,
    boxFourier_apply, boxFourier_apply, ← boxCoeff_comp R θ c K (Lp.memLp f) n, boxCoeff,
    boxCoeff]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (K.coeFn_compLpL (p := 2) (μ := volume) f)] with x hx
  rw [hx]

/-- **The adjoint box Fourier transform intertwines a fibre map**: `ι_F† ∘ diag K† = K† ∘ ι_G†`. -/
theorem adjoint_boxFourier_comp_diagonal [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] {R : ℝ}
    (hR : 0 < R) (θ c : ι → ℝ) (K : F →L[ℂ] G) {C : ℝ}
    (hC : ∀ _ : ι → ℤ, ‖ContinuousLinearMap.adjoint K‖ ≤ C) :
    ContinuousLinearMap.adjoint (boxFourier (F := F) hR θ c) ∘L
        lp.diagonal (fun _ ↦ ContinuousLinearMap.adjoint K) hC =
      (ContinuousLinearMap.adjoint K).compLpL 2 volume ∘L
        ContinuousLinearMap.adjoint (boxFourier (F := G) hR θ c) := by
  have h := congrArg ContinuousLinearMap.adjoint (boxFourier_comp_compLpL hR θ c K)
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_compLpL, lp.adjoint_diagonal] at h
  rw [h]
  exact congrArg (ContinuousLinearMap.adjoint (boxFourier (F := F) hR θ c) ∘L ·)
    (lp.diagonal_congr hC _ fun _ ↦ rfl)

end EuclideanSpace

namespace MeasureTheory.Lp

open ContinuousLinearMap EuclideanSpace

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α]
  [SecondCountableTopology α] {μ : Measure α}
  {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℂ F']

/-- **A conjugated multiplication operator**: `L† ∘ A ∘ L` acting pointwise on `L²` is the
multiplication by the field `B = L† A L`. -/
theorem compLpL_comp_mulL_comp_compLpL [CompleteSpace F] [CompleteSpace F'] (L : F' →L[ℂ] F)
    (A : α →ᵇ (F →L[ℂ] F)) (B : α →ᵇ (F' →L[ℂ] F'))
    (hB : ∀ x, B x = adjoint L ∘L A x ∘L L) :
    (adjoint L).compLpL 2 μ ∘L mulL 2 μ A ∘L L.compLpL 2 μ = mulL 2 μ B := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  filter_upwards [(adjoint L).coeFn_compLpL (p := 2) (μ := μ) (mulL 2 μ A (L.compLpL 2 μ f)),
    coeFn_mulL A (L.compLpL 2 μ f), L.coeFn_compLpL (p := 2) (μ := μ) f, coeFn_mulL B f]
    with x h₁ h₂ h₃ h₄
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h₁, h₂, h₃, h₄, hB]
  rfl

/-- **A constant fibre map conjugates the torus vertex** ([QED3], proof of `prop:response-fourth`,
`J* V_0 J` on `ℋ_R`): for `L : F' →L[ℂ] F` and bounded continuous operator fields `A`, `B` with
`B x = L† A(x) L`, `diag L† ∘ V^R[A] ∘ diag L = V^R[B]`. -/
theorem diagonal_comp_diracTorusVertex_comp_diagonal [FiniteDimensional ℂ F]
    [FiniteDimensional ℂ F'] {R : ℝ} (hR : 0 < R) (c : Fin 3 → ℝ) (L : F' →L[ℂ] F)
    (A : EuclideanSpace ℝ (Fin 3) →ᵇ (F →L[ℂ] F)) (B : EuclideanSpace ℝ (Fin 3) →ᵇ (F' →L[ℂ] F'))
    (hB : ∀ x, B x = adjoint L ∘L A x ∘L L) {C C' : ℝ}
    (hC : ∀ _ : Fin 3 → ℤ, ‖adjoint L‖ ≤ C) (hC' : ∀ _ : Fin 3 → ℤ, ‖L‖ ≤ C') :
    lp.diagonal (fun _ ↦ adjoint L) hC ∘L diracTorusVertex hR c A ∘L
        lp.diagonal (fun _ ↦ L) hC' =
      diracTorusVertex hR c B := by
  have h₁ : lp.diagonal (fun _ ↦ adjoint L) hC ∘L boxFourier (F := F) hR halfShift c =
      boxFourier (F := F') hR halfShift c ∘L (adjoint L).compLpL 2 volume := by
    rw [boxFourier_comp_compLpL]
    exact congrArg (· ∘L boxFourier (F := F) hR halfShift c) (lp.diagonal_congr hC _ fun _ ↦ rfl)
  have h₂ : adjoint (boxFourier (F := F) hR halfShift c) ∘L lp.diagonal (fun _ ↦ L) hC' =
      L.compLpL 2 volume ∘L adjoint (boxFourier (F := F') hR halfShift c) := by
    have hL : ∀ _ : Fin 3 → ℤ, ‖adjoint (adjoint L)‖ ≤ C' := fun i ↦ by
      rw [adjoint_adjoint]; exact hC' i
    calc adjoint (boxFourier (F := F) hR halfShift c) ∘L lp.diagonal (fun _ ↦ L) hC'
        = adjoint (boxFourier (F := F) hR halfShift c) ∘L
            lp.diagonal (fun _ ↦ adjoint (adjoint L)) hL :=
          congrArg (adjoint (boxFourier (F := F) hR halfShift c) ∘L ·)
            (lp.diagonal_congr hC' hL fun _ ↦ (adjoint_adjoint L).symm)
      _ = (adjoint (adjoint L)).compLpL 2 volume ∘L
            adjoint (boxFourier (F := F') hR halfShift c) :=
          adjoint_boxFourier_comp_diagonal hR halfShift c (adjoint L) hL
      _ = L.compLpL 2 volume ∘L adjoint (boxFourier (F := F') hR halfShift c) := by
          rw [adjoint_adjoint]
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have e₂ : adjoint (boxFourier (F := F) hR halfShift c) (lp.diagonal (fun _ ↦ L) hC' f) =
      L.compLpL 2 volume (adjoint (boxFourier (F := F') hR halfShift c) f) :=
    congrArg (fun T ↦ T f) h₂
  have e₁ : ∀ g, lp.diagonal (fun _ ↦ adjoint L) hC (boxFourier (F := F) hR halfShift c g) =
      boxFourier (F := F') hR halfShift c ((adjoint L).compLpL 2 volume g) :=
    fun g ↦ congrArg (fun T ↦ T g) h₁
  have e₃ : ∀ g, (adjoint L).compLpL 2 volume (mulL 2 volume A (L.compLpL 2 volume g)) =
      mulL 2 volume B g :=
    fun g ↦ congrArg (fun T ↦ T g) (compLpL_comp_mulL_comp_compLpL L A B hB)
  simp only [diracTorusVertex, ContinuousLinearMap.comp_apply]
  rw [e₂, e₁, e₃]

end MeasureTheory.Lp

namespace SchwartzMap

/-- **A fibre map conjugates the vertex field**: `L† (iγ·a) L = i(L† γ L)·a`. -/
theorem vertexField_conj {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F]
    [CompleteSpace F'] (L : F' →L[ℂ] F) (γ : ι → F →L[ℂ] F) (a : ι → 𝓢(V, ℝ)) (x : V) :
    vertexField (fun μ ↦ ContinuousLinearMap.adjoint L ∘L γ μ ∘L L) a x =
      ContinuousLinearMap.adjoint L ∘L vertexField γ a x ∘L L := by
  ext v
  simp [vertexField_apply, map_sum]

end SchwartzMap
