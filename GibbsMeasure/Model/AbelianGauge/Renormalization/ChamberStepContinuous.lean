/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepIntegrableBox
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffContinuous

/-!
# The input density of the step is continuous in the connection data

The print's integrability argument for the photon box (QED3.tex 31a47c5 l.10703–10705: "The stated
operator and activity domains make all coefficients in eq:rg-step-input-density, including those
of its even Grassmann exponentials, continuous in `ζ ∈ Box_k` and hence integrable"; l.12845–12847)
is a CONTINUITY argument: the activities of `K_k^{x,ℂ}` are holomorphic only on the interior of the
connection domain and continuous on the domain itself (`holomorphicActivitySpace`), while the
operator data are holomorphic wherever `F_∞` is invertible. This file proves the continuity of
the input density in that form, on an arbitrary topological parameter space.

* `continuousOn_evalMatrix_apply`, `continuousOn_repr_stepInteraction`: the coefficients of the
  evaluated interaction `I_k^x[m, 𝓔]` are continuous where the field maps, the Hölder matrices and
  the activity coefficients are.
* `continuousOn_inputDensityAt`: the input density is continuous where the entries of `D_k` and the
  interaction are.
* `continuousOn_fieldMaps_apply`: the entries of `H_k`, `H̄_k` and `D_k` are continuous wherever
  `F_∞` is invertible, for analytic phases (`analyticOnNhd_meanFieldC_apply`,
  `analyticOnNhd_coarseOperatorC_apply`).
* `continuousOn_chamberPairQuotient_apply`, `continuousOn_repr_chamberStepInteraction`: the chamber
  instance, in the connection pair `(𝒜, 𝒞)`.
* `continuousOn_repr_extendFamily`: the extension by zero of a family with continuous coefficients
  on the domain is continuous on the domain.
* `continuous_chamberPhotonField`, `continuous_chamberBlockField`: the photon field and the
  photon block field `A_k(ζ)` of the step depend continuously on their data.

## References

* QED3.tex 31a47c5: eq:rg-step-input-density l.10650–10658, eq:rg-step-interaction-action
  l.10636–10646, l.10703–10705, l.12845–12847.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian EuclideanSpace ZMod

namespace AbelianGauge

open AffineSignedPerm Extraction

section GenericContinuous

variable {D : Type*} [TopologicalSpace D] {t : Set D}

/-- The entries of an evaluation matrix `evalMatrix H δ` are continuous where those of `H` and
`δ` are. -/
theorem continuousOn_evalMatrix_apply {V C Q : Type*} [Fintype C] {H : D → Matrix C V ℂ}
    {δ : D → Matrix Q C ℂ} (hH : ∀ i j, ContinuousOn (fun e ↦ H e i j) t)
    (hδ : ∀ i j, ContinuousOn (fun e ↦ δ e i j) t) (j : V) (i : C ⊕ Q) :
    ContinuousOn (fun e ↦ evalMatrix (H e) (δ e) j i) t := by
  rcases i with a | q
  · simpa only [evalMatrix_apply_inl] using hH a j
  · simp only [evalMatrix_apply_inr]
    exact continuousOn_finsetSum _ fun c _ ↦ (hδ q c).mul (hH c j)

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ) [LinearOrder (B × s)]

/-- **The input density is continuous where its data are**: if the entries of the coarse operator
`D_k(z e, ψ e)` and the interaction `V e` are continuous on `t`, so is the input density
`(det D_k(z₀, ψ₀))⁻¹ e^{c} exp (-⟨Ψ̄, D_k(z e, ψ e) Ψ⟩ + V e)` as a map into the Banach algebra
`WeightedEven` (the Gaussian form is linear, the exponential continuous). -/
theorem continuousOn_inputDensityAt (εv : ℂ) (ℓ : ℕ) (ext : ℂ)
    (z₀ : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ₀ : X → ℂˣ)
    {z : D → CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ : D → X → ℂˣ}
    {V : D → WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1}
    (hD : ∀ a c, ContinuousOn (fun e ↦ coarseOperatorC p γ w ρ β η b μ (z e) (ψ e) a c) t)
    (hV : ContinuousOn V t) :
    ContinuousOn
      (fun e ↦ inputDensityAt p γ w ρ β η b μ εv ℓ ext z₀ ψ₀ (z e) (ψ e) (V e)) t := by
  let G : ((B × s) → (B × s) → ℂ) →ₗ[ℂ] WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1 :=
    { toFun := fun f ↦ WeightedEven.gaussianFormEven 1 (Matrix.of f)
      map_add' := fun f g ↦ WeightedEven.val_injective _ _ (by
        simp only [_root_.map_add (WeightedEven.val (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1),
          WeightedEven.val_gaussianFormEven]
        exact gaussianForm_add (Matrix.of f) (Matrix.of g))
      map_smul' := fun c f ↦ WeightedEven.val_injective _ _ (by
        simp only [_root_.map_smul (WeightedEven.val (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1),
          WeightedEven.val_gaussianFormEven, RingHom.id_apply]
        exact gaussianForm_smul c (Matrix.of f)) }
  have hG : ContinuousOn
      (fun e ↦ G fun a c ↦ coarseOperatorC p γ w ρ β η b μ (z e) (ψ e) a c) t :=
    G.toContinuousLinearMap.continuous.comp_continuousOn
      (continuousOn_pi.2 fun a ↦ continuousOn_pi.2 fun c ↦ hD a c)
  have hE : ContinuousOn (fun e ↦ NormedSpace.exp
      ((G fun a c ↦ coarseOperatorC p γ w ρ β η b μ (z e) (ψ e) a c) + V e)) t :=
    fun e he ↦ (NormedSpace.exp_analytic (𝕂 := ℂ) _).continuousAt.comp_continuousWithinAt
      ((hG.add hV) e he)
  exact hE.const_smul (((coarseOperatorC p γ w ρ β η b μ z₀ ψ₀).det)⁻¹ *
    Complex.exp (-(εv * (ℓ : ℂ) ^ 3) + ext))

omit [LinearOrder (B × s)] in
/-- **The field maps and the coarse operator are continuous wherever `F_∞` is invertible**, for
analytic link and block phases (`analyticOnNhd_meanFieldC_apply`; `H̄_k(γ) = H_k(-γᵀ)` at the
reversed connection, `barMeanFieldC_eq_meanFieldC`; `analyticOnNhd_coarseOperatorC_apply`). -/
theorem continuousOn_fieldMaps_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    {z : E → CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ : E → X → ℂˣ}
    (hz : ∀ l, AnalyticOnNhd ℂ (fun e ↦ z e l) U) (hz0 : ∀ e ∈ U, ∀ l, z e l ≠ 0)
    (hψ : ∀ v, AnalyticOnNhd ℂ (fun e ↦ (ψ e v : ℂ)) U)
    (hF : ∀ e ∈ U, (blockedOperatorC p γ w ρ β η b μ (z e) (ψ e)).det ≠ 0) :
    (∀ a c, ContinuousOn (fun e ↦ meanFieldC p γ w ρ β η b μ (z e) (ψ e) a c) U) ∧
    (∀ a c, ContinuousOn (fun e ↦ barMeanFieldC p γ w ρ β η b μ (z e) (ψ e) a c) U) ∧
    ∀ a c, ContinuousOn (fun e ↦ coarseOperatorC p γ w ρ β η b μ (z e) (ψ e) a c) U := by
  refine ⟨fun a c ↦ (analyticOnNhd_meanFieldC_apply p γ w ρ β η b μ hz hz0 hψ hF a c).continuousOn,
    fun a c ↦ ?_,
    fun a c ↦ (analyticOnNhd_coarseOperatorC_apply p γ w ρ β η b μ hz hz0 hψ hF a c).continuousOn⟩
  simp only [barMeanFieldC_eq_meanFieldC p γ w ρ β η b μ _ _ hw]
  refine (analyticOnNhd_meanFieldC_apply p _ w ρ β η b μ (fun l e he ↦ ?_)
    (fun e he l ↦ ?_) (fun v e he ↦ ?_) (fun e he ↦ ?_) a c).continuousOn
  · exact (hz l e he).inv (hz0 e he l)
  · exact inv_ne_zero (hz0 e he l)
  · simp only [Pi.inv_apply, Units.val_inv_eq_inv_val]
    exact (hψ v e he).inv (Units.ne_zero _)
  · rw [← transpose_blockedOperatorC p γ w ρ β η b μ _ _ hw, det_transpose]
    exact hF e he

variable {Q Cb : Type*} [Fintype Q] [Fintype Cb] [DecidableEq Cb]
  [LinearOrder (((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s))]

/-- **The coefficients of the evaluated interaction are continuous where its data are**
(QED3.tex 31a47c5 eq:rg-step-interaction-action l.10636–10646): if the entries of the field maps
`H_k`, `H̄_k`, of the Hölder matrices `δ`, `δ̄` and the coefficients of the activities are
continuous on `t`, so are the coefficients of `I_k^x[m, 𝓔]` (`continuousOn_repr_map_pairMap`). -/
theorem continuousOn_repr_stepInteraction (cube : X × SignedPerm (Fin (n + 1)) → Cb) (ν : ℝ)
    {δ δb : D → Matrix (Q × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    {z : D → CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ : D → X → ℂˣ} (m : ℂ)
    (Pol : Finset (Finset Cb))
    {𝓔 : D → Finset Cb →
      ExteriorAlgebra ℂ ((((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ)}
    (hH : ∀ a c, ContinuousOn (fun e ↦ meanFieldC p γ w ρ β η b μ (z e) (ψ e) a c) t)
    (hHb : ∀ a c, ContinuousOn (fun e ↦ barMeanFieldC p γ w ρ β η b μ (z e) (ψ e) a c) t)
    (hδ : ∀ i j, ContinuousOn (fun e ↦ δ e i j) t)
    (hδb : ∀ i j, ContinuousOn (fun e ↦ δb e i j) t)
    (h𝓔 : ∀ Y S, ContinuousOn (fun e ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (𝓔 e Y) S) t)
    (S : Finset ((B × s) ×ₗ Fin 2)) :
    ContinuousOn (fun e ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (stepInteraction p γ w ρ β η b μ cube ν (δ e) (δb e) (z e) (ψ e) m Pol (𝓔 e)) S) t := by
  unfold stepInteraction
  refine continuousOn_repr_map_pairMap (fun i j ↦ continuousOn_evalMatrix_apply hH hδ i j)
    (fun i j ↦ continuousOn_evalMatrix_apply hHb hδb i j) (fun T ↦ ?_) S
  simp only [map_add, map_sum, Finsupp.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply]
  exact continuousOn_const.add (continuousOn_finsetSum _ fun Y _ ↦ h𝓔 Y T)

end GenericContinuous

/-- **The extension by zero is continuous on the domain**: if the coefficients of a family on
`dom` are continuous (the continuity clause of `holomorphicActivitySpace`), those of its extension
by zero are continuous on `dom`. -/
theorem continuousOn_repr_extendFamily {C T G : Type*} [TopologicalSpace T] [Finite G]
    [LinearOrder G] {dom : Set T} {E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : ∀ X S, Continuous fun ζ : dom ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X ζ) S)
    (X : Finset C) (S : Finset G) :
    ContinuousOn (fun ζ ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr (extendFamily dom E X ζ) S)
      dom := by
  refine continuousOn_iff_continuous_domRestrict.2 ((hE X S).congr fun ζ ↦ ?_)
  rw [Set.domRestrict_apply, extendFamily_apply_of_mem E ζ.2]

section Chamber

variable (ρ μk : ℝ) (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {T : ℕ} [NeZero T] (sc : ℕ)
  [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]

omit [NeZero L] [NeZero N] [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] in
/-- **The entries of the chamber Hölder quotients are continuous in the connection pair**, at the
total connection `𝒜 + 𝒞 + c` and at its negative (`Matrix.holderQuotient_apply_of_scalar`; the
transports are entire, `differentiableOn_pairTransport_holderPair`). -/
theorem continuousOn_chamberPairQuotient_apply (q α : ℝ)
    (c : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (U : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)))
    (i : HolderPair T sc × (Fin 2 ⊕ Fin 2)) (j : ChamberSite T × (Fin 2 ⊕ Fin 2)) :
    ContinuousOn (fun y ↦ chamberPairQuotient L k sc q α (y.1 + y.2 + c) i j) U ∧
      ContinuousOn (fun y ↦ chamberPairQuotient L k sc q α (-(y.1 + y.2 + c)) i j) U := by
  have hU := differentiableOn_pairTransport_holderPair sc q c U
  simp only [chamberPairQuotient, Matrix.holderQuotient_apply_of_scalar]
  constructor
  · refine (ContinuousOn.sub ?_ continuousOn_const).div_const _
    split_ifs
    · exact (hU.1 i.1).continuousOn
    · exact continuousOn_const
  · refine (ContinuousOn.sub ?_ continuousOn_const).div_const _
    split_ifs
    · exact (hU.2 i.1).continuousOn
    · exact continuousOn_const

/-- **The coefficients of the evaluated interaction of the step are continuous in the connection
pair** (QED3.tex 31a47c5 eq:rg-step-interaction-action l.10636–10646): on every set `U` of pairs
`(𝒜, 𝒞)` where `F_∞(𝒜 + 𝒞 + A_χ)` is invertible and the activities have continuous coefficients,
the coefficients of `I_k^x[m, 𝓔](𝒜, 𝒞)` (`chamberStepInteraction`) are continuous. -/
theorem continuousOn_repr_chamberStepInteraction (hT : T = L ^ k * N)
    (cube : ChamberSite T → Cb) (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ)
    (Pol : Finset (Finset Cb))
    {𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    {U : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))}
    (h𝓔 : ∀ X S, ContinuousOn
      (fun y ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (𝓔 X (y.1, y.2)) S) U)
    (hF : ∀ y ∈ U, (blockedOperatorC (n := 2) (torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (y.1 + y.2 + chamberSeamField T αχ))
      (chamberSitePhase L k q (y.1 + y.2 + chamberSeamField T αχ))).det ≠ 0)
    (S : Finset (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) :
    ContinuousOn (fun y ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔 y.1 y.2) S) U := by
  obtain ⟨hH, hHb, -⟩ := continuousOn_fieldMaps_apply (torusCast T) chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk sum_smul_bondDirection_standard
    (analyticOnNhd_linkPhaseC_pair q (chamberSeamField T αχ) U)
    (fun _ _ _ ↦ Complex.exp_ne_zero _)
    (analyticOnNhd_chamberSitePhase_pair L k q (chamberSeamField T αχ) U) hF
  have hδ := fun i j ↦
    (continuousOn_chamberPairQuotient_apply L k sc q α (chamberSeamField T αχ) U i j).1
  have hδb := fun i j ↦
    (continuousOn_chamberPairQuotient_apply L k sc q α (chamberSeamField T αχ) U i j).2
  unfold chamberStepInteraction
  exact continuousOn_repr_stepInteraction (torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff L k) μk cube (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) m Pol
    (𝓔 := fun (y : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)) X ↦ 𝓔 X (y.1, y.2)) hH hHb hδ hδb h𝓔 S

omit [NeZero T] [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] in
/-- **The photon field depends continuously on the block field**: `A ↦ H_k^ph A` is a linear map
of finite-dimensional real spaces, followed by the complexification. -/
theorem continuous_chamberPhotonField (hT : T = L ^ k * N) :
    Continuous (chamberPhotonField L k N hT) := by
  have h := ((linkTransport (ι := Fin 3) ((towerSize_eq k).trans hT.symm)).toLinearMap ∘ₗ
    lineLandauMinimizer L N k).continuous_of_finiteDimensional
  exact continuous_pi fun l ↦ Complex.continuous_ofReal.comp ((continuous_apply l).comp h)

omit [NeZero T] [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] in
/-- **The photon block field of the step depends continuously on the photon coordinates**:
`ζ ↦ A_k(ζ) = A_k^min(A') + Sq_k ζ` is affine (QED3.tex 31a47c5 eq:rg-step-photon-fields
l.10574–10576). -/
theorem continuous_chamberBlockField {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    Continuous (chamberBlockField L N k bE A') := by
  have h : Continuous (chamberBlockFluctuation L N k bE) :=
    (continuous_const.matrix_mulVec (continuous_const.matrix_mulVec
      continuous_id')).fun_const_smul _
  exact continuous_const.add h

end Chamber

end AbelianGauge
