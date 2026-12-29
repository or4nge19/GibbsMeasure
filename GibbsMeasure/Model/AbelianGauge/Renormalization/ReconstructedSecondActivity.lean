/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructedFirstActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedSecondActivity

/-!
# The fluctuation activity at the reconstruction substitution

NLM1 Proposition 5.4, eq:rgnl-F-bound at level `k` with every input concrete: the second
localization of `G_{≤3}^W + G₄ + G₅` (`weightedCoeffNorm_weakenedSecondActivity_le`) whose first
activity `E_{≤3}` is the first localization of the weakened first families followed by the
reconstruction substitution `sub_{Y,B}` (`weightedCoeffNorm_reconstructedFirstActivity_le`), and
whose local terms are `I(X) = 𝓔(X; 𝒜, 𝒞) - [X = □] m' ⟨ψ̄, ψ⟩_□`.

* `firstActivity_reconstruction_mem_even`: `E_{≤3}(Y)` is even.
* `chamberFiniteActivity`: `F(Y; 𝒜, 𝒞) = Loc (G_{≤3}^W + G₄ + G₅) (Y)` at the chamber objects, for a
  photon field `Z(s')` of the photon parameters; `chamberFiniteActivity_mem_even`.
* `chamberFiniteActivity_add`, `chamberFiniteActivity_smul`,
  `exists_linearMap_chamberFiniteActivity_eq_add`: the last sentence of Proposition 5.4,
  `F(Y) = F[0, 0, 0](Y) + Λ (m', 𝓔, y)` with `Λ` complex linear (from `Localization.localize_add`,
  `Localization.localize_smul`, `finiteActivity_add`, `finiteActivity_smul`).
* `weightedCoeffNorm_reconstructedSecondActivity_le`: for `F = finiteActivity` at the weakened first
  families carried to the old generators (`map inr`), the substitutions `map (id × sub_{Y,B})` and
  the fluctuation shift (`localize_secondFamily_map_inr_firstActivity`),
  `‖F(Y)‖_{(C_T h_{k,1}/4; h/4; w_W)} ≤ 36 c_X² K₀² e^{1/4-5ε} e^{-(κ - 2κ₀ - 2) d_M(Y)}`, the
  hypotheses being those of the two reductions; `(𝒜, 𝒞) ∈ R̃_k × 𝔛_k` (`contourDomain_mem` at
  `t = 0`) gives `I` from the activity norm of `𝓔`, and the contour bound at `t = 0` gives
  `|𝒜 + 𝒞 - A₀| ≤ θ₁`.
* `exists_weightedCoeffNorm_reconstructedActivities_le`: NLM1 Proposition 5.4, both bounds
  (eq:rgnl-E3-bound, eq:rgnl-F-bound) at one constant set `∃ ϑ C C_V C_C` depending only on
  `γ, w, ρ, L, b, κ, α` (FBM1 Propositions 4.1–4.3,
  `exists_weakenedFamiliesC_covariance_spec_of_gauge`).

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex`), §5.2–5.3 (Proposition 5.4,
  eq:rgnl-E3-bound, eq:rgnl-F-bound).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix Metric ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix ChamberDirac AffineSignedPerm Localization

namespace AbelianGauge

section Affine

variable {B ι ι₂ T E : Type*} [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype ι₂]
  [DecidableEq ι₂] [Fintype T] [AddCommGroup E] [Module ℂ E]

omit [Fintype ι₂] [DecidableEq ι₂] [Fintype T] [Module ℂ E] in
/-- **The localization is additive in the family** (home: `Localize`). -/
theorem _root_.Localization.localize_add (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) (G G' : Finset B → (ι → ℂ) → E) (Y : Finset B) :
    localize 𝒳 P₀ Y' (G + G') Y = localize 𝒳 P₀ Y' G Y + localize 𝒳 P₀ Y' G' Y := by
  simp only [localize, interpolate, mixedFwdDiff, Pi.add_apply, smul_add, sum_add_distrib]

omit [Fintype ι₂] [DecidableEq ι₂] [Fintype T] in
/-- **The localization is homogeneous in the family** (home: `Localize`). -/
theorem _root_.Localization.localize_smul (c : ℂ) (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) (G : Finset B → (ι → ℂ) → E) (Y : Finset B) :
    localize 𝒳 P₀ Y' (c • G) Y = c • localize 𝒳 P₀ Y' G Y :=
  (map_localize (DistribSMul.toAddMonoidHom E c) 𝒳 P₀ Y' G Y).symm

/-- **The localized fluctuation activity is additive in the first families and the local
terms** (home: `FiniteActivity`). -/
theorem finiteActivity_add (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) (sub : Finset B → E →ₗ[ℂ] E)
    (G G' : T → Finset B → (ι → ℂ) → E) (𝒴 : Finset (Finset B)) (P₀₂ : Finset B → Finset ι₂)
    (Y'₂ : Finset B → Finset ι₂ → Finset B) (shift : (ι₂ → ℂ) → E →ₗ[ℂ] E)
    (I I' : Finset B → E) (Y : Finset B) :
    finiteActivity 𝒳 P₀ Y' sub (G + G') 𝒴 P₀₂ Y'₂ shift (I + I') Y =
      finiteActivity 𝒳 P₀ Y' sub G 𝒴 P₀₂ Y'₂ shift I Y +
        finiteActivity 𝒳 P₀ Y' sub G' 𝒴 P₀₂ Y'₂ shift I' Y := by
  unfold finiteActivity
  rw [← localize_add]
  congr 1
  funext X t
  simp only [secondFamily, firstActivity, Pi.add_apply, localize_add, map_add, sum_add_distrib]
  abel

/-- **The localized fluctuation activity is homogeneous in the first families and the local
terms** (home: `FiniteActivity`). -/
theorem finiteActivity_smul (c : ℂ) (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) (sub : Finset B → E →ₗ[ℂ] E)
    (G : T → Finset B → (ι → ℂ) → E) (𝒴 : Finset (Finset B)) (P₀₂ : Finset B → Finset ι₂)
    (Y'₂ : Finset B → Finset ι₂ → Finset B) (shift : (ι₂ → ℂ) → E →ₗ[ℂ] E)
    (I : Finset B → E) (Y : Finset B) :
    finiteActivity 𝒳 P₀ Y' sub (c • G) 𝒴 P₀₂ Y'₂ shift (c • I) Y =
      c • finiteActivity 𝒳 P₀ Y' sub G 𝒴 P₀₂ Y'₂ shift I Y := by
  unfold finiteActivity
  rw [← localize_smul]
  congr 1
  funext X t
  simp only [secondFamily, firstActivity, Pi.smul_apply, localize_smul, map_smul, ← smul_sum,
    smul_add, smul_sub]

end Affine

variable {M : ℕ}

open Extraction

variable {L k N' K K' sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {B Bc : Type*}
  [DecidableEq B] [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N'))) (β : (Fin 3 → ZMod (L ^ k * N')) → B)
  (β₁ : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod N') (m : ℝ)
  (A₀ : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℝ)
  (ν : (Fin 3 → ZMod K) → (Fin 3 → ZMod (L ^ k * N')) → ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod N') → Bc)
  (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N') → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The first activity at the reconstruction substitution is even** ([NL1, §5.2]): the
families are even when `𝓔` and `y` are, the localization is a signed sum of their values, and
`sub_{Y,B}` is the exterior map of a linear map. -/
theorem firstActivity_reconstruction_mem_even
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] [NeZero K']
    {𝒳 : Finset (Finset (Fin 3 → ZMod K))} {V V' : Matrix s s ℂ}
    {Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ}
    {A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ}
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    {y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    (hEe : ∀ X ζ, E X ζ ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)))
    (hye : ∀ X, y X ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)))
    (bT μT hT : ℝ) (Y : Finset (Fin 3 → ZMod K)) :
    firstActivity 𝒳 (fun X ↦ ({q | Polymer.weakeningCells L q ⊆ X} : Finset _))
        (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L))
        (fun Y ↦ (reconstructionSubstitution p γ w ρ V V' {x | cubeIndex sc K x ∈ Y} bT μT hT q
          (fun c ↦ (A + Cc) (LatticeLink.equivCubicalCell.symm c))).toLinearMap)
        (weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf A Cc E y) Y ∈
      CliffordAlgebra.even
        (0 : QuadraticForm ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)) := by
  have hfam : ∀ i X σ, weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf A Cc
    E y i X σ ∈ CliffordAlgebra.even
        (0 : QuadraticForm ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)) := by
    intro i X σ
    fin_cases i
    · exact Subalgebra.sub_mem _ (gaussianForm_mem_even _) (gaussianForm_mem_even _)
    · exact Subalgebra.sub_mem _ (map_mem_even _ (hEe _ _)) (hEe _ _)
    · exact Subalgebra.sub_mem _ (map_mem_even _ (hye _)) (hye _)
  unfold firstActivity localize interpolate mixedFwdDiff
  refine Subalgebra.sum_mem _ fun i _ ↦ ?_
  simp only [reconstructionSubstitution, AlgHom.toLinearMap_apply]
  exact map_mem_even _ (Subalgebra.sum_mem _ fun X' _ ↦ Subalgebra.sum_mem _ fun P _ ↦
    Subalgebra.sum_mem _ fun t _ ↦ zsmul_mem (hfam _ _ _) _)

/-- **The localized fluctuation activity at the chamber objects** `F(Y; 𝒜, 𝒞)` ([NL1,
eq:rgnl-finite-activity], `F = Loc (G_{≤3}^W + G₄ + G₅)`) at a photon field `Z(s')` of the
photon parameters: the second localization of `G_{≤3}^W + G₄ + G₅` whose first activity
`E_{≤3}` is the first localization of the weakened first families (`weakenedFirstFamily`) followed
by the reconstruction substitution `sub_{Y,B}`, carried to the old and fluctuation generators by
`map inr`; the shift is `ψ^# ↦ ψ^# + W_k^#(s'', B)`, `B = 𝒜 + 𝒞`, and the local terms are
`I(X) = 𝓔(X; 𝒜, 𝒞) - [X = □] m' ⟨ψ̄, ψ⟩_□`. NLM1's `F` is the value at the weakened photon field
of the box coordinates (`chamberFluctuationLogarithm`); its norm bound eq:rgnl-F-bound is
`weightedCoeffNorm_reconstructedSecondActivity_le`. -/
def chamberFiniteActivity [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] [NeZero K']
    (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    (E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) :
    ExteriorAlgebra ℂ ((((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)) :=
  finiteActivity 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
    (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L))
    (fun Y ↦ (ExteriorAlgebra.map (LinearMap.prodMap
      (LinearMap.id : ((((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _))
      (reconstructionSubstitutionMap p γ w ρ V V' {x | cubeIndex sc K x ∈ Y} bT μT hT q
        (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))))).toLinearMap)
    (fun i X t ↦ map (LinearMap.inr ℂ (((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) _)
      (weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf ζ.1 ζ.2 E y i X t))
    𝒳 (fun X ↦ X) (fun X P ↦ X ∪ P)
    (fun s'' ↦ (fluctuationShift (pairMap
      (weakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ c' (ζ.1 + ζ.2)
        s'')
      (barWeakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V'
        (ζ.1 + ζ.2) s''))).toLinearMap)
    (fun X ↦ map (LinearMap.inr ℂ (((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) _)
      (localInteraction (fun x : ChamberSite (L ^ k * N') ↦ cubeIndex sc K x.1)
        (ordinaryGen (L ^ k * N') sc s (Fin 3 → ZMod N') 0)
        (ordinaryGen (L ^ k * N') sc s (Fin 3 → ZMod N') 1) ν' m'
        (fun X ↦ E X ζ) X)) Y

/-- **The localized fluctuation activity is even** when the activities `𝓔` and `y` are, at any
coarse phases `ψc`: the families are even, the localizations are signed sums of their values, and
the substitution and the shift are exterior maps of linear maps. -/
theorem chamberFiniteActivity_mem_even
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] [NeZero K']
    (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    {y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    (hEe : ∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
      (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)))
    (hye : ∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
      (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) :
    chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳 Zf
      ζ Y ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ ((((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) ×
          (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))) := by
  have hfam : ∀ i X σ, weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf ζ.1 ζ.2
      E y i X σ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
        (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)) := by
    intro i X σ
    fin_cases i
    · exact Subalgebra.sub_mem _ (gaussianForm_mem_even _) (gaussianForm_mem_even _)
    · exact Subalgebra.sub_mem _ (map_mem_even _ (hEe _ _)) (hEe _ _)
    · exact Subalgebra.sub_mem _ (map_mem_even _ (hye _)) (hye _)
  have hE₃ : ∀ X, firstActivity 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
      (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L))
      (fun Y ↦ (ExteriorAlgebra.map (LinearMap.prodMap
        (LinearMap.id : ((((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _))
        (reconstructionSubstitutionMap p γ w ρ V V' {x | cubeIndex sc K x ∈ Y} bT μT hT q
          (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))))).toLinearMap)
      (fun i X t ↦ map (LinearMap.inr ℂ (((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) _)
        (weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf ζ.1 ζ.2 E y i X
          t)) X ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ ((((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) ×
        (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))) := fun X ↦ by
    unfold firstActivity localize interpolate mixedFwdDiff
    refine Subalgebra.sum_mem _ fun i _ ↦ ?_
    simp only [AlgHom.toLinearMap_apply]
    exact map_mem_even _ (Subalgebra.sum_mem _ fun X' _ ↦ Subalgebra.sum_mem _ fun P _ ↦
      Subalgebra.sum_mem _ fun t _ ↦ zsmul_mem (map_mem_even _ (hfam _ _ _)) _)
  have hI : ∀ X, map (LinearMap.inr ℂ (((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) _)
      (localInteraction (fun x : ChamberSite (L ^ k * N') ↦ cubeIndex sc K x.1)
        (ordinaryGen (L ^ k * N') sc s (Fin 3 → ZMod N') 0)
        (ordinaryGen (L ^ k * N') sc s (Fin 3 → ZMod N') 1) ν' m'
        (fun X ↦ E X ζ) X) ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ ((((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) ×
        (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))) := fun X ↦
    map_mem_even _ (localInteraction_mem_even (fun X ↦ hEe X ζ) m' X)
  unfold chamberFiniteActivity finiteActivity localize interpolate mixedFwdDiff
  refine Subalgebra.sum_mem _ fun X' _ ↦ Subalgebra.sum_mem _ fun P _ ↦
    Subalgebra.sum_mem _ fun t _ ↦ zsmul_mem ?_ _
  simp only [secondFamily, fluctuationShift, AlgHom.toLinearMap_apply]
  exact Subalgebra.add_mem _ (map_mem_even _ (hE₃ X'))
    (Subalgebra.sub_mem _ (map_mem_even _ (hI X')) (hI X'))

/-- **The localized fluctuation activity is affine in its data, additivity** ([NL1, Proposition
5.4], last sentence): `F[m₁ + m₂, 𝓔₁ + 𝓔₂, y₁ + y₂] + F[0, 0, 0] = F[m₁, 𝓔₁, y₁] + F[m₂, 𝓔₂, y₂]`
at any coarse phases `ψc`; `G₁` does not read the data, `G₂, G₃` and the local terms are additive
in them. -/
theorem chamberFiniteActivity_add
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] [NeZero K']
    (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m₁ m₂ : ℂ)
    (E₁ E₂ : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))
    (y₁ y₂ : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) :
    chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' (m₁ + m₂)
      (E₁ + E₂) (y₁ + y₂) 𝒳 Zf ζ Y +
      chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' 0 0 0 𝒳
        Zf ζ Y =
    chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m₁ E₁ y₁ 𝒳
      Zf ζ Y +
      chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m₂ E₂ y₂
        𝒳 Zf ζ Y := by
  unfold chamberFiniteActivity
  rw [← finiteActivity_add, ← finiteActivity_add]
  congr 1
  · funext i X t
    fin_cases i <;>
      simp only [Pi.add_apply, Pi.zero_apply, weakenedFirstFamily, Fin.zero_eta, Fin.isValue,
        Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, map_add, map_sub, map_zero, sub_zero, add_zero]
    all_goals abel
  · funext X
    by_cases hX : X.card = 1 <;>
      simp only [Pi.add_apply, Pi.zero_apply, localInteraction, hX, ite_true, ite_false, add_smul,
        zero_smul, map_add, map_sub, map_zero, sub_zero, add_zero]
    all_goals abel

/-- **The localized fluctuation activity is affine in its data, homogeneity** ([NL1,
Proposition 5.4], last sentence): `F[c m', c 𝓔, c y] = c F[m', 𝓔, y] + (1 - c) F[0, 0, 0]`. -/
theorem chamberFiniteActivity_smul
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] [NeZero K']
    (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (c m' : ℂ)
    (E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) :
    chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' (c • m')
      (c • E) (c • y) 𝒳 Zf ζ Y =
      c • chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E
        y 𝒳 Zf ζ Y +
        (1 - c) • chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT
          ν' 0 0 0 𝒳 Zf ζ Y := by
  unfold chamberFiniteActivity
  rw [← finiteActivity_smul, ← finiteActivity_smul, ← finiteActivity_add]
  congr 1
  · funext i X t
    fin_cases i <;>
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, weakenedFirstFamily, Fin.zero_eta,
        Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_smul, map_sub, map_zero,
        sub_zero, smul_zero, add_zero, smul_sub]
    all_goals module
  · funext X
    by_cases hX : X.card = 1 <;>
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, localInteraction, hX, ite_true,
        ite_false, smul_smul, zero_smul, map_smul, map_sub, map_zero, sub_zero, smul_zero,
        add_zero, smul_sub]
    all_goals module

/-- **[NL1, Proposition 5.4], last sentence** (`F(Y)` is the sum of a term independent of the
data and a term complex linear in them), at the inputs `(m', 𝓔, y)` of `chamberFiniteActivity`:
the term independent of the data is `F[0, 0, 0](Y)`, the linear one `Λ (m', 𝓔, y)`
(`chamberFiniteActivity_add`, `chamberFiniteActivity_smul`). NLM1 states it in `(m, 𝓔)`; its `F`
reads them through `m' = m + m(𝓔)`, `𝓔^r = R𝓔` and the mass form `y = -m' ⟨ψ̄, ψ⟩_□` of `G₃`,
which the carrier passes as the inputs `m'`, `E`, `y`. -/
theorem exists_linearMap_chamberFiniteActivity_eq_add
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] [NeZero K']
    (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) :
    ∃ Λ : (ℂ × (Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)) ×
        (Finset (Fin 3 → ZMod K) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))) →ₗ[ℂ]
        ExteriorAlgebra ℂ ((((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) ×
          (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)),
      ∀ m' E y, chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν'
        m' E y 𝒳 Zf ζ Y =
        chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' 0 0 0 𝒳
          Zf ζ Y + Λ (m', E, y) := by
  refine ⟨
    { toFun := fun d ↦
        chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' d.1
          d.2.1 d.2.2 𝒳 Zf ζ Y -
          chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' 0 0 0
            𝒳 Zf ζ Y
      map_add' := fun d₁ d₂ ↦ ?_
      map_smul' := fun c d ↦ ?_ }, fun m' E y ↦ (add_sub_cancel _ _).symm⟩
  · simp only [Prod.fst_add, Prod.snd_add]
    rw [eq_sub_of_add_eq (chamberFiniteActivity_add ..)]
    abel
  · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    rw [chamberFiniteActivity_smul, smul_sub, sub_smul, one_smul]
    abel

/-- **Reduction of NLM1 eq:rgnl-F-bound at the reconstruction substitution** (Proposition 5.4 at
level `k`) to the FBM1 bounds `hbd`, `hcov` at given constants (they hold at the constants of
`exists_weakenedFamiliesC_covariance_spec_of_gauge`; the statement with `∃ ϑ C C_V C_C` and no
`hbd`, `hcov` is `exists_weightedCoeffNorm_reconstructedActivities_le`):
`F = finiteActivity`, the second localization of `G_{≤3}^W + G₄ + G₅` at the weakened fluctuation
field of `B = 𝒜 + 𝒞`, whose first activity `E_{≤3}` is the reconstructed first activity of
`weightedCoeffNorm_reconstructedFirstActivity_le` and whose local terms are
`I(X) = 𝓔(X; 𝒜, 𝒞) - [X = □] m' ⟨ψ̄, ψ⟩_□`, has
`‖F(Y)‖_{(C_T h_{k,1}/4; h/4; w_W)} ≤ 36 c_X² K₀² e^{1/4-5ε} e^{-(κ - 2κ₀ - 2) d_M(Y)}`. The
hypotheses are those of `weightedCoeffNorm_reconstructedFirstActivity_le` (with
`κ - κ₀ - 1 ≥ κ₀` in place of `κ ≥ κ₀`) and the fluctuation inputs of
`weightedCoeffNorm_weakenedSecondActivity_le` (`WeakenedCovarianceGaugeBounds`, `w_W ≤ 7`,
`112 C_w max(C_Γ c_γ, 1) e^{2ε} ≤ 3`, the chamber measure `ν' · 48 s_c³ = M³`,
`|m'| ≤ 8 e^{3/4-8ε}`). The incoming activity `𝓔`, the mass forms and the photon field enter
through NLM1's input bounds. The first activity is built on the old generators and carried to the
old and fluctuation generators by `map inr`, its substitutions by `map (id × sub_{Y,B})`
(`localize_secondFamily_map_inr_firstActivity`). `E_k^#` at this `F` is
`chamberFluctuationLogarithm` (`Renormalization/FluctuationField`); its identification with the
step map's `E^#` is owed (AUDIT-2 M3). The families are at the fine and coarse phases
`e^{iqτ_f B}`, `e^{iqτ_c B}` (`τ = τ_f + τ_c ∘ β₁`, `τ_c` real of length `Λ_c`);
`ρ_c = e^{|q| Λ_c θ₁}` enters the constants of `G₁` (`ρ_c²`), of the substitution condition and of
`112 ρ_c C_w max(C_Γ c_γ, 1) e^{2ε} ≤ 3` only (Divergences DEF-CHAMBER-HK-PHASE). At `τ_c = 0`,
`Λ_c = 0` the families are at coarse phases `1`. -/
theorem weightedCoeffNorm_reconstructedSecondActivity_le
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))]
    [LinearOrder ((Fin 3 → ZMod N') × s)]
    [NeZero K'] {b κ ϑ C CV CC : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B (Fin 3 → ZMod N') Bc L b κ α ϑ C CV CC)
    (hcov : WeakenedCovarianceGaugeBounds γ w ρ B (Fin 3 → ZMod N') Bc L b κ ϑ C CV CC)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hβt : IsTorusBlocks (L * ℓ₁) β) (hβ₁t : IsTorusBlocks ℓ₁ β₁)
    (hL₁ : blockMean (s := s) (fun v : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦ β v.1) 1 *
      blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1)
    (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) {c' : ℝ} (hb' : 0 < b') (hc' : 0 ≤ c')
    (hdy : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
      b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re)
    (hfy : ∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re)
    (hcy : ∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re)
    (hdi : ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b')) (hfi : 0 ≤ a * b')
    (hci : κ / ℓ₁ ≤ a * b') (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / ℓ₁) (hNK : sc * K = L ^ k * N')
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN3 : 3 * sc + L * ℓ₁ ≤ L ^ k * N') (hsc : 4 * (L * ℓ₁) < sc) {κd κ₀ r : ℝ}
      (hκd : 0 ≤ κd) (hκ₀ : 0 ≤ κ₀)
    (hrκ : Real.exp (κd + κ₀ + 3) ≤ r)
    (hQPQ : ∀ ψ : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂˣ,
      blockLiftUnits (s := s)
        (fun v : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k * N')) ×
          SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    {ctr : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod (L ^ k * N')} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hctr : ∀ x x', β x = β x' → ctr x = ctr x')
    (hτd : ∀ (f : (Fin 3 → ZMod (L ^ k * N')) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
      ((f v.1 - f (ctr v.1) : ℝ) : ℂ))
    (hτr : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0)
    (hτb : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ] ((Fin 3 → ZMod N') → ℂ))
    (Λc : ℝ)
    (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    (hτcr : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℝ) j,
      (τc (fun l ↦ (A l : ℂ)) j).im = 0)
    (hτcb : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) j (ε' : ℝ),
      (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε')
    {θ₀ θ₁ : ℝ} (hθ₀ : 0 ≤ θ₀)
    (hA₀ : ∀ k x μ, (∃ x', torusDist x x' ≤ 3 * (L * ℓ₁) ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀)
    {e₀ : ℝ} (hey : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) (hei : |a * b'| ≤ e₀)
    (h1 : CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2)
    (hvG : 2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
        (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ 5 * r ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) *
        (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
        4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2)
    {dY : (Fin 3 → ZMod N') → (Fin 3 → ZMod N') → ℝ} {D : ℝ}
    (hd : ∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D)
    (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) {Rπ : ℝ} (hπ : ∀ z z', π z = π z' → dY z z' ≤ Rπ)
    {cγ : ℝ} (hcγ : ∀ y, ∑ y', Real.exp (-(ϑ * dY y y')) ≤ cγ)
    {cube : (Fin 3 → ZMod N') → Fin 3 → ZMod K}
    (hcubeβ : ∀ x, cube (β₁ x) = cubeIndex sc K x) {e ε CT R θ : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200) (hM : (1 : ℝ) ≤ M)
    (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1)
    (hq : |q| = e) (hscM : (sc : ℝ) ≤ M * ℓ₁) (hΛL : Λ ≤ 3 * (L * ℓ₁))
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1) (hθ₀ℓ : θ₀ * ℓ₁ ≤ e ^ (-3 / 4 + ε))
    (hθ₁ℓ : θ₁ * ℓ₁ ≤ e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)
    (hcard : ∀ c, (#(univ.filter fun y ↦ cube y = c) : ℝ) ≤ M ^ 3) (hs4 : Fintype.card s ≤ 4)
    (hG₁ : 16 * (Polymer.sizeConst * cγ * (Real.exp (|q| * (Λc * θ₁)) ^ 2 * (|a| * b' ^ 2 *
        (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) * (2 ^ 6 * r ^ 27 * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * D)) * (Real.exp (κd + κ₀ + 3))⁻¹)) * CT ^ 2 * M ^ 3 *
      e ^ (ε / 2) ≤ 1)
    (hsJ : 32 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ 27 *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)))) * CT *
      e ^ (3 * ε / 2) ≤ 1) (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1)
    {A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ}
    (hA : A ∈ splitGaugeDomain (L ^ k) N' M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
      ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3))
    (hCc : Cc ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    {Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ}
    (hZ : ∀ σ', (∀ i, ‖σ' i‖ ≤ r) →
      IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (Zf σ'))
    (hBA : ∀ σ', (∀ i, ‖σ' i‖ ≤ r) → ∀ t ∈ ball (0 : ℂ) (contourRadius₁ e ε), ∀ c,
      ‖(A + Cc + t • Zf σ') (LatticeLink.equivCubicalCell.symm c) - A₀ c‖ ≤ θ₁)
    {V V' : Matrix s s ℂ} (hV : ∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) (hV' : ∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1)
    {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ))}
    (hdomU : connectionDomain (ι := Fin 3) (L ^ k) N' M R θ (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)) ⊆ U)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    (hE : IsAnalyticOn U E)
    (hnorm : activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
      κd (Polymer.size K) (connectionDomain (ι := Fin 3) (L ^ k) N' M R θ
        (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)))
    {y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    (hy : ∀ X, weightedCoeffNorm
      (Pi.basisFun ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2))
      (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
        32 * M ^ 3 * e ^ (1 / 4 - 8 * ε))
    (hy1 : ∀ X, y X ≠ 0 → ∃ c, X = {c})
    (hZf : ∀ l, Differentiable ℂ fun σ' ↦ Zf σ' l)
    (hEe : ∀ X ζ, E X ζ ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)))
    (hye : ∀ X, y X ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)))
    (hLK : L * K' = K) (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected)
    {R' : ℝ} (hR'r : R' ≤ r)
    (hR' : Real.exp ((2 * L + 1) ^ 3 * κd + Real.log (6 * Polymer.sizeConst)) ≤ R' - 1)
    (hκ : Polymer.decay₀ ≤ κd - Polymer.decay₀ - 1)
    {wW : ℝ} (hwW : 0 < wW) (hwW7 : wW ≤ 7)
    (hCW : 112 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ 27 *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁))) *
      max ((2 / b' * Real.exp (ϑ * Rπ) + |a| * 4 * (Real.exp (|q| * (Λ * θ₁)) *
        Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * r ^ 27 * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (Rπ + Rπ))) * cγ) 1) * e ^ (2 * ε) ≤ 3)
    {ν' : ℝ} (hν' : 0 ≤ ν') (hvol : ν' * (48 * sc ^ 3) = M ^ 3) {m' : ℂ}
    (hm' : ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε))
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (hL : Odd L) (hL1 : 1 < L) (hN' : 1 < N')
    (hR : 1 ≤ R) {bT μT hT b₀ : ℝ} (hb₀ : 0 < b₀) (hbT : b₀ ≤ bT) (hμ0 : 0 ≤ μT)
    (hμ1 : μT ≤ 1)
    (hhT : |hT| ≤ 1) (hCTdef : reconstructionRowConstant L b₀ = CT)
    (Y : Finset (Fin 3 → ZMod K))
    (hY : ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected) :
    weightedCoeffNorm (((Pi.basisFun ℂ (((Fin 3 → ZMod N') × s) ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2))).reindex toLex)
      (fun g ↦ Sum.elim (fun _ ↦ wW) (legWeight (CT * e ^ (-1 / 4 : ℝ) / 4)
        (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4)) (ofLex g))
      (chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν' m'
        E y 𝒳 Zf (A, Cc) Y) ≤
      36 * Polymer.sizeConst ^ 2 * Polymer.count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
        Real.exp (-(κd - 2 * Polymer.decay₀ - 2) *
          (EuclideanSpace.torusFreeTreeLength K Y).toReal) := by
  unfold chamberFiniteActivity
  rw [← localize_secondFamily_map_inr_firstActivity]
  have hκ' : Polymer.decay₀ ≤ κd := by have := Polymer.decay₀_nonneg; linarith
  have hr1 : 1 ≤ r := (Real.one_le_exp (by linarith)).trans hrκ
  have hr₁ : 0 < contourRadius₁ e ε := by unfold contourRadius₁; positivity
  -- `(𝒜, 𝒞) ∈ R̃_k × 𝔛_k`
  have hζ : (A, Cc) ∈ connectionDomain (ι := Fin 3) (L ^ k) N' M R θ (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)) := by
    have h := (contourDomain_mem (Z := 0) he he1 hε hcharge hA hCc
      (isLocallyRegular_zero (by positivity) (by positivity) (by positivity)) (t := 0)
      (by rw [norm_zero]; exact hr₁.le)).1
    simpa only [zero_smul, add_zero] using h
  have hCT1 : 1 ≤ CT := by
    rw [← hCTdef]
    unfold reconstructionRowConstant
    have h1 : 1 ≤ Real.exp (3 / 2) := Real.one_le_exp (by norm_num)
    have h2 : 0 ≤ b₀⁻¹ * (54 * L * Real.exp 6 + 12 * Real.exp 1 + 1) := by
      have := inv_pos.2 hb₀
      positivity
    have h3 : (1 : ℝ) ≤ 1 + b₀⁻¹ * (54 * L * Real.exp 6 + 12 * Real.exp 1 + 1) :=
      le_add_of_nonneg_right h2
    calc (1 : ℝ) ≤ 2 * 1 * 1 := by norm_num
      _ ≤ 2 * Real.exp (3 / 2) * (1 + b₀⁻¹ * (54 * L * Real.exp 6 + 12 * Real.exp 1 + 1)) := by
        gcongr
  have hBA0 : ∀ c, ‖(A + Cc) (LatticeLink.equivCubicalCell.symm c) - A₀ c‖ ≤ θ₁ := fun c ↦ by
    have h := hBA 0 (fun i ↦ by simpa using (zero_le_one.trans hr1)) 0 (mem_ball_self hr₁) c
    simpa using h
  have hEr := (activityNorm_le_iff (by positivity)).1 hnorm
  have hEr' : ∀ X, weightedCoeffNorm
      (Pi.basisFun ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2))
      (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (E X (A, Cc)) ≤
        12 * e ^ (1 / 4 - 7 * ε) * Real.exp (-κd * Polymer.size K X) := fun X ↦ hEr X _ hζ
  set y₃ : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ) :=
    fun X ↦ firstActivity 𝒳 (fun X ↦ ({q | Polymer.weakeningCells L q ⊆ X} : Finset _))
      (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L))
      (fun Y ↦ (reconstructionSubstitution p γ w ρ V V' {x | cubeIndex sc K x ∈ Y} bT μT hT
        q (fun c ↦ (A + Cc) (LatticeLink.equivCubicalCell.symm c))).toLinearMap)
      (weakenedFirstFamily γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ V V' Zf A Cc E y) X
        with hy₃def
  have hy₃e : ∀ X, y₃ X ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)) :=
    fun X ↦ firstActivity_reconstruction_mem_even γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁
      hEe hye
      bT μT hT X
  have hy₃ : ∀ X ∈ 𝒳, weightedCoeffNorm
      (Pi.basisFun ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2))
      (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2) (e ^ (-1 / 4 + ε) / 2)) (y₃ X) ≤
        8 * Polymer.sizeConst * Polymer.count₀ * e ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κd - Polymer.decay₀ - 1) *
            (EuclideanSpace.torusFreeTreeLength K X).toReal) := fun X hX ↦ by
    have h := weightedCoeffNorm_reconstructedFirstActivity_le γ w ρ p β β₁ m A₀ ν Γ τ π q a b' α
      ℓ₁ hα0 hα1 hC hbd hp hβt hβ₁t hL₁ hΓ hΓΓ hb' hc' hdy hfy hcy hdi hfi hci hm0 hm1 hNK hdvd hodd
        hN3
      hsc hκd hκ₀ hrκ hQPQ hΛ hctr hτd hτr hτb τf τc Λc hfr hτcr hτcb hθ₀ hA₀ hey hei h1 hvG hrq hd
      htri hπ hcγ hcubeβ he
      he1 hε hε' hM hsmall hq hscM hΛL h160 hθ₀ℓ hθ₁ℓ hcard hs4 hG₁ hsJ hcharge hA hCc hZ hBA hV
      hV' hdomU hE hnorm hy hy1 hZf hEe hye hLK 𝒳 h𝒳 hR'r hR' hκ' hw hγ hγγ hw3 hρ1 hL hL1 hN'
      hR hb₀ hbT hμ0 hμ1 hhT hCTdef X (h𝒳 X hX).2
    have e8 : 4 * Polymer.sizeConst * Polymer.count₀ * (2 * e ^ (1 / 4 - 5 * ε)) *
        Real.exp (-(κd - Polymer.decay₀ - 1) * (EuclideanSpace.torusFreeTreeLength K X).toReal) =
        8 * Polymer.sizeConst * Polymer.count₀ * e ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κd - Polymer.decay₀ - 1) *
            (EuclideanSpace.torusFreeTreeLength K X).toReal) := by ring
    exact h.trans (le_of_eq e8)
  exact weightedCoeffNorm_weakenedSecondActivity_le γ w ρ p β β₁ m A₀ ν Γ τ π q a b' α ℓ₁ hα0 hα1
    hC hbd hcov hp hβt hβ₁t hL₁ hΓ hΓΓ hb' hc' hdy hfy hcy hdi hfi hci hm0 hm1 hNK hdvd hodd hN3 hsc
      hr1
    hQPQ hΛ hctr hτd hτr hτb τf τc Λc hfr hτcr hτcb hθ₀ hA₀ hey hei h1 hvG hrq hd htri hπ hcγ he
    he1 hε hε' hM hsmall hCT1 hq hscM hΛL h160 hθ₀ℓ hθ₁ℓ hwW hwW7 hCW hBA0 hV hV' hκ hR'r hR' 𝒳 h𝒳
    y₃ hy₃e hy₃ hν' hvol hs4 hm' (fun X ↦ E X (A, Cc)) (fun X ↦ hEe X _) hEr' Y hY

end AbelianGauge

namespace AbelianGauge

open Extraction

universe u v

/-- **Reduction of NLM1 Proposition 5.4 (eq:rgnl-E3-bound, eq:rgnl-F-bound, QED3.tex:11816–11826)
at one constant set**: there are
constants `ϑ > 0`, `C, C_V, C_C ≥ 0` depending only on `γ, w, ρ, L, b, κ, α` at which the bounds
of FBM1 Propositions 4.1–4.3 hold (`WeakenedHolderGaugeBounds` and
`WeakenedCovarianceGaugeBounds`, from `exists_weakenedFamiliesC_covariance_spec_of_gauge`), and at
these constants both bounds of the proposition hold: under the remaining hypotheses of
`weightedCoeffNorm_reconstructedFirstActivity_le`,
`‖E_{≤3}(Y)‖_{(C_T h_{k,1}; h/2)} ≤ 4 c_X K₀ (2 e^{1/4-5ε}) e^{-(κ - κ₀ - 1) d_M(Y)}`, and under
those of `weightedCoeffNorm_reconstructedSecondActivity_le`,
`‖F(Y)‖_{(C_T h_{k,1}/4; h/4; w_W)} ≤ 36 c_X² K₀² e^{1/4-5ε} e^{-(κ - 2κ₀ - 2) d_M(Y)}`, both
at the fine and coarse phases `e^{iqτ_f B}`, `e^{iqτ_c B}` of a frame `τ = τ_f + τ_c ∘ β₁`
(`ρ_c = e^{|q| Λ_c θ₁}` in the constants only). NOT the source statement: the source instance
(`τ_k`, `U_A`) and the absorption of `ρ_c` are owed (Divergences DEF-CHAMBER-HK-PHASE). -/
theorem exists_weightedCoeffNorm_reconstructedActivities_le {s : Type*} [DecidableEq s]
    [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ0 : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ α : ℝ} (hb : 0 ≤ b) (hκ0 : 0 < κ) (hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    ∃ ϑ C CV CC : ℝ, 0 < ϑ ∧ 0 ≤ C ∧ 0 ≤ CV ∧ 0 ≤ CC ∧
      (∀ {M k N' K K' sc : ℕ} [NeZero N'] [NeZero K] {B : Type u} {Bc : Type v}
      [DecidableEq B] [DecidableEq Bc]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N'))) (β : (Fin 3 → ZMod (L ^ k * N')) → B)
      (β₁ : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod N') (m : ℝ)
      (A₀ : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℝ)
      (ν : (Fin 3 → ZMod K) → (Fin 3 → ZMod (L ^ k * N')) → ℝ) (Γ : Matrix s s ℂ)
      (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
        ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ))
      (π : (Fin 3 → ZMod N') → Bc) (q a b' : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁],
      ∀ [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] [NeZero K'],
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      IsTorusBlocks (L * ℓ₁) β →
      IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s) (fun v : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦ β v.1) 1 *
        blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      Γ.IsHermitian →
      Γ * Γ = 1 →
      ∀ {c' : ℝ},
      0 < b' →
      0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
        b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') →
      0 ≤ a * b' →
      κ / ℓ₁ ≤ a * b' →
      0 ≤ m →
      m ≤ 1 / ℓ₁ →
      sc * K = L ^ k * N' →
      L * ℓ₁ ∣ sc →
      Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ L ^ k * N' →
      4 * (L * ℓ₁) < sc →
      ∀ {κd κ₀ r : ℝ},
      0 ≤ κd →
      0 ≤ κ₀ →
      Real.exp (κd + κ₀ + 3) ≤ r →
      (∀ ψ : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂˣ,
        blockLiftUnits (s := s)
        (fun v : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k * N')) ×
        SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ {ctr : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod (L ^ k * N')} {Λ : ℝ},
      1 ≤ Λ →
      (∀ x x', β x = β x' → ctr x = ctr x') →
      (∀ (f : (Fin 3 → ZMod (L ^ k * N')) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      ∀ (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ))
        (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod N') → ℂ)) (Λc : ℝ),
      (∀ A v, τ A v = τf A v + τc A (β₁ v.1)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℝ) j,
        (τc (fun l ↦ (A l : ℂ)) j).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) j (ε' : ℝ),
        (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε') →
      ∀ {θ₀ θ₁ : ℝ},
      0 ≤ θ₀ →
      (∀ k x μ, (∃ x', torusDist x x' ≤ 3 * (L * ℓ₁) ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀) →
      ∀ {e₀ : ℝ},
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) →
      |a * b'| ≤ e₀ →
      CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2 →
      2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
        (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
        (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ 5 * r ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) *
        (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
        4 * e₀ * ((1 + Fintype.card s) / 2 *
        (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2 →
      ∀ {dY : (Fin 3 → ZMod N') → (Fin 3 → ZMod N') → ℝ} {D : ℝ},
      (∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D) →
      (∀ x y z, dY x z ≤ dY x y + dY y z) →
      ∀ {Rπ : ℝ},
      (∀ z z', π z = π z' → dY z z' ≤ Rπ) →
      ∀ {cγ : ℝ},
      (∀ y, ∑ y', Real.exp (-(ϑ * dY y y')) ≤ cγ) →
      ∀ {cube : (Fin 3 → ZMod N') → Fin 3 → ZMod K},
      (∀ x, cube (β₁ x) = cubeIndex sc K x) →
      ∀ {e ε CT R θ : ℝ},
      0 < e →
      e ≤ 1 →
      0 ≤ ε →
      ε ≤ 1 / 200 →
      (1 : ℝ) ≤ M →
      88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1 →
      |q| = e →
      (sc : ℝ) ≤ M * ℓ₁ →
      Λ ≤ 3 * (L * ℓ₁) →
      160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1 →
      θ₀ * ℓ₁ ≤ e ^ (-3 / 4 + ε) →
      θ₁ * ℓ₁ ≤ e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 →
      (∀ c, (#(univ.filter fun y ↦ cube y = c) : ℝ) ≤ M ^ 3) →
      Fintype.card s ≤ 4 →
      16 * (Polymer.sizeConst * cγ * (Real.exp (|q| * (Λc * θ₁)) ^ 2 * (|a| * b' ^ 2 *
        (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) * (2 ^ 6 * r ^ 27 * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * D)) * (Real.exp (κd + κ₀ + 3))⁻¹)) * CT ^ 2 * M ^ 3 *
        e ^ (ε / 2) ≤ 1 →
      32 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ 27 *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)))) * CT *
        e ^ (3 * ε / 2) ≤ 1 →
      e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1 →
      ∀ {A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ},
      A ∈ splitGaugeDomain (L ^ k) N' M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
        ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      Cc ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ∀ {Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ},
      (∀ σ', (∀ i, ‖σ' i‖ ≤ r) →
        IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (Zf σ')) →
      (∀ σ', (∀ i, ‖σ' i‖ ≤ r) → ∀ t ∈ ball (0 : ℂ) (contourRadius₁ e ε), ∀ c,
        ‖(A + Cc + t • Zf σ') (LatticeLink.equivCubicalCell.symm c) - A₀ c‖ ≤ θ₁) →
      ∀ {V V' : Matrix s s ℂ},
      (∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) →
      (∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1) →
      ∀ {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ))},
      connectionDomain (ι := Fin 3) (L ^ k) N' M R θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) ⊆ U →
      ∀ {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)},
      IsAnalyticOn U E →
      activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
        κd (Polymer.size K) (connectionDomain (ι := Fin 3) (L ^ k) N' M R θ
        (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) →
      ∀ {y : Finset (Fin 3 → ZMod K) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)},
      (∀ X, weightedCoeffNorm
        (Pi.basisFun ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2))
        (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
        32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
      (∀ X, y X ≠ 0 → ∃ c, X = {c}) →
      (∀ l, Differentiable ℂ fun σ' ↦ Zf σ' l) →
      (∀ X ζ, E X ζ ∈ CliffordAlgebra.even
        (0 : QuadraticForm ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))) →
      (∀ X, y X ∈ CliffordAlgebra.even
        (0 : QuadraticForm ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))) →
      L * K' = K →
      ∀ (𝒳 : Finset (Finset (Fin 3 → ZMod K))),
      (∀ X ∈ 𝒳, X.Nonempty ∧
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected)
            →
      ∀ {R' : ℝ},
      R' ≤ r →
      Real.exp ((2 * L + 1) ^ 3 * κd + Real.log (6 * Polymer.sizeConst)) ≤ R' - 1 →
      Polymer.decay₀ ≤ κd →
      |w (Fin.last (2 + 1))| ≤ 6 →
      |ρ| ≤ 1 →
      Odd L →
      1 < L →
      1 < N' →
      1 ≤ R →
      ∀ {bT μT hT b₀ : ℝ},
      0 < b₀ →
      b₀ ≤ bT →
      0 ≤ μT →
      μT ≤ 1 →
      |hT| ≤ 1 →
      reconstructionRowConstant L b₀ = CT →
      ∀ (Y : Finset (Fin 3 → ZMod K)),
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
        (Y : Set (Fin 3 → ZMod K))).Connected →
      weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2))
        (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2) (e ^ (-1 / 4 + ε) / 2))
        (firstActivity 𝒳 (fun X ↦ ({q | Polymer.weakeningCells L q ⊆ X} : Finset _))
        (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L))
        (fun Y ↦ (reconstructionSubstitution p γ w ρ V V' {x | cubeIndex sc K x ∈ Y} bT μT hT q
        (fun c ↦ (A + Cc) (LatticeLink.equivCubicalCell.symm c))).toLinearMap)
        (weakenedFirstFamily γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ V V' Zf A Cc E
          y) Y) ≤
        4 * Polymer.sizeConst * Polymer.count₀ * (2 * e ^ (1 / 4 - 5 * ε)) *
        Real.exp (-(κd - Polymer.decay₀ - 1) *
        (EuclideanSpace.torusFreeTreeLength K Y).toReal)) ∧
      ∀ {M k N' K K' sc : ℕ} [NeZero N'] [NeZero K] {B : Type u} {Bc : Type v}
      [DecidableEq B] [DecidableEq Bc]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N'))) (β : (Fin 3 → ZMod (L ^ k * N')) → B)
      (β₁ : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod N') (m : ℝ)
      (A₀ : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℝ)
      (ν : (Fin 3 → ZMod K) → (Fin 3 → ZMod (L ^ k * N')) → ℝ) (Γ : Matrix s s ℂ)
      (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
        ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ))
      (π : (Fin 3 → ZMod N') → Bc) (q a b' : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁],
      ∀ [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] [LinearOrder ((Fin 3 → ZMod
          N') × s)] [NeZero K'],
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      IsTorusBlocks (L * ℓ₁) β →
      IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s) (fun v : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦ β v.1) 1 *
        blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      Γ.IsHermitian →
      Γ * Γ = 1 →
      ∀ {c' : ℝ},
      0 < b' →
      0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
        b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') →
      0 ≤ a * b' →
      κ / ℓ₁ ≤ a * b' →
      0 ≤ m →
      m ≤ 1 / ℓ₁ →
      sc * K = L ^ k * N' →
      L * ℓ₁ ∣ sc →
      Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ L ^ k * N' →
      4 * (L * ℓ₁) < sc →
      ∀ {κd κ₀ r : ℝ},
      0 ≤ κd →
      0 ≤ κ₀ →
      Real.exp (κd + κ₀ + 3) ≤ r →
      (∀ ψ : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂˣ,
        blockLiftUnits (s := s)
        (fun v : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k * N')) ×
        SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ {ctr : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod (L ^ k * N')} {Λ : ℝ},
      1 ≤ Λ →
      (∀ x x', β x = β x' → ctr x = ctr x') →
      (∀ (f : (Fin 3 → ZMod (L ^ k * N')) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      ∀ (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ))
        (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod N') → ℂ)) (Λc : ℝ),
      (∀ A v, τ A v = τf A v + τc A (β₁ v.1)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℝ) j,
        (τc (fun l ↦ (A l : ℂ)) j).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) j (ε' : ℝ),
        (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε') →
      ∀ {θ₀ θ₁ : ℝ},
      0 ≤ θ₀ →
      (∀ k x μ, (∃ x', torusDist x x' ≤ 3 * (L * ℓ₁) ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀) →
      ∀ {e₀ : ℝ},
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) →
      |a * b'| ≤ e₀ →
      CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2 →
      2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
        (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
        (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ 5 * r ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) *
        (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
        4 * e₀ * ((1 + Fintype.card s) / 2 *
        (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2 →
      ∀ {dY : (Fin 3 → ZMod N') → (Fin 3 → ZMod N') → ℝ} {D : ℝ},
      (∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D) →
      (∀ x y z, dY x z ≤ dY x y + dY y z) →
      ∀ {Rπ : ℝ},
      (∀ z z', π z = π z' → dY z z' ≤ Rπ) →
      ∀ {cγ : ℝ},
      (∀ y, ∑ y', Real.exp (-(ϑ * dY y y')) ≤ cγ) →
      ∀ {cube : (Fin 3 → ZMod N') → Fin 3 → ZMod K},
      (∀ x, cube (β₁ x) = cubeIndex sc K x) →
      ∀ {e ε CT R θ : ℝ},
      0 < e →
      e ≤ 1 →
      0 ≤ ε →
      ε ≤ 1 / 200 →
      (1 : ℝ) ≤ M →
      88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1 →
      |q| = e →
      (sc : ℝ) ≤ M * ℓ₁ →
      Λ ≤ 3 * (L * ℓ₁) →
      160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1 →
      θ₀ * ℓ₁ ≤ e ^ (-3 / 4 + ε) →
      θ₁ * ℓ₁ ≤ e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 →
      (∀ c, (#(univ.filter fun y ↦ cube y = c) : ℝ) ≤ M ^ 3) →
      Fintype.card s ≤ 4 →
      16 * (Polymer.sizeConst * cγ * (Real.exp (|q| * (Λc * θ₁)) ^ 2 * (|a| * b' ^ 2 *
        (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) * (2 ^ 6 * r ^ 27 * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * D)) * (Real.exp (κd + κ₀ + 3))⁻¹)) * CT ^ 2 * M ^ 3 *
        e ^ (ε / 2) ≤ 1 →
      32 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ 27 *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)))) * CT *
        e ^ (3 * ε / 2) ≤ 1 →
      e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1 →
      ∀ {A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ},
      A ∈ splitGaugeDomain (L ^ k) N' M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
        ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      Cc ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ∀ {Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ},
      (∀ σ', (∀ i, ‖σ' i‖ ≤ r) →
        IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (Zf σ')) →
      (∀ σ', (∀ i, ‖σ' i‖ ≤ r) → ∀ t ∈ ball (0 : ℂ) (contourRadius₁ e ε), ∀ c,
        ‖(A + Cc + t • Zf σ') (LatticeLink.equivCubicalCell.symm c) - A₀ c‖ ≤ θ₁) →
      ∀ {V V' : Matrix s s ℂ},
      (∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) →
      (∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1) →
      ∀ {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ))},
      connectionDomain (ι := Fin 3) (L ^ k) N' M R θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) ⊆ U →
      ∀ {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)},
      IsAnalyticOn U E →
      activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
        κd (Polymer.size K) (connectionDomain (ι := Fin 3) (L ^ k) N' M R θ
        (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) →
      ∀ {y : Finset (Fin 3 → ZMod K) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)},
      (∀ X, weightedCoeffNorm
        (Pi.basisFun ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2))
        (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
        32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
      (∀ X, y X ≠ 0 → ∃ c, X = {c}) →
      (∀ l, Differentiable ℂ fun σ' ↦ Zf σ' l) →
      (∀ X ζ, E X ζ ∈ CliffordAlgebra.even
        (0 : QuadraticForm ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))) →
      (∀ X, y X ∈ CliffordAlgebra.even
        (0 : QuadraticForm ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))) →
      L * K' = K →
      ∀ (𝒳 : Finset (Finset (Fin 3 → ZMod K))),
      (∀ X ∈ 𝒳, X.Nonempty ∧
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected)
            →
      ∀ {R' : ℝ},
      R' ≤ r →
      Real.exp ((2 * L + 1) ^ 3 * κd + Real.log (6 * Polymer.sizeConst)) ≤ R' - 1 →
      Polymer.decay₀ ≤ κd - Polymer.decay₀ - 1 →
      ∀ {wW : ℝ},
      0 < wW →
      wW ≤ 7 →
      112 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ 27 *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁))) *
        max ((2 / b' * Real.exp (ϑ * Rπ) + |a| * 4 * (Real.exp (|q| * (Λ * θ₁)) *
        Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * r ^ 27 * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (Rπ + Rπ))) * cγ) 1) * e ^ (2 * ε) ≤ 3 →
      ∀ {ν' : ℝ},
      0 ≤ ν' →
      ν' * (48 * sc ^ 3) = M ^ 3 →
      ∀ {m' : ℂ},
      ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
      |w (Fin.last (2 + 1))| ≤ 6 →
      |ρ| ≤ 1 →
      Odd L →
      1 < L →
      1 < N' →
      1 ≤ R →
      ∀ {bT μT hT b₀ : ℝ},
      0 < b₀ →
      b₀ ≤ bT →
      0 ≤ μT →
      μT ≤ 1 →
      |hT| ≤ 1 →
      reconstructionRowConstant L b₀ = CT →
      ∀ (Y : Finset (Fin 3 → ZMod K)),
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
        (Y : Set (Fin 3 → ZMod K))).Connected →
      weightedCoeffNorm (((Pi.basisFun ℂ (((Fin 3 → ZMod N') × s) ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ wW) (legWeight (CT * e ^ (-1 / 4 : ℝ) / 4)
        (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4)) (ofLex g))
        (chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν'
          m' E y 𝒳 Zf
        (A, Cc) Y) ≤
        36 * Polymer.sizeConst ^ 2 * Polymer.count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
        Real.exp (-(κd - 2 * Polymer.decay₀ - 2) *
        (EuclideanSpace.torusFreeTreeLength K Y).toReal) := by
  obtain ⟨ϑ, hϑ, -, C, hC, CV, hCV, CC, hCC, hspec⟩ :=
    exists_weakenedFamiliesC_covariance_spec_of_gauge (s := s) γ w ρ hγ hγγ hw hρ0 hw0 L hb hκ0
      hα0 hα1 1 one_pos
  refine ⟨ϑ, C, CV, CC, hϑ, hC, hCV, hCC, ?_, ?_⟩
  · intro M k N' K K' sc _ _ B Bc _ _ p β β₁ m A₀ ν Γ τ π q a b' ℓ₁ _ _ _ hp hβt hβ₁t hL₁ hΓ hΓΓ c'
      hb' hc' hdy hfy hcy hdi hfi hci hm0 hm1 hNK hdvd hodd hN3 hsc κd κ₀ r hκd hκ₀ hrκ hQPQ ctr Λ
        hΛ hctr hτd
      hτr hτb τf τc Λc hfr hτcr hτcb
      θ₀ θ₁ hθ₀ hA₀ e₀ hey hei h1 hvG hrq dY D hd htri Rπ hπ cγ hcγ cube hcubeβ e ε CT R θ
      he he1 hε hε' hM hsmall hq hscM hΛL h160 hθ₀ℓ hθ₁ℓ hcard hs4 hG₁ hsJ hcharge A Cc hA hCc Zf
      hZ hBA V V' hV hV' U hdomU E hE hnorm y hy hy1 hZf hEe hye hLK 𝒳 h𝒳 R' hR'r hR' hκ hw3 hρ1 hL
      hL1 hN' hR bT μT hT b₀ hb₀ hbT hμ0 hμ1 hhT hCTdef Y hY
    exact weightedCoeffNorm_reconstructedFirstActivity_le (γ := γ) (w := w) (ρ := ρ) (p := p) (β :=
        β) (β₁ := β₁) (m := m) (A₀ := A₀) (ν := ν) (Γ := Γ) (τ := τ) (π := π) (q := q) (a := a) (b'
        := b') (ℓ₁ := ℓ₁) (α := α) (hp := hp) (hβt := hβt) (hβ₁t := hβ₁t) (hL₁ := hL₁) (hΓ := hΓ)
        (hΓΓ := hΓΓ) (hb' := hb') (hc' := hc') (hdy := hdy) (hfy := hfy) (hcy := hcy) (hdi := hdi)
        (hfi := hfi) (hci := hci) (hm0 := hm0) (hm1 := hm1) (hNK := hNK) (hdvd := hdvd)
          (hodd := hodd) (hN3 := hN3) (hsc := hsc)
        (hκd := hκd) (hκ₀ := hκ₀) (hrκ := hrκ) (hQPQ := hQPQ) (hΛ := hΛ) (hctr := hctr) (hτd :=
        hτd) (hτr := hτr) (hτb := hτb) (hθ₀ := hθ₀) (hA₀ := hA₀) (hey := hey) (hei := hei) (h1 :=
        h1) (hvG := hvG) (hrq := hrq) (hd := hd) (htri := htri) (hπ := hπ) (hcγ := hcγ) (hcubeβ :=
        hcubeβ) (he := he) (he1 := he1) (hε := hε) (hε' := hε') (hM := hM) (hsmall := hsmall) (hq
        := hq) (hscM := hscM) (hΛL := hΛL) (h160 := h160) (hθ₀ℓ := hθ₀ℓ) (hθ₁ℓ := hθ₁ℓ) (hcard :=
        hcard) (hs4 := hs4) (hG₁ := hG₁) (hsJ := hsJ) (hcharge := hcharge) (hA := hA) (hCc := hCc)
        (hZ := hZ) (hBA := hBA) (hV := hV) (hV' := hV') (hdomU := hdomU) (hE := hE) (hnorm :=
        hnorm) (hy := hy) (hy1 := hy1) (hZf := hZf) (hEe := hEe) (hye := hye) (hLK := hLK) (𝒳 := 𝒳)
        (h𝒳 := h𝒳) (hR'r := hR'r) (hR' := hR') (hκ := hκ) (hw3 := hw3) (hρ1 := hρ1) (hL := hL) (hL1
        := hL1) (hN' := hN') (hR := hR) (hb₀ := hb₀) (hbT := hbT) (hμ0 := hμ0) (hμ1 := hμ1) (hhT :=
        hhT) (hCTdef := hCTdef) (Y := Y) (hY := hY) (hα0 := hα0) (hα1 := hα1) (hC := hC) (hw := hw)
        (hγ := hγ) (hγγ := hγγ)
      (τf := τf) (τc := τc) (Λc := Λc) (hfr := hfr) (hτcr := hτcr) (hτcb := hτcb)
      (hbd := (hspec (B := B) (B₁ := Fin 3 → ZMod N') (Bc := Bc)).1)
  · intro M k N' K K' sc _ _ B Bc _ _ p β β₁ m A₀ ν Γ τ π q a b' ℓ₁ _ _ _ _ hp hβt hβ₁t hL₁ hΓ hΓΓ
      c' hb' hc' hdy hfy hcy hdi hfi hci hm0 hm1 hNK hdvd hodd hN3 hsc κd κ₀ r hκd hκ₀ hrκ hQPQ ctr
        Λ hΛ hctr
      hτd hτr hτb τf τc Λc hfr hτcr hτcb
      θ₀ θ₁ hθ₀ hA₀ e₀ hey hei h1 hvG hrq dY D hd htri Rπ hπ cγ hcγ cube hcubeβ e ε CT
      R θ he he1 hε hε' hM hsmall hq hscM hΛL h160 hθ₀ℓ hθ₁ℓ hcard hs4 hG₁ hsJ hcharge A Cc hA hCc
      Zf hZ hBA V V' hV hV' U hdomU E hE hnorm y hy hy1 hZf hEe hye hLK 𝒳 h𝒳 R' hR'r hR' hκ wW hwW
      hwW7 hCW ν' hν' hvol m' hm' hw3 hρ1 hL hL1 hN' hR bT μT hT b₀ hb₀ hbT hμ0 hμ1 hhT hCTdef Y hY
    exact weightedCoeffNorm_reconstructedSecondActivity_le (γ := γ) (w := w) (ρ := ρ) (p := p) (β
        := β) (β₁ := β₁) (m := m) (A₀ := A₀) (ν := ν) (Γ := Γ) (τ := τ) (π := π) (q := q) (a := a)
        (b' := b') (ℓ₁ := ℓ₁) (α := α) (hp := hp) (hβt := hβt) (hβ₁t := hβ₁t) (hL₁ := hL₁) (hΓ :=
        hΓ) (hΓΓ := hΓΓ) (hb' := hb') (hc' := hc') (hdy := hdy) (hfy := hfy) (hcy := hcy) (hdi :=
        hdi) (hfi := hfi) (hci := hci) (hm0 := hm0) (hm1 := hm1) (hNK := hNK) (hdvd := hdvd)
          (hodd := hodd) (hN3 := hN3) (hsc :=
        hsc) (hκd := hκd) (hκ₀ := hκ₀) (hrκ := hrκ) (hQPQ := hQPQ) (hΛ := hΛ) (hctr := hctr) (hτd
        := hτd) (hτr := hτr) (hτb := hτb) (hθ₀ := hθ₀) (hA₀ := hA₀) (hey := hey) (hei := hei) (h1
        := h1) (hvG := hvG) (hrq := hrq) (hd := hd) (htri := htri) (hπ := hπ) (hcγ := hcγ) (hcubeβ
        := hcubeβ) (he := he) (he1 := he1) (hε := hε) (hε' := hε') (hM := hM) (hsmall := hsmall)
        (hq := hq) (hscM := hscM) (hΛL := hΛL) (h160 := h160) (hθ₀ℓ := hθ₀ℓ) (hθ₁ℓ := hθ₁ℓ) (hcard
        := hcard) (hs4 := hs4) (hG₁ := hG₁) (hsJ := hsJ) (hcharge := hcharge) (hA := hA) (hCc :=
        hCc) (hZ := hZ) (hBA := hBA) (hV := hV) (hV' := hV') (hdomU := hdomU) (hE := hE) (hnorm :=
        hnorm) (hy := hy) (hy1 := hy1) (hZf := hZf) (hEe := hEe) (hye := hye) (hLK := hLK) (𝒳 := 𝒳)
        (h𝒳 := h𝒳) (hR'r := hR'r) (hR' := hR') (hκ := hκ) (hwW := hwW) (hwW7 := hwW7) (hCW := hCW)
        (hν' := hν') (hvol := hvol) (hm' := hm') (hw3 := hw3) (hρ1 := hρ1) (hL := hL) (hL1 := hL1)
        (hN' := hN') (hR := hR) (hb₀ := hb₀) (hbT := hbT) (hμ0 := hμ0) (hμ1 := hμ1) (hhT := hhT)
        (hCTdef := hCTdef) (Y := Y) (hY := hY) (hα0 := hα0) (hα1 := hα1) (hC := hC) (hw := hw) (hγ
        := hγ) (hγγ := hγγ)
      (τf := τf) (τc := τc) (Λc := Λc) (hfr := hfr) (hτcr := hτcr) (hτcb := hτcb)
      (hbd := (hspec (B := B) (B₁ := Fin 3 → ZMod N') (Bc := Bc)).1)
      (hcov := (hspec (B := B) (B₁ := Fin 3 → ZMod N') (Bc := Bc)).2)

end AbelianGauge
