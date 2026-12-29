/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.Localize
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Extraction
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockCyclic
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.RowSubstitution

/-!
# The localized fluctuation activity and its evaluation

[NL1, §5.2 and §9]. Two finite localizations write the fluctuation exponent `V_k^x` of the exact
block density ([NL1, eq:rg-step-fluctuation-exponent]) as a sum of local activities `F(Y)`, and §9
identifies the evaluated sum with `V_k^x`. This file owns the parts of that identification that
do not depend on the chamber operators at complex connections.

* `firstActivity` (`E_{≤3}(Y) = ∑ᵢ sub_{Y,B} Loc Gᵢ (Y)`): the first localization of the families
  `G₁, G₂, G₃` (eq:rgnl-G1 through eq:rgnl-G3) followed by the local substitution `sub_{Y,B}`
  (eq:rg-step-local-substitution).
* `secondFamily` (`G_{≤3}^W + G₄ + G₅`, eq:rgnl-GW through eq:rgnl-finite-activity): the first
  activity and the local terms `I(X)` of `I_k^x[m', 𝓔^r]` (the remainder `𝓔^r(X)` and the mass form
  `-m' ⟨ψ̄, ψ⟩_□`) after the substitution `shift s'' : ψ^# ↦ ψ^# + W_k^#(s'', B)`. `G₄ + G₅` is the
  contour difference `C_{r₄}` of `t ↦ I(X; ψ^# + t W^#)`, i.e. `shift s'' (I X) - I X`
  (`DiffContOnCl.two_pi_I_inv_smul_circleIntegral_inv_mul_sub_one_smul`).
* `finiteActivity` (`F = Loc (G_{≤3}^W + G₄ + G₅)`, eq:rgnl-finite-activity);
  `map_firstActivity`, `localize_secondFamily_map_firstActivity`: a first activity carried to the
  algebra of the second localization by a map intertwining the substitutions gives
  `finiteActivity`; `localize_secondFamily_map_inr_firstActivity` is the case of the old
  generators among the old and fluctuation generators (`map inr`, `sub_Y = map (g Y)`).
* `map_sum_finiteActivity_eq` (reduction of [NL1, §9] eq:rgnl-two-localization-sums to its
  premises; the instance at the concrete families is owed: AUDIT-2 §9): for evaluations
  with `ev ∘ shift 1 = ev₁` and `ev₁ ∘ sub_{Y,B} = ev_f` on the local first expressions over `Y`,
  `ev ∑_Y F(Y) = ev_f ∑_X ∑ᵢ Gᵢ(1, X) + ev₁ ∑_X I(X) - ev ∑_X I(X)`.
* `sum_gaussianForm_sub_gaussianForm_eq` (reduction of the Dirac part of
  eq:rgnl-first-contour-evaluation to the primitive sums; owed instance: AUDIT-2 M3):
  `∑_X G₁(1, X) = -⟨Ψ̄, D(B + Z) Ψ⟩ + ⟨Ψ̄, D(B) Ψ⟩` when the local Dirac primitives sum to
  `b - D` at both connections.
* `localInteraction` (`I(X)`: `𝓔(X)` and, on a single cube, `-m ⟨ψ̄, ψ⟩_□`), with
  `sum_localInteraction` (`∑_X I(X) = -m ⟨ψ̄, ψ⟩ + ∑_X 𝓔(X)`) and
  `weightedCoeffNorm_localInteraction_le` (`‖I(X)‖ ≤ ‖𝓔(X)‖ + |m| Vol(□) h² |s|`);
* `map_neg_smul_diagBilin_add_sum_eq` (reduction of the extraction step of
  prop:rg-step-density-identity to an evaluation homomorphism; owed instance: AUDIT-2 NLM1
  Prop 3.3): `I_k^x[m, 𝓔] = -ε_v(𝓔) n_k + I_k^x[m + m(𝓔), R𝓔]`, the image of the exact
  extraction identity `Extraction.sum_eq_sub_add_sum_remainder` under an evaluation homomorphism.

**The arguments.** `G₁` is built from the local Dirac primitives `M_k(X, B + t Z(s'))`, `G₂, G₃`
from the field difference `J_k^#(s'', B, Z(s'))`, and `shift` from the field `W_k^#(s'', B)`. They
are explicit function arguments here. Their premises are:
* the component restriction of [NL1, prop:rgnl-finite-locality], i.e. the interpolated terms
  reaching a disconnected set vanish (`h𝒴`, `h𝒴₂`; satisfied by families constant in the
  parameters, `Localization.interpolate_const_eq_zero_of_notMem`);
* the locality of `Loc Gᵢ (Y)` (`hloc`);
* `ev ∘ shift 1 = ev₁`, which is `ψ^{0,#} + W_k^#(1, B) = H_k^#(B) Ψ^f`;
* `ev₁ ∘ sub_{Y,B} = ev_f`, which is the recovery identity `T_k(B) H_k(B) = 1`.

With eq:rgnl-first-contour-evaluation, `ev_f ∑_X ∑ᵢ Gᵢ(1, X) = Act(𝒜 + 𝒵; Ψ^f) - Act(𝒜; Ψ^f)`
(from `∑_X M_k(X, B) = b_k - D_k(B)`), the right side is `V_k^x`.

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §3.3
  (prop:rg-step-density-identity), §5.2 (prop:rgnl-finite-locality,
  eq:rgnl-two-localization-sums) and §9.
-/

@[expose] public section

noncomputable section

open Finset Localization

namespace AbelianGauge

/-! ### The two localizations -/

section TwoLocalizations

variable {B ι ι₂ T E E' : Type*} [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype ι₂]
  [DecidableEq ι₂] [Fintype T] [AddCommGroup E] [Module ℂ E] [AddCommGroup E']
  [Module ℂ E']

/-- **The first activity** `E_{≤3}(Y) = ∑ᵢ sub_{Y,B} Loc Gᵢ (Y)` ([NL1, §5.2]): the localization
of the first families followed by the local substitution of the unit generators over `Y`. -/
def firstActivity (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) (sub : Finset B → E →ₗ[ℂ] E)
    (G : T → Finset B → (ι → ℂ) → E) (Y : Finset B) : E :=
  ∑ i, sub Y (localize 𝒳 P₀ Y' (G i) Y)

/-- **The second localization family** `G_{≤3}^W + G₄ + G₅` ([NL1, eq:rgnl-GW,
eq:rgnl-finite-activity]) at the parameters `s''`: `shift s'' (E₃ X) + (shift s'' (I X) - I X)`. -/
def secondFamily (shift : (ι₂ → ℂ) → E →ₗ[ℂ] E) (E₃ I : Finset B → E) (X : Finset B)
    (s : ι₂ → ℂ) : E :=
  shift s (E₃ X) + (shift s (I X) - I X)

/-- **The localized fluctuation activity** `F(Y) = Loc (G_{≤3}^W + G₄ + G₅) (Y)` ([NL1,
eq:rgnl-finite-activity]). -/
def finiteActivity (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) (sub : Finset B → E →ₗ[ℂ] E)
    (G : T → Finset B → (ι → ℂ) → E) (𝒴 : Finset (Finset B)) (P₀₂ : Finset B → Finset ι₂)
    (Y'₂ : Finset B → Finset ι₂ → Finset B) (shift : (ι₂ → ℂ) → E →ₗ[ℂ] E) (I : Finset B → E)
    (Y : Finset B) : E :=
  localize 𝒴 P₀₂ Y'₂ (secondFamily shift (firstActivity 𝒳 P₀ Y' sub G) I) Y

/-- **Linear maps commute with the first activity**: if `φ ∘ sub_Y = sub'_Y ∘ φ` for every `Y`,
then `φ (E_{≤3}(Y))` is the first activity of the families `φ ∘ Gᵢ` and the substitutions
`sub'`. -/
theorem map_firstActivity (φ : E →ₗ[ℂ] E') (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) (sub : Finset B → E →ₗ[ℂ] E)
    (sub' : Finset B → E' →ₗ[ℂ] E') (hsub : ∀ Y x, φ (sub Y x) = sub' Y (φ x))
    (G : T → Finset B → (ι → ℂ) → E) (Y : Finset B) :
    φ (firstActivity 𝒳 P₀ Y' sub G Y) =
      firstActivity 𝒳 P₀ Y' sub' (fun i X t ↦ φ (G i X t)) Y := by
  simp only [firstActivity, map_sum, hsub, map_localize φ]

/-- **The localized fluctuation activity of an embedded first activity** ([NL1,
eq:rgnl-finite-activity]): when the first activity `E_{≤3}` is built in `E` and carried into the
algebra of the second localization by `φ` (the old generators among the old and fluctuation
generators), with substitutions `sub'` on the second algebra intertwined by `φ`,
`Loc (G_{≤3}^W + G₄ + G₅)` is `finiteActivity` at the families `φ ∘ Gᵢ` and `sub'`. -/
theorem localize_secondFamily_map_firstActivity (φ : E →ₗ[ℂ] E') (𝒳 : Finset (Finset B))
    (P₀ : Finset B → Finset ι) (Y' : Finset B → Finset ι → Finset B) (sub : Finset B → E →ₗ[ℂ] E)
    (sub' : Finset B → E' →ₗ[ℂ] E') (hsub : ∀ Y x, φ (sub Y x) = sub' Y (φ x))
    (G : T → Finset B → (ι → ℂ) → E) (𝒴 : Finset (Finset B)) (P₀₂ : Finset B → Finset ι₂)
    (Y'₂ : Finset B → Finset ι₂ → Finset B) (shift : (ι₂ → ℂ) → E' →ₗ[ℂ] E')
    (I : Finset B → E') (Y : Finset B) :
    localize 𝒴 P₀₂ Y'₂ (secondFamily shift (fun X ↦ φ (firstActivity 𝒳 P₀ Y' sub G X)) I) Y =
      finiteActivity 𝒳 P₀ Y' sub' (fun i X t ↦ φ (G i X t)) 𝒴 P₀₂ Y'₂ shift I Y := by
  simp only [finiteActivity, map_firstActivity φ 𝒳 P₀ Y' sub sub' hsub]

/-- **Reduction of the evaluated localization sums** ([NL1, §9], from
eq:rgnl-two-localization-sums; the instance at the concrete families is owed: AUDIT-2 §9). Suppose:
* the interpolated terms of both localizations reaching a set outside `𝒴`, resp. `𝒴₂`, vanish;
* `Loc Gᵢ (Y)` lies in the local first expressions `loc Y`;
* `ev₁ ∘ sub_{Y,B} = ev_f` on `loc Y`;
* `ev ∘ shift 1 = ev₁`.

Then `ev ∑_Y F(Y) = ev_f ∑_X ∑ᵢ Gᵢ(1, X) + (ev₁ ∑_X I(X) - ev ∑_X I(X))`. -/
theorem map_sum_finiteActivity_eq (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) (sub : Finset B → E →ₗ[ℂ] E)
    (G : T → Finset B → (ι → ℂ) → E) (𝒴 : Finset (Finset B)) (P₀₂ : Finset B → Finset ι₂)
    (Y'₂ : Finset B → Finset ι₂ → Finset B) (shift : (ι₂ → ℂ) → E →ₗ[ℂ] E) (I : Finset B → E)
    (𝒴₂ : Finset (Finset B)) (ev ev₁ ev_f : E →ₗ[ℂ] E') (loc : Finset B → Submodule ℂ E)
    (h𝒴 : ∀ i, ∀ X ∈ 𝒳, ∀ P ⊆ univ \ P₀ X, Y' X P ∉ 𝒴 → interpolate (P₀ X) P (G i X) = 0)
    (h𝒴₂ : ∀ X ∈ 𝒴, ∀ P ⊆ univ \ P₀₂ X, Y'₂ X P ∉ 𝒴₂ →
      interpolate (P₀₂ X) P (secondFamily shift (firstActivity 𝒳 P₀ Y' sub G) I X) = 0)
    (hloc : ∀ i, ∀ Y ∈ 𝒴, localize 𝒳 P₀ Y' (G i) Y ∈ loc Y)
    (hrec : ∀ Y ∈ 𝒴, ∀ x ∈ loc Y, ev₁ (sub Y x) = ev_f x) (hshift : ev ∘ₗ shift 1 = ev₁) :
    ev (∑ Y ∈ 𝒴₂, finiteActivity 𝒳 P₀ Y' sub G 𝒴 P₀₂ Y'₂ shift I Y) =
      ev_f (∑ X ∈ 𝒳, ∑ i, G i X 1) + (ev₁ (∑ X ∈ 𝒴, I X) - ev (∑ X ∈ 𝒴, I X)) := by
  have hs : ∀ x, ev (shift 1 x) = ev₁ x := fun x ↦ LinearMap.congr_fun hshift x
  have h3 : ∑ X ∈ 𝒴, ev₁ (firstActivity 𝒳 P₀ Y' sub G X) = ev_f (∑ X ∈ 𝒳, ∑ i, G i X 1) :=
    calc ∑ X ∈ 𝒴, ev₁ (firstActivity 𝒳 P₀ Y' sub G X)
        = ∑ X ∈ 𝒴, ∑ i, ev_f (localize 𝒳 P₀ Y' (G i) X) := by
          refine sum_congr rfl fun Y hY ↦ ?_
          simp only [firstActivity, map_sum]
          exact sum_congr rfl fun i _ ↦ hrec Y hY _ (hloc i Y hY)
      _ = ∑ i, ∑ X ∈ 𝒴, ev_f (localize 𝒳 P₀ Y' (G i) X) := sum_comm
      _ = ∑ i, ev_f (∑ X ∈ 𝒳, G i X 1) := sum_congr rfl fun i _ ↦ by
          rw [← map_sum ev_f, sum_localize 𝒳 P₀ Y' (G i) 𝒴 (h𝒴 i)]
      _ = ev_f (∑ X ∈ 𝒳, ∑ i, G i X 1) := by rw [← map_sum ev_f, sum_comm]
  calc ev (∑ Y ∈ 𝒴₂, finiteActivity 𝒳 P₀ Y' sub G 𝒴 P₀₂ Y'₂ shift I Y)
      = ev (∑ X ∈ 𝒴, secondFamily shift (firstActivity 𝒳 P₀ Y' sub G) I X 1) := by
        simp only [finiteActivity]
        rw [sum_localize 𝒴 P₀₂ Y'₂ _ 𝒴₂ h𝒴₂]
    _ = ∑ X ∈ 𝒴, ev₁ (firstActivity 𝒳 P₀ Y' sub G X) +
          (∑ X ∈ 𝒴, ev₁ (I X) - ∑ X ∈ 𝒴, ev (I X)) := by
        simp only [secondFamily, map_sum, map_add, map_sub, hs, sum_add_distrib, sum_sub_distrib]
    _ = _ := by rw [h3, map_sum ev₁, map_sum ev]

end TwoLocalizations

/-! ### The first activity among the old and fluctuation generators -/

section OldGenerators

variable {B ι ι₂ T M N : Type*} [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype ι₂]
  [DecidableEq ι₂] [Fintype T] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- **The localized fluctuation activity is `finiteActivity`** ([NL1, eq:rgnl-finite-activity]):
when `E_{≤3}` is built on the old generators `M` with substitutions `sub_Y = map (g Y)` and carried
to the generators `N × M` of the second localization by `map inr`, the second localization of
`G_{≤3}^W + G₄ + G₅` is `finiteActivity` at the families `map inr ∘ Gᵢ` and the substitutions
`map (id × g Y)`, which fix the fluctuation generators. -/
theorem localize_secondFamily_map_inr_firstActivity (𝒳 : Finset (Finset B))
    (P₀ : Finset B → Finset ι) (Y' : Finset B → Finset ι → Finset B) (g : Finset B → M →ₗ[ℂ] M)
    (G : T → Finset B → (ι → ℂ) → ExteriorAlgebra ℂ M) (𝒴 : Finset (Finset B))
    (P₀₂ : Finset B → Finset ι₂) (Y'₂ : Finset B → Finset ι₂ → Finset B)
    (shift : (ι₂ → ℂ) → ExteriorAlgebra ℂ (N × M) →ₗ[ℂ] ExteriorAlgebra ℂ (N × M))
    (I : Finset B → ExteriorAlgebra ℂ (N × M)) (Y : Finset B) :
    localize 𝒴 P₀₂ Y'₂ (secondFamily shift (fun X ↦ ExteriorAlgebra.map (LinearMap.inr ℂ N M)
        (firstActivity 𝒳 P₀ Y' (fun Y ↦ (ExteriorAlgebra.map (g Y)).toLinearMap) G X)) I) Y =
      finiteActivity 𝒳 P₀ Y'
        (fun Y ↦ (ExteriorAlgebra.map (LinearMap.prodMap LinearMap.id (g Y))).toLinearMap)
        (fun i X t ↦ ExteriorAlgebra.map (LinearMap.inr ℂ N M) (G i X t)) 𝒴 P₀₂ Y'₂ shift I Y :=
  localize_secondFamily_map_firstActivity (ExteriorAlgebra.map (LinearMap.inr ℂ N M)).toLinearMap
    𝒳 P₀ Y' _ _ (fun Y x ↦ (ExteriorAlgebra.map_prodMap_id_map_inr (g Y) x).symm) G 𝒴 P₀₂ Y'₂
    shift I Y

end OldGenerators

/-! ### The Dirac part of the first contour evaluation -/

section FirstContour

open ExteriorAlgebra

variable {R : Type*} [CommRing R] {κ B : Type*} [Fintype κ] [LinearOrder κ]

/-- **Reduction of the Dirac part of the first contour evaluation**
([NL1, eq:rgnl-first-contour-evaluation]; owed instance: AUDIT-2 M3):
`G₁(1, X) = C_{r₁} ⟨Ψ̄, M(X, B + t Z) Ψ⟩ = gaussianForm (M₀ X) - gaussianForm (M₁ X)` for the local
Dirac primitives `M₀ X = M(X, B)` and `M₁ X = M(X, B + Z)`, `gaussianForm D = -⟨Ψ̄, D Ψ⟩`. If the
primitives sum to `C - D` at both connections (`∑_X M(X, B) = b - D(B)`, `C = b 1`), the sum over
`X` is the Dirac difference
`-⟨Ψ̄, D(B + Z) Ψ⟩ + ⟨Ψ̄, D(B) Ψ⟩ = gaussianForm D₁ - gaussianForm D₀`. -/
theorem sum_gaussianForm_sub_gaussianForm_eq (𝒳 : Finset B) (M₀ M₁ : B → Matrix κ κ R)
    {C D₀ D₁ : Matrix κ κ R} (h₀ : ∑ X ∈ 𝒳, M₀ X = C - D₀) (h₁ : ∑ X ∈ 𝒳, M₁ X = C - D₁) :
    ∑ X ∈ 𝒳, (gaussianForm (M₀ X) - gaussianForm (M₁ X)) =
      gaussianForm D₁ - gaussianForm D₀ := by
  have hsub : ∀ D : Matrix κ κ R, gaussianForm (C - D) = gaussianForm C - gaussianForm D := by
    intro D
    rw [sub_eq_add_neg, gaussianForm_add, ← neg_one_smul R D, gaussianForm_smul (-1 : R) D,
      neg_one_smul, ← sub_eq_add_neg]
  rw [sum_sub_distrib, ← gaussianForm_sum, ← gaussianForm_sum, h₀, h₁, hsub, hsub]
  abel

end FirstContour

/-! ### The extraction in the evaluated interaction -/

section Extraction

open Extraction

variable {G C V s A : Type*} [Finite G] [LinearOrder G] [DecidableEq C] [Fintype C] [Fintype V]
  [Fintype s] [DecidableEq s] {cube : V → C} {ψ ψb : V × s → G} [Ring A] [Algebra ℂ A]

/-- **Reduction of the extraction in the evaluated interaction** ([NL1, proof of
prop:rg-step-density-identity]; owed instance: AUDIT-2 NLM1 Prop 3.3): with
`I[m, 𝓔] = ev (-m ⟨ψ̄, ψ⟩ + ∑_X 𝓔(X))` for an evaluation homomorphism `ev`,
`I[m, 𝓔] = -ε_v ℓ³ + I[m + m(𝓔), R𝓔]`, when every cube has the vacuum counterterm `ε_v` and the
mass counterterm `m(𝓔) 1`. -/
theorem map_neg_smul_diagBilin_add_sum_eq {Pol 𝒮 : Finset (Finset C)} (h𝒮 : 𝒮 ⊆ Pol) (ν : ℝ)
    (σ : Finset C → V → ℂ) (E₀ F : Finset C → ExteriorAlgebra ℂ (G → ℂ)) {εv m₀ : ℂ}
    (hεv : ∀ q, vacuumCounterterm cube 𝒮 ν E₀ q = εv)
    (hm : ∀ q, massCounterterm cube ψ ψb 𝒮 ν σ E₀ q = m₀ • 1)
    (ev : ExteriorAlgebra ℂ (G → ℂ) →ₐ[ℂ] A) (m : ℂ) :
    ev (-(m • diagBilin cube ψ ψb ν 1 univ) + ∑ X ∈ Pol, F X) =
      -(εv * (ν * Fintype.card V : ℝ)) • 1 +
        ev (-((m + m₀) • diagBilin cube ψ ψb ν 1 univ) +
          ∑ X ∈ Pol, remainder cube ψ ψb 𝒮 ν σ E₀ X (F X)) := by
  rw [sum_eq_sub_add_sum_remainder h𝒮 ν σ E₀ F hεv hm]
  simp only [map_add, map_neg, map_sub, map_smul, map_one, add_smul]
  abel

variable (cube ψ ψb) in
/-- **The local interaction terms** `I(X)` of `I_k^x[m, 𝓔]` ([NL1, §5.2], the inputs of `G₄`,
`G₅`): the activity `𝓔(X)` and, on a single cube `□`, the mass form `-m ⟨ψ̄, ψ⟩_□`. -/
def localInteraction (ν : ℝ) (m : ℂ) (F : Finset C → ExteriorAlgebra ℂ (G → ℂ))
    (X : Finset C) : ExteriorAlgebra ℂ (G → ℂ) :=
  F X - if X.card = 1 then m • diagBilin cube ψ ψb ν 1 X else 0

omit [Finite G] [DecidableEq s] in
/-- The diagonal bilinear over all cubes is the sum of those over the single cubes. -/
theorem diagBilin_univ_eq_sum (ν : ℝ) (A : Matrix s s ℂ) :
    diagBilin cube ψ ψb ν A univ = ∑ c, diagBilin cube ψ ψb ν A {c} := by
  classical
  simp only [diagBilin_eq_sum_siteBilin, sitesOver, mem_univ, mem_singleton]
  rw [filter_true_of_mem fun _ _ ↦ trivial]
  exact (sum_fiberwise univ cube _).symm

omit [Finite G] in
/-- **The local interaction terms sum to the interaction** `I[m, 𝓔] = -m ⟨ψ̄, ψ⟩ + ∑_X 𝓔(X)`
when every single cube is a polymer. -/
theorem sum_localInteraction {Pol : Finset (Finset C)} (hPol : ∀ c, {c} ∈ Pol) (ν : ℝ) (m : ℂ)
    (F : Finset C → ExteriorAlgebra ℂ (G → ℂ)) :
    ∑ X ∈ Pol, localInteraction cube ψ ψb ν m F X =
      -(m • diagBilin cube ψ ψb ν 1 univ) + ∑ X ∈ Pol, F X := by
  classical
  have hfil : Pol.filter (fun X ↦ X.card = 1) = univ.image fun c : C ↦ ({c} : Finset C) := by
    ext X
    simp only [mem_filter, mem_image, mem_univ, true_and, card_eq_one]
    constructor
    · rintro ⟨-, c, rfl⟩
      exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨hPol c, c, rfl⟩
  have hm : ∑ X ∈ Pol, (if X.card = 1 then m • diagBilin cube ψ ψb ν 1 X else 0) =
      m • diagBilin cube ψ ψb ν 1 univ := by
    rw [← sum_filter, hfil, sum_image fun c _ c' _ h ↦ singleton_injective h,
      diagBilin_univ_eq_sum, smul_sum]
  simp only [localInteraction, sum_sub_distrib, hm]
  abel

omit [Fintype C] in
open ExteriorAlgebra in
/-- **The bound on the local interaction terms** (an input of NLM1 Proposition 5.4; the concrete
instance is `weightedCoeffNorm_localInteraction_le_secondInput`): with the ordinary
generators of weight `h`, `‖I(X)‖_w ≤ ‖𝓔(X)‖_w`, plus `|m| Vol(□) h² |s|` on a single cube. -/
theorem weightedCoeffNorm_localInteraction_le [Fintype G] {w : G → ℝ} (hw : 0 ≤ w) {h : ℝ}
    (hψw : ∀ a, w (ψ a) = h) (hψbw : ∀ a, w (ψb a) = h) {ν : ℝ} (hν : 0 ≤ ν) (m : ℂ)
    (F : Finset C → ExteriorAlgebra ℂ (G → ℂ)) (X : Finset C) :
    weightedCoeffNorm (Pi.basisFun ℂ G) w (localInteraction cube ψ ψb ν m F X) ≤
      weightedCoeffNorm (Pi.basisFun ℂ G) w (F X) +
        if X.card = 1 then ‖m‖ * (polymerVolume cube ν X * h ^ 2 * Fintype.card s) else 0 := by
  rw [localInteraction, sub_eq_add_neg]
  refine (weightedCoeffNorm_add_le hw _ _).trans (add_le_add le_rfl ?_)
  rw [weightedCoeffNorm_neg]
  split_ifs
  · refine (weightedCoeffNorm_smul_le hw _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (weightedCoeffNorm_diagBilin_le hw hψw hψbw hν 1 X).trans (le_of_eq ?_)
    congr 1
    simp only [Matrix.one_apply, apply_ite norm, norm_one, norm_zero, sum_ite_eq, mem_univ,
      ite_true, sum_const, card_univ, nsmul_eq_mul, mul_one]
  · rw [weightedCoeffNorm_zero]

end Extraction

end AbelianGauge
