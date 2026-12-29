/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFiniteActivity
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffRestrict

/-!
# The level-zero finite activity has no scalar part

QED3.tex 31a47c5 eq:rgnl-finite-activity (l.11563–11579) at `k = 0`: every term of
`F(Y) = Loc(G_{≤3}^W + G₄ + G₅)(Y)` carries generators. The first vertex is a sum of products of
two generators (eq:rg-step-first-vertex, l.10998–11007); the substitutions and the shift
`ψ^# ↦ ψ^# + W_0^# ψ`, `ψ̄^# ↦ ψ̄^# + W̄_0^# ψ̄` are algebra maps of generator substitutions and
preserve the augmentation; `G₅ = shift(I) - I` cancels on scalars. So the augmentation (the
constant coefficient, `algebraMapInv`) of `F(Y)` is `0`, at every datum.

* `AffineSignedPerm.algebraMapInv_firstVertex`: the first vertex has no scalar part.
* `AbelianGauge.algebraMapInv_finiteActivity`: the localized fluctuation activity has no scalar
  part when the first families have none and the substitutions and shifts preserve the
  augmentation (generic).
* `AbelianGauge.algebraMapInv_levelZeroFiniteActivity`: the level-zero instance, every datum.

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra

namespace AffineSignedPerm

open AbelianGauge.Extraction

/-- **The first vertex has no scalar part** (eq:rg-step-first-vertex, QED3.tex 31a47c5
l.10998–11007): it is a combination of products `ψ̄ (ψ + χ)` and `(ψ̄ + χ̄) ψ` of generators, so its
augmentation is `0`. -/
theorem algebraMapInv_firstVertex {n : ℕ} {X : Type*} [AddCommGroup X] {s : Type*}
    [DecidableEq s] (p : (Fin (n + 1) → ℤ) →+ X) [Fintype s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {G : Type*} [LinearOrder G]
    (ψ ψb χ χb : (X × SignedPerm (Fin (n + 1))) × s → G) (ν : ℂ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (S : Finset (X × SignedPerm (Fin (n + 1)))) :
    algebraMapInv (firstVertex p γ w ρ ψ ψb χ χb ν z S) = 0 := by
  simp [firstVertex, algebraMapInv]

end AffineSignedPerm

namespace AbelianGauge

open Localization

/-- **The localized fluctuation activity has no scalar part** ([NL1, eq:rgnl-finite-activity]):
if the first families `Gᵢ` have no scalar part and the substitutions `sub_Y` and the shifts preserve
the augmentation, then `algebraMapInv (F(Y)) = 0` — the localization commutes with the
augmentation (`map_localize`), `algebraMapInv (shift (E₃ X)) = algebraMapInv (E₃ X) = 0`, and
`algebraMapInv (shift (I X) - I X) = 0`. -/
theorem algebraMapInv_finiteActivity {B ι ι₂ T V : Type*} [DecidableEq B] [Fintype ι]
    [DecidableEq ι] [Fintype ι₂] [DecidableEq ι₂] [Fintype T] [AddCommGroup V] [Module ℂ V]
    (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι) (Y' : Finset B → Finset ι → Finset B)
    (sub : Finset B → ExteriorAlgebra ℂ V →ₗ[ℂ] ExteriorAlgebra ℂ V)
    (G : T → Finset B → (ι → ℂ) → ExteriorAlgebra ℂ V) (𝒴 : Finset (Finset B))
    (P₀₂ : Finset B → Finset ι₂) (Y'₂ : Finset B → Finset ι₂ → Finset B)
    (shift : (ι₂ → ℂ) → ExteriorAlgebra ℂ V →ₗ[ℂ] ExteriorAlgebra ℂ V)
    (I : Finset B → ExteriorAlgebra ℂ V)
    (hsub : ∀ Y x, algebraMapInv (sub Y x) = algebraMapInv x)
    (hshift : ∀ t x, algebraMapInv (shift t x) = algebraMapInv x)
    (hG : ∀ i X t, algebraMapInv (G i X t) = 0) (Y : Finset B) :
    algebraMapInv (finiteActivity 𝒳 P₀ Y' sub G 𝒴 P₀₂ Y'₂ shift I Y) = 0 := by
  have h1 : ∀ X, algebraMapInv (firstActivity 𝒳 P₀ Y' sub G X) = 0 := fun X ↦ by
    simp only [firstActivity, map_sum, hsub, map_localize algebraMapInv, hG]
    simp [localize, interpolate, mixedFwdDiff]
  rw [finiteActivity, map_localize algebraMapInv]
  simp only [secondFamily, map_add, map_sub, hshift, h1, sub_self, add_zero]
  simp [localize, interpolate, mixedFwdDiff]

section LevelZero

open LatticeGauge LatticeGauge.Abelian CubicalCell Parametrix AffineSignedPerm Extraction

variable {N K K' sc : ℕ} [NeZero N] [NeZero K] [NeZero K'] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))
  {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
  (Γ : Matrix s s ℂ) (bL : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
  (q α : ℝ) (L : ℕ)

/-- **The level-zero finite activity has no scalar part** (eq:rgnl-finite-activity, QED3.tex
31a47c5 l.11563–11579 at `k = 0`): for every datum (any mass `m'`, photon field, polymer family,
connection pair and polymer `Y`), `algebraMapInv (F(Y)) = 0`. The first families are the first
vertex on single cubes and `0` (`algebraMapInv_firstVertex`), carried by `map inr`; the
substitution is the identity; the shift is `fluctuationShift`, the algebra map of a generator
substitution (`algebraMapInv_map`); `algebraMapInv_finiteActivity`. -/
theorem algebraMapInv_levelZeroFiniteActivity [LinearOrder (ActivityLeg N sc s)] (m' : ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) :
    algebraMapInv (levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L m' Zf 𝒳 ζ Y) =
      0 := by
  have hG : ∀ (i : Fin 3) X t,
      algebraMapInv (levelZeroFirstFamily (sc := sc) γ w ρ p q Zf i X t) = 0 := by
    intro i X t
    fin_cases i
    · simp [levelZeroFirstFamily, apply_ite, algebraMapInv_firstVertex]
    · simp [levelZeroFirstFamily]
    · simp [levelZeroFirstFamily]
  unfold levelZeroFiniteActivity
  refine algebraMapInv_finiteActivity _ _ _ _ _ _ _ _ _ _ (fun _ _ ↦ rfl) (fun t x ↦ ?_)
    (fun i X t ↦ ?_) Y
  · simp only [AlgHom.toLinearMap_apply, fluctuationShift, algebraMapInv_map]
  · rw [algebraMapInv_map]
    exact hG i X t

end LevelZero

end AbelianGauge
