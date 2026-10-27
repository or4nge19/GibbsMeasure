/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ProbePlacement
public import GibbsMeasure.Model.ChamberDirac.FreeResponse
public import GibbsMeasure.Model.ChamberDirac.Gauge

/-!
# Reflection placement of the free chamber response

This file proves the placement statement in [PR1] §5.1 directly from the native chamber
reflection covariance. The oriented pullback of a real link cochain exponentiates to the reflected
`U(1)` link field. For doubled spin, the chamber determinant is real, so the conjugation supplied
by reflection covariance disappears. The determinant ratio and all its response coefficients are
therefore unchanged.

## References

* [PR1] *Positive probes and free response*, §5.1, lines 1352--1380.
-/

@[expose] public section

noncomputable section

open Matrix CubicalCochain CubicalCell

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {s : Type*} [DecidableEq s] [Fintype s]
  (p : (Fin (n + 1) → ℤ) →+ X)

/-- The oriented pullback of a real link cochain by a lattice reflection. -/
def reflectRealLinkField
    (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1))
    (B : CubicalCell X (Fin (n + 1)) 1 → ℝ) :
    CubicalCell X (Fin (n + 1)) 1 → ℝ :=
  fun b ↦ (orientation (R := ℤ) θ.dirs θ.sign (b.dirs : Finset (Fin (n + 1))) : ℝ) *
    B (θ.cellMap b)

omit [DecidableEq X] [Fintype X] in
/-- Exponentiation commutes with the oriented pullback of a real link cochain. -/
theorem reflectLinkField_exp (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1))
    (B : CubicalCell X (Fin (n + 1)) 1 → ℝ) (t : ℝ) :
    reflectLinkField θ (fun b ↦ Circle.exp (t * B b)) =
      fun b ↦ Circle.exp (t * reflectRealLinkField p θ B b) := by
  funext b
  rw [reflectLinkField, reflectRealLinkField]
  rcases θ.orientation_eq_one_or (b.dirs : Finset (Fin (n + 1))) with h | h
  · rw [h]
    simp
  · rw [h]
    simp only [Int.cast_neg, Int.cast_one, neg_mul, _root_.zpow_neg_one]
    convert (Circle.exp_neg (t * B (θ.cellMap b))).symm using 1 <;> ring

/-- The abstract real pullback is exactly the reflected probe source constructed from the
reflected smooth two-form. -/
theorem reflectRealLinkField_probeSource (η : ℝ)
    (β : Fin 3 → Fin 3 → AbelianGauge.ProbeSpace → ℝ) (μ : Fin 3) (a : ℤ) :
    reflectRealLinkField (AddMonoidHom.id (Fin 3 → ℤ))
        (LatticeReflection.coordinatePlane μ a) (AbelianGauge.probeSource η β) =
      AbelianGauge.probeSource η (AbelianGauge.reflectForm μ (η * a) β) := by
  rw [AbelianGauge.probeSource_reflectForm]
  funext c
  rw [reflectRealLinkField, (LatticeReflection.coordinatePlane μ a).pullback_eq]
  congr 1
  exact (LatticeReflection.coordinatePlane μ a).intCast_orientation _

/-! ### Translations -/

/-- **Translation placement of the free determinant ratio.** If the background character is
translation invariant, translating the real probe cochain leaves `N₀` unchanged for every
complex source strength. -/
theorem chamberFreeRatio_translate
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (a : X)
    (hτ : (fun c : CubicalCell X (Fin (n + 1)) 1 ↦
      τ ⟨c.site + a, c.dirs⟩) = τ)
    (B : CubicalCell X (Fin (n + 1)) 1 → ℝ) :
    chamberFreeRatio p γ w ρ M τ (fun c ↦ B ⟨c.site + a, c.dirs⟩) =
      chamberFreeRatio p γ w ρ M τ B := by
  apply Complex.eq_of_forall_ofReal_eq
    (differentiable_chamberFreeRatio p γ w ρ M τ _)
    (differentiable_chamberFreeRatio p γ w ρ M τ B)
  intro t
  rw [chamberFreeRatio_ofReal, chamberFreeRatio_ofReal]
  congr 1
  have hu : (fun c : CubicalCell X (Fin (n + 1)) 1 ↦
      (τ * fun b ↦ Circle.exp (t * B b)) ⟨c.site + a, c.dirs⟩) =
      τ * fun b ↦ Circle.exp (t * B ⟨b.site + a, b.dirs⟩) := by
    funext c
    have hc := congrFun hτ c
    simpa only [Pi.mul_apply] using congrArg
      (fun z : Circle ↦ z * Circle.exp (t * B ⟨c.site + a, c.dirs⟩)) hc
  rw [← hu]
  exact det_chamberDirac_translate p γ w ρ M _ a

/-- The second logarithmic response is unchanged by a translated placement. -/
theorem secondChamberResponse_translate
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (a : X)
    (hτ : (fun c : CubicalCell X (Fin (n + 1)) 1 ↦
      τ ⟨c.site + a, c.dirs⟩) = τ)
    (B : CubicalCell X (Fin (n + 1)) 1 → ℝ) :
    secondChamberResponse p γ w ρ M τ (fun c ↦ B ⟨c.site + a, c.dirs⟩) =
      secondChamberResponse p γ w ρ M τ B := by
  rw [secondChamberResponse, secondChamberResponse,
    chamberFreeRatio_translate p γ w ρ M τ a hτ B]

/-! ### Reflections -/

/-- A lattice reflection preserves the doubled-spin chamber determinant. -/
theorem det_chamberDirac_reflectLinkField_fromBlocks_neg
    {σ : Fin (n + 1) → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0)
    (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1))
    {m : Fin (n + 1) → ℤ} (hm : m ⬝ᵥ m ∣ 2)
    (hθ : θ.signedPerm = SignedPerm.reflection m hm)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    det (chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
      (reflectLinkField θ u)) =
      det (chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M u) := by
  rw [det_chamberDirac_reflectLinkField p
    (fun μ ↦ (hσ μ).fromBlocks (by simp) (hσ μ).neg) (fromBlocks_neg_anticomm hσσ)
    θ hm hθ w ρ M u]
  rw [det_chamberDirac_fromBlocks_neg_eq_normSq p w ρ M u hσ]
  simp

/-- **Reflection placement of the free determinant ratio.** If the background character is
reflection invariant, replacing the real probe cochain by its oriented pullback leaves `N₀`
unchanged for every complex source strength. -/
theorem chamberFreeRatio_reflectRealLinkField
    {σ : Fin (n + 1) → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0)
    (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1))
    {m : Fin (n + 1) → ℤ} (hm : m ⬝ᵥ m ∣ 2)
    (hθ : θ.signedPerm = SignedPerm.reflection m hm)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (hτ : reflectLinkField θ τ = τ)
    (B : CubicalCell X (Fin (n + 1)) 1 → ℝ) :
    chamberFreeRatio p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ
        (reflectRealLinkField p θ B) =
      chamberFreeRatio p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ B := by
  apply Complex.eq_of_forall_ofReal_eq
    (differentiable_chamberFreeRatio p _ w ρ M τ (reflectRealLinkField p θ B))
    (differentiable_chamberFreeRatio p _ w ρ M τ B)
  intro t
  rw [chamberFreeRatio_ofReal, chamberFreeRatio_ofReal]
  congr 1
  have hu : reflectLinkField θ (τ * fun b ↦ Circle.exp (t * B b)) =
      τ * fun b ↦ Circle.exp (t * reflectRealLinkField p θ B b) := by
    rw [reflectLinkField_mul, hτ, reflectLinkField_exp]
  rw [← hu]
  exact det_chamberDirac_reflectLinkField_fromBlocks_neg p hσ hσσ θ hm hθ w ρ M _

/-- The second logarithmic response is unchanged by a reflected placement. -/
theorem secondChamberResponse_reflectRealLinkField
    {σ : Fin (n + 1) → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0)
    (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1))
    {m : Fin (n + 1) → ℤ} (hm : m ⬝ᵥ m ∣ 2)
    (hθ : θ.signedPerm = SignedPerm.reflection m hm)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (hτ : reflectLinkField θ τ = τ)
    (B : CubicalCell X (Fin (n + 1)) 1 → ℝ) :
    secondChamberResponse p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ
        (reflectRealLinkField p θ B) =
      secondChamberResponse p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ B := by
  rw [secondChamberResponse, secondChamberResponse,
    chamberFreeRatio_reflectRealLinkField p hσ hσσ θ hm hθ w ρ M τ hτ B]

end AffineSignedPerm
