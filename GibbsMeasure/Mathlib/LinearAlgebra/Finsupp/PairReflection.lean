/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Spin reflections of finitely supported paired fields

`Finsupp.pairReflection` is the semilinear reflection of spinor and conjugate-spinor
fields with arbitrary site type and finite spin space, over a commutative star ring.
It uses the original finitely supported module. No finite-site assumption is needed.
This file proves its involution, anticommutation and naturality under site maps.
-/

@[expose] public section

noncomputable section

open Matrix

namespace Finsupp

variable {R X s : Type*} [CommRing R] [StarRing R] [Fintype s]

/-- The conjugate-linear spin reflection of finitely supported paired fields.
The two field components transform by the spin matrix and its transpose. -/
def pairReflection
    (θ : X → X) (J : Matrix s s R) :
    ((X × s) ×ₗ Fin 2 →₀ R) →ₛₗ[starRingEnd R] ((X × s) ×ₗ Fin 2 →₀ R) :=
  Finsupp.lsum R fun g ↦
    (LinearMap.toSpanSingleton R _
      (if (ofLex g).2 = 0 then
        -∑ β, J β (ofLex g).1.2 • Finsupp.single (toLex ((θ (ofLex g).1.1, β), 1)) 1
      else
        -∑ β, J (ofLex g).1.2 β • Finsupp.single (toLex ((θ (ofLex g).1.1, β), 0)) 1)).comp
      (starLinearEquiv R).toLinearMap

/-- An unbarred generator becomes the reflected barred spin combination. -/
theorem pairReflection_single_zero
    (θ : X → X) (J : Matrix s s R)
    (a : X) (α : s) :
    pairReflection θ J (Finsupp.single (toLex ((a, α), 0)) 1) =
      -∑ β, J β α • Finsupp.single (toLex ((θ a, β), 1)) 1 := by
  simp [pairReflection, Finsupp.lsum_single]

/-- A barred generator becomes the reflected unbarred spin combination. -/
theorem pairReflection_single_one
    (θ : X → X) (J : Matrix s s R)
    (a : X) (α : s) :
    pairReflection θ J (Finsupp.single (toLex ((a, α), 1)) 1) =
      -∑ β, J α β • Finsupp.single (toLex ((θ a, β), 0)) 1 := by
  simp [pairReflection, Finsupp.lsum_single]

variable [DecidableEq s]

/-- An involutive site map and a Hermitian involutive spin matrix give an involution. -/
theorem pairReflection_involutive
    {θ : X → X}
    (hθ : Function.Involutive θ) {J : Matrix s s R} (hJ : Jᴴ = J)
    (hJJ : J * J = 1) : Function.Involutive (pairReflection θ J) := by
  have hc (α β : s) : star (J α β) = J β α := by
    have h := congrFun (congrFun hJ β) α
    simpa only [conjTranspose_apply] using h
  have key (a : X) (α : s) (g : Fin 2) :
      pairReflection θ J
        (pairReflection θ J (Finsupp.single (toLex ((a, α), g)) 1)) =
          Finsupp.single (toLex ((a, α), g)) 1 := by
    fin_cases g
    · change pairReflection θ J
        (pairReflection θ J (Finsupp.single (toLex ((a, α), 0)) 1)) = _
      rw [pairReflection_single_zero]
      simp only [map_neg, map_sum, map_smulₛₗ, pairReflection_single_one,
        starRingEnd_apply, hc, smul_neg, Finset.smul_sum, smul_smul,
        Finset.sum_neg_distrib, neg_neg]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← Matrix.mul_apply, hJJ]
      simp [Matrix.one_apply, hθ a]
    · change pairReflection θ J
        (pairReflection θ J (Finsupp.single (toLex ((a, α), 1)) 1)) = _
      rw [pairReflection_single_one]
      simp only [map_neg, map_sum, map_smulₛₗ, pairReflection_single_zero,
        starRingEnd_apply, hc, smul_neg, Finset.smul_sum, smul_smul,
        Finset.sum_neg_distrib, neg_neg]
      rw [Finset.sum_comm]
      simp only [mul_comm, ← Finset.sum_smul, ← Matrix.mul_apply, hJJ]
      simp [Matrix.one_apply, hθ a]
  intro v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single g c =>
    have hs : Finsupp.single g c = c • Finsupp.single g 1 := by simp
    rw [hs, map_smulₛₗ, map_smulₛₗ]
    simp only [starRingEnd_apply, star_star]
    obtain ⟨⟨⟨a, α⟩, b⟩, rfl⟩ := toLex.surjective g
    rw [key]

omit [DecidableEq s] in
/-- Commuting site maps with anticommuting Hermitian spin matrices anticommute on fields. -/
theorem pairReflection_anticommute {θ θ' : X → X}
    (hcomm : ∀ a, θ (θ' a) = θ' (θ a)) {J J' : Matrix s s R}
    (hJ : Jᴴ = J) (hJ' : J'ᴴ = J') (hJJ' : J * J' = -(J' * J))
    (v : (X × s) ×ₗ Fin 2 →₀ R) :
    pairReflection θ J (pairReflection θ' J' v) =
      -pairReflection θ' J' (pairReflection θ J v) := by
  have hc (K : Matrix s s R) (hK : Kᴴ = K) (α β : s) : star (K α β) = K β α := by
    have h := congrFun (congrFun hK β) α
    simpa only [conjTranspose_apply] using h
  have hJ'J : J' * J = -(J * J') := by rw [hJJ', neg_neg]
  have hcoeff (α β : s) :
      (∑ γ, J' γ α * J β γ) = -(∑ γ, J γ α * J' β γ) := by
    have h := congrFun (congrFun hJJ' β) α
    simpa only [Matrix.mul_apply, Matrix.neg_apply, mul_comm] using h
  have key (a : X) (α : s) (g : Fin 2) :
      pairReflection θ J
        (pairReflection θ' J' (Finsupp.single (toLex ((a, α), g)) 1)) =
      -pairReflection θ' J'
        (pairReflection θ J (Finsupp.single (toLex ((a, α), g)) 1)) := by
    fin_cases g
    · change pairReflection θ J
        (pairReflection θ' J' (Finsupp.single (toLex ((a, α), 0)) 1)) =
          -pairReflection θ' J'
            (pairReflection θ J (Finsupp.single (toLex ((a, α), 0)) 1))
      rw [pairReflection_single_zero, pairReflection_single_zero]
      simp only [map_neg, map_sum, map_smulₛₗ, pairReflection_single_one,
        starRingEnd_apply, hc J hJ, hc J' hJ', smul_neg, Finset.smul_sum, smul_smul,
        Finset.sum_neg_distrib, neg_neg]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← Matrix.mul_apply, hcomm, hJ'J,
        Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib]
    · change pairReflection θ J
        (pairReflection θ' J' (Finsupp.single (toLex ((a, α), 1)) 1)) =
          -pairReflection θ' J'
            (pairReflection θ J (Finsupp.single (toLex ((a, α), 1)) 1))
      rw [pairReflection_single_one, pairReflection_single_one]
      simp only [map_neg, map_sum, map_smulₛₗ, pairReflection_single_zero,
        starRingEnd_apply, hc J hJ, hc J' hJ', smul_neg, Finset.smul_sum, smul_smul,
        Finset.sum_neg_distrib, neg_neg]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, hcomm, hcoeff, neg_smul, Finset.sum_neg_distrib]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw, neg_add]
  | single g c =>
    have hs : Finsupp.single g c = c • Finsupp.single g 1 := by simp
    rw [hs]
    simp only [map_smulₛₗ, starRingEnd_apply, star_star]
    obtain ⟨⟨⟨a, α⟩, b⟩, rfl⟩ := toLex.surjective g
    rw [key, smul_neg]


omit [DecidableEq s] in
/-- Reflection commutes with every intertwining site map, including noninjective quotients. -/
theorem lmapDomain_pairReflection {Y : Type*} (p : X → Y) {θ : X → X} {θ' : Y → Y}
    (hθ : ∀ a, p (θ a) = θ' (p a)) (J : Matrix s s R)
    (v : (X × s) ×ₗ Fin 2 →₀ R) :
    Finsupp.lmapDomain R R (fun g : (X × s) ×ₗ Fin 2 ↦
        toLex ((p (ofLex g).1.1, (ofLex g).1.2), (ofLex g).2)) (pairReflection θ J v) =
      pairReflection θ' J (Finsupp.lmapDomain R R
        (fun g : (X × s) ×ₗ Fin 2 ↦
          toLex ((p (ofLex g).1.1, (ofLex g).1.2), (ofLex g).2)) v) := by
  let f : (X × s) ×ₗ Fin 2 → (Y × s) ×ₗ Fin 2 := fun g ↦
    toLex ((p (ofLex g).1.1, (ofLex g).1.2), (ofLex g).2)
  change Finsupp.lmapDomain R R f (pairReflection θ J v) =
    pairReflection θ' J (Finsupp.lmapDomain R R f v)
  have hs (g : (X × s) ×ₗ Fin 2) :
      Finsupp.lmapDomain R R f (Finsupp.single g 1) = Finsupp.single (f g) 1 := by simp
  have key (a : X) (α : s) (g : Fin 2) :
      Finsupp.lmapDomain R R f
        (pairReflection θ J (Finsupp.single (toLex ((a, α), g)) 1)) =
      pairReflection θ' J
        (Finsupp.single (toLex ((p a, α), g)) 1) := by
    fin_cases g
    · change Finsupp.lmapDomain R R f
        (pairReflection θ J (Finsupp.single (toLex ((a, α), 0)) 1)) =
        pairReflection θ' J (Finsupp.single (toLex ((p a, α), 0)) 1)
      simp only [pairReflection_single_zero, map_neg, map_sum, map_smul, hs,
        f, ofLex_toLex, hθ]
    · change Finsupp.lmapDomain R R f
        (pairReflection θ J (Finsupp.single (toLex ((a, α), 1)) 1)) =
        pairReflection θ' J (Finsupp.single (toLex ((p a, α), 1)) 1)
      simp only [pairReflection_single_one, map_neg, map_sum, map_smul, hs,
        f, ofLex_toLex, hθ]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single g c =>
    have hc : Finsupp.single g c = c • Finsupp.single g 1 := by simp
    rw [hc]
    simp only [map_smulₛₗ, hs]
    obtain ⟨⟨⟨a, α⟩, b⟩, rfl⟩ := toLex.surjective g
    exact congrArg (star c • ·) (key a α b)

end Finsupp
