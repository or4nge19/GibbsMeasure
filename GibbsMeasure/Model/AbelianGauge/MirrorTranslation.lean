/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.FunctionalGauge

/-!
# Relabelings of the chamber sites and the Grassmann reflection

A bijection `P` of the chamber sites relabels the chamber generators (`siteRelabel P`,
`ψ_α(y) ↦ ψ_α(P y)`, `ψ̄_α(y) ↦ ψ̄_α(P y)`). The Grassmann reflection of a split mirror
(`ChamberSplit.reflect`, [LP1] `eq:reg-grassmann-reflection`) conjugates a relabeling to the
relabeling by the reflected bijection:

  `Θ (P (Θ ξ)) = (θ P θ) ξ`

(`ChamberSplit.reflect_map_siteRelabel_reflect`), since `J` is Hermitian with `J² = 1`; in
particular `Θ² = 1` (`ChamberSplit.reflect_reflect`). For the translation of the chamber sites by a
vector along the normal of the mirror this is the relation `Θ T Θ = T⁻¹` of the chessboard
estimate (`MeasureTheory.GibbsMeasure.norm_pow_prod_le_prod_slabFold`).

## Main definitions

* `AffineSignedPerm.siteRelabel P`: the relabeling of the chamber generators.

## Main results

* `AffineSignedPerm.grassmannReflection_siteRelabel_grassmannReflection`: on the generators.
* `AffineSignedPerm.ChamberSplit.reflect_map_siteRelabel_reflect`,
  `AffineSignedPerm.ChamberSplit.reflect_reflect`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §3.1: `eq:reg-grassmann-reflection` and the action of the wall group on even integrands.
-/

@[expose] public section

noncomputable section

open Matrix ExteriorAlgebra

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [DecidableEq X] [Fintype X] {s : Type*} [DecidableEq s] [Fintype s]

/-- **The relabeling of the chamber generators** by a bijection `P` of the chamber sites:
`ψ_α(y) ↦ ψ_α(P y)`, `ψ̄_α(y) ↦ ψ̄_α(P y)`. -/
def siteRelabel (P : X × SignedPerm (Fin (n + 1)) ≃ X × SignedPerm (Fin (n + 1))) :
    (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
  (relabel (P.prodCongr (Equiv.refl s))).toLinearMap

omit [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s] in
theorem siteRelabel_apply (P : X × SignedPerm (Fin (n + 1)) ≃ X × SignedPerm (Fin (n + 1)))
    (v : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)
    (a : (X × SignedPerm (Fin (n + 1))) × s) (c : Fin 2) :
    siteRelabel P v (toLex (a, c)) = v (toLex ((P.symm a.1, a.2), c)) := by
  simp [siteRelabel, relabel_apply]
  rfl

omit [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s] in
/-- **Relabelings compose.** -/
theorem siteRelabel_comp (P Q : X × SignedPerm (Fin (n + 1)) ≃ X × SignedPerm (Fin (n + 1))) :
    siteRelabel (s := s) P ∘ₗ siteRelabel Q = siteRelabel (Q.trans P) := by
  refine LinearMap.ext fun v ↦ ?_
  ext q
  obtain ⟨⟨a, c⟩, rfl⟩ := toLex.surjective q
  simp [siteRelabel_apply]

omit [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s] in
theorem siteRelabel_refl : siteRelabel (s := s) (Equiv.refl (X × SignedPerm (Fin (n + 1)))) =
    LinearMap.id := by
  refine LinearMap.ext fun v ↦ ?_
  ext q
  obtain ⟨⟨a, c⟩, rfl⟩ := toLex.surjective q
  simp [siteRelabel_apply]

variable {θ : X × SignedPerm (Fin (n + 1)) ≃ X × SignedPerm (Fin (n + 1))} {J : Matrix s s ℂ}

/-- **The Grassmann reflection conjugates a relabeling to the reflected relabeling**, on the
generators: for an involution `θ` and a Hermitian `J` with `J² = 1`,
`Θ₀ (P (Θ₀ v)) = (θ P θ) v`. -/
theorem grassmannReflection_siteRelabel_grassmannReflection (hθ : Function.Involutive θ)
    (hJ : Jᴴ = J) (hJJ : J * J = 1)
    (P : X × SignedPerm (Fin (n + 1)) ≃ X × SignedPerm (Fin (n + 1)))
    (v : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :
    grassmannReflection θ J (siteRelabel P (grassmannReflection θ J v)) =
      siteRelabel ((θ.trans P).trans θ) v := by
  ext q
  obtain ⟨⟨a, c⟩, rfl⟩ := toLex.surjective q
  have hJc (α β : s) : star (J α β) = J β α := by
    have := congrFun (congrFun hJ β) α
    rwa [conjTranspose_apply] at this
  have hθs (y : X × SignedPerm (Fin (n + 1))) : θ.symm y = θ y := by
    rw [Equiv.symm_apply_eq, hθ]
  have hsum (V : s → ℂ) (γ' : s) :
      ∑ α, (∑ β, V β * star (J α β)) * J α γ' = V γ' := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hJc]
    have h (β : s) : ∑ α, J β α * J α γ' = (J * J) β γ' := (mul_apply).symm
    simp only [h, hJJ, one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hsum' (V : s → ℂ) (γ' : s) :
      ∑ α, (∑ β, V β * star (J β α)) * J γ' α = V γ' := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hJc]
    have h (β : s) : ∑ α, J α β * J γ' α = (J * J) γ' β := by
      rw [mul_apply]; exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
    simp only [h, hJJ, one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  fin_cases c
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [grassmannReflection_apply_zero hθ]
    simp only [siteRelabel_apply, grassmannReflection_apply_one hθ, Equiv.symm_trans_apply,
      hθs, star_neg, star_sum, star_mul', star_star, neg_mul, Finset.sum_neg_distrib, neg_neg]
    exact hsum _ _
  · simp only [Fin.mk_one, Fin.isValue]
    rw [grassmannReflection_apply_one hθ]
    simp only [siteRelabel_apply, grassmannReflection_apply_zero hθ, Equiv.symm_trans_apply,
      hθs, star_neg, star_sum, star_mul', star_star, neg_mul, Finset.sum_neg_distrib, neg_neg]
    exact hsum' _ _

/-- **The algebra form**: `Θ₀ (P (Θ₀ ξ)) = (θ P θ) ξ` on the Grassmann algebra. -/
theorem mapSemilinear_grassmannReflection_map_siteRelabel (hθ : Function.Involutive θ)
    (hJ : Jᴴ = J) (hJJ : J * J = 1)
    (P : X × SignedPerm (Fin (n + 1)) ≃ X × SignedPerm (Fin (n + 1)))
    (x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    mapSemilinear (grassmannReflection θ J) (map (siteRelabel P)
        (mapSemilinear (grassmannReflection θ J) x)) =
      map (siteRelabel ((θ.trans P).trans θ)) x := by
  have h : (mapSemilinear (grassmannReflection θ J)).comp ((map (siteRelabel P)).toRingHom.comp
      (mapSemilinear (grassmannReflection θ J))) =
      (map (siteRelabel (s := s) ((θ.trans P).trans θ))).toRingHom := by
    apply ringHom_ext
    · intro r
      simp
    · intro m
      simp [grassmannReflection_siteRelabel_grassmannReflection hθ hJ hJJ]
  exact RingHom.congr_fun h x

namespace ChamberSplit

variable [AddCommGroup X] {p : (Fin (n + 1) → ℤ) →+ X} (S : ChamberSplit p)
  (γ : Fin (n + 1) → Matrix s s ℂ)

/-- The reflection of the chamber sites, as a permutation. -/
def chamberReflectPerm : Equiv.Perm (X × SignedPerm (Fin (n + 1))) :=
  Function.Involutive.toPerm _ (chamberReflect_involutive S.refl)

omit [DecidableEq X] [Fintype X] in
@[simp]
theorem chamberReflectPerm_apply (x : X × SignedPerm (Fin (n + 1))) :
    S.chamberReflectPerm x = chamberReflect S.refl x :=
  rfl

variable {γ}

/-- **The Grassmann reflection conjugates a relabeling to the reflected relabeling**:
`Θ (P (Θ ξ)) = (θ P θ) ξ`. -/
theorem reflect_map_siteRelabel_reflect (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (P : X × SignedPerm (Fin (n + 1)) ≃ X × SignedPerm (Fin (n + 1)))
    (x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    S.reflect γ (map (siteRelabel P) (S.reflect γ x)) =
      map (siteRelabel ((S.chamberReflectPerm.trans P).trans S.chamberReflectPerm)) x := by
  have hJ : (S.spinRefl γ)ᴴ = S.spinRefl γ := (spinMatrix_isHermitian hγ _).eq
  have hJJ : S.spinRefl γ * S.spinRefl γ = 1 :=
    spinMatrix_mul_self_of_dotProduct hγγ S.unitNormal_dotProduct_self
  rw [reflect, reflect, map_reverse, mapSemilinear_reverse, CliffordAlgebra.reverse_reverse]
  exact mapSemilinear_grassmannReflection_map_siteRelabel (θ := S.chamberReflectPerm)
    (chamberReflect_involutive S.refl) hJ hJJ P x

/-- **The Grassmann reflection is an involution.** -/
theorem reflect_reflect (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    S.reflect γ (S.reflect γ x) = x := by
  have h := S.reflect_map_siteRelabel_reflect hγ hγγ (Equiv.refl _) x
  rw [siteRelabel_refl, ExteriorAlgebra.map_id, AlgHom.id_apply] at h
  rw [h, show (S.chamberReflectPerm.trans (Equiv.refl _)).trans S.chamberReflectPerm =
    Equiv.refl _ from Equiv.ext fun y ↦ chamberReflect_chamberReflect _ _, siteRelabel_refl,
    ExteriorAlgebra.map_id, AlgHom.id_apply]

end ChamberSplit

end AffineSignedPerm
