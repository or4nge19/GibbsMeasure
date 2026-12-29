/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.FunctionalGauge
public import GibbsMeasure.Model.LatticeGauge.LatticeIsometry

/-!
# Relabelings of the chamber sites and the Grassmann reflection

A bijection `P` of the chamber sites relabels the chamber generators (`siteRelabel P`,
`ψ_α(y) ↦ ψ_α(P y)`, `ψ̄_α(y) ↦ ψ̄_α(P y)`). The Grassmann reflection of a mirror with lattice
reflection `θ` and integer normal `m` (`LatticeReflection.grassmannReflect`, [LP1]
`eq:reg-grassmann-reflection`) conjugates a relabeling to the relabeling by the reflected
bijection:

  `Θ (P (Θ ξ)) = (θ P θ) ξ`

(`LatticeReflection.grassmannReflect_map_siteRelabel_grassmannReflect`), since `J` is Hermitian
with `J² = 1`; in particular `Θ² = 1` (`LatticeReflection.grassmannReflect_grassmannReflect`).
For the translation of the chamber sites by a vector along the normal of the mirror this is the
relation `Θ T Θ = T⁻¹` of the chessboard estimate
(`MeasureTheory.GibbsMeasure.norm_pow_prod_le_prod_slabFold`).

## Main definitions

* `AffineSignedPerm.siteRelabel P`: the relabeling of the chamber generators.

## Main results

* `AffineSignedPerm.grassmannReflection_siteRelabel_grassmannReflection`: on the generators.
* `CubicalCochain.LatticeReflection.grassmannReflect_map_siteRelabel_grassmannReflect`,
  `CubicalCochain.LatticeReflection.grassmannReflect_grassmannReflect`.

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
    have h (β : s) : ∑ α, J β α * J α γ' = (J * J) β γ' := (Matrix.mul_apply).symm
    simp only [h, hJJ, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hsum' (V : s → ℂ) (γ' : s) :
      ∑ α, (∑ β, V β * star (J β α)) * J γ' α = V γ' := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hJc]
    have h (β : s) : ∑ α, J α β * J γ' α = (J * J) γ' β := by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
    simp only [h, hJJ, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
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

section Reflection

variable [AddCommGroup X] {p : (Fin (n + 1) → ℤ) →+ X}
  (θ : CubicalCochain.LatticeReflection fun μ ↦ p (Pi.single μ 1)) {m : Fin (n + 1) → ℤ}
  {γ : Fin (n + 1) → Matrix s s ℂ}

/-- The reflection of the chamber sites, as a permutation. -/
def _root_.CubicalCochain.LatticeReflection.chamberReflectPerm :
    Equiv.Perm (X × SignedPerm (Fin (n + 1))) :=
  Function.Involutive.toPerm _ (chamberReflect_involutive θ)

omit [DecidableEq X] [Fintype X] in
@[simp]
theorem _root_.CubicalCochain.LatticeReflection.chamberReflectPerm_apply
    (x : X × SignedPerm (Fin (n + 1))) : θ.chamberReflectPerm x = chamberReflect θ x :=
  rfl

/-- **The Grassmann reflection conjugates a relabeling to the reflected relabeling**:
`Θ (P (Θ ξ)) = (θ P θ) ξ`. -/
theorem _root_.CubicalCochain.LatticeReflection.grassmannReflect_map_siteRelabel_grassmannReflect
    (hm : m ⬝ᵥ m ∣ 2) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (P : X × SignedPerm (Fin (n + 1)) ≃ X × SignedPerm (Fin (n + 1)))
    (x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    θ.grassmannReflect m γ (map (siteRelabel P) (θ.grassmannReflect m γ x)) =
      map (siteRelabel ((θ.chamberReflectPerm.trans P).trans θ.chamberReflectPerm)) x := by
  have hJ : (spinMatrix γ (unitNormal m))ᴴ = spinMatrix γ (unitNormal m) :=
    (spinMatrix_isHermitian hγ _).eq
  have hJJ : spinMatrix γ (unitNormal m) * spinMatrix γ (unitNormal m) = 1 :=
    spinMatrix_mul_self_of_dotProduct hγγ (unitNormal_dotProduct_self hm)
  rw [CubicalCochain.LatticeReflection.grassmannReflect,
    CubicalCochain.LatticeReflection.grassmannReflect, map_reverse, mapSemilinear_reverse,
    CliffordAlgebra.reverse_reverse]
  exact mapSemilinear_grassmannReflection_map_siteRelabel (θ := θ.chamberReflectPerm)
    (chamberReflect_involutive θ) hJ hJJ P x

/-- **The Grassmann reflection is an involution.** -/
theorem _root_.CubicalCochain.LatticeReflection.grassmannReflect_grassmannReflect
    (hm : m ⬝ᵥ m ∣ 2) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    θ.grassmannReflect m γ (θ.grassmannReflect m γ x) = x := by
  have h := θ.grassmannReflect_map_siteRelabel_grassmannReflect hm hγ hγγ (Equiv.refl _) x
  rw [siteRelabel_refl, ExteriorAlgebra.map_id, AlgHom.id_apply] at h
  rw [h, show (θ.chamberReflectPerm.trans (Equiv.refl _)).trans θ.chamberReflectPerm =
    Equiv.refl _ from Equiv.ext fun y ↦ chamberReflect_chamberReflect _ _, siteRelabel_refl,
    ExteriorAlgebra.map_id, AlgHom.id_apply]

end Reflection

/-! ### Translations of the chamber sites -/

section Shift

variable [AddCommGroup X]

/-- **The translation of the chamber sites** by `a`: `(x, r) ↦ (x + a, r)`. -/
def siteShift (a : X) : Equiv.Perm (X × SignedPerm (Fin (n + 1))) :=
  (Equiv.addRight a).prodCongr (Equiv.refl _)

omit [DecidableEq X] [Fintype X] in
@[simp]
theorem siteShift_apply (a : X) (x : X × SignedPerm (Fin (n + 1))) :
    siteShift a x = (x.1 + a, x.2) :=
  rfl

omit [DecidableEq X] [Fintype X] in
theorem siteShift_trans (a b : X) :
    (siteShift (n := n) a).trans (siteShift b) = siteShift (a + b) :=
  Equiv.ext fun x ↦ by simp [add_assoc]

omit [DecidableEq X] [Fintype X] in
theorem siteShift_zero : siteShift (n := n) (0 : X) = Equiv.refl _ :=
  Equiv.ext fun x ↦ by simp

omit [DecidableEq X] [Fintype X] in
/-- **The reflection conjugates a translation to the reflected translation**:
`θ (θ x + p v) = x + p (R v)`. -/
theorem chamberReflect_siteShift_chamberReflect {p : (Fin (n + 1) → ℤ) →+ X}
    (θ : CubicalCochain.LatticeReflection fun μ ↦ p (Pi.single μ 1)) (v : Fin (n + 1) → ℤ)
    (x : X × SignedPerm (Fin (n + 1))) :
    chamberReflect θ (siteShift (p v) (chamberReflect θ x)) =
      siteShift (p (θ.signedPerm • v)) x := by
  obtain ⟨y, r⟩ := x
  simp only [siteShift_apply, chamberReflect, θ.toFun_add, θ.toFun_toFun, ← mul_assoc,
    θ.signedPerm_mul_self, one_mul]

end Shift

end AffineSignedPerm

/-! ### Translations and reflections of the configurations -/

namespace AbelianGauge

open CubicalCochain

variable {n : ℕ} {X : Type*} [AddCommGroup X] {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ} {k : ℕ}

/-- The cells translated by `a`. -/
theorem cellMap_translate (a : X) (c : CubicalCell X (Fin (n + 1)) k) :
    (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a).cellMap c =
      ⟨c.site + a, c.dirs⟩ := by
  refine CubicalCell.ext ?_ ?_
  · simp [LatticeIsometry.cellMap_site]
  · ext1
    rw [LatticeIsometry.coe_cellMap_dirs]
    exact Finset.map_refl

/-- The pullback by a translation: `(τ_a* u)(c) = u(c + a)`. -/
theorem pullback_translate {R : Type*} [CommRing R] (a : X) (u : CubicalCell X (Fin (n + 1)) k → R)
    (c : CubicalCell X (Fin (n + 1)) k) :
    pullback (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a).toFun
      (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a).dirs
      (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a).sign
      (fun μ ↦ p (Pi.single μ 1)) k u c = u ⟨c.site + a, c.dirs⟩ := by
  rw [LatticeIsometry.pullback_eq, cellMap_translate]
  convert one_mul _
  have hd : (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a).dirs = Equiv.refl _ := rfl
  simp only [orientation, hd, Equiv.refl_apply, LatticeIsometry.translate_sign, Units.val_one,
    Int.cast_one, Finset.prod_const_one, one_mul]
  exact Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦
    ite_eq_right fun h ↦ absurd h.1 (not_lt.2 h.2.le)

/-- The cells moved by a reflection after a translation: `θ (d + p v) = θ d + p (R v)`. -/
theorem cellMap_add (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)) (v : Fin (n + 1) → ℤ)
    (d : CubicalCell X (Fin (n + 1)) k) :
    θ.cellMap ⟨d.site + p v, d.dirs⟩ =
      ⟨(θ.cellMap d).site + p (θ.signedPerm • v), (θ.cellMap d).dirs⟩ := by
  refine CubicalCell.ext ?_ rfl
  simp only [LatticeReflection.cellMap_site, θ.toFun_add]
  abel

/-- **Reflection conjugates the pullback by a translation to the pullback by the reflected
translation**, on cochains. -/
theorem pullback_reflect_translate_reflect {R : Type*} [CommRing R]
    (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)) (v : Fin (n + 1) → ℤ)
    (u : CubicalCell X (Fin (n + 1)) k → R) :
    pullback θ.toFun θ.dirs θ.sign (fun μ ↦ p (Pi.single μ 1)) k
      (pullback (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) (p v)).toFun
        (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) (p v)).dirs
        (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) (p v)).sign
        (fun μ ↦ p (Pi.single μ 1)) k
        (pullback θ.toFun θ.dirs θ.sign (fun μ ↦ p (Pi.single μ 1)) k u)) =
      pullback (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1))
          (p (θ.signedPerm • v))).toFun
        (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) (p (θ.signedPerm • v))).dirs
        (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) (p (θ.signedPerm • v))).sign
        (fun μ ↦ p (Pi.single μ 1)) k u := by
  ext c
  rw [θ.pullback_eq, pullback_translate, θ.pullback_eq, pullback_translate]
  have hc : θ.cellMap ⟨(θ.cellMap c).site + p v, (θ.cellMap c).dirs⟩ =
      ⟨c.site + p (θ.signedPerm • v), c.dirs⟩ := by
    rw [cellMap_add, θ.cellMap_cellMap]
  have ho : orientation (R := R) θ.dirs θ.sign ((⟨(θ.cellMap c).site + p v, (θ.cellMap c).dirs⟩ :
      CubicalCell X (Fin (n + 1)) k).dirs : Finset (Fin (n + 1))) =
      orientation θ.dirs θ.sign (c.dirs : Finset (Fin (n + 1))) :=
    θ.orientation_cellMap R c
  rw [hc, ho, ← mul_assoc, orientation_mul_orientation, one_mul]

/-- **Reflection conjugates the translation of the configurations** to the reflected
translation: `θ* τ_{p v}* θ* = τ_{p (R v)}*`. -/
theorem reflect_pullbackConfig_translate_reflect [Finite X]
    (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)) (v : Fin (n + 1) → ℤ)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r k) :
    reflect θ r k (pullbackConfig (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) (p v))
        r k (reflect θ r k c)) =
      pullbackConfig (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1))
        (p (θ.signedPerm • v))) r k c := by
  have := Fintype.ofFinite X
  induction c using QuotientAddGroup.induction_on with
  | H q =>
    rw [reflect_mk, pullbackConfig_mk, reflect_mk, pullbackConfig_mk]
    congr 1
    refine Prod.ext ?_ (Subtype.ext ?_)
    · exact pullback_reflect_translate_reflect θ v q.1
    · exact pullback_reflect_translate_reflect θ v (q.2 : CubicalCell X (Fin (n + 1)) (k + 1) → ℤ)

/-- **Translations of the configurations compose**: `τ_b* τ_a* = τ_{a + b}*`. -/
theorem pullbackConfig_translate_translate [Finite X] (a b : X)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r k) :
    pullbackConfig (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) b) r k
        (pullbackConfig (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a) r k c) =
      pullbackConfig (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) (a + b)) r k c := by
  have := Fintype.ofFinite X
  induction c using QuotientAddGroup.induction_on with
  | H q =>
    rw [pullbackConfig_mk, pullbackConfig_mk, pullbackConfig_mk]
    congr 1
    refine Prod.ext ?_ (Subtype.ext ?_)
    · ext d
      simp only [pullbackRep_apply, pullback_translate, add_assoc, add_comm b a]
    · ext d
      simp only [pullbackRep_apply, pullback_translate, add_assoc,
        add_comm b a]

/-- The translation by `0` is the identity of the configurations. -/
theorem pullbackConfig_translate_zero [Finite X]
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r k) :
    pullbackConfig (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) 0) r k c = c := by
  have := Fintype.ofFinite X
  induction c using QuotientAddGroup.induction_on with
  | H q =>
    rw [pullbackConfig_mk]
    congr 1
    refine Prod.ext ?_ (Subtype.ext ?_)
    · ext d
      simp only [pullbackRep_apply, pullback_translate, add_zero]
    · ext d
      simp only [pullbackRep_apply, pullback_translate, add_zero]

end AbelianGauge
