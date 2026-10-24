/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.FieldReplacement

/-!
# Layer elimination with coefficients in a subring

The elimination of the fields of a layer
(`ExteriorAlgebra.exists_mem_adjoin_berezin_exp_gaussianForm_mul_eq`) replaces every field over a
layer site `x` through the equation of motion at its matching neighbour `m x`: the new
coefficients are entries of the inverse blocks `D(x, m x)⁻¹`, `D(m x, x)⁻¹` and of the blocks
`D(i, m x)`, `D(m x, i)` to the fields over `T'`. This file tracks them: if all these entries lie
in a subring `R₀ ⊆ R`, the eliminated element is the image of an element with coefficients in
`R₀` (`exists_mapRingHom_berezin_exp_gaussianForm_mul_eq`,
`exists_mapRingHom_berezin_exp_gaussianForm_mul_eq_of_mem_adjoin`). For the chamber layers of
[LP1, §8.3] `R₀` is the ring of link polynomials in the links read by the matched bonds, which
is the locality the termination of the polynomial reduction needs.

The elimination uses only the equations of motion of the Gaussian integral at the matched
fields. It holds for every additive functional with these equations (`IsMotionFunctional`;
`isMotionFunctional_berezin`, `IsMotionFunctional.comp_smul`, `IsMotionFunctional.psiBar_mul`,
`IsMotionFunctional.psi_mul`), with **one** eliminated element for all of them
(`exists_mapRingHom_forall_motion_eq`, `exists_mapRingHom_forall_motion_eq_of_mem_adjoin`): this
is what transports the elimination from a box of the infinite lattice to every large torus.

* `contractLeft_listProd_mem_closure`: the derivative of a product of generators is a combination
  of the products over sublists with coefficients the values of the derivation.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.2–§8.3 (eq:diag-thin-layer-identity, thm:diag-polynomial-reduction).
-/

@[expose] public section

open Finset Module

namespace ExteriorAlgebra

section General

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Derivatives of products of generators with tracked coefficients**: the derivative of a
product of generators is a sum of products over sublists times values of the derivation (up to
sign), so it lies in the additive closure of `c • ∏ l''`, `c` in any subring containing the
values `d (g i)`. -/
theorem contractLeft_listProd_mem_closure (R₀ : Subring R) (d : Module.Dual R M) {ι' : Type*}
    (g : ι' → M) (hd : ∀ i, d (g i) ∈ R₀) (l : List ι') :
    CliffordAlgebra.contractLeft d ((l.map fun i ↦ ι R (g i)).prod) ∈
      AddSubgroup.closure {y | ∃ c ∈ R₀, ∃ l' : List ι', l'.Sublist l ∧
        y = c • (l'.map fun i ↦ ι R (g i)).prod} := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, CliffordAlgebra.contractLeft_one]
    exact zero_mem _
  | cons q l ih =>
    rw [List.map_cons, List.prod_cons, CliffordAlgebra.contractLeft_ι_mul]
    refine sub_mem (AddSubgroup.subset_closure ⟨d (g q), hd q, l, List.sublist_cons_self q l,
      rfl⟩) ?_
    set S := {y | ∃ c ∈ R₀, ∃ l' : List ι', l'.Sublist (q :: l) ∧
      y = c • (l'.map fun i ↦ ι R (g i)).prod}
    have hmul : ∀ z ∈ AddSubgroup.closure {y | ∃ c ∈ R₀, ∃ l' : List ι', l'.Sublist l ∧
        y = c • (l'.map fun i ↦ ι R (g i)).prod}, ι R (g q) * z ∈ AddSubgroup.closure S := by
      intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨c, hc, l', hl', rfl⟩ := hz
        refine AddSubgroup.subset_closure ⟨c, hc, q :: l', hl'.cons_cons q, ?_⟩
        rw [mul_smul_comm, List.map_cons, List.prod_cons]
      | zero => rw [mul_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
      | neg a _ ha => rw [mul_neg]; exact neg_mem ha
    exact hmul _ ih

end General

end ExteriorAlgebra

namespace ExteriorAlgebra

/-! ### Functionals with the equations of motion -/

section Motion

variable {R : Type*} [CommRing R] {κ : Type*} [Fintype κ] [LinearOrder κ] {A : Type*}
  [AddCommGroup A]

/-- **The column `(ψ̄ D)_a` of the action**: `∑ᵢ D_{i a} ψ̄_i`. -/
noncomputable def motionColumn (D : Matrix κ κ R) (a : κ) : ExteriorAlgebra R (κ ×ₗ Fin 2 → R) :=
  ∑ i, D i a • ι R (Pi.basisFun R (κ ×ₗ Fin 2) (toLex (i, 1)))

/-- **The row `(D ψ)_a` of the action**: `∑ⱼ D_{a j} ψ_j`. -/
noncomputable def motionRow (D : Matrix κ κ R) (a : κ) : ExteriorAlgebra R (κ ×ₗ Fin 2 → R) :=
  ∑ j, D a j • ι R (Pi.basisFun R (κ ×ₗ Fin 2) (toLex (j, 0)))

/-- **A functional with the equations of motion** of `D` at the fields `S`
([LP1, eq:diag-equations-of-motion]): for every `a ∈ S`, inserting the column `(ψ̄ D)_a` of the
action in front of `y` is `-∂_{ψ_a} y`, and inserting the row `(D ψ)_a` is `∂_{ψ̄_a} y`. The
Gaussian integral `ω_D` is one at every field (`isMotionFunctional_berezin`). -/
def IsMotionFunctional (D : Matrix κ κ R) (S : Set κ)
    (ω : ExteriorAlgebra R (κ ×ₗ Fin 2 → R) →+ A) : Prop :=
  ∀ a ∈ S, ∀ y : ExteriorAlgebra R (κ ×ₗ Fin 2 → R),
    ω (motionColumn D a * y) =
        -ω (CliffordAlgebra.contractLeft (LinearMap.proj (toLex (a, 0))) y) ∧
      ω (motionRow D a * y) = ω (CliffordAlgebra.contractLeft (LinearMap.proj (toLex (a, 1))) y)

/-- **The Gaussian integral has the equations of motion** at every field. -/
theorem isMotionFunctional_berezin [Algebra ℚ R] (D : Matrix κ κ R) (S : Set κ) :
    IsMotionFunctional D S ((berezin (Pi.basisFun R (κ ×ₗ Fin 2))).comp
      (LinearMap.mulLeft R (IsNilpotent.exp (gaussianForm D)))).toAddMonoidHom :=
  fun a _ y ↦ ⟨berezin_exp_gaussianForm_sum_psiBar_mul D a y,
    berezin_exp_gaussianForm_sum_psi_mul D a y⟩

omit [LinearOrder κ] in
/-- **The equations of motion at fewer fields.** -/
theorem IsMotionFunctional.mono {D : Matrix κ κ R} {S S' : Set κ}
    {ω : ExteriorAlgebra R (κ ×ₗ Fin 2 → R) →+ A} (h : IsMotionFunctional D S ω) (hS : S' ⊆ S) :
    IsMotionFunctional D S' ω :=
  fun a ha ↦ h a (hS ha)

omit [LinearOrder κ] in
/-- **The equations of motion survive a scalar factor**: `y ↦ ω (r • y)` has them if `ω` has. -/
theorem IsMotionFunctional.comp_smul {D : Matrix κ κ R} {S : Set κ}
    {ω : ExteriorAlgebra R (κ ×ₗ Fin 2 → R) →+ A} (h : IsMotionFunctional D S ω) (r : R) :
    IsMotionFunctional D S (ω.comp (DistribSMul.toAddMonoidHom _ r)) := by
  intro a ha y
  simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply]
  have h0 : CliffordAlgebra.contractLeft (LinearMap.proj (toLex (a, 0))) (r • y) =
      r • CliffordAlgebra.contractLeft (LinearMap.proj (toLex (a, 0))) y := map_smul _ _ _
  have h1 : CliffordAlgebra.contractLeft (LinearMap.proj (toLex (a, 1))) (r • y) =
      r • CliffordAlgebra.contractLeft (LinearMap.proj (toLex (a, 1))) y := map_smul _ _ _
  rw [← mul_smul_comm, ← mul_smul_comm, ← h0, ← h1]
  exact h a ha (r • y)

variable {s : Type*} [Fintype s] [DecidableEq s]

/-- **Replacement of `ψ̄` under a functional with the equations of motion**
([LP1, eq:diag-field-replacement]): if `W = D(e, e')` has a right inverse `Wi` and `ω` has the
equations of motion at the fields `e'`, then
`ω(ψ̄(e γ) y) = ω(∑_β Wi_{βγ} (-∂_{ψ(e' β)} y - R_β y))`, `R_β = ∑_{i ∉ e} D_{i, e' β} ψ̄_i`. -/
theorem IsMotionFunctional.psiBar_mul {D : Matrix κ κ R} {S : Set κ}
    {ω : ExteriorAlgebra R (κ ×ₗ Fin 2 → R) →+ A} (h : IsMotionFunctional D S ω) (e e' : s ↪ κ)
    (he' : ∀ β, e' β ∈ S) {Wi : Matrix s s R} (hW : D.submatrix e e' * Wi = 1) (γ : s)
    (y : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    ω (ι R (Pi.basisFun R (κ ×ₗ Fin 2) (toLex (e γ, 1))) * y) =
      ω (∑ β, Wi β γ • (-CliffordAlgebra.contractLeft (LinearMap.proj (toLex (e' β, 0))) y -
          (∑ i ∈ univ \ univ.map e, D i (e' β) •
            ι R (Pi.basisFun R (κ ×ₗ Fin 2) (toLex (i, 1)))) * y)) := by
  have key : ι R (Pi.basisFun R (κ ×ₗ Fin 2) (toLex (e γ, 1))) = ∑ β, Wi β γ •
      ((∑ i, D i (e' β) • ι R (Pi.basisFun R (κ ×ₗ Fin 2) (toLex (i, 1)))) -
        ∑ i ∈ univ \ univ.map e, D i (e' β) • ι R (Pi.basisFun R (κ ×ₗ Fin 2) (toLex (i, 1)))) := by
    have hsplit : ∀ β, (∑ i, D i (e' β) • ι R (Pi.basisFun R (κ ×ₗ Fin 2) (toLex (i, 1)))) -
        ∑ i ∈ univ \ univ.map e, D i (e' β) • ι R (Pi.basisFun R (κ ×ₗ Fin 2) (toLex (i, 1))) =
        ∑ α, D (e α) (e' β) • ι R (Pi.basisFun R (κ ×ₗ Fin 2) (toLex (e α, 1))) := fun β ↦ by
      rw [← sum_sdiff (subset_univ (univ.map e)), add_sub_cancel_left, sum_map]
    have hWγ : ∀ α, ∑ β, Wi β γ * D (e α) (e' β) = if α = γ then 1 else 0 := fun α ↦ by
      have h := congrFun (congrFun hW α) γ
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply] at h
      rw [← h]
      exact sum_congr rfl fun β _ ↦ mul_comm _ _
    simp only [hsplit, smul_sum, smul_smul]
    rw [sum_comm]
    simp only [← sum_smul, hWγ, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
  rw [key, sum_mul, map_sum, map_sum]
  refine sum_congr rfl fun β _ ↦ ?_
  have hc : CliffordAlgebra.contractLeft (LinearMap.proj (toLex (e' β, 0))) (Wi β γ • y) =
      Wi β γ • CliffordAlgebra.contractLeft (LinearMap.proj (toLex (e' β, 0))) y :=
    map_smul _ _ _
  have h1 := (h _ (he' β) (Wi β γ • y)).1
  rw [motionColumn] at h1
  rw [smul_mul_assoc, sub_mul, smul_sub, map_sub, smul_sub, map_sub, ← mul_smul_comm, h1, hc,
    smul_neg, map_neg]

/-- **Replacement of `ψ` under a functional with the equations of motion**
([LP1, eq:diag-field-replacement]): if `W = D(e', e)` has a left inverse `Wi` and `ω` has the
equations of motion at the fields `e'`, then
`ω(ψ(e γ) y) = ω(∑_β Wi_{γβ} (∂_{ψ̄(e' β)} y - R_β y))`, `R_β = ∑_{i ∉ e} D_{e' β, i} ψ_i`. -/
theorem IsMotionFunctional.psi_mul {D : Matrix κ κ R} {S : Set κ}
    {ω : ExteriorAlgebra R (κ ×ₗ Fin 2 → R) →+ A} (h : IsMotionFunctional D S ω) (e e' : s ↪ κ)
    (he' : ∀ β, e' β ∈ S) {Wi : Matrix s s R} (hW : Wi * D.submatrix e' e = 1) (γ : s)
    (y : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    ω (ι R (Pi.basisFun R (κ ×ₗ Fin 2) (toLex (e γ, 0))) * y) =
      ω (∑ β, Wi γ β • (CliffordAlgebra.contractLeft (LinearMap.proj (toLex (e' β, 1))) y -
          (∑ i ∈ univ \ univ.map e, D (e' β) i •
            ι R (Pi.basisFun R (κ ×ₗ Fin 2) (toLex (i, 0)))) * y)) := by
  have key : ι R (Pi.basisFun R (κ ×ₗ Fin 2) (toLex (e γ, 0))) = ∑ β, Wi γ β •
      ((∑ j, D (e' β) j • ι R (Pi.basisFun R (κ ×ₗ Fin 2) (toLex (j, 0)))) -
        ∑ i ∈ univ \ univ.map e, D (e' β) i • ι R (Pi.basisFun R (κ ×ₗ Fin 2) (toLex (i, 0)))) := by
    have hsplit : ∀ β, (∑ j, D (e' β) j • ι R (Pi.basisFun R (κ ×ₗ Fin 2) (toLex (j, 0)))) -
        ∑ i ∈ univ \ univ.map e, D (e' β) i • ι R (Pi.basisFun R (κ ×ₗ Fin 2) (toLex (i, 0))) =
        ∑ α, D (e' β) (e α) • ι R (Pi.basisFun R (κ ×ₗ Fin 2) (toLex (e α, 0))) := fun β ↦ by
      rw [← sum_sdiff (subset_univ (univ.map e)), add_sub_cancel_left, sum_map]
    have hWγ : ∀ α, ∑ β, Wi γ β * D (e' β) (e α) = if γ = α then 1 else 0 := fun α ↦ by
      have h := congrFun (congrFun hW γ) α
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply] at h
      exact h
    simp only [hsplit, smul_sum, smul_smul]
    rw [sum_comm]
    simp only [← sum_smul, hWγ, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, ite_true]
  rw [key, sum_mul, map_sum, map_sum]
  refine sum_congr rfl fun β _ ↦ ?_
  have hc : CliffordAlgebra.contractLeft (LinearMap.proj (toLex (e' β, 1))) (Wi γ β • y) =
      Wi γ β • CliffordAlgebra.contractLeft (LinearMap.proj (toLex (e' β, 1))) y :=
    map_smul _ _ _
  have h2 := (h _ (he' β) (Wi γ β • y)).2
  rw [motionRow] at h2
  rw [smul_mul_assoc, sub_mul, smul_sub, map_sub, smul_sub, map_sub, ← mul_smul_comm, h2, hc]

end Motion

section Layer

variable {R : Type*} [CommRing R] {κ : Type*} [Fintype κ] [LinearOrder κ]
  {Z s : Type*} [DecidableEq Z] [Fintype s] [DecidableEq s] {A : Type*} [AddCommGroup A]

/-- **Elimination of the fields of a layer under every functional with the equations of motion,
with tracked coefficients** ([LP1, eq:diag-thin-layer-identity]): let the fields `κ` lie over sites
`site : κ → Z`, every field over `x` being `e x α`; let `L` be a layer of sites, disjoint from
`T'`, with matching sites `m x` whose blocks `D(x, m x)`, `D(m x, x)` are invertible and whose
fields see no field over a site outside `T' ∪ {x}`. If the inverse blocks and the blocks from and
to the fields over `T'` have entries in a subring `R₀`, every product of fields over `L ∪ T'` has
one element `y` over `T'` with coefficients in `R₀` such that `ω (P) = ω (y)` for **every**
functional `ω` with the equations of motion at the fields over the matching sites. -/
theorem exists_mapRingHom_forall_motion_eq (R₀ : Subring R) (site : κ → Z)
    (e : Z → s ↪ κ) (he' : ∀ i, ∃ α, e (site i) α = i) (D : Matrix κ κ R)
    (L T' : Finset Z) (m : Z → Z) (hLT : Disjoint L T')
    (hD : ∀ x ∈ L, ∀ i, site i ≠ x → site i ∉ T' → ∀ β,
      D i (e (m x) β) = 0 ∧ D (e (m x) β) i = 0)
    (hW : ∀ x ∈ L, IsUnit (D.submatrix (e x) (e (m x))).det)
    (hW' : ∀ x ∈ L, IsUnit (D.submatrix (e (m x)) (e x)).det)
    (hDR : ∀ x ∈ L, ∀ i, site i ∈ T' → ∀ β, D i (e (m x) β) ∈ R₀ ∧ D (e (m x) β) i ∈ R₀)
    (hWR : ∀ x ∈ L, ∀ α β, (D.submatrix (e x) (e (m x)))⁻¹ α β ∈ R₀ ∧
      (D.submatrix (e (m x)) (e x))⁻¹ α β ∈ R₀)
    (l : List (κ ×ₗ Fin 2)) (hl : ∀ q ∈ l, site (ofLex q).1 ∈ L ∪ T') :
    ∃ y ∈ Algebra.adjoin R₀
        ((fun q ↦ ι R₀ (Pi.basisFun R₀ (κ ×ₗ Fin 2) q)) '' {q | site (ofLex q).1 ∈ T'}),
      ∀ ω : ExteriorAlgebra R (κ ×ₗ Fin 2 → R) →+ A,
        IsMotionFunctional D {a | ∃ x ∈ L, ∃ β, a = e (m x) β} ω →
        ω (l.map fun q ↦ ι R (Pi.basisFun R (κ ×ₗ Fin 2) q)).prod =
          ω (mapRingHom R₀.subtype y) := by
  set b := Pi.basisFun R (κ ×ₗ Fin 2)
  set A₀ := Algebra.adjoin R₀
    ((fun q ↦ ι R₀ (Pi.basisFun R₀ (κ ×ₗ Fin 2) q)) '' {q | site (ofLex q).1 ∈ T'})
  set φ : ExteriorAlgebra R₀ (κ ×ₗ Fin 2 → R₀) →+* ExteriorAlgebra R (κ ×ₗ Fin 2 → R) :=
    mapRingHom R₀.subtype
  set Sm : Set κ := {a | ∃ x ∈ L, ∃ β, a = e (m x) β}
  set Ω : Set (ExteriorAlgebra R (κ ×ₗ Fin 2 → R) →+ A) := {ω | IsMotionFunctional D Sm ω}
  obtain ⟨Gd, hGd⟩ : ∃ Gd : AddSubgroup (ExteriorAlgebra R (κ ×ₗ Fin 2 → R)),
      ∀ y, y ∈ Gd ↔ ∃ y₀ ∈ A₀, ∀ ω ∈ Ω, ω y = ω (φ y₀) :=
    ⟨{ carrier := {y | ∃ y₀ ∈ A₀, ∀ ω ∈ Ω, ω y = ω (φ y₀)}
       add_mem' := fun ⟨a, ha, h⟩ ⟨c, hc, h'⟩ ↦ ⟨a + c, add_mem ha hc, fun ω hω ↦ by
         rw [map_add, map_add, map_add, h ω hω, h' ω hω]⟩
       zero_mem' := ⟨0, zero_mem _, fun ω _ ↦ by simp⟩
       neg_mem' := fun ⟨a, ha, h⟩ ↦ ⟨-a, neg_mem ha, fun ω hω ↦ by
         rw [map_neg, map_neg, map_neg, h ω hω]⟩ },
      fun _ ↦ Iff.rfl⟩
  have hGd_of_eq {y y' : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)} (h : ∀ ω ∈ Ω, ω y = ω y')
      (hy' : y' ∈ Gd) : y ∈ Gd := by
    obtain ⟨y₀, hy₀, h'⟩ := (hGd y').1 hy'
    exact (hGd y).2 ⟨y₀, hy₀, fun ω hω ↦ (h ω hω).trans (h' ω hω)⟩
  have hsmul {r : R} (hr : r ∈ R₀) {y : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)} (hy : y ∈ Gd) :
      r • y ∈ Gd := by
    obtain ⟨y₀, hy₀, h⟩ := (hGd y).1 hy
    refine (hGd _).2 ⟨(⟨r, hr⟩ : R₀) • y₀, Subalgebra.smul_mem _ hy₀ _, fun ω hω ↦ ?_⟩
    have h' := h (ω.comp (DistribSMul.toAddMonoidHom _ r))
      (IsMotionFunctional.comp_smul hω r)
    simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply] at h'
    rw [h', show φ ((⟨r, hr⟩ : R₀) • y₀) = r • φ y₀ from mapRingHom_smul _ _ _]
  set P : List (κ ×ₗ Fin 2) → ExteriorAlgebra R (κ ×ₗ Fin 2 → R) :=
    fun l ↦ (l.map fun q ↦ ι R (b q)).prod
  have key : ∀ n : ℕ, ∀ l : List (κ ×ₗ Fin 2), (∀ q ∈ l, site (ofLex q).1 ∈ L ∪ T') →
      l.countP (fun q ↦ site (ofLex q).1 ∈ L) ≤ n → P l ∈ Gd := by
    intro n
    induction n with
    | zero =>
      intro l hl hc
      refine (hGd _).2 ⟨(l.map fun q ↦ ι R₀ (Pi.basisFun R₀ (κ ×ₗ Fin 2) q)).prod,
        Subalgebra.list_prod_mem _ fun y hy ↦ ?_, fun ω _ ↦ ?_⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
        refine Algebra.subset_adjoin ⟨q, ?_, rfl⟩
        have hq' : ¬ site (ofLex q).1 ∈ L := by
          have := List.countP_eq_zero.1 (Nat.le_zero.1 hc) q hq
          simpa using this
        exact (Finset.mem_union.1 (hl q hq)).resolve_left hq'
      · congr 1
        rw [map_list_prod, List.map_map]
        exact congrArg List.prod (List.map_congr_left fun q _ ↦
          (mapRingHom_ι_basisFun R₀.subtype q).symm)
    | succ n ih =>
      intro l hl hc
      by_cases hcn : l.countP (fun q ↦ site (ofLex q).1 ∈ L) ≤ n
      · exact ih l hl hcn
      obtain ⟨q, hq, hqL⟩ : ∃ q ∈ l, site (ofLex q).1 ∈ L := by
        have hpos : 0 < l.countP (fun q ↦ site (ofLex q).1 ∈ L) := by omega
        obtain ⟨q, hq, hqL⟩ := List.countP_pos_iff.1 hpos
        exact ⟨q, hq, by simpa using hqL⟩
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hq
      set l' := l₁ ++ l₂
      have hl' : ∀ q' ∈ l', site (ofLex q').1 ∈ L ∪ T' := fun q' hq' ↦
        hl q' (by
          rcases List.mem_append.1 hq' with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
      have hc' : l'.countP (fun q ↦ site (ofLex q).1 ∈ L) ≤ n := by
        change (l₁ ++ l₂).countP (fun q ↦ site (ofLex q).1 ∈ L) ≤ n
        have h1 := List.countP_append (l₁ := l₁) (l₂ := q :: l₂)
          (p := fun q : κ ×ₗ Fin 2 ↦ decide (site (ofLex q).1 ∈ L))
        have h2 := List.countP_append (l₁ := l₁) (l₂ := l₂)
          (p := fun q : κ ×ₗ Fin 2 ↦ decide (site (ofLex q).1 ∈ L))
        rw [List.countP_cons_of_pos (by simpa using hqL)] at h1
        omega
      have hIH : ∀ l'' : List (κ ×ₗ Fin 2), l''.Sublist l' → P l'' ∈ Gd := fun l'' hs ↦
        ih l'' (fun q' hq' ↦ hl' q' (hs.subset hq')) (hs.countP_le.trans hc')
      have hder (q' : κ ×ₗ Fin 2) :
          CliffordAlgebra.contractLeft (LinearMap.proj q') (P l') ∈ Gd := by
        have hval (q : κ ×ₗ Fin 2) : (LinearMap.proj q' : (κ ×ₗ Fin 2 → R) →ₗ[R] R) (b q) ∈ R₀ := by
          simp only [LinearMap.proj_apply, b, Pi.basisFun_apply, Pi.single_apply]
          split_ifs
          · exact R₀.one_mem
          · exact R₀.zero_mem
        have hmem := contractLeft_listProd_mem_closure (M := κ ×ₗ Fin 2 → R) R₀
          (LinearMap.proj q') (fun q : κ ×ₗ Fin 2 ↦ b q) hval l'
        refine (AddSubgroup.closure_le Gd).2 ?_ hmem
        rintro _ ⟨c, hc, l'', hs, rfl⟩
        exact hsmul hc (hIH l'' hs)
      have hcons (i : κ) (c : Fin 2) (hi : site i ∈ T') : ι R (b (toLex (i, c))) * P l' ∈ Gd := by
        have hiL : site i ∉ L := Finset.disjoint_right.1 hLT hi
        have h := ih (toLex (i, c) :: l') (fun q' hq' ↦ by
            rcases List.mem_cons.1 hq' with rfl | h
            · simpa using Finset.mem_union_right L hi
            · exact hl' q' h)
          (by rw [List.countP_cons_of_neg (by simp [hiL])]; exact hc')
        simpa [P] using h
      have hmove : P (l₁ ++ q :: l₂) = (-1 : R) ^ l₁.length • (ι R (b q) * P l') :=
        listProd_append_cons (fun q ↦ b q) l₁ l₂ q
      rw [hmove]
      refine hsmul (R₀.pow_mem (R₀.neg_mem R₀.one_mem) _) ?_
      obtain ⟨⟨i, c⟩, rfl⟩ := toLex.surjective q
      simp only [ofLex_toLex] at hqL
      set x := site i
      obtain ⟨γ, hγ⟩ := he' i
      have hSm : ∀ β, e (m x) β ∈ Sm := fun β ↦ ⟨x, hqL, β, rfl⟩
      have hrest (r : κ → R) (hr : ∀ i' ∈ univ \ univ.map (e x), site i' ∉ T' → r i' = 0)
          (hr₀ : ∀ i' ∈ univ \ univ.map (e x), site i' ∈ T' → r i' ∈ R₀) (c' : Fin 2) :
          (∑ i' ∈ univ \ univ.map (e x), r i' • ι R (b (toLex (i', c')))) * P l' ∈ Gd := by
        rw [Finset.sum_mul]
        refine sum_mem fun i' hi' ↦ ?_
        rw [smul_mul_assoc]
        by_cases hT : site i' ∈ T'
        · exact hsmul (hr₀ i' hi' hT) (hcons i' c' hT)
        · rw [hr i' hi' hT, zero_smul]
          exact zero_mem Gd
      have hne : ∀ i' ∈ univ \ univ.map (e x), site i' ≠ x := fun i' hi' h ↦ by
        obtain ⟨α, hα⟩ := he' i'
        rw [h] at hα
        exact (Finset.mem_sdiff.1 hi').2 (Finset.mem_map.2 ⟨α, mem_univ _, hα⟩)
      fin_cases c
      · -- a field `ψ`
        refine hGd_of_eq (y' := ∑ β, ((D.submatrix (e (m x)) (e x))⁻¹ γ β) •
          (CliffordAlgebra.contractLeft (LinearMap.proj (toLex (e (m x) β, 1))) (P l') -
            (∑ i' ∈ univ \ univ.map (e x), D (e (m x) β) i' •
              ι R (b (toLex (i', 0)))) * P l')) (fun ω hω ↦ ?_) ?_
        · rw [← hγ]
          exact IsMotionFunctional.psi_mul hω (e x) (e (m x)) hSm
            (Matrix.nonsing_inv_mul _ (hW' x hqL)) γ (P l')
        · refine sum_mem fun β _ ↦ hsmul (hWR x hqL γ β).2 (sub_mem (hder _) (hrest _ ?_ ?_ 0))
          · exact fun i' hi' hT ↦ (hD x hqL i' (hne i' hi') hT β).2
          · exact fun i' _ hT ↦ (hDR x hqL i' hT β).2
      · -- a field `ψ̄`
        refine hGd_of_eq (y' := ∑ β, ((D.submatrix (e x) (e (m x)))⁻¹ β γ) •
          (-CliffordAlgebra.contractLeft (LinearMap.proj (toLex (e (m x) β, 0))) (P l') -
            (∑ i' ∈ univ \ univ.map (e x), D i' (e (m x) β) •
              ι R (b (toLex (i', 1)))) * P l')) (fun ω hω ↦ ?_) ?_
        · rw [← hγ]
          exact IsMotionFunctional.psiBar_mul hω (e x) (e (m x)) hSm
            (Matrix.mul_nonsing_inv _ (hW x hqL)) γ (P l')
        · refine sum_mem fun β _ ↦ hsmul (hWR x hqL β γ).1 (sub_mem (neg_mem (hder _))
            (hrest _ ?_ ?_ 1))
          · exact fun i' hi' hT ↦ (hD x hqL i' (hne i' hi') hT β).1
          · exact fun i' _ hT ↦ (hDR x hqL i' hT β).1
  obtain ⟨y₀, hy₀, h⟩ := (hGd _).1 (key _ l hl le_rfl)
  exact ⟨y₀, hy₀, h⟩

/-- **Elimination of the fields of a layer under every functional with the equations of motion,
with tracked coefficients, on the generated subalgebra**: every element with coefficients in `R₀`
generated by the fields over `L ∪ T'` has one element `y'` with coefficients in `R₀` generated by
the fields over `T'` with the same value under every such functional. -/
theorem exists_mapRingHom_forall_motion_eq_of_mem_adjoin (R₀ : Subring R)
    (site : κ → Z) (e : Z → s ↪ κ) (he' : ∀ i, ∃ α, e (site i) α = i) (D : Matrix κ κ R)
    (L T' : Finset Z) (m : Z → Z) (hLT : Disjoint L T')
    (hD : ∀ x ∈ L, ∀ i, site i ≠ x → site i ∉ T' → ∀ β,
      D i (e (m x) β) = 0 ∧ D (e (m x) β) i = 0)
    (hW : ∀ x ∈ L, IsUnit (D.submatrix (e x) (e (m x))).det)
    (hW' : ∀ x ∈ L, IsUnit (D.submatrix (e (m x)) (e x)).det)
    (hDR : ∀ x ∈ L, ∀ i, site i ∈ T' → ∀ β, D i (e (m x) β) ∈ R₀ ∧ D (e (m x) β) i ∈ R₀)
    (hWR : ∀ x ∈ L, ∀ α β, (D.submatrix (e x) (e (m x)))⁻¹ α β ∈ R₀ ∧
      (D.submatrix (e (m x)) (e x))⁻¹ α β ∈ R₀)
    {y : ExteriorAlgebra R₀ (κ ×ₗ Fin 2 → R₀)}
    (hy : y ∈ Algebra.adjoin R₀
      ((fun q ↦ ι R₀ (Pi.basisFun R₀ (κ ×ₗ Fin 2) q)) '' {q | site (ofLex q).1 ∈ L ∪ T'})) :
    ∃ y' ∈ Algebra.adjoin R₀
        ((fun q ↦ ι R₀ (Pi.basisFun R₀ (κ ×ₗ Fin 2) q)) '' {q | site (ofLex q).1 ∈ T'}),
      ∀ ω : ExteriorAlgebra R (κ ×ₗ Fin 2 → R) →+ A,
        IsMotionFunctional D {a | ∃ x ∈ L, ∃ β, a = e (m x) β} ω →
        ω (mapRingHom R₀.subtype y) = ω (mapRingHom R₀.subtype y') := by
  set A₀ := Algebra.adjoin R₀
    ((fun q ↦ ι R₀ (Pi.basisFun R₀ (κ ×ₗ Fin 2) q)) '' {q | site (ofLex q).1 ∈ T'})
  set Ω : Set (ExteriorAlgebra R (κ ×ₗ Fin 2 → R) →+ A) :=
    {ω | IsMotionFunctional D {a | ∃ x ∈ L, ∃ β, a = e (m x) β} ω}
  obtain ⟨Nd, hNd⟩ : ∃ Nd : Submodule R₀ (ExteriorAlgebra R₀ (κ ×ₗ Fin 2 → R₀)),
      ∀ z, z ∈ Nd ↔ ∃ z' ∈ A₀, ∀ ω ∈ Ω,
        ω (mapRingHom R₀.subtype z) = ω (mapRingHom R₀.subtype z') :=
    ⟨{ carrier := {z | ∃ z' ∈ A₀, ∀ ω ∈ Ω,
          ω (mapRingHom R₀.subtype z) = ω (mapRingHom R₀.subtype z')}
       add_mem' := fun ⟨a, ha, h⟩ ⟨c, hc, h'⟩ ↦ ⟨a + c, add_mem ha hc, fun ω hω ↦ by
         rw [map_add, map_add, map_add, map_add, h ω hω, h' ω hω]⟩
       zero_mem' := ⟨0, zero_mem _, fun _ _ ↦ rfl⟩
       smul_mem' := fun r z ⟨a, ha, h⟩ ↦ ⟨r • a, Subalgebra.smul_mem _ ha _, fun ω hω ↦ by
         have h' := h (ω.comp (DistribSMul.toAddMonoidHom _ (r : R)))
           (IsMotionFunctional.comp_smul hω (r : R))
         simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply] at h'
         rw [mapRingHom_smul, mapRingHom_smul]
         exact h'⟩ },
      fun _ ↦ Iff.rfl⟩
  have hspan : Subalgebra.toSubmodule (Algebra.adjoin R₀
      ((fun q ↦ ι R₀ (Pi.basisFun R₀ (κ ×ₗ Fin 2) q)) '' {q | site (ofLex q).1 ∈ L ∪ T'})) ≤
      Nd := by
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro z hz
    obtain ⟨l, hl, rfl⟩ := exists_list_of_mem_closure_ι_basisFun hz
    obtain ⟨y', hy', h⟩ := exists_mapRingHom_forall_motion_eq (A := A) R₀ site e he' D L T' m hLT
      hD hW hW' hDR hWR l hl
    refine (hNd _).2 ⟨y', hy', fun ω hω ↦ ?_⟩
    rw [← h ω hω, map_list_prod, List.map_map]
    exact congrArg ω (congrArg List.prod
      (List.map_congr_left fun q _ ↦ mapRingHom_ι_basisFun R₀.subtype q))
  exact (hNd y).1 (hspan hy)

variable [Algebra ℚ R]

/-- **Elimination of the fields of a layer with tracked coefficients**: as
`exists_mem_adjoin_berezin_exp_gaussianForm_mul_eq`, and if the inverse blocks at the matched
sites and the blocks from and to the fields over `T'` have entries in a subring `R₀`, the
eliminated element is the image of an element over `T'` with coefficients in `R₀`. -/
theorem exists_mapRingHom_berezin_exp_gaussianForm_mul_eq (R₀ : Subring R) (site : κ → Z)
    (e : Z → s ↪ κ) (he' : ∀ i, ∃ α, e (site i) α = i) (D : Matrix κ κ R)
    (L T' : Finset Z) (m : Z → Z) (hLT : Disjoint L T')
    (hD : ∀ x ∈ L, ∀ i, site i ≠ x → site i ∉ T' → ∀ β,
      D i (e (m x) β) = 0 ∧ D (e (m x) β) i = 0)
    (hW : ∀ x ∈ L, IsUnit (D.submatrix (e x) (e (m x))).det)
    (hW' : ∀ x ∈ L, IsUnit (D.submatrix (e (m x)) (e x)).det)
    (hDR : ∀ x ∈ L, ∀ i, site i ∈ T' → ∀ β, D i (e (m x) β) ∈ R₀ ∧ D (e (m x) β) i ∈ R₀)
    (hWR : ∀ x ∈ L, ∀ α β, (D.submatrix (e x) (e (m x)))⁻¹ α β ∈ R₀ ∧
      (D.submatrix (e (m x)) (e x))⁻¹ α β ∈ R₀)
    (l : List (κ ×ₗ Fin 2)) (hl : ∀ q ∈ l, site (ofLex q).1 ∈ L ∪ T') :
    ∃ y ∈ Algebra.adjoin R₀
        ((fun q ↦ ι R₀ (Pi.basisFun R₀ (κ ×ₗ Fin 2) q)) '' {q | site (ofLex q).1 ∈ T'}),
      berezin (Pi.basisFun R (κ ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm D) *
          (l.map fun q ↦ ι R (Pi.basisFun R (κ ×ₗ Fin 2) q)).prod) =
        berezin (Pi.basisFun R (κ ×ₗ Fin 2))
          (IsNilpotent.exp (gaussianForm D) * mapRingHom R₀.subtype y) :=
  (exists_mapRingHom_forall_motion_eq (A := R) R₀ site e he' D L T' m hLT hD hW hW' hDR hWR l
    hl).imp fun _ hy ↦ ⟨hy.1, hy.2 _ (isMotionFunctional_berezin D _)⟩

/-- **Elimination of the fields of a layer with tracked coefficients, on the generated
subalgebra**: every element with coefficients in `R₀` generated by the fields over `L ∪ T'` has
the Gaussian integral of an element with coefficients in `R₀` generated by the fields over
`T'`. -/
theorem exists_mapRingHom_berezin_exp_gaussianForm_mul_eq_of_mem_adjoin (R₀ : Subring R)
    (site : κ → Z) (e : Z → s ↪ κ) (he' : ∀ i, ∃ α, e (site i) α = i) (D : Matrix κ κ R)
    (L T' : Finset Z) (m : Z → Z) (hLT : Disjoint L T')
    (hD : ∀ x ∈ L, ∀ i, site i ≠ x → site i ∉ T' → ∀ β,
      D i (e (m x) β) = 0 ∧ D (e (m x) β) i = 0)
    (hW : ∀ x ∈ L, IsUnit (D.submatrix (e x) (e (m x))).det)
    (hW' : ∀ x ∈ L, IsUnit (D.submatrix (e (m x)) (e x)).det)
    (hDR : ∀ x ∈ L, ∀ i, site i ∈ T' → ∀ β, D i (e (m x) β) ∈ R₀ ∧ D (e (m x) β) i ∈ R₀)
    (hWR : ∀ x ∈ L, ∀ α β, (D.submatrix (e x) (e (m x)))⁻¹ α β ∈ R₀ ∧
      (D.submatrix (e (m x)) (e x))⁻¹ α β ∈ R₀)
    {y : ExteriorAlgebra R₀ (κ ×ₗ Fin 2 → R₀)}
    (hy : y ∈ Algebra.adjoin R₀
      ((fun q ↦ ι R₀ (Pi.basisFun R₀ (κ ×ₗ Fin 2) q)) '' {q | site (ofLex q).1 ∈ L ∪ T'})) :
    ∃ y' ∈ Algebra.adjoin R₀
        ((fun q ↦ ι R₀ (Pi.basisFun R₀ (κ ×ₗ Fin 2) q)) '' {q | site (ofLex q).1 ∈ T'}),
      berezin (Pi.basisFun R (κ ×ₗ Fin 2))
          (IsNilpotent.exp (gaussianForm D) * mapRingHom R₀.subtype y) =
        berezin (Pi.basisFun R (κ ×ₗ Fin 2))
          (IsNilpotent.exp (gaussianForm D) * mapRingHom R₀.subtype y') :=
  (exists_mapRingHom_forall_motion_eq_of_mem_adjoin (A := R) R₀ site e he' D L T' m hLT hD hW
    hW' hDR hWR hy).imp fun _ hy' ↦ ⟨hy'.1, hy'.2 _ (isMotionFunctional_berezin D _)⟩

end Layer

end ExteriorAlgebra
