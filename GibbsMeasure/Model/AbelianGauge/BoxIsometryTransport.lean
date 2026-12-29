/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxArrayTilt
public import Mathlib.Algebra.Group.Action.Pointwise.Finset

/-!
# Box integrands transported by a lattice isometry

QED3.tex 31a47c5:3769–3772 (after eq:diag-polynomial-apriori): "Reflected polynomials have the
same kind of bound, since the normal form identity can be reflected on the reflected torus and the
coordinate bounds are preserved by reflection." The transported reading `P^g` of a box integrand
`P` over a box `B` (`isometryReading`: `P` read on the reflected torus `p ∘ R`, pulled back along
the torus isometry of `g` and substituted by spin matrices `(S, S')`) is the torus reading of one
box integrand over the image box `g B`, chosen on `ℤ^{n+1}` independently of the torus. The a priori
bounds of the box integrands over `g B` therefore bound the transported readings over `B`.

* `ExteriorAlgebra.mapRingHom_map_of_forall_comp`, `ExteriorAlgebra.comp_pairMap`,
  `ExteriorAlgebra.comp_relabel`: a change of the coefficient ring commutes with the substitutions
  of the generators.
* `AbelianGauge.pullbackCoeff`, `pullbackCoeff_mem_linkPolynomials`: link polynomials pull back to
  link polynomials along a lattice isometry (`u_b ↦ u_{φ b}^{±1}`).
* `AbelianGauge.torusComap_pullbackConfig_torusIsometry`: reading a torus configuration on
  `ℤ^{n+1}` commutes with the torus isometry of `g` (both are `g*` of the read configuration).
* `AbelianGauge.isometryCoeff`, `coeffEval_comp_isometryCoeff`: the link polynomials of `ℤ^{n+1}`
  moved by `g`, evaluated on a torus.
* `AbelianGauge.isometryBoxSpinor`, `isometryBoxSubst`, `isometryTransport`: the box spinors of
  `g B`, the substitution of the box fields, and the box integrand `P^g` over `g B`.
* `AbelianGauge.boxIntegrand_isometryTransport`: **`P^g` read on every torus injective on `g B` is
  the transported reading `isometryReading r p g S S' P`.**
* `AbelianGauge.BoxApriori.isometryReading`: **the a priori bounds of the box integrands over `g B`
  give those of the transported readings over `B`** (the reflected bounds of :3769–3772, the
  hypothesis of `IsBoxSlab.exists_twoLayer_forall_isometry_arrayTilt`).

## References

* [QED3] QED3.tex 31a47c5, eq:diag-polynomial-apriori and the reflected bounds (:3756–3772), the
  transport of the outer identity by lattice isometries (:3967–3984).
-/

@[expose] public section

noncomputable section

open CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm MeasureTheory
open scoped Kronecker Pointwise Matrix

/-! ### Changes of the coefficient ring and substitutions of the generators -/

namespace ExteriorAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] (σ : R →+* S)

/-- **A change of the coefficient ring commutes with linear maps of the generators that commute
with it**: if `σ ∘ L v = L' (σ ∘ v)` for all `v`, then `σ (map L x) = map L' (σ x)`. -/
theorem mapRingHom_map_of_forall_comp {I J : Type*} (L : (I → R) →ₗ[R] (J → R))
    (L' : (I → S) →ₗ[S] (J → S)) (hL : ∀ v, σ ∘ L v = L' (σ ∘ v))
    (x : ExteriorAlgebra R (I → R)) :
    mapRingHom σ (map L x) = map L' (mapRingHom σ x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [AlgHom.commutes, mapRingHom_algebraMap, mapRingHom_algebraMap, AlgHom.commutes]
  | ι v => rw [map_apply_ι, mapRingHom_ι, mapRingHom_ι, map_apply_ι, hL]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb, map_mul, map_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

/-- **A change of the coefficient ring commutes with a substitution of the generators**:
`σ ∘ ℓ_{P, Q} v = ℓ_{σ P, σ Q} (σ ∘ v)`. -/
theorem comp_pairMap {κ κ' : Type*} [Fintype κ] [LinearOrder κ] [LinearOrder κ']
    (P Q : Matrix κ' κ R) (v : κ ×ₗ Fin 2 → R) :
    σ ∘ pairMap P Q v = pairMap (P.map σ) (Q.map σ) (σ ∘ v) := by
  have hM : (Matrix.reindex toLex toLex (Matrix.blockDiagonal ![P, Q])).map σ =
      Matrix.reindex toLex toLex (Matrix.blockDiagonal ![P.map σ, Q.map σ]) := by
    ext a b
    obtain ⟨⟨i, c⟩, rfl⟩ := toLex.surjective a
    obtain ⟨⟨j, d⟩, rfl⟩ := toLex.surjective b
    fin_cases c <;> fin_cases d <;> simp [Matrix.blockDiagonal_apply]
  funext q
  simp only [Function.comp_apply, pairMap, Matrix.mulVecLin_apply]
  rw [RingHom.map_mulVec, hM]

/-- **A change of the coefficient ring commutes with a relabeling of the generators.** -/
theorem comp_relabel {κ κ' : Type*} [LinearOrder κ] [LinearOrder κ'] (e : κ ≃ κ')
    (v : κ ×ₗ Fin 2 → R) : σ ∘ relabel e v = relabel e (σ ∘ v) :=
  funext fun _ ↦ rfl

/-- **Extending by zero after a relabeling is relabeling after extending by zero** when the
injections intertwine the relabelings: `j₁ ∘ e = e' ∘ j₂`. -/
theorem extendByZero_lexMap_relabel {κ₁ κ₂ ι₁ ι₂ : Type*} [LinearOrder κ₁] [LinearOrder κ₂]
    [LinearOrder ι₁] [LinearOrder ι₂] {j₁ : κ₁ → ι₁} {j₂ : κ₂ → ι₂}
    (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂) (e : κ₂ ≃ κ₁) (e' : ι₂ ≃ ι₁)
    (h : ∀ a, j₁ (e a) = e' (j₂ a)) (w : κ₂ ×ₗ Fin 2 → R) :
    Function.ExtendByZero.linearMap R R (lexMap j₁) (relabel e w) =
      relabel e' (Function.ExtendByZero.linearMap R R (lexMap j₂) w) := by
  funext t
  obtain ⟨⟨i, k⟩, rfl⟩ := toLex.surjective t
  change Function.extend (lexMap j₁) (relabel e w) 0 (toLex (i, k)) =
    Function.extend (lexMap j₂) w 0 (toLex (e'.symm i, k))
  by_cases hi : ∃ a, j₁ a = i
  · obtain ⟨a, rfl⟩ := hi
    have h2 : e'.symm (j₁ a) = j₂ (e.symm a) := by
      rw [Equiv.symm_apply_eq, ← h, Equiv.apply_symm_apply]
    rw [h2]
    exact ((lexMap_injective hj₁).extend_apply (relabel e w) 0 (toLex (a, k))).trans
      ((lexMap_injective hj₂).extend_apply w 0 (toLex (e.symm a, k))).symm
  · have hn1 : ¬ ∃ q, lexMap j₁ q = toLex (i, k) := fun ⟨q, hq⟩ ↦
      hi ⟨(ofLex q).1, congrArg (fun x ↦ (ofLex x).1) hq⟩
    have hn2 : ¬ ∃ q, lexMap j₂ q = toLex (e'.symm i, k) := fun ⟨q, hq⟩ ↦ by
      have hq' : j₂ (ofLex q).1 = e'.symm i := congrArg (fun x ↦ (ofLex x).1) hq
      exact hi ⟨e (ofLex q).1, by rw [h, hq', Equiv.apply_symm_apply]⟩
    rw [Function.extend_apply' _ _ _ hn1, Function.extend_apply' _ _ _ hn2]
    rfl

end ExteriorAlgebra

namespace AbelianGauge

/-! ### Link polynomials pulled back along a lattice isometry -/

section Pullback

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {p : (Fin (n + 1) → ℤ) →+ X}
  {p' : (Fin (n + 1) → ℤ) →+ Y}
  (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p' (Pi.single μ 1))) (r : ℝ)

/-- **Reading coefficient functions on the pulled-back configuration**, as a ring homomorphism:
`f ↦ f ∘ φ*`. -/
def pullbackCoeff : (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ) →+*
    (Configuration (fun μ ↦ p' (Pi.single μ 1)) r 1 → ℂ) :=
  RingHom.pi fun c ↦ Pi.evalRingHom (fun _ ↦ ℂ) (pullbackConfig φ r 1 c)

theorem pullbackCoeff_apply (f : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)
    (c : Configuration (fun μ ↦ p' (Pi.single μ 1)) r 1) :
    pullbackCoeff φ r f c = f (pullbackConfig φ r 1 c) :=
  rfl

/-- **Link polynomials pull back to link polynomials** along a lattice isometry: the link phase
`u_b` pulls back to `u_{φ b}^{±1}` (`linkField_pullbackConfig`). -/
theorem pullbackCoeff_mem_linkPolynomials
    {f : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ} (hf : f ∈ linkPolynomials p r) :
    pullbackCoeff φ r f ∈ linkPolynomials p' r := by
  have hgen : ∀ b : CubicalCell X (Fin (n + 1)) 1,
      pullbackCoeff φ r (fun c ↦ ((linkField c b : Circle) : ℂ)) ∈ linkPolynomials p' r ∧
        pullbackCoeff φ r (fun c ↦ (((linkField c b)⁻¹ : Circle) : ℂ)) ∈
          linkPolynomials p' r := by
    intro b
    have h1 : pullbackCoeff φ r (fun c ↦ ((linkField c b : Circle) : ℂ)) = fun c ↦
        ((linkField c (φ.cellMap b) ^ orientation (R := ℤ) φ.dirs φ.sign
          (b.dirs : Finset (Fin (n + 1))) : Circle) : ℂ) := funext fun c ↦ by
      rw [pullbackCoeff_apply, linkField_pullbackConfig]
      rfl
    have h2 : pullbackCoeff φ r (fun c ↦ (((linkField c b)⁻¹ : Circle) : ℂ)) = fun c ↦
        (((linkField c (φ.cellMap b) ^ orientation (R := ℤ) φ.dirs φ.sign
          (b.dirs : Finset (Fin (n + 1))))⁻¹ : Circle) : ℂ) := funext fun c ↦ by
      rw [pullbackCoeff_apply, linkField_pullbackConfig]
      rfl
    rw [h1, h2]
    rcases φ.orientation_eq_one_or (b.dirs : Finset (Fin (n + 1))) with ho | ho <;>
      simp only [ho, zpow_one, zpow_neg, inv_inv]
    · exact ⟨linkField_mem_linkPolynomials p' r _, linkField_inv_mem_linkPolynomials p' r _⟩
    · exact ⟨linkField_inv_mem_linkPolynomials p' r _, linkField_mem_linkPolynomials p' r _⟩
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨z, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact const_mem_linkPolynomials p' r z
    · exact (hgen b).1
    · exact (hgen b).2
  | algebraMap q =>
    have h : pullbackCoeff φ r (algebraMap ℚ _ q) = algebraMap ℚ _ q := by
      funext c
      simp [pullbackCoeff_apply]
    rw [h]
    exact Subalgebra.algebraMap_mem _ q
  | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
  | mul f g _ _ hf hg => rw [map_mul]; exact mul_mem hf hg

end Pullback

/-! ### The configurations and the coefficients of `ℤ^{n+1}` moved by a lattice isometry -/

section Coefficients

variable {n : ℕ} {r : ℝ}

/-- **Reading a torus configuration on `ℤ^{n+1}` commutes with the torus isometry of `g`**: the
configuration of `ℤ^{n+1}` read off the pullback of `c` along `torusIsometry p g` (on the reflected
torus) is the pullback, along the torus isometry of `g` of `ℤ^{n+1}` itself, of the configuration
read off `c`: both are `g*` of the read configuration (`pullback_torusIsometry_comp`). -/
theorem torusComap_pullbackConfig_torusIsometry {X : Type*} [AddCommGroup X]
    (p : (Fin (n + 1) → ℤ) →+ X) (g : AffineSignedPerm (Fin (n + 1)))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    torusComap (reflectedTorus p g) (pullbackConfig (torusIsometry p g) r 1 c) =
      torusComap (reflectedTorus (AddMonoidHom.id (Fin (n + 1) → ℤ)) g)
        (pullbackConfig (torusIsometry (AddMonoidHom.id (Fin (n + 1) → ℤ)) g) r 1
          (torusComap p c)) := by
  induction c using QuotientAddGroup.induction_on with
  | H q =>
    simp only [torusComap, pullbackConfig_mk, comapConfig_mk]
    congr 1
    refine Prod.ext ?_ (Subtype.ext ?_)
    · exact (pullback_torusIsometry_comp p g q.1).trans
        (pullback_torusIsometry_comp (AddMonoidHom.id _) g fun b ↦ q.1 ⟨p b.site, b.dirs⟩).symm
    · exact (pullback_torusIsometry_comp p g
        (q.2 : CubicalCell X (Fin (n + 1)) (1 + 1) → ℤ)).trans
          (pullback_torusIsometry_comp (AddMonoidHom.id _) g fun b ↦
            (q.2 : CubicalCell X (Fin (n + 1)) (1 + 1) → ℤ) ⟨p b.site, b.dirs⟩).symm

variable (r) in
/-- **The link polynomials of `ℤ^{n+1}` moved by `g`**: `f ↦ f ∘ T_g`, `T_g` the configuration
map of `ℤ^{n+1}` reading the pullback along the torus isometry of `g` on the reflected lattice
(`torusComap_pullbackConfig_torusIsometry`); link polynomials go to link polynomials
(`comapCoeff_mem_linkPolynomials`, `pullbackCoeff_mem_linkPolynomials`). -/
def isometryCoeff (g : AffineSignedPerm (Fin (n + 1))) : BoxCoeff n r →+* BoxCoeff n r :=
  ((pullbackCoeff (torusIsometry (AddMonoidHom.id (Fin (n + 1) → ℤ)) g) r).comp
    (comapCoeff (reflectedTorus (AddMonoidHom.id (Fin (n + 1) → ℤ)) g) r)).restrict
      (BoxCoeff n r) (BoxCoeff n r) fun _ hf ↦
        pullbackCoeff_mem_linkPolynomials (torusIsometry (AddMonoidHom.id _) g) r
          (comapCoeff_mem_linkPolynomials (reflectedTorus (AddMonoidHom.id _) g) hf)

theorem isometryCoeff_apply (g : AffineSignedPerm (Fin (n + 1))) (f : BoxCoeff n r)
    (c : Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) r 1) :
    (isometryCoeff r g f : Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
        (Pi.single μ 1)) r 1 → ℂ) c =
      (f : Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) r 1 → ℂ)
        (torusComap (reflectedTorus (AddMonoidHom.id (Fin (n + 1) → ℤ)) g)
          (pullbackConfig (torusIsometry (AddMonoidHom.id (Fin (n + 1) → ℤ)) g) r 1 c)) :=
  rfl

/-- **The moved coefficients on a torus**: evaluated at the configuration read off `c`, they are
the coefficients evaluated at the configuration read off the pullback of `c` along the torus
isometry of `g`. -/
theorem coeffEval_comp_isometryCoeff {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)
    (g : AffineSignedPerm (Fin (n + 1))) (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    (coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) (torusComap p c)).comp (isometryCoeff r g) =
      coeffEval (AddMonoidHom.id _) r (BoxCoeff n r)
        (torusComap (reflectedTorus p g) (pullbackConfig (torusIsometry p g) r 1 c)) :=
  RingHom.ext fun f ↦ by
    rw [RingHom.comp_apply, coeffEval_apply, coeffEval_apply, isometryCoeff_apply,
      ← torusComap_pullbackConfig_torusIsometry]

end Coefficients

/-! ### The transported box integrand -/

section Transport

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*}

/-- **The box spinors over `B` moved by `g`** to those over `g B`:
`((x, R'), α) ↦ ((g x, R R'), α)`, `R` the linear part of `g` (the chamber lift of the torus
isometry of `g`, `toTorus_isometryBoxSpinor`). -/
def isometryBoxSpinor (g : AffineSignedPerm (Fin (n + 1))) : BoxSpinor B s ≃ BoxSpinor (g • B) s :=
  ((Equiv.subtypeEquiv (MulAction.toPerm g) fun _ ↦
    (Finset.smul_mem_smul_finset_iff g).symm).prodCongr (Equiv.mulLeft g.right)).prodCongr
      (Equiv.refl s)

/-- **The moved box spinors on a torus are the chamber lifts of the reflected ones.** -/
theorem toTorus_isometryBoxSpinor {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)
    (g : AffineSignedPerm (Fin (n + 1))) (a : BoxSpinor B s) :
    BoxSpinor.toTorus p (isometryBoxSpinor g a) =
      ((chamberEquiv (torusIsometry p g).toEquiv (torusIsometry p g).signedPerm).prodCongr
        (Equiv.refl s)) (BoxSpinor.toTorus (reflectedTorus p g) a) := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · exact (torusIsometry_apply p g a.1.1.1).symm
  · exact congrArg (· * a.1.2) (signedPerm_torusIsometry p g).symm

variable [Fintype s] [LinearOrder (BoxSpinor B s)]

/-- **The substitution of the box fields by `g` with spin matrices `(S, S')`**, with coefficients
in a ring `R` carrying the complex constants (`C`):
`ψ_{(x, R', β)} ↦ ∑_α S'_{βα} ψ_{(g x, R R', α)}` and
`ψ̄_{(x, R', α)} ↦ ∑_β S_{βα} ψ̄_{(g x, R R', β)}` (the box form of `isometrySubst`). -/
def isometryBoxSubst {R : Type*} [CommRing R] (C : ℂ →+* R) (g : AffineSignedPerm (Fin (n + 1)))
    [LinearOrder (BoxSpinor (g • B) s)] (S S' : Matrix s s ℂ) :
    (BoxSpinor B s ×ₗ Fin 2 → R) →ₗ[R] (BoxSpinor (g • B) s ×ₗ Fin 2 → R) :=
  (relabel (isometryBoxSpinor g)).toLinearMap ∘ₗ
    pairMap ((((1 : Matrix ({x // x ∈ B} × SignedPerm (Fin (n + 1)))
        ({x // x ∈ B} × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S')ᵀ).map C)
      (((1 : Matrix ({x // x ∈ B} × SignedPerm (Fin (n + 1)))
        ({x // x ∈ B} × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S).map C)

/-- A change of the coefficient ring carries the box substitution to the box substitution. -/
theorem comp_isometryBoxSubst {R R' : Type*} [CommRing R] [CommRing R'] (σ : R →+* R')
    (C : ℂ →+* R) (g : AffineSignedPerm (Fin (n + 1))) [LinearOrder (BoxSpinor (g • B) s)]
    (S S' : Matrix s s ℂ) (v : BoxSpinor B s ×ₗ Fin 2 → R) :
    σ ∘ isometryBoxSubst C g S S' v = isometryBoxSubst (σ.comp C) g S S' (σ ∘ v) := by
  simp only [isometryBoxSubst, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [comp_relabel, comp_pairMap, Matrix.map_map, Matrix.map_map, RingHom.coe_comp]

/-- **The box substitution read on a torus is the substitution of the torus isometry**: on a torus
`p` injective on `g B`, extending the substituted box fields of `B` by zero to the torus is the
generator substitution `isometrySubst` of `torusIsometry p g` after extending the box fields of `B`
on the reflected torus (`pairMap_comp_extendByZero`, `toTorus_isometryBoxSpinor`). -/
theorem extendByZero_comp_isometryBoxSubst {X : Type*} [AddCommGroup X] [DecidableEq X]
    [Fintype X] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
    (g : AffineSignedPerm (Fin (n + 1))) [LinearOrder (BoxSpinor (g • B) s)]
    (S S' : Matrix s s ℂ) (hp : Set.InjOn p ((g • ·) '' (B : Set (Fin (n + 1) → ℤ)))) :
    (Function.ExtendByZero.linearMap ℂ ℂ (boxGen (B := g • B) (s := s) p)).comp
        (isometryBoxSubst (RingHom.id ℂ) g S S') =
      (isometrySubst (torusIsometry p g) S S').comp
        (Function.ExtendByZero.linearMap ℂ ℂ (boxGen (B := B) (s := s) (reflectedTorus p g))) := by
  have hpg : Set.InjOn p ((g • B : Finset (Fin (n + 1) → ℤ)) : Set (Fin (n + 1) → ℤ)) := by
    rwa [Finset.coe_smul_finset, ← Set.image_smul]
  have hp' : Set.InjOn (reflectedTorus p g) (B : Set (Fin (n + 1) → ℤ)) := injOn_reflectedTorus hp
  have hinj := BoxSpinor.toTorus_injective (s := s) (reflectedTorus p g) hp'
  have hone : ∀ a b : {x // x ∈ B} × SignedPerm (Fin (n + 1)),
      (1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ)
        (reflectedTorus p g a.1.1, a.2) (reflectedTorus p g b.1.1, b.2) =
      (1 : Matrix ({x // x ∈ B} × SignedPerm (Fin (n + 1)))
        ({x // x ∈ B} × SignedPerm (Fin (n + 1))) ℂ) a b := fun a b ↦ by
    by_cases h : a = b
    · subst h
      simp
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne]
      intro h'
      simp only [Prod.mk.injEq] at h'
      exact h (Prod.ext (Subtype.ext (hp' a.1.2 b.1.2 h'.1)) h'.2)
  have hcomm := pairMap_comp_extendByZero (R := ℂ)
    (g := BoxSpinor.toTorus (B := B) (s := s) (reflectedTorus p g)) hinj
    (P := (((1 : Matrix ({x // x ∈ B} × SignedPerm (Fin (n + 1)))
        ({x // x ∈ B} × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S')ᵀ).map (RingHom.id ℂ))
    (Q := ((1 : Matrix ({x // x ∈ B} × SignedPerm (Fin (n + 1)))
        ({x // x ∈ B} × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S).map (RingHom.id ℂ))
    (P' := ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S')ᵀ)
    (Q' := (1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S)
    (fun a b ↦ by
      simp only [Matrix.map_apply, RingHom.id_apply, Matrix.transpose_apply,
        Matrix.kroneckerMap_apply, BoxSpinor.toTorus]
      exact congrArg (· * S' b.2 a.2) (hone b.1 a.1))
    (fun a b ↦ by
      simp only [Matrix.map_apply, RingHom.id_apply, Matrix.kroneckerMap_apply,
        BoxSpinor.toTorus]
      exact congrArg (· * S a.2 b.2) (hone a.1 b.1))
    (fun a' b ha ↦ by
      simp only [Matrix.transpose_apply, Matrix.kroneckerMap_apply]
      rw [Matrix.one_apply_ne, zero_mul]
      intro h
      exact ha ⟨(b.1, a'.2), Prod.ext h rfl⟩)
    (fun a' b ha ↦ by
      simp only [Matrix.kroneckerMap_apply]
      rw [Matrix.one_apply_ne, zero_mul]
      intro h
      exact ha ⟨(b.1, a'.2), Prod.ext h.symm rfl⟩)
  have hrel : (Function.ExtendByZero.linearMap ℂ ℂ (boxGen (B := g • B) (s := s) p)).comp
      (relabel (R := ℂ) (isometryBoxSpinor (s := s) (B := B) g)).toLinearMap =
      (relabel (R := ℂ) ((chamberEquiv (torusIsometry p g).toEquiv
        (torusIsometry p g).signedPerm).prodCongr (Equiv.refl s))).toLinearMap.comp
        (Function.ExtendByZero.linearMap ℂ ℂ (boxGen (B := B) (s := s) (reflectedTorus p g))) := by
    exact LinearMap.ext fun w ↦ extendByZero_lexMap_relabel (BoxSpinor.toTorus_injective p hpg)
      hinj _ _ (toTorus_isometryBoxSpinor p g) w
  refine LinearMap.ext fun v ↦ ?_
  have h1 := LinearMap.congr_fun hrel
    (pairMap ((((1 : Matrix ({x // x ∈ B} × SignedPerm (Fin (n + 1)))
        ({x // x ∈ B} × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S')ᵀ).map (RingHom.id ℂ))
      (((1 : Matrix ({x // x ∈ B} × SignedPerm (Fin (n + 1)))
        ({x // x ∈ B} × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S).map (RingHom.id ℂ)) v)
  have h2 := LinearMap.congr_fun hcomm v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2 ⊢
  simp only [isometryBoxSubst, isometrySubst, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [h1]
  exact congrArg _ h2.symm

variable (n r) in
/-- **The complex constants among the link polynomials of `ℤ^{n+1}`.** -/
def boxCoeffConst : ℂ →+* BoxCoeff n r :=
  (Pi.constRingHom _ ℂ).codRestrict (BoxCoeff n r) fun z ↦
    const_mem_linkPolynomials (AddMonoidHom.id (Fin (n + 1) → ℤ)) r z

variable (r) in
/-- **The box integrand `P^g` over `g B`** of a box integrand `P` over `B`: the coefficients moved
by `g` (`isometryCoeff`) and the box fields substituted (`isometryBoxSubst`). It is chosen on
`ℤ^{n+1}` and reads as `isometryReading r p g S S' P` on every torus `p` injective on `g B`
(`boxIntegrand_isometryTransport`). -/
def isometryTransport (g : AffineSignedPerm (Fin (n + 1))) [LinearOrder (BoxSpinor (g • B) s)]
    (S S' : Matrix s s ℂ)
    (P : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)) :
    ExteriorAlgebra (BoxCoeff n r) (BoxSpinor (g • B) s ×ₗ Fin 2 → BoxCoeff n r) :=
  map (isometryBoxSubst (boxCoeffConst n r) g S S') (mapRingHom (isometryCoeff r g) P)

variable {r : ℝ}

/-- **The coefficients of the transported box integrand on a torus**: evaluated at the configuration
read off `c`, `P^g` is the `ℂ`-substitution of `P` evaluated at the configuration read off the
pullback of `c` along the torus isometry of `g` (`coeffEval_comp_isometryCoeff`). -/
theorem mapRingHom_isometryTransport {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)
    (g : AffineSignedPerm (Fin (n + 1))) [LinearOrder (BoxSpinor (g • B) s)]
    (S S' : Matrix s s ℂ)
    (P : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    mapRingHom (coeffEval (AddMonoidHom.id (Fin (n + 1) → ℤ)) r (BoxCoeff n r) (torusComap p c))
        (isometryTransport r g S S' P) =
      map (isometryBoxSubst (B := B) (RingHom.id ℂ) g S S')
        (mapRingHom (coeffEval (AddMonoidHom.id (Fin (n + 1) → ℤ)) r (BoxCoeff n r)
          (torusComap (reflectedTorus p g) (pullbackConfig (torusIsometry p g) r 1 c))) P) := by
  have hC : (coeffEval (AddMonoidHom.id (Fin (n + 1) → ℤ)) r (BoxCoeff n r)
      (torusComap p c)).comp (boxCoeffConst n r) = RingHom.id ℂ :=
    RingHom.ext fun _ ↦ rfl
  have hL : ∀ v : BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r,
      (coeffEval (AddMonoidHom.id (Fin (n + 1) → ℤ)) r (BoxCoeff n r)
        (torusComap p c)) ∘ isometryBoxSubst (boxCoeffConst n r) g S S' v =
        isometryBoxSubst (RingHom.id ℂ) g S S' ((coeffEval (AddMonoidHom.id (Fin (n + 1) → ℤ)) r
          (BoxCoeff n r) (torusComap p c)) ∘ v) := fun v ↦ by
    rewrite [comp_isometryBoxSubst (coeffEval (AddMonoidHom.id (Fin (n + 1) → ℤ)) r
      (BoxCoeff n r) (torusComap p c)) (boxCoeffConst n r) g S S' v, hC]
    rfl
  have hA := mapRingHom_map_of_forall_comp
    (coeffEval (AddMonoidHom.id (Fin (n + 1) → ℤ)) r (BoxCoeff n r) (torusComap p c))
    (isometryBoxSubst (boxCoeffConst n r) g S S') (isometryBoxSubst (RingHom.id ℂ) g S S') hL
    (mapRingHom (isometryCoeff r g) P)
  rewrite [mapRingHom_mapRingHom] at hA
  exact hA.trans (congrArg (fun σ ↦ map (isometryBoxSubst (B := B) (RingHom.id ℂ) g S S')
    (mapRingHom σ P)) (coeffEval_comp_isometryCoeff p g c))

/-- **The transported box integrand reads as the transported reading**: on every torus `p`
injective on `g B`, `P^g` read on `p` is `isometryReading r p g S S' P` (the reading of `P` on the
reflected torus pulled back along the torus isometry of `g` and substituted by `(S, S')`):
`mapRingHom_isometryTransport`, `extendByZero_comp_isometryBoxSubst`. -/
theorem boxIntegrand_isometryTransport {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
    (g : AffineSignedPerm (Fin (n + 1))) [LinearOrder (BoxSpinor (g • B) s)]
    (S S' : Matrix s s ℂ) (hp : Set.InjOn p ((g • ·) '' (B : Set (Fin (n + 1) → ℤ))))
    (P : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    boxIntegrand p (isometryTransport r g S S' P) c = isometryReading r p g S S' P c := by
  unfold isometryReading boxIntegrand
  rewrite [mapRingHom_isometryTransport p g S S' P c]
  exact ((AlgHom.comp_apply _ _ _).symm.trans (DFunLike.congr_fun (map_comp_map _ _) _)).trans
    ((congrArg (fun f ↦ map f _) (extendByZero_comp_isometryBoxSubst p g S S' hp)).trans
      ((DFunLike.congr_fun (map_comp_map _ _) _).symm.trans (AlgHom.comp_apply _ _ _)))

omit [LinearOrder (BoxSpinor B s)] in
/-- **The a priori bounds of the transported readings** (QED3.tex 31a47c5:3769–3772: "Reflected
polynomials have the same kind of bound"): on a volume sequence of tori `pᵢ` eventually injective
on `g B`, the a priori bounds `BoxApriori` of the box integrands over `g B` give those of the
transported readings `isometryReading r pᵢ g S S'` of the box integrands over `B` — the transported
reading of `P` is the reading of `P^g` (`boxIntegrand_isometryTransport`). With the bounds on the
diagonal tori (`boxApriori_diagTorus`) this is the hypothesis of
`IsBoxSlab.exists_twoLayer_forall_isometry_arrayTilt`. -/
theorem BoxApriori.isometryReading [DecidableEq s] (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) {X : ℕ → Type} [∀ i, AddCommGroup (X i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, LinearOrder ((X i × SignedPerm (Fin (n + 1))) × s)]
    {p : ∀ i, (Fin (n + 1) → ℤ) →+ X i} {τ : ∀ i, CubicalCell (X i) (Fin (n + 1)) 1 → Circle}
    {cV : ∀ i, AddMonoidAlgebra ℂ (CubicalCell (X i) (Fin (n + 1)) 2 →₀ ℝ)}
    {g : AffineSignedPerm (Fin (n + 1))}
    (hap : BoxApriori (B := g • B) (r := r) γ w ρ M p τ cV fun i ↦ boxIntegrand (p i))
    (hp : ∀ᶠ i in Filter.atTop, Set.InjOn (p i) ((g • ·) '' (B : Set (Fin (n + 1) → ℤ))))
    (S S' : Matrix s s ℂ) :
    BoxApriori (B := B) (r := r) γ w ρ M p τ cV fun i ↦ isometryReading r (p i) g S S' := by
  intro P B₀
  let _ : LinearOrder (BoxSpinor B s) :=
    LinearOrder.lift' _ (Fintype.equivFin (BoxSpinor B s)).injective
  let _ : LinearOrder (BoxSpinor (g • B) s) :=
    LinearOrder.lift' _ (Fintype.equivFin (BoxSpinor (g • B) s)).injective
  obtain ⟨K, hK⟩ := hap (isometryTransport r g S S' P) B₀
  refine ⟨K, ?_⟩
  filter_upwards [hK, hp] with i hi hpi
  intro t ht β hβ
  have key := hi t ht β hβ
  simp only [boxIntegrand_isometryTransport (p i) g S S' hpi] at key
  exact key

end Transport

end AbelianGauge
