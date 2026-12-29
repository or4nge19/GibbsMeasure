/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.ChamberChainReflection
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CrossFockRelabel

/-!
# The fermion matrices of a slab whose step is moved along the mirrors

A slab of a chain from the level `o` to the level `h v + o'` reads the modes of its upper level at
the chamber sites of key `2 o' - 1` translated by its step `v` (`slabLow`). Moving the step by a
vector `w` of height `0` (the shear of the closing slab of a twisted torus) translates these sites
by `w` (`slabLow_add_step`): the modes are relabeled by the translation `τ_w` of the chamber sites
along the mirrors (`keySiteTranslate`, `chainModeTranslate`), and the slab Fock matrix has the
relabeled columns with the mode signs (`slabFock_add_step`, [LP1] `eq:slab-operator-rules`). At a
level of sites of a site or diagonal mirror the crossing coefficients are invariant under the
relabeling (`slabCross_level_modeRelabel`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.2,
  `eq:slab-operator-rules`, `eq:reg-crossing-modes`.
-/

@[expose] public section

open Matrix ExteriorAlgebra

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ} {Sp : Type*}
  {w : X} (hw : h w = 0)

include hw in
/-- **A translation of height `0` preserves the keys.** -/
theorem chamberKey_add_of_height_zero (x : X × SignedPerm (Fin (n + 1))) :
    chamberKey h m (x.1 + w, x.2) = chamberKey h m x := by
  rw [chamberKey_translate, hw, mul_zero, add_zero]

include hw in
theorem height_neg_eq_zero : h (-w) = 0 := by
  rw [map_neg, hw, neg_zero]

variable (h m Sp) in
/-- **The chamber sites of key `k` translated by `w` along the mirrors.** -/
def keySiteTranslate (k : ℤ) : keySite h m Sp k ≃ keySite h m Sp k where
  toFun z := ⟨((z.1.1.1 + w, z.1.1.2), z.1.2), (chamberKey_add_of_height_zero hw z.1.1).trans z.2⟩
  invFun z := ⟨((z.1.1.1 + -w, z.1.1.2), z.1.2),
    (chamberKey_add_of_height_zero (height_neg_eq_zero hw) z.1.1).trans z.2⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)

variable (h m Sp) in
/-- **The crossing modes of a level translated by `w` along the mirrors**: both sites of a mode
translated. -/
def chainModeTranslate (o : ℤ) : chainMode h m Sp o ≃ chainMode h m Sp o :=
  ofLex.trans (((keySiteTranslate h m Sp hw (2 * o - 1)).prodCongr
    (keySiteTranslate h m Sp hw (2 * o + 1))).trans toLex)

theorem chainModeTranslate_toLex {o : ℤ} (zl : keySite h m Sp (2 * o - 1))
    (zu : keySite h m Sp (2 * o + 1)) :
    chainModeTranslate h m Sp hw o (toLex (zl, zu)) =
      toLex (keySiteTranslate h m Sp hw _ zl, keySiteTranslate h m Sp hw _ zu) :=
  rfl

variable [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)]

omit [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] in
/-- **The modes of the upper level of a slab with the step `v + w`** sit at the sites of the
slab with the step `v` translated by `w`. -/
theorem slabLow_add_step (v : X) {o o' H : ℤ} (hH : H = h v + o') (hH' : H = h (v + w) + o')
    (hgap : o < H) (z : keySite h m Sp (2 * o' - 1)) :
    slabLow (Sp := Sp) (v + w) hH' hgap z = slabLow v hH hgap (keySiteTranslate h m Sp hw _ z) :=
  Subtype.ext (by
    change (((z.1.1.1 + (v + w), z.1.1.2), z.1.2) : (X × SignedPerm (Fin (n + 1))) × Sp) =
      ((z.1.1.1 + w + v, z.1.1.2), z.1.2)
    rw [add_comm v w, add_assoc])

/-- **The slab Fock matrix of a slab with the step `v + w`** has the columns of the slab Fock
matrix with the step `v`, relabeled by the translation of the modes and signed:
`𝔑_{v+w}[B](I, I') = s(I') 𝔑_v[B](I, τ_w(I'))`. -/
theorem slabFock_add_step [∀ k, Finite (keySite h m Sp k)] {o o' H : ℤ}
    [Fintype (chainBlockSite h m Sp o H)]
    (B : Matrix (chainBlockSite h m Sp o H) (chainBlockSite h m Sp o H) ℂ)
    (x : ExteriorAlgebra ℂ (chainBlockSite h m Sp o H ×ₗ Fin 2 → ℂ)) (v : X)
    (hH : H = h v + o') (hH' : H = h (v + w) + o') (hgap : o < H)
    (I : Finset (chainMode h m Sp o ×ₗ Fin 2)) (I' : Finset (chainMode h m Sp o' ×ₗ Fin 2)) :
    slabFock h m B x (v + w) hH' hgap I I' =
      ((relabelSign ℂ (chainModeTranslate h m Sp hw o') I' : ℤ) : ℂ) *
        slabFock h m B x v hH hgap I
          (I'.map (modeRelabel (chainModeTranslate h m Sp hw o')).toEmbedding) := by
  have : Finite (chainMode h m Sp o') := Finite.of_equiv _ toLex
  rw [slabFock_eq_crossFock, slabFock_eq_crossFock]
  have hL : (fun μ : chainMode h m Sp o' ↦ slabLow (Sp := Sp) (v + w) hH' hgap (ofLex μ).1) =
      (fun μ : chainMode h m Sp o' ↦ slabLow (Sp := Sp) v hH hgap (ofLex μ).1) ∘
        chainModeTranslate h m Sp hw o' :=
    funext fun μ ↦ slabLow_add_step hw v hH hH' hgap _
  rw [hL, crossFock_comp_right]

/-! ### The crossing coefficients of a level of sites are invariant under the translation -/

section Level

variable (hm : m ⬝ᵥ m ∣ 2) {p : (Fin (n + 1) → ℤ) →+ X}
  (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (hp : Function.Surjective p)
  {θ : CubicalCochain.LatticeReflection fun μ ↦ p (Pi.single μ 1)}
  (hθ : θ.signedPerm = SignedPerm.reflection m hm) {o : ℤ} (ho : ∃ x, h x = o)
  (hθ0 : ∀ x, h x = o → θ.toFun x = x) [DecidableEq X] [DecidableEq Sp]
  {γ : Fin (n + 1) → Matrix Sp Sp ℂ} {j : Sp → ℂ} (hJ : spinMatrix γ (unitNormal m) = diagonal j)
  (ω : Fin (n + 2) → ℝ) (ρ M : ℝ)

omit [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] in
include hm hh hp hθ ho hθ0 hJ in
/-- **The crossing coefficients of a level `o` of sites are invariant under the translation of the
modes along the mirrors**: they depend on a mode only through the bonds and spins of its pair of
sites. -/
theorem slabCross_level_modeRelabel (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (v : X)
    (q : chainMode h m Sp o ×ₗ Fin 2) :
    slabCross h m p γ ω ρ M u v (o' := o) (modeRelabel (chainModeTranslate h m Sp hw o) q) =
      slabCross h m p γ ω ρ M u v q := by
  obtain ⟨⟨μ, ε⟩, rfl⟩ := toLex.surjective q
  obtain ⟨⟨zl, zu⟩, rfl⟩ := toLex.surjective μ
  rw [modeRelabel_toLex, chainModeTranslate_toLex,
    slabCross_level_apply hm hh hp hθ ho hθ0 hJ ω ρ M u v,
    slabCross_level_apply hm hh hp hθ ho hθ0 hJ ω ρ M u v]
  have hn : ∀ i, chamberNeighbor p (keySiteTranslate h m Sp hw _ zl).1.1 i =
      (keySiteTranslate h m Sp hw _ zu).1.1 ↔ chamberNeighbor p zl.1.1 i = zu.1.1 :=
    fun i ↦ chamberNeighbor_siteAdd_iff w zl.1 zu.1 i
  simp only [hn]
  rfl

end Level

end AffineSignedPerm
