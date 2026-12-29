/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.ChamberChainTranslate
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ModeCongr

/-!
# The fermion matrices of a slab whose upper level changes its offset

A slab of step `v` from the level `o` to the level `o'` (read at the base point plus `v`) has its
upper level at the height `H = h v + o'`. The same level is the level `o'' = o' + h u` read at the
base point plus `v'`, `v = v' + u`, for every `u` of any height. The translation by `u` carries the
chamber sites of key `k` onto those of key `k + 2 h u` (`keySiteShift`) and the crossing modes of
the level `o'` onto those of `o''` (`chainModeShift`); the sites of the upper modes in the slab are
the same in the two presentations (`slabLow_shift`), so the slab Fock matrix has the relabeled
columns with the mode signs (`slabFock_shift`):

`𝔑_v[B](I, I') = s(I') 𝔑_{v'}[B](I, Ψ(I'))`, `Ψ = chainModeShift`, `s = modeCongrSign Ψ`.

`ChamberChainTranslate` is the case `h u = 0`, `o'' = o'` (`slabFock_add_step`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.2,
  `eq:slab-operator-rules`; archived `QED3/OLD/…/LPM1.tex` (e9825ce) `prop:unequal-slabs`, proof
  L4297–4299, and the first fold of `prop:fold-any-side` (L4496–4503), whose exceptional slab
  presents its upper level with another offset.
-/

@[expose] public section

open Matrix ExteriorAlgebra

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ} {Sp : Type*}
  {u : X}

/-- The key below a level moves by twice the height of the translation. -/
theorem two_mul_sub_one_shift {o o' : ℤ} (ho : o' = o + h u) :
    2 * o' - 1 = 2 * o - 1 + 2 * h u := by
  rw [ho]
  ring

/-- The key above a level moves by twice the height of the translation. -/
theorem two_mul_add_one_shift {o o' : ℤ} (ho : o' = o + h u) :
    2 * o' + 1 = 2 * o + 1 + 2 * h u := by
  rw [ho]
  ring

variable (h m Sp u) in
/-- **The chamber sites of key `k` translated by `u`** onto those of key `k' = k + 2 h u`. -/
def keySiteShift {k k' : ℤ} (hk : k' = k + 2 * h u) : keySite h m Sp k ≃ keySite h m Sp k' where
  toFun z := ⟨((z.1.1.1 + u, z.1.1.2), z.1.2),
    (chamberKey_translate z.1.1 u).trans (by rw [z.2, hk])⟩
  invFun z := ⟨((z.1.1.1 + -u, z.1.1.2), z.1.2),
    (chamberKey_translate z.1.1 (-u)).trans (by rw [z.2, hk, map_neg]; ring)⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)

theorem coe_keySiteShift {k k' : ℤ} (hk : k' = k + 2 * h u) (z : keySite h m Sp k) :
    (keySiteShift h m Sp u hk z : (X × SignedPerm (Fin (n + 1))) × Sp) =
      ((z.1.1.1 + u, z.1.1.2), z.1.2) :=
  rfl

variable (h m Sp) in
/-- **The crossing modes of the level `o` translated by `u`** onto those of `o' = o + h u`: both
sites of a mode translated. -/
def chainModeShift {o o' : ℤ} (ho : o' = o + h u) : chainMode h m Sp o ≃ chainMode h m Sp o' :=
  ofLex.trans (((keySiteShift h m Sp u (two_mul_sub_one_shift ho)).prodCongr
    (keySiteShift h m Sp u (two_mul_add_one_shift ho))).trans toLex)

theorem chainModeShift_toLex {o o' : ℤ} (ho : o' = o + h u) (zl : keySite h m Sp (2 * o - 1))
    (zu : keySite h m Sp (2 * o + 1)) :
    chainModeShift h m Sp ho (toLex (zl, zu)) =
      toLex (keySiteShift h m Sp u (two_mul_sub_one_shift ho) zl,
        keySiteShift h m Sp u (two_mul_add_one_shift ho) zu) :=
  rfl

/-- **The modes of the upper level of a slab re-based**: the slab of step `v` with the upper
level `o'` places the mode sites of `o'` where the slab of step `v' = v - u` with the upper level
`o'' = o' + h u` places the translated sites. -/
theorem slabLow_shift (v v' : X) (hv : v = v' + u) {o o' o'' H : ℤ} (hH : H = h v + o')
    (hH' : H = h v' + o'') (ho : o'' = o' + h u) (hgap : o < H)
    (z : keySite h m Sp (2 * o' - 1)) :
    slabLow (Sp := Sp) v hH hgap z =
      slabLow v' hH' hgap (keySiteShift h m Sp u (two_mul_sub_one_shift ho) z) :=
  Subtype.ext (by
    change (((z.1.1.1 + v, z.1.1.2), z.1.2) : (X × SignedPerm (Fin (n + 1))) × Sp) =
      ((z.1.1.1 + u + v', z.1.1.2), z.1.2)
    rw [hv, add_comm v' u, add_assoc])

variable [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)]

/-- **The mode sign of the shift is `-1` on a pair of modes whose order the translation
reverses** (`ExteriorAlgebra.modeCongrSign_pair_of_lt`): the sign of `slabFock_shift` is not
trivial. -/
theorem modeCongrSign_chainModeShift_pair {o' o'' : ℤ} (ho : o'' = o' + h u)
    {q₁ q₂ : chainMode h m Sp o' ×ₗ Fin 2} (h₁₂ : q₁ < q₂)
    (h₂₁ : modeCongr (chainModeShift h m Sp ho) q₂ < modeCongr (chainModeShift h m Sp ho) q₁) :
    modeCongrSign ℂ (chainModeShift h m Sp ho) {q₁, q₂} = -1 :=
  modeCongrSign_pair_of_lt _ h₁₂ h₂₁

/-- **The slab Fock matrix of a slab whose upper level is re-based** has the columns of the slab
Fock matrix with the step `v' = v - u` and the upper level `o'' = o' + h u`, relabeled by the
translation of the modes and signed: `𝔑_v[B](I, I') = s(I') 𝔑_{v'}[B](I, Ψ(I'))`, `Ψ` the
translation of the modes by `u` (`chainModeShift`) and `s(I') = ±1` the sign reordering the
`Ψ`-image of the increasing monomial of `I'` into that of `Ψ(I')` (`modeCongrSign`). -/
theorem slabFock_shift [∀ k, Finite (keySite h m Sp k)] {o o' o'' H : ℤ}
    [Fintype (chainBlockSite h m Sp o H)]
    (B : Matrix (chainBlockSite h m Sp o H) (chainBlockSite h m Sp o H) ℂ)
    (x : ExteriorAlgebra ℂ (chainBlockSite h m Sp o H ×ₗ Fin 2 → ℂ)) (v v' : X)
    (hv : v = v' + u) (hH : H = h v + o') (hH' : H = h v' + o'') (ho : o'' = o' + h u)
    (hgap : o < H) (I : Finset (chainMode h m Sp o ×ₗ Fin 2))
    (I' : Finset (chainMode h m Sp o' ×ₗ Fin 2)) :
    slabFock h m B x v hH hgap I I' =
      ((modeCongrSign ℂ (chainModeShift h m Sp ho) I' : ℤ) : ℂ) *
        slabFock h m B x v' hH' hgap I
          (I'.map (modeCongr (chainModeShift h m Sp ho)).toEmbedding) := by
  have : Finite (chainMode h m Sp o'') := Finite.of_equiv _ toLex
  rw [slabFock_eq_crossFock, slabFock_eq_crossFock]
  have hL : (fun μ : chainMode h m Sp o' ↦ slabLow (Sp := Sp) v hH hgap (ofLex μ).1) =
      (fun μ : chainMode h m Sp o'' ↦ slabLow (Sp := Sp) v' hH' hgap (ofLex μ).1) ∘
        chainModeShift h m Sp ho :=
    funext fun μ ↦ slabLow_shift v v' hv hH hH' ho hgap _
  rw [hL, crossFock_comp_right_modeCongr]

/-! ### Witness: the mode sign of the shift is `-1` on a line -/

section Witness

/-- The key ordering the sites of the line `ℤ` (one direction, spins `Bool`): the position, then
the spin (reversed at the position `0`), then the signed permutation. -/
noncomputable def lineSiteKey (z : (ℤ × SignedPerm (Fin (0 + 1))) × Bool) :
    ℤ ×ₗ (Bool ×ₗ Fin (Fintype.card (SignedPerm (Fin (0 + 1))))) :=
  toLex (z.1.1, toLex (if z.1.1 = 0 then !z.2 else z.2, Fintype.equivFin _ z.1.2))

theorem lineSiteKey_injective : Function.Injective lineSiteKey := fun a b hab ↦ by
  obtain ⟨⟨x, r⟩, s⟩ := a
  obtain ⟨⟨x', r'⟩, s'⟩ := b
  simp only [lineSiteKey, toLex_inj, Prod.mk.injEq] at hab
  obtain ⟨rfl, h2, h3⟩ := hab
  have hs : s = s' := by split_ifs at h2 <;> simpa using h2
  rw [hs, (Fintype.equivFin _).injective h3]

/-- **A site order of the line `ℤ`** (`lineSiteKey`). The translation by `1` does not preserve
it (`modeCongrSign_chainModeShift_line`). -/
@[reducible] noncomputable def lineSiteOrder :
    LinearOrder ((ℤ × SignedPerm (Fin (0 + 1))) × Bool) :=
  LinearOrder.lift' lineSiteKey lineSiteKey_injective

/-- The key of a site of the line with the trivial signed permutation. -/
theorem chamberKey_line (x : ℤ) :
    chamberKey (AddMonoidHom.id ℤ) ![1] (x, (1 : SignedPerm (Fin 1))) = 2 * x + 1 := by
  simp only [chamberKey, AddMonoidHom.id_apply, inv_one, one_smul]
  rw [leadSign_eq_of (j := 0) (by simp) fun k hk ↦ absurd hk (Fin.not_lt_zero k)]
  rfl

/-- The site of the line at `x` with the spin `s`, of key `2 x + 1`. -/
def lineSite (x : ℤ) (s : Bool) {k : ℤ} (hk : k = 2 * x + 1) :
    keySite (AddMonoidHom.id ℤ) ![1] Bool k :=
  ⟨((x, 1), s), (chamberKey_line x).trans hk.symm⟩

attribute [local instance] lineSiteOrder

/-- **Witness: the mode sign of the shift is `-1`.** On the line, the modes `((-1, s), (0, false))`
of the level `0` (crossing pairs of the sites at `-1` and `0`, `ε = 0`) for the spins `s = false
< true` are reversed by the translation by `1` onto the level `1` (the spins of the sites at `0`
are ordered the other way): the relabeled monomial is minus the increasing one, so a slab
Fock matrix re-based by `1` picks up the sign `-1` on this pair (`slabFock_shift`). -/
theorem modeCongrSign_chainModeShift_line :
    modeCongrSign ℂ (chainModeShift (AddMonoidHom.id ℤ) ![1] Bool (u := 1) (o := 0) (o' := 1)
      (by simp))
      ({toLex (toLex (lineSite (-1) false (by norm_num), lineSite 0 false (by norm_num)), 0),
        toLex (toLex (lineSite (-1) true (by norm_num), lineSite 0 false (by norm_num)), 0)} :
          Finset (chainMode (AddMonoidHom.id ℤ) ![1] Bool 0 ×ₗ Fin 2)) = -1 := by
  refine modeCongrSign_chainModeShift_pair _ ?_ ?_
  · refine Prod.Lex.toLex_lt_toLex.2 (Or.inl (Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)))
    refine Subtype.mk_lt_mk.2 ?_
    change lineSiteKey _ < lineSiteKey _
    simp [lineSiteKey, Prod.Lex.toLex_lt_toLex]
  · rw [modeCongr_toLex, modeCongr_toLex, chainModeShift_toLex, chainModeShift_toLex]
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inl (Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)))
    refine Subtype.mk_lt_mk.2 ?_
    change lineSiteKey _ < lineSiteKey _
    simp [lineSiteKey, lineSite, Prod.Lex.toLex_lt_toLex]

end Witness

end AffineSignedPerm
