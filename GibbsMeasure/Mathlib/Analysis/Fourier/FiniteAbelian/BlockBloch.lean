/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.Bloch

/-!
# The block chart of a fine torus and its Bloch waves

A fine torus `(ℤ/ℓN)^ι` is a coarse torus `(ℤ/N)^ι` of blocks of side `ℓ`: the chart
`x ↦ (⌊x / ℓ⌋, x mod ℓ)` (`ZMod.blockEquiv`, `ZMod.piBlockEquiv`) turns a field on the fine
sites with fibre `κ` into a field on the coarse sites with fibre `(ℤ/ℓ)^ι × κ`
(`ZMod.fineEquiv`), and a translation of the coarse torus by `w` into the translation of the fine
torus by `ℓ w` (`ZMod.piBlockEquiv_symm_add`). A matrix on the fine fields that commutes with
these translations becomes torus invariant in the sense of `Matrix.IsTorusInvariant`
(`ZMod.isTorusInvariant_submatrix_fineEquiv`), so the Bloch decomposition of
`GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.Bloch` applies to it over the coarse momenta.

**The fine characters are Bloch waves.** The fine momenta of the class of a coarse momentum
`p` are `P(p, m) = p + N m`, `m ∈ (ℤ/ℓ)^ι` (`ZMod.classMomentum`), all distinct
(`ZMod.eq_of_classMomentum_apply_eq`), and every fine momentum is one of them
(`ZMod.exists_classMomentum_eq`). Their characters are
`e_{P(p,m)}(ℓ z + r) = e_p(z) f_{p,m}(r)` (`ZMod.torusChar_piBlockEquiv_symm`): the Bloch wave of
the coarse momentum `p` whose polarization is the fibre wave `f_{p,m}(r) = e_{p̃}(r) e_m(r)`
(`ZMod.fibreWave`, `ZMod.blochWave_fibreWave`), `p̃` the lift of `p`. The fibre waves of one
class are an orthogonal basis of the fibre `ℂ^{(ℤ/ℓ)^ι}`
(`ZMod.sum_star_fibreWave_mul_fibreWave`, `ZMod.sum_fibreWave_mul_star_fibreWave`): a
polarization is `ℓ^{-d} ∑_m f_{p,m} ⊗ A_m` (`ZMod.sum_fibreWave_fibreCoeff`), with Parseval
(`ZMod.star_sum_fibreWave_dotProduct_sum_fibreWave`, in the coefficients
`ZMod.star_dotProduct_eq_sum_fibreCoeff`). A matrix that maps every `f_{p,n} ⊗ a` to
`f_{p,n} ⊗ S_n a` acts on the coefficients by `S_m` (`ZMod.fibreCoeff_mulVec`), and its adjoint by
the adjoints (`ZMod.fibreCoeff_conjTranspose_mulVec`). A torus-invariant matrix that maps the
Bloch wave `w_p(c)` to `w_p(d)` has `T̂_p c = d`
(`Matrix.IsTorusInvariant.blochSymbol_mulVec_eq`); so the Bloch symbols of block-periodic
operators are read off their action on the fine characters.
-/

@[expose] public section

open Finset Complex

namespace ZMod

variable {ℓ N : ℕ} [NeZero ℓ] [NeZero N]

/-! ### The block chart -/

section Chart

variable (ℓ N) in
/-- **The block chart of `ZMod (ℓ * N)`**: `a ↦ (⌊a / ℓ⌋, a mod ℓ)`, with inverse
`(z, r) ↦ ℓ z + r` on the representatives. -/
def blockEquiv : ZMod (ℓ * N) ≃ ZMod N × ZMod ℓ where
  toFun a := (((a.val / ℓ : ℕ) : ZMod N), ((a.val % ℓ : ℕ) : ZMod ℓ))
  invFun zr := ((ℓ * zr.1.val + zr.2.val : ℕ) : ZMod (ℓ * N))
  left_inv a := by
    have hℓ := NeZero.pos ℓ
    have ha := a.val_lt
    have h1 : a.val / ℓ < N := (Nat.div_lt_iff_lt_mul hℓ).2 (lt_of_lt_of_eq ha (mul_comm ℓ N))
    simp only [val_natCast_of_lt h1, val_natCast_of_lt (Nat.mod_lt _ hℓ), Nat.div_add_mod,
      natCast_zmod_val]
  right_inv zr := by
    obtain ⟨z, r⟩ := zr
    have hℓ := NeZero.pos ℓ
    have hz := z.val_lt
    have hr := r.val_lt
    have hlt : ℓ * z.val + r.val < ℓ * N := by
      calc ℓ * z.val + r.val < ℓ * z.val + ℓ := by omega
        _ = ℓ * (z.val + 1) := by ring
        _ ≤ ℓ * N := Nat.mul_le_mul_left _ hz
    simp only [val_natCast_of_lt hlt]
    have h1 : (ℓ * z.val + r.val) / ℓ = z.val := by
      rw [Nat.mul_add_div hℓ, Nat.div_eq_of_lt hr, add_zero]
    have h2 : (ℓ * z.val + r.val) % ℓ = r.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    rw [h1, h2, natCast_zmod_val, natCast_zmod_val]

theorem blockEquiv_symm_apply (z : ZMod N) (r : ZMod ℓ) :
    (blockEquiv ℓ N).symm (z, r) = ((ℓ * z.val + r.val : ℕ) : ZMod (ℓ * N)) :=
  rfl

/-- **A coarse translation is a fine translation by a multiple of `ℓ`**:
`ℓ (z + w) + r = (ℓ z + r) + ℓ w`. -/
theorem blockEquiv_symm_add (z w : ZMod N) (r : ZMod ℓ) :
    (blockEquiv ℓ N).symm (z + w, r) =
      (blockEquiv ℓ N).symm (z, r) + ((ℓ * w.val : ℕ) : ZMod (ℓ * N)) := by
  rw [blockEquiv_symm_apply, blockEquiv_symm_apply, val_add]
  have h : ((ℓ * ((z.val + w.val) % N) + r.val : ℕ) : ZMod (ℓ * N)) =
      ((ℓ * (z.val + w.val) + r.val : ℕ) : ZMod (ℓ * N)) := by
    rw [← Nat.mul_mod_mul_left, Nat.cast_add, Nat.cast_add, natCast_mod]
  rw [h]
  push_cast
  ring

variable (ℓ N) in
/-- The coarse-graining of the momenta, `ZMod (ℓ * N) → ZMod N`. -/
abbrev coarseMomentum : ZMod (ℓ * N) →+* ZMod N :=
  castHom (dvd_mul_left N ℓ) (ZMod N)

/-- The fine character of an integer momentum at a multiple of `ℓ` is the coarse character:
`e^{2πi k ℓ j / (ℓ N)} = e^{2πi k j / N}`. -/
theorem zmod_intCast_mul_intCast (k j : ℤ) :
    AddChar.zmod (ℓ * N) (k : ZMod (ℓ * N)) ((ℓ * j : ℤ) : ZMod (ℓ * N)) =
      AddChar.zmod N (k : ZMod N) (j : ZMod N) := by
  rw [AddChar.zmod_intCast, AddChar.zmod_intCast]
  congr 1
  have hℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne ℓ)
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  push_cast
  field_simp

/-- **The fine character at `ℓ z + r`** splits into the coarse character of the coarse momentum
at `z` and the fine character at `r`. -/
theorem zmod_blockEquiv_symm (P : ZMod (ℓ * N)) (z : ZMod N) (r : ZMod ℓ) :
    AddChar.zmod (ℓ * N) P ((blockEquiv ℓ N).symm (z, r)) =
      AddChar.zmod N (coarseMomentum ℓ N P) z * AddChar.zmod (ℓ * N) P (r.val : ZMod (ℓ * N)) := by
  rw [blockEquiv_symm_apply, Nat.cast_add, AddChar.map_add_eq_mul]
  congr 1
  have h1 : P = ((P.val : ℤ) : ZMod (ℓ * N)) := by simp
  have h2 : ((ℓ * z.val : ℕ) : ZMod (ℓ * N)) = ((ℓ * (z.val : ℤ) : ℤ) : ZMod (ℓ * N)) := by
    push_cast; ring
  have h3 : coarseMomentum ℓ N P = ((P.val : ℤ) : ZMod N) := by
    conv_lhs => rw [h1]
    exact map_intCast _ _
  have h4 : z = ((z.val : ℤ) : ZMod N) := by simp
  calc AddChar.zmod (ℓ * N) P ((ℓ * z.val : ℕ) : ZMod (ℓ * N))
      = AddChar.zmod (ℓ * N) ((P.val : ℤ) : ZMod (ℓ * N))
          ((ℓ * (z.val : ℤ) : ℤ) : ZMod (ℓ * N)) := by rw [← h1, ← h2]
    _ = AddChar.zmod N ((P.val : ℤ) : ZMod N) ((z.val : ℤ) : ZMod N) :=
        zmod_intCast_mul_intCast _ _
    _ = AddChar.zmod N (coarseMomentum ℓ N P) z := by rw [h3, ← h4]

variable (ℓ N) in
/-- **The block chart of the fine torus** `(ℤ/ℓN)^ι ≃ (ℤ/N)^ι × (ℤ/ℓ)^ι`. -/
def piBlockEquiv (ι : Type*) : (ι → ZMod (ℓ * N)) ≃ (ι → ZMod N) × (ι → ZMod ℓ) :=
  (Equiv.piCongrRight fun _ ↦ blockEquiv ℓ N).trans
    (Equiv.arrowProdEquivProdArrow ι (fun _ ↦ ZMod N) fun _ ↦ ZMod ℓ)

variable {ι : Type*}

@[simp]
theorem piBlockEquiv_symm_apply (z : ι → ZMod N) (r : ι → ZMod ℓ) (μ : ι) :
    (piBlockEquiv ℓ N ι).symm (z, r) μ = (blockEquiv ℓ N).symm (z μ, r μ) :=
  rfl

/-- A coarse translation of the block chart is the fine translation by `ℓ w`. -/
theorem piBlockEquiv_symm_add (z w : ι → ZMod N) (r : ι → ZMod ℓ) :
    (piBlockEquiv ℓ N ι).symm (z + w, r) =
      (piBlockEquiv ℓ N ι).symm (z, r) + fun μ ↦ ((ℓ * (w μ).val : ℕ) : ZMod (ℓ * N)) := by
  funext μ
  simp only [piBlockEquiv_symm_apply, Pi.add_apply]
  exact blockEquiv_symm_add _ _ _

end Chart

/-! ### Fine characters as Bloch waves -/

section Waves

variable {ι : Type*} [Fintype ι]

/-- **The fine character on the block chart**:
`e_P(ℓ z + r) = e_{P mod N}(z) e_P(r)`. -/
theorem torusChar_piBlockEquiv_symm (P : ι → ZMod (ℓ * N)) (z : ι → ZMod N)
    (r : ι → ZMod ℓ) :
    torusChar (ℓ * N) P ((piBlockEquiv ℓ N ι).symm (z, r)) =
      torusChar N (fun μ ↦ coarseMomentum ℓ N (P μ)) z *
        torusChar (ℓ * N) P (fun μ ↦ ((r μ).val : ZMod (ℓ * N))) := by
  simp only [torusChar, piBlockEquiv_symm_apply, zmod_blockEquiv_symm, Circle.coe_mul,
    prod_mul_distrib]

variable (ℓ N) in
/-- **The fine momenta of the class of a coarse momentum** `p`: `P(p, m) = p̃ + N m`,
`m ∈ (ℤ/ℓ)^ι`, `p̃` the representative of `p` in `[0, N)`. -/
def classMomentum (p : ι → ZMod N) (m : ι → ZMod ℓ) : ι → ZMod (ℓ * N) :=
  fun μ ↦ (((p μ).val + N * (m μ).val : ℕ) : ZMod (ℓ * N))

omit [Fintype ι] [NeZero ℓ] in
/-- The class momenta coarse-grain to `p`. -/
theorem coarseMomentum_classMomentum (p : ι → ZMod N) (m : ι → ZMod ℓ) (μ : ι) :
    coarseMomentum ℓ N (classMomentum ℓ N p m μ) = p μ := by
  simp only [classMomentum, Nat.cast_add, Nat.cast_mul, map_add, map_mul, map_natCast,
    natCast_self, zero_mul, add_zero, natCast_zmod_val]

omit [Fintype ι] in
/-- **Every fine momentum is a class momentum of its coarse momentum.** -/
theorem exists_classMomentum_eq (P : ι → ZMod (ℓ * N)) :
    ∃ m, classMomentum ℓ N (fun μ ↦ coarseMomentum ℓ N (P μ)) m = P := by
  refine ⟨fun μ ↦ (((P μ).val / N : ℕ) : ZMod ℓ), funext fun μ ↦ ?_⟩
  have hq : (P μ).val / N < ℓ := (Nat.div_lt_iff_lt_mul (NeZero.pos N)).2 (P μ).val_lt
  have hc : (coarseMomentum ℓ N (P μ)).val = (P μ).val % N := by
    rw [coarseMomentum, castHom_apply, cast_eq_val, val_natCast]
  simp only [classMomentum, hc, val_natCast_of_lt hq, Nat.mod_add_div, natCast_zmod_val]

omit [Fintype ι] in
/-- **The class momenta of `p` are distinct**, direction by direction. -/
theorem eq_of_classMomentum_apply_eq {p : ι → ZMod N} {m m' : ι → ZMod ℓ} {μ : ι}
    (h : classMomentum ℓ N p m μ = classMomentum ℓ N p m' μ) : m μ = m' μ := by
  have hlt (j : ZMod ℓ) : (p μ).val + N * j.val < ℓ * N :=
    calc (p μ).val + N * j.val < N + N * j.val := Nat.add_lt_add_right (p μ).val_lt _
      _ = N * (j.val + 1) := by ring
      _ ≤ N * ℓ := Nat.mul_le_mul_left _ j.val_lt
      _ = ℓ * N := mul_comm _ _
  have h' := congrArg ZMod.val h
  simp only [classMomentum, val_natCast_of_lt (hlt _)] at h'
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (NeZero.pos N) (Nat.add_left_cancel h'))

variable (ℓ N) in
/-- **The fibre wave** `f_{p,m}(r) = e_{p̃}(r) e_m(r)` on the offsets `r ∈ (ℤ/ℓ)^ι` of a
block: the polarization of the fine character `e_{P(p,m)}` as a Bloch wave of `p`. -/
noncomputable def fibreWave (p : ι → ZMod N) (m r : ι → ZMod ℓ) : ℂ :=
  torusChar (ℓ * N) (fun μ ↦ ((p μ).val : ZMod (ℓ * N))) (fun μ ↦ ((r μ).val : ZMod (ℓ * N))) *
    torusChar ℓ m r

/-- The fine character of `P(p, m)` at an offset is the fibre wave. -/
theorem torusChar_classMomentum_offset (p : ι → ZMod N) (m r : ι → ZMod ℓ) :
    torusChar (ℓ * N) (classMomentum ℓ N p m) (fun μ ↦ ((r μ).val : ZMod (ℓ * N))) =
      fibreWave ℓ N p m r := by
  have hsplit : classMomentum ℓ N p m = (fun μ ↦ ((p μ).val : ZMod (ℓ * N))) +
      fun μ ↦ ((N * (m μ).val : ℕ) : ZMod (ℓ * N)) := by
    funext μ
    simp [classMomentum]
  rw [hsplit, torusChar_add_left, fibreWave]
  congr 1
  simp only [torusChar]
  refine prod_congr rfl fun μ _ ↦ ?_
  have hm : (m μ) = (((m μ).val : ℤ) : ZMod ℓ) := by simp
  have hr : (r μ) = (((r μ).val : ℤ) : ZMod ℓ) := by simp
  rw [show (((N * (m μ).val : ℕ)) : ZMod (ℓ * N)) =
      (((N * (m μ).val : ℕ) : ℤ) : ZMod (ℓ * N)) by simp,
    show (((r μ).val : ℕ) : ZMod (ℓ * N)) = ((((r μ).val : ℕ) : ℤ) : ZMod (ℓ * N)) by simp,
    AddChar.zmod_intCast]
  conv_rhs => rw [hm, hr, AddChar.zmod_intCast]
  congr 2
  have hℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne ℓ)
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  push_cast
  field_simp

/-- **The fine characters of a class are Bloch waves of `p`**:
`e_{P(p,m)}(ℓ z + r) = e_p(z) f_{p,m}(r)`. -/
theorem torusChar_classMomentum_piBlockEquiv_symm (p : ι → ZMod N) (m : ι → ZMod ℓ)
    (z : ι → ZMod N) (r : ι → ZMod ℓ) :
    torusChar (ℓ * N) (classMomentum ℓ N p m) ((piBlockEquiv ℓ N ι).symm (z, r)) =
      torusChar N p z * fibreWave ℓ N p m r := by
  rw [torusChar_piBlockEquiv_symm, torusChar_classMomentum_offset]
  congr 2
  funext μ
  exact coarseMomentum_classMomentum p m μ

theorem norm_fibreWave (p : ι → ZMod N) (m r : ι → ZMod ℓ) : ‖fibreWave ℓ N p m r‖ = 1 := by
  rw [fibreWave, norm_mul, norm_torusChar, norm_torusChar, one_mul]

variable [DecidableEq ι]

/-- **The fibre waves of a class are orthogonal**:
`∑_r \bar f_{p,m}(r) f_{p,m'}(r) = ℓ^d δ_{m m'}`. -/
theorem sum_star_fibreWave_mul_fibreWave (p : ι → ZMod N) (m m' : ι → ZMod ℓ) :
    ∑ r, star (fibreWave ℓ N p m r) * fibreWave ℓ N p m' r =
      if m = m' then (ℓ : ℂ) ^ Fintype.card ι else 0 := by
  have h : ∀ r, star (fibreWave ℓ N p m r) * fibreWave ℓ N p m' r =
      star (torusChar ℓ m r) * torusChar ℓ m' r := fun r ↦ by
    simp only [fibreWave, star_mul']
    have := star_torusChar_mul_self (fun μ ↦ ((p μ).val : ZMod (ℓ * N)))
      (fun μ ↦ ((r μ).val : ZMod (ℓ * N)))
    linear_combination (star (torusChar ℓ m r) * torusChar ℓ m' r) * this
  rw [sum_congr rfl fun r _ ↦ h r, sum_star_torusChar_mul_torusChar]

/-- **The fibre waves of a class are complete**:
`∑_m f_{p,m}(r) \bar f_{p,m}(r') = ℓ^d δ_{r r'}`. -/
theorem sum_fibreWave_mul_star_fibreWave (p : ι → ZMod N) (r r' : ι → ZMod ℓ) :
    ∑ m, fibreWave ℓ N p m r * star (fibreWave ℓ N p m r') =
      if r = r' then (ℓ : ℂ) ^ Fintype.card ι else 0 := by
  set tw : (ι → ZMod ℓ) → ℂ := fun r ↦
    torusChar (ℓ * N) (fun μ ↦ ((p μ).val : ZMod (ℓ * N))) (fun μ ↦ ((r μ).val : ZMod (ℓ * N)))
  have h : ∀ m, fibreWave ℓ N p m r * star (fibreWave ℓ N p m r') =
      tw r * star (tw r') * (star (torusChar ℓ r' m) * torusChar ℓ r m) := fun m ↦ by
    simp only [fibreWave, star_mul', tw]
    rw [torusChar_comm m r, torusChar_comm m r']
    ring
  rw [sum_congr rfl fun m _ ↦ h m, ← mul_sum, sum_star_torusChar_mul_torusChar]
  by_cases hrr : r = r'
  · subst hrr
    have : tw r * star (tw r) = 1 := by
      rw [mul_comm]; exact star_torusChar_mul_self _ _
    simp only [↓reduceIte]
    rw [this, one_mul]
  · simp only [Ne.symm hrr, hrr, ↓reduceIte, mul_zero]

/-- **The expansion in the fibre waves**: `c = ℓ^{-d} ∑_m ⟨f_{p,m}, c⟩ f_{p,m}`. -/
theorem sum_fibreCoeff_smul_fibreWave (p : ι → ZMod N) (c : (ι → ZMod ℓ) → ℂ) :
    ((ℓ : ℂ) ^ Fintype.card ι)⁻¹ • ∑ m, (∑ r, star (fibreWave ℓ N p m r) * c r) •
      fibreWave ℓ N p m = c := by
  funext r
  have hℓ : ((ℓ : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne ℓ))
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have e : ∑ m, (∑ r', star (fibreWave ℓ N p m r') * c r') * fibreWave ℓ N p m r =
      ∑ r', c r' * ∑ m, fibreWave ℓ N p m r * star (fibreWave ℓ N p m r') := by
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun r' _ ↦ sum_congr rfl fun m _ ↦ by ring
  rw [e]
  simp only [sum_fibreWave_mul_star_fibreWave, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  field_simp

end Waves

/-! ### Torus invariance on the block chart -/

section Invariance

variable {ι : Type*} {κ κ' : Type*}

variable (ℓ N ι κ) in
/-- The fine fields with fibre `κ` as coarse fields with fibre `(ℤ/ℓ)^ι × κ`. -/
def fineEquiv : (ι → ZMod (ℓ * N)) × κ ≃ (ι → ZMod N) × ((ι → ZMod ℓ) × κ) :=
  ((piBlockEquiv ℓ N ι).prodCongr (Equiv.refl κ)).trans (Equiv.prodAssoc _ _ _)

@[simp]
theorem fineEquiv_symm_apply (z : ι → ZMod N) (r : ι → ZMod ℓ) (i : κ) :
    (fineEquiv ℓ N ι κ).symm (z, (r, i)) = ((piBlockEquiv ℓ N ι).symm (z, r), i) :=
  rfl

/-- **Block-periodic matrices are torus invariant on the block chart**: if `T` commutes with the
fine translations by `ℓ w`, then `T` reindexed by the block chart is torus invariant. -/
theorem isTorusInvariant_submatrix_fineEquiv {α : Type*}
    (T : Matrix ((ι → ZMod (ℓ * N)) × κ) ((ι → ZMod (ℓ * N)) × κ') α)
    (hT : ∀ (w : ι → ZMod N) x y i j,
      T (x + (fun μ ↦ ((ℓ * (w μ).val : ℕ) : ZMod (ℓ * N))), i)
        (y + (fun μ ↦ ((ℓ * (w μ).val : ℕ) : ZMod (ℓ * N))), j) = T (x, i) (y, j)) :
    (T.submatrix (fineEquiv ℓ N ι κ).symm (fineEquiv ℓ N ι κ').symm).IsTorusInvariant := by
  rintro z z' w ⟨r, i⟩ ⟨r', j⟩
  simp only [Matrix.submatrix_apply, fineEquiv_symm_apply, piBlockEquiv_symm_add]
  exact hT w _ _ i j

/-- **Coarse-fine block-periodic matrices are torus invariant**: if
`T ((z + w, i), (y + ℓ w, j)) = T ((z, i), (y, j))`, then `T` reindexed on its columns by the
block chart is torus invariant. -/
theorem isTorusInvariant_submatrix_fineEquiv_right {α : Type*}
    (T : Matrix ((ι → ZMod N) × κ) ((ι → ZMod (ℓ * N)) × κ') α)
    (hT : ∀ (w : ι → ZMod N) z y i j,
      T (z + w, i) (y + (fun μ ↦ ((ℓ * (w μ).val : ℕ) : ZMod (ℓ * N))), j) = T (z, i) (y, j)) :
    (T.submatrix id (fineEquiv ℓ N ι κ').symm).IsTorusInvariant := by
  rintro z z' w i ⟨r', j⟩
  simp only [Matrix.submatrix_apply, id, fineEquiv_symm_apply, piBlockEquiv_symm_add]
  exact hT w _ _ i j

/-- **Fine-coarse block-periodic matrices are torus invariant** (rows on the block chart). -/
theorem isTorusInvariant_submatrix_fineEquiv_left {α : Type*}
    (T : Matrix ((ι → ZMod (ℓ * N)) × κ) ((ι → ZMod N) × κ') α)
    (hT : ∀ (w : ι → ZMod N) x z i j,
      T (x + (fun μ ↦ ((ℓ * (w μ).val : ℕ) : ZMod (ℓ * N))), i) (z + w, j) = T (x, i) (z, j)) :
    (T.submatrix (fineEquiv ℓ N ι κ).symm id).IsTorusInvariant := by
  rintro z z' w ⟨r, i⟩ j
  simp only [Matrix.submatrix_apply, id, fineEquiv_symm_apply, piBlockEquiv_symm_add]
  exact hT w _ _ i j

end Invariance

/-! ### Bloch waves on the block chart -/

section ChartWaves

open Matrix

variable {ι : Type*} [Fintype ι] {κ : Type*}

/-- **The Bloch waves are injective in the polarization.** -/
theorem blochWave_injective {M : ℕ} [NeZero M] (p : ι → ZMod M) :
    Function.Injective (blochWave (m := κ) p) := fun c d h ↦ by
  funext i
  simpa [blochWave_apply, torusChar_zero_right] using congrFun h (0, i)

/-- **The fine characters of a class are Bloch waves on the block chart**: the Bloch wave of `p`
with polarization `f_{p,m} ⊗ a` is the fine wave `e_{P(p,m)} ⊗ a` read on the block chart. -/
theorem blochWave_fibreWave (p : ι → ZMod N) (m : ι → ZMod ℓ) (a : κ → ℂ)
    (x : ι → ZMod (ℓ * N)) (i : κ) :
    blochWave p (fun ri : (ι → ZMod ℓ) × κ ↦ fibreWave ℓ N p m ri.1 * a ri.2)
        (fineEquiv ℓ N ι κ (x, i)) =
      torusChar (ℓ * N) (classMomentum ℓ N p m) x * a i := by
  obtain ⟨⟨z, r⟩, rfl⟩ := (piBlockEquiv ℓ N ι).symm.surjective x
  have h : fineEquiv ℓ N ι κ ((piBlockEquiv ℓ N ι).symm (z, r), i) = (z, (r, i)) := by
    rw [← fineEquiv_symm_apply, Equiv.apply_symm_apply]
  rw [h, blochWave_apply, torusChar_classMomentum_piBlockEquiv_symm]
  ring

variable [DecidableEq ι]

variable (ℓ N) in
/-- **The fibre coefficients** `A_m(i) = ∑_r \bar f_{p,m}(r) c(r, i)` of a polarization `c` on the
fibre `(ℤ/ℓ)^ι × κ`. -/
noncomputable def fibreCoeff (p : ι → ZMod N) (c : (ι → ZMod ℓ) × κ → ℂ) (m : ι → ZMod ℓ)
    (i : κ) : ℂ :=
  ∑ r, star (fibreWave ℓ N p m r) * c (r, i)

/-- **The expansion of a polarization in the fibre waves**:
`c = ℓ^{-d} ∑_m f_{p,m} ⊗ A_m`. -/
theorem sum_fibreWave_fibreCoeff (p : ι → ZMod N) (c : (ι → ZMod ℓ) × κ → ℂ) :
    ((ℓ : ℂ) ^ Fintype.card ι)⁻¹ • ∑ m, (fun ri : (ι → ZMod ℓ) × κ ↦
      fibreWave ℓ N p m ri.1 * fibreCoeff ℓ N p c m ri.2) = c := by
  funext ⟨r, i⟩
  have h := congrFun (sum_fibreCoeff_smul_fibreWave (ℓ := ℓ) (N := N) p fun r ↦ c (r, i)) r
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at h ⊢
  rw [← h]
  congr 1
  exact sum_congr rfl fun m _ ↦ by rw [fibreCoeff, mul_comm]

/-- **Parseval on the fibre**: `⟨∑_m f_{p,m} ⊗ b_m, ∑_m f_{p,m} ⊗ b'_m⟩ = ℓ^d ∑_m ⟨b_m, b'_m⟩`. -/
theorem star_sum_fibreWave_dotProduct_sum_fibreWave [Fintype κ] (p : ι → ZMod N)
    (b b' : (ι → ZMod ℓ) → κ → ℂ) :
    star (∑ m, fun ri : (ι → ZMod ℓ) × κ ↦ fibreWave ℓ N p m ri.1 * b m ri.2) ⬝ᵥ
        (∑ m, fun ri : (ι → ZMod ℓ) × κ ↦ fibreWave ℓ N p m ri.1 * b' m ri.2) =
      (ℓ : ℂ) ^ Fintype.card ι * ∑ m, star (b m) ⬝ᵥ b' m := by
  have hpair (m n : ι → ZMod ℓ) :
      star (fun ri : (ι → ZMod ℓ) × κ ↦ fibreWave ℓ N p m ri.1 * b m ri.2) ⬝ᵥ
        (fun ri : (ι → ZMod ℓ) × κ ↦ fibreWave ℓ N p n ri.1 * b' n ri.2) =
      (∑ r, star (fibreWave ℓ N p m r) * fibreWave ℓ N p n r) * (star (b m) ⬝ᵥ b' n) := by
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, star_mul', sum_mul_sum]
    exact sum_congr rfl fun r _ ↦ sum_congr rfl fun i _ ↦ by ring
  rw [star_sum, sum_dotProduct]
  simp only [dotProduct_sum, hpair, sum_star_fibreWave_mul_fibreWave, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, mul_sum]

theorem fibreCoeff_smul (p : ι → ZMod N) (k : ℂ) (c : (ι → ZMod ℓ) × κ → ℂ) (m : ι → ZMod ℓ) :
    fibreCoeff ℓ N p (k • c) m = k • fibreCoeff ℓ N p c m := by
  funext i
  simp only [fibreCoeff, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun r _ ↦ by ring

/-- **The fibre coefficients of a fibre-wave sum**: `A_m(∑_n f_{p,n} ⊗ b_n) = ℓ^d b_m`. -/
theorem fibreCoeff_sum_fibreWave (p : ι → ZMod N) (b : (ι → ZMod ℓ) → κ → ℂ)
    (m : ι → ZMod ℓ) :
    fibreCoeff ℓ N p (∑ n, fun ri : (ι → ZMod ℓ) × κ ↦ fibreWave ℓ N p n ri.1 * b n ri.2) m =
      (ℓ : ℂ) ^ Fintype.card ι • b m := by
  funext i
  simp only [fibreCoeff, Finset.sum_apply, mul_sum, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]
  simp only [← mul_assoc, ← sum_mul, sum_star_fibreWave_mul_fibreWave, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ↓reduceIte]

/-- **Parseval in the fibre coefficients**: `⟨v, w⟩ = ℓ^{-d} ∑_m ⟨A_m(v), A_m(w)⟩`. -/
theorem star_dotProduct_eq_sum_fibreCoeff [Fintype κ] (p : ι → ZMod N)
    (v w : (ι → ZMod ℓ) × κ → ℂ) :
    star v ⬝ᵥ w = ((ℓ : ℂ) ^ Fintype.card ι)⁻¹ *
      ∑ m, star (fibreCoeff ℓ N p v m) ⬝ᵥ fibreCoeff ℓ N p w m := by
  have hℓ : ((ℓ : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne ℓ))
  have hk : star ((ℓ : ℂ) ^ Fintype.card ι)⁻¹ = ((ℓ : ℂ) ^ Fintype.card ι)⁻¹ := by simp
  conv_lhs => rw [← sum_fibreWave_fibreCoeff (ℓ := ℓ) (N := N) p v,
    ← sum_fibreWave_fibreCoeff (ℓ := ℓ) (N := N) p w]
  rw [star_smul, smul_dotProduct, dotProduct_smul, star_sum_fibreWave_dotProduct_sum_fibreWave,
    hk, smul_eq_mul, smul_eq_mul, ← mul_assoc ((ℓ : ℂ) ^ Fintype.card ι)⁻¹
      ((ℓ : ℂ) ^ Fintype.card ι), inv_mul_cancel₀ hℓ, one_mul]

variable {κ' : Type*} [Fintype κ]

/-- **A matrix diagonal on the fibre waves acts on the fibre coefficients**: if
`X (f_{p,n} ⊗ a) = f_{p,n} ⊗ S_n a` for all `n` and `a`, then `A_m(X c) = S_m (A_m(c))`. -/
theorem fibreCoeff_mulVec (p : ι → ZMod N) (X : Matrix ((ι → ZMod ℓ) × κ') ((ι → ZMod ℓ) × κ) ℂ)
    (S : (ι → ZMod ℓ) → (κ → ℂ) → κ' → ℂ)
    (hX : ∀ n a, X *ᵥ (fun ri : (ι → ZMod ℓ) × κ ↦ fibreWave ℓ N p n ri.1 * a ri.2) =
      fun ri ↦ fibreWave ℓ N p n ri.1 * S n a ri.2)
    (c : (ι → ZMod ℓ) × κ → ℂ) (m : ι → ZMod ℓ) :
    fibreCoeff ℓ N p (X *ᵥ c) m = S m (fibreCoeff ℓ N p c m) := by
  have hℓ : ((ℓ : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne ℓ))
  conv_lhs => rw [← sum_fibreWave_fibreCoeff (ℓ := ℓ) (N := N) p c]
  rw [mulVec_smul, mulVec_sum]
  simp only [hX]
  rw [fibreCoeff_smul, fibreCoeff_sum_fibreWave, smul_smul, inv_mul_cancel₀ hℓ, one_smul]

/-- **A matrix from the fibre that is diagonal on the fibre waves**: if
`X (f_{p,n} ⊗ a) = S_n a`, then `X c = ℓ^{-d} ∑_m S_m (A_m(c))`. -/
theorem mulVec_eq_sum_fibreCoeff (p : ι → ZMod N) (X : Matrix κ' ((ι → ZMod ℓ) × κ) ℂ)
    (S : (ι → ZMod ℓ) → (κ → ℂ) → κ' → ℂ)
    (hX : ∀ n a, X *ᵥ (fun ri : (ι → ZMod ℓ) × κ ↦ fibreWave ℓ N p n ri.1 * a ri.2) = S n a)
    (c : (ι → ZMod ℓ) × κ → ℂ) :
    X *ᵥ c = ((ℓ : ℂ) ^ Fintype.card ι)⁻¹ • ∑ m, S m (fibreCoeff ℓ N p c m) := by
  conv_lhs => rw [← sum_fibreWave_fibreCoeff (ℓ := ℓ) (N := N) p c]
  rw [mulVec_smul, mulVec_sum]
  simp only [hX]

variable [Fintype κ'] [DecidableEq κ]

/-- **The adjoint of a matrix diagonal on the fibre waves**: if `X (f_{p,n} ⊗ a) = f_{p,n} ⊗ S_n a`,
then `A_m(X* y)_i = ∑_j \bar{(S_m δ_i)_j} A_m(y)_j`. -/
theorem fibreCoeff_conjTranspose_mulVec (p : ι → ZMod N)
    (X : Matrix ((ι → ZMod ℓ) × κ') ((ι → ZMod ℓ) × κ) ℂ) (S : (ι → ZMod ℓ) → (κ → ℂ) → κ' → ℂ)
    (hX : ∀ n a, X *ᵥ (fun ri : (ι → ZMod ℓ) × κ ↦ fibreWave ℓ N p n ri.1 * a ri.2) =
      fun ri ↦ fibreWave ℓ N p n ri.1 * S n a ri.2)
    (y : (ι → ZMod ℓ) × κ' → ℂ) (m : ι → ZMod ℓ) (i : κ) :
    fibreCoeff ℓ N p (Xᴴ *ᵥ y) m i =
      ∑ j, star (S m (Pi.single i 1) j) * fibreCoeff ℓ N p y m j := by
  have key (r' : ι → ZMod ℓ) (j : κ') :
      ∑ r, X (r', j) (r, i) * fibreWave ℓ N p m r =
        fibreWave ℓ N p m r' * S m (Pi.single i 1) j := by
    have h := congrFun (hX m (Pi.single i 1)) (r', j)
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one,
      mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] at h
    exact h
  calc fibreCoeff ℓ N p (Xᴴ *ᵥ y) m i
      = ∑ r', ∑ j, star (∑ r, X (r', j) (r, i) * fibreWave ℓ N p m r) * y (r', j) := by
        simp only [fibreCoeff, mulVec, dotProduct, conjTranspose_apply, Fintype.sum_prod_type,
          star_sum, star_mul', sum_mul, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun r' _ ↦ ?_
        rw [sum_comm]
        exact sum_congr rfl fun j _ ↦ sum_congr rfl fun r _ ↦ by ring
    _ = ∑ r', ∑ j, star (fibreWave ℓ N p m r' * S m (Pi.single i 1) j) * y (r', j) := by
        simp only [key]
    _ = ∑ j, star (S m (Pi.single i 1) j) * fibreCoeff ℓ N p y m j := by
        simp only [fibreCoeff, star_mul', mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ ↦ sum_congr rfl fun r' _ ↦ by ring

/-- **The adjoint of a matrix from the fibre diagonal on the fibre waves**: if
`X (f_{p,n} ⊗ a) = S_n a`, then `A_m(X* s)_i = ∑_j \bar{(S_m δ_i)_j} s_j`. -/
theorem fibreCoeff_conjTranspose_mulVec_of_eq (p : ι → ZMod N)
    (X : Matrix κ' ((ι → ZMod ℓ) × κ) ℂ) (S : (ι → ZMod ℓ) → (κ → ℂ) → κ' → ℂ)
    (hX : ∀ n a, X *ᵥ (fun ri : (ι → ZMod ℓ) × κ ↦ fibreWave ℓ N p n ri.1 * a ri.2) = S n a)
    (s : κ' → ℂ) (m : ι → ZMod ℓ) (i : κ) :
    fibreCoeff ℓ N p (Xᴴ *ᵥ s) m i = ∑ j, star (S m (Pi.single i 1) j) * s j := by
  have key (j : κ') : ∑ r, X j (r, i) * fibreWave ℓ N p m r = S m (Pi.single i 1) j := by
    have h := congrFun (hX m (Pi.single i 1)) j
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one,
      mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] at h
    exact h
  calc fibreCoeff ℓ N p (Xᴴ *ᵥ s) m i
      = ∑ j, star (∑ r, X j (r, i) * fibreWave ℓ N p m r) * s j := by
        simp only [fibreCoeff, mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul',
          sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ ↦ sum_congr rfl fun r _ ↦ by ring
    _ = ∑ j, star (S m (Pi.single i 1) j) * s j := by
        simp only [key]

end ChartWaves

end ZMod

namespace Matrix

open ZMod

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M] {m m' : Type*} [Fintype m']

/-- **The Bloch symbol from the action on one Bloch wave**: if `T w_p(c) = w_p(d)`, then
`T̂_p c = d`. -/
theorem IsTorusInvariant.blochSymbol_mulVec_eq
    {T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') ℂ} (hT : T.IsTorusInvariant)
    {p : ι → ZMod M} {c : m' → ℂ} {d : m → ℂ} (h : T *ᵥ blochWave p c = blochWave p d) :
    T.blochSymbol p *ᵥ c = d :=
  blochWave_injective p (by rw [← hT.mulVec_blochWave, h])

end Matrix
