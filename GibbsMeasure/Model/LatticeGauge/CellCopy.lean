/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Chessboard
public import GibbsMeasure.Model.LatticeGauge.WilsonSymmetry
public import GibbsMeasure.Mathlib.MeasureTheory.Group.Prod

/-!
# The copies of a cell observable

On `(ℤ/2Nℓ)^d`, tiled by the cells `ℓ c + {0, …, ℓ - 1}^d`, `c ∈ (ℤ/2N)^d`, the cell-reflection
group of [Y] §3.5 maps the cell `c₀` onto the cell `c` by the lattice isometry `cellMap ℓ c₀ c`:
in each direction a translation by `ℓ (c - c₀)` if `c - c₀` is even there, a reflection reversing
the positions in the cell if it is odd. It is a cubical bijection with the signs
`(-1)^{c_k - c₀_k}` (`cellMap_add_single`), so it acts on gauge fields
(`cubicalTransformation`).

* `tauPow_blockReflAt_starReflAt`: the iterated block reflections of the chessboard estimate
  act on the half-link stars of a cell by reflecting the positions and exchanging the two
  half-links in the odd directions.
* `cellGlue_tauPow_blockView`: **the half-link copy is the transported field** ([Y] Lemma 3.12
  (ii), first half): reading the stars of the cell `c` through the block reflections `τ^{c-c₀}`
  as stars of `c₀` and gluing gives the gauge field `U ∘ ω` of [Y], `ω = cellMap ℓ c₀ c`, on the
  links of `c₀`.
* `chessCopy_cellGlue_eq_cellCopy`: hence the chessboard copy of a cell observable `F` based at
  `c₀` is [Y]'s copy `F^{[c]} = (F (U ∘ ω))^{⟨sg ω⟩}` (`cellCopy`).
* `cellCopy_exp_plaquetteSource`: for the Wilson exponential `F = e^{A(w)}`,
  `A(w, U) = ∑ₚ w(p) f(U_p)`, the copy is `e^{A(u^{⟨sg ω⟩})}` with `u = w ∘ ω⁻¹` on plaquettes
  ([Y] Lemma 3.12 (ii)).
* `prod_cellCopy_exp_plaquetteSource`: the product of the copies over all cells is
  `e^{A(w^{ch})}`, `w^{ch} = ∑_c u_c^{⟨sg⟩}` (`periodisedWeight`), so the chessboard value of
  `e^{A(w)}` is a partition function with the periodised source.
* `integral_prod_sub_blockView_eq`: the chessboard value of the copies based at `c₀` equals that
  of the copies based at the origin cell, by the periodicity of the measure.
* `norm_integral_mul_exp_pow_le_of_cellLinks_cellCopy`: **[Y] Proposition 6.2 (i) on the links**:
  `‖∫ F w‖^{|𝒞|} ≤ Re ∫ (∏_c F^{[c]}) w · (∫ w)^{|𝒞| - 1}` for the Wilson weight `w` and a
  bounded observable `F` of the links of one cell, the copies being [Y]'s.

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §3.5 (cells, Lemma 3.8, the copies (k1)–(k3)),
  §3.6 (Lemma 3.12), §6.1 (Proposition 6.2).
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ComplexConjugate

namespace LatticeGauge

variable {G : Type*} {d N ℓ : ℕ}

/-! ### The iterated block reflections on half-link stars -/

/-- Reflect the positions of a cell in the directions where `i` is odd. -/
def parityPosRefl (i : Fin d → ZMod (2 * N)) (r : Fin d → Fin ℓ) : Fin d → Fin ℓ :=
  fun k ↦ if Even (i k).val then r k else Fin.rev (r k)

/-- Exchange the two half-links of a star in the directions where `i` is odd. -/
def paritySwap (i : Fin d → ZMod (2 * N)) : Fin d ⊕ Fin d → Fin d ⊕ Fin d :=
  Sum.elim (fun μ ↦ if Even (i μ).val then .inl μ else .inr μ)
    (fun μ ↦ if Even (i μ).val then .inr μ else .inl μ)

/-- The first `m` iterated block reflections. -/
theorem foldl_blockReflAt_starReflAt [MeasurableSpace G] (i : Fin d → ZMod (2 * N)) :
    ∀ (m : ℕ) (hm : m ≤ d) (ζ : (Fin d → Fin ℓ) → Fin d ⊕ Fin d → G) (r : Fin d → Fin ℓ),
      Fin.foldl m (fun x (k : Fin m) ↦ GibbsMeasure.spinIterate
        (GibbsMeasure.blockReflAt ℓ starReflAt (Fin.castLE hm k)) (i (Fin.castLE hm k)) x) ζ r =
      ζ (fun k ↦ if k.val < m ∧ ¬ Even (i k).val then Fin.rev (r k) else r k) ∘
        Sum.elim (fun μ ↦ if μ.val < m ∧ ¬ Even (i μ).val then .inr μ else .inl μ)
          (fun μ ↦ if μ.val < m ∧ ¬ Even (i μ).val then .inl μ else .inr μ)
  | 0, _, ζ, r => by
      funext s
      rcases s with μ | μ <;> simp
  | m + 1, hm, ζ, r => by
      rw [Fin.foldl_succ_last]
      have ih := foldl_blockReflAt_starReflAt i m (Nat.le_of_succ_le hm)
      have hcast : ∀ k : Fin m, Fin.castLE hm k.castSucc = Fin.castLE (Nat.le_of_succ_le hm) k :=
        fun k ↦ Fin.ext rfl
      simp only [hcast]
      set K : Fin d := Fin.castLE hm (Fin.last m) with hK
      have hKv : K.val = m := rfl
      have hne : ∀ k : Fin d, k ≠ K → (k.val < m + 1 ↔ k.val < m) := fun k hk ↦ by
        have : k.val ≠ m := fun h ↦ hk (Fin.ext (h.trans hKv.symm))
        omega
      by_cases he : Even (i K).val
      · rw [GibbsMeasure.spinIterate, ite_eq_left he, ih]
        have hA : (fun k : Fin d ↦ if k.val < m ∧ ¬ Even (i k).val then Fin.rev (r k) else r k) =
            fun k ↦ if k.val < m + 1 ∧ ¬ Even (i k).val then Fin.rev (r k) else r k := by
          funext k
          by_cases hk : k = K
          · subst hk; simp [hKv, he]
          · simp only [hne k hk]
        have hB : (Sum.elim (fun μ : Fin d ↦ if μ.val < m ∧ ¬ Even (i μ).val then .inr μ
              else (.inl μ : Fin d ⊕ Fin d))
            (fun μ ↦ if μ.val < m ∧ ¬ Even (i μ).val then .inl μ else .inr μ)) =
            Sum.elim (fun μ ↦ if μ.val < m + 1 ∧ ¬ Even (i μ).val then .inr μ else .inl μ)
              (fun μ ↦ if μ.val < m + 1 ∧ ¬ Even (i μ).val then .inl μ else .inr μ) := by
          funext s
          rcases s with μ | μ <;> by_cases hμ : μ = K
          · subst hμ; simp [hKv, he]
          · simp only [Sum.elim_inl, hne μ hμ]
          · subst hμ; simp [hKv, he]
          · simp only [Sum.elim_inr, hne μ hμ]
        rw [hA, hB]
      · rw [GibbsMeasure.spinIterate, ite_eq_right he, GibbsMeasure.blockReflAt_apply,
          starReflAt_apply, ih]
        have hA : (fun k : Fin d ↦ if k.val < m ∧ ¬ Even (i k).val then
              Fin.rev (Function.update r K (Fin.rev (r K)) k) else Function.update r K
                (Fin.rev (r K)) k) =
            fun k ↦ if k.val < m + 1 ∧ ¬ Even (i k).val then Fin.rev (r k) else r k := by
          funext k
          by_cases hk : k = K
          · subst hk; simp [hKv, he]
          · simp only [Function.update_of_ne hk, hne k hk]
        rw [hA]
        funext s
        simp only [Function.comp_apply]
        congr 1
        rcases s with μ | μ <;> by_cases hμ : μ = K
        · subst hμ; simp [hKv, he]
        · rw [Equiv.swap_apply_of_ne_of_ne (by simp [hμ]) (by simp)]
          simp only [Sum.elim_inl, hne μ hμ]
        · subst hμ; simp [hKv, he]
        · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hμ])]
          simp only [Sum.elim_inr, hne μ hμ]

/-- **The iterated block reflections on half-link stars**: `τ^i` reflects the positions of a cell
and exchanges the two half-links in the directions where `i` is odd. -/
theorem tauPow_blockReflAt_starReflAt [MeasurableSpace G] (i : Fin d → ZMod (2 * N))
    (ζ : (Fin d → Fin ℓ) → Fin d ⊕ Fin d → G) (r : Fin d → Fin ℓ) :
    GibbsMeasure.tauPow (GibbsMeasure.blockReflAt ℓ starReflAt) i ζ r =
      ζ (parityPosRefl i r) ∘ paritySwap i := by
  have h := foldl_blockReflAt_starReflAt (G := G) (ℓ := ℓ) i d le_rfl ζ r
  have hc : ∀ k : Fin d, Fin.castLE (le_refl d) k = k := fun k ↦ Fin.ext rfl
  simp only [hc] at h
  rw [GibbsMeasure.tauPow, h]
  have hA : (fun k : Fin d ↦ if k.val < d ∧ ¬ Even (i k).val then Fin.rev (r k) else r k) =
      parityPosRefl i r := by
    funext k
    simp only [parityPosRefl, k.isLt, true_and]
    split_ifs <;> rfl
  have hB : (Sum.elim (fun μ : Fin d ↦ if μ.val < d ∧ ¬ Even (i μ).val then .inr μ
        else (.inl μ : Fin d ⊕ Fin d))
      (fun μ ↦ if μ.val < d ∧ ¬ Even (i μ).val then .inl μ else .inr μ)) = paritySwap i := by
    funext s
    rcases s with μ | μ <;> simp only [paritySwap, Sum.elim_inl, Sum.elim_inr, μ.isLt,
      true_and] <;> split_ifs <;> rfl
  rw [hA, hB]

/-! ### The cell map -/

/-- In `ZMod (2N)`, `b - a` and `a - b` have the same parity. -/
theorem even_val_sub_comm [NeZero N] (a b : ZMod (2 * N)) :
    Even (b - a).val ↔ Even (a - b).val := by
  rcases eq_or_ne (b - a) 0 with h | h
  · have h' : a - b = 0 := by rw [← neg_sub, h, neg_zero]
    rw [h, h']
  · have : NeZero (b - a) := ⟨h⟩
    have hlt := ZMod.val_lt (b - a)
    rw [show a - b = -(b - a) by ring, ZMod.val_neg_of_ne_zero, Nat.even_sub hlt.le]
    simp

/-- One coordinate of the cell map: carry the cell `a` of `ℤ/2Nℓ` onto the cell `b`, by the
translation by `ℓ (b - a)` if `b - a` is even, by the reflection `x ↦ ℓ a + ℓ b + ℓ - 1 - x`
reversing the positions if it is odd. -/
def cellCoord (ℓ : ℕ) (a b : ZMod (2 * N)) (x : ZMod (2 * (N * ℓ))) : ZMod (2 * (N * ℓ)) :=
  if Even (b - a).val then x + ((ℓ * (b - a).val : ℕ) : ZMod (2 * (N * ℓ)))
  else ((ℓ * a.val + ℓ * b.val + (ℓ - 1) : ℕ) : ZMod (2 * (N * ℓ))) - x

theorem cellCoord_blockSite [NeZero N] [NeZero ℓ] (a b : ZMod (2 * N)) (r : Fin ℓ) :
    cellCoord ℓ a b (GibbsMeasure.blockSite N ℓ a r) =
      GibbsMeasure.blockSite N ℓ b (if Even (b - a).val then r else Fin.rev r) := by
  unfold cellCoord
  split_ifs with h
  · have := GibbsMeasure.blockSite_sub_blockShift (N := N) (ℓ := ℓ) b (b - a) r
    rw [sub_sub_cancel] at this
    rw [← this, sub_add_cancel]
  · have hr := r.isLt
    simp only [GibbsMeasure.blockSite, Fin.val_rev]
    rw [sub_eq_iff_eq_add]
    push_cast [show r.val + 1 ≤ ℓ by omega, show 1 ≤ ℓ by omega]
    ring

theorem cellCoord_cellCoord [NeZero N] (a b : ZMod (2 * N)) (x : ZMod (2 * (N * ℓ))) :
    cellCoord ℓ b a (cellCoord ℓ a b x) = x := by
  unfold cellCoord
  by_cases h : Even (b - a).val
  · have h' : Even (a - b).val := (even_val_sub_comm a b).1 h
    rw [ite_eq_left h', ite_eq_left h, add_assoc, ← Nat.cast_add, ← mul_add]
    have hz : (((b - a).val + (a - b).val : ℕ) : ZMod (2 * N)) = 0 := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hz
    rw [hq, (ZMod.natCast_eq_zero_iff _ _).2 ⟨q, by ring⟩, add_zero]
  · have h' : ¬ Even (a - b).val := fun h' ↦ h ((even_val_sub_comm a b).2 h')
    rw [ite_eq_right h', ite_eq_right h, add_comm (ℓ * b.val), sub_sub_cancel]

/-- The sign of the cell map in one direction. -/
def cellSign (c₀ c : Fin d → ZMod (2 * N)) (k : Fin d) : ℤˣ :=
  if Even (c k - c₀ k).val then 1 else -1

theorem cellCoord_add_one [NeZero N] (a b : ZMod (2 * N)) (x : ZMod (2 * (N * ℓ))) :
    cellCoord ℓ a b (x + 1) =
      cellCoord ℓ a b x + ((if Even (b - a).val then 1 else -1 : ℤˣ) : ℤ) := by
  unfold cellCoord
  split_ifs <;> push_cast <;> ring

variable [NeZero N]

/-- **The cell map** `ω = cellMap ℓ c₀ c` of [Y] §3.5, the element of the cell-reflection group
carrying the cell `c₀` onto the cell `c`: coordinatewise `cellCoord`. -/
def cellMap (ℓ : ℕ) (c₀ c : Fin d → ZMod (2 * N)) :
    (Fin d → ZMod (2 * (N * ℓ))) ≃ (Fin d → ZMod (2 * (N * ℓ))) where
  toFun x k := cellCoord ℓ (c₀ k) (c k) (x k)
  invFun x k := cellCoord ℓ (c k) (c₀ k) (x k)
  left_inv _ := funext fun _ ↦ cellCoord_cellCoord _ _ _
  right_inv _ := funext fun _ ↦ cellCoord_cellCoord _ _ _

theorem cellMap_apply (c₀ c : Fin d → ZMod (2 * N)) (x : Fin d → ZMod (2 * (N * ℓ))) (k : Fin d) :
    cellMap ℓ c₀ c x k = cellCoord ℓ (c₀ k) (c k) (x k) :=
  rfl

theorem cellMap_symm (c₀ c : Fin d → ZMod (2 * N)) :
    (cellMap ℓ c₀ c).symm = cellMap ℓ c c₀ :=
  rfl

/-- **The cell map is cubical**: `ω (x + e_i) = ω x + s_i e_i`, `s_i = (-1)^{c_i - c₀_i}`. -/
theorem cellMap_add_single (c₀ c : Fin d → ZMod (2 * N)) (x : Fin d → ZMod (2 * (N * ℓ)))
    (i : Fin d) :
    cellMap ℓ c₀ c (x + Pi.single i 1) =
      cellMap ℓ c₀ c x + ((cellSign c₀ c i : ℤˣ) : ℤ) • Pi.single i 1 := by
  funext k
  simp only [cellMap_apply, Pi.add_apply, Pi.smul_apply]
  by_cases hk : k = i
  · subst hk
    simp only [Pi.single_eq_same]
    rw [cellCoord_add_one, cellSign, zsmul_eq_mul, mul_one]
  · simp only [Pi.single_eq_of_ne hk, add_zero, smul_zero]

theorem cellMap_blockSite [NeZero ℓ] (c₀ c : Fin d → ZMod (2 * N)) (r : Fin d → Fin ℓ) :
    cellMap ℓ c₀ c (fun k ↦ GibbsMeasure.blockSite N ℓ (c₀ k) (r k)) =
      fun k ↦ GibbsMeasure.blockSite N ℓ (c k) (parityPosRefl (c - c₀) r k) := by
  funext k
  rw [cellMap_apply, cellCoord_blockSite]
  rfl

/-! ### The half-link copy is the transported field -/

variable [Group G]

omit [NeZero N] in
theorem blockSite_injective [NeZero ℓ] (c : Fin d → ZMod (2 * N)) [NeZero N] :
    Function.Injective fun r : Fin d → Fin ℓ ↦ fun m ↦ GibbsMeasure.blockSite N ℓ (c m) (r m) := by
  intro r r' h
  funext m
  have hm := congrArg ZMod.val (congrFun h m)
  rw [GibbsMeasure.val_blockSite, GibbsMeasure.val_blockSite] at hm
  exact Fin.ext (by omega)

/-- The glued field of a cell at a link with given positions of its ends. -/
theorem cellGlue_of_blockSite [NeZero ℓ] (c : Fin d → ZMod (2 * N))
    (e : (Fin d → Fin ℓ) → Fin d ⊕ Fin d → G) {l : LatticeLink (Fin d → ZMod (2 * (N * ℓ))) (Fin d)}
    {r r' : Fin d → Fin ℓ} (h₁ : l.site = fun m ↦ GibbsMeasure.blockSite N ℓ (c m) (r m))
    (h₂ : l.site + Pi.single l.dir 1 = fun m ↦ GibbsMeasure.blockSite N ℓ (c m) (r' m)) :
    cellGlue c e l = (e r (.inl l.dir))⁻¹ * e r' (.inr l.dir) := by
  have hl : l ∈ cellLinks ℓ c := ⟨r, r', h₁, h₂⟩
  obtain ⟨h₁', h₂'⟩ := hl.choose_spec.choose_spec
  have e₁ := blockSite_injective c (h₁'.symm.trans h₁)
  have e₂ := blockSite_injective c (h₂'.symm.trans h₂)
  rw [cellGlue, dite_eq_left hl]
  exact congrArg₂ (fun a b ↦ (e a (.inl l.dir))⁻¹ * e b (.inr l.dir)) e₁ e₂

variable [MeasurableSpace G] [MeasurableInv G]

/-- **[Y]'s transported field** `U ∘ ω`, `ω = cellMap ℓ c₀ c`: the field moved by the inverse cell
map `cellMap ℓ c c₀` as a cubical bijection. -/
def cellTransport (ℓ : ℕ) (c₀ c : Fin d → ZMod (2 * N))
    (U : LatticeLink (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → G) :
    LatticeLink (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → G :=
  (cubicalTransformation (G := G) (Pi.single · 1) (cellMap ℓ c c₀) (Equiv.refl _)
    (cellSign c c₀)).toFun U

theorem cellTransport_apply (c₀ c : Fin d → ZMod (2 * N))
    (U : LatticeLink (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → G)
    (l : LatticeLink (Fin d → ZMod (2 * (N * ℓ))) (Fin d)) :
    cellTransport ℓ c₀ c U l =
      if Even (c l.dir - c₀ l.dir).val then U ⟨cellMap ℓ c₀ c l.site, l.dir⟩
      else (U ⟨cellMap ℓ c₀ c (l.site + Pi.single l.dir 1), l.dir⟩)⁻¹ := by
  have hs : cellSign c c₀ l.dir = 1 ↔ Even (c l.dir - c₀ l.dir).val := by
    rw [even_val_sub_comm]
    unfold cellSign
    split_ifs with h
    · simp [h]
    · simp only [h, iff_false]
      exact Int.units_ne_iff_eq_neg.2 rfl
  by_cases h : Even (c l.dir - c₀ l.dir).val
  · have h' := hs.2 h
    simp [cellTransport, cubicalTransformation, GibbsMeasure.Transformation.toFun, linkMap, h, h',
      cellMap_symm]
  · have h' : ¬ cellSign c c₀ l.dir = 1 := fun h' ↦ h (hs.1 h')
    simp [cellTransport, cubicalTransformation, GibbsMeasure.Transformation.toFun, linkMap, h, h',
      cellMap_symm]

theorem measurable_cellTransport (c₀ c : Fin d → ZMod (2 * N)) :
    Measurable (cellTransport (G := G) ℓ c₀ c) :=
  GibbsMeasure.Transformation.measurable_toFun _

variable [NeZero ℓ]

/-- **The half-link copy is the transported field** ([Y] Lemma 3.12 (ii), first half): reading the
half-link stars of the cell `c` through the block reflections `τ^{c - c₀}` as stars of the cell
`c₀` and gluing gives, on the links of `c₀`, [Y]'s transported field `U ∘ ω`
(`cellTransport`), `U` the glued field. -/
theorem cellGlue_tauPow_blockView (c₀ c : Fin d → ZMod (2 * N))
    (V : LatticeLink (Fin d → ZMod (2 * (N * ℓ))) (Fin d) ⊕
      LatticeLink (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → G)
    {l : LatticeLink (Fin d → ZMod (2 * (N * ℓ))) (Fin d)} (hl : l ∈ cellLinks ℓ c₀) :
    cellGlue c₀ (GibbsMeasure.tauPow (GibbsMeasure.blockReflAt ℓ starReflAt) (c - c₀)
      (GibbsMeasure.blockView (halfLinkStar V) c)) l =
      cellTransport ℓ c₀ c (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) l := by
  obtain ⟨r, r', h₁, h₂⟩ := hl
  rw [cellGlue_of_blockSite c₀ _ h₁ h₂, tauPow_blockReflAt_starReflAt,
    tauPow_blockReflAt_starReflAt, cellTransport_apply]
  simp only [Function.comp_apply, GibbsMeasure.blockView]
  have hy : (fun m ↦ GibbsMeasure.blockSite N ℓ (c m) (parityPosRefl (c - c₀) r m)) =
      cellMap ℓ c₀ c l.site := by rw [h₁, cellMap_blockSite]
  have hy' : (fun m ↦ GibbsMeasure.blockSite N ℓ (c m) (parityPosRefl (c - c₀) r' m)) =
      cellMap ℓ c₀ c (l.site + Pi.single l.dir 1) := by rw [h₂, cellMap_blockSite]
  rw [hy, hy', cellMap_add_single]
  set μ := l.dir
  by_cases h : Even (c μ - c₀ μ).val
  · have hs : cellSign c₀ c μ = 1 := by simp [cellSign, h]
    simp only [paritySwap, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, h, ite_true, hs,
      Units.val_one, one_smul, halfLinkStar, add_sub_cancel_right]
  · have hs : cellSign c₀ c μ = -1 := by simp [cellSign, h]
    simp only [paritySwap, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, h, ite_false, hs,
      Units.val_neg, Units.val_one, neg_smul, one_smul, halfLinkStar, ← sub_eq_add_neg,
      _root_.mul_inv_rev, inv_inv]

/-! ### [Y]'s copies -/

/-- **[Y]'s copy of a cell observable** ([Y] §3.5): `F^{[c]}(U) = (F (U ∘ ω))^{⟨sg ω⟩}`, with
`ω = cellMap ℓ c₀ c` carrying the cell `c₀` onto the cell `c` and
`sg ω = (-1)^{∑_k (c_k - c₀_k)}`. -/
noncomputable def cellCopy (ℓ : ℕ) (c₀ c : Fin d → ZMod (2 * N))
    (F : (LatticeLink (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → G) → ℂ)
    (U : LatticeLink (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → G) : ℂ :=
  if Even (∑ k, (c k - c₀ k).val) then F (cellTransport ℓ c₀ c U)
  else conj (F (cellTransport ℓ c₀ c U))

omit [NeZero ℓ] in
theorem measurable_cellCopy [MeasurableMul₂ G] (c₀ c : Fin d → ZMod (2 * N))
    {F : (LatticeLink (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → G) → ℂ} (hF : Measurable F) :
    Measurable (cellCopy ℓ c₀ c F) := by
  unfold cellCopy
  split_ifs
  · exact hF.comp (measurable_cellTransport c₀ c)
  · exact Complex.continuous_conj.measurable.comp (hF.comp (measurable_cellTransport c₀ c))

/-- **The chessboard copy based at `c₀` is [Y]'s copy** ([Y] Lemma 3.12 (ii); the copies (k1)–(k3)
of §3.5): for an observable `F` of the links of the cell `c₀`, reading the half-link stars of `c`
through `τ^{c - c₀}` as stars of `c₀`, gluing, and conjugating at odd parity gives
`F^{[c]} = (F (U ∘ ω))^{⟨sg ω⟩}` of the glued field `U`. -/
theorem chessCopy_cellGlue_eq_cellCopy (c₀ c : Fin d → ZMod (2 * N))
    {F : (LatticeLink (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → G) → ℂ}
    (hF : DependsOn F (cellLinks ℓ c₀))
    (V : LatticeLink (Fin d → ZMod (2 * (N * ℓ))) (Fin d) ⊕
      LatticeLink (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → G) :
    GibbsMeasure.chessCopy (GibbsMeasure.blockReflAt ℓ starReflAt) (fun e ↦ F (cellGlue c₀ e))
      (c - c₀) (GibbsMeasure.blockView (halfLinkStar V) c) =
      cellCopy ℓ c₀ c F (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) := by
  have h : F (cellGlue c₀ (GibbsMeasure.tauPow (GibbsMeasure.blockReflAt ℓ starReflAt) (c - c₀)
      (GibbsMeasure.blockView (halfLinkStar V) c))) =
      F (cellTransport ℓ c₀ c fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) :=
    hF fun l hl ↦ cellGlue_tauPow_blockView c₀ c V hl
  simp only [GibbsMeasure.chessCopy, cellCopy, Pi.sub_apply, h]

/-! ### The Wilson exponential -/

section Source

variable {X ι : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype (LatticePlaquette X ι)]

/-- The sourced plaquette action `A(w, U) = ∑ₚ w(p) f(U_p)` of a plaquette energy `f` and a
complex weight `w` on the plaquettes ([Y] (3.1), with `f(g) = 1 - Re tr g`). -/
noncomputable def plaquetteSource (e : ι → X) (f : G → ℝ) (w : LatticePlaquette X ι → ℂ)
    (U : LatticeLink X ι → G) : ℂ :=
  ∑ p, w p * f (plaquetteHolonomy e U p)

/-- **A lattice symmetry moves the weight**: for a cubical bijection `φ` and a plaquette energy `f`
which is a class function invariant under inversion, `A(w, φ U) = A(w ∘ φ̂, U)`, `φ̂` the map of the
plaquettes. -/
theorem plaquetteSource_cubicalTransformation {e : ι → X} {φ : X ≃ X} {σ : Equiv.Perm ι}
    {s : ι → ℤˣ} (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i)) {f : G → ℝ}
    (hconj : ∀ c g, f (c * g * c⁻¹) = f g) (hinv : ∀ g, f g⁻¹ = f g)
    (w : LatticePlaquette X ι → ℂ) (U : LatticeLink X ι → G) :
    plaquetteSource e f w ((cubicalTransformation (G := G) e φ σ s).toFun U) =
      plaquetteSource e f (w ∘ plaquetteMap e φ σ s) U := by
  unfold plaquetteSource
  rw [← Fintype.sum_equiv (plaquetteMap e φ σ s) (fun q ↦ w (plaquetteMap e φ σ s q) *
    (f (plaquetteHolonomy e ((cubicalTransformation (G := G) e φ σ s).toFun U)
      (plaquetteMap e φ σ s q)) : ℂ)) _ fun q ↦ rfl]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [apply_plaquetteHolonomy_plaquetteMap hφ hconj hinv]
  rfl

omit [MeasurableSpace G] [MeasurableInv G] in
theorem conj_exp_plaquetteSource (e : ι → X) (f : G → ℝ) (w : LatticePlaquette X ι → ℂ)
    (U : LatticeLink X ι → G) :
    conj (Complex.exp (plaquetteSource e f w U)) =
      Complex.exp (plaquetteSource e f (fun p ↦ conj (w p)) U) := by
  rw [← Complex.exp_conj, plaquetteSource, plaquetteSource, map_sum]
  simp [map_mul, Complex.conj_ofReal]

end Source

/-- The copy `u^{⟨sg ω⟩}` in the cell `c` of a weight `w` of the cell `c₀`: `u = w ∘ ω⁻¹` on the
plaquettes (`ω = cellMap ℓ c₀ c`, `ω⁻¹ = cellMap ℓ c c₀`), conjugated if `ω` is odd. -/
noncomputable def cellWeightCopy (ℓ : ℕ) (c₀ c : Fin d → ZMod (2 * N))
    (w : LatticePlaquette (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → ℂ)
    (p : LatticePlaquette (Fin d → ZMod (2 * (N * ℓ))) (Fin d)) : ℂ :=
  if Even (∑ k, (c k - c₀ k).val) then
    w (plaquetteMap (Pi.single · 1) (cellMap ℓ c c₀) (Equiv.refl _) (cellSign c c₀) p)
  else conj (w (plaquetteMap (Pi.single · 1) (cellMap ℓ c c₀) (Equiv.refl _) (cellSign c c₀) p))

/-- **The copy of the Wilson exponential** ([Y] Lemma 3.12 (ii)): the copy of `e^{A(w)}` in the
cell `c` is `e^{A(u^{⟨sg ω⟩})}` with `u = w ∘ ω⁻¹` on the plaquettes (`cellWeightCopy`), for a
plaquette energy that is a class function invariant under inversion. -/
theorem cellCopy_exp_plaquetteSource (c₀ c : Fin d → ZMod (2 * N)) {f : G → ℝ}
    (hconj : ∀ c g, f (c * g * c⁻¹) = f g) (hinv : ∀ g, f g⁻¹ = f g)
    (w : LatticePlaquette (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → ℂ)
    (U : LatticeLink (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → G) :
    cellCopy ℓ c₀ c (fun U ↦ Complex.exp (plaquetteSource (Pi.single · 1) f w U)) U =
      Complex.exp (plaquetteSource (Pi.single · 1) f (cellWeightCopy ℓ c₀ c w) U) := by
  have hφ : ∀ x i, cellMap ℓ c c₀ (x + Pi.single i 1) =
      cellMap ℓ c c₀ x + ((cellSign c c₀ i : ℤˣ) : ℤ) • Pi.single ((Equiv.refl (Fin d)) i) 1 :=
    fun x i ↦ cellMap_add_single c c₀ x i
  unfold cellCopy cellWeightCopy
  dsimp only
  rw [cellTransport, plaquetteSource_cubicalTransformation hφ hconj hinv]
  split_ifs
  · rfl
  · rw [conj_exp_plaquetteSource]
    rfl

/-- The periodised weight of [Y] Lemma 3.12 (ii): the sum over the cells `c` of the copies
`u^{⟨sg⟩}`, `u = w ∘ ω_c⁻¹`, of a weight `w` of the cell `c₀`. -/
noncomputable def periodisedWeight (ℓ : ℕ) (c₀ : Fin d → ZMod (2 * N))
    (w : LatticePlaquette (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → ℂ)
    (p : LatticePlaquette (Fin d → ZMod (2 * (N * ℓ))) (Fin d)) : ℂ :=
  ∑ c : Fin d → ZMod (2 * N), cellWeightCopy ℓ c₀ c w p

omit [MeasurableSpace G] [MeasurableInv G] in
theorem plaquetteSource_sum {ι' : Type*} (s : Finset ι') (f : G → ℝ)
    (w : ι' → LatticePlaquette (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → ℂ)
    (U : LatticeLink (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → G) :
    plaquetteSource (Pi.single · 1) f (fun p ↦ ∑ i ∈ s, w i p) U =
      ∑ i ∈ s, plaquetteSource (Pi.single · 1) f (w i) U := by
  simp only [plaquetteSource, Finset.sum_mul]
  exact Finset.sum_comm

/-- **The product of the copies of the Wilson exponential** ([Y] Lemma 3.12 (ii)): over all cells,
`∏_c (e^{A(w)})^{[c]} = e^{A(w^{ch})}` with the periodised weight `w^{ch} = ∑_c u_c^{⟨sg⟩}`. -/
theorem prod_cellCopy_exp_plaquetteSource (c₀ : Fin d → ZMod (2 * N)) {f : G → ℝ}
    (hconj : ∀ c g, f (c * g * c⁻¹) = f g) (hinv : ∀ g, f g⁻¹ = f g)
    (w : LatticePlaquette (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → ℂ)
    (U : LatticeLink (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → G) :
    ∏ c, cellCopy ℓ c₀ c (fun U ↦ Complex.exp (plaquetteSource (Pi.single · 1) f w U)) U =
      Complex.exp (plaquetteSource (Pi.single · 1) f (periodisedWeight ℓ c₀ w) U) := by
  simp only [cellCopy_exp_plaquetteSource c₀ _ hconj hinv]
  rw [← Complex.exp_sum, ← plaquetteSource_sum]
  rfl

/-! ### The chessboard value does not depend on the base cell -/

omit [Group G] [MeasurableSpace G] [MeasurableInv G] [NeZero ℓ] in
/-- **Re-basing the copies**: for a measure on the fine torus invariant under the shifts, the
products `∏_c g_{c - c₀}(ω*_c)` and `∏_c g_c(ω*_c)` of functions of the blocks have the same
integral. With `g_i = chessCopy τ f i` the left side is the chessboard value of the copies based at
the cell `c₀` and the right side that of the copies based at the origin. -/
theorem integral_prod_sub_blockView_eq {E : Type*} [MeasurableSpace E]
    {μ : Measure ((Fin d → ZMod (2 * (N * ℓ))) → E)}
    (hper : ∀ j, MeasurePreserving (GibbsMeasure.shift E j).toFun μ μ)
    {g : (Fin d → ZMod (2 * N)) → ((Fin d → Fin ℓ) → E) → ℂ} (hg : ∀ i, Measurable (g i))
    (c₀ : Fin d → ZMod (2 * N)) :
    ∫ ω, ∏ c, g (c - c₀) (GibbsMeasure.blockView ω c) ∂μ =
      ∫ ω, ∏ c, g c (GibbsMeasure.blockView ω c) ∂μ := by
  set Ψ : ((Fin d → ZMod (2 * N)) → (Fin d → Fin ℓ) → E) → ℂ := fun ζ ↦ ∏ c, g c (ζ c) with hΨ
  have hΨm : Measurable Ψ :=
    Finset.measurable_prod _ fun c _ ↦ (hg c).comp (measurable_pi_apply c)
  have hshift := GibbsMeasure.measurePreserving_shift_map_blockView (ℓ := ℓ) hper (-c₀)
  have hmp : MeasurePreserving
      (GibbsMeasure.shift ((Fin d → Fin ℓ) → E) (-c₀)).toMeasurableEquiv
      (μ.map GibbsMeasure.blockView) (μ.map GibbsMeasure.blockView) := hshift
  have h₁ : ∫ ω, ∏ c, g c (GibbsMeasure.blockView ω c) ∂μ =
      ∫ ζ, Ψ ζ ∂μ.map GibbsMeasure.blockView :=
    (integral_map GibbsMeasure.measurable_blockView.aemeasurable hΨm.aestronglyMeasurable).symm
  have hpt : ∀ ω : (Fin d → ZMod (2 * (N * ℓ))) → E,
      ∏ c, g (c - c₀) (GibbsMeasure.blockView ω c) =
        Ψ ((GibbsMeasure.shift ((Fin d → Fin ℓ) → E) (-c₀)).toFun (GibbsMeasure.blockView ω)) :=
    fun ω ↦ by
      simp only [hΨ, GibbsMeasure.shift_toFun_apply, sub_neg_eq_add]
      exact Fintype.prod_equiv (Equiv.subRight c₀) _ _ fun c ↦ by simp
  calc ∫ ω, ∏ c, g (c - c₀) (GibbsMeasure.blockView ω c) ∂μ
      = ∫ ω, Ψ ((GibbsMeasure.shift ((Fin d → Fin ℓ) → E) (-c₀)).toFun
          (GibbsMeasure.blockView ω)) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ∫ ζ, Ψ ((GibbsMeasure.shift ((Fin d → Fin ℓ) → E) (-c₀)).toMeasurableEquiv ζ)
          ∂μ.map GibbsMeasure.blockView :=
        (integral_map GibbsMeasure.measurable_blockView.aemeasurable
          (hΨm.comp (GibbsMeasure.Transformation.measurable_toFun
            (GibbsMeasure.shift ((Fin d → Fin ℓ) → E) (-c₀)))).aestronglyMeasurable).symm
    _ = ∫ ζ, Ψ ζ ∂μ.map GibbsMeasure.blockView := hmp.integral_comp' Ψ
    _ = _ := h₁.symm

/-! ### [Y] Proposition 6.2 (i) on the links -/

variable {n : Type*} [Fintype n] [DecidableEq n] [MeasurableMul₂ G] {ν : Measure G}

/-- **[Y] Proposition 6.2 (i): the chessboard estimate for one complex cell observable, on the
links, with [Y]'s copies.** On `(ℤ/2Nℓ)^d`, `d ≥ 1`, for a Haar probability `ν`, a unitary
representation `ρ` over `ℂ`, `β ≥ 0`, the Wilson weight `w = exp (β ∑ₚ re tr ρ(U_p))` and a
bounded measurable observable `F` of the links of the cell `c₀`,
`‖∫ F w‖^{|𝒞|} ≤ Re ∫ (∏_c F^{[c]}) w · (∫ w)^{|𝒞| - 1}`, `|𝒞| = (2N)^d`, the integrals against
`ν` on every link and `F^{[c]} = cellCopy ℓ c₀ c F` the copies of [Y] §3.5 based at `c₀`. With the
Wilson expectation `⟨·⟩ = ∫ · w / ∫ w`: `|⟨F⟩| ≤ ⟨∏_c F^{[c]}⟩^{1/|𝒞|}`. -/
theorem norm_integral_mul_exp_pow_le_of_cellLinks_cellCopy [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) {β : ℝ} (hβ : 0 ≤ β)
    (c₀ : Fin (d + 1) → ZMod (2 * N))
    {F : (LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) → G) → ℂ}
    (hF : Measurable F) (hFc : DependsOn F (cellLinks ℓ c₀)) {C : ℝ} (hC : ∀ U, ‖F U‖ ≤ C) :
    ‖∫ U, F U * (Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ)))
        (Fin (d + 1)), RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1) U p) :
          Matrix n n ℂ))) : ℂ) ∂Measure.pi fun _ ↦ ν‖ ^ ((2 * N) ^ (d + 1)) ≤
      (∫ U, (∏ c, cellCopy ℓ c₀ c F U) *
        (Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
          RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1) U p) : Matrix n n ℂ))) : ℂ)
          ∂Measure.pi fun _ ↦ ν).re *
      (∫ U, Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
          RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1) U p) : Matrix n n ℂ)))
        ∂Measure.pi fun _ ↦ ν) ^ ((2 * N) ^ (d + 1) - 1) := by
  set W : (LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) → G) → ℝ := fun U ↦
    Real.exp (β * ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)),
      RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1) U p) : Matrix n n ℂ))) with hW
  have hWm : Measurable W := by
    refine Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun p _ ↦
      RCLike.continuous_re.measurable.comp (Finset.measurable_sum _ fun i _ ↦
        (hρ i i).comp (measurable_plaquetteHolonomy _ p))))
  set glue := fun (V : LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) ⊕
      LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) → G)
    (l : LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1))) ↦ (V (.inl l))⁻¹ * V (.inr l)
    with hglue
  have hmp := measurePreserving_pi_sum_inv_mul
    (ι := LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1))) ν
  have hpull : ∀ Φ : (LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) → G) → ℂ,
      Measurable Φ → ∫ V, Φ (glue V) ∂Measure.pi (fun _ ↦ ν) = ∫ U, Φ U ∂Measure.pi fun _ ↦ ν :=
    fun Φ hΦ ↦ by
      rw [← integral_map hmp.measurable.aemeasurable hΦ.aestronglyMeasurable, hmp.map_eq]
  have hpullR : ∀ Φ : (LatticeLink (Fin (d + 1) → ZMod (2 * (N * ℓ))) (Fin (d + 1)) → G) → ℝ,
      Measurable Φ → ∫ V, Φ (glue V) ∂Measure.pi (fun _ ↦ ν) = ∫ U, Φ U ∂Measure.pi fun _ ↦ ν :=
    fun Φ hΦ ↦ by
      rw [← integral_map hmp.measurable.aemeasurable hΦ.aestronglyMeasurable, hmp.map_eq]
  have h := norm_integral_mul_exp_pow_le_of_cellLinks_complex (ν := ν) (ℓ := ℓ) ρ hρ hβ c₀ hF hFc
    hC
  -- the chessboard side: from the origin cell to `c₀`, and to [Y]'s copies
  have hf : Measurable fun e ↦ F (cellGlue c₀ e) := hF.comp (measurable_cellGlue c₀)
  have hchess : ∫ V, (∏ c, GibbsMeasure.chessCopy (GibbsMeasure.blockReflAt ℓ starReflAt)
        (fun e ↦ F (cellGlue c₀ e)) c (GibbsMeasure.blockView (halfLinkStar V) c)) *
        (W (glue V) : ℂ) ∂Measure.pi (fun _ ↦ ν) =
      ∫ U, (∏ c, cellCopy ℓ c₀ c F U) * (W U : ℂ) ∂Measure.pi fun _ ↦ ν := by
    have hg : ∀ i : Fin (d + 1) → ZMod (2 * N), Measurable (GibbsMeasure.chessCopy
        (GibbsMeasure.blockReflAt ℓ starReflAt) (fun e ↦ F (cellGlue c₀ e)) i) := fun i ↦
      GibbsMeasure.measurable_chessCopy _ hf i
    have hreb := integral_prod_sub_blockView_eq (μ := wilsonStarMeasure (d + 1) (N * ℓ) ν ρ β)
      (measurePreserving_shift_wilsonStarMeasure ρ hρ β) hg c₀
    have e₁ := integral_wilsonStarMeasure_complex (ν := ν) ρ hρ β
      (g := fun ω ↦ ∏ c, GibbsMeasure.chessCopy (GibbsMeasure.blockReflAt ℓ starReflAt)
        (fun e ↦ F (cellGlue c₀ e)) (c - c₀) (GibbsMeasure.blockView ω c))
      (Finset.measurable_prod _ fun c _ ↦
        (hg _).comp ((measurable_pi_apply c).comp GibbsMeasure.measurable_blockView))
    have e₂ := integral_wilsonStarMeasure_complex (ν := ν) ρ hρ β
      (g := fun ω ↦ ∏ c, GibbsMeasure.chessCopy (GibbsMeasure.blockReflAt ℓ starReflAt)
        (fun e ↦ F (cellGlue c₀ e)) c (GibbsMeasure.blockView ω c))
      (Finset.measurable_prod _ fun c _ ↦
        (hg _).comp ((measurable_pi_apply c).comp GibbsMeasure.measurable_blockView))
    rw [e₁, e₂] at hreb
    rw [← hreb]
    simp only [chessCopy_cellGlue_eq_cellCopy c₀ _ hFc]
    exact hpull (fun U ↦ (∏ c, cellCopy ℓ c₀ c F U) * (W U : ℂ))
      ((Finset.measurable_prod _ fun c _ ↦ measurable_cellCopy c₀ c hF).mul
        (Complex.measurable_ofReal.comp hWm))
  have hlhs : ∫ V, F (glue V) * (W (glue V) : ℂ) ∂Measure.pi (fun _ ↦ ν) =
      ∫ U, F U * (W U : ℂ) ∂Measure.pi fun _ ↦ ν :=
    hpull (fun U ↦ F U * (W U : ℂ)) (hF.mul (Complex.measurable_ofReal.comp hWm))
  have hZ : ∫ V, W (glue V) ∂Measure.pi (fun _ ↦ ν) = ∫ U, W U ∂Measure.pi fun _ ↦ ν :=
    hpullR W hWm
  change ‖∫ V, F (glue V) * (W (glue V) : ℂ) ∂Measure.pi (fun _ ↦ ν)‖ ^ ((2 * N) ^ (d + 1)) ≤
      (∫ V, (∏ c, GibbsMeasure.chessCopy (GibbsMeasure.blockReflAt ℓ starReflAt)
        (fun e ↦ F (cellGlue c₀ e)) c (GibbsMeasure.blockView (halfLinkStar V) c)) *
        (W (glue V) : ℂ) ∂Measure.pi (fun _ ↦ ν)).re *
      (∫ V, W (glue V) ∂Measure.pi (fun _ ↦ ν)) ^ ((2 * N) ^ (d + 1) - 1) at h
  rwa [hlhs, hchess, hZ] at h

end LatticeGauge
