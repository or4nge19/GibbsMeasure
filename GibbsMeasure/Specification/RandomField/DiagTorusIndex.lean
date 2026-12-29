/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import GibbsMeasure.Specification.RandomField.CompatibleTori

/-!
# The number of points of a diagonal torus

The diagonal torus `D(a, b, c) = ℤ³ / diagTorus a b c` (the periods `a(e₀ - e₁)`, `b(e₀ + e₁)`,
`c e₂`) has `2|abc|` points: its three periods are a `ℤ`-basis of the lattice of periods, of
determinant `2abc` (`AddSubgroup.index_eq_natAbs_det`). This is the volume `|𝕋|` of the exceptional
tori in the ceilings `Z_𝕋[1] ≤ e^{f̄ |𝕋|}` of [LP1] `prop:fold-any-side` (L4566–4578).

* `CubicalCochain.index_diagTorus`: the index of the lattice of periods is `|2abc|`;
* `CubicalCochain.nat_card_quotient_diagTorus`: `|D(a, b, c)| = 2abc` for `a, b, c > 0`.
-/

@[expose] public section

namespace CubicalCochain

/-- **The index of the periods of a diagonal torus** is `|2abc|`: for `a, b, c ≠ 0` the periods
`a(e₀ - e₁)`, `b(e₀ + e₁)`, `c e₂` are a `ℤ`-basis of `diagTorus a b c` (linearly independent,
and spanning by `mem_diagTorus`), and the determinant of the three vectors is `2abc`
(`AddSubgroup.index_eq_natAbs_det`). -/
theorem index_diagTorus {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (diagTorus a b c).index = (2 * a * b * c).natAbs := by
  let v : Fin 3 → diagTorus a b c := ![⟨a • (Pi.single 0 1 - Pi.single 1 1),
      smul_diagonalNormal_mem_diagTorus a b c⟩,
    ⟨b • (Pi.single 0 1 + Pi.single 1 1), smul_antidiagonalNormal_mem_diagTorus a b c⟩,
    ⟨c • Pi.single 2 1, smul_single_two_mem_diagTorus a b c⟩]
  have hli : LinearIndependent ℤ v := by
    refine LinearIndependent.of_comp (diagTorus a b c).subtype.toIntLinearMap ?_
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have e0 := congrFun hg 0
    have e1 := congrFun hg 1
    have e2 := congrFun hg 2
    simp only [AddMonoidHom.coe_toIntLinearMap, AddSubgroup.coe_subtype, Fin.isValue,
      zsmul_eq_mul, smul_add, Function.comp_apply, Finset.sum_apply, Pi.mul_apply,
      Pi.intCast_apply, Int.cast_eq, Fin.sum_univ_three, Matrix.cons_val_zero, Pi.sub_apply,
      Pi.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne, sub_zero,
      mul_one, Matrix.cons_val_one, Pi.add_apply, mul_zero, add_zero, Matrix.cons_val,
      Fin.reduceEq, Pi.zero_apply, one_ne_zero, zero_sub, Int.reduceNeg, mul_neg, zero_add,
      sub_self, mul_eq_zero, v] at e0 e1 e2
    have h0 : g 0 * a = 0 := by linarith
    have h1 : g 1 * b = 0 := by linarith
    intro i
    fin_cases i
    · exact (mul_eq_zero.1 h0).resolve_right ha
    · exact (mul_eq_zero.1 h1).resolve_right hb
    · exact e2.resolve_right hc
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    rintro ⟨x, hx⟩ -
    obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩, ⟨γ, hγ⟩⟩ := mem_diagTorus.1 hx
    have e : (⟨x, hx⟩ : diagTorus a b c) = α • v 0 + β • v 1 + γ • v 2 := by
      refine Subtype.ext (funext fun i ↦ ?_)
      fin_cases i <;> simp [v] <;> linarith
    rw [e]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  rw [AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin 3)) _ (Module.Basis.mk hli hsp),
    Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, v]
  ring_nf

/-- **The number of points of a diagonal torus**: `|ℤ³ / diagTorus a b c| = 2abc` for
`a, b, c > 0` (`index_diagTorus`). -/
theorem nat_card_quotient_diagTorus {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Nat.card ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) = 2 * a * b * c := by
  rw [← AddSubgroup.index_eq_card, index_diagTorus (by omega) (by omega) (by omega)]
  rw [show (2 * (a : ℤ) * b * c) = ((2 * a * b * c : ℕ) : ℤ) by push_cast; ring]
  exact Int.natAbs_natCast _

/-- **The comparison torus of the any-side chessboard at the printed scale** (`h = 18`, `k = 1`):
`|D(36, 72, 72)| = 2 · 36 · 72 · 72 = 373248 = 72³`. -/
theorem nat_card_quotient_diagTorus_thirtySix :
    Nat.card ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ)) = 373248 :=
  (nat_card_quotient_diagTorus (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)

end CubicalCochain
