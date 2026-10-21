/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CellAverage

/-!
# Placing sources inside the cells

On `(ℤ/2Nℓ)^d`, tiled by the cells of side `ℓ`, a site `y` lies in the cell `cellOf ℓ y`
(`⌊y_k / ℓ⌋` in each direction) at the positions `y_k mod ℓ` (`blockSite_cellOf`). If these
positions are at distance `≥ R + D` from the faces, every site within `R` of `y` in each direction
lies in the same cell at depth `D` (`add_mem_cellCore`).

**Placement** ([Y] Lemma 3.11, on the lattice): finitely many sites `x₁, …, x_k` can be moved by
one translation `a` so that all of them are at distance `≥ q` from the faces of the cells, provided
`2 k q < ℓ` (`exists_shift_margin`): in each direction, a site excludes at most `2q` of the `ℓ`
residues of the shift. With `q = R + D`, the boxes of half-side `R` about the translated sites lie
at depth `D` in their cells, which is the support hypothesis of the cell average
(`LatticeGauge.re_sum_cellConj_eq_re_sum_periodisedWeight`). [Y] then uses that the translation
leaves the Wilson measure of the torus invariant; that step is not in this file.

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §3.6, Lemma 3.11.
-/

@[expose] public section

open MeasureTheory

namespace LatticeGauge

/-- **One direction of the placement**: if `2 k q < ℓ`, some `a < ℓ` moves the `k` residues
`p i + a mod ℓ` into `[q, ℓ - 1 - q]`. -/
theorem exists_add_mod_margin {k ℓ q : ℕ} (p : Fin k → ℕ) (h : k * (2 * q) < ℓ) :
    ∃ a < ℓ, ∀ i, q ≤ (p i + a) % ℓ ∧ (p i + a) % ℓ + q < ℓ := by
  classical
  have hℓ : 0 < ℓ := by omega
  by_contra hcon
  push Not at hcon
  set bad : Fin k → Finset ℕ := fun i ↦ (Finset.range ℓ).filter fun a ↦
    ¬ (q ≤ (p i + a) % ℓ ∧ (p i + a) % ℓ + q < ℓ) with hbad
  have hcover : Finset.range ℓ ⊆ Finset.univ.biUnion bad := by
    intro a ha
    obtain ⟨i, hi⟩ := hcon a (Finset.mem_range.1 ha)
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨ha, ?_⟩⟩
    intro h'
    exact absurd (hi h'.1) (not_le.2 h'.2)
  have hS : ((Finset.range ℓ).filter fun r ↦ ¬ (q ≤ r ∧ r + q < ℓ)).card ≤ 2 * q := by
    have hsub : ((Finset.range ℓ).filter fun r ↦ ¬ (q ≤ r ∧ r + q < ℓ)) ⊆
        Finset.range q ∪ Finset.Ico (ℓ - q) ℓ := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_range, not_and_or, not_le, not_lt] at hr
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    simp only [Finset.card_range, Nat.card_Ico]
    omega
  have hcard : ∀ i, (bad i).card ≤ 2 * q := fun i ↦ by
    refine (Finset.card_le_card_of_injOn (fun a ↦ (p i + a) % ℓ) (fun a ha ↦ ?_)
      (fun a ha a' ha' he ↦ ?_)).trans hS
    · simp only [hbad, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at ha
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      exact ⟨Nat.mod_lt _ hℓ, ha.2⟩
    · simp only [hbad, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha ha'
      have hm : a % ℓ = a' % ℓ := Nat.ModEq.add_left_cancel' (p i) he
      rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt ha'.1] at hm
  have := (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun i _ ↦ hcard i))
  simp only [Finset.card_range, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at this
  omega

variable {d N ℓ : ℕ}

/-- The cell of a site: `⌊y_k / ℓ⌋` in each direction. -/
def cellOf (ℓ : ℕ) (y : Fin d → ZMod (2 * (N * ℓ))) : Fin d → ZMod (2 * N) :=
  fun k ↦ (((y k).val / ℓ : ℕ) : ZMod (2 * N))

variable [NeZero N] [NeZero ℓ]

/-- A site is the block site of its cell at its position `y mod ℓ`. -/
theorem blockSite_cellOf (y : ZMod (2 * (N * ℓ))) :
    GibbsMeasure.blockSite N ℓ (((y.val / ℓ : ℕ) : ZMod (2 * N)))
      ⟨y.val % ℓ, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne ℓ))⟩ = y := by
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
  have hlt : y.val / ℓ < 2 * N := by
    rw [Nat.div_lt_iff_lt_mul hℓ]
    have := ZMod.val_lt y
    linarith [show 2 * (N * ℓ) = 2 * N * ℓ by ring]
  simp only [GibbsMeasure.blockSite, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [Nat.div_add_mod, ZMod.natCast_zmod_val]

/-- `(x + a) mod ℓ` on `ℤ/2Nℓ` is `(x + a) mod ℓ` on `ℕ`. -/
theorem val_add_natCast_mod (x : ZMod (2 * (N * ℓ))) (a : ℕ) :
    (x + (a : ZMod (2 * (N * ℓ)))).val % ℓ = (x.val + a) % ℓ := by
  have hdvd : ℓ ∣ 2 * (N * ℓ) := ⟨2 * N, by ring⟩
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod,
    Nat.mod_mod_of_dvd _ hdvd, ← Nat.add_mod]

/-- **The box about a site deep in its cell lies in the cell**: if the positions of `y` are at
distance `≥ R + D` from the faces, then `y + δ`, `|δ_k| ≤ R`, lies at depth `D` in the cell of
`y`. -/
theorem add_mem_cellCore {R D : ℕ} {y : Fin d → ZMod (2 * (N * ℓ))}
    (hy : ∀ k, R + D ≤ (y k).val % ℓ ∧ (y k).val % ℓ + R + D < ℓ) {δ : Fin d → ℤ}
    (hδ : ∀ k, |δ k| ≤ R) :
    (y + fun k ↦ (δ k : ZMod (2 * (N * ℓ)))) ∈ cellCore ℓ D (cellOf ℓ y) := by
  have hpos : ∀ k, 0 ≤ ((y k).val % ℓ : ℤ) + δ k := fun k ↦ by
    have := abs_le.1 (hδ k)
    have := (hy k).1
    omega
  refine ⟨fun k ↦ ⟨(((y k).val % ℓ : ℤ) + δ k).toNat, ?_⟩, fun k ↦ ?_, funext fun k ↦ ?_⟩
  · have := abs_le.1 (hδ k)
    have := (hy k).2
    omega
  · have := abs_le.1 (hδ k)
    have := hy k
    simp only
    omega
  · have hb := blockSite_cellOf (N := N) (y k)
    simp only [Pi.add_apply]
    conv_lhs => rw [← hb]
    simp only [GibbsMeasure.blockSite, cellOf]
    have hc : ((((y k).val % ℓ : ℤ) + δ k).toNat : ℤ) = ((y k).val % ℓ : ℤ) + δ k :=
      Int.toNat_of_nonneg (hpos k)
    have : ((ℓ * (((y k).val / ℓ : ℕ) : ZMod (2 * N)).val +
        (((y k).val % ℓ : ℤ) + δ k).toNat : ℕ) : ZMod (2 * (N * ℓ))) =
        ((ℓ * (((y k).val / ℓ : ℕ) : ZMod (2 * N)).val + (y k).val % ℓ : ℕ) :
          ZMod (2 * (N * ℓ))) + (δ k : ZMod (2 * (N * ℓ))) := by
      rw [← Int.cast_natCast, ← Int.cast_natCast (R := ZMod (2 * (N * ℓ))), ← Int.cast_add]
      congr 1
      push_cast
      rw [hc]
      ring
    exact this.symm

/-- **[Y] Lemma 3.11 on the lattice**: if `2 k q < ℓ`, one translation `a` moves the sites
`x₁, …, x_k` to positions at distance `≥ q` from the faces of their cells in every direction. -/
theorem exists_shift_margin {k : ℕ} (x : Fin k → Fin d → ZMod (2 * (N * ℓ))) (q : ℕ)
    (hq : k * (2 * q) < ℓ) :
    ∃ a : Fin d → ℕ, ∀ i μ, q ≤ ((x i + fun ν ↦ (a ν : ZMod (2 * (N * ℓ)))) μ).val % ℓ ∧
      ((x i + fun ν ↦ (a ν : ZMod (2 * (N * ℓ)))) μ).val % ℓ + q < ℓ := by
  choose a _ ha using fun μ : Fin d ↦ exists_add_mod_margin (fun i ↦ (x i μ).val) hq
  refine ⟨a, fun i μ ↦ ?_⟩
  simp only [Pi.add_apply]
  rw [val_add_natCast_mod]
  exact ha μ i

/-- **Placement in the cells**: if `2 k (R + D) < ℓ`, one translation `a` puts the boxes of
half-side `R` about the sites `x₁, …, x_k` at depth `D` in the cells of the translated sites. -/
theorem exists_shift_add_mem_cellCore {k : ℕ} (x : Fin k → Fin d → ZMod (2 * (N * ℓ)))
    {R D : ℕ} (hq : k * (2 * (R + D)) < ℓ) :
    ∃ a : Fin d → ℕ, ∀ i, ∀ δ : Fin d → ℤ, (∀ μ, |δ μ| ≤ R) →
      ((x i + fun ν ↦ (a ν : ZMod (2 * (N * ℓ)))) + fun μ ↦ (δ μ : ZMod (2 * (N * ℓ)))) ∈
        cellCore ℓ D (cellOf ℓ (x i + fun ν ↦ (a ν : ZMod (2 * (N * ℓ))))) := by
  obtain ⟨a, ha⟩ := exists_shift_margin x (R + D) hq
  refine ⟨a, fun i δ hδ ↦ add_mem_cellCore (fun μ ↦ ?_) hδ⟩
  have := ha i μ
  omega

end LatticeGauge
