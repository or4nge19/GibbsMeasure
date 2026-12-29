/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumChart

/-!
# The support majorant of the block-sum averages

T. Bałaban, *Averaging operations for lattice gauge theories*, CMP 98 (1985), 17, (139)–(146),
bounds the linear part `Q_j(U₀)` of the composed new average by positive operators acting on
`|A|`: the flat average `Q_j` and the support operators

  `(Q'' A)_c = ∑_{b ∈ B(c₋) ∪ B(c₊)} L^{-d} A_b` (140),
  `(Q_j'' A)_c = ∑_{b ∈ B^j(c₋) ∪ B^j(c₊)} η^d A_b` (141),

`B(c₋) ∪ B(c₊)` the two blocks joined by the coarse link `c`. The carrier's form of the sum is
`blockPairSum π f c`, for the coarse-graining `π` of the sites (`torusBlockIndex` for one step,
`towerIndex` along the tower): the sum of `f` over the links with both ends in the fibres of
`π` over the two ends of `c`. Bałaban's weights are `L^{-d}` for one step and the inverse volume
`L^{-d j}` of a block of side `L^j` along the tower (his `η^d` with `L^j η = 1`); with these
weights the inequalities (142) hold as printed (`BlockSumMajorantTower`).

The one-step flat average acting on `|A|` is `Abelian.torusLineAverage` (`L^{-d}` times the line
sums, Bałaban's `Q` times `L`); here: its sum form `Abelian.torusLineAverage_eq_sum` and its
monotonicity. A straight line of at most `L` steps stays in its block or the next one
(`torusBlockIndex_add_nsmul_single_eq_or`), so the lines of a coarse link stay in its two blocks.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι : Type*} [Fintype ι]

/-! ### The support sum of a coarse link -/

section PairSum

variable [DecidableEq ι] {m n : ℕ}

variable (π : (ι → ZMod m) → ι → ZMod n) in
/-- **The support sum of a coarse link** (T. Bałaban, CMP 98 (1985), 17, (140)–(141), before the
weight): `∑ f(b)` over the links `b` whose two ends lie in the blocks `π⁻¹(c₋) ∪ π⁻¹(c₊)` of the
two ends `c₋ = c.site`, `c₊ = c.site + e_μ` of the coarse link `c`. -/
noncomputable def blockPairSum [NeZero m] :
    (LatticeLink (ι → ZMod m) ι → ℝ) →ₗ[ℝ] LatticeLink (ι → ZMod n) ι → ℝ where
  toFun f c := ∑ b ∈ univ.filter (fun b : LatticeLink (ι → ZMod m) ι ↦
      π b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod n)) ∧
        π (b.site + Pi.single b.dir 1) ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _)), f b
  map_add' f g := by
    funext c
    simp only [Pi.add_apply, sum_add_distrib]
  map_smul' r f := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]

variable [NeZero m] (π : (ι → ZMod m) → ι → ZMod n)

theorem blockPairSum_apply (f : LatticeLink (ι → ZMod m) ι → ℝ) (c : LatticeLink (ι → ZMod n) ι) :
    blockPairSum π f c = ∑ b ∈ univ.filter (fun b : LatticeLink (ι → ZMod m) ι ↦
      π b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod n)) ∧
        π (b.site + Pi.single b.dir 1) ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _)), f b :=
  rfl

theorem blockPairSum_nonneg {f : LatticeLink (ι → ZMod m) ι → ℝ} (hf : ∀ b, 0 ≤ f b)
    (c : LatticeLink (ι → ZMod n) ι) : 0 ≤ blockPairSum π f c :=
  sum_nonneg fun b _ ↦ hf b

theorem blockPairSum_mono {f g : LatticeLink (ι → ZMod m) ι → ℝ} (hfg : ∀ b, f b ≤ g b)
    (c : LatticeLink (ι → ZMod n) ι) : blockPairSum π f c ≤ blockPairSum π g c :=
  sum_le_sum fun b _ ↦ hfg b

/-- A link of the two blocks of `c` is counted with its value: `f b ≤ ∑` for `f ≥ 0`. -/
theorem le_blockPairSum {f : LatticeLink (ι → ZMod m) ι → ℝ} (hf : ∀ b, 0 ≤ f b)
    {c : LatticeLink (ι → ZMod n) ι} {b : LatticeLink (ι → ZMod m) ι}
    (hb : π b.site = c.site ∨ π b.site = c.site + Pi.single c.dir 1)
    (hb' : π (b.site + Pi.single b.dir 1) = c.site ∨
      π (b.site + Pi.single b.dir 1) = c.site + Pi.single c.dir 1) :
    f b ≤ blockPairSum π f c := by
  rw [blockPairSum_apply]
  refine single_le_sum (fun b _ ↦ hf b) (mem_filter.2 ⟨mem_univ _, ?_, ?_⟩)
  · rcases hb with h | h <;> simp [h]
  · rcases hb' with h | h <;> simp [h]

end PairSum

/-! ### Straight lines through the blocks -/

section Lines

variable [DecidableEq ι]

omit [Fintype ι] in
/-- **A straight step of at most one block side**: if the `μ`-coordinate of `F` is
`⌊((v + t) mod P M) / P⌋` with `t ≤ P`, that of `s` is `⌊v / P⌋`, and the other coordinates agree,
then `F = s` or `F = s + e_μ`. -/
theorem eq_or_eq_add_single_of_add_mod_div {M P : ℕ} (hP : 0 < P)
    {F s : ι → ZMod M} {μ : ι} {v t : ℕ} (ht : t ≤ P)
    (hF : F μ = (((v + t) % (P * M) / P : ℕ) : ZMod M)) (hs : s μ = ((v / P : ℕ) : ZMod M))
    (hν : ∀ ν, ν ≠ μ → F ν = s ν) :
    F = s ∨ F = s + Pi.single μ 1 := by
  rw [Nat.mod_mul_right_div_self, ZMod.natCast_mod] at hF
  have h1 : v / P ≤ (v + t) / P := Nat.div_le_div_right (Nat.le_add_right v t)
  have h2 : (v + t) / P ≤ v / P + 1 := by
    rw [← Nat.add_div_right v hP]
    exact Nat.div_le_div_right (by omega)
  rcases (show (v + t) / P = v / P ∨ (v + t) / P = v / P + 1 by omega) with h | h
  · refine Or.inl (funext fun ν ↦ ?_)
    by_cases hνμ : ν = μ
    · subst hνμ
      rw [hF, hs, h]
    · exact hν ν hνμ
  · refine Or.inr (funext fun ν ↦ ?_)
    by_cases hνμ : ν = μ
    · subst hνμ
      rw [hF, Pi.add_apply, Pi.single_eq_same, hs, h, Nat.cast_succ]
    · rw [Pi.add_apply, Pi.single_eq_of_ne hνμ, add_zero]
      exact hν ν hνμ

omit [Fintype ι] in
/-- **A straight line of at most `L` steps** from a site of `(ℤ/LM)^ι` stays in its block or in the
next one along `μ`. -/
theorem torusBlockIndex_add_nsmul_single_eq_or {L M : ℕ} [NeZero L] [NeZero M]
    (y : ι → ZMod (L * M)) (μ : ι) {t : ℕ} (ht : t ≤ L) :
    torusBlockIndex L M (y + t • Pi.single μ 1) = torusBlockIndex L M y ∨
      torusBlockIndex L M (y + t • Pi.single μ 1) = torusBlockIndex L M y + Pi.single μ 1 := by
  refine eq_or_eq_add_single_of_add_mod_div (NeZero.pos L) (v := (y μ).val) ht ?_ rfl
    fun ν hν ↦ ?_
  · simp only [torusBlockIndex, Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply,
      Pi.single_eq_same, mul_one]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  · simp only [torusBlockIndex, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hν, smul_zero,
      add_zero]

end Lines

/-! ### The one-step flat average acting on `|A|` -/

section Line

variable [LinearOrder ι] {L M : ℕ} [NeZero L]

/-- **The one-step line average as a sum over the sites of the block**:
`torusLineAverage f c = L^{-d} ∑_{p} ∑_{t < L} f(L z + p + t e_μ, μ)`, `z = c.site`. -/
theorem Abelian.torusLineAverage_eq_sum (f : LatticeLink (ι → ZMod (L * M)) ι → ℝ)
    (c : LatticeLink (ι → ZMod M) ι) :
    Abelian.torusLineAverage L M f c = ((L : ℝ) ^ Fintype.card ι)⁻¹ *
      ∑ p : ι → Fin L, ∑ t ∈ range L,
        f ⟨torusBlockSite L M c.site p + t • Pi.single c.dir 1, c.dir⟩ := by
  rw [Abelian.torusLineAverage_apply, ← mul_sum]
  refine congrArg _ ((Abelian.sum_blockOffsets_torusBlockCenter_add c.site (fun x ↦
    Abelian.pathSum (Pi.single · 1) f x (List.replicate L (c.dir, true)))).trans ?_)
  exact sum_congr rfl fun p _ ↦ Abelian.pathSum_replicate _ _ _ _

theorem Abelian.torusLineAverage_nonneg {f : LatticeLink (ι → ZMod (L * M)) ι → ℝ}
    (hf : ∀ b, 0 ≤ f b) (c : LatticeLink (ι → ZMod M) ι) :
    0 ≤ Abelian.torusLineAverage L M f c := by
  rw [Abelian.torusLineAverage_eq_sum]
  exact mul_nonneg (by positivity) (sum_nonneg fun p _ ↦ sum_nonneg fun t _ ↦ hf _)

theorem Abelian.torusLineAverage_mono {f g : LatticeLink (ι → ZMod (L * M)) ι → ℝ}
    (hfg : ∀ b, f b ≤ g b) (c : LatticeLink (ι → ZMod M) ι) :
    Abelian.torusLineAverage L M f c ≤ Abelian.torusLineAverage L M g c := by
  rw [Abelian.torusLineAverage_eq_sum, Abelian.torusLineAverage_eq_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun p _ ↦ sum_le_sum fun t _ ↦ hfg _)
    (by positivity)

end Line

end LatticeGauge
