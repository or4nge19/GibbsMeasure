/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CombGauge
public import GibbsMeasure.Model.LatticeGauge.WilsonSymmetry

/-!
# The comb gauge on the double block of a coarse link, at a rate linear in the curvature

T. Bałaban, CMP 98 (1985) 17, proof of Proposition 1 (the axial gauge `V₀ = V^{v₀}` from a site,
`|V₀(x, x + e_μ) - 1| < (|x₁ - y₁| + ⋯) α₀`, before (46)), localised to the double block
`B(c₋) ∪ B(c₊)` of a coarse link `c` (98/D first paragraph: one step reads only the bonds of the
two blocks). This is part (c) of the witness chain of D3 (the background bundle `IsStepChartAt`,
compiled in `LargeField/StepChartAt` with its witness):
on the torus of side `L M` (`M ≥ 4`), a unitary background whose
plaquettes with all corners in the double block are within `α` of `1` is, in the comb gauge from
the corner of the block of `c₋`, `exp (i Y)` on the bonds of the integer double box (whose
reductions are links of the double block) with `‖Y‖ ≤ (π / 2) (d - 1) (2 L - 1) α`: Hermitian
links LINEAR in the curvature, under the plaquette
premise of D3's (139) clause localised to the double block. The analytic content is the comb
estimate of Lemma I-10-51 of YM3 (`norm_gaugeTransform_combGauge_sub_one_le`, the bound
`ϖ ∑_{μ ∈ o₂} |x_μ - y_μ|`), here in every dimension; the carrier's
`exists_towerNewCoordC_eq_unitaryConj_smallPlaquettes` has the same gauge without a rate and with
a premise on every plaquette of the torus.

## Main statements

* `norm_gaugeTransform_combGauge_sub_one_le_card` and
  `exp_argSelfAdjoint_gaugeTransform_combGauge_card`: (I-10-52) and its logarithm clause in every
  dimension, with `(d - 1) s` in place of `2 s`.
* `torusBlockIndex_torusCast_of_mem_integerBox`: the integer box `[L ĉ, L ĉ + (L - 1) + L e_μ]`
  (`ĉ` the representatives of `c₋`, `μ` the direction of `c`) reduces into the double block of `c`.
* `forall_mem_corners_torusCast_of_mem_integerBox`: a plaquette of an integer box reduces to a
  plaquette whose four corners lie in the reduced box.
* `exp_argSelfAdjoint_gaugeTransform_combGauge_doubleBlock`: part (c).
-/

@[expose] public section

open Complex
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [LinearOrder ι]

section Comb

variable {K : ℕ} [NeZero K]

/-- **(I-10-52) in every dimension** (Lemma I-10-51 of YM3, L5560–5612; at `d = 3` it is
`norm_gaugeTransform_combGauge_sub_one_le_min`): on a box of the torus with at most `s + 1` sites
in each direction (its plaquettes within `ϖ` of `1`), the comb-gauged bond is within
`(d - 1) s ϖ` of `1`: at most `d - 1` directions follow the direction of the bond in the order,
each with a displacement at most `s`. -/
theorem norm_gaugeTransform_combGauge_sub_one_le_card [Fintype ι] {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {W : LatticeLink (ι → ZMod K) ι → unitary A} {a b : ι → ℤ} {ϖ : ℝ}
    (hϖ : 0 ≤ ϖ)
    (hW : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) W
          ⟨ZMod.torusCast K p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ : unitary A) : A) - 1‖ ≤ ϖ)
    {s : ℕ} (hs : ∀ μ, b μ - a μ ≤ s)
    {y m : ι → ℤ} (hy : y ∈ integerBox a b) (hK : ∀ μ, 2 * (b μ - y μ) < K ∧ 2 * (y μ - a μ) < K)
    (hm : m ∈ integerBox a b) {ν : ι} (hm' : m + Pi.single ν 1 ∈ integerBox a b) :
    ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (combGauge o (ZMod.torusCast K y) W) W ⟨ZMod.torusCast K m, ν⟩ : unitary A) : A) - 1‖ ≤
      ((Fintype.card ι - 1) * s : ℕ) * ϖ := by
  obtain ⟨o₁, o₂, rfl⟩ := List.append_of_mem (ho' ν)
  refine (norm_gaugeTransform_combGauge_sub_one_le ho ho' hW hy hK hm hm').trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) hϖ)
  have hlen : (o₁ ++ ν :: o₂).length = Fintype.card ι := by
    rw [← List.toFinset_card_of_nodup ho]
    congr 1
    ext μ
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact ho' μ
  have h₂ : o₂.length ≤ Fintype.card ι - 1 := by
    simp only [List.length_append, List.length_cons] at hlen
    omega
  calc (o₂.map fun μ ↦ (m μ - y μ).natAbs).sum ≤
        (o₂.map fun μ ↦ (m μ - y μ).natAbs).length • s :=
        List.sum_le_length_nsmul _ _ fun k hk ↦ by
          obtain ⟨μ, -, rfl⟩ := List.mem_map.1 hk
          have := hy μ
          have := hm μ
          have := hs μ
          omega
    _ ≤ (Fintype.card ι - 1) * s := by
        rw [List.length_map, smul_eq_mul]
        exact Nat.mul_le_mul_right _ h₂

/-- **The logarithm clause of Lemma I-10-51 in every dimension** (L5577–5578, L5618–5626): if
`(d - 1) s ϖ < 2`, every comb-gauged bond `u` with endpoints in the box is `e^{i arg u}`
(`argSelfAdjoint`), with `‖arg u‖ ≤ (π / 2) (d - 1) s ϖ`. -/
theorem exp_argSelfAdjoint_gaugeTransform_combGauge_card [Fintype ι] {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {W : LatticeLink (ι → ZMod K) ι → unitary A} {a b : ι → ℤ} {ϖ : ℝ}
    (hϖ : 0 ≤ ϖ)
    (hW : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) W
          ⟨ZMod.torusCast K p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ : unitary A) : A) - 1‖ ≤ ϖ)
    {s : ℕ} (hs : ∀ μ, b μ - a μ ≤ s) (h2 : ((Fintype.card ι - 1) * s : ℕ) * ϖ < 2)
    {y m : ι → ℤ} (hy : y ∈ integerBox a b) (hK : ∀ μ, 2 * (b μ - y μ) < K ∧ 2 * (y μ - a μ) < K)
    (hm : m ∈ integerBox a b) {ν : ι} (hm' : m + Pi.single ν 1 ∈ integerBox a b) :
    NormedSpace.exp (Complex.I • (Unitary.argSelfAdjoint (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (combGauge o (ZMod.torusCast K y) W) W
          ⟨ZMod.torusCast K m, ν⟩) : A)) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (combGauge o (ZMod.torusCast K y) W) W ⟨ZMod.torusCast K m, ν⟩ ∧
      ‖Unitary.argSelfAdjoint (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (combGauge o (ZMod.torusCast K y) W) W
          ⟨ZMod.torusCast K m, ν⟩)‖ ≤ π / 2 * (((Fintype.card ι - 1) * s : ℕ) * ϖ) := by
  have h := norm_gaugeTransform_combGauge_sub_one_le_card ho ho' hϖ hW hs hy hK hm hm'
  exact ⟨exp_I_smul_argSelfAdjoint (h.trans_lt h2),
    (Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one _).trans
      (mul_le_mul_of_nonneg_left h (by positivity))⟩

end Comb

/-- **A plaquette of an integer box reduces to a plaquette with its corners in the reduced box**:
if the reduction of every point of the integer box `∏_μ [lo μ, hi μ]` lies in `S`, the four
corners of the reduction to `(ℤ/K)^ι` of a plaquette whose site and opposite corner lie in the box
lie in `S`. -/
theorem forall_mem_corners_torusCast_of_mem_integerBox [Fintype ι] {K : ℕ} {lo hi : ι → ℤ}
    {S : Set (ι → ZMod K)} (hS : ∀ x ∈ integerBox lo hi, ZMod.torusCast K x ∈ S)
    {p : LatticePlaquette (ι → ℤ) ι} (hp : p.site ∈ integerBox lo hi)
    (hp' : p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox lo hi) :
    ∀ x ∈ (⟨ZMod.torusCast K p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
      LatticePlaquette (ι → ZMod K) ι).corners (Pi.single · 1), x ∈ S := by
  have hmem {y : ι → ℤ} (h1 : p.site ≤ y)
      (h2 : y ≤ p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1) : y ∈ integerBox lo hi :=
    fun μ ↦ ⟨(hp μ).1.trans (h1 μ), (h2 μ).trans (hp' μ).2⟩
  have hs (μ : ι) : (0 : ι → ℤ) ≤ Pi.single μ 1 := Pi.single_nonneg.2 zero_le_one
  have h1 : p.site + Pi.single p.dir1 1 ∈ integerBox lo hi :=
    hmem (le_add_of_nonneg_right (hs _)) (le_add_of_nonneg_right (hs _))
  have h2 : p.site + Pi.single p.dir2 1 ∈ integerBox lo hi := by
    refine hmem (le_add_of_nonneg_right (hs _)) ?_
    rw [add_right_comm]
    exact le_add_of_nonneg_right (hs _)
  have hc (y : ι → ℤ) (μ : ι) :
      ZMod.torusCast K y + Pi.single μ 1 = ZMod.torusCast K (y + Pi.single μ 1) := by
    rw [map_add, ZMod.torusCast_single]
  intro x hx
  obtain ⟨l, hl, hxl⟩ := hx
  rcases LatticePlaquette.mem_links.1 hl with rfl | rfl | rfl | rfl <;>
    rcases hxl with rfl | rfl <;> try dsimp only
  all_goals first
    | exact hS _ hp
    | (rw [hc]; exact hS _ h1)
    | (rw [hc]; exact hS _ h2)
    | (rw [hc, hc]; exact hS _ hp')
    | (rw [hc, hc, add_right_comm]; exact hS _ hp')

/-- **The integer double box reduces into the double block** of a coarse link `c` of the torus
`(ℤ/M)^ι` (blocks of side `L`): with `ĉ` the representatives `0 ≤ ĉ < M` of `c₋` and `μ` the
direction of `c`, every point of `[L ĉ, L ĉ + (L - 1) + L e_μ]` reduces to a site of the torus of
side `L M` in the block of `c₋` or of `c₋ + e_μ` (`torusBlockIndex`). -/
theorem torusBlockIndex_torusCast_of_mem_integerBox {L M : ℕ} [NeZero L] [NeZero M]
    (c : LatticeLink (ι → ZMod M) ι) {m : ι → ℤ}
    (hm : m ∈ integerBox (fun κ ↦ (L : ℤ) * (c.site κ).val)
      (fun κ ↦ (L : ℤ) * (c.site κ).val + (L - 1) + if κ = c.dir then (L : ℤ) else 0)) :
    torusBlockIndex L M (ZMod.torusCast (L * M) m) = c.site ∨
      torusBlockIndex L M (ZMod.torusCast (L * M) m) = c.site + Pi.single c.dir 1 := by
  have hL : 0 < L := NeZero.pos L
  have H : ∀ κ (k : ℕ), m κ = (L : ℤ) * (c.site κ).val + k →
      torusBlockIndex L M (ZMod.torusCast (L * M) m) κ =
        (((c.site κ).val + k / L : ℕ) : ZMod M) := by
    intro κ k hk
    have hx : ZMod.torusCast (L * M) m κ = ((L * (c.site κ).val + k : ℕ) : ZMod (L * M)) := by
      rw [ZMod.torusCast_apply, hk, ← Int.cast_natCast (R := ZMod (L * M)), Nat.cast_add,
        Nat.cast_mul]
    change (((ZMod.torusCast (L * M) m κ).val / L : ℕ) : ZMod M) = _
    rw [hx, ZMod.val_natCast, Nat.mod_mul_right_div_self, ZMod.natCast_mod, Nat.mul_add_div hL]
  have hk : ∀ κ, ∃ k : ℕ, m κ = (L : ℤ) * (c.site κ).val + k := fun κ ↦ by
    have h1 : (L : ℤ) * (c.site κ).val ≤ m κ := (hm κ).1
    exact ⟨(m κ - (L : ℤ) * (c.site κ).val).natAbs, by omega⟩
  by_cases hd : m c.dir < (L : ℤ) * (c.site c.dir).val + L
  · left
    funext κ
    obtain ⟨k, hkκ⟩ := hk κ
    have h2 : m κ ≤ (L : ℤ) * (c.site κ).val + (L - 1) + if κ = c.dir then (L : ℤ) else 0 :=
      (hm κ).2
    have hkL : k < L := by
      by_cases hκ : κ = c.dir
      · subst hκ
        omega
      · rw [ite_eq_right hκ] at h2
        omega
    rw [H κ k hkκ, Nat.div_eq_of_lt hkL, Nat.add_zero, ZMod.natCast_zmod_val]
  · right
    funext κ
    obtain ⟨k, hkκ⟩ := hk κ
    have h2 : m κ ≤ (L : ℤ) * (c.site κ).val + (L - 1) + if κ = c.dir then (L : ℤ) else 0 :=
      (hm κ).2
    rw [H κ k hkκ, Pi.add_apply]
    by_cases hκ : κ = c.dir
    · subst hκ
      rw [ite_eq_left rfl] at h2
      have hk1 : k / L = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [hk1, Pi.single_eq_same, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    · rw [ite_eq_right hκ] at h2
      have hkL : k < L := by omega
      rw [Nat.div_eq_of_lt hkL, Nat.add_zero, ZMod.natCast_zmod_val, Pi.single_eq_of_ne hκ,
        add_zero]

/-- **Part (c) of the witness chain of D3: the comb gauge on the double block at a rate linear in
the curvature** (CMP 98, proof of Proposition 1, before (46), localised to the double block; the
plaquette premise is that of the (139) clause of D3 in the reviewer's localised text, RULING 21
item 4 (ii)): on the torus of side `L M` with `M ≥ 4`, let the plaquettes of a unitary background
`U` with all four corners in the double block of the coarse link `c` be within `α` of `1`, with
`(d - 1) (2 L - 1) α < 2`. Let `[a, b]` be the integer double box of `c` (`a = L ĉ`,
`b = L ĉ + (L - 1) + L e_μ`) and `h` the comb gauge from the corner `a` of the block of `c₋`, in
an order `o` of all directions. Then for every bond `⟨x, ν⟩` with `x`, `x + e_ν` in the integer
box both ends reduce into the double block, and the gauged link `U^h(x, ν)` is `exp (i Y)` with
`Y = arg U^h(x, ν)` Hermitian and `‖Y‖ ≤ (π / 2) (d - 1) (2 L - 1) α`. That every link of the
double block is such a bond (`M ≥ 3`) is `exists_mem_integerBox_of_mem_doubleBlockLinks`, and
the conclusion at every link of the double block is
`exp_argSelfAdjoint_gaugeTransform_combGauge_of_mem_doubleBlockLinks` (both in
`LargeField/DoubleBlockLinksCombGauge`). D3 itself is compiled in `LargeField/StepChartAt`
with its witness. -/
theorem exp_argSelfAdjoint_gaugeTransform_combGauge_doubleBlock [Fintype ι] {L M : ℕ} [NeZero L]
    [NeZero M] (hM : 4 ≤ M) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (U : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι) {α : ℝ}
    (hα : 0 ≤ α)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
        torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ α)
    (h2 : ((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α < 2) {a b : ι → ℤ}
    (ha : a = fun κ ↦ (L : ℤ) * (c.site κ).val)
    (hb : b = fun κ ↦ (L : ℤ) * (c.site κ).val + (L - 1) + if κ = c.dir then (L : ℤ) else 0)
    {m : ι → ℤ} {ν : ι} (hm : m ∈ integerBox a b) (hm' : m + Pi.single ν 1 ∈ integerBox a b) :
    (torusBlockIndex L M (ZMod.torusCast (L * M) m) = c.site ∨
      torusBlockIndex L M (ZMod.torusCast (L * M) m) = c.site + Pi.single c.dir 1) ∧
    (torusBlockIndex L M (ZMod.torusCast (L * M) (m + Pi.single ν 1)) = c.site ∨
      torusBlockIndex L M (ZMod.torusCast (L * M) (m + Pi.single ν 1)) =
        c.site + Pi.single c.dir 1) ∧
    NormedSpace.exp (Complex.I • (Unitary.argSelfAdjoint (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (combGauge o (ZMod.torusCast (L * M) a) U) U
          ⟨ZMod.torusCast (L * M) m, ν⟩) : A)) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (combGauge o (ZMod.torusCast (L * M) a) U) U ⟨ZMod.torusCast (L * M) m, ν⟩ ∧
      ‖Unitary.argSelfAdjoint (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (combGauge o (ZMod.torusCast (L * M) a) U) U
          ⟨ZMod.torusCast (L * M) m, ν⟩)‖ ≤
        π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) := by
  have hL : 0 < L := NeZero.pos L
  have hbox : ∀ x ∈ integerBox a b, ZMod.torusCast (L * M) x ∈
      {x' | torusBlockIndex L M x' = c.site ∨
        torusBlockIndex L M x' = c.site + Pi.single c.dir 1} := fun x hx ↦ by
    subst ha hb
    exact torusBlockIndex_torusCast_of_mem_integerBox c hx
  have hW : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) U
          ⟨ZMod.torusCast (L * M) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ : unitary A) : A) -
            1‖ ≤ α :=
    fun p hp hp' ↦ hU _ (forall_mem_corners_torusCast_of_mem_integerBox hbox hp hp')
  have hs : ∀ μ, b μ - a μ ≤ ((2 * L - 1 : ℕ) : ℤ) := fun μ ↦ by
    subst ha hb
    dsimp only
    split_ifs <;> omega
  have hy : a ∈ integerBox a b := fun μ ↦ ⟨le_rfl, by
    subst ha hb
    dsimp only
    split_ifs <;> omega⟩
  have hLM : 2 * (2 * L - 1) < L * M := by
    have := Nat.mul_le_mul_left L hM
    omega
  have hLM0 : (0 : ℤ) < ((L * M : ℕ) : ℤ) := Nat.cast_pos.2 (Nat.mul_pos hL (NeZero.pos M))
  have hK : ∀ μ, 2 * (b μ - a μ) < ((L * M : ℕ) : ℤ) ∧ 2 * (a μ - a μ) < ((L * M : ℕ) : ℤ) :=
    fun μ ↦ by
      have h1 := hs μ
      have h3 : ((2 * (2 * L - 1) : ℕ) : ℤ) < ((L * M : ℕ) : ℤ) := Nat.cast_lt.2 hLM
      constructor <;> omega
  obtain ⟨he, hn⟩ :=
    exp_argSelfAdjoint_gaugeTransform_combGauge_card ho ho' hα hW hs h2 hy hK hm hm'
  exact ⟨hbox m hm, hbox _ hm', he, hn⟩

/-- **Witness of part (c): a pure gauge field** (non-flat links when `g` is not constant): for
every gauge function `g`, the field `1^g` satisfies the hypotheses of
`exp_argSelfAdjoint_gaugeTransform_combGauge_doubleBlock` at `α = 0`; the bond `⟨a, μ⟩` (`a` the
corner of the block of `c₋`, `μ` the direction of `c`) is a bond of the integer double box; and the
comb gauge from `a` returns every bond of the box to `1`. -/
theorem gaugeTransform_combGauge_gaugeTransform_one_doubleBlock [Finite ι] {L M : ℕ} [NeZero L]
    [NeZero M] (hM : 4 ≤ M) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (g : (ι → ZMod (L * M)) → unitary A) (c : LatticeLink (ι → ZMod M) ι) {a b : ι → ℤ}
    (ha : a = fun κ ↦ (L : ℤ) * (c.site κ).val)
    (hb : b = fun κ ↦ (L : ℤ) * (c.site κ).val + (L - 1) + if κ = c.dir then (L : ℤ) else 0) :
    (a ∈ integerBox a b ∧ a + Pi.single c.dir 1 ∈ integerBox a b) ∧
    ∀ (m : ι → ℤ) (ν : ι), m ∈ integerBox a b → m + Pi.single ν 1 ∈ integerBox a b →
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (combGauge o (ZMod.torusCast (L * M) a)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g 1))
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g 1)
          ⟨ZMod.torusCast (L * M) m, ν⟩ = 1 := by
  have : Fintype ι := Fintype.ofFinite ι
  have hL : 0 < L := NeZero.pos L
  have hU : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
        torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g
          (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)) p : unitary A) : A) - 1‖ ≤ 0 :=
    fun p _ ↦ by
      rw [norm_plaquetteHolonomy_gaugeTransform_sub_one]
      simp [plaquetteHolonomy, squareHolonomy]
  refine ⟨⟨fun μ ↦ ⟨le_rfl, ?_⟩, fun μ ↦ ⟨?_, ?_⟩⟩, fun m ν hm hm' ↦ ?_⟩
  · subst ha hb
    dsimp only
    split_ifs <;> omega
  · subst ha hb
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> omega
  · subst ha hb
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> omega
  · obtain ⟨-, -, he, hn⟩ := exp_argSelfAdjoint_gaugeTransform_combGauge_doubleBlock hM ho ho'
      _ c le_rfl hU (by rw [mul_zero]; norm_num) ha hb hm hm'
    have h0 := norm_le_zero_iff.1 (le_of_le_of_eq hn (by rw [mul_zero, mul_zero]))
    apply Subtype.ext
    rw [← he, h0]
    simp

end LatticeGauge
