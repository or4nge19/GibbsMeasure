/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleCovariant
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineDirichlet
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineLiftSquare
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineMass

/-!
# The rows that read the exact flat column of a bond

On the torus `(ℤ/n)^ι` with nested domains `Ω` of the blocks of side `L ^ j` and the bonds of the
levels (`LevelBond univ L k Ω`, T. Bałaban, CMP 99 (1985), 389, (3.16)), the exact flat lift
`J₀ (1 - E)` (`liftRaw_eq_liftMap_comp_one_sub`) has the column
`J_c = Ψ_c - ∑_r E_{rc} Ψ_r` for a bond `c` of level `j`, the sum over the bonds `r` of level
`j + 1` that read `Ψ_c` (`liftDefect_apply_eq_sum_of_separated`). A link of `J_c` is therefore a
link of `Ψ_c`, or a link of a column `Ψ_r` of a bond `r` of level `j + 1` whose line sum of `Ψ_c`
does not vanish. A row `c'` of level `i` reads the links `x + t e` with `x` in its block and
`t < L^i` (`e` its direction). Under the separation of the domains:

* `lev_eq_or_eq_add_one_of_liftProfile_ne_zero`: a row that reads a link of `Ψ_c` has the level of
  `c` or the next one (`4 d L ≤ ϱ`): the link has an end of layer `j`
  (`layer_eq_or_layer_eq_of_liftProfile_ne_zero`), and both ends of a link read by a bond of
  level `i` have layer `i - 1` or `i` (`layer_mem_of_isLevelBond`);
* `lev_eq_or_eq_add_one_of_reads_liftProfile_ne_zero`: **a row that reads a link of the exact
  column `J_c` has level `j` or `j + 1`** (`4 d L ≤ ϱ`, `2 d (L + 2) ≤ ϱ`): a row of level
  `j + 2` reading a link of `Ψ_r` would be a second reading after `r`, which the support form of
  the exclusion of two consecutive readings (`liftProfile_eq_zero_or_liftProfile_eq_zero`)
  forbids;
* `exists_box_of_reads_liftProfile_ne_zero`: **the box of the exact column**: for a bond `c` of
  level `j` with `12 L^{j+1} + 2 ≤ n`, the box `b + [0, 12 L^{j+1} + 2)^d` centred at a site of
  layer `j` of the blocks of `c` has only sites of layer at least `j - 1` (`local_layers_radius`,
  `2 d (6 L + 1) L ≤ ϱ`) and contains, with a margin of two blocks, the block of every row that
  reads a link of `J_c` (the support form above and the block offsets);
* `liftExactProfile`, `euclideanField_liftRaw_single`, `blockLineSum_liftExactProfile`: **the
  exact column as a real profile**: `J₀ (1 - E)` at the datum `e` on the bond `c` is
  `J_c ⊗ e`, and the line sum of `J_c` on a bond `c'` of the levels is `m_c^{d+2}` at `c' = c` and
  `0` otherwise (`levelLineSum_one_liftRaw`, read at the colour space `ℂ^1`).
* `le_layer_add_one_of_liftExactProfile_ne_zero`: every site `x` where `J_c(x, ν) ≠ 0` has
  `j ≤ layer(x) + 1` (the support conjunct of the box at its explicit corner).

The counting bounds of the columns, with no separation (`m_c = L^j`, `d = #ι`):

* `sum_inv_mul_abs_liftProfile_le`, `sum_inv_mul_abs_liftExactProfile_le`: **the columns meeting
  a link**, weighted by the inverse side: `∑_c m_c⁻¹ |Ψ_c| ≤ 2·6^d` and
  `∑_c m_c⁻¹ |J_c| ≤ 2·6^d (1 + 2·6^d)` at every link (at most two columns meet a link,
  `card_filter_liftProfile_ne_zero_le_two`);
* `sum_sum_abs_liftProfile_le`, `sum_sum_abs_liftExactProfile_le`: **the `ℓ¹` masses**
  `∑_μ ∑_x |Ψ_c| ≤ 12^d m_c^{d+1}` and `∑_μ ∑_x |J_c| ≤ 12^d (1 + 12^d) m_c^{d+1}`;
* `sum_sum_filter_blockCorner_sum_range_eq`, `sum_ite_abs_blockLineSum_le`: the lines of the
  blocks of one level sweep each link `L^i` times, so `∑_{lev r = i} |Q_r A| ≤ L^i ‖A‖₁`.
-/

@[expose] public section

open Finset

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {S T : Finset (ι → ZMod n)}

/-- **A row reads the column of a bond only at its level or the next one**: under the separation
`4 d L ≤ ϱ`, if a bond `c'` of the levels (level `i`, direction `e`) reads a link `x + t e`
(`x` in its block, `t < L^i`) at which the column `Ψ_c` of a bond `c` does not vanish, then `i` is
the level of `c` or the next one. -/
theorem lev_eq_or_eq_add_one_of_liftProfile_ne_zero (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (c : LevelBond T L k Ω) (c' : LevelBond S L k Ω) {x : ι → ZMod n} {t : ℕ}
    (hx : blockCorner L c'.1.1.1 x = c'.1.1.2) (ht : t < L ^ (c'.1.1.1 : ℕ))
    (hz : liftProfile L k Ω c c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) ≠ 0) :
    (c'.1.1.1 : ℕ) = c.1.1.1 ∨ (c'.1.1.1 : ℕ) = c.1.1.1 + 1 := by
  have hL : 0 < L := hgeom.one_le
  have hik : (c'.1.1.1 : ℕ) ≤ k := Nat.lt_succ_iff.1 c'.1.1.1.2
  have hLn : L ^ (c'.1.1.1 : ℕ) ∣ n := (pow_dvd_pow L hik).trans hgeom.pow_dvd
  -- both ends of the link lie in the two blocks of `c'`
  have h0 : blockCorner L c'.1.1.1 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) = c'.1.1.2 ∨
      blockCorner L c'.1.1.1 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) =
        c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n) := by
    have := blockCorner_add_nsmul_single hL hLn x c'.1.2 ht.le
    rwa [hx] at this
  have e : x + t • (Pi.single c'.1.2 1 : ι → ZMod n) + Pi.single c'.1.2 1 =
      x + (t + 1) • (Pi.single c'.1.2 1 : ι → ZMod n) := by rw [succ_nsmul, add_assoc]
  have h1 : blockCorner L c'.1.1.1
        (x + t • (Pi.single c'.1.2 1 : ι → ZMod n) + Pi.single c'.1.2 1) = c'.1.1.2 ∨
      blockCorner L c'.1.1.1
        (x + t • (Pi.single c'.1.2 1 : ι → ZMod n) + Pi.single c'.1.2 1) =
        c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n) := by
    have := blockCorner_add_nsmul_single hL hLn x c'.1.2 (t := t + 1) (by omega)
    rw [hx] at this
    rwa [e]
  obtain ⟨a0, b0⟩ := layer_mem_of_isLevelBond hgeom hϱ hsep hik c'.2 h0
  obtain ⟨a1, b1⟩ := layer_mem_of_isLevelBond hgeom hϱ hsep hik c'.2 h1
  rcases layer_eq_or_layer_eq_of_liftProfile_ne_zero hgeom c hz with h | h <;> omega

/-- **The rows that read the exact column of a bond have its level or the next one**: under the
separations `4 d L ≤ ϱ` and `2 d (L + 2) ≤ ϱ`, if a bond `c'` of the levels (level `i`,
direction `e`) reads a link `x + t e` (`x` in its block, `t < L^i`) of `Ψ_c`, for a bond `c` of
level `j`, or of `Ψ_r`, for a bond `r` of level `j + 1` whose line sum of `Ψ_c` does not vanish,
then `i = j` or `i = j + 1`. Every link of the exact column `J_c = Ψ_c - ∑_r E_{rc} Ψ_r` is of
this kind. -/
theorem lev_eq_or_eq_add_one_of_reads_liftProfile_ne_zero (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ₁ : 2 * Fintype.card ι * ((L : ℝ) + 2) ≤ ϱ) (hϱ₂ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) {x : ι → ZMod n} {t : ℕ}
    (hx : blockCorner L c'.1.1.1 x = c'.1.1.2) (ht : t < L ^ (c'.1.1.1 : ℕ))
    (hz : liftProfile L k Ω c c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) ≠ 0 ∨
      ∃ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, (c.1.1.1 : ℕ) + 1 = r.1.1.1 ∧
        blockLineSum L r.1.1.1 (liftProfile L k Ω c) r.1.2 r.1.1.2 ≠ 0 ∧
        liftProfile L k Ω r c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) ≠ 0) :
    (c'.1.1.1 : ℕ) = c.1.1.1 ∨ (c'.1.1.1 : ℕ) = c.1.1.1 + 1 := by
  rcases hz with hz | ⟨r, hcr, hE, hz⟩
  · exact lev_eq_or_eq_add_one_of_liftProfile_ne_zero hgeom hϱ₂ hsep c c' hx ht hz
  · rcases lev_eq_or_eq_add_one_of_liftProfile_ne_zero hgeom hϱ₂ hsep r c' hx ht hz with h | h
    · exact Or.inr (h.trans hcr.symm)
    · exfalso
      unfold blockLineSum at hE
      obtain ⟨w, hw, hw0⟩ := exists_ne_zero_of_sum_ne_zero hE
      obtain ⟨u, hu, hu0⟩ := exists_ne_zero_of_sum_ne_zero hw0
      rw [mem_filter] at hw
      rcases liftProfile_eq_zero_or_liftProfile_eq_zero hgeom hϱ₁ hsep c r c' hcr h.symm hw.2
        (mem_range.1 hu) hx ht with h' | h'
      · exact hu0 h'
      · exact hz h'


/-- **The box of the exact column of a bond, at its explicit corner**: under the separations
`2 d (L + 2) ≤ ϱ`, `4 d L ≤ ϱ` and `2 d (6 L + 1) L ≤ ϱ`, for a bond `c` of level `j` with
`12 L^{j+1} + 2 ≤ n` and a site `w` of layer `j` of the blocks of `c`, the box with corner
`b = w - 6 L^{j+1}` and side `12 L^{j+1} + 2`:
* has only sites `y` with `j ≤ layer(y) + 1`;
* contains, with a margin of two blocks, the block of every bond `c'` (level `i`) that reads a
  link `x + t e` (`x` in its block, `t < L^i`) of `Ψ_c`, or of `Ψ_r` for a bond `r` of level `j + 1`
  whose line sum of `Ψ_c` does not vanish: `(y' - b)_ν + 2 L^i ≤ 12 L^{j+1} + 2`, `y'` the block
  corner of `c'`;
* **contains every such link with a margin of two links**: its base site `x` has
  `(x - b)_ν + 2 ≤ 12 L^{j+1} + 2` for every `ν`. -/
theorem box_of_layer_of_reads_liftProfile_ne_zero (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ₁ : 2 * Fintype.card ι * ((L : ℝ) + 2) ≤ ϱ) (hϱ₂ : 4 * Fintype.card ι * L ≤ ϱ)
    (hϱ₃ : 2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    (hn : 12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2 ≤ n) {w : ι → ZMod n}
    (hw : w = c.1.1.2 ∨ w = c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
    (hwl : layer k Ω w = c.1.1.1) :
    (∀ y : ι → ZMod n,
        (∀ ν, (y ν - (w ν - ((6 * L ^ ((c.1.1.1 : ℕ) + 1) : ℕ) : ZMod n))).val <
          12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2) →
        (c.1.1.1 : ℕ) ≤ layer k Ω y + 1) ∧
      (∀ (c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (x : ι → ZMod n) (t : ℕ),
        blockCorner L c'.1.1.1 x = c'.1.1.2 → t < L ^ (c'.1.1.1 : ℕ) →
        (liftProfile L k Ω c c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) ≠ 0 ∨
          ∃ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, (c.1.1.1 : ℕ) + 1 = r.1.1.1 ∧
            blockLineSum L r.1.1.1 (liftProfile L k Ω c) r.1.2 r.1.1.2 ≠ 0 ∧
            liftProfile L k Ω r c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) ≠ 0) →
        ∀ ν, (c'.1.1.2 ν - (w ν - ((6 * L ^ ((c.1.1.1 : ℕ) + 1) : ℕ) : ZMod n))).val +
            2 * L ^ (c'.1.1.1 : ℕ) ≤ 12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2) ∧
      ∀ (μ : ι) (x : ι → ZMod n),
        (liftProfile L k Ω c μ x ≠ 0 ∨
          ∃ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, (c.1.1.1 : ℕ) + 1 = r.1.1.1 ∧
            blockLineSum L r.1.1.1 (liftProfile L k Ω c) r.1.2 r.1.1.2 ≠ 0 ∧
            liftProfile L k Ω r μ x ≠ 0) →
        ∀ ν, (x ν - (w ν - ((6 * L ^ ((c.1.1.1 : ℕ) + 1) : ℕ) : ZMod n))).val + 2 ≤
          12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2 := by
  have hL : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hjk : (c.1.1.1 : ℕ) ≤ k := Nat.lt_succ_iff.1 c.1.1.1.2
  have hLnc : L ^ (c.1.1.1 : ℕ) ∣ n := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
  obtain ⟨hyc, -, -, -, -⟩ := c.2
  have hwb : blockCorner L c.1.1.1 w = c.1.1.2 ∨
      blockCorner L c.1.1.1 w =
        c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n) := by
    rcases hw with rfl | rfl
    · exact Or.inl hyc
    · exact Or.inr (by rw [blockCorner_add_pow_smul_single hL hLnc, hyc])
  set m : ℕ := L ^ (c.1.1.1 : ℕ) with hm
  set M : ℕ := L ^ ((c.1.1.1 : ℕ) + 1) with hM
  have hm1 : 1 ≤ m := Nat.one_le_pow _ _ hL
  have hmM : m ≤ M := Nat.pow_le_pow_right hL (Nat.le_succ _)
  -- the sites of the links of `Ψ_c` and of the `Ψ_r`, from the corner of `c`
  have hsite : ∀ (μ : ι) (s : ι → ZMod n), (liftProfile L k Ω c μ s ≠ 0 ∨
      ∃ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, (c.1.1.1 : ℕ) + 1 = r.1.1.1 ∧
        blockLineSum L r.1.1.1 (liftProfile L k Ω c) r.1.2 r.1.1.2 ≠ 0 ∧
        liftProfile L k Ω r μ s ≠ 0) →
      ∀ ν, ∃ P Q : ℕ, P < 2 * m + 2 * M ∧ Q < 2 * M ∧
        s ν = c.1.1.2 ν + (P : ZMod n) - (Q : ZMod n) := by
    intro μ s hz ν
    rcases hz with hz | ⟨r, hcr, hE, hz⟩
    · have hzc := blockCorner_of_liftProfile_ne_zero hgeom c hz
      obtain ⟨B, hB, eB⟩ : ∃ B : ℕ, B < 2 * m ∧ (B : ZMod n) =
          s ν - c.1.1.2 ν :=
        ⟨_, val_sub_lt_two_mul_of_blockCorner hL hzc ν, ZMod.natCast_zmod_val _⟩
      refine ⟨B, 0, by omega, by omega, ?_⟩
      push_cast
      linear_combination -eB
    · have hrk : (r.1.1.1 : ℕ) ≤ k := Nat.lt_succ_iff.1 r.1.1.1.2
      have hLnr : L ^ (r.1.1.1 : ℕ) ∣ n := (pow_dvd_pow L hrk).trans hgeom.pow_dvd
      have hrM : L ^ (r.1.1.1 : ℕ) = M := by rw [hM, ← hcr]
      unfold blockLineSum at hE
      obtain ⟨x₁, hx₁, h₁⟩ := exists_ne_zero_of_sum_ne_zero hE
      obtain ⟨u, hu, hu0⟩ := exists_ne_zero_of_sum_ne_zero h₁
      rw [mem_filter] at hx₁
      have hw₁r : blockCorner L r.1.1.1 (x₁ + u • (Pi.single r.1.2 1 : ι → ZMod n)) =
            r.1.1.2 ∨
          blockCorner L r.1.1.1 (x₁ + u • (Pi.single r.1.2 1 : ι → ZMod n)) =
            r.1.1.2 + (L ^ (r.1.1.1 : ℕ)) • (Pi.single r.1.2 1 : ι → ZMod n) := by
        have := blockCorner_add_nsmul_single hL hLnr x₁ r.1.2 (mem_range.1 hu).le
        rwa [hx₁.2] at this
      have hw₁c := blockCorner_of_liftProfile_ne_zero hgeom c hu0
      have hzr := blockCorner_of_liftProfile_ne_zero hgeom r hz
      obtain ⟨C, hC, eC⟩ : ∃ C : ℕ, C < 2 * L ^ (r.1.1.1 : ℕ) ∧ (C : ZMod n) =
          s ν - r.1.1.2 ν :=
        ⟨_, val_sub_lt_two_mul_of_blockCorner hL hzr ν, ZMod.natCast_zmod_val _⟩
      obtain ⟨D, hD, eD⟩ : ∃ D : ℕ, D < 2 * L ^ (r.1.1.1 : ℕ) ∧ (D : ZMod n) =
          (x₁ + u • (Pi.single r.1.2 1 : ι → ZMod n)) ν - r.1.1.2 ν :=
        ⟨_, val_sub_lt_two_mul_of_blockCorner hL hw₁r ν, ZMod.natCast_zmod_val _⟩
      obtain ⟨E, hE', eE⟩ : ∃ E : ℕ, E < 2 * m ∧ (E : ZMod n) =
          (x₁ + u • (Pi.single r.1.2 1 : ι → ZMod n)) ν - c.1.1.2 ν :=
        ⟨_, val_sub_lt_two_mul_of_blockCorner hL hw₁c ν, ZMod.natCast_zmod_val _⟩
      rw [hrM] at hC hD
      refine ⟨E + C, D, by omega, hD, ?_⟩
      push_cast
      linear_combination -eC + eD - eE
  refine ⟨fun y hy ↦ ?_, fun c' x t hx ht hz ν ↦ ?_, fun μ x hz ν ↦ ?_⟩
  · -- the layers of the box, from the layer of `w`
    have hdist : torusDist w y ≤
        Fintype.card ι * (6 * (L : ℝ) + 1) * (L : ℝ) ^ layer k Ω w := by
      rw [hwl, torusDist]
      have hM' : ((6 * M + 1 : ℕ) : ℝ) ≤ (6 * (L : ℝ) + 1) * (L : ℝ) ^ (c.1.1.1 : ℕ) := by
        have h1 : (1 : ℝ) ≤ (L : ℝ) ^ (c.1.1.1 : ℕ) := one_le_pow₀ hL1
        rw [hM]
        push_cast
        rw [pow_succ]
        nlinarith
      calc ∑ ν, ((w ν - y ν).valMinAbs.natAbs : ℝ) ≤ ∑ _ν : ι, ((6 * M + 1 : ℕ) : ℝ) :=
            sum_le_sum fun ν _ ↦ by
              obtain ⟨s, hs, es⟩ : ∃ s : ℕ, s < 12 * M + 2 ∧
                  (s : ZMod n) = y ν - (w ν - ((6 * M : ℕ) : ZMod n)) :=
                ⟨_, hy ν, ZMod.natCast_zmod_val _⟩
              have e : ((((6 * M : ℕ) : ℤ) - (s : ℤ) : ℤ) : ZMod n) = w ν - y ν := by
                push_cast at es ⊢
                linear_combination -es
              have h3 : (((6 * M : ℕ) : ℤ) - (s : ℤ)).natAbs ≤ 6 * M + 1 := by omega
              exact_mod_cast (natAbs_valMinAbs_le_of_intCast_eq e).trans h3
        _ = Fintype.card ι * ((6 * M + 1 : ℕ) : ℝ) := by
            rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ Fintype.card ι * ((6 * (L : ℝ) + 1) * (L : ℝ) ^ (c.1.1.1 : ℕ)) :=
            mul_le_mul_of_nonneg_left hM' (Nat.cast_nonneg _)
        _ = Fintype.card ι * (6 * (L : ℝ) + 1) * (L : ℝ) ^ (c.1.1.1 : ℕ) := by ring
    have h := local_layers_radius hgeom.one_le hgeom.nested hsep
      (r₀ := Fintype.card ι * (6 * (L : ℝ) + 1)) (by positivity) hϱ₃ hdist
    rw [hwl] at h
    omega
  · -- the block corner of a reading row, from the corner of `c`
    have hlev := lev_eq_or_eq_add_one_of_reads_liftProfile_ne_zero hgeom hϱ₁ hϱ₂ hsep c c' hx ht hz
    have hik : (c'.1.1.1 : ℕ) ≤ k := Nat.lt_succ_iff.1 c'.1.1.1.2
    have hLn' : L ^ (c'.1.1.1 : ℕ) ∣ n := (pow_dvd_pow L hik).trans hgeom.pow_dvd
    have hiM : L ^ (c'.1.1.1 : ℕ) ≤ M := by
      rw [hM]
      exact Nat.pow_le_pow_right hL (by omega)
    have h0 : blockCorner L c'.1.1.1 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) = c'.1.1.2 ∨
        blockCorner L c'.1.1.1 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) =
          c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n) := by
      have := blockCorner_add_nsmul_single hL hLn' x c'.1.2 ht.le
      rwa [hx] at this
    obtain ⟨A, hA, eA⟩ : ∃ A : ℕ, A < 2 * L ^ (c'.1.1.1 : ℕ) ∧ (A : ZMod n) =
        (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) ν - c'.1.1.2 ν :=
      ⟨_, val_sub_lt_two_mul_of_blockCorner hL h0 ν, ZMod.natCast_zmod_val _⟩
    obtain ⟨F, hF, eF⟩ : ∃ F : ℕ, F < 2 * m ∧ (F : ZMod n) = w ν - c.1.1.2 ν :=
      ⟨_, val_sub_lt_two_mul_of_blockCorner hL hwb ν, ZMod.natCast_zmod_val _⟩
    obtain ⟨P, Q, hP, hQ, hPQ⟩ := hsite c'.1.2 _ hz ν
    -- the offset of the block corner of `c'` from the corner of the box
    have hle : Q + A + F ≤ P + 6 * M := by omega
    have heq : c'.1.1.2 ν - (w ν - ((6 * M : ℕ) : ZMod n)) =
        ((P + 6 * M - (Q + A + F) : ℕ) : ZMod n) := by
      rw [Nat.cast_sub hle]
      push_cast
      linear_combination eA + eF + hPQ
    have hval : (c'.1.1.2 ν - (w ν - ((6 * M : ℕ) : ZMod n))).val = P + 6 * M - (Q + A + F) := by
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    change (c'.1.1.2 ν - (w ν - ((6 * M : ℕ) : ZMod n))).val + 2 * L ^ (c'.1.1.1 : ℕ) ≤ 12 * M + 2
    rw [hval]
    omega
  · -- the base site of a link of `Ψ_c` or of a `Ψ_r`, from the corner of `c`
    obtain ⟨P, Q, hP, hQ, hPQ⟩ := hsite μ x hz ν
    obtain ⟨F, hF, eF⟩ : ∃ F : ℕ, F < 2 * m ∧ (F : ZMod n) = w ν - c.1.1.2 ν :=
      ⟨_, val_sub_lt_two_mul_of_blockCorner hL hwb ν, ZMod.natCast_zmod_val _⟩
    have hle : Q + F ≤ P + 6 * M := by omega
    have heq : x ν - (w ν - ((6 * M : ℕ) : ZMod n)) = ((P + 6 * M - (Q + F) : ℕ) : ZMod n) := by
      rw [Nat.cast_sub hle]
      push_cast
      linear_combination hPQ + eF
    have hval : (x ν - (w ν - ((6 * M : ℕ) : ZMod n))).val = P + 6 * M - (Q + F) := by
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    omega

/-- **The box of the exact column of a bond**: under the separations `2 d (L + 2) ≤ ϱ`,
`4 d L ≤ ϱ` and `2 d (6 L + 1) L ≤ ϱ`, for a bond `c` of level `j` with `12 L^{j+1} + 2 ≤ n` there
is a corner `b` such that every site `y` of the box `b + [0, 12 L^{j+1} + 2)^d` has
`j ≤ layer(y) + 1`, and the block corner `y'` of every bond `c'` of the levels (level `i`) that
reads a link `x + t e` (`x` in its block, `t < L^i`) of `Ψ_c`, or of `Ψ_r` for a bond `r` of level
`j + 1` whose line sum of `Ψ_c` does not vanish, has `(y' - b)_ν + 2 L^i ≤ 12 L^{j+1} + 2` for
every `ν`. The corner is `w - 6 L^{j+1}` for a site `w` of layer `j` of the blocks of `c`. -/
theorem exists_box_of_reads_liftProfile_ne_zero (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ₁ : 2 * Fintype.card ι * ((L : ℝ) + 2) ≤ ϱ) (hϱ₂ : 4 * Fintype.card ι * L ≤ ϱ)
    (hϱ₃ : 2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    (hn : 12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2 ≤ n) :
    ∃ b : ι → ZMod n,
      (∀ y : ι → ZMod n, (∀ ν, (y ν - b ν).val < 12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2) →
        (c.1.1.1 : ℕ) ≤ layer k Ω y + 1) ∧
      ∀ (c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (x : ι → ZMod n) (t : ℕ),
        blockCorner L c'.1.1.1 x = c'.1.1.2 → t < L ^ (c'.1.1.1 : ℕ) →
        (liftProfile L k Ω c c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) ≠ 0 ∨
          ∃ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, (c.1.1.1 : ℕ) + 1 = r.1.1.1 ∧
            blockLineSum L r.1.1.1 (liftProfile L k Ω c) r.1.2 r.1.1.2 ≠ 0 ∧
            liftProfile L k Ω r c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) ≠ 0) →
        ∀ ν, (c'.1.1.2 ν - b ν).val + 2 * L ^ (c'.1.1.1 : ℕ) ≤
          12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2 := by
  obtain ⟨-, -, -, hlayc, -⟩ := c.2
  obtain ⟨w, hw, hwl⟩ : ∃ w, (w = c.1.1.2 ∨
      w = c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) ∧
      layer k Ω w = c.1.1.1 := by
    rcases hlayc with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  obtain ⟨h1, h2, -⟩ :=
    box_of_layer_of_reads_liftProfile_ne_zero hgeom hϱ₁ hϱ₂ hϱ₃ hsep c hn hw hwl
  exact ⟨fun ν ↦ w ν - ((6 * L ^ ((c.1.1.1 : ℕ) + 1) : ℕ) : ZMod n), h1, h2⟩

/-- **The exact flat column of a bond** `c`: `J_c = Ψ_c - ∑_r E_{rc} Ψ_r`, the sum over the bonds
`r` one level above `c`, with `E_{rc} = m_r^{-(d+2)} (Q_r Ψ_c)`, the line sum of level `j + 1` of
`Ψ_c` on `r` divided by the weight `m_r^{d+2}`. Under the separation `ϱ > 2 d (L + 2) + 2` it is
the column of `J₀ (1 - E)` (`euclideanField_liftRaw_single`). -/
noncomputable def liftExactProfile (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (μ : ι)
    (x : ι → ZMod n) : ℝ :=
  liftProfile L k Ω c μ x - ∑ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
    (if (c.1.1.1 : ℕ) + 1 = r.1.1.1 then
      (((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
        blockLineSum L r.1.1.1 (liftProfile L k Ω c) r.1.2 r.1.1.2 else 0) *
      liftProfile L k Ω r μ x

/-- **The exact lift of a datum on one bond is its exact column** under the separation
`ϱ > 2 d (L + 2) + 2`: `J₀ (1 - E)` (`liftRaw`) at the datum `e` on the bond `c` and `0` elsewhere
is the `1`-form `J_c ⊗ e`. -/
theorem euclideanField_liftRaw_single {κ : Type*} [Fintype κ] (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (e : EuclideanSpace ℂ κ)
    (x : ι → ZMod n) (μ : ι) :
    euclideanField (liftRaw (κ := κ) univ o L k Ω (Pi.single c e)) (x, μ) =
      liftExactProfile c μ x • e := by
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hϱ₁ : 2 * Fintype.card ι * L + 2 < ϱ := by nlinarith
  have hE : ∀ r, liftDefect univ o L k Ω (Pi.single c e) r =
      (if (c.1.1.1 : ℕ) + 1 = r.1.1.1 then
        (((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
          blockLineSum L r.1.1.1 (liftProfile L k Ω c) r.1.2 r.1.1.2 else 0) • e := by
    intro r
    rw [liftDefect_apply_eq_sum_of_separated o hgeom hϱ₁ hsep,
      sum_eq_single c (fun c'' _ hc'' ↦ by rw [Pi.single_eq_of_ne hc'', smul_zero, ite_self])
        (fun h ↦ absurd (mem_univ c) h)]
    split_ifs with h
    · rw [Pi.single_eq_same, smul_smul]
    · rw [smul_zero, zero_smul]
  rw [liftRaw_eq_liftMap_comp_one_sub o hgeom hϱ hsep, LinearMap.comp_apply, euclideanField_liftMap]
  simp only [LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, smul_sub, sum_sub_distrib, hE]
  rw [sum_eq_single c (fun r _ hr ↦ by rw [Pi.single_eq_of_ne hr, smul_zero])
    (fun h ↦ absurd (mem_univ c) h), Pi.single_eq_same, liftExactProfile, sub_smul, sum_smul]
  congr 1
  exact sum_congr rfl fun r _ ↦ by rw [smul_smul, mul_comm (liftProfile L k Ω r μ x)]

/-- **The exact column is exact**: under the separation `ϱ > 2 d (L + 2) + 2`, the flat line sum of
`J_c` on a bond `c'` of the levels is `m_c^{d+2}` at `c' = c` and `0` otherwise, `m_c = L^j`. -/
theorem blockLineSum_liftExactProfile (o : List ι) (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
    blockLineSum L c'.1.1.1 (liftExactProfile c) c'.1.2 c'.1.1.2 =
      if c' = c then ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) else 0 := by
  set e : EuclideanSpace ℂ Unit := EuclideanSpace.single () 1 with he
  have h := levelLineSum_one_liftRaw (o := o) hgeom (Pi.single c e) c'
  rw [levelLineSum_one_eq_blockLineSum] at h
  have hf : (fun μ x ↦ euclideanField (liftRaw univ o L k Ω (Pi.single c e)) (x, μ)) =
      fun μ x ↦ liftExactProfile c μ x • e :=
    funext fun μ ↦ funext fun x ↦ euclideanField_liftRaw_single o hgeom hϱ hsep c e x μ
  have hlin : blockLineSum L c'.1.1.1 (fun μ x ↦ liftExactProfile c μ x • e) c'.1.2 c'.1.1.2 =
      blockLineSum L c'.1.1.1 (liftExactProfile c) c'.1.2 c'.1.1.2 • e := by
    simp only [blockLineSum, sum_smul]
  rw [hf, hlin] at h
  have h2 := congrArg (fun v : EuclideanSpace ℂ Unit ↦ v ()) h
  by_cases hc : c' = c
  · subst hc
    rw [Pi.single_eq_same] at h2
    rw [ite_eq_left rfl]
    have h3 : ((blockLineSum L c'.1.1.1 (liftExactProfile c') c'.1.2 c'.1.1.2 : ℝ) : ℂ) =
        ((((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) : ℝ) : ℂ) := by
      simpa [he, liftMoment] using h2
    exact_mod_cast h3
  · rw [Pi.single_eq_of_ne hc, smul_zero] at h2
    rw [ite_eq_right hc]
    simpa [he] using h2

/-- **The support of the exact column**: where `J_c` does not vanish, `Ψ_c` does not vanish, or
`Ψ_r` does not vanish for a bond `r` one level above `c` whose line sum of `Ψ_c` does not vanish. -/
theorem liftProfile_ne_zero_or_exists_of_liftExactProfile_ne_zero
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) {μ : ι} {x : ι → ZMod n}
    (h : liftExactProfile c μ x ≠ 0) :
    liftProfile L k Ω c μ x ≠ 0 ∨
      ∃ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, (c.1.1.1 : ℕ) + 1 = r.1.1.1 ∧
        blockLineSum L r.1.1.1 (liftProfile L k Ω c) r.1.2 r.1.1.2 ≠ 0 ∧
        liftProfile L k Ω r μ x ≠ 0 := by
  rcases eq_or_ne (liftProfile L k Ω c μ x) 0 with h0 | h0
  · right
    rw [liftExactProfile, h0, zero_sub, neg_ne_zero] at h
    obtain ⟨r, -, hr⟩ := exists_ne_zero_of_sum_ne_zero h
    split_ifs at hr with hcr
    · refine ⟨r, hcr, fun hb ↦ hr ?_, fun hp ↦ hr ?_⟩
      · rw [hb, mul_zero, zero_mul]
      · rw [hp, mul_zero]
    · exact absurd (zero_mul _) hr
  · exact Or.inl h0

/-- **The layer on the support of the exact column**: under the separations `2 d (L + 2) ≤ ϱ`,
`4 d L ≤ ϱ` and `2 d (6 L + 1) L ≤ ϱ`, for a bond `c` of level `j` with `12 L^{j+1} + 2 ≤ n`, every
site `x` with `J_c(x, ν) ≠ 0` has `j ≤ layer(x) + 1`: by the support conjunct of
`box_of_layer_of_reads_liftProfile_ne_zero` (through
`liftProfile_ne_zero_or_exists_of_liftExactProfile_ne_zero`) `x` lies in the box of the column,
all of whose sites have this layer. -/
theorem le_layer_add_one_of_liftExactProfile_ne_zero (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ₁ : 2 * Fintype.card ι * ((L : ℝ) + 2) ≤ ϱ) (hϱ₂ : 4 * Fintype.card ι * L ≤ ϱ)
    (hϱ₃ : 2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    (hn : 12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2 ≤ n) {ν : ι} {x : ι → ZMod n}
    (h : liftExactProfile c ν x ≠ 0) : (c.1.1.1 : ℕ) ≤ layer k Ω x + 1 := by
  obtain ⟨-, -, -, hlayc, -⟩ := c.2
  obtain ⟨w, hw, hwl⟩ : ∃ w, (w = c.1.1.2 ∨
      w = c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) ∧
      layer k Ω w = c.1.1.1 := by
    rcases hlayc with h' | h'
    · exact ⟨_, Or.inl rfl, h'⟩
    · exact ⟨_, Or.inr rfl, h'⟩
  obtain ⟨h1, -, h3⟩ :=
    box_of_layer_of_reads_liftProfile_ne_zero hgeom hϱ₁ hϱ₂ hϱ₃ hsep c hn hw hwl
  have hs := h3 ν x (liftProfile_ne_zero_or_exists_of_liftExactProfile_ne_zero c h)
  exact h1 x fun ν' ↦ (Nat.lt_add_of_pos_right (by norm_num)).trans_le (hs ν')

/-- **The columns meeting a link, weighted by the inverse side**: `∑_c m_c⁻¹ |Ψ_c(x, μ)| ≤ 2·6^d`,
`m_c = L^j` for a bond `c` of level `j`: at most two columns meet a link, all levels together
(`card_filter_liftProfile_ne_zero_le_two`), and `|Ψ_c| ≤ 6^d m_c` (`abs_liftProfile_le`). -/
theorem sum_inv_mul_abs_liftProfile_le (hgeom : IsMultiscaleGeometry L k Ω) (μ : ι)
    (x : ι → ZMod n) :
    ∑ c : LevelBond S L k Ω, ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * |liftProfile L k Ω c μ x| ≤
      2 * 6 ^ Fintype.card ι := by
  have hL : 0 < L := hgeom.one_le
  have hterm : ∀ c : LevelBond S L k Ω,
      ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * |liftProfile L k Ω c μ x| ≤ 6 ^ Fintype.card ι := by
    intro c
    have hm : (0 : ℝ) < (L : ℝ) ^ (c.1.1.1 : ℕ) := by positivity
    rw [inv_mul_le_iff₀ hm]
    exact (abs_liftProfile_le c μ x).trans_eq (mul_comm _ _)
  have hcard : ((#{c : LevelBond S L k Ω | liftProfile L k Ω c μ x ≠ 0} : ℕ) : ℝ) ≤ 2 := by
    exact_mod_cast card_filter_liftProfile_ne_zero_le_two hgeom μ x
  rw [← sum_filter_of_ne (p := fun c : LevelBond S L k Ω ↦ liftProfile L k Ω c μ x ≠ 0)
    fun c _ hc h ↦ hc (by rw [h, abs_zero, mul_zero])]
  refine (sum_le_card_nsmul _ _ _ fun c _ ↦ hterm c).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- **The weight of the correction carried by one column**: for a bond `r` of the levels,
`∑_c m_c⁻¹ |E_{cr}| ≤ 2·6^d m_r⁻¹`, `E_{cr} = m_r^{-(d+2)} Q_r Ψ_c` for `c` one level below `r` (the
coefficient of `Ψ_r` in the exact column `J_c`, `liftExactProfile`) and `0` otherwise: the line sum
`Q_r Ψ_c` reads the `m_r^{d+1}` links of the lines of `r`, each met by columns of total weight
`2·6^d` (`sum_inv_mul_abs_liftProfile_le`). -/
theorem sum_inv_mul_abs_ite_blockLineSum_liftProfile_le (hgeom : IsMultiscaleGeometry L k Ω)
    (r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
    ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ *
        |if (c.1.1.1 : ℕ) + 1 = r.1.1.1 then
          (((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
            blockLineSum L r.1.1.1 (liftProfile L k Ω c) r.1.2 r.1.1.2 else 0| ≤
      2 * 6 ^ Fintype.card ι * ((L : ℝ) ^ (r.1.1.1 : ℕ))⁻¹ := by
  have hL : 0 < L := hgeom.one_le
  obtain ⟨E, hE⟩ : ∃ E : LevelBond (univ : Finset (ι → ZMod n)) L k Ω →
      LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ, ∀ c r, E c r =
        if (c.1.1.1 : ℕ) + 1 = r.1.1.1 then
          (((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
            blockLineSum L r.1.1.1 (liftProfile L k Ω c) r.1.2 r.1.1.2 else 0 :=
    ⟨_, fun _ _ ↦ rfl⟩
  simp only [← hE]
  have hrk : (r.1.1.1 : ℕ) ≤ k := Nat.lt_succ_iff.1 r.1.1.1.2
  have hLn : L ^ (r.1.1.1 : ℕ) ∣ n := (pow_dvd_pow L hrk).trans hgeom.pow_dvd
  have hm : (0 : ℝ) < (L : ℝ) ^ (r.1.1.1 : ℕ) := by positivity
  have hmd : (0 : ℝ) < (((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ :=
    inv_pos.2 (pow_pos hm _)
  have hcard : ((univ.filter fun x' : ι → ZMod n ↦ blockCorner L r.1.1.1 x' = r.1.1.2).card :
      ℝ) = ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι := by
    have h := card_filter_blockCorner_eq (ι := ι) hL hLn r.1.1.2
    rw [r.2.1] at h
    rw [h]
    push_cast
    ring
  have hc : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * |E c r| ≤
        (((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
          ∑ x' ∈ univ.filter (fun x' : ι → ZMod n ↦ blockCorner L r.1.1.1 x' = r.1.1.2),
            ∑ t ∈ range (L ^ (r.1.1.1 : ℕ)), ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ *
              |liftProfile L k Ω c r.1.2 (x' + t • (Pi.single r.1.2 1 : ι → ZMod n))| := by
    intro c
    have habs : |E c r| ≤ (((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
        ∑ x' ∈ univ.filter (fun x' : ι → ZMod n ↦ blockCorner L r.1.1.1 x' = r.1.1.2),
          ∑ t ∈ range (L ^ (r.1.1.1 : ℕ)),
            |liftProfile L k Ω c r.1.2 (x' + t • (Pi.single r.1.2 1 : ι → ZMod n))| := by
      rw [hE]
      split_ifs
      · rw [abs_mul, abs_of_pos hmd]
        refine mul_le_mul_of_nonneg_left ?_ hmd.le
        simp only [blockLineSum]
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x' _ ↦ abs_sum_le_sum_abs _ _)
      · rw [abs_zero]
        exact mul_nonneg hmd.le (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hc0 : (0 : ℝ) ≤ ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ := by positivity
    refine (mul_le_mul_of_nonneg_left habs hc0).trans_eq ?_
    rw [mul_left_comm]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun x' _ ↦ by rw [mul_sum]
  calc ∑ c, ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * |E c r|
      ≤ ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          (((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
            ∑ x' ∈ univ.filter (fun x' : ι → ZMod n ↦ blockCorner L r.1.1.1 x' = r.1.1.2),
              ∑ t ∈ range (L ^ (r.1.1.1 : ℕ)), ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ *
                |liftProfile L k Ω c r.1.2 (x' + t • (Pi.single r.1.2 1 : ι → ZMod n))| :=
        sum_le_sum fun c _ ↦ hc c
    _ = (((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
          ∑ x' ∈ univ.filter (fun x' : ι → ZMod n ↦ blockCorner L r.1.1.1 x' = r.1.1.2),
            ∑ t ∈ range (L ^ (r.1.1.1 : ℕ)),
              ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
                ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ *
                  |liftProfile L k Ω c r.1.2 (x' + t • (Pi.single r.1.2 1 : ι → ZMod n))| := by
        rw [← mul_sum]
        congr 1
        exact sum_comm.trans (sum_congr rfl fun x' _ ↦ sum_comm)
    _ ≤ (((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
          ∑ x' ∈ univ.filter (fun x' : ι → ZMod n ↦ blockCorner L r.1.1.1 x' = r.1.1.2),
            ∑ t ∈ range (L ^ (r.1.1.1 : ℕ)), (2 * 6 ^ Fintype.card ι : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x' _ ↦ sum_le_sum fun t _ ↦
          sum_inv_mul_abs_liftProfile_le hgeom _ _) hmd.le
    _ = 2 * 6 ^ Fintype.card ι * ((L : ℝ) ^ (r.1.1.1 : ℕ))⁻¹ := by
        rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul, hcard]
        have hm' : (L : ℝ) ^ (r.1.1.1 : ℕ) ≠ 0 := hm.ne'
        push_cast
        field_simp
        ring

/-- **The exact columns meeting a link, weighted by the inverse side**:
`∑_c m_c⁻¹ |J_c(x, μ)| ≤ 2·6^d (1 + 2·6^d)`. The columns `Ψ_c` contribute `2·6^d`
(`sum_inv_mul_abs_liftProfile_le`). In the correction `∑_r E_{rc} Ψ_r`, a column `Ψ_r` meeting the
link carries `∑_c m_c⁻¹ |E_{rc}| ≤ 2·6^d m_r⁻¹`: the line sum `Q_r Ψ_c` reads the `m_r^{d+1}`
links of the lines of `r`, each met by columns of total weight `2·6^d`. No separation is used. -/
theorem sum_inv_mul_abs_liftExactProfile_le (hgeom : IsMultiscaleGeometry L k Ω) (μ : ι)
    (x : ι → ZMod n) :
    ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
        ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * |liftExactProfile c μ x| ≤
      2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι) := by
  have hL : 0 < L := hgeom.one_le
  have hB : (0 : ℝ) ≤ 2 * 6 ^ Fintype.card ι := by positivity
  obtain ⟨E, hE⟩ : ∃ E : LevelBond (univ : Finset (ι → ZMod n)) L k Ω →
      LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ, ∀ c r, E c r =
        if (c.1.1.1 : ℕ) + 1 = r.1.1.1 then
          (((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
            blockLineSum L r.1.1.1 (liftProfile L k Ω c) r.1.2 r.1.1.2 else 0 :=
    ⟨_, fun _ _ ↦ rfl⟩
  -- the weight of the correction carried by one column `Ψ_r`
  have hrow : ∀ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      ∑ c, ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * |E c r| ≤
        2 * 6 ^ Fintype.card ι * ((L : ℝ) ^ (r.1.1.1 : ℕ))⁻¹ := fun r ↦ by
    simpa only [hE] using sum_inv_mul_abs_ite_blockLineSum_liftProfile_le hgeom r
  -- the exact column against its two parts
  have hJ : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * |liftExactProfile c μ x| ≤
        ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * |liftProfile L k Ω c μ x| +
          ∑ r, |liftProfile L k Ω r μ x| * (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * |E c r|) := by
    intro c
    have h1 : |liftExactProfile c μ x| ≤
        |liftProfile L k Ω c μ x| + ∑ r, |E c r| * |liftProfile L k Ω r μ x| := by
      rw [liftExactProfile]
      simp only [← hE]
      refine (abs_sub _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans_eq ?_))
      exact sum_congr rfl fun r _ ↦ abs_mul _ _
    have hc0 : (0 : ℝ) ≤ ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ := by positivity
    refine (mul_le_mul_of_nonneg_left h1 hc0).trans_eq ?_
    rw [mul_add, mul_sum]
    congr 1
    exact sum_congr rfl fun r _ ↦ by ring
  calc ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
        ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * |liftExactProfile c μ x|
      ≤ ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * |liftProfile L k Ω c μ x| +
            ∑ r, |liftProfile L k Ω r μ x| * (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * |E c r|)) :=
        sum_le_sum fun c _ ↦ hJ c
    _ = ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * |liftProfile L k Ω c μ x| +
        ∑ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, |liftProfile L k Ω r μ x| *
          ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * |E c r| := by
        rw [sum_add_distrib]
        congr 1
        exact sum_comm.trans (sum_congr rfl fun r _ ↦ (mul_sum _ _ _).symm)
    _ ≤ 2 * 6 ^ Fintype.card ι + ∑ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          |liftProfile L k Ω r μ x| * (2 * 6 ^ Fintype.card ι * ((L : ℝ) ^ (r.1.1.1 : ℕ))⁻¹) :=
        add_le_add (sum_inv_mul_abs_liftProfile_le hgeom μ x)
          (sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hrow r) (abs_nonneg _))
    _ = 2 * 6 ^ Fintype.card ι + 2 * 6 ^ Fintype.card ι *
          ∑ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
            ((L : ℝ) ^ (r.1.1.1 : ℕ))⁻¹ * |liftProfile L k Ω r μ x| := by
        rw [mul_sum]
        congr 1
        exact sum_congr rfl fun r _ ↦ by ring
    _ ≤ 2 * 6 ^ Fintype.card ι + 2 * 6 ^ Fintype.card ι * (2 * 6 ^ Fintype.card ι) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_inv_mul_abs_liftProfile_le hgeom μ x) hB)
    _ = 2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι) := by ring

/-- **The `ℓ¹` mass of a column**: `∑_μ ∑_x |Ψ_c(x, μ)| ≤ 12^d m_c^{d+1}`, `m_c = L^j`. Along its
direction the column is `m_c ∏_ν φ_ν(x_ν)`, every factor is bounded by `6` (`abs_liftFactor_le`)
and vanishes at offsets `t ≥ 2 m_c` from the corner (the normal and the transverse profiles from
`m_c`, the end profile from `2 m_c - 1`), so each axis carries at most `12 m_c`. -/
theorem sum_sum_abs_liftProfile_le (c : LevelBond S L k Ω) :
    ∑ μ, ∑ x, |liftProfile L k Ω c μ x| ≤
      12 ^ Fintype.card ι * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 1) := by
  -- one axis
  have haxis : ∀ ν, ∑ a : ZMod n, |liftFactor L k Ω c.1.1.1 c.1.1.2 c.1.2 ν a| ≤
      12 * (L : ℝ) ^ (c.1.1.1 : ℕ) := by
    intro ν
    have hG : ∑ a : ZMod n, |liftFactor L k Ω c.1.1.1 c.1.1.2 c.1.2 ν a| =
        ∑ t ∈ range n,
          |liftFactor L k Ω c.1.1.1 c.1.1.2 c.1.2 ν ((t : ZMod n) + c.1.1.2 ν)| := by
      rw [← sum_zmod_val_eq_sum_range (n := n)
        (fun t ↦ |liftFactor L k Ω c.1.1.1 c.1.1.2 c.1.2 ν ((t : ZMod n) + c.1.1.2 ν)|)]
      refine Fintype.sum_equiv (Equiv.subRight (c.1.1.2 ν)) _ _ fun a ↦ ?_
      simp only [Equiv.subRight_apply, ZMod.natCast_zmod_val, sub_add_cancel]
    have h0 : ∀ t ∈ range n,
        |liftFactor L k Ω c.1.1.1 c.1.1.2 c.1.2 ν ((t : ZMod n) + c.1.1.2 ν)| ≠ 0 →
          t < 2 * L ^ (c.1.1.1 : ℕ) := by
      intro t ht hne
      rw [mem_range] at ht
      by_contra hle
      apply hne
      rw [abs_eq_zero]
      have hval : ((t : ZMod n) + c.1.1.2 ν - c.1.1.2 ν).val = t := by
        rw [add_sub_cancel_right, ZMod.val_natCast_of_lt ht]
      unfold liftFactor
      split_ifs with h1 h2
      · subst h1
        rw [hval]
        exact liftNormalProfile_eq_zero (by omega)
      · subst h1
        rw [hval]
        exact liftEndProfile_eq_zero_of_le (by omega)
      · rw [hval]
        exact liftTentProfile_eq_zero (by omega)
    have hcard : (((range n).filter (fun t ↦ t < 2 * L ^ (c.1.1.1 : ℕ))).card : ℝ) ≤
        2 * (L : ℝ) ^ (c.1.1.1 : ℕ) := by
      have h : ((range n).filter (fun t ↦ t < 2 * L ^ (c.1.1.1 : ℕ))).card ≤
          2 * L ^ (c.1.1.1 : ℕ) :=
        (card_le_card fun t ht ↦ mem_range.2 (mem_filter.1 ht).2).trans (card_range _).le
      exact_mod_cast h
    rw [hG, ← sum_filter_of_ne h0]
    refine (sum_le_card_nsmul _ _ 6 fun t _ ↦ abs_liftFactor_le _ _ _ _ _).trans ?_
    rw [nsmul_eq_mul]
    calc (((range n).filter (fun t ↦ t < 2 * L ^ (c.1.1.1 : ℕ))).card : ℝ) * 6
        ≤ 2 * (L : ℝ) ^ (c.1.1.1 : ℕ) * 6 := mul_le_mul_of_nonneg_right hcard (by norm_num)
      _ = 12 * (L : ℝ) ^ (c.1.1.1 : ℕ) := by ring
  -- the product over the axes
  have hd : ∀ μ, μ ≠ c.1.2 → ∑ x, |liftProfile L k Ω c μ x| = 0 := fun μ hμ ↦ by
    simp [liftProfile_of_ne c hμ]
  rw [Fintype.sum_eq_single c.1.2 hd]
  have hprod : ∀ x : ι → ZMod n, |liftProfile L k Ω c c.1.2 x| =
      (L : ℝ) ^ (c.1.1.1 : ℕ) * ∏ ν, |liftFactor L k Ω c.1.1.1 c.1.1.2 c.1.2 ν (x ν)| := by
    intro x
    rw [liftProfile_self, liftWeight, abs_mul, abs_of_nonneg (by positivity), abs_prod]
  simp only [hprod]
  rw [← mul_sum, ← Fintype.prod_sum (fun ν a ↦ |liftFactor L k Ω c.1.1.1 c.1.1.2 c.1.2 ν a|)]
  calc (L : ℝ) ^ (c.1.1.1 : ℕ) * ∏ ν, ∑ a, |liftFactor L k Ω c.1.1.1 c.1.1.2 c.1.2 ν a|
      ≤ (L : ℝ) ^ (c.1.1.1 : ℕ) * ∏ _ν : ι, 12 * (L : ℝ) ^ (c.1.1.1 : ℕ) :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun ν _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
          fun ν _ ↦ haxis ν) (by positivity)
    _ = 12 ^ Fintype.card ι * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 1) := by
        rw [prod_const, card_univ]
        ring

/-- **The lines of the blocks of one level sweep each link `L^i` times**: for every `f`,
`∑_y ∑_{x ∈ B_i(y)} ∑_{t < L^i} f(x + t e_μ) = L^i ∑_x f(x)`: the blocks tile the torus and every
translate of the torus is the torus. -/
theorem sum_sum_filter_blockCorner_sum_range_eq (i : ℕ) (μ : ι) (f : (ι → ZMod n) → ℝ) :
    ∑ y : ι → ZMod n, ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = y),
        ∑ t ∈ range (L ^ i), f (x + t • (Pi.single μ 1 : ι → ZMod n)) =
      (L : ℝ) ^ i * ∑ x, f x := by
  have hshift : ∀ t : ℕ,
      ∑ x : ι → ZMod n, f (x + t • (Pi.single μ 1 : ι → ZMod n)) = ∑ x, f x := fun t ↦
    Fintype.sum_equiv (Equiv.addRight (t • (Pi.single μ 1 : ι → ZMod n))) _ _ fun _ ↦ rfl
  rw [sum_fiberwise, sum_comm, sum_congr rfl fun t _ ↦ hshift t, sum_const, card_range,
    nsmul_eq_mul, Nat.cast_pow]

/-- **The rows of one level read a `1`-form at most `L^i` times**:
`∑_{r, lev r = i} |Q_r A| ≤ L^i ∑_μ ∑_x |A(x, μ)|`, `Q_r A` the flat line sum of the bond `r`
(`blockLineSum`): a bond of the levels is determined by its level, corner and direction
(`sum_sum_filter_blockCorner_sum_range_eq`). -/
theorem sum_ite_abs_blockLineSum_le {i : ℕ} (A : ι → (ι → ZMod n) → ℝ) :
    ∑ r : LevelBond S L k Ω,
        (if (r.1.1.1 : ℕ) = i then |blockLineSum L i A r.1.2 r.1.1.2| else 0) ≤
      (L : ℝ) ^ i * ∑ μ, ∑ x, |A μ x| := by
  have hinj : Set.InjOn (fun r : LevelBond S L k Ω ↦ (r.1.1.2, r.1.2))
      ↑(univ.filter fun r : LevelBond S L k Ω ↦ (r.1.1.1 : ℕ) = i) := by
    intro r hr r' hr' h
    rw [mem_coe, mem_filter] at hr hr'
    have h1 : r.1.1.2 = r'.1.1.2 := congrArg (fun p : (ι → ZMod n) × ι ↦ p.1) h
    have h2 : r.1.2 = r'.1.2 := congrArg (fun p : (ι → ZMod n) × ι ↦ p.2) h
    exact Subtype.ext (Prod.ext (Prod.ext (Fin.ext (hr.2.trans hr'.2.symm)) h1) h2)
  rw [← sum_filter]
  calc ∑ r ∈ univ.filter (fun r : LevelBond S L k Ω ↦ (r.1.1.1 : ℕ) = i),
        |blockLineSum L i A r.1.2 r.1.1.2|
      ≤ ∑ p : (ι → ZMod n) × ι, ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = p.1),
          ∑ t ∈ range (L ^ i), |A p.2 (x + t • (Pi.single p.2 1 : ι → ZMod n))| := by
        refine sum_le_sum_of_injOn (fun r : LevelBond S L k Ω ↦ (r.1.1.2, r.1.2)) hinj
          (subset_univ _) (fun r _ ↦ ?_)
          fun p _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
        change |blockLineSum L i A r.1.2 r.1.1.2| ≤ ∑ x ∈ univ.filter
          (fun x ↦ blockCorner L i x = r.1.1.2), ∑ t ∈ range (L ^ i),
            |A r.1.2 (x + t • (Pi.single r.1.2 1 : ι → ZMod n))|
        rw [blockLineSum]
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ abs_sum_le_sum_abs _ _)
    _ = ∑ μ, ∑ y : ι → ZMod n, ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = y),
          ∑ t ∈ range (L ^ i), |A μ (x + t • (Pi.single μ 1 : ι → ZMod n))| := by
        rw [Fintype.sum_prod_type, sum_comm]
    _ = ∑ μ, (L : ℝ) ^ i * ∑ x, |A μ x| :=
        sum_congr rfl fun μ _ ↦ sum_sum_filter_blockCorner_sum_range_eq i μ fun x ↦ |A μ x|
    _ = (L : ℝ) ^ i * ∑ μ, ∑ x, |A μ x| := (mul_sum _ _ _).symm

/-- **The correction coefficients of one column, weighted by the sides of the rows**: for a bond
`c` of level `j`, `∑_r m_r^{d+1} |E_{cr}| ≤ 12^d m_c^{d+1}` (`E_{cr}` as in
`sum_inv_mul_abs_ite_blockLineSum_liftProfile_le`): the rows `r` of level `j + 1` read `Ψ_c` at most
`L^{j+1}` times (`sum_ite_abs_blockLineSum_le`) and `∑_μ ∑_x |Ψ_c| ≤ 12^d m_c^{d+1}`
(`sum_sum_abs_liftProfile_le`). -/
theorem sum_pow_mul_abs_ite_blockLineSum_liftProfile_le (hgeom : IsMultiscaleGeometry L k Ω)
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
    ∑ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
        ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 1) *
          |if (c.1.1.1 : ℕ) + 1 = r.1.1.1 then
            (((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
              blockLineSum L r.1.1.1 (liftProfile L k Ω c) r.1.2 r.1.1.2 else 0| ≤
      12 ^ Fintype.card ι * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 1) := by
  have hL : 0 < L := hgeom.one_le
  have hm : (0 : ℝ) < (L : ℝ) ^ ((c.1.1.1 : ℕ) + 1) := by positivity
  have hm' : (L : ℝ) ^ ((c.1.1.1 : ℕ) + 1) ≠ 0 := hm.ne'
  have hterm : ∀ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 1) *
          |if (c.1.1.1 : ℕ) + 1 = r.1.1.1 then
            (((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
              blockLineSum L r.1.1.1 (liftProfile L k Ω c) r.1.2 r.1.1.2 else 0| =
        ((L : ℝ) ^ ((c.1.1.1 : ℕ) + 1))⁻¹ *
          (if (r.1.1.1 : ℕ) = (c.1.1.1 : ℕ) + 1 then
            |blockLineSum L ((c.1.1.1 : ℕ) + 1) (liftProfile L k Ω c) r.1.2 r.1.1.2| else 0) := by
    intro r
    by_cases h : (c.1.1.1 : ℕ) + 1 = r.1.1.1
    · rw [ite_eq_left h, ite_eq_left h.symm]
      rw [← h]
      rw [abs_mul, abs_of_pos (inv_pos.2 (pow_pos hm _))]
      field_simp
      ring
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), abs_zero, mul_zero, mul_zero]
  rw [sum_congr rfl fun r _ ↦ hterm r, ← mul_sum]
  calc ((L : ℝ) ^ ((c.1.1.1 : ℕ) + 1))⁻¹ *
        ∑ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          (if (r.1.1.1 : ℕ) = (c.1.1.1 : ℕ) + 1 then
            |blockLineSum L ((c.1.1.1 : ℕ) + 1) (liftProfile L k Ω c) r.1.2 r.1.1.2| else 0)
      ≤ ((L : ℝ) ^ ((c.1.1.1 : ℕ) + 1))⁻¹ *
          ((L : ℝ) ^ ((c.1.1.1 : ℕ) + 1) * ∑ μ, ∑ x, |liftProfile L k Ω c μ x|) :=
        mul_le_mul_of_nonneg_left (sum_ite_abs_blockLineSum_le _) (inv_pos.2 hm).le
    _ = ∑ μ, ∑ x, |liftProfile L k Ω c μ x| := inv_mul_cancel_left₀ hm' _
    _ ≤ 12 ^ Fintype.card ι * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 1) :=
        sum_sum_abs_liftProfile_le c

/-- **The `ℓ¹` mass of an exact column**: `∑_μ ∑_x |J_c(x, μ)| ≤ 12^d (1 + 12^d) m_c^{d+1}`. In the
correction `∑_r E_{rc} Ψ_r` the bonds `r` have level `j + 1`, so
`∑_r |E_{rc}| ‖Ψ_r‖₁ ≤ 12^d L^{-(j+1)} ∑_r |Q_r Ψ_c| ≤ 12^d ‖Ψ_c‖₁`
(`sum_sum_abs_liftProfile_le`, `sum_ite_abs_blockLineSum_le`). No separation is used. -/
theorem sum_sum_abs_liftExactProfile_le (hgeom : IsMultiscaleGeometry L k Ω)
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
    ∑ μ, ∑ x, |liftExactProfile c μ x| ≤
      12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι) *
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 1) := by
  have hL : 0 < L := hgeom.one_le
  have hm : (0 : ℝ) < (L : ℝ) ^ ((c.1.1.1 : ℕ) + 1) := by positivity
  obtain ⟨E, hE⟩ : ∃ E : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ, ∀ r, E r =
      if (c.1.1.1 : ℕ) + 1 = r.1.1.1 then
        (((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
          blockLineSum L r.1.1.1 (liftProfile L k Ω c) r.1.2 r.1.1.2 else 0 :=
    ⟨_, fun _ ↦ rfl⟩
  have h1 : ∀ μ x, |liftExactProfile c μ x| ≤
      |liftProfile L k Ω c μ x| + ∑ r, |E r| * |liftProfile L k Ω r μ x| := by
    intro μ x
    rw [liftExactProfile]
    simp only [← hE]
    refine (abs_sub _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans_eq ?_))
    exact sum_congr rfl fun r _ ↦ abs_mul _ _
  -- the correction carried by one column `Ψ_r`
  have hE1 : ∀ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      |E r| * ∑ μ, ∑ x, |liftProfile L k Ω r μ x| ≤ 12 ^ Fintype.card ι *
        (((L : ℝ) ^ ((c.1.1.1 : ℕ) + 1))⁻¹ *
          (if (r.1.1.1 : ℕ) = (c.1.1.1 : ℕ) + 1 then
            |blockLineSum L ((c.1.1.1 : ℕ) + 1) (liftProfile L k Ω c) r.1.2 r.1.1.2| else 0)) := by
    intro r
    have hP := sum_sum_abs_liftProfile_le r
    rw [hE]
    by_cases h : (c.1.1.1 : ℕ) + 1 = r.1.1.1
    · rw [ite_eq_left h, ite_eq_left h.symm]
      rw [← h] at hP ⊢
      rw [abs_mul, abs_of_pos (inv_pos.2 (pow_pos hm _))]
      have hm' : (L : ℝ) ^ ((c.1.1.1 : ℕ) + 1) ≠ 0 := hm.ne'
      calc (((L : ℝ) ^ ((c.1.1.1 : ℕ) + 1)) ^ (Fintype.card ι + 2))⁻¹ *
            |blockLineSum L ((c.1.1.1 : ℕ) + 1) (liftProfile L k Ω c) r.1.2 r.1.1.2| *
            ∑ μ, ∑ x, |liftProfile L k Ω r μ x|
          ≤ (((L : ℝ) ^ ((c.1.1.1 : ℕ) + 1)) ^ (Fintype.card ι + 2))⁻¹ *
            |blockLineSum L ((c.1.1.1 : ℕ) + 1) (liftProfile L k Ω c) r.1.2 r.1.1.2| *
            (12 ^ Fintype.card ι * ((L : ℝ) ^ ((c.1.1.1 : ℕ) + 1)) ^ (Fintype.card ι + 1)) :=
            mul_le_mul_of_nonneg_left hP (by positivity)
        _ = _ := by
            field_simp
            ring
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), abs_zero, zero_mul, mul_zero, mul_zero]
  -- the rows of level `j + 1` read `Ψ_c` at most `L^{j+1}` times
  have hcorr : ∑ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      (if (r.1.1.1 : ℕ) = (c.1.1.1 : ℕ) + 1 then
        |blockLineSum L ((c.1.1.1 : ℕ) + 1) (liftProfile L k Ω c) r.1.2 r.1.1.2| else 0) ≤
      (L : ℝ) ^ ((c.1.1.1 : ℕ) + 1) * ∑ μ, ∑ x, |liftProfile L k Ω c μ x| :=
    sum_ite_abs_blockLineSum_le _
  have hsum : ∑ μ, ∑ x, |liftExactProfile c μ x| ≤ ∑ μ, ∑ x, |liftProfile L k Ω c μ x| +
      ∑ r, |E r| * ∑ μ, ∑ x, |liftProfile L k Ω r μ x| := by
    refine (sum_le_sum fun μ _ ↦ sum_le_sum fun x _ ↦ h1 μ x).trans_eq ?_
    simp only [sum_add_distrib]
    congr 1
    simp only [mul_sum]
    exact (sum_congr rfl fun μ _ ↦ sum_comm).trans sum_comm
  calc ∑ μ, ∑ x, |liftExactProfile c μ x|
      ≤ ∑ μ, ∑ x, |liftProfile L k Ω c μ x| +
          ∑ r, |E r| * ∑ μ, ∑ x, |liftProfile L k Ω r μ x| := hsum
    _ ≤ ∑ μ, ∑ x, |liftProfile L k Ω c μ x| +
          ∑ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, 12 ^ Fintype.card ι *
            (((L : ℝ) ^ ((c.1.1.1 : ℕ) + 1))⁻¹ *
              (if (r.1.1.1 : ℕ) = (c.1.1.1 : ℕ) + 1 then
                |blockLineSum L ((c.1.1.1 : ℕ) + 1) (liftProfile L k Ω c) r.1.2 r.1.1.2|
                else 0)) :=
        add_le_add le_rfl (sum_le_sum fun r _ ↦ hE1 r)
    _ = ∑ μ, ∑ x, |liftProfile L k Ω c μ x| + 12 ^ Fintype.card ι *
          (((L : ℝ) ^ ((c.1.1.1 : ℕ) + 1))⁻¹ *
            ∑ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
              (if (r.1.1.1 : ℕ) = (c.1.1.1 : ℕ) + 1 then
                |blockLineSum L ((c.1.1.1 : ℕ) + 1) (liftProfile L k Ω c) r.1.2 r.1.1.2|
                else 0)) := by
        rw [← mul_sum, ← mul_sum]
    _ ≤ ∑ μ, ∑ x, |liftProfile L k Ω c μ x| + 12 ^ Fintype.card ι *
          (((L : ℝ) ^ ((c.1.1.1 : ℕ) + 1))⁻¹ *
            ((L : ℝ) ^ ((c.1.1.1 : ℕ) + 1) * ∑ μ, ∑ x, |liftProfile L k Ω c μ x|)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcorr (inv_pos.2 hm).le) (by positivity))
    _ = (1 + 12 ^ Fintype.card ι) * ∑ μ, ∑ x, |liftProfile L k Ω c μ x| := by
        rw [inv_mul_cancel_left₀ hm.ne']
        ring
    _ ≤ (1 + 12 ^ Fintype.card ι) *
          (12 ^ Fintype.card ι * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 1)) :=
        mul_le_mul_of_nonneg_left (sum_sum_abs_liftProfile_le c) (by positivity)
    _ = 12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 1) := by ring

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.lev_eq_or_eq_add_one_of_liftProfile_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.lev_eq_or_eq_add_one_of_liftProfile_ne_zero

/-- info:
'LatticeGauge.Multiscale.lev_eq_or_eq_add_one_of_reads_liftProfile_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.lev_eq_or_eq_add_one_of_reads_liftProfile_ne_zero

/-- info:
'LatticeGauge.Multiscale.exists_box_of_reads_liftProfile_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_box_of_reads_liftProfile_ne_zero

/-- info:
'LatticeGauge.Multiscale.euclideanField_liftRaw_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.euclideanField_liftRaw_single

/-- info:
'LatticeGauge.Multiscale.blockLineSum_liftExactProfile'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.blockLineSum_liftExactProfile

/-- info:
'LatticeGauge.Multiscale.liftProfile_ne_zero_or_exists_of_liftExactProfile_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.liftProfile_ne_zero_or_exists_of_liftExactProfile_ne_zero

/-- info:
'LatticeGauge.Multiscale.sum_inv_mul_abs_liftProfile_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_inv_mul_abs_liftProfile_le

/-- info:
'LatticeGauge.Multiscale.sum_inv_mul_abs_liftExactProfile_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_inv_mul_abs_liftExactProfile_le

/-- info:
'LatticeGauge.Multiscale.sum_sum_abs_liftProfile_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_sum_abs_liftProfile_le

/-- info:
'LatticeGauge.Multiscale.sum_ite_abs_blockLineSum_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_ite_abs_blockLineSum_le

/-- info:
'LatticeGauge.Multiscale.sum_sum_abs_liftExactProfile_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_sum_abs_liftExactProfile_le

/-- info:
'LatticeGauge.Multiscale.sum_sum_filter_blockCorner_sum_range_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_sum_filter_blockCorner_sum_range_eq

/-- info:
'LatticeGauge.Multiscale.box_of_layer_of_reads_liftProfile_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.box_of_layer_of_reads_liftProfile_ne_zero

/-- info:
'LatticeGauge.Multiscale.sum_inv_mul_abs_ite_blockLineSum_liftProfile_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_inv_mul_abs_ite_blockLineSum_liftProfile_le

/-- info:
'LatticeGauge.Multiscale.sum_pow_mul_abs_ite_blockLineSum_liftProfile_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_pow_mul_abs_ite_blockLineSum_liftProfile_le

/-- info:
'LatticeGauge.Multiscale.le_layer_add_one_of_liftExactProfile_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.le_layer_add_one_of_liftExactProfile_ne_zero
