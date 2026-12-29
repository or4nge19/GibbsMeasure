/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePatchField

/-!
# The multiscale slice of `1`-forms (flat)

On the torus `(ℤ/n)^ι` with a multiscale geometry `Ω` (`IsMultiscaleGeometry L k Ω`,
`3 L^k < n`) separated by `ϱ L^j` with `ϱ ≥ sliceSeparation d L = 4 d L + 4 d + 2`, every
`1`-form `A` is, up to the gradient of a field `Λ` with vanishing sums on every cell (a gauge
direction of `N(Q')`, T. Bałaban, CMP 99 (1985), 389, (3.21) at `U = 1`), controlled by its curl
and its line sums on the bonds of the levels (CMP 99 (3.16), `IsLevelBond`)
(`exists_sum_layer_eq_zero_and_sum_div_norm_sub_grad_sq_le`):

  `∑_{μ, x} ℓ(x)^{-2} ‖A μ x - ∇_μ Λ x‖² ≤ K (∑_{μ, ν, x} ‖curl A‖² + blockLineEnergy A)`,

`blockLineEnergy A = ∑_{j ≤ k} ∑_{bonds of level j} ℓ_j^{-d-4} ‖Q_j A‖²`, `K = multiscaleSliceConst
d L` depending on `d` and `L` only (uniform in `n`, `k` and the domains). The patches
(`MultiscalePatch`) carry local fields (`exists_patchField`), glued across the layers
(`IsPatchCover.exists_sum_layer_eq_zero_and_sum_div_norm_sub_grad_sq_le`). The line sums of a near
bond of level `j` are those of a bond of level `j`, or, when both its blocks have layer `j - 1`,
are bounded by the line sums of level `j - 1` between their sub-blocks
(`norm_blockLineSum_succ_sq_le`, `levelBondWeight_mul_norm_sq_le_lineBound`).

**The colour form**
(`exists_sum_euclideanField_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_multiscale`) is the
hypothesis `hP` of `Matrix.sum_mul_norm_sq_le_gaugeFixed_of_defect` at the flat field on a
multiscale geometry: `∑ ℓ^{-2} ‖v - D w‖² ≤ K max(1, a⁻¹) (‖C (v - D w)‖² +
lineAverageEnergy univ o L k Ω 1 a (v - D w))`.
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-! ### The energy of the line sums on the bonds of the levels -/

section Energy

variable (L k Ω) in
/-- **The term of a bond of level `j`** in the averaging energy (`a = 1`, every site). -/
noncomputable def levelLineTerm (A : ι → (ι → ZMod n) → E) (j : ℕ) (y : ι → ZMod n) (μ : ι) :
    ℝ :=
  if IsLevelBond univ L k Ω j y μ then
    levelBondWeight (Fintype.card ι) L j 1 * ‖blockLineSum L j A μ y‖ ^ 2 else 0

variable (L k Ω) in
/-- **The averaging energy of the line sums** (CMP 99 (3.16) at `a = 1`, `S` the torus):
`∑_{j ≤ k} ∑_{bonds of level j} ℓ_j^{-d-4} ‖Q_j A‖²`. -/
noncomputable def blockLineEnergy (A : ι → (ι → ZMod n) → E) : ℝ :=
  ∑ j ∈ range (k + 1), ∑ y, ∑ μ, levelLineTerm L k Ω A j y μ

omit [InnerProductSpace ℝ E] in
theorem levelLineTerm_nonneg (A : ι → (ι → ZMod n) → E) (j : ℕ) (y : ι → ZMod n) (μ : ι) :
    0 ≤ levelLineTerm L k Ω A j y μ := by
  unfold levelLineTerm levelBondWeight
  split_ifs
  · positivity
  · exact le_rfl

omit [InnerProductSpace ℝ E] in
theorem blockLineEnergy_nonneg (A : ι → (ι → ZMod n) → E) : 0 ≤ blockLineEnergy L k Ω A :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ levelLineTerm_nonneg _ _ _ _

variable (L k Ω) in
/-- **The bound of a near bond of level `j`**: its own term, plus, for `j = i + 1`, `L^{-3}` times
the terms of the bonds of level `i` between the sub-blocks along `μ`. -/
noncomputable def lineBound (A : ι → (ι → ZMod n) → E) : ℕ → (ι → ZMod n) → ι → ℝ
  | 0, c₀, μ => levelLineTerm L k Ω A 0 c₀ μ
  | i + 1, c₀, μ => levelLineTerm L k Ω A (i + 1) c₀ μ + ((L : ℝ) ^ 3)⁻¹ *
      ∑ s ∈ range L, ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
        blockCorner L i y' = y' ∧ blockCorner L (i + 1) y' = c₀),
        levelLineTerm L k Ω A i (y' + (s * L ^ i) • (Pi.single μ 1 : ι → ZMod n)) μ

variable (L k Ω) in
/-- **The fine bound of a near block** `c₀` of level `i + 1`: the terms of the bonds of level `i`
from its sub-blocks; `0` at level `0`. -/
noncomputable def patchFineBound (A : ι → (ι → ZMod n) → E) : ℕ → (ι → ZMod n) → ℝ
  | 0, _ => 0
  | i + 1, c₀ => ∑ μ, ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦
      blockCorner L i c' = c' ∧ blockCorner L (i + 1) c' = c₀), levelLineTerm L k Ω A i c' μ

end Energy

/-! ### The forward block of a near block -/

section Forward

omit [Fintype ι] [DecidableEq ι] in
theorem val_sub_blockCorner_lt {L : ℕ} (hL : 0 < L) (j : ℕ) (x : ι → ZMod n) (ν : ι) :
    (x ν - blockCorner L j x ν).val < L ^ j := by
  have hle : (blockCorner L j x ν).val ≤ (x ν).val := by
    rw [val_blockCorner]; exact Nat.div_mul_le_self _ _
  rw [ZMod.val_sub hle, val_blockCorner,
    Nat.sub_eq_of_eq_add (Nat.mod_add_div' (x ν).val (L ^ j)).symm]
  exact Nat.mod_lt _ (pow_pos hL j)

omit [Fintype ι] in
/-- **The forward neighbour of a near block lies in the cube of the patch**: the sites of the
block of `c₀` near `c` and of the next block along `μ` have offsets less than `4 L^j` from
`c - L^j 𝟙`. -/
theorem val_sub_nearBase_lt_four (hgeom : IsMultiscaleGeometry L k Ω) (h3 : 3 * L ^ k < n)
    {j : ℕ} (hj : j ≤ k) {c c₀ : ι → ZMod n} (hc : blockCorner L j c = c)
    (hc₀ : blockCorner L j c₀ = c₀) (hn : IsNearBlock L j c c₀) {x : ι → ZMod n} {μ : ι}
    (hx : blockCorner L j x = c₀ ∨
      blockCorner L j x = c₀ + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) (ν : ι) :
    (x ν - nearBase L j c ν).val < 4 * L ^ j := by
  have hL : 0 < L := hgeom.one_le
  have hb := pow_pos hL j
  have hLn : L ^ j ∣ n := (pow_dvd_pow L hj).trans hgeom.pow_dvd
  have h0 : (c₀ ν - nearBase L j c ν).val < 3 * L ^ j :=
    val_sub_nearBase_lt_of_isNearBlock hgeom h3 hj hc (by rwa [hc₀]) ν
  have hd : L ^ j ∣ (c₀ ν - nearBase L j c ν).val := by
    rw [sub_eq_add_neg]
    exact dvd_val_add hLn (dvd_val_of_lineCorner_eq (congrFun hc₀ ν))
      (dvd_val_neg hLn (dvd_val_nearBase hLn hc ν))
  have h2 : (c₀ ν - nearBase L j c ν).val ≤ 2 * L ^ j := by
    obtain ⟨q, hq⟩ := hd
    rw [hq] at h0 ⊢
    have : q < 3 := by
      by_contra h
      push Not at h
      nlinarith
    nlinarith
  have hxb := val_sub_blockCorner_lt hL j x ν
  have hbc : (blockCorner L j x ν - c₀ ν).val ≤ L ^ j := by
    rcases hx with h | h
    · rw [h, sub_self, ZMod.val_zero]; exact Nat.zero_le _
    · rw [h, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply]
      by_cases hν : ν = μ
      · subst hν
        rw [Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.val_natCast]
        exact Nat.mod_le _ _
      · rw [Pi.single_eq_of_ne hν, smul_zero, ZMod.val_zero]; exact Nat.zero_le _
  have hsplit : x ν - nearBase L j c ν = (x ν - blockCorner L j x ν) +
      ((blockCorner L j x ν - c₀ ν) + (c₀ ν - nearBase L j c ν)) := by ring
  rw [hsplit]
  calc _ ≤ (x ν - blockCorner L j x ν).val +
        ((blockCorner L j x ν - c₀ ν) + (c₀ ν - nearBase L j c ν)).val := ZMod.val_add_le _ _
    _ ≤ (x ν - blockCorner L j x ν).val +
        ((blockCorner L j x ν - c₀ ν).val + (c₀ ν - nearBase L j c ν).val) :=
        Nat.add_le_add_left (ZMod.val_add_le _ _) _
    _ < 4 * L ^ j := by omega

end Forward

/-! ### The line sums of the near bonds of a patch -/

section LineBound

omit [InnerProductSpace ℝ E] in
theorem lineBound_nonneg (A : ι → (ι → ZMod n) → E) (j : ℕ) (c₀ : ι → ZMod n) (μ : ι) :
    0 ≤ lineBound L k Ω A j c₀ μ := by
  rcases j with _ | i
  · exact levelLineTerm_nonneg _ _ _ _
  · exact add_nonneg (levelLineTerm_nonneg _ _ _ _) (mul_nonneg (by positivity)
      (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ levelLineTerm_nonneg _ _ _ _))

omit [InnerProductSpace ℝ E] in
/-- **The line sums of a near bond of an admissible patch** are bounded by `lineBound`: by the
term of the bond if it is a bond of level `j` (`IsLevelBond`), and otherwise (both blocks of layer
`j - 1`) by the descent to the bonds of level `j - 1` between the sub-blocks. -/
theorem levelBondWeight_mul_norm_sq_le_lineBound (hgeom : IsMultiscaleGeometry L k Ω)
    (h3 : 3 * L ^ k < n) {j : ℕ} (hj : j ≤ k) {c : ι → ZMod n} (hc : blockCorner L j c = c)
    (hadm : IsAdmissiblePatch L k Ω j c) {c₀ : ι → ZMod n} (hc₀ : blockCorner L j c₀ = c₀)
    (hn : IsNearBlock L j c c₀) (A : ι → (ι → ZMod n) → E) (μ : ι) :
    levelBondWeight (Fintype.card ι) L j 1 * ‖blockLineSum L j A μ c₀‖ ^ 2 ≤
      lineBound L k Ω A j c₀ μ := by
  have hL : 0 < L := hgeom.one_le
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hall : ∀ x, (blockCorner L j x = c₀ ∨
      blockCorner L j x = c₀ + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) →
      layer k Ω x ≤ j ∧ j ≤ layer k Ω x + 1 := fun x hx ↦
    hadm x fun ν ↦ val_sub_nearBase_lt_four hgeom h3 hj hc hc₀ hn hx ν
  have hlb : (layer k Ω c₀ = j ∨
      layer k Ω (c₀ + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) = j) →
      IsLevelBond univ L k Ω j c₀ μ := fun h ↦
    ⟨hc₀, fun x hx ↦ (hall x (Or.inl hx)).1, fun x hx ↦ (hall x (Or.inr hx)).1, h,
      Or.inl (mem_univ _)⟩
  have hterm : IsLevelBond univ L k Ω j c₀ μ → levelBondWeight (Fintype.card ι) L j 1 *
      ‖blockLineSum L j A μ c₀‖ ^ 2 = levelLineTerm L k Ω A j c₀ μ := fun h ↦ by
    rw [levelLineTerm, ite_eq_left h]
  rcases j with _ | i
  · have h0 : layer k Ω c₀ = 0 := by have := (hall c₀ (Or.inl hc₀)).1; omega
    rw [lineBound, hterm (hlb (Or.inl h0))]
  have hD0 : 0 ≤ ((L : ℝ) ^ 3)⁻¹ * ∑ s ∈ range L, ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
      blockCorner L i y' = y' ∧ blockCorner L (i + 1) y' = c₀),
      levelLineTerm L k Ω A i (y' + (s * L ^ i) • (Pi.single μ 1 : ι → ZMod n)) μ :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
      levelLineTerm_nonneg _ _ _ _)
  by_cases hb : IsLevelBond univ L k Ω (i + 1) c₀ μ
  · rw [lineBound, hterm hb]
    linarith
  -- both blocks have layer `i`
  have hLn : L ^ (i + 1) ∣ n := (pow_dvd_pow L hj).trans hgeom.pow_dvd
  have hLni : L ^ i ∣ n := (pow_dvd_pow L (by omega)).trans hgeom.pow_dvd
  have hno : ¬ (layer k Ω c₀ = i + 1 ∨
      layer k Ω (c₀ + (L ^ (i + 1)) • (Pi.single μ 1 : ι → ZMod n)) = i + 1) :=
    fun h ↦ hb (hlb h)
  push Not at hno
  have hc₀' : blockCorner L (i + 1) (c₀ + (L ^ (i + 1)) • (Pi.single μ 1 : ι → ZMod n)) =
      c₀ + (L ^ (i + 1)) • (Pi.single μ 1 : ι → ZMod n) := by
    rw [blockCorner_add_pow_smul_single hL hLn, hc₀]
  have hout0 : c₀ ∉ Ω (i + 1) := fun h ↦ hno.1 (le_antisymm (hall c₀ (Or.inl hc₀)).1
    ((mem_iff_le_layer hgeom.nested (by omega) hj).1 h))
  have hout1 : c₀ + (L ^ (i + 1)) • (Pi.single μ 1 : ι → ZMod n) ∉ Ω (i + 1) := fun h ↦
    hno.2 (le_antisymm (hall _ (Or.inr hc₀')).1
      ((mem_iff_le_layer hgeom.nested (by omega) hj).1 h))
  have hlay : ∀ x, (blockCorner L (i + 1) x = c₀ ∨ blockCorner L (i + 1) x =
      c₀ + (L ^ (i + 1)) • (Pi.single μ 1 : ι → ZMod n)) → layer k Ω x = i := by
    intro x hx
    have hxo : x ∉ Ω (i + 1) := by
      intro hxin
      rcases hx with h | h
      · exact hout0 (hgeom.block (i + 1) (by omega) hj x c₀ (by rw [h, hc₀]) hxin)
      · exact hout1 (hgeom.block (i + 1) (by omega) hj x _ (by rw [h, hc₀']) hxin)
    have h1 : layer k Ω x < i + 1 := by
      by_contra h
      push Not at h
      exact hxo (mem_of_le_layer hgeom.nested (by omega) h)
    have := (hall x hx).2
    omega
  -- the sub-bonds are bonds of level `i`
  have hsub : ∀ s ∈ range L, ∀ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
      blockCorner L i y' = y' ∧ blockCorner L (i + 1) y' = c₀),
      levelBondWeight (Fintype.card ι) L i 1 * ‖blockLineSum L i A μ
        (y' + (s * L ^ i) • (Pi.single μ 1 : ι → ZMod n))‖ ^ 2 =
      levelLineTerm L k Ω A i (y' + (s * L ^ i) • (Pi.single μ 1 : ι → ZMod n)) μ := by
    intro s hs y' hy'
    have hy'2 := (mem_filter.1 hy').2
    have hs' : s < L := mem_range.1 hs
    have hside : ∀ t, t ≤ L ^ (i + 1) →
        (blockCorner L (i + 1) (y' + t • (Pi.single μ 1 : ι → ZMod n)) = c₀ ∨
          blockCorner L (i + 1) (y' + t • (Pi.single μ 1 : ι → ZMod n)) =
            c₀ + (L ^ (i + 1)) • (Pi.single μ 1 : ι → ZMod n)) := fun t ht ↦ by
      rcases blockCorner_add_nsmul_single hL hLn y' μ ht with h | h
      · left; rw [h, hy'2.2]
      · right; rw [h, hy'2.2]
    have hb0 := pow_pos hL i
    have ht1 : s * L ^ i ≤ L ^ (i + 1) := by rw [pow_succ']; nlinarith
    have ht2 : (s + 1) * L ^ i ≤ L ^ (i + 1) := by rw [pow_succ']; nlinarith
    set z := y' + (s * L ^ i) • (Pi.single μ 1 : ι → ZMod n) with hz
    have hzc : blockCorner L i z = z := by
      rw [hz, blockCorner_add_mul_pow_smul_single hL hLni, hy'2.1]
    have hznext : z + (L ^ i) • (Pi.single μ 1 : ι → ZMod n) =
        y' + ((s + 1) * L ^ i) • (Pi.single μ 1 : ι → ZMod n) := by
      rw [hz, add_assoc, ← add_nsmul, add_one_mul]
    have hlev : ∀ x, (blockCorner L i x = z ∨
        blockCorner L i x = z + (L ^ i) • (Pi.single μ 1 : ι → ZMod n)) → layer k Ω x = i := by
      intro x hx
      refine hlay x ?_
      rw [← blockCorner_succ_blockCorner hL i x]
      rcases hx with h | h
      · rw [h, hz]; exact hside _ ht1
      · rw [h, hznext]; exact hside _ ht2
    have hlb' : IsLevelBond univ L k Ω i z μ :=
      ⟨hzc, fun x hx ↦ (hlev x (Or.inl hx)).le, fun x hx ↦ (hlev x (Or.inr hx)).le,
        Or.inl (hlev z (Or.inl hzc)), Or.inl (mem_univ _)⟩
    rw [levelLineTerm, ite_eq_left hlb']
  have hdesc := norm_blockLineSum_succ_sq_le hL hLn A μ hc₀
  have hw : levelBondWeight (Fintype.card ι) L (i + 1) 1 * (L : ℝ) ^ (Fintype.card ι + 1) =
      ((L : ℝ) ^ 3)⁻¹ * levelBondWeight (Fintype.card ι) L i 1 := by
    have hLne : (L : ℝ) ≠ 0 := hL0.ne'
    simp only [levelBondWeight]
    rw [pow_succ (L : ℝ) i, mul_pow]
    field_simp
    ring
  have hw0 : 0 ≤ levelBondWeight (Fintype.card ι) L (i + 1) 1 := by
    unfold levelBondWeight; positivity
  rw [lineBound]
  calc levelBondWeight (Fintype.card ι) L (i + 1) 1 * ‖blockLineSum L (i + 1) A μ c₀‖ ^ 2
      ≤ levelBondWeight (Fintype.card ι) L (i + 1) 1 * ((L : ℝ) ^ (Fintype.card ι + 1) *
          ∑ s ∈ range L, ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
            blockCorner L i y' = y' ∧ blockCorner L (i + 1) y' = c₀),
            ‖blockLineSum L i A μ (y' + (s * L ^ i) • (Pi.single μ 1 : ι → ZMod n))‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hdesc hw0
    _ = ((L : ℝ) ^ 3)⁻¹ * ∑ s ∈ range L, ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
          blockCorner L i y' = y' ∧ blockCorner L (i + 1) y' = c₀),
          levelLineTerm L k Ω A i (y' + (s * L ^ i) • (Pi.single μ 1 : ι → ZMod n)) μ := by
        rw [← mul_assoc, hw, mul_assoc]
        congr 1
        rw [mul_sum]
        refine sum_congr rfl fun s hs ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun y' hy' ↦ hsub s hs y' hy'
    _ ≤ _ := le_add_of_nonneg_left (levelLineTerm_nonneg _ _ _ _)

omit [InnerProductSpace ℝ E] in
/-- **The fine line sums of an admissible patch are terms of bonds of level `i`.** -/
theorem levelBondWeight_mul_patchFineLine_le (hgeom : IsMultiscaleGeometry L k Ω)
    (h3 : 3 * L ^ k < n) {i : ℕ} (hi : i + 1 ≤ k) {c : ι → ZMod n}
    (hc : blockCorner L (i + 1) c = c) (hadm : IsAdmissiblePatch L k Ω (i + 1) c)
    (A : ι → (ι → ZMod n) → E) :
    levelBondWeight (Fintype.card ι) L i 1 * patchFineLine L Ω A i c ≤
      ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀),
        (if IsNearBlock L (i + 1) c c₀ then ∑ μ, ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦
          blockCorner L i c' = c' ∧ blockCorner L (i + 1) c' = c₀),
            levelLineTerm L k Ω A i c' μ else 0) := by
  have hL : 0 < L := hgeom.one_le
  have hLn : L ^ (i + 1) ∣ n := (pow_dvd_pow L hi).trans hgeom.pow_dvd
  have hw0 : 0 ≤ levelBondWeight (Fintype.card ι) L i 1 := by
    unfold levelBondWeight; positivity
  set Y : (ι → ZMod n) → ℝ := fun c₀ ↦ ∑ μ, ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦
    blockCorner L i c' = c' ∧ blockCorner L (i + 1) c' = c₀), levelLineTerm L k Ω A i c' μ
    with hY
  have hY0 : ∀ c₀, 0 ≤ Y c₀ := fun c₀ ↦
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ levelLineTerm_nonneg _ _ _ _
  rw [patchFineLine, mul_sum]
  calc _ ≤ ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀ ∧
        (IsNearBlock L (i + 1) c c₀ ∧ c₀ ∉ Ω (i + 1))), Y c₀ := by
        refine sum_le_sum fun c₀ hc₀ ↦ ?_
        obtain ⟨hc₀c, hc₀n, hc₀o⟩ := (mem_filter.1 hc₀).2
        rw [mul_sum]
        refine sum_le_sum fun μ _ ↦ ?_
        rw [mul_sum]
        refine sum_le_sum fun c' hc' ↦ ?_
        obtain ⟨hc'c, hc'b⟩ := (mem_filter.1 hc').2
        split_ifs with hnext
        · -- the bond is a bond of level `i`
          have hlay : ∀ x, (blockCorner L i x = c' ∨
              blockCorner L i x = c' + (L ^ i) • (Pi.single μ 1 : ι → ZMod n)) →
              layer k Ω x ≤ i := by
            intro x hx
            have hxc : blockCorner L (i + 1) x = c₀ := by
              rw [← blockCorner_succ_blockCorner hL i x]
              rcases hx with h | h
              · rw [h, hc'b]
              · rw [h, hnext]
            have hxo : x ∉ Ω (i + 1) := fun hxin ↦
              hc₀o (hgeom.block (i + 1) (by omega) hi x c₀ (by rw [hxc, hc₀c]) hxin)
            by_contra h
            push Not at h
            exact hxo (mem_of_le_layer hgeom.nested (by omega) h)
          have hn' : IsNearBlock L (i + 1) c (blockCorner L (i + 1) c') := by rwa [hc'b]
          have hl' : i + 1 ≤ layer k Ω c' + 1 := (hadm c' fun ν ↦
            (val_sub_nearBase_lt_of_isNearBlock hgeom h3 hi hc hn' ν).trans_le
              (by have := pow_pos hL (i + 1); omega)).2
          have hlb : IsLevelBond univ L k Ω i c' μ :=
            ⟨hc'c, fun x hx ↦ hlay x (Or.inl hx), fun x hx ↦ hlay x (Or.inr hx),
              Or.inl (le_antisymm (hlay c' (Or.inl hc'c)) (by omega)), Or.inl (mem_univ _)⟩
          rw [levelLineTerm, ite_eq_left hlb]
        · rw [mul_zero]; exact levelLineTerm_nonneg _ _ _ _
    _ = ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀ ∧
        (IsNearBlock L (i + 1) c c₀ ∧ c₀ ∉ Ω (i + 1))),
          (if IsNearBlock L (i + 1) c c₀ then Y c₀ else 0) :=
        sum_congr rfl fun c₀ hc₀ ↦ (ite_eq_left (mem_filter.1 hc₀).2.2.1).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun c₀ hc₀ ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc₀).2.1⟩)
        fun c₀ _ _ ↦ by split_ifs <;> [exact hY0 c₀; exact le_rfl]

end LineBound

/-! ### Counting the patches -/

section Count

omit [InnerProductSpace ℝ E] in
/-- **A block is near at most `3^d` admissible patches of its level**. -/
theorem sum_patch_ite_sum_ite_isNearBlock_le (H : ℕ → (ι → ZMod n) → ℝ)
    (hH : ∀ j c₀, 0 ≤ H j c₀) :
    ∑ p : Fin (k + 1) × (ι → ZMod n), (if blockCorner L p.1 p.2 = p.2 ∧
        IsAdmissiblePatch L k Ω p.1 p.2 then
      ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L p.1 c₀ = c₀),
        (if IsNearBlock L p.1 p.2 c₀ then H p.1 c₀ else 0) else 0) ≤
      3 ^ Fintype.card ι * ∑ j ∈ range (k + 1),
        ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L j c₀ = c₀), H j c₀ := by
  rw [Fintype.sum_prod_type, mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∑ c : ι → ZMod n, (if blockCorner L j c = c ∧
    IsAdmissiblePatch L k Ω j c then ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦
      blockCorner L j c₀ = c₀), (if IsNearBlock L j c c₀ then H j c₀ else 0) else 0))]
  refine sum_le_sum fun j _ ↦ ?_
  calc ∑ c : ι → ZMod n, (if blockCorner L j c = c ∧ IsAdmissiblePatch L k Ω j c then
        ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L j c₀ = c₀),
          (if IsNearBlock L j c c₀ then H j c₀ else 0) else 0)
      ≤ ∑ c : ι → ZMod n, ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L j c₀ = c₀),
          (if IsNearBlock L j c c₀ then H j c₀ else 0) := by
        refine sum_le_sum fun c _ ↦ ?_
        split_ifs
        · exact le_rfl
        · exact sum_nonneg fun _ _ ↦ by split_ifs <;> [exact hH _ _; exact le_rfl]
    _ = ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L j c₀ = c₀),
          ∑ c : ι → ZMod n, (if IsNearBlock L j c c₀ then H j c₀ else 0) := sum_comm
    _ ≤ ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L j c₀ = c₀),
          3 ^ Fintype.card ι * H j c₀ :=
        sum_le_sum fun c₀ _ ↦ sum_ite_isNearBlock_le L j univ c₀ (hH j c₀)
    _ = _ := by rw [mul_sum]

omit [InnerProductSpace ℝ E] in
/-- **The sub-corner sums of the blocks of level `i + 1` are part of the sums over the corners of
level `i`** (for nonnegative terms). -/
theorem sum_sum_subCorner_le (i : ℕ) (G : (ι → ZMod n) → ℝ) (hG : ∀ y, 0 ≤ G y) :
    ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀),
        ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
          blockCorner L i y' = y' ∧ blockCorner L (i + 1) y' = c₀), G y' ≤ ∑ y, G y := by
  rw [← sum_biUnion]
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ ↦ hG y
  · intro c₀ _ c₀' _ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro y hy hy'
    exact hne ((mem_filter.1 hy).2.2.symm.trans (mem_filter.1 hy').2.2)

omit [InnerProductSpace ℝ E] in
/-- **The near curl energies of the admissible patches count each plaquette at most `2 · 3^d`
times**. -/
theorem sum_patch_ite_nearCurl_le (hgeom : IsMultiscaleGeometry L k Ω) (h3 : 3 * L ^ k < n)
    (A : ι → (ι → ZMod n) → E) :
    ∑ p : Fin (k + 1) × (ι → ZMod n), (if blockCorner L p.1 p.2 = p.2 ∧
        IsAdmissiblePatch L k Ω p.1 p.2 then nearCurl L p.1 A p.2 else 0) ≤
      2 * 3 ^ Fintype.card ι * ∑ μ, ∑ ν, ∑ x, ‖torusCurl A μ ν x‖ ^ 2 := by
  classical
  calc _ ≤ ∑ p : Fin (k + 1) × (ι → ZMod n), ∑ μ, ∑ ν, ∑ x,
        (if blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2 ∧
          IsNearBlock L p.1 p.2 (blockCorner L p.1 x) then ‖torusCurl A μ ν x‖ ^ 2 else 0) := by
        refine sum_le_sum fun p _ ↦ ?_
        split_ifs with hp
        · rw [nearCurl]
          refine sum_le_sum fun μ _ ↦ sum_le_sum fun ν _ ↦ sum_le_sum fun x _ ↦ ?_
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exact absurd ⟨hp.1, hp.2, h1.1⟩ h2
          · positivity
          · exact le_rfl
        · exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by
            split_ifs <;> positivity
    _ = ∑ μ, ∑ ν, ∑ x, ∑ p : Fin (k + 1) × (ι → ZMod n),
        (if blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2 ∧
          IsNearBlock L p.1 p.2 (blockCorner L p.1 x) then ‖torusCurl A μ ν x‖ ^ 2 else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun μ _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun ν _ ↦ ?_
        rw [sum_comm]
    _ ≤ ∑ μ, ∑ ν, ∑ x, 2 * 3 ^ Fintype.card ι * ‖torusCurl A μ ν x‖ ^ 2 := by
        refine sum_le_sum fun μ _ ↦ sum_le_sum fun ν _ ↦ sum_le_sum fun x _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_filter_isAdmissiblePatch_le hgeom h3 x
    _ = _ := by simp only [mul_sum]

omit [InnerProductSpace ℝ E] in
/-- **The line energies of the admissible patches** are at most `2 · 3^d` times the averaging
energy of the bonds of the levels. -/
theorem sum_patch_ite_nearLine_le (hgeom : IsMultiscaleGeometry L k Ω) (h3 : 3 * L ^ k < n)
    (A : ι → (ι → ZMod n) → E) :
    ∑ p : Fin (k + 1) × (ι → ZMod n), (if blockCorner L p.1 p.2 = p.2 ∧
        IsAdmissiblePatch L k Ω p.1 p.2 then
          levelBondWeight (Fintype.card ι) L p.1 1 * nearLine L p.1 A p.2 else 0) ≤
      2 * 3 ^ Fintype.card ι * blockLineEnergy L k Ω A := by
  set H : ℕ → (ι → ZMod n) → ℝ := fun j c₀ ↦ ∑ μ, lineBound L k Ω A j c₀ μ with hH
  have hH0 : ∀ j c₀, 0 ≤ H j c₀ := fun j c₀ ↦ sum_nonneg fun μ _ ↦ lineBound_nonneg _ _ _ _
  have hpt : ∀ p : Fin (k + 1) × (ι → ZMod n), (if blockCorner L p.1 p.2 = p.2 ∧
      IsAdmissiblePatch L k Ω p.1 p.2 then
        levelBondWeight (Fintype.card ι) L p.1 1 * nearLine L p.1 A p.2 else 0) ≤
      (if blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2 then
        ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L p.1 c₀ = c₀),
          (if IsNearBlock L p.1 p.2 c₀ then H p.1 c₀ else 0) else 0) := by
    intro p
    split_ifs with hp
    · simp only [nearLine, mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun c₀ hc₀ ↦ ?_
      split_ifs with hn
      · simp only [hH]
        refine sum_le_sum fun μ _ ↦ ?_
        exact levelBondWeight_mul_norm_sq_le_lineBound hgeom h3 (Nat.le_of_lt_succ p.1.2)
          hp.1 hp.2 (mem_filter.1 hc₀).2 hn A μ
      · simp
    · exact le_rfl
  refine (sum_le_sum fun p _ ↦ hpt p).trans ?_
  refine (sum_patch_ite_sum_ite_isNearBlock_le H hH0).trans ?_
  rw [mul_comm (2 : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- the bounds of the near bonds, summed over the levels
  set T : ℕ → ℝ := fun j ↦ ∑ y, ∑ μ, levelLineTerm L k Ω A j y μ with hT
  have hT0 : ∀ j, 0 ≤ T j := fun j ↦
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ levelLineTerm_nonneg _ _ _ _
  have hlev : ∀ j, ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L j c₀ = c₀),
      ∑ μ, levelLineTerm L k Ω A j c₀ μ ≤ T j := fun j ↦
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦
      sum_nonneg fun _ _ ↦ levelLineTerm_nonneg _ _ _ _
  have hdesc : ∀ i, ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀),
      ∑ μ, ((L : ℝ) ^ 3)⁻¹ * ∑ s ∈ range L, ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
        blockCorner L i y' = y' ∧ blockCorner L (i + 1) y' = c₀),
          levelLineTerm L k Ω A i (y' + (s * L ^ i) • (Pi.single μ 1 : ι → ZMod n)) μ ≤
      T i := by
    intro i
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
    have hc0 : (0 : ℝ) ≤ ((L : ℝ) ^ 3)⁻¹ := by positivity
    have key : ∀ μ, ∀ s ∈ range L,
        ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀),
          ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
            blockCorner L i y' = y' ∧ blockCorner L (i + 1) y' = c₀),
            levelLineTerm L k Ω A i (y' + (s * L ^ i) • (Pi.single μ 1 : ι → ZMod n)) μ ≤
        ∑ y, levelLineTerm L k Ω A i y μ := fun μ s _ ↦
      (sum_sum_subCorner_le i (fun y ↦ levelLineTerm L k Ω A i
        (y + (s * L ^ i) • (Pi.single μ 1 : ι → ZMod n)) μ)
        fun y ↦ levelLineTerm_nonneg _ _ _ _).trans
        (le_of_eq (sum_comp_add_right ((s * L ^ i) • (Pi.single μ 1 : ι → ZMod n))
          (fun y ↦ levelLineTerm L k Ω A i y μ)))
    calc _ = ∑ μ, ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀),
          ((L : ℝ) ^ 3)⁻¹ * ∑ s ∈ range L, ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
            blockCorner L i y' = y' ∧ blockCorner L (i + 1) y' = c₀),
            levelLineTerm L k Ω A i (y' + (s * L ^ i) • (Pi.single μ 1 : ι → ZMod n)) μ :=
          sum_comm
      _ = ∑ μ, ((L : ℝ) ^ 3)⁻¹ * ∑ s ∈ range L,
          ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀),
            ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
              blockCorner L i y' = y' ∧ blockCorner L (i + 1) y' = c₀),
              levelLineTerm L k Ω A i (y' + (s * L ^ i) • (Pi.single μ 1 : ι → ZMod n)) μ := by
          refine sum_congr rfl fun μ _ ↦ ?_
          rw [← mul_sum, sum_comm]
      _ ≤ ∑ μ, ((L : ℝ) ^ 3)⁻¹ * ∑ _s ∈ range L, ∑ y, levelLineTerm L k Ω A i y μ :=
          sum_le_sum fun μ _ ↦ mul_le_mul_of_nonneg_left
            (sum_le_sum fun s hs ↦ key μ s hs) hc0
      _ = ((L : ℝ) ^ 3)⁻¹ * L * T i := by
          simp only [sum_const, card_range, nsmul_eq_mul, hT]
          rw [← mul_sum, ← mul_sum, sum_comm]
          ring
      _ ≤ T i := by
          have h1 : ((L : ℝ) ^ 3)⁻¹ * L ≤ 1 := by
            rw [← div_eq_inv_mul, div_le_one (by positivity)]
            calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (L : ℝ) ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
          nlinarith [hT0 i]
  have h0 : ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L 0 c₀ = c₀), H 0 c₀ ≤ T 0 := by
    simp only [hH, lineBound]
    exact hlev 0
  have hs : ∀ i, ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀),
      H (i + 1) c₀ ≤ T (i + 1) + T i := fun i ↦ by
    simp only [hH, lineBound, sum_add_distrib]
    exact add_le_add (hlev (i + 1)) (hdesc i)
  rw [sum_range_succ']
  calc ∑ i ∈ range k, ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀),
        H (i + 1) c₀ + ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L 0 c₀ = c₀),
          H 0 c₀
      ≤ ∑ i ∈ range k, (T (i + 1) + T i) + T 0 :=
        add_le_add (sum_le_sum fun i _ ↦ hs i) h0
    _ = (∑ i ∈ range k, T (i + 1) + T 0) + ∑ i ∈ range k, T i := by
        rw [sum_add_distrib]; ring
    _ = ∑ j ∈ range (k + 1), T j + ∑ i ∈ range k, T i := by rw [sum_range_succ' T]
    _ ≤ ∑ j ∈ range (k + 1), T j + ∑ j ∈ range (k + 1), T j :=
        add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          fun j _ _ ↦ hT0 j)
    _ = 2 * blockLineEnergy L k Ω A := by
        simp only [hT, blockLineEnergy]
        ring

omit [InnerProductSpace ℝ E] in
/-- **The fine terms of the admissible patches** are at most `3^d` times the averaging energy. -/
theorem sum_patch_ite_patchFine_le (hgeom : IsMultiscaleGeometry L k Ω) (h3 : 3 * L ^ k < n)
    (A : ι → (ι → ZMod n) → E) :
    ∑ p : Fin (k + 1) × (ι → ZMod n), (if blockCorner L p.1 p.2 = p.2 ∧
        IsAdmissiblePatch L k Ω p.1 p.2 then
          (((L ^ (p.1 : ℕ) : ℕ) : ℝ) ^ 2)⁻¹ * patchFine L Ω A p.1 p.2 else 0) ≤
      3 ^ Fintype.card ι * blockLineEnergy L k Ω A := by
  have hL : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  set H : ℕ → (ι → ZMod n) → ℝ := patchFineBound L k Ω A with hH
  have hH0 : ∀ j c₀, 0 ≤ H j c₀ := fun j c₀ ↦ by
    rcases j with _ | i
    · exact le_rfl
    · exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ levelLineTerm_nonneg _ _ _ _
  have hpt : ∀ p : Fin (k + 1) × (ι → ZMod n), (if blockCorner L p.1 p.2 = p.2 ∧
      IsAdmissiblePatch L k Ω p.1 p.2 then
        (((L ^ (p.1 : ℕ) : ℕ) : ℝ) ^ 2)⁻¹ * patchFine L Ω A p.1 p.2 else 0) ≤
      (if blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2 then
        ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L p.1 c₀ = c₀),
          (if IsNearBlock L p.1 p.2 c₀ then H p.1 c₀ else 0) else 0) := by
    rintro ⟨⟨j, hj⟩, c⟩
    dsimp only
    split_ifs with hp
    · rcases j with _ | i
      · simp only [patchFine, mul_zero]
        exact sum_nonneg fun c₀ _ ↦ by split_ifs <;> [exact hH0 _ _; exact le_rfl]
      · have hfine := levelBondWeight_mul_patchFineLine_le hgeom h3 (by omega) hp.1 hp.2 A
        have hw : 0 ≤ levelBondWeight (Fintype.card ι) L i 1 * patchFineLine L Ω A i c :=
          mul_nonneg (by unfold levelBondWeight; positivity) (patchFineLine_nonneg _ _ _)
        have hinv : ((L : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
        have e : (((L ^ (i + 1) : ℕ) : ℝ) ^ 2)⁻¹ * patchFine L Ω A (i + 1) c =
            ((L : ℝ) ^ 2)⁻¹ * (levelBondWeight (Fintype.card ι) L i 1 *
              patchFineLine L Ω A i c) := by
          have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
          simp only [patchFine, levelBondWeight]
          rw [Nat.cast_pow, Nat.cast_pow, pow_succ (L : ℝ) i]
          field_simp
          ring
        calc _ = _ := e
          _ ≤ levelBondWeight (Fintype.card ι) L i 1 * patchFineLine L Ω A i c := by
              nlinarith
          _ ≤ _ := hfine
    · exact le_rfl
  refine (sum_le_sum fun p _ ↦ hpt p).trans ?_
  refine (sum_patch_ite_sum_ite_isNearBlock_le H hH0).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sum_range_succ']
  simp only [hH, patchFineBound, sum_const_zero, add_zero]
  calc ∑ i ∈ range k, ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀),
        ∑ μ, ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦
          blockCorner L i c' = c' ∧ blockCorner L (i + 1) c' = c₀), levelLineTerm L k Ω A i c' μ
      ≤ ∑ i ∈ range k, ∑ y, ∑ μ, levelLineTerm L k Ω A i y μ := by
        refine sum_le_sum fun i _ ↦ ?_
        calc _ = ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀),
              ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦
                blockCorner L i c' = c' ∧ blockCorner L (i + 1) c' = c₀),
                ∑ μ, levelLineTerm L k Ω A i c' μ :=
              sum_congr rfl fun c₀ _ ↦ sum_comm
          _ ≤ _ := sum_sum_subCorner_le i _ fun y ↦
              sum_nonneg fun _ _ ↦ levelLineTerm_nonneg _ _ _ _
    _ ≤ blockLineEnergy L k Ω A := by
        rw [blockLineEnergy]
        exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          fun j _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ levelLineTerm_nonneg _ _ _ _

end Count

/-! ### The multiscale slice -/

section Slice

/-- The constant of the multiscale slice:
`layerGlueConst d L 4 (2 · 3^d) · 3 · 3^d · L² · patchConst d L`. -/
noncomputable def multiscaleSliceConst (d L : ℕ) : ℝ :=
  layerGlueConst d L 4 (2 * 3 ^ d) * (3 * 3 ^ d * L ^ 2 * patchConst d L)

theorem layerGlueConst_nonneg (d L : ℕ) (β : ℝ) (m : ℕ) : 0 ≤ layerGlueConst d L β m := by
  unfold layerGlueConst; positivity

theorem multiscaleSliceConst_nonneg (d L : ℕ) : 0 ≤ multiscaleSliceConst d L := by
  have := layerGlueConst_nonneg d L 4 (2 * 3 ^ d)
  have := patchConst_nonneg d L
  unfold multiscaleSliceConst; positivity

omit [InnerProductSpace ℝ E] in
/-- **The weighted near error of the local field of an admissible patch**:
`∑_{near bonds} ℓ(x)^{-2} ‖A - ∇ λ‖² ≤ L² K (nearCurl + ℓ_j^{-d-4} nearLine + ℓ_j^{-2} patchFine)`,
`K = patchConst d L`, `ℓ_j = L^j`. -/
theorem sum_ite_div_le_patchConst (hgeom : IsMultiscaleGeometry L k Ω) (h3 : 3 * L ^ k < n)
    {j : ℕ} (hj : j ≤ k) {c : ι → ZMod n} (hc : blockCorner L j c = c)
    (hadm : IsAdmissiblePatch L k Ω j c) (A : ι → (ι → ZMod n) → E) (f : (ι → ZMod n) → E)
    (hf : nearError L j A c f ≤ patchConst (Fintype.card ι) L *
      ((((L ^ j : ℕ) : ℝ) ^ 2 * nearCurl L j A c +
        (((L ^ j : ℕ) : ℝ) ^ (Fintype.card ι + 2))⁻¹ * nearLine L j A c) +
        patchFine L Ω A j c)) :
    ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
        IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
          (layerScale L k Ω x ^ 2)⁻¹ * ‖A μ x - (f (x + Pi.single μ 1) - f x)‖ ^ 2 else 0) ≤
      (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L * (nearCurl L j A c +
        levelBondWeight (Fintype.card ι) L j 1 * nearLine L j A c +
        (((L ^ j : ℕ) : ℝ) ^ 2)⁻¹ * patchFine L Ω A j c) := by
  have hL : 0 < L := hgeom.one_le
  have hb : (0 : ℝ) < ((L ^ j : ℕ) : ℝ) := by exact_mod_cast pow_pos hL _
  have hw : levelBondWeight (Fintype.card ι) L j 1 =
      (((L ^ j : ℕ) : ℝ) ^ (Fintype.card ι + 4))⁻¹ := by
    simp only [levelBondWeight, Nat.cast_pow, one_div]
  refine (sum_ite_div_le_nearError hgeom h3 hj hc hadm A f).trans ?_
  calc (L : ℝ) ^ 2 * (((L ^ j : ℕ) : ℝ) ^ 2)⁻¹ * nearError L j A c f
      ≤ (L : ℝ) ^ 2 * (((L ^ j : ℕ) : ℝ) ^ 2)⁻¹ * (patchConst (Fintype.card ι) L *
        ((((L ^ j : ℕ) : ℝ) ^ 2 * nearCurl L j A c +
          (((L ^ j : ℕ) : ℝ) ^ (Fintype.card ι + 2))⁻¹ * nearLine L j A c) +
          patchFine L Ω A j c)) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
    _ = _ := by
        have hb0 : ((L ^ j : ℕ) : ℝ) ≠ 0 := hb.ne'
        rw [hw]
        field_simp
        ring

variable (L k Ω) in
/-- **A patch covers the cell of `c₁`**: it is admissible and the block of `c₁` of its level is one
of its near blocks. -/
abbrev patchCov (p : Fin (k + 1) × (ι → ZMod n)) (c₁ : ι → ZMod n) : Prop :=
  blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2 ∧
    IsNearBlock L p.1 p.2 (blockCorner L p.1 c₁)

variable (L k Ω) in
/-- **A near bond of a patch**: the patch is admissible and both ends lie in its near blocks. -/
abbrev patchNear (p : Fin (k + 1) × (ι → ZMod n)) (x : ι → ZMod n) (μ : ι) : Prop :=
  (blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2) ∧
    (IsNearBlock L p.1 p.2 (blockCorner L p.1 x) ∧
      IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single μ 1)))

omit [InnerProductSpace ℝ E] [DecidableEq ι] in
/-- The sites near an admissible patch have layer at most its level. -/
theorem layer_le_of_isNearBlock (hgeom : IsMultiscaleGeometry L k Ω) (h3 : 3 * L ^ k < n)
    {p : Fin (k + 1) × (ι → ZMod n)} (hc : blockCorner L p.1 p.2 = p.2)
    (hadm : IsAdmissiblePatch L k Ω p.1 p.2) {x : ι → ZMod n}
    (hx : IsNearBlock L p.1 p.2 (blockCorner L p.1 x)) : layer k Ω x ≤ p.1 :=
  (hadm x fun ν ↦ (val_sub_nearBase_lt_of_isNearBlock hgeom h3 (Nat.le_of_lt_succ p.1.2) hc
    hx ν).trans_le (by have := pow_pos (show 0 < L from hgeom.one_le) (p.1 : ℕ); omega)).1

omit [InnerProductSpace ℝ E] [DecidableEq ι] in
theorem blockCorner_layerCorner_of_layer_le {L : ℕ} (hL : 0 < L) {j : ℕ} {x : ι → ZMod n}
    (h : layer k Ω x ≤ j) : blockCorner L j (layerCorner L k Ω x) = blockCorner L j x :=
  blockCorner_eq_of_le hL h (blockCorner_blockCorner hL _ x)

omit [InnerProductSpace ℝ E] in
/-- **Where a patch bump is not `0`**, the patch is admissible and the site and its forward
neighbours are in its near blocks. -/
theorem patchNear_of_patchBump_ne_zero (hgeom : IsMultiscaleGeometry L k Ω)
    (h3 : 3 * L ^ k < n) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : sliceSeparation (Fintype.card ι) L ≤ ϱ) {p : Fin (k + 1) × (ι → ZMod n)}
    {x : ι → ZMod n} (h : patchBump L k Ω p x ≠ 0) (μ : ι) : patchNear L k Ω p x μ := by
  have hL : 0 < L := hgeom.one_le
  have hadm := isAdmissiblePatch_of_patchBump_ne_zero hgeom h3 hsep hϱ h
  have hb : blockBump L p.1 p.2 x ≠ 0 := by
    intro h0
    apply h
    simp only [patchBump, h0, mul_zero, ite_self]
  have hLn : L ^ (p.1 : ℕ) ∣ n := (pow_dvd_pow L (Nat.le_of_lt_succ p.1.2)).trans hgeom.pow_dvd
  exact ⟨hadm, fun ν ↦ (blockBump_ne_zero hL hLn hb ν).elim Or.inl fun h ↦ Or.inr (Or.inl h),
    (isNearBlock_of_blockBump_ne_zero hL hLn hb μ).2⟩

omit [InnerProductSpace ℝ E] in
/-- **The patches cover the cells**: for local fields with vanishing sums on the cells of the near
blocks of the admissible patches, the patch bumps form a cover with `β = 4`, `m = 2 · 3^d`. -/
theorem isPatchCover_patchBump (hgeom : IsMultiscaleGeometry L k Ω) (h3 : 3 * L ^ k < n)
    {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : sliceSeparation (Fintype.card ι) L ≤ ϱ)
    (lam : Fin (k + 1) × (ι → ZMod n) → (ι → ZMod n) → E)
    (hlam : ∀ p : Fin (k + 1) × (ι → ZMod n), blockCorner L p.1 p.2 = p.2 →
      IsAdmissiblePatch L k Ω p.1 p.2 → ∀ c₁, layerCorner L k Ω c₁ = c₁ →
        IsNearBlock L p.1 p.2 (blockCorner L p.1 c₁) →
          ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁), lam p x = 0) :
    IsPatchCover L k Ω (patchBump L k Ω) 4 lam (patchCov L k Ω) (2 * 3 ^ Fintype.card ι) := by
  have hL : 0 < L := hgeom.one_le
  have hϱ' : 4 * (Fintype.card ι : ℝ) + 2 ≤ ϱ := (le_sliceSeparation _ L).trans hϱ
  refine ⟨patchBump_nonneg hgeom hsep hϱ', sum_patchBump hgeom, by norm_num,
    sum_abs_patchBump_add_single_sub_le hgeom hsep hϱ', fun p x h ↦ ?_,
    fun p c hc hcp ↦ hlam p hcp.1 hcp.2.1 c hc hcp.2.2,
    fun c ↦ card_filter_isAdmissiblePatch_le hgeom h3 c⟩
  have hn : ∀ μ, patchNear L k Ω p x μ := fun μ ↦
    patchNear_of_patchBump_ne_zero hgeom h3 hsep hϱ h μ
  by_cases hι : Nonempty ι
  · obtain ⟨μ₀⟩ := hι
    obtain ⟨hp, hx, -⟩ := hn μ₀
    refine ⟨⟨hp.1, hp.2, ?_⟩, fun μ ↦ ⟨hp.1, hp.2, ?_⟩⟩
    · rw [blockCorner_layerCorner_of_layer_le hL (layer_le_of_isNearBlock hgeom h3 hp.1 hp.2 hx)]
      exact hx
    · obtain ⟨-, -, hx'⟩ := hn μ
      rw [blockCorner_layerCorner_of_layer_le hL
        (layer_le_of_isNearBlock hgeom h3 hp.1 hp.2 hx')]
      exact hx'
  · have hadm := isAdmissiblePatch_of_patchBump_ne_zero hgeom h3 hsep hϱ h
    have hnear : ∀ z : ι → ZMod n, IsNearBlock L p.1 p.2 z := fun _ μ ↦ absurd ⟨μ⟩ hι
    exact ⟨⟨hadm.1, hadm.2, hnear _⟩, fun μ ↦ absurd ⟨μ⟩ hι⟩

omit [InnerProductSpace ℝ E] in
/-- **The bonds inside a covered cell are near bonds of the patch.** -/
theorem patchNear_of_patchCov (hgeom : IsMultiscaleGeometry L k Ω) (h3 : 3 * L ^ k < n)
    {p : Fin (k + 1) × (ι → ZMod n)} {c x : ι → ZMod n} {μ : ι}
    (hcp : patchCov L k Ω p c) (hx : layerCorner L k Ω x = c)
    (hx' : layerCorner L k Ω (x + Pi.single μ 1) = c) : patchNear L k Ω p x μ := by
  have hL : 0 < L := hgeom.one_le
  have hlc := layer_le_of_isNearBlock hgeom h3 hcp.1 hcp.2.1 hcp.2.2
  have hlx : layer k Ω x = layer k Ω c := by
    rw [← hx, layer_layerCorner hL hgeom.nested hgeom.block]
  have hlx' : layer k Ω (x + Pi.single μ 1) = layer k Ω c := by
    rw [← hx', layer_layerCorner hL hgeom.nested hgeom.block]
  refine ⟨⟨hcp.1, hcp.2.1⟩, ?_, ?_⟩
  · rw [← blockCorner_layerCorner_of_layer_le hL (show layer k Ω x ≤ (p.1 : ℕ) by omega), hx]
    exact hcp.2.2
  · rw [← blockCorner_layerCorner_of_layer_le hL
      (show layer k Ω (x + Pi.single μ 1) ≤ (p.1 : ℕ) by omega), hx']
    exact hcp.2.2

omit [InnerProductSpace ℝ E] in
/-- **The near errors of the local fields of the patches**: if every admissible patch carries a
local field with the bound of `exists_patchField`, the sum of their weighted near errors is at most
`3 · 3^d L² patchConst (∑ ‖curl A‖² + blockLineEnergy A)`. -/
theorem sum_patchNear_le (hgeom : IsMultiscaleGeometry L k Ω) (h3 : 3 * L ^ k < n)
    (A : ι → (ι → ZMod n) → E) (lam : Fin (k + 1) × (ι → ZMod n) → (ι → ZMod n) → E)
    (hlam : ∀ p : Fin (k + 1) × (ι → ZMod n), blockCorner L p.1 p.2 = p.2 →
      IsAdmissiblePatch L k Ω p.1 p.2 → nearError L p.1 A p.2 (lam p) ≤
        patchConst (Fintype.card ι) L *
          ((((L ^ (p.1 : ℕ) : ℕ) : ℝ) ^ 2 * nearCurl L p.1 A p.2 +
            (((L ^ (p.1 : ℕ) : ℕ) : ℝ) ^ (Fintype.card ι + 2))⁻¹ * nearLine L p.1 A p.2) +
            patchFine L Ω A p.1 p.2)) :
    ∑ p, ∑ μ, ∑ x, (if patchNear L k Ω p x μ then (layerScale L k Ω x ^ 2)⁻¹ *
        ‖A μ x - (lam p (x + Pi.single μ 1) - lam p x)‖ ^ 2 else 0) ≤
      3 * 3 ^ Fintype.card ι * (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
        (∑ μ, ∑ ν, ∑ x, ‖torusCurl A μ ν x‖ ^ 2 + blockLineEnergy L k Ω A) := by
  have hpatch : ∀ p : Fin (k + 1) × (ι → ZMod n), ∑ μ, ∑ x, (if patchNear L k Ω p x μ then
      (layerScale L k Ω x ^ 2)⁻¹ * ‖A μ x - (lam p (x + Pi.single μ 1) - lam p x)‖ ^ 2 else 0) ≤
      (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
        ((if blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2 then
          nearCurl L p.1 A p.2 else 0) +
        (if blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2 then
          levelBondWeight (Fintype.card ι) L p.1 1 * nearLine L p.1 A p.2 else 0) +
        (if blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2 then
          (((L ^ (p.1 : ℕ) : ℕ) : ℝ) ^ 2)⁻¹ * patchFine L Ω A p.1 p.2 else 0)) := by
    intro p
    by_cases hp : blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2
    · simp only [ite_eq_left hp]
      have hsame : ∑ μ, ∑ x, (if patchNear L k Ω p x μ then (layerScale L k Ω x ^ 2)⁻¹ *
          ‖A μ x - (lam p (x + Pi.single μ 1) - lam p x)‖ ^ 2 else 0) =
          ∑ μ, ∑ x, (if IsNearBlock L p.1 p.2 (blockCorner L p.1 x) ∧
            IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single μ 1)) then
              (layerScale L k Ω x ^ 2)⁻¹ *
                ‖A μ x - (lam p (x + Pi.single μ 1) - lam p x)‖ ^ 2 else 0) :=
        sum_congr rfl fun μ _ ↦ sum_congr rfl fun x _ ↦ by
          simp only [patchNear, hp, true_and]
      rw [hsame]
      exact sum_ite_div_le_patchConst hgeom h3 (Nat.le_of_lt_succ p.1.2) hp.1 hp.2 A (lam p)
        (hlam p hp.1 hp.2)
    · simp only [ite_eq_right hp, add_zero, mul_zero]
      exact le_of_eq (sum_eq_zero fun μ _ ↦ sum_eq_zero fun x _ ↦
        ite_eq_right fun h ↦ hp h.1)
  have hcurl0 : 0 ≤ ∑ μ, ∑ ν, ∑ x, ‖torusCurl A μ ν x‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hLE0 := blockLineEnergy_nonneg (L := L) (k := k) (Ω := Ω) A
  have hPC := patchConst_nonneg (Fintype.card ι) L
  refine (sum_le_sum fun p _ ↦ hpatch p).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib]
  have h1 := sum_patch_ite_nearCurl_le hgeom h3 A
  have h2 := sum_patch_ite_nearLine_le hgeom h3 A
  have h3' := sum_patch_ite_patchFine_le hgeom h3 A
  have h3d : (0 : ℝ) ≤ 3 ^ Fintype.card ι := by positivity
  have hX : (0 : ℝ) ≤ (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L := by positivity
  calc (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L * (_ + _ + _)
      ≤ (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
        (2 * 3 ^ Fintype.card ι * ∑ μ, ∑ ν, ∑ x, ‖torusCurl A μ ν x‖ ^ 2 +
          2 * 3 ^ Fintype.card ι * blockLineEnergy L k Ω A +
          3 ^ Fintype.card ι * blockLineEnergy L k Ω A) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3') hX
    _ ≤ _ := by
        nlinarith [mul_nonneg (mul_nonneg hX h3d) hcurl0, mul_nonneg (mul_nonneg hX h3d) hLE0]

/-- **The multiscale slice of `1`-forms** (flat, `3 L^k < n`, separation
`ϱ ≥ sliceSeparation d L`): for every `1`-form `A` there is a field `Λ` with vanishing sums on
every cell and
`∑_{μ, x} ℓ(x)^{-2} ‖A μ x - ∇_μ Λ x‖² ≤ K (∑_{μ, ν, x} ‖curl A‖² + blockLineEnergy A)`,
`K = multiscaleSliceConst d L`. -/
theorem exists_sum_layer_eq_zero_and_sum_div_norm_sub_grad_sq_le [FiniteDimensional ℝ E]
    (hgeom : IsMultiscaleGeometry L k Ω) (h3 : 3 * L ^ k < n) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : sliceSeparation (Fintype.card ι) L ≤ ϱ) (A : ι → (ι → ZMod n) → E) :
    ∃ Λ : (ι → ZMod n) → E,
      (∀ c, layerCorner L k Ω c = c →
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), Λ x = 0) ∧
      ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ * ‖A μ x - (Λ (x + Pi.single μ 1) - Λ x)‖ ^ 2 ≤
        multiscaleSliceConst (Fintype.card ι) L *
          (∑ μ, ∑ ν, ∑ x, ‖torusCurl A μ ν x‖ ^ 2 + blockLineEnergy L k Ω A) := by
  have hfield : ∀ p : Fin (k + 1) × (ι → ZMod n), ∃ lam : (ι → ZMod n) → E,
      blockCorner L p.1 p.2 = p.2 → IsAdmissiblePatch L k Ω p.1 p.2 →
      (∀ c₁, layerCorner L k Ω c₁ = c₁ → IsNearBlock L p.1 p.2 (blockCorner L p.1 c₁) →
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁), lam x = 0) ∧
      nearError L p.1 A p.2 lam ≤ patchConst (Fintype.card ι) L *
        ((((L ^ (p.1 : ℕ) : ℕ) : ℝ) ^ 2 * nearCurl L p.1 A p.2 +
          (((L ^ (p.1 : ℕ) : ℕ) : ℝ) ^ (Fintype.card ι + 2))⁻¹ * nearLine L p.1 A p.2) +
          patchFine L Ω A p.1 p.2) := by
    intro p
    by_cases hp : blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2
    · obtain ⟨lam, h1, h2⟩ := exists_patchField hgeom h3 A (Nat.le_of_lt_succ p.1.2) hp.1 hp.2
      exact ⟨lam, fun _ _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨0, fun h h' ↦ absurd ⟨h, h'⟩ hp⟩
  choose lam hlam using hfield
  have hϱ1 : 1 ≤ ϱ := by
    have := le_sliceSeparation (Fintype.card ι) L
    have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    linarith
  have hcover := isPatchCover_patchBump hgeom h3 hsep hϱ lam
    fun p hc hadm ↦ (hlam p hc hadm).1
  obtain ⟨Λ, hΛ, hbound⟩ := hcover.exists_sum_layer_eq_zero_and_sum_div_norm_sub_grad_sq_le hgeom
    (fun x μ ↦ layer_add_single_le hgeom hsep hϱ1 x μ) A (patchNear L k Ω)
    (fun p x μ h ↦ patchNear_of_patchBump_ne_zero hgeom h3 hsep hϱ h μ)
    (fun p c x μ _ hcp hx hx' ↦ patchNear_of_patchCov hgeom h3 hcp hx hx')
  refine ⟨Λ, hΛ, hbound.trans ?_⟩
  have hsumE := sum_patchNear_le hgeom h3 A lam fun p hc hadm ↦ (hlam p hc hadm).2
  have hG := layerGlueConst_nonneg (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι)
  refine (mul_le_mul_of_nonneg_left hsumE hG).trans (le_of_eq ?_)
  simp only [multiscaleSliceConst]
  ring

end Slice

/-! ### The colour form -/

section Colour

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

omit [DecidableEq κ] in
/-- **The averaging energy of the colour form** (CMP 99 (3.16), every site, `U = 1`) is `a` times
the energy of the line sums of the `ℂ^κ`-valued `1`-form. -/
theorem lineAverageEnergy_univ_eq_mul_blockLineEnergy (o : List ι) (a : ℝ)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    lineAverageEnergy univ o L k Ω 1 a v =
      a * blockLineEnergy L k Ω (fun μ x ↦ euclideanField v (x, μ)) := by
  rw [lineAverageEnergy, blockLineEnergy, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [levelLineTerm, levelLineSum_one_eq_blockLineSum]
  split_ifs
  · simp only [levelBondWeight]; ring
  · ring

/-- **The multiscale slice in the colour form** (flat, `3 L^k < n`, separation
`ϱ ≥ sliceSeparation d L`, coupling `a > 0`): the hypothesis `hP` of
`Matrix.sum_mul_norm_sq_le_gaugeFixed_of_defect` at the flat field on a multiscale geometry. For
every `1`-form `v` there is a gauge function `w` with vanishing cell sums (`N(Q')` of CMP 99
(3.21)) and
`∑ ℓ^{-2} ‖v - D w‖² ≤ K max(1, a⁻¹) (‖C (v - D w)‖² + lineAverageEnergy (v - D w))`,
`K = multiscaleSliceConst d L`, the averaging energy of CMP 99 (3.16) on the torus. -/
theorem exists_sum_euclideanField_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_multiscale
    (hgeom : IsMultiscaleGeometry L k Ω) (h3 : 3 * L ^ k < n) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : sliceSeparation (Fintype.card ι) L ≤ ϱ) (o : List ι) {a : ℝ} (ha : 0 < a)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∃ w : (ι → ZMod n) × κ → ℂ,
      (∀ c, layerCorner L k Ω c = c →
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), euclideanField w x = 0) ∧
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖(v - torusDiffMatrix 1 *ᵥ w) b‖ ^ 2 ≤
        multiscaleSliceConst (Fintype.card ι) L * max 1 a⁻¹ *
          (∑ p, ‖(covariantCurlMatrix (Pi.single · 1)
              (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ
                (v - torusDiffMatrix 1 *ᵥ w)) p‖ ^ 2 +
            lineAverageEnergy univ o L k Ω 1 a (v - torusDiffMatrix 1 *ᵥ w)) := by
  obtain ⟨Λ, hΛ, hbd⟩ := exists_sum_layer_eq_zero_and_sum_div_norm_sub_grad_sq_le hgeom h3 hsep
    hϱ (fun μ x ↦ euclideanField v (x, μ))
  have hw : ∀ x, euclideanField (fun p : (ι → ZMod n) × κ ↦ Λ p.1 p.2) x = Λ x :=
    fun x ↦ by ext; rfl
  set w : (ι → ZMod n) × κ → ℂ := fun p ↦ Λ p.1 p.2 with hwdef
  refine ⟨w, fun c hc ↦ by simp only [hw]; exact hΛ c hc, ?_⟩
  have hd : ∀ μ x, euclideanField (v - torusDiffMatrix 1 *ᵥ w) (x, μ) =
      euclideanField v (x, μ) - (Λ (x + Pi.single μ 1) - Λ x) := fun μ x ↦ by
    rw [euclideanField_sub, euclideanField_torusDiffMatrix_one_mulVec, hw, hw]
  have hfun : (fun μ x ↦ euclideanField (v - torusDiffMatrix 1 *ᵥ w) (x, μ)) =
      fun μ x ↦ euclideanField v (x, μ) - (Λ (x + Pi.single μ 1) - Λ x) :=
    funext fun μ ↦ funext fun x ↦ hd μ x
  have e1 : ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖(v - torusDiffMatrix 1 *ᵥ w) b‖ ^ 2 =
      ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ *
        ‖euclideanField v (x, μ) - (Λ (x + Pi.single μ 1) - Λ x)‖ ^ 2 := by
    rw [sum_mul_norm_sq_eq_sum_euclideanField (fun b : (ι → ZMod n) × ι ↦
      (layerScale L k Ω b.1 ^ 2)⁻¹), Fintype.sum_prod_type, sum_comm]
    simp only [hd]
  have e2 : ∑ p, ‖(covariantCurlMatrix (Pi.single · 1)
      (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ
        (v - torusDiffMatrix 1 *ᵥ w)) p‖ ^ 2 =
      ∑ μ, ∑ ν, ∑ x, ‖torusCurl (fun μ x ↦ euclideanField v (x, μ)) μ ν x‖ ^ 2 := by
    rw [sum_norm_sq_eq_sum_norm_plaquette_sq]
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ sum_congr rfl fun x _ ↦ ?_
    rw [euclideanField_covariantCurlMatrix_one_mulVec, hfun]
    exact congrArg (‖·‖ ^ 2) (torusCurl_sub_grad (fun μ x ↦ euclideanField v (x, μ)) Λ μ ν x)
  have hwsum : ∀ c, layerCorner L k Ω c = c →
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), euclideanField (-w) x = 0 := by
    intro c hc
    have : ∀ x, euclideanField (-w) x = -euclideanField w x := fun x ↦ by ext; rfl
    simp only [this, sum_neg_distrib, hw]
    rw [hΛ c hc, neg_zero]
  have e3 : lineAverageEnergy univ o L k Ω 1 a (v - torusDiffMatrix 1 *ᵥ w) =
      a * blockLineEnergy L k Ω (fun μ x ↦ euclideanField v (x, μ)) := by
    have : v - torusDiffMatrix 1 *ᵥ w = v + torusDiffMatrix 1 *ᵥ (-w) := by
      rw [mulVec_neg, sub_eq_add_neg]
    rw [this, lineAverageEnergy_one_add_gradient hgeom o a v hwsum,
      lineAverageEnergy_univ_eq_mul_blockLineEnergy]
  rw [e1, e2, e3]
  have hK := multiscaleSliceConst_nonneg (Fintype.card ι) L
  have hc0 : 0 ≤ ∑ μ, ∑ ν, ∑ x, ‖torusCurl (fun μ x ↦ euclideanField v (x, μ)) μ ν x‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE0 := blockLineEnergy_nonneg (L := L) (k := k) (Ω := Ω)
    (fun μ x ↦ euclideanField v (x, μ))
  refine hbd.trans ?_
  have hm1 : 1 ≤ max 1 a⁻¹ := le_max_left _ _
  have hm2 : a⁻¹ ≤ max 1 a⁻¹ := le_max_right _ _
  have hE : blockLineEnergy L k Ω (fun μ x ↦ euclideanField v (x, μ)) ≤
      max 1 a⁻¹ * (a * blockLineEnergy L k Ω (fun μ x ↦ euclideanField v (x, μ))) := by
    rw [← mul_assoc]
    have : 1 ≤ max 1 a⁻¹ * a := by
      calc (1 : ℝ) = a⁻¹ * a := (inv_mul_cancel₀ ha.ne').symm
        _ ≤ max 1 a⁻¹ * a := mul_le_mul_of_nonneg_right hm2 ha.le
    nlinarith
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left hc0 hm1) hE

end Colour

end LatticeGauge.Multiscale
