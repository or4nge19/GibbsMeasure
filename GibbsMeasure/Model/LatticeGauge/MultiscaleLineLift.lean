/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLiftProfile
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCoercive

/-!
# The local lift of the line sums with exact moments

Research note rs17 §14.1, (14.3)–(14.5), on the torus `(ℤ/n)^ι` at the trivial gauge field: for
each bond `(j, y, μ)` of the levels (`IsLevelBond`, CMP 99 (1985), 389, (3.16)) a `1`-form
supported near the bond whose line sums of the same level are `m^{d+2}` on that bond and `0` on
the others, `m = L^j`, and which no bond of a smaller level reads.

* **The scalar profile** (`liftWeight L k Ω j y μ`, (14.3)): along `μ` the normal profile
  `f_m` of `MultiscaleLiftProfile` from the corner `y` when the block of `y` has layer `j`, the end
  profile `f_m(2m - 2 - ·)` otherwise (then the block of `y + m e_μ` has layer `j`); across `μ`
  the tent `g_m`; times `m`.
* **The same-level moments** (`sum_liftWeight_of_same_level`, (14.4)): the line sum of level `j`
  from a `j`-corner `y'` along `μ` is `m^{d+2}` at `y' = y` and `0` otherwise. It is a product of
  the moments on each axis (`sum_sum_liftNormalProfile_mod`, `sum_sum_liftEndProfile_mod`,
  `sum_liftTentProfile_mod`), including the periodic identifications of a small torus.
* **The support** (`blockCorner_of_liftWeight_ne_zero_of_layer_eq`,
  `blockCorner_add_single_of_liftWeight_ne_zero_of_layer_ne`): every link where the profile does
  not vanish has an end in the chosen block (its start for the normal profile, its end for the end
  profile), whose sites have layer `j` (`layer_of_blockCorner_eq_of_isLevelBond`). Hence **no
  bond of a smaller level reads the lift** (`sum_liftWeight_of_lt`): its line sums read links with
  both ends of layer below `j`. No separation of the domains is used.
* **The lift of colour data** (`liftColumn`, `b ⊗ liftWeight` along `μ`; `liftMap`, `J₀ b =
  ∑_r Ψ_r b_r`): `levelLineSum_one_liftColumn_of_same_level` (all rows of the level),
  `levelLineSum_one_liftColumn_of_le` (rows of the same or a smaller level), and
  `levelLineSum_one_liftMap`: `Q_r J₀ b = m_r^{d+2} b_r + (bonds of smaller levels)`.
* **The nilpotent correction** (14.5): the defect `E = S⁻¹ Q J₀ - I` (`liftDefect`, `S` the
  weights `m^{d+2}`, `liftMoment`) reads only bonds of smaller levels (`liftDefect_apply_eq_zero`),
  so `E^{k+1} = 0` (`liftDefect_pow_eq_zero`), and the raw lift
  `J_raw = J₀ ∑_{i ≤ k} (-1)^i E^i` (`liftRaw`) has `S⁻¹ Q J_raw = I`
  (`levelLineSum_one_liftRaw`). **R17-3** (`surjective_levelLineSum_one`): at the trivial gauge
  field the line sums on the bonds of the levels are onto, for every depth and every multiscale
  geometry.
* **The columns** (`liftProfile`, the real `1`-forms `Ψ_c` with `J₀ b = ∑_c Ψ_c ⊗ b_c`,
  `euclideanField_liftMap`): they point along their bonds (`liftProfile_of_ne`), lie in the two
  blocks of their bonds (`blockCorner_of_liftProfile_ne_zero`), have the full moments on every row
  of their level (`blockLineSum_liftProfile`), are not read by smaller levels
  (`blockLineSum_liftProfile_of_lt`) and at most two meet a link
  (`card_filter_liftProfile_ne_zero_le_two`: the start column of the block of `x` at the layer of
  `x`, the end column into the block of `x + e_μ` at its layer), are bounded by `6^d m`
  (`abs_liftProfile_le`); on each axis of the torus the
  profiles have `∑ f² ≤ 36 m`, `∑ g² ≤ 16 m` and `∑ (g(s+1) - g(s))² ≤ 32 / m`
  (`sum_liftNormalProfile_val_sq_le`, `sum_liftEndProfile_val_sq_le`,
  `sum_liftTentProfile_val_sq_le`, `sum_liftTentProfile_val_add_one_sub_sq_le`), the inputs of the
  energy bounds (14.7)–(14.9).
-/

@[expose] public section

open Finset

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]

/-! ### Offsets on the torus -/

omit [NeZero n] in
/-- The offset of a translate by a natural number. -/
theorem val_add_natCast_sub [NeZero n] (x y : ZMod n) (a : ℕ) :
    (x + (a : ZMod n) - y).val = ((x - y).val + a) % n := by
  rw [show x + (a : ZMod n) - y = (x - y) + (a : ZMod n) by ring, ZMod.val_add, ZMod.val_natCast,
    Nat.add_mod_mod]

omit [NeZero n] in
/-- Offsets between multiples of a divisor `m` of `n` are multiples of `m`. -/
theorem dvd_val_sub [NeZero n] {m : ℕ} (hmn : m ∣ n) {a b : ZMod n} (ha : m ∣ a.val)
    (hb : m ∣ b.val) : m ∣ (a - b).val := by
  have h := map_sub (ZMod.castHom hmn (ZMod m)) a b
  simp only [ZMod.castHom_apply, ZMod.cast_eq_val] at h
  rw [(ZMod.natCast_eq_zero_iff _ _).2 ha, (ZMod.natCast_eq_zero_iff _ _).2 hb, sub_zero] at h
  exact (ZMod.natCast_eq_zero_iff _ _).1 h

omit [Fintype ι] [DecidableEq ι] in
/-- The coordinates of a corner of a block of side `L ^ j` are multiples of `L ^ j`. -/
theorem dvd_val_of_blockCorner_eq {L j : ℕ} {y : ι → ZMod n} (hy : blockCorner L j y = y)
    (ν : ι) : L ^ j ∣ (y ν).val := by
  have h := congrArg ZMod.val (congrFun hy ν)
  rw [val_blockCorner] at h
  exact ⟨(y ν).val / L ^ j, by rw [mul_comm]; exact h.symm⟩

/-- A divisor `m` of `n` with `m • e ≠ 0` for some `e` has `2 m ≤ n`. -/
theorem two_mul_le_of_dvd_of_ne {m : ℕ} (hmn : m ∣ n) (hne : (m : ZMod n) ≠ 0) : 2 * m ≤ n := by
  obtain ⟨q, hq⟩ := hmn
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rcases q with _ | _ | q
  · omega
  · have h : m = n := by rw [hq]; ring
    exact absurd (by rw [h]; exact ZMod.natCast_self n) hne
  · nlinarith

/-! ### The scalar profile of the lift -/

section Weight

variable (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))

/-- **The factor of the lift of the bond `(j, y, μ)` on the axis `ν`**: along `μ` the normal
profile from `y` (block of `y` of layer `j`) or the end profile (otherwise); across `μ` the tent. -/
noncomputable def liftFactor (j : ℕ) (y : ι → ZMod n) (μ ν : ι) (a : ZMod n) : ℝ :=
  if ν = μ then
    if layer k Ω y = j then liftNormalProfile (L ^ j) (a - y μ).val
    else liftEndProfile (L ^ j) (a - y μ).val
  else liftTentProfile (L ^ j) (a - y ν).val

/-- **The scalar profile of the lift of the bond `(j, y, μ)`** (rs17 (14.3)):
`m ∏_ν (factor on the axis ν)`, `m = L ^ j`. -/
noncomputable def liftWeight (j : ℕ) (y : ι → ZMod n) (μ : ι) (z : ι → ZMod n) : ℝ :=
  ((L : ℝ) ^ j) * ∏ ν, liftFactor L k Ω j y μ ν (z ν)

variable {L k Ω}

/-- **The same-level moments of the lift** (rs17 (14.4)): the line sum of level `j` from a
`j`-corner `y'` along `μ` of the profile of the bond `(j, y, μ)` is `m^{d+2}` at `y' = y` and `0`
otherwise, `m = L ^ j`, `d = card ι`. The end profile needs two blocks on the axis
(`2 m ≤ n`). -/
theorem sum_liftWeight_of_same_level (hL : 0 < L) {j : ℕ} (hLn : L ^ j ∣ n) {y y' : ι → ZMod n}
    (hy : blockCorner L j y = y) (hy' : blockCorner L j y' = y') (μ : ι)
    (hend : layer k Ω y ≠ j → 2 * L ^ j ≤ n) :
    ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y'), ∑ t ∈ range (L ^ j),
        liftWeight L k Ω j y μ (x + t • (Pi.single μ 1 : ι → ZMod n)) =
      if y' = y then ((L : ℝ) ^ j) ^ (Fintype.card ι + 2) else 0 := by
  rw [sum_filter_blockCorner_eq_sum_cornerBoxSite hL hLn hy', sum_comm]
  set m := L ^ j with hm
  -- the offsets
  have hδ (ν : ι) : m ∣ (y' ν - y ν).val :=
    dvd_val_sub hLn (dvd_val_of_blockCorner_eq hy' ν) (dvd_val_of_blockCorner_eq hy ν)
  have hδn (ν : ι) : (y' ν - y ν).val < n := ZMod.val_lt _
  have hcoord (i : ι → Fin m) (t : ℕ) (ν : ι) :
      (cornerBoxSite y' i + t • (Pi.single μ 1 : ι → ZMod n)) ν - y ν =
        y' ν + (((i ν : ℕ) + if ν = μ then t else 0 : ℕ) : ZMod n) - y ν := by
    simp only [cornerBoxSite, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
    split_ifs <;> push_cast <;> simp [add_assoc]
  -- the factors on each axis, as functions of the offset in the block
  set φ : ℕ → ℝ := if layer k Ω y = j then liftNormalProfile m else liftEndProfile m with hφ
  set G : ℕ → ι → ℕ → ℝ := fun t ν a ↦ if ν = μ then φ (((y' ν - y ν).val + a + t) % n)
    else liftTentProfile m (((y' ν - y ν).val + a) % n) with hG
  have hfac (i : ι → Fin m) (t : ℕ) (ν : ι) :
      liftFactor L k Ω j y μ ν ((cornerBoxSite y' i + t • (Pi.single μ 1 : ι → ZMod n)) ν) =
        G t ν (i ν) := by
    by_cases hν : ν = μ
    · subst hν
      simp only [liftFactor, hG, hφ, ↓reduceIte]
      rw [hcoord, val_add_natCast_sub]
      simp only [↓reduceIte, add_assoc]
      split_ifs <;> rfl
    · simp only [liftFactor, hG, hν, ↓reduceIte]
      rw [hcoord, val_add_natCast_sub]
      simp only [hν, ↓reduceIte, add_zero]
      rfl
  have hrow (t : ℕ) : ∑ i : ι → Fin m,
      liftWeight L k Ω j y μ (cornerBoxSite y' i + t • (Pi.single μ 1 : ι → ZMod n)) =
        ((L : ℝ) ^ j) * ∏ ν, ∑ a ∈ range m, G t ν a := by
    simp only [liftWeight, hfac, ← mul_sum]
    congr 1
    simp only [← Fin.sum_univ_eq_sum_range (G t _) m]
    rw [prod_univ_sum, Fintype.piFinset_univ]
  have hsplit (t : ℕ) : ∏ ν, ∑ a ∈ range m, G t ν a =
      (∑ a ∈ range m, φ (((y' μ - y μ).val + a + t) % n)) *
        ∏ ν ∈ univ.erase μ, ∑ a ∈ range m, liftTentProfile m (((y' ν - y ν).val + a) % n) := by
    rw [← mul_prod_erase univ _ (mem_univ μ)]
    congr 1
    · simp [hG]
    · exact prod_congr rfl fun ν hν ↦ by simp [hG, ne_of_mem_erase hν]
  have hP : ∏ ν ∈ univ.erase μ, ∑ a ∈ range m, liftTentProfile m (((y' ν - y ν).val + a) % n) =
      ∏ ν ∈ univ.erase μ, (if (y' ν - y ν).val = 0 then (m : ℝ) else 0) :=
    prod_congr rfl fun ν _ ↦ sum_liftTentProfile_mod hLn (hδ ν) (hδn ν)
  have hA : ∑ t ∈ range m, ∑ a ∈ range m, φ (((y' μ - y μ).val + a + t) % n) =
      if (y' μ - y μ).val = 0 then (m : ℝ) ^ 2 else 0 := by
    rw [sum_comm]
    by_cases hl : layer k Ω y = j
    · simp only [hφ, hl, ↓reduceIte]
      exact sum_sum_liftNormalProfile_mod hLn (hδ μ) (hδn μ)
    · simp only [hφ, hl, ↓reduceIte]
      exact sum_sum_liftEndProfile_mod hLn (hend hl) (hδ μ) (hδn μ)
  simp only [hrow, hsplit, hP]
  rw [show ∑ t ∈ range m, (L : ℝ) ^ j * ((∑ a ∈ range m, φ (((y' μ - y μ).val + a + t) % n)) *
      ∏ ν ∈ univ.erase μ, (if (y' ν - y ν).val = 0 then (m : ℝ) else 0)) =
      (L : ℝ) ^ j * (∏ ν ∈ univ.erase μ, (if (y' ν - y ν).val = 0 then (m : ℝ) else 0)) *
        ∑ t ∈ range m, ∑ a ∈ range m, φ (((y' μ - y μ).val + a + t) % n) by
    rw [mul_sum]
    exact sum_congr rfl fun t _ ↦ by ring, hA]
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨μ⟩
  by_cases hyy : y' = y
  · subst hyy
    simp only [sub_self, ZMod.val_zero, ↓reduceIte, prod_const, card_erase_of_mem (mem_univ μ),
      card_univ, hm]
    push_cast
    rw [show Fintype.card ι + 2 = 1 + (Fintype.card ι - 1) + 2 by omega, pow_add, pow_add,
      pow_one]
  · obtain ⟨ν, hν⟩ := Function.ne_iff.1 hyy
    have hν0 : (y' ν - y ν).val ≠ 0 := by
      rwa [Ne, ZMod.val_eq_zero, sub_eq_zero]
    by_cases hνμ : ν = μ
    · subst hνμ
      simp [hν0, hyy]
    · have h0 : ∏ ν ∈ univ.erase μ, (if (y' ν - y ν).val = 0 then (m : ℝ) else 0) = 0 :=
        prod_eq_zero (mem_erase.2 ⟨hνμ, mem_univ ν⟩) (by simp [hν0])
      simp only [h0, mul_zero, zero_mul, hyy, ↓reduceIte]

end Weight

/-! ### The support of the lift -/

section Support

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

omit [Fintype ι] [DecidableEq ι] in
/-- A site whose offsets from a corner `c` of side `L ^ j` are below `L ^ j` lies in its block. -/
theorem blockCorner_eq_of_val_sub_lt (hL : 0 < L) {j : ℕ} (hLn : L ^ j ∣ n) {c z : ι → ZMod n}
    (hc : blockCorner L j c = c) (h : ∀ ν, (z ν - c ν).val < L ^ j) : blockCorner L j z = c := by
  have hz : z = cornerBoxSite c (fun ν ↦ ⟨(z ν - c ν).val, h ν⟩) := by
    funext ν
    simp [cornerBoxSite]
  rw [hz]
  exact blockCorner_cornerBoxSite hL hLn hc _

omit [Fintype ι] [DecidableEq ι] in
/-- The offset after subtracting a natural number below it. -/
theorem val_sub_natCast_of_le {x : ZMod n} {a : ℕ} (ha : a ≤ x.val) :
    (x - (a : ZMod n)).val = x.val - a := by
  have han : a < n := ha.trans_lt (ZMod.val_lt x)
  rw [ZMod.val_sub (by rwa [ZMod.val_natCast, Nat.mod_eq_of_lt han]), ZMod.val_natCast,
    Nat.mod_eq_of_lt han]

omit [NeZero n] in
/-- The factors of a non-vanishing profile do not vanish. -/
theorem liftFactor_ne_zero_of_liftWeight_ne_zero {j : ℕ} {y z : ι → ZMod n} {μ : ι}
    (hz : liftWeight L k Ω j y μ z ≠ 0) (ν : ι) : liftFactor L k Ω j y μ ν (z ν) ≠ 0 := by
  intro h
  exact hz (by rw [liftWeight, prod_eq_zero (mem_univ ν) h, mul_zero])

omit [NeZero n] in
/-- Off the axis of the bond, a non-vanishing profile stays within the block. -/
theorem val_sub_lt_of_liftWeight_ne_zero {j : ℕ} {y z : ι → ZMod n} {μ : ι}
    (hz : liftWeight L k Ω j y μ z ≠ 0) {ν : ι} (hν : ν ≠ μ) : (z ν - y ν).val < L ^ j := by
  have h := liftFactor_ne_zero_of_liftWeight_ne_zero hz ν
  simp only [liftFactor, hν, ↓reduceIte] at h
  by_contra h'
  exact h (liftTentProfile_eq_zero (not_lt.1 h'))

/-- **The start profile lies in the block of its corner** (rs17 §14.1): if the block of `y` has
layer `j` and the profile of `(j, y, μ)` does not vanish at `z`, then `z` lies in that block. -/
theorem blockCorner_of_liftWeight_ne_zero_of_layer_eq (hL : 0 < L) {j : ℕ} (hLn : L ^ j ∣ n)
    {y z : ι → ZMod n} (hy : blockCorner L j y = y) {μ : ι} (hl : layer k Ω y = j)
    (hz : liftWeight L k Ω j y μ z ≠ 0) : blockCorner L j z = y := by
  refine blockCorner_eq_of_val_sub_lt hL hLn hy fun ν ↦ ?_
  by_cases hν : ν = μ
  · subst hν
    have h := liftFactor_ne_zero_of_liftWeight_ne_zero hz ν
    simp only [liftFactor, hl, ↓reduceIte] at h
    by_contra h'
    exact h (liftNormalProfile_eq_zero (not_lt.1 h'))
  · exact val_sub_lt_of_liftWeight_ne_zero hz hν

/-- **The end profile ends in the next block** (rs17 §14.1): if the block of `y` does not have
layer `j`, `2 L^j ≤ n`, and the profile of `(j, y, μ)` does not vanish at `z`, then `z + e_μ` lies
in the block of `y + L^j e_μ`. -/
theorem blockCorner_add_single_of_liftWeight_ne_zero_of_layer_ne (hL : 0 < L) {j : ℕ}
    (hLn : L ^ j ∣ n) (h2 : 2 * L ^ j ≤ n) {y z : ι → ZMod n} (hy : blockCorner L j y = y)
    {μ : ι} (hl : layer k Ω y ≠ j) (hz : liftWeight L k Ω j y μ z ≠ 0) :
    blockCorner L j (z + Pi.single μ 1) = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n) := by
  set m := L ^ j with hm
  have hc : blockCorner L j (y + m • (Pi.single μ 1 : ι → ZMod n)) =
      y + m • (Pi.single μ 1 : ι → ZMod n) := by
    rw [blockCorner_add_pow_smul_single hL hLn, hy]
  have hμ := liftFactor_ne_zero_of_liftWeight_ne_zero hz μ
  simp only [liftFactor, hl, ↓reduceIte] at hμ
  set s := (z μ - y μ).val with hs
  have hs1 : m ≤ s + 1 ∧ s + 2 ≤ 2 * m := by
    by_contra h'
    exact hμ (show liftEndProfile (L ^ j) s = 0 from ite_eq_right h')
  refine blockCorner_eq_of_val_sub_lt hL hLn hc fun ν ↦ ?_
  by_cases hν : ν = μ
  · subst hν
    have e : (z + Pi.single ν 1 : ι → ZMod n) ν - (y + m • (Pi.single ν 1 : ι → ZMod n)) ν =
        (z ν - y ν + ((1 : ℕ) : ZMod n)) - (m : ZMod n) := by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_one, Nat.cast_one]
      ring
    have hsa : (z ν - y ν + ((1 : ℕ) : ZMod n)).val = s + 1 := by
      rw [ZMod.val_add, ZMod.val_natCast, ← hs, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [e, val_sub_natCast_of_le (by rw [hsa]; omega), hsa]
    omega
  · have e : (z + Pi.single μ 1 : ι → ZMod n) ν - (y + m • (Pi.single μ 1 : ι → ZMod n)) ν =
        z ν - y ν := by
      simp [Pi.single_eq_of_ne hν]
    rw [e]
    exact val_sub_lt_of_liftWeight_ne_zero hz hν

end Support

/-! ### The bonds of the levels read the lift of their own level only -/

section Levels

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)}

/-- **A bond of the levels whose start block is not of its layer has two blocks on its axis.** -/
theorem two_mul_le_of_isLevelBond (hgeom : IsMultiscaleGeometry L k Ω) {j : ℕ} (hjk : j ≤ k)
    {y : ι → ZMod n} {μ : ι} (hb : IsLevelBond S L k Ω j y μ) (hl : layer k Ω y ≠ j) :
    2 * L ^ j ≤ n := by
  have hLn : L ^ j ∣ n := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
  refine two_mul_le_of_dvd_of_ne hLn fun h0 ↦ hl ?_
  have e : y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n) = y := by
    funext ν
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, h0, zero_mul, add_zero]
  have h := hb.2.2.2.1
  rwa [e, or_self] at h

/-- **The sites of the chosen block of a bond of the levels have layer `j`**: the block of `y`
if it has layer `j`, else the block of `y + L^j e_μ`. -/
theorem layer_of_blockCorner_eq_of_isLevelBond (hgeom : IsMultiscaleGeometry L k Ω) {j : ℕ}
    (hjk : j ≤ k) {y : ι → ZMod n} {μ : ι} (hb : IsLevelBond S L k Ω j y μ) {z : ι → ZMod n}
    (hz : blockCorner L j z = if layer k Ω y = j then y
      else y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) :
    layer k Ω z = j := by
  have hL : 0 < L := hgeom.one_le
  have hLn : L ^ j ∣ n := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
  obtain ⟨hy, -, -, hlay, -⟩ := hb
  set c := if layer k Ω y = j then y else y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n) with hc
  have hcj : layer k Ω c = j := by
    rw [hc]
    split_ifs with h
    · exact h
    · exact hlay.resolve_left h
  have hcc : blockCorner L j c = c := by
    rw [hc]
    split_ifs
    · exact hy
    · rw [blockCorner_add_pow_smul_single hL hLn, hy]
  rw [← hcj]
  refine layer_eq_of_blockCorner_eq hL hgeom.nested hgeom.block ?_
  rw [hcj, hcc, hz]

/-- **No bond of a smaller level reads the lift** (rs17 §14.1): the line sum of level `j' < j`
along `μ` from a bond of the levels `(j', y', μ)` of the profile of the bond `(j, y, μ)` vanishes.
Every non-vanishing link of the profile has an end of layer `j`, while the line sums of level `j'`
read links with both ends of layer at most `j'`. -/
theorem sum_liftWeight_of_lt (hgeom : IsMultiscaleGeometry L k Ω) {j : ℕ} (hjk : j ≤ k)
    {y : ι → ZMod n} {μ : ι} (hb : IsLevelBond S L k Ω j y μ) {j' : ℕ} (hj : j' < j)
    {y' : ι → ZMod n} (hb' : IsLevelBond S L k Ω j' y' μ) :
    ∑ x ∈ univ.filter (fun x ↦ blockCorner L j' x = y'), ∑ t ∈ range (L ^ j'),
      liftWeight L k Ω j y μ (x + t • (Pi.single μ 1 : ι → ZMod n)) = 0 := by
  have hL : 0 < L := hgeom.one_le
  have hLn : L ^ j ∣ n := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
  have hLn' : L ^ j' ∣ n := (pow_dvd_pow L (hj.le.trans hjk)).trans hgeom.pow_dvd
  obtain ⟨-, hlo, hhi, -, -⟩ := hb'
  -- every link read by the row of level `j'` has both ends of layer at most `j'`
  have hread (x : ι → ZMod n) (hx : blockCorner L j' x = y') {s : ℕ} (hs : s ≤ L ^ j') :
      layer k Ω (x + s • (Pi.single μ 1 : ι → ZMod n)) ≤ j' := by
    rcases blockCorner_add_nsmul_single hL hLn' x μ hs with h | h
    · exact hlo _ (h.trans hx)
    · exact hhi _ (by rw [h, hx])
  refine sum_eq_zero fun x hx ↦ sum_eq_zero fun t ht ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hx
  simp only [mem_range] at ht
  by_contra hz
  by_cases hl : layer k Ω y = j
  · have hc := blockCorner_of_liftWeight_ne_zero_of_layer_eq hL hLn hb.1 hl hz
    have h1 := layer_of_blockCorner_eq_of_isLevelBond hgeom hjk hb
      (z := x + t • (Pi.single μ 1 : ι → ZMod n)) (by rw [hc, ite_eq_left hl])
    have h2 := hread x hx ht.le
    omega
  · have hc := blockCorner_add_single_of_liftWeight_ne_zero_of_layer_ne hL hLn
      (two_mul_le_of_isLevelBond hgeom hjk hb hl) hb.1 hl hz
    have e : x + t • (Pi.single μ 1 : ι → ZMod n) + Pi.single μ 1 =
        x + (t + 1) • (Pi.single μ 1 : ι → ZMod n) := by rw [succ_nsmul, add_assoc]
    rw [e] at hc
    have h1 := layer_of_blockCorner_eq_of_isLevelBond hgeom hjk hb
      (z := x + (t + 1) • (Pi.single μ 1 : ι → ZMod n)) (by rw [hc, ite_eq_right hl])
    have h2 := hread x hx (s := t + 1) (by omega)
    omega

end Levels

/-! ### The lift of the colour data of a bond -/

section Column

variable {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

variable (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))

/-- **The lift of a colour vector `b` on the bond `(j, y, μ)`** (rs17 (14.3)): the `1`-form
`b ⊗ liftWeight` on the links along `μ`, `0` on the other links. -/
noncomputable def liftColumn (j : ℕ) (y : ι → ZMod n) (μ : ι) (b : 𝔼) :
    ((ι → ZMod n) × ι) × κ → ℂ :=
  fun p ↦ if p.1.2 = μ then (liftWeight L k Ω j y μ p.1.1 : ℂ) * b p.2 else 0

variable {L k Ω}

omit [NeZero n] [Fintype κ] in
theorem euclideanField_liftColumn (j : ℕ) (y : ι → ZMod n) (μ : ι) (b : 𝔼) (z : ι → ZMod n)
    (ν : ι) :
    euclideanField (liftColumn L k Ω j y μ b) (z, ν) =
      if ν = μ then (liftWeight L k Ω j y μ z : ℂ) • b else 0 := by
  ext i
  simp only [euclideanField, liftColumn]
  split_ifs <;> simp

/-- **The line sums of the lift at the trivial gauge field**: along `μ` the scalar line sum of the
profile times `b`, `0` along the other directions. -/
theorem levelLineSum_one_liftColumn (o : List ι) (j : ℕ) (y : ι → ZMod n) (μ : ι) (b : 𝔼)
    (j' : ℕ) (y' : ι → ZMod n) (μ' : ι) :
    levelLineSum o L j' 1 (liftColumn L k Ω j y μ b) y' μ' =
      if μ' = μ then
        ((∑ x ∈ univ.filter (fun x ↦ blockCorner L j' x = y'), ∑ t ∈ range (L ^ j'),
          liftWeight L k Ω j y μ (x + t • (Pi.single μ 1 : ι → ZMod n)) : ℝ) : ℂ) • b
      else 0 := by
  rw [levelLineSum_one_eq_blockLineSum, blockLineSum]
  simp only [euclideanField_liftColumn]
  split_ifs with h
  · subst h
    simp only [Complex.ofReal_sum, sum_smul]
  · simp

/-- **The same-level moments of the lift on all bonds of the level** (rs17 (14.4), (14.12a)):
for a bond of the levels `(j, y, μ)`, the line sum of level `j` from any `j`-corner `y'` along any
`μ'` of the lift of `b` is `m^{d+2} b` at `(y', μ') = (y, μ)` and `0` otherwise, `m = L ^ j`. -/
theorem levelLineSum_one_liftColumn_of_same_level (hgeom : IsMultiscaleGeometry L k Ω)
    (o : List ι) {S : Finset (ι → ZMod n)} {j : ℕ} (hjk : j ≤ k) {y : ι → ZMod n} {μ : ι}
    (hb : IsLevelBond S L k Ω j y μ) (b : 𝔼) {y' : ι → ZMod n} (hy' : blockCorner L j y' = y')
    (μ' : ι) :
    levelLineSum o L j 1 (liftColumn L k Ω j y μ b) y' μ' =
      if y' = y ∧ μ' = μ then ((((L : ℝ) ^ j) ^ (Fintype.card ι + 2) : ℝ) : ℂ) • b else 0 := by
  have hL : 0 < L := hgeom.one_le
  have hLn : L ^ j ∣ n := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
  rw [levelLineSum_one_liftColumn]
  by_cases hμ : μ' = μ
  · subst hμ
    rw [sum_liftWeight_of_same_level hL hLn hb.1 hy' μ'
      (two_mul_le_of_isLevelBond hgeom hjk hb)]
    by_cases hyy : y' = y <;> simp [hyy]
  · simp [hμ]

/-- **The moments of the lift on the bonds of the levels of the same or a smaller level**
(rs17 (14.4)): for bonds of the levels `r'` of level at most that of `r`, the line sum of `r'` of
the lift of `b` on `r` is `m^{d+2} b` if `r' = r` and `0` otherwise. -/
theorem levelLineSum_one_liftColumn_of_le (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι)
    {S : Finset (ι → ZMod n)} (r r' : LevelBond S L k Ω) (b : 𝔼)
    (hle : (r'.1.1.1 : ℕ) ≤ r.1.1.1) :
    levelLineSum o L r'.1.1.1 1 (liftColumn L k Ω r.1.1.1 r.1.1.2 r.1.2 b) r'.1.1.2 r'.1.2 =
      if r' = r then ((((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) : ℝ) : ℂ) • b
      else 0 := by
  obtain ⟨⟨⟨j, y⟩, μ⟩, hb⟩ := r
  obtain ⟨⟨⟨j', y'⟩, μ'⟩, hb'⟩ := r'
  dsimp only at hle hb hb' ⊢
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.2
  rcases eq_or_lt_of_le hle with hjj | hjj
  · have hj : j' = j := Fin.ext hjj
    subst hj
    rw [levelLineSum_one_liftColumn_of_same_level hgeom o hjk hb b hb'.1 μ']
    by_cases h : y' = y ∧ μ' = μ
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [ite_eq_right h, ite_eq_right]
      intro heq
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq
      exact h ⟨heq.1.2, heq.2⟩
  · have hne : (⟨⟨⟨j', y'⟩, μ'⟩, hb'⟩ : LevelBond S L k Ω) ≠ ⟨⟨⟨j, y⟩, μ⟩, hb⟩ := by
      intro h
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
      exact absurd (congrArg Fin.val h.1.1) hjj.ne
    rw [levelLineSum_one_liftColumn, ite_eq_right hne]
    split_ifs with hμ
    · subst hμ
      rw [sum_liftWeight_of_lt hgeom hjk hb hjj hb', Complex.ofReal_zero, zero_smul]
    · rfl

end Column

/-! ### The raw lift and its nilpotent correction -/

section Raw

variable {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

variable (S : Finset (ι → ZMod n)) (o : List ι) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))

omit [NeZero n] [Fintype κ] in
theorem liftColumn_add (j : ℕ) (y : ι → ZMod n) (μ : ι) (b b' : 𝔼) :
    liftColumn L k Ω j y μ (b + b') = liftColumn L k Ω j y μ b + liftColumn L k Ω j y μ b' := by
  funext p
  simp only [liftColumn, Pi.add_apply, PiLp.add_apply]
  split_ifs <;> ring

omit [NeZero n] [Fintype κ] in
theorem liftColumn_smul (j : ℕ) (y : ι → ZMod n) (μ : ι) (c : ℂ) (b : 𝔼) :
    liftColumn L k Ω j y μ (c • b) = c • liftColumn L k Ω j y μ b := by
  funext p
  simp only [liftColumn, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **The local lift of the colour data of the bonds of the levels** (rs17 (14.3)):
`J₀ b = ∑_r Ψ_r b_r`. -/
noncomputable def liftMap : (LevelBond S L k Ω → 𝔼) →ₗ[ℂ] (((ι → ZMod n) × ι) × κ → ℂ) where
  toFun b := ∑ r, liftColumn L k Ω r.1.1.1 r.1.1.2 r.1.2 (b r)
  map_add' b b' := by simp only [Pi.add_apply, liftColumn_add, sum_add_distrib]
  map_smul' c b := by simp only [Pi.smul_apply, liftColumn_smul, smul_sum, RingHom.id_apply]

/-- The weight `m^{d+2}`, `m = L^j`, of the moments of a bond of level `j`. -/
noncomputable abbrev liftMoment (j : ℕ) : ℂ :=
  ((((L : ℝ) ^ j) ^ (Fintype.card ι + 2) : ℝ) : ℂ)

/-- **The defect of the local lift** (rs17 (14.5)): `E = S⁻¹ Q J₀ - I`, the line sums of the
levels at the trivial gauge field divided by the weights `m^{d+2}` of the moments, minus the
identity. -/
noncomputable def liftDefect : Module.End ℂ (LevelBond S L k Ω → 𝔼) where
  toFun b r := (liftMoment (ι := ι) L r.1.1.1)⁻¹ •
      levelLineSum o L r.1.1.1 1 (liftMap S L k Ω b) r.1.1.2 r.1.2 - b r
  map_add' b b' := by
    funext r
    simp only [map_add, levelLineSum_add, smul_add, Pi.add_apply]
    abel
  map_smul' c b := by
    funext r
    simp only [map_smul, levelLineSum_smul, Pi.smul_apply, RingHom.id_apply, smul_sub]
    rw [smul_comm]

/-- **The raw lift** (rs17 (14.5)): `J_raw = J₀ ∑_{i ≤ k} (-1)^i E^i`. -/
noncomputable def liftRaw : (LevelBond S L k Ω → 𝔼) →ₗ[ℂ] (((ι → ZMod n) × ι) × κ → ℂ) :=
  liftMap S L k Ω ∘ₗ ∑ i ∈ range (k + 1), (-1 : ℂ) ^ i • liftDefect S o L k Ω ^ i

omit [Fintype ι] [DecidableEq ι] [NeZero n] in
/-- The finite geometric series of `-x`: `(1 + x) ∑_{i < N} (-1)^i x^i = 1 - (-1)^N x^N`. -/
theorem one_add_mul_sum_neg_one_pow_smul_pow {R : Type*} [Ring R] [Algebra ℂ R] (x : R)
    (N : ℕ) :
    (1 + x) * ∑ i ∈ range N, (-1 : ℂ) ^ i • x ^ i = 1 - (-1 : ℂ) ^ N • x ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, add_mul, one_mul, mul_smul_comm, ← pow_succ', pow_succ]
    module

variable {S o L k Ω}

omit [DecidableEq ι] in
theorem liftMoment_ne_zero (hL : 0 < L) (j : ℕ) : liftMoment (ι := ι) L j ≠ 0 := by
  have : (0 : ℝ) < ((L : ℝ) ^ j) ^ (Fintype.card ι + 2) := by positivity
  exact Complex.ofReal_ne_zero.2 this.ne'

/-- **The line sums of the local lift on the bonds of the levels**: `Q_r J₀ b` is `m^{d+2} b_r`
plus the contributions of the bonds of smaller levels. -/
theorem levelLineSum_one_liftMap (hgeom : IsMultiscaleGeometry L k Ω) (b : LevelBond S L k Ω → 𝔼)
    (r : LevelBond S L k Ω) :
    levelLineSum o L r.1.1.1 1 (liftMap S L k Ω b) r.1.1.2 r.1.2 =
      liftMoment (ι := ι) L r.1.1.1 • b r +
        ∑ r' ∈ univ.filter (fun r' : LevelBond S L k Ω ↦ (r'.1.1.1 : ℕ) < r.1.1.1),
          levelLineSum o L r.1.1.1 1 (liftColumn L k Ω r'.1.1.1 r'.1.1.2 r'.1.2 (b r'))
            r.1.1.2 r.1.2 := by
  have hsum : levelLineSum o L r.1.1.1 1 (liftMap S L k Ω b) r.1.1.2 r.1.2 =
      ∑ r', levelLineSum o L r.1.1.1 1 (liftColumn L k Ω r'.1.1.1 r'.1.1.2 r'.1.2 (b r'))
        r.1.1.2 r.1.2 :=
    map_sum (AddMonoidHom.mk' (fun v ↦ levelLineSum o L r.1.1.1 1 v r.1.1.2 r.1.2)
      fun v w ↦ levelLineSum_add o L _ 1 v w _ _) _ _
  rw [hsum, ← sum_filter_add_sum_filter_not univ (fun r' : LevelBond S L k Ω ↦
    (r'.1.1.1 : ℕ) < r.1.1.1), add_comm]
  congr 1
  rw [sum_eq_single_of_mem r (by simp)]
  · rw [levelLineSum_one_liftColumn_of_le hgeom o r r (b r) le_rfl, ite_eq_left rfl]
  · intro r' hr' hne
    simp only [mem_filter, mem_univ, true_and, not_lt] at hr'
    rw [levelLineSum_one_liftColumn_of_le hgeom o r' r (b r') hr', ite_eq_right (Ne.symm hne)]

/-- **The defect only reads the bonds of smaller levels**: if `b` vanishes on the bonds of levels
below that of `r`, the defect vanishes at `r`. -/
theorem liftDefect_apply_eq_zero (hgeom : IsMultiscaleGeometry L k Ω) {b : LevelBond S L k Ω → 𝔼}
    {r : LevelBond S L k Ω} (hb : ∀ r' : LevelBond S L k Ω, (r'.1.1.1 : ℕ) < r.1.1.1 → b r' = 0) :
    liftDefect S o L k Ω b r = 0 := by
  have hL : 0 < L := hgeom.one_le
  change (liftMoment (ι := ι) L r.1.1.1)⁻¹ •
      levelLineSum o L r.1.1.1 1 (liftMap S L k Ω b) r.1.1.2 r.1.2 - b r = 0
  rw [levelLineSum_one_liftMap hgeom, sum_eq_zero fun r' hr' ↦ ?_, add_zero, smul_smul,
    inv_mul_cancel₀ (liftMoment_ne_zero hL _), one_smul, sub_self]
  simp only [mem_filter, mem_univ, true_and] at hr'
  have h0 : liftColumn L k Ω r'.1.1.1 r'.1.1.2 r'.1.2 (0 : 𝔼) = 0 := by
    simpa using liftColumn_smul L k Ω r'.1.1.1 r'.1.1.2 r'.1.2 (0 : ℂ) 0
  have h1 : levelLineSum o L (r.1.1.1 : ℕ) 1 (0 : ((ι → ZMod n) × ι) × κ → ℂ) r.1.1.2 r.1.2 =
      0 := by
    simpa using levelLineSum_smul o L (r.1.1.1 : ℕ) 1 (0 : ℂ) 0 r.1.1.2 r.1.2
  rw [hb r' hr', h0, h1]

/-- **The defect raises the level** (rs17 (14.5)): `E^p b` vanishes on the bonds of levels
below `p`. -/
theorem liftDefect_pow_apply_eq_zero (hgeom : IsMultiscaleGeometry L k Ω) (p : ℕ)
    (b : LevelBond S L k Ω → 𝔼) {r : LevelBond S L k Ω} (hr : (r.1.1.1 : ℕ) < p) :
    (liftDefect S o L k Ω ^ p) b r = 0 := by
  induction p generalizing r with
  | zero => omega
  | succ p ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact liftDefect_apply_eq_zero hgeom fun r' hr' ↦ ih (by omega)

/-- **The defect is nilpotent** (rs17 (14.5)): `E^{k+1} = 0`. -/
theorem liftDefect_pow_eq_zero (hgeom : IsMultiscaleGeometry L k Ω) :
    liftDefect (κ := κ) S o L k Ω ^ (k + 1) = 0 :=
  LinearMap.ext fun b ↦ funext fun r ↦ liftDefect_pow_apply_eq_zero hgeom (k + 1) b r.1.1.1.2

/-- **The raw lift has the prescribed line sums** (rs17 (14.5)): `S⁻¹ Q J_raw = I`, i.e. the line
sum of every bond of the levels `r` of `J_raw b` is `m^{d+2} b_r`. -/
theorem levelLineSum_one_liftRaw (hgeom : IsMultiscaleGeometry L k Ω)
    (b : LevelBond S L k Ω → 𝔼) (r : LevelBond S L k Ω) :
    levelLineSum o L r.1.1.1 1 (liftRaw S o L k Ω b) r.1.1.2 r.1.2 =
      liftMoment (ι := ι) L r.1.1.1 • b r := by
  have hL : 0 < L := hgeom.one_le
  set E := liftDefect (κ := κ) S o L k Ω
  set G := ∑ i ∈ range (k + 1), (-1 : ℂ) ^ i • E ^ i
  have hE : E ^ (k + 1) = 0 := liftDefect_pow_eq_zero hgeom
  have hG : (1 + E) * G = 1 := by
    rw [one_add_mul_sum_neg_one_pow_smul_pow, hE, smul_zero, sub_zero]
  have hc := congrArg (fun T : Module.End ℂ (LevelBond S L k Ω → 𝔼) ↦ T b r) hG
  simp only [Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply] at hc
  change G b r + ((liftMoment (ι := ι) L r.1.1.1)⁻¹ •
      levelLineSum o L r.1.1.1 1 (liftMap S L k Ω (G b)) r.1.1.2 r.1.2 - G b r) = b r at hc
  have hc' : (liftMoment (ι := ι) L r.1.1.1)⁻¹ •
      levelLineSum o L r.1.1.1 1 (liftMap S L k Ω (G b)) r.1.1.2 r.1.2 = b r := by
    rw [← hc]
    abel
  change levelLineSum o L r.1.1.1 1 (liftMap S L k Ω (G b)) r.1.1.2 r.1.2 = _
  rw [← hc', smul_smul, mul_inv_cancel₀ (liftMoment_ne_zero hL _), one_smul]

/-- **R17-3: the line sums of the bonds of the levels are onto** (rs17 (14.5)), at the trivial
gauge field, for every depth and every multiscale geometry: every colour datum on the bonds of the
levels is the family of line sums of a `1`-form. -/
theorem surjective_levelLineSum_one (hgeom : IsMultiscaleGeometry L k Ω) :
    Function.Surjective fun (v : ((ι → ZMod n) × ι) × κ → ℂ) (r : LevelBond S L k Ω) ↦
      levelLineSum o L r.1.1.1 1 v r.1.1.2 r.1.2 := by
  have hL : 0 < L := hgeom.one_le
  intro β
  refine ⟨liftRaw S o L k Ω fun r ↦ (liftMoment (ι := ι) L r.1.1.1)⁻¹ • β r, funext fun r ↦ ?_⟩
  simp only
  rw [levelLineSum_one_liftRaw hgeom, smul_smul, mul_inv_cancel₀ (liftMoment_ne_zero hL _),
    one_smul]

end Raw

/-! ### The columns of the lift: the interface of the energy and defect bounds -/

section Profile

variable {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

variable (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) {S : Finset (ι → ZMod n)}

/-- **The column of the lift of a bond of the levels** (rs17 (14.3)): the real `1`-form
`Ψ_c μ x`, the profile of `c` on the links along the direction of `c` and `0` on the others. The
local lift is `J₀ b = ∑_c Ψ_c ⊗ b_c` (`euclideanField_liftMap`). -/
noncomputable def liftProfile (c : LevelBond S L k Ω) (μ : ι) (x : ι → ZMod n) : ℝ :=
  if μ = c.1.2 then liftWeight L k Ω c.1.1.1 c.1.1.2 c.1.2 x else 0

variable {L k Ω}

omit [NeZero n] in
theorem liftProfile_self (c : LevelBond S L k Ω) (x : ι → ZMod n) :
    liftProfile L k Ω c c.1.2 x = liftWeight L k Ω c.1.1.1 c.1.1.2 c.1.2 x := by
  simp [liftProfile]

omit [NeZero n] in
/-- **The columns point along their bonds.** -/
theorem liftProfile_of_ne (c : LevelBond S L k Ω) {μ : ι} (hμ : μ ≠ c.1.2) (x : ι → ZMod n) :
    liftProfile L k Ω c μ x = 0 := by
  simp [liftProfile, hμ]

omit [Fintype κ] in
/-- **The local lift in columns**: `J₀ b (x, μ) = ∑_c Ψ_c μ x b_c`. -/
theorem euclideanField_liftMap (b : LevelBond S L k Ω → 𝔼) (x : ι → ZMod n) (μ : ι) :
    euclideanField (liftMap S L k Ω b) (x, μ) = ∑ c, liftProfile L k Ω c μ x • b c := by
  ext i
  simp only [euclideanField, liftMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    PiLp.toLp_apply, WithLp.ofLp_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  simp only [liftColumn, liftProfile]
  split_ifs <;> simp [Complex.real_smul]

/-- **The columns lie in the two blocks of their bonds.** -/
theorem blockCorner_of_liftProfile_ne_zero (hgeom : IsMultiscaleGeometry L k Ω)
    (c : LevelBond S L k Ω) {μ : ι} {x : ι → ZMod n} (hx : liftProfile L k Ω c μ x ≠ 0) :
    blockCorner L c.1.1.1 x = c.1.1.2 ∨
      blockCorner L c.1.1.1 x =
        c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n) := by
  obtain ⟨⟨⟨j, y⟩, μ₀⟩, hb⟩ := c
  dsimp only at hx ⊢
  have hL : 0 < L := hgeom.one_le
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.2
  have hLn : L ^ (j : ℕ) ∣ n := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
  have hμ : μ = μ₀ := by
    by_contra h
    exact hx (liftProfile_of_ne _ h x)
  subst hμ
  have hw : liftWeight L k Ω j y μ x ≠ 0 := by rwa [liftProfile_self] at hx
  set m := L ^ (j : ℕ) with hm
  set s := (x μ - y μ).val with hs
  by_cases hsm : s < m
  · refine Or.inl (blockCorner_eq_of_val_sub_lt hL hLn hb.1 fun ν ↦ ?_)
    by_cases hν : ν = μ
    · subst hν
      exact hsm
    · exact val_sub_lt_of_liftWeight_ne_zero hw hν
  · have hl : layer k Ω y ≠ (j : ℕ) := by
      intro hl
      have h := liftFactor_ne_zero_of_liftWeight_ne_zero hw μ
      simp only [liftFactor, hl, ↓reduceIte] at h
      exact h (liftNormalProfile_eq_zero (not_lt.1 hsm))
    have h2 := two_mul_le_of_isLevelBond hgeom hjk hb hl
    have hμf := liftFactor_ne_zero_of_liftWeight_ne_zero hw μ
    simp only [liftFactor, hl, ↓reduceIte] at hμf
    have hs2 : s + 2 ≤ 2 * m := by
      by_contra h'
      exact hμf (liftEndProfile_eq_zero_of_le (by omega))
    have hc : blockCorner L j (y + m • (Pi.single μ 1 : ι → ZMod n)) =
        y + m • (Pi.single μ 1 : ι → ZMod n) := by
      rw [blockCorner_add_pow_smul_single hL hLn, hb.1]
    refine Or.inr (blockCorner_eq_of_val_sub_lt hL hLn hc fun ν ↦ ?_)
    by_cases hν : ν = μ
    · subst hν
      have e : x ν - (y + m • (Pi.single ν 1 : ι → ZMod n)) ν = (x ν - y ν) - (m : ZMod n) := by
        rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_one]
        ring
      rw [e, val_sub_natCast_of_le (by rw [← hs]; omega), ← hs]
      omega
    · have e : x ν - (y + m • (Pi.single μ 1 : ι → ZMod n)) ν = x ν - y ν := by
        simp [Pi.single_eq_of_ne hν]
      rw [e]
      exact val_sub_lt_of_liftWeight_ne_zero hw hν

/-- **The full moments of the columns** (rs17 (14.4), (14.12a)): on every row of its level, the
line sum of a column is `m^{d+2}` on its own bond and `0` elsewhere. -/
theorem blockLineSum_liftProfile (hgeom : IsMultiscaleGeometry L k Ω) (c : LevelBond S L k Ω)
    {y : ι → ZMod n} (hy : blockCorner L c.1.1.1 y = y) (μ : ι) :
    blockLineSum L c.1.1.1 (liftProfile L k Ω c) μ y =
      if y = c.1.1.2 ∧ μ = c.1.2 then ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) else 0 := by
  have hL : 0 < L := hgeom.one_le
  have hjk : (c.1.1.1 : ℕ) ≤ k := Nat.lt_succ_iff.1 c.1.1.1.2
  have hLn : L ^ (c.1.1.1 : ℕ) ∣ n := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
  by_cases hμ : μ = c.1.2
  · subst hμ
    simp only [blockLineSum, liftProfile_self, and_true]
    exact sum_liftWeight_of_same_level hL hLn c.2.1 hy _
      (two_mul_le_of_isLevelBond hgeom hjk c.2)
  · simp only [blockLineSum, liftProfile_of_ne c hμ, sum_const_zero, hμ, and_false, ↓reduceIte]

/-- **No row of a smaller level reads a column** (rs17 (14.4)). -/
theorem blockLineSum_liftProfile_of_lt (hgeom : IsMultiscaleGeometry L k Ω)
    (c c' : LevelBond S L k Ω) (h : (c'.1.1.1 : ℕ) < c.1.1.1) :
    blockLineSum L c'.1.1.1 (liftProfile L k Ω c) c'.1.2 c'.1.1.2 = 0 := by
  have hjk : (c.1.1.1 : ℕ) ≤ k := Nat.lt_succ_iff.1 c.1.1.1.2
  by_cases hμ : c'.1.2 = c.1.2
  · have e : ∀ x, liftProfile L k Ω c c'.1.2 x = liftWeight L k Ω c.1.1.1 c.1.1.2 c.1.2 x :=
      fun x ↦ by rw [hμ, liftProfile_self]
    simp only [blockLineSum, e]
    rw [hμ]
    exact sum_liftWeight_of_lt hgeom hjk c.2 h (hμ ▸ c'.2)
  · simp only [blockLineSum, liftProfile_of_ne c hμ, sum_const_zero]

/-- **At most two columns meet a link** (the overlap in rs17 (14.7)): a column that does not
vanish on the link `(x, μ)` is the start column of the block of `x` at the layer of `x`, or the end
column into the block of `x + e_μ` at the layer of `x + e_μ`. All levels count together. -/
theorem card_filter_liftProfile_ne_zero_le_two (hgeom : IsMultiscaleGeometry L k Ω) (μ : ι)
    (x : ι → ZMod n) : #{c : LevelBond S L k Ω | liftProfile L k Ω c μ x ≠ 0} ≤ 2 := by
  have hL : 0 < L := hgeom.one_le
  have hlt : ∀ z, layer k Ω z < k + 1 := fun z ↦ Nat.lt_succ_of_le (Nat.findGreatest_le k)
  refine (card_le_card_of_injOn Subtype.val (t :=
    {((⟨layer k Ω x, hlt x⟩, blockCorner L (layer k Ω x) x), μ),
      ((⟨layer k Ω (x + Pi.single μ 1), hlt _⟩, blockCorner L (layer k Ω (x + Pi.single μ 1))
        (x + Pi.single μ 1) - (L ^ layer k Ω (x + Pi.single μ 1)) •
          (Pi.single μ 1 : ι → ZMod n)), μ)}) (fun c hc ↦ ?_)
    Subtype.val_injective.injOn).trans card_le_two
  obtain ⟨⟨⟨j, y⟩, μ₀⟩, hb⟩ := c
  simp only [mem_coe, mem_filter, mem_univ, true_and] at hc
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.2
  have hLn : L ^ (j : ℕ) ∣ n := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
  have hμ : μ = μ₀ := by
    by_contra h
    exact hc (liftProfile_of_ne _ h x)
  subst hμ
  have hw : liftWeight L k Ω j y μ x ≠ 0 := by rwa [liftProfile_self] at hc
  simp only [mem_coe, mem_insert, mem_singleton]
  by_cases hl : layer k Ω y = j
  · have hc' := blockCorner_of_liftWeight_ne_zero_of_layer_eq hL hLn hb.1 hl hw
    have hlx := layer_of_blockCorner_eq_of_isLevelBond hgeom hjk hb (z := x)
      (by rw [hc', ite_eq_left hl])
    refine Or.inl (Prod.ext (Prod.ext (Fin.ext hlx.symm) ?_) rfl)
    simp only [hlx, hc']
  · have hc' := blockCorner_add_single_of_liftWeight_ne_zero_of_layer_ne hL hLn
      (two_mul_le_of_isLevelBond hgeom hjk hb hl) hb.1 hl hw
    have hlx := layer_of_blockCorner_eq_of_isLevelBond hgeom hjk hb (z := x + Pi.single μ 1)
      (by rw [hc', ite_eq_right hl])
    refine Or.inr (Prod.ext (Prod.ext (Fin.ext hlx.symm) ?_) rfl)
    simp only [hlx, hc', add_sub_cancel_right]

omit [NeZero n] in
/-- **The factors of the profile are bounded by `6`** (`abs_liftNormalProfile_le`,
`liftTentProfile_le_four`; the end profile is a reflected normal profile). -/
theorem abs_liftFactor_le (j : ℕ) (y : ι → ZMod n) (μ ν : ι) (a : ZMod n) :
    |liftFactor L k Ω j y μ ν a| ≤ 6 := by
  unfold liftFactor
  split_ifs
  · exact abs_liftNormalProfile_le _ _
  · unfold liftEndProfile
    split_ifs
    · exact abs_liftNormalProfile_le _ _
    · simp
  · rw [abs_of_nonneg (liftTentProfile_nonneg _ _)]
    exact (liftTentProfile_le_four _ _).trans (by norm_num)

omit [NeZero n] in
/-- **The columns are bounded**: `|Ψ_c| ≤ 6^d m`, `m = L^j` the side of the blocks of `c`. -/
theorem abs_liftProfile_le (c : LevelBond S L k Ω) (μ : ι) (x : ι → ZMod n) :
    |liftProfile L k Ω c μ x| ≤ 6 ^ Fintype.card ι * (L : ℝ) ^ (c.1.1.1 : ℕ) := by
  unfold liftProfile
  split_ifs
  · rw [liftWeight, abs_mul, abs_of_nonneg (by positivity), abs_prod, mul_comm]
    gcongr
    calc ∏ ν, |liftFactor L k Ω c.1.1.1 c.1.1.2 c.1.2 ν (x ν)| ≤ ∏ _ν : ι, (6 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun ν _ ↦ abs_liftFactor_le _ _ _ _ _
      _ = 6 ^ Fintype.card ι := by simp
  · simp only [abs_zero]
    positivity

end Profile

/-! ### The profiles on one axis of the torus: the bounds of the energy interface -/

section Torus

/-- A function vanishing from `m ≤ N` on sums over `0, …, N - 1` as over `0, …, m - 1`. -/
theorem sum_range_eq_of_eq_zero {N m : ℕ} (hmN : m ≤ N) {F : ℕ → ℝ} (hF : ∀ t, m ≤ t → F t = 0) :
    ∑ t ∈ range N, F t = ∑ t ∈ range m, F t := by
  rw [← sum_range_add_sum_Ico _ hmN, sum_eq_zero fun t ht ↦ hF t (mem_Ico.1 ht).1, add_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- **The normal profile on an axis of the torus** (rs17 (14.1)): `∑_s f_m(s)² ≤ 36 m`. -/
theorem sum_liftNormalProfile_val_sq_le {m : ℕ} (hmn : m ≤ n) :
    ∑ s : ZMod n, liftNormalProfile m s.val ^ 2 ≤ 36 * m := by
  rw [sum_zmod_val_eq_sum_range (fun t ↦ liftNormalProfile m t ^ 2),
    sum_range_eq_of_eq_zero hmn fun t ht ↦ by rw [liftNormalProfile_eq_zero ht]; ring]
  exact sum_liftNormalProfile_sq_le m

omit [Fintype ι] [DecidableEq ι] in
/-- **The end profile on an axis of the torus**: `∑_s f^E_m(s)² ≤ 36 m` when `2 m ≤ n`. -/
theorem sum_liftEndProfile_val_sq_le {m : ℕ} (h2m : 2 * m ≤ n) :
    ∑ s : ZMod n, liftEndProfile m s.val ^ 2 ≤ 36 * m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [liftEndProfile]
  rw [sum_zmod_val_eq_sum_range (fun t ↦ liftEndProfile m t ^ 2),
    sum_range_eq_of_eq_zero (m := 2 * m - 1) (by omega)
      fun t ht ↦ by rw [liftEndProfile_eq_zero_of_le (by omega)]; ring,
    ← sum_range_reflect]
  have e : ∀ u ∈ range (2 * m - 1), liftEndProfile m (2 * m - 1 - 1 - u) ^ 2 =
      liftNormalProfile m u ^ 2 := fun u hu ↦ by
    simp only [mem_range] at hu
    rw [show 2 * m - 1 - 1 - u = 2 * m - 2 - u by omega, liftEndProfile_two_mul_sub (by omega)]
  rw [sum_congr rfl e, sum_range_eq_of_eq_zero (N := 2 * m - 1) (m := m) (by omega)
    fun t ht ↦ by rw [liftNormalProfile_eq_zero ht]; ring]
  exact sum_liftNormalProfile_sq_le m

omit [Fintype ι] [DecidableEq ι] in
/-- **The transverse profile on an axis of the torus** (rs17 (14.2)): `∑_s g_m(s)² ≤ 16 m`. -/
theorem sum_liftTentProfile_val_sq_le {m : ℕ} (hmn : m ≤ n) :
    ∑ s : ZMod n, liftTentProfile m s.val ^ 2 ≤ 16 * m := by
  rw [sum_zmod_val_eq_sum_range (fun t ↦ liftTentProfile m t ^ 2),
    sum_range_eq_of_eq_zero hmn fun t ht ↦ by rw [liftTentProfile_eq_zero ht]; ring]
  exact sum_liftTentProfile_sq_le m

omit [Fintype ι] [DecidableEq ι] in
/-- **The differences of the normal profile along an axis of the torus** (the ends and the seam
included): `∑_s (f_m(s + 1) - f_m(s))² ≤ 2 · 73² / m` for `0 < m ≤ n`, from the Lipschitz bound
`abs_liftNormalProfile_succ_sub_le` on the `m + 1` differences that do not vanish. -/
theorem sum_liftNormalProfile_val_add_one_sub_sq_le {m : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    ∑ s : ZMod n, (liftNormalProfile m (s + 1).val - liftNormalProfile m s.val) ^ 2 ≤
      2 * 73 ^ 2 / m := by
  have hval : ∀ s : ZMod n, (s + 1).val = (s.val + 1) % n := fun s ↦ by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  simp only [hval]
  rw [sum_zmod_val_eq_sum_range (fun t ↦ (liftNormalProfile m ((t + 1) % n) -
    liftNormalProfile m t) ^ 2)]
  obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [hn', sum_range_succ, Nat.mod_self]
  have hint : ∀ t ∈ range n', (liftNormalProfile m ((t + 1) % (n' + 1)) -
      liftNormalProfile m t) ^ 2 = (liftNormalProfile m (t + 1) - liftNormalProfile m t) ^ 2 :=
    fun t ht ↦ by rw [Nat.mod_eq_of_lt (by simp at ht; omega)]
  rw [sum_congr rfl hint]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : ∀ x : ℝ, |x| ≤ 73 / m → x ^ 2 ≤ (73 / m) ^ 2 := fun x hx ↦ by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hpt : ∀ t, (liftNormalProfile m (t + 1) - liftNormalProfile m t) ^ 2 ≤ (73 / m) ^ 2 :=
    fun t ↦ hc _ (abs_liftNormalProfile_succ_sub_le m t)
  have hseam : (liftNormalProfile m 0 - liftNormalProfile m n') ^ 2 ≤ (73 / m) ^ 2 := by
    rcases le_or_gt m n' with h | h
    · rw [liftNormalProfile_eq_zero h, sub_zero]
      exact hc _ (abs_liftNormalProfile_zero_le m)
    have hmn' : m = n' + 1 := by omega
    rcases le_or_gt 3 m with h3 | h3
    · rw [liftNormalProfile_eq_zero_of_three_le (s := n') h3 (by omega), sub_zero]
      exact hc _ (abs_liftNormalProfile_zero_le m)
    · obtain rfl : n' = m - 1 := by omega
      interval_cases m <;> norm_num [liftNormalProfile]
  have hsum : ∑ t ∈ range n', (liftNormalProfile m (t + 1) - liftNormalProfile m t) ^ 2 ≤
      m * (73 / m) ^ 2 := by
    calc ∑ t ∈ range n', (liftNormalProfile m (t + 1) - liftNormalProfile m t) ^ 2
        = ∑ t ∈ range n' ∩ range m,
            (liftNormalProfile m (t + 1) - liftNormalProfile m t) ^ 2 := by
          refine (sum_subset inter_subset_left fun t ht hnot ↦ ?_).symm
          have htm : m ≤ t := by
            by_contra h'
            exact hnot (mem_inter.2 ⟨ht, mem_range.2 (by omega)⟩)
          rw [liftNormalProfile_eq_zero htm, liftNormalProfile_eq_zero (by omega)]
          ring
      _ ≤ ∑ t ∈ range m, (liftNormalProfile m (t + 1) - liftNormalProfile m t) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg inter_subset_right fun t _ _ ↦ sq_nonneg _
      _ ≤ ∑ _t ∈ range m, (73 / (m : ℝ)) ^ 2 := sum_le_sum fun t _ ↦ hpt t
      _ = m * (73 / m) ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc ∑ t ∈ range n', (liftNormalProfile m (t + 1) - liftNormalProfile m t) ^ 2 +
        (liftNormalProfile m 0 - liftNormalProfile m n') ^ 2
      ≤ m * (73 / m) ^ 2 + (73 / m) ^ 2 := add_le_add hsum hseam
    _ ≤ 2 * m * (73 / m) ^ 2 := by nlinarith [sq_nonneg (73 / (m : ℝ))]
    _ = 2 * 73 ^ 2 / m := by field_simp

omit [Fintype ι] [DecidableEq ι] in
/-- **The differences of the transverse profile on an axis of the torus** (rs17 (14.2)):
`∑_s (g_m(s + 1) - g_m(s))² ≤ 32 / m` for `m ∣ n`; when the block fills the axis (`m = n`) the
seam difference vanishes since `g_m(0) = g_m(m - 1)`. -/
theorem sum_liftTentProfile_val_add_one_sub_sq_le {m : ℕ} (hm : 0 < m) (hmn : m ∣ n) :
    ∑ s : ZMod n, (liftTentProfile m (s + 1).val - liftTentProfile m s.val) ^ 2 ≤ 32 / m := by
  have hle : m ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hmn
  have hval : ∀ s : ZMod n, (s + 1).val = (s.val + 1) % n := fun s ↦ by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  simp only [hval]
  rw [sum_zmod_val_eq_sum_range (fun t ↦ (liftTentProfile m ((t + 1) % n) -
    liftTentProfile m t) ^ 2)]
  obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [hn', sum_range_succ, Nat.mod_self]
  have hint : ∀ t ∈ range n', (liftTentProfile m ((t + 1) % (n' + 1)) - liftTentProfile m t) ^ 2 =
      (liftTentProfile m (t + 1) - liftTentProfile m t) ^ 2 := fun t ht ↦ by
    rw [Nat.mod_eq_of_lt (by simp at ht; omega)]
  rw [sum_congr rfl hint]
  have hb := sum_liftTentProfile_sub_sq_le m hm
  have hnn : ∀ t, 0 ≤ (liftTentProfile m (t + 1) - liftTentProfile m t) ^ 2 := fun t ↦ sq_nonneg _
  rcases eq_or_lt_of_le hle with heq | hlt
  · -- the block fills the axis
    have hm' : n' + 1 = m := by omega
    have hseam : liftTentProfile m 0 = liftTentProfile m n' := by
      simp only [liftTentProfile, liftTentWeight]
      rw [ite_eq_left hm, ite_eq_left (show n' < m by omega)]
      congr 3
      omega
    rw [hseam, sub_self, show (0 : ℝ) ^ 2 = 0 by ring, add_zero]
    have h1 : ∑ t ∈ range n', (liftTentProfile m (t + 1) - liftTentProfile m t) ^ 2 ≤
        ∑ t ∈ range m, (liftTentProfile m (t + 1) - liftTentProfile m t) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun t _ _ ↦ hnn t
    nlinarith [sq_nonneg (liftTentProfile m 0)]
  · have hn'm : m ≤ n' := by omega
    rw [liftTentProfile_eq_zero hn'm, sub_zero,
      sum_range_eq_of_eq_zero (N := n') hn'm fun t ht ↦ by
        rw [liftTentProfile_eq_zero ht, liftTentProfile_eq_zero (by omega)]; ring]
    linarith

end Torus

end LatticeGauge.Multiscale
