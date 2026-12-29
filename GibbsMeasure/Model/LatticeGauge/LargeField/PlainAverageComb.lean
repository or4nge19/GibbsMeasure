/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CombGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChartComb
public import GibbsMeasure.Model.LatticeGauge.DomainSequence
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.Complex

/-!
# The comb frame of a real base on the finest level of a double-block tower

YM3/YM3_main.tex @5d883a6, Proposition I-27-78 (L38786–38800) is stated "on a tower of height `j`
over a box", with `ϖ(U₀) ≤ a_plain L^{-2j}` and a local supremum "taken on that tower"; its proof
(L38802–38805) keeps "the reference curvatures … at every intermediate stage … in the one-step
mean chart". The comb gauge of Lemma I-10-51 (L5560–5640) on the finest level of the endpoint
double-block tower of a coarse bond `c` puts the real base in that chart once: the box of the
pair of blocks `B^j(c₋) ∪ B^j(c₊)` has at most `2 L^j` sites per direction, so the gauged base is
within `2 (2 L^j - 1) ϖ ≤ 4 L^j ϖ ≤ 4 a_plain L^{-j}` of `1` on every bond of `𝖣_j(c)`.

* `emod_mem_of_div_eq`: the offset `(v - B z) mod K` of a site of the block pair along a direction
  (`K = B M`, `M ≥ 3`, so the pair does not wrap);
* `exists_lift_of_mem_determiningLinks`: every bond of `𝖣_j(c)` (`determiningLinks`) is the image
  of a bond of `ℤ^ι` with both end points in the integer box of the pair of blocks of side `L^j`
  (`blockBoxLow (L^j) c₋`, `blockBoxHigh (L^j) c₋ c.dir (L^j)`);
* `norm_gaugeTransform_combGauge_sub_one_le_of_mem_determiningLinks`: **the comb frame on the
  tower** — for a unitary field whose plaquettes in that box are within `ϖ` of `1`, the comb gauge
  from the centre of `B^j(c₋)` gives `|W^h(l) - 1| ≤ 2 (2 L^j - 1) ϖ` on every bond `l` of
  `𝖣_j(c)` (Lemma I-10-51 at `s = 2 L^j - 1`, (I-10-52)).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-! ### The offsets of a pair of blocks -/

section Offset

/-- **The offset of a site of a block pair along one direction** (`K = B M`, `M ≥ 3`): if the
block index `v / B` of the coordinate `v < K` is `(z + i) mod M` (`i ≤ 1`, `z < M`), the offset
`(v - B z) mod K` from the lower corner `B z` of the block `z` lies in `[B i, B i + B)`. -/
theorem emod_mem_of_div_eq {K B M : ℕ} (hKBM : K = B * M) (hB : 0 < B) (hM : 3 ≤ M)
    {v z i : ℕ} (hv : v < K) (hz : z < M) (hi : i ≤ 1) (hq : v / B = (z + i) % M) :
    (B : ℤ) * i ≤ ((v : ℤ) - B * z) % K ∧ ((v : ℤ) - B * z) % K < B * i + B := by
  subst hKBM
  have hdiv := Nat.div_add_mod v B
  have hmod := Nat.mod_lt v hB
  have hBM : (B : ℤ) * M ≥ 3 * B := by
    have h3 : ((B * 3 : ℕ) : ℤ) ≤ ((B * M : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left B hM
    push_cast at h3
    linarith
  have hv' : (v : ℤ) < B * M := by exact_mod_cast hv
  set q := v / B with hqdef
  set r := v % B
  have hvq : (v : ℤ) = B * q + r := by exact_mod_cast hdiv.symm
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [Nat.add_zero, Nat.mod_eq_of_lt hz] at hq
    have e : (v : ℤ) - B * z = r := by rw [hvq, hq]; ring
    rw [e, Int.emod_eq_of_lt (by positivity) (by push_cast; omega)]
    push_cast
    omega
  · rcases lt_or_ge (z + 1) M with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hq
      have e : (v : ℤ) - B * z = B + r := by rw [hvq, hq]; push_cast; ring
      rw [e, Int.emod_eq_of_lt (by positivity) (by push_cast; omega)]
      push_cast
      omega
    · have hzM : z = M - 1 := by omega
      have hq0 : q = 0 := by rw [hq, show z + 1 = M by omega, Nat.mod_self]
      have e : (v : ℤ) - B * z = (B + r) - B * M := by
        rw [hvq, hq0, hzM, Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [e]
      push_cast
      rw [Int.sub_emod_right, Int.emod_eq_of_lt (by positivity) (by omega)]
      omega

end Offset

/-! ### The bonds of the finest level of a double-block tower -/

section Lift

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] in
/-- **The bonds of the finest level of a double-block tower lift to the box of the pair**
(`N ≥ 3`, so the pair does not wrap): a bond `l` of `𝖣_j(c)` (both end points in the blocks
`B^j(c₋) ∪ B^j(c₊)` of side `L^j`, `determiningLinks`) is the image of a bond of `ℤ^ι` with both
end points in the integer box of the pair (`blockBoxLow (L^j) c₋`,
`blockBoxHigh (L^j) c₋ c.dir (L^j)`): the lift of a site `x` is `L^j c₋ + D x`,
`D x = (x - L^j c₋) mod K` coordinatewise, `K = L^{m+j} N` the side of the finest torus. -/
theorem exists_lift_of_mem_determiningLinks (hN : 3 ≤ N) {m j : ℕ}
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι}
    {l : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι}
    (hl : l ∈ determiningLinks L N m j c) :
    ∃ p : ι → ℤ,
      p ∈ integerBox (blockBoxLow (L ^ j) c.site) (blockBoxHigh (L ^ j) c.site c.dir (L ^ j)) ∧
      p + Pi.single l.dir 1 ∈
        integerBox (blockBoxLow (L ^ j) c.site) (blockBoxHigh (L ^ j) c.site c.dir (L ^ j)) ∧
      ZMod.torusCast (towerSize L N (m + j)) p = l.site := by
  classical
  rw [mem_determiningLinks] at hl
  obtain ⟨h₁, h₂⟩ := hl
  have hB : 0 < L ^ j := pow_pos (NeZero.pos L) j
  have hKBM : towerSize L N (m + j) = L ^ j * towerSize L N m := by
    rw [towerSize_eq, towerSize_eq, pow_add]
    ring
  have hM : 3 ≤ towerSize L N m := by
    rw [towerSize_eq]
    exact hN.trans (Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
  have hKB : ((towerSize L N (m + j) : ℕ) : ℤ) ≥ 3 * ((L ^ j : ℕ) : ℤ) := by
    have h3 : ((L ^ j * 3 : ℕ) : ℤ) ≤ ((L ^ j * towerSize L N m : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left (L ^ j) hM
    rw [hKBM]
    push_cast at h3 ⊢
    linarith
  have hB1 : (1 : ℤ) ≤ ((L ^ j : ℕ) : ℤ) := by exact_mod_cast hB
  have hval (x : ι → ZMod (towerSize L N (m + j))) (ν : ι) :
      (towerIndex L N (m + j) m x ν).val = (x ν).val / L ^ j := by
    rw [val_towerIndex (Nat.le_add_right m j), Nat.add_sub_cancel_left]
  have hlow : ∀ ν, blockBoxLow (L ^ j) c.site ν = ((L ^ j : ℕ) : ℤ) * (c.site ν).val := by
    intro ν
    simp only [blockBoxLow, blockCentreLift]
    push_cast
    ring
  let D : (ι → ZMod (towerSize L N (m + j))) → ι → ℤ := fun x ν ↦
    (((x ν).val : ℤ) - ((L ^ j : ℕ) : ℤ) * (c.site ν).val) % (towerSize L N (m + j) : ℕ)
  have hbox : ∀ x : ι → ZMod (towerSize L N (m + j)), (towerIndex L N (m + j) m x = c.site ∨
      towerIndex L N (m + j) m x = c.site + Pi.single c.dir 1) → ∀ ν, (0 : ℤ) ≤ D x ν ∧
        D x ν < ((L ^ j : ℕ) : ℤ) + (Pi.single c.dir ((L ^ j : ℕ) : ℤ) : ι → ℤ) ν := by
    intro x hx ν
    obtain ⟨i, hi1, hix, hiν⟩ : ∃ i : ℕ, i ≤ 1 ∧
        towerIndex L N (m + j) m x ν = c.site ν + (i : ZMod (towerSize L N m)) ∧
        ((L ^ j : ℕ) : ℤ) * i ≤ (Pi.single c.dir ((L ^ j : ℕ) : ℤ) : ι → ℤ) ν := by
      rcases hx with hx | hx
      · exact ⟨0, by omega, by rw [hx]; simp, by
          by_cases hν : ν = c.dir
          · subst hν; simp
          · simp [Pi.single_eq_of_ne hν]⟩
      · by_cases hν : ν = c.dir
        · subst hν
          exact ⟨1, le_rfl, by rw [hx]; simp, by simp⟩
        · exact ⟨0, by omega, by rw [hx]; simp [Pi.single_eq_of_ne hν], by
            simp [Pi.single_eq_of_ne hν]⟩
    have hq : (x ν).val / L ^ j = ((c.site ν).val + i) % towerSize L N m := by
      have h' := congrArg ZMod.val hix
      rw [hval, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (show i < towerSize L N m by
        omega)] at h'
      exact h'
    have h := emod_mem_of_div_eq hKBM hB hM (ZMod.val_lt (x ν)) (ZMod.val_lt (c.site ν)) hi1 hq
    have hj0 : (0 : ℤ) ≤ ((L ^ j : ℕ) : ℤ) * i := by positivity
    simp only [D]
    exact ⟨by omega, by omega⟩
  have hhigh : ∀ ν, blockBoxHigh (L ^ j) c.site c.dir (L ^ j) ν =
      blockBoxLow (L ^ j) c.site ν + (((L ^ j : ℕ) : ℤ) - 1) +
        (Pi.single c.dir ((L ^ j : ℕ) : ℤ) : ι → ℤ) ν := by
    intro ν
    simp only [blockBoxHigh, blockBoxLow, blockCentreLift]
    have : (L ^ j / 2 : ℕ) ≤ L ^ j := Nat.div_le_self _ 2
    push_cast
    ring
  have hmem : ∀ x : ι → ZMod (towerSize L N (m + j)), (towerIndex L N (m + j) m x = c.site ∨
      towerIndex L N (m + j) m x = c.site + Pi.single c.dir 1) →
        blockBoxLow (L ^ j) c.site + D x ∈
          integerBox (blockBoxLow (L ^ j) c.site) (blockBoxHigh (L ^ j) c.site c.dir (L ^ j)) := by
    intro x hx ν
    have h := hbox x hx ν
    rw [Pi.add_apply, hhigh]
    constructor <;> omega
  have hcast : ∀ x : ι → ZMod (towerSize L N (m + j)),
      ZMod.torusCast (towerSize L N (m + j)) (blockBoxLow (L ^ j) c.site + D x) = x :=
    fun x ↦ funext fun ν ↦ by
      simp only [D]
      rw [ZMod.torusCast_apply, Pi.add_apply, hlow, Int.cast_add, ZMod.intCast_mod]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
  have hD : D (l.site + Pi.single l.dir 1) = D l.site + Pi.single l.dir 1 := funext fun ν ↦ by
    set v := (l.site ν).val
    set P : ℤ := ((L ^ j : ℕ) : ℤ) * (c.site ν).val
    set δ : ℤ := (Pi.single l.dir (1 : ℤ) : ι → ℤ) ν
    have hδ : δ = 0 ∨ δ = 1 := by
      by_cases hν : ν = l.dir
      · subst hν; simp [δ]
      · simp [δ, Pi.single_eq_of_ne hν]
    have hval' : (((l.site + Pi.single l.dir 1 : ι → ZMod (towerSize L N (m + j))) ν).val : ℤ) =
        ((v : ℤ) + δ) % (towerSize L N (m + j) : ℕ) := by
      have e : (l.site + Pi.single l.dir 1 : ι → ZMod (towerSize L N (m + j))) ν =
          (((v : ℤ) + δ : ℤ) : ZMod (towerSize L N (m + j))) := by
        have hδc : ((δ : ℤ) : ZMod (towerSize L N (m + j))) =
            (Pi.single l.dir (1 : ZMod (towerSize L N (m + j))) : ι → _) ν := by
          by_cases hν : ν = l.dir
          · subst hν; simp [δ]
          · simp [δ, Pi.single_eq_of_ne hν]
        rw [Int.cast_add, hδc, Int.cast_natCast, ZMod.natCast_zmod_val, Pi.add_apply]
      rw [e, ZMod.val_intCast]
    have hb := hbox l.site h₁ ν
    have hsingle : (Pi.single c.dir ((L ^ j : ℕ) : ℤ) : ι → ℤ) ν ≤ ((L ^ j : ℕ) : ℤ) := by
      by_cases hν : ν = c.dir
      · subst hν; simp
      · simp [Pi.single_eq_of_ne hν]
    change ((((l.site + Pi.single l.dir 1 : ι → ZMod (towerSize L N (m + j))) ν).val : ℤ) - P) %
      (towerSize L N (m + j) : ℕ) = (v - P) % (towerSize L N (m + j) : ℕ) + δ
    rw [hval']
    have key : ((v + δ) % (towerSize L N (m + j) : ℕ) - P) % (towerSize L N (m + j) : ℕ) =
        ((v - P) % (towerSize L N (m + j) : ℕ) + δ) % (towerSize L N (m + j) : ℕ) := by
      change Int.ModEq _ _ _
      calc (v + δ) % (towerSize L N (m + j) : ℕ) - P ≡ v + δ - P
            [ZMOD (towerSize L N (m + j) : ℕ)] := (Int.mod_modEq _ _).sub_right _
        _ = (v - P) + δ := by ring
        _ ≡ (v - P) % (towerSize L N (m + j) : ℕ) + δ [ZMOD (towerSize L N (m + j) : ℕ)] :=
            ((Int.mod_modEq _ _).symm).add_right _
    have hb' : (0 : ℤ) ≤ (v - P) % (towerSize L N (m + j) : ℕ) ∧
        (v - P) % (towerSize L N (m + j) : ℕ) <
          ((L ^ j : ℕ) : ℤ) + (Pi.single c.dir ((L ^ j : ℕ) : ℤ) : ι → ℤ) ν := hb
    rw [key, Int.emod_eq_of_lt (by omega) (by omega)]
  refine ⟨blockBoxLow (L ^ j) c.site + D l.site, hmem _ h₁, ?_, hcast _⟩
  rw [add_assoc, ← hD]
  convert hmem _ h₂ using 2

end Lift

/-! ### The comb frame -/

section Frame

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- **The comb frame on the finest level of a double-block tower** (Lemma I-10-51, (I-10-52), at
`s = 2 L^j - 1`; three directions, `N ≥ 3`): for a unitary field `W` on the finest level `m + j`
whose plaquettes in the box of the pair of blocks `B^j(c₋) ∪ B^j(c₊)` are within `ϖ` of `1`, the
comb gauge from the centre of `B^j(c₋)` gives `|W^h(l) - 1| ≤ 4 L^j ϖ` on every bond `l` of the
determining links `𝖣_j(c)`. -/
theorem norm_gaugeTransform_combGauge_sub_one_le_of_mem_determiningLinks (hN : 3 ≤ N)
    (hd : Fintype.card ι = 3) {A : Type*} [CStarAlgebra A] {m j : ℕ}
    {W : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → unitary A} {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι}
    (hW : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ j) c.site)
        (blockBoxHigh (L ^ j) c.site c.dir (L ^ j)) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (L ^ j) c.site) (blockBoxHigh (L ^ j) c.site c.dir (L ^ j)) →
        ‖((plaquetteHolonomy (Pi.single · 1) W
          ⟨ZMod.torusCast (towerSize L N (m + j)) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary A) : A) - 1‖ ≤ ϖ)
    {l : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι}
    (hl : l ∈ determiningLinks L N m j c) :
    ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (combGauge Finset.univ.toList
          (ZMod.torusCast (towerSize L N (m + j)) (blockCentreLift (L ^ j) c.site)) W) W l :
            unitary A) : A) - 1‖ ≤ 4 * (L : ℝ) ^ j * ϖ := by
  classical
  obtain ⟨p, hp, hp', hcast⟩ := exists_lift_of_mem_determiningLinks hN hl
  have hB : 0 < L ^ j := pow_pos (NeZero.pos L) j
  have hKBM : towerSize L N (m + j) = L ^ j * towerSize L N m := by
    rw [towerSize_eq, towerSize_eq, pow_add]
    ring
  have hM : 3 ≤ towerSize L N m := by
    rw [towerSize_eq]
    exact hN.trans (Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
  have hKB : ((towerSize L N (m + j) : ℕ) : ℤ) ≥ 3 * ((L ^ j : ℕ) : ℤ) := by
    have h3 : ((L ^ j * 3 : ℕ) : ℤ) ≤ ((L ^ j * towerSize L N m : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left (L ^ j) hM
    rw [hKBM]
    push_cast at h3 ⊢
    linarith
  have hB1' : (1 : ℤ) ≤ ((L ^ j : ℕ) : ℤ) := by exact_mod_cast hB
  have hhalf : 2 * ((L ^ j / 2 : ℕ) : ℤ) ≤ ((L ^ j : ℕ) : ℤ) ∧
      ((L ^ j : ℕ) : ℤ) ≤ 2 * ((L ^ j / 2 : ℕ) : ℤ) + 1 := by
    constructor <;> omega
  have hlowc : ∀ ν, blockCentreLift (L ^ j) c.site ν =
      blockBoxLow (L ^ j) c.site ν + ((L ^ j / 2 : ℕ) : ℤ) := by
    intro ν
    simp only [blockBoxLow]
    ring
  have hhigh : ∀ ν, blockBoxHigh (L ^ j) c.site c.dir (L ^ j) ν =
      blockCentreLift (L ^ j) c.site ν + (((L ^ j : ℕ) : ℤ) - ((L ^ j / 2 : ℕ) : ℤ) - 1) +
        (Pi.single c.dir ((L ^ j : ℕ) : ℤ) : ι → ℤ) ν := by
    intro ν
    simp only [blockBoxHigh]
  have hsingle : ∀ ν, (0 : ℤ) ≤ (Pi.single c.dir ((L ^ j : ℕ) : ℤ) : ι → ℤ) ν ∧
      (Pi.single c.dir ((L ^ j : ℕ) : ℤ) : ι → ℤ) ν ≤ ((L ^ j : ℕ) : ℤ) := by
    intro ν
    by_cases hν : ν = c.dir
    · subst hν; simp
    · simp [Pi.single_eq_of_ne hν]
  have hy : blockCentreLift (L ^ j) c.site ∈
      integerBox (blockBoxLow (L ^ j) c.site) (blockBoxHigh (L ^ j) c.site c.dir (L ^ j)) := by
    intro ν
    have := hsingle ν
    rw [hhigh, hlowc]
    constructor <;> omega
  have hK : ∀ ν, 2 * (blockBoxHigh (L ^ j) c.site c.dir (L ^ j) ν -
      blockCentreLift (L ^ j) c.site ν) < (towerSize L N (m + j) : ℕ) ∧
      2 * (blockCentreLift (L ^ j) c.site ν - blockBoxLow (L ^ j) c.site ν) <
        (towerSize L N (m + j) : ℕ) := by
    intro ν
    have := hsingle ν
    rw [hhigh, hlowc]
    constructor <;> omega
  have hs : ∀ ν, blockBoxHigh (L ^ j) c.site c.dir (L ^ j) ν - blockBoxLow (L ^ j) c.site ν ≤
      ((2 * L ^ j : ℕ) : ℤ) := by
    intro ν
    have := hsingle ν
    rw [hhigh, hlowc]
    omega
  have hl' : l = ⟨ZMod.torusCast (towerSize L N (m + j)) p, l.dir⟩ := by
    rw [hcast]
  rw [hl']
  refine (norm_gaugeTransform_combGauge_sub_one_le_min hd (Finset.nodup_toList _)
    (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) hϖ hW hs hy hK hp hp').trans ?_
  have hmin : ((min (2 * (2 * L ^ j)) (∑ μ, (p μ - blockCentreLift (L ^ j) c.site μ).natAbs) :
      ℕ) : ℝ) ≤ 4 * (L : ℝ) ^ j := by
    have h1 : min (2 * (2 * L ^ j)) (∑ μ, (p μ - blockCentreLift (L ^ j) c.site μ).natAbs) ≤
        4 * L ^ j := (min_le_left _ _).trans (by omega)
    exact_mod_cast h1
  exact mul_le_mul_of_nonneg_right hmin hϖ

end Frame

end LatticeGauge.LargeField
