/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineCoercive
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineCoarseForm

/-!
# The central links of one straight-line block step

On the torus `(ℤ/L N)^ι` blocked to `(ℤ/N)^ι` with blocks of odd side `L`, the central link of the
face of a coarse link `c = (z, μ)` (`centralLink`) is the link along `μ` from the last site
`c(z) + ⌊L/2⌋ e_μ` of the block `z`, on the line joining the centres of `z` and `z + e_μ`.

* `eq_and_eq_of_torusBlockCenter_add_eq`: the block chart `(z, m) ↦ c(z) + m` is injective on
  the box; `mem_blockOffsets_iff_of_odd`: for odd `L` the box is `|m_ν| ≤ ⌊L/2⌋`.
* `centralLink_injective`: distinct coarse links have distinct central links.
* `torusLineAverage_single_centralLink`: the straight-line average sees a central link only on
  its own coarse link, `Q δ_{b_c} = L^{1-d} δ_c`, so the central links can be eliminated from the
  constraint `Q Z = 0` one face at a time.
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

section Geometry

/-- **The block chart is injective**: `c(z) + m = c(z') + m'` with `m, m'` in the box forces
`z = z'` and `m = m'`. -/
theorem eq_and_eq_of_torusBlockCenter_add_eq {z z' : ι → ZMod N} {m m' : ι → ℤ}
    (hm : m ∈ blockOffsets L) (hm' : m' ∈ blockOffsets L)
    (h : torusBlockCenter L N z + (fun ν ↦ (m ν : ZMod (L * N))) =
      torusBlockCenter L N z' + fun ν ↦ (m' ν : ZMod (L * N))) :
    z = z' ∧ m = m' := by
  have h1 := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) z
    (mem_blockOffsets.1 hm)
  have h2 := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) z'
    (mem_blockOffsets.1 hm')
  rw [h] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

omit [NeZero L] [NeZero N] in
/-- For odd `L`, `m ∈ blockOffsets L` iff `|m_ν| ≤ ⌊L/2⌋` for all `ν`. -/
theorem mem_blockOffsets_iff_of_odd (hL : Odd L) {m : ι → ℤ} :
    m ∈ blockOffsets L ↔ ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ m ν ∧ m ν ≤ (L / 2 : ℕ) := by
  obtain ⟨h, rfl⟩ := hL
  rw [mem_blockOffsets]
  refine forall_congr' fun ν ↦ ?_
  have : (2 * h + 1) / 2 = h := by omega
  rw [this]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

omit [NeZero L] [NeZero N] in
theorem single_mem_blockOffsets (hL : Odd L) (μ : ι) {t : ℤ}
    (ht : -((L / 2 : ℕ) : ℤ) ≤ t ∧ t ≤ (L / 2 : ℕ)) :
    (Pi.single μ t : ι → ℤ) ∈ blockOffsets L := by
  rw [mem_blockOffsets_iff_of_odd hL]
  intro ν
  by_cases hν : ν = μ
  · subst hν; simpa using ht
  · simp only [Pi.single_eq_of_ne hν]
    constructor <;> omega

variable (L N) in
/-- **The central link of the face of a coarse link** `c = (z, μ)`: the link along `μ` from the
last site `c(z) + ⌊L/2⌋ e_μ` of the block `z`, on the line joining the centres of `z` and
`z + e_μ`. -/
def centralLink (c : LatticeLink (ι → ZMod N) ι) : LatticeLink (ι → ZMod (L * N)) ι :=
  ⟨torusBlockCenter L N c.site +
    fun ν ↦ ((Pi.single c.dir ((L / 2 : ℕ) : ℤ) : ι → ℤ) ν : ZMod (L * N)), c.dir⟩

omit [Fintype ι] in
theorem centralLink_injective [Finite ι] (hL : Odd L) :
    Injective (centralLink (ι := ι) L N) := by
  have := Fintype.ofFinite ι
  intro c c' h
  have hd : c.dir = c'.dir := by
    have := congrArg LatticeLink.dir h
    exact this
  have hs := congrArg LatticeLink.site h
  simp only [centralLink] at hs
  rw [hd] at hs
  have hmem := single_mem_blockOffsets (ι := ι) hL c'.dir (t := ((L / 2 : ℕ) : ℤ))
    ⟨by omega, le_rfl⟩
  exact LatticeLink.ext (eq_and_eq_of_torusBlockCenter_add_eq hmem hmem hs).1 hd

/-- **The straight-line average of a central link**: `Q δ_{b_c} = L^{1-d} δ_c`. -/
theorem torusLineAverage_single_centralLink (hL : Odd L) (c c' : LatticeLink (ι → ZMod N) ι) :
    torusLineAverage L N (Pi.single (centralLink L N c) 1) c' =
      if c' = c then ((L : ℝ) ^ Fintype.card ι)⁻¹ * L else 0 := by
  rw [torusLineAverage_apply]
  simp only [pathSum_replicate, sum_zsmul_single_one, ← mul_sum]
  have hterm : ∀ r ∈ blockOffsets (ι := ι) L, ∀ j ∈ range L,
      (Pi.single (centralLink L N c) (1 : ℝ) : LatticeLink (ι → ZMod (L * N)) ι → ℝ)
        ⟨torusBlockCenter L N c'.site + (fun ν ↦ (r ν : ZMod (L * N))) + j • Pi.single c'.dir 1,
          c'.dir⟩ =
        if c' = c ∧ r = Pi.single c.dir (((L / 2 : ℕ) : ℤ) - j) then 1 else 0 := by
    intro r hr j hj
    have hjL : j < L := mem_range.1 hj
    obtain ⟨k, hk⟩ := hL
    have hh' : L / 2 = k := by omega
    have hmem : (Pi.single c.dir (((L / 2 : ℕ) : ℤ) - j) : ι → ℤ) ∈ blockOffsets L :=
      single_mem_blockOffsets ⟨k, hk⟩ c.dir ⟨by omega, by omega⟩
    rw [Pi.single_apply]
    by_cases hdir : c'.dir = c.dir
    · have hv : (fun ν ↦ ((Pi.single c.dir (((L / 2 : ℕ) : ℤ) - j) : ι → ℤ) ν : ZMod (L * N))) =
          (fun ν ↦ ((Pi.single c.dir ((L / 2 : ℕ) : ℤ) : ι → ℤ) ν : ZMod (L * N))) -
            j • Pi.single c.dir 1 := by
        funext ν
        by_cases hν : ν = c.dir
        · subst hν
          simp only [Pi.single_eq_same, Pi.sub_apply, Pi.smul_apply]
          simp only [nsmul_eq_mul, mul_one]
          push_cast
          ring
        · simp only [Pi.single_eq_of_ne hν, Pi.sub_apply, Pi.smul_apply, smul_zero,
            Int.cast_zero, sub_zero]
      have hsite : torusBlockCenter L N c'.site + (fun ν ↦ (r ν : ZMod (L * N))) +
          j • Pi.single c'.dir 1 = (centralLink L N c).site ↔
          torusBlockCenter L N c'.site + (fun ν ↦ (r ν : ZMod (L * N))) =
            torusBlockCenter L N c.site +
              fun ν ↦ ((Pi.single c.dir (((L / 2 : ℕ) : ℤ) - j) : ι → ℤ) ν :
                ZMod (L * N)) := by
        rw [hv, ← add_sub_assoc, eq_sub_iff_add_eq, hdir]
        rfl
      have hiff : (⟨torusBlockCenter L N c'.site + (fun ν ↦ (r ν : ZMod (L * N))) +
          j • Pi.single c'.dir 1, c'.dir⟩ : LatticeLink (ι → ZMod (L * N)) ι) =
          centralLink L N c ↔ c' = c ∧ r = Pi.single c.dir (((L / 2 : ℕ) : ℤ) - j) := by
        rw [LatticeLink.ext_iff, hsite]
        constructor
        · rintro ⟨e, -⟩
          obtain ⟨h1, h2⟩ := eq_and_eq_of_torusBlockCenter_add_eq hr hmem e
          exact ⟨LatticeLink.ext h1 hdir, h2⟩
        · rintro ⟨hc, hr'⟩
          subst hc
          exact ⟨by rw [hr'], rfl⟩
      simp only [hiff]
    · have hne : ¬ (c' = c ∧ r = Pi.single c.dir (((L / 2 : ℕ) : ℤ) - j)) :=
        fun e ↦ hdir (e.1 ▸ rfl)
      have hne' : (⟨torusBlockCenter L N c'.site + (fun ν ↦ (r ν : ZMod (L * N))) +
          j • Pi.single c'.dir 1, c'.dir⟩ : LatticeLink (ι → ZMod (L * N)) ι) ≠
          centralLink L N c := fun e ↦ by
        have := congrArg LatticeLink.dir e
        exact hdir this
      rw [ite_eq_right_iff.2 fun h ↦ (hne' h).elim, ite_eq_right_iff.2 fun h ↦ (hne h).elim]
  rw [sum_congr rfl fun r hr ↦ sum_congr rfl fun j hj ↦ hterm r hr j hj]
  by_cases hc : c' = c
  · subst hc
    simp only [true_and, ↓reduceIte]
    rw [sum_comm]
    have hj : ∀ j ∈ range L, ∑ r ∈ blockOffsets (ι := ι) L,
        (if r = Pi.single c'.dir (((L / 2 : ℕ) : ℤ) - j) then (1 : ℝ) else 0) = 1 := fun j hj ↦ by
      have hjL : j < L := mem_range.1 hj
      obtain ⟨k, hk⟩ := hL
      have hh' : L / 2 = k := by omega
      rw [sum_ite_eq']
      exact ite_eq_left_iff.2 fun h ↦
        absurd (single_mem_blockOffsets ⟨k, hk⟩ c'.dir ⟨by omega, by omega⟩) h
    rw [sum_congr rfl hj, sum_const, card_range, nsmul_eq_mul, mul_one]
  · simp [hc]

end Geometry

end LatticeGauge.Abelian
