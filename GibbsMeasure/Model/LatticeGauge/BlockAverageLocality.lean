/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.AbsoluteContinuity

/-!
# Locality of the block average

The double-contour block average (0.4) of T. Bałaban, CMP 109 (1987), on the coarse link `c` of
the torus `(ℤ/N)^ι` reads the fine field only on the links of its loops: the straight path of
`L` steps from the centre `y` of the block of `c.site` along `c.dir`, and the loops
`Γ · (L steps) · Γ′⁻¹ · (L steps)⁻¹` through the offsets `n` of the block (`blockAverageLinks`).

* **Locality** (`torusSpecialUnitaryBlockAverageMap_congr`): two `SU(n)` fields agreeing on
  `blockAverageLinks L N c` have the same block average on `c`.
* **The links read lie next to the block** (`blockIndex_touch_of_mem_blockAverageLinks`): every
  link read on `c` starts in a block whose index differs from `c.site` by `-1`, `0` or `1` in
  every direction. The sites read are `y + v` with `v` in the box of the offsets shifted by at
  most `L` along `c.dir` (`exists_offset_of_mem_blockAverageLinks`), and a site at such an
  offset from a centre lies in a neighbouring block (`blockIndex_torusBlockCenter_add_sub`).
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {L N : ℕ}

variable (L N) in
/-- **The fine links read by the block average** on the coarse link `c`: the links of the
straight path of `L` steps from the centre of the block of `c.site` along `c.dir`, and the links
of the double-contour loops through the offsets of the block. -/
def blockAverageLinks (c : LatticeLink (ι → ZMod N) ι) :
    Set (LatticeLink (ι → ZMod (L * N)) ι) :=
  {l | l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L N c.site)
      (List.replicate L (c.dir, true)) ∨
    ∃ m ∈ blockOffsets L, ∃ Γ ∈ contourFamily m, ∃ Γ' ∈ contourFamily m,
      l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L N c.site) (blockLoopWord L c.dir Γ Γ')}

/-- **Locality of the block average**: two `SU(n)` fields agreeing on the links read on `c` have
the same block average on `c`. -/
theorem torusSpecialUnitaryBlockAverageMap_congr
    {U U' : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    {c : LatticeLink (ι → ZMod N) ι} (h : ∀ l ∈ blockAverageLinks L N c, U l = U' l) :
    torusSpecialUnitaryBlockAverageMap L N U c = torusSpecialUnitaryBlockAverageMap L N U' c := by
  have hgen : torusSpecialUnitaryBlockGenerator L N U c =
      torusSpecialUnitaryBlockGenerator L N U' c := by
    refine Subtype.ext ?_
    simp only [coe_torusSpecialUnitaryBlockGenerator, blockAverageGenerator]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun Γ' hΓ' ↦ ?_
    rw [pathHolonomy_congr fun l hl ↦ congrArg Matrix.specialUnitaryGroup.toUnitary
      (h l (Or.inr ⟨m, hm, Γ, hΓ, Γ', hΓ', hl⟩))]
  unfold torusSpecialUnitaryBlockAverageMap
  rw [hgen, pathHolonomy_congr fun l hl ↦ h l (Or.inl hl)]

/-! ### The links read lie next to the block -/

variable [NeZero L] [NeZero N]

omit [Fintype ι] [DecidableEq ι] [NeZero L] in
/-- **The centre map shifts by whole blocks**: moving the block `z` by `t` moves its centre by
`L t`. -/
theorem torusBlockCenter_add_intCast (z : ι → ZMod N) (t : ι → ℤ) :
    torusBlockCenter L N (z + fun ν ↦ (t ν : ZMod N)) =
      torusBlockCenter L N z + fun ν ↦ ((L * t ν : ℤ) : ZMod (L * N)) := by
  funext ν
  simp only [torusBlockCenter, Pi.add_apply]
  have hz : z ν + (t ν : ZMod N) = ((((z ν).val : ℤ) + t ν : ℤ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hval : ((z ν + (t ν : ZMod N)).val : ℤ) = ((z ν).val + t ν) % N := by
    rw [hz, ZMod.val_intCast]
  have hN : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
  rw [← sub_eq_zero]
  have e : ((L * (z ν + (t ν : ZMod N)).val + L / 2 : ℕ) : ZMod (L * N)) -
      (((L * (z ν).val + L / 2 : ℕ) : ZMod (L * N)) + ((L * t ν : ℤ) : ZMod (L * N))) =
      ((L * (((z ν).val + t ν) % N - ((z ν).val + t ν)) : ℤ) : ZMod (L * N)) := by
    push_cast
    rw [← hval]
    push_cast
    ring
  rw [e, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hmod : ((z ν).val + t ν) % N - ((z ν).val + t ν) = -(N * (((z ν).val + t ν) / N)) := by
    have := Int.emod_add_ediv_mul ((z ν).val + t ν) N
    linear_combination this
  rw [hmod]
  exact ⟨-(((z ν).val + t ν) / N), by push_cast; ring⟩

omit [Fintype ι] [DecidableEq ι] in
/-- **A site at a bounded offset from a centre lies in a neighbouring block**: if
`-⌊L/2⌋ - L ≤ v ν < 2L - ⌊L/2⌋` in every direction, the block of `y + v`, `y` the centre of the
block `z`, differs from `z` by `-1`, `0` or `1` in every direction. -/
theorem blockIndex_torusBlockCenter_add_sub (z : ι → ZMod N) {v : ι → ℤ}
    (hv : ∀ ν, -((L / 2 : ℕ) : ℤ) - L ≤ v ν ∧ v ν < 2 * L - (L / 2 : ℕ)) (ν : ι) :
    torusBlockIndex L N (torusBlockCenter L N z + fun κ ↦ (v κ : ZMod (L * N))) ν - z ν = -1 ∨
      torusBlockIndex L N (torusBlockCenter L N z + fun κ ↦ (v κ : ZMod (L * N))) ν - z ν = 0 ∨
      torusBlockIndex L N (torusBlockCenter L N z + fun κ ↦ (v κ : ZMod (L * N))) ν - z ν = 1 := by
  -- split `v = m + L t` with `m` an offset of the block and `t ∈ {-1, 0, 1}`
  set t : ι → ℤ := fun κ ↦ if v κ < -((L / 2 : ℕ) : ℤ) then -1
    else if v κ < L - (L / 2 : ℕ) then 0 else 1 with ht
  set m : ι → ℤ := fun κ ↦ v κ - L * t κ with hm
  have hmr : ∀ κ, -((L / 2 : ℕ) : ℤ) ≤ m κ ∧ m κ < L - (L / 2 : ℕ) := by
    intro κ
    obtain ⟨h₁, h₂⟩ := hv κ
    simp only [hm, ht]
    split_ifs <;> constructor <;> push_cast <;> omega
  have hsplit : (torusBlockCenter L N z + fun κ ↦ (v κ : ZMod (L * N))) =
      torusBlockCenter L N (z + fun κ ↦ (t κ : ZMod N)) + fun κ ↦ (m κ : ZMod (L * N)) := by
    rw [torusBlockCenter_add_intCast]
    funext κ
    simp only [Pi.add_apply, hm]
    push_cast
    ring
  rw [hsplit, (torusBlockIndex_torusBlockOffset_torusBlockCenter_add _ hmr).1]
  simp only [Pi.add_apply, add_sub_cancel_left, ht]
  split_ifs <;> simp

omit [NeZero N] in
/-- **The sites read by the block average** are `y + v`, `y` the centre of the block of
`c.site`, with `-⌊L/2⌋ ≤ v ν < 2L - ⌊L/2⌋` in every direction. -/
theorem exists_offset_of_mem_blockAverageLinks {c : LatticeLink (ι → ZMod N) ι}
    {l : LatticeLink (ι → ZMod (L * N)) ι} (hl : l ∈ blockAverageLinks L N c) :
    ∃ v : ι → ℤ, (∀ ν, -((L / 2 : ℕ) : ℤ) ≤ v ν ∧ v ν < 2 * L - (L / 2 : ℕ)) ∧
      l.site = torusBlockCenter L N c.site + fun κ ↦ (v κ : ZMod (L * N)) := by
  have hL := NeZero.pos L
  simp only [blockAverageLinks, Set.mem_ofPred_eq] at hl
  generalize torusBlockCenter L N c.site = y at hl ⊢
  generalize c.dir = μ at hl
  -- the straight path of `L` steps from a point `x` along `μ`
  have hstraight (x : ι → ZMod (L * N)) (w : ι → ℤ)
      (hw : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ w ν ∧ w ν + (if ν = μ then (L : ℤ) - 1 else 0) <
        2 * L - (L / 2 : ℕ))
      (hx : x = y + fun κ ↦ (w κ : ZMod (L * N)))
      (hlx : l ∈ pathLinks (Pi.single · 1) x (List.replicate L (μ, true))) :
      ∃ v : ι → ℤ, (∀ ν, -((L / 2 : ℕ) : ℤ) ≤ v ν ∧ v ν < 2 * L - (L / 2 : ℕ)) ∧
        l.site = y + fun κ ↦ (v κ : ZMod (L * N)) := by
    obtain ⟨i, hi, rfl⟩ := mem_pathLinks_replicate_true.1 hlx
    refine ⟨fun κ ↦ w κ + if κ = μ then (i : ℤ) else 0, fun ν ↦ ?_, ?_⟩
    · dsimp only
      obtain ⟨h₁, h₂⟩ := hw ν
      by_cases hν : ν = μ
      · rw [ite_eq_left hν] at h₂ ⊢; constructor <;> omega
      · rw [ite_eq_right hν] at h₂ ⊢; constructor <;> omega
    · funext κ
      simp only [hx, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
      by_cases hκ : κ = μ
      · subst hκ; simp [add_assoc]
      · simp [hκ]
  -- the contours from a point `x`
  have hcontour (x : ι → ZMod (L * N)) (w : ι → ℤ) {m : ι → ℤ} (hm : m ∈ blockOffsets L)
      {Γ : List (ι × Bool)} (hΓ : Γ ∈ contourFamily m)
      (hw : ∀ ν, 0 ≤ w ν ∧ w ν ≤ if ν = μ then (L : ℤ) else 0)
      (hx : x = y + fun κ ↦ (w κ : ZMod (L * N))) (hlx : l ∈ pathLinks (Pi.single · 1) x Γ) :
      ∃ v : ι → ℤ, (∀ ν, -((L / 2 : ℕ) : ℤ) ≤ v ν ∧ v ν < 2 * L - (L / 2 : ℕ)) ∧
        l.site = y + fun κ ↦ (v κ : ZMod (L * N)) := by
    obtain ⟨q, hq, -, hsite⟩ := exists_eq_of_mem_pathLinks_of_mem_contourFamily hΓ hlx
    rw [sum_zsmul_single_one] at hsite
    refine ⟨fun κ ↦ w κ + q κ, fun ν ↦ ?_, ?_⟩
    · dsimp only
      have hmν := (mem_blockOffsets.1 hm) ν
      obtain ⟨h₁, h₂⟩ := hq ν
      obtain ⟨h₃, h₄⟩ := hw ν
      have hL4 : (if ν = μ then (L : ℤ) else 0) ≤ L := by split_ifs <;> omega
      constructor
      · have := min_le_left 0 (m ν); have := min_le_right 0 (m ν); omega
      · have := le_max_left 0 (m ν); have := le_max_right 0 (m ν)
        have hmax : max 0 (m ν) < L - (L / 2 : ℕ) := max_lt (by omega) hmν.2
        omega
    · rw [hsite, hx]
      funext κ
      simp only [Pi.add_apply]
      push_cast
      ring
  have h0 : y = y + fun κ ↦ ((0 : ℤ) : ZMod (L * N)) := by funext κ; simp
  rcases hl with hl | ⟨m, hm, Γ, hΓ, Γ', hΓ', hl⟩
  · exact hstraight y 0 (fun ν ↦ by
      simp only [Pi.zero_apply, zero_add]; split_ifs <;> constructor <;> omega) h0 hl
  · have hmcast : (fun κ ↦ ((m κ : ℤ) : ZMod (L * N))) = ∑ κ, m κ • Pi.single κ 1 :=
      (sum_zsmul_single_one m).symm
    have hend₁ : pathEnd (Pi.single · 1) y Γ = y + fun κ ↦ ((m κ : ℤ) : ZMod (L * N)) := by
      rw [pathEnd_of_mem_contourFamily hΓ, hmcast]
    have hLμ : (L • Pi.single μ (1 : ZMod (L * N)) : ι → ZMod (L * N)) =
        fun κ ↦ (((if κ = μ then (L : ℤ) else 0) : ℤ) : ZMod (L * N)) := by
      funext κ
      simp only [Pi.smul_apply, Pi.single_apply]
      split_ifs <;> simp
    have hend₂ : pathEnd (Pi.single · 1) y (Γ ++ List.replicate L (μ, true)) =
        pathEnd (Pi.single · 1) (y + L • Pi.single μ 1) Γ' := by
      rw [pathEnd_append, hend₁, pathEnd_replicate, pathEnd_of_mem_contourFamily hΓ', ← hmcast]
      abel
    have hend₃ : pathEnd (Pi.single · 1) y
        (Γ ++ List.replicate L (μ, true) ++ FreeGroup.invRev Γ') = y + L • Pi.single μ 1 := by
      rw [pathEnd_append, hend₂, pathEnd_invRev]
    have hrev₁ := pathLinks_invRev (e := (Pi.single · (1 : ZMod (L * N)))) y
      (List.replicate L (μ, true))
    rw [pathEnd_replicate] at hrev₁
    have hrev₂ := pathLinks_invRev (e := (Pi.single · (1 : ZMod (L * N))))
      (y + L • Pi.single μ 1) Γ'
    rw [← hend₂] at hrev₂
    simp only [blockLoopWord, pathLinks_append, List.mem_append] at hl
    rw [hend₃, hrev₁, hrev₂, hend₁] at hl
    rcases hl with ((hl | hl) | hl) | hl
    · exact hcontour y 0 hm hΓ (fun ν ↦ by split_ifs <;> simp) h0 hl
    · refine hstraight _ m (fun ν ↦ ?_) rfl hl
      have hmν := (mem_blockOffsets.1 hm) ν
      split_ifs <;> constructor <;> omega
    · rw [List.mem_reverse] at hl
      exact hcontour _ (fun κ ↦ if κ = μ then (L : ℤ) else 0) hm hΓ'
        (fun ν ↦ by split_ifs <;> simp) (by rw [hLμ]) hl
    · rw [List.mem_reverse] at hl
      exact hstraight y 0 (fun ν ↦ by
      simp only [Pi.zero_apply, zero_add]; split_ifs <;> constructor <;> omega) h0 hl

/-- **The links read by the block average start next to the block**: for every link `l` read on
`c`, the block of `l.site` differs from `c.site` by `-1`, `0` or `1` in every direction. -/
theorem blockIndex_touch_of_mem_blockAverageLinks {c : LatticeLink (ι → ZMod N) ι}
    {l : LatticeLink (ι → ZMod (L * N)) ι} (hl : l ∈ blockAverageLinks L N c) (ν : ι) :
    torusBlockIndex L N l.site ν - c.site ν = -1 ∨ torusBlockIndex L N l.site ν - c.site ν = 0 ∨
      torusBlockIndex L N l.site ν - c.site ν = 1 := by
  obtain ⟨v, hv, hsite⟩ := exists_offset_of_mem_blockAverageLinks hl
  rw [hsite]
  exact blockIndex_torusBlockCenter_add_sub c.site
    (fun κ ↦ ⟨by have := (hv κ).1; omega, (hv κ).2⟩) ν

end LatticeGauge
