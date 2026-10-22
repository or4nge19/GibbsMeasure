/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Local

/-!
# Bałaban's right inverse of the linearised block average

T. Bałaban, CMP 109 (1987), p. 267: the right inverse `h` of the linearised block average `Q`
used for the linearising change of variables of §2, `(h B)(b₀(c)) = h(c) B(c)` on the axial bond
`b₀(c)` of every coarse link `c` and `0` on all other links.

**The axial bonds** (`axialBondLink`, `IsAxialBond`). `b₀(c)` is the link of the fine torus along
`c` on the axis of the block of `c₋`, from its last site `centre + topOffset L` into the next block
(the link `constrainedLink` of `SmallFieldStep.lean`). A fine link is an axial bond iff its offset
is `topOffset L` along its direction and `0` along the others (`isAxialBond_axialBondLink`,
`IsAxialBond.eq_axialBondLink`); `c ↦ b₀(c)` is injective (`axialBondLink_injective`).

**The coefficient.** In the abelian block average (`Abelian.torusBlockAverage`) of the field
`δ_{b₀(c)}`: the axial contours stay inside the blocks and carry nothing
(`pathSum_axialBondField_of_mem_contourFamily`); the straight path of `c` carries `+1` and the
`-c` leg of every loop `-1`; the straight path of the loop from the site `centre + n` carries `1`
exactly when `n` lies on the axis along `c` (`pathSum_axialBondField_replicate`), which happens for
`L` of the `L^d` sites (`card_filter_blockOffsets_axis`). So the coefficient of `b₀(c)` in
`(Q δ_{b₀(c)})(c)` is `1 - 1 + L · L^{-d} = L^{1-d}`, and `b₀(c')`, `c' ≠ c`, does not enter
`(Q ·)(c)`: `h(c) = L^{d-1}` (`Abelian.axialBondField`, `Abelian.torusBlockAverage_axialBondField`).

**Fields with values in `A`** (`axialBondFieldC`, in every real coordinate `map_axialBondFieldC`):
`Q (h B) = B` (`linearAverageC_axialBondFieldC`), `(h B)(b₀(c)) = L^{d-1} B(c)`
(`axialBondFieldC_axialBondLink`), `h B = 0` off the axial bonds (`axialBondFieldC_eq_zero`), and
`‖h B‖ ≤ L^{d-1} ‖B‖` in the supremum norms (`norm_axialBondFieldC_le`, `axialBondFieldCLM`,
`norm_axialBondFieldCLM_le`).
-/

@[expose] public section

open Finset

namespace LatticeGauge

/-! ### The axial bonds -/

section Bond

variable {ι : Type*} {L N : ℕ}

variable (L N) in
/-- **The axial bond** `b₀(c)` of a coarse link `c` (CMP 109 p. 266): the link of the fine torus
along `c` on the axis of the block of `c₋`, from its last site `centre + topOffset L` into the next
block. -/
def axialBondLink [DecidableEq ι] (c : LatticeLink (ι → ZMod N) ι) :
    LatticeLink (ι → ZMod (L * N)) ι :=
  ⟨torusBlockCenter L N c.site + Pi.single c.dir ((topOffset L : ℤ) : ZMod (L * N)), c.dir⟩

variable (L N) in
/-- A fine link is **an axial bond** if it leaves its block across the face along its direction
(offset `topOffset L` along it) on the axis of the block (offset `0` along the other
directions). -/
def IsAxialBond (l : LatticeLink (ι → ZMod (L * N)) ι) : Prop :=
  torusBlockOffset L N l.site l.dir = topOffset L ∧
    ∀ ν, ν ≠ l.dir → torusBlockOffset L N l.site ν = 0

variable [DecidableEq ι] [NeZero L] [NeZero N]

theorem topOffset_mem_box : -((L / 2 : ℕ) : ℤ) ≤ topOffset L ∧ topOffset L < L - (L / 2 : ℕ) := by
  have : (L / 2 : ℕ) < L := Nat.div_lt_self (NeZero.pos L) one_lt_two
  simp only [topOffset]
  omega

theorem torusBlockIndex_torusBlockOffset_axialBondLink (c : LatticeLink (ι → ZMod N) ι) :
    torusBlockIndex L N (axialBondLink L N c).site = c.site ∧
      torusBlockOffset L N (axialBondLink L N c).site = Pi.single c.dir (topOffset L) := by
  have hbox : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ (Pi.single c.dir (topOffset L) : ι → ℤ) ν ∧
      (Pi.single c.dir (topOffset L) : ι → ℤ) ν < L - (L / 2 : ℕ) := fun ν ↦ by
    by_cases h : ν = c.dir
    · subst h
      simpa using topOffset_mem_box (L := L)
    · have : (L / 2 : ℕ) < L := Nat.div_lt_self (NeZero.pos L) one_lt_two
      simp only [Pi.single_eq_of_ne h]
      omega
  have h := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) c.site hbox
  have e : (fun ν ↦ ((Pi.single c.dir (topOffset L) : ι → ℤ) ν : ZMod (L * N))) =
      Pi.single c.dir ((topOffset L : ℤ) : ZMod (L * N)) := by
    ext ν
    by_cases hν : ν = c.dir
    · subst hν
      simp
    · simp [Pi.single_eq_of_ne hν]
  rw [e] at h
  exact h

theorem isAxialBond_axialBondLink (c : LatticeLink (ι → ZMod N) ι) :
    IsAxialBond L N (axialBondLink L N c) := by
  obtain ⟨-, h⟩ := torusBlockIndex_torusBlockOffset_axialBondLink (L := L) c
  refine ⟨?_, fun ν hν ↦ ?_⟩
  · rw [h]
    exact Pi.single_eq_same _ _
  · rw [h]
    exact Pi.single_eq_of_ne hν _

/-- **The axial bonds are exactly the links `b₀(c)`**, `c` the coarse link of the block and
direction of the bond. -/
theorem IsAxialBond.eq_axialBondLink {l : LatticeLink (ι → ZMod (L * N)) ι}
    (hl : IsAxialBond L N l) :
    l = axialBondLink L N ⟨torusBlockIndex L N l.site, l.dir⟩ := by
  obtain ⟨x, μ⟩ := l
  obtain ⟨h₁, h₂⟩ := hl
  have hx := torusBlockCenter_torusBlockIndex_add_torusBlockOffset (L := L) (N := N) x
  simp only [axialBondLink]
  congr 1
  conv_lhs => rw [← hx]
  congr 1
  ext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [Pi.single_eq_same]
    exact congrArg _ h₁
  · simp only [Pi.single_eq_of_ne hν]
    rw [h₂ ν hν, Int.cast_zero]

theorem axialBondLink_injective : Function.Injective (axialBondLink (ι := ι) L N) := by
  intro c c' h
  have h₁ := (torusBlockIndex_torusBlockOffset_axialBondLink (L := L) c).1
  have h₂ := (torusBlockIndex_torusBlockOffset_axialBondLink (L := L) c').1
  have hd : c.dir = c'.dir := by
    have := congrArg LatticeLink.dir h
    simpa only [axialBondLink] using this
  rw [h] at h₁
  obtain ⟨z, μ⟩ := c
  obtain ⟨z', μ'⟩ := c'
  simp only at hd h₁ h₂
  rw [h₁] at h₂
  subst h₂ hd
  rfl

end Bond

/-! ### The abelian right inverse -/

namespace Abelian

section Field

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L N : ℕ}

open Classical in
variable (L N) in
/-- **Bałaban's right inverse of the abelian block average** (CMP 109 p. 267): `L^{d-1} B(c)` on
the axial bond `b₀(c)` of every coarse link `c`, `0` on all other links. -/
noncomputable def axialBondField :
    (LatticeLink (ι → ZMod N) ι → ℝ) →ₗ[ℝ] LatticeLink (ι → ZMod (L * N)) ι → ℝ where
  toFun B l := if IsAxialBond L N l then
    (L : ℝ) ^ (Fintype.card ι - 1) * B ⟨torusBlockIndex L N l.site, l.dir⟩ else 0
  map_add' B B' := by
    ext l
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' r B := by
    ext l
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

omit [DecidableEq ι] in
open Classical in
theorem axialBondField_apply (B : LatticeLink (ι → ZMod N) ι → ℝ)
    (l : LatticeLink (ι → ZMod (L * N)) ι) :
    axialBondField L N B l = if IsAxialBond L N l then
      (L : ℝ) ^ (Fintype.card ι - 1) * B ⟨torusBlockIndex L N l.site, l.dir⟩ else 0 :=
  rfl

omit [DecidableEq ι] in
/-- The axial bond field vanishes on the links inside the blocks. -/
theorem axialBondField_eq_zero (B : LatticeLink (ι → ZMod N) ι → ℝ)
    {l : LatticeLink (ι → ZMod (L * N)) ι}
    (hl : torusBlockOffset L N l.site l.dir + 1 < (L : ℤ) - (L / 2 : ℕ)) :
    axialBondField L N B l = 0 := by
  rw [axialBondField_apply, ite_eq_right]
  rintro ⟨h, -⟩
  rw [h, topOffset] at hl
  omega

variable [NeZero L] [NeZero N]

/-- The axial bond field has zero sum along every contour inside a block. -/
theorem pathSum_axialBondField_of_mem_contourFamily (B : LatticeLink (ι → ZMod N) ι → ℝ)
    (z : ι → ZMod N) {n : ι → ℤ} (hn : n ∈ blockOffsets L) {Γ : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily n) :
    pathSum (Pi.single · 1) (axialBondField L N B) (torusBlockCenter L N z) Γ = 0 := by
  obtain ⟨o, ho, ho', rfl⟩ := mem_contourFamily.1 hΓ
  obtain ⟨h₁, h₂⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) z
    (mem_blockOffsets.1 hn)
  have := pathSum_torusAxial_eq_zero ho ho' (A := axialBondField L N B)
    (fun _ _ hl ↦ axialBondField_eq_zero B (torusBlockOffset_site_add_one_lt hl))
    (torusBlockCenter L N z + fun ν ↦ (n ν : ZMod (L * N)))
  rwa [h₁, h₂] at this

open Classical in
/-- The axial bond field has sum `L^{d-1} B (z, μ)` along the straight path of `L` steps along `μ`
from a site `centre + n` of the block `z` on the axis along `μ` (`n ν = 0` for `ν ≠ μ`), and `0`
from the other sites of the block: the path crosses the face once, on the axis exactly when the
site is. -/
theorem pathSum_axialBondField_replicate (B : LatticeLink (ι → ZMod N) ι → ℝ) (z : ι → ZMod N)
    {n : ι → ℤ} (hn : n ∈ blockOffsets L) (μ : ι) :
    pathSum (Pi.single · 1) (axialBondField L N B)
      (torusBlockCenter L N z + fun ν ↦ (n ν : ZMod (L * N))) (List.replicate L (μ, true)) =
      if ∀ ν, ν ≠ μ → n ν = 0 then (L : ℝ) ^ (Fintype.card ι - 1) * B ⟨z, μ⟩ else 0 := by
  have hn' := mem_blockOffsets.1 hn
  set F : ℤ := (L : ℤ) - (L / 2 : ℕ) - 1
  set j₀ : ℕ := (F - n μ).toNat
  have hj₀ : j₀ ∈ range L := by
    have := hn' μ
    simp only [mem_range, j₀, F]
    omega
  have hterm : ∀ j ∈ range L, axialBondField L N B
      ⟨torusBlockCenter L N z + (fun ν ↦ (n ν : ZMod (L * N))) + j • Pi.single μ 1, μ⟩ =
        if j = j₀ then (if ∀ ν, ν ≠ μ → n ν = 0 then
          (L : ℝ) ^ (Fintype.card ι - 1) * B ⟨z, μ⟩ else 0) else 0 := by
    intro j hj
    rw [mem_range] at hj
    have hsite : torusBlockCenter L N z +
        (fun ν ↦ ((n + (j : ℤ) • Pi.single μ 1 : ι → ℤ) ν : ZMod (L * N))) =
        torusBlockCenter L N z + (fun ν ↦ (n ν : ZMod (L * N))) +
          j • (Pi.single μ 1 : ι → ZMod (L * N)) := by
      rw [torusBlockCenter_add_intCast_add_single, Int.cast_natCast, Nat.cast_smul_eq_nsmul]
    rw [axialBondField_apply]
    by_cases hlt : n μ + j < (L : ℤ) - (L / 2 : ℕ)
    · -- the site lies in the block `z`
      have hbox : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ (n + (j : ℤ) • Pi.single μ 1 : ι → ℤ) ν ∧
          (n + (j : ℤ) • Pi.single μ 1 : ι → ℤ) ν < L - (L / 2 : ℕ) := fun ν ↦ by
        by_cases h : ν = μ
        · subst h; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
            mul_one]; have := hn' ν; omega
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero, add_zero]
          exact hn' ν
      obtain ⟨h₁, h₂⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) z hbox
      rw [hsite] at h₁ h₂
      have hcond : IsAxialBond L N ⟨torusBlockCenter L N z + (fun ν ↦ (n ν : ZMod (L * N))) +
          j • Pi.single μ 1, μ⟩ ↔ j = j₀ ∧ ∀ ν, ν ≠ μ → n ν = 0 := by
        unfold IsAxialBond
        dsimp only
        rw [h₂]
        refine and_congr ?_ (forall_congr' fun ν ↦ imp_congr_right fun hν ↦ ?_)
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
            topOffset]
          simp only [j₀, F]
          have := hn' μ
          omega
        · simp [Pi.single_eq_of_ne hν]
      by_cases hb : IsAxialBond L N ⟨torusBlockCenter L N z +
          (fun ν ↦ (n ν : ZMod (L * N))) + j • Pi.single μ 1, μ⟩
      · obtain ⟨hj, hax⟩ := hcond.1 hb
        rw [ite_eq_left hb, ite_eq_left hj, ite_eq_left hax, h₁]
      · rw [ite_eq_right hb]
        by_cases hj : j = j₀
        · rw [ite_eq_left hj, ite_eq_right fun hax ↦ hb (hcond.2 ⟨hj, hax⟩)]
        · rw [ite_eq_right hj]
    · -- the site lies in the next block `z + e μ`, below its face
      have hbox : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ (n + ((j : ℤ) - L) • Pi.single μ 1 : ι → ℤ) ν ∧
          (n + ((j : ℤ) - L) • Pi.single μ 1 : ι → ℤ) ν < L - (L / 2 : ℕ) := fun ν ↦ by
        by_cases h : ν = μ
        · subst h; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
            mul_one]; have := hn' ν; omega
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero, add_zero]
          exact hn' ν
      obtain ⟨-, h₂⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L)
        (z + Pi.single μ 1) hbox
      have hsite' : torusBlockCenter L N (z + Pi.single μ 1) +
          (fun ν ↦ ((n + ((j : ℤ) - L) • Pi.single μ 1 : ι → ℤ) ν : ZMod (L * N))) =
          torusBlockCenter L N z + (fun ν ↦ (n ν : ZMod (L * N))) +
            j • (Pi.single μ 1 : ι → ZMod (L * N)) := by
        rw [torusBlockCenter_add_intCast_add_single, torusBlockCenter_add_single]
        ext ν
        by_cases h : ν = μ
        · subst h; simp; ring
        · simp [Pi.single_eq_of_ne h]
      rw [hsite'] at h₂
      have hb : ¬ IsAxialBond L N ⟨torusBlockCenter L N z + (fun ν ↦ (n ν : ZMod (L * N))) +
          j • Pi.single μ 1, μ⟩ := by
        rintro ⟨h, -⟩
        dsimp only at h
        rw [h₂] at h
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
          topOffset] at h
        have := hn' μ
        omega
      have hj : j ≠ j₀ := by
        intro hj
        simp only [j₀, F] at hj
        have := hn' μ
        omega
      rw [ite_eq_right hb, ite_eq_right hj]
  rw [pathSum_replicate, Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hj₀]

theorem card_filter_blockOffsets_axis (μ : ι) :
    #((blockOffsets L : Finset (ι → ℤ)).filter fun n ↦ ∀ ν, ν ≠ μ → n ν = 0) = L := by
  have hL : (L / 2 : ℕ) < L := Nat.div_lt_self (NeZero.pos L) one_lt_two
  have e : ((blockOffsets L : Finset (ι → ℤ)).filter fun n ↦ ∀ ν, ν ≠ μ → n ν = 0) =
      Fintype.piFinset fun ν ↦ if ν = μ then Ico (-((L / 2 : ℕ) : ℤ)) ((L : ℤ) - (L / 2 : ℕ))
        else {0} := by
    ext n
    simp only [mem_filter, mem_blockOffsets, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h₁, h₂⟩ ν
      by_cases hν : ν = μ
      · rw [ite_eq_left hν, mem_Ico]
        exact h₁ ν
      · rw [ite_eq_right hν, mem_singleton]
        exact h₂ ν hν
    · intro h
      refine ⟨fun ν ↦ ?_, fun ν hν ↦ ?_⟩
      · have := h ν
        split_ifs at this with hν
        · exact mem_Ico.1 this
        · rw [mem_singleton.1 this]
          omega
      · have := h ν
        rw [ite_eq_right hν] at this
        exact mem_singleton.1 this
  rw [e, Fintype.card_piFinset]
  rw [prod_congr rfl fun ν _ ↦ show #(if ν = μ then Ico (-((L / 2 : ℕ) : ℤ))
      ((L : ℤ) - (L / 2 : ℕ)) else ({0} : Finset ℤ)) = if ν = μ then L else 1 by
    split_ifs
    · rw [Int.card_Ico]
      omega
    · rfl]
  rw [prod_ite_eq' univ μ (fun _ ↦ L), ite_eq_left (mem_univ μ)]

/-- **The axial bond field is a right inverse of the block average**: `Q (h B) = B`. On the
coarse link `(z, μ)`, the contours carry nothing, the straight path from the centre and the
`-c` leg of every loop carry `L^{d-1} B (z, μ)` (with opposite signs), and the straight paths of
the loops carry `L^{d-1} B (z, μ)` from the `L` sites of the axis of the block along `μ`, so the
block average is `L^{-d} · L · L^{d-1} B (z, μ) = B (z, μ)`: the coefficient of the axial bond
`b₀(c)` in `(Q h)(c)` is `L^{1-d}`. -/
theorem torusBlockAverage_axialBondField (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    torusBlockAverage L N (axialBondField L N B) = B := by
  classical
  ext ⟨z, μ⟩
  have h0 : (0 : ι → ℤ) ∈ blockOffsets L := mem_blockOffsets.2 fun ν ↦ by
    simp only [Pi.zero_apply]
    have : (L / 2 : ℕ) < L := Nat.div_lt_self (NeZero.pos L) one_lt_two
    omega
  have hc : torusBlockCenter L N z =
      torusBlockCenter L N z + fun ν ↦ (((0 : ι → ℤ) ν : ℤ) : ZMod (L * N)) := by
    ext ν; simp
  set S : ℝ := (L : ℝ) ^ (Fintype.card ι - 1) * B ⟨z, μ⟩ with hS
  have hS0 : pathSum (Pi.single · 1) (axialBondField L N B) (torusBlockCenter L N z)
      (List.replicate L (μ, true)) = S := by
    rw [hc, pathSum_axialBondField_replicate B z h0]
    exact ite_eq_left fun _ _ ↦ rfl
  have hloop : ∀ n ∈ (blockOffsets L : Finset (ι → ℤ)), ∀ Γ ∈ contourFamily n,
      ∀ Γ' ∈ contourFamily n, pathSum (Pi.single · 1) (axialBondField L N B)
        (torusBlockCenter L N z) (blockLoopWord L μ Γ Γ') =
          (if ∀ ν, ν ≠ μ → n ν = 0 then S else 0) - S := fun n hn Γ hΓ Γ' hΓ' ↦ by
    rw [pathSum_blockLoopWord hΓ hΓ', sum_zsmul_single_one,
      pathSum_axialBondField_of_mem_contourFamily B z hn hΓ,
      pathSum_axialBondField_replicate B z hn, ← torusBlockCenter_add_single,
      pathSum_axialBondField_of_mem_contourFamily B _ hn hΓ', hS0]
    ring
  have havg : ∀ n : ι → ℤ, ∀ x : ℝ, ∑ _ ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
      ∑ _ ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ * x = x := fun n x ↦ by
    have hpos : (#(contourFamily n) : ℝ) ≠ 0 := by
      exact_mod_cast (card_contourFamily_pos n).ne'
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos,
      one_mul, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
  have hinner : ∀ n ∈ (blockOffsets L : Finset (ι → ℤ)),
      ∑ Γ ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
        ∑ Γ' ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
          pathSum (Pi.single · 1) (axialBondField L N B) (torusBlockCenter L N z)
            (blockLoopWord L μ Γ Γ') = (if ∀ ν, ν ≠ μ → n ν = 0 then S else 0) - S := by
    intro n hn
    rw [Finset.sum_congr rfl fun Γ hΓ ↦ by
      rw [Finset.sum_congr rfl fun Γ' hΓ' ↦ by rw [hloop n hn Γ hΓ Γ' hΓ']]]
    exact havg n _
  rw [torusBlockAverage_apply, blockAverage, hS0,
    Finset.sum_congr rfl fun n hn ↦ by rw [hinner n hn], ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Finset.sum_const, card_filter_blockOffsets_axis, card_blockOffsets, nsmul_eq_mul,
    nsmul_eq_mul, hS]
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card ι = d + 1 :=
    Nat.exists_eq_add_one_of_ne_zero (Fintype.card_pos_iff.2 ⟨μ⟩).ne'
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  rw [hd, Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

end Field

end Abelian

/-! ### The right inverse on fields with values in a C⋆-algebra -/

section FieldC

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [DecidableEq ι] {L N : ℕ}

open Classical in
variable (L N) in
/-- **Bałaban's `h`** (CMP 109 p. 267) on fields with values in `A`: `(h B)(b₀(c)) = L^{d-1} B(c)`
on the axial bond `b₀(c)` of every coarse link `c`, `0` on all other links. -/
noncomputable def axialBondFieldC (B : LatticeLink (ι → ZMod N) ι → A) :
    LatticeLink (ι → ZMod (L * N)) ι → A :=
  fun l ↦ if IsAxialBond L N l then
    ((L : ℝ) ^ (Fintype.card ι - 1)) • B ⟨torusBlockIndex L N l.site, l.dir⟩ else 0

omit [DecidableEq ι] in
theorem map_axialBondFieldC (φ : A →L[ℝ] ℝ) (B : LatticeLink (ι → ZMod N) ι → A) :
    (fun l ↦ φ (axialBondFieldC L N B l)) = Abelian.axialBondField L N (fun c ↦ φ (B c)) := by
  funext l
  rw [Abelian.axialBondField_apply, axialBondFieldC]
  split_ifs
  · rw [map_smul, smul_eq_mul]
  · exact map_zero φ

/-- **`h` is a right inverse of the linearised block average**, `Q (h B) = B`
(`Abelian.torusBlockAverage_axialBondField` in every real coordinate). -/
theorem linearAverageC_axialBondFieldC [NeZero L] [NeZero N]
    (B : LatticeLink (ι → ZMod N) ι → A) : linearAverageC L N (axialBondFieldC L N B) = B := by
  funext c
  refine sub_eq_zero.1 (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_)
  rw [map_sub, map_linearAverageC, map_axialBondFieldC, Abelian.torusBlockAverage_axialBondField,
    sub_self]

/-- **`h B` on the axial bonds**: `(h B)(b₀(c)) = L^{d-1} B(c)`. -/
theorem axialBondFieldC_axialBondLink [NeZero L] [NeZero N] (B : LatticeLink (ι → ZMod N) ι → A)
    (c : LatticeLink (ι → ZMod N) ι) :
    axialBondFieldC L N B (axialBondLink L N c) = ((L : ℝ) ^ (Fintype.card ι - 1)) • B c := by
  classical
  obtain ⟨h₁, -⟩ := torusBlockIndex_torusBlockOffset_axialBondLink (L := L) (N := N) c
  rw [axialBondFieldC, ite_eq_left (isAxialBond_axialBondLink c), h₁]
  rfl

/-- **`h B` vanishes off the axial bonds.** -/
theorem axialBondFieldC_eq_zero [NeZero L] [NeZero N] (B : LatticeLink (ι → ZMod N) ι → A)
    {l : LatticeLink (ι → ZMod (L * N)) ι} (hl : l ∉ Set.range (axialBondLink L N)) :
    axialBondFieldC L N B l = 0 := by
  classical
  rw [axialBondFieldC, ite_eq_right]
  exact fun hb ↦ hl ⟨_, hb.eq_axialBondLink.symm⟩

variable [NeZero L] [NeZero N]

theorem norm_axialBondFieldC_le (B : LatticeLink (ι → ZMod N) ι → A) :
    ‖axialBondFieldC L N B‖ ≤ (L : ℝ) ^ (Fintype.card ι - 1) * ‖B‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_
  rw [axialBondFieldC]
  split_ifs
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm B _) (by positivity)
  · rw [norm_zero]
    positivity

variable (A L N) in
/-- `h` as a continuous linear map, of norm at most `L^{d-1}` (`norm_axialBondFieldCLM_le`). -/
noncomputable def axialBondFieldCLM :
    (LatticeLink (ι → ZMod N) ι → A) →L[ℂ] (LatticeLink (ι → ZMod (L * N)) ι → A) :=
  LinearMap.mkContinuous
    { toFun := axialBondFieldC L N
      map_add' := fun B B' ↦ by
        funext l
        simp only [axialBondFieldC, Pi.add_apply]
        split_ifs
        · rw [smul_add]
        · rw [add_zero]
      map_smul' := fun z B ↦ by
        funext l
        simp only [axialBondFieldC, Pi.smul_apply, RingHom.id_apply]
        split_ifs
        · rw [smul_comm]
        · rw [smul_zero] }
    ((L : ℝ) ^ (Fintype.card ι - 1)) norm_axialBondFieldC_le

@[simp]
theorem axialBondFieldCLM_apply (B : LatticeLink (ι → ZMod N) ι → A) :
    axialBondFieldCLM A L N B = axialBondFieldC L N B :=
  rfl

theorem norm_axialBondFieldCLM_le :
    ‖axialBondFieldCLM (ι := ι) A L N‖ ≤ (L : ℝ) ^ (Fintype.card ι - 1) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

end FieldC

end LatticeGauge
