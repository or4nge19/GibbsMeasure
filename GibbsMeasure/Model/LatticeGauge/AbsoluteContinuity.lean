/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallField
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.Pi

/-!
# Absolute continuity of the block renormalization transformation on small fields
-/

@[expose] public section

open MeasureTheory Function Complex Set Filter Topology
open scoped ENNReal

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CStarAlgebra A]

/-! ### The logarithm of a unitary -/

/-- **The principal logarithm of a unitary is `i` times its argument**: `log z = i arg z` on the
unit circle. -/
theorem cfc_log_coe_unitary (u : unitary A) :
    cfc Complex.log (u : A) = I • (Unitary.argSelfAdjoint u : A) := by
  have h : (spectrum ℂ (u : A)).EqOn Complex.log fun z ↦ I * (arg z : ℂ) := fun z hz ↦ by
    have h₁ : ‖z‖ = 1 := spectrum.norm_eq_one_of_unitary u.2 hz
    apply Complex.ext <;> simp [log_re, log_im, h₁]
  rw [cfc_congr h, Unitary.argSelfAdjoint_coe]
  by_cases hc : ContinuousOn (fun z : ℂ ↦ (arg z : ℂ)) (spectrum ℂ (u : A))
  · exact cfc_const_mul I _ (u : A) hc
  · rw [cfc_apply_of_not_continuousOn _ hc, smul_zero, cfc_apply_of_not_continuousOn]
    intro h'
    exact hc ((continuousOn_const (c := -I)).mul h' |>.congr fun z _ ↦ by
      simp [← mul_assoc])

/-- `(1/i) log u = arg u` for a unitary `u`. -/
theorem neg_I_smul_cfc_log_coe_unitary (u : unitary A) :
    -(I • cfc Complex.log (u : A)) = Unitary.argSelfAdjoint u := by
  rw [cfc_log_coe_unitary, smul_smul, I_mul_I, neg_one_smul, neg_neg]

/-! ### The links of the axial contours -/

section Contour

variable {X : Type*} [AddCommGroup X] {e : ι → X}

theorem sum_add_single_zsmul (p : ι → ℤ) (μ : ι) (k : ℤ) :
    ∑ κ, (p + Pi.single μ k : ι → ℤ) κ • e κ = ∑ κ, p κ • e κ + k • e μ := by
  simp [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul]

/-- **The links of an axial word stay in the box of its offset**: from `x + ∑ p κ e κ`, with `p`
in the box between `0` and `n` and vanishing on the directions still to be walked, every link of
`axialWord o n` starts at `x + ∑ q κ e κ` with `q` in the box and one more step along the link
still in the box. -/
theorem exists_eq_of_mem_pathLinks_axialWord {o : List ι} (ho : o.Nodup) {n p : ι → ℤ}
    (hp : ∀ κ, min 0 (n κ) ≤ p κ ∧ p κ ≤ max 0 (n κ)) (hp0 : ∀ κ ∈ o, p κ = 0) {x : X}
    {l : LatticeLink X ι} (hl : l ∈ pathLinks e (x + ∑ κ, p κ • e κ) (axialWord o n)) :
    ∃ q : ι → ℤ, (∀ κ, min 0 (n κ) ≤ q κ ∧ q κ ≤ max 0 (n κ)) ∧
      q l.dir + 1 ≤ max 0 (n l.dir) ∧ l.site = x + ∑ κ, q κ • e κ := by
  induction o generalizing p with
  | nil => simp [axialWord] at hl
  | cons μ o ih =>
    have hpμ : p μ = 0 := hp0 μ List.mem_cons_self
    rw [axialWord, List.flatMap_cons, ← axialWord, pathLinks_append, List.mem_append] at hl
    rcases hl with hl | hl
    · rcases le_or_gt 0 (n μ) with hn | hn
      · rw [decide_eq_true hn, mem_pathLinks_replicate_true] at hl
        obtain ⟨i, hi, rfl⟩ := hl
        have hi' : (i : ℤ) < n μ := by omega
        refine ⟨p + Pi.single μ (i : ℤ), fun κ ↦ ?_, ?_, ?_⟩
        · by_cases hκ : κ = μ
          · subst hκ
            simp only [Pi.add_apply, Pi.single_eq_same, hpμ, zero_add]
            constructor <;> omega
          · simpa [Pi.single_apply, hκ] using hp κ
        · simp only [Pi.add_apply, Pi.single_eq_same, hpμ, zero_add]
          omega
        · change x + ∑ κ, p κ • e κ + i • e μ =
            x + ∑ κ, (p + Pi.single μ (i : ℤ) : ι → ℤ) κ • e κ
          rw [sum_add_single_zsmul, add_assoc, natCast_zsmul]
      · rw [decide_eq_false (not_le.2 hn), mem_pathLinks_replicate_false] at hl
        obtain ⟨i, hi, rfl⟩ := hl
        have hi' : n μ ≤ -((i : ℤ) + 1) := by omega
        refine ⟨p + Pi.single μ (-((i : ℤ) + 1)), fun κ ↦ ?_, ?_, ?_⟩
        · by_cases hκ : κ = μ
          · subst hκ
            simp only [Pi.add_apply, Pi.single_eq_same, hpμ, zero_add]
            constructor <;> omega
          · simpa [Pi.single_apply, hκ] using hp κ
        · simp only [Pi.add_apply, Pi.single_eq_same, hpμ, zero_add]
          omega
        · change x + ∑ κ, p κ • e κ - (i + 1) • e μ =
            x + ∑ κ, (p + Pi.single μ (-((i : ℤ) + 1)) : ι → ℤ) κ • e κ
          rw [sum_add_single_zsmul, neg_smul, ← sub_eq_add_neg, add_sub_assoc]
          congr 2
          exact_mod_cast (natCast_zsmul (e μ) (i + 1)).symm
    · have hend : pathEnd e (x + ∑ κ, p κ • e κ)
          (List.replicate (n μ).natAbs (μ, decide (0 ≤ n μ))) =
            x + ∑ κ, (p + Pi.single μ (n μ) : ι → ℤ) κ • e κ := by
        rw [pathEnd_eq_add_sum, sum_add_single_zsmul]
        simp only [List.map_replicate, List.sum_replicate, natAbs_smul_ite, add_assoc]
      rw [hend] at hl
      refine ih ho.of_cons (fun κ ↦ ?_) (fun κ hκ ↦ ?_) hl
      · by_cases hκ : κ = μ
        · subst hκ
          simp only [Pi.add_apply, Pi.single_eq_same, hpμ, zero_add]
          constructor <;> omega
        · simpa [Pi.single_apply, hκ] using hp κ
      · have hκμ : κ ≠ μ := fun h ↦ (List.nodup_cons.1 ho).1 (h ▸ hκ)
        simp [hκμ, hp0 κ (List.mem_cons_of_mem _ hκ)]

/-- **The links of a contour stay in the box of its offset.** -/
theorem exists_eq_of_mem_pathLinks_of_mem_contourFamily {n : ι → ℤ} {Γ : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily n) {x : X} {l : LatticeLink X ι} (hl : l ∈ pathLinks e x Γ) :
    ∃ q : ι → ℤ, (∀ κ, min 0 (n κ) ≤ q κ ∧ q κ ≤ max 0 (n κ)) ∧
      q l.dir + 1 ≤ max 0 (n l.dir) ∧ l.site = x + ∑ κ, q κ • e κ := by
  obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 hΓ
  exact exists_eq_of_mem_pathLinks_axialWord ho (p := 0) (fun κ ↦ by simp) (fun _ _ ↦ rfl)
    (by simpa using hl)

end Contour

/-! ### The face links of the torus -/

section Face

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- The site at offset `q` from the centre of the block `z` of the torus. -/
def blockSite (L N : ℕ) (z : ι → ZMod N) (q : ι → ℤ) : ι → ZMod (L * N) :=
  torusBlockCenter L N z + fun κ ↦ (q κ : ZMod (L * N))

omit [Fintype ι] [DecidableEq ι] [NeZero L] [NeZero N] in
theorem blockSite_zero (z : ι → ZMod N) : blockSite L N z 0 = torusBlockCenter L N z := by
  ext
  simp [blockSite]

/-- **The block chart of the torus is injective** on the offsets of a block. -/
theorem blockSite_eq_blockSite_iff {z z' : ι → ZMod N} {q q' : ι → ℤ}
    (hq : q ∈ blockOffsets L) (hq' : q' ∈ blockOffsets L) :
    blockSite L N z q = blockSite L N z' q' ↔ z = z' ∧ q = q' := by
  constructor
  · intro h
    have h₁ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := N) z
      (mem_blockOffsets.1 hq)
    have h₂ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := N) z'
      (mem_blockOffsets.1 hq')
    simp only [blockSite] at h
    rw [h] at h₁
    exact ⟨h₁.1.symm.trans h₂.1, h₁.2.symm.trans h₂.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

omit [NeZero L] [NeZero N] in
theorem blockSite_add_sum (z : ι → ZMod N) (q p : ι → ℤ) :
    blockSite L N z q + ∑ κ, p κ • (Pi.single κ 1 : ι → ZMod (L * N)) =
      blockSite L N z (q + p) := by
  rw [sum_zsmul_single_one]
  ext κ
  simp [blockSite, add_assoc]

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem blockSite_add_nsmul (z : ι → ZMod N) (q : ι → ℤ) (μ : ι) (i : ℕ) :
    blockSite L N z q + i • (Pi.single μ 1 : ι → ZMod (L * N)) =
      blockSite L N z (q + Pi.single μ (i : ℤ)) := by
  ext κ
  by_cases h : κ = μ
  · subst h
    simp [blockSite, add_assoc]
  · simp [blockSite, Pi.single_apply, h]

omit [Fintype ι] in
theorem blockSite_add_single (z : ι → ZMod N) (q : ι → ℤ) (μ : ι) :
    blockSite L N (z + Pi.single μ 1) q = blockSite L N z (q + Pi.single μ (L : ℤ)) := by
  rw [blockSite, torusBlockCenter_add_single]
  ext κ
  by_cases h : κ = μ
  · subst h
    simp only [blockSite, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_one,
      Int.cast_add, Int.cast_natCast]
    ring
  · simp [blockSite, Pi.single_apply, h]

/-- The last layer `L - ⌊L/2⌋ - 1` of the offsets of a block along a direction. -/
def topOffset (L : ℕ) : ℤ := (L : ℤ) - (L / 2 : ℕ) - 1

/-- The offset of the initial site of a face link: one step along `ν` and the last layer along
`μ`. -/
def faceOffset (L : ℕ) (ν μ : ι) : ι → ℤ := Pi.single ν 1 + Pi.single μ (topOffset L)

omit [Fintype ι] [NeZero L] in
theorem faceOffset_self {ν μ : ι} (h : ν ≠ μ) : faceOffset L ν μ μ = topOffset L := by
  simp [faceOffset, h]

omit [Fintype ι] [NeZero L] in
theorem faceOffset_apply_of_ne {ν μ κ : ι} (h : κ ≠ μ) :
    faceOffset L ν μ κ = (Pi.single ν 1 : ι → ℤ) κ := by
  simp [faceOffset, Pi.single_apply, h]

omit [NeZero L] in
theorem faceOffset_mem_blockOffsets (hL : 3 ≤ L) {ν μ : ι} (h : ν ≠ μ) :
    faceOffset L ν μ ∈ blockOffsets L := by
  refine mem_blockOffsets.2 fun κ ↦ ?_
  by_cases hκ : κ = μ
  · subst hκ
    rw [faceOffset_self h, topOffset]
    omega
  · rw [faceOffset_apply_of_ne hκ]
    by_cases hκν : κ = ν
    · subst hκν
      simp only [Pi.single_eq_same]
      omega
    · simp only [Pi.single_apply, hκν, ite_false]
      omega

variable (L N) in
/-- **The face link** of the coarse link `c` for a choice `ν` of directions: the fine link along
`c.dir` from the last layer of the block of `c.site` into the next block, one step off the axis
of `c` along `ν c.dir`. -/
def faceLink (ν : ι → ι) (c : LatticeLink (ι → ZMod N) ι) : LatticeLink (ι → ZMod (L * N)) ι :=
  ⟨blockSite L N c.site (faceOffset L (ν c.dir) c.dir), c.dir⟩

variable {ν : ι → ι}

theorem faceLink_injective (hL : 3 ≤ L) (hν : ∀ μ, ν μ ≠ μ) :
    Function.Injective (faceLink L N ν) := by
  intro c c' h
  have hd : c.dir = c'.dir := congrArg (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.dir) h
  have hs : (faceLink L N ν c).site = (faceLink L N ν c').site := congrArg LatticeLink.site h
  simp only [faceLink, hd] at hs
  have := ((blockSite_eq_blockSite_iff (faceOffset_mem_blockOffsets hL (hν _))
    (faceOffset_mem_blockOffsets hL (hν _))).1 hs).1
  exact LatticeLink.ext this hd

/-- **No contour traverses a face link**: the contours of a block stay in the block, and a face
link leaves it. -/
theorem faceLink_notMem_pathLinks_of_mem_contourFamily (hL : 3 ≤ L) (hν : ∀ μ, ν μ ≠ μ)
    (c : LatticeLink (ι → ZMod N) ι) (z : ι → ZMod N) {n : ι → ℤ} (hn : n ∈ blockOffsets L)
    {Γ : List (ι × Bool)} (hΓ : Γ ∈ contourFamily n) :
    faceLink L N ν c ∉ pathLinks (Pi.single · 1) (torusBlockCenter L N z) Γ := by
  intro h
  obtain ⟨q, hq, hqd, hsite⟩ := exists_eq_of_mem_pathLinks_of_mem_contourFamily hΓ h
  have hqB : q ∈ blockOffsets L := mem_blockOffsets.2 fun κ ↦ by
    have h₁ := hq κ
    have h₂ := mem_blockOffsets.1 hn κ
    omega
  simp only [faceLink] at hsite hqd
  rw [← blockSite_zero, blockSite_add_sum, zero_add] at hsite
  obtain ⟨-, rfl⟩ :=
    (blockSite_eq_blockSite_iff (faceOffset_mem_blockOffsets hL (hν _)) hqB).1 hsite
  rw [faceOffset_self (hν _), topOffset] at hqd
  have h₂ := mem_blockOffsets.1 hn c.dir
  omega

/-- **A straight path from a block traverses a face link only along its coarse link**: the link
`i` of the straight path along `μ` from the site at offset `n` of the block `z` is the face link
of `c` only if `μ = c.dir`, `z = c.site` and `n + i e μ` is the face offset. -/
theorem eq_of_mk_eq_faceLink (hL : 3 ≤ L) (hν : ∀ μ, ν μ ≠ μ) (c : LatticeLink (ι → ZMod N) ι)
    (z : ι → ZMod N) (μ : ι) {n : ι → ℤ} (hn : n ∈ blockOffsets L) {i : ℕ} (hi : i < L)
    (h : (⟨blockSite L N z n + i • (Pi.single μ 1 : ι → ZMod (L * N)), μ⟩ :
      LatticeLink (ι → ZMod (L * N)) ι) = faceLink L N ν c) :
    μ = c.dir ∧ z = c.site ∧ n + Pi.single μ (i : ℤ) = faceOffset L (ν c.dir) c.dir := by
  have hd : μ = c.dir := congrArg LatticeLink.dir h
  subst hd
  have hs := congrArg LatticeLink.site h
  simp only [faceLink, blockSite_add_nsmul] at hs
  have hnμ := mem_blockOffsets.1 hn c.dir
  by_cases hin : n c.dir + i < (L : ℤ) - (L / 2 : ℕ)
  · have hB : n + Pi.single c.dir (i : ℤ) ∈ blockOffsets L := mem_blockOffsets.2 fun κ ↦ by
      by_cases hκ : κ = c.dir
      · subst hκ
        simp only [Pi.add_apply, Pi.single_eq_same]
        omega
      · simpa [Pi.single_apply, hκ] using mem_blockOffsets.1 hn κ
    obtain ⟨rfl, h'⟩ :=
      (blockSite_eq_blockSite_iff hB (faceOffset_mem_blockOffsets hL (hν _))).1 hs
    exact ⟨rfl, rfl, h'⟩
  · exfalso
    have hB : n + Pi.single c.dir ((i : ℤ) - L) ∈ blockOffsets L := mem_blockOffsets.2 fun κ ↦ by
      by_cases hκ : κ = c.dir
      · subst hκ
        simp only [Pi.add_apply, Pi.single_eq_same]
        omega
      · simpa [Pi.single_apply, hκ] using mem_blockOffsets.1 hn κ
    have hs' : blockSite L N (z + Pi.single c.dir 1) (n + Pi.single c.dir ((i : ℤ) - L)) =
        blockSite L N z (n + Pi.single c.dir (i : ℤ)) := by
      rw [blockSite_add_single]
      congr 1
      ext κ
      by_cases hκ : κ = c.dir
      · subst hκ
        simp only [Pi.add_apply, Pi.single_eq_same]
        ring
      · simp [hκ]
    rw [← hs'] at hs
    have h' := congrFun
      ((blockSite_eq_blockSite_iff hB (faceOffset_mem_blockOffsets hL (hν _))).1 hs).2 c.dir
    simp only [Pi.add_apply, Pi.single_eq_same, faceOffset_self (hν _), topOffset] at h'
    omega

theorem zero_mem_blockOffsets : (0 : ι → ℤ) ∈ blockOffsets L :=
  mem_blockOffsets.2 fun _ ↦ by
    have := NeZero.pos L
    simp only [Pi.zero_apply]
    omega

/-! ### The loops of the double-contour average through a face link -/

/-- **The face links on the loops of the double-contour average**: a face link traversed by a loop
of the coarse link from the block `z` along `μ`, through the site at offset `n`, is the face link
of that coarse link, and `n` lies on its column: `n κ` is the face offset off `μ`. -/
theorem eq_of_faceLink_mem_pathLinks_blockLoopWord (hL : 3 ≤ L) (hν : ∀ μ, ν μ ≠ μ)
    (c : LatticeLink (ι → ZMod N) ι) (z : ι → ZMod N) (μ : ι) {n : ι → ℤ}
    (hn : n ∈ blockOffsets L) {Γ Γ' : List (ι × Bool)} (hΓ : Γ ∈ contourFamily n)
    (hΓ' : Γ' ∈ contourFamily n)
    (h : faceLink L N ν c ∈
      pathLinks (Pi.single · 1) (torusBlockCenter L N z) (blockLoopWord L μ Γ Γ')) :
    μ = c.dir ∧ z = c.site ∧ ∀ κ, κ ≠ μ → n κ = faceOffset L (ν μ) μ κ := by
  set e : ι → ι → ZMod (L * N) := (Pi.single · 1)
  set R := List.replicate L (μ, true)
  set y := blockSite L N z 0 with hy
  have hy₀ : torusBlockCenter L N z = y := (blockSite_zero z).symm
  rw [hy₀] at h
  have hy'' : y + L • e μ = torusBlockCenter L N (z + Pi.single μ 1) := by
    rw [← hy₀]
    exact (torusBlockCenter_add_single z μ).symm
  have hend1 : pathEnd e y Γ = blockSite L N z n := by
    rw [pathEnd_of_mem_contourFamily hΓ, hy, blockSite_add_sum, zero_add]
  have hend2 : pathEnd e y (Γ ++ R) =
      pathEnd e (torusBlockCenter L N (z + Pi.single μ 1)) Γ' := by
    rw [pathEnd_append, pathEnd_replicate, pathEnd_of_mem_contourFamily hΓ,
      pathEnd_of_mem_contourFamily hΓ', ← hy'']
    abel
  have hend3 : pathEnd e y (Γ ++ R ++ FreeGroup.invRev Γ') = pathEnd e y R := by
    rw [pathEnd_append, hend2, pathEnd_invRev, pathEnd_replicate, hy'']
  simp only [blockLoopWord, pathLinks_append, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · rw [← hy₀] at h
    exact absurd h (faceLink_notMem_pathLinks_of_mem_contourFamily hL hν c z hn hΓ)
  · rw [hend1, mem_pathLinks_replicate_true] at h
    obtain ⟨i, hi, hi'⟩ := h
    obtain ⟨h1, h2, h3⟩ := eq_of_mk_eq_faceLink hL hν c z μ hn hi hi'.symm
    refine ⟨h1, h2, fun κ hκ ↦ ?_⟩
    have h4 := congrFun h3 κ
    subst h1
    simpa [Pi.single_apply, hκ] using h4
  · rw [hend2, pathLinks_invRev, List.mem_reverse] at h
    exact absurd h (faceLink_notMem_pathLinks_of_mem_contourFamily hL hν c _ hn hΓ')
  · rw [hend3, pathLinks_invRev, List.mem_reverse, hy, mem_pathLinks_replicate_true] at h
    obtain ⟨i, hi, hi'⟩ := h
    obtain ⟨h1, -, h3⟩ := eq_of_mk_eq_faceLink hL hν c z μ zero_mem_blockOffsets hi hi'.symm
    subst h1
    have h4 := congrFun h3 (ν c.dir)
    simp [faceOffset, hν c.dir] at h4

/-- No straight path of a coarse link traverses a face link. -/
theorem faceLink_notMem_pathLinks_replicate (hL : 3 ≤ L) (hν : ∀ μ, ν μ ≠ μ)
    (c : LatticeLink (ι → ZMod N) ι) (z : ι → ZMod N) (μ : ι) :
    faceLink L N ν c ∉ pathLinks (Pi.single · 1) (torusBlockCenter L N z)
      (List.replicate L (μ, true)) := by
  intro h
  rw [← blockSite_zero (L := L) (N := N) z, mem_pathLinks_replicate_true] at h
  obtain ⟨i, hi, hi'⟩ := h
  obtain ⟨h1, -, h3⟩ := eq_of_mk_eq_faceLink hL hν c z μ zero_mem_blockOffsets hi hi'.symm
  subst h1
  have h4 := congrFun h3 (ν c.dir)
  simp [faceOffset, hν c.dir] at h4

/-- The position of the face link along the straight path of a loop from the offset `n`:
`topOffset L - n μ`. -/
def facePosition (L : ℕ) (n : ι → ℤ) (μ : ι) : ℕ := (topOffset L - n μ).toNat

/-- The part of the loop of the double-contour average through `n` before its face link: the
contour `Γ` and `facePosition L n μ` steps along `μ`. -/
def loopPrefix (L : ℕ) (μ : ι) (n : ι → ℤ) (Γ : List (ι × Bool)) : List (ι × Bool) :=
  Γ ++ List.replicate (facePosition L n μ) (μ, true)

/-- The part of the loop of the double-contour average through `n` after its face link: the rest
of the straight path, the contour `Γ'` reversed and the coarse link reversed. -/
def loopSuffix (L : ℕ) (μ : ι) (n : ι → ℤ) (Γ' : List (ι × Bool)) : List (ι × Bool) :=
  List.replicate (L - 1 - facePosition L n μ) (μ, true) ++ FreeGroup.invRev Γ' ++
    FreeGroup.invRev (List.replicate L (μ, true))

omit [Fintype ι] [DecidableEq ι] [NeZero L] in
theorem facePosition_lt {n : ι → ℤ} {μ : ι} (hn : -((L / 2 : ℕ) : ℤ) ≤ n μ ∧
    n μ < (L : ℤ) - (L / 2 : ℕ)) :
    facePosition L n μ < L ∧ (facePosition L n μ : ℤ) = topOffset L - n μ := by
  simp only [facePosition, topOffset]
  omega

omit [NeZero L] [NeZero N] in
theorem blockLoopWord_eq_loopPrefix_append {μ : ι} {n : ι → ℤ} (hn : n ∈ blockOffsets L)
    (Γ Γ' : List (ι × Bool)) :
    blockLoopWord L μ Γ Γ' = loopPrefix L μ n Γ ++ (μ, true) :: loopSuffix L μ n Γ' := by
  obtain ⟨hj, -⟩ := facePosition_lt (mem_blockOffsets.1 hn μ)
  have hR : List.replicate L (μ, true) = List.replicate (facePosition L n μ) (μ, true) ++
      (μ, true) :: List.replicate (L - 1 - facePosition L n μ) (μ, true) := by
    rw [← List.replicate_succ, ← List.replicate_add]
    congr 1
    omega
  rw [blockLoopWord, loopPrefix, loopSuffix]
  nth_rewrite 1 [hR]
  simp only [List.append_assoc, List.cons_append]

omit [NeZero L] [NeZero N] in
theorem pathEnd_loopPrefix (z : ι → ZMod N) {μ : ι} {n : ι → ℤ} {Γ : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily n) :
    pathEnd (Pi.single · 1) (torusBlockCenter L N z) (loopPrefix L μ n Γ) =
      blockSite L N z (n + Pi.single μ (facePosition L n μ : ℤ)) := by
  rw [loopPrefix, pathEnd_append, pathEnd_of_mem_contourFamily hΓ, ← blockSite_zero,
    blockSite_add_sum, zero_add, pathEnd_replicate, blockSite_add_nsmul]

omit [NeZero L] [NeZero N] in
/-- **A loop of the double-contour average factors through its face position**: the transport
around the loop through `n` is the transport before the link at `n + j e μ`, `j` the face position,
times the field on that link, times the transport after it. -/
theorem pathHolonomy_blockLoopWord_eq_mul_mul {G : Type*} [Group G]
    (U : LatticeLink (ι → ZMod (L * N)) ι → G) (z : ι → ZMod N) (μ : ι) {n : ι → ℤ}
    (hn : n ∈ blockOffsets L) {Γ : List (ι × Bool)} (hΓ : Γ ∈ contourFamily n)
    (Γ' : List (ι × Bool)) :
    pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z) (blockLoopWord L μ Γ Γ') =
      pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z) (loopPrefix L μ n Γ) *
        U ⟨blockSite L N z (n + Pi.single μ (facePosition L n μ : ℤ)), μ⟩ *
          pathHolonomy (Pi.single · 1) U
            (blockSite L N z (n + Pi.single μ (facePosition L n μ : ℤ)) + Pi.single μ 1)
            (loopSuffix L μ n Γ') := by
  rw [blockLoopWord_eq_loopPrefix_append hn, pathHolonomy_append, pathHolonomy_cons,
    pathEnd_loopPrefix z hΓ, mul_assoc]
  rfl

omit [NeZero L] [NeZero N] in
/-- On the column of the face link, the link at the face position is the face link. -/
theorem mk_blockSite_facePosition_eq_faceLink (z : ι → ZMod N) {μ : ι} (hνμ : ν μ ≠ μ)
    {n : ι → ℤ} (hn : n ∈ blockOffsets L) (hcol : ∀ κ, κ ≠ μ → n κ = faceOffset L (ν μ) μ κ) :
    (⟨blockSite L N z (n + Pi.single μ (facePosition L n μ : ℤ)), μ⟩ :
      LatticeLink (ι → ZMod (L * N)) ι) = faceLink L N ν ⟨z, μ⟩ := by
  obtain ⟨-, hj⟩ := facePosition_lt (mem_blockOffsets.1 hn μ)
  rw [faceLink]
  congr 2
  ext κ
  by_cases hκ : κ = μ
  · subst hκ
    simp only [Pi.add_apply, Pi.single_eq_same, hj, faceOffset_self hνμ]
    ring
  · simp [hκ, hcol κ hκ]

/-- **The part of a loop before its face position traverses no face link.** -/
theorem faceLink_notMem_pathLinks_loopPrefix (hL : 3 ≤ L) (hν : ∀ μ, ν μ ≠ μ)
    (c : LatticeLink (ι → ZMod N) ι) (z : ι → ZMod N) (μ : ι) {n : ι → ℤ}
    (hn : n ∈ blockOffsets L) {Γ : List (ι × Bool)} (hΓ : Γ ∈ contourFamily n) :
    faceLink L N ν c ∉
      pathLinks (Pi.single · 1) (torusBlockCenter L N z) (loopPrefix L μ n Γ) := by
  rw [loopPrefix, pathLinks_append, List.mem_append, not_or]
  refine ⟨faceLink_notMem_pathLinks_of_mem_contourFamily hL hν c z hn hΓ, fun h ↦ ?_⟩
  rw [pathEnd_of_mem_contourFamily hΓ, ← blockSite_zero, blockSite_add_sum, zero_add,
    mem_pathLinks_replicate_true] at h
  obtain ⟨i, hi, hi'⟩ := h
  obtain ⟨hj, hj'⟩ := facePosition_lt (mem_blockOffsets.1 hn μ)
  obtain ⟨h1, -, h3⟩ := eq_of_mk_eq_faceLink hL hν c z μ hn (hi.trans hj) hi'.symm
  subst h1
  have h4 := congrFun h3 c.dir
  simp only [Pi.add_apply, Pi.single_eq_same, faceOffset_self (hν _)] at h4
  omega

/-- **The part of a loop after its face position traverses no face link.** -/
theorem faceLink_notMem_pathLinks_loopSuffix (hL : 3 ≤ L) (hν : ∀ μ, ν μ ≠ μ)
    (c : LatticeLink (ι → ZMod N) ι) (z : ι → ZMod N) (μ : ι) {n : ι → ℤ}
    (hn : n ∈ blockOffsets L) {Γ' : List (ι × Bool)} (hΓ' : Γ' ∈ contourFamily n) :
    faceLink L N ν c ∉ pathLinks (Pi.single · 1)
      (blockSite L N z (n + Pi.single μ (facePosition L n μ : ℤ)) + Pi.single μ 1)
      (loopSuffix L μ n Γ') := by
  set e : ι → ι → ZMod (L * N) := (Pi.single · 1)
  obtain ⟨hj, hj'⟩ := facePosition_lt (mem_blockOffsets.1 hn μ)
  set j := facePosition L n μ
  have hs₀ (i : ℕ) : blockSite L N z (n + Pi.single μ (j : ℤ)) + e μ + i • e μ =
      blockSite L N z n + (j + 1 + i) • e μ := by
    rw [← blockSite_add_nsmul, add_nsmul, add_nsmul, one_nsmul]
    simp only [e, add_assoc]
  have hs₁ : pathEnd e (blockSite L N z (n + Pi.single μ (j : ℤ)) + e μ)
      (List.replicate (L - 1 - j) (μ, true)) =
        pathEnd e (torusBlockCenter L N (z + Pi.single μ 1)) Γ' := by
    rw [pathEnd_replicate, hs₀, pathEnd_of_mem_contourFamily hΓ', ← blockSite_zero,
      blockSite_add_sum, zero_add, blockSite_add_single, ← blockSite_add_nsmul]
    congr 2
    omega
  have hs₃ : torusBlockCenter L N (z + Pi.single μ 1) =
      pathEnd e (torusBlockCenter L N z) (List.replicate L (μ, true)) := by
    rw [pathEnd_replicate, torusBlockCenter_add_single]
  rw [loopSuffix, pathLinks_append, pathLinks_append, List.mem_append, List.mem_append, not_or,
    not_or]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [mem_pathLinks_replicate_true] at h
    obtain ⟨i, hi, hi'⟩ := h
    rw [hs₀] at hi'
    obtain ⟨h1, -, h3⟩ := eq_of_mk_eq_faceLink hL hν c z μ hn (by omega) hi'.symm
    subst h1
    have h4 := congrFun h3 c.dir
    simp only [Pi.add_apply, Pi.single_eq_same, faceOffset_self (hν _)] at h4
    omega
  · rw [hs₁, pathLinks_invRev, List.mem_reverse] at h
    exact faceLink_notMem_pathLinks_of_mem_contourFamily hL hν c _ hn hΓ' h
  · rw [pathEnd_append, hs₁, pathEnd_invRev, hs₃, pathLinks_invRev, List.mem_reverse] at h
    exact faceLink_notMem_pathLinks_replicate hL hν c z μ h

end Face

end LatticeGauge
