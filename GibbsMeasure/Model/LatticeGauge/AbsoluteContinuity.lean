/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ContourBarycenter
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.UnitarySubgroup
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.Pi

/-!
# Absolute continuity of the block renormalization transformation on small fields

**Theorem** (`eventually_torusBlockTransform_absolutelyContinuous`). On the torus `(ℤ/LN)^ι` with
`d = |ι| ≥ 2`, blocks of side `L ≥ 2`, and a bi-invariant probability `μH` positive on open sets
on the unitary group of a finite-dimensional C⋆-algebra (the Haar probability of `U(n)`): for all
small `ε`, the renormalization transformation `Tρ` with the double-contour average (0.4) of T.
Bałaban, CMP 109 (1987), of every density `ρ` vanishing off the fields with plaquette holonomies
within `ε` of `1` (the small-field cutoff (1.2) carried by Bałaban's `ρ_k`) is absolutely
continuous with respect to `μH^{coarse}`. Then `Tρ = μH^{coarse}.withDensity (exp A_{k+1})`
(`eventually_torusBlockTransform_eq_withDensity`).

It is the case `τ = id` of the theorem for **fields with values in a subgroup**
(`eventually_blockTransform_absolutelyContinuous_of_isEmbedding`): for a topological embedding
`τ : G →* unitary A` with Lie algebra `j : E → 𝔲`
(`GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.UnitarySubgroup`), a bi-invariant probability
`μG` on `G` positive on open sets, and any coarse map `M` of `G`-fields lifting the double-contour
average of the field in `unitary A` on small fields, `blockTransform μG D M ρ ≪ μG^{coarse}`.
For `G = SU(n)` see `AbsoluteContinuitySpecialUnitary.lean`.

**Face links.** For a choice `ν μ ≠ μ` of a transverse direction, the face link `faceLink L N ν c`
of the coarse link `c` from the block `z` along `μ` leaves the last layer `topOffset L` of the
block along `μ`, one step back along `ν μ` off its axis. Face links of distinct coarse links are
distinct (`faceLink_injective`). The links of a contour stay in the box of its offset
(`exists_eq_of_mem_pathLinks_of_mem_contourFamily`), so no contour from a block centre
(`faceLink_notMem_pathLinks_of_mem_contourFamily`) and no straight path of a coarse link
(`faceLink_notMem_pathLinks_replicate`) traverses a face link, and the straight path
of a loop traverses one only on its own coarse link, through the column of offsets whose
transverse part is that of the face link (`eq_of_mk_eq_faceLink`,
`eq_of_faceLink_mem_pathLinks_blockLoopWord`); the arithmetic is that of the block chart of the
torus, injective on the offsets of a block (`blockSite_eq_blockSite_iff`).

**The column decomposition.** The generator of (0.4) is the weighted sum of the arguments of its
loops (`blockAverageGenerator_eq_sum`, `cfc_log_coe_unitary`: `log = i arg` on the unit circle).
A loop of the column factors as the transport before its face link, the field on it, and the
transport after it (`pathHolonomy_blockLoopWord_eq_mul_mul`, `loopTransport_eq_mul_mul`), neither
traversing a face link (`faceLink_notMem_pathLinks_loopPrefix`,
`faceLink_notMem_pathLinks_loopSuffix`). So the coarse link is the exponential average
`Unitary.expAverage` of its face link, with parameters depending on the field off the face links
only (`blockAverage_eq_expAverage`, `torusBlockAverageMap_eq_expAverage_of_eq`).

**Small fields.** On fields with plaquette holonomies within `ε` of `1`, every loop is within
`((d + 1) L)² ε` of `1` (`norm_loopTransport_sub_one_le`); the contour through `ν` first reduces
freely to a transport independent of the loop of the column (`axialWord_faceOrder`,
`pathHolonomy_cons_replicate_append_replicate`), so by the contour-family Stokes bound the
transports before and after the face link along two loops of the column are within `2 (d L)² ε`
(`norm_prefixTransport_sub_le`, `norm_suffixTransport_sub_le`), and the generator off the column
is small (`norm_offColumnGenerator_le`). For `G`-fields the transports are the images of those in
`G` (`map_pathHolonomy`), the loops are near `1`, so the generator off the column is in the image
of `j`, and on the box of the face link the coarse link is the exponential average in `G`
(`Unitary.subgroupExpAverage`, `Unitary.apply_subgroupExpAverage`). The one-link step
`Unitary.exists_absolutelyContinuous_map_restrict_of_apply_eq_expAverage` then applies on every
coarse link (`exists_subgroupExpAverage_box_of_mem_smallPlaquetteSet`), and Fubini over the field
off the face links (`blockTransform_absolutelyContinuous_of_faceLink`, through
`MeasureTheory.Measure.pi_inter_preimage_eq_zero_of_eq_comp` and
`blockTransform_absolutelyContinuous_of_forall_null`) concludes.

For the block average with averaged contour variables (0.12) see
`AbsoluteContinuityBarycentric.lean`
(`eventually_torusBarycentricBlockTransform_absolutelyContinuous`).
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

omit [DecidableEq ι] in
/-- **The links of an axial word stay in the box of its offset**: from `x + ∑ p κ e κ`, with `p`
in the box between `0` and `n` and vanishing on the directions still to be walked, every link of
`axialWord o n` starts at `x + ∑ q κ e κ` with `q` in the box and one more step along the link
still in the box. -/
theorem exists_eq_of_mem_pathLinks_axialWord {o : List ι} (ho : o.Nodup) {n p : ι → ℤ}
    (hp : ∀ κ, min 0 (n κ) ≤ p κ ∧ p κ ≤ max 0 (n κ)) (hp0 : ∀ κ ∈ o, p κ = 0) {x : X}
    {l : LatticeLink X ι} (hl : l ∈ pathLinks e (x + ∑ κ, p κ • e κ) (axialWord o n)) :
    ∃ q : ι → ℤ, (∀ κ, min 0 (n κ) ≤ q κ ∧ q κ ≤ max 0 (n κ)) ∧
      q l.dir + 1 ≤ max 0 (n l.dir) ∧ l.site = x + ∑ κ, q κ • e κ := by
  classical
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

/-- The offset of the initial site of a face link: one step back along `ν` and the last layer
along `μ`. -/
def faceOffset (L : ℕ) (ν μ : ι) : ι → ℤ := Pi.single ν (-1) + Pi.single μ (topOffset L)

omit [Fintype ι] [NeZero L] in
theorem faceOffset_self {ν μ : ι} (h : ν ≠ μ) : faceOffset L ν μ μ = topOffset L := by
  simp [faceOffset, h]

omit [Fintype ι] [NeZero L] in
theorem faceOffset_apply_of_ne {ν μ κ : ι} (h : κ ≠ μ) :
    faceOffset L ν μ κ = (Pi.single ν (-1) : ι → ℤ) κ := by
  simp [faceOffset, Pi.single_apply, h]

omit [NeZero L] in
theorem faceOffset_mem_blockOffsets (hL : 2 ≤ L) {ν μ : ι} (h : ν ≠ μ) :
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

omit [Fintype ι] in
theorem faceLink_injective [Finite ι] (hL : 2 ≤ L) (hν : ∀ μ, ν μ ≠ μ) :
    Function.Injective (faceLink L N ν) := by
  have := Fintype.ofFinite ι
  intro c c' h
  have hd : c.dir = c'.dir := congrArg (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.dir) h
  have hs : (faceLink L N ν c).site = (faceLink L N ν c').site := congrArg LatticeLink.site h
  simp only [faceLink, hd] at hs
  have := ((blockSite_eq_blockSite_iff (faceOffset_mem_blockOffsets hL (hν _))
    (faceOffset_mem_blockOffsets hL (hν _))).1 hs).1
  exact LatticeLink.ext this hd

/-- **No contour traverses a face link**: the contours of a block stay in the block, and a face
link leaves it. -/
theorem faceLink_notMem_pathLinks_of_mem_contourFamily (hL : 2 ≤ L) (hν : ∀ μ, ν μ ≠ μ)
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
theorem eq_of_mk_eq_faceLink (hL : 2 ≤ L) (hν : ∀ μ, ν μ ≠ μ) (c : LatticeLink (ι → ZMod N) ι)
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
theorem eq_of_faceLink_mem_pathLinks_blockLoopWord (hL : 2 ≤ L) (hν : ∀ μ, ν μ ≠ μ)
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

omit [Fintype ι] in
/-- No straight path of a coarse link traverses a face link. -/
theorem faceLink_notMem_pathLinks_replicate [Finite ι] (hL : 2 ≤ L) (hν : ∀ μ, ν μ ≠ μ)
    (c : LatticeLink (ι → ZMod N) ι) (z : ι → ZMod N) (μ : ι) :
    faceLink L N ν c ∉ pathLinks (Pi.single · 1) (torusBlockCenter L N z)
      (List.replicate L (μ, true)) := by
  have := Fintype.ofFinite ι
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

/-- **The straight path before the face position traverses no face link.** -/
theorem faceLink_notMem_pathLinks_replicate_facePosition (hL : 2 ≤ L) (hν : ∀ μ, ν μ ≠ μ)
    (c : LatticeLink (ι → ZMod N) ι) (z : ι → ZMod N) (μ : ι) {n : ι → ℤ}
    (hn : n ∈ blockOffsets L) :
    faceLink L N ν c ∉ pathLinks (Pi.single · 1) (blockSite L N z n)
      (List.replicate (facePosition L n μ) (μ, true)) := by
  intro h
  rw [mem_pathLinks_replicate_true] at h
  obtain ⟨i, hi, hi'⟩ := h
  obtain ⟨hj, hj'⟩ := facePosition_lt (mem_blockOffsets.1 hn μ)
  obtain ⟨h1, -, h3⟩ := eq_of_mk_eq_faceLink hL hν c z μ hn (hi.trans hj) hi'.symm
  subst h1
  have h4 := congrFun h3 c.dir
  simp only [Pi.add_apply, Pi.single_eq_same, faceOffset_self (hν _)] at h4
  omega

/-- **The part of a loop before its face position traverses no face link.** -/
theorem faceLink_notMem_pathLinks_loopPrefix (hL : 2 ≤ L) (hν : ∀ μ, ν μ ≠ μ)
    (c : LatticeLink (ι → ZMod N) ι) (z : ι → ZMod N) (μ : ι) {n : ι → ℤ}
    (hn : n ∈ blockOffsets L) {Γ : List (ι × Bool)} (hΓ : Γ ∈ contourFamily n) :
    faceLink L N ν c ∉
      pathLinks (Pi.single · 1) (torusBlockCenter L N z) (loopPrefix L μ n Γ) := by
  rw [loopPrefix, pathLinks_append, List.mem_append, not_or]
  refine ⟨faceLink_notMem_pathLinks_of_mem_contourFamily hL hν c z hn hΓ, ?_⟩
  rw [pathEnd_of_mem_contourFamily hΓ, ← blockSite_zero, blockSite_add_sum, zero_add]
  exact faceLink_notMem_pathLinks_replicate_facePosition hL hν c z μ hn

/-- **The straight path after the face position traverses no face link.** -/
theorem faceLink_notMem_pathLinks_replicate_after (hL : 2 ≤ L) (hν : ∀ μ, ν μ ≠ μ)
    (c : LatticeLink (ι → ZMod N) ι) (z : ι → ZMod N) (μ : ι) {n : ι → ℤ}
    (hn : n ∈ blockOffsets L) :
    faceLink L N ν c ∉ pathLinks (Pi.single · 1)
      (blockSite L N z (n + Pi.single μ (facePosition L n μ : ℤ)) + Pi.single μ 1)
      (List.replicate (L - 1 - facePosition L n μ) (μ, true)) := by
  set e : ι → ι → ZMod (L * N) := (Pi.single · 1)
  obtain ⟨hj, hj'⟩ := facePosition_lt (mem_blockOffsets.1 hn μ)
  set j := facePosition L n μ
  have hs₀ (i : ℕ) : blockSite L N z (n + Pi.single μ (j : ℤ)) + e μ + i • e μ =
      blockSite L N z n + (j + 1 + i) • e μ := by
    rw [← blockSite_add_nsmul, add_nsmul, add_nsmul, one_nsmul]
    simp only [e, add_assoc]
  intro h
  rw [mem_pathLinks_replicate_true] at h
  obtain ⟨i, hi, hi'⟩ := h
  rw [hs₀] at hi'
  obtain ⟨h1, -, h3⟩ := eq_of_mk_eq_faceLink hL hν c z μ hn (by omega) hi'.symm
  subst h1
  have h4 := congrFun h3 c.dir
  simp only [Pi.add_apply, Pi.single_eq_same, faceOffset_self (hν _)] at h4
  omega

/-- The straight path after the face position ends where the contour of the next block does. -/
theorem pathEnd_loopSuffix_replicate (z : ι → ZMod N) (μ : ι) {n : ι → ℤ}
    (hn : n ∈ blockOffsets L) {Γ' : List (ι × Bool)} (hΓ' : Γ' ∈ contourFamily n) :
    pathEnd (Pi.single · 1)
      (blockSite L N z (n + Pi.single μ (facePosition L n μ : ℤ)) + Pi.single μ 1)
      (List.replicate (L - 1 - facePosition L n μ) (μ, true)) =
        pathEnd (Pi.single · 1) (torusBlockCenter L N (z + Pi.single μ 1)) Γ' := by
  obtain ⟨hj, -⟩ := facePosition_lt (mem_blockOffsets.1 hn μ)
  rw [pathEnd_replicate, ← blockSite_add_nsmul, add_assoc, ← succ_nsmul', add_assoc,
    ← add_nsmul, pathEnd_of_mem_contourFamily hΓ', ← blockSite_zero, blockSite_add_sum, zero_add,
    blockSite_add_single, ← blockSite_add_nsmul]
  congr 2
  omega

/-- **The part of a loop after its face position traverses no face link.** -/
theorem faceLink_notMem_pathLinks_loopSuffix (hL : 2 ≤ L) (hν : ∀ μ, ν μ ≠ μ)
    (c : LatticeLink (ι → ZMod N) ι) (z : ι → ZMod N) (μ : ι) {n : ι → ℤ}
    (hn : n ∈ blockOffsets L) {Γ' : List (ι × Bool)} (hΓ' : Γ' ∈ contourFamily n) :
    faceLink L N ν c ∉ pathLinks (Pi.single · 1)
      (blockSite L N z (n + Pi.single μ (facePosition L n μ : ℤ)) + Pi.single μ 1)
      (loopSuffix L μ n Γ') := by
  have hs₁ := pathEnd_loopSuffix_replicate z μ hn hΓ'
  have hs₃ : torusBlockCenter L N (z + Pi.single μ 1) =
      pathEnd (Pi.single · 1) (torusBlockCenter L N z) (List.replicate L (μ, true)) := by
    rw [pathEnd_replicate, torusBlockCenter_add_single]
  rw [loopSuffix, pathLinks_append, pathLinks_append, List.mem_append, List.mem_append, not_or,
    not_or]
  refine ⟨⟨faceLink_notMem_pathLinks_replicate_after hL hν c z μ hn, fun h ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [hs₁, pathLinks_invRev, List.mem_reverse] at h
    exact faceLink_notMem_pathLinks_of_mem_contourFamily hL hν c _ hn hΓ' h
  · rw [pathEnd_append, hs₁, pathEnd_invRev, hs₃, pathLinks_invRev, List.mem_reverse] at h
    exact faceLink_notMem_pathLinks_replicate hL hν c z μ h

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- The transport along a path traversing no face link depends only on the field off the face
links. -/
theorem pathHolonomy_eq_of_forall_faceLink_notMem {G : Type*} [Group G]
    {U V : LatticeLink (ι → ZMod (L * N)) ι → G} {x : ι → ZMod (L * N)} {w : List (ι × Bool)}
    (hw : ∀ c, faceLink L N ν c ∉ pathLinks (Pi.single · 1) x w)
    (hUV : ∀ l, l ∉ Set.range (faceLink L N ν) → U l = V l) :
    pathHolonomy (Pi.single · 1) U x w = pathHolonomy (Pi.single · 1) V x w :=
  pathHolonomy_congr fun l hl ↦ hUV l fun ⟨c, hc⟩ ↦ hw c (hc ▸ hl)

end Face

/-! ### The generator of the double-contour average as a sum over its loops -/

section Generator

/-- The loops of the double-contour average: the offsets of a block and the pairs of contours
with each offset. -/
noncomputable def loopIndex (L : ℕ) : Finset (Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) :=
  (blockOffsets L).sigma fun n ↦ contourFamily n ×ˢ contourFamily n

/-- The weight `L^{-d} |𝐆(n)|⁻²` of a loop of the double-contour average. -/
noncomputable def loopWeight (L : ℕ) (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) : ℝ :=
  ((L : ℝ) ^ Fintype.card ι)⁻¹ * ((Finset.card (contourFamily t.1) : ℝ))⁻¹ *
    ((Finset.card (contourFamily t.1) : ℝ))⁻¹

theorem loopWeight_pos {L : ℕ} (hL : 0 < L) (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) :
    0 < loopWeight L t := by
  have h : 0 < (Finset.card (contourFamily t.1) : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨_, axialWord_mem_contourFamily t.1⟩
  unfold loopWeight
  positivity

theorem loopWeight_le_one {L : ℕ} (hL : 0 < L)
    (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) : loopWeight L t ≤ 1 := by
  have h : 1 ≤ (Finset.card (contourFamily t.1) : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨_, axialWord_mem_contourFamily t.1⟩
  have hL' : 1 ≤ (L : ℝ) ^ Fintype.card ι := one_le_pow₀ (by exact_mod_cast hL)
  unfold loopWeight
  calc ((L : ℝ) ^ Fintype.card ι)⁻¹ * (Finset.card (contourFamily t.1) : ℝ)⁻¹ *
        (Finset.card (contourFamily t.1) : ℝ)⁻¹ ≤ 1 * 1 * 1 := by
        gcongr <;> exact inv_le_one_of_one_le₀ (by assumption)
    _ = 1 := by ring

variable {X : Type*} [AddGroup X]

/-- **The generator of the double-contour average is the weighted sum of the arguments of its
loops.** -/
theorem blockAverageGenerator_eq_sum (e : ι → X) (L : ℕ) (U : LatticeLink X ι → unitary A)
    (y : X) (μ : ι) :
    blockAverageGenerator e L U y μ = ∑ t ∈ loopIndex L, loopWeight L t •
      (Unitary.argSelfAdjoint (pathHolonomy e U y (blockLoopWord L μ t.2.1 t.2.2)) : A) := by
  rw [blockAverageGenerator, loopIndex, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_product, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Γ' _ ↦ ?_
  rw [neg_I_smul_cfc_log_coe_unitary, smul_smul, smul_smul, loopWeight]

/-- **The double-contour average** `exp (i ∑ₜ wₜ arg (U(loop t))) U(c)`. -/
theorem blockAverage_eq_expUnitary_sum (e : ι → X) (L : ℕ) (U : LatticeLink X ι → unitary A)
    (y : X) (μ : ι) :
    blockAverage e L U y μ = selfAdjoint.expUnitary (∑ t ∈ loopIndex L, loopWeight L t •
      Unitary.argSelfAdjoint (pathHolonomy e U y (blockLoopWord L μ t.2.1 t.2.2))) *
        pathHolonomy e U y (List.replicate L (μ, true)) := by
  rw [blockAverage]
  congr 2
  apply Subtype.ext
  change blockAverageGenerator e L U y μ = _
  rw [blockAverageGenerator_eq_sum]
  simp

end Generator

/-! ### Small fields: the translates in the column of a face link are close to `1` -/

section Small

variable {L N : ℕ} {ν : ι → ι}

/-- The axial order through `ν` first and then `μ`. -/
noncomputable def faceOrder (ν μ : ι) : List ι :=
  ν :: μ :: (Finset.univ.filter fun κ ↦ κ ≠ ν ∧ κ ≠ μ).toList

theorem faceOrder_nodup {ν μ : ι} (h : ν ≠ μ) : (faceOrder ν μ).Nodup := by
  rw [faceOrder, List.nodup_cons, List.nodup_cons]
  exact ⟨by simp [h], by simp, Finset.nodup_toList _⟩

theorem mem_faceOrder (ν μ κ : ι) : κ ∈ faceOrder ν μ := by
  by_cases h₁ : κ = ν
  · simp [faceOrder, h₁]
  by_cases h₂ : κ = μ
  · simp [faceOrder, h₂]
  simp [faceOrder, h₁, h₂]

theorem axialWord_faceOrder_mem_contourFamily {ν μ : ι} (h : ν ≠ μ) (n : ι → ℤ) :
    axialWord (faceOrder ν μ) n ∈ contourFamily n :=
  mem_contourFamily.2 ⟨_, faceOrder_nodup h, mem_faceOrder ν μ, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem flatMap_replicate_eq_nil {n : ι → ℤ} {o : List ι} (h : ∀ κ ∈ o, n κ = 0) (b : ι → Bool) :
    o.flatMap (fun κ ↦ List.replicate (n κ).natAbs (κ, b κ)) = [] := by
  induction o with
  | nil => rfl
  | cons κ o ih =>
    rw [List.flatMap_cons, h κ List.mem_cons_self, ih fun κ' h' ↦ h κ' (List.mem_cons_of_mem _ h')]
    rfl

/-- **The axial contour through `ν` first** on the column of the face link of `μ`: one step
back along `ν`, then the straight path along `μ`. -/
theorem axialWord_faceOrder {μ : ι} (h : ν μ ≠ μ) {n : ι → ℤ}
    (hcol : ∀ κ, κ ≠ μ → n κ = faceOffset L (ν μ) μ κ) :
    axialWord (faceOrder (ν μ) μ) n =
      (ν μ, false) :: List.replicate (n μ).natAbs (μ, decide (0 ≤ n μ)) := by
  have hν1 : n (ν μ) = -1 := by
    rw [hcol _ h, faceOffset_apply_of_ne h]
    simp
  have h0 : ∀ κ ∈ (Finset.univ.filter fun κ ↦ κ ≠ ν μ ∧ κ ≠ μ).toList, n κ = 0 := by
    intro κ hκ
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hκ
    rw [hcol κ hκ.2, faceOffset_apply_of_ne hκ.2]
    simp [hκ.1]
  rw [faceOrder, axialWord, List.flatMap_cons, List.flatMap_cons,
    flatMap_replicate_eq_nil h0 (fun κ ↦ decide (0 ≤ n κ)), hν1]
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- **The ν-first contour followed by the rest of the straight path to the face cancels**: its
transport is that of one step back along `ν` and `topOffset L` steps along `μ`. -/
theorem pathHolonomy_cons_replicate_append_replicate {G : Type*} [Group G]
    {X : Type*} [AddGroup X] (e : ι → X) (U : LatticeLink X ι → G) (x : X) (s : ι × Bool)
    (μ : ι) {k : ℤ} {top : ℤ} (hk : k ≤ top) (htop : 0 ≤ top) :
    pathHolonomy e U x (s :: (List.replicate k.natAbs (μ, decide (0 ≤ k)) ++
      List.replicate (top - k).toNat (μ, true))) =
        pathHolonomy e U x (s :: List.replicate top.toNat (μ, true)) := by
  rw [pathHolonomy_cons, pathHolonomy_cons]
  congr 1
  rcases le_or_gt 0 k with h0 | h0
  · rw [decide_eq_true h0, ← List.replicate_add]
    congr 2
    apply Int.ofNat_inj.1
    push_cast
    rw [abs_of_nonneg h0, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg htop]
    ring
  · rw [decide_eq_false (not_le.2 h0)]
    have hsplit : List.replicate (top - k).toNat (μ, true) =
        List.replicate k.natAbs (μ, true) ++ List.replicate top.toNat (μ, true) := by
      rw [← List.replicate_add]
      congr 1
      apply Int.ofNat_inj.1
      push_cast
      rw [abs_of_neg h0, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg htop]
      ring
    rw [hsplit, ← List.append_assoc]
    exact pathHolonomy_replicate_append_replicate_not U _ μ false k.natAbs _

end Small

end LatticeGauge

/-! ### Small plaquettes: the translates are close -/

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N : ℕ} {ν : ι → ι}

omit [LinearOrder ι] in
/-- **The part before the face link of the loop through the contour along `ν` first** reduces to
one step back along `ν` and `topOffset L` steps along `μ`. -/
theorem pathHolonomy_loopPrefix_faceOrder [DecidableEq ι] {G : Type*} [Group G]
    (U : LatticeLink (ι → ZMod (L * N)) ι → G) (z : ι → ZMod N) {μ : ι} (hνμ : ν μ ≠ μ)
    {n : ι → ℤ} (hn : n ∈ blockOffsets L) (hcol : ∀ κ, κ ≠ μ → n κ = faceOffset L (ν μ) μ κ) :
    pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z)
        (loopPrefix L μ n (axialWord (faceOrder (ν μ) μ) n)) =
      pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z)
        ((ν μ, false) :: List.replicate (topOffset L).toNat (μ, true)) := by
  have hnμ := mem_blockOffsets.1 hn μ
  rw [loopPrefix, axialWord_faceOrder hνμ hcol, List.cons_append]
  exact pathHolonomy_cons_replicate_append_replicate _ U _ _ μ
    (by simp only [topOffset]; omega) (by simp only [topOffset]; omega)

omit [LinearOrder ι] in
/-- **The part after the face link of the loop through the contour along `ν` first** reduces to
`⌊L/2⌋` steps along `μ`, one step along `ν` and the coarse link reversed. -/
theorem pathHolonomy_loopSuffix_faceOrder [DecidableEq ι] {G : Type*} [Group G]
    (U : LatticeLink (ι → ZMod (L * N)) ι → G) (z : ι → ZMod N) {μ : ι} (hνμ : ν μ ≠ μ)
    {n : ι → ℤ} (hn : n ∈ blockOffsets L) (hcol : ∀ κ, κ ≠ μ → n κ = faceOffset L (ν μ) μ κ) :
    pathHolonomy (Pi.single · 1) U
        (blockSite L N z (n + Pi.single μ (facePosition L n μ : ℤ)) + Pi.single μ 1)
        (loopSuffix L μ n (axialWord (faceOrder (ν μ) μ) n)) =
      pathHolonomy (Pi.single · 1) U
        (blockSite L N z (n + Pi.single μ (facePosition L n μ : ℤ)) + Pi.single μ 1)
        (List.replicate (L / 2) (μ, true) ++
          (ν μ, true) :: FreeGroup.invRev (List.replicate L (μ, true))) := by
  set s := blockSite L N z (n + Pi.single μ (facePosition L n μ : ℤ)) + Pi.single μ 1
  set R := List.replicate L (μ, true)
  have hnμ := mem_blockOffsets.1 hn μ
  have hinv : FreeGroup.invRev (axialWord (faceOrder (ν μ) μ) n) =
      List.replicate (n μ).natAbs (μ, !decide (0 ≤ n μ)) ++ [(ν μ, true)] := by
    rw [axialWord_faceOrder hνμ hcol, FreeGroup.invRev_cons, invRev_replicate]
    rfl
  rw [loopSuffix, hinv]
  rcases le_or_gt 0 (n μ) with h0 | h0
  · rw [decide_eq_true h0]
    have hsplit : List.replicate (L - 1 - facePosition L n μ) (μ, true) =
        List.replicate (L / 2) (μ, true) ++ List.replicate (n μ).natAbs (μ, true) := by
      rw [← List.replicate_add]
      congr 1
      simp only [facePosition, topOffset]
      omega
    have hword : List.replicate (L - 1 - facePosition L n μ) (μ, true) ++
        (List.replicate (n μ).natAbs (μ, !true) ++ [(ν μ, true)]) ++
          FreeGroup.invRev (List.replicate L (μ, true)) =
        List.replicate (L / 2) (μ, true) ++ (List.replicate (n μ).natAbs (μ, true) ++
          List.replicate (n μ).natAbs (μ, !true) ++ (ν μ, true) :: FreeGroup.invRev R) := by
      rw [hsplit]
      simp only [List.append_assoc, List.singleton_append]
      rfl
    rw [hword, pathHolonomy_append U s,
      pathHolonomy_append U s (List.replicate (L / 2) (μ, true)),
      pathHolonomy_replicate_append_replicate_not]
  · rw [decide_eq_false (not_le.2 h0), Bool.not_false]
    have hsplit : List.replicate (L - 1 - facePosition L n μ) (μ, true) ++
        List.replicate (n μ).natAbs (μ, true) = List.replicate (L / 2) (μ, true) := by
      rw [← List.replicate_add]
      congr 1
      simp only [facePosition, topOffset]
      omega
    rw [← hsplit]
    simp only [List.append_assoc, List.singleton_append]
    rfl

omit [LinearOrder ι] in
/-- **The part after the face link factors** as the rest of the straight path, the contour of the
next block reversed and the coarse link reversed. -/
theorem pathHolonomy_loopSuffix_eq [DecidableEq ι] [NeZero L] [NeZero N] {G : Type*} [Group G]
    (U : LatticeLink (ι → ZMod (L * N)) ι → G) (z : ι → ZMod N) (μ : ι) {n : ι → ℤ}
    (hn : n ∈ blockOffsets L) {Γ' : List (ι × Bool)} (hΓ' : Γ' ∈ contourFamily n) :
    pathHolonomy (Pi.single · 1) U
        (blockSite L N z (n + Pi.single μ (facePosition L n μ : ℤ)) + Pi.single μ 1)
        (loopSuffix L μ n Γ') =
      pathHolonomy (Pi.single · 1) U
          (blockSite L N z (n + Pi.single μ (facePosition L n μ : ℤ)) + Pi.single μ 1)
          (List.replicate (L - 1 - facePosition L n μ) (μ, true)) *
        (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N (z + Pi.single μ 1)) Γ')⁻¹ *
          (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z)
            (List.replicate L (μ, true)))⁻¹ := by
  have hy'' : torusBlockCenter L N (z + Pi.single μ 1) =
      pathEnd (Pi.single · 1) (torusBlockCenter L N z) (List.replicate L (μ, true)) := by
    rw [pathEnd_replicate, torusBlockCenter_add_single]
  rw [loopSuffix, pathHolonomy_append, pathHolonomy_append,
    pathEnd_loopSuffix_replicate z μ hn hΓ', pathHolonomy_invRev, pathEnd_append,
    pathEnd_loopSuffix_replicate z μ hn hΓ', pathEnd_invRev, hy'', pathHolonomy_invRev]

/-- **Before the face link, the loops of a column carry nearly the same transport**: on fields
with plaquette holonomies within `δ` of `1`, the transport along the part of the loop before the
face link is within `(d L)² δ` of the transport along one step back along `ν` and `topOffset L`
steps along `μ`, the contour through `ν` first reducing to it. -/
theorem norm_pathHolonomy_loopPrefix_sub_le {δ : ℝ} (hδ : 0 ≤ δ)
    {U : LatticeLink (ι → ZMod (L * N)) ι → unitary A}
    (hU : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    (z : ι → ZMod N) {μ : ι} (hνμ : ν μ ≠ μ) {n : ι → ℤ} (hn : n ∈ blockOffsets L)
    (hcol : ∀ κ, κ ≠ μ → n κ = faceOffset L (ν μ) μ κ) {Γ : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily n) :
    ‖((pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z) (loopPrefix L μ n Γ) :
        unitary A) : A) - pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z)
          ((ν μ, false) :: List.replicate (topOffset L).toNat (μ, true))‖ ≤
      ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ := by
  set e : ι → ι → ZMod (L * N) := (Pi.single · 1)
  set y := torusBlockCenter L N z
  set Γ₀ := axialWord (faceOrder (ν μ) μ) n
  have hΓ₀ : Γ₀ ∈ contourFamily n := axialWord_faceOrder_mem_contourFamily hνμ n
  rw [← pathHolonomy_loopPrefix_faceOrder U z hνμ hn hcol, loopPrefix, loopPrefix,
    pathHolonomy_append, pathHolonomy_append, pathEnd_of_mem_contourFamily hΓ,
    pathEnd_of_mem_contourFamily hΓ₀]
  have h := CStarRing.norm_coe_unitary_mul_mul_sub 1
    (pathHolonomy e U (y + ∑ κ, n κ • e κ) (List.replicate (facePosition L n μ) (μ, true)))
    (pathHolonomy e U y Γ) (pathHolonomy e U y Γ₀)
  simp only [one_mul] at h
  rw [Submonoid.coe_mul, Submonoid.coe_mul] at h ⊢
  rw [h]
  exact norm_pathHolonomy_sub_le_of_mem_contourFamily hU hδ hn hΓ hΓ₀ y

/-- **After the face link, the loops of a column carry nearly the same transport**: on fields with
plaquette holonomies within `δ` of `1`, the transport along the part of the loop after the face
link is within `(d L)² δ` of the transport along `⌊L/2⌋` steps along `μ`, one step along `ν`
and the coarse link reversed. -/
theorem norm_pathHolonomy_loopSuffix_sub_le [NeZero L] [NeZero N] {δ : ℝ} (hδ : 0 ≤ δ)
    {U : LatticeLink (ι → ZMod (L * N)) ι → unitary A}
    (hU : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    (z : ι → ZMod N) {μ : ι} (hνμ : ν μ ≠ μ) {n : ι → ℤ} (hn : n ∈ blockOffsets L)
    (hcol : ∀ κ, κ ≠ μ → n κ = faceOffset L (ν μ) μ κ) {Γ' : List (ι × Bool)}
    (hΓ' : Γ' ∈ contourFamily n) :
    ‖((pathHolonomy (Pi.single · 1) U
        (blockSite L N z (n + Pi.single μ (facePosition L n μ : ℤ)) + Pi.single μ 1)
        (loopSuffix L μ n Γ') : unitary A) : A) -
      pathHolonomy (Pi.single · 1) U
        (blockSite L N z (n + Pi.single μ (facePosition L n μ : ℤ)) + Pi.single μ 1)
        (List.replicate (L / 2) (μ, true) ++
          (ν μ, true) :: FreeGroup.invRev (List.replicate L (μ, true)))‖ ≤
      ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ := by
  set Γ₀ := axialWord (faceOrder (ν μ) μ) n
  have hΓ₀ : Γ₀ ∈ contourFamily n := axialWord_faceOrder_mem_contourFamily hνμ n
  rw [← pathHolonomy_loopSuffix_faceOrder U z hνμ hn hcol,
    pathHolonomy_loopSuffix_eq U z μ hn hΓ', pathHolonomy_loopSuffix_eq U z μ hn hΓ₀,
    CStarRing.norm_coe_unitary_mul_mul_sub,
    CStarRing.norm_coe_unitary_inv_sub_inv]
  exact norm_pathHolonomy_sub_le_of_mem_contourFamily hU hδ hn hΓ' hΓ₀ _

/-! ### Absolute continuity of the renormalization transformation -/

section Criterion

variable {G H : Type*} [Group G] [MeasurableSpace G] [Group H] [MeasurableSpace H]

omit [Group G] [Group H] in
/-- **Absolute continuity of the block transformation from null preimages**: if `ρ` vanishes off
a measurable set `S` on which `M` pulls back null sets of the coarse product of `νH` to null sets
of the fine product of `ν`, then `Tρ` is absolutely continuous with respect to `νH^{coarse}`. -/
theorem blockTransform_absolutelyContinuous_of_forall_null [NeZero L] [NeZero N] (ν : Measure G)
    [SigmaFinite ν] (νH : Measure H)
    {D : Set (LatticeLink (ι → ZMod (L * N)) ι → G)}
    {M : (LatticeLink (ι → ZMod (L * N)) ι → G) → LatticeLink (ι → ZMod N) ι → H}
    (hM : AEMeasurable M ((Measure.pi fun _ ↦ ν).restrict D))
    {ρ : (LatticeLink (ι → ZMod (L * N)) ι → G) → ℝ≥0∞}
    {S : Set (LatticeLink (ι → ZMod (L * N)) ι → G)} (hS : MeasurableSet S)
    (hρ : ∀ U ∉ S, ρ U = 0)
    (hnull : ∀ N : Set (LatticeLink (ι → ZMod N) ι → H), MeasurableSet N →
      Measure.pi (fun _ ↦ νH) N = 0 → Measure.pi (fun _ ↦ ν) (S ∩ M ⁻¹' N) = 0) :
    blockTransform ν D M ρ ≪ Measure.pi fun _ ↦ νH := by
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 ↦ ?_
  have hρS : ρ = S.indicator ρ := funext fun U ↦ by by_cases h : U ∈ S <;> simp [h, hρ]
  rw [blockTransform, Measure.map_apply_of_aemeasurable
    (hM.mono_ac (withDensity_absolutelyContinuous _ _)) hN, withDensity_apply', hρS,
    lintegral_indicator hS, Measure.restrict_restrict hS]
  refine setLIntegral_measure_zero _ _ (le_antisymm ?_ zero_le)
  exact (Measure.le_iff'.1 Measure.restrict_le_self _).trans (hnull N hN hN0).le

omit [Group G] [Group H] in
/-- **Absolute continuity of the block transformation from the face links**: if `ρ` vanishes off a
measurable set `S` of fields, and on `S`, fixing a field off the face links, the coarse field is
coordinatewise a function `φ c` of the field on the face link of `c`, valued in a box `O c` on
which `φ c` pushes `ν` to a measure absolutely continuous with respect to `νH`, then
`Tρ ≪ νH^{coarse}` (Fubini over the field off the face links,
`MeasureTheory.Measure.pi_inter_preimage_eq_zero_of_eq_comp`). -/
theorem blockTransform_absolutelyContinuous_of_faceLink [NeZero L] [NeZero N] (hL : 2 ≤ L)
    {ν' : ι → ι} (hν' : ∀ μ, ν' μ ≠ μ) (ν : Measure G) [IsFiniteMeasure ν] (νH : Measure H)
    [SigmaFinite νH] {D : Set (LatticeLink (ι → ZMod (L * N)) ι → G)}
    {M : (LatticeLink (ι → ZMod (L * N)) ι → G) → LatticeLink (ι → ZMod N) ι → H}
    (hM : AEMeasurable M ((Measure.pi fun _ ↦ ν).restrict D))
    {ρ : (LatticeLink (ι → ZMod (L * N)) ι → G) → ℝ≥0∞}
    {S : Set (LatticeLink (ι → ZMod (L * N)) ι → G)} (hS : MeasurableSet S)
    (hSM : ∀ N, MeasurableSet N → MeasurableSet (S ∩ M ⁻¹' N)) (hρ : ∀ U ∉ S, ρ U = 0)
    (hbox : ∀ U ∈ S, ∃ (O : LatticeLink (ι → ZMod N) ι → Set G)
      (φ : LatticeLink (ι → ZMod N) ι → G → H),
      (∀ c, MeasurableSet (O c)) ∧ (∀ c, AEMeasurable (φ c) (ν.restrict (O c))) ∧
      (∀ c, (ν.restrict (O c)).map (φ c) ≪ νH) ∧
      ∀ V ∈ S, (∀ l, l ∉ Set.range (faceLink L N ν') → U l = V l) →
        ∀ c, V (faceLink L N ν' c) ∈ O c ∧ M V c = φ c (V (faceLink L N ν' c))) :
    blockTransform ν D M ρ ≪ Measure.pi fun _ ↦ νH := by
  classical
  refine blockTransform_absolutelyContinuous_of_forall_null ν νH hM hS hρ fun Nset hN hN0 ↦ ?_
  -- the coordinates of a fine field: the face links and the others
  have hinj := faceLink_injective (L := L) (N := N) hL hν'
  let E : LatticeLink (ι → ZMod N) ι ⊕ {l // l ∉ Set.range (faceLink L N ν')} ≃
      LatticeLink (ι → ZMod (L * N)) ι :=
    (Equiv.sumCongr (Equiv.ofInjective _ hinj) (Equiv.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range (faceLink L N ν')))
  have hEl (c : LatticeLink (ι → ZMod N) ι) : E (.inl c) = faceLink L N ν' c := rfl
  refine Measure.pi_inter_preimage_eq_zero_of_eq_comp E ν νH hSM (fun U hU ↦ ?_) hN0
  obtain ⟨O, φ, hO, hφ, hac, hMφ⟩ := hbox U hU
  refine ⟨O, φ, hO, hφ, hac, fun V hV hVU c ↦ ?_⟩
  rw [hEl]
  exact hMφ V hV (fun l hl ↦ (hVU ⟨l, hl⟩).symm) c

end Criterion

/-! ### The column of a face link -/

section Column

/-- The loops of the double-contour average along `μ` through the column of the face link. -/
noncomputable def columnLoops (L : ℕ) (ν : ι → ι) (μ : ι) :
    Finset (Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) :=
  (loopIndex L).filter fun t ↦ ∀ κ, κ ≠ μ → t.1 κ = faceOffset L (ν μ) μ κ

/-- The loops of the double-contour average along `μ` off the column of the face link. -/
noncomputable def offColumnLoops (L : ℕ) (ν : ι → ι) (μ : ι) :
    Finset (Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) :=
  (loopIndex L).filter fun t ↦ ¬ ∀ κ, κ ≠ μ → t.1 κ = faceOffset L (ν μ) μ κ

variable (L N) in
/-- The transport around the loop `t` of the coarse link from the block `z` along `μ`. -/
noncomputable def loopTransport {G : Type*} [Group G] (z : ι → ZMod N) (μ : ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → G)
    (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) : G :=
  pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z) (blockLoopWord L μ t.2.1 t.2.2)

variable (L N) in
/-- The transport along the loop `t` before its face position. -/
noncomputable def prefixTransport {G : Type*} [Group G] (z : ι → ZMod N) (μ : ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → G)
    (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) : G :=
  pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z) (loopPrefix L μ t.1 t.2.1)

variable (L N) in
/-- The transport along the loop `t` after its face position. -/
noncomputable def suffixTransport {G : Type*} [Group G] (z : ι → ZMod N) (μ : ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → G)
    (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) : G :=
  pathHolonomy (Pi.single · 1) U
    (blockSite L N z (t.1 + Pi.single μ (facePosition L t.1 μ : ℤ)) + Pi.single μ 1)
    (loopSuffix L μ t.1 t.2.2)

variable (L N) in
/-- The part `∑ wₜ arg (U(loop t))` of the generator off the column of the face link. -/
noncomputable def offColumnGenerator (ν : ι → ι) (z : ι → ZMod N) (μ : ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) : selfAdjoint A :=
  ∑ t ∈ offColumnLoops L ν μ, loopWeight L t • Unitary.argSelfAdjoint (loopTransport L N z μ U t)

theorem mem_loopIndex {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} :
    t ∈ loopIndex L ↔ t.1 ∈ blockOffsets L ∧ t.2.1 ∈ contourFamily t.1 ∧
      t.2.2 ∈ contourFamily t.1 := by
  simp [loopIndex, Finset.mem_sigma, Finset.mem_product]

/-- **The double-contour average through the face link**: the exponential average
`exp (i (∑ₖ wₖ arg (aₖ U(f) bₖ) + K)) P` over the loops `k` of the column, `aₖ`, `bₖ` the
transports before and after the face link `f`, `K` the part of the generator off the column and
`P` the transport along the coarse link. -/
theorem blockAverage_eq_expAverage {μ : ι} (hνμ : ν μ ≠ μ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (z : ι → ZMod N) :
    blockAverage (Pi.single · 1) L U (torusBlockCenter L N z) μ =
      Unitary.expAverage A (fun k : columnLoops L ν μ ↦ loopWeight L k.1)
        (fun k ↦ prefixTransport L N z μ U k.1) (fun k ↦ suffixTransport L N z μ U k.1)
        (offColumnGenerator L N ν z μ U)
        (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z) (List.replicate L (μ, true)))
        (U (faceLink L N ν ⟨z, μ⟩)) := by
  rw [blockAverage_eq_expUnitary_sum, Unitary.expAverage]
  congr 2
  rw [← Finset.sum_filter_add_sum_filter_not (loopIndex L)
    (fun t ↦ ∀ κ, κ ≠ μ → t.1 κ = faceOffset L (ν μ) μ κ)]
  congr 1
  rw [Finset.sum_coe_sort (columnLoops L ν μ) fun t ↦ loopWeight L t •
    Unitary.argSelfAdjoint (prefixTransport L N z μ U t * U (faceLink L N ν ⟨z, μ⟩) *
      suffixTransport L N z μ U t)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  obtain ⟨ht, hcol⟩ := Finset.mem_filter.1 ht
  obtain ⟨hn, hΓ, -⟩ := mem_loopIndex.1 ht
  rw [pathHolonomy_blockLoopWord_eq_mul_mul U z μ hn hΓ,
    mk_blockSite_facePosition_eq_faceLink z hνμ hn hcol]
  rfl

/-- **A loop of the column factors through the face link.** -/
theorem loopTransport_eq_mul_mul {μ : ι} (hνμ : ν μ ≠ μ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (z : ι → ZMod N)
    {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} (ht : t ∈ columnLoops L ν μ) :
    loopTransport L N z μ U t = prefixTransport L N z μ U t * U (faceLink L N ν ⟨z, μ⟩) *
      suffixTransport L N z μ U t := by
  obtain ⟨ht, hcol⟩ := Finset.mem_filter.1 ht
  obtain ⟨hn, hΓ, -⟩ := mem_loopIndex.1 ht
  rw [loopTransport, pathHolonomy_blockLoopWord_eq_mul_mul U z μ hn hΓ,
    mk_blockSite_facePosition_eq_faceLink z hνμ hn hcol]
  rfl

section Local

variable [NeZero L] [NeZero N] (hL : 2 ≤ L) (hν : ∀ μ, ν μ ≠ μ)
  {U V : LatticeLink (ι → ZMod (L * N)) ι → unitary A}
  (hUV : ∀ l, l ∉ Set.range (faceLink L N ν) → U l = V l)
include hL hν hUV

theorem prefixTransport_eq_of_eq (z : ι → ZMod N) (μ : ι)
    {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} (ht : t ∈ loopIndex L) :
    prefixTransport L N z μ U t = prefixTransport L N z μ V t := by
  obtain ⟨hn, hΓ, -⟩ := mem_loopIndex.1 ht
  exact pathHolonomy_eq_of_forall_faceLink_notMem
    (fun c ↦ faceLink_notMem_pathLinks_loopPrefix hL hν c z μ hn hΓ) hUV

theorem suffixTransport_eq_of_eq (z : ι → ZMod N) (μ : ι)
    {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} (ht : t ∈ loopIndex L) :
    suffixTransport L N z μ U t = suffixTransport L N z μ V t := by
  obtain ⟨hn, -, hΓ'⟩ := mem_loopIndex.1 ht
  exact pathHolonomy_eq_of_forall_faceLink_notMem
    (fun c ↦ faceLink_notMem_pathLinks_loopSuffix hL hν c z μ hn hΓ') hUV

theorem offColumnGenerator_eq_of_eq (z : ι → ZMod N) (μ : ι) :
    offColumnGenerator L N ν z μ U = offColumnGenerator L N ν z μ V := by
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  obtain ⟨ht, hcol⟩ := Finset.mem_filter.1 ht
  obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
  congr 2
  refine pathHolonomy_eq_of_forall_faceLink_notMem (fun c hc ↦ hcol ?_) hUV
  obtain ⟨rfl, -, h⟩ := eq_of_faceLink_mem_pathLinks_blockLoopWord hL hν c z μ hn hΓ hΓ' hc
  exact h

omit [Fintype ι] in
theorem pathHolonomy_replicate_eq_of_eq [Finite ι] (z : ι → ZMod N) (μ : ι) :
    pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z) (List.replicate L (μ, true)) =
      pathHolonomy (Pi.single · 1) V (torusBlockCenter L N z) (List.replicate L (μ, true)) :=
  pathHolonomy_eq_of_forall_faceLink_notMem
    (fun c ↦ faceLink_notMem_pathLinks_replicate hL hν c z μ) hUV

/-- **The block-averaging map of a field equal to `U` off the face links**: on the coarse link
`c`, the exponential average of the field on the face link of `c` with the parameters of `U`. -/
theorem torusBlockAverageMap_eq_expAverage_of_eq (c : LatticeLink (ι → ZMod N) ι) :
    torusBlockAverageMap L N V c = Unitary.expAverage A
      (fun k : columnLoops L ν c.dir ↦ loopWeight L k.1)
      (fun k ↦ prefixTransport L N c.site c.dir U k.1)
      (fun k ↦ suffixTransport L N c.site c.dir U k.1) (offColumnGenerator L N ν c.site c.dir U)
      (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
        (List.replicate L (c.dir, true))) (V (faceLink L N ν c)) := by
  change blockAverage (Pi.single · 1) L V (torusBlockCenter L N c.site) c.dir = _
  have hpre : (fun k : columnLoops L ν c.dir ↦ prefixTransport L N c.site c.dir V k.1) =
      fun k ↦ prefixTransport L N c.site c.dir U k.1 := funext fun k ↦
    (prefixTransport_eq_of_eq hL hν hUV c.site c.dir (Finset.mem_filter.1 k.2).1).symm
  have hsuf : (fun k : columnLoops L ν c.dir ↦ suffixTransport L N c.site c.dir V k.1) =
      fun k ↦ suffixTransport L N c.site c.dir U k.1 := funext fun k ↦
    (suffixTransport_eq_of_eq hL hν hUV c.site c.dir (Finset.mem_filter.1 k.2).1).symm
  rw [blockAverage_eq_expAverage (hν c.dir) V c.site, hpre, hsuf,
    offColumnGenerator_eq_of_eq hL hν hUV c.site c.dir,
    pathHolonomy_replicate_eq_of_eq hL hν hUV c.site c.dir]

/-- **A loop of the column of a field equal to `U` off the face links** factors through its face
link with the transports of `U` before and after it. -/
theorem loopTransport_eq_of_eq (c : LatticeLink (ι → ZMod N) ι)
    {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} (ht : t ∈ columnLoops L ν c.dir) :
    loopTransport L N c.site c.dir V t = prefixTransport L N c.site c.dir U t *
      V (faceLink L N ν c) * suffixTransport L N c.site c.dir U t := by
  rw [loopTransport_eq_mul_mul (hν c.dir) V c.site ht,
    prefixTransport_eq_of_eq hL hν hUV c.site c.dir (Finset.mem_filter.1 ht).1,
    suffixTransport_eq_of_eq hL hν hUV c.site c.dir (Finset.mem_filter.1 ht).1]

end Local

/-- **The generator off the column is small** when the arguments of all the loops are. -/
theorem norm_offColumnGenerator_le (hL : 0 < L) (z : ι → ZMod N) (μ : ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : ∀ t ∈ loopIndex L, ‖Unitary.argSelfAdjoint (loopTransport L N z μ U t)‖ ≤ η) :
    ‖offColumnGenerator L N ν z μ U‖ ≤ (loopIndex (ι := ι) L).card * η := by
  have hsub : offColumnLoops L ν μ ⊆ loopIndex (ι := ι) L := Finset.filter_subset _ _
  calc ‖offColumnGenerator L N ν z μ U‖
      ≤ ∑ t ∈ offColumnLoops L ν μ, ‖loopWeight L t •
          Unitary.argSelfAdjoint (loopTransport L N z μ U t)‖ := norm_sum_le _ _
    _ ≤ ∑ _t ∈ offColumnLoops L ν μ, η := Finset.sum_le_sum fun t ht ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (loopWeight_pos hL t)]
        calc loopWeight L t * ‖Unitary.argSelfAdjoint (loopTransport L N z μ U t)‖
            ≤ 1 * η := mul_le_mul (loopWeight_le_one hL t) (hη t (hsub ht)) (norm_nonneg _)
              zero_le_one
          _ = η := one_mul η
    _ = (offColumnLoops L ν μ).card * η := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (loopIndex (ι := ι) L).card * η := by
        gcongr

section SmallColumn

variable [NeZero L] [NeZero N] {ε : ℝ} (hε : 0 ≤ ε)
  {U : LatticeLink (ι → ZMod (L * N)) ι → unitary A}
  (hU : U ∈ smallPlaquetteSet (A := A) (Pi.single · (1 : ZMod (L * N))) ε)
include hε hU

omit [NeZero L] [NeZero N] in
/-- On small plaquettes every loop is within `((d + 1) L)² ε` of `1`. -/
theorem norm_loopTransport_sub_one_le (z : ι → ZMod N) (μ : ι)
    {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} (ht : t ∈ loopIndex L) :
    ‖((loopTransport L N z μ U t : unitary A) : A) - 1‖ ≤
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * ε := by
  obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
  have hlen : ((t.2.1.length + L : ℕ) : ℝ) ≤ ((Fintype.card ι + 1) * L : ℕ) := by
    have := length_le_of_mem_contourFamily hn hΓ
    exact_mod_cast (by nlinarith : t.2.1.length + L ≤ (Fintype.card ι + 1) * L)
  refine (norm_pathHolonomy_blockLoopWord_sub_one_le (fun p ↦ (hU p).le) hε hΓ hΓ' _).trans ?_
  gcongr
  exact_mod_cast hlen

omit [NeZero L] [NeZero N] in
/-- On small plaquettes the transports before the face link along two loops of the column are
within `2 (d L)² ε` of each other. -/
theorem norm_prefixTransport_sub_le (z : ι → ZMod N) {μ : ι} (hνμ : ν μ ≠ μ)
    {k k' : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} (hk : k ∈ columnLoops L ν μ)
    (hk' : k' ∈ columnLoops L ν μ) :
    ‖((prefixTransport L N z μ U k : unitary A) : A) - prefixTransport L N z μ U k'‖ ≤
      2 * ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * ε := by
  obtain ⟨hk, hcol⟩ := Finset.mem_filter.1 hk
  obtain ⟨hk', hcol'⟩ := Finset.mem_filter.1 hk'
  obtain ⟨hn, hΓ, -⟩ := mem_loopIndex.1 hk
  obtain ⟨hn', hΓ₁, -⟩ := mem_loopIndex.1 hk'
  have h₁ := norm_pathHolonomy_loopPrefix_sub_le (N := N) hε (fun p ↦ (hU p).le) z hνμ hn hcol hΓ
  have h₂ := norm_pathHolonomy_loopPrefix_sub_le (N := N) hε (fun p ↦ (hU p).le) z hνμ hn' hcol'
    hΓ₁
  rw [norm_sub_rev] at h₂
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add h₁ h₂
    _ = _ := by ring

/-- On small plaquettes the transports after the face link along two loops of the column are
within `2 (d L)² ε` of each other. -/
theorem norm_suffixTransport_sub_le (z : ι → ZMod N) {μ : ι} (hνμ : ν μ ≠ μ)
    {k k' : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} (hk : k ∈ columnLoops L ν μ)
    (hk' : k' ∈ columnLoops L ν μ) :
    ‖((suffixTransport L N z μ U k : unitary A) : A) - suffixTransport L N z μ U k'‖ ≤
      2 * ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * ε := by
  obtain ⟨hk, hcol⟩ := Finset.mem_filter.1 hk
  obtain ⟨hk', hcol'⟩ := Finset.mem_filter.1 hk'
  obtain ⟨hn, -, hΓ'⟩ := mem_loopIndex.1 hk
  obtain ⟨hn', -, hΓ₁⟩ := mem_loopIndex.1 hk'
  have hs : blockSite L N z (k.1 + Pi.single μ (facePosition L k.1 μ : ℤ)) =
      blockSite L N z (k'.1 + Pi.single μ (facePosition L k'.1 μ : ℤ)) :=
    (congrArg LatticeLink.site (mk_blockSite_facePosition_eq_faceLink (N := N) z hνμ hn hcol)).trans
      (congrArg LatticeLink.site (mk_blockSite_facePosition_eq_faceLink z hνμ hn' hcol')).symm
  have h₁ := norm_pathHolonomy_loopSuffix_sub_le hε (fun p ↦ (hU p).le) z hνμ hn hcol hΓ'
  have h₂ := norm_pathHolonomy_loopSuffix_sub_le hε (fun p ↦ (hU p).le) z hνμ hn' hcol' hΓ₁
  rw [norm_sub_rev, ← hs] at h₂
  unfold suffixTransport
  rw [← hs]
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add h₁ h₂
    _ = _ := by ring

end SmallColumn

end Column

/-! ### Absolute continuity of the renormalization transformation (0.4) on small fields -/

section Theorem

variable [FiniteDimensional ℂ A] [Nontrivial ι] {G : Type*} [Group G] [TopologicalSpace G]
  (τ : G →* unitary A) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (j : E →ₗᵢ[ℝ] selfAdjoint A) (p : selfAdjoint A →L[ℝ] E)

omit [FiniteDimensional ℂ A] [Nontrivial ι] in
/-- **On small fields the coarse field is coordinatewise in the face links**, for fields with
values in a subgroup `τ : G →* unitary A` with Lie algebra `j : E → 𝔲` (`exp (i j E) ⊆ τ G`, the
arguments of the elements of `G` within `r₁` of `1` in the image of `j`) and a coarse map `M` of
`G`-fields lifting the double-contour average (0.4) of the field in `unitary A` on small fields
(`hM`): for a field `U` with small plaquettes there are boxes `O c` and the exponential averages
`φ c` in `G` (`Unitary.subgroupExpAverage`), pushing `μG` on the boxes to absolutely continuous
measures, such that every field `V` with small plaquettes equal to `U` off the face links has its
face link of `c` in `O c` and its coarse link `c` equal to `φ c` of it. The one-link step on each
column is the hypothesis `hone`, with radius `δ μ ≤ r₁ / 3`; the bounds on `ε` make the
translates, the generator off the column and the loops smaller than it. -/
theorem exists_subgroupExpAverage_box_of_mem_smallPlaquetteSet [IsTopologicalGroup G] {L N : ℕ}
    [NeZero L] [NeZero N] (hL : 2 ≤ L) {ν : ι → ι} (hν : ∀ μ, ν μ ≠ μ) (hτ : Topology.IsEmbedding τ)
    (hexp : ∀ x : E, selfAdjoint.expUnitary (j x) ∈ Set.range τ) {r₁ : ℝ}
    (hr₁ : ∀ g : G, ‖(τ g : A) - 1‖ < r₁ → j (p (Unitary.argSelfAdjoint (τ g))) =
      Unitary.argSelfAdjoint (τ g))
    [MeasurableSpace G] [OpensMeasurableSpace G] (μG : Measure G)
    {t₀ : ι → Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)}
    (ht₀ : ∀ μ, t₀ μ ∈ columnLoops L ν μ) {δ : ι → ℝ}
    (hone : ∀ μ (a b : columnLoops L ν μ → G) (K : E) (P : G) (ψ : G → G),
      (∀ k, ‖(τ (a k * (a ⟨t₀ μ, ht₀ μ⟩)⁻¹) : A) - 1‖ < δ μ) →
      (∀ k, ‖(τ ((b ⟨t₀ μ, ht₀ μ⟩)⁻¹ * b k) : A) - 1‖ < δ μ) → ‖K‖ < δ μ →
      (∀ g, ‖(τ (a ⟨t₀ μ, ht₀ μ⟩ * g * b ⟨t₀ μ, ht₀ μ⟩) : A) - 1‖ < δ μ →
        τ (ψ g) = Unitary.expAverage A (fun k ↦ loopWeight L k.1) (τ ∘ a) (τ ∘ b) (j K) (τ P)
          (τ g)) →
        AEMeasurable ψ
          (μG.restrict {g | ‖(τ (a ⟨t₀ μ, ht₀ μ⟩ * g * b ⟨t₀ μ, ht₀ μ⟩) : A) - 1‖ < δ μ}) ∧
        (μG.restrict {g | ‖(τ (a ⟨t₀ μ, ht₀ μ⟩ * g * b ⟨t₀ μ, ht₀ μ⟩) : A) - 1‖ < δ μ}).map ψ ≪
          μG)
    (hδr₁ : ∀ μ, 3 * δ μ ≤ r₁) {ε η : ℝ} (hε : 0 ≤ ε)
    (hloop : ∀ μ, (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * ε < δ μ)
    (hpair : ∀ μ, 2 * ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * ε < δ μ) (hη0 : 0 ≤ η)
    (hη : ∀ u : unitary A, ‖(u : A) - 1‖ ≤ (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * ε →
      ‖Unitary.argSelfAdjoint u‖ ≤ η)
    (hηδ : ∀ μ, ((loopIndex (ι := ι) L).card : ℝ) * η < δ μ)
    {M : (LatticeLink (ι → ZMod (L * N)) ι → G) → LatticeLink (ι → ZMod N) ι → G}
    (hM : ∀ V, τ ∘ V ∈ smallPlaquetteSet (A := A) (Pi.single · (1 : ZMod (L * N))) ε →
      ∀ c, τ (M V c) = torusBlockAverageMap L N (τ ∘ V) c)
    {U : LatticeLink (ι → ZMod (L * N)) ι → G}
    (hU : τ ∘ U ∈ smallPlaquetteSet (A := A) (Pi.single · (1 : ZMod (L * N))) ε) :
    ∃ (O : LatticeLink (ι → ZMod N) ι → Set G) (φ : LatticeLink (ι → ZMod N) ι → G → G),
      (∀ c, MeasurableSet (O c)) ∧ (∀ c, AEMeasurable (φ c) (μG.restrict (O c))) ∧
      (∀ c, (μG.restrict (O c)).map (φ c) ≪ μG) ∧
      ∀ V, τ ∘ V ∈ smallPlaquetteSet (A := A) (Pi.single · (1 : ZMod (L * N))) ε →
        (∀ l, l ∉ Set.range (faceLink L N ν) → U l = V l) →
          ∀ c, V (faceLink L N ν c) ∈ O c ∧ M V c = φ c (V (faceLink L N ν c)) := by
  -- the exponential average in `G` on each coarse link
  let a (c : LatticeLink (ι → ZMod N) ι) (k : columnLoops L ν c.dir) : G :=
    prefixTransport L N c.site c.dir U k.1
  let b (c : LatticeLink (ι → ZMod N) ι) (k : columnLoops L ν c.dir) : G :=
    suffixTransport L N c.site c.dir U k.1
  let K (c : LatticeLink (ι → ZMod N) ι) : E := p (offColumnGenerator L N ν c.site c.dir (τ ∘ U))
  let P (c : LatticeLink (ι → ZMod N) ι) : G :=
    pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site) (List.replicate L (c.dir, true))
  let k₀ (c : LatticeLink (ι → ZMod N) ι) : columnLoops L ν c.dir := ⟨t₀ c.dir, ht₀ c.dir⟩
  -- their images in `unitary A` are the parameters of the field in `unitary A`
  have hτa (c : LatticeLink (ι → ZMod N) ι) (k : columnLoops L ν c.dir) :
      τ (a c k) = prefixTransport L N c.site c.dir (τ ∘ U) k.1 := map_pathHolonomy U τ _ _
  have hτb (c : LatticeLink (ι → ZMod N) ι) (k : columnLoops L ν c.dir) :
      τ (b c k) = suffixTransport L N c.site c.dir (τ ∘ U) k.1 := map_pathHolonomy U τ _ _
  have hτP (c : LatticeLink (ι → ZMod N) ι) : τ (P c) = pathHolonomy (Pi.single · 1) (τ ∘ U)
      (torusBlockCenter L N c.site) (List.replicate L (c.dir, true)) := map_pathHolonomy U τ _ _
  have hτloop (c : LatticeLink (ι → ZMod N) ι)
      (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) :
      τ (loopTransport L N c.site c.dir U t) = loopTransport L N c.site c.dir (τ ∘ U) t :=
    map_pathHolonomy U τ _ _
  -- the generator off the column is in the Lie algebra
  have hjK (c : LatticeLink (ι → ZMod N) ι) :
      j (K c) = offColumnGenerator L N ν c.site c.dir (τ ∘ U) := by
    simp only [K, offColumnGenerator, map_sum, map_smul]
    refine Finset.sum_congr rfl fun t ht ↦ congrArg _ ?_
    rw [← hτloop]
    refine hr₁ _ ?_
    rw [hτloop]
    have h0 : 0 ≤ (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * ε := mul_nonneg (by positivity) hε
    exact (norm_loopTransport_sub_one_le hε hU c.site c.dir
      (Finset.filter_subset _ _ ht)).trans_lt ((hloop c.dir).trans_le
        (by linarith [hδr₁ c.dir, hloop c.dir]))
  -- the translates are close to `1` and the generator off the column is small
  have hα (c : LatticeLink (ι → ZMod N) ι) (k : columnLoops L ν c.dir) :
      ‖(τ (a c k * (a c (k₀ c))⁻¹) : A) - 1‖ < δ c.dir := by
    rw [map_mul, map_inv, hτa, hτa, ← CStarRing.norm_coe_unitary_sub]
    exact (norm_prefixTransport_sub_le hε hU c.site (hν c.dir) k.2 (k₀ c).2).trans_lt
      (hpair c.dir)
  have hβ (c : LatticeLink (ι → ZMod N) ι) (k : columnLoops L ν c.dir) :
      ‖(τ ((b c (k₀ c))⁻¹ * b c k) : A) - 1‖ < δ c.dir := by
    rw [map_mul, map_inv, hτb, hτb, CStarRing.norm_coe_unitary_inv_mul_sub_one]
    exact (norm_suffixTransport_sub_le hε hU c.site (hν c.dir) k.2 (k₀ c).2).trans_lt
      (hpair c.dir)
  have hK (c : LatticeLink (ι → ZMod N) ι) : ‖K c‖ < δ c.dir := by
    rw [← j.norm_map, hjK]
    exact (norm_offColumnGenerator_le (by omega) c.site c.dir (τ ∘ U) hη0 fun t ht ↦
      hη _ (norm_loopTransport_sub_one_le hε hU c.site c.dir ht)).trans_lt (hηδ c.dir)
  -- the exponential average in `G` lifts the exponential average on the box
  let ψ (c : LatticeLink (ι → ZMod N) ι) : G → G := Unitary.subgroupExpAverage τ j p hexp
    (fun k : columnLoops L ν c.dir ↦ loopWeight L k.1) (a c) (b c) (K c) (P c)
  have hψ (c : LatticeLink (ι → ZMod N) ι) (g : G)
      (hg : ‖(τ (a c (k₀ c) * g * b c (k₀ c)) : A) - 1‖ < δ c.dir) :
      τ (ψ c g) = Unitary.expAverage A (fun k : columnLoops L ν c.dir ↦ loopWeight L k.1)
        (τ ∘ a c) (τ ∘ b c) (j (K c)) (τ (P c)) (τ g) :=
    Unitary.apply_subgroupExpAverage τ j p hexp _ _ _ _ _ fun k ↦ hr₁ _
      ((Unitary.norm_coe_mul_mul_sub_one_lt τ (a c) (b c) (k₀ c) (hα c) (hβ c) hg k).trans_le
        (hδr₁ c.dir))
  have hOo (c : LatticeLink (ι → ZMod N) ι) :
      IsOpen {g | ‖(τ (a c (k₀ c) * g * b c (k₀ c)) : A) - 1‖ < δ c.dir} :=
    isOpen_lt ((continuous_subtype_val.comp (hτ.continuous.comp
      ((continuous_const.mul continuous_id).mul continuous_const))).sub continuous_const).norm
      continuous_const
  have hac (c : LatticeLink (ι → ZMod N) ι) :=
    hone c.dir (a c) (b c) (K c) (P c) (ψ c) (hα c) (hβ c) (hK c) (hψ c)
  refine ⟨fun c ↦ {g | ‖(τ (a c (k₀ c) * g * b c (k₀ c)) : A) - 1‖ < δ c.dir}, ψ,
    fun c ↦ (hOo c).measurableSet, fun c ↦ (hac c).1, fun c ↦ (hac c).2, fun V hV hUV c ↦ ?_⟩
  have hUV' (l : LatticeLink (ι → ZMod (L * N)) ι) (hl : l ∉ Set.range (faceLink L N ν)) :
      (τ ∘ U) l = (τ ∘ V) l :=
    congrArg τ (hUV l hl)
  have hbox : ‖(τ (a c (k₀ c) * V (faceLink L N ν c) * b c (k₀ c)) : A) - 1‖ < δ c.dir := by
    have h := loopTransport_eq_of_eq hL hν hUV' c (ht₀ c.dir)
    rw [map_mul, map_mul, hτa, hτb, show prefixTransport L N c.site c.dir (τ ∘ U) (t₀ c.dir) *
      τ (V (faceLink L N ν c)) * suffixTransport L N c.site c.dir (τ ∘ U) (t₀ c.dir) =
        loopTransport L N c.site c.dir (τ ∘ V) (t₀ c.dir) from h.symm]
    exact (norm_loopTransport_sub_one_le hε hV c.site c.dir
      (Finset.mem_filter.1 (ht₀ c.dir)).1).trans_lt (hloop c.dir)
  refine ⟨hbox, hτ.injective ?_⟩
  have hfa : (τ ∘ a c) = fun k ↦ prefixTransport L N c.site c.dir (τ ∘ U) k.1 :=
    funext fun k ↦ hτa c k
  have hfb : (τ ∘ b c) = fun k ↦ suffixTransport L N c.site c.dir (τ ∘ U) k.1 :=
    funext fun k ↦ hτb c k
  rw [hM V hV c, hψ c _ hbox, torusBlockAverageMap_eq_expAverage_of_eq hL hν hUV' c, hjK, hτP,
    hfa, hfb]
  rfl

/-- **The renormalization transformation with the double-contour average (0.4) is absolutely
continuous on small fields, for fields with values in a subgroup of the unitary group**
(T. Bałaban, CMP 109 (1987), (0.4), (0.13), (1.2)): let `τ : G →* unitary A` be a topological
embedding of a second countable topological group into the unitary group of a finite-dimensional
C⋆-algebra, with Lie algebra `j : E → 𝔲`, `p ∘ j = id`, `exp (i j E) ⊆ τ G`, and the arguments of
the elements of `G` near `1` in the image of `j`; let `μG` be a bi-invariant probability on `G`
positive on open sets (its Haar probability), and `M` a coarse map of `G`-fields, almost
everywhere measurable on `D`, lifting the double-contour average of the field in `unitary A` on
small fields (`hM`). For blocks of side `L ≥ 2`, in dimension at least `2`, for all small `ε`,
the renormalization transformation `blockTransform μG D M ρ` of every density `ρ` vanishing off
the fields with plaquette holonomies within `ε` of `1` is absolutely continuous with respect to
the product `μG^{coarse}`.

Each coarse link `c` is assigned a face link `f(c)`, one step off its axis: the face links of
distinct coarse links are distinct, and `f(c)` is traversed by the loops of `c` through its
column only, once each, and by no other loop or coarse link. Fixing the field off the face links,
the coarse field is therefore a coordinatewise function of the field on the face links; on small
fields the coordinate at `c` is the exponential average `g ↦ exp (i j (∑ₖ wₖ p (arg (aₖ g bₖ)) +
K)) P` in `G` whose translates are close (`norm_prefixTransport_sub_le`,
`norm_suffixTransport_sub_le`), so it pulls back null sets
(`Unitary.exists_measure_inter_preimage_eq_zero_of_apply_eq_expAverage`), and Fubini
(`blockTransform_absolutelyContinuous_of_faceLink`) concludes. -/
theorem eventually_blockTransform_absolutelyContinuous_of_isEmbedding [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {L N : ℕ} [NeZero L]
    [NeZero N] (hL : 2 ≤ L) (hτ : Topology.IsEmbedding τ) (hp : ∀ x, p (j x) = x)
    (hexp : ∀ x : E, selfAdjoint.expUnitary (j x) ∈ Set.range τ)
    (harg : ∃ r > 0, ∀ g : G, ‖(τ g : A) - 1‖ < r →
      j (p (Unitary.argSelfAdjoint (τ g))) = Unitary.argSelfAdjoint (τ g))
    (μG : Measure G) [IsProbabilityMeasure μG] [μG.IsMulLeftInvariant] [μG.IsMulRightInvariant]
    [μG.IsOpenPosMeasure] {D : Set (LatticeLink (ι → ZMod (L * N)) ι → G)}
    {M : (LatticeLink (ι → ZMod (L * N)) ι → G) → LatticeLink (ι → ZMod N) ι → G}
    (hMD : AEMeasurable M ((Measure.pi fun _ ↦ μG).restrict D))
    (hM : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ V,
      τ ∘ V ∈ smallPlaquetteSet (A := A) (Pi.single · (1 : ZMod (L * N))) ε →
        ∀ c, τ (M V c) = torusBlockAverageMap L N (τ ∘ V) c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ρ : (LatticeLink (ι → ZMod (L * N)) ι → G) → ℝ≥0∞,
      (∀ U, τ ∘ U ∉ smallPlaquetteSet (A := A) (Pi.single · (1 : ZMod (L * N))) ε → ρ U = 0) →
        blockTransform μG D M ρ ≪ Measure.pi fun _ ↦ μG := by
  classical
  obtain ⟨r₁, hr₁, hr₁j⟩ := harg
  -- a direction off each direction, and the reference loop of each column
  choose ν hν using fun μ : ι ↦ exists_ne μ
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ι → Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool),
      ∀ μ, t₀ μ ∈ columnLoops L ν μ :=
    ⟨fun μ ↦ ⟨faceOffset L (ν μ) μ, axialWord (faceOrder (ν μ) μ) (faceOffset L (ν μ) μ),
      axialWord (faceOrder (ν μ) μ) (faceOffset L (ν μ) μ)⟩, fun μ ↦
      Finset.mem_filter.2 ⟨mem_loopIndex.2 ⟨faceOffset_mem_blockOffsets hL (hν μ),
        axialWord_faceOrder_mem_contourFamily (hν μ) _,
        axialWord_faceOrder_mem_contourFamily (hν μ) _⟩, fun _ _ ↦ rfl⟩⟩
  -- the one-link step on each column, with radius at most `r₁ / 3`
  choose δ' hδ'pos hδ'2 hone' using fun μ : ι ↦
    Unitary.exists_absolutelyContinuous_map_restrict_of_apply_eq_expAverage τ j p hτ hp hexp
      ⟨r₁, hr₁, hr₁j⟩ μG (κ := columnLoops L ν μ) (fun k ↦ loopWeight L k.1)
      (fun k ↦ loopWeight_pos (by omega) k.1) ⟨t₀ μ, ht₀ μ⟩
  set δ : ι → ℝ := fun μ ↦ min (δ' μ) (r₁ / 3) with hδ_def
  have hδpos (μ : ι) : 0 < δ μ := lt_min (hδ'pos μ) (by positivity)
  have hδr₁ (μ : ι) : 3 * δ μ ≤ r₁ := by
    have := min_le_right (δ' μ) (r₁ / 3)
    linarith
  have hone (μ : ι) := hone' μ (δ μ) (min_le_left _ _)
  obtain ⟨μ₀⟩ := (inferInstance : Nonempty ι)
  set δ₀ := Finset.univ.inf' ⟨μ₀, Finset.mem_univ _⟩ δ with hδ₀_def
  have hδ₀pos : 0 < δ₀ := (Finset.lt_inf'_iff _).2 fun μ _ ↦ hδpos μ
  have hδ₀le (μ : ι) : δ₀ ≤ δ μ := Finset.inf'_le _ (Finset.mem_univ μ)
  -- the arguments of the loops near `1` are small
  set c₀ : ℝ := ((loopIndex L : Finset (Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool))).card : ℝ)
  have hc₀ : 0 ≤ c₀ := Nat.cast_nonneg _
  obtain ⟨δη, hδη, hδη'⟩ :=
    Unitary.exists_norm_argSelfAdjoint_lt (A := A) (ε := δ₀ / (c₀ + 1)) (by positivity)
  have hC₁ : 0 ≤ (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 := by positivity
  have hC₂ : 0 ≤ 2 * ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 := by positivity
  have hε₀ : 0 < min 1 (min δ₀ δη) / ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 +
      2 * ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 + 1) := by positivity
  filter_upwards [hM, Ioo_mem_nhdsGT hε₀] with ε hMε hε ρ hρ
  obtain ⟨hε, hεlt⟩ := hε
  have hb : ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 +
      2 * ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 + 1) * ε < min 1 (min δ₀ δη) := by
    rwa [lt_div_iff₀ (by positivity), mul_comm] at hεlt
  have hm₁ : min 1 (min δ₀ δη) ≤ 1 := min_le_left _ _
  have hm₂ : min 1 (min δ₀ δη) ≤ δ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hm₃ : min 1 (min δ₀ δη) ≤ δη := (min_le_right _ _).trans (min_le_right _ _)
  have hC₁ε : (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * ε < min 1 (min δ₀ δη) := by nlinarith
  have hC₂ε : 2 * ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * ε < δ₀ := by nlinarith
  set e : ι → ι → ZMod (L * N) := (Pi.single · 1)
  have hτc : Continuous fun V : LatticeLink (ι → ZMod (L * N)) ι → G ↦ τ ∘ V :=
    continuous_pi fun l ↦ hτ.continuous.comp (continuous_apply l)
  set S := (fun V : LatticeLink (ι → ZMod (L * N)) ι → G ↦ τ ∘ V) ⁻¹'
    smallPlaquetteSet (A := A) e ε
  have hSD : smallPlaquetteSet (A := A) e ε ⊆ torusBlockAverageDomain L N :=
    smallPlaquetteSet_subset_torusBlockAverageDomain hε (by linarith)
  have hSo : IsOpen S := (isOpen_smallPlaquetteSet _ _).preimage hτc
  have hMc : ContinuousOn M S := continuousOn_pi.2 fun c ↦ hτ.isInducing.continuousOn_iff.2
    ((continuousOn_pi.1 (continuousOn_torusBlockAverageMap.comp hτc.continuousOn
      fun V hV ↦ hSD hV) c).congr fun V hV ↦ hMε V hV c)
  refine blockTransform_absolutelyContinuous_of_faceLink hL hν μG μG hMD hSo.measurableSet
    (fun N' hN' ↦ hMc.measurableSet_inter_preimage hSo.measurableSet hN') hρ fun U hU ↦ ?_
  exact exists_subgroupExpAverage_box_of_mem_smallPlaquetteSet τ j p hL hν hτ hexp hr₁j μG ht₀
    hone hδr₁ hε.le (fun μ ↦ (by linarith [hδ₀le μ])) (fun μ ↦ hC₂ε.trans_le (hδ₀le μ))
    (η := δ₀ / (c₀ + 1)) (by positivity) (fun u hu ↦ (hδη' u (hu.trans_lt (by linarith))).le)
    (fun μ ↦ by
      refine lt_of_lt_of_le ?_ (hδ₀le μ)
      change c₀ * (δ₀ / (c₀ + 1)) < δ₀
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith) hMε hU

variable [MeasurableSpace A] [BorelSpace A]

/-- **The renormalization transformation with the double-contour average (0.4) is absolutely
continuous on small fields** (T. Bałaban, CMP 109 (1987), (0.4), (0.13), (1.2)): for blocks of
side `L ≥ 2`, in dimension at least `2`, for a bi-invariant probability `μH` on the unitary group
of a finite-dimensional C⋆-algebra, positive on open sets (its Haar probability), and for all
small `ε`, the renormalization transformation `Tρ` of every density `ρ` vanishing off the fields
with plaquette holonomies within `ε` of `1` is absolutely continuous with respect to the product
`μH^{coarse}` of `μH` over the coarse links: the case `τ = id` of
`eventually_blockTransform_absolutelyContinuous_of_isEmbedding`. -/
theorem eventually_torusBlockTransform_absolutelyContinuous {L N : ℕ} [NeZero L] [NeZero N]
    (hL : 2 ≤ L) (μH : Measure (unitary A)) [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant]
    [μH.IsMulRightInvariant] [μH.IsOpenPosMeasure] :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ρ : (LatticeLink (ι → ZMod (L * N)) ι → unitary A) → ℝ≥0∞,
      (∀ U ∉ smallPlaquetteSet (A := A) (Pi.single · (1 : ZMod (L * N))) ε, ρ U = 0) →
        torusBlockTransform μH L N ρ ≪ Measure.pi fun _ ↦ μH := by
  filter_upwards [eventually_blockTransform_absolutelyContinuous_of_isEmbedding (ι := ι) (L := L)
    (N := N)
    (MonoidHom.id (unitary A)) (LinearIsometry.id (R := ℝ) (E := selfAdjoint A))
    (ContinuousLinearMap.id ℝ (selfAdjoint A)) hL Topology.IsEmbedding.id (fun _ ↦ rfl)
    (fun _ ↦ ⟨_, rfl⟩) ⟨1, one_pos, fun _ _ ↦ rfl⟩ μH (aemeasurable_torusBlockAverageMap _)
    (Eventually.of_forall fun _ _ _ _ ↦ rfl)] with ε h ρ hρ
  exact h ρ hρ

/-- **The effective action of (0.4) on small fields** (CMP 109 (0.13), (0.17)): for all small `ε`
and every measurable density `ρ` of finite integral on the domain vanishing off the fields with
plaquette holonomies within `ε` of `1`, the renormalization transformation has the density
`exp A_{k+1}` with respect to `μH^{coarse}`, `A_{k+1} = log (d(Tρ)/dμH^{coarse})`. -/
theorem eventually_torusBlockTransform_eq_withDensity {L N : ℕ} [NeZero L] [NeZero N]
    (hL : 2 ≤ L) (μH : Measure (unitary A)) [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant]
    [μH.IsMulRightInvariant] [μH.IsOpenPosMeasure] :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ρ : (LatticeLink (ι → ZMod (L * N)) ι → unitary A) → ℝ≥0∞,
      Measurable ρ →
      ∫⁻ U in torusBlockAverageDomain L N, ρ U ∂(Measure.pi fun _ ↦ μH) ≠ ∞ →
      (∀ U ∉ smallPlaquetteSet (A := A) (Pi.single · (1 : ZMod (L * N))) ε, ρ U = 0) →
        torusBlockTransform μH L N ρ = (Measure.pi fun _ ↦ μH).withDensity fun V ↦
          EReal.exp (blockTransformAction μH μH (torusBlockAverageDomain L N)
            (torusBlockAverageMap L N) ρ V) := by
  filter_upwards [eventually_torusBlockTransform_absolutelyContinuous (ι := ι) (N := N) hL μH]
    with ε hε ρ hρm hfin hρ
  have := isFiniteMeasure_blockTransform (ν := μH) (aemeasurable_torusBlockAverageMap _) hρm hfin
  exact blockTransform_eq_withDensity_density μH μH (hε ρ hρ)

end Theorem

end LatticeGauge
