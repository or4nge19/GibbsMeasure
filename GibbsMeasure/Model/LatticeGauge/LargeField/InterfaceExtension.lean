/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AxialEstimate
public import GibbsMeasure.Model.LatticeGauge.FaceExtension
public import GibbsMeasure.Model.LatticeGauge.TorusFrame

/-!
# The extension of the coarse data across an interface

T. Bałaban, CMP 102b (1985) 255, (11), p. 259: in the induction on the number of levels, the data
`V` of a domain `Ω` of the coarse level are replaced by a configuration `V₀` of the fine level with
average `V`, and the fine field equal to `V₀` on `Ω` and to the fine data `U` outside is again a
small field, with a constant `C ε₁`. The source says that `V₀` "can easily be constructed"; the
construction needs the data in a local axial gauge near the interface, which is what this file
does.

**The construction.** Put `U` in the block axial gauge `w` of an ordering of the directions
(`exists_torusBlockAxialGauge`, `w = 1` at the block centres), and take `V₀` the face-constant
extension of `V` read in this frame (`frameExtension`). It averages exactly to `V`
(`torusSpecialUnitaryBlockAverageMap_frameExtension`). After the frame, the fine field of the
interface (`interfaceField`) is within `η = (1 + π / 2) (2 (d + 1) L)² δ` of the face-constant
extension of the coarse field of the interface (`interfaceCoarseField`, CMP 102b (7): `V` on the
coarse links touching `Ω`, the average of `U` elsewhere) on every fine link
(`norm_interfaceField_sub_faceExtension_le`):

* on a link touching `Ω` both are the extension of `V`;
* on a link inside an outer block, the link is within `(2 d L + 1)² δ` of `1`
  (`norm_sub_one_le_of_torusAxial_of_blockBox`);
* on a link across the face of two outer blocks, the link is within `(2 d L + L + 1)² δ` of the
  straight transport between the centres
  (`norm_sub_pathHolonomy_replicate_le_of_torusAxial_of_box`),
  and so is the average, within `π / 2 (2 (d + 1) L)² δ`
  (`norm_torusSpecialUnitaryBlockAverageMap_sub_pathHolonomy_le_of_box`).

Only the plaquettes of `U` with their corners in the outer blocks enter: the three estimates are
the cubical loop estimate of a box of `ℤ^ι` over one block or a pair of blocks, read on the torus
through the lift (`norm_pathHolonomy_torusCast_sub_one_le`). Every fine plaquette of the interface
field is then within `4 η + ε` of `1` (`exists_interfaceExtension`), `ε` the curvature bound (7) of
the coarse field of the interface and `δ` that of the plaquettes of `U` outside `Ω`.

The statement is one renormalization step `(ℤ/LM)^ι → (ℤ/M)^ι`, with at least two blocks in
every direction. CMP 102b uses only the approximate form (14) of (11) in the induction; the
average here is exact.

**The exact interface field** (Codex rs31 §3.2). The average on a coarse link `c` reads only links
of the two blocks of `c` and crosses only the face of `c`
(`torusBlockIndex_eq_and_dir_eq_of_mem_blockAverageReadLinks`). On a coarse link with exactly
one end point in `Ω` the interface field above need not average to `V(c)`; the crossing-face
correction (`interfaceCorrection`) replaces `V(c)` there by `V(c) a_c⁻¹ V(c)`, `a_c` the average
of the uncorrected interface field, and the corrected interface field averages exactly to the
coarse field of the interface, also read in any frame equal to `1` at the block centres
(`torusSpecialUnitaryBlockAverageMap_interfaceField_faceExtension_interfaceCorrection`,
`torusSpecialUnitaryBlockAverageMap_interfaceField_frameExtension_interfaceCorrection`).

**The curvature of the exact interface field, at every rank** (rs31 (3.3)–(3.4)). On a crossing
coarse link the uncorrected average `a_c` is within `π (2 (d + 1) L)² δ` of `V(c)`
(`norm_torusSpecialUnitaryBlockAverageMap_interfaceField_faceExtension_sub_le`): the straight
transport is `V(c)`, and every loop of the average is, up to conjugation by `V(c)`, a path from
the centre of the single outer block (`pathHolonomy_blockLoopWord_eq_loopPrefix_mul`,
`norm_pathHolonomy_sub_one_le_of_torusAxial_of_blockBox`); the average is within `π η` of the
straight transport when its loops are within `η` of `1`, with no bound relative to the rank
(`norm_torusSpecialUnitaryBlockAverageMap_sub_pathHolonomy_le_of_loop`). So the corrected
interface field is within `(1 + π) (2 (d + 1) L)² δ` of the extension of the coarse field of the
interface on every fine link (`norm_interfaceField_faceExtension_interfaceCorrection_sub_le`), and
every plaquette is within `4 (1 + π) (2 (d + 1) L)² δ + ε` of `1`
(`exists_interfaceExtension_exact`: CMP 102b (11) with the average exact on every coarse link and
no hypothesis `n (2 (d + 1) L)² δ < 2`).

**The interface extension is local** (rs31 §4.3). The coarse field, the interface field and the
crossing-face correction on a link read the domain only at the blocks of its end points
(`interfaceField_apply_congr`, `interfaceCoarseField_apply_congr`,
`interfaceCorrection_apply_congr`, `faceExtension_apply_congr`); hence the near-extension estimate
on a fine link needs the plaquettes of `U` only in the outer blocks of its end points
(`norm_interfaceField_faceExtension_interfaceCorrection_sub_le_of_blocks`), and
`exists_interfaceExtension_local` bounds every fine plaquette by `4 (1 + π) (2 (d + 1) L)² δ` plus
the distance to `1` of the coarse plaquette of its block, with `δ` read only on the plaquettes of
`U` in the outer blocks of its corners and no loss on the plaquettes inside the domain
(`interfaceField_faceExtension_interfaceCorrection_eq_of_mem`). The global form
`exists_interfaceExtension_exact` is its corollary. The prepared data tower
(`exists_preparedTower`, rs31 §4) uses the local form: at the boundary of a domain of the tower the
plaquettes of `U` are not small.
-/

@[expose] public section

open Real Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### Loops on the torus through a box of `ℤ^ι` -/

section Lift

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {K : ℕ}

omit [Fintype ι] in
/-- **The cubical loop estimate on a torus, through a lift**: if the plaquettes of the torus at the
images of the plaquettes of an integer box are within `δ` of `1`, the transport around a path from
the image of `x`, whose lift from `x` is closed with its vertices in the box, is within `m² δ` of
`1`, `m` its length. -/
theorem norm_pathHolonomy_torusCast_sub_one_le {a b : ι → ℤ} (hab : a ≤ b)
    {U : LatticeLink (ι → ZMod K) ι → unitary A} {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) U
          ⟨ZMod.torusCast K p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ : unitary A) : A) - 1‖ ≤ δ)
    {x : ι → ℤ} {w : List (ι × Bool)}
    (hw : ∀ k ≤ w.length, pathEnd (Pi.single · 1) x (w.take k) ∈ integerBox a b)
    (hclosed : pathEnd (Pi.single · 1) x w = x) :
    ‖((pathHolonomy (Pi.single · 1) U (ZMod.torusCast K x) w : unitary A) : A) - 1‖ ≤
      w.length ^ 2 * δ := by
  rw [← pathHolonomy_comp_map (ZMod.torusCast K) (ZMod.torusCast_single K)]
  refine norm_pathHolonomy_sub_one_le_of_mem_integerBox hab hδ (fun p hp hp' ↦ ?_) hw hclosed
  rw [plaquetteHolonomy_comp_map (ZMod.torusCast K) (ZMod.torusCast_single K)]
  exact hU p hp hp'

omit [Fintype ι] [CStarAlgebra A] in
/-- The corners of a plaquette of `ℤ^ι` with its site and far corner in a box lie in the box. -/
theorem mem_integerBox_of_mem_corners {a b : ι → ℤ} {p : LatticePlaquette (ι → ℤ) ι}
    (hp : p.site ∈ integerBox a b)
    (hp' : p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b) {q : ι → ℤ}
    (hq : q ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ℤ))) :
    q ∈ integerBox a b := fun ν ↦ by
  have h₁ := hp ν
  have h₂ := hp' ν
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact h₁
  all_goals
    simp only [Pi.add_apply, Pi.single_apply] at h₂ ⊢
    split_ifs at h₂ ⊢ <;> omega

omit [Fintype ι] [CStarAlgebra A] in
/-- The corners of the image of a plaquette of `ℤ^ι` on the torus are the images of its
corners. -/
theorem exists_eq_torusCast_of_mem_corners {p : LatticePlaquette (ι → ℤ) ι} {q : ι → ZMod K}
    (hq : q ∈ ({ZMod.torusCast K p.site, ZMod.torusCast K p.site + Pi.single p.dir1 1,
      ZMod.torusCast K p.site + Pi.single p.dir2 1,
      ZMod.torusCast K p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod K))) :
    ∃ q' ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ℤ)),
        q = ZMod.torusCast K q' := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨_, Set.mem_insert _ _, rfl⟩
  · exact ⟨_, Set.mem_insert_of_mem _ (Set.mem_insert _ _), by rw [map_add, ZMod.torusCast_single]⟩
  · exact ⟨_, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
      by rw [map_add, ZMod.torusCast_single]⟩
  · exact ⟨_, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)),
      by rw [map_add, map_add, ZMod.torusCast_single, ZMod.torusCast_single]⟩

end Lift

/-! ### The box of a block and of a pair of blocks -/

section Blocks

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L M : ℕ} [NeZero L] [NeZero M]

variable (L) in
/-- The lift `L z + ⌊L / 2⌋` to `ℤ^ι` of the centre of the block `z`. -/
def blockCentreLift (z : ι → ZMod M) : ι → ℤ :=
  fun ν ↦ ((L * (z ν).val + L / 2 : ℕ) : ℤ)

variable (L) in
/-- The lower corner `L z` of the box of the block `z` in `ℤ^ι`. -/
def blockBoxLow (z : ι → ZMod M) : ι → ℤ :=
  fun ν ↦ blockCentreLift L z ν - (L / 2 : ℕ)

variable (L) in
/-- The upper corner of the box of the block `z` in `ℤ^ι`, extended by `j` layers along `μ`. -/
def blockBoxHigh (z : ι → ZMod M) (μ : ι) (j : ℕ) : ι → ℤ :=
  fun ν ↦ blockCentreLift L z ν + ((L : ℤ) - (L / 2 : ℕ) - 1) + (Pi.single μ (j : ℤ) : ι → ℤ) ν

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero M] in
theorem torusCast_blockCentreLift (z : ι → ZMod M) :
    ZMod.torusCast (L * M) (blockCentreLift L z) = torusBlockCenter L M z := by
  funext ν
  simp only [ZMod.torusCast_apply, blockCentreLift, torusBlockCenter, Int.cast_natCast]

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero M] in
theorem torusCast_blockCentreLift_add (z : ι → ZMod M) (d : ι → ℤ) :
    ZMod.torusCast (L * M) (blockCentreLift L z + d) =
      torusBlockCenter L M z + fun ν ↦ (d ν : ZMod (L * M)) := by
  rw [map_add, torusCast_blockCentreLift]
  rfl

omit [Fintype ι] [NeZero M] in
theorem blockBoxLow_le (z : ι → ZMod M) (μ : ι) (j : ℕ) :
    blockBoxLow L z ≤ blockBoxHigh L z μ j := fun ν ↦ by
  have hL := NeZero.pos L
  have hL2 : L / 2 < L := Nat.div_lt_self hL one_lt_two
  have hj : (0 : ℤ) ≤ (Pi.single μ (j : ℤ) : ι → ℤ) ν := by
    by_cases h : ν = μ
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]
  simp only [blockBoxLow, blockBoxHigh]
  omega

omit [Fintype ι] [NeZero L] [NeZero M] in
/-- A site at a bounded offset from the lifted centre lies in the box. -/
theorem blockCentreLift_add_mem {z : ι → ZMod M} {μ : ι} {j : ℕ} {d : ι → ℤ}
    (hd : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ d ν ∧ d ν < L - (L / 2 : ℕ) + (Pi.single μ (j : ℤ) : ι → ℤ) ν) :
    blockCentreLift L z + d ∈ integerBox (blockBoxLow L z) (blockBoxHigh L z μ j) := fun ν ↦ by
  have := hd ν
  simp only [Pi.add_apply, blockBoxLow, blockBoxHigh]
  omega

omit [Fintype ι] in
/-- **The box of a pair of blocks lies over the pair**: the image of a site of the box of `z`
extended by `L` layers along `μ` lies in the block `z` or in the block `z + e μ`. -/
theorem torusBlockIndex_torusCast_mem_pair {z : ι → ZMod M} {μ : ι} {v : ι → ℤ}
    (hv : v ∈ integerBox (blockBoxLow L z) (blockBoxHigh L z μ L)) :
    torusBlockIndex L M (ZMod.torusCast (L * M) v) = z ∨
      torusBlockIndex L M (ZMod.torusCast (L * M) v) = z + Pi.single μ 1 := by
  have e : v = blockCentreLift L z + (v - blockCentreLift L z) := by abel
  rw [e, torusCast_blockCentreLift_add]
  refine torusBlockIndex_torusBlockCenter_add_mem_pair z μ (fun ν hν ↦ ?_) ?_
  · have := hv ν
    simp only [blockBoxLow, blockBoxHigh, Pi.single_eq_of_ne hν, add_zero] at this
    simp only [Pi.sub_apply]
    omega
  · have := hv μ
    simp only [blockBoxLow, blockBoxHigh, Pi.single_eq_same] at this
    simp only [Pi.sub_apply]
    omega

omit [Fintype ι] in
/-- **The box of a block lies over the block.** -/
theorem torusBlockIndex_torusCast_eq {z : ι → ZMod M} {μ : ι} {v : ι → ℤ}
    (hv : v ∈ integerBox (blockBoxLow L z) (blockBoxHigh L z μ 0)) :
    torusBlockIndex L M (ZMod.torusCast (L * M) v) = z := by
  have e : v = blockCentreLift L z + (v - blockCentreLift L z) := by abel
  rw [e, torusCast_blockCentreLift_add]
  refine (torusBlockIndex_torusBlockOffset_torusBlockCenter_add z fun ν ↦ ?_).1
  have := hv ν
  simp only [blockBoxLow, blockBoxHigh, Nat.cast_zero, Pi.single_zero, Pi.zero_apply,
    add_zero] at this
  simp only [Pi.sub_apply]
  omega

omit [Fintype ι] [LinearOrder ι] [NeZero M] in
/-- The offset of a site along `μ` is on the last layer of its block exactly at the top of the
block. -/
theorem torusBlockOffset_add_one_eq_iff (x : ι → ZMod (L * M)) (μ : ι) :
    torusBlockOffset L M x μ + 1 = L - (L / 2 : ℕ) ↔ (x μ).val % L = L - 1 := by
  have hL := NeZero.pos L
  have h := Nat.mod_lt (x μ).val hL
  simp only [torusBlockOffset]
  omega

omit [Fintype ι] [LinearOrder ι] [NeZero M] in
theorem torusBlockOffset_add_one_lt (x : ι → ZMod (L * M)) (μ : ι)
    (h : ¬(x μ).val % L = L - 1) : torusBlockOffset L M x μ + 1 < L - (L / 2 : ℕ) := by
  have hL := NeZero.pos L
  have h' := Nat.mod_lt (x μ).val hL
  simp only [torusBlockOffset]
  omega

end Blocks

/-! ### The block axial gauge, locally -/

section Axial

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L M : ℕ} [NeZero L]
  [NeZero M] {o : List ι} {U : LatticeLink (ι → ZMod (L * M)) ι → unitary A} {δ : ℝ}

omit [Fintype ι] [NeZero L] [NeZero M] in
/-- The prefixes of an axial word from the lifted centre shifted by `c` stay at offsets between
`c` and `c + m`. -/
theorem pathEnd_take_axialWord_mem_blockBox {z : ι → ZMod M} {μ : ι} {j : ℕ} (ho : o.Nodup)
    (c : ι → ℤ) {m : ι → ℤ}
    (hm : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ c ν + m ν ∧
      c ν + m ν < L - (L / 2 : ℕ) + (Pi.single μ (j : ℤ) : ι → ℤ) ν)
    (hc : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ c ν ∧ c ν < L - (L / 2 : ℕ) + (Pi.single μ (j : ℤ) : ι → ℤ) ν)
    (k : ℕ) :
    pathEnd (Pi.single · 1) (blockCentreLift L z + c) ((axialWord o m).take k) ∈
      integerBox (blockBoxLow L z) (blockBoxHigh L z μ j) := by
  obtain ⟨d, hd, hend⟩ := exists_pathEnd_take_axialWord (blockCentreLift L z + c) ho m k
  rw [hend, add_assoc]
  refine blockCentreLift_add_mem fun ν ↦ ?_
  have h₁ := hd ν
  have h₂ := hm ν
  have h₃ := hc ν
  simp only [Pi.add_apply, Int.cast_id]
  constructor <;> omega

omit [Fintype ι] [NeZero L] [NeZero M] in
/-- An axial word of all directions moves a site of `ℤ^ι` by its offset. -/
theorem pathEnd_axialWord_int [Finite ι] (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (x m : ι → ℤ) :
    pathEnd (Pi.single · 1) x (axialWord o m) = x + m := by
  have := Fintype.ofFinite ι
  rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
  ext ν
  simp

omit [Fintype ι] [NeZero L] in
theorem nonneg_single_natCast (μ ν : ι) (j : ℕ) : (0 : ℤ) ≤ (Pi.single μ (j : ℤ) : ι → ℤ) ν := by
  by_cases h : ν = μ
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

/-- **Links inside a block, locally**: in the block axial gauge, a link `⟨x, μ⟩` inside the block
of `x` is within `(2 d L + 1)² δ` of `1` if the plaquettes over the block are within `δ` of
`1`. -/
theorem norm_sub_one_le_of_torusAxial_of_blockBox (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hU : ∀ x, pathHolonomy (Pi.single · 1) U (torusBlockCenter L M (torusBlockIndex L M x))
      (axialWord o (torusBlockOffset L M x)) = 1)
    (hδ : 0 ≤ δ) (x : ι → ZMod (L * M)) (μ : ι)
    (hp : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow L (torusBlockIndex L M x))
        (blockBoxHigh L (torusBlockIndex L M x) μ 0) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow L (torusBlockIndex L M x))
          (blockBoxHigh L (torusBlockIndex L M x) μ 0) →
        ‖((plaquetteHolonomy (Pi.single · 1) U
          ⟨ZMod.torusCast (L * M) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ : unitary A) : A) -
            1‖ ≤ δ)
    (hx : torusBlockOffset L M x μ + 1 < L - (L / 2 : ℕ)) :
    ‖((U ⟨x, μ⟩ : unitary A) : A) - 1‖ ≤ ((2 * Fintype.card ι * L + 1 : ℕ) : ℝ) ^ 2 * δ := by
  have hL := NeZero.pos L
  have hL2 : L / 2 < L := Nat.div_lt_self hL one_lt_two
  have hb := torusBlockOffset_mem_box (L := L) (N := M) x
  obtain ⟨hz', hm'⟩ := torusBlock_add_single_of_lt x μ hx
  have hB : (axialWord o (torusBlockOffset L M x + Pi.single μ 1)).length ≤
      Fintype.card ι * L := by
    have h := length_axialWord_le ho fun ν ↦
      natAbs_torusBlockOffset_le (L := L) (N := M) (x + Pi.single μ 1) ν
    rwa [hm'] at h
  have hA : (axialWord o (torusBlockOffset L M x)).length ≤ Fintype.card ι * L :=
    length_axialWord_le ho fun ν ↦ natAbs_torusBlockOffset_le x ν
  set z := torusBlockIndex L M x with hz
  set m := torusBlockOffset L M x with hm
  set y := torusBlockCenter L M z with hy
  have h₀ : pathHolonomy (Pi.single · 1) U y (axialWord o m) = 1 := hU x
  have h₁ : pathHolonomy (Pi.single · 1) U y (axialWord o (m + Pi.single μ 1)) = 1 := by
    have h := hU (x + Pi.single μ 1)
    rwa [hz', hm'] at h
  have hend : pathEnd (Pi.single · 1) y (axialWord o m) = x := by
    rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
    exact torusBlockCenter_torusBlockIndex_add_torusBlockOffset x
  have hend' : pathEnd (Pi.single · 1) y (axialWord o (m + Pi.single μ 1)) =
      x + Pi.single μ 1 := by
    rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
    have h := torusBlockCenter_torusBlockIndex_add_torusBlockOffset (x + Pi.single μ 1)
    rwa [hz', hm'] at h
  have hs : pathEnd (Pi.single · 1) x [(μ, true)] = x + Pi.single μ 1 := rfl
  have hst : stepTransport (Pi.single · 1) U x (μ, true) = U ⟨x, μ⟩ := rfl
  -- the loop through the link is the link
  have hhol : pathHolonomy (Pi.single · 1) U y
      (axialWord o m ++ [(μ, true)] ++ FreeGroup.invRev (axialWord o (m + Pi.single μ 1))) =
      U ⟨x, μ⟩ := by
    rw [pathHolonomy_append, pathHolonomy_append, h₀, one_mul, hend, pathEnd_append, hend,
      pathHolonomy_singleton, hst, hs, ← hend', pathHolonomy_invRev, h₁, inv_one, mul_one]
  -- the lifted loop is closed, with its vertices over the block
  have hu := pathEnd_axialWord_int ho ho' (blockCentreLift L z) m
  have hv := pathEnd_axialWord_int ho ho' (blockCentreLift L z) (m + Pi.single μ 1)
  have hsZ : stepTarget (Pi.single · 1) (blockCentreLift L z + m) (μ, true) =
      blockCentreLift L z + (m + Pi.single μ 1) := by
    simp only [stepTarget, ↓reduceIte, add_assoc]
  have hstepZ : pathEnd (Pi.single · 1) (blockCentreLift L z + m) [(μ, true)] =
      blockCentreLift L z + (m + Pi.single μ 1) := hsZ
  have hbox (m' : ι → ℤ) (hm' : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ m' ν ∧ m' ν < L - (L / 2 : ℕ)) :
      ∀ k ≤ (axialWord o m').length,
        pathEnd (Pi.single · 1) (blockCentreLift L z) ((axialWord o m').take k) ∈
          integerBox (blockBoxLow L z) (blockBoxHigh L z μ 0) := fun k _ ↦ by
    have h := pathEnd_take_axialWord_mem_blockBox (L := L) (z := z) (μ := μ) (j := 0) ho 0
      (m := m') (fun ν ↦ by simpa using hm' ν) (fun ν ↦ by
        simp only [Pi.zero_apply, Nat.cast_zero, Pi.single_zero, add_zero]
        omega) k
    rwa [add_zero] at h
  have hwB := pathEnd_take_loop_mem (Pi.single · 1) hu hv hsZ (hbox m hb) (hbox _ fun ν ↦ by
    by_cases h : ν = μ
    · subst h
      have := hb ν
      simp only [Pi.add_apply, Pi.single_eq_same]
      omega
    · simpa [Pi.single_eq_of_ne h] using hb ν)
  have hclosed : pathEnd (Pi.single · 1) (blockCentreLift L z)
      (axialWord o m ++ [(μ, true)] ++ FreeGroup.invRev (axialWord o (m + Pi.single μ 1))) =
        blockCentreLift L z := by
    rw [pathEnd_append, pathEnd_append, hu, hstepZ, ← hv, pathEnd_invRev]
  have h := norm_pathHolonomy_torusCast_sub_one_le (blockBoxLow_le z μ 0) hδ hp hwB hclosed
  rw [torusCast_blockCentreLift, ← hy, hhol] at h
  refine h.trans ?_
  gcongr
  simp only [List.length_append, List.length_singleton, FreeGroup.invRev_length]
  exact_mod_cast (by nlinarith : (axialWord o m).length + 1 +
    (axialWord o (m + Pi.single μ 1)).length ≤ 2 * Fintype.card ι * L + 1)

/-- **Links across a face, locally**: in the block axial gauge, a link `⟨x, μ⟩` leaving the block
of `x` across its face along `μ` is within `(2 d L + L + 1)² δ` of the straight transport of `L`
steps along `μ` from the centre of the block, if the plaquettes over the two blocks are within
`δ` of `1`. -/
theorem norm_sub_pathHolonomy_replicate_le_of_torusAxial_of_box (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o)
    (hU : ∀ x, pathHolonomy (Pi.single · 1) U (torusBlockCenter L M (torusBlockIndex L M x))
      (axialWord o (torusBlockOffset L M x)) = 1)
    (hδ : 0 ≤ δ) (x : ι → ZMod (L * M)) (μ : ι)
    (hp : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow L (torusBlockIndex L M x))
        (blockBoxHigh L (torusBlockIndex L M x) μ L) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow L (torusBlockIndex L M x))
          (blockBoxHigh L (torusBlockIndex L M x) μ L) →
        ‖((plaquetteHolonomy (Pi.single · 1) U
          ⟨ZMod.torusCast (L * M) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ : unitary A) : A) -
            1‖ ≤ δ)
    (hx : torusBlockOffset L M x μ + 1 = L - (L / 2 : ℕ)) :
    ‖((U ⟨x, μ⟩ : unitary A) : A) - pathHolonomy (Pi.single · 1) U
        (torusBlockCenter L M (torusBlockIndex L M x)) (List.replicate L (μ, true))‖ ≤
      ((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2 * δ := by
  have hL := NeZero.pos L
  have hL2 : L / 2 < L := Nat.div_lt_self hL one_lt_two
  have hb := torusBlockOffset_mem_box (L := L) (N := M) x
  obtain ⟨hz', hm'⟩ := torusBlock_add_single_of_eq x μ hx
  have hB : (axialWord o (torusBlockOffset L M x + Pi.single μ 1 -
      (L : ℤ) • Pi.single μ 1)).length ≤ Fintype.card ι * L := by
    have h := length_axialWord_le ho fun ν ↦
      natAbs_torusBlockOffset_le (L := L) (N := M) (x + Pi.single μ 1) ν
    rwa [hm'] at h
  have hA : (axialWord o (torusBlockOffset L M x)).length ≤ Fintype.card ι * L :=
    length_axialWord_le ho fun ν ↦ natAbs_torusBlockOffset_le x ν
  set z := torusBlockIndex L M x with hz
  set m := torusBlockOffset L M x with hm
  set y := torusBlockCenter L M z with hy
  set m' := m + Pi.single μ 1 - (L : ℤ) • Pi.single μ 1 with hm'_def
  set S := List.replicate L (μ, true) with hS
  have h₀ : pathHolonomy (Pi.single · 1) U y (axialWord o m) = 1 := hU x
  have hy' : pathEnd (Pi.single · 1) y S = torusBlockCenter L M (z + Pi.single μ 1) := by
    rw [hS, pathEnd_replicate, torusBlockCenter_add_single]
  have h₁ : pathHolonomy (Pi.single · 1) U (torusBlockCenter L M (z + Pi.single μ 1))
      (axialWord o m') = 1 := by
    have h := hU (x + Pi.single μ 1)
    rwa [hz', hm'] at h
  have hend : pathEnd (Pi.single · 1) y (axialWord o m) = x := by
    rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
    exact torusBlockCenter_torusBlockIndex_add_torusBlockOffset x
  have hend' : pathEnd (Pi.single · 1) y (S ++ axialWord o m') = x + Pi.single μ 1 := by
    rw [pathEnd_append, hy', pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
    have h := torusBlockCenter_torusBlockIndex_add_torusBlockOffset (x + Pi.single μ 1)
    rwa [hz', hm'] at h
  have hs : pathEnd (Pi.single · 1) x [(μ, true)] = x + Pi.single μ 1 := rfl
  have hst : stepTransport (Pi.single · 1) U x (μ, true) = U ⟨x, μ⟩ := rfl
  -- the loop through the link and back along the straight path
  have hhol : pathHolonomy (Pi.single · 1) U y
      (axialWord o m ++ [(μ, true)] ++ FreeGroup.invRev (S ++ axialWord o m')) =
      U ⟨x, μ⟩ * (pathHolonomy (Pi.single · 1) U y S)⁻¹ := by
    rw [pathHolonomy_append, pathHolonomy_append, h₀, one_mul, hend, pathEnd_append, hend,
      pathHolonomy_singleton, hst, hs, ← hend', pathHolonomy_invRev, pathHolonomy_append, hy',
      h₁, mul_one]
  -- the lifted loop is closed, with its vertices over the two blocks
  have hu := pathEnd_axialWord_int ho ho' (blockCentreLift L z) m
  have hLe : pathEnd (Pi.single · 1) (blockCentreLift L z) S =
      blockCentreLift L z + (L : ℤ) • Pi.single μ 1 := by
    rw [hS, pathEnd_replicate, natCast_zsmul]
  have hv : pathEnd (Pi.single · 1) (blockCentreLift L z) (S ++ axialWord o m') =
      blockCentreLift L z + (m + Pi.single μ 1) := by
    rw [pathEnd_append, hLe, pathEnd_axialWord_int ho ho', hm'_def]
    abel
  have hsZ : stepTarget (Pi.single · 1) (blockCentreLift L z + m) (μ, true) =
      blockCentreLift L z + (m + Pi.single μ 1) := by
    simp only [stepTarget, ↓reduceIte, add_assoc]
  have hstepZ : pathEnd (Pi.single · 1) (blockCentreLift L z + m) [(μ, true)] =
      blockCentreLift L z + (m + Pi.single μ 1) := hsZ
  have huB : ∀ k ≤ (axialWord o m).length,
      pathEnd (Pi.single · 1) (blockCentreLift L z) ((axialWord o m).take k) ∈
        integerBox (blockBoxLow L z) (blockBoxHigh L z μ L) := fun k _ ↦ by
    have h := pathEnd_take_axialWord_mem_blockBox (L := L) (z := z) (μ := μ) (j := L) ho 0
      (m := m) (fun ν ↦ by
        have := hb ν
        have := nonneg_single_natCast μ ν L
        simp only [Pi.zero_apply, zero_add]
        omega) (fun ν ↦ by
        have := nonneg_single_natCast μ ν L
        simp only [Pi.zero_apply]
        omega) k
    rwa [add_zero] at h
  have hvB : ∀ k ≤ (S ++ axialWord o m').length,
      pathEnd (Pi.single · 1) (blockCentreLift L z) ((S ++ axialWord o m').take k) ∈
        integerBox (blockBoxLow L z) (blockBoxHigh L z μ L) := by
    refine pathEnd_take_append_mem _ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
    · rw [hS, List.take_replicate, pathEnd_replicate, ← natCast_zsmul]
      refine blockCentreLift_add_mem fun ν ↦ ?_
      have hk : min k L ≤ L := min_le_right _ _
      by_cases h : ν = μ
      · subst h
        simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        omega
      · simp only [Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero]
        omega
    · rw [hLe]
      refine pathEnd_take_axialWord_mem_blockBox ho _ (fun ν ↦ ?_) (fun ν ↦ ?_) k
      · have := hb ν
        by_cases h : ν = μ
        · subst h
          simp only [hm'_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same,
            smul_eq_mul, mul_one]
          omega
        · simp only [hm'_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
            Pi.single_eq_of_ne h, smul_zero, add_zero, sub_zero, zero_add]
          omega
      · by_cases h : ν = μ
        · subst h
          simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          omega
        · simp only [Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero]
          omega
  have hwB := pathEnd_take_loop_mem (Pi.single · 1) hu hv hsZ huB hvB
  have hclosed : pathEnd (Pi.single · 1) (blockCentreLift L z)
      (axialWord o m ++ [(μ, true)] ++ FreeGroup.invRev (S ++ axialWord o m')) =
        blockCentreLift L z := by
    rw [pathEnd_append, pathEnd_append, hu, hstepZ, ← hv, pathEnd_invRev]
  have h := norm_pathHolonomy_torusCast_sub_one_le (blockBoxLow_le z μ L) hδ hp hwB hclosed
  rw [torusCast_blockCentreLift, ← hy, hhol] at h
  rw [CStarRing.norm_coe_unitary_sub]
  refine h.trans ?_
  gcongr
  simp only [List.length_append, List.length_singleton, FreeGroup.invRev_length,
    List.length_replicate, hS]
  exact_mod_cast (by nlinarith : (axialWord o m).length + 1 + (L + (axialWord o m').length) ≤
    2 * Fintype.card ι * L + L + 1)

/-- **Paths inside a block, locally**: in the block axial gauge, the transport from the centre of
the block `z` along a path whose lift stays in the box of `z` is within `(m + d L)² δ` of `1`,
`m` its length, if the plaquettes over the block are within `δ` of `1`: the path closed by the
axial path back to the centre is a closed path in the box. -/
theorem norm_pathHolonomy_sub_one_le_of_torusAxial_of_blockBox (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o)
    (hU : ∀ x, pathHolonomy (Pi.single · 1) U (torusBlockCenter L M (torusBlockIndex L M x))
      (axialWord o (torusBlockOffset L M x)) = 1)
    (hδ : 0 ≤ δ) (z : ι → ZMod M) (μ : ι)
    (hp : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow L z) (blockBoxHigh L z μ 0) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow L z) (blockBoxHigh L z μ 0) →
        ‖((plaquetteHolonomy (Pi.single · 1) U
          ⟨ZMod.torusCast (L * M) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ : unitary A) : A) -
            1‖ ≤ δ)
    {w : List (ι × Bool)}
    (hw : ∀ k ≤ w.length, pathEnd (Pi.single · 1) (blockCentreLift L z) (w.take k) ∈
      integerBox (blockBoxLow L z) (blockBoxHigh L z μ 0)) :
    ‖((pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z) w : unitary A) : A) - 1‖ ≤
      ((w.length + Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ := by
  have hL := NeZero.pos L
  have hL2 : L / 2 < L := Nat.div_lt_self hL one_lt_two
  obtain ⟨m, hend⟩ : ∃ m : ι → ℤ,
      pathEnd (Pi.single · 1) (blockCentreLift L z) w = blockCentreLift L z + m :=
    ⟨_, (add_sub_cancel _ _).symm⟩
  have hmem := hw w.length le_rfl
  rw [List.take_length, hend] at hmem
  have hmo : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ m ν ∧ m ν < L - (L / 2 : ℕ) := fun ν ↦ by
    have := hmem ν
    simp only [blockBoxLow, blockBoxHigh, Nat.cast_zero, Pi.single_zero, Pi.zero_apply,
      add_zero, Pi.add_apply] at this
    omega
  -- the end of the path on the torus is the site of offset `m` in the block `z`
  have hx : pathEnd (Pi.single · 1) (torusBlockCenter L M z) w =
      torusBlockCenter L M z + fun ν ↦ (m ν : ZMod (L * M)) := by
    have h := map_pathEnd (e := fun ν ↦ (Pi.single ν 1 : ι → ℤ)) (ZMod.torusCast (L * M))
      (blockCentreLift L z) w
    have he : (ZMod.torusCast (L * M)) ∘ (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) =
        (Pi.single · 1) :=
      funext (ZMod.torusCast_single (L * M))
    rw [he, hend, torusCast_blockCentreLift_add, torusCast_blockCentreLift] at h
    exact h.symm
  have hax : pathEnd (Pi.single · 1) (torusBlockCenter L M z) (axialWord o m) =
      torusBlockCenter L M z + fun ν ↦ (m ν : ZMod (L * M)) := by
    rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
  obtain ⟨hz, ho₀⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M) z hmo
  have h₀ : pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z) (axialWord o m) = 1 := by
    have h := hU (torusBlockCenter L M z + fun ν ↦ (m ν : ZMod (L * M)))
    rwa [hz, ho₀] at h
  -- the closed path: `w`, then the axial path back
  have hhol : pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z)
      (w ++ FreeGroup.invRev (axialWord o m)) =
        pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z) w := by
    rw [pathHolonomy_append_invRev U (hx.trans hax.symm), h₀, inv_one, mul_one]
  have hu := pathEnd_axialWord_int ho ho' (blockCentreLift L z) m
  have hclosed : pathEnd (Pi.single · 1) (blockCentreLift L z)
      (w ++ FreeGroup.invRev (axialWord o m)) = blockCentreLift L z := by
    rw [pathEnd_append, hend, ← hu, pathEnd_invRev]
  have hwB : ∀ k ≤ (w ++ FreeGroup.invRev (axialWord o m)).length,
      pathEnd (Pi.single · 1) (blockCentreLift L z)
        ((w ++ FreeGroup.invRev (axialWord o m)).take k) ∈
          integerBox (blockBoxLow L z) (blockBoxHigh L z μ 0) := by
    refine pathEnd_take_append_mem _ hw fun k hk ↦ ?_
    rw [FreeGroup.invRev_length] at hk
    rw [hend, ← hu, pathEnd_take_invRev _ _ _ hk]
    have h := pathEnd_take_axialWord_mem_blockBox (L := L) (z := z) (μ := μ) (j := 0) ho 0
      (m := m) (fun ν ↦ by simpa using hmo ν) (fun ν ↦ by
        simp only [Pi.zero_apply, Nat.cast_zero, Pi.single_zero, add_zero]
        omega) ((axialWord o m).length - k)
    rwa [add_zero] at h
  have h := norm_pathHolonomy_torusCast_sub_one_le (blockBoxLow_le z μ 0) hδ hp hwB hclosed
  rw [torusCast_blockCentreLift, hhol] at h
  refine h.trans ?_
  have hA : (axialWord o m).length ≤ Fintype.card ι * L :=
    length_axialWord_le ho fun ν ↦ by have := hmo ν; omega
  gcongr
  simp only [List.length_append, FreeGroup.invRev_length]
  exact_mod_cast (by omega : w.length + (axialWord o m).length ≤ w.length + Fintype.card ι * L)

end Axial

/-! ### The special unitary average near a pair of blocks -/

section Average

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M : ℕ}
  [NeZero L] [NeZero M]

omit [NeZero M] in
/-- **The loops of the average over a pair of blocks, locally**: if the plaquettes over the two
blocks of the coarse link `⟨z, μ⟩` are within `δ` of `1`, every loop of the double-contour average
on the link is within `(2 (d + 1) L)² δ` of `1` (the cubical loop estimate,
`norm_pathHolonomy_torusCast_sub_one_le`). -/
theorem norm_pathHolonomy_blockLoopWord_sub_one_le_of_box
    (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
    (z : ι → ZMod M) (μ : ι) {δ : ℝ} (hδ : 0 ≤ δ)
    (hp : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow L z) (blockBoxHigh L z μ L) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow L z) (blockBoxHigh L z μ L) →
        ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField U)
          ⟨ZMod.torusCast (L * M) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ) :
    ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy (Pi.single · 1) (toUnitaryField U) (torusBlockCenter L M z)
        (blockLoopWord L μ t.2.1 t.2.2) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
        ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ := by
  have hL := NeZero.pos L
  have hL2 : L / 2 < L := Nat.div_lt_self hL one_lt_two
  set y := torusBlockCenter L M z with hy
  have hRend (x : ι → ℤ) : pathEnd (Pi.single · 1) x (List.replicate L (μ, true)) =
      x + (L : ℤ) • Pi.single μ 1 := by
    rw [pathEnd_replicate, natCast_zsmul]
  -- the straight segments of length `L` along `μ` from `ĉ + s` stay in the box
  have hstraight (s : ι → ℤ) (hs : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ s ν ∧ s ν < L - (L / 2 : ℕ))
      (k : ℕ) : pathEnd (Pi.single · 1) (blockCentreLift L z + s)
        ((List.replicate L (μ, true)).take k) ∈
          integerBox (blockBoxLow L z) (blockBoxHigh L z μ L) := by
    rw [List.take_replicate, pathEnd_replicate, ← natCast_zsmul, add_assoc]
    refine blockCentreLift_add_mem fun ν ↦ ?_
    have hk : min k L ≤ L := min_le_right _ _
    have := hs ν
    by_cases h : ν = μ
    · subst h
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      omega
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero, add_zero]
      omega
  intro t ht
  obtain ⟨hn₀, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
  have hb := mem_blockOffsets.1 hn₀
  obtain ⟨o, ho, ho', hΓe⟩ := mem_contourFamily.1 hΓ
  obtain ⟨o', hoo, hoo', hΓe'⟩ := mem_contourFamily.1 hΓ'
  have hΓend : pathEnd (Pi.single · 1) (blockCentreLift L z) t.2.1 =
      blockCentreLift L z + t.1 := by
    rw [← hΓe, pathEnd_axialWord_int ho ho']
  have hΓend' : pathEnd (Pi.single · 1) (blockCentreLift L z + (L : ℤ) • Pi.single μ 1)
      t.2.2 = blockCentreLift L z + (L : ℤ) • Pi.single μ 1 + t.1 := by
    rw [← hΓe', pathEnd_axialWord_int hoo hoo']
  have he : blockCentreLift L z + t.1 + (L : ℤ) • Pi.single μ 1 =
      blockCentreLift L z + (L : ℤ) • Pi.single μ 1 + t.1 := by
    abel
  have hw : ∀ k ≤ (blockLoopWord L μ t.2.1 t.2.2).length,
      pathEnd (Pi.single · 1) (blockCentreLift L z)
        ((blockLoopWord L μ t.2.1 t.2.2).take k) ∈
          integerBox (blockBoxLow L z) (blockBoxHigh L z μ L) := by
    unfold blockLoopWord
    refine pathEnd_take_append_mem _ (pathEnd_take_append_mem _ (pathEnd_take_append_mem _
      (fun k _ ↦ ?_) (fun k _ ↦ ?_)) (fun k hk ↦ ?_)) (fun k hk ↦ ?_)
    · -- the first contour
      rw [← hΓe]
      have h := pathEnd_take_axialWord_mem_blockBox (L := L) (z := z) (μ := μ) (j := L) ho
        0 (m := t.1) (fun ν ↦ by
          have := hb ν
          have := nonneg_single_natCast μ ν L
          simp only [Pi.zero_apply, zero_add]
          omega) (fun ν ↦ by
          have := nonneg_single_natCast μ ν L
          simp only [Pi.zero_apply]
          omega) k
      rwa [add_zero] at h
    · -- the straight segment from the end of the first contour
      rw [hΓend]
      exact hstraight _ hb k
    · -- the reversed second contour, back to the lifted centre of the next block
      rw [pathEnd_append, hΓend, hRend]
      simp only [FreeGroup.invRev_length] at hk
      rw [he, ← hΓend', pathEnd_take_invRev _ _ _ hk, ← hΓe']
      refine pathEnd_take_axialWord_mem_blockBox hoo _ (fun ν ↦ ?_) (fun ν ↦ ?_) _
      · have := hb ν
        by_cases h : ν = μ
        · subst h
          simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          omega
        · simp only [Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero, zero_add]
          omega
      · by_cases h : ν = μ
        · subst h
          simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          omega
        · simp only [Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero]
          omega
    · -- the straight segment back to the lifted centre
      rw [pathEnd_append, pathEnd_append, hΓend, hRend]
      simp only [FreeGroup.invRev_length] at hk
      rw [he, ← hΓend', pathEnd_invRev, ← hRend, pathEnd_take_invRev _ _ _ hk]
      have h := hstraight 0 (fun ν ↦ by
        simp only [Pi.zero_apply]
        omega) ((List.replicate L (μ, true)).length - k)
      rwa [add_zero] at h
  have hclosed : pathEnd (Pi.single · 1) (blockCentreLift L z)
      (blockLoopWord L μ t.2.1 t.2.2) = blockCentreLift L z := by
    unfold blockLoopWord
    rw [pathEnd_append, pathEnd_append, pathEnd_append, hΓend, hRend, he, ← hΓend',
      pathEnd_invRev, ← hRend, pathEnd_invRev]
  have h := norm_pathHolonomy_torusCast_sub_one_le (blockBoxLow_le z μ L) hδ hp hw hclosed
  rw [torusCast_blockCentreLift, ← hy] at h
  refine h.trans ?_
  have h₁ := length_le_of_mem_contourFamily hn₀ hΓ
  have h₂ := length_le_of_mem_contourFamily hn₀ hΓ'
  gcongr
  simp only [blockLoopWord, List.length_append, List.length_replicate,
    FreeGroup.invRev_length]
  exact_mod_cast (by nlinarith : t.2.1.length + L + t.2.2.length + L ≤
    2 * (Fintype.card ι + 1) * L)

omit [NeZero M] in
/-- **The average is near the straight transport, locally**: if the plaquettes over the two
blocks of the coarse link `⟨z, μ⟩` are within `δ` of `1`, with `n (2 (d + 1) L)² δ < 2`, the
special unitary block average on the link is within `π / 2 (2 (d + 1) L)² δ` of the straight
transport of `L` steps between the two centres. The loops of the average stay over the two
blocks. -/
theorem norm_torusSpecialUnitaryBlockAverageMap_sub_pathHolonomy_le_of_box
    (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
    (z : ι → ZMod M) (μ : ι) {δ : ℝ} (hδ : 0 ≤ δ)
    (hp : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow L z) (blockBoxHigh L z μ L) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow L z) (blockBoxHigh L z μ L) →
        ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField U)
          ⟨ZMod.torusCast (L * M) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) < 2) :
    ‖(torusSpecialUnitaryBlockAverageMap L M U ⟨z, μ⟩ : Matrix n n ℂ) -
        ((pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z)
          (List.replicate L (μ, true)) : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)‖ ≤
      π / 2 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) := by
  have hL := NeZero.pos L
  set y := torusBlockCenter L M z
  have hloop := norm_pathHolonomy_blockLoopWord_sub_one_le_of_box U z μ hδ hp
  -- the generator is traceless
  have htr : ((torusSpecialUnitaryBlockGenerator L M U ⟨z, μ⟩ : selfAdjoint (Matrix n n ℂ)) :
      Matrix n n ℂ).trace = 0 := by
    rcases isEmpty_or_nonempty n with hn0 | hn0
    · simp [Matrix.trace]
    have hc : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
    have hr : ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ < 2 / Fintype.card n := by
      rw [lt_div_iff₀ hc, mul_comm]
      exact hn
    rw [coe_torusSpecialUnitaryBlockGenerator, blockAverageGenerator_eq_sum, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [Matrix.trace_smul, Matrix.trace_argSelfAdjoint_eq_zero_of_norm_sub_one_lt ?_ ?_,
      smul_zero]
    · rw [pathHolonomy_toUnitaryField]
      exact (pathHolonomy _ U _ _).2
    · exact (hloop t ht).trans_lt hr
  have hY := norm_blockAverageGenerator_le_of_loop (e := fun ν ↦ Pi.single ν (1 : ZMod (L * M)))
    (U := toUnitaryField U) hL y μ hloop
  have hA := toUnitary_torusSpecialUnitaryBlockAverageMap_of_trace_eq_zero U ⟨z, μ⟩ htr
  change ‖((Matrix.specialUnitaryGroup.toUnitary (torusSpecialUnitaryBlockAverageMap L M U ⟨z, μ⟩) :
    unitary (Matrix n n ℂ)) : Matrix n n ℂ) - ((Matrix.specialUnitaryGroup.toUnitary
      (pathHolonomy (Pi.single · 1) U y (List.replicate L (μ, true))) :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤ _
  rw [hA, ← pathHolonomy_toUnitaryField]
  exact (Unitary.norm_coe_expUnitary_mul_sub_le _ _).trans hY

omit [NeZero M] in
/-- **The average is near the straight transport, at every rank** (Codex rs31 (3.3)): if every
loop of the double-contour average on the coarse link `c` is within `η` of `1`, the special
unitary block average on `c` is within `π η` of the straight transport of `L` steps between the
two centres. The generator is within `π / 2 η` of `0`, its traceless part within twice that
(`Matrix.norm_tracelessPartCLM_le`); no bound relative to the rank `n` is needed. -/
theorem norm_torusSpecialUnitaryBlockAverageMap_sub_pathHolonomy_le_of_loop
    (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod M) ι) {η : ℝ}
    (hloop : ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy (Pi.single · 1) (toUnitaryField U) (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          η) :
    ‖(torusSpecialUnitaryBlockAverageMap L M U c : Matrix n n ℂ) -
        ((pathHolonomy (Pi.single · 1) U (torusBlockCenter L M c.site)
          (List.replicate L (c.dir, true)) : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)‖ ≤
      π * η := by
  have hY := norm_blockAverageGenerator_le_of_loop (e := fun ν ↦ Pi.single ν (1 : ZMod (L * M)))
    (U := toUnitaryField U) (NeZero.pos L) (torusBlockCenter L M c.site) c.dir hloop
  rw [← coe_torusSpecialUnitaryBlockGenerator] at hY
  set Y := torusSpecialUnitaryBlockGenerator L M U c with hYdef
  -- the traceless part of a self-adjoint matrix is its image under `tracelessPartCLM`
  have he : ((Matrix.tracelessToSelfAdjoint n (Matrix.tracelessPart n Y) :
      selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) =
        Matrix.tracelessPartCLM n (Y : Matrix n n ℂ) := by
    rw [Matrix.coe_tracelessToSelfAdjoint, Matrix.coe_tracelessPart,
      Matrix.tracelessPartCLM_apply, ← Complex.coe_smul, Complex.ofReal_div,
      Complex.ofReal_natCast, Matrix.IsHermitian.ofReal_re_trace Y.2]
  have hP : ‖Matrix.tracelessToSelfAdjoint n (Matrix.tracelessPart n Y)‖ ≤
      2 * ‖(Y : Matrix n n ℂ)‖ := by
    change ‖((Matrix.tracelessToSelfAdjoint n (Matrix.tracelessPart n Y) :
      selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤ _
    rw [he]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.norm_tracelessPartCLM_le n) (norm_nonneg _))
  change ‖((Matrix.specialUnitaryGroup.toUnitary (torusSpecialUnitaryBlockAverageMap L M U c) :
    unitary (Matrix n n ℂ)) : Matrix n n ℂ) - ((Matrix.specialUnitaryGroup.toUnitary
      (pathHolonomy (Pi.single · 1) U (torusBlockCenter L M c.site)
        (List.replicate L (c.dir, true))) : unitary (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤ _
  rw [toUnitary_torusSpecialUnitaryBlockAverageMap, ← pathHolonomy_toUnitaryField]
  refine ((Unitary.norm_coe_expUnitary_mul_sub_le _ _).trans hP).trans ?_
  calc 2 * ‖(Y : Matrix n n ℂ)‖ ≤ 2 * (π / 2 * η) := by gcongr
    _ = π * η := by ring

end Average

/-! ### The faces read by the block average -/

section ReadFace

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L M : ℕ} [NeZero L] [NeZero M]

/-- **The block average on `c` crosses only the face of `c`** (Codex rs31 §3.2): on tori of at
least two blocks in every direction, a link read by the average on `c` whose end points lie in
different blocks starts in the block of `c₋` and points along `c`, hence ends in the block of
`c₊` (`torusBlockIndex_add_single`). On a torus of two blocks along `c` the read links never cross
the far face of the block of `c₊` (`exists_lift_of_mem_blockAverageReadLinks`). -/
theorem torusBlockIndex_eq_and_dir_eq_of_mem_blockAverageReadLinks (hM : 2 ≤ M)
    {c : LatticeLink (ι → ZMod M) ι} {l : LatticeLink (ι → ZMod (L * M)) ι}
    (hl : l ∈ blockAverageReadLinks L M c)
    (hne : torusBlockIndex L M (l.site + Pi.single l.dir 1) ≠ torusBlockIndex L M l.site) :
    torusBlockIndex L M l.site = c.site ∧ l.dir = c.dir := by
  obtain ⟨hs, ht⟩ := torusBlockIndex_mem_of_mem_blockAverageReadLinks hl
  have hstep := torusBlockIndex_add_single (L := L) (M := M) l.site l.dir
  by_cases htop : (l.site l.dir).val % L = L - 1
  swap
  · rw [ite_eq_right htop, add_zero] at hstep
    exact absurd hstep hne
  rw [ite_eq_left htop] at hstep
  rw [hstep] at ht
  rcases hs with hs | hs <;> rw [hs] at ht
  · refine ⟨hs, ?_⟩
    rcases ht with ht | ht
    · exact absurd (add_eq_left.1 ht) (pi_single_ne_zero hM _)
    · by_contra hκ
      have h1 := congrFun (add_left_cancel ht) l.dir
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hκ] at h1
      exact zmod_one_ne_zero hM h1
  · exfalso
    rcases ht with ht | ht
    · rw [add_assoc] at ht
      have h0 := congrFun (add_eq_left.1 ht) c.dir
      by_cases hκ : l.dir = c.dir
      · -- the far face: the lift of `l` stays in the window of the two blocks
        obtain ⟨a, ha, hw⟩ := exists_lift_of_mem_blockAverageReadLinks hl
        obtain ⟨hv₁, hμ₁⟩ := hw a (Or.inl rfl)
        obtain ⟨hv₂, hμ₂⟩ := hw _ (Or.inr rfl)
        have hsite := torusBlockIndex_torusBlockCenter_add_eq_ite c.site c.dir hv₁ hμ₁
        have htgt := torusBlockIndex_torusBlockCenter_add_eq_ite c.site c.dir hv₂ hμ₂
        have hcast : torusBlockCenter L M c.site + (fun ν ↦
            (((a + Pi.single l.dir 1 : ι → ℤ) ν : ℤ) : ZMod (L * M))) =
            l.site + Pi.single l.dir 1 := by
          rw [ha, add_assoc]
          congr 1
          funext ν
          by_cases h : ν = l.dir
          · subst h
            simp
          · simp [Pi.single_eq_of_ne h]
        rw [← ha, hs] at hsite
        rw [hcast, hstep, hs, add_assoc, ht] at htgt
        by_cases h : a c.dir < L - (L / 2 : ℕ)
        · rw [ite_eq_left h] at hsite
          exact pi_single_ne_zero hM _ (add_eq_left.1 hsite)
        · have h' : ¬ (a + Pi.single l.dir 1 : ι → ℤ) c.dir < L - (L / 2 : ℕ) := by
            rw [hκ, Pi.add_apply, Pi.single_eq_same]
            omega
          rw [ite_eq_right h'] at htgt
          exact pi_single_ne_zero hM _ (add_eq_left.1 htgt.symm)
      · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hκ),
          add_zero, Pi.zero_apply] at h0
        exact zmod_one_ne_zero hM h0
    · exact pi_single_ne_zero hM _ (add_eq_left.1 ht)

end ReadFace

/-! ### The loops of the double-contour average, one block at a time -/

section BlockPath

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L M : ℕ} [NeZero L] [NeZero M]

omit [Fintype ι] [LinearOrder ι] in
/-- **Transport along a path inside a set of sites** depends only on the field on the links with
both end points in the set. -/
theorem pathHolonomy_congr_of_forall_pathEnd_mem {X G : Type*} [AddGroup X] [Group G]
    {e : ι → X} {S : Set X} {U V : LatticeLink X ι → G}
    (hUV : ∀ l : LatticeLink X ι, l.site ∈ S → l.site + e l.dir ∈ S → U l = V l)
    {x : X} {w : List (ι × Bool)} (hw : ∀ k ≤ w.length, pathEnd e x (w.take k) ∈ S) :
    pathHolonomy e U x w = pathHolonomy e V x w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    have h0 : x ∈ S := by simpa using hw 0 (Nat.zero_le _)
    have h1 : stepTarget e x s ∈ S := by simpa [pathEnd_cons] using hw 1 (by simp)
    rw [pathHolonomy_cons, pathHolonomy_cons, ih fun k hk ↦ by
      simpa [pathEnd_cons] using hw (k + 1) (by simpa using hk)]
    congr 1
    obtain ⟨μ, _ | _⟩ := s
    · simp only [stepTarget, Bool.false_eq_true, ↓reduceIte] at h1
      simp only [stepTransport, Bool.false_eq_true, ↓reduceIte]
      rw [hUV _ h1 (by simpa using h0)]
    · simp only [stepTarget, ↓reduceIte] at h1
      simp only [stepTransport, ↓reduceIte]
      rw [hUV _ h0 h1]

omit [Fintype ι] in
/-- **A path whose lift stays in the box of a block stays in the block** on the torus. -/
theorem torusBlockIndex_pathEnd_take_eq {z : ι → ZMod M} {μ : ι} {w : List (ι × Bool)}
    (hw : ∀ k ≤ w.length, pathEnd (Pi.single · 1) (blockCentreLift L z) (w.take k) ∈
      integerBox (blockBoxLow L z) (blockBoxHigh L z μ 0)) :
    ∀ k ≤ w.length, pathEnd (Pi.single · 1) (torusBlockCenter L M z) (w.take k) ∈
      {x | torusBlockIndex L M x = z} := fun k hk ↦ by
  have h := map_pathEnd (e := fun ν ↦ (Pi.single ν 1 : ι → ℤ)) (ZMod.torusCast (L * M))
    (blockCentreLift L z) (w.take k)
  have he : (ZMod.torusCast (L * M)) ∘ (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) = (Pi.single · 1) :=
    funext (ZMod.torusCast_single (L * M))
  rw [he, torusCast_blockCentreLift] at h
  change torusBlockIndex L M _ = z
  rw [← h]
  exact torusBlockIndex_torusCast_eq (hw k hk)

omit [Fintype ι] [NeZero L] [NeZero M] in
/-- **The axial word of an offset along one direction** is the straight path along it. -/
theorem axialWord_single {o : List ι} (ho : o.Nodup) {μ : ι} (hμ : μ ∈ o) (a : ℤ) :
    axialWord o (Pi.single μ a) = List.replicate a.natAbs (μ, decide (0 ≤ a)) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hμ
  have hst : μ ∉ s ++ t := (List.nodup_cons.1 (List.nodup_middle.1 ho)).1
  have h0 : ∀ κ ∈ s ++ t, (Pi.single μ a : ι → ℤ) κ = 0 := fun κ hκ ↦ by
    have hκμ : κ ≠ μ := fun h ↦ hst (h ▸ hκ)
    simp [hκμ]
  rw [axialWord, List.flatMap_append, List.flatMap_cons,
    flatMap_replicate_eq_nil (fun κ hκ ↦ h0 κ (List.mem_append_left t hκ))
      (fun κ ↦ decide (0 ≤ (Pi.single μ a : ι → ℤ) κ)),
    flatMap_replicate_eq_nil (fun κ hκ ↦ h0 κ (List.mem_append_right s hκ))
      (fun κ ↦ decide (0 ≤ (Pi.single μ a : ι → ℤ) κ)),
    Pi.single_eq_same, List.nil_append, List.append_nil]

omit [NeZero L] [NeZero M] in
/-- **The part of a loop of the double-contour average before its face link** (the contour `Γ`
and the straight path to the face) stays in the box of the block it starts from. -/
theorem pathEnd_take_loopPrefix_mem_blockBox (z : ι → ZMod M) (μ : ι) {m : ι → ℤ}
    (hm : m ∈ blockOffsets L) {Γ : List (ι × Bool)} (hΓ : Γ ∈ contourFamily m) :
    ∀ k ≤ (loopPrefix L μ m Γ).length, pathEnd (Pi.single · 1) (blockCentreLift L z)
      ((loopPrefix L μ m Γ).take k) ∈ integerBox (blockBoxLow L z) (blockBoxHigh L z μ 0) := by
  have hb := mem_blockOffsets.1 hm
  obtain ⟨-, hj'⟩ := facePosition_lt (hb μ)
  obtain ⟨o, ho, ho', rfl⟩ := mem_contourFamily.1 hΓ
  refine pathEnd_take_append_mem _ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
  · have h := pathEnd_take_axialWord_mem_blockBox (L := L) (z := z) (μ := μ) (j := 0) ho 0
      (m := m) (fun ν ↦ by simpa using hb ν) (fun ν ↦ by
        have := hb ν
        simp only [Pi.zero_apply, Nat.cast_zero, Pi.single_zero, add_zero]
        omega) k
    rwa [add_zero] at h
  · rw [pathEnd_axialWord_int ho ho', List.take_replicate, pathEnd_replicate, ← natCast_zsmul,
      add_assoc]
    refine blockCentreLift_add_mem fun ν ↦ ?_
    have hk : min k (facePosition L m μ) ≤ facePosition L m μ := min_le_right _ _
    have := hb ν
    simp only [topOffset] at hj'
    by_cases h : ν = μ
    · subst h
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        Nat.cast_zero, add_zero]
      omega
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero, add_zero,
        Nat.cast_zero]
      omega

omit [NeZero L] [NeZero M] in
/-- **The part of a loop of the double-contour average after its face link**, read back from the
centre of the next block (the contour `Γ'`, then the rest of the straight path reversed), stays in
the box of that block. -/
theorem pathEnd_take_contour_append_invRev_mem_blockBox (z : ι → ZMod M) (μ : ι) {m : ι → ℤ}
    (hm : m ∈ blockOffsets L) {Γ' : List (ι × Bool)} (hΓ' : Γ' ∈ contourFamily m) :
    ∀ k ≤ (Γ' ++ FreeGroup.invRev
        (List.replicate (L - 1 - facePosition L m μ) (μ, true))).length,
      pathEnd (Pi.single · 1) (blockCentreLift L z) ((Γ' ++ FreeGroup.invRev
        (List.replicate (L - 1 - facePosition L m μ) (μ, true))).take k) ∈
          integerBox (blockBoxLow L z) (blockBoxHigh L z μ 0) := by
  have hb := mem_blockOffsets.1 hm
  obtain ⟨hj, hj'⟩ := facePosition_lt (hb μ)
  obtain ⟨o, ho, ho', rfl⟩ := mem_contourFamily.1 hΓ'
  have hinv : FreeGroup.invRev (List.replicate (L - 1 - facePosition L m μ) (μ, true)) =
      List.replicate (L - 1 - facePosition L m μ) (μ, false) := by
    simp [FreeGroup.invRev, List.map_replicate]
  rw [hinv]
  refine pathEnd_take_append_mem _ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
  · have h := pathEnd_take_axialWord_mem_blockBox (L := L) (z := z) (μ := μ) (j := 0) ho 0
      (m := m) (fun ν ↦ by simpa using hb ν) (fun ν ↦ by
        have := hb ν
        simp only [Pi.zero_apply, Nat.cast_zero, Pi.single_zero, add_zero]
        omega) k
    rwa [add_zero] at h
  · rw [pathEnd_axialWord_int ho ho', List.take_replicate, pathEnd_eq_add_sum]
    simp only [List.map_replicate, Bool.false_eq_true, ↓reduceIte, List.sum_replicate,
      add_assoc]
    refine blockCentreLift_add_mem fun ν ↦ ?_
    have hk : min k (L - 1 - facePosition L m μ) ≤ L - 1 - facePosition L m μ :=
      min_le_right _ _
    have := hb ν
    simp only [topOffset] at hj'
    by_cases h : ν = μ
    · subst h
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply]
      simp only [Pi.single_eq_same, nsmul_eq_mul, mul_neg, mul_one, Nat.cast_zero, add_zero]
      omega
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_eq_of_ne h, neg_zero,
        smul_zero, add_zero, Nat.cast_zero]
      omega

/-- **A loop of the double-contour average through its face link**: the transport around the loop
through `m` is the transport before its face link, times the field on the face link, times the
inverse transport from the centre of the next block along `Γ'` and the rest of the straight path
reversed, times the inverse straight transport. -/
theorem pathHolonomy_blockLoopWord_eq_loopPrefix_mul {G : Type*} [Group G]
    (U : LatticeLink (ι → ZMod (L * M)) ι → G) (z : ι → ZMod M) (μ : ι) {m : ι → ℤ}
    (hm : m ∈ blockOffsets L) {Γ Γ' : List (ι × Bool)} (hΓ : Γ ∈ contourFamily m)
    (hΓ' : Γ' ∈ contourFamily m) :
    pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z) (blockLoopWord L μ Γ Γ') =
      pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z) (loopPrefix L μ m Γ) *
        U ⟨blockSite L M z (m + Pi.single μ (facePosition L m μ : ℤ)), μ⟩ *
        (pathHolonomy (Pi.single · 1) U (torusBlockCenter L M (z + Pi.single μ 1))
          (Γ' ++ FreeGroup.invRev
            (List.replicate (L - 1 - facePosition L m μ) (μ, true))))⁻¹ *
        (pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z)
          (List.replicate L (μ, true)))⁻¹ := by
  rw [pathHolonomy_blockLoopWord_eq_mul_mul U z μ hm hΓ Γ',
    pathHolonomy_loopSuffix_eq U z μ hm hΓ', pathHolonomy_append,
    ← pathEnd_loopSuffix_replicate z μ hm hΓ', pathHolonomy_invRev]
  group

end BlockPath

namespace LargeField

/-! ### The interface -/

section Interface

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M : ℕ}
  [NeZero L] [NeZero M]

variable (L M) in
/-- **The fine field of an interface**: `V₀` on the fine links with an end point in a block of
`Ω`, `U` on the others. -/
def interfaceField (Ω : Finset (ι → ZMod M))
    (U V₀ : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) :
    LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ :=
  fun l ↦ if torusBlockIndex L M l.site ∈ Ω ∨
    torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈ Ω then V₀ l else U l

variable (L M) in
/-- **The coarse field of an interface** (CMP 102b (1985) (7)): the data `V` on the coarse links
with an end point in `Ω`, the block average of the fine data `U` on the others. -/
noncomputable def interfaceCoarseField (Ω : Finset (ι → ZMod M))
    (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) :
    LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ :=
  fun c ↦ if c.site ∈ Ω ∨ c.site + Pi.single c.dir 1 ∈ Ω then V c else
    torusSpecialUnitaryBlockAverageMap L M U c

omit [NeZero L] [NeZero M] in
/-- **Gauge transformations act on the interface field linkwise.** -/
theorem gaugeTransform_interfaceField (w : (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ)
    (Ω : Finset (ι → ZMod M))
    (U V₀ : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w
        (interfaceField L M Ω U V₀) =
      interfaceField L M Ω (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        w U) (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w V₀) := by
  funext l
  simp only [gaugeTransform_apply, interfaceField]
  split_ifs <;> rfl

omit [Fintype ι] [NeZero L] [NeZero M] in
/-- **The plaquettes of a field over a box of outer blocks**: if the plaquettes of `U` with their
corners outside `Ω` are within `δ` of `1`, so are those of any gauge transform of `U` read
through the lift on a box whose image avoids `Ω`. -/
theorem norm_plaquetteHolonomy_torusCast_sub_one_le_of_outer {Ω : Finset (ι → ZMod M)}
    {U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ} {δ : ℝ}
    (hU : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ q ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
        p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (L * M))),
          torusBlockIndex L M q ∉ Ω) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ δ)
    (w : (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ) {a b : ι → ℤ}
    (hab : ∀ v ∈ integerBox a b, torusBlockIndex L M (ZMod.torusCast (L * M) v) ∉ Ω)
    (p : LatticePlaquette (ι → ℤ) ι) (hp : p.site ∈ integerBox a b)
    (hp' : p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b) :
    ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U))
        ⟨ZMod.torusCast (L * M) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ := by
  rw [coe_plaquetteHolonomy_toUnitaryField, norm_coe_plaquetteHolonomy_gaugeTransform_sub_one]
  refine hU _ fun q hq ↦ ?_
  obtain ⟨q', hq', rfl⟩ := exists_eq_torusCast_of_mem_corners hq
  exact hab _ (mem_integerBox_of_mem_corners hp hp' hq')

/-- **The interface field is near the extension of the coarse field of the interface**: with `U`
in the block axial gauge by a transformation `w` equal to `1` at the block centres, on every fine
link the interface field of `w U` and of the face-constant extension of `V` is within
`(1 + π / 2) (2 (d + 1) L)² δ` of the face-constant extension of the coarse field of the
interface, if the plaquettes of `U` with their corners outside `Ω` are within `δ` of `1` and
`n (2 (d + 1) L)² δ < 2`. -/
theorem norm_interfaceField_sub_faceExtension_le (hM : 2 ≤ M) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {Ω : Finset (ι → ZMod M)}
    {U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ}
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ)
    {w : (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ}
    (hw : ∀ z, w (torusBlockCenter L M z) = 1)
    (hax : ∀ x, pathHolonomy (Pi.single · 1)
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U)
      (torusBlockCenter L M (torusBlockIndex L M x)) (axialWord o (torusBlockOffset L M x)) = 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ q ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
        p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (L * M))),
          torusBlockIndex L M q ∉ Ω) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ δ)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) < 2)
    (l : LatticeLink (ι → ZMod (L * M)) ι) :
    ‖(interfaceField L M Ω
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U)
        (faceExtension L M V) l : Matrix n n ℂ) -
      (faceExtension L M (interfaceCoarseField L M Ω U V) l : Matrix n n ℂ)‖ ≤
      (1 + π / 2) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) := by
  have hM2 : 2 ≤ M := hM
  have hL := NeZero.pos L
  have hK0 : 0 ≤ (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) :=
    mul_nonneg (by positivity) hδ
  set F := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U with hF
  set K := (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) with hK
  have hstep := torusBlockIndex_add_single (L := L) (M := M) l.site l.dir
  have haxu : ∀ x, pathHolonomy (Pi.single · 1) (toUnitaryField F)
      (torusBlockCenter L M (torusBlockIndex L M x)) (axialWord o (torusBlockOffset L M x)) = 1 :=
    fun x ↦ by rw [pathHolonomy_toUnitaryField, hax x, map_one]
  have hwc : w ∘ torusBlockCenter L M = 1 := funext hw
  have havg :
      torusSpecialUnitaryBlockAverageMap L M F = torusSpecialUnitaryBlockAverageMap L M U := by
    rw [hF, torusSpecialUnitaryBlockAverageMap_gaugeTransform, hwc, gaugeTransform_one]
  simp only [interfaceField]
  split_ifs with hin
  · -- a link touching `Ω`: both sides are the extension of `V`
    rw [faceExtension_apply hM2, faceExtension_apply hM2]
    split_ifs with htop
    · rw [ite_eq_left htop] at hstep
      have hc : interfaceCoarseField L M Ω U V ⟨torusBlockIndex L M l.site, l.dir⟩ =
          V ⟨torusBlockIndex L M l.site, l.dir⟩ := by
        simp only [interfaceCoarseField]
        rw [ite_eq_left]
        rwa [← hstep]
      rw [hc, sub_self, norm_zero]
      exact mul_nonneg (by positivity) hK0
    · simp only [sub_self, norm_zero]
      exact mul_nonneg (by positivity) hK0
  · -- a link of two outer blocks
    rw [not_or] at hin
    obtain ⟨hin₁, hin₂⟩ := hin
    rw [faceExtension_apply hM2]
    split_ifs with htop
    · -- across a face: the link, the straight transport and the average are close
      rw [ite_eq_left htop] at hstep
      have hc : interfaceCoarseField L M Ω U V ⟨torusBlockIndex L M l.site, l.dir⟩ =
          torusSpecialUnitaryBlockAverageMap L M F ⟨torusBlockIndex L M l.site, l.dir⟩ := by
        have hno : ¬(torusBlockIndex L M l.site ∈ Ω ∨
            torusBlockIndex L M l.site + Pi.single l.dir 1 ∈ Ω) := by
          rw [← hstep]
          exact not_or.2 ⟨hin₁, hin₂⟩
        simp only [interfaceCoarseField]
        rw [ite_eq_right hno, havg]
      rw [hc]
      have hbox : ∀ v ∈ integerBox (blockBoxLow L (torusBlockIndex L M l.site))
          (blockBoxHigh L (torusBlockIndex L M l.site) l.dir L),
          torusBlockIndex L M (ZMod.torusCast (L * M) v) ∉ Ω := fun v hv ↦ by
        rcases torusBlockIndex_torusCast_mem_pair hv with h | h <;> rw [h]
        · exact hin₁
        · rw [← hstep]
          exact hin₂
      have e₁ := norm_sub_pathHolonomy_replicate_le_of_torusAxial_of_box ho ho' haxu hδ l.site
        l.dir (norm_plaquetteHolonomy_torusCast_sub_one_le_of_outer hU w hbox)
        ((torusBlockOffset_add_one_eq_iff _ _).2 htop)
      have e₂ := norm_torusSpecialUnitaryBlockAverageMap_sub_pathHolonomy_le_of_box F
        (torusBlockIndex L M l.site) l.dir hδ
        (norm_plaquetteHolonomy_torusCast_sub_one_le_of_outer hU w hbox) hn
      rw [pathHolonomy_toUnitaryField] at e₁
      have hlen : ((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2 * δ ≤ K := by
        rw [hK]
        gcongr
        exact_mod_cast (by nlinarith : 2 * Fintype.card ι * L + L + 1 ≤
          2 * (Fintype.card ι + 1) * L)
      set P : Matrix.specialUnitaryGroup n ℂ := pathHolonomy (Pi.single · 1) F
        (torusBlockCenter L M (torusBlockIndex L M l.site)) (List.replicate L (l.dir, true))
        with hP
      calc ‖(F l : Matrix n n ℂ) -
            (torusSpecialUnitaryBlockAverageMap L M F ⟨torusBlockIndex L M l.site, l.dir⟩ :
              Matrix n n ℂ)‖
          ≤ ‖(F l : Matrix n n ℂ) - (P : Matrix n n ℂ)‖ +
            ‖(P : Matrix n n ℂ) -
              (torusSpecialUnitaryBlockAverageMap L M F ⟨torusBlockIndex L M l.site, l.dir⟩ :
                Matrix n n ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ K + π / 2 * K := by
            gcongr
            · exact e₁.trans hlen
            · rw [norm_sub_rev]
              exact e₂
        _ = (1 + π / 2) * K := by ring
    · -- inside a block: the link is near `1`
      rw [ite_eq_right htop, add_zero] at hstep
      have hbox : ∀ v ∈ integerBox (blockBoxLow L (torusBlockIndex L M l.site))
          (blockBoxHigh L (torusBlockIndex L M l.site) l.dir 0),
          torusBlockIndex L M (ZMod.torusCast (L * M) v) ∉ Ω := fun v hv ↦ by
        rw [torusBlockIndex_torusCast_eq hv]
        exact hin₁
      have e₁ := norm_sub_one_le_of_torusAxial_of_blockBox ho ho' haxu hδ l.site l.dir
        (norm_plaquetteHolonomy_torusCast_sub_one_le_of_outer hU w hbox)
        (torusBlockOffset_add_one_lt _ _ htop)
      have hlen : ((2 * Fintype.card ι * L + 1 : ℕ) : ℝ) ^ 2 * δ ≤ K := by
        rw [hK]
        gcongr
        exact_mod_cast (by nlinarith : 2 * Fintype.card ι * L + 1 ≤
          2 * (Fintype.card ι + 1) * L)
      have hπ : 0 ≤ π / 2 * K := mul_nonneg (by positivity) hK0
      rw [OneMemClass.coe_one]
      calc ‖(F l : Matrix n n ℂ) - 1‖ ≤ K := e₁.trans hlen
        _ ≤ (1 + π / 2) * K := by linarith

/-- **The extension of the coarse data across an interface** (CMP 102b (1985) (11), with the
source gap of the construction filled): on tori of at least two blocks in every direction, if
the plaquettes of the fine data `U` with their corners outside `Ω` are within `δ` of `1`, the
coarse plaquettes of the interface (CMP 102b (7)) within `ε ≥ 0` of `1`, and
`n (2 (d + 1) L)² δ < 2`, there is a fine configuration `V₀` averaging exactly to `V` whose
interface field with `U` has every plaquette within `4 (1 + π / 2) (2 (d + 1) L)² δ + ε` of `1`.
`V₀` is the face-constant extension of `V` read in the block axial frame of `U`. -/
theorem exists_interfaceExtension (hM : 2 ≤ M) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (Ω : Finset (ι → ZMod M))
    (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) {δ ε : ℝ} (hδ : 0 ≤ δ)
    (hε : 0 ≤ ε)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ q ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
        p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (L * M))),
          torusBlockIndex L M q ∉ Ω) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ δ)
    (hW : ∀ P : LatticePlaquette (ι → ZMod M) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (interfaceCoarseField L M Ω U V) P :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ε)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) < 2) :
    ∃ V₀ : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ,
      torusSpecialUnitaryBlockAverageMap L M V₀ = V ∧
      ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (interfaceField L M Ω U V₀) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
          4 * ((1 + π / 2) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ)) + ε := by
  obtain ⟨w, hw, hax⟩ := exists_torusBlockAxialGauge ho ho' U
  have hwc : w ∘ torusBlockCenter L M = 1 := funext hw
  have hV₀ : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w
      (frameExtension L M w V) = faceExtension L M V := by
    rw [gaugeTransform_frameExtension, hwc, gaugeTransform_one]
  refine ⟨frameExtension L M w V, torusSpecialUnitaryBlockAverageMap_frameExtension (by omega) w V,
    fun p ↦ ?_⟩
  rw [← norm_coe_specialUnitary_mul_mul_inv_sub_one (w p.site), ← plaquetteHolonomy_gaugeTransform,
    gaugeTransform_interfaceField, hV₀]
  exact norm_plaquetteHolonomy_sub_one_le_of_near_faceExtension (by omega) hε hW p fun l _ ↦
    norm_interfaceField_sub_faceExtension_le hM ho ho' V hw hax hδ hU hn l

end Interface

/-! ### The exact extension: the correction of the crossing faces -/

section Correction

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M : ℕ}
  [NeZero L] [NeZero M]

variable (L M) in
/-- **The crossing-face correction of the coarse data of an interface** (Codex rs31 §3.2, the
exact form of CMP 102b (1985) (11)): on a coarse link `c` with exactly one end point in `Ω`,
`V(c) a_c⁻¹ V(c)`, `a_c` the block average on `c` of the interface field of `U` and of the
face-constant extension of `V`; `V(c)` on the other coarse links. Its face-constant extension
multiplies the fine links across the face of `c` by `V(c) a_c⁻¹` on the left (inner `c₋`), or by
`a_c⁻¹ V(c)` on the right (inner `c₊`): the interface field then averages exactly to the coarse
field of the interface
(`torusSpecialUnitaryBlockAverageMap_interfaceField_faceExtension_interfaceCorrection`). -/
noncomputable def interfaceCorrection (Ω : Finset (ι → ZMod M))
    (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) :
    LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ :=
  fun c ↦ if (c.site ∈ Ω ↔ c.site + Pi.single c.dir 1 ∈ Ω) then V c else
    V c * (torusSpecialUnitaryBlockAverageMap L M
      (interfaceField L M Ω U (faceExtension L M V)) c)⁻¹ * V c

/-- **The corrected interface field averages exactly to the coarse field of the interface**
(CMP 102b (1985) (11) with `V̄₀ = V` exactly, Codex rs31 §3.2): on tori of at least two blocks in
every direction, the interface field of `U` and of the face-constant extension of the crossing-face
correction of `V` has block average `V` on the coarse links touching `Ω` and the block average of
`U` on the others (`interfaceCoarseField`, CMP 102b (7)). The average on `c` reads only links of
the two blocks of `c` and crosses only the face of `c`
(`torusBlockIndex_eq_and_dir_eq_of_mem_blockAverageReadLinks`); on a crossing `c` the corrected
field is there the gauge transform of the uncorrected one by the block-constant gauge
`V(c) a_c⁻¹` on an inner `c₋`, `V(c)⁻¹ a_c` on an inner `c₊`, `1` on the outer block. -/
theorem torusSpecialUnitaryBlockAverageMap_interfaceField_faceExtension_interfaceCorrection
    (hM : 2 ≤ M) (Ω : Finset (ι → ZMod M))
    (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) :
    torusSpecialUnitaryBlockAverageMap L M
        (interfaceField L M Ω U (faceExtension L M (interfaceCorrection L M Ω U V))) =
      interfaceCoarseField L M Ω U V := by
  funext c
  have hz : c.site + Pi.single c.dir 1 ≠ c.site := fun h ↦
    pi_single_ne_zero hM c.dir (add_eq_left.1 h)
  -- the two blocks of a read link, and the face it crosses
  have hread : ∀ l ∈ blockAverageReadLinks L M c,
      (torusBlockIndex L M l.site = c.site ∨
        torusBlockIndex L M l.site = c.site + Pi.single c.dir 1) ∧
      (torusBlockIndex L M (l.site + Pi.single l.dir 1) = torusBlockIndex L M l.site ∨
        torusBlockIndex L M l.site = c.site ∧ l.dir = c.dir ∧
          torusBlockIndex L M (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) := by
    intro l hl
    obtain ⟨hs, ht⟩ := torusBlockIndex_mem_of_mem_blockAverageReadLinks hl
    refine ⟨hs, ?_⟩
    by_cases hb : torusBlockIndex L M (l.site + Pi.single l.dir 1) = torusBlockIndex L M l.site
    · exact Or.inl hb
    · obtain ⟨h₀, hd⟩ := torusBlockIndex_eq_and_dir_eq_of_mem_blockAverageReadLinks hM hl hb
      refine Or.inr ⟨h₀, hd, ht.resolve_left fun h ↦ hb (h.trans h₀.symm)⟩
  by_cases hiff : (c.site ∈ Ω ↔ c.site + Pi.single c.dir 1 ∈ Ω)
  · by_cases h₀ : c.site ∈ Ω
    · -- both blocks of `c` inner: the face-constant extension of `V`
      have h₁ : c.site + Pi.single c.dir 1 ∈ Ω := hiff.1 h₀
      have hRHS : interfaceCoarseField L M Ω U V c = V c := ite_eq_left (Or.inl h₀)
      rw [hRHS, torusSpecialUnitaryBlockAverageMap_apply_congr (U' := faceExtension L M
        (interfaceCorrection L M Ω U V)) fun l hl ↦ ?_,
        torusSpecialUnitaryBlockAverageMap_faceExtension hM]
      · exact ite_eq_left hiff
      · refine ite_eq_left (Or.inl ?_)
        rcases (hread l hl).1 with h | h <;> rw [h]
        exacts [h₀, h₁]
    · -- both blocks of `c` outer: the fine data
      have h₁ : c.site + Pi.single c.dir 1 ∉ Ω := fun h ↦ h₀ (hiff.2 h)
      have hRHS : interfaceCoarseField L M Ω U V c = torusSpecialUnitaryBlockAverageMap L M U c :=
        ite_eq_right fun h ↦ h.elim h₀ h₁
      rw [hRHS]
      refine torusSpecialUnitaryBlockAverageMap_apply_congr fun l hl ↦ ite_eq_right ?_
      have hs := (hread l hl).1
      have ht := (torusBlockIndex_mem_of_mem_blockAverageReadLinks hl).2
      rintro (h | h)
      · rcases hs with hs | hs <;> rw [hs] at h
        exacts [h₀ h, h₁ h]
      · rcases ht with ht | ht <;> rw [ht] at h
        exacts [h₀ h, h₁ h]
  · -- a crossing coarse link: a block-constant gauge of the uncorrected field
    have hRHS : interfaceCoarseField L M Ω U V c = V c := by
      refine ite_eq_left ?_
      by_contra h
      exact hiff ⟨fun h' ↦ absurd h' fun h'' ↦ h (Or.inl h''),
        fun h' ↦ absurd h' fun h'' ↦ h (Or.inr h'')⟩
    set a := torusSpecialUnitaryBlockAverageMap L M
      (interfaceField L M Ω U (faceExtension L M V)) c with ha
    have hV' : interfaceCorrection L M Ω U V c = V c * a⁻¹ * V c := ite_eq_right hiff
    set g : (ι → ZMod M) → Matrix.specialUnitaryGroup n ℂ := fun z ↦
      if z ∈ Ω then (if z = c.site then V c * a⁻¹ else (V c)⁻¹ * a) else 1 with hg
    have hFG : ∀ l ∈ blockAverageReadLinks L M c,
        interfaceField L M Ω U (faceExtension L M (interfaceCorrection L M Ω U V)) l =
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (g ∘ torusBlockIndex L M) (interfaceField L M Ω U (faceExtension L M V)) l := by
      intro l hl
      rw [gaugeTransform_apply]
      change _ = g (torusBlockIndex L M l.site) * _ *
        (g (torusBlockIndex L M (l.site + Pi.single l.dir 1)))⁻¹
      obtain ⟨hs, hb | ⟨h₀, hd, h₁⟩⟩ := hread l hl
      · -- inside one block
        simp only [interfaceField, faceExtension, hb, ↓reduceIte, or_self]
        by_cases hΩ : torusBlockIndex L M l.site ∈ Ω
        · simp only [hΩ, ↓reduceIte, mul_one, mul_inv_cancel]
        · simp only [hΩ, ↓reduceIte, hg, one_mul, inv_one, mul_one]
      · -- across the face of `c`
        have hΩ : torusBlockIndex L M l.site ∈ Ω ∨
            torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈ Ω := by
          rw [h₀, h₁]
          by_contra h
          exact hiff ⟨fun h' ↦ absurd h' fun h'' ↦ h (Or.inl h''),
            fun h' ↦ absurd h' fun h'' ↦ h (Or.inr h'')⟩
        have hne : torusBlockIndex L M (l.site + Pi.single l.dir 1) ≠
            torusBlockIndex L M l.site := by
          rw [h₀, h₁]
          exact hz
        simp only [interfaceField, hΩ, ↓reduceIte, faceExtension, hne]
        rw [h₁, h₀, hd]
        change interfaceCorrection L M Ω U V c = g c.site * V c *
          (g (c.site + Pi.single c.dir 1))⁻¹
        rw [hV']
        by_cases h₀Ω : c.site ∈ Ω
        · have h₁Ω : c.site + Pi.single c.dir 1 ∉ Ω := fun h ↦ hiff ⟨fun _ ↦ h, fun _ ↦ h₀Ω⟩
          simp only [hg, h₀Ω, h₁Ω, ↓reduceIte, inv_one, mul_one]
        · have h₁Ω : c.site + Pi.single c.dir 1 ∈ Ω := by
            by_contra h
            exact hiff ⟨fun h' ↦ absurd h' h₀Ω, fun h' ↦ absurd h' h⟩
          simp only [hg, h₀Ω, h₁Ω, hz, ↓reduceIte, one_mul, mul_inv_rev, inv_inv]
          group
    rw [hRHS, torusSpecialUnitaryBlockAverageMap_apply_congr hFG,
      torusSpecialUnitaryBlockAverageMap_gaugeTransform, gaugeTransform_apply]
    change g (torusBlockIndex L M (torusBlockCenter L M c.site)) * a *
      (g (torusBlockIndex L M (torusBlockCenter L M (c.site + Pi.single c.dir 1))))⁻¹ = V c
    rw [torusBlockIndex_torusBlockCenter, torusBlockIndex_torusBlockCenter]
    by_cases h₀Ω : c.site ∈ Ω
    · have h₁Ω : c.site + Pi.single c.dir 1 ∉ Ω := fun h ↦ hiff ⟨fun _ ↦ h, fun _ ↦ h₀Ω⟩
      simp only [hg, h₀Ω, h₁Ω, ↓reduceIte, inv_one, mul_one,
        inv_mul_cancel_right]
    · have h₁Ω : c.site + Pi.single c.dir 1 ∈ Ω := by
        by_contra h
        exact hiff ⟨fun h' ↦ absurd h' h₀Ω, fun h' ↦ absurd h' h⟩
      simp only [hg, h₀Ω, h₁Ω, hz, ↓reduceIte, one_mul, mul_inv_rev, inv_inv,
        mul_inv_cancel_left]

/-- **The corrected interface field in a frame averages exactly to the coarse field of the
interface** (CMP 102b (1985) (11) exactly, Codex rs31 §3.2, in the frame of §3.3): for a gauge
`w` of the fine sites equal to `1` at the block centres (the block axial gauge,
`exists_torusBlockAxialGauge`), the interface field of `U` and of the extension in the frame `w`
of the crossing-face correction of `V` for `w U` averages to the coarse field of the interface.
On the fine links with both end points in blocks outside `Ω` it is `U` (`interfaceField`). -/
theorem torusSpecialUnitaryBlockAverageMap_interfaceField_frameExtension_interfaceCorrection
    (hM : 2 ≤ M) (Ω : Finset (ι → ZMod M))
    {w : (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ}
    (hw : ∀ z, w (torusBlockCenter L M z) = 1)
    (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) :
    torusSpecialUnitaryBlockAverageMap L M (interfaceField L M Ω U (frameExtension L M w
      (interfaceCorrection L M Ω
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U) V))) =
      interfaceCoarseField L M Ω U V := by
  have hwc : w ∘ torusBlockCenter L M = 1 := funext hw
  have hM₁ : ∀ X : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ,
      torusSpecialUnitaryBlockAverageMap L M
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w X) =
      torusSpecialUnitaryBlockAverageMap L M X := fun X ↦ by
    rw [torusSpecialUnitaryBlockAverageMap_gaugeTransform, hwc, gaugeTransform_one]
  rw [← hM₁, gaugeTransform_interfaceField, gaugeTransform_frameExtension, hwc,
    gaugeTransform_one,
    torusSpecialUnitaryBlockAverageMap_interfaceField_faceExtension_interfaceCorrection hM]
  funext c
  simp only [interfaceCoarseField, hM₁]

/-- **The uncorrected average on a crossing coarse link is near the data, at every rank** (Codex
rs31 (3.3)): with `U` in the block axial gauge by `w`, on a coarse link `c` with exactly one end
point in `Ω`, the block average `a_c` of the interface field of `w U` and of the face-constant
extension of `V` is within `π (2 (d + 1) L)² δ` of `V(c)`, if the plaquettes of `U` with their
corners outside `Ω` are within `δ` of `1`. The straight transport of the interface field on `c`
is `V(c)`: the inner links are `1`, the outer radial links are `1` in the axial gauge. Every loop
of the average is, up to conjugation by `V(c)`, the transport along a path in the single outer
block from its centre: the contour and the straight path to the face for an inner `c₊`, the
contour of `c₊` and the rest of the straight path for an inner `c₋`
(`norm_pathHolonomy_sub_one_le_of_torusAxial_of_blockBox`). No bound relative to the rank is
needed (`norm_torusSpecialUnitaryBlockAverageMap_sub_pathHolonomy_le_of_loop`). -/
theorem norm_torusSpecialUnitaryBlockAverageMap_interfaceField_faceExtension_sub_le
    (hM : 2 ≤ M) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {Ω : Finset (ι → ZMod M)}
    {U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ}
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ)
    {w : (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ}
    (hax : ∀ x, pathHolonomy (Pi.single · 1)
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U)
      (torusBlockCenter L M (torusBlockIndex L M x)) (axialWord o (torusBlockOffset L M x)) = 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ q ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
        p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (L * M))),
          torusBlockIndex L M q ∉ Ω) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ δ)
    (c : LatticeLink (ι → ZMod M) ι) (hc : ¬(c.site ∈ Ω ↔ c.site + Pi.single c.dir 1 ∈ Ω)) :
    ‖(torusSpecialUnitaryBlockAverageMap L M (interfaceField L M Ω
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U)
        (faceExtension L M V)) c : Matrix n n ℂ) - (V c : Matrix n n ℂ)‖ ≤
      π * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) := by
  obtain ⟨z, μ⟩ := c
  dsimp only at hc ⊢
  have hL := NeZero.pos L
  set F := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U with hF
  set H := interfaceField L M Ω F (faceExtension L M V) with hH
  have hzz : z + Pi.single μ 1 ≠ z := fun h ↦ pi_single_ne_zero hM μ (add_eq_left.1 h)
  have hone : z ∈ Ω ∨ z + Pi.single μ 1 ∈ Ω := by tauto
  -- the interface field on the links inside one block: `1` inner, `F` outer
  have hblk (b : ι → ZMod M) (l : LatticeLink (ι → ZMod (L * M)) ι)
      (h₁ : torusBlockIndex L M l.site = b)
      (h₂ : torusBlockIndex L M (l.site + Pi.single l.dir 1) = b) :
      toUnitaryField H l = if b ∈ Ω then 1 else toUnitaryField F l := by
    simp only [toUnitaryField, hH, interfaceField, faceExtension, h₁, h₂, or_self,
      ↓reduceIte]
    split_ifs <;> simp
  have hpath (b : ι → ZMod M) (v : List (ι × Bool))
      (hv : ∀ k ≤ v.length, pathEnd (Pi.single · 1) (blockCentreLift L b) (v.take k) ∈
        integerBox (blockBoxLow L b) (blockBoxHigh L b μ 0)) :
      pathHolonomy (Pi.single · 1) (toUnitaryField H) (torusBlockCenter L M b) v =
        if b ∈ Ω then 1 else
          pathHolonomy (Pi.single · 1) (toUnitaryField F) (torusBlockCenter L M b) v := by
    have hS := torusBlockIndex_pathEnd_take_eq (L := L) (M := M) hv
    split_ifs with hb
    · rw [pathHolonomy_congr_of_forall_pathEnd_mem (V := 1) (fun l h₁ h₂ ↦ by
        rw [hblk b l h₁ h₂, ite_eq_left hb]; rfl) hS, pathHolonomy_one]
    · exact pathHolonomy_congr_of_forall_pathEnd_mem (fun l h₁ h₂ ↦ by
        rw [hblk b l h₁ h₂, ite_eq_right hb]) hS
  have haxu : ∀ x, pathHolonomy (Pi.single · 1) (toUnitaryField F)
      (torusBlockCenter L M (torusBlockIndex L M x)) (axialWord o (torusBlockOffset L M x)) = 1 :=
    fun x ↦ by rw [pathHolonomy_toUnitaryField, hax x, map_one]
  -- paths in an outer block are near `1`
  have hG2 (b : ι → ZMod M) (hb : b ∉ Ω) (v : List (ι × Bool))
      (hv : ∀ k ≤ v.length, pathEnd (Pi.single · 1) (blockCentreLift L b) (v.take k) ∈
        integerBox (blockBoxLow L b) (blockBoxHigh L b μ 0)) :
      ‖((pathHolonomy (Pi.single · 1) (toUnitaryField F) (torusBlockCenter L M b) v :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          ((v.length + Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ :=
    norm_pathHolonomy_sub_one_le_of_torusAxial_of_blockBox ho ho' haxu hδ b μ
      (norm_plaquetteHolonomy_torusCast_sub_one_le_of_outer hU w fun u hu ↦ by
        rw [torusBlockIndex_torusCast_eq hu]; exact hb) hv
  -- the face links of `⟨z, μ⟩` carry `V ⟨z, μ⟩`
  have hface (q : ι → ℤ) (hq : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ q ν ∧ q ν < L - (L / 2 : ℕ))
      (hqμ : q μ = topOffset L) :
      toUnitaryField H ⟨blockSite L M z q, μ⟩ =
        Matrix.specialUnitaryGroup.toUnitary (V ⟨z, μ⟩) := by
    obtain ⟨hi, hof⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M)
      z hq
    have htop : ((blockSite L M z q) μ).val % L = L - 1 := by
      refine (torusBlockOffset_add_one_eq_iff _ _).1 ?_
      simp only [blockSite, hof, hqμ, topOffset]
      ring
    have ht : torusBlockIndex L M (blockSite L M z q + Pi.single μ 1) = z + Pi.single μ 1 := by
      rw [torusBlockIndex_add_single, ite_eq_left htop]
      simp only [blockSite, hi]
    simp only [blockSite] at ht
    simp only [toUnitaryField, hH, interfaceField, faceExtension, blockSite, hi, ht,
      ite_eq_left hone, ite_eq_right hzz]
  -- the straight transport of the interface field on `⟨z, μ⟩` is `V ⟨z, μ⟩`
  have h0 : (0 : ι → ℤ) ∈ blockOffsets L := zero_mem_blockOffsets
  have hΓ0 : ([] : List (ι × Bool)) ∈ contourFamily (0 : ι → ℤ) :=
    mem_contourFamily.2 ⟨o, ho, ho', axialWord_zero o⟩
  obtain ⟨-, hj0'⟩ := facePosition_lt (L := L) (mem_blockOffsets.1 h0 μ)
  simp only [Pi.zero_apply, sub_zero] at hj0'
  have hj0 := hj0'
  simp only [topOffset] at hj0
  have hq0 (ν : ι) : -((L / 2 : ℕ) : ℤ) ≤ (0 + Pi.single μ (facePosition L 0 μ : ℤ) : ι → ℤ) ν ∧
      (0 + Pi.single μ (facePosition L 0 μ : ℤ) : ι → ℤ) ν < L - (L / 2 : ℕ) := by
    by_cases h : ν = μ
    · subst h
      simp only [zero_add, Pi.single_eq_same]
      omega
    · simp only [zero_add, Pi.single_eq_of_ne h]
      omega
  have hP0 : pathHolonomy (Pi.single · 1) (toUnitaryField F) (torusBlockCenter L M z)
      (loopPrefix L μ 0 []) = 1 := by
    obtain ⟨hi, hof⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M)
      z hq0
    have h := haxu (torusBlockCenter L M z +
      fun ν ↦ ((0 + Pi.single μ (facePosition L 0 μ : ℤ) : ι → ℤ) ν : ZMod (L * M)))
    rw [hi, hof, zero_add, axialWord_single ho (ho' μ)] at h
    rw [loopPrefix, List.nil_append]
    simpa using h
  have hK : L - 1 - facePosition L 0 μ = L / 2 := by omega
  have hq1 (ν : ι) : -((L / 2 : ℕ) : ℤ) ≤ (Pi.single μ (-((L / 2 : ℕ) : ℤ)) : ι → ℤ) ν ∧
      (Pi.single μ (-((L / 2 : ℕ) : ℤ)) : ι → ℤ) ν < L - (L / 2 : ℕ) := by
    by_cases h : ν = μ
    · subst h
      simp only [Pi.single_eq_same]
      omega
    · simp only [Pi.single_eq_of_ne h]
      omega
  have hS0 : pathHolonomy (Pi.single · 1) (toUnitaryField F)
      (torusBlockCenter L M (z + Pi.single μ 1))
      ([] ++ FreeGroup.invRev (List.replicate (L - 1 - facePosition L 0 μ) (μ, true))) = 1 := by
    obtain ⟨hi, hof⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M)
      (z + Pi.single μ 1) hq1
    have h := haxu (torusBlockCenter L M (z + Pi.single μ 1) +
      fun ν ↦ ((Pi.single μ (-((L / 2 : ℕ) : ℤ)) : ι → ℤ) ν : ZMod (L * M)))
    rw [hi, hof, axialWord_single ho (ho' μ)] at h
    have hw : FreeGroup.invRev (List.replicate (L / 2) (μ, true)) =
        List.replicate (-((L / 2 : ℕ) : ℤ)).natAbs (μ, decide (0 ≤ -((L / 2 : ℕ) : ℤ))) := by
      rcases Nat.eq_zero_or_pos (L / 2) with h2 | h2
      · simp [h2]
      · have e₁ : (-((L / 2 : ℕ) : ℤ)).natAbs = L / 2 := by omega
        have e₂ : decide (0 ≤ -((L / 2 : ℕ) : ℤ)) = false := decide_eq_false (by omega)
        rw [e₁, e₂]
        simp [FreeGroup.invRev, List.map_replicate]
    rw [hK, List.nil_append, hw]
    exact h
  have hstr : pathHolonomy (Pi.single · 1) (toUnitaryField H) (torusBlockCenter L M z)
      (List.replicate L (μ, true)) = Matrix.specialUnitaryGroup.toUnitary (V ⟨z, μ⟩) := by
    have h := pathHolonomy_blockLoopWord_eq_loopPrefix_mul (toUnitaryField H) z μ h0 hΓ0 hΓ0
    have hl : pathHolonomy (Pi.single · 1) (toUnitaryField H) (torusBlockCenter L M z)
        (blockLoopWord L μ [] []) = 1 := by
      simp only [blockLoopWord, FreeGroup.invRev_empty, List.nil_append, List.append_nil]
      rw [pathHolonomy_append_invRev _ rfl, mul_inv_cancel]
    rw [hl, hpath z _ (pathEnd_take_loopPrefix_mem_blockBox z μ h0 hΓ0),
      hpath _ _ (pathEnd_take_contour_append_invRev_mem_blockBox _ μ h0 hΓ0), hP0, hS0,
      ite_self, ite_self, hface _ hq0 (by simpa using hj0'), one_mul, inv_one, mul_one,
      eq_comm, mul_inv_eq_one] at h
    exact h.symm
  have hV : (V ⟨z, μ⟩ : Matrix n n ℂ) = ((pathHolonomy (Pi.single · 1) H (torusBlockCenter L M z)
      (List.replicate L (μ, true)) : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) := by
    have h := congrArg (fun u : unitary (Matrix n n ℂ) ↦ (u : Matrix n n ℂ)) hstr
    rw [pathHolonomy_toUnitaryField] at h
    exact h.symm
  rw [hV]
  refine norm_torusSpecialUnitaryBlockAverageMap_sub_pathHolonomy_le_of_loop H ⟨z, μ⟩ ?_
  rintro ⟨m, Γ, Γ'⟩ ht
  obtain ⟨hm, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
  dsimp only at hm hΓ hΓ' ⊢
  have hb := mem_blockOffsets.1 hm
  obtain ⟨hj, hj'⟩ := facePosition_lt (hb μ)
  have hq (ν : ι) : -((L / 2 : ℕ) : ℤ) ≤ (m + Pi.single μ (facePosition L m μ : ℤ) : ι → ℤ) ν ∧
      (m + Pi.single μ (facePosition L m μ : ℤ) : ι → ℤ) ν < L - (L / 2 : ℕ) := by
    have := hb ν
    have ht' := hj'
    simp only [topOffset] at ht'
    by_cases h : ν = μ
    · subst h
      simp only [Pi.add_apply, Pi.single_eq_same]
      omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
      omega
  have hqμ : (m + Pi.single μ (facePosition L m μ : ℤ) : ι → ℤ) μ = topOffset L := by
    simp only [Pi.add_apply, Pi.single_eq_same, hj']
    ring
  have hB1 := pathEnd_take_loopPrefix_mem_blockBox (L := L) z μ hm hΓ
  have hB2 := pathEnd_take_contour_append_invRev_mem_blockBox (L := L) (z + Pi.single μ 1) μ hm hΓ'
  have hΓl := length_le_of_mem_contourFamily hm hΓ
  have hΓl' := length_le_of_mem_contourFamily hm hΓ'
  rw [pathHolonomy_blockLoopWord_eq_loopPrefix_mul _ z μ hm hΓ hΓ', hstr, hface _ hq hqμ,
    hpath z _ hB1, hpath _ _ hB2]
  by_cases hz : z ∈ Ω
  · -- an inner `c₋`: the loop is conjugate to a path in the outer block `c₊`
    have hz' : z + Pi.single μ 1 ∉ Ω := fun h ↦ hc ⟨fun _ ↦ h, fun _ ↦ hz⟩
    rw [ite_eq_left hz, ite_eq_right hz', one_mul]
    have key := CStarRing.norm_coe_unitary_inv_mul_mul_sub_one
      (Matrix.specialUnitaryGroup.toUnitary (V ⟨z, μ⟩))⁻¹
      (pathHolonomy (Pi.single · 1) (toUnitaryField F) (torusBlockCenter L M (z + Pi.single μ 1))
        (Γ' ++ FreeGroup.invRev (List.replicate (L - 1 - facePosition L m μ) (μ, true))))⁻¹
    rw [inv_inv] at key
    rw [key, CStarRing.norm_coe_unitary_inv_sub_one]
    refine (hG2 _ hz' _ hB2).trans ?_
    have hle : L - 1 - facePosition L m μ ≤ L := by omega
    gcongr
    simp only [List.length_append, FreeGroup.invRev_length, List.length_replicate]
    nlinarith
  · -- an inner `c₊`: the loop is a path in the outer block `c₋`
    have hz' : z + Pi.single μ 1 ∈ Ω := hone.resolve_left hz
    rw [ite_eq_right hz, ite_eq_left hz', inv_one, mul_one, mul_inv_cancel_right]
    refine (hG2 _ hz _ hB1).trans ?_
    gcongr
    simp only [loopPrefix, List.length_append, List.length_replicate]
    nlinarith


/-- **The corrected interface field is near the extension of the coarse field of the interface,
at every rank** (Codex rs31 §3.4): with `U` in the block axial gauge by a transformation `w` equal
to `1` at the block centres, on every fine link the interface field of `w U` and of the
face-constant extension of the crossing-face correction of `V` is within
`(1 + π) (2 (d + 1) L)² δ` of the face-constant extension of the coarse field of the interface,
if the plaquettes of `U` with their corners outside `Ω` are within `δ` of `1`. On a corrected
crossing face the difference is `‖V(c) a_c⁻¹ V(c) - V(c)‖ = ‖V(c) - a_c‖ ≤ π (2 (d + 1) L)² δ`
(`norm_torusSpecialUnitaryBlockAverageMap_interfaceField_faceExtension_sub_le`); on the outer
links the estimates are those of `norm_interfaceField_sub_faceExtension_le` with the average
bounded at every rank (`norm_torusSpecialUnitaryBlockAverageMap_sub_pathHolonomy_le_of_loop`). -/
theorem norm_interfaceField_faceExtension_interfaceCorrection_sub_le (hM : 2 ≤ M) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {Ω : Finset (ι → ZMod M)}
    {U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ}
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ)
    {w : (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ}
    (hw : ∀ z, w (torusBlockCenter L M z) = 1)
    (hax : ∀ x, pathHolonomy (Pi.single · 1)
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U)
      (torusBlockCenter L M (torusBlockIndex L M x)) (axialWord o (torusBlockOffset L M x)) = 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ q ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
        p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (L * M))),
          torusBlockIndex L M q ∉ Ω) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ δ)
    (l : LatticeLink (ι → ZMod (L * M)) ι) :
    ‖(interfaceField L M Ω
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U)
        (faceExtension L M (interfaceCorrection L M Ω
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U) V)) l :
          Matrix n n ℂ) -
      (faceExtension L M (interfaceCoarseField L M Ω U V) l : Matrix n n ℂ)‖ ≤
      (1 + π) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) := by
  have hL := NeZero.pos L
  have hK0 : 0 ≤ (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) :=
    mul_nonneg (by positivity) hδ
  have hS2 := norm_torusSpecialUnitaryBlockAverageMap_interfaceField_faceExtension_sub_le hM ho
    ho' V hax hδ hU
  set F := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U with hF
  set K := (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) with hK
  have hstep := torusBlockIndex_add_single (L := L) (M := M) l.site l.dir
  have haxu : ∀ x, pathHolonomy (Pi.single · 1) (toUnitaryField F)
      (torusBlockCenter L M (torusBlockIndex L M x)) (axialWord o (torusBlockOffset L M x)) = 1 :=
    fun x ↦ by rw [pathHolonomy_toUnitaryField, hax x, map_one]
  have hwc : w ∘ torusBlockCenter L M = 1 := funext hw
  have havg :
      torusSpecialUnitaryBlockAverageMap L M F = torusSpecialUnitaryBlockAverageMap L M U := by
    rw [hF, torusSpecialUnitaryBlockAverageMap_gaugeTransform, hwc, gaugeTransform_one]
  have hπK : 0 ≤ π * K := mul_nonneg pi_pos.le hK0
  simp only [interfaceField]
  split_ifs with hin
  · -- a link touching `Ω`: both are face-constant extensions
    rw [faceExtension_apply hM, faceExtension_apply hM]
    split_ifs with htop
    · rw [ite_eq_left htop] at hstep
      set c : LatticeLink (ι → ZMod M) ι := ⟨torusBlockIndex L M l.site, l.dir⟩ with hc
      have hc' : c.site ∈ Ω ∨ c.site + Pi.single c.dir 1 ∈ Ω := by
        rw [hc]
        dsimp only
        rw [← hstep]
        exact hin
      have hcoarse : interfaceCoarseField L M Ω U V c = V c := ite_eq_left hc'
      rw [hcoarse]
      by_cases hiff : (c.site ∈ Ω ↔ c.site + Pi.single c.dir 1 ∈ Ω)
      · rw [show interfaceCorrection L M Ω F V c = V c from ite_eq_left hiff, sub_self, norm_zero]
        exact mul_nonneg (by positivity) hK0
      · rw [show interfaceCorrection L M Ω F V c = V c * (torusSpecialUnitaryBlockAverageMap L M
          (interfaceField L M Ω F (faceExtension L M V)) c)⁻¹ * V c from ite_eq_right hiff]
        set a := torusSpecialUnitaryBlockAverageMap L M
          (interfaceField L M Ω F (faceExtension L M V)) c
        have key := CStarRing.norm_coe_unitary_mul_mul_sub
          (Matrix.specialUnitaryGroup.toUnitary (V c * a⁻¹)) 1
          (Matrix.specialUnitaryGroup.toUnitary (V c)) (Matrix.specialUnitaryGroup.toUnitary a)
        simp only [mul_one, ← map_mul, inv_mul_cancel_right] at key
        change ‖((Matrix.specialUnitaryGroup.toUnitary (V c * a⁻¹ * V c) :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
            ((Matrix.specialUnitaryGroup.toUnitary (V c)) : Matrix n n ℂ)‖ ≤ _
        rw [key]
        change ‖(V c : Matrix n n ℂ) - (a : Matrix n n ℂ)‖ ≤ _
        rw [norm_sub_rev]
        refine (hS2 c hiff).trans ?_
        nlinarith [hK0, hπK]
    · simp only [sub_self, norm_zero]
      exact mul_nonneg (by positivity) hK0
  · -- a link of two outer blocks
    rw [not_or] at hin
    obtain ⟨hin₁, hin₂⟩ := hin
    rw [faceExtension_apply hM]
    split_ifs with htop
    · -- across a face: the link, the straight transport and the average are close
      rw [ite_eq_left htop] at hstep
      have hc : interfaceCoarseField L M Ω U V ⟨torusBlockIndex L M l.site, l.dir⟩ =
          torusSpecialUnitaryBlockAverageMap L M F ⟨torusBlockIndex L M l.site, l.dir⟩ := by
        have hno : ¬(torusBlockIndex L M l.site ∈ Ω ∨
            torusBlockIndex L M l.site + Pi.single l.dir 1 ∈ Ω) := by
          rw [← hstep]
          exact not_or.2 ⟨hin₁, hin₂⟩
        simp only [interfaceCoarseField]
        rw [ite_eq_right hno, havg]
      rw [hc]
      have hbox : ∀ v ∈ integerBox (blockBoxLow L (torusBlockIndex L M l.site))
          (blockBoxHigh L (torusBlockIndex L M l.site) l.dir L),
          torusBlockIndex L M (ZMod.torusCast (L * M) v) ∉ Ω := fun v hv ↦ by
        rcases torusBlockIndex_torusCast_mem_pair hv with h | h <;> rw [h]
        · exact hin₁
        · rw [← hstep]
          exact hin₂
      have e₁ := norm_sub_pathHolonomy_replicate_le_of_torusAxial_of_box ho ho' haxu hδ l.site
        l.dir (norm_plaquetteHolonomy_torusCast_sub_one_le_of_outer hU w hbox)
        ((torusBlockOffset_add_one_eq_iff _ _).2 htop)
      have e₂ := norm_torusSpecialUnitaryBlockAverageMap_sub_pathHolonomy_le_of_loop F
        ⟨torusBlockIndex L M l.site, l.dir⟩ (norm_pathHolonomy_blockLoopWord_sub_one_le_of_box F
          (torusBlockIndex L M l.site) l.dir hδ
          (norm_plaquetteHolonomy_torusCast_sub_one_le_of_outer hU w hbox))
      rw [pathHolonomy_toUnitaryField] at e₁
      have hlen : ((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2 * δ ≤ K := by
        rw [hK]
        gcongr
        exact_mod_cast (by nlinarith : 2 * Fintype.card ι * L + L + 1 ≤
          2 * (Fintype.card ι + 1) * L)
      set P : Matrix.specialUnitaryGroup n ℂ := pathHolonomy (Pi.single · 1) F
        (torusBlockCenter L M (torusBlockIndex L M l.site)) (List.replicate L (l.dir, true))
        with hP
      calc ‖(F l : Matrix n n ℂ) -
            (torusSpecialUnitaryBlockAverageMap L M F ⟨torusBlockIndex L M l.site, l.dir⟩ :
              Matrix n n ℂ)‖
          ≤ ‖(F l : Matrix n n ℂ) - (P : Matrix n n ℂ)‖ +
            ‖(P : Matrix n n ℂ) -
              (torusSpecialUnitaryBlockAverageMap L M F ⟨torusBlockIndex L M l.site, l.dir⟩ :
                Matrix n n ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ K + π * K := by
            gcongr
            · exact e₁.trans hlen
            · rw [norm_sub_rev]
              exact e₂
        _ = (1 + π) * K := by ring
    · -- inside a block: the link is near `1`
      rw [ite_eq_right htop, add_zero] at hstep
      have hbox : ∀ v ∈ integerBox (blockBoxLow L (torusBlockIndex L M l.site))
          (blockBoxHigh L (torusBlockIndex L M l.site) l.dir 0),
          torusBlockIndex L M (ZMod.torusCast (L * M) v) ∉ Ω := fun v hv ↦ by
        rw [torusBlockIndex_torusCast_eq hv]
        exact hin₁
      have e₁ := norm_sub_one_le_of_torusAxial_of_blockBox ho ho' haxu hδ l.site l.dir
        (norm_plaquetteHolonomy_torusCast_sub_one_le_of_outer hU w hbox)
        (torusBlockOffset_add_one_lt _ _ htop)
      have hlen : ((2 * Fintype.card ι * L + 1 : ℕ) : ℝ) ^ 2 * δ ≤ K := by
        rw [hK]
        gcongr
        exact_mod_cast (by nlinarith : 2 * Fintype.card ι * L + 1 ≤
          2 * (Fintype.card ι + 1) * L)
      rw [OneMemClass.coe_one]
      calc ‖(F l : Matrix n n ℂ) - 1‖ ≤ K := e₁.trans hlen
        _ ≤ (1 + π) * K := by nlinarith [hK0, hπK]

omit [NeZero L] [NeZero M] in
/-- **The interface field on a link reads the domain only at the blocks of its end points.** -/
theorem interfaceField_apply_congr {Ω Ω' : Finset (ι → ZMod M)}
    {U V₀ V₀' : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ}
    {l : LatticeLink (ι → ZMod (L * M)) ι}
    (h₁ : torusBlockIndex L M l.site ∈ Ω ↔ torusBlockIndex L M l.site ∈ Ω')
    (h₂ : torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈ Ω ↔
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈ Ω') (hV : V₀ l = V₀' l) :
    interfaceField L M Ω U V₀ l = interfaceField L M Ω' U V₀' l := by
  simp only [interfaceField, h₁, h₂, hV]

omit [NeZero L] [NeZero M] in
/-- **The coarse field of an interface on a coarse link reads the domain only at its end
points.** -/
theorem interfaceCoarseField_apply_congr {Ω Ω' : Finset (ι → ZMod M)}
    (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ)
    {c : LatticeLink (ι → ZMod M) ι} (h₁ : c.site ∈ Ω ↔ c.site ∈ Ω')
    (h₂ : c.site + Pi.single c.dir 1 ∈ Ω ↔ c.site + Pi.single c.dir 1 ∈ Ω') :
    interfaceCoarseField L M Ω U V c = interfaceCoarseField L M Ω' U V c := by
  simp only [interfaceCoarseField, h₁, h₂]

/-- **The crossing-face correction on a coarse link reads the domain only at its end points**:
its average reads only links of the two blocks of the link. -/
theorem interfaceCorrection_apply_congr {Ω Ω' : Finset (ι → ZMod M)}
    (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ)
    {c : LatticeLink (ι → ZMod M) ι} (h₁ : c.site ∈ Ω ↔ c.site ∈ Ω')
    (h₂ : c.site + Pi.single c.dir 1 ∈ Ω ↔ c.site + Pi.single c.dir 1 ∈ Ω') :
    interfaceCorrection L M Ω U V c = interfaceCorrection L M Ω' U V c := by
  have hblk : ∀ b : ι → ZMod M, (b = c.site ∨ b = c.site + Pi.single c.dir 1) →
      (b ∈ Ω ↔ b ∈ Ω') := by
    rintro b (rfl | rfl)
    exacts [h₁, h₂]
  have havg : torusSpecialUnitaryBlockAverageMap L M
      (interfaceField L M Ω U (faceExtension L M V)) c =
      torusSpecialUnitaryBlockAverageMap L M (interfaceField L M Ω' U (faceExtension L M V)) c :=
    torusSpecialUnitaryBlockAverageMap_apply_congr fun l hl ↦ by
      obtain ⟨hs, ht⟩ := torusBlockIndex_mem_of_mem_blockAverageReadLinks hl
      exact interfaceField_apply_congr (hblk _ hs) (hblk _ ht) rfl
  simp only [interfaceCorrection, h₁, h₂, havg]

/-- **The face extension on a link reads the coarse field only on the coarse link of the
blocks of its end points.** -/
theorem faceExtension_apply_congr
    {Y Y' : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    {l : LatticeLink (ι → ZMod (L * M)) ι}
    (h : torusBlockIndex L M (l.site + Pi.single l.dir 1) =
        torusBlockIndex L M l.site + Pi.single l.dir 1 →
      Y ⟨torusBlockIndex L M l.site, l.dir⟩ = Y' ⟨torusBlockIndex L M l.site, l.dir⟩) :
    faceExtension L M Y l = faceExtension L M Y' l := by
  unfold faceExtension
  split_ifs with hb
  · rfl
  · refine h ?_
    have hs := torusBlockIndex_add_single (L := L) (M := M) l.site l.dir
    split_ifs at hs
    · exact hs
    · exact absurd (hs.trans (add_zero _)) hb

/-- **On a fine link between two blocks of the domain the corrected interface field is the
extension of the coarse field of the interface**, with no hypothesis on the fields. -/
theorem interfaceField_faceExtension_interfaceCorrection_eq_of_mem
    (F U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
    {Ω : Finset (ι → ZMod M)} (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ)
    {l : LatticeLink (ι → ZMod (L * M)) ι} (h₁ : torusBlockIndex L M l.site ∈ Ω)
    (h₂ : torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈ Ω) :
    interfaceField L M Ω F (faceExtension L M (interfaceCorrection L M Ω F V)) l =
      faceExtension L M (interfaceCoarseField L M Ω U V) l := by
  simp only [interfaceField, h₁, true_or, ite_true]
  refine faceExtension_apply_congr fun hc ↦ ?_
  rw [hc] at h₂
  simp only [interfaceCorrection, interfaceCoarseField, h₁, h₂, iff_self, ite_true, true_or]

/-- **A fine plaquette of the extension is as near `1` as the coarse plaquette of its block.** -/
theorem norm_plaquetteHolonomy_faceExtension_sub_one_le_coarse (hM : 2 ≤ M)
    (Y : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ)
    (p : LatticePlaquette (ι → ZMod (L * M)) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1) (faceExtension L M Y) p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
    ‖((plaquetteHolonomy (Pi.single · 1) Y
      ⟨torusBlockIndex L M p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ := by
  rcases plaquetteHolonomy_faceExtension hM Y p with h | h <;> rw [h]
  simp

/-- **A field near an extension on the four links of a plaquette is near the coarse plaquette of
its block**: within `4 η` of it in distance to `1`. -/
theorem norm_plaquetteHolonomy_sub_one_le_of_near_faceExtension_coarse (hM : 2 ≤ M)
    {F : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ}
    {Y : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ} {η : ℝ}
    (p : LatticePlaquette (ι → ZMod (L * M)) ι)
    (hF : ∀ l ∈ ({⟨p.site, p.dir1⟩, ⟨p.site + Pi.single p.dir1 1, p.dir2⟩,
        ⟨p.site + Pi.single p.dir2 1, p.dir1⟩, ⟨p.site, p.dir2⟩} :
          Set (LatticeLink (ι → ZMod (L * M)) ι)),
      ‖(F l : Matrix n n ℂ) - faceExtension L M Y l‖ ≤ η) :
    ‖((plaquetteHolonomy (Pi.single · 1) F p : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) - 1‖ ≤ 4 * η + ‖((plaquetteHolonomy (Pi.single · 1) Y
        ⟨torusBlockIndex L M p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ := by
  have hd := norm_plaquetteHolonomy_sub_plaquetteHolonomy_le (Pi.single · 1) F
    (faceExtension L M Y) p
  have h1 := hF _ (Set.mem_insert _ _)
  have h2 := hF _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h3 := hF _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have h4 := hF _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ rfl)))
  have hc := norm_plaquetteHolonomy_faceExtension_sub_one_le_coarse hM Y p
  have ht := norm_sub_le_norm_sub_add_norm_sub
    ((plaquetteHolonomy (Pi.single · 1) F p : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)
    ((plaquetteHolonomy (Pi.single · 1) (faceExtension L M Y) p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) 1
  linarith

/-- **The near-extension estimate of the corrected interface field is local** (Codex rs31 §4.3):
`norm_interfaceField_faceExtension_interfaceCorrection_sub_le` on a fine link `l` needs the
plaquettes of `U` only in the outer blocks of the end points of `l`. -/
theorem norm_interfaceField_faceExtension_interfaceCorrection_sub_le_of_blocks (hM : 2 ≤ M)
    {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {Ω : Finset (ι → ZMod M)}
    {U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ}
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ)
    {w : (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ}
    (hw : ∀ z, w (torusBlockCenter L M z) = 1)
    (hax : ∀ x, pathHolonomy (Pi.single · 1)
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U)
      (torusBlockCenter L M (torusBlockIndex L M x)) (axialWord o (torusBlockOffset L M x)) = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (l : LatticeLink (ι → ZMod (L * M)) ι)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ q ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
        p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (L * M))),
          torusBlockIndex L M q ∉ Ω ∧ (torusBlockIndex L M q = torusBlockIndex L M l.site ∨
            torusBlockIndex L M q = torusBlockIndex L M (l.site + Pi.single l.dir 1))) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ δ) :
    ‖(interfaceField L M Ω
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U)
        (faceExtension L M (interfaceCorrection L M Ω
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U) V)) l :
          Matrix n n ℂ) -
      (faceExtension L M (interfaceCoarseField L M Ω U V) l : Matrix n n ℂ)‖ ≤
      (1 + Real.pi) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) := by
  have hmem : ∀ b, (b = torusBlockIndex L M l.site ∨
      b = torusBlockIndex L M (l.site + Pi.single l.dir 1)) →
      (b ∈ Ω ↔ b ∈ Ω ∪ (univ \ {torusBlockIndex L M l.site,
        torusBlockIndex L M (l.site + Pi.single l.dir 1)})) := by
    intro b hb
    simp only [mem_union, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and]
    tauto
  have h := norm_interfaceField_faceExtension_interfaceCorrection_sub_le hM ho ho'
    (Ω := Ω ∪ (univ \ {torusBlockIndex L M l.site,
      torusBlockIndex L M (l.site + Pi.single l.dir 1)})) V hw hax hδ (fun p hp ↦ hU p
        fun q hq ↦ by
          have h := hp q hq
          simp only [mem_union, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and,
            not_or] at h
          tauto) l
  have h₁ := hmem _ (Or.inl rfl)
  have h₂ := hmem _ (Or.inr rfl)
  rwa [← interfaceField_apply_congr h₁ h₂ (faceExtension_apply_congr fun hc ↦
      interfaceCorrection_apply_congr _ V h₁ (by dsimp only; rw [← hc]; exact h₂)),
    ← faceExtension_apply_congr fun hc ↦ interfaceCoarseField_apply_congr U V h₁
      (by dsimp only; rw [← hc]; exact h₂)] at h

/-- **The exact extension of the coarse data across an interface, local form** (CMP 102b (1985)
(11) corrected, Codex rs31 §§3, 4.3): on tori of at least two blocks in every direction there is
a fine configuration `V₀` whose interface field with `U` averages exactly to the coarse field `Y`
of the interface (`V` on the coarse links touching `Ω`, the average of `U` elsewhere), and whose
fine plaquette `p` is
* within `4 (1 + π) (2 (d + 1) L)² δ` of the coarse plaquette of its block in `Y`, in distance to
  `1`, when the plaquettes of `U` with their corners in the outer blocks of the corners of `p` are
  within `δ` of `1`;
* at most as far from `1` as the coarse plaquette of its block in `Y` when the corners of `p` lie
  in blocks of `Ω`.
No hypothesis on the plaquettes of `U` or of `Y` away from `p` is used. -/
theorem exists_interfaceExtension_local (hM : 2 ≤ M) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (Ω : Finset (ι → ZMod M))
    (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) :
    ∃ V₀ : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ,
      torusSpecialUnitaryBlockAverageMap L M (interfaceField L M Ω U V₀) =
        interfaceCoarseField L M Ω U V ∧
      ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
        (∀ δ : ℝ, 0 ≤ δ → (∀ p' : LatticePlaquette (ι → ZMod (L * M)) ι,
          (∀ q ∈ ({p'.site, p'.site + Pi.single p'.dir1 1, p'.site + Pi.single p'.dir2 1,
            p'.site + Pi.single p'.dir1 1 + Pi.single p'.dir2 1} : Set (ι → ZMod (L * M))),
              torusBlockIndex L M q ∉ Ω ∧ torusBlockIndex L M q ∈ torusBlockIndex L M ''
                ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
                  p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} :
                    Set (ι → ZMod (L * M)))) →
            ‖((plaquetteHolonomy (Pi.single · 1) U p' : Matrix.specialUnitaryGroup n ℂ) :
              Matrix n n ℂ) - 1‖ ≤ δ) →
          ‖((plaquetteHolonomy (Pi.single · 1) (interfaceField L M Ω U V₀) p :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
            4 * ((1 + Real.pi) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ)) +
            ‖((plaquetteHolonomy (Pi.single · 1) (interfaceCoarseField L M Ω U V)
              ⟨torusBlockIndex L M p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
                Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖) ∧
        ((∀ q ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
            p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (L * M))),
              torusBlockIndex L M q ∈ Ω) →
          ‖((plaquetteHolonomy (Pi.single · 1) (interfaceField L M Ω U V₀) p :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
            ‖((plaquetteHolonomy (Pi.single · 1) (interfaceCoarseField L M Ω U V)
              ⟨torusBlockIndex L M p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
                Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖) := by
  obtain ⟨w, hw, hax⟩ := exists_torusBlockAxialGauge ho ho' U
  have hwc : w ∘ torusBlockCenter L M = 1 := funext hw
  set X := interfaceCorrection L M Ω
    (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U) V
  have hV₀ : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w
      (frameExtension L M w X) = faceExtension L M X := by
    rw [gaugeTransform_frameExtension, hwc, gaugeTransform_one]
  have hG : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (interfaceField L M Ω U (frameExtension L M w X)) p :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ =
      ‖((plaquetteHolonomy (Pi.single · 1) (interfaceField L M Ω
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U)
        (faceExtension L M X)) p : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ := by
    intro p
    rw [← norm_coe_specialUnitary_mul_mul_inv_sub_one (w p.site),
      ← plaquetteHolonomy_gaugeTransform, gaugeTransform_interfaceField, hV₀]
  have hends : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι, ∀ l ∈ ({⟨p.site, p.dir1⟩,
      ⟨p.site + Pi.single p.dir1 1, p.dir2⟩, ⟨p.site + Pi.single p.dir2 1, p.dir1⟩,
      ⟨p.site, p.dir2⟩} : Set (LatticeLink (ι → ZMod (L * M)) ι)),
      l.site ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
        p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (L * M))) ∧
      l.site + Pi.single l.dir 1 ∈ ({p.site, p.site + Pi.single p.dir1 1,
        p.site + Pi.single p.dir2 1, p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} :
          Set (ι → ZMod (L * M))) := by
    intro p l hl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl ⊢
    rcases hl with rfl | rfl | rfl | rfl <;> simp [add_right_comm]
  refine ⟨frameExtension L M w X,
    torusSpecialUnitaryBlockAverageMap_interfaceField_frameExtension_interfaceCorrection hM Ω hw U
      V, fun p ↦ ⟨fun δ hδ hU ↦ ?_, fun hin ↦ ?_⟩⟩
  · rw [hG]
    refine norm_plaquetteHolonomy_sub_one_le_of_near_faceExtension_coarse hM p fun l hl ↦ ?_
    obtain ⟨hs, ht⟩ := hends p l hl
    exact norm_interfaceField_faceExtension_interfaceCorrection_sub_le_of_blocks hM ho ho' V hw
      hax hδ l fun p' hp' ↦ hU p' fun q hq ↦ ⟨(hp' q hq).1, by
        rcases (hp' q hq).2 with h | h
        · exact ⟨_, hs, h.symm⟩
        · exact ⟨_, ht, h.symm⟩⟩
  · rw [hG]
    have h0 := norm_plaquetteHolonomy_sub_one_le_of_near_faceExtension_coarse (η := 0) hM p
      (F := interfaceField L M Ω
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U)
        (faceExtension L M X)) (Y := interfaceCoarseField L M Ω U V) fun l hl ↦ by
      obtain ⟨hs, ht⟩ := hends p l hl
      rw [interfaceField_faceExtension_interfaceCorrection_eq_of_mem _ U V (hin _ hs) (hin _ ht),
        sub_self, norm_zero]
    simpa using h0

/-- **The exact extension of the coarse data across an interface, at every rank** (CMP 102b (1985)
(11) in its corrected form, Codex rs31 §3.1): on tori of at least two blocks in every direction,
if the plaquettes of the fine data `U` with their corners outside `Ω` are within `δ` of `1` and
the coarse plaquettes of the interface (CMP 102b (7)) within `ε` of `1`, there is a fine
configuration `V₀` whose interface field with `U` averages exactly to the coarse field of the
interface (`V` on the coarse links touching `Ω`, crossing links included, and the average of `U`
elsewhere) and has every plaquette within `4 (1 + π) (2 (d + 1) L)² δ + ε` of `1`. It is the
local extension `exists_interfaceExtension_local` under global bounds; `V₀` is the face-constant
extension of the crossing-face correction of `V`, read in the block axial frame of `U`. No bound
relative to the rank `n` is assumed. -/
theorem exists_interfaceExtension_exact (hM : 2 ≤ M) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (Ω : Finset (ι → ZMod M))
    (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) {δ ε : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ q ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
        p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (L * M))),
          torusBlockIndex L M q ∉ Ω) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ δ)
    (hW : ∀ P : LatticePlaquette (ι → ZMod M) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (interfaceCoarseField L M Ω U V) P :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ε) :
    ∃ V₀ : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ,
      torusSpecialUnitaryBlockAverageMap L M (interfaceField L M Ω U V₀) =
        interfaceCoarseField L M Ω U V ∧
      ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (interfaceField L M Ω U V₀) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
          4 * ((1 + π) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ)) + ε :=
  (exists_interfaceExtension_local hM ho ho' Ω U V).imp fun _ h ↦ ⟨h.1, fun p ↦
    ((h.2 p).1 δ hδ fun p' hp' ↦ hU p' fun q hq ↦ (hp' q hq).1).trans
      (add_le_add le_rfl (hW _))⟩

end Correction

end LargeField

end LatticeGauge
