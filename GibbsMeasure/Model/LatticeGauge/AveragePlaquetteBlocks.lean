/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AveragePlaquetteSpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.BlockSumStep
public import GibbsMeasure.Model.LatticeGauge.BlockAverageSupport
public import GibbsMeasure.Model.LatticeGauge.BlockAverageLocality
public import GibbsMeasure.Model.LatticeGauge.BoxLoop

/-!
# CMP 98 Proposition 1 on the four blocks of a coarse plaquette

T. Bałaban, *Averaging operations for lattice gauge theories*, CMP 98 (1985), 17, §B: the proof
of Proposition 1 reads the plaquettes of `V` only on `Δ(p') = B(y₀) ∪ B(y₁) ∪ B(y₂) ∪ B(y)`, the
blocks of the four corners of the coarse plaquette `p'` ((46), and before (51): "it is a local
result; the bound above depends on bounds for `V(∂p) - 1` on `Δ(p')`"); after (54): "it is enough
to assume (52) for `p ⊂ B^k(x) ∪ B^k(y) ∪ B^k(z) ∪ B^k(w)`". The carrier's Proposition 1
(`norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le_of_near`) assumes the bound on a ball of
radius `(2 d + 3) L + 1` about the centre of the block, which contains other blocks. This file
proves Proposition 1 with (44) on `Δ(p')` only:

* `norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le_of_blocks`: **CMP 98 Proposition 1
  ((51)) with (44) on the four blocks**, for the double-contour average of a unitary field:
  if every plaquette with its four corners in the blocks of the corners of `(z; μ ν)` is within
  `δ` of `1`, the coarse plaquette is within `L² δ + C₀ (L² δ)²` of `1`, `C₀ = 432 κ²`,
  `κ = π (d + 1) (2 d + 3)`, for `42 κ L² δ ≤ 1`;
* `norm_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_sub_one_le_of_blocks_of_le`: the same
  for the special unitary average, with `n (2 (d + 1) L)² δ < 2`, on a torus of side
  `L N ≥ 2 ((2 d + 3) L + 2)`; on every torus by the cover lift
  (`norm_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_sub_one_le_of_blocks`, DomainCube).

**Proof.** Not by repeating the estimates of Proposition 1 on the four blocks, but by an
extension. In the chart `v ↦ y + v` of the torus at the centre `y` of the block `z`
(`Abelian.torusOffset`), `Δ(p')` is the integer box `∏_σ [-⌊L/2⌋, L - ⌊L/2⌋ - 1 + L s_σ]`,
`s = e_μ + e_ν` (`torusBlockIndex_mem_of_mem_integerBox`,
`torusOffset_mem_integerBox_of_torusBlockIndex_mem`). The extension `torusBoxExtend` of the field
from that box (the clamp extension `boxExtend` of `BoxLoop`, read in the chart) agrees with the
field on the links of `Δ(p')` (`torusBoxExtend_of_mem`), and each of its plaquettes near `y` is a
plaquette of the box or has holonomy `1` (`norm_plaquetteHolonomy_torusBoxExtend_sub_one_le`).
The carrier's Proposition 1 applies to the extension, and the coarse plaquette is the same for the
field and its extension: the average on a coarse link `c` reads only the links of the two blocks
of `c` (`torusBlockAverageMap_congr`, `torusSpecialUnitaryBlockAverageMap_congr_of_blocks`).

**Torus size.** The extension is read at the corners of the plaquettes of the ball of
Proposition 1, so the torus has side `L N ≥ 2 ((2 d + 3) L + 2)` (the carrier's Proposition 1:
`2 ((2 d + 3) L + 1)`). Bałaban states Proposition 1 with no torus (Divergences E2-ROUTE,
SMALL-TORUS).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [LinearOrder ι]

/-! ### The chart of the torus at a site and the extension from a box -/

section Chart

variable {M : ℕ}

omit [LinearOrder ι] in
/-- **The chart at `y` inverts the offsets from `y`.** -/
theorem add_torusCast_torusOffset (y x : ι → ZMod M) :
    y + ZMod.torusCast M (Abelian.torusOffset y x) = x := by
  funext σ
  simp [Abelian.torusOffset, ZMod.coe_valMinAbs]

omit [LinearOrder ι] in
/-- **The offsets from `y` invert the chart at `y`** on the integer points with `-M < 2 v ≤ M`. -/
theorem torusOffset_add_torusCast [NeZero M] (y : ι → ZMod M) {v : ι → ℤ}
    (hv : ∀ σ, -(M : ℤ) < v σ * 2 ∧ v σ * 2 ≤ M) :
    Abelian.torusOffset y (y + ZMod.torusCast M v) = v := by
  funext σ
  simp only [Abelian.torusOffset, Pi.add_apply, ZMod.torusCast_apply, add_sub_cancel_left]
  exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, hv σ⟩

omit [LinearOrder ι] in
/-- **The extension of a torus field from a box of the chart at `y`**: the link `⟨x, μ⟩` with
`a μ ≤ v μ < b μ`, `v = torusOffset y x` the offset of `x` from `y`, carries the field at the site
of the clamp of `v` to the box `∏ [a, b]` (`boxClamp`); the other links carry `1`. On the links of
the box it is the field (`torusBoxExtend_of_mem`); near `y` it is the clamp extension `boxExtend`
of the field pulled back by the chart (`plaquetteHolonomy_torusBoxExtend`). -/
def torusBoxExtend {G : Type*} [Group G] (y : ι → ZMod M) (a b : ι → ℤ)
    (U : LatticeLink (ι → ZMod M) ι → G) : LatticeLink (ι → ZMod M) ι → G :=
  fun l ↦ if a l.dir ≤ Abelian.torusOffset y l.site l.dir ∧
      Abelian.torusOffset y l.site l.dir < b l.dir then
    U ⟨y + ZMod.torusCast M (boxClamp a b (Abelian.torusOffset y l.site)), l.dir⟩ else 1

/-- **The extension agrees with the field on the links of the box.** -/
theorem torusBoxExtend_of_mem {G : Type*} [Group G] (y : ι → ZMod M) {a b : ι → ℤ}
    (U : LatticeLink (ι → ZMod M) ι → G) {l : LatticeLink (ι → ZMod M) ι}
    (hl : Abelian.torusOffset y l.site ∈ integerBox a b)
    (hl' : Abelian.torusOffset y l.site + Pi.single l.dir 1 ∈ integerBox a b) :
    torusBoxExtend y a b U l = U l := by
  have h1 := (hl' l.dir).2
  simp only [Pi.add_apply, Pi.single_eq_same] at h1
  have h : a l.dir ≤ Abelian.torusOffset y l.site l.dir ∧
      Abelian.torusOffset y l.site l.dir < b l.dir := ⟨(hl l.dir).1, by omega⟩
  simp only [torusBoxExtend, h, and_self, ↓reduceIte, boxClamp_of_mem hl,
    add_torusCast_torusOffset]

omit [LinearOrder ι] in
/-- **The extension commutes with group homs.** -/
theorem map_torusBoxExtend {G H : Type*} [Group G] [Group H] (f : G →* H) (y : ι → ZMod M)
    (a b : ι → ℤ) (U : LatticeLink (ι → ZMod M) ι → G) (l : LatticeLink (ι → ZMod M) ι) :
    f (torusBoxExtend y a b U l) = torusBoxExtend y a b (fun l ↦ f (U l)) l := by
  unfold torusBoxExtend
  split_ifs <;> simp

variable [NeZero M] {A : Type*} [CStarAlgebra A]

/-- **Near `y` the extension is the clamp extension in the chart**: a plaquette whose offset from
`y` does not reach the seam of the torus in its two directions has the holonomy of the plaquette
at its offset of the extension `boxExtend` of the pulled-back field. -/
theorem plaquetteHolonomy_torusBoxExtend (y : ι → ZMod M) (a b : ι → ℤ)
    (U : LatticeLink (ι → ZMod M) ι → unitary A) (p : LatticePlaquette (ι → ZMod M) ι)
    (h₁ : 2 * (Abelian.torusOffset y p.site p.dir1 + 1) ≤ M)
    (h₂ : 2 * (Abelian.torusOffset y p.site p.dir2 + 1) ≤ M) :
    plaquetteHolonomy (Pi.single · 1) (torusBoxExtend y a b U) p =
      plaquetteHolonomy (Pi.single · 1)
        (boxExtend a b fun l ↦ U ⟨y + ZMod.torusCast M l.site, l.dir⟩)
        ⟨Abelian.torusOffset y p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ := by
  obtain ⟨x, μ, ν, hμν⟩ := p
  have e₁ : Abelian.torusOffset y (x + Pi.single μ 1) = Abelian.torusOffset y x + Pi.single μ 1 :=
    Abelian.torusOffset_add_single y x μ h₁
  have e₂ : Abelian.torusOffset y (x + Pi.single ν 1) = Abelian.torusOffset y x + Pi.single ν 1 :=
    Abelian.torusOffset_add_single y x ν h₂
  have k (x' : ι → ZMod M) (κ : ι) : torusBoxExtend y a b U ⟨x', κ⟩ =
      boxExtend a b (fun l ↦ U ⟨y + ZMod.torusCast M l.site, l.dir⟩)
        ⟨Abelian.torusOffset y x', κ⟩ := rfl
  simp only [plaquetteHolonomy, squareHolonomy, k, e₁, e₂]

/-- **The plaquettes of the extension near `y`** are within `δ` of `1` if the plaquettes of the
field at the sites of the box (in the chart at `y`, with their four corners in the box) are:
each is a plaquette of the box or has holonomy `1` (`norm_plaquetteHolonomy_boxExtend_sub_one_le`).
Nothing is assumed outside the box. -/
theorem norm_plaquetteHolonomy_torusBoxExtend_sub_one_le (y : ι → ZMod M) {a b : ι → ℤ}
    (hab : a ≤ b) {U : LatticeLink (ι → ZMod M) ι → unitary A} {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ q : LatticePlaquette (ι → ℤ) ι, q.site ∈ integerBox a b →
      q.site + Pi.single q.dir1 1 + Pi.single q.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) U
          ⟨y + ZMod.torusCast M q.site, q.dir1, q.dir2, q.dir1_lt_dir2⟩ : unitary A) : A) - 1‖ ≤
          δ)
    (p : LatticePlaquette (ι → ZMod M) ι)
    (h₁ : 2 * (Abelian.torusOffset y p.site p.dir1 + 1) ≤ M)
    (h₂ : 2 * (Abelian.torusOffset y p.site p.dir2 + 1) ≤ M) :
    ‖((plaquetteHolonomy (Pi.single · 1) (torusBoxExtend y a b U) p : unitary A) : A) - 1‖ ≤
      δ := by
  rw [plaquetteHolonomy_torusBoxExtend y a b U p h₁ h₂]
  refine norm_plaquetteHolonomy_boxExtend_sub_one_le hab hδ (fun q hq hq' ↦ ?_) _
  have e : plaquetteHolonomy (Pi.single · 1)
      (fun l : LatticeLink (ι → ℤ) ι ↦ U ⟨y + ZMod.torusCast M l.site, l.dir⟩) q =
      plaquetteHolonomy (Pi.single · 1) U
        ⟨y + ZMod.torusCast M q.site, q.dir1, q.dir2, q.dir1_lt_dir2⟩ := by
    simp only [plaquetteHolonomy, squareHolonomy, map_add, ZMod.torusCast_single, add_assoc]
  rw [e]
  exact hU q hq hq'

end Chart

/-! ### The four blocks of a coarse plaquette in the chart at the centre of its block -/

section Blocks

variable {L N : ℕ} [NeZero L] [NeZero N]

omit [LinearOrder ι] in
/-- **A site of a block next to `z`, in the chart at the centre of `z`**: if the block of `x` is
`z + t` with `t ∈ {0, 1}^ι`, the offset of `x` from the centre of `z` is `L t` plus the offset of
`x` in its block, for `4 L ≤ L N`. -/
theorem torusOffset_torusBlockCenter_eq (h4 : 4 * L ≤ L * N) {z : ι → ZMod N} {t : ι → ℤ}
    (ht : ∀ σ, 0 ≤ t σ ∧ t σ ≤ 1) {x : ι → ZMod (L * N)}
    (hx : torusBlockIndex L N x = z + ZMod.torusCast N t) :
    Abelian.torusOffset (torusBlockCenter L N z) x = (L : ℤ) • t + torusBlockOffset L N x := by
  have h1 := torusBlockCenter_torusBlockIndex_add_torusBlockOffset (L := L) (N := N) x
  rw [hx, show z + ZMod.torusCast N t = z + fun ν ↦ (t ν : ZMod N) from rfl,
    torusBlockCenter_add_intCast] at h1
  have e : torusBlockCenter L N z +
      ZMod.torusCast (L * N) ((L : ℤ) • t + torusBlockOffset L N x) = x := by
    refine Eq.trans ?_ h1
    rw [add_assoc]
    congr 1
    funext σ
    simp
  have hb : ∀ σ, -((L * N : ℕ) : ℤ) < ((L : ℤ) • t + torusBlockOffset L N x) σ * 2 ∧
      ((L : ℤ) • t + torusBlockOffset L N x) σ * 2 ≤ ((L * N : ℕ) : ℤ) := by
    intro σ
    have hmod : (x σ).val % L < L := Nat.mod_lt _ (NeZero.pos L)
    have hL2 : L / 2 * 2 ≤ L := Nat.div_mul_le_self L 2
    have h4' : (4 * L : ℤ) ≤ ((L * N : ℕ) : ℤ) := by exact_mod_cast h4
    have hL1 : (1 : ℤ) ≤ L := by exact_mod_cast NeZero.one_le
    obtain ⟨t0, t1⟩ := ht σ
    have hLt0 : (0 : ℤ) ≤ L * t σ := mul_nonneg (by positivity) t0
    have hLt1 : (L : ℤ) * t σ ≤ L := mul_le_of_le_one_right (by positivity) t1
    have hmod' : (((x σ).val % L : ℕ) : ℤ) < L := by exact_mod_cast hmod
    have hL2' : (((L / 2 : ℕ) : ℤ)) * 2 ≤ L := by exact_mod_cast hL2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, torusBlockOffset]
    constructor <;> nlinarith [(Nat.cast_nonneg ((x σ).val % L) : (0 : ℤ) ≤ _),
      (Nat.cast_nonneg (L / 2) : (0 : ℤ) ≤ _)]
  have key := torusOffset_add_torusCast (torusBlockCenter L N z) hb
  rwa [e] at key

omit [LinearOrder ι] in
/-- **The block of a site at a bounded offset from a centre**: the site at offset `L t + m` from
the centre of the block `z`, with `-⌊L/2⌋ ≤ m < L - ⌊L/2⌋`, lies in the block `z + t`. -/
theorem torusBlockIndex_torusBlockCenter_add_torusCast (z : ι → ZMod N) (t : ι → ℤ)
    {m : ι → ℤ} (hm : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ m ν ∧ m ν < L - (L / 2 : ℕ)) :
    torusBlockIndex L N (torusBlockCenter L N z + ZMod.torusCast (L * N) ((L : ℤ) • t + m)) =
      z + ZMod.torusCast N t := by
  have e : torusBlockCenter L N z + ZMod.torusCast (L * N) ((L : ℤ) • t + m) =
      torusBlockCenter L N (z + fun ν ↦ (t ν : ZMod N)) + fun ν ↦ (m ν : ZMod (L * N)) := by
    rw [torusBlockCenter_add_intCast, add_assoc]
    congr 1
    funext σ
    simp
  rw [e]
  exact (torusBlockIndex_torusBlockOffset_torusBlockCenter_add _ hm).1

/-- **The four blocks of a coarse plaquette from the box**: in the chart at the centre of the
block `z`, a site at an offset in `∏_σ [-⌊L/2⌋, L - ⌊L/2⌋ - 1 + L s_σ]`, `s = e_μ + e_ν`, lies in
one of the blocks `z`, `z + e_μ`, `z + e_ν`, `z + e_μ + e_ν` (Bałaban's `Δ(p')`, CMP 98 (46)). -/
theorem torusBlockIndex_mem_of_mem_integerBox (z : ι → ZMod N) {μ ν : ι} (hμν : μ ≠ ν)
    {v : ι → ℤ}
    (hv : v ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
      (fun σ ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + L * (Pi.single μ 1 + Pi.single ν 1 : ι → ℤ) σ)) :
    torusBlockIndex L N (torusBlockCenter L N z + ZMod.torusCast (L * N) v) ∈
      ({z, z + Pi.single μ 1, z + Pi.single ν 1, z + Pi.single μ 1 + Pi.single ν 1} :
        Set (ι → ZMod N)) := by
  set c : ℤ := (L : ℤ) - (L / 2 : ℕ) with hc
  set t : ι → ℤ := Pi.single μ (if v μ < c then 0 else 1) +
    Pi.single ν (if v ν < c then 0 else 1) with ht
  have hm : ∀ σ, -((L / 2 : ℕ) : ℤ) ≤ (v - (L : ℤ) • t) σ ∧ (v - (L : ℤ) • t) σ < c := by
    intro σ
    have h := hv σ
    simp only at h
    by_cases h1 : σ = μ
    · subst h1
      simp only [ht, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hμν, smul_eq_mul, add_zero, mul_one] at h ⊢
      split_ifs <;> constructor <;> omega
    · by_cases h2 : σ = ν
      · subst h2
        simp only [ht, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne h1, smul_eq_mul, zero_add, mul_one] at h ⊢
        split_ifs <;> constructor <;> omega
      · simp only [ht, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.single_eq_of_ne h1,
          Pi.single_eq_of_ne h2, smul_eq_mul, add_zero, mul_zero, sub_zero] at h ⊢
        constructor <;> omega
  have key := torusBlockIndex_torusBlockCenter_add_torusCast (L := L) (N := N) z t hm
  rw [show (L : ℤ) • t + (v - (L : ℤ) • t) = v by abel] at key
  rw [key]
  by_cases hμ' : v μ < c <;> by_cases hν' : v ν < c <;>
    simp [ht, hμ', hν', map_add, ZMod.torusCast_single, add_assoc]

/-- **The box from the four blocks of a coarse plaquette**: a site in one of the blocks `z`,
`z + e_μ`, `z + e_ν`, `z + e_μ + e_ν` has its offset from the centre of `z` in
`∏_σ [-⌊L/2⌋, L - ⌊L/2⌋ - 1 + L s_σ]`, `s = e_μ + e_ν`, for `4 L ≤ L N`. -/
theorem torusOffset_mem_integerBox_of_torusBlockIndex_mem (h4 : 4 * L ≤ L * N)
    (z : ι → ZMod N) {μ ν : ι} (hμν : μ ≠ ν) {x : ι → ZMod (L * N)}
    (hx : torusBlockIndex L N x ∈ ({z, z + Pi.single μ 1, z + Pi.single ν 1,
        z + Pi.single μ 1 + Pi.single ν 1} : Set (ι → ZMod N))) :
    Abelian.torusOffset (torusBlockCenter L N z) x ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
      (fun σ ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + L * (Pi.single μ 1 + Pi.single ν 1 : ι → ℤ) σ) := by
  have key (t : ι → ℤ) (ht : ∀ σ, 0 ≤ t σ ∧ t σ ≤ 1)
      (ht' : ∀ σ, t σ ≤ (Pi.single μ 1 + Pi.single ν 1 : ι → ℤ) σ)
      (hxt : torusBlockIndex L N x = z + ZMod.torusCast N t) :
      Abelian.torusOffset (torusBlockCenter L N z) x ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun σ ↦ (L : ℤ) - (L / 2 : ℕ) - 1 +
          L * (Pi.single μ 1 + Pi.single ν 1 : ι → ℤ) σ) := by
    rw [torusOffset_torusBlockCenter_eq h4 ht hxt]
    intro σ
    have hmod : (x σ).val % L < L := Nat.mod_lt _ (NeZero.pos L)
    have hmod' : (((x σ).val % L : ℕ) : ℤ) < L := by exact_mod_cast hmod
    have hLt0 : (0 : ℤ) ≤ L * t σ := mul_nonneg (by positivity) (ht σ).1
    have hLt1 : (L : ℤ) * t σ ≤ L * (Pi.single μ 1 + Pi.single ν 1 : ι → ℤ) σ :=
      mul_le_mul_of_nonneg_left (ht' σ) (by positivity)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, torusBlockOffset] at hLt1 ⊢
    constructor <;> linarith [(Nat.cast_nonneg ((x σ).val % L) : (0 : ℤ) ≤ _)]
  have hs (σ : ι) : 0 ≤ (Pi.single μ 1 + Pi.single ν 1 : ι → ℤ) σ := by
    simp only [Pi.add_apply]
    exact add_nonneg (by by_cases h : σ = μ <;> simp [h])
      (by by_cases h : σ = ν <;> simp [h])
  have h01 (σ κ : ι) : 0 ≤ (Pi.single κ 1 : ι → ℤ) σ ∧ (Pi.single κ 1 : ι → ℤ) σ ≤ 1 := by
    by_cases h : σ = κ <;> simp [h]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with h | h | h | h
  · exact key 0 (fun _ ↦ by simp) (fun σ ↦ by simpa using hs σ) (by simp [h])
  · refine key (Pi.single μ 1) (fun σ ↦ h01 σ μ) (fun σ ↦ ?_) (by simp [h, ZMod.torusCast_single])
    simp only [Pi.add_apply, le_add_iff_nonneg_right]
    exact (h01 σ ν).1
  · refine key (Pi.single ν 1) (fun σ ↦ h01 σ ν) (fun σ ↦ ?_) (by simp [h, ZMod.torusCast_single])
    simp only [Pi.add_apply, le_add_iff_nonneg_left]
    exact (h01 σ μ).1
  · refine key (Pi.single μ 1 + Pi.single ν 1) (fun σ ↦ ?_) (fun _ ↦ le_rfl)
      (by simp [h, map_add, ZMod.torusCast_single, add_assoc])
    refine ⟨hs σ, ?_⟩
    by_cases h1 : σ = μ
    · subst h1
      simp [Pi.single_eq_of_ne hμν]
    · simp only [Pi.add_apply, Pi.single_eq_of_ne h1, zero_add]
      exact (h01 σ ν).2

end Blocks

/-! ### The extension from the four blocks -/

section Extension

variable [Fintype ι] {L N : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] in
/-- **The extension from the four blocks agrees with the field on their links**: a link with both
ends in the blocks `z`, `z + e_μ`, `z + e_ν`, `z + e_μ + e_ν` carries the field. -/
theorem torusBoxExtend_eq_of_blocks {G : Type*} [Group G] (h4 : 4 * L ≤ L * N) (z : ι → ZMod N)
    {μ ν : ι} (hμν : μ ≠ ν) (U : LatticeLink (ι → ZMod (L * N)) ι → G)
    {l : LatticeLink (ι → ZMod (L * N)) ι}
    (hl : torusBlockIndex L N l.site ∈ ({z, z + Pi.single μ 1, z + Pi.single ν 1,
        z + Pi.single μ 1 + Pi.single ν 1} : Set (ι → ZMod N)))
    (hl' : torusBlockIndex L N (l.site + Pi.single l.dir 1) ∈ ({z, z + Pi.single μ 1,
        z + Pi.single ν 1, z + Pi.single μ 1 + Pi.single ν 1} : Set (ι → ZMod N))) :
    torusBoxExtend (torusBlockCenter L N z) (fun _ ↦ -((L / 2 : ℕ) : ℤ))
      (fun σ ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + L * (Pi.single μ 1 + Pi.single ν 1 : ι → ℤ) σ) U l =
      U l := by
  have hx := torusOffset_mem_integerBox_of_torusBlockIndex_mem h4 z hμν hl
  have hx' := torusOffset_mem_integerBox_of_torusBlockIndex_mem h4 z hμν hl'
  have hs1 : (Pi.single μ 1 + Pi.single ν 1 : ι → ℤ) l.dir ≤ 1 := by
    by_cases h1 : l.dir = μ
    · rw [h1]
      simp [Pi.single_eq_of_ne hμν]
    · simp only [Pi.add_apply, Pi.single_eq_of_ne h1, zero_add]
      by_cases h2 : l.dir = ν <;> simp [h2]
  have hLs : (L : ℤ) * (Pi.single μ 1 + Pi.single ν 1 : ι → ℤ) l.dir ≤ L :=
    mul_le_of_le_one_right (by positivity) hs1
  have h4' : (4 * L : ℤ) ≤ ((L * N : ℕ) : ℤ) := by exact_mod_cast h4
  have hwrap : 2 * (Abelian.torusOffset (torusBlockCenter L N z) l.site l.dir + 1) ≤
      ((L * N : ℕ) : ℤ) := by
    have h := (hx l.dir).2
    linarith [(Nat.cast_nonneg (L / 2) : (0 : ℤ) ≤ _)]
  rw [Abelian.torusOffset_add_single _ _ _ hwrap] at hx'
  exact torusBoxExtend_of_mem _ U hx hx'

omit [Fintype ι] in
/-- **The plaquettes of the box in the chart are plaquettes of the four blocks**: if every
plaquette with its four corners in the blocks `z`, `z + e_μ`, `z + e_ν`, `z + e_μ + e_ν` is
within `δ` of `1`, so is the plaquette at every site of the box of the chart at the centre of `z`
with its four corners in the box. -/
theorem norm_plaquetteHolonomy_add_torusCast_sub_one_le_of_blocks {A : Type*} [CStarAlgebra A]
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (z : ι → ZMod N) {μ ν : ι} (hμν : μ ≠ ν)
    {δ : ℝ}
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      (∀ c ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
          p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (L * N))),
        torusBlockIndex L N c ∈ ({z, z + Pi.single μ 1, z + Pi.single ν 1,
          z + Pi.single μ 1 + Pi.single ν 1} : Set (ι → ZMod N))) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    (q : LatticePlaquette (ι → ℤ) ι)
    (hq : q.site ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
      (fun σ ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + L * (Pi.single μ 1 + Pi.single ν 1 : ι → ℤ) σ))
    (hq' : q.site + Pi.single q.dir1 1 + Pi.single q.dir2 1 ∈ integerBox
      (fun _ ↦ -((L / 2 : ℕ) : ℤ))
      (fun σ ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + L * (Pi.single μ 1 + Pi.single ν 1 : ι → ℤ) σ)) :
    ‖((plaquetteHolonomy (Pi.single · 1) U ⟨torusBlockCenter L N z +
      ZMod.torusCast (L * N) q.site, q.dir1, q.dir2, q.dir1_lt_dir2⟩ : unitary A) : A) - 1‖ ≤
      δ := by
  have hle (σ κ : ι) : 0 ≤ (Pi.single κ 1 : ι → ℤ) σ := by
    by_cases h : σ = κ <;> simp [h]
  have hw : ∀ w ∈ ({q.site, q.site + Pi.single q.dir1 1, q.site + Pi.single q.dir2 1,
      q.site + Pi.single q.dir1 1 + Pi.single q.dir2 1} : Set (ι → ℤ)),
      w ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun σ ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + L * (Pi.single μ 1 + Pi.single ν 1 : ι → ℤ) σ) := by
    intro w hw σ
    have h1 := hq σ
    have h2 := hq' σ
    have e1 := hle σ q.dir1
    have e2 := hle σ q.dir2
    simp only [Pi.add_apply] at h1 h2 ⊢
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> (try simp only [Pi.add_apply]) <;>
      constructor <;> linarith
  refine hp _ fun c hc ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact torusBlockIndex_mem_of_mem_integerBox z hμν (hw _ (by simp))
  · have h := torusBlockIndex_mem_of_mem_integerBox (L := L) (N := N) z hμν
      (hw (q.site + Pi.single q.dir1 1) (by simp))
    rwa [map_add, ZMod.torusCast_single, ← add_assoc] at h
  · have h := torusBlockIndex_mem_of_mem_integerBox (L := L) (N := N) z hμν
      (hw (q.site + Pi.single q.dir2 1) (by simp))
    rwa [map_add, ZMod.torusCast_single, ← add_assoc] at h
  · have h := torusBlockIndex_mem_of_mem_integerBox (L := L) (N := N) z hμν
      (hw (q.site + Pi.single q.dir1 1 + Pi.single q.dir2 1) (by simp))
    rwa [map_add, map_add, ZMod.torusCast_single, ZMod.torusCast_single, ← add_assoc,
      ← add_assoc] at h

end Extension

/-! ### CMP 98 Proposition 1 on the four blocks -/

section Proposition1

variable [Fintype ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- **The special unitary block average reads only the two blocks of its link**: the coarse link
`c` depends only on the fine field on the links with both ends in the blocks of `c₋` and `c₊`
(the special unitary case of `torusBlockAverageMap_congr`). -/
theorem torusSpecialUnitaryBlockAverageMap_congr_of_blocks {n : Type*} [Fintype n]
    [DecidableEq n] {U U' : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    {c : LatticeLink (ι → ZMod N) ι}
    (h : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      torusBlockIndex L N l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L N (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → U l = U' l) :
    torusSpecialUnitaryBlockAverageMap L N U c = torusSpecialUnitaryBlockAverageMap L N U' c := by
  refine torusSpecialUnitaryBlockAverageMap_apply_congr fun l hl ↦ ?_
  rcases hl with hl | ⟨t, ht, hl⟩
  · rw [mem_pathLinks_replicate_true] at hl
    obtain ⟨k, hk, rfl⟩ := hl
    have hstr (k : ℕ) (hk : k ≤ L) : torusBlockIndex L N (torusBlockCenter L N c.site +
        k • (Pi.single c.dir 1 : ι → ZMod (L * N))) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod N)) := by
      rcases torusBlockIndex_torusBlockCenter_add_nsmul (L := L) c.site c.dir hk with h | h
      · exact Finset.mem_insert.2 (Or.inl h)
      · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h))
    refine h _ (hstr k hk.le) ?_
    change torusBlockIndex L N (torusBlockCenter L N c.site +
      k • (Pi.single c.dir 1 : ι → ZMod (L * N)) + Pi.single c.dir 1) ∈ _
    rw [add_assoc, ← succ_nsmul]
    exact hstr (k + 1) hk
  · obtain ⟨h1, h2⟩ := torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord ht hl
    exact h l h1 h2

/-- **The plaquettes of the extension from the four blocks near the centre**: under the
hypothesis of CMP 98 Proposition 1 on the four blocks, every plaquette of the extension
(`torusBoxExtend`) within `(2 d + 3) L + 1` of the centre of `z` is within `δ` of `1`, on a torus
of side `L N ≥ 2 ((2 d + 3) L + 2)`. -/
theorem norm_plaquetteHolonomy_torusBoxExtend_sub_one_le_of_blocks {A : Type*} [CStarAlgebra A]
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 2) ≤ L * N)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (z : ι → ZMod N) {μ ν : ι} (hμν : μ ≠ ν)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      (∀ c ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
          p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (L * N))),
        torusBlockIndex L N c ∈ ({z, z + Pi.single μ 1, z + Pi.single ν 1,
          z + Pi.single μ 1 + Pi.single ν 1} : Set (ι → ZMod N))) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    (p : LatticePlaquette (ι → ZMod (L * N)) ι)
    (hpz : torusDist p.site (torusBlockCenter L N z) ≤ (2 * Fintype.card ι + 3) * L + 1) :
    ‖((plaquetteHolonomy (Pi.single · 1) (torusBoxExtend (torusBlockCenter L N z)
      (fun _ ↦ -((L / 2 : ℕ) : ℤ))
      (fun σ ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + L * (Pi.single μ 1 + Pi.single ν 1 : ι → ℤ) σ) U)
        p : unitary A) : A) - 1‖ ≤ δ := by
  have hab : (fun _ ↦ -((L / 2 : ℕ) : ℤ)) ≤
      (fun σ ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + L * (Pi.single μ 1 + Pi.single ν 1 : ι → ℤ) σ) := by
    intro σ
    have hL2 : L / 2 < L := Nat.div_lt_self (NeZero.pos L) one_lt_two
    have hs : (0 : ℤ) ≤ L * (Pi.single μ 1 + Pi.single ν 1 : ι → ℤ) σ := by
      refine mul_nonneg (by positivity) ?_
      simp only [Pi.add_apply]
      exact add_nonneg (by by_cases h : σ = μ <;> simp [h]) (by by_cases h : σ = ν <;> simp [h])
    have : ((L / 2 : ℕ) : ℤ) < L := by exact_mod_cast hL2
    dsimp only
    linarith
  have hwrap (κ : ι) : 2 * (Abelian.torusOffset (torusBlockCenter L N z) p.site κ + 1) ≤
      ((L * N : ℕ) : ℤ) := by
    have h1 := Abelian.natAbs_valMinAbs_le_torusDist p.site (torusBlockCenter L N z) κ
    have h2 : (p.site κ - torusBlockCenter L N z κ).valMinAbs.natAbs ≤
        (2 * Fintype.card ι + 3) * L + 1 := by exact_mod_cast h1.trans hpz
    have h3 := Int.le_natAbs (a := (p.site κ - torusBlockCenter L N z κ).valMinAbs)
    change 2 * ((p.site κ - torusBlockCenter L N z κ).valMinAbs + 1) ≤ ((L * N : ℕ) : ℤ)
    omega
  exact norm_plaquetteHolonomy_torusBoxExtend_sub_one_le _ hab hδ
    (fun q hq hq' ↦ norm_plaquetteHolonomy_add_torusCast_sub_one_le_of_blocks U z hμν hp q hq hq')
    p (hwrap _) (hwrap _)

omit [Fintype ι] [NeZero N] in
/-- The corners of a coarse plaquette and the blocks read by its four links. -/
theorem mem_blocks_of_plaquette (z : ι → ZMod N) (μ ν : ι) :
    z ∈ ({z, z + Pi.single μ 1, z + Pi.single ν 1, z + Pi.single μ 1 + Pi.single ν 1} :
      Set (ι → ZMod N)) ∧
    z + Pi.single μ 1 ∈ ({z, z + Pi.single μ 1, z + Pi.single ν 1,
      z + Pi.single μ 1 + Pi.single ν 1} : Set (ι → ZMod N)) ∧
    z + Pi.single ν 1 ∈ ({z, z + Pi.single μ 1, z + Pi.single ν 1,
      z + Pi.single μ 1 + Pi.single ν 1} : Set (ι → ZMod N)) ∧
    z + Pi.single μ 1 + Pi.single ν 1 ∈ ({z, z + Pi.single μ 1, z + Pi.single ν 1,
      z + Pi.single μ 1 + Pi.single ν 1} : Set (ι → ZMod N)) ∧
    z + Pi.single ν 1 + Pi.single μ 1 ∈ ({z, z + Pi.single μ 1, z + Pi.single ν 1,
      z + Pi.single μ 1 + Pi.single ν 1} : Set (ι → ZMod N)) := by
  refine ⟨by simp, by simp, by simp, by simp, ?_⟩
  rw [add_right_comm]
  simp

omit [NeZero N] in
/-- A site of one of the two blocks of a link of the coarse plaquette lies in the four
blocks. -/
theorem mem_blocks_of_mem_pair {z : ι → ZMod N} {μ ν : ι} {c : LatticeLink (ι → ZMod N) ι}
    (h₁ : c.site ∈ ({z, z + Pi.single μ 1, z + Pi.single ν 1,
      z + Pi.single μ 1 + Pi.single ν 1} : Set (ι → ZMod N)))
    (h₂ : c.site + Pi.single c.dir 1 ∈ ({z, z + Pi.single μ 1, z + Pi.single ν 1,
      z + Pi.single μ 1 + Pi.single ν 1} : Set (ι → ZMod N))) {w : ι → ZMod N}
    (hw : w ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod N))) :
    w ∈ ({z, z + Pi.single μ 1, z + Pi.single ν 1,
      z + Pi.single μ 1 + Pi.single ν 1} : Set (ι → ZMod N)) := by
  rcases Finset.mem_insert.1 hw with rfl | hw
  · exact h₁
  · rw [Finset.mem_singleton.1 hw]
    exact h₂

/-- **CMP 98 Proposition 1 with (44) on the four blocks** (T. Bałaban, CMP 98 (1985), 17, (51),
p. 25, with the remark before (51), "the bound above depends on bounds for `V(∂p) - 1` on
`Δ(p')`, i.e. for `p ∈ Δ(p')`", and (46), `Δ(p') = B(y₀) ∪ B(y₁) ∪ B(y₂) ∪ B(y)`), for the
double-contour average (0.4) of CMP 109: if every plaquette of `U` with its four corners in the
blocks of the corners `z`, `z + e_μ`, `z + e_ν`, `z + e_μ + e_ν` of the coarse plaquette
`(z; μ ν)` is within `δ` of `1` and `42 κ L² δ ≤ 1` (Bałaban's `α₀ ≤ c₂'`), the coarse plaquette
is within `L² δ + C₀ (L² δ)²` of `1`, `C₀ = 432 κ²`, `κ = π (d + 1) (2 d + 3)` depending only on
`d`, on a torus of side `L N ≥ 2 ((2 d + 3) L + 2)`. The carrier's Proposition 1
(`norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le_of_near`) applied to the extension of `U`
from the four blocks (`torusBoxExtend`), which has the same coarse plaquette
(`torusBlockAverageMap_congr`). -/
theorem norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le_of_blocks {A : Type*}
    [CStarAlgebra A] (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (z : ι → ZMod N)
    {μ ν : ι} (hμν : μ < ν) {δ : ℝ}
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      (∀ c ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
          p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (L * N))),
        torusBlockIndex L N c ∈ ({z, z + Pi.single μ 1, z + Pi.single ν 1,
          z + Pi.single μ 1 + Pi.single ν 1} : Set (ι → ZMod N))) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 2) ≤ L * N)
    (hδ : 42 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) * (L ^ 2 * δ) ≤ 1) :
    ‖((plaquetteHolonomy (Pi.single · 1) (torusBlockAverageMap L N U) ⟨z, μ, ν, hμν⟩ :
        unitary A) : A) - 1‖ ≤
      L ^ 2 * δ + 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
        (L ^ 2 * δ) ^ 2 := by
  have h4 : 4 * L ≤ L * N := le_trans (by nlinarith [Nat.zero_le (Fintype.card ι * L)]) hN
  have hN' : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N := by omega
  have hδ0 : 0 ≤ δ := by
    refine (norm_nonneg _).trans
      (norm_plaquetteHolonomy_add_torusCast_sub_one_le_of_blocks U z hμν.ne hp ⟨0, μ, ν, hμν⟩
        (fun σ ↦ ?_) (fun σ ↦ ?_))
    all_goals
      have hL2 : L / 2 < L := Nat.div_lt_self (NeZero.pos L) one_lt_two
      have : ((L / 2 : ℕ) : ℤ) < L := by exact_mod_cast hL2
      have hL1 : (1 : ℤ) ≤ L := by exact_mod_cast NeZero.one_le
      by_cases h1 : σ = μ
      · subst h1
        simp only [Pi.add_apply, Pi.zero_apply, Pi.single_eq_same, Pi.single_eq_of_ne hμν.ne]
        constructor <;> linarith
      · by_cases h2 : σ = ν
        · subst h2
          simp only [Pi.add_apply, Pi.zero_apply, Pi.single_eq_same, Pi.single_eq_of_ne h1]
          constructor <;> linarith
        · simp only [Pi.add_apply, Pi.zero_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
          constructor <;> linarith
  have hW := norm_plaquetteHolonomy_torusBoxExtend_sub_one_le_of_blocks hN U z hμν.ne hδ0 hp
  have key := norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le_of_near _ z hμν hW hN' hδ
  have hc (c : LatticeLink (ι → ZMod N) ι)
      (h₁ : c.site ∈ ({z, z + Pi.single μ 1, z + Pi.single ν 1,
        z + Pi.single μ 1 + Pi.single ν 1} : Set (ι → ZMod N)))
      (h₂ : c.site + Pi.single c.dir 1 ∈ ({z, z + Pi.single μ 1, z + Pi.single ν 1,
        z + Pi.single μ 1 + Pi.single ν 1} : Set (ι → ZMod N))) :
      torusBlockAverageMap L N U c = torusBlockAverageMap L N (torusBoxExtend
        (torusBlockCenter L N z) (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun σ ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + L * (Pi.single μ 1 + Pi.single ν 1 : ι → ℤ) σ)
        U) c :=
    torusBlockAverageMap_congr fun l hl hl' ↦ (torusBoxExtend_eq_of_blocks h4 z hμν.ne U
      (mem_blocks_of_mem_pair h₁ h₂ hl) (mem_blocks_of_mem_pair h₁ h₂ hl')).symm
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := mem_blocks_of_plaquette z μ ν
  have he : plaquetteHolonomy (Pi.single · 1) (torusBlockAverageMap L N U) ⟨z, μ, ν, hμν⟩ =
      plaquetteHolonomy (Pi.single · 1) (torusBlockAverageMap L N (torusBoxExtend
        (torusBlockCenter L N z) (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun σ ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + L * (Pi.single μ 1 + Pi.single ν 1 : ι → ℤ) σ)
        U)) ⟨z, μ, ν, hμν⟩ := by
    simp only [plaquetteHolonomy, squareHolonomy]
    rw [hc ⟨z, μ⟩ b₁ b₂, hc ⟨z + Pi.single μ 1, ν⟩ b₂ b₄, hc ⟨z + Pi.single ν 1, μ⟩ b₃ b₅,
      hc ⟨z, ν⟩ b₁ b₃]
  rw [he]
  exact key

/-- **CMP 98 Proposition 1 with (44) on the four blocks, for the special unitary average**
(`norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le_of_blocks` for
`torusSpecialUnitaryBlockAverageMap`): if every plaquette of the `SU(n)` field `U` with its four
corners in the blocks of the corners of `(z; μ ν)` is within `δ` of `1`, `42 κ L² δ ≤ 1` and
`n (2 (d + 1) L)² δ < 2` (the generators of the average are then traceless,
`AveragePlaquetteSpecialUnitary`), the coarse plaquette is within `L² δ + C₀ (L² δ)²` of `1`, on a
torus of side `L N ≥ 2 ((2 d + 3) L + 2)` (removed by the cover lift:
`norm_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_sub_one_le_of_blocks`, DomainCube). -/
theorem norm_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_sub_one_le_of_blocks_of_le
    {n : Type*} [Fintype n] [DecidableEq n]
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) (z : ι → ZMod N)
    {μ ν : ι} (hμν : μ < ν) {δ : ℝ}
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      (∀ c ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
          p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (L * N))),
        torusBlockIndex L N c ∈ ({z, z + Pi.single μ 1, z + Pi.single ν 1,
          z + Pi.single μ 1 + Pi.single ν 1} : Set (ι → ZMod N))) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ δ)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 2) ≤ L * N)
    (hδ : 42 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) * (L ^ 2 * δ) ≤ 1)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) < 2) :
    ‖((plaquetteHolonomy (Pi.single · 1) (torusSpecialUnitaryBlockAverageMap L N U)
        ⟨z, μ, ν, hμν⟩ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
      L ^ 2 * δ + 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
        (L ^ 2 * δ) ^ 2 := by
  have h4 : 4 * L ≤ L * N := le_trans (by nlinarith [Nat.zero_le (Fintype.card ι * L)]) hN
  have hN' : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N := by omega
  -- the plaquettes of the image in `U(n)`
  have hp' : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      (∀ c ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
          p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (L * N))),
        torusBlockIndex L N c ∈ ({z, z + Pi.single μ 1, z + Pi.single ν 1,
          z + Pi.single μ 1 + Pi.single ν 1} : Set (ι → ZMod N))) →
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField U) p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ ≤ δ := by
    intro p hc
    have e : plaquetteHolonomy (Pi.single · 1) (toUnitaryField U) p =
        Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) U p) := by
      simp only [toUnitaryField, plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
    rw [e, Matrix.specialUnitaryGroup.coe_toUnitary]
    exact hp p hc
  have hδ0 : 0 ≤ δ := by
    refine (norm_nonneg _).trans
      (norm_plaquetteHolonomy_add_torusCast_sub_one_le_of_blocks _ z hμν.ne hp' ⟨0, μ, ν, hμν⟩
        (fun σ ↦ ?_) (fun σ ↦ ?_))
    all_goals
      have hL2 : L / 2 < L := Nat.div_lt_self (NeZero.pos L) one_lt_two
      have : ((L / 2 : ℕ) : ℤ) < L := by exact_mod_cast hL2
      have hL1 : (1 : ℤ) ≤ L := by exact_mod_cast NeZero.one_le
      by_cases h1 : σ = μ
      · subst h1
        simp only [Pi.add_apply, Pi.zero_apply, Pi.single_eq_same, Pi.single_eq_of_ne hμν.ne]
        constructor <;> linarith
      · by_cases h2 : σ = ν
        · subst h2
          simp only [Pi.add_apply, Pi.zero_apply, Pi.single_eq_same, Pi.single_eq_of_ne h1]
          constructor <;> linarith
        · simp only [Pi.add_apply, Pi.zero_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
          constructor <;> linarith
  set W := torusBoxExtend (torusBlockCenter L N z) (fun _ ↦ -((L / 2 : ℕ) : ℤ))
    (fun σ ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + L * (Pi.single μ 1 + Pi.single ν 1 : ι → ℤ) σ) U
    with hWdef
  have hWu : toUnitaryField W = torusBoxExtend (torusBlockCenter L N z)
      (fun _ ↦ -((L / 2 : ℕ) : ℤ))
      (fun σ ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + L * (Pi.single μ 1 + Pi.single ν 1 : ι → ℤ) σ)
      (toUnitaryField U) :=
    funext fun l ↦ map_torusBoxExtend Matrix.specialUnitaryGroup.toUnitary _ _ _ U l
  have hW : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      torusDist p.site (torusBlockCenter L N z) ≤ (2 * Fintype.card ι + 3) * L + 1 →
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField W) p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ ≤ δ := by
    rw [hWu]
    exact norm_plaquetteHolonomy_torusBoxExtend_sub_one_le_of_blocks hN _ z hμν.ne hδ0 hp'
  have key :=
    norm_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_sub_one_le_of_near W z hμν hW hN'
      hδ hn
  have hc (c : LatticeLink (ι → ZMod N) ι)
      (h₁ : c.site ∈ ({z, z + Pi.single μ 1, z + Pi.single ν 1,
        z + Pi.single μ 1 + Pi.single ν 1} : Set (ι → ZMod N)))
      (h₂ : c.site + Pi.single c.dir 1 ∈ ({z, z + Pi.single μ 1, z + Pi.single ν 1,
        z + Pi.single μ 1 + Pi.single ν 1} : Set (ι → ZMod N))) :
      torusSpecialUnitaryBlockAverageMap L N U c = torusSpecialUnitaryBlockAverageMap L N W c :=
    torusSpecialUnitaryBlockAverageMap_congr_of_blocks fun l hl hl' ↦
      (torusBoxExtend_eq_of_blocks h4 z hμν.ne U (mem_blocks_of_mem_pair h₁ h₂ hl)
        (mem_blocks_of_mem_pair h₁ h₂ hl')).symm
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := mem_blocks_of_plaquette z μ ν
  have he : plaquetteHolonomy (Pi.single · 1) (torusSpecialUnitaryBlockAverageMap L N U)
      ⟨z, μ, ν, hμν⟩ =
      plaquetteHolonomy (Pi.single · 1) (torusSpecialUnitaryBlockAverageMap L N W)
        ⟨z, μ, ν, hμν⟩ := by
    simp only [plaquetteHolonomy, squareHolonomy]
    rw [hc ⟨z, μ⟩ b₁ b₂, hc ⟨z + Pi.single μ 1, ν⟩ b₂ b₄, hc ⟨z + Pi.single ν 1, μ⟩ b₃ b₅,
      hc ⟨z, ν⟩ b₁ b₃]
  rw [he]
  exact key

end Proposition1

end LatticeGauge
