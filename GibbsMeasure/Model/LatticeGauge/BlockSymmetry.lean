/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.GroupTheory.SignedPerm.Affine
public import GibbsMeasure.Model.LatticeGauge.RegularClass
public import GibbsMeasure.Model.LatticeGauge.Block
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.TorusCoarse
public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDist

/-!
# The symmetries of the blocks of odd side

The lattice symmetries of [RN1, §2.2] on the carrier's grids. RN1 centres the `M`-cubes (and all
blocks of odd side) at the multiples of the side; the carrier's blocks of side `s` start at the
multiples of `s` (`cubeIndex`, `torusCoarse`, centres `torusBlockCenter` at `s k + ⌊s/2⌋`). The
carrier grid is RN1's shifted by `z₀ = ⌊s/2⌋`, so RN1's symmetry `x ↦ r x + s a` is
`blockSymm s r a : x ↦ r (x - z₀) + z₀ + s a`. For even `s` the block centres are not fixed by the
reflections, which is why RN1 takes `L` odd and `M = L^m`.

* `blockSymm`, `blockSymm_smul_apply`, `blockSymm_one_smul_apply`.
* `cubeIndex_blockSymm_smul`, `torusCoarse_blockSymm_smul`: for odd `s` the block of
  `blockSymm s r a • x` is `r k + a` (`blockSymm 1 r a • k`).
* `blockSymm_smul_torusBlockCenter`: the block centres move with the blocks.
* `blockSymm_mul_eq`, `blockSymm_one_fineTranslation`: for odd `L` and `s`, the symmetry of the
  blocks of side `L s` with translation `a'` is the symmetry of the blocks of side `s` with
  translation `L a' + c₀ - r c₀`, `c₀ = ⌊L/2⌋` ([RN1]'s fine representative `(S, L a')` in the
  carrier's coordinates), which acts on the `s`-blocks as `blockSymm L r a'`.
* `torusSupDist_smul`: every affine signed permutation is an isometry of the torus distance.

Also here (homes of inputs): `blockSymm_one_one_smul` (`blockSymm 1 1 a` is the translation by `a`),
`blockSymm_mul_blockSymm_one_one_half` (the step symmetry of the centred cubes).

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §2.1 (`M`-cubes centred at `M ℤ³`, blocks of odd side centred in the same way), §2.2
  (the lattice symmetries `g̃ = (S, a)`, `a ∈ M ℤ³`) and the proof of
  prop:rg-activity-contraction (the fine representative `(S, L a')` of `(S, a')`).
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge

namespace AffineSignedPerm

variable {ι : Type*}

/-- **The symmetries of the blocks of side `s`** ([RN1, §2.1–2.2]): `x ↦ r (x - z₀) + z₀ + s a`
with `z₀ = (⌊s/2⌋, …, ⌊s/2⌋)` the centre of the block `[0, s)^ι`. For odd `s` they permute the
blocks `s k + [0, s)^ι` by `k ↦ r k + a` (`cubeIndex_blockSymm_smul`): the carrier's blocks start
at the multiples of `s`, RN1's are centred at `s ℤ^ι`, so RN1's `(r, s a)` is `blockSymm s r a`.
For `s = 1` it is `x ↦ r x + a`. -/
def blockSymm (s : ℕ) (r : SignedPerm ι) (a : ι → ℤ) : AffineSignedPerm ι :=
  ⟨Multiplicative.ofAdd ((fun _ ↦ ((s / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((s / 2 : ℕ) : ℤ)) +
    (s : ℤ) • a), r⟩

@[simp]
theorem blockSymm_right (s : ℕ) (r : SignedPerm ι) (a : ι → ℤ) : (blockSymm s r a).right = r :=
  rfl

theorem blockSymm_smul_apply {R : Type*} [Ring R] (s : ℕ) (r : SignedPerm ι) (a : ι → ℤ)
    (x : ι → R) (i : ι) :
    (blockSymm s r a • x) i =
      (r.left i : ℤ) * (x (r.right⁻¹ i) - ((s / 2 : ℕ) : R)) + ((s / 2 : ℕ) : R) + s * a i := by
  rw [smul_apply, SignedPerm.smul_apply]
  simp only [blockSymm, translationPart, toAdd_ofAdd, Pi.add_apply, Pi.sub_apply,
    SignedPerm.smul_apply, Pi.smul_apply, smul_eq_mul, Units.smul_def]
  generalize s / 2 = z
  rw [zsmul_eq_mul]
  push_cast
  rw [mul_sub]
  abel

/-- `blockSymm 1 r a` is `x ↦ r x + a`. -/
theorem blockSymm_one_smul_apply {R : Type*} [Ring R] (r : SignedPerm ι) (a : ι → ℤ)
    (x : ι → R) (i : ι) : (blockSymm 1 r a • x) i = (r.left i : ℤ) * x (r.right⁻¹ i) + a i := by
  rw [blockSymm_smul_apply]
  simp

/-- **The fine representative of a coarse block symmetry** ([RN1, proof of
prop:rg-activity-contraction]: `(S, a')` has the fine representative `(S, L a')`): for odd `L` the
symmetry of the blocks of side `L s` is a symmetry of the blocks of side `s`, with the block
translation `L a' + c₀ - r c₀`, `c₀ = (⌊L/2⌋, …)` (`blockSymm_one_fineTranslation`). -/
theorem blockSymm_mul_eq {s L : ℕ} (hs : Odd s) (hL : Odd L) (r : SignedPerm ι) (a : ι → ℤ) :
    blockSymm (L * s) r a = blockSymm s r ((L : ℤ) • a + (fun _ ↦ ((L / 2 : ℕ) : ℤ)) -
      r • (fun _ ↦ ((L / 2 : ℕ) : ℤ))) := by
  obtain ⟨k, rfl⟩ := hs
  obtain ⟨l, rfl⟩ := hL
  have h1 : (2 * l + 1) * (2 * k + 1) / 2 = k + (2 * k + 1) * l := by
    rw [show (2 * l + 1) * (2 * k + 1) = 2 * (k + (2 * k + 1) * l) + 1 by ring]
    omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  have h3 : (2 * l + 1) / 2 = l := by omega
  refine SemidirectProduct.ext ?_ rfl
  simp only [blockSymm, h1, h2, h3]
  congr 1
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, SignedPerm.smul_apply, Units.smul_def,
    Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The block translation of the fine representative is the coarse symmetry of the blocks of
side `L` of the cubes: `blockSymm 1 r (L a' + c₀ - r c₀) = blockSymm L r a'`. -/
theorem blockSymm_one_fineTranslation (L : ℕ) (r : SignedPerm ι) (a : ι → ℤ) :
    blockSymm 1 r ((L : ℤ) • a + (fun _ ↦ ((L / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L / 2 : ℕ) : ℤ))) =
      blockSymm L r a := by
  refine SemidirectProduct.ext ?_ rfl
  simp only [blockSymm]
  congr 1
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, SignedPerm.smul_apply, Units.smul_def,
    Pi.smul_apply, smul_eq_mul]
  norm_num
  ring

/-! ### Blocks, block centres and distances -/

/-- The block of the reduction of an integer: `⌊(n mod s K) / s⌋ = ⌊n / s⌋ mod K`. -/
theorem _root_.ZMod.natCast_val_intCast_div {s K : ℕ} [NeZero s] [NeZero K] (n : ℤ) :
    ((((n : ZMod (s * K)).val / s : ℕ)) : ZMod K) = ((n / s : ℤ) : ZMod K) :=
  congrFun (EuclideanSpace.torusCoarse_intCast (ι := Unit) (L := s) (N' := K) fun _ ↦ n) ()

/-- **The block symmetries permute the blocks** ([RN1, §2.1]): for odd `s`, the block of
`blockSymm s r a • x` is `r k + a`, `k` the block of `x`. -/
theorem cubeIndex_blockSymm_smul {s K T : ℕ} [NeZero s] [NeZero K] (hs : Odd s)
    (hT : s * K = T) (r : SignedPerm ι) (a : ι → ℤ) (x : ι → ZMod T) :
    cubeIndex s K (blockSymm s r a • x) = blockSymm 1 r a • cubeIndex s K x := by
  subst hT
  ext i
  set v := (x (r.right⁻¹ i)).val with hv
  have hx : x (r.right⁻¹ i) = (v : ZMod (s * K)) := (ZMod.natCast_zmod_val _).symm
  have hs0 : (0 : ℤ) < s := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
  obtain ⟨z, hz⟩ := hs
  have hz2 : s / 2 = z := by omega
  have hdm : (s : ℤ) * ((v / s : ℕ) : ℤ) + ((v % s : ℕ) : ℤ) = v := by
    exact_mod_cast Nat.div_add_mod v s
  have hlt : ((v % s : ℕ) : ℤ) < s := by exact_mod_cast Nat.mod_lt v (NeZero.pos s)
  have h0 : (0 : ℤ) ≤ ((v % s : ℕ) : ℤ) := Nat.cast_nonneg _
  have hcast : (blockSymm s r a • x) i = (((r.left i : ℤ) * ((v : ℤ) - z) + z + s * a i : ℤ) :
      ZMod (s * K)) := by
    rw [blockSymm_smul_apply, hx, hz2]
    push_cast
    rfl
  simp only [cubeIndex, blockSymm_one_smul_apply, hcast, ZMod.natCast_val_intCast_div]
  have hs' : (s : ℤ) = 2 * z + 1 := by exact_mod_cast hz
  rcases Int.units_eq_one_or (r.left i) with h | h
  · rw [h, Units.val_one, one_mul, show (v : ℤ) - z + z + s * a i = v + a i * s by ring,
      Int.add_mul_ediv_right _ _ hs0.ne', ← Int.natCast_div, Int.cast_add, Int.cast_natCast,
      ← hv]
    push_cast
    ring
  · have hq : ((-1 : ℤ) * ((v : ℤ) - z) + z + s * a i) / s = a i - ((v / s : ℕ) : ℤ) := by
      refine ((Int.ediv_emod_unique (r := 2 * (z : ℤ) - ((v % s : ℕ) : ℤ)) hs0).2
        ⟨?_, ?_, ?_⟩).1
      · linear_combination (-1 : ℤ) * hdm
      · linarith
      · linarith
    rw [h, Units.val_neg, Units.val_one, hq, Int.cast_sub, Int.cast_natCast, ← hv]
    push_cast
    ring

/-- **The block symmetries of the blocks of side `L` of a torus of cubes** permute the blocks:
`torusCoarse` is `cubeIndex` on `(ℤ/L N')^ι` (`cubeIndex_blockSymm_smul`). -/
theorem torusCoarse_blockSymm_smul {L N' : ℕ} [NeZero L] [NeZero N'] (hL : Odd L)
    (r : SignedPerm ι) (a : ι → ℤ) (k : ι → ZMod (L * N')) :
    EuclideanSpace.torusCoarse L N' (blockSymm L r a • k) =
      blockSymm 1 r a • EuclideanSpace.torusCoarse L N' k :=
  cubeIndex_blockSymm_smul hL rfl r a k

/-- **The block symmetries move the block centres** ([RN1, §2.1]: the blocks of odd side are
centred): `blockSymm s r a` sends the centre of the block `c` to the centre of the block
`r c + a`. -/
theorem blockSymm_smul_torusBlockCenter {s K : ℕ} [NeZero K] (r : SignedPerm ι) (a : ι → ℤ)
    (c : ι → ZMod K) :
    blockSymm s r a • torusBlockCenter s K c = torusBlockCenter s K (blockSymm 1 r a • c) := by
  ext i
  set W : ℤ := (r.left i : ℤ) * ((c (r.right⁻¹ i)).val : ℤ) + a i with hW
  have hw : (blockSymm 1 r a • c) i = (W : ZMod K) := by
    rw [blockSymm_one_smul_apply, hW]
    push_cast [ZMod.natCast_zmod_val]
    ring
  have hval : (((W : ZMod K).val : ℕ) : ℤ) = W - K * (W / K) := by
    rw [ZMod.val_intCast, Int.emod_def]
  have hsK : ((s : ZMod (s * K)) * (K : ZMod (s * K))) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  rw [blockSymm_smul_apply]
  simp only [torusBlockCenter, hw]
  generalize s / 2 = z
  have hR : (((s * (W : ZMod K).val + z : ℕ)) : ZMod (s * K)) =
      (((s * (W - K * (W / K)) + z : ℤ)) : ZMod (s * K)) := by
    rw [← hval]
    push_cast
    rfl
  rw [hR]
  push_cast
  rw [hW]
  push_cast
  linear_combination ((W / K : ℤ) : ZMod (s * K)) * hsK

/-- **The lattice symmetries are isometries of the torus distance**:
`d(g x, g y) = d(x, y)` on `(ℤ/n)^ι`. -/
theorem torusSupDist_smul [Fintype ι] {n : ℕ} (g : AffineSignedPerm ι) (x y : ι → ZMod n) :
    ZMod.torusSupDist (g • x) (g • y) = ZMod.torusSupDist x y := by
  have hd : ∀ μ, ((g • x) μ - (g • y) μ).valMinAbs.natAbs =
      (x (g.right.right⁻¹ μ) - y (g.right.right⁻¹ μ)).valMinAbs.natAbs := by
    intro μ
    rw [smul_apply, smul_apply, add_sub_add_left_eq_sub, SignedPerm.smul_apply,
      SignedPerm.smul_apply, ← smul_sub]
    rcases Int.units_eq_one_or (g.right.left μ) with h | h
    · rw [h, one_smul]
    · rw [h, Units.neg_smul, one_smul, ZMod.natAbs_valMinAbs_neg]
  simp only [ZMod.torusSupDist, hd]
  refine le_antisymm (Finset.sup_le fun μ _ ↦ Finset.le_sup (f := fun μ ↦
    (x μ - y μ).valMinAbs.natAbs) (mem_univ _)) (Finset.sup_le fun μ _ ↦ ?_)
  have := Finset.le_sup
    (f := fun μ ↦ (x (g.right.right⁻¹ μ) - y (g.right.right⁻¹ μ)).valMinAbs.natAbs)
    (mem_univ (g.right.right μ))
  simpa using this

/-- **`blockSymm 1 1 a` is the translation by `a`**: `x ↦ x + a`. -/
theorem blockSymm_one_one_smul {ι R : Type*} [Ring R] (a : ι → ℤ)
    (x : ι → R) : blockSymm 1 1 a • x = x + fun i ↦ (a i : R) := by
  funext i
  rw [blockSymm_smul_apply]
  simp

section Composite

variable {ι R : Type*} [DecidableEq ι] [Ring R]

omit [DecidableEq ι] in
/-- **A block symmetry is a conjugated step symmetry**: with `g = blockSymm 1 1 ⌊s/2⌋`
(`x ↦ x + ⌊s/2⌋`), `blockSymm s r a * g = g * blockSymm 1 r (s a)`, i.e. the carrier's
`blockSymm s r a` on cornered blocks is `g (x ↦ r x + s a) g⁻¹`, FBM1's step symmetry `(r, s a)`
of the centred blocks moved by `g`. -/
theorem blockSymm_mul_blockSymm_one_one_half (s : ℕ) (r : SignedPerm ι) (a : ι → ℤ) :
    blockSymm s r a * blockSymm 1 1 (fun _ ↦ ((s / 2 : ℕ) : ℤ)) =
      blockSymm 1 1 (fun _ ↦ ((s / 2 : ℕ) : ℤ)) * blockSymm 1 r ((s : ℤ) • a) := by
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) (by simp)
  change translationPart (blockSymm s r a * _) =
    translationPart (_ * blockSymm 1 r ((s : ℤ) • a))
  rw [translationPart_mul, translationPart_mul]
  simp only [translationPart, blockSymm, toAdd_ofAdd, one_smul, Nat.reduceDiv, Nat.cast_zero,
    ← Pi.zero_def, smul_zero, sub_zero, Nat.cast_one, zero_add]
  abel

end Composite

end AffineSignedPerm

end
