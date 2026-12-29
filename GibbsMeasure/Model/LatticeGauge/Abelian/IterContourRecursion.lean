/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.IterTransfer

/-!
# The contour potential of `k + 1` double-contour averages, coarsest step last

The contour potential `iterContourPotential L N (k + 1)` of the `k + 1` double-contour averages
(T. Bałaban, CMP 109 (1987), (0.4), iterated) is defined finest step first: the contour potential
of the finest step read at the iterated centres, plus the potential of the coarser `k` steps
applied to the straight-line average of the finest step. Through `towerSize_succ'`
(`towerSize L N (k + 1) = towerSize L (L N) k`) the same tower is the tower of `k` steps above
`(ℤ/LN)^ι` followed by one step to `(ℤ/N)^ι`, and the potential splits with the coarsest step last:

  `P_{k+1} A (z) = P_1 (Q_k A) (z) + P_k^{(LN)} A (c z)`,

`Q_k` the `k` straight-line averages above `(ℤ/LN)^ι`, `P_1 = contourPotential L N` and `c` the
block centre of one step (`iterContourPotential_succ_eq`, `iterContourPotentialₗ_succ_eq`).

* `contourPotential_linkTransport`, `siteCast_torusBlockCenter`: relabelling the side of the torus
  commutes with the contour potential and the block centre.
* `siteCast_iterCentre_succ`: the iterated centre of `k + 1` levels is the iterated centre of `k`
  levels above `(ℤ/LN)^ι` of the one-step centre.
* `contourPotential_congr_of_block`: the contour potential at the block `z` reads only the links
  with both ends in `z`.
* `iterContourPotential_succ_apply_eq_of_block` (**consistency on one block**): if `Q_k A`
  vanishes on the links inside the block `z`, then `P_{k+1} A (z) = P_k^{(LN)} A (c z)`: the
  potential of `k + 1` steps at `z` and that of `k` steps at the central sub-block of `z` agree.
* `contourPotential_gradient`: `P_1 (∇χ) = Q χ - χ ∘ c`, `Q` the scalar block average.
* `iterContourPotential_succ_eq_witness`, `iterContourPotential_succ_apply_eq_of_block_witness`:
  at `k = 1`, `L ≥ 2`, `d ≥ 1`, gradients of indicators of block centres for which both terms of
  the recursion, and both sides of the consistency (with its hypothesis at every block), are
  `L^{-d} - 1 ≠ 0`.
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Relabelling the side of the torus -/

section Relabel

variable {L : ℕ}

/-- **Relabelling the side of the torus commutes with the contour potential.** -/
theorem contourPotential_linkTransport {M M' : ℕ} (h : M = M')
    (A : LatticeLink (ι → ZMod (L * M)) ι → ℝ) :
    contourPotential L M' (linkTransport (congrArg (L * ·) h) A) =
      siteTransport h (contourPotential L M A) := by
  subst h
  rfl

/-- info:
'LatticeGauge.Abelian.contourPotential_linkTransport'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contourPotential_linkTransport

omit [Fintype ι] [LinearOrder ι] in
/-- **Relabelling the side of the torus commutes with the block centre.** -/
theorem siteCast_torusBlockCenter {M M' : ℕ} (h : M = M') (x : ι → ZMod M) :
    siteCast (congrArg (L * ·) h) (torusBlockCenter L M x) =
      torusBlockCenter L M' (siteCast h x) := by
  subst h
  rw [siteCast_rfl, siteCast_rfl]

/-- info:
'LatticeGauge.Abelian.siteCast_torusBlockCenter'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms siteCast_torusBlockCenter

variable {N : ℕ}

omit [Fintype ι] [LinearOrder ι] in
/-- **The iterated centre of `k + 1` levels is the iterated centre of `k` levels above
`(ℤ/LN)^ι` of the one-step centre**, read through `towerSize_succ'`. -/
theorem siteCast_iterCentre_succ (k : ℕ) (z : ι → ZMod N) :
    siteCast (towerSize_succ' (L := L) (N := N) k) (iterCentre L N (k + 1) z) =
      iterCentre L (L * N) k (torusBlockCenter L N z) := by
  induction k with
  | zero => exact siteCast_rfl _
  | succ k ih => exact (siteCast_torusBlockCenter (towerSize_succ' k) _).trans (congrArg _ ih)

/-- info:
'LatticeGauge.Abelian.siteCast_iterCentre_succ'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms siteCast_iterCentre_succ

/-- **The finest contour potential at the iterated centre, read through `towerSize_succ'`.** -/
theorem contourPotential_iterCentre_succ (k : ℕ)
    (A : LatticeLink (ι → ZMod (towerSize L N (k + 1 + 1))) ι → ℝ) (z : ι → ZMod N) :
    contourPotential L (towerSize L N (k + 1)) A (iterCentre L N (k + 1) z) =
      contourPotential L (towerSize L (L * N) k) (linkTransport (towerSize_succ' (k + 1)) A)
        (iterCentre L (L * N) k (torusBlockCenter L N z)) :=
  ((siteTransport_apply_siteCast (towerSize_succ' k) _ _).symm.trans
    (congrArg _ (siteCast_iterCentre_succ k z))).trans
    (congrFun (contourPotential_linkTransport (L := L) (towerSize_succ' k) A) _).symm

/-- info:
'LatticeGauge.Abelian.contourPotential_iterCentre_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contourPotential_iterCentre_succ

end Relabel

/-! ### The coarsest step last -/

section Recursion

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The contour potential of `k + 1` double-contour averages, coarsest step last**:
`P_{k+1} A = P_1 (Q_k A) + P_k^{(LN)} A ∘ c`, `Q_k` the `k` straight-line averages above
`(ℤ/LN)^ι`, `P_1 = contourPotential L N`, `c` the block centre of one step, read through
`towerSize_succ'`. -/
theorem iterContourPotential_succ_eq (k : ℕ)
    (A : LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → ℝ) :
    iterContourPotential L N (k + 1) A =
      contourPotential L N (iterLineAverage L (L * N) k (linkTransport (towerSize_succ' k) A)) +
        iterContourPotential L (L * N) k (linkTransport (towerSize_succ' k) A) ∘
          torusBlockCenter L N := by
  induction k with
  | zero =>
    funext z
    exact (zero_add _).trans (add_zero _).symm
  | succ k ih =>
    funext z
    have hQ : linkTransport (towerSize_succ' (L := L) (N := N) k)
          (torusLineAverage L (towerSize L N (k + 1)) A) =
        torusLineAverage L (towerSize L (L * N) k)
          (linkTransport (towerSize_succ' (L := L) (N := N) (k + 1)) A) :=
      (torusLineAverage_linkTransport (towerSize_succ' k) A).symm
    have h1 := congrFun (ih (torusLineAverage L (towerSize L N (k + 1)) A)) z
    rw [hQ] at h1
    have h2 := contourPotential_iterCentre_succ k A z
    change iterContourPotential L N (k + 1) (torusLineAverage L (towerSize L N (k + 1)) A) z +
        contourPotential L (towerSize L N (k + 1)) A (iterCentre L N (k + 1) z) =
      contourPotential L N (iterLineAverage L (L * N) k (torusLineAverage L (towerSize L (L * N) k)
          (linkTransport (towerSize_succ' (L := L) (N := N) (k + 1)) A))) z +
        (iterContourPotential L (L * N) k (torusLineAverage L (towerSize L (L * N) k)
            (linkTransport (towerSize_succ' (L := L) (N := N) (k + 1)) A))
            (torusBlockCenter L N z) +
          contourPotential L (towerSize L (L * N) k)
            (linkTransport (towerSize_succ' (L := L) (N := N) (k + 1)) A)
            (iterCentre L (L * N) k (torusBlockCenter L N z)))
    rw [h1, h2, Pi.add_apply, Function.comp_apply, add_assoc]

/-- info:
'LatticeGauge.Abelian.iterContourPotential_succ_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iterContourPotential_succ_eq

/-- **The contour potential of `k + 1` steps as a linear map, coarsest step last**:
`P_{k+1} = (P_1 Q_k + c^* P_k^{(LN)}) T`, `T` the relabelling `towerSize_succ'`. -/
theorem iterContourPotentialₗ_succ_eq (k : ℕ) :
    iterContourPotentialₗ (ι := ι) L N (k + 1) =
      ((contourPotentialₗ L N).comp (iterLineAverage L (L * N) k) +
          (LinearMap.funLeft ℝ ℝ (torusBlockCenter L N)).comp
            (iterContourPotentialₗ L (L * N) k)).comp
        (linkTransport (towerSize_succ' (L := L) (N := N) k)).toLinearMap := by
  refine LinearMap.ext fun A ↦ ?_
  refine (iterContourPotentialₗ_apply (k + 1) A).trans
    ((iterContourPotential_succ_eq k A).trans ?_)
  rw [← iterContourPotentialₗ_apply]
  rfl

/-- info:
'LatticeGauge.Abelian.iterContourPotentialₗ_succ_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iterContourPotentialₗ_succ_eq

end Recursion

/-! ### Consistency on one block -/

section Block

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The contour potential at a block reads only the links inside the block**: two fields that
agree on the links with both ends in the block `z` have the same contour potential at `z`. -/
theorem contourPotential_congr_of_block {A B : LatticeLink (ι → ZMod (L * N)) ι → ℝ}
    (z : ι → ZMod N)
    (h : ∀ l : LatticeLink (ι → ZMod (L * N)) ι, torusBlockIndex L N l.site = z →
      torusBlockIndex L N (l.site + Pi.single l.dir 1) = z → A l = B l) :
    contourPotential L N A z = contourPotential L N B z := by
  rw [contourPotential, contourPotential]
  refine sum_congr rfl fun m hm ↦ ?_
  congr 1
  refine sum_congr rfl fun Γ hΓ ↦ ?_
  congr 1
  obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 hΓ
  refine pathSum_congr fun l hl ↦ ?_
  have hb := LatticeGauge.torusBlockIndex_of_mem_pathLinks_axialWord ho z
    (mem_blockOffsets.1 hm) hl
  exact h l hb.1 hb.2

/-- info:
'LatticeGauge.Abelian.contourPotential_congr_of_block'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contourPotential_congr_of_block

/-- **Consistency on one block**: if the `k` straight-line averages above `(ℤ/LN)^ι` vanish on
the links inside the block `z`, the contour potential of `k + 1` steps at `z` is the contour
potential of `k` steps above `(ℤ/LN)^ι` at the centre of `z` (read through `towerSize_succ'`). -/
theorem iterContourPotential_succ_apply_eq_of_block (k : ℕ)
    (A : LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → ℝ) (z : ι → ZMod N)
    (hA : ∀ l : LatticeLink (ι → ZMod (L * N)) ι, torusBlockIndex L N l.site = z →
      torusBlockIndex L N (l.site + Pi.single l.dir 1) = z →
        iterLineAverage L (L * N) k (linkTransport (towerSize_succ' k) A) l = 0) :
    iterContourPotential L N (k + 1) A z =
      iterContourPotential L (L * N) k (linkTransport (towerSize_succ' k) A)
        (torusBlockCenter L N z) := by
  have h0 : contourPotential L N
      (iterLineAverage L (L * N) k (linkTransport (towerSize_succ' k) A)) z = 0 :=
    (contourPotential_congr_of_block (B := 0) z hA).trans
      (congrFun (map_zero (contourPotentialₗ (ι := ι) L N)) z)
  rw [iterContourPotential_succ_eq k A, Pi.add_apply, h0, zero_add, Function.comp_apply]

/-- info:
'LatticeGauge.Abelian.iterContourPotential_succ_apply_eq_of_block'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iterContourPotential_succ_apply_eq_of_block

end Block

/-! ### Gradients and witnesses -/

section Gradient

variable {L N : ℕ} [NeZero L] [NeZero N]

omit [NeZero N] in
/-- **The contour potential of a gradient** is the block average minus the value at the centre:
`P (∇χ) = Q χ - χ ∘ c`, `Q` the scalar block average. -/
theorem contourPotential_gradient (χ : (ι → ZMod (L * N)) → ℝ) :
    contourPotential L N (gradient (Pi.single · 1) χ) =
      torusSiteAverage L N χ - χ ∘ torusBlockCenter L N := by
  funext z
  have hP (m : ι → ℤ) : ∑ Γ ∈ contourFamily m, ((#(contourFamily m) : ℝ))⁻¹ *
      pathSum (Pi.single · 1) (gradient (Pi.single · 1) χ) (torusBlockCenter L N z) Γ =
      χ (torusBlockCenter L N z + fun ν ↦ (m ν : ZMod (L * N))) - χ (torusBlockCenter L N z) := by
    have hpos : (0 : ℝ) < #(contourFamily m : Finset (List (ι × Bool))) := by
      exact_mod_cast card_contourFamily_pos m
    rw [sum_congr rfl fun Γ hΓ ↦ by
        rw [pathSum_gradient, pathEnd_of_mem_contourFamily hΓ, sum_zsmul_single_one],
      sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  rw [contourPotential, sum_congr rfl fun m _ ↦ by rw [hP m], Pi.sub_apply, torusSiteAverage_apply,
    Function.comp_apply]
  simp only [sum_zsmul_single_one, mul_sub, sum_sub_distrib, sum_blockOffsets_inv_pow]

/-- info:
'LatticeGauge.Abelian.contourPotential_gradient'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contourPotential_gradient

/-- **The block average of the indicator of the block centres** is `L^{-d}`. -/
theorem torusSiteAverage_centreIndicator :
    torusSiteAverage (ι := ι) L N (fun x ↦ if torusBlockOffset L N x = 0 then (1 : ℝ) else 0) =
      fun _ ↦ ((L : ℝ) ^ Fintype.card ι)⁻¹ := by
  funext z
  rw [torusSiteAverage_apply]
  have h (m : ι → ℤ) (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
      ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        (if torusBlockOffset L N (torusBlockCenter L N z + ∑ ν, m ν • Pi.single ν 1) = 0
          then (1 : ℝ) else 0) = if m = 0 then ((L : ℝ) ^ Fintype.card ι)⁻¹ else 0 := by
    rw [sum_zsmul_single_one,
      (torusBlockIndex_torusBlockOffset_torusBlockCenter_add z (mem_blockOffsets.1 hm)).2]
    split_ifs <;> simp
  have h0 : (0 : ι → ℤ) ∈ (blockOffsets L : Finset (ι → ℤ)) := mem_blockOffsets.2 fun μ ↦ by
    have hL := NeZero.pos L
    simp only [Pi.zero_apply]
    constructor <;> omega
  rw [sum_congr rfl h]
  simp [h0]

/-- info:
'LatticeGauge.Abelian.torusSiteAverage_centreIndicator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms torusSiteAverage_centreIndicator

omit [LinearOrder ι] [NeZero L] in
/-- `L^{-d} - 1 ≠ 0` for `L ≥ 2` and `d ≥ 1`. -/
theorem inv_pow_card_sub_one_ne_zero [Nonempty ι] (hL : 2 ≤ L) :
    ((L : ℝ) ^ Fintype.card ι)⁻¹ - 1 ≠ 0 := by
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have h2 : (2 : ℝ) ≤ (L : ℝ) ^ Fintype.card ι :=
    hL'.trans ((pow_one (L : ℝ)).symm.le.trans (pow_le_pow_right₀ (by linarith) hd))
  exact sub_ne_zero.2 (inv_lt_one_of_one_lt₀ (by linarith)).ne

/-- info:
'LatticeGauge.Abelian.inv_pow_card_sub_one_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inv_pow_card_sub_one_ne_zero

/-- **Witness of the coarsest-last recursion at a non-degenerate field** (`k = 1`, `L ≥ 2`,
`d ≥ 1`): for `A = ∇(ψ₁ + ψ₀ ∘ ⌊·⌋)`, `ψ₁`, `ψ₀` the indicators of the block centres of
`(ℤ/L²N)^ι` over `(ℤ/LN)^ι` and of `(ℤ/LN)^ι` over `(ℤ/N)^ι`, both terms of
`iterContourPotential_succ_eq` at every block `z` are `L^{-d} - 1 ≠ 0`. -/
theorem iterContourPotential_succ_eq_witness [Nonempty ι] (hL : 2 ≤ L) (z : ι → ZMod N)
    (A : LatticeLink (ι → ZMod (L * (L * N))) ι → ℝ)
    (hA : A = gradient (Pi.single · 1)
      ((fun x : ι → ZMod (L * (L * N)) ↦
        if torusBlockOffset L (L * N) x = 0 then (1 : ℝ) else 0) +
        (fun y : ι → ZMod (L * N) ↦ if torusBlockOffset L N y = 0 then (1 : ℝ) else 0) ∘
          torusBlockIndex L (L * N))) :
    contourPotential L N
        (iterLineAverage L (L * N) 1 (linkTransport (towerSize_succ' (L := L) (N := N) 1) A)) z =
        ((L : ℝ) ^ Fintype.card ι)⁻¹ - 1 ∧
      iterContourPotential L (L * N) 1 (linkTransport (towerSize_succ' (L := L) (N := N) 1) A)
        (torusBlockCenter L N z) = ((L : ℝ) ^ Fintype.card ι)⁻¹ - 1 ∧
      ((L : ℝ) ^ Fintype.card ι)⁻¹ - 1 ≠ 0 := by
  have hS : torusSiteAverage L (L * N)
      ((fun x : ι → ZMod (L * (L * N)) ↦
        if torusBlockOffset L (L * N) x = 0 then (1 : ℝ) else 0) +
        (fun y : ι → ZMod (L * N) ↦ if torusBlockOffset L N y = 0 then (1 : ℝ) else 0) ∘
          torusBlockIndex L (L * N)) =
      (fun _ ↦ ((L : ℝ) ^ Fintype.card ι)⁻¹) +
        fun y : ι → ZMod (L * N) ↦ if torusBlockOffset L N y = 0 then (1 : ℝ) else 0 := by
    rw [map_add, torusSiteAverage_comp_torusBlockIndex, torusSiteAverage_centreIndicator]
  have hc : gradient (X := ι → ZMod (L * N)) (ι := ι) (Pi.single · 1)
      (fun _ ↦ ((L : ℝ) ^ Fintype.card ι)⁻¹) = 0 := by
    funext l
    rw [gradient_apply]
    exact sub_self _
  have h1 : iterLineAverage L (L * N) 1 (linkTransport (towerSize_succ' (L := L) (N := N) 1) A) =
      gradient (Pi.single · 1)
        (fun y : ι → ZMod (L * N) ↦ if torusBlockOffset L N y = 0 then (1 : ℝ) else 0) := by
    change torusLineAverage L (L * N) A = _
    rw [hA, torusLineAverage_gradient, hS, map_add, hc, zero_add]
  refine ⟨?_, ?_, inv_pow_card_sub_one_ne_zero hL⟩
  · rw [h1, contourPotential_gradient, Pi.sub_apply, torusSiteAverage_centreIndicator,
      Function.comp_apply]
    simp only [torusBlockOffset_torusBlockCenter, ite_true]
  · change (0 : ℝ) + contourPotential L (L * N) A (torusBlockCenter L N z) = _
    rw [zero_add, hA, contourPotential_gradient, Pi.sub_apply, hS, Function.comp_apply]
    simp only [Pi.add_apply, Function.comp_apply, torusBlockOffset_torusBlockCenter,
      torusBlockIndex_torusBlockCenter, ite_true]
    ring

/-- info:
'LatticeGauge.Abelian.iterContourPotential_succ_eq_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iterContourPotential_succ_eq_witness

/-- **Witness of the consistency on one block at a non-degenerate field** (`k = 1`, `L ≥ 2`,
`d ≥ 1`): for `A = ∇ψ₁`, `ψ₁` the indicator of the block centres of `(ℤ/L²N)^ι` over
`(ℤ/LN)^ι`, the straight-line average vanishes on every link (the hypothesis of
`iterContourPotential_succ_apply_eq_of_block` at every block) and both sides of the consistency at
every block `z` are `L^{-d} - 1 ≠ 0`. -/
theorem iterContourPotential_succ_apply_eq_of_block_witness [Nonempty ι] (hL : 2 ≤ L)
    (z : ι → ZMod N) (A : LatticeLink (ι → ZMod (L * (L * N))) ι → ℝ)
    (hA : A = gradient (Pi.single · 1)
      (fun x : ι → ZMod (L * (L * N)) ↦
        if torusBlockOffset L (L * N) x = 0 then (1 : ℝ) else 0)) :
    (∀ l, iterLineAverage L (L * N) 1
        (linkTransport (towerSize_succ' (L := L) (N := N) 1) A) l = 0) ∧
      iterContourPotential L N (1 + 1) A z = ((L : ℝ) ^ Fintype.card ι)⁻¹ - 1 ∧
      iterContourPotential L (L * N) 1 (linkTransport (towerSize_succ' (L := L) (N := N) 1) A)
        (torusBlockCenter L N z) = ((L : ℝ) ^ Fintype.card ι)⁻¹ - 1 ∧
      ((L : ℝ) ^ Fintype.card ι)⁻¹ - 1 ≠ 0 := by
  have h1 : ∀ l, iterLineAverage L (L * N) 1
      (linkTransport (towerSize_succ' (L := L) (N := N) 1) A) l = 0 := fun l ↦ by
    change torusLineAverage L (L * N) A l = 0
    rw [hA, torusLineAverage_gradient, torusSiteAverage_centreIndicator, gradient_apply]
    exact sub_self _
  have h3 : iterContourPotential L (L * N) 1
      (linkTransport (towerSize_succ' (L := L) (N := N) 1) A) (torusBlockCenter L N z) =
      ((L : ℝ) ^ Fintype.card ι)⁻¹ - 1 := by
    change (0 : ℝ) + contourPotential L (L * N) A (torusBlockCenter L N z) = _
    rw [zero_add, hA, contourPotential_gradient, Pi.sub_apply, torusSiteAverage_centreIndicator,
      Function.comp_apply]
    simp only [torusBlockOffset_torusBlockCenter, ite_true]
  exact ⟨h1, (iterContourPotential_succ_apply_eq_of_block 1 A z fun l _ _ ↦ h1 l).trans h3, h3,
    inv_pow_card_sub_one_ne_zero hL⟩

/-- info:
'LatticeGauge.Abelian.iterContourPotential_succ_apply_eq_of_block_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iterContourPotential_succ_apply_eq_of_block_witness

end Gradient

end LatticeGauge.Abelian
