/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CoarsePlaquette
public import GibbsMeasure.Model.LatticeGauge.AxialGauge

/-!
# The nonlinear axial-gauge estimate

On the torus `(ℤ/LN)^ι`, `d = |ι|`, let a unitary gauge field `U` be in the block axial gauge of
an ordering `o` of the directions: the transport along the axial contour from the centre of each
block to each of its sites is `1`. If every plaquette holonomy is within `δ` of `1` and every
coarse link of the double-contour average (0.4) is within `a` of `1`, then every link is within
`a + (π / 2 + 2) ((d + 1) L)² δ` of `1` (`norm_sub_one_le_of_torusAxial`). Small plaquettes and
a small coarse field force a field in the axial gauge near the flat field `1`.

**Proof.** A link `⟨x, μ⟩` inside a block closes, with the axial contours to its ends, a loop whose
transport is the link variable or its inverse; the two contours differ by a rearrangement of
at most `(d + 1) L` steps (`axialWord_perm_replicate_append`), so by the discrete Stokes bound
(`norm_pathHolonomy_sub_le_of_perm`) the link is within `((d + 1) L)² δ` of `1`
(`norm_sub_one_le_of_torusAxial_of_lt`). A link leaving a block across its face along `μ`
compares, after cancelling the backtracking steps (`pathHolonomy_replicate_append_replicate_not`),
with the straight transport `U(c)` of `L` steps along `μ` between the two block centres, within
`2 ((d + 1) L)² δ` (`norm_sub_pathHolonomy_replicate_le_of_torusAxial`). The coarse link is
`exp (i Y) U(c)` with `‖Y‖ ≤ π / 2 ((d + 1) L)² δ` (`norm_blockAverageGenerator_le`), so `U(c)` is
within `a + π / 2 ((d + 1) L)² δ` of `1`.

The block axial gauge holds for the fields whose axial tree links are `1`
(`pathHolonomy_torusAxial_eq_one`); conversely it forces them to be `1`
(`eq_one_of_torusAxialLink`). Every field is gauge equivalent to one in the block axial gauge
by a transformation equal to `1` at the block centres (`exists_torusBlockAxialGauge`).

This is the gauge-fixing estimate behind T. Bałaban, CMP 102 (1985), Theorem 1 (regular
configurations near a flat field) and CMP 109 (1987), (1.12) (`|A| ≤ O(1) L α₀` in a gauge on
cubes); the constant is ours.
-/

@[expose] public section

open Real

namespace LatticeGauge

variable {ι A : Type*}

/-! ### Axial words -/

section Word

variable [DecidableEq ι]

/-- An axial word is a rearrangement of its steps along `μ` followed by the axial word of the
other directions. -/
theorem axialWord_perm_replicate_append {o : List ι} (ho : o.Nodup) {μ : ι} (hμ : μ ∈ o)
    (n : ι → ℤ) :
    (axialWord o n).Perm
      (List.replicate (n μ).natAbs (μ, decide (0 ≤ n μ)) ++ axialWord (o.erase μ) n) := by
  obtain ⟨o₁, o₂, rfl⟩ := List.append_of_mem hμ
  have h₁ : μ ∉ o₁ := fun h ↦
    (List.nodup_cons.1 (List.nodup_middle.1 ho)).1 (List.mem_append_left _ h)
  rw [List.erase_append_right _ h₁, List.erase_cons_head, axialWord_append, axialWord_append]
  have hc : axialWord (μ :: o₂) n =
      List.replicate (n μ).natAbs (μ, decide (0 ≤ n μ)) ++ axialWord o₂ n := by
    simp [axialWord]
  rw [hc, ← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right _

/-- The axial word of the directions other than `μ` does not see the coordinate `μ`. -/
theorem axialWord_erase_congr {o : List ι} (ho : o.Nodup) {μ : ι} {n n' : ι → ℤ}
    (h : ∀ ν, ν ≠ μ → n ν = n' ν) : axialWord (o.erase μ) n = axialWord (o.erase μ) n' :=
  axialWord_congr fun ν hν ↦ h ν (ho.mem_erase_iff.1 hν).1

omit [DecidableEq ι] in
/-- An axial word of an ordering of all the directions with coordinates at most `L` has at most
`d L` steps. -/
theorem length_axialWord_le [Fintype ι] {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {L : ℕ} {n : ι → ℤ} (hn : ∀ ν, (n ν).natAbs ≤ L) :
    (axialWord o n).length ≤ Fintype.card ι * L := by
  classical
  have hlen : o.length = Fintype.card ι := by
    rw [← List.toFinset_card_of_nodup ho]
    congr
    ext ν
    simp [ho' ν]
  rw [length_axialWord, ← hlen]
  have h := List.sum_le_length_nsmul (o.map fun μ ↦ (n μ).natAbs) L (by simp [hn])
  simpa using h

end Word

/-! ### Neighbours in the block chart -/

section Chart

variable [Fintype ι] [DecidableEq ι] {L N : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem offset_add_single (n : ι → ℤ) (μ : ι) :
    (fun ν ↦ ((n + Pi.single μ 1 : ι → ℤ) ν : ZMod (L * N))) =
      (fun ν ↦ (n ν : ZMod (L * N))) + Pi.single μ 1 := by
  ext ν
  by_cases h : ν = μ
  · subst h
    simp
  · simp [h]

omit [Fintype ι] in
/-- A neighbour inside the block: one step along `μ` from `x` stays in its block when the offset
of `x` along `μ` is below the last layer. -/
theorem torusBlock_add_single_of_lt (x : ι → ZMod (L * N)) (μ : ι)
    (hx : torusBlockOffset L N x μ + 1 < L - (L / 2 : ℕ)) :
    torusBlockIndex L N (x + Pi.single μ 1) = torusBlockIndex L N x ∧
      torusBlockOffset L N (x + Pi.single μ 1) = torusBlockOffset L N x + Pi.single μ 1 := by
  have hx₀ := torusBlockCenter_torusBlockIndex_add_torusBlockOffset x
  have he : x + Pi.single μ 1 = torusBlockCenter L N (torusBlockIndex L N x) +
      fun ν ↦ ((torusBlockOffset L N x + Pi.single μ 1 : ι → ℤ) ν : ZMod (L * N)) := by
    rw [offset_add_single, ← add_assoc, hx₀]
  rw [he]
  refine torusBlockIndex_torusBlockOffset_torusBlockCenter_add _ fun ν ↦ ?_
  obtain ⟨h₀, h₁⟩ := torusBlockOffset_mem_box (L := L) (N := N) x ν
  by_cases h : ν = μ
  · subst h
    simp only [Pi.add_apply, Pi.single_eq_same]
    omega
  · simp only [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
    exact ⟨h₀, h₁⟩

omit [Fintype ι] in
/-- A neighbour across the face: one step along `μ` from the last layer of a block enters the
next block along `μ`, at the first layer. -/
theorem torusBlock_add_single_of_eq (x : ι → ZMod (L * N)) (μ : ι)
    (hx : torusBlockOffset L N x μ + 1 = L - (L / 2 : ℕ)) :
    torusBlockIndex L N (x + Pi.single μ 1) = torusBlockIndex L N x + Pi.single μ 1 ∧
      torusBlockOffset L N (x + Pi.single μ 1) =
        torusBlockOffset L N x + Pi.single μ 1 - (L : ℤ) • Pi.single μ 1 := by
  have hx₀ := torusBlockCenter_torusBlockIndex_add_torusBlockOffset x
  have hc := torusBlockCenter_add_single (L := L) (N := N) (torusBlockIndex L N x) μ
  have he : x + Pi.single μ 1 = torusBlockCenter L N (torusBlockIndex L N x + Pi.single μ 1) +
      fun ν ↦ ((torusBlockOffset L N x + Pi.single μ 1 - (L : ℤ) • Pi.single μ 1 : ι → ℤ) ν :
        ZMod (L * N)) := by
    rw [hc]
    conv_lhs => rw [← hx₀]
    ext ν
    by_cases h : ν = μ
    · subst h
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one, Int.cast_sub, Int.cast_add, Int.cast_one, nsmul_eq_mul, Pi.mul_apply,
        Pi.natCast_apply]
      rw [Int.cast_natCast]
      ring
    · simp [Pi.single_apply, h]
  rw [he]
  refine torusBlockIndex_torusBlockOffset_torusBlockCenter_add _ fun ν ↦ ?_
  obtain ⟨h₀, h₁⟩ := torusBlockOffset_mem_box (L := L) (N := N) x ν
  have hL := NeZero.pos L
  have hL2 : (L / 2 : ℕ) < L := Nat.div_lt_self hL one_lt_two
  by_cases h : ν = μ
  · subst h
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one]
    omega
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne h, add_zero,
      smul_zero, sub_zero]
    exact ⟨h₀, h₁⟩

end Chart

/-! ### Links of a field in the block axial gauge -/

section Field

variable [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N : ℕ} [NeZero L] [NeZero N]
  {o : List ι} {U : LatticeLink (ι → ZMod (L * N)) ι → unitary A} {δ : ℝ}

omit [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [NeZero N] in
theorem natAbs_torusBlockOffset_le (x : ι → ZMod (L * N)) (ν : ι) :
    (torusBlockOffset L N x ν).natAbs ≤ L := by
  obtain ⟨h₀, h₁⟩ := torusBlockOffset_mem_box (L := L) (N := N) x ν
  omega

/-- **Links inside a block are close to `1`**: in the block axial gauge, with plaquette
holonomies within `δ` of `1`, a link `⟨x, μ⟩` inside the block of `x` is within
`((d + 1) L)² δ` of `1`. -/
theorem norm_sub_one_le_of_torusAxial_of_lt (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hU : ∀ x, pathHolonomy (Pi.single · 1) U (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)) = 1)
    (hp : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    (hδ : 0 ≤ δ) (x : ι → ZMod (L * N)) (μ : ι)
    (hx : torusBlockOffset L N x μ + 1 < L - (L / 2 : ℕ)) :
    ‖((U ⟨x, μ⟩ : unitary A) : A) - 1‖ ≤ (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ := by
  set n := torusBlockOffset L N x with hn
  set y := torusBlockCenter L N (torusBlockIndex L N x) with hy
  obtain ⟨hz', hn'⟩ := torusBlock_add_single_of_lt x μ hx
  have h₀ : pathHolonomy (Pi.single · 1) U y (axialWord o n) = 1 := hU x
  have h₁ : pathHolonomy (Pi.single · 1) U y (axialWord o (n + Pi.single μ 1)) = 1 := by
    have h := hU (x + Pi.single μ 1)
    rwa [hz', hn'] at h
  have hend : pathEnd (Pi.single · 1) y (axialWord o n) = x := by
    rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
    exact torusBlockCenter_torusBlockIndex_add_torusBlockOffset x
  have hW : axialWord (o.erase μ) (n + Pi.single μ 1) = axialWord (o.erase μ) n :=
    axialWord_erase_congr ho fun ν hν ↦ by simp [hν]
  have hlen : (axialWord o n).length ≤ Fintype.card ι * L :=
    length_axialWord_le ho ho' fun ν ↦ natAbs_torusBlockOffset_le x ν
  have hK : (((axialWord o n).length + 1 : ℕ) : ℝ) ^ 2 * δ ≤
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ := by
    have hL := NeZero.pos L
    gcongr
    exact_mod_cast (by nlinarith : (axialWord o n).length + 1 ≤ (Fintype.card ι + 1) * L)
  have hpm := axialWord_perm_replicate_append ho (ho' μ) n
  have hpm' := axialWord_perm_replicate_append ho (ho' μ) (n + Pi.single μ 1)
  rw [hW] at hpm'
  have hμ : (n + Pi.single μ 1 : ι → ℤ) μ = n μ + 1 := by simp
  rw [hμ] at hpm'
  rcases le_or_gt 0 (n μ) with hnμ | hnμ
  · have hperm : (axialWord o n ++ [(μ, true)]).Perm (axialWord o (n + Pi.single μ 1)) := by
      refine (hpm.append_right _).trans (List.Perm.trans ?_ hpm'.symm)
      have hd : decide (0 ≤ n μ + 1) = true := by simp; omega
      have hd' : decide (0 ≤ n μ) = true := by simpa using hnμ
      have ha : (n μ + 1).natAbs = (n μ).natAbs + 1 := by omega
      rw [hd, hd', ha, List.replicate_succ', List.append_assoc, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    have h := norm_pathHolonomy_sub_le_of_perm hp hδ hperm y
    rw [pathHolonomy_append, h₀, one_mul, hend, pathHolonomy_singleton, h₁] at h
    simp only [stepTransport, ite_true, List.length_append, List.length_singleton] at h
    exact h.trans hK
  · have hperm : (axialWord o (n + Pi.single μ 1) ++ [(μ, false)]).Perm (axialWord o n) := by
      refine (hpm'.append_right _).trans (List.Perm.trans ?_ hpm.symm)
      have hr : List.replicate (n μ + 1).natAbs (μ, decide (0 ≤ n μ + 1)) =
          List.replicate ((n μ).natAbs - 1) (μ, false) := by
        rcases eq_or_lt_of_le (show n μ + 1 ≤ 0 by omega) with h | h
        · rw [h, show (n μ).natAbs - 1 = 0 by omega]
          rfl
        · have hd : decide (0 ≤ n μ + 1) = false := by simp; omega
          rw [hd, show (n μ + 1).natAbs = (n μ).natAbs - 1 by omega]
      have hd' : decide (0 ≤ n μ) = false := by simp; omega
      have ha : (n μ).natAbs = (n μ).natAbs - 1 + 1 := by omega
      rw [hr, hd', ha, List.replicate_succ', List.append_assoc, List.append_assoc,
        Nat.add_sub_cancel]
      exact List.Perm.append_left _ List.perm_append_comm
    have hend' : pathEnd (Pi.single · 1) y (axialWord o (n + Pi.single μ 1)) =
        x + Pi.single μ 1 := by
      rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
      have h := torusBlockCenter_torusBlockIndex_add_torusBlockOffset (x + Pi.single μ 1)
      rwa [hz', hn'] at h
    have h := norm_pathHolonomy_sub_le_of_perm hp hδ hperm y
    rw [pathHolonomy_append, h₁, one_mul, hend', pathHolonomy_singleton, h₀] at h
    simp only [stepTransport, Bool.false_eq_true, ite_false, add_sub_cancel_right,
      List.length_append, List.length_singleton] at h
    rw [OneMemClass.coe_one, CStarRing.norm_coe_unitary_inv_sub_one] at h
    refine h.trans (le_trans ?_ hK)
    have hl : (axialWord o (n + Pi.single μ 1)).length + 1 = (axialWord o n).length :=
      by rw [← List.length_singleton (a := (μ, false)), ← List.length_append, hperm.length_eq]
    rw [hl]
    gcongr
    · exact_mod_cast Nat.le_succ _

/-- **Links across a face are close to the straight transport**: in the block axial gauge, with
plaquette holonomies within `δ` of `1`, a link `⟨x, μ⟩` leaving the block of `x` across its face
along `μ` is within `2 ((d + 1) L)² δ` of the straight transport of `L` steps along `μ` from the
centre of the block. -/
theorem norm_sub_pathHolonomy_replicate_le_of_torusAxial (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hU : ∀ x, pathHolonomy (Pi.single · 1) U (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)) = 1)
    (hp : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    (hδ : 0 ≤ δ) (x : ι → ZMod (L * N)) (μ : ι)
    (hx : torusBlockOffset L N x μ + 1 = L - (L / 2 : ℕ)) :
    ‖((U ⟨x, μ⟩ : unitary A) : A) - pathHolonomy (Pi.single · 1) U
        (torusBlockCenter L N (torusBlockIndex L N x)) (List.replicate L (μ, true))‖ ≤
      2 * ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) := by
  set n := torusBlockOffset L N x with hn
  set y := torusBlockCenter L N (torusBlockIndex L N x) with hy
  set n' := n + Pi.single μ 1 - (L : ℤ) • Pi.single μ 1 with hn'_def
  obtain ⟨hz', hn'⟩ := torusBlock_add_single_of_eq x μ hx
  have hL := NeZero.pos L
  have hL2 : (L / 2 : ℕ) < L := Nat.div_lt_self hL one_lt_two
  have hn'μ : n' μ = -((L / 2 : ℕ) : ℤ) := by
    simp only [hn'_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one]
    omega
  have h₀ : pathHolonomy (Pi.single · 1) U y (axialWord o n) = 1 := hU x
  have hy' : pathEnd (Pi.single · 1) y (List.replicate L (μ, true)) =
      torusBlockCenter L N (torusBlockIndex L N x + Pi.single μ 1) := by
    rw [pathEnd_replicate, torusBlockCenter_add_single]
  have h₁ : pathHolonomy (Pi.single · 1) U
      (torusBlockCenter L N (torusBlockIndex L N x + Pi.single μ 1)) (axialWord o n') = 1 := by
    have h := hU (x + Pi.single μ 1)
    rwa [hz', hn'] at h
  have hend : pathEnd (Pi.single · 1) y (axialWord o n) = x := by
    rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
    exact torusBlockCenter_torusBlockIndex_add_torusBlockOffset x
  set W := axialWord (o.erase μ) n with hW_def
  have hW : axialWord (o.erase μ) n' = W :=
    axialWord_erase_congr ho fun ν hν ↦ by simp [hn'_def, hν]
  set R := List.replicate (L - L / 2) (μ, true) with hR
  -- the link closes with the axial contours
  have hP₁ : (axialWord o n ++ [(μ, true)]).Perm (R ++ W) := by
    have hpm := axialWord_perm_replicate_append ho (ho' μ) n
    refine (hpm.append_right _).trans ?_
    have hd : decide (0 ≤ n μ) = true := by simp; omega
    have ha : L - L / 2 = (n μ).natAbs + 1 := by omega
    rw [hd, hR, ha, List.replicate_succ', List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  have hP₂ : (List.replicate L (μ, true) ++ axialWord o n').Perm
      (List.replicate L (μ, true) ++ (List.replicate (L / 2) (μ, false) ++ W)) := by
    refine List.Perm.append_left _ ?_
    have hpm := axialWord_perm_replicate_append ho (ho' μ) n'
    rw [hW, hn'μ] at hpm
    have hr : List.replicate (-((L / 2 : ℕ) : ℤ)).natAbs (μ, decide (0 ≤ -((L / 2 : ℕ) : ℤ))) =
        List.replicate (L / 2) (μ, false) := by
      rcases Nat.eq_zero_or_pos (L / 2) with h | h
      · rw [h]
        rfl
      · have hd : decide (0 ≤ -((L / 2 : ℕ) : ℤ)) = false := by simp; omega
        rw [hd, Int.natAbs_neg, Int.natAbs_natCast]
    rwa [hr] at hpm
  -- the backtracking steps cancel
  have hcancel : pathHolonomy (Pi.single · 1) U y
      (List.replicate L (μ, true) ++ (List.replicate (L / 2) (μ, false) ++ W)) =
      pathHolonomy (Pi.single · 1) U y (R ++ W) := by
    have hsplit : List.replicate L (μ, true) =
        List.replicate (L - L / 2) (μ, true) ++ List.replicate (L / 2) (μ, true) := by
      rw [List.replicate_append_replicate]
      congr 1
      omega
    rw [hsplit, List.append_assoc, pathHolonomy_append, pathHolonomy_append (w₁ := R),
      ← List.append_assoc]
    have h := pathHolonomy_replicate_append_replicate_not (e := (Pi.single · 1)) U
      (pathEnd (Pi.single · 1) y (List.replicate (L - L / 2) (μ, true))) μ true (L / 2) W
    simp only [Bool.not_true] at h
    rw [h]
  have hlenn : (axialWord o n).length ≤ Fintype.card ι * L :=
    length_axialWord_le ho ho' fun ν ↦ natAbs_torusBlockOffset_le x ν
  have hlenn' : (axialWord o n').length ≤ Fintype.card ι * L := by
    refine length_axialWord_le ho ho' fun ν ↦ ?_
    by_cases h : ν = μ
    · subst h
      rw [hn'μ, Int.natAbs_neg, Int.natAbs_natCast]
      omega
    · have : n' ν = n ν := by simp [hn'_def, h]
      rw [this]
      exact natAbs_torusBlockOffset_le x ν
  have e₁ := norm_pathHolonomy_sub_le_of_perm hp hδ hP₁ y
  rw [pathHolonomy_append, h₀, one_mul, hend, pathHolonomy_singleton] at e₁
  simp only [stepTransport, ite_true, List.length_append, List.length_singleton] at e₁
  have e₂ := norm_pathHolonomy_sub_le_of_perm hp hδ hP₂ y
  rw [hcancel, pathHolonomy_append, hy', h₁, mul_one] at e₂
  have b₁ : (((axialWord o n).length + 1 : ℕ) : ℝ) ^ 2 * δ ≤
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ := by
    gcongr
    exact_mod_cast (by nlinarith : (axialWord o n).length + 1 ≤ (Fintype.card ι + 1) * L)
  have b₂ : (((List.replicate L (μ, true) ++ axialWord o n').length : ℕ) : ℝ) ^ 2 * δ ≤
      (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ := by
    gcongr
    rw [List.length_append, List.length_replicate]
    exact_mod_cast (by nlinarith : L + (axialWord o n').length ≤ (Fintype.card ι + 1) * L)
  set K := (((Fintype.card ι + 1) * L : ℕ) : ℝ) with hK
  calc ‖((U ⟨x, μ⟩ : unitary A) : A) -
        pathHolonomy (Pi.single · 1) U y (List.replicate L (μ, true))‖
      ≤ ‖((U ⟨x, μ⟩ : unitary A) : A) - pathHolonomy (Pi.single · 1) U y (R ++ W)‖ +
        ‖((pathHolonomy (Pi.single · 1) U y (R ++ W) : unitary A) : A) -
          pathHolonomy (Pi.single · 1) U y (List.replicate L (μ, true))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ K ^ 2 * δ + K ^ 2 * δ := by
        gcongr
        · exact e₁.trans b₁
        · rw [norm_sub_rev]
          exact e₂.trans b₂
    _ = 2 * (K ^ 2 * δ) := by ring

/-- **The nonlinear axial-gauge estimate.** On the torus `(ℤ/LN)^ι`, let `U` be in the block
axial gauge of an ordering `o` of all directions, with every plaquette holonomy within `δ` of `1`
and every coarse link of the double-contour average (0.4) (`torusBlockAverageMap`) within `a` of
`1`. Then every link is within `a + (π / 2 + 2) ((d + 1) L)² δ` of `1`. -/
theorem norm_sub_one_le_of_torusAxial (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hU : ∀ x, pathHolonomy (Pi.single · 1) U (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)) = 1)
    (hp : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    (hδ : 0 ≤ δ) {a : ℝ} (hM : ∀ c, ‖((torusBlockAverageMap L N U c : unitary A) : A) - 1‖ ≤ a)
    (l : LatticeLink (ι → ZMod (L * N)) ι) :
    ‖((U l : unitary A) : A) - 1‖ ≤
      a + (π / 2 + 2) * ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) := by
  obtain ⟨x, μ⟩ := l
  set K := (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ with hK
  have hK0 : 0 ≤ K := by positivity
  set c : LatticeLink (ι → ZMod N) ι := ⟨torusBlockIndex L N x, μ⟩
  have ha : 0 ≤ a := (norm_nonneg _).trans (hM c)
  obtain ⟨h₀, h₁⟩ := torusBlockOffset_mem_box (L := L) (N := N) x μ
  rcases lt_or_eq_of_le (show torusBlockOffset L N x μ + 1 ≤ L - (L / 2 : ℕ) by omega) with
    hx | hx
  · refine (norm_sub_one_le_of_torusAxial_of_lt ho ho' hU hp hδ x μ hx).trans ?_
    nlinarith [Real.pi_pos]
  · have hl := norm_sub_pathHolonomy_replicate_le_of_torusAxial ho ho' hU hp hδ x μ hx
    set y := torusBlockCenter L N (torusBlockIndex L N x)
    set S := pathHolonomy (Pi.single · 1) U y (List.replicate L (μ, true))
    set E := selfAdjoint.expUnitary
      ⟨_, blockAverageGenerator_mem_selfAdjoint (Pi.single · 1) L U y μ⟩
    have hMc : torusBlockAverageMap L N U c = E * S := rfl
    have hS : ‖((S : unitary A) : A) - 1‖ ≤ a + π / 2 * K := by
      have hE : ‖((E : unitary A) : A) - 1‖ ≤ π / 2 * K := by
        refine (Unitary.norm_expUnitary_sub_one_le _).trans ?_
        exact norm_blockAverageGenerator_le hδ hp (NeZero.pos L) y μ
      have hS' : S = E⁻¹ * (E * S) := by group
      rw [hS', CStarRing.norm_coe_unitary_inv_mul_sub_one, ← hMc]
      calc ‖((torusBlockAverageMap L N U c : unitary A) : A) - E‖
          ≤ ‖((torusBlockAverageMap L N U c : unitary A) : A) - 1‖ +
            ‖(1 : A) - E‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ a + π / 2 * K := by
            gcongr
            · exact hM c
            · rw [norm_sub_rev]
              exact hE
    calc ‖((U ⟨x, μ⟩ : unitary A) : A) - 1‖
        ≤ ‖((U ⟨x, μ⟩ : unitary A) : A) - S‖ + ‖((S : unitary A) : A) - 1‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * K + (a + π / 2 * K) := add_le_add hl hS
      _ = a + (π / 2 + 2) * K := by ring

omit [Fintype ι] [LinearOrder ι] [CStarAlgebra A] in
/-- **The block axial gauge forces the axial tree links to be `1`**: if the transport along the
axial contour from the centre of each block to each of its sites is `1`, every link of the axial
trees carries `1`. -/
theorem eq_one_of_torusAxialLink {G : Type*} [Group G] [Finite ι] [DecidableEq ι]
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {U : LatticeLink (ι → ZMod (L * N)) ι → G}
    (hU : ∀ x, pathHolonomy (Pi.single · 1) U (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)) = 1)
    {x : ι → ZMod (L * N)} {l : LatticeLink (ι → ZMod (L * N)) ι}
    (hl : torusAxialLink o x = some l) : U l = 1 := by
  have := Fintype.ofFinite ι
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hl
  have hs' : torusAxialLastStep o x = some s := hs
  have hsplit := (List.dropLast_append_getLast? s hs).symm
  have hpar := torusBlockIndex_torusBlockOffset_torusAxialParent hs'
  have h₁ : pathHolonomy (Pi.single · 1) U (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)).dropLast = 1 := by
    rw [← axialWord_torusAxialParent ho hs', ← hpar.1]
    exact hU _
  have hend : pathEnd (Pi.single · 1) (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)) = x := by
    rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
    exact torusBlockCenter_torusBlockIndex_add_torusBlockOffset x
  have h₂ : pathEnd (Pi.single · 1) (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)).dropLast = torusAxialParent o x := by
    have h := hend
    rw [hsplit, pathEnd_append, pathEnd_cons, pathEnd_nil] at h
    simp only [torusAxialParent, hs', Option.elim_some]
    conv_rhs => rw [← h]
    rw [stepTarget_stepTarget_not]
  have h := hU x
  rw [hsplit, pathHolonomy_append, h₁, one_mul, h₂, pathHolonomy_singleton] at h
  simp only [torusAxialParent, hs', Option.elim_some] at h
  obtain ⟨μ, _ | _⟩ := s
  · simpa [stepTransport, stepTarget] using h
  · simpa [stepTransport, stepTarget] using h

end Field

end LatticeGauge
