/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningRowGauge
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineCompose
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassStepChart

/-!
# The flat straightened linearization is the straight-line average of side `L^k`

Read through any real functional `φ` of `𝔰𝔩(n, ℂ)`, the flat one-step linearization
`𝐒 = 𝐐(1)` is the straight-line block average `torusLineAverage L N`
(`map_fderiv_straighteningStep_one_apply`), and the `k`-fold flat linearization from the level
`m + k` to the level `m` is the straight-line average of side `L^k`
(`map_straightenedLinearization_one_apply`; the composition of line averages of
`Abelian.torusLineAverage_torusLineAverage_of_pos`).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Abelian

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- **The flat one-step linearization through a real functional is the straight-line average**:
`φ ((𝐒 a)(c)) = (Q_L (φ ∘ a))(c)`. -/
theorem map_fderiv_straighteningStep_one_apply (φ : tracelessSubmodule n →ₗ[ℝ] ℝ)
    (a : Form ι n (ι → ZMod (L * N))) (c : LatticeLink (ι → ZMod N) ι) :
    φ (fderiv ℂ (straighteningStep (n := n) L N 1) 0 a c) =
      torusLineAverage L N (fun l ↦ φ (a l)) c := by
  rw [fderiv_straighteningStep_one_apply, map_smul, map_sum, torusLineAverage_apply, smul_eq_mul,
    mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [map_sum, pathSum_replicate]

omit [Fintype n] [DecidableEq n] [Nonempty n] [NeZero L] in
/-- The straight-line average commutes with relabelling the side of the coarse torus. -/
theorem linkTransport_torusLineAverage {M M' : ℕ} [NeZero M] [NeZero M'] (h : M = M')
    (h' : L * M = L * M') (A : LatticeLink (ι → ZMod (L * M)) ι → ℝ) :
    linkTransport h (torusLineAverage L M A) = torusLineAverage L M' (linkTransport h' A) := by
  subst h
  rfl

omit [NeZero L] [NeZero N] in
/-- The side of the level `m + k` is `L^k` times the side of the level `m`. -/
theorem towerSize_add_eq_pow_mul (m k : ℕ) :
    towerSize L N (m + k) = L ^ k * towerSize L N m := by
  rw [towerSize_eq, towerSize_eq, pow_add]
  ring

/-- **The flat `k`-fold linearization through a real functional is the straight-line average of
side `L^k`**: `φ ((𝐒^k a)(c)) = (Q_{L^k} (φ ∘ a))(c)`, the field of the level `m + k` read on the
torus `(ℤ/L^k L^m N)^ι`. -/
theorem map_straightenedLinearization_one_apply (φ : tracelessSubmodule n →ₗ[ℝ] ℝ) (m : ℕ) :
    ∀ (k : ℕ) (a : Form ι n (ι → ZMod (towerSize L N (m + k))))
      (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
      φ (straightenedLinearization L N m k 1 a c) =
        torusLineAverage (L ^ k) (towerSize L N m)
          (linkTransport (towerSize_add_eq_pow_mul m k) (fun l ↦ φ (a l))) c
  | 0, a, c => by
    rw [torusLineAverage_congr_left (pow_zero L), torusLineAverage_one,
      linkTransport_linkTransport, linkTransport_linkTransport]
    rfl
  | k + 1, a, c => by
    have e0 : straightenedLinearization L N m (k + 1) 1 a =
        straightenedLinearization L N m k 1
          (fderiv ℂ (straighteningStep (n := n) L (towerSize L N (m + k)) 1) 0 a) := by
      rw [← complexBlockAverage_one_eq (ι := ι) (n := n) L (towerSize L N (m + k))]
      rfl
    have e1 : (fun l ↦ φ (fderiv ℂ (straighteningStep (n := n) L (towerSize L N (m + k)) 1) 0 a
        l)) = torusLineAverage L (towerSize L N (m + k)) (fun l ↦ φ (a l)) :=
      funext fun l ↦ map_fderiv_straighteningStep_one_apply φ a l
    rw [e0, map_straightenedLinearization_one_apply φ m k, e1]
    have h4 : L * towerSize L N (m + k) = L ^ k * L * towerSize L N m := by
      rw [towerSize_add_eq_pow_mul]
      ring
    have e3 : linkTransport (towerSize_add_eq_pow_mul m k)
        (torusLineAverage L (towerSize L N (m + k)) (fun l ↦ φ (a l))) =
        torusLineAverage L (L ^ k * towerSize L N m)
          (linkTransport (by ring : L ^ k * L * towerSize L N m = L * (L ^ k * towerSize L N m))
            (linkTransport h4 (fun l ↦ φ (a l)))) := by
      rw [linkTransport_linkTransport]
      exact linkTransport_torusLineAverage _ _ _
    have e4 := torusLineAverage_torusLineAverage_of_pos (N := towerSize L N m)
      (pow_pos (NeZero.pos L) k) (NeZero.pos L) (linkTransport h4 (fun l ↦ φ (a l)))
    have e5 := torusLineAverage_congr_left (N := towerSize L N m) (pow_succ L k).symm
      (linkTransport h4 (fun l ↦ φ (a l)))
    rw [linkTransport_linkTransport] at e5
    rw [e3, e4, e5]
    rfl

omit [Fintype n] [DecidableEq n] [Nonempty n] [NeZero L] [NeZero N] in
/-- **The straight-line average of side `s` sums over the block**: `(Q_s A)(z, μ)` is `s^{-d}`
times the sum over the sites `x` of the block of `z` of the sums of `A` along the `s` links from
`x` along `μ`. -/
theorem torusLineAverage_apply_eq_sum_filter {s M : ℕ} [NeZero s] [NeZero M]
    (A : LatticeLink (ι → ZMod (s * M)) ι → ℝ) (c : LatticeLink (ι → ZMod M) ι) :
    torusLineAverage s M A c = ((s : ℝ) ^ Fintype.card ι)⁻¹ *
      ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex s M x = c.site),
        ∑ t ∈ range s, A ⟨x + t • (Pi.single c.dir 1 : ι → ZMod (s * M)), c.dir⟩ := by
  rw [torusLineAverage_apply, ← mul_sum, LatticeGauge.sum_filter_torusBlockIndex_eq (L := s),
    sum_blockOffsets_torusBlockCenter_add (L := s) c.site
      (fun x ↦ pathSum (Pi.single · 1) A x (List.replicate s (c.dir, true)))]
  refine congrArg _ (sum_congr rfl fun i _ ↦ ?_)
  rw [pathSum_replicate]

/-- **The flat `k`-fold linearization is the line sum of side `L^k` over the block**: for a form
`b` of the level `m + k` and a link `c` of the level `m`,
`L^{dk} (𝐒^k b)(c) = ∑_{x ∈ B^k(c₋)} ∑_{t < L^k} b(x + t e_μ, μ)`, `μ` the direction of `c`. -/
theorem pow_smul_straightenedLinearization_one_apply (m k : ℕ)
    (b : Form ι n (ι → ZMod (towerSize L N (m + k))))
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    (((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) • straightenedLinearization L N m k 1 b c =
      ∑ x ∈ univ.filter (fun x : ι → ZMod (towerSize L N (m + k)) ↦
          towerIndex L N (m + k) m x = c.site),
        ∑ t ∈ range (L ^ k), b ⟨x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N (m + k))),
          c.dir⟩ := by
  have hs : NeZero (L ^ k) := ⟨pow_ne_zero k (NeZero.ne L)⟩
  have h := towerSize_add_eq_pow_mul (L := L) (N := N) m k
  have hval : ∀ (x : ZMod (L ^ k * towerSize L N m)),
      ZMod.ringEquivCongr h (ZMod.ringEquivCongr h.symm x) = x := fun x ↦
    ZMod.val_injective _ (by rw [ZMod.ringEquivCongr_val, ZMod.ringEquivCongr_val])
  have hval' : ∀ (x : ZMod (towerSize L N (m + k))),
      ZMod.ringEquivCongr h.symm (ZMod.ringEquivCongr h x) = x := fun x ↦
    ZMod.val_injective _ (by rw [ZMod.ringEquivCongr_val, ZMod.ringEquivCongr_val])
  have hidx : ∀ x : ι → ZMod (L ^ k * towerSize L N m),
      towerIndex L N (m + k) m (fun σ ↦ ZMod.ringEquivCongr h.symm (x σ)) =
        torusBlockIndex (L ^ k) (towerSize L N m) x := by
    intro x
    funext σ
    unfold towerIndex torusBlockIndex
    rw [Nat.add_sub_cancel_left, ZMod.ringEquivCongr_val]
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro φ
  rw [map_sub, sub_eq_zero, map_smul, smul_eq_mul, map_straightenedLinearization_one_apply φ m k,
    torusLineAverage_apply_eq_sum_filter, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (pow_ne_zero k (NeZero.ne L)))), one_mul,
    map_sum]
  refine sum_nbij' (fun x σ ↦ ZMod.ringEquivCongr h.symm (x σ))
    (fun x σ ↦ ZMod.ringEquivCongr h (x σ)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (fun x _ ↦ funext fun σ ↦ hval (x σ)) (fun x _ ↦ funext fun σ ↦ hval' (x σ))
    (fun x _ ↦ ?_)
  · rw [mem_filter] at hx ⊢
    exact ⟨mem_univ _, (hidx x).trans hx.2⟩
  · rw [mem_filter] at hx ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [← hidx]
    convert hx.2 using 2
    funext σ
    exact hval' (x σ)
  · rw [map_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [linkTransport_apply]
    refine congrArg (fun z ↦ φ (b ⟨z, c.dir⟩)) (funext fun σ ↦ ?_)
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_nsmul]
    congr 2
    by_cases hσ : σ = c.dir
    · subst hσ
      simp
    · simp [Pi.single_eq_of_ne hσ]

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.map_fderiv_straighteningStep_one_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.map_fderiv_straighteningStep_one_apply

/-- info:
'LatticeGauge.LargeField.linkTransport_torusLineAverage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.linkTransport_torusLineAverage

/-- info:
'LatticeGauge.LargeField.towerSize_add_eq_pow_mul' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.towerSize_add_eq_pow_mul

/-- info:
'LatticeGauge.LargeField.map_straightenedLinearization_one_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.map_straightenedLinearization_one_apply

/-- info:
'LatticeGauge.LargeField.torusLineAverage_apply_eq_sum_filter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.torusLineAverage_apply_eq_sum_filter

/-- info:
'LatticeGauge.LargeField.pow_smul_straightenedLinearization_one_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.pow_smul_straightenedLinearization_one_apply
