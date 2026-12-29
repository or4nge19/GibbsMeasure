/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# Elements of an exterior algebra without scalar part are nilpotent

Let `M` be a module over a commutative ring `R`. Every element `x` of the exterior algebra lies,
up to its scalar part `algebraMapInv x`, in the sum `⨆ i, ⋀[R]^(i + 1) M` of the exterior powers
of positive degree, whose `k`-th power lies in the sum of the exterior powers of degree at least
`k`. If `M` is spanned by a finite family `g : ι → M`, the exterior powers of degree above
`Nat.card ι` vanish (`exteriorPower.subsingleton_of_span_eq_top_of_card_lt`), so an element
without scalar part has `x ^ (Nat.card ι + 1) = 0`. No basis and no parity are used.

* `ExteriorAlgebra.iSup_exteriorPower_succ_pow_le`: `(⨆ i, ⋀^(i + 1)) ^ k ≤ ⨆ i, ⋀^(i + k)`;
* `ExteriorAlgebra.sub_algebraMap_algebraMapInv_mem_iSup_exteriorPower_succ`:
  `x - algebraMapInv x ∈ ⨆ i, ⋀^(i + 1)`;
* `ExteriorAlgebra.pow_card_add_one_eq_zero_of_algebraMapInv_eq_zero`: for `M` spanned by
  `g : ι → M`, `ι` finite, `algebraMapInv x = 0` gives `x ^ (Nat.card ι + 1) = 0`;
* `ExteriorAlgebra.isNilpotent_of_algebraMapInv_eq_zero`: for a finite module `M`, every element
  without scalar part is nilpotent.
-/

@[expose] public section

open Module

namespace ExteriorAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **The powers of the sum of the exterior powers of positive degree**: the `k`-th power of
`⨆ i, ⋀[R]^(i + 1) M` lies in the sum of the exterior powers of degree at least `k`. -/
theorem iSup_exteriorPower_succ_pow_le (k : ℕ) :
    (⨆ i : ℕ, ⋀[R]^(i + 1) M) ^ k ≤ ⨆ i : ℕ, ⋀[R]^(i + k) M := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact le_iSup_of_le 0 (pow_zero _).ge
  | succ k ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.iSup_mul]
    refine iSup_le fun i ↦ ?_
    rw [Submodule.mul_iSup]
    refine iSup_le fun j ↦ le_iSup_of_le (i + j) ?_
    have h : i + j + (k + 1) = i + k + (j + 1) := by omega
    rw [h]
    exact (pow_add _ _ _).ge

/-- **The part of positive degree**: every element `x` of the exterior algebra lies, up to its
scalar part, in the sum of the exterior powers of positive degree. -/
theorem sub_algebraMap_algebraMapInv_mem_iSup_exteriorPower_succ (x : ExteriorAlgebra R M) :
    x - algebraMap R _ (algebraMapInv x) ∈ ⨆ i : ℕ, ⋀[R]^(i + 1) M := by
  have hJJ : (⨆ i : ℕ, ⋀[R]^(i + 1) M) * (⨆ i : ℕ, ⋀[R]^(i + 1) M) ≤
      ⨆ i : ℕ, ⋀[R]^(i + 1) M := by
    rw [← sq]
    exact (iSup_exteriorPower_succ_pow_le 2).trans (iSup_le fun i ↦ le_iSup_of_le (i + 1) le_rfl)
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [algebraMap_leftInverse M r, sub_self]
    exact zero_mem _
  | ι m =>
    have h0 : algebraMapInv (ι R m) = 0 := by simp [algebraMapInv]
    rw [h0, map_zero, sub_zero]
    refine Submodule.mem_iSup_of_mem 0 ?_
    change ι R m ∈ LinearMap.range (ι R : M →ₗ[R] ExteriorAlgebra R M) ^ (0 + 1)
    rw [zero_add, pow_one]
    exact LinearMap.mem_range_self _ m
  | mul a b ha hb =>
    have e : a * b - algebraMap R _ (algebraMapInv (a * b)) =
        (a - algebraMap R _ (algebraMapInv a)) * (b - algebraMap R _ (algebraMapInv b)) +
          algebraMap R _ (algebraMapInv a) * (b - algebraMap R _ (algebraMapInv b)) +
          (a - algebraMap R _ (algebraMapInv a)) * algebraMap R _ (algebraMapInv b) := by
      rw [map_mul, map_mul]
      simp only [mul_sub, sub_mul]
      abel
    rw [e]
    refine add_mem (add_mem (hJJ (Submodule.mul_mem_mul ha hb)) ?_) ?_
    · rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hb
    · rw [← Algebra.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ ha
  | add a b ha hb =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem ha hb

/-- **An element without scalar part of the exterior algebra of a finitely spanned module is
nilpotent**: if `M` is spanned by `g : ι → M` with `ι` finite and `algebraMapInv x = 0`, then
`x ^ (Nat.card ι + 1) = 0`. -/
theorem pow_card_add_one_eq_zero_of_algebraMapInv_eq_zero {ι : Type*} [Finite ι] (g : ι → M)
    (hg : Submodule.span R (Set.range g) = ⊤) {x : ExteriorAlgebra R M}
    (hx : algebraMapInv x = 0) : x ^ (Nat.card ι + 1) = 0 := by
  have hxJ : x ∈ ⨆ i : ℕ, ⋀[R]^(i + 1) M := by
    simpa [hx] using sub_algebraMap_algebraMapInv_mem_iSup_exteriorPower_succ x
  have hbot : (⨆ i : ℕ, ⋀[R]^(i + (Nat.card ι + 1)) M) = ⊥ := by
    refine iSup_eq_bot.2 fun i ↦ ?_
    have := exteriorPower.subsingleton_of_span_eq_top_of_card_lt (R := R) g hg
      (i + (Nat.card ι + 1)) (by omega)
    exact Submodule.eq_bot_of_subsingleton
  have h := iSup_exteriorPower_succ_pow_le (R := R) (M := M) (Nat.card ι + 1)
    (Submodule.pow_mem_pow _ hxJ _)
  rwa [hbot, Submodule.mem_bot] at h

/-- **An element without scalar part of the exterior algebra of a finite module is
nilpotent.** -/
theorem isNilpotent_of_algebraMapInv_eq_zero [Module.Finite R M] {x : ExteriorAlgebra R M}
    (hx : algebraMapInv x = 0) : IsNilpotent x := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
  exact ⟨_, pow_card_add_one_eq_zero_of_algebraMapInv_eq_zero g hg hx⟩

end ExteriorAlgebra
