/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Second moments of a product kernel whose factors annihilate low-degree fields

Let `S, K : β → γ → M, N` be kernels and `B` a bilinear pairing, and consider the kernel
`Π(c, c') = ∑_b [B (S b c) (K b c') + B' (K b c) (S b c')]`. If for every `b` the kernel `S b`
annihilates constants and the coordinates `c ↦ (x c - x b)_μ` (the affine fields), and `K b`
annihilates constants, then every second moment
`∑_{c, c'} Π(c, c') (x c' - x c)_κ (x c' - x c)_λ` vanishes
(`LinearMap.sum_sum_secondMoment_eq_zero`). Expanding
`(x c' - x c)_κ (x c' - x c)_λ` around `x b`, each of the four terms is killed by one of the
annihilation identities, summing first over the index the annihilating factor carries.

This is the algebraic core of [CA] §10.6, Lemma (terms linear in a vertex gradient drop), which
gives [CA] Lemma half-trace (b): there `S(b, c) = D𝗌(𝟏)(b)[δ_c]` is the linearised vertex
gradient, `K(b, c′) = D𝗐(𝟏)(b)[δ_{c′}]` the linearised kernel of `𝗐 = 𝗐₁, 𝗐₂`, both
exponentially decaying on the infinite lattice; on finitely many indices the sums are finite.

## References

* [CA] *Theorem 0: complete account*, §10.6, Lemma (terms linear in a vertex gradient drop) and
  Lemma (the one-loop number as a half trace) (b).
-/

@[expose] public section

open Finset

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {γ : Type*} [Fintype γ] {ι : Type*}

/-- **One term of the second moment**: if `S` annihilates constants and the coordinates
`c ↦ (x c - x₀)_μ`, and `K` annihilates constants, then
`∑_{c, c'} B (S c) (K c') (x c' - x c)_κ (x c' - x c)_λ = 0`. -/
theorem sum_sum_mul_sub_mul_sub_eq_zero (B : M →ₗ[R] N →ₗ[R] R) {S : γ → M} {K : γ → N}
    (x : γ → ι → R) (x₀ : ι → R) (hS : ∑ c, S c = 0)
    (hS₁ : ∀ μ, ∑ c, (x c μ - x₀ μ) • S c = 0) (hK : ∑ c, K c = 0) (κ l : ι) :
    ∑ c, ∑ c', B (S c) (K c') * ((x c' κ - x c κ) * (x c' l - x c l)) = 0 := by
  set u : γ → ι → R := fun c μ ↦ x c μ - x₀ μ
  -- the annihilation identities, paired
  have hS' (a : γ → R) (ha : ∑ c, a c • S c = 0) (c' : γ) :
      ∑ c, a c * B (S c) (K c') = 0 := by
    have e : B (∑ c, a c • S c) (K c') = ∑ c, a c * B (S c) (K c') := by
      simp [map_sum, map_smul, LinearMap.sum_apply]
    rw [← e, ha, map_zero, LinearMap.zero_apply]
  have hK' (c : γ) : ∑ c', B (S c) (K c') = 0 := by
    rw [← map_sum, hK, map_zero]
  have h1 : ∀ c', ∑ c, (1 : R) * B (S c) (K c') = 0 :=
    hS' (fun _ ↦ 1) (by simpa using hS)
  have hexp (c c' : γ) : (x c' κ - x c κ) * (x c' l - x c l) =
      u c' κ * u c' l - u c' κ * u c l - u c κ * u c' l + u c κ * u c l := by
    simp only [u]
    ring
  simp_rw [hexp, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have t1 : ∑ c, ∑ c', B (S c) (K c') * (u c' κ * u c' l) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c' _ ↦ ?_
    have := h1 c'
    simp only [one_mul] at this
    rw [← Finset.sum_mul, this, zero_mul]
  have t2 : ∑ c, ∑ c', B (S c) (K c') * (u c' κ * u c l) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c' _ ↦ ?_
    have := hS' (fun c ↦ u c l) (hS₁ l) c'
    calc ∑ c, B (S c) (K c') * (u c' κ * u c l) = u c' κ * ∑ c, u c l * B (S c) (K c') := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ ↦ by ring
      _ = 0 := by rw [this, mul_zero]
  have t3 : ∑ c, ∑ c', B (S c) (K c') * (u c κ * u c' l) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c' _ ↦ ?_
    have := hS' (fun c ↦ u c κ) (hS₁ κ) c'
    calc ∑ c, B (S c) (K c') * (u c κ * u c' l) = u c' l * ∑ c, u c κ * B (S c) (K c') := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ ↦ by ring
      _ = 0 := by rw [this, mul_zero]
  have t4 : ∑ c, ∑ c', B (S c) (K c') * (u c κ * u c l) = 0 := by
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [← Finset.sum_mul, hK' c, zero_mul]
  rw [t1, t2, t3, t4]
  ring

variable {β : Type*} [Fintype β]

/-- **The second moments of the kernel `Π` vanish** ([CA] §10.6, Lemma gradient-terms-drop):
for kernels `S b`, `K b` as in `sum_sum_mul_sub_mul_sub_eq_zero` at every `b` (with `x₀ = y b`)
and pairings `B`, `B'`,
`∑_{c, c'} ∑_b [B (S b c) (K b c') + B' (K b c) (S b c')] (x c' - x c)_κ (x c' - x c)_λ = 0`. -/
theorem sum_sum_secondMoment_eq_zero (B : M →ₗ[R] N →ₗ[R] R) (B' : N →ₗ[R] M →ₗ[R] R)
    {S : β → γ → M} {K : β → γ → N} (x : γ → ι → R) (y : β → ι → R)
    (hS : ∀ b, ∑ c, S b c = 0) (hS₁ : ∀ b μ, ∑ c, (x c μ - y b μ) • S b c = 0)
    (hK : ∀ b, ∑ c, K b c = 0) (κ l : ι) :
    ∑ c, ∑ c', (∑ b, (B (S b c) (K b c') + B' (K b c) (S b c'))) *
      ((x c' κ - x c κ) * (x c' l - x c l)) = 0 := by
  have tri (f : γ → γ → β → R) : ∑ c, ∑ c', ∑ b, f c c' b = ∑ b, ∑ c, ∑ c', f c c' b :=
    (Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm).trans Finset.sum_comm
  have e1 (b : β) : ∑ c, ∑ c', B (S b c) (K b c') * ((x c' κ - x c κ) * (x c' l - x c l)) = 0 :=
    sum_sum_mul_sub_mul_sub_eq_zero B x (y b) (hS b) (hS₁ b) (hK b) κ l
  have e2 (b : β) :
      ∑ c, ∑ c', B' (K b c) (S b c') * ((x c' κ - x c κ) * (x c' l - x c l)) = 0 := by
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_)
      (sum_sum_mul_sub_mul_sub_eq_zero B'.flip x (y b) (hS b) (hS₁ b) (hK b) κ l)
    rw [LinearMap.flip_apply]
    ring
  simp_rw [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
  rw [tri, tri]
  simp [e1, e2]

end LinearMap
