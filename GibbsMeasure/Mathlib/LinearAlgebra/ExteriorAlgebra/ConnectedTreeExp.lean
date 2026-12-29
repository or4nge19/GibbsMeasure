/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTree
public import GibbsMeasure.Mathlib.Order.Partition.ExponentialFormulaTree

/-!
# The Gaussian of an exponential as the exponential of the connected tree sum

For an even element `V` and the Gaussian of covariance `G`, the cluster expansion writes the
moments of `V` as partition sums of the connected tree functionals,
`∫ dμ_G Vⁿ = ∑_{B_1, …, B_q} ∏_a T_{|B_a|}(V, …, V)` (the moment identity), and the exponential
formula with a tree bound identifies `∫ dμ_G e^V` with `exp (∑_{n ≥ 1} T_n(V, …, V) / n!)`.

`ExteriorAlgebra.replicaExpectation_exp_eq_exp_tsum_connectedTree` is that identity in
conditional form, the moment identity and the tree bound being its hypotheses, for one nilpotent
element `V` (no parameter, no analyticity in a parameter), with the normalised Gaussian of
covariance `G` written as the replicated expectation with one replica and weight `1` (no
invertibility of `G`).
-/

@[expose] public section

open Finset

namespace ExteriorAlgebra

variable {X : Type*} [Fintype X] [LinearOrder X]

open Nat in
/-- A reduction: the moment identity `hmom` and the tree bound `hT` for `V` are hypotheses and
are not proved here. `V` is one nilpotent element, not assumed even; the expectation is the
replicated expectation with one replica and weight `1`. The series converges absolutely under
`hT`; the statement does not export this.
**The exponential formula for the connected tree functionals**, in conditional form, for one
nilpotent element `V` (no parameter, no analyticity in a parameter). Its hypotheses are (P1) the
moment identity `∫ dμ_G Vⁿ = ∑_{B_1, …, B_q} ∏_a T_{|B_a|}(V, …, V)`, as the partition sum of
the block weights `m ↦ T_m(V, …, V)` (`hmom`), and (P2) the tree bound
`‖T_n(V, …, V)‖ ≤ K (n - 2)! a^{n-1}` for `n ≥ 2`, with `0 ≤ a < 1` (`hT`). Then
`∫ dμ_G e^V = exp (∑_{n ≥ 1} T_n(V, …, V) / n!)`, where `∫ dμ_G` is the replicated expectation
with one replica and weight `1` (covariance `G`, no invertibility). -/
theorem replicaExpectation_exp_eq_exp_tsum_connectedTree (G : Matrix X X ℂ)
    (e : ∀ n : ℕ, ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
    {V : ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)} (hV : IsNilpotent V)
    (hmom : ∀ n, replicaExpectation (fun _ : X ↦ ()) G (V ^ n) 1 =
      Finpartition.partitionSum (fun m ↦ connectedTree G (e m) fun _ ↦ V) (range n))
    {K a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1)
    (hT : ∀ n, 2 ≤ n → ‖connectedTree G (e n) (fun _ ↦ V)‖ ≤ K * (n - 2)! * a ^ (n - 1)) :
    replicaExpectation (fun _ : X ↦ ()) G (IsNilpotent.exp V) 1 =
      Complex.exp (∑' n, connectedTree G (e (n + 1)) (fun _ ↦ V) / (n + 1)!) := by
  obtain ⟨k, hk⟩ := hV
  set t : ℕ → ℂ := fun m ↦ connectedTree G (e m) fun _ ↦ V with htdef
  have hlin : ∀ n, replicaExpectation (fun _ : X ↦ ()) G (V ^ n) 1 =
      Finpartition.completeBell t n := fun n ↦
    (hmom n).trans (Finpartition.partitionSum_range t n)
  have hN : ∀ n, k ≤ n → Finpartition.completeBell t n = 0 := fun n hn ↦ by
    rw [← hlin n, pow_eq_zero_of_le hn hk]
    simp [replicaExpectation]
  have hsplit : replicaExpectation (fun _ : X ↦ ()) G
      (∑ i ∈ range k, ((i)! : ℚ)⁻¹ • V ^ i) 1 =
      ∑ i ∈ range k, replicaExpectation (fun _ : X ↦ ()) G (((i)! : ℚ)⁻¹ • V ^ i) 1 := by
    simp only [replicaExpectation, map_sum]
  rw [IsNilpotent.exp_eq_sum hk, hsplit]
  have hterm : ∀ i ∈ range k,
      replicaExpectation (fun _ : X ↦ ()) G (((i)! : ℚ)⁻¹ • V ^ i) 1 =
        Finpartition.completeBell t i / (i)! := fun i _ ↦ by
    have h1 : replicaExpectation (fun _ : X ↦ ()) G (((i)! : ℚ)⁻¹ • V ^ i) 1 =
        ((((i)! : ℚ)⁻¹ : ℚ) : ℂ) * replicaExpectation (fun _ : X ↦ ()) G (V ^ i) 1 := by
      simp only [replicaExpectation, map_rat_smul, Rat.smul_def]
    rw [h1, hlin i, Rat.cast_inv, Rat.cast_natCast, div_eq_inv_mul]
  rw [Finset.sum_congr rfl hterm]
  exact Finpartition.sum_range_completeBell_div_eq_exp_of_tree_bound t ha0 ha hT hN

end ExteriorAlgebra
