/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedEvenExpLog
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeCumulant
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeMixedBound
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Nilpotent
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeMixedSeriesOneMode
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeMixedDerivTreeNorm

/-!
# The Gaussian factor of a Berezin density and the connected tree logarithm

For a matrix `D` with `det D` a unit, the normalized Grassmann Gaussian `𝔼_{D⁻¹}` is the
replicated Gaussian of covariance `D⁻¹` with one replica and weight one. For an even element `V`
without constant coefficient whose per-degree coefficient sums obey the smallness
`α ρ(V; w_δ) ≤ 1/2` of the tree expansion (`‖G‖ ≤ γ²`, weighted row and column sums of `G` at
most `α`), `⟨e^V⟩_G = exp (∑_{n ≥ 1} T_n(V, …, V) / n!)`. With Gaussian completion, a Berezin
density with quadratic action `A` and even interaction `V` reads, relative to `D` with `det D` a
unit and when `V₊` below obeys that smallness at `G = D⁻¹`,

  `(det D₀)⁻¹ e^c ∫ e^{-ψ̄ A ψ} e^V = e^c (det D / det D₀) exp (V₀ + ∑_{n ≥ 1} T_n(V₊) / n!)`,

`V₀` the scalar part of `V` and `V₊ = -ψ̄ (A - D) ψ + V - V₀`: the Gaussian factor
`det D e^{V₀} ⟨e^{V₊}⟩_{D⁻¹}` followed by the tree logarithm of `⟨e^{V₊}⟩_{D⁻¹}`.

* `gaussianExpectation_eq_replicaExpectation_inv`: `𝔼_{D⁻¹}[x] = ⟨x⟩_{D⁻¹}`;
* `replicaExpectation_exp_eq_exp_tsum_connectedTree_of_rootBound`: the exponential formula
  `replicaExpectation_exp_eq_exp_tsum_connectedTree_of_mem_even` with its tree bound discharged by
  `norm_connectedTree_update_le` at the per-degree bounds;
* `berezinDensity_eq_exp_mul_exp_tsum_connectedTree`: the Gaussian factor and the tree logarithm
  of a Berezin density;
* `gaussianForm_eq_neg_sum_barredRows`: `-ψ̄ M ψ` as the quadratic sum over the generators with the
  kernel `M̂ j j' = M k k'` at `j = (k, 1)`, `j' = (k', 0)` and zero elsewhere.

## References

* D. C. Brydges and T. Kennedy, *Mayer expansions and the Hamilton–Jacobi equation*,
  J. Stat. Phys. 48 (1987).
* A. Abdesselam and V. Rivasseau, *Trees, forests and jungles: a botanical garden for cluster
  expansions*, in *Constructive Physics*, Lecture Notes in Physics 446, Springer, 1995.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace ExteriorAlgebra

open WeightedEven

section Gaussian

variable {κ : Type*} [Fintype κ] [LinearOrder κ] [DecidableEq κ]

/-- **The normalized Grassmann Gaussian is the replicated Gaussian of the inverse**: for `det D` a
unit, `𝔼_{D⁻¹}[x] = (det D)⁻¹ ∫ e^{-ψ̄ D ψ} x` is the identity Gaussian after the substitution
`ψ ↦ D⁻¹ ψ`, the replicated expectation with one replica, covariance `D⁻¹` and weight one. -/
theorem gaussianExpectation_eq_replicaExpectation_inv {D : Matrix κ κ ℂ} (hD : IsUnit D.det)
    (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    gaussianExpectation D x = replicaExpectation (fun _ : κ ↦ ()) D⁻¹ x 1 := by
  obtain rfl : ‹DecidableEq κ› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  have hdet : (D⁻¹).det = (D.det)⁻¹ := eq_inv_of_mul_eq_one_left (det_nonsing_inv_mul_det D hD)
  have h := det_mul_berezin_exp_gaussianForm_inv_mul D⁻¹ (isUnit_nonsing_inv_det D hD) x
  rw [nonsing_inv_nonsing_inv D hD, hdet] at h
  have hd : (diagonal fun t : κ ↦ (((1 : κ → ℂˣ) t : ℂˣ) : ℂ)) = 1 := by
    simp only [Pi.one_apply, Units.val_one, diagonal_one]
  rw [gaussianExpectation, replicaExpectation, replicaCovariance_one,
    diagonalGaussianMoment_apply, hd, ← h]
  simp only [Pi.one_apply, inv_one, Units.val_one, prod_const_one, one_mul, div_eq_inv_mul]

omit [DecidableEq κ] in
/-- **The quadratic form on the barred rows**: `-ψ̄ M ψ = -∑_{j, j'} M̂ j j' e_j e_{j'}` for the
kernel `M̂ j j' = M k k'` at `j = (k, 1)`, `j' = (k', 0)` and `M̂ j j' = 0` elsewhere. -/
theorem gaussianForm_eq_neg_sum_barredRows {R : Type*} [CommRing R] (M : Matrix κ κ R) :
    gaussianForm M = -∑ j : κ ×ₗ Fin 2, ∑ j' : κ ×ₗ Fin 2,
      (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then M (ofLex j).1 (ofLex j').1 else 0) •
        (ι R (Pi.basisFun R (κ ×ₗ Fin 2) j) * ι R (Pi.basisFun R (κ ×ₗ Fin 2) j')) := by
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  have h01 : ¬ ((0 : Fin 2) = 1) := by decide
  rw [gaussianForm, neg_inj]
  symm
  rw [← (toLex : κ × Fin 2 ≃ κ ×ₗ Fin 2).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [ofLex_toLex, h01, false_and, ↓reduceIte, zero_smul, sum_const_zero, zero_add,
    true_and]
  rw [← (toLex : κ × Fin 2 ≃ κ ×ₗ Fin 2).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun k' _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [ofLex_toLex, h10, ↓reduceIte, zero_smul, add_zero, Pi.basisFun_apply]

end Gaussian

section Copies

variable {X : Type*} [Fintype X] [LinearOrder X]

open Nat in
open scoped Matrix.Norms.L2Operator in
/-- **The exponential formula for the connected tree functionals at the per-degree bounds**: for
`‖G‖ ≤ γ²` (`L²` operator norm), `γ, α ≥ 0`, an edge weight `E ≥ 1` with
`∑_z ‖G x z‖ E x z ≤ α` and `∑_x ‖G x z‖ E x z ≤ α`, a weight `w_δ ≥ 1` on the sets of generators
and an even `V` without constant coefficient with nonnegative bounds `M_V p` of
`∑_{S ∋ u, #S = p} ‖V_S‖ w_δ(S)` for every generator `u` and `α ∑_p (1 + γ)^p M_V p ≤ 1/2`:
`⟨e^V⟩_G = exp (∑_{n ≥ 1} T_n(V, …, V) / n!)`, the expectation being the replicated one with one
replica and weight one. -/
theorem replicaExpectation_exp_eq_exp_tsum_connectedTree_of_rootBound (G : Matrix X X ℂ)
    (e : ∀ n : ℕ, ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
    {V : ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)}
    (hVe : V ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (X ×ₗ Fin 2 → ℂ)))
    (hV0 : (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr V ∅ = 0) {γ α : ℝ}
    (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hG : ‖G‖ ≤ γ ^ 2) (E : X → X → ℝ) (hE1 : ∀ x z, 1 ≤ E x z)
    (hrow : ∀ x, ∑ z, ‖G x z‖ * E x z ≤ α) (hcol : ∀ z, ∑ x, ‖G x z‖ * E x z ≤ α)
    (wδ : Finset (X ×ₗ Fin 2) → ℝ) (hwδ1 : ∀ S, 1 ≤ wδ S) (MV : ℕ → ℝ) (hMV0 : ∀ k, 0 ≤ MV k)
    (hMV : ∀ u k, ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖ * wδ S ≤ MV k)
    (hsmall : α * ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MV q ≤ 1 / 2) :
    replicaExpectation (fun _ : X ↦ ()) G (IsNilpotent.exp V) 1 =
      Complex.exp (∑' n, connectedTree G (e (n + 1)) (fun _ ↦ V) / (n + 1)!) := by
  have hnil : IsNilpotent V := isNilpotent_of_algebraMapInv_eq_zero
    (by rwa [← repr_empty_eq_algebraMapInv (Pi.basisFun ℂ (X ×ₗ Fin 2))])
  have hγ0 : (0 : ℝ) ≤ 1 + γ := by linarith
  have hρ0 : 0 ≤ ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * MV q :=
    sum_nonneg fun q _ ↦ mul_nonneg (pow_nonneg hγ0 _) (hMV0 q)
  refine replicaExpectation_exp_eq_exp_tsum_connectedTree_of_mem_even G e hnil hVe
    (K := ∑ S, (#S : ℝ) * (1 + γ) ^ #S *
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖)
    (mul_nonneg hα hρ0) (hsmall.trans_lt (by norm_num)) fun n hn ↦ ?_
  have hupd : Function.update (fun _ : Fin n ↦ V) ⟨0, by omega⟩ V = fun _ ↦ V :=
    Function.update_eq_self _ _
  have h := norm_connectedTree_update_le G (e n) ⟨0, by omega⟩ V V hγ hα hG E hE1 hrow hcol wδ
    hwδ1 MV hMV0 hMV hV0
  rw [hupd] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_pow]
  ring

open scoped Matrix.Norms.L2Operator in
/-- **Witness** for `replicaExpectation_exp_eq_exp_tsum_connectedTree_of_rootBound`, at the
degenerate covariance `G = 0` (`γ = α = 0`, unit weights): every element `V` satisfies the norm
hypotheses with `M_V p = ∑_S ‖V_S‖`. -/
theorem replicaExpectation_exp_eq_exp_tsum_connectedTree_of_rootBound_witness
    (V : ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) :
    ‖(0 : Matrix X X ℂ)‖ ≤ (0 : ℝ) ^ 2 ∧ (∀ x, ∑ z, ‖(0 : Matrix X X ℂ) x z‖ * (1 : ℝ) ≤ 0) ∧
      (∀ z, ∑ x, ‖(0 : Matrix X X ℂ) x z‖ * (1 : ℝ) ≤ 0) ∧
      (∀ u k, ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
        ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖ * (1 : ℝ) ≤
          ∑ S, ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖) ∧
      (0 : ℝ) * ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + 0) ^ q *
        ∑ S, ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖ ≤ 1 / 2 := by
  refine ⟨by simp, fun x ↦ by simp, fun z ↦ by simp, fun u k ↦ ?_, by norm_num⟩
  simp only [mul_one]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ norm_nonneg _

open scoped Matrix.Norms.L2Operator in
/-- **Witness at a nonzero covariance and a nonzero element** for
`replicaExpectation_exp_eq_exp_tsum_connectedTree_of_rootBound`: at one mode, `G = 1/8`,
`V = ψ̄ψ`, `γ = 1/2`, `α = 1/8`, unit weights and `M_V 2 = 1`, `M_V p = 0` otherwise, every
hypothesis holds (`α (1 + γ)² M_V 2 = 9/32 ≤ 1/2`). -/
theorem replicaExpectation_exp_eq_exp_tsum_connectedTree_of_rootBound_witness_unit :
    ι ℂ (Pi.single (toLex ((), 1)) 1 : Unit ×ₗ Fin 2 → ℂ) *
        ι ℂ (Pi.single (toLex ((), 0)) 1 : Unit ×ₗ Fin 2 → ℂ) ≠ 0 ∧
      ι ℂ (Pi.single (toLex ((), 1)) 1 : Unit ×ₗ Fin 2 → ℂ) *
          ι ℂ (Pi.single (toLex ((), 0)) 1 : Unit ×ₗ Fin 2 → ℂ) ∈
        CliffordAlgebra.even (0 : QuadraticForm ℂ (Unit ×ₗ Fin 2 → ℂ)) ∧
      (Pi.basisFun ℂ (Unit ×ₗ Fin 2)).ExteriorAlgebra.repr
          (ι ℂ (Pi.single (toLex ((), 1)) 1 : Unit ×ₗ Fin 2 → ℂ) *
            ι ℂ (Pi.single (toLex ((), 0)) 1 : Unit ×ₗ Fin 2 → ℂ)) ∅ = 0 ∧
      ‖(Matrix.of fun _ _ : Unit ↦ (((1 / 8 : ℝ)) : ℂ))‖ ≤ (1 / 2 : ℝ) ^ 2 ∧
      (∀ x : Unit, ∑ z : Unit, ‖(Matrix.of fun _ _ : Unit ↦ (((1 / 8 : ℝ)) : ℂ)) x z‖ * (1 : ℝ) ≤
        1 / 8) ∧
      (∀ u k, ∑ S ∈ univ.filter (fun S : Finset (Unit ×ₗ Fin 2) ↦ u ∈ S ∧ #S = k),
        ‖(Pi.basisFun ℂ (Unit ×ₗ Fin 2)).ExteriorAlgebra.repr
          (ι ℂ (Pi.single (toLex ((), 1)) 1 : Unit ×ₗ Fin 2 → ℂ) *
            ι ℂ (Pi.single (toLex ((), 0)) 1 : Unit ×ₗ Fin 2 → ℂ)) S‖ * (1 : ℝ) ≤
          if k = 2 then (1 : ℝ) * 1 else 0) ∧
      (1 / 8 : ℝ) * ∑ q ∈ Icc 1 (Fintype.card (Unit ×ₗ Fin 2)),
        (1 + 1 / 2 : ℝ) ^ q * (if q = 2 then (1 : ℝ) * 1 else 0) ≤ 1 / 2 := by
  have hne : (∅ : Finset (Unit ×ₗ Fin 2)) ≠ univ := fun h ↦ by
    have hc := congrArg Finset.card h
    rw [card_empty, card_univ, card_unit_lex_fin_two] at hc
    exact absurd hc (by norm_num)
  have h8 : ‖(((1 / 8 : ℝ)) : ℂ)‖ = 1 / 8 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  refine ⟨fun h ↦ ?_, mem_even_of_mem_exteriorPower_two (ι_mul_ι_mem_exteriorPower _ _), ?_, ?_,
    fun x ↦ ?_, fun u k ↦ ?_, ?_⟩
  · have h1 := basis_repr_unit_ι_mul_ι univ
    rw [h, map_zero, Finsupp.zero_apply, ite_eq_left rfl] at h1
    norm_num at h1
  · rw [basis_repr_unit_ι_mul_ι, ite_eq_right hne]
  · rw [Matrix.l2_opNorm_of_unit, h8]
    norm_num
  · rw [Fintype.sum_unique, Matrix.of_apply, h8]
    norm_num
  · exact sum_filter_mul_le_of_eq_ite_univ norm_basis_repr_unit_ι_mul_ι zero_le_one zero_le_one u k
  · rw [sum_Icc_card_unit_lex_fin_two]
    norm_num

end Copies

section Density

variable {κ : Type*} [Fintype κ] [LinearOrder κ] [DecidableEq κ]

open Nat in
open scoped Matrix.Norms.L2Operator in
/-- **The Gaussian factor and the tree logarithm of a Berezin density**: for `det D` a unit, the
covariance `D⁻¹` with `‖D⁻¹‖ ≤ γ²` and row and column sums at most `α` in an edge weight `E ≥ 1`
(`γ, α ≥ 0`), and an even interaction `V` whose part `V₊ = -ψ̄ (A - D) ψ + V - V₀` without its
scalar part `V₀` has nonnegative per-degree bounds `M_p` of `∑_{S ∋ u, #S = p} ‖(V₊)_S‖ w_δ(S)`
(`w_δ ≥ 1`) with the smallness `α ∑_p (1 + γ)^p M_p ≤ 1/2`:
`(det D₀)⁻¹ e^c ∫ e^{-ψ̄ A ψ} e^V = e^c (det D / det D₀) exp (V₀ + ∑_{n ≥ 1} T_n(V₊, …, V₊) / n!)`,
`T_n` the connected tree functionals of the covariance `D⁻¹` (no hypothesis on `D₀`: both sides
vanish when `det D₀ = 0`). -/
theorem berezinDensity_eq_exp_mul_exp_tsum_connectedTree (D₀ A D : Matrix κ κ ℂ)
    (hD : IsUnit D.det) (c : ℂ) (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) 1)
    (e : ∀ n : ℕ, ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ) {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hG : ‖D⁻¹‖ ≤ γ ^ 2) (E : κ → κ → ℝ) (hE1 : ∀ x z, 1 ≤ E x z)
    (hrow : ∀ x, ∑ z, ‖D⁻¹ x z‖ * E x z ≤ α) (hcol : ∀ z, ∑ x, ‖D⁻¹ x z‖ * E x z ≤ α)
    (wδ : Finset (κ ×ₗ Fin 2) → ℝ) (hwδ1 : ∀ S, 1 ≤ wδ S) (MV : ℕ → ℝ) (hMV0 : ∀ k, 0 ≤ MV k)
    (hMV : ∀ u k, ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
      ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr (gaussianForm (A - D) +
        WeightedEven.val _ 1 V - algebraMap ℂ _ (algebraMapInv (WeightedEven.val _ 1 V))) S‖ *
          wδ S ≤ MV k)
    (hsmall : α * ∑ q ∈ Icc 1 (Fintype.card (κ ×ₗ Fin 2)), (1 + γ) ^ q * MV q ≤ 1 / 2) :
    berezinDensity D₀ A c V = Complex.exp c * (D.det / D₀.det) *
      Complex.exp (algebraMapInv (WeightedEven.val _ 1 V) + ∑' n, connectedTree D⁻¹ (e (n + 1))
        (fun _ ↦ gaussianForm (A - D) + WeightedEven.val _ 1 V -
          algebraMap ℂ _ (algebraMapInv (WeightedEven.val _ 1 V))) / (n + 1)!) := by
  have hxv : WeightedEven.val _ 1 (WeightedEven.gaussianFormEven 1 (A - D) +
      WeightedEven.reweight _ 1 1 V) = gaussianForm (A - D) + WeightedEven.val _ 1 V := by
    rw [map_add, WeightedEven.val_gaussianFormEven, WeightedEven.val_reweight]
  have hx0 : algebraMapInv (gaussianForm (A - D) + WeightedEven.val _ 1 V) =
      algebraMapInv (WeightedEven.val _ 1 V) := by
    rw [map_add, algebraMapInv_gaussianForm, zero_add]
  have hsm : ∀ (r : ℂ) (y : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)),
      gaussianExpectation D (r • y) = r * gaussianExpectation D y := fun r y ↦ by
    rw [gaussianExpectation, gaussianExpectation, mul_smul_comm, map_smul, smul_eq_mul,
      mul_div_assoc]
  have hVe : gaussianForm (A - D) + WeightedEven.val _ 1 V -
      algebraMap ℂ _ (algebraMapInv (WeightedEven.val _ 1 V)) ∈
        CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)) :=
    Subalgebra.sub_mem _ (Subalgebra.add_mem _
      (mem_even_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower _))
      (WeightedEven.val_mem_even _ _ V)) (Subalgebra.algebraMap_mem _ _)
  have hV0 : (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr (gaussianForm (A - D) +
      WeightedEven.val _ 1 V - algebraMap ℂ _ (algebraMapInv (WeightedEven.val _ 1 V))) ∅ = 0 := by
    rw [repr_empty_eq_algebraMapInv, map_sub, hx0, algebraMap_leftInverse, sub_self]
  rw [berezinDensity_eq_mul_gaussianExpectation D₀ A D hD.ne_zero c V (w := 1),
    WeightedEven.val_exp_eq_exp_smul_exp, hxv, hx0, hsm,
    gaussianExpectation_eq_replicaExpectation_inv hD,
    replicaExpectation_exp_eq_exp_tsum_connectedTree_of_rootBound D⁻¹ e hVe hV0 hγ hα hG E hE1
      hrow hcol wδ hwδ1 MV hMV0 (fun u k ↦ by convert hMV u k) hsmall, Complex.exp_add]

open Nat in
open scoped Matrix.Norms.L2Operator in
/-- **The Gaussian factor and the tree logarithm of a Berezin density, in the tree root norm**:
`berezinDensity_eq_exp_mul_exp_tsum_connectedTree` with the per-degree bounds given by the rooted
tree norm, `ρ(V₊; w_δ) ≤ r̄` at `h = 1 + γ`, and the smallness `α r̄ ≤ 1/2`. -/
theorem berezinDensity_eq_exp_mul_exp_tsum_connectedTree_of_treeRootNorm (D₀ A D : Matrix κ κ ℂ)
    (hD : IsUnit D.det) (c : ℂ) (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) 1)
    (e : ∀ n : ℕ, ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ) {γ α rbar : ℝ} (hγ : 0 ≤ γ)
    (hα : 0 ≤ α) (hG : ‖D⁻¹‖ ≤ γ ^ 2) (E : κ → κ → ℝ) (hE1 : ∀ x z, 1 ≤ E x z)
    (hrow : ∀ x, ∑ z, ‖D⁻¹ x z‖ * E x z ≤ α) (hcol : ∀ z, ∑ x, ‖D⁻¹ x z‖ * E x z ≤ α)
    (wδ : Finset (κ ×ₗ Fin 2) → ℝ) (hwδ1 : ∀ S, 1 ≤ wδ S)
    (hρ : treeRootNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (1 + γ) wδ (gaussianForm (A - D) +
      WeightedEven.val _ 1 V - algebraMap ℂ _ (algebraMapInv (WeightedEven.val _ 1 V))) ≤ rbar)
    (hsmall : α * rbar ≤ 1 / 2) :
    berezinDensity D₀ A c V = Complex.exp c * (D.det / D₀.det) *
      Complex.exp (algebraMapInv (WeightedEven.val _ 1 V) + ∑' n, connectedTree D⁻¹ (e (n + 1))
        (fun _ ↦ gaussianForm (A - D) + WeightedEven.val _ 1 V -
          algebraMap ℂ _ (algebraMapInv (WeightedEven.val _ 1 V))) / (n + 1)!) := by
  set Vp : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ) := gaussianForm (A - D) + WeightedEven.val _ 1 V -
    algebraMap ℂ _ (algebraMapInv (WeightedEven.val _ 1 V))
  obtain ⟨MV, hMVd⟩ : ∃ MV : ℕ → ℝ, ∀ q, MV q = ⨆ u : κ ×ₗ Fin 2,
      ∑ S ∈ univ.filter (fun S : Finset (κ ×ₗ Fin 2) ↦ u ∈ S ∧ #S = q),
        ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr Vp S‖ * wδ S := ⟨_, fun _ ↦ rfl⟩
  have hMV0 : ∀ q, 0 ≤ MV q := fun q ↦ by
    rw [hMVd]
    exact Real.iSup_nonneg fun u ↦ sum_nonneg fun S _ ↦ mul_nonneg (norm_nonneg _)
      (zero_le_one.trans (hwδ1 S))
  have hMV : ∀ u q, ∑ S ∈ univ.filter (fun S : Finset (κ ×ₗ Fin 2) ↦ u ∈ S ∧ #S = q),
      ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr Vp S‖ * wδ S ≤ MV q := fun u q ↦ by
    rw [hMVd]
    exact le_ciSup (f := fun u : κ ×ₗ Fin 2 ↦
      ∑ S ∈ univ.filter (fun S : Finset (κ ×ₗ Fin 2) ↦ u ∈ S ∧ #S = q),
        ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr Vp S‖ * wδ S)
      (Set.finite_range _).bddAbove u
  have heq : ∑ q ∈ Icc 1 (Fintype.card (κ ×ₗ Fin 2)), (1 + γ) ^ q * MV q =
      treeRootNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (1 + γ) wδ Vp := by
    rw [treeRootNorm_eq_sum_Icc]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [hMVd]
    congr 1
    refine iSup_congr fun u ↦ ?_
    refine Finset.sum_congr (Finset.ext fun S ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  have hsm : α * ∑ q ∈ Icc 1 (Fintype.card (κ ×ₗ Fin 2)), (1 + γ) ^ q * MV q ≤ 1 / 2 := by
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hρ hα).trans hsmall
  exact berezinDensity_eq_exp_mul_exp_tsum_connectedTree D₀ A D hD c V e hγ hα hG E hE1 hrow hcol
    wδ hwδ1 MV hMV0 hMV hsm

/-- **Witness at nonzero data** for `berezinDensity_eq_exp_mul_exp_tsum_connectedTree`: at one
mode, `A = D = 8` and the interaction `ψ̄ψ`, `det D` is a unit, the covariance is `D⁻¹ = 1/8` and
`V₊ = ψ̄ψ`, so the remaining hypotheses are those of
`replicaExpectation_exp_eq_exp_tsum_connectedTree_of_rootBound_witness_unit`. -/
theorem berezinDensity_eq_exp_mul_exp_tsum_connectedTree_witness_unit :
    IsUnit (Matrix.of fun _ _ : Unit ↦ (8 : ℂ)).det ∧
      (Matrix.of fun _ _ : Unit ↦ (8 : ℂ))⁻¹ = (Matrix.of fun _ _ ↦ (((1 / 8 : ℝ)) : ℂ)) ∧
      gaussianForm ((Matrix.of fun _ _ : Unit ↦ (8 : ℂ)) - Matrix.of fun _ _ ↦ (8 : ℂ)) +
          ι ℂ (Pi.single (toLex ((), 1)) 1 : Unit ×ₗ Fin 2 → ℂ) *
            ι ℂ (Pi.single (toLex ((), 0)) 1 : Unit ×ₗ Fin 2 → ℂ) -
          algebraMap ℂ _ (algebraMapInv (ι ℂ (Pi.single (toLex ((), 1)) 1 : Unit ×ₗ Fin 2 → ℂ) *
            ι ℂ (Pi.single (toLex ((), 0)) 1 : Unit ×ₗ Fin 2 → ℂ))) =
        ι ℂ (Pi.single (toLex ((), 1)) 1 : Unit ×ₗ Fin 2 → ℂ) *
          ι ℂ (Pi.single (toLex ((), 0)) 1 : Unit ×ₗ Fin 2 → ℂ) := by
  refine ⟨?_, ?_, by simp [gaussianForm, algebraMapInv]⟩
  · rw [Matrix.det_unique, Matrix.of_apply]
    exact isUnit_iff_ne_zero.2 (by norm_num)
  · refine Matrix.inv_eq_left_inv ?_
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, Matrix.of_apply,
      Subsingleton.elim i j, Matrix.one_apply_eq]
    push_cast
    norm_num

end Density

end ExteriorAlgebra

/-- info: 'ExteriorAlgebra.gaussianExpectation_eq_replicaExpectation_inv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.gaussianExpectation_eq_replicaExpectation_inv

/-- info: 'ExteriorAlgebra.gaussianForm_eq_neg_sum_barredRows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.gaussianForm_eq_neg_sum_barredRows

/-- info: 'ExteriorAlgebra.replicaExpectation_exp_eq_exp_tsum_connectedTree_of_rootBound' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.replicaExpectation_exp_eq_exp_tsum_connectedTree_of_rootBound

/-- info: 'ExteriorAlgebra.replicaExpectation_exp_eq_exp_tsum_connectedTree_of_rootBound_witness'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.replicaExpectation_exp_eq_exp_tsum_connectedTree_of_rootBound_witness

/-- info:
'ExteriorAlgebra.replicaExpectation_exp_eq_exp_tsum_connectedTree_of_rootBound_witness_unit'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  ExteriorAlgebra.replicaExpectation_exp_eq_exp_tsum_connectedTree_of_rootBound_witness_unit

/-- info: 'ExteriorAlgebra.berezinDensity_eq_exp_mul_exp_tsum_connectedTree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.berezinDensity_eq_exp_mul_exp_tsum_connectedTree

/-- info:
'ExteriorAlgebra.berezinDensity_eq_exp_mul_exp_tsum_connectedTree_of_treeRootNorm' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.berezinDensity_eq_exp_mul_exp_tsum_connectedTree_of_treeRootNorm

/-- info: 'ExteriorAlgebra.berezinDensity_eq_exp_mul_exp_tsum_connectedTree_witness_unit' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.berezinDensity_eq_exp_mul_exp_tsum_connectedTree_witness_unit
