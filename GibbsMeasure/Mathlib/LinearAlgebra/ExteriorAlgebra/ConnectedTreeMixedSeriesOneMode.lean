/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeMixedSeries
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeMultilinear
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeOneMode

/-!
# The series with one or two marked elements at one mode

A datum for `ExteriorAlgebra.sum_range_inv_factorial_mul_norm_connectedTree_mixed_le`: one mode
with covariance `g` and the elements `a ψ̄ψ`, `b ψ̄ψ`, `c ψ̄ψ`, `v ψ̄ψ`. The file owns

* `ExteriorAlgebra.connectedTree_smul_univ`: `T_n` is homogeneous in all its arguments;
* the coefficients of `ψ̄ψ` in the monomial basis and the sums of a function of the subsets of the
  two generators that is supported at the full set;
* `ExteriorAlgebra.sum_range_three_norm_connectedTree_mixed_unit`: at the datum every hypothesis
  of the bound holds, the partial sum of the terms with `n ≤ 2` vertices is
  `|a| |g| + (|a| |v| + |b| |c|) |g|²` and the bound is `4 (1 + γ)² |a| + 4 α (1 + γ)⁴ |b| |c|`.

The datum has one site: the distance of the covariance and the weight `w_δ` are trivial, and the
decay factor `e^{-ϑ₀ D}` is seen only through the distances `p`, `p'` of the site to the two
blocks, `D = p + p'`, where the weights `e^{ϑ₀ p}`, `e^{ϑ₀ p'}` cancel it exactly. The terms with
three or more vertices are not in the partial sum.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator in
/-- The operator norm of a `1 × 1` matrix is the norm of its entry. -/
theorem Matrix.l2_opNorm_of_unit (g : ℂ) : ‖(Matrix.of fun _ _ : Unit ↦ g)‖ = ‖g‖ := by
  have h : (Matrix.of fun _ _ : Unit ↦ g) = Matrix.diagonal fun _ ↦ g := by
    ext i j
    rw [Subsingleton.elim j i]
    simp
  rw [h, Matrix.l2_opNorm_diagonal, pi_norm_const]

namespace ExteriorAlgebra

/-- **`T_n` is homogeneous in all its arguments**:
`T_n(c_1 F_1, …, c_n F_n) = (∏_i c_i) T_n(F_1, …, F_n)`. -/
theorem connectedTree_smul_univ {X : Type*} [Fintype X] [LinearOrder X] (G : Matrix X X ℂ)
    {n : ℕ} (e : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ) (c : Fin n → ℂ)
    (F : Fin n → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) :
    connectedTree G e (fun i ↦ c i • F i) = (∏ i, c i) * connectedTree G e F :=
  (connectedTreeMultilinearMap G e).map_smul_univ c F

/-! ### The two generators of one mode -/

/-- One mode has two generators. -/
theorem card_unit_lex_fin_two : Fintype.card (Unit ×ₗ Fin 2) = 2 := by
  rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]

/-- **The coefficients of `ψ̄ψ` at one mode** in the monomial basis: `-1` at the full set of the
two generators and `0` elsewhere. -/
theorem basis_repr_unit_ι_mul_ι (S : Finset (Unit ×ₗ Fin 2)) :
    (Pi.basisFun ℂ (Unit ×ₗ Fin 2)).ExteriorAlgebra.repr
      (ι ℂ (Pi.single (toLex ((), 1)) 1 : Unit ×ₗ Fin 2 → ℂ) *
        ι ℂ (Pi.single (toLex ((), 0)) 1 : Unit ×ₗ Fin 2 → ℂ)) S =
      if S = univ then -1 else 0 := by
  have h01 : (toLex ((), (0 : Fin 2)) : Unit ×ₗ Fin 2) < toLex ((), 1) :=
    Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, Fin.zero_lt_one⟩)
  have huniv : ∀ s : Finset (Unit ×ₗ Fin 2), toLex ((), (0 : Fin 2)) ∈ s →
      toLex ((), (1 : Fin 2)) ∈ s → s = univ := fun s h0 h1 ↦ eq_univ_iff_forall.2 fun q ↦ by
    obtain ⟨⟨u, i⟩, rfl⟩ := toLex.surjective q
    fin_cases i
    exacts [h0, h1]
  have hb : ι ℂ ((Pi.basisFun ℂ (Unit ×ₗ Fin 2)) (toLex ((), 0))) *
      ι ℂ ((Pi.basisFun ℂ (Unit ×ₗ Fin 2)) (toLex ((), 1))) =
      (Pi.basisFun ℂ (Unit ×ₗ Fin 2)).ExteriorAlgebra univ := by
    have h1 := ι_mul_basis_of_forall_lt (Pi.basisFun ℂ (Unit ×ₗ Fin 2))
      (j := toLex ((), (1 : Fin 2))) (s := ∅) (by simp)
    rw [basis_empty, mul_one] at h1
    rw [h1]
    refine (ι_mul_basis_of_forall_lt (Pi.basisFun ℂ (Unit ×ₗ Fin 2)) (fun i hi ↦ ?_)).trans ?_
    · rcases mem_insert.1 hi with rfl | hi
      · exact h01
      · exact absurd hi (by simp)
    · exact congrArg (fun s ↦ (Pi.basisFun ℂ (Unit ×ₗ Fin 2)).ExteriorAlgebra s)
        (huniv _ (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)))
  rw [Pi.basisFun_apply, Pi.basisFun_apply] at hb
  have hneg : ι ℂ (Pi.single (toLex ((), 1)) 1 : Unit ×ₗ Fin 2 → ℂ) *
      ι ℂ (Pi.single (toLex ((), 0)) 1 : Unit ×ₗ Fin 2 → ℂ) =
      -(ι ℂ (Pi.single (toLex ((), 0)) 1 : Unit ×ₗ Fin 2 → ℂ) *
        ι ℂ (Pi.single (toLex ((), 1)) 1 : Unit ×ₗ Fin 2 → ℂ)) :=
    eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
  rw [hneg, hb, map_neg, Module.Basis.repr_self, Finsupp.neg_apply, Finsupp.single_apply]
  by_cases h : S = univ
  · simp [h]
  · have h' : ¬ (univ : Finset (Unit ×ₗ Fin 2)) = S := fun h' ↦ h h'.symm
    simp [h, h']

/-- The norms of the coefficients of `ψ̄ψ` at one mode: `1` at the full set, `0` elsewhere. -/
theorem norm_basis_repr_unit_ι_mul_ι (S : Finset (Unit ×ₗ Fin 2)) :
    ‖(Pi.basisFun ℂ (Unit ×ₗ Fin 2)).ExteriorAlgebra.repr
      (ι ℂ (Pi.single (toLex ((), 1)) 1 : Unit ×ₗ Fin 2 → ℂ) *
        ι ℂ (Pi.single (toLex ((), 0)) 1 : Unit ×ₗ Fin 2 → ℂ)) S‖ =
      if S = univ then 1 else 0 := by
  rw [basis_repr_unit_ι_mul_ι]
  split_ifs <;> simp

/-- A function of the subsets of the two generators of one mode supported at the full set: its
sum over the subsets of size `k` containing a generator, with a constant weight `w`, is at most
its value times `w` for `k = 2` and vanishes otherwise. -/
theorem sum_filter_mul_le_of_eq_ite_univ {f : Finset (Unit ×ₗ Fin 2) → ℝ} {m : ℝ}
    (hf : ∀ S, f S = if S = univ then m else 0) (hm : 0 ≤ m) {w : ℝ} (hw : 0 ≤ w)
    (u : Unit ×ₗ Fin 2) (k : ℕ) :
    ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k), f S * w ≤ if k = 2 then m * w else 0 := by
  have hf0 : ∀ S, 0 ≤ f S * w := fun S ↦ by
    rw [hf S]
    split_ifs
    exacts [mul_nonneg hm hw, by simp]
  by_cases hk : k = 2
  · have hle : ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k), f S * w ≤ ∑ S, f S * w :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ ↦ hf0 S
    have hall : ∑ S, f S * w = m * w := by
      rw [sum_eq_single (univ : Finset (Unit ×ₗ Fin 2)) (fun S _ hS ↦ by simp [hf S, hS])
        (fun h ↦ absurd (mem_univ _) h), hf univ]
      simp
    subst hk
    rw [hall] at hle
    simpa using hle
  · have hz : ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k), f S * w = 0 :=
      sum_eq_zero fun S hS ↦ by
        have hSne : S ≠ univ := fun h ↦ hk (by
          rw [← (mem_filter.1 hS).2.2, h, card_univ, card_unit_lex_fin_two])
        simp [hf S, hSne]
    simp [hz, hk]

/-- A function of the subsets of the two generators of one mode supported at the full set: its
sum with the factors `#S (1 + γ)^{#S}` and a constant weight `w`. -/
theorem sum_card_mul_pow_mul_of_eq_ite_univ {f : Finset (Unit ×ₗ Fin 2) → ℝ} {m : ℝ}
    (hf : ∀ S, f S = if S = univ then m else 0) (γ w : ℝ) :
    ∑ S, (#S : ℝ) * (1 + γ) ^ #S * (f S * w) = 2 * (1 + γ) ^ 2 * (m * w) := by
  rw [sum_eq_single (univ : Finset (Unit ×ₗ Fin 2)) (fun S _ hS ↦ by simp [hf S, hS])
    (fun h ↦ absurd (mem_univ _) h), hf univ, card_univ, card_unit_lex_fin_two]
  simp

/-- The sum over the degrees of one mode of a sequence supported at degree two. -/
theorem sum_Icc_card_unit_lex_fin_two (γ m : ℝ) :
    ∑ q ∈ Icc 1 (Fintype.card (Unit ×ₗ Fin 2)), (1 + γ) ^ q * (if q = 2 then m else 0) =
      (1 + γ) ^ 2 * m := by
  rw [card_unit_lex_fin_two, sum_eq_single 2 (fun q _ hq ↦ by simp [hq])
    (fun h ↦ absurd (mem_Icc.2 ⟨by norm_num, le_rfl⟩) h)]
  simp

/-! ### The datum -/

open scoped Matrix.Norms.L2Operator in
/-- **The series with one or two marked elements at one mode.** For one mode with covariance `g`,
`Q = ψ̄ψ`, `A = a Q`, `B = b Q`, `C = c Q`, `V = v Q`, the distance `d = 0`, the distances `p`,
`p'` of the site to two blocks, `D = p + p'`, the weights `w_P = e^{ϑ₀ p}`, `w_{P'} = e^{ϑ₀ p'}`,
`w_δ = 1` and the bounds `M_C = |c| e^{ϑ₀ p'}`, `M_V = |v|` at degree two, with `|g| ≤ γ²`,
`0 ≤ γ`, `0 ≤ ϑ₀`, `|g| ≤ α` and `α (1 + γ)² |v| ≤ 1/2`: every hypothesis of
`sum_range_inv_factorial_mul_norm_connectedTree_mixed_le` holds, its left side at `K = 3` is
`|a| |g| + (|a| |v| + |b| |c|) |g|²` and its right side is
`4 (1 + γ)² |a| + 4 α (1 + γ)⁴ |b| |c|`. -/
theorem sum_range_three_norm_connectedTree_mixed_unit (g a b c v : ℂ) {γ α ϑ₀ p p' : ℝ}
    (hγ : 0 ≤ γ) (hg : ‖g‖ ≤ γ ^ 2) (hgα : ‖g‖ ≤ α) (hϑ₀ : 0 ≤ ϑ₀)
    (hv : α * ((1 + γ) ^ 2 * ‖v‖) ≤ 1 / 2)
    (e : ∀ n, ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
    {G : Matrix Unit Unit ℂ} (hGd : G = Matrix.of fun _ _ ↦ g)
    {Q A B C V : ExteriorAlgebra ℂ (Unit ×ₗ Fin 2 → ℂ)}
    (hQ : Q = ι ℂ (Pi.single (toLex ((), 1)) 1 : Unit ×ₗ Fin 2 → ℂ) *
      ι ℂ (Pi.single (toLex ((), 0)) 1 : Unit ×ₗ Fin 2 → ℂ))
    (hAd : A = a • Q) (hBd : B = b • Q) (hCd : C = c • Q) (hVd : V = v • Q)
    {d : Unit → Unit → ℝ} (hdd : d = fun _ _ ↦ 0) {dP dP' : Unit → ℝ} (hdP : dP = fun _ ↦ p)
    (hdP' : dP' = fun _ ↦ p') {D : ℝ} (hDd : D = p + p')
    {wP wP' wδ : Finset (Unit ×ₗ Fin 2) → ℝ} (hwPd : wP = fun _ ↦ Real.exp (ϑ₀ * p))
    (hwP'd : wP' = fun _ ↦ Real.exp (ϑ₀ * p')) (hwδd : wδ = fun _ ↦ 1) {MC MV : ℕ → ℝ}
    (hMCd : MC = fun k ↦ if k = 2 then ‖c‖ * Real.exp (ϑ₀ * p') else 0)
    (hMVd : MV = fun k ↦ if k = 2 then ‖v‖ else 0) :
    (0 ≤ γ ∧ 0 ≤ α ∧ ‖G‖ ≤ γ ^ 2 ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = d y x) ∧
      (∀ x y z, d x z ≤ d x y + d y z) ∧ 0 ≤ ϑ₀ ∧
      (∀ x, ∑ z, ‖G x z‖ * Real.exp (ϑ₀ * d x z) ≤ α) ∧
      (∀ z, ∑ x, ‖G x z‖ * Real.exp (ϑ₀ * d x z) ≤ α) ∧
      (∀ x x', D ≤ dP x + d x x' + dP' x') ∧ (∀ S, 0 ≤ wP S) ∧ (∀ S, 0 ≤ wP' S) ∧
      (∀ S, 1 ≤ wδ S) ∧ (∀ S, ∀ q ∈ S, Real.exp (ϑ₀ * dP (ofLex q).1) ≤ wP S) ∧
      (∀ S, ∀ q ∈ S, Real.exp (ϑ₀ * dP' (ofLex q).1) ≤ wP' S) ∧
      (∀ S, ∀ q ∈ S, ∀ q' ∈ S, Real.exp (ϑ₀ * d (ofLex q).1 (ofLex q').1) ≤ wδ S) ∧
      (∀ k, 0 ≤ MC k) ∧ (∀ k, 0 ≤ MV k) ∧
      (∀ u k, ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
        ‖(Pi.basisFun ℂ (Unit ×ₗ Fin 2)).ExteriorAlgebra.repr C S‖ * wP' S ≤ MC k) ∧
      (∀ u k, ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
        ‖(Pi.basisFun ℂ (Unit ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖ * wδ S ≤ MV k) ∧
      (Pi.basisFun ℂ (Unit ×ₗ Fin 2)).ExteriorAlgebra.repr A ∅ = 0 ∧
      α * ∑ q ∈ Icc 1 (Fintype.card (Unit ×ₗ Fin 2)), (1 + γ) ^ q * MV q ≤ 1 / 2) ∧
    ∑ n ∈ range 3, (n.factorial : ℝ)⁻¹ *
        (∑ i : Fin n, ‖connectedTree G (e n) (Function.update (fun _ ↦ V) i A)‖ +
          ∑ i : Fin n, ∑ j ∈ univ.erase i,
            ‖connectedTree G (e n) (Function.update (Function.update (fun _ ↦ V) j C) i B)‖) =
      ‖a‖ * ‖g‖ + (‖a‖ * ‖v‖ + ‖b‖ * ‖c‖) * ‖g‖ ^ 2 ∧
    2 * ∑ S, (#S : ℝ) * (1 + γ) ^ #S *
          ‖(Pi.basisFun ℂ (Unit ×ₗ Fin 2)).ExteriorAlgebra.repr A S‖ +
        2 * α * (∑ S, (#S : ℝ) * (1 + γ) ^ #S *
            (‖(Pi.basisFun ℂ (Unit ×ₗ Fin 2)).ExteriorAlgebra.repr B S‖ * wP S)) *
          (∑ q ∈ Icc 1 (Fintype.card (Unit ×ₗ Fin 2)), (1 + γ) ^ q * MC q) *
            Real.exp (-(ϑ₀ * D)) =
      4 * (1 + γ) ^ 2 * ‖a‖ + 4 * α * (1 + γ) ^ 4 * ‖b‖ * ‖c‖ := by
  subst hAd hBd hCd hVd hGd hdd hdP hdP' hDd hwPd hwP'd hwδd hMCd hMVd
  have hα0 : 0 ≤ α := (norm_nonneg g).trans hgα
  have hrQ : ∀ S, ‖(Pi.basisFun ℂ (Unit ×ₗ Fin 2)).ExteriorAlgebra.repr Q S‖ =
      if S = univ then 1 else 0 := fun S ↦ by
    rw [hQ]
    exact norm_basis_repr_unit_ι_mul_ι S
  have hrz : ∀ (z : ℂ) S, ‖(Pi.basisFun ℂ (Unit ×ₗ Fin 2)).ExteriorAlgebra.repr (z • Q) S‖ =
      if S = univ then ‖z‖ else 0 := fun z S ↦ by
    rw [map_smul, Finsupp.smul_apply, norm_smul, hrQ S, mul_ite, mul_one, mul_zero]
  have hQ0 : (Pi.basisFun ℂ (Unit ×ₗ Fin 2)).ExteriorAlgebra.repr Q ∅ = 0 := by
    rw [hQ]
    exact basis_repr_eq_zero_of_mem_exteriorPower (Pi.basisFun ℂ (Unit ×ₗ Fin 2))
      (ι_mul_ι_mem_exteriorPower _ _) (by simp)
  have h1 : connectedTree (Matrix.of fun _ _ : Unit ↦ g) (e 1) (fun _ ↦ Q) = -g := by
    rw [hQ]
    exact connectedTree_fin_one_unit_ι_mul_ι g (e 1)
  have h2 : connectedTree (Matrix.of fun _ _ : Unit ↦ g) (e 2) (fun _ ↦ Q) = -g ^ 2 := by
    rw [hQ]
    exact connectedTree_fin_two_unit_ι_mul_ι g (e 2)
  have hu1 : ∀ {n : ℕ} (i : Fin n) (x y : ℂ),
      Function.update (fun _ : Fin n ↦ x • Q) i (y • Q) =
        fun k ↦ Function.update (fun _ : Fin n ↦ x) i y k • Q := fun i x y ↦ funext fun k ↦ by
    rcases eq_or_ne k i with rfl | h
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  have hu2 : ∀ {n : ℕ} (i j : Fin n) (x y z : ℂ),
      Function.update (Function.update (fun _ : Fin n ↦ x • Q) j (y • Q)) i (z • Q) =
        fun k ↦ Function.update (Function.update (fun _ : Fin n ↦ x) j y) i z k • Q :=
    fun i j x y z ↦ funext fun k ↦ by
      rcases eq_or_ne k i with rfl | h
      · rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne h, Function.update_of_ne h, hu1]
  have hT : ∀ {n : ℕ} (cs : Fin n → ℂ),
      connectedTree (Matrix.of fun _ _ : Unit ↦ g) (e n) (fun k ↦ cs k • Q) =
        (∏ k, cs k) * connectedTree (Matrix.of fun _ _ : Unit ↦ g) (e n) (fun _ ↦ Q) :=
    fun cs ↦ connectedTree_smul_univ _ (e _) cs fun _ ↦ Q
  have P1 : ∀ i : Fin 1, ‖connectedTree (Matrix.of fun _ _ : Unit ↦ g) (e 1)
      (Function.update (fun _ ↦ v • Q) i (a • Q))‖ = ‖a‖ * ‖g‖ := fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [hu1, hT, h1, Fin.prod_univ_one, Function.update_self, norm_mul, norm_neg]
  have P20 : ‖connectedTree (Matrix.of fun _ _ : Unit ↦ g) (e 2)
      (Function.update (fun _ ↦ v • Q) 0 (a • Q))‖ = ‖a‖ * ‖v‖ * ‖g‖ ^ 2 := by
    rw [hu1, hT, h2, Fin.prod_univ_two, Function.update_self,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide), norm_mul, norm_mul, norm_neg,
      norm_pow]
  have P21 : ‖connectedTree (Matrix.of fun _ _ : Unit ↦ g) (e 2)
      (Function.update (fun _ ↦ v • Q) 1 (a • Q))‖ = ‖v‖ * ‖a‖ * ‖g‖ ^ 2 := by
    rw [hu1, hT, h2, Fin.prod_univ_two, Function.update_self,
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), norm_mul, norm_mul, norm_neg,
      norm_pow]
  have P301 : ‖connectedTree (Matrix.of fun _ _ : Unit ↦ g) (e 2)
      (Function.update (Function.update (fun _ ↦ v • Q) 1 (c • Q)) 0 (b • Q))‖ =
      ‖b‖ * ‖c‖ * ‖g‖ ^ 2 := by
    rw [hu2, hT, h2, Fin.prod_univ_two, Function.update_self,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide), Function.update_self, norm_mul,
      norm_mul, norm_neg, norm_pow]
  have P310 : ‖connectedTree (Matrix.of fun _ _ : Unit ↦ g) (e 2)
      (Function.update (Function.update (fun _ ↦ v • Q) 0 (c • Q)) 1 (b • Q))‖ =
      ‖c‖ * ‖b‖ * ‖g‖ ^ 2 := by
    rw [hu2, hT, h2, Fin.prod_univ_two, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      Function.update_self, Function.update_self, norm_mul, norm_mul, norm_neg, norm_pow]
  have h20 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h21 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have he1 : (univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  refine ⟨⟨hγ, hα0, ?_, fun _ _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ by simp, hϑ₀,
    fun _ ↦ by simpa using hgα, fun _ ↦ by simpa using hgα, fun _ _ ↦ by simp,
    fun _ ↦ (Real.exp_pos _).le, fun _ ↦ (Real.exp_pos _).le, fun _ ↦ le_rfl,
    fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ by simp,
    fun k ↦ show (0 : ℝ) ≤ if k = 2 then ‖c‖ * Real.exp (ϑ₀ * p') else 0 by
      split_ifs
      exacts [mul_nonneg (norm_nonneg _) (Real.exp_pos _).le, le_rfl],
    fun k ↦ show (0 : ℝ) ≤ if k = 2 then ‖v‖ else 0 by
      split_ifs
      exacts [norm_nonneg _, le_rfl],
    fun u k ↦ sum_filter_mul_le_of_eq_ite_univ (hrz c) (norm_nonneg c) (Real.exp_pos _).le u k,
    fun u k ↦ (sum_filter_mul_le_of_eq_ite_univ (hrz v) (norm_nonneg v) zero_le_one u k).trans_eq
      (by simp), ?_,
    (mul_le_mul_of_nonneg_left (sum_Icc_card_unit_lex_fin_two γ ‖v‖).le hα0).trans hv⟩, ?_, ?_⟩
  · rw [Matrix.l2_opNorm_of_unit]
    exact hg
  · rw [map_smul, Finsupp.smul_apply, hQ0, smul_zero]
  · rw [sum_range_succ, sum_range_succ, sum_range_one]
    simp only [Fin.sum_univ_zero, Fin.sum_univ_one, Fin.sum_univ_two, h20, h21, he1, sum_empty,
      sum_singleton, P1, P20, P21, P301, P310, Nat.factorial_zero, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat]
    ring
  · have hA1 := sum_card_mul_pow_mul_of_eq_ite_univ (hrz a) γ 1
    have hB1 := sum_card_mul_pow_mul_of_eq_ite_univ (hrz b) γ (Real.exp (ϑ₀ * p))
    have hC1 := sum_Icc_card_unit_lex_fin_two γ (‖c‖ * Real.exp (ϑ₀ * p'))
    simp only [mul_one] at hA1
    have hexp : Real.exp (ϑ₀ * p) * Real.exp (ϑ₀ * p') * Real.exp (-(ϑ₀ * (p + p'))) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add,
        show ϑ₀ * p + ϑ₀ * p' + -(ϑ₀ * (p + p')) = 0 by ring, Real.exp_zero]
    calc _ = 2 * (2 * (1 + γ) ^ 2 * ‖a‖) +
          2 * α * (2 * (1 + γ) ^ 2 * (‖b‖ * Real.exp (ϑ₀ * p))) *
            ((1 + γ) ^ 2 * (‖c‖ * Real.exp (ϑ₀ * p'))) * Real.exp (-(ϑ₀ * (p + p'))) := by
          rw [← hA1, ← hB1, ← hC1]
      _ = 4 * (1 + γ) ^ 2 * ‖a‖ + 4 * α * (1 + γ) ^ 4 * ‖b‖ * ‖c‖ *
            (Real.exp (ϑ₀ * p) * Real.exp (ϑ₀ * p') * Real.exp (-(ϑ₀ * (p + p')))) := by ring
      _ = _ := by rw [hexp, mul_one]

end ExteriorAlgebra
