/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.HolomorphicRemainderGradient

/-!
# The cubic part carrying a background defect, for the generators of any word

For every plaquette `p` of a set `P`, a site `x₀ p`, a word `ω p` and a unitary `B p`, the
half-sums
`C(Z) = ∑_{p ∈ P} ½ (τ ((T₄ - T₃)(i g_p) (B_p - 1)) + τ ((B_p⁻¹ - 1) (T₄ - T₃)(-i g_p^rev)))`
of the covariant generators `g_p` of `ω p` from `x₀ p`: homogeneity, smoothness, the Hessian bound
in a trace-dual seminorm and, when the links of `ω p` from `x₀ p` are those of `∂p` up to order,
the stencil bound `16 (d - 1) δ a² ν z` of the derivative at one link. These are the tools of
`HolomorphicRemainderGradient` for `x₀ p = p.site`, `ω p = squareWord p`, `B p = W(∂p)`, at any
cut of the plaquettes.

* `sum_halfSum_expProdTaylor_succ_sub_mul_smul_of_word`,
  `contDiff_sum_halfSum_expProdTaylor_sub_mul_of_word`: homogeneity and smoothness;
* `norm_fderiv_fderiv_cubicTerm_mul_sub_one_halfSum_le_seminorm_of_word`: the Hessian bound;
* `norm_fderiv_sum_halfSum_cubicTerm_mul_sub_one_single_le_of_stencil_of_word`: the stencil bound.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] [LinearOrder ι] (e : ι → X)
  (W : LatticeLink X ι → unitary A)

/-- The plaquette half-sums of the homogeneous parts `T_{k+1} - T_k` of the covariant
generators, with factors `B_p`, `B′_p`, are homogeneous of degree `k` over `ℂ`. -/
theorem sum_halfSum_expProdTaylor_succ_sub_mul_smul_of_word (τ : A →L[ℂ] ℂ)
    (P : Finset (LatticePlaquette X ι)) (x₀ : LatticePlaquette X ι → X)
    (ω : LatticePlaquette X ι → List (ι × Bool)) (B B' : LatticePlaquette X ι → A) (k : ℕ) (s : ℂ)
    (Z : LatticeLink X ι → A) :
    ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ ((List.expProdTaylor (k + 1) ((covPathGens e W (s • Z) (x₀ p) (ω p)).map
          (Complex.I • ·)) - List.expProdTaylor k ((covPathGens e W (s • Z) (x₀ p)
            (ω p)).map (Complex.I • ·))) * B p) +
        τ (B' p * (List.expProdTaylor (k + 1) ((covPathGens e W (s • Z) (x₀ p)
          (ω p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor k
            ((covPathGens e W (s • Z) (x₀ p) (ω p)).reverse.map
              ((-Complex.I) • ·))))) =
      s ^ k • ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ ((List.expProdTaylor (k + 1) ((covPathGens e W Z (x₀ p) (ω p)).map
            (Complex.I • ·)) - List.expProdTaylor k ((covPathGens e W Z (x₀ p)
              (ω p)).map (Complex.I • ·))) * B p) +
          τ (B' p * (List.expProdTaylor (k + 1) ((covPathGens e W Z (x₀ p)
            (ω p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor k
              ((covPathGens e W Z (x₀ p) (ω p)).reverse.map
                ((-Complex.I) • ·))))) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h1 : (covPathGens e W (s • Z) (x₀ p) (ω p)).map (Complex.I • ·) =
      ((covPathGens e W Z (x₀ p) (ω p)).map (Complex.I • ·)).map (s • ·) := by
    rw [covPathGens_smul, List.map_map, List.map_map]
    exact List.map_congr_left fun g _ ↦ smul_comm _ _ _
  have h2 : (covPathGens e W (s • Z) (x₀ p) (ω p)).reverse.map ((-Complex.I) • ·) =
      ((covPathGens e W Z (x₀ p) (ω p)).reverse.map ((-Complex.I) • ·)).map
        (s • ·) := by
    rw [covPathGens_smul, List.map_reverse, List.map_reverse, List.map_reverse, List.map_map,
      List.map_map]
    exact congrArg List.reverse (List.map_congr_left fun g _ ↦ smul_comm _ _ _)
  rw [h1, h2, List.expProdTaylor_succ_sub_map_smul s k,
    List.expProdTaylor_succ_sub_map_smul s k, smul_mul_assoc, mul_smul_comm, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- The plaquette half-sums of `T_n - T_m` of the covariant generators, with factors `B_p`,
`B′_p`, are `C^k` over `ℂ` on a finite lattice. -/
theorem contDiff_sum_halfSum_expProdTaylor_sub_mul_of_word [Fintype X] [Fintype ι] {k : WithTop ℕ∞}
    (τ : A →L[ℂ] ℂ) (P : Finset (LatticePlaquette X ι)) (x₀ : LatticePlaquette X ι → X)
    (ω : LatticePlaquette X ι → List (ι × Bool)) (B B' : LatticePlaquette X ι → A)
    (n m : ℕ) :
    ContDiff ℂ k fun Z : LatticeLink X ι → A ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ ((List.expProdTaylor n ((covPathGens e W Z (x₀ p) (ω p)).map
          (Complex.I • ·)) - List.expProdTaylor m ((covPathGens e W Z (x₀ p)
            (ω p)).map (Complex.I • ·))) * B p) +
        τ (B' p * (List.expProdTaylor n ((covPathGens e W Z (x₀ p) (ω p)).reverse.map
          ((-Complex.I) • ·)) - List.expProdTaylor m ((covPathGens e W Z (x₀ p)
            (ω p)).reverse.map ((-Complex.I) • ·))))) := by
  refine ContDiff.sum fun p _ ↦ contDiff_const.mul (ContDiff.add ?_ ?_)
  · obtain ⟨M, hM⟩ := (exists_clm_covPathGens_smul e W (x₀ p) (ω p) Complex.I).1
    simp only [hM]
    exact τ.contDiff.comp (((List.contDiff_expProdTaylor_clm n M).sub
      (List.contDiff_expProdTaylor_clm m M)).mul contDiff_const)
  · obtain ⟨M, hM⟩ := (exists_clm_covPathGens_smul e W (x₀ p) (ω p) (-Complex.I)).2
    simp only [hM]
    exact τ.contDiff.comp (contDiff_const.mul ((List.contDiff_expProdTaylor_clm n M).sub
      (List.contDiff_expProdTaylor_clm m M)))

/-- **The Hessian of the holomorphic cubic term times the background defect on complex fields, in
a trace-dual seminorm** (two marked directions, for the holomorphic half-sum; auxiliary toward
CMP 102b (189), NOT the source statement): in the setting of
`norm_fderiv_fderiv_quarticRemainder_halfSum_le_seminorm` (`ν` not necessarily continuous), the
curvature part of the cubic coefficient of the holomorphic plaquette terms,
`C(Z) = ∑_{p ∈ P} ½ (τ ((T₄ - T₃)(y) (W_p - 1)) + τ ((W_p⁻¹ - 1) (T₄ - T₃)(y′)))`, has at every
complex field `Y` and complex directions `h`, `k` the complex Hessian bound
`‖D²C(Y)[k][h]‖ ≤ ∑_{p ∈ P} ‖W_p - 1‖ (∑_{l ∈ ∂p} ν (h l)) |k|(∂p) |Y|(∂p)`
(`‖W_p⁻¹ - 1‖ = ‖W_p - 1‖`, `norm_coe_unitary_inv_sub_one`): the bound of the Hermitian chart
(`abs_fderiv_fderiv_cubicTerm_mul_le_seminorm` with `B_p = W_p - 1`) on the whole complexified
chart. -/
theorem norm_fderiv_fderiv_cubicTerm_mul_sub_one_halfSum_le_seminorm_of_word [Finite X] [Finite ι]
    {ν : Seminorm ℂ A} (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖) (τ : A →L[ℂ] ℂ) (hτ : ∀ a, ‖τ a‖ ≤ ν a)
    (P : Finset (LatticePlaquette X ι)) (x₀ : LatticePlaquette X ι → X)
    (ω : LatticePlaquette X ι → List (ι × Bool)) (B : LatticePlaquette X ι → unitary A)
    (Y h k : LatticeLink X ι → A) :
    ‖fderiv ℂ (fderiv ℂ fun Z : LatticeLink X ι → A ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ ((List.expProdTaylor 4 ((covPathGens e W Z (x₀ p) (ω p)).map
            (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W Z (x₀ p)
              (ω p)).map (Complex.I • ·))) *
                (((B p : unitary A) : A) - 1)) +
          τ (((((B p)⁻¹ : unitary A) : A) - 1) *
            (List.expProdTaylor 4 ((covPathGens e W Z (x₀ p) (ω p)).reverse.map
              ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W Z (x₀ p)
                (ω p)).reverse.map ((-Complex.I) • ·)))))) Y k h‖ ≤
      ∑ p ∈ P, ‖((B p : unitary A) : A) - 1‖ *
        ((pathLinks e (x₀ p) (ω p)).map fun l ↦ ν (h l)).sum *
          ((pathLinks e (x₀ p) (ω p)).map fun l ↦ ‖k l‖).sum *
            ((pathLinks e (x₀ p) (ω p)).map fun l ↦ ‖Y l‖).sum := by
  cases nonempty_fintype X
  cases nonempty_fintype ι
  refine (congrArg norm (ContDiffAt.restrictScalars_fderiv_fderiv_apply ℝ ?_ k h)).trans_le
    ?_
  · refine ContDiff.contDiffAt (ContDiff.sum fun p _ ↦ ?_)
    refine contDiff_const.mul (ContDiff.add ?_ ?_)
    · obtain ⟨M, hM⟩ := (exists_clm_covPathGens_smul e W (x₀ p) (ω p) Complex.I).1
      simp only [hM]
      exact τ.contDiff.comp (((List.contDiff_expProdTaylor_clm 4 M).sub
        (List.contDiff_expProdTaylor_clm 3 M)).mul contDiff_const)
    · obtain ⟨M, hM⟩ := (exists_clm_covPathGens_smul e W (x₀ p) (ω p) (-Complex.I)).2
      simp only [hM]
      exact τ.contDiff.comp (contDiff_const.mul ((List.contDiff_expProdTaylor_clm 4 M).sub
        (List.contDiff_expProdTaylor_clm 3 M)))
  rcases subsingleton_or_nontrivial A with hA | hA
  · have h0 : ∀ a : A, τ a = 0 := fun a ↦ by rw [Subsingleton.elim a 0, map_zero]
    refine (le_of_eq ?_).trans (Finset.sum_nonneg fun p _ ↦ ?_)
    · simp [h0]
    have h1 : 0 ≤ ((pathLinks e (x₀ p) (ω p)).map fun l ↦ ν (h l)).sum :=
      List.sum_nonneg fun a ha ↦ by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
        exact apply_nonneg ν _
    have h2 : 0 ≤ ((pathLinks e (x₀ p) (ω p)).map fun l ↦ ‖k l‖).sum :=
      List.sum_nonneg fun a ha ↦ by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
        exact norm_nonneg _
    have h3 : 0 ≤ ((pathLinks e (x₀ p) (ω p)).map fun l ↦ ‖Y l‖).sum :=
      List.sum_nonneg fun a ha ↦ by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
        exact norm_nonneg _
    positivity
  choose Mc hMc using fun p : LatticePlaquette X ι ↦
    exists_clm_covPathGens e W (x₀ p) (ω p)
  let M : LatticePlaquette X ι × Bool → List ((LatticeLink X ι → A) →L[ℝ] A) := fun q ↦
    cond q.2 ((Mc q.1).map fun f ↦ (Complex.I • f).restrictScalars ℝ)
      ((Mc q.1).reverse.map fun f ↦ ((-Complex.I) • f).restrictScalars ℝ)
  let σ : LatticePlaquette X ι × Bool → A →L[ℝ] ℂ := fun q ↦
    cond q.2 ((((2 : ℂ)⁻¹ • τ).restrictScalars ℝ).comp
        ((ContinuousLinearMap.mul ℝ A).flip
          (((B q.1 : unitary A) : A) - 1)))
      ((((2 : ℂ)⁻¹ • τ).restrictScalars ℝ).comp
        (ContinuousLinearMap.mul ℝ A ((((B q.1)⁻¹ : unitary A) : A) - 1)))
  have hM₁ (p : LatticePlaquette X ι) (Z : LatticeLink X ι → A) :
      (covPathGens e W Z (x₀ p) (ω p)).map (Complex.I • ·) = (M (p, true)).map (· Z) := by
    simp only [M, Bool.cond_true, hMc, List.map_map]
    rfl
  have hM₂ (p : LatticePlaquette X ι) (Z : LatticeLink X ι → A) :
      (covPathGens e W Z (x₀ p) (ω p)).reverse.map ((-Complex.I) • ·) =
        (M (p, false)).map (· Z) := by
    simp only [M, Bool.cond_false, hMc, List.map_map, List.map_reverse]
    rfl
  have hσ₁ (p : LatticePlaquette X ι) (a : A) : σ (p, true) a =
      (2 : ℂ)⁻¹ * τ (a * (((B p : unitary A) : A) - 1)) := rfl
  have hσ₂ (p : LatticePlaquette X ι) (a : A) : σ (p, false) a =
      (2 : ℂ)⁻¹ * τ (((((B p)⁻¹ : unitary A) : A) - 1) * a) := rfl
  have hf : (fun Z : LatticeLink X ι → A ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ ((List.expProdTaylor 4 ((covPathGens e W Z (x₀ p) (ω p)).map
            (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W Z (x₀ p)
              (ω p)).map (Complex.I • ·))) *
                (((B p : unitary A) : A) - 1)) +
          τ (((((B p)⁻¹ : unitary A) : A) - 1) *
            (List.expProdTaylor 4 ((covPathGens e W Z (x₀ p) (ω p)).reverse.map
              ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W Z (x₀ p)
                (ω p)).reverse.map ((-Complex.I) • ·)))))) =
      fun Z ↦ ∑ q ∈ P ×ˢ Finset.univ, σ q (List.expProdTaylor (1 + 3) ((M q).map (· Z)) -
        List.expProdTaylor (1 + 2) ((M q).map (· Z))) := by
    funext Z
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Fintype.sum_bool, hσ₁, hσ₂, ← hM₁, ← hM₂, mul_add]
  rw [hf]
  have hσ (q : LatticePlaquette X ι × Bool) (a : A) : ‖σ q a‖ ≤
      2⁻¹ * ‖((B q.1 : unitary A) : A) - 1‖ * (ν.restrictScalars ℝ) a := by
    obtain ⟨p, _ | _⟩ := q
    · rw [hσ₂, norm_mul, norm_inv, Complex.norm_two, Seminorm.coe_restrictScalars, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hτ _).trans ((hl _ _).trans_eq ?_)) (by norm_num)
      rw [CStarRing.norm_coe_unitary_inv_sub_one]
    · rw [hσ₁, norm_mul, norm_inv, Complex.norm_two, Seminorm.coe_restrictScalars, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hτ _).trans ((hr _ _).trans_eq (mul_comm _ _)))
        (by norm_num)
  refine (norm_fderiv_fderiv_sum_expProdTaylor_succ_sub_clm_le (ν.restrictScalars ℝ) hl hr
    1 _ σ (c := fun q ↦ 2⁻¹ * ‖((B q.1 : unitary A) : A) - 1‖)
    (fun _ ↦ by positivity) hσ M Y h k).trans ?_
  have hn (q : LatticePlaquette X ι × Bool) (Z : LatticeLink X ι → A) :
      ((M q).map fun ℓ ↦ ‖ℓ Z‖).sum =
        ((pathLinks e (x₀ q.1) (ω q.1)).map fun l ↦ ‖Z l‖).sum := by
    rw [← sum_norm_covPathGens e W Z (x₀ q.1) (ω q.1)]
    obtain ⟨p, _ | _⟩ := q
    · have h' : (M (p, false)).map (fun ℓ ↦ ‖ℓ Z‖) = ((M (p, false)).map (· Z)).map (‖·‖) := by
        rw [List.map_map]
        rfl
      rw [h', ← hM₂, List.map_map, List.map_reverse, List.sum_reverse]
      simp only [Function.comp_def, norm_smul, norm_neg, Complex.norm_I, one_mul]
    · have h' : (M (p, true)).map (fun ℓ ↦ ‖ℓ Z‖) = ((M (p, true)).map (· Z)).map (‖·‖) := by
        rw [List.map_map]
        rfl
      rw [h', ← hM₁, List.map_map]
      simp only [Function.comp_def, norm_smul, Complex.norm_I, one_mul]
  have hnν (q : LatticePlaquette X ι × Bool) :
      ((M q).map fun ℓ ↦ (ν.restrictScalars ℝ) (ℓ h)).sum ≤
        ((pathLinks e (x₀ q.1) (ω q.1)).map fun l ↦ ν (h l)).sum := by
    refine le_of_eq_of_le ?_ (sum_seminorm_covPathGens_le e W hl hr h (x₀ q.1) (ω q.1))
    simp only [Seminorm.coe_restrictScalars]
    obtain ⟨p, _ | _⟩ := q
    · have h' : (M (p, false)).map (fun ℓ ↦ ν (ℓ h)) = ((M (p, false)).map (· h)).map ν := by
        rw [List.map_map]
        rfl
      rw [h', ← hM₂, List.map_map, List.map_reverse, List.sum_reverse]
      simp only [Function.comp_def, map_smul_eq_mul, norm_neg, Complex.norm_I, one_mul]
    · have h' : (M (p, true)).map (fun ℓ ↦ ν (ℓ h)) = ((M (p, true)).map (· h)).map ν := by
        rw [List.map_map]
        rfl
      rw [h', ← hM₁, List.map_map]
      simp only [Function.comp_def, map_smul_eq_mul, Complex.norm_I, one_mul]
  rw [Finset.sum_product]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [hn]
  have hY0 : 0 ≤ ((pathLinks e (x₀ p) (ω p)).map fun l ↦ ‖Y l‖).sum :=
    List.sum_nonneg fun a ha ↦ by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
      exact norm_nonneg _
  have hk0 : 0 ≤ ((pathLinks e (x₀ p) (ω p)).map fun l ↦ ‖k l‖).sum :=
    List.sum_nonneg fun a ha ↦ by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
      exact norm_nonneg _
  have hA₁ := hnν (p, true)
  have hA₂ := hnν (p, false)
  have hA0 (b : Bool) : 0 ≤ ((M (p, b)).map fun ℓ ↦ (ν.restrictScalars ℝ) (ℓ h)).sum :=
    List.sum_nonneg fun a ha ↦ by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
      exact apply_nonneg _ _
  have hA0₁ := hA0 true
  have hA0₂ := hA0 false
  have hw0 : 0 ≤ ‖((B p : unitary A) : A) - 1‖ := norm_nonneg _
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  generalize ((pathLinks e (x₀ p) (ω p)).map fun l ↦ ‖Y l‖).sum = σY at hY0 ⊢
  generalize ((pathLinks e (x₀ p) (ω p)).map fun l ↦ ‖k l‖).sum = σk at hk0 ⊢
  generalize ((pathLinks e (x₀ p) (ω p)).map fun l ↦ ν (h l)).sum = σh at hA₁ hA₂ ⊢
  generalize ((M (p, true)).map fun ℓ ↦ (ν.restrictScalars ℝ) (ℓ h)).sum = a₁ at hA₁ hA0₁ ⊢
  generalize ((M (p, false)).map fun ℓ ↦ (ν.restrictScalars ℝ) (ℓ h)).sum = a₂ at hA₂ hA0₂ ⊢
  generalize ‖((B p : unitary A) : A) - 1‖ = δ at hw0 ⊢
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA₁ hk0) hY0
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA₂ hk0) hY0
  calc _ = 2⁻¹ * δ * (a₁ * σk * σY + a₂ * σk * σY) := by ring
    _ ≤ 2⁻¹ * δ * (σh * σk * σY + σh * σk * σY) :=
        mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
    _ = _ := by ring

/-- **The derivative of the cubic part carrying the background defect at one link, on a local
stencil, at a general cut**: as `norm_fderiv_sum_halfSum_cubicTerm_mul_sub_one_single_le_of_stencil`
for the covariant generators of the words `ω p` from the sites `x₀ p` and the unitaries `B p`, when
the links of `ω p` from `x₀ p` are those of `∂p` up to order: the derivative in the direction
`z δ_b` is at most `16 (d - 1) δ a² ν z`. -/
theorem norm_fderiv_sum_halfSum_cubicTerm_mul_sub_one_single_le_of_stencil_of_word [Finite X]
    [DecidableEq X] [Fintype ι] {ν : Seminorm ℂ A} (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖) (τ : A →L[ℂ] ℂ) (hτ : ∀ a, ‖τ a‖ ≤ ν a)
    (P : Finset (LatticePlaquette X ι)) (x₀ : LatticePlaquette X ι → X)
    (ω : LatticePlaquette X ι → List (ι × Bool)) (B : LatticePlaquette X ι → unitary A)
    (hperm : ∀ p ∈ P, (pathLinks e (x₀ p) (ω p)).Perm (pathLinks e p.site (squareWord p)))
    (Z : LatticeLink X ι → A) (b : LatticeLink X ι) {a δ : ℝ} (ha0 : 0 ≤ a) (hδ0 : 0 ≤ δ)
    (ha : ∀ p ∈ P, b ∈ pathLinks e p.site (squareWord p) →
      ∀ l ∈ pathLinks e p.site (squareWord p), ‖Z l‖ ≤ a)
    (hδ : ∀ p ∈ P, b ∈ pathLinks e p.site (squareWord p) → ‖((B p : unitary A) : A) - 1‖ ≤ δ)
    (z : A) :
    ‖fderiv ℂ (fun V : LatticeLink X ι → A ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ ((List.expProdTaylor 4 ((covPathGens e W V (x₀ p) (ω p)).map
            (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W V (x₀ p)
              (ω p)).map (Complex.I • ·))) * (((B p : unitary A) : A) - 1)) +
          τ (((((B p)⁻¹ : unitary A) : A) - 1) *
            (List.expProdTaylor 4 ((covPathGens e W V (x₀ p) (ω p)).reverse.map
              ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W V (x₀ p)
                (ω p)).reverse.map ((-Complex.I) • ·)))))) Z
        (Pi.single b z : LatticeLink X ι → A)‖ ≤
      16 * ((Fintype.card ι - 1 : ℕ) : ℝ) * δ * a ^ 2 * ν z := by
  cases nonempty_fintype X
  obtain ⟨C, hC⟩ : ∃ C : (LatticeLink X ι → A) → ℂ, C = fun V : LatticeLink X ι → A ↦
      ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ ((List.expProdTaylor 4 ((covPathGens e W V (x₀ p) (ω p)).map
            (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W V (x₀ p)
              (ω p)).map (Complex.I • ·))) * (((B p : unitary A) : A) - 1)) +
          τ (((((B p)⁻¹ : unitary A) : A) - 1) *
            (List.expProdTaylor 4 ((covPathGens e W V (x₀ p) (ω p)).reverse.map
              ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W V (x₀ p)
                (ω p)).reverse.map ((-Complex.I) • ·))))) := ⟨_, rfl⟩
  have hH := norm_fderiv_fderiv_cubicTerm_mul_sub_one_halfSum_le_seminorm_of_word e W hl hr τ hτ
    P x₀ ω B Z (Pi.single b z : LatticeLink X ι → A) Z
  rw [← hC] at hH ⊢
  have hCc : ContDiff ℂ 3 C := by
    rw [hC]
    exact contDiff_sum_halfSum_expProdTaylor_sub_mul_of_word e W τ P x₀ ω
      (fun p ↦ ((B p : unitary A) : A) - 1) (fun p ↦ (((B p)⁻¹ : unitary A) : A) - 1) 4 3
  have hhom (s : ℂ) (V : LatticeLink X ι → A) : C (s • V) = s ^ 3 • C V := by
    rw [hC]
    simpa only using sum_halfSum_expProdTaylor_succ_sub_mul_smul_of_word e W τ P x₀ ω
      (fun p ↦ ((B p : unitary A) : A) - 1) (fun p ↦ (((B p)⁻¹ : unitary A) : A) - 1) 3 s V
  have hd : DifferentiableAt ℂ (fderiv ℂ (fderiv ℂ C)) 0 :=
    ((hCc.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) 0
  have hE : fderiv ℂ C Z (Pi.single b z) =
      (2⁻¹ : ℂ) • fderiv ℂ (fderiv ℂ C) Z Z (Pi.single b z) := by
    rw [fderiv_apply_eq_inv_two_smul_of_homogeneous_three hCc hhom Z,
      fderiv_fderiv_eq_fderiv_fderiv_fderiv_zero_apply_of_homogeneous hd hhom Z]
  have hp (p : LatticePlaquette X ι) (hp : p ∈ P) :
      ‖((B p : unitary A) : A) - 1‖ *
        ((pathLinks e (x₀ p) (ω p)).map fun l ↦
          ν ((Pi.single b z : LatticeLink X ι → A) l)).sum *
        ((pathLinks e (x₀ p) (ω p)).map fun l ↦ ‖Z l‖).sum *
        ((pathLinks e (x₀ p) (ω p)).map fun l ↦ ‖Z l‖).sum ≤
        ((pathLinks e p.site (squareWord p)).count b : ℝ) * (16 * δ * a ^ 2 * ν z) := by
    have e1 : ((pathLinks e (x₀ p) (ω p)).map fun l ↦
        ν ((Pi.single b z : LatticeLink X ι → A) l)).sum =
        ((pathLinks e p.site (squareWord p)).map fun l ↦
          ν ((Pi.single b z : LatticeLink X ι → A) l)).sum := ((hperm p hp).map _).sum_eq
    have e2 : ((pathLinks e (x₀ p) (ω p)).map fun l ↦ ‖Z l‖).sum =
        ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Z l‖).sum := ((hperm p hp).map _).sum_eq
    rw [e1, e2, sum_seminorm_single_apply]
    by_cases hb : b ∈ pathLinks e p.site (squareWord p)
    · have h0 : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖Z l‖).sum :=
        List.sum_nonneg fun x hx ↦ by
          obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
          exact norm_nonneg _
      have h4 := sum_norm_pathLinks_squareWord_le e (p := p) (ha p hp hb)
      have hc : 0 ≤ ((pathLinks e p.site (squareWord p)).count b : ℝ) * ν z :=
        mul_nonneg (Nat.cast_nonneg _) (apply_nonneg ν _)
      have h1 := mul_le_mul_of_nonneg_right (hδ p hp hb) hc
      have h2 := mul_le_mul h1 h4 h0 (mul_nonneg hδ0 hc)
      have h3 := mul_le_mul h2 h4 h0
        (mul_nonneg (mul_nonneg hδ0 hc) (by linarith : (0 : ℝ) ≤ 4 * a))
      exact h3.trans_eq (by ring)
    · rw [show (((pathLinks e p.site (squareWord p)).count b : ℕ) : ℝ) = 0 by
        exact_mod_cast List.count_eq_zero.2 hb]
      simp
  have hsum := sum_le_two_mul_of_le_count_mul e P b hp fun _ _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ0) (sq_nonneg a)) (apply_nonneg ν z)
  rw [hE, norm_smul, norm_inv, Complex.norm_two]
  refine (mul_le_mul_of_nonneg_left (hH.trans hsum) (by norm_num)).trans_eq ?_
  ring

/-- info: 'LatticeGauge.sum_halfSum_expProdTaylor_succ_sub_mul_smul_of_word'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sum_halfSum_expProdTaylor_succ_sub_mul_smul_of_word

/-- info: 'LatticeGauge.contDiff_sum_halfSum_expProdTaylor_sub_mul_of_word'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.contDiff_sum_halfSum_expProdTaylor_sub_mul_of_word

/-- info: 'LatticeGauge.norm_fderiv_fderiv_cubicTerm_mul_sub_one_halfSum_le_seminorm_of_word'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_fderiv_fderiv_cubicTerm_mul_sub_one_halfSum_le_seminorm_of_word

/-- info: 'LatticeGauge.norm_fderiv_sum_halfSum_cubicTerm_mul_sub_one_single_le_of_stencil_of_word'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_fderiv_sum_halfSum_cubicTerm_mul_sub_one_single_le_of_stencil_of_word

end LatticeGauge
