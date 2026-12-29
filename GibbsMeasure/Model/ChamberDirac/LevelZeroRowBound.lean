/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.ComplexNorm
public import GibbsMeasure.Model.ChamberDirac.BlockMean
public import GibbsMeasure.Model.ChamberDirac.ConnectionMap
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionRows

/-!
# The row bound of the level-zero operator at complex connections

QED3 (31a47c5) eq:first-step-Dirac-row-bound (l.8323–8335): the level-zero operator
`F₀(A) = D_A + μ + b_L J P_L J*` at a complex connection `A` has spin-component row sums
`sup_{x, β} ∑_{β'} ∫ dx' |F₀(A)(x, x')_{β β'}| ≤ R_F := 58 e + 1 + b e`. Point evaluation has
normalized kernel `48 1[x = x']`, which cancels the chamber measure `1/48`, so these are the row
sums of the matrix of `F₀(A)`. In the carrier `F₀(A)` is the complex chamber Dirac matrix
`chamberDiracC` of the link field `z = e^{i q A}` at the mass `M = μ + (ρ/2) ∑ᵢ wᵢ` plus `b_L` times
the complex block mean `J P_L(A) J*` (`blockMeanUnits` of the chamber block map).

## Main results

* `sum_norm_sq_bondClifford_apply`, `sum_norm_bondHopping_apply_le_sqrt_card`: the spin rows of
  `γ_d` have unit square sum, so a hopping block has row sums `≤ (|wᵢ|/2)(|ρ| + √|s|)` for every
  Hermitian Clifford family `γ` (Cauchy–Schwarz on the rows).
* `sum_norm_chamberDiracC_apply_le`: the rows of `chamberDiracC` are at most
  `|M| + ∑_{internal i} hᵢ + E h_last` for hopping row sums `hᵢ` and last-bond phases `≤ E`.
* `sum_norm_blockMeanUnits_apply_le`: a complex block mean whose phase ratios on each block are
  at most `E` has row sums at most `E`.
* `sum_norm_chamberDiracC_add_smul_apply_le`: reduction of eq:first-step-Dirac-row-bound to the
  phase bounds, for FBM1's standard weights `(6, 6√2, 6√2, 6)`, a Hermitian Clifford family on
  four-component spinors, `0 ≤ ρ ≤ 1`, `0 ≤ μ ≤ 1`, last-bond phases at most `e^{𝔦(A)} ≤ e`, a
  penalty of row sums at most `e` and `0 ≤ b_L ≤ b`: rows of `F₀` at most `R_F = 58 e + 1 + b e`.
* `sum_norm_chamberDiracC_expLinkC_add_smul_blockMeanUnits_apply_le`: reduction of
  eq:first-step-Dirac-row-bound to the level-zero phase bound, at the link field `e^{i q A}` and
  the complex block mean of phases with ratios at most `e` on each block;
  `norm_chamberDiracC_expLinkC_add_smul_blockMeanUnits_apply_le`: its entries (the entry bound `R`
  of `exists_levelZero_localDeterminantZero`).

The carrier's split is diagonal plus internal hops `≤ μ + 15 + 24√2`, external hop `≤ 9 e^{𝔦(A)}`
(Cauchy–Schwarz rows of any Hermitian Clifford family, `√4 = 2`), penalty `≤ b_L e`; the source's
sharper split `41 + μ`, `6 e^{𝔦(A)}` uses the monomial rows of `diag(σ_μ, -σ_μ)`. Both give `R_F`.
FBM1's level-zero phases of `J P_L(A) J*` at `A ∈ G̃₀` and their ratio bound `e^{3𝔦(A)} ≤ e`
(eq:coarse-phase-bounds) are the hypothesis `hφ` here; their instance on `G̃₀` is
`norm_expPhaseC_inv_mul_le_of_isLocallyGaugeBounded` and the printed `k = 0` bound is
`exists_chargeCeiling_norm_levelZero_localDeterminantZero_le_printed` (both LevelZeroDomain).

## References

* QED3: *Constructive QED₃*, §7 (prop:local-determinant-expansion, proof, k = 0).
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace AffineSignedPerm

section Hop

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {γ : Fin (n + 1) → Matrix s s ℂ}

/-- **The spin rows of a Clifford direction have unit square sum**: for a Hermitian Clifford
family `γ` and a bond direction `d`, `∑_τ |(γ_d)_{σ τ}|² = (γ_d γ_dᴴ)_{σ σ} = 1`. -/
theorem sum_norm_sq_bondClifford_apply (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) (σ : s) :
    ∑ τ, ‖(∑ μ, (bondDirection r i μ : ℂ) • γ μ) σ τ‖ ^ 2 = 1 := by
  have hγ' : ∀ μ, (γ μ)ᴴ = γ μ := fun μ ↦ (hγ μ).eq
  have hGH : (∑ μ, (bondDirection r i μ : ℂ) • γ μ)ᴴ = ∑ μ, (bondDirection r i μ : ℂ) • γ μ := by
    simp only [conjTranspose_sum, conjTranspose_smul, hγ', Complex.star_def, Complex.conj_ofReal]
  have hGG : (∑ μ, (bondDirection r i μ : ℂ) • γ μ) * (∑ μ, (bondDirection r i μ : ℂ) • γ μ) =
      1 := by
    rw [sum_smul_mul_sum_smul_of_anticomm hγγ]
    have h := bondDirection_dotProduct_self r i
    have h' : ∑ μ, (bondDirection r i μ : ℂ) * (bondDirection r i μ : ℂ) = 1 := by
      exact_mod_cast h
    rw [h', one_smul]
  have h : ((∑ μ, (bondDirection r i μ : ℂ) • γ μ) *
      (∑ μ, (bondDirection r i μ : ℂ) • γ μ)ᴴ) σ σ = 1 := by
    rw [hGH, hGG, one_apply_eq]
  rw [Matrix.mul_apply] at h
  simp only [conjTranspose_apply, RCLike.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

/-- **The row sums of a hopping block** for a Hermitian Clifford family `γ`:
`∑_τ |w(x, x^{(i)})_{σ τ}| ≤ (|wᵢ| / 2)(|ρ| + √|s|)` (Cauchy–Schwarz on the unit rows of `γ_d`). -/
theorem sum_norm_bondHopping_apply_le_sqrt_card (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (w : Fin (n + 2) → ℝ)
    (ρ : ℝ) (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) (σ : s) :
    ∑ τ, ‖bondHopping γ w ρ r i σ τ‖ ≤ |w i| / 2 * (|ρ| + √(Fintype.card s)) := by
  set G := ∑ μ, (bondDirection r i μ : ℂ) • γ μ with hG
  have hCS : ∑ τ, ‖G σ τ‖ ≤ √(Fintype.card s) := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset s)) (f := fun τ ↦ ‖G σ τ‖)
    rw [hG, sum_norm_sq_bondClifford_apply hγ hγγ r i σ, mul_one, card_univ] at h
    exact (le_abs_self _).trans (Real.abs_le_sqrt h)
  have hρ1 : ∑ τ, ‖((ρ : ℂ) • (1 : Matrix s s ℂ)) σ τ‖ = |ρ| := by
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single σ (fun τ _ hτ ↦ by rw [ite_eq_right (Ne.symm hτ), norm_zero])
      (fun h ↦ absurd (mem_univ σ) h), ite_eq_left rfl, Complex.norm_real, Real.norm_eq_abs]
  calc ∑ τ, ‖bondHopping γ w ρ r i σ τ‖
      = ∑ τ, |w i| / 2 * ‖((ρ : ℂ) • (1 : Matrix s s ℂ)) σ τ - G σ τ‖ := by
        refine sum_congr rfl fun τ _ ↦ ?_
        simp only [bondHopping, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hG]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
    _ ≤ ∑ τ, |w i| / 2 * (‖((ρ : ℂ) • (1 : Matrix s s ℂ)) σ τ‖ + ‖G σ τ‖) :=
        sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ = |w i| / 2 * (|ρ| + ∑ τ, ‖G σ τ‖) := by rw [← mul_sum, sum_add_distrib, hρ1]
    _ ≤ |w i| / 2 * (|ρ| + √(Fintype.card s)) := by gcongr

end Hop

section Chamber

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **The rows of the complex chamber Dirac matrix**: for hopping row sums `hᵢ` and last-bond
phases at most `E` (the internal bonds carry no phase),
`∑_b |𝒟(z)_{a b}| ≤ |M| + ∑_{internal i} hᵢ + E h_last`. -/
theorem sum_norm_chamberDiracC_apply_le (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) {E : ℝ}
    (hE : ∀ x, ‖bondPhaseC p z x (Fin.last (n + 1))‖ ≤ E) (h : Fin (n + 2) → ℝ)
    (hh : ∀ (r : SignedPerm (Fin (n + 1))) i (σ : s), ∑ τ, ‖bondHopping γ w ρ r i σ τ‖ ≤ h i)
    (a : (X × SignedPerm (Fin (n + 1))) × s) :
    ∑ b, ‖chamberDiracC p γ w ρ M z a b‖ ≤
      |M| + ∑ i : Fin (n + 1), h i.castSucc + E * h (Fin.last (n + 1)) := by
  have hrow : ∀ i, ∑ b : (X × SignedPerm (Fin (n + 1))) × s,
      ‖if chamberNeighbor p a.1 i = b.1 then
        bondPhaseC p z a.1 i * bondHopping γ w ρ a.1.2 i a.2 b.2 else 0‖ =
      ‖bondPhaseC p z a.1 i‖ * ∑ τ, ‖bondHopping γ w ρ a.1.2 i a.2 τ‖ := fun i ↦ by
    rw [Fintype.sum_prod_type]
    simp only [apply_ite norm, norm_zero, norm_mul]
    simp only [Finset.sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true, ← mul_sum]
  have hM : ∑ b : (X × SignedPerm (Fin (n + 1))) × s, ‖if a = b then (M : ℂ) else 0‖ = |M| := by
    simp only [apply_ite norm, norm_zero, sum_ite_eq, mem_univ, ite_true, Complex.norm_real,
      Real.norm_eq_abs]
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE a.1)
  calc ∑ b, ‖chamberDiracC p γ w ρ M z a b‖
      ≤ ∑ b, (‖if a = b then (M : ℂ) else 0‖ + ∑ i, ‖if chamberNeighbor p a.1 i = b.1 then
          bondPhaseC p z a.1 i * bondHopping γ w ρ a.1.2 i a.2 b.2 else 0‖) :=
        sum_le_sum fun b _ ↦ by
          rw [chamberDiracC_apply]
          exact (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ = |M| + ∑ i, ‖bondPhaseC p z a.1 i‖ * ∑ τ, ‖bondHopping γ w ρ a.1.2 i a.2 τ‖ := by
        rw [sum_add_distrib, hM, sum_comm]
        simp only [hrow]
    _ ≤ |M| + ∑ i : Fin (n + 1), h i.castSucc + E * h (Fin.last (n + 1)) := by
        rw [add_assoc, Fin.sum_univ_castSucc]
        gcongr with i
        · have hi : (Fin.castSucc i : Fin (n + 2)) ≠ Fin.last (n + 1) := Fin.castSucc_ne_last i
          rw [show bondPhaseC p z a.1 (Fin.castSucc i) = 1 by simp [bondPhaseC, hi], norm_one,
            one_mul]
          exact hh _ _ _
        · exact hE a.1
        · exact hh _ _ _

end Chamber

section BlockMean

variable {V B s : Type*} [Fintype V] [DecidableEq B] [Fintype s] [DecidableEq s]

/-- **The rows of a complex block mean** are at most the phase ratios `|φ(v)⁻¹| |φ(v')|` on its
blocks. -/
theorem sum_norm_blockMeanUnits_apply_le (β : V → B) (φ : V → ℂˣ) {E : ℝ}
    (hφ : ∀ v v', β v = β v' → ‖(((φ v)⁻¹ : ℂˣ) : ℂ)‖ * ‖(φ v' : ℂ)‖ ≤ E) (a : V × s) :
    ∑ b, ‖blockMeanUnits (s := s) β φ a b‖ ≤ E := by
  have h : ∀ b, ‖blockMeanUnits (s := s) β φ a b‖ ≤
      if β b.1 = β a.1 ∧ b.2 = a.2 then E * ((#{v | β v = β a.1} : ℕ) : ℝ)⁻¹ else 0 :=
    fun b ↦ by
      rw [blockMeanUnits_apply]
      by_cases hb : β a.1 = β b.1 ∧ a.2 = b.2
      · rw [ite_eq_left hb, ite_eq_left ⟨hb.1.symm, hb.2.symm⟩, norm_mul, norm_mul, norm_inv,
          Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (hφ _ _ hb.1) (by positivity)
      · rw [ite_eq_right hb, ite_eq_right fun h ↦ hb ⟨h.1.symm, h.2.symm⟩, norm_zero]
  refine (sum_le_sum fun b _ ↦ h b).trans (le_of_eq ?_)
  rw [← Finset.sum_filter, Finset.sum_const, card_filter_fst, nsmul_eq_mul, mul_left_comm,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (card_filter_pos β a.1).ne'), mul_one]

end BlockMean

section RowBound

variable {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (2 + 1) → ℤ) →+ X) {γ : Fin (2 + 1) → Matrix s s ℂ}

/-- **Reduction of QED3 eq:first-step-Dirac-row-bound to the phase bounds** (31a47c5
l.8323–8335). For FBM1's standard weights `(6, 6√2, 6√2, 6)`, a Hermitian Clifford family on
four-component spinors, `0 ≤ ρ ≤ 1`, the mass `M = μ + (ρ/2) ∑ᵢ wᵢ` with `0 ≤ μ ≤ 1`, last-bond
phases at most `e` (`e^{𝔦(A)} ≤ e`), a penalty `P` of row sums at most `e` and `0 ≤ b_L ≤ b`,
the rows of `F₀ = 𝒟(z) + b_L P` are at most `R_F = 58 e + 1 + b e`. The instance at the link field
`e^{i q A}` is `sum_norm_chamberDiracC_expLinkC_add_smul_blockMeanUnits_apply_le`. -/
theorem sum_norm_chamberDiracC_add_smul_apply_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hs : Fintype.card s = 4)
    {ρ μ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {z : CubicalCell X (Fin (2 + 1)) 1 → ℂ}
    (hz : ∀ x, ‖bondPhaseC p z x (Fin.last (2 + 1))‖ ≤ Real.exp 1)
    {P : Matrix ((X × SignedPerm (Fin (2 + 1))) × s) ((X × SignedPerm (Fin (2 + 1))) × s) ℂ}
    (hP : ∀ a, ∑ c, ‖P a c‖ ≤ Real.exp 1) {b bL : ℝ} (hbL0 : 0 ≤ bL) (hbL : bL ≤ b)
    (a : (X × SignedPerm (Fin (2 + 1))) × s) :
    ∑ c, ‖(chamberDiracC p γ ![6, 6 * √2, 6 * √2, 6] ρ
        (μ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i) z +
          (bL : ℂ) • P) a c‖ ≤ 58 * Real.exp 1 + 1 + b * Real.exp 1 := by
  have hs' : √(Fintype.card s : ℝ) = 2 := by
    rw [hs, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hh : ∀ (r : SignedPerm (Fin (2 + 1))) (i : Fin (2 + 2)) (σ : s),
      ∑ τ, ‖bondHopping γ (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) ρ r i σ τ‖ ≤
        |(![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i| / 2 * (ρ + 2) := fun r i σ ↦ by
    have h := sum_norm_bondHopping_apply_le_sqrt_card hγ hγγ
      (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) ρ r i σ
    rwa [hs', abs_of_nonneg hρ0] at h
  have hD := sum_norm_chamberDiracC_apply_le p γ ![6, 6 * √2, 6 * √2, 6] ρ
    (μ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i) z hz _ hh a
  have hrow : ∀ D : Matrix ((X × SignedPerm (Fin (2 + 1))) × s)
      ((X × SignedPerm (Fin (2 + 1))) × s) ℂ,
      ∑ c, ‖(D + (bL : ℂ) • P) a c‖ ≤ ∑ c, ‖D a c‖ + bL * ∑ c, ‖P a c‖ := fun D ↦ by
    calc ∑ c, ‖(D + (bL : ℂ) • P) a c‖ ≤ ∑ c, (‖D a c‖ + bL * ‖P a c‖) :=
          sum_le_sum fun c _ ↦ by
            rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            refine (norm_add_le _ _).trans_eq ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbL0]
      _ = ∑ c, ‖D a c‖ + bL * ∑ c, ‖P a c‖ := by rw [sum_add_distrib, ← mul_sum]
  refine (hrow _).trans ((add_le_add hD (mul_le_mul_of_nonneg_left (hP a) hbL0)).trans ?_)
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h20 : 0 ≤ √(2 : ℝ) := Real.sqrt_nonneg 2
  have h2le : √(2 : ℝ) ≤ 3 / 2 := by nlinarith
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hw : ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i = 12 + 12 * √2 := by
    simp [Fin.sum_univ_succ]
    ring
  have hwc : ∑ i : Fin (2 + 1),
      |(![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) (Fin.castSucc i)| / 2 * (ρ + 2) =
        (3 + 6 * √2) * (ρ + 2) := by
    simp [Fin.sum_univ_succ, abs_of_nonneg h20]
    ring
  have hwl : |(![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) (Fin.last (2 + 1))| = 6 := by
    simp [Fin.last]
  rw [hw, hwc, hwl, abs_of_nonneg (by positivity)]
  have hρ2 : ρ * √2 ≤ 3 / 2 := by nlinarith
  have hρe : ρ * Real.exp 1 ≤ Real.exp 1 := by nlinarith
  have hbe : bL * Real.exp 1 ≤ b * Real.exp 1 := by nlinarith
  nlinarith

/-- **Reduction of QED3 eq:first-step-Dirac-row-bound to the level-zero phase bound**, at the link
field `e^{i q A}` (31a47c5 l.8323–8335):
for a complex connection with `|q Im A| ≤ 1` (`e^{𝔦(A)} ≤ e`,
`norm_bondPhaseC_expLinkC_le` at `𝔦 = 1`) and the complex block mean
`J P_L J*` of block phases whose ratios `|φ(v)⁻¹| |φ(v')|` on each block are at most `e`, under the
hypotheses of `sum_norm_chamberDiracC_add_smul_apply_le` the rows of
`F₀(A) = 𝒟(e^{i q A}) + b_L J P_L J*` are at most `R_F = 58 e + 1 + b e`. The ratio bound is the
source's `e^{3𝔦(A)} ≤ e` (eq:coarse-phase-bounds); its instance at FBM1's level-zero phases of
`A ∈ G̃₀` is `norm_expPhaseC_inv_mul_le_of_isLocallyGaugeBounded` (LevelZeroDomain). -/
theorem sum_norm_chamberDiracC_expLinkC_add_smul_blockMeanUnits_apply_le
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hs : Fintype.card s = 4)
    {ρ μ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {q : ℝ}
    {A : CubicalCell X (Fin (2 + 1)) 1 → ℂ} (hA : ∀ l, ‖q * (A l).im‖ ≤ 1) {B : Type*}
    [DecidableEq B] (β : X → B) (φ : X × SignedPerm (Fin (2 + 1)) → ℂˣ)
    (hφ : ∀ v v', β v.1 = β v'.1 → ‖(((φ v)⁻¹ : ℂˣ) : ℂ)‖ * ‖(φ v' : ℂ)‖ ≤ Real.exp 1)
    {b bL : ℝ} (hbL0 : 0 ≤ bL) (hbL : bL ≤ b) (a : (X × SignedPerm (Fin (2 + 1))) × s) :
    ∑ c, ‖(chamberDiracC p γ ![6, 6 * √2, 6 * √2, 6] ρ
        (μ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i) (expLinkC q A) +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1) φ) a c‖ ≤
      58 * Real.exp 1 + 1 + b * Real.exp 1 :=
  sum_norm_chamberDiracC_add_smul_apply_le p hγ hγγ hs hρ0 hρ1 hμ0 hμ1
    (fun x ↦ norm_bondPhaseC_expLinkC_le p q A zero_le_one hA x _)
    (sum_norm_blockMeanUnits_apply_le _ φ fun v v' h ↦ hφ v v' h) hbL0 hbL a

/-- **The entries of `F₀(A)`** are at most `R_F` (the entry bound `R` of
`exists_levelZero_localDeterminantZero`), under the hypotheses of
`sum_norm_chamberDiracC_expLinkC_add_smul_blockMeanUnits_apply_le`. -/
theorem norm_chamberDiracC_expLinkC_add_smul_blockMeanUnits_apply_le
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hs : Fintype.card s = 4)
    {ρ μ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {q : ℝ}
    {A : CubicalCell X (Fin (2 + 1)) 1 → ℂ} (hA : ∀ l, ‖q * (A l).im‖ ≤ 1) {B : Type*}
    [DecidableEq B] (β : X → B) (φ : X × SignedPerm (Fin (2 + 1)) → ℂˣ)
    (hφ : ∀ v v', β v.1 = β v'.1 → ‖(((φ v)⁻¹ : ℂˣ) : ℂ)‖ * ‖(φ v' : ℂ)‖ ≤ Real.exp 1)
    {b bL : ℝ} (hbL0 : 0 ≤ bL) (hbL : bL ≤ b) (a c : (X × SignedPerm (Fin (2 + 1))) × s) :
    ‖(chamberDiracC p γ ![6, 6 * √2, 6 * √2, 6] ρ
        (μ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i) (expLinkC q A) +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1) φ) a c‖ ≤
      58 * Real.exp 1 + 1 + b * Real.exp 1 :=
  (single_le_sum (fun _ _ ↦ norm_nonneg _) (mem_univ c)).trans
    (sum_norm_chamberDiracC_expLinkC_add_smul_blockMeanUnits_apply_le p hγ hγγ hs hρ0 hρ1 hμ0
      hμ1 hA β φ hφ hbL0 hbL a)

end RowBound

end AffineSignedPerm
